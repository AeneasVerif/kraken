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
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalcExt.SubExpr

/-!
# Top-Level Validator Entry WP Proofs (`Cpc.Proofs.Validate.Top`)

Proves `<= std3` (`set_option framecalc.check true`) WP soundness for the 4 top-level validator
functions of `cpcValidateMod`:
- `cpc_validate_prob` (#33)
- `cpc_validate_cert_core` (#34)
- `cpc_validate_cert` (#35)
- `cpc_validate_dag` (#42)
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Validate

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Ext
open LeanQbe.T.Examples.Cpc.SmtLib2 LeanQbe.T.Examples.Cpc.Wire LeanQbe.T.Examples.Cpc.Dag
open LeanQbe.T.Examples.Cpc.CheckCore.Src LeanQbe.T.Examples.Cpc.CheckCore.Src.Validate
open LeanQbe.T.Examples.Cpc.CheckCore.Spec LeanQbe.T.Examples.Cpc.CheckCore.Spec.Validate
open LeanQbe.T.Examples.Cpc.CheckCore.Proofs
open scoped LeanQbe.T.FC

/-! ## 1. Offset, Framing, Slicing, & `DagView.Wf` Bridge Helpers -/

private theorem wp_let_tail {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64} {α : Type}
    {f : α → Expr Val Cont [i64]} {a : α}
    (h : ∀ k, a = k → wp Γ Q X (f k) m) : wp Γ Q X (f a) m := h a rfl
private theorem sep_assoc_r {P Q R : Mem 64 → Prop} {m : Mem 64} (h : (P ⋆ Q ⋆ R) m) :
    (P ⋆ (Q ⋆ R)) m := by rw [← sep_assoc]; exact h
private theorem sep_assoc_l {P Q R : Mem 64 → Prop} {m : Mem 64} (h : (P ⋆ (Q ⋆ R)) m) :
    (P ⋆ Q ⋆ R) m := by rw [sep_assoc]; exact h
private theorem sep_assoc4_r {A B C D : Mem 64 → Prop} {m : Mem 64} (h : (A ⋆ B ⋆ C ⋆ D) m) :
    (A ⋆ (B ⋆ C ⋆ D)) m := sep_assoc_r (sep_mono (fun _ => sep_assoc_r) h)
private theorem sep_assoc4_l {A B C D : Mem 64 → Prop} {m : Mem 64} (h : (A ⋆ (B ⋆ C ⋆ D)) m) :
    (A ⋆ B ⋆ C ⋆ D) m := sep_mono (fun _ => sep_assoc_l) (sep_assoc_l h)
private theorem len_le64 {p : BitVec 64} {bs : List UInt8} (h : p.toNat + bs.length < 2 ^ 64) :
    bs.length ≤ 2 ^ 64 := Nat.le_of_lt (Nat.lt_of_le_of_lt (Nat.le_add_left _ _) h)
private theorem mul4_div4 {n : Nat} (h : n % 4 = 0) : 4 * (n / 4) = n :=
  Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero h)
private theorem u32_poolOff_lt38 {a b c : Nat} (ha : a < 2 ^ 32) (hb : b < 2 ^ 32)
    (hc : c < 2 ^ 32) : 64 + 16 * (a + b + c) < 2 ^ 38 :=
  Nat.lt_of_lt_of_le (Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_left
    (Nat.add_lt_add (Nat.add_lt_add ha hb) hc) (by decide)) 64) (by decide)
private theorem lt_noneId_of_off_mul4 {off n tot : Nat} (h64 : 64 ≤ off)
    (hle : off + 4 * n ≤ tot) (htot : tot < 2 ^ 32) : n < noneId.toNat :=
  Nat.lt_sub_of_add_lt (Nat.lt_of_le_of_lt (Nat.le_trans
    (Nat.add_le_add (Nat.le_mul_of_pos_left n (by decide : 0 < 4)) (by decide : 1 ≤ 64))
    (Nat.add_comm _ _ ▸ Nat.le_trans (Nat.add_le_add_right h64 _) hle)) htot)
private theorem bv64_align8_shl2_rw {off dst : Nat} {n : BitVec 32} (hoff : off < 2 ^ 40)
    (hdst : dst = Wire.align8 (off + 4 * n.toNat)) :
    (((BitVec.ofNat 64 off + (BitVec.setWidth 64 n <<< (2 : Nat))) + 7#64) &&& ~~~7#64) =
      BitVec.ofNat 64 dst :=
  (bv64_align8_add_shl2 hoff).trans (congrArg (BitVec.ofNat 64) hdst.symm)
private theorem sum_u32_lt_noneId {a b : BitVec 32}
    (hf : (BitVec.setWidth 64 a + BitVec.setWidth 64 b).toNat < 4294967295) :
    a.toNat + b.toNat < noneId.toNat := by
  have hl (x : BitVec 32) : (BitVec.setWidth 64 x).toNat = x.toNat := by
    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans x.isLt (by decide))]
  have hsum : (BitVec.setWidth 64 a).toNat + (BitVec.setWidth 64 b).toNat < 2 ^ 64 := by
    rw [hl, hl]; exact Nat.lt_trans (Nat.add_lt_add a.isLt b.isLt) (by decide)
  rw [BitVec.toNat_add, Nat.mod_eq_of_lt hsum, hl, hl] at hf; exact hf

private theorem wp_guard_nz {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {r : BitVec 64} {k : Expr Val Cont [i64]} {hcmp : Ty.bool = i64.mask}
    (h0 : r = 0#64 → Q (0#64, ()) m) (hne : r ≠ 0#64 → wp Γ Q X k m) :
    wp Γ Q X (.let_ { sig := [i64, i64], code := .cmp .eq i64 .bool hcmp,
                      args := (.var r, .imm 0, ()) }
      fun b => .jnz (.var b.1) (.ret (.imm 0, ())) k) m := by
  fsteps_straight
  refine wp_jnz_split' (fun ht => h0 (beq_iff_eq.mp (by simpa [Val, i64] using ht)))
    (fun hf => hne (beq_eq_false_iff_ne.mp (by simpa [Val, i64] using hf)))

private theorem wp_guard_rc1 {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {r : BitVec 64} {P : Prop} {k : Expr Val Cont [i64]} {hcmp : Ty.bool = i64.mask}
    (herr0 : Q (0#64, ()) m) (hr01 : r = 0#64 ∨ r = 1#64) (hOk : r = 1#64 → P)
    (hk : P → wp Γ Q X k m) :
    wp Γ Q X (.let_ { sig := [i64, i64], code := .cmp .eq i64 .bool hcmp,
                      args := (.var r, .imm 0, ()) }
      fun b => .jnz (.var b.1) (.ret (.imm 0, ())) k) m :=
  wp_guard_nz (fun _ => herr0) (fun hne => hk (hOk (hr01.resolve_left hne)))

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

local fc_recipe! top_ld_ph (hmPh ph) := "
  repeat (
    fsteps_straight
    (first
      | refine ld_ph_off 8 $hmPh $ph.slice_n_sorts ?_
      | refine ld_ph_off 12 $hmPh $ph.slice_n_syms ?_
      | refine ld_ph_off 16 $hmPh $ph.slice_n_nodes ?_
      | refine ld_ph_off 20 $hmPh $ph.slice_n_pool ?_
      | refine ld_ph_off 24 $hmPh $ph.slice_n_lit ?_
      | refine ld_ph_off 28 $hmPh $ph.slice_n_asserts ?_
      | refine ld_ph_off 32 $hmPh $ph.slice_n_lemmas ?_))
  fsteps_straight"

private theorem bv64_table_offs (nS nSy nN : BitVec 32) :
    let symE : BitVec 64 := 64#64 + (BitVec.setWidth 64 nS <<< (4 : Nat))
    let nodeE : BitVec 64 := symE + (BitVec.setWidth 64 nSy <<< (4 : Nat))
    let poolE : BitVec 64 := nodeE + (BitVec.setWidth 64 nN <<< (4 : Nat))
    symE = BitVec.ofNat 64 (64 + 16 * nS.toNat) ∧
    nodeE = BitVec.ofNat 64 (64 + 16 * (nS.toNat + nSy.toNat)) ∧
    poolE = BitVec.ofNat 64 (64 + 16 * (nS.toNat + nSy.toNat + nN.toNat)) := by
  dsimp only
  have hsh (x : BitVec 32) :
      BitVec.setWidth 64 x <<< (4 : Nat) = BitVec.ofNat 64 (16 * x.toNat) :=
    (BitVec.shiftLeft_eq' (x := BitVec.setWidth 64 x) (y := 4#64)).symm.trans (bv32_sw64_shl4_eq x)
  have hadd (a b : Nat) : BitVec.ofNat 64 (64 + 16 * a) + BitVec.ofNat 64 (16 * b) =
      BitVec.ofNat 64 (64 + 16 * (a + b)) := by
    rw [← BitVec.ofNat_add, Nat.add_assoc, ← Nat.mul_add]
  rw [hsh nS, hsh nSy, hsh nN, ← BitVec.ofNat_add 64, hadd, hadd]; exact ⟨rfl, rfl, rfl⟩

private theorem prob_offs_and_fits {in0 : List UInt8} (hpf : RawProbFramed in0) :
    let ph := probHdrAt in0
    let lay := ph.toWire.layout
    let symE : BitVec 64 := 64#64 + (BitVec.setWidth 64 ph.n_sorts <<< (4 : Nat))
    let poolE : BitVec 64 :=
      (symE + (BitVec.setWidth 64 ph.n_syms <<< (4 : Nat))) +
        (BitVec.setWidth 64 ph.n_nodes <<< (4 : Nat))
    let litE : BitVec 64 :=
      ((poolE + (BitVec.setWidth 64 ph.n_pool <<< (2 : Nat))) + 7#64) &&& ~~~7#64
    let assertE : BitVec 64 := litE + (BitVec.setWidth 64 ph.n_lit <<< (3 : Nat))
    let lemmaE : BitVec 64 :=
      ((assertE + (BitVec.setWidth 64 ph.n_asserts <<< (2 : Nat))) + 7#64) &&& ~~~7#64
    64#64 = BitVec.ofNat 64 lay.sortOff ∧ symE = BitVec.ofNat 64 lay.symOff ∧
    poolE = BitVec.ofNat 64 lay.poolOff ∧ assertE = BitVec.ofNat 64 lay.assertOff ∧
    lemmaE = BitVec.ofNat 64 lay.lemmaOff ∧
    lay.sortOff + 16 * ph.toWire.nSorts.toNat ≤ in0.length ∧
    lay.symOff + 16 * ph.toWire.nSyms.toNat ≤ in0.length ∧
    4 * (lay.poolOff / 4) = lay.poolOff ∧
    4 * (lay.poolOff / 4 + ph.toWire.nPool.toNat) ≤ in0.length ∧
    4 * (lay.assertOff / 4) = lay.assertOff ∧
    4 * (lay.assertOff / 4 + ph.toWire.nAsserts.toNat) ≤ in0.length ∧
    4 * (lay.lemmaOff / 4) = lay.lemmaOff ∧
    4 * (lay.lemmaOff / 4 + ph.toWire.nLemmas.toNat) ≤ in0.length ∧
    ph.toWire.nAsserts.toNat < noneId.toNat ∧ ph.toWire.nLemmas.toNat < noneId.toNat := by
  dsimp only
  have hpb := probLayout_bounds hpf; dsimp only at hpb
  have htotLt : (probHdrAt in0).toWire.layout.totalBytes < 2 ^ 32 :=
    hpf.2.2.2.2.2.2.1 ▸ (probHdrAt in0).toWire.probBytes.toBitVec.isLt
  generalize probHdrAt in0 = ph at hpb htotLt ⊢
  rcases hpb with ⟨hsort, hsym, hnode, hpool, hpool4, hpoolLe, hlit, hass, hass4, hassLe,
    hlem, hlem4, hlemLe, _, htotLe⟩
  rcases bv64_table_offs ph.n_sorts ph.n_syms ph.n_nodes with ⟨hsymB, _, hpoolB⟩
  have hpBnd : ph.toWire.layout.poolOff < 2 ^ 38 :=
    hpool ▸ u32_poolOff_lt38 ph.n_sorts.isLt ph.n_syms.isLt ph.n_nodes.isLt
  have hlitB := bv64_align8_shl2_rw (n := ph.n_pool) (Nat.lt_trans hpBnd (by decide)) hlit
  have hlBnd : ph.toWire.layout.litOff < 2 ^ 39 := by
    rw [hlit]
    exact Nat.lt_of_le_of_lt (Nat.div_mul_le_self _ 8) (Nat.lt_of_lt_of_le (Nat.add_lt_add_right
      (Nat.add_lt_add hpBnd (Nat.mul_lt_mul_of_pos_left ph.n_pool.isLt (by decide : 0 < 4))) 7)
      (by decide))
  have hassB : BitVec.ofNat 64 ph.toWire.layout.litOff +
      (BitVec.setWidth 64 ph.n_lit <<< (3 : Nat)) = BitVec.ofNat 64 ph.toWire.layout.assertOff := by
    change BitVec.ofNat 64 _ + (BitVec.setWidth 64 ph.n_lit <<< 3#64) = _
    rw [bv32_sw64_shl3_eq, ← BitVec.ofNat_add, hass]; rfl
  have haBnd : ph.toWire.layout.assertOff < 2 ^ 40 := by
    rw [hass]
    exact Nat.lt_of_lt_of_le (Nat.add_lt_add hlBnd
      (Nat.mul_lt_mul_of_pos_left ph.n_lit.isLt (by decide : 0 < 8))) (by decide)
  have hlemB := bv64_align8_shl2_rw (n := ph.n_asserts) haBnd hlem
  have hlemTot := Nat.le_trans (Nat.le_add_right _ _) hlemLe
  have hassTot := Nat.le_trans hassLe hlemTot
  have hpoolTot := Nat.le_trans hpoolLe
    (Nat.le_trans (hass ▸ Nat.le_add_right _ _) (Nat.le_trans (Nat.le_add_right _ _) hassTot))
  have hpoolOnly := Nat.le_trans (Nat.le_add_right _ _) hpoolTot
  have hnodeLePool : ph.toWire.layout.nodeOff ≤ ph.toWire.layout.poolOff := by
    rw [hnode, hpool]; exact Nat.add_le_add_left (Nat.mul_le_mul_left 16 (Nat.le_add_right _ _)) 64
  have hsymAdd : ph.toWire.layout.symOff + 16 * ph.toWire.nSyms.toNat = ph.toWire.layout.nodeOff :=
    by rw [hsym, hnode, Nat.add_assoc, ← Nat.mul_add]
  have hsortAdd : ph.toWire.layout.sortOff + 16 * ph.toWire.nSorts.toNat =
      ph.toWire.layout.symOff := by rw [hsort, hsym]
  have h64Ass : 64 ≤ ph.toWire.layout.assertOff := Nat.le_trans (hpool ▸ Nat.le_add_right 64 _)
    (Nat.le_trans (Nat.le_trans (Nat.le_add_right _ _) hpoolLe) (hass ▸ Nat.le_add_right _ _))
  have hpM := mul4_div4 hpool4; have haM := mul4_div4 hass4; have hlM := mul4_div4 hlem4
  rw [hpoolB.trans (congrArg (BitVec.ofNat 64) hpool.symm),
    hsymB.trans (congrArg (BitVec.ofNat 64) hsym.symm), hlitB, hassB, hlemB, hsort]
  refine ⟨rfl, rfl, rfl, rfl, rfl,
    Nat.le_trans (hsortAdd ▸ Nat.le_trans (Nat.le_add_right _ _)
      (hsymAdd ▸ hnodeLePool)) (Nat.le_trans hpoolOnly htotLe),
    Nat.le_trans (hsymAdd ▸ hnodeLePool) (Nat.le_trans hpoolOnly htotLe),
    hpM, by rw [Nat.mul_add, hpM]; exact Nat.le_trans hpoolTot htotLe,
    haM, by rw [Nat.mul_add, haM]; exact Nat.le_trans hassTot htotLe,
    hlM, by rw [Nat.mul_add, hlM]; exact Nat.le_trans hlemLe htotLe,
    lt_noneId_of_off_mul4 h64Ass hassTot htotLt,
    lt_noneId_of_off_mul4 (Nat.le_trans h64Ass (Nat.le_trans (Nat.le_add_right _ _) hassLe))
      hlemLe htotLt⟩

private theorem cert_table_fits {cert : List UInt8} (hcf : RawCertFramed cert) :
    let ch := (certHdrAt cert).toWire
    let lay := ch.layout
    lay.sortXOff + 16 * ch.nSortsX.toNat ≤ cert.length ∧
    lay.symXOff + 16 * ch.nSymsX.toNat ≤ cert.length ∧
    4 * (lay.poolXOff / 4) = lay.poolXOff ∧
    4 * (lay.poolXOff / 4 + ch.nPoolX.toNat) ≤ cert.length := by
  dsimp only
  have hcb := certLayout_bounds hcf; dsimp only at hcb
  generalize certHdrAt cert = ch at hcb ⊢
  rcases hcb with ⟨hsortX, hsymX, hnodeX, hpoolX, hpoolX4, hpoolXLe, _, hstepX, _,
    hstepXLe, _, hauxLe, _, htotC⟩
  have hpoolTot := Nat.le_trans hpoolXLe (Nat.le_trans (hstepX ▸ Nat.le_add_right _ _)
    (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans hstepXLe (Nat.le_trans (Nat.le_add_right _ _)
      hauxLe))))
  have hpoolOnly := Nat.le_trans (Nat.le_add_right _ _) hpoolTot
  have hnodeLePool : ch.toWire.layout.nodeXOff ≤ ch.toWire.layout.poolXOff := by
    rw [hnodeX, hpoolX]
    exact Nat.add_le_add_left (Nat.mul_le_mul_left 16 (Nat.le_add_right _ _)) 64
  have hsymAdd : ch.toWire.layout.symXOff + 16 * ch.toWire.nSymsX.toNat =
      ch.toWire.layout.nodeXOff := by rw [hsymX, hnodeX, Nat.add_assoc, ← Nat.mul_add]
  have hpM := mul4_div4 hpoolX4
  refine ⟨Nat.le_trans ((by rw [hsortX, hsymX] : ch.toWire.layout.sortXOff +
      16 * ch.toWire.nSortsX.toNat = ch.toWire.layout.symXOff) ▸ Nat.le_trans (Nat.le_add_right _ _)
      (hsymAdd ▸ hnodeLePool)) (htotC ▸ hpoolOnly),
    Nat.le_trans (hsymAdd ▸ hnodeLePool) (htotC ▸ hpoolOnly),
    hpM, by rw [Nat.mul_add, hpM]; exact htotC ▸ hpoolTot⟩

private theorem obind_some {α β : Type} {x : Option α} {f : α → Option β} {y : β}
    (h : (x >>= f) = some y) : ∃ a, x = some a ∧ f a = some y := by
  cases x with | none => cases h | some a => exact ⟨a, rfl, h⟩

private theorem dagView_wf_of_tables_and_steps {p : Prob} {c : Cert}
    {allSorts : Array SmtSort} {allSyms : Array (SymKind × FunSig)}
    {allNodes : Array ValidNodeInfo}
    (hvt : ({ prob := p, cert := c } : DagView).validateTables? =
      some (allSorts, allSyms, allNodes))
    (hsteps : validateCertStepsLoop p c allNodes 0 #[] [] c.steps.toList = true) :
    ({ prob := p, cert := c } : DagView).Wf := by
  dsimp only [DagView.Wf, DagWf, checkDagWf]; dsimp only [DagView.validateTables?] at hvt
  cases hcf : c.wellFramedB
  · rw [hcf] at hvt; cases hvt
  · rw [hcf, ite_eq_right (by decide)] at hvt; rw [ite_eq_right (by decide)]
    rcases obind_some hvt with ⟨⟨pS, pSy, pN⟩, hvp, h1⟩
    rcases obind_some h1 with ⟨aS, hs, h2⟩
    rcases obind_some h2 with ⟨aSy, hsy, h3⟩
    rcases obind_some h3 with ⟨aN, hn, h4⟩
    rcases Prod.mk.inj (Option.some.inj h4) with ⟨rfl, hrest⟩
    rcases Prod.mk.inj hrest with ⟨rfl, rfl⟩
    rw [hvp]; dsimp only; rw [hs]; dsimp only; rw [hsy]; dsimp only; rw [hn]; exact hsteps

/-! ## 2. `cpc_validate_prob` (#33) & `cpc_validate_cert_core` (#34) WP Proofs -/

private c0_subexpr_slice! probS1 from cpc_validate_prob_body at []
  cut [kP1 at [after_call "cpc_check_sort_table", to_jnz, jnzF]]

public theorem cpc_validate_prob_wp (Γ : Env)
    (hHdr : Γ.Has "cpc_prob_hdr_ok" cpcProbHdrOkSpec)
    (hSort : Γ.Has "cpc_check_sort_table" cpcCheckSortTableSpec)
    (hSym : Γ.Has "cpc_check_sym_table" cpcCheckSymTableSpec)
    (hNode : Γ.Has "cpc_check_node_table" cpcCheckNodeTableSpec)
    (hBool : Γ.Has "cpc_check_bool_ids" cpcCheckBoolIdsSpec) :
    ∀ xs m Q X, cpcValidateProbSpec xs m Q X →
      Func.wp Γ cpc_validate_prob_body xs m Q X := by
  rintro ⟨in0Ptr, in0Len, ⟨⟩⟩ m Q X ⟨in0, R, hin0Len, hm, hQ⟩
  have herr0 : Q (0#64, ()) m := hQ 0#64 m (Or.inl rfl) hm (fun h => absurd h (by decide))
  fsplit_wp probS1_eq; refine wp_let_tail fun kP1 hkP1 => ?_; unfold probS1
  fsteps_straight; apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hHdr
  refine ⟨in0, R, hin0Len, hm, fun rH hrH01 hrHOk => wp_guard_rc1 herr0 hrH01 hrHOk fun h => ?_⟩
  rcases h with ⟨hin0Fit, hpf, hdt0⟩
  have hmPh := bytes_focus_probHdr hpf.1 (len_le64 hin0Fit) hm
  have hof := prob_offs_and_fits hpf; dsimp only at hof
  have hdagF : RawDagFramed false in0Ptr in0 in0Ptr [] :=
    ⟨hpf, hin0Fit, (ite_eq_right (by decide)).mpr ⟨rfl, rfl⟩⟩
  have hpfCopy := hpf; unfold RawProbFramed at hpfCopy
  generalize hphEq : probHdrAt in0 = ph at hmPh hpfCopy hof
  rcases hof with ⟨hsortB, hsymB, hpoolB, hassB, hlemB, hsortFit, hsymFit, hpoolM4, hpoolFit,
    hassM4, hassFit, hlemM4, hlemFit, hnAMax, hnLMax⟩
  rcases hpfCopy with ⟨_, _, _, hnSMax, hnSyMax, _, _, _, _, _, _⟩
  frecipe top_ld_ph hmPh ph; apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hSort
  refine ⟨in0Ptr, in0, ph.toWire.layout.sortOff, R, congrArg (in0Ptr + ·) hsortB, hin0Fit,
    by change 0 + ph.toWire.nSorts.toNat < _; rwa [Nat.zero_add], hsortFit, hm,
    fun rS hrS01 hrSOk => wp_guard_rc1 herr0 hrS01 hrSOk fun hSOk => ?_⟩
  have hSortOk : RawSortTableOk in0 (probHdrAt in0).toWire.layout.sortOff
      (probHdrAt in0).toWire.nSorts.toNat 0 := hphEq.symm ▸ hSOk
  rw [← hkP1]; frecipe top_ld_ph hmPh ph
  apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hSym
  refine ⟨in0Ptr, in0, ph.toWire.layout.symOff, ph.toWire.layout.poolOff / 4, R,
    congrArg (in0Ptr + ·) hsymB,
    congrArg (in0Ptr + ·) (hpoolB.trans (congrArg (BitVec.ofNat 64) hpoolM4.symm)), hin0Fit,
    by change 0 + ph.toWire.nSyms.toNat < _; rwa [Nat.zero_add], hsymFit, hpoolFit, hm,
    fun rSy hrSy01 hrSyOk => wp_guard_rc1 herr0 hrSy01 hrSyOk fun hSyO => ?_⟩
  have hSymOk : RawSymTableOk in0 (probHdrAt in0).toWire.layout.symOff
      (probHdrAt in0).toWire.nSyms.toNat 0 (probHdrAt in0).toWire.nSorts.toNat
      ((probHdrAt in0).toWire.layout.poolOff / 4) (probHdrAt in0).toWire.nPool.toNat :=
    hphEq.symm ▸ hSyO
  frecipe top_ld_ph hmPh ph; apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hNode
  refine ⟨in0, [], R, hdagF, hSortOk, hSymOk, by rw [hphEq]; rfl, hm,
    fun rN hrN01 hrNOk => wp_guard_rc1 herr0 hrN01 hrNOk fun hNOk => ?_⟩
  have hNodeOk : RawNodePrefixOk false in0 [] (probHdrAt in0).toWire.nNodes.toNat :=
    hphEq.symm ▸ hNOk
  have hNodeSorts : ∀ i < (probHdrAt in0).toWire.nNodes.toNat,
      (rawNodeRec in0 [] i).sort_id.toNat < (probHdrAt in0).toWire.nSorts.toNat := fun i hi => by
    have h1 := (hNodeOk i hi).1
    dsimp only [rawSortBound] at h1; rwa [ite_eq_right (by decide), Nat.zero_add] at h1
  frecipe top_ld_ph hmPh ph; apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hBool
  refine ⟨in0, ph.toWire.layout.assertOff / 4, R, hdagF, hNodeSorts, by rw [hphEq]; rfl,
    congrArg (in0Ptr + ·) (hassB.trans (congrArg (BitVec.ofNat 64) hassM4.symm)),
    hnAMax, hassFit, hm, fun rA hrA01 hrAOk => wp_guard_rc1 herr0 hrA01 hrAOk fun hAOk => ?_⟩
  have hAssOk : RawBoolIdsOk in0 ((probHdrAt in0).toWire.layout.assertOff / 4)
      (probHdrAt in0).toWire.nAsserts.toNat (probHdrAt in0).toWire.nNodes.toNat := hphEq.symm ▸ hAOk
  frecipe top_ld_ph hmPh ph; apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hBool
  refine ⟨in0, ph.toWire.layout.lemmaOff / 4, R, hdagF, hNodeSorts, by rw [hphEq]; rfl,
    congrArg (in0Ptr + ·) (hlemB.trans (congrArg (BitVec.ofNat 64) hlemM4.symm)),
    hnLMax, hlemFit, hm, fun rL hrL01 hrLOk => wp_guard_rc1 herr0 hrL01 hrLOk fun hLOk => ?_⟩
  have hLemOk : RawBoolIdsOk in0 ((probHdrAt in0).toWire.layout.lemmaOff / 4)
      (probHdrAt in0).toWire.nLemmas.toNat (probHdrAt in0).toWire.nNodes.toNat := hphEq.symm ▸ hLOk
  fsteps_straight
  have hvProb : RawProbValid in0 := ⟨hpf, hSortOk, hSymOk, hNodeOk, hAssOk, hLemOk, hdt0⟩
  exact hQ 1#64 m (Or.inr rfl) hm (fun _ => ⟨hin0Fit, hvProb, probValid_bridge hvProb⟩)

private c0_subexpr_slice! certCoreS1 from cpc_validate_cert_core_body at []
  cut [kC1 at [after_call "cpc_check_sort_table", to_jnz, jnzF]]

public theorem cpc_validate_cert_core_wp (Γ : Env)
    (hHdr : Γ.Has "cpc_cert_hdr_ok" cpcCertHdrOkSpec)
    (hSort : Γ.Has "cpc_check_sort_table" cpcCheckSortTableSpec)
    (hSym : Γ.Has "cpc_check_sym_table" cpcCheckSymTableSpec)
    (hNode : Γ.Has "cpc_check_node_table" cpcCheckNodeTableSpec) :
    ∀ xs m Q X, cpcValidateCertCoreSpec xs m Q X →
      Func.wp Γ cpc_validate_cert_core_body xs m Q X := by
  rintro ⟨in0Ptr, in0Len, certPtr, certLen, ⟨⟩⟩ m Q X
    ⟨in0, cert, R, _, hcertLen, hin0Fit, hvProb, hm, hQ⟩
  have herr0 : Q (0#64, ()) m := hQ 0#64 m (Or.inl rfl) hm (fun h => absurd h (by decide))
  have hmCertFront : (bytes certPtr cert ⋆ (bytes in0Ptr in0 ⋆ R)) m := by
    rw [sep_comm (bytes in0Ptr in0), sep_assoc] at hm; exact hm
  fsplit_wp certCoreS1_eq; refine wp_let_tail fun kC1 hkC1 => ?_; unfold certCoreS1
  fsteps_straight; apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hHdr
  refine ⟨cert, _, hcertLen, hmCertFront,
    fun rH hrH01 hrHOk => wp_guard_rc1 herr0 hrH01 hrHOk fun h => ?_⟩
  rcases h with ⟨hcertFit, hcf⟩
  rcases hvProb with ⟨hpf, hPSort, hPSym, hPNode, hPAss, hPLem, hdt0⟩
  have hmPh : (bytes in0Ptr (probHdrAt in0).toBytes ⋆
      (bytes (in0Ptr + 64#64) (in0.drop 64) ⋆ (bytes certPtr cert ⋆ R))) m :=
    bytes_focus_probHdr hpf.1 (len_le64 hin0Fit) (sep_assoc_r hm)
  have hmCh : (bytes certPtr (certHdrAt cert).toBytes ⋆
      (bytes (certPtr + 64#64) (cert.drop 64) ⋆ (bytes in0Ptr in0 ⋆ R))) m :=
    bytes_focus_certHdr hcf.1 (len_le64 hcertFit) hmCertFront
  have hcb := certLayout_bounds hcf; dsimp only at hcb
  have hcfits := cert_table_fits hcf; dsimp only at hcfits
  generalize hphEq : probHdrAt in0 = ph at hmPh
  generalize hchEq : certHdrAt cert = ch at hmCh hcb hcfits
  rcases hcb with ⟨hsortX, hsymX, _, hpoolX, _, _, _, _, _, _, _, _, _, _⟩
  rcases hcfits with ⟨hsortXFit, hsymXFit, hpoolXM4, hpoolXFit⟩
  fsteps_straight; refine ld_ph_off 8 hmPh ph.slice_n_sorts ?_
  fsteps_straight; refine ld_ch_off 8 hmCh ch.slice_n_sorts_x ?_; fguard_ok herr0 => htotSB
  fsteps_straight; refine ld_ph_off 12 hmPh ph.slice_n_syms ?_
  fsteps_straight; refine ld_ch_off 12 hmCh ch.slice_n_syms_x ?_; fguard_ok herr0 => htotSyB
  fsteps_straight; refine ld_ph_off 16 hmPh ph.slice_n_nodes ?_
  fsteps_straight; refine ld_ch_off 16 hmCh ch.slice_n_nodes_x ?_; fguard_ok herr0 => htotNB
  have hS := sum_u32_lt_noneId htotSB; have hSy := sum_u32_lt_noneId htotSyB
  have hN := sum_u32_lt_noneId htotNB
  have htotSBnd : (probHdrAt in0).toWire.nSorts.toNat + (certHdrAt cert).toWire.nSortsX.toNat <
      noneId.toNat := hphEq.symm ▸ hchEq.symm ▸ hS
  have htotSyBnd : (probHdrAt in0).toWire.nSyms.toNat + (certHdrAt cert).toWire.nSymsX.toNat <
      noneId.toNat := hphEq.symm ▸ hchEq.symm ▸ hSy
  have htotNBnd : (probHdrAt in0).toWire.nNodes.toNat + (certHdrAt cert).toWire.nNodesX.toNat <
      noneId.toNat := hphEq.symm ▸ hchEq.symm ▸ hN
  clear htotSB htotSyB htotNB
  have hdagT : RawDagFramed true in0Ptr in0 certPtr cert :=
    ⟨hpf, hin0Fit, ⟨hcf, hcertFit, htotSBnd, htotSyBnd, htotNBnd⟩⟩
  rcases bv64_table_offs ch.n_sorts_x ch.n_syms_x ch.n_nodes_x with ⟨hsymXB, _, hpoolXB⟩
  have hsymXPtr : (certPtr + 64#64) + (BitVec.setWidth 64 ch.n_sorts_x <<< (4 : Nat)) =
      certPtr + BitVec.ofNat 64 ch.toWire.layout.symXOff := by
    rw [BitVec.add_assoc, hsymXB]; exact congrArg (certPtr + BitVec.ofNat 64 ·) hsymX.symm
  have hpoolXPtr : ((certPtr + 64#64) + (BitVec.setWidth 64 ch.n_sorts_x <<< (4 : Nat)) +
      (BitVec.setWidth 64 ch.n_syms_x <<< (4 : Nat))) +
      (BitVec.setWidth 64 ch.n_nodes_x <<< (4 : Nat)) =
      certPtr + BitVec.ofNat 64 ch.toWire.layout.poolXOff := by
    rw [BitVec.add_assoc certPtr, BitVec.add_assoc certPtr, BitVec.add_assoc certPtr, hpoolXB]
    exact congrArg (certPtr + BitVec.ofNat 64 ·) hpoolX.symm
  fsteps_straight; refine ld_ph_off 8 hmPh ph.slice_n_sorts ?_
  fsteps_straight; refine ld_ch_off 8 hmCh ch.slice_n_sorts_x ?_
  fsteps_straight; refine ld_ch_off 8 hmCh ch.slice_n_sorts_x ?_
  fsteps_straight; refine ld_ch_off 12 hmCh ch.slice_n_syms_x ?_
  fsteps_straight; refine ld_ch_off 16 hmCh ch.slice_n_nodes_x ?_
  fsteps_straight; refine ld_ch_off 8 hmCh ch.slice_n_sorts_x ?_
  fsteps_straight; refine ld_ph_off 8 hmPh ph.slice_n_sorts ?_
  fsteps_straight; apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hSort
  refine ⟨certPtr, cert, ch.toWire.layout.sortXOff, _,
    congrArg (certPtr + BitVec.ofNat 64 ·) hsortX.symm, hcertFit, hS, hsortXFit, hmCertFront,
    fun rS hrS01 hrSOk => wp_guard_rc1 herr0 hrS01 hrSOk fun hSOk => ?_⟩
  have hSortXOk : RawSortTableOk cert (certHdrAt cert).toWire.layout.sortXOff
      (certHdrAt cert).toWire.nSortsX.toNat (probHdrAt in0).toWire.nSorts.toNat :=
    hphEq.symm ▸ hchEq.symm ▸ hSOk
  rw [← hkC1]
  fsteps_straight; refine ld_ch_off 12 hmCh ch.slice_n_syms_x ?_
  fsteps_straight; refine ld_ph_off 12 hmPh ph.slice_n_syms ?_
  fsteps_straight; refine ld_ch_off 20 hmCh ch.slice_n_pool_x ?_; fsteps_straight
  have htotSNat : (ph.n_sorts + ch.n_sorts_x).toNat =
      (probHdrAt in0).toWire.nSorts.toNat + (certHdrAt cert).toWire.nSortsX.toNat := by
    rw [BitVec.toNat_add, Nat.mod_eq_of_lt (Nat.lt_trans hS (by decide)), ← hphEq, ← hchEq]; rfl
  apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hSym
  refine ⟨certPtr, cert, ch.toWire.layout.symXOff, ch.toWire.layout.poolXOff / 4, _,
    hsymXPtr, hpoolXPtr.trans (congrArg (certPtr + BitVec.ofNat 64 ·) hpoolXM4.symm), hcertFit,
    hSy, hsymXFit, hpoolXFit, hmCertFront,
    fun rSy hrSy01 hrSyOk => wp_guard_rc1 herr0 hrSy01 hrSyOk fun hSyO => ?_⟩
  have hSymXOk : RawSymTableOk cert (certHdrAt cert).toWire.layout.symXOff
      (certHdrAt cert).toWire.nSymsX.toNat (probHdrAt in0).toWire.nSyms.toNat
      ((probHdrAt in0).toWire.nSorts.toNat + (certHdrAt cert).toWire.nSortsX.toNat)
      ((certHdrAt cert).toWire.layout.poolXOff / 4) (certHdrAt cert).toWire.nPoolX.toNat := by
    rw [htotSNat, ← hphEq, ← hchEq] at hSyO; exact hSyO
  fsteps_straight; refine ld_ch_off 16 hmCh ch.slice_n_nodes_x ?_
  fsteps_straight; apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hNode
  refine ⟨in0, cert, R, hdagT, hPSort, hPSym, ⟨by rw [hchEq]; rfl, hPNode, hSortXOk, hSymXOk⟩, hm,
    fun rN hrN01 hrNOk => wp_guard_rc1 herr0 hrN01 hrNOk fun hNOk => ?_⟩
  have hNodeXOk : RawNodePrefixOk true in0 cert (certHdrAt cert).toWire.nNodesX.toNat :=
    hchEq.symm ▸ hNOk
  fsteps_straight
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
  dsimp only [Func.wp, cpc_validate_cert_body]
  fsteps_straight; apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hProb
  refine ⟨in0, bytes certPtr cert ⋆ R, hin0Len, sep_assoc_r hm, fun rP m1 hrP01 hm1 hrPOk =>
    wp_guard_rc1 (hQ 0#64 m1 (Or.inl rfl) (sep_assoc_l hm1) (fun h => absurd h (by decide)))
      hrP01 hrPOk fun h => ?_⟩
  rcases h with ⟨hin0Fit, hvProb, _⟩
  fsteps_straight; apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hCore
  refine ⟨in0, cert, R, hin0Len, hcertLen, hin0Fit, hvProb, sep_assoc_l hm1,
    fun rC m2 hrC01 hm2 hrCOk => ?_⟩
  fsteps_straight; refine hQ rC m2 hrC01 hm2 fun h1 => ?_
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
  dsimp only [Func.wp, cpc_validate_dag_body]
  fsteps_straight; apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hProb
  refine ⟨in0, bytes certPtr cert ⋆ region workPtr workLen.toNat ⋆ R, hin0Len,
    sep_assoc4_r hm, fun rP m1 hrP01 hm1 hrPOk =>
      wp_guard_rc1 (hQ 0#64 m1 (Or.inl rfl) (fun _ => sep_assoc4_l hm1)
        (fun h => absurd h (by decide))) hrP01 hrPOk fun h => ?_⟩
  rcases h with ⟨hin0Fit, hvProb, _⟩
  fsteps_straight; apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hCore
  refine ⟨in0, cert, region workPtr workLen.toNat ⋆ R, hin0Len, hcertLen, hin0Fit, hvProb,
    sep_assoc_r (sep_assoc4_l hm1), fun rC m2 hrC01 hm2 hrCOk =>
      wp_guard_rc1 (hQ 0#64 m2 (Or.inl rfl) (fun _ => sep_assoc_l hm2)
        (fun h => absurd h (by decide))) hrC01 hrCOk fun h => ?_⟩
  rcases h with ⟨hcertFit, hvCert, p, rom, c, aS, aSy, aN, hsp, hdc, hpwf, hvt, hsb, hqf⟩
  have hdagT : RawDagFramed true in0Ptr in0 certPtr cert :=
    ⟨hvCert.1.1, hin0Fit, ⟨hvCert.2.1, hcertFit, hvCert.2.2.1, hvCert.2.2.2.1, hvCert.2.2.2.2.1⟩⟩
  fsteps_straight; apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hCarve
  refine ⟨in0, cert, p, rom, c, R, hin0Len, hcertLen, hdagT, hsp, hdc, sep_assoc_l hm2,
    fun rW m3 hrW01 hW0 hW1 => wp_guard_nz (fun hz => hW0 hz ▸ hQ 0#64 m2 (Or.inl rfl)
      (fun _ => sep_assoc_l hm2) (fun h => absurd h (by decide))) fun hrWNe => ?_⟩
  fsteps_straight; apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hSteps
  refine ⟨in0Ptr, in0Len, certPtr, certLen, workLen, in0, cert, p, rom, c,
    aS, aSy, aN, R, hdagT, hvCert, hsp, hdc, hvt, hW1 (hrW01.resolve_left hrWNe),
    fun rS m4 hrS01 hS0 hS1 => wp_guard_nz (fun hz => hQ 0#64 m4 (Or.inl rfl)
      (fun _ => hS0 hz) (fun h => absurd h (by decide))) fun hrSNe => ?_⟩
  rcases hS1 (hrS01.resolve_left hrSNe) with ⟨hstepsOk, hmReady4⟩; fsteps_straight
  have hdwf := dagView_wf_of_tables_and_steps hvt hstepsOk
  exact hQ 1#64 m4 (Or.inr rfl) (fun h => absurd h (by decide))
    (fun _ => ⟨p, rom, c, hsp, hdc, hpwf, hdwf, ⟨hdwf, hsb⟩, hqf, ⟨hdagT, hvCert⟩, hmReady4⟩)

end LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Validate
