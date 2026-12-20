/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Validate.Cert
public import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Validate.ExtBase
public import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Validate.ExtDt
public import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Validate.ExtNode
public import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Validate.ExtBridge
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalcExt.SubExpr
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard

/-!
# Mode-Parameterized Pass-1 Validator Entrypoints & 66-Fn `ModuleOk` (`Validate.Ext`)

Proves `<= std3` (`set_option framecalc.check true`) WP soundness for the 4 top-level
mode-parameterized validator functions:
- `cpc_validate_prob_mode`
- `cpc_validate_cert_core_mode`
- `cpc_validate_cert_mode`
- `cpc_validate_dag_sundance` (`CPC_MODE_SUNDANCE = 7#64`)

and assembles the closed 66-function `ModuleOk cpcValidateExtEnv cpcValidateExtMod`,
`cpcValidateExtUnit : QbeUnit`, `@[interp_realization] cpcValidateExtInterpReal`, and
compile-time `#assert_std3` axiom audits.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Validate

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Ext LeanQbe.T.Native
open LeanQbe.T.Examples.Cpc.SmtLib2 LeanQbe.T.Examples.Cpc.Wire LeanQbe.T.Examples.Cpc.Dag
open LeanQbe.T.Examples.Cpc.CheckCore.Src LeanQbe.T.Examples.Cpc.CheckCore.Src.Validate
open LeanQbe.T.Examples.Cpc.CheckCore.Src.ValidateExt
open LeanQbe.T.Examples.Cpc.CheckCore.Spec LeanQbe.T.Examples.Cpc.CheckCore.Spec.Validate
open LeanQbe.T.Examples.Cpc.CheckCore.Spec.ValidateExt
open LeanQbe.T.Examples.Cpc.CheckCore.Proofs
open scoped LeanQbe.T.FC

/-! ## 1. Compact Header-Load, Guard, Slicing, & Offset Helpers -/

private theorem wp_let_tail {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64} {α : Type}
    {f : α → Expr Val Cont [i64]} {a : α}
    (h : ∀ k, a = k → wp Γ Q X (f k) m) : wp Γ Q X (f a) m := h a rfl
private theorem sep_assoc_r {P Q R : Mem 64 → Prop} {m : Mem 64} (h : (P ⋆ Q ⋆ R) m) :
    (P ⋆ (Q ⋆ R)) m := by rw [← sep_assoc]; exact h
private theorem sep_assoc_l {P Q R : Mem 64 → Prop} {m : Mem 64} (h : (P ⋆ (Q ⋆ R)) m) :
    (P ⋆ Q ⋆ R) m := by rw [sep_assoc]; exact h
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

private theorem wp_guard_rc1 {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {r : BitVec 64} {P : Prop} {k : Expr Val Cont [i64]} {hcmp : Ty.bool = i64.mask}
    (herr0 : Q (0#64, ()) m) (hr01 : r = 0#64 ∨ r = 1#64) (hOk : r = 1#64 → P)
    (hk : P → wp Γ Q X k m) :
    wp Γ Q X (.let_ { sig := [i64, i64], code := .cmp .eq i64 .bool hcmp,
                      args := (.var r, .imm 0, ()) }
      fun b => .jnz (.var b.1) (.ret (.imm 0, ())) k) m := by
  fsteps_straight
  refine wp_jnz_split' (fun _ => herr0) fun hf =>
    hk (hOk (hr01.resolve_left (beq_eq_false_iff_ne.mp (by simpa [Val, i64] using hf))))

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

local fc_recipe! ext_ld_ph (hmPh ph) := "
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

private theorem prob_offs_mode_fits {in0 : List UInt8} (hpf : RawProbFramed in0) :
    let ph := probHdrAt in0
    let lay := ph.toWire.layout
    let poolE : BitVec 64 := 64#64 +
      ((BitVec.setWidth 64 ph.n_sorts + BitVec.setWidth 64 ph.n_syms +
        BitVec.setWidth 64 ph.n_nodes) <<< (4 : Nat))
    let litE : BitVec 64 :=
      ((poolE + (BitVec.setWidth 64 ph.n_pool <<< (2 : Nat))) + 7#64) &&& ~~~7#64
    let assertE : BitVec 64 := litE + (BitVec.setWidth 64 ph.n_lit <<< (3 : Nat))
    let lemmaE : BitVec 64 :=
      ((assertE + (BitVec.setWidth 64 ph.n_asserts <<< (2 : Nat))) + 7#64) &&& ~~~7#64
    64#64 = BitVec.ofNat 64 lay.sortOff ∧ assertE = BitVec.ofNat 64 lay.assertOff ∧
    lemmaE = BitVec.ofNat 64 lay.lemmaOff ∧
    lay.sortOff + 16 * ph.toWire.nSorts.toNat ≤ in0.length ∧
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
  rcases hpb with ⟨hsort, hsym, hnode, hpool, _, hpoolLe, hlit, hass, hass4, hassLe,
    hlem, hlem4, hlemLe, _, htotLe⟩
  have hpoolB : (64#64 : BitVec 64) + ((BitVec.setWidth 64 ph.n_sorts +
      BitVec.setWidth 64 ph.n_syms + BitVec.setWidth 64 ph.n_nodes) <<< (4 : Nat)) =
      BitVec.ofNat 64 ph.toWire.layout.poolOff :=
    (bv64_hdr_off3_eq ph.n_sorts ph.n_syms ph.n_nodes).trans (congrArg (BitVec.ofNat 64) hpool.symm)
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
  have hpoolOnly := Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans hpoolLe
    (Nat.le_trans (hass ▸ Nat.le_add_right _ _) (Nat.le_trans (Nat.le_add_right _ _) hassTot)))
  have hsortLePool : ph.toWire.layout.sortOff + 16 * ph.toWire.nSorts.toNat ≤
      ph.toWire.layout.poolOff := by
    rw [hsort, hpool]
    exact Nat.add_le_add_left (Nat.mul_le_mul_left 16
      (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))) 64
  have h64Ass : 64 ≤ ph.toWire.layout.assertOff := Nat.le_trans (hpool ▸ Nat.le_add_right 64 _)
    (Nat.le_trans (Nat.le_trans (Nat.le_add_right _ _) hpoolLe) (hass ▸ Nat.le_add_right _ _))
  have haM := mul4_div4 hass4; have hlM := mul4_div4 hlem4
  rw [hpoolB, hlitB, hassB, hlemB, hsort]
  refine ⟨rfl, rfl, rfl, Nat.le_trans hsortLePool (Nat.le_trans hpoolOnly htotLe),
    haM, by rw [Nat.mul_add, haM]; exact Nat.le_trans hassTot htotLe,
    hlM, by rw [Nat.mul_add, hlM]; exact Nat.le_trans hlemLe htotLe,
    lt_noneId_of_off_mul4 h64Ass hassTot htotLt,
    lt_noneId_of_off_mul4 (Nat.le_trans h64Ass (Nat.le_trans (Nat.le_add_right _ _) hassLe))
      hlemLe htotLt⟩

private theorem cert_sortX_fit {cert : List UInt8} (hcf : RawCertFramed cert) :
    let ch := (certHdrAt cert).toWire
    ch.layout.sortXOff = 64 ∧ ch.layout.sortXOff + 16 * ch.nSortsX.toNat ≤ cert.length := by
  dsimp only; have hcb := certLayout_bounds hcf; dsimp only at hcb
  rcases hcb with ⟨hsortX, _, _, hpoolX, _, hpoolXLe, _, hstepX, _, hstepXLe, _, hauxLe, _, htotC⟩
  have hpoolOnly := Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans hpoolXLe
    (Nat.le_trans (hstepX ▸ Nat.le_add_right _ _) (Nat.le_trans (Nat.le_add_right _ _)
      (Nat.le_trans hstepXLe (Nat.le_trans (Nat.le_add_right _ _) hauxLe)))))
  refine ⟨hsortX, Nat.le_trans ?_ (htotC ▸ hpoolOnly)⟩
  rw [hsortX, hpoolX]
  exact Nat.add_le_add_left (Nat.mul_le_mul_left 16
    (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))) 64

/-! ## 2. `cpc_validate_prob_mode` & `cpc_validate_cert_core_mode` WP Proofs -/

private c0_subexpr_slice! probModeS1 from cpc_validate_prob_mode_body at []
  cut [kPM1 at [to_jnz, jnzF, after_call "cpc_check_sort_table_mode", to_jnz, jnzF]]

public theorem cpc_validate_prob_mode_wp (Γ : Env)
    (hBaseProb : Γ.Has "cpc_validate_prob" cpcValidateProbSpec)
    (hHdrM : Γ.Has "cpc_prob_hdr_ok_mode" cpcProbHdrOkModeSpec)
    (hSortM : Γ.Has "cpc_check_sort_table_mode" cpcCheckSortTableModeSpec)
    (hSymM : Γ.Has "cpc_check_sym_table_mode" cpcCheckSymTableModeSpec)
    (hDt : Γ.Has "cpc_validate_dt" cpcValidateDtSpec)
    (hNodeM : Γ.Has "cpc_check_node_table_mode" cpcCheckNodeTableModeSpec)
    (hBool : Γ.Has "cpc_check_bool_ids" cpcCheckBoolIdsSpec) :
    ∀ xs m Q X, cpcValidateProbModeSpec xs m Q X →
      Func.wp Γ cpc_validate_prob_mode_body xs m Q X := by
  rintro ⟨in0Ptr, in0Len, mode, ⟨⟩⟩ m Q X ⟨in0, R, hin0Len, hm, hQ⟩
  have herr0 : Q (0#64, ()) m := hQ 0#64 m (Or.inl rfl) hm (fun h => absurd h (by decide))
  fsplit_wp probModeS1_eq; refine wp_let_tail fun kPM1 hkPM1 => ?_; unfold probModeS1
  fguard_split hm0 hmodeNe0
  · subst hm0
    fsteps_straight; apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hBaseProb
    refine ⟨in0, R, hin0Len, hm, fun r m' hr01 hm' h1 => ?_⟩
    fsteps_straight; exact hQ r m' hr01 hm' fun hEq1 => by
      rcases h1 hEq1 with ⟨hin0Fit, hvProb, _⟩
      have hvm : RawProbValidMode 0#64 in0 := (ite_eq_left rfl).mpr hvProb
      rcases probValidMode_bridge hvm with ⟨p, rom, hsp, hnoRom, hdtWf, hvt⟩
      exact ⟨hin0Fit, hvm, p, rom, hsp, hnoRom, hdtWf, hvt⟩
  · fsteps_straight; apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hHdrM
    refine ⟨in0, R, hin0Len, hm, fun rH hrH01 hrHOk => wp_guard_rc1 herr0 hrH01 hrHOk fun h => ?_⟩
    rcases h with ⟨hin0Fit, hpfm⟩
    have hpf := hpfm.1
    have hmPh := bytes_focus_probHdr hpf.1 (len_le64 hin0Fit) hm
    have hof := prob_offs_mode_fits hpf; dsimp only at hof
    have hdagF : RawDagFramed false in0Ptr in0 in0Ptr [] :=
      ⟨hpf, hin0Fit, (ite_eq_right (by decide)).mpr ⟨rfl, rfl⟩⟩
    have hdagFm : RawDagFramedMode mode false in0Ptr in0 in0Ptr [] := ⟨hdagF, hpfm.2⟩
    have hpfCopy := hpf; unfold RawProbFramed at hpfCopy
    generalize hphEq : probHdrAt in0 = ph at hmPh hof hpfCopy
    rcases hof with ⟨hsortB, hassB, hlemB, hsortFit, hassM4, hassFit, hlemM4, hlemFit,
      hnAMax, hnLMax⟩
    rcases hpfCopy with ⟨_, _, _, hnSMax, _, _, _, _, _, _, _⟩
    frecipe ext_ld_ph hmPh ph
    apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hSortM
    refine ⟨in0Ptr, in0, ph.toWire.layout.sortOff, R, congrArg (in0Ptr + ·) hsortB, hin0Fit,
      hsortFit, by change 0 + ph.toWire.nSorts.toNat < _; rwa [Nat.zero_add], hm,
      fun rS hrS01 hrSOk => wp_guard_rc1 herr0 hrS01 hrSOk fun hSOk => ?_⟩
    have hSortOk : RawSortTableOkMode mode in0 (probHdrAt in0).toWire.layout.sortOff
        (probHdrAt in0).toWire.nSorts.toNat 0 := hphEq.symm ▸ hSOk
    rw [← hkPM1]
    fsteps_straight; apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hSymM
    refine ⟨in0, [], R, hdagFm, hm,
      fun rSy hrSy01 hrSyOk => wp_guard_rc1 herr0 hrSy01 hrSyOk fun hSyO => ?_⟩
    have hSymOk : RawSymTableOkMode mode in0 (probHdrAt in0).toWire.layout.symOff
        (probHdrAt in0).toWire.nSyms.toNat 0 (probHdrAt in0).toWire.nSorts.toNat
        ((probHdrAt in0).toWire.layout.poolOff / 4) (probHdrAt in0).toWire.nPool.toNat :=
      (ite_eq_right (by decide)).mp hSyO
    fsteps_straight
    refine wp_join0_same (modeAllowDtQuant mode = true → RawDtTableOk in0) (fun _ hDtOk => ?_)
      (fun _ hJDt => by
        fguard_split _ h0
        · fsteps_straight; apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hDt
          refine ⟨mode, in0, R, hpfm, hin0Fit, hSortOk, hSymOk, hm,
            fun rD hrD01 hrDOk => wp_guard_rc1 herr0 hrD01 hrDOk fun hd => ?_⟩
          fsteps_straight; exact hJDt (fun _ => hd)
        · fsteps_straight
          exact hJDt (fun h => by
            dsimp only [modeAllowDtQuant] at h; rw [h0] at h; exact absurd h (by decide)))
    frecipe ext_ld_ph hmPh ph; apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hNodeM
    refine ⟨in0, [], R, hmodeNe0, hdagFm, hSortOk, hSymOk,
      (ite_eq_right (by decide)).mpr (by rw [hphEq]; rfl), hm,
      fun rN hrN01 hrNOk => wp_guard_rc1 herr0 hrN01 hrNOk fun hNOk => ?_⟩
    have hNodeOk : RawNodePrefixOkMode mode false in0 [] (probHdrAt in0).toWire.nNodes.toNat :=
      hphEq.symm ▸ hNOk
    have hNodesSortLt : ∀ i < (probHdrAt in0).toWire.nNodes.toNat,
        (rawNodeRec in0 [] i).sort_id.toNat < (probHdrAt in0).toWire.nSorts.toNat := fun i hi => by
      have h1 := hNodeOk i hi
      rw [ite_eq_right (by decide), Nat.zero_add] at h1
      have h2 := ((ite_eq_right hmodeNe0).mp h1).1
      dsimp only [rawSortBound] at h2; rwa [ite_eq_right (by decide)] at h2
    frecipe ext_ld_ph hmPh ph; apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hBool
    refine ⟨in0, ph.toWire.layout.assertOff / 4, R, hdagF, hNodesSortLt, by rw [hphEq]; rfl,
      congrArg (in0Ptr + ·) (hassB.trans (congrArg (BitVec.ofNat 64) hassM4.symm)),
      hnAMax, hassFit, hm, fun rA hrA01 hrAOk => wp_guard_rc1 herr0 hrA01 hrAOk fun hAOk => ?_⟩
    have hAssOk : RawBoolIdsOk in0 ((probHdrAt in0).toWire.layout.assertOff / 4)
        (probHdrAt in0).toWire.nAsserts.toNat (probHdrAt in0).toWire.nNodes.toNat :=
      hphEq.symm ▸ hAOk
    frecipe ext_ld_ph hmPh ph; apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hBool
    refine ⟨in0, ph.toWire.layout.lemmaOff / 4, R, hdagF, hNodesSortLt, by rw [hphEq]; rfl,
      congrArg (in0Ptr + ·) (hlemB.trans (congrArg (BitVec.ofNat 64) hlemM4.symm)),
      hnLMax, hlemFit, hm, fun rL hrL01 hrLOk => wp_guard_rc1 herr0 hrL01 hrLOk fun hLOk => ?_⟩
    have hLemOk : RawBoolIdsOk in0 ((probHdrAt in0).toWire.layout.lemmaOff / 4)
        (probHdrAt in0).toWire.nLemmas.toNat (probHdrAt in0).toWire.nNodes.toNat :=
      hphEq.symm ▸ hLOk
    fsteps_straight
    have hvProbM : RawProbValidMode mode in0 :=
      (ite_eq_right hmodeNe0).mpr ⟨hpfm, hSortOk, hSymOk, hDtOk, hNodeOk, hAssOk, hLemOk⟩
    rcases probValidMode_bridge hvProbM with ⟨p, rom, hsp, hnoRom, hdtWf, hvt⟩
    exact hQ 1#64 m (Or.inr rfl) hm (fun _ => ⟨hin0Fit, hvProbM, p, rom, hsp, hnoRom, hdtWf, hvt⟩)

private c0_subexpr_slice! certCoreModeS1 from cpc_validate_cert_core_mode_body at []
  cut [kCM1 at [to_jnz, jnzF, after_call "cpc_check_sort_table_mode", to_jnz, jnzF]]

public theorem cpc_validate_cert_core_mode_wp (Γ : Env)
    (hBaseCore : Γ.Has "cpc_validate_cert_core" cpcValidateCertCoreSpec)
    (hHdr : Γ.Has "cpc_cert_hdr_ok" cpcCertHdrOkSpec)
    (hSortM : Γ.Has "cpc_check_sort_table_mode" cpcCheckSortTableModeSpec)
    (hSymM : Γ.Has "cpc_check_sym_table_mode" cpcCheckSymTableModeSpec)
    (hNodeM : Γ.Has "cpc_check_node_table_mode" cpcCheckNodeTableModeSpec) :
    ∀ xs m Q X, cpcValidateCertCoreModeSpec xs m Q X →
      Func.wp Γ cpc_validate_cert_core_mode_body xs m Q X := by
  rintro ⟨in0Ptr, in0Len, certPtr, certLen, mode, ⟨⟩⟩ m Q X
    ⟨in0, cert, R, hin0Len, hcertLen, hin0Fit, hvProbM, hm, hQ⟩
  have herr0 : Q (0#64, ()) m := hQ 0#64 m (Or.inl rfl) hm (fun h => absurd h (by decide))
  fsplit_wp certCoreModeS1_eq; refine wp_let_tail fun kCM1 hkCM1 => ?_; unfold certCoreModeS1
  fguard_split hm0 hmodeNe0
  · subst hm0
    have hvP : RawProbValid in0 := (ite_eq_left rfl).mp hvProbM
    fsteps_straight; apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hBaseCore
    refine ⟨in0, cert, R, hin0Len, hcertLen, hin0Fit, hvP, hm, fun r m' hr01 hm' h1 => ?_⟩
    fsteps_straight; exact hQ r m' hr01 hm' fun hEq1 => by
      rcases h1 hEq1 with ⟨hcertFit, hvCert, _⟩
      exact ⟨hcertFit, (ite_eq_left rfl).mpr hvCert⟩
  · have hmCertFront : (bytes certPtr cert ⋆ (bytes in0Ptr in0 ⋆ R)) m := by
      rw [sep_comm (bytes in0Ptr in0), sep_assoc] at hm; exact hm
    fsteps_straight; apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hHdr
    refine ⟨cert, _, hcertLen, hmCertFront,
      fun rH hrH01 hrHOk => wp_guard_rc1 herr0 hrH01 hrHOk fun h => ?_⟩
    rcases h with ⟨hcertFit, hcf⟩
    rcases (ite_eq_right hmodeNe0).mp hvProbM with ⟨hpfm, hPSort, hPSym, _, hPNode, _, _⟩
    have hpf := hpfm.1
    have hmPh : (bytes in0Ptr (probHdrAt in0).toBytes ⋆
        (bytes (in0Ptr + 64#64) (in0.drop 64) ⋆ (bytes certPtr cert ⋆ R))) m :=
      bytes_focus_probHdr hpf.1 (len_le64 hin0Fit) (sep_assoc_r hm)
    have hmCh : (bytes certPtr (certHdrAt cert).toBytes ⋆
        (bytes (certPtr + 64#64) (cert.drop 64) ⋆ (bytes in0Ptr in0 ⋆ R))) m :=
      bytes_focus_certHdr hcf.1 (len_le64 hcertFit) hmCertFront
    have hcfits := cert_sortX_fit hcf; dsimp only at hcfits
    generalize hphEq : probHdrAt in0 = ph at hmPh
    generalize hchEq : certHdrAt cert = ch at hmCh hcfits
    rcases hcfits with ⟨hsortX, hsortXFit⟩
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
    have hdagTm : RawDagFramedMode mode true in0Ptr in0 certPtr cert := ⟨hdagT, hpfm.2⟩
    fsteps_straight; refine ld_ch_off 8 hmCh ch.slice_n_sorts_x ?_
    fsteps_straight; refine ld_ph_off 8 hmPh ph.slice_n_sorts ?_
    fsteps_straight; apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hSortM
    refine ⟨certPtr, cert, ch.toWire.layout.sortXOff, _,
      congrArg (certPtr + BitVec.ofNat 64 ·) hsortX.symm, hcertFit, hsortXFit, hS, hmCertFront,
      fun rS hrS01 hrSOk => wp_guard_rc1 herr0 hrS01 hrSOk fun hSOk => ?_⟩
    have hSortXOk : RawSortTableOkMode mode cert (certHdrAt cert).toWire.layout.sortXOff
        (certHdrAt cert).toWire.nSortsX.toNat (probHdrAt in0).toWire.nSorts.toNat :=
      hphEq.symm ▸ hchEq.symm ▸ hSOk
    rw [← hkCM1]
    fsteps_straight; apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hSymM
    refine ⟨in0, cert, R, hdagTm, by change (cpcBufs true _ _ _ _ ⋆ R) m; exact hm,
      fun rSy hrSy01 hrSyOk => wp_guard_rc1 herr0 hrSy01 hrSyOk fun hSyO => ?_⟩
    have hSymXOk : RawSymTableOkMode mode cert (certHdrAt cert).toWire.layout.symXOff
        (certHdrAt cert).toWire.nSymsX.toNat (probHdrAt in0).toWire.nSyms.toNat
        ((probHdrAt in0).toWire.nSorts.toNat + (certHdrAt cert).toWire.nSortsX.toNat)
        ((certHdrAt cert).toWire.layout.poolXOff / 4) (certHdrAt cert).toWire.nPoolX.toNat :=
      (ite_eq_left (by decide)).mp hSyO
    fsteps_straight; refine ld_ch_off 16 hmCh ch.slice_n_nodes_x ?_
    fsteps_straight; apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hNodeM
    refine ⟨in0, cert, R, hmodeNe0, hdagTm, hPSort, hPSym,
      ⟨by rw [hchEq]; rfl, hPNode, hSortXOk, hSymXOk⟩,
      by change (cpcBufs true _ _ _ _ ⋆ R) m; exact hm,
      fun rN hrN01 hrNOk => wp_guard_rc1 herr0 hrN01 hrNOk fun hNOk => ?_⟩
    have hNodeXOk : RawNodePrefixOkMode mode true in0 cert (certHdrAt cert).toWire.nNodesX.toNat :=
      hchEq.symm ▸ hNOk
    fsteps_straight
    exact hQ 1#64 m (Or.inr rfl) hm (fun _ => ⟨hcertFit, (ite_eq_right hmodeNe0).mpr
      ⟨hvProbM, hcf, htotSBnd, htotSyBnd, htotNBnd, hSortXOk, hSymXOk, hNodeXOk⟩⟩)

/-! ## 3. `cpc_validate_cert_mode` & `cpc_validate_dag_sundance` WP Proofs -/

public theorem cpc_validate_cert_mode_wp (Γ : Env)
    (hProbM : Γ.Has "cpc_validate_prob_mode" cpcValidateProbModeSpec)
    (hCoreM : Γ.Has "cpc_validate_cert_core_mode" cpcValidateCertCoreModeSpec) :
    ∀ xs m Q X, cpcValidateCertModeSpec xs m Q X →
      Func.wp Γ cpc_validate_cert_mode_body xs m Q X := by
  rintro ⟨in0Ptr, in0Len, certPtr, certLen, mode, ⟨⟩⟩ m Q X
    ⟨in0, cert, R, hin0Len, hcertLen, hm, hQ⟩
  dsimp only [Func.wp, cpc_validate_cert_mode_body]
  fsteps_straight; apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hProbM
  refine ⟨in0, bytes certPtr cert ⋆ R, hin0Len, sep_assoc_r hm, fun rP m1 hrP01 hm1 hrPOk =>
    wp_guard_rc1 (hQ 0#64 m1 (Or.inl rfl) (sep_assoc_l hm1) (fun h => absurd h (by decide)))
      hrP01 hrPOk fun h => ?_⟩
  rcases h with ⟨hin0Fit, hvProbM, p, rom, hsp, hnoRom, hdtWf, hvt⟩
  fsteps_straight; apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hCoreM
  refine ⟨in0, cert, R, hin0Len, hcertLen, hin0Fit, hvProbM, sep_assoc_l hm1,
    fun rC m2 hrC01 hm2 hrCOk => ?_⟩
  fsteps_straight; exact hQ rC m2 hrC01 hm2 fun h1 => by
    rcases hrCOk h1 with ⟨hcertFit, hvCertM⟩
    rcases decodeCert_of_rawCertTablesValidMode hvCertM with ⟨c, hdecC, _, _⟩
    exact ⟨hin0Fit, hcertFit, hvCertM, p, rom, c, hsp, hdecC, hnoRom, hdtWf, hvt⟩

public theorem cpc_validate_dag_sundance_wp (Γ : Env)
    (hCertM : Γ.Has "cpc_validate_cert_mode" cpcValidateCertModeSpec)
    (hCarve : Γ.Has "cpc_carve_work" cpcCarveWorkSpec) :
    ∀ xs m Q X, cpcValidateDagSundanceSpec xs m Q X →
      Func.wp Γ cpc_validate_dag_sundance_body xs m Q X := by
  rintro ⟨in0Ptr, in0Len, certPtr, certLen, workPtr, workLen, ⟨⟩⟩ m Q X
    ⟨in0, cert, R, hin0Len, hcertLen, hm, hQ⟩
  dsimp only [Func.wp, cpc_validate_dag_sundance_body]
  fsteps_straight; apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hCertM
  refine ⟨in0, cert, region workPtr workLen.toNat ⋆ R, hin0Len, hcertLen, sep_assoc_r hm,
    fun rC m1 hrC01 hm1 hrCOk => wp_guard_rc1 (hQ 0#64 m1 (Or.inl rfl)
      (fun _ => sep_assoc_l hm1) (fun h => absurd h (by decide))) hrC01 hrCOk fun h => ?_⟩
  rcases h with ⟨hin0Fit, hcertFit, hvCertM, p, rom, c, hsp, hdecC, _, hdtWf, hvt⟩
  have hdagT : RawDagFramed true in0Ptr in0 certPtr cert := by
    have h7ne0 : (7#64 : BitVec 64) ≠ 0#64 := by decide
    rcases (ite_eq_right h7ne0).mp hvCertM with ⟨hvP, hcf, htotS, htotSy, htotN, _, _, _⟩
    exact ⟨((ite_eq_right h7ne0).mp hvP).1.1, hin0Fit, ⟨hcf, hcertFit, htotS, htotSy, htotN⟩⟩
  fsteps_straight; apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hCarve
  refine ⟨in0, cert, p, rom, c, R, hin0Len, hcertLen, hdagT, hsp, hdecC, sep_assoc_l hm1,
    fun rW m' hrW01 hm0 hm1W => ?_⟩
  fsteps_straight
  exact hQ rW m' hrW01 (fun h0 => hm0 h0 ▸ sep_assoc_l hm1) fun h1 =>
    ⟨p, rom, c, hsp, hdecC, hdtWf (by decide), hvt, hvCertM, hm1W h1⟩

/-! ## 4. Closed 66-Function `ModuleOk`, `QbeUnit`, `@[interp_realization]`, & `#assert_std3` -/

/-- Canonical 66-entry specification environment for `cpcValidateExtMod`. -/
@[expose] public def cpcValidateExtEnv : Env :=
  Env.ofTable extSpecs

private theorem tableImpl_append {Γ : Env} :
    ∀ {fs1 fs2 : List Fn} {ss1 ss2 : List SpecEntry},
      fs1.length = ss1.length →
      TableImpl Γ fs1 ss1 → TableImpl Γ fs2 ss2 →
      TableImpl Γ (fs1 ++ fs2) (ss1 ++ ss2)
  | [], _, [], _, _, _, h2 => h2
  | _ :: _, _, _ :: _, _, hlen, ⟨hf, h1⟩, h2 =>
    ⟨hf, tableImpl_append (Nat.succ.inj hlen) h1 h2⟩

private theorem allFns_of_forall_ext {P : Fn → Prop} :
    ∀ {fs : List Fn}, (∀ f ∈ fs, P f) → AllFns P fs
  | [], _ => trivial
  | f :: _fs, h =>
    ⟨h f List.mem_cons_self, allFns_of_forall_ext fun g hg => h g (List.mem_cons_of_mem f hg)⟩

/-- All 24 extended functions satisfy `extSuffixSpecs` under any `Γ.Sat extSpecs`. -/
public theorem cpcValidateExtSuffix_tableImpl (Γ : Env) (h : Γ.Sat extSpecs) :
    TableImpl Γ cpc_validate_ext_fns extSuffixSpecs :=
  let hb := sat_validate_of_ext h
  ⟨SpecEntry.Impl.of (cpc_gcd64_wp Γ),
   SpecEntry.Impl.of (cpc_prob_dt_off_wp Γ),
   SpecEntry.Impl.of (cpc_prob_hdr_ok_mode_wp Γ (has_cpc_rd_u32 hb)),
   SpecEntry.Impl.of (cpc_check_one_sort_mode_wp Γ),
   SpecEntry.Impl.of (cpc_check_sort_table_mode_wp Γ (has_cpc_check_one_sort_mode h)),
   SpecEntry.Impl.of (cpc_check_sym_kind_mode_wp Γ),
   SpecEntry.Impl.of (cpc_check_sym_table_mode_wp Γ (has_cpc_local_pool_base hb)
     (has_cpc_check_sym_kind_mode h) (has_cpc_check_pool_lt hb)),
   SpecEntry.Impl.of (cpc_dt_decl_count_wp Γ (has_cpc_rd_u32 hb)),
   SpecEntry.Impl.of (cpc_dt_find_decl_idx_wp Γ (has_cpc_rd_u32 hb) (has_cpc_sort_pack hb)),
   SpecEntry.Impl.of (cpc_dt_sym_uses_wp Γ (has_cpc_rd_u32 hb)),
   SpecEntry.Impl.of (cpc_dt_check_ctor_wp Γ (has_cpc_rd_u32 hb) (has_cpc_local_pool_base hb)
     (has_cpc_sort_pack hb) (has_cpc_dt_sym_uses h)),
   SpecEntry.Impl.of (cpc_dt_ctor_inhab_wp Γ (has_cpc_rd_u32 hb) (has_cpc_local_pool_base hb)
     (has_cpc_sort_pack hb) (has_cpc_dt_find_decl_idx h)),
   SpecEntry.Impl.of (cpc_validate_dt_wp Γ (has_cpc_rd_u32 hb) (has_cpc_sort_pack hb)
     (has_cpc_prob_dt_off h) (has_cpc_dt_decl_count h) (has_cpc_dt_find_decl_idx h)
     (has_cpc_dt_check_ctor h) (has_cpc_dt_ctor_inhab h)),
   SpecEntry.Impl.of (cpc_check_real_lit_wp Γ (has_cpc_rd_u64 hb) (has_cpc_gcd64 h)),
   SpecEntry.Impl.of (cpc_check_op_real_wp Γ (has_cpc_node_addr hb) (has_cpc_node_spack hb)
     (has_cpc_all_children_spack hb)),
   SpecEntry.Impl.of (cpc_is_var_sym_node_wp Γ (has_cpc_node_addr hb)),
   SpecEntry.Impl.of (cpc_check_node_dt_quant_wp Γ (has_cpc_node_addr hb) (has_cpc_sort_pack hb)
     (has_cpc_node_spack hb) (has_cpc_local_pool_base hb) (has_cpc_rd_u32 hb)
     (has_cpc_check_pool_lt hb) (has_cpc_is_var_sym_node h)),
   SpecEntry.Impl.of (cpc_check_node_sym_mode_wp Γ (has_cpc_node_addr hb) (has_cpc_sort_pack hb)
     (has_cpc_local_pool_base hb) (has_cpc_rd_u32 hb) (has_cpc_check_pool_lt hb)
     (has_cpc_check_sym_app_args hb)),
   SpecEntry.Impl.of (cpc_check_one_node_mode_wp Γ (has_cpc_check_one_node hb)
     (has_cpc_node_addr hb) (has_cpc_check_node_sym_mode h) (has_cpc_sort_pack hb)
     (has_cpc_local_pool_base hb) (has_cpc_check_real_lit h) (has_cpc_check_node_lit hb)
     (has_cpc_check_node_dt_quant h) (has_cpc_check_pool_lt hb) (has_cpc_rd_u32 hb)
     (has_cpc_op_child_at hb) (has_cpc_node_spack hb) (has_cpc_check_op_core hb)
     (has_cpc_check_op_int hb) (has_cpc_check_op_real h) (has_cpc_check_op_bv_idx hb)
     (has_cpc_check_op_bv_simple hb)),
   SpecEntry.Impl.of (cpc_check_node_table_mode_wp Γ (has_cpc_check_one_node_mode h)),
   SpecEntry.Impl.of (cpc_validate_prob_mode_wp Γ (has_cpc_validate_prob hb)
     (has_cpc_prob_hdr_ok_mode h) (has_cpc_check_sort_table_mode h)
     (has_cpc_check_sym_table_mode h) (has_cpc_validate_dt h) (has_cpc_check_node_table_mode h)
     (has_cpc_check_bool_ids hb)),
   SpecEntry.Impl.of (cpc_validate_cert_core_mode_wp Γ (has_cpc_validate_cert_core hb)
     (has_cpc_cert_hdr_ok hb) (has_cpc_check_sort_table_mode h)
     (has_cpc_check_sym_table_mode h) (has_cpc_check_node_table_mode h)),
   SpecEntry.Impl.of (cpc_validate_cert_mode_wp Γ (has_cpc_validate_prob_mode h)
     (has_cpc_validate_cert_core_mode h)),
   SpecEntry.Impl.of (cpc_validate_dag_sundance_wp Γ (has_cpc_validate_cert_mode h)
     (has_cpc_carve_work hb)),
   trivial⟩

/-- All 66 functions of `cpcValidateExtMod` satisfy `extSpecs`. -/
public theorem cpcValidateExt_tableImpl (Γ : Env) (h : Γ.Sat extSpecs) :
    TableImpl Γ cpcValidateExtMod.fns extSpecs :=
  tableImpl_append (by decide)
    (cpcValidate_tableImpl Γ (sat_validate_of_ext h))
    (cpcValidateExtSuffix_tableImpl Γ h)

/-- Whole-module FrameCalc soundness of the 66-function `cpcValidateExtMod` (`<= std3`). -/
public theorem cpcValidateExtModule_ok : ModuleOk cpcValidateExtEnv cpcValidateExtMod :=
  ModuleOk.ofCanonicalSigs cpcValidateExtMod_checkAcyclic
    (allFns_of_forall_ext cpcValidateExtMod_wf) extSpecs_sigs cpcValidateExt_tableImpl

/-- Closed verified `QbeUnit` for the 66-function mode-parameterized Pass-1 validator. -/
@[expose] public def cpcValidateExtUnit : QbeUnit :=
  ⟨cpcValidateExtMod, cpcValidateExtEnv, cpcValidateExtModule_ok⟩

/-- Certified interpreter realization of `cpcValidateExtUnit` (`@[interp_realization]`). -/
@[expose, interp_realization] public def cpcValidateExtInterpReal :
    InterpRealization cpcValidateExtUnit :=
  InterpRealization.ofUnit cpcValidateExtUnit cpcValidateExtMod_externs

#assert_std3 cpcValidateExtModule_ok
#assert_std3 cpc_validate_prob_mode_wp
#assert_std3 cpc_validate_cert_mode_wp
#assert_std3 cpc_validate_dag_sundance_wp
#assert_std3 dtDeclsWfWithTablesB_of_rawDtTableOk
#assert_std3 probValidMode_bridge

end LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Validate
