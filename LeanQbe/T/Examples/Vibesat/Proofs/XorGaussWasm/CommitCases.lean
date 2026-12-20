/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Vibesat.Spec.XorGaussWasm
public import LeanQbe.T.Examples.Vibesat.Src.XorGaussWasm
public import LeanQbe.T.Examples.Vibesat.Proofs.XorGaussWasm.Basic
public import LeanQbe.T.Examples.Vibesat.Proofs.XorGaussWasm.CommitDeps
public import LeanQbe.T.Examples.Kissat.Spec.Watch
public import LeanQbe.T.Examples.Kissat.Spec.Clause
public import LeanQbe.T.Examples.Kissat.Proofs.Search.Callees
public import LeanQbe.T.Logic.FrameCalc
public import LeanQbe.T.Logic.FrameCalc.Std.C0
public import LeanQbe.T.Logic.FrameCalcExt.SubExpr
meta import LeanQbe.T.Logic.FrameCalcExt.SubExpr
import LeanQbe.T.Examples.Kissat.Proofs.Search.Basic
import LeanQbe.T.Logic.FrameCalc.HeadRules

/-!
# Case-Branch & Tail WP Lemmas for `vibesat_commit_vxg1`
(`Proofs.XorGaussWasm.CommitCases`)

`FC.Head` sub-proofs for:
1. `vg_commit_tail_wp`: post-loop `kissat_search_propagate` and `unassigned == 0` check.
2. `vg_commit_case_unit_wp`: `out_k = 1` unit assignment via `prep_assignUnit_call_wp`.
3. `vg_commit_case_bin_wp`: `out_k = 2` binary pair insertion via `prep_hasBinary_call_wp` +
   `prep_addBin_call_wp`.
4. `vg_commit_case_clause_loop_wp`: `out_k ∈ {3, 4}` XOR parity-clause loop via
   `vg_popcnt32`, `tmp_lits` write loop, `prep_hasTernary_call_wp`, and `prep_newClause_call_wp`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Vibesat.Proofs.XorGaussWasm

open Std Std.Internal.Sat Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open FC.Head
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Watch
open LeanQbe.T.Examples.Kissat.Spec.Clause
open LeanQbe.T.Examples.Kissat.Spec.Search
open LeanQbe.T.Examples.Kissat.Proofs.Search
open LeanQbe.T.Examples.Vibesat.Ref
open LeanQbe.T.Examples.Vibesat.Spec
open LeanQbe.T.Examples.Vibesat.Spec.XorGaussWasm
open LeanQbe.T.Examples.Vibesat.Src.XorGaussWasm

/-! ## 0. Pure `FC.Head`, Header & Byte-Load Micro-Helpers -/

private theorem sep_r {A B C : Mem 64 → Prop} {m : Mem 64} (h : ((A ⋆ B) ⋆ C) m) :
    (A ⋆ (B ⋆ C)) m := by
  rw [sep_assoc] at h; exact h

private theorem sep_l {A B C : Mem 64 → Prop} {m : Mem 64} (h : (A ⋆ (B ⋆ C)) m) :
    ((A ⋆ B) ⋆ C) m := by
  rw [← sep_assoc] at h; exact h

private theorem sep_focus_hdr {hp : BitVec 64} {h : FullHdr} {ext : List (BitVec 64)}
    {vs : ArrVals} {R : Mem 64 → Prop} :
    (SearchPrepMem hp h ext vs ⋆ R) =
      (Eq (h.At hp) ⋆ (array64 (hp - 2304#64) ext ⋆ ArrSet h preprocessArrs vs ⋆
        swpSchedRegion h ⋆ R)) := by
  unfold SearchPrepMem
  rw [sep_assoc (Eq (h.At hp)), sep_assoc (Eq (h.At hp)), sep_assoc (Eq (h.At hp))]

private theorem cc_join0 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {body : Tup Cont [[]] → Expr Val Cont rs} {entry : Tup Cont [[]] → Expr Val Cont rs}
    (P : Mem 64 → Prop)
    (hBody : ∀ (J : Cont []) mJ, P mJ → wp Γ Q X (body (J, ())) mJ)
    (hEntry : ∀ (J : Cont []), (∀ mJ, P mJ → J () mJ) → wp Γ Q X (entry (J, ())) m) :
    wp Γ Q X (.group (fun Js => .cons (fun _ => body Js) .nil) entry) m :=
  wp_join_state0 (α := Unit) (fun _ mJ => P mJ)
    (fun J _ mJ hp => by rw [Blocks.get_here]; exact hBody J mJ hp)
    (fun J hJ => hEntry J fun mJ hp => hJ () mJ hp)

private theorem cc_jnz_eq {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64} {n : Nat}
    {a b : Arg Val (.bits n)} {e₁ e₂ : Expr Val Cont rs}
    (hT : a.val = b.val → wp Γ Q X e₁ m) (hF : a.val ≠ b.val → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .eq (.bits n) .bool rfl) (a, b, ())) fun c =>
      .jnz (.var c.fst) e₁ e₂) m :=
  head_wp_cmp_eq rfl rfl <| head_wp_jnz rfl
    (fun ht => hT (beq_iff_eq.mp ht)) (fun hf => hF (beq_eq_false_iff_ne.mp hf))

private theorem cc_jnz_ne {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64} {n : Nat}
    {a b : Arg Val (.bits n)} {e₁ e₂ : Expr Val Cont rs}
    (hT : a.val ≠ b.val → wp Γ Q X e₁ m) (hF : a.val = b.val → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .ne (.bits n) .bool rfl) (a, b, ())) fun c =>
      .jnz (.var c.fst) e₁ e₂) m :=
  head_wp_cmp_ne rfl rfl <| head_wp_jnz rfl
    (fun ht => hT (bne_iff_ne.mp ht)) (fun hf => hF (bne_eq_false_iff_eq.mp hf))

private theorem cc_jnz_ult {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {n : Nat} {a b : Arg Val (.bits n)} {e₁ e₂ : Expr Val Cont rs}
    (hT : a.val.toNat < b.val.toNat → wp Γ Q X e₁ m)
    (hF : b.val.toNat ≤ a.val.toNat → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .ult (.bits n) .bool rfl) (a, b, ())) fun c =>
      .jnz (.var c.fst) e₁ e₂) m :=
  head_wp_cmp_ult rfl rfl <| head_wp_jnz rfl
    (fun ht => hT (of_decide_eq_true ht)) (fun hf => hF (Nat.le_of_not_lt (of_decide_eq_false hf)))

private theorem cc_ld_hdr {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {hp : BitVec 64} {h : FullHdr} {ext : List (BitVec 64)} {vs : ArrVals}
    {R : Mem 64 → Prop} {off : Nat} {val : BitVec 64} {k : Val i64 → Expr Val Cont rs}
    (hoff : off + 8 ≤ 1152) (hslice : (h.toBytes.drop off).take 8 = Int.toBytes 8 val.toInt)
    (hm : (SearchPrepMem hp h ext vs ⋆ R) m) (hk : wp Γ Q X (k val) m) :
    wp Γ Q X (.let_ (Op.mk (.add i64) (.var hp, .imm (BitVec.ofNat 64 off), ())) fun p =>
      .load i64 (.var p.fst) k) m :=
  head_wp_add rfl rfl (by
    rw [sep_focus_hdr] at hm
    have hbl := FullHdr.toBytes_length h
    have hsp := bytes_slice hp h.toBytes off 8 (hbl.symm ▸ hoff) (hbl.symm ▸ (by decide))
    rw [hslice] at hsp; have hm1 : (bytes hp h.toBytes ⋆ _) m := hm
    rw [hsp, sep_assoc] at hm1; exact wp_load_cell64 hm1 hk)

private theorem cc_st_inconsistent {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {m : Mem 64} {hp : BitVec 64} {h : FullHdr} {ext : List (BitVec 64)} {vs : ArrVals}
    {R : Mem 64 → Prop} {k : Expr Val Cont rs}
    (hm : (SearchPrepMem hp h ext vs ⋆ R) m)
    (hk : ∀ m', (SearchPrepMem hp (h.set_inconsistent 1#64) ext vs ⋆ R) m' → wp Γ Q X k m') :
    wp Γ Q X (.let_ (Op.mk (.add i64) (.var hp, .imm 1024#64, ())) fun p =>
      .store (t := i64) (.imm 1#64) (.var p.fst) k) m := by
  refine head_wp_add rfl rfl ?_
  rw [sep_focus_hdr] at hm
  have hbl := FullHdr.toBytes_length h
  have hlen : 1024 + 8 ≤ h.toBytes.length := hbl.symm ▸ (by decide)
  have hfit : h.toBytes.length ≤ 2 ^ 64 := hbl.symm ▸ (by decide)
  have hsp := bytes_slice hp h.toBytes 1024 8 hlen hfit
  rw [FullHdr.slice_inconsistent h] at hsp
  have hm1 : (bytes hp h.toBytes ⋆ _) m := hm
  rw [hsp, sep_assoc] at hm1
  refine wp_store_cell64 hm1 fun m' hm' => hk m' ?_
  rw [sep_focus_hdr, ← ArrSet.congr_hdr (h' := h.set_inconsistent 1#64) rfl,
    show swpSchedRegion (h.set_inconsistent 1#64) = swpSchedRegion h from rfl]
  show (bytes hp (h.set_inconsistent 1#64).toBytes ⋆ _) m'
  rw [← FullHdr.set_inconsistent_toBytes h 1#64,
    bytes_slice_replace hp h.toBytes (Int.toBytes 8 (1#64 : BitVec 64).toInt) 1024 8 hlen
      (Int.toBytes_length _ _) hfit, sep_assoc]
  exact hm'

private theorem loadVal_wasm_u32 {P R : Mem 64 → Prop} {memBase : BitVec 64}
    {wmem : List UInt8} {off : Nat} {m : Mem 64}
    (hw64 : wmem.length < 2 ^ 64) (hoff : off + 4 ≤ wmem.length)
    (hm : (P ⋆ wasmMemBytes memBase wmem ⋆ R) m) :
    loadVal m i32 (memBase + BitVec.ofNat 64 off) = some (rdU32At wmem off) := by
  have hm1 : (bytes memBase wmem ⋆ (P ⋆ R)) m := by
    rw [sep_comm P, sep_assoc] at hm; exact hm
  rw [bytes_slice memBase wmem off 4 hoff (Nat.le_of_lt hw64), sep_assoc] at hm1
  have hlen : ((wmem.drop off).take 4).length = 4 :=
    List.length_take_of_le (by rw [List.length_drop]; exact Nat.le_sub_of_add_le' hoff)
  have hl := Mem.loadInt_sep _ (memBase + BitVec.ofNat 64 off) 4 _ m hm1 hlen (by decide)
  change (m.loadInt (memBase + BitVec.ofNat 64 off) 4).bind (fun i => some (BitVec.ofInt 32 i)) = _
  rw [hl]; exact congrArg some (int_ofBytes_take4_drop_eq_rdU32At hoff)

private theorem bv8_eq0_or_eq1 {x : BitVec 8} (hx : x.toNat ≤ 1) : x = 0#8 ∨ x = 1#8 :=
  (Nat.le_one_iff_eq_zero_or_eq_one.mp hx).imp BitVec.eq_of_toNat_eq BitVec.eq_of_toNat_eq

private theorem bv8_sw32_eq0_iff {x : BitVec 8} : BitVec.setWidth 32 x = 0#32 ↔ x = 0#8 :=
  ⟨fun h => BitVec.eq_of_toNat_eq (by
    have h1 := congrArg BitVec.toNat h
    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans x.isLt (by decide))] at h1
    exact h1),
   fun h => by subst h; rfl⟩

private theorem var_lt_2p30 {F0 : CNF Nat} {F_cur : List (List Nat)} {hp : BitVec 64}
    {h : FullHdr} {ext : List (BitVec 64)} {vs : ArrVals}
    (hx : XgHdrInv F0 F_cur hp h ext vs) {v : Nat} (hv : v < h.cur_vars.toNat) : v < 2 ^ 30 :=
  Nat.lt_trans (Nat.lt_of_lt_of_le hv hx.bounds.dense.cur_vars_le)
    (Nat.lt_trans hx.bounds.dense.max_vars_lt (by unfold dimacsBound; decide))

private theorem bv64_zext32_ofNat_mul4 {k : Nat} (hk : k < 2 ^ 32) :
    BitVec.setWidth 64 (BitVec.ofNat 32 k) * 4 = BitVec.ofNat 64 (4 * k) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_mul, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt hk, Nat.mod_eq_of_lt (Nat.lt_trans hk (by decide)),
    show (4 : BitVec 64).toNat = 4 from rfl, Nat.mul_comm, BitVec.toNat_ofNat]

private theorem bv32_zext64_add1_trunc32_ofNat {n : Nat} (hn : n < 2 ^ 32) :
    (BitVec.setWidth 64 (BitVec.ofNat 32 n) + 1).setWidth 32 = BitVec.ofNat 32 (n + 1) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt hn, Nat.mod_eq_of_lt (Nat.lt_trans hn (by decide)),
    show (1 : BitVec 64).toNat = 1 from rfl,
    Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.le_of_lt hn) 1) (by decide)),
    BitVec.toNat_ofNat]

private theorem cc_ld_tmp_imm {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {base : BitVec 64} {xs : List (BitVec 32)} {R : Mem 64 → Prop} {i : Nat}
    {k : BitVec 32 → Expr Val Cont rs} (hi : i < xs.length)
    (hi32 : (BitVec.ofNat 32 i).signExtend 64 * 4 = BitVec.ofNat 64 (4 * i))
    (hm : (array (t := i32) base xs ⋆ R) m) (hk : wp Γ Q X (k (xs[i]'hi)) m) :
    wp Γ Q X (.let_ (Op.mk (.sext 32 64) (.imm (BitVec.ofNat 32 i), ())) fun p1 =>
      .let_ (Op.mk (.mul i64) (.var p1.fst, .imm 4, ())) fun p2 =>
      .let_ (Op.mk (.add i64) (.var base, .var p2.fst, ())) fun p3 =>
      .load i32 (.var p3.fst) k) m :=
  head_wp_sext rfl (by decide) <| head_wp_mul rfl rfl <| head_wp_add rfl rfl <|
    wp_load_array (t := i32) (by decide) (by dsimp only [Arg.val]; rw [hi32]; rfl) hi hm hk

/-! ## 1. Post-Loop `kissat_search_propagate` Tail -/

c0_subexpr! vgCommitTailSub from Part2.vibesat_commit_vxg1_body at
  [letSkip 1, jnzF, letSkip 1, jnzF, letSkip 1, loadSkip 1, body 0, letSkip 1, jnzF]

public theorem vg_commit_tail_wp {Γ : Env}
    (hProp : Γ.Has "kissat_search_propagate" searchPropagateSpec)
    {F0 : CNF Nat} {F_cur : List (List Nat)} {hp memBase : BitVec 64}
    {h : FullHdr} {ext : List (BitVec 64)} {vs : ArrVals}
    {wmem : List UInt8} {R : Mem 64 → Prop} {m : Mem 64}
    {Q : Post [i64]} {X : XPost}
    (hx : XgHdrInv F0 F_cur hp h ext vs)
    (hm : (SearchPrepMem hp h ext vs ⋆ wasmMemBytes memBase wmem ⋆ R) m)
    (hk : ∀ (r : BitVec 64) (h' : FullHdr) (ext' : List (BitVec 64)) (vs' : ArrVals)
      (m' : Mem 64),
      M6Geom hp ext' → h.CfgEq h' → SearchHdrBounds h' →
      ArrLensOk h' preprocessArrs vs' →
      (r = 0#64 ∨ r = 1#64 ∨ r = 10#64 ∨ r = 20#64) →
      h'.cur_level = 0#64 → h'.fuel.toNat ≤ h.fuel.toNat →
      (r = 20#64 → F0.Unsat) →
      (r = 1#64 → SearchSparseInv F0 h' vs' ∧ h'.cur_level = 0#64) →
      (r = 10#64 → h'.extend_len.toNat ≤ h'.extend_cap.toNat) →
      (SearchPrepMem hp h' ext' vs' ⋆ wasmMemBytes memBase wmem ⋆ R) m' → Q (r, ()) m') :
    wp Γ Q X (vgCommitTailSub hp) m := by
  unfold vgCommitTailSub
  refine cc_join0 (fun mJ =>
      ∃ hJ extJ vsJ, M6Geom hp extJ ∧ h.CfgEq hJ ∧ SearchHdrBounds hJ ∧
        ArrLensOk hJ preprocessArrs vsJ ∧ SearchSparseInvW F0 F_cur hJ vsJ ∧
        hJ.cur_level = 0#64 ∧ hJ.fuel.toNat ≤ h.fuel.toNat ∧
        (SearchPrepMem hp hJ extJ vsJ ⋆ wasmMemBytes memBase wmem ⋆ R) mJ) ?_ ?_
  · rintro _ mJ ⟨hJ, extJ, vsJ, hm6J, hcJ, hbJ, hlJ, hswJ, hclJ, hflJ, hmJ⟩
    exact cc_ld_hdr (by decide) (FullHdr.slice_unassigned hJ) (sep_r hmJ) <|
      cc_jnz_eq (fun _ => head_wp_ret rfl <|
        hk 10#64 hJ extJ vsJ mJ hm6J hcJ hbJ hlJ (.inr (.inr (.inl rfl)))
          hclJ hflJ (fun hc => absurd hc (by decide)) (fun hc => absurd hc (by decide))
          (fun _ => hswJ.extend_len_le) hmJ)
      (fun _ => head_wp_ret rfl <|
        hk 1#64 hJ extJ vsJ mJ hm6J hcJ hbJ hlJ (.inr (.inl rfl))
          hclJ hflJ (fun hc => absurd hc (by decide)) (fun _ => ⟨⟨F_cur, hswJ⟩, hclJ⟩)
          (fun hc => absurd hc (by decide)) hmJ)
  · intro J hJ
    refine cc_ld_hdr (by decide) (FullHdr.slice_propagated h) (sep_r hm) <|
      cc_ld_hdr (by decide) (FullHdr.slice_trail_end h) (sep_r hm) <|
      cc_jnz_ult (fun _ => head_wp_call rfl <|
        hProp (hp, ()) m _ X ⟨F0, F_cur, h, ext, vs, wasmMemBytes memBase wmem ⋆ R,
          hx.geom, hx.bounds, hx.lens, hx.inv, sep_r hm, fun r h' ext' vs' m' hm6' hc' hb'
            hl' hw' _ hcl' hfl' _ _ _ _ hr1 _ hm' => by
          have hcl0' : h'.cur_level = 0#64 := hcl'.trans hx.level0
          have hm'' : (SearchPrepMem hp h' ext' vs' ⋆ wasmMemBytes memBase wmem ⋆ R) m' :=
            sep_l hm'
          refine cc_jnz_eq (fun hr1eq => ?_) (fun _ =>
            cc_jnz_eq (fun _ => head_wp_ret rfl <|
              hk 0#64 h' ext' vs' m' hm6' hc' hb' hl' (.inl rfl) hcl0' hfl'
                (fun hc => absurd hc (by decide)) (fun hc => absurd hc (by decide))
                (fun hc => absurd hc (by decide)) hm'')
            (fun _ => head_wp_jump rfl rfl <|
              hJ m' ⟨h', ext', vs', hm6', hc', hb', hl', hw', hcl0', hfl', hm''⟩))
          have hF0U := level0_unsat_of_conflict hw' hcl0' (hr1 hr1eq).2.2
          have hinc := xgHdrInv_set_inconsistent_bounds
            (F0 := F0) (F_cur := F_cur) (hp := hp) (h := h') (ext := ext') (vs := vs')
            ⟨hm6', hb', hl', hw', hcl0'⟩
          exact cc_st_inconsistent hm' fun m'' hm'' => head_wp_ret rfl <|
            hk 20#64 (h'.set_inconsistent 1#64) ext' vs' m'' hm6'
              (FullHdr.CfgEq.trans hc' hinc.1) hinc.2.1 hinc.2.2.1 (.inr (.inr (.inr rfl)))
              hinc.2.2.2.1 (hinc.2.2.2.2.symm ▸ hfl') (fun _ => hF0U)
              (fun hc => absurd hc (by decide)) (fun hc => absurd hc (by decide))
              (sep_l hm'')⟩)
      (fun _ => head_wp_jump rfl rfl <|
        hJ m ⟨h, ext, vs, hx.geom, rfl, hx.bounds, hx.lens, hx.inv, hx.level0, Nat.le_refl _, hm⟩)

/-! ## 2. `out_k = 1` Unit Case -/

c0_subexpr! vgCommitUnitSub from Part2.vibesat_commit_vxg1_body at
  [letSkip 1, jnzF, letSkip 1, jnzF, letSkip 1, loadSkip 1, body 0,
   letSkip 1, jnzT, letSkip 3, loadSkip 1, letSkip 3, loadSkip 1,
   letSkip 2, loadSkip 1, letSkip 2, loadSkip 1, letSkip 2, loadSkip 1,
   letSkip 1, entry, letSkip 1, jnzT, letSkip 1, jnzT, letSkip 4, entry, letSkip 1, jnzT]

public theorem vg_commit_case_unit_wp {Γ : Env}
    (hAddU : Γ.Has "kissat_assign_unit" assignUnitSpec)
    {F0 : CNF Nat} {F_cur : List (List Nat)} {hp memBase ovAddr : BitVec 64}
    {h : FullHdr} {ext : List (BitVec 64)} {vs : ArrVals}
    {wmem : List UInt8} {R : Mem 64 → Prop} {ovOff : Nat} {rhs : BitVec 8}
    {m : Mem 64} {J : Cont []} {Q : Post [i64]} {X : XPost}
    (hx : XgHdrInv F0 F_cur hp h ext vs)
    (hw64 : wmem.length < 2 ^ 64) (hOvBnd : ovOff + 4 ≤ wmem.length)
    (hOv : ovAddr = memBase + BitVec.ofNat 64 ovOff) (hRhs : rhs.toNat ≤ 1)
    (hVarLt : (rdU32At wmem ovOff).toNat < h.cur_vars.toNat)
    (hXs : XorVarsSound (cnfOfClauses F_cur) [(rdU32At wmem ovOff).toNat] (rhs == 1#8))
    (hm : (SearchPrepMem hp h ext vs ⋆ wasmMemBytes memBase wmem ⋆ R) m)
    (hJ : ∀ h' vs' m', h.CfgEq h' → h'.cur_vars = h.cur_vars → h'.fuel = h.fuel →
      XgHdrInv F0 F_cur hp h' ext vs' →
      (SearchPrepMem hp h' ext vs' ⋆ wasmMemBytes memBase wmem ⋆ R) m' → J () m')
    (hk20 : ∀ h' ext' vs' m', h.CfgEq h' → SearchHdrBounds h' →
      ArrLensOk h' preprocessArrs vs' → h'.cur_level = 0#64 → h'.fuel.toNat ≤ h.fuel.toNat →
      M6Geom hp ext' → F0.Unsat →
      (SearchPrepMem hp h' ext' vs' ⋆ wasmMemBytes memBase wmem ⋆ R) m' → Q (20#64, ()) m') :
    wp Γ Q X
      (vgCommitUnitSub hp (BitVec.setWidth 32 rhs) ovAddr (J, ())) m := by
  subst hOv
  have hV30 : (rdU32At wmem ovOff).toNat < 2 ^ 30 := var_lt_2p30 hx hVarLt
  have hBit : (BitVec.setWidth 32 rhs ^^^ 1#32).toNat ≤ 1 := by
    rcases bv8_eq0_or_eq1 hRhs with rfl | rfl <;> decide
  let lit := (rdU32At wmem ovOff <<< 1) ||| (BitVec.setWidth 32 rhs ^^^ 1#32)
  have hLitLt : lit.toNat < 2 * h.cur_vars.toNat := by
    rw [bv32_shl1_lor_bit _ _ hV30 hBit]
    exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left (Nat.lt_succ_of_le hBit) _)
      (Nat.mul_succ 2 _ ▸ Nat.mul_le_mul_left 2 hVarLt)
  have hEnt : (cnfOfClauses F_cur).EntailsClause (cnfClause [lit.toNat]) := by
    have hs := commitStep_outK1_sound hRhs hV30 hXs
    have hRhsBv : BitVec.ofNat 32 rhs.toNat = BitVec.setWidth 32 rhs :=
      BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, BitVec.toNat_setWidth])
    rw [hRhsBv] at hs; exact hs
  unfold vgCommitUnitSub
  exact head_wp_load rfl (loadVal_wasm_u32 hw64 hOvBnd hm) <|
    head_wp_shl_imm rfl rfl <| head_wp_xor rfl rfl <| head_wp_or rfl rfl <|
    head_wp_call rfl <| prep_assignUnit_call_wp hAddU hx (lit := lit)
      (R := wasmMemBytes memBase wmem ⋆ R) hLitLt hEnt (sep_r hm)
      fun ok h' vs' m' hcfg' hcv' _ hfl' hx' hFalse hm' =>
        head_wp_jnz rfl
          (fun _ => head_wp_jump rfl rfl <| hJ h' vs' m' hcfg' hcv' hfl' hx' (sep_l hm'))
          (fun hOkF =>
            have hinc := xgHdrInv_set_inconsistent_bounds hx'
            cc_st_inconsistent hm' fun m'' hm'' => head_wp_ret rfl <|
              hk20 (h'.set_inconsistent 1#64) ext vs' m'' (FullHdr.CfgEq.trans hcfg' hinc.1)
                hinc.2.1 hinc.2.2.1 hinc.2.2.2.1
                (by rw [hinc.2.2.2.2, hfl']; exact Nat.le_refl _) hx'.geom (hFalse hOkF).1
                (sep_l hm''))

/-! ## 3. `out_k = 2` Binary-Pair Case -/

private theorem vg_commit_add_bin_step_wp {Γ : Env}
    (hHasB : Γ.Has "kissat_has_binary" hasBinarySpec)
    (hAddB : Γ.Has "kissat_new_binary_clause" addBinTopSpec)
    {F0 : CNF Nat} {F_cur : List (List Nat)} {hp memBase : BitVec 64}
    {h : FullHdr} {ext : List (BitVec 64)} {vs : ArrVals}
    {wmem : List UInt8} {R : Mem 64 → Prop} {m : Mem 64} {la lb : BitVec 32}
    {J : Cont []} {Q : Post [i64]} {X : XPost}
    (hx : XgHdrInv F0 F_cur hp h ext vs)
    (hEnt : (cnfOfClauses F_cur).EntailsClause (cnfClause [la.toNat, lb.toNat]))
    (hm : (SearchPrepMem hp h ext vs ⋆ wasmMemBytes memBase wmem ⋆ R) m)
    (hJ : ∀ h' vs' m', h.CfgEq h' → h'.cur_vars = h.cur_vars → h'.fuel = h.fuel →
      XgHdrInv F0 F_cur hp h' ext vs' →
      (SearchPrepMem hp h' ext vs' ⋆ wasmMemBytes memBase wmem ⋆ R) m' → J () m')
    (hExit : ∀ (r : BitVec 64) h' ext' vs' m', h.CfgEq h' → SearchHdrBounds h' →
      ArrLensOk h' preprocessArrs vs' → (r = 0#64 ∨ r = 20#64) →
      h'.cur_level = 0#64 → h'.fuel.toNat ≤ h.fuel.toNat → M6Geom hp ext' →
      (r = 20#64 → F0.Unsat) →
      (SearchPrepMem hp h' ext' vs' ⋆ wasmMemBytes memBase wmem ⋆ R) m' → Q (r, ()) m') :
    wp Γ Q X
      (Expr.call (as := [i64, i32, i32]) (bs := [.bool]) "kissat_has_binary"
          (Arg.var hp, Arg.var la, Arg.var lb, ()) fun p =>
        Expr.jnz (Arg.var p.fst) (Expr.jump J ())
          (Expr.call (as := [i64, i32, i32]) (bs := [i64]) "kissat_new_binary_clause"
              (Arg.var hp, Arg.var la, Arg.var lb, ()) fun p =>
            Expr.let_ (Op.mk (.cmp CmpOp.eq i64 Ty.bool rfl)
                (Arg.var p.fst, Arg.imm 20, ())) fun p_1 =>
              Expr.jnz (Arg.var p_1.fst) (Expr.ret (Arg.imm 20, ()))
                (Expr.let_ (Op.mk (.cmp CmpOp.eq i64 Ty.bool rfl)
                    (Arg.var p.fst, Arg.imm 2, ())) fun p =>
                  Expr.jnz (Arg.var p.fst) (Expr.ret (Arg.imm 0, ())) (Expr.jump J ())))) m :=
  head_wp_call rfl <| prep_hasBinary_call_wp hHasB hx (a := la) (b := lb)
    (R := wasmMemBytes memBase wmem ⋆ R) (sep_r hm) fun _ =>
    head_wp_jnz rfl
      (fun _ => head_wp_jump rfl rfl <| hJ h vs m rfl rfl rfl hx hm)
      (fun _ => head_wp_call rfl <| prep_addBin_call_wp hAddB hx (a := la) (b := lb)
        (fun _ _ => hEnt) (R := wasmMemBytes memBase wmem ⋆ R) (sep_r hm)
        fun r h' vs' m' hcfg' hcv' hcl' hfl' _ h20 hx' hm' =>
          cc_jnz_eq (fun h20e => head_wp_ret rfl <|
            hExit 20#64 h' ext vs' m' hcfg' hx'.bounds hx'.lens (.inr rfl) hcl'
              (hfl'.symm ▸ Nat.le_refl _) hx'.geom (fun _ => h20 h20e) (sep_l hm'))
          (fun _ => cc_jnz_eq (fun _ => head_wp_ret rfl <|
            hExit 0#64 h' ext vs' m' hcfg' hx'.bounds hx'.lens (.inl rfl) hcl'
              (hfl'.symm ▸ Nat.le_refl _) hx'.geom (fun hc => absurd hc (by decide)) (sep_l hm'))
          (fun _ => head_wp_jump rfl rfl <| hJ h' vs' m' hcfg' hcv' hfl' hx' (sep_l hm'))))

c0_subexpr! vgCommitBinSub from Part2.vibesat_commit_vxg1_body at
  [letSkip 1, jnzF, letSkip 1, jnzF, letSkip 1, loadSkip 1, body 0,
   letSkip 1, jnzT, letSkip 3, loadSkip 1, letSkip 3, loadSkip 1,
   letSkip 2, loadSkip 1, letSkip 2, loadSkip 1, letSkip 2, loadSkip 1,
   letSkip 1, entry, letSkip 1, jnzT, letSkip 1, jnzT, letSkip 4, entry,
   letSkip 1, jnzF, entry, letSkip 1, jnzT]

public theorem vg_commit_case_bin_wp {Γ : Env}
    (hHasB : Γ.Has "kissat_has_binary" hasBinarySpec)
    (hAddB : Γ.Has "kissat_new_binary_clause" addBinTopSpec)
    {F0 : CNF Nat} {F_cur : List (List Nat)} {hp memBase ovAddr : BitVec 64}
    {h : FullHdr} {ext : List (BitVec 64)} {vs : ArrVals}
    {wmem : List UInt8} {R : Mem 64 → Prop} {ovOff : Nat} {rhs : BitVec 8}
    {m : Mem 64} {J : Cont []} {Q : Post [i64]} {X : XPost}
    (hx : XgHdrInv F0 F_cur hp h ext vs)
    (hw64 : wmem.length < 2 ^ 64) (hOvBnd : ovOff + 8 ≤ wmem.length)
    (hOv : ovAddr = memBase + BitVec.ofNat 64 ovOff) (hRhs : rhs.toNat ≤ 1)
    (hV0Lt : (rdU32At wmem ovOff).toNat < h.cur_vars.toNat)
    (hV1Lt : (rdU32At wmem (ovOff + 4)).toNat < h.cur_vars.toNat)
    (hXs : XorVarsSound (cnfOfClauses F_cur)
      [(rdU32At wmem ovOff).toNat, (rdU32At wmem (ovOff + 4)).toNat] (rhs == 1#8))
    (hm : (SearchPrepMem hp h ext vs ⋆ wasmMemBytes memBase wmem ⋆ R) m)
    (hJ : ∀ h' vs' m', h.CfgEq h' → h'.cur_vars = h.cur_vars → h'.fuel = h.fuel →
      XgHdrInv F0 F_cur hp h' ext vs' →
      (SearchPrepMem hp h' ext vs' ⋆ wasmMemBytes memBase wmem ⋆ R) m' → J () m')
    (hExit : ∀ (r : BitVec 64) h' ext' vs' m', h.CfgEq h' → SearchHdrBounds h' →
      ArrLensOk h' preprocessArrs vs' → (r = 0#64 ∨ r = 20#64) →
      h'.cur_level = 0#64 → h'.fuel.toNat ≤ h.fuel.toNat → M6Geom hp ext' →
      (r = 20#64 → F0.Unsat) →
      (SearchPrepMem hp h' ext' vs' ⋆ wasmMemBytes memBase wmem ⋆ R) m' → Q (r, ()) m') :
    wp Γ Q X
      (vgCommitBinSub hp (BitVec.setWidth 32 rhs) ovAddr (J, ())) m := by
  subst hOv
  have hSound := commitStep_outK2_sound hRhs (var_lt_2p30 hx hV0Lt) (var_lt_2p30 hx hV1Lt) hXs
  dsimp only at hSound
  have hv0Bv : BitVec.ofNat 32 (rdU32At wmem ovOff).toNat = rdU32At wmem ovOff :=
    BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (rdU32At _ _).isLt])
  have hv1Bv : BitVec.ofNat 32 (rdU32At wmem (ovOff + 4)).toNat = rdU32At wmem (ovOff + 4) :=
    BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (rdU32At _ _).isLt])
  let rBv1 : BitVec 32 := if rhs ≠ 0#8 then 0#32 else 1#32
  let rBv2 : BitVec 32 := if rhs ≠ 0#8 then 1#32 else 0#32
  have hOv4 : ovOff + 4 ≤ wmem.length :=
    Nat.le_trans (Nat.add_le_add_left (by decide : 4 ≤ 8) ovOff) hOvBnd
  have hOv44 : ovOff + 4 + 4 ≤ wmem.length := Nat.add_assoc ovOff 4 4 ▸ hOvBnd
  have hAddr4 : memBase + BitVec.ofNat 64 ovOff + 4 = memBase + BitVec.ofNat 64 (ovOff + 4) := by
    rw [BitVec.add_assoc]; exact congrArg (memBase + ·) (BitVec.ofNat_add ovOff 4).symm
  have hB1 : (cnfOfClauses F_cur).EntailsClause (cnfClause
      [((rdU32At wmem ovOff <<< 1).toNat),
       ((rdU32At wmem (ovOff + 4) <<< 1 ||| rBv1).toNat)]) := by
    have h1 := hSound.1; rw [hv0Bv, hv1Bv, BitVec.or_zero] at h1; exact h1
  have hB2 : (cnfOfClauses F_cur).EntailsClause (cnfClause
      [((rdU32At wmem ovOff <<< 1 ||| 1#32).toNat),
       ((rdU32At wmem (ovOff + 4) <<< 1 ||| rBv2).toNat)]) := by
    have h2 := hSound.2; rw [hv0Bv, hv1Bv] at h2; exact h2
  unfold vgCommitBinSub
  refine head_wp_load rfl (loadVal_wasm_u32 hw64 hOv4 hm) <|
    head_wp_add rfl rfl <|
    head_wp_load (by dsimp only [Arg.val]; exact hAddr4) (loadVal_wasm_u32 hw64 hOv44 hm) <|
    head_wp_shl_imm rfl rfl <| head_wp_shl_imm rfl rfl <| ?_
  refine wp_join_state1 (t := i32) (fun _ : Unit => rBv1) (fun _ m_ => m = m_) ?_ ?_
  · rintro _ ⟨⟩ _ rfl
    rw [Blocks.get_here]
    refine head_wp_or rfl rfl <| head_wp_shl_imm rfl rfl <| head_wp_or rfl rfl <|
      head_wp_shl_imm rfl rfl <| ?_
    refine wp_join_state1 (t := i32) (fun _ : Unit => rBv2) (fun _ m_ => m = m_) ?_ ?_
    · rintro _ ⟨⟩ _ rfl
      rw [Blocks.get_here]
      refine head_wp_or rfl rfl <| ?_
      refine cc_join0 (fun m1 => ∃ h1 vs1, h.CfgEq h1 ∧ h1.cur_vars = h.cur_vars ∧
          h1.fuel = h.fuel ∧ XgHdrInv F0 F_cur hp h1 ext vs1 ∧
          (SearchPrepMem hp h1 ext vs1 ⋆ wasmMemBytes memBase wmem ⋆ R) m1) ?_ ?_
      · rintro _ m1 ⟨h1, vs1, hcfg1, hcv1, hfl1, hx1, hm1⟩
        refine cc_join0 (fun m2 => ∃ h2 vs2, h.CfgEq h2 ∧ h2.cur_vars = h.cur_vars ∧
            h2.fuel = h.fuel ∧ XgHdrInv F0 F_cur hp h2 ext vs2 ∧
            (SearchPrepMem hp h2 ext vs2 ⋆ wasmMemBytes memBase wmem ⋆ R) m2) ?_ ?_
        · rintro _ m2 ⟨h2, vs2, hcfg2, hcv2, hfl2, hx2, hm2⟩
          exact head_wp_jump rfl rfl <| hJ h2 vs2 m2 hcfg2 hcv2 hfl2 hx2 hm2
        · intro Js4 hJs4
          exact vg_commit_add_bin_step_wp hHasB hAddB hx1 hB2 hm1
            (fun h2 vs2 m2 hcfg12 hcv12 hfl12 hx2 hm2 =>
              hJs4 m2 ⟨h2, vs2, FullHdr.CfgEq.trans hcfg1 hcfg12,
                hcv12.trans hcv1, hfl12.trans hfl1, hx2, hm2⟩)
            (fun r h2 ext2 vs2 m2 hcfg12 hb2 hl2 hr hcl2 hfl2 hm62 hu2 hm2 =>
              hExit r h2 ext2 vs2 m2 (FullHdr.CfgEq.trans hcfg1 hcfg12) hb2 hl2 hr hcl2
                (hfl1 ▸ hfl2) hm62 hu2 hm2)
      · intro Js3 hJs3
        exact vg_commit_add_bin_step_wp hHasB hAddB hx hB1 hm
          (fun h1 vs1 m1 hcfg1 hcv1 hfl1 hx1 hm1 =>
            hJs3 m1 ⟨h1, vs1, hcfg1, hcv1, hfl1, hx1, hm1⟩)
          (fun r h1 ext1 vs1 m1 hcfg1 hb1 hl1 hr hcl1 hfl1 hm61 hu1 hm1 =>
            hExit r h1 ext1 vs1 m1 hcfg1 hb1 hl1 hr hcl1 hfl1 hm61 hu1 hm1)
    · intro Js2 hJs2
      exact cc_jnz_ne
        (fun hne => head_wp_jump rfl
          (by dsimp only [vals, Arg.val, rBv2]
              rw [ite_eq_left (mt bv8_sw32_eq0_iff.mpr hne)]; rfl)
          (hJs2 () m rfl))
        (fun h0 => head_wp_jump rfl
          (by dsimp only [vals, Arg.val, rBv2]
              rw [ite_eq_right (fun hn => hn (bv8_sw32_eq0_iff.mp h0))]; rfl)
          (hJs2 () m rfl))
  · intro Js1 hJs1
    exact cc_jnz_ne
      (fun hne => head_wp_jump rfl
        (by dsimp only [vals, Arg.val, rBv1]
            rw [ite_eq_left (mt bv8_sw32_eq0_iff.mpr hne)]; rfl)
        (hJs1 () m rfl))
      (fun h0 => head_wp_jump rfl
        (by dsimp only [vals, Arg.val, rBv1]
            rw [ite_eq_right (fun hn => hn (bv8_sw32_eq0_iff.mp h0))]; rfl)
        (hJs1 () m rfl))

/-! ## 4. `out_k ∈ {3, 4}` Clause Materialization Loop -/

private def CommitTmpRestMem (hp : BitVec 64) (h : FullHdr)
    (ext : List (BitVec 64)) (vs : ArrVals) : Mem 64 → Prop :=
  Eq (h.At hp) ⋆ array64 (hp - 2304#64) ext ⋆
    ArrSet h (preprocessArrs.erase .tmp_lits) vs ⋆ swpSchedRegion h

private theorem vg_commit_write_tmp_loop_wp {Γ : Env}
    {F0 : CNF Nat} {F_cur : List (List Nat)} {hp memBase ovAddr : BitVec 64}
    {h : FullHdr} {ext : List (BitVec 64)} {vs : ArrVals}
    {wmem : List UInt8} {R : Mem 64 → Prop} {m : Mem 64}
    {ovOff outK : Nat} {ovs : List Nat} {m32 outK32 : BitVec 32}
    {cont : Expr Val Cont [i64]} {Q : Post [i64]} {X : XPost}
    (hx : XgHdrInv F0 F_cur hp h ext vs)
    (hw64 : wmem.length < 2 ^ 64) (hOvBnd : ovOff + 4 * outK ≤ wmem.length)
    (hOv : ovAddr = memBase + BitVec.ofNat 64 ovOff)
    (hK34 : outK = 3 ∨ outK = 4) (hOutK32 : outK32 = BitVec.ofNat 32 outK)
    (hOvsLen : ovs.length = outK)
    (hOvsGet : ∀ j < outK, ovs[j]?.getD 0 = (rdU32At wmem (ovOff + 4 * j)).toNat)
    (hVars : ∀ v ∈ ovs, v < 2 ^ 30) (hTake : outK ≤ vs.tmp_lits.length)
    (hm : (SearchPrepMem hp h ext vs ⋆ wasmMemBytes memBase wmem ⋆ R) m)
    (hDone : ∀ (tmp' : List (BitVec 32)) m',
      tmp'.length = h.max_vars.toNat →
      (tmp'.take outK).map BitVec.toNat = xorMaskClause ovs m32.toNat →
      (SearchPrepMem hp h ext (vs.set .tmp_lits tmp') ⋆ wasmMemBytes memBase wmem ⋆ R) m' →
      wp Γ Q X cont m') :
    wp Γ Q X
      (Expr.group (sig := [[i32]]) (fun Js_1 => Blocks.cons (fun (p_6 : Tup Val [i32]) =>
        Expr.let_ (Op.mk (.cmp CmpOp.ult i32 Ty.bool rfl)
            (Arg.var p_6.fst, Arg.var outK32, ())) fun p_7 =>
          Expr.jnz (Arg.var p_7.fst)
            (Expr.let_ (Op.mk (.zext 32 64) (Arg.var p_6.fst, ())) fun p_8 =>
             Expr.let_ (Op.mk (.mul i64) (Arg.var p_8.fst, Arg.imm 4, ())) fun p_9 =>
             Expr.let_ (Op.mk (.add i64) (Arg.var ovAddr, Arg.var p_9.fst, ())) fun p_10 =>
             Expr.load i32 (Arg.var p_10.fst) fun ld =>
             Expr.let_ (Op.mk (.zext 32 64) (Arg.var p_6.fst, ())) fun p_11 =>
             Expr.let_ (Op.mk (.mul i64) (Arg.var p_11.fst, Arg.imm 4, ())) fun p_12 =>
             Expr.let_ (Op.mk (.add i64) (Arg.var h.tmp_lits, Arg.var p_12.fst, ())) fun p_13 =>
             Expr.let_ (Op.mk (.shl i32) (Arg.var ld, Arg.imm 1, ())) fun p_14 =>
             Expr.let_ (Op.mk (.lshr i32) (Arg.var m32, Arg.var p_6.fst, ())) fun p =>
             Expr.let_ (Op.mk (.and i32) (Arg.var p.fst, Arg.imm 1, ())) fun p =>
             Expr.let_ (Op.mk (.or i32) (Arg.var p_14.fst, Arg.var p.fst, ())) fun p =>
             Expr.store (t := i32) (Arg.var p.fst) (Arg.var p_13.fst)
               (Expr.let_ (Op.mk (.add i32) (Arg.var p_6.fst, Arg.imm 1, ())) fun p =>
                Expr.jump Js_1.fst (Arg.var p.fst, ())))
            cont) Blocks.nil)
        (fun Js => Expr.jump Js.fst (Arg.imm 0, ()))) m := by
  subst hOv
  have hTmpLenS : vs.tmp_lits.length = h.max_vars.toNat :=
    hx.lens .tmp_lits preprocessArrs_has_tmp_lits
  have hOutK4 : outK ≤ 4 := by rcases hK34 with rfl | rfl <;> decide
  have hOutKToNat : outK32.toNat = outK := by
    rw [hOutK32, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hOutK4 (by decide))]
  have hRestInv : (array (t := i32) h.tmp_lits vs.tmp_lits ⋆
      (CommitTmpRestMem hp h ext vs ⋆ wasmMemBytes memBase wmem ⋆ R)) m := by
    rw [searchPrepMem_carve_tmp] at hm
    rw [sep_assoc (array (t := i32) h.tmp_lits vs.tmp_lits),
      sep_assoc (array (t := i32) h.tmp_lits vs.tmp_lits)] at hm
    exact hm
  let Inv : Tup Val [i32] → Mem 64 → Prop := fun (k32, ()) mCur =>
    ∃ (tmpCur : List (BitVec 32)) (k : Nat),
      k32 = BitVec.ofNat 32 k ∧ k ≤ outK ∧ tmpCur.length = vs.tmp_lits.length ∧
      (∀ j < k, tmpCur[j]?.getD 0#32 =
        ((BitVec.ofNat 32 (ovs[j]?.getD 0) <<< 1) ||| ((m32 >>> j) &&& 1#32))) ∧
      (array (t := i32) h.tmp_lits tmpCur ⋆
        (CommitTmpRestMem hp h ext vs ⋆ wasmMemBytes memBase wmem ⋆ R)) mCur
  refine wp_loop_inv Inv (fun (k32, ()) _ => outK - k32.toNat) ?_ ?_
  · intro _ hJm
    exact head_wp_jump rfl rfl <| hJm (0#32, ()) m
      ⟨vs.tmp_lits, 0, rfl, Nat.zero_le _, rfl, fun _ h => absurd h (Nat.not_lt_zero _), hRestInv⟩
  · rintro Jk ⟨k32, ⟨⟩⟩ mCur ⟨tmpCur, k, rfl, hKLe, hTmpLenCur, hValsCur, hmCur⟩ hRec
    rw [Blocks.get_here]
    have hk4 : k ≤ 4 := Nat.le_trans hKLe hOutK4
    have hk32 : k < 2 ^ 32 := Nat.lt_of_le_of_lt hk4 (by decide)
    have hkToNat : (BitVec.ofNat 32 k).toNat = k := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk32]
    refine cc_jnz_ult (fun hKLt_raw => ?_) (fun hKGe_raw => ?_)
    · have hKLt : k < outK := by
        dsimp only [Arg.val] at hKLt_raw; rwa [hkToNat, hOutKToNat] at hKLt_raw
      have hOvK4Bnd : ovOff + 4 * k + 4 ≤ wmem.length :=
        Nat.le_trans (by
          rw [Nat.add_assoc, ← Nat.mul_succ]
          exact Nat.add_le_add_left (Nat.mul_le_mul_left 4 hKLt) ovOff)
          hOvBnd
      have hkTmpLen : k < tmpCur.length := hTmpLenCur.symm ▸ Nat.lt_of_lt_of_le hKLt hTake
      have hmWasm : ((array (t := i32) h.tmp_lits tmpCur ⋆ CommitTmpRestMem hp h ext vs) ⋆
          wasmMemBytes memBase wmem ⋆ R) mCur := by
        have h1 := hmCur
        rw [← sep_assoc (array (t := i32) h.tmp_lits tmpCur),
          ← sep_assoc (array (t := i32) h.tmp_lits tmpCur)] at h1
        exact h1
      have hOvAddrK : memBase + BitVec.ofNat 64 ovOff +
          BitVec.setWidth 64 (BitVec.ofNat 32 k) * 4 =
          memBase + BitVec.ofNat 64 (ovOff + 4 * k) := by
        rw [bv64_zext32_ofNat_mul4 hk32, BitVec.add_assoc, ← BitVec.ofNat_add]
      have hMod32 : (BitVec.ofNat 32 k).toNat % 32 = k := by
        rw [hkToNat, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hk4 (by decide))]
      let vK : BitVec 32 :=
        rdU32At wmem (ovOff + 4 * k) <<< 1 ||| m32 >>> k &&& 1#32
      have hValsNext : ∀ j < k + 1,
          (tmpCur.set k vK)[j]?.getD 0#32 =
            BitVec.ofNat 32 (ovs[j]?.getD 0) <<< 1 ||| m32 >>> j &&& 1#32 := fun j hj => by
        by_cases hjk : j < k
        · rw [List.getElem?_set_ne (Nat.ne_of_gt hjk)]; exact hValsCur j hjk
        · have hjeq : j = k := Nat.le_antisymm (Nat.le_of_lt_succ hj) (Nat.le_of_not_lt hjk)
          subst hjeq
          rw [List.getElem?_set_self hkTmpLen, Option.getD_some]
          have hRd : rdU32At wmem (ovOff + 4 * j) = BitVec.ofNat 32 (ovs[j]?.getD 0) :=
            BitVec.eq_of_toNat_eq (by
              rw [hOvsGet j hKLt, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (rdU32At _ _).isLt])
          rw [← hRd]
      have hk1bv : BitVec.ofNat 32 k + 1 = BitVec.ofNat 32 (k + 1) := (BitVec.ofNat_add k 1).symm
      have hk1ToNat : (BitVec.ofNat 32 k + 1).toNat = k + 1 := by
        rw [hk1bv, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.add_le_add_right hk4 1) (by decide))]
      exact head_wp_zext rfl (by decide) <| head_wp_mul rfl rfl <| head_wp_add rfl rfl <|
        head_wp_load (by dsimp only [Arg.val]; exact hOvAddrK)
          (loadVal_wasm_u32 hw64 hOvK4Bnd hmWasm) <|
        head_wp_zext rfl (by decide) <| head_wp_mul rfl rfl <| head_wp_add rfl rfl <|
        head_wp_shl_imm rfl rfl <| head_wp_lshr rfl rfl <| head_wp_and rfl rfl <|
        head_wp_or rfl rfl <|
        wp_store_array (t := i32) (by decide)
          (by dsimp only [Arg.val]; rw [bv64_zext32_ofNat_mul4 hk32]; rfl) hkTmpLen hmCur
          fun mNext hmNext => head_wp_add rfl rfl <| head_wp_jump rfl rfl <|
            hRec (BitVec.ofNat 32 k + 1, ()) mNext
              (by dsimp only; rw [hk1ToNat, hkToNat]
                  exact Nat.sub_lt_sub_left hKLt (Nat.lt_succ_self k))
              ⟨tmpCur.set k vK, k + 1, hk1bv, hKLt, List.length_set.trans hTmpLenCur, hValsNext,
                by dsimp only [Arg.val] at hmNext; rw [hMod32] at hmNext; exact hmNext⟩
    · have hkEq : k = outK := Nat.le_antisymm hKLe
        (by dsimp only [Arg.val] at hKGe_raw; rwa [hkToNat, hOutKToNat] at hKGe_raw)
      subst hkEq
      have hEq := commitStep_mask_clause_eq hOvsLen hVars (hTmpLenCur.symm ▸ hTake) hValsCur
      have hmRestored := searchPrepMem_set_tmp (hp := hp) (h := h) (ext := ext) (vs := vs)
        (tmp' := tmpCur) (R := wasmMemBytes memBase wmem ⋆ R) (m := mCur)
        (by rw [sep_assoc (CommitTmpRestMem hp h ext vs)] at hmCur; exact hmCur)
      exact hDone tmpCur mCur (hTmpLenCur.trans hTmpLenS) hEq (sep_l hmRestored)

c0_subexpr! vgCommitClauseLoopSub from Part2.vibesat_commit_vxg1_body at
  [letSkip 1, jnzF, letSkip 1, jnzF, letSkip 1, loadSkip 1, body 0,
   letSkip 1, jnzT, letSkip 3, loadSkip 1, letSkip 3, loadSkip 1,
   letSkip 2, loadSkip 1, letSkip 2, loadSkip 1, letSkip 2, loadSkip 1,
   letSkip 1, entry, letSkip 1, jnzT, letSkip 1, jnzT, letSkip 4, entry,
   letSkip 1, jnzF, entry, letSkip 1, jnzF, entry, body 0, letSkip 1]

public theorem vg_commit_case_clause_loop_wp {Γ : Env}
    (hHasTern : Γ.Has "kissat_has_ternary" hasTernarySpec)
    (hAddC : Γ.Has "kissat_new_clause" newClauseSpec)
    (hPop : Γ.Has "vg_popcnt32" vgPopcnt32Spec)
    {F0 : CNF Nat} {F_cur : List (List Nat)} {hp memBase ovAddr : BitVec 64}
    {h : FullHdr} {ext : List (BitVec 64)} {vs : ArrVals}
    {wmem : List UInt8} {R : Mem 64 → Prop}
    {ovOff outK : Nat} {ovs : List Nat} {rhs : BitVec 8}
    {outK32 limit32 rhs32 : BitVec 32} {m : Mem 64}
    {J : Cont []} {Q : Post [i64]} {X : XPost}
    (hx : XgHdrInv F0 F_cur hp h ext vs)
    (hw64 : wmem.length < 2 ^ 64) (hOvBnd : ovOff + 4 * outK ≤ wmem.length)
    (hOv : ovAddr = memBase + BitVec.ofNat 64 ovOff)
    (hK34 : outK = 3 ∨ outK = 4) (hRhs : rhs.toNat ≤ 1)
    (hOutK32 : outK32 = BitVec.ofNat 32 outK)
    (hLim32 : limit32 = 1#32 <<< (outK32.toNat % 32))
    (hRhs32 : rhs32 = BitVec.setWidth 32 rhs)
    (hOvsLen : ovs.length = outK)
    (hOvsGet : ∀ j < outK, ovs[j]?.getD 0 = (rdU32At wmem (ovOff + 4 * j)).toNat)
    (hPw : ovs.Pairwise (· < ·)) (hVars : ∀ v ∈ ovs, v < h.cur_vars.toNat)
    (hXs : XorVarsSound (cnfOfClauses F_cur) ovs (rhs == 1#8))
    (hm : (SearchPrepMem hp h ext vs ⋆ wasmMemBytes memBase wmem ⋆ R) m)
    (hJ : ∀ h' vs' m', h.CfgEq h' → h'.cur_vars = h.cur_vars → h'.fuel = h.fuel →
      XgHdrInv F0 F_cur hp h' ext vs' →
      (SearchPrepMem hp h' ext vs' ⋆ wasmMemBytes memBase wmem ⋆ R) m' → J () m')
    (hk1 : ∀ h' ext' vs' m', h.CfgEq h' → SearchHdrBounds h' →
      ArrLensOk h' preprocessArrs vs' → h'.cur_level = 0#64 → h'.fuel.toNat ≤ h.fuel.toNat →
      M6Geom hp ext' → SearchSparseInv F0 h' vs' →
      (SearchPrepMem hp h' ext' vs' ⋆ wasmMemBytes memBase wmem ⋆ R) m' → Q (1#64, ()) m') :
    wp Γ Q X
      (vgCommitClauseLoopSub hp h.tmp_lits outK32 rhs32 ovAddr (J, ())
        limit32) m := by
  have hTmpLenS : vs.tmp_lits.length = h.max_vars.toNat :=
    hx.lens .tmp_lits preprocessArrs_has_tmp_lits
  have hTakeS : outK ≤ vs.tmp_lits.length :=
    hTmpLenS.symm ▸ Nat.le_trans (hOvsLen ▸ pairwise_lt_len_le hPw hVars)
      hx.bounds.dense.cur_vars_le
  have hOutK3 : 3 ≤ outK := by rcases hK34 with rfl | rfl <;> decide
  have hOutK4 : outK ≤ 4 := by rcases hK34 with rfl | rfl <;> decide
  have h2k : 2 ^ outK ≤ 16 := by rcases hK34 with rfl | rfl <;> decide
  have hLimVal : limit32 = BitVec.ofNat 32 (2 ^ outK) := by
    rw [hLim32, hOutK32]; rcases hK34 with rfl | rfl <;> decide
  have hLimToNat : limit32.toNat = 2 ^ outK := by
    rw [hLimVal, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt h2k (by decide))]
  have hLenK : outK32.toNat = outK := by
    rw [hOutK32, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hOutK4 (by decide))]
  let Inv : Tup Val [i32] → Mem 64 → Prop := fun (m32, ()) mCur =>
    ∃ (hCur : FullHdr) (vsCur : ArrVals) (mIdx : Nat),
      m32 = BitVec.ofNat 32 mIdx ∧
      h.CfgEq hCur ∧ hCur.cur_vars = h.cur_vars ∧ hCur.fuel = h.fuel ∧
      mIdx ≤ 2 ^ outK ∧ XgHdrInv F0 F_cur hp hCur ext vsCur ∧
      (SearchPrepMem hp hCur ext vsCur ⋆ wasmMemBytes memBase wmem ⋆ R) mCur
  unfold vgCommitClauseLoopSub
  refine wp_loop_inv Inv (fun (m32, ()) _ => 2 ^ outK - m32.toNat) ?_ ?_
  · intro _ hJm
    exact head_wp_jump rfl rfl <| hJm (0#32, ()) m
      ⟨h, vs, 0, rfl, rfl, rfl, rfl, Nat.zero_le _, hx, hm⟩
  · rintro Jm ⟨m32, ⟨⟩⟩ mCur ⟨hCur, vsCur, mIdx, rfl, hcfgCur, hcvCur, hflCur, hMLe, hxCur, hmCur⟩
      hRec
    rw [Blocks.get_here]
    have hm32 : mIdx < 2 ^ 32 := Nat.lt_of_le_of_lt (Nat.le_trans hMLe h2k) (by decide)
    have hmToNat : (BitVec.ofNat 32 mIdx).toNat = mIdx := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hm32]
    refine cc_jnz_ult (fun hmLt_raw => ?_) (fun _ =>
      head_wp_jump rfl rfl <| hJ hCur vsCur mCur hcfgCur hcvCur hflCur hxCur hmCur)
    have hmLt : mIdx < 2 ^ outK := by
      dsimp only [Arg.val] at hmLt_raw; rwa [hmToNat, hLimToNat] at hmLt_raw
    have hmFin : mIdx < 32 := Nat.lt_of_lt_of_le hmLt (Nat.le_trans h2k (by decide))
    refine cc_join0 (fun mJ =>
        ∃ hJ vsJ, h.CfgEq hJ ∧ hJ.cur_vars = h.cur_vars ∧ hJ.fuel = h.fuel ∧
          XgHdrInv F0 F_cur hp hJ ext vsJ ∧
          (SearchPrepMem hp hJ ext vsJ ⋆ wasmMemBytes memBase wmem ⋆ R) mJ) ?_ ?_
    · rintro _ mJ ⟨hJ, vsJ, hcfgJ, hcvJ, hflJ, hxJ, hmJ⟩
      have hm1 := bv32_zext64_add1_trunc32_ofNat hm32
      have hm1ToNat : (BitVec.ofNat 32 (mIdx + 1)).toNat = mIdx + 1 := by
        rw [BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.le_trans hMLe h2k) 1)
            (by decide))]
      exact head_wp_zext rfl (by decide) <| head_wp_add rfl rfl <| head_wp_trunc rfl (by decide) <|
        head_wp_jump rfl rfl <| hRec _ mJ
          (by dsimp only [vals, Arg.val]; rw [hm1, hm1ToNat, hmToNat]
              exact Nat.sub_lt_sub_left hmLt (Nat.lt_succ_self mIdx))
          ⟨hJ, vsJ, mIdx + 1, hm1, hcfgJ, hcvJ, hflJ, hmLt, hxJ, hmJ⟩
    · intro Js hJs
      refine head_wp_call rfl <| hPop (BitVec.ofNat 32 mIdx, ()) mCur _ X ?_
      refine head_wp_and rfl rfl <| head_wp_xor rfl rfl <| cc_jnz_eq (fun hEq => ?_)
        (fun _ => head_wp_jump rfl rfl <|
          hJs mCur ⟨hCur, vsCur, hcfgCur, hcvCur, hflCur, hxCur, hmCur⟩)
      change swarPopcnt32 (BitVec.ofNat 32 mIdx) &&& 1#32 = rhs32 ^^^ 1#32 at hEq
      have hParEq : (swarPopcnt32 (BitVec.ofNat 32 mIdx) &&& 1#32 == 1#32) = !(rhs == 1#8) := by
        rw [hRhs32] at hEq
        rcases bv8_eq0_or_eq1 hRhs with rfl | rfl <;> (rw [hEq]; rfl)
      have hParK : maskParity ovs.length mIdx = !(rhs == 1#8) := by
        rw [hOvsLen, ← maskParity_5_eq_of_lt hK34 hmLt,
          ← swarPopcnt32_and1_eq_maskParity5 ⟨mIdx, hmFin⟩, hParEq]
      have hEnt := entails_xorMaskClause_of_xorVarsSound hXs hParK
      have hmv : hCur.max_vars.toNat = h.max_vars.toNat :=
        congrArg BitVec.toNat (congrArg FullHdrCfg.max_vars hcfgCur)
      have hTakeCur : outK ≤ vsCur.tmp_lits.length := by
        change outK ≤ (vsCur.get .tmp_lits).length
        rw [hxCur.lens .tmp_lits preprocessArrs_has_tmp_lits]
        change outK ≤ hCur.max_vars.toNat; rw [hmv, ← hTmpLenS]; exact hTakeS
      have hTmpPtr : hCur.tmp_lits = h.tmp_lits := congrArg FullHdrCfg.tmp_lits hcfgCur
      rw [← hTmpPtr]
      refine vg_commit_write_tmp_loop_wp hxCur hw64 hOvBnd hOv hK34 hOutK32 hOvsLen
        hOvsGet (fun v hv => var_lt_2p30 hx (hVars v hv)) hTakeCur hmCur ?_
      intro tmp' mTmp hTmpLen' hTmpMap hmTmp
      let vsTmp := vsCur.set .tmp_lits tmp'
      have hxTmp : XgHdrInv F0 F_cur hp hCur ext vsTmp := xgHdrInv_set_tmp hxCur hTmpLen'
      rw [hmToNat] at hTmpMap
      refine wp_join_state1 (t := .bool) (fun b : Bool => b)
        (fun _ mB => XgHdrInv F0 F_cur hp hCur ext vsTmp ∧
          (SearchPrepMem hp hCur ext vsTmp ⋆ wasmMemBytes memBase wmem ⋆ R) mB) ?_ ?_
      · rintro _ found mB ⟨hxB, hmB⟩
        rw [Blocks.get_here]
        refine cc_join0 (fun mJ =>
            ∃ hJ vsJ, h.CfgEq hJ ∧ hJ.cur_vars = h.cur_vars ∧ hJ.fuel = h.fuel ∧
              XgHdrInv F0 F_cur hp hJ ext vsJ ∧
              (SearchPrepMem hp hJ ext vsJ ⋆ wasmMemBytes memBase wmem ⋆ R) mJ) ?_ ?_
        · rintro _ mJ ⟨hJ, vsJ, hcfgJ, hcvJ, hflJ, hxJ, hmJ⟩
          exact head_wp_jump rfl rfl <| hJs mJ ⟨hJ, vsJ, hcfgJ, hcvJ, hflJ, hxJ, hmJ⟩
        · intro Js3 hJs3
          refine head_wp_jnz rfl
            (fun _ => head_wp_jump rfl rfl <|
              hJs3 mB ⟨hCur, vsTmp, hcfgCur, hcvCur, hflCur, hxB, hmB⟩)
            (fun _ => ?_)
          have hTakeBnd : outK32.toNat ≤ hCur.max_vars.toNat := by
            rw [hLenK, hmv, ← hTmpLenS]; exact hTakeS
          have hLitsLt : ∀ l ∈ (vsTmp.tmp_lits.take outK32.toNat).map BitVec.toNat,
              l < 2 * hCur.cur_vars.toNat := fun l hl => by
            change l ∈ (tmp'.take outK32.toNat).map BitVec.toNat at hl
            rw [hLenK, hTmpMap] at hl; rw [hcvCur]; exact xorMaskClause_lits_lt hVars l hl
          have hNodup : ((vsTmp.tmp_lits.take outK32.toNat).map fun x => x.toNat / 2).Nodup := by
            change ((tmp'.take outK32.toNat).map fun x => x.toNat / 2).Nodup
            have hMapDiv : (List.take outK tmp').map (fun x => x.toNat / 2) =
                (xorMaskClause ovs mIdx).map (· / 2) := by
              rw [← hTmpMap, List.map_map]; rfl
            rw [hLenK, hMapDiv, xorMaskClause_vars_eq]
            exact hPw.imp fun hab => Nat.ne_of_lt hab
          have hEntCl : (cnfOfClauses F_cur).EntailsClause (cnfClause
              ((vsTmp.tmp_lits.take outK32.toNat).map BitVec.toNat)) := by
            change (cnfOfClauses F_cur).EntailsClause
              (cnfClause ((tmp'.take outK32.toNat).map BitVec.toNat))
            rw [hLenK, hTmpMap]; exact hEnt
          exact head_wp_call rfl <|
            prep_newClause_call_wp hAddC hxB (len := outK32) (glue := outK32)
              (red := false) (hLenK.symm ▸ hOutK3) hTakeBnd hLitsLt hNodup hEntCl
              (R := wasmMemBytes memBase wmem ⋆ R) (sep_r hmB)
              fun r h' vs' m' hcfg1' hcv1' hcl1' hfl1' _ hx' hm' =>
                cc_jnz_eq (fun _ => head_wp_ret rfl <|
                  hk1 h' ext vs' m' (FullHdr.CfgEq.trans hcfgCur hcfg1')
                    hx'.bounds hx'.lens hcl1' (by rw [hfl1', hflCur]; exact Nat.le_refl _)
                    hx'.geom hx'.inv.toSparse (sep_l hm'))
                (fun _ => head_wp_jump rfl rfl <|
                  hJs3 m' ⟨h', vs', FullHdr.CfgEq.trans hcfgCur hcfg1',
                    hcv1'.trans hcvCur, hfl1'.trans hflCur, hx', sep_l hm'⟩)
      · intro Js2 hJs2
        have hTmpGe : outK ≤ tmp'.length := by rw [hTmpLen', hmv, ← hTmpLenS]; exact hTakeS
        have hTake3 : 3 ≤ tmp'.length := Nat.le_trans hOutK3 hTmpGe
        have hmCarved : (array (t := i32) hCur.tmp_lits tmp' ⋆
            ((Eq (hCur.At hp) ⋆ array64 (hp - 2304#64) ext ⋆
              ArrSet hCur (preprocessArrs.erase .tmp_lits) vsTmp ⋆ swpSchedRegion hCur) ⋆
              wasmMemBytes memBase wmem ⋆ R)) mTmp := by
          have hmTmp' := hmTmp
          rw [searchPrepMem_carve_tmp] at hmTmp'
          change ((array (t := i32) hCur.tmp_lits tmp' ⋆ _) ⋆ _ ⋆ _) mTmp at hmTmp'
          rw [sep_assoc (array (t := i32) hCur.tmp_lits tmp'),
            sep_assoc (array (t := i32) hCur.tmp_lits tmp')] at hmTmp'
          exact hmTmp'
        refine cc_jnz_eq (fun _ => ?_) (fun _ =>
          head_wp_jump rfl rfl <| hJs2 false mTmp ⟨hxTmp, hmTmp⟩)
        have h0lt : 0 < tmp'.length := Nat.lt_of_lt_of_le (by decide) hTake3
        have h1lt : 1 < tmp'.length := Nat.lt_of_lt_of_le (by decide) hTake3
        have h2lt : 2 < tmp'.length := Nat.lt_of_lt_of_le (by decide) hTake3
        have h0take : 0 < (List.take outK tmp').length := by
          rw [List.length_take, Nat.min_eq_left hTmpGe]; exact Nat.lt_of_lt_of_le (by decide) hOutK3
        have hMem0 : tmp'[0] ∈ List.take outK tmp' := by
          have h := List.getElem_mem h0take; rw [List.getElem_take] at h; exact h
        have h0mem : tmp'[0].toNat ∈ xorMaskClause ovs mIdx :=
          hTmpMap ▸ List.mem_map.mpr ⟨tmp'[0], hMem0, rfl⟩
        have hla : tmp'[0].toNat < 2 * hCur.cur_vars.toNat :=
          hcvCur.symm ▸ xorMaskClause_lits_lt hVars _ h0mem
        exact cc_ld_tmp_imm h0lt (by decide) hmCarved <|
          cc_ld_tmp_imm h1lt (by decide) hmCarved <|
          cc_ld_tmp_imm h2lt (by decide) hmCarved <|
          head_wp_call rfl <| prep_hasTernary_call_wp hHasTern hxTmp
            (a := tmp'[0]) (b := tmp'[1]) (cl := tmp'[2]) hla
            (R := wasmMemBytes memBase wmem ⋆ R) (sep_r hmTmp) fun ok =>
            head_wp_jump rfl rfl <| hJs2 ok mTmp ⟨hxTmp, hmTmp⟩

end LeanQbe.T.Examples.Vibesat.Proofs.XorGaussWasm
