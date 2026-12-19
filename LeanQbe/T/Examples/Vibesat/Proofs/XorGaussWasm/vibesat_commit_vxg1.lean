/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Vibesat.Spec.XorGaussWasm
public import LeanQbe.T.Examples.Vibesat.Src.XorGaussWasm
public import LeanQbe.T.Examples.Kissat.Spec.Watch
public import LeanQbe.T.Examples.Kissat.Spec.Clause
public import LeanQbe.T.Examples.Kissat.Proofs.Search.Callees
public import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Examples.Vibesat.Proofs.XorGaussWasm.Basic
import LeanQbe.T.Examples.Vibesat.Proofs.XorGaussWasm.CommitDeps
import LeanQbe.T.Examples.Vibesat.Proofs.XorGaussWasm.CommitCases
import LeanQbe.T.Logic.FrameCalc.HeadRules
meta import LeanQbe.T.Logic.FrameCalcExt.SubExpr
import LeanQbe.T.Examples.Kissat.Proofs.Search.Basic

/-!
# `FC.Head` WP Soundness Proof for `vibesat_commit_vxg1`
(`Proofs.XorGaussWasm.vibesat_commit_vxg1`)

Verifies `Part2.vibesat_commit_vxg1_body` against `Spec.XorGaussWasm.vibesatCommitVxg1Spec`
over `SearchPrepMem` (`39` arrays + `M6HdrExt`) and `wasmMemBytes`, using `CommitDeps` and
`CommitCases` with pure `FC.Head` head-stepping.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Vibesat.Proofs.XorGaussWasm

open Std.Internal.Sat Std.ExtHashMap LeanQbe.T LeanQbe.T.FC FC.Head
open LeanQbe.T.Examples.Kissat.Ref LeanQbe.T.Examples.Kissat.Spec
  LeanQbe.T.Examples.Kissat.Spec.Dense LeanQbe.T.Examples.Kissat.Spec.Watch
  LeanQbe.T.Examples.Kissat.Spec.Clause LeanQbe.T.Examples.Kissat.Spec.Search
  LeanQbe.T.Examples.Kissat.Proofs.Search
open LeanQbe.T.Examples.Vibesat.Ref LeanQbe.T.Examples.Vibesat.Spec
  LeanQbe.T.Examples.Vibesat.Spec.XorGaussWasm LeanQbe.T.Examples.Vibesat.Src

/-! ## 0. Private `FC.Head`, Header & Wasm Byte-Load Micro-Helpers -/

private abbrev StepInv (F0 : CNF Nat) (F_cur : List (List Nat)) (hp memBase : BitVec 64)
    (h : FullHdr) (ext : List (BitVec 64)) (wmem : List UInt8) (R : Mem 64 → Prop)
    (mJ : Mem 64) : Prop :=
  ∃ hJ vsJ, h.CfgEq hJ ∧ hJ.cur_vars = h.cur_vars ∧ hJ.fuel.toNat ≤ h.fuel.toNat ∧
    XgHdrInv F0 F_cur hp hJ ext vsJ ∧
    (SearchPrepMem hp hJ ext vsJ ⋆ wasmMemBytes memBase wmem ⋆ R) mJ

private abbrev CommitPost (F0 : CNF Nat) (hp memBase : BitVec 64) (h : FullHdr)
    (wmem : List UInt8) (R : Mem 64 → Prop) (Q : Post [i64]) : Prop :=
  ∀ (r : BitVec 64) h' ext' vs' m', M6Geom hp ext' → h.CfgEq h' → SearchHdrBounds h' →
    ArrLensOk h' preprocessArrs vs' → (r = 0#64 ∨ r = 1#64 ∨ r = 10#64 ∨ r = 20#64) →
    h'.cur_level = 0#64 → h'.fuel.toNat ≤ h.fuel.toNat → (r = 20#64 → F0.Unsat) →
    (r = 1#64 → SearchSparseInv F0 h' vs' ∧ h'.cur_level = 0#64) →
    (r = 10#64 → h'.extend_len.toNat ≤ h'.extend_cap.toNat) →
    (SearchPrepMem hp h' ext' vs' ⋆ wasmMemBytes memBase wmem ⋆ R) m' → Q (r, ()) m'

private theorem sep_focus_hdr {hp : BitVec 64} {h : FullHdr} {ext : List (BitVec 64)}
    {vs : ArrVals} {R : Mem 64 → Prop} :
    (SearchPrepMem hp h ext vs ⋆ R) =
      (Eq (h.At hp) ⋆ (array64 (hp - 2304#64) ext ⋆ ArrSet h preprocessArrs vs ⋆
        swpSchedRegion h ⋆ R)) := by
  unfold SearchPrepMem
  rw [sep_assoc (Eq (h.At hp)), sep_assoc (Eq (h.At hp)), sep_assoc (Eq (h.At hp))]

private theorem vc_join0 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {body entry : Tup Cont [[]] → Expr Val Cont rs} (P : Mem 64 → Prop)
    (hBody : ∀ (J : Cont []) mJ, P mJ → wp Γ Q X (body (J, ())) mJ)
    (hEntry : ∀ (J : Cont []), (∀ mJ, P mJ → J () mJ) → wp Γ Q X (entry (J, ())) m) :
    wp Γ Q X (.group (fun Js => .cons (fun _ => body Js) .nil) entry) m :=
  wp_join_state0 (α := Unit) (fun _ mJ => P mJ)
    (fun J _ mJ hp => by rw [Blocks.get_here]; exact hBody J mJ hp)
    (fun J hJ => hEntry J fun mJ hp => hJ () mJ hp)

private theorem vc_fwd_join0 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {J0 : Cont []} {entry : Tup Cont [[]] → Expr Val Cont rs}
    (hEntry : ∀ (J : Cont []), (∀ mJ, J0 () mJ → J () mJ) → wp Γ Q X (entry (J, ())) m) :
    wp Γ Q X (.group (fun _ => .cons (fun _ => .jump J0 ()) .nil) entry) m :=
  vc_join0 (fun mJ => J0 () mJ) (fun _ _ hp => head_wp_jump rfl rfl hp) hEntry

private theorem vc_jnz_eq {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64} {n : Nat}
    {a b : Arg Val (.bits n)} {e₁ e₂ : Expr Val Cont rs}
    (hT : a.val = b.val → wp Γ Q X e₁ m) (hF : a.val ≠ b.val → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .eq (.bits n) .bool rfl) (a, b, ())) fun c =>
      .jnz (.var c.fst) e₁ e₂) m :=
  head_wp_cmp_eq rfl rfl <| head_wp_jnz rfl
    (fun ht => hT (beq_iff_eq.mp ht)) (fun hf => hF (beq_eq_false_iff_ne.mp hf))

private theorem vc_jnz_ne {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64} {n : Nat}
    {a b : Arg Val (.bits n)} {e₁ e₂ : Expr Val Cont rs}
    (hT : a.val ≠ b.val → wp Γ Q X e₁ m) (hF : a.val = b.val → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .ne (.bits n) .bool rfl) (a, b, ())) fun c =>
      .jnz (.var c.fst) e₁ e₂) m :=
  head_wp_cmp_ne rfl rfl <| head_wp_jnz rfl
    (fun ht => hT (bne_iff_ne.mp ht)) (fun hf => hF (bne_eq_false_iff_eq.mp hf))

private theorem vc_ld_tmp_lits {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {hp : BitVec 64} {h : FullHdr} {ext : List (BitVec 64)} {vs : ArrVals} {R : Mem 64 → Prop}
    {k : Val i64 → Expr Val Cont rs}
    (hm : (SearchPrepMem hp h ext vs ⋆ R) m) (hk : wp Γ Q X (k h.tmp_lits) m) :
    wp Γ Q X (.let_ (Op.mk (.add i64) (.var hp, .imm 136#64, ())) fun p =>
      .load i64 (.var p.fst) k) m :=
  head_wp_add rfl rfl (by
    rw [sep_focus_hdr] at hm; have hbl := FullHdr.toBytes_length h
    have hm1 : (bytes hp h.toBytes ⋆ _) m := hm
    rw [bytes_slice hp h.toBytes 136 8 (hbl.symm ▸ (by decide)) (hbl.symm ▸ (by decide)),
      FullHdr.slice_tmp_lits h, sep_assoc] at hm1
    exact wp_load_cell64 hm1 hk)

private theorem vc_st_inconsistent {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {hp : BitVec 64} {h : FullHdr} {ext : List (BitVec 64)} {vs : ArrVals} {R : Mem 64 → Prop}
    {k : Expr Val Cont rs} (hm : (SearchPrepMem hp h ext vs ⋆ R) m)
    (hk : ∀ m', (SearchPrepMem hp (h.set_inconsistent 1#64) ext vs ⋆ R) m' → wp Γ Q X k m') :
    wp Γ Q X (.let_ (Op.mk (.add i64) (.var hp, .imm 1024#64, ())) fun p =>
      .store (t := i64) (.imm 1#64) (.var p.fst) k) m := by
  refine head_wp_add rfl rfl ?_
  rw [sep_focus_hdr] at hm; have hbl := FullHdr.toBytes_length h
  have hlen : 1024 + 8 ≤ h.toBytes.length := hbl.symm ▸ (by decide)
  have hfit : h.toBytes.length ≤ 2 ^ 64 := hbl.symm ▸ (by decide)
  have hm1 : (bytes hp h.toBytes ⋆ _) m := hm
  rw [bytes_slice hp h.toBytes 1024 8 hlen hfit, FullHdr.slice_inconsistent h, sep_assoc] at hm1
  refine wp_store_cell64 hm1 fun m' hm' => hk m' ?_
  rw [sep_focus_hdr, ← ArrSet.congr_hdr (h' := h.set_inconsistent 1#64) rfl,
    show swpSchedRegion (h.set_inconsistent 1#64) = swpSchedRegion h from rfl]
  show (bytes hp (h.set_inconsistent 1#64).toBytes ⋆ _) m'
  rw [← FullHdr.set_inconsistent_toBytes h 1#64,
    bytes_slice_replace hp h.toBytes (Int.toBytes 8 (1#64 : BitVec 64).toInt) 1024 8 hlen
      (Int.toBytes_length _ _) hfit, sep_assoc]
  exact hm'

private theorem wasm_loadInt {P R : Mem 64 → Prop} {memBase : BitVec 64}
    {wmem : List UInt8} {off sz : Nat} {m : Mem 64}
    (hsz : sz ≤ 2 ^ 64) (hw64 : wmem.length < 2 ^ 64) (hoff : off + sz ≤ wmem.length)
    (hm : (P ⋆ wasmMemBytes memBase wmem ⋆ R) m) :
    m.loadInt (memBase + BitVec.ofNat 64 off) sz =
      some (Int.ofBytes ((wmem.drop off).take sz)) := by
  have hm1 : (bytes memBase wmem ⋆ (P ⋆ R)) m := by rw [sep_comm P, sep_assoc] at hm; exact hm
  rw [bytes_slice memBase wmem off sz hoff (Nat.le_of_lt hw64), sep_assoc] at hm1
  exact Mem.loadInt_sep _ _ sz _ m hm1
    (List.length_take_of_le (by rw [List.length_drop]; exact Nat.le_sub_of_add_le' hoff)) hsz

private theorem vc_ld_u8_z32 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {P R : Mem 64 → Prop} {memBase scW dBv : BitVec 64} {wmem : List UInt8}
    {sc : Nat} (d : Nat) {k : Tup Val [i32] → Expr Val Cont rs}
    (hw64 : wmem.length < 2 ^ 64) (hSc : scW = BitVec.ofNat 64 sc) (hd : dBv = BitVec.ofNat 64 d)
    (hoff : sc + d + 1 ≤ wmem.length) (hm : (P ⋆ wasmMemBytes memBase wmem ⋆ R) m)
    (hk : wp Γ Q X (k (BitVec.setWidth 32 (BitVec.ofNat 8 (rdU8 wmem (sc + d)).toNat), ())) m) :
    wp Γ Q X (.let_ (Op.mk (.add i64) (.var (memBase + scW), .imm dBv, ())) fun p =>
      .load i8 (.var p.fst) fun ld => .let_ (Op.mk (.zext 8 32) (.var ld, ())) k) m :=
  head_wp_add rfl rfl <| head_wp_load
    (show (Arg.var _).val = memBase + BitVec.ofNat 64 (sc + d) by
      dsimp only [Arg.val]; rw [hSc, hd, BitVec.add_assoc, ← BitVec.ofNat_add])
    (by change (m.loadInt _ 1).bind (fun i => some (BitVec.ofInt 8 i)) = _
        rw [wasm_loadInt (by decide) hw64 hoff hm]
        exact congrArg some (int_ofBytes_take1_drop_eq_rdU8 hoff)) <|
    head_wp_zext (va := BitVec.ofNat 8 _) rfl (by decide) hk

private theorem add_le_of_add12 {sc n : Nat} (d k : Nat) (hd : d + k ≤ 12) (h : sc + 12 ≤ n) :
    sc + d + k ≤ n :=
  Nat.le_trans (Nat.add_assoc sc d k ▸ Nat.add_le_add_left hd sc) h

private theorem u8_sw32_eq_nat {b : UInt8} {k : Nat} (hk : k < 2 ^ 32)
    (h : (Arg.var (t := i32) (BitVec.setWidth 32 (BitVec.ofNat 8 b.toNat))).val =
      (Arg.imm (t := i32) (BitVec.ofNat 32 k)).val) : b.toNat = k := by
  have h1 := congrArg BitVec.toNat h; dsimp only [Arg.val] at h1
  rwa [BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt b.toNat_lt,
    Nat.mod_eq_of_lt (Nat.lt_trans b.toNat_lt (by decide)), Nat.mod_eq_of_lt hk] at h1

private theorem bv64_zext32_ofNat_mul4 {k : Nat} (hk : k < 2 ^ 32) :
    BitVec.setWidth 64 (BitVec.ofNat 32 k) * 4#64 = BitVec.ofNat 64 (4 * k) :=
  BitVec.eq_of_toNat_eq (by
    rw [BitVec.toNat_mul, BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk,
      Nat.mod_eq_of_lt (Nat.lt_trans hk (by decide)), show (4#64 : BitVec 64).toNat = 4 from rfl,
      Nat.mul_comm, BitVec.toNat_ofNat])

/-! ## 1. Sub-Expression Slices & Inner Dispatch Proof -/

private c0_subexpr! vgCommitInner from XorGaussWasm.Part2.vibesat_commit_vxg1.body at
  [letSkip 1, jnzF, letSkip 1, jnzF, letSkip 1, loadSkip 1, group, body 0,
   letSkip 1, jnzT, letSkip 3, loadSkip 1, letSkip 3, loadSkip 1,
   letSkip 2, loadSkip 1, letSkip 2, loadSkip 1, letSkip 2, loadSkip 1,
   letSkip 1, group, entry]

private c0_subexpr_slice! vgCommitInnerSlice from vgCommitInner at []
  cut [kUnit at [letSkip 1, jnzT, letSkip 1, jnzT, letSkip 4, entry, letSkip 1, jnzT],
       kBin at [letSkip 1, jnzT, letSkip 1, jnzT, letSkip 4, entry,
         letSkip 1, jnzF, entry, letSkip 1, jnzT],
       kClause at [letSkip 1, jnzT, letSkip 1, jnzT, letSkip 4, entry,
         letSkip 1, jnzF, entry, letSkip 1, jnzF, entry, body 0, letSkip 1]]

private c0_subexpr_slice! vgCommitEntrySlice from XorGaussWasm.Part2.vibesat_commit_vxg1.body at []
  cut [kInner at [letSkip 1, jnzF, letSkip 1, jnzF, letSkip 1, loadSkip 1, body 0,
         letSkip 1, jnzT, letSkip 3, loadSkip 1, letSkip 3, loadSkip 1,
         letSkip 2, loadSkip 1, letSkip 2, loadSkip 1, letSkip 2, loadSkip 1,
         letSkip 1, entry],
       kTail at [letSkip 1, jnzF, letSkip 1, jnzF, letSkip 1, loadSkip 1, body 0,
         letSkip 1, jnzF]]

private theorem vg_commit_inner_wp {Γ : Env}
    (hAddU : Γ.Has "kissat_assign_unit" assignUnitSpec)
    (hHasB : Γ.Has "kissat_has_binary" hasBinarySpec)
    (hAddB : Γ.Has "kissat_new_binary_clause" addBinTopSpec)
    (hHasTern : Γ.Has "kissat_has_ternary" hasTernarySpec)
    (hAddC : Γ.Has "kissat_new_clause" newClauseSpec) (hPop : Γ.Has "vg_popcnt32" vgPopcnt32Spec)
    {F0 : CNF Nat} {F_cur : List (List Nat)} {hp memBase : BitVec 64} {nSteps : BitVec 32}
    {h hCur : FullHdr} {ext : List (BitVec 64)} {vsCur : ArrVals} {wmem : List UInt8}
    {memCap off idx : Nat} {R : Mem 64 → Prop} {mCur : Mem 64} {Q : Post [i64]} {X : XPost}
    {Js : Cont []} (hw64 : wmem.length < 2 ^ 64) (hcfgCur : h.CfgEq hCur)
    (hcvCur : hCur.cur_vars = h.cur_vars) (hflCur : hCur.fuel.toNat ≤ h.fuel.toNat)
    (hxCur : XgHdrInv F0 F_cur hp hCur ext vsCur)
    (hmCurF : (SearchPrepMem hp hCur ext vsCur ⋆ wasmMemBytes memBase wmem ⋆ R) mCur)
    (hTbl : CommitStepTableOk wmem memCap off nSteps.toNat F_cur h.cur_vars.toNat)
    (hIdxLt : idx < nSteps.toNat)
    (hJs : ∀ mJ, StepInv F0 F_cur hp memBase h ext wmem R mJ → Js () mJ)
    (hk : CommitPost F0 hp memBase h wmem R Q) :
    let sc := (rdU32At wmem (off + 4 * idx)).toNat
    let scW := BitVec.setWidth 64 (rdU32At wmem (off + 4 * idx))
    wp Γ Q X (vgCommitInner hp h.tmp_lits (memBase + scW)
      (BitVec.setWidth 32 (BitVec.truncate 16 (rdU16At wmem (sc + 4))))
      (BitVec.setWidth 32 (BitVec.ofNat 8 (rdU8 wmem (sc + 6)).toNat))
      (BitVec.setWidth 32 (BitVec.ofNat 8 (rdU8 wmem (sc + 7)).toNat))
      (BitVec.setWidth 32 (BitVec.ofNat 8 (rdU8 wmem (sc + 8)).toNat)) (Js, ())) mCur := by
  intro sc scW
  obtain ⟨hwlen, _, hSteps⟩ := hTbl
  have hStep := hSteps idx hIdxLt
  dsimp only [derivStepOutK, derivStepRhs, derivStepOutVars] at hStep
  obtain ⟨_, hRhs, hScBnd, hPw, hVars, hXs⟩ := hStep
  let nSrcs := (rdU16At wmem (sc + 4)).toNat; let outK := (rdU8 wmem (sc + 6)).toNat
  let rhsBV : BitVec 8 := BitVec.ofNat 8 (rdU8 wmem (sc + 7)).toNat
  let ovOff := sc + 12 + 4 * nSrcs
  let nSrcs32 := BitVec.setWidth 32 (BitVec.truncate 16 (rdU16At wmem (sc + 4)))
  let outK32_0 := BitVec.setWidth 32 (BitVec.ofNat 8 (rdU8 wmem (sc + 6)).toNat)
  let rhs32_0 := BitVec.setWidth 32 rhsBV
  let pad32_0 := BitVec.setWidth 32 (BitVec.ofNat 8 (rdU8 wmem (sc + 8)).toNat)
  have hOvAddrEq : memBase + scW + 12 + BitVec.setWidth 64 nSrcs32 * 4 =
      memBase + BitVec.ofNat 64 ovOff := by
    have hSc64 : scW = BitVec.ofNat 64 sc :=
      BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat])
    have hNs64 : BitVec.setWidth 64 nSrcs32 = BitVec.ofNat 64 nSrcs := BitVec.eq_of_toNat_eq (by
      rw [BitVec.toNat_setWidth, trunc16_rdU16At_toNat, BitVec.toNat_ofNat])
    dsimp only [ovOff]
    rw [hSc64, hNs64, BitVec.add_assoc memBase, BitVec.add_assoc memBase,
      show (12 : BitVec 64) = BitVec.ofNat 64 12 from rfl,
      show (4 : BitVec 64) = BitVec.ofNat 64 4 from rfl,
      ← BitVec.ofNat_add, ← BitVec.ofNat_mul, Nat.mul_comm nSrcs 4, ← BitVec.ofNat_add]
  have hOvAll : ovOff + 4 * outK ≤ wmem.length := by
    rw [hwlen]; dsimp only [ovOff]; rw [Nat.add_assoc, ← Nat.mul_add]; exact hScBnd
  have hSkip : Js () mCur := hJs mCur ⟨hCur, vsCur, hcfgCur, hcvCur, hflCur, hxCur, hmCurF⟩
  let liftJ : ∀ h' vs' m', hCur.CfgEq h' → h'.cur_vars = hCur.cur_vars →
      h'.fuel = hCur.fuel → XgHdrInv F0 F_cur hp h' ext vs' →
      (SearchPrepMem hp h' ext vs' ⋆ wasmMemBytes memBase wmem ⋆ R) m' → Js () m' :=
    fun h' vs' m' hc1' hcv1' hfl1' hx' hm' =>
      hJs m' ⟨h', vs', FullHdr.CfgEq.trans hcfgCur hc1',
        hcv1'.trans hcvCur, hfl1' ▸ hflCur, hx', hm'⟩
  refine wp_slice_opaque3
    (k1 := vgCommitUnitSub hp rhs32_0) (k2 := vgCommitBinSub hp rhs32_0)
    (k3 := vgCommitClauseLoopSub hp h.tmp_lits outK32_0 rhs32_0)
    (vgCommitInnerSlice_eq hp h.tmp_lits (memBase + scW) nSrcs32 outK32_0 rhs32_0 pad32_0 (Js, ()))
    fun kUnit kBin kClause hkUnit hkBin hkClause => ?_
  unfold vgCommitInnerSlice
  refine vc_jnz_ne (fun _ => head_wp_cmp_ugt rfl rfl <| head_wp_jnz rfl (fun _ => ?_)
      (fun _ => head_wp_jump rfl rfl hSkip))
    (fun _ => head_wp_jump rfl rfl hSkip)
  refine head_wp_add (va := memBase + scW) (vb := 12#64) rfl rfl <|
    head_wp_zext (va := nSrcs32) rfl (by decide) <|
    head_wp_mul (va := BitVec.setWidth 64 nSrcs32) (vb := 4#64) rfl rfl <|
    head_wp_add (va := memBase + scW + 12#64) (vb := BitVec.setWidth 64 nSrcs32 * 4#64) rfl rfl <|
    vc_fwd_join0 fun J1 hJ1 => vc_jnz_eq (fun h1 => ?_) (fun _ =>
      vc_fwd_join0 fun J2 hJ2 => vc_jnz_eq (fun h2 => ?_) (fun _ =>
        vc_fwd_join0 fun J3 hJ3 =>
          vc_join0 (fun mC => mCur = mC ∧ (outK = 3 ∨ outK = 4)) ?_ ?_))
  · have hK1 : outK = 1 := u8_sw32_eq_nat (by decide) h1
    have hOv1 : ovOff + 4 ≤ wmem.length := by rwa [hK1] at hOvAll
    dsimp only [outK] at hK1; rw [hK1] at hVars hXs; rw [hkUnit.eq]
    exact vg_commit_case_unit_wp hAddU hxCur hw64 hOv1 hOvAddrEq hRhs
      (hcvCur.symm ▸ hVars _ List.mem_cons_self) hXs hmCurF
      (fun h' vs' m' hc1' hcv1' hfl1' hx' hm' => hJ1 m' (liftJ h' vs' m' hc1' hcv1' hfl1' hx' hm'))
      (fun h' ext' vs' m' hc1' hb' hl' hcl' hfl' hm6' hF0U hm' =>
        hk 20#64 h' ext' vs' m' hm6' (FullHdr.CfgEq.trans hcfgCur hc1')
          hb' hl' (.inr (.inr (.inr rfl))) hcl' (Nat.le_trans hfl' hflCur)
          (fun _ => hF0U) (fun hc => absurd hc (by decide))
          (fun hc => absurd hc (by decide)) hm')
  · have hK2 : outK = 2 := u8_sw32_eq_nat (by decide) h2
    have hOv2 : ovOff + 8 ≤ wmem.length := by rwa [hK2] at hOvAll
    dsimp only [outK] at hK2; rw [hK2] at hVars hXs; rw [hkBin.eq]
    exact vg_commit_case_bin_wp hHasB hAddB hxCur hw64 hOv2 hOvAddrEq hRhs
      (hcvCur.symm ▸ hVars _ List.mem_cons_self)
      (hcvCur.symm ▸ hVars _ (List.mem_cons_of_mem _ List.mem_cons_self)) hXs hmCurF
      (fun h' vs' m' hc1' hcv1' hfl1' hx' hm' =>
        hJ2 m' (hJ1 m' (liftJ h' vs' m' hc1' hcv1' hfl1' hx' hm')))
      (fun r h' ext' vs' m' hc1' hb' hl' hr hcl' hfl' hm6' h20 hm' =>
        hk r h' ext' vs' m' hm6' (FullHdr.CfgEq.trans hcfgCur hc1') hb' hl'
          (hr.elim Or.inl (fun h20e => .inr (.inr (.inr h20e))))
          hcl' (Nat.le_trans hfl' hflCur) h20
          (fun h1e => absurd h1e
            (hr.elim (fun h0 => h0 ▸ (by decide)) (fun h20e => h20e ▸ (by decide))))
          (fun h10 => absurd h10
            (hr.elim (fun h0 => h0 ▸ (by decide)) (fun h20e => h20e ▸ (by decide)))) hm')
  · rintro _ _ ⟨rfl, hK34⟩
    refine head_wp_shl (va := 1#32) (vb := outK32_0) rfl rfl ?_
    have hOutK32 : outK32_0 = BitVec.ofNat 32 outK := BitVec.eq_of_toNat_eq (by
      rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (rdU8 wmem (sc + 6)).toNat_lt])
    have hTmpEq : h.tmp_lits = hCur.tmp_lits := (congrArg FullHdrCfg.tmp_lits hcfgCur).symm
    rw [hkClause.eq, hTmpEq]
    exact vg_commit_case_clause_loop_wp hHasTern hAddC hPop hxCur hw64
      hOvAll hOvAddrEq hK34 hRhs hOutK32 rfl rfl ((List.length_map _).trans List.length_range)
      (fun j hj => by rw [List.getElem?_map, List.getElem?_range hj]; rfl)
      hPw (fun v hv => hcvCur.symm ▸ hVars v hv) hXs hmCurF
      (fun h' vs' m' hc1' hcv1' hfl1' hx' hm' =>
        hJ3 m' (hJ2 m' (hJ1 m' (liftJ h' vs' m' hc1' hcv1' hfl1' hx' hm'))))
      (fun h' ext' vs' m' hc1' hb' hl' hcl' hfl' hm6' hsp' hm' =>
        hk 1#64 h' ext' vs' m' hm6' (FullHdr.CfgEq.trans hcfgCur hc1') hb' hl'
          (.inr (.inl rfl)) hcl' (Nat.le_trans hfl' hflCur)
          (fun hc => absurd hc (by decide)) (fun _ => ⟨hsp', hcl'⟩)
          (fun hc => absurd hc (by decide)) hm')
  · intro JC hJC
    exact vc_jnz_eq
      (fun h3 => head_wp_jump rfl rfl <| hJC mCur ⟨rfl, .inl (u8_sw32_eq_nat (by decide) h3)⟩)
      (fun _ => vc_jnz_eq
        (fun h4 => head_wp_jump rfl rfl <| hJC mCur ⟨rfl, .inr (u8_sw32_eq_nat (by decide) h4)⟩)
        (fun _ => head_wp_jump rfl rfl <| hJ3 mCur (hJ2 mCur (hJ1 mCur hSkip))))

/-! ## 2. Top-Level `vibesat_commit_vxg1` WP Theorem -/

/-- WP soundness proof for `vibesat_commit_vxg1` against `vibesatCommitVxg1Spec`. -/
public theorem vibesat_commit_vxg1_wp (Γ : Env)
    (hAddU : Γ.Has "kissat_assign_unit" assignUnitSpec)
    (hHasB : Γ.Has "kissat_has_binary" hasBinarySpec)
    (hAddB : Γ.Has "kissat_new_binary_clause" addBinTopSpec)
    (hHasTern : Γ.Has "kissat_has_ternary" hasTernarySpec)
    (hAddC : Γ.Has "kissat_new_clause" newClauseSpec)
    (hPop : Γ.Has "vg_popcnt32" vgPopcnt32Spec)
    (hProp : Γ.Has "kissat_search_propagate" searchPropagateSpec) :
    ∀ xs m Q X, vibesatCommitVxg1Spec xs m Q X →
      Func.wp Γ XorGaussWasm.Part2.vibesat_commit_vxg1_body xs m Q X := by
  rintro ⟨hp, memBase, stepOffAddr, nSteps, provenUnsat, ⟨⟩⟩ m Q X hPre
  change BitVec 64 at hp memBase stepOffAddr
  change BitVec 32 at nSteps provenUnsat
  obtain ⟨F0, F_cur, h, ext, vs, wmem, memCap, R,
    hx, hCap, hUnsat, hTblCases, hm, hk⟩ := hPre
  refine FC.Ext.func_wp_eq
    (vgCommitEntrySlice_eq hp memBase stepOffAddr nSteps provenUnsat) ?_
  refine wp_slice_opaque2 (k1 := vgCommitInner hp) (k2 := vgCommitTailSub hp) rfl
    fun kInner kTail hkInner hkTail => ?_
  unfold vgCommitEntrySlice
  refine vc_jnz_ne (fun hpu => ?_) (fun hp0 => ?_)
  · have hF0U := hx.inv.witness.ext_sound.2 (hUnsat hpu)
    have hinc := xgHdrInv_set_inconsistent_bounds hx
    exact vc_st_inconsistent (by rw [sep_assoc] at hm; exact hm) fun m' hm' => head_wp_ret rfl <|
      hk 20#64 (h.set_inconsistent 1#64) ext vs m' hx.geom hinc.1
        hinc.2.1 hinc.2.2.1 (.inr (.inr (.inr rfl))) hinc.2.2.2.1
        (hinc.2.2.2.2.symm ▸ Nat.le_refl _) (fun _ => hF0U)
        (fun hc => absurd hc (by decide)) (fun hc => absurd hc (by decide))
        (by rw [← sep_assoc] at hm'; exact hm')
  · refine vc_jnz_eq (fun _ => head_wp_ret rfl <|
      hk 1#64 h ext vs m hx.geom rfl hx.bounds hx.lens (.inr (.inl rfl))
        hx.level0 (Nat.le_refl _) (fun hc => absurd hc (by decide))
        (fun _ => ⟨hx.inv.toSparse, hx.level0⟩) (fun hc => absurd hc (by decide)) hm)
      (fun hnNe => ?_)
    rcases hTblCases hp0 with h0 | ⟨off, rfl, hTbl⟩
    · exact absurd (BitVec.eq_of_toNat_eq h0) hnNe
    · have ⟨hwlen, hStepBnd, hSteps⟩ := hTbl
      have hw64 : wmem.length < 2 ^ 64 := hwlen.symm ▸ hCap
      refine vc_ld_tmp_lits (by rw [sep_assoc] at hm; exact hm) ?_
      let Inv : Tup Val [i32] → Mem 64 → Prop := fun (idx32, ()) mCur =>
        ∃ idx, idx32 = BitVec.ofNat 32 idx ∧ idx ≤ nSteps.toNat ∧
          StepInv F0 F_cur hp memBase h ext wmem R mCur
      refine wp_loop_inv Inv (fun (idx32, ()) _ => nSteps.toNat - idx32.toNat) ?_ ?_
      · intro _ hJ
        exact head_wp_jump rfl rfl <|
          hJ (0#32, ()) m ⟨0, rfl, Nat.zero_le _, h, vs, rfl, rfl, Nat.le_refl _, hx, hm⟩
      · rintro J ⟨idx32, ⟨⟩⟩ mCur
          ⟨idx, rfl, hIdxLe, hCur, vsCur, hcfgCur, hcvCur, hflCur, hxCur, hmCurF⟩ hRec
        rw [Blocks.get_here]
        have hIdx32 : idx < 2 ^ 32 := Nat.lt_of_le_of_lt hIdxLe nSteps.isLt
        have hIdxToNat : (BitVec.ofNat 32 idx).toNat = idx :=
          (BitVec.toNat_ofNat _ _).trans (Nat.mod_eq_of_lt hIdx32)
        refine head_wp_cmp_ult rfl rfl <| head_wp_jnz rfl (fun hIdxLt_b => ?_) (fun _ => ?_)
        · have hIdxLt : idx < nSteps.toNat := by
            have h1 := of_decide_eq_true hIdxLt_b
            dsimp only [Arg.val] at h1; rwa [hIdxToNat] at h1
          obtain ⟨_, _, hScBnd, _, _, _⟩ := hSteps idx hIdxLt
          have hOff4 : off + 4 * idx + 4 ≤ wmem.length := Nat.le_trans (by
            rw [Nat.add_assoc, ← Nat.mul_succ]
            exact Nat.add_le_add_left (Nat.mul_le_mul_left 4 hIdxLt) off) (hwlen ▸ hStepBnd)
          let sc := (rdU32At wmem (off + 4 * idx)).toNat
          let scW := BitVec.setWidth 64 (rdU32At wmem (off + 4 * idx))
          have hSc64 : scW = BitVec.ofNat 64 sc :=
            BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat])
          have hSc12 : sc + 12 ≤ wmem.length := Nat.le_trans (Nat.le_add_right _ _) (hwlen ▸ hScBnd)
          refine head_wp_zext (va := BitVec.ofNat 32 idx) rfl (by decide) <|
            head_wp_mul (va := BitVec.setWidth 64 (BitVec.ofNat 32 idx)) (vb := 4#64) rfl rfl <|
            head_wp_add (va := memBase + BitVec.ofNat 64 off)
              (vb := BitVec.setWidth 64 (BitVec.ofNat 32 idx) * 4#64) rfl rfl <|
            head_wp_load (show (Arg.var _).val = memBase + BitVec.ofNat 64 (off + 4 * idx) by
              dsimp only [Arg.val]
              rw [bv64_zext32_ofNat_mul4 hIdx32, BitVec.add_assoc, ← BitVec.ofNat_add]) (by
              change (mCur.loadInt _ 4).bind (fun i => some (BitVec.ofInt 32 i)) = _
              rw [wasm_loadInt (by decide) hw64 hOff4 hmCurF]
              exact congrArg some (int_ofBytes_take4_drop_eq_rdU32At hOff4)) <|
            head_wp_zext (va := rdU32At wmem (off + 4 * idx)) rfl (by decide) <|
            head_wp_add (va := memBase) (vb := scW) rfl rfl <|
            head_wp_add (va := memBase + scW) (vb := 4#64) rfl rfl <|
            head_wp_load (show (Arg.var _).val = memBase + BitVec.ofNat 64 (sc + 4) by
              dsimp only [Arg.val]; rw [hSc64, BitVec.add_assoc]
              exact congrArg (memBase + ·) (BitVec.ofNat_add sc 4).symm) (by
              have h42 := add_le_of_add12 4 2 (by decide) hSc12
              change (mCur.loadInt _ 2).bind (fun i => some (BitVec.ofInt 16 i)) = _
              rw [wasm_loadInt (by decide) hw64 h42 hmCurF]
              exact congrArg some (int_ofBytes_take2_drop_eq_rdU16At h42)) <|
            head_wp_zext (va := BitVec.truncate 16 (rdU16At wmem (sc + 4))) rfl (by decide) <|
            vc_ld_u8_z32 6 hw64 hSc64 rfl (add_le_of_add12 6 1 (by decide) hSc12) hmCurF <|
            vc_ld_u8_z32 7 hw64 hSc64 rfl (add_le_of_add12 7 1 (by decide) hSc12) hmCurF <|
            vc_ld_u8_z32 8 hw64 hSc64 rfl (add_le_of_add12 8 1 (by decide) hSc12) hmCurF <|
            vc_join0 (StepInv F0 F_cur hp memBase h ext wmem R) ?_ ?_
          · rintro _ mJ hStepJ
            have hIdx1 : BitVec.ofNat 32 idx + 1#32 = BitVec.ofNat 32 (idx + 1) :=
              (BitVec.ofNat_add idx 1).symm
            exact head_wp_add (va := BitVec.ofNat 32 idx) (vb := 1#32) rfl rfl <|
              head_wp_jump rfl rfl <| hRec _ mJ
                (by dsimp only [vals, Arg.val]
                    rw [hIdx1, BitVec.toNat_ofNat,
                      Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hIdxLt nSteps.isLt), hIdxToNat]
                    exact Nat.sub_lt_sub_left hIdxLt (Nat.lt_succ_self idx))
                ⟨idx + 1, hIdx1, hIdxLt, hStepJ⟩
          · intro Js hJs
            rw [hkInner.eq]
            exact vg_commit_inner_wp hAddU hHasB hAddB hHasTern hAddC hPop hw64
              hcfgCur hcvCur hflCur hxCur hmCurF hTbl hIdxLt hJs hk
        · rw [hkTail.eq]
          exact vg_commit_tail_wp hProp hxCur hmCurF
            fun r h' ext' vs' m' hm6' hc' hb' hl' hr hcl' hfl' h20 h1 h10 hm' =>
              hk r h' ext' vs' m' hm6' (FullHdr.CfgEq.trans hcfgCur hc') hb' hl' hr hcl'
                (Nat.le_trans hfl' hflCur) h20 h1 h10 hm'

end LeanQbe.T.Examples.Vibesat.Proofs.XorGaussWasm
