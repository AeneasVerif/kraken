/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Cpc.CheckCore.Src.SubArt
public import LeanQbe.T.Examples.Cpc.CheckCore.Spec.Validate
public import LeanQbe.T.Examples.Cpc.CheckCore.Spec.Rules
public import LeanQbe.T.Examples.Cpc.CheckCore.Spec.SubDispatch
public import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.SubLink
import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Sub.Art4
import LeanQbe.T.Examples.Bitblast.Proofs.Lib.Arena
import LeanQbe.T.Examples.Bitblast.Proofs.Lib.DriverHelpers
import LeanQbe.T.Examples.Bitblast.Proofs.Lib.SpecsLemmas
import LeanQbe.T.Examples.Bitblast.Proofs.Lib.ProofPrelude
import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.SubBridges1
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.RegionBytes
import LeanQbe.T.Logic.FrameCalcExt.SubExpr
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Sub.Art1
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Native.Std3Guard

/-!
# Shared `StepOp.subArt` (`0x0088`) Top-Level WP Proofs & Segment Certificate (`Proofs.Sub.Art`)

Verifies (`set_option framecalc.check true`, `<= std3`, clean kernel proofs) the top-level
`SubArt` lowering verifier and bitblast+LRAT
dispatcher over unified `CpcState` (`PROB ‖ CERT.NODEX`) and `O(1)` `step_ptr`:
- `cpc_bv_lower_verify_wp` (`29`)
- `cpc_check_sub_art_wp` (`30`)
- `cpcSubArt_tableImpl : TableImpl Γ cpc_sub_art_fns subArtSpecs` (`30` functions)
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Sub

open Std Std.Internal.Sat Std.ExtHashMap Std.Tactic.BVDecide
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Native LeanQbe.T.ProofUtil
open LeanQbe.T.FC.RegionBytes LeanQbe.T.FC.Index64 LeanQbe.T.FC.BytesU32 LeanQbe.T.FC.Ext
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf LeanQbe.T.Examples.Bitblast.Proofs.Lib
open LeanQbe.T.Examples.Cpc.SmtLib2 LeanQbe.T.Examples.Cpc.SmtLib2.Ops
open LeanQbe.T.Examples.Cpc.Wire LeanQbe.T.Examples.Cpc.Dag LeanQbe.T.Examples.LratBytes
open LeanQbe.T.Examples.Bitblast.Ref LeanQbe.T.Examples.Bitblast.Ref.BVProg
open LeanQbe.T.Examples.Bitblast.Src LeanQbe.T.Examples.Bitblast.Spec
open LeanQbe.T.Examples.Bitblast.Spec.Validate LeanQbe.T.Examples.Bitblast.Spec.Tseitin
open LeanQbe.T.Examples.Bitblast.Spec.Driver LeanQbe.T.Examples.Bitblast.Proofs.Lib
open LeanQbe.T.Examples.Bitblast.Proofs.Full LeanQbe.T.Examples.Cpc.CheckCore.Src
open LeanQbe.T.Examples.Cpc.CheckCore.Src.SubCcLfk LeanQbe.T.Examples.Cpc.CheckCore.Src.SubArt
open LeanQbe.T.Examples.Cpc.CheckCore.Spec LeanQbe.T.Examples.Cpc.CheckCore.Spec.Validate
open LeanQbe.T.Examples.Cpc.CheckCore.Spec.Rules LeanQbe.T.Examples.Cpc.CheckCore.Spec.SubDispatch
open LeanQbe.T.Examples.Cpc.CheckCore.Proofs LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Validate

/-! ## 1. Pure & Workspace Separation Helpers (`<= std3`) -/

private theorem wp_let_tail1 {α : Type} {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {f : α → Expr Val Cont [i64]} {a : α}
    (h : ∀ k1, a = k1 → wp Γ Q X (f k1) m) : wp Γ Q X (f a) m := h a rfl
private theorem wp_let_tail2 {α β : Type} {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {f : α → β → Expr Val Cont [i64]} {a : α} {b : β}
    (h : ∀ k1 k2, a = k1 → b = k2 → wp Γ Q X (f k1 k2) m) : wp Γ Q X (f a b) m := h a b rfl rfl
private theorem le64_of_add_lt {a b : Nat} (h : a + b < 2 ^ 64) : b ≤ 2 ^ 64 :=
  Nat.le_of_lt (Nat.lt_of_le_of_lt (Nat.le_add_left b a) h)
private theorem lt64_of_add_lt_left {a b : Nat} (h : a + b < 2 ^ 64) : a < 2 ^ 64 :=
  Nat.lt_of_le_of_lt (Nat.le_add_right a b) h
private theorem lt64_of_add_lt_right {a b : Nat} (h : a + b < 2 ^ 64) : b < 2 ^ 64 :=
  Nat.lt_of_le_of_lt (Nat.le_add_left b a) h
private theorem bv64_add_ofNat_toNat {p : BitVec 64} {k : Nat} (h : p.toNat + k < 2 ^ 64) :
    (p + BitVec.ofNat 64 k).toNat = p.toNat + k := by
  have hk := bv64_ofNat_toNat_of_lt (lt64_of_add_lt_right h)
  rw [bv64_add_toNat (hk.symm ▸ h), hk]
private theorem bv64_add_ofNat_eq {p : BitVec 64} {a : Nat} {b : BitVec 64}
    (ha : a < 2 ^ 64) (hab : a + b.toNat < 2 ^ 64) :
    p + BitVec.ofNat 64 a + b = p + BitVec.ofNat 64 (a + b.toNat) := by
  rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, bv64_ofNat_toNat_of_lt ha, bv64_ofNat_toNat_of_lt hab,
    Nat.mod_eq_of_lt hab]
private theorem bv64_ptr_slice_fit {p q : BitVec 64} {off len total : Nat}
    (hq : q = p + BitVec.ofNat 64 off) (hbnd : off + len ≤ total)
    (hfit : p.toNat + total < 2 ^ 64) : q.toNat + len < 2 ^ 64 := by
  have h1 : p.toNat + (off + len) < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (Nat.add_le_add_left hbnd p.toNat) hfit
  have hoff : p.toNat + off < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (Nat.add_le_add_left (Nat.le_add_right off len) p.toNat) h1
  rw [hq, bv64_add_ofNat_toNat hoff, Nat.add_assoc]; exact h1
private theorem bv64_sub_mod_of_le {a b : Nat} (hle : a ≤ b) (hb : b < 2 ^ 64) :
    (2 ^ 64 - a + b) % 2 ^ 64 = b - a := by
  have ha : a ≤ 2 ^ 64 := Nat.le_of_lt (Nat.lt_of_le_of_lt hle hb)
  have heq : 2 ^ 64 - a + b = 2 ^ 64 + (b - a) := by
    conv => lhs; rhs; rw [← Nat.add_sub_of_le hle]
    rw [← Nat.add_assoc, Nat.sub_add_cancel ha]
  rw [heq, Nat.add_mod_left, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.sub_le b a) hb)]
private theorem add_le_of_le_sub {a b c : Nat} (hab : a ≤ b) (h : c ≤ b - a) : a + c ≤ b :=
  Nat.add_sub_of_le hab ▸ Nat.add_le_add_left h a
private theorem sub_succ_lt {n i : Nat} (h : i < n) : n - (i + 1) < n - i := by
  rw [Nat.sub_add_eq]; exact Nat.sub_lt (Nat.sub_pos_of_lt h) (by decide)
private theorem eq_of_lt_succ_of_not_lt {j i : Nat} (h1 : j < i + 1) (h2 : ¬ j < i) : j = i :=
  Nat.le_antisymm (Nat.le_of_lt_succ h1) (Nat.le_of_not_lt h2)
private theorem mul4_add4_le_of_lt {i n : Nat} (h : i < n) : 4 * i + 4 ≤ 4 * n :=
  Nat.mul_succ 4 i ▸ Nat.mul_le_mul_left 4 h
private theorem step_arg_rd_bnd {stepOff pos nPrem nArg sw len k : Nat}
    (hstep4 : stepOff % 4 = 0) (hstepBnd : stepOff + 4 * sw ≤ len)
    (hposBnd : pos + 4 + nPrem + nArg ≤ sw) (hk : k < nArg) :
    4 * (stepOff / 4 + pos + (4 + nPrem + k)) + 4 ≤ len := by
  have h4 : 4 * (stepOff / 4) = stepOff := Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hstep4)
  rw [Nat.mul_add, Nat.mul_add, h4, Nat.add_assoc stepOff, ← Nat.mul_add,
    Nat.add_assoc stepOff, ← Nat.mul_succ]
  refine Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left 4 ?_) stepOff) hstepBnd
  rw [← Nat.add_assoc pos, ← Nat.add_assoc pos 4 nPrem]
  exact Nat.le_trans (Nat.add_le_add_left hk (pos + 4 + nPrem)) hposBnd
private theorem wp_ld_sh0 {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {p : BitVec 64} {sh : CpcStepHdr} {R : Mem 64 → Prop} {a : Arg Val i64}
    {k : Val i32 → Expr Val Cont rs} (hm : (bytes p sh.toBytes ⋆ R) m) (ha : a.val = p)
    (hk : wp Γ Q X (k sh.opc_flags) m) : wp Γ Q X (.load i32 a k) m :=
  wp_load_bytes_zero rfl (by decide) hm ha (by rw [sh.toBytes_length]; decide)
    (by rw [sh.toBytes_length]; decide) sh.slice_opc_flags hk
private theorem wp_ld_sh_off {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    (off : Nat) {p : BitVec 64} {sh : CpcStepHdr} {v : BitVec 32} {R : Mem 64 → Prop}
    {a : Arg Val i64} {k : Val i32 → Expr Val Cont rs} (hm : (bytes p sh.toBytes ⋆ R) m)
    (ha : a.val = p + BitVec.ofNat 64 off) (ho : off + 4 ≤ 16)
    (hsl : (sh.toBytes.drop off).take 4 = Int.toBytes 4 v.toInt)
    (hk : wp Γ Q X (k v) m) : wp Γ Q X (.load i32 a k) m :=
  wp_load_bytes_off off rfl (by decide) hm ha (by rw [sh.toBytes_length]; exact ho)
    (by rw [sh.toBytes_length]; decide) hsl hk

private theorem bvp_gate_and_children_bool {progBytes : List UInt8}
    {vars : BinTree VarEntry} {cwords : BinTree Nat}
    {nodes : BinTree ProgNode} {prog : BVLogicalExpr}
    (hp : ParsedBVP1 progBytes vars cwords nodes prog)
    {cur lhs rhs : Nat}
    (hL : cur < u32At progBytes 3) (hO : bvpNodeField progBytes cur 0 = opGateAnd)
    (hW : bvpNodeField progBytes cur 1 = 1)
    (hA : bvpNodeField progBytes cur 2 = lhs) (hB : bvpNodeField progBytes cur 3 = rhs) :
    (∃ el, nodes.get? lhs = some (.bool el)) ∧
    (∃ er, nodes.get? rhs = some (.bool er)) ∧
    (∀ assign, BvpEvalBool nodes assign rhs True → BvpEvalBool nodes assign lhs True →
      BvpEvalBool nodes assign cur True) := by
  obtain ⟨nd, _, hdec, _, _⟩ := hp.nodes_step cur hL
  change decodeNode vars cwords nodes (bvpNodeField progBytes cur 0) (bvpNodeField progBytes cur 1)
    (bvpNodeField progBytes cur 2) (bvpNodeField progBytes cur 3) (bvpNodeField progBytes cur 4) =
    some nd at hdec
  rw [hO, hW, hA, hB] at hdec; unfold decodeNode mkGateNode at hdec
  simp only [opGateAnd, Nat.blt, Nat.beq] at hdec
  cases hl : nodes.get? lhs with
  | none => simp [hl] at hdec
  | some nl =>
    cases nl with
    | bv _ _ => simp [hl] at hdec
    | bool el =>
      cases hr : nodes.get? rhs with
      | none => simp [hl, hr] at hdec
      | some nr =>
        cases nr with
        | bv _ _ => simp [hl, hr] at hdec
        | bool er =>
          refine ⟨⟨el, rfl⟩, ⟨er, rfl⟩, fun assign hR hL' => ?_⟩
          exact bvpEvalBool_iff_congr ((bvpEvalBool_gate hp hL hO hW hA hB hL' hR).1 rfl)
            ⟨fun _ => trivial, fun _ => ⟨trivial, trivial⟩⟩

private theorem step_subArtArgs_eq {s : StepRec} {po pl : UInt32}
    (hf : s.header.flags = 0) (hna : s.args.size = 2)
    (h0 : s.args[0]'(hna ▸ (by decide : 0 < 2)) = po)
    (h1 : s.args[1]'(hna ▸ (by decide : 1 < 2)) = pl) :
    s.subArtArgs? = some ⟨po.toNat, pl.toNat⟩ := by
  unfold StepRec.subArtArgs?; simp [hna, hf, h0, h1]
private theorem cert_slice_mem {certPtr ptr : BitVec 64} {cert : List UInt8}
    {off len : Nat} {R : Mem 64 → Prop} {m : Mem 64}
    (hptr : ptr = certPtr + BitVec.ofNat 64 off)
    (hbnd : off + len ≤ cert.length) (hfit : cert.length ≤ 2 ^ 64)
    (hm : (bytes certPtr cert ⋆ R) m) :
    sliceBytes cert off len = (cert.drop off).take len ∧
    (sliceBytes cert off len).length = len ∧
    ∃ F : Mem 64 → Prop, (bytes ptr (sliceBytes cert off len) ⋆ F) m ∧
      (∀ m', (bytes ptr (sliceBytes cert off len) ⋆ F) m' → (bytes certPtr cert ⋆ R) m') := by
  have hsp := bytes_slice certPtr cert off len hbnd hfit
  have hlen : (sliceBytes cert off len).length = len := by
    unfold sliceBytes; rw [List.length_take, List.length_drop,
      Nat.min_eq_left (Nat.le_sub_of_add_le (Nat.add_comm off len ▸ hbnd))]
  refine ⟨rfl, hlen, bytes certPtr (cert.take off) ⋆
    bytes (certPtr + BitVec.ofNat 64 (off + len)) (cert.drop (off + len)) ⋆ R, ?_, fun m' hm' => ?_⟩
  · have h1 := hm; rw [hsp, ← hptr] at h1; unfold sliceBytes; fperm h1
  · have h1 : ((bytes (certPtr + BitVec.ofNat 64 off) ((cert.drop off).take len) ⋆
        (bytes certPtr (cert.take off) ⋆
         bytes (certPtr + BitVec.ofNat 64 (off + len)) (cert.drop (off + len)))) ⋆ R) m' := by
      rw [← hptr]; unfold sliceBytes at hm'; fperm hm'
    rwa [← hsp] at h1
private theorem subArt_hdr_so_focus {cfg : BVWorkspaceCfg} {hdr : BVHdrState}
    {workBase : BitVec 64} {ab so : List (BitVec 32)} {aw : List (BitVec 64)}
    {ht lp : List (BitVec 32)} {P R : Mem 64 → Prop} {m : Mem 64} (hwb : cfg.work_base = workBase)
    (hso : hdr.slice_off_ptr = cfg.work_base + BitVec.ofNat 64 (128 + cfg.atom_bytes))
    (hm : (P ⋆ bvBlastMem cfg hdr ab so aw ht lp ⋆ R) m) :
    ∃ F : Mem 64 → Prop, (bvHdrMem workBase hdr ⋆ array (t := i32) hdr.slice_off_ptr so ⋆ F) m ∧
      ∀ hdr1 m', (bvHdrMem workBase hdr1 ⋆ array (t := i32) hdr.slice_off_ptr so ⋆ F) m' →
        (P ⋆ bvBlastMem cfg hdr1 ab so aw ht lp ⋆ R) m' := by
  refine ⟨P ⋆ array (t := i32) (cfg.work_base + 128) ab ⋆
    region (cfg.work_base + BitVec.ofNat 64 (128 + 4 * cfg.n_vars))
      (cfg.atom_bytes - 4 * cfg.n_vars) ⋆
    region (cfg.work_base + BitVec.ofNat 64 (128 + cfg.atom_bytes + 4 * cfg.n_nodes))
      (cfg.slice_bytes - 4 * cfg.n_nodes) ⋆
    array64 cfg.aig_ptr aw ⋆ array (t := i32) cfg.ht_ptr ht ⋆ array (t := i32) cfg.lits_ptr lp ⋆
    region (cfg.lits_ptr + BitVec.ofNat 64 (4 * cfg.lits_cap))
      (cfg.lits_bytes - 4 * cfg.lits_cap) ⋆ R, ?_, fun _ _ hm' => ?_⟩
  · rw [hso, ← hwb]; fperm [bvBlastMem] hm
  · rw [hso, ← hwb] at hm'; fperm [bvBlastMem] hm'
private theorem subArt_blast_to_region {cfg : BVWorkspaceCfg} {hdr : BVHdrState}
    {ab so : List (BitVec 32)} {aw : List (BitVec 64)} {ht lp : List (BitVec 32)}
    {workBase : BitVec 64} {avail : Nat} {P R : Mem 64 → Prop} {m : Mem 64}
    (hok : BVWorkspaceOk cfg hdr ab so aw ht lp) (hwb : cfg.work_base = workBase)
    (hav : cfg.avail = avail) (hm : (P ⋆ bvBlastMem cfg hdr ab so aw ht lp ⋆ R) m) :
    (P ⋆ region workBase avail ⋆ R) m := by
  subst hwb hav; sep_frame hm; exact fun _ => bvBlastMem_to_region hok
private theorem subArt_blast_to_coi {cfg : BVWorkspaceCfg} {hdr : BVHdrState}
    {marksPtr : BitVec 64} {ab so : List (BitVec 32)} {aw : List (BitVec 64)}
    {ht lp : List (BitVec 32)} {P R : Mem 64 → Prop} {m : Mem 64}
    (hok : BVWorkspaceOk cfg hdr ab so aw ht lp) (hap : hdr.aig_ptr = cfg.aig_ptr)
    (hmp : hdr.marks_ptr = marksPtr)
    (hmp_eq : marksPtr = cfg.aig_ptr + BitVec.ofNat 64 (8 * hdr.aig_len.toNat))
    (hlen : hdr.aig_len.toNat ≤ cfg.aig_cap)
    (hm_fit : 128 + cfg.atom_bytes + cfg.slice_bytes +
      8 * hdr.aig_len.toNat + hdr.aig_len.toNat ≤ cfg.avail)
    (hm : (P ⋆ bvBlastMem cfg hdr ab so aw ht lp ⋆ R) m) :
    ∃ marks0 : List UInt8, marks0.length = hdr.aig_len.toNat ∧
      (bvHdrMem cfg.work_base hdr ⋆ array64 hdr.aig_ptr (aw.take hdr.aig_len.toNat) ⋆
        bytes hdr.marks_ptr marks0 ⋆
        region (cfg.work_base + 128) (cfg.aig_ptr.toNat - (cfg.work_base.toNat + 128)) ⋆
        region (marksPtr + BitVec.ofNat 64 hdr.aig_len.toNat)
          (cfg.work_base.toNat + cfg.avail - (marksPtr.toNat + hdr.aig_len.toNat)) ⋆
        (P ⋆ R)) m := by
  have h1 : (bvBlastMem cfg hdr ab so aw ht lp ⋆ (P ⋆ R)) m := by fperm hm
  obtain ⟨m1, m2, hu, hdisj, hm1, hm2⟩ := sep_iff.mp h1
  obtain ⟨marks0, hmlen, hcoi⟩ := bvBlastMem_to_coiMem hok hlen hm_fit hm1
  rw [← hmp_eq] at hcoi
  have h2 : (bvCoiMem cfg.work_base cfg.aig_ptr marksPtr
      cfg.avail hdr (aw.take hdr.aig_len.toNat) marks0 ⋆ (P ⋆ R)) m :=
    sep_iff.mpr ⟨m1, m2, hu, hdisj, hcoi, hm2⟩
  exact ⟨marks0, hmlen, by unfold bvCoiMem at h2; rw [hmlen] at h2; rw [hap, hmp]; fperm h2⟩
private theorem subArt_coi_pack {wb' wb ap mp : BitVec 64} {av len : Nat} {hdr : BVHdrState}
    {au : List (BitVec 64)} {ms : List UInt8} {R' : Mem 64 → Prop} {m : Mem 64}
    (hwb : wb' = wb) (hap : hdr.aig_ptr = ap) (hmp : hdr.marks_ptr = mp) (hmlen : ms.length = len)
    (hm : (bvHdrMem wb' hdr ⋆ array64 hdr.aig_ptr au ⋆ bytes hdr.marks_ptr ms ⋆
      (region (wb + 128) (ap.toNat - (wb.toNat + 128)) ⋆
        region (mp + BitVec.ofNat 64 len) (wb.toNat + av - (mp.toNat + len)) ⋆ R')) m) :
    (bvCoiMem wb ap mp av hdr au ms ⋆ R') m := by
  rw [hwb, hap, hmp, ← hmlen] at hm; fperm [bvCoiMem] hm
private theorem subArt_region_merge {scrPtr wb : BitVec 64} {workCap avail padNat : Nat}
    {R' : Mem 64 → Prop} {m : Mem 64} (hwb : wb = scrPtr + BitVec.ofNat 64 padNat)
    (_hfit : wb.toNat + avail < 2 ^ 64) (hscrFit : scrPtr.toNat + workCap < 2 ^ 64)
    (hpad : padNat ≤ workCap) (hav : avail = workCap - padNat)
    (hm : (region wb avail ⋆ (region scrPtr padNat ⋆ R')) m) : (region scrPtr workCap ⋆ R') m := by
  have h1 : ((region scrPtr padNat ⋆ region wb avail) ⋆ R') m := fperm% hm
  rwa [region_merge_of_sum (n := workCap) hwb (hav ▸ Nat.add_sub_of_le hpad)
    (le64_of_add_lt hscrFit)] at h1
private theorem subArt_lrat_pre_fc {wb ds : BitVec 64} {hdr : BVHdrState} {dbs : List UInt8}
    {R' : Mem 64 → Prop} {m : Mem 64} (h128 : wb.toNat + 128 ≤ ds.toNat)
    (hk : (ds - wb).toNat = ds.toNat - wb.toNat)
    (hm : (bvHdrMem wb hdr ⋆ region (wb + 128) (ds.toNat - (wb.toNat + 128)) ⋆
      bytes ds dbs ⋆ R') m) : (bytes ds dbs ⋆ region wb (ds - wb).toNat ⋆ R') m := by
  fsep_apply [bvHdrMem_to_region] at hm
  have h1 : ((region wb 128 ⋆ region (wb + 128) (ds.toNat - (wb.toNat + 128))) ⋆
      (bytes ds dbs ⋆ R')) m := fperm% hm
  have hsum : 128 + (ds.toNat - (wb.toNat + 128)) = (ds - wb).toNat := by
    rw [hk, Nat.sub_add_eq]
    exact Nat.add_sub_of_le (Nat.le_sub_of_add_le (Nat.add_comm wb.toNat 128 ▸ h128))
  rw [region_merge_of_sum (a := wb) (p := wb + 128) (n1 := 128) (n := (ds - wb).toNat) rfl
    hsum (Nat.le_of_lt (ds - wb).isLt)] at h1; fperm h1
private theorem subArt_dimacs_fail_fc {scrPtr wb : BitVec 64} {hdr : BVHdrState}
    {workCap avail padNat : Nat} {R' : Mem 64 → Prop} {m : Mem 64}
    (hwb : wb = scrPtr + BitVec.ofNat 64 padNat) (h128 : 128 ≤ avail)
    (hfit : wb.toNat + avail < 2 ^ 64) (hscrFit : scrPtr.toNat + workCap < 2 ^ 64)
    (hpad : padNat ≤ workCap) (hav : avail = workCap - padNat)
    (hm : (bvHdrMem wb hdr ⋆ region (wb + 128) (avail - 128) ⋆ (region scrPtr padNat ⋆ R')) m) :
    (region scrPtr workCap ⋆ R') m := by
  fsep_apply [bvHdrMem_to_region] at hm
  have h1 : ((region wb 128 ⋆ region (wb + 128) (avail - 128)) ⋆
      (region scrPtr padNat ⋆ R')) m := fperm% hm
  rw [region_merge_of_sum (a := wb) (p := wb + 128) (n1 := 128) (n := avail) rfl
    (Nat.add_sub_of_le h128) (le64_of_add_lt hfit)] at h1
  exact subArt_region_merge hwb hfit hscrFit hpad hav h1
private theorem subArt_lrat_post_fc {wb ds scrPtr : BitVec 64} {workCap avail padNat : Nat}
    {dbs : List UInt8} {R' : Mem 64 → Prop} {m : Mem 64}
    (hwb : wb = scrPtr + BitVec.ofNat 64 padNat) (hdend : ds.toNat + dbs.length = wb.toNat + avail)
    (hk : (ds - wb).toNat = ds.toNat - wb.toNat) (hds_ge : wb.toNat ≤ ds.toNat)
    (hwc_fit : wb.toNat + avail < 2 ^ 64) (hscrFit : scrPtr.toNat + workCap < 2 ^ 64)
    (hpad : padNat ≤ workCap) (hav : avail = workCap - padNat)
    (hm : (bytes ds dbs ⋆ region wb (ds - wb).toNat ⋆ (region scrPtr padNat ⋆ R')) m) :
    (region scrPtr workCap ⋆ R') m := by
  fsep_apply [bytes_to_region] at hm
  have hds : ds = wb + BitVec.ofNat 64 (ds - wb).toNat := by
    rw [hk]; exact (ptr_add_sub_cancel_toNat hds_ge).symm
  have hsum : (ds - wb).toNat + dbs.length = avail := by
    rw [hk]; exact Nat.add_left_cancel (n := wb.toNat)
      (by rw [← Nat.add_assoc, Nat.add_sub_of_le hds_ge, hdend])
  have h1 : ((region wb (ds - wb).toNat ⋆ region ds dbs.length) ⋆
      (region scrPtr padNat ⋆ R')) m := fperm% hm
  rw [region_merge_of_sum (n := avail) hds hsum (le64_of_add_lt hwc_fit)] at h1
  exact subArt_region_merge hwb hwc_fit hscrFit hpad hav h1
private theorem subArt_pad_bv (scrPtr : BitVec 64) :
    (((8 : BitVec 64) - (scrPtr &&& (7 : BitVec 64))) &&& (7 : BitVec 64)) =
      BitVec.ofNat 64 ((8 - scrPtr.toNat % 8) % 8) := by
  have hm : (scrPtr &&& (7 : BitVec 64)).toNat = scrPtr.toNat % 8 := by
    rw [BitVec.toNat_and, show (7 : BitVec 64).toNat = 7 from rfl]
    simpa using Nat.and_two_pow_sub_one_eq_mod scrPtr.toNat 3
  have hle : scrPtr &&& (7 : BitVec 64) ≤ (8 : BitVec 64) :=
    BitVec.le_def.mpr (by rw [hm]; exact Nat.le_of_lt (Nat.mod_lt _ (by decide)))
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, BitVec.toNat_sub_of_le hle, hm,
    show (7 : BitVec 64).toNat = 7 from rfl, show (8 : BitVec 64).toNat = 8 from rfl,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide))]
  simpa using Nat.and_two_pow_sub_one_eq_mod (8 - scrPtr.toNat % 8) 3
private theorem subArt_aigWordsMatch_take {g : Aig} {aigWords : List (BitVec 64)} {aigLen : Nat}
    (hw : AigWordsMatch g aigWords) (hlen : aigLen = g.A + 1 + g.nodes.size)
    (hcap : aigLen ≤ aigWords.length) : AigWordsMatch g (aigWords.take aigLen) :=
  { bound := by rw [List.length_take_of_le hcap, hlen]; exact Nat.le_refl _
    gate_eq := fun i hi => by rw [List.getElem_take]; exact hw.gate_eq i hi }
private theorem subArt_marksPtr_bounds {cfg : BVWorkspaceCfg} {hdr' : BVHdrState}
    {ab so' : List (BitVec 32)} {aw' : List (BitVec 64)} {hts' lp' : List (BitVec 32)} {g' : Aig}
    (hok' : BVWorkspaceOk cfg hdr' ab so' aw' hts' lp') (haig' : AigInv hdr' g' aw' hts')
    (haig_len_eq : hdr'.aig_len.toNat = g'.A + 1 + g'.nodes.size) :
    hdr'.aig_len.toNat ≤ cfg.aig_cap ∧ hdr'.aig_len.toNat < bvDimacsBound ∧
    128 + cfg.atom_bytes + cfg.slice_bytes + 8 * cfg.aig_cap + 4 * cfg.ht_slots +
      cfg.lits_bytes = cfg.avail ∧
    cfg.aig_ptr.toNat = cfg.work_base.toNat + 128 + cfg.atom_bytes + cfg.slice_bytes ∧
    cfg.aig_ptr.toNat + 8 * hdr'.aig_len.toNat < 2 ^ 64 ∧
    (hdr'.aig_ptr + (hdr'.aig_len.setWidth 64 <<< OfNat.ofNat 3) =
      cfg.aig_ptr + BitVec.ofNat 64 (8 * hdr'.aig_len.toNat)) ∧
    ((cfg.aig_ptr + BitVec.ofNat 64 (8 * hdr'.aig_len.toNat)).toNat =
      cfg.aig_ptr.toNat + 8 * hdr'.aig_len.toNat) ∧
    (hdr'.work_end.toNat = cfg.work_base.toNat + cfg.avail) := by
  have haig_le_cap : hdr'.aig_len.toNat ≤ cfg.aig_cap := by
    rw [haig_len_eq, ← hok'.aig_len_eq]; exact haig'.aig_len_le_cap
  have haig_bd : hdr'.aig_len.toNat < bvDimacsBound :=
    Nat.lt_of_le_of_lt haig_le_cap (by rw [← hok'.aig_len_eq]; exact haig'.aig_cap_lt)
  have hfit_c : cfg.work_base.toNat + cfg.avail < 2 ^ 64 := hok'.fit
  have htot_c := hok'.total_eq
  have hpreLe : 128 + cfg.atom_bytes + cfg.slice_bytes + 8 * cfg.aig_cap ≤ cfg.avail :=
    htot_c ▸ Nat.le_trans (Nat.le_add_right _ (4 * cfg.ht_slots))
      (Nat.le_add_right _ cfg.lits_bytes)
  have hpre3 : 128 + cfg.atom_bytes + cfg.slice_bytes ≤ cfg.avail :=
    Nat.le_trans (Nat.le_add_right _ (8 * cfg.aig_cap)) hpreLe
  have haig_toNat : cfg.aig_ptr.toNat =
      cfg.work_base.toNat + 128 + cfg.atom_bytes + cfg.slice_bytes := by
    have hlt := Nat.lt_of_le_of_lt (Nat.add_le_add_left hpre3 cfg.work_base.toNat) hfit_c
    rw [hok'.aig_ptr_eq, bv64_add_ofNat_toNat hlt]; simp only [Nat.add_assoc]
  have hmptr_64 : cfg.aig_ptr.toNat + 8 * hdr'.aig_len.toNat < 2 ^ 64 := by
    rw [haig_toNat]
    have hle := Nat.add_le_add_left
      (Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left 8 haig_le_cap) _) hpreLe)
      cfg.work_base.toNat
    simpa only [Nat.add_assoc] using Nat.lt_of_le_of_lt hle hfit_c
  have hmptr_bv : hdr'.aig_ptr + (hdr'.aig_len.setWidth 64 <<< OfNat.ofNat 3) =
      cfg.aig_ptr + BitVec.ofNat 64 (8 * hdr'.aig_len.toNat) := by
    have h8lt : 8 * hdr'.aig_len.toNat < 2 ^ 64 := lt64_of_add_lt_right hmptr_64
    rw [hok'.hdr_aig]; congr 1; apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_shiftLeft, bv32_setWidth64_toNat, Nat.shiftLeft_eq,
      show (2 ^ OfNat.ofNat 3 : Nat) = 8 from rfl, Nat.mul_comm, Nat.mod_eq_of_lt h8lt,
      bv64_ofNat_toNat_of_lt h8lt]
  have hmptr_toNat : (cfg.aig_ptr + BitVec.ofNat 64 (8 * hdr'.aig_len.toNat)).toNat =
      cfg.aig_ptr.toNat + 8 * hdr'.aig_len.toNat :=
    bv64_add_ofNat_toNat hmptr_64
  have hwe_toNat : hdr'.work_end.toNat = cfg.work_base.toNat + cfg.avail := by
    rw [hok'.hdr_we, bv64_add_ofNat_toNat hfit_c]
  exact ⟨haig_le_cap, haig_bd, htot_c, haig_toNat, hmptr_64, hmptr_bv, hmptr_toNat, hwe_toNat⟩

/-! ## 2. WP Proof for `cpc_bv_lower_verify` (`29`) -/

private c0_subexpr_slice! lowerVerifySlice from cpc_bv_lower_verify_body at []
  cut [kLoop1Body at [to_jnz, jnzF, to_jnz, jnzF, to_loop, body 0, to_jnz, jnzT],
       kLoop2 at [to_jnz, jnzF, to_jnz, jnzF, to_loop, body 0, to_jnz, jnzF]]

private c0_subexpr! lowerLoop2Raw from cpc_bv_lower_verify_body
  at [to_jnz, jnzF, to_jnz, jnzF, to_loop, body 0, to_jnz, jnzF]

private c0_subexpr_slice! lowerLoop2Slice from lowerLoop2Raw at []
  cut [kLoop2Body at [to_loop, body 0, to_jnz, jnzT],
       kLoop3 at [to_loop, body 0, to_jnz, jnzF]]

public theorem cpc_bv_lower_verify_wp (Γ : Env)
    (hSpack : Γ.Has "cpc_node_spack" cpcNodeSpackSpec)
    (hAux32 : Γ.Has "cpc_aux_rd32" cpcAuxRd32Spec)
    (hGet : Γ.Has "cpc_bvp_get_arg" cpcBvpGetArgSpec)
    (hBvS : Γ.Has "cpc_bvp_check_bv_simple" cpcBvpCheckBvSimpleSpec)
    (hBvE : Γ.Has "cpc_bvp_check_bv_ext" cpcBvpCheckBvExtSpec)
    (hBC : Γ.Has "cpc_bvp_check_bool_core" cpcBvpCheckBoolCoreSpec)
    (hBvP : Γ.Has "cpc_bvp_check_bv_pred" cpcBvpCheckBvPredSpec)
    (hJust : Γ.Has "cpc_bvp_justify_conj" cpcBvpJustifyConjSpec) :
    ∀ xs m Q X, cpcBvLowerVerifySpec xs m Q X →
      Func.wp Γ cpc_bv_lower_verify_body xs m Q X := by
  rintro ⟨workPtr, stepPtr, progPtr, tailPtr, ⟨⟩⟩ m Q X
    ⟨wfMode, in0Ptr, in0Len, certPtr, certLen, workLen, in0, cert, p, rom, c,
     allSorts, allSyms, allNodes, stepIdx, pos, ws, s, premTerms,
     progBytes, tailBytes, vars, cwords, nodes, prog, nVmap, nTmap, F,
     hstepPtr, hact, hp, hprog60, hprogFit, ⟨Rp, hmProg⟩,
     htailLen, htail60, htailFit, hnvTail, hntTail, ⟨Rt, hmTail⟩, hm, hQ⟩
  have hret0 : Q (0#64, ()) m := hQ 0#64 (Or.inl rfl) (fun h => absurd h (by decide))
  let d : DagView := ⟨p, c⟩
  have hactCopy := hact
  rcases hact with ⟨hctx, hworkFit, hwlLe, hstEq, _, _, _, _, _, _, _, _, _, _⟩
  obtain ⟨hdag, hnbEq, htotLt, hstIn0, hstCert, hstTotBv, ⟨Rst, hmSt⟩, ⟨Rdag, hmDag⟩, hspAll⟩ :=
    artDag_setup (d := d) hctx hstEq hm
  have hstTotN : ws.state.total_nodes.toNat = d.nNodes := by
    rw [hstTotBv, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (Nat.lt_trans htotLt (by decide))
  obtain ⟨h32, htot, hnv32, _, _⟩ := bvp_valid_bounds hp.valid
  obtain ⟨hvLen, htmapLen, hvFit, htmapFit, ⟨Rv, hmVmap⟩, ⟨Rtm, hmTmap⟩⟩ :=
    tail_split_vmap_tmap_art htailLen htail60 htailFit hmTail
  have htail16 : 16 ≤ tailBytes.length :=
    htailLen ▸ Nat.le_trans (Nat.le_add_right 16 _) (Nat.le_add_right _ _)
  have hnv64 : nVmap < 2 ^ 64 := Nat.lt_trans (hnvTail ▸ auxRd32_lt tailBytes 0) (by decide)
  let vmapBs := sliceBytes tailBytes 16 (4 * nVmap)
  let tmapBs := sliceBytes tailBytes (16 + 4 * nVmap) (4 * nTmap)
  fsplit_wp lowerVerifySlice_eq
  refine wp_let_tail2 fun kLoop1Body kLoop2 hkLoop1Body hkLoop2 => ?_
  dsimp only [lowerVerifySlice]
  c0s; refine wp_st_in0 hmSt rfl hstIn0 ?_; c0s; refine wp_st_cert hmSt rfl hstCert ?_
  c0s; refine wp_load_state_u32 108 hmSt (congrArg (_ + ·) rfl) (by decide)
    ws.state.slice_total_nodes ?_
  have hRdP : ∀ {off : Val i64} {Q' : Post [i64]}, off.toNat + 4 ≤ 32 →
      Q' (auxRd32 progBytes (0 + off.toNat), ()) m → cpcAuxRd32Spec (progPtr, off, ()) m Q' X :=
    fun ho hq => ⟨progPtr, progBytes, 0, Rp, by simp, hprogFit,
      by rw [Nat.zero_add]; exact Nat.le_trans ho h32, hmProg, hq⟩
  have hRdT : ∀ {off : Val i64} {Q' : Post [i64]}, off.toNat + 4 ≤ 16 →
      Q' (auxRd32 tailBytes (0 + off.toNat), ()) m → cpcAuxRd32Spec (tailPtr, off, ()) m Q' X :=
    fun ho hq => ⟨tailPtr, tailBytes, 0, Rt, by simp, htailFit,
      by rw [Nat.zero_add]; exact Nat.le_trans ho htail16, hmTail, hq⟩
  c0call hAux32; refine hRdP (by decide) ?_; c0call hAux32; refine hRdP (by decide) ?_
  c0call hAux32; refine hRdP (by decide) ?_; c0call hAux32; refine hRdT (by decide) ?_
  c0call hAux32; refine hRdT (by decide) ?_
  have hnvNat : (auxRd32 progBytes (0 + (8 : Val i64).toNat)).toNat = u32At progBytes 2 :=
    bvp_aux_hdr progBytes 2
  have hnnNat : (auxRd32 progBytes (0 + (12 : Val i64).toNat)).toNat = u32At progBytes 3 :=
    bvp_aux_hdr progBytes 3
  have hrootNat : (auxRd32 progBytes (0 + (20 : Val i64).toNat)).toNat = u32At progBytes 5 :=
    bvp_aux_hdr progBytes 5
  have hnvmEq : auxRd32 tailBytes (0 + (0 : Val i64).toNat) = BitVec.ofNat 64 nVmap :=
    BitVec.eq_of_toNat_eq (by
      change (auxRd32 tailBytes 0).toNat = (BitVec.ofNat 64 nVmap).toNat
      rw [hnvTail, bv64_ofNat_toNat_of_lt hnv64])
  have hntmNat : (auxRd32 tailBytes (0 + (4 : Val i64).toNat)).toNat = nTmap := by
    simpa using hntTail
  rw [hnvmEq]; jzr hret0, hvmNvB
  have hnVmapEq : nVmap = u32At progBytes 2 := by
    have h1 := congrArg BitVec.toNat (jnz_eq hvmNvB)
    rwa [bv64_ofNat_toNat_of_lt hnv64, hnvNat] at h1
  jzr hret0, hntLeB
  have hntLe : nTmap ≤ d.nNodes := by
    have h1 := jnz_ge_of_ult_f hntLeB; rwa [bv32_setWidth64_toNat, hstTotN, hntmNat] at h1
  have hP : ArtDagProgCtx workPtr progPtr
      ((tailPtr + (16 : Val i64)) + BitVec.ofNat 64 nVmap * (4 : Val i64))
      d progBytes tmapBs vars cwords nodes prog nTmap m :=
    { dag := ⟨wfMode, in0Ptr, in0Len, certPtr, certLen, workLen, in0, cert, rom,
        allSorts, allSyms, allNodes, ws, F, hctx, hworkFit, hwlLe, hstEq, hm⟩
      parsed := hp, progFit := ⟨hprog60, hprogFit⟩, progMem := ⟨Rp, hmProg⟩,
      tmapBound := ⟨hntLe, htmapLen, htmapFit⟩, tmapMem := ⟨Rtm, hmTmap⟩ }
  -- Loop 1: `while (v < n_vars)` building `ArtDagVmapValid`
  c0s; refine wp_loop_inv (ts := [i64])
    (fun (vBv, ()) ml => ml = m ∧ vBv.toNat ≤ nVmap ∧
      ∀ j < vBv.toNat,
        u32At progBytes (8 + 2 * j) = j ∧
        let vtid := (auxRd32 vmapBs (4 * j)).toNat
        let vw := u32At progBytes (8 + 2 * j + 1)
        vtid < d.nNodes ∧
        (d.nodeSortExt vtid = .bv vw ∨ (d.nodeSortExt vtid = .bool ∧ vw = 1)))
    (fun (vBv, ()) _ => nVmap - vBv.toNat)
    (fun _ hJ0 => by
      c0fg; exact hJ0 (0#64, ()) m ⟨rfl, Nat.zero_le _, fun _ h => absurd h (Nat.not_lt_zero _)⟩)
    (fun _ ⟨vBv, ⟨⟩⟩ ml ⟨hml, hvLe, hvInv⟩ ihV => ?_)
  subst ml; (try dsimp only [Blocks.get_here]); c0s
  refine wp_jnz_split' (fun hvLtB => ?_) (fun hvGeB => ?_)
  · rw [← hkLoop1Body]
    have hvLt : vBv.toNat < nVmap := by
      have h1 := jnz_lt_of_ult_t hvLtB; rwa [hnvNat, ← hnVmapEq] at h1
    have hvLtU : vBv.toNat < u32At progBytes 2 := hnVmapEq ▸ hvLt
    have hv32 : vBv.toNat < 2 ^ 32 := Nat.lt_trans hvLtU hnv32
    have hvEnd : 32 + 8 * vBv.toNat + 8 ≤ progBytes.length := by
      have h1 : 32 + 8 * vBv.toNat + 8 ≤ 32 + 8 * u32At progBytes 2 := by
        rw [Nat.add_assoc]
        exact Nat.add_le_add_left (Nat.mul_succ 8 vBv.toNat ▸ Nat.mul_le_mul_left 8 hvLtU) 32
      exact Nat.le_trans h1 (htot ▸ Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))
    have hvEnd64 : 32 + 8 * vBv.toNat + 8 < 2 ^ 64 :=
      Nat.lt_of_le_of_lt hvEnd (Nat.lt_trans hprog60 (by decide))
    have hvMul8 : (vBv * (8 : Val i64)).toNat = 8 * vBv.toNat :=
      bv64_mul8_toNat_of_lt (Nat.lt_trans (Nat.mul_lt_mul_of_pos_left hv32 (by decide)) (by decide))
    have h4eq : 4 * (8 + 2 * vBv.toNat) = 32 + 8 * vBv.toNat := by
      rw [Nat.mul_add, ← Nat.mul_assoc]
    have hvOff8 : ((32 : Val i64) + vBv * (8 : Val i64)).toNat = 4 * (8 + 2 * vBv.toNat) := by
      rw [bv64_add_toNat (by
        rw [show (32 : Val i64).toNat = 32 from rfl, hvMul8]
        exact lt64_of_add_lt_left hvEnd64),
        show (32 : Val i64).toNat = 32 from rfl, hvMul8, h4eq]
    have hvOff84 : (((32 : Val i64) + vBv * (8 : Val i64)) + (4 : Val i64)).toNat =
        4 * (8 + 2 * vBv.toNat + 1) := by
      have hlt : 4 * (8 + 2 * vBv.toNat) + 4 < 2 ^ 64 := by
        rw [h4eq]; exact Nat.lt_of_le_of_lt (Nat.add_le_add_left (by decide : 4 ≤ 8) _) hvEnd64
      rw [bv64_add_toNat (by rw [hvOff8]; exact hlt), hvOff8, Nat.mul_succ]; rfl
    c0call hAux32; refine ⟨progPtr, progBytes, 0, Rp, by simp, hprogFit, by
      rw [Nat.zero_add, hvOff8, h4eq]
      exact Nat.le_trans (Nat.add_le_add_left (by decide : 4 ≤ 8) _) hvEnd, hmProg, ?_⟩
    c0call hAux32; refine ⟨progPtr, progBytes, 0, Rp, by simp, hprogFit, by
      rw [Nat.zero_add, hvOff84, Nat.mul_succ, h4eq, Nat.add_assoc]; exact hvEnd, hmProg, ?_⟩
    c0s; refine wp_vmap_rd32 hAux32 hvLen hvFit hmVmap rfl rfl hvLt ?_
    let vtid := auxRd32 vmapBs (4 * vBv.toNat)
    let vw := auxRd32 progBytes (0 + (((32 : Val i64) + vBv * (8 : Val i64)) + (4 : Val i64)).toNat)
    have hvwEq : vw.toNat = u32At progBytes (8 + 2 * vBv.toNat + 1) := by
      dsimp only [vw]; rw [Nat.zero_add, hvOff84]; exact bvp_aux_hdr progBytes _
    jzr hret0, hidxEqB
    have hidxEq : u32At progBytes (8 + 2 * vBv.toNat) = vBv.toNat := by
      have h1 := congrArg BitVec.toNat (jnz_eq hidxEqB)
      rwa [Nat.zero_add, hvOff8, bvp_aux_hdr progBytes (8 + 2 * vBv.toNat)] at h1
    jzr hret0, hvtidLtB
    have hvtidLt : vtid.toNat < d.nNodes := by
      have h1 := jnz_lt_of_ule_f hvtidLtB; rwa [bv32_setWidth64_toNat, hstTotN] at h1
    have hvtidTrunc : (BitVec.setWidth 32 vtid).toNat = vtid.toNat := by
      rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (auxRd32_lt _ _)]
    c0s; refine wp_dag_spack hSpack hdag hmDag hnbEq hspAll rfl rfl
      (by dsimp only [Arg.val]; rw [hvtidTrunc]; exact hvtidLt) fun hspV => ?_
    dsimp only [Arg.val] at hspV; rw [hvtidTrunc] at hspV
    have hv1 : (vBv + (1 : Val i64)).toNat = vBv.toNat + 1 :=
      Index64.bv64_add1_toNat (Nat.lt_trans (Nat.add_lt_add_right hv32 1) (by decide))
    refine art_wp_join_grp_mem (ts := [])
      (fun () => d.nodeSortExt vtid.toNat = .bv (u32At progBytes (8 + 2 * vBv.toNat + 1)) ∨
        (d.nodeSortExt vtid.toNat = .bool ∧ u32At progBytes (8 + 2 * vBv.toNat + 1) = 1))
      (fun ⟨⟩ hsOk => by
        c0fg; refine ihV (vBv + (1 : Val i64), ()) m
          (by dsimp only; rw [hv1]; exact sub_succ_lt hvLt)
          ⟨rfl, hv1.symm ▸ hvLt, fun j hj => ?_⟩
        by_cases hjlt : j < vBv.toNat
        · exact hvInv j hjlt
        · have hjEq : j = vBv.toNat := eq_of_lt_succ_of_not_lt (hv1 ▸ hj) hjlt
          subst hjEq; exact ⟨hidxEq, hvtidLt, hsOk⟩)
      (fun _ hJsort => ?_)
    c0s; refine wp_jnz_split' (fun hbvTagB => ?_) (fun _ => ?_)
    · have htag3 : (rawNodeSpack in0 cert vtid.toNat >>> (OfNat.ofNat 32 : Nat)) =
          (3 : Val i64) := by
        have h := jnz_eq_t hbvTagB
        change (rawNodeSpack in0 cert (BitVec.setWidth 32 vtid).toNat >>>
          (OfNat.ofNat 32 : Nat)) = (3 : Val i64) at h
        rwa [hvtidTrunc] at h
      obtain ⟨w0, _, _, hsBv, hw0Eq⟩ := spack_bv_tag_inv hspV htag3
      jzr hret0, hvwEqB
      c0fg; refine hJsort () (Or.inl ?_)
      have h1 := congrArg BitVec.toNat (jnz_eq hvwEqB)
      change (rawNodeSpack in0 cert (BitVec.setWidth 32 vtid).toNat &&&
        (0xFFFFFFFF : Val i64)).toNat = vw.toNat at h1
      rw [hvtidTrunc, hw0Eq, hvwEq] at h1; rwa [← h1]
    · jzr hret0, hboolB
      jzr hret0, hvw1B
      c0fg; refine hJsort () (Or.inr ⟨?_, ?_⟩)
      · have h1 := jnz_eq hboolB
        change rawNodeSpack in0 cert (BitVec.setWidth 32 vtid).toNat = 0#64 at h1
        rw [hvtidTrunc] at h1; exact hspV.1.mp h1
      · rw [← hvwEq]; exact congrArg BitVec.toNat (jnz_eq hvw1B)
  rw [← hkLoop2]
  have hvEqN : vBv.toNat = nVmap :=
    Nat.le_antisymm hvLe (by have h1 := jnz_ge_of_ult_f hvGeB; rwa [hnvNat, ← hnVmapEq] at h1)
  have hVmapValid : ArtDagVmapValid d progBytes vmapBs nVmap :=
    ⟨hnVmapEq, by rw [hvLen]; exact Nat.le_refl _, hvEqN ▸ hvInv⟩
  -- Loop 2: `while (i < n_tmap)` building `ArtDagTmapValid`
  fsplit_wp lowerLoop2Slice_eq
  refine wp_let_tail2 fun kLoop2Body kLoop3 hkLoop2Body hkLoop3 => ?_
  dsimp only [lowerLoop2Slice]
  c0s; refine wp_loop_inv (ts := [i64])
    (fun (iBv, ()) ml => ml = m ∧ iBv.toNat ≤ nTmap ∧
      ∀ bval ival holds, ArtDagHom d bval ival holds →
        ArtDagTmapValid d bval holds (mkArtDagAssign d bval holds vmapBs nVmap)
          nodes tmapBs iBv.toNat)
    (fun (iBv, ()) _ => nTmap - iBv.toNat)
    (fun _ hJ0 => by
      c0fg; exact hJ0 (0#64, ()) m ⟨rfl, Nat.zero_le _, fun _ _ _ _ =>
        ⟨Nat.zero_le _, Nat.zero_le _, fun _ h => absurd h (Nat.not_lt_zero _)⟩⟩)
    (fun _ ⟨iBv, ⟨⟩⟩ ml ⟨hml, hiLe, hiInv⟩ ihI => ?_)
  subst ml; (try dsimp only [Blocks.get_here]); c0s
  refine wp_jnz_split' (fun hiLtB => ?_) (fun hiGeB => ?_)
  · rw [← hkLoop2Body]
    have hiLt : iBv.toNat < nTmap := by
      have h1 := jnz_lt_of_ult_t hiLtB; rwa [hntmNat] at h1
    have hiD : iBv.toNat < d.nNodes := Nat.lt_of_lt_of_le hiLt hntLe
    have htot32 : d.nNodes < 2 ^ 32 := by rw [← hstTotN]; exact ws.state.total_nodes.isLt
    have hi32 : iBv.toNat < 2 ^ 32 := Nat.lt_trans hiD htot32
    have hiMul4 : (iBv * (4 : Val i64)).toNat = 4 * iBv.toNat :=
      bv64_mul4_toNat_of_lt (Nat.lt_trans (Nat.mul_lt_mul_of_pos_left hi32 (by decide)) (by decide))
    c0call hAux32; refine ⟨_, tmapBs, 0, Rtm, by simp, htmapFit,
      by rw [Nat.zero_add, hiMul4, htmapLen]; exact mul4_add4_le_of_lt hiLt, hmTmap, ?_⟩
    let bn := auxRd32 tmapBs (0 + (iBv * (4 : Val i64)).toNat)
    have hbnEq : bn = auxRd32 tmapBs (4 * iBv.toNat) := by
      dsimp only [bn]; rw [Nat.zero_add, hiMul4]
    have hi1 : (iBv + (1 : Val i64)).toNat = iBv.toNat + 1 :=
      Index64.bv64_add1_toNat (Nat.lt_trans (Nat.add_lt_add_right hi32 1) (by decide))
    refine art_wp_join_grp_mem (ts := [])
      (fun () => (auxRd32 tmapBs (4 * iBv.toNat)).toNat ≠ 0xFFFFFFFF →
        ∀ bval ival holds, ArtDagHom d bval ival holds →
          BvpDagNodeMatches d bval holds (mkArtDagAssign d bval holds vmapBs nVmap)
            nodes iBv.toNat bn.toNat)
      (fun ⟨⟩ hMatch => by
        c0fg; refine ihI (iBv + (1 : Val i64), ()) m
          (by dsimp only; rw [hi1]; exact sub_succ_lt hiLt)
          ⟨rfl, hi1.symm ▸ hiLt, fun bval ival holds hHom =>
            ⟨hi1.symm ▸ hiD, by rw [hi1, htmapLen]; exact Nat.mul_le_mul_left 4 hiLt,
             fun k hk hne => ?_⟩⟩
        by_cases hklt : k < iBv.toNat
        · exact (hiInv bval ival holds hHom).2.2 k hklt hne
        · have hkEq : k = iBv.toNat := eq_of_lt_succ_of_not_lt (hi1 ▸ hk) hklt
          subst hkEq; rw [← hbnEq]; exact hMatch hne bval ival holds hHom)
      (fun _ hJiNext => ?_)
    c0s; refine wp_jnz_split' (fun _hbnNeB => ?_) (fun hbnNoneB => by
      c0fg; refine hJiNext () fun hne => absurd ?_ hne
      rw [← hbnEq]; dsimp only [bn]; rw [jnz_eq hbnNoneB]; rfl)
    jzr hret0, _hbnLtB
    have hiTrunc : (BitVec.setWidth 32 iBv).toNat = iBv.toNat := by
      rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt hi32]
    have hcast : ∀ (n0 : Nat) (_ : n0 = iBv.toNat),
        (∀ bval ival holds, ArtDagHom d bval ival holds →
          ArtDagTmapValid d bval holds (mkArtDagAssign d bval holds vmapBs nVmap) nodes tmapBs n0 →
          BvpDagNodeMatches d bval holds (mkArtDagAssign d bval holds vmapBs nVmap)
            nodes n0 bn.toNat) →
        ∀ bval ival holds, ArtDagHom d bval ival holds →
          BvpDagNodeMatches d bval holds (mkArtDagAssign d bval holds vmapBs nVmap)
            nodes iBv.toNat bn.toNat := by
      rintro _ rfl hg bval ival holds hHom
      exact hg bval ival holds hHom (hiInv bval ival holds hHom)
    c0s; refine wp_dag_spack hSpack hdag hmDag hnbEq hspAll rfl rfl
      (by dsimp only [Arg.val]; rw [hiTrunc]; exact hiD) fun hspI => ?_
    dsimp only [Arg.val] at hspI; rw [hiTrunc] at hspI
    let MatchProp := ∀ bval ival holds, ArtDagHom d bval ival holds →
      BvpDagNodeMatches d bval holds (mkArtDagAssign d bval holds vmapBs nVmap)
        nodes iBv.toNat bn.toNat
    refine art_wp_join_grp_mem (ts := []) (fun () => MatchProp)
      (fun ⟨⟩ hmI => by c0fg; exact hJiNext () fun _ => hmI)
      (fun _ hJsp => ?_)
    c0s; refine wp_jnz_split' (fun hspBvB => ?_) (fun _ => ?_)
    · have htag3 : (rawNodeSpack in0 cert iBv.toNat >>> (OfNat.ofNat 32 : Nat)) =
          (3 : Val i64) := by
        have h := jnz_eq_t hspBvB
        change (rawNodeSpack in0 cert (BitVec.setWidth 32 iBv).toNat >>>
          (OfNat.ofNat 32 : Nat)) = (3 : Val i64) at h
        rwa [hiTrunc] at h
      obtain ⟨w0, _, _, hsBv, _⟩ := spack_bv_tag_inv hspI htag3
      refine art_wp_join_grp_mem (ts := []) (fun () => MatchProp)
        (fun ⟨⟩ hmI => by c0fg; exact hJsp () hmI)
        (fun _ hJbv => ?_)
      c0call hBvS; refine ⟨d, progBytes, tmapBs, vmapBs, vars, cwords, nodes, prog,
        nVmap, nTmap, w0, hP, hiTrunc.symm ▸ hiLt, hiTrunc.symm ▸ hsBv, hVmapValid,
        hvLen, hvFit, ⟨Rv, hmVmap⟩, fun r1 hr1 hok1 => ?_⟩
      c0s; refine wp_jnz_split' (fun _ => ?_) (fun hr1NeB => by
        c0fg; exact hJbv () (hcast _ hiTrunc (hok1 (hr1.resolve_left (jnz_ne hr1NeB)))))
      c0call hBvE; refine ⟨d, progBytes, tmapBs, vars, cwords, nodes, prog, nTmap, w0,
        hP, hiTrunc.symm ▸ hiLt, hiTrunc.symm ▸ hsBv, fun r2 hr2 hok2 => ?_⟩
      jzr hret0, hr2NeB
      c0fg; exact hJbv () (hcast _ hiTrunc fun bval ival holds =>
        hok2 (hr2.resolve_left (jnz_ne hr2NeB)) bval ival holds
          (mkArtDagAssign d bval holds vmapBs nVmap))
    · jzr hret0, hspBoolB
      have hsBool : d.nodeSortExt iBv.toNat = .bool := by
        have h1 := jnz_eq hspBoolB
        change rawNodeSpack in0 cert (BitVec.setWidth 32 iBv).toNat = 0#64 at h1
        rw [hiTrunc] at h1; exact hspI.1.mp h1
      refine art_wp_join_grp_mem (ts := []) (fun () => MatchProp)
        (fun ⟨⟩ hmI => by c0fg; exact hJsp () hmI)
        (fun _ hJbool => ?_)
      c0call hBC; refine ⟨d, progBytes, tmapBs, vmapBs, vars, cwords, nodes, prog,
        nVmap, nTmap, hP, hiTrunc.symm ▸ hiLt, hiTrunc.symm ▸ hsBool, hVmapValid,
        hvLen, hvFit, ⟨Rv, hmVmap⟩, fun r1 hr1 hok1 => ?_⟩
      c0s; refine wp_jnz_split' (fun _ => ?_) (fun hr1NeB => by
        c0fg; exact hJbool () (hcast _ hiTrunc (hok1 (hr1.resolve_left (jnz_ne hr1NeB)))))
      c0call hBvP; refine ⟨d, progBytes, tmapBs, vars, cwords, nodes, prog, nTmap,
        hP, hiTrunc.symm ▸ hiLt, hiTrunc.symm ▸ hsBool, fun r2 hr2 hok2 => ?_⟩
      jzr hret0, hr2NeB
      c0fg; exact hJbool () (hcast _ hiTrunc fun bval ival holds =>
        hok2 (hr2.resolve_left (jnz_ne hr2NeB)) bval ival holds
          (mkArtDagAssign d bval holds vmapBs nVmap))
  rw [← hkLoop3]
  have hiEqN : iBv.toNat = nTmap :=
    Nat.le_antisymm hiLe (by have h1 := jnz_ge_of_ult_f hiGeB; rwa [hntmNat] at h1)
  have hTmapValid : ∀ bval ival holds, ArtDagHom d bval ival holds →
      ArtDagTmapValid d bval holds (mkArtDagAssign d bval holds vmapBs nVmap) nodes tmapBs nTmap :=
    hiEqN ▸ hiInv
  -- Loop 3: `while (budget > 0)` peeling `BV_OP_GATE_AND` spine from `root`
  c0s; refine wp_loop_inv (ts := [i64, i64])
    (fun (curBv, budBv, ()) ml => ml = m ∧
      (∃ e : BVLogicalExpr, nodes.get? curBv.toNat = some (.bool e)) ∧
      ∀ bval ival holds, ArtDagHom d bval ival holds →
        (∀ t ∈ premTerms, holds t.toNat) → ¬ holds s.header.concl.toNat →
        let assign := mkArtDagAssign d bval holds vmapBs nVmap
        BvpEvalBool nodes assign curBv.toNat True →
        BvpEvalBool nodes assign (u32At progBytes 5) True)
    (fun (_, budBv, ()) _ => budBv.toNat)
    (fun _ hJ0 => by
      c0fg; exact hJ0 (_, _, ()) m
        ⟨rfl, ⟨prog, by rw [hrootNat]; exact hp.root_get⟩,
         fun _ _ _ _ _ _ h => by rwa [← hrootNat]⟩)
    (fun _ ⟨curBv, budBv, ⟨⟩⟩ ml ⟨hml, hcurBool, hcurImp⟩ ihC => ?_)
  subst ml; (try dsimp only [Blocks.get_here]); c0s
  refine wp_jnz_split' (fun hbudPosB => ?_) (fun _ => by c0fg; exact hret0)
  have hbudPos : 0 < budBv.toNat := jnz_lt_of_ult_t hbudPosB
  have hbudSub : (budBv - (1 : Val i64)).toNat = budBv.toNat - 1 := bv64_sub_toNat hbudPos
  c0call hGet; refine ⟨progBytes, Rp, hp.valid, hprog60, hprogFit, by decide, hmProg,
    fun lhs hlhs => ?_⟩
  have hJustStep : ∀ {cj : Val i64} {Q' : Post [i64]},
      (∀ rc, (rc = 0#64 ∨ rc = 1#64) →
        (rc = 1#64 → (∃ e, nodes.get? cj.toNat = some (.bool e)) →
          ∀ bval ival holds, ArtDagHom d bval ival holds →
            ArtDagTmapValid d bval holds (mkArtDagAssign d bval holds vmapBs nVmap)
              nodes tmapBs nTmap →
            (∀ t ∈ premTerms, holds t.toNat) → ¬ holds s.header.concl.toNat →
            BvpEvalBool nodes (mkArtDagAssign d bval holds vmapBs nVmap) cj.toNat True) →
        Q' (rc, ()) m) →
      cpcBvpJustifyConjSpec (workPtr, stepPtr, progPtr, tailPtr, cj, ()) m Q' X :=
    fun hk => ⟨wfMode, in0Ptr, in0Len, certPtr, certLen, workLen, in0, cert, p, rom,
      c, allSorts, allSyms, allNodes, stepIdx, pos, ws, s, premTerms, progBytes, tailBytes,
      vars, cwords, nodes, prog, nVmap, nTmap, F,
      hstepPtr, hactCopy, hp, hprog60, hprogFit, ⟨Rp, hmProg⟩, htailLen, htail60, htailFit,
      hnvTail, hntTail, hntLe, hVmapValid, ⟨Rt, hmTail⟩, hm, hk⟩
  c0s; refine wp_jnz_split'
    (fun _hlhsNoneB => by
      c0call hJust; refine hJustStep fun rc hrc hok => ?_
      c0fg; refine hQ rc hrc fun h1 bval ival holds hHom hprems hnotConcl =>
        bvpEvalBool_root_eval hp (hcurImp bval ival holds hHom hprems hnotConcl
          (hok h1 hcurBool bval ival holds hHom (hTmapValid bval ival holds hHom)
            hprems hnotConcl)))
    (fun hlhsNeB => ?_)
  rcases hlhs with ⟨rfl, _⟩ | ⟨hCL, hCO, hCW, hCA⟩; · exact absurd rfl (jnz_ne hlhsNeB)
  c0call hGet; refine ⟨progBytes, Rp, hp.valid, hprog60, hprogFit, by decide, hmProg,
    fun rhs hrhs => ?_⟩
  rcases hrhs with ⟨_, hNot⟩ | ⟨_, _, _, hCB⟩; · exact absurd ⟨hCL, hCO, hCW⟩ hNot
  obtain ⟨hlhsBool, hrhsBool, hAndStep⟩ :=
    bvp_gate_and_children_bool hp hCL hCO hCW hCA.symm hCB.symm
  c0call hJust; refine hJustStep fun rc hrc hok => ?_
  jzr hret0, hrcNeB
  have hrc1 := hrc.resolve_left (jnz_ne hrcNeB)
  c0fg; refine ihC (lhs, budBv - (1 : Val i64), ()) m
    (by dsimp only; rw [hbudSub]; exact Nat.sub_lt hbudPos (by decide))
    ⟨rfl, hlhsBool, fun bval ival holds hHom hprems hnotConcl hLhs =>
      hcurImp bval ival holds hHom hprems hnotConcl (hAndStep _
        (hok hrc1 hrhsBool bval ival holds hHom (hTmapValid bval ival holds hHom)
          hprems hnotConcl) hLhs)⟩

/-! ## 3. WP Proof for `cpc_check_sub_art` (`30`) -/

private c0_subexpr_slice! subArtTopSlice from cpc_check_sub_art_body at []
  cut [kPostVal at [after_call "bv_validate", to_jnz, jnzT]]
private c0_subexpr! subArtPostValRaw from cpc_check_sub_art_body
  at [after_call "bv_validate", to_jnz, jnzT]
private c0_subexpr_slice! subArtPostValSlice from subArtPostValRaw at []
  cut [kBlast at [after_call "cpc_bv_lower_verify", to_jnz, jnzF, to_group, body 0]]
private c0_subexpr! subArtBlastRaw from subArtPostValRaw
  at [after_call "cpc_bv_lower_verify", to_jnz, jnzF, to_group, body 0]
private c0_subexpr_slice! subArtBlastSlice from subArtBlastRaw at []
  cut [kCoiLrat at [after_call "bv_eval_program", to_jnz, jnzT,
         to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF]]
private c0_subexpr! subArtCoiLratRaw from subArtBlastRaw
  at [after_call "bv_eval_program", to_jnz, jnzT,
      to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF]

private theorem cpc_check_sub_art_coi_lrat_wp (Γ : Env)
    (hCoi : Γ.Has "bv_coi_mark" bvCoiMarkSpec) (hDimacs : Γ.Has "bv_dimacs_write" bvDimacsWriteSpec)
    (hLrat : Γ.Has "lrat_check_bytes" lratCheckBytesExactSpec)
    {cert progBytes lratBytes : List UInt8} {vars : BinTree VarEntry} {cwords : BinTree Nat}
    {nodes : BinTree ProgNode} {prog : BVLogicalExpr} {cfg : BVWorkspaceCfg} {hdr'' : BVHdrState}
    {g' : Aig} {so' lp' : List (BitVec 32)} {aw' : List (BitVec 64)} {marks0 : List UInt8}
    {certPtr scrPtr workBase progPtr auxBase lratOff lratLen marksPtr : BitVec 64}
    {auxOff workCap avail padNat litsLen' : Nat} {rootLit : BitVec 32}
    {Rrest Fprog : Mem 64 → Prop} {m2 : Mem 64} {Q : Post [i64]} {X : XPost}
    (hp : ParsedBVP1 progBytes vars cwords nodes prog) (hcfgWb : cfg.work_base = workBase)
    (hcfgAv : cfg.avail = avail) (hwbEq : workBase = scrPtr + BitVec.ofNat 64 padNat)
    (hscrFit : scrPtr.toNat + workCap < 2 ^ 64) (hpadLe : padNat ≤ workCap)
    (havEq : avail = workCap - padNat) (hwbFit : workBase.toNat + avail < 2 ^ 64)
    (hav128 : 128 ≤ avail) (hfitC : cfg.work_base.toNat + cfg.avail < 2 ^ 64) (hwfG : g'.Wf)
    (hnumAt : hdr''.num_atoms.toNat = g'.A)
    (haigLenEq : hdr''.aig_len.toNat = g'.A + 1 + g'.nodes.size)
    (haigLeCap : hdr''.aig_len.toNat ≤ cfg.aig_cap) (haigBd : hdr''.aig_len.toNat < bvDimacsBound)
    (hawLen : aw'.length = cfg.aig_cap) (hwordsM : AigWordsMatch g' aw')
    (hm0Len : marks0.length = hdr''.aig_len.toNat) (hdrWb : hdr''.work_base = cfg.work_base)
    (hdrWe : hdr''.work_end = cfg.work_base + BitVec.ofNat 64 cfg.avail)
    (hdrAig : hdr''.aig_ptr = cfg.aig_ptr) (hdrMp : hdr''.marks_ptr = marksPtr)
    (haigNat : cfg.aig_ptr.toNat = cfg.work_base.toNat + 128 + cfg.atom_bytes + cfg.slice_bytes)
    (hmpEq : marksPtr = cfg.aig_ptr + BitVec.ofNat 64 (8 * hdr''.aig_len.toNat))
    (hmptrNat : marksPtr.toNat = cfg.aig_ptr.toNat + 8 * hdr''.aig_len.toNat)
    (hmFit : 128 + cfg.atom_bytes + cfg.slice_bytes +
      8 * hdr''.aig_len.toNat + hdr''.aig_len.toNat ≤ cfg.avail)
    (hrootIdx : hdr''.root_node.toNat = u32At progBytes 5)
    (hrootDef : rootLit = so'.getD hdr''.root_node.toNat 0#32)
    (hrootNd : NodeDenotes progBytes nodes g' so' lp' litsLen' (u32At progBytes 5))
    (hcertFit : certPtr.toNat + cert.length < 2 ^ 64)
    (hauxBaseEq : auxBase = certPtr + BitVec.ofNat 64 auxOff)
    (hlratBound : auxOff + lratOff.toNat + lratLen.toNat ≤ cert.length)
    (hlratDef : lratBytes = sliceBytes cert (auxOff + lratOff.toNat) lratLen.toNat)
    (hprogJoin : ∀ m', (bytes progPtr progBytes ⋆ Fprog) m' → (bytes certPtr cert ⋆ Rrest) m')
    (hmCoi : (bvHdrMem cfg.work_base hdr'' ⋆ array64 hdr''.aig_ptr (aw'.take hdr''.aig_len.toNat) ⋆
      bytes hdr''.marks_ptr marks0 ⋆
      region (cfg.work_base + 128) (cfg.aig_ptr.toNat - (cfg.work_base.toNat + 128)) ⋆
      region (marksPtr + BitVec.ofNat 64 hdr''.aig_len.toNat)
        (cfg.work_base.toNat + cfg.avail - (marksPtr.toNat + hdr''.aig_len.toNat)) ⋆
      (bytes progPtr progBytes ⋆ (region scrPtr padNat ⋆ Fprog))) m2)
    (hret0Full : ∀ m', (region scrPtr workCap ⋆ bytes certPtr cert ⋆ Rrest) m' → Q (0#64, ()) m')
    (hFinish : ∀ m', (region scrPtr workCap ⋆ bytes certPtr cert ⋆ Rrest) m' →
      prog.Unsat → Q (1#64, ()) m') :
    wp Γ Q X (subArtCoiLratRaw auxBase lratOff lratLen workBase rootLit) m2 := by
  dsimp only [subArtCoiLratRaw]
  have hmpNe0 : marksPtr ≠ 0#64 := fun h0 => by
    have hpos : 0 < marksPtr.toNat := by
      rw [hmptrNat, haigNat]
      exact Nat.lt_of_lt_of_le (by decide : 0 < 128) (Nat.le_trans (Nat.le_add_left 128 _)
        (Nat.le_trans (Nat.le_add_right _ _)
          (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))))
    rw [h0, BitVec.toNat_zero] at hpos; cases hpos
  have hmpEndLe : marksPtr.toNat + hdr''.aig_len.toNat ≤ cfg.work_base.toNat + cfg.avail := by
    rw [hmptrNat, haigNat]
    simpa only [Nat.add_assoc] using Nat.add_le_add_left hmFit cfg.work_base.toNat
  have hlenTake : (aw'.take hdr''.aig_len.toNat).length = hdr''.aig_len.toNat :=
    List.length_take_of_le (hawLen ▸ haigLeCap)
  refine wp_call_of_spec _ _ (hCoi _ _ _ _ ?_); dsimp only [vals, Arg.val, Prod.fst, Prod.snd]
  refine ⟨hdr'', g', aw'.take hdr''.aig_len.toNat, marks0,
    region (cfg.work_base + 128) (cfg.aig_ptr.toNat - (cfg.work_base.toNat + 128)) ⋆
    region (marksPtr + BitVec.ofNat 64 hdr''.aig_len.toNat)
      (cfg.work_base.toNat + cfg.avail - (marksPtr.toNat + hdr''.aig_len.toNat)) ⋆
    (bytes progPtr progBytes ⋆ (region scrPtr padNat ⋆ Fprog)),
    hwfG, hnumAt, haigLenEq, haigBd,
    subArt_aigWordsMatch_take hwordsM haigLenEq (hawLen ▸ haigLeCap),
    hlenTake, hm0Len, fun h0 => hmpNe0 (hdrMp ▸ h0),
    by rw [hdrMp, hm0Len]; exact Nat.lt_of_le_of_lt hmpEndLe hfitC,
    by rw [← hcfgWb]; fperm hmCoi, fun marks1 m3 hm1Len _ hm3 => ?_⟩
  have hrootLtAig : (rootLit >>> 1).toNat < hdr''.aig_len.toNat := by
    rw [haigLenEq]; unfold NodeDenotes at hrootNd; rw [hp.root_get] at hrootNd
    rw [hrootDef, hrootIdx]; exact hrootNd.1
  dsimp only; refine wp_call_of_spec _ _ (hDimacs _ _ _ _ ?_)
  dsimp only [vals, Arg.val, Prod.fst, Prod.snd]
  refine ⟨cfg.work_base, cfg.aig_ptr, marksPtr, cfg.avail, hdr'', g',
    aw'.take hdr''.aig_len.toNat, marks1, bytes progPtr progBytes ⋆ (region scrPtr padNat ⋆ Fprog),
    hcfgWb.symm, hfitC, hdrWb, hdrWe, hdrAig, hdrMp,
    by rw [haigNat]; exact Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _),
    by rw [hlenTake]; exact hmpEq, by rw [hlenTake, ← hmptrNat, hm1Len]; exact hmpEndLe,
    hwfG, hnumAt, haigLenEq, haigBd,
    subArt_aigWordsMatch_take hwordsM haigLenEq (hawLen ▸ haigLeCap),
    hlenTake, hm1Len, hrootLtAig, fun h0 => hmpNe0 h0,
    subArt_coi_pack hcfgWb.symm hdrAig hdrMp hm1Len hm3, fun retD hdr3 m4 => ⟨?_, ?_⟩⟩
  · rintro hretDt ⟨hvalid, hdend, hdlen, h128, hm4⟩; subst hretDt; rw [hcfgWb] at hm4
    let dbs := encodeDimacs (Bitblast.Ref.Tseitin.tseitin g' (marksToBool marks1)
      (UInt32.ofBitVec rootLit))
    sym =>
      fsteps_nogrp
      tactic =>
          have h128wb : workBase.toNat + 128 ≤ hdr3.dimacs_start.toNat := hcfgWb ▸ h128
          have hdsGeWb : workBase.toNat ≤ hdr3.dimacs_start.toNat :=
            Nat.le_trans (Nat.le_add_right _ 128) h128wb
          have hkcap : (hdr3.dimacs_start - workBase).toNat =
              hdr3.dimacs_start.toNat - workBase.toNat := bv64_sub_toNat hdsGeWb
          have hpre : (bytes hdr3.dimacs_start dbs ⋆
              region workBase (hdr3.dimacs_start - workBase).toNat ⋆
              (bytes progPtr progBytes ⋆ (region scrPtr padNat ⋆ Fprog))) m4 :=
            subArt_lrat_pre_fc (hdr := hdr3) h128wb hkcap (fperm% hm4)
          have hloSumLt : auxOff + lratOff.toNat < 2 ^ 64 :=
            Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_right _ _) hlratBound)
              (lt64_of_add_lt_right hcertFit)
          have hlratPtrEq : auxBase + lratOff =
              certPtr + BitVec.ofNat 64 (auxOff + lratOff.toNat) := by
            rw [hauxBaseEq]; exact bv64_add_ofNat_eq (lt64_of_add_lt_left hloSumLt) hloSumLt
          have hpreSplit : ((bytes progPtr progBytes ⋆ Fprog) ⋆
              (bytes hdr3.dimacs_start dbs ⋆
               region workBase (hdr3.dimacs_start - workBase).toNat ⋆
               region scrPtr padNat)) m4 := fperm% hpre
          obtain ⟨mc1, mc2, hu, hd, hmc1, hmc2⟩ := sep_iff.mp hpreSplit
          obtain ⟨_, hll, Flrat, hmLrat1, hjoinLrat⟩ :=
            cert_slice_mem hlratPtrEq hlratBound (le64_of_add_lt hcertFit) (hprogJoin mc1 hmc1)
          rw [← hlratDef] at hmLrat1 hjoinLrat hll
          have hmLrat : (bytes hdr3.dimacs_start dbs ⋆ bytes (auxBase + lratOff) lratBytes ⋆
              region workBase (hdr3.dimacs_start - workBase).toNat ⋆
              (region scrPtr padNat ⋆ Flrat)) m4 :=
            fperm% (sep_iff.mpr ⟨mc1, mc2, hu, hd, hmLrat1, hmc2⟩)
          have hdlen64 : BitVec.setWidth 64 hdr3.dimacs_len = BitVec.ofNat 64 dbs.length := by
            have hdl64 : hdr3.dimacs_len.toNat < 2 ^ 64 :=
              Nat.lt_trans hdr3.dimacs_len.isLt (by decide)
            apply BitVec.eq_of_toNat_eq
            rw [bv32_setWidth64_toNat, hdlen, bv64_ofNat_toNat_of_lt (hdlen ▸ hdl64)]
          have hlratLenEq : lratLen = BitVec.ofNat 64 lratBytes.length :=
            BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, hll, Nat.mod_eq_of_lt lratLen.isLt])
          have hkcapEq : hdr3.dimacs_start - workBase =
              BitVec.ofNat 64 (hdr3.dimacs_start - workBase).toNat :=
            BitVec.eq_of_toNat_eq (by
              rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (hdr3.dimacs_start - workBase).isLt])
          have hlratFit : (auxBase + lratOff).toNat + lratBytes.length < 2 ^ 64 :=
            hll ▸ bv64_ptr_slice_fit hlratPtrEq hlratBound hcertFit
          refine wp_call_of_spec _ _ (hLrat _ _ _ _ ?_)
          dsimp only [vals, Arg.val, Prod.fst, Prod.snd]
          refine ⟨hdr3.dimacs_start, auxBase + lratOff, workBase,
            dbs, lratBytes, (hdr3.dimacs_start - workBase).toNat, region scrPtr padNat ⋆ Flrat,
            Prod.ext rfl (Prod.ext hdlen64 (Prod.ext rfl (Prod.ext hlratLenEq
              (Prod.ext rfl (Prod.ext hkcapEq rfl))))),
            by dsimp only [dbs]; rw [hdend, hcfgWb, hcfgAv]; exact hwbFit, hlratFit,
            by rw [hkcap, Nat.add_sub_of_le hdsGeWb]; exact hdr3.dimacs_start.isLt,
            hmLrat, fun rcL m5 hrcL hm5 => ?_⟩
          have hm5Full : (region scrPtr workCap ⋆ bytes certPtr cert ⋆ Rrest) m5 := by
            have h1 : ((bytes (auxBase + lratOff) lratBytes ⋆ Flrat) ⋆
                (bytes hdr3.dimacs_start dbs ⋆ region workBase (hdr3.dimacs_start - workBase).toNat
                 ⋆ region scrPtr padNat)) m5 := fperm% hm5
            obtain ⟨md1, md2, hu5, hd5, hmd1, hmd2⟩ := sep_iff.mp h1
            have h2 : (bytes hdr3.dimacs_start dbs ⋆
                region workBase (hdr3.dimacs_start - workBase).toNat ⋆
                (region scrPtr padNat ⋆ (bytes certPtr cert ⋆ Rrest))) m5 :=
              fperm% (sep_iff.mpr ⟨md1, md2, hu5, hd5, hjoinLrat md1 hmd1, hmd2⟩)
            fperm (subArt_lrat_post_fc hwbEq (by rw [← hcfgWb, ← hcfgAv]; exact hdend)
              hkcap hdsGeWb hwbFit hscrFit hpadLe havEq h2)
          simp only [wp]
          cases hrun : runLratCheckBytes dbs lratBytes (hdr3.dimacs_start - workBase).toNat
          · rw [hrun] at hrcL; simp only [Bool.false_eq_true, ↓reduceIte] at hrcL; subst hrcL
            exact hret0Full m5 hm5Full
          · rw [hrun] at hrcL; simp only [↓reduceIte] at hrcL; subst hrcL
            exact hFinish m5 hm5Full (prog_unsat_of_dimacs_unsat hwfG hp hrootNd
              (by rw [← hrootIdx, ← hrootDef]; exact hvalid)
              (by rw [← hrootIdx, ← hrootDef]; exact runLratCheckBytes_sound hrun)
              prog hp.parse_eq)
  · rintro hretDf hm4; subst hretDf; rw [hcfgWb, hcfgAv] at hm4
    sym =>
      fsteps_nogrp
      tactic =>
          have h1 : (bvHdrMem workBase hdr3 ⋆ region (workBase + 128) (avail - 128) ⋆
              (region scrPtr padNat ⋆ (bytes progPtr progBytes ⋆ Fprog))) m4 := fperm% hm4
          have h3 : ((bytes progPtr progBytes ⋆ Fprog) ⋆ region scrPtr workCap) m4 :=
            fperm% (subArt_dimacs_fail_fc hwbEq hav128 hwbFit hscrFit hpadLe havEq h1)
          obtain ⟨mc1, mc2, hu, hd, hmc1, hmc2⟩ := sep_iff.mp h3
          exact hret0Full m4 (fperm% (sep_iff.mpr ⟨mc1, mc2, hu, hd, hprogJoin mc1 hmc1, hmc2⟩))

private theorem cpc_check_sub_art_blast_wp (Γ : Env)
    (hInit : Γ.Has "bv_init_workspace" bvInitWorkspaceSpec)
    (hEval : Γ.Has "bv_eval_program" bvEvalProgramSpec)
    (hCoi : Γ.Has "bv_coi_mark" bvCoiMarkSpec) (hDimacs : Γ.Has "bv_dimacs_write" bvDimacsWriteSpec)
    (hLrat : Γ.Has "lrat_check_bytes" lratCheckBytesExactSpec)
    {cert progBytes : List UInt8} {vars : BinTree VarEntry} {cwords : BinTree Nat}
    {nodes : BinTree ProgNode} {prog : BVLogicalExpr}
    {certPtr scrPtr workCapBv progPtr auxBase lratOff lratLen : BitVec 64}
    {auxOff : Nat} {Rrest Fprog : Mem 64 → Prop} {m0 : Mem 64} {Q : Post [i64]} {X : XPost}
    (hp : ParsedBVP1 progBytes vars cwords nodes prog)
    (hprogFit : progPtr.toNat + progBytes.length < 2 ^ 64)
    (hcertFit : certPtr.toNat + cert.length < 2 ^ 64)
    (hauxBaseEq : auxBase = certPtr + BitVec.ofNat 64 auxOff)
    (hlratBound : auxOff + lratOff.toNat + lratLen.toNat ≤ cert.length)
    (hscrFit : scrPtr.toNat + workCapBv.toNat < 2 ^ 64) (_hcapLe : workCapBv.toNat ≤ 0x80000000)
    (hprogJoin : ∀ m', (bytes progPtr progBytes ⋆ Fprog) m' → (bytes certPtr cert ⋆ Rrest) m')
    (hm0 : (bytes progPtr progBytes ⋆ region scrPtr workCapBv.toNat ⋆ Fprog) m0)
    (hret0Full : ∀ m', (region scrPtr workCapBv.toNat ⋆ bytes certPtr cert ⋆ Rrest) m' →
      Q (0#64, ()) m')
    (hFinish : ∀ m', (region scrPtr workCapBv.toNat ⋆ bytes certPtr cert ⋆ Rrest) m' →
      prog.Unsat → Q (1#64, ()) m') :
    wp Γ Q X (subArtBlastRaw auxBase progPtr lratOff lratLen scrPtr workCapBv) m0 := by
  have hJoinPack : ∀ m', (bytes progPtr progBytes ⋆ region scrPtr workCapBv.toNat ⋆ Fprog) m' →
      (region scrPtr workCapBv.toNat ⋆ bytes certPtr cert ⋆ Rrest) m' := by
    intro m' hm'
    obtain ⟨m1, m2, hu, hd, hm1, hm2⟩ := sep_iff.mp
      (show ((bytes progPtr progBytes ⋆ Fprog) ⋆ region scrPtr workCapBv.toNat) m' from fperm% hm')
    fperm (sep_iff.mpr ⟨m1, m2, hu, hd, hprogJoin m1 hm1, hm2⟩)
  have hret0 : ∀ m', (bytes progPtr progBytes ⋆ region scrPtr workCapBv.toNat ⋆ Fprog) m' →
      Q (0#64, ()) m' := fun m' hm' => hret0Full m' (hJoinPack m' hm')
  let padNat := (8 - scrPtr.toNat % 8) % 8; have hpadLt8 : padNat < 8 := Nat.mod_lt _ (by decide)
  have hpad64 : padNat < 2 ^ 64 := Nat.lt_trans hpadLt8 (by decide)
  fsplit_wp subArtBlastSlice_eq; refine wp_let_tail1 fun kCoiLrat hkCoiLrat => ?_
  dsimp only [subArtBlastSlice]; c0s; rw [subArt_pad_bv scrPtr]; jzr (hret0 m0 hm0), hwcGeB
  have hwcGeNat : padNat + 128 ≤ workCapBv.toNat := by
    have h0 := jnz_ge_of_ult_f hwcGeB
    have h1 : (BitVec.ofNat 64 padNat + (128 : Val i64)).toNat = padNat + 128 := by
      rw [bv64_add_toNat (by
        rw [bv64_ofNat_toNat_of_lt hpad64]
        exact Nat.lt_trans (Nat.add_lt_add_right hpadLt8 128) (by decide)),
        bv64_ofNat_toNat_of_lt hpad64]; rfl
    rwa [h1] at h0
  have hpadLeCap : padNat ≤ workCapBv.toNat := Nat.le_trans (Nat.le_add_right padNat 128) hwcGeNat
  let workBase := scrPtr + BitVec.ofNat 64 padNat; let avail := workCapBv.toNat - padNat
  have hav128 : 128 ≤ avail := Nat.le_sub_of_add_le (Nat.add_comm padNat 128 ▸ hwcGeNat)
  have hwbFit : workBase.toNat + avail < 2 ^ 64 := by
    have hscrPadLt : scrPtr.toNat + padNat < 2 ^ 64 :=
      Nat.lt_of_le_of_lt (Nat.add_le_add_left hpadLeCap scrPtr.toNat) hscrFit
    dsimp only [workBase, avail]
    rw [bv64_add_ofNat_toNat hscrPadLt, Nat.add_assoc, Nat.add_sub_of_le hpadLeCap]; exact hscrFit
  have havLt64 : avail < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.sub_le _ _) workCapBv.isLt
  have havBv : workCapBv - BitVec.ofNat 64 padNat = BitVec.ofNat 64 avail := by
    apply BitVec.eq_of_toNat_eq
    rw [bv64_sub_toNat (by rw [bv64_ofNat_toNat_of_lt hpad64]; exact hpadLeCap),
      bv64_ofNat_toNat_of_lt hpad64, bv64_ofNat_toNat_of_lt havLt64]
  have hav64 : (BitVec.ofNat 64 avail).toNat = avail := bv64_ofNat_toNat_of_lt havLt64
  have hmPad : (bytes progPtr progBytes ⋆
      (region workBase avail ⋆ (region scrPtr padNat ⋆ Fprog))) m0 := by
    have hsp := region_split_eq (a := scrPtr) (n1 := padNat) (n2 := avail)
      (n := workCapBv.toNat) (Nat.add_sub_of_le hpadLeCap) (le64_of_add_lt hscrFit)
    have h1 := hm0; rw [hsp] at h1; dsimp only [workBase]; fperm h1
  c0s; rw [havBv]; refine wp_call_of_spec _ _ (hInit _ _ _ _ ?_)
  dsimp only [vals, Arg.val, Prod.fst, Prod.snd]
  have hSplitInit : ∀ {A P Q' : Prop}, P → (¬ A → Q') → (A → P) ∧ (¬ A → P ∧ Q') :=
    fun hP hQ' => ⟨fun _ => hP, fun h => ⟨hP, hQ' h⟩⟩
  refine ⟨progBytes, vars, cwords, nodes, prog, region scrPtr padNat ⋆ Fprog, rfl, hp, hprogFit,
    by rw [hav64]; exact hwbFit, by rw [hav64]; fperm hmPad, hSplitInit ?_ (fun _ => by
      simp only [wp, Arg.val]; exact ⟨fun h => absurd h (by decide), fun _ => hret0 m0 hm0⟩)⟩
  intro cfg hdr ab so aw ht lp m1 hcfgWb hcfgAv hoom1 hinv1 hm1
  have hcfgAv' : cfg.avail = avail := by rw [hcfgAv, hav64]
  rw [wp.eq_def]; dsimp only [Arg.val]; refine ⟨fun _ => ?_, fun h => absurd h (by decide)⟩
  refine wp_call_of_spec _ _ (hEval _ _ _ _ ?_); dsimp only [vals, Arg.val, Prod.fst, Prod.snd]
  refine ⟨cfg, progPtr, progBytes, vars, cwords, nodes, prog, hdr,
    ⟨countAtoms progBytes cfg.n_vars - 1, #[]⟩, ab, so, aw, ht, lp,
    region scrPtr padNat ⋆ Fprog, hcfgWb.symm, hoom1, hinv1, hm1,
    fun ret hdr' g' so' aw' ht' lp' m2 hok' haig' _ _ hretT _ hm2 => ?_⟩
  have hPackBlast : ∀ {hdrX soX awX htX lpX mX},
      BVWorkspaceOk cfg hdrX ab soX awX htX lpX →
      (bytes progPtr progBytes ⋆ bvBlastMem cfg hdrX ab soX awX htX lpX ⋆
        (region scrPtr padNat ⋆ Fprog)) mX →
      (bytes progPtr progBytes ⋆ region scrPtr workCapBv.toNat ⋆ Fprog) mX := by
    intro hdrX soX awX htX lpX mX hokX hmX
    have h1 : (region workBase avail ⋆ (region scrPtr padNat ⋆
        (bytes progPtr progBytes ⋆ Fprog))) mX := by
      fperm (subArt_blast_to_region hokX hcfgWb hcfgAv' hmX)
    fperm (subArt_region_merge rfl hwbFit hscrFit hpadLeCap rfl h1)
  cases ret
  · simp only [wp, Arg.val]
    exact ⟨fun h => absurd h (by decide), fun _ => hret0 m2 (hPackBlast hok' hm2)⟩
  · obtain ⟨hoom', hinv'⟩ := hretT rfl
    have hrtLt : hdr'.root_node.toNat < cfg.n_nodes := by
      rw [hinv'.root_eq, hinv'.nn_eq]; exact hp.valid.root_lt
    have hrtLen : hdr'.root_node.toNat < so'.length := by rw [hok'.so_len]; exact hrtLt
    let rootLit := so'.getD hdr'.root_node.toNat 0#32
    have hrtGet : so'[hdr'.root_node.toNat]'hrtLen = rootLit :=
      Bitblast.Proofs.Lib.list_getD_eq_getElem so' 0#32 hrtLen
    have hrootNd : NodeDenotes progBytes nodes g' so' lp'
        hdr'.lits_len.toNat (u32At progBytes 5) :=
      hinv'.prefix_ok hoom' _ (by rw [hinv'.nn_eq]; exact hp.valid.root_lt)
    have hrootIdx : hdr'.root_node.toNat = u32At progBytes 5 := hinv'.root_eq
    obtain ⟨Fso, hmSo, hunfSo⟩ := subArt_hdr_so_focus hcfgWb hok'.hdr_so hm2
    clear hm2
    have hmSo' : (bvHdrMem (scrPtr + BitVec.ofNat 64 ((8 - scrPtr.toNat % 8) % 8)) hdr' ⋆
        array (t := i32) hdr'.slice_off_ptr so' ⋆ Fso) m2 := hmSo
    clear hmSo
    dsimp only; rw [wp.eq_def]
    dsimp only [Arg.val]; refine ⟨fun _ => ?_, fun h => absurd h (by decide)⟩
    have hokSet : BVWorkspaceOk cfg
        (hdr'.set_marks_ptr (hdr'.aig_ptr + (BitVec.setWidth 64 hdr'.aig_len <<< (3 : Nat))))
        ab so' aw' ht' lp' := { hok' with }
    sym =>
      fsteps_nogrp
      · tactic =>
          have hr0 : rootLit = 0#32 := hrtGet.symm.trans hc
          exact hFinish m2 (hJoinPack m2 (hPackBlast hok' (hunfSo hdr' m2 hmSo')))
            (prog_unsat_of_root_false hp hrootNd
              (fun ρ => by rw [← hrootIdx]; show g'.evalLit ρ (UInt32.ofBitVec rootLit) = false
                           rw [hr0]; exact Aig.evalLit_zero g' ρ) prog hp.parse_eq)
      · tactic => exact hret0 m2 (hPackBlast hok' (hunfSo hdr' m2 hmSo'))
      · tactic =>
          rename_i mSt hmSt'
          exact hret0 mSt (hPackBlast hokSet (hunfSo _ mSt (by fperm hmSt')))
      · tactic =>
          rename_i mSt hmSt' _
          exact hret0 mSt (hPackBlast hokSet (hunfSo _ mSt (by fperm hmSt')))
      · tactic =>
          rename_i mSt hmSt' hc1
          have haigLenEq : hdr'.aig_len.toNat = g'.A + 1 + g'.nodes.size := haig'.aig_len_eq
          obtain ⟨haigLeCap, haigBd, _, haigNat, _, hmptrBv, hmptrNat, hweNat⟩ :=
            subArt_marksPtr_bounds hok' haig' haigLenEq
          let marksPtr := cfg.aig_ptr + BitVec.ofNat 64 (8 * hdr'.aig_len.toNat)
          let hdr'' : BVHdrState := { hdr' with marks_ptr := marksPtr }
          have hok'' : BVWorkspaceOk cfg hdr'' ab so' aw' ht' lp' := { hok' with }
          have hm2' := hunfSo hdr'' mSt (by
            have hset : hdr'.set_marks_ptr (hdr'.aig_ptr +
                (BitVec.setWidth 64 hdr'.aig_len <<< (3 : Nat))) = hdr'' := by
              change { hdr' with marks_ptr := _ } = _; rw [hmptrBv]
            rw [← hset]; fperm hmSt')
          have hmptrEq : (hdr'.aig_ptr.toNat +
              (BitVec.setWidth 64 hdr'.aig_len <<< 3).toNat) % 2 ^ 64 = marksPtr.toNat := by
            rw [← BitVec.toNat_add]; exact congrArg BitVec.toNat hmptrBv
          have hmFitCoi : 128 + cfg.atom_bytes + cfg.slice_bytes +
              8 * hdr'.aig_len.toNat + hdr'.aig_len.toNat ≤ cfg.avail := by
            have h1 : marksPtr.toNat ≤ hdr'.work_end.toNat := by
              rw [← hmptrEq]; exact Nat.le_of_not_lt hc1
            have hmod : (2 ^ 64 - marksPtr.toNat + hdr'.work_end.toNat) % 2 ^ 64 =
                hdr'.work_end.toNat - marksPtr.toNat :=
              bv64_sub_mod_of_le h1 hdr'.work_end.isLt
            rw [hmptrEq, hmod,
              Nat.mod_eq_of_lt (Nat.lt_trans hdr'.aig_len.isLt (by decide))] at hc
            have hleEnd : marksPtr.toNat + hdr'.aig_len.toNat ≤ hdr'.work_end.toNat :=
              add_le_of_le_sub h1 (Nat.le_of_not_lt hc)
            change marksPtr.toNat = cfg.aig_ptr.toNat + 8 * hdr'.aig_len.toNat at hmptrNat
            rw [hmptrNat, haigNat, hweNat] at hleEnd
            simp only [Nat.add_assoc] at hleEnd ⊢
            exact Nat.le_of_add_le_add_left hleEnd
          obtain ⟨marks0, hm0Len, hmCoi⟩ :=
            subArt_blast_to_coi hok'' hok''.hdr_aig rfl rfl haigLeCap hmFitCoi hm2'
          rw [← hkCoiLrat, hrtGet]
          exact cpc_check_sub_art_coi_lrat_wp (hdr'' := hdr'') (marksPtr := marksPtr)
            Γ hCoi hDimacs hLrat hp hcfgWb hcfgAv' rfl hscrFit hpadLeCap rfl hwbFit hav128
            hok'.fit haig'.wf haig'.num_atoms_eq haigLenEq haigLeCap haigBd hok'.aig_len_eq
            haig'.words_match hm0Len hok''.hdr_wb hok''.hdr_we hok''.hdr_aig rfl haigNat rfl
            hmptrNat hmFitCoi hrootIdx rfl hrootNd hcertFit hauxBaseEq hlratBound rfl hprogJoin
            hmCoi hret0Full hFinish

public theorem cpc_check_sub_art_wp (Γ : Env)
    (hAgree : AgreesSharedSubs Γ)
    (hAuxOff : Γ.Has "cpc_cert_aux_off" cpcCertAuxOffSpec)
    (hRd32 : Γ.Has "cpc_rd_u32" cpcRdU32Spec)
    (hAux32 : Γ.Has "cpc_aux_rd32" cpcAuxRd32Spec)
    (hLower : Γ.Has "cpc_bv_lower_verify" cpcBvLowerVerifySpec) :
    ∀ xs m Q X, cpcCheckSubArtSpec xs m Q X →
      Func.wp Γ cpc_check_sub_art_body xs m Q X := by
  rintro ⟨workPtr, stepPtr, ⟨⟩⟩ m Q X
    ⟨wfMode, in0Ptr, in0Len, certPtr, certLen, workLen, in0, cert, p, rom, c,
     allSorts, allSyms, allNodes, stepIdx, pos, ws, s, premTerms, F,
     hstepPtr, hact, hm, hQ⟩
  have hValidate := has_bv_validate hAgree; have hInit := has_bv_init_workspace hAgree
  have hEval := has_bv_eval_program hAgree; have hCoi := has_bv_coi_mark hAgree
  have hDimacs := has_bv_dimacs_write hAgree; have hLrat := has_lrat_check_bytes hAgree
  let d : DagView := ⟨p, c⟩; let wl := computeWorkLayout p.header.nNodes.toNat c.header
  let remScr := workLen.toNat - wl.scratchOff; let auxOff := c.header.layout.auxOff
  let auxBytes := c.header.auxBytes.toNat
  let InvMem : Mem 64 → Prop :=
    bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ CpcWork.At workPtr wl remScr ws ⋆ F
  have herr0 : ∀ m', InvMem m' → Q (0#64, ()) m' :=
    fun m' hm' => hQ 0#64 m' (Or.inl rfl) hm' (fun h => absurd h (by decide))
  have herr0M : Q (0#64, ()) m := herr0 m hm; have hactCopy := hact
  rcases hact with ⟨hctx, hworkFit, hwlLe, hstEq, _, _, _, _, hstepLt, hsAt, hposEnc, _, _, _⟩
  have hinv := rawDagCtx_inv hctx; have hdag := hctx.1
  have hdagC := hdag.2.2; simp only [↓reduceIte] at hdagC
  rcases hdagC with ⟨hcf, hcertFit, _, _, htotNLt⟩
  have htotN32 : p.header.nNodes.toNat + c.header.nNodesX.toNat < 2 ^ 32 := by
    rw [← hinv.2.2.1, ← hinv.2.2.2.1] at htotNLt; exact Nat.lt_trans htotNLt (by decide)
  have hscrOffLe : wl.scratchOff ≤ workLen.toNat :=
    Nat.le_trans (workLayout_props p.header.nNodes.toNat c.header htotN32).2.2.2.2.2.2.2.2.2.2.2.1
      hwlLe
  have hauxFit : auxOff + auxBytes ≤ cert.length := (cert_aux_eq_drop_take hctx.2.2.1).2.1
  have haux32 : auxBytes < 2 ^ 32 := c.header.auxBytes.toBitVec.isLt
  have hstepLtA : stepIdx < c.steps.size := by
    rw [hinv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]; exact hstepLt
  have hsEq : c.steps[stepIdx]'hstepLtA = s :=
    Option.some.inj ((Array.getElem?_eq_getElem hstepLtA).symm.trans hsAt)
  have hdrop : c.steps.toList.drop stepIdx = s :: c.steps.toList.drop (stepIdx + 1) := by
    have hltL : stepIdx < c.steps.toList.length := by simpa using hstepLtA
    simpa [hsEq, Array.getElem_toList] using List.drop_eq_getElem_cons hltL
  have hposEncCons := hposEnc; rw [hdrop] at hposEncCons
  rcases cert_step_at_pos_of_decodeCert hctx.2.2.1 hdrop hposEncCons with
    ⟨_, _, hsPremSz, hsArgSz, hstepMod4, hstepBnd, hposBnd, hhdrMatch, _, hargAt, _⟩
  let stepOff := c.header.layout.stepOff; let sh := stepHdrAt cert (stepOff + 4 * pos)
  rcases stepHdr_fields_of_toWire (sh := sh) hhdrMatch with ⟨_, hopcW, _, _, hnPremW, hnArgW⟩
  have hflagsNat : s.header.flags.toNat = (sh.opc_flags >>> 16).toNat := by
    rw [← hhdrMatch]; dsimp only [CpcStepHdr.toWire, StepHeader.ofRaw]
    change (sh.opc_flags >>> 16).toNat % 2 ^ 16 = (sh.opc_flags >>> 16).toNat
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    exact Nat.mod_eq_of_lt (Nat.div_lt_of_lt_mul sh.opc_flags.isLt)
  let ch := certHdrAt cert
  obtain ⟨Rst0, hmSt0⟩ := cpcWork_state_sep_art hm
  have hmCert0 : (bytes certPtr cert ⋆
      (bytes in0Ptr in0 ⋆ CpcWork.At workPtr wl remScr ws ⋆ F)) m := by fperm hm
  have hshEnd : stepOff + 4 * pos + 16 ≤ cert.length := Nat.le_trans (by
    rw [Nat.add_assoc, show 4 * pos + 16 = 4 * (pos + 4) by rw [Nat.mul_add]]
    exact Nat.add_le_add_left (Nat.mul_le_mul_left 4
      (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans (Nat.le_add_right _ _) hposBnd))) _)
      hstepBnd
  have hmCh := bytes_focus_certHdr hcf.1 (le64_of_add_lt hcertFit) hmCert0
  have hmSh := bytes_focus_stepHdr (off := stepOff + 4 * pos) hshEnd
    (le64_of_add_lt hcertFit) hmCert0
  have hstCert : ws.state.cert_ptr = certPtr := by rw [hstEq]; rfl
  have hstWLen : ws.state.work_len = workLen := by rw [hstEq]; rfl
  have hstScr : ws.state.scratch_off = BitVec.ofNat 64 wl.scratchOff := by rw [hstEq]; rfl
  have hauxEq : ch.aux_bytes.toNat = auxBytes := by
    have : ch.toWire.auxBytes.toNat = ch.aux_bytes.toNat := rfl; rw [← this, ← hinv.2.2.2.1]
  fsplit_wp subArtTopSlice_eq
  refine wp_let_tail1 fun kPostVal hkPostVal => ?_
  dsimp only [subArtTopSlice]
  c0s; refine wp_load_state_u64 16 hmSt0 (congrArg (_ + ·) rfl) (by decide)
    ws.state.slice_cert_ptr ?_
  rw [hstCert]
  c0call hAuxOff; refine ⟨cert, _, hcf, hcertFit, hmCert0, ?_⟩; rw [← hinv.2.2.2.1]
  c0s; refine wp_load_hdr64_u32 44 hmCh (congrArg (_ + ·) rfl) ch.toBytes_length (by decide)
    ch.slice_aux_bytes ?_
  c0s; refine wp_ld_sh0 hmSh hstepPtr ?_; c0s; refine wp_ld_sh0 hmSh hstepPtr ?_
  c0s; refine wp_ld_sh_off 8 hmSh (congrArg (· + 8#64) hstepPtr) (by decide) sh.slice_n_prem ?_
  c0s; refine wp_ld_sh_off 12 hmSh (congrArg (· + 12#64) hstepPtr) (by decide) sh.slice_n_arg ?_
  jzr herr0M, hopcB; jzr herr0M, hfl0B; jzr herr0M, hna2B
  c0s; refine wp_ld_sh_off 4 hmSh (congrArg (· + 4#64) hstepPtr) (by decide) sh.slice_concl ?_
  c0s; refine wp_load_state_u32 108 hmSt0 (congrArg (_ + ·) rfl) (by decide)
    ws.state.slice_total_nodes ?_
  jzr herr0M, _hconclLtB
  have hopcArt : s.header.opc = StepOp.subArt.toUInt16 := by
    have h1 := congrArg BitVec.toNat (jnz_eq hopcB)
    change (sh.opc_flags &&& 0xFFFF#32).toNat = _ at h1
    apply UInt16.toNat_inj.mp; rw [hopcW, h1]; rfl
  have hsFl0 : s.header.flags = 0 := by
    apply UInt16.toNat_inj.mp; rw [hflagsNat, congrArg BitVec.toNat (jnz_eq hfl0B)]; rfl
  have hsArg2 : s.args.size = 2 := by
    rw [hsArgSz, hnArgW, UInt32.toNat_ofBitVec]; exact congrArg BitVec.toNat (jnz_eq hna2B)
  have hnPremN : s.header.nPrem.toNat = sh.n_prem.toNat := by rw [hnPremW]; rfl
  have hnArgN : s.header.nArg.toNat = 2 := hsArgSz.symm.trans hsArg2
  have haidx0 : ((4 : Val i64) + BitVec.setWidth 64 sh.n_prem).toNat = 4 + sh.n_prem.toNat := by
    rw [bv64_add_toNat (by
      rw [show (4 : Val i64).toNat = 4 from rfl, bv32_setWidth64_toNat]
      exact Nat.lt_trans (Nat.add_lt_add_left sh.n_prem.isLt 4) (by decide)),
      show (4 : Val i64).toNat = 4 from rfl, bv32_setWidth64_toNat]
  have haidx1 : (((4 : Val i64) + BitVec.setWidth 64 sh.n_prem) + (1 : Val i64)).toNat =
      4 + sh.n_prem.toNat + 1 := by
    have hlt1 : 4 + sh.n_prem.toNat + 1 < 2 ^ 64 :=
      Nat.lt_trans (Nat.add_lt_add_right (Nat.add_lt_add_left sh.n_prem.isLt 4) 1) (by decide)
    rw [show (1 : Val i64) = 1#64 from rfl, Index64.bv64_add1_toNat (haidx0.symm ▸ hlt1), haidx0]
  have hstepPtrW : stepPtr = certPtr + BitVec.ofNat 64 (4 * (stepOff / 4 + pos)) := by
    have h4 : 4 * (stepOff / 4) = stepOff :=
      Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hstepMod4)
    rw [hstepPtr, Nat.mul_add, h4]
  have hposBnd' : pos + 4 + sh.n_prem.toNat + 2 ≤ c.header.stepWords.toNat := by
    rwa [← hnPremN, ← hnArgN]
  c0call hRd32; refine ⟨certPtr, cert, stepOff / 4 + pos, _, hstepPtrW, hcertFit, by
    rw [haidx0]; simpa only [Nat.add_zero] using
      step_arg_rd_bnd hstepMod4 hstepBnd hposBnd' (by decide : 0 < 2), hmCert0, ?_⟩
  rw [haidx0]
  c0call hRd32; refine ⟨certPtr, cert, stepOff / 4 + pos, _, hstepPtrW, hcertFit, by
    rw [haidx1]; exact step_arg_rd_bnd hstepMod4 hstepBnd hposBnd' (by decide : 1 < 2), hmCert0, ?_⟩
  rw [haidx1]
  let po32 := BitVec.ofNat 32 (u32AtBytes cert (stepOff / 4 + pos + (4 + sh.n_prem.toNat)))
  let pl32 := BitVec.ofNat 32 (u32AtBytes cert (stepOff / 4 + pos + (4 + sh.n_prem.toNat + 1)))
  let progOff : Val i64 := BitVec.setWidth 64 po32
  let progLen : Val i64 := BitVec.setWidth 64 pl32
  have hpoNat : progOff.toNat = (s.args[0]'(hsArg2 ▸ (by decide : 0 < 2))).toNat := by
    dsimp only [progOff, po32, stepOff]
    rw [bv32_setWidth64_toNat, hargAt 0 (hsArg2 ▸ (by decide : 0 < 2)), hnPremN,
      show c.header.layout.stepOff / 4 + pos + 4 + sh.n_prem.toNat + 0 =
        c.header.layout.stepOff / 4 + pos + (4 + sh.n_prem.toNat) by
        simp only [Nat.add_zero, Nat.add_assoc],
      UInt32.toNat_ofNat', BitVec.toNat_ofNat]
  have hplNat : progLen.toNat = (s.args[1]'(hsArg2 ▸ (by decide : 1 < 2))).toNat := by
    dsimp only [progLen, pl32, stepOff]
    rw [bv32_setWidth64_toNat, hargAt 1 (hsArg2 ▸ (by decide : 1 < 2)), hnPremN,
      show c.header.layout.stepOff / 4 + pos + 4 + sh.n_prem.toNat + 1 =
        c.header.layout.stepOff / 4 + pos + (4 + sh.n_prem.toNat + 1) by simp only [Nat.add_assoc],
      UInt32.toNat_ofNat', BitVec.toNat_ofNat]
  have hargsEq : s.subArtArgs? = some ⟨progOff.toNat, progLen.toNat⟩ := by
    have h := step_subArtArgs_eq hsFl0 hsArg2 rfl rfl
    rwa [← hpoNat, ← hplNat] at h
  have hauxBvNat : (BitVec.setWidth 64 ch.aux_bytes).toNat = auxBytes := by
    rw [bv32_setWidth64_toNat, hauxEq]
  jzr herr0M, hpoLeB
  have hpoLe : progOff.toNat ≤ auxBytes := by
    have h1 := jnz_ge_of_ult_f hpoLeB; rwa [hauxBvNat] at h1
  jzr herr0M, hplLeB
  have hplLe : progOff.toNat + progLen.toNat ≤ auxBytes := by
    have h := jnz_ge_of_ult_f hplLeB
    change progLen.toNat ≤ (BitVec.setWidth 64 ch.aux_bytes - progOff).toNat at h
    rw [bv64_sub_toNat (hauxBvNat.symm ▸ hpoLe), hauxBvNat] at h
    exact add_le_of_le_sub hpoLe h
  let tailOff : Val i64 := ((progOff + progLen) + (7 : Val i64)) &&& (~~~(7 : Val i64))
  jzr herr0M, htoLeB
  have htoLe : tailOff.toNat ≤ auxBytes := by
    have h1 := jnz_ge_of_ult_f htoLeB; rwa [hauxBvNat] at h1
  jzr herr0M, h16LeB
  have h16Le : tailOff.toNat + 16 ≤ auxBytes := by
    have h := jnz_ge_of_ult_f h16LeB
    change 16 ≤ (BitVec.setWidth 64 ch.aux_bytes - tailOff).toNat at h
    rw [bv64_sub_toNat (hauxBvNat.symm ▸ htoLe), hauxBvNat] at h
    exact add_le_of_le_sub htoLe h
  let auxBase := certPtr + BitVec.ofNat 64 auxOff
  let progPtr := auxBase + progOff
  let tailPtr := auxBase + tailOff
  have hprogEnd : auxOff + progOff.toNat + progLen.toNat ≤ cert.length :=
    Nat.add_assoc auxOff progOff.toNat progLen.toNat ▸
      Nat.le_trans (Nat.add_le_add_left hplLe auxOff) hauxFit
  have hprogOffLt : auxOff + progOff.toNat < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_right _ _) hprogEnd)
      (lt64_of_add_lt_right hcertFit)
  have hprogPtrEq : progPtr = certPtr + BitVec.ofNat 64 (auxOff + progOff.toNat) :=
    bv64_add_ofNat_eq (lt64_of_add_lt_left hprogOffLt) hprogOffLt
  have htail16End : auxOff + tailOff.toNat + 16 ≤ cert.length :=
    Nat.add_assoc auxOff tailOff.toNat 16 ▸
      Nat.le_trans (Nat.add_le_add_left h16Le auxOff) hauxFit
  have htailOffLt : auxOff + tailOff.toNat < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_right _ _) htail16End)
      (lt64_of_add_lt_right hcertFit)
  have htailPtrEq : tailPtr = certPtr + BitVec.ofNat 64 (auxOff + tailOff.toNat) :=
    bv64_add_ofNat_eq (lt64_of_add_lt_left htailOffLt) htailOffLt
  jzr herr0M, _hpptrNe0B
  obtain ⟨_, h16Len, F16, hmTail16, _⟩ := cert_slice_mem htailPtrEq
    (len := 16) htail16End (le64_of_add_lt hcertFit) hmCert0
  have htail16Fit : tailPtr.toNat + 16 < 2 ^ 64 :=
    bv64_ptr_slice_fit htailPtrEq htail16End hcertFit
  have hRdT16 : ∀ {off : Val i64} {Q' : Post [i64]}, off.toNat + 4 ≤ 16 →
      Q' (auxRd32 (sliceBytes cert (auxOff + tailOff.toNat) 16) (0 + off.toNat), ()) m →
      cpcAuxRd32Spec (tailPtr, off, ()) m Q' X :=
    fun ho hq => ⟨tailPtr, _, 0, F16, (BitVec.add_zero tailPtr).symm,
      by rw [h16Len]; exact htail16Fit, by rw [h16Len, Nat.zero_add]; exact ho, hmTail16, hq⟩
  c0call hAux32; refine hRdT16 (by decide) ?_; c0call hAux32; refine hRdT16 (by decide) ?_
  c0call hAux32; refine hRdT16 (by decide) ?_; c0call hAux32; refine hRdT16 (by decide) ?_
  let tail16 := sliceBytes cert (auxOff + tailOff.toNat) 16
  let nvmBv := auxRd32 tail16 (0 + (0 : Val i64).toNat)
  let ntmBv := auxRd32 tail16 (0 + (4 : Val i64).toNat)
  let lratOff := auxRd32 tail16 (0 + (8 : Val i64).toNat)
  let lratLen := auxRd32 tail16 (0 + (12 : Val i64).toNat)
  jzr herr0M, hnvmMaxB; have hnvmMax : nvmBv.toNat ≤ 0x04000000 := jnz_ge_of_ult_f hnvmMaxB
  c0s; refine wp_load_state_u32 108 hmSt0 (congrArg (_ + ·) rfl) (by decide)
    ws.state.slice_total_nodes ?_
  jzr herr0M, hntmLeB; have hntm32 : ntmBv.toNat < 2 ^ 32 := auxRd32_lt _ _
  jzr herr0M, htailFitB
  have htailBytesLe : 16 + 4 * nvmBv.toNat + 4 * ntmBv.toNat ≤ auxBytes - tailOff.toNat := by
    have h0 := jnz_ge_of_ult_f htailFitB
    have hsumLt : nvmBv.toNat + ntmBv.toNat < 2 ^ 33 :=
      Nat.lt_of_lt_of_le (Nat.add_lt_add_of_le_of_lt hnvmMax hntm32) (by decide)
    have hsum : (nvmBv + ntmBv).toNat = nvmBv.toNat + ntmBv.toNat :=
      bv64_add_toNat (Nat.lt_trans hsumLt (by decide))
    have hmul : ((nvmBv + ntmBv) * (4 : Val i64)).toNat = 4 * (nvmBv.toNat + ntmBv.toNat) := by
      rw [show (4 : Val i64) = 4#64 from rfl, bv64_mul4_toNat_of_lt (by
        rw [hsum]; exact Nat.lt_trans (Nat.mul_lt_mul_of_pos_left hsumLt (by decide)) (by decide)),
        hsum]
    have h16 : ((16 : Val i64) + (nvmBv + ntmBv) * (4 : Val i64)).toNat =
        16 + 4 * nvmBv.toNat + 4 * ntmBv.toNat := by
      rw [bv64_add_toNat (by
        rw [show (16 : Val i64).toNat = 16 from rfl, hmul]
        exact Nat.lt_trans
          (Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_left hsumLt (by decide)) 16) (by decide)),
        show (16 : Val i64).toNat = 16 from rfl, hmul, Nat.mul_add, ← Nat.add_assoc]
    rw [h16, bv64_sub_toNat (hauxBvNat.symm ▸ htoLe), hauxBvNat] at h0; exact h0
  jzr herr0M, hloLeB; have hloLe : lratOff.toNat ≤ auxBytes := by
    have h1 := jnz_ge_of_ult_f hloLeB; rwa [hauxBvNat] at h1
  jzr herr0M, hllLeB
  have hlratBound : auxOff + lratOff.toNat + lratLen.toNat ≤ cert.length := by
    have h := jnz_ge_of_ult_f hllLeB
    change lratLen.toNat ≤ (BitVec.setWidth 64 ch.aux_bytes - lratOff).toNat at h
    rw [bv64_sub_toNat (hauxBvNat.symm ▸ hloLe), hauxBvNat] at h
    exact Nat.add_assoc auxOff lratOff.toNat lratLen.toNat ▸
      Nat.le_trans (Nat.add_le_add_left (add_le_of_le_sub hloLe h) auxOff) hauxFit
  let tailLen := 16 + 4 * nvmBv.toNat + 4 * ntmBv.toNat
  let progBytes := sliceBytes cert (auxOff + progOff.toNat) progLen.toNat
  let tailBytes := sliceBytes cert (auxOff + tailOff.toNat) tailLen
  have htailEnd : auxOff + tailOff.toNat + tailLen ≤ cert.length :=
    Nat.add_assoc auxOff tailOff.toNat tailLen ▸
      Nat.le_trans (Nat.add_le_add_left (add_le_of_le_sub htoLe htailBytesLe) auxOff) hauxFit
  obtain ⟨_, hprogLenEq, Fprog0, hmProg0, _⟩ := cert_slice_mem hprogPtrEq
    (len := progLen.toNat) hprogEnd (le64_of_add_lt hcertFit) hmCert0
  obtain ⟨_, htailLenEq, Ftail0, hmTail0, _⟩ := cert_slice_mem htailPtrEq
    (len := tailLen) htailEnd (le64_of_add_lt hcertFit) hmCert0
  -- `bv_validate(prog_ptr, prog_len)`
  c0s; refine wp_call_of_spec _ _ (hValidate _ _ _ _ ?_)
  dsimp only [vals, Arg.val, Prod.fst, Prod.snd]
  refine ⟨progBytes, Fprog0, hprogLenEq.symm, hmProg0, fun rVal hrVal => ?_⟩
  cases rVal
  · rw [wp]; dsimp only [Arg.val]; exact ⟨fun h => absurd h (by decide), fun _ => herr0M⟩
  · rw [wp]; dsimp only [Arg.val]; refine ⟨fun _ => ?_, fun h => absurd h (by decide)⟩
    rw [← hkPostVal]; fsplit_wp subArtPostValSlice_eq
    refine wp_let_tail1 fun kBlast hkBlast => ?_; dsimp only [subArtPostValSlice]
    obtain ⟨_, hprogFit, hvBvp⟩ := hrVal.mp rfl
    obtain ⟨vars, cwords, nodes, prog, hp⟩ := validBVP1_parse hvBvp
    have hprog60 : progBytes.length < 2 ^ 60 := hprogLenEq ▸
      Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_left _ _) hplLe)
        (Nat.lt_trans haux32 (by decide))
    have htail60 : tailBytes.length < 2 ^ 60 := htailLenEq ▸
      Nat.lt_of_le_of_lt (Nat.le_trans htailBytesLe (Nat.sub_le _ _))
        (Nat.lt_trans haux32 (by decide))
    have htailFit : tailPtr.toNat + tailBytes.length < 2 ^ 64 :=
      htailLenEq ▸ bv64_ptr_slice_fit htailPtrEq htailEnd hcertFit
    have hrdTail : ∀ off, off + 4 ≤ 16 → auxRd32 tailBytes off = auxRd32 tail16 off := by
      intro off hoff; unfold auxRd32 tailBytes tail16 sliceBytes
      have h1 : ∀ r < 4, ((cert.drop (auxOff + tailOff.toNat)).take tailLen).getD (off + r) 0 =
          ((cert.drop (auxOff + tailOff.toNat)).take 16).getD (off + r) 0 := fun r hr => by
        have hr16 : off + r < 16 := Nat.lt_of_lt_of_le (Nat.add_lt_add_left hr off) hoff
        have hrTl : off + r < tailLen :=
          Nat.lt_of_lt_of_le hr16 (Nat.le_trans (Nat.le_add_right 16 _) (Nat.le_add_right _ _))
        simp only [List.getD_eq_getElem?_getD,
          List.getElem?_take_of_lt hrTl, List.getElem?_take_of_lt hr16]
      have h0 := h1 0 (by decide); simp only [Nat.add_zero] at h0
      rw [h0, h1 1 (by decide), h1 2 (by decide), h1 3 (by decide)]
    c0call hLower; refine ⟨wfMode, in0Ptr, in0Len, certPtr, certLen, workLen, in0, cert, p, rom,
      c, allSorts, allSyms, allNodes, stepIdx, pos, ws, s, premTerms, progBytes, tailBytes,
      vars, cwords, nodes, prog, nvmBv.toNat, ntmBv.toNat, F,
      hstepPtr, hactCopy, hp, hprog60, hprogFit, ⟨Fprog0, hmProg0⟩,
      htailLenEq, htail60, htailFit,
      by rw [hrdTail 0 (by decide)]; rfl, by rw [hrdTail 4 (by decide)]; rfl,
      ⟨Ftail0, hmTail0⟩, hm, fun rcLv hrcLv hrootOk => ?_⟩
    jzr herr0M, hrcLvNeB
    have hrootEv := hrootOk (hrcLv.resolve_left (jnz_ne hrcLvNeB))
    have hprogAux : sliceBytes c.aux progOff.toNat progLen.toNat = progBytes := by
      rcases cert_aux_eq_drop_take hctx.2.2.1 with ⟨_, _, hauxEqSlice⟩
      rw [← hauxEqSlice]; dsimp only [progBytes, auxOff]
      simp only [sliceBytes, List.drop_take, List.drop_drop, List.take_take]
      rw [Nat.min_eq_left (Nat.le_sub_of_add_le (Nat.add_comm progOff.toNat progLen.toNat ▸ hplLe))]
    c0s; refine wp_load_state_u64 72 hmSt0 (congrArg (_ + ·) rfl) (by decide)
      ws.state.slice_scratch_off ?_
    c0s; refine wp_load_state_u64 40 hmSt0 (congrArg (_ + ·) rfl) (by decide)
      ws.state.slice_work_len ?_
    c0s; refine wp_load_state_u64 72 hmSt0 (congrArg (_ + ·) rfl) (by decide)
      ws.state.slice_scratch_off ?_
    rw [hstScr, hstWLen]; let scrPtr := workPtr + BitVec.ofNat 64 wl.scratchOff
    have hscrOff64 : wl.scratchOff < 2 ^ 64 := Nat.lt_of_le_of_lt hscrOffLe workLen.isLt
    have hremNat : (workLen - BitVec.ofNat 64 wl.scratchOff).toNat = remScr := by
      dsimp only [remScr]
      rw [bv64_sub_toNat (by rw [bv64_ofNat_toNat_of_lt hscrOff64]; exact hscrOffLe),
        bv64_ofNat_toNat_of_lt hscrOff64]
    refine art_wp_join_grp_mem (ts := [i64])
      (fun (wcap, ()) => wcap.toNat ≤ remScr ∧ wcap.toNat ≤ 0x80000000)
      (fun ⟨wcap, ⟨⟩⟩ ⟨hwcapRem, hwcapMax⟩ => ?_)
      (fun _ hJcap => by
        c0s; refine wp_jnz_split'
          (fun hgtB => by
            c0fg; refine hJcap (0x80000000#64, ()) ⟨?_, Nat.le_refl _⟩
            have h := jnz_lt_of_ult_t hgtB; dsimp only [lift2, Arg.val] at h; rw [hremNat] at h
            exact Nat.le_of_lt h)
          (fun hleB => by
            c0fg; refine hJcap (_, ())
              ⟨by dsimp only [lift2, Arg.val]; rw [hremNat]; exact Nat.le_refl _, ?_⟩
            exact jnz_ge_of_ult_f hleB))
    have hwpScrLt : workPtr.toNat + wl.scratchOff < 2 ^ 64 :=
      Nat.lt_of_le_of_lt (Nat.add_le_add_left hscrOffLe workPtr.toNat) hworkFit
    have hscrFitRem : scrPtr.toNat + remScr < 2 ^ 64 := by
      dsimp only [scrPtr, remScr]
      rw [bv64_add_ofNat_toNat hwpScrLt, Nat.add_assoc, Nat.add_sub_of_le hscrOffLe]; exact hworkFit
    have hspSw := region_split_eq (a := scrPtr) (n1 := wcap.toNat) (n2 := remScr - wcap.toNat)
      (n := remScr) (Nat.add_sub_of_le hwcapRem) (le64_of_add_lt hscrFitRem)
    let Rws := bytes workPtr ws.state.toBytes ⋆
      array (t := i32) (workPtr + BitVec.ofNat 64 wl.factOff) ws.fact ⋆
      array (t := i32) (workPtr + BitVec.ofNat 64 wl.scopeOff) ws.scope ⋆
      array (t := i32) (workPtr + BitVec.ofNat 64 wl.markOff) ws.mark
    let Rrest := region (scrPtr + BitVec.ofNat 64 wcap.toNat) (remScr - wcap.toNat) ⋆
      Rws ⋆ bytes in0Ptr in0 ⋆ F
    have hmCertSw : ((bytes certPtr cert ⋆ Rrest) ⋆ region scrPtr wcap.toNat) m := by
      have h1 := hm; rw [cpcWorkAt_eq, hspSw] at h1
      dsimp only [scrPtr, Rrest, Rws]; fperm h1
    have hToInv : ∀ m', (region scrPtr wcap.toNat ⋆ bytes certPtr cert ⋆ Rrest) m' → InvMem m' := by
      intro m' hm'
      let pTail := scrPtr + BitVec.ofNat 64 wcap.toNat
      have h1 : (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆
          (Rws ⋆ (region scrPtr wcap.toNat ⋆ region pTail (remScr - wcap.toNat))) ⋆ F) m' := by
        dsimp only [pTail]; dsimp only [Rrest] at hm'; fperm hm'
      dsimp only [pTail] at h1; rw [← hspSw] at h1
      dsimp only [InvMem]; rw [cpcWorkAt_eq]
      dsimp only [scrPtr, Rws] at h1; fperm h1
    obtain ⟨m1, m2, hu, hd, hm1, hm2⟩ := sep_iff.mp hmCertSw
    obtain ⟨_, _, Fprog, hmProg1, hjoinProg1⟩ := cert_slice_mem hprogPtrEq
      (len := progLen.toNat) hprogEnd (le64_of_add_lt hcertFit) hm1
    have hmProgSw : (bytes progPtr progBytes ⋆ region scrPtr wcap.toNat ⋆ Fprog) m := by
      have h1 := sep_iff.mpr ⟨m1, m2, hu, hd, hmProg1, hm2⟩
      dsimp only [progBytes]; fperm h1
    rw [← hkBlast]
    exact cpc_check_sub_art_blast_wp Γ hInit hEval hCoi hDimacs hLrat hp hprogFit hcertFit rfl
      hlratBound (Nat.lt_of_le_of_lt (Nat.add_le_add_left hwcapRem scrPtr.toNat) hscrFitRem)
      hwcapMax hjoinProg1 hmProgSw
      (fun m' hm' => herr0 m' (hToInv m' hm'))
      (fun m' hm' hunsat => hQ 1#64 m' (Or.inr rfl) (hToInv m' hm') fun _ =>
        ⟨hopcArt, hsFl0, ⟨progOff.toNat, progLen.toNat⟩, prog, hargsEq,
         by rw [hprogAux]; exact hp.parse_eq, hunsat,
         fun bval ival holds hHom hprems hnotConcl =>
           ⟨_, hrootEv bval ival holds hHom hprems hnotConcl⟩⟩)

/-! ## 4. `cpcSubArt_tableImpl` (`30` Functions) & `#assert_std3` Audits -/

public section

/-- All `30` functions of `cpc_sub_art_fns` satisfy `subArtSpecs` (`<= std3`). -/
theorem cpcSubArt_tableImpl (Γ : Env) (hAgree : AgreesSharedSubs Γ)
    (hV : Γ.Sat Spec.Validate.specs) (hR : Γ.Sat rulesSpecs) (hC : Γ.Sat subCcLfkSpecs)
    (hArt : Γ.Sat subArtSpecs) :
    TableImpl Γ cpc_sub_art_fns subArtSpecs := by
  have hRd32 := has_cpc_rd_u32 hV; have hAddr := has_cpc_node_addr hV
  have hSpack := has_cpc_node_spack hV; have hPool := has_cpc_node_pool_base hR
  have hAux32 := has_cpc_aux_rd32 hC; have hAuxOff := has_cpc_cert_aux_off hC
  have hLitB := has_cpc_node_lit_base hC; have h0 := has_cpc_bvp_node_off hArt
  have h1 := has_cpc_bvp_get_arg hArt; have h2 := has_cpc_bvp_match_l hArt
  have h3 := has_cpc_bvp_match_r hArt; have h4 := has_cpc_bvp_match_un hArt
  have h5 := has_cpc_bvp_match_bin hArt; have h6 := has_cpc_bvp_check_u32_const hArt
  have h7 := has_cpc_bvp_check_const_special hArt; have h9 := has_cpc_bvp_check_limbs_const hArt
  have h10 := has_cpc_bvp_check_neg hArt; have h11 := has_cpc_bvp_check_ext hArt
  have h13 := has_cpc_bvp_check_fold hArt; have h14 := has_cpc_bvp_check_int_proj hArt
  have h22 := has_cpc_bvp_check_sdiv_branch hArt
  exact
    ⟨SpecEntry.Impl.of (cpc_bvp_node_off_wp Γ hAux32),
     SpecEntry.Impl.of (cpc_bvp_get_arg_wp Γ hAux32 h0),
     SpecEntry.Impl.of (cpc_bvp_match_l_wp Γ h1),
     SpecEntry.Impl.of (cpc_bvp_match_r_wp Γ h1),
     SpecEntry.Impl.of (cpc_bvp_match_un_wp Γ h1),
     SpecEntry.Impl.of (cpc_bvp_match_bin_wp Γ h2),
     SpecEntry.Impl.of (cpc_bvp_check_u32_const_wp Γ hAux32 h1),
     SpecEntry.Impl.of (cpc_bvp_check_const_special_wp Γ h1 h6),
     SpecEntry.Impl.of (cpc_art_limb_word32_wp Γ (has_cpc_rd_u64 hV)),
     SpecEntry.Impl.of (cpc_bvp_check_limbs_const_wp Γ hAux32 h1 (has_cpc_art_limb_word32 hArt)),
     SpecEntry.Impl.of (cpc_bvp_check_neg_wp Γ h1 h4 h6),
     SpecEntry.Impl.of (cpc_bvp_check_ext_wp Γ h3 h5 h6),
     SpecEntry.Impl.of (cpc_bvp_check_is_zero_wp Γ h1 h2 h10),
     SpecEntry.Impl.of (cpc_bvp_check_fold_wp Γ hRd32 hAddr hSpack hPool hAux32 h3),
     SpecEntry.Impl.of (cpc_bvp_check_int_proj_wp Γ hAddr hSpack hLitB hAux32 h1 h5 h6 h9 h10 h11),
     SpecEntry.Impl.of (cpc_bvp_check_bv_simple_wp Γ hAddr hSpack hLitB hAux32 h1 h2 h4 h5 h9 h10),
     SpecEntry.Impl.of (cpc_bvp_check_bv_ext_wp Γ hRd32 hAddr hSpack (has_cpc_node_nat_lit hV)
       hPool hAux32 h1 h2 h3 h5 h11 (has_cpc_bvp_check_is_zero hArt) h13 h14),
     SpecEntry.Impl.of (cpc_bvp_check_int_slt_wp Γ hAux32 h0 h1 h7 h14),
     SpecEntry.Impl.of (cpc_bvp_check_int_cmp_wp Γ hAddr hAux32 h0 h1 h14
       (has_cpc_bvp_check_int_slt hArt)),
     SpecEntry.Impl.of (cpc_bvp_check_bool_core_wp Γ hRd32 hAddr hSpack hPool hAux32
       h1 h3 h4 h5 h13 (has_cpc_bvp_check_int_cmp hArt)),
     SpecEntry.Impl.of (cpc_bvp_check_bv_slt_node_wp Γ h1 h2 h7),
     SpecEntry.Impl.of (cpc_bvp_check_bv_pred_wp Γ hAddr hSpack hAux32 h1 h2 h3 h5 h6 h7 h10 h11
       (has_cpc_bvp_check_bv_slt_node hArt)),
     SpecEntry.Impl.of (cpc_bvp_check_sdiv_branch_wp Γ h1 h2 h5 h6 h7 h10),
     SpecEntry.Impl.of (cpc_bvp_check_smod_branch_wp Γ h1 h2 h5 h6 h10),
     SpecEntry.Impl.of (cpc_bvp_check_signed_div_conj_wp Γ h1 h2 h5 h10 h22
       (has_cpc_bvp_check_smod_branch hArt)),
     SpecEntry.Impl.of (cpc_bvp_extract_def_z_wp Γ h1 h3),
     SpecEntry.Impl.of (cpc_bvp_check_def_conj_wp Γ hRd32 hAddr hSpack hPool hAux32
       h0 h1 h4 h5 h22 (has_cpc_bvp_check_signed_div_conj hArt) (has_cpc_bvp_extract_def_z hArt)),
     SpecEntry.Impl.of (cpc_bvp_justify_conj_wp Γ hRd32 hAux32 h4
       (has_cpc_bvp_check_def_conj hArt)),
     SpecEntry.Impl.of (cpc_bv_lower_verify_wp Γ hSpack hAux32 h1
       (has_cpc_bvp_check_bv_simple hArt) (has_cpc_bvp_check_bv_ext hArt)
       (has_cpc_bvp_check_bool_core hArt) (has_cpc_bvp_check_bv_pred hArt)
       (has_cpc_bvp_justify_conj hArt)),
     SpecEntry.Impl.of (cpc_check_sub_art_wp Γ hAgree hAuxOff hRd32 hAux32
       (has_cpc_bv_lower_verify hArt)),
     trivial⟩

#assert_std3 cpc_bv_lower_verify_wp
#assert_std3 cpc_check_sub_art_wp
#assert_std3 cpcSubArt_tableImpl

end -- public section

end LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Sub
