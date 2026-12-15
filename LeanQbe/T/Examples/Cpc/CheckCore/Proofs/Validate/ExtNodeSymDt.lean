/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Validate.ExtNodeOps
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Bytes
import LeanQbe.T.Logic.FrameCalc.Std.RegionBytes
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.Std.BytesU32
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
import LeanQbe.T.Logic.FrameCalcExt.StateLens
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
meta import LeanQbe.T.Logic.FrameCalcExt.StateLens
import Init.Omega

/-!
# Extended Validator Node Helpers Part 2 (`ExtNodeSymDt`)

FrameCalc WP proofs (`set_option framecalc.check true`, `<= std3`, `0` sorry, `0` warnings,
`0` `maxHeartbeats` bumps) for the remaining two node helper functions in
`Cpc/CheckCore/Src/ValidateExt.lean`:
- `cpc_check_node_dt_quant` (DT tester `0x00A3`, DT updater `0x00A4`, quantifiers `0x00A0`/`0x00A1`)
- `cpc_check_node_sym_mode` (`SYM_REF` with `S4-20` `varSym` sort check +
  `SYM_APP` with DT ctors/sels)
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Validate

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open LeanQbe.T.FC.RegionBytes
open LeanQbe.T.FC.Index64
open LeanQbe.T.FC.BytesU32
open LeanQbe.T.FC.Ext
open LeanQbe.T.Examples.Cpc.Wire
open LeanQbe.T.Examples.Cpc.CheckCore.Src
open LeanQbe.T.Examples.Cpc.CheckCore.Src.Validate
open LeanQbe.T.Examples.Cpc.CheckCore.Src.ValidateExt
open LeanQbe.T.Examples.Cpc.CheckCore.Spec
open LeanQbe.T.Examples.Cpc.CheckCore.Spec.Validate
open LeanQbe.T.Examples.Cpc.CheckCore.Spec.ValidateExt
open LeanQbe.T.Examples.Cpc.CheckCore.Proofs
open scoped LeanQbe.T.FC

/-! ## 1. Compact Field-Load Tactics & Address Helpers -/
private theorem ld_a0 {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {addr : BitVec 64} (nr : CpcNodeRec) {R : Mem 64 → Prop}
    {a : Arg Val i64} {k : Val i32 → Expr Val Cont rs} (hm : (bytes addr nr.toBytes ⋆ R) m)
    (hk : wp Γ Q X (k nr.a0) m) (ha : a.val = addr := by rfl) :
    wp Γ Q X (.load i32 a k) m :=
  wp_load_bytes_zero rfl (by decide) hm ha (by rw [nr.toBytes_length]; decide)
    (by rw [nr.toBytes_length]; decide) nr.slice_a0 hk
private theorem ld_a1 {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {addr : BitVec 64} (nr : CpcNodeRec) {R : Mem 64 → Prop}
    {a : Arg Val i64} {k : Val i32 → Expr Val Cont rs} (hm : (bytes addr nr.toBytes ⋆ R) m)
    (hk : wp Γ Q X (k nr.a1) m) (ha : a.val = addr + 4#64 := by rfl) :
    wp Γ Q X (.load i32 a k) m :=
  wp_load_bytes_off 4 rfl (by decide) hm ha (by rw [nr.toBytes_length]; decide)
    (by rw [nr.toBytes_length]; decide) nr.slice_a1 hk
private theorem ld_opar {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {addr : BitVec 64} (nr : CpcNodeRec) {R : Mem 64 → Prop}
    {a : Arg Val i64} {k : Val i32 → Expr Val Cont rs} (hm : (bytes addr nr.toBytes ⋆ R) m)
    (hk : wp Γ Q X (k nr.op_ar) m) (ha : a.val = addr + 8#64 := by rfl) :
    wp Γ Q X (.load i32 a k) m :=
  wp_load_bytes_off 8 rfl (by decide) hm ha (by rw [nr.toBytes_length]; decide)
    (by rw [nr.toBytes_length]; decide) nr.slice_op_ar hk
private theorem ld_sid {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {addr : BitVec 64} (nr : CpcNodeRec) {R : Mem 64 → Prop}
    {a : Arg Val i64} {k : Val i32 → Expr Val Cont rs} (hm : (bytes addr nr.toBytes ⋆ R) m)
    (hk : wp Γ Q X (k nr.sort_id) m) (ha : a.val = addr + 12#64 := by rfl) :
    wp Γ Q X (.load i32 a k) m :=
  wp_load_bytes_off 12 rfl (by decide) hm ha (by rw [nr.toBytes_length]; decide)
    (by rw [nr.toBytes_length]; decide) nr.slice_sort_id hk
private theorem ld_yka {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {addr : BitVec 64} (yr : CpcSymRec) {R : Mem 64 → Prop}
    {a : Arg Val i64} {k : Val i32 → Expr Val Cont rs} (hm : (bytes addr yr.toBytes ⋆ R) m)
    (hk : wp Γ Q X (k yr.kind_arity) m) (ha : a.val = addr + 4#64 := by rfl) :
    wp Γ Q X (.load i32 a k) m :=
  wp_load_bytes_off 4 rfl (by decide) hm ha (by rw [yr.toBytes_length]; decide)
    (by rw [yr.toBytes_length]; decide) yr.slice_kind_arity hk
private theorem ld_yret {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {addr : BitVec 64} (yr : CpcSymRec) {R : Mem 64 → Prop}
    {a : Arg Val i64} {k : Val i32 → Expr Val Cont rs} (hm : (bytes addr yr.toBytes ⋆ R) m)
    (hk : wp Γ Q X (k yr.ret_sort) m) (ha : a.val = addr + 8#64 := by rfl) :
    wp Γ Q X (.load i32 a k) m :=
  wp_load_bytes_off 8 rfl (by decide) hm ha (by rw [yr.toBytes_length]; decide)
    (by rw [yr.toBytes_length]; decide) yr.slice_ret_sort hk
private theorem ld_yoff {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {addr : BitVec 64} (yr : CpcSymRec) {R : Mem 64 → Prop}
    {a : Arg Val i64} {k : Val i32 → Expr Val Cont rs} (hm : (bytes addr yr.toBytes ⋆ R) m)
    (hk : wp Γ Q X (k yr.arg_pool_off) m) (ha : a.val = addr + 12#64 := by rfl) :
    wp Γ Q X (.load i32 a k) m :=
  wp_load_bytes_off 12 rfl (by decide) hm ha (by rw [yr.toBytes_length]; decide)
    (by rw [yr.toBytes_length]; decide) yr.slice_arg_pool_off hk
private theorem ld_pns {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {base : BitVec 64} {ph : CpcProbHdr} {R : Mem 64 → Prop}
    {a : Arg Val i64} {k : Val i32 → Expr Val Cont rs} (hm : (bytes base ph.toBytes ⋆ R) m)
    (hk : wp Γ Q X (k ph.n_sorts) m) (ha : a.val = base + 8#64 := by rfl) :
    wp Γ Q X (.load i32 a k) m :=
  wp_load_hdr64_u32 8 hm ha ph.toBytes_length (by decide) ph.slice_n_sorts hk
private theorem ld_pnsy {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {base : BitVec 64} {ph : CpcProbHdr} {R : Mem 64 → Prop}
    {a : Arg Val i64} {k : Val i32 → Expr Val Cont rs} (hm : (bytes base ph.toBytes ⋆ R) m)
    (hk : wp Γ Q X (k ph.n_syms) m) (ha : a.val = base + 12#64 := by rfl) :
    wp Γ Q X (.load i32 a k) m :=
  wp_load_hdr64_u32 12 hm ha ph.toBytes_length (by decide) ph.slice_n_syms hk
private theorem ld_pnp {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {base : BitVec 64} {ph : CpcProbHdr} {R : Mem 64 → Prop}
    {a : Arg Val i64} {k : Val i32 → Expr Val Cont rs} (hm : (bytes base ph.toBytes ⋆ R) m)
    (hk : wp Γ Q X (k ph.n_pool) m) (ha : a.val = base + 20#64 := by rfl) :
    wp Γ Q X (.load i32 a k) m :=
  wp_load_hdr64_u32 20 hm ha ph.toBytes_length (by decide) ph.slice_n_pool hk
private theorem ld_cns {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {base : BitVec 64} {ch : CpcCertHdr} {R : Mem 64 → Prop}
    {a : Arg Val i64} {k : Val i32 → Expr Val Cont rs} (hm : (bytes base ch.toBytes ⋆ R) m)
    (hk : wp Γ Q X (k ch.n_sorts_x) m) (ha : a.val = base + 8#64 := by rfl) :
    wp Γ Q X (.load i32 a k) m :=
  wp_load_hdr64_u32 8 hm ha ch.toBytes_length (by decide) ch.slice_n_sorts_x hk
private theorem ld_cnsy {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {base : BitVec 64} {ch : CpcCertHdr} {R : Mem 64 → Prop}
    {a : Arg Val i64} {k : Val i32 → Expr Val Cont rs} (hm : (bytes base ch.toBytes ⋆ R) m)
    (hk : wp Γ Q X (k ch.n_syms_x) m) (ha : a.val = base + 12#64 := by rfl) :
    wp Γ Q X (.load i32 a k) m :=
  wp_load_hdr64_u32 12 hm ha ch.toBytes_length (by decide) ch.slice_n_syms_x hk
private theorem ld_cnp {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {base : BitVec 64} {ch : CpcCertHdr} {R : Mem 64 → Prop}
    {a : Arg Val i64} {k : Val i32 → Expr Val Cont rs} (hm : (bytes base ch.toBytes ⋆ R) m)
    (hk : wp Γ Q X (k ch.n_pool_x) m) (ha : a.val = base + 20#64 := by rfl) :
    wp Γ Q X (.load i32 a k) m :=
  wp_load_hdr64_u32 20 hm ha ch.toBytes_length (by decide) ch.slice_n_pool_x hk

private theorem cert_sym_bounds_eq {isCertW : BitVec 32} {in0 cert : List UInt8}
    (hc : (isCertW != 0#32) = true)
    (hlim : (probHdrAt in0).toWire.nSyms.toNat + (certHdrAt cert).toWire.nSymsX.toNat <
      4294967295) :
    ((probHdrAt in0).n_syms + (certHdrAt cert).n_syms_x).toNat = rawSymBound (isCertW != 0#32) in0
      cert ∧
    (certHdrAt cert).n_pool_x.toNat = (rawLocalPoolLit (isCertW != 0#32) in0 cert).2.2.1 := by
  refine ⟨?_, by simp only [rawLocalPoolLit, hc, ↓reduceIte]; rfl⟩
  simp only [rawSymBound, hc, ↓reduceIte]; rw [BitVec.toNat_add]
  change ((probHdrAt in0).toWire.nSyms.toNat + (certHdrAt cert).toWire.nSymsX.toNat) % 2 ^ 32 = _
  exact Nat.mod_eq_of_lt (by omega)

private theorem prob_sym_bounds_eq {isCertW : BitVec 32} {in0 cert : List UInt8}
    (heq0 : isCertW = 0#32) :
    (probHdrAt in0).n_syms.toNat = rawSymBound (isCertW != 0#32) in0 cert ∧
    (probHdrAt in0).n_pool.toNat = (rawLocalPoolLit (isCertW != 0#32) in0 cert).2.2.1 := by
  have hf : (isCertW != 0#32) = false := by simp [heq0]
  exact ⟨by simp only [rawSymBound, hf, Bool.false_eq_true, ↓reduceIte]; rfl,
    by simp only [rawLocalPoolLit, hf, Bool.false_eq_true, ↓reduceIte]; rfl⟩

private theorem sym_app_ptrs_eq' {isCert symIsC : Bool} {in0Ptr certPtr : BitVec 64}
    {in0 cert : List UInt8} {a0 argOff : BitVec 32} {sOff : Nat}
    (hpb1 : rawLocalPoolBase isCert in0Ptr certPtr in0 cert =
      (if isCert then certPtr else in0Ptr) +
        BitVec.ofNat 64 (4 * ((rawLocalPoolLit isCert in0 cert).2.1 / 4)))
    (hpb2 : rawLocalPoolBase symIsC in0Ptr certPtr in0 cert =
      (if symIsC then certPtr else in0Ptr) + BitVec.ofNat 64 (4 * (sOff / 4))) :
    (rawLocalPoolBase isCert in0Ptr certPtr in0 cert + ((BitVec.setWidth 64 a0 + 1#64) <<< 2) =
      (if isCert then certPtr else in0Ptr) +
        BitVec.ofNat 64 (4 * ((rawLocalPoolLit isCert in0 cert).2.1 / 4 + a0.toNat + 1))) ∧
    (rawLocalPoolBase symIsC in0Ptr certPtr in0 cert + (BitVec.setWidth 64 argOff <<< 2) =
      (if symIsC then certPtr else in0Ptr) +
        BitVec.ofNat 64 (4 * (sOff / 4 + argOff.toNat))) := by
  refine ⟨?_, ?_⟩
  · have hsh : (BitVec.setWidth 64 a0 + 1#64) <<< (2 : Nat) =
        (BitVec.setWidth 64 a0 + 1#64) <<< 2#64 := rfl
    rw [hpb1, hsh]; have := a0.isLt
    have h1 : (BitVec.setWidth 64 a0 + 1#64).toNat = a0.toNat + 1 := by
      rw [bv64_add_toNat (by
        rw [bv32_setWidth64_toNat, show (1#64 : BitVec 64).toNat = 1 from rfl]; omega),
        bv32_setWidth64_toNat]; rfl
    rw [bv64_shl2_eq (by rw [h1]; omega), h1, ptr_add_ofNat_assoc]; congr 1; congr 1; omega
  · have hsh : BitVec.setWidth 64 argOff <<< (2 : Nat) = BitVec.setWidth 64 argOff <<< 2#64 := rfl
    rw [hpb2, hsh, bv32_sw64_shl2_eq, ptr_add_ofNat_assoc]; congr 1; congr 1; omega

/-! ## 2. `cpc_check_node_dt_quant` WP Proof -/

private theorem bv32_ofNat_u32_toNat (bs : List UInt8) (w : Nat) :
    (BitVec.ofNat 32 (u32AtBytes bs w)).toNat = u32AtBytes bs w := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (u32AtBytes_lt bs w)]

private theorem sym_pool_buf_focus {isCert : Bool} {in0Ptr certPtr : BitVec 64}
    {in0 cert : List UInt8} {R : Mem 64 → Prop} {m : Mem 64} {symId : Nat}
    (hdag : RawDagFramed isCert in0Ptr in0 certPtr cert)
    (hm : (cpcBufs isCert in0Ptr in0 certPtr cert ⋆ R) m)
    (hsymC : decide ((probHdrAt in0).toWire.nSyms.toNat ≤ symId) = true → isCert = true)
    (hslice : (rawSymPoolSlice in0 cert symId).1 =
      if decide ((probHdrAt in0).toWire.nSyms.toNat ≤ symId) then cert else in0) :
    let symIsC := decide ((probHdrAt in0).toWire.nSyms.toNat ≤ symId)
    ∃ RsB : Mem 64 → Prop,
      (bytes (if symIsC then certPtr else in0Ptr) (rawSymPoolSlice in0 cert symId).1 ⋆ RsB) m ∧
      (if symIsC then certPtr else in0Ptr).toNat +
        (rawSymPoolSlice in0 cert symId).1.length < 2 ^ 64 := by
  dsimp only; rw [hslice]
  cases hsc : decide ((probHdrAt in0).toWire.nSyms.toNat ≤ symId)
  · simp only [Bool.false_eq_true, ↓reduceIte]
    exact ⟨_, cpcBufs_in0 hm, hdag.2.1⟩
  · have hc := hsymC hsc
    have hcertB := hdag.2.2; simp only [hc, ↓reduceIte] at hcertB
    simp only [↓reduceIte]
    exact ⟨_, cpcBufs_cert hc hm, hcertB.2.1⟩

local fc_recipe! symdt_sym_bounds (hmPh hdag hhm symB locNP hsymB hlocNP) := "
  fsteps_straight; refine ld_pnsy $hmPh (ld_pnp $hmPh ?_)
  fsteps_straight
  refine wp_join_state (ts := [i32, i32]) (fun p : BitVec 32 × BitVec 32 => (p.1, p.2, ()))
    (fun p m' => m' = m ∧ p.1.toNat = rawSymBound isCert in0 cert ∧
      p.2.toNat = (rawLocalPoolLit isCert in0 cert).2.2.1)
    (fun _ ⟨$symB, $locNP⟩ m' ⟨hm', $hsymB, $hlocNP⟩ => ?_) (fun JB hJB => ?_)
  rotate_left
  { dsimp only [isCert] at hJB
    fguard_split hne0 heq0
    · have hc : (isCertW != 0#32) = true := bne_iff_ne.mpr hne0
      have hcertB := $hdag.2.2; simp only [hc, ↓reduceIte] at hcertB
      have hmCh := bytes_focus_certHdr hcertB.1.1 (by have := hcertB.2.1; omega)
        (cpcBufs_cert hc $hhm.elim)
      fsteps_straight; refine ld_pnsy $hmPh (ld_cnsy hmCh (ld_cnp hmCh ?_))
      fsteps_straight
      have hb := cert_sym_bounds_eq (in0 := in0) (cert := cert) hc
        (by simpa [noneId] using hcertB.2.2.2.1)
      exact hJB (_, _) m ⟨rfl, hb.1, hb.2⟩
    · fsteps_straight
      exact hJB (_, _) m ⟨rfl, (prob_sym_bounds_eq heq0).1, (prob_sym_bounds_eq heq0).2⟩ }
  subst hm'"

local fc_recipe! symdt_sym_addr_a0 (nr hmNode hmPh hdag hhm hsymP hJS) := "
  fsteps_straight; refine ld_a0 $nr $hmNode (ld_pnsy $hmPh ?_)
  fguard_split hltP hgeP
  · fsteps_straight; refine ld_pns $hmPh (ld_a0 $nr $hmNode ?_); fsteps_straight
    exact $hJS _ m' ⟨rfl, prob_sym_addr_eq in0Ptr certPtr hltP⟩
  · have hc : (isCertW != 0#32) = true := $hsymP.1 (decide_eq_true hgeP)
    have hcertB := $hdag.2.2; simp only [hc, ↓reduceIte] at hcertB
    have hmCh := bytes_focus_certHdr hcertB.1.1 (by have := hcertB.2.1; omega)
      (cpcBufs_cert hc $hhm.elim)
    fsteps_straight; refine ld_cns hmCh (ld_a0 $nr $hmNode ?_)
    fsteps_straight; refine ld_pnsy $hmPh ?_; fsteps_straight
    exact $hJS _ m' ⟨rfl, cert_sym_addr_eq in0Ptr certPtr hgeP⟩"

local fc_recipe! symdt_sym_addr_pb (sid hsMod symIsC hmPh hdag hhm hsymP hPoolBase hJS) := "
  fsteps_straight; refine ld_pnsy $hmPh ?_
  fguard_split hltB hgeB
  · have hltP : $sid < (probHdrAt in0).toWire.nSyms.toNat := by
      rwa [show (BitVec.ofNat 32 $sid).toNat = $sid from $hsMod] at hltB
    have hsymF : $symIsC = false := decide_eq_false (Nat.not_le.mpr hltP)
    fsteps_straight; refine ld_pns $hmPh ?_
    fsteps_straight; apply wp_call_of_spec; dsimp only [vals, Arg.val, lift2]; apply $hPoolBase
    refine ⟨(isCertW != 0#32), in0, cert, R, $hdag, fun h => absurd rfl h, $hhm.elim, ?_⟩
    fsteps_straight
    have hsa := prob_sym_addr_eq in0Ptr certPtr (cert := cert) (sidW := BitVec.ofNat 32 $sid)
      (by rwa [show (BitVec.ofNat 32 $sid).toNat = $sid from $hsMod])
    rw [show (BitVec.ofNat 32 $sid).toNat = $sid from $hsMod] at hsa
    exact $hJS (_, _) m' ⟨rfl, hsa, by rw [hsymF]; rfl⟩
  · have hgeP : (probHdrAt in0).toWire.nSyms.toNat ≤ $sid := by
      rwa [show (BitVec.ofNat 32 $sid).toNat = $sid from $hsMod] at hgeB
    have hsymT : $symIsC = true := decide_eq_true hgeP
    have hc : (isCertW != 0#32) = true := $hsymP.1 hsymT
    have hcertB := $hdag.2.2; simp only [hc, ↓reduceIte] at hcertB
    have hmCh := bytes_focus_certHdr hcertB.1.1 (by have := hcertB.2.1; omega)
      (cpcBufs_cert hc $hhm.elim)
    fsteps_straight; refine ld_cns hmCh (ld_pnsy $hmPh ?_)
    fsteps_straight; apply wp_call_of_spec; dsimp only [vals, Arg.val, lift2]; apply $hPoolBase
    refine ⟨(isCertW != 0#32), in0, cert, R, $hdag, fun _ => hc, $hhm.elim, ?_⟩
    fsteps_straight
    have hsa := cert_sym_addr_eq in0Ptr certPtr (cert := cert) (sidW := BitVec.ofNat 32 $sid)
      (by rwa [show (BitVec.ofNat 32 $sid).toNat = $sid from $hsMod])
    rw [show (BitVec.ofNat 32 $sid).toNat = $sid from $hsMod] at hsa
    exact $hJS (_, _) m' ⟨rfl, hsa, by rw [hsymT]; rfl⟩"

private theorem dt_updater_witness {isCert : Bool} {in0 cert : List UInt8}
    {selfId : Nat} {nr : CpcNodeRec} (hnr : rawNodeRec in0 cert selfId = nr)
    (hopEq : (nr.op_ar &&& 0xFFFF#32) = 0x00A4#32) (harEq : (nr.op_ar >>> 16) = 3#32)
    (ha1Eq : nr.a1 = 3#32) (ha03Le : nr.a0.toNat + 3 ≤ (rawLocalPoolLit isCert in0 cert).2.2.1)
    (hselLt : u32AtBytes (rawLocalPoolLit isCert in0 cert).1
      ((rawLocalPoolLit isCert in0 cert).2.1 / 4 + nr.a0.toNat) < rawSymBound isCert in0 cert)
    (hscrLt : u32AtBytes (rawLocalPoolLit isCert in0 cert).1
      ((rawLocalPoolLit isCert in0 cert).2.1 / 4 + (nr.a0.toNat + 1)) < selfId)
    (hnvLt : u32AtBytes (rawLocalPoolLit isCert in0 cert).1
      ((rawLocalPoolLit isCert in0 cert).2.1 / 4 + (nr.a0.toNat + 2)) < selfId)
    (hselK : ((rawSymRec in0 cert (u32AtBytes (rawLocalPoolLit isCert in0 cert).1
      ((rawLocalPoolLit isCert in0 cert).2.1 / 4 + nr.a0.toNat))).kind_arity &&& 0xFF#32) = 3#32)
    (har1 : ((rawSymRec in0 cert (u32AtBytes (rawLocalPoolLit isCert in0 cert).1
      ((rawLocalPoolLit isCert in0 cert).2.1 / 4 + nr.a0.toNat))).kind_arity >>> 8) = 1#32)
    (hdtTag : (rawNodeSpack in0 cert (u32AtBytes (rawLocalPoolLit isCert in0 cert).1
      ((rawLocalPoolLit isCert in0 cert).2.1 / 4 + (nr.a0.toNat + 1))) >>> 32) = 9#64)
    (hdspEq : rawSortPack in0 cert (probHdrAt in0).toWire.nSorts.toNat nr.sort_id.toNat =
      rawNodeSpack in0 cert (u32AtBytes (rawLocalPoolLit isCert in0 cert).1
        ((rawLocalPoolLit isCert in0 cert).2.1 / 4 + (nr.a0.toNat + 1))))
    (hsasSp : rawSortPack in0 cert (probHdrAt in0).toWire.nSorts.toNat
      (u32AtBytes (rawSymPoolSlice in0 cert (u32AtBytes (rawLocalPoolLit isCert in0 cert).1
        ((rawLocalPoolLit isCert in0 cert).2.1 / 4 + nr.a0.toNat))).1
        ((rawSymPoolSlice in0 cert (u32AtBytes (rawLocalPoolLit isCert in0 cert).1
          ((rawLocalPoolLit isCert in0 cert).2.1 / 4 + nr.a0.toNat))).2 / 4 +
          (rawSymRec in0 cert (u32AtBytes (rawLocalPoolLit isCert in0 cert).1
            ((rawLocalPoolLit isCert in0 cert).2.1 / 4 + nr.a0.toNat))).arg_pool_off.toNat)) =
      rawNodeSpack in0 cert (u32AtBytes (rawLocalPoolLit isCert in0 cert).1
        ((rawLocalPoolLit isCert in0 cert).2.1 / 4 + (nr.a0.toNat + 1))))
    (hretEq : RawSortMatchExact in0 cert (probHdrAt in0).toWire.nSorts.toNat
      (rawSymRec in0 cert (u32AtBytes (rawLocalPoolLit isCert in0 cert).1
        ((rawLocalPoolLit isCert in0 cert).2.1 / 4 + nr.a0.toNat))).ret_sort.toNat
      (rawNodeRec in0 cert (u32AtBytes (rawLocalPoolLit isCert in0 cert).1
        ((rawLocalPoolLit isCert in0 cert).2.1 / 4 + (nr.a0.toNat + 2)))).sort_id.toNat) :
    RawNodeDtQuantOk isCert in0 cert selfId := by
  dsimp only [RawNodeDtQuantOk]; rw [hnr]
  exact Or.inr (Or.inl ⟨hopEq, harEq, ha1Eq, ha03Le, hselLt,
    by simpa only [Nat.add_assoc] using hscrLt,
    by simpa only [Nat.add_assoc] using hnvLt,
    hselK, har1,
    by simpa only [Nat.add_assoc] using hdtTag,
    by simpa only [Nat.add_assoc] using hdspEq,
    by simpa only [Nat.add_assoc] using hsasSp,
    by simpa only [Nat.add_assoc] using hretEq⟩)

public theorem cpc_check_node_dt_quant_wp (Γ : Env)
    (hAddr : Γ.Has "cpc_node_addr" cpcNodeAddrSpec)
    (hSortPk : Γ.Has "cpc_sort_pack" cpcSortPackSpec)
    (hNodeSp : Γ.Has "cpc_node_spack" cpcNodeSpackSpec)
    (hPoolBase : Γ.Has "cpc_local_pool_base" cpcLocalPoolBaseSpec)
    (hRd32 : Γ.Has "cpc_rd_u32" cpcRdU32Spec)
    (hPoolLt : Γ.Has "cpc_check_pool_lt" cpcCheckPoolLtSpec)
    (hIsVar : Γ.Has "cpc_is_var_sym_node" cpcIsVarSymNodeSpec) :
    ∀ xs m Q X, cpcCheckNodeDtQuantSpec xs m Q X →
      Func.wp Γ cpc_check_node_dt_quant_body xs m Q X := by
  rintro ⟨in0Ptr, certPtr, isCertW, selfId, ⟨⟩⟩ m Q X
    ⟨mode, in0, cert, R, hdagm, hSymsP, hSymsC, hselfLt, hsortLt, hprev, hm, hQ⟩
  let isCert : Bool := isCertW != 0#32
  have herr0 : Q (0#64, ()) m := hQ 0#64 (Or.inl rfl) (fun h => absurd h (by decide))
  have hdag := hdagm.1; let nr := rawNodeRec in0 cert selfId.toNat
  have hlpB := rawLocalPoolLit_bounds_proj hdag; dsimp only at hlpB
  have hhm : CtxBox ((cpcBufs isCert in0Ptr in0 certPtr cert ⋆ R) m) := hm; clear hm
  unfold Func.wp cpc_check_node_dt_quant_body
  fsteps_straight; apply wp_call_of_spec; dsimp only [vals, Arg.val, lift2]; apply hAddr
  refine ⟨isCert, in0, cert, R, hdag, hselfLt, hhm.elim, ?_⟩
  obtain ⟨Rboth, hmBoth⟩ := focus_probHdr_and_rawNodeRec hdag hselfLt hhm.elim
  have hmPh : (bytes in0Ptr (probHdrAt in0).toBytes ⋆
      (bytes (rawNodeAddr in0Ptr certPtr in0 cert selfId.toNat) nr.toBytes ⋆ Rboth)) m :=
    pred_cast (sep_assoc _ _ _) hmBoth
  have hmNode : (bytes (rawNodeAddr in0Ptr certPtr in0 cert selfId.toNat) nr.toBytes ⋆
      (bytes in0Ptr (probHdrAt in0).toBytes ⋆ Rboth)) m := pred_cast (sep_comm_l _ _ _) hmPh
  fsteps_straight; refine ld_opar nr hmNode (ld_opar nr hmNode ?_); fsteps_straight
  refine ld_pns hmPh (ld_sid nr hmNode ?_)
  fsteps_straight; apply wp_call_of_spec; dsimp only [vals, Arg.val, lift2]; apply hSortPk
  refine ⟨isCert, in0, cert, R, hdag, rfl, hsortLt, hhm.elim, ?_⟩
  frecipe symdt_sym_bounds hmPh hdag hhm symB locNP hsymB hlocNP
  fguard_split hopEq _
  · fguard_ok herr0 => harEq
    fguard_ok herr0 => hdsp
    fsteps_straight; refine ld_a0 nr hmNode ?_; fguard_ok herr0 => ha0B
    have ha0Lt : nr.a0.toNat < rawSymBound isCert in0 cert := hsymB ▸ ha0B
    fsteps_straight; refine ld_a1 nr hmNode ?_; fguard_ok herr0 => ha1Lt
    have hsymP := rawDagSymMode_props hdag hSymsP hSymsC ha0Lt; dsimp only at hsymP
    obtain ⟨Rsym, hmSymAll⟩ := rawDag_focus_sym hdag ha0Lt hhm.elim
    have hmSym : (bytes (rawSymAddr in0Ptr certPtr in0 cert nr.a0.toNat)
        (rawSymRec in0 cert nr.a0.toNat).toBytes ⋆
        (bytes in0Ptr (probHdrAt in0).toBytes ⋆ Rsym)) m' :=
      pred_cast (sep_comm_l _ _ _) (pred_cast (sep_assoc _ _ _) hmSymAll)
    refine wp_join_state (ts := [i64]) (fun sa : BitVec 64 => (sa, ()))
      (fun sa m'' => m'' = m' ∧ sa = rawSymAddr in0Ptr certPtr in0 cert nr.a0.toNat)
      (fun _ sa m'' ⟨hm'', hsa⟩ => by
        subst hm''; subst hsa; let yr := rawSymRec in0 cert nr.a0.toNat
        fsteps_straight; refine ld_yka yr hmSym ?_; fguard_ok herr0 => hctor
        fsteps_straight; refine ld_pns hmPh (ld_yret yr hmSym ?_)
        fsteps_straight; apply wp_call_of_spec; dsimp only [vals, Arg.val, lift2]; apply hSortPk
        refine ⟨isCert, in0, cert, R, hdag, rfl, hsymP.2.2.2.2.1, hhm.elim, ?_⟩
        fguard_ok herr0 => hdtTag
        refine wp_join_state (ts := [i64]) (fun r : BitVec 64 => (r, ()))
          (fun r m3 => m3 = m'' ∧ Q (r, ()) m'')
          (fun _ r m3 ⟨hm3, hq⟩ => by subst hm3; fsteps_straight; exact hq)
          (fun JT hJT => by
            fsteps_straight; refine ld_a1 nr hmNode ?_
            fsteps_straight; apply wp_call_of_spec; dsimp only [vals, Arg.val, lift2]; apply hNodeSp
            refine ⟨isCert, in0, cert, R, hdag, Nat.lt_trans ha1Lt hselfLt,
              (hprev _ ha1Lt).1, hhm.elim, ?_⟩
            fguard_split hspEq _
            · fsteps_straight
              exact hJT 1#64 m'' ⟨rfl, hQ 1#64 (Or.inr rfl) fun _ =>
                Or.inl ⟨hopEq, harEq, hdsp, ha0Lt, ha1Lt, hctor, hdtTag, hspEq⟩⟩
            · fsteps_straight; exact hJT 0#64 m'' ⟨rfl, herr0⟩))
      (fun JS hJS => by frecipe symdt_sym_addr_a0 nr hmNode hmPh hdag hhm hsymP hJS)
  · -- Pool-based branches (`DT_UPDATER`, `FORALL`, `EXISTS`)
    fsteps_straight; apply wp_call_of_spec; dsimp only [vals, Arg.val, lift2]; apply hPoolBase
    refine ⟨isCert, in0, cert, R, hdag, fun h => bne_iff_ne.mpr h, hhm.elim, ?_⟩
    fguard_split hopEq _
    · fguard_ok herr0 => harEq
      fsteps_straight; refine ld_a1 nr hmNode ?_; fguard_ok herr0 => ha1Eq
      fsteps_straight; refine ld_a0 nr hmNode ?_
      have ha0p3 : (BitVec.setWidth 64 nr.a0 + (3 : Val i64)).toNat = nr.a0.toNat + 3 :=
        cpc_bv64_sw_add_c_toNat nr.a0 (by decide)
      fguard_ok herr0 => hpbB
      have ha03Le : nr.a0.toNat + 3 ≤ (rawLocalPoolLit (isCertW != 0#32) in0 cert).2.2.1 := by
        rw [bv32_setWidth64_toNat] at hpbB; exact hlocNP ▸ ha0p3 ▸ hpbB
      have ha0p1 : (BitVec.setWidth 64 nr.a0 + (1 : Val i64)).toNat = nr.a0.toNat + 1 :=
        cpc_bv64_sw_add_c_toNat nr.a0 (by decide)
      have ha0p2 : (BitVec.setWidth 64 nr.a0 + (2 : Val i64)).toNat = nr.a0.toNat + 2 :=
        cpc_bv64_sw_add_c_toNat nr.a0 (by decide)
      obtain ⟨Rbuf, hmBuf⟩ := hlpB.2.2.2.2.2.2 hhm.elim
      fsteps_straight; refine ld_a0 nr hmNode ?_
      fsteps_straight; apply wp_call_of_spec; dsimp only [vals, Arg.val, lift2]; apply hRd32
      refine ⟨if isCert then certPtr else in0Ptr, (rawLocalPoolLit isCert in0 cert).1,
        (rawLocalPoolLit isCert in0 cert).2.1 / 4, Rbuf, hlpB.2.2.1, hlpB.1,
        by rw [bv32_setWidth64_toNat]; dsimp only [isCert]; have := hlpB.2.2.2.1; omega, hmBuf, ?_⟩
      fsteps_straight; refine ld_a0 nr hmNode ?_
      fsteps_straight; apply wp_call_of_spec; dsimp only [vals, Arg.val, lift2]; apply hRd32
      refine ⟨if isCert then certPtr else in0Ptr, (rawLocalPoolLit isCert in0 cert).1,
        (rawLocalPoolLit isCert in0 cert).2.1 / 4, Rbuf, hlpB.2.2.1, hlpB.1,
        by rw [ha0p1]; dsimp only [isCert]; have := hlpB.2.2.2.1; omega, hmBuf, ?_⟩
      fsteps_straight; refine ld_a0 nr hmNode ?_
      fsteps_straight; apply wp_call_of_spec; dsimp only [vals, Arg.val, lift2]; apply hRd32
      refine ⟨if isCert then certPtr else in0Ptr, (rawLocalPoolLit isCert in0 cert).1,
        (rawLocalPoolLit isCert in0 cert).2.1 / 4, Rbuf, hlpB.2.2.1, hlpB.1,
        by rw [ha0p2]; dsimp only [isCert]; have := hlpB.2.2.2.1; omega, hmBuf, ?_⟩
      rw [bv32_setWidth64_toNat, ha0p1, ha0p2]
      let selSym := u32AtBytes (rawLocalPoolLit isCert in0 cert).1
        ((rawLocalPoolLit isCert in0 cert).2.1 / 4 + nr.a0.toNat)
      let scrut := u32AtBytes (rawLocalPoolLit isCert in0 cert).1
        ((rawLocalPoolLit isCert in0 cert).2.1 / 4 + (nr.a0.toNat + 1))
      let newVal := u32AtBytes (rawLocalPoolLit isCert in0 cert).1
        ((rawLocalPoolLit isCert in0 cert).2.1 / 4 + (nr.a0.toNat + 2))
      have hselMod : (BitVec.ofNat 32 selSym).toNat = selSym := bv32_ofNat_u32_toNat _ _
      have hscrMod : (BitVec.ofNat 32 scrut).toNat = scrut := bv32_ofNat_u32_toNat _ _
      have hnvMod : (BitVec.ofNat 32 newVal).toNat = newVal := bv32_ofNat_u32_toNat _ _
      fguard_ok herr0 => hsB
      have hselLt : selSym < rawSymBound isCert in0 cert := hselMod ▸ hsymB ▸ hsB
      fguard_ok herr0 => hscB
      have hscrLt : scrut < selfId.toNat := hscrMod ▸ hscB
      fguard_ok herr0 => hnvB
      have hnvLt : newVal < selfId.toNat := hnvMod ▸ hnvB
      have hsymP := rawDagSymMode_props hdag hSymsP hSymsC hselLt
      dsimp only at hsymP
      let symIsC := decide ((probHdrAt in0).toWire.nSyms.toNat ≤ selSym)
      obtain ⟨Rsym, hmSymAll⟩ := rawDag_focus_sym hdag hselLt hhm.elim
      have hmSym : (bytes (rawSymAddr in0Ptr certPtr in0 cert selSym)
          (rawSymRec in0 cert selSym).toBytes ⋆
          (bytes in0Ptr (probHdrAt in0).toBytes ⋆ Rsym)) m' :=
        pred_cast (sep_comm_l _ _ _) (pred_cast (sep_assoc _ _ _) hmSymAll)
      fsteps_straight
      refine wp_join_state (ts := [i64, i64]) (fun p : BitVec 64 × BitVec 64 => (p.1, p.2, ()))
        (fun p m'' => m'' = m' ∧ p.1 = rawSymAddr in0Ptr certPtr in0 cert selSym ∧
          p.2 = rawLocalPoolBase symIsC in0Ptr certPtr in0 cert)
        (fun _ ⟨symAddr, symPB⟩ m'' ⟨hm'', hsa, hspb⟩ => by
          subst hm''; subst hsa; subst hspb
          let yr := rawSymRec in0 cert selSym
          fsteps_straight; refine ld_yka yr hmSym ?_; fguard_ok herr0 => hselK
          fsteps_straight; refine ld_yka yr hmSym ?_; fguard_ok herr0 => har1
          have har1Nat : (yr.kind_arity >>> 8).toNat = 1 := by rw [har1]; rfl
          fsteps_straight; apply wp_call_of_spec; dsimp only [vals, Arg.val, lift2]; apply hNodeSp
          refine ⟨isCert, in0, cert, R, hdag, by rw [hscrMod]; exact Nat.lt_trans hscrLt hselfLt,
            by rw [hscrMod]; exact (hprev _ hscrLt).1, hhm.elim, ?_⟩
          rw [hscrMod]
          fguard_ok herr0 => hdtTag
          fguard_ok herr0 => hdspEq
          fsteps_straight; refine ld_yoff yr hmSym ?_
          obtain ⟨RsBuf, hmSBuf, hsFit⟩ :=
            sym_pool_buf_focus hdag hhm.elim hsymP.1 hsymP.2.1
          fsteps_straight; apply wp_call_of_spec; dsimp only [vals, Arg.val, lift2]; apply hRd32
          refine ⟨if symIsC then certPtr else in0Ptr, (rawSymPoolSlice in0 cert selSym).1,
            (rawSymPoolSlice in0 cert selSym).2 / 4, RsBuf, hsymP.2.2.1, hsFit,
            by rw [bv32_setWidth64_toNat]; have := hsymP.2.2.2.2.2.1; rw [har1Nat] at this; omega,
            hmSBuf, ?_⟩
          rw [bv32_setWidth64_toNat]
          let selArgSid := u32AtBytes (rawSymPoolSlice in0 cert selSym).1
            ((rawSymPoolSlice in0 cert selSym).2 / 4 + yr.arg_pool_off.toNat)
          have hsasMod : (BitVec.ofNat 32 selArgSid).toNat = selArgSid := bv32_ofNat_u32_toNat _ _
          have hsasLt : selArgSid < rawSortBound isCert in0 cert := by
            have h0 := hsymP.2.2.2.2.2.2 0 (by rw [har1Nat]; decide)
            simpa only [Nat.add_zero] using h0
          fsteps_straight; refine ld_pns hmPh ?_
          fsteps_straight; apply wp_call_of_spec; dsimp only [vals, Arg.val, lift2]; apply hSortPk
          refine ⟨isCert, in0, cert, R, hdag, rfl, by rw [hsasMod]; exact hsasLt, hhm.elim, ?_⟩
          rw [hsasMod]; fguard_ok herr0 => hsasSp
          fsteps_straight; refine ld_pns hmPh (ld_yret yr hmSym ?_)
          fsteps_straight; apply wp_call_of_spec; dsimp only [vals, Arg.val, lift2]; apply hSortPk
          refine ⟨isCert, in0, cert, R, hdag, rfl, hsymP.2.2.2.2.1, hhm.elim, ?_⟩
          fsteps_straight; apply wp_call_of_spec; dsimp only [vals, Arg.val, lift2]; apply hNodeSp
          refine ⟨isCert, in0, cert, R, hdag, by rw [hnvMod]; exact Nat.lt_trans hnvLt hselfLt,
            by rw [hnvMod]; exact (hprev _ hnvLt).1, hhm.elim, ?_⟩
          rw [hnvMod]; fguard_ok herr0 => hretSp
          fsteps_straight; refine wp_join0_same
            ((rawSortPack in0 cert (probHdrAt in0).toWire.nSorts.toNat yr.ret_sort.toNat >>> 32) =
                4#64 →
              yr.ret_sort.toNat = (rawNodeRec in0 cert newVal).sort_id.toNat)
            (fun _ harrEq => by
              fsteps_straight
              exact hQ 1#64 (Or.inr rfl) fun _ =>
                dt_updater_witness rfl hopEq harEq ha1Eq ha03Le hselLt hscrLt hnvLt
                  hselK har1 hdtTag hdspEq hsasSp ⟨hretSp, harrEq⟩)
            (fun _ hJArr => by
              fguard_split _ hne4
              · fsteps_straight; apply wp_call_of_spec; dsimp only [vals, Arg.val, lift2]
                apply hAddr
                refine ⟨isCert, in0, cert, R, hdag,
                  by rw [hnvMod]; exact Nat.lt_trans hnvLt hselfLt, hhm.elim, ?_⟩
                rw [hnvMod]
                obtain ⟨Rnv, hmNv⟩ := focus_rawNodeRec hdag (Nat.lt_trans hnvLt hselfLt) hhm.elim
                let nvr := rawNodeRec in0 cert newVal
                fsteps_straight; refine ld_yret yr hmSym (ld_sid nvr hmNv ?_)
                fguard_ok herr0 => hsidEq
                fsteps_straight; exact hJArr (fun _ => congrArg BitVec.toNat hsidEq)
              · fsteps_straight; exact hJArr (fun h4 => absurd h4 hne4)))
        (fun JS hJS => by
          frecipe symdt_sym_addr_pb selSym hselMod symIsC hmPh hdag hhm hsymP hPoolBase hJS)
    · -- Branch 3: `op == CPC_OP_FORALL (0x00A0) || op == CPC_OP_EXISTS (0x00A1)`
      fsteps_straight; refine wp_join0_same ((nr.op_ar &&& 0xFFFF#32) = 0x00A0#32 ∨
        (nr.op_ar &&& 0xFFFF#32) = 0x00A1#32)
        (fun _ hop => by
          fguard_ok herr0 => harEq
          fsteps_straight; refine ld_a1 nr hmNode ?_; fguard_ok herr0 => ha1Ge2
          fsteps_straight; refine ld_a0 nr hmNode (ld_a1 nr hmNode ?_)
          have ha01Add := cpc_bv64_sw_add_toNat nr.a0 nr.a1
          fguard_ok herr0 => hpbB
          have ha01Le : nr.a0.toNat + nr.a1.toNat ≤
              (rawLocalPoolLit (isCertW != 0#32) in0 cert).2.2.1 := by
            rw [bv32_setWidth64_toNat] at hpbB; exact hlocNP ▸ ha01Add ▸ hpbB
          fguard_ok herr0 => hdsp
          obtain ⟨Rbuf, hmBuf⟩ := hlpB.2.2.2.2.2.2 hhm.elim
          fsteps_straight; refine ld_a0 nr hmNode (ld_a1 nr hmNode ?_)
          fsteps_straight; apply wp_call_of_spec; dsimp only [vals, Arg.val, lift2]; apply hPoolLt
          refine ⟨if isCert then certPtr else in0Ptr, (rawLocalPoolLit isCert in0 cert).1,
            (rawLocalPoolLit isCert in0 cert).2.1 / 4, Rbuf, hlpB.2.2.1, hlpB.1,
            by change nr.a1.toNat ≤ 4294967295; have := nr.a1.isLt; omega,
            by dsimp only [isCert]; have := hlpB.2.2.2.1; omega, hmBuf, fun rp hrp01 hrp1 => ?_⟩
          fguard_ok herr0 => hrpNe
          have hplt : RawPoolLt (rawLocalPoolLit isCert in0 cert).1
              ((rawLocalPoolLit isCert in0 cert).2.1 / 4 + nr.a0.toNat) nr.a1.toNat selfId.toNat :=
            hrp1 (hrp01.resolve_left hrpNe)
          fsteps_straight; refine ld_a1 nr hmNode ?_
          have hnvNat : (nr.a1 - (1 : Val i32)).toNat = nr.a1.toNat - 1 :=
            BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by change 1 ≤ nr.a1.toNat; omega))
          fsteps_straight; refine wp_loop_inv_same (ts := [i32])
            (fun (j, ()) => j.toNat ≤ (nr.a1 - (1 : Val i32)).toNat ∧
              ∀ k < j.toNat, RawIsVarSymNode in0 cert
                (u32AtBytes (rawLocalPoolLit isCert in0 cert).1
                  ((rawLocalPoolLit isCert in0 cert).2.1 / 4 + nr.a0.toNat + k)))
            (fun (j, ()) => (nr.a1 - (1 : Val i32)).toNat - j.toNat)
            (fun _ hJ0 => by
              fsteps_straight
              exact hJ0 (0#32, ()) ⟨Nat.zero_le _, fun k hk => absurd hk (Nat.not_lt_zero k)⟩)
            (fun _ (j, ()) ⟨hjLe, hvars⟩ ih => ?_)
          fguard_split hjLt hjGe
          · have hjLt : j.toNat < (nr.a1 - (1 : Val i32)).toNat := hjLt
            have ha0jAdd := cpc_bv64_sw_add_toNat nr.a0 j
            fsteps_straight; refine ld_a0 nr hmNode ?_
            fsteps_straight; apply wp_call_of_spec; dsimp only [vals, Arg.val, lift2]; apply hRd32
            refine ⟨if isCert then certPtr else in0Ptr, (rawLocalPoolLit isCert in0 cert).1,
              (rawLocalPoolLit isCert in0 cert).2.1 / 4, Rbuf, hlpB.2.2.1, hlpB.1,
              by rw [ha0jAdd]; dsimp only [isCert]; have := hlpB.2.2.2.1; omega, hmBuf, ?_⟩
            rw [ha0jAdd]
            let vid := u32AtBytes (rawLocalPoolLit isCert in0 cert).1
              ((rawLocalPoolLit isCert in0 cert).2.1 / 4 + (nr.a0.toNat + j.toNat))
            have hvidMod : (BitVec.ofNat 32 vid).toNat = vid := bv32_ofNat_u32_toNat _ _
            have hvidLtSelf : vid < selfId.toNat := by
              have h1 := hplt j.toNat (by omega); simpa only [vid, Nat.add_assoc] using h1
            fsteps_straight; apply wp_call_of_spec; dsimp only [vals, Arg.val, lift2]; apply hIsVar
            refine ⟨mode, isCert, in0, cert, R, hdagm,
              by rw [hvidMod]; exact Nat.lt_trans hvidLtSelf hselfLt,
              by rw [hvidMod]; exact (hprev _ hvidLtSelf).2, hhm.elim, fun rv hrv01 hrv1 => ?_⟩
            fguard_ok herr0 => hrvNe
            have hvarJ : RawIsVarSymNode in0 cert vid := hvidMod ▸ hrv1 (hrv01.resolve_left hrvNe)
            have hj1 : (j + 1#32).toNat = j.toNat + 1 := by
              have := nr.a1.isLt
              rw [BitVec.toNat_add, show (1#32 : BitVec 32).toNat = 1 from rfl,
                Nat.mod_eq_of_lt (by omega)]
            fsteps_straight
            refine ih (j + 1#32, ()) (by dsimp only; rw [hj1]; omega) ⟨by rw [hj1]; omega,
              fun k hk => ?_⟩
            rw [hj1] at hk
            by_cases hkj : k = j.toNat
            · subst hkj; simpa only [vid, Nat.add_assoc] using hvarJ
            · exact hvars k (by omega)
          · have hjGe : (nr.a1 - (1 : Val i32)).toNat ≤ j.toNat := hjGe
            have hjEq : j.toNat = nr.a1.toNat - 1 := by omega
            have ha0nvAdd : (BitVec.setWidth 64 nr.a0 +
              BitVec.setWidth 64 (nr.a1 - (1 : Val i32))).toNat =
                nr.a0.toNat + (nr.a1.toNat - 1) := by
              rw [cpc_bv64_sw_add_toNat, hnvNat]
            fsteps_straight; refine ld_a0 nr hmNode ?_
            fsteps_straight; apply wp_call_of_spec; dsimp only [vals, Arg.val, lift2]; apply hRd32
            refine ⟨if isCert then certPtr else in0Ptr, (rawLocalPoolLit isCert in0 cert).1,
              (rawLocalPoolLit isCert in0 cert).2.1 / 4, Rbuf, hlpB.2.2.1, hlpB.1,
              by rw [ha0nvAdd]; dsimp only [isCert]; have := hlpB.2.2.2.1; omega, hmBuf, ?_⟩
            rw [ha0nvAdd]
            let body := u32AtBytes (rawLocalPoolLit isCert in0 cert).1
              ((rawLocalPoolLit isCert in0 cert).2.1 / 4 + (nr.a0.toNat + (nr.a1.toNat - 1)))
            have hbodyMod : (BitVec.ofNat 32 body).toNat = body := bv32_ofNat_u32_toNat _ _
            have hbodyLtSelf : body < selfId.toNat := by
              have h1 := hplt (nr.a1.toNat - 1) (by omega)
              simpa only [body, Nat.add_assoc] using h1
            refine wp_join_state (ts := [i64]) (fun r : BitVec 64 => (r, ()))
              (fun r m'' => m'' = m' ∧ Q (r, ()) m')
              (fun _ r m'' ⟨hm'', hq⟩ => by subst hm''; fsteps_straight; exact hq)
              (fun JT hJT => by
                fsteps_straight; apply wp_call_of_spec; dsimp only [vals, Arg.val, lift2]
                apply hNodeSp
                refine ⟨isCert, in0, cert, R, hdag,
                  by rw [hbodyMod]; exact Nat.lt_trans hbodyLtSelf hselfLt,
                  by rw [hbodyMod]; exact (hprev _ hbodyLtSelf).1, hhm.elim, ?_⟩
                rw [hbodyMod]
                fguard_split hbodyBool _
                · fsteps_straight
                  exact hJT 1#64 m' ⟨rfl, hQ 1#64 (Or.inr rfl) (fun _ => by
                    dsimp only [RawNodeDtQuantOk]
                    have hbodyEq : u32AtBytes (rawLocalPoolLit (isCertW != 0#32) in0 cert).1
                        ((rawLocalPoolLit (isCertW != 0#32) in0 cert).2.1 / 4 + nr.a0.toNat +
                          (nr.a1.toNat - 1)) = body := by
                      simp only [body, isCert, Nat.add_assoc]
                    exact Or.inr (Or.inr ⟨hop, harEq, ha1Ge2, ha01Le, hdsp, hplt,
                      fun k hk => hvars k (by dsimp only [nr] at hjEq; omega),
                      by rw [hbodyEq]; exact hbodyBool⟩))⟩
                · fsteps_straight; exact hJT 0#64 m' ⟨rfl, herr0⟩))
        (fun _ hJQ => by
          fguard_split hA0 => exact hJQ (Or.inl hA0)
          fguard_split hA1 => exact hJQ (Or.inr hA1)
          fsteps_straight; exact herr0)

/-! ## 3. `cpc_check_node_sym_mode` WP Proof -/

public theorem cpc_check_node_sym_mode_wp (Γ : Env)
    (hAddr : Γ.Has "cpc_node_addr" cpcNodeAddrSpec)
    (hSortPk : Γ.Has "cpc_sort_pack" cpcSortPackSpec)
    (hPoolBase : Γ.Has "cpc_local_pool_base" cpcLocalPoolBaseSpec)
    (hRd32 : Γ.Has "cpc_rd_u32" cpcRdU32Spec)
    (hPoolLt : Γ.Has "cpc_check_pool_lt" cpcCheckPoolLtSpec)
    (hAppArgs : Γ.Has "cpc_check_sym_app_args" cpcCheckSymAppArgsSpec) :
    ∀ xs m Q X, cpcCheckNodeSymModeSpec xs m Q X →
      Func.wp Γ cpc_check_node_sym_mode_body xs m Q X := by
  rintro ⟨in0Ptr, certPtr, isCertW, selfId, mode, ⟨⟩⟩ m Q X
    ⟨in0, cert, R, hdagm, hSymsP, hSymsC, hselfLt, hsortLt, hprev, hm, hQ⟩
  let isCert : Bool := isCertW != 0#32
  have herr0 : Q (0#64, ()) m := hQ 0#64 (Or.inl rfl) (fun h => absurd h (by decide))
  have hdag := hdagm.1; let nr := rawNodeRec in0 cert selfId.toNat
  have hlpB := rawLocalPoolLit_bounds_proj hdag; dsimp only at hlpB
  have hhm : CtxBox ((cpcBufs isCert in0Ptr in0 certPtr cert ⋆ R) m) := hm; clear hm
  unfold Func.wp cpc_check_node_sym_mode_body
  fsteps_straight; apply wp_call_of_spec; dsimp only [vals, Arg.val, lift2]; apply hAddr
  refine ⟨isCert, in0, cert, R, hdag, hselfLt, hhm.elim, ?_⟩
  obtain ⟨Rboth, hmBoth⟩ := focus_probHdr_and_rawNodeRec hdag hselfLt hhm.elim
  have hmPh : (bytes in0Ptr (probHdrAt in0).toBytes ⋆
      (bytes (rawNodeAddr in0Ptr certPtr in0 cert selfId.toNat) nr.toBytes ⋆ Rboth)) m :=
    pred_cast (sep_assoc _ _ _) hmBoth
  have hmNode : (bytes (rawNodeAddr in0Ptr certPtr in0 cert selfId.toNat) nr.toBytes ⋆
      (bytes in0Ptr (probHdrAt in0).toBytes ⋆ Rboth)) m := pred_cast (sep_comm_l _ _ _) hmPh
  fsteps_straight; refine ld_opar nr hmNode (ld_opar nr hmNode ?_); fsteps_straight
  refine ld_pns hmPh (ld_sid nr hmNode ?_)
  fsteps_straight; apply wp_call_of_spec; dsimp only [vals, Arg.val, lift2]; apply hSortPk
  refine ⟨isCert, in0, cert, R, hdag, rfl, hsortLt, hhm.elim, ?_⟩
  frecipe symdt_sym_bounds hmPh hdag hhm symB locNP hsymB hlocNP
  fguard_split har5 harNe5
  · fguard_ok herr0 => hop0
    fsteps_straight; refine ld_a1 nr hmNode ?_; fguard_ok herr0 => ha1_0
    fsteps_straight; refine ld_a0 nr hmNode ?_; fguard_ok herr0 => ha0B
    have ha0Lt : nr.a0.toNat < rawSymBound isCert in0 cert := hsymB ▸ ha0B
    have hsymP := rawDagSymMode_props hdag hSymsP hSymsC ha0Lt
    dsimp only at hsymP
    obtain ⟨Rsym, hmSymAll⟩ := rawDag_focus_sym hdag ha0Lt hhm.elim
    have hmSym : (bytes (rawSymAddr in0Ptr certPtr in0 cert nr.a0.toNat)
        (rawSymRec in0 cert nr.a0.toNat).toBytes ⋆
        (bytes in0Ptr (probHdrAt in0).toBytes ⋆ Rsym)) m' :=
      pred_cast (sep_comm_l _ _ _) (pred_cast (sep_assoc _ _ _) hmSymAll)
    refine wp_join_state (ts := [i64]) (fun sa : BitVec 64 => (sa, ()))
      (fun sa m'' => m'' = m' ∧ sa = rawSymAddr in0Ptr certPtr in0 cert nr.a0.toNat)
      (fun _ sa m'' ⟨hm'', hsa⟩ => by
        subst hm''; subst hsa
        let yr := rawSymRec in0 cert nr.a0.toNat
        fsteps_straight; refine ld_yka yr hmSym (ld_yka yr hmSym ?_); fguard_ok herr0 => har0
        fsteps_straight
        refine wp_join0_same ((yr.kind_arity &&& 0xFF#32) = 1#32 → yr.ret_sort = nr.sort_id)
          (fun _ hvarSort => by
            fsteps_straight; refine ld_pns hmPh (ld_yret yr hmSym ?_)
            fsteps_straight; apply wp_call_of_spec; dsimp only [vals, Arg.val, lift2]; apply hSortPk
            refine ⟨isCert, in0, cert, R, hdag, rfl, hsymP.2.2.2.2.1, hhm.elim, ?_⟩
            fguard_ok herr0 => hspEq
            fguard_split _ hne4B
            · fsteps_straight; refine ld_yret yr hmSym (ld_sid nr hmNode ?_)
              fguard_ok herr0 => hsidEq
              fsteps_straight
              exact hQ 1#64 (Or.inr rfl) (fun _ =>
                Or.inl ⟨har5, hop0, ha1_0, ha0Lt, har0, hvarSort,
                  rawSortMatchMode_of_exact ⟨hspEq, fun _ => congrArg BitVec.toNat hsidEq⟩⟩)
            · have hne4 : (rawSortPack in0 cert (probHdrAt in0).toWire.nSorts.toNat
                  yr.ret_sort.toNat >>> 32) ≠ 4#64 := by
                show (rawSortPack in0 cert (probHdrAt in0).n_sorts.toNat yr.ret_sort.toNat >>> 32)
                  ≠ 4#64
                rwa [hspEq]
              fsteps_straight
              exact hQ 1#64 (Or.inr rfl) (fun _ =>
                Or.inl ⟨har5, hop0, ha1_0, ha0Lt, har0, hvarSort,
                  rawSortMatchMode_of_exact ⟨hspEq, fun h4 => absurd h4 hne4⟩⟩))
          (fun _ hJV => by
            fguard_split _ hne
            · fsteps_straight; refine ld_yret yr hmSym (ld_sid nr hmNode ?_)
              fguard_ok herr0 => heq; fsteps_straight; exact hJV (fun _ => heq)
            · fsteps_straight; exact hJV (fun h => absurd h hne)))
      (fun JS hJS => by frecipe symdt_sym_addr_a0 nr hmNode hmPh hdag hhm hsymP hJS)
  · -- Branch 2: `ar != 5` (`CPC_OP_SYM_APP`)
    fsteps_straight; apply wp_call_of_spec; dsimp only [vals, Arg.val, lift2]; apply hPoolBase
    refine ⟨isCert, in0, cert, R, hdag, fun h => bne_iff_ne.mpr h, hhm.elim, ?_⟩
    fguard_ok herr0 => hop1
    fsteps_straight; refine ld_a1 nr hmNode ?_; fguard_ok herr0 => ha1Ge2
    fsteps_straight; refine ld_a0 nr hmNode (ld_a1 nr hmNode ?_)
    have ha01Add := cpc_bv64_sw_add_toNat nr.a0 nr.a1
    fguard_ok herr0 => hpbB
    have ha01Le : nr.a0.toNat + nr.a1.toNat ≤ (rawLocalPoolLit (isCertW != 0#32) in0 cert).2.2.1 :=
      by rw [bv32_setWidth64_toNat] at hpbB; exact hlocNP ▸ ha01Add ▸ hpbB
    obtain ⟨Rbuf, hmBuf⟩ := hlpB.2.2.2.2.2.2 hhm.elim
    fsteps_straight; refine ld_a0 nr hmNode ?_
    fsteps_straight; apply wp_call_of_spec; dsimp only [vals, Arg.val, lift2]; apply hRd32
    refine ⟨if isCert then certPtr else in0Ptr, (rawLocalPoolLit isCert in0 cert).1,
      (rawLocalPoolLit isCert in0 cert).2.1 / 4, Rbuf, hlpB.2.2.1, hlpB.1,
      by rw [bv32_setWidth64_toNat]; dsimp only [isCert]; have := hlpB.2.2.2.1; omega, hmBuf, ?_⟩
    rw [bv32_setWidth64_toNat]
    let symId := u32AtBytes (rawLocalPoolLit isCert in0 cert).1
      ((rawLocalPoolLit isCert in0 cert).2.1 / 4 + nr.a0.toNat)
    have hsymMod : (BitVec.ofNat 32 symId).toNat = symId := bv32_ofNat_u32_toNat _ _
    fguard_ok herr0 => hsB
    have hsymLt : symId < rawSymBound isCert in0 cert := hsymMod ▸ hsymB ▸ hsB
    have hsymP := rawDagSymMode_props hdag hSymsP hSymsC hsymLt
    dsimp only at hsymP
    let symIsC := decide ((probHdrAt in0).toWire.nSyms.toNat ≤ symId)
    obtain ⟨Rsym, hmSymAll⟩ := rawDag_focus_sym hdag hsymLt hhm.elim
    have hmSym : (bytes (rawSymAddr in0Ptr certPtr in0 cert symId)
        (rawSymRec in0 cert symId).toBytes ⋆
        (bytes in0Ptr (probHdrAt in0).toBytes ⋆ Rsym)) m' :=
      pred_cast (sep_comm_l _ _ _) (pred_cast (sep_assoc _ _ _) hmSymAll)
    fsteps_straight
    refine wp_join_state (ts := [i64, i64]) (fun p : BitVec 64 × BitVec 64 => (p.1, p.2, ()))
      (fun p m'' => m'' = m' ∧ p.1 = rawSymAddr in0Ptr certPtr in0 cert symId ∧
        p.2 = rawLocalPoolBase symIsC in0Ptr certPtr in0 cert)
      (fun _ ⟨symAddr, symPB⟩ m'' ⟨hm'', hsa, hspb⟩ => by
        subst hm''; subst hsa; subst hspb
        let yr := rawSymRec in0 cert symId
        fsteps_straight; refine ld_yka yr hmSym ?_; fsteps_straight
        refine wp_join0_same ((yr.kind_arity &&& 0xFF#32) = 0#32 ∨
            (modeAllowDtQuant mode = true ∧
              ((yr.kind_arity &&& 0xFF#32) = 2#32 ∨ (yr.kind_arity &&& 0xFF#32) = 3#32)))
          (fun _ hskOk => by
            fsteps_straight; refine ld_a1 nr hmNode (ld_yka yr hmSym ?_); fguard_ok herr0 => harEqBv
            have hargMod : (nr.a1 - (1 : Val i32)).toNat = nr.a1.toNat - 1 :=
              BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by change 1 ≤ nr.a1.toNat; omega))
            have harEq : (yr.kind_arity >>> 8).toNat = nr.a1.toNat - 1 := by
              change (yr.kind_arity >>> 8) = nr.a1 - (1 : Val i32) at harEqBv
              rw [harEqBv, hargMod]
            fsteps_straight; refine ld_pns hmPh (ld_yret yr hmSym ?_)
            fsteps_straight; apply wp_call_of_spec; dsimp only [vals, Arg.val, lift2]; apply hSortPk
            refine ⟨isCert, in0, cert, R, hdag, rfl, hsymP.2.2.2.2.1, hhm.elim, ?_⟩
            fguard_ok herr0 => hretSp
            fsteps_straight; refine wp_join0_same
              ((rawSortPack in0 cert (probHdrAt in0).toWire.nSorts.toNat yr.ret_sort.toNat >>>
                  32) = 4#64 → yr.ret_sort.toNat = nr.sort_id.toNat)
              (fun _ hretArr => by
                have hlocNP32 := locNP.isLt
                have ha0p1_32 : (nr.a0 + (1 : Val i32)).toNat = nr.a0.toNat + 1 := by
                  change (nr.a0 + 1#32).toNat = nr.a0.toNat + 1
                  dsimp only [isCert] at hlocNP
                  rw [BitVec.toNat_add, show (1#32 : BitVec 32).toNat = 1 from rfl,
                    Nat.mod_eq_of_lt (by omega)]
                fsteps_straight; refine ld_a0 nr hmNode ?_
                fsteps_straight; apply wp_call_of_spec; dsimp only [vals, Arg.val, lift2]
                apply hPoolLt
                refine ⟨if isCert then certPtr else in0Ptr, (rawLocalPoolLit isCert in0 cert).1,
                  (rawLocalPoolLit isCert in0 cert).2.1 / 4, Rbuf, hlpB.2.2.1, hlpB.1,
                  by rw [hargMod]; change nr.a1.toNat - 1 ≤ 4294967295; omega,
                  by rw [ha0p1_32, hargMod]; dsimp only [isCert]; have :=
                    hlpB.2.2.2.1; omega, hmBuf, fun rp hrp01 hrp1 => ?_⟩
                fguard_ok herr0 => hrpNe
                have hplt : RawPoolLt (rawLocalPoolLit isCert in0 cert).1
                    ((rawLocalPoolLit isCert in0 cert).2.1 / 4 + nr.a0.toNat + 1)
                    (nr.a1.toNat - 1) selfId.toNat := by
                  have h1 := hrp1 (hrp01.resolve_left hrpNe)
                  rw [ha0p1_32, hargMod] at h1; simpa only [Nat.add_assoc] using h1
                fsteps_straight; refine ld_a0 nr hmNode (ld_yoff yr hmSym ?_)
                have hptrs := sym_app_ptrs_eq' (a0 := nr.a0) (argOff := yr.arg_pool_off)
                  hlpB.2.2.1 hsymP.2.2.1
                fsteps_straight; apply wp_call_of_spec; dsimp only [vals, Arg.val, lift2]
                apply hAppArgs
                have ht1 : (rawLocalPoolLit isCert in0 cert).1 =
                    (if isCert then cert else in0) := by cases isCert <;> rfl
                refine ⟨isCert, symIsC, in0, cert,
                  (rawLocalPoolLit isCert in0 cert).2.1 / 4 + nr.a0.toNat + 1,
                  (rawSymPoolSlice in0 cert symId).2 / 4 + yr.arg_pool_off.toNat, R,
                  hdag, hsymP.1, hptrs.1, hptrs.2,
                  by rw [hargMod]; change nr.a1.toNat - 1 < 4294967295; omega,
                  by rw [← ht1, hargMod]; dsimp only [isCert]; have := hlpB.2.2.2.1; omega,
                  by rw [← hsymP.2.1, hargMod, ← harEq]; exact hsymP.2.2.2.2.2.1,
                  fun j hj => ?_, hhm.elim, fun r hr01 hr1 => ?_⟩
                · rw [hargMod] at hj
                  have hcidLt : u32AtBytes (if isCert then cert else in0)
                      ((rawLocalPoolLit isCert in0 cert).2.1 / 4 + nr.a0.toNat + 1 + j) <
                        selfId.toNat := by rw [← ht1]; exact hplt j hj
                  refine ⟨Nat.lt_trans hcidLt hselfLt, hprev _ hcidLt, ?_⟩
                  rw [← hsymP.2.1]; dsimp only [yr] at harEq; exact hsymP.2.2.2.2.2.2 j (by omega)
                · fguard_ok herr0 => hrAppNe
                  have hspArgs := hr1 (hr01.resolve_left hrAppNe)
                  obtain ⟨RsBuf, hmSBuf, hsFit⟩ :=
                    sym_pool_buf_focus hdag hhm.elim hsymP.1 hsymP.2.1
                  fsteps_straight; refine wp_loop_inv_same (ts := [i32])
                    (fun (j, ()) => j.toNat ≤ (nr.a1 - (1 : Val i32)).toNat ∧
                      ∀ k < j.toNat,
                        let cid := u32AtBytes (rawLocalPoolLit isCert in0 cert).1
                          ((rawLocalPoolLit isCert in0 cert).2.1 / 4 + nr.a0.toNat + 1 + k)
                        let domSid := u32AtBytes (rawSymPoolSlice in0 cert symId).1
                          ((rawSymPoolSlice in0 cert symId).2 / 4 + yr.arg_pool_off.toNat + k)
                        (rawSortPack in0 cert (probHdrAt in0).toWire.nSorts.toNat domSid >>>
                            32) = 4#64 →
                          (rawNodeRec in0 cert cid).sort_id.toNat = domSid)
                    (fun (j, ()) => (nr.a1 - (1 : Val i32)).toNat - j.toNat)
                    (fun _ hJ0 => by
                      fsteps_straight
                      exact hJ0 (0#32, ())
                        ⟨Nat.zero_le _, fun k hk => absurd hk (Nat.not_lt_zero k)⟩)
                    (fun _ (j, ()) ⟨hjLe, harrPre⟩ ih => ?_)
                  fguard_split hjLt hjGe
                  · have hjLtArg : j.toNat < nr.a1.toNat - 1 := by rwa [← hargMod]
                    fsteps_straight; refine ld_yoff yr hmSym ?_
                    have hsOffJ := cpc_bv64_sw_add_toNat yr.arg_pool_off j
                    fsteps_straight; apply wp_call_of_spec; dsimp only [vals, Arg.val, lift2]
                    apply hRd32
                    refine ⟨if symIsC then certPtr else in0Ptr, (rawSymPoolSlice in0 cert symId).1,
                      (rawSymPoolSlice in0 cert symId).2 / 4, RsBuf, hsymP.2.2.1, hsFit,
                      by rw [hsOffJ]; have := hsymP.2.2.2.2.2.1; dsimp only [yr] at harEq ⊢; omega,
                      hmSBuf, ?_⟩
                    rw [hsOffJ, ← Nat.add_assoc]
                    let domSid := u32AtBytes (rawSymPoolSlice in0 cert symId).1
                      ((rawSymPoolSlice in0 cert symId).2 / 4 + yr.arg_pool_off.toNat + j.toNat)
                    have hdomMod : (BitVec.ofNat 32 domSid).toNat = domSid :=
                      bv32_ofNat_u32_toNat _ _
                    have hdomLt : domSid < rawSortBound isCert in0 cert := by
                      dsimp only [yr] at harEq
                      simpa only [domSid, Nat.add_assoc] using hsymP.2.2.2.2.2.2 j.toNat (by omega)
                    fsteps_straight; refine ld_pns hmPh ?_
                    fsteps_straight; apply wp_call_of_spec; dsimp only [vals, Arg.val, lift2]
                    apply hSortPk
                    refine ⟨isCert, in0, cert, R, hdag, rfl, by rw [hdomMod]; exact hdomLt,
                      hhm.elim, ?_⟩
                    rw [hdomMod]; fsteps_straight
                    let cid := u32AtBytes (rawLocalPoolLit isCert in0 cert).1
                      ((rawLocalPoolLit isCert in0 cert).2.1 / 4 + nr.a0.toNat + 1 + j.toNat)
                    refine wp_join0_same
                      ((rawSortPack in0 cert (probHdrAt in0).toWire.nSorts.toNat domSid >>>
                          32) = 4#64 → (rawNodeRec in0 cert cid).sort_id.toNat = domSid)
                      (fun _ hjArr => by
                        have hj1 : (j + 1#32).toNat = j.toNat + 1 := by
                          have := nr.a1.isLt
                          rw [BitVec.toNat_add, show (1#32 : BitVec 32).toNat = 1 from rfl,
                            Nat.mod_eq_of_lt (by omega)]
                        fsteps_straight
                        refine ih (j + 1#32, ()) (by dsimp only; rw [hj1]; omega)
                          ⟨by rw [hj1]; omega, fun k hk => ?_⟩
                        rw [hj1] at hk
                        by_cases hkj : k = j.toNat
                        · subst hkj; exact hjArr
                        · exact harrPre k (by omega))
                      (fun _ hJDom => by
                        fguard_split _ hne4
                        · fsteps_straight; refine ld_a0 nr hmNode ?_
                          have ha0p1J :
                              (BitVec.setWidth 64 nr.a0 + (1 : Val i64) +
                                BitVec.setWidth 64 j).toNat = nr.a0.toNat + 1 + j.toNat := by
                            have ha1 := cpc_bv64_sw_add_c_toNat nr.a0 (c := 1) (by decide)
                            have := nr.a0.isLt; have := j.isLt; dsimp only [isCert] at hlocNP
                            have := locNP.isLt
                            change (BitVec.setWidth 64 nr.a0 + BitVec.ofNat 64 1 +
                              BitVec.setWidth 64 j).toNat = _
                            rw [bv64_add_toNat (by rw [ha1, bv32_setWidth64_toNat]; omega),
                              ha1, bv32_setWidth64_toNat]
                          fsteps_straight; apply wp_call_of_spec; dsimp only [vals, Arg.val, lift2]
                          apply hRd32
                          refine ⟨if isCert then certPtr else in0Ptr,
                            (rawLocalPoolLit isCert in0 cert).1,
                            (rawLocalPoolLit isCert in0 cert).2.1 / 4, Rbuf, hlpB.2.2.1, hlpB.1,
                            by rw [ha0p1J]; dsimp only [isCert]; have := hlpB.2.2.2.1; omega,
                            hmBuf, ?_⟩
                          rw [ha0p1J, ← Nat.add_assoc, ← Nat.add_assoc]
                          have hcidMod : (BitVec.ofNat 32 cid).toNat = cid :=
                            bv32_ofNat_u32_toNat _ _
                          have hcidLtSelf : cid < selfId.toNat := hplt j.toNat hjLtArg
                          fsteps_straight; apply wp_call_of_spec; dsimp only [vals, Arg.val, lift2]
                          apply hAddr
                          refine ⟨isCert, in0, cert, R, hdag,
                            by rw [hcidMod]; exact Nat.lt_trans hcidLtSelf hselfLt, hhm.elim, ?_⟩
                          rw [hcidMod]
                          obtain ⟨Rcn, hmCn⟩ :=
                            focus_rawNodeRec hdag (Nat.lt_trans hcidLtSelf hselfLt) hhm.elim
                          let cnr := rawNodeRec in0 cert cid
                          fsteps_straight; refine ld_sid cnr hmCn ?_
                          fguard_ok herr0 => hcsidBv
                          fsteps_straight
                          exact hJDom (fun _ => (congrArg BitVec.toNat hcsidBv).trans hdomMod)
                        · fsteps_straight; exact hJDom (fun h4 => absurd h4 hne4))
                  · have hjGe : (nr.a1 - (1 : Val i32)).toNat ≤ j.toNat := hjGe
                    have hjEq : j.toNat = nr.a1.toNat - 1 := by omega
                    fsteps_straight
                    refine hQ 1#64 (Or.inr rfl) fun _ =>
                      Or.inr ⟨harNe5, hop1, ha1Ge2, ha01Le, hsymLt, hskOk, harEq,
                        rawSortMatchMode_of_exact ⟨hretSp, hretArr⟩, hplt, fun k hk => ?_⟩
                    have hmatch := hspArgs k (by rw [hargMod]; exact hk)
                    rw [← ht1, ← hsymP.2.1] at hmatch
                    have harrK := harrPre k (by dsimp only [nr] at hjEq; omega)
                    exact rawSortMatchMode_of_exact ⟨hmatch, fun h4 => harrK (by rwa [← hmatch])⟩)
              (fun _ hJRet => by
                fguard_split _ hne4B
                · fsteps_straight; refine ld_yret yr hmSym (ld_sid nr hmNode ?_)
                  fguard_ok herr0 => hsidEq
                  fsteps_straight; exact hJRet (fun _ => congrArg BitVec.toNat hsidEq)
                · have hne4 : (rawSortPack in0 cert (probHdrAt in0).toWire.nSorts.toNat
                      yr.ret_sort.toNat >>> 32) ≠ 4#64 := by
                    show (rawSortPack in0 cert (probHdrAt in0).n_sorts.toNat
                      yr.ret_sort.toNat >>> 32) ≠ 4#64
                    rwa [hretSp]
                  fsteps_straight; exact hJRet (fun h4 => absurd h4 hne4)))
          (fun _ hJSK => by
            fguard_split _ h0
            · fguard_ok herr0 => hdtNe
              have hdt : modeAllowDtQuant mode = true := bne_iff_ne.mpr hdtNe
              fguard_split _ h2
              · fguard_ok herr0 => h3; fsteps_straight; exact hJSK (Or.inr ⟨hdt, Or.inr h3⟩)
              · fsteps_straight; exact hJSK (Or.inr ⟨hdt, Or.inl h2⟩)
            · fsteps_straight; exact hJSK (Or.inl h0)))
      (fun JS hJS => by
        frecipe symdt_sym_addr_pb symId hsymMod symIsC hmPh hdag hhm hsymP hPoolBase hJS)

end LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Validate
