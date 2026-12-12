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

private theorem wp_jnz_ok {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {c : Arg Val .bool} {bT bF : Expr Val Cont rs}
    (herr : wp Γ Q X bT m) (hok : c.val = false → wp Γ Q X bF m) :
    wp Γ Q X (.jnz c bT bF) m := wp_jnz_split' (fun _ => herr) hok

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

private theorem bv64_sw32_add_toNat (a b : BitVec 32) :
    (BitVec.setWidth 64 a + BitVec.setWidth 64 b).toNat = a.toNat + b.toNat := by
  have ha := a.isLt; have hb := b.isLt
  rw [bv64_add_toNat (by rw [bv32_setWidth64_toNat, bv32_setWidth64_toNat]; omega),
    bv32_setWidth64_toNat, bv32_setWidth64_toNat]

private theorem bv64_sw32_add_c_toNat (a : BitVec 32) {c : Nat} (hc : c < 2 ^ 32) :
    (BitVec.setWidth 64 a + BitVec.ofNat 64 c).toNat = a.toNat + c := by
  have ha := a.isLt
  rw [bv64_add_const_toNat (by rw [bv32_setWidth64_toNat]; omega), bv32_setWidth64_toNat]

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

private theorem r01_eq1_of_nz {r : BitVec 64} (hr01 : r = 0#64 ∨ r = 1#64)
    (hB : (Arg.var (t := .bool) ((r == 0#64), ()).fst).val = false) : r = 1#64 := by
  rcases hr01 with rfl | rfl
  · exact False.elim (by simp [Arg.val] at hB)
  · rfl

private theorem eq_of_bne_arg {w : Nat} {a b : BitVec w}
    (h : (Arg.var (t := .bool) ((a != b), ()).fst).val = false) : a = b :=
  bne_eq_false_iff_eq.mp h

private theorem eq_of_cmp_eq_arg {w : Nat} {a b : BitVec w}
    (h : (Arg.var (t := .bool) ((a == b), ()).fst).val = true) : a = b :=
  beq_iff_eq.mp h

private theorem lt_of_ule_false_arg {a b : BitVec 32}
    (h : (Arg.var (t := .bool) (b.ule a, ()).fst).val = false) : a.toNat < b.toNat :=
  bv32_ule_false h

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
  (try c0_hstraight); apply wp_call_of_spec; dsimp only [vals, Arg.val, lift2]; apply hAddr
  refine ⟨isCert, in0, cert, R, hdag, hselfLt, hhm.elim, ?_⟩
  obtain ⟨Rboth, hmBoth⟩ := focus_probHdr_and_rawNodeRec hdag hselfLt hhm.elim
  have hmPh : (bytes in0Ptr (probHdrAt in0).toBytes ⋆
      (bytes (rawNodeAddr in0Ptr certPtr in0 cert selfId.toNat) nr.toBytes ⋆ Rboth)) m := by
    framecalc using hmBoth
  have hmNode : (bytes (rawNodeAddr in0Ptr certPtr in0 cert selfId.toNat) nr.toBytes ⋆
      (bytes in0Ptr (probHdrAt in0).toBytes ⋆ Rboth)) m := by framecalc using hmBoth
  (try c0_hstraight); refine ld_opar nr hmNode (ld_opar nr hmNode ?_); (try c0_hstraight);
    refine ld_pns hmPh (ld_sid nr hmNode ?_)
  (try c0_hstraight); apply wp_call_of_spec; dsimp only [vals, Arg.val, lift2]; apply hSortPk
  refine ⟨isCert, in0, cert, R, hdag, rfl, hsortLt, hhm.elim, ?_⟩
  (try c0_hstraight); refine ld_pnsy hmPh (ld_pnp hmPh ?_)
  c0_hstraight;
    refine wp_join_state (ts := [i32, i32]) (fun p : BitVec 32 × BitVec 32 => (p.1, p.2, ()))
    (fun p m' => m' = m ∧ p.1.toNat = rawSymBound isCert in0 cert ∧
      p.2.toNat = (rawLocalPoolLit isCert in0 cert).2.2.1)
    (fun _ ⟨symB, locNP⟩ m' ⟨hm', hsymB, hlocNP⟩ => ?_) (fun JB hJB => by
      dsimp only [isCert] at hJB; refine wp_jnz_split' (fun hcB => ?_) (fun h0B => by
        have heq0 : isCertW = 0#32 := bne_eq_false_iff_eq.mp (by
            dsimp only [Arg.val] at h0B; exact h0B)
        c0_hfast_nogrp_nobound
        exact hJB (_, _) m ⟨rfl, (prob_sym_bounds_eq heq0).1, (prob_sym_bounds_eq heq0).2⟩)
      have hc : (isCertW != 0#32) = true := bne_iff_ne.mpr
        (of_decide_eq_true (by dsimp only [Arg.val, liftCmp, CmpOp.evalBits] at hcB; exact hcB))
      have hcertB := hdag.2.2; simp only [hc, ↓reduceIte] at hcertB
      have hmCh := bytes_focus_certHdr hcertB.1.1 (by have := hcertB.2.1; omega)
        (cpcBufs_cert hc hhm.elim)
      (try c0_hstraight); refine ld_pnsy hmPh (ld_cnsy hmCh (ld_cnp hmCh ?_))
      c0_hfast_nogrp_nobound
      have hb := cert_sym_bounds_eq (in0 := in0) (cert := cert) hc
        (by simpa [noneId] using hcertB.2.2.2.1)
      exact hJB (_, _) m ⟨rfl, hb.1, hb.2⟩)
  subst hm'
  c0_hstraight; refine wp_jnz_split' (fun hopB => ?_) (fun _ => ?_)
  · have hopEq : (nr.op_ar &&& 0xFFFF#32) = 0x00A3#32 := eq_of_cmp_eq_arg hopB
    c0_hstraight; refine wp_jnz_ok (by c0_hfast_nogrp_nobound; exact herr0) (fun harB => ?_)
    have harEq : (nr.op_ar >>> 16) = 2#32 := eq_of_bne_arg harB
    c0_hstraight; refine wp_jnz_ok (by c0_hfast_nogrp_nobound; exact herr0) (fun hspB => ?_)
    have hdsp : rawSortPack in0 cert (probHdrAt in0).toWire.nSorts.toNat nr.sort_id.toNat = 0#64 :=
      eq_of_bne_arg hspB
    (try c0_hstraight); refine ld_a0 nr hmNode ?_; c0_hstraight
    refine wp_jnz_ok (by c0_hfast_nogrp_nobound; exact herr0) (fun ha0B => ?_)
    have ha0Lt : nr.a0.toNat < rawSymBound isCert in0 cert := hsymB ▸ lt_of_ule_false_arg ha0B
    (try c0_hstraight); refine ld_a1 nr hmNode ?_; c0_hstraight
    refine wp_jnz_ok (by c0_hfast_nogrp_nobound; exact herr0) (fun ha1B => ?_)
    have ha1Lt : nr.a1.toNat < selfId.toNat := lt_of_ule_false_arg ha1B
    have hsymP := rawDagSymMode_props hdag hSymsP hSymsC ha0Lt; dsimp only at hsymP
    obtain ⟨Rsym, hmSymAll⟩ := rawDag_focus_sym hdag ha0Lt hhm.elim
    have hmSym : (bytes (rawSymAddr in0Ptr certPtr in0 cert nr.a0.toNat)
        (rawSymRec in0 cert nr.a0.toNat).toBytes ⋆
        (bytes in0Ptr (probHdrAt in0).toBytes ⋆ Rsym)) m' := by framecalc using hmSymAll
    refine wp_join_state (ts := [i64]) (fun sa : BitVec 64 => (sa, ()))
      (fun sa m'' => m'' = m' ∧ sa = rawSymAddr in0Ptr certPtr in0 cert nr.a0.toNat)
      (fun _ sa m'' ⟨hm'', hsa⟩ => by
        subst hm''; subst hsa; let yr := rawSymRec in0 cert nr.a0.toNat
        (try c0_hstraight); refine ld_yka yr hmSym ?_; c0_hstraight
        refine wp_jnz_ok (by c0_hfast_nogrp_nobound; exact herr0) (fun hctB => ?_)
        have hctor : (yr.kind_arity &&& 0xFF#32) = 2#32 := eq_of_bne_arg hctB
        (try c0_hstraight); refine ld_pns hmPh (ld_yret yr hmSym ?_)
        (try c0_hstraight); apply wp_call_of_spec; dsimp only [vals, Arg.val, lift2]; apply hSortPk
        refine ⟨isCert, in0, cert, R, hdag, rfl, hsymP.2.2.2.2.1, hhm.elim, ?_⟩
        c0_hstraight; refine wp_jnz_ok (by c0_hfast_nogrp_nobound; exact herr0) (fun hdtB => ?_)
        have hdtTag : (rawSortPack in0 cert (probHdrAt in0).toWire.nSorts.toNat yr.ret_sort.toNat
          >>>
            32) = 9#64 := eq_of_bne_arg hdtB
        refine wp_join_state (ts := [i64]) (fun r : BitVec 64 => (r, ()))
          (fun r m3 => m3 = m'' ∧ Q (r, ()) m'')
          (fun _ r m3 ⟨hm3, hq⟩ => by subst hm3; c0_hfast_nogrp_nobound; exact hq)
          (fun JT hJT => by
            (try c0_hstraight); refine ld_a1 nr hmNode ?_
            (try c0_hstraight); apply wp_call_of_spec; dsimp only [vals, Arg.val, lift2];
              apply hNodeSp
            refine ⟨isCert, in0, cert, R, hdag, Nat.lt_trans ha1Lt hselfLt,
              (hprev _ ha1Lt).1, hhm.elim, ?_⟩
            c0_hstraight; refine wp_jnz_split' (fun heqB => ?_) (fun _ => by
              c0_hfast_nogrp_nobound; exact hJT 0#64 m'' ⟨rfl, herr0⟩)
            have hspEq : rawNodeSpack in0 cert nr.a1.toNat =
                rawSortPack in0 cert (probHdrAt in0).toWire.nSorts.toNat yr.ret_sort.toNat :=
              eq_of_cmp_eq_arg heqB
            c0_hfast_nogrp_nobound
            exact hJT 1#64 m'' ⟨rfl, hQ 1#64 (Or.inr rfl) fun _ =>
              Or.inl ⟨hopEq, harEq, hdsp, ha0Lt, ha1Lt, hctor, hdtTag, hspEq⟩⟩))
      (fun JS hJS => by
        (try c0_hstraight); refine ld_a0 nr hmNode (ld_pnsy hmPh ?_); c0_hstraight
        refine wp_jnz_split' (fun hltB => ?_) (fun hgeB => ?_)
        · have hltP : nr.a0.toNat < (probHdrAt in0).toWire.nSyms.toNat :=
            bv32_ult_true (by dsimp only [Arg.val] at hltB; exact hltB)
          (try c0_hstraight); refine ld_pns hmPh (ld_a0 nr hmNode ?_); c0_hfast_nogrp_nobound
          exact hJS _ m' ⟨rfl, prob_sym_addr_eq in0Ptr certPtr hltP⟩
        · have hgeP : (probHdrAt in0).toWire.nSyms.toNat ≤ nr.a0.toNat :=
            bv32_ult_false (by dsimp only [Arg.val] at hgeB; exact hgeB)
          have hc : (isCertW != 0#32) = true := hsymP.1 (decide_eq_true hgeP)
          have hcertB := hdag.2.2; simp only [hc, ↓reduceIte] at hcertB
          have hmCh := bytes_focus_certHdr hcertB.1.1 (by have := hcertB.2.1; omega)
            (cpcBufs_cert hc hhm.elim)
          (try c0_hstraight); refine ld_cns hmCh (ld_a0 nr hmNode ?_);
          (try c0_hstraight); refine ld_pnsy hmPh ?_
          c0_hfast_nogrp_nobound
          exact hJS _ m' ⟨rfl, cert_sym_addr_eq in0Ptr certPtr hgeP⟩)
  · -- Pool-based branches (`DT_UPDATER`, `FORALL`, `EXISTS`)
    (try c0_hstraight); apply wp_call_of_spec; dsimp only [vals, Arg.val, lift2]; apply hPoolBase
    refine ⟨isCert, in0, cert, R, hdag, fun h => bne_iff_ne.mpr h, hhm.elim, ?_⟩
    c0_hstraight; refine wp_jnz_split' (fun hopB => ?_) (fun _ => ?_)
    · have hopEq : (nr.op_ar &&& 0xFFFF#32) = 0x00A4#32 := eq_of_cmp_eq_arg hopB
      c0_hstraight; refine wp_jnz_ok (by c0_hfast_nogrp_nobound; exact herr0) (fun harB => ?_)
      have harEq : (nr.op_ar >>> 16) = 3#32 := eq_of_bne_arg harB
      (try c0_hstraight); refine ld_a1 nr hmNode ?_; c0_hstraight
      refine wp_jnz_ok (by c0_hfast_nogrp_nobound; exact herr0) (fun ha1B => ?_)
      have ha1Eq : nr.a1 = 3#32 := eq_of_bne_arg ha1B
      (try c0_hstraight); refine ld_a0 nr hmNode ?_
      have ha0p3 : (BitVec.setWidth 64 nr.a0 + (3 : Val i64)).toNat = nr.a0.toNat + 3 :=
        bv64_sw32_add_c_toNat nr.a0 (by decide)
      c0_hstraight; refine wp_jnz_ok (by c0_hfast_nogrp_nobound; exact herr0) (fun hpbB => ?_)
      have ha03Le : nr.a0.toNat + 3 ≤ (rawLocalPoolLit (isCertW != 0#32) in0 cert).2.2.1 := by
        have h1 := bv64_ult_sw32_rhs_false (by dsimp only [Arg.val] at hpbB; exact hpbB)
        rw [ha0p3, hlocNP] at h1; exact h1
      have ha0p1 : (BitVec.setWidth 64 nr.a0 + (1 : Val i64)).toNat = nr.a0.toNat + 1 :=
        bv64_sw32_add_c_toNat nr.a0 (by decide)
      have ha0p2 : (BitVec.setWidth 64 nr.a0 + (2 : Val i64)).toNat = nr.a0.toNat + 2 :=
        bv64_sw32_add_c_toNat nr.a0 (by decide)
      obtain ⟨Rbuf, hmBuf⟩ := hlpB.2.2.2.2.2.2 hhm.elim
      (try c0_hstraight); refine ld_a0 nr hmNode ?_
      (try c0_hstraight); apply wp_call_of_spec; dsimp only [vals, Arg.val, lift2]; apply hRd32
      refine ⟨if isCert then certPtr else in0Ptr, (rawLocalPoolLit isCert in0 cert).1,
        (rawLocalPoolLit isCert in0 cert).2.1 / 4, Rbuf, hlpB.2.2.1, hlpB.1,
        by rw [bv32_setWidth64_toNat]; dsimp only [isCert]; have := hlpB.2.2.2.1; omega, hmBuf, ?_⟩
      (try c0_hstraight); refine ld_a0 nr hmNode ?_
      (try c0_hstraight); apply wp_call_of_spec; dsimp only [vals, Arg.val, lift2]; apply hRd32
      refine ⟨if isCert then certPtr else in0Ptr, (rawLocalPoolLit isCert in0 cert).1,
        (rawLocalPoolLit isCert in0 cert).2.1 / 4, Rbuf, hlpB.2.2.1, hlpB.1,
        by rw [ha0p1]; dsimp only [isCert]; have := hlpB.2.2.2.1; omega, hmBuf, ?_⟩
      (try c0_hstraight); refine ld_a0 nr hmNode ?_
      (try c0_hstraight); apply wp_call_of_spec; dsimp only [vals, Arg.val, lift2]; apply hRd32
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
      c0_hstraight; refine wp_jnz_ok (by c0_hfast_nogrp_nobound; exact herr0) (fun hsB => ?_)
      have hselLt : selSym < rawSymBound isCert in0 cert :=
        hselMod ▸ hsymB ▸ lt_of_ule_false_arg hsB
      c0_hstraight; refine wp_jnz_ok (by c0_hfast_nogrp_nobound; exact herr0) (fun hscB => ?_)
      have hscrLt : scrut < selfId.toNat := hscrMod ▸ lt_of_ule_false_arg hscB
      c0_hstraight; refine wp_jnz_ok (by c0_hfast_nogrp_nobound; exact herr0) (fun hnvB => ?_)
      have hnvLt : newVal < selfId.toNat := hnvMod ▸ lt_of_ule_false_arg hnvB
      have hsymP := rawDagSymMode_props hdag hSymsP hSymsC hselLt
      dsimp only at hsymP
      let symIsC := decide ((probHdrAt in0).toWire.nSyms.toNat ≤ selSym)
      obtain ⟨Rsym, hmSymAll⟩ := rawDag_focus_sym hdag hselLt hhm.elim
      have hmSym : (bytes (rawSymAddr in0Ptr certPtr in0 cert selSym)
          (rawSymRec in0 cert selSym).toBytes ⋆
          (bytes in0Ptr (probHdrAt in0).toBytes ⋆ Rsym)) m' := by framecalc using hmSymAll
      c0_hstraight;
        refine wp_join_state (ts := [i64, i64]) (fun p : BitVec 64 × BitVec 64 => (p.1, p.2, ()))
        (fun p m'' => m'' = m' ∧ p.1 = rawSymAddr in0Ptr certPtr in0 cert selSym ∧
          p.2 = rawLocalPoolBase symIsC in0Ptr certPtr in0 cert)
        (fun _ ⟨symAddr, symPB⟩ m'' ⟨hm'', hsa, hspb⟩ => by
          subst hm''; subst hsa; subst hspb
          let yr := rawSymRec in0 cert selSym
          (try c0_hstraight); refine ld_yka yr hmSym ?_; c0_hstraight
          refine wp_jnz_ok (by c0_hfast_nogrp_nobound; exact herr0) (fun hskB => ?_)
          have hselK : (yr.kind_arity &&& 0xFF#32) = 3#32 :=
            bne_eq_false_iff_eq.mp (by dsimp only [Arg.val] at hskB; exact hskB)
          (try c0_hstraight); refine ld_yka yr hmSym ?_; c0_hstraight
          refine wp_jnz_ok (by c0_hfast_nogrp_nobound; exact herr0) (fun har1B => ?_)
          have har1 : (yr.kind_arity >>> 8) = 1#32 :=
            bne_eq_false_iff_eq.mp (by dsimp only [Arg.val] at har1B; exact har1B)
          have har1Nat : (yr.kind_arity >>> 8).toNat = 1 := by rw [har1]; rfl
          (try c0_hstraight); apply wp_call_of_spec; dsimp only [vals, Arg.val, lift2];
            apply hNodeSp
          refine ⟨isCert, in0, cert, R, hdag, by rw [hscrMod]; exact Nat.lt_trans hscrLt hselfLt,
            by rw [hscrMod]; exact (hprev _ hscrLt).1, hhm.elim, ?_⟩
          rw [hscrMod]; c0_hstraight
          refine wp_jnz_ok (by c0_hfast_nogrp_nobound; exact herr0) (fun hdtB => ?_)
          have hdtTag : (rawNodeSpack in0 cert scrut >>> 32) = 9#64 :=
            bne_eq_false_iff_eq.mp (by dsimp only [Arg.val] at hdtB; exact hdtB)
          c0_hstraight; refine wp_jnz_ok (by c0_hfast_nogrp_nobound; exact herr0) (fun hdspB => ?_)
          have hdspEq : rawSortPack in0 cert (probHdrAt in0).toWire.nSorts.toNat nr.sort_id.toNat =
              rawNodeSpack in0 cert scrut :=
            bne_eq_false_iff_eq.mp (by dsimp only [Arg.val] at hdspB; exact hdspB)
          (try c0_hstraight); refine ld_yoff yr hmSym ?_
          obtain ⟨RsBuf, hmSBuf, hsFit⟩ :=
            sym_pool_buf_focus hdag hhm.elim hsymP.1 hsymP.2.1
          (try c0_hstraight); apply wp_call_of_spec; dsimp only [vals, Arg.val, lift2]; apply hRd32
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
          (try c0_hstraight); refine ld_pns hmPh ?_
          (try c0_hstraight); apply wp_call_of_spec; dsimp only [vals, Arg.val, lift2];
            apply hSortPk
          refine ⟨isCert, in0, cert, R, hdag, rfl, by rw [hsasMod]; exact hsasLt, hhm.elim, ?_⟩
          rw [hsasMod]; c0_hstraight
          refine wp_jnz_ok (by c0_hfast_nogrp_nobound; exact herr0) (fun hsasB => ?_)
          have hsasSp : rawSortPack in0 cert (probHdrAt in0).toWire.nSorts.toNat selArgSid =
              rawNodeSpack in0 cert scrut :=
            bne_eq_false_iff_eq.mp (by dsimp only [Arg.val] at hsasB; exact hsasB)
          (try c0_hstraight); refine ld_pns hmPh (ld_yret yr hmSym ?_)
          (try c0_hstraight); apply wp_call_of_spec; dsimp only [vals, Arg.val, lift2];
            apply hSortPk
          refine ⟨isCert, in0, cert, R, hdag, rfl, hsymP.2.2.2.2.1, hhm.elim, ?_⟩
          (try c0_hstraight); apply wp_call_of_spec; dsimp only [vals, Arg.val, lift2];
            apply hNodeSp
          refine ⟨isCert, in0, cert, R, hdag, by rw [hnvMod]; exact Nat.lt_trans hnvLt hselfLt,
            by rw [hnvMod]; exact (hprev _ hnvLt).1, hhm.elim, ?_⟩
          rw [hnvMod]; c0_hstraight
          refine wp_jnz_ok (by c0_hfast_nogrp_nobound; exact herr0) (fun heqB => ?_)
          have hretSp : rawSortPack in0 cert (probHdrAt in0).toWire.nSorts.toNat
              yr.ret_sort.toNat = rawNodeSpack in0 cert newVal := eq_of_bne_arg heqB
          c0_hstraight; refine wp_join0_same
            ((rawSortPack in0 cert (probHdrAt in0).toWire.nSorts.toNat yr.ret_sort.toNat >>> 32) =
                4#64 →
              yr.ret_sort.toNat = (rawNodeRec in0 cert newVal).sort_id.toNat)
            (fun _ harrEq => by
              c0_hfast_nogrp_nobound
              exact hQ 1#64 (Or.inr rfl) fun _ =>
                dt_updater_witness rfl hopEq harEq ha1Eq ha03Le hselLt hscrLt hnvLt
                  hselK har1 hdtTag hdspEq hsasSp ⟨hretSp, harrEq⟩)
            (fun _ hJArr => by
              refine wp_jnz_split' (fun _ => ?_) (fun hne4B => by
                have hne4 : (rawSortPack in0 cert (probHdrAt in0).toWire.nSorts.toNat
                    yr.ret_sort.toNat >>> 32) ≠ 4#64 :=
                  of_decide_eq_false
                    (by dsimp [Arg.val, liftCmp, CmpOp.evalBits, lift2] at hne4B; exact hne4B)
                c0_hfast_nogrp_nobound; exact hJArr (fun h4 => absurd h4 hne4))
              (try c0_hstraight); apply wp_call_of_spec; dsimp only [vals, Arg.val, lift2];
                apply hAddr
              refine ⟨isCert, in0, cert, R, hdag,
                by rw [hnvMod]; exact Nat.lt_trans hnvLt hselfLt, hhm.elim, ?_⟩
              rw [hnvMod]
              obtain ⟨Rnv, hmNv⟩ := focus_rawNodeRec hdag (Nat.lt_trans hnvLt hselfLt) hhm.elim
              let nvr := rawNodeRec in0 cert newVal
              (try c0_hstraight); refine ld_yret yr hmSym (ld_sid nvr hmNv ?_); c0_hstraight
              refine wp_jnz_ok (by c0_hfast_nogrp_nobound; exact herr0)
                (fun hsidB => by
                  have hsidEq := congrArg BitVec.toNat (eq_of_bne_arg hsidB)
                  c0_hfast_nogrp_nobound; exact hJArr (fun _ => hsidEq))))
        (fun JS hJS => by
          (try c0_hstraight); refine ld_pnsy hmPh ?_; c0_hstraight
          refine wp_jnz_split' (fun hltB => ?_) (fun hgeB => ?_)
          · have hltP : selSym < (probHdrAt in0).toWire.nSyms.toNat := by
              have h1 := bv32_ult_true (by dsimp only [Arg.val] at hltB; exact hltB)
              rwa [show (BitVec.ofNat 32 selSym).toNat = selSym from hselMod] at h1
            have hsymF : symIsC = false := decide_eq_false (Nat.not_le.mpr hltP)
            (try c0_hstraight); refine ld_pns hmPh ?_
            (try c0_hstraight); apply wp_call_of_spec; dsimp only [vals, Arg.val, lift2];
              apply hPoolBase
            refine ⟨(isCertW != 0#32), in0, cert, R, hdag, fun h => absurd rfl h, hhm.elim, ?_⟩
            c0_hfast_nogrp_nobound
            have hsa := prob_sym_addr_eq in0Ptr certPtr (cert := cert) (sidW :=
              BitVec.ofNat 32 selSym)
              (by rwa [show (BitVec.ofNat 32 selSym).toNat = selSym from hselMod])
            rw [show (BitVec.ofNat 32 selSym).toNat = selSym from hselMod] at hsa
            exact hJS (_, _) m' ⟨rfl, hsa, by rw [hsymF]; rfl⟩
          · have hgeP : (probHdrAt in0).toWire.nSyms.toNat ≤ selSym := by
              have h1 := bv32_ult_false (by dsimp only [Arg.val] at hgeB; exact hgeB)
              rwa [show (BitVec.ofNat 32 selSym).toNat = selSym from hselMod] at h1
            have hsymT : symIsC = true := decide_eq_true hgeP
            have hc : (isCertW != 0#32) = true := hsymP.1 hsymT
            have hcertB := hdag.2.2; simp only [hc, ↓reduceIte] at hcertB
            have hmCh := bytes_focus_certHdr hcertB.1.1
              (by have := hcertB.2.1; omega) (cpcBufs_cert hc hhm.elim)
            (try c0_hstraight); refine ld_cns hmCh (ld_pnsy hmPh ?_)
            (try c0_hstraight); apply wp_call_of_spec; dsimp only [vals, Arg.val, lift2];
              apply hPoolBase
            refine ⟨(isCertW != 0#32), in0, cert, R, hdag, fun _ => hc, hhm.elim, ?_⟩
            c0_hfast_nogrp_nobound
            have hsa := cert_sym_addr_eq in0Ptr certPtr (cert := cert) (sidW :=
              BitVec.ofNat 32 selSym)
              (by rwa [show (BitVec.ofNat 32 selSym).toNat = selSym from hselMod])
            rw [show (BitVec.ofNat 32 selSym).toNat = selSym from hselMod] at hsa
            exact hJS (_, _) m' ⟨rfl, hsa, by rw [hsymT]; rfl⟩)
    · -- Branch 3: `op == CPC_OP_FORALL (0x00A0) || op == CPC_OP_EXISTS (0x00A1)`
      c0_hstraight; refine wp_join0_same ((nr.op_ar &&& 0xFFFF#32) = 0x00A0#32 ∨
        (nr.op_ar &&& 0xFFFF#32) = 0x00A1#32)
        (fun _ hop => by
          c0_hstraight; refine wp_jnz_ok (by c0_hfast_nogrp_nobound; exact herr0) (fun harB => ?_)
          have harEq : (nr.op_ar >>> 16) = 3#32 := eq_of_bne_arg harB
          (try c0_hstraight); refine ld_a1 nr hmNode ?_; c0_hstraight
          refine wp_jnz_ok (by c0_hfast_nogrp_nobound; exact herr0) (fun ha1B => ?_)
          have ha1Ge2 : 2 ≤ nr.a1.toNat := bv32_ult_false ha1B
          (try c0_hstraight); refine ld_a0 nr hmNode (ld_a1 nr hmNode ?_)
          have ha01Add := bv64_sw32_add_toNat nr.a0 nr.a1
          c0_hstraight; refine wp_jnz_ok (by c0_hfast_nogrp_nobound; exact herr0) (fun hpbB => ?_)
          have ha01Le : nr.a0.toNat + nr.a1.toNat ≤
              (rawLocalPoolLit (isCertW != 0#32) in0 cert).2.2.1 :=
            hlocNP ▸ ha01Add ▸ bv64_ult_sw32_rhs_false hpbB
          c0_hstraight; refine wp_jnz_ok (by c0_hfast_nogrp_nobound; exact herr0) (fun hspB => ?_)
          have hdsp : rawSortPack in0 cert (probHdrAt in0).toWire.nSorts.toNat nr.sort_id.toNat =
              0#64 := eq_of_bne_arg hspB
          obtain ⟨Rbuf, hmBuf⟩ := hlpB.2.2.2.2.2.2 hhm.elim
          (try c0_hstraight); refine ld_a0 nr hmNode (ld_a1 nr hmNode ?_)
          (try c0_hstraight); apply wp_call_of_spec; dsimp only [vals, Arg.val, lift2];
            apply hPoolLt
          refine ⟨if isCert then certPtr else in0Ptr, (rawLocalPoolLit isCert in0 cert).1,
            (rawLocalPoolLit isCert in0 cert).2.1 / 4, Rbuf, hlpB.2.2.1, hlpB.1,
            by change nr.a1.toNat ≤ 4294967295; have := nr.a1.isLt; omega,
            by dsimp only [isCert]; have := hlpB.2.2.2.1; omega, hmBuf, fun rp hrp01 hrp1 => ?_⟩
          c0_hstraight; refine wp_jnz_ok (by c0_hfast_nogrp_nobound; exact herr0) (fun hrpB => ?_)
          have hplt : RawPoolLt (rawLocalPoolLit isCert in0 cert).1
              ((rawLocalPoolLit isCert in0 cert).2.1 / 4 + nr.a0.toNat) nr.a1.toNat selfId.toNat :=
            hrp1 (r01_eq1_of_nz hrp01 hrpB)
          (try c0_hstraight); refine ld_a1 nr hmNode ?_
          have hnvNat : (nr.a1 - (1 : Val i32)).toNat = nr.a1.toNat - 1 :=
            BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by change 1 ≤ nr.a1.toNat; omega))
          c0_hstraight; refine wp_loop_inv_same (ts := [i32])
            (fun (j, ()) => j.toNat ≤ (nr.a1 - (1 : Val i32)).toNat ∧
              ∀ k < j.toNat, RawIsVarSymNode in0 cert
                (u32AtBytes (rawLocalPoolLit isCert in0 cert).1
                  ((rawLocalPoolLit isCert in0 cert).2.1 / 4 + nr.a0.toNat + k)))
            (fun (j, ()) => (nr.a1 - (1 : Val i32)).toNat - j.toNat)
            (fun _ hJ0 => by
              c0_hfast_nogrp_nobound
              exact hJ0 (0#32, ()) ⟨Nat.zero_le _, fun k hk => absurd hk (Nat.not_lt_zero k)⟩)
            (fun _ (j, ()) ⟨hjLe, hvars⟩ ih => ?_)
          c0_hstraight; refine wp_jnz_split' (fun hjLtB => ?_) (fun hjGeB => ?_)
          · have hjLt : j.toNat < (nr.a1 - (1 : Val i32)).toNat :=
              bv32_ult_true (by dsimp only [Arg.val] at hjLtB; exact hjLtB)
            have ha0jAdd := bv64_sw32_add_toNat nr.a0 j
            (try c0_hstraight); refine ld_a0 nr hmNode ?_
            (try c0_hstraight); apply wp_call_of_spec; dsimp only [vals, Arg.val, lift2];
              apply hRd32
            refine ⟨if isCert then certPtr else in0Ptr, (rawLocalPoolLit isCert in0 cert).1,
              (rawLocalPoolLit isCert in0 cert).2.1 / 4, Rbuf, hlpB.2.2.1, hlpB.1,
              by rw [ha0jAdd]; dsimp only [isCert]; have := hlpB.2.2.2.1; omega, hmBuf, ?_⟩
            rw [ha0jAdd]
            let vid := u32AtBytes (rawLocalPoolLit isCert in0 cert).1
              ((rawLocalPoolLit isCert in0 cert).2.1 / 4 + (nr.a0.toNat + j.toNat))
            have hvidMod : (BitVec.ofNat 32 vid).toNat = vid := bv32_ofNat_u32_toNat _ _
            have hvidLtSelf : vid < selfId.toNat := by
              have h1 := hplt j.toNat (by omega); simpa only [vid, Nat.add_assoc] using h1
            (try c0_hstraight); apply wp_call_of_spec; dsimp only [vals, Arg.val, lift2];
              apply hIsVar
            refine ⟨mode, isCert, in0, cert, R, hdagm,
              by rw [hvidMod]; exact Nat.lt_trans hvidLtSelf hselfLt,
              by rw [hvidMod]; exact (hprev _ hvidLtSelf).2, hhm.elim, fun rv hrv01 hrv1 => ?_⟩
            c0_hstraight; refine wp_jnz_ok (by c0_hfast_nogrp_nobound; exact herr0) (fun hrvB => ?_)
            have hvarJ : RawIsVarSymNode in0 cert vid := hvidMod ▸ hrv1 (r01_eq1_of_nz hrv01 hrvB)
            have hj1 : (j + 1#32).toNat = j.toNat + 1 := by
              have := nr.a1.isLt
              rw [BitVec.toNat_add, show (1#32 : BitVec 32).toNat = 1 from rfl,
                Nat.mod_eq_of_lt (by omega)]
            c0_hfast_nogrp_nobound
            refine ih (j + 1#32, ()) (by dsimp only; rw [hj1]; omega) ⟨by rw [hj1]; omega,
              fun k hk => ?_⟩
            rw [hj1] at hk
            by_cases hkj : k = j.toNat
            · subst hkj; simpa only [vid, Nat.add_assoc] using hvarJ
            · exact hvars k (by omega)
          · have hjGe : (nr.a1 - (1 : Val i32)).toNat ≤ j.toNat :=
              bv32_ult_false (by dsimp only [Arg.val] at hjGeB; exact hjGeB)
            have hjEq : j.toNat = nr.a1.toNat - 1 := by omega
            have ha0nvAdd : (BitVec.setWidth 64 nr.a0 +
              BitVec.setWidth 64 (nr.a1 - (1 : Val i32))).toNat =
                nr.a0.toNat + (nr.a1.toNat - 1) := by
              rw [bv64_sw32_add_toNat, hnvNat]
            (try c0_hstraight); refine ld_a0 nr hmNode ?_
            (try c0_hstraight); apply wp_call_of_spec; dsimp only [vals, Arg.val, lift2];
              apply hRd32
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
              (fun _ r m'' ⟨hm'', hq⟩ => by subst hm''; c0_hfast_nogrp_nobound; exact hq)
              (fun JT hJT => by
                (try c0_hstraight); apply wp_call_of_spec; dsimp only [vals, Arg.val, lift2];
                  apply hNodeSp
                refine ⟨isCert, in0, cert, R, hdag,
                  by rw [hbodyMod]; exact Nat.lt_trans hbodyLtSelf hselfLt,
                  by rw [hbodyMod]; exact (hprev _ hbodyLtSelf).1, hhm.elim, ?_⟩
                rw [hbodyMod]; c0_hstraight
                refine wp_jnz_split' (fun h0B => ?_) (fun _ => by
                  c0_hfast_nogrp_nobound; exact hJT 0#64 m' ⟨rfl, herr0⟩)
                have hbodyBool : rawNodeSpack in0 cert body = 0#64 :=
                  of_decide_eq_true (by dsimp only [Arg.val, liftCmp,
                    CmpOp.evalBits] at h0B; exact h0B)
                c0_hfast_nogrp_nobound
                exact hJT 1#64 m' ⟨rfl, hQ 1#64 (Or.inr rfl) (fun _ => by
                  dsimp only [RawNodeDtQuantOk]
                  have hbodyEq : u32AtBytes (rawLocalPoolLit (isCertW != 0#32) in0 cert).1
                      ((rawLocalPoolLit (isCertW != 0#32) in0 cert).2.1 / 4 + nr.a0.toNat +
                        (nr.a1.toNat - 1)) = body := by
                    simp only [body, isCert, Nat.add_assoc]
                  exact Or.inr (Or.inr ⟨hop, harEq, ha1Ge2, ha01Le, hdsp, hplt,
                    fun k hk => hvars k (by dsimp only [nr] at hjEq; omega),
                    by rw [hbodyEq]; exact hbodyBool⟩))⟩))
        (fun _ hJQ => by
          refine wp_jnz_split' (fun hA0B => by
            c0_hfast_nogrp_nobound; exact hJQ (Or.inl (eq_of_cmp_eq_arg hA0B))) (fun _ => ?_)
          c0_hstraight; refine wp_jnz_split' (fun hA1B => by
            c0_hfast_nogrp_nobound; exact hJQ (Or.inr (eq_of_cmp_eq_arg hA1B)))
            (fun _ => by c0_hfast_nogrp_nobound; exact herr0))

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
  (try c0_hstraight); apply wp_call_of_spec; dsimp only [vals, Arg.val, lift2]; apply hAddr
  refine ⟨isCert, in0, cert, R, hdag, hselfLt, hhm.elim, ?_⟩
  obtain ⟨Rboth, hmBoth⟩ := focus_probHdr_and_rawNodeRec hdag hselfLt hhm.elim
  have hmPh : (bytes in0Ptr (probHdrAt in0).toBytes ⋆
      (bytes (rawNodeAddr in0Ptr certPtr in0 cert selfId.toNat) nr.toBytes ⋆ Rboth)) m := by
    framecalc using hmBoth
  have hmNode : (bytes (rawNodeAddr in0Ptr certPtr in0 cert selfId.toNat) nr.toBytes ⋆
      (bytes in0Ptr (probHdrAt in0).toBytes ⋆ Rboth)) m := by framecalc using hmBoth
  (try c0_hstraight); refine ld_opar nr hmNode (ld_opar nr hmNode ?_); (try c0_hstraight);
    refine ld_pns hmPh (ld_sid nr hmNode ?_)
  (try c0_hstraight); apply wp_call_of_spec; dsimp only [vals, Arg.val, lift2]; apply hSortPk
  refine ⟨isCert, in0, cert, R, hdag, rfl, hsortLt, hhm.elim, ?_⟩
  (try c0_hstraight); refine ld_pnsy hmPh (ld_pnp hmPh ?_)
  c0_hstraight;
    refine wp_join_state (ts := [i32, i32]) (fun p : BitVec 32 × BitVec 32 => (p.1, p.2, ()))
    (fun p m' => m' = m ∧ p.1.toNat = rawSymBound isCert in0 cert ∧
      p.2.toNat = (rawLocalPoolLit isCert in0 cert).2.2.1)
    (fun _ ⟨symB, locNP⟩ m' ⟨hm', hsymB, hlocNP⟩ => ?_) (fun JB hJB => by
      dsimp only [isCert] at hJB; refine wp_jnz_split' (fun hcB => ?_) (fun h0B => by
        have heq0 : isCertW = 0#32 := bne_eq_false_iff_eq.mp (by
            dsimp only [Arg.val] at h0B; exact h0B)
        c0_hfast_nogrp_nobound
        exact hJB (_, _) m ⟨rfl, (prob_sym_bounds_eq heq0).1, (prob_sym_bounds_eq heq0).2⟩)
      have hc : (isCertW != 0#32) = true := bne_iff_ne.mpr
        (of_decide_eq_true (by dsimp only [Arg.val, liftCmp, CmpOp.evalBits] at hcB; exact hcB))
      have hcertB := hdag.2.2; simp only [hc, ↓reduceIte] at hcertB
      have hmCh := bytes_focus_certHdr hcertB.1.1 (by have := hcertB.2.1; omega)
        (cpcBufs_cert hc hhm.elim)
      (try c0_hstraight); refine ld_pnsy hmPh (ld_cnsy hmCh (ld_cnp hmCh ?_))
      c0_hfast_nogrp_nobound
      have hb := cert_sym_bounds_eq (in0 := in0) (cert := cert) hc
        (by simpa [noneId] using hcertB.2.2.2.1)
      exact hJB (_, _) m ⟨rfl, hb.1, hb.2⟩)
  subst hm'
  c0_hstraight; refine wp_jnz_split' (fun har5B => ?_) (fun harNe5B => ?_)
  · have har5 : (nr.op_ar >>> 16) = 5#32 :=
      of_decide_eq_true (by dsimp only [Arg.val, liftCmp, CmpOp.evalBits] at har5B; exact har5B)
    c0_hstraight; refine wp_jnz_ok (by c0_hfast_nogrp_nobound; exact herr0) (fun hopB => ?_)
    have hop0 : (nr.op_ar &&& 0xFFFF#32) = 0#32 :=
      bne_eq_false_iff_eq.mp (by dsimp only [Arg.val] at hopB; exact hopB)
    (try c0_hstraight); refine ld_a1 nr hmNode ?_; c0_hstraight
    refine wp_jnz_ok (by c0_hfast_nogrp_nobound; exact herr0) (fun ha1B => ?_)
    have ha1_0 : nr.a1 = 0#32 :=
      bne_eq_false_iff_eq.mp (by dsimp only [Arg.val] at ha1B; exact ha1B)
    (try c0_hstraight); refine ld_a0 nr hmNode ?_; c0_hstraight
    refine wp_jnz_ok (by c0_hfast_nogrp_nobound; exact herr0) (fun ha0B => ?_)
    have ha0Lt : nr.a0.toNat < rawSymBound isCert in0 cert := by
      have h1 := bv32_ule_false (by dsimp only [Arg.val] at ha0B; exact ha0B)
      rw [← hsymB]; exact h1
    have hsymP := rawDagSymMode_props hdag hSymsP hSymsC ha0Lt
    dsimp only at hsymP
    obtain ⟨Rsym, hmSymAll⟩ := rawDag_focus_sym hdag ha0Lt hhm.elim
    have hmSym : (bytes (rawSymAddr in0Ptr certPtr in0 cert nr.a0.toNat)
        (rawSymRec in0 cert nr.a0.toNat).toBytes ⋆
        (bytes in0Ptr (probHdrAt in0).toBytes ⋆ Rsym)) m' := by framecalc using hmSymAll
    refine wp_join_state (ts := [i64]) (fun sa : BitVec 64 => (sa, ()))
      (fun sa m'' => m'' = m' ∧ sa = rawSymAddr in0Ptr certPtr in0 cert nr.a0.toNat)
      (fun _ sa m'' ⟨hm'', hsa⟩ => by
        subst hm''; subst hsa
        let yr := rawSymRec in0 cert nr.a0.toNat
        (try c0_hstraight); refine ld_yka yr hmSym (ld_yka yr hmSym ?_); c0_hstraight
        refine wp_jnz_ok (by c0_hfast_nogrp_nobound; exact herr0) (fun har0B => ?_)
        have har0 : (yr.kind_arity >>> 8) = 0#32 :=
          bne_eq_false_iff_eq.mp (by dsimp only [Arg.val] at har0B; exact har0B)
        c0_hstraight;
          refine wp_join0_same ((yr.kind_arity &&& 0xFF#32) = 1#32 → yr.ret_sort = nr.sort_id)
          (fun _ hvarSort => by
            (try c0_hstraight); refine ld_pns hmPh (ld_yret yr hmSym ?_)
            (try c0_hstraight); apply wp_call_of_spec; dsimp only [vals, Arg.val, lift2];
              apply hSortPk
            refine ⟨isCert, in0, cert, R, hdag, rfl, hsymP.2.2.2.2.1, hhm.elim, ?_⟩
            c0_hstraight; refine wp_jnz_ok (by c0_hfast_nogrp_nobound; exact herr0) (fun heqB => ?_)
            have hspEq : rawSortPack in0 cert (probHdrAt in0).toWire.nSorts.toNat
                yr.ret_sort.toNat =
              rawSortPack in0 cert (probHdrAt in0).toWire.nSorts.toNat nr.sort_id.toNat :=
              eq_of_bne_arg heqB
            c0_hstraight; refine wp_jnz_split' (fun _ => ?_) (fun hne4B => by
              have hne4 : (rawSortPack in0 cert (probHdrAt in0).toWire.nSorts.toNat
                  yr.ret_sort.toNat >>> 32) ≠ 4#64 := by
                have h1 := of_decide_eq_false
                  (by dsimp [Arg.val, liftCmp, CmpOp.evalBits, lift2] at hne4B; exact hne4B)
                rwa [hspEq]
              c0_hfast_nogrp_nobound
              exact hQ 1#64 (Or.inr rfl) (fun _ =>
                Or.inl ⟨har5, hop0, ha1_0, ha0Lt, har0, hvarSort,
                  rawSortMatchMode_of_exact ⟨hspEq, fun h4 => absurd h4 hne4⟩⟩))
            (try c0_hstraight); refine ld_yret yr hmSym (ld_sid nr hmNode ?_); c0_hstraight
            refine wp_jnz_ok (by c0_hfast_nogrp_nobound; exact herr0)
              (fun hsidB => by
                have hsidEq := congrArg BitVec.toNat (eq_of_bne_arg hsidB)
                c0_hfast_nogrp_nobound
                exact hQ 1#64 (Or.inr rfl) (fun _ =>
                  Or.inl ⟨har5, hop0, ha1_0, ha0Lt, har0, hvarSort,
                    rawSortMatchMode_of_exact ⟨hspEq, fun _ => hsidEq⟩⟩)))
          (fun _ hJV => by
            refine wp_jnz_split' (fun _ => ?_) (fun hnvB => by
              have hne : (yr.kind_arity &&& 0xFF#32) ≠ 1#32 :=
                of_decide_eq_false (by dsimp only [Arg.val, liftCmp,
                  CmpOp.evalBits] at hnvB; exact hnvB)
              c0_hfast_nogrp_nobound; exact hJV (fun h => absurd h hne))
            (try c0_hstraight); refine ld_yret yr hmSym (ld_sid nr hmNode ?_); c0_hstraight
            refine wp_jnz_ok (by c0_hfast_nogrp_nobound; exact herr0) (fun heqB => by
              have heq : yr.ret_sort = nr.sort_id :=
                bne_eq_false_iff_eq.mp (by dsimp only [Arg.val] at heqB; exact heqB)
              c0_hfast_nogrp_nobound; exact hJV (fun _ => heq))))
      (fun JS hJS => by
        (try c0_hstraight); refine ld_a0 nr hmNode (ld_pnsy hmPh ?_); c0_hstraight
        refine wp_jnz_split' (fun hltB => ?_) (fun hgeB => ?_)
        · have hltP : nr.a0.toNat < (probHdrAt in0).toWire.nSyms.toNat :=
            bv32_ult_true (by dsimp only [Arg.val] at hltB; exact hltB)
          (try c0_hstraight); refine ld_pns hmPh (ld_a0 nr hmNode ?_); c0_hfast_nogrp_nobound
          exact hJS _ m' ⟨rfl, prob_sym_addr_eq in0Ptr certPtr hltP⟩
        · have hgeP : (probHdrAt in0).toWire.nSyms.toNat ≤ nr.a0.toNat :=
            bv32_ult_false (by dsimp only [Arg.val] at hgeB; exact hgeB)
          have hc : (isCertW != 0#32) = true := hsymP.1 (decide_eq_true hgeP)
          have hcertB := hdag.2.2; simp only [hc, ↓reduceIte] at hcertB
          have hmCh := bytes_focus_certHdr hcertB.1.1 (by have := hcertB.2.1; omega)
            (cpcBufs_cert hc hhm.elim)
          (try c0_hstraight); refine ld_cns hmCh (ld_a0 nr hmNode ?_);
          (try c0_hstraight); refine ld_pnsy hmPh ?_
          c0_hfast_nogrp_nobound
          exact hJS _ m' ⟨rfl, cert_sym_addr_eq in0Ptr certPtr hgeP⟩)
  · -- Branch 2: `ar != 5` (`CPC_OP_SYM_APP`)
    have harNe5 : (nr.op_ar >>> 16) ≠ 5#32 :=
      of_decide_eq_false (by dsimp only [Arg.val, liftCmp,
        CmpOp.evalBits] at harNe5B; exact harNe5B)
    (try c0_hstraight); apply wp_call_of_spec; dsimp only [vals, Arg.val, lift2]; apply hPoolBase
    refine ⟨isCert, in0, cert, R, hdag, fun h => bne_iff_ne.mpr h, hhm.elim, ?_⟩
    c0_hstraight; refine wp_jnz_ok (by c0_hfast_nogrp_nobound; exact herr0) (fun hopB => ?_)
    have hop1 : (nr.op_ar &&& 0xFFFF#32) = 1#32 :=
      bne_eq_false_iff_eq.mp (by dsimp only [Arg.val] at hopB; exact hopB)
    (try c0_hstraight); refine ld_a1 nr hmNode ?_; c0_hstraight
    refine wp_jnz_ok (by c0_hfast_nogrp_nobound; exact herr0) (fun ha1B => ?_)
    have ha1Ge2 : 2 ≤ nr.a1.toNat := by
      have h1 := bv32_ult_false (by dsimp only [Arg.val] at ha1B; exact ha1B)
      exact h1
    (try c0_hstraight); refine ld_a0 nr hmNode (ld_a1 nr hmNode ?_)
    have ha0Lt32 := nr.a0.isLt; have ha1Lt32 := nr.a1.isLt
    have ha01Add : (BitVec.setWidth 64 nr.a0 + BitVec.setWidth 64 nr.a1).toNat =
        nr.a0.toNat + nr.a1.toNat := by
      rw [bv64_add_toNat (by rw [bv32_setWidth64_toNat, bv32_setWidth64_toNat]; omega),
        bv32_setWidth64_toNat, bv32_setWidth64_toNat]
    c0_hstraight; refine wp_jnz_ok (by c0_hfast_nogrp_nobound; exact herr0) (fun hpbB => ?_)
    have ha01Le : nr.a0.toNat + nr.a1.toNat ≤ (rawLocalPoolLit (isCertW != 0#32) in0 cert).2.2.1 :=
      by
      have h1 := bv64_ult_sw32_rhs_false (by dsimp only [Arg.val] at hpbB; exact hpbB)
      rw [ha01Add, hlocNP] at h1; exact h1
    obtain ⟨Rbuf, hmBuf⟩ := hlpB.2.2.2.2.2.2 hhm.elim
    (try c0_hstraight); refine ld_a0 nr hmNode ?_
    (try c0_hstraight); apply wp_call_of_spec; dsimp only [vals, Arg.val, lift2]; apply hRd32
    refine ⟨if isCert then certPtr else in0Ptr, (rawLocalPoolLit isCert in0 cert).1,
      (rawLocalPoolLit isCert in0 cert).2.1 / 4, Rbuf, hlpB.2.2.1, hlpB.1,
      by rw [bv32_setWidth64_toNat]; dsimp only [isCert]; have := hlpB.2.2.2.1; omega, hmBuf, ?_⟩
    rw [bv32_setWidth64_toNat]
    let symId := u32AtBytes (rawLocalPoolLit isCert in0 cert).1
      ((rawLocalPoolLit isCert in0 cert).2.1 / 4 + nr.a0.toNat)
    have hsymMod : (BitVec.ofNat 32 symId).toNat = symId := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (u32AtBytes_lt _ _)]
    c0_hstraight; refine wp_jnz_ok (by c0_hfast_nogrp_nobound; exact herr0) (fun hsB => ?_)
    have hsymLt : symId < rawSymBound isCert in0 cert := by
      have h1 := bv32_ule_false (by dsimp only [Arg.val] at hsB; exact hsB)
      rw [hsymMod, hsymB] at h1; exact h1
    have hsymP := rawDagSymMode_props hdag hSymsP hSymsC hsymLt
    dsimp only at hsymP
    let symIsC := decide ((probHdrAt in0).toWire.nSyms.toNat ≤ symId)
    obtain ⟨Rsym, hmSymAll⟩ := rawDag_focus_sym hdag hsymLt hhm.elim
    have hmSym : (bytes (rawSymAddr in0Ptr certPtr in0 cert symId)
        (rawSymRec in0 cert symId).toBytes ⋆
        (bytes in0Ptr (probHdrAt in0).toBytes ⋆ Rsym)) m' := by framecalc using hmSymAll
    c0_hstraight;
      refine wp_join_state (ts := [i64, i64]) (fun p : BitVec 64 × BitVec 64 => (p.1, p.2, ()))
      (fun p m'' => m'' = m' ∧ p.1 = rawSymAddr in0Ptr certPtr in0 cert symId ∧
        p.2 = rawLocalPoolBase symIsC in0Ptr certPtr in0 cert)
      (fun _ ⟨symAddr, symPB⟩ m'' ⟨hm'', hsa, hspb⟩ => by
        subst hm''; subst hsa; subst hspb
        let yr := rawSymRec in0 cert symId
        (try c0_hstraight); refine ld_yka yr hmSym ?_; c0_hstraight
        refine wp_join0_same ((yr.kind_arity &&& 0xFF#32) = 0#32 ∨
            (modeAllowDtQuant mode = true ∧
              ((yr.kind_arity &&& 0xFF#32) = 2#32 ∨ (yr.kind_arity &&& 0xFF#32) = 3#32)))
          (fun _ hskOk => by
            (try c0_hstraight); refine ld_a1 nr hmNode (ld_yka yr hmSym ?_); c0_hstraight
            refine wp_jnz_ok (by c0_hfast_nogrp_nobound; exact herr0) (fun harB => ?_)
            have hargMod : (nr.a1 - (1 : Val i32)).toNat = nr.a1.toNat - 1 :=
              BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by change 1 ≤ nr.a1.toNat; omega))
            have harEq : (yr.kind_arity >>> 8).toNat = nr.a1.toNat - 1 := by
              have h1 := bne_eq_false_iff_eq.mp (by dsimp only [Arg.val] at harB; exact harB)
              change (yr.kind_arity >>> 8) = nr.a1 - (1 : Val i32) at h1
              rw [h1, hargMod]
            (try c0_hstraight); refine ld_pns hmPh (ld_yret yr hmSym ?_)
            (try c0_hstraight); apply wp_call_of_spec; dsimp only [vals, Arg.val, lift2];
              apply hSortPk
            refine ⟨isCert, in0, cert, R, hdag, rfl, hsymP.2.2.2.2.1, hhm.elim, ?_⟩
            c0_hstraight; refine wp_jnz_ok (by c0_hfast_nogrp_nobound; exact herr0) (fun hspB => ?_)
            have hretSp : rawSortPack in0 cert (probHdrAt in0).toWire.nSorts.toNat
              yr.ret_sort.toNat =
                rawSortPack in0 cert (probHdrAt in0).toWire.nSorts.toNat nr.sort_id.toNat :=
              bne_eq_false_iff_eq.mp (by dsimp only [Arg.val] at hspB; exact hspB)
            c0_hstraight; refine wp_join0_same
              ((rawSortPack in0 cert (probHdrAt in0).toWire.nSorts.toNat yr.ret_sort.toNat >>>
                  32) = 4#64 → yr.ret_sort.toNat = nr.sort_id.toNat)
              (fun _ hretArr => by
                have hlocNP32 := locNP.isLt
                have ha0p1_32 : (nr.a0 + (1 : Val i32)).toNat = nr.a0.toNat + 1 := by
                  change (nr.a0 + 1#32).toNat = nr.a0.toNat + 1
                  dsimp only [isCert] at hlocNP
                  rw [BitVec.toNat_add, show (1#32 : BitVec 32).toNat = 1 from rfl,
                    Nat.mod_eq_of_lt (by omega)]
                (try c0_hstraight); refine ld_a0 nr hmNode ?_
                (try c0_hstraight); apply wp_call_of_spec; dsimp only [vals, Arg.val, lift2];
                  apply hPoolLt
                refine ⟨if isCert then certPtr else in0Ptr, (rawLocalPoolLit isCert in0 cert).1,
                  (rawLocalPoolLit isCert in0 cert).2.1 / 4, Rbuf, hlpB.2.2.1, hlpB.1,
                  by rw [hargMod]; change nr.a1.toNat - 1 ≤ 4294967295; omega,
                  by rw [ha0p1_32, hargMod]; dsimp only [isCert]; have :=
                    hlpB.2.2.2.1; omega, hmBuf, fun rp hrp01 hrp1 => ?_⟩
                c0_hstraight; refine wp_jnz_ok (by c0_hfast_nogrp_nobound; exact herr0)
                  (fun hrpB => ?_)
                have hrpEq1 : rp = 1#64 := r01_eq1_of_nz hrp01 hrpB
                have hplt : RawPoolLt (rawLocalPoolLit isCert in0 cert).1
                    ((rawLocalPoolLit isCert in0 cert).2.1 / 4 + nr.a0.toNat + 1)
                    (nr.a1.toNat - 1) selfId.toNat := by
                  have h1 := hrp1 hrpEq1
                  rw [ha0p1_32, hargMod] at h1
                  simpa only [Nat.add_assoc] using h1
                (try c0_hstraight); refine ld_a0 nr hmNode (ld_yoff yr hmSym ?_)
                have hptrs := sym_app_ptrs_eq' (a0 := nr.a0) (argOff := yr.arg_pool_off)
                  hlpB.2.2.1 hsymP.2.2.1
                (try c0_hstraight); apply wp_call_of_spec; dsimp only [vals, Arg.val, lift2]
                apply hAppArgs
                have ht1 : (rawLocalPoolLit isCert in0 cert).1 =
                    (if isCert then cert else in0) := by
                  cases isCert <;> rfl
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
                        selfId.toNat := by
                    rw [← ht1]; exact hplt j hj
                  refine ⟨Nat.lt_trans hcidLt hselfLt, hprev _ hcidLt, ?_⟩
                  rw [← hsymP.2.1]; dsimp only [yr] at harEq; exact hsymP.2.2.2.2.2.2 j (by omega)
                · c0_hstraight
                  refine wp_jnz_ok (by c0_hfast_nogrp_nobound; exact herr0)
                    (fun hrAppB => ?_)
                  have hspArgs := hr1 (r01_eq1_of_nz hr01 hrAppB)
                  obtain ⟨RsBuf, hmSBuf, hsFit⟩ :=
                    sym_pool_buf_focus hdag hhm.elim hsymP.1 hsymP.2.1
                  c0_hstraight; refine wp_loop_inv_same (ts := [i32])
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
                      c0_hfast_nogrp_nobound
                      exact hJ0 (0#32, ())
                        ⟨Nat.zero_le _, fun k hk => absurd hk (Nat.not_lt_zero k)⟩)
                    (fun _ (j, ()) ⟨hjLe, harrPre⟩ ih => ?_)
                  c0_hstraight; refine wp_jnz_split' (fun hjLtB => ?_) (fun hjGeB => ?_)
                  · have hjLt : j.toNat < (nr.a1 - (1 : Val i32)).toNat :=
                      bv32_ult_true (by dsimp only [Arg.val] at hjLtB; exact hjLtB)
                    have hjLtArg : j.toNat < nr.a1.toNat - 1 := by rwa [← hargMod]
                    (try c0_hstraight); refine ld_yoff yr hmSym ?_
                    have hsOffJ := bv64_sw32_add_toNat yr.arg_pool_off j
                    (try c0_hstraight); apply wp_call_of_spec; dsimp only [vals, Arg.val, lift2]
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
                    (try c0_hstraight); refine ld_pns hmPh ?_
                    (try c0_hstraight); apply wp_call_of_spec; dsimp only [vals, Arg.val, lift2]
                    apply hSortPk
                    refine ⟨isCert, in0, cert, R, hdag, rfl, by rw [hdomMod]; exact hdomLt,
                      hhm.elim, ?_⟩
                    rw [hdomMod]; c0_hstraight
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
                        c0_hfast_nogrp_nobound
                        refine ih (j + 1#32, ()) (by dsimp only; rw [hj1]; omega)
                          ⟨by rw [hj1]; omega, fun k hk => ?_⟩
                        rw [hj1] at hk
                        by_cases hkj : k = j.toNat
                        · subst hkj; exact hjArr
                        · exact harrPre k (by omega))
                      (fun _ hJDom => by
                        refine wp_jnz_split' (fun _ => ?_) (fun hne4B => by
                          have hne4 := of_decide_eq_false
                            (by dsimp [Arg.val, liftCmp, CmpOp.evalBits, lift2] at hne4B
                                exact hne4B)
                          c0_hfast_nogrp_nobound; exact hJDom (fun h4 => absurd h4 hne4))
                        (try c0_hstraight); refine ld_a0 nr hmNode ?_
                        have ha0p1J :
                            (BitVec.setWidth 64 nr.a0 + (1 : Val i64) +
                              BitVec.setWidth 64 j).toNat = nr.a0.toNat + 1 + j.toNat := by
                          have ha1 := bv64_sw32_add_c_toNat nr.a0 (c := 1) (by decide)
                          have := nr.a0.isLt; have := j.isLt; dsimp only [isCert] at hlocNP
                          have := locNP.isLt
                          change (BitVec.setWidth 64 nr.a0 + BitVec.ofNat 64 1 +
                            BitVec.setWidth 64 j).toNat = _
                          rw [bv64_add_toNat (by rw [ha1, bv32_setWidth64_toNat]; omega),
                            ha1, bv32_setWidth64_toNat]
                        (try c0_hstraight); apply wp_call_of_spec; dsimp only [vals, Arg.val, lift2]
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
                        (try c0_hstraight); apply wp_call_of_spec; dsimp only [vals, Arg.val, lift2]
                        apply hAddr
                        refine ⟨isCert, in0, cert, R, hdag,
                          by rw [hcidMod]; exact Nat.lt_trans hcidLtSelf hselfLt, hhm.elim, ?_⟩
                        rw [hcidMod]
                        obtain ⟨Rcn, hmCn⟩ :=
                          focus_rawNodeRec hdag (Nat.lt_trans hcidLtSelf hselfLt) hhm.elim
                        let cnr := rawNodeRec in0 cert cid
                        (try c0_hstraight); refine ld_sid cnr hmCn ?_; c0_hstraight
                        refine wp_jnz_ok (by c0_hfast_nogrp_nobound; exact herr0)
                          (fun hcsidB => by
                            have hcsidEq : cnr.sort_id.toNat = domSid :=
                              (congrArg BitVec.toNat (eq_of_bne_arg hcsidB)).trans hdomMod
                            c0_hfast_nogrp_nobound; exact hJDom (fun _ => hcsidEq)))
                  · have hjGe : (nr.a1 - (1 : Val i32)).toNat ≤ j.toNat :=
                      bv32_ult_false (by dsimp only [Arg.val] at hjGeB; exact hjGeB)
                    have hjEq : j.toNat = nr.a1.toNat - 1 := by omega
                    c0_hfast_nogrp_nobound
                    refine hQ 1#64 (Or.inr rfl) fun _ =>
                      Or.inr ⟨harNe5, hop1, ha1Ge2, ha01Le, hsymLt, hskOk, harEq,
                        rawSortMatchMode_of_exact ⟨hretSp, hretArr⟩, hplt, fun k hk => ?_⟩
                    have hmatch := hspArgs k (by rw [hargMod]; exact hk)
                    rw [← ht1, ← hsymP.2.1] at hmatch
                    have harrK := harrPre k (by dsimp only [nr] at hjEq; omega)
                    exact rawSortMatchMode_of_exact ⟨hmatch, fun h4 => harrK (by rwa [← hmatch])⟩)
              (fun _ hJRet => by
                refine wp_jnz_split' (fun _ => ?_) (fun hne4B => by
                  have hne4 : (rawSortPack in0 cert (probHdrAt in0).toWire.nSorts.toNat
                      yr.ret_sort.toNat >>> 32) ≠ 4#64 := by
                    have h1 := of_decide_eq_false
                      (by dsimp [Arg.val, liftCmp, CmpOp.evalBits, lift2] at hne4B; exact hne4B)
                    rwa [hretSp]
                  c0_hfast_nogrp_nobound; exact hJRet (fun h4 => absurd h4 hne4))
                (try c0_hstraight); refine ld_yret yr hmSym (ld_sid nr hmNode ?_); c0_hstraight
                refine wp_jnz_ok (by c0_hfast_nogrp_nobound; exact herr0)
                  (fun hsidB => by
                    have hsidEq := congrArg BitVec.toNat (eq_of_bne_arg hsidB)
                    c0_hfast_nogrp_nobound; exact hJRet (fun _ => hsidEq))))
          (fun _ hJSK => by
            refine wp_jnz_split' (fun _ => ?_) (fun h0B => by
              have h0 : (yr.kind_arity &&& 0xFF#32) = 0#32 :=
                bne_eq_false_iff_eq.mp (by dsimp only [Arg.val] at h0B; exact h0B)
              c0_hfast_nogrp_nobound; exact hJSK (Or.inl h0))
            c0_hstraight; refine wp_jnz_ok (by c0_hfast_nogrp_nobound; exact herr0) (fun hdtB => ?_)
            have hdt : modeAllowDtQuant mode = true := by
              have hne : (mode &&& 2#64) ≠ 0#64 :=
                of_decide_eq_false (by dsimp only [Arg.val, liftCmp,
                  CmpOp.evalBits] at hdtB; exact hdtB)
              unfold modeAllowDtQuant; exact bne_iff_ne.mpr hne
            c0_hstraight; refine wp_jnz_split' (fun _ => ?_) (fun h2B => by
              have h2 : (yr.kind_arity &&& 0xFF#32) = 2#32 :=
                bne_eq_false_iff_eq.mp (by dsimp only [Arg.val] at h2B; exact h2B)
              c0_hfast_nogrp_nobound; exact hJSK (Or.inr ⟨hdt, Or.inl h2⟩))
            c0_hstraight; refine wp_jnz_ok (by c0_hfast_nogrp_nobound; exact herr0) (fun h3B => by
              have h3 : (yr.kind_arity &&& 0xFF#32) = 3#32 :=
                bne_eq_false_iff_eq.mp (by dsimp only [Arg.val] at h3B; exact h3B)
              c0_hfast_nogrp_nobound; exact hJSK (Or.inr ⟨hdt, Or.inr h3⟩))))
      (fun JS hJS => by
        (try c0_hstraight); refine ld_pnsy hmPh ?_; c0_hstraight
        refine wp_jnz_split' (fun hltB => ?_) (fun hgeB => ?_)
        · have hltP : symId < (probHdrAt in0).toWire.nSyms.toNat := by
            have h1 := bv32_ult_true (by dsimp only [Arg.val] at hltB; exact hltB)
            rwa [show (BitVec.ofNat 32 symId).toNat = symId from hsymMod] at h1
          have hsymF : symIsC = false := decide_eq_false (Nat.not_le.mpr hltP)
          (try c0_hstraight); refine ld_pns hmPh ?_
          (try c0_hstraight); apply wp_call_of_spec; dsimp only [vals, Arg.val, lift2];
            apply hPoolBase
          refine ⟨(isCertW != 0#32), in0, cert, R, hdag, fun h => absurd rfl h, hhm.elim, ?_⟩
          c0_hfast_nogrp_nobound
          have hsa := prob_sym_addr_eq in0Ptr certPtr (cert := cert) (sidW := BitVec.ofNat 32 symId)
            (by rwa [show (BitVec.ofNat 32 symId).toNat = symId from hsymMod])
          rw [show (BitVec.ofNat 32 symId).toNat = symId from hsymMod] at hsa
          exact hJS (_, _) m' ⟨rfl, hsa, by rw [hsymF]; rfl⟩
        · have hgeP : (probHdrAt in0).toWire.nSyms.toNat ≤ symId := by
            have h1 := bv32_ult_false (by dsimp only [Arg.val] at hgeB; exact hgeB)
            rwa [show (BitVec.ofNat 32 symId).toNat = symId from hsymMod] at h1
          have hsymT : symIsC = true := decide_eq_true hgeP
          have hc : (isCertW != 0#32) = true := hsymP.1 hsymT
          have hcertB := hdag.2.2; simp only [hc, ↓reduceIte] at hcertB
          have hmCh := bytes_focus_certHdr hcertB.1.1
            (by have := hcertB.2.1; omega) (cpcBufs_cert hc hhm.elim)
          (try c0_hstraight); refine ld_cns hmCh (ld_pnsy hmPh ?_)
          (try c0_hstraight); apply wp_call_of_spec; dsimp only [vals, Arg.val, lift2];
            apply hPoolBase
          refine ⟨(isCertW != 0#32), in0, cert, R, hdag, fun _ => hc, hhm.elim, ?_⟩
          c0_hfast_nogrp_nobound
          have hsa := cert_sym_addr_eq in0Ptr certPtr (cert := cert) (sidW := BitVec.ofNat 32 symId)
            (by rwa [show (BitVec.ofNat 32 symId).toNat = symId from hsymMod])
          rw [show (BitVec.ofNat 32 symId).toNat = symId from hsymMod] at hsa
          exact hJS (_, _) m' ⟨rfl, hsa, by rw [hsymT]; rfl⟩)

end LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Validate
