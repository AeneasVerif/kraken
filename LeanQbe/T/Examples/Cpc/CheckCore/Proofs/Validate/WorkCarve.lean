/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Cpc.Wire.Format
public import LeanQbe.T.Examples.Cpc.Wire.Opcodes
public import LeanQbe.T.Examples.Cpc.Wire.Decode
public import LeanQbe.T.Examples.Cpc.Wire.Wf
public import LeanQbe.T.Examples.Cpc.Dag.View
public import LeanQbe.T.Examples.Cpc.CheckCore.Src.Header
public import LeanQbe.T.Examples.Cpc.CheckCore.Src.HeaderLemmas
public import LeanQbe.T.Examples.Cpc.CheckCore.Src.Validate
public import LeanQbe.T.Examples.Cpc.CheckCore.Spec.Core
public import LeanQbe.T.Examples.Cpc.CheckCore.Spec.Inv
public import LeanQbe.T.Examples.Cpc.CheckCore.Spec.Validate
public import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.SpecMeta
public import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Validate.Base
public import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Validate.NodeLit
public import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Validate.DecodeProj
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.RegionBytes
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.Std.BytesU32
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
import LeanQbe.T.Logic.FrameCalcExt.StateLens
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalcExt.StateLens

/-!
# Workspace Carve/Collapse & Step Helper WP Proofs (`Cpc.Proofs.Validate.WorkCarve`)

Proves `<= std3` (`set_option framecalc.check true`, `0` `maxHeartbeats` bumps):
1. `O(1)` `bytes`-slice load/store steppers for 64B/128B records (`CpcProbHdr`, `CpcCertHdr`,
   `CpcState`), `WorkLayout` arithmetic, `region_carve_cpcWork`, and `cpcWork_collapse_region`.
2. `rawValidStepOpc_eq_isSome` (`rawValidStepOpc u.toNat = (StepOp.ofUInt16? u).isSome`).
3. WP soundness theorems for:
   - `cpc_valid_step_opc`
   - `cpc_is_implies_node`
   - `cpc_check_step_prems`
   - `cpc_carve_work`
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Validate

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC
open LeanQbe.T.FC.RegionBytes LeanQbe.T.FC.Index64 LeanQbe.T.FC.BytesU32 LeanQbe.T.FC.Ext
open LeanQbe.T.Examples.Cpc.Wire LeanQbe.T.Examples.Cpc.Dag LeanQbe.T.Examples.Cpc.CheckCore.Src
open LeanQbe.T.Examples.Cpc.CheckCore.Src.Validate LeanQbe.T.Examples.Cpc.CheckCore.Spec
open LeanQbe.T.Examples.Cpc.CheckCore.Spec.Validate LeanQbe.T.Examples.Cpc.CheckCore.Proofs
open scoped LeanQbe.T.FC

/-! ## 1. `O(1)` `bytes`-Slice Load & Store Steppers for Wide Records (`64B` / `128B`) -/
public theorem wp_jnz_split' {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {c : Arg Val .bool} {e1 e2 : Expr Val Cont rs} (ht : c.val = true → wp Γ Q X e1 m)
    (hf : c.val = false → wp Γ Q X e2 m) :
    wp Γ Q X (.jnz c e1 e2) m := by
  rw [wp_jnz]; exact ⟨ht, hf⟩
public theorem wp_load_bytes_zero {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost}
    {n b : Nat} {base : BitVec 64} {bs : List UInt8} {R : Mem 64 → Prop} {m : Mem 64}
    {a : Arg Val i64} {v : BitVec n} {k : Val (.bits n) → Expr Val Cont rs}
    (htb : (Ty.bits n).bytes = b) (hbLe : b ≤ 2 ^ 64)
    (hm : (bytes base bs ⋆ R) m) (ha : a.val = base)
    (hlen : b ≤ bs.length) (hfit : bs.length ≤ 2 ^ 64) (hslice : bs.take b = Int.toBytes b v.toInt)
    (hk : wp Γ Q X (k v) m) :
    wp Γ Q X (.load (.bits n) a k) m := by
  have hm1 := hm
  rw [bytes_prefix base bs b hlen hfit, hslice, ← htb, sep_assoc] at hm1
  refine FC.C0Stepper.wp_load_of Γ Q X (.bits n) a k m v ?_ hk
  rw [ha]
  exact FC.C0Stepper.loadVal_toBytes_bv_of_sep hm1 (htb ▸ hbLe)

public theorem wp_load_bytes_off {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost}
    {n b : Nat} {base : BitVec 64} {bs : List UInt8} {R : Mem 64 → Prop} {m : Mem 64}
    {a : Arg Val i64} (off : Nat) {v : BitVec n} {k : Val (.bits n) → Expr Val Cont rs}
    (htb : (Ty.bits n).bytes = b) (hbLe : b ≤ 2 ^ 64)
    (hm : (bytes base bs ⋆ R) m) (ha : a.val = base + BitVec.ofNat 64 off)
    (hlen : off + b ≤ bs.length) (hfit : bs.length ≤ 2 ^ 64)
    (hslice : (bs.drop off).take b = Int.toBytes b v.toInt) (hk : wp Γ Q X (k v) m) :
    wp Γ Q X (.load (.bits n) a k) m := by
  have hm1 := hm
  rw [bytes_slice base bs off b hlen hfit, hslice, ← htb, sep_assoc] at hm1
  refine FC.C0Stepper.wp_load_of Γ Q X (.bits n) a k m v ?_ hk
  rw [ha]
  exact FC.C0Stepper.loadVal_toBytes_bv_of_sep hm1 (htb ▸ hbLe)

public theorem wp_store_bytes_zero {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost}
    {n b : Nat} {base : BitVec 64} {bs bs' : List UInt8} {R : Mem 64 → Prop} {m : Mem 64}
    {v : Arg Val (.bits n)} {a : Arg Val i64} {cont : Expr Val Cont rs}
    (hn : n = 8 * b) (htb : (Ty.bits n).bytes = b) (hbLe : b ≤ 2 ^ 64)
    (hm : (bytes base bs ⋆ R) m) (ha : a.val = base)
    (hlen : b ≤ bs.length) (hfit : bs.length ≤ 2 ^ 64)
    (hset : Int.toBytes b v.val.toInt ++ bs.drop b = bs')
    (hcont : ∀ m', (bytes base bs' ⋆ R) m' → wp Γ Q X cont m') :
    wp Γ Q X (.store v a cont) m := by
  have hm1 := hm
  rw [bytes_prefix base bs b hlen hfit, sep_assoc] at hm1
  have htakeLen : (bs.take b).length = b := List.length_take_of_le hlen
  have hok : storeOk m (.bits n) a.val := by
    rw [ha]; exact FC.C0Stepper.storeOk_of_sep hm1 (htakeLen.trans htb.symm) (htb ▸ hbLe)
  refine FC.C0Stepper.wp_store_bits_of Γ Q X n b v a cont m hn hok ?_
  apply hcont
  rw [ha, ← hset, bytes_prefix_replace base bs (Int.toBytes b v.val.toInt) b hlen
    (Int.toBytes_length _ _) hfit, sep_assoc]
  exact Mem.storeInt_sep base b (bs.take b) _ m ⟨hm1, htakeLen⟩ v.val.toInt

private theorem wp_store_bytes_off {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost}
    {n b : Nat} {base : BitVec 64} {bs bs' : List UInt8} {R : Mem 64 → Prop} {m : Mem 64}
    {v : Arg Val (.bits n)} {a : Arg Val i64} (off : Nat) {cont : Expr Val Cont rs}
    (hn : n = 8 * b) (htb : (Ty.bits n).bytes = b) (hbLe : b ≤ 2 ^ 64)
    (hm : (bytes base bs ⋆ R) m) (ha : a.val = base + BitVec.ofNat 64 off)
    (hlen : off + b ≤ bs.length) (hfit : bs.length ≤ 2 ^ 64)
    (hset : bs.take off ++ Int.toBytes b v.val.toInt ++ bs.drop (off + b) = bs')
    (hcont : ∀ m', (bytes base bs' ⋆ R) m' → wp Γ Q X cont m') :
    wp Γ Q X (.store v a cont) m := by
  have hm1 := hm
  rw [bytes_slice base bs off b hlen hfit, sep_assoc] at hm1
  have hsliceLen : ((bs.drop off).take b).length = b :=
    List.length_take_of_le (List.length_drop.symm ▸ Nat.le_sub_of_add_le' hlen)
  have hok : storeOk m (.bits n) a.val := by
    rw [ha]; exact FC.C0Stepper.storeOk_of_sep hm1 (hsliceLen.trans htb.symm) (htb ▸ hbLe)
  refine FC.C0Stepper.wp_store_bits_of Γ Q X n b v a cont m hn hok ?_
  apply hcont
  rw [ha, ← hset, bytes_slice_replace base bs (Int.toBytes b v.val.toInt) off b hlen
    (Int.toBytes_length _ _) hfit, sep_assoc]
  exact Mem.storeInt_sep (base + BitVec.ofNat 64 off) b ((bs.drop off).take b) _ m
    ⟨hm1, hsliceLen⟩ v.val.toInt

public theorem wp_load_state_0 {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost}
    {base : BitVec 64} {st : CpcState} {R : Mem 64 → Prop} {m : Mem 64}
    {a : Arg Val i64} {k : Val i64 → Expr Val Cont rs}
    (hm : (bytes base st.toBytes ⋆ R) m) (ha : a.val = base)
    (hk : wp Γ Q X (k st.in0_ptr) m) : wp Γ Q X (.load i64 a k) m :=
  wp_load_bytes_zero rfl (by decide) hm ha (by rw [st.toBytes_length]; decide)
    (by rw [st.toBytes_length]; decide) st.slice_in0_ptr hk

public theorem wp_load_state_u64 {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost}
    {base : BitVec 64} {st : CpcState} {R : Mem 64 → Prop} {m : Mem 64}
    {a : Arg Val i64} (off : Nat) {v : BitVec 64} {k : Val i64 → Expr Val Cont rs}
    (hm : (bytes base st.toBytes ⋆ R) m) (ha : a.val = base + BitVec.ofNat 64 off)
    (hb : off + 8 ≤ 128) (hslice : (st.toBytes.drop off).take 8 = Int.toBytes 8 v.toInt)
    (hk : wp Γ Q X (k v) m) : wp Γ Q X (.load i64 a k) m :=
  wp_load_bytes_off off rfl (by decide) hm ha (by rw [st.toBytes_length]; exact hb)
    (by rw [st.toBytes_length]; decide) hslice hk

public theorem wp_load_state_u32 {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost}
    {base : BitVec 64} {st : CpcState} {R : Mem 64 → Prop} {m : Mem 64}
    {a : Arg Val i64} (off : Nat) {v : BitVec 32} {k : Val i32 → Expr Val Cont rs}
    (hm : (bytes base st.toBytes ⋆ R) m) (ha : a.val = base + BitVec.ofNat 64 off)
    (hb : off + 4 ≤ 128) (hslice : (st.toBytes.drop off).take 4 = Int.toBytes 4 v.toInt)
    (hk : wp Γ Q X (k v) m) : wp Γ Q X (.load i32 a k) m :=
  wp_load_bytes_off off rfl (by decide) hm ha (by rw [st.toBytes_length]; exact hb)
    (by rw [st.toBytes_length]; decide) hslice hk

public theorem wp_store_state_0 {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost}
    {base : BitVec 64} {st : CpcState} {R : Mem 64 → Prop} {m : Mem 64}
    {v : Arg Val i64} {a : Arg Val i64} {cont : Expr Val Cont rs}
    (hm : (bytes base st.toBytes ⋆ R) m) (ha : a.val = base)
    (hcont : ∀ m', (bytes base (st.set_in0_ptr v.val).toBytes ⋆ R) m' → wp Γ Q X cont m') :
    wp Γ Q X (.store v a cont) m :=
  wp_store_bytes_zero rfl rfl (by decide) hm ha (by rw [st.toBytes_length]; decide)
    (by rw [st.toBytes_length]; decide) (st.set_in0_ptr_toBytes v.val) hcont

public theorem wp_store_state_u64 {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost}
    {base : BitVec 64} {st st' : CpcState} {R : Mem 64 → Prop} {m : Mem 64}
    {v : Arg Val i64} {a : Arg Val i64} (off : Nat) {cont : Expr Val Cont rs}
    (hm : (bytes base st.toBytes ⋆ R) m) (ha : a.val = base + BitVec.ofNat 64 off)
    (hb : off + 8 ≤ 128)
    (hset : st.toBytes.take off ++ Int.toBytes 8 v.val.toInt ++ st.toBytes.drop (off + 8) =
      st'.toBytes)
    (hcont : ∀ m', (bytes base st'.toBytes ⋆ R) m' → wp Γ Q X cont m') :
    wp Γ Q X (.store v a cont) m :=
  wp_store_bytes_off off rfl rfl (by decide) hm ha (by rw [st.toBytes_length]; exact hb)
    (by rw [st.toBytes_length]; decide) hset hcont

public theorem wp_store_state_u32 {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost}
    {base : BitVec 64} {st st' : CpcState} {R : Mem 64 → Prop} {m : Mem 64}
    {v : Arg Val i32} {a : Arg Val i64} (off : Nat) {cont : Expr Val Cont rs}
    (hm : (bytes base st.toBytes ⋆ R) m) (ha : a.val = base + BitVec.ofNat 64 off)
    (hb : off + 4 ≤ 128)
    (hset : st.toBytes.take off ++ Int.toBytes 4 v.val.toInt ++ st.toBytes.drop (off + 4) =
      st'.toBytes)
    (hcont : ∀ m', (bytes base st'.toBytes ⋆ R) m' → wp Γ Q X cont m') :
    wp Γ Q X (.store v a cont) m :=
  wp_store_bytes_off off rfl rfl (by decide) hm ha (by rw [st.toBytes_length]; exact hb)
    (by rw [st.toBytes_length]; decide) hset hcont

public theorem wp_load_hdr64_u32 {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost}
    {base : BitVec 64} {bs : List UInt8} {R : Mem 64 → Prop} {m : Mem 64}
    {a : Arg Val i64} (off : Nat) {v : BitVec 32} {k : Val i32 → Expr Val Cont rs}
    (hm : (bytes base bs ⋆ R) m) (ha : a.val = base + BitVec.ofNat 64 off)
    (hlen : bs.length = 64) (hb : off + 4 ≤ 64)
    (hslice : (bs.drop off).take 4 = Int.toBytes 4 v.toInt)
    (hk : wp Γ Q X (k v) m) : wp Γ Q X (.load i32 a k) m :=
  wp_load_bytes_off off rfl (by decide) hm ha (by rw [hlen]; exact hb)
    (by rw [hlen]; decide) hslice hk

/-! ## 2. `WorkLayout` Arithmetic, `region_carve_cpcWork`, and `cpcWork_collapse_region` -/

private theorem align8_mul8 (b : Nat) : Wire.align8 (b * 8) = b * 8 := by
  dsimp only [Wire.align8]
  rw [Nat.mul_comm b 8, Nat.mul_add_div (by decide : 0 < 8),
    show 7 / 8 = 0 from rfl, Nat.add_zero, Nat.mul_comm]

private theorem mul4_sub_div4 {a b : Nat} (ha : a % 8 = 0) (hb : b % 8 = 0) :
    4 * ((b - a) / 4) = b - a := by
  have h8 {x : Nat} (hx : x % 8 = 0) : x = 4 * (2 * (x / 8)) := by
    rw [← Nat.mul_assoc, show 4 * 2 = 8 from rfl, Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hx)]
  rw [h8 ha, h8 hb, ← Nat.mul_sub_left_distrib, Nat.mul_div_right _ (by decide)]

private theorem le_sub_div4_of_add_le {a b n : Nat} (h : a + 4 * n ≤ b) : n ≤ (b - a) / 4 :=
  (Nat.le_div_iff_mul_le (by decide : 0 < 4)).mpr (Nat.mul_comm 4 n ▸ Nat.le_sub_of_add_le' h)

private theorem workTotal_lt_2_40 {s0 s1 s2 s3 a b c d : Nat}
    (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) (hc : c < 2 ^ 32) (hd : d < 2 ^ 32)
    (h0 : s0 ≤ 128 + 4 * a + 7) (h1 : s1 = s0 + 4 * (2 * b))
    (h2 : s2 ≤ s1 + 4 * c + 7) (h3 : s3 ≤ s2 + d + 7) : s3 < 2 ^ 40 := by
  have h0' := Nat.le_trans h0 (Nat.add_le_add_right
    (Nat.add_le_add_left (Nat.mul_le_mul_left 4 (Nat.le_of_lt ha)) _) _)
  have h1' := h1 ▸ Nat.add_le_add h0'
    (Nat.mul_le_mul_left 4 (Nat.mul_le_mul_left 2 (Nat.le_of_lt hb)))
  have h2' := Nat.le_trans h2 (Nat.add_le_add_right
    (Nat.add_le_add h1' (Nat.mul_le_mul_left 4 (Nat.le_of_lt hc))) _)
  exact Nat.lt_of_le_of_lt
    (Nat.le_trans h3 (Nat.add_le_add_right (Nat.add_le_add h2' (Nat.le_of_lt hd)) _)) (by decide)

private theorem ptr_add_fit {p : BitVec 64} {off len lim : Nat}
    (hfit : p.toNat + lim < 2 ^ 64) (hle : off + len ≤ lim) :
    (p + BitVec.ofNat 64 off).toNat + len < 2 ^ 64 := by
  have hoffLe := Nat.le_trans (Nat.le_add_right _ _) hle
  have hoffLt := Nat.lt_of_le_of_lt (Nat.le_trans hoffLe (Nat.le_add_left _ _)) hfit
  have hpoLt := Nat.lt_of_le_of_lt (Nat.add_le_add_left hoffLe _) hfit
  rw [bv64_add_toNat (by rw [bv64_ofNat_toNat_of_lt hoffLt]; exact hpoLt),
    bv64_ofNat_toNat_of_lt hoffLt, Nat.add_assoc]
  exact Nat.lt_of_le_of_lt (Nat.add_le_add_left hle _) hfit

public theorem workLayout_props (nProbNodes : Nat) (ch : CertHeader)
    (hn : nProbNodes + ch.nNodesX.toNat < 2 ^ 32) :
    let wl := computeWorkLayout nProbNodes ch
    let totNodes := nProbNodes + ch.nNodesX.toNat
    wl.factOff = 128 ∧
    wl.factOff ≤ wl.scopeOff ∧
    wl.scopeOff = Wire.align8 (128 + 4 * ch.nSteps.toNat) ∧
    4 * cpcFactCap wl = wl.scopeOff - wl.factOff ∧
    ch.nSteps.toNat ≤ cpcFactCap wl ∧
    wl.markOff = wl.scopeOff + 4 * (2 * ch.maxDepth.toNat) ∧
    wl.markOff ≤ wl.scratchOff ∧
    wl.scratchOff = Wire.align8 (wl.markOff + 4 * totNodes) ∧
    4 * cpcMarkCap wl = wl.scratchOff - wl.markOff ∧
    totNodes ≤ cpcMarkCap wl ∧
    wl.totalBytes = Wire.align8 (wl.scratchOff + ch.scratchBytes.toNat) ∧
    wl.scratchOff ≤ wl.totalBytes ∧
    wl.totalBytes < 2 ^ 40 := by
  dsimp only [computeWorkLayout, cpcFactCap, cpcMarkCap, cpcStateHeaderBytes, scopeEntryBytes]
  have hns : ch.nSteps.toNat < 2 ^ 32 := ch.nSteps.toBitVec.isLt
  have hmd : ch.maxDepth.toNat < 2 ^ 32 := ch.maxDepth.toBitVec.isLt
  have hsb : ch.scratchBytes.toNat < 2 ^ 32 := ch.scratchBytes.toBitVec.isLt
  have hmkEq : Wire.align8 (Wire.align8 (128 + ch.nSteps.toNat * 4) + ch.maxDepth.toNat * 8) =
      Wire.align8 (128 + ch.nSteps.toNat * 4) + 4 * (2 * ch.maxDepth.toNat) := by
    rw [align8_add_of_mod8 (Wire.align8_mod _), align8_mul8, Nat.mul_comm _ 8,
      show (8 : Nat) = 4 * 2 from rfl, Nat.mul_assoc]
  have hmk8 : (Wire.align8 (128 + ch.nSteps.toNat * 4) + 4 * (2 * ch.maxDepth.toNat)) % 8 = 0 :=
    hmkEq ▸ Wire.align8_mod _
  rw [hmkEq]
  refine ⟨rfl, Nat.le_trans (Nat.le_add_right _ _) (Wire.align8_ge _),
    by rw [Nat.mul_comm ch.nSteps.toNat 4],
    mul4_sub_div4 (by decide) (Wire.align8_mod _),
    le_sub_div4_of_add_le (by rw [Nat.mul_comm 4 ch.nSteps.toNat]; exact Wire.align8_ge _),
    rfl, Nat.le_trans (Nat.le_add_right _ _) (Wire.align8_ge _),
    by rw [Nat.mul_comm (nProbNodes + ch.nNodesX.toNat) 4],
    mul4_sub_div4 hmk8 (Wire.align8_mod _),
    le_sub_div4_of_add_le (by
      rw [Nat.mul_comm 4 (nProbNodes + ch.nNodesX.toNat)]; exact Wire.align8_ge _),
    rfl, Nat.le_trans (Nat.le_add_right _ _) (Wire.align8_ge _),
    workTotal_lt_2_40 hns hmd hn hsb
      (by rw [Nat.mul_comm 4 ch.nSteps.toNat]; exact Nat.div_mul_le_self _ 8) rfl
      (by rw [Nat.mul_comm 4 (nProbNodes + ch.nNodesX.toNat)]; exact Nat.div_mul_le_self _ 8)
      (Nat.div_mul_le_self _ 8)⟩

private theorem workLayout_carve_bounds {workPtr : BitVec 64} {workLen nProbNodes : Nat}
    {ch : CertHeader} {wl : WorkLayout}
    (hn : nProbNodes + ch.nNodesX.toNat < 2 ^ 32) (hfit : workPtr.toNat + workLen < 2 ^ 64)
    (hwl : computeWorkLayout nProbNodes ch = wl) (hlen : wl.totalBytes ≤ workLen) :
    workLen ≤ 2 ^ 64 ∧ wl.factOff = 128 ∧ wl.factOff ≤ workLen ∧
    wl.scopeOff ≤ workLen ∧ wl.markOff ≤ workLen ∧ wl.scratchOff ≤ workLen ∧
    wl.factOff + 4 * cpcFactCap wl = wl.scopeOff ∧
    wl.markOff = wl.scopeOff + 4 * (2 * ch.maxDepth.toNat) ∧
    wl.markOff + 4 * cpcMarkCap wl = wl.scratchOff ∧
    4 * cpcFactCap wl ≤ workLen ∧ 4 * (2 * ch.maxDepth.toNat) ≤ workLen ∧
    4 * cpcMarkCap wl ≤ workLen := by
  have hwp := workLayout_props nProbNodes ch hn
  dsimp only at hwp; rw [hwl] at hwp
  rcases hwp with ⟨hfOff, hfLeSc, _, hfCapEq, _, hmkOff, hmkLeScr, _, hmCapEq, _, _, hscrLeTot, _⟩
  have hwLe := Nat.le_of_lt (Nat.lt_of_le_of_lt (Nat.le_add_left _ _) hfit)
  have hscrLeW := Nat.le_trans hscrLeTot hlen
  have hmkLeW := Nat.le_trans hmkLeScr hscrLeW
  have hscLeW := Nat.le_trans (hmkOff ▸ Nat.le_add_right _ _) hmkLeW
  exact ⟨hwLe, hfOff, Nat.le_trans hfLeSc hscLeW, hscLeW, hmkLeW, hscrLeW,
    by rw [hfCapEq, Nat.add_sub_of_le hfLeSc], hmkOff,
    by rw [hmCapEq, Nat.add_sub_of_le hmkLeScr],
    Nat.le_trans (hfCapEq ▸ Nat.sub_le _ _) hscLeW,
    Nat.le_trans (hmkOff ▸ Nat.le_add_left _ _) hmkLeW,
    Nat.le_trans (hmCapEq ▸ Nat.sub_le _ _) hscrLeW⟩

public theorem clearFactsRange_take_zero (xs : List (BitVec 32)) {k : Nat} (hk : k ≤ xs.length) :
    (clearFactsRange xs 0 k).length = xs.length ∧
    (clearFactsRange xs 0 k).take k = List.replicate k 0xFFFFFFFF#32 := by
  refine ⟨by simp [clearFactsRange], List.ext_getElem ?_ fun i h1 h2 => ?_⟩
  · simp [clearFactsRange, hk]
  · simp only [List.length_replicate] at h2
    simp [clearFactsRange, h2]

private theorem zeroU32Prefix_take (xs : List (BitVec 32)) {k : Nat} (hk : k ≤ xs.length) :
    (zeroU32Prefix xs k).length = xs.length ∧
    (zeroU32Prefix xs k).take k = List.replicate k 0#32 := by
  refine ⟨by simp [zeroU32Prefix], List.ext_getElem ?_ fun i h1 h2 => ?_⟩
  · simp [zeroU32Prefix, hk]
  · simp only [List.length_replicate] at h2
    simp [zeroU32Prefix, h2]

private theorem region_carve_cpcWork {workPtr : BitVec 64} {workLen : Nat}
    {nProbNodes : Nat} {ch : CertHeader} {R : Mem 64 → Prop} {m : Mem 64}
    (hn : nProbNodes + ch.nNodesX.toNat < 2 ^ 32) (hfit : workPtr.toNat + workLen < 2 ^ 64)
    (hlen : (computeWorkLayout nProbNodes ch).totalBytes ≤ workLen)
    (hm : (region workPtr workLen ⋆ R) m) :
    let wl := computeWorkLayout nProbNodes ch
    ∃ ws : CpcWork,
      ws.fact.length = cpcFactCap wl ∧
      ws.scope.length = 2 * ch.maxDepth.toNat ∧
      ws.mark.length = cpcMarkCap wl ∧
      (CpcWork.At workPtr wl (workLen - wl.scratchOff) ws ⋆ R) m := by
  generalize hwl : computeWorkLayout nProbNodes ch = wl at hlen ⊢
  rcases workLayout_carve_bounds hn hfit hwl hlen with
    ⟨hwLe, hfOff, hfLeW, hscLeW, hmkLeW, hscrLeW, hfSum, hmkOff, hmSum, _, _, _⟩
  rw [region_split_eq (n1 := 128) (n2 := workLen - 128) (Nat.add_sub_of_le (hfOff ▸ hfLeW)) hwLe,
    sep_assoc] at hm
  obtain ⟨st0, hmStB⟩ := CpcState.of_region_frame hm
  rw [← hfOff] at hmStB
  have hm1 : (region (workPtr + BitVec.ofNat 64 wl.factOff) (workLen - wl.factOff) ⋆
      (bytes workPtr st0.toBytes ⋆ R)) m := fperm% hmStB
  obtain ⟨factWs, hfactLen, hm2⟩ :=
    region_carve_array32_frame (cnt := cpcFactCap wl)
      (Nat.le_sub_of_add_le' (hfSum.symm ▸ hscLeW)) (Nat.le_trans (Nat.sub_le _ _) hwLe) hm1
  rw [ptr_add_ofNat_assoc, hfSum, Nat.sub_sub, hfSum] at hm2
  obtain ⟨scopeWs, hscopeLen, hm3⟩ :=
    region_carve_array32_frame (cnt := 2 * ch.maxDepth.toNat)
      (Nat.le_sub_of_add_le' (hmkOff ▸ hmkLeW)) (Nat.le_trans (Nat.sub_le _ _) hwLe) hm2
  rw [ptr_add_ofNat_assoc, ← hmkOff, Nat.sub_sub, ← hmkOff] at hm3
  obtain ⟨markWs, hmarkLen, hm4⟩ :=
    region_carve_array32_frame (cnt := cpcMarkCap wl)
      (Nat.le_sub_of_add_le' (hmSum.symm ▸ hscrLeW)) (Nat.le_trans (Nat.sub_le _ _) hwLe) hm3
  rw [ptr_add_ofNat_assoc, hmSum, Nat.sub_sub, hmSum] at hm4
  refine ⟨CpcWork.mkOf st0 factWs scopeWs markWs, hfactLen, hscopeLen, hmarkLen, ?_⟩
  unfold CpcWork.At Ws.Schema.At Ws.At cpcWorkSchema
  dsimp only [SetLens.toStateLens, Ws.Schema.toSetLens, Ws.Store.get, CpcWork.mkOf,
    List.map, Ws.sepL]
  rw [sep_emp]; fperm hm4

public theorem cpcWork_collapse_region {workPtr : BitVec 64} {workLen : Nat}
    {nProbNodes : Nat} {ch : CertHeader} {ws : CpcWork} {R : Mem 64 → Prop} {m : Mem 64}
    (hn : nProbNodes + ch.nNodesX.toNat < 2 ^ 32) (hfit : workPtr.toNat + workLen < 2 ^ 64)
    (hlen : (computeWorkLayout nProbNodes ch).totalBytes ≤ workLen)
    (hfact : ws.fact.length = cpcFactCap (computeWorkLayout nProbNodes ch))
    (hscope : ws.scope.length = 2 * ch.maxDepth.toNat)
    (hmark : ws.mark.length = cpcMarkCap (computeWorkLayout nProbNodes ch))
    (hm : (CpcWork.At workPtr (computeWorkLayout nProbNodes ch)
      (workLen - (computeWorkLayout nProbNodes ch).scratchOff) ws ⋆ R) m) :
    (region workPtr workLen ⋆ R) m := by
  generalize hwl : computeWorkLayout nProbNodes ch = wl at hlen hfact hmark hm
  rcases workLayout_carve_bounds hn hfit hwl hlen with
    ⟨hwLe, hfOff, _, hscLeW, hmkLeW, hscrLeW, hfSum, hmkOff, hmSum, hf4LeW, hsc4LeW, hm4LeW⟩
  unfold CpcWork.At Ws.Schema.At Ws.At cpcWorkSchema at hm
  dsimp only [SetLens.toStateLens, Ws.Schema.toSetLens, Ws.Store.get, List.map, Ws.sepL] at hm
  rw [sep_emp] at hm
  have hstLen : ws.state.toBytes.length = wl.factOff := hfOff ▸ ws.state.toBytes_length
  have hmM1 : ((((region workPtr wl.factOff ⋆
      region (workPtr + BitVec.ofNat 64 wl.factOff) (4 * cpcFactCap wl)) ⋆
      region (workPtr + BitVec.ofNat 64 wl.scopeOff) (4 * (2 * ch.maxDepth.toNat))) ⋆
      region (workPtr + BitVec.ofNat 64 wl.markOff) (4 * cpcMarkCap wl)) ⋆
      region (workPtr + BitVec.ofNat 64 wl.scratchOff) (workLen - wl.scratchOff) ⋆ R) m := by
    have h0 : ∀ m', bytes workPtr ws.state.toBytes m' → region workPtr wl.factOff m' :=
      fun _ h => hstLen ▸ bytes_to_region h
    have h1 : ∀ m', array (t := i32) (workPtr + BitVec.ofNat 64 wl.factOff) ws.fact m' →
        region (workPtr + BitVec.ofNat 64 wl.factOff) (4 * cpcFactCap wl) m' :=
      fun _ h => array_i32_to_region_len hfact (Nat.le_trans hf4LeW hwLe) h
    have h2 : ∀ m', array (t := i32) (workPtr + BitVec.ofNat 64 wl.scopeOff) ws.scope m' →
        region (workPtr + BitVec.ofNat 64 wl.scopeOff) (4 * (2 * ch.maxDepth.toNat)) m' :=
      fun _ h => array_i32_to_region_len hscope (Nat.le_trans hsc4LeW hwLe) h
    have h3 : ∀ m', array (t := i32) (workPtr + BitVec.ofNat 64 wl.markOff) ws.mark m' →
        region (workPtr + BitVec.ofNat 64 wl.markOff) (4 * cpcMarkCap wl) m' :=
      fun _ h => array_i32_to_region_len hmark (Nat.le_trans hm4LeW hwLe) h
    sep_frame hm using [h0, h1, h2, h3]
  rw [region_merge_of_sum rfl hfSum (Nat.le_trans hscLeW hwLe),
    region_merge_of_sum rfl hmkOff.symm (Nat.le_trans hmkLeW hwLe),
    region_merge_of_sum rfl hmSum (Nat.le_trans hscrLeW hwLe),
    region_merge_of_sum rfl (Nat.add_sub_of_le hscrLeW) hwLe] at hmM1
  exact hmM1

/-! ## 3. `cpc_valid_step_opc` & `rawValidStepOpc` ↔ `StepOp.ofUInt16?` -/

private abbrev stepOp_ofUInt16?_none_of_ge_256 := @StepOp.ofUInt16?_eq_none_of_ge_256

private def stepOpcChunkB (base : Nat) : Bool :=
  (List.range 32).all fun d =>
    let u := UInt16.ofNat (base + d)
    match StepOp.ofUInt16? u with
    | none => !rawValidStepOpc (base + d)
    | some op => rawValidStepOpc (base + d) && (op.toUInt16 == u)

private theorem stepOpc_chunks :
    stepOpcChunkB 0 = true ∧ stepOpcChunkB 32 = true ∧
    stepOpcChunkB 64 = true ∧ stepOpcChunkB 96 = true ∧
    stepOpcChunkB 128 = true ∧ stepOpcChunkB 160 = true ∧
    stepOpcChunkB 192 = true ∧ stepOpcChunkB 224 = true :=
  ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩

private theorem stepOpcChunkB_at {u : UInt16} {base : Nat}
    (hc : stepOpcChunkB base = true) (hlo : base ≤ u.toNat) (hhi : u.toNat < base + 32) :
    match StepOp.ofUInt16? u with
    | none => rawValidStepOpc u.toNat = false
    | some op => rawValidStepOpc u.toNat = true ∧ op.toUInt16 = u := by
  have hsum : base + (u.toNat - base) = u.toNat := Nat.add_sub_of_le hlo
  have hall := (List.all_eq_true.mp hc) (u.toNat - base)
    (List.mem_range.mpr (Nat.lt_of_add_lt_add_left (hsum.symm ▸ hhi)))
  dsimp only [stepOpcChunkB] at hall; rw [hsum, UInt16.ofNat_toNat] at hall
  cases h : StepOp.ofUInt16? u with
  | none =>
    rw [h] at hall; dsimp only at hall ⊢; rwa [Bool.not_eq_true'] at hall
  | some op =>
    rw [h] at hall; simpa only [Bool.and_eq_true, beq_iff_eq] using hall

private theorem stepOpc_lt256_at {u : UInt16} (hlt : u.toNat < 256) :
    match StepOp.ofUInt16? u with
    | none => rawValidStepOpc u.toNat = false
    | some op => rawValidStepOpc u.toNat = true ∧ op.toUInt16 = u := by
  rcases stepOpc_chunks with ⟨c0, c1, c2, c3, c4, c5, c6, c7⟩
  exact if h0 : u.toNat < 32 then stepOpcChunkB_at c0 (Nat.zero_le _) h0
    else if h1 : u.toNat < 64 then stepOpcChunkB_at c1 (Nat.le_of_not_lt h0) h1
    else if h2 : u.toNat < 96 then stepOpcChunkB_at c2 (Nat.le_of_not_lt h1) h2
    else if h3 : u.toNat < 128 then stepOpcChunkB_at c3 (Nat.le_of_not_lt h2) h3
    else if h4 : u.toNat < 160 then stepOpcChunkB_at c4 (Nat.le_of_not_lt h3) h4
    else if h5 : u.toNat < 192 then stepOpcChunkB_at c5 (Nat.le_of_not_lt h4) h5
    else if h6 : u.toNat < 224 then stepOpcChunkB_at c6 (Nat.le_of_not_lt h5) h6
    else stepOpcChunkB_at c7 (Nat.le_of_not_lt h6) hlt

public theorem toUInt16_of_stepOpOfUInt16? {u : UInt16} {op : StepOp}
    (h : StepOp.ofUInt16? u = some op) : op.toUInt16 = u := by
  by_cases hlt : u.toNat < 256
  · have hm := stepOpc_lt256_at hlt; rw [h] at hm; exact hm.2
  · rw [stepOp_ofUInt16?_none_of_ge_256 (Nat.le_of_not_lt hlt)] at h; cases h

public theorem rawValidStepOpc_eq_isSome (u : UInt16) :
    rawValidStepOpc u.toNat = (StepOp.ofUInt16? u).isSome := by
  by_cases hlt : u.toNat < 256
  · have hm := stepOpc_lt256_at hlt
    cases h : StepOp.ofUInt16? u with
    | none => rw [h] at hm; exact hm
    | some op => rw [h] at hm; exact hm.1
  · have hge : 256 ≤ u.toNat := Nat.le_of_not_lt hlt
    have hrawF : rawValidStepOpc u.toNat = false := by
      have nr {a b : Nat} (hb : b < 256) : ¬ a ≤ u.toNat ∨ ¬ u.toNat ≤ b :=
        Or.inr (Nat.not_le_of_gt (Nat.lt_of_lt_of_le hb hge))
      dsimp only [rawValidStepOpc]
      simp only [Bool.or_eq_false_iff, Bool.and_eq_false_iff, decide_eq_false_iff_not]
      exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨nr (by decide), nr (by decide)⟩, nr (by decide)⟩, nr (by decide)⟩,
        nr (by decide)⟩, nr (by decide)⟩, nr (by decide)⟩, nr (by decide)⟩, nr (by decide)⟩,
        nr (by decide)⟩, nr (by decide)⟩, nr (by decide)⟩, nr (by decide)⟩
    rw [hrawF, stepOp_ofUInt16?_none_of_ge_256 hge]; rfl

private theorem rawValidStepOpc_of_or {n : Nat} :
    ((((((((((((0x0001 ≤ n ∧ n ≤ 0x0004) ∨ (0x0010 ≤ n ∧ n ≤ 0x001A)) ∨
      (0x0020 ≤ n ∧ n ≤ 0x003C)) ∨ (0x0040 ≤ n ∧ n ≤ 0x0054)) ∨
      (0x0060 ≤ n ∧ n ≤ 0x0064)) ∨ (0x0070 ≤ n ∧ n ≤ 0x0073)) ∨
      (0x0080 ≤ n ∧ n ≤ 0x0088)) ∨ (0x0090 ≤ n ∧ n ≤ 0x0099)) ∨
      (0x00A0 ≤ n ∧ n ≤ 0x00AC)) ∨ (0x00B0 ≤ n ∧ n ≤ 0x00B3)) ∨
      (0x00C0 ≤ n ∧ n ≤ 0x00CE)) ∨ (0x00D0 ≤ n ∧ n ≤ 0x00D9)) ∨
      (0x00E0 ≤ n ∧ n ≤ 0x00E9) → rawValidStepOpc n = true := by
  dsimp only [rawValidStepOpc]
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]; exact id

private theorem wp_opc_range {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {opc : Val i32} (lo hi : Val i32) {bodies : Tup Cont [[]] → Blocks Val Cont [i64] [[]]}
    (hOk : lo.toNat ≤ opc.toNat ∧ opc.toNat ≤ hi.toNat → Q (1#64, ()) m)
    (hNext : ∀ J, ¬ (lo.toNat ≤ opc.toNat ∧ opc.toNat ≤ hi.toNat) →
      wp Γ Q X (Blocks.get (bodies (J, ())) .here ()) m) :
    wp Γ Q X
      (.group (sig := [[]]) bodies fun j =>
        .let_ ⟨OpCode.cmp .uge i32 .bool (by decide), (Arg.var opc, Arg.imm lo, ())⟩ fun p =>
        .jnz (Arg.var p.fst)
          (.let_ ⟨OpCode.cmp .ule i32 .bool (by decide), (Arg.var opc, Arg.imm hi, ())⟩ fun p =>
           .jnz (Arg.var p.fst) (.ret (Arg.imm 1, ())) (.jump j.fst ()))
          (.jump j.fst ())) m := by
  refine wp_join_same (ts := []) (fun () => ¬ (lo.toNat ≤ opc.toNat ∧ opc.toNat ≤ hi.toNat))
    (fun J () h => hNext J h) (fun _ hJ => ?_)
  fguard_split hlo hloF
  · fguard_split hhi hhiF
    · fsteps_straight; exact hOk ⟨hlo, hhi⟩
    · fsteps_straight; exact hJ () fun h => Nat.not_le_of_gt hhiF h.2
  · fsteps_straight; exact hJ () fun h => Nat.not_le_of_gt hloF h.1

public theorem cpc_valid_step_opc_wp (Γ : Env) :
    ∀ xs m Q X, cpcValidStepOpcSpec xs m Q X → Func.wp Γ cpc_valid_step_opc_body xs m Q X := by
  rintro ⟨opc, ⟨⟩⟩ m Q X hQ
  dsimp only [cpcValidStepOpcSpec] at hQ
  dsimp only [Func.wp, cpc_valid_step_opc_body]
  have h1 : rawValidStepOpc opc.toNat = true → Q (1#64, ()) m := fun h => by rw [h] at hQ; exact hQ
  have h0 : rawValidStepOpc opc.toNat = false → Q (0#64, ()) m := fun h => by rw [h] at hQ; exact hQ
  have hV := fun h => h1 (rawValidStepOpc_of_or h)
  let L := @Or.inl; let R := @Or.inr
  refine wp_opc_range 0x0001#32 0x0004#32
    (fun h => hV (L (L (L (L (L (L (L (L (L (L (L (L h))))))))))))) fun _ hnot1 => ?_
  refine wp_opc_range 0x0010#32 0x001A#32
    (fun h => hV (L (L (L (L (L (L (L (L (L (L (L (R h))))))))))))) fun _ hnot2 => ?_
  refine wp_opc_range 0x0020#32 0x003C#32
    (fun h => hV (L (L (L (L (L (L (L (L (L (L (R h)))))))))))) fun _ hnot3 => ?_
  refine wp_opc_range 0x0040#32 0x0054#32
    (fun h => hV (L (L (L (L (L (L (L (L (L (R h))))))))))) fun _ hnot4 => ?_
  refine wp_opc_range 0x0060#32 0x0064#32
    (fun h => hV (L (L (L (L (L (L (L (L (R h)))))))))) fun _ hnot5 => ?_
  refine wp_opc_range 0x0070#32 0x0073#32
    (fun h => hV (L (L (L (L (L (L (L (R h))))))))) fun _ hnot6 => ?_
  refine wp_opc_range 0x0080#32 0x0088#32
    (fun h => hV (L (L (L (L (L (L (R h)))))))) fun _ hnot7 => ?_
  refine wp_opc_range 0x0090#32 0x0099#32
    (fun h => hV (L (L (L (L (L (R h))))))) fun _ hnot8 => ?_
  refine wp_opc_range 0x00A0#32 0x00AC#32
    (fun h => hV (L (L (L (L (R h)))))) fun _ hnot9 => ?_
  refine wp_opc_range 0x00B0#32 0x00B3#32
    (fun h => hV (L (L (L (R h))))) fun _ hnot10 => ?_
  refine wp_opc_range 0x00C0#32 0x00CE#32
    (fun h => hV (L (L (R h)))) fun _ hnot11 => ?_
  refine wp_opc_range 0x00D0#32 0x00D9#32 (fun h => hV (L (R h))) fun _ hnot12 => ?_
  have hFalseOf (hnot13 : ¬ (0x00E0 ≤ opc.toNat ∧ opc.toNat ≤ 0x00E9)) : Q (0#64, ()) m := by
    have na {a b : Nat} (h : ¬ (a ≤ opc.toNat ∧ opc.toNat ≤ b)) :
        ¬ a ≤ opc.toNat ∨ ¬ opc.toNat ≤ b :=
      if ha : a ≤ opc.toNat then Or.inr fun hb => h ⟨ha, hb⟩ else Or.inl ha
    apply h0; dsimp only [rawValidStepOpc]
    simp only [Bool.or_eq_false_iff, Bool.and_eq_false_iff, decide_eq_false_iff_not]
    exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨na hnot1, na hnot2⟩, na hnot3⟩, na hnot4⟩, na hnot5⟩, na hnot6⟩,
      na hnot7⟩, na hnot8⟩, na hnot9⟩, na hnot10⟩, na hnot11⟩, na hnot12⟩, na hnot13⟩
  fguard_split hlo hloF
  · fguard_split hhi hhiF
    · fsteps_straight; exact hV (R ⟨hlo, hhi⟩)
    · fsteps_straight; exact hFalseOf fun h => Nat.not_le_of_gt hhiF h.2
  · fsteps_straight; exact hFalseOf fun h => Nat.not_le_of_gt hloF h.1

/-! ## 4. `cpc_is_implies_node` & `cpc_check_step_prems` WP Proofs -/

private theorem isImpliesNodeB_eq_raw {p : Prob} {rom : List UInt8} {c : Cert}
    {in0 cert : List UInt8} {tid lhs rhs : BitVec 32} (hsp : splitIn0 in0 = some (p, rom))
    (hdc : decodeCert cert = some c) (htid : tid.toNat < p.nodes.size + c.nodesX.size) :
    let nr := rawNodeRec in0 cert tid.toNat
    isImpliesNodeB p c (UInt32.ofBitVec tid) (UInt32.ofBitVec lhs) (UInt32.ofBitVec rhs) =
      (nr.op_ar == 0x0002000C#32 && nr.a0 == lhs && nr.a1 == rhs) := by
  dsimp only
  have hwire := rawNodeRec_toWire?_of_decode hsp hdc htid
  unfold isImpliesNodeB; dsimp only
  change (match ({ prob := p, cert := c } : DagView).nodeRec? tid.toNat with
    | some r => r.op == NodeOp.implies.toUInt16 && r.ar == ArityCode.inline2 &&
        r.a0 == UInt32.ofBitVec lhs && r.a1 == UInt32.ofBitVec rhs
    | none => false) = _
  have hsome : ∃ r : NodeRec, ({ prob := p, cert := c } : DagView).nodeRec? tid.toNat = some r := by
    unfold DagView.nodeRec?
    by_cases h1 : tid.toNat < p.nodes.size
    · simp [h1]
    · simp [h1, Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt h1) htid]
  rcases hsome with ⟨r, hr⟩
  rw [hr] at hwire ⊢; dsimp only
  unfold CpcNodeRec.toWire? NodeRec.ofRaw? at hwire
  simp only [bind, Option.bind] at hwire
  cases har : ArityCode.ofUInt16?
      (((UInt32.ofBitVec (rawNodeRec in0 cert tid.toNat).op_ar) >>> 16).toUInt16) with
  | none => rw [har] at hwire; cases hwire
  | some ar =>
    rw [har] at hwire; simp only [Option.some.injEq] at hwire; rw [← hwire]; dsimp only
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.and_eq_true, beq_iff_eq, arityCode_beq_iff, UInt32.ofBitVec.injEq]
    constructor
    · rintro ⟨⟨⟨hop, har2⟩, ha0⟩, ha1⟩
      subst har2; refine ⟨⟨?_, ha0⟩, ha1⟩
      let w := (rawNodeRec in0 cert tid.toNat).op_ar
      have harBv : BitVec.setWidth 16 (w >>> 16) = 2#16 := by
        simpa [w, UInt32.toBitVec_toUInt16, UInt32.toBitVec_shiftRight, BitVec.ushiftRight_eq']
          using congrArg UInt16.toBitVec
            (show (((UInt32.ofBitVec w) >>> 16).toUInt16) = 2 from
              (toUInt16_of_arityCodeOfUInt16? har).symm)
      have hlo : w.toNat % 65536 = 12 := by
        simpa [w, BitVec.toNat_setWidth] using congrArg BitVec.toNat
          (show BitVec.setWidth 16 w = 0x000C#16 from congrArg UInt16.toBitVec hop)
      have hhi : (w.toNat / 65536) % 65536 = 2 := by
        simpa [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
          using congrArg BitVec.toNat harBv
      have hdivLt : w.toNat / 65536 < 65536 := Nat.div_lt_of_lt_mul w.isLt
      have hdiv : w.toNat / 65536 = 2 := by rw [← Nat.mod_eq_of_lt hdivLt]; exact hhi
      exact BitVec.eq_of_toNat_eq (by rw [← Nat.div_add_mod w.toNat 65536, hdiv, hlo]; rfl)
    · rintro ⟨⟨hw, ha0⟩, ha1⟩
      refine ⟨⟨⟨by rw [hw]; rfl, ?_⟩, ha0⟩, ha1⟩
      rw [hw] at har; cases har; rfl

public theorem cpc_is_implies_node_wp (Γ : Env)
    (hAddr : Γ.Has "cpc_node_addr" cpcNodeAddrSpec) :
    ∀ xs m Q X, cpcIsImpliesNodeSpec xs m Q X →
      Func.wp Γ cpc_is_implies_node_body xs m Q X := by
  rintro ⟨in0Ptr, certPtr, tid, lhs, rhs, ⟨⟩⟩ m Q X
    ⟨p, c, in0, cert, R, hdag, ⟨rom, hsp⟩, hdc, htid, hm, hQ⟩
  have hpHdr := (probHeader_of_splitIn0 hsp).1
  have hcHdr := (certHeader_of_decodeCert hdc).1
  rcases eq_append_of_splitIn0 hsp with ⟨hpWf, _, _⟩
  rcases toBytes_of_decodeCert hdc with ⟨_, hcWf⟩
  have hpNodesSz : p.nodes.size = (probHdrAt in0).toWire.nNodes.toNat := by
    unfold Prob.WellFramed Prob.wellFramedB at hpWf
    simp only [Bool.and_eq_true, beq_iff_eq] at hpWf; rw [hpWf.1.1.1.1.1.1.1.2, hpHdr]
  have hcNodesSz : c.nodesX.size = (certHdrAt cert).toWire.nNodesX.toNat := by
    unfold Cert.WellFramed Cert.wellFramedB at hcWf
    simp only [Bool.and_eq_true, beq_iff_eq] at hcWf; rw [hcWf.1.1.1.1.1.1.1.2, hcHdr]
  have htidBnd : tid.toNat < rawNodeBound true in0 cert := by
    change tid.toNat < (probHdrAt in0).toWire.nNodes.toNat + (certHdrAt cert).toWire.nNodesX.toNat
    rw [← hpNodesSz, ← hcNodesSz]; exact htid
  have hmBufs : (cpcBufs true in0Ptr in0 certPtr cert ⋆ R) m := by
    unfold cpcBufs; simpa [sep_assoc] using hm
  rw [isImpliesNodeB_eq_raw hsp hdc htid] at hQ
  dsimp only [Func.wp, cpc_is_implies_node_body]; fsteps_straight
  apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hAddr
  refine ⟨true, in0, cert, R, hdag, htidBnd, hmBufs, ?_⟩
  obtain ⟨Rnode, hmNode⟩ := focus_rawNodeRec hdag htidBnd hmBufs
  clear hm hmBufs
  let nr := rawNodeRec in0 cert tid.toNat
  change (bytes (rawNodeAddr in0Ptr certPtr in0 cert tid.toNat) nr.toBytes ⋆ Rnode) m at hmNode
  change Q (if (nr.op_ar == 0x0002000C#32 && nr.a0 == lhs && nr.a1 == rhs)
    then 1#64 else 0#64, ()) m at hQ
  have hF (h : (nr.op_ar == 0x0002000C#32 && nr.a0 == lhs && nr.a1 == rhs) = false) :
      Q (0#64, ()) m := by rw [h] at hQ; exact hQ
  fsteps_straight
  refine wp_load_bytes_off 8 rfl (by decide) hmNode (congrArg (_ + ·) rfl)
    (by rw [nr.toBytes_length]; decide) (by rw [nr.toBytes_length]; decide) nr.slice_op_ar ?_
  fguard_split hopEq hopNe
  · refine wp_load_bytes_zero rfl (by decide) hmNode rfl
      (by rw [nr.toBytes_length]; decide) (by rw [nr.toBytes_length]; decide) nr.slice_a0 ?_
    fguard_split ha0Eq ha0Ne
    · fsteps_straight
      refine wp_load_bytes_off 4 rfl (by decide) hmNode (congrArg (_ + ·) rfl)
        (by rw [nr.toBytes_length]; decide) (by rw [nr.toBytes_length]; decide) nr.slice_a1 ?_
      fguard_split ha1Eq ha1Ne
      · fsteps_straight
        rw [show (nr.op_ar == 0x0002000C#32 && nr.a0 == lhs && nr.a1 == rhs) = true by
          simp only [Bool.and_eq_true, beq_iff_eq]; exact ⟨⟨hopEq, ha0Eq⟩, ha1Eq⟩] at hQ
        exact hQ
      · fsteps_straight; exact hF (by
          simp only [Bool.and_eq_false_iff, beq_eq_false_iff_ne, ne_eq]; exact Or.inr ha1Ne)
    · fsteps_straight; exact hF (by
        simp only [Bool.and_eq_false_iff, beq_eq_false_iff_ne, ne_eq]; exact Or.inl (Or.inr ha0Ne))
  · fsteps_straight; exact hF (by
      simp only [Bool.and_eq_false_iff, beq_eq_false_iff_ne, ne_eq]; exact Or.inl (Or.inl hopNe))

public theorem cpc_check_step_prems_wp (Γ : Env)
    (hRd32 : Γ.Has "cpc_rd_u32" cpcRdU32Spec) :
    ∀ xs m Q X, cpcCheckStepPremsSpec xs m Q X →
      Func.wp Γ cpc_check_step_prems_body xs m Q X := by
  rintro ⟨stepBase, pos, nPrem, stepIdx, factBase, ⟨⟩⟩ m Q X
    ⟨certPtr, cert, stepWordOff, factWords, R, hsb, hcFit, hfFit, hnMax, hsLe, hlen, hm, hQ⟩
  have herr0 : Q (0#64, ()) m := hQ 0#64 (Or.inl rfl) (fun h => absurd h (by decide))
  have hcertLt := Nat.lt_of_le_of_lt (Nat.le_add_left _ _) hcFit
  have hsumLt : stepWordOff + pos.toNat + 4 + nPrem.toNat < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_mul_of_pos_left _ (by decide)) hlen) hcertLt
  have hpos4Lt : pos.toNat + 4 < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_left (pos.toNat + 4) stepWordOff)
      (by rw [← Nat.add_assoc]; exact Nat.le_add_right _ _)) hsumLt
  have hmCert : (bytes certPtr cert ⋆ (array (t := i32) factBase factWords ⋆ R)) m := fperm% hm
  dsimp only [Func.wp, cpc_check_step_prems_body]; fsteps_straight
  refine wp_loop_inv_same (ts := [i32])
    (fun (j, ()) => j.toNat ≤ nPrem.toNat ∧ ∀ k < j.toNat,
      let pf := u32AtBytes cert (stepWordOff + pos.toNat + 4 + k)
      pf < stepIdx.toNat ∧ factWords.getD pf 0xFFFFFFFF#32 ≠ 0xFFFFFFFF#32)
    (fun (j, ()) => nPrem.toNat - j.toNat) (fun _j0 _hJ => ?_) (fun _jL (j, ()) hinv _ih => ?_)
  · fsteps_straight
    exact _hJ (0#32, ()) ⟨Nat.zero_le _, fun k hk => absurd hk (Nat.not_lt_zero k)⟩
  · rcases hinv with ⟨hj_le, hok⟩
    fsteps_straight; fguard_split hj_lt hj_ge
    · have hpos4jLt : pos.toNat + 4 + j.toNat < 2 ^ 64 :=
        Nat.lt_of_le_of_lt (Nat.le_trans (Nat.add_le_add_left (Nat.le_of_lt hj_lt) _)
          (Nat.add_le_add_right (Nat.add_assoc stepWordOff _ 4 ▸ Nat.le_add_left _ _) _)) hsumLt
      have hposJ : ((pos + (4 : Val i64)) + BitVec.setWidth 64 j).toNat =
          pos.toNat + 4 + j.toNat := by
        change ((pos + 4#64) + BitVec.setWidth 64 j).toNat = _
        have h4 : (pos + 4#64).toNat = pos.toNat + 4 :=
          bv64_add_toNat (show pos.toNat + (4#64).toNat < 2 ^ 64 from hpos4Lt)
        rw [bv64_add_toNat (by rw [h4, bv32_setWidth64_toNat]; exact hpos4jLt),
          h4, bv32_setWidth64_toNat]
      have haddAssoc : stepWordOff + (pos.toNat + 4 + j.toNat) =
          stepWordOff + pos.toNat + 4 + j.toNat := by rw [← Nat.add_assoc, ← Nat.add_assoc]
      apply wp_call_of_spec; dsimp only [vals, Arg.val, lift2, i64]; apply hRd32
      refine ⟨certPtr, cert, stepWordOff, array (t := i32) factBase factWords ⋆ R,
        hsb, hcFit, ?_, hmCert, ?_⟩
      · rw [hposJ, haddAssoc, ← Nat.mul_succ]
        exact Nat.le_trans (Nat.mul_le_mul_left 4 (Nat.add_le_add_left hj_lt _)) hlen
      · dsimp only; rw [hposJ, haddAssoc]
        let pfN := u32AtBytes cert (stepWordOff + pos.toNat + 4 + j.toNat)
        have hpf32 := u32AtBytes_lt cert (stepWordOff + pos.toNat + 4 + j.toNat)
        have hpfBvNat : (BitVec.ofNat 32 pfN).toNat = pfN := by
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hpf32]
        fguard_ok herr0 => hltB
        have hpfLtS : pfN < stepIdx.toNat := by rwa [hpfBvNat] at hltB
        have hpfLtF := Nat.lt_of_lt_of_le hpfLtS hsLe
        have hmFact : (array (t := i32) factBase factWords ⋆ (bytes certPtr cert ⋆ R)) m :=
          fperm% hm
        fsteps_straight
        have h4pf : 4 * pfN < 2 ^ 64 :=
          Nat.lt_trans (Nat.mul_lt_mul_of_pos_left hpf32 (by decide)) (by decide)
        have haddrEq : factBase + BitVec.setWidth 64 (BitVec.ofNat 32 pfN) * (4 : Val i64) =
            factBase + BitVec.ofNat 64 (i32.bytes * pfN) := by
          change factBase + BitVec.setWidth 64 (BitVec.ofNat 32 pfN) * 4#64 =
            factBase + BitVec.ofNat 64 (4 * pfN)
          congr 1; apply BitVec.eq_of_toNat_eq
          rw [BitVec.toNat_mul, bv32_setWidth64_toNat, hpfBvNat,
            show (4#64 : BitVec 64).toNat = 4 from rfl,
            bv64_ofNat_toNat_of_lt h4pf, Nat.mul_comm, Nat.mod_eq_of_lt h4pf]
        refine FC.C0Stepper.wp_load_of Γ _ X i32 _ _ m (factWords[pfN]'hpfLtF) ?_ ?_
        · dsimp only [Arg.val]; rw [haddrEq]
          exact loadVal_array (t := i32) (by decide) hpfLtF hmFact
        · fguard_ok herr0 => hneNone; fsteps_straight
          have hs1 : (j + (1 : Val i32)).toNat = j.toNat + 1 := by
            change (j + 1#32).toNat = j.toNat + 1
            rw [BitVec.toNat_add, BitVec.toNat_ofNat,
              Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hj_lt nPrem.isLt)]
          apply _ih
          · dsimp only; rw [hs1]; exact Nat.sub_succ_lt_self _ _ hj_lt
          · dsimp only; rw [hs1]
            refine ⟨hj_lt, fun k hk => ?_⟩
            by_cases hkj : k = j.toNat
            · subst hkj
              have hgetEq : factWords[pfN]'hpfLtF = factWords.getD pfN 0xFFFFFFFF#32 := by
                simp [List.getD_eq_getElem?_getD, hpfLtF]
              exact ⟨hpfLtS, hgetEq ▸ hneNone⟩
            · exact hok k (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hk) hkj)
    · fsteps_straight
      exact hQ 1#64 (Or.inr rfl) (fun _ => (Nat.le_antisymm hj_le hj_ge) ▸ hok)

/-! ## 5. `cpc_carve_work` WP Proof (`O(1)` Header Loads & 21 `CpcState` Field Stores) -/

private theorem pull3_of_sep {A B C D : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ (B ⋆ (C ⋆ D))) m) : (C ⋆ (A ⋆ B ⋆ D)) m := by fperm h
private theorem pull4_of_sep {A B C D E : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ (B ⋆ (C ⋆ (D ⋆ E)))) m) : (D ⋆ (A ⋆ B ⋆ C ⋆ E)) m := by fperm h
private theorem ld_ph_hdr {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {base : BitVec 64} (off : Nat) (ph : CpcProbHdr) {v : BitVec 32} {R : Mem 64 → Prop}
    {a : Arg Val i64} {k : Val i32 → Expr Val Cont rs}
    (hm : (bytes base ph.toBytes ⋆ R) m) (ha : a.val = base + BitVec.ofNat 64 off)
    (hb : off + 4 ≤ 64) (hsl : (ph.toBytes.drop off).take 4 = Int.toBytes 4 v.toInt)
    (hk : wp Γ Q X (k v) m) : wp Γ Q X (.load i32 a k) m :=
  wp_load_hdr64_u32 off hm ha ph.toBytes_length hb hsl hk
private theorem ld_ch_hdr {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {base : BitVec 64} (off : Nat) (ch : CpcCertHdr) {v : BitVec 32} {R : Mem 64 → Prop}
    {a : Arg Val i64} {k : Val i32 → Expr Val Cont rs}
    (hm : (bytes base ch.toBytes ⋆ R) m) (ha : a.val = base + BitVec.ofNat 64 off)
    (hb : off + 4 ≤ 64) (hsl : (ch.toBytes.drop off).take 4 = Int.toBytes 4 v.toInt)
    (hk : wp Γ Q X (k v) m) : wp Γ Q X (.load i32 a k) m :=
  wp_load_hdr64_u32 off hm ha ch.toBytes_length hb hsl hk

private theorem u32_add_toBitVec (a b : UInt32) :
    a.toBitVec + b.toBitVec = BitVec.ofNat 32 (a.toNat + b.toNat) :=
  BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; rfl)

private theorem probHdr_fields_eq {ph : CpcProbHdr} {h : ProbHeader} (heq : ph.toWire = h) :
    ph.n_sorts = h.nSorts.toBitVec ∧ ph.n_syms = h.nSyms.toBitVec ∧
    ph.n_nodes = h.nNodes.toBitVec := by
  subst heq; exact ⟨rfl, rfl, rfl⟩

private theorem certHdr_fields_eq {ch : CpcCertHdr} {h : CertHeader} (heq : ch.toWire = h) :
    ch.n_sorts_x = h.nSortsX.toBitVec ∧ ch.n_syms_x = h.nSymsX.toBitVec ∧
    ch.n_nodes_x = h.nNodesX.toBitVec ∧ ch.n_steps = h.nSteps.toBitVec ∧
    ch.max_depth = h.maxDepth.toBitVec ∧ ch.scratch_bytes = h.scratchBytes.toBitVec := by
  subst heq; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem bv64_align8_add_ofNat {a b : Nat} (ha : a < 2 ^ 40) (hb : b < 2 ^ 36) :
    (BitVec.ofNat 64 a + BitVec.ofNat 64 b + 7#64) &&& 0xFFFFFFFFFFFFFFF8#64 =
    BitVec.ofNat 64 (Wire.align8 (a + b)) := by
  have ha64 : a < 2 ^ 64 := Nat.lt_trans ha (by decide)
  have hb64 : b < 2 ^ 64 := Nat.lt_trans hb (by decide)
  have hab : a + b < 2 ^ 64 := Nat.lt_trans (Nat.add_lt_add ha hb) (by decide)
  have hsum : (BitVec.ofNat 64 a + BitVec.ofNat 64 b).toNat = a + b := by
    rw [bv64_add_toNat (by
        rw [bv64_ofNat_toNat_of_lt ha64, bv64_ofNat_toNat_of_lt hb64]; exact hab),
      bv64_ofNat_toNat_of_lt ha64, bv64_ofNat_toNat_of_lt hb64]
  rw [bv64_align8_eq (hsum.symm ▸ Nat.lt_trans (Nat.add_lt_add_right (Nat.add_lt_add ha hb) 7)
    (by decide)), hsum]

private theorem bv32_sw64_eq_ofNat (x : BitVec 32) :
    BitVec.setWidth 64 x = BitVec.ofNat 64 x.toNat :=
  BitVec.eq_of_toNat_eq (by
    rw [bv32_setWidth64_toNat, bv64_ofNat_toNat_of_lt (Nat.lt_trans x.isLt (by decide))])

private theorem s64 {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {base : BitVec 64} {st st' : CpcState} {R : Mem 64 → Prop} {v : Arg Val i64} {a : Arg Val i64}
    (off : Nat) {cont : Expr Val Cont rs} (hm : (bytes base st.toBytes ⋆ R) m)
    (ha : a.val = base + BitVec.ofNat 64 off) (hb : off + 8 ≤ 128)
    (hset : st.toBytes.take off ++ Int.toBytes 8 v.val.toInt ++ st.toBytes.drop (off + 8) =
      st'.toBytes)
    (hcont : ∀ m', (bytes base st'.toBytes ⋆ R) m' → wp Γ Q X cont m') :
    wp Γ Q X (.store v a cont) m := wp_store_state_u64 off hm ha hb hset hcont
private theorem s32 {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {base : BitVec 64} {st st' : CpcState} {R : Mem 64 → Prop} {v : Arg Val i32} {a : Arg Val i64}
    (off : Nat) {cont : Expr Val Cont rs} (hm : (bytes base st.toBytes ⋆ R) m)
    (ha : a.val = base + BitVec.ofNat 64 off) (hb : off + 4 ≤ 128)
    (hset : st.toBytes.take off ++ Int.toBytes 4 v.val.toInt ++ st.toBytes.drop (off + 4) =
      st'.toBytes)
    (hcont : ∀ m', (bytes base st'.toBytes ⋆ R) m' → wp Γ Q X cont m') :
    wp Γ Q X (.store v a cont) m := wp_store_state_u32 off hm ha hb hset hcont

private theorem workLayout_bv64_eqs {pNodes : UInt32} {ch : CertHeader} {wl : WorkLayout}
    (hn : pNodes.toNat + ch.nNodesX.toNat < 2 ^ 32)
    (hwl : computeWorkLayout pNodes.toNat ch = wl) :
    ((128#64 + (BitVec.setWidth 64 ch.nSteps.toBitVec <<< 2#64) + 7#64) &&&
        0xFFFFFFFFFFFFFFF8#64) = BitVec.ofNat 64 wl.scopeOff ∧
    ((BitVec.ofNat 64 wl.scopeOff + (BitVec.setWidth 64 ch.maxDepth.toBitVec <<< 3#64) + 7#64) &&&
        0xFFFFFFFFFFFFFFF8#64) = BitVec.ofNat 64 wl.markOff ∧
    ((BitVec.ofNat 64 wl.markOff +
        (BitVec.setWidth 64 (pNodes.toBitVec + ch.nNodesX.toBitVec) <<< 2#64) + 7#64) &&&
        0xFFFFFFFFFFFFFFF8#64) = BitVec.ofNat 64 wl.scratchOff ∧
    ((BitVec.ofNat 64 wl.scratchOff + BitVec.setWidth 64 ch.scratchBytes.toBitVec + 7#64) &&&
        0xFFFFFFFFFFFFFFF8#64) = BitVec.ofNat 64 wl.totalBytes := by
  have hwp := workLayout_props pNodes.toNat ch hn
  dsimp only at hwp; rw [hwl] at hwp
  rcases hwp with ⟨_, _, hscOff, _, _, hmkOff, hmkLeScr, hscrOff, _, _,
    htotOff, hscrLeTot, htotLt40⟩
  have hscrLt40 := Nat.lt_of_le_of_lt hscrLeTot htotLt40
  have hmkLt40 := Nat.lt_of_le_of_lt hmkLeScr hscrLt40
  have hscLt40 := Nat.lt_of_le_of_lt (hmkOff ▸ Nat.le_add_right _ _) hmkLt40
  have htotNodesBv : (pNodes.toBitVec + ch.nNodesX.toBitVec).toNat =
      pNodes.toNat + ch.nNodesX.toNat := by
    rw [BitVec.toNat_add, UInt32.toNat_toBitVec, UInt32.toNat_toBitVec, Nat.mod_eq_of_lt hn]
  have hmdLt : ch.maxDepth.toNat < 2 ^ 32 := ch.maxDepth.toBitVec.isLt
  have hsbLt : ch.scratchBytes.toNat < 2 ^ 32 := ch.scratchBytes.toBitVec.isLt
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h := bv64_align8_add_shl2 (off := 128) (n := ch.nSteps.toBitVec) (by decide)
    rwa [UInt32.toNat_toBitVec, ← hscOff] at h
  · rw [bv32_sw64_shl3_eq, UInt32.toNat_toBitVec, bv64_align8_add_ofNat hscLt40
      (Nat.lt_trans (Nat.mul_lt_mul_of_pos_left hmdLt (by decide : 0 < 8)) (by decide)),
      hmkOff, align8_add_of_mod8 (hscOff ▸ Wire.align8_mod _), Nat.mul_comm 8 _, align8_mul8,
      Nat.mul_comm _ 8, show (8 : Nat) = 4 * 2 from rfl, Nat.mul_assoc]
  · have h := bv64_align8_add_shl2 (off := wl.markOff)
      (n := pNodes.toBitVec + ch.nNodesX.toBitVec) hmkLt40
    rwa [htotNodesBv, ← hscrOff] at h
  · rw [bv32_sw64_eq_ofNat, UInt32.toNat_toBitVec,
      bv64_align8_add_ofNat hscrLt40 (Nat.lt_trans hsbLt (by decide)), ← htotOff]

public theorem cpc_carve_work_wp (Γ : Env)
    (hClear : Γ.Has "cpc_clear_facts" cpcClearFactsSpec)
    (hZero : Γ.Has "cpc_zero_u32" cpcZeroU32Spec) :
    ∀ xs m Q X, cpcCarveWorkSpec xs m Q X → Func.wp Γ cpc_carve_work_body xs m Q X := by
  rintro ⟨in0Ptr, in0Len, certPtr, certLen, workPtr, workLen, ⟨⟩⟩ m Q X
    ⟨in0, cert, p, rom, c, R, hin0Len, hcertLen, hdag, hsp, hdc, hm, hQ⟩
  have herr0 : Q (0#64, ()) m :=
    hQ 0#64 m (Or.inl rfl) (fun _ => rfl) (fun h => absurd h (by decide))
  have hpHdr := (probHeader_of_splitIn0 hsp).1
  have hcHdr := (certHeader_of_decodeCert hdc).1
  rcases hdag with ⟨hpf, hin0Fit, hcertB⟩
  simp only [↓reduceIte] at hcertB
  rcases hcertB with ⟨hcf, hcertFit, htotSBnd, htotSyBnd, htotNBnd⟩
  rw [← hpHdr, ← hcHdr] at htotSBnd htotSyBnd htotNBnd
  have hin0Le := Nat.le_of_lt (Nat.lt_of_le_of_lt (Nat.le_add_left _ _) hin0Fit)
  have hcertLe := Nat.le_of_lt (Nat.lt_of_le_of_lt (Nat.le_add_left _ _) hcertFit)
  have hnStepsMax : c.header.nSteps.toNat < noneId.toNat := by rw [hcHdr]; exact hcf.2.2.2.1
  have htotN32 : p.header.nNodes.toNat + c.header.nNodesX.toNat < 2 ^ 32 := by
    simpa [noneId] using Nat.lt_trans htotNBnd (by decide)
  have hwp := workLayout_props p.header.nNodes.toNat c.header htotN32
  dsimp only at hwp
  generalize hwl : computeWorkLayout p.header.nNodes.toNat c.header = wl at hwp
  rcases hwp with ⟨hfOff, hfLeSc, _, hfCapEq, hfCapGe, hmkOff, hmkLeScr, _,
    hmCapEq, hmCapGe, _, hscrLeTot, htotLt40⟩
  dsimp only [Func.wp, cpc_carve_work_body]
  fguard_ok herr0 => hnwF
  have hworkFit : workPtr.toNat + workLen.toNat < 2 ^ 64 := by
    have hle : workPtr.toNat ≤ (0xFFFFFFFFFFFFFFFF#64 : BitVec 64).toNat :=
      Nat.le_sub_one_of_lt workPtr.isLt
    have hsub : (0xFFFFFFFFFFFFFFFF#64 - workPtr).toNat = 2 ^ 64 - 1 - workPtr.toNat := by
      rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr hle)]; rfl
    rw [hsub] at hnwF; rw [Nat.add_comm]
    exact Nat.lt_of_le_of_lt
      (Nat.add_le_of_le_sub (c := 2 ^ 64 - 1) (Nat.le_sub_one_of_lt workPtr.isLt) hnwF) (by decide)
  clear hnwF
  -- Focus `ph` and `ch` once as opaque variables (`O(1)` loads!)
  have hmIn0 : (bytes in0Ptr in0 ⋆ (bytes certPtr cert ⋆ region workPtr workLen.toNat ⋆ R)) m := by
    fperm hm
  obtain ⟨ph, hphEq, hmPh⟩ : ∃ ph : CpcProbHdr, probHdrAt in0 = ph ∧
      (bytes in0Ptr ph.toBytes ⋆
        (bytes (in0Ptr + 64#64) (in0.drop 64) ⋆
         (bytes certPtr cert ⋆ region workPtr workLen.toNat ⋆ R))) m :=
    ⟨probHdrAt in0, rfl, bytes_focus_probHdr hpf.1 hin0Le hmIn0⟩
  have hmCert : (bytes certPtr cert ⋆
      (bytes in0Ptr ph.toBytes ⋆ bytes (in0Ptr + 64#64) (in0.drop 64) ⋆
       region workPtr workLen.toNat ⋆ R)) m := fperm% hmPh
  obtain ⟨ch, hchEq, hmCh⟩ : ∃ ch : CpcCertHdr, certHdrAt cert = ch ∧
      (bytes certPtr ch.toBytes ⋆
        (bytes (certPtr + 64#64) (cert.drop 64) ⋆
         (bytes in0Ptr ph.toBytes ⋆ bytes (in0Ptr + 64#64) (in0.drop 64) ⋆
          region workPtr workLen.toNat ⋆ R))) m :=
    ⟨certHdrAt cert, rfl, bytes_focus_certHdr hcf.1 hcertLe hmCert⟩
  clear hmIn0 hmCert
  rcases probHdr_fields_eq (hphEq ▸ hpHdr.symm) with ⟨hpNS, hpNSy, hpNN⟩
  rcases certHdr_fields_eq (hchEq ▸ hcHdr.symm) with ⟨hcNS, hcNSy, hcNN, hcSt, hcMd, hcSb⟩
  -- Step the 9 header loads in `O(1)`!
  iterate 9
    (fsteps_straight
     first
     | refine ld_ph_hdr 8 ph hmPh (congrArg (_ + ·) rfl) (by decide) (hpNS ▸ ph.slice_n_sorts) ?_
     | refine ld_ph_hdr 12 ph hmPh (congrArg (_ + ·) rfl) (by decide) (hpNSy ▸ ph.slice_n_syms) ?_
     | refine ld_ph_hdr 16 ph hmPh (congrArg (_ + ·) rfl) (by decide) (hpNN ▸ ph.slice_n_nodes) ?_
     | refine ld_ch_hdr 8 ch hmCh (congrArg (_ + ·) rfl) (by decide) (hcNS ▸ ch.slice_n_sorts_x) ?_
     | refine ld_ch_hdr 12 ch hmCh (congrArg (_ + ·) rfl) (by decide) (hcNSy ▸ ch.slice_n_syms_x) ?_
     | refine ld_ch_hdr 16 ch hmCh (congrArg (_ + ·) rfl) (by decide) (hcNN ▸ ch.slice_n_nodes_x) ?_
     | refine ld_ch_hdr 28 ch hmCh (congrArg (_ + ·) rfl) (by decide) (hcSt ▸ ch.slice_n_steps) ?_
     | refine ld_ch_hdr 36 ch hmCh (congrArg (_ + ·) rfl) (by decide) (hcMd ▸ ch.slice_max_depth) ?_
     | refine ld_ch_hdr 40 ch hmCh (congrArg (_ + ·) rfl) (by decide)
         (hcSb ▸ ch.slice_scratch_bytes) ?_)
  fsteps_straight
  clear hmPh hmCh
  have htotNodesBv : (p.header.nNodes.toBitVec + c.header.nNodesX.toBitVec).toNat =
      p.header.nNodes.toNat + c.header.nNodesX.toNat := by
    rw [BitVec.toNat_add, UInt32.toNat_toBitVec, UInt32.toNat_toBitVec, Nat.mod_eq_of_lt htotN32]
  have hnot7Eq : ~~~7#64 = 0xFFFFFFFFFFFFFFF8#64 := rfl
  have hsh2Eq (x : BitVec 64) : x <<< (2 : Nat) = x <<< 2#64 := rfl
  have hsh3Eq (x : BitVec 64) : x <<< (3 : Nat) = x <<< 3#64 := rfl
  have h7Eq : (OfNat.ofNat 7 : BitVec 64) = 7#64 := rfl
  have h128Eq : (OfNat.ofNat 128 : BitVec 64) = 128#64 := rfl
  rcases workLayout_bv64_eqs htotN32 hwl with
    ⟨hscopeOffBv, hmarkOffBv, hscratchOffBv, htotWorkBv⟩
  fguard_ok herr0 => hltWF
  dsimp only [Val, i64, i32] at hltWF
  simp only [hnot7Eq, hsh2Eq, hsh3Eq] at hltWF
  rw [hscopeOffBv, hmarkOffBv, hscratchOffBv, htotWorkBv,
    bv64_ofNat_toNat_of_lt (Nat.lt_trans htotLt40 (by decide))] at hltWF
  have hwlLe : wl.totalBytes ≤ workLen.toNat := hltWF
  clear hltWF
  simp only [h7Eq, h128Eq, hnot7Eq, hsh2Eq, hsh3Eq, hscopeOffBv, hmarkOffBv, hscratchOffBv]
  have hmReg : (region workPtr workLen.toNat ⋆
      (bytes in0Ptr ph.toBytes ⋆
       (bytes certPtr ch.toBytes ⋆
        (bytes (in0Ptr + 64#64) (in0.drop 64) ⋆
         bytes (certPtr + 64#64) (cert.drop 64) ⋆ R)))) m := by
    rw [bytes_prefix in0Ptr in0 64 hpf.1 hin0Le, ← probHdrAt_toBytes hpf.1, hphEq,
      bytes_prefix certPtr cert 64 hcf.1 hcertLe, ← certHdrAt_toBytes hcf.1, hchEq] at hm
    fperm hm
  obtain ⟨ws0, hfact0, hscope0, hmark0, hmWs⟩ :=
    region_carve_cpcWork htotN32 hworkFit (by rwa [hwl]) hmReg
  rw [hwl] at hfact0 hmark0 hmWs
  clear hm hmReg herr0
  focus_slice .state at hmWs
  rw [sep_assoc] at hmWs
  generalize (m : Mem 64) = mSt at hmWs ⊢
  open CpcState in
  repeat
    (fsteps_straight
     first
     | refine ld_ph_hdr 8 ph (pull3_of_sep hmWs) (congrArg (_ + ·) rfl) (by decide)
         (hpNS ▸ ph.slice_n_sorts) ?_
     | refine ld_ph_hdr 12 ph (pull3_of_sep hmWs) (congrArg (_ + ·) rfl) (by decide)
         (hpNSy ▸ ph.slice_n_syms) ?_
     | refine ld_ph_hdr 16 ph (pull3_of_sep hmWs) (congrArg (_ + ·) rfl) (by decide)
         (hpNN ▸ ph.slice_n_nodes) ?_
     | refine ld_ch_hdr 28 ch (pull4_of_sep hmWs) (congrArg (_ + ·) rfl) (by decide)
         (hcSt ▸ ch.slice_n_steps) ?_
     | refine ld_ch_hdr 36 ch (pull4_of_sep hmWs) (congrArg (_ + ·) rfl) (by decide)
         (hcMd ▸ ch.slice_max_depth) ?_
     | ((first
         | refine wp_store_state_0 hmWs rfl ?_
         | refine s64 8 hmWs (congrArg (_ + ·) rfl) (by decide) (set_in0_len_toBytes _ _) ?_
         | refine s64 16 hmWs (congrArg (_ + ·) rfl) (by decide) (set_cert_ptr_toBytes _ _) ?_
         | refine s64 24 hmWs (congrArg (_ + ·) rfl) (by decide) (set_cert_len_toBytes _ _) ?_
         | refine s64 32 hmWs (congrArg (_ + ·) rfl) (by decide) (set_work_ptr_toBytes _ _) ?_
         | refine s64 40 hmWs (congrArg (_ + ·) rfl) (by decide) (set_work_len_toBytes _ _) ?_
         | refine s64 48 hmWs (congrArg (_ + ·) rfl) (by decide) (set_fact_off_toBytes _ _) ?_
         | refine s64 56 hmWs (congrArg (_ + ·) rfl) (by decide) (set_scope_off_toBytes _ _) ?_
         | refine s64 64 hmWs (congrArg (_ + ·) rfl) (by decide) (set_mark_off_toBytes _ _) ?_
         | refine s64 72 hmWs (congrArg (_ + ·) rfl) (by decide) (set_scratch_off_toBytes _ _) ?_
         | refine s64 80 hmWs (congrArg (_ + ·) rfl) (by decide) (set_scratch_top_toBytes _ _) ?_
         | refine s32 88 hmWs (congrArg (_ + ·) rfl) (by decide) (set_n_sorts_toBytes _ _) ?_
         | refine s32 92 hmWs (congrArg (_ + ·) rfl) (by decide) (set_n_syms_toBytes _ _) ?_
         | refine s32 96 hmWs (congrArg (_ + ·) rfl) (by decide) (set_n_nodes_toBytes _ _) ?_
         | refine s32 100 hmWs (congrArg (_ + ·) rfl) (by decide) (set_total_sorts_toBytes _ _) ?_
         | refine s32 104 hmWs (congrArg (_ + ·) rfl) (by decide) (set_total_syms_toBytes _ _) ?_
         | refine s32 108 hmWs (congrArg (_ + ·) rfl) (by decide) (set_total_nodes_toBytes _ _) ?_
         | refine s32 112 hmWs (congrArg (_ + ·) rfl) (by decide) (set_n_steps_toBytes _ _) ?_
         | refine s32 116 hmWs (congrArg (_ + ·) rfl) (by decide) (set_max_depth_toBytes _ _) ?_
         | refine s32 120 hmWs (congrArg (_ + ·) rfl) (by decide) (set_cur_depth_toBytes _ _) ?_
         | refine s32 124 hmWs (congrArg (_ + ·) rfl) (by decide) (set_mark_epoch_toBytes _ _) ?_);
        clear mSt hmWs; intro mSt hmWs))
  fsteps_straight
  dsimp only [Arg.val, Val, i64, i32, Ws.Store.get] at hmWs ⊢
  let stExpect := mkExpectedCpcState in0Ptr in0Len certPtr certLen workPtr workLen p c 0#32
  have hstSetEq :
      (((((((((((((((((((((ws0.state.set_in0_ptr in0Ptr).set_in0_len in0Len).set_cert_ptr
        certPtr).set_cert_len certLen).set_work_ptr workPtr).set_work_len workLen).set_fact_off
        128#64).set_scope_off (BitVec.ofNat 64 wl.scopeOff)).set_mark_off
        (BitVec.ofNat 64 wl.markOff)).set_scratch_off
        (BitVec.ofNat 64 wl.scratchOff)).set_scratch_top
        (BitVec.ofNat 64 wl.scratchOff)).set_n_sorts p.header.nSorts.toBitVec).set_n_syms
        p.header.nSyms.toBitVec).set_n_nodes p.header.nNodes.toBitVec).set_total_sorts
        (p.header.nSorts.toBitVec + c.header.nSortsX.toBitVec)).set_total_syms
        (p.header.nSyms.toBitVec + c.header.nSymsX.toBitVec)).set_total_nodes
        (p.header.nNodes.toBitVec + c.header.nNodesX.toBitVec)).set_n_steps
        c.header.nSteps.toBitVec).set_max_depth
        c.header.maxDepth.toBitVec).set_cur_depth 0).set_mark_epoch 0) = stExpect := by
    cases ws0.state
    dsimp only [stExpect, mkExpectedCpcState,
      CpcState.set_in0_ptr, CpcState.set_in0_len, CpcState.set_cert_ptr, CpcState.set_cert_len,
      CpcState.set_work_ptr, CpcState.set_work_len, CpcState.set_fact_off, CpcState.set_scope_off,
      CpcState.set_mark_off, CpcState.set_scratch_off, CpcState.set_scratch_top,
      CpcState.set_n_sorts, CpcState.set_n_syms, CpcState.set_n_nodes, CpcState.set_total_sorts,
      CpcState.set_total_syms, CpcState.set_total_nodes, CpcState.set_n_steps,
      CpcState.set_max_depth, CpcState.set_cur_depth, CpcState.set_mark_epoch]
    rw [hwl, show BitVec.ofNat 64 wl.factOff = 128#64 by rw [hfOff],
      ← u32_add_toBitVec p.header.nSorts c.header.nSortsX,
      ← u32_add_toBitVec p.header.nSyms c.header.nSymsX,
      ← u32_add_toBitVec p.header.nNodes c.header.nNodesX]
    rfl
  rw [hstSetEq] at hmWs
  let S := cpcWorkSchema workPtr wl (workLen.toNat - wl.scratchOff)
  have hmWs' : (bytes workPtr stExpect.toBytes ⋆
      (Ws.Rest S.toSetLens.toStateLens ws0 [.state] ⋆
       (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ R))) mSt := by
    have hre : ((bytes in0Ptr ph.toBytes ⋆ bytes (in0Ptr + 64#64) (in0.drop 64)) ⋆
        ((bytes certPtr ch.toBytes ⋆ bytes (certPtr + 64#64) (cert.drop 64)) ⋆
         bytes workPtr stExpect.toBytes ⋆ Ws.Rest S.toSetLens.toStateLens ws0 [.state] ⋆ R)) mSt :=
      fperm% hmWs
    rw [← hphEq, probHdrAt_toBytes hpf.1, ← bytes_prefix in0Ptr in0 64 hpf.1 hin0Le,
      ← hchEq, certHdrAt_toBytes hcf.1, ← bytes_prefix certPtr cert 64 hcf.1 hcertLe] at hre
    fperm hre
  clear hmWs
  let ws1 : CpcWork := Ws.Store.set (S := S) ws0 .state stExpect
  have hmWs1 : (CpcWork.At workPtr wl (workLen.toNat - wl.scratchOff) ws1 ⋆
      (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ R)) mSt :=
    SetLens.unfocus1_set_mem (L := S.toSetLens) (i := .state)
      (by dsimp only [S, cpcWorkSchema, Ws.Schema.toSetLens]; decide) stExpect hmWs'
  focus_slice .fact at hmWs1; rw [sep_assoc] at hmWs1
  apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hClear
  have hscrLeW := Nat.le_trans hscrLeTot hwlLe
  have hscLeW := Nat.le_trans (hmkOff ▸ Nat.le_add_right _ _) (Nat.le_trans hmkLeScr hscrLeW)
  have hfactBaseFit : (workPtr + 128#64).toNat + 4 * ws1.fact.length < 2 ^ 64 :=
    ptr_add_fit hworkFit (by
      rw [show ws1.fact = ws0.fact from rfl, hfact0, ← hfOff, hfCapEq, Nat.add_sub_of_le hfLeSc]
      exact hscLeW)
  have hfactPtrEq : workPtr + BitVec.ofNat 64 wl.factOff = workPtr + 128#64 := by rw [hfOff]
  rw [hfactPtrEq] at hmWs1
  refine ⟨ws1.fact, _, hfactBaseFit, Nat.zero_le _,
    by rw [show ws1.fact = ws0.fact from rfl, hfact0, UInt32.toNat_toBitVec]; exact hfCapGe,
    by rw [UInt32.toNat_toBitVec]; exact hnStepsMax, hmWs1, fun mCl hmCl => ?_⟩
  rw [← hfactPtrEq, UInt32.toNat_toBitVec] at hmCl
  let ws2 : CpcWork := Ws.Store.set (S := S) ws1 .fact
    (clearFactsRange ws1.fact 0 c.header.nSteps.toNat)
  have hmWs2 : (CpcWork.At workPtr wl (workLen.toNat - wl.scratchOff) ws2 ⋆
      (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ R)) mCl :=
    SetLens.unfocus1_set_mem (L := S.toSetLens) (i := .fact)
      (by dsimp only [S, cpcWorkSchema, Ws.Schema.toSetLens]; decide) _ hmCl
  focus_slice .mark at hmWs2; rw [sep_assoc] at hmWs2; fsteps_straight
  apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hZero
  have hmarkBaseFit : (workPtr + BitVec.ofNat 64 wl.markOff).toNat + 4 * ws2.mark.length < 2 ^ 64 :=
    ptr_add_fit hworkFit (by
      rw [show ws2.mark = ws0.mark from rfl, hmark0, hmCapEq, Nat.add_sub_of_le hmkLeScr]
      exact hscrLeW)
  refine ⟨ws2.mark, _, hmarkBaseFit,
    by rw [show ws2.mark = ws0.mark from rfl, hmark0, htotNodesBv]; exact hmCapGe,
    by rw [htotNodesBv]; exact htotNBnd, hmWs2, fun mZr hmZr => ?_⟩
  let totN := p.header.nNodes.toNat + c.header.nNodesX.toNat
  rw [htotNodesBv] at hmZr
  let ws3 : CpcWork := Ws.Store.set (S := S) ws2 .mark (zeroU32Prefix ws2.mark totN)
  have hmWs3 : (CpcWork.At workPtr wl (workLen.toNat - wl.scratchOff) ws3 ⋆
      (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ R)) mZr :=
    SetLens.unfocus1_set_mem (L := S.toSetLens) (i := .mark)
      (by dsimp only [S, cpcWorkSchema, Ws.Schema.toSetLens]; decide) _ hmZr
  fsteps_straight
  apply hQ 1#64 mZr (Or.inr rfl) (fun h => absurd h (by decide)); intro _
  rcases clearFactsRange_take_zero ws1.fact (k := c.header.nSteps.toNat)
    (by rw [show ws1.fact = ws0.fact from rfl, hfact0]; exact hfCapGe) with ⟨hfLen, hfTake⟩
  rcases zeroU32Prefix_take ws2.mark (k := totN)
    (by rw [show ws2.mark = ws0.mark from rfl, hmark0]; exact hmCapGe) with ⟨hmLen, hmTake⟩
  have hmReady0 : (CpcWorkReady in0Ptr in0Len certPtr certLen workPtr workLen p c ⋆
      (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ R)) mZr :=
    sep_mono (fun _ hAt => by
      unfold CpcWorkReady; rw [hwl]
      exact ⟨hworkFit, hwlLe, ws3, rfl,
        by rw [show ws3.fact = clearFactsRange ws1.fact 0 c.header.nSteps.toNat from rfl,
          hfLen, show ws1.fact = ws0.fact from rfl, hfact0],
        hfTake, hscope0,
        by rw [show ws3.mark = zeroU32Prefix ws2.mark totN from rfl,
          hmLen, show ws2.mark = ws0.mark from rfl, hmark0],
        hmTake, hAt⟩) hmWs3
  fperm hmReady0

end LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Validate
