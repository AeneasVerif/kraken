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
import LeanQbe.T.Logic.MemLemmas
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

public theorem wp_store_bytes_off {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost}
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
    List.length_take_of_le (by simp only [List.length_drop]; omega)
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
  have hsc8 : Wire.align8 (128 + ch.nSteps.toNat * 4) % 8 = 0 := Wire.align8_mod _
  have hmkEq : Wire.align8 (Wire.align8 (128 + ch.nSteps.toNat * 4) + ch.maxDepth.toNat * 8) =
      Wire.align8 (128 + ch.nSteps.toNat * 4) + 4 * (2 * ch.maxDepth.toNat) := by
    unfold Wire.align8 at hsc8 ⊢; omega
  rw [hmkEq]
  unfold Wire.align8 at hsc8 ⊢
  refine ⟨rfl, by omega, by omega, by omega, by omega, rfl, by omega, by omega,
    by omega, by omega, rfl, by omega, by omega⟩

public theorem clearFactsRange_take_zero (xs : List (BitVec 32)) {k : Nat} (hk : k ≤ xs.length) :
    (clearFactsRange xs 0 k).length = xs.length ∧
    (clearFactsRange xs 0 k).take k = List.replicate k 0xFFFFFFFF#32 := by
  refine ⟨by simp [clearFactsRange], List.ext_getElem ?_ fun i h1 h2 => ?_⟩
  · simp [clearFactsRange, hk]
  · simp only [List.length_replicate] at h2
    simp [clearFactsRange, h2]

public theorem zeroU32Prefix_take (xs : List (BitVec 32)) {k : Nat} (hk : k ≤ xs.length) :
    (zeroU32Prefix xs k).length = xs.length ∧
    (zeroU32Prefix xs k).take k = List.replicate k 0#32 := by
  refine ⟨by simp [zeroU32Prefix], List.ext_getElem ?_ fun i h1 h2 => ?_⟩
  · simp [zeroU32Prefix, hk]
  · simp only [List.length_replicate] at h2
    simp [zeroU32Prefix, h2]

public theorem region_carve_cpcWork {workPtr : BitVec 64} {workLen : Nat}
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
  have hwp := workLayout_props nProbNodes ch hn
  dsimp only at hwp ⊢
  rw [hwl] at hwp
  rcases hwp with ⟨hfOff, hfLeSc, hscOff, hfCapEq, hfCapGe, hmkOff, hmkLeScr, hscrOff,
    hmCapEq, hmCapGe, htotOff, hscrLeTot, htotLt40⟩
  have hwLe : workLen ≤ 2 ^ 64 := by omega
  rw [region_split_eq (n1 := 128) (n2 := workLen - 128) (by omega) hwLe, sep_assoc] at hm
  obtain ⟨st0, hmStB⟩ := CpcState.of_region_frame hm
  rw [← hfOff] at hmStB
  have hm1 : (region (workPtr + BitVec.ofNat 64 wl.factOff) (workLen - wl.factOff) ⋆
      (bytes workPtr st0.toBytes ⋆ R)) m := by
    framecalc using hmStB
  obtain ⟨factWs, hfactLen, hm2⟩ :=
    region_carve_array32_frame (cnt := cpcFactCap wl) (by omega) (by omega) hm1
  have hpSc : workPtr + BitVec.ofNat 64 wl.factOff + BitVec.ofNat 64 (4 * cpcFactCap wl) =
      workPtr + BitVec.ofNat 64 wl.scopeOff := by
    rw [ptr_add_ofNat_assoc]; congr 1; congr 1; omega
  have hrSc : workLen - wl.factOff - 4 * cpcFactCap wl = workLen - wl.scopeOff := by omega
  rw [hpSc, hrSc] at hm2
  obtain ⟨scopeWs, hscopeLen, hm3⟩ :=
    region_carve_array32_frame (cnt := 2 * ch.maxDepth.toNat) (by omega) (by omega) hm2
  have hpMk : workPtr + BitVec.ofNat 64 wl.scopeOff +
      BitVec.ofNat 64 (4 * (2 * ch.maxDepth.toNat)) =
      workPtr + BitVec.ofNat 64 wl.markOff := by
    rw [ptr_add_ofNat_assoc]; congr 1; congr 1; omega
  have hrMk : workLen - wl.scopeOff - 4 * (2 * ch.maxDepth.toNat) = workLen - wl.markOff := by
    omega
  rw [hpMk, hrMk] at hm3
  obtain ⟨markWs, hmarkLen, hm4⟩ :=
    region_carve_array32_frame (cnt := cpcMarkCap wl) (by omega) (by omega) hm3
  have hpScr : workPtr + BitVec.ofNat 64 wl.markOff + BitVec.ofNat 64 (4 * cpcMarkCap wl) =
      workPtr + BitVec.ofNat 64 wl.scratchOff := by
    rw [ptr_add_ofNat_assoc]; congr 1; congr 1; omega
  have hrScr : workLen - wl.markOff - 4 * cpcMarkCap wl = workLen - wl.scratchOff := by omega
  rw [hpScr, hrScr] at hm4
  refine ⟨CpcWork.mkOf st0 factWs scopeWs markWs, hfactLen, hscopeLen, hmarkLen, ?_⟩
  unfold CpcWork.At Ws.Schema.At Ws.At cpcWorkSchema
  dsimp only [SetLens.toStateLens, Ws.Schema.toSetLens, Ws.Store.get, CpcWork.mkOf,
    List.map, Ws.sepL]
  rw [sep_emp]
  framecalc using hm4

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
  have hwp := workLayout_props nProbNodes ch hn
  dsimp only at hwp
  generalize hwl : computeWorkLayout nProbNodes ch = wl at hlen hfact hmark hm hwp
  rcases hwp with ⟨hfOff, hfLeSc, hscOff, hfCapEq, hfCapGe, hmkOff, hmkLeScr, hscrOff,
    hmCapEq, hmCapGe, htotOff, hscrLeTot, htotLt40⟩
  unfold CpcWork.At Ws.Schema.At Ws.At cpcWorkSchema at hm
  dsimp only [SetLens.toStateLens, Ws.Schema.toSetLens, Ws.Store.get, List.map, Ws.sepL] at hm
  rw [sep_emp] at hm
  have hstLen : ws.state.toBytes.length = wl.factOff := by
    rw [hfOff]; exact ws.state.toBytes_length
  have hmA : (bytes workPtr ws.state.toBytes ⋆
      (array (t := i32) (workPtr + BitVec.ofNat 64 wl.factOff) ws.fact ⋆
       array (t := i32) (workPtr + BitVec.ofNat 64 wl.scopeOff) ws.scope ⋆
       array (t := i32) (workPtr + BitVec.ofNat 64 wl.markOff) ws.mark ⋆
       region (workPtr + BitVec.ofNat 64 wl.scratchOff) (workLen - wl.scratchOff) ⋆ R)) m := by
    framecalc using hm
  have hmB : (region workPtr wl.factOff ⋆
      (array (t := i32) (workPtr + BitVec.ofNat 64 wl.factOff) ws.fact ⋆
       array (t := i32) (workPtr + BitVec.ofNat 64 wl.scopeOff) ws.scope ⋆
       array (t := i32) (workPtr + BitVec.ofNat 64 wl.markOff) ws.mark ⋆
       region (workPtr + BitVec.ofNat 64 wl.scratchOff) (workLen - wl.scratchOff) ⋆ R)) m :=
    sep_mono (fun _ h => hstLen ▸ bytes_to_region h) hmA
  have hmC1 : (array (t := i32) (workPtr + BitVec.ofNat 64 wl.factOff) ws.fact ⋆
      (region workPtr wl.factOff ⋆
       array (t := i32) (workPtr + BitVec.ofNat 64 wl.scopeOff) ws.scope ⋆
       array (t := i32) (workPtr + BitVec.ofNat 64 wl.markOff) ws.mark ⋆
       region (workPtr + BitVec.ofNat 64 wl.scratchOff) (workLen - wl.scratchOff) ⋆ R)) m := by
    framecalc using hmB
  have hmC2 : (region (workPtr + BitVec.ofNat 64 wl.factOff) (4 * cpcFactCap wl) ⋆
      (region workPtr wl.factOff ⋆
       array (t := i32) (workPtr + BitVec.ofNat 64 wl.scopeOff) ws.scope ⋆
       array (t := i32) (workPtr + BitVec.ofNat 64 wl.markOff) ws.mark ⋆
       region (workPtr + BitVec.ofNat 64 wl.scratchOff) (workLen - wl.scratchOff) ⋆ R)) m :=
    sep_mono (fun _ h => array_i32_to_region_len hfact (by omega) h) hmC1
  have hmD1 : (array (t := i32) (workPtr + BitVec.ofNat 64 wl.scopeOff) ws.scope ⋆
      (region workPtr wl.factOff ⋆
       region (workPtr + BitVec.ofNat 64 wl.factOff) (4 * cpcFactCap wl) ⋆
       array (t := i32) (workPtr + BitVec.ofNat 64 wl.markOff) ws.mark ⋆
       region (workPtr + BitVec.ofNat 64 wl.scratchOff) (workLen - wl.scratchOff) ⋆ R)) m := by
    framecalc using hmC2
  have hmD2 : (region (workPtr + BitVec.ofNat 64 wl.scopeOff) (4 * (2 * ch.maxDepth.toNat)) ⋆
      (region workPtr wl.factOff ⋆
       region (workPtr + BitVec.ofNat 64 wl.factOff) (4 * cpcFactCap wl) ⋆
       array (t := i32) (workPtr + BitVec.ofNat 64 wl.markOff) ws.mark ⋆
       region (workPtr + BitVec.ofNat 64 wl.scratchOff) (workLen - wl.scratchOff) ⋆ R)) m :=
    sep_mono (fun _ h => array_i32_to_region_len hscope (by omega) h) hmD1
  have hmE1 : (array (t := i32) (workPtr + BitVec.ofNat 64 wl.markOff) ws.mark ⋆
      (region workPtr wl.factOff ⋆
       region (workPtr + BitVec.ofNat 64 wl.factOff) (4 * cpcFactCap wl) ⋆
       region (workPtr + BitVec.ofNat 64 wl.scopeOff) (4 * (2 * ch.maxDepth.toNat)) ⋆
       region (workPtr + BitVec.ofNat 64 wl.scratchOff) (workLen - wl.scratchOff) ⋆ R)) m := by
    framecalc using hmD2
  have hmE2 : (region (workPtr + BitVec.ofNat 64 wl.markOff) (4 * cpcMarkCap wl) ⋆
      (region workPtr wl.factOff ⋆
       region (workPtr + BitVec.ofNat 64 wl.factOff) (4 * cpcFactCap wl) ⋆
       region (workPtr + BitVec.ofNat 64 wl.scopeOff) (4 * (2 * ch.maxDepth.toNat)) ⋆
       region (workPtr + BitVec.ofNat 64 wl.scratchOff) (workLen - wl.scratchOff) ⋆ R)) m :=
    sep_mono (fun _ h => array_i32_to_region_len hmark (by omega) h) hmE1
  have hmM1 : ((region workPtr wl.factOff ⋆
      region (workPtr + BitVec.ofNat 64 wl.factOff) (4 * cpcFactCap wl)) ⋆
      (region (workPtr + BitVec.ofNat 64 wl.scopeOff) (4 * (2 * ch.maxDepth.toNat)) ⋆
       region (workPtr + BitVec.ofNat 64 wl.markOff) (4 * cpcMarkCap wl) ⋆
       region (workPtr + BitVec.ofNat 64 wl.scratchOff) (workLen - wl.scratchOff) ⋆ R)) m := by
    framecalc using hmE2
  rw [region_merge_of_sum rfl (by omega : wl.factOff + 4 * cpcFactCap wl = wl.scopeOff)
    (by omega)] at hmM1
  have hmM2 : ((region workPtr wl.scopeOff ⋆
      region (workPtr + BitVec.ofNat 64 wl.scopeOff) (4 * (2 * ch.maxDepth.toNat))) ⋆
      (region (workPtr + BitVec.ofNat 64 wl.markOff) (4 * cpcMarkCap wl) ⋆
       region (workPtr + BitVec.ofNat 64 wl.scratchOff) (workLen - wl.scratchOff) ⋆ R)) m := by
    framecalc using hmM1
  rw [region_merge_of_sum rfl (by omega : wl.scopeOff + 4 * (2 * ch.maxDepth.toNat) = wl.markOff)
    (by omega)] at hmM2
  have hmM3 : ((region workPtr wl.markOff ⋆
      region (workPtr + BitVec.ofNat 64 wl.markOff) (4 * cpcMarkCap wl)) ⋆
      (region (workPtr + BitVec.ofNat 64 wl.scratchOff) (workLen - wl.scratchOff) ⋆ R)) m := by
    framecalc using hmM2
  rw [region_merge_of_sum rfl (by omega : wl.markOff + 4 * cpcMarkCap wl = wl.scratchOff)
    (by omega)] at hmM3
  have hmM4 : ((region workPtr wl.scratchOff ⋆
      region (workPtr + BitVec.ofNat 64 wl.scratchOff) (workLen - wl.scratchOff)) ⋆ R) m := by
    framecalc using hmM3
  rw [region_merge_of_sum rfl (by omega : wl.scratchOff + (workLen - wl.scratchOff) = workLen)
    (by omega)] at hmM4
  exact hmM4

/-! ## 3. `cpc_valid_step_opc` & `rawValidStepOpc` ↔ `StepOp.ofUInt16?` -/

private theorem dite_u16_none {u m : UInt16} [Decidable (u = m)]
    {t : u = m → Option StepOp} {e : ¬ (u = m) → Option StepOp}
    (hu : 256 ≤ u.toNat) (hm : m.toNat < 256) (he : ∀ h, e h = none) :
    @dite (Option StepOp) (u = m) ‹_› t e = none := by
  have hne : ¬ (u = m) := fun h => Nat.not_lt_of_le hu (h ▸ hm)
  rw [dite_eq_right hne, he hne]

private theorem stepOp_ofUInt16?_none_of_ge_256 {u : UInt16} (hu : 256 ≤ u.toNat) :
    StepOp.ofUInt16? u = none := by
  unfold StepOp.ofUInt16? StepOp.ofUInt16?.match_1
  dsimp only
  repeat (refine dite_u16_none hu (by decide) (fun _ => ?_))
  rfl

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
  have hd : u.toNat - base ∈ List.range 32 := List.mem_range.mpr (by omega)
  have hall := (List.all_eq_true.mp hc) (u.toNat - base) hd
  have hsum : base + (u.toNat - base) = u.toNat := by omega
  dsimp only [stepOpcChunkB] at hall
  rw [hsum, UInt16.ofNat_toNat] at hall
  cases h : StepOp.ofUInt16? u with
  | none =>
    rw [h] at hall
    dsimp only at hall ⊢
    rw [Bool.not_eq_true'] at hall
    exact hall
  | some op =>
    rw [h] at hall
    simp only [Bool.and_eq_true, beq_iff_eq] at hall
    exact hall

private theorem stepOpc_lt256_at {u : UInt16} (hlt : u.toNat < 256) :
    match StepOp.ofUInt16? u with
    | none => rawValidStepOpc u.toNat = false
    | some op => rawValidStepOpc u.toNat = true ∧ op.toUInt16 = u := by
  rcases stepOpc_chunks with ⟨c0, c1, c2, c3, c4, c5, c6, c7⟩
  rcases (show u.toNat < 32 ∨ (32 ≤ u.toNat ∧ u.toNat < 64) ∨
      (64 ≤ u.toNat ∧ u.toNat < 96) ∨ (96 ≤ u.toNat ∧ u.toNat < 128) ∨
      (128 ≤ u.toNat ∧ u.toNat < 160) ∨ (160 ≤ u.toNat ∧ u.toNat < 192) ∨
      (192 ≤ u.toNat ∧ u.toNat < 224) ∨ (224 ≤ u.toNat ∧ u.toNat < 256) by omega) with
    h | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact stepOpcChunkB_at c0 (Nat.zero_le _) h
  · exact stepOpcChunkB_at c1 h1 h2
  · exact stepOpcChunkB_at c2 h1 h2
  · exact stepOpcChunkB_at c3 h1 h2
  · exact stepOpcChunkB_at c4 h1 h2
  · exact stepOpcChunkB_at c5 h1 h2
  · exact stepOpcChunkB_at c6 h1 h2
  · exact stepOpcChunkB_at c7 h1 h2

public theorem toUInt16_of_stepOpOfUInt16? {u : UInt16} {op : StepOp}
    (h : StepOp.ofUInt16? u = some op) : op.toUInt16 = u := by
  by_cases hlt : u.toNat < 256
  · have hm := stepOpc_lt256_at hlt
    rw [h] at hm
    exact hm.2
  · rw [stepOp_ofUInt16?_none_of_ge_256 (Nat.le_of_not_lt hlt)] at h
    cases h

public theorem rawValidStepOpc_eq_isSome (u : UInt16) :
    rawValidStepOpc u.toNat = (StepOp.ofUInt16? u).isSome := by
  by_cases hlt : u.toNat < 256
  · have hm := stepOpc_lt256_at hlt
    cases h : StepOp.ofUInt16? u with
    | none => rw [h] at hm; exact hm
    | some op => rw [h] at hm; exact hm.1
  · have hrawF : rawValidStepOpc u.toNat = false := by
      unfold rawValidStepOpc
      simp only [Bool.or_eq_false_iff, Bool.and_eq_false_iff, decide_eq_false_iff_not]
      omega
    rw [hrawF, stepOp_ofUInt16?_none_of_ge_256 (Nat.le_of_not_lt hlt)]
    rfl

private theorem opc_ule_t {a b : BitVec 32} (h : a.ule b = true) : a.toNat ≤ b.toNat := by
  simpa [BitVec.ule] using h

private theorem opc_ule_f {a b : BitVec 32} (h : a.ule b = false) : b.toNat < a.toNat := by
  simpa [BitVec.ule] using h

public theorem cpc_valid_step_opc_wp (Γ : Env) :
    ∀ xs m Q X, cpcValidStepOpcSpec xs m Q X → Func.wp Γ cpc_valid_step_opc_body xs m Q X := by
  rintro ⟨opc, ⟨⟩⟩ m Q X hQ
  dsimp only [cpcValidStepOpcSpec] at hQ
  unfold Func.wp cpc_valid_step_opc_body
  have h1 : rawValidStepOpc opc.toNat = true → Q (1#64, ()) m := fun h => by simpa [h] using hQ
  have h0 : rawValidStepOpc opc.toNat = false → Q (0#64, ()) m := fun h => by simpa [h] using hQ
  have hV (h :
      (0x0001 ≤ opc.toNat ∧ opc.toNat ≤ 0x0004) ∨ (0x0010 ≤ opc.toNat ∧ opc.toNat ≤ 0x001A) ∨
      (0x0020 ≤ opc.toNat ∧ opc.toNat ≤ 0x003C) ∨ (0x0040 ≤ opc.toNat ∧ opc.toNat ≤ 0x0054) ∨
      (0x0060 ≤ opc.toNat ∧ opc.toNat ≤ 0x0064) ∨ (0x0070 ≤ opc.toNat ∧ opc.toNat ≤ 0x0073) ∨
      (0x0080 ≤ opc.toNat ∧ opc.toNat ≤ 0x0088) ∨ (0x0090 ≤ opc.toNat ∧ opc.toNat ≤ 0x0099) ∨
      (0x00A0 ≤ opc.toNat ∧ opc.toNat ≤ 0x00AC) ∨ (0x00B0 ≤ opc.toNat ∧ opc.toNat ≤ 0x00B3) ∨
      (0x00C0 ≤ opc.toNat ∧ opc.toNat ≤ 0x00CE) ∨ (0x00D0 ≤ opc.toNat ∧ opc.toNat ≤ 0x00D9) ∨
      (0x00E0 ≤ opc.toNat ∧ opc.toNat ≤ 0x00E9)) : Q (1#64, ()) m := by
    apply h1; unfold rawValidStepOpc
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]; omega
  try c0_hstraight
  refine wp_join_same (ts := []) (fun () => ¬ (0x0001 ≤ opc.toNat ∧ opc.toNat ≤ 0x0004))
    (fun _ () hnot1 => ?_) (fun _ hJ => ?_)
  rotate_left
  { c0_hstraight; refine wp_jnz_split' (fun hlo => ?_) (fun hn => ?_)
    · c0_hstraight; refine wp_jnz_split' (fun hhi => ?_) (fun hn => ?_)
      · c0_hfast_nogrp_nobound; apply hV
        have := opc_ule_t hlo; have := opc_ule_t hhi
        change 0x0001 ≤ _ at *; change _ ≤ 0x0004 at *; omega
      · c0_hfast_nogrp_nobound; apply hJ (); intro _
        have := opc_ule_f hn; change 0x0004 < opc.toNat at this; omega
    · c0_hfast_nogrp_nobound; apply hJ (); intro _
      have := opc_ule_f hn; change opc.toNat < 0x0001 at this; omega }
  try c0_hstraight
  refine wp_join_same (ts := []) (fun () => ¬ (0x0010 ≤ opc.toNat ∧ opc.toNat ≤ 0x001A))
    (fun _ () hnot2 => ?_) (fun _ hJ => ?_)
  rotate_left
  { c0_hstraight; refine wp_jnz_split' (fun hlo => ?_) (fun hn => ?_)
    · c0_hstraight; refine wp_jnz_split' (fun hhi => ?_) (fun hn => ?_)
      · c0_hfast_nogrp_nobound; apply hV
        have := opc_ule_t hlo; have := opc_ule_t hhi
        change 0x0010 ≤ _ at *; change _ ≤ 0x001A at *; omega
      · c0_hfast_nogrp_nobound; apply hJ (); intro _
        have := opc_ule_f hn; change 0x001A < opc.toNat at this; omega
    · c0_hfast_nogrp_nobound; apply hJ (); intro _
      have := opc_ule_f hn; change opc.toNat < 0x0010 at this; omega }
  try c0_hstraight
  refine wp_join_same (ts := []) (fun () => ¬ (0x0020 ≤ opc.toNat ∧ opc.toNat ≤ 0x003C))
    (fun _ () hnot3 => ?_) (fun _ hJ => ?_)
  rotate_left
  { c0_hstraight; refine wp_jnz_split' (fun hlo => ?_) (fun hn => ?_)
    · c0_hstraight; refine wp_jnz_split' (fun hhi => ?_) (fun hn => ?_)
      · c0_hfast_nogrp_nobound; apply hV
        have := opc_ule_t hlo; have := opc_ule_t hhi
        change 0x0020 ≤ _ at *; change _ ≤ 0x003C at *; omega
      · c0_hfast_nogrp_nobound; apply hJ (); intro _
        have := opc_ule_f hn; change 0x003C < opc.toNat at this; omega
    · c0_hfast_nogrp_nobound; apply hJ (); intro _
      have := opc_ule_f hn; change opc.toNat < 0x0020 at this; omega }
  try c0_hstraight
  refine wp_join_same (ts := []) (fun () => ¬ (0x0040 ≤ opc.toNat ∧ opc.toNat ≤ 0x0054))
    (fun _ () hnot4 => ?_) (fun _ hJ => ?_)
  rotate_left
  { c0_hstraight; refine wp_jnz_split' (fun hlo => ?_) (fun hn => ?_)
    · c0_hstraight; refine wp_jnz_split' (fun hhi => ?_) (fun hn => ?_)
      · c0_hfast_nogrp_nobound; apply hV
        have := opc_ule_t hlo; have := opc_ule_t hhi
        change 0x0040 ≤ _ at *; change _ ≤ 0x0054 at *; omega
      · c0_hfast_nogrp_nobound; apply hJ (); intro _
        have := opc_ule_f hn; change 0x0054 < opc.toNat at this; omega
    · c0_hfast_nogrp_nobound; apply hJ (); intro _
      have := opc_ule_f hn; change opc.toNat < 0x0040 at this; omega }
  try c0_hstraight
  refine wp_join_same (ts := []) (fun () => ¬ (0x0060 ≤ opc.toNat ∧ opc.toNat ≤ 0x0064))
    (fun _ () hnot5 => ?_) (fun _ hJ => ?_)
  rotate_left
  { c0_hstraight; refine wp_jnz_split' (fun hlo => ?_) (fun hn => ?_)
    · c0_hstraight; refine wp_jnz_split' (fun hhi => ?_) (fun hn => ?_)
      · c0_hfast_nogrp_nobound; apply hV
        have := opc_ule_t hlo; have := opc_ule_t hhi
        change 0x0060 ≤ _ at *; change _ ≤ 0x0064 at *; omega
      · c0_hfast_nogrp_nobound; apply hJ (); intro _
        have := opc_ule_f hn; change 0x0064 < opc.toNat at this; omega
    · c0_hfast_nogrp_nobound; apply hJ (); intro _
      have := opc_ule_f hn; change opc.toNat < 0x0060 at this; omega }
  try c0_hstraight
  refine wp_join_same (ts := []) (fun () => ¬ (0x0070 ≤ opc.toNat ∧ opc.toNat ≤ 0x0073))
    (fun _ () hnot6 => ?_) (fun _ hJ => ?_)
  rotate_left
  { c0_hstraight; refine wp_jnz_split' (fun hlo => ?_) (fun hn => ?_)
    · c0_hstraight; refine wp_jnz_split' (fun hhi => ?_) (fun hn => ?_)
      · c0_hfast_nogrp_nobound; apply hV
        have := opc_ule_t hlo; have := opc_ule_t hhi
        change 0x0070 ≤ _ at *; change _ ≤ 0x0073 at *; omega
      · c0_hfast_nogrp_nobound; apply hJ (); intro _
        have := opc_ule_f hn; change 0x0073 < opc.toNat at this; omega
    · c0_hfast_nogrp_nobound; apply hJ (); intro _
      have := opc_ule_f hn; change opc.toNat < 0x0070 at this; omega }
  try c0_hstraight
  refine wp_join_same (ts := []) (fun () => ¬ (0x0080 ≤ opc.toNat ∧ opc.toNat ≤ 0x0088))
    (fun _ () hnot7 => ?_) (fun _ hJ => ?_)
  rotate_left
  { c0_hstraight; refine wp_jnz_split' (fun hlo => ?_) (fun hn => ?_)
    · c0_hstraight; refine wp_jnz_split' (fun hhi => ?_) (fun hn => ?_)
      · c0_hfast_nogrp_nobound; apply hV
        have := opc_ule_t hlo; have := opc_ule_t hhi
        change 0x0080 ≤ _ at *; change _ ≤ 0x0088 at *; omega
      · c0_hfast_nogrp_nobound; apply hJ (); intro _
        have := opc_ule_f hn; change 0x0088 < opc.toNat at this; omega
    · c0_hfast_nogrp_nobound; apply hJ (); intro _
      have := opc_ule_f hn; change opc.toNat < 0x0080 at this; omega }
  try c0_hstraight
  refine wp_join_same (ts := []) (fun () => ¬ (0x0090 ≤ opc.toNat ∧ opc.toNat ≤ 0x0099))
    (fun _ () hnot8 => ?_) (fun _ hJ => ?_)
  rotate_left
  { c0_hstraight; refine wp_jnz_split' (fun hlo => ?_) (fun hn => ?_)
    · c0_hstraight; refine wp_jnz_split' (fun hhi => ?_) (fun hn => ?_)
      · c0_hfast_nogrp_nobound; apply hV
        have := opc_ule_t hlo; have := opc_ule_t hhi
        change 0x0090 ≤ _ at *; change _ ≤ 0x0099 at *; omega
      · c0_hfast_nogrp_nobound; apply hJ (); intro _
        have := opc_ule_f hn; change 0x0099 < opc.toNat at this; omega
    · c0_hfast_nogrp_nobound; apply hJ (); intro _
      have := opc_ule_f hn; change opc.toNat < 0x0090 at this; omega }
  try c0_hstraight
  refine wp_join_same (ts := []) (fun () => ¬ (0x00A0 ≤ opc.toNat ∧ opc.toNat ≤ 0x00AC))
    (fun _ () hnot9 => ?_) (fun _ hJ => ?_)
  rotate_left
  { c0_hstraight; refine wp_jnz_split' (fun hlo => ?_) (fun hn => ?_)
    · c0_hstraight; refine wp_jnz_split' (fun hhi => ?_) (fun hn => ?_)
      · c0_hfast_nogrp_nobound; apply hV
        have := opc_ule_t hlo; have := opc_ule_t hhi
        change 0x00A0 ≤ _ at *; change _ ≤ 0x00AC at *; omega
      · c0_hfast_nogrp_nobound; apply hJ (); intro _
        have := opc_ule_f hn; change 0x00AC < opc.toNat at this; omega
    · c0_hfast_nogrp_nobound; apply hJ (); intro _
      have := opc_ule_f hn; change opc.toNat < 0x00A0 at this; omega }
  try c0_hstraight
  refine wp_join_same (ts := []) (fun () => ¬ (0x00B0 ≤ opc.toNat ∧ opc.toNat ≤ 0x00B3))
    (fun _ () hnot10 => ?_) (fun _ hJ => ?_)
  rotate_left
  { c0_hstraight; refine wp_jnz_split' (fun hlo => ?_) (fun hn => ?_)
    · c0_hstraight; refine wp_jnz_split' (fun hhi => ?_) (fun hn => ?_)
      · c0_hfast_nogrp_nobound; apply hV
        have := opc_ule_t hlo; have := opc_ule_t hhi
        change 0x00B0 ≤ _ at *; change _ ≤ 0x00B3 at *; omega
      · c0_hfast_nogrp_nobound; apply hJ (); intro _
        have := opc_ule_f hn; change 0x00B3 < opc.toNat at this; omega
    · c0_hfast_nogrp_nobound; apply hJ (); intro _
      have := opc_ule_f hn; change opc.toNat < 0x00B0 at this; omega }
  try c0_hstraight
  refine wp_join_same (ts := []) (fun () => ¬ (0x00C0 ≤ opc.toNat ∧ opc.toNat ≤ 0x00CE))
    (fun _ () hnot11 => ?_) (fun _ hJ => ?_)
  rotate_left
  { c0_hstraight; refine wp_jnz_split' (fun hlo => ?_) (fun hn => ?_)
    · c0_hstraight; refine wp_jnz_split' (fun hhi => ?_) (fun hn => ?_)
      · c0_hfast_nogrp_nobound; apply hV
        have := opc_ule_t hlo; have := opc_ule_t hhi
        change 0x00C0 ≤ _ at *; change _ ≤ 0x00CE at *; omega
      · c0_hfast_nogrp_nobound; apply hJ (); intro _
        have := opc_ule_f hn; change 0x00CE < opc.toNat at this; omega
    · c0_hfast_nogrp_nobound; apply hJ (); intro _
      have := opc_ule_f hn; change opc.toNat < 0x00C0 at this; omega }
  try c0_hstraight
  refine wp_join_same (ts := []) (fun () => ¬ (0x00D0 ≤ opc.toNat ∧ opc.toNat ≤ 0x00D9))
    (fun _ () hnot12 => ?_) (fun _ hJ => ?_)
  rotate_left
  { c0_hstraight; refine wp_jnz_split' (fun hlo => ?_) (fun hn => ?_)
    · c0_hstraight; refine wp_jnz_split' (fun hhi => ?_) (fun hn => ?_)
      · c0_hfast_nogrp_nobound; apply hV
        have := opc_ule_t hlo; have := opc_ule_t hhi
        change 0x00D0 ≤ _ at *; change _ ≤ 0x00D9 at *; omega
      · c0_hfast_nogrp_nobound; apply hJ (); intro _
        have := opc_ule_f hn; change 0x00D9 < opc.toNat at this; omega
    · c0_hfast_nogrp_nobound; apply hJ (); intro _
      have := opc_ule_f hn; change opc.toNat < 0x00D0 at this; omega }
  c0_hstraight; refine wp_jnz_split' (fun hlo => ?_) (fun hn => ?_)
  · c0_hstraight; refine wp_jnz_split' (fun hhi => ?_) (fun hn => ?_)
    · c0_hfast_nogrp_nobound; apply hV
      have := opc_ule_t hlo; have := opc_ule_t hhi
      change 0x00E0 ≤ _ at *; change _ ≤ 0x00E9 at *; omega
    · c0_hfast_nogrp_nobound; apply h0; unfold rawValidStepOpc
      simp only [Bool.or_eq_false_iff, Bool.and_eq_false_iff, decide_eq_false_iff_not]
      have := opc_ule_f hn; change 0x00E9 < opc.toNat at this; omega
  · c0_hfast_nogrp_nobound; apply h0; unfold rawValidStepOpc
    simp only [Bool.or_eq_false_iff, Bool.and_eq_false_iff, decide_eq_false_iff_not]
    have := opc_ule_f hn; change opc.toNat < 0x00E0 at this; omega

/-! ## 4. `cpc_is_implies_node` & `cpc_check_step_prems` WP Proofs -/

private theorem isImpliesNodeB_eq_raw {p : Prob} {rom : List UInt8} {c : Cert}
    {in0 cert : List UInt8} {tid lhs rhs : BitVec 32} (hsp : splitIn0 in0 = some (p, rom))
    (hdc : decodeCert cert = some c) (htid : tid.toNat < p.nodes.size + c.nodesX.size) :
    let nr := rawNodeRec in0 cert tid.toNat
    isImpliesNodeB p c (UInt32.ofBitVec tid) (UInt32.ofBitVec lhs) (UInt32.ofBitVec rhs) =
      (nr.op_ar == 0x0002000C#32 && nr.a0 == lhs && nr.a1 == rhs) := by
  dsimp only
  have hwire := rawNodeRec_toWire?_of_decode hsp hdc htid
  unfold isImpliesNodeB
  dsimp only
  have hrecEq :
      (if h : (UInt32.ofBitVec tid).toNat < p.nodes.size then
        some p.nodes[(UInt32.ofBitVec tid).toNat]
      else if h2 : (UInt32.ofBitVec tid).toNat - p.nodes.size < c.nodesX.size then
        some c.nodesX[(UInt32.ofBitVec tid).toNat - p.nodes.size]
      else none) = ({ prob := p, cert := c } : DagView).nodeRec? tid.toNat := rfl
  rw [hrecEq]
  have hsome : ∃ r : NodeRec, ({ prob := p, cert := c } : DagView).nodeRec? tid.toNat = some r := by
    unfold DagView.nodeRec?
    by_cases h1 : tid.toNat < p.nodes.size
    · simp [h1]
    · have h2 : tid.toNat - p.nodes.size < c.nodesX.size := by omega
      simp [h1, h2]
  rcases hsome with ⟨r, hr⟩
  rw [hr] at hwire ⊢
  dsimp only
  unfold CpcNodeRec.toWire? NodeRec.ofRaw? at hwire
  simp only [bind, Option.bind] at hwire
  cases har : ArityCode.ofUInt16?
      (((UInt32.ofBitVec (rawNodeRec in0 cert tid.toNat).op_ar) >>> 16).toUInt16) with
  | none => rw [har] at hwire; cases hwire
  | some ar =>
    rw [har] at hwire
    simp only [Option.some.injEq] at hwire
    rw [← hwire]
    dsimp only
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.and_eq_true, beq_iff_eq, arityCode_beq_iff, UInt32.ofBitVec.injEq]
    constructor
    · rintro ⟨⟨⟨hop, har2⟩, ha0⟩, ha1⟩
      subst har2
      refine ⟨⟨?_, ha0⟩, ha1⟩
      have harU :
          (((UInt32.ofBitVec (rawNodeRec in0 cert tid.toNat).op_ar) >>> 16).toUInt16) = 2 :=
        (toUInt16_of_arityCodeOfUInt16? har).symm
      have hopBv : (BitVec.setWidth 16 (rawNodeRec in0 cert tid.toNat).op_ar) = 0x000C#16 :=
        congrArg UInt16.toBitVec hop
      have harBv :
          (BitVec.setWidth 16 ((rawNodeRec in0 cert tid.toNat).op_ar >>> 16)) = 2#16 := by
        simpa [UInt32.toBitVec_toUInt16, UInt32.toBitVec_shiftRight, BitVec.ushiftRight_eq']
          using congrArg UInt16.toBitVec harU
      have hlo : (rawNodeRec in0 cert tid.toNat).op_ar.toNat % 65536 = 12 := by
        simpa [BitVec.toNat_setWidth] using congrArg BitVec.toNat hopBv
      have hhi : ((rawNodeRec in0 cert tid.toNat).op_ar.toNat / 65536) % 65536 = 2 := by
        simpa [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
          using congrArg BitVec.toNat harBv
      have hwLt := (rawNodeRec in0 cert tid.toNat).op_ar.isLt
      exact BitVec.eq_of_toNat_eq (by change _ = 131084; omega)
    · rintro ⟨⟨hw, ha0⟩, ha1⟩
      refine ⟨⟨⟨?_, ?_⟩, ha0⟩, ha1⟩
      · rw [hw]; rfl
      · rw [hw] at har
        cases har; rfl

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
    simp only [Bool.and_eq_true, beq_iff_eq] at hpWf
    rw [hpWf.1.1.1.1.1.1.1.2, hpHdr]
  have hcNodesSz : c.nodesX.size = (certHdrAt cert).toWire.nNodesX.toNat := by
    unfold Cert.WellFramed Cert.wellFramedB at hcWf
    simp only [Bool.and_eq_true, beq_iff_eq] at hcWf
    rw [hcWf.1.1.1.1.1.1.1.2, hcHdr]
  have htidBnd : tid.toNat < rawNodeBound true in0 cert := by
    unfold rawNodeBound; simp only [↓reduceIte]; omega
  have hmBufs : (cpcBufs true in0Ptr in0 certPtr cert ⋆ R) m := by
    unfold cpcBufs; simpa [sep_assoc] using hm
  rw [isImpliesNodeB_eq_raw hsp hdc htid] at hQ
  unfold Func.wp cpc_is_implies_node_body
  sym =>
    fsteps_nogrp
    ftactic =>
      apply wp_call_of_spec
      dsimp only [vals, Arg.val]
      apply hAddr
      refine ⟨true, in0, cert, R, hdag, htidBnd, hmBufs, ?_⟩
      obtain ⟨Rnode, hmNode⟩ := focus_rawNodeRec hdag htidBnd hmBufs
      clear hm hmBufs
      let nr := rawNodeRec in0 cert tid.toNat
      change (bytes (rawNodeAddr in0Ptr certPtr in0 cert tid.toNat) nr.toBytes ⋆ Rnode) m at hmNode
      try c0_hstraight
      refine wp_load_bytes_off 8 rfl (by decide) hmNode (congrArg (_ + ·) rfl)
        (by rw [nr.toBytes_length]; decide) (by rw [nr.toBytes_length]; decide)
        nr.slice_op_ar ?_
      c0_hstraight
      refine wp_jnz_split' (fun hopEq => ?_) (fun hopNe => ?_)
      · refine wp_load_bytes_zero rfl (by decide) hmNode rfl
          (by rw [nr.toBytes_length]; decide) (by rw [nr.toBytes_length]; decide)
          nr.slice_a0 ?_
        c0_hstraight
        refine wp_jnz_split' (fun ha0Eq => ?_) (fun ha0Ne => ?_)
        · c0_hstraight
          refine wp_load_bytes_off 4 rfl (by decide) hmNode (congrArg (_ + ·) rfl)
            (by rw [nr.toBytes_length]; decide) (by rw [nr.toBytes_length]; decide)
            nr.slice_a1 ?_
          c0_hfast_nobound
          · have htrue : (nr.op_ar == 0x0002000C#32 && nr.a0 == lhs && nr.a1 == rhs) = true := by
              dsimp only [Arg.val] at hopEq ha0Eq
              simp only [Bool.and_eq_true, beq_iff_eq]
              exact ⟨⟨of_decide_eq_true hopEq, of_decide_eq_true ha0Eq⟩, by bv_omega⟩
            simpa [nr, htrue] using hQ
          · have hfalse : (nr.op_ar == 0x0002000C#32 && nr.a0 == lhs && nr.a1 == rhs) = false := by
              simp only [Bool.and_eq_false_iff, beq_eq_false_iff_ne, ne_eq]
              exact Or.inr (by bv_omega)
            simpa [nr, hfalse] using hQ
        · c0_hfast_nobound
          have hfalse : (nr.op_ar == 0x0002000C#32 && nr.a0 == lhs && nr.a1 == rhs) = false := by
            dsimp only [Arg.val] at ha0Ne
            simp only [Bool.and_eq_false_iff, beq_eq_false_iff_ne, ne_eq]
            exact Or.inl (Or.inr (of_decide_eq_false ha0Ne))
          simpa [nr, hfalse] using hQ
      · c0_hfast_nobound
        have hfalse : (nr.op_ar == 0x0002000C#32 && nr.a0 == lhs && nr.a1 == rhs) = false := by
          dsimp only [Arg.val] at hopNe
          simp only [Bool.and_eq_false_iff, beq_eq_false_iff_ne, ne_eq]
          exact Or.inl (Or.inl (of_decide_eq_false hopNe))
        simpa [nr, hfalse] using hQ

public theorem cpc_check_step_prems_wp (Γ : Env)
    (hRd32 : Γ.Has "cpc_rd_u32" cpcRdU32Spec) :
    ∀ xs m Q X, cpcCheckStepPremsSpec xs m Q X →
      Func.wp Γ cpc_check_step_prems_body xs m Q X := by
  rintro ⟨stepBase, pos, nPrem, stepIdx, factBase, ⟨⟩⟩ m Q X
    ⟨certPtr, cert, stepWordOff, factWords, R, hsb, hcFit, hfFit, hnMax, hsLe, hlen, hm, hQ⟩
  have herr0 : Q (0#64, ()) m :=
    hQ 0#64 (Or.inl rfl) (fun h => absurd h (by decide))
  have hnPremMax : nPrem.toNat < 4294967295 := by simpa [noneId] using hnMax
  have hmCert : (bytes certPtr cert ⋆ (array (t := i32) factBase factWords ⋆ R)) m := by
    framecalc using hm
  unfold Func.wp cpc_check_step_prems_body
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_loop_inv_same (ts := [i32])
        (fun (j, ()) =>
          j.toNat ≤ nPrem.toNat ∧
          ∀ k < j.toNat,
            let pf := u32AtBytes cert (stepWordOff + pos.toNat + 4 + k)
            pf < stepIdx.toNat ∧ factWords.getD pf 0xFFFFFFFF#32 ≠ 0xFFFFFFFF#32)
        (fun (j, ()) => nPrem.toNat - j.toNat)
        (fun _j0 _hJ => ?_) (fun _jL (j, ()) hinv _ih => ?_)
      · sym =>
          fsteps
          tactic =>
            exact ⟨Nat.zero_le _, fun k hk => absurd hk (Nat.not_lt_zero k)⟩
      · rcases hinv with ⟨hj_le, hok⟩
        sym =>
          fsteps_nogrp
          · ftactic =>
              have hj_lt : j.toNat < nPrem.toNat := by bv_omega
              have hposJ :
                  ((pos + (4 : Val i64)) + BitVec.setWidth 64 j).toNat =
                    pos.toNat + 4 + j.toNat := by
                change ((pos + 4#64) + BitVec.setWidth 64 j).toNat = _
                rw [bv64_add_toNat (by
                    rw [bv64_add_toNat (by
                      rw [show (4#64 : BitVec 64).toNat = 4 from rfl]; omega),
                      show (4#64 : BitVec 64).toNat = 4 from rfl, bv32_setWidth64_toNat]
                    omega),
                  bv64_add_toNat (by
                    rw [show (4#64 : BitVec 64).toNat = 4 from rfl]; omega),
                  show (4#64 : BitVec 64).toNat = 4 from rfl, bv32_setWidth64_toNat]
              apply wp_call_of_spec
              dsimp only [vals, Arg.val]
              apply hRd32
              refine ⟨certPtr, cert, stepWordOff, array (t := i32) factBase factWords ⋆ R,
                hsb, hcFit, ?_, hmCert, ?_⟩
              · rw [hposJ]; omega
              · rw [hposJ]
                have haddAssoc :
                    stepWordOff + (pos.toNat + 4 + j.toNat) =
                      stepWordOff + pos.toNat + 4 + j.toNat := by omega
                rw [haddAssoc]
                let pfN := u32AtBytes cert (stepWordOff + pos.toNat + 4 + j.toNat)
                have hpf32 : pfN < 2 ^ 32 := u32AtBytes_lt _ _
                have hpfBvNat : (BitVec.ofNat 32 pfN).toNat = pfN := by
                  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hpf32]
                c0_hstraight
                refine wp_jnz_split' (fun _ => by c0_hfast_nogrp_nobound; exact herr0)
                  (fun hltB => ?_)
                have hpfLtS : pfN < stepIdx.toNat := by
                  dsimp only [Arg.val] at hltB
                  simp only [BitVec.ule, decide_eq_false_iff_not, Nat.not_le] at hltB
                  rwa [hpfBvNat] at hltB
                have hpfLtF : pfN < factWords.length := Nat.lt_of_lt_of_le hpfLtS hsLe
                have hmFact : (array (t := i32) factBase factWords ⋆
                    (bytes certPtr cert ⋆ R)) m := by
                  framecalc using hm
                try c0_hstraight
                have haddrEq :
                    factBase + BitVec.setWidth 64 (BitVec.ofNat 32 pfN) * (4 : Val i64) =
                      factBase + BitVec.ofNat 64 (i32.bytes * pfN) := by
                  change factBase + BitVec.setWidth 64 (BitVec.ofNat 32 pfN) * 4#64 =
                    factBase + BitVec.ofNat 64 (4 * pfN)
                  congr 1
                  apply BitVec.eq_of_toNat_eq
                  rw [BitVec.toNat_mul, bv32_setWidth64_toNat, hpfBvNat,
                    show (4#64 : BitVec 64).toNat = 4 from rfl,
                    bv64_ofNat_toNat_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
                    Nat.mul_comm]
                refine FC.C0Stepper.wp_load_of Γ _ X i32 _ _ m (factWords[pfN]'hpfLtF) ?_ ?_
                · dsimp only [Arg.val]
                  rw [haddrEq]
                  exact loadVal_array (t := i32) (by decide) hpfLtF hmFact
                · c0_hfast_nobound
                  · exact herr0
                  · have hs1 : (j + (1 : Val i32)).toNat = j.toNat + 1 := by
                      change (j + 1#32).toNat = j.toNat + 1
                      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
                    apply _ih
                    · dsimp only; rw [hs1]; omega
                    · dsimp only; rw [hs1]
                      refine ⟨by omega, fun k hk => ?_⟩
                      by_cases hkj : k = j.toNat
                      · subst hkj
                        have hgetEq : factWords[pfN]'hpfLtF = factWords.getD pfN 0xFFFFFFFF#32 := by
                          simp [List.getD_eq_getElem?_getD, hpfLtF]
                        exact ⟨hpfLtS, by rw [← hgetEq]; bv_omega⟩
                      · exact hok k (by omega)
          · tactic =>
              have hj_eq : j.toNat = nPrem.toNat := by bv_omega
              exact hQ 1#64 (Or.inr rfl) (fun _ => hj_eq ▸ hok)

/-! ## 5. `cpc_carve_work` WP Proof (`O(1)` Header Loads & 21 `CpcState` Field Stores) -/

private theorem pull3_of_sep {A B C D : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ (B ⋆ (C ⋆ D))) m) : (C ⋆ (A ⋆ B ⋆ D)) m := sep_cast h (by ac_rfl)
private theorem pull4_of_sep {A B C D E : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ (B ⋆ (C ⋆ (D ⋆ E)))) m) : (D ⋆ (A ⋆ B ⋆ C ⋆ E)) m := sep_cast h (by ac_rfl)
private theorem ld_ph_hdr {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {base : BitVec 64} (off : Nat) (ph : CpcProbHdr) {v : BitVec 32} {R : Mem 64 → Prop}
    {a : Arg Val i64} {k : Val i32 → Expr Val Cont rs}
    (hm : (bytes base ph.toBytes ⋆ R) m) (hb : off + 4 ≤ 64)
    (hsl : (ph.toBytes.drop off).take 4 = Int.toBytes 4 v.toInt)
    (hk : wp Γ Q X (k v) m) (ha : a.val = base + BitVec.ofNat 64 off := by rfl) :
    wp Γ Q X (.load i32 a k) m :=
  wp_load_hdr64_u32 off hm ha ph.toBytes_length hb hsl hk
private theorem ld_ch_hdr {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {base : BitVec 64} (off : Nat) (ch : CpcCertHdr) {v : BitVec 32} {R : Mem 64 → Prop}
    {a : Arg Val i64} {k : Val i32 → Expr Val Cont rs}
    (hm : (bytes base ch.toBytes ⋆ R) m) (hb : off + 4 ≤ 64)
    (hsl : (ch.toBytes.drop off).take 4 = Int.toBytes 4 v.toInt)
    (hk : wp Γ Q X (k v) m) (ha : a.val = base + BitVec.ofNat 64 off := by rfl) :
    wp Γ Q X (.load i32 a k) m :=
  wp_load_hdr64_u32 off hm ha ch.toBytes_length hb hsl hk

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
  have hnStepsMax : c.header.nSteps.toNat < noneId.toNat := by
    rw [hcHdr]; exact hcf.2.2.2.1
  have htotN32 : p.header.nNodes.toNat + c.header.nNodesX.toNat < 2 ^ 32 := by
    simpa [noneId] using Nat.lt_trans htotNBnd (by decide)
  have hwp := workLayout_props p.header.nNodes.toNat c.header htotN32
  dsimp only at hwp
  generalize hwl : computeWorkLayout p.header.nNodes.toNat c.header = wl at hwp
  rcases hwp with ⟨hfOff, hfLeSc, hscOff, hfCapEq, hfCapGe, hmkOff, hmkLeScr, hscrOff,
    hmCapEq, hmCapGe, htotOff, hscrLeTot, htotLt40⟩
  unfold Func.wp cpc_carve_work_body
  c0_hstraight
  refine wp_jnz_split' (fun _ => by c0_hfast_nogrp_nobound; exact herr0) (fun hnwF => ?_)
  have hworkFit : workPtr.toNat + workLen.toNat < 2 ^ 64 := ult_sub_max_false_toNat hnwF
  clear hnwF
  -- Focus `ph` and `ch` once as opaque variables (`O(1)` loads!)
  have hmIn0 : (bytes in0Ptr in0 ⋆ (bytes certPtr cert ⋆ region workPtr workLen.toNat ⋆ R)) m := by
    framecalc using hm
  obtain ⟨ph, hphEq, hmPh⟩ : ∃ ph : CpcProbHdr, probHdrAt in0 = ph ∧
      (bytes in0Ptr ph.toBytes ⋆
        (bytes (in0Ptr + 64#64) (in0.drop 64) ⋆
         (bytes certPtr cert ⋆ region workPtr workLen.toNat ⋆ R))) m :=
    ⟨probHdrAt in0, rfl, bytes_focus_probHdr hpf.1 (by omega) hmIn0⟩
  have hmCert : (bytes certPtr cert ⋆
      (bytes in0Ptr ph.toBytes ⋆ bytes (in0Ptr + 64#64) (in0.drop 64) ⋆
       region workPtr workLen.toNat ⋆ R)) m := by
    framecalc using hmPh
  obtain ⟨ch, hchEq, hmCh⟩ : ∃ ch : CpcCertHdr, certHdrAt cert = ch ∧
      (bytes certPtr ch.toBytes ⋆
        (bytes (certPtr + 64#64) (cert.drop 64) ⋆
         (bytes in0Ptr ph.toBytes ⋆ bytes (in0Ptr + 64#64) (in0.drop 64) ⋆
          region workPtr workLen.toNat ⋆ R))) m :=
    ⟨certHdrAt cert, rfl, bytes_focus_certHdr hcf.1 (by omega) hmCert⟩
  clear hmIn0 hmCert
  -- Step the 9 header loads (`ph->n_sorts`, `ch->n_sorts_x`, `ph->n_syms`, `ch->n_syms_x`,
  -- `ph->n_nodes`, `ch->n_nodes_x`, `ch->n_steps`, `ch->max_depth`, `ch->scratch_bytes`) in `O(1)`!
  iterate 9
    ((try c0_hstraight)
     first
     | refine ld_ph_hdr 8 ph hmPh (by decide) ph.slice_n_sorts ?_
     | refine ld_ph_hdr 12 ph hmPh (by decide) ph.slice_n_syms ?_
     | refine ld_ph_hdr 16 ph hmPh (by decide) ph.slice_n_nodes ?_
     | refine ld_ch_hdr 8 ch hmCh (by decide) ch.slice_n_sorts_x ?_
     | refine ld_ch_hdr 12 ch hmCh (by decide) ch.slice_n_syms_x ?_
     | refine ld_ch_hdr 16 ch hmCh (by decide) ch.slice_n_nodes_x ?_
     | refine ld_ch_hdr 28 ch hmCh (by decide) ch.slice_n_steps ?_
     | refine ld_ch_hdr 36 ch hmCh (by decide) ch.slice_max_depth ?_
     | refine ld_ch_hdr 40 ch hmCh (by decide) ch.slice_scratch_bytes ?_)
  try c0_hstraight
  clear hmPh hmCh
  have hpNS : ph.n_sorts = p.header.nSorts.toBitVec := by
    rw [← hphEq]; exact congrArg UInt32.toBitVec ((congrArg ProbHeader.nSorts hpHdr).symm)
  have hpNSy : ph.n_syms = p.header.nSyms.toBitVec := by
    rw [← hphEq]; exact congrArg UInt32.toBitVec ((congrArg ProbHeader.nSyms hpHdr).symm)
  have hpNN : ph.n_nodes = p.header.nNodes.toBitVec := by
    rw [← hphEq]; exact congrArg UInt32.toBitVec ((congrArg ProbHeader.nNodes hpHdr).symm)
  have hcNS : ch.n_sorts_x = c.header.nSortsX.toBitVec := by
    rw [← hchEq]; exact congrArg UInt32.toBitVec ((congrArg CertHeader.nSortsX hcHdr).symm)
  have hcNSy : ch.n_syms_x = c.header.nSymsX.toBitVec := by
    rw [← hchEq]; exact congrArg UInt32.toBitVec ((congrArg CertHeader.nSymsX hcHdr).symm)
  have hcNN : ch.n_nodes_x = c.header.nNodesX.toBitVec := by
    rw [← hchEq]; exact congrArg UInt32.toBitVec ((congrArg CertHeader.nNodesX hcHdr).symm)
  have hcSt : ch.n_steps = c.header.nSteps.toBitVec := by
    rw [← hchEq]; exact congrArg UInt32.toBitVec ((congrArg CertHeader.nSteps hcHdr).symm)
  have hcMd : ch.max_depth = c.header.maxDepth.toBitVec := by
    rw [← hchEq]; exact congrArg UInt32.toBitVec ((congrArg CertHeader.maxDepth hcHdr).symm)
  have hcSb : ch.scratch_bytes = c.header.scratchBytes.toBitVec := by
    rw [← hchEq]; exact congrArg UInt32.toBitVec ((congrArg CertHeader.scratchBytes hcHdr).symm)
  rw [hpNS, hpNSy, hpNN, hcNS, hcNSy, hcNN, hcSt, hcMd, hcSb]
  have htotNodesBv :
      (p.header.nNodes.toBitVec + c.header.nNodesX.toBitVec).toNat =
        p.header.nNodes.toNat + c.header.nNodesX.toNat := by
    rw [BitVec.toNat_add, UInt32.toNat_toBitVec, UInt32.toNat_toBitVec,
      Nat.mod_eq_of_lt htotN32]
  have hnot7Eq : ~~~7#64 = 0xFFFFFFFFFFFFFFF8#64 := rfl
  have hsh2Eq (x : BitVec 64) : x <<< (2 : Nat) = x <<< 2#64 := rfl
  have hsh3Eq (x : BitVec 64) : x <<< (3 : Nat) = x <<< 3#64 := rfl
  have h7Eq : (OfNat.ofNat 7 : BitVec 64) = 7#64 := rfl
  have h128Eq : (OfNat.ofNat 128 : BitVec 64) = 128#64 := rfl
  have hscopeOffBv :
      ((128#64 + (BitVec.setWidth 64 c.header.nSteps.toBitVec <<< 2#64) + 7#64) &&&
        0xFFFFFFFFFFFFFFF8#64) = BitVec.ofNat 64 wl.scopeOff := by
    have h1 := bv64_align8_add_shl2 (off := 128) (n := c.header.nSteps.toBitVec) (by decide)
    rwa [UInt32.toNat_toBitVec, ← hscOff] at h1
  have hmarkOffBv :
      ((BitVec.ofNat 64 wl.scopeOff +
          (BitVec.setWidth 64 c.header.maxDepth.toBitVec <<< 3#64) + 7#64) &&&
        0xFFFFFFFFFFFFFFF8#64) = BitVec.ofNat 64 wl.markOff := by
    have hmdLt : c.header.maxDepth.toNat < 2 ^ 32 := c.header.maxDepth.toBitVec.isLt
    have hsum : (BitVec.ofNat 64 wl.scopeOff +
        (BitVec.setWidth 64 c.header.maxDepth.toBitVec <<< 3#64)).toNat =
        wl.scopeOff + 8 * c.header.maxDepth.toNat := by
      rw [bv32_sw64_shl3_eq, UInt32.toNat_toBitVec,
        bv64_add_toNat (by
          rw [bv64_ofNat_toNat_of_lt (by omega), bv64_ofNat_toNat_of_lt (by omega)]; omega),
        bv64_ofNat_toNat_of_lt (by omega), bv64_ofNat_toNat_of_lt (by omega)]
    rw [bv64_align8_eq (by rw [hsum]; omega), hsum]
    have hal : Wire.align8 (wl.scopeOff + 8 * c.header.maxDepth.toNat) = wl.markOff := by
      rw [hmkOff]
      have h8 : wl.scopeOff % 8 = 0 := by rw [hscOff]; exact Wire.align8_mod _
      unfold Wire.align8; omega
    rw [hal]
  have hscratchOffBv :
      ((BitVec.ofNat 64 wl.markOff +
          (BitVec.setWidth 64 (p.header.nNodes.toBitVec + c.header.nNodesX.toBitVec) <<< 2#64) +
        7#64) &&& 0xFFFFFFFFFFFFFFF8#64) = BitVec.ofNat 64 wl.scratchOff := by
    have h1 := bv64_align8_add_shl2 (off := wl.markOff)
      (n := p.header.nNodes.toBitVec + c.header.nNodesX.toBitVec) (by omega)
    rwa [htotNodesBv, ← hscrOff] at h1
  have htotWorkBv :
      ((BitVec.ofNat 64 wl.scratchOff +
          BitVec.setWidth 64 c.header.scratchBytes.toBitVec + 7#64) &&&
        0xFFFFFFFFFFFFFFF8#64) = BitVec.ofNat 64 wl.totalBytes := by
    have hsbLt : c.header.scratchBytes.toNat < 2 ^ 32 := c.header.scratchBytes.toBitVec.isLt
    have hsum : (BitVec.ofNat 64 wl.scratchOff +
        BitVec.setWidth 64 c.header.scratchBytes.toBitVec).toNat =
        wl.scratchOff + c.header.scratchBytes.toNat := by
      rw [bv64_add_toNat (by
          rw [bv64_ofNat_toNat_of_lt (by omega), bv32_setWidth64_toNat,
            UInt32.toNat_toBitVec]; omega),
        bv64_ofNat_toNat_of_lt (by omega), bv32_setWidth64_toNat, UInt32.toNat_toBitVec]
    rw [bv64_align8_eq (by rw [hsum]; omega), hsum, ← htotOff]
  refine wp_jnz_split' (fun _ => by c0_hfast_nogrp_nobound; exact herr0) (fun hltWF => ?_)
  dsimp only [Arg.val, Val, i64, i32] at hltWF
  simp only [h7Eq, h128Eq] at hltWF
  simp only [hnot7Eq, hsh2Eq, hsh3Eq] at hltWF
  rw [hscopeOffBv, hmarkOffBv, hscratchOffBv, htotWorkBv] at hltWF
  have hwlLe : wl.totalBytes ≤ workLen.toNat := by
    simp only [BitVec.ult, decide_eq_false_iff_not, Nat.not_lt,
      bv64_ofNat_toNat_of_lt (by omega : wl.totalBytes < 2 ^ 64)] at hltWF
    exact hltWF
  clear hltWF
  have hmReg : (region workPtr workLen.toNat ⋆
      (bytes in0Ptr ph.toBytes ⋆
       (bytes certPtr ch.toBytes ⋆
        (bytes (in0Ptr + 64#64) (in0.drop 64) ⋆
         bytes (certPtr + 64#64) (cert.drop 64) ⋆ R)))) m := by
    rw [bytes_prefix in0Ptr in0 64 hpf.1 (by omega), ← probHdrAt_toBytes hpf.1, hphEq,
      bytes_prefix certPtr cert 64 hcf.1 (by omega), ← certHdrAt_toBytes hcf.1, hchEq] at hm
    framecalc using hm
  obtain ⟨ws0, hfact0, hscope0, hmark0, hmWs⟩ :=
    region_carve_cpcWork htotN32 hworkFit (by rwa [hwl]) hmReg
  rw [hwl] at hfact0 hmark0 hmWs
  clear hm hmReg herr0
  focus_slice .state at hmWs
  rw [sep_assoc] at hmWs
  generalize (m : Mem 64) = mSt at hmWs ⊢
  repeat
    ((try c0_hstraight)
     first
     | refine ld_ph_hdr 8 ph (pull3_of_sep hmWs) (by decide) ph.slice_n_sorts ?_
     | refine ld_ph_hdr 12 ph (pull3_of_sep hmWs) (by decide) ph.slice_n_syms ?_
     | refine ld_ph_hdr 16 ph (pull3_of_sep hmWs) (by decide) ph.slice_n_nodes ?_
     | refine ld_ch_hdr 8 ch (pull4_of_sep hmWs) (by decide) ch.slice_n_sorts_x ?_
     | refine ld_ch_hdr 12 ch (pull4_of_sep hmWs) (by decide) ch.slice_n_syms_x ?_
     | refine ld_ch_hdr 16 ch (pull4_of_sep hmWs) (by decide) ch.slice_n_nodes_x ?_
     | refine ld_ch_hdr 28 ch (pull4_of_sep hmWs) (by decide) ch.slice_n_steps ?_
     | refine ld_ch_hdr 36 ch (pull4_of_sep hmWs) (by decide) ch.slice_max_depth ?_
     | refine ld_ch_hdr 40 ch (pull4_of_sep hmWs) (by decide) ch.slice_scratch_bytes ?_
     | (refine wp_store_state_0 hmWs rfl ?_; clear mSt hmWs; intro mSt hmWs)
     | (refine wp_store_state_u64 8 hmWs (congrArg (_ + ·) rfl) (by decide)
          (CpcState.set_in0_len_toBytes _ _) ?_; clear mSt hmWs; intro mSt hmWs)
     | (refine wp_store_state_u64 16 hmWs (congrArg (_ + ·) rfl) (by decide)
          (CpcState.set_cert_ptr_toBytes _ _) ?_; clear mSt hmWs; intro mSt hmWs)
     | (refine wp_store_state_u64 24 hmWs (congrArg (_ + ·) rfl) (by decide)
          (CpcState.set_cert_len_toBytes _ _) ?_; clear mSt hmWs; intro mSt hmWs)
     | (refine wp_store_state_u64 32 hmWs (congrArg (_ + ·) rfl) (by decide)
          (CpcState.set_work_ptr_toBytes _ _) ?_; clear mSt hmWs; intro mSt hmWs)
     | (refine wp_store_state_u64 40 hmWs (congrArg (_ + ·) rfl) (by decide)
          (CpcState.set_work_len_toBytes _ _) ?_; clear mSt hmWs; intro mSt hmWs)
     | (refine wp_store_state_u64 48 hmWs (congrArg (_ + ·) rfl) (by decide)
          (CpcState.set_fact_off_toBytes _ _) ?_; clear mSt hmWs; intro mSt hmWs)
     | (refine wp_store_state_u64 56 hmWs (congrArg (_ + ·) rfl) (by decide)
          (CpcState.set_scope_off_toBytes _ _) ?_; clear mSt hmWs; intro mSt hmWs)
     | (refine wp_store_state_u64 64 hmWs (congrArg (_ + ·) rfl) (by decide)
          (CpcState.set_mark_off_toBytes _ _) ?_; clear mSt hmWs; intro mSt hmWs)
     | (refine wp_store_state_u64 72 hmWs (congrArg (_ + ·) rfl) (by decide)
          (CpcState.set_scratch_off_toBytes _ _) ?_; clear mSt hmWs; intro mSt hmWs)
     | (refine wp_store_state_u64 80 hmWs (congrArg (_ + ·) rfl) (by decide)
          (CpcState.set_scratch_top_toBytes _ _) ?_; clear mSt hmWs; intro mSt hmWs)
     | (refine wp_store_state_u32 88 hmWs (congrArg (_ + ·) rfl) (by decide)
          (CpcState.set_n_sorts_toBytes _ _) ?_; clear mSt hmWs; intro mSt hmWs)
     | (refine wp_store_state_u32 92 hmWs (congrArg (_ + ·) rfl) (by decide)
          (CpcState.set_n_syms_toBytes _ _) ?_; clear mSt hmWs; intro mSt hmWs)
     | (refine wp_store_state_u32 96 hmWs (congrArg (_ + ·) rfl) (by decide)
          (CpcState.set_n_nodes_toBytes _ _) ?_; clear mSt hmWs; intro mSt hmWs)
     | (refine wp_store_state_u32 100 hmWs (congrArg (_ + ·) rfl) (by decide)
          (CpcState.set_total_sorts_toBytes _ _) ?_; clear mSt hmWs; intro mSt hmWs)
     | (refine wp_store_state_u32 104 hmWs (congrArg (_ + ·) rfl) (by decide)
          (CpcState.set_total_syms_toBytes _ _) ?_; clear mSt hmWs; intro mSt hmWs)
     | (refine wp_store_state_u32 108 hmWs (congrArg (_ + ·) rfl) (by decide)
          (CpcState.set_total_nodes_toBytes _ _) ?_; clear mSt hmWs; intro mSt hmWs)
     | (refine wp_store_state_u32 112 hmWs (congrArg (_ + ·) rfl) (by decide)
          (CpcState.set_n_steps_toBytes _ _) ?_; clear mSt hmWs; intro mSt hmWs)
     | (refine wp_store_state_u32 116 hmWs (congrArg (_ + ·) rfl) (by decide)
          (CpcState.set_max_depth_toBytes _ _) ?_; clear mSt hmWs; intro mSt hmWs)
     | (refine wp_store_state_u32 120 hmWs (congrArg (_ + ·) rfl) (by decide)
          (CpcState.set_cur_depth_toBytes _ _) ?_; clear mSt hmWs; intro mSt hmWs)
     | (refine wp_store_state_u32 124 hmWs (congrArg (_ + ·) rfl) (by decide)
          (CpcState.set_mark_epoch_toBytes _ _) ?_; clear mSt hmWs; intro mSt hmWs))
  try c0_hstraight
  dsimp only [Arg.val, Val, i64, i32, Ws.Store.get] at hmWs ⊢
  have h0_32 : (OfNat.ofNat 0 : BitVec 32) = 0#32 := rfl
  (try simp only [h0_32] at hmWs); (try simp only [h0_32])
  (try simp only [h7Eq, h128Eq, hnot7Eq, hsh2Eq, hsh3Eq] at hmWs)
  (try simp only [h7Eq, h128Eq, hnot7Eq, hsh2Eq, hsh3Eq])
  (try simp only [hpNS, hpNSy, hpNN, hcSt, hcMd] at hmWs)
  (try simp only [hscopeOffBv, hmarkOffBv, hscratchOffBv] at hmWs)
  (try simp only [hcSt]); (try simp only [hpNN]); (try simp only [hcNN])
  (try simp only [hscopeOffBv]); (try simp only [hmarkOffBv])
  let stExpect := mkExpectedCpcState in0Ptr in0Len certPtr certLen workPtr workLen p c 0#32
  have htotSortsBv :
      p.header.nSorts.toBitVec + c.header.nSortsX.toBitVec =
        BitVec.ofNat 32 (p.header.nSorts.toNat + c.header.nSortsX.toNat) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, UInt32.toNat_toBitVec, UInt32.toNat_toBitVec]
  have htotSymsBv :
      p.header.nSyms.toBitVec + c.header.nSymsX.toBitVec =
        BitVec.ofNat 32 (p.header.nSyms.toNat + c.header.nSymsX.toNat) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, UInt32.toNat_toBitVec, UInt32.toNat_toBitVec]
  have htotNodesBvEq :
      p.header.nNodes.toBitVec + c.header.nNodesX.toBitVec =
        BitVec.ofNat 32 (p.header.nNodes.toNat + c.header.nNodesX.toNat) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, UInt32.toNat_toBitVec, UInt32.toNat_toBitVec]
  have hfactOffBv : (128 : BitVec 64) = BitVec.ofNat 64 wl.factOff := by
    rw [hfOff]; rfl
  have hstSetEq :
      (((((((((((((((((((((ws0.state.set_in0_ptr in0Ptr).set_in0_len in0Len).set_cert_ptr
        certPtr).set_cert_len certLen).set_work_ptr workPtr).set_work_len
        workLen).set_fact_off 128#64).set_scope_off
        (BitVec.ofNat 64 wl.scopeOff)).set_mark_off
        (BitVec.ofNat 64 wl.markOff)).set_scratch_off
        (BitVec.ofNat 64 wl.scratchOff)).set_scratch_top
        (BitVec.ofNat 64 wl.scratchOff)).set_n_sorts
        p.header.nSorts.toBitVec).set_n_syms
        p.header.nSyms.toBitVec).set_n_nodes
        p.header.nNodes.toBitVec).set_total_sorts
        (p.header.nSorts.toBitVec + c.header.nSortsX.toBitVec)).set_total_syms
        (p.header.nSyms.toBitVec + c.header.nSymsX.toBitVec)).set_total_nodes
        (p.header.nNodes.toBitVec + c.header.nNodesX.toBitVec)).set_n_steps
        c.header.nSteps.toBitVec).set_max_depth
        c.header.maxDepth.toBitVec).set_cur_depth 0#32).set_mark_epoch 0#32) =
        stExpect := by
    cases ws0.state
    dsimp only [stExpect, mkExpectedCpcState,
      CpcState.set_in0_ptr, CpcState.set_in0_len,
      CpcState.set_cert_ptr, CpcState.set_cert_len,
      CpcState.set_work_ptr, CpcState.set_work_len,
      CpcState.set_fact_off, CpcState.set_scope_off,
      CpcState.set_mark_off, CpcState.set_scratch_off,
      CpcState.set_scratch_top, CpcState.set_n_sorts,
      CpcState.set_n_syms, CpcState.set_n_nodes,
      CpcState.set_total_sorts, CpcState.set_total_syms,
      CpcState.set_total_nodes, CpcState.set_n_steps,
      CpcState.set_max_depth, CpcState.set_cur_depth,
      CpcState.set_mark_epoch]
    rw [hwl, ← hfactOffBv, ← htotSortsBv, ← htotSymsBv, ← htotNodesBvEq]; rfl
  rw [hstSetEq] at hmWs
  have hmWs' :
      (bytes workPtr stExpect.toBytes ⋆
        (Ws.Rest (cpcWorkSchema workPtr wl (workLen.toNat - wl.scratchOff)).toSetLens.toStateLens
            ws0 [.state] ⋆
         (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ R))) mSt := by
    have hre :
        ((bytes in0Ptr ph.toBytes ⋆ bytes (in0Ptr + 64#64) (in0.drop 64)) ⋆
         ((bytes certPtr ch.toBytes ⋆ bytes (certPtr + 64#64) (cert.drop 64)) ⋆
          bytes workPtr stExpect.toBytes ⋆
          Ws.Rest (cpcWorkSchema workPtr wl (workLen.toNat - wl.scratchOff)).toSetLens.toStateLens
            ws0 [.state] ⋆ R)) mSt := by
      framecalc using hmWs
    rw [← hphEq, probHdrAt_toBytes hpf.1, ← bytes_prefix in0Ptr in0 64 hpf.1 (by omega),
      ← hchEq, certHdrAt_toBytes hcf.1, ← bytes_prefix certPtr cert 64 hcf.1 (by omega)] at hre
    framecalc using hre
  clear hmWs
  let ws1 : CpcWork := Ws.Store.set (S := cpcWorkSchema workPtr wl
    (workLen.toNat - wl.scratchOff)) ws0 .state stExpect
  have hws1Fact : ws1.fact = ws0.fact := rfl
  let L := (cpcWorkSchema workPtr wl (workLen.toNat - wl.scratchOff)).toSetLens
  have hmWs1 : (CpcWork.At workPtr wl (workLen.toNat - wl.scratchOff) ws1 ⋆
      (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ R)) mSt :=
    SetLens.unfocus1_set_mem (L := L) (i := .state)
      (by dsimp only [L, cpcWorkSchema, Ws.Schema.toSetLens]; decide) stExpect hmWs'
  -- Call `cpc_clear_facts(work_ptr + fact_off, 0u, ch->n_steps)`
  focus_slice .fact at hmWs1
  rw [sep_assoc] at hmWs1
  apply wp_call_of_spec
  dsimp only [vals, Arg.val]
  apply hClear
  have h128Nat : (128#64 : BitVec 64).toNat = 128 := rfl
  have hfactBaseFit :
      (workPtr + 128#64).toNat + 4 * ws1.fact.length < 2 ^ 64 := by
    rw [hws1Fact, hfact0, bv64_add_toNat (by rw [h128Nat]; omega), h128Nat]
    omega
  have hfactPtrEq : workPtr + BitVec.ofNat 64 wl.factOff = workPtr + 128#64 := by
    rw [hfOff]
  rw [hfactPtrEq] at hmWs1
  refine ⟨ws1.fact, _, hfactBaseFit, Nat.zero_le _,
    by rw [hws1Fact, hfact0, UInt32.toNat_toBitVec]; exact hfCapGe,
    by rw [UInt32.toNat_toBitVec]; exact hnStepsMax, hmWs1, ?_⟩
  intro mCl hmCl
  rw [← hfactPtrEq, UInt32.toNat_toBitVec] at hmCl
  let ws2 : CpcWork := Ws.Store.set (S := cpcWorkSchema workPtr wl
    (workLen.toNat - wl.scratchOff)) ws1 .fact (clearFactsRange ws1.fact 0 c.header.nSteps.toNat)
  have hmWs2 : (CpcWork.At workPtr wl (workLen.toNat - wl.scratchOff) ws2 ⋆
      (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ R)) mCl :=
    SetLens.unfocus1_set_mem (L := L) (i := .fact)
      (by dsimp only [L, cpcWorkSchema, Ws.Schema.toSetLens]; decide)
      (clearFactsRange ws1.fact 0 c.header.nSteps.toNat) hmCl
  -- Call `cpc_zero_u32(work_ptr + mark_off, total_nodes)`
  have hws2Mark : ws2.mark = ws0.mark := rfl
  focus_slice .mark at hmWs2
  rw [sep_assoc] at hmWs2
  c0_hstraight
  apply wp_call_of_spec
  dsimp only [vals, Arg.val]
  apply hZero
  have hmarkBaseFit :
      (workPtr + BitVec.ofNat 64 wl.markOff).toNat + 4 * ws2.mark.length < 2 ^ 64 := by
    rw [hws2Mark, hmark0, bv64_add_toNat (by
      rw [bv64_ofNat_toNat_of_lt (by omega)]; omega),
      bv64_ofNat_toNat_of_lt (by omega)]
    omega
  refine ⟨ws2.mark, _, hmarkBaseFit,
    by rw [hws2Mark, hmark0, htotNodesBv]; exact hmCapGe,
    by rw [htotNodesBv]; exact htotNBnd, hmWs2, ?_⟩
  intro mZr hmZr
  let totN := p.header.nNodes.toNat + c.header.nNodesX.toNat
  rw [htotNodesBv] at hmZr
  let ws3 : CpcWork := Ws.Store.set (S := cpcWorkSchema workPtr wl
    (workLen.toNat - wl.scratchOff)) ws2 .mark (zeroU32Prefix ws2.mark totN)
  have hmWs3 : (CpcWork.At workPtr wl (workLen.toNat - wl.scratchOff) ws3 ⋆
      (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ R)) mZr :=
    SetLens.unfocus1_set_mem (L := L) (i := .mark)
      (by dsimp only [L, cpcWorkSchema, Ws.Schema.toSetLens]; decide)
      (zeroU32Prefix ws2.mark totN) hmZr
  c0_hfast_nogrp_nobound
  apply hQ 1#64 mZr (Or.inr rfl) (fun h => absurd h (by decide))
  intro _
  rcases clearFactsRange_take_zero ws1.fact (k := c.header.nSteps.toNat)
    (by rw [hws1Fact, hfact0]; exact hfCapGe) with ⟨hfLen, hfTake⟩
  rcases zeroU32Prefix_take ws2.mark (k := totN)
    (by rw [hws2Mark, hmark0]; exact hmCapGe) with ⟨hmLen, hmTake⟩
  have hmReady0 :
      (CpcWorkReady in0Ptr in0Len certPtr certLen workPtr workLen p c ⋆
        (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ R)) mZr :=
    sep_mono
      (fun _ hAt => by
        unfold CpcWorkReady
        rw [hwl]
        exact ⟨hworkFit, hwlLe, ws3, rfl,
          by rw [show ws3.fact = clearFactsRange ws1.fact 0 c.header.nSteps.toNat from rfl,
            hfLen, hws1Fact, hfact0],
          hfTake,
          hscope0,
          by rw [show ws3.mark = zeroU32Prefix ws2.mark totN from rfl,
            hmLen, hws2Mark, hmark0],
          hmTake,
          hAt⟩)
      hmWs3
  framecalc using hmReady0

end LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Validate
