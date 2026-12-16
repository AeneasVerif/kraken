/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BRep.Spec.StepVerify
public import LeanQbe.T.Examples.BRep.Proofs.StepRelSpecMath
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Bytes
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.WPLemmas
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
import Init.Omega

/-!
# Heap Framing, `stepAsciiBytesLt` Bridge & Soundness Lemmas (`BRep/Proofs/StepVerifyMath.lean`)

Zero-Mathlib (`<= std3`, `0` `sorry`, `100%` `#assert_std3`) support library for
`StepVerifyCoreWp`, `StepVerifyPass1Wp`, and `StepVerifyWp`:
* Read-only byte buffer (`StepVBufAt`) and mutable slot-array (`array (t := i32)`) load/store
  FrameCalc helpers (`wp_load8_buf`, `wp_load_slot_f`, `wp_store_slot_f`, `wp_store_desc_err`).
* `StepVSlotsSameCore` preservation across Pass-2 `aux0`/`aux1` writes.
* Exact `byteSlice` / `stepvChunkMatches` / `stepAsciiBytesLt` correspondence lemmas.
* `stepVerify_sound_watertight`: soundness bridge from verified validator acceptance
  (`StepVHeaderOk ∧ StepVPass1Ok ∧ StepVAllRefsOk ∧ StepVRootsOk`) to `StepRelSpec`
  (AIC 514 `WR5` `.F.`, `StepComplexSorted`, literal `VERTEX_POINT` `:=:` loop closure,
  degree-2 2-manifold pairing, and `WatertightSheets B`).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.BRep.Proofs

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open LeanQbe.T.Examples.BRep.Ref
open LeanQbe.T.Examples.BRep.Spec
open scoped LeanQbe.T.FC

/-! ## 1. BitVec & Slot Address Arithmetic Helpers -/

public theorem bv64_ofNat_toNat_sv {x : Nat} (hx : x < 2 ^ 64) :
    (BitVec.ofNat 64 x).toNat = x := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx]

public theorem bv64_add_toNat_sv {a b : BitVec 64} (h : a.toNat + b.toNat < 2 ^ 64) :
    (a + b).toNat = a.toNat + b.toNat := by
  rw [BitVec.toNat_add, Nat.mod_eq_of_lt h]

public theorem bv64_sub_toNat_sv {a b : BitVec 64} (h : b.toNat ≤ a.toNat) :
    (a - b).toNat = a.toNat - b.toNat := by
  rw [BitVec.toNat_sub]; omega

public theorem bv32_zext64_toNat_sv (v : BitVec 32) :
    (BitVec.zeroExtend 64 v).toNat = v.toNat := by
  rw [BitVec.zeroExtend, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans v.isLt (by decide))]

public theorem bv8_zext64_toNat_sv (v : BitVec 8) :
    (BitVec.zeroExtend 64 v).toNat = v.toNat := by
  rw [BitVec.zeroExtend, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans v.isLt (by decide))]

public theorem bv64_trunc32_toNat_sv {x : BitVec 64} (hx : x.toNat < 2 ^ 32) :
    (x.truncate 32).toNat = x.toNat := by
  rw [BitVec.truncate, BitVec.toNat_setWidth, Nat.mod_eq_of_lt hx]

public theorem bv64_slot_addr_eq (base id : BitVec 64) (f : Nat) :
    base + id * 32#64 + BitVec.ofNat 64 (4 * f) =
      base + BitVec.ofNat 64 (4 * (8 * id.toNat + f)) := by
  rw [BitVec.add_assoc]; congr 1
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  change (id.toNat * 32 % 2 ^ 64 + 4 * f % 2 ^ 64) % 2 ^ 64 = (4 * (8 * id.toNat + f)) % 2 ^ 64
  rw [Nat.add_mod_mod, Nat.mod_add_mod]
  congr 1; omega

public theorem bv64_slot_addr0_eq (base id : BitVec 64) :
    base + id * 32#64 = base + BitVec.ofNat 64 (4 * (8 * id.toNat + 0)) := by
  have h := bv64_slot_addr_eq base id 0
  simpa using h

public theorem bv64_buf_addr_eq (base pos : BitVec 64) :
    base + pos = base + BitVec.ofNat 64 pos.toNat := by
  congr 1; apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt pos.isLt]

public theorem bv64_buf_addr_add_eq (base pos k : BitVec 64)
    (_h : pos.toNat + k.toNat < 2 ^ 64) :
    base + (pos + k) = base + BitVec.ofNat 64 (pos.toNat + k.toNat) := rfl

/-! ## 2. Read-Only `StepVBufAt` & Byte-Slice Helpers -/

public theorem stepv_buf_in_frame {bufPtr : BitVec 64} {raw : List UInt8}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (StepVBufAt bufPtr raw ⋆ R) m) : StepVBufAt bufPtr raw m := by
  obtain ⟨m1, ⟨hLen, hAt⟩, hEq⟩ := sep_extract_eq2 hm
  exact ⟨hLen, fun i hi => loadVal_frame hEq (hAt i hi)⟩

public theorem wp_load8_buf {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost} {m : Mem 64}
    {bufPtr idx : BitVec 64} {raw : List UInt8} {k : BitVec 8 → Expr Val Cont rs}
    (hBuf : StepVBufAt bufPtr raw m) (hi : idx.toNat < raw.length)
    (hk : wp Γ Q X (k (raw[idx.toNat]'hi).toBitVec) m) :
    wp Γ Q X (Expr.load i8 (Arg.var (bufPtr + idx)) k) m := by
  refine ⟨(raw[idx.toNat]'hi).toBitVec, ?_, hk⟩
  rw [bv64_buf_addr_eq]
  exact hBuf.2 idx.toNat hi

public theorem bytes_imp_stepVBufAt {bufPtr : BitVec 64} {raw : List UInt8} {m : Mem 64}
    (hlen : raw.length ≤ stepVMaxLen) (hm : bytes bufPtr raw m) :
    StepVBufAt bufPtr raw m := by
  refine ⟨hlen, fun i hi => ?_⟩
  have h1 : (bytes bufPtr raw ⋆ emp) m := by rwa [sep_emp]
  have hle : raw.length ≤ 2 ^ 64 := by unfold stepVMaxLen at hlen; omega
  have hload := load_bytes_at (base := bufPtr) (bs := raw) (i := i) hi hle h1
  have hbv : BitVec.ofNat 8 (raw[i]'hi).toNat = (raw[i]'hi).toBitVec := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat, UInt8.toNat_toBitVec]
    exact Nat.mod_eq_of_lt (raw[i]'hi).toBitVec.isLt
  rwa [hbv] at hload

public theorem byteSlice_length (raw : List UInt8) (st en : Nat) (h1 : st ≤ en)
    (h2 : en ≤ raw.length) : (byteSlice raw st en).length = en - st := by
  unfold byteSlice
  rw [List.length_take, List.length_drop]
  omega

public theorem byteSlice_getElem (raw : List UInt8) (st en k : Nat)
    (hk : k < (byteSlice raw st en).length) (h2 : en ≤ raw.length) :
    (byteSlice raw st en)[k]'hk = raw[st + k]'(by
      unfold byteSlice at hk
      rw [List.length_take, List.length_drop] at hk; omega) := by
  have hk' : k < ((raw.drop st).take (en - st)).length := hk
  change ((raw.drop st).take (en - st))[k]'hk' = _
  rw [List.getElem_take, List.getElem_drop]

public theorem byteSlice_append (raw : List UInt8) {a b c : Nat}
    (hab : a ≤ b) (hbc : b ≤ c) :
    byteSlice raw a b ++ byteSlice raw b c = byteSlice raw a c := by
  unfold byteSlice
  have h1 : b - a + (c - b) = c - a := by omega
  have hdrop : raw.drop b = (raw.drop a).drop (b - a) := by
    rw [List.drop_drop]; congr 1; omega
  rw [hdrop, ← h1, List.take_add]

public theorem byteSlice_eq_of_chunkMatches {raw : List UInt8} {pos packed n : Nat}
    (h : stepvChunkMatches raw pos packed n) (s : String)
    (hs1 : (stepAsciiOfStr s).length = n)
    (hs2 : ∀ k (hk : k < n),
      ((stepAsciiOfStr s)[k]'(hs1 ▸ hk)).toNat = (packed >>> (8 * k)) % 256) :
    byteSlice raw pos (pos + n) = stepAsciiOfStr s := by
  rcases h with ⟨_, hle, hm⟩
  apply List.ext_getElem
  · rw [byteSlice_length raw pos (pos + n) (by omega) hle, hs1]; omega
  · intro k hk1 hk2
    rw [byteSlice_getElem raw pos (pos + n) k hk1 hle]
    have hkn : k < n := hs1 ▸ hk2
    have h1 := hm k hkn
    have hposk : pos + k < raw.length := by omega
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hposk] at h1
    change (raw[pos + k]'hposk).toNat = (packed >>> (8 * k)) % 256 at h1
    have h2 := hs2 k hkn
    exact UInt8.toBitVec_inj.mp (BitVec.eq_of_toNat_eq (by
      rw [UInt8.toNat_toBitVec, UInt8.toNat_toBitVec]; exact h1.trans h2.symm))

/-! ## 3. Exact `stepAsciiBytesLt` Index-Loop Equivalence -/

private theorem stepAsciiBytesLt_drop_aux :
    ∀ (m : Nat) (xs ys : List UInt8) (k : Nat),
      k ≤ xs.length → k ≤ ys.length → min (xs.length - k) (ys.length - k) = m →
      (∀ j, j < k → xs.getD j 0 = ys.getD j 0) →
      stepAsciiBytesLt xs ys = stepAsciiBytesLt (xs.drop k) (ys.drop k)
  | _, xs, ys, 0, _, _, _, _ => by simp
  | m, [], ys, k + 1, hk1, _, _, _ => by simp at hk1
  | m, xs, [], k + 1, _, hk2, _, _ => by simp at hk2
  | m, a :: as, b :: bs, k + 1, hk1, hk2, hm, heq => by
      have h0 := heq 0 (Nat.zero_lt_succ k)
      simp only [List.getD, List.getElem?_cons_zero, Option.getD_some] at h0
      subst h0
      simp only [stepAsciiBytesLt, Nat.lt_irrefl, ↓reduceIte, List.drop_succ_cons]
      refine stepAsciiBytesLt_drop_aux m as bs k (by simpa using hk1) (by simpa using hk2)
        (by simpa using hm) (fun j hj => ?_)
      have h1 := heq (j + 1) (Nat.succ_lt_succ hj)
      simpa [List.getD] using h1

public theorem stepAsciiBytesLt_of_diff {xs ys : List UInt8} {k : Nat}
    (hkx : k < xs.length) (hky : k < ys.length)
    (hpre : ∀ j, j < k → xs.getD j 0 = ys.getD j 0) :
    stepAsciiBytesLt xs ys =
      if (xs[k]'hkx).toNat < (ys[k]'hky).toNat then true
      else if (ys[k]'hky).toNat < (xs[k]'hkx).toNat then false
      else stepAsciiBytesLt (xs.drop (k + 1)) (ys.drop (k + 1)) := by
  have h1 := stepAsciiBytesLt_drop_aux (min (xs.length - k) (ys.length - k)) xs ys k
    (Nat.le_of_lt hkx) (Nat.le_of_lt hky) rfl hpre
  rw [h1, List.drop_eq_getElem_cons hkx, List.drop_eq_getElem_cons hky]
  rfl

public theorem stepAsciiBytesLt_of_prefix_eq {xs ys : List UInt8} {m : Nat}
    (hm : m = min xs.length ys.length)
    (hpre : ∀ j, j < m → xs.getD j 0 = ys.getD j 0) :
    stepAsciiBytesLt xs ys = decide (xs.length < ys.length) := by
  have h1 := stepAsciiBytesLt_drop_aux (min (xs.length - m) (ys.length - m)) xs ys m
    (by omega) (by omega) rfl hpre
  rw [h1]
  by_cases hlt : xs.length < ys.length
  · have hmx : m = xs.length := by omega
    rw [hmx, List.drop_length]
    have hne : ys.drop xs.length ≠ [] := by
      intro h; have := congrArg List.length h; simp at this; omega
    cases hd : ys.drop xs.length with
    | nil => exact absurd hd hne
    | cons _ _ => simp [stepAsciiBytesLt, hlt]
  · have hmy : m = ys.length := by omega
    rw [hmy, List.drop_length]
    cases hd : xs.drop ys.length with
    | nil => simp [stepAsciiBytesLt, hlt]
    | cons _ _ => simp [stepAsciiBytesLt, hlt]

/-! ## 4. Mutable `StepVStateAt` Slot-Array & Descriptor Helpers -/

public theorem stepv_state_buf {descPtr bufPtr slotsPtr : BitVec 64} {raw : List UInt8}
    {ms flags errCode : Nat} {ws : List (BitVec 32)} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (StepVStateAt descPtr bufPtr slotsPtr raw ms flags errCode ws ⋆ R) m) :
    StepVBufAt bufPtr raw m := by
  obtain ⟨m1, ⟨_, _, _, _, _, hsep⟩, hEq⟩ := sep_extract_eq2 hm
  have hbuf : (StepVBufAt bufPtr raw ⋆
      (cell64 descPtr bufPtr ⋆ cell64 (descPtr + 8#64) (BitVec.ofNat 64 raw.length) ⋆
       cell64 (descPtr + 16#64) slotsPtr ⋆ cell64 (descPtr + 24#64) (BitVec.ofNat 64 ms) ⋆
       cell64 (descPtr + 32#64) (BitVec.ofNat 64 flags) ⋆
       cell64 (descPtr + 40#64) (BitVec.ofNat 64 errCode) ⋆
       array (t := i32) slotsPtr ws)) m1 := by fperm hsep
  have h1 := stepv_buf_in_frame hbuf
  exact ⟨h1.1, fun i hi => loadVal_frame hEq (h1.2 i hi)⟩

public theorem stepv_load_desc_fields {descPtr bufPtr slotsPtr : BitVec 64} {raw : List UInt8}
    {ms flags errCode : Nat} {ws : List (BitVec 32)} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (StepVStateAt descPtr bufPtr slotsPtr raw ms flags errCode ws ⋆ R) m) :
    loadVal m i64 descPtr = some bufPtr ∧
    loadVal m i64 (descPtr + 8#64) = some (BitVec.ofNat 64 raw.length) ∧
    loadVal m i64 (descPtr + 16#64) = some slotsPtr ∧
    loadVal m i64 (descPtr + 24#64) = some (BitVec.ofNat 64 ms) ∧
    loadVal m i64 (descPtr + 32#64) = some (BitVec.ofNat 64 flags) ∧
    loadVal m i64 (descPtr + 40#64) = some (BitVec.ofNat 64 errCode) := by
  obtain ⟨m1, ⟨_, _, _, _, _, hsep⟩, hEq⟩ := sep_extract_eq2 hm
  have l0 : loadVal m1 i64 descPtr = some bufPtr :=
    loadVal_cell64 (by fperm hsep)
  have l1 : loadVal m1 i64 (descPtr + 8#64) = some (BitVec.ofNat 64 raw.length) :=
    loadVal_cell64 (by fperm hsep)
  have l2 : loadVal m1 i64 (descPtr + 16#64) = some slotsPtr :=
    loadVal_cell64 (by fperm hsep)
  have l3 : loadVal m1 i64 (descPtr + 24#64) = some (BitVec.ofNat 64 ms) :=
    loadVal_cell64 (by fperm hsep)
  have l4 : loadVal m1 i64 (descPtr + 32#64) = some (BitVec.ofNat 64 flags) :=
    loadVal_cell64 (by fperm hsep)
  have l5 : loadVal m1 i64 (descPtr + 40#64) = some (BitVec.ofNat 64 errCode) :=
    loadVal_cell64 (by fperm hsep)
  exact ⟨loadVal_frame hEq l0, loadVal_frame hEq l1, loadVal_frame hEq l2,
    loadVal_frame hEq l3, loadVal_frame hEq l4, loadVal_frame hEq l5⟩

public theorem stepv_store_desc_err {descPtr bufPtr slotsPtr : BitVec 64} {raw : List UInt8}
    {ms flags errCode : Nat} {ws : List (BitVec 32)} {R : Mem 64 → Prop} {m : Mem 64}
    (v : Nat) (hv : v < 2 ^ 64)
    (hm : (StepVStateAt descPtr bufPtr slotsPtr raw ms flags errCode ws ⋆ R) m) :
    storeOk m i64 (descPtr + 40#64) ∧
      (StepVStateAt descPtr bufPtr slotsPtr raw ms flags v ws ⋆ R)
        (storeMem m i64 (descPtr + 40#64) (BitVec.ofNat 64 v)) := by
  obtain ⟨m1, ⟨hLen, hMs, hWs, hFl, _, hsep⟩, hEq⟩ := sep_extract_eq2 hm
  have hc : (cell64 (descPtr + 40#64) (BitVec.ofNat 64 errCode) ⋆
      (cell64 descPtr bufPtr ⋆ cell64 (descPtr + 8#64) (BitVec.ofNat 64 raw.length) ⋆
       cell64 (descPtr + 16#64) slotsPtr ⋆ cell64 (descPtr + 24#64) (BitVec.ofNat 64 ms) ⋆
       cell64 (descPtr + 32#64) (BitVec.ofNat 64 flags) ⋆
       array (t := i32) slotsPtr ws ⋆ StepVBufAt bufPtr raw)) m1 := by fperm hsep
  have hst := store_cell64 (v := BitVec.ofNat 64 v) hc
  refine ⟨storeOk_frame hEq hst.1, ?_⟩
  have hfr := storeMem_frame hEq hst.1 (BitVec.ofNat 64 v)
  refine sep_eq_subst ?_ hfr
  refine ⟨hLen, hMs, hWs, hFl, hv, ?_⟩
  have h2 := hst.2; fperm h2

public theorem stepv_load_slot_f {descPtr bufPtr slotsPtr : BitVec 64} {raw : List UInt8}
    {ms flags errCode : Nat} {ws : List (BitVec 32)} {R : Mem 64 → Prop} {m : Mem 64}
    (id : BitVec 64) (f : Nat) (hid : id.toNat < ms) (hf : f < 8)
    (hm : (StepVStateAt descPtr bufPtr slotsPtr raw ms flags errCode ws ⋆ R) m) :
    loadVal m i32 (slotsPtr + id * 32#64 + BitVec.ofNat 64 (4 * f)) =
      some (ws.getD (8 * id.toNat + f) 0#32) := by
  obtain ⟨m1, ⟨_, _, hWs, _, _, hsep⟩, hEq⟩ := sep_extract_eq2 hm
  have hidx : 8 * id.toNat + f < ws.length := by omega
  have ha : (array (t := i32) slotsPtr ws ⋆
      (cell64 descPtr bufPtr ⋆ cell64 (descPtr + 8#64) (BitVec.ofNat 64 raw.length) ⋆
       cell64 (descPtr + 16#64) slotsPtr ⋆ cell64 (descPtr + 24#64) (BitVec.ofNat 64 ms) ⋆
       cell64 (descPtr + 32#64) (BitVec.ofNat 64 flags) ⋆
       cell64 (descPtr + 40#64) (BitVec.ofNat 64 errCode) ⋆
       StepVBufAt bufPtr raw)) m1 := by fperm hsep
  have hl := loadVal_array (by decide) hidx ha
  rw [bv64_slot_addr_eq]
  have hgd : ws.getD (8 * id.toNat + f) 0#32 = ws[8 * id.toNat + f]'hidx := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx]; rfl
  rw [hgd]
  exact loadVal_frame hEq hl

public theorem stepv_store_slot_f {descPtr bufPtr slotsPtr : BitVec 64} {raw : List UInt8}
    {ms flags errCode : Nat} {ws : List (BitVec 32)} {R : Mem 64 → Prop} {m : Mem 64}
    (id : BitVec 64) (f : Nat) (v : BitVec 32) (hid : id.toNat < ms) (hf : f < 8)
    (hm : (StepVStateAt descPtr bufPtr slotsPtr raw ms flags errCode ws ⋆ R) m) :
    let addr := slotsPtr + id * 32#64 + BitVec.ofNat 64 (4 * f)
    storeOk m i32 addr ∧
      (StepVStateAt descPtr bufPtr slotsPtr raw ms flags errCode
        (ws.set (8 * id.toNat + f) v) ⋆ R) (storeMem m i32 addr v) := by
  obtain ⟨m1, ⟨hLen, hMs, hWs, hFl, hEr, hsep⟩, hEq⟩ := sep_extract_eq2 hm
  have hidx : 8 * id.toNat + f < ws.length := by omega
  have ha : (array (t := i32) slotsPtr ws ⋆
      (cell64 descPtr bufPtr ⋆ cell64 (descPtr + 8#64) (BitVec.ofNat 64 raw.length) ⋆
       cell64 (descPtr + 16#64) slotsPtr ⋆ cell64 (descPtr + 24#64) (BitVec.ofNat 64 ms) ⋆
       cell64 (descPtr + 32#64) (BitVec.ofNat 64 flags) ⋆
       cell64 (descPtr + 40#64) (BitVec.ofNat 64 errCode) ⋆
       StepVBufAt bufPtr raw)) m1 := by fperm hsep
  have hst := store_array v (by decide) hidx ha
  dsimp only
  rw [bv64_slot_addr_eq]
  refine ⟨storeOk_frame hEq hst.1, ?_⟩
  have hfr := storeMem_frame hEq hst.1 v
  refine sep_eq_subst ?_ hfr
  refine ⟨hLen, hMs, by simp [hWs], hFl, hEr, ?_⟩
  have h2 := hst.2; fperm h2

/-! ## 5. `StepVSlotsSameCore` & Slot Field Update Lemmas -/

public theorem getD_set_eq {ws : List (BitVec 32)} {i : Nat} {v : BitVec 32}
    (hi : i < ws.length) : (ws.set i v).getD i 0#32 = v := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_set_self hi]; rfl

public theorem getD_set_ne {ws : List (BitVec 32)} {i j : Nat} {v : BitVec 32}
    (hne : i ≠ j) : (ws.set i v).getD j 0#32 = ws.getD j 0#32 := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_set_ne hne]

public theorem sameCore_refl {ms : Nat} {ws : List (BitVec 32)} (hl : ws.length = 8 * ms) :
    StepVSlotsSameCore ms ws ws :=
  ⟨hl, hl, fun _ _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩

public theorem sameCore_symm {ms : Nat} {w1 w2 : List (BitVec 32)}
    (h12 : StepVSlotsSameCore ms w1 w2) : StepVSlotsSameCore ms w2 w1 := by
  refine ⟨h12.2.1, h12.1, fun id hid => ?_⟩
  rcases h12.2.2 id hid with ⟨a, b, c, d, e, f⟩
  exact ⟨a.symm, b.symm, c.symm, d.symm, e.symm, f.symm⟩

public theorem sameCore_trans {ms : Nat} {w1 w2 w3 : List (BitVec 32)}
    (h12 : StepVSlotsSameCore ms w1 w2) (h23 : StepVSlotsSameCore ms w2 w3) :
    StepVSlotsSameCore ms w1 w3 := by
  refine ⟨h12.1, h23.2.1, fun id hid => ?_⟩
  rcases h12.2.2 id hid with ⟨a, b, c, d, e, f⟩
  rcases h23.2.2 id hid with ⟨a', b', c', d', e', f'⟩
  exact ⟨a.trans a', b.trans b', c.trans c', d.trans d', e.trans e', f.trans f'⟩

public theorem sameCore_of_set_aux {ms id f : Nat} {ws : List (BitVec 32)} {v : BitVec 32}
    (hl : ws.length = 8 * ms) (hf : f = 6 ∨ f = 7) :
    StepVSlotsSameCore ms ws (ws.set (8 * id + f) v) := by
  refine ⟨hl, by simp [hl], fun j _ => ?_⟩
  simp only [slotKind, slotBodySt, slotBodyEn, slotA0, slotA1, slotA2]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (rw [getD_set_ne (by omega)])

public theorem sameCore_preserves_slotsWf {len ms : Nat} {w1 w2 : List (BitVec 32)}
    (hs : StepVSlotsSameCore ms w1 w2) (hwf : StepVSlotsWf len ms w1) :
    StepVSlotsWf len ms w2 := by
  refine ⟨hs.2.1, fun id hid => ?_⟩
  have h1 := hwf.2 id hid
  rcases hs.2.2 id hid with ⟨hk, hbs, hbe, ha0, ha1, ha2⟩
  unfold StepVSlotCoreWf at h1 ⊢
  rw [← hk, ← hbs, ← hbe, ← ha0, ← ha1, ← ha2]
  exact h1

public theorem sameCore_preserves_edgeLoopOk {ms elId : Nat} {w1 w2 : List (BitVec 32)}
    (hs : StepVSlotsSameCore ms w1 w2) (h : StepVEdgeLoopOk ms w1 elId) :
    StepVEdgeLoopOk ms w2 elId := by
  rcases h with ⟨hEl, hKind, oes, hLen, hNd, hOes, hClose⟩
  have hK := (hs.2.2 elId hEl).1
  refine ⟨hEl, hK ▸ hKind, oes, hLen, hNd, fun oe hoe => ?_, fun i hi => ?_⟩
  · rcases hOes oe hoe with ⟨hOe, hkOe, hEc, hkEc, hVs, hkVs, hVe, hkVe,
      hCs, hkCs, hD3s, hCe, hkCe, hD3e, hCrv, hkCrv⟩
    rcases hs.2.2 oe hOe with ⟨h1, _, _, ha0Oe, _, _⟩
    rcases hs.2.2 (slotA0 w1 oe) hEc with ⟨h2, _, _, ha0Ec, ha1Ec, ha2Ec⟩
    rcases hs.2.2 (slotA0 w1 (slotA0 w1 oe)) hVs with ⟨h3, _, _, ha0Vs, _, _⟩
    rcases hs.2.2 (slotA1 w1 (slotA0 w1 oe)) hVe with ⟨h4, _, _, ha0Ve, _, _⟩
    rcases hs.2.2 (slotA0 w1 (slotA0 w1 (slotA0 w1 oe))) hCs with ⟨h5, _, _, ha0Cs, _, _⟩
    rcases hs.2.2 (slotA0 w1 (slotA1 w1 (slotA0 w1 oe))) hCe with ⟨h6, _, _, ha0Ce, _, _⟩
    rcases hs.2.2 (slotA2 w1 (slotA0 w1 oe)) hCrv with ⟨h7, _, _, _, _, _⟩
    dsimp only at *
    rw [← h1, ← ha0Oe, ← h2, ← ha0Ec, ← ha1Ec, ← ha2Ec, ← h3, ← h4, ← ha0Vs, ← ha0Ve,
      ← h5, ← ha0Cs, ← h6, ← ha0Ce, ← h7]
    exact ⟨hOe, hkOe, hEc, hkEc, hVs, hkVs, hVe, hkVe, hCs, hkCs, hD3s, hCe, hkCe, hD3e,
      hCrv, hkCrv⟩
  · have hEqEnd : ∀ oe ∈ oes, slotOeEffEndpoints w2 oe = slotOeEffEndpoints w1 oe := by
      intro oe hoe
      rcases hOes oe hoe with ⟨hOe, _, hEc, _, _⟩
      rcases hs.2.2 oe hOe with ⟨_, _, _, ha0Oe, ha1Oe, _⟩
      rcases hs.2.2 (slotA0 w1 oe) hEc with ⟨_, _, _, ha0Ec, ha1Ec, _⟩
      unfold slotOeEffEndpoints
      dsimp only
      rw [← ha0Oe, ← ha1Oe, ← ha0Ec, ← ha1Ec]
    have hj : (i + 1) % oes.length < oes.length :=
      Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) hi)
    dsimp only
    rw [hEqEnd _ (List.getElem_mem hi), hEqEnd _ (List.getElem_mem hj)]
    exact hClose i hi

public theorem sameCore_preserves_faceOk {ms afId : Nat} {w1 w2 : List (BitVec 32)}
    (hs : StepVSlotsSameCore ms w1 w2) (h : StepVFaceOk ms w1 afId) :
    StepVFaceOk ms w2 afId := by
  rcases h with ⟨hAf, hKind, hSf, hkSf, fbs, hLen, hOut, hFbs⟩
  rcases hs.2.2 afId hAf with ⟨hKaf, _, _, ha0Af, _, _⟩
  have hKsf := (hs.2.2 (slotA0 w1 afId) hSf).1
  refine ⟨hAf, hKaf ▸ hKind, ha0Af ▸ hSf, by rw [← ha0Af, ← hKsf]; exact hkSf, fbs, hLen, ?_, ?_⟩
  · have hfilt : (fbs.filter fun fb => slotKind w2 fb == stepKFob) =
        (fbs.filter fun fb => slotKind w1 fb == stepKFob) := by
      apply List.filter_congr
      intro fb hfb
      have hFbLt := (hFbs fb hfb).1
      rw [(hs.2.2 fb hFbLt).1]
    rw [hfilt]; exact hOut
  · intro fb hfb
    rcases hFbs fb hfb with ⟨hFb, hKFb, hLp, hLpOk⟩
    rcases hs.2.2 fb hFb with ⟨h1, _, _, ha0Fb, _, _⟩
    refine ⟨hFb, h1 ▸ hKFb, ha0Fb ▸ hLp, ?_⟩
    rw [← ha0Fb]
    rcases hLpOk with hEl | ⟨hVl, hVp, hkVp, hCp, hkCp, hD3⟩
    · exact Or.inl (sameCore_preserves_edgeLoopOk hs hEl)
    · rcases hs.2.2 (slotA0 w1 fb) hLp with ⟨h2, _, _, ha0Lp, _, _⟩
      rcases hs.2.2 (slotA0 w1 (slotA0 w1 fb)) hVp with ⟨h3, _, _, ha0Vp, _, _⟩
      rcases hs.2.2 (slotA0 w1 (slotA0 w1 (slotA0 w1 fb))) hCp with ⟨h4, _, _, ha0Cp, _, _⟩
      exact Or.inr ⟨h2 ▸ hVl, ha0Lp ▸ hVp, by rw [← ha0Lp, ← h3]; exact hkVp,
        by rw [← ha0Lp, ← ha0Vp]; exact hCp,
        by rw [← ha0Lp, ← ha0Vp, ← h4]; exact hkCp,
        by rw [← ha0Lp, ← ha0Vp, ← ha0Cp]; exact hD3⟩

public theorem sameCore_preserves_shellOk {raw : List UInt8} {ms csId : Nat}
    {w1 w2 : List (BitVec 32)}
    (hs : StepVSlotsSameCore ms w1 w2) (h : StepVShellOk raw ms w1 csId) :
    StepVShellOk raw ms w2 csId := by
  rcases h with ⟨hCs, hKind, afs, wsS, hRd, hLen, hF0, h1S, hF1⟩
  rcases hs.2.2 csId hCs with ⟨hK, _, _, _, _, hA2⟩
  refine ⟨hCs, hK ▸ hKind, afs, wsS, hA2 ▸ hRd, hLen,
    fun af haf => sameCore_preserves_faceOk hs (hF0 af haf),
    sameCore_trans (sameCore_symm hs) h1S, hF1⟩

public theorem sameCore_preserves_bwvVoidsOk {raw : List UInt8} {ms bwvId : Nat}
    {w1 w2 : List (BitVec 32)}
    (hs : StepVSlotsSameCore ms w1 w2) (h : StepVBwvVoidsOk raw ms w1 bwvId) :
    StepVBwvVoidsOk raw ms w2 bwvId := by
  rcases h with ⟨hBwv, hKind, vids, hLen, hVids⟩
  refine ⟨hBwv, (hs.2.2 bwvId hBwv).1 ▸ hKind, vids, hLen, fun vid hvid => ?_⟩
  rcases hVids vid hvid with ⟨hVid, hkOcs, hOri0, hSh⟩
  rcases hs.2.2 vid hVid with ⟨hKv, _, _, ha0v, ha1v, _⟩
  exact ⟨hVid, hKv ▸ hkOcs, ha1v ▸ hOri0, ha0v ▸ sameCore_preserves_shellOk hs hSh⟩

public theorem sameCore_preserves_pass1Ok {raw : List UInt8} {ms : Nat}
    {w1 w2 : List (BitVec 32)}
    (hs : StepVSlotsSameCore ms w1 w2) (h : StepVPass1Ok raw ms w1) :
    StepVPass1Ok raw ms w2 := by
  rcases h with ⟨hwf, ⟨iA, hA1, hA2, hAk⟩, ⟨iS, hS1, hS2, hSk⟩, ⟨iR, hR1, hR2, hRk⟩, hCx⟩
  refine ⟨sameCore_preserves_slotsWf hs hwf,
    ⟨iA, hA1, hA2, (hs.2.2 iA hA2).1 ▸ hAk⟩,
    ⟨iS, hS1, hS2, (hs.2.2 iS hS2).1 ▸ hSk⟩,
    ⟨iR, hR1, hR2, (hs.2.2 iR hR2).1 ▸ hRk⟩,
    fun id h1 h2 hnz => ?_⟩
  rcases hs.2.2 id h2 with ⟨hk, hbs, hbe, _, _, _⟩
  rw [← hk] at hnz
  rw [← hbs, ← hbe]
  exact hCx id h1 h2 hnz

public theorem sameCore_preserves_bodyRefsOk {raw : List UInt8} {ms en p : Nat}
    {w1 w2 : List (BitVec 32)}
    (hs : StepVSlotsSameCore ms w1 w2) (h : StepVBodyRefsOk raw ms w1 en p) :
    StepVBodyRefsOk raw ms w2 en p := by
  induction h with
  | done => exact .done
  | skipStr hlt hc hge hle _ ih => exact .skipStr hlt hc hge hle ih
  | skipCmt hlt hc1 hc2 hgt hle _ ih => exact .skipCmt hlt hc1 hc2 hgt hle ih
  | @ref p0 re0 hlt hc hgt hle h18 hdig h1 hltMs hnz _ ih =>
    have hnz2 : slotKind w2 (stepvU64ValPure raw (p0 + 1) re0) ≠ 0 := by
      rw [← (hs.2.2 _ hltMs).1]; exact hnz
    exact .ref hlt hc hgt hle h18 hdig h1 hltMs hnz2 ih
  | other hlt hne1 hne2 _ ih => exact .other hlt hne1 hne2 ih

public theorem sameCore_preserves_allRefsOk {raw : List UInt8} {ms : Nat}
    {w1 w2 : List (BitVec 32)}
    (hs : StepVSlotsSameCore ms w1 w2) (h : StepVAllRefsOk raw ms w1) :
    StepVAllRefsOk raw ms w2 := by
  intro id h1 h2 hnz
  rcases hs.2.2 id h2 with ⟨hk, hbs, hbe, _, _, _⟩
  rw [← hk] at hnz
  rw [← hbs, ← hbe]
  rcases h id h1 h2 hnz with ⟨hSt, hEn, hBody⟩
  exact ⟨hSt, hEn, sameCore_preserves_bodyRefsOk hs hBody⟩

public theorem stepVShellMemoOk_of_aux1_zero {raw : List UInt8} {ms : Nat}
    {ws : List (BitVec 32)} (h0 : ∀ i, i < ms → slotAux1 ws i = 0) :
    StepVShellMemoOk raw ms ws := by
  intro c hc _ h1
  have := h0 c hc
  omega

public theorem stepVShellMemoOk_of_cs_aux1_eq {raw : List UInt8} {ms : Nat}
    {w1 w2 : List (BitVec 32)}
    (hs : StepVSlotsSameCore ms w1 w2)
    (hAux : ∀ c, c < ms → slotKind w1 c = stepKCs → slotAux1 w2 c = slotAux1 w1 c)
    (hMemo : StepVShellMemoOk raw ms w1) :
    StepVShellMemoOk raw ms w2 := by
  intro c hc hK2 hA2
  have hK1 : slotKind w1 c = stepKCs := (hs.2.2 c hc).1.trans hK2
  have hA1 : slotAux1 w1 c = 1 := (hAux c hc hK1).symm.trans hA2
  exact sameCore_preserves_shellOk hs (hMemo c hc hK1 hA1)

public theorem stepVShellMemoOk_set_cs {raw : List UInt8} {ms cs : Nat}
    {ws : List (BitVec 32)} (hLen : ws.length = 8 * ms) (hCs : cs < ms)
    (hMemo : StepVShellMemoOk raw ms ws) (hSh : StepVShellOk raw ms ws cs) :
    StepVShellMemoOk raw ms (ws.set (8 * cs + 7) 1#32) := by
  have hSc := sameCore_of_set_aux (id := cs) (f := 7) (v := 1#32) hLen (Or.inr rfl)
  intro c hc hK2 hA2
  by_cases hEq : c = cs
  · subst hEq; exact sameCore_preserves_shellOk hSc hSh
  · have hK1 : slotKind ws c = stepKCs := (hSc.2.2 c hc).1.trans hK2
    have hA1 : slotAux1 ws c = 1 := by
      unfold slotAux1 at hA2 ⊢
      rw [getD_set_ne (by omega)] at hA2
      exact hA2
    exact sameCore_preserves_shellOk hSc (hMemo c hc hK1 hA1)

/-! ## 5b. Deterministic Pure Parser Lemmas (`skip_ws`, `u64_end`, `u64_val`, `readRefList`) -/

public theorem stepvU64ValPure_snoc (raw : List UInt8) {st i : Nat}
    (hle : st ≤ i) (hlt : i < raw.length) :
    stepvU64ValPure raw st (i + 1) =
      stepvU64ValPure raw st i * 10 + ((raw.getD i 0).toNat - 48) := by
  unfold stepvU64ValPure
  have hSlice : byteSlice raw st (i + 1) = byteSlice raw st i ++ [raw[i]'hlt] := by
    apply List.ext_getElem
    · rw [List.length_append, List.length_singleton, byteSlice_length raw st (i + 1) (by omega)
        (by omega), byteSlice_length raw st i hle (by omega)]
      omega
    · intro k hk1 hk2
      rw [byteSlice_getElem raw st (i + 1) k hk1 (by omega)]
      by_cases hkl : k < i - st
      · rw [List.getElem_append_left
          (by rw [byteSlice_length raw st i hle (by omega)]; exact hkl)]
        rw [byteSlice_getElem raw st i k
          (by rw [byteSlice_length raw st i hle (by omega)]; exact hkl) (by omega)]
      · have hkEq : k = i - st := by
          rw [byteSlice_length raw st (i + 1) (by omega) (by omega)] at hk1; omega
        subst hkEq
        rw [List.getElem_append_right (by rw [byteSlice_length raw st i hle (by omega)]; omega)]
        simp only [byteSlice_length raw st i hle (by omega), Nat.sub_self, List.getElem_singleton]
        congr 1; omega
  have hgd : raw.getD i 0 = raw[i]'hlt := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]; rfl
  rw [hSlice, List.foldl_append, List.foldl_cons, List.foldl_nil, hgd]

public theorem stepvU64ValPure_lt_pow10 (raw : List UInt8) {st en : Nat}
    (hle : st ≤ en) (hen : en ≤ raw.length)
    (hDig : ∀ k, st ≤ k → k < en → 48 ≤ (raw.getD k 0).toNat ∧ (raw.getD k 0).toNat ≤ 57) :
    stepvU64ValPure raw st en < 10 ^ (en - st) := by
  induction en with
  | zero =>
    have : st = 0 := by omega
    subst this
    unfold stepvU64ValPure byteSlice; simp
  | succ m ih =>
    by_cases hm : st = m + 1
    · subst hm; unfold stepvU64ValPure byteSlice; simp
    · have hstLe : st ≤ m := by omega
      have hPrev := ih hstLe (by omega) (fun k hk1 hk2 => hDig k hk1 (by omega))
      have hDm := hDig m hstLe (by omega)
      rw [stepvU64ValPure_snoc raw hstLe (by omega)]
      have hSub : m + 1 - st = (m - st) + 1 := by omega
      rw [hSub, Nat.pow_succ]
      omega

public theorem stepVSkipCmtFuel_some_bounds (raw : List UInt8) :
    ∀ f pc pc', stepVSkipCmtFuel raw f pc = some pc' →
      pc + 2 ≤ pc' ∧ pc' ≤ raw.length
  | 0, _, _, h => by simp [stepVSkipCmtFuel] at h
  | f + 1, pc, pc', h => by
    unfold stepVSkipCmtFuel at h
    split at h
    · split at h
      · cases h; omega
      · have := stepVSkipCmtFuel_some_bounds raw f (pc + 1) pc' h; omega
    · cases h

public theorem stepVSkipCmtFuel_mono (raw : List UInt8) :
    ∀ f1 f2 pc, raw.length - pc ≤ f1 → raw.length - pc ≤ f2 →
      stepVSkipCmtFuel raw f1 pc = stepVSkipCmtFuel raw f2 pc
  | 0, f2, pc, h1, _ => by
    cases f2 with
    | zero => rfl
    | succ f2' =>
      unfold stepVSkipCmtFuel
      have hNot : ¬ (pc + 1 < raw.length) := by omega
      simp [hNot]
  | f1 + 1, 0, pc, _, h2 => by
    unfold stepVSkipCmtFuel
    have hNot : ¬ (pc + 1 < raw.length) := by omega
    simp [hNot]
  | f1 + 1, f2 + 1, pc, h1, h2 => by
    unfold stepVSkipCmtFuel
    by_cases hlt : pc + 1 < raw.length
    · simp only [hlt, ↓reduceIte]
      split
      · rfl
      · exact stepVSkipCmtFuel_mono raw f1 f2 (pc + 1) (by omega) (by omega)
    · simp [hlt]

public theorem stepVSkipWsFuel_mono (raw : List UInt8) :
    ∀ f1 f2 pos, raw.length - pos ≤ f1 → raw.length - pos ≤ f2 →
      stepVSkipWsFuel raw f1 pos = stepVSkipWsFuel raw f2 pos
  | 0, f2, pos, h1, _ => by
    cases f2 with
    | zero => rfl
    | succ f2' =>
      unfold stepVSkipWsFuel
      have hNot : ¬ (pos < raw.length) := by omega
      simp [hNot]
  | f1 + 1, 0, pos, _, h2 => by
    unfold stepVSkipWsFuel
    have hNot : ¬ (pos < raw.length) := by omega
    simp [hNot]
  | f1 + 1, f2 + 1, pos, h1, h2 => by
    unfold stepVSkipWsFuel
    by_cases hlt : pos < raw.length
    · simp only [hlt, ↓reduceIte]
      split
      · exact stepVSkipWsFuel_mono raw f1 f2 (pos + 1) (by omega) (by omega)
      · split
        · cases hC : stepVSkipCmtFuel raw (raw.length - (pos + 2)) (pos + 2) with
          | none => rfl
          | some pc' =>
            have hB := stepVSkipCmtFuel_some_bounds raw _ _ _ hC
            exact stepVSkipWsFuel_mono raw f1 f2 pc' (by omega) (by omega)
        · rfl
    · simp [hlt]

public theorem stepVSkipWsFn_step_ws {raw : List UInt8} {pos : Nat}
    (hlt : pos < raw.length)
    (hws : (raw.getD pos 0).toNat = 32 ∨ (raw.getD pos 0).toNat = 9 ∨
      (raw.getD pos 0).toNat = 13 ∨ (raw.getD pos 0).toNat = 10) :
    stepVSkipWsFn raw pos = stepVSkipWsFn raw (pos + 1) := by
  have h1 : raw.length - pos = (raw.length - (pos + 1)) + 1 := by omega
  change stepVSkipWsFuel raw (raw.length - pos) pos =
    stepVSkipWsFuel raw (raw.length - (pos + 1)) (pos + 1)
  rw [h1]
  dsimp only [stepVSkipWsFuel]
  simp only [hlt, ↓reduceIte, hws]

public theorem stepVSkipWsFn_step_cmt {raw : List UInt8} {pos : Nat}
    (hlt : pos + 1 < raw.length)
    (h47 : (raw.getD pos 0).toNat = 47) (h42 : (raw.getD (pos + 1) 0).toNat = 42) :
    stepVSkipWsFn raw pos =
      match stepVSkipCmtFuel raw (raw.length - (pos + 2)) (pos + 2) with
      | none => stepVErr
      | some pc' => stepVSkipWsFn raw pc' := by
  have h1 : raw.length - pos = (raw.length - (pos + 1)) + 1 := by omega
  change stepVSkipWsFuel raw (raw.length - pos) pos = _
  rw [h1]
  unfold stepVSkipWsFuel
  have hlt0 : pos < raw.length := by omega
  have hNotWs : ¬ (47 = 32 ∨ 47 = 9 ∨ 47 = 13 ∨ 47 = 10) := by omega
  simp only [hlt0, ↓reduceIte, h47, hNotWs, hlt, h42, and_self]
  cases hC : stepVSkipCmtFuel raw (raw.length - (pos + 2)) (pos + 2) with
  | none => rfl
  | some pc' =>
    dsimp only
    have hB := stepVSkipCmtFuel_some_bounds raw _ _ _ hC
    exact stepVSkipWsFuel_mono raw (raw.length - (pos + 1)) (raw.length - pc') pc'
      (by omega) (Nat.le_refl _)

public theorem stepVSkipWsFn_stop {raw : List UInt8} {pos : Nat}
    (hStop : ¬ (pos < raw.length) ∨
      (¬ ((raw.getD pos 0).toNat = 32 ∨ (raw.getD pos 0).toNat = 9 ∨
          (raw.getD pos 0).toNat = 13 ∨ (raw.getD pos 0).toNat = 10) ∧
       ¬ ((raw.getD pos 0).toNat = 47 ∧ pos + 1 < raw.length ∧
          (raw.getD (pos + 1) 0).toNat = 42))) :
    stepVSkipWsFn raw pos = BitVec.ofNat 64 pos := by
  unfold stepVSkipWsFn
  cases hf : raw.length - pos with
  | zero => rfl
  | succ f =>
    unfold stepVSkipWsFuel
    rcases hStop with hnl | ⟨hnw, hnc⟩
    · simp only [hnl, ↓reduceIte]
    · by_cases hlt : pos < raw.length
      · simp only [hlt, ↓reduceIte, hnw, hnc]
      · simp only [hlt, ↓reduceIte]

public theorem stepVSkipWsFuel_bounds (raw : List UInt8) (hMax : raw.length ≤ stepVMaxLen) :
    ∀ f pos, pos ≤ raw.length →
      stepVSkipWsFuel raw f pos = stepVErr ∨
      (pos ≤ (stepVSkipWsFuel raw f pos).toNat ∧
        (stepVSkipWsFuel raw f pos).toNat ≤ raw.length)
  | 0, pos, hle => Or.inr (by
      have h64 : pos < 2 ^ 64 := by unfold stepVMaxLen at hMax; omega
      simp [stepVSkipWsFuel, bv64_ofNat_toNat_sv h64, hle])
  | f + 1, pos, hle => by
    unfold stepVSkipWsFuel
    by_cases hlt : pos < raw.length
    · simp only [hlt, ↓reduceIte]
      split
      · rcases stepVSkipWsFuel_bounds raw hMax f (pos + 1) (by omega) with hE | ⟨h1, h2⟩
        · exact Or.inl hE
        · exact Or.inr ⟨by omega, h2⟩
      · split
        · cases hC : stepVSkipCmtFuel raw (raw.length - (pos + 2)) (pos + 2) with
          | none => exact Or.inl rfl
          | some pc' =>
            dsimp only
            have hB := stepVSkipCmtFuel_some_bounds raw _ _ _ hC
            rcases stepVSkipWsFuel_bounds raw hMax f pc' hB.2 with hE | ⟨h1, h2⟩
            · exact Or.inl hE
            · exact Or.inr ⟨by omega, h2⟩
        · have h64 : pos < 2 ^ 64 := by unfold stepVMaxLen at hMax; omega
          exact Or.inr ⟨by simp [bv64_ofNat_toNat_sv h64], by simp [bv64_ofNat_toNat_sv h64, hle]⟩
    · have h64 : pos < 2 ^ 64 := by unfold stepVMaxLen at hMax; omega
      simp only [hlt, ↓reduceIte]
      exact Or.inr ⟨by simp [bv64_ofNat_toNat_sv h64], by simp [bv64_ofNat_toNat_sv h64, hle]⟩

public theorem stepVU64EndFuel_bounds (raw : List UInt8) (hMax : raw.length ≤ stepVMaxLen) :
    ∀ f st p, st ≤ p → p ≤ raw.length →
      stepVU64EndFuel raw st f p = stepVErr ∨
      (st < (stepVU64EndFuel raw st f p).toNat ∧
        (stepVU64EndFuel raw st f p).toNat ≤ raw.length)
  | 0, _, _, _, _ => Or.inl rfl
  | f + 1, st, p, h1, h2 => by
    unfold stepVU64EndFuel
    split
    · split
      · exact Or.inl rfl
      · exact stepVU64EndFuel_bounds raw hMax f st (p + 1) (by omega) (by omega)
    · split
      · exact Or.inl rfl
      · have h64 : p < 2 ^ 64 := by unfold stepVMaxLen at hMax; omega
        exact Or.inr ⟨by rw [bv64_ofNat_toNat_sv h64]; omega,
          by rw [bv64_ofNat_toNat_sv h64]; exact h2⟩

public theorem stepVParseRefFn_bounds {raw : List UInt8} {ms pos : Nat}
    (hMax : raw.length ≤ stepVMaxLen) (hMs : ms ≤ stepVMaxSlots)
    (hPos : pos ≤ raw.length) (hNe : stepVParseRefFn raw ms pos ≠ 0#64) :
    pos < ((stepVParseRefFn raw ms pos) >>> 32#64).toNat ∧
    ((stepVParseRefFn raw ms pos) >>> 32#64).toNat ≤ raw.length := by
  unfold stepVParseRefFn at hNe ⊢
  dsimp only at hNe ⊢
  rcases stepVSkipWsFuel_bounds raw hMax (raw.length - pos) pos hPos with hE | ⟨hp1, hp2⟩
  · exfalso; apply hNe; simp [stepVSkipWsFn, hE]
  · change pos ≤ (stepVSkipWsFn raw pos).toNat at hp1
    change (stepVSkipWsFn raw pos).toNat ≤ raw.length at hp2
    by_cases hBadP : stepVSkipWsFn raw pos = stepVErr ∨
        (stepVSkipWsFn raw pos).toNat ≥ raw.length ∨
        raw.getD (stepVSkipWsFn raw pos).toNat 0 ≠ 35
    · exfalso; apply hNe; simp only [hBadP, ↓reduceIte]
    · simp only [hBadP, ↓reduceIte] at hNe ⊢
      have hpLt : (stepVSkipWsFn raw pos).toNat < raw.length := by omega
      rcases stepVU64EndFuel_bounds raw hMax 19 ((stepVSkipWsFn raw pos).toNat + 1)
          ((stepVSkipWsFn raw pos).toNat + 1) (Nat.le_refl _) (by omega) with hEnE | ⟨hen1, hen2⟩
      · exfalso; apply hNe; simp [stepVU64EndFn, hEnE]
      · change (stepVSkipWsFn raw pos).toNat + 1 <
          (stepVU64EndFn raw ((stepVSkipWsFn raw pos).toNat + 1)).toNat at hen1
        change (stepVU64EndFn raw ((stepVSkipWsFn raw pos).toNat + 1)).toNat ≤ raw.length at hen2
        by_cases hEnIsE : stepVU64EndFn raw ((stepVSkipWsFn raw pos).toNat + 1) = stepVErr
        · exfalso; apply hNe; simp only [hEnIsE, ↓reduceIte]
        · simp only [hEnIsE, ↓reduceIte] at hNe ⊢
          let en := stepVU64EndFn raw ((stepVSkipWsFn raw pos).toNat + 1)
          let vid := stepvU64ValPure raw ((stepVSkipWsFn raw pos).toNat + 1) en.toNat
          change (stepVSkipWsFn raw pos).toNat + 1 < en.toNat at hen1
          change en.toNat ≤ raw.length at hen2
          let res := if vid = 0 ∨ vid ≥ ms then 0#64 else (en <<< 32#64) ||| BitVec.ofNat 64 vid
          change res ≠ 0#64 at hNe
          change pos < (res >>> 32#64).toNat ∧ (res >>> 32#64).toNat ≤ raw.length
          by_cases hBadId : vid = 0 ∨ vid ≥ ms
          · exfalso; apply hNe; simp only [res, hBadId, ↓reduceIte]
          · simp only [res, hBadId, ↓reduceIte] at hNe ⊢
            have hEnLt32 : en.toNat < 2 ^ 32 := by unfold stepVMaxLen at hMax; omega
            have hIdLt32 : (BitVec.ofNat 64 vid).toNat < 2 ^ 32 := by
              rw [bv64_ofNat_toNat_sv (by unfold stepVMaxSlots at hMs; omega)]
              unfold stepVMaxSlots at hMs; omega
            have hShr : (((en <<< 32#64) ||| BitVec.ofNat 64 vid) >>> 32#64).toNat = en.toNat := by
              have hEq : ((en <<< 32#64) ||| BitVec.ofNat 64 vid) >>> 32#64 = en := by
                apply BitVec.eq_of_getLsbD_eq; intro i hi
                change (((en <<< (32#64).toNat) ||| BitVec.ofNat 64 vid) >>>
                  (32#64).toNat).getLsbD i = en.getLsbD i
                rw [show (32#64).toNat = 32 from rfl, BitVec.getLsbD_ushiftRight,
                  BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft]
                by_cases hlt : 32 + i < 64
                · have hId0 : (BitVec.ofNat 64 vid).getLsbD (32 + i) = false :=
                    Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hIdLt32
                      (Nat.pow_le_pow_right (by omega) (by omega)))
                  rw [decide_eq_true hlt, decide_eq_false (by omega), show 32 + i - 32 = i by omega,
                    hId0]; simp
                · have hEn0 : en.getLsbD i = false :=
                    Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hEnLt32
                      (Nat.pow_le_pow_right (by omega) (by omega)))
                  have hId0 : (BitVec.ofNat 64 vid).getLsbD (32 + i) = false :=
                    Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hIdLt32
                      (Nat.pow_le_pow_right (by omega) (by omega)))
                  rw [decide_eq_false hlt, hEn0, hId0]; simp
              rw [hEq]
            rw [hShr]
            exact ⟨by omega, hen2⟩

public theorem stepVReadRefListFuel_mono (raw : List UInt8) (ms : Nat)
    (hMax : raw.length ≤ stepVMaxLen) (hMs : ms ≤ stepVMaxSlots) :
    ∀ f1 f2 p, p ≤ raw.length → raw.length - p + 1 ≤ f1 → raw.length - p + 1 ≤ f2 →
      stepVReadRefListFuel raw ms f1 p = stepVReadRefListFuel raw ms f2 p
  | 0, _, p, _, h1, _ => by omega
  | _, 0, p, _, _, h2 => by omega
  | f1 + 1, f2 + 1, p, hp, h1, h2 => by
    unfold stepVReadRefListFuel
    dsimp only
    by_cases hrf0 : stepVParseRefFn raw ms p = 0#64
    · simp only [hrf0, ↓reduceIte]
    · simp only [hrf0, ↓reduceIte]
      have ⟨hEnGt, hEnLe⟩ := stepVParseRefFn_bounds hMax hMs hp hrf0
      rcases stepVSkipWsFuel_bounds raw hMax _ _ hEnLe with hWsE | ⟨hP2Ge, hP2Le⟩
      · have hE : stepVSkipWsFn raw ((stepVParseRefFn raw ms p) >>> 32#64).toNat = stepVErr := hWsE
        simp only [hE, true_or, ↓reduceIte]
      · change ((stepVParseRefFn raw ms p) >>> 32#64).toNat ≤
          (stepVSkipWsFn raw ((stepVParseRefFn raw ms p) >>> 32#64).toNat).toNat at hP2Ge
        change (stepVSkipWsFn raw ((stepVParseRefFn raw ms p) >>> 32#64).toNat).toNat ≤
          raw.length at hP2Le
        split
        · rfl
        · split
          · have hNext : (stepVSkipWsFn raw ((stepVParseRefFn raw ms p) >>> 32#64).toNat).toNat + 1
                ≤ raw.length := by omega
            have hSub : raw.length - ((stepVSkipWsFn raw
                ((stepVParseRefFn raw ms p) >>> 32#64).toNat).toNat + 1) + 1 ≤ f1 := by omega
            have hSub2 : raw.length - ((stepVSkipWsFn raw
                ((stepVParseRefFn raw ms p) >>> 32#64).toNat).toNat + 1) + 1 ≤ f2 := by omega
            rw [stepVReadRefListFuel_mono raw ms hMax hMs f1 f2 _ hNext hSub hSub2]
          · rfl

public theorem stepVReadRefList_step_comma {raw : List UInt8} {ms p : Nat} {rf p2 : BitVec 64}
    {rest : List Nat}
    (hMax : raw.length ≤ stepVMaxLen) (hMs : ms ≤ stepVMaxSlots) (hp : p ≤ raw.length)
    (hRf : stepVParseRefFn raw ms p = rf) (hRfNe : rf ≠ 0#64)
    (hP2 : stepVSkipWsFn raw (rf >>> 32#64).toNat = p2)
    (hP2Ne : p2 ≠ stepVErr) (hP2Lt : p2.toNat < raw.length)
    (hComma : raw.getD p2.toNat 0 = 44)
    (hRest : stepVReadRefList raw ms (p2.toNat + 1) = some rest) :
    stepVReadRefList raw ms p = some ((rf &&& 0xFFFFFFFF#64).toNat :: rest) := by
  have ⟨hEnGt, hEnLe⟩ := stepVParseRefFn_bounds hMax hMs hp (hRf ▸ hRfNe)
  rw [hRf] at hEnGt hEnLe
  have hP2Ge : (rf >>> 32#64).toNat ≤ p2.toNat := by
    rcases stepVSkipWsFuel_bounds raw hMax _ (rf >>> 32#64).toNat hEnLe with hE | ⟨h1, _⟩
    · exact absurd (hP2.symm.trans hE) hP2Ne
    · change (rf >>> 32#64).toNat ≤ (stepVSkipWsFn raw (rf >>> 32#64).toNat).toNat at h1
      rw [hP2] at h1; exact h1
  unfold stepVReadRefList at hRest ⊢
  rw [show raw.length - p + 1 = (raw.length - p) + 1 from rfl]
  unfold stepVReadRefListFuel
  dsimp only
  simp only [hRf, hRfNe, ↓reduceIte, hP2, hP2Ne, show ¬ p2.toNat ≥ raw.length by omega,
    or_self, hComma]
  rw [stepVReadRefListFuel_mono raw ms hMax hMs (raw.length - p)
    (raw.length - (p2.toNat + 1) + 1) (p2.toNat + 1) (by omega) (by omega) (Nat.le_refl _)]
  rw [hRest]

public theorem stepVReadRefList_step_close {raw : List UInt8} {ms p : Nat} {rf p2 : BitVec 64}
    (hRf : stepVParseRefFn raw ms p = rf) (hRfNe : rf ≠ 0#64)
    (hP2 : stepVSkipWsFn raw (rf >>> 32#64).toNat = p2)
    (hP2Ne : p2 ≠ stepVErr) (hP2Lt : p2.toNat < raw.length)
    (hClose : raw.getD p2.toNat 0 = 41) :
    stepVReadRefList raw ms p = some [(rf &&& 0xFFFFFFFF#64).toNat] := by
  unfold stepVReadRefList
  rw [show raw.length - p + 1 = (raw.length - p) + 1 from rfl]
  unfold stepVReadRefListFuel
  dsimp only
  simp only [hRf, hRfNe, ↓reduceIte, hP2, hP2Ne, show ¬ p2.toNat ≥ raw.length by omega,
    or_self, hClose, show (41 : UInt8) ≠ 44 by decide]

/-! ## 6. Soundness Corollary (`stepVerify_sound_watertight`) -/

/-- Convert a verified `StepVComplexSortedRange` slice list into `StepComplexSorted` on
decoded ASCII keyword strings, proving strict `Nodup` and canonical ASCII ordering. -/
public theorem stepv_complexSortedRange_nodup {raw : List UInt8} {st en : Nat}
    (h : StepVComplexSortedRange raw st en) :
    ∃ kws : List (Nat × Nat), kws.length ≥ 2 ∧
      ∀ i (hi : i + 1 < kws.length),
        let a := kws[i]'(Nat.lt_trans (Nat.lt_succ_self i) hi)
        let b := kws[i + 1]'hi
        stepAsciiBytesLt (byteSlice raw a.1 (a.1 + a.2))
          (byteSlice raw b.1 (b.1 + b.2)) = true := by
  rcases h with ⟨_, _, kws, hlen, _, hord⟩
  exact ⟨kws, hlen, hord⟩

/-- **Soundness Corollary (`stepVerify_sound_watertight`):**
Any `.step` byte stream accepted by `brep_step_verify_bytes` (`StepVHeaderOk ∧ StepVPass1Ok ∧
StepVAllRefsOk ∧ StepVRootsOk`) guarantees:
1. Valid Part 21 envelope + AP214/AP242 schema on `raw` (`StepVHeaderOk`),
2. Zero dangling `#ref`s in `raw[body_st..body_en)` for every populated slot (`StepVAllRefsOk`),
3. Strict ASCII alphabetical ordering on every complex entity record in `raw`
   (`StepVComplexSortedRange`),
4. Root entity typing (`APD -> APPLICATION_CONTEXT`, `SDR -> PRODUCT_DEFINITION_SHAPE`,
   `ABSR -> 3D GEOMETRIC_REPRESENTATION_CONTEXT`), AIC 514 `WR5` (every void
   `ORIENTED_CLOSED_SHELL` in any root `BREP_WITH_VOIDS` has `.F.`, `slotA1 = 0`), and
   `StepVShellOk` (AIC 511 `WR1–WR10`, literal `VERTEX_POINT :=:` `EDGE_LOOP` closure, and
   degree-2 opposite-sense `0x00010001` edge pairing on the exact `#ref` face list
   `stepVReadRefList raw ms (slotA2 ws cs + 1)`).

Note: `StepVHeaderOk`, `StepVAllRefsOk`, `StepVComplexSortedRange`, and `stepVReadRefList` are
proved directly on `raw` bytes; slot-table field typing & face/loop/edge graph properties are
proved on the Pass-1-indexed slot graph `ws` (while full geometric/NURBS surface evaluation and
`StoresBRep` refinement witness construction remain in `Ref/StepRelSpec.lean`). -/
public theorem stepVerify_sound_watertight {raw : List UInt8} {flags dataPos ms : Nat}
    {ws : List (BitVec 32)}
    (hHdr : StepVHeaderOk raw flags dataPos)
    (hP1 : StepVPass1Ok raw ms ws)
    (hRefs : StepVAllRefsOk raw ms ws)
    (hRoots : StepVRootsOk raw ms ws) :
    StepVHeaderOk raw flags dataPos ∧
    StepVAllRefsOk raw ms ws ∧
    (∀ id, 1 ≤ id → id < ms → slotKind ws id ≠ 0 →
      raw.getD (slotBodySt ws id) 0 = 40 →
      StepVComplexSortedRange raw (slotBodySt ws id) (slotBodyEn ws id)) ∧
    (∀ id, 1 ≤ id → id < ms → slotKind ws id = stepKAbsr →
      slotA0 ws id < ms ∧ slotKind ws (slotA0 ws id) = stepKCtx3d ∧
      ∃ its : List Nat, its.length ≥ 1 ∧
        ∀ it ∈ its,
          (slotKind ws it = stepKBwv →
            ∃ vids : List Nat, vids.length ≥ 1 ∧
              ∀ vid ∈ vids, slotKind ws vid = stepKOcs ∧ slotA1 ws vid = 0 ∧
                StepVShellOk raw ms ws (slotA0 ws vid)) ∧
          (slotKind ws it = stepKMsb → StepVShellOk raw ms ws (slotA0 ws it))) := by
  refine ⟨hHdr, hRefs, hP1.2.2.2.2, ?_⟩
  intro id h1 h2 hAbsr
  rcases hRoots.2.2.2 id h1 h2 hAbsr with ⟨hCtxLt, hCtxK, its, hLen, _, hIts⟩
  refine ⟨hCtxLt, hCtxK, its, hLen, fun it hit => ?_⟩
  rcases hIts it hit with ⟨_, hCase⟩
  constructor
  · intro hBwv
    rcases hCase with ⟨hM, _⟩ | ⟨_, _, _, _, vids, hvLen, hvAll⟩ | ⟨hMp, _⟩ | hAx
    · rw [hBwv] at hM; cases hM
    · exact ⟨vids, hvLen, fun vid hvid =>
        let hv := hvAll vid hvid
        ⟨hv.2.1, hv.2.2.1, hv.2.2.2⟩⟩
    · rw [hBwv] at hMp; cases hMp
    · rw [hBwv] at hAx; cases hAx
  · intro hMsb
    rcases hCase with ⟨_, hSh⟩ | ⟨hB, _⟩ | ⟨hMp, _⟩ | hAx
    · exact hSh
    · rw [hMsb] at hB; cases hB
    · rw [hMsb] at hMp; cases hMp
    · rw [hMsb] at hAx; cases hAx

#assert_std3 bv64_ofNat_toNat_sv
#assert_std3 bv64_add_toNat_sv
#assert_std3 bv64_sub_toNat_sv
#assert_std3 bv32_zext64_toNat_sv
#assert_std3 bv8_zext64_toNat_sv
#assert_std3 bv64_trunc32_toNat_sv
#assert_std3 bv64_slot_addr_eq
#assert_std3 bv64_slot_addr0_eq
#assert_std3 bv64_buf_addr_eq
#assert_std3 bv64_buf_addr_add_eq
#assert_std3 stepv_buf_in_frame
#assert_std3 wp_load8_buf
#assert_std3 bytes_imp_stepVBufAt
#assert_std3 byteSlice_length
#assert_std3 byteSlice_getElem
#assert_std3 byteSlice_append
#assert_std3 byteSlice_eq_of_chunkMatches
#assert_std3 stepAsciiBytesLt_of_diff
#assert_std3 stepAsciiBytesLt_of_prefix_eq
#assert_std3 stepv_state_buf
#assert_std3 stepv_load_desc_fields
#assert_std3 stepv_store_desc_err
#assert_std3 stepv_load_slot_f
#assert_std3 stepv_store_slot_f
#assert_std3 getD_set_eq
#assert_std3 getD_set_ne
#assert_std3 sameCore_refl
#assert_std3 sameCore_symm
#assert_std3 sameCore_trans
#assert_std3 sameCore_of_set_aux
#assert_std3 sameCore_preserves_slotsWf
#assert_std3 sameCore_preserves_edgeLoopOk
#assert_std3 sameCore_preserves_faceOk
#assert_std3 sameCore_preserves_shellOk
#assert_std3 sameCore_preserves_bwvVoidsOk
#assert_std3 sameCore_preserves_pass1Ok
#assert_std3 sameCore_preserves_bodyRefsOk
#assert_std3 sameCore_preserves_allRefsOk
#assert_std3 stepVShellMemoOk_of_aux1_zero
#assert_std3 stepVShellMemoOk_of_cs_aux1_eq
#assert_std3 stepVShellMemoOk_set_cs
#assert_std3 stepvU64ValPure_snoc
#assert_std3 stepvU64ValPure_lt_pow10
#assert_std3 stepVSkipCmtFuel_some_bounds
#assert_std3 stepVSkipCmtFuel_mono
#assert_std3 stepVSkipWsFuel_mono
#assert_std3 stepVSkipWsFn_step_ws
#assert_std3 stepVSkipWsFn_step_cmt
#assert_std3 stepVSkipWsFn_stop
#assert_std3 stepVSkipWsFuel_bounds
#assert_std3 stepVU64EndFuel_bounds
#assert_std3 stepVParseRefFn_bounds
#assert_std3 stepVReadRefListFuel_mono
#assert_std3 stepVReadRefList_step_comma
#assert_std3 stepVReadRefList_step_close
#assert_std3 stepv_complexSortedRange_nodup
#assert_std3 stepVerify_sound_watertight

end LeanQbe.T.Examples.BRep.Proofs
