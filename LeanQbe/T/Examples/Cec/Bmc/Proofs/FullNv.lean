/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Cec.Bmc.Link
public import LeanQbe.T.NvKit.InterpPin
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Examples.Cec.Proofs.Common.Bytes
import LeanQbe.T.Logic.MemLemmas

/-!
# AIGER 1.9 `k`-Step BMC Non-Vacuity Witnesses (`Bmc/Proofs/FullNv.lean`)

Static (`NV-0`) and kernel-reduced `Func.wp` (`NV-1`, via `NvKit.InterpPin.runCall` over
`aigBmcLinkedMod`) non-vacuity witnesses for `aig_bmc` (`<= std3`).

Fixture: a `2`-bit counter with no inputs (`aig 5 0 2 0 3 1`), both latches reset to `0`,
`c0' = ¬c0`, `c1' = c1 xor c0`, single bad literal `c0 ∧ c1` (first reachable at cycle `3`).
1. **Safe up to `k = 2` (`20#64`):** empty hints; the empty-hints strash/refute path accepts.
2. **Counterexample at `k = 3` (`10#64`):** one `CEH2` `CEX_PI` record (`n_words = 1`,
   `bits = [0]`) over the `2` latch-reset inputs of the unrolled miter.
3. **End-to-end facts:** the `20`/`10` verdicts composed with `aig_bmc_linked_sound` give
   `SafeUpTo 0 2` and `∃ t ≤ 3, BadReachableAt 0 t` on the parsed fixture.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Cec.Bmc.Proofs.FullNv

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.NvKit
open LeanQbe.T.Examples.Cec.Ref
open LeanQbe.T.Examples.Cec.Seq
open LeanQbe.T.Examples.Cec.Spec (bytesMem)
open LeanQbe.T.Examples.Cec.Proofs.Common
open LeanQbe.T.Examples.Cec.Src.Module
open LeanQbe.T.Examples.Cec.Bmc.Src.Bmc
open LeanQbe.T.Examples.Cec.Bmc.Src.Module
open LeanQbe.T.Examples.Cec.Bmc.Spec
open LeanQbe.T.Examples.Cec.Bmc.Proofs.Full
open LeanQbe.T.Examples.Cec.Bmc.Link

/-! ## 1. Concrete AIGER 1.9 Counter Fixture (`NV-0`) -/

/-- `2`-bit counter: `"aig 5 0 2 0 3 1\n3\n10\n6\n"` followed by the binary AND deltas
`[2, 2, 3, 2, 1, 2]` (`6 = 4 ∧ 2`, `8 = ¬4 ∧ ¬2`, `10 = ¬8 ∧ ¬6`). -/
@[expose] public def bmcNvAigBs : List UInt8 :=
  [ 0x61, 0x69, 0x67, 0x20, 0x35, 0x20, 0x30, 0x20, 0x32, 0x20, 0x30, 0x20, 0x33, 0x20, 0x31
  , 0x0a, 0x33, 0x0a, 0x31, 0x30, 0x0a, 0x36, 0x0a, 2, 2, 3, 2, 1, 2 ]

/-- `CEH2` hint stream carrying one `CEC_OP_CEX_PI` record (`n_words = 1`, `bits = [0]`). -/
@[expose] public def bmcNvCexHintsBs : List UInt8 :=
  [ 0x43, 0x45, 0x48, 0x32
  , 1, 0, 0, 0
  , 5, 0, 0, 0
  , 8, 0, 0, 0
  , 1, 0, 0, 0
  , 0, 0, 0, 0 ]

/-- Parsed counter `Aiger19`. -/
@[expose] public def bmcNvG : Aiger19 :=
  { base := { I := 0, L := 2, O := 0, A := 3, latchNext := #[3, 10],
              latchReset := #[.zero, .zero], outs := #[], ands := #[(2, 4), (3, 5), (7, 9)] }
  , bad := #[6], cons := #[], justice := #[], fair := #[], nFields := 6 }

/-- `NV-0`: the counter fixture parses. -/
public theorem aig_bmc_nv_parse : parseAiger19 bmcNvAigBs = some bmcNvG := by
  t_kernel_rfl

/-- `NV-0`: the `k = 2` and `k = 3` unrollings of property `0` exist (`2` unrolled inputs,
`3 + 1 = 4` gates per frame). -/
public theorem aig_bmc_nv_prob_ok :
    (bmcProb bmcNvG 0 2).map (fun p => (p.orig.A, p.orig.nodes.size, p.outs.length)) =
      some (2, 12, 3) ∧
    (bmcProb bmcNvG 0 3).map (fun p => (p.orig.A, p.orig.nodes.size, p.outs.length)) =
      some (2, 16, 4) := by
  constructor <;> t_kernel_rfl

/-! ## 2. Generic `4096`-Byte Depth-12 `SlabMem` & `Mem 64` Case Layout -/

@[expose] public def bmcNvDescPtr : BitVec 64 := 0x1000#64
@[expose] public def bmcNvAigPtr : BitVec 64 := 0x1030#64
@[expose] public def bmcNvWorkPtr : BitVec 64 := 0x1100#64
@[expose] public def bmcNvWorkCap : BitVec 64 := 0xF00#64

/-- Concrete test case inside a contiguous `4096`-byte (`depth = 12`) slab: `48`-byte
descriptor, AIGER bytes, hints, zero padding up to `256` bytes, then `3840` work bytes. -/
public structure BmcNvCase where
  aigBs : List UInt8
  hintsBs : List UInt8
  k : BitVec 32
  hPre : 48 + aigBs.length + hintsBs.length ≤ 256

@[expose] public def BmcNvCase.hintsPtr (c : BmcNvCase) : BitVec 64 :=
  bmcNvAigPtr + BitVec.ofNat 64 c.aigBs.length

@[expose] public def BmcNvCase.padPtr (c : BmcNvCase) : BitVec 64 :=
  c.hintsPtr + BitVec.ofNat 64 c.hintsBs.length

@[expose] public def BmcNvCase.desc (c : BmcNvCase) : BmcDescState where
  aig_ptr := bmcNvAigPtr
  aig_len := BitVec.ofNat 64 c.aigBs.length
  work_ptr := bmcNvWorkPtr
  work_cap := bmcNvWorkCap
  prop := 0#32
  k := c.k
  rsvd := 0#64

/-- Little-endian image of a `BmcDescState` (`32 + 8 + 8 = 48` bytes). -/
@[expose] public def bmcDescBytes (d : BmcDescState) : List UInt8 :=
  bytesOf (t := i64) d.u64s ++ bytesOf (t := i32) [d.prop, d.k] ++ bytesOf (t := i64) [d.rsvd]

@[expose] public def BmcNvCase.preBs (c : BmcNvCase) : List UInt8 :=
  bmcDescBytes c.desc ++ c.aigBs ++ c.hintsBs

@[expose] public def BmcNvCase.padBs (c : BmcNvCase) : List UInt8 :=
  List.replicate (256 - c.preBs.length) (0 : UInt8)

@[expose] public def bmcNvWorkBs : List UInt8 :=
  List.replicate 3840 (0 : UInt8)

@[expose] public def BmcNvCase.slabBytes (c : BmcNvCase) : List UInt8 :=
  c.preBs ++ c.padBs ++ bmcNvWorkBs

@[expose] public def BmcNvCase.mem (c : BmcNvCase) : Mem 64 :=
  c.slabBytes.At bmcNvDescPtr

@[expose] public def BmcNvCase.slab (c : BmcNvCase) : SlabMem where
  base := bmcNvDescPtr
  depth := 12
  len := 4096
  tree := BTree.setBytesAux 12 (BTree.zero 12) 0 c.preBs

private theorem bmcDescBytes_len (d : BmcDescState) : (bmcDescBytes d).length = 48 := by
  simp only [bmcDescBytes, List.length_append, bytesOf_length, BmcDescState.u64s,
    List.length_cons, List.length_nil]
  decide

private theorem array64_eq_bytes_bmc (a : BitVec 64) (xs : List (BitVec 64))
    (hfit : 8 * xs.length ≤ 2 ^ 64) :
    array64 a xs = bytes a (bytesOf (t := i64) xs) := by
  have hb8 : i64.bytes = 8 := by decide
  funext m; apply propext; constructor
  · intro hm
    rw [array64_eq_array] at hm
    exact (array_eq_bytesOf (t := i64) a xs (hb8 ▸ hfit) hm).symm
  · intro hm
    rw [← hm, array64_eq_array]
    exact array_bytes (t := i64) a xs (hb8 ▸ hfit)

private theorem array32_eq_bytes_bmc (a : BitVec 64) (xs : List (BitVec 32))
    (hfit : 4 * xs.length ≤ 2 ^ 64) :
    array (t := i32) a xs = bytes a (bytesOf (t := i32) xs) := by
  have hb4 : i32.bytes = 4 := by decide
  funext m; apply propext; constructor
  · intro hm; exact (array_eq_bytesOf (t := i32) a xs (hb4 ▸ hfit) hm).symm
  · intro hm; rw [← hm]; exact array_bytes (t := i32) a xs (hb4 ▸ hfit)

/-- `bmcDescMem` is the byte footprint of `bmcDescBytes`. -/
private theorem bmcDescMem_eq_bytesMem (dp : BitVec 64) (d : BmcDescState) :
    bmcDescMem dp d = bytesMem dp (bmcDescBytes d) := by
  have hb8 : i64.bytes = 8 := by decide
  have hb4 : i32.bytes = 4 := by decide
  have hl1 : (bytesOf (t := i64) d.u64s).length = 32 := by
    rw [bytesOf_length, hb8]; rfl
  have hl2 : (bytesOf (t := i32) [d.prop, d.k]).length = 8 := by
    rw [bytesOf_length, hb4]; rfl
  have hl3 : (bytesOf (t := i64) [d.rsvd]).length = 8 := by
    rw [bytesOf_length, hb8]; rfl
  unfold bmcDescMem bmcDescBytes
  rw [array64_eq_bytes_bmc dp d.u64s (by simp [BmcDescState.u64s]),
    array32_eq_bytes_bmc (dp + 32#64) _ (by simp),
    array64_eq_bytes_bmc (dp + 40#64) _ (by simp),
    ← bytesMem_eq_bytes dp _ (by omega), ← bytesMem_eq_bytes (dp + 32#64) _ (by omega),
    ← bytesMem_eq_bytes (dp + 40#64) _ (by omega), bytesMem_append, bytesMem_append,
    List.length_append, hl1, hl2, sep_assoc]

private theorem BmcNvCase.preBs_len_eq (c : BmcNvCase) :
    c.preBs.length = 48 + c.aigBs.length + c.hintsBs.length := by
  simp only [BmcNvCase.preBs, bmcDescBytes_len, List.length_append]

private theorem BmcNvCase.preBs_len_le (c : BmcNvCase) : c.preBs.length ≤ 256 := by
  rw [c.preBs_len_eq]; exact c.hPre

public theorem BmcNvCase.slabBytes_len (c : BmcNvCase) : c.slabBytes.length = 4096 := by
  have hp := c.preBs_len_le
  simp only [BmcNvCase.slabBytes, BmcNvCase.padBs, bmcNvWorkBs, List.length_append,
    List.length_replicate]
  omega

public theorem BmcNvCase.slab_rel (c : BmcNvCase) : c.slab.Rel c.mem := by
  refine ⟨by dsimp [BmcNvCase.slab]; decide, by dsimp [BmcNvCase.slab]; decide,
    by dsimp only [BmcNvCase.slab]; exact BTree.setBytesAux_wf (BTree.zero_wf 12) _ _,
    fun p => ?_⟩
  have hlen := c.slabBytes_len
  have hPreLe := c.preBs_len_le
  dsimp only [BmcNvCase.mem]
  rw [get?_At c.slabBytes bmcNvDescPtr p (by rw [hlen]; decide)]
  dsimp only [BmcNvCase.slab]
  suffices h : ∀ idx : Nat,
      c.slabBytes[idx]? =
        if idx < 4096 then
          some (BTree.get 12 (BTree.setBytesAux 12 (BTree.zero 12) 0 c.preBs) idx)
        else none from h _
  intro idx
  by_cases hlt : idx < 4096
  · simp only [hlt, ↓reduceIte]
    rw [BmcNvCase.slabBytes, List.append_assoc]
    by_cases hw : idx < c.preBs.length
    · rw [List.getElem?_append_left hw, List.getElem?_eq_getElem hw]
      have hB := BTree.get_setBytesAux_in (BTree.zero_wf 12) (off := 0) (k := idx)
        (bs := c.preBs) (by omega) hw
      rw [Nat.zero_add] at hB
      rw [hB]
    · have hPadLen : c.padBs.length = 256 - c.preBs.length := List.length_replicate
      have hWorkLen : bmcNvWorkBs.length = 3840 := List.length_replicate
      rw [List.getElem?_append_right (by omega)]
      have hZero : (c.padBs ++ bmcNvWorkBs)[idx - c.preBs.length]? = some (0 : UInt8) := by
        rcases Nat.lt_or_ge (idx - c.preBs.length) c.padBs.length with hltP | hgeP
        · have hP : idx - c.preBs.length < 256 - c.preBs.length := by omega
          rw [List.getElem?_append_left hltP]
          change (List.replicate (256 - c.preBs.length) (0 : UInt8))[idx - c.preBs.length]? = _
          rw [List.getElem?_replicate]
          simp only [hP, ↓reduceIte]
        · have hW : idx - c.preBs.length - c.padBs.length < 3840 := by omega
          rw [List.getElem?_append_right hgeP]
          change (List.replicate 3840 (0 : UInt8))[idx - c.preBs.length - c.padBs.length]? = _
          rw [List.getElem?_replicate]
          simp only [hW, ↓reduceIte]
      rw [hZero]
      rw [BTree.get_setBytesAux_out (BTree.zero_wf 12) (by omega) (by omega)
        (Or.inr (by omega)), BTree.get_zero]
  · simp only [hlt, ↓reduceIte]
    exact List.getElem?_eq_none (by omega)

private theorem bv64_add_ofNat_assoc (a : BitVec 64) (m n : Nat) :
    a + BitVec.ofNat 64 m + BitVec.ofNat 64 n = a + BitVec.ofNat 64 (m + n) := by
  rw [BitVec.add_assoc, BitVec.ofNat_add]

private theorem BmcNvCase.mem_sep (c : BmcNvCase) :
    (bmcDescMem bmcNvDescPtr c.desc ⋆ bytesMem c.desc.aig_ptr c.aigBs ⋆
      bytesMem c.hintsPtr c.hintsBs ⋆ bytesMem c.desc.work_ptr bmcNvWorkBs ⋆
      bytesMem c.padPtr c.padBs) c.mem := by
  have hPreLe := c.preBs_len_le
  have hPreEq := c.preBs_len_eq
  have hdLen : (bmcDescBytes c.desc).length = 48 := bmcDescBytes_len _
  have hPadLen : c.padBs.length = 256 - c.preBs.length := List.length_replicate
  have hall : bytesMem bmcNvDescPtr c.slabBytes c.mem := by
    rw [bytesMem_eq_At _ _ (by rw [c.slabBytes_len]; decide)]; rfl
  have hwk : bmcNvDescPtr + BitVec.ofNat 64 (c.preBs ++ c.padBs).length = c.desc.work_ptr := by
    rw [List.length_append, hPadLen, show c.preBs.length + (256 - c.preBs.length) = 256 by omega]
    rfl
  have hpd : bmcNvDescPtr + BitVec.ofNat 64 c.preBs.length = c.padPtr := by
    rw [hPreEq]
    simp only [BmcNvCase.padPtr, BmcNvCase.hintsPtr]
    rw [← bv64_add_ofNat_assoc, ← bv64_add_ofNat_assoc]
    rfl
  have hai : bmcNvDescPtr + BitVec.ofNat 64 (bmcDescBytes c.desc).length = c.desc.aig_ptr := by
    rw [hdLen]; rfl
  have hhi : bmcNvDescPtr + BitVec.ofNat 64 (bmcDescBytes c.desc ++ c.aigBs).length =
      c.hintsPtr := by
    simp only [BmcNvCase.hintsPtr, List.length_append, hdLen]
    rw [← bv64_add_ofNat_assoc]; rfl
  rw [BmcNvCase.slabBytes, BmcNvCase.preBs, bytesMem_append, bytesMem_append,
    bytesMem_append, bytesMem_append] at hall
  rw [← BmcNvCase.preBs, hwk, hpd, hhi, hai, ← bmcDescMem_eq_bytesMem] at hall
  simp only [sep_assoc] at hall ⊢
  rw [sep_comm (bytesMem c.padPtr c.padBs)] at hall
  exact hall

/-! ## 3. Concrete Kernel-Reduced `NV-1` Table & Shared `Func.wp` Pin -/

@[expose] public def nvBmcFns : List Fn :=
  LeanQbe.T.Examples.Bitblast.Src.Split.bbCoreFns.filter (fun fn => fn.name == "bv_hash_pair") ++
    cecCoreModule.fns ++ aigBmcModule.fns

@[expose] public def nvBmcTbl : List TFlatFn :=
  reifyFns nvBmcFns

private theorem nvBmcFns_in_linked :
    ∀ fn ∈ nvBmcFns, fn ∈ aigBmcLinkedMod.fns := by
  intro fn hfn
  rcases List.mem_append.mp hfn with h1 | hBmc
  · rcases List.mem_append.mp h1 with hBb | hCore
    · exact List.mem_append_left _ (List.mem_append_left _
        (List.mem_append_right _ (List.mem_filter.mp hBb).1))
    · exact List.mem_append_left _ (List.mem_append_right _ hCore)
  · exact List.mem_append_right _ hBmc

public theorem nvBmcTbl_in_linked :
    ∀ e ∈ nvBmcTbl, e.toFn ∈ aigBmcLinkedMod.fns :=
  reifyFns_in aigBmcLinked_moduleOk nvBmcFns_in_linked

private theorem aigBmcLinkedMod_fns_nodup :
    (aigBmcLinkedMod.fns.map Fn.name).Nodup :=
  (List.nodup_append.mp aigBmcLinked_moduleOk.nodup).1

private theorem wp_pin_bmc_case (c : BmcNvCase) {fuel : Nat} {res : BitVec 64} {s' : SlabMem}
    (hrun : runCall (as := [i64, i64, i64]) (bs := [i64]) nvBmcTbl fuel "aig_bmc"
      (bmcNvDescPtr, c.hintsPtr, BitVec.ofNat 64 c.hintsBs.length, ()) c.slab =
        some ((res, ()), s'))
    (Q : Post [i64])
    (hwp : Func.wp (Env.ofModule aigBmcLinkedMod aigBmcLinkedEnv) aig_bmc_body
      (bmcNvDescPtr, c.hintsPtr, BitVec.ofNat 64 c.hintsBs.length, ()) c.mem Q
      (fun _ _ _ _ => False)) :
    ∃ m' : Mem 64, s'.Rel m' ∧ Q (res, ()) m' :=
  wp_pin_of_runCall aigBmcLinked_moduleOk aigBmcLinkedMod_fns_nodup
    nvBmcTbl_in_linked aigBmcLinkedMod_fn_mem c.slab_rel hrun hwp

/-- Safe case: counter, empty hints, bound `k = 2`. -/
@[expose] public def bmcNvSafeCase : BmcNvCase where
  aigBs := bmcNvAigBs
  hintsBs := []
  k := 2#32
  hPre := by decide

/-- Counterexample case: counter, one `CEX_PI` hint, bound `k = 3`. -/
@[expose] public def bmcNvCexCase : BmcNvCase where
  aigBs := bmcNvAigBs
  hintsBs := bmcNvCexHintsBs
  k := 3#32
  hPre := by decide

public theorem bmcNvSafeCase_run :
    (runCall (as := [i64, i64, i64]) (bs := [i64]) nvBmcTbl 200000 "aig_bmc"
      (bmcNvDescPtr, bmcNvSafeCase.hintsPtr, BitVec.ofNat 64 bmcNvSafeCase.hintsBs.length, ())
      bmcNvSafeCase.slab).map Prod.fst = some (20#64, ()) := by
  t_kernel_rfl

public theorem bmcNvCexCase_run :
    (runCall (as := [i64, i64, i64]) (bs := [i64]) nvBmcTbl 200000 "aig_bmc"
      (bmcNvDescPtr, bmcNvCexCase.hintsPtr, BitVec.ofNat 64 bmcNvCexCase.hintsBs.length, ())
      bmcNvCexCase.slab).map Prod.fst = some (10#64, ()) := by
  t_kernel_rfl

/-- Kernel-verified safe `NV-1` witness (`ret = 20#64` = `bmcAccept64`): any postcondition `Q`
valid for `aig_bmc` in closed `aigBmcLinkedMod` on `bmcNvSafeCase.mem` (`k = 2`) holds at
`(20#64, m')`. -/
public theorem aig_bmc_nv_safe :
    ∀ (Q : Post [i64]),
      Func.wp (Env.ofModule aigBmcLinkedMod aigBmcLinkedEnv) aig_bmc_body
        (bmcNvDescPtr, bmcNvSafeCase.hintsPtr, BitVec.ofNat 64 bmcNvSafeCase.hintsBs.length, ())
        bmcNvSafeCase.mem Q (fun _ _ _ _ => False) →
      ∃ m' : Mem 64, Q (20#64, ()) m' := by
  intro Q hwp
  obtain ⟨s', hrun⟩ := runCall_of_map_fst bmcNvSafeCase_run
  obtain ⟨m', _, hQ⟩ := wp_pin_bmc_case bmcNvSafeCase hrun Q hwp
  exact ⟨m', hQ⟩

/-- Kernel-verified counterexample `NV-1` witness (`ret = 10#64` = `bmcSat64`): any
postcondition `Q` valid for `aig_bmc` in closed `aigBmcLinkedMod` on `bmcNvCexCase.mem`
(`k = 3`, one `CEX_PI` hint) holds at `(10#64, m')`. -/
public theorem aig_bmc_nv_cex :
    ∀ (Q : Post [i64]),
      Func.wp (Env.ofModule aigBmcLinkedMod aigBmcLinkedEnv) aig_bmc_body
        (bmcNvDescPtr, bmcNvCexCase.hintsPtr, BitVec.ofNat 64 bmcNvCexCase.hintsBs.length, ())
        bmcNvCexCase.mem Q (fun _ _ _ _ => False) →
      ∃ m' : Mem 64, Q (10#64, ()) m' := by
  intro Q hwp
  obtain ⟨s', hrun⟩ := runCall_of_map_fst bmcNvCexCase_run
  obtain ⟨m', _, hQ⟩ := wp_pin_bmc_case bmcNvCexCase hrun Q hwp
  exact ⟨m', hQ⟩

/-! ## 4. Soundness Instantiation & End-to-End Facts -/

private theorem bmcNvCase_hints_len (c : BmcNvCase) :
    c.hintsBs.length = (BitVec.ofNat 64 c.hintsBs.length).toNat := by
  have hLe := c.preBs_len_le
  have hEq := c.preBs_len_eq
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

private theorem bmcNvCase_aig_len (c : BmcNvCase) :
    c.aigBs.length = c.desc.aig_len.toNat := by
  have hLe := c.preBs_len_le; have hEq := c.preBs_len_eq
  dsimp only [BmcNvCase.desc]; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

private theorem bmcNvCase_work_len :
    bmcNvWorkBs.length = bmcNvWorkCap.toNat := by
  rw [bmcNvWorkBs, List.length_replicate]; rfl

/-- Shared soundness instantiation of `aig_bmc_linked_sound` for concrete `BmcNvCase` inputs. -/
public theorem aig_bmc_nv_case_sound (c : BmcNvCase) :
    Func.wp (Env.ofModule aigBmcLinkedMod aigBmcLinkedEnv) aig_bmc_body
      (bmcNvDescPtr, c.hintsPtr, BitVec.ofNat 64 c.hintsBs.length, ()) c.mem
      (fun (res, ()) m' =>
        ∃ workBs' : List UInt8,
          workBs'.length = c.desc.work_cap.toNat ∧
          (res = bmcAccept64 ∨ res = bmcSat64 ∨ res = bmcReject64) ∧
          (bmcDescMem bmcNvDescPtr c.desc ⋆ bytesMem c.desc.aig_ptr c.aigBs ⋆
            bytesMem c.hintsPtr c.hintsBs ⋆ bytesMem c.desc.work_ptr workBs' ⋆
            bytesMem c.padPtr c.padBs) m' ∧
          (res = bmcAccept64 → ∃ g : Aiger19, parseAiger19 c.aigBs = some g ∧
            g.SafeUpTo c.desc.prop.toNat c.desc.k.toNat) ∧
          (res = bmcSat64 → ∃ g : Aiger19, parseAiger19 c.aigBs = some g ∧
            ∃ t ≤ c.desc.k.toNat, g.BadReachableAt c.desc.prop.toNat t))
      (fun _ _ _ _ => False) :=
  aig_bmc_linked_sound bmcNvDescPtr c.hintsPtr (BitVec.ofNat 64 c.hintsBs.length) c.desc
    c.aigBs c.hintsBs bmcNvWorkBs (bytesMem c.padPtr c.padBs) c.mem
    (by decide) (bmcNvCase_aig_len c) (bmcNvCase_hints_len c) bmcNvCase_work_len c.mem_sep

/-- End-to-end: the kernel-reduced `20#64` verdict yields `SafeUpTo 0 2` for the counter. -/
public theorem aig_bmc_nv_safe_spec : bmcNvG.SafeUpTo 0 2 := by
  obtain ⟨m', hQ⟩ := aig_bmc_nv_safe _ (aig_bmc_nv_case_sound bmcNvSafeCase)
  obtain ⟨_, _, _, _, hAcc, _⟩ := hQ
  obtain ⟨g, hP, hSafe⟩ := hAcc rfl
  have hg : g = bmcNvG := Option.some.inj (hP.symm.trans aig_bmc_nv_parse)
  subst hg
  exact hSafe

/-- End-to-end: the kernel-reduced `10#64` verdict yields a bad state reachable within `3`. -/
public theorem aig_bmc_nv_cex_spec : ∃ t ≤ 3, bmcNvG.BadReachableAt 0 t := by
  obtain ⟨m', hQ⟩ := aig_bmc_nv_cex _ (aig_bmc_nv_case_sound bmcNvCexCase)
  obtain ⟨_, _, _, _, _, hSat⟩ := hQ
  obtain ⟨g, hP, hBad⟩ := hSat rfl
  have hg : g = bmcNvG := Option.some.inj (hP.symm.trans aig_bmc_nv_parse)
  subst hg
  exact hBad

end LeanQbe.T.Examples.Cec.Bmc.Proofs.FullNv
