/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Cec.Spec.Core
public import LeanQbe.T.NvKit.Shard
import LeanQbe.T.NvKit.SigsCommon

/-!
# `xor6` Tier-2 Kissat Input Miter, `CEH2` Hints, Slab & Evidence (`Cec.NvTier2.Input`)

Defines the `2`-PI / `6`-AND-gate equivalent XOR miter `cecTier2ProbBs` (`76` B `CEC2`, SOP vs
POS representations of `x₀ ⊕ x₁`) paired with `cecTier2HintsBs` (`80` B `CEH2`: `STRASH 9`,
`EQUIV_SAT target=8 ref_lit=11 flags=2 [tick_lim=1] cone=[3..8]`, `OUTPUT_SAT 0`) and a
`560,000`-byte workspace (`560,160` B total slab at `0x1000#64`, depth-6 `WSlab`, `0` `Proof*`
imports):
- `cecTier2ProbBs_parse`, `cecTier2Prob_miterEquiv`, `cecTier2_parse_equiv`: static `CEC2` parse
  and `MiterEquiv` certificate.
- `cecTier2InitSlab_rel` & `cecTier2_mem_sep_of_wslab`: depth-6 `WSlab` ↔ `Mem 64` bridges.
- `cecTier2Evidence`: concrete post-state `Mem 64` evidence (`CecCtx.kitten_ok = 1`,
  `kitten_max_v = 704`, `out_ok = 1`, `cex_found = 0`, `subst[8] = 11`, plus the exact `159`-byte
  20-clause Tseitin DIMACS tail at `dimacs_buf + 10` written exclusively by
  `cec_cone_refute_kissat` → `cec_write_cone_dimacs`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Cec.NvTier2

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.NvKit
open LeanQbe.T.Examples.Bitblast.Ref
open LeanQbe.T.Examples.Cec.Ref
open LeanQbe.T.Examples.Cec.Spec

public section

/-! ## 1. `xor6` Equivalent `CEC2` Problem & `CEH2` Tier-2 Hints -/

/-- Little-endian `u32` word list (`19` words = `76` B) encoding `xor6` (`2` PI, `6` AND gates,
`1` output pair): SOP `¬(¬(x ∧ ¬y) ∧ ¬(¬x ∧ y))` (`lit 11`) vs POS `¬(¬x ∧ ¬y) ∧ ¬(x ∧ y)`
(`lit 16`). -/
@[expose] def cecTier2ProbWords : List Nat :=
  [ 0x32434543, 2, 2, 6, 1
  , 2, 5, 3, 4, 7, 9
  , 3, 5, 2, 4, 13, 15
  , 16, 11 ]

/-- `76`-byte `CEC2` problem buffer for `xor6`. -/
@[expose] def cecTier2ProbBs : List UInt8 :=
  cecTier2ProbWords.flatMap u32LE

/-- Parsed `CecProb` for `cecTier2ProbBs`. -/
@[expose] def cecTier2Prob : CecProb :=
  { orig := { A := 2, nodes := #[(2, 5), (3, 4), (7, 9), (3, 5), (2, 4), (13, 15)] }
  , outs := [(16, 11)] }

/-- Kernel parse proof: `parseCecProb cecTier2ProbBs = some cecTier2Prob`. -/
theorem cecTier2ProbBs_parse : parseCecProb cecTier2ProbBs = some cecTier2Prob := by
  unfold parseCecProb
  simp [cecTier2ProbBs, cecTier2ProbWords, cecTier2Prob, u32LE, rd32List, rd32LE,
    cec2Magic, cec2Version, cecMaxNodes, cecMaxOut, parseGates, parseOutPairs]

/-- Direct combinational equivalence proof for `xor6` (`SOP(x, y) = POS(x, y)` for all `ρ`). -/
theorem cecTier2Prob_miterEquiv : MiterEquiv cecTier2Prob.toMiter := by
  intro ρ p hp
  simp only [cecTier2Prob, CecProb.toMiter, List.mem_cons, List.not_mem_nil, or_false] at hp
  subst hp
  dsimp only [cecTier2Prob, CecProb.toMiter, Aig.evalLit, Aig.evalNode, Aig.evalNodes, Aig.initVals]
  rw [show (Array.ofFn (n := 2 + 1) fun (i : Fin (2 + 1)) =>
      if i.val == 0 then false else ρ i.val) = #[false, ρ 1, ρ 2] by
    ext i _ _
    · rfl
    · rcases i with _ | _ | _ | i <;> first | rfl | omega]
  cases ρ 1 <;> cases ρ 2 <;> decide

/-- Static equivalence certificate for `cecTier2ProbBs`. -/
theorem cecTier2_parse_equiv :
    ∃ p : CecProb, parseCecProb cecTier2ProbBs = some p ∧ MiterEquiv p.toMiter :=
  ⟨cecTier2Prob, cecTier2ProbBs_parse, cecTier2Prob_miterEquiv⟩

/-- Little-endian `u32` word list (`20` words = `80` B) encoding `CEH2` hints forcing Tier-2
Kissat fallback: `STRASH 9`, `EQUIV_SAT target=8 ref_lit=11 flags=2 [tick_lim=1] cone=[3..8]`,
`OUTPUT_SAT 0`. -/
@[expose] def cecTier2HintsWords : List Nat :=
  [ 0x32484543, 3
  , 1, 4, 9
  , 2, 40, 8, 11, 2, 6, 3, 4, 5, 6, 7, 8
  , 4, 4, 0 ]

/-- `80`-byte `CEH2` untrusted hints buffer for `xor6` (`tick_lim = 1` → Tier-2 Kissat). -/
@[expose] def cecTier2HintsBs : List UInt8 :=
  cecTier2HintsWords.flatMap u32LE

/-! ## 2. `560,160`-Byte Slab Layout (`76` B Prob + `80` B Hints + `4` B Pad + `560,000` B Work) -/

@[expose] def cecTier2ProbPtr : BitVec 64 := 0x1000#64
@[expose] def cecTier2ProbLen : BitVec 64 := 76#64
@[expose] def cecTier2HintsPtr : BitVec 64 := 0x104C#64
@[expose] def cecTier2HintsLen : BitVec 64 := 80#64
@[expose] def cecTier2PadPtr : BitVec 64 := 0x109C#64
@[expose] def cecTier2WorkPtr : BitVec 64 := 0x10A0#64
@[expose] def cecTier2WorkCap : BitVec 64 := 560000#64

/-- `4`-byte zero alignment pad between `cecTier2HintsBs` (`0x109C`) and 8-byte-aligned
`cecTier2WorkPtr` (`0x10A0`). -/
@[expose] def cecTier2PadBs : List UInt8 := [0, 0, 0, 0]

/-- Zero-initialized `560,000`-byte CEC workspace buffer (`sub_avail = 557,296 ≥ 524,288`). -/
@[expose] def cecTier2WorkBs : List UInt8 :=
  List.replicate 560000 (0 : UInt8)

/-- Concatenated `156`-byte prefix (`cecTier2ProbBs ++ cecTier2HintsBs`). -/
@[expose] def cecTier2PrefixBs : List UInt8 :=
  cecTier2ProbBs ++ cecTier2HintsBs

/-- Concrete `560,160`-byte initial slab at `0x1000#64`. -/
@[expose] def cecTier2SlabBytes : List UInt8 :=
  cecTier2PrefixBs ++ (cecTier2PadBs ++ cecTier2WorkBs)

/-- Concrete `Mem 64` entry memory at `cecTier2ProbPtr`. -/
@[expose] def cecTier2Mem : Mem 64 :=
  cecTier2SlabBytes.At cecTier2ProbPtr

/-- Depth-6 `WSlab` (`2 MiB` window, `560,160 ≤ 2,097,152`) representing `cecTier2Mem`. -/
@[expose] def cecTier2InitSlab : WSlab :=
  WSlab.ofBytes cecTier2ProbPtr 6 560160 cecTier2PrefixBs

private theorem flatMap_u32LE_length (ws : List Nat) :
    (ws.flatMap u32LE).length = 4 * ws.length := by
  induction ws with
  | nil => rfl
  | cons _ rest ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons, List.length_nil, ih, u32LE]
    omega

theorem cecTier2ProbBs_length : cecTier2ProbBs.length = 76 := by
  rw [cecTier2ProbBs, flatMap_u32LE_length]; decide

theorem cecTier2HintsBs_length : cecTier2HintsBs.length = 80 := by
  rw [cecTier2HintsBs, flatMap_u32LE_length]; decide

theorem cecTier2PrefixBs_length : cecTier2PrefixBs.length = 156 := by
  rw [cecTier2PrefixBs, List.length_append, cecTier2ProbBs_length, cecTier2HintsBs_length]

theorem cecTier2PadBs_length : cecTier2PadBs.length = 4 := rfl

theorem cecTier2WorkBs_length : cecTier2WorkBs.length = 560000 :=
  List.length_replicate

theorem cecTier2SlabBytes_length : cecTier2SlabBytes.length = 560160 := by
  rw [cecTier2SlabBytes, List.length_append, List.length_append,
    cecTier2PrefixBs_length, cecTier2PadBs_length, cecTier2WorkBs_length]

private theorem replicate_add_local {α : Type _} (x : α) :
    ∀ a b : Nat, List.replicate (a + b) x = List.replicate a x ++ List.replicate b x
  | 0, _ => by simp
  | a + 1, b => by
    rw [Nat.succ_add, List.replicate_succ, List.replicate_succ, List.cons_append,
      replicate_add_local x a b]

theorem cecTier2InitSlab_rel : cecTier2InitSlab.Rel cecTier2Mem := by
  have h := WSlab.ofBytes_rel cecTier2ProbPtr 6 560160 cecTier2PrefixBs
    (by rw [cecTier2PrefixBs_length]; decide) (by decide) (by decide)
  have hrep : List.replicate (560160 - cecTier2PrefixBs.length) (0 : UInt8) =
      cecTier2PadBs ++ cecTier2WorkBs := by
    rw [cecTier2PrefixBs_length]
    change List.replicate (4 + 560000) (0 : UInt8) = List.replicate 4 0 ++ List.replicate 560000 0
    exact replicate_add_local 0 4 560000
  rw [hrep] at h
  exact h

/-! ## 3. Post-State Tier-2 Kissat Observables (`cecTier2Evidence`) -/

/-- `CecCtx.subst[8]` address inside workspace (`subst = 4680`, `+ 32 = 4712 = 0x1268#64`). -/
@[expose] def cecTier2Subst8Ptr : BitVec 64 := 0x1268#64

/-- `CecCtx.dimacs_buf + 10` address (`5040 + 10 = 5050 = 0x13BA#64`), immediately following the
`10`-byte `"p cnf 1 0\n"` header written by post-Kissat `cec_init_kitten`. -/
@[expose] def cecTier2DimacsTailPtr : BitVec 64 := 0x13BA#64

/-- Exact `159`-byte `xor6` 20-clause Tseitin DIMACS tail (`"\n-1 7 0\n-1 -8 0\n...-6 3 0\n"`)
written to `dimacs_buf + 10` exclusively by `cec_cone_refute_kissat` → `cec_write_cone_dimacs`
and preserved in post-state `Mem 64` after `cec_init_kitten` restores Kitten (`p[0..9]`). -/
@[expose] def cecTier2DimacsTailBytes : List UInt8 :=
  [ 10, 45, 49, 32, 55, 32, 48, 10, 45, 49, 32, 45, 56, 32, 48, 10
  , 49, 32, 45, 55, 32, 56, 32, 48, 10, 45, 50, 32, 45, 55, 32, 48
  , 10, 45, 50, 32, 56, 32, 48, 10, 50, 32, 55, 32, 45, 56, 32, 48
  , 10, 45, 51, 32, 45, 49, 32, 48, 10, 45, 51, 32, 45, 50, 32, 48
  , 10, 51, 32, 49, 32, 50, 32, 48, 10, 45, 52, 32, 45, 55, 32, 48
  , 10, 45, 52, 32, 45, 56, 32, 48, 10, 52, 32, 55, 32, 56, 32, 48
  , 10, 45, 53, 32, 55, 32, 48, 10, 45, 53, 32, 56, 32, 48, 10, 53
  , 32, 45, 55, 32, 45, 56, 32, 48, 10, 45, 54, 32, 45, 52, 32, 48
  , 10, 45, 54, 32, 45, 53, 32, 48, 10, 54, 32, 52, 32, 53, 32, 48
  , 10, 54, 32, 45, 51, 32, 48, 10, 45, 54, 32, 51, 32, 48, 10 ]

/-- Direct `Mem 64` evidence from the workspace after `cec_check_bytes` proving Tier-2 Kissat ran
and completed `xor6` (`CecCtx.kitten_ok = 1`, `kitten_max_v = 704`, `out_ok = 1`, `cex_found = 0`,
`subst[8] = 11`, and the intact `159`-byte 20-clause Tseitin DIMACS tail at `dimacs_buf + 10`
emitted exclusively by `cec_cone_refute_kissat` → `cec_write_cone_dimacs`). -/
@[expose] def cecTier2Evidence (m' : Mem 64) : Prop :=
  loadVal m' i32 (cecTier2WorkPtr + 224#64) = some 1#32 ∧
  loadVal m' i32 (cecTier2WorkPtr + 228#64) = some 704#32 ∧
  loadVal m' i32 (cecTier2WorkPtr + 232#64) = some 1#32 ∧
  loadVal m' i32 (cecTier2WorkPtr + 236#64) = some 0#32 ∧
  loadVal m' i32 cecTier2Subst8Ptr = some 11#32 ∧
  m'.loadBytes cecTier2DimacsTailPtr 159 = some cecTier2DimacsTailBytes

/-! ## 4. `WSlab` ↔ Separation-Logic Footprint Bridge -/

/-- Reconstruct the exact three-buffer + alignment-pad footprint from `WSlab.Rel` and preserved
immutable prefix bytes. -/
theorem cecTier2_mem_sep_of_wslab {s' : WSlab} {m' : Mem 64} (hrel : s'.Rel m')
    (hbase : s'.base = cecTier2ProbPtr.toNat) (hlen : s'.len = 560160)
    (hpref : s'.loadBytes cecTier2ProbPtr 160 = some (cecTier2PrefixBs ++ cecTier2PadBs)) :
    (bytesMem cecTier2ProbPtr cecTier2ProbBs ⋆ bytesMem cecTier2HintsPtr cecTier2HintsBs ⋆
      bytesMem cecTier2PadPtr cecTier2PadBs ⋆ region cecTier2WorkPtr 560000 ⋆ emp) m' := by
  have hplen : (cecTier2PrefixBs ++ cecTier2PadBs).length = 160 := by
    rw [List.length_append, cecTier2PrefixBs_length, cecTier2PadBs_length]
  have hsep := wslab_split_bytes_region (workLen := 560000) hrel hbase
    (by rw [hlen, hplen]) (by rw [hplen]; decide) (by rw [hplen]; exact hpref)
  rw [hplen,
    bytes_append cecTier2ProbPtr cecTier2PrefixBs cecTier2PadBs
      (by rw [cecTier2PrefixBs_length, cecTier2PadBs_length]; decide),
    cecTier2PrefixBs_length, cecTier2PrefixBs,
    bytes_append cecTier2ProbPtr cecTier2ProbBs cecTier2HintsBs
      (by rw [cecTier2ProbBs_length, cecTier2HintsBs_length]; decide),
    cecTier2ProbBs_length] at hsep
  have hp1 : cecTier2ProbPtr + BitVec.ofNat 64 76 = cecTier2HintsPtr := rfl
  have hp2 : cecTier2ProbPtr + BitVec.ofNat 64 156 = cecTier2PadPtr := rfl
  have hp3 : cecTier2ProbPtr + BitVec.ofNat 64 160 = cecTier2WorkPtr := rfl
  rw [hp1, hp2, hp3] at hsep
  have hb1 : bytesMem cecTier2ProbPtr cecTier2ProbBs = bytes cecTier2ProbPtr cecTier2ProbBs :=
    array_i8_map_toBitVec_eq_bytes _ _ (by decide)
  have hb2 : bytesMem cecTier2HintsPtr cecTier2HintsBs = bytes cecTier2HintsPtr cecTier2HintsBs :=
    array_i8_map_toBitVec_eq_bytes _ _ (by decide)
  have hb3 : bytesMem cecTier2PadPtr cecTier2PadBs = bytes cecTier2PadPtr cecTier2PadBs :=
    array_i8_map_toBitVec_eq_bytes _ _ (by decide)
  rw [hb1, hb2, hb3]
  exact hsep

end

end LeanQbe.T.Examples.Cec.NvTier2
