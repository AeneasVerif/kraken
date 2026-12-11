module

public import LeanQbe.T.Examples.Kissat.Plain
public import LeanQbe.T.Examples.Kissat.DimacsLemmas
public import LeanQbe.T.Examples.Kissat.Spec.Ref.Dimacs
public import LeanQbe.T.Examples.Kissat.PlainStepTactics
import Kraken.Mem
import Kraken.Separation
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Logic.FrameCalc.Std.C0

/-!
# Kissat `D-Plain` Arena Layout, State, and Memory Bridges — Part 1 (`Stage 3`)

Defines:
1. `plainMinDepthOf`, `plainFixedBytes`, and `PlainCfg` (`COMPACT` 32-bit word `arena`,
   contiguous `watch_vec` / `watch_stk`, `trail_pos`, `shrink_stk`, `red_refs`,
   `glue_used`, `delayed`, and dual-mode VSIDS/VMTF arrays), plus `regions_to_avail`.
2. `PlainHeur` (non-soundness heuristic fields & arrays), `PlainState`, `LengthsOk`, and
   the 92-word `hdrTailWords` projection matching `PlainHdr` byte offsets `32..760`.
3. `PlainMem`, `PlainArenaInv`, `PlainRest`, `plainMem_anyDimacs_to_region`, and
   `check_model` framing bridges (`plainMem_to_checkModel`, `checkModel_post_to_region`).
4. `@[c0_load]` / `@[c0_store]` helpers for `KissatDimacs` and header words `0..40`.
-/

set_option autoImplicit false
set_option framecalc.check false

@[expose] public section

namespace LeanQbe.T.Examples.Kissat

open Std Std.Sat Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.ProofUtil
open LeanQbe.T.Examples.LratBytes
open Kraken.Bedrock2.Test
open scoped LeanQbe.T.FC

export LeanQbe.T.Examples.Kissat.Ref
  ( shiftDownClause shiftDownCnf CnfVarsPos cnfVarsPos_empty cnfVarsPos_add
    shiftDownClause_sat_of_sat shiftDownCnf_unsat shiftDownCnf_add
    shiftDownCnf_entails_add shiftDownCnf_entails_added shiftDownClause_kissatLits
    entails_of_mem_or_false entails_resolve_to
    nodup_map_of_inj nodup_length_le_of_lt nodup_lt_of_missing
    inj_lt_of_missing le_of_surj_range1 )

theorem array_to_region {t : Ty} {a : BitVec 64} {xs : List (Val t)} {f : Mem 64}
    (h : t.bytes * xs.length ≤ 2 ^ 64) (hf : array a xs f) :
    region a (t.bytes * xs.length) f :=
  ⟨bytesOf xs, bytesOf_length xs, array_eq_bytesOf a xs h hf⟩

theorem bytesOf_i8_eq_map (xs : List (BitVec 8)) :
    bytesOf (t := i8) xs = xs.map UInt8.ofBitVec := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [bytesOf, List.flatMap_cons, List.map_cons, toBits, i8, Ty.bytes, Ty.size] at ih ⊢
    rw [ih]
    have h1 : Int.toBytes 1 (x.setWidth 8).toInt = [UInt8.ofBitVec x] := by
      rw [BitVec.setWidth_eq, ← Int.toBytes_emod, show (8 * 1 : Nat) = 8 by rfl]
      change Int.toBytes 1 (x.toInt % (2 ^ 8 : Int)) = [UInt8.ofBitVec x]
      rw [BitVec.toInt_emod_two_pow]
      exact toBytes_u8 (UInt8.ofBitVec x)
    rw [h1]; rfl

theorem byte1_eq_cell_i8 (a v : BitVec 64) : byte1 a v = cell (t := i8) a (v.setWidth 8) := by
  unfold byte1 cell; congr 2
  have h1 : (8 * i8.bytes : Nat) = 8 := rfl
  rw [← Int.toBytes_emod (n := 1), ← Int.toBytes_emod (n := i8.bytes)]
  congr 1
  simp only [Int.take, toBits, i8, Ty.bytes, Ty.size, BitVec.setWidth_eq]
  change (v.toNat : Int) % (2 ^ 8 : Int) = (v.setWidth 8).toInt % (2 ^ 8 : Int)
  rw [BitVec.toInt_emod_two_pow, BitVec.toNat_setWidth]
  exact_mod_cast (rfl : v.toNat % 2 ^ 8 = v.toNat % 2 ^ 8)

theorem int4_eq_cell_i32 (a v : BitVec 64) : int4 a v = cell (t := i32) a (v.setWidth 32) := by
  unfold int4 cell; congr 2
  rw [← Int.toBytes_emod (n := 4), ← Int.toBytes_emod (n := i32.bytes)]
  congr 1
  simp only [Int.take, toBits, i32, Ty.bytes, Ty.size, BitVec.setWidth_eq]
  change (v.toNat : Int) % (2 ^ 32 : Int) = (v.setWidth 32).toInt % (2 ^ 32 : Int)
  rw [BitVec.toInt_emod_two_pow, BitVec.toNat_setWidth]
  exact_mod_cast (rfl : v.toNat % 2 ^ 32 = v.toNat % 2 ^ 32)

theorem byte1Array_eq_array_i8 (a : BitVec 64) (xs : List (BitVec 64)) :
    byte1Array a xs = array (t := i8) a (xs.map (·.setWidth 8)) := by
  induction xs generalizing a with
  | nil => rfl
  | cons x xs ih =>
    rw [byte1Array_cons, List.map_cons, array_cons, byte1_eq_cell_i8, ih]; rfl

theorem int4Array_eq_array_i32 (a : BitVec 64) (xs : List (BitVec 64)) :
    int4Array a xs = array (t := i32) a (xs.map (·.setWidth 32)) := by
  induction xs generalizing a with
  | nil => rfl
  | cons x xs ih =>
    rw [int4Array_cons, List.map_cons, array_cons, int4_eq_cell_i32, ih]; rfl

theorem region_to_array_i8 {a : BitVec 64} (k : Nat) (hk : k ≤ 2 ^ 64) {f : Mem 64}
    (hf : region a k f) : ∃ xs : List (BitVec 8), xs.length = k ∧ array (t := i8) a xs f := by
  obtain ⟨ws, hlen, hba⟩ := region_to_byte1Array k hk hf
  rw [byte1Array_eq_array_i8] at hba
  exact ⟨ws.map (·.setWidth 8), by simp [hlen], hba⟩

theorem region_to_array_i32 {a : BitVec 64} (k : Nat) (hk : 4 * k ≤ 2 ^ 64) {f : Mem 64}
    (hf : region a (4 * k) f) :
    ∃ xs : List (BitVec 32), xs.length = k ∧ array (t := i32) a xs f := by
  obtain ⟨ws, hlen, hia⟩ := region_to_int4Array k hk hf
  rw [int4Array_eq_array_i32] at hia
  exact ⟨ws.map (·.setWidth 32), by simp [hlen], hia⟩

theorem region_to_array64 {a : BitVec 64} (k : Nat) (hk : 8 * k ≤ 2 ^ 64) {f : Mem 64}
    (hf : region a (8 * k) f) : ∃ xs : List (BitVec 64), xs.length = k ∧ array64 a xs f := by
  obtain ⟨ws, hlen, hwa⟩ := region_to_word8Array k hk hf
  rw [← array64_eq_word8Array] at hwa
  exact ⟨ws, hlen, hwa⟩

theorem bv32_zext64_eq (x : BitVec 32) : x.setWidth 64 = BitVec.ofNat 64 x.toNat := by
  apply BitVec.eq_of_toNat_eq
  have hx := x.isLt
  simp [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega : x.toNat < 2 ^ 64)]

theorem bv32_lshr_1 (x : BitVec 32) : (x >>> 1).toNat = x.toNat / 2 := by
  simp [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]

theorem bv32_xor_1 (x : BitVec 32) : (x ^^^ (1 : BitVec 32)).toNat = x.toNat ^^^ 1 := by
  simp [BitVec.toNat_xor]

theorem bv32_and_1 (x : BitVec 32) : (x &&& (1 : BitVec 32)).toNat = x.toNat % 2 := by
  simp [BitVec.toNat_and, Nat.and_one_is_mod]

theorem bv_ofNat_toNat_eq {n : Nat} (x : BitVec n) : BitVec.ofNat n x.toNat = x :=
  BitVec.eq_of_toNat_eq (by simp)

theorem litNeg_lt_two_mul {l mv : Nat} (hl : l < 2 * mv) : (l ^^^ 1) < 2 * mv := by
  have h := litNeg_eq l; unfold litNeg at h; split at h <;> omega

theorem bv64_mul4_nat (n : Nat) :
    BitVec.ofNat 64 n * (4 : BitVec 64) = BitVec.ofNat 64 (4 * n) := by grind

theorem bv64_trunc32_ofNat {n : Nat} (hn : n < 2 ^ 32) :
    (BitVec.ofNat 64 n).setWidth 32 = BitVec.ofNat 32 n := by
  apply BitVec.eq_of_toNat_eq
  simp [Nat.mod_eq_of_lt hn]

theorem bv32_ofNat_toNat {n : Nat} (hn : n < 2 ^ 32) :
    (BitVec.ofNat 32 n).toNat = n := by
  simp [Nat.mod_eq_of_lt hn]

theorem bv64_ofNat_toNat {n : Nat} (hn : n < 2 ^ 64) :
    (BitVec.ofNat 64 n).toNat = n := by
  simp [Nat.mod_eq_of_lt hn]

theorem bv32_ult_eq {a b : Nat} (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) :
    (BitVec.ofNat 32 a).ult (BitVec.ofNat 32 b) = decide (a < b) := by
  simp [BitVec.ult, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]

theorem trunc32_8_one : (1 : BitVec 32).setWidth 8 = 1#8 := rfl

theorem i8_vals_sgt0 {b : BitVec 8} (hd : b = 0#8 ∨ b = 1#8 ∨ b = 0xFF#8) :
    (0#32).slt (b.signExtend 32) = true ↔ b = 1#8 := by
  rcases hd with rfl | rfl | rfl <;> decide

theorem i8_vals_slt0 {b : BitVec 8} (hd : b = 0#8 ∨ b = 1#8 ∨ b = 0xFF#8) :
    (b.signExtend 32).slt 0#32 = true ↔ b = 0xFF#8 := by
  rcases hd with rfl | rfl | rfl <;> decide

def valsBytes (mv : Nat) : Nat := ((2 * mv + 7) / 8) * 8
def markBytes (mv : Nat) : Nat := ((mv + 7) / 8) * 8
def u32VarBytes (mv : Nat) : Nat := ((4 * mv + 7) / 8) * 8

theorem valsBytes_ge (mv : Nat) : 2 * mv ≤ valsBytes mv := by unfold valsBytes; omega
theorem markBytes_ge (mv : Nat) : mv ≤ markBytes mv := by unfold markBytes; omega
theorem u32VarBytes_ge (mv : Nat) : 4 * mv ≤ u32VarBytes mv := by unfold u32VarBytes; omega

/-- Re-merge aligned header region with leading alignment pad into `region work_ptr work_len`. -/
theorem pad_region_merge {work_ptr : BitVec 64} {pad avail : Nat} {m : Mem 64}
    (hfit : pad + avail ≤ 2 ^ 64)
    (hm : (region work_ptr pad ⋆ region (work_ptr + BitVec.ofNat 64 pad) avail) m) :
    region work_ptr (pad + avail) m := by
  rwa [region_merge_eq rfl hfit] at hm

end LeanQbe.T.Examples.Kissat

namespace LeanQbe.T.Examples.Kissat.Plain

open Std Std.Sat Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.ProofUtil
open LeanQbe.T.Examples.LratBytes
open LeanQbe.T.Examples.Kissat
open Kraken.Bedrock2.Test
open scoped LeanQbe.T.FC

/-! ## 1. Arithmetic, alignment, and `PlainHdr` layout sizes -/

def plainMinDepthOf (mv : Nat) : Nat :=
  if mv + 1 < 1000 then mv + 1 else 1000

/-- Fixed byte footprint required by `plain_init_state` (`sizeof(PlainHdr) = 768`,
`glue_used = 256`, plus variable tables). -/
def plainFixedBytes (mv : Nat) : Nat :=
  1024 + valsBytes mv + 4 * markBytes mv + 12 * u32VarBytes mv + 32 * mv +
    8 * plainMinDepthOf mv

theorem plainMinDepthOf_pos (mv : Nat) : 1 ≤ plainMinDepthOf mv := by
  unfold plainMinDepthOf; split <;> omega

theorem plainMinDepthOf_le (mv : Nat) : plainMinDepthOf mv ≤ 1000 := by
  unfold plainMinDepthOf; split <;> omega

theorem plainFixedBytes_lt {mv : Nat} (hmv : mv < dimacsBound) :
    plainFixedBytes mv < 2 ^ 35 := by
  unfold plainFixedBytes valsBytes markBytes u32VarBytes plainMinDepthOf dimacsBound at *
  split <;> omega

def plainAlignPad (p : BitVec 64) : Nat :=
  if p.toNat % 8 = 0 then 0 else 8 - p.toNat % 8

theorem plainAlignPad_lt8 (p : BitVec 64) : plainAlignPad p < 8 := by
  unfold plainAlignPad; split <;> omega

theorem plain_bv64_sub_pad {w : Nat} {p : BitVec 64}
    (hle : plainAlignPad p ≤ w) (hw : w < 2 ^ 64) :
    BitVec.ofNat 64 w - BitVec.ofNat 64 (plainAlignPad p) =
      BitVec.ofNat 64 (w - plainAlignPad p) :=
  bv_sub_ofNat hle hw

/-! ## 2. `PlainCfg` arena geometry -/

/-- Static arena geometry established by `plain_init_state` in `Plain1`. -/
structure PlainCfg where
  hdr : BitVec 64
  avail : Nat
  mv : Nat
  nc : Nat
  arena_cap : Nat
  wcap : Nat
  delayed_cap : Nat
  red_cap : Nat
  hmv : mv < dimacsBound
  hnc : nc < dimacsBound
  harena : arena_cap < 2 * dimacsBound
  hwcap : wcap < 2 * dimacsBound
  hdel : delayed_cap < dimacsBound
  hred : red_cap < 2 * dimacsBound
  havail_fit : hdr.toNat + avail < 2 ^ 64
  hsize : plainFixedBytes mv + 4 * arena_cap + 4 * wcap + 12 * delayed_cap +
    4 * red_cap ≤ avail

namespace PlainCfg

def minDepth (c : PlainCfg) : Nat := plainMinDepthOf c.mv

def pVals (c : PlainCfg) : BitVec 64 := c.hdr + BitVec.ofNat 64 768
def pMark (c : PlainCfg) : BitVec 64 := c.pVals + BitVec.ofNat 64 (valsBytes c.mv)
def pPhases (c : PlainCfg) : BitVec 64 := c.pMark + BitVec.ofNat 64 (markBytes c.mv)
def pPhasesTarget (c : PlainCfg) : BitVec 64 :=
  c.pPhases + BitVec.ofNat 64 (markBytes c.mv)
def pPhasesBest (c : PlainCfg) : BitVec 64 :=
  c.pPhasesTarget + BitVec.ofNat 64 (markBytes c.mv)
def pLevel (c : PlainCfg) : BitVec 64 :=
  c.pPhasesBest + BitVec.ofNat 64 (markBytes c.mv)
def pReason (c : PlainCfg) : BitVec 64 := c.pLevel + BitVec.ofNat 64 (u32VarBytes c.mv)
def pTrail (c : PlainCfg) : BitVec 64 := c.pReason + BitVec.ofNat 64 (u32VarBytes c.mv)
def pTrailPos (c : PlainCfg) : BitVec 64 := c.pTrail + BitVec.ofNat 64 (u32VarBytes c.mv)
def pTmp (c : PlainCfg) : BitVec 64 := c.pTrailPos + BitVec.ofNat 64 (u32VarBytes c.mv)
def pHeap (c : PlainCfg) : BitVec 64 := c.pTmp + BitVec.ofNat 64 (u32VarBytes c.mv)
def pPos (c : PlainCfg) : BitVec 64 := c.pHeap + BitVec.ofNat 64 (u32VarBytes c.mv)
def pMinClr (c : PlainCfg) : BitVec 64 := c.pPos + BitVec.ofNat 64 (u32VarBytes c.mv)
def pShrinkStk (c : PlainCfg) : BitVec 64 :=
  c.pMinClr + BitVec.ofNat 64 (u32VarBytes c.mv)
def pQPrev (c : PlainCfg) : BitVec 64 :=
  c.pShrinkStk + BitVec.ofNat 64 (u32VarBytes c.mv)
def pQNext (c : PlainCfg) : BitVec 64 := c.pQPrev + BitVec.ofNat 64 (u32VarBytes c.mv)
def pQStamp (c : PlainCfg) : BitVec 64 := c.pQNext + BitVec.ofNat 64 (u32VarBytes c.mv)
def pWvec (c : PlainCfg) : BitVec 64 := c.pQStamp + BitVec.ofNat 64 (u32VarBytes c.mv)
def pWsort (c : PlainCfg) : BitVec 64 := c.pWvec + BitVec.ofNat 64 (16 * c.mv)
def pScore (c : PlainCfg) : BitVec 64 := c.pWsort + BitVec.ofNat 64 (8 * c.mv)
def pMinStk (c : PlainCfg) : BitVec 64 := c.pScore + BitVec.ofNat 64 (8 * c.mv)
def pGlueUsed (c : PlainCfg) : BitVec 64 := c.pMinStk + BitVec.ofNat 64 (8 * c.minDepth)
def pArena (c : PlainCfg) : BitVec 64 := c.pGlueUsed + BitVec.ofNat 64 256
def pWstk (c : PlainCfg) : BitVec 64 := c.pArena + BitVec.ofNat 64 (4 * c.arena_cap)
def pDelayed (c : PlainCfg) : BitVec 64 := c.pWstk + BitVec.ofNat 64 (4 * c.wcap)
def pRedRefs (c : PlainCfg) : BitVec 64 := c.pDelayed + BitVec.ofNat 64 (12 * c.delayed_cap)
def pSlack (c : PlainCfg) : BitVec 64 := c.pRedRefs + BitVec.ofNat 64 (4 * c.red_cap)
def slack (c : PlainCfg) : Nat :=
  c.avail - (plainFixedBytes c.mv + 4 * c.arena_cap + 4 * c.wcap +
    12 * c.delayed_cap + 4 * c.red_cap)

def padMarks (c : PlainCfg) : Mem 64 → Prop :=
  region (c.pVals + BitVec.ofNat 64 (2 * c.mv)) (valsBytes c.mv - 2 * c.mv) ⋆
  region (c.pMark + BitVec.ofNat 64 c.mv) (markBytes c.mv - c.mv) ⋆
  region (c.pPhases + BitVec.ofNat 64 c.mv) (markBytes c.mv - c.mv) ⋆
  region (c.pPhasesTarget + BitVec.ofNat 64 c.mv) (markBytes c.mv - c.mv) ⋆
  region (c.pPhasesBest + BitVec.ofNat 64 c.mv) (markBytes c.mv - c.mv)

def padU32A (c : PlainCfg) : Mem 64 → Prop :=
  region (c.pLevel + BitVec.ofNat 64 (4 * c.mv)) (u32VarBytes c.mv - 4 * c.mv) ⋆
  region (c.pReason + BitVec.ofNat 64 (4 * c.mv)) (u32VarBytes c.mv - 4 * c.mv) ⋆
  region (c.pTrail + BitVec.ofNat 64 (4 * c.mv)) (u32VarBytes c.mv - 4 * c.mv) ⋆
  region (c.pTrailPos + BitVec.ofNat 64 (4 * c.mv)) (u32VarBytes c.mv - 4 * c.mv) ⋆
  region (c.pTmp + BitVec.ofNat 64 (4 * c.mv)) (u32VarBytes c.mv - 4 * c.mv) ⋆
  region (c.pHeap + BitVec.ofNat 64 (4 * c.mv)) (u32VarBytes c.mv - 4 * c.mv)

def padU32B (c : PlainCfg) : Mem 64 → Prop :=
  region (c.pPos + BitVec.ofNat 64 (4 * c.mv)) (u32VarBytes c.mv - 4 * c.mv) ⋆
  region (c.pMinClr + BitVec.ofNat 64 (4 * c.mv)) (u32VarBytes c.mv - 4 * c.mv) ⋆
  region (c.pShrinkStk + BitVec.ofNat 64 (4 * c.mv)) (u32VarBytes c.mv - 4 * c.mv) ⋆
  region (c.pQPrev + BitVec.ofNat 64 (4 * c.mv)) (u32VarBytes c.mv - 4 * c.mv) ⋆
  region (c.pQNext + BitVec.ofNat 64 (4 * c.mv)) (u32VarBytes c.mv - 4 * c.mv) ⋆
  region (c.pQStamp + BitVec.ofNat 64 (4 * c.mv)) (u32VarBytes c.mv - 4 * c.mv)

/-- Combined alignment padding and trailing slack regions (untouched after `plain_init_state`). -/
def pad (c : PlainCfg) : Mem 64 → Prop :=
  c.padMarks ⋆ c.padU32A ⋆ c.padU32B ⋆ region c.pSlack c.slack

private def regionSeq : List (BitVec 64 × Nat) → Mem 64 → Prop
  | [] => emp
  | (a, n) :: rs => region a n ⋆ regionSeq rs

private def Contig (a : BitVec 64) : List (BitVec 64 × Nat) → Prop
  | [] => True
  | (b, n) :: rs => b = a ∧ Contig (b + BitVec.ofNat 64 n) rs

private theorem regionSeq_to_region (a : BitVec 64) (rs : List (BitVec 64 × Nat))
    (hcon : Contig a rs) (hfit : (rs.map Prod.snd).sum ≤ 2 ^ 64)
    (m : Mem 64) (h : regionSeq rs m) : region a (rs.map Prod.snd).sum m := by
  induction rs generalizing a m with
  | nil =>
    rw [regionSeq, emp_iff] at h
    exact ⟨[], rfl, by rw [list_At_nil_eq_empty, h]⟩
  | cons p rs ih =>
    rcases hcon with ⟨rfl, hcon'⟩
    have h12 : (region p.1 p.2 ⋆ region (p.1 + BitVec.ofNat 64 p.2) (rs.map Prod.snd).sum) m :=
      sep_mono2 (fun _ h => h)
        (fun m2 h2 => ih (p.1 + BitVec.ofNat 64 p.2) hcon' (by simp at hfit; omega) m2 h2) m h
    rw [region_merge_eq rfl (by simpa using hfit)] at h12
    simpa using h12

private theorem bv_add_sub {p : BitVec 64} {k n : Nat} (hk : k ≤ n) :
    p + BitVec.ofNat 64 k + BitVec.ofNat 64 (n - k) = p + BitVec.ofNat 64 n := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_sub_cancel' hk]

/-- Collapse all 28 active memory regions + padding back into `region c.hdr c.avail`. -/
theorem regions_to_avail (c : PlainCfg) {m : Mem 64}
    (hm : (region c.hdr 32 ⋆ region (c.hdr + BitVec.ofNat 64 32) 736 ⋆
      region c.pVals (2 * c.mv) ⋆ region c.pMark c.mv ⋆ region c.pPhases c.mv ⋆
      region c.pPhasesTarget c.mv ⋆ region c.pPhasesBest c.mv ⋆
      region c.pLevel (4 * c.mv) ⋆ region c.pReason (4 * c.mv) ⋆
      region c.pTrail (4 * c.mv) ⋆ region c.pTrailPos (4 * c.mv) ⋆
      region c.pTmp (4 * c.mv) ⋆ region c.pHeap (4 * c.mv) ⋆
      region c.pPos (4 * c.mv) ⋆ region c.pMinClr (4 * c.mv) ⋆
      region c.pShrinkStk (4 * c.mv) ⋆ region c.pQPrev (4 * c.mv) ⋆
      region c.pQNext (4 * c.mv) ⋆ region c.pQStamp (4 * c.mv) ⋆
      region c.pWvec (16 * c.mv) ⋆ region c.pWsort (8 * c.mv) ⋆
      region c.pScore (8 * c.mv) ⋆ region c.pMinStk (8 * c.minDepth) ⋆
      region c.pGlueUsed 256 ⋆ region c.pArena (4 * c.arena_cap) ⋆
      region c.pWstk (4 * c.wcap) ⋆ region c.pDelayed (12 * c.delayed_cap) ⋆
      region c.pRedRefs (4 * c.red_cap) ⋆ c.pad) m) : region c.hdr c.avail m := by
  have hfit := c.havail_fit; have hsz := c.hsize; have hfx := plainFixedBytes_lt c.hmv
  have hv := valsBytes_ge c.mv; have hmk := markBytes_ge c.mv; have hu := u32VarBytes_ge c.mv
  let rs : List (BitVec 64 × Nat) :=
    [ (c.hdr, 32), (c.hdr + BitVec.ofNat 64 32, 736),
      (c.pVals, 2 * c.mv),
      (c.pVals + BitVec.ofNat 64 (2 * c.mv), valsBytes c.mv - 2 * c.mv),
      (c.pMark, c.mv), (c.pMark + BitVec.ofNat 64 c.mv, markBytes c.mv - c.mv),
      (c.pPhases, c.mv), (c.pPhases + BitVec.ofNat 64 c.mv, markBytes c.mv - c.mv),
      (c.pPhasesTarget, c.mv),
      (c.pPhasesTarget + BitVec.ofNat 64 c.mv, markBytes c.mv - c.mv),
      (c.pPhasesBest, c.mv), (c.pPhasesBest + BitVec.ofNat 64 c.mv, markBytes c.mv - c.mv),
      (c.pLevel, 4 * c.mv), (c.pLevel + BitVec.ofNat 64 (4 * c.mv), u32VarBytes c.mv - 4 * c.mv),
      (c.pReason, 4 * c.mv),
      (c.pReason + BitVec.ofNat 64 (4 * c.mv), u32VarBytes c.mv - 4 * c.mv),
      (c.pTrail, 4 * c.mv), (c.pTrail + BitVec.ofNat 64 (4 * c.mv), u32VarBytes c.mv - 4 * c.mv),
      (c.pTrailPos, 4 * c.mv),
      (c.pTrailPos + BitVec.ofNat 64 (4 * c.mv), u32VarBytes c.mv - 4 * c.mv),
      (c.pTmp, 4 * c.mv), (c.pTmp + BitVec.ofNat 64 (4 * c.mv), u32VarBytes c.mv - 4 * c.mv),
      (c.pHeap, 4 * c.mv), (c.pHeap + BitVec.ofNat 64 (4 * c.mv), u32VarBytes c.mv - 4 * c.mv),
      (c.pPos, 4 * c.mv), (c.pPos + BitVec.ofNat 64 (4 * c.mv), u32VarBytes c.mv - 4 * c.mv),
      (c.pMinClr, 4 * c.mv),
      (c.pMinClr + BitVec.ofNat 64 (4 * c.mv), u32VarBytes c.mv - 4 * c.mv),
      (c.pShrinkStk, 4 * c.mv),
      (c.pShrinkStk + BitVec.ofNat 64 (4 * c.mv), u32VarBytes c.mv - 4 * c.mv),
      (c.pQPrev, 4 * c.mv), (c.pQPrev + BitVec.ofNat 64 (4 * c.mv), u32VarBytes c.mv - 4 * c.mv),
      (c.pQNext, 4 * c.mv), (c.pQNext + BitVec.ofNat 64 (4 * c.mv), u32VarBytes c.mv - 4 * c.mv),
      (c.pQStamp, 4 * c.mv),
      (c.pQStamp + BitVec.ofNat 64 (4 * c.mv), u32VarBytes c.mv - 4 * c.mv),
      (c.pWvec, 16 * c.mv), (c.pWsort, 8 * c.mv), (c.pScore, 8 * c.mv),
      (c.pMinStk, 8 * c.minDepth), (c.pGlueUsed, 256), (c.pArena, 4 * c.arena_cap),
      (c.pWstk, 4 * c.wcap), (c.pDelayed, 12 * c.delayed_cap), (c.pRedRefs, 4 * c.red_cap),
      (c.pSlack, c.slack) ]
  have hsum : (rs.map Prod.snd).sum = c.avail := by
    simp only [rs, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    unfold slack plainFixedBytes at hsz ⊢; unfold minDepth; omega
  have hcon : Contig c.hdr rs := by
    simp only [rs, Contig, eq_self, true_and, and_true]
    refine ⟨
      by unfold pVals; rw [BitVec.add_assoc, ← BitVec.ofNat_add],
      by unfold pMark; exact (bv_add_sub hv).symm,
      by unfold pPhases; exact (bv_add_sub hmk).symm,
      by unfold pPhasesTarget; exact (bv_add_sub hmk).symm,
      by unfold pPhasesBest; exact (bv_add_sub hmk).symm,
      by unfold pLevel; exact (bv_add_sub hmk).symm,
      by unfold pReason; exact (bv_add_sub hu).symm,
      by unfold pTrail; exact (bv_add_sub hu).symm,
      by unfold pTrailPos; exact (bv_add_sub hu).symm,
      by unfold pTmp; exact (bv_add_sub hu).symm,
      by unfold pHeap; exact (bv_add_sub hu).symm,
      by unfold pPos; exact (bv_add_sub hu).symm,
      by unfold pMinClr; exact (bv_add_sub hu).symm,
      by unfold pShrinkStk; exact (bv_add_sub hu).symm,
      by unfold pQPrev; exact (bv_add_sub hu).symm,
      by unfold pQNext; exact (bv_add_sub hu).symm,
      by unfold pQStamp; exact (bv_add_sub hu).symm,
      by unfold pWvec; exact (bv_add_sub hu).symm,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  rw [← hsum]
  refine regionSeq_to_region c.hdr rs hcon (by omega) m ?_
  unfold pad padMarks padU32A padU32B at hm
  simp only [rs, regionSeq]
  framecalc [-LeanQbe.T.FC.region_open]

end PlainCfg

/-! ## 3. `PlainHeur`, `PlainState`, `LengthsOk`, and `hdrTailWords` -/

/-- Non-soundness heuristic scalars and arrays separated from `PlainState` core soundness
obligations (`heap`, `pos`, `score`, `phases*`, `wsort`, `shrink_stk`, `red_refs`, `glue_used`,
VMTF queue, mode switching, rephasing, restart EMAs/Luby, `delayed`). -/
structure PlainHeur where
  heap_len : Nat
  scinc : BitVec 64
  rel_period : BitVec 64
  rel_limit : BitVec 64
  rel_wait : BitVec 64
  rel_u : BitVec 64
  rel_v : BitVec 64
  rel_trigger : BitVec 64
  conflicts : BitVec 64
  learned_lits : BitVec 64
  min_removed : BitVec 64
  delayed_len : Nat
  stable : BitVec 64
  switched : BitVec 64
  mode_count : BitVec 64
  mode_confl_lim : BitVec 64
  mode_tick_lim : BitVec 64
  mode_saved_ticks : BitVec 64
  search_ticks : BitVec 64
  q_first : BitVec 64
  q_last : BitVec 64
  q_search_idx : BitVec 64
  q_search_stamp : BitVec 64
  q_cur_stamp : BitVec 64
  target_assigned : BitVec 64
  best_assigned : BitVec 64
  rephase_limit : BitVec 64
  rephased : BitVec 64
  reduce_limit : BitVec 64
  reductions : BitVec 64
  tier1 : BitVec 64
  tier2 : BitVec 64
  restarts : BitVec 64
  restart_limit : BitVec 64
  ema_fast_biased : BitVec 64
  ema_fast_exp : BitVec 64
  ema_slow_biased : BitVec 64
  ema_slow_exp : BitVec 64
  heap : List (BitVec 32)
  pos : List (BitVec 32)
  score : List (BitVec 64)
  phases : List (BitVec 8)
  phases_target : List (BitVec 8)
  phases_best : List (BitVec 8)
  wsort : List (BitVec 32)
  shrink_stk : List (BitVec 32)
  red_refs : List (BitVec 32)
  glue_used : List (BitVec 32)
  q_prev : List (BitVec 32)
  q_next : List (BitVec 32)
  q_stamp : List (BitVec 32)
  delayed : List (BitVec 32)

structure PlainHeur.LengthsOk (c : PlainCfg) (h : PlainHeur) : Prop where
  heap_len_arr : h.heap.length = c.mv
  pos_len : h.pos.length = c.mv
  score_len : h.score.length = c.mv
  phases_len : h.phases.length = c.mv
  phases_target_len : h.phases_target.length = c.mv
  phases_best_len : h.phases_best.length = c.mv
  wsort_len : h.wsort.length = 2 * c.mv
  shrink_stk_len : h.shrink_stk.length = c.mv
  red_refs_len : h.red_refs.length = c.red_cap
  glue_used_len : h.glue_used.length = 64
  q_prev_len : h.q_prev.length = c.mv
  q_next_len : h.q_next.length = c.mv
  q_stamp_len : h.q_stamp.length = c.mv
  delayed_len_arr : h.delayed.length = 3 * c.delayed_cap

/-- Soundness-relevant C0 solver state for `D-Plain`. -/
structure PlainState where
  d_cur : BitVec 64
  d_val : BitVec 64
  arena_len : Nat
  wlen : Nat
  wusable : BitVec 64
  arena_garbage : BitVec 64
  first_reducible : BitVec 64
  num_irred : BitVec 64
  num_redundant : BitVec 64
  num_binary : BitVec 64
  unflushed : BitVec 64
  probing : BitVec 64
  trail_end : Nat
  propagated : Nat
  cur_level : Nat
  fuel : BitVec 64
  confl_ref : BitVec 64
  confl_type : BitVec 64
  confl_lit0 : BitVec 64
  confl_lit1 : BitVec 64
  tmp_cnt : Nat
  tmp_len : Nat
  min_clr_len : Nat
  min_clr_full : BitVec 64
  oom : BitVec 64
  vals : List (BitVec 8)
  mrk : List (BitVec 8)
  lvl : List (BitVec 32)
  rsns : List (BitVec 32)
  trl : List (BitVec 32)
  trail_pos : List (BitVec 32)
  tmp : List (BitVec 32)
  wvec : List (BitVec 32)
  arena : List (BitVec 32)
  wstk : List (BitVec 32)
  min_stk : List (BitVec 32)
  min_clr : List (BitVec 32)
  heur : PlainHeur

structure PlainState.LengthsOk (c : PlainCfg) (s : PlainState) : Prop where
  vals_len : s.vals.length = 2 * c.mv
  mrk_len : s.mrk.length = c.mv
  lvl_len : s.lvl.length = c.mv
  rsns_len : s.rsns.length = c.mv
  trl_len : s.trl.length = c.mv
  trail_pos_len : s.trail_pos.length = c.mv
  tmp_len_arr : s.tmp.length = c.mv
  wvec_len : s.wvec.length = 4 * c.mv
  arena_len_arr : s.arena.length = c.arena_cap
  wstk_len_arr : s.wstk.length = c.wcap
  min_stk_len : s.min_stk.length = 2 * c.minDepth
  min_clr_len_arr : s.min_clr.length = c.mv
  arena_len_le : s.arena_len ≤ c.arena_cap
  wlen_le : s.wlen ≤ c.wcap
  trail_end_le : s.trail_end ≤ c.mv
  propagated_le : s.propagated ≤ s.trail_end
  tmp_len_le : s.tmp_len ≤ c.mv
  min_clr_len_le : s.min_clr_len ≤ c.mv
  heur_ok : s.heur.LengthsOk c

/-- The 92 trailing `u64` words of `PlainHdr` starting at offset `c.hdr + 32`. -/
def hdrTailWords (c : PlainCfg) (s : PlainState) : List (BitVec 64) :=
  [ BitVec.ofNat 64 c.arena_cap, BitVec.ofNat 64 c.wcap
  , BitVec.ofNat 64 s.arena_len, BitVec.ofNat 64 s.wlen
  , c.pVals, c.pMark, c.pLevel, c.pReason, c.pTrail, c.pWvec
  , c.pArena, c.pWstk, c.pDelayed, c.pTmp
  , BitVec.ofNat 64 s.trail_end, BitVec.ofNat 64 s.propagated
  , BitVec.ofNat 64 s.cur_level, s.fuel, s.confl_ref
  , BitVec.ofNat 64 s.tmp_cnt, BitVec.ofNat 64 s.tmp_len
  , c.pHeap, c.pPos, c.pScore, c.pPhases, c.pMinStk, c.pMinClr
  , BitVec.ofNat 64 s.heur.heap_len, s.heur.scinc, BitVec.ofNat 64 c.minDepth
  , BitVec.ofNat 64 s.min_clr_len, s.min_clr_full
  , s.heur.rel_period, s.heur.rel_limit, s.heur.rel_wait, s.heur.rel_u
  , s.heur.rel_v, s.heur.rel_trigger
  , s.heur.conflicts, s.heur.learned_lits, s.heur.min_removed
  , c.pTrailPos, c.pQPrev, c.pQNext, c.pQStamp
  , c.pPhasesTarget, c.pPhasesBest, c.pWsort, c.pShrinkStk, c.pRedRefs, c.pGlueUsed
  , BitVec.ofNat 64 c.red_cap, BitVec.ofNat 64 c.delayed_cap
  , BitVec.ofNat 64 s.heur.delayed_len, s.wusable, s.arena_garbage, s.first_reducible
  , s.num_irred, s.num_redundant, s.num_binary, s.unflushed, s.probing
  , s.confl_type, s.confl_lit0, s.confl_lit1
  , s.heur.stable, s.heur.switched, s.heur.mode_count
  , s.heur.mode_confl_lim, s.heur.mode_tick_lim, s.heur.mode_saved_ticks
  , s.heur.search_ticks
  , s.heur.q_first, s.heur.q_last, s.heur.q_search_idx, s.heur.q_search_stamp
  , s.heur.q_cur_stamp, s.heur.target_assigned, s.heur.best_assigned
  , s.heur.rephase_limit, s.heur.rephased, s.heur.reduce_limit, s.heur.reductions
  , s.heur.tier1, s.heur.tier2, s.heur.restarts, s.heur.restart_limit
  , s.heur.ema_fast_biased, s.heur.ema_fast_exp
  , s.heur.ema_slow_biased, s.heur.ema_slow_exp
  , s.oom ]

@[simp] theorem hdrTailWords_length (c : PlainCfg) (s : PlainState) :
    (hdrTailWords c s).length = 92 := rfl

/-! ## 4. Memory footprints, collapse, and `check_model` bridge -/

def PlainCoreArrays (c : PlainCfg) (s : PlainState) : Mem 64 → Prop :=
  array (t := i8) c.pVals s.vals ⋆ array (t := i8) c.pMark s.mrk ⋆
  array (t := i32) c.pLevel s.lvl ⋆ array (t := i32) c.pReason s.rsns ⋆
  array (t := i32) c.pTrail s.trl ⋆ array (t := i32) c.pTrailPos s.trail_pos ⋆
  array (t := i32) c.pTmp s.tmp ⋆ array (t := i32) c.pWvec s.wvec ⋆
  array (t := i32) c.pArena s.arena ⋆ array (t := i32) c.pWstk s.wstk ⋆
  array (t := i32) c.pMinStk s.min_stk ⋆ array (t := i32) c.pMinClr s.min_clr

def PlainHeurArrays (c : PlainCfg) (h : PlainHeur) : Mem 64 → Prop :=
  array (t := i32) c.pHeap h.heap ⋆ array (t := i32) c.pPos h.pos ⋆
  array64 c.pScore h.score ⋆ array (t := i8) c.pPhases h.phases ⋆
  array (t := i8) c.pPhasesTarget h.phases_target ⋆
  array (t := i8) c.pPhasesBest h.phases_best ⋆
  array (t := i32) c.pWsort h.wsort ⋆ array (t := i32) c.pShrinkStk h.shrink_stk ⋆
  array (t := i32) c.pRedRefs h.red_refs ⋆ array (t := i32) c.pGlueUsed h.glue_used ⋆
  array (t := i32) c.pQPrev h.q_prev ⋆ array (t := i32) c.pQNext h.q_next ⋆
  array (t := i32) c.pQStamp h.q_stamp ⋆ array (t := i32) c.pDelayed h.delayed

def PlainMem (c : PlainCfg) (s : PlainState) : Mem 64 → Prop :=
  dimacsState c.hdr (BitVec.ofNat 64 c.mv) (BitVec.ofNat 64 c.nc) s.d_cur s.d_val ⋆
  array64 (c.hdr + 32) (hdrTailWords c s) ⋆ PlainCoreArrays c s ⋆ PlainHeurArrays c s.heur ⋆ c.pad

def PlainArenaInv (c : PlainCfg) (s : PlainState) (m : Mem 64) : Prop :=
  s.LengthsOk c ∧ PlainMem c s m

def PlainRest (c : PlainCfg) (s : PlainState) : Mem 64 → Prop :=
  array64 (c.hdr + 32) (hdrTailWords c s) ⋆ PlainCoreArrays c s ⋆ PlainHeurArrays c s.heur ⋆ c.pad

theorem plainMem_eq_dimacs_sep (c : PlainCfg) (s : PlainState) :
    PlainMem c s =
      (dimacsState c.hdr (BitVec.ofNat 64 c.mv) (BitVec.ofNat 64 c.nc) s.d_cur s.d_val ⋆
        PlainRest c s) := by
  unfold PlainMem PlainRest; ac_rfl

theorem plainRest_d_irrel (c : PlainCfg) (s : PlainState) (cur' val' : BitVec 64) :
    PlainRest c { s with d_cur := cur', d_val := val' } = PlainRest c s := rfl

/-- Non-`vals` remainder of `PlainMem` for `kissat_check_model` framing. -/
def PlainCheckRest (c : PlainCfg) (s : PlainState) : Mem 64 → Prop :=
  array64 (c.hdr + 32) (hdrTailWords c s) ⋆
  array (t := i8) c.pMark s.mrk ⋆ array (t := i32) c.pLevel s.lvl ⋆
  array (t := i32) c.pReason s.rsns ⋆ array (t := i32) c.pTrail s.trl ⋆
  array (t := i32) c.pTrailPos s.trail_pos ⋆ array (t := i32) c.pTmp s.tmp ⋆
  array (t := i32) c.pWvec s.wvec ⋆ array (t := i32) c.pArena s.arena ⋆
  array (t := i32) c.pWstk s.wstk ⋆ array (t := i32) c.pMinStk s.min_stk ⋆
  array (t := i32) c.pMinClr s.min_clr ⋆ PlainHeurArrays c s.heur ⋆ c.pad

theorem plainMem_to_checkModel {c : PlainCfg} {s : PlainState}
    {cnf_ptr : BitVec 64} {cnfBytes : List UInt8} {R : Mem 64 → Prop} {m : Mem 64}
    (hlen : s.LengthsOk c) (hm : (bytes cnf_ptr cnfBytes ⋆ PlainMem c s ⋆ R) m) :
    (bytes cnf_ptr cnfBytes ⋆
      dimacsState c.hdr (BitVec.ofNat 64 c.mv) (BitVec.ofNat 64 c.nc) s.d_cur s.d_val ⋆
      bytes c.pVals (s.vals.map UInt8.ofBitVec) ⋆
      (PlainCheckRest c s ⋆ R)) m := by
  have hmv := c.hmv; unfold dimacsBound at hmv
  have := hlen.vals_len
  unfold PlainMem PlainCoreArrays at hm; unfold PlainCheckRest
  rw [← bytesOf_i8_eq_map]
  framecalc [→ FC.array_i8_to_bytes]

private inductive SlabAtom where
  | reg (a : BitVec 64) (n : Nat)
  | dimacs (a mv nc cur val : BitVec 64)
  | arr8 (a : BitVec 64) (xs : List (BitVec 8))
  | arr32 (a : BitVec 64) (xs : List (BitVec 32))
  | arr64 (a : BitVec 64) (xs : List (BitVec 64))

private def SlabAtom.toPred : SlabAtom → Mem 64 → Prop
  | .reg a n => region a n
  | .dimacs a mv nc cur val => dimacsState a mv nc cur val
  | .arr8 a xs => array (t := i8) a xs
  | .arr32 a xs => array (t := i32) a xs
  | .arr64 a xs => array64 a xs

private def SlabAtom.toReg : SlabAtom → BitVec 64 × Nat
  | .reg a n => (a, n)
  | .dimacs a _ _ _ _ => (a, 32)
  | .arr8 a xs => (a, xs.length)
  | .arr32 a xs => (a, 4 * xs.length)
  | .arr64 a xs => (a, 8 * xs.length)

private def SlabAtom.ok : SlabAtom → Prop
  | .reg _ _ | .dimacs _ _ _ _ _ => True
  | .arr8 _ xs => xs.length ≤ 2 ^ 64
  | .arr32 _ xs => 4 * xs.length ≤ 2 ^ 64
  | .arr64 _ xs => 8 * xs.length ≤ 2 ^ 64

private theorem SlabAtom.to_region : ∀ (s : SlabAtom), s.ok →
    ∀ m, s.toPred m → region s.toReg.1 s.toReg.2 m
  | .reg _ _, _, _, h => h
  | .dimacs _ _ _ _ _, _, _, h => dimacsState_to_region h
  | .arr8 a xs, hok, _, h => by
    simpa [toPred, toReg, Ty.bytes, Ty.size, i8] using
      array_to_region (t := i8) (a := a) (xs := xs)
        (by simpa [ok, Ty.bytes, Ty.size, i8] using hok) h
  | .arr32 a xs, hok, _, h => by
    simpa [toPred, toReg, Ty.bytes, Ty.size, i32] using
      array_to_region (t := i32) (a := a) (xs := xs)
        (by simpa [ok, Ty.bytes, Ty.size, i32] using hok) h
  | .arr64 a xs, hok, _, h => by
    simpa [toPred, toReg, Ty.bytes, Ty.size, i64] using
      array_to_region (t := i64) (a := a) (xs := xs)
        (by simpa [ok, Ty.bytes, Ty.size, i64] using hok) (by rwa [← array64_eq_array])

private def slabSeq : List SlabAtom → Mem 64 → Prop
  | [] => emp
  | s :: ss => s.toPred ⋆ slabSeq ss

private def slabAllOk : List SlabAtom → Prop
  | [] => True
  | s :: ss => s.ok ∧ slabAllOk ss

private theorem slabSeq_to_regionSeq : ∀ (cs : List SlabAtom),
    slabAllOk cs → ∀ m, slabSeq cs m → PlainCfg.regionSeq (cs.map SlabAtom.toReg) m
  | [], _, _, h => h
  | s :: cs, ⟨hs, hcs⟩, m, h =>
    sep_mono2 (fun _ => s.to_region hs _) (fun _ => slabSeq_to_regionSeq cs hcs _) m h

private theorem fc_array_i8_to_region (a : BitVec 64)
    (xs : List (BitVec 8)) (hk : xs.length ≤ 2 ^ 64) (m : Mem 64)
    (h : array (t := i8) a xs m) : region a xs.length m :=
  SlabAtom.to_region (.arr8 a xs) hk m h

private theorem plainCheckMem_to_region {c : PlainCfg} {s : PlainState}
    {mv' nc' cur' val' : BitVec 64} {m : Mem 64} (hlen : s.LengthsOk c)
    (hm : (dimacsState c.hdr mv' nc' cur' val' ⋆
      region c.pVals (2 * c.mv) ⋆ PlainCheckRest c s) m) : region c.hdr c.avail m := by
  have hmv := c.hmv; have har := c.harena; have hw := c.hwcap
  have hdl := c.hdel; have hrd := c.hred
  have hmd : c.minDepth ≤ 1000 := plainMinDepthOf_le c.mv
  unfold dimacsBound at hmv har hw hdl hrd
  have hl0 := hdrTailWords_length c s
  have hok := hlen.heur_ok
  have b0 : 8 * 92 ≤ 2 ^ 64 := by decide
  have b1 : c.mv ≤ 2 ^ 64 := by omega
  have b4 : 4 * c.mv ≤ 2 ^ 64 := by omega
  have b8 : 8 * c.mv ≤ 2 ^ 64 := by omega
  have b16 : 4 * (4 * c.mv) ≤ 2 ^ 64 := by omega
  have b24 : 4 * (2 * c.mv) ≤ 2 ^ 64 := by omega
  have bmd : 4 * (2 * c.minDepth) ≤ 2 ^ 64 := by omega
  have bgu : 4 * 64 ≤ 2 ^ 64 := by decide
  have bar : 4 * c.arena_cap ≤ 2 ^ 64 := by omega
  have bw : 4 * c.wcap ≤ 2 ^ 64 := by omega
  have bdl : 4 * (3 * c.delayed_cap) ≤ 2 ^ 64 := by omega
  have brd : 4 * c.red_cap ≤ 2 ^ 64 := by omega
  let cs : List SlabAtom :=
    [ .dimacs c.hdr mv' nc' cur' val', .arr64 (c.hdr + 32) (hdrTailWords c s),
      .reg c.pVals (2 * c.mv), .arr8 c.pMark s.mrk, .arr8 c.pPhases s.heur.phases,
      .arr8 c.pPhasesTarget s.heur.phases_target, .arr8 c.pPhasesBest s.heur.phases_best,
      .arr32 c.pLevel s.lvl, .arr32 c.pReason s.rsns, .arr32 c.pTrail s.trl,
      .arr32 c.pTrailPos s.trail_pos, .arr32 c.pTmp s.tmp, .arr32 c.pHeap s.heur.heap,
      .arr32 c.pPos s.heur.pos, .arr32 c.pMinClr s.min_clr, .arr32 c.pShrinkStk s.heur.shrink_stk,
      .arr32 c.pQPrev s.heur.q_prev, .arr32 c.pQNext s.heur.q_next,
      .arr32 c.pQStamp s.heur.q_stamp, .arr32 c.pWvec s.wvec, .arr32 c.pWsort s.heur.wsort,
      .arr64 c.pScore s.heur.score, .arr32 c.pMinStk s.min_stk,
      .arr32 c.pGlueUsed s.heur.glue_used, .arr32 c.pArena s.arena, .arr32 c.pWstk s.wstk,
      .arr32 c.pDelayed s.heur.delayed, .arr32 c.pRedRefs s.heur.red_refs ]
  have hcs_ok : slabAllOk cs := by
    simp only [cs, slabAllOk, SlabAtom.ok, hl0, hlen.mrk_len, hlen.lvl_len, hlen.rsns_len,
      hlen.trl_len, hlen.trail_pos_len, hlen.tmp_len_arr, hlen.wvec_len, hlen.arena_len_arr,
      hlen.wstk_len_arr, hlen.min_stk_len, hlen.min_clr_len_arr, hok.heap_len_arr, hok.pos_len,
      hok.score_len, hok.phases_len, hok.phases_target_len, hok.phases_best_len, hok.wsort_len,
      hok.shrink_stk_len, hok.red_refs_len, hok.glue_used_len, hok.q_prev_len, hok.q_next_len,
      hok.q_stamp_len, hok.delayed_len_arr, true_and, and_true]
    exact ⟨b0, b1, b1, b1, b1, b4, b4, b4, b4, b4, b4, b4, b4, b4, b4, b4, b4,
      b16, b24, b8, bmd, bgu, bar, bw, bdl, brd⟩
  have hs : (slabSeq cs ⋆ c.pad) m := by
    unfold PlainCheckRest PlainHeurArrays at hm
    simp only [cs, slabSeq, SlabAtom.toPred]
    framecalc using hm
  have hr : (PlainCfg.regionSeq (cs.map SlabAtom.toReg) ⋆ c.pad) m :=
    sep_mono (fun _ => slabSeq_to_regionSeq cs hcs_ok _) hs
  refine c.regions_to_avail ?_
  simp only [cs, List.map_cons, List.map_nil, SlabAtom.toReg, PlainCfg.regionSeq,
    hl0, hlen.mrk_len, hlen.lvl_len, hlen.rsns_len, hlen.trl_len, hlen.trail_pos_len,
    hlen.tmp_len_arr, hlen.wvec_len, hlen.arena_len_arr, hlen.wstk_len_arr, hlen.min_stk_len,
    hlen.min_clr_len_arr, hok.heap_len_arr, hok.pos_len, hok.score_len, hok.phases_len,
    hok.phases_target_len, hok.phases_best_len, hok.wsort_len, hok.shrink_stk_len,
    hok.red_refs_len, hok.glue_used_len, hok.q_prev_len, hok.q_next_len, hok.q_stamp_len,
    hok.delayed_len_arr] at hr
  have h736 : 8 * 92 = 736 := rfl
  have h16 : 4 * (4 * c.mv) = 16 * c.mv := by omega
  have h8 : 4 * (2 * c.mv) = 8 * c.mv := by omega
  have hms : 4 * (2 * c.minDepth) = 8 * c.minDepth := by omega
  have hdl' : 4 * (3 * c.delayed_cap) = 12 * c.delayed_cap := by omega
  rw [h736, h16, h8, hms, hdl'] at hr
  clear hm hs; framecalc [-FC.region_open]

theorem plainMem_anyDimacs_to_region {c : PlainCfg} {s : PlainState}
    {mv' nc' cur' val' : BitVec 64} {m : Mem 64} (hlen : s.LengthsOk c)
    (hm : (dimacsState c.hdr mv' nc' cur' val' ⋆
      array64 (c.hdr + 32) (hdrTailWords c s) ⋆
      PlainCoreArrays c s ⋆ PlainHeurArrays c s.heur ⋆ c.pad) m) : region c.hdr c.avail m := by
  have hmv := c.hmv; unfold dimacsBound at hmv
  have := hlen.vals_len
  refine @plainCheckMem_to_region c s mv' nc' cur' val' m hlen ?_
  unfold PlainCoreArrays at hm; unfold PlainCheckRest
  framecalc [→ fc_array_i8_to_region, -FC.region_open]

theorem PlainArenaInv.to_region {c : PlainCfg} {s : PlainState} {m : Mem 64}
    (h : PlainArenaInv c s m) : region c.hdr c.avail m :=
  plainMem_anyDimacs_to_region h.1 h.2

theorem checkModel_post_to_region {c : PlainCfg} {s : PlainState}
    {mv' nc' cur' val' : BitVec 64} {cnf_ptr : BitVec 64} {cnfBytes : List UInt8}
    {R : Mem 64 → Prop} {m : Mem 64} (hlen : s.LengthsOk c)
    (hm : (bytes cnf_ptr cnfBytes ⋆ dimacsState c.hdr mv' nc' cur' val' ⋆
      bytes c.pVals (s.vals.map UInt8.ofBitVec) ⋆ (PlainCheckRest c s ⋆ R)) m) :
    (bytes cnf_ptr cnfBytes ⋆ region c.hdr c.avail ⋆ R) m := by
  have := hlen.vals_len
  have hm' : ((bytes cnf_ptr cnfBytes ⋆ R) ⋆
      (dimacsState c.hdr mv' nc' cur' val' ⋆
        region c.pVals (2 * c.mv) ⋆ PlainCheckRest c s)) m := by
    framecalc [-FC.region_open]
  exact sep_ac (sep_mono_r (fun _ => plainCheckMem_to_region hlen) hm')

/-! ## 5. Direct `PlainMem` accessors (`KissatDimacs` + header words `0..40`) -/

section PlainAccess1
variable {c : PlainCfg} {s : PlainState} {R : Mem 64 → Prop} {m : Mem 64}

private theorem focus_dimacs (hm : (PlainMem c s ⋆ R) m) :
    (dimacsState c.hdr (BitVec.ofNat 64 c.mv) (BitVec.ofNat 64 c.nc) s.d_cur s.d_val ⋆
      (PlainRest c s ⋆ R)) m := by
  rw [plainMem_eq_dimacs_sep, sep_assoc] at hm; exact hm

private theorem unfocus_dimacs {cur' val' : BitVec 64} {m' : Mem 64}
    (hm : (dimacsState c.hdr (BitVec.ofNat 64 c.mv) (BitVec.ofNat 64 c.nc) cur' val' ⋆
      (PlainRest c s ⋆ R)) m') :
    (PlainMem c { s with d_cur := cur', d_val := val' } ⋆ R) m' := by
  rw [plainMem_eq_dimacs_sep, plainRest_d_irrel, sep_assoc]; exact hm

theorem plainHdrTailGet (i : Nat) (hi : i < 92) (hm : (PlainMem c s ⋆ R) m) :
    loadVal m i64 (c.hdr + BitVec.ofNat 64 (32 + 8 * i)) =
      some ((hdrTailWords c s)[i]'(by simpa using hi)) := by
  have h1 : (array64 (c.hdr + 32) (hdrTailWords c s) ⋆
      (dimacsState c.hdr (BitVec.ofNat 64 c.mv) (BitVec.ofNat 64 c.nc) s.d_cur s.d_val ⋆
        PlainCoreArrays c s ⋆ PlainHeurArrays c s.heur ⋆ c.pad ⋆ R)) m := by
    unfold PlainMem at hm; exact sep_ac hm
  have hload := loadVal_array64 (i := i) (by simpa using hi) h1
  rwa [show c.hdr + (32 : BitVec 64) + BitVec.ofNat 64 (8 * i) =
    c.hdr + BitVec.ofNat 64 (32 + 8 * i) from ptr_add_ofNat c.hdr 32 (8 * i)] at hload

theorem plainHdrTailPut (i : Nat) (hi : i < 92) (v : BitVec 64) (s' : PlainState)
    (hm : (PlainMem c s ⋆ R) m)
    (heq : hdrTailWords c s' = (hdrTailWords c s).set i v)
    (hd1 : s'.d_cur = s.d_cur) (hd2 : s'.d_val = s.d_val)
    (hca : PlainCoreArrays c s' = PlainCoreArrays c s)
    (hha : PlainHeurArrays c s'.heur = PlainHeurArrays c s.heur) :
    storeOk m i64 (c.hdr + BitVec.ofNat 64 (32 + 8 * i)) ∧
      (PlainMem c s' ⋆ R) (storeMem m i64 (c.hdr + BitVec.ofNat 64 (32 + 8 * i)) v) := by
  have h1 : (array64 (c.hdr + 32) (hdrTailWords c s) ⋆
      (dimacsState c.hdr (BitVec.ofNat 64 c.mv) (BitVec.ofNat 64 c.nc) s.d_cur s.d_val ⋆
        PlainCoreArrays c s ⋆ PlainHeurArrays c s.heur ⋆ c.pad ⋆ R)) m := by
    unfold PlainMem at hm; exact sep_ac hm
  obtain ⟨hok, hst⟩ := store_array64 (i := i) v (by simpa using hi) h1
  rw [show c.hdr + (32 : BitVec 64) + BitVec.ofNat 64 (8 * i) =
    c.hdr + BitVec.ofNat 64 (32 + 8 * i) from ptr_add_ofNat c.hdr 32 (8 * i)] at hok hst
  refine ⟨hok, ?_⟩
  rw [← heq] at hst; unfold PlainMem; rw [hd1, hd2, hca, hha]; exact sep_ac hst

@[c0_load] theorem load_arena_mv (hm : (PlainMem c s ⋆ R) m) :
    loadVal m i64 c.hdr = some (BitVec.ofNat 64 c.mv) := load_dimacs_mv (focus_dimacs hm)
@[c0_load] theorem load_arena_nc (hm : (PlainMem c s ⋆ R) m) :
    loadVal m i64 (c.hdr + 8) = some (BitVec.ofNat 64 c.nc) := load_dimacs_nc (focus_dimacs hm)
@[c0_load] theorem load_arena_cur (hm : (PlainMem c s ⋆ R) m) :
    loadVal m i64 (c.hdr + 16) = some s.d_cur := load_dimacs_cur (focus_dimacs hm)
@[c0_load] theorem load_arena_val (hm : (PlainMem c s ⋆ R) m) :
    loadVal m i64 (c.hdr + 24) = some s.d_val := load_dimacs_val (focus_dimacs hm)

@[c0_store] theorem store_arena_cur (v : BitVec 64) (hm : (PlainMem c s ⋆ R) m) :
    storeOk m i64 (c.hdr + 16) ∧
      (PlainMem c { s with d_cur := v } ⋆ R) (storeMem m i64 (c.hdr + 16) v) := by
  obtain ⟨hok, hst⟩ := store_dimacs_cur v (focus_dimacs hm)
  exact ⟨hok, unfocus_dimacs hst⟩

@[c0_load] theorem load_arena_cap (hm : (PlainMem c s ⋆ R) m) :
    loadVal m i64 (c.hdr + 32) = some (BitVec.ofNat 64 c.arena_cap) :=
  plainHdrTailGet 0 (by decide) hm
@[c0_load] theorem load_arena_wcap (hm : (PlainMem c s ⋆ R) m) :
    loadVal m i64 (c.hdr + 40) = some (BitVec.ofNat 64 c.wcap) :=
  plainHdrTailGet 1 (by decide) hm
@[c0_load] theorem load_arena_len (hm : (PlainMem c s ⋆ R) m) :
    loadVal m i64 (c.hdr + 48) = some (BitVec.ofNat 64 s.arena_len) :=
  plainHdrTailGet 2 (by decide) hm
@[c0_load] theorem load_arena_wlen (hm : (PlainMem c s ⋆ R) m) :
    loadVal m i64 (c.hdr + 56) = some (BitVec.ofNat 64 s.wlen) :=
  plainHdrTailGet 3 (by decide) hm
@[c0_load] theorem load_arena_values (hm : (PlainMem c s ⋆ R) m) :
    loadVal m i64 (c.hdr + 64) = some c.pVals := plainHdrTailGet 4 (by decide) hm
@[c0_load] theorem load_arena_mark (hm : (PlainMem c s ⋆ R) m) :
    loadVal m i64 (c.hdr + 72) = some c.pMark := plainHdrTailGet 5 (by decide) hm
@[c0_load] theorem load_arena_level (hm : (PlainMem c s ⋆ R) m) :
    loadVal m i64 (c.hdr + 80) = some c.pLevel := plainHdrTailGet 6 (by decide) hm
@[c0_load] theorem load_arena_reason (hm : (PlainMem c s ⋆ R) m) :
    loadVal m i64 (c.hdr + 88) = some c.pReason := plainHdrTailGet 7 (by decide) hm
@[c0_load] theorem load_arena_trail (hm : (PlainMem c s ⋆ R) m) :
    loadVal m i64 (c.hdr + 96) = some c.pTrail := plainHdrTailGet 8 (by decide) hm
@[c0_load] theorem load_arena_watch_vec (hm : (PlainMem c s ⋆ R) m) :
    loadVal m i64 (c.hdr + 104) = some c.pWvec := plainHdrTailGet 9 (by decide) hm
@[c0_load] theorem load_arena_arena_ptr (hm : (PlainMem c s ⋆ R) m) :
    loadVal m i64 (c.hdr + 112) = some c.pArena := plainHdrTailGet 10 (by decide) hm
@[c0_load] theorem load_arena_watch_stk (hm : (PlainMem c s ⋆ R) m) :
    loadVal m i64 (c.hdr + 120) = some c.pWstk := plainHdrTailGet 11 (by decide) hm
@[c0_load] theorem load_arena_delayed (hm : (PlainMem c s ⋆ R) m) :
    loadVal m i64 (c.hdr + 128) = some c.pDelayed := plainHdrTailGet 12 (by decide) hm
@[c0_load] theorem load_arena_tmp_lits (hm : (PlainMem c s ⋆ R) m) :
    loadVal m i64 (c.hdr + 136) = some c.pTmp := plainHdrTailGet 13 (by decide) hm
@[c0_load] theorem load_arena_trail_end (hm : (PlainMem c s ⋆ R) m) :
    loadVal m i64 (c.hdr + 144) = some (BitVec.ofNat 64 s.trail_end) :=
  plainHdrTailGet 14 (by decide) hm
@[c0_load] theorem load_arena_propagated (hm : (PlainMem c s ⋆ R) m) :
    loadVal m i64 (c.hdr + 152) = some (BitVec.ofNat 64 s.propagated) :=
  plainHdrTailGet 15 (by decide) hm
@[c0_load] theorem load_arena_cur_level (hm : (PlainMem c s ⋆ R) m) :
    loadVal m i64 (c.hdr + 160) = some (BitVec.ofNat 64 s.cur_level) :=
  plainHdrTailGet 16 (by decide) hm
@[c0_load] theorem load_arena_fuel (hm : (PlainMem c s ⋆ R) m) :
    loadVal m i64 (c.hdr + 168) = some s.fuel := plainHdrTailGet 17 (by decide) hm
@[c0_load] theorem load_arena_confl_ref (hm : (PlainMem c s ⋆ R) m) :
    loadVal m i64 (c.hdr + 176) = some s.confl_ref := plainHdrTailGet 18 (by decide) hm
@[c0_load] theorem load_arena_tmp_cnt (hm : (PlainMem c s ⋆ R) m) :
    loadVal m i64 (c.hdr + 184) = some (BitVec.ofNat 64 s.tmp_cnt) :=
  plainHdrTailGet 19 (by decide) hm
@[c0_load] theorem load_arena_tmp_len (hm : (PlainMem c s ⋆ R) m) :
    loadVal m i64 (c.hdr + 192) = some (BitVec.ofNat 64 s.tmp_len) :=
  plainHdrTailGet 20 (by decide) hm
@[c0_load] theorem load_arena_heap_ptr (hm : (PlainMem c s ⋆ R) m) :
    loadVal m i64 (c.hdr + 200) = some c.pHeap := plainHdrTailGet 21 (by decide) hm
@[c0_load] theorem load_arena_pos_ptr (hm : (PlainMem c s ⋆ R) m) :
    loadVal m i64 (c.hdr + 208) = some c.pPos := plainHdrTailGet 22 (by decide) hm
@[c0_load] theorem load_arena_score_ptr (hm : (PlainMem c s ⋆ R) m) :
    loadVal m i64 (c.hdr + 216) = some c.pScore := plainHdrTailGet 23 (by decide) hm
@[c0_load] theorem load_arena_phases_ptr (hm : (PlainMem c s ⋆ R) m) :
    loadVal m i64 (c.hdr + 224) = some c.pPhases := plainHdrTailGet 24 (by decide) hm
@[c0_load] theorem load_arena_min_stk_ptr (hm : (PlainMem c s ⋆ R) m) :
    loadVal m i64 (c.hdr + 232) = some c.pMinStk := plainHdrTailGet 25 (by decide) hm
@[c0_load] theorem load_arena_min_clr_ptr (hm : (PlainMem c s ⋆ R) m) :
    loadVal m i64 (c.hdr + 240) = some c.pMinClr := plainHdrTailGet 26 (by decide) hm
@[c0_load] theorem load_arena_heap_len (hm : (PlainMem c s ⋆ R) m) :
    loadVal m i64 (c.hdr + 248) = some (BitVec.ofNat 64 s.heur.heap_len) :=
  plainHdrTailGet 27 (by decide) hm
@[c0_load] theorem load_arena_scinc (hm : (PlainMem c s ⋆ R) m) :
    loadVal m i64 (c.hdr + 256) = some s.heur.scinc := plainHdrTailGet 28 (by decide) hm
@[c0_load] theorem load_arena_min_depth (hm : (PlainMem c s ⋆ R) m) :
    loadVal m i64 (c.hdr + 264) = some (BitVec.ofNat 64 c.minDepth) :=
  plainHdrTailGet 29 (by decide) hm
@[c0_load] theorem load_arena_min_clr_len (hm : (PlainMem c s ⋆ R) m) :
    loadVal m i64 (c.hdr + 272) = some (BitVec.ofNat 64 s.min_clr_len) :=
  plainHdrTailGet 30 (by decide) hm
@[c0_load] theorem load_arena_min_clr_full (hm : (PlainMem c s ⋆ R) m) :
    loadVal m i64 (c.hdr + 280) = some s.min_clr_full := plainHdrTailGet 31 (by decide) hm
@[c0_load] theorem load_arena_rel_period (hm : (PlainMem c s ⋆ R) m) :
    loadVal m i64 (c.hdr + 288) = some s.heur.rel_period :=
  plainHdrTailGet 32 (by decide) hm
@[c0_load] theorem load_arena_rel_limit (hm : (PlainMem c s ⋆ R) m) :
    loadVal m i64 (c.hdr + 296) = some s.heur.rel_limit := plainHdrTailGet 33 (by decide) hm
@[c0_load] theorem load_arena_rel_wait (hm : (PlainMem c s ⋆ R) m) :
    loadVal m i64 (c.hdr + 304) = some s.heur.rel_wait := plainHdrTailGet 34 (by decide) hm
@[c0_load] theorem load_arena_rel_u (hm : (PlainMem c s ⋆ R) m) :
    loadVal m i64 (c.hdr + 312) = some s.heur.rel_u := plainHdrTailGet 35 (by decide) hm
@[c0_load] theorem load_arena_rel_v (hm : (PlainMem c s ⋆ R) m) :
    loadVal m i64 (c.hdr + 320) = some s.heur.rel_v := plainHdrTailGet 36 (by decide) hm
@[c0_load] theorem load_arena_rel_trigger (hm : (PlainMem c s ⋆ R) m) :
    loadVal m i64 (c.hdr + 328) = some s.heur.rel_trigger :=
  plainHdrTailGet 37 (by decide) hm
@[c0_load] theorem load_arena_conflicts (hm : (PlainMem c s ⋆ R) m) :
    loadVal m i64 (c.hdr + 336) = some s.heur.conflicts := plainHdrTailGet 38 (by decide) hm
@[c0_load] theorem load_arena_learned_lits (hm : (PlainMem c s ⋆ R) m) :
    loadVal m i64 (c.hdr + 344) = some s.heur.learned_lits :=
  plainHdrTailGet 39 (by decide) hm
@[c0_load] theorem load_arena_min_removed (hm : (PlainMem c s ⋆ R) m) :
    loadVal m i64 (c.hdr + 352) = some s.heur.min_removed :=
  plainHdrTailGet 40 (by decide) hm

@[c0_store] theorem store_arena_len (v : Nat) (_hv : v < 2 ^ 64) (hm : (PlainMem c s ⋆ R) m) :
    storeOk m i64 (c.hdr + 48) ∧
      (PlainMem c { s with arena_len := v } ⋆ R)
        (storeMem m i64 (c.hdr + 48) (BitVec.ofNat 64 v)) :=
  plainHdrTailPut 2 (by decide) _ _ hm rfl rfl rfl rfl rfl
@[c0_store] theorem c0_store_arena_len (v : BitVec 64) (hm : (PlainMem c s ⋆ R) m) :
    storeOk m i64 (c.hdr + 48) ∧
      (PlainMem c { s with arena_len := v.toNat } ⋆ R) (storeMem m i64 (c.hdr + 48) v) := by
  simpa [bv_ofNat_toNat_eq] using store_arena_len v.toNat v.isLt hm
@[c0_store] theorem store_arena_wlen (v : Nat) (_hv : v < 2 ^ 64) (hm : (PlainMem c s ⋆ R) m) :
    storeOk m i64 (c.hdr + 56) ∧
      (PlainMem c { s with wlen := v } ⋆ R) (storeMem m i64 (c.hdr + 56) (BitVec.ofNat 64 v)) :=
  plainHdrTailPut 3 (by decide) _ _ hm rfl rfl rfl rfl rfl
@[c0_store] theorem c0_store_arena_wlen (v : BitVec 64) (hm : (PlainMem c s ⋆ R) m) :
    storeOk m i64 (c.hdr + 56) ∧
      (PlainMem c { s with wlen := v.toNat } ⋆ R) (storeMem m i64 (c.hdr + 56) v) := by
  simpa [bv_ofNat_toNat_eq] using store_arena_wlen v.toNat v.isLt hm
@[c0_store] theorem store_arena_trail_end (v : Nat) (_hv : v < 2 ^ 64)
    (hm : (PlainMem c s ⋆ R) m) : storeOk m i64 (c.hdr + 144) ∧
      (PlainMem c { s with trail_end := v } ⋆ R)
        (storeMem m i64 (c.hdr + 144) (BitVec.ofNat 64 v)) :=
  plainHdrTailPut 14 (by decide) _ _ hm rfl rfl rfl rfl rfl
@[c0_store] theorem c0_store_arena_trail_end (v : BitVec 64) (hm : (PlainMem c s ⋆ R) m) :
    storeOk m i64 (c.hdr + 144) ∧
      (PlainMem c { s with trail_end := v.toNat } ⋆ R) (storeMem m i64 (c.hdr + 144) v) := by
  simpa [bv_ofNat_toNat_eq] using store_arena_trail_end v.toNat v.isLt hm
@[c0_store] theorem store_arena_propagated (v : Nat) (_hv : v < 2 ^ 64)
    (hm : (PlainMem c s ⋆ R) m) : storeOk m i64 (c.hdr + 152) ∧
      (PlainMem c { s with propagated := v } ⋆ R)
        (storeMem m i64 (c.hdr + 152) (BitVec.ofNat 64 v)) :=
  plainHdrTailPut 15 (by decide) _ _ hm rfl rfl rfl rfl rfl
@[c0_store] theorem c0_store_arena_propagated (v : BitVec 64) (hm : (PlainMem c s ⋆ R) m) :
    storeOk m i64 (c.hdr + 152) ∧
      (PlainMem c { s with propagated := v.toNat } ⋆ R) (storeMem m i64 (c.hdr + 152) v) := by
  simpa [bv_ofNat_toNat_eq] using store_arena_propagated v.toNat v.isLt hm
@[c0_store] theorem store_arena_cur_level (v : Nat) (_hv : v < 2 ^ 64)
    (hm : (PlainMem c s ⋆ R) m) : storeOk m i64 (c.hdr + 160) ∧
      (PlainMem c { s with cur_level := v } ⋆ R)
        (storeMem m i64 (c.hdr + 160) (BitVec.ofNat 64 v)) :=
  plainHdrTailPut 16 (by decide) _ _ hm rfl rfl rfl rfl rfl
@[c0_store] theorem c0_store_arena_cur_level (v : BitVec 64) (hm : (PlainMem c s ⋆ R) m) :
    storeOk m i64 (c.hdr + 160) ∧
      (PlainMem c { s with cur_level := v.toNat } ⋆ R) (storeMem m i64 (c.hdr + 160) v) := by
  simpa [bv_ofNat_toNat_eq] using store_arena_cur_level v.toNat v.isLt hm
@[c0_store] theorem store_arena_fuel (v : BitVec 64) (hm : (PlainMem c s ⋆ R) m) :
    storeOk m i64 (c.hdr + 168) ∧
      (PlainMem c { s with fuel := v } ⋆ R) (storeMem m i64 (c.hdr + 168) v) :=
  plainHdrTailPut 17 (by decide) _ _ hm rfl rfl rfl rfl rfl
@[c0_store] theorem store_arena_confl_ref (v : BitVec 64) (hm : (PlainMem c s ⋆ R) m) :
    storeOk m i64 (c.hdr + 176) ∧
      (PlainMem c { s with confl_ref := v } ⋆ R) (storeMem m i64 (c.hdr + 176) v) :=
  plainHdrTailPut 18 (by decide) _ _ hm rfl rfl rfl rfl rfl
@[c0_store] theorem store_arena_tmp_cnt (v : Nat) (_hv : v < 2 ^ 64)
    (hm : (PlainMem c s ⋆ R) m) : storeOk m i64 (c.hdr + 184) ∧
      (PlainMem c { s with tmp_cnt := v } ⋆ R)
        (storeMem m i64 (c.hdr + 184) (BitVec.ofNat 64 v)) :=
  plainHdrTailPut 19 (by decide) _ _ hm rfl rfl rfl rfl rfl
@[c0_store] theorem c0_store_arena_tmp_cnt (v : BitVec 64) (hm : (PlainMem c s ⋆ R) m) :
    storeOk m i64 (c.hdr + 184) ∧
      (PlainMem c { s with tmp_cnt := v.toNat } ⋆ R) (storeMem m i64 (c.hdr + 184) v) := by
  simpa [bv_ofNat_toNat_eq] using store_arena_tmp_cnt v.toNat v.isLt hm
@[c0_store] theorem store_arena_tmp_len (v : Nat) (_hv : v < 2 ^ 64)
    (hm : (PlainMem c s ⋆ R) m) : storeOk m i64 (c.hdr + 192) ∧
      (PlainMem c { s with tmp_len := v } ⋆ R)
        (storeMem m i64 (c.hdr + 192) (BitVec.ofNat 64 v)) :=
  plainHdrTailPut 20 (by decide) _ _ hm rfl rfl rfl rfl rfl
@[c0_store] theorem c0_store_arena_tmp_len (v : BitVec 64) (hm : (PlainMem c s ⋆ R) m) :
    storeOk m i64 (c.hdr + 192) ∧
      (PlainMem c { s with tmp_len := v.toNat } ⋆ R) (storeMem m i64 (c.hdr + 192) v) := by
  simpa [bv_ofNat_toNat_eq] using store_arena_tmp_len v.toNat v.isLt hm
@[c0_store] theorem store_arena_heap_len (v : Nat) (_hv : v < 2 ^ 64)
    (hm : (PlainMem c s ⋆ R) m) : storeOk m i64 (c.hdr + 248) ∧
      (PlainMem c { s with heur := { s.heur with heap_len := v } } ⋆ R)
        (storeMem m i64 (c.hdr + 248) (BitVec.ofNat 64 v)) :=
  plainHdrTailPut 27 (by decide) _ _ hm rfl rfl rfl rfl rfl
@[c0_store] theorem c0_store_arena_heap_len (v : BitVec 64) (hm : (PlainMem c s ⋆ R) m) :
    storeOk m i64 (c.hdr + 248) ∧
      (PlainMem c { s with heur := { s.heur with heap_len := v.toNat } } ⋆ R)
        (storeMem m i64 (c.hdr + 248) v) := by
  simpa [bv_ofNat_toNat_eq] using store_arena_heap_len v.toNat v.isLt hm
@[c0_store] theorem store_arena_scinc (v : BitVec 64) (hm : (PlainMem c s ⋆ R) m) :
    storeOk m i64 (c.hdr + 256) ∧
      (PlainMem c { s with heur := { s.heur with scinc := v } } ⋆ R)
        (storeMem m i64 (c.hdr + 256) v) :=
  plainHdrTailPut 28 (by decide) _ _ hm rfl rfl rfl rfl rfl
@[c0_store] theorem store_arena_min_clr_len (v : Nat) (_hv : v < 2 ^ 64)
    (hm : (PlainMem c s ⋆ R) m) : storeOk m i64 (c.hdr + 272) ∧
      (PlainMem c { s with min_clr_len := v } ⋆ R)
        (storeMem m i64 (c.hdr + 272) (BitVec.ofNat 64 v)) :=
  plainHdrTailPut 30 (by decide) _ _ hm rfl rfl rfl rfl rfl
@[c0_store] theorem c0_store_arena_min_clr_len (v : BitVec 64) (hm : (PlainMem c s ⋆ R) m) :
    storeOk m i64 (c.hdr + 272) ∧
      (PlainMem c { s with min_clr_len := v.toNat } ⋆ R) (storeMem m i64 (c.hdr + 272) v) := by
  simpa [bv_ofNat_toNat_eq] using store_arena_min_clr_len v.toNat v.isLt hm
@[c0_store] theorem store_arena_min_clr_full (v : BitVec 64) (hm : (PlainMem c s ⋆ R) m) :
    storeOk m i64 (c.hdr + 280) ∧
      (PlainMem c { s with min_clr_full := v } ⋆ R) (storeMem m i64 (c.hdr + 280) v) :=
  plainHdrTailPut 31 (by decide) _ _ hm rfl rfl rfl rfl rfl
@[c0_store] theorem store_arena_rel_period (v : BitVec 64) (hm : (PlainMem c s ⋆ R) m) :
    storeOk m i64 (c.hdr + 288) ∧
      (PlainMem c { s with heur := { s.heur with rel_period := v } } ⋆ R)
        (storeMem m i64 (c.hdr + 288) v) :=
  plainHdrTailPut 32 (by decide) _ _ hm rfl rfl rfl rfl rfl
@[c0_store] theorem store_arena_rel_limit (v : BitVec 64) (hm : (PlainMem c s ⋆ R) m) :
    storeOk m i64 (c.hdr + 296) ∧
      (PlainMem c { s with heur := { s.heur with rel_limit := v } } ⋆ R)
        (storeMem m i64 (c.hdr + 296) v) :=
  plainHdrTailPut 33 (by decide) _ _ hm rfl rfl rfl rfl rfl
@[c0_store] theorem store_arena_rel_wait (v : BitVec 64) (hm : (PlainMem c s ⋆ R) m) :
    storeOk m i64 (c.hdr + 304) ∧
      (PlainMem c { s with heur := { s.heur with rel_wait := v } } ⋆ R)
        (storeMem m i64 (c.hdr + 304) v) :=
  plainHdrTailPut 34 (by decide) _ _ hm rfl rfl rfl rfl rfl
@[c0_store] theorem store_arena_rel_u (v : BitVec 64) (hm : (PlainMem c s ⋆ R) m) :
    storeOk m i64 (c.hdr + 312) ∧
      (PlainMem c { s with heur := { s.heur with rel_u := v } } ⋆ R)
        (storeMem m i64 (c.hdr + 312) v) :=
  plainHdrTailPut 35 (by decide) _ _ hm rfl rfl rfl rfl rfl
@[c0_store] theorem store_arena_rel_v (v : BitVec 64) (hm : (PlainMem c s ⋆ R) m) :
    storeOk m i64 (c.hdr + 320) ∧
      (PlainMem c { s with heur := { s.heur with rel_v := v } } ⋆ R)
        (storeMem m i64 (c.hdr + 320) v) :=
  plainHdrTailPut 36 (by decide) _ _ hm rfl rfl rfl rfl rfl
@[c0_store] theorem store_arena_rel_trigger (v : BitVec 64) (hm : (PlainMem c s ⋆ R) m) :
    storeOk m i64 (c.hdr + 328) ∧
      (PlainMem c { s with heur := { s.heur with rel_trigger := v } } ⋆ R)
        (storeMem m i64 (c.hdr + 328) v) :=
  plainHdrTailPut 37 (by decide) _ _ hm rfl rfl rfl rfl rfl
@[c0_store] theorem store_arena_conflicts (v : BitVec 64) (hm : (PlainMem c s ⋆ R) m) :
    storeOk m i64 (c.hdr + 336) ∧
      (PlainMem c { s with heur := { s.heur with conflicts := v } } ⋆ R)
        (storeMem m i64 (c.hdr + 336) v) :=
  plainHdrTailPut 38 (by decide) _ _ hm rfl rfl rfl rfl rfl
@[c0_store] theorem store_arena_learned_lits (v : BitVec 64) (hm : (PlainMem c s ⋆ R) m) :
    storeOk m i64 (c.hdr + 344) ∧
      (PlainMem c { s with heur := { s.heur with learned_lits := v } } ⋆ R)
        (storeMem m i64 (c.hdr + 344) v) :=
  plainHdrTailPut 39 (by decide) _ _ hm rfl rfl rfl rfl rfl
@[c0_store] theorem store_arena_min_removed (v : BitVec 64) (hm : (PlainMem c s ⋆ R) m) :
    storeOk m i64 (c.hdr + 352) ∧
      (PlainMem c { s with heur := { s.heur with min_removed := v } } ⋆ R)
        (storeMem m i64 (c.hdr + 352) v) :=
  plainHdrTailPut 40 (by decide) _ _ hm rfl rfl rfl rfl rfl

end PlainAccess1

end LeanQbe.T.Examples.Kissat.Plain
