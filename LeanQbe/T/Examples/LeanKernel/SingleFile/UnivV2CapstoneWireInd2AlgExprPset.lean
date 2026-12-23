/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgPset
public import LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgImplicit
import LeanQbe.T.Std.Alloc.Growable.Proofs.MultiHeapLib
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Join
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.BytesLemmas
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# V2 Capstone Wiring — Tuple-Based Pset & Pair-Stack Helpers
(`SingleFile/UnivV2CapstoneWireInd2AlgExprPset`)

100% architecture-free (`0` ISA imports `#eval` guard, `set_option framecalc.check true`,
`set_option autoImplicit false`, `XPost := False`, `<= std3`, `100%` direct `#assert_std3`,
ZERO new `structure`/`inductive`/`class`/`abbrev .*Hyp`):

Self-contained tuple-based `LkPtrPairSet` + `u64[2]` worklist-stack WP helpers for
`lk_has_loose_bvars_in_domain` over read-only `MultiHeapInv rt regs live ⋆ Eq mR`.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2CapstoneWireInd2AlgExprPset

open _root_.Std _root_.Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Spec.Slab
open LeanQbe.T.Std.Alloc.Growable.Src.MultiHeap
open LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap LeanQbe.T.Std.Alloc.Growable.Proofs.MultiHeap
open Runtime.Spec Runtime.ProofsContainers Runtime.ProofsContainers2 Runtime.ProofsHashMap
open Core.Spec Core.ProofsCoreAlgPset Core.ProofsCoreAlgImplicit
open scoped LeanQbe.T.FC

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivV2CapstoneWireInd2AlgExprPset leaked arch imports: {arch.toList}"

private theorem ae_allocMap_er_ins (M : AllocMap) (p : BitVec 64) (c : Nat)
    (hnone : M p = none) : (M.insert p c).erase p = M := by
  funext q; by_cases hq : q = p
  · subst hq; simp [AllocMap.erase, hnone]
  · simp [AllocMap.erase, AllocMap.insert, hq]

private theorem ae_bytes_to_region {p : BitVec 64} {bs : List UInt8} {n : Nat}
    {F : Mem 64 → Prop} {m : Mem 64} (hl : bs.length = n) (hm : (bytes p bs ⋆ F) m) :
    (region p n ⋆ F) m :=
  sep_mono (P' := region p n) (fun _ h => hl ▸ bytes_to_region h) hm

private theorem ae_list_snoc {α : Type _} : ∀ {xs : List α}, xs ≠ [] → ∃ init x, xs = init ++ [x]
  | [], h => absurd rfl h
  | [a], _ => ⟨[], a, rfl⟩
  | a :: b :: rest, _ =>
    let ⟨init, x, heq⟩ := ae_list_snoc (xs := b :: rest) (by simp)
    ⟨a :: init, x, by simp [heq]⟩

private theorem ae_bytes_append_split (p : BitVec 64) (xs ys : List UInt8) (k : Nat)
    (hk : xs.length = k) (hfit : xs.length + ys.length ≤ 2 ^ 64) :
    bytes p (xs ++ ys) = (bytes p xs ⋆ bytes (p + BitVec.ofNat 64 k) ys) := by
  subst hk; unfold bytes; exact Mem.At_append_sep xs ys p hfit

private theorem ae_bytes64_len (ws : List (BitVec 64)) : (bytes64 ws).length = 8 * ws.length := by
  induction ws with
  | nil => rfl
  | cons w tl ih =>
    have h1 : bytes64 (w :: tl) = Int.toBytes 8 w.toInt ++ bytes64 tl := rfl
    rw [h1, List.length_append, Int.toBytes_length, ih, List.length_cons]; omega

private theorem ae_bytes64_append (a b : List (BitVec 64)) :
    bytes64 (a ++ b) = bytes64 a ++ bytes64 b := by
  induction a with
  | nil => rfl
  | cons w tl ih =>
    have h1 : bytes64 (w :: (tl ++ b)) = Int.toBytes 8 w.toInt ++ bytes64 (tl ++ b) := rfl
    have h2 : bytes64 (w :: tl) = Int.toBytes 8 w.toInt ++ bytes64 tl := rfl
    rw [List.cons_append, h1, h2, ih, List.append_assoc]

private theorem ae_cell64_eq_bytes (p v : BitVec 64) :
    cell64 p v = bytes p (Int.toBytes 8 v.toInt) := rfl

private theorem ae_bytes8_to_cell64 {p : BitVec 64} {bs : List UInt8} {m : Mem 64}
    (h8 : bs.length = 8) (hm : bytes p bs m) : ∃ v : BitVec 64, cell64 p v m := by
  refine ⟨BitVec.ofInt 64 (Int.ofBytes bs), ?_⟩
  rw [ae_cell64_eq_bytes, toBytes_ofInt_eq, ← h8, Int.toBytes_ofBytes_all]; exact hm

private theorem ae_cell64_to_region8 {p v : BitVec 64} {m : Mem 64} (hm : cell64 p v m) :
    region p 8 m := by
  rw [ae_cell64_eq_bytes] at hm
  exact (Int.toBytes_length 8 v.toInt) ▸ bytes_to_region hm

private theorem ae_region_split_at {p : BitVec 64} {a b : Nat} (hab : a ≤ b) (hfit : b ≤ 2 ^ 64) :
    region p b = (region p a ⋆ region (p + BitVec.ofNat 64 a) (b - a)) := by
  have h1 := region_split (a := p) (n1 := a) (n2 := b - a) (by omega)
  rwa [show a + (b - a) = b by omega] at h1

private theorem ae_region_to_bytes {p : BitVec 64} {n : Nat} {F : Mem 64 → Prop} {m : Mem 64}
    (hm : (region p n ⋆ F) m) : ∃ bs : List UInt8, bs.length = n ∧ (bytes p bs ⋆ F) m := by
  obtain ⟨m1, m2, hu, hd, ⟨bs, hlen, hbs⟩, h2⟩ := sep_iff.mp hm
  exact ⟨bs, hlen, sep_iff.mpr ⟨m1, m2, hu, hd, hbs.symm, h2⟩⟩

private theorem ae_slot24Array_to_region :
    ∀ (p : BitVec 64) (es : List (BitVec 64 × BitVec 64 × BitVec 64))
      (F : Mem 64 → Prop) (m : Mem 64),
      es.length * 24 ≤ 2 ^ 64 → (lkSlot24Array p es ⋆ F) m → (region p (es.length * 24) ⋆ F) m
  | _, [], _, _, _, hm => by
    unfold lkSlot24Array at hm; rw [emp_sep] at hm; simp [region_zero, emp_sep, hm]
  | p, (a, b, c) :: rest, F, m, hfit, hm => by
    unfold lkSlot24Array lkSlot24Cell at hm
    have h1 : (region p 8 ⋆ region (p + 8#64) 8 ⋆ region (p + 16#64) 8 ⋆
        lkSlot24Array (p + 24#64) rest ⋆ F) m := by
      have ha := sep_mono (fun _ => ae_cell64_to_region8) (by fperm hm : (cell64 p a ⋆ _) m)
      have hb := sep_mono (fun _ => ae_cell64_to_region8)
        (by fperm ha : (cell64 (p + 8#64) b ⋆ _) m)
      have hc := sep_mono (fun _ => ae_cell64_to_region8)
        (by fperm hb : (cell64 (p + 16#64) c ⋆ _) m)
      fperm hc
    have h2 := ae_slot24Array_to_region (p + 24#64) rest
      (region p 8 ⋆ region (p + 8#64) 8 ⋆ region (p + 16#64) 8 ⋆ F) m
      (by simp only [List.length_cons] at hfit; omega) (by fperm h1)
    have hsp : region p (((a, b, c) :: rest).length * 24) = (region p 8 ⋆ region (p + 8#64) 8 ⋆
        region (p + 16#64) 8 ⋆ region (p + 24#64) (rest.length * 24)) := by
      simp only [List.length_cons] at hfit ⊢
      rw [ae_region_split_at (a := 8) (by omega) (by omega),
        ae_region_split_at (p := p + 8#64) (a := 8) (by omega) (by omega),
        ae_region_split_at (p := p + 8#64 + 8#64) (a := 8) (by omega) (by omega),
        show p + 8#64 + 8#64 = p + 16#64 by bv_omega,
        show p + 16#64 + 8#64 = p + 24#64 by bv_omega,
        show (rest.length + 1) * 24 - 8 - 8 - 8 = rest.length * 24 by omega]
      ac_rfl
    rw [hsp]; fperm h2

private theorem ae_slot24Buf_to_region {p cap : BitVec 64}
    {es : List (BitVec 64 × BitVec 64 × BitVec 64)} {allocCap : Nat}
    {F : Mem 64 → Prop} {m : Mem 64} (_he0 : p ≠ 0#64) (hlen : es.length = cap.toNat)
    (hle : cap.toNat * 24 ≤ allocCap) (hfit : allocCap ≤ 2 ^ 64)
    (hm : ((lkSlot24Array p es ⋆ region (p + BitVec.ofNat 64 (cap.toNat * 24))
      (allocCap - cap.toNat * 24)) ⋆ F) m) : (region p allocCap ⋆ F) m := by
  have h1 := ae_slot24Array_to_region p es
    (region (p + BitVec.ofNat 64 (cap.toNat * 24)) (allocCap - cap.toNat * 24) ⋆ F) m
    (by omega) (by fperm hm)
  rw [hlen] at h1
  rw [ae_region_split_at (p := p) (a := cap.toNat * 24) (b := allocCap) hle hfit]; fperm h1

private theorem ae_psetHdr_to_region {p e0 c0 l0 : BitVec 64} {cap : Nat} {F : Mem 64 → Prop}
    {m : Mem 64} (hle : 24 ≤ cap) (hfit : cap ≤ 2 ^ 64)
    (hm : (lkPsetHdrMem p e0 c0 l0 ⋆ region (p + 24#64) (cap - 24) ⋆ F) m) :
    (region p cap ⋆ F) m := by
  have h1 : (region p 8 ⋆ region (p + 8#64) 8 ⋆ region (p + 16#64) 8 ⋆
      region (p + 24#64) (cap - 24) ⋆ F) m := by
    unfold lkPsetHdrMem at hm
    have ha := sep_mono (fun _ => ae_cell64_to_region8) (by fperm hm : (cell64 p e0 ⋆ _) m)
    have hb := sep_mono (fun _ => ae_cell64_to_region8) (by fperm ha : (cell64 (p + 8#64) c0 ⋆ _) m)
    have hc := sep_mono (fun _ => ae_cell64_to_region8)
      (by fperm hb : (cell64 (p + 16#64) l0 ⋆ _) m)
    fperm hc
  have hsp : region p cap = (region p 8 ⋆ region (p + 8#64) 8 ⋆ region (p + 16#64) 8 ⋆
      region (p + 24#64) (cap - 24)) := by
    rw [ae_region_split_at (a := 8) (by omega) hfit,
      ae_region_split_at (p := p + 8#64) (a := 8) (by omega) (by omega),
      ae_region_split_at (p := p + 8#64 + 8#64) (a := 8) (by omega) (by omega),
      show p + 8#64 + 8#64 = p + 16#64 by bv_omega,
      show p + 16#64 + 8#64 = p + 24#64 by bv_omega, show cap - 8 - 8 - 8 = cap - 24 by omega]
    ac_rfl
  rw [hsp]; fperm h1

private theorem ae_pairAddr0 (stk top : BitVec 64) (htopLt : top.toNat < 2 ^ 60) :
    stk + (top <<< (1 : Nat)) * (8 : BitVec 64) = stk + BitVec.ofNat 64 (16 * top.toNat) := by
  congr 1; apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_mul, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat,
    show (8 : BitVec 64).toNat = 8 from rfl, Nat.shiftLeft_eq,
    Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  omega

private theorem ae_pairAddr1 (stk top : BitVec 64) (htopLt : top.toNat < 2 ^ 60) :
    stk + ((top <<< (1 : Nat)) + (1 : BitVec 64)) * (8 : BitVec 64) =
      stk + BitVec.ofNat 64 (16 * top.toNat + 8) := by
  congr 1; apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_mul, BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat,
    show (1 : BitVec 64).toNat = 1 from rfl, show (8 : BitVec 64).toNat = 8 from rfl,
    Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
    Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  omega

private theorem ae_jnz_t {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {b : Bool}
    {t e : Expr Val Cont rs} {m : Mem 64} (hb : b = true) (ht : wp Γ Q X t m) :
    (b = true → wp Γ Q X t m) ∧ (b = false → wp Γ Q X e m) :=
  ⟨fun _ => ht, fun hf => absurd (hb.symm.trans hf) (by decide)⟩

private theorem ae_jnz_f {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {b : Bool}
    {t e : Expr Val Cont rs} {m : Mem 64} (hb : b = false) (he : wp Γ Q X e m) :
    (b = true → wp Γ Q X t m) ∧ (b = false → wp Γ Q X e m) :=
  ⟨fun ht => absurd (hb.symm.trans ht) (by decide), fun _ => he⟩

public section

/-- Tuple representation of an `LkPtrPairSet` buffer: `(entries, cap, len, es, allocCap)`. -/
abbrev AePsetBuf :=
  BitVec 64 × BitVec 64 × BitVec 64 × List (BitVec 64 × BitVec 64 × BitVec 64) × Nat

/-- Worklist item list `(curPtr, curVidx, curExpr)` for `lk_has_loose_bvars_in_domain`. -/
abbrev AePairWork := List (BitVec 64 × BitVec 64 × LkExpr)

/-- Flattened `u64` word sequence for an `AePairWork` stack. -/
@[expose] def aePairWords : AePairWork → List (BitVec 64)
  | [] => []
  | (a, b, _) :: rest => a :: b :: aePairWords rest

/-- Byte sequence for an `AePairWork` stack plus trailing uninitialized bytes. -/
@[expose] def aePairBs (st : AePairWork) (tl : List UInt8) : List UInt8 :=
  bytes64 (aePairWords st) ++ tl

/-- Termination measure `∑ 3^(lkForallDepth e)` for `lk_has_loose_bvars_in_domain`. -/
@[expose] def aeForallPow3Sum : AePairWork → Nat
  | [] => 0
  | (_, _, e) :: rest => 3 ^ lkForallDepth e + aeForallPow3Sum rest

/-- Allocation map combining base `live0`, `psRaw`, `stk`, and optional `pb.entries`. -/
@[expose] def aePLive (live0 : AllocMap) (psRaw : BitVec 64) (psCap : Nat) (stk : BitVec 64)
    (stkCap : Nat) (pb : AePsetBuf) : AllocMap :=
  let base := (live0.insert psRaw psCap).insert stk stkCap
  if pb.1 = 0#64 then base else base.insert pb.1 pb.2.2.2.2

/-- Spatial memory footprint of an `AePsetBuf` at `psRaw` of capacity `psCap`. -/
@[expose] def aePsetMem (psRaw : BitVec 64) (psCap : Nat) (pb : AePsetBuf) : Mem 64 → Prop :=
  lkPsetHdrMem psRaw pb.1 pb.2.1 pb.2.2.1 ⋆
  region (psRaw + 24#64) (psCap - 24) ⋆
  lkSlot24BufFoot pb.1 pb.2.1 pb.2.2.2.1 pb.2.2.2.2

/-- Well-formedness predicate for an `AePsetBuf` disjoint from `live0`, `psRaw`, and `stk`. -/
@[expose] def aePsetWf (psRaw : BitVec 64) (psCap : Nat) (live0 : AllocMap) (stk : BitVec 64)
    (pb : AePsetBuf) : Prop :=
  24 ≤ psCap ∧ psCap ≤ 2 ^ 64 ∧ (pb.1 = 0#64 ↔ pb.2.1 = 0#64) ∧
  pb.2.2.1.toNat ≤ pb.2.1.toNat ∧ pb.2.1.toNat < 2 ^ 59 ∧
  (pb.1 ≠ 0#64 → pb.1 ≠ psRaw ∧ pb.1 ≠ stk ∧ live0 pb.1 = none ∧
    pb.2.2.2.1.length = pb.2.1.toNat ∧ lkHmapCountUsed pb.2.2.2.1 ≤ pb.2.2.1.toNat ∧
    pb.2.1.toNat * 24 ≤ pb.2.2.2.2 ∧ pb.2.2.2.2 ≤ 2 ^ 64)

/-- Combined loop invariant for the `lk_has_loose_bvars_in_domain` `pset` + `stk` state. -/
@[expose] def aePsetStkWf (regs0 regs : List RegionEntry) (live0 : AllocMap)
    (psRaw cap stk top : BitVec 64) (psCap stkCap : Nat) (pb : AePsetBuf)
    (st : AePairWork) (tail : List UInt8) : Prop :=
  SameRegionsGeom regs0 regs ∧ stk ≠ 0#64 ∧ stk ≠ psRaw ∧ live0 stk = none ∧
  aePsetWf psRaw psCap live0 stk pb ∧ st.length = top.toNat ∧ top.toNat ≤ cap.toNat ∧
  16 ≤ cap.toNat ∧ cap.toNat ≤ 0x01000000 ∧ 16 * cap.toNat ≤ stkCap ∧
  16 * st.length + tail.length = stkCap ∧ stk.toNat + stkCap < 2 ^ 64

/-- Combined spatial memory predicate for `MultiHeapInv ⋆ bytes stk bs ⋆ aePsetMem ⋆ Eq mR`. -/
@[expose] def aePsetStkMem (rt psRaw stk : BitVec 64) (regs : List RegionEntry)
    (live0 : AllocMap) (psCap stkCap : Nat) (pb : AePsetBuf) (bs : List UInt8)
    (mR : Mem 64) : Mem 64 → Prop :=
  MultiHeapInv rt regs (aePLive live0 psRaw psCap stk stkCap pb) ⋆
  bytes stk bs ⋆ aePsetMem psRaw psCap pb ⋆ Eq mR

/-- Break-state tuple type for `wp_while_record_break`. -/
abbrev AePsetBrkSt :=
  BitVec 64 × BitVec 64 × BitVec 64 × BitVec 32 × BitVec 32 ×
  List RegionEntry × Nat × AePsetBuf × List UInt8

/-- Loop-state tuple type for `wp_while_record_break`. -/
abbrev AePsetLoopSt :=
  BitVec 64 × BitVec 64 × BitVec 64 × List RegionEntry × Nat × AePsetBuf × AePairWork × List UInt8

/-- Length of `aePairWords st` is `2 * st.length`. -/
theorem aePairWords_len (st : AePairWork) : (aePairWords st).length = 2 * st.length := by
  induction st with
  | nil => rfl
  | cons _ _ ih => simp only [aePairWords, List.length_cons, ih]; omega

/-- `aePairWords` distributes over `++`. -/
theorem aePairWords_append (a b : AePairWork) :
    aePairWords (a ++ b) = aePairWords a ++ aePairWords b := by
  induction a with | nil => rfl | cons _ _ ih => simp [aePairWords, ih]

/-- `aeForallPow3Sum` distributes over `++`. -/
theorem aeForallPow3Sum_append (a b : AePairWork) :
    aeForallPow3Sum (a ++ b) = aeForallPow3Sum a + aeForallPow3Sum b := by
  induction a <;> simp [aeForallPow3Sum, *, Nat.add_assoc]

/-- Length of `aePairBs st tail` from `aePsetStkWf`. -/
theorem aePsetStkWf_bsLen {regs0 regs : List RegionEntry} {live0 : AllocMap}
    {psRaw cap stk top : BitVec 64} {psCap stkCap : Nat} {pb : AePsetBuf}
    {st : AePairWork} {tail : List UInt8}
    (h : aePsetStkWf regs0 regs live0 psRaw cap stk top psCap stkCap pb st tail) :
    (aePairBs st tail).length = stkCap := by
  unfold aePairBs; rw [List.length_append, ae_bytes64_len, aePairWords_len]
  have := h.2.2.2.2.2.2.2.2.2.2.1; omega

/-- `aePsetStkWf` update helper for new `(regs', pb')`. -/
theorem aePsetStkWf_upd {regs0 regs regs' : List RegionEntry} {live0 : AllocMap}
    {psRaw cap stk top : BitVec 64} {psCap stkCap : Nat} {pb pb' : AePsetBuf}
    {st : AePairWork} {tail : List UInt8}
    (h : aePsetStkWf regs0 regs live0 psRaw cap stk top psCap stkCap pb st tail)
    (hg : SameRegionsGeom regs0 regs') (hpb : aePsetWf psRaw psCap live0 stk pb') :
    aePsetStkWf regs0 regs' live0 psRaw cap stk top psCap stkCap pb' st tail :=
  ⟨hg, h.2.1, h.2.2.1, h.2.2.2.1, hpb, h.2.2.2.2.2⟩

/-- `stk` is live in `aePLive`. -/
theorem aePLive_stk_some {live0 : AllocMap} {psRaw : BitVec 64} {psCap : Nat}
    {stk : BitVec 64} {stkCap : Nat} {pb : AePsetBuf}
    (hwf : aePsetWf psRaw psCap live0 stk pb) :
    aePLive live0 psRaw psCap stk stkCap pb stk = some stkCap := by
  unfold aePLive; by_cases he : pb.1 = 0#64
  · rw [ite_eq_left he]; simp [AllocMap.insert]
  · rw [ite_eq_right he]
    have hne : stk ≠ pb.1 := (hwf.2.2.2.2.2 he).2.1.symm
    simp [AllocMap.insert, hne]

/-- Erasing `stk` from `aePLive` leaves `live0.insert psRaw psCap` (plus `pb.1` if non-null). -/
theorem aePLive_erase_stk {live0 : AllocMap} {psRaw : BitVec 64} {psCap : Nat}
    {stk : BitVec 64} {stkCap : Nat} {pb : AePsetBuf}
    (hnePS : stk ≠ psRaw) (hliveStk : live0 stk = none)
    (hwf : aePsetWf psRaw psCap live0 stk pb) :
    (aePLive live0 psRaw psCap stk stkCap pb).erase stk =
      if pb.1 = 0#64 then live0.insert psRaw psCap
      else (live0.insert psRaw psCap).insert pb.1 pb.2.2.2.2 := by
  unfold aePLive; by_cases he : pb.1 = 0#64
  · rw [ite_eq_left he, ite_eq_left he]
    exact ae_allocMap_er_ins _ _ _ (by simp [AllocMap.insert, hnePS, hliveStk])
  · rw [ite_eq_right he, ite_eq_right he]
    have hE := hwf.2.2.2.2.2 he
    funext q; unfold AllocMap.erase AllocMap.insert
    by_cases hq : q = stk
    · subst hq; simp [hE.2.1.symm, hnePS, hliveStk]
    · by_cases hqe : q = pb.1
      · subst hqe; simp [hE.2.1]
      · simp [hq, hqe]

/-- Reallocating `stk` updates `aePLive` cleanly. -/
theorem aePLive_realloc {live0 : AllocMap} {psRaw : BitVec 64} {psCap : Nat}
    {stk : BitVec 64} {stkCap : Nat} {pb : AePsetBuf} {np : BitVec 64} {newStkCap : Nat}
    (hnePS : stk ≠ psRaw) (hliveStk : live0 stk = none)
    (hwf : aePsetWf psRaw psCap live0 stk pb)
    (hnone : ((aePLive live0 psRaw psCap stk stkCap pb).erase stk) np = none) :
    np ≠ psRaw ∧ live0 np = none ∧ aePsetWf psRaw psCap live0 np pb ∧
    ((aePLive live0 psRaw psCap stk stkCap pb).erase stk).insert np newStkCap =
      aePLive live0 psRaw psCap np newStkCap pb := by
  rw [aePLive_erase_stk hnePS hliveStk hwf] at hnone ⊢
  by_cases he : pb.1 = 0#64
  · rw [ite_eq_left he] at hnone ⊢
    have hneP : np ≠ psRaw := fun h => by subst h; simp [AllocMap.insert] at hnone
    have h0 : live0 np = none := by simpa [AllocMap.insert, hneP] using hnone
    exact ⟨hneP, h0, ⟨hwf.1, hwf.2.1, hwf.2.2.1, hwf.2.2.2.1, hwf.2.2.2.2.1,
      fun h => absurd he h⟩, by unfold aePLive; rw [ite_eq_left he]⟩
  · rw [ite_eq_right he] at hnone ⊢
    have hneE : np ≠ pb.1 := fun h => by subst h; simp [AllocMap.insert] at hnone
    have hneP : np ≠ psRaw := fun h => by subst h; simp [AllocMap.insert, hneE] at hnone
    have h0 : live0 np = none := by simpa [AllocMap.insert, hneE, hneP] using hnone
    have hE := hwf.2.2.2.2.2 he
    refine ⟨hneP, h0, ⟨hwf.1, hwf.2.1, hwf.2.2.1, hwf.2.2.2.1, hwf.2.2.2.2.1,
      fun _ => ⟨hE.1, hneE.symm, hE.2.2⟩⟩, ?_⟩
    unfold aePLive; rw [ite_eq_right he]
    funext q; unfold AllocMap.insert
    by_cases hq : q = np <;> by_cases hqe : q = pb.1 <;> simp [hq, hqe, hneE, hneE.symm]

/-- Splitting a pushed pair `(pa, pb, x)` off the end of
`bytes stk (aePairBs (st ++ [(pa, pb, x)]) tl)`. -/
theorem aePairBuf_eq (stk pa pb : BitVec 64) (x : LkExpr) (st : AePairWork) (tl : List UInt8)
    (hfit : 16 * (st.length + 1) + tl.length ≤ 2 ^ 64) :
    bytes stk (aePairBs (st ++ [(pa, pb, x)]) tl) =
      (bytes stk (bytes64 (aePairWords st)) ⋆
       cell64 (stk + BitVec.ofNat 64 (16 * st.length)) pa ⋆
       cell64 (stk + BitVec.ofNat 64 (16 * st.length + 8)) pb ⋆
       bytes (stk + BitVec.ofNat 64 (16 * (st.length + 1))) tl) := by
  have h1 : (bytes64 (aePairWords st)).length = 16 * st.length := by
    rw [ae_bytes64_len, aePairWords_len]; omega
  rw [show aePairBs (st ++ [(pa, pb, x)]) tl = bytes64 (aePairWords st) ++
      (Int.toBytes 8 pa.toInt ++ (Int.toBytes 8 pb.toInt ++ tl)) by
    unfold aePairBs; rw [aePairWords_append, ae_bytes64_append]
    simp [aePairWords, bytes64, List.append_assoc]]
  rw [ae_bytes_append_split stk _ _ (16 * st.length) h1
      (by simp [Int.toBytes_length, h1]; omega),
    ae_bytes_append_split _ _ _ 8 (Int.toBytes_length 8 _) (by simp [Int.toBytes_length]; omega),
    ae_bytes_append_split _ _ _ 8 (Int.toBytes_length 8 _) (by simp [Int.toBytes_length]; omega)]
  simp only [ae_cell64_eq_bytes, BitVec.add_assoc, ← BitVec.ofNat_add,
    show 16 * st.length + 8 + 8 = 16 * (st.length + 1) by omega]; ac_rfl

/-- Splitting two writable `cell64`s at the top of `aePairBs st tl`. -/
theorem aePairBuf_push_prep {stk top : BitVec 64} {st : AePairWork} {tl : List UInt8}
    {G : Mem 64 → Prop} {m : Mem 64}
    (hstlen : st.length = top.toNat) (htopLt : top.toNat < 2 ^ 60) (htl16 : 16 ≤ tl.length)
    (hfit : 16 * st.length + tl.length ≤ 2 ^ 64) (hm : (bytes stk (aePairBs st tl) ⋆ G) m) :
    ∃ v0 v1 : BitVec 64,
      stk + (top <<< (1 : Nat)) * (8 : BitVec 64) = stk + BitVec.ofNat 64 (16 * st.length) ∧
      stk + ((top <<< (1 : Nat)) + (1 : BitVec 64)) * (8 : BitVec 64) =
        stk + BitVec.ofNat 64 (16 * st.length + 8) ∧
      (cell64 (stk + BitVec.ofNat 64 (16 * st.length)) v0 ⋆
       cell64 (stk + BitVec.ofNat 64 (16 * st.length + 8)) v1 ⋆
       bytes stk (bytes64 (aePairWords st)) ⋆
       bytes (stk + BitVec.ofNat 64 (16 * (st.length + 1))) (tl.drop 16) ⋆ G) m := by
  have h1 : (bytes64 (aePairWords st)).length = 16 * st.length := by
    rw [ae_bytes64_len, aePairWords_len]; omega
  have htlEq : tl = tl.take 8 ++ (tl.drop 8).take 8 ++ tl.drop 16 := by
    have ha := List.take_append_drop 8 tl
    have hb := List.take_append_drop 8 (tl.drop 8)
    rw [List.drop_drop, show 8 + 8 = 16 by omega] at hb
    rw [List.append_assoc, hb, ha]
  have hlenA : (tl.take 8).length = 8 := by rw [List.length_take]; omega
  have hlenB : ((tl.drop 8).take 8).length = 8 := by
    rw [List.length_take, List.length_drop]; omega
  unfold aePairBs at hm
  rw [htlEq, List.append_assoc,
    ae_bytes_append_split stk _ _ (16 * st.length) h1
      (by rw [List.length_append, List.length_append, hlenA, hlenB, List.length_drop]; omega),
    ae_bytes_append_split _ _ _ 8 hlenA
      (by rw [List.length_append, hlenB, List.length_drop]; omega),
    ae_bytes_append_split _ _ _ 8 hlenB (by rw [List.length_drop]; omega),
    BitVec.add_assoc, ← BitVec.ofNat_add, BitVec.add_assoc, ← BitVec.ofNat_add,
    show 16 * st.length + 8 + 8 = 16 * (st.length + 1) by omega] at hm
  obtain ⟨v0, hm1⟩ := sep_ex_l.mp (sep_mono
    (P' := fun m' => ∃ v, cell64 (stk + BitVec.ofNat 64 (16 * st.length)) v m')
    (fun _ h => ae_bytes8_to_cell64 hlenA h) (by fperm hm :
      (bytes (stk + BitVec.ofNat 64 (16 * st.length)) (tl.take 8) ⋆ _) m))
  obtain ⟨v1, hm2⟩ := sep_ex_l.mp (sep_mono
    (P' := fun m' => ∃ v, cell64 (stk + BitVec.ofNat 64 (16 * st.length + 8)) v m')
    (fun _ h => ae_bytes8_to_cell64 hlenB h) (by fperm hm1 :
      (bytes (stk + BitVec.ofNat 64 (16 * st.length + 8)) ((tl.drop 8).take 8) ⋆ _) m))
  exact ⟨v0, v1, by rw [ae_pairAddr0 stk top htopLt, hstlen],
    by rw [ae_pairAddr1 stk top htopLt, hstlen], by fperm hm2⟩

/-- OOM cleanup right after `raw = c0_mheap_malloc(&rt->mh, cap << 4)` fails. -/
theorem aePsetBuf_oom_cleanup {Γ : Env}
    (hFree : Γ.Has "c0_mheap_free" c0MheapFreeSpec)
    (hPsetDest : Γ.Has "lk_pset_destroy" lkPsetDestroySpec)
    {rt psRaw : BitVec 64} {regs0 regs1 : List RegionEntry} {live0 : AllocMap}
    {psCap : Nat} {mR m3 : Mem 64} {Q : Post [i32]} {X : XPost}
    (hgeom1 : SameRegionsGeom regs0 regs1) (hps0 : psRaw ≠ 0#64) (hlivePS : live0 psRaw = none)
    (hps24 : 24 ≤ psCap) (hpsLt : psCap ≤ 2 ^ 64)
    (hm3 : (MultiHeapInv rt regs1 (live0.insert psRaw psCap) ⋆ lkPsetHdrMem psRaw 0#64 0#64 0#64 ⋆
      region (psRaw + 24#64) (psCap - 24) ⋆ Eq mR) m3)
    (hOom : ∀ regs' m', SameRegionsGeom regs0 regs' →
      (MultiHeapInv rt regs' live0 ⋆ Eq mR) m' → Q (2#32, ()) m') :
    wp Γ Q X
      (.call (as := [i64, i64]) (bs := []) "lk_pset_destroy" (.var rt, .var psRaw, ()) fun _ =>
       .call (as := [i64, i64]) (bs := []) "c0_mheap_free" (.var rt, .var psRaw, ()) fun _ =>
       .ret (.imm 2, ())) m3 := by
  apply wp_call_of_spec; apply hPsetDest; dsimp only [vals, Arg.val, lkPsetDestroySpec]
  refine ⟨regs1, live0.insert psRaw psCap, 0#64, 0#64, 0#64,
    region (psRaw + 24#64) (psCap - 24) ⋆ Eq mR, ?_⟩
  simp only [↓reduceIte]
  refine ⟨by fperm hm3, fun m4 hm4 => ?_⟩
  have hmr := ae_psetHdr_to_region hps24 hpsLt (by fperm hm4 :
    (lkPsetHdrMem psRaw 0#64 0#64 0#64 ⋆ region (psRaw + 24#64) (psCap - 24) ⋆ _) m4)
  apply wp_call_of_spec; apply hFree; dsimp only [vals, Arg.val, c0MheapFreeSpec]
  refine ⟨regs1, live0.insert psRaw psCap, Eq mR, ?_⟩
  rw [ite_eq_right hps0]
  refine ⟨psCap, AllocMap.insert_self _ _ _, by fperm hmr, fun regs3 m5 hgeom3 hm5 => ?_⟩
  rw [ae_allocMap_er_ins _ _ _ hlivePS] at hm5
  exact hOom regs3 m5 (SameRegionsGeom.trans hgeom1 hgeom3) hm5

/-- Initial worklist stack preparation right after allocating `raw`. -/
theorem aePsetBuf_stk_init_prep {rt psRaw raw : BitVec 64} {regs2 : List RegionEntry}
    {live0 : AllocMap} {psCap stkCap0 : Nat} {mR m3 : Mem 64}
    (hps24 : 24 ≤ psCap) (hpsLt : psCap ≤ 2 ^ 64) (hstk16 : 16 ≤ stkCap0)
    (hstkFit : raw.toNat + stkCap0 < 2 ^ 64) (hliveStk1 : (live0.insert psRaw psCap) raw = none)
    (hm3 : (MultiHeapInv rt regs2 ((live0.insert psRaw psCap).insert raw stkCap0) ⋆
      region raw stkCap0 ⋆ lkPsetHdrMem psRaw 0#64 0#64 0#64 ⋆
      region (psRaw + 24#64) (psCap - 24) ⋆ Eq mR) m3) :
    let pb0 : AePsetBuf := (0#64, 0#64, 0#64, [], 0)
    raw ≠ psRaw ∧ live0 raw = none ∧ aePsetWf psRaw psCap live0 raw pb0 ∧
    ∃ (bs0 : List UInt8) (v0 v1 : BitVec 64), bs0.length = stkCap0 ∧
      (cell64 (raw + 0#64) v0 ⋆ cell64 (raw + 8#64) v1 ⋆
       bytes raw (bytes64 (aePairWords ([] : AePairWork))) ⋆
       bytes (raw + 16#64) (bs0.drop 16) ⋆
       MultiHeapInv rt regs2 (aePLive live0 psRaw psCap raw stkCap0 pb0) ⋆
       aePsetMem psRaw psCap pb0 ⋆ Eq mR) m3 := by
  let pb0 : AePsetBuf := (0#64, 0#64, 0#64, [], 0)
  have hnePS : raw ≠ psRaw := fun h => by subst h; simp [AllocMap.insert] at hliveStk1
  have hwf : aePsetWf psRaw psCap live0 raw pb0 :=
    ⟨hps24, hpsLt, ⟨fun _ => rfl, fun _ => rfl⟩,
     by dsimp [pb0]; decide, by dsimp [pb0]; decide, fun h => absurd rfl h⟩
  obtain ⟨bs0, hbs0Len, hm3r⟩ := ae_region_to_bytes (by fperm hm3 :
    (region raw stkCap0 ⋆ _) m3)
  have hm3' : (bytes raw (aePairBs ([] : AePairWork) bs0) ⋆
      (MultiHeapInv rt regs2 (aePLive live0 psRaw psCap raw stkCap0 pb0) ⋆
       aePsetMem psRaw psCap pb0 ⋆ Eq mR)) m3 := by
    unfold aePairBs aePLive aePsetMem lkSlot24BufFoot
    simp only [pb0, ↓reduceIte, aePairWords, bytes64, sep_emp]
    fperm hm3r
  obtain ⟨v0, v1, _, _, hsp0⟩ := aePairBuf_push_prep (st := ([] : AePairWork)) (top := 0#64)
    rfl (by decide) (by omega) (by simp [hbs0Len]; omega) hm3'
  exact ⟨hnePS, by simpa [AllocMap.insert, hnePS] using hliveStk1, hwf, bs0, v0, v1, hbs0Len,
    by fperm hsp0⟩

/-- Break-exit cleanup WP (`c0_mheap_free stk; lk_pset_destroy ps; c0_mheap_free ps`). -/
theorem aePsetBuf_brk_wp {Γ : Env}
    (hFree : Γ.Has "c0_mheap_free" c0MheapFreeSpec)
    (hDestroy : Γ.Has "lk_pset_destroy" lkPsetDestroySpec)
    {rt psRaw : BitVec 64} {regs0 : List RegionEntry} {live0 : AllocMap}
    {psCap : Nat} {b : AePsetBrkSt} {mR mB : Mem 64} {Q : Post [i32]} {X : XPost}
    (hps0 : psRaw ≠ 0#64) (hlivePS : live0 psRaw = none) (hps24 : 24 ≤ psCap)
    (hpsLt : psCap ≤ 2 ^ 64)
    (hgeom : SameRegionsGeom regs0 b.2.2.2.2.2.1)
    (hstk0 : b.2.1 ≠ 0#64) (hnePS : b.2.1 ≠ psRaw) (hliveStk : live0 b.2.1 = none)
    (hbsLen : b.2.2.2.2.2.2.2.2.length = b.2.2.2.2.2.2.1)
    (hpbWf : aePsetWf psRaw psCap live0 b.2.1 b.2.2.2.2.2.2.2.1)
    (hf01 : b.2.2.2.1 = 0#32 ∨ b.2.2.2.1 = 1#32)
    (hmB : aePsetStkMem rt psRaw b.2.1 b.2.2.2.2.2.1 live0 psCap b.2.2.2.2.2.2.1
      b.2.2.2.2.2.2.2.1 b.2.2.2.2.2.2.2.2 mR mB)
    (hQ : ∀ res regs' m', SameRegionsGeom regs0 regs' →
      (MultiHeapInv rt regs' live0 ⋆ Eq mR) m' →
      (res = 0#32 ∨ res = 1#32 ∨ res = 2#32) → Q (res, ()) m') :
    wp Γ Q X
      (.call (as := [i64, i64]) (bs := []) "c0_mheap_free" (.var rt, .var b.2.1, ()) fun _ =>
       .call (as := [i64, i64]) (bs := []) "lk_pset_destroy" (.var rt, .var psRaw, ()) fun _ =>
       .call (as := [i64, i64]) (bs := []) "c0_mheap_free" (.var rt, .var psRaw, ()) fun _ =>
       .group (sig := [[i32]]) (fun _ => .cons (fun p => .ret (.var p.1, ())) .nil) fun Js =>
       .let_ (Op.mk (.cmp .ne i32 .bool (by decide)) (.var b.2.2.2.2.1, .imm 0, ())) fun p =>
       .jnz (.var p.1) (.jump Js.1 (.imm 2, ())) (.jump Js.1 (.var b.2.2.2.1, ()))) mB := by
  rcases b with ⟨_, stk, _, found, oom, regs, stkCap, pb, bs⟩
  dsimp only at hgeom hstk0 hnePS hliveStk hbsLen hpbWf hf01 hmB ⊢
  unfold aePsetStkMem at hmB
  have hmReg := ae_bytes_to_region hbsLen (by fperm hmB : (bytes stk bs ⋆ _) mB)
  apply wp_call_of_spec; apply hFree; dsimp only [vals, Arg.val, c0MheapFreeSpec]
  refine ⟨regs, aePLive live0 psRaw psCap stk stkCap pb, aePsetMem psRaw psCap pb ⋆ Eq mR, ?_⟩
  rw [ite_eq_right hstk0]
  refine ⟨stkCap, aePLive_stk_some hpbWf, by fperm hmReg, fun regs1 m1 hgeom1 hm1 => ?_⟩
  rw [aePLive_erase_stk hnePS hliveStk hpbWf] at hm1
  have hge01 := SameRegionsGeom.trans hgeom hgeom1
  unfold aePsetMem at hm1
  have hFreePs : ∀ (regsX : List RegionEntry) (mX : Mem 64), SameRegionsGeom regs0 regsX →
      (MultiHeapInv rt regsX (live0.insert psRaw psCap) ⋆
        lkPsetHdrMem psRaw 0#64 0#64 0#64 ⋆ region (psRaw + 24#64) (psCap - 24) ⋆ Eq mR) mX →
      wp Γ Q X (.call (as := [i64, i64]) (bs := []) "c0_mheap_free" (.var rt, .var psRaw, ())
        fun _ =>
        .group (sig := [[i32]]) (fun _ => .cons (fun p => .ret (.var p.1, ())) .nil) fun Js =>
        .let_ (Op.mk (.cmp .ne i32 .bool (by decide)) (.var oom, .imm 0, ())) fun p =>
          .jnz (.var p.1) (.jump Js.1 (.imm 2, ())) (.jump Js.1 (.var found, ()))) mX := by
    intro regsX mX hgeX hmX
    have hregPs := ae_psetHdr_to_region (p := psRaw) (cap := psCap) hps24 hpsLt (by fperm hmX :
      (lkPsetHdrMem psRaw 0#64 0#64 0#64 ⋆ region (psRaw + 24#64) (psCap - 24) ⋆ _) mX)
    apply wp_call_of_spec; apply hFree; dsimp only [vals, Arg.val, c0MheapFreeSpec]
    refine ⟨regsX, live0.insert psRaw psCap, Eq mR, ?_⟩
    rw [ite_eq_right hps0]
    refine ⟨psCap, AllocMap.insert_self _ _ _, by fperm hregPs, fun regsF mF hgeomF hmF => ?_⟩
    rw [ae_allocMap_er_ins live0 psRaw psCap hlivePS] at hmF
    have hgeF := SameRegionsGeom.trans hgeX hgeomF
    refine wp_join_state1 (t := i32) (α := BitVec 32) id
      (fun r m' => m' = mF ∧ (r = 0#32 ∨ r = 1#32 ∨ r = 2#32))
      (fun _ r _ ⟨hmE, hr⟩ => hmE ▸ hQ r regsF mF hgeF hmF hr) fun _ hJ => ?_
    by_cases hoom0 : oom = 0#32
    · subst hoom0; c0_hsteps
      exact hJ found mF ⟨rfl, hf01.elim Or.inl (fun h => Or.inr (Or.inl h))⟩
    · c0_hsteps; exact hJ 2#32 mF ⟨rfl, Or.inr (Or.inr rfl)⟩
  apply wp_call_of_spec; apply hDestroy; dsimp only [vals, Arg.val, lkPsetDestroySpec]
  by_cases hes0 : pb.1 = 0#64
  · rw [ite_eq_left hes0] at hm1; unfold lkSlot24BufFoot at hm1
    rw [ite_eq_left hes0, sep_emp] at hm1
    refine ⟨regs1, live0.insert psRaw psCap, pb.1, pb.2.1, pb.2.2.1,
      region (psRaw + 24#64) (psCap - 24) ⋆ Eq mR, ?_⟩
    rw [ite_eq_left hes0]
    exact ⟨by rw [hes0] at hm1; fperm hm1, fun m2 hm2 => hFreePs regs1 m2 hge01 (by fperm hm2)⟩
  · rw [ite_eq_right hes0] at hm1; unfold lkSlot24BufFoot at hm1; rw [ite_eq_right hes0] at hm1
    obtain ⟨hnePs, _, hliveEs, hlen, _, hcapLe, hcapFit⟩ := hpbWf.2.2.2.2.2 hes0
    have hregEs := ae_slot24Buf_to_region (p := pb.1) (cap := pb.2.1) (es := pb.2.2.2.1)
      (allocCap := pb.2.2.2.2) hes0 hlen hcapLe hcapFit (by fperm hm1)
    refine ⟨regs1, (live0.insert psRaw psCap).insert pb.1 pb.2.2.2.2, pb.1, pb.2.1, pb.2.2.1,
      region (psRaw + 24#64) (psCap - 24) ⋆ Eq mR, ?_⟩
    rw [ite_eq_right hes0]
    refine ⟨pb.2.2.2.2, AllocMap.insert_self _ _ _, by fperm hregEs, fun regs2 m2 hgeom2 hm2 => ?_⟩
    have herEs : ((live0.insert psRaw psCap).insert pb.1 pb.2.2.2.2).erase pb.1 =
        live0.insert psRaw psCap :=
      ae_allocMap_er_ins _ _ _ (by simp [AllocMap.insert, hnePs, hliveEs])
    rw [herEs] at hm2
    exact hFreePs regs2 m2 (SameRegionsGeom.trans hge01 hgeom2) (by fperm hm2)

/-- Popping the top `(curP, cv, cur)` item from `aePsetStkMem`. -/
theorem aePsetBuf_pop_step {rt psRaw cap stk top : BitVec 64} {regs0 regs : List RegionEntry}
    {live0 : AllocMap} {psCap stkCap : Nat} {pb : AePsetBuf} {st : AePairWork}
    {tail : List UInt8} {mR mL : Mem 64}
    (htopZ : top ≠ 0#64)
    (hwf : aePsetStkWf regs0 regs live0 psRaw cap stk top psCap stkCap pb st tail)
    (hmL : aePsetStkMem rt psRaw stk regs live0 psCap stkCap pb (aePairBs st tail) mR mL) :
    ∃ (stInit : AePairWork) (curP w : BitVec 64) (cur : LkExpr),
      st = stInit ++ [(curP, w, cur)] ∧ (top - 1#64).toNat = stInit.length ∧
      stk + ((top - 1#64) <<< (1 : Nat)) * (8 : BitVec 64) =
        stk + BitVec.ofNat 64 (16 * stInit.length) ∧
      stk + (((top - 1#64) <<< (1 : Nat)) + (1 : BitVec 64)) * (8 : BitVec 64) =
        stk + BitVec.ofNat 64 (16 * stInit.length + 8) ∧
      aePsetStkWf regs0 regs live0 psRaw cap stk (top - 1#64) psCap stkCap pb stInit
        (Int.toBytes 8 curP.toInt ++ Int.toBytes 8 w.toInt ++ tail) ∧
      (cell64 (stk + BitVec.ofNat 64 (16 * stInit.length)) curP ⋆
       cell64 (stk + BitVec.ofNat 64 (16 * stInit.length + 8)) w ⋆
       bytes stk (bytes64 (aePairWords stInit)) ⋆
       bytes (stk + BitVec.ofNat 64 (16 * (stInit.length + 1))) tail ⋆
       MultiHeapInv rt regs (aePLive live0 psRaw psCap stk stkCap pb) ⋆
       aePsetMem psRaw psCap pb ⋆ Eq mR) mL ∧
      aePsetStkMem rt psRaw stk regs live0 psCap stkCap pb
        (aePairBs stInit (Int.toBytes 8 curP.toInt ++ Int.toBytes 8 w.toInt ++ tail)) mR mL := by
  have htopPos : 0 < top.toNat := Nat.pos_of_ne_zero fun h => htopZ (BitVec.eq_of_toNat_eq h)
  rcases hwf with ⟨hgeom, hstk0, hnePS, hliveStk, hpbWf, hstlen, htopLe, hcapGe, hcapLe,
    hstkCapLe, htotLen, hfit⟩
  obtain ⟨stInit, ⟨curP, w, cur⟩, rfl⟩ :=
    ae_list_snoc (show st ≠ [] from fun h => by subst h; simp at hstlen; omega)
  simp only [List.length_append, List.length_singleton] at hstlen htotLen
  have hsub : (top - 1#64).toNat = stInit.length := by
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; change 1 ≤ _; omega),
      show (1#64 : BitVec 64).toNat = 1 from rfl]; omega
  unfold aePsetStkMem at hmL ⊢
  have hboth := hmL
  rw [aePairBuf_eq stk curP w cur stInit tail (by omega)] at hboth
  have hm_end : (MultiHeapInv rt regs (aePLive live0 psRaw psCap stk stkCap pb) ⋆
      bytes stk (aePairBs stInit (Int.toBytes 8 curP.toInt ++ Int.toBytes 8 w.toInt ++ tail)) ⋆
      aePsetMem psRaw psCap pb ⋆ Eq mR) mL := by
    unfold aePairBs at hmL ⊢; rw [aePairWords_append, ae_bytes64_append] at hmL
    simpa [aePairWords, bytes64, List.append_assoc] using hmL
  exact ⟨stInit, curP, w, cur, rfl, hsub,
    by rw [ae_pairAddr0 stk (top - 1#64) (by rw [hsub]; omega), hsub],
    by rw [ae_pairAddr1 stk (top - 1#64) (by rw [hsub]; omega), hsub],
    ⟨hgeom, hstk0, hnePS, hliveStk, hpbWf, hsub.symm, by rw [hsub]; omega,
      hcapGe, hcapLe, hstkCapLe, by simp [Int.toBytes_length]; omega, hfit⟩,
    by fperm hboth, hm_end⟩

/-- Calling `lk_pset_insert` on an `AePsetBuf`. -/
theorem aePsetBuf_insert_step {rt psRaw stk a b : BitVec 64} {regs : List RegionEntry}
    {live0 : AllocMap} {psCap stkCap : Nat} {pb : AePsetBuf} {R : Mem 64 → Prop}
    {m : Mem 64} {Q : Post [i32]} {X : XPost} (hwf : aePsetWf psRaw psCap live0 stk pb)
    (hm : (MultiHeapInv rt regs (aePLive live0 psRaw psCap stk stkCap pb) ⋆
      aePsetMem psRaw psCap pb ⋆ R) m)
    (hQ : ∀ (r : BitVec 32) (regs' : List RegionEntry) (pb' : AePsetBuf) (m' : Mem 64),
      SameRegionsGeom regs regs' → aePsetWf psRaw psCap live0 stk pb' →
      (MultiHeapInv rt regs' (aePLive live0 psRaw psCap stk stkCap pb') ⋆
        aePsetMem psRaw psCap pb' ⋆ R) m' →
      (r = 2#32 ∨ r = 0#32 ∨ r = 1#32) → Q (r, ()) m') :
    lkPsetInsertStrongSpec (rt, psRaw, a, b, ()) m Q X := by
  dsimp only [lkPsetInsertStrongSpec]
  have hliveE : pb.1 ≠ 0#64 →
      aePLive live0 psRaw psCap stk stkCap pb pb.1 = some pb.2.2.2.2 := fun he => by
    unfold aePLive; rw [ite_eq_right he]; simp [AllocMap.insert]
  refine ⟨regs, aePLive live0 psRaw psCap stk stkCap pb, pb.1, pb.2.1, pb.2.2.1, pb.2.2.2.1,
    pb.2.2.2.2, region (psRaw + 24#64) (psCap - 24) ⋆ R, hwf.2.2.1, fun he =>
      let hE := hwf.2.2.2.2.2 he
      ⟨hE.2.2.2.1, hwf.2.2.2.2.1, hE.2.2.2.2.1, hE.2.2.2.2.2.1, hE.2.2.2.2.2.2, hliveE he⟩,
    by unfold aePsetMem at hm; fperm hm, ?_⟩
  by_cases hhit : pb.1 ≠ 0#64 ∧ lkPsetProbeAux pb.2.2.2.1 (pb.2.1 - 1#64) a b
    (lkHashPair a b &&& (pb.2.1 - 1#64)) pb.2.1.toNat = true
  · rw [ite_eq_left hhit]
    exact hQ 0#32 regs pb m (SameRegionsGeom.refl regs) hwf hm (Or.inr (Or.inl rfl))
  rw [ite_eq_right hhit]
  rintro r m' (⟨rfl, _, hm'⟩ | ⟨regs1, live1, entries1, cap1, es1, allocCap1, hgeom1, he1, hc1,
    hes1, hcapLt1, hle1, hfit1, _, hcnt1, _, hnoReh, hReh, hmatch⟩)
  · exact hQ 2#32 regs pb m' (SameRegionsGeom.refl regs) hwf (by unfold aePsetMem; fperm hm')
      (Or.inl rfl)
  have hBase : entries1 ≠ psRaw ∧ entries1 ≠ stk ∧ live0 entries1 = none ∧
      live1 = aePLive live0 psRaw psCap stk stkCap (entries1, cap1, pb.2.2.1, es1, allocCap1) ∧
      pb.2.2.1.toNat < cap1.toNat := by
    by_cases hre : pb.2.1 = 0#64 ∨ pb.2.1.ult ((pb.2.2.1 + 1#64) * 2#64) = true
    · obtain ⟨hnone1, hlenLt1, _, hlive1Eq⟩ := hReh hre
      have hbaseNone : ((live0.insert psRaw psCap).insert stk stkCap) entries1 = none ∧
          live1 = aePLive live0 psRaw psCap stk stkCap
            (entries1, cap1, pb.2.2.1, es1, allocCap1) := by
        rw [hlive1Eq]; unfold aePLive at hnone1 ⊢; by_cases he : pb.1 = 0#64
        · rw [ite_eq_left he] at hnone1; rw [ite_eq_left he, ite_eq_left he, ite_eq_right he1]
          exact ⟨hnone1, rfl⟩
        · rw [ite_eq_right he] at hnone1; rw [ite_eq_right he, ite_eq_right he, ite_eq_right he1]
          have hneE : entries1 ≠ pb.1 := fun h => by subst h; simp [AllocMap.insert] at hnone1
          have hE := hwf.2.2.2.2.2 he; refine ⟨by simpa [AllocMap.insert, hneE] using hnone1, ?_⟩
          funext q; unfold AllocMap.erase AllocMap.insert
          by_cases hq : q = pb.1
          · subst hq; simp [hneE.symm, hE.1, hE.2.1, hE.2.2.1]
          · by_cases hq1 : q = entries1
            · subst hq1; simp [hneE]
            · simp [hq, hq1]
      have hneStk : entries1 ≠ stk := fun h => by subst h; simp [AllocMap.insert] at hbaseNone
      have hnePS : entries1 ≠ psRaw := fun h => by
        subst h; simp [AllocMap.insert, hneStk] at hbaseNone
      exact ⟨hnePS, hneStk, by simpa [AllocMap.insert, hneStk, hnePS] using hbaseNone.1,
        hbaseNone.2, hlenLt1⟩
    · have hc0 : pb.2.1 ≠ 0#64 := fun h => hre (Or.inl h)
      have hgf : pb.2.1.ult ((pb.2.2.1 + 1#64) * 2#64) = false :=
        Bool.eq_false_iff.mpr fun h => hre (Or.inr h)
      obtain ⟨_, rfl, rfl, rfl, rfl, rfl⟩ := hnoReh hc0 hgf
      have hE := hwf.2.2.2.2.2 (fun h => hc0 (hwf.2.2.1.mp h))
      have hlen1 : pb.2.2.1.toNat < pb.2.1.toNat := by
        have := hwf.2.2.2.2.1; have := hwf.2.2.2.1
        have hadd : (pb.2.2.1 + 1#64).toNat = pb.2.2.1.toNat + 1 := by
          rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
            Nat.mod_eq_of_lt (by omega)]
        have hmul : ((pb.2.2.1 + 1#64) * 2#64).toNat = (pb.2.2.1.toNat + 1) * 2 := by
          rw [BitVec.toNat_mul, hadd, show (2#64 : BitVec 64).toNat = 2 from rfl,
            Nat.mod_eq_of_lt (by omega)]
        unfold BitVec.ult at hgf; rw [hmul] at hgf; simp only [decide_eq_false_iff_not] at hgf
        omega
      exact ⟨hE.1, hE.2.1, hE.2.2.1, rfl, hlen1⟩
  obtain ⟨hnePS, hneStk, h0, hlive1Eq, hlenLt1⟩ := hBase
  have hcntLe : lkHmapCountUsed es1 ≤ pb.2.2.1.toNat := by
    rw [hcnt1]; split
    · exact Nat.zero_le _
    · rename_i he0; exact (hwf.2.2.2.2.2 he0).2.2.2.2.1
  let pbN : AePsetBuf := (entries1, cap1, pb.2.2.1, es1, allocCap1)
  have hwfN : aePsetWf psRaw psCap live0 stk pbN :=
    ⟨hwf.1, hwf.2.1, ⟨fun h => absurd h he1, fun h => absurd h hc1⟩,
     by dsimp [pbN]; omega, hcapLt1, fun _ => ⟨hnePS, hneStk, h0, hes1, hcntLe, hle1, hfit1⟩⟩
  cases hpr : lkPsetInsProbe es1 cap1 a b with
  | none =>
    rw [hpr] at hmatch; rcases hmatch with ⟨rfl, hm'⟩
    exact hQ 2#32 regs1 pbN m' hgeom1 hwfN
      (by rw [hlive1Eq] at hm'; unfold aePsetMem; dsimp only [pbN]; fperm hm') (Or.inl rfl)
  | some opt =>
    cases opt with
    | none =>
      rw [hpr] at hmatch; rcases hmatch with ⟨rfl, hm'⟩
      exact hQ 0#32 regs1 pbN m' hgeom1 hwfN
        (by rw [hlive1Eq] at hm'; unfold aePsetMem; dsimp only [pbN]; fperm hm')
        (Or.inr (Or.inl rfl))
    | some dst =>
      rw [hpr] at hmatch; rcases hmatch with ⟨rfl, hdst, _, hm'⟩
      have hlen1 : (pb.2.2.1 + 1#64).toNat = pb.2.2.1.toNat + 1 := by
        rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
          Nat.mod_eq_of_lt (by have := hwf.2.2.2.2.1; omega)]
      have hcntSet : lkHmapCountUsed (es1.set dst.toNat (a, b, 1#64)) ≤ pb.2.2.1.toNat + 1 := by
        have hleS : ∀ (xs : List (BitVec 64 × BitVec 64 × BitVec 64)) (k : Nat)
            (v : BitVec 64 × BitVec 64 × BitVec 64),
            lkHmapCountUsed (xs.set k v) ≤ lkHmapCountUsed xs + 1 := by
          intro xs; induction xs with
          | nil => intro _ _; simp [lkHmapCountUsed]
          | cons hd tl ih =>
            intro k v; cases k with
            | zero => simp only [List.set_cons_zero, lkHmapCountUsed]; split <;> split <;> omega
            | succ k' =>
              simp only [List.set_cons_succ, lkHmapCountUsed]; have := ih k' v
              split <;> omega
        exact Nat.le_trans (hleS es1 dst.toNat (a, b, 1#64)) (by omega)
      let pb1 : AePsetBuf :=
        (entries1, cap1, pb.2.2.1 + 1#64, es1.set dst.toNat (a, b, 1#64), allocCap1)
      have hwf1 : aePsetWf psRaw psCap live0 stk pb1 :=
        ⟨hwf.1, hwf.2.1, ⟨fun h => absurd h he1, fun h => absurd h hc1⟩,
         by dsimp [pb1]; rw [Nat.mod_eq_of_lt (by have := hwf.2.2.2.2.1; omega)]; omega, hcapLt1,
         fun _ => ⟨hnePS, hneStk, h0, by simp [pb1, hes1],
           by dsimp [pb1]; rw [Nat.mod_eq_of_lt (by have := hwf.2.2.2.2.1; omega)]; exact hcntSet,
           hle1, hfit1⟩⟩
      exact hQ 1#32 regs1 pb1 m' hgeom1 hwf1
        (by rw [hlive1Eq] at hm'; unfold aePsetMem; dsimp only [pb1]; fperm hm')
        (Or.inr (Or.inr rfl))

/-- Pushing `(pa, pbArg.val, x)` onto `bytes stk (aePairBs st tl)` and incrementing `top`. -/
theorem aePairBufPush1Step {pa : BitVec 64} {pbArg : Arg Val i64} {x : LkExpr}
    {stk top : BitVec 64} {st : AePairWork} {tl : List UInt8} {G : Mem 64 → Prop}
    {m : Mem 64} {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    (hstlen : st.length = top.toNat) (htopLt : top.toNat < 2 ^ 60) (htl16 : 16 ≤ tl.length)
    (hfit : 16 * st.length + tl.length ≤ 2 ^ 64)
    (hm : (bytes stk (aePairBs st tl) ⋆ G) m)
    {k : Tup Val [i64] → Expr Val Cont rs}
    (hk : ∀ m', (bytes stk (aePairBs (st ++ [(pa, pbArg.val, x)]) (tl.drop 16)) ⋆ G) m' →
      wp Γ Q X (k (top + 1#64, ())) m') :
    wp Γ Q X
      (.let_ (Op.mk (.shl i64) (.var top, .imm 1, ())) fun p1 =>
       .let_ (Op.mk (.mul i64) (.var p1.1, .imm 8, ())) fun p2 =>
       .let_ (Op.mk (.add i64) (.var stk, .var p2.1, ())) fun p3 =>
       .store (t := i64) (.var pa) (.var p3.1)
      (.let_ (Op.mk (.shl i64) (.var top, .imm 1, ())) fun p4 =>
       .let_ (Op.mk (.add i64) (.var p4.1, .imm 1, ())) fun p5 =>
       .let_ (Op.mk (.mul i64) (.var p5.1, .imm 8, ())) fun p6 =>
       .let_ (Op.mk (.add i64) (.var stk, .var p6.1, ())) fun p7 =>
       .store (t := i64) pbArg (.var p7.1)
      (.let_ (Op.mk (.add i64) (.var top, .imm 1, ())) k))) m := by
  obtain ⟨v0, v1, ha0, ha1, hsp⟩ := aePairBuf_push_prep hstlen htopLt htl16 hfit hm
  c0_hsteps_nogrp
  refine wp_store_cell64 (by dsimp only [Arg.val]; rw [ha0]; fperm hsp) ?_
  intro m1 hm1; c0_hsteps_nogrp
  refine wp_store_cell64 (by dsimp only [Arg.val]; rw [ha1]; fperm hm1) ?_
  intro m2 hm2; c0_hsteps_nogrp
  exact hk m2 (by
    rw [aePairBuf_eq stk pa pbArg.val x st (tl.drop 16) (by rw [List.length_drop]; omega)]
    dsimp only [Arg.val] at hm2; rw [ha0, ha1] at hm2; fperm hm2)

/-- Pushing `(pa, pb + 1#64, x)` onto `bytes stk (aePairBs st tl)` and incrementing `top`. -/
theorem aePairBufPush1StepAdd {pa pb : BitVec 64} {x : LkExpr}
    {stk top : BitVec 64} {st : AePairWork} {tl : List UInt8} {G : Mem 64 → Prop}
    {m : Mem 64} {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    (hstlen : st.length = top.toNat) (htopLt : top.toNat < 2 ^ 60) (htl16 : 16 ≤ tl.length)
    (hfit : 16 * st.length + tl.length ≤ 2 ^ 64)
    (hm : (bytes stk (aePairBs st tl) ⋆ G) m)
    {k : Tup Val [i64] → Expr Val Cont rs}
    (hk : ∀ m', (bytes stk (aePairBs (st ++ [(pa, pb + 1#64, x)]) (tl.drop 16)) ⋆ G) m' →
      wp Γ Q X (k (top + 1#64, ())) m') :
    wp Γ Q X
      (.let_ (Op.mk (.shl i64) (.var top, .imm 1, ())) fun p1 =>
       .let_ (Op.mk (.mul i64) (.var p1.1, .imm 8, ())) fun p2 =>
       .let_ (Op.mk (.add i64) (.var stk, .var p2.1, ())) fun p3 =>
       .store (t := i64) (.var pa) (.var p3.1)
      (.let_ (Op.mk (.add i64) (.var pb, .imm 1, ())) fun p4 =>
       .let_ (Op.mk (.shl i64) (.var top, .imm 1, ())) fun p5 =>
       .let_ (Op.mk (.add i64) (.var p5.1, .imm 1, ())) fun p6 =>
       .let_ (Op.mk (.mul i64) (.var p6.1, .imm 8, ())) fun p7 =>
       .let_ (Op.mk (.add i64) (.var stk, .var p7.1, ())) fun p8 =>
       .store (t := i64) (.var p4.1) (.var p8.1)
      (.let_ (Op.mk (.add i64) (.var top, .imm 1, ())) k))) m := by
  obtain ⟨v0, v1, ha0, ha1, hsp⟩ := aePairBuf_push_prep hstlen htopLt htl16 hfit hm
  c0_hsteps_nogrp
  refine wp_store_cell64 (by dsimp only [Arg.val]; rw [ha0]; fperm hsp) ?_
  intro m1 hm1; c0_hsteps_nogrp
  refine wp_store_cell64 (by dsimp only [Arg.val]; rw [ha1]; fperm hm1) ?_
  intro m2 hm2; c0_hsteps_nogrp
  exact hk m2 (by
    rw [aePairBuf_eq stk pa (pb + 1#64) x st (tl.drop 16) (by rw [List.length_drop]; omega)]
    dsimp only [Arg.val] at hm2; rw [ha0, ha1] at hm2; fperm hm2)

/-- Conditional `c0_mheap_realloc` growth step for `top + 2 > cap` in
`lk_has_loose_bvars_in_domain`. -/
theorem aePsetPairRealloc2 {Γ : Env}
    (hRealloc : Γ.Has "c0_mheap_realloc" c0MheapReallocSpec)
    {rt psRaw cap stk top : BitVec 64} {regs0 regs1 : List RegionEntry}
    {live0 : AllocMap} {psCap stkCap : Nat} {pb1 : AePsetBuf}
    {stInit : AePairWork} {tail1 : List UInt8} {mR m1 : Mem 64}
    {Q : Post [i32]} {X : XPost}
    {B : Cont [i64, i64, i64, i32, i32]} {Jre : Cont [i64, i64, i32]}
    (hwf : aePsetStkWf regs0 regs1 live0 psRaw cap stk top psCap stkCap pb1 stInit tail1)
    (hm1 : aePsetStkMem rt psRaw stk regs1 live0 psCap stkCap pb1 (aePairBs stInit tail1) mR m1)
    (hOom : ∀ m', aePsetStkMem rt psRaw stk regs1 live0 psCap stkCap pb1
      (aePairBs stInit tail1) mR m' → B (cap, stk, top, 0#32, 1#32, ()) m')
    (hOk : ∀ cap' stk' regs2 stkCap' tail' m2,
      aePsetStkWf regs0 regs2 live0 psRaw cap' stk' top psCap stkCap' pb1 stInit tail' →
      top.toNat + 2 ≤ cap'.toNat →
      aePsetStkMem rt psRaw stk' regs2 live0 psCap stkCap' pb1 (aePairBs stInit tail') mR m2 →
      Jre (cap', stk', 0#32, ()) m2) :
    wp Γ Q X
      (.let_ (Op.mk (.add i64) (.var top, .imm 2, ())) fun p1 =>
       .let_ (Op.mk (.cmp .ugt i64 .bool (by decide)) (.var p1.1, .var cap, ())) fun p2 =>
       .jnz (.var p2.1)
         (.let_ (Op.mk (.shl i64) (.var cap, .imm 1, ())) fun p3 =>
          .let_ (Op.mk (.add i64) (.var p3.1, .imm 2, ())) fun p4 =>
          .let_ (Op.mk (.cmp .ule i64 .bool (by decide)) (.var p4.1, .var cap, ())) fun p5 =>
          .jnz (.var p5.1) (.jump B (.var cap, .var stk, .var top, .imm 0, .imm 1, ()))
            (.let_ (Op.mk (.cmp .ugt i64 .bool (by decide))
                (.var p4.1, .imm 0x01000000, ())) fun p6 =>
             .jnz (.var p6.1) (.jump B (.var cap, .var stk, .var top, .imm 0, .imm 1, ()))
               (.let_ (Op.mk (.shl i64) (.var p4.1, .imm 4, ())) fun p7 =>
                .call (as := [i64, i64, i64]) (bs := [i64]) "c0_mheap_realloc"
                  (.var rt, .var stk, .var p7.1, ()) fun p8 =>
                .let_ (Op.mk (.cmp .eq i64 .bool (by decide)) (.var p8.1, .imm 0, ())) fun p9 =>
                .jnz (.var p9.1) (.jump B (.var cap, .var stk, .var top, .imm 0, .imm 1, ()))
                  (.jump Jre (.var p4.1, .var p8.1, .imm 0, ())))))
         (.jump Jre (.var cap, .var stk, .imm 0, ()))) m1 := by
  rcases hwf with ⟨hgeom, hstk0, hnePS, hliveStk, hpbWf, hstLen, htopLe, hcapGe, hcapLe,
    hstkCapLe, htotLen, hfit⟩
  have hwf0 : aePsetStkWf regs0 regs1 live0 psRaw cap stk top psCap stkCap pb1 stInit tail1 :=
    ⟨hgeom, hstk0, hnePS, hliveStk, hpbWf, hstLen, htopLe, hcapGe, hcapLe, hstkCapLe, htotLen, hfit⟩
  have htopK : (top + 2#64).toNat = top.toNat + 2 := by
    rw [BitVec.toNat_add, show (2#64 : BitVec 64).toNat = 2 from rfl, Nat.mod_eq_of_lt (by omega)]
  by_cases hgrow : cap.toNat < top.toNat + 2
  · have hultT : cap.ult (top + 2#64) = true := by
      unfold BitVec.ult; rw [htopK]; exact decide_eq_true hgrow
    let ncap := (cap <<< (1 : Nat)) + 2#64
    have hncap : ncap.toNat = 2 * cap.toNat + 2 := by
      have hsh : (cap <<< (1 : Nat)).toNat = 2 * cap.toNat := by
        rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mul_comm, Nat.mod_eq_of_lt (by omega)]
      rw [BitVec.toNat_add, hsh, show (2#64 : BitVec 64).toNat = 2 from rfl,
        Nat.mod_eq_of_lt (by omega)]
    have hnewSz : (ncap <<< (4 : Nat)).toNat = 16 * (2 * cap.toNat + 2) := by
      rw [BitVec.toNat_shiftLeft, hncap, Nat.shiftLeft_eq, Nat.mul_comm _ 16,
        Nat.mod_eq_of_lt (by omega)]
    have huleF : ncap.ule cap = false := by unfold BitVec.ule; rw [hncap]; simp; omega
    by_cases hbig : 0x01000000 < ncap.toNat
    · have hbt : (0x01000000#64 : BitVec 64).ult ncap = true := by
        unfold BitVec.ult; simp [hbig]
      c0_hsteps; exact hOom m1 hm1
    · have hbf : (0x01000000#64 : BitVec 64).ult ncap = false := by
        unfold BitVec.ult; simp [hbig]
      c0_hsteps_nogrp
      apply wp_call_of_spec; apply hRealloc; dsimp only [vals, Arg.val, c0MheapReallocSpec]
      rw [ite_eq_right hstk0]
      unfold aePsetStkMem at hm1
      refine ⟨regs1, aePLive live0 psRaw psCap stk stkCap pb1,
        aePsetMem psRaw psCap pb1 ⋆ Eq mR, stkCap, aePairBs stInit tail1,
        aePLive_stk_some hpbWf, aePsetStkWf_bsLen hwf0, by fperm hm1, ?_⟩
      have hne0 : ((cap <<< (1 : Nat)) + 2#64) <<< (4 : Nat) ≠ 0#64 := fun hz => by
        have h0 := congrArg BitVec.toNat hz; change (ncap <<< (4 : Nat)).toNat = _ at h0
        rw [hnewSz] at h0; simp at h0
      split
      · rename_i hz0; exact absurd hz0 hne0
      rintro np m2 (⟨rfl, _, hm2⟩ | ⟨regs2, newCap, bs', hgeom2, hnp0, _, hnewLe, _, _, _,
        hfit', hnoneNp, hbsLen', hpre', hm2⟩)
      · c0_hsteps; exact hOom m2 (by unfold aePsetStkMem; fperm hm2)
      · obtain ⟨hnePS', hliveNp, hpbWf', hliveEq⟩ :=
          aePLive_realloc hnePS hliveStk hpbWf hnoneNp
        rw [hliveEq] at hm2
        have hpwLen : (bytes64 (aePairWords stInit)).length = 16 * stInit.length := by
          rw [ae_bytes64_len, aePairWords_len]; omega
        have hnewLe' : 16 * (2 * cap.toNat + 2) ≤ newCap := by
          change (ncap <<< (4 : Nat)).toNat ≤ newCap at hnewLe; rwa [hnewSz] at hnewLe
        have hminGe :
            16 * stInit.length ≤ min stkCap (((cap <<< 1 + 2) <<< 4 : BitVec 64).toNat) := by
          rw [Nat.le_min]
          exact ⟨by omega, by change _ ≤ (ncap <<< (4 : Nat)).toNat; rw [hnewSz]; omega⟩
        have hbsEq : bs' = aePairBs stInit (bs'.drop (16 * stInit.length)) := by
          have h1 := congrArg (List.take (16 * stInit.length)) hpre'
          rw [List.take_take, Nat.min_eq_left hminGe, List.take_take, Nat.min_eq_left hminGe] at h1
          unfold aePairBs at h1 ⊢
          rw [List.take_append_of_le_length (by rw [hpwLen]; exact Nat.le_refl _)] at h1
          rw [← hpwLen, List.take_length] at h1
          rw [hpwLen] at h1
          conv => lhs; rw [← List.take_append_drop (16 * stInit.length) bs', h1]
        rw [hbsEq] at hm2; c0_hsteps
        exact hOk ncap np regs2 newCap (bs'.drop (16 * stInit.length)) m2
          ⟨SameRegionsGeom.trans hgeom hgeom2, hnp0, hnePS', hliveNp, hpbWf', hstLen,
            by rw [hncap]; omega, by rw [hncap]; omega, by omega,
            by rw [hncap]; exact hnewLe',
            by rw [List.length_drop, hbsLen']; omega, hfit'⟩
          (by rw [hncap]; omega) (by unfold aePsetStkMem; fperm hm2)
  · have hultF : cap.ult (top + 2#64) = false := by
      unfold BitVec.ult; rw [htopK]; exact decide_eq_false hgrow
    c0_hsteps; exact hOk cap stk regs1 stkCap tail1 m1 hwf0 (by omega) hm1

end

#assert_std3 AePsetBuf
#assert_std3 AePairWork
#assert_std3 aePairWords
#assert_std3 aePairBs
#assert_std3 aeForallPow3Sum
#assert_std3 aePLive
#assert_std3 aePsetMem
#assert_std3 aePsetWf
#assert_std3 aePsetStkWf
#assert_std3 aePsetStkMem
#assert_std3 AePsetBrkSt
#assert_std3 AePsetLoopSt
#assert_std3 aePairWords_len
#assert_std3 aePairWords_append
#assert_std3 aeForallPow3Sum_append
#assert_std3 aePsetStkWf_bsLen
#assert_std3 aePsetStkWf_upd
#assert_std3 aePLive_stk_some
#assert_std3 aePLive_erase_stk
#assert_std3 aePLive_realloc
#assert_std3 aePairBuf_eq
#assert_std3 aePairBuf_push_prep
#assert_std3 aePsetBuf_oom_cleanup
#assert_std3 aePsetBuf_stk_init_prep
#assert_std3 aePsetBuf_brk_wp
#assert_std3 aePsetBuf_pop_step
#assert_std3 aePsetBuf_insert_step
#assert_std3 aePairBufPush1Step
#assert_std3 aePairBufPush1StepAdd
#assert_std3 aePsetPairRealloc2

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2CapstoneWireInd2AlgExprPset
