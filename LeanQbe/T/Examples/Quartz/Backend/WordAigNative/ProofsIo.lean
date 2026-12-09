/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Backend.WordAigNative.ProofsCore
import LeanQbe.T.Logic.BytesUnaligned
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Rules
import LeanQbe.T.WPGenLemmas
import LeanQbe.T.FlatLemmas
import LeanQbe.T.OpsLemmas

/-!
# Structural & Slot/IO Separation-Logic WP Proofs (`Quartz.Backend.WordAigNative.ProofsIo`)

Proves the separation-logic WP specifications for the 5 structural & IO checkers in `wordAigMod`:
- `waCheckAigWf_wp` (`wa_check_aig_wf`)
- `waCheckInSlots_wp` (`wa_check_in_slots`)
- `waCheckRegSlots_wp` (`wa_check_reg_slots`)
- `waCheckOutSlots_wp` (`wa_check_out_slots`)
- `waCheckSlotsIo_wp` (`wa_check_slots_io`)

Plus the buffer well-formedness invariants (`WordBufWf`, `WitBufWf`) and the raw-to-`Aig` gate
bridges (`check*Raw_to_aig`) used by `Proofs.lean`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Backend.WordAigNative

open Std.ExtHashMap
open LeanQbe.T LeanQbe.T.ProofUtil LeanQbe.T.Native
open LeanQbe.T.Examples.Bitblast.Ref
open LeanQbe.T.Examples.Cec.ShardCoverNative

public section

/-! ## 1. Buffer Layout Invariants, Prefix Sums & Raw-to-`Aig` Gate Bridges -/

/-- Well-formed `WRD1` header + bounds + exact byte-length invariant. -/
@[expose] def WordBufWf (aigBs wordBs : List UInt8) : Prop :=
  32 ≤ wordBs.length ∧
  wordBs.length ≤ 2 ^ 64 ∧
  let nI := (rdU32At aigBs 4).toNat
  let nL := (rdU32At aigBs 8).toNat
  let nInS := (rdU32At wordBs 4).toNat
  let nRegS := (rdU32At wordBs 8).toNat
  let nSt := (rdU32At wordBs 12).toNat
  let nOutS := (rdU32At wordBs 16).toNat
  let nC := (rdU32At wordBs 20).toNat
  (rdU32At wordBs 24).toNat = nI ∧
  (rdU32At wordBs 28).toNat = nL ∧
  nInS < 0x1000000 ∧ nRegS < 0x1000000 ∧ nOutS < 0x1000000 ∧
  nSt < 0x1000000 ∧ nC < 0x10000000 ∧
  wordBs.length = wrdTotalBytes nInS nRegS nOutS nSt nC

/-- Well-formed `WAW1` header + slot-count + exact byte-length invariant. -/
@[expose] def WitBufWf (wordBs witBs : List UInt8) : Prop :=
  16 ≤ witBs.length ∧
  witBs.length ≤ 2 ^ 64 ∧
  let nInS := (rdU32At wordBs 4).toNat
  let nRegS := (rdU32At wordBs 8).toNat
  let nSt := (rdU32At wordBs 12).toNat
  let nSlots := (rdU32At witBs 4).toNat
  let nSL := (rdU32At witBs 8).toNat
  let nAux := (rdU32At witBs 12).toNat
  nSlots = nInS + nRegS + nSt ∧
  witBs.length = 16 + 12 * nSlots + 4 * nSL + 4 * nAux

/-- Prefix sum of `k` consecutive little-endian `u32` widths starting at `base`. -/
@[expose] def u32ArrSum (bs : List UInt8) (base : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => u32ArrSum bs base k + (rdU32At bs (base + 4 * k)).toNat

theorem u32ArrSum_eq_list_take_sum {bs : List UInt8} {base n : Nat} {ws : List Nat}
    (hL : ws.length = n)
    (hEq : ∀ k (hk : k < n), (rdU32At bs (base + 4 * k)).toNat = ws[k]'(by omega)) :
    ∀ k ≤ n, u32ArrSum bs base k = (ws.take k).sum := by
  intro k
  induction k with
  | zero => intro _; simp [u32ArrSum]
  | succ k ih =>
    intro hk
    have hkLt : k < ws.length := by omega
    rw [u32ArrSum, ih (by omega), hEq k (by omega), List.take_succ_eq_append_getElem hkLt,
      List.sum_append, List.sum_singleton]

theorem bv32_ule_eq (a b : UInt32) : a.toBitVec.ule b.toBitVec = decide (a.toNat ≤ b.toNat) := by
  simp [BitVec.ule, UInt32.toNat_toBitVec]

theorem trunc_ofNat_2mul (x : Nat) (hx : 2 * x < 2 ^ 32) :
    BitVec.setWidth 32 (BitVec.ofNat 64 (2 * x)) = (UInt32.ofNat (2 * x)).toBitVec := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, UInt32.toNat_toBitVec]
  change (2 * x) % 2 ^ 64 % 2 ^ 32 = (2 * x) % 2 ^ 32
  rw [Nat.mod_eq_of_lt (by omega : 2 * x < 2 ^ 64)]

theorem checkAndRaw_to_aig {aigBs : List UInt8} {g : Aig}
    (hMag : rdU32At aigBs 0 = wag1Magic)
    (hA : g.A = (rdU32At aigBs 4).toNat + (rdU32At aigBs 8).toNat)
    (hSz : g.nodes.size = (rdU32At aigBs 16).toNat)
    (hNd : ∀ i (hi : i < (rdU32At aigBs 16).toNat),
      g.nodes[i]'(by omega) = (rdU32At aigBs (20 + 8 * i), rdU32At aigBs (20 + 8 * i + 4)))
    {res a b : UInt32} (h : CheckAndRaw aigBs res a b) :
    CheckAndLit g res a b := by
  dsimp only [CheckAndRaw] at h
  rw [aigHdrAtoms_wag1 hMag, aigHdrGates_wag1 hMag] at h
  dsimp only [CheckAndLit]
  refine ⟨by rw [hA, hSz]; exact h.1, by rw [hA, hSz]; exact h.2.1, ?_⟩
  have hb := h.2.2
  by_cases h0 : a = 0 ∨ b = 0
  · simp only [h0, ↓reduceIte] at hb ⊢; exact hb
  · simp only [h0, ↓reduceIte] at hb ⊢
    by_cases ha1 : a = 1
    · simp only [ha1, ↓reduceIte] at hb ⊢; exact hb
    · simp only [ha1, ↓reduceIte] at hb ⊢
      by_cases hb1 : b = 1
      · simp only [hb1, ↓reduceIte] at hb ⊢; exact hb
      · simp only [hb1, ↓reduceIte] at hb ⊢
        by_cases hab : a = b
        · simp only [hab, ↓reduceIte] at hb ⊢; exact hb
        · simp only [hab, ↓reduceIte] at hb ⊢
          by_cases hinv : a = (b ^^^ 1)
          · simp only [hinv, ↓reduceIte] at hb ⊢; exact hb
          · simp only [hinv, ↓reduceIte] at hb ⊢
            rcases hb with ⟨heven, hge, hlt, hpair⟩
            have hidx : (res >>> 1).toNat - (g.A + 1) < (rdU32At aigBs 16).toNat := by
              rw [hA]; omega
            refine ⟨heven, by rw [hA]; exact hge, by omega, ?_⟩
            rw [hNd _ hidx]; simpa [← hA] using hpair

theorem checkOrRaw_to_aig {aigBs : List UInt8} {g : Aig}
    (hMag : rdU32At aigBs 0 = wag1Magic)
    (hA : g.A = (rdU32At aigBs 4).toNat + (rdU32At aigBs 8).toNat)
    (hSz : g.nodes.size = (rdU32At aigBs 16).toNat)
    (hNd : ∀ i (hi : i < (rdU32At aigBs 16).toNat),
      g.nodes[i]'(by omega) = (rdU32At aigBs (20 + 8 * i), rdU32At aigBs (20 + 8 * i + 4)))
    {res a b : UInt32} (h : CheckOrRaw aigBs res a b) :
    CheckOrLit g res a b :=
  checkAndRaw_to_aig hMag hA hSz hNd h

theorem checkXorRaw_to_aig {aigBs : List UInt8} {g : Aig}
    (hMag : rdU32At aigBs 0 = wag1Magic)
    (hA : g.A = (rdU32At aigBs 4).toNat + (rdU32At aigBs 8).toNat)
    (hSz : g.nodes.size = (rdU32At aigBs 16).toNat)
    (hNd : ∀ i (hi : i < (rdU32At aigBs 16).toNat),
      g.nodes[i]'(by omega) = (rdU32At aigBs (20 + 8 * i), rdU32At aigBs (20 + 8 * i + 4)))
    {res a b w1 w2 : UInt32} (h : CheckXorRaw aigBs res a b w1 w2) :
    CheckXorLit g res a b w1 w2 :=
  ⟨checkAndRaw_to_aig hMag hA hSz hNd h.1, checkAndRaw_to_aig hMag hA hSz hNd h.2.1,
   checkAndRaw_to_aig hMag hA hSz hNd h.2.2⟩

theorem checkIteRaw_to_aig {aigBs : List UInt8} {g : Aig}
    (hMag : rdU32At aigBs 0 = wag1Magic)
    (hA : g.A = (rdU32At aigBs 4).toNat + (rdU32At aigBs 8).toNat)
    (hSz : g.nodes.size = (rdU32At aigBs 16).toNat)
    (hNd : ∀ i (hi : i < (rdU32At aigBs 16).toNat),
      g.nodes[i]'(by omega) = (rdU32At aigBs (20 + 8 * i), rdU32At aigBs (20 + 8 * i + 4)))
    {res c t f w1 w2 : UInt32} (h : CheckIteRaw aigBs res c t f w1 w2) :
    CheckIteLit g res c t f w1 w2 := by
  rcases h with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
  · rw [aigHdrAtoms_wag1 hMag, aigHdrGates_wag1 hMag] at h3
    exact Or.inl ⟨h1, h2, by rw [hA, hSz]; exact h3⟩
  · exact Or.inr ⟨checkAndRaw_to_aig hMag hA hSz hNd h1, checkAndRaw_to_aig hMag hA hSz hNd h2,
      checkOrRaw_to_aig hMag hA hSz hNd h3⟩

theorem checkFaRaw_to_aig {aigBs : List UInt8} {g : Aig}
    (hMag : rdU32At aigBs 0 = wag1Magic)
    (hA : g.A = (rdU32At aigBs 4).toNat + (rdU32At aigBs 8).toNat)
    (hSz : g.nodes.size = (rdU32At aigBs 16).toNat)
    (hNd : ∀ i (hi : i < (rdU32At aigBs 16).toNat),
      g.nodes[i]'(by omega) = (rdU32At aigBs (20 + 8 * i), rdU32At aigBs (20 + 8 * i + 4)))
    {sum cout a b cin w1 w2 axb w3 w4 ab cAxb : UInt32}
    (h : CheckFaRaw aigBs sum cout a b cin w1 w2 axb w3 w4 ab cAxb) :
    CheckFaLit g sum cout a b cin w1 w2 axb w3 w4 ab cAxb :=
  ⟨checkXorRaw_to_aig hMag hA hSz hNd h.1, checkXorRaw_to_aig hMag hA hSz hNd h.2.1,
   checkAndRaw_to_aig hMag hA hSz hNd h.2.2.1, checkAndRaw_to_aig hMag hA hSz hNd h.2.2.2.1,
   checkOrRaw_to_aig hMag hA hSz hNd h.2.2.2.2⟩

/-! ## 2. `wa_check_aig_wf` Specification & WP Proof -/

@[expose] def AigTopoWfRaw (aigBs : List UInt8) : Prop :=
  let nI := (rdU32At aigBs 4).toNat
  let nL := (rdU32At aigBs 8).toNat
  let nO := (rdU32At aigBs 12).toNat
  let nG := (rdU32At aigBs 16).toNat
  (∀ i < nG,
    let gl := rdU32At aigBs (20 + 8 * i)
    let gr := rdU32At aigBs (20 + 8 * i + 4)
    (gl >>> 1).toNat < nI + nL + 1 + i ∧
    (gr >>> 1).toNat < nI + nL + 1 + i ∧
    gl.toNat ≤ gr.toNat) ∧
  (∀ i < nL, (rdU32At aigBs (20 + 8 * nG + 4 * i) >>> 1).toNat < nI + nL + 1 + nG) ∧
  (∀ i < nO, (rdU32At aigBs (20 + 8 * nG + 4 * nL + 4 * i) >>> 1).toNat < nI + nL + 1 + nG)

@[expose] def waCheckAigWfSpec : Spec [i64] [i64] :=
  fun (aig, ()) m Q _ =>
    ∃ (aigBs : List UInt8) (R : Mem 64 → Prop),
      AigBufWf aigBs ∧
      (Eq (aigBs.At aig) ⋆ R) m ∧
      (∀ rc : BitVec 64, (rc = 0#64 ∨ (rc = 1#64 ∧ AigTopoWfRaw aigBs)) → Q (rc, ()) m)

/-- Reusable WP helper for a simple literal-boundedness loop over `count` consecutive `u32`s at
`baseOff`. -/
private theorem wp_check_lit_array_loop {Γ : Env} {Q : Post [i64]} {X : XPost}
    {m : Mem 64} {aig basePtr : BitVec 64} {aigBs : List UInt8} {R : Mem 64 → Prop}
    {baseOff count lim : Nat} {k : Tup Val [] → Expr Val Cont [i64]}
    (hbase : basePtr = aig + BitVec.ofNat 64 baseOff)
    (hcountPos : 0 < count) (hcount64 : count < 2 ^ 64) (hlim64 : lim < 2 ^ 64)
    (hfit : baseOff + 4 * count ≤ aigBs.length) (h64 : aigBs.length ≤ 2 ^ 64)
    (hm : (Eq (aigBs.At aig) ⋆ R) m)
    (hFail : Q (0#64, ()) m)
    (hDone : (∀ j < count, (rdU32At aigBs (baseOff + 4 * j) >>> 1).toNat < lim) →
      wp Γ Q X (k ()) m) :
    wp Γ Q X
      (Expr.group (sig := [[]]) (fun _ => Blocks.cons k Blocks.nil) fun Js =>
        Expr.group (sig := [[i64]])
          (fun Js_1 =>
            Blocks.cons
              (fun p =>
                Expr.let_ (⟨OpCode.shl i64, (Arg.var p.1, Arg.imm 2, ())⟩ : Op Val [i64]) fun p_1 =>
                Expr.let_ (⟨OpCode.add i64,
                  (Arg.var basePtr, Arg.var p_1.1, ())⟩ : Op Val [i64]) fun p_2 =>
                Expr.load i32 (Arg.var p_2.1) fun v =>
                Expr.let_ (⟨OpCode.lshr i32, (Arg.var v, Arg.imm 1, ())⟩ : Op Val [i32]) fun p_3 =>
                Expr.let_ (⟨OpCode.zext 32 64, (Arg.var p_3.1, ())⟩ : Op Val [i64]) fun p_4 =>
                Expr.let_ (⟨OpCode.cmp CmpOp.ult i64 Ty.bool (by decide),
                  (Arg.var p_4.1, Arg.var (BitVec.ofNat 64 lim), ())⟩ : Op Val [Ty.bool]) fun p_5 =>
                Expr.jnz (Arg.var p_5.1)
                  (Expr.let_ (⟨OpCode.add i64, (Arg.var p.1, Arg.imm 1, ())⟩ : Op Val [i64])
                    fun p_6 =>
                   Expr.let_ (⟨OpCode.cmp CmpOp.ult i64 Ty.bool (by decide),
                     (Arg.var p_6.1, Arg.var (BitVec.ofNat 64 count), ())⟩ : Op Val [Ty.bool])
                     fun p_7 =>
                   Expr.jnz (Arg.var p_7.1)
                     (Expr.jump Js_1.1 (Arg.var p_6.1, ()))
                     (Expr.jump Js.1 ()))
                  (Expr.ret (Arg.imm 0, ())))
              Blocks.nil)
          fun Js => Expr.jump Js.1 (Arg.imm 0, ())) m := by
  subst hbase
  refine wp_loop_break_group
    (fun () mEnd => m = mEnd ∧ ∀ j < count, (rdU32At aigBs (baseOff + 4 * j) >>> 1).toNat < lim)
    (fun rem (jv, ()) mL =>
      ∃ j : Nat, j < count ∧ rem = count - j ∧ jv = BitVec.ofNat 64 j ∧ m = mL ∧
      ∀ r < j, (rdU32At aigBs (baseOff + 4 * r) >>> 1).toNat < lim)
    (fun _ () mEnd ⟨hmEnd, hAll⟩ => by
      rcases hmEnd with rfl; dsimp only [Blocks.get_here]; exact hDone hAll)
    ?_
    (fun _ L _ hL => by
      t_wp_unfold
      exact hL count (0, ()) m ⟨0, hcountPos, by omega, rfl, rfl,
        fun r hr => absurd hr (Nat.not_lt_zero r)⟩)
  rintro B L rem ⟨jv, ⟨⟩⟩ mL hB hL ⟨j, hjLt, hrem, rfl, rfl, hInv⟩
  dsimp only [Blocks.get_here]; t_wp_unfold
  rw [show (BitVec.ofNat 64 j <<< 2) = BitVec.ofNat 64 (4 * j) by
        simpa [Nat.mul_comm] using bv64_shl_nat (n := j) (s := 2) (by omega),
      bv64_add_ofNat aig (by omega : baseOff + 4 * j < 2 ^ 64)]
  refine ⟨_, loadVal_u32_At (off := baseOff + 4 * j) (by omega) h64 hm, ?_⟩
  let lv := rdU32At aigBs (baseOff + 4 * j)
  rw [bv32_ushr1_eq lv, extuw_toBitVec (lv >>> 1)]
  have hlvLt : (lv >>> 1).toNat < 2 ^ 32 := (lv >>> 1).toNat_lt
  rw [bv64_ult_ofNat (by omega) hlim64]
  refine ⟨fun hok => ?_, fun _ => hFail⟩
  have hokN : (lv >>> 1).toNat < lim := of_decide_eq_true hok
  rw [bv64_ofNat_add_lit j 1 (by omega), bv64_ult_ofNat (by omega) hcount64]
  have hInv' : ∀ r < j + 1, (rdU32At aigBs (baseOff + 4 * r) >>> 1).toNat < lim := by
    intro r hr; by_cases hrj : r < j
    · exact hInv r hrj
    · have hreq : r = j := by omega
      subst hreq; exact hokN
  refine ⟨fun hmore => hL (count - (j + 1)) _ _ (by have := of_decide_eq_true hmore; omega)
      ⟨j + 1, of_decide_eq_true hmore, rfl, rfl, rfl, hInv'⟩,
    fun hdone => ?_⟩
  have hjeq : j + 1 = count := by have := of_decide_eq_false hdone; omega
  exact hB () _ ⟨rfl, hjeq ▸ hInv'⟩

theorem waCheckAigWf_wp (Γ : Env) :
    ∀ xs m Q X, waCheckAigWfSpec xs m Q X → Func.wp Γ waCheckAigWfBody xs m Q X := by
  rintro ⟨aig, ⟨⟩⟩ m Q X ⟨aigBs, R, hWf, hm, hQ⟩
  rcases hWf with ⟨h20, h64, hTot, hOBd, hLen, _⟩
  let nI := (rdU32At aigBs 4).toNat
  let nL := (rdU32At aigBs 8).toNat
  let nO := (rdU32At aigBs 12).toNat
  let nG := (rdU32At aigBs 16).toNat
  let nAtoms := nI + nL + 1
  let total := nAtoms + nG
  dsimp only [Func.wp, waCheckAigWfBody]; t_wp_unfold
  refine ⟨_, loadVal_u32_At (off := 4) (by omega) h64 hm, ?_⟩
  refine ⟨_, loadVal_u32_At (off := 8) (by omega) h64 hm, ?_⟩
  refine ⟨_, loadVal_u32_At (off := 12) (by omega) h64 hm, ?_⟩
  refine ⟨_, loadVal_u32_At (off := 16) (by omega) h64 hm, ?_⟩
  simp only [extuw_toBitVec]
  rw [bv64_ofNat_add (by omega : nI + nL < 2 ^ 64),
    bv64_ofNat_add_lit (nI + nL) 1 (by omega),
    bv64_ofNat_add (by omega : nAtoms + nG < 2 ^ 64)]
  by_cases hg0 : nG = 0
  · refine ⟨fun _ => ?_, fun hne => absurd (congrArg (BitVec.ofNat 64) hg0) hne⟩
    have hg0' : (rdU32At aigBs 16).toNat = 0 := hg0
    by_cases hl0 : nL = 0
    · refine ⟨fun _ => ?_, fun hne => absurd (congrArg (BitVec.ofNat 64) hl0) hne⟩
      by_cases ho0 : nO = 0
      · refine ⟨fun _ => hQ 1#64 (Or.inr ⟨rfl, fun i hi => by omega,
            fun i hi => by omega, fun i hi => by omega⟩),
          fun hne => absurd (congrArg (BitVec.ofNat 64) ho0) hne⟩
      · have hoNe : BitVec.ofNat 64 nO ≠ 0#64 := fun h =>
          ho0 ((bv64_ofNat_eq_lit_iff (by omega) (by decide)).mp h)
        refine ⟨fun h => absurd h hoNe, fun _ => ?_⟩
        exact wp_check_lit_array_loop (baseOff := 20) (count := nO) (lim := total) rfl
          (by omega) (by omega) (by omega) (by omega) h64 hm (hQ 0#64 (Or.inl rfl))
          (fun hOuts => by
            t_wp_unfold
            exact hQ 1#64 (Or.inr ⟨rfl, fun i hi => by omega, fun i hi => by omega,
              fun i hi => by simpa [total, nAtoms, nG, nL, hg0', hl0] using hOuts i hi⟩))
    · have hlNe : BitVec.ofNat 64 nL ≠ 0#64 := fun h =>
        hl0 ((bv64_ofNat_eq_lit_iff (by omega) (by decide)).mp h)
      refine ⟨fun h => absurd h hlNe, fun _ => ?_⟩
      exact wp_check_lit_array_loop (baseOff := 20) (count := nL) (lim := total) rfl
        (by omega) (by omega) (by omega) (by omega) h64 hm (hQ 0#64 (Or.inl rfl))
        (fun hNext => by
          t_wp_unfold
          rw [show (BitVec.ofNat 64 nL <<< 2) = BitVec.ofNat 64 (4 * nL) by
                simpa [Nat.mul_comm] using bv64_shl_nat (n := nL) (s := 2) (by omega),
              bv64_lit_add aig 20 (4 * nL) (by omega)]
          by_cases ho0 : nO = 0
          · refine ⟨fun _ => hQ 1#64 (Or.inr ⟨rfl, fun i hi => by omega,
                fun i hi => by simpa [total, nAtoms, nG, hg0'] using hNext i hi,
                fun i hi => by omega⟩),
              fun hne => absurd (congrArg (BitVec.ofNat 64) ho0) hne⟩
          · have hoNe : BitVec.ofNat 64 nO ≠ 0#64 := fun h =>
              ho0 ((bv64_ofNat_eq_lit_iff (by omega) (by decide)).mp h)
            refine ⟨fun h => absurd h hoNe, fun _ => ?_⟩
            exact wp_check_lit_array_loop (baseOff := 20 + 4 * nL) (count := nO) (lim := total) rfl
              (by omega) (by omega) (by omega) (by omega) h64 hm (hQ 0#64 (Or.inl rfl))
              (fun hOuts => by
                t_wp_unfold
                exact hQ 1#64 (Or.inr ⟨rfl, fun i hi => by omega,
                  fun i hi => by simpa [total, nAtoms, nG, hg0'] using hNext i hi,
                  fun i hi => by simpa [total, nAtoms, nG, nL, hg0'] using hOuts i hi⟩)))
  · have hgNe : BitVec.ofNat 64 nG ≠ 0#64 := fun h =>
      hg0 ((bv64_ofNat_eq_lit_iff (by omega) (by decide)).mp h)
    refine ⟨fun h => absurd h hgNe, fun _ => ?_⟩
    let gateProp (k : Nat) : Prop :=
      ∀ i < k,
        let gl := rdU32At aigBs (20 + 8 * i)
        let gr := rdU32At aigBs (20 + 8 * i + 4)
        (gl >>> 1).toNat < nAtoms + i ∧ (gr >>> 1).toNat < nAtoms + i ∧ gl.toNat ≤ gr.toNat
    refine wp_loop_break_group
      (fun () mEnd => m = mEnd ∧ gateProp nG)
      (fun rem (iv, ()) mL =>
        ∃ i : Nat, i < nG ∧ rem = nG - i ∧ iv = BitVec.ofNat 64 i ∧ m = mL ∧ gateProp i)
      (fun _ () mEnd ⟨hmEnd, hGates⟩ => by
        rcases hmEnd with rfl; dsimp only [Blocks.get_here]; t_wp_unfold
        rw [bv64_8mul_toNat (by omega : nG < 2 ^ 64),
          bv64_lit_add aig 20 (8 * nG) (by omega),
          show (BitVec.ofNat 64 nL <<< 2) = BitVec.ofNat 64 (4 * nL) by
            simpa [Nat.mul_comm] using bv64_shl_nat (n := nL) (s := 2) (by omega),
          bv64_add_ofNat aig (by omega : 20 + 8 * nG + 4 * nL < 2 ^ 64)]
        by_cases hl0 : nL = 0
        · refine ⟨fun _ => ?_, fun hne => absurd (congrArg (BitVec.ofNat 64) hl0) hne⟩
          by_cases ho0 : nO = 0
          · refine ⟨fun _ => hQ 1#64 (Or.inr ⟨rfl, hGates, fun i hi => by omega,
                fun i hi => by omega⟩),
              fun hne => absurd (congrArg (BitVec.ofNat 64) ho0) hne⟩
          · have hoNe : BitVec.ofNat 64 nO ≠ 0#64 := fun h =>
              ho0 ((bv64_ofNat_eq_lit_iff (by omega) (by decide)).mp h)
            refine ⟨fun h => absurd h hoNe, fun _ => ?_⟩
            exact wp_check_lit_array_loop (baseOff := 20 + 8 * nG + 4 * nL) (count := nO)
              (lim := total) rfl (by omega) (by omega) (by omega) (by omega) h64 hm
              (hQ 0#64 (Or.inl rfl))
              (fun hOuts => by
                t_wp_unfold; exact hQ 1#64 (Or.inr ⟨rfl, hGates, fun i hi => by omega, hOuts⟩))
        · have hlNe : BitVec.ofNat 64 nL ≠ 0#64 := fun h =>
            hl0 ((bv64_ofNat_eq_lit_iff (by omega) (by decide)).mp h)
          refine ⟨fun h => absurd h hlNe, fun _ => ?_⟩
          exact wp_check_lit_array_loop (baseOff := 20 + 8 * nG) (count := nL) (lim := total) rfl
            (by omega) (by omega) (by omega) (by omega) h64 hm (hQ 0#64 (Or.inl rfl))
            (fun hNext => by
              t_wp_unfold
              by_cases ho0 : nO = 0
              · refine ⟨fun _ => hQ 1#64 (Or.inr ⟨rfl, hGates, hNext, fun i hi => by omega⟩),
                  fun hne => absurd (congrArg (BitVec.ofNat 64) ho0) hne⟩
              · have hoNe : BitVec.ofNat 64 nO ≠ 0#64 := fun h =>
                  ho0 ((bv64_ofNat_eq_lit_iff (by omega) (by decide)).mp h)
                refine ⟨fun h => absurd h hoNe, fun _ => ?_⟩
                exact wp_check_lit_array_loop (baseOff := 20 + 8 * nG + 4 * nL) (count := nO)
                  (lim := total) rfl (by omega) (by omega) (by omega) (by omega) h64 hm
                  (hQ 0#64 (Or.inl rfl))
                  (fun hOuts => by
                    t_wp_unfold; exact hQ 1#64 (Or.inr ⟨rfl, hGates, hNext, hOuts⟩))))
      ?_
      (fun _ L _ hL => by
        t_wp_unfold
        exact hL nG (0, ()) m ⟨0, by omega, by omega, rfl, rfl,
          fun i hi => absurd hi (Nat.not_lt_zero i)⟩)
    rintro B L rem ⟨iv, ⟨⟩⟩ mL hB hL ⟨i, hiLt, hrem, rfl, rfl, hInv⟩
    dsimp only [Blocks.get_here]; t_wp_unfold
    rw [bv64_8mul_toNat (by omega : i < 2 ^ 64), bv64_lit_add aig 20 (8 * i) (by omega)]
    refine ⟨_, loadVal_u32_At (off := 20 + 8 * i) (by omega) h64 hm, ?_⟩
    rw [bv64_add_lit aig (20 + 8 * i) 4 (by omega)]
    refine ⟨_, loadVal_u32_At (off := 20 + 8 * i + 4) (by omega) h64 hm, ?_⟩
    let gl := rdU32At aigBs (20 + 8 * i)
    let gr := rdU32At aigBs (20 + 8 * i + 4)
    rw [bv64_ofNat_add (by omega : nAtoms + i < 2 ^ 64),
      bv32_ushr1_eq gl, extuw_toBitVec (gl >>> 1),
      bv32_ushr1_eq gr, extuw_toBitVec (gr >>> 1)]
    have hglLt : (gl >>> 1).toNat < 2 ^ 32 := (gl >>> 1).toNat_lt
    have hgrLt : (gr >>> 1).toNat < 2 ^ 32 := (gr >>> 1).toNat_lt
    rw [bv64_ult_ofNat (by omega) (by omega)]
    refine ⟨fun hlOk => ?_, fun _ => hQ 0#64 (Or.inl rfl)⟩
    have hlBd : (gl >>> 1).toNat < nAtoms + i := of_decide_eq_true hlOk
    rw [bv64_ult_ofNat (by omega) (by omega)]
    refine ⟨fun hrOk => ?_, fun _ => hQ 0#64 (Or.inl rfl)⟩
    have hrBd : (gr >>> 1).toNat < nAtoms + i := of_decide_eq_true hrOk
    rw [bv32_ule_eq gl gr]
    refine ⟨fun hsOk => ?_, fun _ => hQ 0#64 (Or.inl rfl)⟩
    have hsLe : gl.toNat ≤ gr.toNat := of_decide_eq_true hsOk
    rw [bv64_ofNat_add_lit i 1 (by omega), bv64_ult_ofNat (by omega) (by omega)]
    have hInv' : gateProp (i + 1) := by
      intro r hr; by_cases hri : r < i
      · exact hInv r hri
      · have hreq : r = i := by omega
        subst hreq; exact ⟨hlBd, hrBd, hsLe⟩
    refine ⟨fun hmore => hL (nG - (i + 1)) _ _ (by have := of_decide_eq_true hmore; omega)
        ⟨i + 1, of_decide_eq_true hmore, rfl, rfl, rfl, hInv'⟩,
      fun hdone => ?_⟩
    have hieq : i + 1 = nG := by have := of_decide_eq_false hdone; omega
    exact hB () _ ⟨rfl, hieq ▸ hInv'⟩

/-! ## 3. `wa_check_in_slots`, `wa_check_reg_slots`, `wa_check_out_slots`, `wa_check_slots_io` -/

@[expose] def InSlotsOkRaw (aigBs wordBs witBs : List UInt8) : Prop :=
  let nI := (rdU32At aigBs 4).toNat
  let nInS := (rdU32At wordBs 4).toNat
  let nSlots := (rdU32At witBs 4).toNat
  let nSL := (rdU32At witBs 8).toNat
  u32ArrSum wordBs wrdInWOff nInS = nI ∧
  ∀ k < nInS,
    let w := (rdU32At wordBs (wrdInWOff + 4 * k)).toNat
    let off := (rdU32At witBs (16 + 12 * k)).toNat
    (rdU32At witBs (16 + 12 * k + 4)).toNat = w ∧
    off + w ≤ nSL ∧
    ∀ j < w,
      rdU32At witBs (16 + 12 * nSlots + 4 * (off + j)) =
        UInt32.ofNat (2 * (1 + u32ArrSum wordBs wrdInWOff k + j))

@[expose] def waCheckInSlotsSpec : Spec [i64, i64, i64] [i64] :=
  fun (aig, word, wit, ()) m Q _ =>
    ∃ (aigBs wordBs witBs : List UInt8) (R : Mem 64 → Prop),
      AigBufWf aigBs ∧ WordBufWf aigBs wordBs ∧ WitBufWf wordBs witBs ∧
      (Eq (aigBs.At aig) ⋆ Eq (wordBs.At word) ⋆ Eq (witBs.At wit) ⋆ R) m ∧
      (∀ rc : BitVec 64,
        (rc = 0#64 ∨ (rc = 1#64 ∧ InSlotsOkRaw aigBs wordBs witBs)) → Q (rc, ()) m)

theorem waCheckInSlots_wp (Γ : Env) :
    ∀ xs m Q X, waCheckInSlotsSpec xs m Q X → Func.wp Γ waCheckInSlotsBody xs m Q X := by
  rintro ⟨aig, word, wit, ⟨⟩⟩ m Q X ⟨aigBs, wordBs, witBs, R, hAWf, hWWf, hWitWf, hm, hQ⟩
  have hmA : (Eq (aigBs.At aig) ⋆ (Eq (wordBs.At word) ⋆ Eq (witBs.At wit) ⋆ R)) m := sep_ac hm
  have hmW : (Eq (wordBs.At word) ⋆ (Eq (aigBs.At aig) ⋆ Eq (witBs.At wit) ⋆ R)) m := sep_ac hm
  have hmWit : (Eq (witBs.At wit) ⋆ (Eq (aigBs.At aig) ⋆ Eq (wordBs.At word) ⋆ R)) m := sep_ac hm
  rcases hAWf with ⟨hA20, hA64, hATot, hAOBd, hALen, _⟩
  rcases hWWf with ⟨hW32, hW64, _, _, hInSBd, hRegSBd, hOutSBd, hStBd, hCBd, hWLen⟩
  rcases hWitWf with ⟨hWit16, hWit64, hSlotsEq, hWitLen⟩
  let nI := (rdU32At aigBs 4).toNat
  let nInS := (rdU32At wordBs 4).toNat
  let nSlots := (rdU32At witBs 4).toNat
  let nSL := (rdU32At witBs 8).toNat
  dsimp only [Func.wp, waCheckInSlotsBody]; t_wp_unfold
  refine ⟨_, loadVal_u32_At (off := 4) (by omega) hA64 hmA, ?_⟩
  refine ⟨_, loadVal_u32_At (off := 4) (by omega) hW64 hmW, ?_⟩
  simp only [extuw_toBitVec]
  by_cases h0 : nInS = 0
  · refine ⟨fun _ => ?_, fun hne => absurd (congrArg (BitVec.ofNat 64) h0) hne⟩
    split
    · rename_i hi0
      have hi0N : nI = 0 := (bv64_ofNat_eq_lit_iff (by omega) (by decide)).mp hi0
      exact hQ 1#64 (Or.inr ⟨rfl, by
        dsimp only [InSlotsOkRaw]; rw [show (rdU32At wordBs 4).toNat = 0 from h0]
        exact ⟨by simp [u32ArrSum]; exact hi0N.symm, fun k hk => by omega⟩⟩)
    · exact hQ 0#64 (Or.inl rfl)
  · have hNe : BitVec.ofNat 64 nInS ≠ 0#64 := fun h =>
      h0 ((bv64_ofNat_eq_lit_iff (by omega) (by decide)).mp h)
    refine ⟨fun h => absurd h hNe, fun _ => ?_⟩
    refine ⟨_, loadVal_u32_At (off := 4) (by omega) hWit64 hmWit, ?_⟩
    refine ⟨_, loadVal_u32_At (off := 8) (by omega) hWit64 hmWit, ?_⟩
    simp only [extuw_toBitVec]
    rw [bv64_mul_lit nSlots 12 (by omega) (by omega) (by decide),
      show nSlots * 12 = 12 * nSlots by omega,
      bv64_lit_add wit 16 (12 * nSlots) (by omega)]
    let slotProp (kLim : Nat) : Prop :=
      ∀ k < kLim,
        let w := (rdU32At wordBs (wrdInWOff + 4 * k)).toNat
        let off := (rdU32At witBs (16 + 12 * k)).toNat
        (rdU32At witBs (16 + 12 * k + 4)).toNat = w ∧
        off + w ≤ nSL ∧
        ∀ j < w,
          rdU32At witBs (16 + 12 * nSlots + 4 * (off + j)) =
            UInt32.ofNat (2 * (1 + u32ArrSum wordBs wrdInWOff k + j))
    refine wp_loop_break_group
      (fun (endB, ()) mEnd =>
        m = mEnd ∧ endB = BitVec.ofNat 64 (u32ArrSum wordBs wrdInWOff nInS) ∧
        u32ArrSum wordBs wrdInWOff nInS ≤ nI ∧ slotProp nInS)
      (fun rem (kv, bitv, ()) mL =>
        ∃ k : Nat, k < nInS ∧ rem = nInS - k ∧ kv = BitVec.ofNat 64 k ∧ m = mL ∧
        bitv = BitVec.ofNat 64 (u32ArrSum wordBs wrdInWOff k) ∧
        u32ArrSum wordBs wrdInWOff k ≤ nI ∧ slotProp k)
      (fun _ (endB, ()) mEnd ⟨hmEnd, hendB, hendLe, hAll⟩ => by
        rcases hmEnd with rfl; subst hendB; dsimp only [Blocks.get_here]; t_wp_unfold
        split
        · rename_i hsumEq
          have hsumN : u32ArrSum wordBs wrdInWOff nInS = nI :=
            (bv64_ofNat_eq_iff (by omega) (by omega)).mp hsumEq
          exact hQ 1#64 (Or.inr ⟨rfl, hsumN, hAll⟩)
        · exact hQ 0#64 (Or.inl rfl))
      ?_
      (fun _ L _ hL => by
        t_wp_unfold
        exact hL nInS (0, 0, ()) m ⟨0, by omega, by omega, rfl, rfl, by simp [u32ArrSum],
          by simp [u32ArrSum], fun k hk => absurd hk (Nat.not_lt_zero k)⟩)
    rintro B L rem ⟨kv, bitv, ⟨⟩⟩ mL hB hL ⟨k, hkLt, hrem, rfl, rfl, rfl, hBitLe, hInv⟩
    dsimp only [Blocks.get_here]; t_wp_unfold
    rw [show (BitVec.ofNat 64 k <<< 2) = BitVec.ofNat 64 (4 * k) by
          simpa [Nat.mul_comm] using bv64_shl_nat (n := k) (s := 2) (by omega),
        bv64_lit_add word 32 (4 * k) (by omega)]
    have hwInFit : 32 + 4 * k + 4 ≤ wordBs.length := by
      unfold wrdTotalBytes wrdConstOff wrdOutSOff wrdNextOff wrdStmtOff at hWLen; omega
    refine ⟨_, loadVal_u32_At (off := 32 + 4 * k) hwInFit hW64 hmW, ?_⟩
    rw [bv64_mul_lit k 12 (by omega) (by omega) (by decide), show k * 12 = 12 * k by omega,
        bv64_lit_add wit 16 (12 * k) (by omega)]
    refine ⟨_, loadVal_u32_At (off := 16 + 12 * k) (by omega) hWit64 hmWit, ?_⟩
    rw [bv64_add_lit wit (16 + 12 * k) 4 (by omega)]
    refine ⟨_, loadVal_u32_At (off := 16 + 12 * k + 4) (by omega) hWit64 hmWit, ?_⟩
    simp only [extuw_toBitVec]
    let w := (rdU32At wordBs (32 + 4 * k)).toNat
    let off := (rdU32At witBs (16 + 12 * k)).toNat
    let sw := (rdU32At witBs (16 + 12 * k + 4)).toNat
    have hwLt32 : w < 2 ^ 32 := (rdU32At wordBs (32 + 4 * k)).toNat_lt
    have hoffLt32 : off < 2 ^ 32 := (rdU32At witBs (16 + 12 * k)).toNat_lt
    have hswLt32 : sw < 2 ^ 32 := (rdU32At witBs (16 + 12 * k + 4)).toNat_lt
    have hnSLLt32 : nSL < 2 ^ 32 := (rdU32At witBs 8).toNat_lt
    refine ⟨fun hwEq => ?_, fun _ => hQ 0#64 (Or.inl rfl)⟩
    have hwEqN : sw = w := (bv64_ofNat_eq_iff (by omega) (by omega)).mp hwEq
    rw [bv64_ofNat_add (by omega : off + w < 2 ^ 64), bv64_ule_ofNat (by omega) (by omega)]
    refine ⟨fun hoFit => ?_, fun _ => hQ 0#64 (Or.inl rfl)⟩
    have hoFitN : off + w ≤ nSL := of_decide_eq_true hoFit
    let bit := u32ArrSum wordBs wrdInWOff k
    rw [bv64_ofNat_add (by omega : bit + w < 2 ^ 64), bv64_ule_ofNat (by omega) (by omega)]
    refine ⟨fun hbFit => ?_, fun _ => hQ 0#64 (Or.inl rfl)⟩
    have hbFitN : bit + w ≤ nI := of_decide_eq_true hbFit
    have hSumNext : u32ArrSum wordBs wrdInWOff (k + 1) = bit + w := rfl
    have hFinishSlot : (∀ j < w,
        rdU32At witBs (16 + 12 * nSlots + 4 * (off + j)) =
          UInt32.ofNat (2 * (1 + bit + j))) →
        (BitVec.ofNat 64 k + 1).ult (BitVec.ofNat 64 nInS) = true ∧
          L (BitVec.ofNat 64 k + 1, BitVec.ofNat 64 (bit + w), ()) m ∨
        (BitVec.ofNat 64 k + 1).ult (BitVec.ofNat 64 nInS) = false ∧
          B (BitVec.ofNat 64 (bit + w), ()) m := by
      intro hBits
      rw [bv64_ofNat_add_lit k 1 (by omega), bv64_ult_ofNat (by omega) (by omega)]
      have hInv' : slotProp (k + 1) := by
        intro r hr; by_cases hrk : r < k
        · exact hInv r hrk
        · have hreq : r = k := by omega
          subst hreq; exact ⟨hwEqN, hoFitN, hBits⟩
      by_cases hmore : k + 1 < nInS
      · left; refine ⟨decide_eq_true hmore, hL (nInS - (k + 1)) _ _ (by omega)
          ⟨k + 1, hmore, rfl, rfl, rfl, by rw [hSumNext], by omega, hInv'⟩⟩
      · right; have hkeq : k + 1 = nInS := by omega
        exact ⟨decide_eq_false hmore, hB (BitVec.ofNat 64 (bit + w), ()) _
          ⟨rfl, by rw [← hkeq, hSumNext], by rw [← hkeq, hSumNext]; exact hbFitN, hkeq ▸ hInv'⟩⟩
    by_cases hw0 : w = 0
    · refine ⟨fun _ => ?_, fun hne => absurd (congrArg (BitVec.ofNat 64) hw0) hne⟩
      have hf := hFinishSlot (fun j hj => by omega)
      rcases hf with ⟨ht, hL'⟩ | ⟨hf, hB'⟩
      · exact ⟨fun _ => hL', fun h => absurd ht (by rw [h]; decide)⟩
      · exact ⟨fun h => absurd hf (by rw [h]; decide), fun _ => hB'⟩
    · have hwNe : BitVec.ofNat 64 w ≠ 0#64 := fun h =>
        hw0 ((bv64_ofNat_eq_lit_iff (by omega) (by decide)).mp h)
      refine ⟨fun h => absurd h hwNe, fun _ => ?_⟩
      refine wp_loop_break_group
        (fun () mEnd => m = mEnd ∧ ∀ j < w,
          rdU32At witBs (16 + 12 * nSlots + 4 * (off + j)) = UInt32.ofNat (2 * (1 + bit + j)))
        (fun rem (jv, ()) mL =>
          ∃ j : Nat, j < w ∧ rem = w - j ∧ jv = BitVec.ofNat 64 j ∧ m = mL ∧
          ∀ r < j, rdU32At witBs (16 + 12 * nSlots + 4 * (off + r)) =
            UInt32.ofNat (2 * (1 + bit + r)))
        (fun _ () mEnd ⟨hmEnd, hBits⟩ => by
          rcases hmEnd with rfl; dsimp only [Blocks.get_here]; t_wp_unfold
          have hf := hFinishSlot hBits
          rcases hf with ⟨ht, hL'⟩ | ⟨hf, hB'⟩
          · exact ⟨fun _ => hL', fun h => absurd ht (by rw [h]; decide)⟩
          · exact ⟨fun h => absurd hf (by rw [h]; decide), fun _ => hB'⟩)
        ?_
        (fun _ L _ hL => by
          t_wp_unfold
          exact hL w (0, ()) m ⟨0, by omega, by omega, rfl, rfl,
            fun r hr => absurd hr (Nat.not_lt_zero r)⟩)
      rintro Bb Lb remb ⟨jv, ⟨⟩⟩ mL hBb hLb ⟨j, hjLt, hremb, rfl, rfl, hBitInv⟩
      dsimp only [Blocks.get_here]; t_wp_unfold
      rw [bv64_ofNat_add (by omega : off + j < 2 ^ 64),
        show (BitVec.ofNat 64 (off + j) <<< 2) = BitVec.ofNat 64 (4 * (off + j)) by
          simpa [Nat.mul_comm] using bv64_shl_nat (n := off + j) (s := 2) (by omega),
        bv64_add_ofNat wit (by omega : 16 + 12 * nSlots + 4 * (off + j) < 2 ^ 64)]
      refine ⟨_, loadVal_u32_At (off := 16 + 12 * nSlots + 4 * (off + j))
        (by omega) hWit64 hmWit, ?_⟩
      rw [bv64_ofNat_add (by omega : bit + j < 2 ^ 64),
        bv64_lit_add_ofNat 1 (bit + j) (by omega),
        show (BitVec.ofNat 64 (1 + (bit + j)) <<< 1) = BitVec.ofNat 64 (2 * (1 + (bit + j))) by
          simpa [Nat.mul_comm] using bv64_shl_nat (n := 1 + (bit + j)) (s := 1) (by omega),
        trunc_ofNat_2mul (1 + (bit + j)) (by omega)]
      refine ⟨fun heq => ?_, fun _ => hQ 0#64 (Or.inl rfl)⟩
      have heqU := (bv32_eq_iff _ _).mp heq
      rw [bv64_ofNat_add_lit j 1 (by omega), bv64_ult_ofNat (by omega) (by omega)]
      have hBitInv' : ∀ r < j + 1, rdU32At witBs (16 + 12 * nSlots + 4 * (off + r)) =
          UInt32.ofNat (2 * (1 + bit + r)) := by
        intro r hr; by_cases hrj : r < j
        · exact hBitInv r hrj
        · have hreq : r = j := by omega
          subst hreq; simpa [Nat.add_assoc] using heqU
      refine ⟨fun hmore => hLb (w - (j + 1)) _ _ (by have := of_decide_eq_true hmore; omega)
          ⟨j + 1, of_decide_eq_true hmore, rfl, rfl, rfl, hBitInv'⟩,
        fun hdone => ?_⟩
      have hjeq : j + 1 = w := by have := of_decide_eq_false hdone; omega
      exact hBb () _ ⟨rfl, hjeq ▸ hBitInv'⟩

@[expose] def RegSlotsOkRaw (aigBs wordBs witBs : List UInt8) : Prop :=
  let nI := (rdU32At aigBs 4).toNat
  let nL := (rdU32At aigBs 8).toNat
  let nG := (rdU32At aigBs 16).toNat
  let nInS := (rdU32At wordBs 4).toNat
  let nRegS := (rdU32At wordBs 8).toNat
  let nSt := (rdU32At wordBs 12).toNat
  let nOutS := (rdU32At wordBs 16).toNat
  let nSlots := (rdU32At witBs 4).toNat
  let nSL := (rdU32At witBs 8).toNat
  u32ArrSum wordBs (wrdRegWOff nInS) nRegS = nL ∧
  ∀ k < nRegS,
    let w := (rdU32At wordBs (wrdRegWOff nInS + 4 * k)).toNat
    let rSlot := nInS + k
    let off := (rdU32At witBs (16 + 12 * rSlot)).toNat
    let nsl := (rdU32At wordBs (wrdNextOff nInS nRegS nOutS nSt + 4 * k)).toNat
    let noff := (rdU32At witBs (16 + 12 * nsl)).toNat
    (rdU32At witBs (16 + 12 * rSlot + 4)).toNat = w ∧
    off + w ≤ nSL ∧
    nsl < nSlots ∧
    (rdU32At witBs (16 + 12 * nsl + 4)).toNat = w ∧
    noff + w ≤ nSL ∧
    ∀ j < w,
      rdU32At witBs (16 + 12 * nSlots + 4 * (off + j)) =
        UInt32.ofNat (2 * (1 + nI + u32ArrSum wordBs (wrdRegWOff nInS) k + j)) ∧
      rdU32At aigBs (20 + 8 * nG + 4 * (u32ArrSum wordBs (wrdRegWOff nInS) k + j)) =
        rdU32At witBs (16 + 12 * nSlots + 4 * (noff + j))

@[expose] def waCheckRegSlotsSpec : Spec [i64, i64, i64] [i64] :=
  fun (aig, word, wit, ()) m Q _ =>
    ∃ (aigBs wordBs witBs : List UInt8) (R : Mem 64 → Prop),
      AigBufWf aigBs ∧ WordBufWf aigBs wordBs ∧ WitBufWf wordBs witBs ∧
      (Eq (aigBs.At aig) ⋆ Eq (wordBs.At word) ⋆ Eq (witBs.At wit) ⋆ R) m ∧
      (∀ rc : BitVec 64,
        (rc = 0#64 ∨ (rc = 1#64 ∧ RegSlotsOkRaw aigBs wordBs witBs)) → Q (rc, ()) m)

theorem waCheckRegSlots_wp (Γ : Env) :
    ∀ xs m Q X, waCheckRegSlotsSpec xs m Q X → Func.wp Γ waCheckRegSlotsBody xs m Q X := by
  rintro ⟨aig, word, wit, ⟨⟩⟩ m Q X ⟨aigBs, wordBs, witBs, R, hAWf, hWWf, hWitWf, hm, hQ⟩
  have hmA : (Eq (aigBs.At aig) ⋆ (Eq (wordBs.At word) ⋆ Eq (witBs.At wit) ⋆ R)) m := sep_ac hm
  have hmW : (Eq (wordBs.At word) ⋆ (Eq (aigBs.At aig) ⋆ Eq (witBs.At wit) ⋆ R)) m := sep_ac hm
  have hmWit : (Eq (witBs.At wit) ⋆ (Eq (aigBs.At aig) ⋆ Eq (wordBs.At word) ⋆ R)) m := sep_ac hm
  rcases hAWf with ⟨hA20, hA64, hATot, hAOBd, hALen, _⟩
  rcases hWWf with ⟨hW32, hW64, _, _, hInSBd, hRegSBd, hOutSBd, hStBd, hCBd, hWLen⟩
  rcases hWitWf with ⟨hWit16, hWit64, hSlotsEq, hWitLen⟩
  let nI := (rdU32At aigBs 4).toNat
  let nL := (rdU32At aigBs 8).toNat
  let nG := (rdU32At aigBs 16).toNat
  let nInS := (rdU32At wordBs 4).toNat
  let nRegS := (rdU32At wordBs 8).toNat
  let nSt := (rdU32At wordBs 12).toNat
  let nOutS := (rdU32At wordBs 16).toNat
  let nSlots := (rdU32At witBs 4).toNat
  let nSL := (rdU32At witBs 8).toNat
  dsimp only [Func.wp, waCheckRegSlotsBody]; t_wp_unfold
  refine ⟨_, loadVal_u32_At (off := 4) (by omega) hA64 hmA, ?_⟩
  refine ⟨_, loadVal_u32_At (off := 8) (by omega) hA64 hmA, ?_⟩
  refine ⟨_, loadVal_u32_At (off := 16) (by omega) hA64 hmA, ?_⟩
  refine ⟨_, loadVal_u32_At (off := 4) (by omega) hW64 hmW, ?_⟩
  refine ⟨_, loadVal_u32_At (off := 8) (by omega) hW64 hmW, ?_⟩
  simp only [extuw_toBitVec]
  by_cases h0 : nRegS = 0
  · refine ⟨fun _ => ?_, fun hne => absurd (congrArg (BitVec.ofNat 64) h0) hne⟩
    split
    · rename_i hl0
      have hl0N : nL = 0 := (bv64_ofNat_eq_lit_iff (by omega) (by decide)).mp hl0
      exact hQ 1#64 (Or.inr ⟨rfl, by
        dsimp only [RegSlotsOkRaw]; rw [show (rdU32At wordBs 8).toNat = 0 from h0]
        exact ⟨by simp [u32ArrSum]; exact hl0N.symm, fun k hk => by omega⟩⟩)
    · exact hQ 0#64 (Or.inl rfl)
  · have hNe : BitVec.ofNat 64 nRegS ≠ 0#64 := fun h =>
      h0 ((bv64_ofNat_eq_lit_iff (by omega) (by decide)).mp h)
    refine ⟨fun h => absurd h hNe, fun _ => ?_⟩
    refine ⟨_, loadVal_u32_At (off := 12) (by omega) hW64 hmW, ?_⟩
    refine ⟨_, loadVal_u32_At (off := 16) (by omega) hW64 hmW, ?_⟩
    refine ⟨_, loadVal_u32_At (off := 4) (by omega) hWit64 hmWit, ?_⟩
    refine ⟨_, loadVal_u32_At (off := 8) (by omega) hWit64 hmWit, ?_⟩
    simp only [extuw_toBitVec]
    rw [bv64_mul_lit nSlots 12 (by omega) (by omega) (by decide),
      show nSlots * 12 = 12 * nSlots by omega,
      bv64_lit_add wit 16 (12 * nSlots) (by omega),
      show (BitVec.ofNat 64 nInS <<< 2) = BitVec.ofNat 64 (4 * nInS) by
        simpa [Nat.mul_comm] using bv64_shl_nat (n := nInS) (s := 2) (by omega),
      bv64_lit_add word 32 (4 * nInS) (by omega),
      show (BitVec.ofNat 64 nRegS <<< 2) = BitVec.ofNat 64 (4 * nRegS) by
        simpa [Nat.mul_comm] using bv64_shl_nat (n := nRegS) (s := 2) (by omega),
      bv64_add_ofNat word (by omega : 32 + 4 * nInS + 4 * nRegS < 2 ^ 64),
      show (BitVec.ofNat 64 nOutS <<< 2) = BitVec.ofNat 64 (4 * nOutS) by
        simpa [Nat.mul_comm] using bv64_shl_nat (n := nOutS) (s := 2) (by omega),
      bv64_add_ofNat word (by omega : 32 + 4 * nInS + 4 * nRegS + 4 * nOutS < 2 ^ 64),
      bv64_mul_lit nSt 20 (by omega) (by omega) (by decide), show nSt * 20 = 20 * nSt by omega,
      bv64_add_ofNat word (by omega : 32 + 4 * nInS + 4 * nRegS + 4 * nOutS + 20 * nSt < 2 ^ 64),
      bv64_8mul_toNat (by omega : nG < 2 ^ 64),
      bv64_lit_add aig 20 (8 * nG) (by omega)]
    have hNextOffEq : 32 + 4 * nInS + 4 * nRegS + 4 * nOutS + 20 * nSt =
        wrdNextOff nInS nRegS nOutS nSt := by unfold wrdNextOff wrdStmtOff; omega
    have hRegWOffEq : 32 + 4 * nInS = wrdRegWOff nInS := by unfold wrdRegWOff; omega
    let regProp (kLim : Nat) : Prop :=
      ∀ k < kLim,
        let w := (rdU32At wordBs (wrdRegWOff nInS + 4 * k)).toNat
        let rSlot := nInS + k
        let off := (rdU32At witBs (16 + 12 * rSlot)).toNat
        let nsl := (rdU32At wordBs (wrdNextOff nInS nRegS nOutS nSt + 4 * k)).toNat
        let noff := (rdU32At witBs (16 + 12 * nsl)).toNat
        (rdU32At witBs (16 + 12 * rSlot + 4)).toNat = w ∧
        off + w ≤ nSL ∧ nsl < nSlots ∧
        (rdU32At witBs (16 + 12 * nsl + 4)).toNat = w ∧ noff + w ≤ nSL ∧
        ∀ j < w,
          rdU32At witBs (16 + 12 * nSlots + 4 * (off + j)) =
            UInt32.ofNat (2 * (1 + nI + u32ArrSum wordBs (wrdRegWOff nInS) k + j)) ∧
          rdU32At aigBs (20 + 8 * nG + 4 * (u32ArrSum wordBs (wrdRegWOff nInS) k + j)) =
            rdU32At witBs (16 + 12 * nSlots + 4 * (noff + j))
    refine wp_loop_break_group
      (fun (endB, ()) mEnd =>
        m = mEnd ∧ endB = BitVec.ofNat 64 (u32ArrSum wordBs (wrdRegWOff nInS) nRegS) ∧
        u32ArrSum wordBs (wrdRegWOff nInS) nRegS ≤ nL ∧ regProp nRegS)
      (fun rem (kv, bitv, ()) mL =>
        ∃ k : Nat, k < nRegS ∧ rem = nRegS - k ∧ kv = BitVec.ofNat 64 k ∧ m = mL ∧
        bitv = BitVec.ofNat 64 (u32ArrSum wordBs (wrdRegWOff nInS) k) ∧
        u32ArrSum wordBs (wrdRegWOff nInS) k ≤ nL ∧ regProp k)
      (fun _ (endB, ()) mEnd ⟨hmEnd, hendB, hendLe, hAll⟩ => by
        rcases hmEnd with rfl; subst hendB; dsimp only [Blocks.get_here]; t_wp_unfold
        split
        · rename_i hsumEq
          have hsumN : u32ArrSum wordBs (wrdRegWOff nInS) nRegS = nL :=
            (bv64_ofNat_eq_iff (by omega) (by omega)).mp hsumEq
          exact hQ 1#64 (Or.inr ⟨rfl, hsumN, hAll⟩)
        · exact hQ 0#64 (Or.inl rfl))
      ?_
      (fun _ L _ hL => by
        t_wp_unfold
        exact hL nRegS (0, 0, ()) m ⟨0, by omega, by omega, rfl, rfl, by simp [u32ArrSum],
          by simp [u32ArrSum], fun k hk => absurd hk (Nat.not_lt_zero k)⟩)
    rintro B L rem ⟨kv, bitv, ⟨⟩⟩ mL hB hL ⟨k, hkLt, hrem, rfl, rfl, rfl, hBitLe, hInv⟩
    dsimp only [Blocks.get_here]; t_wp_unfold
    rw [show (BitVec.ofNat 64 k <<< 2) = BitVec.ofNat 64 (4 * k) by
          simpa [Nat.mul_comm] using bv64_shl_nat (n := k) (s := 2) (by omega),
        hNextOffEq, hRegWOffEq,
        bv64_add_ofNat word (by omega : wrdRegWOff nInS + 4 * k < 2 ^ 64)]
    have hRegWFit : wrdRegWOff nInS + 4 * k + 4 ≤ wordBs.length := by
      unfold wrdRegWOff wrdTotalBytes wrdConstOff wrdOutSOff wrdNextOff wrdStmtOff at *; omega
    refine ⟨_, loadVal_u32_At (off := wrdRegWOff nInS + 4 * k) hRegWFit hW64 hmW, ?_⟩
    rw [bv64_ofNat_add (by omega : nInS + k < 2 ^ 64),
      bv64_mul_lit (nInS + k) 12 (by omega) (by omega) (by decide),
      show (nInS + k) * 12 = 12 * (nInS + k) by omega,
      bv64_lit_add wit 16 (12 * (nInS + k)) (by omega)]
    refine ⟨_, loadVal_u32_At (off := 16 + 12 * (nInS + k)) (by omega) hWit64 hmWit, ?_⟩
    rw [bv64_add_lit wit (16 + 12 * (nInS + k)) 4 (by omega)]
    refine ⟨_, loadVal_u32_At (off := 16 + 12 * (nInS + k) + 4) (by omega) hWit64 hmWit, ?_⟩
    simp only [extuw_toBitVec]
    let w := (rdU32At wordBs (wrdRegWOff nInS + 4 * k)).toNat
    let off := (rdU32At witBs (16 + 12 * (nInS + k))).toNat
    let sw := (rdU32At witBs (16 + 12 * (nInS + k) + 4)).toNat
    have hwLt32 : w < 2 ^ 32 := (rdU32At wordBs (wrdRegWOff nInS + 4 * k)).toNat_lt
    have hoffLt32 : off < 2 ^ 32 := (rdU32At witBs (16 + 12 * (nInS + k))).toNat_lt
    have hswLt32 : sw < 2 ^ 32 := (rdU32At witBs (16 + 12 * (nInS + k) + 4)).toNat_lt
    have hnSLLt32 : nSL < 2 ^ 32 := (rdU32At witBs 8).toNat_lt
    refine ⟨fun hwEq => ?_, fun _ => hQ 0#64 (Or.inl rfl)⟩
    have hwEqN : sw = w := (bv64_ofNat_eq_iff (by omega) (by omega)).mp hwEq
    rw [bv64_ofNat_add (by omega : off + w < 2 ^ 64), bv64_ule_ofNat (by omega) (by omega)]
    refine ⟨fun hoFit => ?_, fun _ => hQ 0#64 (Or.inl rfl)⟩
    have hoFitN : off + w ≤ nSL := of_decide_eq_true hoFit
    let bit := u32ArrSum wordBs (wrdRegWOff nInS) k
    rw [bv64_ofNat_add (by omega : bit + w < 2 ^ 64), bv64_ule_ofNat (by omega) (by omega)]
    refine ⟨fun hbFit => ?_, fun _ => hQ 0#64 (Or.inl rfl)⟩
    have hbFitN : bit + w ≤ nL := of_decide_eq_true hbFit
    have hNextFit : wrdNextOff nInS nRegS nOutS nSt + 4 * k + 4 ≤ wordBs.length := by
      simp only [wrdTotalBytes, wrdConstOff, wrdOutSOff, wrdNextOff, wrdStmtOff] at hWLen ⊢; omega
    rw [bv64_add_ofNat word (x := wrdNextOff nInS nRegS nOutS nSt) (y := 4 * k)
      (Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le (by omega) hNextFit) hW64)]
    refine ⟨_, loadVal_u32_At (off := wrdNextOff nInS nRegS nOutS nSt + 4 * k)
      hNextFit hW64 hmW, ?_⟩
    rw [extuw_toBitVec]
    let nsl := (rdU32At wordBs (wrdNextOff nInS nRegS nOutS nSt + 4 * k)).toNat
    have hnslLt32 : nsl < 2 ^ 32 :=
      (rdU32At wordBs (wrdNextOff nInS nRegS nOutS nSt + 4 * k)).toNat_lt
    rw [bv64_ult_ofNat (by omega) (by omega)]
    refine ⟨fun hnslOk => ?_, fun _ => hQ 0#64 (Or.inl rfl)⟩
    have hnslLt : nsl < nSlots := of_decide_eq_true hnslOk
    rw [bv64_mul_lit nsl 12 (by omega) (by omega) (by decide), show nsl * 12 = 12 * nsl by omega,
      bv64_lit_add wit 16 (12 * nsl) (by omega)]
    refine ⟨_, loadVal_u32_At (off := 16 + 12 * nsl) (by omega) hWit64 hmWit, ?_⟩
    rw [bv64_add_lit wit (16 + 12 * nsl) 4 (by omega)]
    refine ⟨_, loadVal_u32_At (off := 16 + 12 * nsl + 4) (by omega) hWit64 hmWit, ?_⟩
    simp only [extuw_toBitVec]
    let noff := (rdU32At witBs (16 + 12 * nsl)).toNat
    let nsw := (rdU32At witBs (16 + 12 * nsl + 4)).toNat
    have hnoffLt32 : noff < 2 ^ 32 := (rdU32At witBs (16 + 12 * nsl)).toNat_lt
    have hnswLt32 : nsw < 2 ^ 32 := (rdU32At witBs (16 + 12 * nsl + 4)).toNat_lt
    refine ⟨fun hnwEq => ?_, fun _ => hQ 0#64 (Or.inl rfl)⟩
    have hnwEqN : nsw = w := (bv64_ofNat_eq_iff (by omega) (by omega)).mp hnwEq
    rw [bv64_ofNat_add (by omega : noff + w < 2 ^ 64), bv64_ule_ofNat (by omega) (by omega)]
    refine ⟨fun hnoFit => ?_, fun _ => hQ 0#64 (Or.inl rfl)⟩
    have hnoFitN : noff + w ≤ nSL := of_decide_eq_true hnoFit
    have hSumNext : u32ArrSum wordBs (wrdRegWOff nInS) (k + 1) = bit + w := rfl
    have hFinishSlot : (∀ j < w,
        rdU32At witBs (16 + 12 * nSlots + 4 * (off + j)) = UInt32.ofNat (2 * (1 + nI + bit + j)) ∧
        rdU32At aigBs (20 + 8 * nG + 4 * (bit + j)) =
          rdU32At witBs (16 + 12 * nSlots + 4 * (noff + j))) →
        (BitVec.ofNat 64 k + 1).ult (BitVec.ofNat 64 nRegS) = true ∧
          L (BitVec.ofNat 64 k + 1, BitVec.ofNat 64 (bit + w), ()) m ∨
        (BitVec.ofNat 64 k + 1).ult (BitVec.ofNat 64 nRegS) = false ∧
          B (BitVec.ofNat 64 (bit + w), ()) m := by
      intro hBits
      rw [bv64_ofNat_add_lit k 1 (by omega), bv64_ult_ofNat (by omega) (by omega)]
      have hInv' : regProp (k + 1) := by
        intro r hr; by_cases hrk : r < k
        · exact hInv r hrk
        · have hreq : r = k := by omega
          subst hreq; exact ⟨hwEqN, hoFitN, hnslLt, hnwEqN, hnoFitN, hBits⟩
      by_cases hmore : k + 1 < nRegS
      · left; refine ⟨decide_eq_true hmore, hL (nRegS - (k + 1)) _ _ (by omega)
          ⟨k + 1, hmore, rfl, rfl, rfl, by rw [hSumNext], by omega, hInv'⟩⟩
      · right; have hkeq : k + 1 = nRegS := by omega
        exact ⟨decide_eq_false hmore, hB (BitVec.ofNat 64 (bit + w), ()) _
          ⟨rfl, by rw [← hkeq, hSumNext], by rw [← hkeq, hSumNext]; exact hbFitN, hkeq ▸ hInv'⟩⟩
    by_cases hw0 : w = 0
    · refine ⟨fun _ => ?_, fun hne => absurd (congrArg (BitVec.ofNat 64) hw0) hne⟩
      have hf := hFinishSlot (fun j hj => by omega)
      rcases hf with ⟨ht, hL'⟩ | ⟨hf, hB'⟩
      · exact ⟨fun _ => hL', fun h => absurd ht (by rw [h]; decide)⟩
      · exact ⟨fun h => absurd hf (by rw [h]; decide), fun _ => hB'⟩
    · have hwNe : BitVec.ofNat 64 w ≠ 0#64 := fun h =>
        hw0 ((bv64_ofNat_eq_lit_iff (by omega) (by decide)).mp h)
      refine ⟨fun h => absurd h hwNe, fun _ => ?_⟩
      let rBitProp (jLim : Nat) : Prop :=
        ∀ j < jLim,
          rdU32At witBs (16 + 12 * nSlots + 4 * (off + j)) =
            UInt32.ofNat (2 * (1 + nI + bit + j)) ∧
          rdU32At aigBs (20 + 8 * nG + 4 * (bit + j)) =
            rdU32At witBs (16 + 12 * nSlots + 4 * (noff + j))
      refine wp_loop_break_group
        (fun () mEnd => m = mEnd ∧ rBitProp w)
        (fun rem (jv, ()) mL =>
          ∃ j : Nat, j < w ∧ rem = w - j ∧ jv = BitVec.ofNat 64 j ∧ m = mL ∧ rBitProp j)
        (fun _ () mEnd ⟨hmEnd, hBits⟩ => by
          rcases hmEnd with rfl; dsimp only [Blocks.get_here]; t_wp_unfold
          have hf := hFinishSlot hBits
          rcases hf with ⟨ht, hL'⟩ | ⟨hf, hB'⟩
          · exact ⟨fun _ => hL', fun h => absurd ht (by rw [h]; decide)⟩
          · exact ⟨fun h => absurd hf (by rw [h]; decide), fun _ => hB'⟩)
        ?_
        (fun _ L _ hL => by
          t_wp_unfold
          exact hL w (0, ()) m ⟨0, by omega, by omega, rfl, rfl,
            fun j hj => absurd hj (Nat.not_lt_zero j)⟩)
      rintro Bb Lb remb ⟨jv, ⟨⟩⟩ mL hBb hLb ⟨j, hjLt, hremb, rfl, rfl, hBitInv⟩
      dsimp only [Blocks.get_here]; t_wp_unfold
      rw [bv64_ofNat_add (by omega : off + j < 2 ^ 64),
        show (BitVec.ofNat 64 (off + j) <<< 2) = BitVec.ofNat 64 (4 * (off + j)) by
          simpa [Nat.mul_comm] using bv64_shl_nat (n := off + j) (s := 2) (by omega),
        bv64_add_ofNat wit (by omega : 16 + 12 * nSlots + 4 * (off + j) < 2 ^ 64)]
      refine ⟨_, loadVal_u32_At (off := 16 + 12 * nSlots + 4 * (off + j))
        (by omega) hWit64 hmWit, ?_⟩
      rw [bv64_ofNat_add (by omega : bit + j < 2 ^ 64),
        bv64_ofNat_add (by omega : nI + (bit + j) < 2 ^ 64),
        bv64_lit_add_ofNat 1 (nI + (bit + j)) (by omega),
        show (BitVec.ofNat 64 (1 + (nI + (bit + j))) <<< 1) =
            BitVec.ofNat 64 (2 * (1 + (nI + (bit + j)))) by
          simpa [Nat.mul_comm] using bv64_shl_nat (n := 1 + (nI + (bit + j))) (s := 1) (by omega),
        trunc_ofNat_2mul (1 + (nI + (bit + j))) (by omega)]
      refine ⟨fun heq1 => ?_, fun _ => hQ 0#64 (Or.inl rfl)⟩
      have heq1U := (bv32_eq_iff _ _).mp heq1
      rw [bv64_ofNat_add (by omega : noff + j < 2 ^ 64),
        show (BitVec.ofNat 64 (noff + j) <<< 2) = BitVec.ofNat 64 (4 * (noff + j)) by
          simpa [Nat.mul_comm] using bv64_shl_nat (n := noff + j) (s := 2) (by omega),
        bv64_add_ofNat wit (by omega : 16 + 12 * nSlots + 4 * (noff + j) < 2 ^ 64)]
      refine ⟨_, loadVal_u32_At (off := 16 + 12 * nSlots + 4 * (noff + j))
        (by omega) hWit64 hmWit, ?_⟩
      rw [show (BitVec.ofNat 64 (bit + j) <<< 2) = BitVec.ofNat 64 (4 * (bit + j)) by
            simpa [Nat.mul_comm] using bv64_shl_nat (n := bit + j) (s := 2) (by omega),
          bv64_add_ofNat aig (by omega : 20 + 8 * nG + 4 * (bit + j) < 2 ^ 64)]
      refine ⟨_, loadVal_u32_At (off := 20 + 8 * nG + 4 * (bit + j)) (by omega) hA64 hmA, ?_⟩
      refine ⟨fun heq2 => ?_, fun _ => hQ 0#64 (Or.inl rfl)⟩
      have heq2U := (bv32_eq_iff _ _).mp heq2
      rw [bv64_ofNat_add_lit j 1 (by omega), bv64_ult_ofNat (by omega) (by omega)]
      have hBitInv' : rBitProp (j + 1) := by
        intro r hr; by_cases hrj : r < j
        · exact hBitInv r hrj
        · have hreq : r = j := by omega
          subst hreq; exact ⟨by simpa [Nat.add_assoc] using heq1U, heq2U⟩
      refine ⟨fun hmore => hLb (w - (j + 1)) _ _ (by have := of_decide_eq_true hmore; omega)
          ⟨j + 1, of_decide_eq_true hmore, rfl, rfl, rfl, hBitInv'⟩,
        fun hdone => ?_⟩
      have hjeq : j + 1 = w := by have := of_decide_eq_false hdone; omega
      exact hBb () _ ⟨rfl, hjeq ▸ hBitInv'⟩

@[expose] def OutSlotsOkRaw (aigBs wordBs witBs : List UInt8) : Prop :=
  let nL := (rdU32At aigBs 8).toNat
  let nO := (rdU32At aigBs 12).toNat
  let nG := (rdU32At aigBs 16).toNat
  let nInS := (rdU32At wordBs 4).toNat
  let nRegS := (rdU32At wordBs 8).toNat
  let nSt := (rdU32At wordBs 12).toNat
  let nOutS := (rdU32At wordBs 16).toNat
  let nSlots := (rdU32At witBs 4).toNat
  let nSL := (rdU32At witBs 8).toNat
  u32ArrSum wordBs (wrdOutWOff nInS nRegS) nOutS = nO ∧
  ∀ k < nOutS,
    let w := (rdU32At wordBs (wrdOutWOff nInS nRegS + 4 * k)).toNat
    let sl := (rdU32At wordBs (wrdOutSOff nInS nRegS nOutS nSt + 4 * k)).toNat
    let off := (rdU32At witBs (16 + 12 * sl)).toNat
    sl < nSlots ∧
    (rdU32At witBs (16 + 12 * sl + 4)).toNat = w ∧
    off + w ≤ nSL ∧
    ∀ j < w,
      rdU32At aigBs (20 + 8 * nG + 4 * nL + 4 * (u32ArrSum wordBs (wrdOutWOff nInS nRegS) k + j)) =
        rdU32At witBs (16 + 12 * nSlots + 4 * (off + j))

@[expose] def waCheckOutSlotsSpec : Spec [i64, i64, i64] [i64] :=
  fun (aig, word, wit, ()) m Q _ =>
    ∃ (aigBs wordBs witBs : List UInt8) (R : Mem 64 → Prop),
      AigBufWf aigBs ∧ WordBufWf aigBs wordBs ∧ WitBufWf wordBs witBs ∧
      (Eq (aigBs.At aig) ⋆ Eq (wordBs.At word) ⋆ Eq (witBs.At wit) ⋆ R) m ∧
      (∀ rc : BitVec 64,
        (rc = 0#64 ∨ (rc = 1#64 ∧ OutSlotsOkRaw aigBs wordBs witBs)) → Q (rc, ()) m)

theorem waCheckOutSlots_wp (Γ : Env) :
    ∀ xs m Q X, waCheckOutSlotsSpec xs m Q X → Func.wp Γ waCheckOutSlotsBody xs m Q X := by
  rintro ⟨aig, word, wit, ⟨⟩⟩ m Q X ⟨aigBs, wordBs, witBs, R, hAWf, hWWf, hWitWf, hm, hQ⟩
  have hmA : (Eq (aigBs.At aig) ⋆ (Eq (wordBs.At word) ⋆ Eq (witBs.At wit) ⋆ R)) m := sep_ac hm
  have hmW : (Eq (wordBs.At word) ⋆ (Eq (aigBs.At aig) ⋆ Eq (witBs.At wit) ⋆ R)) m := sep_ac hm
  have hmWit : (Eq (witBs.At wit) ⋆ (Eq (aigBs.At aig) ⋆ Eq (wordBs.At word) ⋆ R)) m := sep_ac hm
  rcases hAWf with ⟨hA20, hA64, hATot, hAOBd, hALen, _⟩
  rcases hWWf with ⟨hW32, hW64, _, _, hInSBd, hRegSBd, hOutSBd, hStBd, hCBd, hWLen⟩
  rcases hWitWf with ⟨hWit16, hWit64, hSlotsEq, hWitLen⟩
  let nL := (rdU32At aigBs 8).toNat
  let nO := (rdU32At aigBs 12).toNat
  let nG := (rdU32At aigBs 16).toNat
  let nInS := (rdU32At wordBs 4).toNat
  let nRegS := (rdU32At wordBs 8).toNat
  let nSt := (rdU32At wordBs 12).toNat
  let nOutS := (rdU32At wordBs 16).toNat
  let nSlots := (rdU32At witBs 4).toNat
  let nSL := (rdU32At witBs 8).toNat
  dsimp only [Func.wp, waCheckOutSlotsBody]; t_wp_unfold
  refine ⟨_, loadVal_u32_At (off := 8) (by omega) hA64 hmA, ?_⟩
  refine ⟨_, loadVal_u32_At (off := 12) (by omega) hA64 hmA, ?_⟩
  refine ⟨_, loadVal_u32_At (off := 16) (by omega) hA64 hmA, ?_⟩
  refine ⟨_, loadVal_u32_At (off := 16) (by omega) hW64 hmW, ?_⟩
  simp only [extuw_toBitVec]
  by_cases h0 : nOutS = 0
  · refine ⟨fun _ => ?_, fun hne => absurd (congrArg (BitVec.ofNat 64) h0) hne⟩
    split
    · rename_i ho0
      have ho0N : nO = 0 := (bv64_ofNat_eq_lit_iff (by omega) (by decide)).mp ho0
      exact hQ 1#64 (Or.inr ⟨rfl, by
        dsimp only [OutSlotsOkRaw]; rw [show (rdU32At wordBs 16).toNat = 0 from h0]
        exact ⟨by simp [u32ArrSum]; exact ho0N.symm, fun k hk => by omega⟩⟩)
    · exact hQ 0#64 (Or.inl rfl)
  · have hNe : BitVec.ofNat 64 nOutS ≠ 0#64 := fun h =>
      h0 ((bv64_ofNat_eq_lit_iff (by omega) (by decide)).mp h)
    refine ⟨fun h => absurd h hNe, fun _ => ?_⟩
    refine ⟨_, loadVal_u32_At (off := 4) (by omega) hW64 hmW, ?_⟩
    refine ⟨_, loadVal_u32_At (off := 8) (by omega) hW64 hmW, ?_⟩
    refine ⟨_, loadVal_u32_At (off := 12) (by omega) hW64 hmW, ?_⟩
    refine ⟨_, loadVal_u32_At (off := 4) (by omega) hWit64 hmWit, ?_⟩
    refine ⟨_, loadVal_u32_At (off := 8) (by omega) hWit64 hmWit, ?_⟩
    simp only [extuw_toBitVec]
    rw [bv64_mul_lit nSlots 12 (by omega) (by omega) (by decide),
      show nSlots * 12 = 12 * nSlots by omega,
      bv64_lit_add wit 16 (12 * nSlots) (by omega),
      show (BitVec.ofNat 64 nInS <<< 2) = BitVec.ofNat 64 (4 * nInS) by
        simpa [Nat.mul_comm] using bv64_shl_nat (n := nInS) (s := 2) (by omega),
      bv64_lit_add word 32 (4 * nInS) (by omega),
      show (BitVec.ofNat 64 nRegS <<< 2) = BitVec.ofNat 64 (4 * nRegS) by
        simpa [Nat.mul_comm] using bv64_shl_nat (n := nRegS) (s := 2) (by omega),
      bv64_add_ofNat word (by omega : 32 + 4 * nInS + 4 * nRegS < 2 ^ 64),
      show (BitVec.ofNat 64 nOutS <<< 2) = BitVec.ofNat 64 (4 * nOutS) by
        simpa [Nat.mul_comm] using bv64_shl_nat (n := nOutS) (s := 2) (by omega),
      bv64_add_ofNat word (by omega : 32 + 4 * nInS + 4 * nRegS + 4 * nOutS < 2 ^ 64),
      bv64_mul_lit nSt 20 (by omega) (by omega) (by decide), show nSt * 20 = 20 * nSt by omega,
      bv64_add_ofNat word (by omega : 32 + 4 * nInS + 4 * nRegS + 4 * nOutS + 20 * nSt < 2 ^ 64),
      bv64_add_ofNat word
        (by omega : 32 + 4 * nInS + 4 * nRegS + 4 * nOutS + 20 * nSt + 4 * nRegS < 2 ^ 64),
      bv64_8mul_toNat (by omega : nG < 2 ^ 64),
      bv64_lit_add aig 20 (8 * nG) (by omega),
      show (BitVec.ofNat 64 nL <<< 2) = BitVec.ofNat 64 (4 * nL) by
        simpa [Nat.mul_comm] using bv64_shl_nat (n := nL) (s := 2) (by omega),
      bv64_add_ofNat aig (by omega : 20 + 8 * nG + 4 * nL < 2 ^ 64)]
    have hOutWOffEq : 32 + 4 * nInS + 4 * nRegS = wrdOutWOff nInS nRegS := by
      unfold wrdOutWOff; omega
    have hOutSOffEq : 32 + 4 * nInS + 4 * nRegS + 4 * nOutS + 20 * nSt + 4 * nRegS =
        wrdOutSOff nInS nRegS nOutS nSt := by
      unfold wrdOutSOff wrdNextOff wrdStmtOff; omega
    let outProp (kLim : Nat) : Prop :=
      ∀ k < kLim,
        let w := (rdU32At wordBs (wrdOutWOff nInS nRegS + 4 * k)).toNat
        let sl := (rdU32At wordBs (wrdOutSOff nInS nRegS nOutS nSt + 4 * k)).toNat
        let off := (rdU32At witBs (16 + 12 * sl)).toNat
        sl < nSlots ∧ (rdU32At witBs (16 + 12 * sl + 4)).toNat = w ∧ off + w ≤ nSL ∧
        ∀ j < w,
          rdU32At aigBs (20 + 8 * nG + 4 * nL +
            4 * (u32ArrSum wordBs (wrdOutWOff nInS nRegS) k + j)) =
            rdU32At witBs (16 + 12 * nSlots + 4 * (off + j))
    refine wp_loop_break_group
      (fun (endB, ()) mEnd =>
        m = mEnd ∧ endB = BitVec.ofNat 64 (u32ArrSum wordBs (wrdOutWOff nInS nRegS) nOutS) ∧
        u32ArrSum wordBs (wrdOutWOff nInS nRegS) nOutS ≤ nO ∧ outProp nOutS)
      (fun rem (kv, bitv, ()) mL =>
        ∃ k : Nat, k < nOutS ∧ rem = nOutS - k ∧ kv = BitVec.ofNat 64 k ∧ m = mL ∧
        bitv = BitVec.ofNat 64 (u32ArrSum wordBs (wrdOutWOff nInS nRegS) k) ∧
        u32ArrSum wordBs (wrdOutWOff nInS nRegS) k ≤ nO ∧ outProp k)
      (fun _ (endB, ()) mEnd ⟨hmEnd, hendB, hendLe, hAll⟩ => by
        rcases hmEnd with rfl; subst hendB; dsimp only [Blocks.get_here]; t_wp_unfold
        split
        · rename_i hsumEq
          have hsumN : u32ArrSum wordBs (wrdOutWOff nInS nRegS) nOutS = nO :=
            (bv64_ofNat_eq_iff (by omega) (by omega)).mp hsumEq
          exact hQ 1#64 (Or.inr ⟨rfl, hsumN, hAll⟩)
        · exact hQ 0#64 (Or.inl rfl))
      ?_
      (fun _ L _ hL => by
        t_wp_unfold
        exact hL nOutS (0, 0, ()) m ⟨0, by omega, by omega, rfl, rfl, by simp [u32ArrSum],
          by simp [u32ArrSum], fun k hk => absurd hk (Nat.not_lt_zero k)⟩)
    rintro B L rem ⟨kv, bitv, ⟨⟩⟩ mL hB hL ⟨k, hkLt, hrem, rfl, rfl, rfl, hBitLe, hInv⟩
    dsimp only [Blocks.get_here]; t_wp_unfold
    rw [show (BitVec.ofNat 64 k <<< 2) = BitVec.ofNat 64 (4 * k) by
          simpa [Nat.mul_comm] using bv64_shl_nat (n := k) (s := 2) (by omega),
        hOutSOffEq, hOutWOffEq,
        bv64_add_ofNat word (by omega : wrdOutWOff nInS nRegS + 4 * k < 2 ^ 64)]
    have hOutWFit : wrdOutWOff nInS nRegS + 4 * k + 4 ≤ wordBs.length := by
      unfold wrdOutWOff wrdTotalBytes wrdConstOff wrdOutSOff wrdNextOff wrdStmtOff at *; omega
    have hOutSFit : wrdOutSOff nInS nRegS nOutS nSt + 4 * k + 4 ≤ wordBs.length := by
      simp only [wrdTotalBytes, wrdConstOff, wrdOutSOff, wrdNextOff, wrdStmtOff] at hWLen ⊢; omega
    refine ⟨_, loadVal_u32_At (off := wrdOutWOff nInS nRegS + 4 * k) hOutWFit hW64 hmW, ?_⟩
    rw [bv64_add_ofNat word (x := wrdOutSOff nInS nRegS nOutS nSt) (y := 4 * k)
      (Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le (by omega) hOutSFit) hW64)]
    refine ⟨_, loadVal_u32_At (off := wrdOutSOff nInS nRegS nOutS nSt + 4 * k)
      hOutSFit hW64 hmW, ?_⟩
    simp only [extuw_toBitVec]
    let w := (rdU32At wordBs (wrdOutWOff nInS nRegS + 4 * k)).toNat
    let sl := (rdU32At wordBs (wrdOutSOff nInS nRegS nOutS nSt + 4 * k)).toNat
    have hwLt32 : w < 2 ^ 32 := (rdU32At wordBs (wrdOutWOff nInS nRegS + 4 * k)).toNat_lt
    have hslLt32 : sl < 2 ^ 32 :=
      (rdU32At wordBs (wrdOutSOff nInS nRegS nOutS nSt + 4 * k)).toNat_lt
    have hnSLLt32 : nSL < 2 ^ 32 := (rdU32At witBs 8).toNat_lt
    rw [bv64_ult_ofNat (by omega) (by omega)]
    refine ⟨fun hslOk => ?_, fun _ => hQ 0#64 (Or.inl rfl)⟩
    have hslLt : sl < nSlots := of_decide_eq_true hslOk
    rw [bv64_mul_lit sl 12 (by omega) (by omega) (by decide), show sl * 12 = 12 * sl by omega,
      bv64_lit_add wit 16 (12 * sl) (by omega)]
    refine ⟨_, loadVal_u32_At (off := 16 + 12 * sl) (by omega) hWit64 hmWit, ?_⟩
    rw [bv64_add_lit wit (16 + 12 * sl) 4 (by omega)]
    refine ⟨_, loadVal_u32_At (off := 16 + 12 * sl + 4) (by omega) hWit64 hmWit, ?_⟩
    simp only [extuw_toBitVec]
    let off := (rdU32At witBs (16 + 12 * sl)).toNat
    let sw := (rdU32At witBs (16 + 12 * sl + 4)).toNat
    have hoffLt32 : off < 2 ^ 32 := (rdU32At witBs (16 + 12 * sl)).toNat_lt
    have hswLt32 : sw < 2 ^ 32 := (rdU32At witBs (16 + 12 * sl + 4)).toNat_lt
    refine ⟨fun hwEq => ?_, fun _ => hQ 0#64 (Or.inl rfl)⟩
    have hwEqN : sw = w := (bv64_ofNat_eq_iff (by omega) (by omega)).mp hwEq
    rw [bv64_ofNat_add (by omega : off + w < 2 ^ 64), bv64_ule_ofNat (by omega) (by omega)]
    refine ⟨fun hoFit => ?_, fun _ => hQ 0#64 (Or.inl rfl)⟩
    have hoFitN : off + w ≤ nSL := of_decide_eq_true hoFit
    let bit := u32ArrSum wordBs (wrdOutWOff nInS nRegS) k
    rw [bv64_ofNat_add (by omega : bit + w < 2 ^ 64), bv64_ule_ofNat (by omega) (by omega)]
    refine ⟨fun hbFit => ?_, fun _ => hQ 0#64 (Or.inl rfl)⟩
    have hbFitN : bit + w ≤ nO := of_decide_eq_true hbFit
    have hSumNext : u32ArrSum wordBs (wrdOutWOff nInS nRegS) (k + 1) = bit + w := rfl
    have hFinishSlot : (∀ j < w,
        rdU32At aigBs (20 + 8 * nG + 4 * nL + 4 * (bit + j)) =
          rdU32At witBs (16 + 12 * nSlots + 4 * (off + j))) →
        (BitVec.ofNat 64 k + 1).ult (BitVec.ofNat 64 nOutS) = true ∧
          L (BitVec.ofNat 64 k + 1, BitVec.ofNat 64 (bit + w), ()) m ∨
        (BitVec.ofNat 64 k + 1).ult (BitVec.ofNat 64 nOutS) = false ∧
          B (BitVec.ofNat 64 (bit + w), ()) m := by
      intro hBits
      rw [bv64_ofNat_add_lit k 1 (by omega), bv64_ult_ofNat (by omega) (by omega)]
      have hInv' : outProp (k + 1) := by
        intro r hr; by_cases hrk : r < k
        · exact hInv r hrk
        · have hreq : r = k := by omega
          subst hreq; exact ⟨hslLt, hwEqN, hoFitN, hBits⟩
      by_cases hmore : k + 1 < nOutS
      · left; refine ⟨decide_eq_true hmore, hL (nOutS - (k + 1)) _ _ (by omega)
          ⟨k + 1, hmore, rfl, rfl, rfl, by rw [hSumNext], by omega, hInv'⟩⟩
      · right; have hkeq : k + 1 = nOutS := by omega
        exact ⟨decide_eq_false hmore, hB (BitVec.ofNat 64 (bit + w), ()) _
          ⟨rfl, by rw [← hkeq, hSumNext], by rw [← hkeq, hSumNext]; exact hbFitN, hkeq ▸ hInv'⟩⟩
    by_cases hw0 : w = 0
    · refine ⟨fun _ => ?_, fun hne => absurd (congrArg (BitVec.ofNat 64) hw0) hne⟩
      have hf := hFinishSlot (fun j hj => by omega)
      rcases hf with ⟨ht, hL'⟩ | ⟨hf, hB'⟩
      · exact ⟨fun _ => hL', fun h => absurd ht (by rw [h]; decide)⟩
      · exact ⟨fun h => absurd hf (by rw [h]; decide), fun _ => hB'⟩
    · have hwNe : BitVec.ofNat 64 w ≠ 0#64 := fun h =>
        hw0 ((bv64_ofNat_eq_lit_iff (by omega) (by decide)).mp h)
      refine ⟨fun h => absurd h hwNe, fun _ => ?_⟩
      let oBitProp (jLim : Nat) : Prop :=
        ∀ j < jLim,
          rdU32At aigBs (20 + 8 * nG + 4 * nL + 4 * (bit + j)) =
            rdU32At witBs (16 + 12 * nSlots + 4 * (off + j))
      refine wp_loop_break_group
        (fun () mEnd => m = mEnd ∧ oBitProp w)
        (fun rem (jv, ()) mL =>
          ∃ j : Nat, j < w ∧ rem = w - j ∧ jv = BitVec.ofNat 64 j ∧ m = mL ∧ oBitProp j)
        (fun _ () mEnd ⟨hmEnd, hBits⟩ => by
          rcases hmEnd with rfl; dsimp only [Blocks.get_here]; t_wp_unfold
          have hf := hFinishSlot hBits
          rcases hf with ⟨ht, hL'⟩ | ⟨hf, hB'⟩
          · exact ⟨fun _ => hL', fun h => absurd ht (by rw [h]; decide)⟩
          · exact ⟨fun h => absurd hf (by rw [h]; decide), fun _ => hB'⟩)
        ?_
        (fun _ L _ hL => by
          t_wp_unfold
          exact hL w (0, ()) m ⟨0, by omega, by omega, rfl, rfl,
            fun j hj => absurd hj (Nat.not_lt_zero j)⟩)
      rintro Bb Lb remb ⟨jv, ⟨⟩⟩ mL hBb hLb ⟨j, hjLt, hremb, rfl, rfl, hBitInv⟩
      dsimp only [Blocks.get_here]; t_wp_unfold
      rw [bv64_ofNat_add (by omega : off + j < 2 ^ 64),
        show (BitVec.ofNat 64 (off + j) <<< 2) = BitVec.ofNat 64 (4 * (off + j)) by
          simpa [Nat.mul_comm] using bv64_shl_nat (n := off + j) (s := 2) (by omega),
        bv64_add_ofNat wit (by omega : 16 + 12 * nSlots + 4 * (off + j) < 2 ^ 64)]
      refine ⟨_, loadVal_u32_At (off := 16 + 12 * nSlots + 4 * (off + j))
        (by omega) hWit64 hmWit, ?_⟩
      rw [bv64_ofNat_add (by omega : bit + j < 2 ^ 64),
        show (BitVec.ofNat 64 (bit + j) <<< 2) = BitVec.ofNat 64 (4 * (bit + j)) by
          simpa [Nat.mul_comm] using bv64_shl_nat (n := bit + j) (s := 2) (by omega),
        bv64_add_ofNat aig (by omega : 20 + 8 * nG + 4 * nL + 4 * (bit + j) < 2 ^ 64)]
      refine ⟨_, loadVal_u32_At (off := 20 + 8 * nG + 4 * nL + 4 * (bit + j))
        (by omega) hA64 hmA, ?_⟩
      refine ⟨fun heq => ?_, fun _ => hQ 0#64 (Or.inl rfl)⟩
      have heqU := (bv32_eq_iff _ _).mp heq
      rw [bv64_ofNat_add_lit j 1 (by omega), bv64_ult_ofNat (by omega) (by omega)]
      have hBitInv' : oBitProp (j + 1) := by
        intro r hr; by_cases hrj : r < j
        · exact hBitInv r hrj
        · have hreq : r = j := by omega
          subst hreq; exact heqU
      refine ⟨fun hmore => hLb (w - (j + 1)) _ _ (by have := of_decide_eq_true hmore; omega)
          ⟨j + 1, of_decide_eq_true hmore, rfl, rfl, rfl, hBitInv'⟩,
        fun hdone => ?_⟩
      have hjeq : j + 1 = w := by have := of_decide_eq_false hdone; omega
      exact hBb () _ ⟨rfl, hjeq ▸ hBitInv'⟩

@[expose] def waCheckSlotsIoSpec : Spec [i64, i64, i64] [i64] :=
  fun (aig, word, wit, ()) m Q _ =>
    ∃ (aigBs wordBs witBs : List UInt8) (R : Mem 64 → Prop),
      AigBufWf aigBs ∧ WordBufWf aigBs wordBs ∧ WitBufWf wordBs witBs ∧
      (Eq (aigBs.At aig) ⋆ Eq (wordBs.At word) ⋆ Eq (witBs.At wit) ⋆ R) m ∧
      (∀ rc : BitVec 64,
        (rc = 0#64 ∨ (rc = 1#64 ∧
          InSlotsOkRaw aigBs wordBs witBs ∧
          RegSlotsOkRaw aigBs wordBs witBs ∧
          OutSlotsOkRaw aigBs wordBs witBs)) →
        Q (rc, ()) m)

theorem waCheckSlotsIo_wp (Γ : Env)
    (hIn : ∀ xs m Q X, waCheckInSlotsSpec xs m Q X →
      Γ "wa_check_in_slots" [i64, i64, i64] [i64] xs m Q X)
    (hReg : ∀ xs m Q X, waCheckRegSlotsSpec xs m Q X →
      Γ "wa_check_reg_slots" [i64, i64, i64] [i64] xs m Q X)
    (hOut : ∀ xs m Q X, waCheckOutSlotsSpec xs m Q X →
      Γ "wa_check_out_slots" [i64, i64, i64] [i64] xs m Q X) :
    ∀ xs m Q X, waCheckSlotsIoSpec xs m Q X → Func.wp Γ waCheckSlotsIoBody xs m Q X := by
  rintro ⟨aig, word, wit, ⟨⟩⟩ m Q X ⟨aigBs, wordBs, witBs, R, hAWf, hWWf, hWitWf, hm, hQ⟩
  dsimp only [Func.wp, waCheckSlotsIoBody]
  refine stepCall (fun (rc, ()) m1 =>
    m = m1 ∧ (rc = 0#64 ∨ (rc = 1#64 ∧ InSlotsOkRaw aigBs wordBs witBs)))
    (hIn (aig, word, wit, ()) m _ X ⟨aigBs, wordBs, witBs, R, hAWf, hWWf, hWitWf, hm,
      fun rc h => ⟨rfl, h⟩⟩)
    fun ⟨rc1, ⟨⟩⟩ m1 ⟨hm1, hrc1⟩ => ?_
  rcases hm1 with rfl; t_wp_unfold
  rcases hrc1 with rfl | ⟨rfl, hInOk⟩
  · exact ⟨fun _ => hQ 0#64 (Or.inl rfl), fun h => absurd rfl h⟩
  · refine ⟨fun h => absurd h (by decide), fun _ => ?_⟩
    refine stepCall (fun (rc, ()) m2 =>
      m = m2 ∧ (rc = 0#64 ∨ (rc = 1#64 ∧ RegSlotsOkRaw aigBs wordBs witBs)))
      (hReg (aig, word, wit, ()) m _ X ⟨aigBs, wordBs, witBs, R, hAWf, hWWf, hWitWf, hm,
        fun rc h => ⟨rfl, h⟩⟩)
      fun ⟨rc2, ⟨⟩⟩ m2 ⟨hm2, hrc2⟩ => ?_
    rcases hm2 with rfl; t_wp_unfold
    rcases hrc2 with rfl | ⟨rfl, hRegOk⟩
    · exact ⟨fun _ => hQ 0#64 (Or.inl rfl), fun h => absurd rfl h⟩
    · refine ⟨fun h => absurd h (by decide), fun _ => ?_⟩
      refine stepCall (fun (rc, ()) m3 =>
        m = m3 ∧ (rc = 0#64 ∨ (rc = 1#64 ∧ OutSlotsOkRaw aigBs wordBs witBs)))
        (hOut (aig, word, wit, ()) m _ X ⟨aigBs, wordBs, witBs, R, hAWf, hWWf, hWitWf, hm,
          fun rc h => ⟨rfl, h⟩⟩)
        fun ⟨rc3, ⟨⟩⟩ m3 ⟨hm3, hrc3⟩ => ?_
      rcases hm3 with rfl; t_wp_unfold
      rcases hrc3 with rfl | ⟨rfl, hOutOk⟩
      · exact hQ 0#64 (Or.inl rfl)
      · exact hQ 1#64 (Or.inr ⟨rfl, hInOk, hRegOk, hOutOk⟩)

end

end LeanQbe.T.Examples.Quartz.Backend.WordAigNative
