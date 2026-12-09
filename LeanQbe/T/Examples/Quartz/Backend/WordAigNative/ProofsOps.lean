/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Backend.WordAigNative.ProofsIo
import LeanQbe.T.Logic.BytesUnaligned
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Rules
import LeanQbe.T.WPGenLemmas
import LeanQbe.T.FlatLemmas
import LeanQbe.T.OpsLemmas

/-!
# Statement-Checker Separation-Logic WP Proofs (`Quartz.Backend.WordAigNative.ProofsOps`)

Proves the separation-logic WP specifications for the two statement-dispatch checkers in
`wordAigMod`:
- `waCheckWireOp_wp` (`wa_check_wire_op`: `const`, `not`, `extract`, `concat`, `zext`, `sext`,
  `rep`)
- `waCheckGateOp_wp` (`wa_check_gate_op`: `and`, `or`, `xor`, `add`, `sub`, `mul`, `shl`, `lshr`,
  `ashr`, `eq`, `ult`, `slt`, `ite`)
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Backend.WordAigNative

open Std.ExtHashMap
open LeanQbe.T LeanQbe.T.ProofUtil LeanQbe.T.Native
open LeanQbe.T.Examples.Bitblast.Ref
open LeanQbe.T.Examples.Cec.ShardCoverNative

public section

/-- Unfold straight-line `wp` (`let_`, `load`, `jump`, `ret`) and STOP at `jnz`/`group`/`call`. -/
macro "wa_step_straight" : tactic =>
  `(tactic| simp (config := { maxSteps := 600000 }) only [
    LeanQbe.T.wp_let_add_eq, LeanQbe.T.wp_let_sub_eq, LeanQbe.T.wp_let_mul_eq,
    LeanQbe.T.wp_let_and_eq, LeanQbe.T.wp_let_or_eq, LeanQbe.T.wp_let_xor_eq,
    LeanQbe.T.wp_let_shl_eq, LeanQbe.T.wp_let_lshr_eq, LeanQbe.T.wp_let_cmp_eq,
    LeanQbe.T.wp_let_select_eq, LeanQbe.T.wp_let_zext_eq, LeanQbe.T.wp_let_trunc_eq,
    LeanQbe.T.wp_load, LeanQbe.T.wp_jump, LeanQbe.T.wp_ret,
    LeanQbe.T.vals_nil, LeanQbe.T.vals_cons, LeanQbe.T.Arg.val_var, LeanQbe.T.Arg.val_imm,
    LeanQbe.T.Blocks.get_here, LeanQbe.T.Blocks.get_there,
    LeanQbe.T.Ty.hasFloat, LeanQbe.T.Ty.isFloatTree,
    LeanQbe.T.evalBits_eq_beq, LeanQbe.T.evalBits_ult_eq, LeanQbe.T.evalBits_ule_eq,
    LeanQbe.T.lift1, LeanQbe.T.lift2, LeanQbe.T.liftCmp, LeanQbe.T.shl_three,
    cast_eq, Bool.false_or, Bool.or_false, Bool.true_and, Bool.and_true,
    Bool.false_eq_true, Bool.true_eq_false, ite_true, ite_false,
    true_and, and_true, false_implies, true_implies, Option.some.injEq, exists_eq_left',
    BitVec.reduceToNat, Nat.reduceMod, Nat.reduceLeDiff])

theorem bv32_ule_lit (a : UInt32) (n : Nat) (hn : n < 2 ^ 32) :
    a.toBitVec.ule (OfNat.ofNat n) = decide (a.toNat ≤ n) := by
  simp [BitVec.ule, UInt32.toNat_toBitVec, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn]

theorem rdU32At_congr {bs : List UInt8} {a b : Nat} (h : a = b) : rdU32At bs a = rdU32At bs b :=
  congrArg (rdU32At bs) h

theorem wp_jnz_split {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {c : Bool} {t e : Expr Val Cont rs}
    (ht : c = true → wp Γ Q X t m) (he : c = false → wp Γ Q X e m) :
    wp Γ Q X (.jnz (.var c) t e) m := by
  rw [wp_jnz]; exact ⟨ht, he⟩

theorem wp_jnz_eq_split {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {a b : BitVec 64} {t e : Expr Val Cont rs}
    (ht : a = b → wp Γ Q X t m) (he : a ≠ b → wp Γ Q X e m) :
    wp Γ Q X (.jnz (.var (a == b)) t e) m := by
  rw [wp_jnz]; simp only [Arg.val_var, beq_iff_eq, beq_eq_false_iff_ne]; exact ⟨ht, he⟩

/-! ## 1. Bit-Packing Helpers -/

theorem bv64_or_2mul_bit {w b : Nat} (hw : 2 * w + b < 2 ^ 64) (hb : b < 2) :
    (BitVec.ofNat 64 (2 * w) ||| BitVec.ofNat 64 b) = BitVec.ofNat 64 (2 * w + b) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_or, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : 2 * w < 2 ^ 64), Nat.mod_eq_of_lt (by omega : b < 2 ^ 64),
    Nat.mod_eq_of_lt hw]
  have hsh : 2 * w = w <<< 1 := by rw [Nat.shiftLeft_eq]; omega
  rw [hsh, Nat.shiftLeft_add_eq_or_of_lt (by omega : b < 2 ^ 1)]

theorem bv64_pack_shift {w nw kind : Nat}
    (hw : w < 2 ^ 24) (hnw : nw < 2 ^ 24) (hk : kind < 3) :
    ((BitVec.ofNat 64 w ||| BitVec.ofNat 64 (nw * 2 ^ 24)) ||| BitVec.ofNat 64 (kind * 2 ^ 48)) =
      BitVec.ofNat 64 (w + nw * 2 ^ 24 + kind * 2 ^ 48) := by
  have h1 : w + nw * 2 ^ 24 < 2 ^ 48 := by omega
  have h2 : w + nw * 2 ^ 24 + kind * 2 ^ 48 < 2 ^ 64 := by omega
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_or, BitVec.toNat_or, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : w < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : nw * 2 ^ 24 < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : kind * 2 ^ 48 < 2 ^ 64),
    Nat.mod_eq_of_lt h2]
  have hor1 : w ||| nw * 2 ^ 24 = w + nw * 2 ^ 24 := by
    rw [Nat.or_comm, show nw * 2 ^ 24 = nw <<< 24 by rw [Nat.shiftLeft_eq],
      ← Nat.shiftLeft_add_eq_or_of_lt hw, Nat.shiftLeft_eq, Nat.add_comm]
  rw [hor1, Nat.or_comm, show kind * 2 ^ 48 = kind <<< 48 by rw [Nat.shiftLeft_eq],
    ← Nat.shiftLeft_add_eq_or_of_lt h1, Nat.shiftLeft_eq, Nat.add_comm]

/-- Prior-slot literal-bounds invariant: every slot `u < slot` has `sOff u + sW u ≤ nSL`. -/
@[expose] def PriorSlotsFit (witBs : List UInt8) (slot : Nat) : Prop :=
  let nSL := (rdU32At witBs 8).toNat
  ∀ u < slot, (rdU32At witBs (16 + 12 * u)).toNat + (rdU32At witBs (16 + 12 * u + 4)).toNat ≤ nSL

/-! ## 2. `wa_check_wire_op` Specification & WP Proof -/

@[expose] def waCheckWireOpSpec : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun (word, wit, stOffV, slotV, outPtr, outWV, ()) m Q _ =>
    ∃ (aigBs wordBs witBs : List UInt8) (s : Nat) (R1 R2 : Mem 64 → Prop),
      AigBufWf aigBs ∧ WordBufWf aigBs wordBs ∧ WitBufWf wordBs witBs ∧
      let nInS := (rdU32At wordBs 4).toNat
      let nRegS := (rdU32At wordBs 8).toNat
      let nSt := (rdU32At wordBs 12).toNat
      let nOutS := (rdU32At wordBs 16).toNat
      let nC := (rdU32At wordBs 20).toNat
      let nSlots := (rdU32At witBs 4).toNat
      let nSL := (rdU32At witBs 8).toNat
      let nAux := (rdU32At witBs 12).toNat
      let slot := nInS + nRegS + s
      let outOff := (rdU32At witBs (16 + 12 * slot)).toNat
      let outW := (rdU32At witBs (16 + 12 * slot + 4)).toNat
      s < nSt ∧
      outOff + outW ≤ nSL ∧
      outW ≤ waMaxWidth ∧
      PriorSlotsFit witBs slot ∧
      stOffV = BitVec.ofNat 64 (wrdStmtOff nInS nRegS nOutS + 20 * s) ∧
      slotV = BitVec.ofNat 64 slot ∧
      outPtr = wit + BitVec.ofNat 64 (16 + 12 * nSlots + 4 * outOff) ∧
      outWV = BitVec.ofNat 64 outW ∧
      (Eq (wordBs.At word) ⋆ R1) m ∧
      (Eq (witBs.At wit) ⋆ R2) m ∧
      (∀ rc : BitVec 64,
        (rc = 0#64 ∨ (rc = 1#64 ∧
          ∀ g : Aig, StmtWitOk g wordBs witBs nInS nRegS nOutS nSt nC nSlots nSL nAux s)) →
        Q (rc, ()) m)

theorem waCheckWireLo_wp (Γ : Env) :
    ∀ xs m Q X, waCheckWireOpSpec xs m Q X → Func.wp Γ waCheckWireLoBody xs m Q X := by
  rintro ⟨word, wit, stOffV, slotV, outPtr, outWV, ⟨⟩⟩ m Q X
    ⟨aigBs, wordBs, witBs, s, R1, R2, hAWf, hWWf, hWitWf, hsLt, houtFit, houtBd, hPrior,
      hstOffEq, hslotEq, houtPtrEq, houtWEq, hmW, hmWit, hQ⟩
  subst hstOffEq hslotEq houtPtrEq houtWEq
  rcases hAWf with ⟨_, _, _, _, _, _⟩
  rcases hWWf with ⟨hW32, hW64, _, _, hInSBd, hRegSBd, hOutSBd, hStBd, hCBd, hWLen⟩
  rcases hWitWf with ⟨hWit16, hWit64, hSlotsEq, hWitLen⟩
  let nInS := (rdU32At wordBs 4).toNat; let nRegS := (rdU32At wordBs 8).toNat
  let nSt := (rdU32At wordBs 12).toNat; let nOutS := (rdU32At wordBs 16).toNat
  let nC := (rdU32At wordBs 20).toNat; let nSlots := (rdU32At witBs 4).toNat
  let nSL := (rdU32At witBs 8).toNat; let nAux := (rdU32At witBs 12).toNat
  let slot := nInS + nRegS + s
  let outOff := (rdU32At witBs (16 + 12 * slot)).toNat
  let outW := (rdU32At witBs (16 + 12 * slot + 4)).toNat
  let stOff := wrdStmtOff nInS nRegS nOutS + 20 * s
  let slBase := 16 + 12 * nSlots
  have hnSLLt32 : nSL < 2 ^ 32 := (rdU32At witBs 8).toNat_lt
  have houtOffLt32 : outOff < 2 ^ 32 := (rdU32At witBs (16 + 12 * slot)).toNat_lt
  have hstFit : stOff + 20 ≤ wordBs.length := by
    simp only [stOff, wrdTotalBytes, wrdConstOff, wrdOutSOff, wrdNextOff, wrdStmtOff] at hWLen ⊢
    omega
  have hst64 : stOff + 16 < 2 ^ 64 := Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le (by omega) hstFit) hW64
  dsimp only [Func.wp, waCheckWireLoBody]; wa_step_straight
  refine ⟨_, loadVal_u32_At (off := 4) (by omega) hW64 hmW, ?_⟩
  refine ⟨_, loadVal_u32_At (off := 8) (by omega) hW64 hmW, ?_⟩
  refine ⟨_, loadVal_u32_At (off := 12) (by omega) hW64 hmW, ?_⟩
  refine ⟨_, loadVal_u32_At (off := 16) (by omega) hW64 hmW, ?_⟩
  refine ⟨_, loadVal_u32_At (off := 20) (by omega) hW64 hmW, ?_⟩
  refine ⟨_, loadVal_u32_At (off := 4) (by omega) hWit64 hmWit, ?_⟩
  simp only [extuw_toBitVec]
  rw [bv64_mul_lit nSlots 12 (by omega) (by omega) (by decide),
    show nSlots * 12 = 12 * nSlots by omega,
    bv64_lit_add wit 16 (12 * nSlots) (by omega)]
  refine ⟨_, loadVal_u32_At (off := stOff) (by omega) hW64 hmW, ?_⟩
  rw [bv64_add_lit word stOff 4 (by omega)]
  refine ⟨_, loadVal_u32_At (off := stOff + 4) (by omega) hW64 hmW, ?_⟩
  rw [bv64_add_lit word stOff 8 (by omega)]
  refine ⟨_, loadVal_u32_At (off := stOff + 8) (by omega) hW64 hmW, ?_⟩
  rw [bv64_add_lit word stOff 12 (by omega)]
  refine ⟨_, loadVal_u32_At (off := stOff + 12) (by omega) hW64 hmW, ?_⟩
  rw [bv64_add_lit word stOff 16 (by omega)]
  refine ⟨_, loadVal_u32_At (off := stOff + 16) (by omega) hW64 hmW, ?_⟩
  simp only [extuw_toBitVec]
  let tag := (rdU32At wordBs stOff).toNat
  let p0 := (rdU32At wordBs (stOff + 4)).toNat
  let p1 := (rdU32At wordBs (stOff + 8)).toNat
  let p2 := (rdU32At wordBs (stOff + 12)).toNat
  let p3 := (rdU32At wordBs (stOff + 16)).toNat
  have htagLt : tag < 2 ^ 32 := (rdU32At wordBs stOff).toNat_lt
  have hp0Lt : p0 < 2 ^ 32 := (rdU32At wordBs (stOff + 4)).toNat_lt
  have hp1Lt : p1 < 2 ^ 32 := (rdU32At wordBs (stOff + 8)).toNat_lt
  have hp2Lt : p2 < 2 ^ 32 := (rdU32At wordBs (stOff + 12)).toNat_lt
  have hp3Lt : p3 < 2 ^ 32 := (rdU32At wordBs (stOff + 16)).toNat_lt
  have houtFit' : outOff + outW ≤ nSL := houtFit
  have hOutFitSL : slBase + 4 * outOff + 4 * outW ≤ witBs.length := by omega
  have hPriorSL (u : Nat) (hu : u < slot) :
      slBase + 4 * (rdU32At witBs (16 + 12 * u)).toNat +
        4 * (rdU32At witBs (16 + 12 * u + 4)).toNat ≤ witBs.length := by
    have := hPrior u hu; omega
  -- Case 0: const(w=p0, bitOff=p1)
  refine wp_jnz_eq_split (fun ht0 => ?_) (fun _ => ?_)
  · t_wp_unfold
    have ht0N : tag = 0 := (bv64_ofNat_eq_lit_iff (by omega) (by decide)).mp ht0
    refine ⟨fun hwEq => ?_, fun _ => hQ 0#64 (Or.inl rfl)⟩
    have hwEqN : outW = p0 := (bv64_ofNat_eq_iff (by omega) (by omega)).mp hwEq
    rw [bv64_ofNat_add (by omega : p1 + p0 < 2 ^ 64), bv64_ule_ofNat (by omega) (by omega)]
    refine ⟨fun hcFit => ?_, fun _ => hQ 0#64 (Or.inl rfl)⟩
    have hcFitN : p1 + p0 ≤ nC := of_decide_eq_true hcFit
    by_cases hw0 : p0 = 0
    · refine ⟨fun _ => hQ 1#64 (Or.inr ⟨rfl, fun g => by
          dsimp only [StmtWitOk]; rw [show (rdU32At wordBs stOff).toNat = 0 from ht0N]
          exact ⟨houtFit, houtBd, hwEqN, hcFitN,
            fun j hj => absurd (hw0 ▸ hj) (Nat.not_lt_zero j)⟩⟩),
        fun hne => absurd (congrArg (BitVec.ofNat 64) hw0) hne⟩
    · have hwNe : BitVec.ofNat 64 p0 ≠ 0#64 := fun h =>
        hw0 ((bv64_ofNat_eq_lit_iff (by omega) (by decide)).mp h)
      refine ⟨fun h => absurd h hwNe, fun _ => ?_⟩
      rw [bv64_ofNat_add (by omega : nInS + nRegS < 2 ^ 64),
        bv64_ofNat_add (by omega : nInS + nRegS + nOutS < 2 ^ 64),
        show (BitVec.ofNat 64 (nInS + nRegS + nOutS) <<< 2) =
            BitVec.ofNat 64 (4 * (nInS + nRegS + nOutS)) by
          simpa [Nat.mul_comm] using bv64_shl_nat (n := nInS + nRegS + nOutS) (s := 2) (by omega),
        bv64_lit_add_ofNat 32 (4 * (nInS + nRegS + nOutS)) (by omega),
        bv64_mul_lit nSt 20 (by omega) (by omega) (by decide), show nSt * 20 = 20 * nSt by omega,
        bv64_ofNat_add (by omega : 32 + 4 * (nInS + nRegS + nOutS) + 20 * nSt < 2 ^ 64),
        bv64_ofNat_add (by omega : nRegS + nOutS < 2 ^ 64),
        show (BitVec.ofNat 64 (nRegS + nOutS) <<< 2) = BitVec.ofNat 64 (4 * (nRegS + nOutS)) by
          simpa [Nat.mul_comm] using bv64_shl_nat (n := nRegS + nOutS) (s := 2) (by omega),
        bv64_ofNat_add (by omega :
          32 + 4 * (nInS + nRegS + nOutS) + 20 * nSt + 4 * (nRegS + nOutS) < 2 ^ 64)]
      have hcOffEq : 32 + 4 * (nInS + nRegS + nOutS) + 20 * nSt + 4 * (nRegS + nOutS) =
          wrdConstOff nInS nRegS nOutS nSt := by
        simp only [wrdConstOff, wrdOutSOff, wrdNextOff, wrdStmtOff]; omega
      rw [hcOffEq]
      let cBase := wrdConstOff nInS nRegS nOutS nSt
      have hcBaseFit : cBase + 4 * nC ≤ wordBs.length := by
        simp only [cBase, wrdTotalBytes, wrdConstOff, wrdOutSOff, wrdNextOff, wrdStmtOff] at hWLen ⊢
        omega
      let cProp (jLim : Nat) : Prop :=
        ∀ j < jLim,
          let b := rdU32At wordBs (cBase + 4 * (p1 + j))
          (b = 0 ∨ b = 1) ∧ rdU32At witBs (slBase + 4 * (outOff + j)) = b
      refine wp_loop_break_group
        (fun () mEnd => m = mEnd ∧ cProp p0)
        (fun rem (jv, ()) mL =>
          ∃ j : Nat, j < p0 ∧ rem = p0 - j ∧ jv = BitVec.ofNat 64 j ∧ m = mL ∧ cProp j)
        (fun _ () mEnd ⟨hmEnd, hAll⟩ => by
          rcases hmEnd with rfl; dsimp only [Blocks.get_here]; t_wp_unfold
          exact hQ 1#64 (Or.inr ⟨rfl, fun g => by
            dsimp only [StmtWitOk]; rw [show (rdU32At wordBs stOff).toNat = 0 from ht0N]
            exact ⟨houtFit, houtBd, hwEqN, hcFitN, hAll⟩⟩))
        ?_
        (fun _ L _ hL => by
          t_wp_unfold
          exact hL p0 (0, ()) m ⟨0, by omega, by omega, rfl, rfl,
            fun j hj => absurd hj (Nat.not_lt_zero j)⟩)
      rintro B L rem ⟨jv, ⟨⟩⟩ mL hB hL ⟨j, hjLt, hrem, rfl, rfl, hInv⟩
      dsimp only [Blocks.get_here]; t_wp_unfold
      rw [bv64_ofNat_add (by omega : p1 + j < 2 ^ 64),
        show (BitVec.ofNat 64 (p1 + j) <<< 2) = BitVec.ofNat 64 (4 * (p1 + j)) by
          simpa [Nat.mul_comm] using bv64_shl_nat (n := p1 + j) (s := 2) (by omega),
        bv64_add_ofNat word (x := cBase) (y := 4 * (p1 + j))
          (Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le (by omega) hcBaseFit) hW64)]
      refine ⟨_, loadVal_u32_At (off := cBase + 4 * (p1 + j)) (by omega) hW64 hmW, ?_⟩
      let bv := rdU32At wordBs (cBase + 4 * (p1 + j))
      rw [bv32_ule_lit bv 1 (by decide)]
      refine ⟨fun hbOk => ?_, fun _ => hQ 0#64 (Or.inl rfl)⟩
      have hb01 : bv = 0 ∨ bv = 1 := by
        have hle : bv.toNat ≤ 1 := of_decide_eq_true hbOk
        by_cases h0 : bv.toNat = 0
        · left; exact UInt32.toBitVec_inj.mp (BitVec.eq_of_toNat_eq (by simpa using h0))
        · right
          exact UInt32.toBitVec_inj.mp (BitVec.eq_of_toNat_eq (by change bv.toNat = 1; omega))
      rw [show (BitVec.ofNat 64 j <<< 2) = BitVec.ofNat 64 (4 * j) by
            simpa [Nat.mul_comm] using bv64_shl_nat (n := j) (s := 2) (by omega),
          bv64_add_ofNat wit (by omega : slBase + 4 * outOff + 4 * j < 2 ^ 64)]
      refine ⟨_, loadVal_u32_At (off := slBase + 4 * outOff + 4 * j) (by omega) hWit64 hmWit, ?_⟩
      refine ⟨fun heq => ?_, fun _ => hQ 0#64 (Or.inl rfl)⟩
      have heqU := (bv32_eq_iff _ _).mp heq
      rw [bv64_ofNat_add_lit j 1 (by omega), bv64_ult_ofNat (by omega) (by omega)]
      have hInv' : cProp (j + 1) := by
        intro r hr; by_cases hrj : r < j
        · exact hInv r hrj
        · have hreq : r = j := by omega
          subst hreq; exact ⟨hb01, by simpa [Nat.mul_add, Nat.add_assoc] using heqU⟩
      refine ⟨fun hmore => hL (p0 - (j + 1)) _ _ (by have := of_decide_eq_true hmore; omega)
          ⟨j + 1, of_decide_eq_true hmore, rfl, rfl, rfl, hInv'⟩,
        fun hdone => ?_⟩
      have hjeq : j + 1 = p0 := by have := of_decide_eq_false hdone; omega
      exact hB () _ ⟨rfl, hjeq ▸ hInv'⟩
  -- Case 1: not(w=p0, a=p1)
  · wa_step_straight
    refine wp_jnz_eq_split (fun ht1 => ?_) (fun _ => ?_)
    · t_wp_unfold
      have ht1N : tag = 1 := (bv64_ofNat_eq_lit_iff (by omega) (by decide)).mp ht1
      refine ⟨fun hwEq => ?_, fun _ => hQ 0#64 (Or.inl rfl)⟩
      have hwEqN : outW = p0 := (bv64_ofNat_eq_iff (by omega) (by omega)).mp hwEq
      rw [bv64_ult_ofNat (by omega) (by omega)]
      refine ⟨fun haLt => ?_, fun _ => hQ 0#64 (Or.inl rfl)⟩
      have haLtN : p1 < slot := of_decide_eq_true haLt
      rw [bv64_mul_lit p1 12 (by omega) (by omega) (by decide), show p1 * 12 = 12 * p1 by omega,
        bv64_lit_add wit 16 (12 * p1) (by omega)]
      refine ⟨_, loadVal_u32_At (off := 16 + 12 * p1) (by omega) hWit64 hmWit, ?_⟩
      rw [bv64_add_lit wit (16 + 12 * p1) 4 (by omega)]
      refine ⟨_, loadVal_u32_At (off := 16 + 12 * p1 + 4) (by omega) hWit64 hmWit, ?_⟩
      simp only [extuw_toBitVec]
      let aOff := (rdU32At witBs (16 + 12 * p1)).toNat
      let aW := (rdU32At witBs (16 + 12 * p1 + 4)).toNat
      have haOffLt : aOff < 2 ^ 32 := (rdU32At witBs (16 + 12 * p1)).toNat_lt
      have haWLt : aW < 2 ^ 32 := (rdU32At witBs (16 + 12 * p1 + 4)).toNat_lt
      refine ⟨fun haWEq => ?_, fun _ => hQ 0#64 (Or.inl rfl)⟩
      have haWEqN : aW = p0 := (bv64_ofNat_eq_iff (by omega) (by omega)).mp haWEq
      have haFit := hPriorSL p1 haLtN
      by_cases hw0 : p0 = 0
      · refine ⟨fun _ => hQ 1#64 (Or.inr ⟨rfl, fun g => by
            dsimp only [StmtWitOk]; rw [show (rdU32At wordBs stOff).toNat = 1 from ht1N]
            exact ⟨houtFit, houtBd, hwEqN, haLtN, haWEqN,
              fun j hj => absurd (hw0 ▸ hj) (Nat.not_lt_zero j)⟩⟩),
          fun hne => absurd (congrArg (BitVec.ofNat 64) hw0) hne⟩
      · have hwNe : BitVec.ofNat 64 p0 ≠ 0#64 := fun h =>
          hw0 ((bv64_ofNat_eq_lit_iff (by omega) (by decide)).mp h)
        refine ⟨fun h => absurd h hwNe, fun _ => ?_⟩
        rw [show (BitVec.ofNat 64 aOff <<< 2) = BitVec.ofNat 64 (4 * aOff) by
              simpa [Nat.mul_comm] using bv64_shl_nat (n := aOff) (s := 2) (by omega),
            bv64_add_ofNat wit (by omega : slBase + 4 * aOff < 2 ^ 64)]
        let nProp (jLim : Nat) : Prop :=
          ∀ j < jLim, rdU32At witBs (slBase + 4 * (outOff + j)) =
            rdU32At witBs (slBase + 4 * (aOff + j)) ^^^ 1
        refine wp_loop_break_group
          (fun () mEnd => m = mEnd ∧ nProp p0)
          (fun rem (jv, ()) mL =>
            ∃ j : Nat, j < p0 ∧ rem = p0 - j ∧ jv = BitVec.ofNat 64 j ∧ m = mL ∧ nProp j)
          (fun _ () mEnd ⟨hmEnd, hAll⟩ => by
            rcases hmEnd with rfl; dsimp only [Blocks.get_here]; t_wp_unfold
            exact hQ 1#64 (Or.inr ⟨rfl, fun g => by
              dsimp only [StmtWitOk]; rw [show (rdU32At wordBs stOff).toNat = 1 from ht1N]
              exact ⟨houtFit, houtBd, hwEqN, haLtN, haWEqN, hAll⟩⟩))
          ?_
          (fun _ L _ hL => by
            t_wp_unfold
            exact hL p0 (0, ()) m ⟨0, by omega, by omega, rfl, rfl,
              fun j hj => absurd hj (Nat.not_lt_zero j)⟩)
        rintro B L rem ⟨jv, ⟨⟩⟩ mL hB hL ⟨j, hjLt, hrem, rfl, rfl, hInv⟩
        dsimp only [Blocks.get_here]; t_wp_unfold
        rw [show (BitVec.ofNat 64 j <<< 2) = BitVec.ofNat 64 (4 * j) by
              simpa [Nat.mul_comm] using bv64_shl_nat (n := j) (s := 2) (by omega),
            bv64_add_ofNat wit (by omega : slBase + 4 * aOff + 4 * j < 2 ^ 64)]
        refine ⟨_, loadVal_u32_At (off := slBase + 4 * aOff + 4 * j) (by omega) hWit64 hmWit, ?_⟩
        rw [bv64_add_ofNat wit (by omega : slBase + 4 * outOff + 4 * j < 2 ^ 64)]
        refine ⟨_, loadVal_u32_At (off := slBase + 4 * outOff + 4 * j) (by omega) hWit64 hmWit, ?_⟩
        rw [bv32_xor1_eq]
        refine ⟨fun heq => ?_, fun _ => hQ 0#64 (Or.inl rfl)⟩
        have heqU := (bv32_eq_iff _ _).mp heq
        rw [bv64_ofNat_add_lit j 1 (by omega), bv64_ult_ofNat (by omega) (by omega)]
        have hInv' : nProp (j + 1) := by
          intro r hr; by_cases hrj : r < j
          · exact hInv r hrj
          · have hreq : r = j := by omega
            subst hreq; simpa [Nat.mul_add, Nat.add_assoc] using heqU
        refine ⟨fun hmore => hL (p0 - (j + 1)) _ _ (by have := of_decide_eq_true hmore; omega)
            ⟨j + 1, of_decide_eq_true hmore, rfl, rfl, rfl, hInv'⟩,
          fun hdone => ?_⟩
        have hjeq : j + 1 = p0 := by have := of_decide_eq_false hdone; omega
        exact hB () _ ⟨rfl, hjeq ▸ hInv'⟩
    -- Case 14: extract(aw=p0, lo=p1, len=p2, a=p3)
    · wa_step_straight
      refine wp_jnz_eq_split (fun ht14 => ?_) (fun _ => ?_)
      · t_wp_unfold
        have ht14N : tag = 14 := (bv64_ofNat_eq_lit_iff (by omega) (by decide)).mp ht14
        refine ⟨fun hwEq => ?_, fun _ => hQ 0#64 (Or.inl rfl)⟩
        have hwEqN : outW = p2 := (bv64_ofNat_eq_iff (by omega) (by omega)).mp hwEq
        rw [bv64_ult_ofNat (by omega) (by omega)]
        refine ⟨fun haLt => ?_, fun _ => hQ 0#64 (Or.inl rfl)⟩
        have haLtN : p3 < slot := of_decide_eq_true haLt
        rw [bv64_mul_lit p3 12 (by omega) (by omega) (by decide), show p3 * 12 = 12 * p3 by omega,
          bv64_lit_add wit 16 (12 * p3) (by omega)]
        refine ⟨_, loadVal_u32_At (off := 16 + 12 * p3) (by omega) hWit64 hmWit, ?_⟩
        rw [bv64_add_lit wit (16 + 12 * p3) 4 (by omega)]
        refine ⟨_, loadVal_u32_At (off := 16 + 12 * p3 + 4) (by omega) hWit64 hmWit, ?_⟩
        simp only [extuw_toBitVec]
        let aOff := (rdU32At witBs (16 + 12 * p3)).toNat
        let aW := (rdU32At witBs (16 + 12 * p3 + 4)).toNat
        have haOffLt : aOff < 2 ^ 32 := (rdU32At witBs (16 + 12 * p3)).toNat_lt
        have haWLt : aW < 2 ^ 32 := (rdU32At witBs (16 + 12 * p3 + 4)).toNat_lt
        refine ⟨fun haWEq => ?_, fun _ => hQ 0#64 (Or.inl rfl)⟩
        have haWEqN : aW = p0 := (bv64_ofNat_eq_iff (by omega) (by omega)).mp haWEq
        have haFit := hPriorSL p3 haLtN
        by_cases hw0 : p2 = 0
        · refine ⟨fun _ => hQ 1#64 (Or.inr ⟨rfl, fun g => by
              dsimp only [StmtWitOk]; rw [show (rdU32At wordBs stOff).toNat = 14 from ht14N]
              exact ⟨houtFit, houtBd, hwEqN, haLtN, haWEqN,
                fun j hj => absurd (hw0 ▸ hj) (Nat.not_lt_zero j)⟩⟩),
            fun hne => absurd (congrArg (BitVec.ofNat 64) hw0) hne⟩
        · have hwNe : BitVec.ofNat 64 p2 ≠ 0#64 := fun h =>
            hw0 ((bv64_ofNat_eq_lit_iff (by omega) (by decide)).mp h)
          refine ⟨fun h => absurd h hwNe, fun _ => ?_⟩
          rw [show (BitVec.ofNat 64 aOff <<< 2) = BitVec.ofNat 64 (4 * aOff) by
                simpa [Nat.mul_comm] using bv64_shl_nat (n := aOff) (s := 2) (by omega),
              bv64_add_ofNat wit (by omega : slBase + 4 * aOff < 2 ^ 64)]
          let eProp (jLim : Nat) : Prop :=
            ∀ j < jLim, rdU32At witBs (slBase + 4 * (outOff + j)) =
              if p1 + j < p0 then rdU32At witBs (slBase + 4 * (aOff + (p1 + j))) else 0
          refine wp_loop_break_group
            (fun () mEnd => m = mEnd ∧ eProp p2)
            (fun rem (jv, ()) mL =>
              ∃ j : Nat, j < p2 ∧ rem = p2 - j ∧ jv = BitVec.ofNat 64 j ∧ m = mL ∧ eProp j)
            (fun _ () mEnd ⟨hmEnd, hAll⟩ => by
              rcases hmEnd with rfl; dsimp only [Blocks.get_here]; t_wp_unfold
              exact hQ 1#64 (Or.inr ⟨rfl, fun g => by
                dsimp only [StmtWitOk]; rw [show (rdU32At wordBs stOff).toNat = 14 from ht14N]
                exact ⟨houtFit, houtBd, hwEqN, haLtN, haWEqN, hAll⟩⟩))
            ?_
            (fun _ L _ hL => by
              t_wp_unfold
              exact hL p2 (0, ()) m ⟨0, by omega, by omega, rfl, rfl,
                fun j hj => absurd hj (Nat.not_lt_zero j)⟩)
          rintro B L rem ⟨jv, ⟨⟩⟩ mL hB hL ⟨j, hjLt, hrem, rfl, rfl, hInv⟩
          dsimp only [Blocks.get_here]; t_wp_unfold
          rw [show (BitVec.ofNat 64 j <<< 2) = BitVec.ofNat 64 (4 * j) by
                simpa [Nat.mul_comm] using bv64_shl_nat (n := j) (s := 2) (by omega),
              bv64_add_ofNat wit (by omega : slBase + 4 * outOff + 4 * j < 2 ^ 64)]
          refine ⟨_, loadVal_u32_At (off := slBase + 4 * outOff + 4 * j)
            (by omega) hWit64 hmWit, ?_⟩
          rw [bv64_ofNat_add (by omega : p1 + j < 2 ^ 64), bv64_ult_ofNat (by omega) (by omega)]
          refine ⟨fun hinA => ?_, fun houtA => ?_⟩
          · have hinAN : p1 + j < p0 := of_decide_eq_true hinA
            rw [show (BitVec.ofNat 64 (p1 + j) <<< 2) = BitVec.ofNat 64 (4 * (p1 + j)) by
                  simpa [Nat.mul_comm] using bv64_shl_nat (n := p1 + j) (s := 2) (by omega),
                bv64_add_ofNat wit (by omega : slBase + 4 * aOff + 4 * (p1 + j) < 2 ^ 64)]
            refine ⟨_, loadVal_u32_At (off := slBase + 4 * aOff + 4 * (p1 + j)) (by omega)
              hWit64 hmWit, ?_⟩
            refine ⟨fun heq => ?_, fun _ => hQ 0#64 (Or.inl rfl)⟩
            have heqU := (bv32_eq_iff _ _).mp heq
            rw [bv64_ofNat_add_lit j 1 (by omega), bv64_ult_ofNat (by omega) (by omega)]
            have hInv' : eProp (j + 1) := by
              intro r hr; by_cases hrj : r < j
              · exact hInv r hrj
              · have hreq : r = j := by omega
                subst hreq; simpa [hinAN, Nat.mul_add, Nat.add_assoc] using heqU
            refine ⟨fun hmore => hL (p2 - (j + 1)) _ _ (by have := of_decide_eq_true hmore; omega)
                ⟨j + 1, of_decide_eq_true hmore, rfl, rfl, rfl, hInv'⟩,
              fun hdone => ?_⟩
            have hjeq : j + 1 = p2 := by have := of_decide_eq_false hdone; omega
            exact hB () _ ⟨rfl, hjeq ▸ hInv'⟩
          · have houtAN : ¬ p1 + j < p0 := of_decide_eq_false houtA
            refine ⟨fun heq0 => ?_, fun _ => hQ 0#64 (Or.inl rfl)⟩
            have heqU := (bv32_eq_iff _ 0).mp heq0
            rw [bv64_ofNat_add_lit j 1 (by omega), bv64_ult_ofNat (by omega) (by omega)]
            have hInv' : eProp (j + 1) := by
              intro r hr; by_cases hrj : r < j
              · exact hInv r hrj
              · have hreq : r = j := by omega
                subst hreq; simpa [houtAN, Nat.mul_add, Nat.add_assoc] using heqU
            refine ⟨fun hmore => hL (p2 - (j + 1)) _ _ (by have := of_decide_eq_true hmore; omega)
                ⟨j + 1, of_decide_eq_true hmore, rfl, rfl, rfl, hInv'⟩,
              fun hdone => ?_⟩
            have hjeq : j + 1 = p2 := by have := of_decide_eq_false hdone; omega
            exact hB () _ ⟨rfl, hjeq ▸ hInv'⟩
      -- Case 15: concat(w1=p0, w2=p1, hi=p2, lo=p3)
      · wa_step_straight
        refine wp_jnz_eq_split (fun ht15 => ?_)
          (fun _ => by t_wp_unfold; exact hQ 0#64 (Or.inl rfl))
        t_wp_unfold
        have ht15N : tag = 15 := (bv64_ofNat_eq_lit_iff (by omega) (by decide)).mp ht15
        rw [bv64_ofNat_add (by omega : p0 + p1 < 2 ^ 64)]
        refine ⟨fun hwEq => ?_, fun _ => hQ 0#64 (Or.inl rfl)⟩
        have hwEqN : outW = p0 + p1 := (bv64_ofNat_eq_iff (by omega) (by omega)).mp hwEq
        rw [bv64_ult_ofNat (by omega) (by omega)]
        refine ⟨fun hhiLt => ?_, fun _ => hQ 0#64 (Or.inl rfl)⟩
        have hhiLtN : p2 < slot := of_decide_eq_true hhiLt
        rw [bv64_ult_ofNat (by omega) (by omega)]
        refine ⟨fun hloLt => ?_, fun _ => hQ 0#64 (Or.inl rfl)⟩
        have hloLtN : p3 < slot := of_decide_eq_true hloLt
        rw [bv64_mul_lit p2 12 (by omega) (by omega) (by decide), show p2 * 12 = 12 * p2 by omega,
          bv64_lit_add wit 16 (12 * p2) (by omega)]
        refine ⟨_, loadVal_u32_At (off := 16 + 12 * p2) (by omega) hWit64 hmWit, ?_⟩
        rw [bv64_add_lit wit (16 + 12 * p2) 4 (by omega)]
        refine ⟨_, loadVal_u32_At (off := 16 + 12 * p2 + 4) (by omega) hWit64 hmWit, ?_⟩
        rw [bv64_mul_lit p3 12 (by omega) (by omega) (by decide), show p3 * 12 = 12 * p3 by omega,
          bv64_lit_add wit 16 (12 * p3) (by omega)]
        refine ⟨_, loadVal_u32_At (off := 16 + 12 * p3) (by omega) hWit64 hmWit, ?_⟩
        rw [bv64_add_lit wit (16 + 12 * p3) 4 (by omega)]
        refine ⟨_, loadVal_u32_At (off := 16 + 12 * p3 + 4) (by omega) hWit64 hmWit, ?_⟩
        simp only [extuw_toBitVec]
        let hOff := (rdU32At witBs (16 + 12 * p2)).toNat
        let hW := (rdU32At witBs (16 + 12 * p2 + 4)).toNat
        let lOff := (rdU32At witBs (16 + 12 * p3)).toNat
        let lW := (rdU32At witBs (16 + 12 * p3 + 4)).toNat
        have hhOffLt : hOff < 2 ^ 32 := (rdU32At witBs (16 + 12 * p2)).toNat_lt
        have hhWLt : hW < 2 ^ 32 := (rdU32At witBs (16 + 12 * p2 + 4)).toNat_lt
        have hlOffLt : lOff < 2 ^ 32 := (rdU32At witBs (16 + 12 * p3)).toNat_lt
        have hlWLt : lW < 2 ^ 32 := (rdU32At witBs (16 + 12 * p3 + 4)).toNat_lt
        refine ⟨fun hhWEq => ?_, fun _ => hQ 0#64 (Or.inl rfl)⟩
        have hhWEqN : hW = p0 := (bv64_ofNat_eq_iff (by omega) (by omega)).mp hhWEq
        refine ⟨fun hlWEq => ?_, fun _ => hQ 0#64 (Or.inl rfl)⟩
        have hlWEqN : lW = p1 := (bv64_ofNat_eq_iff (by omega) (by omega)).mp hlWEq
        have hhFit := hPriorSL p2 hhiLtN; have hlFit := hPriorSL p3 hloLtN
        by_cases hw0 : p0 + p1 = 0
        · refine ⟨fun _ => hQ 1#64 (Or.inr ⟨rfl, fun g => by
              dsimp only [StmtWitOk]; rw [show (rdU32At wordBs stOff).toNat = 15 from ht15N]
              exact ⟨houtFit, houtBd, hwEqN, hhiLtN, hloLtN, hhWEqN, hlWEqN,
                fun j hj => absurd (hw0 ▸ hj) (Nat.not_lt_zero j)⟩⟩),
            fun hne => absurd (congrArg (BitVec.ofNat 64) hw0) hne⟩
        · have hwNe : BitVec.ofNat 64 (p0 + p1) ≠ 0#64 := fun h =>
            hw0 ((bv64_ofNat_eq_lit_iff (by omega) (by decide)).mp h)
          refine ⟨fun h => absurd h hwNe, fun _ => ?_⟩
          rw [show (BitVec.ofNat 64 hOff <<< 2) = BitVec.ofNat 64 (4 * hOff) by
                simpa [Nat.mul_comm] using bv64_shl_nat (n := hOff) (s := 2) (by omega),
              bv64_add_ofNat wit (by omega : slBase + 4 * hOff < 2 ^ 64),
              show (BitVec.ofNat 64 lOff <<< 2) = BitVec.ofNat 64 (4 * lOff) by
                simpa [Nat.mul_comm] using bv64_shl_nat (n := lOff) (s := 2) (by omega),
              bv64_add_ofNat wit (by omega : slBase + 4 * lOff < 2 ^ 64)]
          let catProp (jLim : Nat) : Prop :=
            ∀ j < jLim, rdU32At witBs (slBase + 4 * (outOff + j)) =
              if j < p1 then rdU32At witBs (slBase + 4 * (lOff + j))
              else rdU32At witBs (slBase + 4 * (hOff + (j - p1)))
          refine wp_loop_break_group
            (fun () mEnd => m = mEnd ∧ catProp (p0 + p1))
            (fun rem (jv, ()) mL =>
              ∃ j : Nat, j < p0 + p1 ∧ rem = p0 + p1 - j ∧ jv = BitVec.ofNat 64 j ∧
              m = mL ∧ catProp j)
            (fun _ () mEnd ⟨hmEnd, hAll⟩ => by
              rcases hmEnd with rfl; dsimp only [Blocks.get_here]; t_wp_unfold
              exact hQ 1#64 (Or.inr ⟨rfl, fun g => by
                dsimp only [StmtWitOk]; rw [show (rdU32At wordBs stOff).toNat = 15 from ht15N]
                exact ⟨houtFit, houtBd, hwEqN, hhiLtN, hloLtN, hhWEqN, hlWEqN, hAll⟩⟩))
            ?_
            (fun _ L _ hL => by
              t_wp_unfold
              exact hL (p0 + p1) (0, ()) m ⟨0, by omega, by omega, rfl, rfl,
                fun j hj => absurd hj (Nat.not_lt_zero j)⟩)
          rintro B L rem ⟨jv, ⟨⟩⟩ mL hB hL ⟨j, hjLt, hrem, rfl, rfl, hInv⟩
          dsimp only [Blocks.get_here]; t_wp_unfold
          rw [show (BitVec.ofNat 64 j <<< 2) = BitVec.ofNat 64 (4 * j) by
                simpa [Nat.mul_comm] using bv64_shl_nat (n := j) (s := 2) (by omega),
              bv64_add_ofNat wit (by omega : slBase + 4 * outOff + 4 * j < 2 ^ 64)]
          refine ⟨_, loadVal_u32_At (off := slBase + 4 * outOff + 4 * j)
            (by omega) hWit64 hmWit, ?_⟩
          rw [bv64_ult_ofNat (by omega) (by omega)]
          refine ⟨fun hinLo => ?_, fun hhi => ?_⟩
          · have hinLoN : j < p1 := of_decide_eq_true hinLo
            rw [bv64_add_ofNat wit (by omega : slBase + 4 * lOff + 4 * j < 2 ^ 64)]
            refine ⟨_, loadVal_u32_At (off := slBase + 4 * lOff + 4 * j)
              (by omega) hWit64 hmWit, ?_⟩
            refine ⟨fun heq => ?_, fun _ => hQ 0#64 (Or.inl rfl)⟩
            have heqU := (bv32_eq_iff _ _).mp heq
            rw [bv64_ofNat_add_lit j 1 (by omega), bv64_ult_ofNat (by omega) (by omega)]
            have hInv' : catProp (j + 1) := by
              intro r hr; by_cases hrj : r < j
              · exact hInv r hrj
              · have hreq : r = j := by omega
                subst hreq; simpa [hinLoN, Nat.mul_add, Nat.add_assoc] using heqU
            refine ⟨fun hmore => hL (p0 + p1 - (j + 1)) _ _
                (by have := of_decide_eq_true hmore; omega)
                ⟨j + 1, of_decide_eq_true hmore, rfl, rfl, rfl, hInv'⟩,
              fun hdone => ?_⟩
            have hjeq : j + 1 = p0 + p1 := by have := of_decide_eq_false hdone; omega
            exact hB () _ ⟨rfl, hjeq ▸ hInv'⟩
          · have hhiN : ¬ j < p1 := of_decide_eq_false hhi
            rw [bv64_sub_ofNat (by omega : p1 ≤ j) (by omega),
              show (BitVec.ofNat 64 (j - p1) <<< 2) = BitVec.ofNat 64 (4 * (j - p1)) by
                simpa [Nat.mul_comm] using bv64_shl_nat (n := j - p1) (s := 2) (by omega),
              bv64_add_ofNat wit (by omega : slBase + 4 * hOff + 4 * (j - p1) < 2 ^ 64)]
            refine ⟨_, loadVal_u32_At (off := slBase + 4 * hOff + 4 * (j - p1)) (by omega)
              hWit64 hmWit, ?_⟩
            refine ⟨fun heq => ?_, fun _ => hQ 0#64 (Or.inl rfl)⟩
            have heqU := (bv32_eq_iff _ _).mp heq
            rw [bv64_ofNat_add_lit j 1 (by omega), bv64_ult_ofNat (by omega) (by omega)]
            have hInv' : catProp (j + 1) := by
              intro r hr; by_cases hrj : r < j
              · exact hInv r hrj
              · have hreq : r = j := by omega
                subst hreq; simpa [hhiN, Nat.mul_add, Nat.add_assoc] using heqU
            refine ⟨fun hmore => hL (p0 + p1 - (j + 1)) _ _
                (by have := of_decide_eq_true hmore; omega)
                ⟨j + 1, of_decide_eq_true hmore, rfl, rfl, rfl, hInv'⟩,
              fun hdone => ?_⟩
            have hjeq : j + 1 = p0 + p1 := by have := of_decide_eq_false hdone; omega
            exact hB () _ ⟨rfl, hjeq ▸ hInv'⟩

theorem waCheckWireHi_wp (Γ : Env) :
    ∀ xs m Q X, waCheckWireOpSpec xs m Q X → Func.wp Γ waCheckWireHiBody xs m Q X := by
  rintro ⟨word, wit, stOffV, slotV, outPtr, outWV, ⟨⟩⟩ m Q X
    ⟨aigBs, wordBs, witBs, s, R1, R2, hAWf, hWWf, hWitWf, hsLt, houtFit, houtBd, hPrior,
      hstOffEq, hslotEq, houtPtrEq, houtWEq, hmW, hmWit, hQ⟩
  subst hstOffEq hslotEq houtPtrEq houtWEq
  rcases hAWf with ⟨_, _, _, _, _, _⟩
  rcases hWWf with ⟨hW32, hW64, _, _, hInSBd, hRegSBd, hOutSBd, hStBd, hCBd, hWLen⟩
  rcases hWitWf with ⟨hWit16, hWit64, hSlotsEq, hWitLen⟩
  let nInS := (rdU32At wordBs 4).toNat; let nRegS := (rdU32At wordBs 8).toNat
  let nSt := (rdU32At wordBs 12).toNat; let nOutS := (rdU32At wordBs 16).toNat
  let nC := (rdU32At wordBs 20).toNat; let nSlots := (rdU32At witBs 4).toNat
  let nSL := (rdU32At witBs 8).toNat; let nAux := (rdU32At witBs 12).toNat
  let slot := nInS + nRegS + s
  let outOff := (rdU32At witBs (16 + 12 * slot)).toNat
  let outW := (rdU32At witBs (16 + 12 * slot + 4)).toNat
  let stOff := wrdStmtOff nInS nRegS nOutS + 20 * s
  let slBase := 16 + 12 * nSlots
  have hnSLLt32 : nSL < 2 ^ 32 := (rdU32At witBs 8).toNat_lt
  have houtOffLt32 : outOff < 2 ^ 32 := (rdU32At witBs (16 + 12 * slot)).toNat_lt
  have hstFit : stOff + 20 ≤ wordBs.length := by
    simp only [stOff, wrdTotalBytes, wrdConstOff, wrdOutSOff, wrdNextOff, wrdStmtOff] at hWLen ⊢
    omega
  have hst64 : stOff + 16 < 2 ^ 64 := Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le (by omega) hstFit) hW64
  dsimp only [Func.wp, waCheckWireHiBody]; t_wp_unfold
  refine ⟨_, loadVal_u32_At (off := 4) (by omega) hWit64 hmWit, ?_⟩
  simp only [extuw_toBitVec]
  rw [bv64_mul_lit nSlots 12 (by omega) (by omega) (by decide),
    show nSlots * 12 = 12 * nSlots by omega,
    bv64_lit_add wit 16 (12 * nSlots) (by omega)]
  refine ⟨_, loadVal_u32_At (off := stOff) (by omega) hW64 hmW, ?_⟩
  rw [bv64_add_lit word stOff 4 (by omega)]
  refine ⟨_, loadVal_u32_At (off := stOff + 4) (by omega) hW64 hmW, ?_⟩
  rw [bv64_add_lit word stOff 8 (by omega)]
  refine ⟨_, loadVal_u32_At (off := stOff + 8) (by omega) hW64 hmW, ?_⟩
  rw [bv64_add_lit word stOff 12 (by omega)]
  refine ⟨_, loadVal_u32_At (off := stOff + 12) (by omega) hW64 hmW, ?_⟩
  simp only [extuw_toBitVec]
  let tag := (rdU32At wordBs stOff).toNat
  let p0 := (rdU32At wordBs (stOff + 4)).toNat
  let p1 := (rdU32At wordBs (stOff + 8)).toNat
  let p2 := (rdU32At wordBs (stOff + 12)).toNat
  have htagLt : tag < 2 ^ 32 := (rdU32At wordBs stOff).toNat_lt
  have hp0Lt : p0 < 2 ^ 32 := (rdU32At wordBs (stOff + 4)).toNat_lt
  have hp1Lt : p1 < 2 ^ 32 := (rdU32At wordBs (stOff + 8)).toNat_lt
  have hp2Lt : p2 < 2 ^ 32 := (rdU32At wordBs (stOff + 12)).toNat_lt
  have houtFit' : outOff + outW ≤ nSL := houtFit
  have hOutFitSL : slBase + 4 * outOff + 4 * outW ≤ witBs.length := by omega
  have hPriorSL (u : Nat) (hu : u < slot) :
      slBase + 4 * (rdU32At witBs (16 + 12 * u)).toNat +
        4 * (rdU32At witBs (16 + 12 * u + 4)).toNat ≤ witBs.length := by
    have := hPrior u hu; omega
  -- Case 16: zext(aw=p0, w'=p1, a=p2)
  refine ⟨fun ht16 => ?_, fun _ => ?_⟩
  · have ht16N : tag = 16 := (bv64_ofNat_eq_lit_iff (by omega) (by decide)).mp ht16
    refine ⟨fun hwEq => ?_, fun _ => hQ 0#64 (Or.inl rfl)⟩
    have hwEqN : outW = p1 := (bv64_ofNat_eq_iff (by omega) (by omega)).mp hwEq
    rw [bv64_ult_ofNat (by omega) (by omega)]
    refine ⟨fun haLt => ?_, fun _ => hQ 0#64 (Or.inl rfl)⟩
    have haLtN : p2 < slot := of_decide_eq_true haLt
    rw [bv64_mul_lit p2 12 (by omega) (by omega) (by decide), show p2 * 12 = 12 * p2 by omega,
      bv64_lit_add wit 16 (12 * p2) (by omega)]
    refine ⟨_, loadVal_u32_At (off := 16 + 12 * p2) (by omega) hWit64 hmWit, ?_⟩
    rw [bv64_add_lit wit (16 + 12 * p2) 4 (by omega)]
    refine ⟨_, loadVal_u32_At (off := 16 + 12 * p2 + 4) (by omega) hWit64 hmWit, ?_⟩
    simp only [extuw_toBitVec]
    let aOff := (rdU32At witBs (16 + 12 * p2)).toNat
    let aW := (rdU32At witBs (16 + 12 * p2 + 4)).toNat
    have haOffLt : aOff < 2 ^ 32 := (rdU32At witBs (16 + 12 * p2)).toNat_lt
    have haWLt : aW < 2 ^ 32 := (rdU32At witBs (16 + 12 * p2 + 4)).toNat_lt
    refine ⟨fun haWEq => ?_, fun _ => hQ 0#64 (Or.inl rfl)⟩
    have haWEqN : aW = p0 := (bv64_ofNat_eq_iff (by omega) (by omega)).mp haWEq
    have haFit := hPriorSL p2 haLtN
    by_cases hw0 : p1 = 0
    · refine ⟨fun _ => hQ 1#64 (Or.inr ⟨rfl, fun g => by
          dsimp only [StmtWitOk]; rw [show (rdU32At wordBs stOff).toNat = 16 from ht16N]
          exact ⟨houtFit, houtBd, hwEqN, haLtN, haWEqN,
            fun j hj => absurd (hw0 ▸ hj) (Nat.not_lt_zero j)⟩⟩),
        fun hne => absurd (congrArg (BitVec.ofNat 64) hw0) hne⟩
    · have hwNe : BitVec.ofNat 64 p1 ≠ 0#64 := fun h =>
        hw0 ((bv64_ofNat_eq_lit_iff (by omega) (by decide)).mp h)
      refine ⟨fun h => absurd h hwNe, fun _ => ?_⟩
      rw [show (BitVec.ofNat 64 aOff <<< 2) = BitVec.ofNat 64 (4 * aOff) by
            simpa [Nat.mul_comm] using bv64_shl_nat (n := aOff) (s := 2) (by omega),
          bv64_add_ofNat wit (by omega : slBase + 4 * aOff < 2 ^ 64)]
      let zProp (jLim : Nat) : Prop :=
        ∀ j < jLim, rdU32At witBs (slBase + 4 * (outOff + j)) =
          if j < p0 then rdU32At witBs (slBase + 4 * (aOff + j)) else 0
      refine wp_loop_break_group
        (fun () mEnd => m = mEnd ∧ zProp p1)
        (fun rem (jv, ()) mL =>
          ∃ j : Nat, j < p1 ∧ rem = p1 - j ∧ jv = BitVec.ofNat 64 j ∧ m = mL ∧ zProp j)
        (fun _ () mEnd ⟨hmEnd, hAll⟩ => by
          rcases hmEnd with rfl; dsimp only [Blocks.get_here]; t_wp_unfold
          exact hQ 1#64 (Or.inr ⟨rfl, fun g => by
            dsimp only [StmtWitOk]; rw [show (rdU32At wordBs stOff).toNat = 16 from ht16N]
            exact ⟨houtFit, houtBd, hwEqN, haLtN, haWEqN, hAll⟩⟩))
        ?_
        (fun _ L _ hL => by
          t_wp_unfold
          exact hL p1 (0, ()) m ⟨0, by omega, by omega, rfl, rfl,
            fun j hj => absurd hj (Nat.not_lt_zero j)⟩)
      rintro B L rem ⟨jv, ⟨⟩⟩ mL hB hL ⟨j, hjLt, hrem, rfl, rfl, hInv⟩
      dsimp only [Blocks.get_here]; t_wp_unfold
      rw [show (BitVec.ofNat 64 j <<< 2) = BitVec.ofNat 64 (4 * j) by
            simpa [Nat.mul_comm] using bv64_shl_nat (n := j) (s := 2) (by omega),
          bv64_add_ofNat wit (by omega : slBase + 4 * outOff + 4 * j < 2 ^ 64)]
      refine ⟨_, loadVal_u32_At (off := slBase + 4 * outOff + 4 * j) (by omega) hWit64 hmWit, ?_⟩
      rw [bv64_ult_ofNat (by omega) (by omega)]
      refine ⟨fun hinA => ?_, fun houtA => ?_⟩
      · have hinAN : j < p0 := of_decide_eq_true hinA
        rw [bv64_add_ofNat wit (by omega : slBase + 4 * aOff + 4 * j < 2 ^ 64)]
        refine ⟨_, loadVal_u32_At (off := slBase + 4 * aOff + 4 * j) (by omega) hWit64 hmWit, ?_⟩
        refine ⟨fun heq => ?_, fun _ => hQ 0#64 (Or.inl rfl)⟩
        have heqU := (bv32_eq_iff _ _).mp heq
        rw [bv64_ofNat_add_lit j 1 (by omega), bv64_ult_ofNat (by omega) (by omega)]
        have hInv' : zProp (j + 1) := by
          intro r hr; by_cases hrj : r < j
          · exact hInv r hrj
          · have hreq : r = j := by omega
            subst hreq; simpa [hinAN, Nat.mul_add, Nat.add_assoc] using heqU
        refine ⟨fun hmore => hL (p1 - (j + 1)) _ _ (by have := of_decide_eq_true hmore; omega)
            ⟨j + 1, of_decide_eq_true hmore, rfl, rfl, rfl, hInv'⟩,
          fun hdone => ?_⟩
        have hjeq : j + 1 = p1 := by have := of_decide_eq_false hdone; omega
        exact hB () _ ⟨rfl, hjeq ▸ hInv'⟩
      · have houtAN : ¬ j < p0 := of_decide_eq_false houtA
        refine ⟨fun heq0 => ?_, fun _ => hQ 0#64 (Or.inl rfl)⟩
        have heqU := (bv32_eq_iff _ 0).mp heq0
        rw [bv64_ofNat_add_lit j 1 (by omega), bv64_ult_ofNat (by omega) (by omega)]
        have hInv' : zProp (j + 1) := by
          intro r hr; by_cases hrj : r < j
          · exact hInv r hrj
          · have hreq : r = j := by omega
            subst hreq; simpa [houtAN, Nat.mul_add, Nat.add_assoc] using heqU
        refine ⟨fun hmore => hL (p1 - (j + 1)) _ _ (by have := of_decide_eq_true hmore; omega)
            ⟨j + 1, of_decide_eq_true hmore, rfl, rfl, rfl, hInv'⟩,
          fun hdone => ?_⟩
        have hjeq : j + 1 = p1 := by have := of_decide_eq_false hdone; omega
        exact hB () _ ⟨rfl, hjeq ▸ hInv'⟩
  -- Case 17: sext(aw=p0, w'=p1, a=p2)
  · refine ⟨fun ht17 => ?_, fun _ => ?_⟩
    · have ht17N : tag = 17 := (bv64_ofNat_eq_lit_iff (by omega) (by decide)).mp ht17
      refine ⟨fun hwEq => ?_, fun _ => hQ 0#64 (Or.inl rfl)⟩
      have hwEqN : outW = p1 := (bv64_ofNat_eq_iff (by omega) (by omega)).mp hwEq
      rw [bv64_ult_ofNat (by omega) (by omega)]
      refine ⟨fun haLt => ?_, fun _ => hQ 0#64 (Or.inl rfl)⟩
      have haLtN : p2 < slot := of_decide_eq_true haLt
      rw [bv64_mul_lit p2 12 (by omega) (by omega) (by decide), show p2 * 12 = 12 * p2 by omega,
        bv64_lit_add wit 16 (12 * p2) (by omega)]
      refine ⟨_, loadVal_u32_At (off := 16 + 12 * p2) (by omega) hWit64 hmWit, ?_⟩
      rw [bv64_add_lit wit (16 + 12 * p2) 4 (by omega)]
      refine ⟨_, loadVal_u32_At (off := 16 + 12 * p2 + 4) (by omega) hWit64 hmWit, ?_⟩
      simp only [extuw_toBitVec]
      let aOff := (rdU32At witBs (16 + 12 * p2)).toNat
      let aW := (rdU32At witBs (16 + 12 * p2 + 4)).toNat
      have haOffLt : aOff < 2 ^ 32 := (rdU32At witBs (16 + 12 * p2)).toNat_lt
      have haWLt : aW < 2 ^ 32 := (rdU32At witBs (16 + 12 * p2 + 4)).toNat_lt
      refine ⟨fun haWEq => ?_, fun _ => hQ 0#64 (Or.inl rfl)⟩
      have haWEqN : aW = p0 := (bv64_ofNat_eq_iff (by omega) (by omega)).mp haWEq
      have haFit := hPriorSL p2 haLtN
      by_cases hw0 : p1 = 0
      · refine ⟨fun _ => hQ 1#64 (Or.inr ⟨rfl, fun g => by
            dsimp only [StmtWitOk]; rw [show (rdU32At wordBs stOff).toNat = 17 from ht17N]
            exact ⟨houtFit, houtBd, hwEqN, haLtN, haWEqN,
              fun j hj => absurd (hw0 ▸ hj) (Nat.not_lt_zero j)⟩⟩),
          fun hne => absurd (congrArg (BitVec.ofNat 64) hw0) hne⟩
      · have hwNe : BitVec.ofNat 64 p1 ≠ 0#64 := fun h =>
          hw0 ((bv64_ofNat_eq_lit_iff (by omega) (by decide)).mp h)
        refine ⟨fun h => absurd h hwNe, fun _ => ?_⟩
        rw [show (BitVec.ofNat 64 aOff <<< 2) = BitVec.ofNat 64 (4 * aOff) by
              simpa [Nat.mul_comm] using bv64_shl_nat (n := aOff) (s := 2) (by omega),
            bv64_add_ofNat wit (by omega : slBase + 4 * aOff < 2 ^ 64)]
        by_cases haw0 : p0 = 0
        · refine ⟨fun _ => ?_, fun hne => absurd (congrArg (BitVec.ofNat 64) haw0) hne⟩
          let s0Prop (jLim : Nat) : Prop :=
            ∀ j < jLim, rdU32At witBs (slBase + 4 * (outOff + j)) = 0
          refine wp_loop_break_group
            (fun () mEnd => m = mEnd ∧ s0Prop p1)
            (fun rem (jv, ()) mL =>
              ∃ j : Nat, j < p1 ∧ rem = p1 - j ∧ jv = BitVec.ofNat 64 j ∧ m = mL ∧ s0Prop j)
            (fun _ () mEnd ⟨hmEnd, hAll⟩ => by
              rcases hmEnd with rfl; dsimp only [Blocks.get_here]; t_wp_unfold
              exact hQ 1#64 (Or.inr ⟨rfl, fun g => by
                dsimp only [StmtWitOk]; rw [show (rdU32At wordBs stOff).toNat = 17 from ht17N]
                refine ⟨houtFit, houtBd, hwEqN, haLtN, haWEqN, fun j hj => ?_⟩
                have h0' :
                    (rdU32At wordBs (wrdStmtOff nInS nRegS nOutS + 20 * s + 4)).toNat = 0 := haw0
                rw [h0']; simpa using hAll j hj⟩))
            ?_
            (fun _ L _ hL => by
              t_wp_unfold
              exact hL p1 (0, ()) m ⟨0, by omega, by omega, rfl, rfl,
                fun j hj => absurd hj (Nat.not_lt_zero j)⟩)
          rintro B L rem ⟨jv, ⟨⟩⟩ mL hB hL ⟨j, hjLt, hrem, rfl, rfl, hInv⟩
          dsimp only [Blocks.get_here]; t_wp_unfold
          rw [show (BitVec.ofNat 64 j <<< 2) = BitVec.ofNat 64 (4 * j) by
                simpa [Nat.mul_comm] using bv64_shl_nat (n := j) (s := 2) (by omega),
              bv64_add_ofNat wit (by omega : slBase + 4 * outOff + 4 * j < 2 ^ 64)]
          refine ⟨_, loadVal_u32_At (off := slBase + 4 * outOff + 4 * j) (by omega)
            hWit64 hmWit, ?_⟩
          refine ⟨fun heq0 => ?_, fun _ => hQ 0#64 (Or.inl rfl)⟩
          have heqU := (bv32_eq_iff _ 0).mp heq0
          rw [bv64_ofNat_add_lit j 1 (by omega), bv64_ult_ofNat (by omega) (by omega)]
          have hInv' : s0Prop (j + 1) := by
            intro r hr; by_cases hrj : r < j
            · exact hInv r hrj
            · have hreq : r = j := by omega
              subst hreq; simpa [Nat.mul_add, Nat.add_assoc] using heqU
          refine ⟨fun hmore => hL (p1 - (j + 1)) _ _ (by have := of_decide_eq_true hmore; omega)
              ⟨j + 1, of_decide_eq_true hmore, rfl, rfl, rfl, hInv'⟩,
            fun hdone => ?_⟩
          have hjeq : j + 1 = p1 := by have := of_decide_eq_false hdone; omega
          exact hB () _ ⟨rfl, hjeq ▸ hInv'⟩
        · have hawNe : BitVec.ofNat 64 p0 ≠ 0#64 := fun h =>
            haw0 ((bv64_ofNat_eq_lit_iff (by omega) (by decide)).mp h)
          refine ⟨fun h => absurd h hawNe, fun _ => ?_⟩
          rw [bv64_sub_lit p0 1 (by omega) (by omega),
            show (BitVec.ofNat 64 (p0 - 1) <<< 2) = BitVec.ofNat 64 (4 * (p0 - 1)) by
              simpa [Nat.mul_comm] using bv64_shl_nat (n := p0 - 1) (s := 2) (by omega),
            bv64_add_ofNat wit (by omega : slBase + 4 * aOff + 4 * (p0 - 1) < 2 ^ 64)]
          refine ⟨_, loadVal_u32_At (off := slBase + 4 * aOff + 4 * (p0 - 1)) (by omega)
            hWit64 hmWit, ?_⟩
          let sProp (jLim : Nat) : Prop :=
            ∀ j < jLim, rdU32At witBs (slBase + 4 * (outOff + j)) =
              if j < p0 then rdU32At witBs (slBase + 4 * (aOff + j))
              else rdU32At witBs (slBase + 4 * (aOff + (p0 - 1)))
          refine wp_loop_break_group
            (fun () mEnd => m = mEnd ∧ sProp p1)
            (fun rem (jv, ()) mL =>
              ∃ j : Nat, j < p1 ∧ rem = p1 - j ∧ jv = BitVec.ofNat 64 j ∧ m = mL ∧ sProp j)
            (fun _ () mEnd ⟨hmEnd, hAll⟩ => by
              rcases hmEnd with rfl; dsimp only [Blocks.get_here]; t_wp_unfold
              exact hQ 1#64 (Or.inr ⟨rfl, fun g => by
                dsimp only [StmtWitOk]; rw [show (rdU32At wordBs stOff).toNat = 17 from ht17N]
                refine ⟨houtFit, houtBd, hwEqN, haLtN, haWEqN, fun j hj => ?_⟩
                change rdU32At witBs (slBase + 4 * (outOff + j)) =
                  if j < p0 then rdU32At witBs (slBase + 4 * (aOff + j))
                  else if 0 < p0 then rdU32At witBs (slBase + 4 * (aOff + (p0 - 1))) else 0
                rw [hAll j hj]
                have hpos : 0 < p0 := by omega
                by_cases hjp : j < p0
                · simp only [hjp, ↓reduceIte]
                · simp only [hjp, ↓reduceIte, hpos]⟩))
            ?_
            (fun _ L _ hL => by
              t_wp_unfold
              exact hL p1 (0, ()) m ⟨0, by omega, by omega, rfl, rfl,
                fun j hj => absurd hj (Nat.not_lt_zero j)⟩)
          rintro B L rem ⟨jv, ⟨⟩⟩ mL hB hL ⟨j, hjLt, hrem, rfl, rfl, hInv⟩
          dsimp only [Blocks.get_here]; t_wp_unfold
          rw [show (BitVec.ofNat 64 j <<< 2) = BitVec.ofNat 64 (4 * j) by
                simpa [Nat.mul_comm] using bv64_shl_nat (n := j) (s := 2) (by omega),
              bv64_add_ofNat wit (by omega : slBase + 4 * outOff + 4 * j < 2 ^ 64)]
          refine ⟨_, loadVal_u32_At (off := slBase + 4 * outOff + 4 * j) (by omega)
            hWit64 hmWit, ?_⟩
          rw [bv64_ult_ofNat (by omega) (by omega)]
          refine ⟨fun hinA => ?_, fun houtA => ?_⟩
          · have hinAN : j < p0 := of_decide_eq_true hinA
            rw [bv64_add_ofNat wit (by omega : slBase + 4 * aOff + 4 * j < 2 ^ 64)]
            refine ⟨_, loadVal_u32_At (off := slBase + 4 * aOff + 4 * j) (by omega)
              hWit64 hmWit, ?_⟩
            refine ⟨fun heq => ?_, fun _ => hQ 0#64 (Or.inl rfl)⟩
            have heqU := (bv32_eq_iff _ _).mp heq
            rw [bv64_ofNat_add_lit j 1 (by omega), bv64_ult_ofNat (by omega) (by omega)]
            have hInv' : sProp (j + 1) := by
              intro r hr; by_cases hrj : r < j
              · exact hInv r hrj
              · have hreq : r = j := by omega
                subst hreq; simpa [hinAN, Nat.mul_add, Nat.add_assoc] using heqU
            refine ⟨fun hmore => hL (p1 - (j + 1)) _ _ (by have := of_decide_eq_true hmore; omega)
                ⟨j + 1, of_decide_eq_true hmore, rfl, rfl, rfl, hInv'⟩,
              fun hdone => ?_⟩
            have hjeq : j + 1 = p1 := by have := of_decide_eq_false hdone; omega
            exact hB () _ ⟨rfl, hjeq ▸ hInv'⟩
          · have houtAN : ¬ j < p0 := of_decide_eq_false houtA
            refine ⟨fun heqS => ?_, fun _ => hQ 0#64 (Or.inl rfl)⟩
            have heqU := (bv32_eq_iff _ _).mp heqS
            rw [bv64_ofNat_add_lit j 1 (by omega), bv64_ult_ofNat (by omega) (by omega)]
            have hInv' : sProp (j + 1) := by
              intro r hr; by_cases hrj : r < j
              · exact hInv r hrj
              · have hreq : r = j := by omega
                subst hreq; simpa [houtAN, Nat.mul_add, Nat.add_assoc] using heqU
            refine ⟨fun hmore => hL (p1 - (j + 1)) _ _ (by have := of_decide_eq_true hmore; omega)
                ⟨j + 1, of_decide_eq_true hmore, rfl, rfl, rfl, hInv'⟩,
              fun hdone => ?_⟩
            have hjeq : j + 1 = p1 := by have := of_decide_eq_false hdone; omega
            exact hB () _ ⟨rfl, hjeq ▸ hInv'⟩
    -- Case 18: rep(ew=p0, n=p1, a=p2)
    · refine ⟨fun ht18 => ?_, fun _ => hQ 0#64 (Or.inl rfl)⟩
      have ht18N : tag = 18 := (bv64_ofNat_eq_lit_iff (by omega) (by decide)).mp ht18
      have hp01Lt64 : p0 * p1 < 2 ^ 64 := by
        have := Nat.mul_lt_mul_of_lt_of_lt hp0Lt hp1Lt; omega
      rw [bv64_mul_ofNat hp01Lt64 (by omega) (by omega)]
      refine ⟨fun hwEq => ?_, fun _ => hQ 0#64 (Or.inl rfl)⟩
      have hwEqN : outW = p0 * p1 := (bv64_ofNat_eq_iff (by omega) hp01Lt64).mp hwEq
      rw [bv64_ult_ofNat (by omega) (by omega)]
      refine ⟨fun haLt => ?_, fun _ => hQ 0#64 (Or.inl rfl)⟩
      have haLtN : p2 < slot := of_decide_eq_true haLt
      rw [bv64_mul_lit p2 12 (by omega) (by omega) (by decide), show p2 * 12 = 12 * p2 by omega,
        bv64_lit_add wit 16 (12 * p2) (by omega)]
      refine ⟨_, loadVal_u32_At (off := 16 + 12 * p2) (by omega) hWit64 hmWit, ?_⟩
      rw [bv64_add_lit wit (16 + 12 * p2) 4 (by omega)]
      refine ⟨_, loadVal_u32_At (off := 16 + 12 * p2 + 4) (by omega) hWit64 hmWit, ?_⟩
      simp only [extuw_toBitVec]
      let aOff := (rdU32At witBs (16 + 12 * p2)).toNat
      let aW := (rdU32At witBs (16 + 12 * p2 + 4)).toNat
      have haOffLt : aOff < 2 ^ 32 := (rdU32At witBs (16 + 12 * p2)).toNat_lt
      have haWLt : aW < 2 ^ 32 := (rdU32At witBs (16 + 12 * p2 + 4)).toNat_lt
      refine ⟨fun haWEq => ?_, fun _ => hQ 0#64 (Or.inl rfl)⟩
      have haWEqN : aW = p0 := (bv64_ofNat_eq_iff (by omega) (by omega)).mp haWEq
      have haFit := hPriorSL p2 haLtN
      by_cases hw0 : p0 * p1 = 0
      · refine ⟨fun _ => hQ 1#64 (Or.inr ⟨rfl, fun g => by
            dsimp only [StmtWitOk]; rw [show (rdU32At wordBs stOff).toNat = 18 from ht18N]
            refine ⟨houtFit, houtBd, hwEqN, haLtN, haWEqN, fun r hr k hk => ?_⟩
            change r < p1 at hr; change k < p0 at hk
            have : 0 < p0 * p1 := Nat.mul_pos (by omega) (by omega); omega⟩),
          fun hne => absurd (congrArg (BitVec.ofNat 64) hw0) hne⟩
      · have hwNe : BitVec.ofNat 64 (p0 * p1) ≠ 0#64 := fun h =>
          hw0 ((bv64_ofNat_eq_lit_iff hp01Lt64 (by decide)).mp h)
        have hp0Pos : 0 < p0 := Nat.pos_of_ne_zero (fun h => hw0 (by simp [h]))
        have hp1Pos : 0 < p1 := Nat.pos_of_ne_zero (fun h => hw0 (by simp [h]))
        refine ⟨fun h => absurd h hwNe, fun _ => ?_⟩
        rw [show (BitVec.ofNat 64 aOff <<< 2) = BitVec.ofNat 64 (4 * aOff) by
              simpa [Nat.mul_comm] using bv64_shl_nat (n := aOff) (s := 2) (by omega),
            bv64_add_ofNat wit (by omega : slBase + 4 * aOff < 2 ^ 64)]
        let rProp (rLim : Nat) : Prop :=
          ∀ r < rLim, ∀ k < p0, rdU32At witBs (slBase + 4 * (outOff + (r * p0 + k))) =
            rdU32At witBs (slBase + 4 * (aOff + k))
        refine wp_loop_break_group
          (fun () mEnd => m = mEnd ∧ rProp p1)
          (fun rem (rv, ()) mL =>
            ∃ r : Nat, r < p1 ∧ rem = p1 - r ∧ rv = BitVec.ofNat 64 r ∧ m = mL ∧ rProp r)
          (fun _ () mEnd ⟨hmEnd, hAll⟩ => by
            rcases hmEnd with rfl; dsimp only [Blocks.get_here]; t_wp_unfold
            exact hQ 1#64 (Or.inr ⟨rfl, fun g => by
              dsimp only [StmtWitOk]; rw [show (rdU32At wordBs stOff).toNat = 18 from ht18N]
              exact ⟨houtFit, houtBd, hwEqN, haLtN, haWEqN, hAll⟩⟩))
          ?_
          (fun _ L _ hL => by
            t_wp_unfold
            exact hL p1 (0, ()) m ⟨0, hp1Pos, by omega, rfl, rfl,
              fun r hr => absurd hr (Nat.not_lt_zero r)⟩)
        rintro Br Lr remr ⟨rv, ⟨⟩⟩ mL hBr hLr ⟨r, hrLt, hremr, rfl, rfl, hRInv⟩
        dsimp only [Blocks.get_here]; t_wp_unfold
        have hrp0Lt : r * p0 + p0 ≤ p0 * p1 := by
          have h1 : (r + 1) * p0 ≤ p1 * p0 := Nat.mul_le_mul_right p0 (by omega)
          rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm p1 p0] at h1; exact h1
        rw [bv64_mul_ofNat (x := r) (y := p0) (by omega) (by omega) (by omega)]
        let kProp (kLim : Nat) : Prop :=
          ∀ k < kLim, rdU32At witBs (slBase + 4 * (outOff + (r * p0 + k))) =
            rdU32At witBs (slBase + 4 * (aOff + k))
        refine wp_loop_break_group
          (fun () mEnd => m = mEnd ∧ kProp p0)
          (fun rem (kv, ()) mL =>
            ∃ k : Nat, k < p0 ∧ rem = p0 - k ∧ kv = BitVec.ofNat 64 k ∧ m = mL ∧ kProp k)
          (fun _ () mEnd ⟨hmEnd, hKAll⟩ => by
            rcases hmEnd with rfl; dsimp only [Blocks.get_here]; t_wp_unfold
            rw [bv64_ofNat_add_lit r 1 (by omega), bv64_ult_ofNat (by omega) (by omega)]
            have hRInv' : rProp (r + 1) := by
              intro q hq; by_cases hqr : q < r
              · exact hRInv q hqr
              · have hqeq : q = r := by omega
                subst hqeq; exact hKAll
            refine ⟨fun hmore => hLr (p1 - (r + 1)) _ _ (by have := of_decide_eq_true hmore; omega)
                ⟨r + 1, of_decide_eq_true hmore, rfl, rfl, rfl, hRInv'⟩,
              fun hdone => ?_⟩
            have hreq : r + 1 = p1 := by have := of_decide_eq_false hdone; omega
            exact hBr () _ ⟨rfl, hreq ▸ hRInv'⟩)
          ?_
          (fun _ L _ hL => by
            t_wp_unfold
            exact hL p0 (0, ()) m ⟨0, hp0Pos, by omega, rfl, rfl,
              fun k hk => absurd hk (Nat.not_lt_zero k)⟩)
        rintro Bk Lk remk ⟨kv, ⟨⟩⟩ mL hBk hLk ⟨k, hkLt, hremk, rfl, rfl, hKInv⟩
        dsimp only [Blocks.get_here]; t_wp_unfold
        rw [show (BitVec.ofNat 64 k <<< 2) = BitVec.ofNat 64 (4 * k) by
              simpa [Nat.mul_comm] using bv64_shl_nat (n := k) (s := 2) (by omega),
            bv64_add_ofNat wit (by omega : slBase + 4 * aOff + 4 * k < 2 ^ 64)]
        refine ⟨_, loadVal_u32_At (off := slBase + 4 * aOff + 4 * k) (by omega)
          hWit64 hmWit, ?_⟩
        rw [bv64_ofNat_add (by omega : r * p0 + k < 2 ^ 64),
          show (BitVec.ofNat 64 (r * p0 + k) <<< 2) = BitVec.ofNat 64 (4 * (r * p0 + k)) by
            simpa [Nat.mul_comm] using bv64_shl_nat (n := r * p0 + k) (s := 2) (by omega),
          bv64_add_ofNat wit (by omega : slBase + 4 * outOff + 4 * (r * p0 + k) < 2 ^ 64)]
        refine ⟨_, loadVal_u32_At (off := slBase + 4 * outOff + 4 * (r * p0 + k))
          (by omega) hWit64 hmWit, ?_⟩
        refine ⟨fun heq => ?_, fun _ => hQ 0#64 (Or.inl rfl)⟩
        have heqU := (bv32_eq_iff _ _).mp heq
        rw [bv64_ofNat_add_lit k 1 (by omega), bv64_ult_ofNat (by omega) (by omega)]
        have hKInv' : kProp (k + 1) := by
          intro q hq; by_cases hqk : q < k
          · exact hKInv q hqk
          · have hqeq : q = k := by omega
            subst hqeq; simpa [Nat.mul_add, Nat.add_assoc] using heqU
        refine ⟨fun hmore => hLk (p0 - (k + 1)) _ _ (by have := of_decide_eq_true hmore; omega)
            ⟨k + 1, of_decide_eq_true hmore, rfl, rfl, rfl, hKInv'⟩,
          fun hdone => ?_⟩
        have hkeq : k + 1 = p0 := by have := of_decide_eq_false hdone; omega
        exact hBk () _ ⟨rfl, hkeq ▸ hKInv'⟩

theorem waCheckWireOp_wp (Γ : Env)
    (hLo : ∀ xs m Q X, waCheckWireOpSpec xs m Q X →
      Γ "wa_check_wire_lo" [i64, i64, i64, i64, i64, i64] [i64] xs m Q X)
    (hHi : ∀ xs m Q X, waCheckWireOpSpec xs m Q X →
      Γ "wa_check_wire_hi" [i64, i64, i64, i64, i64, i64] [i64] xs m Q X) :
    ∀ xs m Q X, waCheckWireOpSpec xs m Q X → Func.wp Γ waCheckWireOpBody xs m Q X := by
  rintro ⟨word, wit, stOffV, slotV, outPtr, outWV, ⟨⟩⟩ m Q X hSpec
  rcases hSpec with ⟨aigBs, wordBs, witBs, s, R1, R2, hAWf, hWWf, hWitWf, hsLt, houtFit, houtBd,
    hPrior, hstOffEq, hslotEq, houtPtrEq, houtWEq, hmW, hmWit, hQ⟩
  have hSpec' : waCheckWireOpSpec (word, wit, stOffV, slotV, outPtr, outWV, ()) m Q X :=
    ⟨aigBs, wordBs, witBs, s, R1, R2, hAWf, hWWf, hWitWf, hsLt, houtFit, houtBd,
      hPrior, hstOffEq, hslotEq, houtPtrEq, houtWEq, hmW, hmWit, hQ⟩
  subst hstOffEq
  rcases hWWf with ⟨hW32, hW64, _, _, hInSBd, hRegSBd, hOutSBd, hStBd, hCBd, hWLen⟩
  let stOff := wrdStmtOff (rdU32At wordBs 4).toNat (rdU32At wordBs 8).toNat
    (rdU32At wordBs 16).toNat + 20 * s
  have hstFit : stOff + 20 ≤ wordBs.length := by
    simp only [stOff, wrdTotalBytes, wrdConstOff, wrdOutSOff, wrdNextOff, wrdStmtOff] at hWLen ⊢
    omega
  dsimp only [Func.wp, waCheckWireOpBody]; t_wp_unfold
  refine ⟨_, loadVal_u32_At (off := stOff) (by omega) hW64 hmW, ?_⟩
  refine ⟨fun _ => ?_, fun _ => ?_⟩
  · exact stepCall Q (hLo _ m Q X hSpec') (fun r m' hr => by t_wp_unfold; exact hr)
  · exact stepCall Q (hHi _ m Q X hSpec') (fun r m' hr => by t_wp_unfold; exact hr)

/-! ## 3. `wa_check_gate_hi`, `wa_check_gate_lo`, `wa_check_gate_op` -/

@[expose] def waCheckGateOpSpec : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun (aig, word, wit, stOffV, slotV, outPtr, ()) m Q _ =>
    ∃ (aigBs wordBs witBs : List UInt8) (s : Nat) (R : Mem 64 → Prop),
      AigBufWf aigBs ∧ WordBufWf aigBs wordBs ∧ WitBufWf wordBs witBs ∧
      let nI := (rdU32At aigBs 4).toNat
      let nL := (rdU32At aigBs 8).toNat
      let nG := (rdU32At aigBs 16).toNat
      let nInS := (rdU32At wordBs 4).toNat
      let nRegS := (rdU32At wordBs 8).toNat
      let nSt := (rdU32At wordBs 12).toNat
      let nOutS := (rdU32At wordBs 16).toNat
      let nC := (rdU32At wordBs 20).toNat
      let nSlots := (rdU32At witBs 4).toNat
      let nSL := (rdU32At witBs 8).toNat
      let nAux := (rdU32At witBs 12).toNat
      let slot := nInS + nRegS + s
      let outOff := (rdU32At witBs (16 + 12 * slot)).toNat
      let outW := (rdU32At witBs (16 + 12 * slot + 4)).toNat
      s < nSt ∧
      outOff + outW ≤ nSL ∧
      outW ≤ waMaxWidth ∧
      PriorSlotsFit witBs slot ∧
      stOffV = BitVec.ofNat 64 (wrdStmtOff nInS nRegS nOutS + 20 * s) ∧
      slotV = BitVec.ofNat 64 slot ∧
      outPtr = wit + BitVec.ofNat 64 (16 + 12 * nSlots + 4 * outOff) ∧
      (Eq (aigBs.At aig) ⋆ Eq (wordBs.At word) ⋆ Eq (witBs.At wit) ⋆ R) m ∧
      (∀ rc : BitVec 64,
        (rc = 0#64 ∨ (rc = 1#64 ∧
          ∀ (g : Aig), g.A = nI + nL → ∀ (hSz : g.nodes.size = nG),
            (∀ i (hi : i < nG), g.nodes[i]'(by omega) =
              (rdU32At aigBs (20 + 8 * i), rdU32At aigBs (20 + 8 * i + 4))) →
            StmtWitOk g wordBs witBs nInS nRegS nOutS nSt nC nSlots nSL nAux s)) →
        Q (rc, ()) m)

private theorem stmtWitOk_of_shift_raw {aigBs wordBs witBs : List UInt8}
    {nInS nRegS nOutS nSt nC nSlots nSL nAux s : Nat} {g : Aig}
    (hMag : rdU32At aigBs 0 = wag1Magic)
    (hA : g.A = (rdU32At aigBs 4).toNat + (rdU32At aigBs 8).toNat)
    (hSz : g.nodes.size = (rdU32At aigBs 16).toNat)
    (hNd : ∀ i (hi : i < (rdU32At aigBs 16).toNat), g.nodes[i]'(by omega) =
      (rdU32At aigBs (20 + 8 * i), rdU32At aigBs (20 + 8 * i + 4))) :
    let stOff := wrdStmtOff nInS nRegS nOutS + 20 * s
    let slot := nInS + nRegS + s
    let slBase := 16 + 12 * nSlots; let auxBase := slBase + 4 * nSL
    let tag := (rdU32At wordBs stOff).toNat
    let p0 := (rdU32At wordBs (stOff + 4)).toNat
    let p1 := (rdU32At wordBs (stOff + 8)).toNat
    let p2 := (rdU32At wordBs (stOff + 12)).toNat
    let p3 := (rdU32At wordBs (stOff + 16)).toNat
    let outOff := (rdU32At witBs (16 + 12 * slot)).toNat
    let outW := (rdU32At witBs (16 + 12 * slot + 4)).toNat
    let ax0 := (rdU32At witBs (16 + 12 * slot + 8)).toNat
    let aOff := (rdU32At witBs (16 + 12 * p2)).toNat
    let sOff := (rdU32At witBs (16 + 12 * p3)).toNat
    (tag = 8 ∨ tag = 9 ∨ tag = 10) →
    outOff + outW ≤ nSL → outW ≤ waMaxWidth →
    outW = p0 → p0 < 2 ^ 24 → p1 < 2 ^ 24 →
    p2 < slot → p3 < slot →
    (rdU32At witBs (16 + 12 * p2 + 4)).toNat = p0 →
    (rdU32At witBs (16 + 12 * p3 + 4)).toNat = p1 →
    ax0 + 3 * p0 * p1 ≤ nAux →
    (∀ p < p1, ∀ j < p0,
      let stageAt (p' j' : Nat) :=
        if p' = 0 then rdU32At witBs (slBase + 4 * aOff + 4 * j')
        else rdU32At witBs (auxBase + 4 * ax0 + 12 * p0 * (p' - 1) + 4 * j')
      CheckIteRaw aigBs (stageAt (p + 1) j) (rdU32At witBs (slBase + 4 * sOff + 4 * p))
        (shiftBitLit (tag - 8) p0 (if p < 24 then 2 ^ p else p0) (stageAt p) j) (stageAt p j)
        (rdU32At witBs (auxBase + 4 * ax0 + 12 * p0 * p + 4 * p0 + 8 * j))
        (rdU32At witBs (auxBase + 4 * ax0 + 12 * p0 * p + 4 * p0 + 8 * j + 4))) →
    (∀ j < p0, rdU32At witBs (slBase + 4 * outOff + 4 * j) =
      if p1 = 0 then rdU32At witBs (slBase + 4 * aOff + 4 * j)
      else rdU32At witBs (auxBase + 4 * ax0 + 12 * p0 * (p1 - 1) + 4 * j)) →
    StmtWitOk g wordBs witBs nInS nRegS nOutS nSt nC nSlots nSL nAux s := by
  intro stOff slot slBase auxBase tag p0 p1 p2 p3 outOff outW ax0 aOff sOff
    ht8910 houtFit houtBd hwEqN hwBdN hnwBdN haLtN hsLtN haWEqN hsWEqN haxFitN hst hcp
  have hAuxEq (k : Nat) : auxBase + 4 * ax0 + 12 * p0 * k =
      auxBase + 4 * (ax0 + 3 * p0 * k) := by
    have : 12 * p0 * k = 4 * (3 * p0 * k) := by
      rw [show 12 * p0 = 4 * (3 * p0) by omega, Nat.mul_assoc]
    omega
  have hStgEq (p j : Nat) :
      (if p = 0 then rdU32At witBs (slBase + 4 * aOff + 4 * j)
       else rdU32At witBs (auxBase + 4 * ax0 + 12 * p0 * (p - 1) + 4 * j)) =
      (if p = 0 then rdU32At witBs (slBase + 4 * (aOff + j))
       else rdU32At witBs (auxBase + 4 * (ax0 + 3 * p0 * (p - 1) + j))) := by
    cases p with
    | zero => simp [Nat.mul_add, Nat.add_assoc]
    | succ p' => simp only [Nat.add_one_ne_zero, ↓reduceIte, hAuxEq]; exact rdU32At_congr (by omega)
  have hIteOk (p : Nat) (hp : p < p1) (j : Nat) (hj : j < p0) :
      CheckIteLit g
        (if p + 1 = 0 then rdU32At witBs (slBase + 4 * (aOff + j))
         else rdU32At witBs (auxBase + 4 * (ax0 + 3 * p0 * (p + 1 - 1) + j)))
        (rdU32At witBs (slBase + 4 * (sOff + p)))
        (shiftBitLit (tag - 8) p0 (if p < 24 then 2 ^ p else p0)
          (fun j' => if p = 0 then rdU32At witBs (slBase + 4 * (aOff + j'))
            else rdU32At witBs (auxBase + 4 * (ax0 + 3 * p0 * (p - 1) + j'))) j)
        (if p = 0 then rdU32At witBs (slBase + 4 * (aOff + j))
         else rdU32At witBs (auxBase + 4 * (ax0 + 3 * p0 * (p - 1) + j)))
        (rdU32At witBs (auxBase + 4 * (ax0 + 3 * p0 * p + p0 + 2 * j)))
        (rdU32At witBs (auxBase + 4 * (ax0 + 3 * p0 * p + p0 + 2 * j + 1))) := by
    have hi := checkIteRaw_to_aig hMag hA hSz hNd (hst p hp j hj)
    have hfn : (fun j' => if p = 0 then rdU32At witBs (slBase + 4 * aOff + 4 * j')
        else rdU32At witBs (auxBase + 4 * ax0 + 12 * p0 * (p - 1) + 4 * j')) =
      (fun j' => if p = 0 then rdU32At witBs (slBase + 4 * (aOff + j'))
        else rdU32At witBs (auxBase + 4 * (ax0 + 3 * p0 * (p - 1) + j'))) := funext (hStgEq p)
    have hSlS : rdU32At witBs (slBase + 4 * sOff + 4 * p) =
        rdU32At witBs (slBase + 4 * (sOff + p)) := rdU32At_congr (by omega)
    have hAx0 : rdU32At witBs (auxBase + 4 * ax0 + 12 * p0 * p + 4 * p0 + 8 * j) =
        rdU32At witBs (auxBase + 4 * (ax0 + 3 * p0 * p + p0 + 2 * j)) :=
      rdU32At_congr (by rw [hAuxEq]; omega)
    have hAx1 : rdU32At witBs (auxBase + 4 * ax0 + 12 * p0 * p + 4 * p0 + 8 * j + 4) =
        rdU32At witBs (auxBase + 4 * (ax0 + 3 * p0 * p + p0 + 2 * j + 1)) :=
      rdU32At_congr (by rw [hAuxEq]; omega)
    simpa only [hStgEq, hfn, hSlS, hAx0, hAx1] using hi
  have hCpOk (j : Nat) (hj : j < p0) :
      rdU32At witBs (slBase + 4 * (outOff + j)) =
        if p1 = 0 then rdU32At witBs (slBase + 4 * (aOff + j))
        else rdU32At witBs (auxBase + 4 * (ax0 + 3 * p0 * (p1 - 1) + j)) := by
    have hSlO : rdU32At witBs (slBase + 4 * outOff + 4 * j) =
        rdU32At witBs (slBase + 4 * (outOff + j)) := rdU32At_congr (by omega)
    simpa only [hStgEq, hSlO] using hcp j hj
  rcases ht8910 with ht8 | ht9 | ht10
  · dsimp only [StmtWitOk]
    rw [show (rdU32At wordBs (wrdStmtOff nInS nRegS nOutS + 20 * s)).toNat = 8 from ht8]
    exact ⟨houtFit, houtBd, hwEqN, hwBdN, hnwBdN, haLtN, hsLtN, haWEqN, hsWEqN, haxFitN,
      fun p hp j hj => by simpa only [ht8] using hIteOk p hp j hj, hCpOk⟩
  · dsimp only [StmtWitOk]
    rw [show (rdU32At wordBs (wrdStmtOff nInS nRegS nOutS + 20 * s)).toNat = 9 from ht9]
    exact ⟨houtFit, houtBd, hwEqN, hwBdN, hnwBdN, haLtN, hsLtN, haWEqN, hsWEqN, haxFitN,
      fun p hp j hj => by simpa only [ht9] using hIteOk p hp j hj, hCpOk⟩
  · dsimp only [StmtWitOk]
    rw [show (rdU32At wordBs (wrdStmtOff nInS nRegS nOutS + 20 * s)).toNat = 10 from ht10]
    exact ⟨houtFit, houtBd, hwEqN, hwBdN, hnwBdN, haLtN, hsLtN, haWEqN, hsWEqN, haxFitN,
      fun p hp j hj => by simpa only [ht10] using hIteOk p hp j hj, hCpOk⟩

private theorem stmtWitOk_of_cmp_raw {aigBs wordBs witBs : List UInt8}
    {nInS nRegS nOutS nSt nC nSlots nSL nAux s : Nat} {g : Aig}
    (hMag : rdU32At aigBs 0 = wag1Magic)
    (hA : g.A = (rdU32At aigBs 4).toNat + (rdU32At aigBs 8).toNat)
    (hSz : g.nodes.size = (rdU32At aigBs 16).toNat)
    (hNd : ∀ i (hi : i < (rdU32At aigBs 16).toNat), g.nodes[i]'(by omega) =
      (rdU32At aigBs (20 + 8 * i), rdU32At aigBs (20 + 8 * i + 4))) :
    let stOff := wrdStmtOff nInS nRegS nOutS + 20 * s
    let slot := nInS + nRegS + s
    let slBase := 16 + 12 * nSlots; let auxBase := slBase + 4 * nSL
    let tag := (rdU32At wordBs stOff).toNat
    let p0 := (rdU32At wordBs (stOff + 4)).toNat
    let p1 := (rdU32At wordBs (stOff + 8)).toNat
    let p2 := (rdU32At wordBs (stOff + 12)).toNat
    let outOff := (rdU32At witBs (16 + 12 * slot)).toNat
    let outW := (rdU32At witBs (16 + 12 * slot + 4)).toNat
    let ax0 := (rdU32At witBs (16 + 12 * slot + 8)).toNat
    let aOff := (rdU32At witBs (16 + 12 * p1)).toNat
    let bOff := (rdU32At witBs (16 + 12 * p2)).toNat
    let isSlt := decide (tag = 13)
    (tag = 12 ∨ tag = 13) →
    outOff + outW ≤ nSL → outW ≤ waMaxWidth →
    outW = 1 → p1 < slot → p2 < slot →
    (rdU32At witBs (16 + 12 * p1 + 4)).toNat = p0 →
    (rdU32At witBs (16 + 12 * p2 + 4)).toNat = p0 →
    ax0 + 9 * p0 ≤ nAux →
    (if p0 = 0 then rdU32At witBs (slBase + 4 * outOff) = 0
      else
        let flip (j : Nat) (l : UInt32) := if isSlt && j == p0 - 1 then l ^^^ 1 else l
        let cinAt (k : Nat) :=
          if k = 0 then 1 else rdU32At witBs (auxBase + 4 * ax0 + 36 * (k - 1) + 32)
        (∀ j < p0,
          let base := auxBase + 4 * ax0 + 36 * j
          CheckFaRaw aigBs (rdU32At witBs (base + 28)) (rdU32At witBs (base + 32))
            (flip j (rdU32At witBs (slBase + 4 * aOff + 4 * j)))
            (flip j (rdU32At witBs (slBase + 4 * bOff + 4 * j)) ^^^ 1) (cinAt j)
            (rdU32At witBs base) (rdU32At witBs (base + 4))
            (rdU32At witBs (base + 8)) (rdU32At witBs (base + 12))
            (rdU32At witBs (base + 16)) (rdU32At witBs (base + 20))
            (rdU32At witBs (base + 24))) ∧
        rdU32At witBs (slBase + 4 * outOff) = cinAt p0 ^^^ 1) →
    StmtWitOk g wordBs witBs nInS nRegS nOutS nSt nC nSlots nSL nAux s := by
  intro stOff slot slBase auxBase tag p0 p1 p2 outOff outW ax0 aOff bOff isSlt
    ht1213 houtFit houtBd hwEq1N haLtN hbLtN haWEqN hbWEqN haxFitN hcmp
  have hSlO : rdU32At witBs (slBase + 4 * outOff) =
      rdU32At witBs (slBase + 4 * (outOff + 0)) := rdU32At_congr (by omega)
  have hcinEq (k : Nat) :
      (if k = 0 then (1 : UInt32)
       else rdU32At witBs (auxBase + 4 * ax0 + 36 * (k - 1) + 32)) =
      (if k = 0 then 1
       else rdU32At witBs (auxBase + 4 * (ax0 + 9 * (k - 1) + 8))) := by
    cases k <;> simp; exact rdU32At_congr (by omega)
  have hBody (b : Bool) (hb : isSlt = b) :
      if p0 = 0 then rdU32At witBs (slBase + 4 * (outOff + 0)) = 0
      else
        (∀ j < p0,
          let fl (l : UInt32) := if (b && j == p0 - 1) = true then l ^^^ 1 else l
          let cin := if j = 0 then 1 else rdU32At witBs (auxBase + 4 * (ax0 + 9 * (j - 1) + 8))
          CheckFaLit g (rdU32At witBs (auxBase + 4 * (ax0 + 9 * j + 7)))
            (rdU32At witBs (auxBase + 4 * (ax0 + 9 * j + 8)))
            (fl (rdU32At witBs (slBase + 4 * (aOff + j))))
            (fl (rdU32At witBs (slBase + 4 * (bOff + j))) ^^^ 1) cin
            (rdU32At witBs (auxBase + 4 * (ax0 + 9 * j)))
            (rdU32At witBs (auxBase + 4 * (ax0 + 9 * j + 1)))
            (rdU32At witBs (auxBase + 4 * (ax0 + 9 * j + 2)))
            (rdU32At witBs (auxBase + 4 * (ax0 + 9 * j + 3)))
            (rdU32At witBs (auxBase + 4 * (ax0 + 9 * j + 4)))
            (rdU32At witBs (auxBase + 4 * (ax0 + 9 * j + 5)))
            (rdU32At witBs (auxBase + 4 * (ax0 + 9 * j + 6)))) ∧
        rdU32At witBs (slBase + 4 * (outOff + 0)) =
          (if p0 = 0 then 1
           else rdU32At witBs (auxBase + 4 * (ax0 + 9 * (p0 - 1) + 8))) ^^^ 1 := by
    by_cases hw0 : p0 = 0
    · simp only [hw0, ↓reduceIte] at hcmp ⊢; simpa only [hSlO] using hcmp
    · simp only [hw0, ↓reduceIte] at hcmp ⊢
      have hLastC : rdU32At witBs (auxBase + 4 * ax0 + 36 * (p0 - 1) + 32) =
          rdU32At witBs (auxBase + 4 * (ax0 + 9 * (p0 - 1) + 8)) := rdU32At_congr (by omega)
      refine ⟨fun j hj => ?_, by simpa only [hSlO, hLastC] using hcmp.2⟩
      have hfa := checkFaRaw_to_aig hMag hA hSz hNd (hcmp.1 j hj)
      have hA' : rdU32At witBs (slBase + 4 * aOff + 4 * j) =
          rdU32At witBs (slBase + 4 * (aOff + j)) := rdU32At_congr (by omega)
      have hB' : rdU32At witBs (slBase + 4 * bOff + 4 * j) =
          rdU32At witBs (slBase + 4 * (bOff + j)) := rdU32At_congr (by omega)
      have hF (d : Nat) : rdU32At witBs (auxBase + 4 * ax0 + 36 * j + 4 * d) =
          rdU32At witBs (auxBase + 4 * (ax0 + 9 * j + d)) := rdU32At_congr (by omega)
      have h0 := by simpa only [Nat.mul_zero, Nat.add_zero] using hF 0
      simpa only [hb, hA', hB', hcinEq, h0, hF 1, hF 2, hF 3, hF 4, hF 5, hF 6, hF 7, hF 8]
        using hfa
  rcases ht1213 with ht12 | ht13
  · dsimp only [StmtWitOk]
    rw [show (rdU32At wordBs (wrdStmtOff nInS nRegS nOutS + 20 * s)).toNat = 12 from ht12]
    exact ⟨houtFit, houtBd, hwEq1N, haLtN, hbLtN, haWEqN, hbWEqN, haxFitN,
      hBody false (by simp [isSlt, ht12])⟩
  · dsimp only [StmtWitOk]
    rw [show (rdU32At wordBs (wrdStmtOff nInS nRegS nOutS + 20 * s)).toNat = 13 from ht13]
    exact ⟨houtFit, houtBd, hwEq1N, haLtN, hbLtN, haWEqN, hbWEqN, haxFitN,
      hBody true (by simp [isSlt, ht13])⟩

private theorem stmtWitOk_of_addsub_raw {aigBs wordBs witBs : List UInt8}
    {nInS nRegS nOutS nSt nC nSlots nSL nAux s : Nat} {g : Aig}
    (hMag : rdU32At aigBs 0 = wag1Magic)
    (hA : g.A = (rdU32At aigBs 4).toNat + (rdU32At aigBs 8).toNat)
    (hSz : g.nodes.size = (rdU32At aigBs 16).toNat)
    (hNd : ∀ i (hi : i < (rdU32At aigBs 16).toNat), g.nodes[i]'(by omega) =
      (rdU32At aigBs (20 + 8 * i), rdU32At aigBs (20 + 8 * i + 4))) :
    let stOff := wrdStmtOff nInS nRegS nOutS + 20 * s
    let slot := nInS + nRegS + s
    let slBase := 16 + 12 * nSlots; let auxBase := slBase + 4 * nSL
    let tag := (rdU32At wordBs stOff).toNat
    let p0 := (rdU32At wordBs (stOff + 4)).toNat
    let p1 := (rdU32At wordBs (stOff + 8)).toNat
    let p2 := (rdU32At wordBs (stOff + 12)).toNat
    let outOff := (rdU32At witBs (16 + 12 * slot)).toNat
    let outW := (rdU32At witBs (16 + 12 * slot + 4)).toNat
    let ax0 := (rdU32At witBs (16 + 12 * slot + 8)).toNat
    let aOff := (rdU32At witBs (16 + 12 * p1)).toNat
    let bOff := (rdU32At witBs (16 + 12 * p2)).toNat
    let isSub := decide (tag = 6)
    (tag = 5 ∨ tag = 6) →
    outOff + outW ≤ nSL → outW ≤ waMaxWidth →
    outW = p0 → p1 < slot → p2 < slot →
    (rdU32At witBs (16 + 12 * p1 + 4)).toNat = p0 →
    (rdU32At witBs (16 + 12 * p2 + 4)).toNat = p0 →
    ax0 + 8 * p0 ≤ nAux →
    (∀ j < p0,
      let cin := if j = 0 then (if isSub then (1 : UInt32) else 0)
        else rdU32At witBs (auxBase + 4 * ax0 + 32 * (j - 1) + 28)
      let bLit := if isSub then rdU32At witBs (slBase + 4 * bOff + 4 * j) ^^^ 1
        else rdU32At witBs (slBase + 4 * bOff + 4 * j)
      let faOff := auxBase + 4 * ax0 + 32 * j
      CheckFaRaw aigBs (rdU32At witBs (slBase + 4 * outOff + 4 * j))
        (rdU32At witBs (faOff + 28)) (rdU32At witBs (slBase + 4 * aOff + 4 * j)) bLit cin
        (rdU32At witBs faOff) (rdU32At witBs (faOff + 4))
        (rdU32At witBs (faOff + 8)) (rdU32At witBs (faOff + 12))
        (rdU32At witBs (faOff + 16)) (rdU32At witBs (faOff + 20))
        (rdU32At witBs (faOff + 24))) →
    StmtWitOk g wordBs witBs nInS nRegS nOutS nSt nC nSlots nSL nAux s := by
  intro stOff slot slBase auxBase tag p0 p1 p2 outOff outW ax0 aOff bOff isSub
    ht56 houtFit houtBd hwEqN haLtN hbLtN haWEqN hbWEqN haxFitN hfa
  have hFaAt (j : Nat) (hj : j < p0) :
      let cin := if j = 0 then (if isSub then (1 : UInt32) else 0)
        else rdU32At witBs (auxBase + 4 * (ax0 + 8 * (j - 1) + 7))
      let bL := if isSub then rdU32At witBs (slBase + 4 * (bOff + j)) ^^^ 1
        else rdU32At witBs (slBase + 4 * (bOff + j))
      CheckFaLit g (rdU32At witBs (slBase + 4 * (outOff + j)))
        (rdU32At witBs (auxBase + 4 * (ax0 + 8 * j + 7)))
        (rdU32At witBs (slBase + 4 * (aOff + j))) bL cin
        (rdU32At witBs (auxBase + 4 * (ax0 + 8 * j)))
        (rdU32At witBs (auxBase + 4 * (ax0 + 8 * j + 1)))
        (rdU32At witBs (auxBase + 4 * (ax0 + 8 * j + 2)))
        (rdU32At witBs (auxBase + 4 * (ax0 + 8 * j + 3)))
        (rdU32At witBs (auxBase + 4 * (ax0 + 8 * j + 4)))
        (rdU32At witBs (auxBase + 4 * (ax0 + 8 * j + 5)))
        (rdU32At witBs (auxBase + 4 * (ax0 + 8 * j + 6))) := by
    have hf := checkFaRaw_to_aig hMag hA hSz hNd (hfa j hj)
    have hO' : rdU32At witBs (slBase + 4 * outOff + 4 * j) =
        rdU32At witBs (slBase + 4 * (outOff + j)) := rdU32At_congr (by omega)
    have hA' : rdU32At witBs (slBase + 4 * aOff + 4 * j) =
        rdU32At witBs (slBase + 4 * (aOff + j)) := rdU32At_congr (by omega)
    have hB' : rdU32At witBs (slBase + 4 * bOff + 4 * j) =
        rdU32At witBs (slBase + 4 * (bOff + j)) := rdU32At_congr (by omega)
    have hcin : (if j = 0 then (if isSub then (1 : UInt32) else 0)
        else rdU32At witBs (auxBase + 4 * ax0 + 32 * (j - 1) + 28)) =
      (if j = 0 then (if isSub then 1 else 0)
        else rdU32At witBs (auxBase + 4 * (ax0 + 8 * (j - 1) + 7))) := by
      cases j <;> simp; exact rdU32At_congr (by omega)
    have hF (d : Nat) : rdU32At witBs (auxBase + 4 * ax0 + 32 * j + 4 * d) =
        rdU32At witBs (auxBase + 4 * (ax0 + 8 * j + d)) := rdU32At_congr (by omega)
    have h0 := by simpa only [Nat.mul_zero, Nat.add_zero] using hF 0
    simpa only [hO', hA', hB', hcin, h0, hF 1, hF 2, hF 3, hF 4, hF 5, hF 6, hF 7] using hf
  rcases ht56 with ht5 | ht6
  · dsimp only [StmtWitOk]
    rw [show (rdU32At wordBs (wrdStmtOff nInS nRegS nOutS + 20 * s)).toNat = 5 from ht5]
    have hfSub : isSub = false := by simp [isSub, ht5]
    exact ⟨houtFit, houtBd, hwEqN, haLtN, hbLtN, haWEqN, hbWEqN, haxFitN,
      fun j hj => by simpa only [hfSub, Bool.false_eq_true, ↓reduceIte] using hFaAt j hj⟩
  · dsimp only [StmtWitOk]
    rw [show (rdU32At wordBs (wrdStmtOff nInS nRegS nOutS + 20 * s)).toNat = 6 from ht6]
    have htSub : isSub = true := by simp [isSub, ht6]
    exact ⟨houtFit, houtBd, hwEqN, haLtN, hbLtN, haWEqN, hbWEqN, haxFitN,
      fun j hj => by simpa only [htSub, ↓reduceIte] using hFaAt j hj⟩

private theorem stmtWitOk_of_mul_raw {aigBs wordBs witBs : List UInt8}
    {nInS nRegS nOutS nSt nC nSlots nSL nAux s : Nat} {g : Aig}
    (hMag : rdU32At aigBs 0 = wag1Magic)
    (hA : g.A = (rdU32At aigBs 4).toNat + (rdU32At aigBs 8).toNat)
    (hSz : g.nodes.size = (rdU32At aigBs 16).toNat)
    (hNd : ∀ i (hi : i < (rdU32At aigBs 16).toNat), g.nodes[i]'(by omega) =
      (rdU32At aigBs (20 + 8 * i), rdU32At aigBs (20 + 8 * i + 4))) :
    let stOff := wrdStmtOff nInS nRegS nOutS + 20 * s
    let slot := nInS + nRegS + s
    let slBase := 16 + 12 * nSlots; let auxBase := slBase + 4 * nSL
    let tag := (rdU32At wordBs stOff).toNat
    let p0 := (rdU32At wordBs (stOff + 4)).toNat
    let p1 := (rdU32At wordBs (stOff + 8)).toNat
    let p2 := (rdU32At wordBs (stOff + 12)).toNat
    let outOff := (rdU32At witBs (16 + 12 * slot)).toNat
    let outW := (rdU32At witBs (16 + 12 * slot + 4)).toNat
    let ax0 := (rdU32At witBs (16 + 12 * slot + 8)).toNat
    let aOff := (rdU32At witBs (16 + 12 * p1)).toNat
    let bOff := (rdU32At witBs (16 + 12 * p2)).toNat
    tag = 7 → 0 < p0 →
    outOff + outW ≤ nSL → outW ≤ waMaxWidth →
    outW = p0 → p1 < slot → p2 < slot →
    (rdU32At witBs (16 + 12 * p1 + 4)).toNat = p0 →
    (rdU32At witBs (16 + 12 * p2 + 4)).toNat = p0 →
    ax0 + 3 * p0 + 12 * p0 * (p0 - 1) ≤ nAux →
    (0 < p0 →
      let accAt (k j : Nat) :=
        if k = 0 then rdU32At witBs (auxBase + 4 * ax0 + 4 * j)
        else rdU32At witBs (auxBase + 4 * ax0 + 12 * p0 + 48 * p0 * (k - 1) + 12 * p0 + 4 * j)
      let termAt (k j : Nat) :=
        rdU32At witBs (auxBase + 4 * ax0 + 12 * p0 + 48 * p0 * (k - 1) + 4 * j)
      (∀ j < p0, CheckIteRaw aigBs (accAt 0 j) (rdU32At witBs (slBase + 4 * bOff))
        (rdU32At witBs (slBase + 4 * aOff + 4 * j)) 0
        (rdU32At witBs (auxBase + 4 * ax0 + 4 * p0 + 8 * j))
        (rdU32At witBs (auxBase + 4 * ax0 + 4 * p0 + 8 * j + 4))) ∧
      (∀ k, 1 ≤ k → k < p0 →
        let base := auxBase + 4 * ax0 + 12 * p0 + 48 * p0 * (k - 1)
        (∀ j < p0, CheckIteRaw aigBs (termAt k j) (rdU32At witBs (slBase + 4 * bOff + 4 * k))
          (if k ≤ j then rdU32At witBs (slBase + 4 * aOff + 4 * (j - k)) else 0) 0
          (rdU32At witBs (base + 4 * p0 + 8 * j))
          (rdU32At witBs (base + 4 * p0 + 8 * j + 4))) ∧
        (∀ j < p0,
          let faOff := base + 16 * p0 + 32 * j
          let cin := if j = 0 then 0 else rdU32At witBs (base + 16 * p0 + 32 * (j - 1) + 28)
          CheckFaRaw aigBs (accAt k j) (rdU32At witBs (faOff + 28))
            (accAt (k - 1) j) (termAt k j) cin
            (rdU32At witBs faOff) (rdU32At witBs (faOff + 4))
            (rdU32At witBs (faOff + 8)) (rdU32At witBs (faOff + 12))
            (rdU32At witBs (faOff + 16)) (rdU32At witBs (faOff + 20))
            (rdU32At witBs (faOff + 24)))) ∧
      (∀ j < p0, rdU32At witBs (slBase + 4 * outOff + 4 * j) = accAt (p0 - 1) j)) →
    StmtWitOk g wordBs witBs nInS nRegS nOutS nSt nC nSlots nSL nAux s := by
  intro stOff slot slBase auxBase tag p0 p1 p2 outOff outW ax0 aOff bOff
    ht7N hp0Pos houtFit houtBd hwEqN haLtN hbLtN haWEqN hbWEqN haxFitN hmul
  dsimp only [StmtWitOk]
  rw [show (rdU32At wordBs (wrdStmtOff nInS nRegS nOutS + 20 * s)).toNat = 7 from ht7N]
  refine ⟨houtFit, houtBd, hwEqN, haLtN, hbLtN, haWEqN, hbWEqN, Or.inr ⟨haxFitN, ?_⟩⟩
  obtain ⟨hst0, hstg, hcp⟩ := hmul hp0Pos
  have h48 (k : Nat) : 48 * p0 * k = 4 * (12 * p0 * k) := by
    rw [show 48 * p0 = 4 * (12 * p0) by omega, Nat.mul_assoc]
  have hAcc (k j : Nat) :
      (if k = 0 then rdU32At witBs (auxBase + 4 * ax0 + 4 * j)
       else rdU32At witBs (auxBase + 4 * ax0 + 12 * p0 +
         48 * p0 * (k - 1) + 12 * p0 + 4 * j)) =
      (if k = 0 then rdU32At witBs (auxBase + 4 * (ax0 + j))
       else rdU32At witBs (auxBase + 4 * (ax0 + 3 * p0 +
         12 * p0 * (k - 1) + 3 * p0 + j))) := by
    cases k <;> simp [h48] <;> exact rdU32At_congr (by omega)
  have hTm (k j : Nat) :
      rdU32At witBs (auxBase + 4 * ax0 + 12 * p0 + 48 * p0 * (k - 1) + 4 * j) =
      rdU32At witBs (auxBase + 4 * (ax0 + 3 * p0 + 12 * p0 * (k - 1) + j)) :=
    rdU32At_congr (by rw [h48]; omega)
  refine ⟨fun j hj => ?_, fun k hk1 hk2 => ⟨fun j hj => ?_, fun j hj => ?_⟩, fun j hj => ?_⟩
  · have hi := checkIteRaw_to_aig hMag hA hSz hNd (hst0 j hj)
    have hA0 : rdU32At witBs (auxBase + 4 * ax0 + 4 * j) =
        rdU32At witBs (auxBase + 4 * (ax0 + j)) := rdU32At_congr (by omega)
    have hB0 : rdU32At witBs (slBase + 4 * bOff) =
        rdU32At witBs (slBase + 4 * (bOff + 0)) := rdU32At_congr (by omega)
    have hAj : rdU32At witBs (slBase + 4 * aOff + 4 * j) =
        rdU32At witBs (slBase + 4 * (aOff + j)) := rdU32At_congr (by omega)
    have hX0 : rdU32At witBs (auxBase + 4 * ax0 + 4 * p0 + 8 * j) =
        rdU32At witBs (auxBase + 4 * (ax0 + p0 + 2 * j)) := rdU32At_congr (by omega)
    have hX1 : rdU32At witBs (auxBase + 4 * ax0 + 4 * p0 + 8 * j + 4) =
        rdU32At witBs (auxBase + 4 * (ax0 + p0 + 2 * j + 1)) := rdU32At_congr (by omega)
    simpa only [↓reduceIte, hA0, hB0, hAj, hX0, hX1] using hi
  · have hi := checkIteRaw_to_aig hMag hA hSz hNd ((hstg k hk1 hk2).1 j hj)
    have hBk : rdU32At witBs (slBase + 4 * bOff + 4 * k) =
        rdU32At witBs (slBase + 4 * (bOff + k)) := rdU32At_congr (by omega)
    have hCond :
        (if k ≤ j then rdU32At witBs (slBase + 4 * aOff + 4 * (j - k)) else 0) =
        (if k ≤ j then rdU32At witBs (slBase + 4 * (aOff + (j - k))) else 0) := by
      by_cases hkj : k ≤ j
      · simp only [hkj, ↓reduceIte]; exact rdU32At_congr (by omega)
      · simp only [hkj, ↓reduceIte]
    have hX0 :
        rdU32At witBs (auxBase + 4 * ax0 + 12 * p0 + 48 * p0 * (k - 1) + 4 * p0 + 8 * j) =
        rdU32At witBs (auxBase + 4 * (ax0 + 3 * p0 + 12 * p0 * (k - 1) + p0 + 2 * j)) :=
      rdU32At_congr (by rw [h48]; omega)
    have hX1 :
        rdU32At witBs (auxBase + 4 * ax0 + 12 * p0 + 48 * p0 * (k - 1) + 4 * p0 + 8 * j + 4) =
        rdU32At witBs (auxBase + 4 * (ax0 + 3 * p0 + 12 * p0 * (k - 1) + p0 + 2 * j + 1)) :=
      rdU32At_congr (by rw [h48]; omega)
    simpa only [hTm, hBk, hCond, hX0, hX1] using hi
  · have hf := checkFaRaw_to_aig hMag hA hSz hNd ((hstg k hk1 hk2).2 j hj)
    have hCin : (if j = 0 then (0 : UInt32)
        else rdU32At witBs (auxBase + 4 * ax0 + 12 * p0 +
          48 * p0 * (k - 1) + 16 * p0 + 32 * (j - 1) + 28)) =
      (if j = 0 then 0
        else rdU32At witBs (auxBase + 4 * (ax0 + 3 * p0 +
          12 * p0 * (k - 1) + 4 * p0 + 8 * (j - 1) + 7))) := by
      cases j <;> simp [h48]; exact rdU32At_congr (by omega)
    have hF (d : Nat) :
        rdU32At witBs (auxBase + 4 * ax0 + 12 * p0 + 48 * p0 * (k - 1) +
          16 * p0 + 32 * j + 4 * d) =
        rdU32At witBs (auxBase + 4 * (ax0 + 3 * p0 + 12 * p0 * (k - 1) +
          4 * p0 + 8 * j + d)) := rdU32At_congr (by rw [h48]; omega)
    have h0 := by simpa only [Nat.mul_zero, Nat.add_zero] using hF 0
    simpa only [hAcc, hTm, hCin, h0, hF 1, hF 2, hF 3, hF 4, hF 5, hF 6, hF 7] using hf
  · have hSlO : rdU32At witBs (slBase + 4 * outOff + 4 * j) =
        rdU32At witBs (slBase + 4 * (outOff + j)) := rdU32At_congr (by omega)
    simpa only [hAcc, hSlO] using hcp j hj

/-- Shared `StmtWitOk` postcondition for `wa_check_gate_{hi,lo,op}`. -/
private abbrev GateStmtPost (aigBs wordBs witBs : List UInt8) (s : Nat) : Prop :=
  ∀ (g : Aig), g.A = (rdU32At aigBs 4).toNat + (rdU32At aigBs 8).toNat →
    ∀ (hSz : g.nodes.size = (rdU32At aigBs 16).toNat),
    (∀ i (hi : i < (rdU32At aigBs 16).toNat), g.nodes[i]'(by omega) =
      (rdU32At aigBs (20 + 8 * i), rdU32At aigBs (20 + 8 * i + 4))) →
    StmtWitOk g wordBs witBs (rdU32At wordBs 4).toNat (rdU32At wordBs 8).toNat
      (rdU32At wordBs 16).toNat (rdU32At wordBs 12).toNat (rdU32At wordBs 20).toNat
      (rdU32At witBs 4).toNat (rdU32At witBs 8).toNat (rdU32At witBs 12).toNat s

theorem waCheckGateHi_wp (Γ : Env)
    (hIte : ∀ xs m Q X, waCheckIteSpec xs m Q X →
      Γ "wa_check_ite" [i64, i32, i32, i32, i32, i64] [i64] xs m Q X)
    (hCmp : ∀ xs m Q X, waCheckCmpSpec xs m Q X →
      Γ "wa_check_cmp" [i64, i64, i64, i64, i64, i64] [i64] xs m Q X)
    (hEq : ∀ xs m Q X, waCheckEqSpec xs m Q X →
      Γ "wa_check_eq" [i64, i64, i64, i64, i64, i64] [i64] xs m Q X)
    (hSh : ∀ xs m Q X, waCheckShiftSpec xs m Q X →
      Γ "wa_check_shift" [i64, i64, i64, i64, i64, i64] [i64] xs m Q X) :
    ∀ xs m Q X, waCheckGateOpSpec xs m Q X → Func.wp Γ waCheckGateHiBody xs m Q X := by
  rintro ⟨aig, word, wit, stOffV, slotV, outPtr, ⟨⟩⟩ m Q X
    ⟨aigBs, wordBs, witBs, s, R, hAWf, hWWf, hWitWf, hsLt, houtFit, houtBd, hPrior,
      hstOffEq, hslotEq, houtPtrEq, hm, hQ⟩
  subst hstOffEq hslotEq houtPtrEq
  have hmA : (Eq (aigBs.At aig) ⋆ (Eq (wordBs.At word) ⋆ Eq (witBs.At wit) ⋆ R)) m := sep_ac hm
  have hmW : (Eq (wordBs.At word) ⋆ (Eq (aigBs.At aig) ⋆ Eq (witBs.At wit) ⋆ R)) m := sep_ac hm
  have hmWit : (Eq (witBs.At wit) ⋆ (Eq (aigBs.At aig) ⋆ Eq (wordBs.At word) ⋆ R)) m := sep_ac hm
  have hAWf' := hAWf.toAigGatesWf
  rcases hAWf with ⟨hA20, hA64, hATot, hAOBd, hALen, hAMag⟩
  rcases hWWf with ⟨hW32, hW64, _, _, hInSBd, hRegSBd, hOutSBd, hStBd, hCBd, hWLen⟩
  rcases hWitWf with ⟨hWit16, hWit64, hSlotsEq, hWitLen⟩
  let nInS := (rdU32At wordBs 4).toNat; let nRegS := (rdU32At wordBs 8).toNat
  let nSt := (rdU32At wordBs 12).toNat; let nOutS := (rdU32At wordBs 16).toNat
  let nC := (rdU32At wordBs 20).toNat; let nSlots := (rdU32At witBs 4).toNat
  let nSL := (rdU32At witBs 8).toNat; let nAux := (rdU32At witBs 12).toNat
  let slot := nInS + nRegS + s
  let outOff := (rdU32At witBs (16 + 12 * slot)).toNat
  let outW := (rdU32At witBs (16 + 12 * slot + 4)).toNat
  let ax0 := (rdU32At witBs (16 + 12 * slot + 8)).toNat
  let stOff := wrdStmtOff nInS nRegS nOutS + 20 * s
  let slBase := 16 + 12 * nSlots
  let auxBase := slBase + 4 * nSL
  have hnSLLt32 : nSL < 2 ^ 32 := (rdU32At witBs 8).toNat_lt
  have hnAuxLt32 : nAux < 2 ^ 32 := (rdU32At witBs 12).toNat_lt
  have houtOffLt32 : outOff < 2 ^ 32 := (rdU32At witBs (16 + 12 * slot)).toNat_lt
  have hax0Lt32 : ax0 < 2 ^ 32 := (rdU32At witBs (16 + 12 * slot + 8)).toNat_lt
  have hstFit : stOff + 20 ≤ wordBs.length := by
    simp only [stOff, wrdTotalBytes, wrdConstOff, wrdOutSOff, wrdNextOff, wrdStmtOff] at hWLen ⊢
    omega
  have hst64 : stOff + 16 < 2 ^ 64 := Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le (by omega) hstFit) hW64
  dsimp only [Func.wp, waCheckGateHiBody]; wa_step_straight
  refine ⟨_, loadVal_u32_At (off := 4) (by omega) hWit64 hmWit, ?_⟩
  refine ⟨_, loadVal_u32_At (off := 8) (by omega) hWit64 hmWit, ?_⟩
  refine ⟨_, loadVal_u32_At (off := 12) (by omega) hWit64 hmWit, ?_⟩
  simp only [extuw_toBitVec]
  rw [bv64_mul_lit nSlots 12 (by omega) (by omega) (by decide),
    show nSlots * 12 = 12 * nSlots by omega,
    bv64_lit_add wit 16 (12 * nSlots) (by omega),
    show (BitVec.ofNat 64 nSL <<< 2) = BitVec.ofNat 64 (4 * nSL) by
      simpa [Nat.mul_comm] using bv64_shl_nat (n := nSL) (s := 2) (by omega),
    bv64_add_ofNat wit (by omega : slBase + 4 * nSL < 2 ^ 64),
    bv64_mul_lit slot 12 (by omega) (by omega) (by decide), show slot * 12 = 12 * slot by omega,
    bv64_lit_add wit 16 (12 * slot) (by omega),
    bv64_add_lit wit (16 + 12 * slot) 4 (by omega)]
  refine ⟨_, loadVal_u32_At (off := 16 + 12 * slot + 4) (by omega) hWit64 hmWit, ?_⟩
  rw [bv64_add_lit wit (16 + 12 * slot) 8 (by omega)]
  refine ⟨_, loadVal_u32_At (off := 16 + 12 * slot + 8) (by omega) hWit64 hmWit, ?_⟩
  simp only [extuw_toBitVec]
  rw [show (BitVec.ofNat 64 ax0 <<< 2) = BitVec.ofNat 64 (4 * ax0) by
        simpa [Nat.mul_comm] using bv64_shl_nat (n := ax0) (s := 2) (by omega),
      bv64_add_ofNat wit (by omega : auxBase + 4 * ax0 < 2 ^ 64)]
  refine ⟨_, loadVal_u32_At (off := stOff) (by omega) hW64 hmW, ?_⟩
  rw [bv64_add_lit word stOff 4 (by omega)]
  refine ⟨_, loadVal_u32_At (off := stOff + 4) (by omega) hW64 hmW, ?_⟩
  rw [bv64_add_lit word stOff 8 (by omega)]
  refine ⟨_, loadVal_u32_At (off := stOff + 8) (by omega) hW64 hmW, ?_⟩
  rw [bv64_add_lit word stOff 12 (by omega)]
  refine ⟨_, loadVal_u32_At (off := stOff + 12) (by omega) hW64 hmW, ?_⟩
  rw [bv64_add_lit word stOff 16 (by omega)]
  refine ⟨_, loadVal_u32_At (off := stOff + 16) (by omega) hW64 hmW, ?_⟩
  simp only [extuw_toBitVec]
  let tag := (rdU32At wordBs stOff).toNat
  let p0 := (rdU32At wordBs (stOff + 4)).toNat
  let p1 := (rdU32At wordBs (stOff + 8)).toNat
  let p2 := (rdU32At wordBs (stOff + 12)).toNat
  let p3 := (rdU32At wordBs (stOff + 16)).toNat
  have htagLt : tag < 2 ^ 32 := (rdU32At wordBs stOff).toNat_lt
  have hp0Lt : p0 < 2 ^ 32 := (rdU32At wordBs (stOff + 4)).toNat_lt
  have hp1Lt : p1 < 2 ^ 32 := (rdU32At wordBs (stOff + 8)).toNat_lt
  have hp2Lt : p2 < 2 ^ 32 := (rdU32At wordBs (stOff + 12)).toNat_lt
  have hp3Lt : p3 < 2 ^ 32 := (rdU32At wordBs (stOff + 16)).toNat_lt
  have houtFit' : outOff + outW ≤ nSL := houtFit
  have hOutFitSL : slBase + 4 * outOff + 4 * outW ≤ witBs.length := by omega
  have hPriorSL (u : Nat) (hu : u < slot) :
      slBase + 4 * (rdU32At witBs (16 + 12 * u)).toNat +
        4 * (rdU32At witBs (16 + 12 * u + 4)).toNat ≤ witBs.length := by
    have := hPrior u hu; omega
  -- Case 19: ite(w=p0, c=p1, t=p2, f=p3)
  refine wp_jnz_eq_split (fun ht19 => ?_) (fun _ => ?_)
  · t_wp_unfold
    have ht19N : tag = 19 := (bv64_ofNat_eq_lit_iff (by omega) (by decide)).mp ht19
    refine ⟨fun hwEq => ?_, fun _ => hQ 0#64 (Or.inl rfl)⟩
    have hwEqN : outW = p0 := (bv64_ofNat_eq_iff (by omega) (by omega)).mp hwEq
    rw [bv64_ult_ofNat (by omega) (by omega)]
    refine ⟨fun hcLt => ?_, fun _ => hQ 0#64 (Or.inl rfl)⟩
    have hcLtN : p1 < slot := of_decide_eq_true hcLt
    rw [bv64_ult_ofNat (by omega) (by omega)]
    refine ⟨fun htLt => ?_, fun _ => hQ 0#64 (Or.inl rfl)⟩
    have htLtN : p2 < slot := of_decide_eq_true htLt
    rw [bv64_ult_ofNat (by omega) (by omega)]
    refine ⟨fun hfLt => ?_, fun _ => hQ 0#64 (Or.inl rfl)⟩
    have hfLtN : p3 < slot := of_decide_eq_true hfLt
    rw [bv64_mul_lit p1 12 (by omega) (by omega) (by decide), show p1 * 12 = 12 * p1 by omega,
      bv64_lit_add wit 16 (12 * p1) (by omega)]
    refine ⟨_, loadVal_u32_At (off := 16 + 12 * p1) (by omega) hWit64 hmWit, ?_⟩
    rw [bv64_add_lit wit (16 + 12 * p1) 4 (by omega)]
    refine ⟨_, loadVal_u32_At (off := 16 + 12 * p1 + 4) (by omega) hWit64 hmWit, ?_⟩
    rw [bv64_mul_lit p2 12 (by omega) (by omega) (by decide), show p2 * 12 = 12 * p2 by omega,
      bv64_lit_add wit 16 (12 * p2) (by omega)]
    refine ⟨_, loadVal_u32_At (off := 16 + 12 * p2) (by omega) hWit64 hmWit, ?_⟩
    rw [bv64_add_lit wit (16 + 12 * p2) 4 (by omega)]
    refine ⟨_, loadVal_u32_At (off := 16 + 12 * p2 + 4) (by omega) hWit64 hmWit, ?_⟩
    rw [bv64_mul_lit p3 12 (by omega) (by omega) (by decide), show p3 * 12 = 12 * p3 by omega,
      bv64_lit_add wit 16 (12 * p3) (by omega)]
    refine ⟨_, loadVal_u32_At (off := 16 + 12 * p3) (by omega) hWit64 hmWit, ?_⟩
    rw [bv64_add_lit wit (16 + 12 * p3) 4 (by omega)]
    refine ⟨_, loadVal_u32_At (off := 16 + 12 * p3 + 4) (by omega) hWit64 hmWit, ?_⟩
    simp only [extuw_toBitVec]
    let cOff := (rdU32At witBs (16 + 12 * p1)).toNat
    let cW := (rdU32At witBs (16 + 12 * p1 + 4)).toNat
    let tOff := (rdU32At witBs (16 + 12 * p2)).toNat
    let tW := (rdU32At witBs (16 + 12 * p2 + 4)).toNat
    let fOff := (rdU32At witBs (16 + 12 * p3)).toNat
    let fW := (rdU32At witBs (16 + 12 * p3 + 4)).toNat
    have hcOffLt : cOff < 2 ^ 32 := (rdU32At witBs (16 + 12 * p1)).toNat_lt
    have hcWLt : cW < 2 ^ 32 := (rdU32At witBs (16 + 12 * p1 + 4)).toNat_lt
    have htOffLt : tOff < 2 ^ 32 := (rdU32At witBs (16 + 12 * p2)).toNat_lt
    have htWLt : tW < 2 ^ 32 := (rdU32At witBs (16 + 12 * p2 + 4)).toNat_lt
    have hfOffLt : fOff < 2 ^ 32 := (rdU32At witBs (16 + 12 * p3)).toNat_lt
    have hfWLt : fW < 2 ^ 32 := (rdU32At witBs (16 + 12 * p3 + 4)).toNat_lt
    refine ⟨fun hcWEq => ?_, fun _ => hQ 0#64 (Or.inl rfl)⟩
    have hcWEqN : cW = 1 := (bv64_ofNat_eq_lit_iff (by omega) (by decide)).mp hcWEq
    refine ⟨fun htWEq => ?_, fun _ => hQ 0#64 (Or.inl rfl)⟩
    have htWEqN : tW = p0 := (bv64_ofNat_eq_iff (by omega) (by omega)).mp htWEq
    refine ⟨fun hfWEq => ?_, fun _ => hQ 0#64 (Or.inl rfl)⟩
    have hfWEqN : fW = p0 := (bv64_ofNat_eq_iff (by omega) (by omega)).mp hfWEq
    rw [show (BitVec.ofNat 64 p0 <<< 1) = BitVec.ofNat 64 (2 * p0) by
          simpa [Nat.mul_comm] using bv64_shl_nat (n := p0) (s := 1) (by omega),
        bv64_ofNat_add (by omega : ax0 + 2 * p0 < 2 ^ 64), bv64_ule_ofNat (by omega) (by omega)]
    refine ⟨fun haxFit => ?_, fun _ => hQ 0#64 (Or.inl rfl)⟩
    have haxFitN : ax0 + 2 * p0 ≤ nAux := of_decide_eq_true haxFit
    have hcFit := hPriorSL p1 hcLtN
    have htFit := hPriorSL p2 htLtN; have hfFit := hPriorSL p3 hfLtN
    by_cases hw0 : p0 = 0
    · refine ⟨fun _ => hQ 1#64 (Or.inr ⟨rfl, fun g _ _ _ => by
          dsimp only [StmtWitOk]; rw [show (rdU32At wordBs stOff).toNat = 19 from ht19N]
          exact ⟨houtFit, houtBd, hwEqN, hcLtN, htLtN, hfLtN, hcWEqN, htWEqN, hfWEqN, haxFitN,
            fun j hj => absurd (hw0 ▸ hj) (Nat.not_lt_zero j)⟩⟩),
        fun hne => absurd (congrArg (BitVec.ofNat 64) hw0) hne⟩
    · have hwNe : BitVec.ofNat 64 p0 ≠ 0#64 := fun h =>
        hw0 ((bv64_ofNat_eq_lit_iff (by omega) (by decide)).mp h)
      refine ⟨fun h => absurd h hwNe, fun _ => ?_⟩
      rw [show (BitVec.ofNat 64 cOff <<< 2) = BitVec.ofNat 64 (4 * cOff) by
            simpa [Nat.mul_comm] using bv64_shl_nat (n := cOff) (s := 2) (by omega),
          bv64_add_ofNat wit (by omega : slBase + 4 * cOff < 2 ^ 64)]
      refine ⟨_, loadVal_u32_At (off := slBase + 4 * cOff) (by omega) hWit64 hmWit, ?_⟩
      rw [show (BitVec.ofNat 64 tOff <<< 2) = BitVec.ofNat 64 (4 * tOff) by
            simpa [Nat.mul_comm] using bv64_shl_nat (n := tOff) (s := 2) (by omega),
          bv64_add_ofNat wit (by omega : slBase + 4 * tOff < 2 ^ 64),
          show (BitVec.ofNat 64 fOff <<< 2) = BitVec.ofNat 64 (4 * fOff) by
            simpa [Nat.mul_comm] using bv64_shl_nat (n := fOff) (s := 2) (by omega),
          bv64_add_ofNat wit (by omega : slBase + 4 * fOff < 2 ^ 64)]
      let iProp (jLim : Nat) : Prop :=
        ∀ j < jLim, CheckIteRaw aigBs (rdU32At witBs (slBase + 4 * (outOff + j)))
          (rdU32At witBs (slBase + 4 * cOff)) (rdU32At witBs (slBase + 4 * (tOff + j)))
          (rdU32At witBs (slBase + 4 * (fOff + j)))
          (rdU32At witBs (auxBase + 4 * (ax0 + 2 * j)))
          (rdU32At witBs (auxBase + 4 * (ax0 + 2 * j + 1)))
      refine wp_loop_break_group
        (fun () mEnd => m = mEnd ∧ iProp p0)
        (fun rem (jv, ()) mL =>
          ∃ j : Nat, j < p0 ∧ rem = p0 - j ∧ jv = BitVec.ofNat 64 j ∧ m = mL ∧ iProp j)
        (fun _ () mEnd ⟨hmEnd, hAll⟩ => by
          rcases hmEnd with rfl; dsimp only [Blocks.get_here]; t_wp_unfold
          exact hQ 1#64 (Or.inr ⟨rfl, fun g hA hSz hNd => by
            dsimp only [StmtWitOk]; rw [show (rdU32At wordBs stOff).toNat = 19 from ht19N]
            refine ⟨houtFit, houtBd, hwEqN, hcLtN, htLtN, hfLtN, hcWEqN, htWEqN, hfWEqN, haxFitN,
              fun j hj => ?_⟩
            simpa [Nat.add_zero] using checkIteRaw_to_aig hAMag hA hSz hNd (hAll j hj)⟩))
        ?_
        (fun _ L _ hL => by
          t_wp_unfold
          exact hL p0 (0, ()) m ⟨0, by omega, by omega, rfl, rfl,
            fun j hj => absurd hj (Nat.not_lt_zero j)⟩)
      rintro B L rem ⟨jv, ⟨⟩⟩ mL hB hL ⟨j, hjLt, hrem, rfl, rfl, hInv⟩
      dsimp only [Blocks.get_here]; t_wp_unfold
      rw [show (BitVec.ofNat 64 j <<< 2) = BitVec.ofNat 64 (4 * j) by
            simpa [Nat.mul_comm] using bv64_shl_nat (n := j) (s := 2) (by omega),
          bv64_add_ofNat wit (by omega : slBase + 4 * tOff + 4 * j < 2 ^ 64)]
      refine ⟨_, loadVal_u32_At (off := slBase + 4 * tOff + 4 * j) (by omega) hWit64 hmWit, ?_⟩
      rw [bv64_add_ofNat wit (by omega : slBase + 4 * fOff + 4 * j < 2 ^ 64)]
      refine ⟨_, loadVal_u32_At (off := slBase + 4 * fOff + 4 * j) (by omega) hWit64 hmWit, ?_⟩
      rw [bv64_add_ofNat wit (by omega : slBase + 4 * outOff + 4 * j < 2 ^ 64)]
      refine ⟨_, loadVal_u32_At (off := slBase + 4 * outOff + 4 * j) (by omega) hWit64 hmWit, ?_⟩
      rw [bv64_8mul_toNat (by omega : j < 2 ^ 64),
          bv64_add_ofNat wit (by omega : auxBase + 4 * ax0 + 8 * j < 2 ^ 64)]
      refine stepCall (fun (rc, ()) m1 =>
        m = m1 ∧ (rc = 0#64 ∨ (rc = 1#64 ∧
          CheckIteRaw aigBs (rdU32At witBs (slBase + 4 * (outOff + j)))
            (rdU32At witBs (slBase + 4 * cOff)) (rdU32At witBs (slBase + 4 * (tOff + j)))
            (rdU32At witBs (slBase + 4 * (fOff + j)))
            (rdU32At witBs (auxBase + 4 * (ax0 + 2 * j)))
            (rdU32At witBs (auxBase + 4 * (ax0 + 2 * j + 1))))))
        (hIte (aig, (rdU32At witBs (slBase + 4 * cOff)).toBitVec,
          (rdU32At witBs (slBase + 4 * tOff + 4 * j)).toBitVec,
          (rdU32At witBs (slBase + 4 * fOff + 4 * j)).toBitVec,
          (rdU32At witBs (slBase + 4 * outOff + 4 * j)).toBitVec,
          wit + BitVec.ofNat 64 (auxBase + 4 * ax0 + 8 * j), ()) m _ X
          ⟨aigBs, witBs, wit, auxBase + 4 * ax0 + 8 * j, _, _, hAWf', hWit64, by omega,
            rfl, hmA, hmWit, fun rc h => ⟨rfl, by
              rcases h with rfl | ⟨rfl, hi⟩
              · exact Or.inl rfl
              · exact Or.inr ⟨rfl, by simpa [Nat.mul_add, Nat.add_assoc,
                  show 8 * j = 4 * (2 * j) by omega] using hi⟩⟩⟩)
        fun ⟨rc, ⟨⟩⟩ m1 ⟨hm1', hrc⟩ => ?_
      rcases hm1' with rfl; t_wp_unfold
      rcases hrc with rfl | ⟨rfl, hiJ⟩
      · exact ⟨fun _ => hQ 0#64 (Or.inl rfl), fun h => absurd rfl h⟩
      · refine ⟨fun h => absurd h (by decide), fun _ => ?_⟩
        rw [bv64_ofNat_add_lit j 1 (by omega), bv64_ult_ofNat (by omega) (by omega)]
        have hInv' : iProp (j + 1) := by
          intro r hr; by_cases hrj : r < j
          · exact hInv r hrj
          · have hreq : r = j := by omega
            subst hreq; exact hiJ
        refine ⟨fun hmore => hL (p0 - (j + 1)) _ _ (by have := of_decide_eq_true hmore; omega)
            ⟨j + 1, of_decide_eq_true hmore, rfl, rfl, rfl, hInv'⟩,
          fun hdone => ?_⟩
        have hjeq : j + 1 = p0 := by have := of_decide_eq_false hdone; omega
        exact hB () _ ⟨rfl, hjeq ▸ hInv'⟩
  -- Cases 8..13
  · wa_step_straight
    rw [bv64_lit_ule (by decide) (by omega)]
    refine wp_jnz_split (fun hge8 => ?_) (fun _ => by t_wp_unfold; exact hQ 0#64 (Or.inl rfl))
    wa_step_straight
    have hge8N : 8 ≤ tag := of_decide_eq_true hge8
    rw [bv64_ule_lit (by omega) (by decide)]
    refine wp_jnz_split (fun hle10 => ?_) (fun hgt10 => ?_)
    -- Cases 8, 9, 10: shl/lshr/ashr
    · t_wp_unfold
      have hle10N : tag ≤ 10 := of_decide_eq_true hle10
      refine ⟨fun hwEq => ?_, fun _ => hQ 0#64 (Or.inl rfl)⟩
      have hwEqN : outW = p0 := (bv64_ofNat_eq_iff (by omega) (by omega)).mp hwEq
      rw [bv64_ult_lit (by omega) (by decide)]
      refine ⟨fun hwBd => ?_, fun _ => hQ 0#64 (Or.inl rfl)⟩
      have hwBdN : p0 < 2 ^ 24 := of_decide_eq_true hwBd
      rw [bv64_ult_lit (by omega) (by decide)]
      refine ⟨fun hnwBd => ?_, fun _ => hQ 0#64 (Or.inl rfl)⟩
      have hnwBdN : p1 < 2 ^ 24 := of_decide_eq_true hnwBd
      rw [bv64_ult_ofNat (by omega) (by omega)]
      refine ⟨fun haLt => ?_, fun _ => hQ 0#64 (Or.inl rfl)⟩
      have haLtN : p2 < slot := of_decide_eq_true haLt
      rw [bv64_ult_ofNat (by omega) (by omega)]
      refine ⟨fun hsLt' => ?_, fun _ => hQ 0#64 (Or.inl rfl)⟩
      have hsLtN : p3 < slot := of_decide_eq_true hsLt'
      rw [bv64_mul_lit p2 12 (by omega) (by omega) (by decide), show p2 * 12 = 12 * p2 by omega,
        bv64_lit_add wit 16 (12 * p2) (by omega)]
      refine ⟨_, loadVal_u32_At (off := 16 + 12 * p2) (by omega) hWit64 hmWit, ?_⟩
      rw [bv64_add_lit wit (16 + 12 * p2) 4 (by omega)]
      refine ⟨_, loadVal_u32_At (off := 16 + 12 * p2 + 4) (by omega) hWit64 hmWit, ?_⟩
      rw [bv64_mul_lit p3 12 (by omega) (by omega) (by decide), show p3 * 12 = 12 * p3 by omega,
        bv64_lit_add wit 16 (12 * p3) (by omega)]
      refine ⟨_, loadVal_u32_At (off := 16 + 12 * p3) (by omega) hWit64 hmWit, ?_⟩
      rw [bv64_add_lit wit (16 + 12 * p3) 4 (by omega)]
      refine ⟨_, loadVal_u32_At (off := 16 + 12 * p3 + 4) (by omega) hWit64 hmWit, ?_⟩
      simp only [extuw_toBitVec]
      let aOff := (rdU32At witBs (16 + 12 * p2)).toNat
      let aW := (rdU32At witBs (16 + 12 * p2 + 4)).toNat
      let sOff := (rdU32At witBs (16 + 12 * p3)).toNat
      let sW := (rdU32At witBs (16 + 12 * p3 + 4)).toNat
      have haOffLt : aOff < 2 ^ 32 := (rdU32At witBs (16 + 12 * p2)).toNat_lt
      have haWLt : aW < 2 ^ 32 := (rdU32At witBs (16 + 12 * p2 + 4)).toNat_lt
      have hsOffLt : sOff < 2 ^ 32 := (rdU32At witBs (16 + 12 * p3)).toNat_lt
      have hsWLt : sW < 2 ^ 32 := (rdU32At witBs (16 + 12 * p3 + 4)).toNat_lt
      refine ⟨fun haWEq => ?_, fun _ => hQ 0#64 (Or.inl rfl)⟩
      have haWEqN : aW = p0 := (bv64_ofNat_eq_iff (by omega) (by omega)).mp haWEq
      refine ⟨fun hsWEq => ?_, fun _ => hQ 0#64 (Or.inl rfl)⟩
      have hsWEqN : sW = p1 := (bv64_ofNat_eq_iff (by omega) (by omega)).mp hsWEq
      have h3p0p1 : 3 * p0 * p1 < 3 * 2 ^ 48 := by
        have : p0 * p1 < 2 ^ 24 * 2 ^ 24 := Nat.mul_lt_mul_of_lt_of_lt hwBdN hnwBdN
        have : 3 * p0 * p1 = 3 * (p0 * p1) := Nat.mul_assoc 3 p0 p1
        omega
      rw [bv64_mul_lit p0 3 (by omega) (by omega) (by decide), show p0 * 3 = 3 * p0 by omega,
        bv64_mul_ofNat (by omega : 3 * p0 * p1 < 2 ^ 64) (by omega) (by omega),
        bv64_ofNat_add (by omega : ax0 + 3 * p0 * p1 < 2 ^ 64),
        bv64_ule_ofNat (by omega) (by omega)]
      refine ⟨fun haxFit => ?_, fun _ => hQ 0#64 (Or.inl rfl)⟩
      have haxFitN : ax0 + 3 * p0 * p1 ≤ nAux := of_decide_eq_true haxFit
      have haFit := hPriorSL p2 haLtN; have hsFit := hPriorSL p3 hsLtN
      rw [show (BitVec.ofNat 64 aOff <<< 2) = BitVec.ofNat 64 (4 * aOff) by
            simpa [Nat.mul_comm] using bv64_shl_nat (n := aOff) (s := 2) (by omega),
          bv64_add_ofNat wit (by omega : slBase + 4 * aOff < 2 ^ 64),
          show (BitVec.ofNat 64 sOff <<< 2) = BitVec.ofNat 64 (4 * sOff) by
            simpa [Nat.mul_comm] using bv64_shl_nat (n := sOff) (s := 2) (by omega),
          bv64_add_ofNat wit (by omega : slBase + 4 * sOff < 2 ^ 64),
          bv64_sub_lit tag 8 hge8N (by omega),
          bv64_shl_nat (n := p1) (s := 24) (by omega),
          bv64_shl_nat (n := tag - 8) (s := 48) (by omega),
          bv64_pack_shift hwBdN hnwBdN (by omega)]
      have h12mul : 12 * p0 * p1 = 4 * (3 * p0 * p1) := by
        rw [show 12 * p0 = 4 * (3 * p0) by omega, Nat.mul_assoc]
      refine stepCall (fun (rc, ()) m1 => m = m1 ∧ (rc = 0#64 ∨ (rc = 1#64 ∧
          GateStmtPost aigBs wordBs witBs s)))
        (hSh (aig, wit + BitVec.ofNat 64 (slBase + 4 * aOff),
          wit + BitVec.ofNat 64 (slBase + 4 * sOff),
          wit + BitVec.ofNat 64 (slBase + 4 * outOff),
          wit + BitVec.ofNat 64 (auxBase + 4 * ax0),
          BitVec.ofNat 64 (p0 + p1 * 2 ^ 24 + (tag - 8) * 2 ^ 48), ()) m _ X
          ⟨aigBs, witBs, wit, slBase + 4 * aOff, slBase + 4 * sOff, slBase + 4 * outOff,
            auxBase + 4 * ax0, p0, p1, tag - 8, _, _, hAWf', hWit64, hwBdN, hnwBdN, by omega,
            by omega, by omega, by omega, by omega, rfl, rfl, rfl, rfl, rfl, hmA, hmWit,
            fun rc h => ⟨rfl, by
              rcases h with rfl | ⟨rfl, hst, hcp⟩
              · exact Or.inl rfl
              · exact Or.inr ⟨rfl, fun g hA hSz hNd =>
                  stmtWitOk_of_shift_raw hAMag hA hSz hNd (show tag = 8 ∨ tag = 9 ∨
                    tag = 10 by omega)
                    houtFit houtBd hwEqN hwBdN hnwBdN haLtN hsLtN haWEqN hsWEqN haxFitN hst
                    hcp⟩⟩⟩)
        fun ⟨rc, ⟨⟩⟩ m1 ⟨hm1', hrc⟩ => by rcases hm1' with rfl; t_wp_unfold; exact hQ rc hrc
    -- Cases 11 (eq), 12 (ult), 13 (slt)
    · t_wp_unfold
      have hgt10N : 11 ≤ tag := by
        have hle := of_decide_eq_false hgt10; change ¬ tag ≤ 10 at hle; omega
      refine ⟨fun hwEq1 => ?_, fun _ => hQ 0#64 (Or.inl rfl)⟩
      have houtBd' : outW ≤ 1048576 := houtBd
      have hwEq1N : outW = 1 := (bv64_ofNat_eq_lit_iff (by omega) (by decide)).mp hwEq1
      rw [bv64_ult_ofNat (by omega) (by omega)]
      refine ⟨fun haLt => ?_, fun _ => hQ 0#64 (Or.inl rfl)⟩
      have haLtN : p1 < slot := of_decide_eq_true haLt
      rw [bv64_ult_ofNat (by omega) (by omega)]
      refine ⟨fun hbLt => ?_, fun _ => hQ 0#64 (Or.inl rfl)⟩
      have hbLtN : p2 < slot := of_decide_eq_true hbLt
      rw [bv64_mul_lit p1 12 (by omega) (by omega) (by decide), show p1 * 12 = 12 * p1 by omega,
        bv64_lit_add wit 16 (12 * p1) (by omega)]
      refine ⟨_, loadVal_u32_At (off := 16 + 12 * p1) (by omega) hWit64 hmWit, ?_⟩
      rw [bv64_add_lit wit (16 + 12 * p1) 4 (by omega)]
      refine ⟨_, loadVal_u32_At (off := 16 + 12 * p1 + 4) (by omega) hWit64 hmWit, ?_⟩
      rw [bv64_mul_lit p2 12 (by omega) (by omega) (by decide), show p2 * 12 = 12 * p2 by omega,
        bv64_lit_add wit 16 (12 * p2) (by omega)]
      refine ⟨_, loadVal_u32_At (off := 16 + 12 * p2) (by omega) hWit64 hmWit, ?_⟩
      rw [bv64_add_lit wit (16 + 12 * p2) 4 (by omega)]
      refine ⟨_, loadVal_u32_At (off := 16 + 12 * p2 + 4) (by omega) hWit64 hmWit, ?_⟩
      simp only [extuw_toBitVec]
      let aOff := (rdU32At witBs (16 + 12 * p1)).toNat
      let aW := (rdU32At witBs (16 + 12 * p1 + 4)).toNat
      let bOff := (rdU32At witBs (16 + 12 * p2)).toNat
      let bW := (rdU32At witBs (16 + 12 * p2 + 4)).toNat
      have haOffLt : aOff < 2 ^ 32 := (rdU32At witBs (16 + 12 * p1)).toNat_lt
      have haWLt : aW < 2 ^ 32 := (rdU32At witBs (16 + 12 * p1 + 4)).toNat_lt
      have hbOffLt : bOff < 2 ^ 32 := (rdU32At witBs (16 + 12 * p2)).toNat_lt
      have hbWLt : bW < 2 ^ 32 := (rdU32At witBs (16 + 12 * p2 + 4)).toNat_lt
      refine ⟨fun haWEq => ?_, fun _ => hQ 0#64 (Or.inl rfl)⟩
      have haWEqN : aW = p0 := (bv64_ofNat_eq_iff (by omega) (by omega)).mp haWEq
      refine ⟨fun hbWEq => ?_, fun _ => hQ 0#64 (Or.inl rfl)⟩
      have hbWEqN : bW = p0 := (bv64_ofNat_eq_iff (by omega) (by omega)).mp hbWEq
      have haFit := hPriorSL p1 haLtN; have hbFit := hPriorSL p2 hbLtN
      rw [show (BitVec.ofNat 64 aOff <<< 2) = BitVec.ofNat 64 (4 * aOff) by
            simpa [Nat.mul_comm] using bv64_shl_nat (n := aOff) (s := 2) (by omega),
          bv64_add_ofNat wit (by omega : slBase + 4 * aOff < 2 ^ 64),
          show (BitVec.ofNat 64 bOff <<< 2) = BitVec.ofNat 64 (4 * bOff) by
            simpa [Nat.mul_comm] using bv64_shl_nat (n := bOff) (s := 2) (by omega),
          bv64_add_ofNat wit (by omega : slBase + 4 * bOff < 2 ^ 64)]
      refine ⟨fun ht11 => ?_, fun hne11 => ?_⟩
      · have ht11N : tag = 11 := (bv64_ofNat_eq_lit_iff (by omega) (by decide)).mp ht11
        rw [show (BitVec.ofNat 64 p0 <<< 2) = BitVec.ofNat 64 (4 * p0) by
              simpa [Nat.mul_comm] using bv64_shl_nat (n := p0) (s := 2) (by omega),
            bv64_ofNat_add (by omega : ax0 + 4 * p0 < 2 ^ 64), bv64_ule_ofNat (by omega) (by omega)]
        refine ⟨fun haxFit => ?_, fun _ => hQ 0#64 (Or.inl rfl)⟩
        have haxFitN : ax0 + 4 * p0 ≤ nAux := of_decide_eq_true haxFit
        refine stepCall (fun (rc, ()) m1 => m = m1 ∧ (rc = 0#64 ∨ (rc = 1#64 ∧
            GateStmtPost aigBs wordBs witBs s)))
          (hEq (aig, wit + BitVec.ofNat 64 (slBase + 4 * aOff),
            wit + BitVec.ofNat 64 (slBase + 4 * bOff),
            wit + BitVec.ofNat 64 (slBase + 4 * outOff),
            wit + BitVec.ofNat 64 (auxBase + 4 * ax0), BitVec.ofNat 64 p0, ()) m _ X
            ⟨aigBs, witBs, wit, slBase + 4 * aOff, slBase + 4 * bOff, slBase + 4 * outOff,
              auxBase + 4 * ax0, p0, _, _, hAWf', hWit64, hp0Lt, by omega, by omega, by omega,
              by omega, rfl, rfl, rfl, rfl, rfl, hmA, hmWit, fun rc h => ⟨rfl, by
                rcases h with rfl | ⟨rfl, hch, hout⟩
                · exact Or.inl rfl
                · refine Or.inr ⟨rfl, fun g hA hSz hNd => ?_⟩
                  dsimp only [StmtWitOk]; rw [show (rdU32At wordBs stOff).toNat = 11 from ht11N]
                  refine ⟨houtFit, houtBd, hwEq1N, haLtN, hbLtN, haWEqN, hbWEqN, haxFitN,
                    fun j hj => ?_, ?_⟩
                  · obtain ⟨hx, ha⟩ := hch j hj
                    have hx' := checkXorRaw_to_aig hAMag hA hSz hNd hx
                    have ha' := checkAndRaw_to_aig hAMag hA hSz hNd ha
                    have hSlA : rdU32At witBs (slBase + 4 * aOff + 4 * j) =
                        rdU32At witBs (slBase + 4 * (aOff + j)) := rdU32At_congr (by omega)
                    have hSlB : rdU32At witBs (slBase + 4 * bOff + 4 * j) =
                        rdU32At witBs (slBase + 4 * (bOff + j)) := rdU32At_congr (by omega)
                    have hF (d : Nat) : rdU32At witBs (auxBase + 4 * ax0 + 16 * j + 4 * d) =
                        rdU32At witBs (auxBase + 4 * (ax0 + 4 * j + d)) := rdU32At_congr (by omega)
                    have hAx0 := by simpa only [Nat.mul_zero, Nat.add_zero] using hF 0
                    have haccEq (k : Nat) :
                        (if k = 0 then (1 : UInt32)
                         else rdU32At witBs (auxBase + 4 * ax0 + 16 * (k - 1) + 12)) =
                        (if k = 0 then 1
                         else rdU32At witBs (auxBase + 4 * (ax0 + 4 * (k - 1) + 3))) := by
                      cases k <;> simp; exact rdU32At_congr (by omega)
                    exact ⟨by simpa only [hSlA, hSlB, hAx0, hF 1, hF 2] using hx',
                      by simpa only [haccEq, hF 2] using ha'⟩
                  · have hSlO : rdU32At witBs (slBase + 4 * outOff) =
                        rdU32At witBs (slBase + 4 * (outOff + 0)) := rdU32At_congr (by omega)
                    have haccEq : (if p0 = 0 then (1 : UInt32)
                         else rdU32At witBs (auxBase + 4 * ax0 + 16 * (p0 - 1) + 12)) =
                        (if p0 = 0 then 1
                         else rdU32At witBs (auxBase + 4 * (ax0 + 4 * (p0 - 1) + 3))) := by
                      by_cases h0 : p0 = 0
                      · simp only [h0, ↓reduceIte]
                      · simp only [h0, ↓reduceIte]; exact rdU32At_congr (by omega)
                    simpa only [hSlO, haccEq] using hout⟩⟩)
          fun ⟨rc, ⟨⟩⟩ m1 ⟨hm1', hrc⟩ => by rcases hm1' with rfl; t_wp_unfold; exact hQ rc hrc
      · have hne11N : tag ≠ 11 :=
          fun h => hne11 ((bv64_ofNat_eq_lit_iff (by omega) (by decide)).mpr h)
        rw [bv64_ule_lit (by omega) (by decide)]
        refine ⟨fun hle13 => ?_, fun _ => hQ 0#64 (Or.inl rfl)⟩
        have hle13N : tag ≤ 13 := of_decide_eq_true hle13
        rw [bv64_mul_lit p0 9 (by omega) (by omega) (by decide), show p0 * 9 = 9 * p0 by omega,
          bv64_ofNat_add (by omega : ax0 + 9 * p0 < 2 ^ 64), bv64_ule_ofNat (by omega) (by omega)]
        refine ⟨fun haxFit => ?_, fun _ => hQ 0#64 (Or.inl rfl)⟩
        have haxFitN : ax0 + 9 * p0 ≤ nAux := of_decide_eq_true haxFit
        rw [bv64_sub_lit tag 12 (by omega) (by omega),
          show (BitVec.ofNat 64 p0 <<< 1) = BitVec.ofNat 64 (2 * p0) by
            simpa [Nat.mul_comm] using bv64_shl_nat (n := p0) (s := 1) (by omega),
          bv64_or_2mul_bit (by omega) (by omega)]
        let isSlt : Bool := decide (tag = 13)
        have hsbEq : tag - 12 = if isSlt then 1 else 0 := by
          have : tag = 12 ∨ tag = 13 := by omega
          rcases this with h | h <;> simp [isSlt, h]
        refine stepCall (fun (rc, ()) m1 => m = m1 ∧ (rc = 0#64 ∨ (rc = 1#64 ∧
            GateStmtPost aigBs wordBs witBs s)))
          (hCmp (aig, wit + BitVec.ofNat 64 (slBase + 4 * aOff),
            wit + BitVec.ofNat 64 (slBase + 4 * bOff),
            wit + BitVec.ofNat 64 (slBase + 4 * outOff),
            wit + BitVec.ofNat 64 (auxBase + 4 * ax0),
            BitVec.ofNat 64 (2 * p0 + (tag - 12)), ()) m _ X
            ⟨aigBs, witBs, wit, slBase + 4 * aOff, slBase + 4 * bOff, slBase + 4 * outOff,
              auxBase + 4 * ax0, p0, isSlt, _, _, hAWf', hWit64, hp0Lt, by omega, by omega,
              by omega, by omega, rfl, rfl, rfl, rfl, by rw [hsbEq], hmA, hmWit,
              fun rc h => ⟨rfl, by
                rcases h with rfl | ⟨rfl, hcmp⟩
                · exact Or.inl rfl
                · exact Or.inr ⟨rfl, fun g hA hSz hNd =>
                    stmtWitOk_of_cmp_raw hAMag hA hSz hNd (show tag = 12 ∨
                      tag = 13 by omega) houtFit
                      houtBd hwEq1N haLtN hbLtN haWEqN hbWEqN haxFitN hcmp⟩⟩⟩)
          fun ⟨rc, ⟨⟩⟩ m1 ⟨hm1', hrc⟩ => by rcases hm1' with rfl; t_wp_unfold; exact hQ rc hrc

theorem waCheckGateLo_wp (Γ : Env)
    (hAnd : ∀ xs m Q X, waCheckAndSpec xs m Q X →
      Γ "wa_check_and" [i64, i32, i32, i32] [i64] xs m Q X)
    (hXor : ∀ xs m Q X, waCheckXorSpec xs m Q X →
      Γ "wa_check_xor" [i64, i32, i32, i32, i32, i32] [i64] xs m Q X)
    (hAdd : ∀ xs m Q X, waCheckAddSubSpec xs m Q X →
      Γ "wa_check_addsub" [i64, i64, i64, i64, i64, i64] [i64] xs m Q X)
    (hMul : ∀ xs m Q X, waCheckMulSpec xs m Q X →
      Γ "wa_check_mul" [i64, i64, i64, i64, i64, i64] [i64] xs m Q X) :
    ∀ xs m Q X, waCheckGateOpSpec xs m Q X → Func.wp Γ waCheckGateLoBody xs m Q X := by
  rintro ⟨aig, word, wit, stOffV, slotV, outPtr, ⟨⟩⟩ m Q X
    ⟨aigBs, wordBs, witBs, s, R, hAWf, hWWf, hWitWf, hsLt, houtFit, houtBd, hPrior,
      hstOffEq, hslotEq, houtPtrEq, hm, hQ⟩
  subst hstOffEq hslotEq houtPtrEq
  have hmA : (Eq (aigBs.At aig) ⋆ (Eq (wordBs.At word) ⋆ Eq (witBs.At wit) ⋆ R)) m := sep_ac hm
  have hmW : (Eq (wordBs.At word) ⋆ (Eq (aigBs.At aig) ⋆ Eq (witBs.At wit) ⋆ R)) m := sep_ac hm
  have hmWit : (Eq (witBs.At wit) ⋆ (Eq (aigBs.At aig) ⋆ Eq (wordBs.At word) ⋆ R)) m := sep_ac hm
  have hAWf' := hAWf.toAigGatesWf
  rcases hAWf with ⟨hA20, hA64, hATot, hAOBd, hALen, hAMag⟩
  rcases hWWf with ⟨hW32, hW64, _, _, hInSBd, hRegSBd, hOutSBd, hStBd, hCBd, hWLen⟩
  rcases hWitWf with ⟨hWit16, hWit64, hSlotsEq, hWitLen⟩
  let nInS := (rdU32At wordBs 4).toNat; let nRegS := (rdU32At wordBs 8).toNat
  let nSt := (rdU32At wordBs 12).toNat; let nOutS := (rdU32At wordBs 16).toNat
  let nC := (rdU32At wordBs 20).toNat; let nSlots := (rdU32At witBs 4).toNat
  let nSL := (rdU32At witBs 8).toNat; let nAux := (rdU32At witBs 12).toNat
  let slot := nInS + nRegS + s
  let outOff := (rdU32At witBs (16 + 12 * slot)).toNat
  let outW := (rdU32At witBs (16 + 12 * slot + 4)).toNat
  let ax0 := (rdU32At witBs (16 + 12 * slot + 8)).toNat
  let stOff := wrdStmtOff nInS nRegS nOutS + 20 * s
  let slBase := 16 + 12 * nSlots
  let auxBase := slBase + 4 * nSL
  have hnSLLt32 : nSL < 2 ^ 32 := (rdU32At witBs 8).toNat_lt
  have hnAuxLt32 : nAux < 2 ^ 32 := (rdU32At witBs 12).toNat_lt
  have houtOffLt32 : outOff < 2 ^ 32 := (rdU32At witBs (16 + 12 * slot)).toNat_lt
  have hax0Lt32 : ax0 < 2 ^ 32 := (rdU32At witBs (16 + 12 * slot + 8)).toNat_lt
  have hstFit : stOff + 20 ≤ wordBs.length := by
    simp only [stOff, wrdTotalBytes, wrdConstOff, wrdOutSOff, wrdNextOff, wrdStmtOff] at hWLen ⊢
    omega
  have hst64 : stOff + 16 < 2 ^ 64 := Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le (by omega) hstFit) hW64
  dsimp only [Func.wp, waCheckGateLoBody]; wa_step_straight
  refine ⟨_, loadVal_u32_At (off := 4) (by omega) hWit64 hmWit, ?_⟩
  refine ⟨_, loadVal_u32_At (off := 8) (by omega) hWit64 hmWit, ?_⟩
  refine ⟨_, loadVal_u32_At (off := 12) (by omega) hWit64 hmWit, ?_⟩
  simp only [extuw_toBitVec]
  rw [bv64_mul_lit nSlots 12 (by omega) (by omega) (by decide),
    show nSlots * 12 = 12 * nSlots by omega,
    bv64_lit_add wit 16 (12 * nSlots) (by omega),
    show (BitVec.ofNat 64 nSL <<< 2) = BitVec.ofNat 64 (4 * nSL) by
      simpa [Nat.mul_comm] using bv64_shl_nat (n := nSL) (s := 2) (by omega),
    bv64_add_ofNat wit (by omega : slBase + 4 * nSL < 2 ^ 64),
    bv64_mul_lit slot 12 (by omega) (by omega) (by decide), show slot * 12 = 12 * slot by omega,
    bv64_lit_add wit 16 (12 * slot) (by omega),
    bv64_add_lit wit (16 + 12 * slot) 4 (by omega)]
  refine ⟨_, loadVal_u32_At (off := 16 + 12 * slot + 4) (by omega) hWit64 hmWit, ?_⟩
  rw [bv64_add_lit wit (16 + 12 * slot) 8 (by omega)]
  refine ⟨_, loadVal_u32_At (off := 16 + 12 * slot + 8) (by omega) hWit64 hmWit, ?_⟩
  simp only [extuw_toBitVec]
  rw [show (BitVec.ofNat 64 ax0 <<< 2) = BitVec.ofNat 64 (4 * ax0) by
        simpa [Nat.mul_comm] using bv64_shl_nat (n := ax0) (s := 2) (by omega),
      bv64_add_ofNat wit (by omega : auxBase + 4 * ax0 < 2 ^ 64)]
  refine ⟨_, loadVal_u32_At (off := stOff) (by omega) hW64 hmW, ?_⟩
  rw [bv64_add_lit word stOff 4 (by omega)]
  refine ⟨_, loadVal_u32_At (off := stOff + 4) (by omega) hW64 hmW, ?_⟩
  rw [bv64_add_lit word stOff 8 (by omega)]
  refine ⟨_, loadVal_u32_At (off := stOff + 8) (by omega) hW64 hmW, ?_⟩
  rw [bv64_add_lit word stOff 12 (by omega)]
  refine ⟨_, loadVal_u32_At (off := stOff + 12) (by omega) hW64 hmW, ?_⟩
  simp only [extuw_toBitVec]
  let tag := (rdU32At wordBs stOff).toNat
  let p0 := (rdU32At wordBs (stOff + 4)).toNat
  let p1 := (rdU32At wordBs (stOff + 8)).toNat
  let p2 := (rdU32At wordBs (stOff + 12)).toNat
  have htagLt : tag < 2 ^ 32 := (rdU32At wordBs stOff).toNat_lt
  have hp0Lt : p0 < 2 ^ 32 := (rdU32At wordBs (stOff + 4)).toNat_lt
  have hp1Lt : p1 < 2 ^ 32 := (rdU32At wordBs (stOff + 8)).toNat_lt
  have hp2Lt : p2 < 2 ^ 32 := (rdU32At wordBs (stOff + 12)).toNat_lt
  have houtFit' : outOff + outW ≤ nSL := houtFit
  have hOutFitSL : slBase + 4 * outOff + 4 * outW ≤ witBs.length := by omega
  have hPriorSL (u : Nat) (hu : u < slot) :
      slBase + 4 * (rdU32At witBs (16 + 12 * u)).toNat +
        4 * (rdU32At witBs (16 + 12 * u + 4)).toNat ≤ witBs.length := by
    have := hPrior u hu; omega
  rw [bv64_lit_ule (by decide) (by omega)]
  refine wp_jnz_split (fun hge2 => ?_) (fun _ => by t_wp_unfold; exact hQ 0#64 (Or.inl rfl))
  wa_step_straight
  have hge2N : 2 ≤ tag := of_decide_eq_true hge2
  refine wp_jnz_eq_split (fun hwEq => ?_) (fun _ => by t_wp_unfold; exact hQ 0#64 (Or.inl rfl))
  wa_step_straight
  have hwEqN : outW = p0 := (bv64_ofNat_eq_iff (by omega) (by omega)).mp hwEq
  rw [bv64_ult_ofNat (by omega) (by omega)]
  refine wp_jnz_split (fun haLt => ?_) (fun _ => by t_wp_unfold; exact hQ 0#64 (Or.inl rfl))
  wa_step_straight
  have haLtN : p1 < slot := of_decide_eq_true haLt
  rw [bv64_ult_ofNat (by omega) (by omega)]
  refine wp_jnz_split (fun hbLt => ?_) (fun _ => by t_wp_unfold; exact hQ 0#64 (Or.inl rfl))
  wa_step_straight
  have hbLtN : p2 < slot := of_decide_eq_true hbLt
  rw [bv64_mul_lit p1 12 (by omega) (by omega) (by decide), show p1 * 12 = 12 * p1 by omega,
    bv64_lit_add wit 16 (12 * p1) (by omega)]
  refine ⟨_, loadVal_u32_At (off := 16 + 12 * p1) (by omega) hWit64 hmWit, ?_⟩
  rw [bv64_add_lit wit (16 + 12 * p1) 4 (by omega)]
  refine ⟨_, loadVal_u32_At (off := 16 + 12 * p1 + 4) (by omega) hWit64 hmWit, ?_⟩
  rw [bv64_mul_lit p2 12 (by omega) (by omega) (by decide), show p2 * 12 = 12 * p2 by omega,
    bv64_lit_add wit 16 (12 * p2) (by omega)]
  refine ⟨_, loadVal_u32_At (off := 16 + 12 * p2) (by omega) hWit64 hmWit, ?_⟩
  rw [bv64_add_lit wit (16 + 12 * p2) 4 (by omega)]
  refine ⟨_, loadVal_u32_At (off := 16 + 12 * p2 + 4) (by omega) hWit64 hmWit, ?_⟩
  simp only [extuw_toBitVec]
  let aOff := (rdU32At witBs (16 + 12 * p1)).toNat
  let aW := (rdU32At witBs (16 + 12 * p1 + 4)).toNat
  let bOff := (rdU32At witBs (16 + 12 * p2)).toNat
  let bW := (rdU32At witBs (16 + 12 * p2 + 4)).toNat
  have haOffLt : aOff < 2 ^ 32 := (rdU32At witBs (16 + 12 * p1)).toNat_lt
  have haWLt : aW < 2 ^ 32 := (rdU32At witBs (16 + 12 * p1 + 4)).toNat_lt
  have hbOffLt : bOff < 2 ^ 32 := (rdU32At witBs (16 + 12 * p2)).toNat_lt
  have hbWLt : bW < 2 ^ 32 := (rdU32At witBs (16 + 12 * p2 + 4)).toNat_lt
  refine wp_jnz_eq_split (fun haWEq => ?_) (fun _ => by t_wp_unfold; exact hQ 0#64 (Or.inl rfl))
  wa_step_straight
  have haWEqN : aW = p0 := (bv64_ofNat_eq_iff (by omega) (by omega)).mp haWEq
  refine wp_jnz_eq_split (fun hbWEq => ?_) (fun _ => by t_wp_unfold; exact hQ 0#64 (Or.inl rfl))
  wa_step_straight
  have hbWEqN : bW = p0 := (bv64_ofNat_eq_iff (by omega) (by omega)).mp hbWEq
  have haFit := hPriorSL p1 haLtN; have hbFit := hPriorSL p2 hbLtN
  rw [show (BitVec.ofNat 64 aOff <<< 2) = BitVec.ofNat 64 (4 * aOff) by
        simpa [Nat.mul_comm] using bv64_shl_nat (n := aOff) (s := 2) (by omega),
      bv64_add_ofNat wit (by omega : slBase + 4 * aOff < 2 ^ 64),
      show (BitVec.ofNat 64 bOff <<< 2) = BitVec.ofNat 64 (4 * bOff) by
        simpa [Nat.mul_comm] using bv64_shl_nat (n := bOff) (s := 2) (by omega),
      bv64_add_ofNat wit (by omega : slBase + 4 * bOff < 2 ^ 64)]
  -- Case 2: and
  refine wp_jnz_eq_split (fun ht2 => ?_) (fun hne2 => ?_)
  · t_wp_unfold
    have ht2N : tag = 2 := (bv64_ofNat_eq_lit_iff (by omega) (by decide)).mp ht2
    by_cases hw0 : p0 = 0
    · refine ⟨fun _ => hQ 1#64 (Or.inr ⟨rfl, fun g _ _ _ => by
          dsimp only [StmtWitOk]; rw [show (rdU32At wordBs stOff).toNat = 2 from ht2N]
          exact ⟨houtFit, houtBd, hwEqN, haLtN, hbLtN, haWEqN, hbWEqN,
            fun j hj => absurd (hw0 ▸ hj) (Nat.not_lt_zero j)⟩⟩),
        fun hne => absurd (congrArg (BitVec.ofNat 64) hw0) hne⟩
    · have hwNe : BitVec.ofNat 64 p0 ≠ 0#64 := fun h =>
        hw0 ((bv64_ofNat_eq_lit_iff (by omega) (by decide)).mp h)
      refine ⟨fun h => absurd h hwNe, fun _ => ?_⟩
      let aProp (jLim : Nat) : Prop :=
        ∀ j < jLim, CheckAndRaw aigBs (rdU32At witBs (slBase + 4 * (outOff + j)))
          (rdU32At witBs (slBase + 4 * (aOff + j))) (rdU32At witBs (slBase + 4 * (bOff + j)))
      refine wp_loop_break_group
        (fun () mEnd => m = mEnd ∧ aProp p0)
        (fun rem (jv, ()) mL =>
          ∃ j : Nat, j < p0 ∧ rem = p0 - j ∧ jv = BitVec.ofNat 64 j ∧ m = mL ∧ aProp j)
        (fun _ () mEnd ⟨hmEnd, hAll⟩ => by
          rcases hmEnd with rfl; dsimp only [Blocks.get_here]; t_wp_unfold
          exact hQ 1#64 (Or.inr ⟨rfl, fun g hA hSz hNd => by
            dsimp only [StmtWitOk]; rw [show (rdU32At wordBs stOff).toNat = 2 from ht2N]
            exact ⟨houtFit, houtBd, hwEqN, haLtN, hbLtN, haWEqN, hbWEqN,
              fun j hj => checkAndRaw_to_aig hAMag hA hSz hNd (hAll j hj)⟩⟩))
        ?_
        (fun _ L _ hL => by
          t_wp_unfold
          exact hL p0 (0, ()) m ⟨0, by omega, by omega, rfl, rfl,
            fun j hj => absurd hj (Nat.not_lt_zero j)⟩)
      rintro B L rem ⟨jv, ⟨⟩⟩ mL hB hL ⟨j, hjLt, hrem, rfl, rfl, hInv⟩
      dsimp only [Blocks.get_here]; t_wp_unfold
      rw [show (BitVec.ofNat 64 j <<< 2) = BitVec.ofNat 64 (4 * j) by
            simpa [Nat.mul_comm] using bv64_shl_nat (n := j) (s := 2) (by omega),
          bv64_add_ofNat wit (by omega : slBase + 4 * aOff + 4 * j < 2 ^ 64)]
      refine ⟨_, loadVal_u32_At (off := slBase + 4 * aOff + 4 * j) (by omega) hWit64 hmWit, ?_⟩
      rw [bv64_add_ofNat wit (by omega : slBase + 4 * bOff + 4 * j < 2 ^ 64)]
      refine ⟨_, loadVal_u32_At (off := slBase + 4 * bOff + 4 * j) (by omega) hWit64 hmWit, ?_⟩
      rw [bv64_add_ofNat wit (by omega : slBase + 4 * outOff + 4 * j < 2 ^ 64)]
      refine ⟨_, loadVal_u32_At (off := slBase + 4 * outOff + 4 * j) (by omega) hWit64 hmWit, ?_⟩
      refine stepCall (fun (rc, ()) m1 =>
        m = m1 ∧ (rc = 0#64 ∨ (rc = 1#64 ∧
          CheckAndRaw aigBs (rdU32At witBs (slBase + 4 * (outOff + j)))
            (rdU32At witBs (slBase + 4 * (aOff + j)))
            (rdU32At witBs (slBase + 4 * (bOff + j))))))
        (hAnd (aig, (rdU32At witBs (slBase + 4 * outOff + 4 * j)).toBitVec,
          (rdU32At witBs (slBase + 4 * aOff + 4 * j)).toBitVec,
          (rdU32At witBs (slBase + 4 * bOff + 4 * j)).toBitVec, ()) m _ X
          ⟨aigBs, _, hAWf', hmA, fun rc h => ⟨rfl, by
            rcases h with rfl | ⟨rfl, ha⟩
            · exact Or.inl rfl
            · exact Or.inr ⟨rfl, by simpa [Nat.mul_add, Nat.add_assoc] using ha⟩⟩⟩)
        fun ⟨rc, ⟨⟩⟩ m1 ⟨hm1', hrc⟩ => ?_
      rcases hm1' with rfl; t_wp_unfold
      rcases hrc with rfl | ⟨rfl, haJ⟩
      · exact ⟨fun _ => hQ 0#64 (Or.inl rfl), fun h => absurd rfl h⟩
      · refine ⟨fun h => absurd h (by decide), fun _ => ?_⟩
        rw [bv64_ofNat_add_lit j 1 (by omega), bv64_ult_ofNat (by omega) (by omega)]
        have hInv' : aProp (j + 1) := by
          intro r hr; by_cases hrj : r < j
          · exact hInv r hrj
          · have hreq : r = j := by omega
            subst hreq; exact haJ
        refine ⟨fun hmore => hL (p0 - (j + 1)) _ _ (by have := of_decide_eq_true hmore; omega)
            ⟨j + 1, of_decide_eq_true hmore, rfl, rfl, rfl, hInv'⟩,
          fun hdone => ?_⟩
        have hjeq : j + 1 = p0 := by have := of_decide_eq_false hdone; omega
        exact hB () _ ⟨rfl, hjeq ▸ hInv'⟩
  -- Case 3: or
  · wa_step_straight
    have hne2N : tag ≠ 2 := fun h => hne2 ((bv64_ofNat_eq_lit_iff (by omega) (by decide)).mpr h)
    refine wp_jnz_eq_split (fun ht3 => ?_) (fun hne3 => ?_)
    · t_wp_unfold
      have ht3N : tag = 3 := (bv64_ofNat_eq_lit_iff (by omega) (by decide)).mp ht3
      by_cases hw0 : p0 = 0
      · refine ⟨fun _ => hQ 1#64 (Or.inr ⟨rfl, fun g _ _ _ => by
            dsimp only [StmtWitOk]; rw [show (rdU32At wordBs stOff).toNat = 3 from ht3N]
            exact ⟨houtFit, houtBd, hwEqN, haLtN, hbLtN, haWEqN, hbWEqN,
              fun j hj => absurd (hw0 ▸ hj) (Nat.not_lt_zero j)⟩⟩),
          fun hne => absurd (congrArg (BitVec.ofNat 64) hw0) hne⟩
      · have hwNe : BitVec.ofNat 64 p0 ≠ 0#64 := fun h =>
          hw0 ((bv64_ofNat_eq_lit_iff (by omega) (by decide)).mp h)
        refine ⟨fun h => absurd h hwNe, fun _ => ?_⟩
        let oProp (jLim : Nat) : Prop :=
          ∀ j < jLim, CheckOrRaw aigBs (rdU32At witBs (slBase + 4 * (outOff + j)))
            (rdU32At witBs (slBase + 4 * (aOff + j))) (rdU32At witBs (slBase + 4 * (bOff + j)))
        refine wp_loop_break_group
          (fun () mEnd => m = mEnd ∧ oProp p0)
          (fun rem (jv, ()) mL =>
            ∃ j : Nat, j < p0 ∧ rem = p0 - j ∧ jv = BitVec.ofNat 64 j ∧ m = mL ∧ oProp j)
          (fun _ () mEnd ⟨hmEnd, hAll⟩ => by
            rcases hmEnd with rfl; dsimp only [Blocks.get_here]; t_wp_unfold
            exact hQ 1#64 (Or.inr ⟨rfl, fun g hA hSz hNd => by
              dsimp only [StmtWitOk]; rw [show (rdU32At wordBs stOff).toNat = 3 from ht3N]
              exact ⟨houtFit, houtBd, hwEqN, haLtN, hbLtN, haWEqN, hbWEqN,
                fun j hj => checkOrRaw_to_aig hAMag hA hSz hNd (hAll j hj)⟩⟩))
          ?_
          (fun _ L _ hL => by
            t_wp_unfold
            exact hL p0 (0, ()) m ⟨0, by omega, by omega, rfl, rfl,
              fun j hj => absurd hj (Nat.not_lt_zero j)⟩)
        rintro B L rem ⟨jv, ⟨⟩⟩ mL hB hL ⟨j, hjLt, hrem, rfl, rfl, hInv⟩
        dsimp only [Blocks.get_here]; t_wp_unfold
        rw [show (BitVec.ofNat 64 j <<< 2) = BitVec.ofNat 64 (4 * j) by
              simpa [Nat.mul_comm] using bv64_shl_nat (n := j) (s := 2) (by omega),
            bv64_add_ofNat wit (by omega : slBase + 4 * aOff + 4 * j < 2 ^ 64)]
        refine ⟨_, loadVal_u32_At (off := slBase + 4 * aOff + 4 * j) (by omega) hWit64 hmWit, ?_⟩
        rw [bv64_add_ofNat wit (by omega : slBase + 4 * bOff + 4 * j < 2 ^ 64)]
        refine ⟨_, loadVal_u32_At (off := slBase + 4 * bOff + 4 * j) (by omega) hWit64 hmWit, ?_⟩
        rw [bv64_add_ofNat wit (by omega : slBase + 4 * outOff + 4 * j < 2 ^ 64)]
        refine ⟨_, loadVal_u32_At (off := slBase + 4 * outOff + 4 * j) (by omega) hWit64 hmWit, ?_⟩
        refine stepCall (fun (rc, ()) m1 =>
          m = m1 ∧ (rc = 0#64 ∨ (rc = 1#64 ∧
            CheckOrRaw aigBs (rdU32At witBs (slBase + 4 * (outOff + j)))
              (rdU32At witBs (slBase + 4 * (aOff + j)))
              (rdU32At witBs (slBase + 4 * (bOff + j))))))
          (hAnd (aig, (rdU32At witBs (slBase + 4 * outOff + 4 * j)).toBitVec ^^^ 1,
            (rdU32At witBs (slBase + 4 * aOff + 4 * j)).toBitVec ^^^ 1,
            (rdU32At witBs (slBase + 4 * bOff + 4 * j)).toBitVec ^^^ 1, ()) m _ X
            ⟨aigBs, _, hAWf', hmA, fun rc h => ⟨rfl, by
              rcases h with rfl | ⟨rfl, ho⟩
              · exact Or.inl rfl
              · exact Or.inr ⟨rfl, by simpa [CheckOrRaw, Nat.mul_add, Nat.add_assoc] using ho⟩⟩⟩)
          fun ⟨rc, ⟨⟩⟩ m1 ⟨hm1', hrc⟩ => ?_
        rcases hm1' with rfl; t_wp_unfold
        rcases hrc with rfl | ⟨rfl, hoJ⟩
        · exact ⟨fun _ => hQ 0#64 (Or.inl rfl), fun h => absurd rfl h⟩
        · refine ⟨fun h => absurd h (by decide), fun _ => ?_⟩
          rw [bv64_ofNat_add_lit j 1 (by omega), bv64_ult_ofNat (by omega) (by omega)]
          have hInv' : oProp (j + 1) := by
            intro r hr; by_cases hrj : r < j
            · exact hInv r hrj
            · have hreq : r = j := by omega
              subst hreq; exact hoJ
          refine ⟨fun hmore => hL (p0 - (j + 1)) _ _ (by have := of_decide_eq_true hmore; omega)
              ⟨j + 1, of_decide_eq_true hmore, rfl, rfl, rfl, hInv'⟩,
            fun hdone => ?_⟩
          have hjeq : j + 1 = p0 := by have := of_decide_eq_false hdone; omega
          exact hB () _ ⟨rfl, hjeq ▸ hInv'⟩
    -- Case 4: xor
    · wa_step_straight
      have hne3N : tag ≠ 3 := fun h => hne3 ((bv64_ofNat_eq_lit_iff (by omega) (by decide)).mpr h)
      refine wp_jnz_eq_split (fun ht4 => ?_) (fun hne4 => ?_)
      · t_wp_unfold
        have ht4N : tag = 4 := (bv64_ofNat_eq_lit_iff (by omega) (by decide)).mp ht4
        rw [show (BitVec.ofNat 64 p0 <<< 1) = BitVec.ofNat 64 (2 * p0) by
              simpa [Nat.mul_comm] using bv64_shl_nat (n := p0) (s := 1) (by omega),
            bv64_ofNat_add (by omega : ax0 + 2 * p0 < 2 ^ 64), bv64_ule_ofNat (by omega) (by omega)]
        refine ⟨fun haxFit => ?_, fun _ => hQ 0#64 (Or.inl rfl)⟩
        have haxFitN : ax0 + 2 * p0 ≤ nAux := of_decide_eq_true haxFit
        by_cases hw0 : p0 = 0
        · refine ⟨fun _ => hQ 1#64 (Or.inr ⟨rfl, fun g _ _ _ => by
              dsimp only [StmtWitOk]; rw [show (rdU32At wordBs stOff).toNat = 4 from ht4N]
              exact ⟨houtFit, houtBd, hwEqN, haLtN, hbLtN, haWEqN, hbWEqN, haxFitN,
                fun j hj => absurd (hw0 ▸ hj) (Nat.not_lt_zero j)⟩⟩),
            fun hne => absurd (congrArg (BitVec.ofNat 64) hw0) hne⟩
        · have hwNe : BitVec.ofNat 64 p0 ≠ 0#64 := fun h =>
            hw0 ((bv64_ofNat_eq_lit_iff (by omega) (by decide)).mp h)
          refine ⟨fun h => absurd h hwNe, fun _ => ?_⟩
          let xProp (jLim : Nat) : Prop :=
            ∀ j < jLim, CheckXorRaw aigBs (rdU32At witBs (slBase + 4 * (outOff + j)))
              (rdU32At witBs (slBase + 4 * (aOff + j))) (rdU32At witBs (slBase + 4 * (bOff + j)))
              (rdU32At witBs (auxBase + 4 * (ax0 + 2 * j)))
              (rdU32At witBs (auxBase + 4 * (ax0 + 2 * j + 1)))
          refine wp_loop_break_group
            (fun () mEnd => m = mEnd ∧ xProp p0)
            (fun rem (jv, ()) mL =>
              ∃ j : Nat, j < p0 ∧ rem = p0 - j ∧ jv = BitVec.ofNat 64 j ∧ m = mL ∧ xProp j)
            (fun _ () mEnd ⟨hmEnd, hAll⟩ => by
              rcases hmEnd with rfl; dsimp only [Blocks.get_here]; t_wp_unfold
              exact hQ 1#64 (Or.inr ⟨rfl, fun g hA hSz hNd => by
                dsimp only [StmtWitOk]; rw [show (rdU32At wordBs stOff).toNat = 4 from ht4N]
                exact ⟨houtFit, houtBd, hwEqN, haLtN, hbLtN, haWEqN, hbWEqN, haxFitN,
                  fun j hj => checkXorRaw_to_aig hAMag hA hSz hNd (hAll j hj)⟩⟩))
            ?_
            (fun _ L _ hL => by
              t_wp_unfold
              exact hL p0 (0, ()) m ⟨0, by omega, by omega, rfl, rfl,
                fun j hj => absurd hj (Nat.not_lt_zero j)⟩)
          rintro B L rem ⟨jv, ⟨⟩⟩ mL hB hL ⟨j, hjLt, hrem, rfl, rfl, hInv⟩
          dsimp only [Blocks.get_here]; t_wp_unfold
          rw [show (BitVec.ofNat 64 j <<< 2) = BitVec.ofNat 64 (4 * j) by
                simpa [Nat.mul_comm] using bv64_shl_nat (n := j) (s := 2) (by omega),
              bv64_add_ofNat wit (by omega : slBase + 4 * aOff + 4 * j < 2 ^ 64)]
          refine ⟨_, loadVal_u32_At (off := slBase + 4 * aOff + 4 * j) (by omega) hWit64 hmWit, ?_⟩
          rw [bv64_add_ofNat wit (by omega : slBase + 4 * bOff + 4 * j < 2 ^ 64)]
          refine ⟨_, loadVal_u32_At (off := slBase + 4 * bOff + 4 * j) (by omega) hWit64 hmWit, ?_⟩
          rw [bv64_add_ofNat wit (by omega : slBase + 4 * outOff + 4 * j < 2 ^ 64)]
          refine ⟨_, loadVal_u32_At (off := slBase + 4 * outOff + 4 * j)
            (by omega) hWit64 hmWit, ?_⟩
          rw [bv64_8mul_toNat (by omega : j < 2 ^ 64),
              bv64_add_ofNat wit (by omega : auxBase + 4 * ax0 + 8 * j < 2 ^ 64)]
          refine ⟨_, loadVal_u32_At (off := auxBase + 4 * ax0 + 8 * j) (by omega) hWit64 hmWit, ?_⟩
          rw [bv64_add_lit wit (auxBase + 4 * ax0 + 8 * j) 4 (by omega)]
          refine ⟨_, loadVal_u32_At (off := auxBase + 4 * ax0 + 8 * j + 4) (by omega)
            hWit64 hmWit, ?_⟩
          refine stepCall (fun (rc, ()) m1 =>
            m = m1 ∧ (rc = 0#64 ∨ (rc = 1#64 ∧
              CheckXorRaw aigBs (rdU32At witBs (slBase + 4 * (outOff + j)))
                (rdU32At witBs (slBase + 4 * (aOff + j)))
                (rdU32At witBs (slBase + 4 * (bOff + j)))
                (rdU32At witBs (auxBase + 4 * (ax0 + 2 * j)))
                (rdU32At witBs (auxBase + 4 * (ax0 + 2 * j + 1))))))
            (hXor (aig, (rdU32At witBs (slBase + 4 * outOff + 4 * j)).toBitVec,
              (rdU32At witBs (slBase + 4 * aOff + 4 * j)).toBitVec,
              (rdU32At witBs (slBase + 4 * bOff + 4 * j)).toBitVec,
              (rdU32At witBs (auxBase + 4 * ax0 + 8 * j)).toBitVec,
              (rdU32At witBs (auxBase + 4 * ax0 + 8 * j + 4)).toBitVec, ()) m _ X
              ⟨aigBs, _, hAWf', hmA, fun rc h => ⟨rfl, by
                rcases h with rfl | ⟨rfl, hx⟩
                · exact Or.inl rfl
                · exact Or.inr ⟨rfl, by simpa [Nat.mul_add, Nat.add_assoc,
                    show 8 * j = 4 * (2 * j) by omega] using hx⟩⟩⟩)
            fun ⟨rc, ⟨⟩⟩ m1 ⟨hm1', hrc⟩ => ?_
          rcases hm1' with rfl; t_wp_unfold
          rcases hrc with rfl | ⟨rfl, hxJ⟩
          · exact ⟨fun _ => hQ 0#64 (Or.inl rfl), fun h => absurd rfl h⟩
          · refine ⟨fun h => absurd h (by decide), fun _ => ?_⟩
            rw [bv64_ofNat_add_lit j 1 (by omega), bv64_ult_ofNat (by omega) (by omega)]
            have hInv' : xProp (j + 1) := by
              intro r hr; by_cases hrj : r < j
              · exact hInv r hrj
              · have hreq : r = j := by omega
                subst hreq; exact hxJ
            refine ⟨fun hmore => hL (p0 - (j + 1)) _ _ (by have := of_decide_eq_true hmore; omega)
                ⟨j + 1, of_decide_eq_true hmore, rfl, rfl, rfl, hInv'⟩,
              fun hdone => ?_⟩
            have hjeq : j + 1 = p0 := by have := of_decide_eq_false hdone; omega
            exact hB () _ ⟨rfl, hjeq ▸ hInv'⟩
      -- Cases 5, 6 (add/sub) vs 7 (mul)
      · wa_step_straight
        have hne4N : tag ≠ 4 := fun h => hne4 ((bv64_ofNat_eq_lit_iff (by omega) (by decide)).mpr h)
        rw [bv64_ule_lit (by omega) (by decide)]
        refine wp_jnz_split (fun hle6 => ?_) (fun hgt6 => ?_)
        · t_wp_unfold
          have hle6N : tag ≤ 6 := of_decide_eq_true hle6
          rw [bv64_8mul_toNat (by omega : p0 < 2 ^ 64),
            bv64_ofNat_add (by omega : ax0 + 8 * p0 < 2 ^ 64),
            bv64_ule_ofNat (by omega) (by omega)]
          refine ⟨fun haxFit => ?_, fun _ => hQ 0#64 (Or.inl rfl)⟩
          have haxFitN : ax0 + 8 * p0 ≤ nAux := of_decide_eq_true haxFit
          rw [bv64_sub_lit tag 5 (by omega) (by omega),
            show (BitVec.ofNat 64 p0 <<< 1) = BitVec.ofNat 64 (2 * p0) by
              simpa [Nat.mul_comm] using bv64_shl_nat (n := p0) (s := 1) (by omega),
            bv64_or_2mul_bit (by omega) (by omega)]
          let isSub : Bool := decide (tag = 6)
          have hsbEq : tag - 5 = if isSub then 1 else 0 := by
            have : tag = 5 ∨ tag = 6 := by omega
            rcases this with h | h <;> simp [isSub, h]
          refine stepCall (fun (rc, ()) m1 => m = m1 ∧ (rc = 0#64 ∨ (rc = 1#64 ∧
              GateStmtPost aigBs wordBs witBs s)))
            (hAdd (aig, wit + BitVec.ofNat 64 (slBase + 4 * aOff),
              wit + BitVec.ofNat 64 (slBase + 4 * bOff),
              wit + BitVec.ofNat 64 (slBase + 4 * outOff),
              wit + BitVec.ofNat 64 (auxBase + 4 * ax0),
              BitVec.ofNat 64 (2 * p0 + (tag - 5)), ()) m _ X
              ⟨aigBs, witBs, wit, slBase + 4 * aOff, slBase + 4 * bOff, slBase + 4 * outOff,
                auxBase + 4 * ax0, p0, isSub, _, _, hAWf', hWit64, hp0Lt, by omega, by omega,
                by omega, by omega, rfl, rfl, rfl, rfl, by rw [hsbEq], hmA, hmWit,
                fun rc h => ⟨rfl, by
                  rcases h with rfl | ⟨rfl, hfa⟩
                  · exact Or.inl rfl
                  · exact Or.inr ⟨rfl, fun g hA hSz hNd =>
                      stmtWitOk_of_addsub_raw hAMag hA hSz hNd (show tag = 5 ∨
                        tag = 6 by omega) houtFit
                        houtBd hwEqN haLtN hbLtN haWEqN hbWEqN haxFitN hfa⟩⟩⟩)
            fun ⟨rc, ⟨⟩⟩ m1 ⟨hm1', hrc⟩ => by rcases hm1' with rfl; t_wp_unfold; exact hQ rc hrc
        -- Case 7: mul
        · t_wp_unfold
          refine ⟨fun ht7 => ?_, fun _ => hQ 0#64 (Or.inl rfl)⟩
          have ht7N : tag = 7 := (bv64_ofNat_eq_lit_iff (by omega) (by decide)).mp ht7
          by_cases hw0 : p0 = 0
          · refine ⟨fun _ => hQ 1#64 (Or.inr ⟨rfl, fun g _ _ _ => by
                dsimp only [StmtWitOk]; rw [show (rdU32At wordBs stOff).toNat = 7 from ht7N]
                exact ⟨houtFit, houtBd, hwEqN, haLtN, hbLtN, haWEqN, hbWEqN, Or.inl hw0⟩⟩),
              fun hne => absurd (congrArg (BitVec.ofNat 64) hw0) hne⟩
          · have hwNe : BitVec.ofNat 64 p0 ≠ 0#64 := fun h =>
              hw0 ((bv64_ofNat_eq_lit_iff (by omega) (by decide)).mp h)
            refine ⟨fun h => absurd h hwNe, fun _ => ?_⟩
            have houtBd' : outW ≤ 1048576 := houtBd
            have hp0Bd : p0 ≤ 1048576 := by omega
            have h12mul : 12 * p0 * (p0 - 1) ≤ 12 * (1048576 * 1048576) := by
              have h1 : p0 * (p0 - 1) ≤ 1048576 * 1048576 := Nat.mul_le_mul hp0Bd (by omega)
              rw [Nat.mul_assoc]; omega
            rw [bv64_sub_lit p0 1 (by omega) (by omega),
              bv64_mul_lit p0 3 (by omega) (by omega) (by decide), show p0 * 3 = 3 * p0 by omega,
              bv64_mul_lit p0 12 (by omega) (by omega) (by decide), show p0 * 12 = 12 * p0 by omega,
              bv64_mul_ofNat (by omega : 12 * p0 * (p0 - 1) < 2 ^ 64) (by omega) (by omega),
              bv64_ofNat_add (by omega : 3 * p0 + 12 * p0 * (p0 - 1) < 2 ^ 64),
              bv64_ofNat_add (by omega : ax0 + (3 * p0 + 12 * p0 * (p0 - 1)) < 2 ^ 64),
              bv64_ule_ofNat (by omega) (by omega)]
            refine ⟨fun haxFit => ?_, fun _ => hQ 0#64 (Or.inl rfl)⟩
            have haxFitN : ax0 + 3 * p0 + 12 * p0 * (p0 - 1) ≤ nAux := by
              have := of_decide_eq_true haxFit; omega
            have h48eq : 48 * p0 * (p0 - 1) = 4 * (12 * p0 * (p0 - 1)) := by
              rw [show 48 * p0 = 4 * (12 * p0) by omega, Nat.mul_assoc]
            refine stepCall (fun (rc, ()) m1 => m = m1 ∧ (rc = 0#64 ∨ (rc = 1#64 ∧
                GateStmtPost aigBs wordBs witBs s)))
              (hMul (aig, wit + BitVec.ofNat 64 (slBase + 4 * aOff),
                wit + BitVec.ofNat 64 (slBase + 4 * bOff),
                wit + BitVec.ofNat 64 (slBase + 4 * outOff),
                wit + BitVec.ofNat 64 (auxBase + 4 * ax0), BitVec.ofNat 64 p0, ()) m _ X
                ⟨aigBs, witBs, wit, slBase + 4 * aOff, slBase + 4 * bOff, slBase + 4 * outOff,
                  auxBase + 4 * ax0, p0, _, _, hAWf', hWit64, hp0Bd, by omega, by omega,
                  by omega, fun _ => by omega, rfl, rfl, rfl, rfl, rfl, hmA, hmWit,
                  fun rc h => ⟨rfl, by
                    rcases h with rfl | ⟨rfl, hmul⟩
                    · exact Or.inl rfl
                    · exact Or.inr ⟨rfl, fun g hA hSz hNd =>
                        stmtWitOk_of_mul_raw hAMag hA hSz hNd ht7N (show 0 < p0 by
                          omega) houtFit houtBd
                          hwEqN haLtN hbLtN haWEqN hbWEqN haxFitN hmul⟩⟩⟩)
              fun ⟨rc, ⟨⟩⟩ m1 ⟨hm1', hrc⟩ => by rcases hm1' with rfl; t_wp_unfold; exact hQ rc hrc

theorem waCheckGateOp_wp (Γ : Env)
    (hHi : ∀ xs m Q X, waCheckGateOpSpec xs m Q X →
      Γ "wa_check_gate_hi" [i64, i64, i64, i64, i64, i64] [i64] xs m Q X)
    (hLo : ∀ xs m Q X, waCheckGateOpSpec xs m Q X →
      Γ "wa_check_gate_lo" [i64, i64, i64, i64, i64, i64] [i64] xs m Q X) :
    ∀ xs m Q X, waCheckGateOpSpec xs m Q X → Func.wp Γ waCheckGateOpBody xs m Q X := by
  rintro ⟨aig, word, wit, stOffV, slotV, outPtr, ⟨⟩⟩ m Q X hSpec
  rcases hSpec with ⟨aigBs, wordBs, witBs, s, R, hAWf, hWWf, hWitWf, hsLt, houtFit, houtBd,
    hPrior, hstOffEq, hslotEq, houtPtrEq, hm, hQ⟩
  have hSpec' : waCheckGateOpSpec (aig, word, wit, stOffV, slotV, outPtr, ()) m Q X :=
    ⟨aigBs, wordBs, witBs, s, R, hAWf, hWWf, hWitWf, hsLt, houtFit, houtBd,
      hPrior, hstOffEq, hslotEq, houtPtrEq, hm, hQ⟩
  have hmW : (Eq (wordBs.At word) ⋆ (Eq (aigBs.At aig) ⋆ Eq (witBs.At wit) ⋆ R)) m := sep_ac hm
  subst hstOffEq
  rcases hWWf with ⟨hW32, hW64, _, _, hInSBd, hRegSBd, hOutSBd, hStBd, hCBd, hWLen⟩
  let stOff := wrdStmtOff (rdU32At wordBs 4).toNat (rdU32At wordBs 8).toNat
    (rdU32At wordBs 16).toNat + 20 * s
  have hstFit : stOff + 20 ≤ wordBs.length := by
    simp only [stOff, wrdTotalBytes, wrdConstOff, wrdOutSOff, wrdNextOff, wrdStmtOff] at hWLen ⊢
    omega
  dsimp only [Func.wp, waCheckGateOpBody]; t_wp_unfold
  refine ⟨_, loadVal_u32_At (off := stOff) (by omega) hW64 hmW, ?_⟩
  refine ⟨fun _ => ?_, fun _ => ?_⟩
  · exact stepCall Q (hHi _ m Q X hSpec') (fun r m' hr => by t_wp_unfold; exact hr)
  · exact stepCall Q (hLo _ m Q X hSpec') (fun r m' hr => by t_wp_unfold; exact hr)

end

end LeanQbe.T.Examples.Quartz.Backend.WordAigNative
