/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Flint.Src.FmpqPoly
public import LeanQbe.T.Examples.Flint.Spec.FmpqPolyFull
public import LeanQbe.T.Examples.Flint.Spec.CaDeps
public import LeanQbe.T.Examples.Flint.Proofs.FmpqPolyMath
public import LeanQbe.T.Examples.Flint.Proofs.FmpqPolyCore
public import LeanQbe.T.Examples.Flint.Proofs.FmpqPolyAlg
public import LeanQbe.T.Examples.Flint.Proofs.FmpqPolyXgcdBase
public import LeanQbe.T.Examples.Flint.Proofs.CaDepsBridgeFmpqPolyBase
public import LeanQbe.T.Examples.Flint.Proofs.CaDepsBridgeFmpqPolyDiv
public import LeanQbe.T.Examples.Flint.Proofs.CaHeap
public import LeanQbe.T.Examples.Flint.Proofs.CaSoundness
public import LeanQbe.T.Examples.Flint.Proofs.FrameCalcKit
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.HeadRules
import LeanQbe.T.Logic.FrameCalc.Std.Join
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Logic.FrameCalc.HeadCore
meta import LeanQbe.T.Logic.FrameCalcExt.SubExpr

/-!
# `CaDeps` Bridges for FLINT `fmpq_poly` (`invmod` & Complete Re-Exports)

Publicly re-exports all `11` `CaDeps` bridges from `CaDepsBridgeFmpqPolyBase` (`canonicalise`,
`zero`, `one`, `equal`, `set`, `make_monic`, `neg`, `add`, `sub`, `mul`) and
`CaDepsBridgeFmpqPolyDiv` (`rem`), discharges `fmpq_poly_xgcd` (`Reads` for `invmod`) and
`fmpq_poly_invmod` (`res ≠ 0#64`), and verifies `#assert_std3` on all `12` deliverables.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Flint.Proofs

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open LeanQbe.T.FC.Ext
open LeanQbe.T.Std.BigNum
open LeanQbe.T.Std.BigNum.Proofs
open LeanQbe.T.Examples.Flint.Ref
open LeanQbe.T.Examples.Flint.Src.FmpqPoly
open LeanQbe.T.Examples.Flint.Spec
open scoped LeanQbe.T.FC LeanQbe.T.FC.Ext

@[expose] public section

/-- Specialized `fmpq_poly_xgcd(ctx, g, s, 0, a, b)` contract for `fmpq_poly_invmod`:
nonzero `A, B` read via `FmpqPolyReads`, non-null pre-sized `g, s`, `t = 0`, zero realloc. -/
def fmpqPolyXgcdInvmodReadsSpec : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun (ctx, g, s, t, a, b, ()) m Q _ =>
    ∃ (pool arena : BitVec 64) (st : PoolState) (ar : ArenaState) (A B : FmpqPoly)
      (allocG allocS : Nat) (dG dS : BitVec 64 → Prop) (R : Mem 64 → Prop),
      t = 0#64 ∧ g ≠ 0#64 ∧ s ≠ 0#64 ∧ st.Wf ∧ ar.Wf ∧ A ≠ [] ∧ B ≠ [] ∧
      min A.length B.length ≤ allocG ∧ B.length + 1 ≤ allocS ∧
      (CaPolyCtxPtrs ctx pool arena st ar ⋆ WithDom (FmpqPolySlotCap g allocG) dG ⋆
       WithDom (FmpqPolySlotCap s allocS) dS ⋆
       (fun mR => FmpqPolyReads st mR a A ∧ FmpqPolyReads st mR b B ∧ R mR)) m ∧
      ∀ (rc : BitVec 64) (st' : PoolState) (m' : Mem 64),
        (rc = 0#64 ∨ rc = 1#64) → st'.Wf → st.Extends st' →
        (rc = 1#64 → ∀ G S T : FmpqPoly, qPolyXgcdSpec G S T A B →
          (CaPolyCtxPtrs ctx pool arena st' ar ⋆ WithDom (FmpqPolyAtCap st' g G allocG) dG ⋆
           WithDom (FmpqPolyAtCap st' s S allocS) dS ⋆ R) m' → Q (1#64, ()) m') ∧
        (rc = 0#64 →
          (CaPolyCtxPtrs ctx pool arena st' ar ⋆ WithDom (FmpqPolySlotCap g allocG) dG ⋆
           WithDom (FmpqPolySlotCap s allocS) dS ⋆ R) m' → Q (0#64, ()) m')

end

private theorem ca_wp_jnz_t {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {c : Bool} {t e : Expr Val Cont rs} (hc : c = true) (h : wp Γ Q X t m) :
    wp Γ Q X (.jnz (Arg.var c) t e) m :=
  ⟨fun _ => h, fun hf => absurd (hc.symm.trans hf) (by decide)⟩

private theorem ca_wp_jnz_f {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {c : Bool} {t e : Expr Val Cont rs} (hc : c = false) (h : wp Γ Q X e m) :
    wp Γ Q X (.jnz (Arg.var c) t e) m :=
  ⟨fun ht => absurd (hc.symm.trans ht) (by decide), fun _ => h⟩

private theorem ca_wp_jnz_nz {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {v : BitVec 64} {t e : Expr Val Cont rs}
    (herr : v = 0#64 → wp Γ Q X t m) (hok : v ≠ 0#64 → wp Γ Q X e m) :
    wp Γ Q X (.let_ (Op.mk (OpCode.cmp CmpOp.eq i64 Ty.bool rfl) (Arg.var v, Arg.imm 0, ()))
      fun p => .jnz (Arg.var p.1) t e) m := by
  fsteps_straight; fbranch h0 hnz
  · exact herr h0
  · exact hok hnz

private theorem ca_rat_inv_div {a b : Rat} (ha : a ≠ 0) (hb : b ≠ 0) :
    a / b = (1 : Rat) / (b / a) := by
  rw [Rat.div_def, Rat.div_def, Rat.div_def, Rat.one_mul]
  have h1 : (b * a⁻¹) * (a * b⁻¹) = 1 := by
    rw [Rat.mul_assoc, ← Rat.mul_assoc a⁻¹, Rat.inv_mul_cancel a ha, Rat.one_mul,
      Rat.mul_inv_cancel b hb]
  have h2 := congrArg (· * (b * a⁻¹)⁻¹) h1
  rw [Rat.one_mul, Rat.mul_comm (b * a⁻¹), Rat.mul_assoc, Rat.mul_inv_cancel _
    (fun h => by
      have h0 := congrArg (· * a) h
      rw [Rat.zero_mul, Rat.mul_assoc, Rat.inv_mul_cancel a ha, Rat.mul_one] at h0
      exact hb h0), Rat.mul_one] at h2
  exact h2

private theorem ca_rat_one_div_ne_zero {a : Rat} (ha : a ≠ 0) : (1 : Rat) / a ≠ 0 := by
  intro h
  have h1 := congrArg (· * a) h
  rw [Rat.zero_mul, Rat.div_def, Rat.one_mul, Rat.inv_mul_cancel a ha] at h1
  exact absurd h1 (by decide)

private theorem ca_len_sub1_lt {n : Nat} (h : 1 ≤ n) : n - 1 < n :=
  Nat.sub_lt h Nat.zero_lt_one

private theorem ca_or4_assoc (a b c d : Prop) : (a ∨ (b ∨ c) ∨ d) ↔ (a ∨ b ∨ c ∨ d) :=
  ⟨fun h => by rcases h with h | (h | h) | h; exact .inl h; exact .inr (.inl h)
               exact .inr (.inr (.inl h)); exact .inr (.inr (.inr h)),
   fun h => by rcases h with h | h | h | h; exact .inl h; exact .inr (.inl (.inl h))
               exact .inr (.inl (.inr h)); exact .inr (.inr h)⟩

private theorem ca_or8_assoc (a b c d e f g h : Prop) :
    ((a ∨ b ∨ c ∨ d) ∨ e ∨ f ∨ g ∨ h) ↔ (a ∨ b ∨ c ∨ d ∨ e ∨ f ∨ g ∨ h) :=
  ⟨fun x => by
    rcases x with (x | x | x | x) | x | x | x | x
    · exact .inl x
    · exact .inr (.inl x)
    · exact .inr (.inr (.inl x))
    · exact .inr (.inr (.inr (.inl x)))
    · exact .inr (.inr (.inr (.inr (.inl x))))
    · exact .inr (.inr (.inr (.inr (.inr (.inl x)))))
    · exact .inr (.inr (.inr (.inr (.inr (.inr (.inl x))))))
    · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr x))))))
  , fun x => by
    rcases x with x | x | x | x | x | x | x | x
    · exact .inl (.inl x)
    · exact .inl (.inr (.inl x))
    · exact .inl (.inr (.inr (.inl x)))
    · exact .inl (.inr (.inr (.inr x)))
    · exact .inr (.inl x)
    · exact .inr (.inr (.inl x))
    · exact .inr (.inr (.inr (.inl x)))
    · exact .inr (.inr (.inr (.inr x)))⟩

private theorem ca_invmod_deg0_vacuous {B : FmpqPoly} (hBn : qPolyIsNormal B) (hB1 : B.length = 1)
    (z : CComplex) (hz : evalQPolyC B z = (0, 0)) : False := by
  cases B with
  | nil => simp at hB1
  | cons c rest =>
    cases rest with
    | cons _ _ => simp at hB1
    | nil =>
      have hcNz : c ≠ 0 := by have := qPolyIsNormal_last_ne_zero hBn (by simp); simpa using this
      rw [evalQPolyC_eq, evalQPolyComplex_singleton] at hz
      have h0 : CReal.ofRat c = 0 := congrArg Prod.fst hz
      exact hcNz ((CReal.ofRat_inj (p := c) (q := 0)).mp (by simpa [CReal.ofRat_zero] using h0))

private theorem ca_invmod_eval_mul_one {A B S T Qp Inv : FmpqPoly} (hBn : qPolyIsNormal B)
    (hxgcd : qPolyXgcdSpec qPolyOne S T A B) (hdiv : qPolyDivremSpec Qp Inv S B) :
    ∀ z : CComplex, evalQPolyC B z = (0, 0) →
      CComplex.cMul (evalQPolyC A z) (evalQPolyC Inv z) = (1, 0) := by
  intro z hzB; rcases hxgcd with ⟨_, _, _, hbez⟩; rcases hdiv with ⟨_, _, _, _, hS⟩
  have h1 := congrArg (fun p => evalQPolyComplex p z) hbez
  have h2 := congrArg (fun p => evalQPolyComplex p z) hS
  rw [evalQPolyComplex_add, evalQPolyComplex_mul, evalQPolyComplex_mul, evalQPolyComplex_one] at h1
  rw [evalQPolyComplex_normalise, evalQPolyComplex_add, evalQPolyComplex_mul, ← hBn] at h2
  rw [evalQPolyC_eq] at hzB; rw [evalQPolyC_eq, evalQPolyC_eq, cMul_eq]
  change (evalQPolyComplex A z).cMul (evalQPolyComplex Inv z) = CComplex.one
  have hz0 : evalQPolyComplex B z = CComplex.zero := hzB
  rw [hz0, CComplex.cMul_zero, CComplex.cAdd_zero] at h1
  rw [hz0, CComplex.cMul_zero, CComplex.zero_cAdd] at h2
  rw [← h2, CComplex.cMul_comm]; exact h1

private theorem ca_invmod_g_is_one {csG : FmpzPoly} {denG : Nat} {G : FmpqPoly}
    (hlen : csG.length = 1) (hc0 : csG.getD 0 0 = 1) (hd1 : (denG : Int) = 1)
    (hG : G = qPolyOfZPoly csG denG) : G = qPolyOne := by
  cases csG with
  | nil => simp at hlen
  | cons x xs =>
    cases xs with
    | cons _ _ => simp at hlen
    | nil =>
      simp only [List.getD_cons_zero] at hc0
      have hdN : denG = 1 := Int.natCast_inj.mp hd1
      rw [hG, hc0, hdN]; unfold qPolyOne qPolyOfZPoly
      simp only [List.map_cons, List.map_nil, qPolyNormalise]
      have h1 : ((1 : Int) : Rat) / ((1 : Nat) : Rat) = 1 := by
        rw [Rat.div_def, ← rat_intCast_natCast, Rat.intCast_one]
        exact Rat.mul_inv_cancel 1 (by decide)
      rw [h1]; simp

private theorem ca_alloc_temp_chain_step {arena p : BitVec 64} {ar0 arK arN : ArenaState}
    {cap : Nat} {Pacc : Mem 64 → Prop} {dAcc : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    (harNWf : arN.Wf) (hExt0K : ar0.clearRetired.Extends arK) (hExtKN : arK.Extends arN)
    (hcov : ∀ k, (dAcc k ∨ arK.retired k) ↔
      inRange (ar0.bufPtr + BitVec.ofNat 64 ar0.top) (arK.top - ar0.top) k)
    (hToDom : ∀ {R' : Mem 64 → Prop} {m' : Mem 64}, (Pacc ⋆ R') m' → (MemDom dAcc ⋆ R') m')
    (hRes : (p = 0#64 ∧ arK.Conserves arN (fun _ => False) (fun _ => False) ∧
        (FlintArenaAt arena arN ⋆ (Pacc ⋆ R)) m) ∨
      (p = arK.bufPtr + BitVec.ofNat 64 arK.top ∧ p ≠ 0#64 ∧
        arN = arK.bump (32 + 8 * cap) ∧
        (FlintArenaAt arena arN ⋆
         WithDom (FmpqPolySlotCap p cap) (inRange p (32 + 8 * cap)) ⋆ (Pacc ⋆ R)) m)) :
    ∃ (dP : BitVec 64 → Prop),
      ar0.clearRetired.Extends arN ∧
      (∀ k, ((dAcc k ∨ dP k) ∨ arN.retired k) ↔
        inRange (ar0.bufPtr + BitVec.ofNat 64 ar0.top) (arN.top - ar0.top) k) ∧
      (∀ {R' : Mem 64 → Prop} {m' : Mem 64},
        (((if p = 0#64 then emp else WithDom (FmpqPolySlotCap p cap) dP) ⋆ Pacc) ⋆ R') m' →
        (MemDom (fun k => dAcc k ∨ dP k) ⋆ R') m') ∧
      (p ≠ 0#64 → dP = inRange p (32 + 8 * cap)) ∧
      (FlintArenaAt arena arN ⋆
       (((if p = 0#64 then emp else WithDom (FmpqPolySlotCap p cap) dP) ⋆ Pacc) ⋆ R)) m := by
  have hExt0N := ArenaState.Extends.trans hExt0K hExtKN
  rcases hRes with ⟨rfl, hConsN, hmN⟩ | ⟨hpEq, hpNe, hEqN, hmN⟩
  · refine ⟨fun _ => False, hExt0N, fun k => ?_, fun {R'} {m'} hm' => ?_,
      fun h => absurd rfl h, by simp only [↓reduceIte]; fperm hmN⟩
    · have h1 := hcov k
      have h2 : (arN.retired k ↔ arK.retired k ∨ arK.Delta arN k) := by
        simpa [ArenaState.Conserves] using hConsN k
      have hd := ArenaState.Delta.trans hExt0K hExtKN harNWf k
      change inRange (ar0.bufPtr + BitVec.ofNat 64 ar0.top) (arN.top - ar0.top) k ↔
        inRange (ar0.bufPtr + BitVec.ofNat 64 ar0.top) (arK.top - ar0.top) k ∨ arK.Delta arN k at hd
      rw [hd, ← h1, h2]
      exact ⟨fun h => by rcases h with (h | hf) | (h | h); exact .inl (.inl h)
                         exact False.elim hf; exact .inl (.inr h); exact .inr h,
             fun h => by rcases h with (h | h) | h; exact .inl (.inl h)
                         exact .inr (.inl h); exact .inr (.inr h)⟩
    · simp only [↓reduceIte] at hm'
      rw [memDom_congr (fun k => Iff.of_eq (or_false (dAcc k)))]
      exact hToDom (fperm% hm')
  · refine ⟨inRange p (32 + 8 * cap), hExt0N, fun k => ?_, fun {R'} {m'} hm' => ?_,
      fun _ => rfl, by simp only [hpNe, ↓reduceIte]; fperm hmN⟩
    · have h1 := hcov k
      have hd := ArenaState.Delta.trans hExt0K hExtKN harNWf k
      change inRange (ar0.bufPtr + BitVec.ofNat 64 ar0.top) (arN.top - ar0.top) k ↔
        inRange (ar0.bufPtr + BitVec.ofNat 64 ar0.top) (arK.top - ar0.top) k ∨ arK.Delta arN k at hd
      have hret : arN.retired k ↔ arK.retired k := by rw [hEqN]; rfl
      have hdk : arK.Delta arN k ↔ inRange p (32 + 8 * cap) k := by
        rw [hEqN, hpEq]; simp [ArenaState.Delta, ArenaState.bump]
      rw [hd, ← h1, hret, hdk]
      exact ⟨fun h => by rcases h with (h | h) | h; exact .inl (.inl h)
                         exact .inr h; exact .inl (.inr h),
             fun h => by rcases h with (h | h) | h; exact .inl (.inl h)
                         exact .inr h; exact .inl (.inr h)⟩
    · simp only [hpNe, ↓reduceIte] at hm'
      have h1 := withDom_toMemDom
        (fperm% hm' : (WithDom (FmpqPolySlotCap p cap) (inRange p (32 + 8 * cap)) ⋆ _) m')
      have h2 := hToDom (fperm% h1 : (Pacc ⋆ _) m')
      have h3 := memDom_merge (fperm% h2 : (MemDom dAcc ⋆ MemDom (inRange p (32 + 8 * cap)) ⋆ _) m')
      fperm h3

private theorem ca_xgcd_set_den_to_lc {st : PoolState} {p : BitVec 64} {R0 : FmpqPoly}
    {alloc : Nat} {dP : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    (hR0ne : R0 ≠ []) (hm : (WithDom (FmpqPolyAtCap st p R0 alloc) dP ⋆ R) m) :
    ∃ (cs : FmpzPoly) (den : Nat) (cPtr lcNumH lcDenH : BitVec 64),
      0 < den ∧ zPolyIsNormal cs ∧ cs ≠ [] ∧ R0 = qPolyOfZPoly cs den ∧
      cs.getD (cs.length - 1) 0 ≠ 0 ∧ BigInt.Denotes st lcNumH (cs.getD (cs.length - 1) 0) ∧
      BigInt.Denotes st lcDenH (den : Int) ∧
      ((den : Int) : Rat) / (cs.getD (cs.length - 1) 0 : Rat) = (1 : Rat) / qPolyLead R0 ∧
      qPolyNormalise (cs.map fun c : Int => (c : Rat) / (cs.getD (cs.length - 1) 0 : Rat)) =
        qPolyMakeMonic R0 ∧
      loadVal m i64 p = some cPtr ∧
      loadVal m i64 (p + 16#64) = some (BitVec.ofNat 64 cs.length) ∧
      loadVal m i64 (cPtr + (BitVec.ofNat 64 cs.length - 1) * 8#64) = some lcNumH ∧
      loadVal m i64 (p + 8#64) = some lcDenH ∧ storeOk m i64 (p + 8#64) ∧
      (WithDom (FmpqPolyRawAtCap st p cs (cs.getD (cs.length - 1) 0) alloc) dP ⋆ R)
        (storeMem m i64 (p + 8#64) lcNumH) := by
  obtain ⟨cs, den, cPtr, hd, hs, tail, hdp, hn, _, _, hP, _, hlen, hal, hlt, hdenL, hdd,
    hdP, hflat⟩ := fmpqPolyAtCap_withDom_unpack hm
  have hcsNe : cs ≠ [] := fun h => hR0ne (by rw [hP, h]; rfl)
  have hcsPos : 1 ≤ cs.length := by cases cs with | nil => exact absurd rfl hcsNe | cons _ _ => simp
  have hcsLeAl : cs.length ≤ alloc := hlen ▸ hal ▸ Nat.le_add_right hs.length tail.length
  have hlenNat : (BitVec.ofNat 64 cs.length).toNat = cs.length := fk_ofNat_le58 hcsLeAl hlt
  have hm1Nat : (BitVec.ofNat 64 cs.length - 1).toNat = cs.length - 1 := by
    change (BitVec.ofNat 64 cs.length - 1#64).toNat = cs.length - 1
    rw [fk_sub1_tn (hlenNat.symm ▸ hcsPos), hlenNat]
  have hcsSubLt : cs.length - 1 < cs.length := ca_len_sub1_lt hcsPos
  have hhsSubLt : cs.length - 1 < hs.length := hlen.symm ▸ hcsSubLt
  have hm1LtHs : (BitVec.ofNat 64 cs.length - 1).toNat < hs.length := hm1Nat.symm ▸ hhsSubLt
  have hm1Lt : (BitVec.ofNat 64 cs.length - 1).toNat < (hs ++ tail).length := by
    rw [List.length_append]; exact Nat.lt_of_lt_of_le hm1LtHs (Nat.le_add_right _ _)
  let lcNumH := (hs ++ tail)[(BitVec.ofNat 64 cs.length - 1).toNat]'hm1Lt
  have hlcDen : BigInt.Denotes st lcNumH (cs.getD (cs.length - 1) 0) := by
    dsimp only [lcNumH]; rw [List.getElem_append_left hm1LtHs, list_getD_lt hcsSubLt]
    have h1 := BigIntListDenotes.getElem hdenL (cs.length - 1) hhsSubLt hcsSubLt
    have h2 : hs[(BitVec.ofNat 64 cs.length - 1).toNat]'hm1LtHs = hs[cs.length - 1]'hhsSubLt := by
      congr 1
    rw [h2]; exact h1
  have hlcNz : cs.getD (cs.length - 1) 0 ≠ 0 := zPolyIsNormal_last_ne_zero hn hcsNe
  have hinvEq : ((den : Int) : Rat) / (cs.getD (cs.length - 1) 0 : Rat) =
      (1 : Rat) / qPolyLead R0 := by
    have hR0n : qPolyIsNormal R0 := by rw [hP]; exact qPolyOfZPoly_isNormal cs den
    rw [qPolyLead_eq_getD hR0n hR0ne, hP, qPolyOfZPoly_length hn hdp, qPolyOfZPoly_getD]
    have hdaR : ((den : Nat) : Rat) ≠ 0 := rat_natCast_ne_zero (Nat.ne_of_gt hdp)
    have hlcR : (cs.getD (cs.length - 1) 0 : Rat) ≠ 0 := rat_intCast_ne_zero hlcNz
    rw [rat_intCast_natCast]; exact ca_rat_inv_div hdaR hlcR
  obtain ⟨hstD, hm1⟩ := store_cell64 lcNumH
    (fperm% hflat : (cell64 (p + 8#64) hd ⋆ _) m)
  exact ⟨cs, den, cPtr, lcNumH, hd, hdp, hn, hcsNe, hP, hlcNz, hlcDen, hdd, hinvEq,
    by rw [hP]; exact (fmpq_poly_make_monic_raw hdp hn hcsNe).2,
    loadVal_cell64 (fperm% hflat), loadVal_cell64 (fperm% hflat),
    qp_array64_load_idx hm1Lt (fperm% hflat),
    loadVal_cell64 (fperm% hflat), hstD,
    fmpqPolyRawAtCap_withDom_pack hlcNz hlen hal hlt hdenL hlcDen hdP (fperm% hm1)⟩

private theorem ca_xgcd_set_step {Γ : Env} {Q : Post [i64]} {X : XPost}
    (hSet : Γ.Has "fmpq_poly_set" fmpqPolySetSpec)
    {arena dst src : Val i64} {kOk kFail : Expr Val Cont [i64]}
    {st : PoolState} {ar : ArenaState} {P : FmpqPoly} {alD alS : Nat}
    {dD dS : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    (hwf : st.Wf) (har : ar.Wf) (hle : P.length ≤ alD)
    (hm : (FlintArenaAt arena ar ⋆ WithDom (FmpqPolySlotCap dst alD) dD ⋆
      WithDom (FmpqPolyAtCap st src P alS) dS ⋆ R) m)
    (hOk : ∀ m1, (FlintArenaAt arena ar ⋆ WithDom (FmpqPolyAtCap st dst P alD) dD ⋆
      WithDom (FmpqPolyAtCap st src P alS) dS ⋆ R) m1 → wp Γ Q X kOk m1)
    (hFail : ∀ m1, (FlintArenaAt arena ar ⋆ WithDom (FmpqPolySlotCap dst alD) dD ⋆
      WithDom (FmpqPolyAtCap st src P alS) dS ⋆ R) m1 → wp Γ Q X kFail m1) :
    wp Γ Q X (Expr.call (as := [i64, i64, i64]) (bs := [i64]) "fmpq_poly_set"
      (Arg.var arena, Arg.var dst, Arg.var src, ()) fun pr =>
      Expr.let_ (Op.mk (OpCode.cmp CmpOp.eq i64 Ty.bool rfl) (Arg.var pr.fst, Arg.imm 0, ()))
        fun pz => Expr.jnz (Arg.var pz.fst) kFail kOk) m := by
  have hne : dst ≠ src := qp_xgcd_slot_at_ne (m := m) (fperm% hm)
  refine wp_call_spec hSet ?_; dsimp only [vals, Arg.val]
  refine ⟨st, ar, P, alD, alS, dD, dS, R, hwf, har, ?_, ?_⟩
  · unfold FmpqPolyUnaryCapPre; simp only [hne, ↓reduceIte]; fperm hm
  dsimp only; intro _ ar1 al1 d1 m1 _ _ _ _ hNoR
  obtain ⟨h1, h2, h3⟩ := hNoR hle; rw [h1, h2, h3]
  constructor
  · intro hrc hm1; subst hrc; fsteps_straight; refine ca_wp_jnz_f rfl ?_
    unfold FmpqPolyUnaryCapPost FmpqPolyUnaryCapRest at hm1; simp only [hne, ↓reduceIte] at hm1
    exact hOk m1 (fperm% hm1)
  · intro hrc hm1; subst hrc; fsteps_straight; refine ca_wp_jnz_t rfl ?_
    unfold FmpqPolyUnaryCapFail FmpqPolyUnaryCapRest at hm1; simp only [hne, ↓reduceIte] at hm1
    exact hFail m1 (fperm% hm1)

private noncomputable def caXgcdPostExpr (pool arena savedTop g s r0 s0 t0 : Val i64) :
    Expr Val Cont [i64] :=
  let setIf (dst src : Val i64) (J : Cont [i64]) (okV : Arg Val i64) :=
    caCmp CmpOp.ne (Arg.var dst) (Arg.imm 0) fun p0 =>
    Expr.jnz (Arg.var p0)
      (caCallZ [i64, i64, i64] "fmpq_poly_set" (Arg.var arena, Arg.var dst, Arg.var src, ())
        (Expr.jump J (Arg.imm 0, ())) (Expr.jump J (okV, ())))
      (Expr.jump J (okV, ()))
  Expr.load i64 (Arg.var r0) fun cR0 =>
  caLdOff r0 16 fun lenR0 =>
  caOp2 (OpCode.sub i64) (Arg.var lenR0) (Arg.imm 1) fun pm1 =>
  caLdIdx cR0 pm1 fun lcNum =>
  caLdOff r0 8 fun lcDen =>
  caStOff lcNum r0 8
    (Expr.group (sig := [[]]) (fun _ => Blocks.cons (fun _ => caAbort arena savedTop) Blocks.nil)
      fun Jf =>
     caCallZ [i64, i64] "fmpq_poly_canonicalise" (Arg.var pool, Arg.var r0, ())
       (Expr.jump Jf.fst ())
       (caCallZ [i64, i64, i64, i64] "fmpq_poly_scale_frac"
          (Arg.var pool, Arg.var s0, Arg.var lcDen, Arg.var lcNum, ()) (Expr.jump Jf.fst ())
          (caCallZ [i64, i64, i64, i64] "fmpq_poly_scale_frac"
             (Arg.var pool, Arg.var t0, Arg.var lcDen, Arg.var lcNum, ()) (Expr.jump Jf.fst ())
             (Expr.group (sig := [[i64]]) (fun _ => Blocks.cons (fun pk1 =>
                Expr.group (sig := [[i64]]) (fun _ => Blocks.cons (fun pk2 =>
                  Expr.group (sig := [[i64]]) (fun _ => Blocks.cons (fun pk3 =>
                    caStOff savedTop arena 8 (Expr.ret (Arg.var pk3.fst, ()))) Blocks.nil) fun J3 =>
                  caCmp CmpOp.ne (Arg.var pk2.fst) (Arg.imm 0) fun pok2 =>
                  Expr.jnz (Arg.var pok2) (setIf 0#64 t0 J3.fst (Arg.var pk2.fst))
                    (Expr.jump J3.fst (Arg.var pk2.fst, ()))) Blocks.nil) fun J2 =>
                caCmp CmpOp.ne (Arg.var pk1.fst) (Arg.imm 0) fun pok1 =>
                Expr.jnz (Arg.var pok1) (setIf s s0 J2.fst (Arg.var pk1.fst))
                  (Expr.jump J2.fst (Arg.var pk1.fst, ()))) Blocks.nil) fun J1 =>
              setIf g r0 J1.fst (Arg.imm 1)))))

private theorem ca_xgcd_post_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    (hCan : Γ.Has "fmpq_poly_canonicalise" fmpqPolyCanonicaliseCapSpec)
    (hScale : Γ.Has "fmpq_poly_scale_frac" fmpqPolyScaleFracSpec)
    (hSet : Γ.Has "fmpq_poly_set" fmpqPolySetSpec)
    {ctx pool arena g s r0 s0 t0 : Val i64} {st stL : PoolState} {ar arT : ArenaState}
    {A B R0 S0 T0 : FmpqPoly} {allocG allocS cap : Nat}
    {dG dS dR0 dS0 dT0 dRest : BitVec 64 → Prop} {R : Mem 64 → Prop} {mR ml : Mem 64}
    (hgNe : g ≠ 0#64) (hsNe : s ≠ 0#64) (hRmR : R mR)
    (hwfL : stL.Wf) (hExt0L : st.Extends stL) (harT : arT.Wf)
    (hExtFT : ar.clearRetired.Extends arT)
    (hcov : ∀ k, ((dR0 k ∨ dS0 k ∨ dT0 k ∨ dRest k) ∨ arT.retired k) ↔
      inRange (ar.bufPtr + BitVec.ofNat 64 ar.top) (arT.top - ar.top) k)
    (hA : qPolyIsNormal A) (hB : qPolyIsNormal B) (hAne : A ≠ []) (hBne : B ≠ [])
    (hR0 : qPolyIsNormal R0) (hR0ne : R0 ≠ []) (hS0 : qPolyIsNormal S0)
    (hbez : qPolyAdd (qPolyMul S0 A) (qPolyMul T0 B) = R0)
    (hcd : ∀ d, (qPolyDivides d A ∧ qPolyDivides d B) ↔ qPolyDivides d R0)
    (hS0le : S0.length ≤ B.length + 1) (hFitG : min A.length B.length ≤ allocG)
    (hFitS : B.length + 1 ≤ allocS)
    (hml : (FlintPolyCtxPtrs ctx pool arena stL arT ⋆ MemDom ar.retired ⋆ MemDom dRest ⋆
      WithDom (FmpqPolySlotCap g allocG) dG ⋆ WithDom (FmpqPolySlotCap s allocS) dS ⋆
               WithDom (FmpqPolyAtCap stL r0 R0 cap) dR0 ⋆
      WithDom (FmpqPolyAtCap stL s0 S0 cap) dS0 ⋆ WithDom (FmpqPolyAtCap stL t0 T0 cap) dT0 ⋆
               Eq mR) ml)
    (hDone : ∀ (rc : BitVec 64) (st' : PoolState) (m' : Mem 64),
      (rc = 0#64 ∨ rc = 1#64) → st'.Wf → st.Extends st' →
      (rc = 1#64 → ∀ G S T : FmpqPoly, qPolyXgcdSpec G S T A B →
        (CaPolyCtxPtrs ctx pool arena st' ar ⋆ WithDom (FmpqPolyAtCap st' g G allocG) dG ⋆
         WithDom (FmpqPolyAtCap st' s S allocS) dS ⋆ R) m' → Q (1#64, ()) m') ∧
      (rc = 0#64 →
        (CaPolyCtxPtrs ctx pool arena st' ar ⋆ WithDom (FmpqPolySlotCap g allocG) dG ⋆
         WithDom (FmpqPolySlotCap s allocS) dS ⋆ R) m' → Q (0#64, ()) m')) :
    wp Γ Q X (caXgcdPostExpr pool arena (BitVec.ofNat 64 ar.top) g s r0 s0 t0) ml := by
  have hRel : ∀ {stF : PoolState} {Pg Ps : Mem 64 → Prop} {mF : Mem 64},
      (cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool stF ⋆
       FlintArenaAt arena arT ⋆ MemDom ar.retired ⋆ MemDom dRest ⋆ Pg ⋆ Ps ⋆
       WithDom (FmpqPolySlotCap r0 cap) dR0 ⋆ WithDom (FmpqPolySlotCap s0 cap) dS0 ⋆
                WithDom (FmpqPolySlotCap t0 cap) dT0 ⋆ Eq mR) mF →
      storeOk mF i64 (arena + 8#64) ∧
      (CaPolyCtxPtrs ctx pool arena stF ar ⋆ Pg ⋆ Ps ⋆ R)
        (storeMem mF i64 (arena + 8#64) (BitVec.ofNat 64 ar.top)) := by
    intro stF Pg Ps mF hmF
    have h0 := ca_slots2_memDom (fperm% hmF : (WithDom (FmpqPolySlotCap s0 cap) dS0 ⋆
                                          WithDom (FmpqPolySlotCap t0 cap) dT0 ⋆ _) mF)
    have h1 := withDom_toMemDom (fperm% h0 : (WithDom (FmpqPolySlotCap r0 cap) dR0 ⋆
      _) mF)
    have hm1 := memDom_merge (fperm% h1 : (MemDom (fun k => dS0 k ∨ dT0 k) ⋆ MemDom dRest ⋆ _) mF)
    have hm2 := memDom_merge (fperm% hm1 :
      (MemDom dR0 ⋆ MemDom (fun k => (dS0 k ∨ dT0 k) ∨ dRest k) ⋆ _) mF)
    have hEq : (fun k => dR0 k ∨ (dS0 k ∨ dT0 k) ∨ dRest k) =
        (fun k => dR0 k ∨ dS0 k ∨ dT0 k ∨ dRest k) :=
      funext fun k => propext (ca_or4_assoc (dR0 k) (dS0 k) (dT0 k) (dRest k))
    rw [hEq] at hm2
    obtain ⟨hstT, hmRel⟩ := arena_release_frame (ar0 := ar) (arF := arT)
      (dDead := fun k => dR0 k ∨ dS0 k ∨ dT0 k ∨ dRest k) (m := mF) harT
      hExtFT.1 hExtFT.2.1 hExtFT.2.2.1 hcov (fperm% hm2)
    have hC : (CaPolyCtxPtrs ctx pool arena stF ar ⋆ Pg ⋆ Ps ⋆ Eq mR)
        (storeMem mF i64 (arena + 8#64) (BitVec.ofNat 64 ar.top)) := by
      unfold CaPolyCtxPtrs; fperm hmRel
    exact ⟨hstT, fperm% (qp_eq_to_R hRmR (fperm% hC : (_ ⋆ Eq mR) _))⟩
  obtain ⟨cs0, den0, cR0, lcNumH, lcDenH, _, _, _, _, _, hlcDen, hdd0, hinvEq, hmonic,
    hldC, hldL, hldLc, hldD, hstD, hraw0⟩ := ca_xgcd_set_den_to_lc hR0ne
    (fperm% hml : (WithDom (FmpqPolyAtCap stL r0 R0 cap) dR0 ⋆ _) ml)
  obtain ⟨hxgcdSpec, hGlenLe⟩ := qPolyXgcd_finish hA hB hAne hBne hR0 hR0ne hbez hcd
  let G := qPolyMakeMonic R0; let S := qPolyScale ((1 : Rat) / qPolyLead R0) S0
  let T := qPolyScale ((1 : Rat) / qPolyLead R0) T0
  have hSlen : S.length ≤ B.length + 1 := by
    have hinvNz : (1 : Rat) / qPolyLead R0 ≠ 0 :=
      ca_rat_one_div_ne_zero (qPolyLead_ne_zero hR0 hR0ne)
    rw [show S.length = S0.length from qp_xgcd_scale_len hS0 hinvNz]; exact hS0le
  dsimp only [caXgcdPostExpr, caOp2, caCmp, caOff, caIdx, caAbort, caLdOff, caStOff, caLdIdx,
    caCallZ]
  fsteps_straight; refine wp_ld hldC ?_; fsteps_straight; refine wp_ld hldL ?_
  fsteps_straight; refine wp_ld hldLc ?_; fsteps_straight; refine wp_ld hldD ?_
  refine wp_store_off (off := 8#64) hstD ?_
  refine wp_join_state0 (α := Unit) (fun _ mf =>
    ∃ stF : PoolState, stF.Wf ∧ st.Extends stF ∧
      (cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool stF ⋆
       FlintArenaAt arena arT ⋆ MemDom ar.retired ⋆ MemDom dRest ⋆
       WithDom (FmpqPolySlotCap g allocG) dG ⋆ WithDom (FmpqPolySlotCap s allocS) dS ⋆
       WithDom (FmpqPolySlotCap r0 cap) dR0 ⋆ WithDom (FmpqPolySlotCap s0 cap) dS0 ⋆
       WithDom (FmpqPolySlotCap t0 cap) dT0 ⋆ Eq mR) mf)
    (fun _ _ mf ⟨stF, hwfF, hExtF, hmf⟩ => by
      obtain ⟨hstT, hmC⟩ := hRel hmf
      exact wp_ret_store_off hstT ((hDone 0#64 stF _ (Or.inl rfl) hwfF hExtF).2 rfl hmC))
    (fun Jf hJf => ?_)
  have hrawU := qp_ctxPtrs_unpack (fperm% hraw0 :
    (FlintPolyCtxPtrs ctx pool arena stL arT ⋆ _) (storeMem ml i64 (r0 + 8#64) lcNumH))
  refine wp_call_spec hCan ?_; dsimp only [vals, Arg.val]
  refine ⟨stL, cs0, cs0.getD (cs0.length - 1) 0, cap, dR0, _, hwfL, fperm% hrawU, ?_⟩
  dsimp only; intro _ st1 m1 _ hwf1 hExtL1
  have hExt01 := PoolState.Extends.trans hExt0L hExtL1
  constructor
  · intro hrc1 hm1; subst hrc1; fsteps_straight; refine ca_wp_jnz_f rfl ?_
    rw [hmonic] at hm1
    have hm1S := qp_xgcd_atCap_mono hExtL1
      (fperm% hm1 : (WithDom (FmpqPolyAtCap stL s0 S0 cap) dS0 ⋆ _) m1)
    refine wp_call_spec hScale ?_; dsimp only [vals, Arg.val]
    refine ⟨st1, S0, (den0 : Int), cs0.getD (cs0.length - 1) 0, cap, dS0, _, hwf1,
      BigInt.Denotes.mono hExtL1 hdd0, BigInt.Denotes.mono hExtL1 hlcDen,
      fperm% hm1S, ?_⟩
    dsimp only; intro _ st2 m2 _ hwf2 hExt12
    have hExt02 := PoolState.Extends.trans hExt01 hExt12
    have hExtL2 := PoolState.Extends.trans hExtL1 hExt12
    constructor
    · intro hrc2 _ hm2; subst hrc2; fsteps_straight; refine ca_wp_jnz_f rfl ?_
      rw [hinvEq] at hm2
      have hm2T := qp_xgcd_atCap_mono hExtL2
        (fperm% hm2 : (WithDom (FmpqPolyAtCap stL t0 T0 cap) dT0 ⋆ _) m2)
      refine wp_call_spec hScale ?_; dsimp only [vals, Arg.val]
      refine ⟨st2, T0, (den0 : Int), cs0.getD (cs0.length - 1) 0, cap, dT0, _, hwf2,
        BigInt.Denotes.mono hExtL2 hdd0, BigInt.Denotes.mono hExtL2 hlcDen,
        fperm% hm2T, ?_⟩
      dsimp only; intro _ st3 m3 _ hwf3 hExt23
      have hExt03 := PoolState.Extends.trans hExt02 hExt23
      constructor
      · intro hrc3 _ hm3; subst hrc3; fsteps_straight; refine ca_wp_jnz_f rfl ?_
        rw [hinvEq] at hm3
        have hm3R0 := qp_xgcd_atCap_mono (PoolState.Extends.trans hExt12 hExt23)
          (fperm% hm3 : (WithDom (FmpqPolyAtCap st1 r0 G cap) dR0 ⋆ _) m3)
        have hm3S0 := qp_xgcd_atCap_mono hExt23
          (fperm% hm3R0 : (WithDom (FmpqPolyAtCap st2 s0 S cap) dS0 ⋆ _) m3)
        let Pgs (ok : BitVec 64) (Ps : Mem 64 → Prop) : Mem 64 → Prop :=
          cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool st3 ⋆
          FlintArenaAt arena arT ⋆ MemDom ar.retired ⋆ MemDom dRest ⋆
          (if ok = 1#64 then WithDom (FmpqPolyAtCap st3 g G allocG) dG
            else WithDom (FmpqPolySlotCap g allocG) dG) ⋆ Ps ⋆
          WithDom (FmpqPolyAtCap st3 r0 G cap) dR0 ⋆ WithDom (FmpqPolyAtCap st3 s0 S cap) dS0 ⋆
                   WithDom (FmpqPolyAtCap st3 t0 T cap) dT0 ⋆ Eq mR
        refine wp_join_state1 (α := BitVec 64) (fun x => x)
          (fun ok1 mG =>
            (ok1 = 0#64 ∨ ok1 = 1#64) ∧ Pgs ok1 (WithDom (FmpqPolySlotCap s allocS) dS) mG)
          (fun _ ok1 mG ⟨hok1, hmG⟩ => ?_) (fun J1 hJ1 => ?_)
        · fsteps_straight
          refine wp_join_state1 (α := BitVec 64) (fun x => x)
            (fun ok2 mS => (ok2 = 0#64 ∨ ok2 = 1#64) ∧
              Pgs ok2 (if ok2 = 1#64 then WithDom (FmpqPolyAtCap st3 s S allocS) dS
                else WithDom (FmpqPolySlotCap s allocS) dS) mS)
            (fun _ ok2 mS ⟨hok2, hmS⟩ => ?_) (fun J2 hJ2 => ?_)
          · fsteps_straight
            refine wp_join_state1 (α := BitVec 64) (fun x => x) (fun ok3 mT => ok3 = ok2 ∧ mT = mS)
              (fun _ ok3 mT ⟨hok3Eq, hmTEq⟩ => ?_) (fun J3 hJ3 => ?_)
            · subst hok3Eq; subst hmTEq
              have h2 := ca_at3_slot (by dsimp only [Pgs] at hmS; fperm hmS :
                (WithDom (FmpqPolyAtCap st3 r0 G cap) dR0 ⋆
                 WithDom (FmpqPolyAtCap st3 s0 S cap) dS0 ⋆
                          WithDom (FmpqPolyAtCap st3 t0 T cap) dT0 ⋆ _) mT)
              obtain ⟨hstT, hmC⟩ := hRel
                (Pg := if ok3 = 1#64 then WithDom (FmpqPolyAtCap st3 g G allocG) dG
                  else WithDom (FmpqPolySlotCap g allocG) dG)
                (Ps := if ok3 = 1#64 then WithDom (FmpqPolyAtCap st3 s S allocS) dS
                  else WithDom (FmpqPolySlotCap s allocS) dS)
                (mF := mT) (fperm% h2)
              refine wp_ret_store_off hstT ?_
              rcases hok2 with rfl | rfl
              · simp only [show (0#64 : BitVec 64) ≠ 1#64 by decide, ↓reduceIte] at hmC
                exact (hDone 0#64 st3 _ (Or.inl rfl) hwf3 hExt03).2 rfl hmC
              · simp only [↓reduceIte] at hmC
                exact (hDone 1#64 st3 _ (Or.inr rfl) hwf3 hExt03).1 rfl G S T hxgcdSpec hmC
            · fsteps_straight; fbranch _hok2Nz _hok2Z
              · fsteps_straight; fbranch htNz _ht0; · exact absurd htNz (by decide)
                fsteps_straight; exact hJ3 ok2 mS ⟨rfl, rfl⟩
              · fsteps_straight; exact hJ3 ok2 mS ⟨rfl, rfl⟩
          · fsteps_straight; fbranch hok1Nz hok1Z
            · have h1eq : ok1 = 1#64 := hok1.resolve_left hok1Nz
              subst h1eq; dsimp only [Pgs] at hmG; simp only [↓reduceIte] at hmG
              fsteps_straight; fbranch _hsNz hs0
              · refine ca_xgcd_set_step hSet (P := S) (alD := allocS) (alS := cap)
                  hwf3 harT (Nat.le_trans hSlen hFitS) (fperm% hmG)
                  (fun mSs hmSs => hJ2 1#64 mSs ⟨Or.inr rfl, by
                    dsimp only [Pgs]; simp only [↓reduceIte]; fperm hmSs⟩)
                  (fun mSs hmSs => by
                    have hgs := qp_xgcd_atCap_to_slot
                      (fperm% hmSs : (WithDom (FmpqPolyAtCap st3 g G allocG) dG ⋆
                        _) mSs)
                    exact hJ2 0#64 mSs ⟨Or.inl rfl, by
                      dsimp only [Pgs]
                      simp only [show (0#64 : BitVec 64) ≠ 1#64 by decide, ↓reduceIte]
                      fperm hgs⟩)
              · exact absurd hs0 hsNe
            · subst hok1Z; fsteps_straight; exact hJ2 0#64 mG ⟨Or.inl rfl, by
                dsimp only [Pgs] at hmG ⊢
                simp only [show (0#64 : BitVec 64) ≠ 1#64 by decide, ↓reduceIte] at hmG ⊢
                exact hmG⟩
        · fsteps_straight; fbranch _hgNz hg0
          · refine ca_xgcd_set_step hSet (P := G) (alD := allocG) (alS := cap)
              hwf3 harT (Nat.le_trans hGlenLe hFitG) (fperm% hm3S0)
              (fun mSg hmSg => hJ1 1#64 mSg ⟨Or.inr rfl, by
                dsimp only [Pgs]; simp only [↓reduceIte]; fperm hmSg⟩)
              (fun mSg hmSg => hJ1 0#64 mSg ⟨Or.inl rfl, by
                dsimp only [Pgs]; simp only [show (0#64 : BitVec 64) ≠ 1#64 by decide, ↓reduceIte]
                fperm hmSg⟩)
          · exact absurd hg0 hgNe
      · intro hrc3 hm3; subst hrc3; fsteps_straight; refine ca_wp_jnz_t rfl ?_
        have h1 := ca_at2_slot (fperm% hm3 :
          (WithDom (FmpqPolyAtCap st1 r0 G cap) dR0 ⋆ WithDom (FmpqPolyAtCap st2 s0 S cap) dS0 ⋆
                    _) m3)
        exact hJf () m3 ⟨st3, hwf3, hExt03, fperm% h1⟩
    · intro hrc2 hm2; subst hrc2; fsteps_straight; refine ca_wp_jnz_t rfl ?_
      have h1 := ca_at2_slot (fperm% hm2 :
        (WithDom (FmpqPolyAtCap st1 r0 G cap) dR0 ⋆ WithDom (FmpqPolyAtCap stL t0 T0 cap) dT0 ⋆
                  _) m2)
      exact hJf () m2 ⟨st2, hwf2, hExt02, fperm% h1⟩
  · intro hrc1 hm1; subst hrc1; fsteps_straight; refine ca_wp_jnz_t rfl ?_
    have h1 := ca_at2_slot (fperm% hm1 :
      (WithDom (FmpqPolyAtCap stL s0 S0 cap) dS0 ⋆ WithDom (FmpqPolyAtCap stL t0 T0 cap) dT0 ⋆
                _) m1)
    exact hJf () m1 ⟨st1, hwf1, hExt01, fperm% h1⟩

private noncomputable def caXgcdShiftExpr
    (arena savedTop loopTop r0 r1 r2 s0 s1 s2 t0 t1 t2 : Val i64) (Jnext : Cont []) :
    Expr Val Cont [i64] :=
  Expr.group (sig := [[]]) (fun _ => Blocks.cons (fun _ => caAbort arena savedTop) Blocks.nil)
    fun Jf2 =>
  let cp (dst src : Val i64) k :=
    caCallZ [i64, i64, i64] "fmpq_poly_set" (Arg.var arena, Arg.var dst, Arg.var src, ())
      (Expr.jump Jf2.fst ()) k
  cp r0 r1 (cp r1 r2 (cp s0 s1 (cp s1 s2 (cp t0 t1 (cp t1 t2
    (caStOff loopTop arena 8 (Expr.jump Jnext ())))))))

private theorem ca_xgcd_shift_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    (hSet : Γ.Has "fmpq_poly_set" fmpqPolySetSpec)
    {arena savedTop r0 r1 r2 s0 s1 s2 t0 t1 t2 : Val i64} {Jnext : Cont []}
    {st4 : PoolState} {arT : ArenaState} {R1 R2 S1 S2 T1 T2 : FmpqPoly} {cap : Nat}
    {dR0 dR1 dR2 dS0 dS1 dS2 dT0 dT1 dT2 : BitVec 64 → Prop} {Rbg : Mem 64 → Prop} {m4 : Mem 64}
    (hwf4 : st4.Wf) (harT : arT.Wf)
    (hR1le : R1.length ≤ cap) (hR2le : R2.length ≤ cap) (hS1le : S1.length ≤ cap)
    (hS2le : S2.length ≤ cap) (hT1le : T1.length ≤ cap) (hT2le : T2.length ≤ cap)
    (hm4 : (FlintArenaAt arena arT ⋆ WithDom (FmpqPolySlotCap r0 cap) dR0 ⋆
            WithDom (FmpqPolyAtCap st4 r1 R1 cap) dR1 ⋆
      WithDom (FmpqPolyAtCap st4 r2 R2 cap) dR2 ⋆ WithDom (FmpqPolySlotCap s0 cap) dS0 ⋆
               WithDom (FmpqPolyAtCap st4 s1 S1 cap) dS1 ⋆
      WithDom (FmpqPolyAtCap st4 s2 S2 cap) dS2 ⋆ WithDom (FmpqPolySlotCap t0 cap) dT0 ⋆
               WithDom (FmpqPolyAtCap st4 t1 T1 cap) dT1 ⋆
      WithDom (FmpqPolyAtCap st4 t2 T2 cap) dT2 ⋆ Rbg) m4)
    (hNext : ∀ m11, (FlintArenaAt arena arT ⋆ WithDom (FmpqPolyAtCap st4 r0 R1 cap) dR0 ⋆
                     WithDom (FmpqPolyAtCap st4 r1 R2 cap) dR1 ⋆
      WithDom (FmpqPolySlotCap r2 cap) dR2 ⋆ WithDom (FmpqPolyAtCap st4 s0 S1 cap) dS0 ⋆
               WithDom (FmpqPolyAtCap st4 s1 S2 cap) dS1 ⋆ WithDom (FmpqPolySlotCap s2 cap) dS2 ⋆
      WithDom (FmpqPolyAtCap st4 t0 T1 cap) dT0 ⋆ WithDom (FmpqPolyAtCap st4 t1 T2 cap) dT1 ⋆
               WithDom (FmpqPolySlotCap t2 cap) dT2 ⋆ Rbg) m11 →
      Jnext () m11)
    (hFail : ∀ mf, (FlintArenaAt arena arT ⋆ WithDom (FmpqPolySlotCap r0 cap) dR0 ⋆
                    WithDom (FmpqPolySlotCap r1 cap) dR1 ⋆
      WithDom (FmpqPolySlotCap r2 cap) dR2 ⋆ WithDom (FmpqPolySlotCap s0 cap) dS0 ⋆
               WithDom (FmpqPolySlotCap s1 cap) dS1 ⋆ WithDom (FmpqPolySlotCap s2 cap) dS2 ⋆
      WithDom (FmpqPolySlotCap t0 cap) dT0 ⋆ WithDom (FmpqPolySlotCap t1 cap) dT1 ⋆
               WithDom (FmpqPolySlotCap t2 cap) dT2 ⋆ Rbg) mf →
      storeOk mf i64 (arena + 8#64) ∧ Q (0#64, ()) (storeMem mf i64 (arena + 8#64) savedTop)) :
    wp Γ Q X (caXgcdShiftExpr arena savedTop (BitVec.ofNat 64 arT.top)
      r0 r1 r2 s0 s1 s2 t0 t1 t2 Jnext) m4 := by
  dsimp only [caXgcdShiftExpr, caOp2, caCmp, caOff, caAbort, caStOff, caCallZ]
  refine wp_join_state0 (α := Unit) (fun _ mf =>
    (FlintArenaAt arena arT ⋆ WithDom (FmpqPolySlotCap r0 cap) dR0 ⋆
     WithDom (FmpqPolySlotCap r1 cap) dR1 ⋆ WithDom (FmpqPolySlotCap r2 cap) dR2 ⋆
     WithDom (FmpqPolySlotCap s0 cap) dS0 ⋆ WithDom (FmpqPolySlotCap s1 cap) dS1 ⋆
              WithDom (FmpqPolySlotCap s2 cap) dS2 ⋆
     WithDom (FmpqPolySlotCap t0 cap) dT0 ⋆ WithDom (FmpqPolySlotCap t1 cap) dT1 ⋆
              WithDom (FmpqPolySlotCap t2 cap) dT2 ⋆ Rbg) mf)
    (fun _ _ mf hmf => by
      obtain ⟨hstT, hret⟩ := hFail mf hmf; exact wp_ret_store_off hstT hret)
    (fun Jf2 hJf2 => ?_)
  refine ca_xgcd_set_step hSet (P := R1) (alD := cap) (alS := cap) hwf4 harT hR1le
    (fperm% hm4) (fun m5 hm5 => ?_) (fun m5 hm5 => by
      have h1 := ca_at3_slot (fperm% hm5 :
        (WithDom (FmpqPolyAtCap st4 r1 R1 cap) dR1 ⋆ WithDom (FmpqPolyAtCap st4 r2 R2 cap) dR2 ⋆
                  WithDom (FmpqPolyAtCap st4 s1 S1 cap) dS1 ⋆ _) m5)
      have h2 := ca_at3_slot (fperm% h1 :
        (WithDom (FmpqPolyAtCap st4 s2 S2 cap) dS2 ⋆ WithDom (FmpqPolyAtCap st4 t1 T1 cap) dT1 ⋆
                  WithDom (FmpqPolyAtCap st4 t2 T2 cap) dT2 ⋆ _) m5)
      exact hJf2 () m5 (fperm% h2))
  have hm5' := qp_xgcd_atCap_to_slot
    (fperm% hm5 : (WithDom (FmpqPolyAtCap st4 r1 R1 cap) dR1 ⋆ _) m5)
  refine ca_xgcd_set_step hSet (P := R2) (alD := cap) (alS := cap) hwf4 harT hR2le
    (fperm% hm5') (fun m6 hm6 => ?_) (fun m6 hm6 => by
      have h1 := ca_at3_slot (fperm% hm6 :
        (WithDom (FmpqPolyAtCap st4 r0 R1 cap) dR0 ⋆ WithDom (FmpqPolyAtCap st4 r2 R2 cap) dR2 ⋆
                  WithDom (FmpqPolyAtCap st4 s1 S1 cap) dS1 ⋆ _) m6)
      have h2 := ca_at3_slot (fperm% h1 :
        (WithDom (FmpqPolyAtCap st4 s2 S2 cap) dS2 ⋆ WithDom (FmpqPolyAtCap st4 t1 T1 cap) dT1 ⋆
                  WithDom (FmpqPolyAtCap st4 t2 T2 cap) dT2 ⋆ _) m6)
      exact hJf2 () m6 (fperm% h2))
  have hm6' := qp_xgcd_atCap_to_slot
    (fperm% hm6 : (WithDom (FmpqPolyAtCap st4 r2 R2 cap) dR2 ⋆ _) m6)
  refine ca_xgcd_set_step hSet (P := S1) (alD := cap) (alS := cap) hwf4 harT hS1le
    (fperm% hm6') (fun m7 hm7 => ?_) (fun m7 hm7 => by
      have h1 := ca_at3_slot (fperm% hm7 :
        (WithDom (FmpqPolyAtCap st4 r0 R1 cap) dR0 ⋆ WithDom (FmpqPolyAtCap st4 r1 R2 cap) dR1 ⋆
                  WithDom (FmpqPolyAtCap st4 s1 S1 cap) dS1 ⋆ _) m7)
      have h2 := ca_at3_slot (fperm% h1 :
        (WithDom (FmpqPolyAtCap st4 s2 S2 cap) dS2 ⋆ WithDom (FmpqPolyAtCap st4 t1 T1 cap) dT1 ⋆
                  WithDom (FmpqPolyAtCap st4 t2 T2 cap) dT2 ⋆ _) m7)
      exact hJf2 () m7 (fperm% h2))
  have hm7' := qp_xgcd_atCap_to_slot
    (fperm% hm7 : (WithDom (FmpqPolyAtCap st4 s1 S1 cap) dS1 ⋆ _) m7)
  refine ca_xgcd_set_step hSet (P := S2) (alD := cap) (alS := cap) hwf4 harT hS2le
    (fperm% hm7') (fun m8 hm8 => ?_) (fun m8 hm8 => by
      have h1 := ca_at3_slot (fperm% hm8 :
        (WithDom (FmpqPolyAtCap st4 r0 R1 cap) dR0 ⋆ WithDom (FmpqPolyAtCap st4 r1 R2 cap) dR1 ⋆
                  WithDom (FmpqPolyAtCap st4 s0 S1 cap) dS0 ⋆ _) m8)
      have h2 := ca_at3_slot (fperm% h1 :
        (WithDom (FmpqPolyAtCap st4 s2 S2 cap) dS2 ⋆ WithDom (FmpqPolyAtCap st4 t1 T1 cap) dT1 ⋆
                  WithDom (FmpqPolyAtCap st4 t2 T2 cap) dT2 ⋆ _) m8)
      exact hJf2 () m8 (fperm% h2))
  have hm8' := qp_xgcd_atCap_to_slot
    (fperm% hm8 : (WithDom (FmpqPolyAtCap st4 s2 S2 cap) dS2 ⋆ _) m8)
  refine ca_xgcd_set_step hSet (P := T1) (alD := cap) (alS := cap) hwf4 harT hT1le
    (fperm% hm8') (fun m9 hm9 => ?_) (fun m9 hm9 => by
      have h1 := ca_at3_slot (fperm% hm9 :
        (WithDom (FmpqPolyAtCap st4 r0 R1 cap) dR0 ⋆ WithDom (FmpqPolyAtCap st4 r1 R2 cap) dR1 ⋆
                  WithDom (FmpqPolyAtCap st4 s0 S1 cap) dS0 ⋆ _) m9)
      have h2 := ca_at3_slot (fperm% h1 :
        (WithDom (FmpqPolyAtCap st4 s1 S2 cap) dS1 ⋆ WithDom (FmpqPolyAtCap st4 t1 T1 cap) dT1 ⋆
                  WithDom (FmpqPolyAtCap st4 t2 T2 cap) dT2 ⋆ _) m9)
      exact hJf2 () m9 (fperm% h2))
  have hm9' := qp_xgcd_atCap_to_slot
    (fperm% hm9 : (WithDom (FmpqPolyAtCap st4 t1 T1 cap) dT1 ⋆ _) m9)
  refine ca_xgcd_set_step hSet (P := T2) (alD := cap) (alS := cap) hwf4 harT hT2le
    (fperm% hm9') (fun m10 hm10 => ?_) (fun m10 hm10 => by
      have h1 := ca_at3_slot (fperm% hm10 :
        (WithDom (FmpqPolyAtCap st4 r0 R1 cap) dR0 ⋆ WithDom (FmpqPolyAtCap st4 r1 R2 cap) dR1 ⋆
                  WithDom (FmpqPolyAtCap st4 s0 S1 cap) dS0 ⋆ _) m10)
      have h2 := ca_at3_slot (fperm% h1 :
        (WithDom (FmpqPolyAtCap st4 s1 S2 cap) dS1 ⋆ WithDom (FmpqPolyAtCap st4 t0 T1 cap) dT0 ⋆
                  WithDom (FmpqPolyAtCap st4 t2 T2 cap) dT2 ⋆ _) m10)
      exact hJf2 () m10 (fperm% h2))
  have hm10' := qp_xgcd_atCap_to_slot
    (fperm% hm10 : (WithDom (FmpqPolyAtCap st4 t2 T2 cap) dT2 ⋆ _) m10)
  obtain ⟨hstL, hm11⟩ := store_cell64 (BitVec.ofNat 64 arT.top)
    (by unfold FlintArenaAt at hm10'; fperm hm10' :
      (cell64 (arena + 8#64) (BitVec.ofNat 64 arT.top) ⋆ _) m10)
  have hm11' : (FlintArenaAt arena arT ⋆ WithDom (FmpqPolyAtCap st4 r0 R1 cap) dR0 ⋆
                WithDom (FmpqPolyAtCap st4 r1 R2 cap) dR1 ⋆
      WithDom (FmpqPolySlotCap r2 cap) dR2 ⋆ WithDom (FmpqPolyAtCap st4 s0 S1 cap) dS0 ⋆
               WithDom (FmpqPolyAtCap st4 s1 S2 cap) dS1 ⋆ WithDom (FmpqPolySlotCap s2 cap) dS2 ⋆
      WithDom (FmpqPolyAtCap st4 t0 T1 cap) dT0 ⋆ WithDom (FmpqPolyAtCap st4 t1 T2 cap) dT1 ⋆
               WithDom (FmpqPolySlotCap t2 cap) dT2 ⋆ Rbg)
      (storeMem m10 i64 (arena + 8#64) (BitVec.ofNat 64 arT.top)) := by
    unfold FlintArenaAt; fperm hm11
  exact wp_store_off hstL (by fsteps_straight; exact hNext _ hm11')

private noncomputable def caXgcdLoopExpr (ctx pool arena savedTop loopTop g s
    r0 r1 r2 s0 s1 s2 t0 t1 t2 q tmp : Val i64) : Expr Val Cont [i64] :=
  Expr.group (sig := [[]]) (fun Js => Blocks.cons (fun _ =>
    caLdOff r1 16 fun len1 =>
    caCmp CmpOp.ugt (Arg.var len1) (Arg.imm 0) fun pg =>
    Expr.jnz (Arg.var pg)
      (caCallZ [i64, i64, i64, i64, i64] "fmpq_poly_divrem"
        (Arg.var ctx, Arg.var q, Arg.var r2, Arg.var r0, Arg.var r1, ())
        (caAbort arena savedTop)
        (Expr.group (sig := [[]]) (fun _ => Blocks.cons (fun _ => caAbort arena savedTop)
          Blocks.nil) fun Jf1 =>
         let jf := Expr.jump Jf1.fst ()
         caCallZ [i64, i64, i64, i64] "fmpq_poly_mul"
           (Arg.var ctx, Arg.var tmp, Arg.var q, Arg.var s1, ()) jf
           (caCallZ [i64, i64, i64, i64] "fmpq_poly_sub"
             (Arg.var ctx, Arg.var s2, Arg.var s0, Arg.var tmp, ()) jf
             (caCallZ [i64, i64, i64, i64] "fmpq_poly_mul"
               (Arg.var ctx, Arg.var tmp, Arg.var q, Arg.var t1, ()) jf
               (caCallZ [i64, i64, i64, i64] "fmpq_poly_sub"
                 (Arg.var ctx, Arg.var t2, Arg.var t0, Arg.var tmp, ()) jf
                 (caXgcdShiftExpr arena savedTop loopTop r0 r1 r2 s0 s1 s2 t0 t1 t2 Js.fst))))))
      (caXgcdPostExpr pool arena savedTop g s r0 s0 t0)) Blocks.nil)
    fun Js => Expr.jump Js.fst ()

private theorem ca_divrem_r_lt {R0 R1 Qp R2 : FmpqPoly} (hR1n : qPolyIsNormal R1)
    (hR1pos : 0 < R1.length) (hdiv : qPolyDivremSpec Qp R2 R0 R1) : R2.length < R1.length := by
  rcases hdiv.2.2.2.1 with rfl | h
  · exact hR1pos
  · rwa [← hR1n] at h

private theorem ca_divrem_q_fit {a b cap : Nat} (hb : 0 < b) (ha : a ≤ cap) :
    (if a < b then 0 else a - b + 1) ≤ cap := by
  by_cases h : a < b
  · simp only [h, ↓reduceIte]; exact Nat.zero_le _
  · simp only [h, ↓reduceIte]
    have hle : b ≤ a := Nat.le_of_not_lt h
    exact Nat.le_trans (Nat.add_le_add_left hb (a - b))
      (by rw [Nat.sub_add_cancel hle]; exact ha)

private theorem ca_rem_fit {a b c : Nat} (hb : b ≤ c) :
    (if a < b then a else b - 1) ≤ c := by
  by_cases h : a < b
  · simp only [h, ↓reduceIte]; exact Nat.le_trans (Nat.le_of_lt h) hb
  · simp only [h, ↓reduceIte]; exact Nat.le_trans (Nat.sub_le b 1) hb

private theorem ca_mul_fit {P Qp : FmpqPoly} {cap : Nat}
    (hPn : qPolyIsNormal P) (hQn : qPolyIsNormal Qp)
    (hlen : (qPolyMul P Qp).length ≤ cap) :
    (if P = [] ∨ Qp = [] then 0 else P.length + Qp.length - 1) ≤ cap := by
  by_cases h0 : P = [] ∨ Qp = []
  · simp only [h0, ↓reduceIte]; exact Nat.zero_le _
  · simp only [h0, ↓reduceIte]
    rw [← qPolyMul_length_eq hPn hQn (fun h => h0 (Or.inl h)) (fun h => h0 (Or.inr h))]
    exact hlen

private theorem ca_sub_fit {a b c : Nat} (ha : a ≤ c) (hb : b ≤ c) :
    max a b ≤ c := Nat.max_le.mpr ⟨ha, hb⟩

private theorem ca_len_of_or_sum_le {P R : FmpqPoly} {n : Nat}
    (h : P = [] ∨ P.length + R.length ≤ n) : P.length ≤ n := by
  rcases h with rfl | hle
  · exact Nat.zero_le _
  · exact Nat.le_trans (Nat.le_add_right _ _) hle

private theorem ca_xgcd_mul_sub_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    (hMul : Γ.Has "fmpq_poly_mul" fmpqPolyMulCapSpec)
    (hSub : Γ.Has "fmpq_poly_sub" fmpqPolySubCapSpec)
    {ctx pool arena tmp q x0 x1 x2 : Val i64} {kOk kFail : Expr Val Cont [i64]}
    {st0 : PoolState} {arT : ArenaState} {Qp X0 X1 : FmpqPoly} {cap : Nat}
    {dTmp dQ dX0 dX1 dX2 : BitVec 64 → Prop} {Bg : Mem 64 → Prop} {m0 : Mem 64}
    (hwf0 : st0.Wf) (harT : arT.Wf) (hQn : qPolyIsNormal Qp) (hX1n : qPolyIsNormal X1)
    (hX0le : X0.length ≤ cap) (hMulLe : (qPolyMul Qp X1).length ≤ cap)
    (hm0 : (FlintPolyCtxPtrs ctx pool arena st0 arT ⋆ WithDom (FmpqPolySlotCap tmp cap) dTmp ⋆
      WithDom (FmpqPolyAtCap st0 q Qp cap) dQ ⋆ WithDom (FmpqPolyAtCap st0 x0 X0 cap) dX0 ⋆
      WithDom (FmpqPolyAtCap st0 x1 X1 cap) dX1 ⋆ WithDom (FmpqPolySlotCap x2 cap) dX2 ⋆ Bg) m0)
    (hOk : ∀ st2 m2, st2.Wf → st0.Extends st2 →
      (FlintPolyCtxPtrs ctx pool arena st2 arT ⋆ WithDom (FmpqPolySlotCap tmp cap) dTmp ⋆
       WithDom (FmpqPolyAtCap st2 q Qp cap) dQ ⋆ WithDom (FmpqPolyAtCap st2 x0 X0 cap) dX0 ⋆
       WithDom (FmpqPolyAtCap st2 x1 X1 cap) dX1 ⋆
       WithDom (FmpqPolyAtCap st2 x2 (qPolySub X0 (qPolyMul Qp X1)) cap) dX2 ⋆ Bg) m2 →
      wp Γ Q X kOk m2)
    (hFail : ∀ stF mF, stF.Wf → st0.Extends stF →
      (FlintPolyCtxPtrs ctx pool arena stF arT ⋆ WithDom (FmpqPolySlotCap tmp cap) dTmp ⋆
       WithDom (FmpqPolySlotCap q cap) dQ ⋆ WithDom (FmpqPolySlotCap x0 cap) dX0 ⋆
       WithDom (FmpqPolySlotCap x1 cap) dX1 ⋆ WithDom (FmpqPolySlotCap x2 cap) dX2 ⋆ Bg) mF →
      wp Γ Q X kFail mF) :
    wp Γ Q X (caCallZ [i64, i64, i64, i64] "fmpq_poly_mul"
      (Arg.var ctx, Arg.var tmp, Arg.var q, Arg.var x1, ()) kFail
      (caCallZ [i64, i64, i64, i64] "fmpq_poly_sub"
        (Arg.var ctx, Arg.var x2, Arg.var x0, Arg.var tmp, ()) kFail kOk)) m0 := by
  dsimp only [caCallZ, caCmp]
  refine wp_call_spec hMul ?_; dsimp only [vals, Arg.val]
  refine ⟨pool, arena, st0, arT, Qp, X1, cap, cap, cap, dTmp, dQ, dX1, _, hwf0, harT,
    fperm% hm0, ?_⟩
  dsimp only; intro _ st1 ar1 al1 dTmp' m1 _ hwf1 hExt01 _ _ _ hNoR1
  obtain ⟨h1, h2, h3⟩ := hNoR1 (ca_mul_fit hQn hX1n hMulLe); rw [h1, h2, h3]
  constructor
  · intro hrc1 hm1; subst hrc1; fsteps_straight; refine ca_wp_jnz_f rfl ?_
    have hm1X0 := qp_xgcd_atCap_mono hExt01
      (fperm% hm1 : (WithDom (FmpqPolyAtCap st0 x0 X0 cap) dX0 ⋆ _) m1)
    refine wp_call_spec hSub ?_; dsimp only [vals, Arg.val]
    refine ⟨pool, arena, st1, arT, X0, qPolyMul Qp X1, cap, cap, cap, dX2, dX0, dTmp, _,
      hwf1, harT, fperm% hm1X0, ?_⟩
    dsimp only; intro _ st2 ar2 al2 dX2' m2 _ hwf2 hExt12 _ _ _ hNoR2
    have hExt02 := PoolState.Extends.trans hExt01 hExt12
    obtain ⟨h1, h2, h3⟩ := hNoR2 (ca_sub_fit hX0le hMulLe); rw [h1, h2, h3]
    constructor
    · intro hrc2 hm2; subst hrc2; fsteps_straight; refine ca_wp_jnz_f rfl ?_
      have hm2Q := qp_xgcd_atCap_mono hExt12
        (fperm% hm2 : (WithDom (FmpqPolyAtCap st1 q Qp cap) dQ ⋆ _) m2)
      have hm2X1 := qp_xgcd_atCap_mono hExt12
        (fperm% hm2Q : (WithDom (FmpqPolyAtCap st1 x1 X1 cap) dX1 ⋆ _) m2)
      have hm2Tmp := qp_xgcd_atCap_to_slot
        (fperm% hm2X1 : (WithDom (FmpqPolyAtCap st2 tmp (qPolyMul Qp X1) cap) dTmp ⋆ _) m2)
      exact hOk st2 m2 hwf2 hExt02 (fperm% hm2Tmp)
    · intro hrc2 hm2; subst hrc2; fsteps_straight; refine ca_wp_jnz_t rfl ?_
      have h1 := ca_at3_slot (fperm% hm2 :
        (WithDom (FmpqPolyAtCap st1 q Qp cap) dQ ⋆ WithDom (FmpqPolyAtCap st2 x0 X0 cap) dX0 ⋆
         WithDom (FmpqPolyAtCap st1 x1 X1 cap) dX1 ⋆ _) m2)
      have h2 := qp_xgcd_atCap_to_slot
        (fperm% h1 : (WithDom (FmpqPolyAtCap st2 tmp (qPolyMul Qp X1) cap) dTmp ⋆ _) m2)
      exact hFail st2 m2 hwf2 hExt02 (fperm% h2)
  · intro hrc1 hm1; subst hrc1; fsteps_straight; refine ca_wp_jnz_t rfl ?_
    have h1 := ca_at3_slot (fperm% hm1 :
      (WithDom (FmpqPolyAtCap st1 q Qp cap) dQ ⋆ WithDom (FmpqPolyAtCap st0 x0 X0 cap) dX0 ⋆
       WithDom (FmpqPolyAtCap st1 x1 X1 cap) dX1 ⋆ _) m1)
    exact hFail st1 m1 hwf1 hExt01 (fperm% h1)

private theorem ca_xgcd_loop_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    (hDivrem : Γ.Has "fmpq_poly_divrem" fmpqPolyDivremCapSpec)
    (hMul : Γ.Has "fmpq_poly_mul" fmpqPolyMulCapSpec)
    (hSub : Γ.Has "fmpq_poly_sub" fmpqPolySubCapSpec)
    (hSet : Γ.Has "fmpq_poly_set" fmpqPolySetSpec)
    (hCan : Γ.Has "fmpq_poly_canonicalise" fmpqPolyCanonicaliseCapSpec)
    (hScale : Γ.Has "fmpq_poly_scale_frac" fmpqPolyScaleFracSpec)
    {ctx pool arena g s r0 r1 r2 s0 s1 s2 t0 t1 t2 q tmp : Val i64}
    {st : PoolState} {ar arT : ArenaState} {A B : FmpqPoly} {allocG allocS cap : Nat}
    {dG dS dR0 dR1 dR2 dS0 dS1 dS2 dT0 dT1 dT2 dQ dTmp : BitVec 64 → Prop}
    {R : Mem 64 → Prop} {mR m0 : Mem 64}
    (hgNe : g ≠ 0#64) (hsNe : s ≠ 0#64) (hqNe : q ≠ 0#64) (hr2Ne : r2 ≠ 0#64)
    (hRmR : R mR) (hwf : st.Wf) (harT : arT.Wf) (hExtFT : ar.clearRetired.Extends arT)
    (hA : qPolyIsNormal A) (hB : qPolyIsNormal B) (hAne : A ≠ []) (hBne : B ≠ [])
    (hcap : cap = A.length + B.length + 2)
    (hFitG : min A.length B.length ≤ allocG) (hFitS : B.length + 1 ≤ allocS)
    (hcov : ∀ k, ((dR0 k ∨ dS0 k ∨ dT0 k ∨
        (dR1 k ∨ dR2 k ∨ dS1 k ∨ dS2 k ∨ dT1 k ∨ dT2 k ∨ dQ k ∨ dTmp k)) ∨ arT.retired k) ↔
      inRange (ar.bufPtr + BitVec.ofNat 64 ar.top) (arT.top - ar.top) k)
    (hm0 : (FlintPolyCtxPtrs ctx pool arena st arT ⋆ MemDom ar.retired ⋆
      WithDom (FmpqPolySlotCap g allocG) dG ⋆ WithDom (FmpqPolySlotCap s allocS) dS ⋆
               WithDom (FmpqPolyAtCap st r0 A cap) dR0 ⋆ WithDom (FmpqPolyAtCap st r1 B cap) dR1 ⋆
      WithDom (FmpqPolySlotCap r2 cap) dR2 ⋆ WithDom (FmpqPolyAtCap st s0 qPolyOne cap) dS0 ⋆
               WithDom (FmpqPolyAtCap st s1 [] cap) dS1 ⋆ WithDom (FmpqPolySlotCap s2 cap) dS2 ⋆
      WithDom (FmpqPolyAtCap st t0 [] cap) dT0 ⋆ WithDom (FmpqPolyAtCap st t1 qPolyOne cap) dT1 ⋆
               WithDom (FmpqPolySlotCap t2 cap) dT2 ⋆
      WithDom (FmpqPolySlotCap q cap) dQ ⋆ WithDom (FmpqPolySlotCap tmp cap) dTmp ⋆ Eq mR) m0)
    (hDone : ∀ (rc : BitVec 64) (st' : PoolState) (m' : Mem 64),
      (rc = 0#64 ∨ rc = 1#64) → st'.Wf → st.Extends st' →
      (rc = 1#64 → ∀ G S T : FmpqPoly, qPolyXgcdSpec G S T A B →
        (CaPolyCtxPtrs ctx pool arena st' ar ⋆ WithDom (FmpqPolyAtCap st' g G allocG) dG ⋆
         WithDom (FmpqPolyAtCap st' s S allocS) dS ⋆ R) m' → Q (1#64, ()) m') ∧
      (rc = 0#64 →
        (CaPolyCtxPtrs ctx pool arena st' ar ⋆ WithDom (FmpqPolySlotCap g allocG) dG ⋆
         WithDom (FmpqPolySlotCap s allocS) dS ⋆ R) m' → Q (0#64, ()) m')) :
    wp Γ Q X (caXgcdLoopExpr ctx pool arena (BitVec.ofNat 64 ar.top) (BitVec.ofNat 64 arT.top)
      g s r0 r1 r2 s0 s1 s2 t0 t1 t2 q tmp) m0 := by
  let dRest : BitVec 64 → Prop := fun k =>
    dR1 k ∨ dR2 k ∨ dS1 k ∨ dS2 k ∨ dT1 k ∨ dT2 k ∨ dQ k ∨ dTmp k
  let StaticBg : Mem 64 → Prop :=
    MemDom ar.retired ⋆ WithDom (FmpqPolySlotCap g allocG) dG ⋆
    WithDom (FmpqPolySlotCap s allocS) dS ⋆ Eq mR
  have hPackRest : ∀ {R' : Mem 64 → Prop} {m' : Mem 64},
      (WithDom (FmpqPolySlotCap r1 cap) dR1 ⋆ WithDom (FmpqPolySlotCap r2 cap) dR2 ⋆
                WithDom (FmpqPolySlotCap s1 cap) dS1 ⋆ WithDom (FmpqPolySlotCap s2 cap) dS2 ⋆
       WithDom (FmpqPolySlotCap t1 cap) dT1 ⋆ WithDom (FmpqPolySlotCap t2 cap) dT2 ⋆
                WithDom (FmpqPolySlotCap q cap) dQ ⋆ WithDom (FmpqPolySlotCap tmp cap) dTmp ⋆
                R') m' →
      (MemDom dRest ⋆ R') m' := by
    intro R' m' hm'
    have h1 := ca_slots4_memDom (fperm% hm' :
      (WithDom (FmpqPolySlotCap r1 cap) dR1 ⋆ WithDom (FmpqPolySlotCap r2 cap) dR2 ⋆
                WithDom (FmpqPolySlotCap s1 cap) dS1 ⋆ WithDom (FmpqPolySlotCap s2 cap) dS2 ⋆ _) m')
    have h2 := ca_slots4_memDom (fperm% h1 :
      (WithDom (FmpqPolySlotCap t1 cap) dT1 ⋆ WithDom (FmpqPolySlotCap t2 cap) dT2 ⋆
                WithDom (FmpqPolySlotCap q cap) dQ ⋆ WithDom (FmpqPolySlotCap tmp cap) dTmp ⋆ _) m')
    have hm1 := memDom_merge (fperm% h2 : (MemDom (fun k => dR1 k ∨ dR2 k ∨ dS1 k ∨ dS2 k) ⋆
       MemDom (fun k => dT1 k ∨ dT2 k ∨ dQ k ∨ dTmp k) ⋆ _) m')
    have hEq : (fun k => (dR1 k ∨ dR2 k ∨ dS1 k ∨ dS2 k) ∨ dT1 k ∨ dT2 k ∨ dQ k ∨ dTmp k) = dRest :=
      funext fun k => propext (ca_or8_assoc _ _ _ _ _ _ _ _)
    rw [hEq] at hm1; fperm hm1
  let AllSlot (stF : PoolState) : Mem 64 → Prop :=
    FlintPolyCtxPtrs ctx pool arena stF arT ⋆ StaticBg ⋆
    WithDom (FmpqPolySlotCap r0 cap) dR0 ⋆ WithDom (FmpqPolySlotCap r1 cap) dR1 ⋆
    WithDom (FmpqPolySlotCap r2 cap) dR2 ⋆ WithDom (FmpqPolySlotCap s0 cap) dS0 ⋆
    WithDom (FmpqPolySlotCap s1 cap) dS1 ⋆ WithDom (FmpqPolySlotCap s2 cap) dS2 ⋆
    WithDom (FmpqPolySlotCap t0 cap) dT0 ⋆ WithDom (FmpqPolySlotCap t1 cap) dT1 ⋆
    WithDom (FmpqPolySlotCap t2 cap) dT2 ⋆ WithDom (FmpqPolySlotCap q cap) dQ ⋆
    WithDom (FmpqPolySlotCap tmp cap) dTmp
  have hFail11 : ∀ {stF : PoolState} {mF : Mem 64}, stF.Wf → st.Extends stF → AllSlot stF mF →
      storeOk mF i64 (arena + 8#64) ∧
      Q (0#64, ()) (storeMem mF i64 (arena + 8#64) (BitVec.ofNat 64 ar.top)) := by
    intro stF mF hwfF hExtF hmF
    dsimp only [AllSlot, StaticBg] at hmF
    have hR := hPackRest (m' := mF) (fperm% hmF)
    have hU := qp_ctxPtrs_unpack (fperm% hR : (FlintPolyCtxPtrs ctx pool arena stF arT ⋆
      _) mF)
    have h0 := ca_slots2_memDom (fperm% hU : (WithDom (FmpqPolySlotCap s0 cap) dS0 ⋆
      WithDom (FmpqPolySlotCap t0 cap) dT0 ⋆ _) mF)
    have h1 := withDom_toMemDom (fperm% h0 : (WithDom (FmpqPolySlotCap r0 cap) dR0 ⋆
      _) mF)
    have m1 := memDom_merge (fperm% h1 : (MemDom (fun k => dS0 k ∨ dT0 k) ⋆ MemDom dRest ⋆ _) mF)
    have m2 := memDom_merge (fperm% m1 :
      (MemDom dR0 ⋆ MemDom (fun k => (dS0 k ∨ dT0 k) ∨ dRest k) ⋆ _) mF)
    have hEq : (fun k => dR0 k ∨ (dS0 k ∨ dT0 k) ∨ dRest k) =
        (fun k => dR0 k ∨ dS0 k ∨ dT0 k ∨ dRest k) :=
      funext fun k => propext (ca_or4_assoc (dR0 k) (dS0 k) (dT0 k) (dRest k))
    rw [hEq] at m2
    obtain ⟨hstT, hmRel⟩ := arena_release_frame (ar0 := ar) (arF := arT)
      (dDead := fun k => dR0 k ∨ dS0 k ∨ dT0 k ∨ dRest k) (m := mF) harT
      hExtFT.1 hExtFT.2.1 hExtFT.2.2.1 hcov (fperm% m2)
    have hC : (CaPolyCtxPtrs ctx pool arena stF ar ⋆ WithDom (FmpqPolySlotCap g allocG) dG ⋆
        WithDom (FmpqPolySlotCap s allocS) dS ⋆
                 Eq mR) (storeMem mF i64 (arena + 8#64) (BitVec.ofNat 64 ar.top)) := by
      unfold CaPolyCtxPtrs; fperm hmRel
    exact ⟨hstT, (hDone 0#64 stF _ (Or.inl rfl) hwfF hExtF).2 rfl
      (fperm% (qp_eq_to_R hRmR (fperm% hC : (_ ⋆ Eq mR) _)))⟩
  have hAleCap : A.length ≤ cap := by
    rw [hcap]; exact Nat.le_trans (Nat.le_add_right _ B.length) (Nat.le_add_right _ 2)
  have hBleCap : B.length ≤ cap := by
    rw [hcap]; exact Nat.le_trans (Nat.le_add_left B.length A.length) (Nat.le_add_right _ 2)
  have hA1leCap : A.length + 1 ≤ cap := by
    rw [hcap]
    exact Nat.add_le_add (Nat.le_add_right _ B.length) (by decide)
  have hB1leCap : B.length + 1 ≤ cap := by
    rw [hcap]
    exact Nat.add_le_add (Nat.le_add_left B.length A.length) (by decide)
  dsimp only [caXgcdLoopExpr, caOp2, caCmp, caOff, caAbort, caLdOff, caCallZ]
  refine wp_loop_group (ts := []) (Inv := fun mu _ ml =>
    ∃ (stL : PoolState) (R0 R1 S0 S1 T0 T1 : FmpqPoly),
      stL.Wf ∧ st.Extends stL ∧ R1.length = mu ∧ qPolyIsNormal R0 ∧ qPolyIsNormal R1 ∧ R0 ≠ [] ∧
      qPolyIsNormal S0 ∧ qPolyIsNormal S1 ∧ qPolyIsNormal T0 ∧ qPolyIsNormal T1 ∧
      R0.length ≤ cap ∧ R1.length ≤ cap ∧
      (S0 = [] ∨ S0.length + R1.length ≤ B.length + 1) ∧
      (S1 = [] ∨ S1.length + R0.length ≤ B.length + 1) ∧
      (T0 = [] ∨ T0.length + R1.length ≤ A.length + 1) ∧
      (T1 = [] ∨ T1.length + R0.length ≤ A.length + 1) ∧
      qPolyAdd (qPolyMul S0 A) (qPolyMul T0 B) = R0 ∧
      qPolyAdd (qPolyMul S1 A) (qPolyMul T1 B) = R1 ∧
      (∀ d, (qPolyDivides d A ∧ qPolyDivides d B) ↔ (qPolyDivides d R0 ∧ qPolyDivides d R1)) ∧
      (FlintPolyCtxPtrs ctx pool arena stL arT ⋆ StaticBg ⋆
       WithDom (FmpqPolyAtCap stL r0 R0 cap) dR0 ⋆ WithDom (FmpqPolyAtCap stL r1 R1 cap) dR1 ⋆
       WithDom (FmpqPolySlotCap r2 cap) dR2 ⋆ WithDom (FmpqPolyAtCap stL s0 S0 cap) dS0 ⋆
       WithDom (FmpqPolyAtCap stL s1 S1 cap) dS1 ⋆ WithDom (FmpqPolySlotCap s2 cap) dS2 ⋆
       WithDom (FmpqPolyAtCap stL t0 T0 cap) dT0 ⋆ WithDom (FmpqPolyAtCap stL t1 T1 cap) dT1 ⋆
       WithDom (FmpqPolySlotCap t2 cap) dT2 ⋆ WithDom (FmpqPolySlotCap q cap) dQ ⋆
       WithDom (FmpqPolySlotCap tmp cap) dTmp) ml) ?_ ?_
  · intro _J mu _ ml ih hInv
    rcases hInv with ⟨stL, R0, R1, S0, S1, T0, T1, hwfL, hExt0L, hmu, hR0n, hR1n, hR0ne,
      hS0n, hS1n, hT0n, hT1n, hR0le, hR1le, hS0d, hS1d, hT0d, hT1d, hbez0, hbez1, hcdL, hml⟩
    obtain ⟨cs1, _, _, _, hs1, tail1, _, _, _, _, _, hPl1, hlen1, hal1, hlt1, _, _, _, hflat1⟩ :=
      fmpqPolyAtCap_withDom_unpack
        (fperm% hml : (WithDom (FmpqPolyAtCap stL r1 R1 cap) dR1 ⋆ _) ml)
    have hcs1Le : cs1.length ≤ cap := hlen1 ▸ hal1 ▸ Nat.le_add_right hs1.length tail1.length
    have hl1Nat : (BitVec.ofNat 64 cs1.length).toNat = R1.length := by
      rw [fk_ofNat_le58 hcs1Le hlt1, hPl1]
    have hld1 : loadVal ml i64 (r1 + 16#64) = some (BitVec.ofNat 64 cs1.length) :=
      loadVal_cell64 (fperm% hflat1)
    fsteps_straight; refine wp_ld hld1 ?_; fsteps_straight
    fbranch hr1Pos hr1Zero
    · have hR1pos : 0 < R1.length := by rw [← hl1Nat]; exact hr1Pos
      have hR1ne : R1 ≠ [] := fun h => by rw [h] at hR1pos; simp at hR1pos
      refine wp_call_spec hDivrem ?_; dsimp only [vals, Arg.val]
      refine ⟨pool, arena, stL, arT, R0, R1, cap, cap, cap, cap, dQ, dR2, dR0, dR1, _, hwfL, harT,
        by rw [qp_xgcd_optSlot_some hqNe, qp_xgcd_optSlot_some hr2Ne]; fperm hml, ?_⟩
      dsimp only; intro _ stD arD alQ alR2 dQ' dR2' mD _ hwfD hExtLD _ _ _ hNoRD
      have hExt0D := PoolState.Extends.trans hExt0L hExtLD
      obtain ⟨h1, h2, h3, h4, h5⟩ :=
        hNoRD (Or.inr (ca_divrem_q_fit hR1pos hR0le)) (Or.inr (ca_rem_fit hR1le))
      rw [h1, h2, h3, h4, h5]
      constructor
      · intro hrcD Qp R2 hdiv hmD; subst hrcD; fsteps_straight; refine ca_wp_jnz_f rfl ?_
        rw [qp_xgcd_optAt_some hqNe, qp_xgcd_optAt_some hr2Ne] at hmD
        obtain ⟨hbez2, hcd2, hS1N, hS2N, hT1N, hT2N, hqs1Le, hqt1Le⟩ :=
          qPolyXgcd_step hA hB hAne hBne hR0n hR1n hR1ne hS0n hS1n hT0n hT1n
            hdiv hbez0 hbez1 hcdL hS0d hS1d hT0d hT1d
        have hR2lt : R2.length < R1.length := ca_divrem_r_lt hR1n hR1pos hdiv
        have hR2le : R2.length ≤ cap := Nat.le_trans (Nat.le_of_lt hR2lt) hR1le
        have hS0le : S0.length ≤ cap := Nat.le_trans (ca_len_of_or_sum_le hS0d) hB1leCap
        have hS1le : S1.length ≤ cap := Nat.le_trans (ca_len_of_or_sum_le hS1d) hB1leCap
        have hT0le : T0.length ≤ cap := Nat.le_trans (ca_len_of_or_sum_le hT0d) hA1leCap
        have hT1le : T1.length ≤ cap := Nat.le_trans (ca_len_of_or_sum_le hT1d) hA1leCap
        have hS2le : (qPolySub S0 (qPolyMul Qp S1)).length ≤ cap :=
          Nat.le_trans (ca_len_of_or_sum_le hS2N) hB1leCap
        have hT2le : (qPolySub T0 (qPolyMul Qp T1)).length ≤ cap :=
          Nat.le_trans (ca_len_of_or_sum_le hT2N) hA1leCap
        have hqs1Cap : (qPolyMul Qp S1).length ≤ cap := Nat.le_trans hqs1Le hB1leCap
        have hqt1Cap : (qPolyMul Qp T1).length ≤ cap := Nat.le_trans hqt1Le hA1leCap
        refine wp_join_state0 (α := Unit)
          (fun _ mf => ∃ stF : PoolState, stF.Wf ∧ st.Extends stF ∧ AllSlot stF mf)
          (fun _ _ mf hmf => by
            rcases hmf with ⟨stF, hwfF, hExtF, hmf⟩
            obtain ⟨hstT, hret⟩ := hFail11 hwfF hExtF hmf; exact wp_ret_store_off hstT hret)
          (fun Jf1 hJf1 => ?_)
        have hmD1 := qp_xgcd_atCap_mono hExtLD
          (fperm% hmD : (WithDom (FmpqPolyAtCap stL s0 S0 cap) dS0 ⋆ _) mD)
        have hmD2 := qp_xgcd_atCap_mono hExtLD
          (fperm% hmD1 : (WithDom (FmpqPolyAtCap stL s1 S1 cap) dS1 ⋆ _) mD)
        have hmD3 := qp_xgcd_atCap_mono hExtLD
          (fperm% hmD2 : (WithDom (FmpqPolyAtCap stL t0 T0 cap) dT0 ⋆ _) mD)
        have hmD4 := qp_xgcd_atCap_mono hExtLD
          (fperm% hmD3 : (WithDom (FmpqPolyAtCap stL t1 T1 cap) dT1 ⋆ _) mD)
        let BgS : Mem 64 → Prop := StaticBg ⋆
          WithDom (FmpqPolyAtCap stD r0 R0 cap) dR0 ⋆ WithDom (FmpqPolyAtCap stD r1 R1 cap) dR1 ⋆
          WithDom (FmpqPolyAtCap stD r2 R2 cap) dR2 ⋆ WithDom (FmpqPolyAtCap stD t0 T0 cap) dT0 ⋆
          WithDom (FmpqPolyAtCap stD t1 T1 cap) dT1 ⋆ WithDom (FmpqPolySlotCap t2 cap) dT2
        refine ca_xgcd_mul_sub_wp hMul hSub (Bg := BgS) hwfD harT hdiv.2.1 hS1n hS0le hqs1Cap
          (by dsimp only [BgS]; fperm hmD4) ?_ (fun stF mF hwfF hExtDF hmF => by
            dsimp only [BgS] at hmF
            have h1 := ca_at3_slot (fperm% hmF :
              (WithDom (FmpqPolyAtCap stD r0 R0 cap) dR0 ⋆
               WithDom (FmpqPolyAtCap stD r1 R1 cap) dR1 ⋆
               WithDom (FmpqPolyAtCap stD r2 R2 cap) dR2 ⋆ _) mF)
            have h2 := ca_at2_slot (fperm% h1 :
              (WithDom (FmpqPolyAtCap stD t0 T0 cap) dT0 ⋆
               WithDom (FmpqPolyAtCap stD t1 T1 cap) dT1 ⋆ _) mF)
            exact hJf1 () mF ⟨stF, hwfF, PoolState.Extends.trans hExt0D hExtDF,
              by dsimp only [AllSlot]; fperm h2⟩)
        intro st2 m2 hwf2 hExtD2 hm2
        have hExt02 := PoolState.Extends.trans hExt0D hExtD2
        dsimp only [BgS] at hm2
        have hm2T0 := qp_xgcd_atCap_mono hExtD2
          (fperm% hm2 : (WithDom (FmpqPolyAtCap stD t0 T0 cap) dT0 ⋆ _) m2)
        have hm2T1 := qp_xgcd_atCap_mono hExtD2
          (fperm% hm2T0 : (WithDom (FmpqPolyAtCap stD t1 T1 cap) dT1 ⋆ _) m2)
        let BgT : Mem 64 → Prop := StaticBg ⋆
          WithDom (FmpqPolyAtCap stD r0 R0 cap) dR0 ⋆ WithDom (FmpqPolyAtCap stD r1 R1 cap) dR1 ⋆
          WithDom (FmpqPolyAtCap stD r2 R2 cap) dR2 ⋆ WithDom (FmpqPolyAtCap st2 s0 S0 cap) dS0 ⋆
          WithDom (FmpqPolyAtCap st2 s1 S1 cap) dS1 ⋆
          WithDom (FmpqPolyAtCap st2 s2 (qPolySub S0 (qPolyMul Qp S1)) cap) dS2
        refine ca_xgcd_mul_sub_wp hMul hSub (Bg := BgT) hwf2 harT hdiv.2.1 hT1n hT0le hqt1Cap
          (by dsimp only [BgT]; fperm hm2T1) ?_ (fun stF mF hwfF hExt2F hmF => by
            dsimp only [BgT] at hmF
            have h1 := ca_at3_slot (fperm% hmF :
              (WithDom (FmpqPolyAtCap stD r0 R0 cap) dR0 ⋆
               WithDom (FmpqPolyAtCap stD r1 R1 cap) dR1 ⋆
               WithDom (FmpqPolyAtCap stD r2 R2 cap) dR2 ⋆ _) mF)
            have h2 := ca_at3_slot (fperm% h1 :
              (WithDom (FmpqPolyAtCap st2 s0 S0 cap) dS0 ⋆
               WithDom (FmpqPolyAtCap st2 s1 S1 cap) dS1 ⋆
               WithDom (FmpqPolyAtCap st2 s2 _ cap) dS2 ⋆ _) mF)
            exact hJf1 () mF ⟨stF, hwfF, PoolState.Extends.trans hExt02 hExt2F,
              by dsimp only [AllSlot]; fperm h2⟩)
        intro st4 m4 hwf4 hExt24 hm4
        have hExt04 := PoolState.Extends.trans hExt02 hExt24
        have hExtD4 := PoolState.Extends.trans hExtD2 hExt24
        dsimp only [BgT] at hm4
        have hm4a := qp_xgcd_atCap_mono hExtD4
          (fperm% hm4 : (WithDom (FmpqPolyAtCap stD r1 R1 cap) dR1 ⋆ _) m4)
        have hm4b := qp_xgcd_atCap_mono hExtD4
          (fperm% hm4a : (WithDom (FmpqPolyAtCap stD r2 R2 cap) dR2 ⋆ _) m4)
        have hm4c := qp_xgcd_atCap_mono hExt24
          (fperm% hm4b : (WithDom (FmpqPolyAtCap st2 s1 S1 cap) dS1 ⋆ _) m4)
        have hm4d := qp_xgcd_atCap_mono hExt24
          (fperm% hm4c :
            (WithDom (FmpqPolyAtCap st2 s2 (qPolySub S0 (qPolyMul Qp S1)) cap) dS2 ⋆ _) m4)
        have hm4s1 := ca_at3_slot (fperm% hm4d :
          (WithDom (FmpqPolyAtCap stD r0 R0 cap) dR0 ⋆
           WithDom (FmpqPolyAtCap st2 s0 S0 cap) dS0 ⋆
           WithDom (FmpqPolyAtCap st4 t0 T0 cap) dT0 ⋆ _) m4)
        have hm4s2 := qp_xgcd_atCap_to_slot
          (fperm% hm4s1 : (WithDom (FmpqPolyAtCap st4 q Qp cap) dQ ⋆ _) m4)
        have hm4U := qp_ctxPtrs_unpack
          (fperm% hm4s2 : (FlintPolyCtxPtrs ctx pool arena st4 arT ⋆ _) m4)
        exact ca_xgcd_shift_wp hSet
          (R1 := R1) (R2 := R2) (S1 := S1) (S2 := qPolySub S0 (qPolyMul Qp S1))
          (T1 := T1) (T2 := qPolySub T0 (qPolyMul Qp T1))
          (dR0 := dR0) (dR1 := dR1) (dR2 := dR2) (dS0 := dS0) (dS1 := dS1) (dS2 := dS2)
          (dT0 := dT0) (dT1 := dT1) (dT2 := dT2) (m4 := m4)
          hwf4 harT hR1le hR2le hS1le hS2le hT1le hT2le (fperm% hm4U)
          (fun m11 hm11 => by
            have hC := qp_ctxPtrs_pack (fperm% hm11 :
              (cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool st4 ⋆
               FlintArenaAt arena arT ⋆ _) m11)
            exact ih R2.length () m11 (hmu ▸ hR2lt)
              ⟨st4, R1, R2, S1, qPolySub S0 (qPolyMul Qp S1), T1,
               qPolySub T0 (qPolyMul Qp T1), hwf4, hExt04, rfl, hR1n, hdiv.2.2.1,
               hR1ne, hS1n, qPolyIsNormal_sub _ _, hT1n, qPolyIsNormal_sub _ _,
               hR1le, hR2le, hS1N, hS2N, hT1N, hT2N, hbez1, hbez2, hcd2,
               fperm% hC⟩)
          (fun mf hmf => by
            have hC := qp_ctxPtrs_pack (fperm% hmf :
              (cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool st4 ⋆
               FlintArenaAt arena arT ⋆ _) mf)
            exact hFail11 hwf4 hExt04 (by dsimp only [AllSlot]; fperm hC))
      · intro hrcD hmD; subst hrcD; fsteps_straight; refine ca_wp_jnz_t rfl ?_
        rw [qp_xgcd_optSlot_some hqNe, qp_xgcd_optSlot_some hr2Ne] at hmD
        have h1 := ca_at3_slot (fperm% hmD :
          (WithDom (FmpqPolyAtCap stD r0 R0 cap) dR0 ⋆ WithDom (FmpqPolyAtCap stD r1 R1 cap) dR1 ⋆
                    WithDom (FmpqPolyAtCap stL s0 S0 cap) dS0 ⋆ _) mD)
        have h2 := ca_at3_slot (fperm% h1 :
          (WithDom (FmpqPolyAtCap stL s1 S1 cap) dS1 ⋆ WithDom (FmpqPolyAtCap stL t0 T0 cap) dT0 ⋆
                    WithDom (FmpqPolyAtCap stL t1 T1 cap) dT1 ⋆ _) mD)
        exact hFail11 (mF := mD) hwfD hExt0D (by dsimp only [AllSlot]; fperm h2)
    · have hR10 : R1 = [] :=
        List.eq_nil_of_length_eq_zero (by rw [← hl1Nat]; exact Nat.le_zero.mp hr1Zero)
      have h3 := ca_at3_slot (fperm% hml :
        (WithDom (FmpqPolyAtCap stL r1 R1 cap) dR1 ⋆ WithDom (FmpqPolyAtCap stL s1 S1 cap) dS1 ⋆
                  WithDom (FmpqPolyAtCap stL t1 T1 cap) dT1 ⋆ _) ml)
      have hR := hPackRest (m' := ml) (fperm% h3)
      have hS0le : S0.length ≤ B.length + 1 := ca_len_of_or_sum_le hS0d
      exact ca_xgcd_post_wp hCan hScale hSet hgNe hsNe hRmR hwfL hExt0L harT hExtFT hcov
        hA hB hAne hBne hR0n hR0ne hS0n hbez0
        (fun d => (hcdL d).trans
          (by rw [hR10]; exact ⟨fun h => h.1, fun h => ⟨h, qPolyDivides_zero d⟩⟩))
        hS0le hFitG hFitS (by dsimp only [StaticBg] at hR; fperm hR) hDone
  · intro Jw hJw; fsteps_straight
    refine hJw B.length () m0 ⟨st, A, B, qPolyOne, [], [], qPolyOne, hwf, PoolState.Extends.refl st,
      rfl, hA, hB, hAne, qPolyIsNormal_one, qPolyIsNormal_nil, qPolyIsNormal_nil, qPolyIsNormal_one,
      hAleCap, hBleCap, Or.inr (Nat.le_of_eq (Nat.add_comm 1 B.length)), Or.inl rfl,
      Or.inl rfl, Or.inr (Nat.le_of_eq (Nat.add_comm 1 A.length)), ?_, ?_, fun _ => Iff.rfl,
      by dsimp only [StaticBg]; fperm hm0⟩
    · apply qPoly_eq_of_normal_evalC (qPolyIsNormal_add _ _) hA; intro z
      rw [evalQPolyComplex_add, evalQPolyComplex_mul, evalQPolyComplex_mul, evalQPolyComplex_one,
        evalQPolyComplex_nil]
      change (CComplex.one.cMul (evalQPolyComplex A z)).cAdd
        (CComplex.zero.cMul (evalQPolyComplex B z)) = evalQPolyComplex A z
      rw [CComplex.one_cMul, CComplex.zero_cMul, CComplex.cAdd_zero]
    · apply qPoly_eq_of_normal_evalC (qPolyIsNormal_add _ _) hB; intro z
      rw [evalQPolyComplex_add, evalQPolyComplex_mul, evalQPolyComplex_mul, evalQPolyComplex_one,
        evalQPolyComplex_nil]
      change (CComplex.zero.cMul (evalQPolyComplex A z)).cAdd
        (CComplex.one.cMul (evalQPolyComplex B z)) = evalQPolyComplex B z
      rw [CComplex.zero_cMul, CComplex.one_cMul, CComplex.zero_cAdd]

private noncomputable def caXgcdInitLoopExpr (ctx pool arena savedTop g s a b
    r0 r1 r2 s0 s1 s2 t0 t1 t2 qP tmpP : Val i64) : Expr Val Cont [i64] :=
  Expr.group (sig := [[]]) (fun _ => Blocks.cons (fun _ => caAbort arena savedTop) Blocks.nil)
    fun Jif =>
  let jf := Expr.jump Jif.fst ()
  caCallZ [i64, i64, i64] "fmpq_poly_set" (Arg.var arena, Arg.var r0, Arg.var a, ()) jf
    (caCallZ [i64, i64, i64] "fmpq_poly_set" (Arg.var arena, Arg.var r1, Arg.var b, ()) jf
      (caCallZ [i64, i64] "fmpq_poly_one" (Arg.var arena, Arg.var s0, ()) jf
        (caCallZ [i64, i64] "fmpq_poly_one" (Arg.var arena, Arg.var t1, ()) jf
          (Expr.call (as := [i64]) (bs := []) "fmpq_poly_zero" (Arg.var s1, ()) fun _ =>
           Expr.call (as := [i64]) (bs := []) "fmpq_poly_zero" (Arg.var t0, ()) fun _ =>
           caLdOff arena 8 fun loopTop =>
           caXgcdLoopExpr ctx pool arena savedTop loopTop g s
             r0 r1 r2 s0 s1 s2 t0 t1 t2 qP tmpP))))

private theorem ca_xgcd_init_loop_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    (hZero : Γ.Has "fmpq_poly_zero" fmpqPolyZeroSpec)
    (hOne : Γ.Has "fmpq_poly_one" fmpqPolyOneSpec)
    (hSet : Γ.Has "fmpq_poly_set" fmpqPolySetSpec)
    (hSetCa : Γ.Has "fmpq_poly_set" fmpqPolySetCaFullSpec)
    (hCan : Γ.Has "fmpq_poly_canonicalise" fmpqPolyCanonicaliseCapSpec)
    (hDivrem : Γ.Has "fmpq_poly_divrem" fmpqPolyDivremCapSpec)
    (hMul : Γ.Has "fmpq_poly_mul" fmpqPolyMulCapSpec)
    (hSub : Γ.Has "fmpq_poly_sub" fmpqPolySubCapSpec)
    (hScale : Γ.Has "fmpq_poly_scale_frac" fmpqPolyScaleFracSpec)
    {ctx pool arena g s a b r0 r1 r2 s0 s1 s2 t0 t1 t2 qP tmpP : Val i64}
    {st : PoolState} {ar a11 : ArenaState} {A B : FmpqPoly} {allocG allocS cap : Nat}
    {dG dS dR0 dR1 dR2 dS0 dS1 dS2t dT0 dT1 dT2 dQ dTmp : BitVec 64 → Prop}
    {R : Mem 64 → Prop} {mR m11 : Mem 64}
    (hgNe : g ≠ 0#64) (hsNe : s ≠ 0#64) (hqn' : qP ≠ 0#64) (hr2n' : r2 ≠ 0#64)
    (hRmR : R mR) (hrA : FmpqPolyReads st mR a A) (hrB : FmpqPolyReads st mR b B)
    (hwf : st.Wf) (ha11 : a11.Wf) (hE11 : ar.clearRetired.Extends a11)
    (hAnorm : qPolyIsNormal A) (hBnorm : qPolyIsNormal B) (hAne : A ≠ []) (hBne : B ≠ [])
    (hcap : cap = A.length + B.length + 2)
    (hFitG : min A.length B.length ≤ allocG) (hFitS : B.length + 1 ≤ allocS)
    (hcovAll : ∀ k, ((dR0 k ∨ dS0 k ∨ dT0 k ∨
      (dR1 k ∨ dR2 k ∨ dS1 k ∨ dS2t k ∨ dT1 k ∨ dT2 k ∨ dQ k ∨ dTmp k)) ∨ a11.retired k) ↔
      inRange (ar.bufPtr + BitVec.ofNat 64 ar.top) (a11.top - ar.top) k)
    (hm11 : (FlintArenaAt arena a11 ⋆ MemDom ar.retired ⋆ cell64 ctx pool ⋆
      cell64 (ctx + 8#64) arena ⋆ BiPool.At pool st ⋆ WithDom (FmpqPolySlotCap g allocG) dG ⋆
              WithDom (FmpqPolySlotCap s allocS) dS ⋆
      WithDom (FmpqPolySlotCap r0 cap) dR0 ⋆ WithDom (FmpqPolySlotCap r1 cap) dR1 ⋆
               WithDom (FmpqPolySlotCap r2 cap) dR2 ⋆ WithDom (FmpqPolySlotCap s0 cap) dS0 ⋆
      WithDom (FmpqPolySlotCap s1 cap) dS1 ⋆ WithDom (FmpqPolySlotCap s2 cap) dS2t ⋆
               WithDom (FmpqPolySlotCap t0 cap) dT0 ⋆ WithDom (FmpqPolySlotCap t1 cap) dT1 ⋆
      WithDom (FmpqPolySlotCap t2 cap) dT2 ⋆ WithDom (FmpqPolySlotCap qP cap) dQ ⋆
               WithDom (FmpqPolySlotCap tmpP cap) dTmp ⋆ Eq mR) m11)
    (hQ : ∀ (rc : BitVec 64) (st' : PoolState) (m' : Mem 64),
      (rc = 0#64 ∨ rc = 1#64) → st'.Wf → st.Extends st' →
      (rc = 1#64 → ∀ G S T : FmpqPoly, qPolyXgcdSpec G S T A B →
        (CaPolyCtxPtrs ctx pool arena st' ar ⋆ WithDom (FmpqPolyAtCap st' g G allocG) dG ⋆
         WithDom (FmpqPolyAtCap st' s S allocS) dS ⋆ R) m' → Q (1#64, ()) m') ∧
      (rc = 0#64 →
        (CaPolyCtxPtrs ctx pool arena st' ar ⋆ WithDom (FmpqPolySlotCap g allocG) dG ⋆
         WithDom (FmpqPolySlotCap s allocS) dS ⋆ R) m' → Q (0#64, ()) m'))
    (hFailInit : ∀ {mf : Mem 64},
      (FlintArenaAt arena a11 ⋆ MemDom ar.retired ⋆ cell64 ctx pool ⋆
       cell64 (ctx + 8#64) arena ⋆ BiPool.At pool st ⋆ WithDom (FmpqPolySlotCap g allocG) dG ⋆
               WithDom (FmpqPolySlotCap s allocS) dS ⋆
       WithDom (FmpqPolySlotCap r0 cap) dR0 ⋆ WithDom (FmpqPolySlotCap r1 cap) dR1 ⋆
                WithDom (FmpqPolySlotCap r2 cap) dR2 ⋆ WithDom (FmpqPolySlotCap s0 cap) dS0 ⋆
       WithDom (FmpqPolySlotCap s1 cap) dS1 ⋆ WithDom (FmpqPolySlotCap s2 cap) dS2t ⋆
                WithDom (FmpqPolySlotCap t0 cap) dT0 ⋆ WithDom (FmpqPolySlotCap t1 cap) dT1 ⋆
       WithDom (FmpqPolySlotCap t2 cap) dT2 ⋆ WithDom (FmpqPolySlotCap qP cap) dQ ⋆
                WithDom (FmpqPolySlotCap tmpP cap) dTmp ⋆ Eq mR) mf →
      storeOk mf i64 (arena + 8#64) ∧
      Q (0#64, ()) (storeMem mf i64 (arena + 8#64) (BitVec.ofNat 64 ar.top))) :
    wp Γ Q X (caXgcdInitLoopExpr ctx pool arena (BitVec.ofNat 64 ar.top) g s a b
      r0 r1 r2 s0 s1 s2 t0 t1 t2 qP tmpP) m11 := by
  dsimp only [caXgcdInitLoopExpr, caOp2, caCmp, caOff, caAbort, caLdOff, caCallZ]
  refine wp_join_state0 (α := Unit) (fun _ mf =>
    (FlintArenaAt arena a11 ⋆ MemDom ar.retired ⋆ cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆
     BiPool.At pool st ⋆ WithDom (FmpqPolySlotCap g allocG) dG ⋆
       WithDom (FmpqPolySlotCap s allocS) dS ⋆ WithDom (FmpqPolySlotCap r0 cap) dR0 ⋆
     WithDom (FmpqPolySlotCap r1 cap) dR1 ⋆ WithDom (FmpqPolySlotCap r2 cap) dR2 ⋆
              WithDom (FmpqPolySlotCap s0 cap) dS0 ⋆ WithDom (FmpqPolySlotCap s1 cap) dS1 ⋆
     WithDom (FmpqPolySlotCap s2 cap) dS2t ⋆ WithDom (FmpqPolySlotCap t0 cap) dT0 ⋆
              WithDom (FmpqPolySlotCap t1 cap) dT1 ⋆ WithDom (FmpqPolySlotCap t2 cap) dT2 ⋆
     WithDom (FmpqPolySlotCap qP cap) dQ ⋆ WithDom (FmpqPolySlotCap tmpP cap) dTmp ⋆ Eq mR) mf)
    (fun _ _ mf hmf => by
      obtain ⟨hstT, hret⟩ := hFailInit hmf; exact wp_ret_store_off hstT hret)
    (fun Jif hJif => ?_)
  have hSetReads : ∀ {dst : Val i64} {P : FmpqPoly} {dD : BitVec 64 → Prop}
      {R' : Mem 64 → Prop} {mx : Mem 64} {src : Val i64},
      FmpqPolyReads st mR src P →
      (FlintArenaAt arena a11 ⋆ WithDom (FmpqPolySlotCap dst cap) dD ⋆ R' ⋆ Eq mR) mx →
      (FlintArenaAt arena a11 ⋆ WithDom (FmpqPolySlotCap dst cap) dD ⋆
        (fun mX => FmpqPolyReads st mX src P ∧ (R' ⋆ Eq mR) mX)) mx := by
    intro dst P dD R' mx src hrP hmx
    have h1 : ((FlintArenaAt arena a11 ⋆ WithDom (FmpqPolySlotCap dst cap) dD) ⋆ (R' ⋆
                Eq mR)) mx := fperm% hmx
    rcases sep_iff.mp h1 with ⟨mA, mB, rfl, hd, hA', hB'⟩
    rcases sep_iff.mp hB' with ⟨mC, mR', rfl, hdC, hC, rfl⟩
    exact sep_iff.mpr ⟨mA, mC.union mR, rfl, hd, hA',
      ⟨FmpqPolyReads.mono_mem memSub_union_right hrP,
       sep_iff.mpr ⟨mC, mR, rfl, hdC, hC, rfl⟩⟩⟩
  have hAleCap : A.length ≤ cap := by
    rw [hcap]; exact Nat.le_trans (Nat.le_add_right _ B.length) (Nat.le_add_right _ 2)
  have hBleCap : B.length ≤ cap := by
    rw [hcap]; exact Nat.le_trans (Nat.le_add_left B.length A.length) (Nat.le_add_right _ 2)
  have h1leCap : 1 ≤ cap := by
    rw [hcap]; exact Nat.le_trans (by decide : 1 ≤ 2) (Nat.le_add_left 2 _)
  refine wp_call_spec hSetCa ?_; dsimp only [vals, Arg.val]
  refine Or.inr ⟨st, a11, A, cap, dR0, _, hwf, ha11, hSetReads hrA (fperm% hm11), ?_⟩
  dsimp only; intro _ ar' al' d' mi1 _ _ _ _ hNoR
  obtain ⟨h1, h2, h3⟩ := hNoR hAleCap; rw [h1, h2, h3]
  constructor
  · intro hrc1 hmi1; subst hrc1; fsteps_straight; refine ca_wp_jnz_f rfl ?_
    refine wp_call_spec hSetCa ?_; dsimp only [vals, Arg.val]
    refine Or.inr ⟨st, a11, B, cap, dR1, _, hwf, ha11, hSetReads hrB (fperm% hmi1), ?_⟩
    dsimp only; intro _ ar' al' d' mi2 _ _ _ _ hNoR
    obtain ⟨h1, h2, h3⟩ := hNoR hBleCap; rw [h1, h2, h3]
    constructor
    · intro hrc2 hmi2; subst hrc2; fsteps_straight; refine ca_wp_jnz_f rfl ?_
      refine wp_call_spec hOne ?_; dsimp only [vals, Arg.val]
      refine ⟨st, a11, cap, dS0, _, hwf, ha11, fperm% hmi2, ?_⟩
      dsimp only; intro _ ar' al' d' mi3 _ _ _ _ hNoR
      obtain ⟨h1, h2, h3⟩ := hNoR h1leCap; rw [h1, h2, h3]
      constructor
      · intro hrc3 hmi3; subst hrc3; fsteps_straight; refine ca_wp_jnz_f rfl ?_
        refine wp_call_spec hOne ?_; dsimp only [vals, Arg.val]
        refine ⟨st, a11, cap, dT1, _, hwf, ha11, fperm% hmi3, ?_⟩
        dsimp only; intro _ ar' al' d' mi4 _ _ _ _ hNoR
        obtain ⟨h1, h2, h3⟩ := hNoR h1leCap; rw [h1, h2, h3]
        constructor
        · intro hrc4 hmi4; subst hrc4; fsteps_straight; refine ca_wp_jnz_f rfl ?_
          refine wp_call_spec hZero ?_; dsimp only [vals, Arg.val]
          refine ⟨st, cap, dS1, _, hwf, fperm% hmi4, ?_⟩
          dsimp only; intro mi5 hmi5
          change (WithDom (FmpqPolyAtCap st s1 [] cap) dS1 ⋆ _) mi5 at hmi5
          refine wp_call_spec hZero ?_; dsimp only [vals, Arg.val]
          refine ⟨st, cap, dT0, _, hwf, fperm% hmi5, ?_⟩
          dsimp only; intro mi6 hmi6
          change (WithDom (FmpqPolyAtCap st t0 [] cap) dT0 ⋆ _) mi6 at hmi6
          have hldLtop : loadVal mi6 i64 (arena + 8#64) = some (BitVec.ofNat 64 a11.top) :=
            loadVal_cell64 (by unfold FlintArenaAt at hmi6; fperm hmi6)
          fsteps_straight; refine wp_ld hldLtop ?_; fsteps_straight
          have hC := qp_ctxPtrs_pack (fperm% hmi6 :
            (cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool st ⋆
             FlintArenaAt arena a11 ⋆ _) mi6)
          exact ca_xgcd_loop_wp hDivrem hMul hSub hSet hCan hScale (cap := cap)
            hgNe hsNe hqn' hr2n' hRmR hwf ha11 hE11 hAnorm hBnorm hAne hBne hcap
            hFitG hFitS hcovAll (fperm% hC) hQ
        · intro hrc4 hmi4; subst hrc4; fsteps_straight; refine ca_wp_jnz_t rfl ?_
          have h3 := ca_at3_slot (fperm% hmi4 :
            (WithDom (FmpqPolyAtCap st r0 A cap) dR0 ⋆ WithDom (FmpqPolyAtCap st r1 B cap) dR1 ⋆
                      WithDom (FmpqPolyAtCap st s0 qPolyOne cap) dS0 ⋆ _) mi4)
          exact hJif () mi4 (fperm% h3)
      · intro hrc3 hmi3; subst hrc3; fsteps_straight; refine ca_wp_jnz_t rfl ?_
        have h2 := ca_at2_slot (fperm% hmi3 :
          (WithDom (FmpqPolyAtCap st r0 A cap) dR0 ⋆ WithDom (FmpqPolyAtCap st r1 B cap) dR1 ⋆
                    _) mi3)
        exact hJif () mi3 (fperm% h2)
    · intro hrc2 hmi2; subst hrc2; fsteps_straight; refine ca_wp_jnz_t rfl ?_
      have h1 := qp_xgcd_atCap_to_slot
        (fperm% hmi2 : (WithDom (FmpqPolyAtCap st r0 A cap) dR0 ⋆ _) mi2)
      exact hJif () mi2 (fperm% h1)
  · intro hrc1 hmi1; subst hrc1; fsteps_straight; refine ca_wp_jnz_t rfl ?_
    exact hJif () mi1 (fperm% hmi1)

private theorem ca_add2_lt60 {a b : Nat} (ha : a < 2 ^ 58) (hb : b < 2 ^ 58) :
    a + b + 2 < 2 ^ 60 :=
  Nat.lt_trans (Nat.add_lt_add_right (Nat.add_lt_add ha hb) 2) (by decide)

private theorem ca_add1_lt60 {a : Nat} (ha : a < 2 ^ 58) : a + 1 < 2 ^ 60 :=
  Nat.lt_trans (Nat.add_lt_add_right ha 1) (by decide)

private theorem ca_lt64_60 {n : Nat} (h : n < 2 ^ 60) : n < 2 ^ 64 :=
  Nat.lt_trans h (by decide)

private theorem ca_add2_toNat {a b : Nat} (ha : a < 2 ^ 58) (hb : b < 2 ^ 58) :
    (BitVec.ofNat 64 a + BitVec.ofNat 64 b + 2).toNat = a + b + 2 := by
  have hlt : a + b + 2 < 2 ^ 64 := ca_lt64_60 (ca_add2_lt60 ha hb)
  have hab : a + b < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.le_add_right _ 2) hlt
  rw [BitVec.toNat_add, BitVec.toNat_add, fk_ofNat58 ha, fk_ofNat58 hb,
    show (2 : BitVec 64).toNat = 2 from rfl, Nat.mod_eq_of_lt hab, Nat.mod_eq_of_lt hlt]

private theorem ca_add1_toNat {a : Nat} (ha : a < 2 ^ 58) :
    (BitVec.ofNat 64 a + 1).toNat = a + 1 := by
  have h1 : a + 1 < 2 ^ 64 := ca_lt64_60 (ca_add1_lt60 ha)
  rw [BitVec.toNat_add, fk_ofNat58 ha, show (1 : BitVec 64).toNat = 1 from rfl,
    Nat.mod_eq_of_lt h1]

private theorem ca_gt1_of_ne0_ne1 {n : Nat} (h0 : n ≠ 0) (h1 : n ≠ 1) : 1 < n := by
  cases n with
  | zero => exact absurd rfl h0
  | succ k =>
    cases k with
    | zero => exact absurd rfl h1
    | succ m => exact Nat.succ_lt_succ (Nat.zero_lt_succ m)

private theorem ca_cov11_eq {d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 r : Prop} :
    ((((((((((((False ∨ d0) ∨ d1) ∨ d2) ∨ d3) ∨ d4) ∨ d5) ∨ d6) ∨ d7) ∨ d8) ∨ d9) ∨ d10) ∨ r) ↔
    ((d0 ∨ d3 ∨ d6 ∨ (d1 ∨ d2 ∨ d4 ∨ d5 ∨ d7 ∨ d8 ∨ d9 ∨ d10)) ∨ r) := by
  constructor
  · rintro ((((((((((((hf | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h)
    · exact False.elim hf
    · exact .inl (.inl h)
    · exact .inl (.inr (.inr (.inr (.inl h))))
    · exact .inl (.inr (.inr (.inr (.inr (.inl h)))))
    · exact .inl (.inr (.inl h))
    · exact .inl (.inr (.inr (.inr (.inr (.inr (.inl h))))))
    · exact .inl (.inr (.inr (.inr (.inr (.inr (.inr (.inl h)))))))
    · exact .inl (.inr (.inr (.inl h)))
    · exact .inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl h))))))))
    · exact .inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl h)))))))))
    · exact .inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl h))))))))))
    · exact .inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr h))))))))))
    · exact .inr h
  · rintro ((h | h | h | (h | h | h | h | h | h | h | h)) | h)
    · exact .inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inr h)))))))))))
    · exact .inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inr h))))))))
    · exact .inl (.inl (.inl (.inl (.inl (.inr h)))))
    · exact .inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inr h))))))))))
    · exact .inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inr h)))))))))
    · exact .inl (.inl (.inl (.inl (.inl (.inl (.inl (.inr h)))))))
    · exact .inl (.inl (.inl (.inl (.inl (.inl (.inr h))))))
    · exact .inl (.inl (.inl (.inl (.inr h))))
    · exact .inl (.inl (.inl (.inr h)))
    · exact .inl (.inl (.inr h))
    · exact .inl (.inr h)
    · exact .inr h

private theorem ca_cov2_eq {d0 d1 r : Prop} :
    (((False ∨ d0) ∨ d1) ∨ r) ↔ ((d0 ∨ d1) ∨ r) := by
  constructor
  · rintro (((hf | h) | h) | h)
    · exact False.elim hf
    · exact .inl (.inl h)
    · exact .inl (.inr h)
    · exact .inr h
  · rintro ((h | h) | h)
    · exact .inl (.inl (.inr h))
    · exact .inl (.inr h)
    · exact .inr h

private c0_subexpr_slice! caXgcdAllocSlice from fmpq_poly_xgcd_body at
  [to_group 1, body 0, to_jnz 1, jnzF, to_jnz 1, jnzF,
   to_group 1, body 0, to_group 1, body 0, to_group 1, body 0, to_group 1, body 0]
  cut [kInit at [after_call "fmpq_poly_alloc_temp" 11, to_group 1, entry,
                 to_jnz 1, jnzF, to_jnz 1, jnzF, to_jnz 1, jnzF, to_jnz 1, jnzF,
                 to_jnz 1, jnzF, to_jnz 1, jnzF, to_jnz 1, jnzF, to_jnz 1, jnzF,
                 to_jnz 1, jnzF, to_jnz 1, jnzF, to_jnz 1, jnzF]]

private c0_subexpr_slice! caXgcdHeadSlice from fmpq_poly_xgcd_body at []
  cut [kAlloc at [to_group 1, body 0, to_jnz 1, jnzF, to_jnz 1, jnzF,
                  to_group 1, body 0, to_group 1, body 0, to_group 1, body 0, to_group 1, body 0]]

private theorem ca_xgcd_alloc11_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    (hTemp : Γ.Has "fmpq_poly_alloc_temp" fmpqPolyAllocTempSpec)
    {ctx g s pool arena : Val i64} {st : PoolState} {ar : ArenaState}
    {A B : FmpqPoly} {csA csB : FmpzPoly} {allocG allocS : Nat}
    {dG dS : BitVec 64 → Prop} {R : Mem 64 → Prop} {mR mf2 : Mem 64}
    {kInit : Val i64 → Val i64 → Val i64 → Val i64 → Val i64 → Val i64 → Val i64 →
      Val i64 → Val i64 → Val i64 → Val i64 → Val i64 → Expr Val Cont [i64]}
    (hRmR : R mR) (hwf : st.Wf) (harWf : ar.Wf)
    (hltA : csA.length < 2 ^ 58) (hltB : csB.length < 2 ^ 58)
    (hmf2 : (FlintPolyCtxPtrs ctx pool arena st ar ⋆ WithDom (FmpqPolySlotCap g allocG) dG ⋆
      WithDom (FmpqPolySlotCap s allocS) dS ⋆ Eq mR) mf2)
    (hQ : ∀ (rc : BitVec 64) (st' : PoolState) (m' : Mem 64),
      (rc = 0#64 ∨ rc = 1#64) → st'.Wf → st.Extends st' →
      (rc = 1#64 → ∀ G S T : FmpqPoly, qPolyXgcdSpec G S T A B →
        (CaPolyCtxPtrs ctx pool arena st' ar ⋆ WithDom (FmpqPolyAtCap st' g G allocG) dG ⋆
         WithDom (FmpqPolyAtCap st' s S allocS) dS ⋆ R) m' → Q (1#64, ()) m') ∧
      (rc = 0#64 →
        (CaPolyCtxPtrs ctx pool arena st' ar ⋆ WithDom (FmpqPolySlotCap g allocG) dG ⋆
         WithDom (FmpqPolySlotCap s allocS) dS ⋆ R) m' → Q (0#64, ()) m'))
    (hInit : ∀ (r0 r1 r2 s0 s1 s2 t0 t1 t2 qP tmpP : Val i64) (a11 : ArenaState)
      (dR0 dR1 dR2 dS0 dS1 dS2t dT0 dT1 dT2 dQ dTmp : BitVec 64 → Prop) (m11 : Mem 64),
      qP ≠ 0#64 → r2 ≠ 0#64 → a11.Wf → ar.clearRetired.Extends a11 →
      (∀ k, ((dR0 k ∨ dS0 k ∨ dT0 k ∨
        (dR1 k ∨ dR2 k ∨ dS1 k ∨ dS2t k ∨ dT1 k ∨ dT2 k ∨ dQ k ∨ dTmp k)) ∨ a11.retired k) ↔
        inRange (ar.bufPtr + BitVec.ofNat 64 ar.top) (a11.top - ar.top) k) →
      (FlintArenaAt arena a11 ⋆ MemDom ar.retired ⋆ cell64 ctx pool ⋆
        cell64 (ctx + 8#64) arena ⋆ BiPool.At pool st ⋆ WithDom (FmpqPolySlotCap g allocG) dG ⋆
        WithDom (FmpqPolySlotCap s allocS) dS ⋆
        WithDom (FmpqPolySlotCap r0 (csA.length + csB.length + 2)) dR0 ⋆
        WithDom (FmpqPolySlotCap r1 (csA.length + csB.length + 2)) dR1 ⋆
        WithDom (FmpqPolySlotCap r2 (csA.length + csB.length + 2)) dR2 ⋆
        WithDom (FmpqPolySlotCap s0 (csA.length + csB.length + 2)) dS0 ⋆
        WithDom (FmpqPolySlotCap s1 (csA.length + csB.length + 2)) dS1 ⋆
        WithDom (FmpqPolySlotCap s2 (csA.length + csB.length + 2)) dS2t ⋆
        WithDom (FmpqPolySlotCap t0 (csA.length + csB.length + 2)) dT0 ⋆
        WithDom (FmpqPolySlotCap t1 (csA.length + csB.length + 2)) dT1 ⋆
        WithDom (FmpqPolySlotCap t2 (csA.length + csB.length + 2)) dT2 ⋆
        WithDom (FmpqPolySlotCap qP (csA.length + csB.length + 2)) dQ ⋆
        WithDom (FmpqPolySlotCap tmpP (csA.length + csB.length + 2)) dTmp ⋆ Eq mR) m11 →
      (∀ {mf : Mem 64},
        (FlintArenaAt arena a11 ⋆ MemDom ar.retired ⋆ cell64 ctx pool ⋆
         cell64 (ctx + 8#64) arena ⋆ BiPool.At pool st ⋆ WithDom (FmpqPolySlotCap g allocG) dG ⋆
         WithDom (FmpqPolySlotCap s allocS) dS ⋆
         WithDom (FmpqPolySlotCap r0 (csA.length + csB.length + 2)) dR0 ⋆
         WithDom (FmpqPolySlotCap r1 (csA.length + csB.length + 2)) dR1 ⋆
         WithDom (FmpqPolySlotCap r2 (csA.length + csB.length + 2)) dR2 ⋆
         WithDom (FmpqPolySlotCap s0 (csA.length + csB.length + 2)) dS0 ⋆
         WithDom (FmpqPolySlotCap s1 (csA.length + csB.length + 2)) dS1 ⋆
         WithDom (FmpqPolySlotCap s2 (csA.length + csB.length + 2)) dS2t ⋆
         WithDom (FmpqPolySlotCap t0 (csA.length + csB.length + 2)) dT0 ⋆
         WithDom (FmpqPolySlotCap t1 (csA.length + csB.length + 2)) dT1 ⋆
         WithDom (FmpqPolySlotCap t2 (csA.length + csB.length + 2)) dT2 ⋆
         WithDom (FmpqPolySlotCap qP (csA.length + csB.length + 2)) dQ ⋆
         WithDom (FmpqPolySlotCap tmpP (csA.length + csB.length + 2)) dTmp ⋆ Eq mR) mf →
        storeOk mf i64 (arena + 8#64) ∧
        Q (0#64, ()) (storeMem mf i64 (arena + 8#64) (BitVec.ofNat 64 ar.top))) →
      wp Γ Q X (kInit (BitVec.ofNat 64 ar.top) r0 r1 r2 s0 s1 s2 t0 t1 t2 qP tmpP) m11) :
    wp Γ Q X (caXgcdAllocSlice arena (BitVec.ofNat 64 csA.length)
      (BitVec.ofNat 64 csB.length) kInit) mf2 := by
  unfold caXgcdAllocSlice
  let cap := csA.length + csB.length + 2
  have hcapNat : (BitVec.ofNat 64 csA.length + BitVec.ofNat 64 csB.length + 2).toNat = cap :=
    ca_add2_toNat hltA hltB
  have hcapPos : 1 ≤ (BitVec.ofNat 64 csA.length + BitVec.ofNat 64 csB.length + 2).toNat := by
    rw [hcapNat]; exact Nat.le_trans (by decide : 1 ≤ 2) (Nat.le_add_left 2 _)
  have hcapLt60 : (BitVec.ofNat 64 csA.length + BitVec.ofNat 64 csB.length + 2).toNat < 2 ^ 60 := by
    rw [hcapNat]; exact ca_add2_lt60 hltA hltB
  have hmf2U := qp_ctxPtrs_unpack
    (fperm% hmf2 : (FlintPolyCtxPtrs ctx pool arena st ar ⋆ _) mf2)
  have hldTop : loadVal mf2 i64 (arena + 8#64) = some (BitVec.ofNat 64 ar.top) :=
    loadVal_cell64 (by unfold FlintArenaAt at hmf2U; fperm hmf2U)
  fsteps_straight; refine wp_ld hldTop ?_; fsteps_straight
  have hEnter := arena_enter_frame (fperm% hmf2U : (FlintArenaAt arena ar ⋆ _) mf2)
  let Rf : Mem 64 → Prop := MemDom ar.retired ⋆ cell64 ctx pool ⋆
    cell64 (ctx + 8#64) arena ⋆ BiPool.At pool st ⋆
    WithDom (FmpqPolySlotCap g allocG) dG ⋆ WithDom (FmpqPolySlotCap s allocS) dS ⋆ Eq mR
  have hE0 : (FlintArenaAt arena ar.clearRetired ⋆ (emp ⋆ Rf)) mf2 := by
    dsimp only [Rf]; fperm hEnter
  have hT0 : ∀ {R' : Mem 64 → Prop} {m' : Mem 64},
      (emp ⋆ R') m' → (MemDom (fun _ => False) ⋆ R') m' := fun h => by rw [memDom_empty]; exact h
  have hC0 : ∀ k, ((False : Prop) ∨ ar.clearRetired.retired k) ↔
      inRange (ar.bufPtr + BitVec.ofNat 64 ar.top) (ar.clearRetired.top - ar.top) k := fun k => by
    simp [ArenaState.clearRetired, inRange]
  refine wp_call_spec hTemp ?_; dsimp only [vals, Arg.val]
  refine ⟨ar.clearRetired, emp ⋆ Rf, ArenaState.Wf.clearRetired harWf, hcapPos, hcapLt60, hE0, ?_⟩
  dsimp only; intro r0 a1 m1 ha1 he1 hr1
  obtain ⟨dR0, hE1, hC1, hT1, _, hm1⟩ :=
    ca_alloc_temp_chain_step (m := m1) ha1 (ArenaState.Extends.refl _) he1 hC0 hT0 hr1
  refine wp_call_spec hTemp ?_; dsimp only [vals, Arg.val]
  refine ⟨a1, _, ha1, hcapPos, hcapLt60, hm1, ?_⟩
  dsimp only; intro r1 a2 m2 ha2 he2 hr2
  obtain ⟨dR1, hE2, hC2, hT2, _, hm2⟩ :=
    ca_alloc_temp_chain_step (m := m2) ha2 hE1 he2 hC1 hT1 hr2
  refine wp_call_spec hTemp ?_; dsimp only [vals, Arg.val]
  refine ⟨a2, _, ha2, hcapPos, hcapLt60, hm2, ?_⟩
  dsimp only; intro r2 a3 m3 ha3 he3 hr3
  obtain ⟨dR2, hE3, hC3, hT3, _, hm3⟩ :=
    ca_alloc_temp_chain_step (m := m3) ha3 hE2 he3 hC2 hT2 hr3
  refine wp_call_spec hTemp ?_; dsimp only [vals, Arg.val]
  refine ⟨a3, _, ha3, hcapPos, hcapLt60, hm3, ?_⟩
  dsimp only; intro s0 a4 m4 ha4 he4 hr4
  obtain ⟨dS0, hE4, hC4, hT4, _, hm4⟩ :=
    ca_alloc_temp_chain_step (m := m4) ha4 hE3 he4 hC3 hT3 hr4
  refine wp_call_spec hTemp ?_; dsimp only [vals, Arg.val]
  refine ⟨a4, _, ha4, hcapPos, hcapLt60, hm4, ?_⟩
  dsimp only; intro s1 a5 m5 ha5 he5 hr5
  obtain ⟨dS1, hE5, hC5, hT5, _, hm5⟩ :=
    ca_alloc_temp_chain_step (m := m5) ha5 hE4 he5 hC4 hT4 hr5
  refine wp_call_spec hTemp ?_; dsimp only [vals, Arg.val]
  refine ⟨a5, _, ha5, hcapPos, hcapLt60, hm5, ?_⟩
  dsimp only; intro s2 a6 m6 ha6 he6 hr6
  obtain ⟨dS2t, hE6, hC6, hT6, _, hm6⟩ :=
    ca_alloc_temp_chain_step (m := m6) ha6 hE5 he6 hC5 hT5 hr6
  refine wp_call_spec hTemp ?_; dsimp only [vals, Arg.val]
  refine ⟨a6, _, ha6, hcapPos, hcapLt60, hm6, ?_⟩
  dsimp only; intro t0 a7 m7 ha7 he7 hr7
  obtain ⟨dT0, hE7, hC7, hT7, _, hm7⟩ :=
    ca_alloc_temp_chain_step (m := m7) ha7 hE6 he7 hC6 hT6 hr7
  refine wp_call_spec hTemp ?_; dsimp only [vals, Arg.val]
  refine ⟨a7, _, ha7, hcapPos, hcapLt60, hm7, ?_⟩
  dsimp only; intro t1 a8 m8 ha8 he8 hr8
  obtain ⟨dT1, hE8, hC8, hT8, _, hm8⟩ :=
    ca_alloc_temp_chain_step (m := m8) ha8 hE7 he8 hC7 hT7 hr8
  refine wp_call_spec hTemp ?_; dsimp only [vals, Arg.val]
  refine ⟨a8, _, ha8, hcapPos, hcapLt60, hm8, ?_⟩
  dsimp only; intro t2 a9 m9 ha9 he9 hr9
  obtain ⟨dT2, hE9, hC9, hT9, _, hm9⟩ :=
    ca_alloc_temp_chain_step (m := m9) ha9 hE8 he9 hC8 hT8 hr9
  refine wp_call_spec hTemp ?_; dsimp only [vals, Arg.val]
  refine ⟨a9, _, ha9, hcapPos, hcapLt60, hm9, ?_⟩
  dsimp only; intro qP a10 m10 ha10 he10 hr10
  obtain ⟨dQ, hE10, hC10, hT10, _, hm10⟩ :=
    ca_alloc_temp_chain_step (m := m10) ha10 hE9 he10 hC9 hT9 hr10
  refine wp_call_spec hTemp ?_; dsimp only [vals, Arg.val]
  refine ⟨a10, _, ha10, hcapPos, hcapLt60, hm10, ?_⟩
  dsimp only; intro tmpP a11 m11 ha11 he11 hr11
  obtain ⟨dTmp, hE11, hC11, hT11, _, hm11⟩ :=
    ca_alloc_temp_chain_step (m := m11) ha11 hE10 he11 hC10 hT10 hr11
  refine wp_join_state0 (α := Unit) (fun _ mf => mf = m11)
    (fun _ _ mf hmf => by
      subst hmf
      have hmD := hT11 (m' := mf) (fperm% hm11)
      obtain ⟨hstT, hmRel⟩ := arena_release_frame (ar0 := ar) (arF := a11) (m := mf)
        (R := cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool st ⋆
          WithDom (FmpqPolySlotCap g allocG) dG ⋆ WithDom (FmpqPolySlotCap s allocS) dS ⋆ Eq mR)
        ha11 hE11.1 hE11.2.1 hE11.2.2.1 hC11 (fperm% hmD)
      have hC : (CaPolyCtxPtrs ctx pool arena st ar ⋆ WithDom (FmpqPolySlotCap g allocG) dG ⋆
          WithDom (FmpqPolySlotCap s allocS) dS ⋆ Eq mR)
          (storeMem mf i64 (arena + 8#64) (BitVec.ofNat 64 ar.top)) := by
        unfold CaPolyCtxPtrs; fperm hmRel
      exact wp_ret_store_off hstT
        ((hQ 0#64 st _ (Or.inl rfl) hwf (PoolState.Extends.refl st)).2 rfl
          (fperm% (qp_eq_to_R hRmR (fperm% hC : (_ ⋆ Eq mR) _)))))
    (fun Jaf hJaf => ?_)
  refine ca_wp_jnz_nz (fun _ => hJaf () m11 rfl) fun hr0n => ?_
  refine ca_wp_jnz_nz (fun _ => hJaf () m11 rfl) fun hr1n => ?_
  refine ca_wp_jnz_nz (fun _ => hJaf () m11 rfl) fun hr2n => ?_
  refine ca_wp_jnz_nz (fun _ => hJaf () m11 rfl) fun hs0n => ?_
  refine ca_wp_jnz_nz (fun _ => hJaf () m11 rfl) fun hs1n => ?_
  refine ca_wp_jnz_nz (fun _ => hJaf () m11 rfl) fun hs2n => ?_
  refine ca_wp_jnz_nz (fun _ => hJaf () m11 rfl) fun ht0n => ?_
  refine ca_wp_jnz_nz (fun _ => hJaf () m11 rfl) fun ht1n => ?_
  refine ca_wp_jnz_nz (fun _ => hJaf () m11 rfl) fun ht2n => ?_
  refine ca_wp_jnz_nz (fun _ => hJaf () m11 rfl) fun hqn => ?_
  refine ca_wp_jnz_nz (fun _ => hJaf () m11 rfl) fun htmpn => ?_
  simp only [hr0n, hr1n, hr2n, hs0n, hs1n, hs2n, ht0n, ht1n, ht2n, hqn, htmpn,
    ↓reduceIte, hcapNat] at hm11
  have hcovAll : ∀ k, ((dR0 k ∨ dS0 k ∨ dT0 k ∨
      (dR1 k ∨ dR2 k ∨ dS1 k ∨ dS2t k ∨ dT1 k ∨ dT2 k ∨ dQ k ∨ dTmp k)) ∨ a11.retired k) ↔
      inRange (ar.bufPtr + BitVec.ofNat 64 ar.top) (a11.top - ar.top) k := fun k =>
    ca_cov11_eq.symm.trans (hC11 k)
  exact hInit r0 r1 r2 s0 s1 s2 t0 t1 t2 qP tmpP a11 dR0 dR1 dR2 dS0 dS1 dS2t dT0 dT1 dT2
    dQ dTmp m11 hqn hr2n ha11 hE11 hcovAll (by dsimp only [Rf] at hm11; fperm hm11)
    (fun {mf} hmf => by
      have hmf' : (FlintArenaAt arena a11 ⋆
          ((if tmpP = 0#64 then emp else WithDom (FmpqPolySlotCap tmpP cap) dTmp) ⋆
           ((if qP = 0#64 then emp else WithDom (FmpqPolySlotCap qP cap) dQ) ⋆
           ((if t2 = 0#64 then emp else WithDom (FmpqPolySlotCap t2 cap) dT2) ⋆
           ((if t1 = 0#64 then emp else WithDom (FmpqPolySlotCap t1 cap) dT1) ⋆
           ((if t0 = 0#64 then emp else WithDom (FmpqPolySlotCap t0 cap) dT0) ⋆
           ((if s2 = 0#64 then emp else WithDom (FmpqPolySlotCap s2 cap) dS2t) ⋆
           ((if s1 = 0#64 then emp else WithDom (FmpqPolySlotCap s1 cap) dS1) ⋆
           ((if s0 = 0#64 then emp else WithDom (FmpqPolySlotCap s0 cap) dS0) ⋆
           ((if r2 = 0#64 then emp else WithDom (FmpqPolySlotCap r2 cap) dR2) ⋆
           ((if r1 = 0#64 then emp else WithDom (FmpqPolySlotCap r1 cap) dR1) ⋆
           ((if r0 = 0#64 then emp else WithDom (FmpqPolySlotCap r0 cap) dR0) ⋆ emp)
           )))))))))) ⋆ Rf) mf := by
        simp only [hr0n, hr1n, hr2n, hs0n, hs1n, hs2n, ht0n, ht1n, ht2n, hqn, htmpn,
          ↓reduceIte]; dsimp only [Rf]; fperm hmf
      rw [← hcapNat] at hmf'
      have hmD := hT11 (m' := mf) (fperm% hmf')
      obtain ⟨hstT, hmRel⟩ := arena_release_frame (ar0 := ar) (arF := a11) (m := mf)
        (R := cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool st ⋆
          WithDom (FmpqPolySlotCap g allocG) dG ⋆ WithDom (FmpqPolySlotCap s allocS) dS ⋆ Eq mR)
        ha11 hE11.1 hE11.2.1 hE11.2.2.1 hC11 (fperm% hmD)
      have hC : (CaPolyCtxPtrs ctx pool arena st ar ⋆ WithDom (FmpqPolySlotCap g allocG) dG ⋆
          WithDom (FmpqPolySlotCap s allocS) dS ⋆ Eq mR)
          (storeMem mf i64 (arena + 8#64) (BitVec.ofNat 64 ar.top)) := by
        unfold CaPolyCtxPtrs; fperm hmRel
      exact ⟨hstT, (hQ 0#64 st _ (Or.inl rfl) hwf (PoolState.Extends.refl st)).2 rfl
        (fperm% (qp_eq_to_R hRmR (fperm% hC : (_ ⋆ Eq mR) _)))⟩)

private c0_subexpr! caInvmodAfterFitSub from fmpq_poly_invmod_body at
  [to_jnz 1, jnzF, to_jnz 1, jnzF, to_jnz 1, jnzF, after_call "fmpq_poly_fit_length" 1,
   to_jnz 1, jnzF]

private c0_subexpr_slice! caInvmodHeadSlice from fmpq_poly_invmod_body at []
  cut [kAfterFit at [to_jnz 1, jnzF, to_jnz 1, jnzF, to_jnz 1, jnzF,
                     after_call "fmpq_poly_fit_length" 1, to_jnz 1, jnzF]]

private theorem ca_invmod_after_fit_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    (hTemp : Γ.Has "fmpq_poly_alloc_temp" fmpqPolyAllocTempSpec)
    (hXgcd : Γ.Has "fmpq_poly_xgcd" fmpqPolyXgcdInvmodReadsSpec)
    (hCmp : Γ.Has "bi_cmp" biCmpSpec)
    (hRem : Γ.Has "fmpq_poly_rem" fmpqPolyRemCapReadsSpec)
    {ctx res a b pool arena : Val i64} {st : PoolState} {ar ar1 : ArenaState}
    {A B : FmpqPoly} {csB : FmpzPoly} {wsR1 : List (BitVec 64)}
    {dR1 : BitVec 64 → Prop} {R : Mem 64 → Prop} {mR mFit : Mem 64}
    (hRmR : R mR) (hrA : FmpqPolyReads st mR a A) (hrB : FmpqPolyReads st mR b B)
    (hwf : st.Wf) (har1 : ar1.Wf) (hExt1 : ar.Extends ar1)
    (hBnorm : qPolyIsNormal B) (hAne : A ≠ []) (hBne : B ≠ [])
    (hPlB : B.length = csB.length) (hltB : csB.length < 2 ^ 58)
    (hBpos : 1 ≤ csB.length) (hgeLb : csB.length ≤ wsR1.length)
    (hslot1 : (FlintArenaAt arena ar1 ⋆ cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆
      BiPool.At pool st ⋆ WithDom (FmpqPolySlotCap res wsR1.length) dR1 ⋆ Eq mR) mFit)
    (hQ : ∀ (rc : BitVec 64) (st' : PoolState) (ar' : ArenaState) (Inv : FmpqPoly) (m' : Mem 64),
      (rc = 0#64 ∨ rc = 1#64) →
      (st'.Wf ∧ st.Extends st' ∧ ar'.Wf ∧ ar.Extends ar') →
      (rc = 1#64 → (∀ z : CComplex, evalQPolyC B z = (0, 0) →
        CComplex.cMul (evalQPolyC A z) (evalQPolyC Inv z) = (1, 0)) →
        (CaPolyCtxPtrs ctx pool arena st' ar' ⋆ FmpqPolyAt st' res Inv ⋆ R) m' →
        Q (1#64, ()) m') ∧
      (rc = 0#64 →
        (CaPolyCtxPtrs ctx pool arena st' ar' ⋆ FmpqPolySlot res ⋆ R) m' → Q (0#64, ()) m')) :
    wp Γ Q X (caInvmodAfterFitSub ctx res a b arena (BitVec.ofNat 64 csB.length)) mFit := by
  unfold caInvmodAfterFitSub
  have hlbNat : (BitVec.ofNat 64 csB.length).toNat = csB.length := fk_ofNat58 hltB
  have hlb1N : (BitVec.ofNat 64 csB.length + 1).toNat = csB.length + 1 := ca_add1_toNat hltB
  have hldTop : loadVal mFit i64 (arena + 8#64) = some (BitVec.ofNat 64 ar1.top) :=
    loadVal_cell64 (by unfold FlintArenaAt at hslot1; fperm hslot1)
  fsteps_straight; refine wp_ld hldTop ?_; fsteps_straight
  have hEnter := arena_enter_frame (fperm% hslot1 : (FlintArenaAt arena ar1 ⋆ _) mFit)
  let Rf : Mem 64 → Prop := MemDom ar1.retired ⋆ cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆
    BiPool.At pool st ⋆ WithDom (FmpqPolySlotCap res wsR1.length) dR1 ⋆ Eq mR
  have hE0 : (FlintArenaAt arena ar1.clearRetired ⋆ (emp ⋆ Rf)) mFit := by
    dsimp only [Rf]; fperm hEnter
  have hT0 : ∀ {R' : Mem 64 → Prop} {m' : Mem 64},
      (emp ⋆ R') m' → (MemDom (fun _ => False) ⋆ R') m' := fun h => by rw [memDom_empty]; exact h
  have hC0 : ∀ k, ((False : Prop) ∨ ar1.clearRetired.retired k) ↔
      inRange (ar1.bufPtr + BitVec.ofNat 64 ar1.top) (ar1.clearRetired.top - ar1.top) k :=
        fun k => by
    simp [ArenaState.clearRetired, inRange]
  refine wp_call_spec hTemp ?_; dsimp only [vals, Arg.val]
  refine ⟨ar1.clearRetired, emp ⋆ Rf, ArenaState.Wf.clearRetired har1,
    hlbNat.symm ▸ hBpos, hlbNat.symm ▸ Nat.lt_trans hltB (by decide), hE0, ?_⟩
  dsimp only; intro gP arT1 m2 harT1 hExt01 hgRes
  obtain ⟨dG, hE1, hC1, hT1, _, hm2⟩ :=
    ca_alloc_temp_chain_step (m := m2) harT1 (ArenaState.Extends.refl _) hExt01 hC0 hT0 hgRes
  fsteps_straight; refine wp_call_spec hTemp ?_; dsimp only [vals, Arg.val]
  refine ⟨arT1, _, harT1, hlb1N.symm ▸ Nat.le_add_left 1 csB.length,
    hlb1N.symm ▸ ca_add1_lt60 hltB, hm2, ?_⟩
  dsimp only; intro sP arT2 m3 harT2 hExt12 hsRes
  obtain ⟨dS, hE2, hC2, hT2, _, hm3⟩ :=
    ca_alloc_temp_chain_step (m := m3) harT2 hE1 hExt12 hC1 hT1 hsRes
  have hC2' : ∀ k, ((dG k ∨ dS k) ∨ arT2.retired k) ↔
      inRange (ar1.bufPtr + BitVec.ofNat 64 ar1.top) (arT2.top - ar1.top) k := fun k =>
    ca_cov2_eq.symm.trans (hC2 k)
  have hFailRel : ∀ {stF : PoolState} {mF : Mem 64}, stF.Wf → st.Extends stF →
      (FlintArenaAt arena arT2 ⋆ MemDom ar1.retired ⋆ cell64 ctx pool ⋆
       cell64 (ctx + 8#64) arena ⋆ BiPool.At pool stF ⋆
       WithDom (FmpqPolySlotCap res wsR1.length) dR1 ⋆
       WithDom (FmpqPolySlotCap gP csB.length) dG ⋆
       WithDom (FmpqPolySlotCap sP (csB.length + 1)) dS ⋆ Eq mR) mF →
      storeOk mF i64 (arena + 8#64) ∧
      Q (0#64, ()) (storeMem mF i64 (arena + 8#64) (BitVec.ofNat 64 ar1.top)) := by
    intro stF mF hwfF hExtF hmF
    have hgm := withDom_toMemDom
      (fperm% hmF : (WithDom (FmpqPolySlotCap gP csB.length) dG ⋆ _) mF)
    have hsm := withDom_toMemDom
      (fperm% hgm : (WithDom (FmpqPolySlotCap sP (csB.length + 1)) dS ⋆ _) mF)
    have hmM := memDom_merge (fperm% hsm : (MemDom dG ⋆ MemDom dS ⋆ _) mF)
    obtain ⟨hstT, hmRel⟩ := arena_release_frame (ar0 := ar1) (arF := arT2)
      (dDead := fun k => dG k ∨ dS k) (m := mF) harT2 hE2.1 hE2.2.1 hE2.2.2.1 hC2' (fperm% hmM)
    have hsl := sep_mono (P' := FmpqPolySlot res) (fun _ h => fmpqPolySlotCap_to_slot h)
      (withDom_elim (fperm% hmRel : (WithDom (FmpqPolySlotCap res wsR1.length) dR1 ⋆ _)
        (storeMem mF i64 (arena + 8#64) (BitVec.ofNat 64 ar1.top))))
    have hC : (CaPolyCtxPtrs ctx pool arena stF ar1 ⋆ FmpqPolySlot res ⋆ Eq mR)
        (storeMem mF i64 (arena + 8#64) (BitVec.ofNat 64 ar1.top)) := by
      unfold CaPolyCtxPtrs; fperm hsl
    exact ⟨hstT, (hQ 0#64 stF ar1 [] _ (Or.inl rfl) ⟨hwfF, hExtF, har1, hExt1⟩).2 rfl
      (qp_eq_to_R hRmR (fperm% hC :
        (_ ⋆ Eq mR) (storeMem mF i64 (arena + 8#64) (BitVec.ofNat 64 ar1.top))))⟩
  refine wp_join_state0 (α := Unit) (fun _ mf => mf = m3)
    (fun _ _ mf hmf => by
      subst hmf
      have hmD := hT2 (m' := mf) (fperm% hm3)
      obtain ⟨hstT, hmRel⟩ := arena_release_frame (ar0 := ar1) (arF := arT2) (m := mf)
        (R := cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool st ⋆
          WithDom (FmpqPolySlotCap res wsR1.length) dR1 ⋆ Eq mR)
        harT2 hE2.1 hE2.2.1 hE2.2.2.1 hC2 (fperm% hmD)
      have hsl := sep_mono (P' := FmpqPolySlot res) (fun _ h => fmpqPolySlotCap_to_slot h)
        (withDom_elim (fperm% hmRel : (WithDom (FmpqPolySlotCap res wsR1.length) dR1 ⋆ _)
          (storeMem mf i64 (arena + 8#64) (BitVec.ofNat 64 ar1.top))))
      have hC : (CaPolyCtxPtrs ctx pool arena st ar1 ⋆ FmpqPolySlot res ⋆ Eq mR)
          (storeMem mf i64 (arena + 8#64) (BitVec.ofNat 64 ar1.top)) := by
        unfold CaPolyCtxPtrs; fperm hsl
      exact wp_ret_store_off hstT ((hQ 0#64 st ar1 [] _ (Or.inl rfl)
        ⟨hwf, PoolState.Extends.refl st, har1, hExt1⟩).2 rfl
        (fperm% (qp_eq_to_R hRmR (fperm% hC : (_ ⋆ Eq mR) _)))))
    (fun Jaf hJaf => ?_)
  refine ca_wp_jnz_nz (fun _ => hJaf () m3 rfl) fun hgNe' => ?_
  refine ca_wp_jnz_nz (fun _ => hJaf () m3 rfl) fun hsNe' => ?_
  simp only [hgNe', hsNe', ↓reduceIte, hlbNat, hlb1N] at hm3
  have hm3X : (CaPolyCtxPtrs ctx pool arena st arT2 ⋆ WithDom (FmpqPolySlotCap gP csB.length) dG ⋆
      WithDom (FmpqPolySlotCap sP (csB.length + 1)) dS ⋆
      (fun mX => FmpqPolyReads st mX a A ∧ FmpqPolyReads st mX b B ∧
        (MemDom ar1.retired ⋆ WithDom (FmpqPolySlotCap res wsR1.length) dR1 ⋆ Eq mR) mX)) m3 := by
    have h1 : ((CaPolyCtxPtrs ctx pool arena st arT2 ⋆
                WithDom (FmpqPolySlotCap gP csB.length) dG ⋆
        WithDom (FmpqPolySlotCap sP (csB.length + 1)) dS) ⋆
        ((MemDom ar1.retired ⋆ WithDom (FmpqPolySlotCap res wsR1.length) dR1) ⋆ Eq mR)) m3 := by
      unfold CaPolyCtxPtrs; dsimp only [Rf] at hm3; fperm hm3
    rcases sep_iff.mp h1 with ⟨mA, mB, rfl, hd, hA', hB'⟩
    rcases sep_iff.mp hB' with ⟨mC, mR', rfl, hdC, hC, rfl⟩
    exact sep_iff.mpr ⟨mA, mC.union mR, rfl, hd, hA',
      ⟨FmpqPolyReads.mono_mem memSub_union_right hrA,
       FmpqPolyReads.mono_mem memSub_union_right hrB,
       by have := sep_iff.mpr ⟨mC, mR, rfl, hdC, hC, rfl⟩; fperm this⟩⟩
  refine wp_call_spec hXgcd ?_; dsimp only [vals, Arg.val]
  refine ⟨pool, arena, st, arT2, A, B, csB.length, csB.length + 1, dG, dS, _,
    rfl, hgNe', hsNe', hwf, harT2, hAne, hBne, hPlB ▸ Nat.min_le_right _ _,
    hPlB ▸ Nat.le_refl _, hm3X, ?_⟩
  dsimp only; intro _ stX mX _ hwfX hExt0X
  constructor
  · intro hrcX G S T hxgcd hmX; subst hrcX; fsteps_straight; refine ca_wp_jnz_f rfl ?_
    refine wp_join_state0 (α := Unit) (fun _ mf => mf = mX)
      (fun _ _ mf hmf => by
        subst hmf
        have h1 := qp_xgcd_atCap_to_slot
          (fperm% hmX : (WithDom (FmpqPolyAtCap stX gP G csB.length) dG ⋆ _) mf)
        have h2 := qp_xgcd_atCap_to_slot
          (fperm% h1 : (WithDom (FmpqPolyAtCap stX sP S (csB.length + 1)) dS ⋆ _) mf)
        obtain ⟨hstT, hret⟩ := hFailRel (mF := mf) hwfX hExt0X
          (by unfold CaPolyCtxPtrs at h2; fperm h2)
        exact wp_ret_store_off hstT hret)
      (fun Jng hJng => ?_)
    obtain ⟨csG, denG, cG, hdG, hsG, tailG, _, _, _, _, hPG, _, hlenG, halG, hltG,
      hdenGL, hddG, _, hflatG⟩ := fmpqPolyAtCap_withDom_unpack
        (fperm% hmX : (WithDom (FmpqPolyAtCap stX gP G csB.length) dG ⋆ _) mX)
    have hmXU := qp_ctxPtrs_unpack
      (by unfold CaPolyCtxPtrs at hmX; unfold FlintPolyCtxPtrs; fperm hmX :
        (FlintPolyCtxPtrs ctx pool arena stX arT2 ⋆ _) mX)
    fsteps_straight; refine wp_ld (loadVal_cell64 (fperm% hflatG)) ?_; fsteps_straight
    fbranch _hglNe1 hglEq1; · fsteps_straight; exact hJng () mX rfl
    have hcsGLe : csG.length ≤ csB.length :=
      hlenG ▸ halG ▸ Nat.le_add_right hsG.length tailG.length
    have hcsGL1 : csG.length = 1 := by
      have := congrArg BitVec.toNat hglEq1
      rw [fk_ofNat_le58 hcsGLe hltG] at this; exact this
    have h0ltCsG : 0 < csG.length := hcsGL1 ▸ Nat.zero_lt_one
    have h0ltHsG : 0 < hsG.length := hlenG.symm ▸ h0ltCsG
    have h0lt : 0 < (hsG ++ tailG).length := by
      rw [List.length_append]; exact Nat.lt_of_lt_of_le h0ltHsG (Nat.le_add_right _ _)
    let hG0 := (hsG ++ tailG)[0]'h0lt
    have hG0Den : BigInt.Denotes stX hG0 (csG.getD 0 0) := by
      dsimp only [hG0]; rw [List.getElem_append_left h0ltHsG, list_getD_lt h0ltCsG]
      exact BigIntListDenotes.getElem hdenGL 0 h0ltHsG h0ltCsG
    fsteps_straight; refine wp_ld (loadVal_cell64 (fperm% hmXU)) ?_; fsteps_straight
    refine wp_ld (loadVal_cell64 (fperm% hflatG)) ?_; fsteps_straight
    refine wp_ld (qp_array64_load_idx (i := 0#64) h0lt (fperm% hflatG)) ?_; fsteps_straight
    refine wp_call_spec hCmp ?_; dsimp only [vals, Arg.val]
    refine ⟨stX, csG.getD 0 0, 1, _, hwfX, hG0Den, BigInt.Denotes.one stX, fperm% hmXU, ?_⟩
    dsimp only; fsteps_straight; fbranch _hc0Ne hc0Eq; · fsteps_straight; exact hJng () mX rfl
    have hc0Val : csG.getD 0 0 = 1 := ca_int_eq_of_cmpInt64_eq_zero hc0Eq
    fsteps_straight; refine wp_ld (loadVal_cell64 (fperm% hmXU)) ?_; fsteps_straight
    refine wp_ld (loadVal_cell64 (fperm% hflatG)) ?_; fsteps_straight
    refine wp_call_spec hCmp ?_; dsimp only [vals, Arg.val]
    refine ⟨stX, (denG : Int), 1, _, hwfX, hddG, BigInt.Denotes.one stX, fperm% hmXU, ?_⟩
    dsimp only; fsteps_straight; fbranch _hdNe hdEq; · fsteps_straight; exact hJng () mX rfl
    have hdVal : (denG : Int) = 1 := ca_int_eq_of_cmpInt64_eq_zero hdEq
    have hG1 : G = qPolyOne := ca_invmod_g_is_one hcsGL1 hc0Val hdVal hPG
    have hneRS : res ≠ sP := qp_xgcd_slot_at_ne (m := mX) (fperm% hmX)
    have hmRem : (CaPolyCtxPtrs ctx pool arena stX arT2 ⋆
        (if res = sP then WithDom (FmpqPolyAtCap stX res S wsR1.length) dR1
         else WithDom (FmpqPolySlotCap res wsR1.length) dR1) ⋆
        (fun mY => (res ≠ sP → FmpqPolyReads stX mY sP S) ∧ FmpqPolyReads stX mY b B ∧
          (MemDom ar1.retired ⋆ WithDom (FmpqPolyAtCap stX gP G csB.length) dG ⋆
           WithDom (FmpqPolyAtCap stX sP S (csB.length + 1)) dS ⋆ Eq mR) mY)) mX := by
      simp only [show (res = sP) ↔ False from iff_false_intro hneRS, ↓reduceIte]
      have h1 : ((CaPolyCtxPtrs ctx pool arena stX arT2 ⋆
          WithDom (FmpqPolySlotCap res wsR1.length) dR1) ⋆
          ((WithDom (FmpqPolyAtCap stX sP S (csB.length + 1)) dS ⋆
            (MemDom ar1.retired ⋆ WithDom (FmpqPolyAtCap stX gP G csB.length) dG)) ⋆
             Eq mR)) mX := fperm% hmX
      rcases sep_iff.mp h1 with ⟨mA, mB, rfl, hd, hA', hB'⟩
      rcases sep_iff.mp hB' with ⟨mC, mR', rfl, hdC, hC, rfl⟩
      rcases sep_iff.mp hC with ⟨mS, mG, rfl, hdSG, hS, hG'⟩
      have hrS : FmpqPolyReads stX ((mS.union mG).union mR) sP S :=
        ⟨mS, memSub_trans (memSub_union_left hdSG) (memSub_union_left hdC),
         fmpqPolyAtCap_to_at hS.1⟩
      have hrB' : FmpqPolyReads stX ((mS.union mG).union mR) b B :=
        FmpqPolyReads.mono_mem memSub_union_right (FmpqPolyReads.mono hExt0X hrB)
      refine sep_iff.mpr ⟨mA, (mS.union mG).union mR, rfl, hd, hA', ⟨fun _ => hrS, hrB', ?_⟩⟩
      have hCR := sep_iff.mpr
        ⟨mS.union mG, mR, rfl, hdC, sep_iff.mpr ⟨mS, mG, rfl, hdSG, hS, hG'⟩, rfl⟩
      fperm hCR
    refine wp_call_spec hRem ?_; dsimp only [vals, Arg.val]
    refine ⟨pool, arena, stX, arT2, S, B, wsR1.length, dR1, _, hwfX, harT2, hBne, hmRem, ?_⟩
    dsimp only; intro _ stF arF alRF dRF Inv mF _ hStepF _ hNoRR
    have hExt0F := PoolState.Extends.trans hExt0X hStepF.2.1
    obtain ⟨h1, h2, h3⟩ := hNoRR (ca_rem_fit (hPlB ▸ hgeLb)); rw [h1, h2, h3]
    constructor
    · intro _ ⟨Qp, hdiv⟩ hmF
      have h1 := qp_xgcd_atCap_to_slot
        (fperm% hmF : (WithDom (FmpqPolyAtCap stX gP G csB.length) dG ⋆ _) mF)
      have h2 := qp_xgcd_atCap_to_slot
        (fperm% h1 : (WithDom (FmpqPolyAtCap stX sP S (csB.length + 1)) dS ⋆ _) mF)
      have hgm := withDom_toMemDom
        (fperm% h2 : (WithDom (FmpqPolySlotCap gP csB.length) dG ⋆ _) mF)
      have hsm := withDom_toMemDom
        (fperm% hgm : (WithDom (FmpqPolySlotCap sP (csB.length + 1)) dS ⋆ _) mF)
      have hmM := memDom_merge (fperm% hsm : (MemDom dG ⋆ MemDom dS ⋆ _) mF)
      obtain ⟨hstT, hmRel⟩ := arena_release_frame (ar0 := ar1) (arF := arT2)
        (dDead := fun k => dG k ∨ dS k) (m := mF) harT2 hE2.1 hE2.2.1 hE2.2.2.1 hC2'
        (by unfold CaPolyCtxPtrs at hmM; fperm hmM)
      have hAt := qp_withDom_atCap_to_at (fperm% hmRel :
        (WithDom (FmpqPolyAtCap stF res Inv wsR1.length) dR1 ⋆ _)
          (storeMem mF i64 (arena + 8#64) (BitVec.ofNat 64 ar1.top)))
      have hC : (CaPolyCtxPtrs ctx pool arena stF ar1 ⋆ FmpqPolyAt stF res Inv ⋆ Eq mR)
          (storeMem mF i64 (arena + 8#64) (BitVec.ofNat 64 ar1.top)) := by
        unfold CaPolyCtxPtrs; fperm hAt
      exact wp_ret_store_off hstT ((hQ 1#64 stF ar1 Inv _ (Or.inr rfl)
        ⟨hStepF.1, hExt0F, har1, hExt1⟩).1 rfl
        (ca_invmod_eval_mul_one hBnorm (hG1 ▸ hxgcd) hdiv)
        (fperm% (qp_eq_to_R hRmR (fperm% hC : (_ ⋆ Eq mR) _))))
    · intro _ hmF
      have h1 := qp_xgcd_atCap_to_slot
        (fperm% hmF : (WithDom (FmpqPolyAtCap stX gP G csB.length) dG ⋆ _) mF)
      have h2 := qp_xgcd_atCap_to_slot
        (fperm% h1 : (WithDom (FmpqPolyAtCap stX sP S (csB.length + 1)) dS ⋆ _) mF)
      obtain ⟨hstT, hret⟩ := hFailRel (mF := mF) hStepF.1 hExt0F
        (by unfold CaPolyCtxPtrs at h2; fperm h2)
      exact wp_ret_store_off hstT hret
  · intro hrcX hmX; subst hrcX; fsteps_straight; refine ca_wp_jnz_t rfl ?_
    obtain ⟨hstT, hret⟩ := hFailRel (mF := mX) hwfX hExt0X
      (by unfold CaPolyCtxPtrs at hmX; fperm hmX)
    exact wp_ret_store_off hstT hret

public section

/-- `fmpq_poly_xgcd(ctx, g, s, 0, a, b) -> {0, 1}` (`fmpqPolyXgcdInvmodReadsSpec`). -/
theorem fmpq_poly_xgcd_invmod_reads_wp (Γ : Env)
    (hZero : Γ.Has "fmpq_poly_zero" fmpqPolyZeroSpec)
    (hOne : Γ.Has "fmpq_poly_one" fmpqPolyOneSpec)
    (hSet : Γ.Has "fmpq_poly_set" fmpqPolySetSpec)
    (hSetCa : Γ.Has "fmpq_poly_set" fmpqPolySetCaFullSpec)
    (hFit : Γ.Has "fmpq_poly_fit_length" fmpqPolyFitLengthSpec)
    (hCan : Γ.Has "fmpq_poly_canonicalise" fmpqPolyCanonicaliseCapSpec)
    (hTemp : Γ.Has "fmpq_poly_alloc_temp" fmpqPolyAllocTempSpec)
    (hDivrem : Γ.Has "fmpq_poly_divrem" fmpqPolyDivremCapSpec)
    (hMul : Γ.Has "fmpq_poly_mul" fmpqPolyMulCapSpec)
    (hSub : Γ.Has "fmpq_poly_sub" fmpqPolySubCapSpec)
    (hScale : Γ.Has "fmpq_poly_scale_frac" fmpqPolyScaleFracSpec) :
    ∀ xs m Q X, fmpqPolyXgcdInvmodReadsSpec xs m Q X → Func.wp Γ fmpq_poly_xgcd.body xs m Q X := by
  rintro ⟨ctx, g, s, t, a, b, ⟨⟩⟩ m Q X
    ⟨pool, arena, st, ar, A, B, allocG, allocS, dG, dS, R,
     ht0, hgNe, hsNe, hwf, harWf, hAne, hBne, hFitG, hFitS, hm, hQ⟩
  subst ht0
  obtain ⟨mH, mR, hmU, hdHR, hH, hrA, hrB, hRmR⟩ := sep_iff.mp hm
  have hmEq : (CaPolyCtxPtrs ctx pool arena st ar ⋆ WithDom (FmpqPolySlotCap g allocG) dG ⋆
      WithDom (FmpqPolySlotCap s allocS) dS ⋆ Eq mR) m :=
    sep_iff.mpr ⟨mH, mR, hmU, hdHR, hH, rfl⟩
  obtain ⟨csA, da, _, _, _, _, _, _, hPA, hPlA, hltA, _, _, _, hldLA, _⟩ := qp_reads_unpack hrA
  obtain ⟨csB, db, _, _, _, _, _, _, hPB, hPlB, hltB, _, _, _, hldLB, _⟩ := qp_reads_unpack hrB
  have hAnorm : qPolyIsNormal A := by rw [hPA]; exact qPolyOfZPoly_isNormal _ _
  have hBnorm : qPolyIsNormal B := by rw [hPB]; exact qPolyOfZPoly_isNormal _ _
  have hlaNat : (BitVec.ofNat 64 csA.length).toNat = csA.length := fk_ofNat58 hltA
  have hlbNat : (BitVec.ofNat 64 csB.length).toNat = csB.length := fk_ofNat58 hltB
  have hlaNe : BitVec.ofNat 64 csA.length ≠ 0#64 := fun h =>
    hAne (List.eq_nil_of_length_eq_zero (by rw [hPlA, ← hlaNat]; exact bv64_eq_zero_toNat h))
  have hlbNe : BitVec.ofNat 64 csB.length ≠ 0#64 := fun h =>
    hBne (List.eq_nil_of_length_eq_zero (by rw [hPlB, ← hlbNat]; exact bv64_eq_zero_toNat h))
  have hctxFlat : (cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool st ⋆
      FlintArenaAt arena ar ⋆ WithDom (FmpqPolySlotCap g allocG) dG ⋆
      WithDom (FmpqPolySlotCap s allocS) dS ⋆ Eq mR) m := by
    unfold CaPolyCtxPtrs at hmEq; fperm hmEq
  change wp Γ Q X (caXgcdHeadSlice ctx g s 0#64 a b
    (fun ar' pl' la' lb' => caXgcdAllocSlice ar' la' lb'
      (fun savedTop r0 r1 r2 s0 s1 s2 t0 t1 t2 qP tmpP =>
        caXgcdInitLoopExpr ctx pl' ar' savedTop g s a b r0 r1 r2 s0 s1 s2 t0 t1 t2 qP tmpP))) m
  unfold caXgcdHeadSlice
  fsteps_straight; refine wp_ld (loadVal_cell64 (fperm% hctxFlat)) ?_; fsteps_straight
  refine wp_ld (loadVal_cell64 (fperm% hctxFlat)) ?_; fsteps_straight
  refine wp_ld (qp_eq_loadVal hldLA (fperm% hctxFlat : (_ ⋆ Eq mR) m)) ?_; fsteps_straight
  refine wp_ld (qp_eq_loadVal hldLB (fperm% hctxFlat : (_ ⋆ Eq mR) m)) ?_; fsteps_straight
  refine wp_join_state0 (α := Unit) (fun _ m0 => m0 = m)
    (fun _ _ _ h => h ▸ ?_) (fun J0 hJ0 => ?_)
  · fsteps_straight
    fbranch hlb0 _hlbNz; · exact absurd hlb0 hlbNe
    fsteps_straight; fbranch hla0 _hlaNz; · exact absurd hla0 hlaNe
    obtain ⟨minl, hminDef⟩ : ∃ x : Nat, x = min csA.length csB.length := ⟨_, rfl⟩
    refine wp_join_state1 (α := BitVec 64) (fun x => x)
      (fun minBv m1 => m1 = m ∧ minBv.toNat = minl)
      (fun _ minBv m1 ⟨hm1, hminEq⟩ => ?_) (fun Jmn hJmn => ?_)
    · subst hm1; fsteps_straight
      refine wp_join_state0 (α := Unit) (fun _ mf1 =>
        (FlintPolyCtxPtrs ctx pool arena st ar ⋆ WithDom (FmpqPolySlotCap g allocG) dG ⋆
         WithDom (FmpqPolySlotCap s allocS) dS ⋆ Eq mR) mf1)
        (fun _ _ mf1 hmf1 => ?_) (fun Jfg hJfg => ?_)
      · fsteps_straight
        refine wp_join_state0 (α := Unit) (fun _ mf2 =>
          (FlintPolyCtxPtrs ctx pool arena st ar ⋆ WithDom (FmpqPolySlotCap g allocG) dG ⋆
           WithDom (FmpqPolySlotCap s allocS) dS ⋆ Eq mR) mf2)
          (fun _ _ mf2 hmf2 => ?_) (fun Jfs hJfs => ?_)
        · fsteps_straight
          refine wp_join_state0 (α := Unit) (fun _ mf3 => mf3 = mf2)
            (fun _ _ _ h => h ▸ ?_) (fun Jft hJft => ?_)
          · exact ca_xgcd_alloc11_wp hTemp hRmR hwf harWf hltA hltB hmf2 hQ
              (fun r0 r1 r2 s0 s1 s2 t0 t1 t2 qP tmpP a11 dR0 dR1 dR2 dS0 dS1 dS2t dT0 dT1 dT2
                dQ dTmp m11 hqn hr2n ha11 hE11 hcovAll hm11 hFailInit =>
                ca_xgcd_init_loop_wp hZero hOne hSet hSetCa hCan hDivrem hMul hSub hScale
                  (cap := csA.length + csB.length + 2) (m11 := m11) hgNe hsNe hqn hr2n hRmR
                  hrA hrB hwf ha11 hE11 hAnorm hBnorm hAne hBne
                  (by rw [hPlA, hPlB]) hFitG hFitS hcovAll hm11 hQ hFailInit)
          · fsteps_straight; refine ca_wp_jnz_f rfl ?_; fsteps_straight; exact hJft () mf2 rfl
        · fsteps_straight; fbranch _hsNz hs0
          · have hU := qp_ctxPtrs_unpack
              (fperm% hmf1 : (FlintPolyCtxPtrs ctx pool arena st ar ⋆ _) mf1)
            obtain ⟨cS0, hdS0, nS0, wsS0, hnS0, hwsS0L, hltS0, hdS0', hflatS⟩ :=
              fmpqPolySlotCap_withDom_unpack
                (fperm% hU : (WithDom (FmpqPolySlotCap s allocS) dS ⋆ _) mf1)
            have hbufS : (WithDom (FmpqPolyBufAt s nS0 hdS0 wsS0) dS ⋆ _) mf1 :=
              fmpqPolyBufAt_withDom_pack (hwsS0L.symm ▸ hnS0) (hwsS0L.symm ▸ hltS0)
                (by simpa [hwsS0L] using hdS0') (by rw [hwsS0L]; fperm hflatS)
            have hlb1N : (BitVec.ofNat 64 csB.length + 1).toNat = csB.length + 1 :=
              ca_add1_toNat hltB
            fsteps_straight; refine wp_call_spec hFit ?_; dsimp only [vals, Arg.val]
            refine ⟨ar, nS0, hdS0, wsS0, dS, _, harWf, fperm% hbufS, ?_⟩
            dsimp only; intro _ ar2 wsS2 dS2 mf2 _ _ _ _ hNoR
            obtain ⟨h1, h2, h3⟩ := hNoR (by rw [hlb1N, hwsS0L, ← hPlB]; exact hFitS)
            rw [h1, h2, h3]
            constructor
            · intro hrcS _ _ _ hmf2; subst hrcS; fsteps_straight; refine ca_wp_jnz_f rfl ?_
              have hsl := withDom_mono_pred (fun _ h => fmpqPolyBufAt_to_slotCap h)
                (fperm% hmf2 : (WithDom (FmpqPolyBufAt s nS0 hdS0 wsS0) dS ⋆ _) mf2)
              rw [hwsS0L] at hsl
              have hC := qp_ctxPtrs_pack (fperm% hsl :
                (cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool st ⋆
                 FlintArenaAt arena ar ⋆ _) mf2)
              fsteps_straight; exact hJfs () mf2 (fperm% hC)
            · intro hrcS _ _ hmf2; subst hrcS; fsteps_straight; refine ca_wp_jnz_t rfl ?_
              have hsl := withDom_mono_pred (fun _ h => fmpqPolyBufAt_to_slotCap h)
                (fperm% hmf2 : (WithDom (FmpqPolyBufAt s nS0 hdS0 wsS0) dS ⋆ _) mf2)
              rw [hwsS0L] at hsl
              have hC : (CaPolyCtxPtrs ctx pool arena st ar ⋆
                         WithDom (FmpqPolySlotCap g allocG) dG ⋆
                  WithDom (FmpqPolySlotCap s allocS) dS ⋆ Eq mR) mf2 := by
                unfold CaPolyCtxPtrs; fperm hsl
              fsteps_straight
              exact (hQ 0#64 st mf2 (Or.inl rfl) hwf (PoolState.Extends.refl st)).2 rfl
                (fperm% (qp_eq_to_R hRmR (fperm% hC : (_ ⋆ Eq mR) mf2)))
          · exact absurd hs0 hsNe
      · fsteps_straight; fbranch _hgNz hg0
        · obtain ⟨cG0, hdG0, nG0, wsG0, hnG0, hwsG0L, hltG0, hdG0', hflatG⟩ :=
            fmpqPolySlotCap_withDom_unpack (fperm% hctxFlat :
              (WithDom (FmpqPolySlotCap g allocG) dG ⋆ _) m1)
          have hbufG : (WithDom (FmpqPolyBufAt g nG0 hdG0 wsG0) dG ⋆ _) m1 :=
            fmpqPolyBufAt_withDom_pack (hwsG0L.symm ▸ hnG0) (hwsG0L.symm ▸ hltG0)
              (by simpa [hwsG0L] using hdG0') (by rw [hwsG0L]; fperm hflatG)
          refine wp_call_spec hFit ?_; dsimp only [vals, Arg.val]
          refine ⟨ar, nG0, hdG0, wsG0, dG, _, harWf, fperm% hbufG, ?_⟩
          dsimp only; intro _ ar1 wsG1 dG1 mf1 _ _ _ _ hNoR
          obtain ⟨h1, h2, h3⟩ := hNoR (by rw [hminEq, hminDef, hwsG0L, ← hPlA, ← hPlB]; exact hFitG)
          rw [h1, h2, h3]
          constructor
          · intro hrcG _ _ _ hmf1; subst hrcG; fsteps_straight; refine ca_wp_jnz_f rfl ?_
            have hsl := withDom_mono_pred (fun _ h => fmpqPolyBufAt_to_slotCap h)
              (fperm% hmf1 : (WithDom (FmpqPolyBufAt g nG0 hdG0 wsG0) dG ⋆ _) mf1)
            rw [hwsG0L] at hsl
            have hC := qp_ctxPtrs_pack (fperm% hsl :
              (cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool st ⋆
               FlintArenaAt arena ar ⋆ _) mf1)
            fsteps_straight; exact hJfg () mf1 (fperm% hC)
          · intro hrcG _ _ hmf1; subst hrcG; fsteps_straight; refine ca_wp_jnz_t rfl ?_
            have hsl := withDom_mono_pred (fun _ h => fmpqPolyBufAt_to_slotCap h)
              (fperm% hmf1 : (WithDom (FmpqPolyBufAt g nG0 hdG0 wsG0) dG ⋆ _) mf1)
            rw [hwsG0L] at hsl
            have hC : (CaPolyCtxPtrs ctx pool arena st ar ⋆ WithDom (FmpqPolySlotCap g allocG) dG ⋆
                WithDom (FmpqPolySlotCap s allocS) dS ⋆ Eq mR) mf1 := by
              unfold CaPolyCtxPtrs; fperm hsl
            fsteps_straight
            exact (hQ 0#64 st mf1 (Or.inl rfl) hwf (PoolState.Extends.refl st)).2 rfl
              (fperm% (qp_eq_to_R hRmR (fperm% hC : (_ ⋆ Eq mR) mf1)))
        · exact absurd hg0 hgNe
    · fsteps_straight; fbranch hlt hge
      · fsteps_straight; rw [hlaNat, hlbNat] at hlt
        exact hJmn _ _ ⟨rfl, by rw [hlaNat, hminDef, Nat.min_eq_left (Nat.le_of_lt hlt)]⟩
      · fsteps_straight; rw [hlaNat, hlbNat] at hge
        exact hJmn _ _ ⟨rfl, by rw [hlbNat, hminDef, Nat.min_eq_right hge]⟩
  · fsteps_straight; fbranch hla0 _hlaNz; · exact absurd hla0 hlaNe
    fsteps_straight; exact hJ0 () m rfl

/-- `fmpq_poly_invmod(ctx, res, a, b) -> {0, 1}` (`CaDeps.fmpqPolyInvmodSpec`, unconditional). -/
theorem fmpq_poly_invmod_ca_wp (Γ : Env)
    (hZero : Γ.Has "fmpq_poly_zero" fmpqPolyZeroSpec)
    (hFit : Γ.Has "fmpq_poly_fit_length" fmpqPolyFitLengthSpec)
    (hTemp : Γ.Has "fmpq_poly_alloc_temp" fmpqPolyAllocTempSpec)
    (hXgcd : Γ.Has "fmpq_poly_xgcd" fmpqPolyXgcdInvmodReadsSpec)
    (hCmp : Γ.Has "bi_cmp" biCmpSpec)
    (hRem : Γ.Has "fmpq_poly_rem" fmpqPolyRemCapReadsSpec) :
    ∀ xs m Q X, CaDeps.fmpqPolyInvmodSpec xs m Q X → Func.wp Γ fmpq_poly_invmod.body xs m Q X := by
  rintro ⟨ctx, res, a, b, ⟨⟩⟩ m Q X ⟨pool, arena, st, ar, A, B, R, hwf, harWf, hBne, hm, hQ⟩
  obtain ⟨mH, mR, hmU, hdHR, hH, hrA, hrB, hRmR⟩ := sep_iff.mp hm
  have hmEq : (CaPolyCtxPtrs ctx pool arena st ar ⋆ FmpqPolySlot res ⋆ Eq mR) m :=
    sep_iff.mpr ⟨mH, mR, hmU, hdHR, hH, rfl⟩
  obtain ⟨dRes, hmD⟩ := withDom_intro
    (fperm% hmEq : (FmpqPolySlot res ⋆ _) m)
  obtain ⟨allocR, hmCap⟩ := qp_slot_withDom_to_cap hmD
  obtain ⟨csA, da, _, _, _, _, _, _, hPA, hPlA, hltA, _, _, _, hldLA, _⟩ := qp_reads_unpack hrA
  obtain ⟨csB, db, _, _, _, _, _, _, hPB, hPlB, hltB, _, _, _, hldLB, _⟩ := qp_reads_unpack hrB
  have hBnorm : qPolyIsNormal B := by rw [hPB]; exact qPolyOfZPoly_isNormal _ _
  have hlbNat : (BitVec.ofNat 64 csB.length).toNat = csB.length := fk_ofNat58 hltB
  have hlbNe : BitVec.ofNat 64 csB.length ≠ 0#64 := fun h =>
    hBne (List.eq_nil_of_length_eq_zero (by rw [hPlB, ← hlbNat]; exact bv64_eq_zero_toNat h))
  change wp Γ Q X (caInvmodHeadSlice ctx res a b
    (fun ar' lb' => caInvmodAfterFitSub ctx res a b ar' lb')) m
  unfold caInvmodHeadSlice
  fsteps_straight; refine wp_ld (qp_eq_loadVal hldLB (fperm% hmCap : (_ ⋆ Eq mR) m)) ?_
  fsteps_straight; fbranch hlb0 _hlbNz; · exact absurd hlb0 hlbNe
  fsteps_straight; refine wp_ld (qp_eq_loadVal hldLB (fperm% hmCap : (_ ⋆ Eq mR) m)) ?_
  fsteps_straight; fbranch hlb1 hlbGt1
  · have hB1 : B.length = 1 := by
      have := congrArg BitVec.toNat hlb1; rw [hlbNat] at this; rw [hPlB]; exact this
    refine wp_call_spec hZero ?_; dsimp only [vals, Arg.val]
    refine ⟨st, allocR, dRes, _, hwf, fperm% hmCap, ?_⟩
    dsimp only; intro m1 hm1; fsteps_straight
    have h1 := qp_withDom_atCap_to_at
      (fperm% hm1 : (WithDom (FmpqPolyAtCap st res qPolyZero allocR) dRes ⋆ _) m1)
    exact (hQ 1#64 st ar qPolyZero m1 (Or.inr rfl)
      ⟨hwf, PoolState.Extends.refl st, harWf, ArenaState.Extends.refl ar⟩).1 rfl
      (fun z hz => False.elim (ca_invmod_deg0_vacuous hBnorm hB1 z hz))
      (fperm% (qp_eq_to_R hRmR (fperm% h1 : (_ ⋆ Eq mR) m1)))
  fsteps_straight; refine wp_ld (qp_eq_loadVal hldLA (fperm% hmCap : (_ ⋆ Eq mR) m)) ?_
  fsteps_straight; fbranch hla0 hlaNz
  · fsteps_straight; exact (hQ 0#64 st ar [] m (Or.inl rfl)
      ⟨hwf, PoolState.Extends.refl st, harWf, ArenaState.Extends.refl ar⟩).2 rfl
      (qp_eq_to_R hRmR hmEq)
  have hBpos : 1 ≤ csB.length := Nat.pos_of_ne_zero (fun h => hlbNe (by rw [h]))
  have hAne : A ≠ [] := fun h => hlaNz (by rw [h] at hPlA; simp at hPlA; rw [← hPlA]; rfl)
  have hmCtx : (cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool st ⋆
      FlintArenaAt arena ar ⋆ WithDom (FmpqPolySlotCap res allocR) dRes ⋆ Eq mR) m := by
    unfold CaPolyCtxPtrs at hmCap; fperm hmCap
  obtain ⟨cR0, hdR0, nR0, wsR0, hnR0, hwsR0L, hltR0, hdR0', hflatR⟩ :=
    fmpqPolySlotCap_withDom_unpack
      (fperm% hmCtx : (WithDom (FmpqPolySlotCap res allocR) dRes ⋆ _) m)
  have hbufR : (WithDom (FmpqPolyBufAt res nR0 hdR0 wsR0) dRes ⋆ _) m :=
    fmpqPolyBufAt_withDom_pack (hwsR0L.symm ▸ hnR0) (hwsR0L.symm ▸ hltR0)
      (by simpa [hwsR0L] using hdR0') (by rw [hwsR0L]; fperm hflatR)
  fsteps_straight; refine wp_ld (loadVal_cell64 (fperm% hmCtx)) ?_; fsteps_straight
  refine wp_ld (qp_eq_loadVal hldLB (fperm% hmCap : (_ ⋆ Eq mR) m)) ?_; fsteps_straight
  refine wp_call_spec hFit ?_; dsimp only [vals, Arg.val]
  refine ⟨ar, nR0, hdR0, wsR0, dRes, _, harWf, fperm% hbufR, ?_⟩
  dsimp only; intro _ ar1 wsR1 dR1 mFit _ har1 hExt1 _ _
  constructor
  · intro hrcF _ hgeLb _ hmFit; subst hrcF; fsteps_straight; refine ca_wp_jnz_f rfl ?_
    rw [hlbNat] at hgeLb
    have hslot1 := withDom_mono_pred (fun _ h => fmpqPolyBufAt_to_slotCap h)
      (fperm% hmFit : (WithDom (FmpqPolyBufAt res nR0 hdR0 wsR1) dR1 ⋆ _) mFit)
    exact ca_invmod_after_fit_wp hTemp hXgcd hCmp hRem hRmR hrA hrB hwf har1 hExt1
      hBnorm hAne hBne hPlB hltB hBpos hgeLb (fperm% hslot1) hQ
  · intro hrcF _ _ hmFit; subst hrcF; fsteps_straight; refine ca_wp_jnz_t rfl ?_
    have hsl := sep_mono (P' := FmpqPolySlot res) (fun _ h => fmpqPolySlotCap_to_slot h)
      (withDom_elim (withDom_mono_pred (fun _ h => fmpqPolyBufAt_to_slotCap h)
        (fperm% hmFit : (WithDom (FmpqPolyBufAt res nR0 hdR0 wsR0) dRes ⋆ _) mFit)))
    have hC : (CaPolyCtxPtrs ctx pool arena st ar ⋆ FmpqPolySlot res ⋆ Eq mR) mFit := by
      unfold CaPolyCtxPtrs; fperm hsl
    fsteps_straight
    exact (hQ 0#64 st ar [] mFit (Or.inl rfl)
      ⟨hwf, PoolState.Extends.refl st, harWf, ArenaState.Extends.refl ar⟩).2 rfl
      (qp_eq_to_R hRmR (fperm% hC : (_ ⋆ Eq mR) mFit))

/-! ## 2. `#assert_std3` Soundness Checks (All `12` `CaDeps` Deliverables + Helpers) -/

#assert_std3 fmpqPolyCanon_le_ca
#assert_std3 fmpqPolyZero_le_ca
#assert_std3 fmpqPolyOne_le_ca
#assert_std3 fmpq_poly_equal_ca_wp
#assert_std3 fmpq_poly_set_ca_full_wp
#assert_std3 fmpq_poly_set_ca_wp
#assert_std3 fmpq_poly_make_monic_ca_wp
#assert_std3 fmpq_poly_neg_ca_wp
#assert_std3 fmpq_poly_add_ca_wp
#assert_std3 fmpq_poly_sub_ca_wp
#assert_std3 fmpq_poly_mul_ca_wp
#assert_std3 fmpq_poly_divrem_nullq_ca_wp
#assert_std3 fmpq_poly_rem_cap_reads_wp
#assert_std3 fmpq_poly_rem_ca_wp
#assert_std3 fmpq_poly_xgcd_invmod_reads_wp
#assert_std3 fmpq_poly_invmod_ca_wp

end

end LeanQbe.T.Examples.Flint.Proofs
