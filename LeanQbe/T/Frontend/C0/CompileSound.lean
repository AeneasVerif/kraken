/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Frontend.C0.LowerBase
public import LeanQbe.T.Frontend.C0.ToFlat
public import LeanQbe.T.LeanLCNF.LExprSem
import LeanQbe.T.WPLemmas
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.FrameCalc.HeadRules
import LeanQbe.T.Logic.FrameCalc.Std.Bytes
import LeanQbe.T.Logic.FrameCalc.Std.Cell

/-!
# C0 / C++0 `.memOnly` Stack-Local Lowering & Frontend Soundness (`Frontend/C0/CompileSound`)

End-to-end `<= std3` frontend soundness theorems for SA-2 `.memOnly` local struct/class/array
lowering onto verified `Expr.stackalloc` (`0` `LeanQbe/Claims/*` diff, `0` `unsafe`, `0` `sorry`):

1. **`emitZeroMemStraight_wp`, `emitZeroMemLoop_wp`, & `emitZeroMemLExpr_wp`**:
   universal separation-logic soundness of `C0.Lower`'s `.memOnly` zero-initialization builder
   `emitZeroMemLExpr` over any `size < 2 ^ 31` and any arbitrary caller/enclosing memory frame
   `R : Mem 64 → Prop`, transforming uninitialized stack bytes `(R ⋆ bytes p bs) m`
   (`bs.length = size`) into `(R ⋆ bytes p (List.replicate size 0)) m_zero` while preserving `R`
   completely untouched.
2. **`memOnly_frame_non_alias` & `reclaim_memOnly_frame`**:
   proves spatial frame-disjointness / non-aliasing of the freshly allocated `.memOnly` stack
   region `[p, p + size)` against every mapped caller cell (`loadVal m_caller i8 q = some v →
   p + BitVec.ofNat 64 i ≠ q`) and automatic stack deallocation on both function return (`.ret`)
   and lexical block exit (`.jump doneLbl`).
3. **`memOnly_stackalloc_zero_wp`**:
   full named-SSA weakest-precondition rule for the lowered `.memOnly` declaration skeleton
   `LExpr.stackalloc size align ptr doneLbl outs (emitZeroMemLExpr ... body).1 k`.
4. **`promoteExitCalls_wp`, `lFnToTFlatFn_sound`, & `lModuleToTFlatFns_sound`**:
   connects lowered C0 / C++0 `LFn`s and `LModule`s through exit-call promotion, scope-checked
   `lExprToTFlat`, and `TFlat.wfCheck` directly to `Func.wp` and `Fn.Wf` (`<= std3`).
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Frontend.C0

open Std Std.ExtHashMap
open LeanQbe.T

/-! ## 1. Single-Step Zero-Store Framing & Pointer Stability Helpers -/

private theorem lArg_eval_preserved {ptr : LArg} {ρ ρ' : VEnv} {p : BitVec 64} {bound : Nat}
    (heval : LArg.eval ρ i64 ptr = some p)
    (hvar : ∀ id ty, ptr = .var id ty → id < bound)
    (heq : ∀ i < bound, ρ' i = ρ i) :
    LArg.eval ρ' i64 ptr = some p := by
  cases ptr with
  | imm t v => exact heval
  | var id ty =>
    have hlt := hvar id ty rfl
    dsimp only [LArg.eval, VEnv.get] at heval ⊢
    rw [heq id hlt]
    exact heval

private theorem store_zero_width_step {w : Nat} {addr : BitVec 64} {slice : List UInt8}
    {Frame : Mem 64 → Prop} {m : Mem 64}
    (hw : w = 8 ∨ w = 4 ∨ w = 2 ∨ w = 1)
    (hlen : slice.length = w)
    (hm : (bytes addr slice ⋆ Frame) m) :
    storeOk m (.bits (8 * w)) addr ∧
      (bytes addr (List.replicate w (0 : UInt8)) ⋆ Frame)
        (storeMem m (.bits (8 * w)) addr (0#(8 * w))) := by
  rcases hw with rfl | rfl | rfl | rfl
  · have hrep : Int.toBytes 8 (BitVec.ofInt 64 (Int.ofBytes slice)).toInt = slice :=
      FC.toBytes_ofInt_ofBytes 64 8 rfl hlen
    have hm' : (Eq ((Int.toBytes (Ty.bits 64).bytes
        (BitVec.ofInt 64 (Int.ofBytes slice)).toInt).At addr) ⋆ Frame) m := by
      show (bytes addr (Int.toBytes 8 (BitVec.ofInt 64 (Int.ofBytes slice)).toInt) ⋆ Frame) m
      rwa [hrep]
    obtain ⟨hok, hst⟩ := store_toBytes_bits (0#64) rfl (by decide) hm'
    exact ⟨hok, hst⟩
  · have hrep : Int.toBytes 4 (BitVec.ofInt 32 (Int.ofBytes slice)).toInt = slice :=
      FC.toBytes_ofInt_ofBytes 32 4 rfl hlen
    have hm' : (Eq ((Int.toBytes (Ty.bits 32).bytes
        (BitVec.ofInt 32 (Int.ofBytes slice)).toInt).At addr) ⋆ Frame) m := by
      show (bytes addr (Int.toBytes 4 (BitVec.ofInt 32 (Int.ofBytes slice)).toInt) ⋆ Frame) m
      rwa [hrep]
    obtain ⟨hok, hst⟩ := store_toBytes_bits (0#32) rfl (by decide) hm'
    exact ⟨hok, hst⟩
  · have hrep : Int.toBytes 2 (BitVec.ofInt 16 (Int.ofBytes slice)).toInt = slice :=
      FC.toBytes_ofInt_ofBytes 16 2 rfl hlen
    have hm' : (Eq ((Int.toBytes (Ty.bits 16).bytes
        (BitVec.ofInt 16 (Int.ofBytes slice)).toInt).At addr) ⋆ Frame) m := by
      show (bytes addr (Int.toBytes 2 (BitVec.ofInt 16 (Int.ofBytes slice)).toInt) ⋆ Frame) m
      rwa [hrep]
    obtain ⟨hok, hst⟩ := store_toBytes_bits (0#16) rfl (by decide) hm'
    exact ⟨hok, hst⟩
  · have hrep : Int.toBytes 1 (BitVec.ofInt 8 (Int.ofBytes slice)).toInt = slice :=
      FC.toBytes_ofInt_ofBytes 8 1 rfl hlen
    have hm' : (Eq ((Int.toBytes (Ty.bits 8).bytes
        (BitVec.ofInt 8 (Int.ofBytes slice)).toInt).At addr) ⋆ Frame) m := by
      show (bytes addr (Int.toBytes 1 (BitVec.ofInt 8 (Int.ofBytes slice)).toInt) ⋆ Frame) m
      rwa [hrep]
    obtain ⟨hok, hst⟩ := store_toBytes_bits (0#8) rfl (by decide) hm'
    exact ⟨hok, hst⟩

private theorem tyDecEq_self : ∀ u : Ty, tyDecEq u u = isTrue rfl
  | .bool => rfl
  | .bits _ => by dsimp only [tyDecEq]; simp
  | .float _ => by dsimp only [tyDecEq]; simp
  | .pair x y => by dsimp only [tyDecEq]; rw [tyDecEq_self x, tyDecEq_self y]

private theorem venv_get_set_self (ρ : VEnv) (id : Nat) (t : Ty) (v : Val t) :
    (ρ.set id t v).get id t = some v := by
  dsimp only [VEnv.get, VEnv.set]
  simp only [↓reduceIte]
  cases t with
  | bool => rfl
  | bits _ => dsimp only [castTy]; simp
  | float _ => dsimp only [castTy]; simp
  | pair a b => dsimp only [castTy]; rw [tyDecEq_self a, tyDecEq_self b]

private theorem replicate_append_eq {α : Type} :
    ∀ (a b : Nat) (x : α), List.replicate a x ++ List.replicate b x = List.replicate (a + b) x
  | 0, b, _ => by simp
  | a + 1, b, x => by simp [List.replicate_succ, replicate_append_eq a b x, Nat.succ_add]

private theorem jenv_get_set_self_c0 (J : JEnv) (lid : Nat) (ts : List Ty) (k : Cont ts) :
    (J.set lid ts k).get lid ts = some k := by
  dsimp only [JEnv.get, JEnv.set, castListTy]
  simp only [↓reduceIte]
  cases h : listTyDecEq ts ts with
  | isFalse hne => exact absurd rfl hne
  | isTrue heq =>
    have hr : heq = rfl := rfl
    rw [hr]

/-! ## 2. Universal Separation-Logic Soundness of `emitZeroMemLExpr` -/

/-- Straight-line zero-init soundness (`size ≤ 256`): overwrites `[p + off, p + off + rem)`
with `List.replicate rem 0` while preserving arbitrary caller/outer frame `R` untouched. -/
theorem emitZeroMemStraight_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    (ptr : LArg) (off rem nextVar : Nat) (k : LExpr)
    {ρ : VEnv} {J : JEnv} {p : BitVec 64} {bs : List UInt8} {R : Mem 64 → Prop} {m : Mem 64}
    (hfit : rem ≤ 2 ^ 64)
    (hptr : LArg.eval ρ i64 ptr = some p)
    (hvar : ∀ id ty, ptr = .var id ty → id < nextVar)
    (hlen : bs.length = rem)
    (hm : (R ⋆ bytes (p + BitVec.ofNat 64 off) bs) m)
    (hk : ∀ ρ' m_z,
      (∀ i < nextVar, ρ' i = ρ i) →
      (R ⋆ bytes (p + BitVec.ofNat 64 off) (List.replicate rem (0 : UInt8))) m_z →
      LExpr.wp Γ Q X k ρ' J m_z) :
    LExpr.wp Γ Q X (emitZeroMemStraight ptr off rem nextVar k).1 ρ J m := by
  induction rem using Nat.strongRecOn generalizing off nextVar ρ bs R m with
  | ind rem ih =>
    rw [emitZeroMemStraight.eq_1]
    split
    · rename_i h0
      subst h0
      have hbs : bs = [] := List.eq_nil_of_length_eq_zero hlen
      subst hbs
      exact hk ρ m (fun _ _ => rfl) hm
    · rename_i hne0
      have hw_cases :
          (zeroStepWidth rem = 8 ∧ 8 ≤ rem) ∨
          (zeroStepWidth rem = 4 ∧ 4 ≤ rem) ∨
          (zeroStepWidth rem = 2 ∧ 2 ≤ rem) ∨
          (zeroStepWidth rem = 1 ∧ 1 ≤ rem) := by
        dsimp only [zeroStepWidth]
        by_cases h8 : 8 ≤ rem
        · exact Or.inl ⟨by simp [h8], h8⟩
        · by_cases h4 : 4 ≤ rem
          · exact Or.inr (Or.inl ⟨by simp [h8, h4], h4⟩)
          · by_cases h2 : 2 ≤ rem
            · exact Or.inr (Or.inr (Or.inl ⟨by simp [h8, h4, h2], h2⟩))
            · exact Or.inr (Or.inr (Or.inr ⟨by simp [h8, h4, h2], by omega⟩))
      have hw_le : zeroStepWidth rem ≤ rem := by
        rcases hw_cases with ⟨hw_eq, h⟩ | ⟨hw_eq, h⟩ | ⟨hw_eq, h⟩ | ⟨hw_eq, h⟩ <;>
          rw [hw_eq] <;> exact h
      have hw_pos : 0 < zeroStepWidth rem := by
        rcases hw_cases with ⟨hw_eq, _⟩ | ⟨hw_eq, _⟩ | ⟨hw_eq, _⟩ | ⟨hw_eq, _⟩ <;>
          rw [hw_eq] <;> decide
      have hw_lt : rem - zeroStepWidth rem < rem := Nat.sub_lt (by omega) hw_pos
      have hw_set :
          zeroStepWidth rem = 8 ∨ zeroStepWidth rem = 4 ∨
          zeroStepWidth rem = 2 ∨ zeroStepWidth rem = 1 := by
        rcases hw_cases with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (Or.inl h))
        · exact Or.inr (Or.inr (Or.inr h))
      let w := zeroStepWidth rem
      let addrBv := p + BitVec.ofNat 64 off
      have hsplit_eq : bytes addrBv bs =
          (bytes addrBv (bs.take w) ⋆ bytes (addrBv + BitVec.ofNat 64 w) (bs.drop w)) :=
        FC.bytes_prefix addrBv bs w (by rw [hlen]; exact hw_le) (by rw [hlen]; exact hfit)
      have hm_split : (bytes addrBv (bs.take w) ⋆
          (R ⋆ bytes (addrBv + BitVec.ofNat 64 w) (bs.drop w))) m := by
        have h1 : (R ⋆ (bytes addrBv (bs.take w) ⋆
            bytes (addrBv + BitVec.ofNat 64 w) (bs.drop w))) m := by
          refine Std.ExtHashMap.sep_mono (fun _ h => h) (fun m' hb => ?_) hm
          rwa [hsplit_eq] at hb
        exact sep_cast h1 (by ac_rfl)
      have htake_len : (bs.take w).length = w :=
        List.length_take_of_le (by rw [hlen]; exact hw_le)
      have hdrop_len : (bs.drop w).length = rem - w := by rw [List.length_drop, hlen]
      obtain ⟨hok, hst⟩ := store_zero_width_step hw_set htake_len hm_split
      have haddr_add : addrBv + BitVec.ofNat 64 w = p + BitVec.ofNat 64 (off + w) := by
        dsimp only [addrBv]
        rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      have hst_next : ((R ⋆ bytes addrBv (List.replicate w (0 : UInt8))) ⋆
          bytes (p + BitVec.ofNat 64 (off + w)) (bs.drop w))
          (storeMem m (.bits (8 * w)) addrBv (0#(8 * w))) := by
        rw [← haddr_add]
        exact sep_cast hst (by ac_rfl)
      have mergeZeros : ∀ m_end,
          ((R ⋆ bytes addrBv (List.replicate w (0 : UInt8))) ⋆
            bytes (p + BitVec.ofNat 64 (off + w)) (List.replicate (rem - w) (0 : UInt8))) m_end →
          (R ⋆ bytes addrBv (List.replicate rem (0 : UInt8))) m_end := by
        intro m_end hme
        rw [← haddr_add] at hme
        have hme' : (R ⋆ (bytes addrBv (List.replicate w (0 : UInt8)) ⋆
            bytes (addrBv + BitVec.ofNat 64 w) (List.replicate (rem - w) (0 : UInt8)))) m_end :=
          sep_cast hme (by ac_rfl)
        refine Std.ExtHashMap.sep_mono (fun _ h => h) (fun m' hb => ?_) hme'
        have hmrg := FC.bytes_append_imp_len addrBv (List.replicate w (0 : UInt8))
          (List.replicate (rem - w) (0 : UInt8)) w List.length_replicate
          (by simp [List.length_replicate]; omega) m' hb
        have hrep_eq : List.replicate w (0 : UInt8) ++ List.replicate (rem - w) (0 : UInt8) =
            List.replicate rem (0 : UInt8) := by
          rw [replicate_append_eq, Nat.add_sub_of_le hw_le]
        rwa [hrep_eq] at hmrg
      by_cases hoff0 : off == 0
      · have hoff : off = 0 := beq_iff_eq.mp hoff0
        have haddr0 : addrBv = p := by dsimp only [addrBv]; rw [hoff]; simp
        simp only [hoff0, ↓reduceIte]
        have hih := ih (rem - w) hw_lt (off + w) nextVar (by omega) hptr hvar hdrop_len hst_next
          (fun ρ' m_z hρ' hmz => hk ρ' m_z hρ' (mergeZeros m_z hmz))
        dsimp only [w] at hok hih
        rcases hw_set with hw8 | hw4 | hw2 | hw1
        · rw [hw8] at hok hih ⊢
          exact ⟨0#64, p, rfl, hptr, haddr0 ▸ hok, haddr0 ▸ hih⟩
        · rw [hw4] at hok hih ⊢
          exact ⟨0#32, p, rfl, hptr, haddr0 ▸ hok, haddr0 ▸ hih⟩
        · rw [hw2] at hok hih ⊢
          exact ⟨0#16, p, rfl, hptr, haddr0 ▸ hok, haddr0 ▸ hih⟩
        · rw [hw1] at hok hih ⊢
          exact ⟨0#8, p, rfl, hptr, haddr0 ▸ hok, haddr0 ▸ hih⟩
      · simp only [hoff0, Bool.false_eq_true, ↓reduceIte]
        refine ⟨rfl, (p, BitVec.ofNat 64 off, ()), ?_, ?_⟩
        · dsimp only [evalArgs]
          rw [hptr]; rfl
        · dsimp only [OpCode.wp, lift2, VEnv.bind]
          let ρ1 := ρ.set nextVar i64 addrBv
          have hρ1_below : ∀ i < nextVar, ρ1 i = ρ i := by
            intro i hi
            dsimp only [ρ1, VEnv.set]
            have hne : i ≠ nextVar := Nat.ne_of_lt hi
            simp [hne]
          have hptr1 : LArg.eval ρ1 i64 ptr = some p :=
            lArg_eval_preserved hptr hvar hρ1_below
          have hvar1 : ∀ id ty, ptr = .var id ty → id < nextVar + 1 :=
            fun id ty hp => Nat.lt_succ_of_lt (hvar id ty hp)
          have haddr_eval : LArg.eval ρ1 i64 (.var nextVar i64) = some addrBv := by
            dsimp only [LArg.eval]
            simp only [↓reduceIte]
            exact venv_get_set_self ρ nextVar i64 addrBv
          have hih := ih (rem - w) hw_lt (off + w) (nextVar + 1) (by omega) hptr1 hvar1
            hdrop_len hst_next
            (fun ρ' m_z hρ' hmz =>
              hk ρ' m_z
                (fun i hi => (hρ' i (Nat.lt_succ_of_lt hi)).trans (hρ1_below i hi))
                (mergeZeros m_z hmz))
          dsimp only [w] at hok hih
          rcases hw_set with hw8 | hw4 | hw2 | hw1
          · rw [hw8] at hok hih ⊢
            exact ⟨0#64, addrBv, rfl, haddr_eval, hok, hih⟩
          · rw [hw4] at hok hih ⊢
            exact ⟨0#32, addrBv, rfl, haddr_eval, hok, hih⟩
          · rw [hw2] at hok hih ⊢
            exact ⟨0#16, addrBv, rfl, haddr_eval, hok, hih⟩
          · rw [hw1] at hok hih ⊢
            exact ⟨0#8, addrBv, rfl, haddr_eval, hok, hih⟩

/-- Loop zero-initialization soundness (`size > 256`): overwrites `[p, p + size)` byte-by-byte with
`List.replicate size 0` while preserving arbitrary caller/outer frame `R` untouched. -/
theorem emitZeroMemLoop_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    (ptr : LArg) (size nextVar nextLbl : Nat) (k : LExpr)
    {ρ : VEnv} {J : JEnv} {p : BitVec 64} {bs : List UInt8} {R : Mem 64 → Prop} {m : Mem 64}
    (hfit : size < 2 ^ 31)
    (hptr : LArg.eval ρ i64 ptr = some p)
    (hvar : ∀ id ty, ptr = .var id ty → id < nextVar)
    (hlen : bs.length = size)
    (hm : (R ⋆ bytes p bs) m)
    (hk : ∀ ρ' J' m_z,
      (∀ i < nextVar, ρ' i = ρ i) →
      (∀ l < nextLbl, J' l = J l) →
      (R ⋆ bytes p (List.replicate size (0 : UInt8))) m_z →
      LExpr.wp Γ Q X k ρ' J' m_z) :
    LExpr.wp Γ Q X (emitZeroMemLoop ptr size nextVar nextLbl k).1 ρ J m := by
  dsimp only [emitZeroMemLoop, LExpr.wp, LExpr.closed, lBlockIds, lBlockSig, List.map, JEnv.bind]
  intro ⟨Jlp, ()⟩ ⟨hclosed, _⟩
  have hfit64 : size ≤ 2 ^ 64 := Nat.le_of_lt (Nat.lt_trans hfit (by decide))
  have hsz_toNat : (BitVec.ofNat 64 size).toNat = size := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans hfit (by decide))]
  have hstep : ∀ (rem : Nat) (idx : BitVec 64) (m_cur : Mem 64),
      rem = size - idx.toNat →
      idx.toNat ≤ size →
      ((R ⋆ bytes p (List.replicate idx.toNat (0 : UInt8))) ⋆
        bytes (p + idx) (bs.drop idx.toNat)) m_cur →
      Jlp (idx, ()) m_cur := by
    intro rem
    induction rem with
    | zero =>
      intro idx m_cur hrem hle hm_cur
      have hidx_eq : idx.toNat = size := by omega
      apply hclosed (idx, ()) m_cur
      dsimp only [LExpr.wp, VEnv.bind]
      let ρi := ρ.set nextVar i64 idx
      have hvi : LArg.eval ρi i64 (.var nextVar i64) = some idx := by
        dsimp only [LArg.eval]; simp only [↓reduceIte]; exact venv_get_set_self ρ nextVar i64 idx
      refine ⟨rfl, (idx, BitVec.ofNat 64 size, ()), ?_, ?_⟩
      · dsimp only [evalArgs]; rw [hvi]; rfl
      · dsimp only [OpCode.wp, liftCmp, CmpOp.evalBits, VEnv.bind]
        have hultF : idx.ult (BitVec.ofNat 64 size) = false := by
          apply Bool.eq_false_iff.mpr
          intro htr
          have hlt := BitVec.ult_iff_toNat_lt.mp htr
          rw [hsz_toNat] at hlt; omega
        rw [hultF]
        let ρc := ρi.set (nextVar + 1) .bool false
        have hvc : LArg.eval ρc .bool (.var (nextVar + 1) .bool) = some false := by
          dsimp only [LArg.eval]; simp only [↓reduceIte]
          exact venv_get_set_self ρi (nextVar + 1) .bool false
        refine ⟨false, hvc, fun hb => Bool.noConfusion hb, fun _ => ?_⟩
        have hdrop_nil : bs.drop idx.toNat = [] := by
          rw [hidx_eq, ← hlen]; exact List.drop_length
        have hidx_ofNat : BitVec.ofNat 64 size = idx := by
          rw [← hidx_eq]; exact BitVec.eq_of_toNat_eq (by simp)
        rw [hdrop_nil, hidx_eq] at hm_cur
        have hm_end : (R ⋆ bytes p (List.replicate size (0 : UInt8))) m_cur := by
          have hm1 : (R ⋆ (bytes p (List.replicate size (0 : UInt8)) ⋆
              bytes (p + BitVec.ofNat 64 size) [])) m_cur := by
            rw [hidx_ofNat]
            exact sep_cast hm_cur (by ac_rfl)
          refine Std.ExtHashMap.sep_mono (fun _ h => h) (fun m2 hm2 => ?_) hm1
          have hmrg := FC.bytes_append_imp_len p (List.replicate size (0 : UInt8)) []
            size List.length_replicate (by simp [List.length_replicate]; exact hfit64) m2 hm2
          simpa using hmrg
        refine hk ρc (J.set nextLbl [i64] Jlp) m_cur (fun i hi => ?_) (fun l hl => ?_) hm_end
        · dsimp only [ρc, ρi, VEnv.set]
          have h1 : i ≠ nextVar + 1 := by omega
          have h2 : i ≠ nextVar := by omega
          simp [h1, h2]
        · dsimp only [JEnv.set]
          have hlne : l ≠ nextLbl := Nat.ne_of_lt hl
          simp [hlne]
    | succ rem' ih =>
      intro idx m_cur hrem hle hm_cur
      have hlt_sz : idx.toNat < size := by omega
      apply hclosed (idx, ()) m_cur
      dsimp only [LExpr.wp, VEnv.bind]
      let ρi := ρ.set nextVar i64 idx
      have hvi : LArg.eval ρi i64 (.var nextVar i64) = some idx := by
        dsimp only [LArg.eval]; simp only [↓reduceIte]; exact venv_get_set_self ρ nextVar i64 idx
      refine ⟨rfl, (idx, BitVec.ofNat 64 size, ()), ?_, ?_⟩
      · dsimp only [evalArgs]; rw [hvi]; rfl
      · dsimp only [OpCode.wp, liftCmp, CmpOp.evalBits, VEnv.bind]
        have hultT : idx.ult (BitVec.ofNat 64 size) = true :=
          BitVec.ult_iff_toNat_lt.mpr (by rw [hsz_toNat]; exact hlt_sz)
        rw [hultT]
        let ρc := ρi.set (nextVar + 1) .bool true
        have hvc : LArg.eval ρc .bool (.var (nextVar + 1) .bool) = some true := by
          dsimp only [LArg.eval]; simp only [↓reduceIte]
          exact venv_get_set_self ρi (nextVar + 1) .bool true
        refine ⟨true, hvc, fun _ => ?_, fun hb => Bool.noConfusion hb⟩
        have hρc_below : ∀ i < nextVar, ρc i = ρ i := by
          intro i hi
          dsimp only [ρc, ρi, VEnv.set]
          have h1 : i ≠ nextVar + 1 := by omega
          have h2 : i ≠ nextVar := by omega
          simp [h1, h2]
        have hptr_c : LArg.eval ρc i64 ptr = some p :=
          lArg_eval_preserved hptr hvar hρc_below
        have hvi_c : LArg.eval ρc i64 (.var nextVar i64) = some idx := by
          dsimp only [LArg.eval, ρc, VEnv.get, VEnv.set]
          have hne : nextVar ≠ nextVar + 1 := by omega
          simp only [↓reduceIte, hne]
          exact venv_get_set_self ρ nextVar i64 idx
        refine ⟨rfl, (p, idx, ()), ?_, ?_⟩
        · dsimp only [evalArgs]; rw [hptr_c, hvi_c]
        · dsimp only [OpCode.wp, lift2, VEnv.bind]
          let ρa := ρc.set (nextVar + 2) i64 (p + idx)
          have hva : LArg.eval ρa i64 (.var (nextVar + 2) i64) = some (p + idx) := by
            dsimp only [LArg.eval]; simp only [↓reduceIte]
            exact venv_get_set_self ρc (nextVar + 2) i64 (p + idx)
          have hrem_len : (bs.drop idx.toNat).length = size - idx.toNat := by
            rw [List.length_drop, hlen]
          have hsplit : bytes (p + idx) (bs.drop idx.toNat) =
              (bytes (p + idx) ((bs.drop idx.toNat).take 1) ⋆
               bytes ((p + idx) + 1#64) ((bs.drop idx.toNat).drop 1)) :=
            FC.bytes_prefix (p + idx) (bs.drop idx.toNat) 1
              (by rw [hrem_len]; omega) (by rw [hrem_len]; omega)
          have hm_sp : (bytes (p + idx) ((bs.drop idx.toNat).take 1) ⋆
              ((R ⋆ bytes p (List.replicate idx.toNat (0 : UInt8))) ⋆
               bytes ((p + idx) + 1#64) ((bs.drop idx.toNat).drop 1))) m_cur := by
            have h1 : ((R ⋆ bytes p (List.replicate idx.toNat (0 : UInt8))) ⋆
                (bytes (p + idx) ((bs.drop idx.toNat).take 1) ⋆
                 bytes ((p + idx) + 1#64) ((bs.drop idx.toNat).drop 1))) m_cur := by
              refine Std.ExtHashMap.sep_mono (fun _ h => h) (fun m' hb => ?_) hm_cur
              rwa [hsplit] at hb
            exact sep_cast h1 (by ac_rfl)
          have htk1 : ((bs.drop idx.toNat).take 1).length = 1 :=
            List.length_take_of_le (by rw [hrem_len]; omega)
          obtain ⟨hok, hst⟩ := store_zero_width_step (Or.inr (Or.inr (Or.inr rfl))) htk1 hm_sp
          refine ⟨0#8, p + idx, rfl, hva, hok, ?_⟩
          have hvi_a : LArg.eval ρa i64 (.var nextVar i64) = some idx := by
            dsimp only [LArg.eval, ρa, VEnv.get, VEnv.set]
            have hne : nextVar ≠ nextVar + 2 := by omega
            simp only [↓reduceIte, hne]
            exact hvi_c
          refine ⟨rfl, (idx, 1#64, ()), ?_, ?_⟩
          · dsimp only [evalArgs]; rw [hvi_a]; rfl
          · dsimp only [OpCode.wp, lift2, VEnv.bind]
            let ρn := ρa.set (nextVar + 3) i64 (idx + 1#64)
            have hvn : LArg.eval ρn i64 (.var (nextVar + 3) i64) = some (idx + 1#64) := by
              dsimp only [LArg.eval]; simp only [↓reduceIte]
              exact venv_get_set_self ρa (nextVar + 3) i64 (idx + 1#64)
            refine ⟨Jlp, (idx + 1#64, ()),
              jenv_get_set_self_c0 J nextLbl [i64] Jlp,
              by dsimp only [evalArgs]; rw [hvn], ?_⟩
            have hidx1_nat : (idx + 1#64).toNat = idx.toNat + 1 := by
              rw [BitVec.toNat_add, BitVec.toNat_ofNat]
              have : idx.toNat + 1 < 2 ^ 64 := Nat.lt_of_le_of_lt
                (by omega : idx.toNat + 1 ≤ size) (Nat.lt_trans hfit (by decide))
              omega
            refine ih (idx + 1#64) (storeMem m_cur i8 (p + idx) 0#8)
              (by rw [hidx1_nat]; omega) (by rw [hidx1_nat]; omega) ?_
            have hdrop_add : (bs.drop idx.toNat).drop 1 = bs.drop (idx.toNat + 1) := by
              rw [List.drop_drop, Nat.add_comm]
            have hidx_bv : p + (idx + 1#64) = (p + idx) + 1#64 := (BitVec.add_assoc p idx 1#64).symm
            rw [hidx1_nat, hidx_bv, ← hdrop_add]
            have hst_reord : ((R ⋆ (bytes p (List.replicate idx.toNat (0 : UInt8)) ⋆
                bytes (p + idx) (List.replicate 1 (0 : UInt8)))) ⋆
                bytes ((p + idx) + 1#64) ((bs.drop idx.toNat).drop 1))
                (storeMem m_cur i8 (p + idx) 0#8) :=
              sep_cast hst (by ac_rfl)
            refine Std.ExtHashMap.sep_mono (fun m1 hm1 => ?_) (fun _ h => h) hst_reord
            refine Std.ExtHashMap.sep_mono (fun _ h => h) (fun m2 hm2 => ?_) hm1
            have hidx_ofNat : BitVec.ofNat 64 idx.toNat = idx :=
              BitVec.eq_of_toNat_eq (by simp)
            have hm2' : (bytes p (List.replicate idx.toNat (0 : UInt8)) ⋆
                bytes (p + BitVec.ofNat 64 idx.toNat) (List.replicate 1 (0 : UInt8))) m2 := by
              rwa [hidx_ofNat]
            have hmrg := FC.bytes_append_imp_len p (List.replicate idx.toNat (0 : UInt8))
              (List.replicate 1 (0 : UInt8)) idx.toNat List.length_replicate
              (by simp [List.length_replicate]; omega) m2 hm2'
            rwa [replicate_append_eq] at hmrg
  refine ⟨Jlp, (0#64, ()), jenv_get_set_self_c0 J nextLbl [i64] Jlp, rfl, ?_⟩
  refine hstep size 0#64 m rfl (Nat.zero_le _) ?_
  have hsplit0 := FC.bytes_prefix p bs 0 (Nat.zero_le _) (by rw [hlen]; exact hfit64)
  have hm0 : (R ⋆ (bytes p (bs.take 0) ⋆ bytes (p + BitVec.ofNat 64 0) (bs.drop 0))) m := by
    refine Std.ExtHashMap.sep_mono (fun _ h => h) (fun m' hb => ?_) hm
    rwa [hsplit0] at hb
  exact sep_cast hm0 (by ac_rfl)

/-- Universal `<= std3` soundness of `emitZeroMemLExpr`: for every `size < 2 ^ 31`, zero-fills
`[p, p + size)` to `List.replicate size 0` while preserving arbitrary caller/outer memory `R`. -/
theorem emitZeroMemLExpr_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    (ptr : LArg) (size nextVar nextLbl : Nat) (k : LExpr)
    {ρ : VEnv} {J : JEnv} {p : BitVec 64} {bs : List UInt8} {R : Mem 64 → Prop} {m : Mem 64}
    (hfit : size < 2 ^ 31)
    (hptr : LArg.eval ρ i64 ptr = some p)
    (hvar : ∀ id ty, ptr = .var id ty → id < nextVar)
    (hlen : bs.length = size)
    (hm : (R ⋆ bytes p bs) m)
    (hk : ∀ ρ' J' m_z,
      (∀ i < nextVar, ρ' i = ρ i) →
      (∀ l < nextLbl, J' l = J l) →
      (R ⋆ bytes p (List.replicate size (0 : UInt8))) m_z →
      LExpr.wp Γ Q X k ρ' J' m_z) :
    LExpr.wp Γ Q X (emitZeroMemLExpr ptr size nextVar nextLbl k).1 ρ J m := by
  unfold emitZeroMemLExpr
  split
  · have hp0 : p + BitVec.ofNat 64 0 = p := BitVec.add_zero p
    exact emitZeroMemStraight_wp ptr 0 size nextVar k
      (Nat.le_of_lt (Nat.lt_trans hfit (by decide))) hptr hvar hlen
      (by rwa [hp0])
      (fun ρ' m_z hρ' hmz => hk ρ' J m_z hρ' (fun _ _ => rfl) (by rwa [hp0] at hmz))
  · exact emitZeroMemLoop_wp ptr size nextVar nextLbl k hfit hptr hvar hlen hm hk

/-! ## 3. Spatial Frame-Disjointness, Automatic Deallocation, & `.memOnly` Scope Rule -/

/-- Spatial non-aliasing of a `.memOnly` stack allocation `[p, p + size)` against caller memory
`m_caller`: every byte address `p + BitVec.ofNat 64 i` (`i < bs.length ≤ 2 ^ 64`) in the newly
allocated stack buffer is strictly distinct from every readable byte address `q` in `m_caller`
(proved purely via separation-logic `loadVal_frame` + `store_toBytes_bits`, `0` `import all`). -/
theorem memOnly_frame_non_alias {m_caller m_all : Mem 64} {p q : BitVec 64}
    {bs : List UInt8} {v : BitVec 8}
    (hfit : bs.length ≤ 2 ^ 64)
    (hm : (Eq m_caller ⋆ bytes p bs) m_all)
    (hcaller : loadVal m_caller i8 q = some v)
    {i : Nat} (hi : i < bs.length) :
    p + BitVec.ofNat 64 i ≠ q := by
  intro heq
  subst heq
  let a := p + BitVec.ofNat 64 i
  have hsl := FC.bytes_slice p bs i 1 (by omega) hfit
  have hlen1 : ((bs.drop i).take 1).length = 1 :=
    List.length_take_of_le (by rw [List.length_drop]; omega)
  let sl := (bs.drop i).take 1
  have hrep : Int.toBytes 1 (BitVec.ofInt 8 (Int.ofBytes sl)).toInt = sl :=
    FC.toBytes_ofInt_ofBytes 8 1 rfl hlen1
  let Rest : Mem 64 → Prop :=
    bytes p (bs.take i) ⋆ bytes (p + BitVec.ofNat 64 (i + 1)) (bs.drop (i + 1))
  have hm_carved : (Eq ((Int.toBytes (Ty.bits 8).bytes
      (BitVec.ofInt 8 (Int.ofBytes sl)).toInt).At a) ⋆ (Eq m_caller ⋆ Rest)) m_all := by
    have h1 : (Eq m_caller ⋆ (bytes a sl ⋆ Rest)) m_all := by
      refine Std.ExtHashMap.sep_mono (fun _ h => h) (fun m' hb => ?_) hm
      rwa [hsl] at hb
    have h2 : (bytes a sl ⋆ (Eq m_caller ⋆ Rest)) m_all := sep_cast h1 (by ac_rfl)
    show (bytes a (Int.toBytes 1 (BitVec.ofInt 8 (Int.ofBytes sl)).toInt) ⋆
      (Eq m_caller ⋆ Rest)) m_all
    rwa [hrep]
  have writeByte : ∀ (b : BitVec 8), v = b := by
    intro b
    obtain ⟨_, hst⟩ := store_toBytes_bits b rfl (by decide) hm_carved
    have hld_b : loadVal (storeMem m_all i8 a b) i8 a = some b := by
      rw [loadVal_toBytes_bits (by decide) hst]
      exact congrArg some (by
        rw [← BitVec.toInt_inj]
        simp)
    have hst_caller : (Eq m_caller ⋆
        (Eq ((Int.toBytes (Ty.bits 8).bytes b.toNat).At a) ⋆ Rest))
        (storeMem m_all i8 a b) :=
      sep_cast hst (by ac_rfl)
    have hld_c : loadVal (storeMem m_all i8 a b) i8 a = some v :=
      loadVal_frame hst_caller hcaller
    rw [hld_c] at hld_b
    injection hld_b
  have h0 := writeByte 0#8
  have h1 := writeByte 1#8
  rw [h0] at h1
  exact absurd h1 (by decide)

/-- Automatic stack-frame reclamation on function return (`.ret`) or lexical block exit (`doneLbl`):
strips `(bytes p bs_out)` (`bs_out.length = size`) from `(H' ⋆ bytes p bs_out) m_out` and hands
only the surviving caller memory `H' m'` to `Goal` (`0` leaked stack bytes). -/
theorem reclaim_memOnly_frame {p : BitVec 64} {size : Nat} {m_out : Mem 64}
    {bs_out : List UInt8} {H' Goal : Mem 64 → Prop}
    (hmem : (H' ⋆ bytes p bs_out) m_out) (hlen : bs_out.length = size)
    (hcont : ∀ m', H' m' → Goal m') :
    ∃ m', (Eq m' ⋆ region p size) m_out ∧ Goal m' := by
  rw [Std.ExtHashMap.sep_comm] at hmem
  exact FC.Head.reclaim_stackalloc_of_framed hmem hlen hcont

/-- Full named-SSA weakest-precondition rule for a lowered C0 / C++0 `.memOnly` stack-allocated
local variable (`LExpr.stackalloc` + `emitZeroMemLExpr`): establishes an `align`-aligned,
`H`-disjoint, zero-initialized stack region `bytes p (List.replicate size 0)` for `body` and
automatically reclaims `[p, p + size)` on `.jump doneLbl`, `.ret`, and `.exit`. -/
theorem memOnly_stackalloc_zero_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {size align nextVar nextLbl : Nat} {ptr : LVar} {doneLbl : Nat} {outs : List LVar}
    {body k : LExpr} {ρ : VEnv} {J : JEnv} {m : Mem 64} {H : Mem 64 → Prop}
    (hm : H m)
    (hptr : ptr.ty = i64)
    (hpid : ptr.id < nextVar)
    (hlid : doneLbl < nextLbl)
    (hok : checkStackAllocOk size align = true)
    (hbody : ∀ (p : BitVec 64),
      aligned p align →
      ∀ m_zero, (H ⋆ bytes p (List.replicate size (0 : UInt8))) m_zero →
      ∀ (done : Cont (outs.map (·.ty))),
        (∀ res m_out,
          (∃ m', (Eq m' ⋆ region p size) m_out ∧
            LExpr.wp Γ Q X k (ρ.bind outs (outs.map (·.ty)) res) J m') →
          done res m_out) →
        ∀ ρ' J',
          (∀ i < nextVar, ρ' i = (ρ.set ptr.id i64 p) i) →
          (∀ l < nextLbl, J' l = (JEnv.empty.set doneLbl (outs.map (·.ty)) done) l) →
          LExpr.wp Γ
            (fun r m_out => ∃ m', (Eq m' ⋆ region p size) m_out ∧ Q r m')
            (fun g cs xs m_out => (X g cs xs ⋆ region p size) m_out)
            body ρ' J' m_zero) :
    LExpr.wp Γ Q X
      (.stackalloc size align ptr doneLbl outs
        (emitZeroMemLExpr (.var ptr.id i64) size nextVar nextLbl body).1 k)
      ρ J m := by
  have hokProp : StackAllocOk size align := checkStackAllocOk_iff.mp hok
  refine LExpr.wp_stackalloc hm hptr hokProp fun p bs hal hlen m_all hm_all done hdone => ?_
  have hp_eval : LArg.eval (ρ.set ptr.id i64 p) i64 (.var ptr.id i64) = some p := by
    dsimp only [LArg.eval]; simp only [↓reduceIte]; exact venv_get_set_self ρ ptr.id i64 p
  have _ := hlid
  exact emitZeroMemLExpr_wp (.var ptr.id i64) size nextVar nextLbl body
    hokProp.2.2 hp_eval
    (fun id _ h => by injection h with hid _; subst hid; exact hpid)
    hlen hm_all
    (fun ρ' J' m_z hρ' hJ' hmz => hbody p hal m_z hmz done hdone ρ' J' hρ' hJ')

/-! ## 4. End-to-End `promoteExitCalls`, `lFnToTFlatFn`, C0 & C++0 Frontend Soundness -/

/-- Structural conversion of a `Tup Cont` over `promoteExitBlocks exits blks` to `blks`
(avoiding dependent `Eq.rec` casts, matching `JpTrack.unmapTup`). -/
@[expose] def unmapExitContTup (exits : List Sym) :
    (blks : List (Nat × List LVar × LExpr)) →
      Tup Cont (lBlockSig (promoteExitBlocks exits blks)) →
      Tup Cont (lBlockSig blks)
  | [], _ => ()
  | (_, _, _) :: rest, (kh, ktl) => (kh, unmapExitContTup exits rest ktl)

private theorem jenv_bind_promoteExitBlocks (exits : List Sym) :
    ∀ (blks : List (Nat × List LVar × LExpr)) (J : JEnv)
      (Js : Tup Cont (lBlockSig (promoteExitBlocks exits blks))),
      J.bind (lBlockIds (promoteExitBlocks exits blks))
        (lBlockSig (promoteExitBlocks exits blks)) Js =
      J.bind (lBlockIds blks) (lBlockSig blks) (unmapExitContTup exits blks Js)
  | [], _, _ => rfl
  | (lid, ps, _) :: rest, J, (kh, ktl) => by
    dsimp only [promoteExitBlocks, lBlockIds, lBlockSig, List.map, JEnv.bind, unmapExitContTup]
    exact jenv_bind_promoteExitBlocks exits rest (J.set lid (ps.map (·.ty)) kh) ktl

/-- Soundness condition on `Γ` for `promoteExitCalls exits`: calling a designated exit symbol `f`
either is disallowed (`Γ f = False`, as in `Env.ofModule` for `"c0_abort"`) or establishes the
call's abnormal-exit postcondition `E f as xs m`. Independent of `Q` and `X`, so it composes
automatically across arbitrary nested `.stackalloc` regions. -/
@[expose] def ExitEnvSound (exits : List Sym) (Γ : Env) : Prop :=
  ∀ f, exits.contains f = true →
    ∀ as bs xs m (P : Post bs) (E : XPost), Γ f as bs xs m P E → E f as xs m

mutual
/-- `promoteExitCalls` preserves `LExpr.wp` under `ExitEnvSound exits Γ`. -/
theorem promoteExitCalls_wp (exits : List Sym) (Γ : Env) (hex : ExitEnvSound exits Γ) :
    ∀ (e : LExpr) {rs : List Ty} (Q : Post rs) (X : XPost)
      (ρ : VEnv) (J : JEnv) (m : Mem 64),
      LExpr.wp Γ Q X e ρ J m →
      LExpr.wp Γ Q X (promoteExitCalls exits e) ρ J m
  | .let_ op bs k, _, Q, X, ρ, J, m, ⟨hbs, xs, hev, hop⟩ =>
    ⟨hbs, xs, hev, OpCode.wp_mono op.code xs
      (fun r hr => promoteExitCalls_wp exits Γ hex k Q X (ρ.bind bs op.rs r) J m hr) hop⟩
  | .load t a b k, _, Q, X, ρ, J, m, ⟨hb, p, hev, v, hld, hwk⟩ =>
    ⟨hb, p, hev, v, hld, promoteExitCalls_wp exits Γ hex k Q X (ρ.set b.id t v) J m hwk⟩
  | .store t v a k, _, Q, X, ρ, J, m, ⟨x, p, hv, ha, hok, hwk⟩ =>
    ⟨x, p, hv, ha, hok, promoteExitCalls_wp exits Γ hex k Q X ρ J _ hwk⟩
  | .call f as bs args binders k, _, Q, X, ρ, J, m, ⟨hbs, xs, hev, P, E, hΓ, hP, hE⟩ => by
    dsimp only [promoteExitCalls]
    by_cases hmem : exits.contains f = true
    · simp only [hmem, ↓reduceIte]
      exact ⟨xs, hev, hE f as xs m (hex f hmem as bs xs m P E hΓ)⟩
    · simp only [hmem, Bool.false_eq_true, ↓reduceIte]
      exact ⟨hbs, xs, hev, P, E, hΓ,
        fun r m' hr =>
          promoteExitCalls_wp exits Γ hex k Q X (ρ.bind binders bs r) J m' (hP r m' hr),
        hE⟩
  | .jnz c t e, _, Q, X, ρ, J, m, ⟨b, hev, ht, hf⟩ =>
    ⟨b, hev,
      fun hb => promoteExitCalls_wp exits Γ hex t Q X ρ J m (ht hb),
      fun hb => promoteExitCalls_wp exits Γ hex e Q X ρ J m (hf hb)⟩
  | .jump _ _ _, _, _, _, _, _, _, h => h
  | .ret _ _, _, _, _, _, _, _, h => h
  | .exit _ _ _, _, _, _, _, _, _, h => h
  | .hlt, _, _, _, _, _, _, h => h
  | .group blks k, _, Q, X, ρ, J, m, hwp => by
    dsimp only [promoteExitCalls, LExpr.wp]
    intro Js' hcl'
    rw [jenv_bind_promoteExitBlocks] at hcl' ⊢
    let Js := unmapExitContTup exits blks Js'
    have hcl := promoteExitBlocks_wp exits Γ hex blks Q X ρ
      (J.bind (lBlockIds blks) (lBlockSig blks) Js) Js' hcl'
    exact promoteExitCalls_wp exits Γ hex k Q X ρ
      (J.bind (lBlockIds blks) (lBlockSig blks) Js) m (hwp Js hcl)
  | .callTable tbl as bs idx args binders k, _, Q, X, ρ, J, m,
      ⟨hbs, iv, xs, hidx, hev, f, hf, P, E, hΓ, hP, hE⟩ =>
    ⟨hbs, iv, xs, hidx, hev, f, hf, P, E, hΓ,
      fun r m' hr => promoteExitCalls_wp exits Γ hex k Q X (ρ.bind binders bs r) J m' (hP r m' hr),
      hE⟩
  | .roAddr _ _ _, _, _, _, _, _, _, h => False.elim h
  | .fnAddr _ _ _, _, _, _, _, _, _, h => False.elim h
  | .callInd _ _ _ _ _ _, _, _, _, _, _, _, h => False.elim h
  | .stackalloc sz al ptr doneLbl outs body k, _, Q, X, ρ, J, m, ⟨hptr, hok, hbody⟩ => by
    dsimp only [promoteExitCalls, LExpr.wp]
    refine ⟨hptr, hok, fun p bs hal hlen m_all hm_all done hdone => ?_⟩
    have hdone' : ∀ res m_out,
        (∃ m', (Eq m' ⋆ region p sz) m_out ∧
          LExpr.wp Γ Q X k (ρ.bind outs (outs.map (·.ty)) res) J m') →
        done res m_out := by
      rintro res m_out ⟨m', hreg, hwk⟩
      exact hdone res m_out
        ⟨m', hreg, promoteExitCalls_wp exits Γ hex k Q X
          (ρ.bind outs (outs.map (·.ty)) res) J m' hwk⟩
    exact promoteExitCalls_wp exits Γ hex body
      (fun r m_out => ∃ m', (Eq m' ⋆ region p sz) m_out ∧ Q r m')
      (fun g cs xs m_out => (X g cs xs ⋆ region p sz) m_out)
      (ρ.set ptr.id i64 p) (JEnv.empty.set doneLbl (outs.map (·.ty)) done) m_all
      (hbody p bs hal hlen m_all hm_all done hdone')

theorem promoteExitBlocks_wp (exits : List Sym) (Γ : Env) (hex : ExitEnvSound exits Γ) :
    ∀ (blks : List (Nat × List LVar × LExpr)) {rs : List Ty} (Q : Post rs) (X : XPost)
      (ρ : VEnv) (J : JEnv)
      (Js' : Tup Cont (lBlockSig (promoteExitBlocks exits blks))),
      LExpr.closed Γ Q X (promoteExitBlocks exits blks) ρ J Js' →
      LExpr.closed Γ Q X blks ρ J (unmapExitContTup exits blks Js')
  | [], _, _, _, _, _, _, _ => trivial
  | (_, ps, b) :: rest, _, Q, X, ρ, J, (_, ktl), ⟨hhd, htl⟩ =>
    ⟨fun xs m' hwb =>
      hhd xs m' (promoteExitCalls_wp exits Γ hex b Q X (ρ.bind ps (ps.map (·.ty)) xs) J m' hwb),
      promoteExitBlocks_wp exits Γ hex rest Q X ρ J ktl htl⟩
end

/-- End-to-end `lFnToTFlatFn` soundness: every lowered C0 / C++0 `LFn` accepted by `lFnToTFlatFn`
produces a scope-checked (`wfCheck = true`), well-formed (`Fn.Wf`) `LeanQbe.T.Fn` whose `Func.wp`
is implied by `LExpr.wp` of `lfn.body`. -/
theorem lFnToTFlatFn_sound {exits : List Sym} {lfn : LFn} {tf : TFlatFn}
    (hlfn : lFnToTFlatFn exits lfn = .ok tf) :
    tf.toFn.Wf ∧
    tf.flat.wfCheck (pushTypes tf.as []) [] = true ∧
    ∃ (has : tf.as = lfn.params.map (·.ty)) (hrs : tf.rs = lfn.rs),
      ∀ (Γ : Env), ExitEnvSound exits Γ →
        ∀ (xs : Tup Val tf.as) (m : Mem 64) (Q : Post tf.rs) (X : XPost),
          LExpr.wp Γ (hrs ▸ Q) X lfn.body
            (VEnv.empty.bind lfn.params (lfn.params.map (·.ty)) (has ▸ xs)) JEnv.empty m →
          Func.wp Γ tf.toFn.body xs m Q X := by
  dsimp only [lFnToTFlatFn] at hlfn
  cases he : lExprToTFlat (({} : LFlatCtx).pushVars lfn.params) lfn.rs
      (promoteExitCalls exits lfn.body) with
  | error _ => simp [he, Bind.bind, Except.bind] at hlfn
  | ok tf0 =>
    simp only [he, Bind.bind, Except.bind] at hlfn
    split at hlfn
    · rename_i hwfChk
      simp only [Pure.pure, Except.pure, Except.ok.injEq] at hlfn
      subst hlfn
      refine ⟨TFlatFn.toFn_wf _, hwfChk, rfl, rfl, fun Γ hex xs m Q X hwp => ?_⟩
      exact lExprToTFlat_func_sound he Γ xs m Q X
        (promoteExitCalls_wp exits Γ hex lfn.body Q X _ JEnv.empty m hwp)
    · cases hlfn

/-- Pointwise name-preserving `lFnToTFlatFn` correspondence between `LFn`s and `TFlatFn`s. -/
@[expose] def LModuleLowered (exits : List Sym) : List LFn → List TFlatFn → Prop
  | [], [] => True
  | lfn :: ls, tf :: ts =>
    lfn.name = tf.name ∧ lFnToTFlatFn exits lfn = .ok tf ∧ LModuleLowered exits ls ts
  | _, _ => False

private theorem lModuleLowered_append (exits : List Sym) :
    ∀ {xs : List LFn} {ys : List TFlatFn} {as : List LFn} {bs : List TFlatFn},
      LModuleLowered exits xs ys → LModuleLowered exits as bs →
      LModuleLowered exits (xs ++ as) (ys ++ bs)
  | [], [], _, _, _, h2 => h2
  | [], _ :: _, _, _, h1, _ => False.elim h1
  | _ :: _, [], _, _, h1, _ => False.elim h1
  | _ :: _, _ :: _, _, _, ⟨hn, hf, h1⟩, h2 =>
    ⟨hn, hf, lModuleLowered_append exits h1 h2⟩

private theorem lFnToTFlatFn_name {exits : List Sym} {lfn : LFn} {tf : TFlatFn}
    (hlfn : lFnToTFlatFn exits lfn = .ok tf) :
    lfn.name = tf.name := by
  dsimp only [lFnToTFlatFn] at hlfn
  cases he : lExprToTFlat (({} : LFlatCtx).pushVars lfn.params) lfn.rs
      (promoteExitCalls exits lfn.body) with
  | error _ => simp [he, Bind.bind, Except.bind] at hlfn
  | ok tf0 =>
    simp only [he, Bind.bind, Except.bind] at hlfn
    split at hlfn
    · simp only [Pure.pure, Except.pure, Except.ok.injEq] at hlfn
      subst hlfn
      rfl
    · cases hlfn

private theorem mapM_lFnToTFlatFn_loop {exits : List Sym} :
    ∀ (lfns : List LFn) (accL : List LFn) (accT : List TFlatFn) {tfs : List TFlatFn},
      LModuleLowered exits accL.reverse accT.reverse →
      List.mapM.loop (m := Except String) (lFnToTFlatFn exits) lfns accT = .ok tfs →
      LModuleLowered exits (accL.reverse ++ lfns) tfs
  | [], accL, accT, tfs, hacc, hloop => by
    have hok : accT.reverse = tfs := by
      simpa [List.mapM.loop, Pure.pure, Except.pure] using hloop
    subst hok
    simpa only [List.append_nil] using hacc
  | lfn :: rest, accL, accT, tfs, hacc, hloop => by
    simp only [List.mapM.loop, Bind.bind, Except.bind] at hloop
    cases hf : lFnToTFlatFn exits lfn with
    | error _ => simp [hf] at hloop
    | ok tf =>
      simp only [hf] at hloop
      have hacc' : LModuleLowered exits (lfn :: accL).reverse (tf :: accT).reverse := by
        rw [List.reverse_cons, List.reverse_cons]
        exact lModuleLowered_append exits hacc ⟨lFnToTFlatFn_name hf, hf, trivial⟩
      have hrec := mapM_lFnToTFlatFn_loop rest (lfn :: accL) (tf :: accT) hacc' hloop
      simpa only [List.reverse_cons, List.append_assoc, List.singleton_append] using hrec

/-- Multi-function `LModule` lowering soundness (`lmod.fns.mapM (lFnToTFlatFn exits)` — the shared
verified backend pass of both `compileC0Source` and `Cpp.compileCpp0ToTFlatFns`): every lowered
function in `tflatFnsToFns tfs` is `Fn.Wf`, and `tfs` is in 1-to-1 name-preserving correspondence
with `lmod.fns` where each pair satisfies `lFnToTFlatFn_sound` (`<= std3`). -/
theorem lModuleToTFlatFns_sound {exits : List Sym} {lmod : LModule} {tfs : List TFlatFn}
    (h : lmod.fns.mapM (lFnToTFlatFn exits) = .ok tfs) :
    (∀ f ∈ tflatFnsToFns tfs, f.Wf) ∧ LModuleLowered exits lmod.fns tfs :=
  ⟨tflatFnsToFns_wf tfs, mapM_lFnToTFlatFn_loop lmod.fns [] [] trivial h⟩

end LeanQbe.T.Frontend.C0
