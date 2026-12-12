/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Rv32.Base
public import LeanQbe.T.Rv32.Isel
public import LeanQbe.T.Rv32.IselProof
public import LeanQbe.T.Rv32.Compile
public import LeanQbe.T.FlatLemmas
public import LeanQbe.T.WPLemmas
public import LeanQbe.T.WPGen
public import LeanQbe.T.Rv32.Wp
public import Kraken.RISCV.OmniSemantics
import LeanQbe.T.Logic.MemLemmas

/-!
# RV32IM Compiler Soundness Base Lemmas (`LeanQbe.T.Rv32.CompileProofBase`)

Foundational definitions and helper lemmas for the RV32IM compiler soundness proof
(`LeanQbe.T.Rv32.CompileProof`, which publicly re-exports this module):

1. **Aligned-Store Weakest Precondition (`wpAligned`, `alignedObs`, `noStoresFlat`)** and parametric
   store-free equivalence `wpGen_alignedObs_iff_of_noStores` / `func_wpAligned_of_noStores`.
2. **Core Relations & Contracts** (`Rv32HostOk`, `Rv32FnPost`, `Rv32FnSpec`, `SlotEnvRel`,
   `SlotPrefixHolds`, `TupSlotsHold`, `BodyStateOk`, `LabelEnvRel`, `CallEnvRel`) plus slot,
   continuation, bitvector, stack-frame, and register-framing lemmas.
3. **Helper Sequence & Control-Flow WP Lemmas** (`emitStoreRegsToSlots_wp`,
   `emitLoadArgsToRegs_wp`, `emitArgsToTmp_wp`, `emitCopyFromTmp_dstSlotPairs_wp`,
   `emitParallelArgMoves_wp`, `step1_of_wp_cps`, `step_jal_x0`, `step_jal_ra`,
   `step_jalr_ret`, `step_bne_t0_x0`).
4. **Stack-Frame Separation Helpers** (`split_frame`, `reassemble_frame`,
   `split_callee_reserve`, `reassemble_callee_reserve`).
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Rv32

open Kraken.RISCV
open Kraken.RISCV.Stack
open Std
open Std.ExtHashMap

/-! ## 1. Aligned-Store Weakest Precondition (`wpAligned`) and Store-Free Equivalence -/

mutual
/-- Total-correctness weakest precondition strengthened at `.store` nodes with 4-byte alignment
(`a.val.toNat % 4 = 0`), matching RV32IM's full-word `SW` alignment requirement. For store-free
programs (`TFlat.noStores = true`), `wpAligned` is equivalent to standard `LeanQbe.T.wp`. -/
@[expose] def wpAligned (Γ : Env) {rs : List Ty} (Q : Post rs) (X : XPost) :
    Expr Val Cont rs → Mem 64 → Prop
  | .let_ op k, m => op.wp (fun r => wpAligned Γ Q X (k r) m)
  | .roAddr _ _, _ | .fnAddr _ _, _ | .callInd _ _ _, _ => False
  | .load t a k, m => ∃ v, loadVal m t a.val = some v ∧ wpAligned Γ Q X (k v) m
  | .store (t := t) v a k, m =>
      storeOk m t a.val ∧ a.val.toNat % 4 = 0 ∧ wpAligned Γ Q X k (storeMem m t a.val v.val)
  | .call f (as := as) (bs := bs) args k _, m =>
      ∃ (P : Post bs) (E : XPost), Γ f as bs (vals args) m P E ∧
        (∀ r m', P r m' → wpAligned Γ Q X (k r) m') ∧
        (∀ g cs xs m', E g cs xs m' → X g cs xs m')
  | .callTable tbl (as := as) (bs := bs) idx args k, m =>
      ∃ (f : Sym), tbl.targets[idx.val.toNat]? = some f ∧
        ∃ (P : Post bs) (E : XPost), Γ f as bs (vals args) m P E ∧
          (∀ r m', P r m' → wpAligned Γ Q X (k r) m') ∧
          (∀ g cs xs m', E g cs xs m' → X g cs xs m')
  | .stackalloc _ _ _ _, _ => False
  | .jnz c t e, m =>
      (c.val = true → wpAligned Γ Q X t m) ∧ (c.val = false → wpAligned Γ Q X e m)
  | .jump j args, m => j (vals args) m
  | .ret vs, m => Q (vals vs) m
  | .exit f (as := as) args, m => X f as (vals args) m
  | .hlt, _ => False
  | .group bodies k, m => ∀ Js, ClosedAligned Γ Q X (bodies Js) Js → wpAligned Γ Q X (k Js) m

/-- Block-closure companion to `wpAligned`. -/
@[expose] def ClosedAligned (Γ : Env) {rs : List Ty} (Q : Post rs) (X : XPost) :
    {sig : List (List Ty)} → Blocks Val Cont rs sig → Tup Cont sig → Prop
  | [], .nil, () => True
  | _ :: _, .cons b bs, Js =>
      (∀ xs m, wpAligned Γ Q X (b xs) m → Js.1 xs m) ∧ ClosedAligned Γ Q X bs Js.2
end

/-- Function-level aligned-store weakest precondition. -/
@[expose] def Func.wpAligned {as rs : List Ty} (Γ : Env) (f : Func as rs) : Spec as rs :=
  fun xs m Q X => _root_.LeanQbe.T.Rv32.wpAligned Γ Q X (f Val Cont xs) m

mutual
/-- Kernel-reducible check verifying `tf` contains no heap `.store` instructions. -/
@[expose] def noStoresFlat {rs : List Ty} : TFlat rs → Bool
  | .let_ _ k => noStoresFlat k
  | .roAddr _ k | .fnAddr _ k => noStoresFlat k
  | .load _ _ k => noStoresFlat k
  | .store _ _ _ => false
  | .call _ _ _ k _ => noStoresFlat k
  | .callTable _ _ _ _ k | .callInd _ _ _ k => noStoresFlat k
  | .stackalloc _ _ _ _ _ => false
  | .jnz _ t e => noStoresFlat t && noStoresFlat e
  | .jump _ _ => true
  | .ret _ => true
  | .exit _ _ => true
  | .hlt => true
  | .group bodies k => noStoresBlocks bodies && noStoresFlat k

/-- Kernel-reducible check verifying `bs` contains no heap `.store` instructions. -/
@[expose] def noStoresBlocks {rs : List Ty} : {sig : List (List Ty)} → TBlocks rs sig → Bool
  | _, .nil => true
  | _, .cons b bs => noStoresFlat b && noStoresBlocks bs
end

mutual
private theorem wpAligned_iff_wp_of_noStores {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} :
    ∀ (tf : TFlat rs) (vs : List ((t : Ty) × Val t)) (ls : List ((ts : List Ty) × Cont ts))
      (m : Mem 64),
      noStoresFlat tf = true →
      (wpAligned Γ Q X (denote Val Cont tf vs ls) m ↔ wp Γ Q X (denote Val Cont tf vs ls) m)
  | .let_ op k, vs, ls, m, hns => by
    dsimp only [noStoresFlat] at hns
    dsimp only [denote]
    cases hda : denoteArgs vs op.args with
    | none => rfl
    | some args' =>
      dsimp only [wpAligned, wp]
      refine ⟨fun h => Op.wp_mono
                (fun r hr => (wpAligned_iff_wp_of_noStores k (pushTup r vs) ls m hns).mp hr) h,
              fun h => Op.wp_mono
                (fun r hr => (wpAligned_iff_wp_of_noStores k (pushTup r vs) ls m hns).mpr hr) h⟩
  | .roAddr _ _, _, _, _, _ | .fnAddr _ _, _, _, _, _ => Iff.rfl
  | .callInd fn _ args _, vs, _, _, _ => by
    dsimp only [denote]
    cases denoteArg vs fn <;> try rfl
    cases denoteArgs vs args <;> rfl
  | .stackalloc _ _ _ _ _, _, _, _, hns => by cases hns
  | .load t a k, vs, ls, m, hns => by
    dsimp only [noStoresFlat] at hns
    dsimp only [denote]
    cases hda : denoteArg vs a with
    | none => rfl
    | some a' =>
      dsimp only [wpAligned, wp]
      exact exists_congr fun v => and_congr_right fun _ =>
        wpAligned_iff_wp_of_noStores k (⟨t, v⟩ :: vs) ls m hns
  | .store _ _ _, _, _, _, hns => by cases hns
  | .call g bs args k _, vs, ls, m, hns => by
    dsimp only [noStoresFlat] at hns
    dsimp only [denote]
    cases hda : denoteArgs vs args with
    | none => rfl
    | some args' =>
      dsimp only [wpAligned, wp]
      exact exists_congr fun P => exists_congr fun E =>
        and_congr_right fun _ => and_congr_left fun _ =>
          forall_congr' fun r => forall_congr' fun m' => imp_congr_right fun _ =>
            wpAligned_iff_wp_of_noStores k (pushTup r vs) ls m' hns
  | .callTable tbl bs idx args k, vs, ls, m, hns => by
    dsimp only [noStoresFlat] at hns
    dsimp only [denote]
    cases hdi : denoteArg vs idx with
    | none => rfl
    | some idx' =>
      cases hda : denoteArgs vs args with
      | none => rfl
      | some args' =>
        dsimp only [wpAligned, wp]
        exact exists_congr fun f => and_congr_right fun _ =>
          exists_congr fun P => exists_congr fun E =>
            and_congr_right fun _ => and_congr_left fun _ =>
              forall_congr' fun r => forall_congr' fun m' => imp_congr_right fun _ =>
                wpAligned_iff_wp_of_noStores k (pushTup r vs) ls m' hns
  | .jnz c t e, vs, ls, m, hns => by
    dsimp only [noStoresFlat] at hns; simp only [Bool.and_eq_true] at hns
    dsimp only [denote]
    cases hdc : denoteArg vs c with
    | none => rfl
    | some c' =>
      dsimp only [wpAligned, wp]
      exact and_congr
        (imp_congr_right fun _ => wpAligned_iff_wp_of_noStores t vs ls m hns.1)
        (imp_congr_right fun _ => wpAligned_iff_wp_of_noStores e vs ls m hns.2)
  | .jump (ts := ts) j args, vs, ls, m, _ => by
    dsimp only [denote]
    cases lookupL ls ts j <;> cases denoteArgs vs args <;> rfl
  | .ret vs', vs, _, _, _ => by
    dsimp only [denote]
    cases denoteArgs vs vs' <;> rfl
  | .exit f args, vs, _, _, _ => by
    dsimp only [denote]
    cases denoteArgs vs args <;> rfl
  | .hlt, _, _, _, _ => Iff.rfl
  | .group bodies k, vs, ls, m, hns => by
    dsimp only [noStoresFlat] at hns; simp only [Bool.and_eq_true] at hns
    dsimp only [denote, wpAligned, wp]
    refine forall_congr' fun Js => imp_congr ?_ ?_
    · exact closedAligned_iff_closed_of_noStores bodies vs (pushTup Js ls) Js hns.1
    · exact wpAligned_iff_wp_of_noStores k vs (pushTup Js ls) m hns.2

private theorem closedAligned_iff_closed_of_noStores {Γ : Env} {rs : List Ty} {Q : Post rs}
    {X : XPost} :
    ∀ {sig : List (List Ty)} (bs : TBlocks rs sig) (vs : List ((t : Ty) × Val t))
      (ls : List ((ts : List Ty) × Cont ts)) (Js : Tup Cont sig),
      noStoresBlocks bs = true →
      (ClosedAligned Γ Q X (denoteB Val Cont bs vs ls) Js ↔
       Closed Γ Q X (denoteB Val Cont bs vs ls) Js)
  | [], .nil, _, _, (), _ => Iff.rfl
  | _ :: _, .cons b bs, vs, ls, (J, Js), hns => by
    dsimp only [noStoresBlocks] at hns
    rw [Bool.and_eq_true] at hns
    dsimp only [denoteB, ClosedAligned, Closed]
    exact and_congr
      (forall_congr' fun xs => forall_congr' fun m =>
        imp_congr_left (wpAligned_iff_wp_of_noStores b (pushTup xs vs) ls m hns.1))
      (closedAligned_iff_closed_of_noStores bs vs ls Js hns.2)
end

/-- For any store-free `TFlat` body, standard `Func.wp` implies `Func.wpAligned`. -/
theorem func_wpAligned_of_noStores {as rs : List Ty} {Γ : Env} {tf : TFlat rs}
    (hns : noStoresFlat tf = true) {xs : Tup Val as} {m : Mem 64} {Q : Post rs} {X : XPost}
    (h : Func.wp Γ (denoteFunc tf) xs m Q X) :
    Func.wpAligned Γ (denoteFunc tf) xs m Q X :=
  (wpAligned_iff_wp_of_noStores tf (pushTup xs []) [] m hns).mpr h

/-- Strengthen any `ObsSem W` at `.store` nodes with 4-byte address alignment
(`a.toNat % 4 = 0`), matching RV32IM full-word `SW`. Unifies `wpAligned` (`ObsSem.plain`) and
`ctAlignedObs` (`ObsSem.ctDefault prof`). -/
@[expose] def alignedObs {W : Type} (S : ObsSem W) : ObsSem W :=
  { S with onStore := fun a v w k => a.toNat % 4 = 0 ∧ S.onStore a v w k }

theorem alignedObs_mono {W : Type} {S : ObsSem W} (hS : S.Mono) : (alignedObs S).Mono where
  let_mono := hS.let_mono
  load_mono := hS.load_mono
  store_mono a v w _ _ h hs := ⟨hs.1, hS.store_mono a v w _ _ h hs.2⟩
  jnz_mono := hS.jnz_mono
  jump_mono := hS.jump_mono
  call_mono := hS.call_mono
  callTable_mono := hS.callTable_mono
  fnAddr_mono := hS.fnAddr_mono
  callInd_mono := hS.callInd_mono
  stackalloc_mono := hS.stackalloc_mono
  ret_mono := hS.ret_mono
  exit_mono := hS.exit_mono

mutual
/-- Parametric store-free equivalence: for any monotonic `S : ObsSem W` and store-free `TFlat`
term, `wpGen (alignedObs S)` and `wpGen S` are logically equivalent. -/
theorem wpGen_alignedObs_iff_of_noStores {W : Type} {S : ObsSem W} (hS : S.Mono)
    {Γ : WpEnvG W} {rs : List Ty} {Q : PostG W rs} {X : XPostG W} :
    ∀ (tf : TFlat rs) (vs : List ((t : Ty) × Val t))
      (ls : List ((ts : List Ty) × ContG W ts)) (m : Mem 64) (w : W),
      noStoresFlat tf = true →
      (wpGen (alignedObs S) Γ Q X (denote Val (ContG W) tf vs ls) m w ↔
       wpGen S Γ Q X (denote Val (ContG W) tf vs ls) m w)
  | .let_ op k, vs, ls, m, w, hns => by
    dsimp only [noStoresFlat] at hns
    dsimp only [denote]
    cases hda : denoteArgs vs op.args with
    | none => exact Iff.rfl
    | some args' =>
      dsimp only [wpGen, alignedObs]
      refine ⟨fun h => Op.wp_mono (fun r hr => hS.let_mono op.code (vals args') w _ _
                (fun w' hw => (wpGen_alignedObs_iff_of_noStores hS k
                  (pushTup r vs) ls m w' hns).mp hw) hr) h,
              fun h => Op.wp_mono (fun r hr => hS.let_mono op.code (vals args') w _ _
                (fun w' hw => (wpGen_alignedObs_iff_of_noStores hS k
                  (pushTup r vs) ls m w' hns).mpr hw) hr) h⟩
  | .roAddr _ _, _, _, _, _, _ | .fnAddr _ _, _, _, _, _, _ => Iff.rfl
  | .callInd fn _ args _, vs, _, _, _, _ => by
    dsimp only [denote]
    cases denoteArg vs fn <;> try exact Iff.rfl
    cases denoteArgs vs args <;> exact Iff.rfl
  | .stackalloc _ _ _ _ _, _, _, _, _, hns => by cases hns
  | .load t a k, vs, ls, m, w, hns => by
    dsimp only [noStoresFlat] at hns
    dsimp only [denote]
    cases hda : denoteArg vs a with
    | none => exact Iff.rfl
    | some a' =>
      dsimp only [wpGen, alignedObs]
      refine exists_congr fun v => and_congr_right fun _ =>
        ⟨hS.load_mono t a'.val w _ _ fun w' =>
          (wpGen_alignedObs_iff_of_noStores hS k (⟨t, v⟩ :: vs) ls m w' hns).mp,
         hS.load_mono t a'.val w _ _ fun w' =>
          (wpGen_alignedObs_iff_of_noStores hS k (⟨t, v⟩ :: vs) ls m w' hns).mpr⟩
  | .store _ _ _, _, _, _, _, hns => by cases hns
  | .call g bs args k _, vs, ls, m, w, hns => by
    dsimp only [noStoresFlat] at hns
    dsimp only [denote]
    cases hda : denoteArgs vs args with
    | none => exact Iff.rfl
    | some args' =>
      dsimp only [wpGen, alignedObs]
      have hbody : ∀ w',
          (∃ (P : PostG W bs) (E : XPostG W), Γ.call g _ bs (vals args') m w' P E ∧
            (∀ r m' w'', P r m' w'' →
              wpGen (alignedObs S) Γ Q X (denote Val (ContG W) k (pushTup r vs) ls) m' w'') ∧
            (∀ h cs xs m' w'', E h cs xs m' w'' → X h cs xs m' w'')) ↔
          (∃ (P : PostG W bs) (E : XPostG W), Γ.call g _ bs (vals args') m w' P E ∧
            (∀ r m' w'', P r m' w'' →
              wpGen S Γ Q X (denote Val (ContG W) k (pushTup r vs) ls) m' w'') ∧
            (∀ h cs xs m' w'', E h cs xs m' w'' → X h cs xs m' w'')) := fun _ =>
        exists_congr fun _ => exists_congr fun _ =>
          and_congr_right fun _ => and_congr_left fun _ =>
            forall_congr' fun r => forall_congr' fun m' => forall_congr' fun w'' =>
              imp_congr_right fun _ =>
                wpGen_alignedObs_iff_of_noStores hS k (pushTup r vs) ls m' w'' hns
      exact ⟨hS.call_mono g w _ _ fun w' => (hbody w').mp,
             hS.call_mono g w _ _ fun w' => (hbody w').mpr⟩
  | .callTable tbl bs idx args k, vs, ls, m, w, hns => by
    dsimp only [noStoresFlat] at hns
    dsimp only [denote]
    cases hdi : denoteArg vs idx with
    | none => exact Iff.rfl
    | some idx' =>
      cases hda : denoteArgs vs args with
      | none => exact Iff.rfl
      | some args' =>
        dsimp only [wpGen, alignedObs]
        refine exists_congr fun f => and_congr_right fun _ => ?_
        have hbody : ∀ w',
            (∃ (P : PostG W bs) (E : XPostG W), Γ.call f _ bs (vals args') m w' P E ∧
              (∀ r m' w'', P r m' w'' →
                wpGen (alignedObs S) Γ Q X (denote Val (ContG W) k (pushTup r vs) ls) m' w'') ∧
              (∀ h cs xs m' w'', E h cs xs m' w'' → X h cs xs m' w'')) ↔
            (∃ (P : PostG W bs) (E : XPostG W), Γ.call f _ bs (vals args') m w' P E ∧
              (∀ r m' w'', P r m' w'' →
                wpGen S Γ Q X (denote Val (ContG W) k (pushTup r vs) ls) m' w'') ∧
              (∀ h cs xs m' w'', E h cs xs m' w'' → X h cs xs m' w'')) := fun _ =>
          exists_congr fun _ => exists_congr fun _ =>
            and_congr_right fun _ => and_congr_left fun _ =>
              forall_congr' fun r => forall_congr' fun m' => forall_congr' fun w'' =>
                imp_congr_right fun _ =>
                  wpGen_alignedObs_iff_of_noStores hS k (pushTup r vs) ls m' w'' hns
        exact ⟨hS.callTable_mono tbl idx'.val f w _ _ fun w' => (hbody w').mp,
               hS.callTable_mono tbl idx'.val f w _ _ fun w' => (hbody w').mpr⟩
  | .jnz c t e, vs, ls, m, w, hns => by
    dsimp only [noStoresFlat] at hns; rw [Bool.and_eq_true] at hns
    dsimp only [denote]
    cases hdc : denoteArg vs c with
    | none => exact Iff.rfl
    | some c' =>
      dsimp only [wpGen, alignedObs]
      have hbody : ∀ w',
          ((c'.val = true → wpGen (alignedObs S) Γ Q X (denote Val (ContG W) t vs ls) m w') ∧
           (c'.val = false → wpGen (alignedObs S) Γ Q X (denote Val (ContG W) e vs ls) m w')) ↔
          ((c'.val = true → wpGen S Γ Q X (denote Val (ContG W) t vs ls) m w') ∧
           (c'.val = false → wpGen S Γ Q X (denote Val (ContG W) e vs ls) m w')) := fun w' =>
        and_congr
          (imp_congr_right fun _ => wpGen_alignedObs_iff_of_noStores hS t vs ls m w' hns.1)
          (imp_congr_right fun _ => wpGen_alignedObs_iff_of_noStores hS e vs ls m w' hns.2)
      exact ⟨hS.jnz_mono c'.val w _ _ fun w' => (hbody w').mp,
             hS.jnz_mono c'.val w _ _ fun w' => (hbody w').mpr⟩
  | .jump (ts := ts) j args, vs, ls, _, _, _ => by
    dsimp only [denote]
    cases lookupL ls ts j <;> cases denoteArgs vs args <;> exact Iff.rfl
  | .ret vs', vs, _, _, _, _ => by
    dsimp only [denote]
    cases denoteArgs vs vs' <;> exact Iff.rfl
  | .exit _ args, vs, _, _, _, _ => by
    dsimp only [denote]
    cases denoteArgs vs args <;> exact Iff.rfl
  | .hlt, _, _, _, _, _ => Iff.rfl
  | .group bodies k, vs, ls, m, w, hns => by
    dsimp only [noStoresFlat] at hns; rw [Bool.and_eq_true] at hns
    dsimp only [denote, wpGen]
    refine forall_congr' fun Js => imp_congr ?_ ?_
    · exact closedG_alignedObs_iff_of_noStores hS bodies vs (pushTup Js ls) Js hns.1
    · exact wpGen_alignedObs_iff_of_noStores hS k vs (pushTup Js ls) m w hns.2

/-- Block-list companion to `wpGen_alignedObs_iff_of_noStores`. -/
theorem closedG_alignedObs_iff_of_noStores {W : Type} {S : ObsSem W} (hS : S.Mono)
    {Γ : WpEnvG W} {rs : List Ty} {Q : PostG W rs} {X : XPostG W} :
    ∀ {sig : List (List Ty)} (bs : TBlocks rs sig) (vs : List ((t : Ty) × Val t))
      (ls : List ((ts : List Ty) × ContG W ts)) (Js : Tup (ContG W) sig),
      noStoresBlocks bs = true →
      (ClosedG (alignedObs S) Γ Q X (denoteB Val (ContG W) bs vs ls) Js ↔
       ClosedG S Γ Q X (denoteB Val (ContG W) bs vs ls) Js)
  | [], .nil, _, _, (), _ => Iff.rfl
  | _ :: _, .cons b bs, vs, ls, (_, Js), hns => by
    dsimp only [noStoresBlocks] at hns; rw [Bool.and_eq_true] at hns
    dsimp only [denoteB, ClosedG]
    exact and_congr
      (forall_congr' fun xs => forall_congr' fun m => forall_congr' fun w =>
        imp_congr_left (wpGen_alignedObs_iff_of_noStores hS b (pushTup xs vs) ls m w hns.1))
      (closedG_alignedObs_iff_of_noStores hS bs vs ls Js hns.2)
end

/-- Lift a `Cont` environment into `ContG Unit`. -/
@[expose] def mapContsToG (ls : List ((ts : List Ty) × Cont ts)) :
    List ((ts : List Ty) × ContG Unit ts) :=
  ls.map fun ⟨ts, J⟩ => ⟨ts, Cont.toG J⟩

theorem postG_toPlain_toG {rs : List Ty} (P : PostG Unit rs) : P.toPlain.toG = P := by
  funext r m u; cases u; rfl

theorem xpostG_toPlain_toG (E : XPostG Unit) : E.toPlain.toG = E := by
  funext g cs xs m u; cases u; rfl

private theorem cont_toG_toPlain {ts : List Ty} (J : ContG Unit ts) :
    Cont.toG (ContG.toPlain J) = J := by
  funext xs m u; cases u; rfl

/-- Lift a tuple of `Cont`s into `ContG Unit` (exposed for `Rv32` bridge proofs). -/
@[expose] def contTupToG : {sig : List (List Ty)} → Tup Cont sig → Tup (ContG Unit) sig
  | [], () => ()
  | _ :: _, (j, js) => (Cont.toG j, contTupToG js)

/-- Project a tuple of `ContG Unit`s back to `Cont`. -/
private def contTupToPlain : {sig : List (List Ty)} → Tup (ContG Unit) sig → Tup Cont sig
  | [], () => ()
  | _ :: _, (j, js) => (ContG.toPlain j, contTupToPlain js)

private theorem contTupToG_toPlain : {sig : List (List Ty)} → (Js : Tup (ContG Unit) sig) →
    contTupToG (contTupToPlain Js) = Js
  | [], () => rfl
  | _ :: _, (J, Js) => Prod.ext (cont_toG_toPlain J) (contTupToG_toPlain Js)

private theorem mapContsToG_pushTup :
    ∀ {sig : List (List Ty)} (Js : Tup Cont sig) (ls : List ((ts : List Ty) × Cont ts)),
      mapContsToG (pushTup Js ls) = pushTup (contTupToG Js) (mapContsToG ls)
  | [], (), _ => rfl
  | _ :: _, (_, Js), ls => mapContsToG_pushTup Js (_ :: ls)

private theorem listGet?_map {α β : Type} (f : α → β) :
    ∀ (xs : List α) (i : Nat), listGet? (xs.map f) i = (listGet? xs i).map f
  | [], _ => rfl
  | _ :: _, 0 => rfl
  | _ :: xs, i + 1 => listGet?_map f xs i

private theorem lookupL_mapContsToG (ls : List ((ts : List Ty) × Cont ts)) (ts : List Ty)
    (j : Nat) : lookupL (mapContsToG ls) ts j = (lookupL ls ts j).map Cont.toG := by
  unfold lookupL mapContsToG
  rw [listGet?_map]
  cases listGet? ls j with
  | none => rfl
  | some p =>
    rcases p with ⟨ts', J⟩
    dsimp only [Option.map, castListTy]
    cases listTyDecEq ts' ts with
    | isFalse _ => rfl
    | isTrue h => subst h; rfl

mutual
/-- Check that `tf` contains no `.stackalloc` nodes (satisfied by every compiled `TFlat`). -/
@[expose] def noStackAllocFlat {rs : List Ty} : TFlat rs → Bool
  | .let_ _ k | .roAddr _ k | .fnAddr _ k | .load _ _ k | .store _ _ k
  | .call _ _ _ k _ | .callTable _ _ _ _ k | .callInd _ _ _ k => noStackAllocFlat k
  | .stackalloc _ _ _ _ _ => false
  | .jnz _ t e => noStackAllocFlat t && noStackAllocFlat e
  | .jump _ _ | .ret _ | .exit _ _ | .hlt => true
  | .group bodies k => noStackAllocBlocks bodies && noStackAllocFlat k

/-- Block-list companion to `noStackAllocFlat`. -/
@[expose] def noStackAllocBlocks {rs : List Ty} : {sig : List (List Ty)} → TBlocks rs sig → Bool
  | _, .nil => true
  | _, .cons b bs => noStackAllocFlat b && noStackAllocBlocks bs
end

mutual
theorem noStackAllocFlat_of_checkTFlat {allowed : List SigEntry} {rs : List Ty} :
    ∀ (tf : TFlat rs), checkTFlat allowed tf = true → noStackAllocFlat tf = true
  | .let_ _ k, h | .load _ _ k, h | .store _ _ k, h | .call _ _ _ k _, h => by
    dsimp only [checkTFlat] at h; simp only [Bool.and_eq_true] at h
    exact noStackAllocFlat_of_checkTFlat k h.2
  | .jnz _ t e, h => by
    dsimp only [checkTFlat] at h; simp only [Bool.and_eq_true] at h
    dsimp only [noStackAllocFlat]; rw [Bool.and_eq_true]
    exact ⟨noStackAllocFlat_of_checkTFlat t h.1.2, noStackAllocFlat_of_checkTFlat e h.2⟩
  | .jump _ _, _ | .ret _, _ | .hlt, _ => rfl
  | .group bodies k, h => by
    dsimp only [checkTFlat] at h; simp only [Bool.and_eq_true] at h
    dsimp only [noStackAllocFlat]; rw [Bool.and_eq_true]
    exact ⟨noStackAllocBlocks_of_checkTBlocks bodies h.1.2, noStackAllocFlat_of_checkTFlat k h.2⟩
  | .roAddr _ _, h | .fnAddr _ _, h | .callTable _ _ _ _ _, h | .callInd _ _ _ _, h
  | .stackalloc _ _ _ _ _, h | .exit _ _, h => by cases h

theorem noStackAllocBlocks_of_checkTBlocks {allowed : List SigEntry} {rs : List Ty} :
    ∀ {sig : List (List Ty)} (bs : TBlocks rs sig),
      checkTBlocks allowed bs = true → noStackAllocBlocks bs = true
  | _, .nil, _ => rfl
  | _, .cons b bs, h => by
    dsimp only [checkTBlocks] at h; rw [Bool.and_eq_true] at h
    dsimp only [noStackAllocBlocks]; rw [Bool.and_eq_true]
    exact ⟨noStackAllocFlat_of_checkTFlat b h.1, noStackAllocBlocks_of_checkTBlocks bs h.2⟩
end

mutual
/-- Equivalence between `wpAligned` on `denote Val Cont` and `wpGen (alignedObs ObsSem.plain)`
on `denote Val (ContG Unit)` for any `stackalloc`-free `TFlat` term. -/
theorem wpAligned_denote_iff_wpGen {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} :
    ∀ (tf : TFlat rs) (vs : List ((t : Ty) × Val t)) (ls : List ((ts : List Ty) × Cont ts))
      (m : Mem 64),
      noStackAllocFlat tf = true →
      (wpAligned Γ Q X (denote Val Cont tf vs ls) m ↔
       wpGen (alignedObs ObsSem.plain) (WpEnvG.ofEnv Γ) Q.toG X.toG
         (denote Val (ContG Unit) tf vs (mapContsToG ls)) m ())
  | .let_ op k, vs, ls, m, hna => by
    dsimp only [noStackAllocFlat] at hna
    dsimp only [denote]
    cases denoteArgs vs op.args with
    | none => exact Iff.rfl
    | some _ =>
      dsimp only [wpAligned, wpGen, alignedObs, ObsSem.plain]
      exact ⟨Op.wp_mono fun r => (wpAligned_denote_iff_wpGen k (pushTup r vs) ls m hna).mp,
             Op.wp_mono fun r => (wpAligned_denote_iff_wpGen k (pushTup r vs) ls m hna).mpr⟩
  | .roAddr _ _, _, _, _, _ | .fnAddr _ _, _, _, _, _ => Iff.rfl
  | .callInd fn _ args _, vs, _, _, _ => by
    dsimp only [denote]
    cases denoteArg vs fn <;> try exact Iff.rfl
    cases denoteArgs vs args <;> exact Iff.rfl
  | .stackalloc _ _ _ _ _, _, _, _, hna => by cases hna
  | .load t a k, vs, ls, m, hna => by
    dsimp only [noStackAllocFlat] at hna
    dsimp only [denote]
    cases denoteArg vs a with
    | none => exact Iff.rfl
    | some _ =>
      dsimp only [wpAligned, wpGen, alignedObs, ObsSem.plain]
      exact exists_congr fun v => and_congr_right fun _ =>
        wpAligned_denote_iff_wpGen k (⟨t, v⟩ :: vs) ls m hna
  | .store (t := t) v a k, vs, ls, m, hna => by
    dsimp only [noStackAllocFlat] at hna
    dsimp only [denote]
    cases denoteArg vs v with
    | none => exact Iff.rfl
    | some v' =>
      cases denoteArg vs a with
      | none => exact Iff.rfl
      | some a' =>
        dsimp only [wpAligned, wpGen, alignedObs, ObsSem.plain]
        exact and_congr_right fun _ => and_congr_right fun _ =>
          wpAligned_denote_iff_wpGen k vs ls (storeMem m t a'.val v'.val) hna
  | .call _ bs args k _, vs, ls, m, hna => by
    dsimp only [noStackAllocFlat] at hna
    dsimp only [denote]
    cases denoteArgs vs args with
    | none => exact Iff.rfl
    | some _ =>
      dsimp only [wpAligned, wpGen, alignedObs, ObsSem.plain, WpEnvG.ofEnv, Spec.toG]
      constructor
      · rintro ⟨P, E, hcall, hk, hex⟩
        exact ⟨P.toG, E.toG, hcall,
          fun r m' u hp => by
            cases u; exact (wpAligned_denote_iff_wpGen k (pushTup r vs) ls m' hna).mp (hk r m' hp),
          fun g cs xs m' u he => by cases u; exact hex g cs xs m' he⟩
      · rintro ⟨P, E, hcall, hk, hex⟩
        exact ⟨P.toPlain, E.toPlain, hcall,
          fun r m' hp =>
            (wpAligned_denote_iff_wpGen k (pushTup r vs) ls m' hna).mpr (hk r m' () hp),
          fun g cs xs m' he => hex g cs xs m' () he⟩
  | .callTable tbl bs idx args k, vs, ls, m, hna => by
    dsimp only [noStackAllocFlat] at hna
    dsimp only [denote]
    cases denoteArg vs idx with
    | none => exact Iff.rfl
    | some _ =>
      cases denoteArgs vs args with
      | none => exact Iff.rfl
      | some _ =>
        dsimp only [wpAligned, wpGen, alignedObs, ObsSem.plain, WpEnvG.ofEnv, Spec.toG]
        refine exists_congr fun _ => and_congr_right fun _ => ?_
        constructor
        · rintro ⟨P, E, hcall, hk, hex⟩
          exact ⟨P.toG, E.toG, hcall,
            fun r m' u hp => by
              cases u
              exact (wpAligned_denote_iff_wpGen k (pushTup r vs) ls m' hna).mp (hk r m' hp),
            fun g cs xs m' u he => by cases u; exact hex g cs xs m' he⟩
        · rintro ⟨P, E, hcall, hk, hex⟩
          exact ⟨P.toPlain, E.toPlain, hcall,
            fun r m' hp =>
              (wpAligned_denote_iff_wpGen k (pushTup r vs) ls m' hna).mpr (hk r m' () hp),
            fun g cs xs m' he => hex g cs xs m' () he⟩
  | .jnz c t e, vs, ls, m, hna => by
    dsimp only [noStackAllocFlat] at hna; rw [Bool.and_eq_true] at hna
    dsimp only [denote]
    cases denoteArg vs c with
    | none => exact Iff.rfl
    | some _ =>
      dsimp only [wpAligned, wpGen, alignedObs, ObsSem.plain]
      exact and_congr
        (imp_congr_right fun _ => wpAligned_denote_iff_wpGen t vs ls m hna.1)
        (imp_congr_right fun _ => wpAligned_denote_iff_wpGen e vs ls m hna.2)
  | .jump (ts := ts) j args, vs, ls, _, _ => by
    dsimp only [denote]
    rw [lookupL_mapContsToG]
    cases lookupL ls ts j <;> cases denoteArgs vs args <;> exact Iff.rfl
  | .ret vs', vs, _, _, _ => by
    dsimp only [denote]
    cases denoteArgs vs vs' <;> exact Iff.rfl
  | .exit _ args, vs, _, _, _ => by
    dsimp only [denote]
    cases denoteArgs vs args <;> exact Iff.rfl
  | .hlt, _, _, _, _ => Iff.rfl
  | .group bodies k, vs, ls, m, hna => by
    dsimp only [noStackAllocFlat] at hna; rw [Bool.and_eq_true] at hna
    dsimp only [denote, wpAligned, wpGen]
    constructor
    · intro h JsG hclG
      have hcl : ClosedAligned Γ Q X (denoteB Val Cont bodies vs (pushTup (contTupToPlain JsG) ls))
          (contTupToPlain JsG) := by
        rw [closedAligned_denoteB_iff_closedG bodies vs (pushTup (contTupToPlain JsG) ls)
            (contTupToPlain JsG) hna.1,
          mapContsToG_pushTup, contTupToG_toPlain]
        exact hclG
      have hk := (wpAligned_denote_iff_wpGen k vs (pushTup (contTupToPlain JsG) ls) m hna.2).mp
        (h (contTupToPlain JsG) hcl)
      rwa [mapContsToG_pushTup, contTupToG_toPlain] at hk
    · intro h Js hcl
      have hclG : ClosedG (alignedObs ObsSem.plain) (WpEnvG.ofEnv Γ) Q.toG X.toG
          (denoteB Val (ContG Unit) bodies vs (pushTup (contTupToG Js) (mapContsToG ls)))
          (contTupToG Js) := by
        rw [← mapContsToG_pushTup]
        exact (closedAligned_denoteB_iff_closedG bodies vs (pushTup Js ls) Js hna.1).mp hcl
      have hk := h (contTupToG Js) hclG
      rw [← mapContsToG_pushTup] at hk
      exact (wpAligned_denote_iff_wpGen k vs (pushTup Js ls) m hna.2).mpr hk

/-- Block-list companion to `wpAligned_denote_iff_wpGen`. -/
theorem closedAligned_denoteB_iff_closedG {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} :
    ∀ {sig : List (List Ty)} (bs : TBlocks rs sig) (vs : List ((t : Ty) × Val t))
      (ls : List ((ts : List Ty) × Cont ts)) (Js : Tup Cont sig),
      noStackAllocBlocks bs = true →
      (ClosedAligned Γ Q X (denoteB Val Cont bs vs ls) Js ↔
       ClosedG (alignedObs ObsSem.plain) (WpEnvG.ofEnv Γ) Q.toG X.toG
         (denoteB Val (ContG Unit) bs vs (mapContsToG ls)) (contTupToG Js))
  | [], .nil, _, _, (), _ => Iff.rfl
  | _ :: _, .cons b bs, vs, ls, (J, Js), hna => by
    dsimp only [noStackAllocBlocks] at hna; rw [Bool.and_eq_true] at hna
    dsimp only [denoteB, ClosedAligned, ClosedG, contTupToG, Cont.toG]
    refine and_congr ?_ (closedAligned_denoteB_iff_closedG bs vs ls Js hna.2)
    constructor
    · intro hb xs m u hw
      cases u
      exact hb xs m ((wpAligned_denote_iff_wpGen b (pushTup xs vs) ls m hna.1).mpr hw)
    · intro hb xs m hw
      exact hb xs m () ((wpAligned_denote_iff_wpGen b (pushTup xs vs) ls m hna.1).mp hw)
end

/-! ## 2. Core Relations, Calling-Convention Contract, and Stack-Frame Lemmas -/

/-- The ambient `Kraken.RISCV.Host` places every directive boundary at a 4-byte-aligned 32-bit
address, ensuring `JAL .ra` return addresses round-trip losslessly via 32-bit `ra` and `JALR`. -/
@[expose] def Rv32HostOk [Host] : Prop :=
  ∀ k, k ≤ Host.prog.length →
    (Host.addrOf k).toUInt64.toNat < 2 ^ 32 ∧ (Host.addrOf k).toUInt64.toNat % 4 = 0

/-- Function-return machine postcondition for an RV32IM call returning to `ra`. -/
@[expose] def Rv32FnPost {rs : List Ty} (Q : Post rs) (initRegs : RegFile 32) (ra : BitVec 32)
    (bound : Nat) (R : Mem 32 → Prop) (st : MachineState 32) : Prop :=
  st.pc = Int64.ofBitVec (ra.zeroExtend 64) ∧
  ∃ rets m32' m64',
    MemEmb m32' m64' ∧
    Q rets m64' ∧
    Rv32RetsIn st.data.regs rets ∧
    Rv32Restored initRegs st.data.regs ∧
    (st.data.dmem =⋆ Eq m32' ⋆ Reserve bound (initRegs.get .sp) ⋆ R)

/-- Directive-level RV32IM ILP32 calling-convention contract over `[Host]` for symbol `sym`
implementing `spec` within static stack bound `bound` (in bytes). -/
@[expose] def Rv32FnSpec [Host] {as rs : List Ty}
    (sym : Sym) (spec : Spec as rs) (bound : Nat) : Prop :=
  ∀ (args : Tup Val as) (m32 : Mem 32) (m64 : Mem 64) (Q : Post rs)
    (s : MachineData 32) (ra : BitVec 32) (R : Mem 32 → Prop),
    MemEmb m32 m64 →
    spec args m64 Q (fun _ _ _ _ => False) →
    ra.toNat % 4 = 0 →
    Rv32ArgsIn s.regs args →
    s.regs.get .ra = ra →
    (s.regs.get .sp).toNat % 16 = 0 →
    bound ≤ (s.regs.get .sp).toNat →
    (s.dmem =⋆ Eq m32 ⋆ Reserve bound (s.regs.get .sp) ⋆ R) →
    Eventually (step1 .rv32im Host.exe)
      (Rv32FnPost Q s.regs ra bound R)
      ⟨s, Kraken.label! sym⟩

/-- Relational invariant between `TFlat`'s de Bruijn value environment `vs` (`0` = newest)
and stack slot array `slots` (`slotOfDepth vs.length idx = vs.length - 1 - idx`). -/
@[expose] def SlotEnvRel (vs : List ((t : Ty) × Val t)) (slots : List (BitVec 32)) : Prop :=
  ∃ hlen : vs.length ≤ slots.length,
    ∀ idx (hidx : idx < vs.length),
      Rv32ValHolds (slots[slotOfDepth vs.length idx]'(by unfold slotOfDepth; omega))
        vs[idx].1 vs[idx].2

/-- First `k` slots `[0, k)` hold the oldest `k` entries of `vs`
(`slots[i]` holds `vs[vs.length - 1 - i]` for all `i < k`). -/
@[expose] def SlotPrefixHolds
    (vs : List ((t : Ty) × Val t)) (slots : List (BitVec 32)) (k : Nat) : Prop :=
  ∃ (h1 : k ≤ vs.length) (h2 : k ≤ slots.length),
    ∀ i (hi : i < k),
      Rv32ValHolds (slots[i]'(by omega))
        (vs[vs.length - 1 - i]'(by omega)).1
        (vs[vs.length - 1 - i]'(by omega)).2

/-- Contiguous slots `[base, base + ts.length)` hold typed tuple `xs : Tup Val ts` canonically. -/
@[expose] def TupSlotsHold
    (slots : List (BitVec 32)) (base : Nat) : {ts : List Ty} → Tup Val ts → Prop
  | [], () => True
  | t :: _, (v, vs) =>
      (∃ h : base < slots.length, Rv32ValHolds (slots[base]) t v) ∧
      TupSlotsHold slots (base + 1) vs

/-- Machine-state invariant maintained at every control-flow point inside a compiled body. -/
@[expose] def BodyStateOk (initRegs : RegFile 32) (ra sp1 : BitVec 32)
    (numSlots : Nat) (R_body : Mem 32 → Prop)
    (s : MachineData 32) (slots : List (BitVec 32)) (m32 : Mem 32) (m64 : Mem 64) : Prop :=
  s.regs.get .sp = sp1 ∧
  (∀ r ∈ calleeSaved, s.regs.get r = initRegs.get r) ∧
  slots.length = numSlots + 1 ∧
  (∃ h : numSlots < slots.length, slots[numSlots] = ra) ∧
  MemEmb m32 m64 ∧
  (s.dmem =⋆ SlotMem sp1 slots ⋆ Eq m32 ⋆ R_body)

/-- Relational invariant between `TFlat`'s continuation environment `ls` and the compiler's
block label stack `lblStack : List (Label × Nat)` at current value context `vs`. -/
@[expose] def LabelEnvRel [Host] (finalPost : MachineState 32 → Prop)
    (initRegs : RegFile 32) (ra sp1 : BitVec 32)
    (tmpBase numSlots : Nat) (R_body : Mem 32 → Prop)
    (vs : List ((t : Ty) × Val t))
    (ls : List ((ts : List Ty) × Cont ts))
    (lblStack : List (Label × Nat)) : Prop :=
  ∃ hlen : ls.length = lblStack.length,
    ∀ idx (hidx : idx < ls.length),
      let entry := lblStack[idx]'(by omega)
      let ts := ls[idx].1
      let J := ls[idx].2
      entry.2 ≤ vs.length ∧
      entry.2 + ts.length ≤ tmpBase ∧
      ∀ xs m64, J xs m64 →
        ∀ s slots m32,
          BodyStateOk initRegs ra sp1 numSlots R_body s slots m32 m64 →
          SlotPrefixHolds vs slots entry.2 →
          TupSlotsHold slots entry.2 xs →
          Eventually (step1 .rv32im Host.exe) finalPost ⟨s, Kraken.label! entry.1⟩

/-- Callee-contract environment invariant for internal calls in `called` permitted by `allowed`. -/
@[expose] def CallEnvRel [Host] (Γ : Env) (allowed : List SigEntry) (called : List Sym)
    (calleeBudget : Nat) : Prop :=
  ∀ g as bs, (g, as, bs) ∈ allowed → g ∈ called →
    Rv32HostOk ∧ ∃ bound ≤ calleeBudget, Rv32FnSpec g (Γ g as bs) bound

/-! ### Slot-Environment & Lookup Helpers -/

private theorem rv32ValHolds_sigma_eq {w : BitVec 32} {p q : (t : Ty) × Val t}
    (heq : p = q) (h : Rv32ValHolds w p.1 p.2) : Rv32ValHolds w q.1 q.2 :=
  heq ▸ h

theorem slotEnvRel_iff_prefix (vs : List ((t : Ty) × Val t)) (slots : List (BitVec 32)) :
    SlotEnvRel vs slots ↔ SlotPrefixHolds vs slots vs.length := by
  constructor
  · rintro ⟨hlen, hget⟩
    refine ⟨Nat.le_refl _, hlen, fun i hi => ?_⟩
    have hidx : vs.length - 1 - i < vs.length := by omega
    have h := hget (vs.length - 1 - i) hidx
    have hslot : slotOfDepth vs.length (vs.length - 1 - i) = i := by
      unfold slotOfDepth; omega
    simpa [hslot] using h
  · rintro ⟨_, hlen, hget⟩
    refine ⟨hlen, fun idx hidx => ?_⟩
    have hi : slotOfDepth vs.length idx < vs.length := by unfold slotOfDepth; omega
    have h := hget (slotOfDepth vs.length idx) hi
    have hrev : vs.length - 1 - slotOfDepth vs.length idx = idx := by
      unfold slotOfDepth; omega
    exact rv32ValHolds_sigma_eq (by congr 1) h

theorem slotPrefixHolds_mono {vs : List ((t : Ty) × Val t)} {slots : List (BitVec 32)}
    {k₁ k₂ : Nat} (hle : k₁ ≤ k₂) (h : SlotPrefixHolds vs slots k₂) :
    SlotPrefixHolds vs slots k₁ := by
  obtain ⟨h1, h2, hget⟩ := h
  exact ⟨by omega, by omega, fun i hi => hget i (by omega)⟩

theorem slotPrefixHolds_cons {t : Ty} {v : Val t} {vs : List ((t : Ty) × Val t)}
    {slots : List (BitVec 32)} {k : Nat} (hk : k ≤ vs.length) :
    SlotPrefixHolds (⟨t, v⟩ :: vs) slots k ↔ SlotPrefixHolds vs slots k := by
  constructor
  · rintro ⟨_, hlen, hget⟩
    refine ⟨hk, hlen, fun i hi => ?_⟩
    have h := hget i hi
    have hidx : (⟨t, v⟩ :: vs).length - 1 - i = (vs.length - 1 - i) + 1 := by
      simp only [List.length_cons]; omega
    have heq : (⟨t, v⟩ :: vs)[(⟨t, v⟩ :: vs).length - 1 - i]'(by simp; omega) =
        vs[vs.length - 1 - i]'(by omega) := by
      simp only [hidx, List.getElem_cons_succ]
    exact rv32ValHolds_sigma_eq heq h
  · rintro ⟨_, hlen, hget⟩
    refine ⟨by simp; omega, hlen, fun i hi => ?_⟩
    have h := hget i hi
    have hidx : (⟨t, v⟩ :: vs).length - 1 - i = (vs.length - 1 - i) + 1 := by
      simp only [List.length_cons]; omega
    have heq : vs[vs.length - 1 - i]'(by omega) =
        (⟨t, v⟩ :: vs)[(⟨t, v⟩ :: vs).length - 1 - i]'(by simp; omega) := by
      simp only [hidx, List.getElem_cons_succ]
    exact rv32ValHolds_sigma_eq heq h

private theorem slotPrefixHolds_pushTup {vs : List ((t : Ty) × Val t)} {slots : List (BitVec 32)}
    {k : Nat} (hk : k ≤ vs.length) :
    ∀ {ts : List Ty} (xs : Tup Val ts),
      SlotPrefixHolds (pushTup xs vs) slots k ↔ SlotPrefixHolds vs slots k
  | [], () => Iff.rfl
  | t :: _, (v, xs) => by
    dsimp only [pushTup]
    rw [slotPrefixHolds_pushTup (vs := ⟨t, v⟩ :: vs) (by simp; omega) xs,
        slotPrefixHolds_cons hk]

theorem slotPrefixHolds_of_agree {vs : List ((t : Ty) × Val t)}
    {slots slots' : List (BitVec 32)} {k : Nat}
    (h : SlotPrefixHolds vs slots k) (hlen : k ≤ slots'.length)
    (hagree : ∀ i < k, slots'[i]? = slots[i]?) :
    SlotPrefixHolds vs slots' k := by
  obtain ⟨h1, h2, hget⟩ := h
  refine ⟨h1, hlen, fun i hi => ?_⟩
  have h1' := hagree i hi
  have hlt1 : i < slots'.length := by omega
  have hlt2 : i < slots.length := by omega
  rw [List.getElem?_eq_getElem hlt1, List.getElem?_eq_getElem hlt2] at h1'
  have heq : slots'[i] = slots[i] := Option.some.inj h1'
  rw [heq]
  exact hget i hi

theorem slotEnvRel_of_agree {vs : List ((t : Ty) × Val t)}
    {slots slots' : List (BitVec 32)}
    (h : SlotEnvRel vs slots) (hlen : vs.length ≤ slots'.length)
    (hagree : ∀ i < vs.length, slots'[i]? = slots[i]?) :
    SlotEnvRel vs slots' :=
  (slotEnvRel_iff_prefix vs slots').mpr
    (slotPrefixHolds_of_agree ((slotEnvRel_iff_prefix vs slots).mp h) hlen hagree)

private theorem slotEnvRel_cons {t : Ty} {v : Val t} {vs : List ((t : Ty) × Val t)}
    {slots : List (BitVec 32)}
    (hvs : SlotEnvRel vs slots) (hlt : vs.length < slots.length)
    (hv : Rv32ValHolds (slots[vs.length]) t v) :
    SlotEnvRel (⟨t, v⟩ :: vs) slots := by
  rw [slotEnvRel_iff_prefix] at hvs ⊢
  obtain ⟨_, _, hget⟩ := hvs
  refine ⟨Nat.le_refl _, by simp; omega, fun i hi => ?_⟩
  simp only [List.length_cons] at hi
  by_cases heq : i = vs.length
  · subst heq
    have h0 : (⟨t, v⟩ :: vs)[(⟨t, v⟩ :: vs).length - 1 - vs.length]'(by simp) = ⟨t, v⟩ := by
      simp
    exact rv32ValHolds_sigma_eq h0.symm hv
  · have hilt : i < vs.length := by omega
    have hidx : (⟨t, v⟩ :: vs).length - 1 - i = (vs.length - 1 - i) + 1 := by
      simp only [List.length_cons]; omega
    have heq' : vs[vs.length - 1 - i]'(by omega) =
        (⟨t, v⟩ :: vs)[(⟨t, v⟩ :: vs).length - 1 - i]'(by simp; omega) := by
      simp only [hidx, List.getElem_cons_succ]
    exact rv32ValHolds_sigma_eq heq' (hget i hilt)

theorem slotEnvRel_pushTup {vs : List ((t : Ty) × Val t)} {slots : List (BitVec 32)} :
    ∀ {ts : List Ty} {xs : Tup Val ts},
      SlotEnvRel vs slots →
      TupSlotsHold slots vs.length xs →
      SlotEnvRel (pushTup xs vs) slots
  | [], (), hvs, _ => hvs
  | t :: _, (v, xs), hvs, ⟨⟨hlt, hv⟩, hxs⟩ => by
    dsimp only [pushTup]
    exact slotEnvRel_pushTup (vs := ⟨t, v⟩ :: vs) (slotEnvRel_cons hvs hlt hv)
      (by simpa [List.length_cons] using hxs)

private theorem tupSlotsHold_of_agree {slots slots' : List (BitVec 32)} :
    ∀ {ts : List Ty} {base : Nat} {xs : Tup Val ts},
      TupSlotsHold slots base xs →
      base + ts.length ≤ slots'.length →
      (∀ k < ts.length, slots'[base + k]? = slots[base + k]?) →
      TupSlotsHold slots' base xs
  | [], _, (), _, _, _ => trivial
  | _ :: ts, base, (_, xs), ⟨⟨hlt, hv⟩, hrest⟩, hlen, hagree => by
    have h0 := hagree 0 (Nat.zero_lt_succ _)
    have hlt' : base < slots'.length := by simp at hlen; omega
    simp only [Nat.add_zero, List.getElem?_eq_getElem hlt', List.getElem?_eq_getElem hlt,
      Option.some.injEq] at h0
    refine ⟨⟨hlt', by rw [h0]; exact hv⟩, tupSlotsHold_of_agree hrest (by simp at hlen; omega) ?_⟩
    intro k hk
    have hk' := hagree (k + 1) (Nat.succ_lt_succ hk)
    have hidx : base + (k + 1) = base + 1 + k := by omega
    simpa [hidx] using hk'

theorem listGet?_eq_some_iff {α : Type} :
    ∀ {xs : List α} {i : Nat} {x : α},
      listGet? xs i = some x ↔ ∃ h : i < xs.length, xs[i] = x
  | [], _, x => by
    change none = some x ↔ _
    exact ⟨(fun h => by cases h), fun h => nomatch h.1⟩
  | a :: _, 0, x => by
    change some a = some x ↔ _
    exact ⟨fun h => ⟨Nat.zero_lt_succ _, Option.some.inj h⟩, fun ⟨_, h⟩ => congrArg some h⟩
  | _ :: xs, i + 1, x => by
    change listGet? xs i = some x ↔ _
    rw [listGet?_eq_some_iff]
    exact ⟨fun ⟨h, heq⟩ => ⟨Nat.succ_lt_succ h, heq⟩,
           fun ⟨h, heq⟩ => ⟨Nat.lt_of_succ_lt_succ h, heq⟩⟩

private theorem castTy_eq_some {V : Ty → Type} {a b : Ty} {x : V a} {y : V b}
    (h : castTy a b x = some y) : ∃ hab : a = b, hab ▸ x = y := by
  cases a with
  | bool =>
    cases b with
    | bool => injection h with h; exact ⟨rfl, h⟩
    | bits _ | float _ | pair _ _ => cases h
  | bits m =>
    cases b with
    | bits n =>
      dsimp only [castTy] at h
      by_cases hmn : m = n
      · subst hmn
        rw [dite_eq_left_of_eq_true (eq_true rfl)] at h
        injection h with h; exact ⟨rfl, h⟩
      · rw [dite_eq_right_of_eq_false (eq_false hmn)] at h; cases h
    | bool | float _ | pair _ _ => cases h
  | float f =>
    cases b with
    | float g =>
      dsimp only [castTy] at h
      by_cases hfg : f = g
      · subst hfg
        rw [dite_eq_left_of_eq_true (eq_true rfl)] at h
        injection h with h; exact ⟨rfl, h⟩
      · rw [dite_eq_right_of_eq_false (eq_false hfg)] at h; cases h
    | bool | bits _ | pair _ _ => cases h
  | pair a1 b1 =>
    cases b with
    | pair a2 b2 =>
      dsimp only [castTy] at h
      cases h1 : tyDecEq a1 a2 with
      | isFalse _ => rw [h1] at h; cases h
      | isTrue ha =>
        subst ha
        cases h2 : tyDecEq b1 b2 with
        | isFalse _ => rw [h1, h2] at h; cases h
        | isTrue hb =>
          subst hb
          rw [h1, h2] at h
          injection h with h; exact ⟨rfl, h⟩
    | bool | bits _ | float _ => cases h

theorem castListTy_eq_some {L : List Ty → Type} {a b : List Ty} {x : L a} {y : L b}
    (h : castListTy a b x = some y) : ∃ hab : a = b, hab ▸ x = y := by
  unfold castListTy at h
  cases hd : listTyDecEq a b with
  | isFalse _ => rw [hd] at h; cases h
  | isTrue hab =>
    subst hab
    rw [hd] at h
    injection h with h; exact ⟨rfl, h⟩

theorem argHolds_of_denoteArg {vs : List ((t : Ty) × Val t)} {slots : List (BitVec 32)}
    (hvs : SlotEnvRel vs slots) {t : Ty} {a : Arg K t} {a' : Arg Val t}
    (hda : denoteArg vs a = some a') :
    ArgHolds slots (slotOfDepth vs.length) a a'.val := by
  cases a with
  | imm c =>
    dsimp only [denoteArg] at hda
    injection hda with hda
    subst hda; rfl
  | var idx =>
    dsimp only [denoteArg, lookupV] at hda
    cases hg : listGet? vs idx with
    | none => rw [hg] at hda; cases hda
    | some p =>
      rcases p with ⟨t', v'⟩
      rw [hg] at hda; dsimp only at hda
      cases hc : castTy t' t v' with
      | none => rw [hc] at hda; cases hda
      | some v =>
        rw [hc] at hda; injection hda with hda
        subst hda
        obtain ⟨hidx, hp⟩ := listGet?_eq_some_iff.mp hg
        obtain ⟨hteq, hveq⟩ := castTy_eq_some hc
        subst hteq; subst hveq
        obtain ⟨hlen_vs, hget_vs⟩ := hvs
        have hrel := hget_vs idx hidx
        have hlt : slotOfDepth vs.length idx < slots.length := by
          unfold slotOfDepth; omega
        refine ⟨hlt, ?_⟩
        exact rv32ValHolds_sigma_eq hp hrel

theorem argsHolds_of_denoteArgs {vs : List ((t : Ty) × Val t)} {slots : List (BitVec 32)}
    (hvs : SlotEnvRel vs slots) :
    ∀ {ts : List Ty} {args : Tup (Arg K) ts} {args' : Tup (Arg Val) ts},
      denoteArgs vs args = some args' →
      ArgsHolds slots (slotOfDepth vs.length) args (vals args')
  | [], (), (), _ => trivial
  | _ :: _, (a, as), args', hda => by
    dsimp only [denoteArgs] at hda
    cases ha : denoteArg vs a with
    | none => simp [ha] at hda
    | some a' =>
      cases has : denoteArgs vs as with
      | none => simp [ha, has] at hda
      | some as' =>
        simp only [ha, has, Option.some.injEq] at hda
        subst hda
        exact ⟨argHolds_of_denoteArg hvs ha, argsHolds_of_denoteArgs hvs has⟩

/-! ### BitVec, Stack-Frame, and Register Framing Helpers -/

private theorem reserve_split (d1 d2 : Nat) (sp : BitVec 32) (h : d1 + d2 ≤ 2 ^ 32) :
    Reserve (d1 + d2) sp =
      Reserve d1 (sp - BitVec.ofNat 32 d2) ⋆ Owned d2 (sp - BitVec.ofNat 32 d2) := by
  unfold Reserve
  have h1 : sp - BitVec.ofNat 32 (d1 + d2) = sp - BitVec.ofNat 32 d2 - BitVec.ofNat 32 d1 := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
    have hd1 : d1 < 2 ^ 32 ∨ d1 = 2 ^ 32 := by omega
    have hd2 : d2 < 2 ^ 32 ∨ d2 = 2 ^ 32 := by omega
    omega
  have h2 : (sp - BitVec.ofNat 32 (d1 + d2)) + BitVec.ofNat 32 d1 = sp - BitVec.ofNat 32 d2 := by
    rw [h1, BitVec.sub_add_cancel]
  rw [Owned.split d1 d2 _ h, h2, h1]

theorem frame_split_sp_sub {sp0 : BitVec 32} {fb : Nat}
    (hsp16 : sp0.toNat % 16 = 0) (hfb16 : fb % 16 = 0) (hle : fb ≤ sp0.toNat) :
    let sp1 := sp0 + BitVec.ofInt 32 (-(fb : Int))
    sp1 = sp0 - BitVec.ofNat 32 fb ∧
    sp1.toNat = sp0.toNat - fb ∧
    sp1.toNat % 16 = 0 ∧
    sp1.toNat % 4 = 0 ∧
    sp1 + BitVec.ofInt 32 (fb : Int) = sp0 := by
  have hfb_lt : fb < 2 ^ 32 := Nat.lt_of_le_of_lt hle sp0.isLt
  have hneg : BitVec.ofInt 32 (-(fb : Int)) = -BitVec.ofNat 32 fb := by
    rw [BitVec.ofInt_neg, BitVec.ofInt_natCast]
  have hpos : BitVec.ofInt 32 (fb : Int) = BitVec.ofNat 32 fb := BitVec.ofInt_natCast 32 fb
  have hsp1_eq : sp0 + BitVec.ofInt 32 (-(fb : Int)) = sp0 - BitVec.ofNat 32 fb := by
    rw [hneg, ← BitVec.sub_eq_add_neg]
  have hsp1_toNat : (sp0 - BitVec.ofNat 32 fb).toNat = sp0.toNat - fb := by
    rw [BitVec.toNat_sub_of_le]
    · simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hfb_lt]
    · rw [BitVec.le_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hfb_lt]; exact hle
  refine ⟨hsp1_eq, by rw [hsp1_eq, hsp1_toNat], by rw [hsp1_eq, hsp1_toNat]; omega,
    by rw [hsp1_eq, hsp1_toNat]; omega, ?_⟩
  rw [hsp1_eq, hpos, BitVec.sub_add_cancel]

theorem ra_clear_lsb_of_mod4 {ra : BitVec 32} (h : ra.toNat % 4 = 0) :
    (ra + 0#32) &&& ~~~1#32 = ra := by
  rw [BitVec.add_zero]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, hi, decide_true, Bool.true_and]
  cases i with
  | zero =>
    have hbit0 : ra.getLsbD 0 = false := by
      simp only [BitVec.getLsbD, Nat.testBit_zero, decide_eq_false_iff_not]; omega
    rw [hbit0]; rfl
  | succ i' =>
    have h1 : (1#32).getLsbD (i' + 1) = false := by
      simp [BitVec.getLsbD, Nat.testBit_succ]
    rw [h1]; simp

theorem host_link_roundtrip [Host] (hHostOk : Rv32HostOk) {k : Nat} (hk : k ≤ Host.prog.length) :
    let link : BitVec 32 := (Host.addrOf k).toBitVec.setWidth 32
    link.toNat % 4 = 0 ∧ Int64.ofBitVec (link.zeroExtend 64) = Host.addrOf k := by
  obtain ⟨hlt, hmod⟩ := hHostOk k hk
  have htoNat : ((Host.addrOf k).toBitVec.setWidth 32).toNat = (Host.addrOf k).toUInt64.toNat := by
    rw [BitVec.toNat_setWidth]
    exact Nat.mod_eq_of_lt hlt
  refine ⟨by rw [htoNat]; exact hmod, ?_⟩
  apply Int64.toBitVec_inj.mp
  apply BitVec.eq_of_toNat_eq
  rw [Int64.toBitVec_ofBitVec, BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth, htoNat]
  exact Nat.mod_eq_of_lt (Nat.lt_trans hlt (by decide))

theorem rv32ValsInRegs_congr {r₁ r₂ : RegFile 32} :
    ∀ {regs : List Reg} {ts : List Ty} {xs : Tup Val ts},
      (∀ r ∈ regs, r₂.get r = r₁.get r) →
      Rv32ValsInRegs r₁ regs xs → Rv32ValsInRegs r₂ regs xs
  | regs, [], (), _, _ => by cases regs <;> trivial
  | [], _ :: _, _, _, h => h
  | r :: rs, _ :: _, (_, xs), heq, ⟨hr, hrs⟩ =>
    ⟨by rw [heq r List.mem_cons_self]; exact hr,
     rv32ValsInRegs_congr (fun r' hr' => heq r' (List.mem_cons_of_mem _ hr')) hrs⟩

theorem argRegs_nodup : argRegs.Nodup := by decide
theorem retRegs_nodup : retRegs.Nodup := by decide

theorem argRegs_ne_x0 : ∀ r ∈ argRegs, r ≠ .x0 := by decide
theorem argRegs_ne_t3 : ∀ r ∈ argRegs, r ≠ .t3 := by decide
theorem argRegs_ne_sp : ∀ r ∈ argRegs, r ≠ .sp := by decide
theorem argRegs_ne_ra : ∀ r ∈ argRegs, r ≠ .ra := by decide
theorem sp_not_mem_argRegs : Reg.sp ∉ argRegs := by simp [argRegs]
theorem argRegs_disj_calleeSaved : ∀ r ∈ calleeSaved, r ∉ argRegs := by
  intro r hr; simp only [calleeSaved, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [argRegs]

theorem retRegs_ne_x0 : ∀ r ∈ retRegs, r ≠ .x0 := by decide
theorem retRegs_ne_t3 : ∀ r ∈ retRegs, r ≠ .t3 := by decide
theorem retRegs_ne_sp : ∀ r ∈ retRegs, r ≠ .sp := by decide
theorem retRegs_ne_ra : ∀ r ∈ retRegs, r ≠ .ra := by decide
theorem sp_not_mem_retRegs : Reg.sp ∉ retRegs := by simp [retRegs]
theorem retRegs_disj_calleeSaved : ∀ r ∈ calleeSaved, r ∉ retRegs := by
  intro r hr; simp only [calleeSaved, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [retRegs]

theorem scratch_not_mem_calleeSaved : ∀ r ∈ calleeSaved, r ∉ scratchRegs := by
  intro r hr; simp only [calleeSaved, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [scratchRegs]
theorem t3_not_mem_calleeSaved : ∀ r ∈ calleeSaved, r ≠ .t3 := by decide
theorem sp_not_mem_calleeSaved : ∀ r ∈ calleeSaved, r ≠ .sp := by decide
theorem isAligned_W32_setWidth32_of_mod4 {a : BitVec 64} (h : a.toNat % 4 = 0) :
    isAligned .W32 (a.setWidth 32) = true := by
  rw [isAligned_W32_iff, BitVec.toNat_setWidth]
  have hdvd : 4 ∣ 2 ^ 32 := ⟨2 ^ 30, by decide⟩
  rw [Nat.mod_mod_of_dvd _ hdvd]
  exact h

/-- Update `BodyStateOk` and `SlotEnvRel` after writing canonical value `w` for `v : Val rTy`
into slot `vs.length` while modifying only scratch registers. -/
theorem bodyStateOk_set_slot
    {initRegs r' : RegFile 32} {ra sp1 : BitVec 32} {numSlots : Nat} {R_body : Mem 32 → Prop}
    {s : MachineData 32} {dmem' : Mem 32} {slots : List (BitVec 32)} {m32 : Mem 32} {m64 : Mem 64}
    {vs : List ((t : Ty) × Val t)} {rTy : Ty} {v : Val rTy} {w : BitVec 32}
    (hbody : BodyStateOk initRegs ra sp1 numSlots R_body s slots m32 m64)
    (hvs : SlotEnvRel vs slots)
    (hnv_lt : vs.length < numSlots)
    (hscr : ScratchOnly s.regs r')
    (hdmem' : dmem' =⋆ SlotMem (s.regs.get .sp) (slots.set vs.length w) ⋆ Eq m32 ⋆ R_body)
    (hv : Rv32ValHolds w rTy v) :
    BodyStateOk initRegs ra sp1 numSlots R_body { s with regs := r', dmem := dmem' }
        (slots.set vs.length w) m32 m64 ∧
      SlotEnvRel (⟨rTy, v⟩ :: vs) (slots.set vs.length w) := by
  obtain ⟨hspEq, hcs, hslen, ⟨hraLt, hraVal⟩, hemb, _⟩ := hbody
  have hnv_slots : vs.length < slots.length := by omega
  refine ⟨⟨(scratchOnly_sp hscr).trans hspEq,
    fun r hr => (hscr r (scratch_not_mem_calleeSaved r hr)).trans (hcs r hr),
    by simpa using hslen,
    ⟨by simpa using hraLt, by rw [List.getElem_set_ne (by omega)]; exact hraVal⟩,
    hemb, by rwa [hspEq] at hdmem'⟩, ?_⟩
  refine slotEnvRel_cons ?_ (by simpa using hnv_slots) (by simpa using hv)
  exact slotEnvRel_of_agree hvs (by simp [hvs.1]) fun _ _ => List.getElem?_set_ne (by omega)

theorem ra_not_mem_calleeSaved : ∀ r ∈ calleeSaved, r ≠ .ra := by decide

/-! ## 3. Helper Sequence WP Lemmas -/

section SequenceHelpers

variable [Host] {Q : MachineData 32 → Prop} {E : Int64 → MachineData 32 → Prop} {s : MachineData 32}

/-- Storing `ts.length` consecutive registers holding `xs` into slots `[slot, slot + ts.length)`
populates `TupSlotsHold`, preserves all slots outside `[slot, slot + ts.length)`, and modifies
at most `.t3`. -/
theorem emitStoreRegsToSlots_wp :
    ∀ (regs : List Reg) {ts : List Ty} (slot : Nat) {code : List Directive},
      emitStoreRegsToSlots regs slot ts.length = some code →
      (∀ r ∈ regs, r ≠ .t3) →
      ∀ {s : MachineData 32} {slots : List (BitVec 32)} {R : Mem 32 → Prop} {xs : Tup Val ts},
        (s.regs.get .sp).toNat % 4 = 0 →
        (s.dmem =⋆ SlotMem (s.regs.get .sp) slots ⋆ R) →
        Rv32ValsInRegs s.regs regs xs →
        slot + ts.length ≤ slots.length →
        (∀ r' dmem' (slots' : List (BitVec 32)),
          RegsEqOutside [.t3] s.regs r' →
          (dmem' =⋆ SlotMem (s.regs.get .sp) slots' ⋆ R) →
          slots'.length = slots.length →
          (∀ i < slot, slots'[i]? = slots[i]?) →
          (∀ i, slot + ts.length ≤ i → slots'[i]? = slots[i]?) →
          TupSlotsHold slots' slot xs →
          Q { s with regs := r', dmem := dmem' }) →
        Program.wp .rv32im code Q E s
  | regs, [], slot, code, hemit, _, s, slots, R, (), _, hmem, _, _, hQ => by
    have heq : code = [] := by
      cases regs <;> (change some [] = some code at hemit; exact (Option.some.inj hemit).symm)
    subst heq
    exact Program.wp_nil
      (hQ s.regs s.dmem slots (regsEqOutside_refl _ _) hmem rfl
        (fun _ _ => rfl) (fun _ _ => rfl) trivial)
  | [], _ :: _, _, _, hemit, _, _, _, _, _, _, _, _, _, _ => by cases hemit
  | r :: rs, t :: ts, slot, code, hemit, hne, s, slots, R, (v, vs), hsp, hmem, ⟨hv, hvs⟩,
      hlen, hQ => by
    change (emitStoreRegsToSlots rs (slot + 1) ts.length).map
      (fun rest => emitStoreSlot r slot ++ rest) = some code at hemit
    cases hrest : emitStoreRegsToSlots rs (slot + 1) ts.length with
    | none => rw [hrest] at hemit; cases hemit
    | some cRest =>
      rw [hrest] at hemit; injection hemit with hemit
      subst hemit
      have hr_ne : r ≠ .t3 := hne r List.mem_cons_self
      have hslot_lt : slot < slots.length := by simp at hlen; omega
      apply Program.wp_append
      apply emitStoreSlot_wp r slot hr_ne hsp hmem hslot_lt
      intro r1 dmem1 h1 hmem1
      have hsp1 : r1.get .sp = s.regs.get .sp := h1 .sp (by simp)
      have hvs1 : Rv32ValsInRegs r1 rs vs :=
        rv32ValsInRegs_congr (fun r' hr' => h1 r' (by
          simp only [List.mem_singleton]
          exact hne r' (List.mem_cons_of_mem _ hr'))) hvs
      let slots1 := slots.set slot (s.regs.get r)
      apply emitStoreRegsToSlots_wp rs (slot + 1) hrest
        (fun r' hr' => hne r' (List.mem_cons_of_mem _ hr'))
        (by rwa [hsp1]) (by rw [hsp1]; exact hmem1) hvs1 (by simp at hlen ⊢; omega)
      intro r2 dmem2 slots2 h2 hmem2 hlen2 hlo hhi htup
      rw [hsp1] at hmem2
      refine hQ r2 dmem2 slots2 (regsEqOutside_trans h1 h2) hmem2
        (by simpa [slots1] using hlen2) ?_ ?_ ?_
      · intro i hi
        rw [hlo i (by omega)]
        exact List.getElem?_set_ne (by omega)
      · intro i hi
        simp only [List.length_cons] at hi
        rw [hhi i (by omega)]
        exact List.getElem?_set_ne (by omega)
      · have hslot_lt2 : slot < slots2.length := by rw [hlen2]; simpa [slots1] using hslot_lt
        have hget : slots2[slot] = s.regs.get r := by
          have hq := hlo slot (Nat.lt_succ_self _)
          rw [List.getElem?_eq_getElem hslot_lt2,
              List.getElem?_set_self hslot_lt] at hq
          exact Option.some.inj hq
        exact ⟨⟨hslot_lt2, by rw [hget]; exact hv⟩, htup⟩

/-- Loading an operand tuple `args` into distinct non-`x0`, non-`t3` registers `regs`
populates `Rv32ValsInRegs`, preserves `dmem`, and modifies only `regs ++ [.t3]`. -/
theorem emitLoadArgsToRegs_wp (slotOf : Nat → Nat) :
    ∀ (regs : List Reg) {ts : List Ty} (args : Tup (Arg K) ts) {code : List Directive},
      emitLoadArgsToRegs slotOf regs args = some code →
      regs.Nodup →
      (∀ r ∈ regs, r ≠ .x0 ∧ r ≠ .t3 ∧ r ≠ .sp) →
      ∀ {s : MachineData 32} {slots : List (BitVec 32)} {R : Mem 32 → Prop} {xs : Tup Val ts},
        (s.regs.get .sp).toNat % 4 = 0 →
        (s.dmem =⋆ SlotMem (s.regs.get .sp) slots ⋆ R) →
        ArgsHolds slots slotOf args xs →
        (∀ r', RegsEqOutside (regs ++ [.t3]) s.regs r' →
          Rv32ValsInRegs r' regs xs →
          Q { s with regs := r' }) →
        Program.wp .rv32im code Q E s
  | regs, [], (), code, hemit, _, _, s, _, _, (), _, _, _, hQ => by
    have heq : code = [] := by
      cases regs <;> (change some [] = some code at hemit; exact (Option.some.inj hemit).symm)
    subst heq
    exact Program.wp_nil (hQ s.regs (regsEqOutside_refl _ _) (by cases regs <;> trivial))
  | [], _ :: _, _, _, hemit, _, _, _, _, _, _, _, _, _, _ => by cases hemit
  | r :: rs, t :: ts, (a, as), code, hemit, hnd, hok, s, slots, R, (v, vs), hsp, hmem,
      ⟨ha, has⟩, hQ => by
    change (match emitLoadArg r t a slotOf, emitLoadArgsToRegs slotOf rs as with
      | some cA, some cRest => some (cA ++ cRest)
      | _, _ => none) = some code at hemit
    cases hA : emitLoadArg r t a slotOf with
    | none => rw [hA] at hemit; cases hemit
    | some cA =>
      cases hRest : emitLoadArgsToRegs slotOf rs as with
      | none => rw [hA, hRest] at hemit; cases hemit
      | some cRest =>
        rw [hA, hRest] at hemit; injection hemit with hemit
        subst hemit
        rw [List.nodup_cons] at hnd
        have hr_ok := hok r List.mem_cons_self
        apply Program.wp_append
        apply emitLoadArg_wp r hr_ok.1 t a slotOf hA hsp hmem ha
        intro r1 h1 hv1
        have hsp1 : r1.get .sp = s.regs.get .sp :=
          h1 .sp (by simp [hr_ok.2.2.symm])
        apply emitLoadArgsToRegs_wp slotOf rs as hRest hnd.2
          (fun r' hr' => hok r' (List.mem_cons_of_mem _ hr'))
          (by rwa [hsp1]) (by rw [hsp1]; exact hmem) has
        intro r2 h2 hvs2
        have hr_eq : r2.get r = r1.get r := by
          apply h2 r
          simp only [List.mem_append, List.mem_singleton, not_or]
          exact ⟨hnd.1, hr_ok.2.1⟩
        refine hQ r2 ?_ ⟨by rw [hr_eq]; exact hv1, hvs2⟩
        refine regsEqOutside_trans (regsEqOutside_mono ?_ h1) (regsEqOutside_mono ?_ h2)
        · intro x hx
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl <;> simp
        · intro x hx
          simp only [List.mem_append, List.mem_singleton] at hx ⊢
          rcases hx with hx | rfl
          · exact Or.inl (List.mem_cons_of_mem _ hx)
          · exact Or.inr rfl

private theorem emitArgsToTmp_wp (slotOf : Nat → Nat) :
    ∀ {ts : List Ty} (args : Tup (Arg K) ts) (tmpSlot : Nat) {code : List Directive},
      emitArgsToTmp slotOf args tmpSlot = some code →
      ∀ {s : MachineData 32} {slots : List (BitVec 32)} {R : Mem 32 → Prop} {xs : Tup Val ts},
        (s.regs.get .sp).toNat % 4 = 0 →
        (s.dmem =⋆ SlotMem (s.regs.get .sp) slots ⋆ R) →
        ArgsHolds slots slotOf args xs →
        (∀ (slots' : List (BitVec 32)),
          slots'.length = slots.length →
          (∀ i < tmpSlot, slots'[i]? = slots[i]?) →
          ArgsHolds slots' slotOf args xs) →
        tmpSlot + ts.length ≤ slots.length →
        (∀ r' dmem' (slots' : List (BitVec 32)),
          ScratchOnly s.regs r' →
          (dmem' =⋆ SlotMem (s.regs.get .sp) slots' ⋆ R) →
          slots'.length = slots.length →
          (∀ i < tmpSlot, slots'[i]? = slots[i]?) →
          (∀ i, tmpSlot + ts.length ≤ i → slots'[i]? = slots[i]?) →
          TupSlotsHold slots' tmpSlot xs →
          Q { s with regs := r', dmem := dmem' }) →
        Program.wp .rv32im code Q E s
  | [], (), tmpSlot, code, hemit, s, slots, R, (), _, hmem, _, _, _, hQ => by
    change some [] = some code at hemit
    injection hemit with hemit; subst hemit
    exact Program.wp_nil
      (hQ s.regs s.dmem slots (regsEqOutside_refl _ _) hmem rfl
        (fun _ _ => rfl) (fun _ _ => rfl) trivial)
  | t :: ts, (a, as), tmpSlot, code, hemit, s, slots, R, (v, vs), hsp, hmem, ⟨ha, has⟩,
      hpres, hlen, hQ => by
    change (match emitLoadArg .t0 t a slotOf, emitArgsToTmp slotOf as (tmpSlot + 1) with
      | some cA, some cRest => some (cA ++ emitStoreSlot .t0 tmpSlot ++ cRest)
      | _, _ => none) = some code at hemit
    cases hA : emitLoadArg .t0 t a slotOf with
    | none => rw [hA] at hemit; cases hemit
    | some cA =>
      cases hRest : emitArgsToTmp slotOf as (tmpSlot + 1) with
      | none => rw [hA, hRest] at hemit; cases hemit
      | some cRest =>
        rw [hA, hRest] at hemit; injection hemit with hemit
        subst hemit
        have htmp_lt : tmpSlot < slots.length := by simp at hlen; omega
        apply Program.wp_append; apply Program.wp_append
        apply emitLoadArg_wp .t0 (by decide) t a slotOf hA hsp hmem ha
        intro r1 h1 hv1
        have hscr1 : ScratchOnly s.regs r1 :=
          regsEqOutside_mono
            (fun r hr => by simp at hr; rcases hr with rfl | rfl <;> simp [scratchRegs]) h1
        have hsp1 := scratchOnly_sp hscr1
        apply emitStoreSlot_wp .t0 tmpSlot (by decide) (by rwa [hsp1])
          (by rw [hsp1]; exact hmem) htmp_lt
        intro r2 dmem2 h2 hmem2
        have hscr2 : ScratchOnly s.regs r2 :=
          regsEqOutside_trans hscr1
            (regsEqOutside_mono (fun r hr => by simp at hr; subst hr; simp [scratchRegs]) h2)
        have hsp2 := scratchOnly_sp hscr2
        rw [hsp1] at hmem2
        let slots1 := slots.set tmpSlot (r1.get .t0)
        have hagree1 : ∀ i < tmpSlot, slots1[i]? = slots[i]? := fun i hi =>
          List.getElem?_set_ne (by omega)
        have has1 : ArgsHolds slots1 slotOf as vs :=
          (hpres slots1 (by simp [slots1]) hagree1).2
        have hpres1 : ∀ (slots' : List (BitVec 32)),
            slots'.length = slots1.length →
            (∀ i < tmpSlot + 1, slots'[i]? = slots1[i]?) →
            ArgsHolds slots' slotOf as vs := fun slots' hlen' hag =>
          (hpres slots' (by simpa [slots1] using hlen') fun i hi =>
            (hag i (by omega)).trans (hagree1 i hi)).2
        apply emitArgsToTmp_wp slotOf as (tmpSlot + 1) hRest
          (by rwa [hsp2]) (by rw [hsp2]; exact hmem2) has1 hpres1
          (by simp [slots1] at hlen ⊢; omega)
        intro r3 dmem3 slots3 hscr3 hmem3 hlen3 hlo hhi htup
        rw [hsp2] at hmem3
        refine hQ r3 dmem3 slots3 (regsEqOutside_trans hscr2 hscr3) hmem3
          (by simpa [slots1] using hlen3) ?_ ?_ ?_
        · intro i hi
          rw [hlo i (by omega)]
          exact hagree1 i hi
        · intro i hi
          simp only [List.length_cons] at hi
          rw [hhi i (by omega)]
          exact List.getElem?_set_ne (by omega)
        · have htmp_lt3 : tmpSlot < slots3.length := by rw [hlen3]; simpa [slots1] using htmp_lt
          have hget : slots3[tmpSlot] = r1.get .t0 := by
            have hq := hlo tmpSlot (Nat.lt_succ_self _)
            rw [List.getElem?_eq_getElem htmp_lt3, List.getElem?_set_self htmp_lt] at hq
            exact Option.some.inj hq
          exact ⟨⟨htmp_lt3, by rw [hget]; exact hv1⟩, htup⟩

private theorem emitCopyFromTmp_dstSlotPairs_wp :
    ∀ {ts : List Ty} (dstBase tmpBase : Nat)
      {s : MachineData 32} {slots : List (BitVec 32)} {R : Mem 32 → Prop} {xs : Tup Val ts},
      (s.regs.get .sp).toNat % 4 = 0 →
      (s.dmem =⋆ SlotMem (s.regs.get .sp) slots ⋆ R) →
      dstBase + ts.length ≤ tmpBase →
      tmpBase + ts.length ≤ slots.length →
      TupSlotsHold slots tmpBase xs →
      (∀ r' dmem' (slots' : List (BitVec 32)),
        ScratchOnly s.regs r' →
        (dmem' =⋆ SlotMem (s.regs.get .sp) slots' ⋆ R) →
        slots'.length = slots.length →
        (∀ i < dstBase, slots'[i]? = slots[i]?) →
        (∀ i, dstBase + ts.length ≤ i → slots'[i]? = slots[i]?) →
        TupSlotsHold slots' dstBase xs →
        Q { s with regs := r', dmem := dmem' }) →
      Program.wp .rv32im (emitCopyFromTmp (dstSlotPairs dstBase ts.length) tmpBase) Q E s
  | [], dstBase, tmpBase, s, slots, R, (), _, hmem, _, _, _, hQ =>
    Program.wp_nil
      (hQ s.regs s.dmem slots (regsEqOutside_refl _ _) hmem rfl
        (fun _ _ => rfl) (fun _ _ => rfl) trivial)
  | t :: ts, dstBase, tmpBase, s, slots, R, (v, vs), hsp, hmem, hdisj, hlen,
      ⟨⟨htmp_lt, hv⟩, hrest⟩, hQ => by
    change Program.wp .rv32im
      (emitLoadSlot .t0 tmpBase ++ emitStoreSlot .t0 dstBase ++
        emitCopyFromTmp (dstSlotPairs (dstBase + 1) ts.length) (tmpBase + 1)) Q E s
    have hdst_lt : dstBase < slots.length := by simp at hdisj hlen; omega
    apply Program.wp_append; apply Program.wp_append
    apply emitLoadSlot_wp .t0 tmpBase hsp hmem htmp_lt
    intro r1 h1 ht0
    have hscr1 : ScratchOnly s.regs r1 :=
      regsEqOutside_mono
        (fun r hr => by simp at hr; rcases hr with rfl | rfl <;> simp [scratchRegs]) h1
    have hsp1 := scratchOnly_sp hscr1
    apply emitStoreSlot_wp .t0 dstBase (by decide) (by rwa [hsp1])
      (by rw [hsp1]; exact hmem) hdst_lt
    intro r2 dmem2 h2 hmem2
    have hscr2 : ScratchOnly s.regs r2 :=
      regsEqOutside_trans hscr1
        (regsEqOutside_mono (fun r hr => by simp at hr; subst hr; simp [scratchRegs]) h2)
    have hsp2 := scratchOnly_sp hscr2
    rw [hsp1, ht0 (by decide)] at hmem2
    let slots1 := slots.set dstBase (slots[tmpBase])
    have hrest1 : TupSlotsHold slots1 (tmpBase + 1) vs :=
      tupSlotsHold_of_agree hrest (by simp [slots1] at hlen ⊢; omega) fun k hk =>
        List.getElem?_set_ne (by simp at hdisj; omega)
    apply emitCopyFromTmp_dstSlotPairs_wp (dstBase + 1) (tmpBase + 1)
      (by rwa [hsp2]) (by rw [hsp2]; exact hmem2)
      (by simp at hdisj; omega) (by simp [slots1] at hlen ⊢; omega) hrest1
    intro r3 dmem3 slots3 hscr3 hmem3 hlen3 hlo hhi htup
    rw [hsp2] at hmem3
    refine hQ r3 dmem3 slots3 (regsEqOutside_trans hscr2 hscr3) hmem3
      (by simpa [slots1] using hlen3) ?_ ?_ ?_
    · intro i hi
      rw [hlo i (by omega)]
      exact List.getElem?_set_ne (by omega)
    · intro i hi
      rw [hhi i (by simp at hi; omega)]
      exact List.getElem?_set_ne (by simp at hi; omega)
    · have hdst_lt3 : dstBase < slots3.length := by rw [hlen3]; simpa [slots1] using hdst_lt
      have hget : slots3[dstBase] = slots[tmpBase] := by
        have hq := hlo dstBase (Nat.lt_succ_self _)
        rw [List.getElem?_eq_getElem hdst_lt3, List.getElem?_set_self hdst_lt] at hq
        exact Option.some.inj hq
      exact ⟨⟨hdst_lt3, by rw [hget]; exact hv⟩, htup⟩

/-- Complete soundness of `emitParallelArgMoves`: transfers `args` into
`[dstBase, dstBase + ts.length)` via disjoint scratch slots `[tmpBase, tmpBase + ts.length)`,
preserving all slots `< dstBase` and `≥ tmpBase + ts.length`, modifying only scratch registers. -/
theorem emitParallelArgMoves_wp {ts : List Ty} (args : Tup (Arg K) ts) (nv dstBase tmpBase : Nat)
    {code : List Directive}
    (hemit : emitParallelArgMoves args (slotOfDepth nv) dstBase tmpBase = some code)
    {s : MachineData 32} {slots : List (BitVec 32)} {R : Mem 32 → Prop}
    {vs : List ((t : Ty) × Val t)} {args' : Tup (Arg Val) ts}
    (hnv : vs.length = nv)
    (hsp : (s.regs.get .sp).toNat % 4 = 0)
    (hmem : s.dmem =⋆ SlotMem (s.regs.get .sp) slots ⋆ R)
    (hvs : SlotEnvRel vs slots)
    (hda : denoteArgs vs args = some args')
    (hnv_le : nv ≤ tmpBase)
    (hdst_le : dstBase + ts.length ≤ tmpBase)
    (htmp_le : tmpBase + ts.length ≤ slots.length)
    (hQ : ∀ r' dmem' (slots' : List (BitVec 32)),
      ScratchOnly s.regs r' →
      (dmem' =⋆ SlotMem (s.regs.get .sp) slots' ⋆ R) →
      slots'.length = slots.length →
      (∀ i < dstBase, slots'[i]? = slots[i]?) →
      (∀ i, tmpBase + ts.length ≤ i → slots'[i]? = slots[i]?) →
      TupSlotsHold slots' dstBase (vals args') →
      Q { s with regs := r', dmem := dmem' }) :
    Program.wp .rv32im code Q E s := by
  unfold emitParallelArgMoves at hemit
  cases hp1 : emitArgsToTmp (slotOfDepth nv) args tmpBase with
  | none => simp [hp1] at hemit
  | some phase1 =>
    simp only [hp1, Option.map_some, Option.some.injEq] at hemit
    subst hemit
    subst hnv
    have hargs : ArgsHolds slots (slotOfDepth vs.length) args (vals args') :=
      argsHolds_of_denoteArgs hvs hda
    have hpres : ∀ (slots' : List (BitVec 32)),
        slots'.length = slots.length →
        (∀ i < tmpBase, slots'[i]? = slots[i]?) →
        ArgsHolds slots' (slotOfDepth vs.length) args (vals args') := fun slots' hlen' hag =>
      argsHolds_of_denoteArgs
        (slotEnvRel_of_agree hvs (by rw [hlen']; exact hvs.1) fun i hi => hag i (by omega)) hda
    apply Program.wp_append
    apply emitArgsToTmp_wp (slotOfDepth vs.length) args tmpBase hp1 hsp hmem hargs hpres htmp_le
    intro r1 dmem1 slots1 hscr1 hmem1 hlen1 hlo1 hhi1 htup1
    have hsp1 := scratchOnly_sp hscr1
    apply emitCopyFromTmp_dstSlotPairs_wp dstBase tmpBase
      (by rwa [hsp1]) (by rw [hsp1]; exact hmem1) hdst_le (by rw [hlen1]; exact htmp_le) htup1
    intro r2 dmem2 slots2 hscr2 hmem2 hlen2 hlo2 hhi2 htup2
    rw [hsp1] at hmem2
    refine hQ r2 dmem2 slots2 (regsEqOutside_trans hscr1 hscr2) hmem2
      (hlen2.trans hlen1) ?_ ?_ htup2
    · intro i hi
      rw [hlo2 i hi, hlo1 i (by omega)]
    · intro i hi
      rw [hhi2 i (by omega), hhi1 i hi]

/-! ### Control-Flow Single-Instruction CPS Helpers -/

/-- CPS chaining rule: run a straight-line fragment `p` at index `k` via `Program.wp`, then
continue with an `Eventually` derivation from `Host.addrOf (k + p.length)`. -/
theorem step1_of_wp_cps {p : Program} {s : MachineData 32}
    {post : MachineState 32 → Prop} {k : Nat}
    (hk : WP.IsInfixAt p Host.prog k)
    (hwp : p.wp .rv32im
      (fun s' => Eventually (step1 .rv32im Host.exe) post ⟨s', Host.addrOf (k + p.length)⟩)
      (fun _ _ => False) s) :
    Eventually (step1 .rv32im Host.exe) post ⟨s, Host.addrOf k⟩ :=
  eventually_trans _ _ _ _ (hwp k hk) fun st h =>
    match h with
    | .inl ⟨hpc, hev⟩ => by cases st; dsimp only at hpc hev; rwa [hpc]
    | .inr hf => False.elim hf

theorem step_jal_x0 {k : Nat} {lbl : Label} {post : MachineState 32 → Prop}
    {s : MachineData 32}
    (hk : Host.prog[k]? = some (.instr ⟨.JAL .x0 (.label lbl)⟩))
    (hnext : Eventually (step1 .rv32im Host.exe) post ⟨s, Kraken.label! lbl⟩) :
    Eventually (step1 .rv32im Host.exe) post ⟨s, Host.addrOf k⟩ := by
  apply Host.eventually_of_interp_cps .rv32im hk
  change (Operation.interp .rv32im (.JAL .x0 (.label lbl))
    ⟨Host.addrOf k, Host.addrOf (k + 1)⟩ s _ _).All _
  dsimp only [Operation.interp, MachineData.setReg, ConstExpr.evalBranchTarget, ConstExpr.interp!,
    Kraken.Effects.All]
  simpa [RegFile.set_x0] using hnext

theorem step_jal_ra {k : Nat} {g : Label} {post : MachineState 32 → Prop}
    {s : MachineData 32}
    (hk : Host.prog[k]? = some (.instr ⟨.JAL .ra (.label g)⟩))
    (hnext : Eventually (step1 .rv32im Host.exe) post
      ⟨{ s with regs := s.regs.set .ra ((Host.addrOf (k + 1)).toBitVec.setWidth 32) },
       Kraken.label! g⟩) :
    Eventually (step1 .rv32im Host.exe) post ⟨s, Host.addrOf k⟩ := by
  apply Host.eventually_of_interp_cps .rv32im hk
  change (Operation.interp .rv32im (.JAL .ra (.label g))
    ⟨Host.addrOf k, Host.addrOf (k + 1)⟩ s _ _).All _
  dsimp only [Operation.interp, MachineData.setReg, ConstExpr.evalBranchTarget, ConstExpr.interp!,
    Kraken.Effects.All]
  simpa using hnext

theorem step_jalr_ret {k : Nat} {ra : BitVec 32} {post : MachineState 32 → Prop}
    {s : MachineData 32}
    (hk : Host.prog[k]? = some (.instr ⟨.JALR .x0 .ra (.int64 0)⟩))
    (hra : s.regs.get .ra = ra)
    (hmod4 : ra.toNat % 4 = 0)
    (hpost : post ⟨s, Int64.ofBitVec (ra.zeroExtend 64)⟩) :
    Eventually (step1 .rv32im Host.exe) post ⟨s, Host.addrOf k⟩ := by
  apply Host.eventually_of_interp_cps .rv32im hk
  change (Operation.interp .rv32im (.JALR .x0 .ra (.int64 0))
    ⟨Host.addrOf k, Host.addrOf (k + 1)⟩ s _ _).All _
  dsimp only [Operation.interp, MachineData.setReg, RegFile.set_x0, Kraken.Effects.All]
  have h0 : (ConstExpr.interp! (.int64 0)
      ⟨Host.addrOf k, Host.addrOf (k + 1)⟩).toBitVec.setWidth 32 = 0#32 := rfl
  have hclr : (s.regs.get .ra + 0#32) &&& ~~~1#32 = ra := by
    rw [hra]; exact ra_clear_lsb_of_mod4 hmod4
  have hbit1 : ra.getLsbD 1 = false := by
    simp only [BitVec.getLsbD, Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.pow_one]
    have hdiv : (ra.toNat / 2) % 2 = 0 := by omega
    simp [hdiv]
  rw [h0, hclr, hbit1]
  simp only [Bool.false_eq_true, ↓reduceIte, Kraken.Effects.All]
  exact Eventually.done _ hpost

theorem step_bne_t0_x0 {k : Nat} {lbl : Label} {b : Bool} {post : MachineState 32 → Prop}
    {s : MachineData 32}
    (hk : Host.prog[k]? = some (.instr ⟨.BNE .t0 .x0 (.label lbl)⟩))
    (ht0 : s.regs.get .t0 = BitVec.ofNat 32 b.toNat)
    (htrue : b = true → Eventually (step1 .rv32im Host.exe) post ⟨s, Kraken.label! lbl⟩)
    (hfalse : b = false → Eventually (step1 .rv32im Host.exe) post ⟨s, Host.addrOf (k + 1)⟩) :
    Eventually (step1 .rv32im Host.exe) post ⟨s, Host.addrOf k⟩ := by
  apply Host.eventually_of_interp_cps .rv32im hk
  change (Operation.interp .rv32im (.BNE .t0 .x0 (.label lbl))
    ⟨Host.addrOf k, Host.addrOf (k + 1)⟩ s _ _).All _
  dsimp only [Operation.interp]
  cases b with
  | true =>
    have hne : (s.regs.get .t0 != s.regs.get .x0) = true := by
      rw [ht0, RegFile.get_x0]; decide
    rw [hne]
    simpa [ConstExpr.evalBranchTarget, ConstExpr.interp!, Kraken.Effects.All] using htrue rfl
  | false =>
    have heq : (s.regs.get .t0 != s.regs.get .x0) = false := by
      rw [ht0, RegFile.get_x0]; decide
    rw [heq]
    simpa [Kraken.Effects.All] using hfalse rfl

end SequenceHelpers

/-! ## 4. Stack-Frame Separation Helpers -/

section FrameSepHelpers

theorem split_frame {sp0 sp1 : BitVec 32} {numSlots pad fb calleeBudget bound : Nat}
    {m32 dmem : Mem 32} {R : Mem 32 → Prop}
    (hsp1 : sp1 = sp0 - BitVec.ofNat 32 fb)
    (hfb : 4 * (numSlots + 1) + pad = fb)
    (hbound : fb + calleeBudget = bound)
    (hfit : bound ≤ 2 ^ 32)
    (hmem : dmem =⋆ Eq m32 ⋆ Reserve bound sp0 ⋆ R) :
    ∃ slots : List (BitVec 32),
      slots.length = numSlots + 1 ∧
      (dmem =⋆ SlotMem sp1 slots ⋆ Eq m32 ⋆
        (Reserve calleeBudget sp1 ⋆
          Owned pad (sp1 + BitVec.ofNat 32 (4 * (numSlots + 1))) ⋆ R)) := by
  have hres : Reserve bound sp0 = Reserve calleeBudget sp1 ⋆ Owned fb sp1 := by
    rw [← hbound, Nat.add_comm fb calleeBudget,
      reserve_split calleeBudget fb sp0 (by omega), ← hsp1]
  have hown : Owned fb sp1 =
      Owned (4 * (numSlots + 1)) sp1 ⋆ Owned pad (sp1 + BitVec.ofNat 32 (4 * (numSlots + 1))) := by
    rw [← hfb, Owned.split (4 * (numSlots + 1)) pad sp1 (by omega)]
  rw [hres, hown] at hmem
  have h1 : dmem =⋆ Owned (4 * (numSlots + 1)) sp1 ⋆
      (Eq m32 ⋆ (Reserve calleeBudget sp1 ⋆
        Owned pad (sp1 + BitVec.ofNat 32 (4 * (numSlots + 1))) ⋆ R)) := by
    have heq : Eq m32 ⋆ (Reserve calleeBudget sp1 ⋆
          (Owned (4 * (numSlots + 1)) sp1 ⋆
            Owned pad (sp1 + BitVec.ofNat 32 (4 * (numSlots + 1))))) ⋆ R =
        Owned (4 * (numSlots + 1)) sp1 ⋆
          (Eq m32 ⋆ (Reserve calleeBudget sp1 ⋆
            Owned pad (sp1 + BitVec.ofNat 32 (4 * (numSlots + 1))) ⋆ R)) := by
      simp only [sep_assoc]
      rw [sep_comm_l (Reserve calleeBudget sp1) (Owned (4 * (numSlots + 1)) sp1),
          sep_comm_l (Eq m32) (Owned (4 * (numSlots + 1)) sp1)]
    rwa [heq] at hmem
  obtain ⟨a, b, hu, hd, ha, hb⟩ := LeanQbe.T.sep_iff.mp h1
  obtain ⟨slots, hlen, hslots⟩ := slotMem_of_owned (by omega) ha
  refine ⟨slots, hlen, ?_⟩
  have h2 : dmem =⋆ SlotMem sp1 slots ⋆
      (Eq m32 ⋆ (Reserve calleeBudget sp1 ⋆
        Owned pad (sp1 + BitVec.ofNat 32 (4 * (numSlots + 1))) ⋆ R)) :=
    LeanQbe.T.sep_iff.mpr ⟨a, b, hu, hd, hslots, hb⟩
  rwa [← sep_assoc] at h2

theorem reassemble_frame {sp0 sp1 : BitVec 32} {numSlots pad fb calleeBudget bound : Nat}
    {slots : List (BitVec 32)} {m32 dmem : Mem 32} {R : Mem 32 → Prop}
    (hsp1 : sp1 = sp0 - BitVec.ofNat 32 fb)
    (hfb : 4 * (numSlots + 1) + pad = fb)
    (hbound : fb + calleeBudget = bound)
    (hfit : bound ≤ 2 ^ 32)
    (hlen : slots.length = numSlots + 1)
    (hmem : dmem =⋆ SlotMem sp1 slots ⋆ Eq m32 ⋆
      (Reserve calleeBudget sp1 ⋆ Owned pad (sp1 + BitVec.ofNat 32 (4 * (numSlots + 1))) ⋆ R)) :
    dmem =⋆ Eq m32 ⋆ Reserve bound sp0 ⋆ R := by
  have h1 : dmem =⋆ SlotMem sp1 slots ⋆
      (Eq m32 ⋆ (Reserve calleeBudget sp1 ⋆
        Owned pad (sp1 + BitVec.ofNat 32 (4 * (numSlots + 1))) ⋆ R)) := by
    rwa [sep_assoc] at hmem
  have h2 : dmem =⋆ Owned (4 * (numSlots + 1)) sp1 ⋆
      (Eq m32 ⋆ (Reserve calleeBudget sp1 ⋆
        Owned pad (sp1 + BitVec.ofNat 32 (4 * (numSlots + 1))) ⋆ R)) :=
    ExtHashMap.sep_mono
      (fun _ hx => by
        have := owned_of_slotMem (by rw [hlen]; omega) hx
        rwa [hlen] at this)
      (fun _ hy => hy) h1
  have hres : Reserve bound sp0 = Reserve calleeBudget sp1 ⋆ Owned fb sp1 := by
    rw [← hbound, Nat.add_comm fb calleeBudget,
      reserve_split calleeBudget fb sp0 (by omega), ← hsp1]
  have hown : Owned fb sp1 =
      Owned (4 * (numSlots + 1)) sp1 ⋆ Owned pad (sp1 + BitVec.ofNat 32 (4 * (numSlots + 1))) := by
    rw [← hfb, Owned.split (4 * (numSlots + 1)) pad sp1 (by omega)]
  rw [hres, hown]
  have heq : Owned (4 * (numSlots + 1)) sp1 ⋆
        (Eq m32 ⋆ (Reserve calleeBudget sp1 ⋆
          Owned pad (sp1 + BitVec.ofNat 32 (4 * (numSlots + 1))) ⋆ R)) =
      Eq m32 ⋆ (Reserve calleeBudget sp1 ⋆
        (Owned (4 * (numSlots + 1)) sp1 ⋆
          Owned pad (sp1 + BitVec.ofNat 32 (4 * (numSlots + 1))))) ⋆ R := by
    simp only [sep_assoc]
    rw [sep_comm_l (Owned (4 * (numSlots + 1)) sp1) (Eq m32),
        sep_comm_l (Owned (4 * (numSlots + 1)) sp1) (Reserve calleeBudget sp1)]
  rwa [← heq]

theorem split_callee_reserve {sp1 : BitVec 32} {calleeBound calleeBudget : Nat}
    {slots : List (BitVec 32)} {m32 dmem : Mem 32} {R_outer : Mem 32 → Prop}
    (hle : calleeBound ≤ calleeBudget) (hfit : calleeBudget ≤ 2 ^ 32)
    (hmem : dmem =⋆ SlotMem sp1 slots ⋆ Eq m32 ⋆ (Reserve calleeBudget sp1 ⋆ R_outer)) :
    dmem =⋆ Eq m32 ⋆ Reserve calleeBound sp1 ⋆
      (SlotMem sp1 slots ⋆
        Reserve (calleeBudget - calleeBound) (sp1 - BitVec.ofNat 32 calleeBound) ⋆ R_outer) := by
  have hres : Reserve calleeBudget sp1 =
      Reserve (calleeBudget - calleeBound) (sp1 - BitVec.ofNat 32 calleeBound) ⋆
        Reserve calleeBound sp1 := by
    have hsum : (calleeBudget - calleeBound) + calleeBound = calleeBudget := by omega
    have hsp := reserve_split (calleeBudget - calleeBound) calleeBound sp1 (by omega)
    rwa [hsum] at hsp
  rw [hres] at hmem
  have heq : SlotMem sp1 slots ⋆ Eq m32 ⋆
        (Reserve (calleeBudget - calleeBound) (sp1 - BitVec.ofNat 32 calleeBound) ⋆
          Reserve calleeBound sp1 ⋆ R_outer) =
      Eq m32 ⋆ Reserve calleeBound sp1 ⋆
        (SlotMem sp1 slots ⋆
          Reserve (calleeBudget - calleeBound) (sp1 - BitVec.ofNat 32 calleeBound) ⋆ R_outer) := by
    simp only [sep_assoc]
    rw [sep_comm_l (SlotMem sp1 slots) (Eq m32),
        sep_comm_l (SlotMem sp1 slots)
          (Reserve (calleeBudget - calleeBound) (sp1 - BitVec.ofNat 32 calleeBound)),
        sep_comm_l (SlotMem sp1 slots) (Reserve calleeBound sp1),
        sep_comm_l (Reserve (calleeBudget - calleeBound) (sp1 - BitVec.ofNat 32 calleeBound))
          (Reserve calleeBound sp1),
        sep_comm_l (Reserve (calleeBudget - calleeBound) (sp1 - BitVec.ofNat 32 calleeBound))
          (SlotMem sp1 slots)]
  rwa [← heq]

theorem reassemble_callee_reserve {sp1 : BitVec 32} {calleeBound calleeBudget : Nat}
    {slots : List (BitVec 32)} {m32 dmem : Mem 32} {R_outer : Mem 32 → Prop}
    (hle : calleeBound ≤ calleeBudget) (hfit : calleeBudget ≤ 2 ^ 32)
    (hmem : dmem =⋆ Eq m32 ⋆ Reserve calleeBound sp1 ⋆
      (SlotMem sp1 slots ⋆
        Reserve (calleeBudget - calleeBound) (sp1 - BitVec.ofNat 32 calleeBound) ⋆ R_outer)) :
    dmem =⋆ SlotMem sp1 slots ⋆ Eq m32 ⋆ (Reserve calleeBudget sp1 ⋆ R_outer) := by
  have hres : Reserve calleeBudget sp1 =
      Reserve (calleeBudget - calleeBound) (sp1 - BitVec.ofNat 32 calleeBound) ⋆
        Reserve calleeBound sp1 := by
    have hsum : (calleeBudget - calleeBound) + calleeBound = calleeBudget := by omega
    have hsp := reserve_split (calleeBudget - calleeBound) calleeBound sp1 (by omega)
    rwa [hsum] at hsp
  rw [hres]
  have heq : Eq m32 ⋆ Reserve calleeBound sp1 ⋆
        (SlotMem sp1 slots ⋆
          Reserve (calleeBudget - calleeBound) (sp1 - BitVec.ofNat 32 calleeBound) ⋆ R_outer) =
      SlotMem sp1 slots ⋆ Eq m32 ⋆
        (Reserve (calleeBudget - calleeBound) (sp1 - BitVec.ofNat 32 calleeBound) ⋆
          Reserve calleeBound sp1 ⋆ R_outer) := by
    simp only [sep_assoc]
    rw [sep_comm_l (Reserve calleeBound sp1) (SlotMem sp1 slots),
        sep_comm_l (Eq m32) (SlotMem sp1 slots),
        sep_comm_l (Reserve calleeBound sp1)
          (Reserve (calleeBudget - calleeBound) (sp1 - BitVec.ofNat 32 calleeBound))]
  rwa [← heq]

end FrameSepHelpers

end LeanQbe.T.Rv32
