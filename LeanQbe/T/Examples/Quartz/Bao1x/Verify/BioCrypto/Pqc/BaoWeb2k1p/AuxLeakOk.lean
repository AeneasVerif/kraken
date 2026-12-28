/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.BaoWeb2k1p.SampNttScan

/-!
# `AuxCoreLeakOk` Certificates for Shared Keccak Subroutines (`Pqc.BaoWeb2k1p.AuxLeakOk`)

Proves `AuxCoreLeakOk auxBase` (every `.fetch` targets a valid instruction boundary in
`sharedAuxImg ∪ sharedCoreImg`, every `.store` targets stack `[0x0c30, 0x1000)`) for all shared
Keccak subroutines (`loadBiMasksLeak`, `fromBiFastLeak`, `toBiXorTpLeak`, `kF1600LeakTrace`,
`permInitLeakTrace`, `unpackLanesLeakTrace`, `resetStateLeakTrace`, `saveSeedRLeakTrace`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.BaoWeb2k1p

open Kraken.RISCV
open Kraken.RISCV.CT

@[expose] public section

theorem auxCoreLeakOk_flatten {auxBase : BitVec 32} {ls : List (LeakTrace 32)}
    (h : ∀ l ∈ ls, AuxCoreLeakOk auxBase l) : AuxCoreLeakOk auxBase ls.flatten := by
  induction ls with
  | nil => exact auxCoreLeakOk_nil auxBase
  | cons l rest ih =>
    exact auxCoreLeakOk_append (h l (.head _)) (ih fun x hx => h x (.tail _ hx))

private theorem getD_dropWords16 (ws : List (BitVec 32)) (i : Nat) :
    (dropWords16 (i / 16) ws).getD (i % 16) 0#32 = ws.getD i 0#32 := by
  rw [dropWords16_eq_drop]
  simp only [List.getD_eq_getElem?_getD, List.getElem?_drop,
    show 16 * (i / 16) + i % 16 = i by omega]

noncomputable def checkCoreOffOk (off : Nat) : Bool :=
  off < 1768 && off % 2 == 0 &&
    (off % 4 != 2 ||
      (((dropWords16 (off / 4 / 16) sharedCoreWords).getD (off / 4 % 16) 0#32).extractLsb' 0
        16).extractLsb' 0 2 != 3#2)

theorem isAuxCorePc_of_coreOff {auxBase : BitVec 32} {off : Nat}
    (h : checkCoreOffOk off = true) :
    IsAuxCorePc auxBase (auxBase + 0x1e8#32 + BitVec.ofNat 32 off) := by
  unfold checkCoreOffOk at h
  rw [getD_dropWords16] at h
  simp only [Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, beq_iff_eq, ne_eq,
    decide_eq_true_eq] at h
  exact Or.inr ⟨off, h.1.1, h.1.2, rfl, fun h2 => h.2.resolve_left (fun hc => hc h2)⟩

theorem auxCoreLeakOk_cons_coreOff {auxBase : BitVec 32} {off sz : Nat} {tl : LeakTrace 32}
    (h : checkCoreOffOk off = true) (htl : AuxCoreLeakOk auxBase tl) :
    AuxCoreLeakOk auxBase (.fetch (auxBase + 0x1e8#32 + BitVec.ofNat 32 off) sz :: tl) :=
  ⟨fun pc' sz' hm => by
     rcases List.mem_cons.mp hm with heq | hmem
     · injection heq with hpc _; subst hpc; exact isAuxCorePc_of_coreOff h
     · exact htl.1 pc' sz' hmem,
   fun a mw hm => by
     rcases List.mem_cons.mp hm with heq | hmem
     · cases heq
     · exact htl.2 a mw hmem⟩

private theorem auxCoreLeakOk_mkFetchTrace_core {auxBase : BitVec 32} {baseOff : Nat}
    {ps : List (Nat × Nat)}
    (h : ps.all (fun p => checkCoreOffOk (baseOff + p.1)) = true) :
    AuxCoreLeakOk auxBase (mkFetchTrace (auxBase + 0x1e8#32 + BitVec.ofNat 32 baseOff) ps) := by
  induction ps with
  | nil => exact auxCoreLeakOk_nil auxBase
  | cons p rest ih =>
    simp only [List.all_cons, Bool.and_eq_true] at h
    unfold mkFetchTrace
    simp only [List.map_cons]
    have hpc : auxBase + 0x1e8#32 + BitVec.ofNat 32 baseOff + BitVec.ofNat 32 p.1 =
        auxBase + 0x1e8#32 + BitVec.ofNat 32 (baseOff + p.1) := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    refine ⟨fun pc' sz' hm => ?_, fun a mw hm => ?_⟩
    · rcases List.mem_cons.mp hm with heq | htl
      · injection heq with h1 _; subst h1; rw [hpc]; exact isAuxCorePc_of_coreOff h.1
      · exact (ih h.2).1 pc' sz' htl
    · rcases List.mem_cons.mp hm with heq | htl
      · cases heq
      · exact (ih h.2).2 a mw htl

private theorem auxCoreLeakOk_stkSlot {auxBase : BitVec 32} {slot : Nat} {mw : MemWidth}
    {tl : LeakTrace 32} (hslot : slot < 244) (htl : AuxCoreLeakOk auxBase tl) :
    AuxCoreLeakOk auxBase (.store (kStkBase + BitVec.ofNat 32 (4 * slot)) mw :: tl) :=
  auxCoreLeakOk_cons_stkStore
    (by simp only [kStkBase, BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
    (by simp only [kStkBase, BitVec.toNat_add, BitVec.toNat_ofNat]; omega) htl

theorem auxCoreLeakOk_loadBiMasks (auxBase retPc : BitVec 32) :
    AuxCoreLeakOk auxBase (loadBiMasksLeak (auxBase + 0x1e8#32) retPc) := by
  unfold loadBiMasksLeak
  exact auxCoreLeakOk_cons_coreOff (by decide) <|
    auxCoreLeakOk_cons_coreOff (by decide) <|
    auxCoreLeakOk_cons_coreOff (by decide) <|
    auxCoreLeakOk_cons_other (by simp) (by simp) <|
    auxCoreLeakOk_cons_coreOff (by decide) <|
    auxCoreLeakOk_cons_other (by simp) (by simp) <|
    auxCoreLeakOk_cons_coreOff (by decide) <|
    auxCoreLeakOk_cons_other (by simp) (by simp) <|
    auxCoreLeakOk_cons_coreOff (by decide) <|
    auxCoreLeakOk_cons_other (by simp) (by simp) <|
    auxCoreLeakOk_cons_coreOff (by decide) <|
    auxCoreLeakOk_cons_other (by simp) (by simp) (auxCoreLeakOk_nil auxBase)

private theorem auxCoreLeakOk_biSwap16 (auxBase retPc : BitVec 32) :
    AuxCoreLeakOk auxBase (biSwap16Leak (auxBase + 0x1e8#32) retPc) := by
  unfold biSwap16Leak
  refine auxCoreLeakOk_append (auxCoreLeakOk_mkFetchTrace_core (baseOff := 0x014) (by decide)) ?_
  rw [BitVec.add_assoc, show (0x014#32 : BitVec 32) + 0x16#32 = BitVec.ofNat 32 0x02a by decide]
  exact auxCoreLeakOk_cons_coreOff (by decide) <|
    auxCoreLeakOk_cons_other (by simp) (by simp) (auxCoreLeakOk_nil auxBase)

private theorem auxCoreLeakOk_biShuf (auxBase retPc : BitVec 32) :
    AuxCoreLeakOk auxBase (biShufLeak (auxBase + 0x1e8#32) retPc) := by
  unfold biShufLeak
  refine auxCoreLeakOk_append (auxCoreLeakOk_mkFetchTrace_core (baseOff := 0x02c) (by decide)) ?_
  rw [BitVec.add_assoc, show (0x02c#32 : BitVec 32) + 0x3e#32 = BitVec.ofNat 32 0x06a by decide]
  exact auxCoreLeakOk_cons_coreOff (by decide) <|
    auxCoreLeakOk_cons_other (by simp) (by simp) (auxCoreLeakOk_nil auxBase)

private theorem auxCoreLeakOk_biUnshuf (auxBase retPc : BitVec 32) :
    AuxCoreLeakOk auxBase (biUnshufLeak (auxBase + 0x1e8#32) retPc) := by
  unfold biUnshufLeak
  refine auxCoreLeakOk_append (auxCoreLeakOk_mkFetchTrace_core (baseOff := 0x084) (by decide)) ?_
  rw [BitVec.add_assoc, show (0x084#32 : BitVec 32) + 0x3e#32 = BitVec.ofNat 32 0x0c2 by decide]
  exact auxCoreLeakOk_cons_coreOff (by decide) <|
    auxCoreLeakOk_cons_other (by simp) (by simp) (auxCoreLeakOk_nil auxBase)

theorem auxCoreLeakOk_fromBiFast (auxBase retPc : BitVec 32) :
    AuxCoreLeakOk auxBase (fromBiFastLeak (auxBase + 0x1e8#32) retPc) := by
  unfold fromBiFastLeak
  dsimp only
  have hcoreAdd : ∀ a b : BitVec 32,
      (auxBase + 0x1e8#32 + a) + b = auxBase + 0x1e8#32 + (a + b) := fun _ _ => BitVec.add_assoc ..
  simp only [List.append_assoc, hcoreAdd]
  refine auxCoreLeakOk_append ?_ <| auxCoreLeakOk_append (auxCoreLeakOk_biSwap16 auxBase _) <|
    auxCoreLeakOk_append ?_ <| auxCoreLeakOk_append (auxCoreLeakOk_biShuf auxBase _) <|
    auxCoreLeakOk_append (auxCoreLeakOk_mkFetchTrace_core (baseOff := 0x06c) (by decide)) <|
    auxCoreLeakOk_append ?_ <| auxCoreLeakOk_append (auxCoreLeakOk_biShuf auxBase _) <|
    auxCoreLeakOk_append (auxCoreLeakOk_mkFetchTrace_core (baseOff := 0x06c) (by decide)) ?_
  · rw [show (0x06c#32 : BitVec 32) + 0#32 = BitVec.ofNat 32 0x06c by decide]
    exact auxCoreLeakOk_cons_coreOff (by decide) <|
      auxCoreLeakOk_cons_other (by simp) (by simp) (auxCoreLeakOk_nil auxBase)
  · rw [show (0x06c#32 : BitVec 32) + 4#32 = BitVec.ofNat 32 0x070 by decide]
    exact auxCoreLeakOk_cons_coreOff (by decide) <|
      auxCoreLeakOk_cons_other (by simp) (by simp) (auxCoreLeakOk_nil auxBase)
  · rw [show (0x06c#32 : BitVec 32) + 12#32 = BitVec.ofNat 32 0x078 by decide]
    exact auxCoreLeakOk_cons_coreOff (by decide) <|
      auxCoreLeakOk_cons_other (by simp) (by simp) (auxCoreLeakOk_nil auxBase)
  · rw [show (0x06c#32 : BitVec 32) + 22#32 = BitVec.ofNat 32 0x082 by decide]
    exact auxCoreLeakOk_cons_coreOff (by decide) <|
      auxCoreLeakOk_cons_other (by simp) (by simp) (auxCoreLeakOk_nil auxBase)

theorem auxCoreLeakOk_toBiXorTp (auxBase retPc : BitVec 32) (lane : Fin 25) :
    AuxCoreLeakOk auxBase (toBiXorTpLeak (auxBase + 0x1e8#32) retPc lane) := by
  unfold toBiXorTpLeak
  dsimp only
  have hl := lane.isLt
  simp only [List.append_assoc]
  refine auxCoreLeakOk_append ?_ <| auxCoreLeakOk_append (auxCoreLeakOk_biUnshuf auxBase _) <|
    auxCoreLeakOk_append (auxCoreLeakOk_mkFetchTrace_core (baseOff := 0x0c4) (by decide)) <|
    auxCoreLeakOk_append ?_ <| auxCoreLeakOk_append (auxCoreLeakOk_biUnshuf auxBase _) <|
    auxCoreLeakOk_append (auxCoreLeakOk_mkFetchTrace_core (baseOff := 0x0c4) (by decide)) <|
    auxCoreLeakOk_append ?_ <| auxCoreLeakOk_append (auxCoreLeakOk_biSwap16 auxBase _) ?_
  · rw [BitVec.add_assoc (auxBase + 0x1e8#32), show (0x0c4#32 : BitVec 32) + 0#32 =
      BitVec.ofNat 32 0x0c4 by decide]
    exact auxCoreLeakOk_cons_coreOff (by decide) <|
      auxCoreLeakOk_cons_other (by simp) (by simp) (auxCoreLeakOk_nil auxBase)
  · rw [BitVec.add_assoc (auxBase + 0x1e8#32), show (0x0c4#32 : BitVec 32) + 8#32 =
      BitVec.ofNat 32 0x0cc by decide]
    exact auxCoreLeakOk_cons_coreOff (by decide) <|
      auxCoreLeakOk_cons_other (by simp) (by simp) (auxCoreLeakOk_nil auxBase)
  · rw [BitVec.add_assoc (auxBase + 0x1e8#32), show (0x0c4#32 : BitVec 32) + 16#32 =
      BitVec.ofNat 32 0x0d4 by decide]
    exact auxCoreLeakOk_cons_coreOff (by decide) <|
      auxCoreLeakOk_cons_other (by simp) (by simp) (auxCoreLeakOk_nil auxBase)
  · have hcoreAdd : ∀ a b : BitVec 32,
        (auxBase + 0x1e8#32 + a) + b = auxBase + 0x1e8#32 + (a + b) := fun _ _ =>
          BitVec.add_assoc ..
    simp only [hcoreAdd]
    rw [show (0x0c4#32 : BitVec 32) + 20#32 = BitVec.ofNat 32 0x0d8 by decide,
      show (0x0c4#32 : BitVec 32) + 24#32 = BitVec.ofNat 32 0x0dc by decide,
      show (0x0c4#32 : BitVec 32) + 28#32 = BitVec.ofNat 32 0x0e0 by decide,
      show (0x0c4#32 : BitVec 32) + 32#32 = BitVec.ofNat 32 0x0e4 by decide,
      show (0x0c4#32 : BitVec 32) + 36#32 = BitVec.ofNat 32 0x0e8 by decide,
      show (0x0c4#32 : BitVec 32) + 40#32 = BitVec.ofNat 32 0x0ec by decide,
      show (0x0c4#32 : BitVec 32) + 44#32 = BitVec.ofNat 32 0x0f0 by decide]
    exact auxCoreLeakOk_cons_coreOff (by decide) <|
      auxCoreLeakOk_cons_other (by simp) (by simp) <|
      auxCoreLeakOk_cons_coreOff (by decide) <|
      auxCoreLeakOk_cons_coreOff (by decide) <|
      auxCoreLeakOk_stkSlot (by omega) <|
      auxCoreLeakOk_cons_coreOff (by decide) <|
      auxCoreLeakOk_cons_other (by simp) (by simp) <|
      auxCoreLeakOk_cons_coreOff (by decide) <|
      auxCoreLeakOk_cons_coreOff (by decide) <|
      auxCoreLeakOk_stkSlot (by omega) <|
      auxCoreLeakOk_cons_coreOff (by decide) <|
      auxCoreLeakOk_cons_other (by simp) (by simp) (auxCoreLeakOk_nil auxBase)

private noncomputable def checkKLeakOpOk : KLeakOp → Bool
  | .fetch off _ => checkCoreOffOk (0x110 + off)
  | .storeStk _ slot => slot < 52
  | .loadStk _ _ | .loadRo _ => true

/-- 16-stride `List.all` keeping kernel `decide` recursion depth `≤ N / 16`. -/
private noncomputable def all16 {α : Type} (p : α → Bool) : List α → Bool
  | a0 :: a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: a7 ::
    a8 :: a9 :: a10 :: a11 :: a12 :: a13 :: a14 :: a15 :: rest =>
    p a0 && p a1 && p a2 && p a3 && p a4 && p a5 && p a6 && p a7 &&
    p a8 && p a9 && p a10 && p a11 && p a12 && p a13 && p a14 && p a15 && all16 p rest
  | [] => true
  | a :: rest => p a && all16 p rest

private theorem all16_eq_all {α : Type} (p : α → Bool) :
    ∀ xs : List α, all16 p xs = xs.all p := by
  intro xs
  match xs with
  | a0 :: a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: a7 ::
    a8 :: a9 :: a10 :: a11 :: a12 :: a13 :: a14 :: a15 :: rest =>
    unfold all16
    rw [all16_eq_all p rest]
    simp only [List.all_cons, Bool.and_assoc]
  | [] => rfl
  | [_] | [_, _] | [_, _, _] | [_, _, _, _] | [_, _, _, _, _] | [_, _, _, _, _, _]
  | [_, _, _, _, _, _, _] | [_, _, _, _, _, _, _, _] | [_, _, _, _, _, _, _, _, _]
  | [_, _, _, _, _, _, _, _, _, _] | [_, _, _, _, _, _, _, _, _, _, _]
  | [_, _, _, _, _, _, _, _, _, _, _, _] | [_, _, _, _, _, _, _, _, _, _, _, _, _]
  | [_, _, _, _, _, _, _, _, _, _, _, _, _, _]
  | [_, _, _, _, _, _, _, _, _, _, _, _, _, _, _] => simp [all16]

private noncomputable def isWord0Mis32 (w : BitVec 32) : Bool :=
  let lo := w.extractLsb' 0 16
  let hi := w.extractLsb' 16 16
  lo.extractLsb' 0 2 == 3#2 || !(hi.extractLsb' 0 2 == 3#2)

private theorem kRoundWords_0mis32 : kRoundWords.all isWord0Mis32 = true := by
  rw [← all16_eq_all]
  decide

private theorem stepKRoundOp_leak_ok {off sz : Nat} {op : Operation} {st st1 : KSymState}
    {lk1 : List KLeakOp} (hoff : checkCoreOffOk (0x110 + off) = true)
    (hstep : stepKRoundOp off sz op st = some (st1, lk1)) :
    lk1.all checkKLeakOpOk = true := by
  have h1 : ([.fetch off sz] : List KLeakOp).all checkKLeakOpOk = true := by
    simp [checkKLeakOpOk, hoff]
  have hL : ∀ b s, ([.fetch off sz, .loadStk b s] : List KLeakOp).all checkKLeakOpOk = true :=
    fun _ _ => by simp [checkKLeakOpOk, hoff]
  have hR : ∀ w, ([.fetch off sz, .loadRo w] : List KLeakOp).all checkKLeakOpOk = true :=
    fun _ => by simp [checkKLeakOpOk, hoff]
  have hS : ∀ b s, s < 52 →
      ([.fetch off sz, .storeStk b s] : List KLeakOp).all checkKLeakOpOk = true :=
    fun _ _ hs => by simp [checkKLeakOpOk, hoff, hs]
  cases op with
  | XOR _ rs1 rs2 | AND _ rs1 rs2 | OR _ rs1 rs2 =>
    unfold stepKRoundOp at hstep; dsimp only at hstep
    cases h1r : st.regs.get rs1 <;> cases h2r : st.regs.get rs2 <;>
      rw [h1r, h2r] at hstep <;> cases hstep; exact h1
  | ADD _ rs1 rs2 =>
    unfold stepKRoundOp at hstep; dsimp only at hstep
    by_cases h0 : (rs1 == .x0) = true
    · rw [ite_eq_left h0] at hstep
      injection hstep with hp; injection hp with _ hlk; subst hlk; exact h1
    · rw [ite_eq_right h0] at hstep
      cases h1r : st.regs.get rs1 <;> cases h2r : st.regs.get rs2 <;>
        rw [h1r, h2r] at hstep <;> cases hstep; exact h1
  | XORI _ rs1 imm =>
    cases imm with
    | int64 _ =>
      unfold stepKRoundOp at hstep; dsimp only at hstep
      cases h1r : st.regs.get rs1 <;> rw [h1r] at hstep <;> cases hstep; exact h1
    | _ => cases hstep
  | ADDI _ rs1 imm =>
    cases imm with
    | int64 iv =>
      unfold stepKRoundOp at hstep; dsimp only at hstep
      cases h1r : st.regs.get rs1 with
      | dstPtr w =>
        rw [h1r] at hstep; dsimp only at hstep
        by_cases c1 : (iv == 100) = true
        · rw [ite_eq_left c1] at hstep
          injection hstep with hp; injection hp with _ hlk; subst hlk; exact h1
        · rw [ite_eq_right c1] at hstep
          by_cases c2 : (iv == -100 && decide (25 ≤ w)) = true
          · rw [ite_eq_left c2] at hstep
            injection hstep with hp; injection hp with _ hlk; subst hlk; exact h1
          · rw [ite_eq_right c2] at hstep; cases hstep
      | roPtr w =>
        rw [h1r] at hstep; dsimp only at hstep
        by_cases c1 : (iv == 8) = true
        · rw [ite_eq_left c1] at hstep
          injection hstep with hp; injection hp with _ hlk; subst hlk; exact h1
        · rw [ite_eq_right c1] at hstep; cases hstep
      | _ => rw [h1r] at hstep; cases hstep
    | _ => cases hstep
  | SLLI _ rs1 sh | SRLI _ rs1 sh =>
    unfold stepKRoundOp at hstep; dsimp only at hstep
    by_cases hsh : sh < 32
    · rw [ite_eq_left hsh] at hstep
      cases h1r : st.regs.get rs1 <;> rw [h1r] at hstep <;> cases hstep; exact h1
    · rw [ite_eq_right hsh] at hstep; cases hstep
  | LW _ mem =>
    rcases mem with ⟨base, imm⟩
    cases imm with
    | int64 iv =>
      unfold stepKRoundOp at hstep; dsimp only at hstep
      by_cases hcond : (decide (iv.toBitVec.toNat < 256) && (iv.toBitVec.toNat % 4 == 0)) = true
      · rw [ite_eq_left hcond] at hstep
        cases hb : st.regs.get base with
        | srcPtr w =>
          rw [hb] at hstep; dsimp only at hstep
          split at hstep
          · injection hstep with hp; injection hp with _ hlk; subst hlk; exact hL _ _
          · split at hstep
            · injection hstep with hp; injection hp with _ hlk; subst hlk; exact hL _ _
            · split at hstep
              · cases hd : st.dO4 <;> rw [hd] at hstep <;> cases hstep; exact hL _ _
              · split at hstep
                · injection hstep with hp; injection hp with _ hlk; subst hlk; exact hL _ _
                · cases hstep
        | roPtr w =>
          rw [hb] at hstep; dsimp only at hstep
          split at hstep
          · injection hstep with hp; injection hp with _ hlk; subst hlk; exact hR _
          · split at hstep
            · injection hstep with hp; injection hp with _ hlk; subst hlk; exact hR _
            · split at hstep
              · injection hstep with hp; injection hp with _ hlk; subst hlk; exact hR _
              · cases hstep
        | _ => rw [hb] at hstep; cases hstep
      · rw [ite_eq_right hcond] at hstep; cases hstep
    | _ => cases hstep
  | SW rs2 mem =>
    rcases mem with ⟨base, imm⟩
    cases imm with
    | int64 iv =>
      unfold stepKRoundOp at hstep; dsimp only at hstep
      by_cases hcond : (decide (iv.toBitVec.toNat < 256) && (iv.toBitVec.toNat % 4 == 0)) = true
      · rw [ite_eq_left hcond] at hstep
        cases hb : st.regs.get base with
        | srcPtr w =>
          rw [hb] at hstep; dsimp only at hstep
          split at hstep
          · cases hr2 : st.regs.get rs2 <;> rw [hr2] at hstep <;> cases hstep
            exact hS _ 50 (by decide)
          · cases hstep
        | dstPtr w =>
          rw [hb] at hstep; dsimp only at hstep
          by_cases hlt52 : w + iv.toBitVec.toNat / 4 < 52
          · rw [ite_eq_left hlt52] at hstep
            split at hstep
            · injection hstep with hp; injection hp with _ hlk; subst hlk; exact hS _ _ hlt52
            · cases hstep
          · rw [ite_eq_right hlt52] at hstep; cases hstep
        | _ => rw [hb] at hstep; cases hstep
      · rw [ite_eq_right hcond] at hstep; cases hstep
    | _ => cases hstep
  | _ => cases hstep

private theorem wordsToHalfwords_getElem_even (ws : List (BitVec 32)) (j : Nat) (hj :
  j < ws.length) :
    (wordsToHalfwords ws)[2 * j]'(by rw [wordsToHalfwords_length]; omega) =
      (ws[j]'hj).extractLsb' 0 16 := by
  induction ws generalizing j with
  | nil => cases hj
  | cons w rest ih =>
    cases j with
    | zero => rfl
    | succ j' =>
      simp only [wordsToHalfwords, List.map_cons, List.flatten_cons, word32ToHalfwords,
        List.cons_append, List.nil_append, show 2 * (j' + 1) = (2 * j' + 1) + 1 by omega,
        List.getElem_cons_succ]
      exact ih j' (by simpa using hj)

private theorem wordsToHalfwords_getElem_odd (ws : List (BitVec 32)) (j : Nat) (hj :
  j < ws.length) :
    (wordsToHalfwords ws)[2 * j + 1]'(by rw [wordsToHalfwords_length]; omega) =
      (ws[j]'hj).extractLsb' 16 16 := by
  induction ws generalizing j with
  | nil => cases hj
  | cons w rest ih =>
    cases j with
    | zero => rfl
    | succ j' =>
      simp only [wordsToHalfwords, List.map_cons, List.flatten_cons, word32ToHalfwords,
        List.cons_append, List.nil_append, show 2 * (j' + 1) + 1 = (2 * j' + 1 + 1) + 1 by omega,
        List.getElem_cons_succ]
      exact ih j' (by simpa using hj)

private theorem kRound_getD_eq_core (j : Nat) (hj : j < 369) :
    kRoundWords[j]'(by rw [kRoundWords_len]; exact hj) = sharedCoreWords.getD (68 + j) 0#32 := by
  have h1 : kRoundWords[j]'(by rw [kRoundWords_len]; exact hj) =
      ((sharedCoreWords.drop 68).take 369)[j]'(by
        rw [List.length_take, List.length_drop, sharedCoreWords_len]; omega) := by
    simp only [kRoundWords_eq]
  rw [h1, List.getElem_take, List.getElem_drop, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem (by rw [sharedCoreWords_len]; omega), Option.getD_some]

private theorem runHalfsSym_leak_ok :
    ∀ (n k : Nat) (hs : List (BitVec 16)) (st : KSymState) (acc : List KLeakOp)
      (k' : Nat) (hs' : List (BitVec 16)) (st' : KSymState) (acc' : List KLeakOp),
      hs = (wordsToHalfwords kRoundWords).drop k →
      (k % 2 = 1 →
        ((sharedCoreWords.getD (68 + k / 2) 0#32).extractLsb' 0 16).extractLsb' 0 2 ≠ 3#2) →
      acc.all checkKLeakOpOk = true →
      runHalfsSym n k hs st acc = some (k', hs', st', acc') →
      hs' = (wordsToHalfwords kRoundWords).drop k' ∧
      (k' % 2 = 1 →
        ((sharedCoreWords.getD (68 + k' / 2) 0#32).extractLsb' 0 16).extractLsb' 0 2 ≠ 3#2) ∧
      acc'.all checkKLeakOpOk = true := by
  intro n
  induction n with
  | zero =>
    intro k hs st acc k' hs' st' acc' hhs hinv hacc hrun
    simp only [runHalfsSym, Option.some.injEq, Prod.mk.injEq] at hrun
    rcases hrun with ⟨rfl, rfl, rfl, rfl⟩
    exact ⟨hhs, hinv, hacc⟩
  | succ n ih =>
    intro k hs st acc k' hs' st' acc' hhs hinv hacc hrun
    unfold runHalfsSym at hrun
    cases hf : fetchHalfStream hs with
    | none => rw [hf] at hrun; cases hrun
    | some r =>
      rcases r with ⟨sz, ins, hs1⟩
      rw [hf] at hrun
      dsimp only at hrun
      cases hst : stepKRoundOp (2 * k) sz ins.op st with
      | none => rw [hst] at hrun; cases hrun
      | some p =>
        rcases p with ⟨st1, lk1⟩
        rw [hst] at hrun
        dsimp only at hrun
        have hfitK : 4 * kRoundWords.length ≤ 0x1000 := by rw [kRoundWords_len]; decide
        rw [hhs] at hf
        have hsnd := fetchHalfStream_sound hfitK hf
        have hklt : k < 2 * 369 := by
          have := hsnd.1; rw [wordsToByteArray_size, kRoundWords_len] at this; omega
        have hcoreOk : checkCoreOffOk (0x110 + 2 * k) = true := by
          unfold checkCoreOffOk
          rw [getD_dropWords16]
          simp only [Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, beq_iff_eq, ne_eq,
            decide_eq_true_eq]
          refine ⟨⟨by omega, by omega⟩, ?_⟩
          by_cases hodd : k % 2 = 1
          · right
            have hdiv : (0x110 + 2 * k) / 4 = 68 + k / 2 := by omega
            rw [hdiv]; exact hinv hodd
          · left; omega
        have hlk1 : lk1.all checkKLeakOpOk = true := stepKRoundOp_leak_ok hcoreOk hst
        have hacc1 : (lk1.reverse ++ acc).all checkKLeakOpOk = true := by
          rw [List.all_append, List.all_reverse, hlk1, hacc]; rfl
        have hinv1 : (k + sz / 2) % 2 = 1 →
            ((sharedCoreWords.getD (68 + (k + sz / 2) / 2) 0#32).extractLsb' 0 16).extractLsb' 0 2 ≠
              3#2 := by
          have hdropCons : (wordsToHalfwords kRoundWords).drop k =
              (wordsToHalfwords kRoundWords)[k]'(by
                rw [wordsToHalfwords_length, kRoundWords_len]; omega) ::
                (wordsToHalfwords kRoundWords).drop (k + 1) :=
            List.drop_eq_getElem_cons (by rw [wordsToHalfwords_length, kRoundWords_len]; omega)
          rw [hdropCons] at hf; unfold fetchHalfStream at hf; dsimp only at hf
          by_cases h32 : (((wordsToHalfwords kRoundWords)[k]'(by
              rw [wordsToHalfwords_length, kRoundWords_len]; omega)).extractLsb' 0 2 == 3#2) = true
          · rw [ite_eq_left h32] at hf
            cases htl : (wordsToHalfwords kRoundWords).drop (k + 1) with
            | nil => rw [htl] at hf; cases hf
            | cons hi16 _ =>
              rw [htl] at hf; dsimp only at hf
              cases hd : decode32 Xlen.RV32
                  (hi16 ++ (wordsToHalfwords kRoundWords)[k]'(by
                    rw [wordsToHalfwords_length, kRoundWords_len]; omega)) with
              | none => rw [hd] at hf; cases hf
              | some _ =>
                rw [hd] at hf; simp only [Option.some.injEq, Prod.mk.injEq] at hf
                rcases hf with ⟨rfl, _, _⟩
                intro hodd'
                have hodd : k % 2 = 1 := by omega
                have hj : k / 2 < kRoundWords.length := by rw [kRoundWords_len]; omega
                have hmis := List.all_eq_true.mp kRoundWords_0mis32 (kRoundWords[k / 2]'hj)
                  (List.getElem_mem hj)
                unfold isWord0Mis32 at hmis
                simp only [Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq,
                  beq_eq_false_iff_ne] at hmis
                have hloNe : ((kRoundWords[k / 2]'hj).extractLsb' 0 16).extractLsb' 0 2 ≠ 3#2 := by
                  rw [kRound_getD_eq_core (k / 2) (by omega)]; exact hinv hodd
                have hhiNe := hmis.resolve_left hloNe
                have hhiEq : (wordsToHalfwords kRoundWords)[k]'(by
                    rw [wordsToHalfwords_length, kRoundWords_len]; omega) =
                    (kRoundWords[k / 2]'hj).extractLsb' 16 16 := by
                  have hke : k = 2 * (k / 2) + 1 := by omega
                  simpa only [← hke] using wordsToHalfwords_getElem_odd kRoundWords (k / 2) hj
                rw [hhiEq] at h32
                exact absurd (beq_iff_eq.mp h32) hhiNe
          · rw [ite_eq_right h32] at hf
            cases hd : decode16 Xlen.RV32 ((wordsToHalfwords kRoundWords)[k]'(by
                rw [wordsToHalfwords_length, kRoundWords_len]; omega)) with
            | none => rw [hd] at hf; cases hf
            | some _ =>
              rw [hd] at hf; simp only [Option.some.injEq, Prod.mk.injEq] at hf
              rcases hf with ⟨rfl, _, _⟩
              intro hodd'
              have hev : k % 2 = 0 := by omega
              have hdiv : (k + 2 / 2) / 2 = k / 2 := by omega
              rw [hdiv]
              have hj : k / 2 < kRoundWords.length := by rw [kRoundWords_len]; omega
              rw [← kRound_getD_eq_core (k / 2) (by omega)]
              have hloEq : (wordsToHalfwords kRoundWords)[k]'(by
                  rw [wordsToHalfwords_length, kRoundWords_len]; omega) =
                  (kRoundWords[k / 2]'hj).extractLsb' 0 16 := by
                have hke : k = 2 * (k / 2) := by omega
                simpa only [← hke] using wordsToHalfwords_getElem_even kRoundWords (k / 2) hj
              rw [hloEq] at h32
              exact beq_eq_false_iff_ne.mp (Bool.eq_false_iff.mpr h32)
        exact ih (k + sz / 2) hs1 st1 (lk1.reverse ++ acc) k' hs' st' acc'
          hsnd.2.2 hinv1 hacc1 hrun

private theorem runHalfsSymSeq_leak_ok :
    ∀ (ns : List Nat) (k : Nat) (hs : List (BitVec 16)) (st : KSymState) (acc : List KLeakOp)
      (k' : Nat) (hs' : List (BitVec 16)) (st' : KSymState) (acc' : List KLeakOp),
      hs = (wordsToHalfwords kRoundWords).drop k →
      (k % 2 = 1 →
        ((sharedCoreWords.getD (68 + k / 2) 0#32).extractLsb' 0 16).extractLsb' 0 2 ≠ 3#2) →
      acc.all checkKLeakOpOk = true →
      runHalfsSymSeq ns k hs st acc = some (k', hs', st', acc') →
      acc'.all checkKLeakOpOk = true := by
  intro ns
  induction ns with
  | nil =>
    intro _ _ _ _ _ _ _ _ _ _ hacc hrun
    simp only [runHalfsSymSeq, Option.some.injEq, Prod.mk.injEq] at hrun
    rcases hrun with ⟨_, _, _, rfl⟩; exact hacc
  | cons n rest ih =>
    intro k hs st acc k' hs' st' acc' hhs hinv hacc hrun
    unfold runHalfsSymSeq at hrun
    cases hr : runHalfsSym n k hs st acc with
    | none => rw [hr] at hrun; cases hrun
    | some r =>
      rcases r with ⟨k1, hs1, st1, acc1⟩
      rw [hr] at hrun
      have ⟨hhs1, hinv1, hacc1⟩ :=
        runHalfsSym_leak_ok n k hs st acc k1 hs1 st1 acc1 hhs hinv hacc hr
      exact ih k1 hs1 st1 acc1 k' hs' st' acc' hhs1 hinv1 hacc1 hrun

private theorem checkKLeakPlanOk_ok : kRoundLeakPlan.all checkKLeakOpOk = true := by
  unfold kRoundLeakPlan
  cases hr : runKRoundHalfs543 with
  | none => rfl
  | some r =>
    rcases r with ⟨k', hs', st', lkRev⟩
    dsimp only
    rw [List.all_reverse]
    exact runHalfsSymSeq_leak_ok [200, 200, 143] 0 (wordsToHalfs8 kRoundWords) kSymInit []
      k' hs' st' lkRev (by rw [wordsToHalfs8_eq]; rfl) (by omega) rfl hr

private theorem auxCoreLeakOk_evalKLeak {auxBase roBase : BitVec 32} {srcOff dstOff r : Nat}
    (hsrc : srcOff + 52 ≤ 244) (hdst : dstOff + 52 ≤ 244) {ops : List KLeakOp}
    (hok : ops.all checkKLeakOpOk = true) :
    AuxCoreLeakOk auxBase (evalKLeak (auxBase + 0x1e8#32 + 0x110#32) roBase srcOff dstOff r ops) :=
      by
  induction ops with
  | nil => exact auxCoreLeakOk_nil auxBase
  | cons op rest ih =>
    simp only [List.all_cons, Bool.and_eq_true] at hok
    have hrest := ih hok.2
    cases op with
    | fetch off sz =>
      unfold evalKLeak
      have hpc : auxBase + 0x1e8#32 + 0x110#32 + BitVec.ofNat 32 off =
          auxBase + 0x1e8#32 + BitVec.ofNat 32 (0x110 + off) := by
        rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      refine ⟨fun pc' sz' hm => ?_, fun a mw hm => ?_⟩
      · rcases List.mem_cons.mp hm with heq | htl
        · injection heq with h1 _; subst h1; rw [hpc]; exact isAuxCorePc_of_coreOff hok.1
        · exact hrest.1 pc' sz' htl
      · rcases List.mem_cons.mp hm with heq | htl
        · cases heq
        · exact hrest.2 a mw htl
    | loadStk _ _ => exact auxCoreLeakOk_cons_other (by simp) (by simp) hrest
    | storeStk isSrc slot =>
      have hsl : slot < 52 := decide_eq_true_eq.mp hok.1
      unfold evalKLeak; dsimp only
      refine auxCoreLeakOk_stkSlot ?_ hrest
      cases isSrc <;> simp <;> omega
    | loadRo _ => exact auxCoreLeakOk_cons_other (by simp) (by simp) hrest

theorem auxCoreLeakOk_kF1600 (auxBase roBase : BitVec 32) :
    AuxCoreLeakOk auxBase (kF1600LeakTrace (auxBase + 0x1e8#32) roBase) := by
  unfold kF1600LeakTrace
  dsimp only
  have hcoreAdd : ∀ a b : BitVec 32,
      (auxBase + 0x1e8#32 + a) + b = auxBase + 0x1e8#32 + (a + b) := fun _ _ => BitVec.add_assoc ..
  refine auxCoreLeakOk_append (auxCoreLeakOk_append ?_ (auxCoreLeakOk_flatten ?_)) ?_
  · simp only [hcoreAdd]
    rw [show (0x0f4#32 : BitVec 32) + 0#32 = BitVec.ofNat 32 0x0f4 by decide,
      show (0x0f4#32 : BitVec 32) + 4#32 = BitVec.ofNat 32 0x0f8 by decide,
      show (0x0f4#32 : BitVec 32) + 8#32 = BitVec.ofNat 32 0x0fc by decide,
      show (0x0f4#32 : BitVec 32) + 12#32 = BitVec.ofNat 32 0x100 by decide,
      show (0x0f4#32 : BitVec 32) + 16#32 = BitVec.ofNat 32 0x104 by decide,
      show (0x0f4#32 : BitVec 32) + 20#32 = BitVec.ofNat 32 0x108 by decide,
      show (0x0f4#32 : BitVec 32) + 24#32 = BitVec.ofNat 32 0x10c by decide,
      show (0x0f4#32 : BitVec 32) + 26#32 = BitVec.ofNat 32 0x10e by decide]
    exact auxCoreLeakOk_cons_coreOff (by decide) <|
      auxCoreLeakOk_cons_coreOff (by decide) <|
      auxCoreLeakOk_cons_stkStore (by decide) (by decide) <|
      auxCoreLeakOk_cons_coreOff (by decide) <|
      auxCoreLeakOk_cons_stkStore (by decide) (by decide) <|
      auxCoreLeakOk_cons_coreOff (by decide) <|
      auxCoreLeakOk_cons_stkStore (by decide) (by decide) <|
      auxCoreLeakOk_cons_coreOff (by decide) <|
      auxCoreLeakOk_cons_coreOff (by decide) <|
      auxCoreLeakOk_cons_coreOff (by decide) <|
      auxCoreLeakOk_cons_coreOff (by decide) <|
      auxCoreLeakOk_cons_stkStore (by decide) (by decide) (auxCoreLeakOk_nil auxBase)
  · intro l hl
    rcases List.mem_map.mp hl with ⟨r, _, rfl⟩
    refine auxCoreLeakOk_append
      (auxCoreLeakOk_evalKLeak (by split <;> decide) (by split <;> decide) checkKLeakPlanOk_ok) ?_
    rw [hcoreAdd, show (0x6d4#32 : BitVec 32) + 0#32 = BitVec.ofNat 32 0x6d4 by decide]
    exact auxCoreLeakOk_cons_coreOff (by decide) <|
      auxCoreLeakOk_cons_other (by simp) (by simp) (auxCoreLeakOk_nil auxBase)
  · simp only [hcoreAdd]
    rw [show (0x6d4#32 : BitVec 32) + 4#32 = BitVec.ofNat 32 0x6d8 by decide,
      show (0x6d4#32 : BitVec 32) + 8#32 = BitVec.ofNat 32 0x6dc by decide,
      show (0x6d4#32 : BitVec 32) + 12#32 = BitVec.ofNat 32 0x6e0 by decide,
      show (0x6d4#32 : BitVec 32) + 16#32 = BitVec.ofNat 32 0x6e4 by decide,
      show (0x6d4#32 : BitVec 32) + 18#32 = BitVec.ofNat 32 0x6e6 by decide]
    exact auxCoreLeakOk_cons_coreOff (by decide) <|
      auxCoreLeakOk_cons_other (by simp) (by simp) <|
      auxCoreLeakOk_cons_coreOff (by decide) <|
      auxCoreLeakOk_cons_other (by simp) (by simp) <|
      auxCoreLeakOk_cons_coreOff (by decide) <|
      auxCoreLeakOk_cons_other (by simp) (by simp) <|
      auxCoreLeakOk_cons_coreOff (by decide) <|
      auxCoreLeakOk_cons_coreOff (by decide) (auxCoreLeakOk_nil auxBase)

theorem auxCoreLeakOk_permInit (auxBase : BitVec 32) :
    AuxCoreLeakOk auxBase (permInitLeakTrace auxBase) := by
  unfold permInitLeakTrace
  dsimp only
  simp only [List.append_assoc]
  refine auxCoreLeakOk_append ?_ <|
    auxCoreLeakOk_append (auxCoreLeakOk_kF1600 auxBase _) <|
    auxCoreLeakOk_append (auxCoreLeakOk_cons_other (by simp) (by simp) (auxCoreLeakOk_nil auxBase))
      ?_
  · simp only [BitVec.add_assoc]
    rw [show (0x120#32 : BitVec 32) + 0#32 = BitVec.ofNat 32 0x120 by decide,
      show (0x120#32 : BitVec 32) + 2#32 = BitVec.ofNat 32 0x122 by decide]
    exact auxCoreLeakOk_cons_auxFetch (by decide) (by decide) (by decide) <|
      auxCoreLeakOk_cons_stkStore (by decide) (by decide) <|
      auxCoreLeakOk_cons_auxFetch (by decide) (by decide) (by decide) <|
      auxCoreLeakOk_cons_other (by simp) (by simp) (auxCoreLeakOk_nil auxBase)
  · simp only [BitVec.add_assoc]
    rw [show (0x120#32 : BitVec 32) + 4#32 = BitVec.ofNat 32 0x124 by decide,
      show (0x120#32 : BitVec 32) + 8#32 = BitVec.ofNat 32 0x128 by decide,
      show (0x120#32 : BitVec 32) + 12#32 = BitVec.ofNat 32 0x12c by decide,
      show (0x120#32 : BitVec 32) + 16#32 = BitVec.ofNat 32 0x130 by decide,
      show (0x120#32 : BitVec 32) + 18#32 = BitVec.ofNat 32 0x132 by decide]
    exact auxCoreLeakOk_cons_auxFetch (by decide) (by decide) (by decide) <|
      auxCoreLeakOk_cons_auxFetch (by decide) (by decide) (by decide) <|
      auxCoreLeakOk_cons_auxFetch (by decide) (by decide) (by decide) <|
      auxCoreLeakOk_cons_auxFetch (by decide) (by decide) (by decide) <|
      auxCoreLeakOk_cons_other (by simp) (by simp) <|
      auxCoreLeakOk_cons_auxFetch (by decide) (by decide) (by decide) (auxCoreLeakOk_nil auxBase)

theorem auxCoreLeakOk_unpackLanes (auxBase retPc : BitVec 32) {lane0 outIdx count : Nat}
    (hout : outIdx + 2 * count ≤ 244) :
    AuxCoreLeakOk auxBase (unpackLanesLeakTrace auxBase retPc lane0 outIdx count) := by
  unfold unpackLanesLeakTrace
  dsimp only
  refine auxCoreLeakOk_append
    (auxCoreLeakOk_append (auxCoreLeakOk_append ?_ (auxCoreLeakOk_loadBiMasks auxBase _))
      (auxCoreLeakOk_flatten ?_)) ?_
  · simp only [BitVec.add_assoc]
    rw [show (0x134#32 : BitVec 32) + 0#32 = BitVec.ofNat 32 0x134 by decide,
      show (0x134#32 : BitVec 32) + 2#32 = BitVec.ofNat 32 0x136 by decide]
    exact auxCoreLeakOk_cons_auxFetch (by decide) (by decide) (by decide) <|
      auxCoreLeakOk_cons_stkStore (by decide) (by decide) <|
      auxCoreLeakOk_cons_auxFetch (by decide) (by decide) (by decide) <|
      auxCoreLeakOk_cons_other (by simp) (by simp) (auxCoreLeakOk_nil auxBase)
  · intro l hl
    rcases List.mem_map.mp hl with ⟨k, hk, rfl⟩
    have hklt : k < count := List.mem_range.mp hk
    refine auxCoreLeakOk_append (auxCoreLeakOk_append ?_ (auxCoreLeakOk_fromBiFast auxBase _)) ?_
    · simp only [BitVec.add_assoc]
      rw [show (0x134#32 : BitVec 32) + 4#32 = BitVec.ofNat 32 0x138 by decide,
        show (0x134#32 : BitVec 32) + 8#32 = BitVec.ofNat 32 0x13c by decide,
        show (0x134#32 : BitVec 32) + 12#32 = BitVec.ofNat 32 0x140 by decide,
        show (0x134#32 : BitVec 32) + 16#32 = BitVec.ofNat 32 0x144 by decide,
        show (0x134#32 : BitVec 32) + 20#32 = BitVec.ofNat 32 0x148 by decide,
        show (0x134#32 : BitVec 32) + 24#32 = BitVec.ofNat 32 0x14c by decide,
        show (0x134#32 : BitVec 32) + 28#32 = BitVec.ofNat 32 0x150 by decide,
        show (0x134#32 : BitVec 32) + 30#32 = BitVec.ofNat 32 0x152 by decide]
      exact auxCoreLeakOk_cons_auxFetch (by decide) (by decide) (by decide) <|
        auxCoreLeakOk_cons_other (by simp) (by simp) <|
        auxCoreLeakOk_cons_auxFetch (by decide) (by decide) (by decide) <|
        auxCoreLeakOk_cons_other (by simp) (by simp) <|
        auxCoreLeakOk_cons_auxFetch (by decide) (by decide) (by decide) <|
        auxCoreLeakOk_cons_auxFetch (by decide) (by decide) (by decide) <|
        auxCoreLeakOk_cons_auxFetch (by decide) (by decide) (by decide) <|
        auxCoreLeakOk_cons_auxFetch (by decide) (by decide) (by decide) <|
        auxCoreLeakOk_cons_auxFetch (by decide) (by decide) (by decide) <|
        auxCoreLeakOk_cons_auxFetch (by decide) (by decide) (by decide) <|
        auxCoreLeakOk_cons_other (by simp) (by simp) (auxCoreLeakOk_nil auxBase)
    · simp only [BitVec.add_assoc]
      rw [show (0x134#32 : BitVec 32) + 32#32 = BitVec.ofNat 32 0x154 by decide,
        show (0x134#32 : BitVec 32) + 36#32 = BitVec.ofNat 32 0x158 by decide,
        show (0x134#32 : BitVec 32) + 40#32 = BitVec.ofNat 32 0x15c by decide,
        show (0x134#32 : BitVec 32) + 42#32 = BitVec.ofNat 32 0x15e by decide,
        show (0x134#32 : BitVec 32) + 44#32 = BitVec.ofNat 32 0x160 by decide]
      exact auxCoreLeakOk_cons_auxFetch (by decide) (by decide) (by decide) <|
        auxCoreLeakOk_stkSlot (by omega) <|
        auxCoreLeakOk_cons_auxFetch (by decide) (by decide) (by decide) <|
        auxCoreLeakOk_stkSlot (by omega) <|
        auxCoreLeakOk_cons_auxFetch (by decide) (by decide) (by decide) <|
        auxCoreLeakOk_cons_auxFetch (by decide) (by decide) (by decide) <|
        auxCoreLeakOk_cons_auxFetch (by decide) (by decide) (by decide) <|
        auxCoreLeakOk_cons_other (by simp) (by simp) (auxCoreLeakOk_nil auxBase)
  · simp only [BitVec.add_assoc]
    rw [show (0x134#32 : BitVec 32) + 48#32 = BitVec.ofNat 32 0x164 by decide,
      show (0x134#32 : BitVec 32) + 50#32 = BitVec.ofNat 32 0x166 by decide]
    exact auxCoreLeakOk_cons_auxFetch (by decide) (by decide) (by decide) <|
      auxCoreLeakOk_cons_other (by simp) (by simp) <|
      auxCoreLeakOk_cons_auxFetch (by decide) (by decide) (by decide) <|
      auxCoreLeakOk_cons_other (by simp) (by simp) (auxCoreLeakOk_nil auxBase)

theorem auxCoreLeakOk_resetState (auxBase : BitVec 32) :
    AuxCoreLeakOk auxBase (resetStateLeakTrace auxBase) := by
  unfold resetStateLeakTrace
  dsimp only
  refine auxCoreLeakOk_append (auxCoreLeakOk_append ?_ (auxCoreLeakOk_flatten ?_)) ?_
  · simp only [BitVec.add_assoc]
    rw [show (0x0dc#32 : BitVec 32) + 0#32 = BitVec.ofNat 32 0x0dc by decide,
      show (0x0dc#32 : BitVec 32) + 2#32 = BitVec.ofNat 32 0x0de by decide]
    exact auxCoreLeakOk_cons_auxFetch (by decide) (by decide) (by decide) <|
      auxCoreLeakOk_cons_auxFetch (by decide) (by decide) (by decide) (auxCoreLeakOk_nil auxBase)
  · intro l hl
    rcases List.mem_map.mp hl with ⟨k, hk, rfl⟩
    have hklt : k < 50 := List.mem_range.mp hk
    simp only [BitVec.add_assoc]
    rw [show (0x0dc#32 : BitVec 32) + 4#32 = BitVec.ofNat 32 0x0e0 by decide,
      show (0x0dc#32 : BitVec 32) + 8#32 = BitVec.ofNat 32 0x0e4 by decide,
      show (0x0dc#32 : BitVec 32) + 12#32 = BitVec.ofNat 32 0x0e8 by decide]
    exact auxCoreLeakOk_cons_auxFetch (by decide) (by decide) (by decide) <|
      auxCoreLeakOk_stkSlot (by omega) <|
      auxCoreLeakOk_cons_auxFetch (by decide) (by decide) (by decide) <|
      auxCoreLeakOk_cons_auxFetch (by decide) (by decide) (by decide) <|
      auxCoreLeakOk_cons_other (by simp) (by simp) (auxCoreLeakOk_nil auxBase)
  · simp only [BitVec.add_assoc]
    rw [show (0x0dc#32 : BitVec 32) + 16#32 = BitVec.ofNat 32 0x0ec by decide,
      show (0x0dc#32 : BitVec 32) + 18#32 = BitVec.ofNat 32 0x0ee by decide,
      show (0x0dc#32 : BitVec 32) + 20#32 = BitVec.ofNat 32 0x0f0 by decide,
      show (0x0dc#32 : BitVec 32) + 22#32 = BitVec.ofNat 32 0x0f2 by decide,
      show (0x0dc#32 : BitVec 32) + 24#32 = BitVec.ofNat 32 0x0f4 by decide,
      show (0x0dc#32 : BitVec 32) + 26#32 = BitVec.ofNat 32 0x0f6 by decide,
      show (0x0dc#32 : BitVec 32) + 28#32 = BitVec.ofNat 32 0x0f8 by decide,
      show (0x0dc#32 : BitVec 32) + 30#32 = BitVec.ofNat 32 0x0fa by decide,
      show (0x0dc#32 : BitVec 32) + 32#32 = BitVec.ofNat 32 0x0fc by decide,
      show (0x0dc#32 : BitVec 32) + 34#32 = BitVec.ofNat 32 0x0fe by decide,
      show (0x0dc#32 : BitVec 32) + 36#32 = BitVec.ofNat 32 0x100 by decide,
      show (0x0dc#32 : BitVec 32) + 38#32 = BitVec.ofNat 32 0x102 by decide,
      show (0x0dc#32 : BitVec 32) + 40#32 = BitVec.ofNat 32 0x104 by decide,
      show (0x0dc#32 : BitVec 32) + 42#32 = BitVec.ofNat 32 0x106 by decide]
    exact auxCoreLeakOk_cons_auxFetch (by decide) (by decide) (by decide) <|
      auxCoreLeakOk_cons_auxFetch (by decide) (by decide) (by decide) <|
      auxCoreLeakOk_cons_stkStore (by decide) (by decide) <|
      auxCoreLeakOk_cons_auxFetch (by decide) (by decide) (by decide) <|
      auxCoreLeakOk_cons_stkStore (by decide) (by decide) <|
      auxCoreLeakOk_cons_auxFetch (by decide) (by decide) (by decide) <|
      auxCoreLeakOk_cons_stkStore (by decide) (by decide) <|
      auxCoreLeakOk_cons_auxFetch (by decide) (by decide) (by decide) <|
      auxCoreLeakOk_cons_stkStore (by decide) (by decide) <|
      auxCoreLeakOk_cons_auxFetch (by decide) (by decide) (by decide) <|
      auxCoreLeakOk_cons_stkStore (by decide) (by decide) <|
      auxCoreLeakOk_cons_auxFetch (by decide) (by decide) (by decide) <|
      auxCoreLeakOk_cons_stkStore (by decide) (by decide) <|
      auxCoreLeakOk_cons_auxFetch (by decide) (by decide) (by decide) <|
      auxCoreLeakOk_cons_stkStore (by decide) (by decide) <|
      auxCoreLeakOk_cons_auxFetch (by decide) (by decide) (by decide) <|
      auxCoreLeakOk_cons_stkStore (by decide) (by decide) <|
      auxCoreLeakOk_cons_auxFetch (by decide) (by decide) (by decide) <|
      auxCoreLeakOk_cons_stkStore (by decide) (by decide) <|
      auxCoreLeakOk_cons_auxFetch (by decide) (by decide) (by decide) <|
      auxCoreLeakOk_cons_stkStore (by decide) (by decide) <|
      auxCoreLeakOk_cons_auxFetch (by decide) (by decide) (by decide) <|
      auxCoreLeakOk_cons_stkStore (by decide) (by decide) <|
      auxCoreLeakOk_cons_auxFetch (by decide) (by decide) (by decide) <|
      auxCoreLeakOk_cons_stkStore (by decide) (by decide) <|
      auxCoreLeakOk_cons_auxFetch (by decide) (by decide) (by decide) (auxCoreLeakOk_nil auxBase)

theorem auxCoreLeakOk_saveSeedR (auxBase : BitVec 32) :
    AuxCoreLeakOk auxBase (saveSeedRLeakTrace auxBase) := by
  unfold saveSeedRLeakTrace
  dsimp only
  refine auxCoreLeakOk_append (auxCoreLeakOk_append ?_ (auxCoreLeakOk_flatten ?_)) ?_
  · simp only [BitVec.add_assoc]
    rw [show (0x108#32 : BitVec 32) + 0#32 = BitVec.ofNat 32 0x108 by decide,
      show (0x108#32 : BitVec 32) + 2#32 = BitVec.ofNat 32 0x10a by decide,
      show (0x108#32 : BitVec 32) + 4#32 = BitVec.ofNat 32 0x10c by decide]
    exact auxCoreLeakOk_cons_auxFetch (by decide) (by decide) (by decide) <|
      auxCoreLeakOk_cons_auxFetch (by decide) (by decide) (by decide) <|
      auxCoreLeakOk_cons_auxFetch (by decide) (by decide) (by decide) (auxCoreLeakOk_nil auxBase)
  · intro l hl
    rcases List.mem_map.mp hl with ⟨k, hk, rfl⟩
    have hklt : k < 8 := List.mem_range.mp hk
    simp only [BitVec.add_assoc]
    rw [show (0x108#32 : BitVec 32) + 8#32 = BitVec.ofNat 32 0x110 by decide,
      show (0x108#32 : BitVec 32) + 10#32 = BitVec.ofNat 32 0x112 by decide,
      show (0x108#32 : BitVec 32) + 12#32 = BitVec.ofNat 32 0x114 by decide,
      show (0x108#32 : BitVec 32) + 14#32 = BitVec.ofNat 32 0x116 by decide,
      show (0x108#32 : BitVec 32) + 16#32 = BitVec.ofNat 32 0x118 by decide]
    exact auxCoreLeakOk_cons_auxFetch (by decide) (by decide) (by decide) <|
      auxCoreLeakOk_cons_other (by simp) (by simp) <|
      auxCoreLeakOk_cons_auxFetch (by decide) (by decide) (by decide) <|
      auxCoreLeakOk_stkSlot (by omega) <|
      auxCoreLeakOk_cons_auxFetch (by decide) (by decide) (by decide) <|
      auxCoreLeakOk_cons_auxFetch (by decide) (by decide) (by decide) <|
      auxCoreLeakOk_cons_auxFetch (by decide) (by decide) (by decide) <|
      auxCoreLeakOk_cons_other (by simp) (by simp) (auxCoreLeakOk_nil auxBase)
  · rw [BitVec.add_assoc, show (0x108#32 : BitVec 32) + 20#32 = BitVec.ofNat 32 0x11c by decide]
    exact auxCoreLeakOk_cons_auxFetch (by decide) (by decide) (by decide)
      (auxCoreLeakOk_nil auxBase)

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Pqc.BaoWeb2k1p
