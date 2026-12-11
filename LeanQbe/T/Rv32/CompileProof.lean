/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Rv32.CompileProofBase

/-!
# RV32IM Compiler Soundness Proof (`LeanQbe.T.Rv32.CompileProof`)

Proves end-to-end directive-level soundness of the slot-backed `TFlat` → `Kraken.RISCV.Program`
compiler (`LeanQbe.T.Rv32.Compile`) against `LeanQbe.T.WP` under RV32IM semantics.

Foundational definitions (`wpAligned`, `Rv32HostOk`, `Rv32FnPost`, `Rv32FnSpec`, `SlotEnvRel`,
`BodyStateOk`, `LabelEnvRel`, `CallEnvRel`), helper sequence WP lemmas, and stack-frame separation
lemmas live in `LeanQbe.T.Rv32.CompileProofBase` (publicly re-exported here).

This module proves:
1. **Body Compiler Soundness (`compileTFlat_wp`, `compileTBlocks_wp`)**:
   Per-construct helper lemmas (`compileTFlat_let_wp`, `compileTFlat_load_wp`,
   `compileTFlat_store_wp`, `compileTFlat_call_wp`, `compileTFlat_jnz_wp`,
   `compileTFlat_jump_wp`, `compileTFlat_ret_wp`, `compileTFlat_group_wp`) composed by mutual
   structural induction over `TFlat` / `TBlocks`.
2. **Single-Function & Acyclic Module Soundness (`compileTFlatFn_fnSpec`,
   `compileTFlatModule_fnSpec`)**:
   Prologue/epilogue stack-frame splitting and callees-first acyclic module induction.
3. **PHOAS Bridge (`compileTFlatFn_phoas_fnSpec`, `compileTFlatModule_phoas_fnSpec`)**:
   Lifts PHOAS `Func.wp` contracts via `Func.renorm_spec`.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Rv32

open Kraken.RISCV
open Kraken.RISCV.Stack
open Std
open Std.ExtHashMap

/-! ## 4. Body Compiler Soundness (`compileTFlat_wp`, `compileTBlocks_wp`) -/

section BodyCompilerProof

/-- Concrete machine continuations chosen for a `.group` block list `entries` at outer
value environment `vs` when instantiating `wpAligned`'s universal `∀ Js, ClosedAligned ...`. -/
def mkGroupConts [Host] (finalPost : MachineState 32 → Prop)
    (initRegs : RegFile 32) (ra sp1 : BitVec 32)
    (numSlots : Nat) (R_body : Mem 32 → Prop)
    (vs : List ((t : Ty) × Val t)) :
    (sig : List (List Ty)) → List (Label × Nat) → Tup Cont sig
  | [], _ => ()
  | _ :: sig, (lbl, _) :: rest =>
    (fun xs m64 =>
      ∀ s slots m32,
        BodyStateOk initRegs ra sp1 numSlots R_body s slots m32 m64 →
        SlotPrefixHolds vs slots vs.length →
        TupSlotsHold slots vs.length xs →
        Eventually (step1 .rv32im Host.exe) finalPost ⟨s, Kraken.label! lbl⟩,
     mkGroupConts finalPost initRegs ra sp1 numSlots R_body vs sig rest)
  | _ :: sig, [] =>
    (fun _ _ => False, mkGroupConts finalPost initRegs ra sp1 numSlots R_body vs sig [])

private theorem allocBlockLabels_props (fnName : Sym) (dstBase : Nat) :
    ∀ (nextLbl n : Nat),
      (allocBlockLabels fnName dstBase nextLbl n).length = n ∧
      ∀ e ∈ allocBlockLabels fnName dstBase nextLbl n, e.2 = dstBase
  | _, 0 => ⟨rfl, fun _ h => nomatch h⟩
  | nextLbl, n + 1 => by
    obtain ⟨hlen, hall⟩ := allocBlockLabels_props fnName dstBase (nextLbl + 1) n
    refine ⟨by simp [allocBlockLabels, hlen], fun e he => ?_⟩
    simp only [allocBlockLabels, List.mem_cons] at he
    rcases he with rfl | hrest
    · rfl
    · exact hall e hrest

private theorem maxSlotsBlocks_mem_le {rs : List Ty} :
    ∀ {sig : List (List Ty)} (bs : TBlocks rs sig) (nv : Nat),
      ∀ ts ∈ sig, nv + ts.length ≤ maxSlotsBlocks bs nv
  | [], .nil, _, _, h => nomatch h
  | _ :: _, .cons b bs, nv, ts, h => by
    simp only [maxSlotsBlocks]
    rcases List.mem_cons.mp h with rfl | hrest
    · exact Nat.le_trans (le_maxSlotsFlat b (nv + ts.length)) (Nat.le_max_left _ _)
    · exact Nat.le_trans (maxSlotsBlocks_mem_le bs nv ts hrest) (Nat.le_max_right _ _)

private theorem labelEnvRel_cons_group [Host] {finalPost : MachineState 32 → Prop}
    {initRegs : RegFile 32} {ra sp1 : BitVec 32}
    {tmpBase numSlots : Nat} {R_body : Mem 32 → Prop}
    {vs : List ((t : Ty) × Val t)} {ls : List ((ts : List Ty) × Cont ts)}
    {lblStack : List (Label × Nat)}
    (hls : LabelEnvRel finalPost initRegs ra sp1 tmpBase numSlots R_body vs ls lblStack)
    (lbl : Label) (ts : List Ty) (htmp : vs.length + ts.length ≤ tmpBase) :
    LabelEnvRel finalPost initRegs ra sp1 tmpBase numSlots R_body vs
      (⟨ts, fun xs m64 =>
        ∀ s slots m32,
          BodyStateOk initRegs ra sp1 numSlots R_body s slots m32 m64 →
          SlotPrefixHolds vs slots vs.length →
          TupSlotsHold slots vs.length xs →
          Eventually (step1 .rv32im Host.exe) finalPost ⟨s, Kraken.label! lbl⟩⟩ :: ls)
      ((lbl, vs.length) :: lblStack) := by
  obtain ⟨hlen, hget⟩ := hls
  refine ⟨by simp [hlen], fun idx hidx => ?_⟩
  cases idx with
  | zero =>
    exact ⟨Nat.le_refl _, htmp, fun xs m64 hJ s slots m32 hbody hpref htup =>
      hJ s slots m32 hbody hpref htup⟩
  | succ i =>
    exact hget i (by simp at hidx; omega)

private theorem labelEnvRel_pushGroup [Host] {finalPost : MachineState 32 → Prop}
    {initRegs : RegFile 32} {ra sp1 : BitVec 32}
    {tmpBase numSlots : Nat} {R_body : Mem 32 → Prop}
    {vs : List ((t : Ty) × Val t)} :
    ∀ {sig : List (List Ty)} {entries : List (Label × Nat)}
      {ls : List ((ts : List Ty) × Cont ts)} {lblStack : List (Label × Nat)},
      LabelEnvRel finalPost initRegs ra sp1 tmpBase numSlots R_body vs ls lblStack →
      entries.length = sig.length →
      (∀ e ∈ entries, e.2 = vs.length) →
      (∀ ts ∈ sig, vs.length + ts.length ≤ tmpBase) →
      LabelEnvRel finalPost initRegs ra sp1 tmpBase numSlots R_body vs
        (pushTup (mkGroupConts finalPost initRegs ra sp1 numSlots R_body vs sig entries) ls)
        (pushTypes entries lblStack)
  | [], [], _, _, hls, _, _, _ => hls
  | [], _ :: _, _, _, _, hlen, _, _ => by simp at hlen
  | _ :: _, [], _, _, _, hlen, _, _ => by simp at hlen
  | ts :: sig, (lbl, db) :: rest, ls, lblStack, hls, hlen, hdb, htmp => by
    have hdb0 : db = vs.length := hdb (lbl, db) List.mem_cons_self
    subst hdb0
    simp only [mkGroupConts, pushTup, pushTypes]
    exact labelEnvRel_pushGroup
      (labelEnvRel_cons_group hls lbl ts (htmp ts List.mem_cons_self))
      (by simp at hlen; omega)
      (fun e he => hdb e (List.mem_cons_of_mem _ he))
      (fun ts' hts' => htmp ts' (List.mem_cons_of_mem _ hts'))

private theorem labelEnvRel_lookup [Host] {finalPost : MachineState 32 → Prop}
    {initRegs : RegFile 32} {ra sp1 : BitVec 32}
    {tmpBase numSlots : Nat} {R_body : Mem 32 → Prop}
    {vs : List ((t : Ty) × Val t)} {ls : List ((ts : List Ty) × Cont ts)}
    {lblStack : List (Label × Nat)} {ts : List Ty} {j : Nat} {J : Cont ts}
    {lbl : Label} {dstBase : Nat}
    (hls : LabelEnvRel finalPost initRegs ra sp1 tmpBase numSlots R_body vs ls lblStack)
    (hll : lookupL ls ts j = some J)
    (hlg : listGet? lblStack j = some (lbl, dstBase)) :
    dstBase ≤ vs.length ∧
    dstBase + ts.length ≤ tmpBase ∧
    ∀ xs m64, J xs m64 →
      ∀ s slots m32,
        BodyStateOk initRegs ra sp1 numSlots R_body s slots m32 m64 →
        SlotPrefixHolds vs slots dstBase →
        TupSlotsHold slots dstBase xs →
        Eventually (step1 .rv32im Host.exe) finalPost ⟨s, Kraken.label! lbl⟩ := by
  obtain ⟨hlenL, hgetL⟩ := hls
  unfold lookupL at hll
  cases hlsj : listGet? ls j with
  | none => simp [hlsj] at hll
  | some p =>
    rcases p with ⟨ts', J'⟩
    simp only [hlsj] at hll
    obtain ⟨hj_lt, hls_eq⟩ := listGet?_eq_some_iff.mp hlsj
    obtain ⟨_, hlbl_eq⟩ := listGet?_eq_some_iff.mp hlg
    obtain ⟨htseq, hJeq⟩ := castListTy_eq_some hll
    subst htseq; subst hJeq
    have hentry := hgetL j hj_lt
    dsimp only at hentry
    rw [hlbl_eq] at hentry
    generalize hp : ls[j] = p at hentry hls_eq
    subst hls_eq
    exact hentry

private theorem isAligned_W32_setWidth32_of_mod4 {a : BitVec 64} (h : a.toNat % 4 = 0) :
    isAligned .W32 (a.setWidth 32) = true := by
  rw [isAligned_W32_iff, BitVec.toNat_setWidth]
  have hdvd : 4 ∣ 2 ^ 32 := ⟨2 ^ 30, by decide⟩
  rw [Nat.mod_mod_of_dvd _ hdvd]
  exact h

/-! ### Per-Construct Soundness Helpers for `compileTFlat_wp` -/

private theorem compileTFlat_let_wp [Host]
    {Γ : Env} {allowed : List SigEntry} {fnName : Sym}
    {tmpBase numSlots fb : Nat} {rs ts : List Ty} {Q : Post rs}
    {finalPost : MachineState 32 → Prop}
    {initRegs : RegFile 32} {ra sp1 : BitVec 32} {R_body : Mem 32 → Prop}
    {op : Op K ts} {k : TFlat rs}
    {vs : List ((t : Ty) × Val t)} {ls : List ((ts : List Ty) × Cont ts)}
    {lblStack : List (Label × Nat)} {nextLbl : Nat} {prog : Program} {nextLbl' : Nat}
    {s : MachineData 32} {slots : List (BitVec 32)} {m32 : Mem 32} {m64 : Mem 64} {k0 : Nat}
    (hsp1_mod16 : sp1.toNat % 16 = 0)
    (hcomp : compileTFlat fnName tmpBase numSlots fb (.let_ op k) vs.length lblStack nextLbl =
      some (prog, nextLbl'))
    (hchk : checkTFlat allowed (.let_ op k) = true)
    (hmaxS : maxSlotsFlat (.let_ op k) vs.length ≤ tmpBase)
    (hmaxJ : tmpBase + maxJumpArityFlat (.let_ op k) ≤ numSlots)
    (hls : LabelEnvRel finalPost initRegs ra sp1 tmpBase numSlots R_body vs ls lblStack)
    (hbody : BodyStateOk initRegs ra sp1 numSlots R_body s slots m32 m64)
    (hvs : SlotEnvRel vs slots)
    (hwp : wpAligned Γ Q (fun _ _ _ _ => False) (denote Val Cont (.let_ op k) vs ls) m64)
    (hk0 : WP.IsInfixAt prog Host.prog k0)
    (hK : ∀ {rTy : Ty} {cK : Program} {nl' : Nat}
        {s' : MachineData 32} {slots' : List (BitVec 32)} (v : Val rTy),
      compileTFlat fnName tmpBase numSlots fb k (vs.length + 1) lblStack nextLbl = some (cK, nl') →
      checkTFlat allowed k = true →
      maxSlotsFlat k (vs.length + 1) ≤ tmpBase →
      LabelEnvRel finalPost initRegs ra sp1 tmpBase numSlots R_body
        (⟨rTy, v⟩ :: vs) ls lblStack →
      BodyStateOk initRegs ra sp1 numSlots R_body s' slots' m32 m64 →
      SlotEnvRel (⟨rTy, v⟩ :: vs) slots' →
      wpAligned Γ Q (fun _ _ _ _ => False) (denote Val Cont k (⟨rTy, v⟩ :: vs) ls) m64 →
      ∀ k1, WP.IsInfixAt cK Host.prog k1 →
        Eventually (step1 .rv32im Host.exe) finalPost ⟨s', Host.addrOf k1⟩) :
    Eventually (step1 .rv32im Host.exe) finalPost ⟨s, Host.addrOf k0⟩ := by
  dsimp only [checkTFlat] at hchk; simp only [Bool.and_eq_true, beq_iff_eq] at hchk
  rcases hchk with ⟨⟨⟨⟨_, hts1⟩, _⟩, _⟩, hkchk⟩
  cases ts with
  | nil => simp at hts1
  | cons rTy ts' =>
    cases ts' with
    | cons _ _ => simp at hts1
    | nil =>
      dsimp only [denote] at hwp
      cases hda : denoteArgs vs op.args with
      | none => rw [hda] at hwp; exact False.elim hwp
      | some args' =>
        rw [hda] at hwp
        dsimp only [wpAligned, Op.wp] at hwp
        dsimp only [compileTFlat] at hcomp; simp only [List.length_singleton, rangeFrom] at hcomp
        cases hop : emitOp op.code op.args [vs.length] (slotOfDepth vs.length) with
        | none => simp [hop] at hcomp
        | some cOp =>
          cases hk : compileTFlat fnName tmpBase numSlots fb k
              (vs.length + 1) lblStack nextLbl with
          | none => simp [hop, hk] at hcomp
          | some res =>
            rcases res with ⟨cK, nl'⟩
            simp only [hop, hk, Option.some.injEq, Prod.mk.injEq] at hcomp
            rcases hcomp with ⟨rfl, rfl⟩
            obtain ⟨hkOp, hkK⟩ := WP.IsInfixAt.append hk0
            obtain ⟨hspEq, hcs, hslen, ⟨hraLt, hraVal⟩, hemb, hdmem⟩ := hbody
            have hmaxSK : maxSlotsFlat k (vs.length + 1) ≤ tmpBase := by
              simpa [maxSlotsFlat] using hmaxS
            have hnv_lt_tmp : vs.length + 1 ≤ tmpBase :=
              Nat.le_trans (le_maxSlotsFlat k (vs.length + 1)) hmaxSK
            have hnv_lt_num : vs.length < numSlots := by omega
            have hnv_lt_slots : vs.length < slots.length := by omega
            have hdmem_slots : s.dmem =⋆ SlotMem (s.regs.get .sp) slots ⋆ (Eq m32 ⋆ R_body) := by
              rw [hspEq]; rwa [sep_assoc] at hdmem
            have hargs := argsHolds_of_denoteArgs hvs hda
            apply step1_of_wp_cps hkOp
            apply emitOp_wp op.code op.args [vs.length] (slotOfDepth vs.length)
              hop (by rw [hspEq]; exact mod4_of_mod16 hsp1_mod16) hdmem_slots hargs
              (fun d hd => by simp at hd; subst hd; exact hnv_lt_slots)
            refine OpCode.wp_mono op.code (vals args') (fun res hres => ?_) hwp
            rcases res with ⟨v, ⟨⟩⟩
            intro r' dmem' w hscr hdmem' hv
            have hsp' : r'.get .sp = sp1 := (scratchOnly_sp hscr).trans hspEq
            have hcs' : ∀ r ∈ calleeSaved, r'.get r = initRegs.get r := fun r hr =>
              (hscr r (scratch_not_mem_calleeSaved r hr)).trans (hcs r hr)
            have hbody' : BodyStateOk initRegs ra sp1 numSlots R_body
                { s with regs := r', dmem := dmem' } (slots.set vs.length w) m32 m64 := by
              refine ⟨hsp', hcs', by simpa using hslen, ⟨by simpa using hraLt, ?_⟩, hemb, ?_⟩
              · rw [List.getElem_set_ne (by omega)]; exact hraVal
              · rw [hspEq] at hdmem'; rwa [← sep_assoc] at hdmem'
            have hvs' : SlotEnvRel (⟨rTy, v⟩ :: vs) (slots.set vs.length w) := by
              refine slotEnvRel_cons ?_ (by simpa using hnv_lt_slots) (by simpa using hv)
              exact slotEnvRel_of_agree hvs (by simp [hvs.1]) fun i hi =>
                List.getElem?_set_ne (by omega)
            have hls' := labelEnvRel_cons_var hls v
            exact hK v hk hkchk hmaxSK hls' hbody' hvs' hres (k0 + cOp.length) hkK

private theorem compileTFlat_load_wp [Host]
    {Γ : Env} {allowed : List SigEntry} {fnName : Sym}
    {tmpBase numSlots fb : Nat} {rs : List Ty} {Q : Post rs}
    {finalPost : MachineState 32 → Prop}
    {initRegs : RegFile 32} {ra sp1 : BitVec 32} {R_body : Mem 32 → Prop}
    {t : Ty} {a : Arg K (.bits 64)} {k : TFlat rs}
    {vs : List ((t : Ty) × Val t)} {ls : List ((ts : List Ty) × Cont ts)}
    {lblStack : List (Label × Nat)} {nextLbl : Nat} {prog : Program} {nextLbl' : Nat}
    {s : MachineData 32} {slots : List (BitVec 32)} {m32 : Mem 32} {m64 : Mem 64} {k0 : Nat}
    (hsp1_mod16 : sp1.toNat % 16 = 0)
    (hcomp : compileTFlat fnName tmpBase numSlots fb (.load t a k) vs.length lblStack nextLbl =
      some (prog, nextLbl'))
    (hchk : checkTFlat allowed (.load t a k) = true)
    (hmaxS : maxSlotsFlat (.load t a k) vs.length ≤ tmpBase)
    (hmaxJ : tmpBase + maxJumpArityFlat (.load t a k) ≤ numSlots)
    (hls : LabelEnvRel finalPost initRegs ra sp1 tmpBase numSlots R_body vs ls lblStack)
    (hbody : BodyStateOk initRegs ra sp1 numSlots R_body s slots m32 m64)
    (hvs : SlotEnvRel vs slots)
    (hwp : wpAligned Γ Q (fun _ _ _ _ => False) (denote Val Cont (.load t a k) vs ls) m64)
    (hk0 : WP.IsInfixAt prog Host.prog k0)
    (hK : ∀ {cK : Program} {nl' : Nat}
        {s' : MachineData 32} {slots' : List (BitVec 32)} (v : Val t),
      compileTFlat fnName tmpBase numSlots fb k (vs.length + 1) lblStack nextLbl = some (cK, nl') →
      checkTFlat allowed k = true →
      LabelEnvRel finalPost initRegs ra sp1 tmpBase numSlots R_body
        (⟨t, v⟩ :: vs) ls lblStack →
      BodyStateOk initRegs ra sp1 numSlots R_body s' slots' m32 m64 →
      SlotEnvRel (⟨t, v⟩ :: vs) slots' →
      wpAligned Γ Q (fun _ _ _ _ => False) (denote Val Cont k (⟨t, v⟩ :: vs) ls) m64 →
      ∀ k1, WP.IsInfixAt cK Host.prog k1 →
        Eventually (step1 .rv32im Host.exe) finalPost ⟨s', Host.addrOf k1⟩) :
    Eventually (step1 .rv32im Host.exe) finalPost ⟨s, Host.addrOf k0⟩ := by
  dsimp only [checkTFlat] at hchk; simp only [Bool.and_eq_true] at hchk
  dsimp only [denote] at hwp
  cases hda : denoteArg vs a with
  | none => rw [hda] at hwp; exact False.elim hwp
  | some a' =>
    rw [hda] at hwp
    dsimp only [wpAligned] at hwp
    obtain ⟨v, hload, hwpK⟩ := hwp
    dsimp only [compileTFlat] at hcomp
    cases hl : emitLoadHeap t a vs.length (slotOfDepth vs.length) with
    | none => simp [hl] at hcomp
    | some cL =>
      cases hk : compileTFlat fnName tmpBase numSlots fb k (vs.length + 1) lblStack nextLbl with
      | none => simp [hl, hk] at hcomp
      | some res =>
        rcases res with ⟨cK, nl'⟩
        simp only [hl, hk, Option.some.injEq, Prod.mk.injEq] at hcomp
        rcases hcomp with ⟨rfl, rfl⟩
        obtain ⟨hkL, hkK⟩ := WP.IsInfixAt.append hk0
        obtain ⟨hspEq, hcs, hslen, ⟨hraLt, hraVal⟩, hemb, hdmem⟩ := hbody
        have hnv_lt_tmp : vs.length + 1 ≤ tmpBase :=
          Nat.le_trans (le_maxSlotsFlat k (vs.length + 1)) hmaxS
        have hnv_lt_num : vs.length < numSlots := by omega
        have hnv_lt_slots : vs.length < slots.length := by omega
        apply step1_of_wp_cps hkL
        apply emitLoadHeap_wp t a vs.length (slotOfDepth vs.length)
          hl (by rw [hspEq]; exact mod4_of_mod16 hsp1_mod16) (by rw [hspEq]; exact hdmem)
          hemb (argHolds_of_denoteArg hvs hda) hload hnv_lt_slots
        intro r' dmem' w hscr hdmem' hv
        have hsp' : r'.get .sp = sp1 := (scratchOnly_sp hscr).trans hspEq
        have hcs' : ∀ r ∈ calleeSaved, r'.get r = initRegs.get r := fun r hr =>
          (hscr r (scratch_not_mem_calleeSaved r hr)).trans (hcs r hr)
        have hbody' : BodyStateOk initRegs ra sp1 numSlots R_body
            { s with regs := r', dmem := dmem' } (slots.set vs.length w) m32 m64 := by
          refine ⟨hsp', hcs', by simpa using hslen, ⟨by simpa using hraLt, ?_⟩, hemb, ?_⟩
          · rw [List.getElem_set_ne (by omega)]; exact hraVal
          · rwa [hspEq] at hdmem'
        have hvs' : SlotEnvRel (⟨t, v⟩ :: vs) (slots.set vs.length w) := by
          refine slotEnvRel_cons ?_ (by simpa using hnv_lt_slots) (by simpa using hv)
          exact slotEnvRel_of_agree hvs (by simp [hvs.1]) fun i hi =>
            List.getElem?_set_ne (by omega)
        have hls' := labelEnvRel_cons_var hls v
        exact hK v hk hchk.2 hls' hbody' hvs' hwpK (k0 + cL.length) hkK

private theorem compileTFlat_store_wp [Host]
    {Γ : Env} {allowed : List SigEntry} {fnName : Sym}
    {tmpBase numSlots fb : Nat} {rs : List Ty} {Q : Post rs}
    {finalPost : MachineState 32 → Prop}
    {initRegs : RegFile 32} {ra sp1 : BitVec 32} {R_body : Mem 32 → Prop}
    {t : Ty} {v : Arg K t} {a : Arg K (.bits 64)} {k : TFlat rs}
    {vs : List ((t : Ty) × Val t)} {ls : List ((ts : List Ty) × Cont ts)}
    {lblStack : List (Label × Nat)} {nextLbl : Nat} {prog : Program} {nextLbl' : Nat}
    {s : MachineData 32} {slots : List (BitVec 32)} {m32 : Mem 32} {m64 : Mem 64} {k0 : Nat}
    (hsp1_mod16 : sp1.toNat % 16 = 0)
    (hcomp : compileTFlat fnName tmpBase numSlots fb (.store v a k) vs.length lblStack nextLbl =
      some (prog, nextLbl'))
    (hchk : checkTFlat allowed (.store v a k) = true)
    (hbody : BodyStateOk initRegs ra sp1 numSlots R_body s slots m32 m64)
    (hvs : SlotEnvRel vs slots)
    (hwp : wpAligned Γ Q (fun _ _ _ _ => False) (denote Val Cont (.store v a k) vs ls) m64)
    (hk0 : WP.IsInfixAt prog Host.prog k0)
    (hK : ∀ {cK : Program} {nl' : Nat} {s' : MachineData 32} {m32' : Mem 32} {m64' : Mem 64},
      compileTFlat fnName tmpBase numSlots fb k vs.length lblStack nextLbl = some (cK, nl') →
      checkTFlat allowed k = true →
      BodyStateOk initRegs ra sp1 numSlots R_body s' slots m32' m64' →
      wpAligned Γ Q (fun _ _ _ _ => False) (denote Val Cont k vs ls) m64' →
      ∀ k1, WP.IsInfixAt cK Host.prog k1 →
        Eventually (step1 .rv32im Host.exe) finalPost ⟨s', Host.addrOf k1⟩) :
    Eventually (step1 .rv32im Host.exe) finalPost ⟨s, Host.addrOf k0⟩ := by
  dsimp only [checkTFlat] at hchk; simp only [Bool.and_eq_true] at hchk
  dsimp only [denote] at hwp
  cases hdv : denoteArg vs v with
  | none => rw [hdv] at hwp; exact False.elim hwp
  | some v' =>
    cases hda : denoteArg vs a with
    | none => rw [hdv, hda] at hwp; exact False.elim hwp
    | some a' =>
      rw [hdv, hda] at hwp
      dsimp only [wpAligned] at hwp
      obtain ⟨hok, halign64, hwpK⟩ := hwp
      dsimp only [compileTFlat] at hcomp
      cases hs : emitStoreHeap t v a (slotOfDepth vs.length) with
      | none => simp [hs] at hcomp
      | some cS =>
        cases hk : compileTFlat fnName tmpBase numSlots fb k vs.length lblStack nextLbl with
        | none => simp [hs, hk] at hcomp
        | some res =>
          rcases res with ⟨cK, nl'⟩
          simp only [hs, hk, Option.some.injEq, Prod.mk.injEq] at hcomp
          rcases hcomp with ⟨rfl, rfl⟩
          obtain ⟨hkS, hkK⟩ := WP.IsInfixAt.append hk0
          obtain ⟨hspEq, hcs, hslen, ⟨hraLt, hraVal⟩, hemb, hdmem⟩ := hbody
          apply step1_of_wp_cps hkS
          apply emitStoreHeap_wp t v a (slotOfDepth vs.length)
            hs (by rw [hspEq]; exact mod4_of_mod16 hsp1_mod16) (by rw [hspEq]; exact hdmem)
            hemb (argHolds_of_denoteArg hvs hdv) (argHolds_of_denoteArg hvs hda)
            hok (isAligned_W32_setWidth32_of_mod4 halign64)
          intro r' dmem' m32' hscr hdmem' hemb'
          have hsp' : r'.get .sp = sp1 := (scratchOnly_sp hscr).trans hspEq
          have hcs' : ∀ r ∈ calleeSaved, r'.get r = initRegs.get r := fun r hr =>
            (hscr r (scratch_not_mem_calleeSaved r hr)).trans (hcs r hr)
          have hbody' : BodyStateOk initRegs ra sp1 numSlots R_body
              { s with regs := r', dmem := dmem' } slots m32' (storeMem m64 t a'.val v'.val) :=
            ⟨hsp', hcs', hslen, ⟨hraLt, hraVal⟩, hemb', by rwa [hspEq] at hdmem'⟩
          exact hK hk hchk.2 hbody' hwpK (k0 + cS.length) hkK

private theorem compileTFlat_call_wp [Host]
    {Γ : Env} {allowed : List SigEntry} {called : List Sym}
    {fnName : Sym} {tmpBase numSlots fb pad calleeBudget : Nat}
    {rs as bs : List Ty} {Q : Post rs} {finalPost : MachineState 32 → Prop}
    {initRegs : RegFile 32} {ra sp1 : BitVec 32} {R : Mem 32 → Prop}
    {g : Sym} {hint : InlineHint} {args : Tup (Arg K) as} {k : TFlat rs}
    {vs : List ((t : Ty) × Val t)} {ls : List ((ts : List Ty) × Cont ts)}
    {lblStack : List (Label × Nat)} {nextLbl : Nat} {prog : Program} {nextLbl' : Nat}
    {s : MachineData 32} {slots : List (BitVec 32)} {m32 : Mem 32} {m64 : Mem 64} {k0 : Nat}
    (hsp1_mod16 : sp1.toNat % 16 = 0)
    (hcal_le_sp1 : calleeBudget ≤ sp1.toNat)
    (hcal_fit : calleeBudget ≤ 2 ^ 32)
    (hCallees : CallEnvRel Γ allowed called calleeBudget)
    (hcomp : compileTFlat fnName tmpBase numSlots fb (.call g bs (hint := hint) args k)
      vs.length lblStack nextLbl = some (prog, nextLbl'))
    (hchk : checkTFlat allowed (.call g bs (hint := hint) args k) = true)
    (hcalSub : ∀ c ∈ flatCallees (.call g bs (hint := hint) args k), c ∈ called)
    (hmaxS : maxSlotsFlat (.call g bs (hint := hint) args k) vs.length ≤ tmpBase)
    (hmaxJ : tmpBase + maxJumpArityFlat (.call g bs (hint := hint) args k) ≤ numSlots)
    (hls : LabelEnvRel finalPost initRegs ra sp1 tmpBase numSlots
      (Reserve calleeBudget sp1 ⋆ Owned pad (sp1 + BitVec.ofNat 32 (4 * (numSlots + 1))) ⋆ R)
      vs ls lblStack)
    (hbody : BodyStateOk initRegs ra sp1 numSlots
      (Reserve calleeBudget sp1 ⋆ Owned pad (sp1 + BitVec.ofNat 32 (4 * (numSlots + 1))) ⋆ R)
      s slots m32 m64)
    (hvs : SlotEnvRel vs slots)
    (hwp : wpAligned Γ Q (fun _ _ _ _ => False)
      (denote Val Cont (.call g bs (hint := hint) args k) vs ls) m64)
    (hk0 : WP.IsInfixAt prog Host.prog k0)
    (hK : ∀ {m32' : Mem 32} {m64' : Mem 64} {cK : Program} {nl' : Nat}
        {s' : MachineData 32} {slots' : List (BitVec 32)} (rets : Tup Val bs),
      compileTFlat fnName tmpBase numSlots fb k (vs.length + bs.length) lblStack nextLbl =
        some (cK, nl') →
      checkTFlat allowed k = true →
      LabelEnvRel finalPost initRegs ra sp1 tmpBase numSlots
        (Reserve calleeBudget sp1 ⋆ Owned pad (sp1 + BitVec.ofNat 32 (4 * (numSlots + 1))) ⋆ R)
        (pushTup rets vs) ls lblStack →
      BodyStateOk initRegs ra sp1 numSlots
        (Reserve calleeBudget sp1 ⋆ Owned pad (sp1 + BitVec.ofNat 32 (4 * (numSlots + 1))) ⋆ R)
        s' slots' m32' m64' →
      SlotEnvRel (pushTup rets vs) slots' →
      wpAligned Γ Q (fun _ _ _ _ => False) (denote Val Cont k (pushTup rets vs) ls) m64' →
      ∀ k1, WP.IsInfixAt cK Host.prog k1 →
        Eventually (step1 .rv32im Host.exe) finalPost ⟨s', Host.addrOf k1⟩) :
    Eventually (step1 .rv32im Host.exe) finalPost ⟨s, Host.addrOf k0⟩ := by
  dsimp only [checkTFlat] at hchk
  simp only [Bool.and_eq_true, List.any_eq_true, SigEntry.beq_iff_eq] at hchk
  rcases hchk with ⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, ⟨sigE, hsigMem, hsigEq⟩⟩, _⟩, hkchk⟩
  have hmemAllow : (g, as, bs) ∈ allowed := hsigEq ▸ hsigMem
  have hgCalled : g ∈ called := hcalSub g List.mem_cons_self
  obtain ⟨hHostOk, calleeBound, hcbLe, hfnSpec⟩ := hCallees g as bs hmemAllow hgCalled
  dsimp only [denote] at hwp
  cases hda : denoteArgs vs args with
  | none => rw [hda] at hwp; exact False.elim hwp
  | some args' =>
    rw [hda] at hwp
    dsimp only [wpAligned] at hwp
    obtain ⟨P, E, hΓg, hP, hE⟩ := hwp
    have hE_eq : E = fun _ _ _ _ => False := by
      funext h cs xs m'; exact propext ⟨hE h cs xs m', False.elim⟩
    rw [hE_eq] at hΓg
    dsimp only [compileTFlat] at hcomp
    cases hA : emitLoadArgsToRegs (slotOfDepth vs.length) argRegs args with
    | none => simp [hA] at hcomp
    | some cA =>
      cases hR : emitStoreRegsToSlots retRegs vs.length bs.length with
      | none => simp [hA, hR] at hcomp
      | some cR =>
        cases hk : compileTFlat fnName tmpBase numSlots fb k
            (vs.length + bs.length) lblStack nextLbl with
        | none => simp [hA, hR, hk] at hcomp
        | some res =>
          rcases res with ⟨cK, nl'⟩
          simp only [hA, hR, hk, Option.some.injEq, Prod.mk.injEq] at hcomp
          rcases hcomp with ⟨rfl, rfl⟩
          obtain ⟨hk123, hkK⟩ := WP.IsInfixAt.append hk0
          obtain ⟨hk12, hkR⟩ := WP.IsInfixAt.append hk123
          obtain ⟨hkA, hkJal⟩ := WP.IsInfixAt.append hk12
          obtain ⟨hspEq, hcs, hslen, ⟨hraLt, hraVal⟩, hemb, hdmem⟩ := hbody
          have hnv_bs_tmp : vs.length + bs.length ≤ tmpBase :=
            Nat.le_trans (le_maxSlotsFlat k (vs.length + bs.length)) hmaxS
          have hdmem_slots : s.dmem =⋆ SlotMem (s.regs.get .sp) slots ⋆
              (Eq m32 ⋆ (Reserve calleeBudget sp1 ⋆
                Owned pad (sp1 + BitVec.ofNat 32 (4 * (numSlots + 1))) ⋆ R)) := by
            rw [hspEq]; rwa [sep_assoc] at hdmem
          apply step1_of_wp_cps hkA
          apply emitLoadArgsToRegs_wp (slotOfDepth vs.length)
            argRegs args hA argRegs_nodup
            (fun r hr => ⟨argRegs_ne_x0 r hr, argRegs_ne_t3 r hr, argRegs_ne_sp r hr⟩)
            (by rw [hspEq]; exact mod4_of_mod16 hsp1_mod16) hdmem_slots
            (argsHolds_of_denoteArgs hvs hda)
          intro r1 h1 hargs1
          have hsp1' : r1.get .sp = sp1 := by
            rw [h1 .sp (by simp [sp_not_mem_argRegs]), hspEq]
          have hcs1 : ∀ r ∈ calleeSaved, r1.get r = initRegs.get r := fun r hr => by
            rw [h1 r (by simp [argRegs_disj_calleeSaved r hr, t3_not_mem_calleeSaved r hr])]
            exact hcs r hr
          let kJal := k0 + cA.length
          have hjalAt : Host.prog[kJal]? = some (.instr ⟨.JAL .ra (.label g)⟩) := hkJal.cons.1
          have hkJal_lt : kJal < Host.prog.length :=
            (List.getElem?_eq_some_iff.mp hjalAt).1
          have hlinkRT := host_link_roundtrip hHostOk (by omega : kJal + 1 ≤ Host.prog.length)
          let link : BitVec 32 := (Host.addrOf (kJal + 1)).toBitVec.setWidth 32
          apply step_jal_ra hjalAt
          let r2 := r1.set .ra link
          have hsp2 : r2.get .sp = sp1 := by
            rw [RegFile.get_set_of_ne _ (by decide), hsp1']
          have hcs2 : ∀ r ∈ calleeSaved, r2.get r = initRegs.get r := fun r hr => by
            rw [RegFile.get_set_of_ne _ (ra_not_mem_calleeSaved r hr).symm, hcs1 r hr]
          have hargs2 : Rv32ArgsIn r2 (vals args') :=
            rv32ValsInRegs_congr (fun r hr =>
              RegFile.get_set_of_ne _ (argRegs_ne_ra r hr).symm _) hargs1
          have hra2 : r2.get .ra = link := RegFile.get_set_same _ (by decide) _
          let R_outer := Owned pad (sp1 + BitVec.ofNat 32 (4 * (numSlots + 1))) ⋆ R
          let R_call := SlotMem sp1 slots ⋆
              Reserve (calleeBudget - calleeBound) (sp1 - BitVec.ofNat 32 calleeBound) ⋆ R_outer
          have hdmem_call : s.dmem =⋆ Eq m32 ⋆ Reserve calleeBound (r2.get .sp) ⋆ R_call := by
            rw [hsp2]
            have hdmem' : s.dmem =⋆ SlotMem sp1 slots ⋆ Eq m32 ⋆
                (Reserve calleeBudget sp1 ⋆ R_outer) := by
              dsimp only [R_outer]
              rwa [← sep_assoc (Reserve calleeBudget sp1)]
            exact split_callee_reserve hcbLe hcal_fit hdmem'
          have hcallEv := hfnSpec (vals args') m32 m64 P
            { s with regs := r2, dmem := s.dmem } link R_call
            hemb hΓg hlinkRT.1 hargs2 hra2 (by rw [hsp2]; exact hsp1_mod16)
            (by rw [hsp2]; omega) hdmem_call
          refine eventually_trans _ _ _ _ hcallEv ?_
          rintro ⟨dRet, pcRet⟩ ⟨hpcRet, rets, m32', m64', hemb', hPrets, hretsIn, hrest, hdmemRet⟩
          dsimp only at hpcRet hretsIn hrest hdmemRet
          have hpcEq : pcRet = Host.addrOf (kJal + 1) := hpcRet.trans hlinkRT.2
          subst hpcEq
          have hspRet : dRet.regs.get .sp = sp1 := hrest.1.trans hsp2
          have hcsRet : ∀ r ∈ calleeSaved, dRet.regs.get r = initRegs.get r := fun r hr =>
            (hrest.2 r hr).trans (hcs2 r hr)
          have hdmemBack : dRet.dmem =⋆ SlotMem sp1 slots ⋆ Eq m32' ⋆
              (Reserve calleeBudget sp1 ⋆ R_outer) := by
            rw [hsp2] at hdmemRet
            exact reassemble_callee_reserve hcbLe hcal_fit hdmemRet
          have hdmemBack_slots : dRet.dmem =⋆ SlotMem (dRet.regs.get .sp) slots ⋆
              (Eq m32' ⋆ (Reserve calleeBudget sp1 ⋆ R_outer)) := by
            rw [hspRet]; rwa [sep_assoc] at hdmemBack
          have hkR' : WP.IsInfixAt cR Host.prog (kJal + 1) := by
            have hidx : k0 + (cA ++ ([.instr ⟨.JAL .ra (.label g)⟩] : Program)).length =
                kJal + 1 := by
              simp [kJal, List.length_append, Nat.add_assoc]
            rwa [← hidx]
          have hkK' : WP.IsInfixAt cK Host.prog (kJal + 1 + cR.length) := by
            have hidx : k0 + (cA ++ ([.instr ⟨.JAL .ra (.label g)⟩] : Program) ++ cR).length =
                kJal + 1 + cR.length := by
              simp only [kJal, List.length_append, List.length_singleton]; omega
            rwa [← hidx]
          apply step1_of_wp_cps hkR'
          apply emitStoreRegsToSlots_wp retRegs vs.length hR
            retRegs_ne_t3 (by rw [hspRet]; exact mod4_of_mod16 hsp1_mod16) hdmemBack_slots
            hretsIn (by omega)
          intro r3 dmem3 slots3 h3 hdmem3 hlen3 hlo3 hhi3 htup3
          have hsp3 : r3.get .sp = sp1 := (h3 .sp (by simp)).trans hspRet
          have hcs3 : ∀ r ∈ calleeSaved, r3.get r = initRegs.get r := fun r hr =>
            (h3 r (by simp [t3_not_mem_calleeSaved r hr])).trans (hcsRet r hr)
          have hra3 : ∃ h : numSlots < slots3.length, slots3[numSlots] = ra := by
            have hlt3 : numSlots < slots3.length := by rw [hlen3]; exact hraLt
            refine ⟨hlt3, ?_⟩
            have hq := hhi3 numSlots (by omega)
            rw [List.getElem?_eq_getElem hlt3, List.getElem?_eq_getElem hraLt] at hq
            exact (Option.some.inj hq).trans hraVal
          have hbody3 : BodyStateOk initRegs ra sp1 numSlots
              (Reserve calleeBudget sp1 ⋆
                Owned pad (sp1 + BitVec.ofNat 32 (4 * (numSlots + 1))) ⋆ R)
              { dRet with regs := r3, dmem := dmem3 } slots3 m32' m64' := by
            refine ⟨hsp3, hcs3, hlen3.trans hslen, hra3, hemb', ?_⟩
            rw [hspRet] at hdmem3
            rw [← sep_assoc] at hdmem3
            dsimp only [R_outer] at hdmem3
            rwa [sep_assoc (Reserve calleeBudget sp1)]
          have hvs3 : SlotEnvRel (pushTup rets vs) slots3 :=
            slotEnvRel_pushTup
              (slotEnvRel_of_agree hvs (by rw [hlen3]; exact hvs.1) hlo3) htup3
          have hls3 := labelEnvRel_pushTup hls rets
          exact hK rets hk hkchk hls3 hbody3 hvs3 (hP rets m64' hPrets)
            (kJal + 1 + cR.length) hkK'

private theorem compileTFlat_jnz_wp [Host]
    {Γ : Env} {allowed : List SigEntry} {fnName : Sym}
    {tmpBase numSlots fb : Nat} {rs : List Ty} {Q : Post rs}
    {finalPost : MachineState 32 → Prop}
    {initRegs : RegFile 32} {ra sp1 : BitVec 32} {R_body : Mem 32 → Prop}
    {c : Arg K .bool} {t e : TFlat rs}
    {vs : List ((t : Ty) × Val t)} {ls : List ((ts : List Ty) × Cont ts)}
    {lblStack : List (Label × Nat)} {nextLbl : Nat} {prog : Program} {nextLbl' : Nat}
    {s : MachineData 32} {slots : List (BitVec 32)} {m32 : Mem 32} {m64 : Mem 64} {k0 : Nat}
    (hsp1_mod16 : sp1.toNat % 16 = 0)
    (hcomp : compileTFlat fnName tmpBase numSlots fb (.jnz c t e) vs.length lblStack nextLbl =
      some (prog, nextLbl'))
    (hchk : checkTFlat allowed (.jnz c t e) = true)
    (hbody : BodyStateOk initRegs ra sp1 numSlots R_body s slots m32 m64)
    (hvs : SlotEnvRel vs slots)
    (hwp : wpAligned Γ Q (fun _ _ _ _ => False) (denote Val Cont (.jnz c t e) vs ls) m64)
    (hk0 : WP.IsInfixAt prog Host.prog k0)
    (hT : ∀ {nl1 : Nat} {cT : Program} {nl2 : Nat} {s' : MachineData 32},
      compileTFlat fnName tmpBase numSlots fb t vs.length lblStack nl1 = some (cT, nl2) →
      checkTFlat allowed t = true →
      BodyStateOk initRegs ra sp1 numSlots R_body s' slots m32 m64 →
      wpAligned Γ Q (fun _ _ _ _ => False) (denote Val Cont t vs ls) m64 →
      ∀ k1, WP.IsInfixAt cT Host.prog k1 →
        Eventually (step1 .rv32im Host.exe) finalPost ⟨s', Host.addrOf k1⟩)
    (hE : ∀ {cE : Program} {nl1 : Nat} {s' : MachineData 32},
      compileTFlat fnName tmpBase numSlots fb e vs.length lblStack (nextLbl + 1) = some (cE, nl1) →
      checkTFlat allowed e = true →
      BodyStateOk initRegs ra sp1 numSlots R_body s' slots m32 m64 →
      wpAligned Γ Q (fun _ _ _ _ => False) (denote Val Cont e vs ls) m64 →
      ∀ k1, WP.IsInfixAt cE Host.prog k1 →
        Eventually (step1 .rv32im Host.exe) finalPost ⟨s', Host.addrOf k1⟩) :
    Eventually (step1 .rv32im Host.exe) finalPost ⟨s, Host.addrOf k0⟩ := by
  dsimp only [checkTFlat] at hchk; simp only [Bool.and_eq_true] at hchk
  dsimp only [denote] at hwp
  cases hdc : denoteArg vs c with
  | none => rw [hdc] at hwp; exact False.elim hwp
  | some c' =>
    rw [hdc] at hwp
    dsimp only [wpAligned] at hwp
    dsimp only [compileTFlat] at hcomp
    cases hC : emitLoadArg .t0 .bool c (slotOfDepth vs.length) with
    | none => simp [hC] at hcomp
    | some cC =>
      cases hE' : compileTFlat fnName tmpBase numSlots fb e vs.length lblStack (nextLbl + 1) with
      | none => simp [hC, hE'] at hcomp
      | some resE =>
        rcases resE with ⟨cE, nl1⟩
        simp only [hC, hE'] at hcomp
        cases hT' : compileTFlat fnName tmpBase numSlots fb t vs.length lblStack nl1 with
        | none => simp [hT'] at hcomp
        | some resT =>
          rcases resT with ⟨cT, nl2⟩
          simp only [hT', Option.some.injEq, Prod.mk.injEq] at hcomp
          rcases hcomp with ⟨rfl, rfl⟩
          obtain ⟨hk1234, hkT⟩ := WP.IsInfixAt.append hk0
          obtain ⟨hk123, hkLbl⟩ := WP.IsInfixAt.append hk1234
          obtain ⟨hk12, hkE⟩ := WP.IsInfixAt.append hk123
          obtain ⟨hkC, hkBne⟩ := WP.IsInfixAt.append hk12
          obtain ⟨hspEq, hcs, hslen, ⟨hraLt, hraVal⟩, hemb, hdmem⟩ := hbody
          have hdmem_slots : s.dmem =⋆ SlotMem (s.regs.get .sp) slots ⋆ (Eq m32 ⋆ R_body) := by
            rw [hspEq]; rwa [sep_assoc] at hdmem
          apply step1_of_wp_cps hkC
          apply emitLoadArg_wp .t0 (by decide) .bool c
            (slotOfDepth vs.length) hC (by rw [hspEq]; exact mod4_of_mod16 hsp1_mod16)
            hdmem_slots (argHolds_of_denoteArg hvs hdc)
          intro r1 h1 hc1
          have hscr1 : ScratchOnly s.regs r1 :=
            regsEqOutside_mono
              (fun r hr => by simp at hr; rcases hr with rfl | rfl <;> simp [scratchRegs]) h1
          have hsp1' : r1.get .sp = sp1 := (scratchOnly_sp hscr1).trans hspEq
          have hcs1 : ∀ r ∈ calleeSaved, r1.get r = initRegs.get r := fun r hr =>
            (hscr1 r (scratch_not_mem_calleeSaved r hr)).trans (hcs r hr)
          have hbody1 : BodyStateOk initRegs ra sp1 numSlots R_body
              { s with regs := r1 } slots m32 m64 :=
            ⟨hsp1', hcs1, hslen, ⟨hraLt, hraVal⟩, hemb, hdmem⟩
          dsimp only [Rv32ValHolds] at hc1
          apply step_bne_t0_x0 hkBne.cons.1 hc1
          · intro htrue
            have hlblAddr : Kraken.label! (mkBlockLabel fnName nextLbl) =
                Host.addrOf (k0 + (cC ++
                  ([.instr ⟨.BNE .t0 .x0 (.label (mkBlockLabel fnName nextLbl))⟩] : Program) ++
                  cE).length) :=
              Host.label!_eq_addrOf hkLbl.cons.1
            rw [hlblAddr]
            apply Host.eventually_label .rv32im hkLbl.cons.1
            have hkT' : WP.IsInfixAt cT Host.prog
                (k0 + (cC ++
                  ([.instr ⟨.BNE .t0 .x0 (.label (mkBlockLabel fnName nextLbl))⟩] : Program) ++
                  cE).length + 1) := by
              simpa [List.length_append, List.length_singleton, Nat.add_assoc] using hkT
            exact hT hT' hchk.1.2 hbody1 (hwp.1 htrue) _ hkT'
          · intro hfalse
            have hkE' : WP.IsInfixAt cE Host.prog (k0 + cC.length + 1) := by
              simpa [List.length_append, List.length_singleton, Nat.add_assoc] using hkE
            exact hE hE' hchk.2 hbody1 (hwp.2 hfalse) _ hkE'

private theorem compileTFlat_jump_wp [Host]
    {Γ : Env} {fnName : Sym} {tmpBase numSlots fb : Nat} {rs ts : List Ty} {Q : Post rs}
    {finalPost : MachineState 32 → Prop}
    {initRegs : RegFile 32} {ra sp1 : BitVec 32} {R_body : Mem 32 → Prop}
    {j : Nat} {args : Tup (Arg K) ts}
    {vs : List ((t : Ty) × Val t)} {ls : List ((ts : List Ty) × Cont ts)}
    {lblStack : List (Label × Nat)} {nextLbl : Nat} {prog : Program} {nextLbl' : Nat}
    {s : MachineData 32} {slots : List (BitVec 32)} {m32 : Mem 32} {m64 : Mem 64} {k0 : Nat}
    (hsp1_mod16 : sp1.toNat % 16 = 0)
    (hcomp : compileTFlat fnName tmpBase numSlots fb (.jump (rs := rs) j args)
      vs.length lblStack nextLbl = some (prog, nextLbl'))
    (hmaxS : maxSlotsFlat (.jump (rs := rs) j args) vs.length ≤ tmpBase)
    (hmaxJ : tmpBase + maxJumpArityFlat (.jump (rs := rs) j args) ≤ numSlots)
    (hls : LabelEnvRel finalPost initRegs ra sp1 tmpBase numSlots R_body vs ls lblStack)
    (hbody : BodyStateOk initRegs ra sp1 numSlots R_body s slots m32 m64)
    (hvs : SlotEnvRel vs slots)
    (hwp : wpAligned Γ Q (fun _ _ _ _ => False)
      (denote Val Cont (.jump (rs := rs) j args) vs ls) m64)
    (hk0 : WP.IsInfixAt prog Host.prog k0) :
    Eventually (step1 .rv32im Host.exe) finalPost ⟨s, Host.addrOf k0⟩ := by
  dsimp only [denote] at hwp
  cases hll : lookupL ls ts j with
  | none => rw [hll] at hwp; exact False.elim hwp
  | some J =>
    cases hda : denoteArgs vs args with
    | none => rw [hll, hda] at hwp; exact False.elim hwp
    | some args' =>
      rw [hll, hda] at hwp
      dsimp only [wpAligned] at hwp
      dsimp only [compileTFlat] at hcomp
      cases hlg : listGet? lblStack j with
      | none => simp [hlg] at hcomp
      | some entry =>
        rcases entry with ⟨lbl, dstBase⟩
        simp only [hlg] at hcomp
        cases hm : emitParallelArgMoves args (slotOfDepth vs.length) dstBase tmpBase with
        | none => simp [hm] at hcomp
        | some cM =>
          simp only [hm, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hcomp
          rcases hcomp with ⟨rfl, rfl⟩
          obtain ⟨hkM, hkJal⟩ := WP.IsInfixAt.append hk0
          obtain ⟨hdst_le_vs, hdst_tmp, hcont⟩ := labelEnvRel_lookup hls hll hlg
          obtain ⟨hspEq, hcs, hslen, ⟨hraLt, hraVal⟩, hemb, hdmem⟩ := hbody
          have hnv_le_tmp : vs.length ≤ tmpBase := hmaxS
          have htmp_le_num : tmpBase + ts.length ≤ numSlots := hmaxJ
          have htmp_le_slots : tmpBase + ts.length ≤ slots.length := by omega
          have hdmem_slots : s.dmem =⋆ SlotMem (s.regs.get .sp) slots ⋆ (Eq m32 ⋆ R_body) := by
            rw [hspEq]; rwa [sep_assoc] at hdmem
          apply step1_of_wp_cps hkM
          apply emitParallelArgMoves_wp args vs.length dstBase tmpBase
            hm rfl (by rw [hspEq]; exact mod4_of_mod16 hsp1_mod16) hdmem_slots hvs hda
            hnv_le_tmp hdst_tmp htmp_le_slots
          intro r' dmem' slots' hscr hdmem' hlen' hlo hhi htup
          have hsp' : r'.get .sp = sp1 := (scratchOnly_sp hscr).trans hspEq
          have hcs' : ∀ r ∈ calleeSaved, r'.get r = initRegs.get r := fun r hr =>
            (hscr r (scratch_not_mem_calleeSaved r hr)).trans (hcs r hr)
          have hra' : ∃ h : numSlots < slots'.length, slots'[numSlots] = ra := by
            have hlt' : numSlots < slots'.length := by rw [hlen']; exact hraLt
            refine ⟨hlt', ?_⟩
            have hq := hhi numSlots (by omega)
            rw [List.getElem?_eq_getElem hlt', List.getElem?_eq_getElem hraLt] at hq
            exact (Option.some.inj hq).trans hraVal
          have hbody' : BodyStateOk initRegs ra sp1 numSlots R_body
              { s with regs := r', dmem := dmem' } slots' m32 m64 := by
            refine ⟨hsp', hcs', hlen'.trans hslen, hra', hemb, ?_⟩
            rw [hspEq] at hdmem'; rwa [← sep_assoc] at hdmem'
          have hpref' : SlotPrefixHolds vs slots' dstBase :=
            slotPrefixHolds_of_agree
              (slotPrefixHolds_mono hdst_le_vs ((slotEnvRel_iff_prefix vs slots).mp hvs))
              (by rw [hlen']; have := hvs.1; omega) hlo
          apply step_jal_x0 hkJal.cons.1
          exact hcont (vals args') m64 hwp { s with regs := r', dmem := dmem' } slots' m32
            hbody' hpref' htup

private theorem compileTFlat_ret_wp [Host]
    {Γ : Env} {fnName : Sym} {tmpBase numSlots fb pad calleeBudget bound : Nat}
    {rs : List Ty} {Q : Post rs}
    {initRegs : RegFile 32} {ra sp1 : BitVec 32} {R : Mem 32 → Prop}
    {vs' : Tup (Arg K) rs}
    {vs : List ((t : Ty) × Val t)} {ls : List ((ts : List Ty) × Cont ts)}
    {lblStack : List (Label × Nat)} {nextLbl : Nat} {prog : Program} {nextLbl' : Nat}
    {s : MachineData 32} {slots : List (BitVec 32)} {m32 : Mem 32} {m64 : Mem 64} {k0 : Nat}
    (hraMod : ra.toNat % 4 = 0)
    (hsp1_eq : sp1 = initRegs.get .sp - BitVec.ofNat 32 fb)
    (hsp1_add : sp1 + BitVec.ofInt 32 (fb : Int) = initRegs.get .sp)
    (hsp1_mod16 : sp1.toNat % 16 = 0)
    (hfb_eq : 4 * (numSlots + 1) + pad = fb)
    (hbound_eq : fb + calleeBudget = bound)
    (hbound_fit : bound ≤ 2 ^ 32)
    (hcomp : compileTFlat fnName tmpBase numSlots fb (.ret vs') vs.length lblStack nextLbl =
      some (prog, nextLbl'))
    (hbody : BodyStateOk initRegs ra sp1 numSlots
      (Reserve calleeBudget sp1 ⋆ Owned pad (sp1 + BitVec.ofNat 32 (4 * (numSlots + 1))) ⋆ R)
      s slots m32 m64)
    (hvs : SlotEnvRel vs slots)
    (hwp : wpAligned Γ Q (fun _ _ _ _ => False) (denote Val Cont (.ret vs') vs ls) m64)
    (hk0 : WP.IsInfixAt prog Host.prog k0) :
    Eventually (step1 .rv32im Host.exe) (Rv32FnPost Q initRegs ra bound R) ⟨s, Host.addrOf k0⟩ := by
  dsimp only [denote] at hwp
  cases hda : denoteArgs vs vs' with
  | none => rw [hda] at hwp; exact False.elim hwp
  | some vs'' =>
    rw [hda] at hwp
    dsimp only [wpAligned] at hwp
    dsimp only [compileTFlat] at hcomp
    cases hR : emitLoadArgsToRegs (slotOfDepth vs.length) retRegs vs' with
    | none => simp [hR] at hcomp
    | some cR =>
      simp only [hR, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hcomp
      rcases hcomp with ⟨rfl, rfl⟩
      obtain ⟨hk123, hkJalr⟩ := WP.IsInfixAt.append hk0
      obtain ⟨hk12, hkAdd⟩ := WP.IsInfixAt.append hk123
      obtain ⟨hkR, hkLdRa⟩ := WP.IsInfixAt.append hk12
      obtain ⟨hspEq, hcs, hslen, ⟨hraLt, hraVal⟩, hemb, hdmem⟩ := hbody
      have hdmem_slots : s.dmem =⋆ SlotMem (s.regs.get .sp) slots ⋆
          (Eq m32 ⋆ (Reserve calleeBudget sp1 ⋆
            Owned pad (sp1 + BitVec.ofNat 32 (4 * (numSlots + 1))) ⋆ R)) := by
        rw [hspEq]; rwa [sep_assoc] at hdmem
      apply step1_of_wp_cps hkR
      apply emitLoadArgsToRegs_wp (slotOfDepth vs.length)
        retRegs vs' hR retRegs_nodup
        (fun r hr => ⟨retRegs_ne_x0 r hr, retRegs_ne_t3 r hr, retRegs_ne_sp r hr⟩)
        (by rw [hspEq]; exact mod4_of_mod16 hsp1_mod16) hdmem_slots
        (argsHolds_of_denoteArgs hvs hda)
      intro r1 h1 hrets1
      have hsp1' : r1.get .sp = sp1 := by
        rw [h1 .sp (by simp [sp_not_mem_retRegs]), hspEq]
      have hcs1 : ∀ r ∈ calleeSaved, r1.get r = initRegs.get r := fun r hr => by
        rw [h1 r (by simp [retRegs_disj_calleeSaved r hr, t3_not_mem_calleeSaved r hr])]
        exact hcs r hr
      apply step1_of_wp_cps hkLdRa
      apply emitLoadSlot_wp .ra numSlots
        (by rw [hsp1']; exact mod4_of_mod16 hsp1_mod16)
        (by rw [hsp1']; rw [hspEq] at hdmem_slots; exact hdmem_slots) hraLt
      intro r2 h2 hra2
      have hra2' : r2.get .ra = ra := (hra2 (by decide)).trans hraVal
      have hsp2 : r2.get .sp = sp1 := (h2 .sp (by simp)).trans hsp1'
      have hcs2 : ∀ r ∈ calleeSaved, r2.get r = initRegs.get r := fun r hr =>
        (h2 r (by simp [ra_not_mem_calleeSaved r hr, t3_not_mem_calleeSaved r hr])).trans
          (hcs1 r hr)
      have hrets2 : Rv32RetsIn r2 (vals vs'') :=
        rv32ValsInRegs_congr (fun r hr =>
          h2 r (by simp [retRegs_ne_ra r hr, retRegs_ne_t3 r hr])) hrets1
      have hkAdd' : WP.IsInfixAt (emitAddSpImm .sp .sp (fb : Int)) Host.prog
          (k0 + cR.length + (emitLoadSlot .ra numSlots).length) := by
        simpa [List.length_append, Nat.add_assoc] using hkAdd
      apply step1_of_wp_cps hkAdd'
      apply emitAddSpImm_wp .sp .sp (fb : Int) (by decide)
      intro r3 h3 hsp3
      have hsp3' : r3.get .sp = initRegs.get .sp := by
        rw [hsp3, RegFile.get_set_same _ (by decide), hsp2, hsp1_add]
      have hra3 : r3.get .ra = ra := (h3 .ra (by simp)).trans hra2'
      have hcs3 : ∀ r ∈ calleeSaved, r3.get r = initRegs.get r := fun r hr =>
        (h3 r (by simp [sp_not_mem_calleeSaved r hr, t3_not_mem_calleeSaved r hr])).trans
          (hcs2 r hr)
      have hrets3 : Rv32RetsIn r3 (vals vs'') :=
        rv32ValsInRegs_congr (fun r hr =>
          h3 r (by simp [retRegs_ne_sp r hr, retRegs_ne_t3 r hr])) hrets2
      have hkJalr' : Host.prog[k0 + cR.length + (emitLoadSlot .ra numSlots).length +
          (emitAddSpImm .sp .sp (fb : Int)).length]? =
          some (.instr ⟨.JALR .x0 .ra (.int64 0)⟩) := by
        simpa [List.length_append, Nat.add_assoc] using hkJalr.cons.1
      apply step_jalr_ret hkJalr' hra3 hraMod
      refine ⟨rfl, vals vs'', m32, m64, hemb, hwp, hrets3, ⟨hsp3', hcs3⟩, ?_⟩
      exact reassemble_frame hsp1_eq hfb_eq hbound_eq hbound_fit hslen hdmem

private theorem compileTFlat_group_wp [Host]
    {Γ : Env} {allowed : List SigEntry} {fnName : Sym}
    {tmpBase numSlots fb : Nat} {rs : List Ty} {sig : List (List Ty)} {Q : Post rs}
    {finalPost : MachineState 32 → Prop}
    {initRegs : RegFile 32} {ra sp1 : BitVec 32} {R_body : Mem 32 → Prop}
    {bodies : TBlocks rs sig} {k : TFlat rs}
    {vs : List ((t : Ty) × Val t)} {ls : List ((ts : List Ty) × Cont ts)}
    {lblStack : List (Label × Nat)} {nextLbl : Nat} {prog : Program} {nextLbl' : Nat}
    {s : MachineData 32} {m64 : Mem 64} {k0 : Nat}
    (hcomp : compileTFlat fnName tmpBase numSlots fb (.group bodies k) vs.length lblStack nextLbl =
      some (prog, nextLbl'))
    (hchk : checkTFlat allowed (.group bodies k) = true)
    (hmaxS : maxSlotsFlat (.group bodies k) vs.length ≤ tmpBase)
    (hls : LabelEnvRel finalPost initRegs ra sp1 tmpBase numSlots R_body vs ls lblStack)
    (hwp : wpAligned Γ Q (fun _ _ _ _ => False) (denote Val Cont (.group bodies k) vs ls) m64)
    (hk0 : WP.IsInfixAt prog Host.prog k0)
    (hB : ∀ {ls' : List ((ts : List Ty) × Cont ts)} {lblStack' entries : List (Label × Nat)}
        {nl2 : Nat} {cB : Program} {nl3 : Nat},
      compileTBlocks fnName tmpBase numSlots fb bodies vs.length lblStack' entries nl2 =
        some (cB, nl3) →
      checkTBlocks allowed bodies = true →
      LabelEnvRel finalPost initRegs ra sp1 tmpBase numSlots R_body vs ls' lblStack' →
      entries.length = sig.length →
      ∀ k1, WP.IsInfixAt cB Host.prog k1 →
        ClosedAligned Γ Q (fun _ _ _ _ => False) (denoteB Val Cont bodies vs ls')
          (mkGroupConts finalPost initRegs ra sp1 numSlots R_body vs sig entries))
    (hK : ∀ {ls' : List ((ts : List Ty) × Cont ts)} {lblStack' : List (Label × Nat)}
        {cK : Program} {nl2 : Nat},
      compileTFlat fnName tmpBase numSlots fb k vs.length lblStack' (nextLbl + sig.length) =
        some (cK, nl2) →
      checkTFlat allowed k = true →
      LabelEnvRel finalPost initRegs ra sp1 tmpBase numSlots R_body vs ls' lblStack' →
      wpAligned Γ Q (fun _ _ _ _ => False) (denote Val Cont k vs ls') m64 →
      ∀ k1, WP.IsInfixAt cK Host.prog k1 →
        Eventually (step1 .rv32im Host.exe) finalPost ⟨s, Host.addrOf k1⟩) :
    Eventually (step1 .rv32im Host.exe) finalPost ⟨s, Host.addrOf k0⟩ := by
  dsimp only [checkTFlat] at hchk; simp only [Bool.and_eq_true] at hchk
  dsimp only [denote, wpAligned] at hwp
  dsimp only [compileTFlat] at hcomp
  let newEntries := allocBlockLabels fnName vs.length nextLbl sig.length
  let lblStack' := pushTypes newEntries lblStack
  cases hK' : compileTFlat fnName tmpBase numSlots fb k
      vs.length lblStack' (nextLbl + sig.length) with
  | none => simp [newEntries, lblStack', hK'] at hcomp
  | some resK =>
    rcases resK with ⟨cK, nl2⟩
    simp only [newEntries, lblStack'] at hK'
    simp only [hK'] at hcomp
    cases hB' : compileTBlocks fnName tmpBase numSlots fb bodies
        vs.length lblStack' newEntries nl2 with
    | none => simp [newEntries, lblStack', hB'] at hcomp
    | some resB =>
      rcases resB with ⟨cB, nl3⟩
      simp only [newEntries, lblStack'] at hB'
      simp only [hB', Option.some.injEq, Prod.mk.injEq] at hcomp
      rcases hcomp with ⟨rfl, rfl⟩
      obtain ⟨hkK, hkB⟩ := WP.IsInfixAt.append hk0
      obtain ⟨hEntLen, hEntDb⟩ := allocBlockLabels_props fnName vs.length nextLbl sig.length
      let Js := mkGroupConts finalPost initRegs ra sp1 numSlots R_body vs sig newEntries
      have hmaxB : maxSlotsBlocks bodies vs.length ≤ tmpBase :=
        Nat.le_trans (Nat.le_max_left _ _) hmaxS
      have hls' : LabelEnvRel finalPost initRegs ra sp1 tmpBase numSlots
          R_body vs (pushTup Js ls) lblStack' :=
        labelEnvRel_pushGroup hls hEntLen hEntDb
          (fun ts hts => Nat.le_trans (maxSlotsBlocks_mem_le bodies vs.length ts hts) hmaxB)
      have hClosed : ClosedAligned Γ Q (fun _ _ _ _ => False)
          (denoteB Val Cont bodies vs (pushTup Js ls)) Js :=
        hB hB' hchk.1.2 hls' hEntLen (k0 + cK.length) hkB
      exact hK hK' hchk.2 hls' (hwp Js hClosed) k0 hkK

mutual
/-- **Body Compiler Soundness (`compileTFlat_wp`):**
For every checked `TFlat rs` term compiled into `prog`, if `prog` occurs contiguously at index
`k0` of `Host.prog`, `BodyStateOk`, `SlotEnvRel`, `LabelEnvRel`, `CallEnvRel`, and `wpAligned`
hold, then RV32IM execution from `Host.addrOf k0` reaches `Rv32FnPost Q initRegs ra bound R`. -/
theorem compileTFlat_wp [Host]
    {Γ : Env} {allowed : List SigEntry} {called : List Sym}
    {fnName : Sym} {tmpBase numSlots fb pad calleeBudget bound : Nat}
    {rs : List Ty} {Q : Post rs}
    {initRegs : RegFile 32} {ra sp1 : BitVec 32} {R : Mem 32 → Prop}
    (hraMod : ra.toNat % 4 = 0)
    (hsp1_eq : sp1 = initRegs.get .sp - BitVec.ofNat 32 fb)
    (hsp1_add : sp1 + BitVec.ofInt 32 (fb : Int) = initRegs.get .sp)
    (hsp1_mod16 : sp1.toNat % 16 = 0)
    (hcal_le_sp1 : calleeBudget ≤ sp1.toNat)
    (hfb_eq : 4 * (numSlots + 1) + pad = fb)
    (hbound_eq : fb + calleeBudget = bound)
    (hbound_fit : bound ≤ 2 ^ 32)
    (hcal_fit : calleeBudget ≤ 2 ^ 32)
    (hCallees : CallEnvRel Γ allowed called calleeBudget) :
    ∀ (tf : TFlat rs) (vs : List ((t : Ty) × Val t)) (ls : List ((ts : List Ty) × Cont ts))
      (lblStack : List (Label × Nat)) (nextLbl : Nat) {prog : Program} {nextLbl' : Nat},
      compileTFlat fnName tmpBase numSlots fb tf vs.length lblStack nextLbl =
        some (prog, nextLbl') →
      checkTFlat allowed tf = true →
      (∀ g ∈ flatCallees tf, g ∈ called) →
      maxSlotsFlat tf vs.length ≤ tmpBase →
      tmpBase + maxJumpArityFlat tf ≤ numSlots →
      LabelEnvRel (Rv32FnPost Q initRegs ra bound R) initRegs ra sp1 tmpBase numSlots
        (Reserve calleeBudget sp1 ⋆ Owned pad (sp1 + BitVec.ofNat 32 (4 * (numSlots + 1))) ⋆ R)
        vs ls lblStack →
      ∀ {s : MachineData 32} {slots : List (BitVec 32)} {m32 : Mem 32} {m64 : Mem 64},
        BodyStateOk initRegs ra sp1 numSlots
          (Reserve calleeBudget sp1 ⋆ Owned pad (sp1 + BitVec.ofNat 32 (4 * (numSlots + 1))) ⋆ R)
          s slots m32 m64 →
        SlotEnvRel vs slots →
        wpAligned Γ Q (fun _ _ _ _ => False) (denote Val Cont tf vs ls) m64 →
        ∀ k0, WP.IsInfixAt prog Host.prog k0 →
          Eventually (step1 .rv32im Host.exe) (Rv32FnPost Q initRegs ra bound R) ⟨s, Host.addrOf k0⟩
  | .let_ _ k, vs, ls, lblStack, nextLbl, _, _,
      hcomp, hchk, hcalSub, hmaxS, hmaxJ, hls, _, _, _, _, hbody, hvs, hwp, _, hk0 =>
    compileTFlat_let_wp hsp1_mod16 hcomp hchk hmaxS hmaxJ hls hbody hvs hwp hk0
      fun v hk hkchk hmaxSK hls' hbody' hvs' hres k1 hk1 =>
        compileTFlat_wp hraMod hsp1_eq hsp1_add hsp1_mod16 hcal_le_sp1 hfb_eq
          hbound_eq hbound_fit hcal_fit hCallees k (⟨_, v⟩ :: vs) ls lblStack nextLbl
          (by simpa [List.length_cons] using hk) hkchk hcalSub
          (by simpa [List.length_cons] using hmaxSK) hmaxJ hls' hbody' hvs' hres k1 hk1
  | .load t _ k, vs, ls, lblStack, nextLbl, _, _,
      hcomp, hchk, hcalSub, hmaxS, hmaxJ, hls, _, _, _, _, hbody, hvs, hwp, _, hk0 =>
    compileTFlat_load_wp hsp1_mod16 hcomp hchk hmaxS hmaxJ hls hbody hvs hwp hk0
      fun v hk hkchk hls' hbody' hvs' hwpK k1 hk1 =>
        compileTFlat_wp hraMod hsp1_eq hsp1_add hsp1_mod16 hcal_le_sp1 hfb_eq
          hbound_eq hbound_fit hcal_fit hCallees k (⟨t, v⟩ :: vs) ls lblStack nextLbl
          (by simpa [List.length_cons] using hk) hkchk hcalSub
          (by simpa [maxSlotsFlat, List.length_cons] using hmaxS) hmaxJ
          hls' hbody' hvs' hwpK k1 hk1
  | .store _ _ k, vs, ls, lblStack, nextLbl, _, _,
      hcomp, hchk, hcalSub, hmaxS, hmaxJ, hls, _, _, _, _, hbody, hvs, hwp, _, hk0 =>
    compileTFlat_store_wp hsp1_mod16 hcomp hchk hbody hvs hwp hk0
      fun hk hkchk hbody' hwpK k1 hk1 =>
        compileTFlat_wp hraMod hsp1_eq hsp1_add hsp1_mod16 hcal_le_sp1 hfb_eq
          hbound_eq hbound_fit hcal_fit hCallees k vs ls lblStack nextLbl
          hk hkchk hcalSub hmaxS hmaxJ hls hbody' hvs hwpK k1 hk1
  | .call _ bs _ k _, vs, ls, lblStack, nextLbl, _, _,
      hcomp, hchk, hcalSub, hmaxS, hmaxJ, hls, _, _, _, _, hbody, hvs, hwp, _, hk0 =>
    compileTFlat_call_wp hsp1_mod16 hcal_le_sp1 hcal_fit hCallees hcomp hchk hcalSub hmaxS hmaxJ
      hls hbody hvs hwp hk0 fun rets hk hkchk hls3 hbody3 hvs3 hwpK k1 hk1 =>
        have hlenPush : (pushTup rets vs).length = vs.length + bs.length := pushTup_length rets vs
        compileTFlat_wp hraMod hsp1_eq hsp1_add hsp1_mod16 hcal_le_sp1 hfb_eq
          hbound_eq hbound_fit hcal_fit hCallees k (pushTup rets vs) ls lblStack nextLbl
          (by rw [hlenPush]; exact hk) hkchk
          (fun c hc => hcalSub c (List.mem_cons_of_mem _ hc))
          (by rw [hlenPush]; exact hmaxS) hmaxJ hls3 hbody3 hvs3 hwpK k1 hk1
  | .jnz _ t e, vs, ls, lblStack, nextLbl, _, _,
      hcomp, hchk, hcalSub, hmaxS, hmaxJ, hls, _, _, _, _, hbody, hvs, hwp, _, hk0 =>
    compileTFlat_jnz_wp hsp1_mod16 hcomp hchk hbody hvs hwp hk0
      (fun hT hTchk hbody1 hwpT k1 hk1 =>
        compileTFlat_wp hraMod hsp1_eq hsp1_add hsp1_mod16 hcal_le_sp1 hfb_eq
          hbound_eq hbound_fit hcal_fit hCallees t vs ls lblStack _ hT hTchk
          (fun c hc => hcalSub c (List.mem_append_left _ hc))
          (Nat.le_trans (Nat.le_max_left _ _) hmaxS)
          (Nat.le_trans (Nat.add_le_add_left (Nat.le_max_left _ _) tmpBase) hmaxJ)
          hls hbody1 hvs hwpT k1 hk1)
      (fun hE hEchk hbody1 hwpE k1 hk1 =>
        compileTFlat_wp hraMod hsp1_eq hsp1_add hsp1_mod16 hcal_le_sp1 hfb_eq
          hbound_eq hbound_fit hcal_fit hCallees e vs ls lblStack (nextLbl + 1) hE hEchk
          (fun c hc => hcalSub c (List.mem_append_right _ hc))
          (Nat.le_trans (Nat.le_max_right _ _) hmaxS)
          (Nat.le_trans (Nat.add_le_add_left (Nat.le_max_right _ _) tmpBase) hmaxJ)
          hls hbody1 hvs hwpE k1 hk1)
  | .jump _ _, _, _, _, _, _, _,
      hcomp, _, _, hmaxS, hmaxJ, hls, _, _, _, _, hbody, hvs, hwp, _, hk0 =>
    compileTFlat_jump_wp hsp1_mod16 hcomp hmaxS hmaxJ hls hbody hvs hwp hk0
  | .ret _, _, _, _, _, _, _,
      hcomp, _, _, _, _, _, _, _, _, _, hbody, hvs, hwp, _, hk0 =>
    compileTFlat_ret_wp hraMod hsp1_eq hsp1_add hsp1_mod16 hfb_eq hbound_eq hbound_fit
      hcomp hbody hvs hwp hk0
  | .exit _ _, _, _, _, _, _, _, hcomp, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => by cases hcomp
  | .hlt, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hwp, _, _ => False.elim hwp
  | .group (sig := sig) bodies k, vs, _, _, nextLbl, _, _,
      hcomp, hchk, hcalSub, hmaxS, hmaxJ, hls, _, _, _, _, hbody, hvs, hwp, _, hk0 =>
    compileTFlat_group_wp hcomp hchk hmaxS hls hwp hk0
      (fun hB hBchk hls' hEntLen k1 hk1 =>
        compileTBlocks_wp hraMod hsp1_eq hsp1_add hsp1_mod16 hcal_le_sp1 hfb_eq
          hbound_eq hbound_fit hcal_fit hCallees bodies vs _ _ _ _ hB hBchk
          (fun c hc => hcalSub c (List.mem_append_left _ hc))
          (Nat.le_trans (Nat.le_max_left _ _) hmaxS)
          (Nat.le_trans (Nat.add_le_add_left (Nat.le_max_left _ _) tmpBase) hmaxJ)
          hls' hEntLen k1 hk1)
      (fun hK hKchk hls' hwpK k1 hk1 =>
        compileTFlat_wp hraMod hsp1_eq hsp1_add hsp1_mod16 hcal_le_sp1 hfb_eq
          hbound_eq hbound_fit hcal_fit hCallees k vs _ _ (nextLbl + sig.length) hK hKchk
          (fun c hc => hcalSub c (List.mem_append_right _ hc))
          (Nat.le_trans (Nat.le_max_right _ _) hmaxS)
          (Nat.le_trans (Nat.add_le_add_left (Nat.le_max_right _ _) tmpBase) hmaxJ)
          hls' hbody hvs hwpK k1 hk1)

/-- Mutual companion to `compileTFlat_wp`: proves `ClosedAligned` for the machine continuations
`mkGroupConts` of every block in a compiled `TBlocks rs sig`. -/
theorem compileTBlocks_wp [Host]
    {Γ : Env} {allowed : List SigEntry} {called : List Sym}
    {fnName : Sym} {tmpBase numSlots fb pad calleeBudget bound : Nat}
    {rs : List Ty} {Q : Post rs}
    {initRegs : RegFile 32} {ra sp1 : BitVec 32} {R : Mem 32 → Prop}
    (hraMod : ra.toNat % 4 = 0)
    (hsp1_eq : sp1 = initRegs.get .sp - BitVec.ofNat 32 fb)
    (hsp1_add : sp1 + BitVec.ofInt 32 (fb : Int) = initRegs.get .sp)
    (hsp1_mod16 : sp1.toNat % 16 = 0)
    (hcal_le_sp1 : calleeBudget ≤ sp1.toNat)
    (hfb_eq : 4 * (numSlots + 1) + pad = fb)
    (hbound_eq : fb + calleeBudget = bound)
    (hbound_fit : bound ≤ 2 ^ 32)
    (hcal_fit : calleeBudget ≤ 2 ^ 32)
    (hCallees : CallEnvRel Γ allowed called calleeBudget) :
    ∀ {sig : List (List Ty)} (bs : TBlocks rs sig) (vs : List ((t : Ty) × Val t))
      (ls : List ((ts : List Ty) × Cont ts)) (lblStack entries : List (Label × Nat))
      (nextLbl : Nat) {prog : Program} {nextLbl' : Nat},
      compileTBlocks fnName tmpBase numSlots fb bs vs.length lblStack entries nextLbl =
        some (prog, nextLbl') →
      checkTBlocks allowed bs = true →
      (∀ g ∈ blocksCallees bs, g ∈ called) →
      maxSlotsBlocks bs vs.length ≤ tmpBase →
      tmpBase + maxJumpArityBlocks bs ≤ numSlots →
      LabelEnvRel (Rv32FnPost Q initRegs ra bound R) initRegs ra sp1 tmpBase numSlots
        (Reserve calleeBudget sp1 ⋆ Owned pad (sp1 + BitVec.ofNat 32 (4 * (numSlots + 1))) ⋆ R)
        vs ls lblStack →
      entries.length = sig.length →
      ∀ k0, WP.IsInfixAt prog Host.prog k0 →
        ClosedAligned Γ Q (fun _ _ _ _ => False) (denoteB Val Cont bs vs ls)
          (mkGroupConts (Rv32FnPost Q initRegs ra bound R) initRegs ra sp1 numSlots
            (Reserve calleeBudget sp1 ⋆ Owned pad (sp1 + BitVec.ofNat 32 (4 * (numSlots + 1))) ⋆ R)
            vs sig entries)
  | [], .nil, _, _, _, [], _, _, _, _, _, _, _, _, _, _, _, _ => trivial
  | [], .nil, _, _, _, _ :: _, _, _, _, hcomp, _, _, _, _, _, _, _, _ => by cases hcomp
  | _ :: _, .cons _ _, _, _, _, [], _, _, _, hcomp, _, _, _, _, _, _, _, _ => by cases hcomp
  | ts :: sig, .cons b bs, vs, ls, lblStack, (lbl, _) :: rest, nextLbl, prog, nextLbl',
      hcomp, hchk, hcalSub, hmaxS, hmaxJ, hls, hEntLen, k0, hk0 => by
    simp only [checkTBlocks, Bool.and_eq_true] at hchk
    simp only [compileTBlocks] at hcomp
    cases hB : compileTFlat fnName tmpBase numSlots fb b
        (vs.length + ts.length) lblStack nextLbl with
    | none => simp [hB] at hcomp
    | some resB =>
      rcases resB with ⟨cB, nl1⟩
      simp only [hB] at hcomp
      cases hBs : compileTBlocks fnName tmpBase numSlots fb bs vs.length lblStack rest nl1 with
      | none => simp [hBs] at hcomp
      | some resBs =>
        rcases resBs with ⟨cBs, nl2⟩
        simp only [hBs, Option.some.injEq, Prod.mk.injEq] at hcomp
        rcases hcomp with ⟨rfl, rfl⟩
        obtain ⟨hkLbl, hkRest⟩ := hk0.cons
        obtain ⟨hkB, hkBs⟩ := WP.IsInfixAt.append hkRest
        dsimp only [denoteB, mkGroupConts, ClosedAligned]
        constructor
        · intro xs m64 hwpB s slots m32 hbody hpref htup
          rw [Host.label!_eq_addrOf hkLbl]
          apply Host.eventually_label .rv32im hkLbl
          have hvs' : SlotEnvRel (pushTup xs vs) slots :=
            slotEnvRel_pushTup ((slotEnvRel_iff_prefix vs slots).mpr hpref) htup
          have hls' := labelEnvRel_pushTup hls xs
          have hlenPush : (pushTup xs vs).length = vs.length + ts.length := pushTup_length xs vs
          exact compileTFlat_wp hraMod hsp1_eq hsp1_add hsp1_mod16 hcal_le_sp1 hfb_eq
            hbound_eq hbound_fit hcal_fit hCallees b (pushTup xs vs) ls lblStack nextLbl
            (by rw [hlenPush]; exact hB) hchk.1
            (fun c hc => hcalSub c (List.mem_append_left _ hc))
            (by rw [hlenPush]; exact Nat.le_trans (Nat.le_max_left _ _) hmaxS)
            (Nat.le_trans (Nat.add_le_add_left (Nat.le_max_left _ _) tmpBase) hmaxJ)
            hls' hbody hvs' hwpB (k0 + 1) hkB
        · exact compileTBlocks_wp hraMod hsp1_eq hsp1_add hsp1_mod16 hcal_le_sp1 hfb_eq
            hbound_eq hbound_fit hcal_fit hCallees bs vs ls lblStack rest nl1 hBs hchk.2
            (fun c hc => hcalSub c (List.mem_append_right _ hc))
            (Nat.le_trans (Nat.le_max_right _ _) hmaxS)
            (Nat.le_trans (Nat.add_le_add_left (Nat.le_max_right _ _) tmpBase) hmaxJ)
            hls (by simp at hEntLen; omega) (k0 + 1 + cB.length) hkBs
end

end BodyCompilerProof

/-! ## 5. Single-Function & Acyclic Module Soundness (`compileTFlatModule_fnSpec`) -/

section FunctionAndModuleProof

/-- **Single-Function Soundness (`compileTFlatFn_fnSpec_aligned`):**
Proves `Rv32FnSpec` for a single compiled `TFlatFn` against `Func.wpAligned` (handling arbitrary
4-byte-aligned heap stores and internal callees in `CallEnvRel`). -/
theorem compileTFlatFn_fnSpec_aligned [Host] {Γ : Env} {allowed : List SigEntry}
    {f : TFlatFn} {codeF : Program} {bound : Nat}
    (hcomp : compileTFlatFn f = some codeF)
    (hchk : checkTFlatFn allowed f = true)
    (hbound_ge : fnFrameBytes f ≤ bound)
    (hCallees : CallEnvRel Γ allowed (flatCallees f.body) (bound - fnFrameBytes f))
    (hinfix : (.label f.name :: codeF) <:+: Host.prog) :
    Rv32FnSpec f.name (Func.wpAligned Γ (denoteFunc (as := f.as) f.body)) bound := by
  simp only [checkTFlatFn, Bool.and_eq_true, decide_eq_true_eq] at hchk
  rcases hchk with ⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, _⟩, hbodyChk⟩
  unfold compileTFlatFn at hcomp
  dsimp only at hcomp
  cases hSt : emitStoreRegsToSlots argRegs 0 f.as.length with
  | none => simp [hSt] at hcomp
  | some storeArgs =>
    cases hBd : compileTFlat f.name (fnVarSlots f) (fnNumSlots f) (fnFrameBytes f)
        f.body f.as.length [] 0 with
    | none => simp [hSt, hBd] at hcomp
    | some res =>
      rcases res with ⟨codeBody, nl'⟩
      simp only [hSt, hBd, Option.some.injEq] at hcomp
      subst hcomp
      obtain ⟨kEntry, hkEntry⟩ := WP.isInfix_iff_exists_isInfixAt.mp hinfix
      obtain ⟨hkLbl, hkBodyAll⟩ := hkEntry.cons
      obtain ⟨hk123, hkCode⟩ := WP.IsInfixAt.append hkBodyAll
      obtain ⟨hk12, hkStoreArgs⟩ := WP.IsInfixAt.append hk123
      obtain ⟨hkSubSp, hkSaveRa⟩ := WP.IsInfixAt.append hk12
      intro args m32 m64 Q s ra R hemb hspec hraMod hargs hra hsp16 hbound_sp hdmem
      rw [Host.label!_eq_addrOf hkLbl]
      apply Host.eventually_label .rv32im hkLbl
      let fb := fnFrameBytes f
      let numSlots := fnNumSlots f
      let tmpBase := fnVarSlots f
      let calleeBudget := bound - fb
      let pad := fb - 4 * (numSlots + 1)
      have hfb_ge : 4 * (numSlots + 1) ≤ fb := by
        have := fnFrameBytes_ge f; omega
      have hfb_eq : 4 * (numSlots + 1) + pad = fb := by omega
      have hbound_eq : fb + calleeBudget = bound := by omega
      have hbound_fit : bound ≤ 2 ^ 32 :=
        Nat.le_of_lt (Nat.lt_of_le_of_lt hbound_sp (s.regs.get .sp).isLt)
      have hcal_fit : calleeBudget ≤ 2 ^ 32 := by omega
      have hfb_le_sp : fb ≤ (s.regs.get .sp).toNat := Nat.le_trans hbound_ge hbound_sp
      obtain ⟨hsp1_eq, hsp1_toNat, hsp1_mod16, hsp1_mod4, hsp1_add⟩ :=
        frame_split_sp_sub hsp16 (fnFrameBytes_mod_16 f) hfb_le_sp
      let sp1 := s.regs.get .sp + BitVec.ofInt 32 (-(fb : Int))
      have hcal_le_sp1 : calleeBudget ≤ sp1.toNat := by
        change calleeBudget ≤ (s.regs.get .sp + BitVec.ofInt 32 (-(fb : Int))).toNat
        rw [hsp1_toNat]; omega
      obtain ⟨slots0, hslen0, hdmem0⟩ :=
        split_frame hsp1_eq hfb_eq hbound_eq hbound_fit hdmem
      apply step1_of_wp_cps hkSubSp
      apply emitAddSpImm_wp .sp .sp (-(fb : Int)) (by decide)
      intro r1 h1 hsp1'
      have hsp1_r1 : r1.get .sp = sp1 := by
        rw [hsp1', RegFile.get_set_same _ (by decide)]
      have hra1 : r1.get .ra = ra := (h1 .ra (by simp)).trans hra
      have hcs1 : ∀ r ∈ calleeSaved, r1.get r = s.regs.get r := fun r hr =>
        h1 r (by simp [sp_not_mem_calleeSaved r hr, t3_not_mem_calleeSaved r hr])
      have hargs1 : Rv32ArgsIn r1 args :=
        rv32ValsInRegs_congr (fun r hr =>
          h1 r (by simp [argRegs_ne_sp r hr, argRegs_ne_t3 r hr])) hargs
      have hdmem1_slots : s.dmem =⋆ SlotMem (r1.get .sp) slots0 ⋆
          (Eq m32 ⋆ (Reserve calleeBudget sp1 ⋆
            Owned pad (sp1 + BitVec.ofNat 32 (4 * (numSlots + 1))) ⋆ R)) := by
        rw [hsp1_r1]; rwa [sep_assoc] at hdmem0
      apply step1_of_wp_cps hkSaveRa
      apply emitStoreSlot_wp .ra numSlots (by decide) (by rw [hsp1_r1]; exact hsp1_mod4)
        hdmem1_slots (by omega)
      intro r2 dmem2 h2 hdmem2
      have hsp2 : r2.get .sp = sp1 := (h2 .sp (by simp)).trans hsp1_r1
      have hcs2 : ∀ r ∈ calleeSaved, r2.get r = s.regs.get r := fun r hr =>
        (h2 r (by simp [t3_not_mem_calleeSaved r hr])).trans (hcs1 r hr)
      have hargs2 : Rv32ArgsIn r2 args :=
        rv32ValsInRegs_congr (fun r hr =>
          h2 r (by simp [argRegs_ne_t3 r hr])) hargs1
      let slots1 := slots0.set numSlots ra
      have hdmem2_slots : dmem2 =⋆ SlotMem (r2.get .sp) slots1 ⋆
          (Eq m32 ⋆ (Reserve calleeBudget sp1 ⋆
            Owned pad (sp1 + BitVec.ofNat 32 (4 * (numSlots + 1))) ⋆ R)) := by
        rw [hsp2]; dsimp only [slots1]; simpa [hsp1_r1, hra1] using hdmem2
      have hkStoreArgs' : WP.IsInfixAt storeArgs Host.prog
          (kEntry + 1 + (emitAddSpImm .sp .sp (-(fb : Int))).length +
            (emitStoreSlot .ra numSlots).length) := by
        simpa [List.length_append, Nat.add_assoc] using hkStoreArgs
      apply step1_of_wp_cps hkStoreArgs'
      apply emitStoreRegsToSlots_wp (s := { s with regs := r2, dmem := dmem2 })
        argRegs 0 hSt argRegs_ne_t3
        (by rw [hsp2]; exact hsp1_mod4) hdmem2_slots hargs2
        (by
          have h1' := fnArgs_le_fnVarSlots f
          have h2' := fnVarSlots_le_fnNumSlots f
          simp [slots1, hslen0]; omega)
      intro r3 dmem3 slots2 h3 hdmem3 hlen2 _ hhi2 htup2
      have hsp3 : r3.get .sp = sp1 := (h3 .sp (by simp)).trans hsp2
      have hcs3 : ∀ r ∈ calleeSaved, r3.get r = s.regs.get r := fun r hr =>
        (h3 r (by simp [t3_not_mem_calleeSaved r hr])).trans (hcs2 r hr)
      have hslen2 : slots2.length = numSlots + 1 := by simpa [slots1, hslen0] using hlen2
      have hra2_slot : ∃ h : numSlots < slots2.length, slots2[numSlots] = ra := by
        have hlt2 : numSlots < slots2.length := by omega
        refine ⟨hlt2, ?_⟩
        have hle_num : 0 + f.as.length ≤ numSlots := by
          have := fnArgs_le_fnVarSlots f; have := fnVarSlots_le_fnNumSlots f; omega
        have hq := hhi2 numSlots hle_num
        have hlt0 : numSlots < slots0.length := by omega
        rw [List.getElem?_eq_getElem hlt2] at hq
        simp only [slots1, List.getElem?_set_self hlt0, Option.some.injEq] at hq
        exact hq
      have hbody3 : BodyStateOk s.regs ra sp1 numSlots
          (Reserve calleeBudget sp1 ⋆ Owned pad (sp1 + BitVec.ofNat 32 (4 * (numSlots + 1))) ⋆ R)
          { s with regs := r3, dmem := dmem3 } slots2 m32 m64 := by
        refine ⟨hsp3, hcs3, hslen2, hra2_slot, hemb, ?_⟩
        rw [hsp2] at hdmem3; rwa [← sep_assoc] at hdmem3
      have hvs3 : SlotEnvRel (pushTup args []) slots2 :=
        slotEnvRel_pushTup ⟨Nat.zero_le _, fun _ h => nomatch h⟩ htup2
      have hls3 : LabelEnvRel (Rv32FnPost Q s.regs ra bound R) s.regs ra sp1 tmpBase numSlots
          (Reserve calleeBudget sp1 ⋆ Owned pad (sp1 + BitVec.ofNat 32 (4 * (numSlots + 1))) ⋆ R)
          (pushTup args []) [] [] :=
        ⟨rfl, fun _ h => nomatch h⟩
      have hlenArgs : (pushTup args []).length = f.as.length := by
        simpa using pushTup_length args []
      have hkCode' : WP.IsInfixAt codeBody Host.prog
          (kEntry + 1 + (emitAddSpImm .sp .sp (-(fb : Int))).length +
            (emitStoreSlot .ra numSlots).length + storeArgs.length) := by
        simpa [List.length_append, Nat.add_assoc] using hkCode
      exact compileTFlat_wp hraMod hsp1_eq hsp1_add hsp1_mod16 hcal_le_sp1 hfb_eq
        hbound_eq hbound_fit hcal_fit hCallees f.body (pushTup args []) [] [] 0
        (by rw [hlenArgs]; exact hBd) hbodyChk (fun _ h => h)
        (by rw [hlenArgs]; exact Nat.le_refl _) (Nat.le_refl _)
        hls3 hbody3 hvs3 hspec _ hkCode'

/-- **Single-Function Soundness (`compileTFlatFn_fnSpec`):**
Store-free specialization of `compileTFlatFn_fnSpec_aligned` against `LeanQbe.T.Func.wp`. -/
theorem compileTFlatFn_fnSpec [Host] {Γ : Env} {allowed : List SigEntry}
    {f : TFlatFn} {codeF : Program} {bound : Nat}
    (hcomp : compileTFlatFn f = some codeF)
    (hchk : checkTFlatFn allowed f = true)
    (hns : noStoresFlat f.body = true)
    (hbound_ge : fnFrameBytes f ≤ bound)
    (hCallees : CallEnvRel Γ allowed (flatCallees f.body) (bound - fnFrameBytes f))
    (hinfix : (.label f.name :: codeF) <:+: Host.prog) :
    Rv32FnSpec f.name (Func.wp Γ (denoteFunc (as := f.as) f.body)) bound := by
  intro args m32 m64 Q s ra R hemb hspec hraMod hargs hra hsp16 hbound_sp hdmem
  exact compileTFlatFn_fnSpec_aligned hcomp hchk hbound_ge hCallees hinfix
    args m32 m64 Q s ra R hemb (func_wpAligned_of_noStores hns hspec)
    hraMod hargs hra hsp16 hbound_sp hdmem

private theorem eq_of_mem_nodup_name :
    ∀ {fns : List TFlatFn}, (fns.map TFlatFn.name).Nodup →
      ∀ {f g : TFlatFn}, f ∈ fns → g ∈ fns → f.name = g.name → f = g
  | [], _, _, _, hf, _, _ => nomatch hf
  | x :: rest, hnd, f, g, hf, hg, hname => by
    simp only [List.map_cons, List.nodup_cons, List.mem_map, not_exists, not_and] at hnd
    rcases List.mem_cons.mp hf with rfl | hf' <;> rcases List.mem_cons.mp hg with rfl | hg'
    · rfl
    · exact absurd hname.symm (hnd.1 g hg')
    · exact absurd hname (hnd.1 f hf')
    · exact eq_of_mem_nodup_name hnd.2 hf' hg' hname

private theorem findFlatFn_name_eq :
    ∀ {fns : List TFlatFn} {g : Sym} {callee : TFlatFn},
      findFlatFn fns g = some callee → callee.name = g
  | [], _, _, h => by cases h
  | x :: rest, g, callee, h => by
    simp only [findFlatFn] at h
    split at h
    · next heq =>
      simp only [Option.some.injEq] at h; subst h; exact beq_iff_eq.mp heq
    · exact findFlatFn_name_eq h

private theorem compileTFlatModule_fnSpec_aux [Host] {Γ : Env} {fns : List TFlatFn}
    (hchkMod : checkTFlatModule fns = true)
    (hModSpec : ∀ f ∈ fns, ∀ xs m Q X,
      Γ f.name f.as f.rs xs m Q X → Func.wpAligned Γ (denoteFunc f.body) xs m Q X)
    (hHostOk : ∀ f ∈ fns, flatCallees f.body ≠ [] → Rv32HostOk) :
    ∀ (seen rest : List TFlatFn) {codeRest : Program},
      fns = seen ++ rest →
      checkTFlatFnsAcyclic (seen.map fun h => (h.name, h.as, h.rs)) rest = true →
      compileTFlatModule rest = some codeRest →
      codeRest <:+: Host.prog →
      (∀ h ∈ seen, Rv32FnSpec h.name (Γ h.name h.as h.rs) (fnStackBound fns h)) →
      ∀ f ∈ fns, Rv32FnSpec f.name (Γ f.name f.as f.rs) (fnStackBound fns f)
  | seen, [], _, hsplit, _, _, _, hSeen => by
    intro f hf
    rw [hsplit, List.append_nil] at hf
    exact hSeen f hf
  | seen, f :: rest, codeRest, hsplit, hacyc, hcomp, hinfix, hSeen => by
    simp only [checkTFlatFnsAcyclic, Bool.and_eq_true] at hacyc
    simp only [compileTFlatModule] at hcomp
    cases hfComp : compileTFlatFn f with
    | none => simp [hfComp] at hcomp
    | some codeF =>
      cases hrComp : compileTFlatModule rest with
      | none => simp [hfComp, hrComp] at hcomp
      | some codeTail =>
        simp only [hfComp, hrComp, Option.some.injEq] at hcomp
        subst hcomp
        have hfMem : f ∈ fns := by rw [hsplit]; simp
        have hnd : (fns.map TFlatFn.name).Nodup := by
          have h := hchkMod
          simp only [checkTFlatModule, Bool.and_eq_true] at h
          exact listNodup_nodup h.1.1
        have hinfixSplit : (.label f.name :: codeF) ++ codeTail <:+: Host.prog := by
          simpa [List.cons_append] using hinfix
        have hinfixF : (.label f.name :: codeF) <:+: Host.prog :=
          List.IsInfix.trans (List.prefix_append _ _).isInfix hinfixSplit
        have hinfixTail : codeTail <:+: Host.prog :=
          List.IsInfix.trans (List.suffix_append _ _).isInfix hinfixSplit
        have hCallees : CallEnvRel Γ (seen.map fun h => (h.name, h.as, h.rs))
            (flatCallees f.body) (fnStackBound fns f - fnFrameBytes f) := by
          intro g as bs hmemAllow hgCalled
          rw [List.mem_map] at hmemAllow
          obtain ⟨h, hhSeen, hsigEq⟩ := hmemAllow
          simp only [Prod.mk.injEq] at hsigEq
          rcases hsigEq with ⟨hnameEq, hasEq, hrsEq⟩
          have hneEmpty : flatCallees f.body ≠ [] := fun he => by
            rw [he] at hgCalled; cases hgCalled
          refine ⟨hHostOk f hfMem hneEmpty, ?_⟩
          obtain ⟨callee, hcalMem, hfind, hboundLe⟩ := fnStackBound_callee_le hchkMod hfMem hgCalled
          have hhFns : h ∈ fns := by rw [hsplit]; exact List.mem_append_left _ hhSeen
          have hcalEq : callee = h :=
            eq_of_mem_nodup_name hnd hcalMem hhFns ((findFlatFn_name_eq hfind).trans hnameEq.symm)
          subst hcalEq
          refine ⟨fnStackBound fns callee, by omega, ?_⟩
          have hspecH := hSeen callee hhSeen
          subst hnameEq; subst hasEq; subst hrsEq
          exact hspecH
        have hfSpecAligned :
            Rv32FnSpec f.name (Func.wpAligned Γ (denoteFunc f.body)) (fnStackBound fns f) :=
          compileTFlatFn_fnSpec_aligned hfComp hacyc.1 (fnFrameBytes_le_fnStackBound fns f)
            hCallees hinfixF
        have hfSpec : Rv32FnSpec f.name (Γ f.name f.as f.rs) (fnStackBound fns f) := by
          intro args m32 m64 Q s ra R hemb hspec hraMod hargs hra hsp16 hbound_sp hdmem
          exact hfSpecAligned args m32 m64 Q s ra R hemb (hModSpec f hfMem args m64 Q _ hspec)
            hraMod hargs hra hsp16 hbound_sp hdmem
        have hacycNext :
            checkTFlatFnsAcyclic ((seen ++ [f]).map fun h => (h.name, h.as, h.rs)) rest = true := by
          simpa [List.map_append] using hacyc.2
        have hSeenNext :
            ∀ h ∈ seen ++ [f], Rv32FnSpec h.name (Γ h.name h.as h.rs) (fnStackBound fns h) := by
          intro h hh
          simp only [List.mem_append, List.mem_singleton] at hh
          rcases hh with hh' | rfl
          · exact hSeen h hh'
          · exact hfSpec
        exact compileTFlatModule_fnSpec_aux hchkMod hModSpec hHostOk (seen ++ [f]) rest
          (by rw [hsplit]; simp [List.append_assoc]) hacycNext hrComp hinfixTail hSeenNext

/-- **Acyclic Module Soundness (`compileTFlatModule_fnSpec_aligned`):**
Induction along callees-first acyclic `fns : List TFlatFn` proving `Rv32FnSpec` for EVERY
function in `fns` (supporting 4-byte-aligned heap stores via `Func.wpAligned`). -/
theorem compileTFlatModule_fnSpec_aligned [Host] {Γ : Env} {fns : List TFlatFn} {prog : Program}
    (hchk : checkTFlatModule fns = true)
    (hcomp : compileTFlatModule fns = some prog)
    (hinfix : prog <:+: Host.prog)
    (hHostOk : Rv32HostOk)
    (hModSpec : ∀ f ∈ fns, ∀ xs m Q X,
      Γ f.name f.as f.rs xs m Q X → Func.wpAligned Γ (denoteFunc f.body) xs m Q X) :
    ∀ f ∈ fns, Rv32FnSpec f.name (Γ f.name f.as f.rs) (fnStackBound fns f) := by
  have hacyc : checkTFlatFnsAcyclic [] fns = true := by
    have h := hchk; simp only [checkTFlatModule, Bool.and_eq_true] at h; exact h.2
  exact compileTFlatModule_fnSpec_aux hchk hModSpec (fun _ _ _ => hHostOk)
    [] fns rfl hacyc hcomp hinfix (fun _ h => nomatch h)

/-- **Acyclic Module Soundness (`compileTFlatModule_fnSpec`):**
Proves `Rv32FnSpec` for EVERY function in a checked acyclic store-free module `fns` against
standard `LeanQbe.T.Func.wp`. -/
theorem compileTFlatModule_fnSpec [Host] {Γ : Env} {fns : List TFlatFn} {prog : Program}
    (hchk : checkTFlatModule fns = true)
    (hns : fns.all (fun f => noStoresFlat f.body) = true)
    (hcomp : compileTFlatModule fns = some prog)
    (hinfix : prog <:+: Host.prog)
    (hHostOk : Rv32HostOk)
    (hModSpec : ∀ f ∈ fns, ∀ xs m Q X,
      Γ f.name f.as f.rs xs m Q X → Func.wp Γ (denoteFunc f.body) xs m Q X) :
    ∀ f ∈ fns, Rv32FnSpec f.name (Γ f.name f.as f.rs) (fnStackBound fns f) := by
  rw [List.all_eq_true] at hns
  exact compileTFlatModule_fnSpec_aligned hchk hcomp hinfix hHostOk
    (fun f hf xs m Q X hg => func_wpAligned_of_noStores (hns f hf) (hModSpec f hf xs m Q X hg))

/-- Call-free module specialization of `compileTFlatModule_fnSpec` (requires no `Rv32HostOk`). -/
theorem compileTFlatModule_fnSpec_of_noCalls [Host] {Γ : Env} {fns : List TFlatFn} {prog : Program}
    (hchk : checkTFlatModule fns = true)
    (hns : fns.all (fun f => noStoresFlat f.body) = true)
    (hnc : fns.all (fun f => (flatCallees f.body).isEmpty) = true)
    (hcomp : compileTFlatModule fns = some prog)
    (hinfix : prog <:+: Host.prog)
    (hModSpec : ∀ f ∈ fns, ∀ xs m Q X,
      Γ f.name f.as f.rs xs m Q X → Func.wp Γ (denoteFunc f.body) xs m Q X) :
    ∀ f ∈ fns, Rv32FnSpec f.name (Γ f.name f.as f.rs) (fnStackBound fns f) := by
  rw [List.all_eq_true] at hns hnc
  have hacyc : checkTFlatFnsAcyclic [] fns = true := by
    have h := hchk; simp only [checkTFlatModule, Bool.and_eq_true] at h; exact h.2
  exact compileTFlatModule_fnSpec_aux hchk
    (fun f hf xs m Q X hg => func_wpAligned_of_noStores (hns f hf) (hModSpec f hf xs m Q X hg))
    (fun f hf hne => absurd (List.isEmpty_iff.mp (hnc f hf)) hne)
    [] fns rfl hacyc hcomp hinfix (fun _ h => nomatch h)

end FunctionAndModuleProof

/-! ## 6. PHOAS Bridge via `Func.renorm_spec` -/

section PhoasBridge

/-- Reify a closed PHOAS `Fn` into its first-order `TFlatFn` representation. -/
@[expose] def reifyFn (fn : Fn) : TFlatFn :=
  { name := fn.name, as := fn.as, rs := fn.rs, body := reifyFunc fn.body }

/-- **Single-Function PHOAS Bridge (`compileTFlatFn_phoas_fnSpec`):**
Lifts a standard PHOAS `Func.wp Γ fn.body` contract through `Func.renorm_spec` to `Rv32FnSpec`
for any reified store-free `TFlatFn` (`reifyFunc fn.body = tf`). -/
theorem compileTFlatFn_phoas_fnSpec [Host] {Γ : Env} {allowed : List SigEntry}
    {fn : Fn} {tf : TFlat fn.rs} {codeF : Program} {bound : Nat}
    (hwf : fn.Wf)
    (hreify : reifyFunc fn.body = tf)
    (hcomp : compileTFlatFn ⟨fn.name, fn.as, fn.rs, tf⟩ = some codeF)
    (hchk : checkTFlatFn allowed ⟨fn.name, fn.as, fn.rs, tf⟩ = true)
    (hns : noStoresFlat tf = true)
    (hbound_ge : fnFrameBytes ⟨fn.name, fn.as, fn.rs, tf⟩ ≤ bound)
    (hCallees : CallEnvRel Γ allowed (flatCallees tf)
      (bound - fnFrameBytes ⟨fn.name, fn.as, fn.rs, tf⟩))
    (hinfix : (.label fn.name :: codeF) <:+: Host.prog) :
    Rv32FnSpec fn.name (Func.wp Γ fn.body) bound := by
  intro args m32 m64 Q s ra R hemb hspec hraMod hargs hra hsp16 hbound_sp hdmem
  have hren : Func.wp Γ (denoteFunc tf) args m64 Q (fun _ _ _ _ => False) := by
    have hr := Func.renorm_spec hwf hspec
    simpa [Func.renorm, hreify] using hr
  exact compileTFlatFn_fnSpec (f := ⟨fn.name, fn.as, fn.rs, tf⟩)
    hcomp hchk hns hbound_ge hCallees hinfix
    args m32 m64 Q s ra R hemb hren hraMod hargs hra hsp16 hbound_sp hdmem

/-- **Module-Level PHOAS Bridge (`compileTFlatModule_phoas_fnSpec`):**
Lifts an acyclic module of verified PHOAS functions `phoasFns : List Fn` through `Func.renorm_spec`
and `compileTFlatModule_fnSpec` to `Rv32FnSpec` for every `fn ∈ phoasFns`. -/
theorem compileTFlatModule_phoas_fnSpec [Host] {Γ : Env}
    {phoasFns : List Fn} {prog : Program}
    (hchk : checkTFlatModule (phoasFns.map reifyFn) = true)
    (hns : (phoasFns.map reifyFn).all (fun f => noStoresFlat f.body) = true)
    (hcomp : compileTFlatModule (phoasFns.map reifyFn) = some prog)
    (hinfix : prog <:+: Host.prog)
    (hHostOk : Rv32HostOk)
    (hwf : ∀ fn ∈ phoasFns, fn.Wf)
    (hModSpec : ∀ fn ∈ phoasFns, ∀ xs m Q X,
      Γ fn.name fn.as fn.rs xs m Q X → Func.wp Γ fn.body xs m Q X) :
    ∀ fn ∈ phoasFns,
      Rv32FnSpec fn.name (Γ fn.name fn.as fn.rs)
        (fnStackBound (phoasFns.map reifyFn) (reifyFn fn)) := by
  have hFlatSpec : ∀ f ∈ phoasFns.map reifyFn, ∀ xs m Q X,
      Γ f.name f.as f.rs xs m Q X → Func.wp Γ (denoteFunc f.body) xs m Q X := by
    intro f hf xs m Q X hg
    rw [List.mem_map] at hf
    obtain ⟨fn, hfnMem, rfl⟩ := hf
    exact Func.renorm_spec (hwf fn hfnMem) (hModSpec fn hfnMem xs m Q X hg)
  have hall := compileTFlatModule_fnSpec hchk hns hcomp hinfix hHostOk hFlatSpec
  intro fn hfnMem
  exact hall (reifyFn fn) (List.mem_map.mpr ⟨fn, hfnMem, rfl⟩)

end PhoasBridge

/-! ## 7. Axiom Hygiene Verification (`<= std3`) -/

/-- info: 'LeanQbe.T.Rv32.compileTFlat_wp' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms compileTFlat_wp

/-- info: 'LeanQbe.T.Rv32.compileTFlatFn_fnSpec' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms compileTFlatFn_fnSpec

/-- info: 'LeanQbe.T.Rv32.compileTFlatModule_fnSpec_aligned' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms compileTFlatModule_fnSpec_aligned

/-- info: 'LeanQbe.T.Rv32.compileTFlatModule_fnSpec' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms compileTFlatModule_fnSpec

/-- info: 'LeanQbe.T.Rv32.compileTFlatModule_phoas_fnSpec' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms compileTFlatModule_phoas_fnSpec

end LeanQbe.T.Rv32
