/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Rv32.CtIselProof
public import LeanQbe.T.Rv32.CompileProof

/-!
# RV32IM Constant-Time Compiler Soundness — Directive Level (`LeanQbe.T.Rv32.CtCompileBase`)

Proves directive-level constant-time soundness (`Kraken.RISCV.CT.stepCT .rv32im .zkt`) with
deterministic public leakage simulation (`PubSteps` / `PubRun`) for the slot-backed
`TFlat` → `Kraken.RISCV.Program` RV32IM compiler (`LeanQbe.T.Rv32.Compile`):

1. **Calling-Convention & Body CT Invariants (`FnExitPubOk`, `BodyPubOk`, `Rv32FnPostCT`,
   `Rv32FnSpecCT`, `LabelEnvRelCT`, `CallEnvRelCT`)**: threads `PubState` and `PubSteps` from
   function entry `(src₀, ps₀, tgt₀)` through arbitrary loops, branches, heap accesses, variable-
   latency ops, and internal `JAL`/`JALR` function calls.
2. **Body Compiler CT Soundness (`compileTFlat_ct`, `compileTBlocks_ct`)**: mutual structural
   induction over `TFlat` and `TBlocks` against `wpGen (ctAlignedObs .portable)`.
3. **Single-Function & Acyclic Module CT Soundness (`compileTFlatFn_ctSpec_aligned`,
   `compileTFlatFn_ctSpec`, `compileTFlatModule_ctSpec_aligned`, `compileTFlatModule_ctSpec`)**:
   lifts source `Func.wpCt .portable` / `Func.wpGen (ctAlignedObs .portable)` contracts across
   complete multi-function RV32IM modules.
-/

set_option autoImplicit false

@[expose] public section

namespace LeanQbe.T.Rv32

open Kraken.RISCV
open Kraken.RISCV.CT
open Kraken.RISCV.Stack
open Std
open Std.ExtHashMap

/-! ## 1. Label Stepping & Calling-Convention CT Contracts -/

/-- Step both `stepCT` and `PubSteps` silently across `.label lbl` at index `k`. -/
theorem stepCT_label_with_pub [Host] {k : Nat} {lbl : Label} {post : MachineStateCT 32 → Prop}
    {s : MachineData 32} {ps : PubState} {tr : Kraken.RISCV.CT.LeakTrace 32}
    (hk : Host.prog[k]? = some (.label lbl))
    (hpsK : ps.k = k) (hag : PubStateAgrees ps s)
    (hnext :
      PubSteps ps [] [] { ps with k := k + 1 } →
      PubStateAgrees { ps with k := k + 1 } s →
      Eventually (stepCT .rv32im .zkt Host.exe) post ⟨⟨s, Host.addrOf (k + 1)⟩, tr⟩) :
    Eventually (stepCT .rv32im .zkt Host.exe) post ⟨⟨s, Host.addrOf k⟩, tr⟩ := by
  have hpub : pubStepSilent ps = some ({ ps with k := k + 1 }, []) := by
    rcases ps with ⟨_, _, _, _, _, _, _, _⟩
    obtain ⟨hh, _, _, _⟩ := hag
    dsimp only at hh hpsK ⊢
    subst hh; subst hpsK
    unfold pubStepSilent
    dsimp only [Bool.false_eq_true, ↓reduceIte]
    rw [hk]; rfl
  apply stepCT_label hk
  exact hnext (PubSteps.singleSilent hag.1 hpub) ⟨hag.1, hag.2.1, hag.2.2.1, hag.2.2.2⟩

/-- Public abstract state invariant inside a compiled function body with frame pointer `sp1`,
saved return address `ra`, outer saved-RA stack `raStack₀`, and outer return-index stack
`retIdxStack₀`. -/
def BodyPubOk (sp1 ra : BitVec 32) (raStack₀ : List (BitVec 32)) (retIdxStack₀ : List Nat)
    (ps : PubState) (s : MachineData 32) : Prop :=
  PubStateAgrees ps s ∧
  ps.sp = sp1 ∧
  ps.raStack = ra :: raStack₀ ∧
  ps.retIdxStack = retIdxStack₀

/-- Relationship between entry `ps₀` and post-`JALR` `ps'` upon function return:
halts when `ps₀.retIdxStack = []` (top-level call) and pops `kRet` while preserving
`PubStateAgrees` and outer stack metadata when returning to an internal caller. -/
def FnExitPubOk (ps₀ : PubState) (ra : BitVec 32) (ps' : PubState) (dRet : MachineData 32) : Prop :=
  match ps₀.retIdxStack with
  | [] => ps'.halted = true
  | kRet :: rest =>
    PubStateAgrees ps' dRet ∧
    ps'.k = kRet ∧
    ps'.sp = ps₀.sp ∧
    ps'.raReg = ra ∧
    ps'.raStack = ps₀.raStack ∧
    ps'.retIdxStack = rest

/-- Function-return machine + leakage postcondition for a constant-time RV32IM call returning to
`ra` from entry trace origin `(src₀, ps₀, tgt₀)`. -/
def Rv32FnPostCT [Host] {rs : List Ty} (Q : PostG LeanQbe.T.CT.LeakTrace rs)
    (initRegs : RegFile 32) (ra : BitVec 32) (bound : Nat) (R : Mem 32 → Prop)
    (src₀ : LeanQbe.T.CT.LeakTrace) (ps₀ : PubState) (tgt₀ : Kraken.RISCV.CT.LeakTrace 32)
    (st : MachineStateCT 32) : Prop :=
  st.ms.pc = Int64.ofBitVec (ra.zeroExtend 64) ∧
  ∃ rets m32' m64' srcΔ tgtΔ ps',
    MemEmb m32' m64' ∧
    Q rets m64' (src₀ ++ srcΔ) ∧
    Rv32RetsIn st.ms.data.regs rets ∧
    Rv32Restored initRegs st.ms.data.regs ∧
    (st.ms.data.dmem =⋆ Eq m32' ⋆ Reserve bound (initRegs.get .sp) ⋆ R) ∧
    PubSteps ps₀ srcΔ tgtΔ ps' ∧
    FnExitPubOk ps₀ ra ps' st.ms.data ∧
    st.leak = tgt₀ ++ tgtΔ

/-- Directive-level RV32IM constant-time calling-convention contract over `[Host]` for symbol `sym`
implementing `spec : SpecG LeanQbe.T.CT.LeakTrace as rs` within stack bound `bound`. -/
def Rv32FnSpecCT [Host] {as rs : List Ty} (sym : Sym)
    (spec : SpecG LeanQbe.T.CT.LeakTrace as rs) (bound : Nat) : Prop :=
  ∀ (args : Tup Val as) (m32 : Mem 32) (m64 : Mem 64)
    (Q : PostG LeanQbe.T.CT.LeakTrace rs)
    (s : MachineData 32) (ra : BitVec 32) (R : Mem 32 → Prop)
    (src₀ : LeanQbe.T.CT.LeakTrace) (ps₀ : PubState)
    (tgt₀ : Kraken.RISCV.CT.LeakTrace 32) (kEntry : Nat),
    Host.prog[kEntry]? = some (.label sym) →
    ps₀.k = kEntry →
    PubStateAgrees ps₀ s →
    MemEmb m32 m64 →
    spec args m64 src₀ Q (fun _ _ _ _ _ => False) →
    ra.toNat % 4 = 0 →
    Rv32ArgsIn s.regs args →
    s.regs.get .ra = ra →
    (s.regs.get .sp).toNat % 16 = 0 →
    bound ≤ (s.regs.get .sp).toNat →
    (s.dmem =⋆ Eq m32 ⋆ Reserve bound (s.regs.get .sp) ⋆ R) →
    Eventually (stepCT .rv32im .zkt Host.exe)
      (Rv32FnPostCT Q s.regs ra bound R src₀ ps₀ tgt₀)
      ⟨⟨s, Kraken.label! sym⟩, tgt₀⟩

/-- Relational invariant between `TFlat`'s CT continuation environment `ls` and the compiler's
block label stack `lblStack : List (Label × Nat)` relative to fixed function-entry trace origin
`(src₀, ps₀, tgt₀)`. -/
def LabelEnvRelCT [Host] (finalPost : MachineStateCT 32 → Prop)
    (initRegs : RegFile 32) (ra sp1 : BitVec 32)
    (tmpBase numSlots : Nat) (R_body : Mem 32 → Prop)
    (src₀ : LeanQbe.T.CT.LeakTrace) (ps₀ : PubState) (tgt₀ : Kraken.RISCV.CT.LeakTrace 32)
    (vs : List ((t : Ty) × Val t))
    (ls : List ((ts : List Ty) × ContG LeanQbe.T.CT.LeakTrace ts))
    (lblStack : List (Label × Nat)) : Prop :=
  ∃ hlen : ls.length = lblStack.length,
    ∀ idx (hidx : idx < ls.length),
      let entry := lblStack[idx]'(by omega)
      let ts := ls[idx].1
      let J := ls[idx].2
      entry.2 ≤ vs.length ∧
      entry.2 + ts.length ≤ tmpBase ∧
      (∃ (kLbl : Nat), Host.prog[kLbl]? = some (.label entry.1)) ∧
      ∀ xs m64 srcCur, J xs m64 srcCur →
        ∀ s slots m32 ps srcPref tgtPref (kLbl : Nat),
          srcCur = src₀ ++ srcPref →
          Host.prog[kLbl]? = some (.label entry.1) →
          ps.k = kLbl →
          PubSteps ps₀ srcPref tgtPref ps →
          BodyPubOk sp1 ra ps₀.raStack ps₀.retIdxStack ps s →
          BodyStateOk initRegs ra sp1 numSlots R_body s slots m32 m64 →
          SlotPrefixHolds vs slots entry.2 →
          TupSlotsHold slots entry.2 xs →
          Eventually (stepCT .rv32im .zkt Host.exe) finalPost
            ⟨⟨s, Kraken.label! entry.1⟩, tgt₀ ++ tgtPref⟩

/-- Callee environment invariant for constant-time internal RV32IM calls. -/
def CallEnvRelCT [Host] (Γ : WpEnvG LeanQbe.T.CT.LeakTrace) (allowed : List SigEntry)
    (called : List Sym) (calleeBudget : Nat) : Prop :=
  ∀ g as bs, (g, as, bs) ∈ allowed → g ∈ called →
    Rv32HostOk ∧
    (∃ (kCallee : Nat), Host.prog[kCallee]? = some (.label g)) ∧
    ∃ calleeBound, calleeBound ≤ calleeBudget ∧
      Rv32FnSpecCT g (Γ.call g as bs) calleeBound

theorem labelEnvRelCT_cons_var [Host] {finalPost : MachineStateCT 32 → Prop}
    {initRegs : RegFile 32} {ra sp1 : BitVec 32}
    {tmpBase numSlots : Nat} {R_body : Mem 32 → Prop}
    {src₀ : LeanQbe.T.CT.LeakTrace} {ps₀ : PubState} {tgt₀ : Kraken.RISCV.CT.LeakTrace 32}
    {vs : List ((t : Ty) × Val t)}
    {ls : List ((ts : List Ty) × ContG LeanQbe.T.CT.LeakTrace ts)}
    {lblStack : List (Label × Nat)}
    (h : LabelEnvRelCT finalPost initRegs ra sp1 tmpBase numSlots R_body src₀ ps₀ tgt₀
      vs ls lblStack)
    {t : Ty} (v : Val t) :
    LabelEnvRelCT finalPost initRegs ra sp1 tmpBase numSlots R_body src₀ ps₀ tgt₀
      (⟨t, v⟩ :: vs) ls lblStack := by
  obtain ⟨hlen, hget⟩ := h
  refine ⟨hlen, fun idx hidx => ?_⟩
  obtain ⟨hle, htmp, hexLbl, hcont⟩ := hget idx hidx
  refine ⟨by simp; omega, htmp, hexLbl,
    fun xs m64 srcCur hJ s slots m32 ps srcPref tgtPref kLbl
      hsrc hkLbl hpsK hsteps hpubOk hbody hpref htup => ?_⟩
  exact hcont xs m64 srcCur hJ s slots m32 ps srcPref tgtPref kLbl
    hsrc hkLbl hpsK hsteps hpubOk hbody ((slotPrefixHolds_cons hle).mp hpref) htup

theorem labelEnvRelCT_pushTup [Host] {finalPost : MachineStateCT 32 → Prop}
    {initRegs : RegFile 32} {ra sp1 : BitVec 32}
    {tmpBase numSlots : Nat} {R_body : Mem 32 → Prop}
    {src₀ : LeanQbe.T.CT.LeakTrace} {ps₀ : PubState} {tgt₀ : Kraken.RISCV.CT.LeakTrace 32}
    {vs : List ((t : Ty) × Val t)}
    {ls : List ((ts : List Ty) × ContG LeanQbe.T.CT.LeakTrace ts)}
    {lblStack : List (Label × Nat)}
    (h : LabelEnvRelCT finalPost initRegs ra sp1 tmpBase numSlots R_body src₀ ps₀ tgt₀
      vs ls lblStack) :
    ∀ {ts : List Ty} (xs : Tup Val ts),
      LabelEnvRelCT finalPost initRegs ra sp1 tmpBase numSlots R_body src₀ ps₀ tgt₀
        (pushTup xs vs) ls lblStack
  | [], () => h
  | _ :: _, (v, xs) => labelEnvRelCT_pushTup (labelEnvRelCT_cons_var h v) xs

/-- Concrete CT machine continuations chosen for a `.group` block list `entries`. -/
def mkGroupContsCT [Host] (finalPost : MachineStateCT 32 → Prop)
    (initRegs : RegFile 32) (ra sp1 : BitVec 32)
    (numSlots : Nat) (R_body : Mem 32 → Prop)
    (src₀ : LeanQbe.T.CT.LeakTrace) (ps₀ : PubState) (tgt₀ : Kraken.RISCV.CT.LeakTrace 32)
    (vs : List ((t : Ty) × Val t)) :
    (sig : List (List Ty)) → List (Label × Nat) → Tup (ContG LeanQbe.T.CT.LeakTrace) sig
  | [], _ => ()
  | _ :: sig, (lbl, _) :: rest =>
    (fun xs m64 srcCur =>
      ∀ s slots m32 ps srcPref tgtPref (kLbl : Nat),
        srcCur = src₀ ++ srcPref →
        Host.prog[kLbl]? = some (.label lbl) →
        ps.k = kLbl →
        PubSteps ps₀ srcPref tgtPref ps →
        BodyPubOk sp1 ra ps₀.raStack ps₀.retIdxStack ps s →
        BodyStateOk initRegs ra sp1 numSlots R_body s slots m32 m64 →
        SlotPrefixHolds vs slots vs.length →
        TupSlotsHold slots vs.length xs →
        Eventually (stepCT .rv32im .zkt Host.exe) finalPost
          ⟨⟨s, Kraken.label! lbl⟩, tgt₀ ++ tgtPref⟩,
     mkGroupContsCT finalPost initRegs ra sp1 numSlots R_body src₀ ps₀ tgt₀ vs sig rest)
  | _ :: sig, [] =>
    (fun _ _ _ => False,
     mkGroupContsCT finalPost initRegs ra sp1 numSlots R_body src₀ ps₀ tgt₀ vs sig [])

private theorem allocBlockLabels_props_ct (fnName : Sym) (dstBase : Nat) :
    ∀ (nextLbl n : Nat),
      (allocBlockLabels fnName dstBase nextLbl n).length = n ∧
      ∀ e ∈ allocBlockLabels fnName dstBase nextLbl n, e.2 = dstBase
  | _, 0 => ⟨rfl, fun _ h => nomatch h⟩
  | nextLbl, n + 1 => by
    obtain ⟨hlen, hall⟩ := allocBlockLabels_props_ct fnName dstBase (nextLbl + 1) n
    refine ⟨by simp [allocBlockLabels, hlen], fun e he => ?_⟩
    simp only [allocBlockLabels, List.mem_cons] at he
    rcases he with rfl | hrest
    · rfl
    · exact hall e hrest

private theorem maxSlotsBlocks_mem_le_ct {rs : List Ty} :
    ∀ {sig : List (List Ty)} (bs : TBlocks rs sig) (nv : Nat),
      ∀ ts ∈ sig, nv + ts.length ≤ maxSlotsBlocks bs nv
  | [], .nil, _, _, h => nomatch h
  | _ :: _, .cons b bs, nv, ts, h => by
    simp only [maxSlotsBlocks]
    rcases List.mem_cons.mp h with rfl | hrest
    · exact Nat.le_trans (le_maxSlotsFlat b (nv + ts.length)) (Nat.le_max_left _ _)
    · exact Nat.le_trans (maxSlotsBlocks_mem_le_ct bs nv ts hrest) (Nat.le_max_right _ _)

private theorem compileTBlocks_labels_in_host [Host]
    {fnName : Sym} {tmpBase numSlots fb : Nat} {rs : List Ty} :
    ∀ {sig : List (List Ty)} (bs : TBlocks rs sig) (nv : Nat)
      (lblStack entries : List (Label × Nat)) (nextLbl : Nat)
      {cB : Program} {nl' : Nat} (k1 : Nat),
      compileTBlocks fnName tmpBase numSlots fb bs nv lblStack entries nextLbl = some (cB, nl') →
      WP.IsInfixAt cB Host.prog k1 →
      ∀ e ∈ entries, ∃ (kLbl : Nat), Host.prog[kLbl]? = some (.label e.1)
  | [], .nil, _, _, [], _, _, _, _, _, _, _, he => nomatch he
  | [], .nil, _, _, _ :: _, _, _, _, _, hcomp, _, _, _ => by cases hcomp
  | _ :: _, .cons _ _, _, _, [], _, _, _, _, hcomp, _, _, _ => by cases hcomp
  | ts :: _, .cons b bs, nv, lblStack, (lbl, db) :: rest, nextLbl, cB, nl', k1, hcomp, hk1,
      e, he => by
    simp only [compileTBlocks] at hcomp
    cases hB : compileTFlat fnName tmpBase numSlots fb b (nv + ts.length) lblStack nextLbl with
    | none => simp [hB] at hcomp
    | some resB =>
      rcases resB with ⟨codeB, nl1⟩
      simp only [hB] at hcomp
      cases hBs : compileTBlocks fnName tmpBase numSlots fb bs nv lblStack rest nl1 with
      | none => simp [hBs] at hcomp
      | some resBs =>
        rcases resBs with ⟨codeBs, nl2⟩
        simp only [hBs, Option.some.injEq, Prod.mk.injEq] at hcomp
        rcases hcomp with ⟨rfl, rfl⟩
        obtain ⟨hkLbl, hkRest⟩ := hk1.cons
        obtain ⟨_, hkBs⟩ := WP.IsInfixAt.append hkRest
        rcases List.mem_cons.mp he with rfl | hmem
        · exact ⟨k1, hkLbl⟩
        · exact compileTBlocks_labels_in_host bs nv lblStack rest nl1 (k1 + 1 + codeB.length)
            hBs hkBs e hmem

private theorem labelEnvRelCT_cons_group [Host] {finalPost : MachineStateCT 32 → Prop}
    {initRegs : RegFile 32} {ra sp1 : BitVec 32}
    {tmpBase numSlots : Nat} {R_body : Mem 32 → Prop}
    {src₀ : LeanQbe.T.CT.LeakTrace} {ps₀ : PubState} {tgt₀ : Kraken.RISCV.CT.LeakTrace 32}
    {vs : List ((t : Ty) × Val t)}
    {ls : List ((ts : List Ty) × ContG LeanQbe.T.CT.LeakTrace ts)}
    {lblStack : List (Label × Nat)}
    (hls : LabelEnvRelCT finalPost initRegs ra sp1 tmpBase numSlots R_body src₀ ps₀ tgt₀
      vs ls lblStack)
    (lbl : Label) (ts : List Ty) (htmp : vs.length + ts.length ≤ tmpBase)
    (hexLbl : ∃ (kLbl : Nat), Host.prog[kLbl]? = some (.label lbl)) :
    LabelEnvRelCT finalPost initRegs ra sp1 tmpBase numSlots R_body src₀ ps₀ tgt₀ vs
      (⟨ts, fun xs m64 srcCur =>
        ∀ s slots m32 ps srcPref tgtPref (kLbl : Nat),
          srcCur = src₀ ++ srcPref →
          Host.prog[kLbl]? = some (.label lbl) →
          ps.k = kLbl →
          PubSteps ps₀ srcPref tgtPref ps →
          BodyPubOk sp1 ra ps₀.raStack ps₀.retIdxStack ps s →
          BodyStateOk initRegs ra sp1 numSlots R_body s slots m32 m64 →
          SlotPrefixHolds vs slots vs.length →
          TupSlotsHold slots vs.length xs →
          Eventually (stepCT .rv32im .zkt Host.exe) finalPost
            ⟨⟨s, Kraken.label! lbl⟩, tgt₀ ++ tgtPref⟩⟩ :: ls)
      ((lbl, vs.length) :: lblStack) := by
  obtain ⟨hlen, hget⟩ := hls
  refine ⟨by simp [hlen], fun idx hidx => ?_⟩
  cases idx with
  | zero =>
    exact ⟨Nat.le_refl _, htmp, hexLbl,
      fun xs m64 srcCur hJ s slots m32 ps srcPref tgtPref kLbl
        hsrc hkLbl hpsK hsteps hpubOk hbody hpref htup =>
        hJ s slots m32 ps srcPref tgtPref kLbl hsrc hkLbl hpsK hsteps hpubOk hbody hpref htup⟩
  | succ i =>
    exact hget i (by simp at hidx; omega)

private theorem labelEnvRelCT_pushGroup [Host] {finalPost : MachineStateCT 32 → Prop}
    {initRegs : RegFile 32} {ra sp1 : BitVec 32}
    {tmpBase numSlots : Nat} {R_body : Mem 32 → Prop}
    {src₀ : LeanQbe.T.CT.LeakTrace} {ps₀ : PubState} {tgt₀ : Kraken.RISCV.CT.LeakTrace 32}
    {vs : List ((t : Ty) × Val t)} :
    ∀ {sig : List (List Ty)} {entries : List (Label × Nat)}
      {ls : List ((ts : List Ty) × ContG LeanQbe.T.CT.LeakTrace ts)}
      {lblStack : List (Label × Nat)},
      LabelEnvRelCT finalPost initRegs ra sp1 tmpBase numSlots R_body src₀ ps₀ tgt₀
        vs ls lblStack →
      entries.length = sig.length →
      (∀ e ∈ entries, e.2 = vs.length) →
      (∀ e ∈ entries, ∃ (kLbl : Nat), Host.prog[kLbl]? = some (.label e.1)) →
      (∀ ts ∈ sig, vs.length + ts.length ≤ tmpBase) →
      LabelEnvRelCT finalPost initRegs ra sp1 tmpBase numSlots R_body src₀ ps₀ tgt₀ vs
        (pushTup (mkGroupContsCT finalPost initRegs ra sp1 numSlots R_body src₀ ps₀ tgt₀
          vs sig entries) ls)
        (pushTypes entries lblStack)
  | [], [], _, _, hls, _, _, _, _ => hls
  | [], _ :: _, _, _, _, hlen, _, _, _ => by simp at hlen
  | _ :: _, [], _, _, _, hlen, _, _, _ => by simp at hlen
  | ts :: sig, (lbl, db) :: rest, ls, lblStack, hls, hlen, hdb, hexLbl, htmp => by
    have hdb0 : db = vs.length := hdb (lbl, db) List.mem_cons_self
    subst hdb0
    simp only [mkGroupContsCT, pushTup, pushTypes]
    exact labelEnvRelCT_pushGroup
      (labelEnvRelCT_cons_group hls lbl ts (htmp ts List.mem_cons_self)
        (hexLbl (lbl, vs.length) List.mem_cons_self))
      (by simp at hlen; omega)
      (fun e he => hdb e (List.mem_cons_of_mem _ he))
      (fun e he => hexLbl e (List.mem_cons_of_mem _ he))
      (fun ts' hts' => htmp ts' (List.mem_cons_of_mem _ hts'))

private theorem labelEnvRelCT_lookup [Host] {finalPost : MachineStateCT 32 → Prop}
    {initRegs : RegFile 32} {ra sp1 : BitVec 32}
    {tmpBase numSlots : Nat} {R_body : Mem 32 → Prop}
    {src₀ : LeanQbe.T.CT.LeakTrace} {ps₀ : PubState} {tgt₀ : Kraken.RISCV.CT.LeakTrace 32}
    {vs : List ((t : Ty) × Val t)}
    {ls : List ((ts : List Ty) × ContG LeanQbe.T.CT.LeakTrace ts)}
    {lblStack : List (Label × Nat)} {ts : List Ty} {j : Nat}
    {J : ContG LeanQbe.T.CT.LeakTrace ts}
    {lbl : Label} {dstBase : Nat}
    (hls : LabelEnvRelCT finalPost initRegs ra sp1 tmpBase numSlots R_body src₀ ps₀ tgt₀
      vs ls lblStack)
    (hll : lookupL ls ts j = some J)
    (hlg : listGet? lblStack j = some (lbl, dstBase)) :
    dstBase ≤ vs.length ∧
    dstBase + ts.length ≤ tmpBase ∧
    (∃ (kLbl : Nat), Host.prog[kLbl]? = some (.label lbl)) ∧
    ∀ xs m64 srcCur, J xs m64 srcCur →
      ∀ s slots m32 ps srcPref tgtPref (kLbl : Nat),
        srcCur = src₀ ++ srcPref →
        Host.prog[kLbl]? = some (.label lbl) →
        ps.k = kLbl →
        PubSteps ps₀ srcPref tgtPref ps →
        BodyPubOk sp1 ra ps₀.raStack ps₀.retIdxStack ps s →
        BodyStateOk initRegs ra sp1 numSlots R_body s slots m32 m64 →
        SlotPrefixHolds vs slots dstBase →
        TupSlotsHold slots dstBase xs →
        Eventually (stepCT .rv32im .zkt Host.exe) finalPost
          ⟨⟨s, Kraken.label! lbl⟩, tgt₀ ++ tgtPref⟩ := by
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
    generalize ls[j] = p at hentry hls_eq
    subst hls_eq
    exact hentry

private theorem isAligned_W32_setWidth32_of_mod4_ct {a : BitVec 64} (h : a.toNat % 4 = 0) :
    isAligned .W32 (a.setWidth 32) = true := by
  rw [isAligned_W32_iff, BitVec.toNat_setWidth]
  have hdvd : 4 ∣ 2 ^ 32 := ⟨2 ^ 30, by decide⟩
  rw [Nat.mod_mod_of_dvd _ hdvd]
  exact h

/-! ## 2. Per-Construct Body CT Soundness Helpers -/

section BodyCompilerCTProof

private theorem compileTFlat_let_ct [Host]
    {Γ : WpEnvG LeanQbe.T.CT.LeakTrace} {allowed : List SigEntry} {fnName : Sym}
    {tmpBase numSlots fb : Nat} {rs ts : List Ty} {Q : PostG LeanQbe.T.CT.LeakTrace rs}
    {finalPost : MachineStateCT 32 → Prop}
    {initRegs : RegFile 32} {ra sp1 : BitVec 32} {R_body : Mem 32 → Prop}
    {src₀ srcPref : LeanQbe.T.CT.LeakTrace} {ps₀ ps : PubState}
    {tgt₀ tgtPref : Kraken.RISCV.CT.LeakTrace 32}
    {op : Op K ts} {k : TFlat rs}
    {vs : List ((t : Ty) × Val t)}
    {ls : List ((ts : List Ty) × ContG LeanQbe.T.CT.LeakTrace ts)}
    {lblStack : List (Label × Nat)} {nextLbl : Nat} {prog : Program} {nextLbl' : Nat}
    {s : MachineData 32} {slots : List (BitVec 32)} {m32 : Mem 32} {m64 : Mem 64} {k0 : Nat}
    (hsp1_mod16 : sp1.toNat % 16 = 0)
    (hcomp : compileTFlat fnName tmpBase numSlots fb (.let_ op k) vs.length lblStack nextLbl =
      some (prog, nextLbl'))
    (hchk : checkTFlat allowed (.let_ op k) = true)
    (hmaxS : maxSlotsFlat (.let_ op k) vs.length ≤ tmpBase)
    (hmaxJ : tmpBase + maxJumpArityFlat (.let_ op k) ≤ numSlots)
    (hls : LabelEnvRelCT finalPost initRegs ra sp1 tmpBase numSlots R_body src₀ ps₀ tgt₀
      vs ls lblStack)
    (hpsK : ps.k = k0)
    (hsteps : PubSteps ps₀ srcPref tgtPref ps)
    (hpubOk : BodyPubOk sp1 ra ps₀.raStack ps₀.retIdxStack ps s)
    (hbody : BodyStateOk initRegs ra sp1 numSlots R_body s slots m32 m64)
    (hvs : SlotEnvRel vs slots)
    (hwp : wpGen (ctAlignedObs .portable) Γ Q (fun _ _ _ _ _ => False)
      (denote Val (ContG LeanQbe.T.CT.LeakTrace) (.let_ op k) vs ls) m64 (src₀ ++ srcPref))
    (hk0 : WP.IsInfixAt prog Host.prog k0)
    (hK : ∀ {rTy : Ty} {cK : Program} {nl' : Nat}
        {s' : MachineData 32} {slots' : List (BitVec 32)}
        {ps' : PubState} {srcPref' : LeanQbe.T.CT.LeakTrace}
        {tgtPref' : Kraken.RISCV.CT.LeakTrace 32} (v : Val rTy),
      compileTFlat fnName tmpBase numSlots fb k (vs.length + 1) lblStack nextLbl =
        some (cK, nl') →
      checkTFlat allowed k = true →
      maxSlotsFlat k (vs.length + 1) ≤ tmpBase →
      LabelEnvRelCT finalPost initRegs ra sp1 tmpBase numSlots R_body src₀ ps₀ tgt₀
        (⟨rTy, v⟩ :: vs) ls lblStack →
      BodyPubOk sp1 ra ps₀.raStack ps₀.retIdxStack ps' s' →
      BodyStateOk initRegs ra sp1 numSlots R_body s' slots' m32 m64 →
      SlotEnvRel (⟨rTy, v⟩ :: vs) slots' →
      PubSteps ps₀ srcPref' tgtPref' ps' →
      wpGen (ctAlignedObs .portable) Γ Q (fun _ _ _ _ _ => False)
        (denote Val (ContG LeanQbe.T.CT.LeakTrace) k (⟨rTy, v⟩ :: vs) ls) m64
        (src₀ ++ srcPref') →
      ∀ k1, ps'.k = k1 → WP.IsInfixAt cK Host.prog k1 →
        Eventually (stepCT .rv32im .zkt Host.exe) finalPost
          ⟨⟨s', Host.addrOf k1⟩, tgt₀ ++ tgtPref'⟩) :
    Eventually (stepCT .rv32im .zkt Host.exe) finalPost
      ⟨⟨s, Host.addrOf k0⟩, tgt₀ ++ tgtPref⟩ := by
  simp only [checkTFlat, Bool.and_eq_true, beq_iff_eq] at hchk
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
        dsimp only [wpGen, ctAlignedObs, ObsSem.ctDefault, Op.wp] at hwp
        simp only [compileTFlat, List.length_singleton, rangeFrom] at hcomp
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
            have hnv_lt_slots : vs.length < slots.length := by omega
            have hdmem_slots : s.dmem =⋆ SlotMem (s.regs.get .sp) slots ⋆ (Eq m32 ⋆ R_body) := by
              rw [hspEq]; rwa [sep_assoc] at hdmem
            have hargs := argsHolds_of_denoteArgs hvs hda
            have hevOp := emitOp_ct op.code op.args [vs.length] (slotOfDepth vs.length) hop
              (tr := tgt₀ ++ tgtPref)
              (Q := fun s' => ∃ v slots',
                BodyStateOk initRegs ra sp1 numSlots R_body s' slots' m32 m64 ∧
                SlotEnvRel (⟨rTy, v⟩ :: vs) slots' ∧
                wpGen (ctAlignedObs .portable) Γ Q (fun _ _ _ _ _ => False)
                  (denote Val (ContG LeanQbe.T.CT.LeakTrace) k (⟨rTy, v⟩ :: vs) ls) m64
                  ((src₀ ++ srcPref) ++ op.code.leakEvents .portable (vals args')))
              (by rw [hspEq]; exact mod4_of_mod16 hsp1_mod16)
              hdmem_slots hargs
              (fun d hd => by simp at hd; subst hd; exact hnv_lt_slots)
              (OpCode.wp_mono op.code (vals args') (fun res hres => by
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
                exact ⟨v, slots.set vs.length w, hbody', hvs', hres⟩) hwp)
              hkOp hpsK hpubOk.1
            refine eventually_trans _ _ _ _ hevOp ?_
            rintro ⟨⟨s', pc'⟩, lk'⟩
              ⟨hpc', ⟨v, slots', hbody', hvs', hres⟩, ps', Δ, hag', hk', hsp', _, hras', hret',
                hsteps', hleak'⟩
            dsimp only at hpc' hbody' hvs' hag' hleak' ⊢
            subst hpc'; subst hleak'
            rw [List.append_assoc] at hres ⊢
            exact hK v hk hkchk hmaxSK (labelEnvRelCT_cons_var hls v)
              ⟨hag', hsp'.trans hpubOk.2.1, hras'.trans hpubOk.2.2.1, hret'.trans hpubOk.2.2.2⟩
              hbody' hvs' (hsteps.trans hsteps') hres (k0 + cOp.length) hk' hkK

private theorem compileTFlat_load_ct [Host]
    {Γ : WpEnvG LeanQbe.T.CT.LeakTrace} {allowed : List SigEntry} {fnName : Sym}
    {tmpBase numSlots fb : Nat} {rs : List Ty} {Q : PostG LeanQbe.T.CT.LeakTrace rs}
    {finalPost : MachineStateCT 32 → Prop}
    {initRegs : RegFile 32} {ra sp1 : BitVec 32} {R_body : Mem 32 → Prop}
    {src₀ srcPref : LeanQbe.T.CT.LeakTrace} {ps₀ ps : PubState}
    {tgt₀ tgtPref : Kraken.RISCV.CT.LeakTrace 32}
    {t : Ty} {a : Arg K (.bits 64)} {k : TFlat rs}
    {vs : List ((t : Ty) × Val t)}
    {ls : List ((ts : List Ty) × ContG LeanQbe.T.CT.LeakTrace ts)}
    {lblStack : List (Label × Nat)} {nextLbl : Nat} {prog : Program} {nextLbl' : Nat}
    {s : MachineData 32} {slots : List (BitVec 32)} {m32 : Mem 32} {m64 : Mem 64} {k0 : Nat}
    (hsp1_mod16 : sp1.toNat % 16 = 0)
    (hcomp : compileTFlat fnName tmpBase numSlots fb (.load t a k) vs.length lblStack nextLbl =
      some (prog, nextLbl'))
    (hchk : checkTFlat allowed (.load t a k) = true)
    (hmaxS : maxSlotsFlat (.load t a k) vs.length ≤ tmpBase)
    (_hmaxJ : tmpBase + maxJumpArityFlat (.load t a k) ≤ numSlots)
    (hls : LabelEnvRelCT finalPost initRegs ra sp1 tmpBase numSlots R_body src₀ ps₀ tgt₀
      vs ls lblStack)
    (hpsK : ps.k = k0)
    (hsteps : PubSteps ps₀ srcPref tgtPref ps)
    (hpubOk : BodyPubOk sp1 ra ps₀.raStack ps₀.retIdxStack ps s)
    (hbody : BodyStateOk initRegs ra sp1 numSlots R_body s slots m32 m64)
    (hvs : SlotEnvRel vs slots)
    (hwp : wpGen (ctAlignedObs .portable) Γ Q (fun _ _ _ _ _ => False)
      (denote Val (ContG LeanQbe.T.CT.LeakTrace) (.load t a k) vs ls) m64 (src₀ ++ srcPref))
    (hk0 : WP.IsInfixAt prog Host.prog k0)
    (hK : ∀ {cK : Program} {nl' : Nat}
        {s' : MachineData 32} {slots' : List (BitVec 32)}
        {ps' : PubState} {srcPref' : LeanQbe.T.CT.LeakTrace}
        {tgtPref' : Kraken.RISCV.CT.LeakTrace 32} (v : Val t),
      compileTFlat fnName tmpBase numSlots fb k (vs.length + 1) lblStack nextLbl =
        some (cK, nl') →
      checkTFlat allowed k = true →
      LabelEnvRelCT finalPost initRegs ra sp1 tmpBase numSlots R_body src₀ ps₀ tgt₀
        (⟨t, v⟩ :: vs) ls lblStack →
      BodyPubOk sp1 ra ps₀.raStack ps₀.retIdxStack ps' s' →
      BodyStateOk initRegs ra sp1 numSlots R_body s' slots' m32 m64 →
      SlotEnvRel (⟨t, v⟩ :: vs) slots' →
      PubSteps ps₀ srcPref' tgtPref' ps' →
      wpGen (ctAlignedObs .portable) Γ Q (fun _ _ _ _ _ => False)
        (denote Val (ContG LeanQbe.T.CT.LeakTrace) k (⟨t, v⟩ :: vs) ls) m64
        (src₀ ++ srcPref') →
      ∀ k1, ps'.k = k1 → WP.IsInfixAt cK Host.prog k1 →
        Eventually (stepCT .rv32im .zkt Host.exe) finalPost
          ⟨⟨s', Host.addrOf k1⟩, tgt₀ ++ tgtPref'⟩) :
    Eventually (stepCT .rv32im .zkt Host.exe) finalPost
      ⟨⟨s, Host.addrOf k0⟩, tgt₀ ++ tgtPref⟩ := by
  simp only [checkTFlat, Bool.and_eq_true] at hchk
  dsimp only [denote] at hwp
  cases hda : denoteArg vs a with
  | none => rw [hda] at hwp; exact False.elim hwp
  | some a' =>
    rw [hda] at hwp
    dsimp only [wpGen, ctAlignedObs, ObsSem.ctDefault] at hwp
    obtain ⟨v, hload, hwpK⟩ := hwp
    simp only [compileTFlat] at hcomp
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
        have hnv_lt_slots : vs.length < slots.length := by omega
        have hevL := emitLoadHeap_ct t a vs.length (slotOfDepth vs.length) hl
          (tr := tgt₀ ++ tgtPref)
          (Q := fun s' => ∃ slots',
            BodyStateOk initRegs ra sp1 numSlots R_body s' slots' m32 m64 ∧
            SlotEnvRel (⟨t, v⟩ :: vs) slots')
          (by rw [hspEq]; exact mod4_of_mod16 hsp1_mod16)
          (by rw [hspEq]; exact hdmem) hemb (argHolds_of_denoteArg hvs hda) hload hnv_lt_slots
          (fun r' dmem' w hscr hdmem' hv => by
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
            exact ⟨slots.set vs.length w, hbody', hvs'⟩)
          hkL hpsK hpubOk.1
        refine eventually_trans _ _ _ _ hevL ?_
        rintro ⟨⟨s', pc'⟩, lk'⟩
          ⟨hpc', ⟨slots', hbody', hvs'⟩, ps', Δ, hag', hk', hsp', _, hras', hret',
            hsteps', hleak'⟩
        dsimp only at hpc' hbody' hvs' hag' hleak' ⊢
        subst hpc'; subst hleak'
        rw [List.append_assoc] at hwpK ⊢
        exact hK v hk hchk.2 (labelEnvRelCT_cons_var hls v)
          ⟨hag', hsp'.trans hpubOk.2.1, hras'.trans hpubOk.2.2.1, hret'.trans hpubOk.2.2.2⟩
          hbody' hvs' (hsteps.trans hsteps') hwpK (k0 + cL.length) hk' hkK

private theorem compileTFlat_store_ct [Host]
    {Γ : WpEnvG LeanQbe.T.CT.LeakTrace} {allowed : List SigEntry} {fnName : Sym}
    {tmpBase numSlots fb : Nat} {rs : List Ty} {Q : PostG LeanQbe.T.CT.LeakTrace rs}
    {finalPost : MachineStateCT 32 → Prop}
    {initRegs : RegFile 32} {ra sp1 : BitVec 32} {R_body : Mem 32 → Prop}
    {src₀ srcPref : LeanQbe.T.CT.LeakTrace} {ps₀ ps : PubState}
    {tgt₀ tgtPref : Kraken.RISCV.CT.LeakTrace 32}
    {t : Ty} {v : Arg K t} {a : Arg K (.bits 64)} {k : TFlat rs}
    {vs : List ((t : Ty) × Val t)}
    {ls : List ((ts : List Ty) × ContG LeanQbe.T.CT.LeakTrace ts)}
    {lblStack : List (Label × Nat)} {nextLbl : Nat} {prog : Program} {nextLbl' : Nat}
    {s : MachineData 32} {slots : List (BitVec 32)} {m32 : Mem 32} {m64 : Mem 64} {k0 : Nat}
    (hsp1_mod16 : sp1.toNat % 16 = 0)
    (hcomp : compileTFlat fnName tmpBase numSlots fb (.store v a k) vs.length lblStack nextLbl =
      some (prog, nextLbl'))
    (hchk : checkTFlat allowed (.store v a k) = true)
    (hpsK : ps.k = k0)
    (hsteps : PubSteps ps₀ srcPref tgtPref ps)
    (hpubOk : BodyPubOk sp1 ra ps₀.raStack ps₀.retIdxStack ps s)
    (hbody : BodyStateOk initRegs ra sp1 numSlots R_body s slots m32 m64)
    (hvs : SlotEnvRel vs slots)
    (hwp : wpGen (ctAlignedObs .portable) Γ Q (fun _ _ _ _ _ => False)
      (denote Val (ContG LeanQbe.T.CT.LeakTrace) (.store v a k) vs ls) m64 (src₀ ++ srcPref))
    (hk0 : WP.IsInfixAt prog Host.prog k0)
    (hK : ∀ {cK : Program} {nl' : Nat} {s' : MachineData 32} {m32' : Mem 32} {m64' : Mem 64}
        {ps' : PubState} {srcPref' : LeanQbe.T.CT.LeakTrace}
        {tgtPref' : Kraken.RISCV.CT.LeakTrace 32},
      compileTFlat fnName tmpBase numSlots fb k vs.length lblStack nextLbl = some (cK, nl') →
      checkTFlat allowed k = true →
      BodyPubOk sp1 ra ps₀.raStack ps₀.retIdxStack ps' s' →
      BodyStateOk initRegs ra sp1 numSlots R_body s' slots m32' m64' →
      PubSteps ps₀ srcPref' tgtPref' ps' →
      wpGen (ctAlignedObs .portable) Γ Q (fun _ _ _ _ _ => False)
        (denote Val (ContG LeanQbe.T.CT.LeakTrace) k vs ls) m64' (src₀ ++ srcPref') →
      ∀ k1, ps'.k = k1 → WP.IsInfixAt cK Host.prog k1 →
        Eventually (stepCT .rv32im .zkt Host.exe) finalPost
          ⟨⟨s', Host.addrOf k1⟩, tgt₀ ++ tgtPref'⟩) :
    Eventually (stepCT .rv32im .zkt Host.exe) finalPost
      ⟨⟨s, Host.addrOf k0⟩, tgt₀ ++ tgtPref⟩ := by
  simp only [checkTFlat, Bool.and_eq_true] at hchk
  dsimp only [denote] at hwp
  cases hdv : denoteArg vs v with
  | none => rw [hdv] at hwp; exact False.elim hwp
  | some v' =>
    cases hda : denoteArg vs a with
    | none => rw [hdv, hda] at hwp; exact False.elim hwp
    | some a' =>
      rw [hdv, hda] at hwp
      dsimp only [wpGen, ctAlignedObs] at hwp
      obtain ⟨hok, halign64, hwpK⟩ := hwp
      simp only [compileTFlat] at hcomp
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
          have hevS := emitStoreHeap_ct t v a (slotOfDepth vs.length) hs
            (tr := tgt₀ ++ tgtPref)
            (Q := fun s' => ∃ m32',
              BodyStateOk initRegs ra sp1 numSlots R_body s' slots m32'
                (storeMem m64 t a'.val v'.val))
            (by rw [hspEq]; exact mod4_of_mod16 hsp1_mod16)
            (by rw [hspEq]; exact hdmem) hemb
            (argHolds_of_denoteArg hvs hdv) (argHolds_of_denoteArg hvs hda)
            hok (isAligned_W32_setWidth32_of_mod4_ct halign64)
            (fun r' dmem' m32' hscr hdmem' hemb' => by
              have hsp' : r'.get .sp = sp1 := (scratchOnly_sp hscr).trans hspEq
              have hcs' : ∀ r ∈ calleeSaved, r'.get r = initRegs.get r := fun r hr =>
                (hscr r (scratch_not_mem_calleeSaved r hr)).trans (hcs r hr)
              exact ⟨m32', hsp', hcs', hslen, ⟨hraLt, hraVal⟩, hemb', by rwa [hspEq] at hdmem'⟩)
            hkS hpsK hpubOk.1
          refine eventually_trans _ _ _ _ hevS ?_
          rintro ⟨⟨s', pc'⟩, lk'⟩
            ⟨hpc', ⟨m32', hbody'⟩, ps', Δ, hag', hk', hsp', _, hras', hret', hsteps', hleak'⟩
          dsimp only at hpc' hbody' hag' hleak' ⊢
          subst hpc'; subst hleak'
          rw [List.append_assoc] at hwpK ⊢
          exact hK hk hchk.2
            ⟨hag', hsp'.trans hpubOk.2.1, hras'.trans hpubOk.2.2.1, hret'.trans hpubOk.2.2.2⟩
            hbody' (hsteps.trans hsteps') hwpK (k0 + cS.length) hk' hkK

private theorem compileTFlat_call_ct [Host]
    {Γ : WpEnvG LeanQbe.T.CT.LeakTrace} {allowed : List SigEntry} {called : List Sym}
    {fnName : Sym} {tmpBase numSlots fb pad calleeBudget : Nat}
    {rs as bs : List Ty} {Q : PostG LeanQbe.T.CT.LeakTrace rs}
    {finalPost : MachineStateCT 32 → Prop}
    {initRegs : RegFile 32} {ra sp1 : BitVec 32} {R : Mem 32 → Prop}
    {src₀ srcPref : LeanQbe.T.CT.LeakTrace} {ps₀ ps : PubState}
    {tgt₀ tgtPref : Kraken.RISCV.CT.LeakTrace 32}
    {g : Sym} {hint : InlineHint} {args : Tup (Arg K) as} {k : TFlat rs}
    {vs : List ((t : Ty) × Val t)}
    {ls : List ((ts : List Ty) × ContG LeanQbe.T.CT.LeakTrace ts)}
    {lblStack : List (Label × Nat)} {nextLbl : Nat} {prog : Program} {nextLbl' : Nat}
    {s : MachineData 32} {slots : List (BitVec 32)} {m32 : Mem 32} {m64 : Mem 64} {k0 : Nat}
    (hsp1_mod16 : sp1.toNat % 16 = 0)
    (hcal_le_sp1 : calleeBudget ≤ sp1.toNat)
    (hcal_fit : calleeBudget ≤ 2 ^ 32)
    (hCallees : CallEnvRelCT Γ allowed called calleeBudget)
    (hcomp : compileTFlat fnName tmpBase numSlots fb (.call g bs (hint := hint) args k)
      vs.length lblStack nextLbl = some (prog, nextLbl'))
    (hchk : checkTFlat allowed (.call g bs (hint := hint) args k) = true)
    (hcalSub : ∀ c ∈ flatCallees (.call g bs (hint := hint) args k), c ∈ called)
    (hmaxS : maxSlotsFlat (.call g bs (hint := hint) args k) vs.length ≤ tmpBase)
    (_hmaxJ : tmpBase + maxJumpArityFlat (.call g bs (hint := hint) args k) ≤ numSlots)
    (hls : LabelEnvRelCT finalPost initRegs ra sp1 tmpBase numSlots
      (Reserve calleeBudget sp1 ⋆ Owned pad (sp1 + BitVec.ofNat 32 (4 * (numSlots + 1))) ⋆ R)
      src₀ ps₀ tgt₀ vs ls lblStack)
    (hpsK : ps.k = k0)
    (hsteps : PubSteps ps₀ srcPref tgtPref ps)
    (hpubOk : BodyPubOk sp1 ra ps₀.raStack ps₀.retIdxStack ps s)
    (hbody : BodyStateOk initRegs ra sp1 numSlots
      (Reserve calleeBudget sp1 ⋆ Owned pad (sp1 + BitVec.ofNat 32 (4 * (numSlots + 1))) ⋆ R)
      s slots m32 m64)
    (hvs : SlotEnvRel vs slots)
    (hwp : wpGen (ctAlignedObs .portable) Γ Q (fun _ _ _ _ _ => False)
      (denote Val (ContG LeanQbe.T.CT.LeakTrace) (.call g bs (hint := hint) args k) vs ls) m64
      (src₀ ++ srcPref))
    (hk0 : WP.IsInfixAt prog Host.prog k0)
    (hK : ∀ {m32' : Mem 32} {m64' : Mem 64} {cK : Program} {nl' : Nat}
        {s' : MachineData 32} {slots' : List (BitVec 32)}
        {ps' : PubState} {srcPref' : LeanQbe.T.CT.LeakTrace}
        {tgtPref' : Kraken.RISCV.CT.LeakTrace 32} (rets : Tup Val bs),
      compileTFlat fnName tmpBase numSlots fb k (vs.length + bs.length) lblStack nextLbl =
        some (cK, nl') →
      checkTFlat allowed k = true →
      LabelEnvRelCT finalPost initRegs ra sp1 tmpBase numSlots
        (Reserve calleeBudget sp1 ⋆ Owned pad (sp1 + BitVec.ofNat 32 (4 * (numSlots + 1))) ⋆ R)
        src₀ ps₀ tgt₀ (pushTup rets vs) ls lblStack →
      BodyPubOk sp1 ra ps₀.raStack ps₀.retIdxStack ps' s' →
      BodyStateOk initRegs ra sp1 numSlots
        (Reserve calleeBudget sp1 ⋆ Owned pad (sp1 + BitVec.ofNat 32 (4 * (numSlots + 1))) ⋆ R)
        s' slots' m32' m64' →
      SlotEnvRel (pushTup rets vs) slots' →
      PubSteps ps₀ srcPref' tgtPref' ps' →
      wpGen (ctAlignedObs .portable) Γ Q (fun _ _ _ _ _ => False)
        (denote Val (ContG LeanQbe.T.CT.LeakTrace) k (pushTup rets vs) ls) m64'
        (src₀ ++ srcPref') →
      ∀ k1, ps'.k = k1 → WP.IsInfixAt cK Host.prog k1 →
        Eventually (stepCT .rv32im .zkt Host.exe) finalPost
          ⟨⟨s', Host.addrOf k1⟩, tgt₀ ++ tgtPref'⟩) :
    Eventually (stepCT .rv32im .zkt Host.exe) finalPost
      ⟨⟨s, Host.addrOf k0⟩, tgt₀ ++ tgtPref⟩ := by
  simp only [checkTFlat, Bool.and_eq_true, List.any_eq_true, SigEntry.beq_iff_eq] at hchk
  rcases hchk with ⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, ⟨sigE, hsigMem, hsigEq⟩⟩, _⟩, hkchk⟩
  have hmemAllow : (g, as, bs) ∈ allowed := hsigEq ▸ hsigMem
  have hgCalled : g ∈ called := hcalSub g List.mem_cons_self
  obtain ⟨hHostOk, ⟨kCallee, hkCallee⟩, calleeBound, hcbLe, hfnSpec⟩ :=
    hCallees g as bs hmemAllow hgCalled
  dsimp only [denote] at hwp
  cases hda : denoteArgs vs args with
  | none => rw [hda] at hwp; exact False.elim hwp
  | some args' =>
    rw [hda] at hwp
    dsimp only [wpGen, ctAlignedObs, ObsSem.ctDefault] at hwp
    obtain ⟨P, E, hΓg, hP, hE⟩ := hwp
    have hE_eq : E = fun _ _ _ _ _ => False := by
      funext h cs xs m' tr'; exact propext ⟨hE h cs xs m' tr', False.elim⟩
    rw [hE_eq] at hΓg
    simp only [compileTFlat] at hcomp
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
          -- Step 1: Load arguments into `argRegs`
          obtain ⟨bA, hplainA⟩ := pubPlainSeq_emitLoadArgsToRegs (slotOfDepth vs.length) hA
            (fun r hr => ⟨argRegs_ne_sp r hr, argRegs_ne_ra r hr, argRegs_ne_t3 r hr⟩) false
          have hstrA := isStraightRv32im_emitLoadArgsToRegs hA
          have hwpA : ∀ [h : Kraken.RISCV.Host],
              @Program.wp .rv32im h cA
                (fun s1 => s1.dmem = s.dmem ∧
                  RegsEqOutside (argRegs ++ [.t3]) s.regs s1.regs ∧
                  Rv32ArgsIn s1.regs (vals args'))
                (fun _ _ => False) s := by
            intro h
            exact @emitLoadArgsToRegs_wp h _ _ (slotOfDepth vs.length) argRegs _ args cA hA
              argRegs_nodup
              (fun r hr => ⟨argRegs_ne_x0 r hr, argRegs_ne_t3 r hr, argRegs_ne_sp r hr⟩)
              s slots _ (vals args') (by rw [hspEq]; exact mod4_of_mod16 hsp1_mod16) hdmem_slots
              (argsHolds_of_denoteArgs hvs hda) fun r1 h1 hargs1 => ⟨rfl, h1, hargs1⟩
          have hevA := stepCT_of_wp_pubPlainSeq (tr := tgt₀ ++ tgtPref) hplainA hstrA.2.2
            hkA hwpA hpsK hpubOk.1 (fun h => by cases h)
          refine eventually_trans _ _ _ _ hevA ?_
          rintro ⟨⟨s1, pc1⟩, lk1⟩
            ⟨hpc1, ⟨hdmem1, h1, hargs1⟩, ps1, ΔA, hag1, hk1, hspA, _, hrasA, hretA, _,
              hstepsA, hleakA⟩
          dsimp only at hpc1 hdmem1 h1 hargs1 hag1 hleakA ⊢
          subst hpc1; subst hleakA
          have hsp1' : s1.regs.get .sp = sp1 := by
            rw [h1 .sp (by simp [sp_not_mem_argRegs]), hspEq]
          have hcs1 : ∀ r ∈ calleeSaved, s1.regs.get r = initRegs.get r := fun r hr => by
            rw [h1 r (by simp [argRegs_disj_calleeSaved r hr, t3_not_mem_calleeSaved r hr])]
            exact hcs r hr
          -- Step 2: `JAL .ra (.label g)`
          let kJal := k0 + cA.length
          have hjalAt : Host.prog[kJal]? = some (.instr ⟨.JAL .ra (.label g)⟩) := hkJal.cons.1
          have hkJal_lt : kJal < Host.prog.length := (List.getElem?_eq_some_iff.mp hjalAt).1
          have hlinkRT := host_link_roundtrip hHostOk (by omega : kJal + 1 ≤ Host.prog.length)
          let link : BitVec 32 := (Host.addrOf (kJal + 1)).toBitVec.setWidth 32
          apply stepCT_jal_ra hjalAt hkCallee hk1 hag1.1
          dsimp only
          intro hstepJal
          let s2 : MachineData 32 := { s1 with regs := s1.regs.set .ra link }
          let psCall : PubState :=
            { ps1 with k := kCallee, raReg := link, retIdxStack := (kJal + 1) :: ps1.retIdxStack }
          have hsp2 : s2.regs.get .sp = sp1 := by
            dsimp only [s2]; rw [RegFile.get_set_of_ne _ (by decide), hsp1']
          have hcs2 : ∀ r ∈ calleeSaved, s2.regs.get r = initRegs.get r := fun r hr => by
            dsimp only [s2]
            rw [RegFile.get_set_of_ne _ (ra_not_mem_calleeSaved r hr).symm, hcs1 r hr]
          have hargs2 : Rv32ArgsIn s2.regs (vals args') :=
            rv32ValsInRegs_congr
              (fun r hr => RegFile.get_set_of_ne _ (argRegs_ne_ra r hr).symm _) hargs1
          have hra2 : s2.regs.get .ra = link :=
            RegFile.get_set_same s1.regs (show Reg.ra ≠ .x0 by decide) link
          have hagCall : PubStateAgrees psCall s2 :=
            ⟨hag1.1, by rw [hsp2]; exact (hspA.trans hpubOk.2.1).symm, hra2,
              fun v hv => by
                dsimp only [s2]; rw [RegFile.get_set_of_ne _ (by decide)]; exact hag1.2.2.2 v hv⟩
          let R_outer := Owned pad (sp1 + BitVec.ofNat 32 (4 * (numSlots + 1))) ⋆ R
          let R_call := SlotMem sp1 slots ⋆
              Reserve (calleeBudget - calleeBound) (sp1 - BitVec.ofNat 32 calleeBound) ⋆ R_outer
          have hdmem_call : s2.dmem =⋆ Eq m32 ⋆ Reserve calleeBound (s2.regs.get .sp) ⋆ R_call := by
            dsimp only [s2]; rw [hdmem1, hsp2]
            have hdmem' : s.dmem =⋆ SlotMem sp1 slots ⋆ Eq m32 ⋆
                (Reserve calleeBudget sp1 ⋆ R_outer) := by
              dsimp only [R_outer]; rwa [← sep_assoc (Reserve calleeBudget sp1)]
            exact split_callee_reserve hcbLe hcal_fit hdmem'
          -- Step 3: Invoke callee `g`'s `Rv32FnSpecCT`
          have hcallEv := hfnSpec (vals args') m32 m64 P s2 link R_call
            ((src₀ ++ srcPref) ++ [.call g]) psCall
            (((tgt₀ ++ tgtPref) ++ ΔA) ++ [.execPc (Host.addrOf kJal), .jump])
            kCallee hkCallee rfl hagCall hemb hΓg hlinkRT.1 hargs2 hra2
            (by rw [hsp2]; exact hsp1_mod16) (by rw [hsp2]; omega) hdmem_call
          refine eventually_trans _ _ _ _ hcallEv ?_
          rintro ⟨⟨dRet, pcRet⟩, lkRet⟩
            ⟨hpcRet, rets, m32', m64', srcΔg, tgtΔg, psRet,
              hemb', hPrets, hretsIn, hrest, hdmemRet, hstepsG, hexitG, hleakRet⟩
          dsimp only at hpcRet hretsIn hrest hdmemRet hexitG hleakRet ⊢
          have hpcEq : pcRet = Host.addrOf (kJal + 1) := hpcRet.trans hlinkRT.2
          subst hpcEq; subst hleakRet
          have hretStackEq : psCall.retIdxStack = (kJal + 1) :: ps₀.retIdxStack := by
            dsimp only [psCall]; rw [hretA.trans hpubOk.2.2.2]
          dsimp only [FnExitPubOk] at hexitG
          rw [hretStackEq] at hexitG
          obtain ⟨hagRet, hkRet, hspPsRet, _, hrasPsRet, hretPsRet⟩ := hexitG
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
                kJal + 1 := by simp [kJal, List.length_append, Nat.add_assoc]
            rwa [← hidx]
          have hkK' : WP.IsInfixAt cK Host.prog (kJal + 1 + cR.length) := by
            have hidx : k0 + (cA ++ ([.instr ⟨.JAL .ra (.label g)⟩] : Program) ++ cR).length =
                kJal + 1 + cR.length := by
              simp only [kJal, List.length_append, List.length_singleton]; omega
            rwa [← hidx]
          -- Step 4: Store `retRegs` into stack slots `[vs.length, vs.length + bs.length)`
          obtain ⟨bR, hplainR⟩ := pubPlainSeq_emitStoreRegsToSlots hR retRegs_ne_ra false
          have hstrR := isStraightRv32im_emitStoreRegsToSlots hR
          have hwpR : ∀ [h : Kraken.RISCV.Host],
              @Program.wp .rv32im h cR
                (fun s3 => ∃ slots3,
                  BodyStateOk initRegs ra sp1 numSlots
                    (Reserve calleeBudget sp1 ⋆
                      Owned pad (sp1 + BitVec.ofNat 32 (4 * (numSlots + 1))) ⋆ R)
                    s3 slots3 m32' m64' ∧
                  SlotEnvRel (pushTup rets vs) slots3)
                (fun _ _ => False) dRet := by
            intro h
            letI : Kraken.RISCV.Host := h
            exact emitStoreRegsToSlots_wp retRegs vs.length hR retRegs_ne_t3
              (by rw [hspRet]; exact mod4_of_mod16 hsp1_mod16)
              hdmemBack_slots hretsIn (by omega)
              fun r3 dmem3 slots3 h3 hdmem3 hlen3 hlo3 hhi3 htup3 => by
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
                exact ⟨slots3, hbody3, hvs3⟩
          have hevR := stepCT_of_wp_pubPlainSeq
            (tr := (((tgt₀ ++ tgtPref) ++ ΔA) ++ [.execPc (Host.addrOf kJal), .jump]) ++ tgtΔg)
            hplainR hstrR.2.2 hkR' hwpR hkRet hagRet (fun h => by cases h)
          refine eventually_trans _ _ _ _ hevR ?_
          rintro ⟨⟨s3, pc3⟩, lk3⟩
            ⟨hpc3, ⟨slots3, hbody3, hvs3⟩, ps3, ΔR, hag3, hk3, hsp3, _, hras3, hret3, _,
              hstepsR, hleak3⟩
          dsimp only at hpc3 hbody3 hvs3 hag3 hleak3 ⊢
          subst hpc3; subst hleak3
          let srcPref' := srcPref ++ [.call g] ++ srcΔg
          let tgtPref' := tgtPref ++ ΔA ++ [.execPc (Host.addrOf kJal), .jump] ++ tgtΔg ++ ΔR
          have hsrcEq : ((src₀ ++ srcPref) ++ [.call g]) ++ srcΔg = src₀ ++ srcPref' := by
            simp [srcPref', List.append_assoc]
          have htgtEq :
              ((((tgt₀ ++ tgtPref) ++ ΔA) ++ [.execPc (Host.addrOf kJal), .jump]) ++ tgtΔg) ++ ΔR =
                tgt₀ ++ tgtPref' := by
            simp [tgtPref', List.append_assoc]
          rw [htgtEq]
          have hstepsAll : PubSteps ps₀ srcPref' tgtPref' ps3 := by
            have h12 := (hsteps.trans hstepsA).trans hstepJal
            have h123 := h12.trans hstepsG
            have h1234 := h123.trans hstepsR
            simpa [srcPref', tgtPref', List.append_assoc] using h1234
          have hpubOk3 : BodyPubOk sp1 ra ps₀.raStack ps₀.retIdxStack ps3 s3 := by
            refine ⟨hag3, ?_, ?_, hret3.trans hretPsRet⟩
            · exact hsp3.trans (hspPsRet.trans (hspA.trans hpubOk.2.1))
            · exact hras3.trans (hrasPsRet.trans (hrasA.trans hpubOk.2.2.1))
          have hwpK := hP rets m64' (src₀ ++ srcPref') (by rwa [← hsrcEq])
          exact hK rets hk hkchk (labelEnvRelCT_pushTup hls rets) hpubOk3 hbody3 hvs3
            hstepsAll hwpK (kJal + 1 + cR.length) hk3 hkK'

private theorem compileTFlat_jnz_ct [Host]
    {Γ : WpEnvG LeanQbe.T.CT.LeakTrace} {allowed : List SigEntry} {fnName : Sym}
    {tmpBase numSlots fb : Nat} {rs : List Ty} {Q : PostG LeanQbe.T.CT.LeakTrace rs}
    {finalPost : MachineStateCT 32 → Prop}
    {initRegs : RegFile 32} {ra sp1 : BitVec 32} {R_body : Mem 32 → Prop}
    {src₀ srcPref : LeanQbe.T.CT.LeakTrace} {ps₀ ps : PubState}
    {tgt₀ tgtPref : Kraken.RISCV.CT.LeakTrace 32}
    {c : Arg K .bool} {t e : TFlat rs}
    {vs : List ((t : Ty) × Val t)}
    {ls : List ((ts : List Ty) × ContG LeanQbe.T.CT.LeakTrace ts)}
    {lblStack : List (Label × Nat)} {nextLbl : Nat} {prog : Program} {nextLbl' : Nat}
    {s : MachineData 32} {slots : List (BitVec 32)} {m32 : Mem 32} {m64 : Mem 64} {k0 : Nat}
    (hsp1_mod16 : sp1.toNat % 16 = 0)
    (hcomp : compileTFlat fnName tmpBase numSlots fb (.jnz c t e) vs.length lblStack nextLbl =
      some (prog, nextLbl'))
    (hchk : checkTFlat allowed (.jnz c t e) = true)
    (hpsK : ps.k = k0)
    (hsteps : PubSteps ps₀ srcPref tgtPref ps)
    (hpubOk : BodyPubOk sp1 ra ps₀.raStack ps₀.retIdxStack ps s)
    (hbody : BodyStateOk initRegs ra sp1 numSlots R_body s slots m32 m64)
    (hvs : SlotEnvRel vs slots)
    (hwp : wpGen (ctAlignedObs .portable) Γ Q (fun _ _ _ _ _ => False)
      (denote Val (ContG LeanQbe.T.CT.LeakTrace) (.jnz c t e) vs ls) m64 (src₀ ++ srcPref))
    (hk0 : WP.IsInfixAt prog Host.prog k0)
    (hT : ∀ {nl1 : Nat} {cT : Program} {nl2 : Nat} {s' : MachineData 32}
        {ps' : PubState} {srcPref' : LeanQbe.T.CT.LeakTrace}
        {tgtPref' : Kraken.RISCV.CT.LeakTrace 32},
      compileTFlat fnName tmpBase numSlots fb t vs.length lblStack nl1 = some (cT, nl2) →
      checkTFlat allowed t = true →
      BodyPubOk sp1 ra ps₀.raStack ps₀.retIdxStack ps' s' →
      BodyStateOk initRegs ra sp1 numSlots R_body s' slots m32 m64 →
      PubSteps ps₀ srcPref' tgtPref' ps' →
      wpGen (ctAlignedObs .portable) Γ Q (fun _ _ _ _ _ => False)
        (denote Val (ContG LeanQbe.T.CT.LeakTrace) t vs ls) m64 (src₀ ++ srcPref') →
      ∀ k1, ps'.k = k1 → WP.IsInfixAt cT Host.prog k1 →
        Eventually (stepCT .rv32im .zkt Host.exe) finalPost
          ⟨⟨s', Host.addrOf k1⟩, tgt₀ ++ tgtPref'⟩)
    (hE : ∀ {cE : Program} {nl1 : Nat} {s' : MachineData 32}
        {ps' : PubState} {srcPref' : LeanQbe.T.CT.LeakTrace}
        {tgtPref' : Kraken.RISCV.CT.LeakTrace 32},
      compileTFlat fnName tmpBase numSlots fb e vs.length lblStack (nextLbl + 1) = some (cE, nl1) →
      checkTFlat allowed e = true →
      BodyPubOk sp1 ra ps₀.raStack ps₀.retIdxStack ps' s' →
      BodyStateOk initRegs ra sp1 numSlots R_body s' slots m32 m64 →
      PubSteps ps₀ srcPref' tgtPref' ps' →
      wpGen (ctAlignedObs .portable) Γ Q (fun _ _ _ _ _ => False)
        (denote Val (ContG LeanQbe.T.CT.LeakTrace) e vs ls) m64 (src₀ ++ srcPref') →
      ∀ k1, ps'.k = k1 → WP.IsInfixAt cE Host.prog k1 →
        Eventually (stepCT .rv32im .zkt Host.exe) finalPost
          ⟨⟨s', Host.addrOf k1⟩, tgt₀ ++ tgtPref'⟩) :
    Eventually (stepCT .rv32im .zkt Host.exe) finalPost
      ⟨⟨s, Host.addrOf k0⟩, tgt₀ ++ tgtPref⟩ := by
  simp only [checkTFlat, Bool.and_eq_true] at hchk
  dsimp only [denote] at hwp
  cases hdc : denoteArg vs c with
  | none => rw [hdc] at hwp; exact False.elim hwp
  | some c' =>
    rw [hdc] at hwp
    dsimp only [wpGen, ctAlignedObs, ObsSem.ctDefault] at hwp
    simp only [compileTFlat] at hcomp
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
          obtain ⟨bC, hplainC⟩ :=
            pubPlainSeq_emitLoadArg hC (by decide) (by decide) (by decide) false
          have hstrC := isStraightRv32im_emitLoadArg hC
          have hwpC : ∀ [h : Kraken.RISCV.Host],
              @Program.wp .rv32im h cC
                (fun s1 => BodyStateOk initRegs ra sp1 numSlots R_body s1 slots m32 m64 ∧
                  s1.regs.get .t0 = BitVec.ofNat 32 c'.val.toNat)
                (fun _ _ => False) s := by
            intro h
            exact @emitLoadArg_wp h _ _ s .t0 (by decide) .bool c (slotOfDepth vs.length) cC hC
              slots (Eq m32 ⋆ R_body) c'.val (by rw [hspEq]; exact mod4_of_mod16 hsp1_mod16)
              hdmem_slots (argHolds_of_denoteArg hvs hdc) fun r1 h1 hc1 => by
                have hscr1 : ScratchOnly s.regs r1 :=
                  regsEqOutside_mono
                    (fun r hr => by simp at hr; rcases hr with rfl | rfl <;> simp [scratchRegs]) h1
                have hsp1' : r1.get .sp = sp1 := (scratchOnly_sp hscr1).trans hspEq
                have hcs1 : ∀ r ∈ calleeSaved, r1.get r = initRegs.get r := fun r hr =>
                  (hscr1 r (scratch_not_mem_calleeSaved r hr)).trans (hcs r hr)
                exact ⟨⟨hsp1', hcs1, hslen, ⟨hraLt, hraVal⟩, hemb, hdmem⟩, hc1⟩
          have hevC := stepCT_of_wp_pubPlainSeq (tr := tgt₀ ++ tgtPref) hplainC hstrC.2.2
            hkC hwpC hpsK hpubOk.1 (fun h => by cases h)
          refine eventually_trans _ _ _ _ hevC ?_
          rintro ⟨⟨s1, pc1⟩, lk1⟩
            ⟨hpc1, ⟨hbody1, hc1⟩, ps1, ΔC, hag1, hk1, hsp1, _, hras1, hret1, _, hstepsC, hleakC⟩
          dsimp only at hpc1 hbody1 hc1 hag1 hleakC ⊢
          subst hpc1; subst hleakC
          let lblT := mkBlockLabel fnName nextLbl
          let kLbl := k0 + (cC ++ ([.instr ⟨.BNE .t0 .x0 (.label lblT)⟩] : Program) ++ cE).length
          have hLblAt : Host.prog[kLbl]? = some (.label lblT) := hkLbl.cons.1
          apply stepCT_bne_t0_x0 hkBne.cons.1 hLblAt hc1 hk1 hag1.1
          · intro htrue hstepBne
            rw [Host.label!_eq_addrOf hLblAt]
            apply stepCT_label_with_pub (ps := { ps1 with k := kLbl }) hLblAt rfl
              ⟨hag1.1, hag1.2.1, hag1.2.2.1, hag1.2.2.2⟩
            intro hstepLbl hag2
            have hkT' : WP.IsInfixAt cT Host.prog (kLbl + 1) := by
              simpa [kLbl, lblT, List.length_append, List.length_singleton, Nat.add_assoc] using hkT
            have hwpT := hwp.1 htrue
            rw [htrue, List.append_assoc] at hwpT
            have hstepsT : PubSteps ps₀ (srcPref ++ [.branch true])
                (tgtPref ++ ΔC ++ [.execPc (Host.addrOf (k0 + cC.length)), .branch true])
                { ps1 with k := kLbl + 1 } := by
              simpa [List.append_assoc] using
                ((hsteps.trans hstepsC).trans hstepBne).trans hstepLbl
            have htgtEq : ((tgt₀ ++ tgtPref) ++ ΔC) ++
                [.execPc (Host.addrOf (k0 + cC.length)), .branch true] =
                tgt₀ ++ (tgtPref ++ ΔC ++
                  [.execPc (Host.addrOf (k0 + cC.length)), .branch true]) := by
              simp [List.append_assoc]
            rw [htgtEq]
            exact hT hT' hchk.1.2
              ⟨hag2, hsp1.trans hpubOk.2.1, hras1.trans hpubOk.2.2.1, hret1.trans hpubOk.2.2.2⟩
              hbody1 hstepsT hwpT (kLbl + 1) rfl hkT'
          · intro hfalse hstepBne
            have hkE' : WP.IsInfixAt cE Host.prog (k0 + cC.length + 1) := by
              simpa [List.length_append, List.length_singleton, Nat.add_assoc] using hkE
            have hwpE := hwp.2 hfalse
            rw [hfalse, List.append_assoc] at hwpE
            have hstepsE : PubSteps ps₀ (srcPref ++ [.branch false])
                (tgtPref ++ ΔC ++ [.execPc (Host.addrOf (k0 + cC.length)), .branch false])
                { ps1 with k := k0 + cC.length + 1 } := by
              simpa [List.append_assoc] using (hsteps.trans hstepsC).trans hstepBne
            have htgtEq : ((tgt₀ ++ tgtPref) ++ ΔC) ++
                [.execPc (Host.addrOf (k0 + cC.length)), .branch false] =
                tgt₀ ++ (tgtPref ++ ΔC ++
                  [.execPc (Host.addrOf (k0 + cC.length)), .branch false]) := by
              simp [List.append_assoc]
            rw [htgtEq]
            exact hE (ps' := { ps1 with k := k0 + cC.length + 1 }) hE' hchk.2
              ⟨⟨hag1.1, hag1.2.1, hag1.2.2.1, hag1.2.2.2⟩,
               hsp1.trans hpubOk.2.1, hras1.trans hpubOk.2.2.1, hret1.trans hpubOk.2.2.2⟩
              hbody1 hstepsE hwpE (k0 + cC.length + 1) rfl hkE'

private theorem compileTFlat_jump_ct [Host]
    {Γ : WpEnvG LeanQbe.T.CT.LeakTrace} {fnName : Sym} {tmpBase numSlots fb : Nat}
    {rs ts : List Ty} {Q : PostG LeanQbe.T.CT.LeakTrace rs}
    {finalPost : MachineStateCT 32 → Prop}
    {initRegs : RegFile 32} {ra sp1 : BitVec 32} {R_body : Mem 32 → Prop}
    {src₀ srcPref : LeanQbe.T.CT.LeakTrace} {ps₀ ps : PubState}
    {tgt₀ tgtPref : Kraken.RISCV.CT.LeakTrace 32}
    {j : Nat} {args : Tup (Arg K) ts}
    {vs : List ((t : Ty) × Val t)}
    {ls : List ((ts : List Ty) × ContG LeanQbe.T.CT.LeakTrace ts)}
    {lblStack : List (Label × Nat)} {nextLbl : Nat} {prog : Program} {nextLbl' : Nat}
    {s : MachineData 32} {slots : List (BitVec 32)} {m32 : Mem 32} {m64 : Mem 64} {k0 : Nat}
    (hsp1_mod16 : sp1.toNat % 16 = 0)
    (hcomp : compileTFlat fnName tmpBase numSlots fb (.jump (rs := rs) j args)
      vs.length lblStack nextLbl = some (prog, nextLbl'))
    (hmaxS : maxSlotsFlat (.jump (rs := rs) j args) vs.length ≤ tmpBase)
    (hmaxJ : tmpBase + maxJumpArityFlat (.jump (rs := rs) j args) ≤ numSlots)
    (hls : LabelEnvRelCT finalPost initRegs ra sp1 tmpBase numSlots R_body src₀ ps₀ tgt₀
      vs ls lblStack)
    (hpsK : ps.k = k0)
    (hsteps : PubSteps ps₀ srcPref tgtPref ps)
    (hpubOk : BodyPubOk sp1 ra ps₀.raStack ps₀.retIdxStack ps s)
    (hbody : BodyStateOk initRegs ra sp1 numSlots R_body s slots m32 m64)
    (hvs : SlotEnvRel vs slots)
    (hwp : wpGen (ctAlignedObs .portable) Γ Q (fun _ _ _ _ _ => False)
      (denote Val (ContG LeanQbe.T.CT.LeakTrace) (.jump (rs := rs) j args) vs ls) m64
      (src₀ ++ srcPref))
    (hk0 : WP.IsInfixAt prog Host.prog k0) :
    Eventually (stepCT .rv32im .zkt Host.exe) finalPost
      ⟨⟨s, Host.addrOf k0⟩, tgt₀ ++ tgtPref⟩ := by
  dsimp only [denote] at hwp
  cases hll : lookupL ls ts j with
  | none => rw [hll] at hwp; exact False.elim hwp
  | some J =>
    cases hda : denoteArgs vs args with
    | none => rw [hll, hda] at hwp; exact False.elim hwp
    | some args' =>
      rw [hll, hda] at hwp
      dsimp only [wpGen, ctAlignedObs, ObsSem.ctDefault] at hwp
      simp only [compileTFlat] at hcomp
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
          obtain ⟨hdst_le_vs, hdst_tmp, ⟨kLbl, hkLbl⟩, hcont⟩ := labelEnvRelCT_lookup hls hll hlg
          obtain ⟨hspEq, hcs, hslen, ⟨hraLt, hraVal⟩, hemb, hdmem⟩ := hbody
          have hnv_le_tmp : vs.length ≤ tmpBase := hmaxS
          have htmp_le_num : tmpBase + ts.length ≤ numSlots := hmaxJ
          have htmp_le_slots : tmpBase + ts.length ≤ slots.length := by omega
          have hdmem_slots : s.dmem =⋆ SlotMem (s.regs.get .sp) slots ⋆ (Eq m32 ⋆ R_body) := by
            rw [hspEq]; rwa [sep_assoc] at hdmem
          obtain ⟨bM, hplainM⟩ := pubPlainSeq_emitParallelArgMoves hm false
          have hstrM := isStraightRv32im_emitParallelArgMoves hm
          have hwpM : ∀ [h : Kraken.RISCV.Host],
              @Program.wp .rv32im h cM
                (fun s' => ∃ slots',
                  BodyStateOk initRegs ra sp1 numSlots R_body s' slots' m32 m64 ∧
                  SlotPrefixHolds vs slots' dstBase ∧
                  TupSlotsHold slots' dstBase (vals args'))
                (fun _ _ => False) s := by
            intro h
            letI : Kraken.RISCV.Host := h
            exact emitParallelArgMoves_wp args vs.length dstBase tmpBase hm rfl
              (by rw [hspEq]; exact mod4_of_mod16 hsp1_mod16) hdmem_slots hvs hda
              hnv_le_tmp hdst_tmp htmp_le_slots
              fun r' dmem' slots' hscr hdmem' hlen' hlo hhi htup => by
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
                exact ⟨slots', hbody', hpref', htup⟩
          have hevM := stepCT_of_wp_pubPlainSeq (tr := tgt₀ ++ tgtPref) hplainM hstrM.2.2
            hkM hwpM hpsK hpubOk.1 (fun h => by cases h)
          refine eventually_trans _ _ _ _ hevM ?_
          rintro ⟨⟨s', pc'⟩, lk'⟩
            ⟨hpc', ⟨slots', hbody', hpref', htup'⟩, ps', ΔM, hag', hk', hsp', _, hras', hret', _,
              hstepsM, hleakM⟩
          dsimp only at hpc' hbody' hpref' htup' hag' hleakM ⊢
          subst hpc'; subst hleakM
          apply stepCT_jal_x0 hkJal.cons.1 hkLbl hk' hag'.1
          intro hstepJal
          have htgtEq :
              ((tgt₀ ++ tgtPref) ++ ΔM) ++ [.execPc (Host.addrOf (k0 + cM.length)), .jump] =
                tgt₀ ++ (tgtPref ++ ΔM ++ [.execPc (Host.addrOf (k0 + cM.length)), .jump]) := by
            simp [List.append_assoc]
          rw [htgtEq]
          have hstepsAll : PubSteps ps₀ srcPref
              (tgtPref ++ ΔM ++ [.execPc (Host.addrOf (k0 + cM.length)), .jump])
              { ps' with k := kLbl } := by
            simpa [List.append_assoc] using (hsteps.trans hstepsM).trans hstepJal
          exact hcont (vals args') m64 (src₀ ++ srcPref) hwp s' slots' m32
            { ps' with k := kLbl } srcPref _ kLbl rfl hkLbl rfl hstepsAll
            ⟨⟨hag'.1, hag'.2.1, hag'.2.2.1, hag'.2.2.2⟩,
             hsp'.trans hpubOk.2.1, hras'.trans hpubOk.2.2.1, hret'.trans hpubOk.2.2.2⟩
            hbody' hpref' htup'

private theorem compileTFlat_ret_ct [Host]
    {Γ : WpEnvG LeanQbe.T.CT.LeakTrace} {fnName : Sym}
    {tmpBase numSlots fb pad calleeBudget bound : Nat}
    {rs : List Ty} {Q : PostG LeanQbe.T.CT.LeakTrace rs}
    {initRegs : RegFile 32} {ra sp1 : BitVec 32} {R : Mem 32 → Prop}
    {src₀ srcPref : LeanQbe.T.CT.LeakTrace} {ps₀ ps : PubState}
    {tgt₀ tgtPref : Kraken.RISCV.CT.LeakTrace 32}
    {vs' : Tup (Arg K) rs}
    {vs : List ((t : Ty) × Val t)}
    {ls : List ((ts : List Ty) × ContG LeanQbe.T.CT.LeakTrace ts)}
    {lblStack : List (Label × Nat)} {nextLbl : Nat} {prog : Program} {nextLbl' : Nat}
    {s : MachineData 32} {slots : List (BitVec 32)} {m32 : Mem 32} {m64 : Mem 64} {k0 : Nat}
    (hraMod : ra.toNat % 4 = 0)
    (hsp1_eq : sp1 = initRegs.get .sp - BitVec.ofNat 32 fb)
    (hsp1_add : sp1 + BitVec.ofInt 32 (fb : Int) = initRegs.get .sp)
    (hsp1_mod16 : sp1.toNat % 16 = 0)
    (hfb_eq : 4 * (numSlots + 1) + pad = fb)
    (hbound_eq : fb + calleeBudget = bound)
    (hbound_fit : bound ≤ 2 ^ 32)
    (hps₀Sp : ps₀.sp = initRegs.get .sp)
    (hcomp : compileTFlat fnName tmpBase numSlots fb (.ret vs') vs.length lblStack nextLbl =
      some (prog, nextLbl'))
    (hpsK : ps.k = k0)
    (hsteps : PubSteps ps₀ srcPref tgtPref ps)
    (hpubOk : BodyPubOk sp1 ra ps₀.raStack ps₀.retIdxStack ps s)
    (hbody : BodyStateOk initRegs ra sp1 numSlots
      (Reserve calleeBudget sp1 ⋆ Owned pad (sp1 + BitVec.ofNat 32 (4 * (numSlots + 1))) ⋆ R)
      s slots m32 m64)
    (hvs : SlotEnvRel vs slots)
    (hwp : wpGen (ctAlignedObs .portable) Γ Q (fun _ _ _ _ _ => False)
      (denote Val (ContG LeanQbe.T.CT.LeakTrace) (.ret vs') vs ls) m64 (src₀ ++ srcPref))
    (hk0 : WP.IsInfixAt prog Host.prog k0) :
    Eventually (stepCT .rv32im .zkt Host.exe)
      (Rv32FnPostCT Q initRegs ra bound R src₀ ps₀ tgt₀)
      ⟨⟨s, Host.addrOf k0⟩, tgt₀ ++ tgtPref⟩ := by
  dsimp only [denote] at hwp
  cases hda : denoteArgs vs vs' with
  | none => rw [hda] at hwp; exact False.elim hwp
  | some vs'' =>
    rw [hda] at hwp
    dsimp only [wpGen, ctAlignedObs, ObsSem.ctDefault] at hwp
    simp only [compileTFlat] at hcomp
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
      -- Step 1: Load return values into `retRegs`
      obtain ⟨bR, hplainR⟩ := pubPlainSeq_emitLoadArgsToRegs (slotOfDepth vs.length) hR
        (fun r hr => ⟨retRegs_ne_sp r hr, retRegs_ne_ra r hr, retRegs_ne_t3 r hr⟩) false
      have hstrR := isStraightRv32im_emitLoadArgsToRegs hR
      have hwpR : ∀ [h : Kraken.RISCV.Host],
          @Program.wp .rv32im h cR
            (fun s1 => s1.dmem = s.dmem ∧
              RegsEqOutside (retRegs ++ [.t3]) s.regs s1.regs ∧
              Rv32RetsIn s1.regs (vals vs''))
            (fun _ _ => False) s := by
        intro h
        exact @emitLoadArgsToRegs_wp h _ _ (slotOfDepth vs.length) retRegs _ vs' cR hR
          retRegs_nodup
          (fun r hr => ⟨retRegs_ne_x0 r hr, retRegs_ne_t3 r hr, retRegs_ne_sp r hr⟩)
          s slots _ (vals vs'') (by rw [hspEq]; exact mod4_of_mod16 hsp1_mod16) hdmem_slots
          (argsHolds_of_denoteArgs hvs hda) fun r1 h1 hrets1 => ⟨rfl, h1, hrets1⟩
      have hevR := stepCT_of_wp_pubPlainSeq (tr := tgt₀ ++ tgtPref) hplainR hstrR.2.2
        hkR hwpR hpsK hpubOk.1 (fun h => by cases h)
      refine eventually_trans _ _ _ _ hevR ?_
      rintro ⟨⟨s1, pc1⟩, lk1⟩
        ⟨hpc1, ⟨hdmem1, h1, hrets1⟩, ps1, ΔR, hag1, hk1, hsp1, _, hras1, hret1, _,
          hstepsR, hleakR⟩
      dsimp only at hpc1 hdmem1 h1 hrets1 hag1 hleakR ⊢
      subst hpc1; subst hleakR
      have hsp1' : s1.regs.get .sp = sp1 := by
        rw [h1 .sp (by simp [sp_not_mem_retRegs]), hspEq]
      have hcs1 : ∀ r ∈ calleeSaved, s1.regs.get r = initRegs.get r := fun r hr => by
        rw [h1 r (by simp [retRegs_disj_calleeSaved r hr, t3_not_mem_calleeSaved r hr])]
        exact hcs r hr
      -- Step 2: Restore `.ra` from `slots[numSlots]` (`emitLoadSlot_ra_ct`)
      have hevLdRa := emitLoadSlot_ra_ct numSlots (tr := (tgt₀ ++ tgtPref) ++ ΔR)
        hkLdRa (by rw [hsp1']; exact mod4_of_mod16 hsp1_mod16)
        (by rw [hdmem1, hsp1']; rw [hspEq] at hdmem_slots; exact hdmem_slots)
        hraLt hraVal hk1 hag1 (hras1.trans hpubOk.2.2.1)
      refine eventually_trans _ _ _ _ hevLdRa ?_
      rintro ⟨⟨s2, pc2⟩, lk2⟩
        ⟨hpc2, hdmem2, h2, hra2, ps2, ΔRa, hag2, hk2, hsp2, hraPs2, hras2, hret2,
          hstepsRa, hleakRa⟩
      dsimp only at hpc2 hdmem2 h2 hra2 hag2 hleakRa ⊢
      subst hpc2; subst hleakRa
      have hsp2' : s2.regs.get .sp = sp1 := (h2 .sp (by simp)).trans hsp1'
      have hcs2 : ∀ r ∈ calleeSaved, s2.regs.get r = initRegs.get r := fun r hr =>
        (h2 r (by simp [ra_not_mem_calleeSaved r hr, t3_not_mem_calleeSaved r hr])).trans
          (hcs1 r hr)
      have hrets2 : Rv32RetsIn s2.regs (vals vs'') :=
        rv32ValsInRegs_congr (fun r hr =>
          h2 r (by simp [retRegs_ne_ra r hr, retRegs_ne_t3 r hr])) hrets1
      -- Step 3: Deallocate stack frame `emitAddSpImm_sp_ct (fb : Int)`
      have hkAdd' : WP.IsInfixAt (emitAddSpImm .sp .sp (fb : Int)) Host.prog
          (k0 + cR.length + (emitLoadSlot .ra numSlots).length) := by
        simpa [List.length_append, Nat.add_assoc] using hkAdd
      have hevAdd := emitAddSpImm_sp_ct (fb : Int)
        (tr := ((tgt₀ ++ tgtPref) ++ ΔR) ++ ΔRa) hkAdd' hk2 hag2
      refine eventually_trans _ _ _ _ hevAdd ?_
      rintro ⟨⟨s3, pc3⟩, lk3⟩
        ⟨hpc3, hdmem3, h3, hsp3, ps3, ΔSp, hag3, hk3, hspPs3, hraPs3, hrasPs3, hretPs3,
          hstepsSp, hleakSp⟩
      dsimp only at hpc3 hdmem3 h3 hsp3 hag3 hleakSp ⊢
      subst hpc3; subst hleakSp
      have hsp3' : s3.regs.get .sp = initRegs.get .sp := by
        rw [hsp3, hsp2', hsp1_add]
      have hra3 : s3.regs.get .ra = ra := (h3 .ra (by simp)).trans hra2
      have hcs3 : ∀ r ∈ calleeSaved, s3.regs.get r = initRegs.get r := fun r hr =>
        (h3 r (by simp [sp_not_mem_calleeSaved r hr, t3_not_mem_calleeSaved r hr])).trans
          (hcs2 r hr)
      have hrets3 : Rv32RetsIn s3.regs (vals vs'') :=
        rv32ValsInRegs_congr (fun r hr =>
          h3 r (by simp [retRegs_ne_sp r hr, retRegs_ne_t3 r hr])) hrets2
      -- Step 4: Return via `JALR .x0 .ra 0`
      let kJalr := k0 + cR.length + (emitLoadSlot .ra numSlots).length +
          (emitAddSpImm .sp .sp (fb : Int)).length
      have hkJalr' : Host.prog[kJalr]? = some (.instr ⟨.JALR .x0 .ra (.int64 0)⟩) := by
        simpa [kJalr, List.length_append, Nat.add_assoc] using hkJalr.cons.1
      apply stepCT_jalr_ret hkJalr' hra3 (hraPs3.trans hraPs2) hraMod hk3 hag3.1
      intro hstepRet
      refine ⟨rfl, vals vs'', m32, m64, srcPref ++ [.retFn],
        tgtPref ++ ΔR ++ ΔRa ++ ΔSp ++ [.execPc (Host.addrOf kJalr), .jalr ra],
        retNextPubState ps3, hemb, by simpa [List.append_assoc] using hwp,
        hrets3, ⟨hsp3', hcs3⟩, ?_, ?_, ?_, by simp [List.append_assoc]⟩
      · rw [hdmem3, hdmem2, hdmem1]
        exact reassemble_frame hsp1_eq hfb_eq hbound_eq hbound_fit hslen hdmem
      · simpa [List.append_assoc] using
          (((hsteps.trans hstepsR).trans hstepsRa).trans hstepsSp).trans hstepRet
      · have hretEq : ps3.retIdxStack = ps₀.retIdxStack :=
          hretPs3.trans (hret2.trans (hret1.trans hpubOk.2.2.2))
        have hspPs3Eq : ps3.sp = ps₀.sp := by
          rw [hspPs3, hsp2.trans (hsp1.trans hpubOk.2.1), hsp1_add, hps₀Sp]
        have hrasPs3Eq : ps3.raStack = ps₀.raStack := hrasPs3.trans hras2
        have hraPs3Eq : ps3.raReg = ra := hraPs3.trans hraPs2
        unfold FnExitPubOk retNextPubState
        rw [hretEq]
        cases ps₀.retIdxStack with
        | nil => rfl
        | cons kRet rest =>
          exact ⟨⟨hag3.1, hag3.2.1, hag3.2.2.1, hag3.2.2.2⟩,
            rfl, hspPs3Eq, hraPs3Eq, hrasPs3Eq, rfl⟩

private theorem compileTFlat_group_ct [Host]
    {Γ : WpEnvG LeanQbe.T.CT.LeakTrace} {allowed : List SigEntry} {fnName : Sym}
    {tmpBase numSlots fb : Nat} {rs : List Ty} {sig : List (List Ty)}
    {Q : PostG LeanQbe.T.CT.LeakTrace rs}
    {finalPost : MachineStateCT 32 → Prop}
    {initRegs : RegFile 32} {ra sp1 : BitVec 32} {R_body : Mem 32 → Prop}
    {src₀ srcPref : LeanQbe.T.CT.LeakTrace} {ps₀ : PubState}
    {tgt₀ tgtPref : Kraken.RISCV.CT.LeakTrace 32}
    {bodies : TBlocks rs sig} {k : TFlat rs}
    {vs : List ((t : Ty) × Val t)}
    {ls : List ((ts : List Ty) × ContG LeanQbe.T.CT.LeakTrace ts)}
    {lblStack : List (Label × Nat)} {nextLbl : Nat} {prog : Program} {nextLbl' : Nat}
    {s : MachineData 32} {m64 : Mem 64} {k0 : Nat}
    (hcomp : compileTFlat fnName tmpBase numSlots fb (.group bodies k) vs.length lblStack nextLbl =
      some (prog, nextLbl'))
    (hchk : checkTFlat allowed (.group bodies k) = true)
    (hmaxS : maxSlotsFlat (.group bodies k) vs.length ≤ tmpBase)
    (hls : LabelEnvRelCT finalPost initRegs ra sp1 tmpBase numSlots R_body src₀ ps₀ tgt₀
      vs ls lblStack)
    (hwp : wpGen (ctAlignedObs .portable) Γ Q (fun _ _ _ _ _ => False)
      (denote Val (ContG LeanQbe.T.CT.LeakTrace) (.group bodies k) vs ls) m64 (src₀ ++ srcPref))
    (hk0 : WP.IsInfixAt prog Host.prog k0)
    (hB : ∀ {ls' : List ((ts : List Ty) × ContG LeanQbe.T.CT.LeakTrace ts)}
        {lblStack' entries : List (Label × Nat)}
        {nl2 : Nat} {cB : Program} {nl3 : Nat},
      compileTBlocks fnName tmpBase numSlots fb bodies vs.length lblStack' entries nl2 =
        some (cB, nl3) →
      checkTBlocks allowed bodies = true →
      LabelEnvRelCT finalPost initRegs ra sp1 tmpBase numSlots R_body src₀ ps₀ tgt₀
        vs ls' lblStack' →
      entries.length = sig.length →
      ∀ k1, WP.IsInfixAt cB Host.prog k1 →
        ClosedG (ctAlignedObs .portable) Γ Q (fun _ _ _ _ _ => False)
          (denoteB Val (ContG LeanQbe.T.CT.LeakTrace) bodies vs ls')
          (mkGroupContsCT finalPost initRegs ra sp1 numSlots R_body src₀ ps₀ tgt₀
            vs sig entries))
    (hK : ∀ {ls' : List ((ts : List Ty) × ContG LeanQbe.T.CT.LeakTrace ts)}
        {lblStack' : List (Label × Nat)} {cK : Program} {nl2 : Nat},
      compileTFlat fnName tmpBase numSlots fb k vs.length lblStack' (nextLbl + sig.length) =
        some (cK, nl2) →
      checkTFlat allowed k = true →
      LabelEnvRelCT finalPost initRegs ra sp1 tmpBase numSlots R_body src₀ ps₀ tgt₀
        vs ls' lblStack' →
      wpGen (ctAlignedObs .portable) Γ Q (fun _ _ _ _ _ => False)
        (denote Val (ContG LeanQbe.T.CT.LeakTrace) k vs ls') m64 (src₀ ++ srcPref) →
      WP.IsInfixAt cK Host.prog k0 →
      Eventually (stepCT .rv32im .zkt Host.exe) finalPost
        ⟨⟨s, Host.addrOf k0⟩, tgt₀ ++ tgtPref⟩) :
    Eventually (stepCT .rv32im .zkt Host.exe) finalPost
      ⟨⟨s, Host.addrOf k0⟩, tgt₀ ++ tgtPref⟩ := by
  simp only [checkTFlat, Bool.and_eq_true] at hchk
  dsimp only [denote, wpGen] at hwp
  simp only [compileTFlat] at hcomp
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
      obtain ⟨hEntLen, hEntDb⟩ := allocBlockLabels_props_ct fnName vs.length nextLbl sig.length
      have hexLbl := compileTBlocks_labels_in_host bodies vs.length lblStack' newEntries nl2
        (k0 + cK.length) hB' hkB
      let Js := mkGroupContsCT finalPost initRegs ra sp1 numSlots R_body src₀ ps₀ tgt₀
        vs sig newEntries
      have hmaxB : maxSlotsBlocks bodies vs.length ≤ tmpBase :=
        Nat.le_trans (Nat.le_max_left _ _) hmaxS
      have hls' : LabelEnvRelCT finalPost initRegs ra sp1 tmpBase numSlots
          R_body src₀ ps₀ tgt₀ vs (pushTup Js ls) lblStack' :=
        labelEnvRelCT_pushGroup hls hEntLen hEntDb hexLbl
          (fun ts hts => Nat.le_trans (maxSlotsBlocks_mem_le_ct bodies vs.length ts hts) hmaxB)
      have hClosed : ClosedG (ctAlignedObs .portable) Γ Q (fun _ _ _ _ _ => False)
          (denoteB Val (ContG LeanQbe.T.CT.LeakTrace) bodies vs (pushTup Js ls)) Js :=
        hB hB' hchk.1.2 hls' hEntLen (k0 + cK.length) hkB
      exact hK hK' hchk.2 hls' (hwp Js hClosed) hkK

/-! ## 3. Mutual Body Compiler CT Soundness (`compileTFlat_ct`, `compileTBlocks_ct`) -/

mutual
/-- **Body Compiler Constant-Time Soundness (`compileTFlat_ct`):**
lifts `wpGen (ctAlignedObs .portable)` over any checked `TFlat rs` term directly to
`Eventually (stepCT .rv32im .zkt Host.exe) (Rv32FnPostCT Q initRegs ra bound R src₀ ps₀ tgt₀)`. -/
theorem compileTFlat_ct [Host]
    {Γ : WpEnvG LeanQbe.T.CT.LeakTrace} {allowed : List SigEntry} {called : List Sym}
    {fnName : Sym} {tmpBase numSlots fb pad calleeBudget bound : Nat}
    {rs : List Ty} {Q : PostG LeanQbe.T.CT.LeakTrace rs}
    {initRegs : RegFile 32} {ra sp1 : BitVec 32} {R : Mem 32 → Prop}
    {src₀ : LeanQbe.T.CT.LeakTrace} {ps₀ : PubState} {tgt₀ : Kraken.RISCV.CT.LeakTrace 32}
    (hraMod : ra.toNat % 4 = 0)
    (hsp1_eq : sp1 = initRegs.get .sp - BitVec.ofNat 32 fb)
    (hsp1_add : sp1 + BitVec.ofInt 32 (fb : Int) = initRegs.get .sp)
    (hsp1_mod16 : sp1.toNat % 16 = 0)
    (hcal_le_sp1 : calleeBudget ≤ sp1.toNat)
    (hfb_eq : 4 * (numSlots + 1) + pad = fb)
    (hbound_eq : fb + calleeBudget = bound)
    (hbound_fit : bound ≤ 2 ^ 32)
    (hcal_fit : calleeBudget ≤ 2 ^ 32)
    (hps₀Sp : ps₀.sp = initRegs.get .sp)
    (hCallees : CallEnvRelCT Γ allowed called calleeBudget) :
    ∀ (tf : TFlat rs) (vs : List ((t : Ty) × Val t))
      (ls : List ((ts : List Ty) × ContG LeanQbe.T.CT.LeakTrace ts))
      (lblStack : List (Label × Nat)) (nextLbl : Nat) {prog : Program} {nextLbl' : Nat},
      compileTFlat fnName tmpBase numSlots fb tf vs.length lblStack nextLbl =
        some (prog, nextLbl') →
      checkTFlat allowed tf = true →
      (∀ g ∈ flatCallees tf, g ∈ called) →
      maxSlotsFlat tf vs.length ≤ tmpBase →
      tmpBase + maxJumpArityFlat tf ≤ numSlots →
      LabelEnvRelCT (Rv32FnPostCT Q initRegs ra bound R src₀ ps₀ tgt₀)
        initRegs ra sp1 tmpBase numSlots
        (Reserve calleeBudget sp1 ⋆ Owned pad (sp1 + BitVec.ofNat 32 (4 * (numSlots + 1))) ⋆ R)
        src₀ ps₀ tgt₀ vs ls lblStack →
      ∀ {s : MachineData 32} {slots : List (BitVec 32)} {m32 : Mem 32} {m64 : Mem 64}
        {ps : PubState} {srcPref : LeanQbe.T.CT.LeakTrace}
        {tgtPref : Kraken.RISCV.CT.LeakTrace 32},
        BodyPubOk sp1 ra ps₀.raStack ps₀.retIdxStack ps s →
        BodyStateOk initRegs ra sp1 numSlots
          (Reserve calleeBudget sp1 ⋆ Owned pad (sp1 + BitVec.ofNat 32 (4 * (numSlots + 1))) ⋆ R)
          s slots m32 m64 →
        SlotEnvRel vs slots →
        PubSteps ps₀ srcPref tgtPref ps →
        wpGen (ctAlignedObs .portable) Γ Q (fun _ _ _ _ _ => False)
          (denote Val (ContG LeanQbe.T.CT.LeakTrace) tf vs ls) m64 (src₀ ++ srcPref) →
        ∀ k0, ps.k = k0 → WP.IsInfixAt prog Host.prog k0 →
          Eventually (stepCT .rv32im .zkt Host.exe)
            (Rv32FnPostCT Q initRegs ra bound R src₀ ps₀ tgt₀)
            ⟨⟨s, Host.addrOf k0⟩, tgt₀ ++ tgtPref⟩
  | .let_ _ k, vs, ls, lblStack, nextLbl, _, _,
      hcomp, hchk, hcalSub, hmaxS, hmaxJ, hls,
      _, _, _, _, _, _, _, hpubOk, hbody, hvs, hsteps, hwp, _, hpsK, hk0 =>
    compileTFlat_let_ct hsp1_mod16 hcomp hchk hmaxS hmaxJ hls hpsK hsteps hpubOk hbody hvs hwp hk0
      fun v hk hkchk hmaxSK hls' hpubOk' hbody' hvs' hsteps' hres k1 hpsK1 hk1 =>
        compileTFlat_ct hraMod hsp1_eq hsp1_add hsp1_mod16 hcal_le_sp1 hfb_eq hbound_eq
          hbound_fit hcal_fit hps₀Sp hCallees k (⟨_, v⟩ :: vs) ls lblStack nextLbl
          (by simpa [List.length_cons] using hk) hkchk hcalSub
          (by simpa [List.length_cons] using hmaxSK) hmaxJ hls'
          hpubOk' hbody' hvs' hsteps' hres k1 hpsK1 hk1
  | .load t _ k, vs, ls, lblStack, nextLbl, _, _,
      hcomp, hchk, hcalSub, hmaxS, hmaxJ, hls,
      _, _, _, _, _, _, _, hpubOk, hbody, hvs, hsteps, hwp, _, hpsK, hk0 =>
    compileTFlat_load_ct hsp1_mod16 hcomp hchk hmaxS hmaxJ hls hpsK hsteps hpubOk hbody hvs hwp hk0
      fun v hk hkchk hls' hpubOk' hbody' hvs' hsteps' hwpK k1 hpsK1 hk1 =>
        compileTFlat_ct hraMod hsp1_eq hsp1_add hsp1_mod16 hcal_le_sp1 hfb_eq hbound_eq
          hbound_fit hcal_fit hps₀Sp hCallees k (⟨t, v⟩ :: vs) ls lblStack nextLbl
          (by simpa [List.length_cons] using hk) hkchk hcalSub
          (by simpa [maxSlotsFlat, List.length_cons] using hmaxS) hmaxJ hls'
          hpubOk' hbody' hvs' hsteps' hwpK k1 hpsK1 hk1
  | .store _ _ k, vs, ls, lblStack, nextLbl, _, _,
      hcomp, hchk, hcalSub, hmaxS, hmaxJ, hls,
      _, _, _, _, _, _, _, hpubOk, hbody, hvs, hsteps, hwp, _, hpsK, hk0 =>
    compileTFlat_store_ct hsp1_mod16 hcomp hchk hpsK hsteps hpubOk hbody hvs hwp hk0
      fun hk hkchk hpubOk' hbody' hsteps' hwpK k1 hpsK1 hk1 =>
        compileTFlat_ct hraMod hsp1_eq hsp1_add hsp1_mod16 hcal_le_sp1 hfb_eq hbound_eq
          hbound_fit hcal_fit hps₀Sp hCallees k vs ls lblStack nextLbl
          hk hkchk hcalSub hmaxS hmaxJ hls hpubOk' hbody' hvs hsteps' hwpK k1 hpsK1 hk1
  | .call _ bs _ k _, vs, ls, lblStack, nextLbl, _, _,
      hcomp, hchk, hcalSub, hmaxS, hmaxJ, hls,
      _, _, _, _, _, _, _, hpubOk, hbody, hvs, hsteps, hwp, _, hpsK, hk0 =>
    compileTFlat_call_ct hsp1_mod16 hcal_le_sp1 hcal_fit hCallees hcomp hchk hcalSub hmaxS hmaxJ
      hls hpsK hsteps hpubOk hbody hvs hwp hk0
      fun rets hk hkchk hls3 hpubOk3 hbody3 hvs3 hsteps3 hwpK k1 hpsK1 hk1 =>
        have hlenPush : (pushTup rets vs).length = vs.length + bs.length := pushTup_length rets vs
        compileTFlat_ct hraMod hsp1_eq hsp1_add hsp1_mod16 hcal_le_sp1 hfb_eq hbound_eq
          hbound_fit hcal_fit hps₀Sp hCallees k (pushTup rets vs) ls lblStack nextLbl
          (by rw [hlenPush]; exact hk) hkchk
          (fun c hc => hcalSub c (List.mem_cons_of_mem _ hc))
          (by rw [hlenPush]; exact hmaxS) hmaxJ hls3
          hpubOk3 hbody3 hvs3 hsteps3 hwpK k1 hpsK1 hk1
  | .jnz _ t e, vs, ls, lblStack, nextLbl, _, _,
      hcomp, hchk, hcalSub, hmaxS, hmaxJ, hls,
      _, _, _, _, _, _, _, hpubOk, hbody, hvs, hsteps, hwp, _, hpsK, hk0 =>
    compileTFlat_jnz_ct hsp1_mod16 hcomp hchk hpsK hsteps hpubOk hbody hvs hwp hk0
      (fun hT hTchk hpubOk1 hbody1 hstepsT hwpT k1 hpsK1 hk1 =>
        compileTFlat_ct hraMod hsp1_eq hsp1_add hsp1_mod16 hcal_le_sp1 hfb_eq hbound_eq
          hbound_fit hcal_fit hps₀Sp hCallees t vs ls lblStack _ hT hTchk
          (fun c hc => hcalSub c (List.mem_append_left _ hc))
          (Nat.le_trans (Nat.le_max_left _ _) hmaxS)
          (Nat.le_trans (Nat.add_le_add_left (Nat.le_max_left _ _) tmpBase) hmaxJ)
          hls hpubOk1 hbody1 hvs hstepsT hwpT k1 hpsK1 hk1)
      (fun hE hEchk hpubOk1 hbody1 hstepsE hwpE k1 hpsK1 hk1 =>
        compileTFlat_ct hraMod hsp1_eq hsp1_add hsp1_mod16 hcal_le_sp1 hfb_eq hbound_eq
          hbound_fit hcal_fit hps₀Sp hCallees e vs ls lblStack (nextLbl + 1) hE hEchk
          (fun c hc => hcalSub c (List.mem_append_right _ hc))
          (Nat.le_trans (Nat.le_max_right _ _) hmaxS)
          (Nat.le_trans (Nat.add_le_add_left (Nat.le_max_right _ _) tmpBase) hmaxJ)
          hls hpubOk1 hbody1 hvs hstepsE hwpE k1 hpsK1 hk1)
  | .jump _ _, _, _, _, _, _, _,
      hcomp, _, _, hmaxS, hmaxJ, hls,
      _, _, _, _, _, _, _, hpubOk, hbody, hvs, hsteps, hwp, _, hpsK, hk0 =>
    compileTFlat_jump_ct hsp1_mod16 hcomp hmaxS hmaxJ hls hpsK hsteps hpubOk hbody hvs hwp hk0
  | .ret _, _, _, _, _, _, _,
      hcomp, _, _, _, _, _,
      _, _, _, _, _, _, _, hpubOk, hbody, hvs, hsteps, hwp, _, hpsK, hk0 =>
    compileTFlat_ret_ct hraMod hsp1_eq hsp1_add hsp1_mod16 hfb_eq hbound_eq hbound_fit hps₀Sp
      hcomp hpsK hsteps hpubOk hbody hvs hwp hk0
  | .exit _ _, _, _, _, _, _, _,
      hcomp, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => by cases hcomp
  | .hlt, _, _, _, _, _, _,
      _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hwp, _, _, _ => False.elim hwp
  | .group (sig := sig) bodies k, vs, _, _, nextLbl, _, _,
      hcomp, hchk, hcalSub, hmaxS, hmaxJ, hls,
      _, _, _, _, _, _, _, hpubOk, hbody, hvs, hsteps, hwp, k0, hpsK, hk0 =>
    compileTFlat_group_ct hcomp hchk hmaxS hls hwp hk0
      (fun hB hBchk hls' hEntLen k1 hk1 =>
        compileTBlocks_ct hraMod hsp1_eq hsp1_add hsp1_mod16 hcal_le_sp1 hfb_eq hbound_eq
          hbound_fit hcal_fit hps₀Sp hCallees bodies vs _ _ _ _ hB hBchk
          (fun c hc => hcalSub c (List.mem_append_left _ hc))
          (Nat.le_trans (Nat.le_max_left _ _) hmaxS)
          (Nat.le_trans (Nat.add_le_add_left (Nat.le_max_left _ _) tmpBase) hmaxJ)
          hls' hEntLen k1 hk1)
      (fun hK hKchk hls' hwpK hkK =>
        compileTFlat_ct hraMod hsp1_eq hsp1_add hsp1_mod16 hcal_le_sp1 hfb_eq hbound_eq
          hbound_fit hcal_fit hps₀Sp hCallees k vs _ _ (nextLbl + sig.length) hK hKchk
          (fun c hc => hcalSub c (List.mem_append_right _ hc))
          (Nat.le_trans (Nat.le_max_right _ _) hmaxS)
          (Nat.le_trans (Nat.add_le_add_left (Nat.le_max_right _ _) tmpBase) hmaxJ)
          hls' hpubOk hbody hvs hsteps hwpK k0 hpsK hkK)
  | .roAddr _ _, _, _, _, _, _, _,
      hcomp, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => by cases hcomp
  | .callTable _ _ _ _ _, _, _, _, _, _, _,
      hcomp, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => by cases hcomp

/-- Mutual companion to `compileTFlat_ct`: establishes `ClosedG (ctAlignedObs .portable)` for the
CT machine continuations `mkGroupContsCT` of every block in a compiled `TBlocks rs sig`. -/
theorem compileTBlocks_ct [Host]
    {Γ : WpEnvG LeanQbe.T.CT.LeakTrace} {allowed : List SigEntry} {called : List Sym}
    {fnName : Sym} {tmpBase numSlots fb pad calleeBudget bound : Nat}
    {rs : List Ty} {Q : PostG LeanQbe.T.CT.LeakTrace rs}
    {initRegs : RegFile 32} {ra sp1 : BitVec 32} {R : Mem 32 → Prop}
    {src₀ : LeanQbe.T.CT.LeakTrace} {ps₀ : PubState} {tgt₀ : Kraken.RISCV.CT.LeakTrace 32}
    (hraMod : ra.toNat % 4 = 0)
    (hsp1_eq : sp1 = initRegs.get .sp - BitVec.ofNat 32 fb)
    (hsp1_add : sp1 + BitVec.ofInt 32 (fb : Int) = initRegs.get .sp)
    (hsp1_mod16 : sp1.toNat % 16 = 0)
    (hcal_le_sp1 : calleeBudget ≤ sp1.toNat)
    (hfb_eq : 4 * (numSlots + 1) + pad = fb)
    (hbound_eq : fb + calleeBudget = bound)
    (hbound_fit : bound ≤ 2 ^ 32)
    (hcal_fit : calleeBudget ≤ 2 ^ 32)
    (hps₀Sp : ps₀.sp = initRegs.get .sp)
    (hCallees : CallEnvRelCT Γ allowed called calleeBudget) :
    ∀ {sig : List (List Ty)} (bs : TBlocks rs sig) (vs : List ((t : Ty) × Val t))
      (ls : List ((ts : List Ty) × ContG LeanQbe.T.CT.LeakTrace ts))
      (lblStack entries : List (Label × Nat))
      (nextLbl : Nat) {prog : Program} {nextLbl' : Nat},
      compileTBlocks fnName tmpBase numSlots fb bs vs.length lblStack entries nextLbl =
        some (prog, nextLbl') →
      checkTBlocks allowed bs = true →
      (∀ g ∈ blocksCallees bs, g ∈ called) →
      maxSlotsBlocks bs vs.length ≤ tmpBase →
      tmpBase + maxJumpArityBlocks bs ≤ numSlots →
      LabelEnvRelCT (Rv32FnPostCT Q initRegs ra bound R src₀ ps₀ tgt₀)
        initRegs ra sp1 tmpBase numSlots
        (Reserve calleeBudget sp1 ⋆ Owned pad (sp1 + BitVec.ofNat 32 (4 * (numSlots + 1))) ⋆ R)
        src₀ ps₀ tgt₀ vs ls lblStack →
      entries.length = sig.length →
      ∀ k0, WP.IsInfixAt prog Host.prog k0 →
        ClosedG (ctAlignedObs .portable) Γ Q (fun _ _ _ _ _ => False)
          (denoteB Val (ContG LeanQbe.T.CT.LeakTrace) bs vs ls)
          (mkGroupContsCT (Rv32FnPostCT Q initRegs ra bound R src₀ ps₀ tgt₀)
            initRegs ra sp1 numSlots
            (Reserve calleeBudget sp1 ⋆
              Owned pad (sp1 + BitVec.ofNat 32 (4 * (numSlots + 1))) ⋆ R)
            src₀ ps₀ tgt₀ vs sig entries)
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
        dsimp only [denoteB, mkGroupContsCT, ClosedG]
        constructor
        · intro xs m64 srcCur hwpB s slots m32 ps srcPref tgtPref kLbl
            hsrc hkLbl' hpsK hsteps hpubOk hbody hpref htup
          have hkEq : k0 = kLbl := (Host.labelsUnique kLbl k0 lbl hkLbl' hkLbl).symm
          subst hkEq; subst hsrc
          rw [Host.label!_eq_addrOf hkLbl]
          apply stepCT_label_with_pub hkLbl hpsK hpubOk.1
          intro hstepLbl hag1
          have hvs' : SlotEnvRel (pushTup xs vs) slots :=
            slotEnvRel_pushTup ((slotEnvRel_iff_prefix vs slots).mpr hpref) htup
          have hls' := labelEnvRelCT_pushTup hls xs
          have hlenPush : (pushTup xs vs).length = vs.length + ts.length := pushTup_length xs vs
          have hsteps' : PubSteps ps₀ srcPref tgtPref { ps with k := k0 + 1 } := by
            simpa using hsteps.trans hstepLbl
          exact compileTFlat_ct hraMod hsp1_eq hsp1_add hsp1_mod16 hcal_le_sp1 hfb_eq
            hbound_eq hbound_fit hcal_fit hps₀Sp hCallees b (pushTup xs vs) ls lblStack nextLbl
            (by rw [hlenPush]; exact hB) hchk.1
            (fun c hc => hcalSub c (List.mem_append_left _ hc))
            (by rw [hlenPush]; exact Nat.le_trans (Nat.le_max_left _ _) hmaxS)
            (Nat.le_trans (Nat.add_le_add_left (Nat.le_max_left _ _) tmpBase) hmaxJ)
            hls' ⟨hag1, hpubOk.2.1, hpubOk.2.2.1, hpubOk.2.2.2⟩
            hbody hvs' hsteps' hwpB (k0 + 1) rfl hkB
        · exact compileTBlocks_ct hraMod hsp1_eq hsp1_add hsp1_mod16 hcal_le_sp1 hfb_eq
            hbound_eq hbound_fit hcal_fit hps₀Sp hCallees bs vs ls lblStack rest nl1 hBs hchk.2
            (fun c hc => hcalSub c (List.mem_append_right _ hc))
            (Nat.le_trans (Nat.le_max_right _ _) hmaxS)
            (Nat.le_trans (Nat.add_le_add_left (Nat.le_max_right _ _) tmpBase) hmaxJ)
            hls (by simp at hEntLen; omega) (k0 + 1 + cB.length) hkBs
end

end BodyCompilerCTProof

/-! ## 4. Single-Function & Acyclic Module Constant-Time Soundness -/

section FunctionAndModuleCTProof

/-- **Single-Function CT Soundness (`compileTFlatFn_ctSpec_aligned`):**
proves `Rv32FnSpecCT` for any compiled `TFlatFn` against `Func.wpGen (ctAlignedObs .portable)`
(covering arbitrary 4-byte-aligned heap stores and internal callees in `CallEnvRelCT`). -/
theorem compileTFlatFn_ctSpec_aligned [Host]
    {Γ : WpEnvG LeanQbe.T.CT.LeakTrace} {allowed : List SigEntry}
    {f : TFlatFn} {codeF : Program} {bound : Nat}
    (hcomp : compileTFlatFn f = some codeF)
    (hchk : checkTFlatFn allowed f = true)
    (hbound_ge : fnFrameBytes f ≤ bound)
    (hCallees : CallEnvRelCT Γ allowed (flatCallees f.body) (bound - fnFrameBytes f))
    (hinfix : (.label f.name :: codeF) <:+: Host.prog) :
    Rv32FnSpecCT f.name
      (Func.wpGen (ctAlignedObs .portable) Γ (denoteFunc (as := f.as) f.body)) bound := by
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
      obtain ⟨kDef, hkDef⟩ := WP.isInfix_iff_exists_isInfixAt.mp hinfix
      obtain ⟨hkLbl, hkBodyAll⟩ := hkDef.cons
      obtain ⟨hk123, hkCode⟩ := WP.IsInfixAt.append hkBodyAll
      obtain ⟨hk12, hkStoreArgs⟩ := WP.IsInfixAt.append hk123
      obtain ⟨hkSubSp, hkSaveRa⟩ := WP.IsInfixAt.append hk12
      intro args m32 m64 Q s ra R src₀ ps₀ tgt₀ kEntry
        hkEntryLbl hps₀K hag₀ hemb hspec hraMod hargs hra hsp16 hbound_sp hdmem
      have hkEq : kEntry = kDef := Host.labelsUnique kEntry kDef f.name hkEntryLbl hkLbl
      subst hkEq
      rw [Host.label!_eq_addrOf hkLbl]
      apply stepCT_label_with_pub hkLbl hps₀K hag₀
      intro hstepLbl hag₀'
      let fb := fnFrameBytes f
      let numSlots := fnNumSlots f
      let tmpBase := fnVarSlots f
      let calleeBudget := bound - fb
      let pad := fb - 4 * (numSlots + 1)
      have hfb_ge : 4 * (numSlots + 1) ≤ fb := by have := fnFrameBytes_ge f; omega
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
      -- Prologue Step 1: `emitAddSpImm .sp .sp (-(fb : Int))`
      have hevSub := emitAddSpImm_sp_ct (-(fb : Int)) (tr := tgt₀) hkSubSp rfl hag₀'
      refine eventually_trans _ _ _ _ hevSub ?_
      rintro ⟨⟨s1, pc1⟩, lk1⟩
        ⟨hpc1, hdmem1, h1, hsp1_s1, ps1, Δ1, hag1, hk1, hspPs1, _, hrasPs1, hretPs1,
          hsteps1, hleak1⟩
      dsimp only at hpc1 hdmem1 h1 hsp1_s1 hag1 hleak1 ⊢
      subst hpc1; subst hleak1
      have hra1 : s1.regs.get .ra = ra := (h1 .ra (by simp)).trans hra
      have hcs1 : ∀ r ∈ calleeSaved, s1.regs.get r = s.regs.get r := fun r hr =>
        h1 r (by simp [sp_not_mem_calleeSaved r hr, t3_not_mem_calleeSaved r hr])
      have hargs1 : Rv32ArgsIn s1.regs args :=
        rv32ValsInRegs_congr
          (fun r hr => h1 r (by simp [argRegs_ne_sp r hr, argRegs_ne_t3 r hr])) hargs
      have hdmem1_slots : s1.dmem =⋆ SlotMem (s1.regs.get .sp) slots0 ⋆
          (Eq m32 ⋆ (Reserve calleeBudget sp1 ⋆
            Owned pad (sp1 + BitVec.ofNat 32 (4 * (numSlots + 1))) ⋆ R)) := by
        rw [hdmem1, hsp1_s1]; rwa [sep_assoc] at hdmem0
      -- Prologue Step 2: `emitStoreSlot .ra numSlots`
      have hevSaveRa := emitStoreSlot_ra_ct numSlots (tr := tgt₀ ++ Δ1) hkSaveRa
        (by rw [hsp1_s1]; exact hsp1_mod4) hdmem1_slots (by omega) hk1 hag1
      refine eventually_trans _ _ _ _ hevSaveRa ?_
      rintro ⟨⟨s2, pc2⟩, lk2⟩
        ⟨hpc2, h2, hdmem2, ps2, Δ2, hag2, hk2, hspPs2, _, hrasPs2, hretPs2,
          hsteps2, hleak2⟩
      dsimp only at hpc2 h2 hdmem2 hag2 hleak2 ⊢
      subst hpc2; subst hleak2
      have hsp2 : s2.regs.get .sp = sp1 := (h2 .sp (by simp)).trans hsp1_s1
      have hcs2 : ∀ r ∈ calleeSaved, s2.regs.get r = s.regs.get r := fun r hr =>
        (h2 r (by simp [t3_not_mem_calleeSaved r hr])).trans (hcs1 r hr)
      have hargs2 : Rv32ArgsIn s2.regs args :=
        rv32ValsInRegs_congr (fun r hr => h2 r (by simp [argRegs_ne_t3 r hr])) hargs1
      let slots1 := slots0.set numSlots ra
      have hdmem2_slots : s2.dmem =⋆ SlotMem (s2.regs.get .sp) slots1 ⋆
          (Eq m32 ⋆ (Reserve calleeBudget sp1 ⋆
            Owned pad (sp1 + BitVec.ofNat 32 (4 * (numSlots + 1))) ⋆ R)) := by
        rw [hsp2]; dsimp only [slots1]; simpa [hsp1_s1, hra1] using hdmem2
      -- Prologue Step 3: `emitStoreRegsToSlots argRegs 0 f.as.length`
      have hkStoreArgs' : WP.IsInfixAt storeArgs Host.prog
          (kEntry + 1 + (emitAddSpImm .sp .sp (-(fb : Int))).length +
            (emitStoreSlot .ra numSlots).length) := by
        simpa [List.length_append, Nat.add_assoc] using hkStoreArgs
      obtain ⟨bSt, hplainSt⟩ := pubPlainSeq_emitStoreRegsToSlots hSt argRegs_ne_ra false
      have hstrSt := isStraightRv32im_emitStoreRegsToSlots hSt
      have hwpSt : ∀ [h : Kraken.RISCV.Host],
          @Program.wp .rv32im h storeArgs
            (fun s3 => ∃ slots2,
              BodyStateOk s.regs ra sp1 numSlots
                (Reserve calleeBudget sp1 ⋆
                  Owned pad (sp1 + BitVec.ofNat 32 (4 * (numSlots + 1))) ⋆ R)
                s3 slots2 m32 m64 ∧
              SlotEnvRel (pushTup args []) slots2)
            (fun _ _ => False) s2 := by
        intro h
        letI : Kraken.RISCV.Host := h
        exact emitStoreRegsToSlots_wp argRegs 0 hSt argRegs_ne_t3
          (by rw [hsp2]; exact hsp1_mod4) hdmem2_slots hargs2
          (by
            have h1' := fnArgs_le_fnVarSlots f
            have h2' := fnVarSlots_le_fnNumSlots f
            simp [slots1, hslen0]; omega)
          fun r3 dmem3 slots2 h3 hdmem3 hlen2 _ hhi2 htup2 => by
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
                (Reserve calleeBudget sp1 ⋆
                  Owned pad (sp1 + BitVec.ofNat 32 (4 * (numSlots + 1))) ⋆ R)
                { s with regs := r3, dmem := dmem3 } slots2 m32 m64 := by
              refine ⟨hsp3, hcs3, hslen2, hra2_slot, hemb, ?_⟩
              rw [hsp2] at hdmem3; rwa [← sep_assoc] at hdmem3
            have hvs3 : SlotEnvRel (pushTup args []) slots2 :=
              slotEnvRel_pushTup ⟨Nat.zero_le _, fun _ h => nomatch h⟩ htup2
            exact ⟨slots2, hbody3, hvs3⟩
      have hevSt := stepCT_of_wp_pubPlainSeq (tr := (tgt₀ ++ Δ1) ++ Δ2) hplainSt hstrSt.2.2
        hkStoreArgs' hwpSt hk2 hag2 (fun h => by cases h)
      refine eventually_trans _ _ _ _ hevSt ?_
      rintro ⟨⟨s3, pc3⟩, lk3⟩
        ⟨hpc3, ⟨slots2, hbody3, hvs3⟩, ps3, Δ3, hag3, hk3, hspPs3, _, hrasPs3, hretPs3, _,
          hsteps3, hleak3⟩
      dsimp only at hpc3 hbody3 hvs3 hag3 hleak3 ⊢
      subst hpc3; subst hleak3
      have hls3 : LabelEnvRelCT (Rv32FnPostCT Q s.regs ra bound R src₀ ps₀ tgt₀)
          s.regs ra sp1 tmpBase numSlots
          (Reserve calleeBudget sp1 ⋆ Owned pad (sp1 + BitVec.ofNat 32 (4 * (numSlots + 1))) ⋆ R)
          src₀ ps₀ tgt₀ (pushTup args []) [] [] :=
        ⟨rfl, fun _ h => nomatch h⟩
      have hlenArgs : (pushTup args []).length = f.as.length := by
        simpa using pushTup_length args []
      have hkCode' : WP.IsInfixAt codeBody Host.prog
          (kEntry + 1 + (emitAddSpImm .sp .sp (-(fb : Int))).length +
            (emitStoreSlot .ra numSlots).length + storeArgs.length) := by
        simpa [List.length_append, Nat.add_assoc] using hkCode
      have hpubOk3 : BodyPubOk sp1 ra ps₀.raStack ps₀.retIdxStack ps3 s3 := by
        refine ⟨hag3, ?_, ?_, hretPs3.trans (hretPs2.trans hretPs1)⟩
        · rw [hspPs3, hspPs2, hspPs1]; dsimp only [sp1]; rw [← hag₀.2.1]
        · rw [hrasPs3, hrasPs2, hrasPs1]
          have hraPs1 : ps1.raReg = ra := hag1.2.2.1.symm.trans hra1
          rw [hraPs1]
      have htgtEq : ((tgt₀ ++ Δ1) ++ Δ2) ++ Δ3 = tgt₀ ++ (Δ1 ++ Δ2 ++ Δ3) := by
        simp [List.append_assoc]
      rw [htgtEq]
      have hstepsPro : PubSteps ps₀ [] (Δ1 ++ Δ2 ++ Δ3) ps3 := by
        simpa [List.append_assoc] using
          ((hstepLbl.trans hsteps1).trans hsteps2).trans hsteps3
      exact compileTFlat_ct hraMod hsp1_eq hsp1_add hsp1_mod16 hcal_le_sp1 hfb_eq
        hbound_eq hbound_fit hcal_fit hag₀.2.1.symm hCallees f.body (pushTup args []) [] [] 0
        (by rw [hlenArgs]; exact hBd) hbodyChk (fun _ h => h)
        (by rw [hlenArgs]; exact Nat.le_refl _) (Nat.le_refl _)
        hls3 hpubOk3 hbody3 hvs3 hstepsPro
        (by simpa [Func.wpGen, denoteFunc] using hspec) _ hk3 hkCode'

/-- **Single-Function CT Soundness (`compileTFlatFn_ctSpec`):**
store-free specialization of `compileTFlatFn_ctSpec_aligned` against `Func.wpCt .portable`. -/
theorem compileTFlatFn_ctSpec [Host]
    {Γ : WpEnvG LeanQbe.T.CT.LeakTrace} {allowed : List SigEntry}
    {f : TFlatFn} {codeF : Program} {bound : Nat}
    (hcomp : compileTFlatFn f = some codeF)
    (hchk : checkTFlatFn allowed f = true)
    (hns : noStoresFlat f.body = true)
    (hbound_ge : fnFrameBytes f ≤ bound)
    (hCallees : CallEnvRelCT Γ allowed (flatCallees f.body) (bound - fnFrameBytes f))
    (hinfix : (.label f.name :: codeF) <:+: Host.prog) :
    Rv32FnSpecCT f.name (Func.wpCt .portable Γ (denoteFunc (as := f.as) f.body)) bound := by
  intro args m32 m64 Q s ra R src₀ ps₀ tgt₀ kEntry
    hkEntryLbl hps₀K hag₀ hemb hspec hraMod hargs hra hsp16 hbound_sp hdmem
  exact compileTFlatFn_ctSpec_aligned hcomp hchk hbound_ge hCallees hinfix
    args m32 m64 Q s ra R src₀ ps₀ tgt₀ kEntry hkEntryLbl hps₀K hag₀ hemb
    (func_wpCtAligned_of_noStores .portable hns hspec)
    hraMod hargs hra hsp16 hbound_sp hdmem

private theorem eq_of_mem_nodup_name_ct :
    ∀ {fns : List TFlatFn}, (fns.map TFlatFn.name).Nodup →
      ∀ {f g : TFlatFn}, f ∈ fns → g ∈ fns → f.name = g.name → f = g
  | [], _, _, _, hf, _, _ => nomatch hf
  | _ :: _, hnd, f, g, hf, hg, hname => by
    simp only [List.map_cons, List.nodup_cons, List.mem_map, not_exists, not_and] at hnd
    rcases List.mem_cons.mp hf with rfl | hf' <;> rcases List.mem_cons.mp hg with rfl | hg'
    · rfl
    · exact absurd hname.symm (hnd.1 g hg')
    · exact absurd hname (hnd.1 f hf')
    · exact eq_of_mem_nodup_name_ct hnd.2 hf' hg' hname

private theorem findFlatFn_name_eq_ct :
    ∀ {fns : List TFlatFn} {g : Sym} {callee : TFlatFn},
      findFlatFn fns g = some callee → callee.name = g
  | [], _, _, h => by cases h
  | _ :: _, _, _, h => by
    simp only [findFlatFn] at h
    split at h
    · next heq => simp only [Option.some.injEq] at h; subst h; exact beq_iff_eq.mp heq
    · exact findFlatFn_name_eq_ct h

private theorem compileTFlatModule_ctSpec_aux [Host]
    {Γ : WpEnvG LeanQbe.T.CT.LeakTrace} {fns : List TFlatFn}
    (hchkMod : checkTFlatModule fns = true)
    (hModSpec : ∀ f ∈ fns, ∀ xs m tr Q X,
      Γ.call f.name f.as f.rs xs m tr Q X →
        Func.wpGen (ctAlignedObs .portable) Γ (denoteFunc f.body) xs m tr Q X)
    (hHostOk : ∀ f ∈ fns, flatCallees f.body ≠ [] → Rv32HostOk) :
    ∀ (seen rest : List TFlatFn) {codeRest : Program},
      fns = seen ++ rest →
      checkTFlatFnsAcyclic (seen.map fun h => (h.name, h.as, h.rs)) rest = true →
      compileTFlatModule rest = some codeRest →
      codeRest <:+: Host.prog →
      (∀ h ∈ seen,
        (∃ (kH : Nat), Host.prog[kH]? = some (.label h.name)) ∧
        Rv32FnSpecCT h.name (Γ.call h.name h.as h.rs) (fnStackBound fns h)) →
      ∀ f ∈ fns, Rv32FnSpecCT f.name (Γ.call f.name f.as f.rs) (fnStackBound fns f)
  | seen, [], _, hsplit, _, _, _, hSeen => by
    intro f hf
    rw [hsplit, List.append_nil] at hf
    exact (hSeen f hf).2
  | seen, f :: rest, _, hsplit, hacyc, hcomp, hinfix, hSeen => by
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
        obtain ⟨kF, hkF⟩ := WP.isInfix_iff_exists_isInfixAt.mp hinfixF
        have hCallees : CallEnvRelCT Γ (seen.map fun h => (h.name, h.as, h.rs))
            (flatCallees f.body) (fnStackBound fns f - fnFrameBytes f) := by
          intro g as bs hmemAllow hgCalled
          rw [List.mem_map] at hmemAllow
          obtain ⟨h, hhSeen, hsigEq⟩ := hmemAllow
          simp only [Prod.mk.injEq] at hsigEq
          rcases hsigEq with ⟨hnameEq, hasEq, hrsEq⟩
          have hneEmpty : flatCallees f.body ≠ [] := fun he => by
            rw [he] at hgCalled; cases hgCalled
          obtain ⟨hexLblH, hspecH⟩ := hSeen h hhSeen
          refine ⟨hHostOk f hfMem hneEmpty, hnameEq ▸ hexLblH, ?_⟩
          obtain ⟨callee, hcalMem, hfind, hboundLe⟩ := fnStackBound_callee_le hchkMod hfMem hgCalled
          have hhFns : h ∈ fns := by rw [hsplit]; exact List.mem_append_left _ hhSeen
          have hcalEq : callee = h :=
            eq_of_mem_nodup_name_ct hnd hcalMem hhFns
              ((findFlatFn_name_eq_ct hfind).trans hnameEq.symm)
          subst hcalEq; subst hnameEq; subst hasEq; subst hrsEq
          exact ⟨fnStackBound fns callee, by omega, hspecH⟩
        have hfSpecAligned :
            Rv32FnSpecCT f.name
              (Func.wpGen (ctAlignedObs .portable) Γ (denoteFunc f.body))
              (fnStackBound fns f) :=
          compileTFlatFn_ctSpec_aligned hfComp hacyc.1 (fnFrameBytes_le_fnStackBound fns f)
            hCallees hinfixF
        have hfSpec : Rv32FnSpecCT f.name (Γ.call f.name f.as f.rs) (fnStackBound fns f) := by
          intro args m32 m64 Q s ra R src₀ ps₀ tgt₀ kEntry
            hkEntryLbl hps₀K hag₀ hemb hspec hraMod hargs hra hsp16 hbound_sp hdmem
          exact hfSpecAligned args m32 m64 Q s ra R src₀ ps₀ tgt₀ kEntry
            hkEntryLbl hps₀K hag₀ hemb (hModSpec f hfMem args m64 src₀ Q _ hspec)
            hraMod hargs hra hsp16 hbound_sp hdmem
        have hacycNext :
            checkTFlatFnsAcyclic ((seen ++ [f]).map fun h => (h.name, h.as, h.rs)) rest = true := by
          simpa [List.map_append] using hacyc.2
        have hSeenNext : ∀ h ∈ seen ++ [f],
            (∃ (kH : Nat), Host.prog[kH]? = some (.label h.name)) ∧
            Rv32FnSpecCT h.name (Γ.call h.name h.as h.rs) (fnStackBound fns h) := by
          intro h hh
          simp only [List.mem_append, List.mem_singleton] at hh
          rcases hh with hh' | rfl
          · exact hSeen h hh'
          · exact ⟨⟨kF, hkF.cons.1⟩, hfSpec⟩
        exact compileTFlatModule_ctSpec_aux hchkMod hModSpec hHostOk (seen ++ [f]) rest
          (by rw [hsplit]; simp [List.append_assoc]) hacycNext hrComp hinfixTail hSeenNext

/-- **Acyclic Module CT Soundness — Aligned-Store General Form
(`compileTFlatModule_ctSpec_aligned`):**
proves `Rv32FnSpecCT` for EVERY function in a checked acyclic module `fns : List TFlatFn`
against `Func.wpGen (ctAlignedObs .portable)`. -/
theorem compileTFlatModule_ctSpec_aligned [Host]
    {Γ : WpEnvG LeanQbe.T.CT.LeakTrace} {fns : List TFlatFn} {prog : Program}
    (hchk : checkTFlatModule fns = true)
    (hcomp : compileTFlatModule fns = some prog)
    (hinfix : prog <:+: Host.prog)
    (hHostOk : Rv32HostOk)
    (hModSpec : ∀ f ∈ fns, ∀ xs m tr Q X,
      Γ.call f.name f.as f.rs xs m tr Q X →
        Func.wpGen (ctAlignedObs .portable) Γ (denoteFunc f.body) xs m tr Q X) :
    ∀ f ∈ fns, Rv32FnSpecCT f.name (Γ.call f.name f.as f.rs) (fnStackBound fns f) := by
  have hacyc : checkTFlatFnsAcyclic [] fns = true := by
    have h := hchk; simp only [checkTFlatModule, Bool.and_eq_true] at h; exact h.2
  exact compileTFlatModule_ctSpec_aux hchk hModSpec (fun _ _ _ => hHostOk)
    [] fns rfl hacyc hcomp hinfix (fun _ h => nomatch h)

/-- **Acyclic Module CT Soundness (`compileTFlatModule_ctSpec`):**
proves `Rv32FnSpecCT` for EVERY function in a checked acyclic store-free module `fns` against
`Func.wpCt .portable`. -/
theorem compileTFlatModule_ctSpec [Host]
    {Γ : WpEnvG LeanQbe.T.CT.LeakTrace} {fns : List TFlatFn} {prog : Program}
    (hchk : checkTFlatModule fns = true)
    (hns : fns.all (fun f => noStoresFlat f.body) = true)
    (hcomp : compileTFlatModule fns = some prog)
    (hinfix : prog <:+: Host.prog)
    (hHostOk : Rv32HostOk)
    (hModSpec : ∀ f ∈ fns, ∀ xs m tr Q X,
      Γ.call f.name f.as f.rs xs m tr Q X →
        Func.wpCt .portable Γ (denoteFunc f.body) xs m tr Q X) :
    ∀ f ∈ fns, Rv32FnSpecCT f.name (Γ.call f.name f.as f.rs) (fnStackBound fns f) := by
  rw [List.all_eq_true] at hns
  exact compileTFlatModule_ctSpec_aligned hchk hcomp hinfix hHostOk
    (fun f hf xs m tr Q X hg =>
      func_wpCtAligned_of_noStores .portable (hns f hf) (hModSpec f hf xs m tr Q X hg))

end FunctionAndModuleCTProof

/-! ## 5. Axiom Hygiene Verification (`<= std3`) -/

/-- info: 'LeanQbe.T.Rv32.compileTFlat_ct' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms compileTFlat_ct

/-- info: 'LeanQbe.T.Rv32.compileTFlatFn_ctSpec_aligned' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms compileTFlatFn_ctSpec_aligned

/-- info: 'LeanQbe.T.Rv32.compileTFlatModule_ctSpec' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms compileTFlatModule_ctSpec

end LeanQbe.T.Rv32
