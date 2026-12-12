/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.FastInterp.RB64.Isa
public import LeanQbe.T.FastInterp.RB64.Sem
public import LeanQbe.T.FastInterp.RB64.Live
public import LeanQbe.T.FastInterp.RB64.SlotAllocCopyProp
public import LeanQbe.T.FastInterp.RB64.SlotAlloc
public import LeanQbe.T.FastInterp.RB64.ProgPassSim
public import LeanQbe.T.FastInterp.RB64.SlotAllocCertLemmas
public import LeanQbe.T.FastInterp.RB64.SlotAllocSpecLemmas

/-!
# Base Soundness & Call/Skip/Ret Step Lemmas for Native RB64 `SlotAlloc`

Split leaf of `RB64.SlotAllocLemmas` (`<= std3`, `0` `FastInterp.Instr`/`CallBank` imports):
1. `slotAlloc_wf`, `slotAlloc_closed`, `slotAlloc_fn_spec`, `slotAlloc_findFn`,
   `slotAlloc_callTables`, `slotAlloc_roBase`, `slotAlloc_sameStackMeta`.
2. `SACtx` + `SavedCert` + `LocalCert` + `step_sim_{skip,call,callTable,callInd,ret}`.
-/

set_option autoImplicit false

namespace LeanQbe.T.FastInterp.RB64

open LeanQbe.T
open LeanQbe.T.FastInterp

private theorem none_ne_some_absurd {α : Type _} {x : α} {P : Prop}
    (h : (none : Option α) = some x) : P := by cases h

public theorem mem_instrSuccs_fallthrough {entry n k : Nat} {ins : Instr}
    (hnt : ins.isTerminator = false) (hk1 : k + 1 < n) :
    k + 1 ∈ instrSuccs entry n k ins := by
  unfold instrSuccs; rw [hnt]; cases ins.tgt? <;> simp [hk1]

private theorem isCopyInstr_inv {ins : Instr} {d a : Slot}
    (h : isCopyInstr ins = some (d, a)) : ins = .core (.mov d a) := by
  cases ins with
  | core c => cases c <;> first | (cases h; rfl) | exact none_ne_some_absurd h
  | opt _ | amode _ | fbr _ => exact none_ne_some_absurd h

public theorem instrCallInfo?_inv {ins : Instr} {f : UInt32} {ab rb : Slot}
    (h : instrCallInfo? ins = some (f, ab, rb)) : ins = .core (.bcall f ab rb) := by
  cases ins with
  | core c => cases c <;> first | (cases h; rfl) | exact none_ne_some_absurd h
  | opt _ | amode _ | fbr _ => exact none_ne_some_absurd h

public theorem instrCallTableInfo?_inv {ins : Instr}
    {ti : UInt32} {ix ab rb : Slot} {ar rc : UInt16}
    (h : instrCallTableInfo? ins = some (ti, ix, ab, rb, ar, rc)) :
    ins = .core (.bcallt ti ix ab rb ar rc) := by
  cases ins with
  | core c => cases c <;> first | (cases h; rfl) | exact none_ne_some_absurd h
  | opt _ | amode _ | fbr _ => exact none_ne_some_absurd h

public theorem instrCallIndInfo?_inv {ins : Instr}
    {ptr ab rb : Slot} {ar rc : UInt16}
    (h : instrCallIndInfo? ins = some (ptr, ab, rb, ar, rc)) :
    ins = .core (.bcalli ptr ab rb ar rc) := by
  cases ins with
  | core c => cases c <;> first | (cases h; rfl) | exact none_ne_some_absurd h
  | opt _ | amode _ | fbr _ => exact none_ne_some_absurd h

public theorem tgt_some_def0_none {ins : Instr} {tgt : UInt32} {sd0 : Slot}
    (htq : ins.tgt? = some tgt) (hd0 : instrDef0? ins = some sd0)
    (hinc : isIncjlt? ins = none) : False := by
  cases ins with
  | core c =>
    dsimp only [Instr.tgt?, CoreOp.tgt?, instrDef0?, CoreOp.def0?] at htq hd0
    cases c <;> first | exact none_ne_some_absurd hd0 | exact none_ne_some_absurd htq
  | opt o => cases o <;> exact none_ne_some_absurd htq
  | amode a => cases a <;> exact none_ne_some_absurd htq
  | fbr f =>
    dsimp only [instrDef0?, FbrOp.def0?, isIncjlt?] at hd0 hinc
    cases f <;> first | (cases hinc; done) | exact none_ne_some_absurd hd0

/-! ## 1. Validator Extraction, `slotAlloc_wf`, `slotAlloc_closed`, & `slotAlloc_fn_spec` -/

/-- Deterministic color map chosen for `fn` inside `buildAllSlotFns`. -/
@[expose] public def chosenCmap (P : Prog) (fn : FnInfo) : Array (Array Slot) :=
  let slice := extractSlice P.code fn
  match chooseSlotFn P.fns fn slice (computeLiveHints P.fns fn slice) with
  | some (out, _) => out.cmap
  | none => #[]

/-- Per-function validated invariants carried by each `FnSliceBuild` from `buildAllSlotFns`. -/
public structure SlotBuildOk (P : Prog) (b : FnSliceBuild) : Prop where
  live_ok : checkFnLive P.fns b.fn (extractSlice P.code b.fn)
    (computeLiveHints P.fns b.fn (extractSlice P.code b.fn)) = true
  alloc_ok : checkFnSlotAlloc P.fns b.fn b.newNumSlots (extractSlice P.code b.fn)
    (computeLiveHints P.fns b.fn (extractSlice P.code b.fn))
    (chosenCmap P b.fn) b.pre b.pcMap = true

private theorem chooseSlotFn_ok {fns : Array FnInfo} {fn : FnInfo} {slice : Array Instr}
    {liveIn : Array (Array Bool)} {out : AllocOut} {chg : Bool}
    (h : chooseSlotFn fns fn slice liveIn = some (out, chg)) :
    checkFnSlotAlloc fns fn out.newNumSlots slice liveIn out.cmap out.pre out.pcMap = true := by
  unfold chooseSlotFn at h; dsimp only at h
  cases ha : allocFn fns fn slice liveIn with
  | none =>
    rw [ha] at h; dsimp only at h
    split at h
    · next hchk => cases h; exact hchk
    · cases h
  | some cand =>
    rw [ha] at h; dsimp only at h
    split at h
    · next hchk => cases h; exact hchk
    · split at h
      · next hchkId => cases h; exact hchkId
      · cases h

private theorem buildAllSlotFns_aux (P : Prog) (i : Nat) (acc : Array FnSliceBuild)
    (tot : Nat) (anyChg : Bool) (builds : Array FnSliceBuild) (totOut : Nat)
    (hi_le : i ≤ P.fns.size) (hacc_sz : acc.size = i)
    (hacc_ok : ∀ (k : Nat) (hk : k < i),
      let b := acc[k]'(hacc_sz ▸ hk)
      b.fn = P.fns[k]'(Nat.lt_of_lt_of_le hk hi_le) ∧ SlotBuildOk P b)
    (htot : tot = acc.foldl (fun s b => s + b.pre.size) 0)
    (hres : buildAllSlotFns P i acc tot anyChg = some (builds, totOut)) :
    ∃ (hbsz : builds.size = P.fns.size), totOut < 2 ^ 32 ∧
      totOut = builds.foldl (fun s b => s + b.pre.size) 0 ∧
      (∀ (k : Nat) (hk : k < P.fns.size),
        let b := builds[k]'(hbsz ▸ hk)
        b.fn = P.fns[k] ∧ SlotBuildOk P b) := by
  unfold buildAllSlotFns at hres
  split at hres
  · next hi =>
    dsimp only at hres; split at hres
    · cases hres
    · next hlive =>
      have hlive' : checkFnLive P.fns P.fns[i] (extractSlice P.code P.fns[i])
          (computeLiveHints P.fns P.fns[i] (extractSlice P.code P.fns[i])) = true := by
        simpa using hlive
      cases hch : chooseSlotFn P.fns P.fns[i] (extractSlice P.code P.fns[i])
          (computeLiveHints P.fns P.fns[i] (extractSlice P.code P.fns[i])) with
      | none => rw [hch] at hres; cases hres
      | some pair =>
        rcases pair with ⟨out, chg⟩; rw [hch] at hres; dsimp only at hres
        have hcm : chosenCmap P P.fns[i] = out.cmap := by simp [chosenCmap, hch]
        let nb : FnSliceBuild := ⟨P.fns[i], out.newNumSlots, out.pre, out.pcMap⟩
        refine buildAllSlotFns_aux P (i + 1) (acc.push nb) (tot + nb.pre.size) (anyChg || chg)
          builds totOut (by omega) (by simp [hacc_sz]) ?_ (by rw [Array.foldl_push, htot]) hres
        intro k hk
        rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | hkEq
        · simpa [Array.getElem_push_lt (by omega : k < acc.size)] using hacc_ok k hlt
        · subst k
          have hget : (acc.push nb)[i]'(by simp [hacc_sz]) = nb := by
            simpa [hacc_sz] using (Array.getElem_push_eq (xs := acc) (x := nb))
          rw [hget]; exact ⟨rfl, ⟨hlive', by simpa [nb, hcm] using chooseSlotFn_ok hch⟩⟩
  · next hge =>
    have hi_eq : i = P.fns.size := by omega
    split at hres
    · next hcond =>
      rcases hres with ⟨rfl, rfl⟩
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
      exact ⟨by omega, hcond.2, htot, fun k hk => by simpa [hi_eq] using hacc_ok k (by omega)⟩
    · cases hres
  termination_by P.fns.size - i

public theorem buildAllSlotFns_inv {P : Prog} {builds : Array FnSliceBuild} {tot : Nat}
    (h : buildAllSlotFns P 0 #[] 0 false = some (builds, tot)) :
    ∃ (hbsz : builds.size = P.fns.size), tot < 2 ^ 32 ∧
      tot = builds.foldl (fun s b => s + b.pre.size) 0 ∧
      (∀ (k : Nat) (hk : k < P.fns.size),
        let b := builds[k]'(hbsz ▸ hk)
        b.fn = P.fns[k] ∧ SlotBuildOk P b) :=
  buildAllSlotFns_aux P 0 #[] 0 false builds tot (Nat.zero_le _) rfl
    (fun _ hk => absurd hk (Nat.not_lt_zero _)) rfl h

/-- `RB64.slotAlloc` preserves `Prog.wf`. -/
public theorem slotAlloc_wf (P : Prog) (hwf : P.wf = true) : (slotAlloc P).wf = true := by
  unfold slotAlloc
  split
  · exact hwf
  · cases hb : buildAllSlotFns P 0 #[] 0 false with
    | none => exact hwf
    | some pair =>
      rcases pair with ⟨builds, tot⟩
      obtain ⟨hbsz, htotLt, htotEq, hok⟩ := buildAllSlotFns_inv hb
      refine emitAllSlices_wf hwf builds P.callTables hbsz (htotEq ▸ htotLt)
        (fun k hk => (hok k hk).1) ?_
      intro k hk
      obtain ⟨hfn, _, halloc⟩ := hok k hk
      obtain ⟨_, hpos, har, _, _, _, _, hcm, _, hpre, _⟩ := checkFnSlotAlloc_props halloc
      rw [hfn] at har hcm hpre
      refine ⟨hpos, har, fun j hj => ?_⟩
      obtain ⟨hjwf, hjtgt⟩ := hpre j hj
      rw [array_getD_of_lt _ j .trap hj] at hjwf hjtgt
      refine ⟨hjwf, fun tgt htgt => ?_⟩
      obtain ⟨hlo, hhi⟩ := hjtgt tgt htgt
      have hsz : (extractSlice P.code P.fns[k]).size = P.fns[k].codeLen.toNat :=
        extractSlice_size P.code P.fns[k]
      exact ⟨hlo, hsz ▸ hhi, (hcm (tgt.toNat - P.fns[k].entry.toNat) hhi).1⟩

/-- `RB64.slotAlloc` preserves `Prog.closed`. -/
public theorem slotAlloc_closed (P : Prog) (hcl : P.closed = true) :
    (slotAlloc P).closed = true := by
  unfold slotAlloc
  split
  · exact hcl
  · cases hb : buildAllSlotFns P 0 #[] 0 false with
    | none => exact hcl
    | some pair =>
      rcases pair with ⟨builds, tot⟩
      obtain ⟨hbsz, htotLt, htotEq, hok⟩ := buildAllSlotFns_inv hb
      refine emitAllSlices_closed P.fnNames builds P.callTables (htotEq ▸ htotLt) ?_ ?_
      · intro k hk
        exact (checkFnSlotAlloc_props (hok k (hbsz ▸ hk)).2.alloc_ok).2.1
      · intro k hk
        exact (checkFnSlotAlloc_props (hok k (hbsz ▸ hk)).2.alloc_ok).2.2.2.2.2.2.1

/-- `RB64.slotAlloc` preserves function names, entry lookup, arity, and return count. -/
public theorem slotAlloc_fn_spec (P : Prog) (name : String) {idx : Nat} {fn : FnInfo}
    (hfind : P.findFn name = some idx) (hfn : P.fns[idx]? = some fn) :
    let P' := slotAlloc P
    P'.findFn name = some idx ∧
    ∃ fn', P'.fns[idx]? = some fn' ∧ fn'.arity = fn.arity ∧ fn'.retCount = fn.retCount := by
  have hlt : idx < P.fns.size := by
    rcases Nat.lt_or_ge idx P.fns.size with h | h
    · exact h
    · rw [Array.getElem?_eq_none h] at hfn; cases hfn
  have hfn_eq : P.fns[idx] = fn := by
    rw [Array.getElem?_eq_getElem hlt] at hfn; exact Option.some.inj hfn
  dsimp only; unfold slotAlloc
  split
  · exact ⟨hfind, fn, hfn, rfl, rfl⟩
  · cases hb : buildAllSlotFns P 0 #[] 0 false with
    | none => exact ⟨hfind, fn, hfn, rfl, rfl⟩
    | some pair =>
      rcases pair with ⟨builds, tot⟩
      obtain ⟨hbsz, _, _, hok⟩ := buildAllSlotFns_inv hb
      obtain ⟨hnames, _, _, hfget', _, _⟩ := emitAllSlices_spec P.fnNames builds P.callTables
      have hfind' :
          (Prog.copyStackMeta P (emitAllSlices P.fnNames builds 0 0 #[] #[] P.callTables)).findFn
            name = some idx := by
        unfold Prog.findFn Prog.copyStackMeta; dsimp only; rw [hnames]; exact hfind
      have hget' := hfget' idx (hbsz ▸ hlt)
      refine ⟨hfind', _, hget', ?_, ?_⟩
      · dsimp only; rw [(hok idx hlt).1, hfn_eq]
      · dsimp only; rw [(hok idx hlt).1, hfn_eq]

/-- `RB64.slotAlloc` preserves `Prog.findFn`. -/
public theorem slotAlloc_findFn (P : Prog) (name : String) :
    (slotAlloc P).findFn name = P.findFn name := by
  unfold slotAlloc
  split
  · rfl
  · cases hb : buildAllSlotFns P 0 #[] 0 false with
    | none => rfl
    | some pair =>
      rcases pair with ⟨builds, _⟩
      obtain ⟨hnames, _, _, _, _, _⟩ := emitAllSlices_spec P.fnNames builds P.callTables
      unfold Prog.findFn Prog.copyStackMeta; dsimp only; rw [hnames]

/-- `RB64.slotAlloc` preserves `Prog.callTables`. -/
public theorem slotAlloc_callTables (P : Prog) : (slotAlloc P).callTables = P.callTables := by
  unfold slotAlloc
  split
  · rfl
  · cases hb : buildAllSlotFns P 0 #[] 0 false with
    | none => rfl
    | some pair =>
      rcases pair with ⟨builds, _⟩
      exact (emitAllSlices_spec P.fnNames builds P.callTables).2.2.2.2.2

/-- `RB64.slotAlloc` preserves `Prog.roBase`. -/
public theorem slotAlloc_roBase (P : Prog) : (slotAlloc P).roBase = P.roBase := by
  unfold slotAlloc
  split
  · rfl
  · cases hb : buildAllSlotFns P 0 #[] 0 false with
    | none => rfl
    | some pair => rfl

/-- `RB64.slotAlloc` preserves stack-slab metadata (`SameStackMeta`). -/
public theorem slotAlloc_sameStackMeta (P : Prog) : SameStackMeta P (slotAlloc P) := by
  unfold slotAlloc
  split
  · exact sameStackMeta_refl P
  · cases hb : buildAllSlotFns P 0 #[] 0 false with
    | none => exact sameStackMeta_refl P
    | some pair =>
      rcases pair with ⟨builds, tot⟩
      obtain ⟨hbsz, htotLt, htotEq, hok⟩ := buildAllSlotFns_inv hb
      have hspec := emitAllSlices_spec P.fnNames builds P.callTables
      have hcontig : checkFnContig
          (emitAllSlices P.fnNames builds 0 0 #[] #[] P.callTables).fns = true :=
        emitAllSlices_checkFnContig P.fnNames builds P.callTables (htotEq ▸ htotLt)
          (fun k hk => (checkFnSlotAlloc_props (hok k (hbsz ▸ hk)).2.alloc_ok).2.1)
      exact sameStackMeta_of_gated (hspec.2.1.trans hbsz) hcontig rfl rfl

/-! ## 2. `SACtx` Invariants & Entry / Return Transfer -/

/-- Context packaging a successful `buildAllSlotFns` run for `ProgSimSpec`. -/
public structure SACtx (P : Prog) where
  builds : Array FnSliceBuild
  tot : Nat
  hwf : P.wf = true
  hcl : P.closed = true
  hpos : 0 < P.fns.size
  hb : buildAllSlotFns P 0 #[] 0 false = some (builds, tot)

@[expose] public def SACtx.P' {P : Prog} (ctx : SACtx P) : Prog :=
  Prog.copyStackMeta P (emitAllSlices P.fnNames ctx.builds 0 0 #[] #[] P.callTables)

@[expose] public def SACtx.slice {P : Prog} (_ctx : SACtx P) {idx : Nat} (h : idx < P.fns.size) :
    Array Instr :=
  extractSlice P.code P.fns[idx]

@[expose] public def SACtx.liveIn {P : Prog} (ctx : SACtx P) {idx : Nat} (h : idx < P.fns.size) :
    Array (Array Bool) :=
  computeLiveHints P.fns P.fns[idx] (ctx.slice h)

@[expose] public def SACtx.cmap {P : Prog} (_ctx : SACtx P) {idx : Nat} (h : idx < P.fns.size) :
    Array (Array Slot) :=
  chosenCmap P P.fns[idx]

@[expose] public def SACtx.b {P : Prog} (ctx : SACtx P) {idx : Nat} (h : idx < P.fns.size) :
    FnSliceBuild :=
  ctx.builds[idx]'((buildAllSlotFns_inv ctx.hb).1 ▸ h)

@[expose] public def SACtx.cert {P : Prog} (ctx : SACtx P) {idx : Nat} (h : idx < P.fns.size) :
    CopyPropCert :=
  computeCopyPropCert P.fns P.fns[idx] { P.fns[idx] with numSlots := (ctx.b h).newNumSlots }
    (ctx.slice h) (ctx.b h).pre (ctx.liveIn h) (ctx.cmap h) (ctx.b h).pcMap

/-- Saved caller-frame invariant across a `bcall` returning `curRet` words into `(rb, rb')`. -/
public structure SavedCert {P : Prog} (ctx : SACtx P) (idx : Nat) (h : idx < P.fns.size)
    (curRet k j : Nat) (rb rb' : Slot) (f f' : List UInt64) : Prop where
  hk : k < (ctx.slice h).size
  hj : j = (ctx.b h).pcMap.getD k 0
  hrb : rb.toNat + curRet ≤ P.fns[idx].numSlots.toNat
  hrb' : rb'.toNat + curRet ≤ (ctx.b h).newNumSlots.toNat
  hf_len : f.length = P.fns[idx].numSlots.toNat
  hf'_len : f'.length = (ctx.b h).newNumSlots.toNat
  hreach : (ctx.cert h).reach.getD k false = true
  hvc_sz : ((ctx.cert h).vConst.getD k #[]).isEmpty = true ∨
    ((ctx.cert h).vConst.getD k #[]).size = P.fns[idx].numSlots.toNat
  hdf_sz : ((ctx.cert h).defd.getD k #[]).isEmpty = true ∨
    ((ctx.cert h).defd.getD k #[]).size = P.fns[idx].numSlots.toNat
  hpc_sz : ((ctx.cert h).pConst.getD k #[]).isEmpty = true ∨
    ((ctx.cert h).pConst.getD k #[]).size = (ctx.b h).newNumSlots.toNat
  hpe_sz : ((ctx.cert h).pEq.getD k #[]).isEmpty = true ∨
    ((ctx.cert h).pEq.getD k #[]).size = (ctx.b h).newNumSlots.toNat
  hdf_wf : ∀ v, v < P.fns[idx].numSlots.toNat →
    ((ctx.cert h).defd.getD k #[]).getD v false = true →
    ((ctx.liveIn h).getD k #[]).getD v false = true ∧
    (((ctx.cert h).vConst.getD k #[]).getD v none).isSome = true
  hvc_c : ∀ v c, v < P.fns[idx].numSlots.toNat →
    ((ctx.cert h).vConst.getD k #[]).getD v none = some c →
    ¬ (rb.toNat ≤ v ∧ v < rb.toNat + curRet) ∧ f.getD v 0 = c
  hpc_c : ∀ p c, p < (ctx.b h).newNumSlots.toNat →
    ((ctx.cert h).pConst.getD k #[]).getD p none = some c →
    ¬ (rb'.toNat ≤ p ∧ p < rb'.toNat + curRet) ∧ f'.getD p 0 = c
  hpe_c : ∀ p q, p < (ctx.b h).newNumSlots.toNat →
    ((ctx.cert h).pEq.getD k #[]).getD p none = some q →
    q.toNat < (ctx.b h).newNumSlots.toNat ∧
    ¬ (rb'.toNat ≤ p ∧ p < rb'.toNat + curRet) ∧
    ¬ (rb'.toNat ≤ q.toNat ∧ q.toNat < rb'.toNat + curRet) ∧
    f'.getD p 0 = f'.getD q.toNat 0
  hfa : ∀ v, v < P.fns[idx].numSlots.toNat →
    ((ctx.liveIn h).getD k #[]).getD v false = true →
    ((ctx.cert h).defd.getD k #[]).getD v false = false →
    let cv := ((ctx.cmap h).getD k #[]).getD v 0
    cv.toNat < (ctx.b h).newNumSlots.toNat ∧
    (if rb.toNat ≤ v ∧ v < rb.toNat + curRet then
      cv.toNat = rb'.toNat + (v - rb.toNat)
    else
      ¬ (rb'.toNat ≤ cv.toNat ∧ cv.toNat < rb'.toNat + curRet) ∧
      f.getD v 0 = f'.getD cv.toNat 0)

@[expose] public def LocalCert {P : Prog} (ctx : SACtx P) (idx : Nat) (h : idx < P.fns.size)
    (k j : Nat) (f f' : List UInt64) : Prop :=
  k < (ctx.slice h).size ∧
  j = (ctx.b h).pcMap.getD k 0 ∧
  (ctx.cert h).reach.getD k false = true ∧
  CertFrameRel P.fns[idx].numSlots.toNat (ctx.b h).newNumSlots.toNat
    ((ctx.liveIn h).getD k #[]) ((ctx.cmap h).getD k #[])
    ((ctx.cert h).vConst.getD k #[]) ((ctx.cert h).defd.getD k #[])
    ((ctx.cert h).pConst.getD k #[]) ((ctx.cert h).pEq.getD k #[]) f f'

public theorem SACtx.fns_size {P : Prog} (ctx : SACtx P) :
    ctx.P'.fns.size = P.fns.size :=
  (emitAllSlices_spec P.fnNames ctx.builds P.callTables).2.1.trans (buildAllSlotFns_inv ctx.hb).1

public theorem SACtx.fnNames_eq {P : Prog} (ctx : SACtx P) :
    ctx.P'.fnNames = P.fnNames :=
  (emitAllSlices_spec P.fnNames ctx.builds P.callTables).1

public theorem SACtx.callTables_eq {P : Prog} (ctx : SACtx P) :
    ctx.P'.callTables = P.callTables :=
  (emitAllSlices_spec P.fnNames ctx.builds P.callTables).2.2.2.2.2

public theorem SACtx.roBase_eq {P : Prog} (ctx : SACtx P) :
    ctx.P'.roBase = P.roBase := rfl

public theorem SACtx.sameStackMeta {P : Prog} (ctx : SACtx P) :
    SameStackMeta P ctx.P' := by
  have h1 := slotAlloc_sameStackMeta P
  unfold slotAlloc at h1
  have hg : (!P.wf || !P.closed || P.fns.size == 0) = false := by
    simp [ctx.hwf, ctx.hcl, Nat.ne_of_gt ctx.hpos]
  simpa [hg, ctx.hb, SACtx.P'] using h1

public theorem SACtx.fn'_eq {P : Prog} (ctx : SACtx P) {idx : Nat} (h : idx < P.fns.size) :
    ctx.P'.fns[idx]'(ctx.fns_size ▸ h) =
      { entry := UInt32.ofNat (prefixSliceSize ctx.builds idx)
        codeLen := UInt32.ofNat (ctx.b h).pre.size
        arity := P.fns[idx].arity
        retCount := P.fns[idx].retCount
        numSlots := (ctx.b h).newNumSlots } := by
  have hbsz := (buildAllSlotFns_inv ctx.hb).1
  have hfn := ((buildAllSlotFns_inv ctx.hb).2.2.2 idx h).1
  have h1 := (emitAllSlices_spec P.fnNames ctx.builds P.callTables).2.2.2.1 idx (hbsz ▸ h)
  rw [Array.getElem?_eq_getElem (ctx.fns_size ▸ h)] at h1
  have h2 := Option.some.inj h1
  dsimp only [SACtx.P', SACtx.b, Prog.copyStackMeta]
  simpa [hfn] using h2

private theorem SACtx.fn'_entry {P : Prog} (ctx : SACtx P) {idx : Nat} (h : idx < P.fns.size) :
    (ctx.P'.fns[idx]'(ctx.fns_size ▸ h)).entry.toNat = prefixSliceSize ctx.builds idx := by
  have hbsz := (buildAllSlotFns_inv ctx.hb).1
  have htotLt := (buildAllSlotFns_inv ctx.hb).2.1
  have htotEq := (buildAllSlotFns_inv ctx.hb).2.2.1
  have hle :
      prefixSliceSize ctx.builds idx ≤ ctx.builds.foldl (fun s b => s + b.pre.size) 0 := by
    have h1 : prefixSliceSize ctx.builds ctx.builds.size =
        ctx.builds.foldl (fun s b => s + b.pre.size) 0 := by
      unfold prefixSliceSize
      have : ctx.builds.extract 0 ctx.builds.size = ctx.builds := by apply Array.ext <;> simp
      rw [this]
    rw [← h1]
    have hmono : ∀ a b, a ≤ b → b ≤ ctx.builds.size →
        prefixSliceSize ctx.builds a ≤ prefixSliceSize ctx.builds b := by
      intro a b hab hb
      induction b with
      | zero =>
        have ha0 : a = 0 := by omega
        rw [ha0]; exact Nat.le_refl _
      | succ m ih =>
        rcases Nat.eq_or_lt_of_le hab with hEq | hlt
        · rw [hEq]; exact Nat.le_refl _
        · have hsucc : prefixSliceSize ctx.builds (m + 1) =
              prefixSliceSize ctx.builds m + ctx.builds[m].pre.size := by
            unfold prefixSliceSize
            have hx : ctx.builds.extract 0 (m + 1) =
                (ctx.builds.extract 0 m).push ctx.builds[m] := by
              apply Array.ext
              · simp only [Array.size_extract, Array.size_push, Nat.sub_zero]; omega
              · intro r hr1 hr2
                simp only [Array.getElem_extract, Nat.zero_add]
                by_cases hr : r < m
                · rw [Array.getElem_push_lt (by simp; omega)]; simp
                · have hrm : r = m := by simp at hr1; omega
                  subst r; simp
            rw [hx, Array.foldl_push]
          rw [hsucc]
          exact Nat.le_trans (ih (by omega) (by omega)) (Nat.le_add_right _ _)
    exact hmono idx ctx.builds.size (by omega) (Nat.le_refl _)
  rw [ctx.fn'_eq h]; dsimp only
  rw [UInt32.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]

public theorem SACtx.entry_add_pre_lt {P : Prog} (ctx : SACtx P) {idx : Nat}
    (h : idx < P.fns.size) :
    (ctx.P'.fns[idx]'(ctx.fns_size ▸ h)).entry.toNat + (ctx.b h).pre.size < 2 ^ 32 := by
  have hwf' : ctx.P'.wf = true := by
    have h1 := slotAlloc_wf P ctx.hwf
    unfold slotAlloc at h1
    have hg : (!P.wf || !P.closed || P.fns.size == 0) = false := by
      simp [ctx.hwf, ctx.hcl, Nat.ne_of_gt ctx.hpos]
    simpa [hg, ctx.hb, SACtx.P'] using h1
  obtain ⟨_, hcsz, _, _, hfn'⟩ := prog_wf_props hwf'
  obtain ⟨_, hfit, _, _⟩ := hfn' idx (ctx.fns_size ▸ h)
  have hlen : (ctx.P'.fns[idx]'(ctx.fns_size ▸ h)).codeLen.toNat = (ctx.b h).pre.size := by
    have hcsz_eq := (emitAllSlices_spec P.fnNames ctx.builds P.callTables).2.2.1
    have htotLt := (buildAllSlotFns_inv ctx.hb).2.1
    have htotEq := (buildAllSlotFns_inv ctx.hb).2.2.1
    have hbsz := (buildAllSlotFns_inv ctx.hb).1
    have hle : (ctx.b h).pre.size ≤ ctx.P'.code.size := by
      dsimp only [SACtx.P', Prog.copyStackMeta]; rw [hcsz_eq]
      have h1 : ∀ (arr : Array FnSliceBuild) (i : Nat) (hi : i < arr.size),
          arr[i].pre.size ≤ arr.foldl (fun s b => s + b.pre.size) 0 := by
        intro arr
        have hgo : ∀ (n acc i : Nat) (hn : n ≤ arr.size) (hi : i < n),
            (arr[i]'(Nat.lt_of_lt_of_le hi hn)).pre.size ≤
              (arr.extract 0 n).foldl (fun s b => s + b.pre.size) acc := by
          intro n
          induction n with
          | zero => intro _ _ _ hi; omega
          | succ m ih =>
            intro acc i hm hi
            have hx : arr.extract 0 (m + 1) =
                (arr.extract 0 m).push (arr[m]'(by omega)) := by
              apply Array.ext
              · simp only [Array.size_extract, Array.size_push, Nat.sub_zero]; omega
              · intro r hr1 hr2
                simp only [Array.getElem_extract, Nat.zero_add]
                by_cases hr : r < m
                · rw [Array.getElem_push_lt (by simp; omega)]; simp
                · have hrm : r = m := by simp at hr1; omega
                  subst r; simp
            rw [hx, Array.foldl_push]
            rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
            · exact Nat.le_trans (ih acc i (by omega) hlt) (Nat.le_add_right _ _)
            · exact Nat.le_add_left _ _
        intro i hi
        have he : arr.extract 0 arr.size = arr := by apply Array.ext <;> simp
        simpa [he] using hgo arr.size 0 i (Nat.le_refl _) hi
      exact h1 ctx.builds idx (hbsz ▸ h)
    rw [ctx.fn'_eq h]; dsimp only
    rw [UInt32.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  omega

public theorem SACtx.fn'_codeLen {P : Prog} (ctx : SACtx P) {idx : Nat} (h : idx < P.fns.size) :
    (ctx.P'.fns[idx]'(ctx.fns_size ▸ h)).codeLen.toNat = (ctx.b h).pre.size := by
  have hlt := ctx.entry_add_pre_lt h
  rw [ctx.fn'_eq h]; dsimp only
  rw [UInt32.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]

public theorem SACtx.code'_get {P : Prog} (ctx : SACtx P) {idx : Nat} (h : idx < P.fns.size)
    {j : Nat} (hj : j < (ctx.b h).pre.size) :
    ctx.P'.code[(ctx.P'.fns[idx]'(ctx.fns_size ▸ h)).entry.toNat + j]? =
      some (remapInstr (ctx.b h).pcMap P.fns[idx].entry.toNat
        (ctx.P'.fns[idx]'(ctx.fns_size ▸ h)).entry.toNat (ctx.b h).pre[j]) := by
  have hbsz := (buildAllSlotFns_inv ctx.hb).1
  have hfn := ((buildAllSlotFns_inv ctx.hb).2.2.2 idx h).1
  rw [ctx.fn'_entry h]
  dsimp only [SACtx.P', SACtx.b, Prog.copyStackMeta]
  simpa [hfn] using
    (emitAllSlices_spec P.fnNames ctx.builds P.callTables).2.2.2.2.1 idx (hbsz ▸ h) j hj

public theorem SACtx.build_ok {P : Prog} (ctx : SACtx P) {idx : Nat} (h : idx < P.fns.size) :
    checkFnLive P.fns P.fns[idx] (ctx.slice h) (ctx.liveIn h) = true ∧
    checkFnSlotAlloc P.fns P.fns[idx] (ctx.b h).newNumSlots (ctx.slice h) (ctx.liveIn h)
      (ctx.cmap h) (ctx.b h).pre (ctx.b h).pcMap = true := by
  obtain ⟨hfn, hlive, halloc⟩ := (buildAllSlotFns_inv ctx.hb).2.2.2 idx h
  exact ⟨by simpa [SACtx.b, SACtx.slice, SACtx.liveIn, hfn] using hlive,
    by simpa [SACtx.b, SACtx.slice, SACtx.liveIn, SACtx.cmap, hfn] using halloc⟩

public theorem SACtx.init_ok {P : Prog} (ctx : SACtx P) (idx : Nat) (h : idx < P.fns.size)
    (args : List UInt64) :
    LocalCert ctx idx h 0 0
      (AVM.initFrame P.fns[idx].numSlots.toNat args)
      (AVM.initFrame (ctx.P'.fns[idx]'(ctx.fns_size ▸ h)).numSlots.toNat args) := by
  obtain ⟨hlive, halloc⟩ := ctx.build_ok h
  obtain ⟨hpos, _, har', _, _, hpm0, _, hcmAll, hentry, _, hcp⟩ := checkFnSlotAlloc_props halloc
  have hns'_eq : (ctx.P'.fns[idx]'(ctx.fns_size ▸ h)).numSlots = (ctx.b h).newNumSlots := by
    rw [ctx.fn'_eq h]
  rw [hns'_eq]
  have hlive0_sz : ((ctx.liveIn h).getD 0 #[]).size = P.fns[idx].numSlots.toNat := by
    unfold checkFnLive at hlive; simp only [Bool.and_eq_true, beq_iff_eq] at hlive
    have hi := (allBelow_iff _ _).mp hlive.2 0 hpos
    unfold checkInstLive at hi; simp only [Bool.and_eq_true, beq_iff_eq] at hi; exact hi.1.1
  unfold checkFnCopyProp checkCopyPropCertFast at hcp
  simp only [Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true] at hcp
  rcases hcp with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, _⟩, hreach0⟩, hvc0⟩, hdf0⟩, hpc0⟩, hpe0⟩, _⟩
  have hvc0_none : ∀ v, v < P.fns[idx].numSlots.toNat →
      ((ctx.cert h).vConst.getD 0 #[]).getD v none = none := by
    intro v hv
    rcases hvc0 with hem | ⟨_, hall⟩
    · exact array_getD_of_isEmpty _ none v hem
    · exact beq_iff_eq.mp ((allBelow_iff _ _).mp hall v hv)
  have hdf0_false : ∀ v, v < P.fns[idx].numSlots.toNat →
      ((ctx.cert h).defd.getD 0 #[]).getD v false = false := by
    intro v hv
    rcases hdf0 with hem | ⟨_, hall⟩
    · exact array_getD_of_isEmpty _ false v hem
    · have h1 := (allBelow_iff _ _).mp hall v hv
      change (!((ctx.cert h).defd.getD 0 #[]).getD v false) = true at h1
      cases h0 : ((ctx.cert h).defd.getD 0 #[]).getD v false with
      | false => rfl
      | true => rw [h0] at h1; cases h1
  have hpc0_none : ∀ p, p < (ctx.b h).newNumSlots.toNat →
      ((ctx.cert h).pConst.getD 0 #[]).getD p none = none := by
    intro p hp
    rcases hpc0 with hem | ⟨_, hall⟩
    · exact array_getD_of_isEmpty _ none p hem
    · exact beq_iff_eq.mp ((allBelow_iff _ _).mp hall p hp)
  have hpe0_none : ∀ p, p < (ctx.b h).newNumSlots.toNat →
      ((ctx.cert h).pEq.getD 0 #[]).getD p none = none := by
    intro p hp
    rcases hpe0 with hem | ⟨_, hall⟩
    · exact array_getD_of_isEmpty _ none p hem
    · exact beq_iff_eq.mp ((allBelow_iff _ _).mp hall p hp)
  refine ⟨hpos, hpm0.symm, hreach0,
    ⟨initFrame_length _ _, initFrame_length _ _, hlive0_sz, (hcmAll 0 hpos).2.1,
      hvc0.imp id And.left, hdf0.imp id And.left, hpc0.imp id And.left, hpe0.imp id And.left,
      (fun v hv hd => by rw [hdf0_false v hv] at hd; cases hd),
      (fun p hp q hq => by rw [hpe0_none p hp] at hq; cases hq),
      (fun v hv c hc => by rw [hvc0_none v hv] at hc; cases hc),
      ?_,
      (fun p hp c hc => by rw [hpc0_none p hp] at hc; cases hc),
      (fun p hp q hq => by rw [hpe0_none p hp] at hq; cases hq)⟩⟩
  intro v hv hl0 _
  obtain ⟨hv_ar, hcm_eq⟩ := hentry v hv hl0
  refine ⟨by omega, ?_⟩
  rw [hcm_eq, initFrame_getD _ _ hv, initFrame_getD _ _ (by omega)]

public theorem SACtx.ret_restore {P : Prog} (ctx : SACtx P) (idx : Nat) (h : idx < P.fns.size)
    (curRet k j : Nat) (rb rb' : Slot) (f f' res : List UInt64)
    (hres : res.length = curRet) (hs : SavedCert ctx idx h curRet k j rb rb' f f') :
    LocalCert ctx idx h k j (AVM.writeSlice f rb.toNat res) (AVM.writeSlice f' rb'.toNat res) := by
  obtain ⟨hlive, halloc⟩ := ctx.build_ok h
  obtain ⟨_, _, _, _, _, _, _, hcmAll, _, _, _⟩ := checkFnSlotAlloc_props halloc
  have hliveK_sz : ((ctx.liveIn h).getD k #[]).size = P.fns[idx].numSlots.toNat := by
    unfold checkFnLive at hlive; simp only [Bool.and_eq_true, beq_iff_eq] at hlive
    have hi := (allBelow_iff _ _).mp hlive.2 k hs.hk
    unfold checkInstLive at hi; simp only [Bool.and_eq_true, beq_iff_eq] at hi; exact hi.1.1
  refine ⟨hs.hk, hs.hj, hs.hreach,
    ⟨(writeSlice_length _ _ _).trans hs.hf_len, (writeSlice_length _ _ _).trans hs.hf'_len,
      hliveK_sz, (hcmAll k hs.hk).2.1, hs.hvc_sz, hs.hdf_sz, hs.hpc_sz, hs.hpe_sz,
      hs.hdf_wf, fun p hp q hq => (hs.hpe_c p q hp hq).1, ?_, ?_, ?_, ?_⟩⟩
  · intro v hv c hc
    obtain ⟨hout, hval⟩ := hs.hvc_c v c hv hc
    rw [writeSlice_getD_out f rb.toNat res v (by omega)]; exact hval
  · intro v hv hl hnd
    obtain ⟨hcv_lt, hcase⟩ := hs.hfa v hv hl hnd
    refine ⟨hcv_lt, ?_⟩
    by_cases hin : rb.toNat ≤ v ∧ v < rb.toNat + curRet
    · simp only [hin] at hcase
      have hsub : v = rb.toNat + (v - rb.toNat) := by omega
      rw [hcase, writeSlice_getD_in f' rb'.toNat res (v - rb.toNat) (by omega)
        (by rw [hs.hf'_len, hres]; exact hs.hrb')]
      conv => lhs; rw [hsub]
      rw [writeSlice_getD_in f rb.toNat res (v - rb.toNat) (by omega)
        (by rw [hs.hf_len, hres]; exact hs.hrb)]
    · simp only [hin, ↓reduceIte] at hcase
      rw [writeSlice_getD_out f rb.toNat res v (by omega),
        writeSlice_getD_out f' rb'.toNat res _ (by omega)]
      exact hcase.2
  · intro p hp c hc
    obtain ⟨hout, hval⟩ := hs.hpc_c p c hp hc
    rw [writeSlice_getD_out f' rb'.toNat res p (by omega)]; exact hval
  · intro p hp q hq
    obtain ⟨_, houtP, houtQ, hval⟩ := hs.hpe_c p q hp hq
    rw [writeSlice_getD_out f' rb'.toNat res p (by omega),
      writeSlice_getD_out f' rb'.toNat res q.toNat (by omega)]
    exact hval

/-! ## 3. Modular 4-Way Step Simulation (`step_sim_{skip,call,ret,kept}` & `slotAlloc_sound`) -/

public theorem SACtx.step_sim_skip {P : Prog} (ctx : SACtx P)
    {idx k fuel' : Nat} (hidx : idx < P.fns.size)
    {s s' : AVM.State} {ins : Instr} {cert : CopyPropCert} {res : List UInt64} {m' : Mem 64}
    {sp : UInt64}
    (hcert_eq : cert = ctx.cert hidx)
    (hpc : s.pc = P.fns[idx].entry.toNat + k)
    (hpc' : s'.pc = (ctx.P'.fns[idx]'(ctx.fns_size ▸ hidx)).entry.toNat +
      (ctx.b hidx).pcMap.getD k 0)
    (hj : (ctx.b hidx).pcMap.getD k 0 < (ctx.P'.fns[idx]'(ctx.fns_size ▸ hidx)).codeLen.toNat)
    (hrc : s.retCount = P.fns[idx].retCount.toNat)
    (hrc' : s'.retCount = P.fns[idx].retCount.toNat)
    (hmem : s.mem = s'.mem)
    (hfr : CertFrameRel P.fns[idx].numSlots.toNat (ctx.b hidx).newNumSlots.toNat
      ((ctx.liveIn hidx).getD k #[]) ((ctx.cmap hidx).getD k #[])
      (cert.vConst.getD k #[]) (cert.defd.getD k #[])
      (cert.pConst.getD k #[]) (cert.pEq.getD k #[]) s.frame s'.frame)
    (hins_wf : ins.wf P.fns P.fns[idx] = true)
    (hstep_s : step P s = execIns P.fns ins s P.callTables sp P.roBase)
    (hlive : checkFnLive P.fns P.fns[idx] (ctx.slice hidx) (ctx.liveIn hidx) = true)
    (halloc : checkFnSlotAlloc P.fns P.fns[idx] (ctx.b hidx).newNumSlots (ctx.slice hidx)
      (ctx.liveIn hidx) (ctx.cmap hidx) (ctx.b hidx).pre (ctx.b hidx).pcMap = true)
    (hcp_fast : checkCopyPropCertFast P.fns P.fns[idx]
      { P.fns[idx] with numSlots := (ctx.b hidx).newNumSlots }
      (ctx.slice hidx) (ctx.b hidx).pre (ctx.liveIn hidx) (ctx.cmap hidx) (ctx.b hidx).pcMap
      cert = true)
    (huseL : forEachUse P.fns P.fns[idx] ins
      (fun u => ((ctx.liveIn hidx).getD k #[]).getD u false) = true)
    (hlback : ∀ sOff, sOff ∈ instrSuccs P.fns[idx].entry.toNat (ctx.slice hidx).size k ins →
      ∀ v, v < P.fns[idx].numSlots.toNat →
        ((ctx.liveIn hidx).getD sOff #[]).getD v false = true →
        isDefSlot P.fns ins v = false →
        ((ctx.liveIn hidx).getD k #[]).getD v false = true)
    (hk1 : k + 1 < (ctx.slice hidx).size)
    (hpm1 : (ctx.b hidx).pcMap.getD (k + 1) 0 = (ctx.b hidx).pcMap.getD k 0)
    (hcanSkip :
      ((constBranchDir (fun sl => (cert.vConst.getD k #[]).getD sl.toNat none) ins == some false ||
        (isCopyInstr ins).isSome) ||
       (evalConstInstr (fun sl => (cert.vConst.getD k #[]).getD sl.toNat none) ins).isSome) = true)
    (hedge : checkSuccEdgeFast P.fns P.fns[idx].numSlots.toNat (ctx.b hidx).newNumSlots.toNat
      (buildLiveListAux ((ctx.liveIn hidx).getD (k + 1) #[]) 0 P.fns[idx].numSlots.toNat #[])
      (ctx.cmap hidx) cert ins
      ((ctx.cmap hidx).getD k #[]) (cert.defd.getD k #[])
      (if constBranchDir (fun sl => (cert.vConst.getD k #[]).getD sl.toNat none) ins == some false
       then cert.vConst.getD k #[]
       else nextOutVCFast P.fns P.fns[idx].numSlots.toNat (cert.vConst.getD k #[]) ins)
      (cert.pConst.getD k #[]) (cert.pEq.getD k #[])
      true false 0 0 0 (k + 1) = true) :
    StepResult ctx.fns_size (LocalCert ctx) (SavedCert ctx) idx hidx s s' (fuel' + 1) res m' := by
  have hk1_len : k + 1 < P.fns[idx].codeLen.toNat := by
    have hsz : (ctx.slice hidx).size = P.fns[idx].codeLen.toNat :=
      extractSlice_size P.code P.fns[idx]
    omega
  simp only [Bool.or_eq_true, beq_iff_eq] at hcanSkip
  rcases hcanSkip with (hcDir | hcp) | hev
  · -- A1: False constant branch skipped
    obtain ⟨tgt, _, hnt, hd0, hd1, hnc, hnct, hnci, _, hncp, hex⟩ :=
      constBranchDir_sound (callTables := P.callTables) (sp := sp) (roBase := P.roBase)
        hins_wf hfr.vc_ok hcDir
    have hs1 : step P s = .next { s with pc := P.fns[idx].entry.toNat + (k + 1) } := by
      rw [hstep_s, hex]; simp only [Bool.false_eq_true, ↓reduceIte, hpc, Nat.add_assoc]
    have hk1_mem : k + 1 ∈ instrSuccs P.fns[idx].entry.toNat (ctx.slice hidx).size k ins :=
      mem_instrSuccs_fallthrough hnt hk1
    have houtVC_eq :
        (if constBranchDir (fun sl => (cert.vConst.getD k #[]).getD sl.toNat none) ins ==
            some false
         then cert.vConst.getD k #[]
         else nextOutVCFast P.fns P.fns[idx].numSlots.toNat (cert.vConst.getD k #[]) ins) =
        cert.vConst.getD k #[] := by
      rw [hcDir]; rfl
    rw [houtVC_eq] at hedge
    obtain ⟨hreach1, hfr1⟩ := edge_cert_transfer
      (fn' := { P.fns[idx] with numSlots := (ctx.b hidx).newNumSlots })
      halloc hlive hcp_fast hk1 (hlback (k + 1) hk1_mem)
      (Or.inl hfr) hfr.f_len hfr.f'_len hfr.vc_ok hfr.pc_ok
      (fun p hp q hq => ⟨hfr.pe_lt p hp q hq, hfr.pe_ok p hp q hq⟩)
      hedge hnc hnct hnci (Or.inl ⟨rfl, rfl, Or.inl ⟨rfl, hncp, hd0⟩⟩)
    exact StepResult.localStep 1 0 (Nat.zero_lt_one) (Nat.succ_le_succ (Nat.zero_le _))
      { s with pc := P.fns[idx].entry.toNat + (k + 1) } s'
      (runSteps_one hs1) rfl rfl rfl hmem hrc hrc' (k + 1) ((ctx.b hidx).pcMap.getD k 0)
      hk1_len hj rfl hpc' ⟨hk1, hpm1.symm, hcert_eq ▸ hreach1, hcert_eq ▸ hfr1⟩
  · -- A2: Copy instruction (`.core (.mov d a)`) skipped
    cases hcpEq : isCopyInstr ins with
    | none => rw [hcpEq] at hcp; cases hcp
    | some pair =>
      rcases pair with ⟨d, a⟩
      have hins_mov : ins = .core (.mov d a) := isCopyInstr_inv hcpEq
      have hcDirF : (constBranchDir (fun sl => (cert.vConst.getD k #[]).getD sl.toNat none) ins ==
          some false) = false := by rw [hins_mov]; rfl
      rw [hcDirF] at hedge; simp only [Bool.false_eq_true, ↓reduceIte] at hedge
      have hwf_mov : d.toNat < P.fns[idx].numSlots.toNat ∧ a.toNat < P.fns[idx].numSlots.toNat := by
        have h1 := hins_wf; rw [hins_mov] at h1
        dsimp only [Instr.wf, CoreOp.wf] at h1
        simpa [Bool.and_eq_true, decide_eq_true_eq] using h1
      have hla : ((ctx.liveIn hidx).getD k #[]).getD a.toNat false = true := by
        have h1 := huseL; rw [hins_mov] at h1; exact h1
      let f1 := AVM.frameSet s.frame d (AVM.frameGet s.frame a)
      have hs1 : step P s =
          .next { s with pc := P.fns[idx].entry.toNat + (k + 1), frame := f1 } := by
        rw [hstep_s, hins_mov]; dsimp only [execIns, execCore]; rw [hpc, Nat.add_assoc]
      have hk1_mem : k + 1 ∈ instrSuccs P.fns[idx].entry.toNat (ctx.slice hidx).size k ins :=
        mem_instrSuccs_fallthrough (by rw [hins_mov]; rfl) hk1
      have houtVC := nextOutVCFast_ok (callTables := P.callTables) (sp := sp) (roBase := P.roBase)
        hins_wf hfr.f_len hfr.vc_sz hfr.vc_ok
        (by rw [hins_mov]; rfl) (by rw [hins_mov]; rfl) (by rw [hins_mov]; rfl)
        (Or.inr (Or.inl ⟨d, AVM.frameGet s.frame a, by rw [hins_mov]; rfl, by rw [hins_mov]; rfl,
          rfl, by rw [hins_mov]; rfl⟩))
      obtain ⟨hreach1, hfr1⟩ := edge_cert_transfer
        (fn' := { P.fns[idx] with numSlots := (ctx.b hidx).newNumSlots })
        halloc hlive hcp_fast hk1 (hlback (k + 1) hk1_mem)
        (Or.inl hfr) ((frameSet_length _ _ _).trans hfr.f_len) hfr.f'_len houtVC hfr.pc_ok
        (fun p hp q hq => ⟨hfr.pe_lt p hp q hq, hfr.pe_ok p hp q hq⟩)
        hedge (by rw [hins_mov]; rfl) (by rw [hins_mov]; rfl) (by rw [hins_mov]; rfl)
        (Or.inl ⟨rfl, rfl, Or.inr (Or.inl ⟨d, a, hcpEq, by rw [hins_mov]; rfl,
          hwf_mov.2, hla, rfl⟩)⟩)
      exact StepResult.localStep 1 0 (Nat.zero_lt_one) (Nat.succ_le_succ (Nat.zero_le _))
        { s with pc := P.fns[idx].entry.toNat + (k + 1), frame := f1 } s'
        (runSteps_one hs1) rfl rfl rfl hmem hrc hrc' (k + 1) ((ctx.b hidx).pcMap.getD k 0)
        hk1_len hj rfl hpc' ⟨hk1, hpm1.symm, hcert_eq ▸ hreach1, hcert_eq ▸ hfr1⟩
  · -- A3: Constant-folded instruction skipped
    cases hevEq : evalConstInstr (fun sl => (cert.vConst.getD k #[]).getD sl.toNat none) ins with
    | none => rw [hevEq] at hev; cases hev
    | some v =>
      obtain ⟨sd0, hd0, hd1, hnc, hnct, hnci, _, hnt, hex⟩ :=
        evalConstInstr_sound (callTables := P.callTables) (sp := sp) (roBase := P.roBase)
          hins_wf hfr.vc_ok hevEq
      have hcDirF : (constBranchDir (fun sl => (cert.vConst.getD k #[]).getD sl.toNat none) ins ==
          some false) = false := by
        cases hbr : constBranchDir (fun sl => (cert.vConst.getD k #[]).getD sl.toNat none) ins with
        | none => rfl
        | some dir =>
          obtain ⟨_, _, _, hd0', _, _, _, _, _, _, _⟩ :=
            constBranchDir_sound (callTables := P.callTables) (sp := sp) (roBase := P.roBase)
              hins_wf hfr.vc_ok hbr
          rw [hd0] at hd0'; cases hd0'
      rw [hcDirF] at hedge; simp only [Bool.false_eq_true, ↓reduceIte] at hedge
      let f1 := AVM.frameSet s.frame sd0 v
      have hs1 : step P s =
          .next { s with pc := P.fns[idx].entry.toNat + (k + 1), frame := f1 } := by
        rw [hstep_s, hex, hpc, Nat.add_assoc]
      have hk1_mem : k + 1 ∈ instrSuccs P.fns[idx].entry.toNat (ctx.slice hidx).size k ins := by
        unfold instrSuccs; rw [hnt]; cases ins.tgt? <;> simp [hk1]
      have houtVC := nextOutVCFast_ok (callTables := P.callTables) (sp := sp) (roBase := P.roBase)
        hins_wf hfr.f_len hfr.vc_sz hfr.vc_ok hnc hnct hnci
        (Or.inr (Or.inl ⟨sd0, v, hd0, hd1, rfl, hex⟩))
      cases hcpEq : isCopyInstr ins with
      | some pair =>
        rcases pair with ⟨d, a⟩
        have hins_mov : ins = .core (.mov d a) := isCopyInstr_inv hcpEq
        have hsd_eq : sd0 = d := Option.some.inj (hd0.symm.trans (by rw [hins_mov]; rfl))
        subst sd0
        have hwf_mov :
            d.toNat < P.fns[idx].numSlots.toNat ∧ a.toNat < P.fns[idx].numSlots.toNat := by
          have h1 := hins_wf; rw [hins_mov] at h1
          dsimp only [Instr.wf, CoreOp.wf] at h1
          simpa [Bool.and_eq_true, decide_eq_true_eq] using h1
        have hla : ((ctx.liveIn hidx).getD k #[]).getD a.toNat false = true := by
          have h1 := huseL; rw [hins_mov] at h1; exact h1
        have hv_eq : v = AVM.frameGet s.frame a := by
          rw [hins_mov] at hevEq; exact (hfr.vc_ok a.toNat hwf_mov.2 v hevEq).symm
        obtain ⟨hreach1, hfr1⟩ := edge_cert_transfer
          (fn' := { P.fns[idx] with numSlots := (ctx.b hidx).newNumSlots })
          halloc hlive hcp_fast hk1 (hlback (k + 1) hk1_mem)
          (Or.inl hfr) ((frameSet_length _ _ _).trans hfr.f_len) hfr.f'_len houtVC hfr.pc_ok
          (fun p hp q hq => ⟨hfr.pe_lt p hp q hq, hfr.pe_ok p hp q hq⟩)
          hedge hnc hnct hnci (Or.inl ⟨rfl, rfl, Or.inr (Or.inl ⟨d, a, hcpEq, hd0, hwf_mov.2, hla,
            by simp [hv_eq]⟩)⟩)
        exact StepResult.localStep 1 0 (Nat.zero_lt_one) (Nat.succ_le_succ (Nat.zero_le _))
          { s with pc := P.fns[idx].entry.toNat + (k + 1), frame := f1 } s'
          (runSteps_one hs1) rfl rfl rfl hmem hrc hrc' (k + 1) ((ctx.b hidx).pcMap.getD k 0)
          hk1_len hj rfl hpc' ⟨hk1, hpm1.symm, hcert_eq ▸ hreach1, hcert_eq ▸ hfr1⟩
      | none =>
        obtain ⟨hreach1, hfr1⟩ := edge_cert_transfer
          (fn' := { P.fns[idx] with numSlots := (ctx.b hidx).newNumSlots })
          halloc hlive hcp_fast hk1 (hlback (k + 1) hk1_mem)
          (Or.inl hfr) ((frameSet_length _ _ _).trans hfr.f_len) hfr.f'_len houtVC hfr.pc_ok
          (fun p hp q hq => ⟨hfr.pe_lt p hp q hq, hfr.pe_ok p hp q hq⟩)
          hedge hnc hnct hnci (Or.inl ⟨rfl, rfl, Or.inr (Or.inr ⟨sd0, v, hcpEq, hd0, hd1, rfl⟩)⟩)
        exact StepResult.localStep 1 0 (Nat.zero_lt_one) (Nat.succ_le_succ (Nat.zero_le _))
          { s with pc := P.fns[idx].entry.toNat + (k + 1), frame := f1 } s'
          (runSteps_one hs1) rfl rfl rfl hmem hrc hrc' (k + 1) ((ctx.b hidx).pcMap.getD k 0)
          hk1_len hj rfl hpc' ⟨hk1, hpm1.symm, hcert_eq ▸ hreach1, hcert_eq ▸ hfr1⟩

public theorem SACtx.step_sim_call {P : Prog} (ctx : SACtx P)
    {idx k j0 jA fuel' : Nat} (hidx : idx < P.fns.size)
    {s s' s'A : AVM.State} {ins ins' : Instr} {fnIdx : UInt32} {argBase retBase : Slot}
    {vc : Array (Option UInt64)} {dfPre : Array Bool}
    {pcA : Array (Option UInt64)} {peA : Array (Option Slot)}
    {res : List UInt64} {m' : Mem 64} {sp : UInt64}
    (hpc : s.pc = P.fns[idx].entry.toNat + k)
    (hpcA : s'A.pc = (ctx.P'.fns[idx]'(ctx.fns_size ▸ hidx)).entry.toNat + jA)
    (hrc : s.retCount = P.fns[idx].retCount.toNat)
    (hrc'A : s'A.retCount = P.fns[idx].retCount.toNat)
    (hmemA : s.mem = s'A.mem)
    (hsA : s'A.stk = s'.stk)
    (hpfxRun : runSteps ctx.P' (jA - j0) s' = some s'A)
    (hstep_s : step P s = execIns P.fns ins s P.callTables sp P.roBase)
    (hcode'A : ctx.P'.code[s'A.pc]? =
      some (remapInstr (ctx.b hidx).pcMap P.fns[idx].entry.toNat
        (ctx.P'.fns[idx]'(ctx.fns_size ▸ hidx)).entry.toNat ins'))
    (hins_call : ins = .core (.bcall fnIdx argBase retBase))
    (hins_wf : ins.wf P.fns P.fns[idx] = true)
    (hins'_wf : ins'.wf P.fns { P.fns[idx] with numSlots := (ctx.b hidx).newNumSlots } = true)
    (huseL : forEachUse P.fns P.fns[idx] ins
      (fun u => ((ctx.liveIn hidx).getD k #[]).getD u false) = true)
    (hlback : ∀ sOff, sOff ∈ instrSuccs P.fns[idx].entry.toNat (ctx.slice hidx).size k ins →
      ∀ v, v < P.fns[idx].numSlots.toNat →
        ((ctx.liveIn hidx).getD sOff #[]).getD v false = true →
        isDefSlot P.fns ins v = false →
        ((ctx.liveIn hidx).getD k #[]).getD v false = true)
    (hclosed_nt : ins.isTerminator = false → k + 1 < (ctx.slice hidx).size)
    (hcmAll : ∀ k', k' < (ctx.slice hidx).size →
      (ctx.b hidx).pcMap.getD k' 0 < (ctx.b hidx).pre.size ∧
      ((ctx.cmap hidx).getD k' #[]).size = P.fns[idx].numSlots.toNat ∧
      ∀ v, v < P.fns[idx].numSlots.toNat →
        ((ctx.liveIn hidx).getD k' #[]).getD v false = true →
        (((ctx.cmap hidx).getD k' #[]).getD v 0).toNat < (ctx.b hidx).newNumSlots.toNat)
    (hcp_fast : checkCopyPropCertFast P.fns P.fns[idx]
      { P.fns[idx] with numSlots := (ctx.b hidx).newNumSlots }
      (ctx.slice hidx) (ctx.b hidx).pre (ctx.liveIn hidx) (ctx.cmap hidx) (ctx.b hidx).pcMap
      (ctx.cert hidx) = true)
    (hliveIdx_get : ∀ sOff, sOff < (ctx.slice hidx).size →
      (((ctx.liveIn hidx).map fun lrow =>
        buildLiveListAux lrow 0 P.fns[idx].numSlots.toNat #[]).getD sOff #[]) =
      buildLiveListAux ((ctx.liveIn hidx).getD sOff #[]) 0 P.fns[idx].numSlots.toNat #[])
    (hfrA : CertFrameRel P.fns[idx].numSlots.toNat (ctx.b hidx).newNumSlots.toNat
      ((ctx.liveIn hidx).getD k #[]) ((ctx.cmap hidx).getD k #[])
      vc dfPre pcA peA s.frame s'A.frame)
    (hspec : checkSpecWithUses P.fns P.fns[idx]
      (fun sl => vc.getD sl.toNat none)
      (fun sl => !(dfPre.getD sl.toNat false)) ((ctx.cmap hidx).getD k #[])
      ((instrDef0? ins').getD 0) ((instrDef1? ins').getD 0)
      (instrCallBases ins').1 (instrCallBases ins').2 (instrRetBase ins')
      ins ins' = true)
    (hfallChk : (if k + 1 < (ctx.slice hidx).size then
      (isTerm ins' || (ctx.b hidx).pcMap.getD (k + 1) 0 == jA + 1) else isTerm ins') = true)
    (hsuccsChk : checkSuccsFast P.fns (ctx.slice hidx).size P.fns[idx].numSlots.toNat
      (ctx.b hidx).newNumSlots.toNat
      ((ctx.liveIn hidx).map fun lrow => buildLiveListAux lrow 0 P.fns[idx].numSlots.toNat #[])
      (ctx.cmap hidx) (ctx.cert hidx) ins ((ctx.cmap hidx).getD k #[]) dfPre
      (nextOutVCFast P.fns P.fns[idx].numSlots.toNat vc ins)
      (nextOutPhysFast P.fns (ctx.b hidx).newNumSlots.toNat pcA peA ins').1
      (nextOutPhysFast P.fns (ctx.b hidx).newNumSlots.toNat pcA peA ins').2
      (constBranchDir (fun sl => vc.getD sl.toNat none) ins == some true &&
        ins' == .core (.jmp ((instrTgt? ins).getD 0)))
      ((instrDef0? ins').getD 0) ((instrDef1? ins').getD 0) (instrCallBases ins').2
      (if constBranchDir (fun sl => vc.getD sl.toNat none) ins == some true &&
          ins' == .core (.jmp ((instrTgt? ins).getD 0)) then
        match instrTgt? ins with
        | some tgt => [tgt.toNat - P.fns[idx].entry.toNat]
        | none => []
       else instrSuccs P.fns[idx].entry.toNat (ctx.slice hidx).size k ins) = true) :
    StepResult ctx.fns_size (LocalCert ctx) (SavedCert ctx) idx hidx s s' (fuel' + 1) res m' := by
  let d0 := (instrDef0? ins').getD 0
  let d1 := (instrDef1? ins').getD 0
  let argB := (instrCallBases ins').1
  let retB := (instrCallBases ins').2
  let resB := instrRetBase ins'
  have hins'_call : ins' = .core (.bcall fnIdx argB retB) ∧
      forEachUse P.fns P.fns[idx] ins (fun u => !(dfPre.getD (UInt16.ofNat u).toNat false)) = true ∧
      checkExtraOperands P.fns P.fns[idx] ins ((ctx.cmap hidx).getD k #[])
        d0 d1 argB resB = true := by
    unfold checkSpecWithUses at hspec; dsimp only at hspec
    by_cases hrem :
        (ins' == remapSlots (fun sl => ((ctx.cmap hidx).getD k #[]).getD sl.toNat 0)
          ((instrDef0? ins').getD 0) ((instrDef1? ins').getD 0)
          (instrCallBases ins').1 (instrCallBases ins').2 (instrRetBase ins') ins) = true
    · simp only [hrem, ↓reduceIte, Bool.and_eq_true] at hspec
      have h1 := instr_eq_of_beq hrem
      rw [hins_call] at h1
      exact ⟨h1, hspec.1, hspec.2⟩
    · exfalso
      have hremF :
          (ins' == remapSlots (fun sl => ((ctx.cmap hidx).getD k #[]).getD sl.toNat 0)
            ((instrDef0? ins').getD 0) ((instrDef1? ins').getD 0)
            (instrCallBases ins').1 (instrCallBases ins').2 (instrRetBase ins') ins) = false :=
        Bool.eq_false_iff.mpr hrem
      simp only [hremF, Bool.false_eq_true, ↓reduceIte] at hspec
      rw [hins_call] at hspec
      dsimp only [evalConstInstr, CoreOp.evalConst] at hspec
      cases hj : isJmp? ins' with
      | some tgt' =>
        rw [hj] at hspec; dsimp only [constBranchDir, CoreOp.constBranchDir] at hspec
        cases hspec
      | none => rw [hj] at hspec; dsimp only [checkCoreSpec] at hspec; cases hspec
  rcases hins'_call with ⟨hins'_eq, huseM_raw, hextra_c⟩
  have hwf_c := hins_wf
  have huseL_c := huseL
  rw [hins_call] at hwf_c huseL_c
  dsimp only [Instr.wf, CoreOp.wf, forEachUse, CoreOp.forEachUse] at hwf_c huseL_c
  cases hgetC : P.fns[fnIdx.toNat]? with
  | none => rw [hgetC] at hwf_c; cases hwf_c
  | some callee =>
    have hcal_lt : fnIdx.toNat < P.fns.size := by
      rcases Nat.lt_or_ge fnIdx.toNat P.fns.size with h | h
      · exact h
      · rw [Array.getElem?_eq_none h] at hgetC; cases hgetC
    have hcal_eq : P.fns[fnIdx.toNat] = callee := by
      rw [Array.getElem?_eq_getElem hcal_lt] at hgetC; exact Option.some.inj hgetC
    have hgetC' : ctx.P'.fns[fnIdx.toNat]? =
        some (ctx.P'.fns[fnIdx.toNat]'(ctx.fns_size ▸ hcal_lt)) :=
      Array.getElem?_eq_getElem (ctx.fns_size ▸ hcal_lt)
    rw [hgetC] at hwf_c huseL_c
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hwf_c
    have hwf'_c : argB.toNat + callee.arity.toNat ≤ (ctx.b hidx).newNumSlots.toNat ∧
        retB.toNat + callee.retCount.toNat ≤ (ctx.b hidx).newNumSlots.toNat := by
      rw [hins'_eq] at hins'_wf
      dsimp only [Instr.wf, CoreOp.wf] at hins'_wf
      rw [hgetC] at hins'_wf
      simpa [Bool.and_eq_true, decide_eq_true_eq] using hins'_wf
    rw [hins_call] at hextra_c huseM_raw
    dsimp only [checkExtraOperands, CoreOp.checkExtra, forEachUse, CoreOp.forEachUse] at hextra_c
    dsimp only [forEachUse, CoreOp.forEachUse] at huseM_raw
    rw [hgetC] at hextra_c huseM_raw
    have hsliceMap := checkSliceMap_spec hextra_c
    have hargs_eq : AVM.readSlice s.frame argBase.toNat callee.arity.toNat =
        AVM.readSlice s'A.frame argB.toNat callee.arity.toNat := by
      refine readSlice_congr argBase.toNat argB.toNat callee.arity.toNat fun i hi => ?_
      have hlt_ns : argBase.toNat + i < P.fns[idx].numSlots.toNat := by omega
      have hl_i := (rangeAll_iff _ _ _).mp huseL_c (argBase.toNat + i) (by omega) (by omega)
      have hm_i := (rangeAll_iff _ _ _).mp huseM_raw (argBase.toNat + i) (by omega) (by omega)
      have hu16 : (UInt16.ofNat (argBase.toNat + i)).toNat = argBase.toNat + i := by
        have h65 := Nat.lt_trans hlt_ns (UInt16.toNat_lt_size P.fns[idx].numSlots)
        rw [UInt16.toNat_ofNat', Nat.mod_eq_of_lt h65]
      rw [hu16] at hm_i
      have hnd_i : dfPre.getD (argBase.toNat + i) false = false := by
        cases h : dfPre.getD (argBase.toNat + i) false <;> simp [h] at hm_i ⊢
      rw [← hsliceMap i hi]
      exact (hfrA.agree (argBase.toNat + i) hlt_ns hl_i hnd_i).2
    have hk1 : k + 1 < (ctx.slice hidx).size := hclosed_nt (by rw [hins_call]; rfl)
    have hpm1 : (ctx.b hidx).pcMap.getD (k + 1) 0 = jA + 1 := by
      have hnt' : isTerm ins' = false := by rw [hins'_eq]; rfl
      simpa [hk1, hnt'] using hfallChk
    have hk1_mem : k + 1 ∈ instrSuccs P.fns[idx].entry.toNat (ctx.slice hidx).size k ins :=
      mem_instrSuccs_fallthrough (by rw [hins_call]; rfl) hk1
    have hfoldF : (constBranchDir (fun sl => vc.getD sl.toNat none) ins == some true &&
        ins' == .core (.jmp ((instrTgt? ins).getD 0))) = false := by
      rw [hins_call]; rfl
    rw [hfoldF] at hsuccsChk; simp only [Bool.false_eq_true, ↓reduceIte] at hsuccsChk
    have hedge1 := (checkSuccsFast_spec _ _ _ _ _ _ _ _ _ _ _ _ _ false d0 d1 retB _
      hsuccsChk (k + 1) hk1_mem).2
    rw [hliveIdx_get (k + 1) hk1] at hedge1
    unfold checkSuccEdgeFast at hedge1
    simp only [Bool.and_eq_true] at hedge1
    rcases hedge1 with ⟨⟨⟨⟨hreach1, hsubVC⟩, hsubPC⟩, hsubPE⟩, hfrm1⟩
    have hstep1 : checkCertStepFast P.fns P.fns[idx]
        { P.fns[idx] with numSlots := (ctx.b hidx).newNumSlots }
        (ctx.slice hidx) (ctx.b hidx).pre (ctx.liveIn hidx)
        ((ctx.liveIn hidx).map fun lrow =>
          buildLiveListAux lrow 0 P.fns[idx].numSlots.toNat #[])
        (ctx.cmap hidx) (ctx.b hidx).pcMap (ctx.cert hidx) (k + 1) = true := by
      unfold checkCopyPropCertFast at hcp_fast
      simp only [Bool.and_eq_true] at hcp_fast
      exact checkAllStepsFast_spec _ _ _ _ _ _ _ _ _ _ 0 (ctx.slice hidx).size hcp_fast.2
        (k + 1) (Nat.zero_le _) hk1 hreach1
    unfold checkCertStepFast at hstep1
    simp only [Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true] at hstep1
    rcases hstep1 with ⟨⟨⟨⟨⟨⟨hvc1_sz, hdf1_sz⟩, hpc1_sz⟩, hpe1_sz⟩, hdf1_wf⟩, hpe1_lt⟩, _⟩
    have hstepP : step P s = .next
        { pc := callee.entry.toNat
          frame := AVM.initFrame callee.numSlots.toNat
            (AVM.readSlice s.frame argBase.toNat callee.arity.toNat)
          retCount := callee.retCount.toNat
          mem := s.mem
          stk := ⟨s.pc + 1, s.frame, s.retCount, retBase⟩ :: s.stk } := by
      rw [hstep_s, hins_call]; dsimp only [execIns, execCore]; rw [hgetC]
    have hcal'_ar : (ctx.P'.fns[fnIdx.toNat]'(ctx.fns_size ▸ hcal_lt)).arity = callee.arity := by
      rw [ctx.fn'_eq hcal_lt, hcal_eq]
    have hcal'_rc :
        (ctx.P'.fns[fnIdx.toNat]'(ctx.fns_size ▸ hcal_lt)).retCount = callee.retCount := by
      rw [ctx.fn'_eq hcal_lt, hcal_eq]
    have hstepP' : step ctx.P' s'A = .next
        { pc := (ctx.P'.fns[fnIdx.toNat]'(ctx.fns_size ▸ hcal_lt)).entry.toNat
          frame := AVM.initFrame (ctx.P'.fns[fnIdx.toNat]'(ctx.fns_size ▸ hcal_lt)).numSlots.toNat
            (AVM.readSlice s.frame argBase.toNat callee.arity.toNat)
          retCount := callee.retCount.toNat
          mem := s'A.mem
          stk := ⟨s'A.pc + 1, s'A.frame, s'A.retCount, retB⟩ :: s'A.stk } := by
      dsimp only [step]; rw [hcode'A, hins'_eq]
      dsimp only [remapInstr, CoreOp.remapTgt, execIns, execCore]
      rw [hgetC']; dsimp only; rw [hcal'_ar, hcal'_rc, ← hargs_eq]
    have hk1_len : k + 1 < P.fns[idx].codeLen.toNat := by
      have hsz : (ctx.slice hidx).size = P.fns[idx].codeLen.toNat :=
        extractSlice_size P.code P.fns[idx]
      omega
    have hj1_len : jA + 1 < (ctx.P'.fns[idx]'(ctx.fns_size ▸ hidx)).codeLen.toNat := by
      rw [ctx.fn'_codeLen hidx, ← hpm1]; exact (hcmAll (k + 1) hk1).1
    refine StepResult.callStep 1 ((jA - j0) + 1) (Nat.zero_lt_one)
      (Nat.succ_le_succ (Nat.zero_le _))
      fnIdx.toNat hcal_lt _ _ (runSteps_one hstepP)
      (runSteps_add hpfxRun (runSteps_one hstepP'))
      ⟨s.pc + 1, s.frame, s.retCount, retBase⟩ ⟨s'A.pc + 1, s'A.frame, s'A.retCount, retB⟩
      (k + 1) (jA + 1) hk1_len hj1_len rfl (by simp [hsA])
      (by dsimp only; omega) (by dsimp only; omega) hrc hrc'A ?_
      hmemA (by dsimp only; rw [hcal_eq]) rfl (by dsimp only; rw [hcal_eq])
      (by dsimp only; rw [hcal_eq]) (hcal_eq ▸ ctx.init_ok fnIdx.toNat hcal_lt _)
    refine ⟨hk1, hpm1.symm, by rw [hcal_eq]; exact hwf_c.2,
      by rw [hcal_eq]; exact hwf'_c.2, hfrA.f_len, hfrA.f'_len,
      hreach1, hvc1_sz, hdf1_sz, hpc1_sz, hpe1_sz, ?_, ?_, ?_, ?_, ?_⟩
    · intro v hv hdf
      rcases hdf1_wf with hem | hchk
      · rw [array_getD_of_isEmpty _ false v hem] at hdf; cases hdf
      · exact checkDefdAux_spec _ _ _ 0 _ hchk v (Nat.zero_le _) hv hdf
    · intro v c hv hvc1
      have hc' := optSub_spec hsubVC v hv c hvc1
      dsimp only [nextOutVCFast] at hc'
      rw [hins_call] at hc'; dsimp only [isIncjlt?, instrCallInfo?, CoreOp.callInfo?] at hc'
      split at hc'
      · next hem => rw [array_getD_of_isEmpty vc none v hem] at hc'; cases hc'
      · rw [hgetC] at hc'
        obtain ⟨hout, h0⟩ := clearOptRange_get retBase.toNat callee.retCount.toNat vc hc'
        exact ⟨by rw [hcal_eq]; exact hout, hfrA.vc_ok v hv c h0⟩
    · intro p c hp hpc1
      have hc' := optSub_spec hsubPC p hp c hpc1
      dsimp only [nextOutPhysFast] at hc'
      rw [hins'_eq] at hc'
      dsimp only [isMovI?, isCopyInstr, CoreOp.isCopy, instrCallInfo?, CoreOp.callInfo?] at hc'
      split at hc'
      · next hem =>
        rw [array_getD_of_isEmpty pcA none p ((Bool.and_eq_true _ _).mp hem).1] at hc'; cases hc'
      · rw [hgetC] at hc'
        obtain ⟨hout, h0⟩ := clearOptRange_get retB.toNat callee.retCount.toNat pcA hc'
        exact ⟨by rw [hcal_eq]; exact hout, hfrA.pc_ok p hp c h0⟩
    · intro p q hp hpe1
      have hq' := optSub_spec hsubPE p hp q hpe1
      dsimp only [nextOutPhysFast] at hq'
      rw [hins'_eq] at hq'
      dsimp only [isMovI?, isCopyInstr, CoreOp.isCopy, instrCallInfo?, CoreOp.callInfo?] at hq'
      have hqlt : q.toNat < (ctx.b hidx).newNumSlots.toNat := by
        rcases hpe1_lt with hem | hchk
        · rw [array_getD_of_isEmpty _ none p hem] at hpe1; cases hpe1
        · exact checkPeBoundsAux_spec _ 0 _ hchk p (Nat.zero_le _) hp q hpe1
      split at hq'
      · next hem =>
        rw [array_getD_of_isEmpty peA none p ((Bool.and_eq_true _ _).mp hem).2] at hq'; cases hq'
      · rw [hgetC] at hq'
        obtain ⟨houtP, houtQ, h0⟩ := peKillRange_get retB.toNat callee.retCount.toNat peA hq'
        exact ⟨hqlt, by rw [hcal_eq]; exact houtP, by rw [hcal_eq]; exact houtQ,
          hfrA.pe_ok p hp q h0⟩
    · intro v hv hl1 hnd1
      have hcv_lt := (hcmAll (k + 1) hk1).2.2 v hv hl1
      refine ⟨hcv_lt, ?_⟩
      obtain ⟨idxL, hidxL, hvEq⟩ :=
        buildLiveListAux_mem ((ctx.liveIn hidx).getD (k + 1) #[]) P.fns[idx].numSlots.toNat hv hl1
      have hel := checkFrameAux_spec P.fns _ ((ctx.cert hidx).defd.getD (k + 1) #[])
        ((ctx.cmap hidx).getD (k + 1) #[]) ins ((ctx.cmap hidx).getD k #[]) dfPre _ _ _
        false false d0 d1 retB 0 hfrm1 idxL hidxL (Nat.zero_le _)
      rw [hvEq] at hel
      unfold checkEdgeLiveVar at hel
      rw [hins_call] at hel
      dsimp only [instrDef0?, CoreOp.def0?, instrDef1?, CoreOp.def1?,
        instrCallInfo?, CoreOp.callInfo?] at hel
      simp only [hnd1, Bool.false_eq_true, ↓reduceIte, hgetC] at hel
      by_cases hin : retBase.toNat ≤ v ∧ v < retBase.toNat + P.fns[fnIdx.toNat].retCount.toNat
      · have hinB : inRange retBase.toNat callee.retCount.toNat v = true :=
          (inRange_iff _ _ _).mpr (hcal_eq ▸ hin)
        simp only [hin]
        simpa [hinB] using hel
      · have hinB : inRange retBase.toNat callee.retCount.toNat v = false := by
          cases hb0 : inRange retBase.toNat callee.retCount.toNat v
          · rfl
          · exact absurd (hcal_eq.symm ▸ (inRange_iff _ _ _).mp hb0) hin
        simp only [hin, ↓reduceIte]
        simp only [hinB, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true,
          Bool.not_eq_true', beq_iff_eq] at hel
        rcases hel with ⟨⟨hma, hcv_eq⟩, hout'⟩
        have hnd_v : isDefSlot P.fns ins v = false := by
          unfold isDefSlot; rw [hins_call]
          dsimp only [instrCallInfo?, CoreOp.callInfo?]; simp [hgetC, hinB]
        have hlk := hlback (k + 1) hk1_mem v hv hl1 hnd_v
        have hout'_p : ¬ (retB.toNat ≤ (((ctx.cmap hidx).getD (k + 1) #[]).getD v 0).toNat ∧
            (((ctx.cmap hidx).getD (k + 1) #[]).getD v 0).toNat <
              retB.toNat + P.fns[fnIdx.toNat].retCount.toNat) := by
          intro hbad
          have hbadB : inRange retB.toNat callee.retCount.toNat
              (((ctx.cmap hidx).getD k #[]).getD v 0).toNat = true := by
            rw [← hcv_eq]; exact (inRange_iff _ _ _).mpr (hcal_eq ▸ hbad)
          rw [hbadB] at hout'; cases hout'
        exact ⟨hout'_p, by rw [hcv_eq]; exact (hfrA.agree v hv hlk hma).2⟩

public theorem SACtx.step_sim_callTable {P : Prog} (ctx : SACtx P)
    {idx k j0 jA fuel' : Nat} (hidx : idx < P.fns.size)
    {s s' s'A : AVM.State} {ins ins' : Instr} {tblIdx : UInt32}
    {idxSlot argBase retBase : Slot} {arity retCount : UInt16}
    {vc : Array (Option UInt64)} {dfPre : Array Bool}
    {pcA : Array (Option UInt64)} {peA : Array (Option Slot)}
    {res : List UInt64} {m' : Mem 64} {sp : UInt64}
    (hpc : s.pc = P.fns[idx].entry.toNat + k)
    (hpcA : s'A.pc = (ctx.P'.fns[idx]'(ctx.fns_size ▸ hidx)).entry.toNat + jA)
    (hrc : s.retCount = P.fns[idx].retCount.toNat)
    (hrc'A : s'A.retCount = P.fns[idx].retCount.toNat)
    (hmemA : s.mem = s'A.mem)
    (hsA : s'A.stk = s'.stk)
    (hpfxRun : runSteps ctx.P' (jA - j0) s' = some s'A)
    (hstep_s : step P s = execIns P.fns ins s P.callTables sp P.roBase)
    (hrun : run P (fuel' + 1) s = .done res m')
    (hcode'A : ctx.P'.code[s'A.pc]? =
      some (remapInstr (ctx.b hidx).pcMap P.fns[idx].entry.toNat
        (ctx.P'.fns[idx]'(ctx.fns_size ▸ hidx)).entry.toNat ins'))
    (hins_ct : ins = .core (.bcallt tblIdx idxSlot argBase retBase arity retCount))
    (hins_wf : ins.wf P.fns P.fns[idx] = true)
    (hins'_wf : ins'.wf P.fns { P.fns[idx] with numSlots := (ctx.b hidx).newNumSlots } = true)
    (huseL : forEachUse P.fns P.fns[idx] ins
      (fun u => ((ctx.liveIn hidx).getD k #[]).getD u false) = true)
    (hlback : ∀ sOff, sOff ∈ instrSuccs P.fns[idx].entry.toNat (ctx.slice hidx).size k ins →
      ∀ v, v < P.fns[idx].numSlots.toNat →
        ((ctx.liveIn hidx).getD sOff #[]).getD v false = true →
        isDefSlot P.fns ins v = false →
        ((ctx.liveIn hidx).getD k #[]).getD v false = true)
    (hclosed_nt : ins.isTerminator = false → k + 1 < (ctx.slice hidx).size)
    (hcmAll : ∀ k', k' < (ctx.slice hidx).size →
      (ctx.b hidx).pcMap.getD k' 0 < (ctx.b hidx).pre.size ∧
      ((ctx.cmap hidx).getD k' #[]).size = P.fns[idx].numSlots.toNat ∧
      ∀ v, v < P.fns[idx].numSlots.toNat →
        ((ctx.liveIn hidx).getD k' #[]).getD v false = true →
        (((ctx.cmap hidx).getD k' #[]).getD v 0).toNat < (ctx.b hidx).newNumSlots.toNat)
    (hcp_fast : checkCopyPropCertFast P.fns P.fns[idx]
      { P.fns[idx] with numSlots := (ctx.b hidx).newNumSlots }
      (ctx.slice hidx) (ctx.b hidx).pre (ctx.liveIn hidx) (ctx.cmap hidx) (ctx.b hidx).pcMap
      (ctx.cert hidx) = true)
    (hliveIdx_get : ∀ sOff, sOff < (ctx.slice hidx).size →
      (((ctx.liveIn hidx).map fun lrow =>
        buildLiveListAux lrow 0 P.fns[idx].numSlots.toNat #[]).getD sOff #[]) =
      buildLiveListAux ((ctx.liveIn hidx).getD sOff #[]) 0 P.fns[idx].numSlots.toNat #[])
    (hfrA : CertFrameRel P.fns[idx].numSlots.toNat (ctx.b hidx).newNumSlots.toNat
      ((ctx.liveIn hidx).getD k #[]) ((ctx.cmap hidx).getD k #[])
      vc dfPre pcA peA s.frame s'A.frame)
    (hspec : checkSpecWithUses P.fns P.fns[idx]
      (fun sl => vc.getD sl.toNat none)
      (fun sl => !(dfPre.getD sl.toNat false)) ((ctx.cmap hidx).getD k #[])
      ((instrDef0? ins').getD 0) ((instrDef1? ins').getD 0)
      (instrCallBases ins').1 (instrCallBases ins').2 (instrRetBase ins')
      ins ins' = true)
    (hfallChk : (if k + 1 < (ctx.slice hidx).size then
      (isTerm ins' || (ctx.b hidx).pcMap.getD (k + 1) 0 == jA + 1) else isTerm ins') = true)
    (hsuccsChk : checkSuccsFast P.fns (ctx.slice hidx).size P.fns[idx].numSlots.toNat
      (ctx.b hidx).newNumSlots.toNat
      ((ctx.liveIn hidx).map fun lrow => buildLiveListAux lrow 0 P.fns[idx].numSlots.toNat #[])
      (ctx.cmap hidx) (ctx.cert hidx) ins ((ctx.cmap hidx).getD k #[]) dfPre
      (nextOutVCFast P.fns P.fns[idx].numSlots.toNat vc ins)
      (nextOutPhysFast P.fns (ctx.b hidx).newNumSlots.toNat pcA peA ins').1
      (nextOutPhysFast P.fns (ctx.b hidx).newNumSlots.toNat pcA peA ins').2
      (constBranchDir (fun sl => vc.getD sl.toNat none) ins == some true &&
        ins' == .core (.jmp ((instrTgt? ins).getD 0)))
      ((instrDef0? ins').getD 0) ((instrDef1? ins').getD 0) (instrCallBases ins').2
      (if constBranchDir (fun sl => vc.getD sl.toNat none) ins == some true &&
          ins' == .core (.jmp ((instrTgt? ins).getD 0)) then
        match instrTgt? ins with
        | some tgt => [tgt.toNat - P.fns[idx].entry.toNat]
        | none => []
       else instrSuccs P.fns[idx].entry.toNat (ctx.slice hidx).size k ins) = true) :
    StepResult ctx.fns_size (LocalCert ctx) (SavedCert ctx) idx hidx s s' (fuel' + 1) res m' := by
  let d0 := (instrDef0? ins').getD 0
  let d1 := (instrDef1? ins').getD 0
  let argB := (instrCallBases ins').1
  let retB := (instrCallBases ins').2
  let resB := instrRetBase ins'
  let idxSlot' := ((ctx.cmap hidx).getD k #[]).getD idxSlot.toNat 0
  have hins'_ct : ins' = .core (.bcallt tblIdx idxSlot' argB retB arity retCount) ∧
      forEachUse P.fns P.fns[idx] ins (fun u => !(dfPre.getD (UInt16.ofNat u).toNat false)) = true ∧
      checkExtraOperands P.fns P.fns[idx] ins ((ctx.cmap hidx).getD k #[])
        d0 d1 argB resB = true := by
    unfold checkSpecWithUses at hspec; dsimp only at hspec
    by_cases hrem :
        (ins' == remapSlots (fun sl => ((ctx.cmap hidx).getD k #[]).getD sl.toNat 0)
          ((instrDef0? ins').getD 0) ((instrDef1? ins').getD 0)
          (instrCallBases ins').1 (instrCallBases ins').2 (instrRetBase ins') ins) = true
    · simp only [hrem, ↓reduceIte, Bool.and_eq_true] at hspec
      have h1 := instr_eq_of_beq hrem
      rw [hins_ct] at h1
      exact ⟨h1, hspec.1, hspec.2⟩
    · exfalso
      have hremF :
          (ins' == remapSlots (fun sl => ((ctx.cmap hidx).getD k #[]).getD sl.toNat 0)
            ((instrDef0? ins').getD 0) ((instrDef1? ins').getD 0)
            (instrCallBases ins').1 (instrCallBases ins').2 (instrRetBase ins') ins) = false :=
        Bool.eq_false_iff.mpr hrem
      simp only [hremF, Bool.false_eq_true, ↓reduceIte] at hspec
      rw [hins_ct] at hspec
      dsimp only [evalConstInstr, CoreOp.evalConst] at hspec
      cases hj : isJmp? ins' with
      | some tgt' =>
        rw [hj] at hspec; dsimp only [constBranchDir, CoreOp.constBranchDir] at hspec
        cases hspec
      | none => rw [hj] at hspec; dsimp only [checkCoreSpec] at hspec; cases hspec
  rcases hins'_ct with ⟨hins'_eq, huseM_raw, hextra_c⟩
  have hwf_c := hins_wf
  have huseL_c := huseL
  rw [hins_ct] at hwf_c huseL_c huseM_raw hextra_c
  dsimp only [Instr.wf, CoreOp.wf, forEachUse, CoreOp.forEachUse,
    checkExtraOperands, CoreOp.checkExtra] at hwf_c huseL_c huseM_raw hextra_c
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hwf_c huseL_c huseM_raw
  have hwf'_c : idxSlot'.toNat < (ctx.b hidx).newNumSlots.toNat ∧
      argB.toNat + arity.toNat ≤ (ctx.b hidx).newNumSlots.toNat ∧
      retB.toNat + retCount.toNat ≤ (ctx.b hidx).newNumSlots.toNat := by
    rw [hins'_eq] at hins'_wf
    dsimp only [Instr.wf, CoreOp.wf] at hins'_wf
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hins'_wf
    exact ⟨hins'_wf.1.1, hins'_wf.1.2, hins'_wf.2⟩
  have hidxVal : AVM.frameGet s.frame idxSlot = AVM.frameGet s'A.frame idxSlot' := by
    have hu16 : (UInt16.ofNat idxSlot.toNat).toNat = idxSlot.toNat := by
      have h65 := UInt16.toNat_lt_size idxSlot
      rw [UInt16.toNat_ofNat', Nat.mod_eq_of_lt h65]
    have hm := huseM_raw.1
    rw [hu16] at hm
    have hnd : dfPre.getD idxSlot.toNat false = false := by
      cases h : dfPre.getD idxSlot.toNat false <;> simp [h] at hm ⊢
    exact (hfrA.agree idxSlot.toNat hwf_c.1.1 huseL_c.1 hnd).2
  have hsliceMap := checkSliceMap_spec hextra_c
  have hargs_eq : AVM.readSlice s.frame argBase.toNat arity.toNat =
      AVM.readSlice s'A.frame argB.toNat arity.toNat := by
    refine readSlice_congr argBase.toNat argB.toNat arity.toNat fun i hi => ?_
    have hlt_ns : argBase.toNat + i < P.fns[idx].numSlots.toNat := by omega
    have hl_i := (rangeAll_iff _ _ _).mp huseL_c.2 (argBase.toNat + i) (by omega) (by omega)
    have hm_i := (rangeAll_iff _ _ _).mp huseM_raw.2 (argBase.toNat + i) (by omega) (by omega)
    have hu16 : (UInt16.ofNat (argBase.toNat + i)).toNat = argBase.toNat + i := by
      have h65 := Nat.lt_trans hlt_ns (UInt16.toNat_lt_size P.fns[idx].numSlots)
      rw [UInt16.toNat_ofNat', Nat.mod_eq_of_lt h65]
    rw [hu16] at hm_i
    have hnd_i : dfPre.getD (argBase.toNat + i) false = false := by
      cases h : dfPre.getD (argBase.toNat + i) false <;> simp [h] at hm_i ⊢
    rw [← hsliceMap i hi]
    exact (hfrA.agree (argBase.toNat + i) hlt_ns hl_i hnd_i).2
  have hstep_run := hrun
  dsimp only [run] at hstep_run
  rw [hstep_s, hins_ct] at hstep_run
  dsimp only [execIns, execCore] at hstep_run
  have hlt32 : (AVM.frameGet s.frame idxSlot).toNat < 2 ^ 32 :=
    if h : (AVM.frameGet s.frame idxSlot).toNat < 2 ^ 32 then h
    else by simp only [h, ↓reduceIte] at hstep_run; cases hstep_run
  simp only [hlt32, ↓reduceIte] at hstep_run
  cases htbl : P.callTables[tblIdx.toNat]? with
  | none => rw [htbl] at hstep_run; cases hstep_run
  | some tbl =>
    rw [htbl] at hstep_run; dsimp only at hstep_run
    cases hent : tbl[(AVM.frameGet s.frame idxSlot).toNat]? with
    | none => rw [hent] at hstep_run; cases hstep_run
    | some fnIdx =>
      rw [hent] at hstep_run; dsimp only at hstep_run
      cases hgetC : P.fns[fnIdx.toNat]? with
      | none => rw [hgetC] at hstep_run; cases hstep_run
      | some callee =>
        rw [hgetC] at hstep_run; dsimp only at hstep_run
        have hsigC : (callee.arity == arity && callee.retCount == retCount) = true := by
          cases h : (callee.arity == arity && callee.retCount == retCount)
          · simp only [h, Bool.false_eq_true, ↓reduceIte] at hstep_run; cases hstep_run
          · rfl
        have harC : callee.arity = arity := beq_iff_eq.mp ((Bool.and_eq_true _ _).mp hsigC).1
        have hrcC : callee.retCount = retCount := beq_iff_eq.mp ((Bool.and_eq_true _ _).mp hsigC).2
        have hcal_lt : fnIdx.toNat < P.fns.size := by
          rcases Nat.lt_or_ge fnIdx.toNat P.fns.size with h | h
          · exact h
          · rw [Array.getElem?_eq_none h] at hgetC; cases hgetC
        have hcal_eq : P.fns[fnIdx.toNat] = callee := by
          rw [Array.getElem?_eq_getElem hcal_lt] at hgetC; exact Option.some.inj hgetC
        have hgetC' : ctx.P'.fns[fnIdx.toNat]? =
            some (ctx.P'.fns[fnIdx.toNat]'(ctx.fns_size ▸ hcal_lt)) :=
          Array.getElem?_eq_getElem (ctx.fns_size ▸ hcal_lt)
        have hcal'_ar : (ctx.P'.fns[fnIdx.toNat]'(ctx.fns_size ▸ hcal_lt)).arity = arity := by
          rw [ctx.fn'_eq hcal_lt, hcal_eq, harC]
        have hcal'_rc : (ctx.P'.fns[fnIdx.toNat]'(ctx.fns_size ▸ hcal_lt)).retCount = retCount := by
          rw [ctx.fn'_eq hcal_lt, hcal_eq, hrcC]
        have hk1 : k + 1 < (ctx.slice hidx).size := hclosed_nt (by rw [hins_ct]; rfl)
        have hk1_len : k + 1 < P.fns[idx].codeLen.toNat := by
          have hsz : (ctx.slice hidx).size = P.fns[idx].codeLen.toNat :=
            extractSlice_size P.code P.fns[idx]
          omega
        have hpm1 : (ctx.b hidx).pcMap.getD (k + 1) 0 = jA + 1 := by
          have hnt' : isTerm ins' = false := by rw [hins'_eq]; rfl
          simpa [hk1, hnt'] using hfallChk
        have hj1_len : jA + 1 < (ctx.P'.fns[idx]'(ctx.fns_size ▸ hidx)).codeLen.toNat := by
          rw [ctx.fn'_codeLen hidx, ← hpm1]; exact (hcmAll (k + 1) hk1).1
        have hk1_mem : k + 1 ∈ instrSuccs P.fns[idx].entry.toNat (ctx.slice hidx).size k ins :=
          mem_instrSuccs_fallthrough (by rw [hins_ct]; rfl) hk1
        have hfoldF : (constBranchDir (fun sl => vc.getD sl.toNat none) ins == some true &&
            ins' == .core (.jmp ((instrTgt? ins).getD 0))) = false := by
          rw [hins_ct]; rfl
        rw [hfoldF] at hsuccsChk; simp only [Bool.false_eq_true, ↓reduceIte] at hsuccsChk
        have hedge1 := (checkSuccsFast_spec _ _ _ _ _ _ _ _ _ _ _ _ _ false d0 d1 retB _
          hsuccsChk (k + 1) hk1_mem).2
        rw [hliveIdx_get (k + 1) hk1] at hedge1
        unfold checkSuccEdgeFast at hedge1
        simp only [Bool.and_eq_true] at hedge1
        rcases hedge1 with ⟨⟨⟨⟨hreach1, hsubVC⟩, hsubPC⟩, hsubPE⟩, hfrm1⟩
        have hstep1 : checkCertStepFast P.fns P.fns[idx]
            { P.fns[idx] with numSlots := (ctx.b hidx).newNumSlots }
            (ctx.slice hidx) (ctx.b hidx).pre (ctx.liveIn hidx)
            ((ctx.liveIn hidx).map fun lrow =>
              buildLiveListAux lrow 0 P.fns[idx].numSlots.toNat #[])
            (ctx.cmap hidx) (ctx.b hidx).pcMap (ctx.cert hidx) (k + 1) = true := by
          unfold checkCopyPropCertFast at hcp_fast
          simp only [Bool.and_eq_true] at hcp_fast
          exact checkAllStepsFast_spec _ _ _ _ _ _ _ _ _ _ 0 (ctx.slice hidx).size hcp_fast.2
            (k + 1) (Nat.zero_le _) hk1 hreach1
        unfold checkCertStepFast at hstep1
        simp only [Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true] at hstep1
        rcases hstep1 with ⟨⟨⟨⟨⟨⟨hvc1_sz, hdf1_sz⟩, hpc1_sz⟩, hpe1_sz⟩, hdf1_wf⟩, hpe1_lt⟩, _⟩
        have hstepP : step P s = .next
            { pc := callee.entry.toNat
              frame := AVM.initFrame callee.numSlots.toNat
                (AVM.readSlice s.frame argBase.toNat arity.toNat)
              retCount := callee.retCount.toNat
              mem := s.mem
              stk := ⟨s.pc + 1, s.frame, s.retCount, retBase⟩ :: s.stk } := by
          rw [hstep_s, hins_ct]; dsimp only [execIns, execCore]
          simp only [hlt32, ↓reduceIte, htbl, hent, hgetC, harC, hrcC,
            beq_self_eq_true, Bool.and_self]
        have hstepP' : step ctx.P' s'A = .next
            { pc := (ctx.P'.fns[fnIdx.toNat]'(ctx.fns_size ▸ hcal_lt)).entry.toNat
              frame := AVM.initFrame
                (ctx.P'.fns[fnIdx.toNat]'(ctx.fns_size ▸ hcal_lt)).numSlots.toNat
                (AVM.readSlice s.frame argBase.toNat arity.toNat)
              retCount := callee.retCount.toNat
              mem := s'A.mem
              stk := ⟨s'A.pc + 1, s'A.frame, s'A.retCount, retB⟩ :: s'A.stk } := by
          dsimp only [step]; rw [hcode'A, hins'_eq]
          dsimp only [remapInstr, CoreOp.remapTgt, execIns, execCore]
          rw [ctx.callTables_eq, ← hidxVal]
          simp only [hlt32, ↓reduceIte, htbl, hent, hgetC', hcal'_ar, hcal'_rc,
            beq_self_eq_true, Bool.and_self, ← hargs_eq, hrcC]
        have hcalRcEq : P.fns[fnIdx.toNat].retCount.toNat = retCount.toNat := by
          rw [hcal_eq, hrcC]
        refine StepResult.callStep 1 ((jA - j0) + 1) (Nat.zero_lt_one)
          (Nat.succ_le_succ (Nat.zero_le _))
          fnIdx.toNat hcal_lt _ _ (runSteps_one hstepP)
          (runSteps_add hpfxRun (runSteps_one hstepP'))
          ⟨s.pc + 1, s.frame, s.retCount, retBase⟩ ⟨s'A.pc + 1, s'A.frame, s'A.retCount, retB⟩
          (k + 1) (jA + 1) hk1_len hj1_len rfl (by simp [hsA])
          (by dsimp only; omega) (by dsimp only; omega) hrc hrc'A ?_
          hmemA (by dsimp only; rw [hcal_eq]) rfl (by dsimp only; rw [hcal_eq])
          (by dsimp only; rw [hcal_eq]) (hcal_eq ▸ ctx.init_ok fnIdx.toNat hcal_lt _)
        refine ⟨hk1, hpm1.symm, by rw [hcalRcEq]; exact hwf_c.2,
          by rw [hcalRcEq]; exact hwf'_c.2.2, hfrA.f_len, hfrA.f'_len,
          hreach1, hvc1_sz, hdf1_sz, hpc1_sz, hpe1_sz, ?_, ?_, ?_, ?_, ?_⟩
        · intro v hv hdf
          rcases hdf1_wf with hem | hchk
          · rw [array_getD_of_isEmpty _ false v hem] at hdf; cases hdf
          · exact checkDefdAux_spec _ _ _ 0 _ hchk v (Nat.zero_le _) hv hdf
        · intro v c hv hvc1
          have hc' := optSub_spec hsubVC v hv c hvc1
          dsimp only [nextOutVCFast] at hc'
          rw [hins_ct] at hc'
          dsimp only [isIncjlt?, instrCallInfo?, CoreOp.callInfo?,
            instrCallTableInfo?, CoreOp.callTableInfo?] at hc'
          split at hc'
          · next hem => rw [array_getD_of_isEmpty vc none v hem] at hc'; cases hc'
          · obtain ⟨hout, h0⟩ := clearOptRange_get retBase.toNat retCount.toNat vc hc'
            exact ⟨by rw [hcalRcEq]; exact hout, hfrA.vc_ok v hv c h0⟩
        · intro p c hp hpc1
          have hc' := optSub_spec hsubPC p hp c hpc1
          dsimp only [nextOutPhysFast] at hc'
          rw [hins'_eq] at hc'
          dsimp only [isMovI?, isCopyInstr, CoreOp.isCopy, instrCallInfo?, CoreOp.callInfo?,
            instrCallTableInfo?, CoreOp.callTableInfo?] at hc'
          split at hc'
          · next hem =>
            rw [array_getD_of_isEmpty pcA none p ((Bool.and_eq_true _ _).mp hem).1] at hc'
            cases hc'
          · obtain ⟨hout, h0⟩ := clearOptRange_get retB.toNat retCount.toNat pcA hc'
            exact ⟨by rw [hcalRcEq]; exact hout, hfrA.pc_ok p hp c h0⟩
        · intro p q hp hpe1
          have hq' := optSub_spec hsubPE p hp q hpe1
          dsimp only [nextOutPhysFast] at hq'
          rw [hins'_eq] at hq'
          dsimp only [isMovI?, isCopyInstr, CoreOp.isCopy, instrCallInfo?, CoreOp.callInfo?,
            instrCallTableInfo?, CoreOp.callTableInfo?] at hq'
          have hqlt : q.toNat < (ctx.b hidx).newNumSlots.toNat := by
            rcases hpe1_lt with hem | hchk
            · rw [array_getD_of_isEmpty _ none p hem] at hpe1; cases hpe1
            · exact checkPeBoundsAux_spec _ 0 _ hchk p (Nat.zero_le _) hp q hpe1
          split at hq'
          · next hem =>
            rw [array_getD_of_isEmpty peA none p ((Bool.and_eq_true _ _).mp hem).2] at hq'
            cases hq'
          · obtain ⟨houtP, houtQ, h0⟩ := peKillRange_get retB.toNat retCount.toNat peA hq'
            exact ⟨hqlt, by rw [hcalRcEq]; exact houtP, by rw [hcalRcEq]; exact houtQ,
              hfrA.pe_ok p hp q h0⟩
        · intro v hv hl1 hnd1
          have hcv_lt := (hcmAll (k + 1) hk1).2.2 v hv hl1
          refine ⟨hcv_lt, ?_⟩
          obtain ⟨idxL, hidxL, hvEq⟩ :=
            buildLiveListAux_mem ((ctx.liveIn hidx).getD (k + 1) #[]) P.fns[idx].numSlots.toNat
              hv hl1
          have hel := checkFrameAux_spec P.fns _ ((ctx.cert hidx).defd.getD (k + 1) #[])
            ((ctx.cmap hidx).getD (k + 1) #[]) ins ((ctx.cmap hidx).getD k #[]) dfPre _ _ _
            false false d0 d1 retB 0 hfrm1 idxL hidxL (Nat.zero_le _)
          rw [hvEq] at hel
          unfold checkEdgeLiveVar at hel
          rw [hins_ct] at hel
          dsimp only [instrDef0?, CoreOp.def0?, instrDef1?, CoreOp.def1?,
            instrCallInfo?, CoreOp.callInfo?, instrCallTableInfo?, CoreOp.callTableInfo?] at hel
          simp only [hnd1, Bool.false_eq_true, ↓reduceIte] at hel
          by_cases hin : retBase.toNat ≤ v ∧ v < retBase.toNat + P.fns[fnIdx.toNat].retCount.toNat
          · have hinB : inRange retBase.toNat retCount.toNat v = true :=
              (inRange_iff _ _ _).mpr (hcalRcEq ▸ hin)
            simp only [hin]
            simpa [hinB] using hel
          · have hinB : inRange retBase.toNat retCount.toNat v = false := by
              cases hb0 : inRange retBase.toNat retCount.toNat v
              · rfl
              · exact absurd (hcalRcEq.symm ▸ (inRange_iff _ _ _).mp hb0) hin
            simp only [hin, ↓reduceIte]
            simp only [hinB, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true,
              Bool.not_eq_true', beq_iff_eq] at hel
            rcases hel with ⟨⟨hma, hcv_eq⟩, hout'⟩
            have hnd_v : isDefSlot P.fns ins v = false := by
              unfold isDefSlot; rw [hins_ct]
              dsimp only [instrCallInfo?, CoreOp.callInfo?,
                instrCallTableInfo?, CoreOp.callTableInfo?]; exact hinB
            have hlk := hlback (k + 1) hk1_mem v hv hl1 hnd_v
            have hout'_p : ¬ (retB.toNat ≤ (((ctx.cmap hidx).getD (k + 1) #[]).getD v 0).toNat ∧
                (((ctx.cmap hidx).getD (k + 1) #[]).getD v 0).toNat <
                  retB.toNat + P.fns[fnIdx.toNat].retCount.toNat) := by
              intro hbad
              have hbadB : inRange retB.toNat retCount.toNat
                  (((ctx.cmap hidx).getD k #[]).getD v 0).toNat = true := by
                rw [← hcv_eq]; exact (inRange_iff _ _ _).mpr (hcalRcEq ▸ hbad)
              rw [hbadB] at hout'; cases hout'
            exact ⟨hout'_p, by rw [hcv_eq]; exact (hfrA.agree v hv hlk hma).2⟩

public theorem SACtx.step_sim_callInd {P : Prog} (ctx : SACtx P)
    {idx k j0 jA fuel' : Nat} (hidx : idx < P.fns.size)
    {s s' s'A : AVM.State} {ins ins' : Instr}
    {ptrSlot argBase retBase : Slot} {arity retCount : UInt16}
    {vc : Array (Option UInt64)} {dfPre : Array Bool}
    {pcA : Array (Option UInt64)} {peA : Array (Option Slot)}
    {res : List UInt64} {m' : Mem 64} {sp : UInt64}
    (hpc : s.pc = P.fns[idx].entry.toNat + k)
    (hpcA : s'A.pc = (ctx.P'.fns[idx]'(ctx.fns_size ▸ hidx)).entry.toNat + jA)
    (hrc : s.retCount = P.fns[idx].retCount.toNat)
    (hrc'A : s'A.retCount = P.fns[idx].retCount.toNat)
    (hmemA : s.mem = s'A.mem)
    (hsA : s'A.stk = s'.stk)
    (hpfxRun : runSteps ctx.P' (jA - j0) s' = some s'A)
    (hstep_s : step P s = execIns P.fns ins s P.callTables sp P.roBase)
    (hrun : run P (fuel' + 1) s = .done res m')
    (hcode'A : ctx.P'.code[s'A.pc]? =
      some (remapInstr (ctx.b hidx).pcMap P.fns[idx].entry.toNat
        (ctx.P'.fns[idx]'(ctx.fns_size ▸ hidx)).entry.toNat ins'))
    (hins_ci : ins = .core (.bcalli ptrSlot argBase retBase arity retCount))
    (hins_wf : ins.wf P.fns P.fns[idx] = true)
    (hins'_wf : ins'.wf P.fns { P.fns[idx] with numSlots := (ctx.b hidx).newNumSlots } = true)
    (huseL : forEachUse P.fns P.fns[idx] ins
      (fun u => ((ctx.liveIn hidx).getD k #[]).getD u false) = true)
    (hlback : ∀ sOff, sOff ∈ instrSuccs P.fns[idx].entry.toNat (ctx.slice hidx).size k ins →
      ∀ v, v < P.fns[idx].numSlots.toNat →
        ((ctx.liveIn hidx).getD sOff #[]).getD v false = true →
        isDefSlot P.fns ins v = false →
        ((ctx.liveIn hidx).getD k #[]).getD v false = true)
    (hclosed_nt : ins.isTerminator = false → k + 1 < (ctx.slice hidx).size)
    (hcmAll : ∀ k', k' < (ctx.slice hidx).size →
      (ctx.b hidx).pcMap.getD k' 0 < (ctx.b hidx).pre.size ∧
      ((ctx.cmap hidx).getD k' #[]).size = P.fns[idx].numSlots.toNat ∧
      ∀ v, v < P.fns[idx].numSlots.toNat →
        ((ctx.liveIn hidx).getD k' #[]).getD v false = true →
        (((ctx.cmap hidx).getD k' #[]).getD v 0).toNat < (ctx.b hidx).newNumSlots.toNat)
    (hcp_fast : checkCopyPropCertFast P.fns P.fns[idx]
      { P.fns[idx] with numSlots := (ctx.b hidx).newNumSlots }
      (ctx.slice hidx) (ctx.b hidx).pre (ctx.liveIn hidx) (ctx.cmap hidx) (ctx.b hidx).pcMap
      (ctx.cert hidx) = true)
    (hliveIdx_get : ∀ sOff, sOff < (ctx.slice hidx).size →
      (((ctx.liveIn hidx).map fun lrow =>
        buildLiveListAux lrow 0 P.fns[idx].numSlots.toNat #[]).getD sOff #[]) =
      buildLiveListAux ((ctx.liveIn hidx).getD sOff #[]) 0 P.fns[idx].numSlots.toNat #[])
    (hfrA : CertFrameRel P.fns[idx].numSlots.toNat (ctx.b hidx).newNumSlots.toNat
      ((ctx.liveIn hidx).getD k #[]) ((ctx.cmap hidx).getD k #[])
      vc dfPre pcA peA s.frame s'A.frame)
    (hspec : checkSpecWithUses P.fns P.fns[idx]
      (fun sl => vc.getD sl.toNat none)
      (fun sl => !(dfPre.getD sl.toNat false)) ((ctx.cmap hidx).getD k #[])
      ((instrDef0? ins').getD 0) ((instrDef1? ins').getD 0)
      (instrCallBases ins').1 (instrCallBases ins').2 (instrRetBase ins')
      ins ins' = true)
    (hfallChk : (if k + 1 < (ctx.slice hidx).size then
      (isTerm ins' || (ctx.b hidx).pcMap.getD (k + 1) 0 == jA + 1) else isTerm ins') = true)
    (hsuccsChk : checkSuccsFast P.fns (ctx.slice hidx).size P.fns[idx].numSlots.toNat
      (ctx.b hidx).newNumSlots.toNat
      ((ctx.liveIn hidx).map fun lrow => buildLiveListAux lrow 0 P.fns[idx].numSlots.toNat #[])
      (ctx.cmap hidx) (ctx.cert hidx) ins ((ctx.cmap hidx).getD k #[]) dfPre
      (nextOutVCFast P.fns P.fns[idx].numSlots.toNat vc ins)
      (nextOutPhysFast P.fns (ctx.b hidx).newNumSlots.toNat pcA peA ins').1
      (nextOutPhysFast P.fns (ctx.b hidx).newNumSlots.toNat pcA peA ins').2
      (constBranchDir (fun sl => vc.getD sl.toNat none) ins == some true &&
        ins' == .core (.jmp ((instrTgt? ins).getD 0)))
      ((instrDef0? ins').getD 0) ((instrDef1? ins').getD 0) (instrCallBases ins').2
      (if constBranchDir (fun sl => vc.getD sl.toNat none) ins == some true &&
          ins' == .core (.jmp ((instrTgt? ins).getD 0)) then
        match instrTgt? ins with
        | some tgt => [tgt.toNat - P.fns[idx].entry.toNat]
        | none => []
       else instrSuccs P.fns[idx].entry.toNat (ctx.slice hidx).size k ins) = true) :
    StepResult ctx.fns_size (LocalCert ctx) (SavedCert ctx) idx hidx s s' (fuel' + 1) res m' := by
  let d0 := (instrDef0? ins').getD 0
  let d1 := (instrDef1? ins').getD 0
  let argB := (instrCallBases ins').1
  let retB := (instrCallBases ins').2
  let resB := instrRetBase ins'
  let ptrSlot' := ((ctx.cmap hidx).getD k #[]).getD ptrSlot.toNat 0
  have hins'_ci : ins' = .core (.bcalli ptrSlot' argB retB arity retCount) ∧
      forEachUse P.fns P.fns[idx] ins (fun u => !(dfPre.getD (UInt16.ofNat u).toNat false)) = true ∧
      checkExtraOperands P.fns P.fns[idx] ins ((ctx.cmap hidx).getD k #[])
        d0 d1 argB resB = true := by
    unfold checkSpecWithUses at hspec; dsimp only at hspec
    by_cases hrem :
        (ins' == remapSlots (fun sl => ((ctx.cmap hidx).getD k #[]).getD sl.toNat 0)
          ((instrDef0? ins').getD 0) ((instrDef1? ins').getD 0)
          (instrCallBases ins').1 (instrCallBases ins').2 (instrRetBase ins') ins) = true
    · simp only [hrem, ↓reduceIte, Bool.and_eq_true] at hspec
      have h1 := instr_eq_of_beq hrem
      rw [hins_ci] at h1
      exact ⟨h1, hspec.1, hspec.2⟩
    · exfalso
      have hremF :
          (ins' == remapSlots (fun sl => ((ctx.cmap hidx).getD k #[]).getD sl.toNat 0)
            ((instrDef0? ins').getD 0) ((instrDef1? ins').getD 0)
            (instrCallBases ins').1 (instrCallBases ins').2 (instrRetBase ins') ins) = false :=
        Bool.eq_false_iff.mpr hrem
      simp only [hremF, Bool.false_eq_true, ↓reduceIte] at hspec
      rw [hins_ci] at hspec
      dsimp only [evalConstInstr, CoreOp.evalConst] at hspec
      cases hj : isJmp? ins' with
      | some tgt' =>
        rw [hj] at hspec; dsimp only [constBranchDir, CoreOp.constBranchDir] at hspec
        cases hspec
      | none => rw [hj] at hspec; dsimp only [checkCoreSpec] at hspec; cases hspec
  rcases hins'_ci with ⟨hins'_eq, huseM_raw, hextra_c⟩
  have hwf_c := hins_wf
  have huseL_c := huseL
  rw [hins_ci] at hwf_c huseL_c huseM_raw hextra_c
  dsimp only [Instr.wf, CoreOp.wf, forEachUse, CoreOp.forEachUse,
    checkExtraOperands, CoreOp.checkExtra] at hwf_c huseL_c huseM_raw hextra_c
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hwf_c huseL_c huseM_raw
  have hwf'_c : ptrSlot'.toNat < (ctx.b hidx).newNumSlots.toNat ∧
      argB.toNat + arity.toNat ≤ (ctx.b hidx).newNumSlots.toNat ∧
      retB.toNat + retCount.toNat ≤ (ctx.b hidx).newNumSlots.toNat := by
    rw [hins'_eq] at hins'_wf
    dsimp only [Instr.wf, CoreOp.wf] at hins'_wf
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hins'_wf
    exact ⟨hins'_wf.1.1, hins'_wf.1.2, hins'_wf.2⟩
  have hptrVal : AVM.frameGet s.frame ptrSlot = AVM.frameGet s'A.frame ptrSlot' := by
    have hu16 : (UInt16.ofNat ptrSlot.toNat).toNat = ptrSlot.toNat := by
      have h65 := UInt16.toNat_lt_size ptrSlot
      rw [UInt16.toNat_ofNat', Nat.mod_eq_of_lt h65]
    have hm := huseM_raw.1
    rw [hu16] at hm
    have hnd : dfPre.getD ptrSlot.toNat false = false := by
      cases h : dfPre.getD ptrSlot.toNat false <;> simp [h] at hm ⊢
    exact (hfrA.agree ptrSlot.toNat hwf_c.1.1 huseL_c.1 hnd).2
  have hsliceMap := checkSliceMap_spec hextra_c
  have hargs_eq : AVM.readSlice s.frame argBase.toNat arity.toNat =
      AVM.readSlice s'A.frame argB.toNat arity.toNat := by
    refine readSlice_congr argBase.toNat argB.toNat arity.toNat fun i hi => ?_
    have hlt_ns : argBase.toNat + i < P.fns[idx].numSlots.toNat := by omega
    have hl_i := (rangeAll_iff _ _ _).mp huseL_c.2 (argBase.toNat + i) (by omega) (by omega)
    have hm_i := (rangeAll_iff _ _ _).mp huseM_raw.2 (argBase.toNat + i) (by omega) (by omega)
    have hu16 : (UInt16.ofNat (argBase.toNat + i)).toNat = argBase.toNat + i := by
      have h65 := Nat.lt_trans hlt_ns (UInt16.toNat_lt_size P.fns[idx].numSlots)
      rw [UInt16.toNat_ofNat', Nat.mod_eq_of_lt h65]
    rw [hu16] at hm_i
    have hnd_i : dfPre.getD (argBase.toNat + i) false = false := by
      cases h : dfPre.getD (argBase.toNat + i) false <;> simp [h] at hm_i ⊢
    rw [← hsliceMap i hi]
    exact (hfrA.agree (argBase.toNat + i) hlt_ns hl_i hnd_i).2
  have hstep_run := hrun
  dsimp only [run] at hstep_run
  rw [hstep_s, hins_ci] at hstep_run
  dsimp only [execIns, execCore] at hstep_run
  cases hdec : decodeFnHandle? (AVM.frameGet s.frame ptrSlot) with
  | none => rw [hdec] at hstep_run; cases hstep_run
  | some fnIdx =>
    rw [hdec] at hstep_run; dsimp only at hstep_run
    cases hgetC : P.fns[fnIdx.toNat]? with
    | none => rw [hgetC] at hstep_run; cases hstep_run
    | some callee =>
      rw [hgetC] at hstep_run; dsimp only at hstep_run
      have hsigC : (callee.arity == arity && callee.retCount == retCount) = true := by
        cases h : (callee.arity == arity && callee.retCount == retCount)
        · simp only [h, Bool.false_eq_true, ↓reduceIte] at hstep_run; cases hstep_run
        · rfl
      have harC : callee.arity = arity := beq_iff_eq.mp ((Bool.and_eq_true _ _).mp hsigC).1
      have hrcC : callee.retCount = retCount := beq_iff_eq.mp ((Bool.and_eq_true _ _).mp hsigC).2
      have hcal_lt : fnIdx.toNat < P.fns.size := by
        rcases Nat.lt_or_ge fnIdx.toNat P.fns.size with h | h
        · exact h
        · rw [Array.getElem?_eq_none h] at hgetC; cases hgetC
      have hcal_eq : P.fns[fnIdx.toNat] = callee := by
        rw [Array.getElem?_eq_getElem hcal_lt] at hgetC; exact Option.some.inj hgetC
      have hgetC' : ctx.P'.fns[fnIdx.toNat]? =
          some (ctx.P'.fns[fnIdx.toNat]'(ctx.fns_size ▸ hcal_lt)) :=
        Array.getElem?_eq_getElem (ctx.fns_size ▸ hcal_lt)
      have hcal'_ar : (ctx.P'.fns[fnIdx.toNat]'(ctx.fns_size ▸ hcal_lt)).arity = arity := by
        rw [ctx.fn'_eq hcal_lt, hcal_eq, harC]
      have hcal'_rc : (ctx.P'.fns[fnIdx.toNat]'(ctx.fns_size ▸ hcal_lt)).retCount = retCount := by
        rw [ctx.fn'_eq hcal_lt, hcal_eq, hrcC]
      have hk1 : k + 1 < (ctx.slice hidx).size := hclosed_nt (by rw [hins_ci]; rfl)
      have hk1_len : k + 1 < P.fns[idx].codeLen.toNat := by
        have hsz : (ctx.slice hidx).size = P.fns[idx].codeLen.toNat :=
          extractSlice_size P.code P.fns[idx]
        omega
      have hpm1 : (ctx.b hidx).pcMap.getD (k + 1) 0 = jA + 1 := by
        have hnt' : isTerm ins' = false := by rw [hins'_eq]; rfl
        simpa [hk1, hnt'] using hfallChk
      have hj1_len : jA + 1 < (ctx.P'.fns[idx]'(ctx.fns_size ▸ hidx)).codeLen.toNat := by
        rw [ctx.fn'_codeLen hidx, ← hpm1]; exact (hcmAll (k + 1) hk1).1
      have hk1_mem : k + 1 ∈ instrSuccs P.fns[idx].entry.toNat (ctx.slice hidx).size k ins :=
        mem_instrSuccs_fallthrough (by rw [hins_ci]; rfl) hk1
      have hfoldF : (constBranchDir (fun sl => vc.getD sl.toNat none) ins == some true &&
          ins' == .core (.jmp ((instrTgt? ins).getD 0))) = false := by
        rw [hins_ci]; rfl
      rw [hfoldF] at hsuccsChk; simp only [Bool.false_eq_true, ↓reduceIte] at hsuccsChk
      have hedge1 := (checkSuccsFast_spec _ _ _ _ _ _ _ _ _ _ _ _ _ false d0 d1 retB _
        hsuccsChk (k + 1) hk1_mem).2
      rw [hliveIdx_get (k + 1) hk1] at hedge1
      unfold checkSuccEdgeFast at hedge1
      simp only [Bool.and_eq_true] at hedge1
      rcases hedge1 with ⟨⟨⟨⟨hreach1, hsubVC⟩, hsubPC⟩, hsubPE⟩, hfrm1⟩
      have hstep1 : checkCertStepFast P.fns P.fns[idx]
          { P.fns[idx] with numSlots := (ctx.b hidx).newNumSlots }
          (ctx.slice hidx) (ctx.b hidx).pre (ctx.liveIn hidx)
          ((ctx.liveIn hidx).map fun lrow =>
            buildLiveListAux lrow 0 P.fns[idx].numSlots.toNat #[])
          (ctx.cmap hidx) (ctx.b hidx).pcMap (ctx.cert hidx) (k + 1) = true := by
        unfold checkCopyPropCertFast at hcp_fast
        simp only [Bool.and_eq_true] at hcp_fast
        exact checkAllStepsFast_spec _ _ _ _ _ _ _ _ _ _ 0 (ctx.slice hidx).size hcp_fast.2
          (k + 1) (Nat.zero_le _) hk1 hreach1
      unfold checkCertStepFast at hstep1
      simp only [Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true] at hstep1
      rcases hstep1 with ⟨⟨⟨⟨⟨⟨hvc1_sz, hdf1_sz⟩, hpc1_sz⟩, hpe1_sz⟩, hdf1_wf⟩, hpe1_lt⟩, _⟩
      have hstepP : step P s = .next
          { pc := callee.entry.toNat
            frame := AVM.initFrame callee.numSlots.toNat
              (AVM.readSlice s.frame argBase.toNat arity.toNat)
            retCount := callee.retCount.toNat
            mem := s.mem
            stk := ⟨s.pc + 1, s.frame, s.retCount, retBase⟩ :: s.stk } := by
        rw [hstep_s, hins_ci]; dsimp only [execIns, execCore]
        simp only [hdec, hgetC, harC, hrcC, beq_self_eq_true, Bool.and_self, ↓reduceIte]
      have hstepP' : step ctx.P' s'A = .next
          { pc := (ctx.P'.fns[fnIdx.toNat]'(ctx.fns_size ▸ hcal_lt)).entry.toNat
            frame := AVM.initFrame
              (ctx.P'.fns[fnIdx.toNat]'(ctx.fns_size ▸ hcal_lt)).numSlots.toNat
              (AVM.readSlice s.frame argBase.toNat arity.toNat)
            retCount := callee.retCount.toNat
            mem := s'A.mem
            stk := ⟨s'A.pc + 1, s'A.frame, s'A.retCount, retB⟩ :: s'A.stk } := by
        dsimp only [step]; rw [hcode'A, hins'_eq]
        dsimp only [remapInstr, CoreOp.remapTgt, execIns, execCore]
        rw [← hptrVal]
        simp only [hdec, hgetC', hcal'_ar, hcal'_rc, beq_self_eq_true, Bool.and_self,
          ↓reduceIte, ← hargs_eq, hrcC]
      have hcalRcEq : P.fns[fnIdx.toNat].retCount.toNat = retCount.toNat := by
        rw [hcal_eq, hrcC]
      refine StepResult.callStep 1 ((jA - j0) + 1) (Nat.zero_lt_one)
        (Nat.succ_le_succ (Nat.zero_le _))
        fnIdx.toNat hcal_lt _ _ (runSteps_one hstepP)
        (runSteps_add hpfxRun (runSteps_one hstepP'))
        ⟨s.pc + 1, s.frame, s.retCount, retBase⟩ ⟨s'A.pc + 1, s'A.frame, s'A.retCount, retB⟩
        (k + 1) (jA + 1) hk1_len hj1_len rfl (by simp [hsA])
        (by dsimp only; omega) (by dsimp only; omega) hrc hrc'A ?_
        hmemA (by dsimp only; rw [hcal_eq]) rfl (by dsimp only; rw [hcal_eq])
        (by dsimp only; rw [hcal_eq]) (hcal_eq ▸ ctx.init_ok fnIdx.toNat hcal_lt _)
      refine ⟨hk1, hpm1.symm, by rw [hcalRcEq]; exact hwf_c.2,
        by rw [hcalRcEq]; exact hwf'_c.2.2, hfrA.f_len, hfrA.f'_len,
        hreach1, hvc1_sz, hdf1_sz, hpc1_sz, hpe1_sz, ?_, ?_, ?_, ?_, ?_⟩
      · intro v hv hdf
        rcases hdf1_wf with hem | hchk
        · rw [array_getD_of_isEmpty _ false v hem] at hdf; cases hdf
        · exact checkDefdAux_spec _ _ _ 0 _ hchk v (Nat.zero_le _) hv hdf
      · intro v c hv hvc1
        have hc' := optSub_spec hsubVC v hv c hvc1
        dsimp only [nextOutVCFast] at hc'
        rw [hins_ci] at hc'
        dsimp only [isIncjlt?, instrCallInfo?, CoreOp.callInfo?,
          instrCallTableInfo?, CoreOp.callTableInfo?,
          instrCallIndInfo?, CoreOp.callIndInfo?] at hc'
        split at hc'
        · next hem => rw [array_getD_of_isEmpty vc none v hem] at hc'; cases hc'
        · obtain ⟨hout, h0⟩ := clearOptRange_get retBase.toNat retCount.toNat vc hc'
          exact ⟨by rw [hcalRcEq]; exact hout, hfrA.vc_ok v hv c h0⟩
      · intro p c hp hpc1
        have hc' := optSub_spec hsubPC p hp c hpc1
        dsimp only [nextOutPhysFast] at hc'
        rw [hins'_eq] at hc'
        dsimp only [isMovI?, isCopyInstr, CoreOp.isCopy, instrCallInfo?, CoreOp.callInfo?,
          instrCallTableInfo?, CoreOp.callTableInfo?,
          instrCallIndInfo?, CoreOp.callIndInfo?] at hc'
        split at hc'
        · next hem =>
          rw [array_getD_of_isEmpty pcA none p ((Bool.and_eq_true _ _).mp hem).1] at hc'
          cases hc'
        · obtain ⟨hout, h0⟩ := clearOptRange_get retB.toNat retCount.toNat pcA hc'
          exact ⟨by rw [hcalRcEq]; exact hout, hfrA.pc_ok p hp c h0⟩
      · intro p q hp hpe1
        have hq' := optSub_spec hsubPE p hp q hpe1
        dsimp only [nextOutPhysFast] at hq'
        rw [hins'_eq] at hq'
        dsimp only [isMovI?, isCopyInstr, CoreOp.isCopy, instrCallInfo?, CoreOp.callInfo?,
          instrCallTableInfo?, CoreOp.callTableInfo?,
          instrCallIndInfo?, CoreOp.callIndInfo?] at hq'
        have hqlt : q.toNat < (ctx.b hidx).newNumSlots.toNat := by
          rcases hpe1_lt with hem | hchk
          · rw [array_getD_of_isEmpty _ none p hem] at hpe1; cases hpe1
          · exact checkPeBoundsAux_spec _ 0 _ hchk p (Nat.zero_le _) hp q hpe1
        split at hq'
        · next hem =>
          rw [array_getD_of_isEmpty peA none p ((Bool.and_eq_true _ _).mp hem).2] at hq'
          cases hq'
        · obtain ⟨houtP, houtQ, h0⟩ := peKillRange_get retB.toNat retCount.toNat peA hq'
          exact ⟨hqlt, by rw [hcalRcEq]; exact houtP, by rw [hcalRcEq]; exact houtQ,
            hfrA.pe_ok p hp q h0⟩
      · intro v hv hl1 hnd1
        have hcv_lt := (hcmAll (k + 1) hk1).2.2 v hv hl1
        refine ⟨hcv_lt, ?_⟩
        obtain ⟨idxL, hidxL, hvEq⟩ :=
          buildLiveListAux_mem ((ctx.liveIn hidx).getD (k + 1) #[]) P.fns[idx].numSlots.toNat
            hv hl1
        have hel := checkFrameAux_spec P.fns _ ((ctx.cert hidx).defd.getD (k + 1) #[])
          ((ctx.cmap hidx).getD (k + 1) #[]) ins ((ctx.cmap hidx).getD k #[]) dfPre _ _ _
          false false d0 d1 retB 0 hfrm1 idxL hidxL (Nat.zero_le _)
        rw [hvEq] at hel
        unfold checkEdgeLiveVar at hel
        rw [hins_ci] at hel
        dsimp only [instrDef0?, CoreOp.def0?, instrDef1?, CoreOp.def1?,
          instrCallInfo?, CoreOp.callInfo?, instrCallTableInfo?, CoreOp.callTableInfo?,
          instrCallIndInfo?, CoreOp.callIndInfo?] at hel
        simp only [hnd1, Bool.false_eq_true, ↓reduceIte] at hel
        by_cases hin : retBase.toNat ≤ v ∧ v < retBase.toNat + P.fns[fnIdx.toNat].retCount.toNat
        · have hinB : inRange retBase.toNat retCount.toNat v = true :=
            (inRange_iff _ _ _).mpr (hcalRcEq ▸ hin)
          simp only [hin]
          simpa [hinB] using hel
        · have hinB : inRange retBase.toNat retCount.toNat v = false := by
            cases hb0 : inRange retBase.toNat retCount.toNat v
            · rfl
            · exact absurd (hcalRcEq.symm ▸ (inRange_iff _ _ _).mp hb0) hin
          simp only [hin, ↓reduceIte]
          simp only [hinB, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true,
            Bool.not_eq_true', beq_iff_eq] at hel
          rcases hel with ⟨⟨hma, hcv_eq⟩, hout'⟩
          have hnd_v : isDefSlot P.fns ins v = false := by
            unfold isDefSlot; rw [hins_ci]
            dsimp only [instrCallInfo?, CoreOp.callInfo?,
              instrCallTableInfo?, CoreOp.callTableInfo?,
              instrCallIndInfo?, CoreOp.callIndInfo?]; exact hinB
          have hlk := hlback (k + 1) hk1_mem v hv hl1 hnd_v
          have hout'_p : ¬ (retB.toNat ≤ (((ctx.cmap hidx).getD (k + 1) #[]).getD v 0).toNat ∧
              (((ctx.cmap hidx).getD (k + 1) #[]).getD v 0).toNat <
                retB.toNat + P.fns[fnIdx.toNat].retCount.toNat) := by
            intro hbad
            have hbadB : inRange retB.toNat retCount.toNat
                (((ctx.cmap hidx).getD k #[]).getD v 0).toNat = true := by
              rw [← hcv_eq]; exact (inRange_iff _ _ _).mpr (hcalRcEq ▸ hbad)
            rw [hbadB] at hout'; cases hout'
          exact ⟨hout'_p, by rw [hcv_eq]; exact (hfrA.agree v hv hlk hma).2⟩

public theorem SACtx.step_sim_ret {P : Prog} (ctx : SACtx P)
    {idx k j0 jA fuel' : Nat} (hidx : idx < P.fns.size)
    {s s' s'A : AVM.State} {ins ins' : Instr} {resBase : Slot}
    {vc : Array (Option UInt64)} {dfPre : Array Bool}
    {pcA : Array (Option UInt64)} {peA : Array (Option Slot)}
    {res : List UInt64} {m' : Mem 64}
    (hrc : s.retCount = P.fns[idx].retCount.toNat)
    (hrc'A : s'A.retCount = P.fns[idx].retCount.toNat)
    (hmemA : s.mem = s'A.mem)
    (hsA : s'A.stk = s'.stk)
    (hpfxRun : runSteps ctx.P' (jA - j0) s' = some s'A)
    (hcode_s : P.code[s.pc]? = some ins)
    (hcode'A : ctx.P'.code[s'A.pc]? =
      some (remapInstr (ctx.b hidx).pcMap P.fns[idx].entry.toNat
        (ctx.P'.fns[idx]'(ctx.fns_size ▸ hidx)).entry.toNat ins'))
    (hins_ret : ins = .core (.bret resBase))
    (hins_wf : ins.wf P.fns P.fns[idx] = true)
    (huseL : forEachUse P.fns P.fns[idx] ins
      (fun u => ((ctx.liveIn hidx).getD k #[]).getD u false) = true)
    (hfrA : CertFrameRel P.fns[idx].numSlots.toNat (ctx.b hidx).newNumSlots.toNat
      ((ctx.liveIn hidx).getD k #[]) ((ctx.cmap hidx).getD k #[])
      vc dfPre pcA peA s.frame s'A.frame)
    (hspec : checkSpecWithUses P.fns P.fns[idx]
      (fun sl => vc.getD sl.toNat none)
      (fun sl => !(dfPre.getD sl.toNat false)) ((ctx.cmap hidx).getD k #[])
      ((instrDef0? ins').getD 0) ((instrDef1? ins').getD 0)
      (instrCallBases ins').1 (instrCallBases ins').2 (instrRetBase ins')
      ins ins' = true) :
    StepResult ctx.fns_size (LocalCert ctx) (SavedCert ctx) idx hidx s s' (fuel' + 1) res m' := by
  let d0 := (instrDef0? ins').getD 0
  let d1 := (instrDef1? ins').getD 0
  let argB := (instrCallBases ins').1
  let retB := (instrCallBases ins').2
  let resB := instrRetBase ins'
  have hins'_ret : ins' = .core (.bret resB) ∧
      forEachUse P.fns P.fns[idx] ins (fun u => !(dfPre.getD (UInt16.ofNat u).toNat false)) = true ∧
      checkSliceMap ((ctx.cmap hidx).getD k #[]) resBase.toNat P.fns[idx].retCount.toNat resB =
        true := by
    unfold checkSpecWithUses at hspec; dsimp only at hspec
    by_cases hrem :
        (ins' == remapSlots (fun sl => ((ctx.cmap hidx).getD k #[]).getD sl.toNat 0)
          ((instrDef0? ins').getD 0) ((instrDef1? ins').getD 0)
          (instrCallBases ins').1 (instrCallBases ins').2 (instrRetBase ins') ins) = true
    · simp only [hrem, ↓reduceIte, Bool.and_eq_true] at hspec
      have h1 := instr_eq_of_beq hrem; rw [hins_ret] at h1
      have hex := hspec.2; rw [hins_ret] at hex
      exact ⟨h1, hspec.1, hex⟩
    · exfalso
      have hremF :
          (ins' == remapSlots (fun sl => ((ctx.cmap hidx).getD k #[]).getD sl.toNat 0)
            ((instrDef0? ins').getD 0) ((instrDef1? ins').getD 0)
            (instrCallBases ins').1 (instrCallBases ins').2 (instrRetBase ins') ins) = false :=
        Bool.eq_false_iff.mpr hrem
      simp only [hremF, Bool.false_eq_true, ↓reduceIte] at hspec
      rw [hins_ret] at hspec
      dsimp only [evalConstInstr, CoreOp.evalConst] at hspec
      cases hj : isJmp? ins' with
      | some tgt' =>
        rw [hj] at hspec; dsimp only [constBranchDir, CoreOp.constBranchDir] at hspec
        cases hspec
      | none => rw [hj] at hspec; dsimp only [checkCoreSpec] at hspec; cases hspec
  rcases hins'_ret with ⟨hins'_eq, huseM_raw, hsm⟩
  have hwf_r := hins_wf
  have huseL_r := huseL
  rw [hins_ret] at hwf_r huseL_r huseM_raw
  have hwf_ret : resBase.toNat + P.fns[idx].retCount.toNat ≤ P.fns[idx].numSlots.toNat :=
    of_decide_eq_true hwf_r
  have hsliceMap := checkSliceMap_spec hsm
  have hres_eq : AVM.readSlice s.frame resBase.toNat s.retCount =
      AVM.readSlice s'A.frame resB.toNat s'A.retCount := by
    rw [hrc, hrc'A]
    refine readSlice_congr resBase.toNat resB.toNat P.fns[idx].retCount.toNat fun i hi => ?_
    have hlt_ns : resBase.toNat + i < P.fns[idx].numSlots.toNat := by omega
    have hl_i := (rangeAll_iff _ _ _).mp huseL_r (resBase.toNat + i) (by omega) (by omega)
    have hm_i := (rangeAll_iff _ _ _).mp huseM_raw (resBase.toNat + i) (by omega) (by omega)
    have hu16 : (UInt16.ofNat (resBase.toNat + i)).toNat = resBase.toNat + i := by
      have h65 := Nat.lt_trans hlt_ns (UInt16.toNat_lt_size P.fns[idx].numSlots)
      rw [UInt16.toNat_ofNat', Nat.mod_eq_of_lt h65]
    rw [hu16] at hm_i
    have hnd_i : dfPre.getD (resBase.toNat + i) false = false := by
      cases h : dfPre.getD (resBase.toNat + i) false <;> simp [h] at hm_i ⊢
    rw [← hsliceMap i hi]
    exact (hfrA.agree (resBase.toNat + i) hlt_ns hl_i hnd_i).2
  rw [hins_ret] at hcode_s
  rw [hins'_eq] at hcode'A
  exact StepResult.retStep 0 (jA - j0) (Nat.zero_lt_succ _) s s'A resBase resB
    rfl hpfxRun rfl hsA hmemA hrc hrc'A hcode_s hcode'A hres_eq


end LeanQbe.T.FastInterp.RB64
