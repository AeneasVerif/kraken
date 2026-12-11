/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.FastInterp.Fuse
public import LeanQbe.T.FastInterp.ProgClosed
public import LeanQbe.T.FastInterp.Descr
public import LeanQbe.T.FastInterp.AVMFrameLemmas
import LeanQbe.T.OpsLemmas
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Native.InterpArenaBytes
import LeanQbe.T.FastInterp.WordLemmas
import LeanQbe.T.Logic.FrameCalc.FcFields
meta import LeanQbe.T.Logic.FrameCalc.FcFields

/-!
# Liveness, WF, and Single-Step Simulation Lemmas for `Fuse` (`LeanQbe.T.FastInterp.FuseLiveLemmas`)

Provides the structural foundation for `FuseLemmas`:
* `fuse_wf : Prog.wf P = true → Prog.wf (fuse P) = true`
* `fuse_closed : P.closed = true → (fuse P).closed = true`
* `buildAllFns_inv` & `emitAllFns_inv` extracting per-function validated invariants from `fuse P`.
* `FrameAgree`, `StackRel_L`, `StateRel_L` invariant definitions and single-instruction
  simulation (`step_len1_sim`) covering all 78 `Instr` constructors when emitted unfused.
-/

set_option autoImplicit false

namespace LeanQbe.T.FastInterp

open LeanQbe.T LeanQbe.T.Native

/-! ## 1. Bounded Quantifiers & Slice Helpers -/

public theorem allBelow_iff (n : Nat) (p : Nat → Bool) :
    allBelow n p = true ↔ ∀ i, i < n → p i = true := by
  induction n with
  | zero =>
    change true = true ↔ _
    exact ⟨fun _ i hi => absurd hi (Nat.not_lt_zero i), fun _ => rfl⟩
  | succ k ih =>
    change (allBelow k p && p k) = true ↔ _
    rw [Bool.and_eq_true, ih]
    constructor
    · intro ⟨hk, hp⟩ i hi
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
      · exact hk i hlt
      · exact hp
    · intro h
      exact ⟨fun i hi => h i (Nat.lt_succ_of_lt hi), h k (Nat.lt_succ_self k)⟩

public theorem rangeAll_iff (base count : Nat) (p : Nat → Bool) :
    rangeAll base count p = true ↔ ∀ i, base ≤ i → i < base + count → p i = true := by
  induction count generalizing base with
  | zero =>
    change true = true ↔ _
    exact ⟨fun _ i h1 h2 => by omega, fun _ => rfl⟩
  | succ k ih =>
    change (p base && rangeAll (base + 1) k p) = true ↔ _
    rw [Bool.and_eq_true, ih (base + 1)]
    constructor
    · intro ⟨hb, hr⟩ i h1 h2
      rcases Nat.eq_or_lt_of_le h1 with rfl | hlt
      · exact hb
      · exact hr i hlt (by omega)
    · intro h
      exact ⟨h base (Nat.le_refl _) (by omega),
        fun i h1 h2 => h i (by omega) (by omega)⟩

public theorem inRange_iff (base count v : Nat) :
    inRange base count v = true ↔ base ≤ v ∧ v < base + count := by
  simp [inRange, Bool.and_eq_true, decide_eq_true_eq]

public theorem extractSlice_size (code : Array Instr) (fn : FnInfo) :
    (extractSlice code fn).size = fn.codeLen.toNat := by
  simp [extractSlice]

public theorem extractSlice_get {code : Array Instr} {fn : FnInfo} {k : Nat}
    (hk : k < fn.codeLen.toNat) :
    (extractSlice code fn)[k]'(by simpa [extractSlice_size] using hk) =
      code.getD (fn.entry.toNat + k) .trap := by
  simp [extractSlice]

public theorem wfRange_get {code : Array Instr} {fns : Array FnInfo} {fn : FnInfo} :
    ∀ start count k, wfRange code fns fn start count = true → k < count →
      ∃ ins, code[start + k]? = some ins ∧ ins.wf fns fn = true := by
  intro start count
  induction count generalizing start with
  | zero => intro _ _ hk; cases hk
  | succ m ih =>
    intro k hwf hk
    dsimp only [wfRange] at hwf
    cases hget : code[start]? with
    | none => rw [hget] at hwf; cases hwf
    | some ins0 =>
      rw [hget] at hwf; dsimp only at hwf
      simp only [Bool.and_eq_true] at hwf
      cases k with
      | zero =>
        refine ⟨ins0, ?_, hwf.1⟩
        simpa [Nat.add_zero] using hget
      | succ k' =>
        obtain ⟨ins, h1, h2⟩ := ih (start + 1) k' hwf.2 (by omega)
        refine ⟨ins, ?_, h2⟩
        have hadd : start + 1 + k' = start + (k' + 1) := by omega
        rwa [← hadd]

public theorem isTerm_eq_isTerminator (ins : Instr) :
    isTerm ins = ins.isTerminator := by
  cases ins <;> rfl

public theorem progClosed_eq_closed (P : Prog) :
    progClosed P = P.closed := by
  dsimp only [progClosed, Prog.closed]
  have hfn : (fnClosed P.code) = (FnInfo.closed P.code) := by
    funext fn
    dsimp only [fnClosed, FnInfo.closed]
    cases P.code[fn.entry.toNat + fn.codeLen.toNat - 1]? with
    | none => rfl
    | some ins => exact isTerm_eq_isTerminator ins
  rw [hfn]

private theorem array_getD_lt {α : Type} (xs : Array α) {i : Nat} (d : α) (hi : i < xs.size) :
    xs.getD i d = xs[i] := by
  simp [Array.getD, hi]

/-! ## 2. `remapInstr` Semantics and Well-Formedness -/

public theorem remapInstr_isTerm (pm : Array Nat) (e ne : Nat) (ins : Instr) :
    isTerm (remapInstr pm e ne ins) = isTerm ins := by
  cases ins <;> rfl

public theorem remapInstr_wf {fns fns' : Array FnInfo} {fn fn' : FnInfo}
    {pm : Array Nat} {e : Nat} {ins : Instr}
    (hfns_sz : fns'.size = fns.size)
    (hfns_sig : ∀ (i : Nat) (h1 : i < fns.size) (h2 : i < fns'.size),
      fns'[i].arity = fns[i].arity ∧ fns'[i].retCount = fns[i].retCount)
    (hsig : fn'.arity = fn.arity ∧ fn'.retCount = fn.retCount ∧ fn'.numSlots = fn.numSlots)
    (hwf : ins.wf fns fn = true)
    (htgt : ∀ tgt, instrTgt? ins = some tgt →
      tgtInRange fn' (UInt32.ofNat (fn'.entry.toNat + pm.getD (tgt.toNat - e) 0)) = true) :
    (remapInstr pm e fn'.entry.toNat ins).wf fns' fn' = true := by
  rcases hsig with ⟨_, hrc, hns⟩
  cases ins <;> (
    dsimp only [remapInstr, Instr.wf] at hwf ⊢
    try simp only [hns, hrc] at hwf ⊢)
  all_goals try exact hwf
  all_goals try (exact htgt _ rfl)
  all_goals try (
    simp only [Bool.and_eq_true] at hwf ⊢
    exact ⟨hwf.1, htgt _ rfl⟩)
  case call fnIdx argBase retBase =>
    cases hget : fns[fnIdx.toNat]? with
    | none => simp [hget] at hwf
    | some callee =>
      simp only [hget] at hwf
      have hlt : fnIdx.toNat < fns.size := by
        rcases Nat.lt_or_ge fnIdx.toNat fns.size with hlt | hge
        · exact hlt
        · rw [Array.getElem?_eq_none hge] at hget; cases hget
      have hlt' : fnIdx.toNat < fns'.size := by omega
      have hget' : fns'[fnIdx.toNat]? = some fns'[fnIdx.toNat] :=
        Array.getElem?_eq_getElem hlt'
      have hcal : fns[fnIdx.toNat] = callee := by
        have := Array.getElem?_eq_getElem hlt
        rw [this] at hget; exact Option.some.inj hget
      have hsig_cal := hfns_sig fnIdx.toNat hlt hlt'
      rw [hget']
      simpa [hcal, hsig_cal.1, hsig_cal.2] using hwf

/-! ## 3. `buildAllFns` and `emitAllFns` Extraction + `fuse_wf` / `fuse_closed` -/

public structure BuildOk (P : Prog) (b : FnBuild) : Prop where
  slice_eq : b.slice = extractSlice P.code b.fn
  live_ok : checkFnLive P.fns b.fn b.slice b.liveIn = true
  scan_ok : verifyScan P.fns b.fn b.slice b.liveIn b.pre b.pcMap b.bounds = true

private theorem buildAllFns_aux (P : Prog) (i : Nat) (acc : Array FnBuild)
    (tot : Nat) (anyFused : Bool) (builds : Array FnBuild) (totOut : Nat)
    (hi_le : i ≤ P.fns.size)
    (hacc_sz : acc.size = i)
    (hacc_ok : ∀ (k : Nat) (hk : k < i),
      let b := acc[k]'(hacc_sz ▸ hk)
      b.fn = P.fns[k]'(Nat.lt_of_lt_of_le hk hi_le) ∧ BuildOk P b)
    (htot : tot = acc.foldl (fun s b => s + b.pre.size) 0)
    (hres : buildAllFns P i acc tot anyFused = some (builds, totOut)) :
    ∃ (hbsz : builds.size = P.fns.size), totOut < 2 ^ 32 ∧
      totOut = builds.foldl (fun s b => s + b.pre.size) 0 ∧
      (∀ (k : Nat) (hk : k < P.fns.size),
        let b := builds[k]'(hbsz ▸ hk)
        b.fn = P.fns[k] ∧ BuildOk P b) := by
  unfold buildAllFns at hres
  split at hres
  · next hi =>
    dsimp only at hres
    split at hres
    · cases hres
    · next hlive =>
      split at hres
      · cases hres
      · next hscan =>
        have hlive' : checkFnLive P.fns P.fns[i] (extractSlice P.code P.fns[i])
            (computeLiveHints P.fns P.fns[i] (extractSlice P.code P.fns[i])) = true := by
          simpa using hlive
        have hscan' : verifyScan P.fns P.fns[i] (extractSlice P.code P.fns[i])
            (computeLiveHints P.fns P.fns[i] (extractSlice P.code P.fns[i]))
            (scanSlice (computeTargets P.fns[i].entry.toNat (extractSlice P.code P.fns[i]))
              (extractSlice P.code P.fns[i])
              (computeLiveHints P.fns P.fns[i] (extractSlice P.code P.fns[i]))
              P.fns[i].entry.toNat).pre
            (scanSlice (computeTargets P.fns[i].entry.toNat (extractSlice P.code P.fns[i]))
              (extractSlice P.code P.fns[i])
              (computeLiveHints P.fns P.fns[i] (extractSlice P.code P.fns[i]))
              P.fns[i].entry.toNat).pcMap
            (scanSlice (computeTargets P.fns[i].entry.toNat (extractSlice P.code P.fns[i]))
              (extractSlice P.code P.fns[i])
              (computeLiveHints P.fns P.fns[i] (extractSlice P.code P.fns[i]))
              P.fns[i].entry.toNat).bounds = true := by
          simpa using hscan
        let nb : FnBuild := ⟨P.fns[i], extractSlice P.code P.fns[i],
          computeLiveHints P.fns P.fns[i] (extractSlice P.code P.fns[i]),
          (scanSlice (computeTargets P.fns[i].entry.toNat (extractSlice P.code P.fns[i]))
            (extractSlice P.code P.fns[i])
            (computeLiveHints P.fns P.fns[i] (extractSlice P.code P.fns[i]))
            P.fns[i].entry.toNat).pre,
          (scanSlice (computeTargets P.fns[i].entry.toNat (extractSlice P.code P.fns[i]))
            (extractSlice P.code P.fns[i])
            (computeLiveHints P.fns P.fns[i] (extractSlice P.code P.fns[i]))
            P.fns[i].entry.toNat).pcMap,
          (scanSlice (computeTargets P.fns[i].entry.toNat (extractSlice P.code P.fns[i]))
            (extractSlice P.code P.fns[i])
            (computeLiveHints P.fns P.fns[i] (extractSlice P.code P.fns[i]))
            P.fns[i].entry.toNat).bounds⟩
        refine buildAllFns_aux P (i + 1) (acc.push nb) (tot + nb.pre.size) _
          builds totOut (by omega) (by simp [hacc_sz]) ?_ ?_ hres
        · intro k hk
          rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | heq
          · have hlt_acc : k < acc.size := by omega
            have hget : (acc.push nb)[k]'(by simp [hacc_sz]; omega) = acc[k]'hlt_acc :=
              Array.getElem_push_lt hlt_acc
            simpa [hget] using hacc_ok k hlt
          · subst k
            have hget : (acc.push nb)[acc.size]'(by simp) = nb := Array.getElem_push_eq
            have heq' : (acc.push nb)[i]'(by simp [hacc_sz]) = nb := by
              simpa [hacc_sz] using hget
            rw [heq']
            exact ⟨rfl, ⟨rfl, hlive', hscan'⟩⟩
        · rw [Array.foldl_push, htot]
  · next hge =>
    have hi_eq : i = P.fns.size := by omega
    split at hres
    · next hcond =>
      rcases hres with ⟨rfl, rfl⟩
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
      refine ⟨by omega, hcond.2, htot, ?_⟩
      intro k hk
      simpa [hi_eq] using hacc_ok k (by omega)
    · cases hres
  termination_by P.fns.size - i

public theorem buildAllFns_inv {P : Prog} {builds : Array FnBuild} {tot : Nat}
    (h : buildAllFns P 0 #[] 0 false = some (builds, tot)) :
    ∃ (hbsz : builds.size = P.fns.size), tot < 2 ^ 32 ∧
      tot = builds.foldl (fun s b => s + b.pre.size) 0 ∧
      (∀ (k : Nat) (hk : k < P.fns.size),
        let b := builds[k]'(hbsz ▸ hk)
        b.fn = P.fns[k] ∧ BuildOk P b) :=
  buildAllFns_aux P 0 #[] 0 false builds tot (Nat.zero_le _) rfl
    (fun _ hk => absurd hk (Nat.not_lt_zero _)) rfl h

@[expose] public def prefixPreSize (builds : Array FnBuild) (idx : Nat) : Nat :=
  (builds.extract 0 idx).foldl (fun s b => s + b.pre.size) 0

private theorem prefixPreSize_zero (builds : Array FnBuild) :
    prefixPreSize builds 0 = 0 := by
  simp [prefixPreSize]

public theorem prefixPreSize_succ {builds : Array FnBuild} {i : Nat} (hi : i < builds.size) :
    prefixPreSize builds (i + 1) = prefixPreSize builds i + builds[i].pre.size := by
  unfold prefixPreSize
  have hex : builds.extract 0 (i + 1) = (builds.extract 0 i).push builds[i] := by
    apply Array.ext
    · simp [Nat.min_eq_left (by omega : i + 1 ≤ builds.size)]
    · intro j hj1 hj2
      simp only [Array.getElem_extract, Nat.zero_add, Array.getElem_push]
      split
      · rfl
      · next hge =>
        have : j = i := by
          simp only [Array.size_extract, Nat.sub_zero, Nat.min_eq_left (Nat.le_of_lt hi)] at hge
          simp only [Array.size_extract, Nat.sub_zero,
            Nat.min_eq_left (by omega : i + 1 ≤ builds.size)] at hj1
          omega
        subst this; rfl
  rw [hex, Array.foldl_push]

public theorem prefixPreSize_full (builds : Array FnBuild) :
    prefixPreSize builds builds.size = builds.foldl (fun s b => s + b.pre.size) 0 := by
  simp [prefixPreSize]

private theorem prefixPreSize_mono (builds : Array FnBuild) : ∀ a b,
    a ≤ b → b ≤ builds.size → prefixPreSize builds a ≤ prefixPreSize builds b := by
  intro a b hab hb
  induction hd : b - a generalizing b with
  | zero =>
    have : b = a := by omega
    subst this; exact Nat.le_refl _
  | succ m ih =>
    have hlt : b - 1 < builds.size := by omega
    have hstep := prefixPreSize_succ hlt
    have hsub : b - 1 + 1 = b := by omega
    rw [hsub] at hstep
    have hle := ih (b - 1) (by omega) (by omega) (by omega)
    omega

public theorem prefixPreSize_le_full (builds : Array FnBuild) : ∀ k ≤ builds.size,
    prefixPreSize builds k ≤ prefixPreSize builds builds.size :=
  fun k hk => prefixPreSize_mono builds k builds.size hk (Nat.le_refl _)

private theorem emitAllFns_aux (fnNames : Array String) (builds : Array FnBuild)
    (tot : Nat) (htot : tot = prefixPreSize builds builds.size) (htot_lt : tot < 2 ^ 32)
    (i curEntry : Nat) (codeAcc : Array Instr) (fnsAcc : Array FnInfo)
    (callTables : Array (Array UInt32))
    (hi : i ≤ builds.size)
    (hcur : curEntry = prefixPreSize builds i)
    (hcode_sz : codeAcc.size = curEntry)
    (hfns_sz : fnsAcc.size = i)
    (hprev : ∀ (k : Nat) (hk : k < i),
      let fn' := fnsAcc[k]'(hfns_sz ▸ hk)
      let b := builds[k]'(Nat.lt_of_lt_of_le hk hi)
      fn'.entry.toNat = prefixPreSize builds k ∧
      fn'.codeLen.toNat = b.pre.size ∧
      fn'.arity = b.fn.arity ∧ fn'.retCount = b.fn.retCount ∧
      fn'.numSlots = b.fn.numSlots ∧
      ∀ (j : Nat) (hj : j < b.pre.size),
        codeAcc[prefixPreSize builds k + j]? =
          some (remapInstr b.pcMap b.fn.entry.toNat (prefixPreSize builds k)
            (b.pre[j]'hj))) :
    let P' := emitAllFns fnNames builds i curEntry codeAcc fnsAcc callTables
    P'.fnNames = fnNames ∧
    ∃ (hfns_eq : P'.fns.size = builds.size),
      P'.code.size = tot ∧
      (∀ (k : Nat) (hk : k < builds.size),
        let fn' := P'.fns[k]'(hfns_eq ▸ hk)
        let b := builds[k]'hk
        fn'.entry.toNat = prefixPreSize builds k ∧
        fn'.codeLen.toNat = b.pre.size ∧
        fn'.arity = b.fn.arity ∧ fn'.retCount = b.fn.retCount ∧
        fn'.numSlots = b.fn.numSlots ∧
        ∀ (j : Nat) (hj : j < b.pre.size),
          P'.code[prefixPreSize builds k + j]? =
            some (remapInstr b.pcMap b.fn.entry.toNat (prefixPreSize builds k)
              (b.pre[j]'hj))) := by
  unfold emitAllFns
  split
  · next hilt =>
    dsimp only
    let b := builds[i]
    let remapped := b.pre.map (remapInstr b.pcMap b.fn.entry.toNat curEntry)
    let fn' : FnInfo := {
      entry := UInt32.ofNat curEntry
      codeLen := UInt32.ofNat b.pre.size
      arity := b.fn.arity
      retCount := b.fn.retCount
      numSlots := b.fn.numSlots
    }
    have hsucc := prefixPreSize_succ hilt
    have hle_full : prefixPreSize builds (i + 1) ≤ tot := by
      rw [htot]; exact prefixPreSize_le_full builds (i + 1) hilt
    have hcur_lt : curEntry < 2 ^ 32 := by omega
    have hlen_lt : b.pre.size < 2 ^ 32 := by dsimp [b]; omega
    refine emitAllFns_aux fnNames builds tot htot htot_lt (i + 1) (curEntry + b.pre.size)
      (codeAcc ++ remapped) (fnsAcc.push fn') callTables (by omega)
      (by rw [hcur, hsucc]) (by simp [remapped, hcode_sz]) (by simp [hfns_sz]) ?_
    intro k hk
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | heq
    · obtain ⟨he, hcl, ha, hrc, hns, hcode⟩ := hprev k hlt
      have hfn_eq : (fnsAcc.push fn')[k]'(by simp [hfns_sz]; omega) =
          fnsAcc[k]'(by omega) := Array.getElem_push_lt (by omega)
      refine ⟨by simpa [hfn_eq] using he, by simpa [hfn_eq] using hcl,
        by simpa [hfn_eq] using ha, by simpa [hfn_eq] using hrc,
        by simpa [hfn_eq] using hns, ?_⟩
      intro j hj
      have hlt_ca : prefixPreSize builds k + j < codeAcc.size := by
        have hle_i : prefixPreSize builds (k + 1) ≤ prefixPreSize builds i :=
          prefixPreSize_mono builds (k + 1) i (by omega) hi
        rw [prefixPreSize_succ (by omega)] at hle_i
        omega
      have happ : (codeAcc ++ remapped)[prefixPreSize builds k + j]? =
          codeAcc[prefixPreSize builds k + j]? :=
        Array.getElem?_append_left hlt_ca
      rw [happ]; exact hcode j hj
    · subst k
      have hfn_eq : (fnsAcc.push fn')[i]'(by simp [hfns_sz]) = fn' := by
        have hg := Array.getElem_push_eq (xs := fnsAcc) (x := fn')
        simpa [hfns_sz] using hg
      have hfe : fn'.entry.toNat = prefixPreSize builds i := by
        have hpref_lt : prefixPreSize builds i < 2 ^ 32 := by omega
        simp [fn', hcur, hpref_lt]
      have hfcl : fn'.codeLen.toNat = builds[i].pre.size := by
        simp [fn', b, Nat.mod_eq_of_lt hlen_lt]
      refine ⟨by simpa [hfn_eq] using hfe, by simpa [hfn_eq] using hfcl,
        by simp [hfn_eq, fn', b], by simp [hfn_eq, fn', b], by simp [hfn_eq, fn', b], ?_⟩
      intro j hj
      have hidx : prefixPreSize builds i + j = codeAcc.size + j := by omega
      rw [hidx, Array.getElem?_append_right (by omega)]
      have hsub : codeAcc.size + j - codeAcc.size = j := by omega
      rw [hsub]
      simp [remapped, Array.getElem?_eq_getElem (show j < b.pre.size from hj), hcur, b]
  · next hge =>
    have hi_eq : i = builds.size := by omega
    dsimp only
    refine ⟨rfl, by simpa using hfns_sz.trans hi_eq, by rw [hcode_sz, hcur, hi_eq, ← htot], ?_⟩
    intro k hk
    simpa [hi_eq] using hprev k (by omega)
  termination_by builds.size - i

public theorem emitAllFns_inv {fnNames : Array String} {builds : Array FnBuild}
    {callTables : Array (Array UInt32)}
    {tot : Nat} (htot : tot = builds.foldl (fun s b => s + b.pre.size) 0) (htot_lt : tot < 2 ^ 32) :
    let P' := emitAllFns fnNames builds 0 0 #[] #[] callTables
    P'.fnNames = fnNames ∧
    ∃ (hfns_eq : P'.fns.size = builds.size),
      P'.code.size = tot ∧
      (∀ (k : Nat) (hk : k < builds.size),
        let fn' := P'.fns[k]'(hfns_eq ▸ hk)
        let b := builds[k]'hk
        fn'.entry.toNat = prefixPreSize builds k ∧
        fn'.codeLen.toNat = b.pre.size ∧
        fn'.arity = b.fn.arity ∧ fn'.retCount = b.fn.retCount ∧
        fn'.numSlots = b.fn.numSlots ∧
        ∀ (j : Nat) (hj : j < b.pre.size),
          P'.code[prefixPreSize builds k + j]? =
            some (remapInstr b.pcMap b.fn.entry.toNat (prefixPreSize builds k)
              (b.pre[j]'hj))) :=
  emitAllFns_aux fnNames builds tot (by rw [htot, prefixPreSize_full]) htot_lt
    0 0 #[] #[] callTables (Nat.zero_le _) (prefixPreSize_zero builds).symm rfl rfl
    (fun _ hk => absurd hk (Nat.not_lt_zero _))

public theorem emitAllFns_callTables (fnNames : Array String) (builds : Array FnBuild)
    (i newEntry : Nat) (codeAcc : Array Instr) (fnsAcc : Array FnInfo)
    (callTables : Array (Array UInt32)) :
    (emitAllFns fnNames builds i newEntry codeAcc fnsAcc callTables).callTables = callTables := by
  unfold emitAllFns
  split
  · exact emitAllFns_callTables fnNames builds (i + 1) _ _ _ callTables
  · rfl
  termination_by builds.size - i

private theorem and9_true {a b c d e f g h i : Bool}
    (H : (((((((a && b) && c) && d) && e) && f) && g) && h) && i = true) :
    a = true ∧ b = true ∧ c = true ∧ d = true ∧ e = true ∧
      f = true ∧ g = true ∧ h = true ∧ i = true := by
  have ⟨H, hi⟩ := Bool.and_eq_true _ _ |>.mp H
  have ⟨H, hh⟩ := Bool.and_eq_true _ _ |>.mp H
  have ⟨H, hg⟩ := Bool.and_eq_true _ _ |>.mp H
  have ⟨H, hf⟩ := Bool.and_eq_true _ _ |>.mp H
  have ⟨H, he⟩ := Bool.and_eq_true _ _ |>.mp H
  have ⟨H, hd⟩ := Bool.and_eq_true _ _ |>.mp H
  have ⟨H, hc⟩ := Bool.and_eq_true _ _ |>.mp H
  have ⟨ha, hb⟩ := Bool.and_eq_true _ _ |>.mp H
  exact ⟨ha, hb, hc, hd, he, hf, hg, hh, hi⟩

public theorem verifyScan_spec {fns : Array FnInfo} {fn : FnInfo} {slice : Array Instr}
    {liveIn : Array (Array Bool)} {pre : Array Instr} {pcMap : Array Nat} {bounds : Array Bool}
    (h : verifyScan fns fn slice liveIn pre pcMap bounds = true) :
    0 < slice.size ∧ 0 < pre.size ∧ bounds.size = slice.size ∧ pcMap.size = slice.size ∧
    bounds.getD 0 false = true ∧ pcMap.getD 0 0 = 0 ∧
    isTerm (pre.getD (pre.size - 1) .trap) = true ∧
    allBelow pre.size (fun j =>
      let ins := pre.getD j .trap
      ins.wf fns fn &&
      match instrTgt? ins with
      | none => true
      | some tgt =>
        fn.entry.toNat ≤ tgt.toNat &&
        let off := tgt.toNat - fn.entry.toNat
        off < slice.size && bounds.getD off false) = true ∧
    allBelow slice.size (fun k =>
      if !(bounds.getD k false) then true
      else
        let j := pcMap.getD k 0
        match pre[j]? with
        | none => false
        | some ins =>
          let len? :=
            if ins == slice.getD k .trap then some 1
            else match tryMatch slice liveIn fn.entry.toNat k with
              | some (len, fused) => if ins == fused then some len else none
              | none => none
          match len? with
          | none => false
          | some len =>
            0 < len &&
            k + len ≤ slice.size &&
            (if k + len < slice.size then
              bounds.getD (k + len) false && pcMap.getD (k + len) 0 == j + 1
            else isTerm ins) &&
            match instrTgt? ins with
            | none => true
            | some tgt =>
              fn.entry.toNat ≤ tgt.toNat &&
              let off := tgt.toNat - fn.entry.toNat
              off < slice.size && bounds.getD off false) = true := by
  obtain ⟨h1, h2, h3, h4, h5, h5b, h6, h7, h8⟩ := and9_true h
  exact ⟨of_decide_eq_true h1, of_decide_eq_true h2, eq_of_beq h3, eq_of_beq h4,
    h5, eq_of_beq h5b, h6, h7, h8⟩

private theorem wfRange_of_fn {P' : Prog} {fns : Array FnInfo} {builds : Array FnBuild} {k : Nat}
    (hk : k < builds.size)
    (htot_lt : prefixPreSize builds builds.size < 2 ^ 32)
    (hfns_sz : P'.fns.size = fns.size)
    (hfns_sig : ∀ (i : Nat) (h1 : i < fns.size) (h2 : i < P'.fns.size),
      P'.fns[i].arity = fns[i].arity ∧ P'.fns[i].retCount = fns[i].retCount)
    (hk_fns : k < P'.fns.size)
    (hb : verifyScan fns builds[k].fn builds[k].slice
      builds[k].liveIn builds[k].pre builds[k].pcMap builds[k].bounds = true)
    (hfn_entry : (P'.fns[k]'hk_fns).entry.toNat = prefixPreSize builds k)
    (hfn_len : (P'.fns[k]'hk_fns).codeLen.toNat = builds[k].pre.size)
    (hfn_ar : (P'.fns[k]'hk_fns).arity = builds[k].fn.arity)
    (hfn_rc : (P'.fns[k]'hk_fns).retCount = builds[k].fn.retCount)
    (hfn_ns : (P'.fns[k]'hk_fns).numSlots = builds[k].fn.numSlots)
    (hcode : ∀ (j : Nat) (hj : j < builds[k].pre.size),
      P'.code[prefixPreSize builds k + j]? =
        some (remapInstr builds[k].pcMap builds[k].fn.entry.toNat (prefixPreSize builds k)
          (builds[k].pre[j]'hj))) :
    ∀ start count,
      start + count = builds[k].pre.size →
      wfRange P'.code P'.fns (P'.fns[k]'hk_fns)
        (prefixPreSize builds k + start) count = true := by
  intro start count
  induction count generalizing start with
  | zero => intro _; rfl
  | succ m ih =>
    intro hsum
    have hj : start < builds[k].pre.size := by omega
    unfold wfRange
    rw [hcode start hj]
    dsimp only
    simp only [Bool.and_eq_true]
    refine ⟨?_, ?_⟩
    · obtain ⟨_, _, _, _, _, _, _, hallPre, hallN⟩ := verifyScan_spec hb
      have hallPre' := (allBelow_iff builds[k].pre.size _).mp hallPre start hj
      rw [array_getD_lt _ .trap hj] at hallPre'
      simp only [Bool.and_eq_true] at hallPre'
      have hwf_ins : builds[k].pre[start].wf fns builds[k].fn = true := hallPre'.1
      rw [← hfn_entry]
      refine remapInstr_wf hfns_sz hfns_sig ⟨hfn_ar, hfn_rc, hfn_ns⟩ hwf_ins ?_
      · intro tgt htgt
        have htb := hallPre'.2
        simp only [htgt, Bool.and_eq_true, decide_eq_true_eq] at htb
        have hoff_lt : tgt.toNat - builds[k].fn.entry.toNat < builds[k].slice.size := htb.2.1
        have hbound : builds[k].bounds.getD (tgt.toNat - builds[k].fn.entry.toNat) false = true :=
          htb.2.2
        have hallN' := (allBelow_iff builds[k].slice.size _).mp hallN
          (tgt.toNat - builds[k].fn.entry.toNat) hoff_lt
        simp only [hbound, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hallN'
        cases hpre : builds[k].pre[builds[k].pcMap.getD
            (tgt.toNat - builds[k].fn.entry.toNat) 0]? with
        | none => rw [hpre] at hallN'; cases hallN'
        | some _ =>
          have hpm_lt : builds[k].pcMap.getD
              (tgt.toNat - builds[k].fn.entry.toNat) 0 < builds[k].pre.size := by
            rcases Nat.lt_or_ge (builds[k].pcMap.getD
                (tgt.toNat - builds[k].fn.entry.toNat) 0) builds[k].pre.size with hlt | hge
            · exact hlt
            · rw [Array.getElem?_eq_none hge] at hpre; cases hpre
          have hle_tot : prefixPreSize builds k + builds[k].pre.size ≤
              prefixPreSize builds builds.size := by
            rw [← prefixPreSize_succ hk]
            exact prefixPreSize_le_full builds (k + 1) hk
          have hlt232 : prefixPreSize builds k +
              builds[k].pcMap.getD (tgt.toNat - builds[k].fn.entry.toNat) 0 < 2 ^ 32 := by
            omega
          simp only [tgtInRange, hfn_entry, hfn_len, Bool.and_eq_true, decide_eq_true_eq]
          rw [UInt32.toNat_ofNat', Nat.mod_eq_of_lt hlt232]
          omega
    · have hadd : prefixPreSize builds k + start + 1 = prefixPreSize builds k + (start + 1) := by
        omega
      rw [hadd]
      exact ih (start + 1) (by omega)

public theorem fuseCore_wf (P : Prog) (hwf : P.wf = true) : (fuseCore P).wf = true := by
  unfold fuseCore
  split
  · exact hwf
  · cases hb : buildAllFns P 0 #[] 0 false with
    | none => exact hwf
    | some pair =>
      rcases pair with ⟨builds, tot⟩
      change (emitAllFns P.fnNames builds 0 0 #[] #[] P.callTables).wf = true
      obtain ⟨hbsz, htot_lt, htot, hbk⟩ := buildAllFns_inv hb
      have hinv := emitAllFns_inv (fnNames := P.fnNames) (callTables := P.callTables) htot htot_lt
      dsimp only at hinv
      rcases hinv with ⟨hfnNames, hfns_sz', hcode_sz', hper⟩
      have hpwf := hwf
      simp only [Prog.wf, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq,
        Array.all_eq_true'] at hpwf ⊢
      rcases hpwf with ⟨⟨⟨⟨hsz_eq, _⟩, hfns_lt⟩, hnodup⟩, hfns_all⟩
      have hsz_match : (emitAllFns P.fnNames builds 0 0 #[] #[] P.callTables).fns.size =
          (emitAllFns P.fnNames builds 0 0 #[] #[] P.callTables).fnNames.size := by
        rw [hfnNames, hfns_sz', hbsz, hsz_eq]
      refine ⟨⟨⟨⟨hsz_match, by omega⟩, by omega⟩, by simpa [hfnNames] using hnodup⟩, ?_⟩
      intro fn' hmem
      obtain ⟨k, hk_lt, rfl⟩ := Array.mem_iff_getElem.mp hmem
      have hk_b : k < builds.size := by omega
      have hk_p : k < P.fns.size := by omega
      obtain ⟨he, hcl, ha, hrc, hns, hcode⟩ := hper k hk_b
      obtain ⟨hbfn, hbok⟩ := hbk k hk_p
      have hfn_wf := hfns_all P.fns[k] (Array.getElem_mem hk_p)
      have hfn_ar : P.fns[k].arity.toNat ≤ P.fns[k].numSlots.toNat := by
        simpa [Bool.and_eq_true, decide_eq_true_eq] using hfn_wf.1.2
      have hscan := hbok.scan_ok
      obtain ⟨_, hpre_pos, _, _, _, _, _, _, _⟩ := verifyScan_spec hscan
      have htot_pref : prefixPreSize builds builds.size < 2 ^ 32 := by
        rw [prefixPreSize_full, ← htot]; exact htot_lt
      have hle_tot : prefixPreSize builds k + builds[k].pre.size ≤
          prefixPreSize builds builds.size := by
        rw [← prefixPreSize_succ hk_b]
        exact prefixPreSize_le_full builds (k + 1) hk_b
      have hfns_sig : ∀ (i : Nat) (h1 : i < P.fns.size)
          (h2 : i < (emitAllFns P.fnNames builds 0 0 #[] #[] P.callTables).fns.size),
          (emitAllFns P.fnNames builds 0 0 #[] #[] P.callTables).fns[i].arity = P.fns[i].arity ∧
          (emitAllFns P.fnNames builds 0 0 #[] #[] P.callTables).fns[i].retCount =
            P.fns[i].retCount := by
        intro i hi1 hi2
        have hib : i < builds.size := by omega
        obtain ⟨_, _, hai, hrci, _, _⟩ := hper i hib
        have hbfni := (hbk i hi1).1
        exact ⟨by rw [hai, hbfni], by rw [hrci, hbfni]⟩
      have hcode_eq_pref : (emitAllFns P.fnNames builds 0 0 #[] #[] P.callTables).code.size =
          prefixPreSize builds builds.size := by
        rw [hcode_sz', htot, ← prefixPreSize_full]
      refine ⟨⟨⟨by omega, by rw [he, hcl, hcode_eq_pref]; exact hle_tot⟩,
          by rw [ha, hns, hbfn]; exact hfn_ar⟩,
        ?_⟩
      rw [he, hcl]
      exact wfRange_of_fn hk_b htot_pref (by omega) hfns_sig hk_lt hscan he hcl ha hrc hns hcode
        0 builds[k].pre.size (Nat.zero_add _)

public theorem fuseCore_closed (P : Prog) (hc : P.closed = true) :
    (fuseCore P).closed = true := by
  unfold fuseCore
  split
  · exact hc
  · cases hb : buildAllFns P 0 #[] 0 false with
    | none => exact hc
    | some pair =>
      rcases pair with ⟨builds, tot⟩
      change (emitAllFns P.fnNames builds 0 0 #[] #[] P.callTables).closed = true
      obtain ⟨hbsz, htot_lt, htot, hbk⟩ := buildAllFns_inv hb
      have hinv := emitAllFns_inv (fnNames := P.fnNames) (callTables := P.callTables) htot htot_lt
      dsimp only at hinv
      rcases hinv with ⟨_, hfns_sz', _, hper⟩
      simp only [Prog.closed, Array.all_eq_true']
      intro fn' hmem
      dsimp only [FnInfo.closed]
      obtain ⟨k, hk_lt, rfl⟩ := Array.mem_iff_getElem.mp hmem
      have hk_b : k < builds.size := by omega
      have hk_p : k < P.fns.size := by omega
      obtain ⟨he, hcl, _, _, _, hcode⟩ := hper k hk_b
      obtain ⟨_, hbok⟩ := hbk k hk_p
      obtain ⟨_, hpre_pos, _, _, _, _, hlast_term, _, _⟩ := verifyScan_spec hbok.scan_ok
      have hidx : (emitAllFns P.fnNames builds 0 0 #[] #[] P.callTables).fns[k].entry.toNat +
          (emitAllFns P.fnNames builds 0 0 #[] #[] P.callTables).fns[k].codeLen.toNat - 1 =
          prefixPreSize builds k + (builds[k].pre.size - 1) := by
        rw [he, hcl]; omega
      rw [hidx, hcode (builds[k].pre.size - 1) (by omega)]
      simp only [← isTerm_eq_isTerminator, remapInstr_isTerm]
      have hsub_lt : builds[k].pre.size - 1 < builds[k].pre.size := Nat.sub_lt hpre_pos Nat.one_pos
      rwa [array_getD_lt _ .trap hsub_lt] at hlast_term

/-- `cleanProgJmps` preserves `Prog.wf`. -/
public theorem cleanProgJmps_wf (P : Prog) (hwf : P.wf = true) :
    (cleanProgJmps P).wf = true := by
  unfold cleanProgJmps
  split
  · exact hwf
  · dsimp only
    split
    · next h => simp only [Bool.and_eq_true] at h; exact h.1
    · exact hwf

/-- `cleanProgJmps` preserves `Prog.closed`. -/
public theorem cleanProgJmps_closed (P : Prog) (hc : P.closed = true) :
    (cleanProgJmps P).closed = true := by
  unfold cleanProgJmps
  split
  · exact hc
  · dsimp only
    split
    · next h => simp only [Bool.and_eq_true] at h; rw [← progClosed_eq_closed]; exact h.2
    · exact hc

private theorem foldAmodeProg_wf_aux (P : Prog) (prot : Array (Array Bool)) (wholeFn : Array Bool)
    (hwf : P.wf = true) : (foldAmodeProg P prot wholeFn).wf = true := by
  unfold foldAmodeProg
  split
  · exact hwf
  · dsimp only
    split
    · exact hwf
    · split
      · next h => exact ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp h).1).2
      · exact hwf

private theorem foldAmodeProg_closed_aux (P : Prog) (prot : Array (Array Bool))
    (wholeFn : Array Bool) (hc : P.closed = true) :
    (foldAmodeProg P prot wholeFn).closed = true := by
  unfold foldAmodeProg
  split
  · exact hc
  · dsimp only
    split
    · exact hc
    · split
      · next h => rw [← progClosed_eq_closed]; exact ((Bool.and_eq_true _ _).mp h).2
      · exact hc

private theorem elimDeadProg1_wf_aux (P : Prog) (prot : Array (Array Bool)) (wholeFn : Array Bool)
    (hwf : P.wf = true) : (elimDeadProg1 P prot wholeFn).1.wf = true := by
  unfold elimDeadProg1
  split
  · exact hwf
  · dsimp only
    split
    · exact hwf
    · split
      · next h => simp only [Bool.and_eq_true] at h; exact h.1
      · exact hwf

private theorem elimDeadProg1_closed_aux (P : Prog) (prot : Array (Array Bool))
    (wholeFn : Array Bool) (hc : P.closed = true) :
    (elimDeadProg1 P prot wholeFn).1.closed = true := by
  unfold elimDeadProg1
  split
  · exact hc
  · dsimp only
    split
    · exact hc
    · split
      · next h => simp only [Bool.and_eq_true] at h; rw [← progClosed_eq_closed]; exact h.2
      · exact hc

private theorem fuseAmode_step_eq_aux (P : Prog) :
    fuseAmode P = P ∨
    ∃ (prot : Array (Array Bool)) (wholeFn : Array Bool)
      (P1 : Prog) (r2 r3 r4 r5 : Prog × Array (Array Bool) × Bool),
      P1 = foldAmodeProg P prot wholeFn ∧
      r2 = elimDeadProg1 P1 prot wholeFn ∧
      r3 = elimDeadProg1 r2.1 r2.2.1 wholeFn ∧
      r4 = elimDeadProg1 r3.1 r3.2.1 wholeFn ∧
      r5 = elimDeadProg1 r4.1 r4.2.1 wholeFn ∧
      (fuseAmode P = r2.1 ∨ fuseAmode P = r3.1 ∨ fuseAmode P = r4.1 ∨ fuseAmode P = r5.1) := by
  unfold fuseAmode
  split
  · exact Or.inl rfl
  · right
    refine ⟨(computeKernelProt P).1, (computeKernelProt P).2, _, _, _, _, _,
      rfl, rfl, rfl, rfl, rfl, ?_⟩
    dsimp only
    split
    · exact Or.inl rfl
    · split
      · exact Or.inr (Or.inl rfl)
      · split
        · exact Or.inr (Or.inr (Or.inl rfl))
        · exact Or.inr (Or.inr (Or.inr rfl))

private theorem fuseAmode_wf_aux (P : Prog) (hwf : P.wf = true) : (fuseAmode P).wf = true := by
  rcases fuseAmode_step_eq_aux P with
    h | ⟨prot, wholeFn, P1, r2, r3, r4, r5, hP1, hr2, hr3, hr4, hr5, h⟩
  · rw [h]; exact hwf
  · have h1 : P1.wf = true := hP1 ▸ foldAmodeProg_wf_aux P prot wholeFn hwf
    have h2 : r2.1.wf = true := hr2 ▸ elimDeadProg1_wf_aux P1 prot wholeFn h1
    have h3 : r3.1.wf = true := hr3 ▸ elimDeadProg1_wf_aux r2.1 r2.2.1 wholeFn h2
    have h4 : r4.1.wf = true := hr4 ▸ elimDeadProg1_wf_aux r3.1 r3.2.1 wholeFn h3
    have h5 : r5.1.wf = true := hr5 ▸ elimDeadProg1_wf_aux r4.1 r4.2.1 wholeFn h4
    rcases h with h | h | h | h <;> rw [h]
    · exact h2
    · exact h3
    · exact h4
    · exact h5

private theorem fuseAmode_closed_aux (P : Prog) (hc : P.closed = true) :
    (fuseAmode P).closed = true := by
  rcases fuseAmode_step_eq_aux P with
    h | ⟨prot, wholeFn, P1, r2, r3, r4, r5, hP1, hr2, hr3, hr4, hr5, h⟩
  · rw [h]; exact hc
  · have h1 : P1.closed = true := hP1 ▸ foldAmodeProg_closed_aux P prot wholeFn hc
    have h2 : r2.1.closed = true := hr2 ▸ elimDeadProg1_closed_aux P1 prot wholeFn h1
    have h3 : r3.1.closed = true := hr3 ▸ elimDeadProg1_closed_aux r2.1 r2.2.1 wholeFn h2
    have h4 : r4.1.closed = true := hr4 ▸ elimDeadProg1_closed_aux r3.1 r3.2.1 wholeFn h3
    have h5 : r5.1.closed = true := hr5 ▸ elimDeadProg1_closed_aux r4.1 r4.2.1 wholeFn h4
    rcases h with h | h | h | h <;> rw [h]
    · exact h2
    · exact h3
    · exact h4
    · exact h5

/-- `fuse` preserves `Prog.wf`. -/
public theorem fuse_wf (P : Prog) (hwf : P.wf = true) : (fuse P).wf = true := by
  unfold fuse
  split
  · exact hwf
  · exact fuseAmode_wf_aux _ (cleanProgJmps_wf (fuseCore P) (fuseCore_wf P hwf))

/-- `fuse` preserves `Prog.closed`. -/
public theorem fuse_closed (P : Prog) (hc : P.closed = true) : (fuse P).closed = true := by
  unfold fuse
  split
  · exact hc
  · exact fuseAmode_closed_aux _ (cleanProgJmps_closed (fuseCore P) (fuseCore_closed P hc))

private theorem amodePackSlices0_fnStackBytes (fnNames : Array String) (fns : Array FnInfo)
    (slices : Array (Array Instr)) (callTables : Array (Array UInt32)) :
    (amodePackSlices0 fnNames fns slices callTables).fnStackBytes = #[] := by
  unfold amodePackSlices0
  have hgo : ∀ i newEntry codeAcc fnsAcc,
      (amodePackSlices0.go fnNames fns slices callTables i newEntry codeAcc fnsAcc).fnStackBytes =
        #[] := by
    intro i
    induction hrem : fns.size - i generalizing i with
    | zero =>
      intro newEntry codeAcc fnsAcc
      unfold amodePackSlices0.go
      have hge : ¬ i < fns.size := by omega
      simp [hge]
    | succ k ih =>
      intro newEntry codeAcc fnsAcc
      unfold amodePackSlices0.go
      have hlt : i < fns.size := by omega
      simp only [hlt, ↓reduceDIte]
      exact ih (i + 1) (by omega) _ _ _
  exact hgo 0 0 _ _

private theorem foldAmodeProg_fnStackBytes (P : Prog) (prot : Array (Array Bool))
    (wholeFn : Array Bool) (hns : P.fnStackBytes = #[]) :
    (foldAmodeProg P prot wholeFn).fnStackBytes = #[] := by
  unfold foldAmodeProg
  split
  · exact hns
  · dsimp only; split
    · exact hns
    · split <;> exact hns

private theorem elimDeadProg1_fnStackBytes (P : Prog) (prot : Array (Array Bool))
    (wholeFn : Array Bool) (hns : P.fnStackBytes = #[]) :
    (elimDeadProg1 P prot wholeFn).1.fnStackBytes = #[] := by
  unfold elimDeadProg1
  split
  · exact hns
  · dsimp only; split
    · exact hns
    · split
      · exact amodePackSlices0_fnStackBytes ..
      · exact hns

private theorem fuseAmode_fnStackBytes_aux (P : Prog) (hns : P.fnStackBytes = #[]) :
    (fuseAmode P).fnStackBytes = #[] := by
  rcases fuseAmode_step_eq_aux P with
    h | ⟨prot, wholeFn, P1, r2, r3, r4, r5, hP1, hr2, hr3, hr4, hr5, h⟩
  · rw [h]; exact hns
  · have h1 : P1.fnStackBytes = #[] := hP1 ▸ foldAmodeProg_fnStackBytes P prot wholeFn hns
    have h2 : r2.1.fnStackBytes = #[] := hr2 ▸ elimDeadProg1_fnStackBytes P1 prot wholeFn h1
    have h3 : r3.1.fnStackBytes = #[] := hr3 ▸ elimDeadProg1_fnStackBytes r2.1 r2.2.1 wholeFn h2
    have h4 : r4.1.fnStackBytes = #[] := hr4 ▸ elimDeadProg1_fnStackBytes r3.1 r3.2.1 wholeFn h3
    have h5 : r5.1.fnStackBytes = #[] := hr5 ▸ elimDeadProg1_fnStackBytes r4.1 r4.2.1 wholeFn h4
    rcases h with h | h | h | h <;> rw [h]
    · exact h2
    · exact h3
    · exact h4
    · exact h5

/-- `fuse` preserves `fnStackBytes = #[]`. -/
public theorem fuse_fnStackBytes (P : Prog) (hns : P.fnStackBytes = #[]) :
    (fuse P).fnStackBytes = #[] := by
  have hfc : ∀ Q : Prog, Q.fnStackBytes = #[] → (fuseCore Q).fnStackBytes = #[] := fun Q hq => by
    unfold fuseCore; split; · exact hq
    · cases buildAllFns Q 0 #[] 0 false with
      | none => exact hq
      | some pair => rcases pair with ⟨_, _⟩; simp [Prog.copyStackMeta, hq]
  have hcp : ∀ Q : Prog, Q.fnStackBytes = #[] → (cleanProgJmps Q).fnStackBytes = #[] :=
      fun Q hq => by
    unfold cleanProgJmps; split; · exact hq
    · dsimp only; split <;> simp [packSlicesFor, Prog.copyStackMeta, hq]
  unfold fuse; split; · exact hns
  · exact fuseAmode_fnStackBytes_aux _ (hcp (fuseCore P) (hfc P hns))

/-! ## 4. Algebraic & Comparison Equivalence Helpers -/

public theorem u64_and_fullMask (x : UInt64) : x &&& fullMask64 = x := by
  apply UInt64.toNat.inj
  rw [UInt64.toNat_and, show fullMask64.toNat = 2 ^ 64 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt x.toNat_lt_size]

public theorem u64_shl_add_disp (x disp : UInt64) :
    (x + disp) <<< 2 = (x <<< 2) + (disp <<< 2) := by
  apply UInt64.toNat.inj
  rw [UInt64.toNat_shiftLeft, UInt64.toNat_add, UInt64.toNat_add,
    UInt64.toNat_shiftLeft, UInt64.toNat_shiftLeft]
  have hm2 : (2 : UInt64).toNat % 64 = 2 := by decide
  rw [hm2, Nat.shiftLeft_eq, Nat.shiftLeft_eq, Nat.shiftLeft_eq]
  simp only [show (2 : Nat) ^ 2 = 4 from rfl]
  rw [Nat.mod_mul_mod, Nat.add_mul]
  symm
  rw [Nat.add_mod, Nat.mod_mod_of_dvd _ (by decide : 2 ^ 64 ∣ 2 ^ 64),
    Nat.mod_mod_of_dvd _ (by decide : 2 ^ 64 ∣ 2 ^ 64), ← Nat.add_mod]

public theorem u64_add_zero' (x : UInt64) : x + 0 = x := UInt64.add_zero x

public theorem u64_shl_zero' (x : UInt64) : x <<< 0 = x := by
  apply UInt64.eq_of_toBitVec_eq; simp

private theorem u64_shl56_trunc8 (x : UInt64) :
    x <<< 56 = UInt64.ofNat (x.toNat % 256) <<< 56 := by
  apply UInt64.toNat.inj
  rw [UInt64.toNat_shiftLeft, UInt64.toNat_shiftLeft, UInt64.toNat_ofNat']
  have hm56 : (56 : UInt64).toNat % 64 = 56 := by decide
  rw [hm56, Nat.shiftLeft_eq, Nat.shiftLeft_eq]
  have hxmod : x.toNat % 256 < 2 ^ 64 := by omega
  rw [Nat.mod_eq_of_lt hxmod]
  have hsplit : x.toNat = x.toNat % 256 + 256 * (x.toNat / 256) := by omega
  calc x.toNat * 2 ^ 56 % 2 ^ 64
      = (x.toNat % 256 + 256 * (x.toNat / 256)) * 2 ^ 56 % 2 ^ 64 := by rw [← hsplit]
    _ = (x.toNat % 256 * 2 ^ 56 + 2 ^ 64 * (x.toNat / 256)) % 2 ^ 64 := by
        rw [Nat.add_mul, Nat.mul_right_comm 256 (x.toNat / 256) (2 ^ 56),
          show 256 * 2 ^ 56 = 2 ^ 64 from by decide, Nat.mul_comm (2 ^ 64) _]
    _ = x.toNat % 256 * 2 ^ 56 % 2 ^ 64 := by rw [Nat.add_mul_mod_self_left]

private theorem u64_and_ff_eq (x : UInt64) :
    x &&& 0xff = UInt64.ofNat (x.toNat % 256) := by
  apply UInt64.toNat.inj
  rw [UInt64.toNat_and, UInt64.toNat_ofNat',
    Nat.mod_eq_of_lt (by omega : x.toNat % 256 < 2 ^ 64),
    show (0xff : UInt64).toNat = 2 ^ 8 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]

private theorem sext64_56_toInt (x : UInt64) :
    (sext64 56 x).toInt =
      if x.toNat % 256 < 128 then (x.toNat % 256 : Int) else (x.toNat % 256 : Int) - 256 := by
  have hsx : sext64 56 x =
      (sextWord 8 64 (enc (.bits 8) (BitVec.ofNat 8 x.toNat))).toInt64 := by
    have heq1 : (56 : UInt8).toUInt64 = (56 : UInt64) := rfl
    have heq0 : sext64 56 x = sext64 56 (UInt64.ofNat (x.toNat % 256)) := by
      simp only [sext64, heq1]; rw [u64_shl56_trunc8]
    rw [heq0]
    dsimp only [sext64, sextWord, enc]
    have h8 : ((8 : Nat) == 0) = false := rfl
    simp only [h8, Bool.false_eq_true, ↓reduceIte]
    have heq1' : (56 : UInt8).toUInt64 = (64 - 8 : Nat).toUInt64 := rfl
    have heq2 : UInt64.ofNat (BitVec.ofNat 8 x.toNat).toNat = UInt64.ofNat (x.toNat % 256) := by
      simp [BitVec.toNat_ofNat]
    rw [heq1', heq2]
    rw [and_mask64_eq_of_lt (n := 64) (by decide) (UInt64.toNat_lt_size _)]
    exact Int64.toBitVec.inj rfl
  rw [hsx, sextWord_64_toInt (m := 8) (by decide) (by decide) (BitVec.ofNat 8 x.toNat)]
  rw [BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofNat]
  simp only [show (2 : Nat) ^ 8 = 256 from rfl]
  split <;> omega

private theorem sext64_56_zero : (sext64 56 0).toInt = 0 := by
  have h := sext64_56_toInt 0
  simpa using h

private theorem isSgt8_iff (x : UInt64) :
    isSgt8 x = true ↔ 1 ≤ x.toNat % 256 ∧ x.toNat % 256 < 128 := by
  unfold isSgt8
  rw [u64_and_ff_eq]
  have hlt : x.toNat % 256 < 256 := Nat.mod_lt _ (by decide)
  have h0x7f : (0x7f : UInt64).toNat = 127 := rfl
  simp only [decide_eq_true_eq, UInt64.lt_iff_toNat_lt, h0x7f]
  by_cases hz : x.toNat % 256 = 0
  · rw [hz]; decide
  · have h1le : (1 : UInt64) ≤ UInt64.ofNat (x.toNat % 256) := by
      rw [UInt64.le_iff_toNat_le, UInt64.toNat_ofNat',
        Nat.mod_eq_of_lt (by omega : x.toNat % 256 < 2 ^ 64)]
      change 1 ≤ x.toNat % 256; omega
    have hsub : (UInt64.ofNat (x.toNat % 256) - 1).toNat = x.toNat % 256 - 1 := by
      rw [UInt64.toNat_sub_of_le _ _ h1le, UInt64.toNat_ofNat',
        Nat.mod_eq_of_lt (by omega : x.toNat % 256 < 2 ^ 64)]
      rfl
    rw [hsub]; omega

public theorem evalCmpBool_8_56 (x : UInt64) : evalCmpBool 8 56 x 0 = isSgt8 x := by
  apply Bool.eq_iff_iff.mpr
  have hlt : x.toNat % 256 < 256 := Nat.mod_lt _ (by decide)
  have hs0 : (sext64 56 0).toInt = 0 := sext64_56_zero
  have hsx := sext64_56_toInt x
  have h1 := isSgt8_iff x
  change (decide (sext64 56 0 < sext64 56 x)) = true ↔ isSgt8 x = true
  rw [decide_eq_true_eq, Int64.lt_iff_toInt_lt, hs0, hsx, h1]
  split <;> omega

public theorem evalCmpBool_9_56 (x : UInt64) : evalCmpBool 9 56 x 0 = isSge8 x := by
  apply Bool.eq_iff_iff.mpr
  have hs0 : (sext64 56 0).toInt = 0 := sext64_56_zero
  have hsx := sext64_56_toInt x
  change (decide (sext64 56 0 ≤ sext64 56 x)) = true ↔ isSge8 x = true
  rw [decide_eq_true_eq, Int64.le_iff_toInt_le, hs0, hsx]
  unfold isSge8
  have hbit : (x &&& 0x80 == 0) = true ↔ x.toNat % 256 < 128 := by
    rw [beq_iff_eq]
    have h0 : (0 : UInt64).toNat = 0 := rfl
    have hx80 : (x &&& 0x80).toNat = if x.toNat.testBit 7 then 128 else 0 := by
      rw [UInt64.toNat_and]
      apply Nat.eq_of_testBit_eq; intro k
      rw [Nat.testBit_and]
      by_cases hk : k = 7
      · subst hk; simp only [show (0x80 : UInt64).toNat.testBit 7 = true from rfl, Bool.and_true]
        cases x.toNat.testBit 7 <;> decide
      · have h80k : (0x80 : UInt64).toNat.testBit k = false := by
          have : (0x80 : UInt64).toNat = 2 ^ 7 := rfl
          rw [this, Nat.testBit_two_pow]; exact beq_false_of_ne (Ne.symm hk)
        rw [h80k, Bool.and_false]
        cases x.toNat.testBit 7
        · simp
        · exact h80k.symm
    have htb7 : x.toNat.testBit 7 = true ↔ 128 ≤ x.toNat % 256 := by
      have hm7 : (x.toNat % 256).testBit 7 = x.toNat.testBit 7 := by
        rw [show (256 : Nat) = 2 ^ 8 from rfl, Nat.testBit_mod_two_pow]; simp
      rw [← hm7, Nat.testBit_eq_decide_div_mod_eq]
      have hlt : x.toNat % 256 < 256 := Nat.mod_lt _ (by decide)
      simp only [show (2 : Nat) ^ 7 = 128 from rfl, decide_eq_true_eq]
      omega
    constructor
    · intro h
      have hn : (x &&& 0x80).toNat = 0 := congrArg UInt64.toNat h
      rw [hx80] at hn
      rcases Nat.lt_or_ge (x.toNat % 256) 128 with hlt | hge'
      · exact hlt
      · exfalso; rw [htb7.mpr hge'] at hn; simp at hn
    · intro hlt
      apply UInt64.toNat.inj
      rw [hx80, h0]
      by_cases htb : x.toNat.testBit 7
      · exfalso; have := htb7.mp htb; omega
      · simp [htb]
  rw [hbit]
  split <;> omega

public theorem evalCmpBool_6_56 (x : UInt64) : evalCmpBool 6 56 x 0 = isSlt8 x := by
  have hneg : isSlt8 x = !(isSge8 x) := rfl
  have h9 := evalCmpBool_9_56 x
  rw [hneg, ← h9]
  change (decide (sext64 56 x < sext64 56 0)) = !(decide (sext64 56 0 ≤ sext64 56 x))
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not, Int64.lt_iff_toInt_lt,
    Int64.le_iff_toInt_le]
  omega

private theorem loadBytes_1_lt {m : Mem 64} {a : BitVec 64} {bs : List UInt8}
    (h : m.loadBytes a 1 = some bs) : Nat.ofBytes bs < 256 := by
  rw [mem_loadBytes_def] at h
  simp only [List.range_succ, List.range_zero, List.nil_append, List.map_cons,
    List.map_nil, List.mapM_cons, List.mapM_nil, id_eq, Option.pure_def] at h
  cases hg : m[a]? with
  | none => simp [hg] at h
  | some b =>
    simp [hg] at h
    subst h
    simp [Nat.ofBytes]
    exact b.toNat_lt

public theorem memLoad_1_mask (m : Mem 64) (addr m1 : UInt64) (hm : m1 &&& 0xff = 0xff) :
    AVM.memLoad m 1 false addr m1 = AVM.memLoad m 1 false addr 0xff := by
  unfold AVM.memLoad
  cases hl : m.loadInt addr.toBitVec 1 with
  | none => rfl
  | some i =>
    simp only [Option.bind_some, Bool.false_eq_true, ↓reduceIte]
    rw [mem_loadInt_def, Option.map_eq_some_iff] at hl
    obtain ⟨bs, hbs, rfl⟩ := hl
    have hlt : Nat.ofBytes bs < 256 := loadBytes_1_lt hbs
    have hi_nat : (Int.ofBytes bs).toNat = Nat.ofBytes bs := by
      rw [int_ofBytes_eq_nat_ofBytes]; rfl
    have hlt64 : Nat.ofBytes bs < 2 ^ 64 := by omega
    have hv_eq : (UInt64.ofNat (Int.ofBytes bs).toNat).toNat = Nat.ofBytes bs := by
      rw [hi_nat, UInt64.toNat_ofNat', Nat.mod_eq_of_lt hlt64]
    congr 1
    apply UInt64.toNat.inj
    rw [UInt64.toNat_and, UInt64.toNat_and, hv_eq]
    apply Nat.eq_of_testBit_eq
    intro b
    simp only [Nat.testBit_and]
    by_cases hb8 : b < 8
    · have hm8 : m1.toNat.testBit b = true := by
        have hbit := congrArg (fun u : UInt64 => u.toNat.testBit b) hm
        simp only [UInt64.toNat_and, Nat.testBit_and] at hbit
        have hff : (0xff : UInt64).toNat.testBit b = true := by
          have : (0xff : UInt64).toNat = 2 ^ 8 - 1 := rfl
          rw [this, Nat.testBit_two_pow_sub_one]; exact decide_eq_true hb8
        rw [hff, Bool.and_true] at hbit
        exact hbit
      have hff : (0xff : UInt64).toNat.testBit b = true := by
        have : (0xff : UInt64).toNat = 2 ^ 8 - 1 := rfl
        rw [this, Nat.testBit_two_pow_sub_one]; exact decide_eq_true hb8
      rw [hm8, hff]
    · have hz : (Nat.ofBytes bs).testBit b = false := by
        have h2b : 2 ^ 8 ≤ 2 ^ b := Nat.pow_le_pow_right (by decide) (by omega)
        have hltb : Nat.ofBytes bs < 2 ^ b := Nat.lt_of_lt_of_le hlt h2b
        exact Nat.testBit_lt_two_pow hltb
      rw [hz]; simp

/-! ## 5. Frame Agreement, `StateRel_L`, and Single-Instruction Simulation -/

@[expose] public def FrameAgree (ns : Nat) (row : Array Bool) (f f' : List UInt64) : Prop :=
  f.length = ns ∧ f'.length = ns ∧ row.size = ns ∧
    ∀ v, v < ns → row.getD v false = true → f.getD v 0 = f'.getD v 0

fc_fields FrameAgree => f_len, f'_len, row_sz, agree

public theorem frameAgree_get {ns : Nat} {row : Array Bool} {f f' : List UInt64}
    (ha : FrameAgree ns row f f') {s : Slot} (hs : s.toNat < ns)
    (hl : row.getD s.toNat false = true) :
    AVM.frameGet f s = AVM.frameGet f' s :=
  ha.agree s.toNat hs hl

public theorem frameAgree_readSlice {ns : Nat} {row : Array Bool} {f f' : List UInt64}
    (ha : FrameAgree ns row f f') : ∀ (base count : Nat),
    base + count ≤ ns →
    rangeAll base count (fun u => row.getD u false) = true →
    AVM.readSlice f base count = AVM.readSlice f' base count := by
  intro base count
  induction count generalizing base with
  | zero => intro _ _; rfl
  | succ m ih =>
    intro hle hr
    change (row.getD base false && rangeAll (base + 1) m (fun u => row.getD u false)) = true at hr
    obtain ⟨hr1, hr2⟩ := Bool.and_eq_true _ _ |>.mp hr
    simp only [AVM.readSlice]
    congr 1
    · exact ha.agree base (by omega) hr1
    · exact ih (base + 1) (by omega) hr2

public theorem frameAgree_set_both {ns : Nat} {row row' : Array Bool} {f f' : List UInt64}
    (ha : FrameAgree ns row f f') (hrow' : row'.size = ns)
    {d : Slot} (hd : d.toNat < ns) (x : UInt64)
    (hstep : ∀ v, v < ns → row'.getD v false = true → v ≠ d.toNat → row.getD v false = true) :
    FrameAgree ns row' (AVM.frameSet f d x) (AVM.frameSet f' d x) := by
  refine ⟨by simpa [AVM.frameSet] using ha.f_len, by simpa [AVM.frameSet] using ha.f'_len,
    hrow', ?_⟩
  intro v hv hr'
  simp only [AVM.frameSet, List.getD_eq_getElem?_getD, List.getElem?_set]
  by_cases hdv : d.toNat = v
  · have hl1 : d.toNat < f.length := by rw [ha.f_len]; exact hd
    have hl2 : d.toNat < f'.length := by rw [ha.f'_len]; exact hd
    rw [← hdv]; simp [hl1, hl2]
  · rw [ite_eq_right_iff.mpr (fun heq => absurd heq hdv),
      ite_eq_right_iff.mpr (fun heq => absurd heq hdv)]
    have hl := ha.agree v hv (hstep v hv hr' (Ne.symm hdv))
    simpa [List.getD_eq_getElem?_getD] using hl

public theorem frameAgree_set_left_dead {ns : Nat} {row row' : Array Bool} {f f' : List UInt64}
    (ha : FrameAgree ns row f f') (hrow' : row'.size = ns)
    {d : Slot} (x : UInt64)
    (hstep : ∀ v, v < ns → row'.getD v false = true → v ≠ d.toNat ∧ row.getD v false = true) :
    FrameAgree ns row' (AVM.frameSet f d x) f' := by
  refine ⟨by simpa [AVM.frameSet] using ha.f_len, ha.f'_len, hrow', ?_⟩
  intro v hv hr'
  have ⟨hne, hr⟩ := hstep v hv hr'
  simp only [AVM.frameSet, List.getD_eq_getElem?_getD, List.getElem?_set]
  rw [ite_eq_right_iff.mpr (fun heq => absurd heq (Ne.symm hne))]
  simpa [List.getD_eq_getElem?_getD] using ha.agree v hv hr

public theorem frameAgree_mono {ns : Nat} {row row' : Array Bool} {f f' : List UInt64}
    (ha : FrameAgree ns row f f') (hrow' : row'.size = ns)
    (hsub : ∀ v, v < ns → row'.getD v false = true → row.getD v false = true) :
    FrameAgree ns row' f f' :=
  ⟨ha.f_len, ha.f'_len, hrow', fun v hv hr' => ha.agree v hv (hsub v hv hr')⟩

public theorem frameAgree_writeSlice_both {ns : Nat} {row row' : Array Bool}
    (f f' : List UInt64) (base : Nat) (res : List UInt64)
    (ha : FrameAgree ns row f f') (hrow' : row'.size = ns) (hle : base + res.length ≤ ns)
    (hstep : ∀ v, v < ns → row'.getD v false = true → ¬(base ≤ v ∧ v < base + res.length) →
      row.getD v false = true) :
    FrameAgree ns row' (AVM.writeSlice f base res) (AVM.writeSlice f' base res) := by
  refine ⟨by rw [writeSlice_length]; exact ha.f_len, by rw [writeSlice_length]; exact ha.f'_len,
    hrow', ?_⟩
  intro v hv hr'
  by_cases hin : base ≤ v ∧ v < base + res.length
  · exact writeSlice_getD_in_eq res f f' base ns v ha.f_len ha.f'_len hle hin.1 hin.2
  · have hout : v < base ∨ base + res.length ≤ v := by omega
    rw [writeSlice_getD_out res f base v hout, writeSlice_getD_out res f' base v hout]
    exact ha.agree v hv (hstep v hv hr' hin)

end LeanQbe.T.FastInterp
