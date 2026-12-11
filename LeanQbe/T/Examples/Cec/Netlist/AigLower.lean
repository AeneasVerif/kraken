/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Cec.Netlist.AigLowerCore

/-!
# Elaborated Netlist IR, Direct Semantics & AIG Lowering (`Cec.Netlist.AigLower`)

Re-exports `Cec.Netlist.AigLowerCore` (`ElabNetlist`, `evalDrivers`, `evalFlopNext`,
`evalNetlistNext`, `evalNetlistOut`, `evalDrivers_fixpoint`, `lowerElabToAig`,
`lowerElabToAig_sound`, `lowerElabToAig_lits_wf`) and provides:
- Linear `O(N)` rank-witness acyclicity (`isTopoDriversFast`), source-tag disjointness
  (`checkSourcesWfFast`, `checkElabWfFast`), and linear-time lowering (`initLitMapFast`,
  `lowerElabToAigFast`) proved equal/sound w.r.t. the core specs.
- Scan-mux (`se = false`), `QN` inversion, lockup-latch transparency, and dual async/sync
  clear/preset precedence theorems.
- Multi-clock domain tick-vector semantics (`ClockDomain`, `evalNetlistNextDomains`) and verified
  multi-clock lowering (`lowerElabToAigDomains`, `lowerElabToAigDomains_sound`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Cec.Netlist

open LeanQbe.T.Examples.Bitblast.Ref
open LeanQbe.T.Examples.Cec.Seq
open AigLowerDetail

/-! ## 5. Linear `O(N)` Rank-Witness Acyclicity, Source Disjointness & Fast AIG Lowering -/

@[expose] public section

/-- Build a 1-based position rank witness array (`ranks[d_i.outId] = i + 1`, non-drivers = `0`)
in `O(numNets + |ds|)` time (tail-recursive). -/
def computeDriverRanksAux (idx : Nat) (ranks : Array Nat) : List CombNetDriver → Array Nat
  | [] => ranks
  | d :: ds =>
    let ranks' := if h : d.outId < ranks.size then ranks.set d.outId (idx + 1) h else ranks
    computeDriverRanksAux (idx + 1) ranks' ds

/-- Build a topological rank witness array for `ds` over `0 .. numNets - 1`. -/
def computeDriverRanks (numNets : Nat) (ds : List CombNetDriver) : Array Nat :=
  computeDriverRanksAux 0 (Array.replicate numNets 0) ds

/-- Tail-recursive `O(|ds| + |edges|)` rank-witness acyclicity checker:
verifies that driver `d_i` has rank `idx + 1` and all its dependencies have rank `< idx + 1`. -/
def checkTopoRanksFrom (ranks : Array Nat) (idx : Nat) : List CombNetDriver → Bool
  | [] => true
  | d :: ds =>
    if ranks.getD d.outId 0 == idx + 1 &&
       d.expr.deps.all (fun dep => decide (ranks.getD dep 0 < idx + 1)) then
      checkTopoRanksFrom ranks (idx + 1) ds
    else
      false

/-- Linear-time topological order verifier backed by a rank witness array `ranks`. -/
def checkTopoRanks (ranks : Array Nat) (ds : List CombNetDriver) : Bool :=
  checkTopoRanksFrom ranks 0 ds

/-- Linear-time `O(numNets + |ds| + |edges|)` drop-in replacement for `isTopoDrivers`. -/
def isTopoDriversFast (numNets : Nat) (ds : List CombNetDriver) : Bool :=
  checkTopoRanks (computeDriverRanks numNets ds) ds

end

private theorem checkTopoRanksFrom_gt (ranks : Array Nat) (idx : Nat) (ds : List CombNetDriver)
    (h : checkTopoRanksFrom ranks idx ds = true) :
    ∀ d ∈ ds, idx < ranks.getD d.outId 0 := by
  induction ds generalizing idx with
  | nil => intro d hd; cases hd
  | cons d0 ds ih =>
    unfold checkTopoRanksFrom at h
    split at h
    · next hcond =>
      simp only [Bool.and_eq_true, beq_iff_eq] at hcond
      intro d hd
      rcases List.mem_cons.mp hd with rfl | hmem
      · omega
      · have hgt := ih (idx + 1) h d hmem; omega
    · simp at h

private theorem checkTopoRanksFrom_implies_isTopoDrivers (ranks : Array Nat) (idx : Nat)
    (ds : List CombNetDriver) (h : checkTopoRanksFrom ranks idx ds = true) :
    isTopoDrivers ds = true := by
  induction ds generalizing idx with
  | nil => rfl
  | cons d0 ds ih =>
    unfold checkTopoRanksFrom at h
    split at h
    · next hcond =>
      simp only [Bool.and_eq_true, beq_iff_eq] at hcond
      have hGt := checkTopoRanksFrom_gt ranks (idx + 1) ds h
      have hNoDup : (!(ds.any (fun d' => d'.outId == d0.outId))) = true := by
        rw [Bool.not_eq_true', List.any_eq_false]
        intro d' hd' heq; have hlt := hGt d' hd'; rw [beq_iff_eq.mp heq, hcond.1] at hlt; omega
      have hDeps : d0.expr.deps.all (fun dep =>
          dep != d0.outId && !(ds.any (fun d' => d'.outId == dep))) = true := by
        rw [List.all_eq_true]
        intro dep hdep
        have hltDep : ranks.getD dep 0 < idx + 1 :=
          of_decide_eq_true (List.all_eq_true.mp hcond.2 dep hdep)
        rw [Bool.and_eq_true, bne_iff_ne, Bool.not_eq_true', List.any_eq_false]
        refine ⟨fun heq => by rw [heq, hcond.1] at hltDep; omega, fun d' hd' heq => by
          have hgt' := hGt d' hd'; rw [beq_iff_eq.mp heq] at hgt'; omega⟩
      simp only [isTopoDrivers, hNoDup, hDeps, ih (idx + 1) h, Bool.and_self]
    · simp at h

public section

/-- Rank-witness acyclicity soundness: `checkTopoRanks ranks ds = true` implies `isTopoDrivers`. -/
theorem checkTopoRanks_implies_isTopoDrivers (ranks : Array Nat) (ds : List CombNetDriver)
    (h : checkTopoRanks ranks ds = true) : isTopoDrivers ds = true :=
  checkTopoRanksFrom_implies_isTopoDrivers ranks 0 ds h

/-- Soundness of `isTopoDriversFast`: linear-time check implies `isTopoDrivers`. -/
theorem isTopoDriversFast_implies_isTopoDrivers (numNets : Nat) (ds : List CombNetDriver)
    (h : isTopoDriversFast numNets ds = true) : isTopoDrivers ds = true :=
  checkTopoRanks_implies_isTopoDrivers _ ds h

/-- Direct topological fixpoint soundness from an `O(N)` rank witness `ranks`. -/
theorem evalDrivers_fixpoint_of_ranks (env : NetId → Bool) (ds : List CombNetDriver)
    (ranks : Array Nat) (h : checkTopoRanks ranks ds = true) :
    ∀ d ∈ ds, evalDrivers env ds d.outId = d.expr.eval (evalDrivers env ds) :=
  evalDrivers_fixpoint env ds (checkTopoRanks_implies_isTopoDrivers ranks ds h)

end

@[expose] public section

def fillPiTagsAux (piIds : Array NetId) : Nat → Nat → Array Nat → Array Nat
  | 0, _, tags => tags
  | rem + 1, idx, tags =>
    if h : idx < piIds.size then
      let id := piIds[idx]
      let tags' := if h2 : id < tags.size then tags.set id (idx + 1) h2 else tags
      fillPiTagsAux piIds rem (idx + 1) tags'
    else tags

/-- Fill primary-input source tags `tags[piIds[i]] = i + 1` in `O(I)` time. -/
def fillPiTags (piIds : Array NetId) (idx : Nat) (tags : Array Nat) : Array Nat :=
  fillPiTagsAux piIds (piIds.size - idx) idx tags

def fillFlopTagsAux (flops : Array ElabFlop) (base : Nat) :
    Nat → Nat → Array Nat → Array Nat
  | 0, _, tags => tags
  | rem + 1, idx, tags =>
    if h : idx < flops.size then
      let id := flops[idx].qId
      let tags' := if h2 : id < tags.size then tags.set id (base + idx + 1) h2 else tags
      fillFlopTagsAux flops base rem (idx + 1) tags'
    else tags

/-- Fill flop-`Q` source tags `tags[flops[j].qId] = base + j + 1` in `O(L)` time. -/
def fillFlopTags (flops : Array ElabFlop) (base idx : Nat) (tags : Array Nat) : Array Nat :=
  fillFlopTagsAux flops base (flops.size - idx) idx tags

/-- Compute source ownership tag witness array in `O(numNets + I + L)` time. -/
def computeSourceTags (nl : ElabNetlist) : Array Nat :=
  let t0 := Array.replicate nl.numNets 0
  let t1 := fillPiTags nl.piIds 0 t0
  fillFlopTags nl.flops nl.piIds.size 0 t1

def checkPiTagsAux (tags : Array Nat) (piIds : Array NetId) : Nat → Nat → Bool
  | 0, _ => true
  | rem + 1, idx =>
    if h : idx < piIds.size then
      if tags.getD piIds[idx] 0 == idx + 1 then
        checkPiTagsAux tags piIds rem (idx + 1)
      else false
    else true

/-- Verify primary-input tags `tags[piIds[i]] == i + 1` in `O(I)` time. -/
def checkPiTagsFrom (tags : Array Nat) (piIds : Array NetId) (idx : Nat) : Bool :=
  checkPiTagsAux tags piIds (piIds.size - idx) idx

def checkFlopTagsAux (tags : Array Nat) (base : Nat) (flops : Array ElabFlop) :
    Nat → Nat → Bool
  | 0, _ => true
  | rem + 1, idx =>
    if h : idx < flops.size then
      if tags.getD flops[idx].qId 0 == base + idx + 1 then
        checkFlopTagsAux tags base flops rem (idx + 1)
      else false
    else true

/-- Verify flop-`Q` tags `tags[flops[j].qId] == base + j + 1` in `O(L)` time. -/
def checkFlopTagsFrom (tags : Array Nat) (base : Nat) (flops : Array ElabFlop)
    (idx : Nat) : Bool :=
  checkFlopTagsAux tags base flops (flops.size - idx) idx

/-- Linear-time `O(I + L + |ds|)` source-disjointness & duplicate-freedom verifier using
ownership witness `tags`. -/
def checkSourceTags (tags : Array Nat) (nl : ElabNetlist) : Bool :=
  checkPiTagsFrom tags nl.piIds 0 &&
  checkFlopTagsFrom tags nl.piIds.size nl.flops 0 &&
  nl.drivers.all (fun d => tags.getD d.outId 0 == 0)

/-- Linear-time `O(numNets + I + L + |ds|)` drop-in replacement for `checkSourcesWf`. -/
def checkSourcesWfFast (nl : ElabNetlist) : Bool :=
  checkSourceTags (computeSourceTags nl) nl

end

private theorem checkPiTagsAux_spec (tags : Array Nat) (piIds : Array NetId) :
    ∀ (rem idx : Nat), idx + rem = piIds.size →
    checkPiTagsAux tags piIds rem idx = true →
    ∀ i (hi : i < piIds.size), idx ≤ i → tags.getD piIds[i] 0 = i + 1
  | 0, idx, hEq, _, i, hi, hge => by omega
  | rem + 1, idx, hEq, h, i, hi, hge => by
    have hlt : idx < piIds.size := by omega
    simp only [checkPiTagsAux, hlt, ↓reduceDIte] at h
    split at h
    · next hTag =>
      by_cases he : i = idx
      · subst he; exact beq_iff_eq.mp hTag
      · exact checkPiTagsAux_spec tags piIds rem (idx + 1) (by omega) h i hi (by omega)
    · cases h

private theorem checkPiTagsFrom_spec (tags : Array Nat) (piIds : Array NetId) (idx : Nat)
    (h : checkPiTagsFrom tags piIds idx = true) :
    ∀ i (hi : i < piIds.size), idx ≤ i → tags.getD piIds[i] 0 = i + 1 := by
  by_cases hle : idx ≤ piIds.size
  · exact checkPiTagsAux_spec tags piIds (piIds.size - idx) idx (by omega) h
  · intro i hi hge; omega

private theorem checkFlopTagsAux_spec (tags : Array Nat) (base : Nat) (flops : Array ElabFlop) :
    ∀ (rem idx : Nat), idx + rem = flops.size →
    checkFlopTagsAux tags base flops rem idx = true →
    ∀ j (hj : j < flops.size), idx ≤ j → tags.getD flops[j].qId 0 = base + j + 1
  | 0, idx, hEq, _, j, hj, hge => by omega
  | rem + 1, idx, hEq, h, j, hj, hge => by
    have hlt : idx < flops.size := by omega
    simp only [checkFlopTagsAux, hlt, ↓reduceDIte] at h
    split at h
    · next hTag =>
      by_cases he : j = idx
      · subst he; exact beq_iff_eq.mp hTag
      · exact checkFlopTagsAux_spec tags base flops rem (idx + 1) (by omega) h j hj (by omega)
    · cases h

private theorem checkFlopTagsFrom_spec (tags : Array Nat) (base : Nat) (flops : Array ElabFlop)
    (idx : Nat) (h : checkFlopTagsFrom tags base flops idx = true) :
    ∀ j (hj : j < flops.size), idx ≤ j → tags.getD flops[j].qId 0 = base + j + 1 := by
  by_cases hle : idx ≤ flops.size
  · exact checkFlopTagsAux_spec tags base flops (flops.size - idx) idx (by omega) h
  · intro j hj hge; omega

private theorem nodup_of_getElem_inj {l : List Nat}
    (hinj : ∀ i j (hi : i < l.length) (hj : j < l.length), l[i] = l[j] → i = j) : l.Nodup := by
  rw [List.nodup_iff_pairwise_ne, List.pairwise_iff_getElem]
  intro i j hi hj hij hEq
  exact Nat.ne_of_lt hij (hinj i j hi hj hEq)

public section

/-- Source-tag witness soundness: `checkSourceTags tags nl = true` implies `checkSourcesWf nl`. -/
theorem checkSourceTags_implies_checkSourcesWf (tags : Array Nat) (nl : ElabNetlist)
    (h : checkSourceTags tags nl = true) : checkSourcesWf nl = true := by
  unfold checkSourceTags at h; simp only [Bool.and_eq_true] at h
  rcases h with ⟨⟨hPi, hFl⟩, hDrv⟩
  have hPiT := checkPiTagsFrom_spec tags nl.piIds 0 hPi
  have hFlT := checkFlopTagsFrom_spec tags nl.piIds.size nl.flops 0 hFl
  have hPiNodup : nl.piIds.toList.Nodup := by
    apply nodup_of_getElem_inj; intro i j hi hj hEq
    have hi' : i < nl.piIds.size := by simpa using hi
    have hj' : j < nl.piIds.size := by simpa using hj
    have t1 := hPiT i hi' (Nat.zero_le i); have t2 := hPiT j hj' (Nat.zero_le j)
    rw [show nl.piIds[i]'hi' = nl.piIds[j]'hj' from by simpa using hEq] at t1; omega
  have hQNodup : (nl.flops.toList.map (·.qId)).Nodup := by
    apply nodup_of_getElem_inj; intro i j hi hj hEq
    have hi' : i < nl.flops.size := by simpa using hi
    have hj' : j < nl.flops.size := by simpa using hj
    have t1 := hFlT i hi' (Nat.zero_le i); have t2 := hFlT j hj' (Nat.zero_le j)
    rw [show (nl.flops[i]'hi').qId = (nl.flops[j]'hj').qId from by simpa using hEq] at t1; omega
  have hDisj : nl.piIds.toList.all
      (fun p => !((nl.flops.toList.map (·.qId)).contains p)) = true := by
    rw [List.all_eq_true]; intro p hp
    rw [Bool.not_eq_true']; simp only [List.contains_eq_mem, decide_eq_false_iff_not]
    intro hq
    rcases List.getElem_of_mem hp with ⟨i, hi, rfl⟩
    rcases List.mem_map.mp hq with ⟨f, hf, hfq⟩
    rcases List.getElem_of_mem hf with ⟨j, hj, rfl⟩
    have hi' : i < nl.piIds.size := by simpa using hi
    have hj' : j < nl.flops.size := by simpa using hj
    have t1 := hPiT i hi' (Nat.zero_le i); have t2 := hFlT j hj' (Nat.zero_le j)
    rw [show (nl.flops[j]'hj').qId = nl.piIds[i]'hi' from by simpa using hfq] at t2
    omega
  have hDrvDisj : nl.drivers.all (fun d =>
      !(nl.piIds.toList.contains d.outId) &&
      !((nl.flops.toList.map (·.qId)).contains d.outId)) = true := by
    rw [List.all_eq_true]; intro d hd
    have hd0 : tags.getD d.outId 0 = 0 := beq_iff_eq.mp (List.all_eq_true.mp hDrv d hd)
    simp only [Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem,
      decide_eq_false_iff_not]
    refine ⟨fun hmem => ?_, fun hmem => ?_⟩
    · rcases List.getElem_of_mem hmem with ⟨i, hi, hEq⟩
      have t1 := hPiT i (by simpa using hi) (Nat.zero_le i)
      rw [show nl.piIds[i]'(by simpa using hi) = d.outId from by simpa using hEq] at t1; omega
    · rcases List.mem_map.mp hmem with ⟨f, hf, hfq⟩
      rcases List.getElem_of_mem hf with ⟨j, hj, rfl⟩
      have t2 := hFlT j (by simpa using hj) (Nat.zero_le j)
      rw [show (nl.flops[j]'(by simpa using hj)).qId = d.outId from by simpa using hfq] at t2
      omega
  unfold checkSourcesWf; simp only [Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨⟨⟨hPiNodup, hQNodup⟩, hDisj⟩, hDrvDisj⟩

/-- Soundness of `checkSourcesWfFast`: linear-time check implies `checkSourcesWf`. -/
theorem checkSourcesWfFast_implies_checkSourcesWf (nl : ElabNetlist)
    (h : checkSourcesWfFast nl = true) : checkSourcesWf nl = true :=
  checkSourceTags_implies_checkSourcesWf _ nl h

end

@[expose] public section

def checkArrAllAux {α : Type} (arr : Array α) (p : α → Bool) : Nat → Nat → Bool
  | 0, _ => true
  | rem + 1, idx =>
    if h : idx < arr.size then
      if p arr[idx] then checkArrAllAux arr p rem (idx + 1) else false
    else true

/-- Tail-recursive `O(arr.size)` array universal check without allocating `arr.toList`. -/
def checkArrAllFrom {α : Type} (arr : Array α) (p : α → Bool) (idx : Nat) : Bool :=
  checkArrAllAux arr p (arr.size - idx) idx

end

private theorem checkArrAllAux_spec {α : Type} (arr : Array α) (p : α → Bool) :
    ∀ (rem idx : Nat), idx + rem = arr.size →
    checkArrAllAux arr p rem idx = true →
    ∀ i (hi : i < arr.size), idx ≤ i → p arr[i] = true
  | 0, idx, hEq, _, i, hi, hge => by omega
  | rem + 1, idx, hEq, h, i, hi, hge => by
    have hlt : idx < arr.size := by omega
    simp only [checkArrAllAux, hlt, ↓reduceDIte] at h
    split at h
    · next hp =>
      by_cases he : i = idx
      · subst he; exact hp
      · exact checkArrAllAux_spec arr p rem (idx + 1) (by omega) h i hi (by omega)
    · cases h

private theorem checkArrAllFrom_spec {α : Type} (arr : Array α) (p : α → Bool) (idx : Nat)
    (h : checkArrAllFrom arr p idx = true) :
    ∀ i (hi : i < arr.size), idx ≤ i → p arr[i] = true := by
  by_cases hle : idx ≤ arr.size
  · exact checkArrAllAux_spec arr p (arr.size - idx) idx (by omega) h
  · intro i hi hge; omega

private theorem checkArrAllFrom_zero_implies_list_all {α : Type} (arr : Array α) (p : α → Bool)
    (h : checkArrAllFrom arr p 0 = true) : arr.toList.all p = true := by
  rw [List.all_eq_true]; intro x hx
  rcases List.getElem_of_mem hx with ⟨i, hi, rfl⟩
  simpa using checkArrAllFrom_spec arr p 0 h i (by simpa using hi) (Nat.zero_le i)

@[expose] public section

/-- Linear-time `O(numNets + I + L + |ds| + |edges|)` well-formedness verifier taking
explicit source-tag and topological-rank witness arrays. -/
def checkElabWfWithWitness (nl : ElabNetlist) (tags ranks : Array Nat) : Bool :=
  let piOk := checkArrAllFrom nl.piIds (fun id => decide (id < nl.numNets)) 0
  let poOk := checkArrAllFrom nl.poSigs
    (fun s => s.deps.all (fun id => decide (id < nl.numNets))) 0
  let flOk := checkArrAllFrom nl.flops (fun f =>
    decide (f.qId < nl.numNets) &&
      f.dSig.deps.all (fun id => decide (id < nl.numNets)) &&
      f.enConds.all (fun e => e.deps.all (fun id => decide (id < nl.numNets))) &&
      f.rst.deps.all (fun id => decide (id < nl.numNets))) 0
  let drvOk := nl.drivers.all fun d =>
    decide (d.outId < nl.numNets) && d.expr.deps.all (fun id => decide (id < nl.numNets))
  piOk && poOk && flOk && drvOk && checkSourceTags tags nl && checkTopoRanks ranks nl.drivers

/-- Linear-time `O(numNets + I + L + |ds| + |edges|)` structural well-formedness check. -/
def checkElabWfFast (nl : ElabNetlist) : Bool :=
  checkElabWfWithWitness nl (computeSourceTags nl) (computeDriverRanks nl.numNets nl.drivers)

end

public section

/-- Witness-backed linear check implies `checkElabWf nl = true`. -/
theorem checkElabWfWithWitness_implies_checkElabWf (nl : ElabNetlist) (tags ranks : Array Nat)
    (h : checkElabWfWithWitness nl tags ranks = true) : checkElabWf nl = true := by
  unfold checkElabWfWithWitness at h; simp only [Bool.and_eq_true] at h
  rcases h with ⟨⟨⟨⟨⟨hPi, hPo⟩, hFl⟩, hDrv⟩, hSrc⟩, hTopo⟩
  unfold checkElabWf; simp only [Bool.and_eq_true]
  exact ⟨⟨⟨⟨⟨checkArrAllFrom_zero_implies_list_all _ _ hPi,
    checkArrAllFrom_zero_implies_list_all _ _ hPo⟩,
    checkArrAllFrom_zero_implies_list_all _ _ hFl⟩, hDrv⟩,
    checkSourceTags_implies_checkSourcesWf tags nl hSrc⟩,
    checkTopoRanks_implies_isTopoDrivers ranks nl.drivers hTopo⟩

/-- Soundness of `checkElabWfFast`: linear-time check implies `checkElabWf nl = true`. -/
theorem checkElabWfFast_implies_checkElabWf (nl : ElabNetlist)
    (h : checkElabWfFast nl = true) : checkElabWf nl = true :=
  checkElabWfWithWitness_implies_checkElabWf nl _ _ h

end

@[expose] public section

/-- Tail-recursive `O(k)` reverse-scatter helper assigning `acc[f i |>.1] := (f i).2` from
`k - 1` down to `0` so the smallest matching index wins (matching `List.find?`). -/
def scatterRevAux (f : Nat → Nat × UInt32) : Nat → Array UInt32 → Array UInt32
  | 0, acc => acc
  | k + 1, acc =>
    let (id, lit) := f k
    let acc' := if h : id < acc.size then acc.set id lit h else acc
    scatterRevAux f k acc'

/-- Linear-time `O(numNets + I + L)` `NetId → UInt32` initial AIG literal map, proved
unconditionally equal to `initLitMap`. -/
def initLitMapFast (nl : ElabNetlist) : Array UInt32 :=
  let a0 := Array.replicate nl.numNets (0 : UInt32)
  let a1 := scatterRevAux
    (fun k =>
      let qId := (nl.flops.getD k default).qId
      (qId, UInt32.ofNat (2 * (nl.piIds.size + k + 1))))
    nl.flops.size a0
  scatterRevAux
    (fun k => (nl.piIds.getD k 0, UInt32.ofNat (2 * (k + 1))))
    nl.piIds.size a1

end

private theorem scatterRevAux_size (f : Nat → Nat × UInt32) (k : Nat) (acc : Array UInt32) :
    (scatterRevAux f k acc).size = acc.size := by
  induction k generalizing acc with
  | zero => rfl
  | succ k ih => unfold scatterRevAux; rw [ih]; split <;> simp

private theorem finRange_succ_find? {n : Nat} (p : Fin (n + 1) → Bool) :
    (List.finRange (n + 1)).find? p =
      match (List.finRange n).find? (fun i => p ⟨i.val, by omega⟩) with
      | some i => some ⟨i.val, by omega⟩
      | none => if p ⟨n, Nat.lt_succ_self n⟩ then some ⟨n, Nat.lt_succ_self n⟩ else none := by
  have hRange : List.finRange (n + 1) =
      (List.finRange n).map (fun i => ⟨i.val, by omega⟩) ++ [⟨n, Nat.lt_succ_self n⟩] := by
    apply List.ext_getElem
    · simp
    · intro i hi1 _
      simp only [List.getElem_finRange]
      by_cases hlt : i < n
      · rw [List.getElem_append_left (by simp; exact hlt), List.getElem_map, List.getElem_finRange]
        ext; simp
      · obtain rfl : i = n := by simp at hi1; omega
        rw [List.getElem_append_right (by simp)]; simp
  rw [hRange, List.find?_append, List.find?_map]
  cases h : (List.finRange n).find? (p ∘ fun i : Fin n => (⟨i.val, by omega⟩ : Fin (n + 1))) with
  | some i =>
    have h' : (List.finRange n).find? (fun i : Fin n => p ⟨i.val, by omega⟩) = some i := h
    simp [h']
  | none =>
    have h' : (List.finRange n).find? (fun i : Fin n => p ⟨i.val, by omega⟩) = none := h
    simp [h']

private theorem scatterRevAux_getElem (f : Nat → Nat × UInt32) (k : Nat) (acc : Array UInt32)
    (id : Nat) (hid : id < acc.size) :
    (scatterRevAux f k acc)[id]'(by rw [scatterRevAux_size]; exact hid) =
      match (List.finRange k).find? (fun i => (f i.val).1 == id) with
      | some i => (f i.val).2
      | none => acc[id]'hid := by
  induction k generalizing acc with
  | zero => simp [scatterRevAux]
  | succ k ih =>
    unfold scatterRevAux
    let acc' := if h : (f k).1 < acc.size then acc.set (f k).1 (f k).2 h else acc
    have hsz' : acc'.size = acc.size := by dsimp only [acc']; split <;> simp
    have hstep := ih acc' (by rw [hsz']; exact hid)
    rw [finRange_succ_find?]
    cases hfind : (List.finRange k).find? (fun i => (f i.val).1 == id) with
    | some i => simpa only [hfind] using hstep
    | none =>
      simp only [hfind] at hstep ⊢; rw [hstep]
      by_cases hmatch : (f k).1 = id
      · have hb : ((f k).1 == id) = true := beq_iff_eq.mpr hmatch
        have hlt : (f k).1 < acc.size := by rw [hmatch]; exact hid
        simp only [hb, ↓reduceIte, acc', hlt, ↓reduceDIte]; simp [hmatch]
      · simp only [beq_false_of_ne hmatch, Bool.false_eq_true, ↓reduceIte, acc']
        split
        · next hlt => exact Array.getElem_set_ne hlt hid hmatch
        · rfl

public section

/-- Unconditional equality between linear-time `initLitMapFast` and specification `initLitMap`. -/
theorem initLitMapFast_eq (nl : ElabNetlist) : initLitMapFast nl = initLitMap nl := by
  apply Array.ext
  · simp [initLitMapFast, initLitMap, scatterRevAux_size]
  · intro id h1 h2
    have hid : id < nl.numNets := by simpa [initLitMap] using h2
    dsimp only [initLitMapFast, initLitMap] at h1 h2 ⊢
    rw [Array.getElem_ofFn]
    have hsz1 : (scatterRevAux
        (fun k => ((nl.flops.getD k default).qId, UInt32.ofNat (2 * (nl.piIds.size + k + 1))))
        nl.flops.size (Array.replicate nl.numNets (0 : UInt32))).size = nl.numNets := by
      simp [scatterRevAux_size]
    rw [scatterRevAux_getElem
      (fun k => (nl.piIds.getD k 0, UInt32.ofNat (2 * (k + 1))))
      nl.piIds.size _ id (by rw [hsz1]; exact hid)]
    have hpiPred : (fun i : Fin nl.piIds.size => (nl.piIds.getD i.val 0 == id)) =
        (fun i : Fin nl.piIds.size => (nl.piIds[i] == id)) := by
      funext i; simp [Array.getD_eq_getD_getElem?]
    rw [hpiPred]
    cases (List.finRange nl.piIds.size).find? (fun i => nl.piIds[i] == id) with
    | some _ => rfl
    | none =>
      rw [scatterRevAux_getElem
        (fun k => ((nl.flops.getD k default).qId, UInt32.ofNat (2 * (nl.piIds.size + k + 1))))
        nl.flops.size (Array.replicate nl.numNets (0 : UInt32)) id (by simp [hid])]
      have hflPred : (fun j : Fin nl.flops.size => ((nl.flops.getD j.val default).qId == id)) =
          (fun j : Fin nl.flops.size => (nl.flops[j].qId == id)) := by
        funext j; simp [Array.getD_eq_getD_getElem?]
      rw [hflPred]
      cases (List.finRange nl.flops.size).find? (fun j => nl.flops[j].qId == id) <;> simp

theorem initLitMap_csimp : @initLitMap = @initLitMapFast :=
  funext fun nl => (initLitMapFast_eq nl).symm

end

@[expose] public section

def lowerFlopsArrGo (litMap : Array UInt32) (flops : Array ElabFlop) :
    Nat → Nat → Aig → Array UInt32 → Except String (Aig × Array UInt32)
  | 0, _, g, acc => .ok (g, acc)
  | rem + 1, idx, g, acc =>
    if h : idx < flops.size then do
      let (g1, nl) ← lowerFlopNext g litMap flops[idx]
      lowerFlopsArrGo litMap flops rem (idx + 1) g1 (acc.push nl)
    else .ok (g, acc)

/-- Tail-recursive array-indexed flop lowering avoiding `nl.flops.toList` allocation. -/
def lowerFlopsArrAux (g : Aig) (litMap : Array UInt32) (flops : Array ElabFlop)
    (idx : Nat) (acc : Array UInt32) : Except String (Aig × Array UInt32) :=
  lowerFlopsArrGo litMap flops (flops.size - idx) idx g acc

end

private theorem lowerFlopsArrGo_eq (litMap : Array UInt32) (flops : Array ElabFlop) :
    ∀ (rem idx : Nat) (g : Aig) (acc : Array UInt32), idx + rem = flops.size →
    lowerFlopsArrGo litMap flops rem idx g acc =
      lowerFlopsAux g litMap acc (flops.toList.drop idx)
  | 0, idx, g, acc, hEq => by
    rw [List.drop_eq_nil_of_le (by simp; omega)]; rfl
  | rem + 1, idx, g, acc, hEq => by
    have hlt : idx < flops.size := by omega
    have hdrop : flops.toList.drop idx = flops[idx] :: flops.toList.drop (idx + 1) := by
      rw [List.drop_eq_getElem_cons (by simpa using hlt)]; rfl
    simp only [lowerFlopsArrGo, hlt, ↓reduceDIte]
    rw [hdrop]; unfold lowerFlopsAux
    cases lowerFlopNext g litMap flops[idx] with
    | error _ => rfl
    | ok p1 => exact lowerFlopsArrGo_eq litMap flops rem (idx + 1) p1.1 (acc.push p1.2) (by omega)

private theorem lowerFlopsArrAux_eq (g : Aig) (litMap : Array UInt32) (flops : Array ElabFlop)
    (idx : Nat) (acc : Array UInt32) :
    lowerFlopsArrAux g litMap flops idx acc =
      lowerFlopsAux g litMap acc (flops.toList.drop idx) := by
  by_cases hle : idx ≤ flops.size
  · exact lowerFlopsArrGo_eq litMap flops (flops.size - idx) idx g acc (by omega)
  · have hz : flops.size - idx = 0 := by omega
    simp only [lowerFlopsArrAux, hz, lowerFlopsArrGo]
    rw [List.drop_eq_nil_of_le (by simp; omega)]; rfl

@[expose] public section

/-- Linear-time `O(numNets + I + L + |drivers|)` AIG lowering, proved equal to
`lowerElabToAig`. -/
def lowerElabToAigFast (nl : ElabNetlist) :
    Except String (Aig × Array UInt32 × Array UInt32) := do
  if !(2 * (nl.piIds.size + nl.flops.size + 1) < 4294967296) then
    .error "AIG atom capacity exceeded"
  let g0 : Aig := { A := nl.piIds.size + nl.flops.size, nodes := #[] }
  let lm0 := initLitMapFast nl
  let (g1, lm1) ← lowerDrivers g0 lm0 nl.drivers
  let (g2, nextLits) ← lowerFlopsArrAux g1 lm1 nl.flops 0 #[]
  let outLits := nl.poSigs.map (lowerNetSig lm1)
  .ok (g2, nextLits, outLits)

end

public section

/-- Exact equality between linear-time `lowerElabToAigFast` and `lowerElabToAig`. -/
theorem lowerElabToAigFast_eq (nl : ElabNetlist) :
    lowerElabToAigFast nl = lowerElabToAig nl := by
  unfold lowerElabToAigFast lowerElabToAig
  rw [initLitMapFast_eq nl]; simp only [lowerFlopsArrAux_eq, List.drop_zero]

/-! ## 6. Scan-Mux (`se = false`), `QN` Inversion, Dual Clear/Set & Lockup-Latch Soundness -/

/-- When a scan-mux driver `muxId := ite seExpr siExpr dExpr` feeds flop `f.dSig = .net muxId`
and scan-enable is tied off (`seExpr.eval env = false`), the flop's next state equals the
non-scan flop reading `dExpr` directly, completely independent of `siExpr` (and any upstream
scan chain or lockup latch). -/
theorem evalFlopNext_scanMux_se_off (clkActive : Bool) (nl : ElabNetlist)
    (htopo : isTopoDrivers nl.drivers = true)
    (inp : Bits nl.piIds.size) (st : Bits nl.flops.size)
    (muxId : NetId) (seExpr siExpr : CombNetExpr) (dSig : NetSig)
    (f : ElabFlop) (curQ : Bool)
    (hd : f.dSig = .net muxId)
    (hDrv :
      { outId := muxId
      , expr := .ite seExpr siExpr
          (match dSig with | .const b => .const b | .net id => .net id)
      } ∈ nl.drivers)
    (hSeOff : seExpr.eval (evalDrivers (initEnv nl inp st) nl.drivers) = false) :
    evalFlopNext clkActive (evalDrivers (initEnv nl inp st) nl.drivers) f curQ =
      evalFlopNext clkActive (evalDrivers (initEnv nl inp st) nl.drivers)
        { f with dSig := dSig } curQ := by
  let env := evalDrivers (initEnv nl inp st) nl.drivers
  have hFix := evalDrivers_fixpoint (initEnv nl inp st) nl.drivers htopo _ hDrv
  have hMux : env muxId = dSig.eval env := by
    change env muxId = _ at hFix; rw [hFix]
    simp only [CombNetExpr.eval, hSeOff, Bool.false_eq_true, ↓reduceIte]
    cases dSig <;> rfl
  have hDEq : f.dSig.eval env = dSig.eval env := by rw [hd]; exact hMux
  unfold evalFlopNext; dsimp only [env] at hDEq; simp only [hDEq]

/-- Under a topologically valid netlist, an inverted flop output driver `qnId := !qId` evaluates
to the exact Boolean negation `!(st j)` of flop `j`'s current state. -/
theorem evalDrivers_qn_not_q {nl : ElabNetlist} (hsrc : checkSourcesWf nl = true)
    (htopo : isTopoDrivers nl.drivers = true)
    (inp : Bits nl.piIds.size) (st : Bits nl.flops.size)
    (j : Fin nl.flops.size) (qnId : NetId)
    (hDrv : { outId := qnId, expr := .not (.net nl.flops[j].qId) } ∈ nl.drivers) :
    evalDrivers (initEnv nl inp st) nl.drivers qnId = !(st j) := by
  have hFix := evalDrivers_fixpoint (initEnv nl inp st) nl.drivers htopo _ hDrv
  have hQ := initEnv_flop_qId hsrc inp st j
  dsimp only [CombNetExpr.eval] at hFix; rw [hFix]; exact congrArg (!·) hQ

/-- Under a topologically valid netlist, a transparent lockup-latch pass-through driver
`qId := dExpr` (and optional `qnId := !dExpr`) evaluates transparently to `dExpr.eval env`
(and `!(dExpr.eval env)`). -/
theorem evalDrivers_lockup_transparent {nl : ElabNetlist}
    (htopo : isTopoDrivers nl.drivers = true)
    (inp : Bits nl.piIds.size) (st : Bits nl.flops.size)
    (qId : NetId) (dExpr : CombNetExpr)
    (hDrv : { outId := qId, expr := dExpr } ∈ nl.drivers) :
    evalDrivers (initEnv nl inp st) nl.drivers qId =
      dExpr.eval (evalDrivers (initEnv nl inp st) nl.drivers) :=
  evalDrivers_fixpoint (initEnv nl inp st) nl.drivers htopo _ hDrv

/-- Dual async clear + async preset precedence: when both are active, primary clear (`rst`)
takes priority over secondary preset (`preset`), and async preset overrides clock-gating. -/
theorem evalFlopNext_dual_async_clear_over_preset (clkActive : Bool) (env : NetId → Bool)
    (f : ElabFlop) (curQ : Bool) (rSig sSig : NetSig)
    (hRK : f.rst.kind = .async) (hRS : f.rst.sig? = some rSig)
    (hSK : f.rst.setKind = .async) (hSS : f.rst.setSig? = some sSig) :
    (rSig.eval env = f.rst.active → evalFlopNext clkActive env f curQ = f.rst.resetVal) ∧
    (rSig.eval env ≠ f.rst.active → sSig.eval env = f.rst.setActive →
      evalFlopNext clkActive env f curQ = f.rst.setVal) := by
  refine ⟨fun hr => by simp [evalFlopNext, hRK, hRS, hr], fun hr hs => ?_⟩
  simp [evalFlopNext, hRK, hRS, hSK, hSS, beq_false_of_ne hr, hs]

/-- Dual sync clear + sync preset precedence: both fire only when `clkActive && effEn`, with
primary clear (`rst`) beating secondary preset (`preset`). -/
theorem evalFlopNext_dual_sync_clear_over_preset (env : NetId → Bool)
    (f : ElabFlop) (curQ : Bool) (rSig sSig : NetSig)
    (hRK : f.rst.kind = .sync) (hRS : f.rst.sig? = some rSig)
    (hSK : f.rst.setKind = .sync) (hSS : f.rst.setSig? = some sSig) :
    evalFlopNext false env f curQ = curQ ∧
    (f.enConds.all (ElabEnable.eval env) = true →
      (rSig.eval env = f.rst.active → evalFlopNext true env f curQ = f.rst.resetVal) ∧
      (rSig.eval env ≠ f.rst.active → sSig.eval env = f.rst.setActive →
        evalFlopNext true env f curQ = f.rst.setVal)) := by
  refine ⟨by simp [evalFlopNext, hRK, hSK], fun hen =>
    ⟨fun hr => by simp [evalFlopNext, hRK, hRS, hSK, hen, hr],
     fun hr hs => by simp [evalFlopNext, hRK, hRS, hSK, hSS, hen, beq_false_of_ne hr, hs]⟩⟩

end

/-! ## 7. Multi-Clock Domain Tick-Vector Semantics & Verified Lowering -/

@[expose] public section

/-- Canonical clock domain identified by `(rootClock, clkPol)`. -/
structure ClockDomain where
  rootClock : NetSig
  clkPol : ClockPolarity
  deriving DecidableEq, Repr, Inhabited

/-- Collect distinct `(rootClock, clkPol)` clock domains across all flops in first-seen order. -/
def ElabNetlist.clockDomains (nl : ElabNetlist) : Array ClockDomain :=
  nl.flops.foldl (fun acc f =>
    let dom : ClockDomain := { rootClock := f.rootClock, clkPol := f.clkPol }
    if acc.contains dom then acc else acc.push dom) #[]

/-- Look up the domain index of flop `f` inside `domains` (`domains.size` if absent). -/
def ElabNetlist.flopDomainIdx (domains : Array ClockDomain) (f : ElabFlop) : Nat :=
  let dom : ClockDomain := { rootClock := f.rootClock, clkPol := f.clkPol }
  match (List.finRange domains.size).find? (fun d => domains[d] == dom) with
  | some d => d.val
  | none => domains.size

/-- Multi-clock next-state evaluation parameterized by per-domain clock ticks
`clkTicks : Bits domains.size`. Each flop `j` ticks iff its `(rootClock, clkPol)` domain
is active in `clkTicks` (and its ICG/enable chain holds), while async resets fire regardless. -/
def evalNetlistNextDomains (nl : ElabNetlist) (domains : Array ClockDomain)
    (clkTicks : Bits domains.size) (inp : Bits nl.piIds.size) (st : Bits nl.flops.size) :
    Bits nl.flops.size :=
  let env := evalDrivers (initEnv nl inp st) nl.drivers
  fun j =>
    let dIdx := ElabNetlist.flopDomainIdx domains nl.flops[j]
    let tick := if h : dIdx < domains.size then clkTicks ⟨dIdx, h⟩ else false
    evalFlopNext tick env nl.flops[j] (st j)

/-- Atom valuation for multi-clock AIG lowering:
- `1 .. nDomains`: clock-domain tick bits `clkTicks`
- `nDomains + 1 .. nDomains + I`: primary inputs `inp`
- `nDomains + I + 1 .. nDomains + I + L`: flop states `st`. -/
def encodeEnvDomains (nl : ElabNetlist) (nDomains : Nat) (clkTicks : Bits nDomains)
    (inp : Bits nl.piIds.size) (st : Bits nl.flops.size) : Nat → Bool :=
  fun n =>
    if n == 0 then false
    else if h0 : n - 1 < nDomains then clkTicks ⟨n - 1, h0⟩
    else if h1 : n - 1 - nDomains < nl.piIds.size then inp ⟨n - 1 - nDomains, h1⟩
    else if h2 : n - 1 - nDomains - nl.piIds.size < nl.flops.size then
      st ⟨n - 1 - nDomains - nl.piIds.size, h2⟩
    else false

/-- Initial `NetId → UInt32` literal map offset by `nDomains` clock-tick atoms. -/
def initLitMapDomains (nl : ElabNetlist) (nDomains : Nat) : Array UInt32 :=
  Array.ofFn (n := nl.numNets) fun id =>
    match (List.finRange nl.piIds.size).find? (fun i => nl.piIds[i] == id.val) with
    | some i => UInt32.ofNat (2 * (nDomains + i.val + 1))
    | none =>
      match (List.finRange nl.flops.size).find? (fun j => nl.flops[j].qId == id.val) with
      | some j => UInt32.ofNat (2 * (nDomains + nl.piIds.size + j.val + 1))
      | none => 0

/-- Lower one flip-flop lane parameterized by an explicit clock-tick AIG literal `clkLit`. -/
def lowerFlopNextWithClk (g : Aig) (litMap : Array UInt32) (clkLit : UInt32) (f : ElabFlop) :
    Except String (Aig × UInt32) := do
  let curLit := litMap.getD f.qId 0
  let dLit := lowerNetSig litMap f.dSig
  let (g1, effEnLit) ← lowerEnableList g litMap f.enConds
  let (g1b, clkEnLit) ← emitAnd g1 clkLit effEnLit
  let rstActiveLit : UInt32 := sigActiveLit litMap f.rst.sig? f.rst.active
  let setActiveLit : UInt32 := sigActiveLit litMap f.rst.setSig? f.rst.setActive
  let rstValLit : UInt32 := if f.rst.resetVal then 1 else 0
  let setValLit : UInt32 := if f.rst.setVal then 1 else 0
  let (g2, d1Lit) ← emitOptOverride f.rst.setKind .sync g1b setActiveLit setValLit dLit
  let (g3, syncLit) ← emitOptOverride f.rst.kind .sync g2 rstActiveLit rstValLit d1Lit
  let (g4, clkLitOut) ← emitIte g3 clkEnLit syncLit curLit
  let (g5, afterAsyncSet) ← emitOptOverride f.rst.setKind .async g4 setActiveLit setValLit clkLitOut
  emitOptOverride f.rst.kind .async g5 rstActiveLit rstValLit afterAsyncSet

/-- Lower a list of flip-flops under multi-clock domain ticks `domains`. -/
def lowerFlopsDomainsAux (g : Aig) (litMap : Array UInt32) (domains : Array ClockDomain)
    (acc : Array UInt32) : List ElabFlop → Except String (Aig × Array UInt32)
  | [] => .ok (g, acc)
  | f :: fs => do
    let dIdx := ElabNetlist.flopDomainIdx domains f
    let clkLit : UInt32 :=
      if dIdx < domains.size then UInt32.ofNat (2 * (dIdx + 1)) else 0
    let (g1, nl) ← lowerFlopNextWithClk g litMap clkLit f
    lowerFlopsDomainsAux g1 litMap domains (acc.push nl) fs

/-- Lower an `ElabNetlist` with explicit per-domain clock-tick inputs `domains`. -/
def lowerElabToAigDomains (nl : ElabNetlist) (domains : Array ClockDomain) :
    Except String (Aig × Array UInt32 × Array UInt32) := do
  if !(2 * (domains.size + nl.piIds.size + nl.flops.size + 1) < 4294967296) then
    .error "AIG atom capacity exceeded"
  let g0 : Aig := { A := domains.size + nl.piIds.size + nl.flops.size, nodes := #[] }
  let lm0 := initLitMapDomains nl domains.size
  let (g1, lm1) ← lowerDrivers g0 lm0 nl.drivers
  let (g2, nextLits) ← lowerFlopsDomainsAux g1 lm1 domains #[] nl.flops.toList
  let outLits := nl.poSigs.map (lowerNetSig lm1)
  .ok (g2, nextLits, outLits)

end

public section

/-- When there is a single clock domain `dom` matching every flop, `evalNetlistNextDomains`
reduces directly to `evalNetlistNext clkActive`! -/
theorem evalNetlistNextDomains_single_eq (nl : ElabNetlist) (dom : ClockDomain)
    (hAll : ∀ j : Fin nl.flops.size,
      nl.flops[j].rootClock = dom.rootClock ∧ nl.flops[j].clkPol = dom.clkPol)
    (clkActive : Bool) (inp : Bits nl.piIds.size) (st : Bits nl.flops.size) :
    evalNetlistNextDomains nl #[dom] (fun _ => clkActive) inp st =
      evalNetlistNext clkActive nl inp st := by
  funext j; rcases dom with ⟨rc, cp⟩; obtain ⟨hrc, hpol⟩ := hAll j
  have hIdx : ElabNetlist.flopDomainIdx #[⟨rc, cp⟩] nl.flops[j] = 0 := by
    unfold ElabNetlist.flopDomainIdx; dsimp only at hrc hpol; rw [hrc, hpol]; simp [List.finRange]
  simp only [evalNetlistNextDomains, evalNetlistNext, hIdx]; simp

end

private theorem initLitMapDomains_matches (nl : ElabNetlist) (nDomains : Nat)
    (clkTicks : Bits nDomains) (inp : Bits nl.piIds.size) (st : Bits nl.flops.size)
    (hb : 2 * (nDomains + nl.piIds.size + nl.flops.size + 1) < 4294967296) :
    let g0 : Aig := { A := nDomains + nl.piIds.size + nl.flops.size, nodes := #[] }
    LitMapMatches g0 (initLitMapDomains nl nDomains) nl.numNets (initEnv nl inp st)
      (encodeEnvDomains nl nDomains clkTicks inp st) := by
  intro g0
  refine ⟨fun i hi => by simp [g0] at hi, by simp [initLitMapDomains], fun id hid => ?_⟩
  unfold initLitMapDomains initEnv
  simp only [Array.getD_eq_getD_getElem?]
  rw [Array.getElem?_eq_getElem (by simp; exact hid)]
  simp only [Option.getD_some, Array.getElem_ofFn]
  cases hpi : (List.finRange nl.piIds.size).find? (fun i => nl.piIds[i] == id) with
  | some i =>
    have hbd : 2 * (nDomains + i.val + 1) < 4294967296 := by have := i.isLt; omega
    have ha := evalLit_atom_u32 g0 (encodeEnvDomains nl nDomains clkTicks inp st)
      (k := nDomains + i.val + 1) (by omega) (by simp [g0]; omega) hbd
    have hNotD : ¬ (nDomains + i.val < nDomains) := by omega
    have hSub : nDomains + i.val - nDomains = i.val := by omega
    exact ⟨by rw [ha.1]; simp [g0]; omega,
      by rw [ha.2]; simp [encodeEnvDomains, hNotD, hSub, i.isLt]⟩
  | none =>
    cases hfl : (List.finRange nl.flops.size).find? (fun j => nl.flops[j].qId == id) with
    | some j =>
      have hbd : 2 * (nDomains + nl.piIds.size + j.val + 1) < 4294967296 := by
        have := j.isLt; omega
      have ha := evalLit_atom_u32 g0 (encodeEnvDomains nl nDomains clkTicks inp st)
        (k := nDomains + nl.piIds.size + j.val + 1) (by omega) (by simp [g0]; omega) hbd
      have hNotD : ¬ (nDomains + nl.piIds.size + j.val < nDomains) := by omega
      have hNotP : ¬ (nDomains + nl.piIds.size + j.val - nDomains < nl.piIds.size) := by omega
      have hSub : nDomains + nl.piIds.size + j.val - nDomains - nl.piIds.size = j.val := by omega
      exact ⟨by rw [ha.1]; simp [g0],
        by rw [ha.2]; simp [encodeEnvDomains, hNotD, hNotP, hSub, j.isLt]⟩
    | none => simp [g0]

private theorem lowerFlopNextWithClk_spec {g g' : Aig} {lm : Array UInt32} {numNets : Nat}
    {env : NetId → Bool} {ρ : Nat → Bool} {clkLit : UInt32} {clkActive : Bool}
    {f : ElabFlop} {curQ : Bool} {out : UInt32}
    (hm : LitMapMatches g lm numNets env ρ)
    (hClkLt : (clkLit >>> 1).toNat < g.A + 1 + g.nodes.size)
    (hClkVal : g.evalLit ρ clkLit = clkActive)
    (hcur : f.qId < numNets) (hqEq : env f.qId = curQ)
    (hd : ∀ id ∈ f.dSig.deps, id < numNets)
    (hen : ∀ e ∈ f.enConds, ∀ id ∈ e.deps, id < numNets)
    (hrst : ∀ id ∈ f.rst.deps, id < numNets)
    (h : lowerFlopNextWithClk g lm clkLit f = .ok (g', out)) :
    g ≤ g' ∧ g'.Wf ∧ (out >>> 1).toNat < g'.A + 1 + g'.nodes.size ∧
      g'.evalLit ρ out = evalFlopNext clkActive env f curQ := by
  unfold lowerFlopNextWithClk at h
  cases hEn : lowerEnableList g lm f.enConds with
  | error err => simp [hEn, bind, Except.bind] at h
  | ok p1 =>
    simp only [hEn, bind, Except.bind] at h
    have hsEn := lowerEnableList_spec hm hen hEn
    cases hAnd : emitAnd p1.1 clkLit p1.2 with
    | error err => simp [hAnd] at h
    | ok p1b =>
      simp only [hAnd] at h
      have hsAnd := emitAnd_spec hsEn.2.1 (lit_lt_ext hsEn.1 hClkLt) hsEn.2.2.1 hAnd
      have h01b := Aig.extends_trans hsEn.1 hsAnd.1
      have hClkEnVal : p1b.1.evalLit ρ p1b.2 =
          (clkActive && f.enConds.all (ElabEnable.eval env)) := by
        rw [hsAnd.2.2.2 ρ, Aig.evalLit_extend_node hsEn.1 hClkLt, hClkVal, hsEn.2.2.2]
      have hsT := lowerFlopTail_spec hm h01b hsAnd.2.1 hsAnd.2.2.1 hClkEnVal hcur hqEq hd hrst h
      exact ⟨Aig.extends_trans h01b hsT.1, hsT.2.1, hsT.2.2.1, hsT.2.2.2⟩

private theorem lowerFlopsDomainsAux_spec {g g' : Aig} {lm : Array UInt32} {numNets : Nat}
    {env : NetId → Bool} {ρ : Nat → Bool} {domains : Array ClockDomain}
    {clkTicks : Bits domains.size} {acc acc' : Array UInt32} {fs : List ElabFlop}
    (hm : LitMapMatches g lm numNets env ρ)
    (hDomBound : domains.size ≤ g.A ∧ 2 * (domains.size + 1) < 4294967296)
    (hDomEnv : ∀ d : Fin domains.size, ρ (d.val + 1) = clkTicks d)
    (hacc : ∀ k : Nat, k < acc.size → ((acc.getD k 0) >>> 1).toNat < g.A + 1 + g.nodes.size)
    (hfs : ∀ f ∈ fs,
      f.qId < numNets ∧
      (∀ id ∈ f.dSig.deps, id < numNets) ∧
      (∀ e ∈ f.enConds, ∀ id ∈ e.deps, id < numNets) ∧
      (∀ id ∈ f.rst.deps, id < numNets))
    (h : lowerFlopsDomainsAux g lm domains acc fs = .ok (g', acc')) :
    g ≤ g' ∧ g'.Wf ∧ acc'.size = acc.size + fs.length ∧
      (∀ k : Nat, k < acc.size →
        acc'.getD k 0 = acc.getD k 0 ∧
        g'.evalLit ρ (acc.getD k 0) = g.evalLit ρ (acc.getD k 0)) ∧
      (∀ (k : Nat) (hk : k < fs.length),
        ((acc'.getD (acc.size + k) 0) >>> 1).toNat < g'.A + 1 + g'.nodes.size ∧
        g'.evalLit ρ (acc'.getD (acc.size + k) 0) =
          let dIdx := ElabNetlist.flopDomainIdx domains fs[k]
          let tick := if hd : dIdx < domains.size then clkTicks ⟨dIdx, hd⟩ else false
          evalFlopNext tick env fs[k] (env fs[k].qId)) := by
  refine lowerFlopsFold_spec
    (Inv := fun ga => LitMapMatches ga lm numNets env ρ ∧ domains.size ≤ ga.A) (ρ := ρ)
    (fun ga f =>
      let dIdx := ElabNetlist.flopDomainIdx domains f
      let clkLit : UInt32 := if dIdx < domains.size then UInt32.ofNat (2 * (dIdx + 1)) else 0
      lowerFlopNextWithClk ga lm clkLit f)
    (fun ga acc l => lowerFlopsDomainsAux ga lm domains acc l)
    (fun f =>
      let dIdx := ElabNetlist.flopDomainIdx domains f
      let tick := if hd : dIdx < domains.size then clkTicks ⟨dIdx, hd⟩ else false
      evalFlopNext tick env f (env f.qId))
    (fun _ _ => rfl) (fun _ _ _ _ => rfl)
    (fun ⟨hm', hd⟩ hext hwf' => ⟨litMapMatches_extend hext hwf' hm', by rw [← hext.1]; exact hd⟩)
    ⟨hm, hDomBound.1⟩ hm.1 hacc ?_ h
  intro ga gb f out ⟨hm', hDomA⟩ hwfA hf hstep
  dsimp only at hstep
  let dIdx := ElabNetlist.flopDomainIdx domains f
  let tick : Bool := if hd : dIdx < domains.size then clkTicks ⟨dIdx, hd⟩ else false
  let clkLit : UInt32 := if dIdx < domains.size then UInt32.ofNat (2 * (dIdx + 1)) else 0
  have hClkSpec : (clkLit >>> 1).toNat < ga.A + 1 + ga.nodes.size ∧ ga.evalLit ρ clkLit = tick := by
    dsimp only [clkLit, tick]
    by_cases hd : dIdx < domains.size
    · simp only [hd, ↓reduceIte, ↓reduceDIte]
      have ha := evalLit_atom_u32 ga ρ (k := dIdx + 1) (by omega) (by omega) (by omega)
      exact ⟨by rw [ha.1]; omega, by rw [ha.2, hDomEnv ⟨dIdx, hd⟩]⟩
    · simp only [hd, ↓reduceIte, ↓reduceDIte]; exact ⟨by simp; omega, by simp⟩
  have hb := hfs f hf
  exact lowerFlopNextWithClk_spec hm' hClkSpec.1 hClkSpec.2 hb.1 rfl hb.2.1 hb.2.2.1 hb.2.2.2 hstep

public section

/-- **Soundness of multi-clock domain AIG lowering (`<= std3`):**
whenever `checkElabWf nl = true` and `lowerElabToAigDomains nl domains = .ok (g, nL, oL)`,
the resulting `Aig` is well-formed and agrees bit-for-bit with `evalNetlistNextDomains` and
`evalNetlistOut` for all tick vectors `clkTicks`, primary inputs `inp`, and flop states `st`. -/
theorem lowerElabToAigDomains_sound {nl : ElabNetlist} {domains : Array ClockDomain}
    {g : Aig} {nextLits outLits : Array UInt32}
    (hwf : checkElabWf nl = true)
    (h : lowerElabToAigDomains nl domains = .ok (g, nextLits, outLits)) :
    g.Wf ∧
    (∀ (clkTicks : Bits domains.size) (inp : Bits nl.piIds.size) (st : Bits nl.flops.size)
        (i : Fin nl.flops.size),
      g.evalLit (encodeEnvDomains nl domains.size clkTicks inp st) (nextLits.getD i.val 0) =
        evalNetlistNextDomains nl domains clkTicks inp st i) ∧
    (∀ (clkTicks : Bits domains.size) (inp : Bits nl.piIds.size) (st : Bits nl.flops.size)
        (j : Fin nl.poSigs.size),
      g.evalLit (encodeEnvDomains nl domains.size clkTicks inp st) (outLits.getD j.val 0) =
        evalNetlistOut nl inp st j) := by
  have ⟨_, hPo, hFl, hDrv, hSrc, _⟩ := checkElabWf_parts hwf
  unfold lowerElabToAigDomains at h
  split at h
  · simp [bind, Except.bind] at h
  · next hCap =>
    have hCap' : 2 * (domains.size + nl.piIds.size + nl.flops.size + 1) < 4294967296 := by
      simpa using hCap
    cases hD : lowerDrivers
        ({ A := domains.size + nl.piIds.size + nl.flops.size, nodes := #[] } : Aig)
        (initLitMapDomains nl domains.size) nl.drivers with
    | error err => simp [hD, bind, Except.bind] at h
    | ok pD =>
      simp only [hD, bind, Except.bind] at h
      cases hF : lowerFlopsDomainsAux pD.1 pD.2 domains #[] nl.flops.toList with
      | error err => simp [hF] at h
      | ok pF =>
        simp only [hF, Except.ok.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl, rfl⟩
        have hStep (clkTicks : Bits domains.size) (inp : Bits nl.piIds.size)
            (st : Bits nl.flops.size) :
            pF.1.Wf ∧
            (∀ i : Fin nl.flops.size,
              pF.1.evalLit (encodeEnvDomains nl domains.size clkTicks inp st) (pF.2.getD i.val 0) =
                evalNetlistNextDomains nl domains clkTicks inp st i) ∧
            (∀ j : Fin nl.poSigs.size,
              pF.1.evalLit (encodeEnvDomains nl domains.size clkTicks inp st)
                ((nl.poSigs.map (lowerNetSig pD.2)).getD j.val 0) =
                evalNetlistOut nl inp st j) := by
          have hm0 := initLitMapDomains_matches nl domains.size clkTicks inp st hCap'
          have hDs := lowerDrivers_spec hm0 hDrv hD
          have hDomB : domains.size ≤ pD.1.A ∧ 2 * (domains.size + 1) < 4294967296 :=
            ⟨by rw [← hDs.1.1]; simp; omega, by omega⟩
          have hDomE : ∀ d : Fin domains.size,
              encodeEnvDomains nl domains.size clkTicks inp st (d.val + 1) = clkTicks d := by
            intro d; simp [encodeEnvDomains, d.isLt]
          have hFs := lowerFlopsDomainsAux_spec hDs.2 hDomB hDomE
            (fun _ hk => by simp at hk) hFl hF
          refine ⟨hFs.2.1, fun i => ?_, fun j => ?_⟩
          · have hiL : i.val < nl.flops.toList.length := by simp
            have hEv := (hFs.2.2.2.2 i.val hiL).2
            simp only [Array.size_empty, Nat.zero_add] at hEv
            have hGetFl : nl.flops.toList[i.val]'hiL = nl.flops[i] := rfl
            rw [hGetFl, initEnv_flop_qId hSrc inp st i] at hEv; exact hEv
          · have hPoS := lowerNetSig_spec hDs.2 nl.poSigs[j]
              (hPo nl.poSigs[j] (Array.getElem_mem_toList j.isLt))
            have hGet : (nl.poSigs.map (lowerNetSig pD.2)).getD j.val 0 =
                lowerNetSig pD.2 nl.poSigs[j] := by
              rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by simp [j.isLt]),
                Option.getD_some, Array.getElem_map]; rfl
            rw [hGet, Aig.evalLit_extend_node hFs.1 hPoS.1, hPoS.2]; rfl
        exact ⟨(hStep (Bits.zero _) (Bits.zero _) (Bits.zero _)).1,
          fun ct inp st i => (hStep ct inp st).2.1 i,
          fun ct inp st j => (hStep ct inp st).2.2 j⟩

end

end LeanQbe.T.Examples.Cec.Netlist
