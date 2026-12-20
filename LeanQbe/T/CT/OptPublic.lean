module

public import LeanQbe.T.CT.PublicFlow
import LeanQbe.T.WPGenLemmas
import LeanQbe.T.FlatLemmas
import LeanQbe.T.TFlatShiftKitLemmas
import LeanQbe.T.OpsLemmas

/-!
# Verified Non-CT Optimizations on `declassify`ed / Statically-Public Values (`CT/OptPublic`)
Implements three verified optimizations unlocked **exclusively** on SSA values proved statically
public by `LeanQbe.T.CT.PublicFlow`, together with their composed pipeline `OptPublic`
(`Func.optPublic`) and `PassLeakRefines` proofs (`<= std3`, arXiv:2504.15550):
1. `selectToBranchPublic`: lowers `select t c a b` to `jnz c` when `isPublicArg pubEnv c = true`.
2. `boolShortcircuitPublic`: lowers `let w = or/and .bool a b; jnz w T F` to short-circuiting
   branches (commuting `(a, b)` when `b` is public, sharing non-small arms via `.group`).
3. `ctScanToIndexedLoadPublic`: collapses `N`-entry (`2 ≤ N ≤ 65536`) CT linear table scans into
   a single bounds-clamped indexed load when `isPublicArg pubEnv idx = true`.
-/

set_option autoImplicit false

@[expose] public section

namespace LeanQbe.T.CT

/-! ## 1. Self-Certifying Pattern Matchers & Target Emitters for the 3 Public Optimizations -/
def matchSelectCode :
    {sig ts : List Ty} → (code : OpCode sig ts) → (args : Tup (Arg K) sig) →
    Option ((t : Ty) × (c : Arg K .bool) × (a : Arg K t) × (b : Arg K t) ×
      PLift (∃ h : ts = [t], h ▸ (⟨code, args⟩ : Op K ts) = ⟨.select t, (c, a, b, ())⟩))
  | _, _, .select t, (c, a, b, ()) => some ⟨t, c, a, b, ⟨⟨rfl, rfl⟩⟩⟩
  | _, _, _, _ => none
def substVar0Arg {t : Ty} (rep : Arg K t) {u : Ty} : Arg K u → Option (Arg K u)
  | .imm v => some (.imm v)
  | .var 0 => match tyDecEq t u with | isTrue h => some (h ▸ rep) | isFalse _ => none
  | .var (i + 1) => some (.var i)
def substVar0Args {t : Ty} (rep : Arg K t) :
    {us : List Ty} → Tup (Arg K) us → Option (Tup (Arg K) us)
  | [], () => some ()
  | _ :: _, (a, as) =>
    match substVar0Arg rep a, substVar0Args rep as with
    | some a', some as' => some (a', as')
    | _, _ => none
def emitSelectBranch {rs : List Ty} (t : Ty) (c : Arg K .bool) (a b : Arg K t)
    (k' : TFlat rs) : TFlat rs :=
  let join (body : TFlat rs) : TFlat rs :=
    .group (sig := [[t]]) (.cons (TFlatShiftKit.shiftLabelsTFlat 0 1 body) .nil)
      (.jnz c (.jump (ts := [t]) 0 (a, ())) (.jump (ts := [t]) 0 (b, ())))
  match k' with
  | .ret vs =>
    match substVar0Args a vs, substVar0Args b vs with
    | some vsA, some vsB => .jnz c (.ret vsA) (.ret vsB)
    | _, _ => join (.ret vs)
  | _ => join k'
def matchBoolOrAndCode :
    {sig ts : List Ty} → (code : OpCode sig ts) → (args : Tup (Arg K) sig) →
    Option ((isOr : Bool) × (a : Arg K .bool) × (b : Arg K .bool) ×
      PLift (∃ h : ts = [.bool], h ▸ (⟨code, args⟩ : Op K ts) =
        ⟨if isOr then .or .bool else .and .bool, (a, b, ())⟩))
  | _, _, .or .bool, (a, b, ()) => some ⟨true, a, b, ⟨⟨rfl, rfl⟩⟩⟩
  | _, _, .and .bool, (a, b, ()) => some ⟨false, a, b, ⟨⟨rfl, rfl⟩⟩⟩
  | _, _, _, _ => none
def isSmallTerm {rs : List Ty} : TFlat rs → Bool
  | .jump _ _ | .ret _ | .exit _ _ | .hlt => true
  | _ => false
def pickPublicFirstBool? (pubEnv : List Bool) (a b : Arg K .bool) :
    Option (Arg K .bool × Arg K .bool) :=
  if isPublicArg pubEnv a then some (a, b)
  else if isPublicArg pubEnv b then some (b, a)
  else none
def emitShortcircuitPublic {rs : List Ty} (isOr : Bool) (c1 c2 : Arg K .bool)
    (T F : TFlat rs) : TFlat rs :=
  if isOr then
    if isSmallTerm T then .jnz c1 T (.jnz c2 T F)
    else
      .group (sig := [[]]) (.cons (TFlatShiftKit.shiftLabelsTFlat 0 1 T) .nil)
        (.jnz c1 (.jump (ts := []) 0 ())
          (.jnz c2 (.jump (ts := []) 0 ()) (TFlatShiftKit.shiftLabelsTFlat 0 1 F)))
  else
    if isSmallTerm F then .jnz c1 (.jnz c2 T F) F
    else
      .group (sig := [[]]) (.cons (TFlatShiftKit.shiftLabelsTFlat 0 1 F) .nil)
        (.jnz c1 (.jnz c2 (TFlatShiftKit.shiftLabelsTFlat 0 1 T) (.jump (ts := []) 0 ()))
          (.jump (ts := []) 0 ()))
def matchAddI64ImmCode :
    {sig ts : List Ty} → (code : OpCode sig ts) → (args : Tup (Arg K) sig) →
    Option ((bArg : Arg K (.bits 64)) × (offImm : BitVec 64) × PLift (∃ h : ts = [i64],
      h ▸ (⟨code, args⟩ : Op K ts) = ⟨.add i64, (bArg, .imm offImm, ())⟩))
  | _, _, .add (.bits w), (b, .imm off, ()) =>
    if h : w = 64 then some ⟨h ▸ b, h ▸ off, ⟨by subst h; exact ⟨rfl, rfl⟩⟩⟩ else none
  | _, _, _, _ => none
def matchCmpEqI64ImmCode (jImm : BitVec 64) :
    {sig ts : List Ty} → (code : OpCode sig ts) → (args : Tup (Arg K) sig) →
    Option ((idxArg : Arg K (.bits 64)) × PLift (∃ h : ts = [.bool],
      h ▸ (⟨code, args⟩ : Op K ts) = ⟨.cmp .eq i64 .bool rfl, (idxArg, .imm jImm, ())⟩))
  | _, _, .cmp .eq (.bits w) _ hm, (idxA, .imm c, ()) =>
    if hw : w = 64 then
      if hc : (hw ▸ c : BitVec 64) = jImm then
        some ⟨hw ▸ idxA, ⟨by subst hw; subst hm; subst hc; exact ⟨rfl, rfl⟩⟩⟩
      else none
    else none
  | _, _, _, _ => none
def matchScanSelectCode (t : Ty) :
    {sig ts : List Ty} → (code : OpCode sig ts) → (args : Tup (Arg K) sig) →
    Option (PLift (∃ h : ts = [t],
      h ▸ (⟨code, args⟩ : Op K ts) = ⟨.select t, (.var 0, .var 1, .var 3, ())⟩))
  | _, _, .select t', (.var i0, .var i1, .var i2, ()) =>
    if hi : i0 = 0 ∧ i1 = 1 ∧ i2 = 3 then
      match tyDecEq t' t with
      | isTrue h => some ⟨by rcases hi with ⟨rfl, rfl, rfl⟩; subst h; exact ⟨rfl, rfl⟩⟩
      | isFalse _ => none
    else none
  | _, _, _, _ => none
def emitIndexedLoad {rs : List Ty} (t : Ty) (base idx : Arg K i64) (numEntries : Nat)
    (kCollapsed : TFlat rs) : TFlat rs :=
  .let_ ⟨.cmp .ult i64 .bool rfl, (idx, .imm (BitVec.ofNat 64 numEntries), ())⟩
    (.let_ ⟨.select i64, (.var 0, TFlatShiftKit.shiftArgAbove 0 1 idx, .imm 0#64, ())⟩
      (.let_ ⟨.mul i64, (.var 0, .imm (BitVec.ofNat 64 t.bytes), ())⟩
        (.let_ ⟨.add i64, (TFlatShiftKit.shiftArgAbove 0 3 base, .var 0, ())⟩
          (.load t (.var 0) (TFlatShiftKit.shiftTFlat 1 4 kCollapsed)))))
def matchOneScanStep? {rs : List Ty} (prof : DoitProfile) (t : Ty) (base idx : Arg K i64)
    (j m : Nat) (pubCur : List Bool) (tf : TFlat rs) (planCur : PubPlan) :
    Option (List Bool × PubPlan × (PubValEnv → LeakTrace → Option (PubValEnv × LeakTrace)) ×
      { sub : TFlat rs // nodeCountTFlat sub < nodeCountTFlat tf }) :=
  if !(j < 65536) then none
  else
    match tf with
    | .let_ opAddr kA =>
      match matchAddI64ImmCode opAddr.code opAddr.args with
      | none => none
      | some ⟨bArg, offImm, _⟩ =>
        if !(argEq bArg (TFlatShiftKit.shiftArgAbove 0 m base) &&
             offImm == BitVec.ofNat 64 (j * t.bytes)) then none
        else
          match kA with
          | .load tLoad aLoad kB =>
            match tyDecEq tLoad t with
            | isFalse _ => none
            | isTrue _ =>
              if !argEq aLoad (.var 0) then none
              else
                match kB with
                | .let_ opCmp kC =>
                  match matchCmpEqI64ImmCode (BitVec.ofNat 64 j) opCmp.code opCmp.args with
                  | none => none
                  | some ⟨idxArg, _⟩ =>
                    if !argEq idxArg (TFlatShiftKit.shiftArgAbove 0 (m + 2) idx) then none
                    else
                      match kC with
                      | .let_ opSel kNext =>
                        match matchScanSelectCode t opSel.code opSel.args with
                        | none => none
                        | some _ =>
                          let pub1 := stepLetPub pubCur opAddr
                          let pub2 := false :: markArgPublic pub1 aLoad
                          let pub3 := stepLetPub pub2 opCmp
                          let pub4 := stepLetPub pub3 opSel
                          let stepFn : PubValEnv → LeakTrace → Option (PubValEnv × LeakTrace) :=
                            fun pvCur trCur =>
                              match stepLetRecon prof pubCur pvCur opAddr trCur with
                              | some (pv1, _, _, .load tEv addrEv :: tr2) =>
                                if tEv == t then
                                  let pv2 := none :: markArgPubVal pv1 aLoad addrEv
                                  match stepLetRecon prof pub2 pv2 opCmp tr2 with
                                  | some (pv3, _, _, tr3) =>
                                    match stepLetRecon prof pub3 pv3 opSel tr3 with
                                    | some (pv4, _, _, tr4) => some (pv4, tr4)
                                    | none => none
                                  | none => none
                                else none
                              | _ => none
                          have hlt : nodeCountTFlat kNext <
                              nodeCountTFlat (.let_ opAddr (.load tLoad aLoad (.let_ opCmp
                                (.let_ opSel kNext)))) :=
                            Nat.lt_trans (Nat.lt_succ_self _)
                              (Nat.lt_trans (Nat.lt_succ_self _)
                                (Nat.lt_trans (Nat.lt_succ_self _) (Nat.lt_succ_self _)))
                          some (pub4, planCur.seqK.seqK.seqK.seqK, stepFn, ⟨kNext, hlt⟩)
                      | _ => none
                | _ => none
          | _ => none
    | _ => none
def peelMoreScanSteps {rs : List Ty} (prof : DoitProfile) (t : Ty) (base idx : Arg K i64)
    (j m : Nat) (pubCur : List Bool) (tf : TFlat rs) (planCur : PubPlan) :
    Nat × List Bool × PubPlan × (PubValEnv → LeakTrace → Option (PubValEnv × LeakTrace)) ×
      { sub : TFlat rs // nodeCountTFlat sub ≤ nodeCountTFlat tf } :=
  let rec go : Nat → Nat → Nat → List Bool → (tf : TFlat rs) → PubPlan →
      Nat × List Bool × PubPlan × (PubValEnv → LeakTrace → Option (PubValEnv × LeakTrace)) ×
        { sub : TFlat rs // nodeCountTFlat sub ≤ nodeCountTFlat tf }
    | 0, j, _, pubCur, tf, planCur =>
      (j, pubCur, planCur, (fun pv tr => some (pv, tr)), ⟨tf, Nat.le_refl _⟩)
    | f + 1, j, m, pubCur, tf, planCur =>
      match matchOneScanStep? prof t base idx j m pubCur tf planCur with
      | none => (j, pubCur, planCur, (fun pv tr => some (pv, tr)), ⟨tf, Nat.le_refl _⟩)
      | some (pubNext, planNext, step1, ⟨kNext, hlt⟩) =>
        let (nFinal, pubFinal, planFinal, stepRest, ⟨kFinal, hle⟩) :=
          go f (j + 1) (m + 4) pubNext kNext planNext
        let stepComp := fun pv tr =>
          (step1 pv tr).bind fun (pvMid, trMid) => stepRest pvMid trMid
        (nFinal, pubFinal, planFinal, stepComp, ⟨kFinal, Nat.le_trans hle (Nat.le_of_lt hlt)⟩)
  go (nodeCountTFlat tf) j m pubCur tf planCur
def extractFirstScanIdx? {rs : List Ty} : TFlat rs → Option (Arg K i64)
  | .let_ _ (.load _ _ (.let_ opCmp (.let_ _ _))) =>
    match matchCmpEqI64ImmCode 1#64 opCmp.code opCmp.args with
    | some ⟨idxSh3, _⟩ => if noVarRangeArg 0 3 idxSh3 then some (collapseArg 0 3 idxSh3) else none
    | none => none
  | _ => none
def matchCtScanRoot? {rs : List Ty} (prof : DoitProfile) (pubEnv : List Bool)
    (t : Ty) (base : Arg K i64) (k₁ : TFlat rs) (plan : PubPlan) :
    Option (Arg K i64 × Nat × List Bool × PubPlan ×
      (PubValEnv → LeakTrace → Option (BitVec 64 × PubValEnv × LeakTrace)) ×
      { sub : TFlat rs // nodeCountTFlat sub < nodeCountTFlat k₁ }) :=
  match extractFirstScanIdx? k₁ with
  | some idx =>
    if isPublicArg pubEnv idx then
      let pub0 := false :: markArgPublic pubEnv base
      match matchOneScanStep? prof t base idx 1 1 pub0 k₁ plan.seqK with
      | some (pub1, plan1, step1, ⟨kAfter1, hlt1⟩) =>
        let (numEntries, pubFinal, planFinal, stepRest, ⟨kFinal, hle⟩) :=
          peelMoreScanSteps prof t base idx 2 5 pub1 kAfter1 plan1
        let fullStep : PubValEnv → LeakTrace → Option (BitVec 64 × PubValEnv × LeakTrace) :=
          fun pv tr =>
            match tr with
            | .load t0 a0 :: tr0 =>
              if t0 == t then
                (step1 (none :: markArgPubVal pv base a0) tr0).bind fun (pvMid, trMid) =>
                (stepRest pvMid trMid).map fun (pvEnd, trEnd) => (a0, pvEnd, trEnd)
              else none
            | _ => none
        some (idx, numEntries, pubFinal, planFinal, fullStep,
          ⟨kFinal, Nat.lt_of_le_of_lt hle hlt1⟩)
      | none => none
    else none
  | none => none
def stepPvZeroLeak (prof : DoitProfile) (pubEnv : List Bool) (pv : PubValEnv)
    {ts : List Ty} (op : Op K ts) : Option PubValEnv :=
  match stepLetRecon prof pubEnv pv op [] with | some (p, _, _, _) => some p | none => none

/-! ## 2. Configurable `optPublicFlat` Pass & The 3 Named Public Passes + `OptPublic` -/
structure OptPublicCfg where
  ctScan : Bool := true
  selectToBranch : Bool := true
  boolShortcircuit : Bool := true
  deriving DecidableEq, Repr, Inhabited
def optPublicWalk (prof : DoitProfile) (cfg : OptPublicCfg)
    (pubEnv : List Bool) (blkPub : List (List Bool)) {rs : List Ty}
    (tf : TFlat rs) (plan : PubPlan) : TFlat rs :=
  let rec goBlks (walk : List Bool → TFlat rs → PubPlan → TFlat rs) (pubEnv : List Bool) :
      {sig : List (List Ty)} → List (List Bool) → TBlocks rs sig → PubPlanB → TBlocks rs sig
    | _, _, .nil, _ => .nil
    | _, ms, .cons (ts := ts) b bs, bp =>
      let bpHead := match bp with | .cons p _ => p | .nil => .leaf
      let bpTail := match bp with | .cons _ ps => ps | .nil => .nil
      .cons (walk (pushMask ts (ms.headD []) pubEnv) b bpHead)
        (goBlks walk pubEnv ms.tail bs bpTail)
  let rec go : Nat → List Bool → List (List Bool) → TFlat rs → PubPlan → TFlat rs
    | 0, _, _, tf, _ => tf
    | f + 1, pubEnv, blkPub, tf, plan =>
      let walkSel {ts : List Ty} (op : Op K ts) (k : TFlat rs) (pl : PubPlan) : TFlat rs :=
        if cfg.selectToBranch then
          match matchSelectCode op.code op.args with
          | some ⟨t, c, a, b, _⟩ =>
            if isPublicArg pubEnv c then
              emitSelectBranch t c a b (go f (stepLetPub pubEnv op) blkPub k pl.seqK)
            else .let_ op (go f (stepLetPub pubEnv op) blkPub k pl.seqK)
          | none => .let_ op (go f (stepLetPub pubEnv op) blkPub k pl.seqK)
        else .let_ op (go f (stepLetPub pubEnv op) blkPub k pl.seqK)
      match tf with
      | .let_ op k =>
        if cfg.boolShortcircuit then
          match matchBoolOrAndCode op.code op.args with
          | some ⟨isOr, a, b, _⟩ =>
            match k with
            | .jnz c T F =>
              match argEq c (.var 0), pickPublicFirstBool? pubEnv a b with
              | true, some (c1, c2) =>
                let T' := go f (true :: pubEnv) blkPub T plan.seqK.branchT
                let F' := go f (true :: pubEnv) blkPub F plan.seqK.branchE
                if noVarRangeTFlat 0 1 T' && noVarRangeTFlat 0 1 F' then
                  emitShortcircuitPublic isOr c1 c2 (collapseTFlat 0 1 T') (collapseTFlat 0 1 F')
                else .let_ op (go f (stepLetPub pubEnv op) blkPub (.jnz c T F) plan.seqK)
              | _, _ => walkSel op (.jnz c T F) plan
            | kOther => walkSel op kOther plan
          | none => walkSel op k plan
        else walkSel op k plan
      | .roAddr sym k => .roAddr sym (go f (true :: pubEnv) blkPub k plan.seqK)
      | .fnAddr sym k => .fnAddr sym (go f (true :: pubEnv) blkPub k plan.seqK)
      | .load t a k =>
        if cfg.ctScan then
          match matchCtScanRoot? prof pubEnv t a k plan with
          | some (idx, numEntries, pubFinal, planFinal, _, ⟨kFinal, _⟩) =>
            let kFinal' := go f pubFinal blkPub kFinal planFinal
            let dropK := 4 * (numEntries - 1)
            if noVarRangeTFlat 1 dropK kFinal' then
              emitIndexedLoad t a idx numEntries (collapseTFlat 1 dropK kFinal')
            else .load t a (go f (false :: markArgPublic pubEnv a) blkPub k plan.seqK)
          | none => .load t a (go f (false :: markArgPublic pubEnv a) blkPub k plan.seqK)
        else .load t a (go f (false :: markArgPublic pubEnv a) blkPub k plan.seqK)
      | .store v a k => .store v a (go f (markArgPublic pubEnv a) blkPub k plan.seqK)
      | .call f' bs (hint := h) args k =>
        .call f' bs (hint := h) args (go f (pushRepeatedBool bs false pubEnv) blkPub k plan.seqK)
      | .callTable tbl bs idx args k =>
        .callTable tbl bs idx args (go f (pushRepeatedBool bs false pubEnv) blkPub k plan.seqK)
      | .callInd fn bs args k =>
        .callInd fn bs args
          (go f (pushRepeatedBool bs false (markArgPublic pubEnv fn)) blkPub k plan.seqK)
      | .stackalloc sz al ts body k =>
        .stackalloc sz al ts (go f (false :: pubEnv) [[]] body plan.branchT)
          (go f (pushRepeatedBool ts false pubEnv) blkPub k plan.branchE)
      | .jnz c t e =>
        let pubEnv' := markArgPublic pubEnv c
        .jnz c (go f pubEnv' blkPub t plan.branchT) (go f pubEnv' blkPub e plan.branchE)
      | .jump j args => .jump j args
      | .ret vs => .ret vs
      | .exit f' args => .exit f' args
      | .hlt => .hlt
      | .group (sig := sig) bodies k =>
        let grp := unpackGroupPlan sig plan
        let blkPub' := pushTypes grp.1 blkPub
        .group (goBlks (fun pe b bp => go f pe blkPub' b bp) pubEnv grp.1 bodies grp.2.1)
          (go f pubEnv blkPub' k grp.2.2)
  go (nodeCountTFlat tf) pubEnv blkPub tf plan
def optPublicWalkSelectOrDefault (prof : DoitProfile) (cfg : OptPublicCfg)
    (pubEnv : List Bool) (blkPub : List (List Bool)) {rs ts : List Ty}
    (op : Op K ts) (k : TFlat rs) (plan : PubPlan) : TFlat rs :=
  if cfg.selectToBranch then
    match matchSelectCode op.code op.args with
    | some ⟨t, c, a, b, _⟩ =>
      if isPublicArg pubEnv c then
        emitSelectBranch t c a b (optPublicWalk prof cfg (stepLetPub pubEnv op) blkPub k plan.seqK)
      else .let_ op (optPublicWalk prof cfg (stepLetPub pubEnv op) blkPub k plan.seqK)
    | none => .let_ op (optPublicWalk prof cfg (stepLetPub pubEnv op) blkPub k plan.seqK)
  else .let_ op (optPublicWalk prof cfg (stepLetPub pubEnv op) blkPub k plan.seqK)
def optPublicWalkLetRest (prof : DoitProfile) (cfg : OptPublicCfg)
    (pubEnv : List Bool) (blkPub : List (List Bool)) {rs ts : List Ty}
    (op : Op K ts) (k : TFlat rs) (plan : PubPlan) : TFlat rs :=
  if cfg.boolShortcircuit then
    match matchBoolOrAndCode op.code op.args with
    | some ⟨isOr, a, b, _⟩ =>
      match k with
      | .jnz c T F =>
        match argEq c (.var 0), pickPublicFirstBool? pubEnv a b with
        | true, some (c1, c2) =>
          let T' := optPublicWalk prof cfg (true :: pubEnv) blkPub T plan.seqK.branchT
          let F' := optPublicWalk prof cfg (true :: pubEnv) blkPub F plan.seqK.branchE
          if noVarRangeTFlat 0 1 T' && noVarRangeTFlat 0 1 F' then
            emitShortcircuitPublic isOr c1 c2 (collapseTFlat 0 1 T') (collapseTFlat 0 1 F')
          else
            .let_ op (optPublicWalk prof cfg (stepLetPub pubEnv op) blkPub (.jnz c T F) plan.seqK)
        | _, _ => optPublicWalkSelectOrDefault prof cfg pubEnv blkPub op (.jnz c T F) plan
      | kOther => optPublicWalkSelectOrDefault prof cfg pubEnv blkPub op kOther plan
    | none => optPublicWalkSelectOrDefault prof cfg pubEnv blkPub op k plan
  else optPublicWalkSelectOrDefault prof cfg pubEnv blkPub op k plan
def optPublicWalkBlocks (prof : DoitProfile) (cfg : OptPublicCfg)
    (pubEnv : List Bool) (blkPub : List (List Bool)) {rs : List Ty} :
    {sig : List (List Ty)} → List (List Bool) → TBlocks rs sig → PubPlanB → TBlocks rs sig
  | _, _, .nil, _ => .nil
  | _, ms, .cons (ts := ts) b bs, bp =>
    let bpHead := match bp with | .cons p _ => p | .nil => .leaf
    let bpTail := match bp with | .cons _ ps => ps | .nil => .nil
    .cons (optPublicWalk prof cfg (pushMask ts (ms.headD []) pubEnv) blkPub b bpHead)
      (optPublicWalkBlocks prof cfg pubEnv blkPub ms.tail bs bpTail)
def optPublicFlatWith (prof : DoitProfile) (cfg : OptPublicCfg) (as : List Ty) {rs : List Ty}
    (tf : TFlat rs) : TFlat rs :=
  optPublicWalk prof cfg (initPubEnv as) [] tf (inferPublicPlan as tf)
def optPublicWith (prof : DoitProfile) (cfg : OptPublicCfg) {as rs : List Ty}
    (f : Func as rs) : Func as rs :=
  denoteFunc (as := as) (optPublicFlatWith prof cfg as (reifyFunc f))
def selectToBranchPublicFlat (prof : DoitProfile := .portable) (as : List Ty) {rs : List Ty}
    (tf : TFlat rs) : TFlat rs := optPublicFlatWith prof ⟨false, true, false⟩ as tf
def selectToBranchPublic (prof : DoitProfile := .portable) {as rs : List Ty}
    (f : Func as rs) : Func as rs := optPublicWith prof ⟨false, true, false⟩ f
def boolShortcircuitPublicFlat (prof : DoitProfile := .portable) (as : List Ty) {rs : List Ty}
    (tf : TFlat rs) : TFlat rs := optPublicFlatWith prof ⟨false, false, true⟩ as tf
def boolShortcircuitPublic (prof : DoitProfile := .portable) {as rs : List Ty}
    (f : Func as rs) : Func as rs := optPublicWith prof ⟨false, false, true⟩ f
def ctScanToIndexedLoadPublicFlat (prof : DoitProfile := .portable) (as : List Ty) {rs : List Ty}
    (tf : TFlat rs) : TFlat rs := optPublicFlatWith prof ⟨true, false, false⟩ as tf
def ctScanToIndexedLoadPublic (prof : DoitProfile := .portable) {as rs : List Ty}
    (f : Func as rs) : Func as rs := optPublicWith prof ⟨true, false, false⟩ f
/-- Unified `OptPublic` pass pipeline: `ctScanToIndexedLoadPublic` →
`selectToBranchPublic` → `boolShortcircuitPublic`. -/
def OptPublic (prof : DoitProfile := .portable) {as rs : List Ty} (f : Func as rs) : Func as rs :=
  boolShortcircuitPublic prof (selectToBranchPublic prof (ctScanToIndexedLoadPublic prof f))

/-! ## 3. Deterministic Source-to-Target Trace Simulation Relation (`SimSuffix`) -/
def stepLetDefaultSim (prof : DoitProfile) (pubEnv : List Bool) (pv : PubValEnv)
    {rs ts : List Ty} (op : Op K ts) (k : TFlat rs) (plan : PubPlan) (Δ_src : LeakTrace) :
    Option (List Bool × TFlat rs × PubPlan × PubValEnv × LeakTrace × LeakTrace) :=
  match stepLetRecon prof pubEnv pv op Δ_src with
  | some (pv', _, evs, rest) => some (stepLetPub pubEnv op, k, plan.seqK, pv', evs, rest)
  | none => none
def stepLetSelectOrDefaultSim (prof : DoitProfile) (cfg : OptPublicCfg)
    (pubEnv : List Bool) (pv : PubValEnv)
    {rs ts : List Ty} (op : Op K ts) (k : TFlat rs) (plan : PubPlan) (Δ_src : LeakTrace) :
    Option (List Bool × TFlat rs × PubPlan × PubValEnv × LeakTrace × LeakTrace) :=
  if cfg.selectToBranch then
    match matchSelectCode op.code op.args with
    | some ⟨_, c, _, _, _⟩ =>
      if isPublicArg pubEnv c then
        match evalPubArg pv c, stepLetRecon prof pubEnv pv op Δ_src with
        | some vc, some (pv', _, _, rest) =>
          some (stepLetPub pubEnv op, k, plan.seqK, pv', [.branch vc], rest)
        | _, _ => none
      else stepLetDefaultSim prof pubEnv pv op k plan Δ_src
    | none => stepLetDefaultSim prof pubEnv pv op k plan Δ_src
  else stepLetDefaultSim prof pubEnv pv op k plan Δ_src
def stepLetRestSim (prof : DoitProfile) (cfg : OptPublicCfg)
    (pubEnv : List Bool) (blkPub : List (List Bool)) (pv : PubValEnv)
    {rs ts : List Ty} (op : Op K ts) (k : TFlat rs) (plan : PubPlan) (Δ_src : LeakTrace) :
    Option (List Bool × TFlat rs × PubPlan × PubValEnv × LeakTrace × LeakTrace) :=
  if cfg.boolShortcircuit then
    match matchBoolOrAndCode op.code op.args with
    | some ⟨isOr, a, b, _⟩ =>
      match k with
      | .jnz c T F =>
        match argEq c (.var 0), pickPublicFirstBool? pubEnv a b with
        | true, some (c1, _) =>
          let T' := optPublicWalk prof cfg (true :: pubEnv) blkPub T plan.seqK.branchT
          let F' := optPublicWalk prof cfg (true :: pubEnv) blkPub F plan.seqK.branchE
          if noVarRangeTFlat 0 1 T' && noVarRangeTFlat 0 1 F' then
            match evalPubArg pv c1, Δ_src with
            | some vc1, .branch bw :: rest =>
              let evsTgt : LeakTrace :=
                if isOr then (if vc1 then [.branch true] else [.branch false, .branch bw])
                else (if !vc1 then [.branch false] else [.branch true, .branch bw])
              let arm := if bw then T else F
              let armPlan := if bw then plan.seqK.branchT else plan.seqK.branchE
              some (true :: pubEnv, arm, armPlan, some ⟨.bool, bw⟩ :: pv, evsTgt, rest)
            | _, _ => none
          else stepLetDefaultSim prof pubEnv pv op (.jnz c T F) plan Δ_src
        | _, _ => stepLetSelectOrDefaultSim prof cfg pubEnv pv op (.jnz c T F) plan Δ_src
      | kOther => stepLetSelectOrDefaultSim prof cfg pubEnv pv op kOther plan Δ_src
    | none => stepLetSelectOrDefaultSim prof cfg pubEnv pv op k plan Δ_src
  else stepLetSelectOrDefaultSim prof cfg pubEnv pv op k plan Δ_src
def stepLetOptSim (prof : DoitProfile) (cfg : OptPublicCfg)
    (pubEnv : List Bool) (blkPub : List (List Bool)) (pv : PubValEnv)
    {rs ts : List Ty} (op : Op K ts) (k : TFlat rs) (plan : PubPlan) (Δ_src : LeakTrace) :
    Option (List Bool × TFlat rs × PubPlan × PubValEnv × LeakTrace × LeakTrace) :=
  stepLetRestSim prof cfg pubEnv blkPub pv op k plan Δ_src
def stepLoadOptSim (prof : DoitProfile) (cfg : OptPublicCfg)
    (pubEnv : List Bool) (blkPub : List (List Bool)) (pv : PubValEnv)
    {rs : List Ty} (t : Ty) (a : Arg K i64) (k : TFlat rs) (plan : PubPlan) (Δ_src : LeakTrace) :
    Option (List Bool × TFlat rs × PubPlan × PubValEnv × LeakTrace × LeakTrace) :=
  let defStep : Option (List Bool × TFlat rs × PubPlan × PubValEnv × LeakTrace × LeakTrace) :=
    match Δ_src with
    | .load tEv addr :: rest =>
      if tEv == t then
        some (false :: markArgPublic pubEnv a, k, plan.seqK,
          none :: markArgPubVal pv a addr, [.load t addr], rest)
      else none
    | _ => none
  if cfg.ctScan then
    match matchCtScanRoot? prof pubEnv t a k plan with
    | some (idx, numEntries, pubFinal, planFinal, fullStep, ⟨kFinal, _⟩) =>
      let kFinal' := optPublicWalk prof cfg pubFinal blkPub kFinal planFinal
      if noVarRangeTFlat 1 (4 * (numEntries - 1)) kFinal' then
        match evalPubArg pv idx, fullStep pv Δ_src with
        | some vIdx, some (a0, pvEnd, trEnd) =>
          let effIdx := if vIdx.ult (BitVec.ofNat 64 numEntries) then vIdx else 0#64
          let adr := a0 + effIdx * BitVec.ofNat 64 t.bytes
          some (pubFinal, kFinal, planFinal, pvEnd, [.load t adr], trEnd)
        | _, _ => none
      else defStep
    | none => defStep
  else defStep
def effScanIdx (vIdx : BitVec 64) (bound : Nat) : Nat :=
  if vIdx.toNat < bound then vIdx.toNat else 0

/-- Inductive suffix-trace simulation relation for `optPublicWalk`: single-valued
(`SimSuffix.unique`) and independent of secret runtime inputs and memory. -/
inductive SimSuffix (prof : DoitProfile) (cfg : OptPublicCfg)
    (σCal : Sym → LeakTrace → LeakTrace) {rs : List Ty} :
    List Bool → List (List Bool) → TFlat rs → PubPlan → PubValEnv → BlockSyntaxEnv rs →
    LeakTrace → LeakTrace → Prop
  | let_ {pubEnv blkPub ts} {op : Op K ts} {k kNext : TFlat rs} {plan planNext pubNext pv pvNext}
      {benv Δ_src evsTgt restSrc Δ_tgt} :
      stepLetOptSim prof cfg pubEnv blkPub pv op k plan Δ_src =
        some (pubNext, kNext, planNext, pvNext, evsTgt, restSrc) →
      SimSuffix prof cfg σCal pubNext blkPub kNext planNext pvNext benv restSrc Δ_tgt →
      SimSuffix prof cfg σCal pubEnv blkPub (.let_ op k) plan pv benv Δ_src (evsTgt ++ Δ_tgt)
  | load {pubEnv blkPub t a} {k kNext : TFlat rs} {plan planNext pubNext pv pvNext benv}
      {Δ_src evsTgt restSrc Δ_tgt} :
      stepLoadOptSim prof cfg pubEnv blkPub pv t a k plan Δ_src =
        some (pubNext, kNext, planNext, pvNext, evsTgt, restSrc) →
      SimSuffix prof cfg σCal pubNext blkPub kNext planNext pvNext benv restSrc Δ_tgt →
      SimSuffix prof cfg σCal pubEnv blkPub (.load t a k) plan pv benv Δ_src (evsTgt ++ Δ_tgt)
  | store {pubEnv blkPub t} {v : Arg K t} {a k plan pv benv addr rest Δ_tgt} :
      SimSuffix prof cfg σCal (markArgPublic pubEnv a) blkPub k plan.seqK
        (markArgPubVal pv a addr) benv rest Δ_tgt →
      SimSuffix prof cfg σCal pubEnv blkPub (.store v a k) plan pv benv
        (.store t addr :: rest) (.store t addr :: Δ_tgt)
  | callRet {pubEnv blkPub f as bs} {hint : InlineHint} {args : Tup (Arg K) as}
      {k plan pv benv afterCall Δ_cal Δ_k Δ_tgt} :
      splitAtMatchingRet 0 afterCall = some (Δ_cal, Δ_k) →
      SimSuffix prof cfg σCal (pushRepeatedBool bs false pubEnv) blkPub k plan.seqK
        (pushNonePubVals bs pv) benv Δ_k Δ_tgt →
      SimSuffix prof cfg σCal pubEnv blkPub (.call f bs (hint := hint) args k) plan pv benv
        (.call f :: afterCall) (.call f :: (σCal f Δ_cal ++ Δ_tgt))
  | callExit {pubEnv blkPub f as bs} {hint : InlineHint} {args : Tup (Arg K) as}
      {k plan pv benv afterCall} :
      splitAtMatchingRet 0 afterCall = none →
      SimSuffix prof cfg σCal pubEnv blkPub (.call f bs (hint := hint) args k) plan pv benv
        (.call f :: afterCall) (.call f :: σCal f afterCall)
  | callTableRet {pubEnv blkPub tbl f as bs} {idx : Arg K i32} {idxVal : BitVec 32}
      {args : Tup (Arg K) as} {k plan pv benv afterCall Δ_cal Δ_k Δ_tgt} :
      splitAtMatchingRet 0 afterCall = some (Δ_cal, Δ_k) →
      SimSuffix prof cfg σCal (pushRepeatedBool bs false pubEnv) blkPub k plan.seqK
        (pushNonePubVals bs pv) benv Δ_k Δ_tgt →
      SimSuffix prof cfg σCal pubEnv blkPub (.callTable tbl bs idx args k) plan pv benv
        (.callTable tbl.name idxVal :: .call f :: afterCall)
        (.callTable tbl.name idxVal :: .call f :: (σCal f Δ_cal ++ Δ_tgt))
  | callTableExit {pubEnv blkPub tbl f as bs} {idx : Arg K i32} {idxVal : BitVec 32}
      {args : Tup (Arg K) as} {k plan pv benv afterCall} :
      splitAtMatchingRet 0 afterCall = none →
      SimSuffix prof cfg σCal pubEnv blkPub (.callTable tbl bs idx args k) plan pv benv
        (.callTable tbl.name idxVal :: .call f :: afterCall)
        (.callTable tbl.name idxVal :: .call f :: σCal f afterCall)
  | stackalloc {pubEnv blkPub size align ts} {body k : TFlat rs} {plan pv benv Δ_src Δ_tgt} :
      SimSuffix prof cfg σCal (false :: pubEnv) [[]] body plan.branchT (none :: pv)
        (.done ts k plan.branchE pubEnv blkPub pv benv) Δ_src Δ_tgt →
      SimSuffix prof cfg σCal pubEnv blkPub (.stackalloc size align ts body k) plan pv benv
        Δ_src Δ_tgt
  | jnzTrue {pubEnv blkPub c t e plan pv benv rest Δ_tgt} :
      SimSuffix prof cfg σCal (markArgPublic pubEnv c) blkPub t plan.branchT
        (markArgPubVal pv c true) benv rest Δ_tgt →
      SimSuffix prof cfg σCal pubEnv blkPub (.jnz c t e) plan pv benv
        (.branch true :: rest) (.branch true :: Δ_tgt)
  | jnzFalse {pubEnv blkPub c t e plan pv benv rest Δ_tgt} :
      SimSuffix prof cfg σCal (markArgPublic pubEnv c) blkPub e plan.branchE
        (markArgPubVal pv c false) benv rest Δ_tgt →
      SimSuffix prof cfg σCal pubEnv blkPub (.jnz c t e) plan pv benv
        (.branch false :: rest) (.branch false :: Δ_tgt)
  | jump {pubEnv blkPub ts j} {args : Tup (Arg K) ts} {plan pv benv Δ_src Δ_tgt body bPlan bMask}
      {pubEnvAmb blkPubGrp pvAmb benvGrp} :
      resolveJumpLabel ts benv j =
        some (body, bPlan, bMask, pubEnvAmb, blkPubGrp, pvAmb, benvGrp) →
      SimSuffix prof cfg σCal (pushMask ts bMask pubEnvAmb) blkPubGrp body bPlan
        (pushJumpPubVals pv args bMask pvAmb) benvGrp Δ_src Δ_tgt →
      SimSuffix prof cfg σCal pubEnv blkPub (.jump j args) plan pv benv Δ_src Δ_tgt
  | ret {pubEnv blkPub vs plan pv benv} :
      SimSuffix prof cfg σCal pubEnv blkPub (.ret vs) plan pv benv [.retFn] [.retFn]
  | exit {pubEnv blkPub f as} {args : Tup (Arg K) as} {plan pv benv} :
      SimSuffix prof cfg σCal pubEnv blkPub (.exit f args) plan pv benv [.exitFn f] [.exitFn f]
  | group {pubEnv blkPub sig} {bodies : TBlocks rs sig} {k plan pv benv Δ_src Δ_tgt} :
      SimSuffix prof cfg σCal pubEnv (pushTypes (unpackGroupPlan sig plan).1 blkPub) k
        (unpackGroupPlan sig plan).2.2 pv
        (.cons ⟨sig, bodies, (unpackGroupPlan sig plan).2.1, (unpackGroupPlan sig plan).1,
          pubEnv, blkPub, pv⟩ benv) Δ_src Δ_tgt →
      SimSuffix prof cfg σCal pubEnv blkPub (.group bodies k) plan pv benv Δ_src Δ_tgt

end LeanQbe.T.CT

namespace LeanQbe.T

open LeanQbe.T.CT
abbrev Func.selectToBranchPublic := @LeanQbe.T.CT.selectToBranchPublic
abbrev Func.boolShortcircuitPublic := @LeanQbe.T.CT.boolShortcircuitPublic
abbrev Func.ctScanToIndexedLoadPublic := @LeanQbe.T.CT.ctScanToIndexedLoadPublic
abbrev Func.optPublic := @LeanQbe.T.CT.OptPublic

end LeanQbe.T
end

public section

namespace LeanQbe.T.CT

open TFlatShiftKit
private theorem argEq_eq {t : Ty} {a b : Arg K t} (h : argEq a b = true) : a = b := by
  cases a with
  | var i => cases b with | var j => exact congrArg Arg.var (eq_of_beq h) | imm _ => nomatch h
  | imm x =>
    cases b with | var _ => nomatch h | imm y => exact congrArg Arg.imm (toBits_inj (eq_of_beq h))
private theorem castListTy_self_eq {L : List Ty → Type} (ts : List Ty) (l : L ts) :
    castListTy ts ts l = some l := by
  dsimp only [castListTy]
  cases h : listTyDecEq ts ts with
  | isFalse hne => exact absurd rfl hne
  | isTrue heq => have h' : heq = rfl := rfl; rw [h']
theorem shiftArgAbove_collapseArg (d count : Nat) {t : Ty} :
    (a : Arg K t) → noVarRangeArg d count a = true →
    TFlatShiftKit.shiftArgAbove d count (collapseArg d count a) = a
  | .imm _, _ => rfl
  | .var i, h => by
    let n : Nat := i
    change noVarRangeArg d count (.var n : Arg K t) = true at h
    change TFlatShiftKit.shiftArgAbove d count (collapseArg d count (.var n : Arg K t)) = .var n
    dsimp only [noVarRangeArg, collapseArg, TFlatShiftKit.shiftArgAbove] at h ⊢
    have hor : n < d ∨ d + count ≤ n := of_decide_eq_true h
    rcases hor with hlt | hge_sum
    · have hnge : ¬ (n ≥ d) := Nat.not_le.mpr hlt
      simp only [hlt, hnge, ↓reduceIte]
    · have hnlt : ¬ (n < d) := Nat.not_lt.mpr (Nat.le_trans (Nat.le_add_right d count) hge_sum)
      have hge : n - count ≥ d := Nat.le_sub_of_add_le hge_sum
      simp only [hnlt, hge, ↓reduceIte]
      exact congrArg Arg.var (Nat.sub_add_cancel (Nat.le_trans (Nat.le_add_left count d) hge_sum))
theorem shiftTupAbove_collapseArgs (d count : Nat) :
    {ts : List Ty} → (args : Tup (Arg K) ts) → noVarRangeArgs d count args = true →
    TFlatShiftKit.shiftTupAbove d count (collapseArgs d count args) = args
  | [], (), _ => rfl
  | _ :: _, (a, as), h => by
    simp only [noVarRangeArgs, Bool.and_eq_true] at h
    dsimp only [collapseArgs, TFlatShiftKit.shiftTupAbove]
    rw [shiftArgAbove_collapseArg d count a h.1, shiftTupAbove_collapseArgs d count as h.2]

mutual
theorem shiftTFlat_collapseTFlat (d count : Nat) {rs : List Ty} :
    (tf : TFlat rs) → noVarRangeTFlat d count tf = true →
    TFlatShiftKit.shiftTFlat d count (collapseTFlat d count tf) = tf
  | .let_ (ts := ts) ⟨_, args⟩ k, h => by
    simp only [noVarRangeTFlat, Bool.and_eq_true] at h
    dsimp only [collapseTFlat]; unfold TFlatShiftKit.shiftTFlat; dsimp only
    rw [shiftTupAbove_collapseArgs d count args h.1,
      shiftTFlat_collapseTFlat (d + ts.length) count k h.2]
  | .roAddr _ k, h | .fnAddr _ k, h => by
    dsimp only [noVarRangeTFlat] at h; dsimp only [collapseTFlat]; unfold TFlatShiftKit.shiftTFlat
    rw [shiftTFlat_collapseTFlat (d + 1) count k h]
  | .load _ a k, h => by
    simp only [noVarRangeTFlat, Bool.and_eq_true] at h
    dsimp only [collapseTFlat]; unfold TFlatShiftKit.shiftTFlat
    rw [shiftArgAbove_collapseArg d count a h.1, shiftTFlat_collapseTFlat (d + 1) count k h.2]
  | .store v a k, h => by
    simp only [noVarRangeTFlat, Bool.and_eq_true] at h
    dsimp only [collapseTFlat]; unfold TFlatShiftKit.shiftTFlat
    rw [shiftArgAbove_collapseArg d count v h.1.1, shiftArgAbove_collapseArg d count a h.1.2,
      shiftTFlat_collapseTFlat d count k h.2]
  | .call _ bs args k _, h => by
    simp only [noVarRangeTFlat, Bool.and_eq_true] at h
    dsimp only [collapseTFlat]; unfold TFlatShiftKit.shiftTFlat
    rw [shiftTupAbove_collapseArgs d count args h.1,
      shiftTFlat_collapseTFlat (d + bs.length) count k h.2]
  | .callTable _ bs idx args k, h | .callInd idx bs args k, h => by
    simp only [noVarRangeTFlat, Bool.and_eq_true] at h
    dsimp only [collapseTFlat]; unfold TFlatShiftKit.shiftTFlat
    rw [shiftArgAbove_collapseArg d count idx h.1.1, shiftTupAbove_collapseArgs d count args h.1.2,
      shiftTFlat_collapseTFlat (d + bs.length) count k h.2]
  | .stackalloc _ _ ts body k, h => by
    simp only [noVarRangeTFlat, Bool.and_eq_true] at h
    dsimp only [collapseTFlat]; unfold TFlatShiftKit.shiftTFlat
    rw [shiftTFlat_collapseTFlat (d + 1) count body h.1,
      shiftTFlat_collapseTFlat (d + ts.length) count k h.2]
  | .jnz c t e, h => by
    simp only [noVarRangeTFlat, Bool.and_eq_true] at h
    dsimp only [collapseTFlat]; unfold TFlatShiftKit.shiftTFlat
    rw [shiftArgAbove_collapseArg d count c h.1.1, shiftTFlat_collapseTFlat d count t h.1.2,
      shiftTFlat_collapseTFlat d count e h.2]
  | .jump _ args, h | .ret args, h | .exit _ args, h => by
    dsimp only [collapseTFlat]; unfold TFlatShiftKit.shiftTFlat
    rw [shiftTupAbove_collapseArgs d count args h]
  | .hlt, _ => by dsimp only [collapseTFlat]; unfold TFlatShiftKit.shiftTFlat; rfl
  | .group bs k, h => by
    simp only [noVarRangeTFlat, Bool.and_eq_true] at h
    dsimp only [collapseTFlat]; unfold TFlatShiftKit.shiftTFlat
    rw [shiftTBlocks_collapseTBlocks d count bs h.1, shiftTFlat_collapseTFlat d count k h.2]
theorem shiftTBlocks_collapseTBlocks (d count : Nat) {rs : List Ty} :
    {sig : List (List Ty)} → (bs : TBlocks rs sig) → noVarRangeTBlocks d count bs = true →
    TFlatShiftKit.shiftTBlocks d count (collapseTBlocks d count bs) = bs
  | _, .nil, _ => by dsimp only [collapseTBlocks]; unfold TFlatShiftKit.shiftTBlocks; rfl
  | _, .cons (ts := ts) b bs, h => by
    dsimp only [noVarRangeTBlocks] at h; simp only [Bool.and_eq_true] at h
    dsimp only [collapseTBlocks]; unfold TFlatShiftKit.shiftTBlocks
    rw [shiftTFlat_collapseTFlat (d + ts.length) count b h.1,
      shiftTBlocks_collapseTBlocks d count bs h.2]
end
theorem denote_collapseTFlat (V : Ty → Type) (L : List Ty → Type) {rs : List Ty}
    (pre mid post : List ((u : Ty) × V u)) (ls : List ((ts : List Ty) × L ts))
    (tf : TFlat rs) (hno : noVarRangeTFlat pre.length mid.length tf = true) :
    denote V L (collapseTFlat pre.length mid.length tf) (pre ++ post) ls =
      denote V L tf (pre ++ (mid ++ post)) ls := by
  have hsh := TFlatShiftKit.denote_shiftTFlat V L
    (collapseTFlat pre.length mid.length tf) pre mid post ls
  simpa [shiftTFlat_collapseTFlat pre.length mid.length tf hno] using hsh.symm

/-! ## 4. `substVar0Args`, `SimSuffix.unique`, and Per-Optimization Soundness Lemmas -/
private theorem castTy_self_pub {V : Ty → Type} : (t : Ty) → (v : V t) → castTy t t v = some v
  | .bool, _ => rfl
  | .bits _, _ | .float _, _ => by dsimp only [castTy]; simp
  | .pair a b, _ => by
    dsimp only [castTy]
    cases h1 : tyDecEq a a with
    | isFalse hne => exact absurd rfl hne
    | isTrue heq1 =>
      cases h2 : tyDecEq b b with
      | isFalse hne => exact absurd rfl hne
      | isTrue heq2 => have h1' : heq1 = rfl := rfl; have h2' : heq2 = rfl := rfl; rw [h1', h2']
theorem denoteArg_substVar0Arg {t : Ty} {rep : Arg K t} {rep' : Arg Val t}
    {vs : List ((u : Ty) × Val u)} (hrep : denoteArg vs rep = some rep')
    {u : Ty} {arg argSub : Arg K u} (hsub : substVar0Arg rep arg = some argSub)
    {arg' : Arg Val u} (harg : denoteArg (⟨t, rep'.val⟩ :: vs) arg = some arg') :
    ∃ argSub' : Arg Val u, denoteArg vs argSub = some argSub' ∧ argSub'.val = arg'.val := by
  cases arg with
  | imm c => cases hsub; cases harg; exact ⟨.imm c, rfl, rfl⟩
  | var idx =>
    cases idx with
    | zero =>
      dsimp only [substVar0Arg] at hsub; dsimp only [denoteArg, lookupV, listGet?] at harg
      cases hdec : tyDecEq t u with
      | isFalse _ => rw [hdec] at hsub; nomatch hsub
      | isTrue heq =>
        subst heq; rw [hdec] at hsub; cases hsub
        rw [castTy_self_pub t rep'.val] at harg; cases harg; exact ⟨rep', hrep, rfl⟩
    | succ _ => cases hsub; exact ⟨arg', harg, rfl⟩
theorem denoteArgs_substVar0Args {t : Ty} {rep : Arg K t} {rep' : Arg Val t}
    {vs : List ((u : Ty) × Val u)} (hrep : denoteArg vs rep = some rep') :
    {us : List Ty} → {args argsSub : Tup (Arg K) us} →
    substVar0Args rep args = some argsSub → {args' : Tup (Arg Val) us} →
    denoteArgs (⟨t, rep'.val⟩ :: vs) args = some args' →
    ∃ argsSub' : Tup (Arg Val) us,
      denoteArgs vs argsSub = some argsSub' ∧ vals argsSub' = vals args'
  | [], (), (), _, (), _ => ⟨(), rfl, rfl⟩
  | _ :: _, (a, as), _, hsub, _, hda => by
    dsimp only [substVar0Args] at hsub
    cases s₁ : substVar0Arg rep a with
    | none => rw [s₁] at hsub; nomatch hsub
    | some aSub =>
      rw [s₁] at hsub
      cases s₂ : substVar0Args rep as with
      | none => rw [s₂] at hsub; nomatch hsub
      | some asSub =>
        rw [s₂] at hsub; cases hsub; dsimp only [denoteArgs] at hda
        cases e₁ : denoteArg (⟨t, rep'.val⟩ :: vs) a with
        | none => rw [e₁] at hda; nomatch hda
        | some a' =>
          rw [e₁] at hda
          cases e₂ : denoteArgs (⟨t, rep'.val⟩ :: vs) as with
          | none => rw [e₂] at hda; nomatch hda
          | some as' =>
            rw [e₂] at hda; cases hda
            obtain ⟨aSub', hd₁, hv₁⟩ := denoteArg_substVar0Arg hrep s₁ e₁
            obtain ⟨asSub', hd₂, hv₂⟩ := denoteArgs_substVar0Args hrep s₂ e₂
            exact ⟨(aSub', asSub'), by dsimp only [denoteArgs]; rw [hd₁, hd₂],
              by dsimp only [vals]; rw [hv₁, hv₂]⟩
private def SimSuffixStep (prof : DoitProfile) (cfg : OptPublicCfg)
    (σCal : Sym → LeakTrace → LeakTrace) {rs : List Ty}
    (pubEnv : List Bool) (blkPub : List (List Bool)) (tf : TFlat rs) (plan : PubPlan)
    (pv : PubValEnv) (benv : BlockSyntaxEnv rs) (Δ_src Δ_tgt : LeakTrace) : Prop :=
  match tf with
  | .let_ op k =>
    ∃ pubNext kNext planNext pvNext evsTgt restSrc Δ_tgt',
      stepLetOptSim prof cfg pubEnv blkPub pv op k plan Δ_src =
        some (pubNext, kNext, planNext, pvNext, evsTgt, restSrc) ∧
      Δ_tgt = evsTgt ++ Δ_tgt' ∧
      SimSuffix prof cfg σCal pubNext blkPub kNext planNext pvNext benv restSrc Δ_tgt'
  | .load t a k =>
    ∃ pubNext kNext planNext pvNext evsTgt restSrc Δ_tgt',
      stepLoadOptSim prof cfg pubEnv blkPub pv t a k plan Δ_src =
        some (pubNext, kNext, planNext, pvNext, evsTgt, restSrc) ∧
      Δ_tgt = evsTgt ++ Δ_tgt' ∧
      SimSuffix prof cfg σCal pubNext blkPub kNext planNext pvNext benv restSrc Δ_tgt'
  | .store (t := t) _ a k =>
    ∃ addr rest Δ_tgt', Δ_src = .store t addr :: rest ∧ Δ_tgt = .store t addr :: Δ_tgt' ∧
      SimSuffix prof cfg σCal (markArgPublic pubEnv a) blkPub k plan.seqK
        (markArgPubVal pv a addr) benv rest Δ_tgt'
  | .call f bs _ k _ =>
    ∃ afterCall, Δ_src = .call f :: afterCall ∧
      ((∃ Δ_cal Δ_k Δ_tgt', splitAtMatchingRet 0 afterCall = some (Δ_cal, Δ_k) ∧
          Δ_tgt = .call f :: (σCal f Δ_cal ++ Δ_tgt') ∧
          SimSuffix prof cfg σCal (pushRepeatedBool bs false pubEnv) blkPub k plan.seqK
            (pushNonePubVals bs pv) benv Δ_k Δ_tgt') ∨
       (splitAtMatchingRet 0 afterCall = none ∧ Δ_tgt = .call f :: σCal f afterCall))
  | .callTable tbl bs _ _ k =>
    ∃ f idxVal afterCall, Δ_src = .callTable tbl.name idxVal :: .call f :: afterCall ∧
      ((∃ Δ_cal Δ_k Δ_tgt', splitAtMatchingRet 0 afterCall = some (Δ_cal, Δ_k) ∧
          Δ_tgt = .callTable tbl.name idxVal :: .call f :: (σCal f Δ_cal ++ Δ_tgt') ∧
          SimSuffix prof cfg σCal (pushRepeatedBool bs false pubEnv) blkPub k plan.seqK
            (pushNonePubVals bs pv) benv Δ_k Δ_tgt') ∨
       (splitAtMatchingRet 0 afterCall = none ∧
          Δ_tgt = .callTable tbl.name idxVal :: .call f :: σCal f afterCall))
  | .stackalloc _ _ ts body k =>
    SimSuffix prof cfg σCal (false :: pubEnv) [[]] body plan.branchT (none :: pv)
      (.done ts k plan.branchE pubEnv blkPub pv benv) Δ_src Δ_tgt
  | .jnz c t e =>
    ∃ b rest Δ_tgt', Δ_src = .branch b :: rest ∧ Δ_tgt = .branch b :: Δ_tgt' ∧
      SimSuffix prof cfg σCal (markArgPublic pubEnv c) blkPub (if b then t else e)
        (if b then plan.branchT else plan.branchE) (markArgPubVal pv c b) benv rest Δ_tgt'
  | .jump (ts := ts) j args =>
    ∃ body bPlan bMask pubEnvAmb blkPubGrp pvAmb benvGrp,
      resolveJumpLabel ts benv j =
        some (body, bPlan, bMask, pubEnvAmb, blkPubGrp, pvAmb, benvGrp) ∧
      SimSuffix prof cfg σCal (pushMask ts bMask pubEnvAmb) blkPubGrp body bPlan
        (pushJumpPubVals pv args bMask pvAmb) benvGrp Δ_src Δ_tgt
  | .ret _ => Δ_src = [.retFn] ∧ Δ_tgt = [.retFn]
  | .exit f _ => Δ_src = [.exitFn f] ∧ Δ_tgt = [.exitFn f]
  | .group (sig := sig) bodies k =>
    SimSuffix prof cfg σCal pubEnv (pushTypes (unpackGroupPlan sig plan).1 blkPub) k
      (unpackGroupPlan sig plan).2.2 pv
      (.cons ⟨sig, bodies, (unpackGroupPlan sig plan).2.1, (unpackGroupPlan sig plan).1,
        pubEnv, blkPub, pv⟩ benv) Δ_src Δ_tgt
  | .roAddr _ _ | .fnAddr _ _ | .callInd _ _ _ _ | .hlt => False
private theorem SimSuffix.to_step {prof : DoitProfile} {cfg : OptPublicCfg}
    {σCal : Sym → LeakTrace → LeakTrace} {rs : List Ty} {pubEnv blkPub}
    {tf : TFlat rs} {plan : PubPlan} {pv : PubValEnv} {benv : BlockSyntaxEnv rs}
    {Δ_src Δ_tgt : LeakTrace}
    (h : SimSuffix prof cfg σCal pubEnv blkPub tf plan pv benv Δ_src Δ_tgt) :
    SimSuffixStep prof cfg σCal pubEnv blkPub tf plan pv benv Δ_src Δ_tgt := by
  cases h with
  | let_ hs h' => exact ⟨_, _, _, _, _, _, _, hs, rfl, h'⟩
  | load hs h' => exact ⟨_, _, _, _, _, _, _, hs, rfl, h'⟩
  | store h' => exact ⟨_, _, _, rfl, rfl, h'⟩
  | callRet hsp h' => exact ⟨_, rfl, Or.inl ⟨_, _, _, hsp, rfl, h'⟩⟩
  | callExit hsp => exact ⟨_, rfl, Or.inr ⟨hsp, rfl⟩⟩
  | callTableRet hsp h' => exact ⟨_, _, _, rfl, Or.inl ⟨_, _, _, hsp, rfl, h'⟩⟩
  | callTableExit hsp => exact ⟨_, _, _, rfl, Or.inr ⟨hsp, rfl⟩⟩
  | stackalloc h' => exact h'
  | jnzTrue h' => exact ⟨true, _, _, rfl, rfl, h'⟩
  | jnzFalse h' => exact ⟨false, _, _, rfl, rfl, h'⟩
  | jump hr h' => exact ⟨_, _, _, _, _, _, _, hr, h'⟩
  | ret => exact ⟨rfl, rfl⟩
  | exit => exact ⟨rfl, rfl⟩
  | group h' => exact h'
theorem SimSuffix.unique {prof : DoitProfile} {cfg : OptPublicCfg}
    {σCal : Sym → LeakTrace → LeakTrace} {rs : List Ty} {pubEnv blkPub}
    {tf : TFlat rs} {plan : PubPlan} {pv : PubValEnv} {benv : BlockSyntaxEnv rs}
    {Δ_src Δ_tgt₁ Δ_tgt₂ : LeakTrace}
    (h₁ : SimSuffix prof cfg σCal pubEnv blkPub tf plan pv benv Δ_src Δ_tgt₁)
    (h₂ : SimSuffix prof cfg σCal pubEnv blkPub tf plan pv benv Δ_src Δ_tgt₂) :
    Δ_tgt₁ = Δ_tgt₂ := by
  induction h₁ generalizing Δ_tgt₂ with
  | let_ hs₁ _ ih | load hs₁ _ ih =>
    obtain ⟨_, _, _, _, _, _, _, hs₂, rfl, h₂⟩ := h₂.to_step
    cases hs₁.symm.trans hs₂; exact congrArg _ (ih h₂)
  | store _ ih | jnzTrue _ ih | jnzFalse _ ih =>
    obtain ⟨_, _, _, heq, rfl, h₂⟩ := h₂.to_step; cases heq; exact congrArg _ (ih h₂)
  | callRet hsp₁ _ ih =>
    obtain ⟨_, heq, ⟨_, _, _, hsp₂, rfl, h₂⟩ | ⟨hsp₂, _⟩⟩ := h₂.to_step
    · cases heq; cases hsp₁.symm.trans hsp₂; rw [ih h₂]
    · cases heq; rw [hsp₁] at hsp₂; nomatch hsp₂
  | callExit hsp₁ =>
    obtain ⟨_, heq, ⟨_, _, _, hsp₂, _, _⟩ | ⟨_, rfl⟩⟩ := h₂.to_step
    · cases heq; rw [hsp₁] at hsp₂; nomatch hsp₂
    · cases heq; rfl
  | callTableRet hsp₁ _ ih =>
    obtain ⟨_, _, _, heq, ⟨_, _, _, hsp₂, rfl, h₂⟩ | ⟨hsp₂, _⟩⟩ := h₂.to_step
    · cases heq; cases hsp₁.symm.trans hsp₂; rw [ih h₂]
    · cases heq; rw [hsp₁] at hsp₂; nomatch hsp₂
  | callTableExit hsp₁ =>
    obtain ⟨_, _, _, heq, ⟨_, _, _, hsp₂, _, _⟩ | ⟨_, rfl⟩⟩ := h₂.to_step
    · cases heq; rw [hsp₁] at hsp₂; nomatch hsp₂
    · cases heq; rfl
  | stackalloc _ ih | group _ ih => exact ih h₂.to_step
  | jump hr₁ _ ih =>
    obtain ⟨_, _, _, _, _, _, _, hr₂, h₂⟩ := h₂.to_step; cases hr₁.symm.trans hr₂; exact ih h₂
  | ret | exit => obtain ⟨_, rfl⟩ := h₂.to_step; rfl
private theorem stepDetZeroLeakLet_wpCt (prof : DoitProfile) (Γ : WpEnvG LeakTrace)
    {rs ts : List Ty} {Q₀ : PostG LeakTrace rs} {X₀ : XPostG LeakTrace} {pubEnv blkPub}
    {pv : PubValEnv} {vs : List ((u : Ty) × Val u)} (hm : EnvMatchesPub pubEnv pv vs)
    (op : Op K ts) {k : TFlat rs} {plan : PubPlan}
    (hchk : checkPubTFlat pubEnv blkPub (.let_ op k) plan = true)
    {args' : Tup (Arg Val) op.sig} (hda : denoteArgs vs op.args = some args')
    (hz : op.code.isZeroLeak prof = true)
    (hwp : ∀ P, op.code.wp (vals args') P → P (op.code.evalDet (vals args')))
    {ls₁ : List ((us : List Ty) × ContG LeakTrace us)} {m : Mem 64} {tr_src : LeakTrace}
    (hw : wpGen (ObsSem.ctDefault prof) Γ Q₀ X₀
      (denote Val (ContG LeakTrace) (.let_ op k) vs ls₁) m tr_src) :
    ∃ (pv' : PubValEnv) (bound : List ((u : Ty) × Val u)),
      stepPvZeroLeak prof pubEnv pv op = some pv' ∧
      (∀ rest, stepLetRecon prof pubEnv pv op rest = some (pv', bound, [], rest)) ∧
      checkPubTFlat (stepLetPub pubEnv op) blkPub k plan.seqK = true ∧
      EnvMatchesPub (stepLetPub pubEnv op) pv' (pushTup (op.code.evalDet (vals args')) vs) ∧
      wpGen (ObsSem.ctDefault prof) Γ Q₀ X₀
        (denote Val (ContG LeakTrace) k (pushTup (op.code.evalDet (vals args')) vs) ls₁) m tr_src :=
  by
  obtain ⟨pv', bound, hm', hstep⟩ :=
    stepLetRecon_sound prof hm op hda (op.code.evalDet (vals args')) (fun _ => rfl)
  have hrec : ∀ rest, stepLetRecon prof pubEnv pv op rest = some (pv', bound, [], rest) := by
    intro rest; have hs := hstep rest
    rwa [OpCode.leakEvents_eq_nil_of_isZeroLeak hz (vals args'), List.nil_append] at hs
  have hs0 : stepPvZeroLeak prof pubEnv pv op = some pv' := by
    dsimp only [stepPvZeroLeak]; rw [hrec []]
  have hchk' : checkPubTFlat (stepLetPub pubEnv op) blkPub k plan.seqK = true := hchk
  rw [denote_let_eq, hda] at hw; have hw' := hwp _ hw
  change wpGen (ObsSem.ctDefault prof) Γ Q₀ X₀
    (denote Val (ContG LeakTrace) k (pushTup (op.code.evalDet (vals args')) vs) ls₁)
    m (tr_src ++ op.code.leakEvents prof (vals args')) at hw'
  rw [OpCode.leakEvents_eq_nil_of_isZeroLeak hz (vals args'), List.append_nil] at hw'
  exact ⟨pv', bound, hs0, hrec, hchk', hm', hw'⟩
private theorem emitSelectBranch_join_wpCt (prof : DoitProfile) (Γ' : WpEnvG LeakTrace)
    {rs : List Ty} (Q : PostG LeakTrace rs) (X : XPostG LeakTrace)
    (t : Ty) (c : Arg K .bool) (a b : Arg K t) (k' : TFlat rs)
    (vs : List ((u : Ty) × Val u)) (ls₂ : List ((ts : List Ty) × ContG LeakTrace ts))
    {vc : Arg Val .bool} {va vb : Arg Val t}
    (hdc : denoteArg vs c = some vc) (hda : denoteArg vs a = some va)
    (hdb : denoteArg vs b = some vb) (m : Mem 64) (tr_tgt : LeakTrace)
    (hk : wpGen (ObsSem.ctDefault prof) Γ' Q X
      (denote Val (ContG LeakTrace) k' (⟨t, if vc.val then va.val else vb.val⟩ :: vs) ls₂)
      m (tr_tgt ++ [.branch vc.val])) :
    wpGen (ObsSem.ctDefault prof) Γ' Q X
      (denote Val (ContG LeakTrace)
        (.group (sig := [[t]]) (.cons (shiftLabelsTFlat 0 1 k') .nil)
          (.jnz c (.jump (ts := [t]) 0 (a, ())) (.jump (ts := [t]) 0 (b, ()))))
        vs ls₂) m tr_tgt := by
  rw [denote_group_eq]; dsimp only [wpGen]; intro (J₀, ()) ⟨hCl, _⟩
  have hsh : ∀ x : Val t,
      denote Val (ContG LeakTrace) (shiftLabelsTFlat 0 1 k') (⟨t, x⟩ :: vs) (⟨[t], J₀⟩ :: ls₂) =
      denote Val (ContG LeakTrace) k' (⟨t, x⟩ :: vs) ls₂ := fun x =>
    denote_shiftLabelsTFlat Val (ContG LeakTrace) k' (⟨t, x⟩ :: vs) [] [⟨[t], J₀⟩] ls₂
  have hj0 : lookupL (pushTup (as := [[t]]) (J₀, ()) ls₂) [t] 0 = some J₀ :=
    castListTy_self_eq [t] J₀
  rw [denote_jnz_eq, hdc, denote_jump_eq, denote_jump_eq, hj0]; dsimp only [denoteArgs]
  rw [hda, hdb]; refine ⟨fun hc1 => ?_, fun hc0 => ?_⟩
  · refine hCl (va.val, ()) m (tr_tgt ++ [.branch vc.val]) ?_
    dsimp only [pushTup]; rw [hsh va.val]; simpa [hc1] using hk
  · refine hCl (vb.val, ()) m (tr_tgt ++ [.branch vc.val]) ?_
    dsimp only [pushTup]; rw [hsh vb.val]; simpa [hc0] using hk
theorem emitSelectBranch_wpCt (prof : DoitProfile) (Γ' : WpEnvG LeakTrace)
    {rs : List Ty} (Q : PostG LeakTrace rs) (X : XPostG LeakTrace)
    (t : Ty) (c : Arg K .bool) (a b : Arg K t) (k' : TFlat rs)
    (vs : List ((u : Ty) × Val u)) (ls₂ : List ((ts : List Ty) × ContG LeakTrace ts))
    {vc : Arg Val .bool} {va vb : Arg Val t}
    (hdc : denoteArg vs c = some vc) (hda : denoteArg vs a = some va)
    (hdb : denoteArg vs b = some vb) (m : Mem 64) (tr_tgt : LeakTrace)
    (hk : wpGen (ObsSem.ctDefault prof) Γ' Q X
      (denote Val (ContG LeakTrace) k' (⟨t, if vc.val then va.val else vb.val⟩ :: vs) ls₂)
      m (tr_tgt ++ [.branch vc.val])) :
    wpGen (ObsSem.ctDefault prof) Γ' Q X
      (denote Val (ContG LeakTrace) (emitSelectBranch t c a b k') vs ls₂) m tr_tgt := by
  cases k' with
  | ret vsRet =>
    dsimp only [emitSelectBranch]
    cases sA : substVar0Args a vsRet with
    | none => exact emitSelectBranch_join_wpCt prof Γ' Q X t c a b _ vs ls₂ hdc hda hdb m tr_tgt hk
    | some vsA =>
      cases sB : substVar0Args b vsRet with
      | none =>
        exact emitSelectBranch_join_wpCt prof Γ' Q X t c a b _ vs ls₂ hdc hda hdb m tr_tgt hk
      | some vsB =>
        rw [denote_jnz_eq, hdc]; refine ⟨fun hc1 => ?_, fun hc0 => ?_⟩
        · simp only [hc1, ↓reduceIte] at hk; rw [denote_ret_eq] at hk ⊢
          cases hvr : denoteArgs (⟨t, va.val⟩ :: vs) vsRet with
          | none => rw [hvr] at hk; exact False.elim hk
          | some _ =>
            rw [hvr] at hk; obtain ⟨_, hdA, hvA⟩ := denoteArgs_substVar0Args hda sA hvr
            rw [hdA]; dsimp only [wpGen, ObsSem.ctDefault] at hk ⊢; rwa [hvA, hc1]
        · simp only [hc0, Bool.false_eq_true, ↓reduceIte] at hk; rw [denote_ret_eq] at hk ⊢
          cases hvr : denoteArgs (⟨t, vb.val⟩ :: vs) vsRet with
          | none => rw [hvr] at hk; exact False.elim hk
          | some _ =>
            rw [hvr] at hk; obtain ⟨_, hdB, hvB⟩ := denoteArgs_substVar0Args hdb sB hvr
            rw [hdB]; dsimp only [wpGen, ObsSem.ctDefault] at hk ⊢; rwa [hvB, hc0]
  | _ => exact emitSelectBranch_join_wpCt prof Γ' Q X t c a b _ vs ls₂ hdc hda hdb m tr_tgt hk
theorem pickPublicFirstBool?_spec {pubEnv : List Bool} {a b c1 c2 : Arg K .bool}
    (h : pickPublicFirstBool? pubEnv a b = some (c1, c2)) :
    isPublicArg pubEnv c1 = true ∧ ((c1 = a ∧ c2 = b) ∨ (c1 = b ∧ c2 = a)) := by
  dsimp only [pickPublicFirstBool?] at h
  by_cases ha : isPublicArg pubEnv a = true
  · simp only [ha, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩; exact ⟨ha, Or.inl ⟨rfl, rfl⟩⟩
  · simp only [Bool.eq_false_iff.mpr ha, Bool.false_eq_true, ↓reduceIte] at h
    by_cases hb : isPublicArg pubEnv b = true
    · simp only [hb, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩; exact ⟨hb, Or.inr ⟨rfl, rfl⟩⟩
    · simp only [Bool.eq_false_iff.mpr hb, Bool.false_eq_true, ↓reduceIte] at h; nomatch h
theorem emitShortcircuitPublic_wpCt (prof : DoitProfile) (Γ' : WpEnvG LeakTrace)
    {rs : List Ty} (Q : PostG LeakTrace rs) (X : XPostG LeakTrace)
    (isOr : Bool) (c1 c2 : Arg K .bool) (T F : TFlat rs)
    (vs : List ((u : Ty) × Val u)) (ls₂ : List ((ts : List Ty) × ContG LeakTrace ts))
    {v1 v2 : Arg Val .bool}
    (hc1 : denoteArg vs c1 = some v1) (hc2 : denoteArg vs c2 = some v2)
    (m : Mem 64) (tr_tgt : LeakTrace)
    (hT : (if isOr then (v1.val || v2.val) else (v1.val && v2.val)) = true →
      let evs := if isOr then (if v1.val then [.branch true] else [.branch false, .branch true])
                 else [.branch true, .branch true]
      wpGen (ObsSem.ctDefault prof) Γ' Q X
        (denote Val (ContG LeakTrace) T vs ls₂) m (tr_tgt ++ evs))
    (hF : (if isOr then (v1.val || v2.val) else (v1.val && v2.val)) = false →
      let evs := if isOr then [.branch false, .branch false]
                 else (if !v1.val then [.branch false] else [.branch true, .branch false])
      wpGen (ObsSem.ctDefault prof) Γ' Q X
        (denote Val (ContG LeakTrace) F vs ls₂) m (tr_tgt ++ evs)) :
    wpGen (ObsSem.ctDefault prof) Γ' Q X
      (denote Val (ContG LeakTrace) (emitShortcircuitPublic isOr c1 c2 T F) vs ls₂) m tr_tgt := by
  dsimp only [emitShortcircuitPublic]
  cases isOr <;> simp only [Bool.false_eq_true, ↓reduceIte] at hT hF ⊢
  · cases isSmallTerm F <;> simp only [Bool.false_eq_true, ↓reduceIte]
    · rw [denote_group_eq]; dsimp only [wpGen]; intro (jF, ()) ⟨hCl, _⟩
      have hFsh := denote_shiftLabelsTFlat Val (ContG LeakTrace) F vs [] [⟨[], jF⟩] ls₂
      have hTsh := denote_shiftLabelsTFlat Val (ContG LeakTrace) T vs [] [⟨[], jF⟩] ls₂
      have hj : lookupL (pushTup (as := [[]]) (jF, ()) ls₂) [] 0 = some jF :=
        castListTy_self_eq [] jF
      rw [denote_jnz_eq, hc1, denote_jnz_eq, hc2, denote_jump_eq, hj, denoteArgs_nil_eq]
      dsimp only [pushTup, List.length, List.nil_append, List.singleton_append] at hCl hFsh hTsh ⊢
      rw [hTsh]; rw [hFsh] at hCl
      refine ⟨fun hv1 => ⟨fun hv2 => ?_, fun hv2 => hCl () m _ ?_⟩, fun hv1 => hCl () m _ ?_⟩
      · simpa [hv1, hv2, List.append_assoc] using hT (by simp [hv1, hv2])
      · simpa [hv1, hv2, List.append_assoc] using hF (by simp [hv1, hv2])
      · simpa [hv1, List.append_assoc] using hF (by simp [hv1])
    · rw [denote_jnz_eq, hc1, denote_jnz_eq, hc2]
      refine ⟨fun hv1 => ⟨fun hv2 => ?_, fun hv2 => ?_⟩, fun hv1 => ?_⟩
      · simpa [hv1, hv2, List.append_assoc] using hT (by simp [hv1, hv2])
      · simpa [hv1, hv2, List.append_assoc] using hF (by simp [hv1, hv2])
      · simpa [hv1, List.append_assoc] using hF (by simp [hv1])
  · cases isSmallTerm T <;> simp only [Bool.false_eq_true, ↓reduceIte]
    · rw [denote_group_eq]; dsimp only [wpGen]; intro (jT, ()) ⟨hCl, _⟩
      have hTsh := denote_shiftLabelsTFlat Val (ContG LeakTrace) T vs [] [⟨[], jT⟩] ls₂
      have hFsh := denote_shiftLabelsTFlat Val (ContG LeakTrace) F vs [] [⟨[], jT⟩] ls₂
      have hj : lookupL (pushTup (as := [[]]) (jT, ()) ls₂) [] 0 = some jT :=
        castListTy_self_eq [] jT
      rw [denote_jnz_eq, hc1, denote_jnz_eq, hc2, denote_jump_eq, hj, denoteArgs_nil_eq]
      dsimp only [pushTup, List.length, List.nil_append, List.singleton_append] at hCl hTsh hFsh ⊢
      rw [hFsh]; rw [hTsh] at hCl
      refine ⟨fun hv1 => hCl () m _ ?_, fun hv1 => ⟨fun hv2 => hCl () m _ ?_, fun hv2 => ?_⟩⟩
      · simpa [hv1, List.append_assoc] using hT (by simp [hv1])
      · simpa [hv1, hv2, List.append_assoc] using hT (by simp [hv1, hv2])
      · simpa [hv1, hv2, List.append_assoc] using hF (by simp [hv1, hv2])
    · rw [denote_jnz_eq, hc1, denote_jnz_eq, hc2]
      refine ⟨fun hv1 => ?_, fun hv1 => ⟨fun hv2 => ?_, fun hv2 => ?_⟩⟩
      · simpa [hv1, List.append_assoc] using hT (by simp [hv1])
      · simpa [hv1, hv2, List.append_assoc] using hT (by simp [hv1, hv2])
      · simpa [hv1, hv2, List.append_assoc] using hF (by simp [hv1, hv2])
private theorem scanStep_effIdx_loadVal {mem : Mem 64} {t : Ty} {vBase vIdx : BitVec 64}
    {j : Nat} (hj : j < 65536) {accCur vj : Val t}
    (hacc : loadVal mem t (vBase + BitVec.ofNat 64 (effScanIdx vIdx j * t.bytes)) = some accCur)
    (hvj : loadVal mem t (vBase + BitVec.ofNat 64 (j * t.bytes)) = some vj) :
    loadVal mem t (vBase + BitVec.ofNat 64 (effScanIdx vIdx (j + 1) * t.bytes)) =
      some (if decide (vIdx = BitVec.ofNat 64 j) then vj else accCur) := by
  have hj_toNat : (BitVec.ofNat 64 j).toNat = j := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans hj (by decide))]
  by_cases heq : vIdx.toNat = j
  · have hbv : vIdx = BitVec.ofNat 64 j := BitVec.eq_of_toNat_eq (heq.trans hj_toNat.symm)
    have heff : effScanIdx vIdx (j + 1) = j := by dsimp only [effScanIdx]; simp [heq]
    rw [heff, hvj]; simp [hbv]
  · have hbv : vIdx ≠ BitVec.ofNat 64 j := fun h => heq (congrArg BitVec.toNat h |>.trans hj_toNat)
    have heff : effScanIdx vIdx (j + 1) = effScanIdx vIdx j := by
      dsimp only [effScanIdx]
      by_cases hlt : vIdx.toNat < j
      · have hlt1 : vIdx.toNat < j + 1 := Nat.lt_succ_of_lt hlt
        simp [hlt, hlt1]
      · have hnlt1 : ¬ (vIdx.toNat < j + 1) := fun h =>
          heq (Nat.le_antisymm (Nat.le_of_lt_succ h) (Nat.le_of_not_lt hlt))
        simp [hlt, hnlt1]
    rw [heff, hacc]; simp [hbv]
private theorem nodeCountTFlat_pos {rs : List Ty} (tf : TFlat rs) : 1 ≤ nodeCountTFlat tf := by
  cases tf <;> exact Nat.succ_le_succ (Nat.zero_le _)
private theorem walkSel_congr (cfg : OptPublicCfg) (pubEnv : List Bool) {rs ts : List Ty}
    (op : Op K ts) {k₁ k₂ : TFlat rs} (hK : k₁ = k₂) :
    (if cfg.selectToBranch then
      match matchSelectCode op.code op.args with
      | some ⟨t, c, a, b, _⟩ =>
        if isPublicArg pubEnv c then emitSelectBranch t c a b k₁ else .let_ op k₁
      | none => .let_ op k₁
    else .let_ op k₁) =
    (if cfg.selectToBranch then
      match matchSelectCode op.code op.args with
      | some ⟨t, c, a, b, _⟩ =>
        if isPublicArg pubEnv c then emitSelectBranch t c a b k₂ else .let_ op k₂
      | none => .let_ op k₂
    else .let_ op k₂) := by rw [hK]
private theorem tflat_jnz_or {rs : List Ty} (k : TFlat rs) :
    (∃ c T F, k = .jnz c T F) ∨ (∀ c T F, k ≠ .jnz c T F) := by
  cases k <;> first | exact Or.inl ⟨_, _, _, rfl⟩ | exact Or.inr fun _ _ _ h => nomatch h
private theorem none_ne_some {α : Type} {a : α} {P : Prop}
    (h : (none : Option α) = some a) : P := by
  cases h
private theorem matchOneScanStep?_spec {rs : List Ty} {prof : DoitProfile} {t : Ty}
    {base idx : Arg K i64} {j m : Nat} {pubCur : List Bool} {tf : TFlat rs} {planCur : PubPlan}
    {res : List Bool × PubPlan × (PubValEnv → LeakTrace → Option (PubValEnv × LeakTrace)) ×
      { sub : TFlat rs // nodeCountTFlat sub < nodeCountTFlat tf }}
    (hms : matchOneScanStep? prof t base idx j m pubCur tf planCur = some res) :
    ∃ (kNext : TFlat rs) (hlt : nodeCountTFlat kNext < nodeCountTFlat tf),
      let opA : Op K [i64] :=
        ⟨.add i64, (shiftArgAbove 0 m base, .imm (BitVec.ofNat 64 (j * t.bytes)), ())⟩
      let opC : Op K [.bool] :=
        ⟨.cmp .eq i64 .bool rfl, (shiftArgAbove 0 (m + 2) idx, .imm (BitVec.ofNat 64 j), ())⟩
      let opSl : Op K [t] := ⟨.select t, (.var 0, .var 1, .var 3, ())⟩
      let pub1 := stepLetPub pubCur opA
      let pub2 := false :: markArgPublic pub1 (.var 0 : Arg K i64)
      let pub3 := stepLetPub pub2 opC
      let pub4 := stepLetPub pub3 opSl
      let stepFn : PubValEnv → LeakTrace → Option (PubValEnv × LeakTrace) := fun pvCur trCur =>
        match stepLetRecon prof pubCur pvCur opA trCur with
        | some (pv1, _, _, .load tEv addrEv :: tr2) =>
          if tEv == t then
            let pv2 := none :: markArgPubVal pv1 (.var 0 : Arg K i64) addrEv
            match stepLetRecon prof pub2 pv2 opC tr2 with
            | some (pv3, _, _, tr3) =>
              match stepLetRecon prof pub3 pv3 opSl tr3 with
              | some (pv4, _, _, tr4) => some (pv4, tr4)
              | none => none
            | none => none
          else none
        | _ => none
      j < 65536 ∧
      tf = .let_ opA (.load t (.var 0) (.let_ opC (.let_ opSl kNext))) ∧
      res = (pub4, planCur.seqK.seqK.seqK.seqK, stepFn, ⟨kNext, hlt⟩) := by
  dsimp only [matchOneScanStep?] at hms
  by_cases hj : j < 65536
  · have hcond : ((!decide (j < 65536)) = true) = False :=
      eq_false (by rw [decide_eq_true hj]; decide)
    rw [ite_eq_right_of_eq_false _ _ hcond] at hms
    obtain ⟨_, opAddr, kA, htf⟩ : ∃ (ts : List Ty) (op : Op K ts) (k : TFlat rs),
        tf = .let_ op k := by
      cases tf <;> first | exact ⟨_, _, _, rfl⟩ | exact none_ne_some hms
    subst htf; dsimp only at hms
    cases hma : matchAddI64ImmCode opAddr.code opAddr.args with
    | none => rw [hma] at hms; exact none_ne_some hms
    | some pa =>
      rcases pa with ⟨bArg, offImm, ⟨hts1, hop1⟩⟩; rw [hma] at hms; dsimp only at hms
      cases hg1 : (argEq bArg (shiftArgAbove 0 m base) &&
          (offImm == BitVec.ofNat 64 (j * t.bytes))) with
      | false => rw [hg1] at hms; exact none_ne_some hms
      | true =>
        rw [hg1] at hms; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hms
        have ⟨hba, hoff⟩ := Bool.and_eq_true _ _ |>.mp hg1
        have hbEq := argEq_eq hba; have hoffEq := eq_of_beq hoff
        subst hbEq hoffEq hts1; change opAddr = _ at hop1; subst hop1
        obtain ⟨tLoad, aLoad, kB, hkA⟩ : ∃ tL aL kB, kA = .load tL aL kB := by
          cases kA <;> first | exact ⟨_, _, _, rfl⟩ | exact none_ne_some hms
        subst hkA; dsimp only at hms
        cases htd : tyDecEq tLoad t with
        | isFalse _ => rw [htd] at hms; exact none_ne_some hms
        | isTrue _ =>
          subst tLoad; rw [htd] at hms; dsimp only at hms
          cases ha0 : argEq aLoad (.var 0) with
          | false => rw [ha0] at hms; exact none_ne_some hms
          | true =>
            rw [ha0] at hms; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hms
            have haEq := argEq_eq ha0; subst haEq
            obtain ⟨_, opCmp, kC, hkB⟩ : ∃ (ts : List Ty) (op : Op K ts) (k : TFlat rs),
                kB = .let_ op k := by
              cases kB <;> first | exact ⟨_, _, _, rfl⟩ | exact none_ne_some hms
            subst hkB; dsimp only at hms
            cases hmc : matchCmpEqI64ImmCode (BitVec.ofNat 64 j) opCmp.code opCmp.args with
            | none => rw [hmc] at hms; exact none_ne_some hms
            | some pc =>
              rcases pc with ⟨idxArg, ⟨hts3, hop3⟩⟩; rw [hmc] at hms; dsimp only at hms
              cases hg2 : argEq idxArg (shiftArgAbove 0 (m + 2) idx) with
              | false => rw [hg2] at hms; exact none_ne_some hms
              | true =>
                rw [hg2] at hms; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hms
                have hiEq := argEq_eq hg2; subst hiEq hts3
                change opCmp = _ at hop3; subst hop3
                obtain ⟨_, opSel, kNext, hkC⟩ : ∃ (ts : List Ty) (op : Op K ts) (k : TFlat rs),
                    kC = .let_ op k := by
                  cases kC <;> first | exact ⟨_, _, _, rfl⟩ | exact none_ne_some hms
                subst hkC; dsimp only at hms
                cases hmsel : matchScanSelectCode t opSel.code opSel.args with
                | none => rw [hmsel] at hms; exact none_ne_some hms
                | some plsel =>
                  rcases plsel with ⟨hts4, hop4⟩; rw [hmsel] at hms; dsimp only at hms
                  subst hts4; change opSel = _ at hop4; subst hop4
                  exact ⟨kNext, _, hj, rfl, (Option.some.inj hms).symm⟩
  · simp only [decide_eq_false hj, Bool.not_false, ↓reduceIte] at hms; exact none_ne_some hms
private theorem matchOneScanStep?_wpCt (prof : DoitProfile) (Γ : WpEnvG LeakTrace)
    {rs : List Ty} {Q₀ : PostG LeakTrace rs} {X₀ : XPostG LeakTrace}
    {t : Ty} {base idx : Arg K i64} {j m : Nat} {pubCur blkPub}
    {tf : TFlat rs} {planCur : PubPlan}
    {res : List Bool × PubPlan × (PubValEnv → LeakTrace → Option (PubValEnv × LeakTrace)) ×
      { sub : TFlat rs // nodeCountTFlat sub < nodeCountTFlat tf }}
    (hms : matchOneScanStep? prof t base idx j m pubCur tf planCur = some res)
    (hchk : checkPubTFlat pubCur blkPub tf planCur = true)
    {vs midCur : List ((u : Ty) × Val u)} {accCur : Val t}
    (hmidLen : (⟨t, accCur⟩ :: midCur).length = m)
    {vBase : Arg Val i64} (hdb : denoteArg vs base = some vBase)
    {pvCur : PubValEnv} (hm : EnvMatchesPub pubCur pvCur (⟨t, accCur⟩ :: (midCur ++ vs)))
    {ls₁ : List ((us : List Ty) × ContG LeakTrace us)} {mem : Mem 64} {tr_src : LeakTrace}
    (hacc : ∀ vIdx : Arg Val i64, denoteArg vs idx = some vIdx →
      loadVal mem t (vBase.val + BitVec.ofNat 64 (effScanIdx vIdx.val j * t.bytes)) = some accCur)
    (hw : wpGen (ObsSem.ctDefault prof) Γ Q₀ X₀
      (denote Val (ContG LeakTrace) tf (⟨t, accCur⟩ :: (midCur ++ vs)) ls₁) mem tr_src) :
    ∃ (vIdx : Arg Val i64) (accNext : Val t) (midNext : List ((u : Ty) × Val u))
      (pvNext : PubValEnv) (evLoad : LeakEvent),
      denoteArg vs idx = some vIdx ∧ j < 65536 ∧
      (⟨t, accNext⟩ :: midNext).length = m + 4 ∧
      checkPubTFlat res.1 blkPub res.2.2.2.1 res.2.1 = true ∧
      EnvMatchesPub res.1 pvNext (⟨t, accNext⟩ :: (midNext ++ vs)) ∧
      (∀ rest, res.2.2.1 pvCur (evLoad :: rest) = some (pvNext, rest)) ∧
      loadVal mem t (vBase.val + BitVec.ofNat 64 (effScanIdx vIdx.val (j + 1) * t.bytes)) =
        some accNext ∧
      wpGen (ObsSem.ctDefault prof) Γ Q₀ X₀
        (denote Val (ContG LeakTrace) res.2.2.2.1 (⟨t, accNext⟩ :: (midNext ++ vs)) ls₁)
        mem (tr_src ++ [evLoad]) := by
  obtain ⟨kNext, hlt, hj, htf, hres⟩ := matchOneScanStep?_spec hms
  subst hres; subst htf
  let vs0 := ⟨t, accCur⟩ :: (midCur ++ vs)
  let offJ := BitVec.ofNat 64 (j * t.bytes)
  let opA : Op K [i64] := ⟨.add i64, (shiftArgAbove 0 m base, .imm offJ, ())⟩
  have hdb_sh : denoteArg vs0 (shiftArgAbove 0 m base) = some vBase := by
    have hsh := denoteArg_shiftArgAbove [] (⟨t, accCur⟩ :: midCur) vs base
    rw [hmidLen] at hsh; simpa [vs0] using hsh.trans hdb
  have hdaA : denoteArgs vs0 opA.args = some (vBase, .imm offJ, ()) := by
    dsimp only [opA, denoteArgs]; rw [hdb_sh]; rfl
  obtain ⟨pv1, _, _, hs1, hchk1, hm1, hw1⟩ :=
    stepDetZeroLeakLet_wpCt prof Γ hm opA hchk hdaA rfl (fun _ h => h) hw
  let addrJ := vBase.val + offJ
  let vs1 := ⟨i64, addrJ⟩ :: vs0
  change wpGen (ObsSem.ctDefault prof) Γ Q₀ X₀
    (denote Val (ContG LeakTrace) (.load t (.var 0) _) vs1 ls₁) mem tr_src at hw1
  rw [denote_load_eq] at hw1
  have hdLoad : denoteArg vs1 (.var 0 : Arg K i64) = some (.var addrJ) := by
    dsimp only [vs1, denoteArg, lookupV, listGet?, castTy]; simp only [↓reduceDIte]
  rw [hdLoad] at hw1; rcases hw1 with ⟨vj, hvj, hwLoad⟩
  let vs2 := ⟨t, vj⟩ :: vs1
  let pv2 := none :: markArgPubVal pv1 (.var 0 : Arg K i64) addrJ
  have hm2 : EnvMatchesPub _ pv2 vs2 := .consFalse (hm1.markArg hdLoad)
  change wpGen (ObsSem.ctDefault prof) Γ Q₀ X₀ (denote Val (ContG LeakTrace) _ vs2 ls₁)
    mem (tr_src ++ [.load t addrJ]) at hwLoad
  have hdi_sh : denoteArg vs2 (shiftArgAbove 0 (m + 2) idx) = denoteArg vs idx := by
    have hsh := denoteArg_shiftArgAbove [] (⟨t, vj⟩ :: ⟨i64, addrJ⟩ :: ⟨t, accCur⟩ :: midCur) vs idx
    have hlen2 : (⟨t, vj⟩ :: ⟨i64, addrJ⟩ :: ⟨t, accCur⟩ :: midCur).length = m + 2 :=
      congrArg (· + 2) hmidLen
    rw [hlen2] at hsh; simpa [vs2, vs1, vs0] using hsh
  let opC : Op K [.bool] :=
    ⟨.cmp .eq i64 .bool rfl, (shiftArgAbove 0 (m + 2) idx, .imm (BitVec.ofNat 64 j), ())⟩
  cases hdi : denoteArg vs idx with
  | none =>
    rw [denote_let_eq] at hwLoad
    have hdaNone : denoteArgs vs2 opC.args = none := by
      dsimp only [opC, denoteArgs]; rw [hdi_sh, hdi]
    rw [hdaNone] at hwLoad; exact False.elim hwLoad
  | some vIdx =>
    have hdaC : denoteArgs vs2 opC.args = some (vIdx, .imm (BitVec.ofNat 64 j), ()) := by
      dsimp only [opC, denoteArgs]; rw [hdi_sh, hdi]; rfl
    obtain ⟨pv3, _, _, hs3, hchk3, hm3, hw3⟩ :=
      stepDetZeroLeakLet_wpCt prof Γ hm2 opC hchk1 hdaC rfl (fun _ h => h) hwLoad
    let eqVal := decide (vIdx.val = BitVec.ofNat 64 j)
    let vs3 := ⟨.bool, eqVal⟩ :: vs2
    let opSl : Op K [t] := ⟨.select t, (.var 0, .var 1, .var 3, ())⟩
    have hdaSl : denoteArgs vs3 opSl.args = some (.var eqVal, .var vj, .var accCur, ()) := by
      dsimp only [opSl, vs3, vs2, vs1, vs0, denoteArgs, denoteArg, lookupV, listGet?]
      rw [castTy_self_pub t vj, castTy_self_pub t accCur]; rfl
    obtain ⟨pv4, _, _, hs4, hchk4, hm4, hw4⟩ :=
      stepDetZeroLeakLet_wpCt prof Γ hm3 opSl hchk3 hdaSl rfl (fun _ h => h) hw3
    let accNext := if eqVal then vj else accCur
    refine ⟨vIdx, accNext, ⟨.bool, eqVal⟩ :: ⟨t, vj⟩ :: ⟨i64, addrJ⟩ :: ⟨t, accCur⟩ :: midCur,
      pv4, .load t addrJ, rfl, hj, congrArg (· + 4) hmidLen, hchk4, hm4, fun rest => ?_,
      scanStep_effIdx_loadVal hj (hacc vIdx hdi) hvj, hw4⟩
    dsimp only; rw [hs1 (.load t addrJ :: rest)]
    simp only [beq_self_eq_true, ↓reduceIte]
    rw [hs3 rest]; dsimp only; rw [hs4 rest]
private theorem peelMoreScanSteps_go_eq {rs : List Ty} (prof : DoitProfile) (t : Ty)
    (base idx : Arg K i64) :
    ∀ (f₁ f₂ : Nat) (j m : Nat) (pubCur : List Bool) (tf : TFlat rs) (planCur : PubPlan),
      nodeCountTFlat tf ≤ f₁ → nodeCountTFlat tf ≤ f₂ →
      peelMoreScanSteps.go prof t base idx f₁ j m pubCur tf planCur =
      peelMoreScanSteps.go prof t base idx f₂ j m pubCur tf planCur := by
  intro f₁; induction f₁ with
  | zero =>
    intro _ _ _ _ tf _ h1 _
    exact False.elim (Nat.not_lt_zero _ (Nat.lt_of_lt_of_le (nodeCountTFlat_pos tf) h1))
  | succ f₁ ih =>
    intro f₂; cases f₂ with
    | zero =>
      intro _ _ _ tf _ _ h2
      exact False.elim (Nat.not_lt_zero _ (Nat.lt_of_lt_of_le (nodeCountTFlat_pos tf) h2))
    | succ f₂ =>
      intro j m pubCur tf planCur h1 h2; dsimp only [peelMoreScanSteps.go]
      cases hms : matchOneScanStep? prof t base idx j m pubCur tf planCur with
      | none => rfl
      | some stepRes =>
        rcases stepRes with ⟨pubNext, planNext, step1, ⟨kNext, hlt⟩⟩; dsimp only
        rw [ih f₂ (j + 1) (m + 4) pubNext kNext planNext
          (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le hlt h1))
          (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le hlt h2))]
private theorem peelMoreScanSteps_step {rs : List Ty} (prof : DoitProfile) (t : Ty)
    (base idx : Arg K i64) (j m : Nat) (pubCur : List Bool) (tf : TFlat rs) (planCur : PubPlan) :
    peelMoreScanSteps prof t base idx j m pubCur tf planCur =
      match matchOneScanStep? prof t base idx j m pubCur tf planCur with
      | none => (j, pubCur, planCur, (fun pv tr => some (pv, tr)), ⟨tf, Nat.le_refl _⟩)
      | some (pubNext, planNext, step1, ⟨kNext, hlt⟩) =>
        let r := peelMoreScanSteps prof t base idx (j + 1) (m + 4) pubNext kNext planNext
        (r.1, r.2.1, r.2.2.1,
          (fun pv tr => (step1 pv tr).bind fun (pvMid, trMid) => r.2.2.2.1 pvMid trMid),
          ⟨r.2.2.2.2.1, Nat.le_trans r.2.2.2.2.2 (Nat.le_of_lt hlt)⟩) := by
  dsimp only [peelMoreScanSteps]
  rw [peelMoreScanSteps_go_eq prof t base idx (nodeCountTFlat tf) (nodeCountTFlat tf + 1)
    j m pubCur tf planCur (Nat.le_refl _) (Nat.le_succ _)]
  dsimp only [peelMoreScanSteps.go]
  cases hms : matchOneScanStep? prof t base idx j m pubCur tf planCur with
  | none => rfl
  | some stepRes =>
    rcases stepRes with ⟨pubNext, planNext, step1, ⟨kNext, hlt⟩⟩; dsimp only
    rw [peelMoreScanSteps_go_eq prof t base idx (nodeCountTFlat tf) (nodeCountTFlat kNext)
      (j + 1) (m + 4) pubNext kNext planNext (Nat.le_of_lt hlt) (Nat.le_refl _)]
private theorem peelMoreScanSteps_wpCt (prof : DoitProfile) (Γ : WpEnvG LeakTrace)
    {rs : List Ty} {Q₀ : PostG LeakTrace rs} {X₀ : XPostG LeakTrace}
    {t : Ty} {base idx : Arg K i64} {blkPub : List (List Bool)}
    {vs : List ((u : Ty) × Val u)} {vBase vIdx : Arg Val i64}
    (hdb : denoteArg vs base = some vBase) (hdi : denoteArg vs idx = some vIdx)
    {ls₁ : List ((us : List Ty) × ContG LeakTrace us)} {mem : Mem 64} :
    ∀ (fuel : Nat) {j m : Nat} {pubCur : List Bool} {tf : TFlat rs} {planCur : PubPlan},
      nodeCountTFlat tf ≤ fuel → j ≤ 65536 → checkPubTFlat pubCur blkPub tf planCur = true →
      ∀ {midCur : List ((u : Ty) × Val u)} {accCur : Val t}
        {pvCur : PubValEnv} {tr_src : LeakTrace},
        (⟨t, accCur⟩ :: midCur).length = m →
        EnvMatchesPub pubCur pvCur (⟨t, accCur⟩ :: (midCur ++ vs)) →
        loadVal mem t (vBase.val + BitVec.ofNat 64 (effScanIdx vIdx.val j * t.bytes)) =
          some accCur →
        wpGen (ObsSem.ctDefault prof) Γ Q₀ X₀
          (denote Val (ContG LeakTrace) tf (⟨t, accCur⟩ :: (midCur ++ vs)) ls₁) mem tr_src →
        let res := peelMoreScanSteps prof t base idx j m pubCur tf planCur
        ∃ (accEnd : Val t) (midEnd : List ((u : Ty) × Val u))
          (pvEnd : PubValEnv) (evsScan : LeakTrace),
          j ≤ res.1 ∧ res.1 ≤ 65536 ∧ midEnd.length = midCur.length + 4 * (res.1 - j) ∧
          checkPubTFlat res.2.1 blkPub res.2.2.2.2.1 res.2.2.1 = true ∧
          EnvMatchesPub res.2.1 pvEnd (⟨t, accEnd⟩ :: (midEnd ++ vs)) ∧
          (∀ rest, res.2.2.2.1 pvCur (evsScan ++ rest) = some (pvEnd, rest)) ∧
          loadVal mem t (vBase.val + BitVec.ofNat 64 (effScanIdx vIdx.val res.1 * t.bytes)) =
            some accEnd ∧
          wpGen (ObsSem.ctDefault prof) Γ Q₀ X₀
            (denote Val (ContG LeakTrace) res.2.2.2.2.1 (⟨t, accEnd⟩ :: (midEnd ++ vs)) ls₁)
            mem (tr_src ++ evsScan) := by
  intro fuel; induction fuel with
  | zero =>
    intro _ _ _ tf _ hfuel
    exact False.elim (Nat.not_lt_zero _ (Nat.lt_of_lt_of_le (nodeCountTFlat_pos tf) hfuel))
  | succ fuel ih =>
    intro j m pubCur tf planCur hfuel hj_le hchk midCur accCur pvCur tr_src hmidLen hm hacc hw res
    dsimp only [res]; rw [peelMoreScanSteps_step]
    cases hms : matchOneScanStep? prof t base idx j m pubCur tf planCur with
    | none =>
      dsimp only
      exact ⟨accCur, midCur, pvCur, [], Nat.le_refl _, hj_le,
        by rw [Nat.sub_self, Nat.mul_zero, Nat.add_zero], hchk, hm,
        fun _ => rfl, hacc, by simpa only [List.append_nil] using hw⟩
    | some stepRes =>
      rcases stepRes with ⟨pubNext, planNext, step1, ⟨kNext, hlt⟩⟩; dsimp only
      obtain ⟨vIdx', accNext, midNext, pvNext, ev1, hdi', hj_lt, hlenNext,
          hchkNext, hmNext, hstep1, haccNext, hwNext⟩ :=
        matchOneScanStep?_wpCt prof Γ hms hchk hmidLen hdb hm
          (fun _ hdi0 => Option.some.inj (hdi.symm.trans hdi0) ▸ hacc) hw
      cases Option.some.inj (hdi.symm.trans hdi')
      dsimp only at hchkNext hmNext hstep1 hwNext
      rcases hpeel : peelMoreScanSteps prof t base idx (j + 1) (m + 4) pubNext kNext planNext
        with ⟨nFinal, pubFinal, planFinal, stepRest, ⟨kFinal, hle⟩⟩
      have hih := ih (j := j + 1) (m := m + 4) (pubCur := pubNext) (tf := kNext)
        (planCur := planNext) (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le hlt hfuel))
        (Nat.succ_le_of_lt hj_lt) hchkNext hlenNext hmNext haccNext hwNext
      dsimp only at hih; rw [hpeel] at hih
      obtain ⟨accEnd, midEnd, pvEnd, evsRest, hj1_le, hn_le, hmidEnd,
          hchkEnd, hmEnd, hstepRest, haccEnd, hwEnd⟩ := hih
      dsimp only at hj1_le hn_le hmidEnd hchkEnd hmEnd hstepRest haccEnd hwEnd ⊢
      have hmidLen' : midNext.length = midCur.length + 4 := by
        dsimp only [List.length] at hmidLen hlenNext
        exact Nat.succ.inj (hlenNext.trans (congrArg (· + 4) hmidLen.symm))
      have hsubEq : nFinal - j = (nFinal - (j + 1)) + 1 := by
        have h1 : nFinal - (j + 1) + 1 = nFinal - j := by
          rw [Nat.sub_add_eq, Nat.sub_add_cancel (Nat.le_sub_of_add_le (Nat.add_comm 1 j ▸ hj1_le))]
        exact h1.symm
      refine ⟨accEnd, midEnd, pvEnd, ev1 :: evsRest, Nat.le_of_succ_le hj1_le, hn_le,
        by rw [hmidEnd, hmidLen', hsubEq, Nat.mul_add, Nat.mul_one, Nat.add_assoc,
               Nat.add_comm 4 (4 * _)],
        hchkEnd, hmEnd, fun rest => ?_, haccEnd,
        by simpa only [List.append_assoc, List.singleton_append] using hwEnd⟩
      dsimp only [List.cons_append, Option.bind]; rw [hstep1 (evsRest ++ rest)]
      exact hstepRest rest
theorem matchCtScanRoot?_wpCt (prof : DoitProfile) (Γ : WpEnvG LeakTrace)
    {rs : List Ty} {Q₀ : PostG LeakTrace rs} {X₀ : XPostG LeakTrace}
    {pubEnv blkPub} {t : Ty} {base : Arg K i64} {k₁ : TFlat rs} {plan : PubPlan}
    {idx : Arg K i64} {numEntries : Nat} {pubFinal : List Bool} {planFinal : PubPlan}
    {fullStep : PubValEnv → LeakTrace → Option (BitVec 64 × PubValEnv × LeakTrace)}
    {kSub : { sub : TFlat rs // nodeCountTFlat sub < nodeCountTFlat k₁ }}
    (hmR : matchCtScanRoot? prof pubEnv t base k₁ plan =
      some (idx, numEntries, pubFinal, planFinal, fullStep, kSub))
    (hchk : checkPubTFlat pubEnv blkPub (.load t base k₁) plan = true)
    {vs : List ((u : Ty) × Val u)} {pv : PubValEnv} (hm : EnvMatchesPub pubEnv pv vs)
    {ls₁ : List ((us : List Ty) × ContG LeakTrace us)} {mem : Mem 64} {tr_src : LeakTrace}
    (hw : wpGen (ObsSem.ctDefault prof) Γ Q₀ X₀
      (denote Val (ContG LeakTrace) (.load t base k₁) vs ls₁) mem tr_src) :
    ∃ (vBase vIdx : Arg Val i64) (accEnd : Val t) (midEnd : List ((u : Ty) × Val u))
      (pvEnd : PubValEnv) (evsAll : LeakTrace),
      denoteArg vs base = some vBase ∧ denoteArg vs idx = some vIdx ∧
      evalPubArg pv idx = some vIdx.val ∧ 2 ≤ numEntries ∧ numEntries ≤ 65536 ∧
      midEnd.length = 4 * (numEntries - 1) ∧
      checkPubTFlat pubFinal blkPub kSub.1 planFinal = true ∧
      EnvMatchesPub pubFinal pvEnd (⟨t, accEnd⟩ :: (midEnd ++ vs)) ∧
      (∀ rest, fullStep pv (evsAll ++ rest) = some (vBase.val, pvEnd, rest)) ∧
      loadVal mem t (vBase.val + BitVec.ofNat 64 (effScanIdx vIdx.val numEntries * t.bytes)) =
        some accEnd ∧
      wpGen (ObsSem.ctDefault prof) Γ Q₀ X₀
        (denote Val (ContG LeakTrace) kSub.1 (⟨t, accEnd⟩ :: (midEnd ++ vs)) ls₁)
        mem (tr_src ++ evsAll) := by
  dsimp only [matchCtScanRoot?] at hmR
  cases hex : extractFirstScanIdx? k₁ with
  | none => rw [hex] at hmR; nomatch hmR
  | some idx0 =>
    rw [hex] at hmR
    by_cases hpub : isPublicArg pubEnv idx0 = true
    · simp only [hpub, ↓reduceIte] at hmR
      let pub0 := false :: markArgPublic pubEnv base
      cases hms1 : matchOneScanStep? prof t base idx0 1 1 pub0 k₁ plan.seqK with
      | none => simp only [pub0, hms1] at hmR; nomatch hmR
      | some s1 =>
        rcases s1 with ⟨pub1, plan1, step1, ⟨kAfter1, hlt1⟩⟩
        simp only [pub0, hms1] at hmR
        rcases hpeel : peelMoreScanSteps prof t base idx0 2 5 pub1 kAfter1 plan1
          with ⟨nF, pubF, planF, stepRest, ⟨kFinal, hle⟩⟩
        rw [hpeel] at hmR; dsimp only at hmR; cases hmR
        rw [denote_load_eq] at hw
        cases hdb : denoteArg vs base with
        | none => rw [hdb] at hw; exact False.elim hw
        | some vBase =>
          rw [hdb] at hw; rcases hw with ⟨v0, hv0, hw0⟩
          have hm0 : EnvMatchesPub pub0 (none :: markArgPubVal pv base vBase.val)
              (⟨t, v0⟩ :: ([] ++ vs)) := .consFalse (hm.markArg hdb)
          have hchk0 : checkPubTFlat pub0 blkPub k₁ plan.seqK = true := hchk
          change wpGen (ObsSem.ctDefault prof) Γ Q₀ X₀
            (denote Val (ContG LeakTrace) k₁ (⟨t, v0⟩ :: ([] ++ vs)) ls₁)
            mem (tr_src ++ [.load t vBase.val]) at hw0
          have hacc0 : ∀ vIdx : Arg Val i64, denoteArg vs idx = some vIdx →
              loadVal mem t (vBase.val + BitVec.ofNat 64 (effScanIdx vIdx.val 1 * t.bytes)) =
                some v0 := by
            intro vIdx _
            have he0 : effScanIdx vIdx.val 1 = 0 := by
              dsimp only [effScanIdx]
              by_cases h0 : vIdx.val.toNat < 1
              · simp only [h0, ↓reduceIte]; exact Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ h0)
              · simp only [h0, ↓reduceIte]
            rw [he0, Nat.zero_mul]; simpa using hv0
          obtain ⟨vIdx, acc1, mid1, pv1, ev1, hdi, _, hlen1, hchk1, hm1, hstep1, hacc1, hw1⟩ :=
            matchOneScanStep?_wpCt prof Γ hms1 hchk0 rfl hdb hm0 hacc0 hw0
          dsimp only at hchk1 hm1 hstep1 hw1
          have hih := peelMoreScanSteps_wpCt prof Γ hdb hdi (nodeCountTFlat kAfter1)
            (j := 2) (m := 5) (pubCur := pub1) (tf := kAfter1) (planCur := plan1)
            (Nat.le_refl _) (by decide) hchk1 hlen1 hm1 hacc1 hw1
          dsimp only at hih; rw [hpeel] at hih
          obtain ⟨accEnd, midEnd, pvEnd, evsRest, hj2_le, hn_le, hmidEnd,
              hchkEnd, hmEnd, hstepRest, haccEnd, hwEnd⟩ := hih
          dsimp only at hj2_le hn_le hmidEnd hchkEnd hmEnd hstepRest haccEnd hwEnd
          have hmid1Len : mid1.length = 4 := Nat.succ.inj hlen1
          have hsubEq : numEntries - 1 = (numEntries - 2) + 1 := by
            have h1 : numEntries - (1 + 1) + 1 = numEntries - 1 := by
              rw [Nat.sub_add_eq, Nat.sub_add_cancel (Nat.le_sub_of_add_le hj2_le)]
            exact h1.symm
          refine ⟨vBase, vIdx, accEnd, midEnd, pvEnd, .load t vBase.val :: ev1 :: evsRest,
            rfl, hdi, PublicFlow_evalPubArg_sound hm hpub hdi, hj2_le, hn_le,
            by rw [hmidEnd, hmid1Len, hsubEq, Nat.mul_add, Nat.mul_one, Nat.add_comm],
            hchkEnd, hmEnd, fun rest => ?_, haccEnd,
            by simpa only [List.append_assoc, List.cons_append, List.nil_append] using hwEnd⟩
          dsimp only [List.cons_append, Option.bind, Option.map]
          simp only [beq_self_eq_true, ↓reduceIte]
          rw [hstep1 (evsRest ++ rest)]; dsimp only; rw [hstepRest rest]
    · simp only [Bool.eq_false_iff.mpr hpub, Bool.false_eq_true, ↓reduceIte] at hmR; nomatch hmR
theorem emitIndexedLoad_wpCt (prof : DoitProfile) (Γ' : WpEnvG LeakTrace)
    {rs : List Ty} (Q : PostG LeakTrace rs) (X : XPostG LeakTrace)
    (t : Ty) (base idx : Arg K i64) (numEntries : Nat) (kCollapsed : TFlat rs)
    (vs : List ((u : Ty) × Val u)) (ls₂ : List ((ts : List Ty) × ContG LeakTrace ts))
    {vBase vIdx : Arg Val i64} {accEnd : Val t}
    (hdb : denoteArg vs base = some vBase) (hdi : denoteArg vs idx = some vIdx)
    (hbound : numEntries ≤ 65536) (mem : Mem 64) (tr_tgt : LeakTrace)
    (hload : loadVal mem t
      (vBase.val + BitVec.ofNat 64 (effScanIdx vIdx.val numEntries * t.bytes)) = some accEnd)
    (hk :
      let effBv := if vIdx.val.ult (BitVec.ofNat 64 numEntries) then vIdx.val else 0#64
      let adr := vBase.val + effBv * BitVec.ofNat 64 t.bytes
      wpGen (ObsSem.ctDefault prof) Γ' Q X
        (denote Val (ContG LeakTrace) kCollapsed (⟨t, accEnd⟩ :: vs) ls₂)
        mem (tr_tgt ++ [.load t adr])) :
    wpGen (ObsSem.ctDefault prof) Γ' Q X
      (denote Val (ContG LeakTrace) (emitIndexedLoad t base idx numEntries kCollapsed) vs ls₂)
      mem tr_tgt := by
  dsimp only [emitIndexedLoad]
  let cUlt := vIdx.val.ult (BitVec.ofNat 64 numEntries)
  let vs1 := ⟨.bool, cUlt⟩ :: vs
  let effBv := if cUlt then vIdx.val else 0#64
  let vs2 := ⟨i64, effBv⟩ :: vs1
  let offBv := effBv * BitVec.ofNat 64 t.bytes
  let vs3 := ⟨i64, offBv⟩ :: vs2
  let adr := vBase.val + offBv
  let vs4 := ⟨i64, adr⟩ :: vs3
  have hda1 : denoteArgs (ts := [i64, i64]) vs (idx, .imm (BitVec.ofNat 64 numEntries), ()) =
      some (vIdx, .imm (BitVec.ofNat 64 numEntries), ()) := by
    dsimp only [denoteArgs]; rw [hdi]; rfl
  have hdi1 : denoteArg vs1 (shiftArgAbove 0 1 idx) = some vIdx := by
    simpa [vs1] using (denoteArg_shiftArgAbove [] [⟨.bool, cUlt⟩] vs idx).trans hdi
  have hda2 : denoteArgs (ts := [.bool, i64, i64]) vs1
      (.var 0, shiftArgAbove 0 1 idx, .imm 0#64, ()) =
      some (.var cUlt, vIdx, .imm 0#64, ()) := by dsimp only [vs1, denoteArgs]; rw [hdi1]; rfl
  have hda3 : denoteArgs (ts := [i64, i64]) vs2 (.var 0, .imm (BitVec.ofNat 64 t.bytes), ()) =
      some (.var effBv, .imm (BitVec.ofNat 64 t.bytes), ()) := rfl
  have hdb3 : denoteArg vs3 (shiftArgAbove 0 3 base) = some vBase := by
    simpa [vs3, vs2, vs1] using
      (denoteArg_shiftArgAbove [] [⟨i64, offBv⟩, ⟨i64, effBv⟩, ⟨.bool, cUlt⟩] vs base).trans hdb
  have hda4 : denoteArgs (ts := [i64, i64]) vs3 (shiftArgAbove 0 3 base, .var 0, ()) =
      some (vBase, .var offBv, ()) := by dsimp only [vs3, denoteArgs]; rw [hdb3]; rfl
  rw [denote_let_eq, hda1]
  change wpGen (ObsSem.ctDefault prof) Γ' Q X
    (denote Val (ContG LeakTrace) _ vs1 ls₂) mem (tr_tgt ++ [])
  rw [List.append_nil, denote_let_eq, hda2]
  change wpGen (ObsSem.ctDefault prof) Γ' Q X
    (denote Val (ContG LeakTrace) _ vs2 ls₂) mem (tr_tgt ++ [])
  rw [List.append_nil, denote_let_eq, hda3]
  change wpGen (ObsSem.ctDefault prof) Γ' Q X
    (denote Val (ContG LeakTrace) _ vs3 ls₂) mem (tr_tgt ++ [])
  rw [List.append_nil, denote_let_eq, hda4]
  change wpGen (ObsSem.ctDefault prof) Γ' Q X
    (denote Val (ContG LeakTrace) (.load t (.var 0) (shiftTFlat 1 4 kCollapsed)) vs4 ls₂)
    mem (tr_tgt ++ [])
  rw [List.append_nil, denote_load_eq]
  have hdAdr : denoteArg vs4 (.var 0 : Arg K i64) = some (.var adr) := rfl
  rw [hdAdr]
  have heffEq : effBv = BitVec.ofNat 64 (effScanIdx vIdx.val numEntries) := by
    have hn_toNat : (BitVec.ofNat 64 numEntries).toNat = numEntries := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hbound (by decide))]
    dsimp only [effBv, cUlt, effScanIdx, BitVec.ult]; simp only [hn_toNat]
    by_cases hlt : vIdx.val.toNat < numEntries <;> simp [hlt]
  have hadrEq : adr = vBase.val + BitVec.ofNat 64 (effScanIdx vIdx.val numEntries * t.bytes) := by
    dsimp only [adr, offBv]; rw [heffEq]; congr 1; apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_mul, BitVec.toNat_ofNat, Nat.mul_mod_mod, Nat.mod_mul_mod]
  refine ⟨accEnd, hadrEq ▸ hload, ?_⟩
  have hshK := denote_shiftTFlat Val (ContG LeakTrace) kCollapsed
    [⟨t, accEnd⟩] [⟨i64, adr⟩, ⟨i64, offBv⟩, ⟨i64, effBv⟩, ⟨.bool, cUlt⟩] vs ls₂
  dsimp only [List.length, List.cons_append, List.nil_append] at hshK
  change wpGen (ObsSem.ctDefault prof) Γ' Q X
    (denote Val (ContG LeakTrace) (shiftTFlat 1 4 kCollapsed) (⟨t, accEnd⟩ :: vs4) ls₂)
    mem (tr_tgt ++ [.load t adr])
  rwa [hshK]

/-! ## 5. Full `optPublicWalk` Simulation & `PassLeakRefines` Theorems (`<= std3`) -/
private abbrev PostOf (R : LeakTrace → LeakTrace → Prop) {rs : List Ty} (Q : PostG LeakTrace rs) :
    PostG LeakTrace rs := fun r m' w₁ => ∀ w₂, R w₁ w₂ → Q r m' w₂
private abbrev XPostOf (R : LeakTrace → LeakTrace → Prop) (X : XPostG LeakTrace) :
    XPostG LeakTrace := fun g cs ys m' w₁ => ∀ w₂, R w₁ w₂ → X g cs ys m' w₂
private def SimCbs (prof : DoitProfile) (cfg : OptPublicCfg)
    (σCal : Sym → LeakTrace → LeakTrace) {rs : List Ty} (R : LeakTrace → LeakTrace → Prop)
    (pubEnv : List Bool) (blkPub : List (List Bool)) (tf : TFlat rs) (plan : PubPlan)
    (pv : PubValEnv) (benv : BlockSyntaxEnv rs) (tr_src tr_tgt : LeakTrace) : Prop :=
  ∀ Δ_src Δ_tgt, SimSuffix prof cfg σCal pubEnv blkPub tf plan pv benv Δ_src Δ_tgt →
    R (tr_src ++ Δ_src) (tr_tgt ++ Δ_tgt)
private theorem SimCbs.step {prof cfg σCal} {rs : List Ty} {R : LeakTrace → LeakTrace → Prop}
    {pubEnv pubNext blkPub blkNext} {tf tfNext : TFlat rs} {plan planNext pv pvNext benv benvNext}
    {tr_src tr_tgt : LeakTrace} (evsSrc evsTgt : LeakTrace)
    (hcbs : SimCbs prof cfg σCal R pubEnv blkPub tf plan pv benv tr_src tr_tgt)
    (hlift : ∀ Δ_rem Δ_tgt,
      SimSuffix prof cfg σCal pubNext blkNext tfNext planNext pvNext benvNext Δ_rem Δ_tgt →
      SimSuffix prof cfg σCal pubEnv blkPub tf plan pv benv (evsSrc ++ Δ_rem) (evsTgt ++ Δ_tgt)) :
    SimCbs prof cfg σCal R pubNext blkNext tfNext planNext pvNext benvNext
      (tr_src ++ evsSrc) (tr_tgt ++ evsTgt) := fun Δ_rem Δ_tgt hs => by
  rw [List.append_assoc, List.append_assoc]; exact hcbs _ _ (hlift Δ_rem Δ_tgt hs)
private theorem SimCbs.step0 {prof cfg σCal} {rs : List Ty} {R : LeakTrace → LeakTrace → Prop}
    {pubEnv pubNext blkPub blkNext} {tf tfNext : TFlat rs} {plan planNext pv pvNext benv benvNext}
    {tr_src tr_tgt : LeakTrace} (evsTgt : LeakTrace)
    (hcbs : SimCbs prof cfg σCal R pubEnv blkPub tf plan pv benv tr_src tr_tgt)
    (hlift : ∀ Δ_rem Δ_tgt,
      SimSuffix prof cfg σCal pubNext blkNext tfNext planNext pvNext benvNext Δ_rem Δ_tgt →
      SimSuffix prof cfg σCal pubEnv blkPub tf plan pv benv Δ_rem (evsTgt ++ Δ_tgt)) :
    SimCbs prof cfg σCal R pubNext blkNext tfNext planNext pvNext benvNext
      tr_src (tr_tgt ++ evsTgt) := by
  simpa only [List.append_nil] using
    hcbs.step [] evsTgt (by simpa only [List.nil_append] using hlift)
private theorem SimCbs.step00 {prof cfg σCal} {rs : List Ty} {R : LeakTrace → LeakTrace → Prop}
    {pubEnv pubNext blkPub blkNext} {tf tfNext : TFlat rs} {plan planNext pv pvNext benv benvNext}
    {tr_src tr_tgt : LeakTrace}
    (hcbs : SimCbs prof cfg σCal R pubEnv blkPub tf plan pv benv tr_src tr_tgt)
    (hlift : ∀ Δ_rem Δ_tgt,
      SimSuffix prof cfg σCal pubNext blkNext tfNext planNext pvNext benvNext Δ_rem Δ_tgt →
      SimSuffix prof cfg σCal pubEnv blkPub tf plan pv benv Δ_rem Δ_tgt) :
    SimCbs prof cfg σCal R pubNext blkNext tfNext planNext pvNext benvNext tr_src tr_tgt :=
  fun _ _ hs => hcbs _ _ (hlift _ _ hs)
private abbrev OptOblig (prof : DoitProfile) (cfg : OptPublicCfg)
    (σCal : Sym → LeakTrace → LeakTrace) {rs : List Ty} (R : LeakTrace → LeakTrace → Prop)
    (pubIn : List Bool) (blkPubGrp : List (List Bool)) (body : TFlat rs) (bPlan : PubPlan)
    (pvIn : PubValEnv) (benvGrp : BlockSyntaxEnv rs) (tr_src : LeakTrace)
    (kJ₂ : LeakTrace → Prop) : Prop :=
  ∀ tr_tgt, SimCbs prof cfg σCal R pubIn blkPubGrp body bPlan pvIn benvGrp tr_src tr_tgt →
    kJ₂ tr_tgt
private abbrev OptLabelInv (prof : DoitProfile) (cfg : OptPublicCfg)
    (σCal : Sym → LeakTrace → LeakTrace) {rs : List Ty} (R : LeakTrace → LeakTrace → Prop) :=
  GroupLabelInv (rs := rs) (OptOblig prof cfg σCal (rs := rs) R)
private def SimIHAt (prof : DoitProfile) (cfg : OptPublicCfg)
    (σCal : Sym → LeakTrace → LeakTrace) (Γ : WpEnvG LeakTrace) {rs : List Ty}
    (R : LeakTrace → LeakTrace → Prop) (Q : PostG LeakTrace rs) (X : XPostG LeakTrace)
    (bound : Nat) : Prop :=
  ∀ (tf : TFlat rs), nodeCountTFlat tf ≤ bound →
    ∀ (plan : PubPlan) (pubEnv : List Bool) (blkPub : List (List Bool)),
      checkPubTFlat pubEnv blkPub tf plan = true →
      ∀ (vs : List ((t : Ty) × Val t)) (pv : PubValEnv), EnvMatchesPub pubEnv pv vs →
        ∀ (benv : BlockSyntaxEnv rs) (ls₁ ls₂ : List ((ts : List Ty) × ContG LeakTrace ts)),
          OptLabelInv prof cfg σCal R benv blkPub ls₁ ls₂ →
          ∀ (m : Mem 64) (tr_src tr_tgt : LeakTrace),
            SimCbs prof cfg σCal R pubEnv blkPub tf plan pv benv tr_src tr_tgt →
            wpGen (ObsSem.ctDefault prof) Γ (PostOf R Q) (XPostOf R X)
              (denote Val (ContG LeakTrace) tf vs ls₁) m tr_src →
            wpGen (ObsSem.ctDefault prof) (Γ.mapLeak σCal) Q X
              (denote Val (ContG LeakTrace)
                (optPublicWalk prof cfg pubEnv blkPub tf plan) vs ls₂) m tr_tgt
private def SimIH (prof : DoitProfile) (cfg : OptPublicCfg)
    (σCal : Sym → LeakTrace → LeakTrace) (Γ : WpEnvG LeakTrace) {rs : List Ty}
    (R : LeakTrace → LeakTrace → Prop) (bound : Nat) : Prop :=
  ∀ (Q : PostG LeakTrace rs) (X : XPostG LeakTrace), SimIHAt prof cfg σCal Γ R Q X bound
private theorem sim_let_default (prof : DoitProfile) (cfg : OptPublicCfg)
    (σCal : Sym → LeakTrace → LeakTrace) {Γ : WpEnvG LeakTrace}
    {rs ts : List Ty} {R : LeakTrace → LeakTrace → Prop} {Q : PostG LeakTrace rs} {X}
    {fuel : Nat} (ih : SimIHAt prof cfg σCal Γ R Q X fuel)
    {pubEnv blkPub} {op : Op K ts} {k : TFlat rs} (hbound : nodeCountTFlat k ≤ fuel)
    {plan : PubPlan} (hchkK : checkPubTFlat (stepLetPub pubEnv op) blkPub k plan.seqK = true)
    {vs : List ((t : Ty) × Val t)} {pv : PubValEnv} (hm : EnvMatchesPub pubEnv pv vs)
    {benv : BlockSyntaxEnv rs} {ls₁ ls₂ : List ((us : List Ty) × ContG LeakTrace us)}
    (hls : OptLabelInv prof cfg σCal R benv blkPub ls₁ ls₂)
    {m : Mem 64} {tr_src tr_tgt : LeakTrace}
    (hstepEq : ∀ Δ_src, stepLetOptSim prof cfg pubEnv blkPub pv op k plan Δ_src =
      stepLetDefaultSim prof pubEnv pv op k plan Δ_src)
    (hcbs : SimCbs prof cfg σCal R pubEnv blkPub (.let_ op k) plan pv benv tr_src tr_tgt)
    (hw : wpGen (ObsSem.ctDefault prof) Γ (PostOf R Q) (XPostOf R X)
      (denote Val (ContG LeakTrace) (.let_ op k) vs ls₁) m tr_src) :
    wpGen (ObsSem.ctDefault prof) (Γ.mapLeak σCal) Q X
      (denote Val (ContG LeakTrace)
        (.let_ op (optPublicWalk prof cfg (stepLetPub pubEnv op) blkPub k plan.seqK)) vs ls₂)
      m tr_tgt := by
  rw [denote_let_eq] at hw ⊢
  cases hda : denoteArgs vs op.args with
  | none => rw [hda] at hw; exact False.elim hw
  | some args' =>
    rw [hda] at hw; dsimp only [wpGen, Op.wp, ObsSem.ctDefault] at hw ⊢
    have hcont : ∀ xs, (op.code.isDeterministic = true → xs = op.code.evalDet (vals args')) →
        wpGen (ObsSem.ctDefault prof) Γ (PostOf R Q) (XPostOf R X)
          (denote Val (ContG LeakTrace) k (pushTup xs vs) ls₁) m
          (tr_src ++ op.code.leakEvents prof (vals args')) →
        wpGen (ObsSem.ctDefault prof) (Γ.mapLeak σCal) Q X
          (denote Val (ContG LeakTrace)
            (optPublicWalk prof cfg (stepLetPub pubEnv op) blkPub k plan.seqK)
            (pushTup xs vs) ls₂) m
          (tr_tgt ++ op.code.leakEvents prof (vals args')) := fun xs heq hrest => by
      obtain ⟨pv', _, hm', hstep⟩ := stepLetRecon_sound prof hm op hda xs heq
      let evs := op.code.leakEvents prof (vals args')
      exact ih k hbound plan.seqK (stepLetPub pubEnv op) blkPub hchkK (pushTup xs vs) pv' hm' benv
        ls₁ ls₂ hls m (tr_src ++ evs) (tr_tgt ++ evs) (hcbs.step evs evs fun Δ_rem _ hsim => .let_
          (by rw [hstepEq]; dsimp only [stepLetDefaultSim, evs]; rw [hstep Δ_rem]) hsim) hrest
    by_cases hdet : op.code.isDeterministic = true
    · exact OpCode.wp_mono op.code _ (fun xs ⟨heq, hr⟩ => hcont xs (fun _ => heq) hr)
        (OpCode.wp_evalDet_of_isDeterministic op.code hdet (vals args') hw)
    · exact OpCode.wp_mono op.code _ (fun xs hr => hcont xs (fun hd => absurd hd hdet) hr) hw
private theorem sim_load_default (prof : DoitProfile) (cfg : OptPublicCfg)
    (σCal : Sym → LeakTrace → LeakTrace) {Γ : WpEnvG LeakTrace}
    {rs : List Ty} {R : LeakTrace → LeakTrace → Prop} {Q : PostG LeakTrace rs} {X}
    {fuel : Nat} (ih : SimIHAt prof cfg σCal Γ R Q X fuel)
    {pubEnv blkPub t a} {k : TFlat rs} (hbound : nodeCountTFlat k ≤ fuel) {plan : PubPlan}
    (hchkK : checkPubTFlat (false :: markArgPublic pubEnv a) blkPub k plan.seqK = true)
    {vs : List ((u : Ty) × Val u)} {pv : PubValEnv} (hm : EnvMatchesPub pubEnv pv vs)
    {benv : BlockSyntaxEnv rs} {ls₁ ls₂ : List ((us : List Ty) × ContG LeakTrace us)}
    (hls : OptLabelInv prof cfg σCal R benv blkPub ls₁ ls₂)
    {m : Mem 64} {tr_src tr_tgt : LeakTrace}
    (hstepEq : ∀ addr rest,
      stepLoadOptSim prof cfg pubEnv blkPub pv t a k plan (.load t addr :: rest) =
        some (false :: markArgPublic pubEnv a, k, plan.seqK,
          none :: markArgPubVal pv a addr, [.load t addr], rest))
    (hcbs : SimCbs prof cfg σCal R pubEnv blkPub (.load t a k) plan pv benv tr_src tr_tgt)
    (hw : wpGen (ObsSem.ctDefault prof) Γ (PostOf R Q) (XPostOf R X)
      (denote Val (ContG LeakTrace) (.load t a k) vs ls₁) m tr_src) :
    wpGen (ObsSem.ctDefault prof) (Γ.mapLeak σCal) Q X
      (denote Val (ContG LeakTrace)
        (.load t a (optPublicWalk prof cfg (false :: markArgPublic pubEnv a) blkPub k plan.seqK))
        vs ls₂) m tr_tgt := by
  rw [denote_load_eq] at hw ⊢
  cases hda : denoteArg vs a with
  | none => rw [hda] at hw; exact False.elim hw
  | some a' =>
    rw [hda] at hw; rcases hw with ⟨v, hv, hk⟩
    change wpGen (ObsSem.ctDefault prof) Γ (PostOf R Q) (XPostOf R X)
      (denote Val (ContG LeakTrace) k (⟨t, v⟩ :: vs) ls₁) m (tr_src ++ [.load t a'.val]) at hk
    refine ⟨v, hv, ?_⟩
    change wpGen (ObsSem.ctDefault prof) (Γ.mapLeak σCal) Q X
      (denote Val (ContG LeakTrace) _ (⟨t, v⟩ :: vs) ls₂) m (tr_tgt ++ [.load t a'.val])
    exact ih k hbound plan.seqK (false :: markArgPublic pubEnv a) blkPub hchkK
      (⟨t, v⟩ :: vs) (none :: markArgPubVal pv a a'.val) (.consFalse (hm.markArg hda))
      benv ls₁ ls₂ hls m (tr_src ++ [.load t a'.val]) (tr_tgt ++ [.load t a'.val])
      (hcbs.step [.load t a'.val] [.load t a'.val] fun Δ_rem _ hsim =>
        .load (hstepEq a'.val Δ_rem) hsim) hk
private theorem sim_optPublicWalkSelectOrDefault (prof : DoitProfile) (cfg : OptPublicCfg)
    (σCal : Sym → LeakTrace → LeakTrace) {Γ : WpEnvG LeakTrace} {rs ts : List Ty}
    (R : LeakTrace → LeakTrace → Prop) (Q : PostG LeakTrace rs) (X : XPostG LeakTrace)
    {fuel : Nat} (ih : SimIHAt prof cfg σCal Γ R Q X fuel)
    (op : Op K ts) (k : TFlat rs) (hbound : nodeCountTFlat k ≤ fuel)
    (plan : PubPlan) (pubEnv : List Bool) (blkPub : List (List Bool))
    (hchk : checkPubTFlat pubEnv blkPub (.let_ op k) plan = true)
    (vs : List ((t : Ty) × Val t)) (pv : PubValEnv) (hm : EnvMatchesPub pubEnv pv vs)
    (benv : BlockSyntaxEnv rs) (ls₁ ls₂ : List ((us : List Ty) × ContG LeakTrace us))
    (hls : OptLabelInv prof cfg σCal R benv blkPub ls₁ ls₂)
    (m : Mem 64) (tr_src tr_tgt : LeakTrace)
    (hstepPre : ∀ Δ, stepLetOptSim prof cfg pubEnv blkPub pv op k plan Δ =
      stepLetSelectOrDefaultSim prof cfg pubEnv pv op k plan Δ)
    (hcbs : SimCbs prof cfg σCal R pubEnv blkPub (.let_ op k) plan pv benv tr_src tr_tgt)
    (hw : wpGen (ObsSem.ctDefault prof) Γ (PostOf R Q) (XPostOf R X)
      (denote Val (ContG LeakTrace) (.let_ op k) vs ls₁) m tr_src) :
    wpGen (ObsSem.ctDefault prof) (Γ.mapLeak σCal) Q X
      (denote Val (ContG LeakTrace)
        (optPublicWalkSelectOrDefault prof cfg pubEnv blkPub op k plan) vs ls₂) m tr_tgt := by
  dsimp only [optPublicWalkSelectOrDefault]
  have hchkK : checkPubTFlat (stepLetPub pubEnv op) blkPub k plan.seqK = true := hchk
  have defLet := fun (hEq : ∀ Δ, stepLetSelectOrDefaultSim prof cfg pubEnv pv op k plan Δ =
      stepLetDefaultSim prof pubEnv pv op k plan Δ) =>
    sim_let_default prof cfg σCal ih hbound hchkK hm hls
      (fun Δ => (hstepPre Δ).trans (hEq Δ)) hcbs hw
  by_cases hsb : cfg.selectToBranch = true
  · simp only [hsb, ↓reduceIte]
    cases hmS : matchSelectCode op.code op.args with
    | none =>
      exact defLet fun _ => by
        dsimp only [stepLetSelectOrDefaultSim]; simp only [hsb, hmS, ↓reduceIte]
    | some pS =>
      rcases pS with ⟨t, c, a, b, ⟨hts, hop⟩⟩; dsimp only
      by_cases hpubC : isPublicArg pubEnv c = true
      · simp only [hpubC, ↓reduceIte]
        subst hts; change op = _ at hop; subst hop
        let opSel : Op K [t] := ⟨.select t, (c, a, b, ())⟩
        rw [denote_let_eq] at hw; dsimp only [opSel, denoteArgs] at hw
        cases hdc : denoteArg vs c with
        | none => rw [hdc] at hw; exact False.elim hw
        | some vc =>
        rw [hdc] at hw
        cases hda : denoteArg vs a with
        | none => rw [hda] at hw; exact False.elim hw
        | some va =>
        rw [hda] at hw
        cases hdb : denoteArg vs b with
        | none => rw [hdb] at hw; exact False.elim hw
        | some vb =>
              rw [hdb] at hw
              have hevc := PublicFlow_evalPubArg_sound hm hpubC hdc
              have hdaSel : denoteArgs vs opSel.args = some (vc, va, vb, ()) := by
                dsimp only [opSel, denoteArgs]; rw [hdc, hda, hdb]
              let selVal := if vc.val then va.val else vb.val
              obtain ⟨pv', _, hm', hstep⟩ :=
                stepLetRecon_sound prof hm opSel hdaSel (selVal, ()) (fun _ => rfl)
              change wpGen (ObsSem.ctDefault prof) Γ (PostOf R Q) (XPostOf R X)
                (denote Val (ContG LeakTrace) k (⟨t, selVal⟩ :: vs) ls₁) m (tr_src ++ []) at hw
              rw [List.append_nil] at hw
              refine emitSelectBranch_wpCt prof (Γ.mapLeak σCal) Q X t c a b
                (optPublicWalk prof cfg (stepLetPub pubEnv opSel) blkPub k plan.seqK)
                vs ls₂ hdc hda hdb m tr_tgt ?_
              exact ih k hbound plan.seqK (stepLetPub pubEnv opSel) blkPub hchkK
                (⟨t, selVal⟩ :: vs) pv' hm' benv ls₁ ls₂ hls m tr_src (tr_tgt ++ [.branch vc.val])
                (hcbs.step0 [.branch vc.val] fun Δ_rem _ hsim => .let_
                  (by
                    have hs0 := hstep Δ_rem
                    dsimp only [opSel, OpCode.leakEvents, List.nil_append] at hs0
                    rw [hstepPre]; dsimp only [stepLetSelectOrDefaultSim, opSel, matchSelectCode]
                    simp only [hsb, hpubC, hevc, hs0, ↓reduceIte]) hsim) hw
      · have hpubF := Bool.eq_false_iff.mpr hpubC
        simp only [hpubF, Bool.false_eq_true, ↓reduceIte]
        exact defLet fun _ => by
          dsimp only [stepLetSelectOrDefaultSim]
          simp only [hsb, hmS, hpubF, Bool.false_eq_true, ↓reduceIte]
  · have hsbf := Bool.eq_false_iff.mpr hsb
    simp only [hsbf, Bool.false_eq_true, ↓reduceIte]
    exact defLet fun _ => by
      dsimp only [stepLetSelectOrDefaultSim]; simp only [hsbf, Bool.false_eq_true, ↓reduceIte]
private theorem sim_optPublicWalkLetRest (prof : DoitProfile) (cfg : OptPublicCfg)
    (σCal : Sym → LeakTrace → LeakTrace) {Γ : WpEnvG LeakTrace} {rs ts : List Ty}
    (R : LeakTrace → LeakTrace → Prop) (Q : PostG LeakTrace rs) (X : XPostG LeakTrace)
    {fuel : Nat} (ih : SimIHAt prof cfg σCal Γ R Q X fuel)
    (op : Op K ts) (k : TFlat rs) (hbound : nodeCountTFlat k ≤ fuel)
    (plan : PubPlan) (pubEnv : List Bool) (blkPub : List (List Bool))
    (hchk : checkPubTFlat pubEnv blkPub (.let_ op k) plan = true)
    (vs : List ((t : Ty) × Val t)) (pv : PubValEnv) (hm : EnvMatchesPub pubEnv pv vs)
    (benv : BlockSyntaxEnv rs) (ls₁ ls₂ : List ((us : List Ty) × ContG LeakTrace us))
    (hls : OptLabelInv prof cfg σCal R benv blkPub ls₁ ls₂)
    (m : Mem 64) (tr_src tr_tgt : LeakTrace)
    (hstepPre : ∀ Δ, stepLetOptSim prof cfg pubEnv blkPub pv op k plan Δ =
      stepLetRestSim prof cfg pubEnv blkPub pv op k plan Δ)
    (hcbs : SimCbs prof cfg σCal R pubEnv blkPub (.let_ op k) plan pv benv tr_src tr_tgt)
    (hw : wpGen (ObsSem.ctDefault prof) Γ (PostOf R Q) (XPostOf R X)
      (denote Val (ContG LeakTrace) (.let_ op k) vs ls₁) m tr_src) :
    wpGen (ObsSem.ctDefault prof) (Γ.mapLeak σCal) Q X
      (denote Val (ContG LeakTrace) (optPublicWalkLetRest prof cfg pubEnv blkPub op k plan) vs ls₂)
      m tr_tgt := by
  dsimp only [optPublicWalkLetRest]
  have fallback := fun (hEq : ∀ Δ, stepLetRestSim prof cfg pubEnv blkPub pv op k plan Δ =
      stepLetSelectOrDefaultSim prof cfg pubEnv pv op k plan Δ) =>
    sim_optPublicWalkSelectOrDefault prof cfg σCal R Q X ih op k hbound plan
      pubEnv blkPub hchk vs pv hm benv ls₁ ls₂ hls m tr_src tr_tgt
      (fun Δ => (hstepPre Δ).trans (hEq Δ)) hcbs hw
  by_cases hsc : cfg.boolShortcircuit = true
  · simp only [hsc, ↓reduceIte]
    cases hmB : matchBoolOrAndCode op.code op.args with
    | none =>
      exact fallback fun _ => by dsimp only [stepLetRestSim]; simp only [hsc, hmB, ↓reduceIte]
    | some pB =>
      rcases pB with ⟨isOr, a, b, ⟨hts, hop⟩⟩; dsimp only
      rcases tflat_jnz_or k with ⟨c, T, F, rfl⟩ | hne
      · dsimp only
        cases hc0 : argEq c (.var 0) with
        | false =>
          exact fallback fun _ => by
            dsimp only [stepLetRestSim]; simp only [hsc, hmB, hc0, ↓reduceIte]
        | true =>
          cases hpick : pickPublicFirstBool? pubEnv a b with
          | none =>
            exact fallback fun _ => by
              dsimp only [stepLetRestSim]; simp only [hsc, hmB, hc0, hpick, ↓reduceIte]
          | some pairC =>
            rcases pairC with ⟨c1, c2⟩; dsimp only
            let T' := optPublicWalk prof cfg (true :: pubEnv) blkPub T plan.seqK.branchT
            let F' := optPublicWalk prof cfg (true :: pubEnv) blkPub F plan.seqK.branchE
            by_cases hno : (noVarRangeTFlat 0 1 T' && noVarRangeTFlat 0 1 F') = true
            · simp only [T', F', hno, ↓reduceIte]
              have hcEq := argEq_eq hc0; subst hcEq
              subst hts; change op = _ at hop; subst hop
              obtain ⟨hpub1, hcomm⟩ := pickPublicFirstBool?_spec hpick
              have hnoPair := Bool.and_eq_true _ _ |>.mp hno
              let opB : Op K [.bool] := ⟨if isOr then .or .bool else .and .bool, (a, b, ())⟩
              have hpubEq : markArgPublic (stepLetPub pubEnv opB) (.var 0 : Arg K .bool) =
                  true :: pubEnv := by
                dsimp only [opB, stepLetPub, asDeclassifyOp?, matchDeclassifyCode,
                  asPrefetchOp?, matchPrefetchCode, OpCode.isDeterministic, Bool.true_and]
                cases isOr <;> cases arePublicArgs (ts := [.bool, .bool]) pubEnv (a, b, ()) <;> rfl
              have hchkTF :
                  checkPubTFlat (true :: pubEnv) blkPub T plan.seqK.branchT = true ∧
                  checkPubTFlat (true :: pubEnv) blkPub F plan.seqK.branchE = true := by
                have hc1 :
                    (checkPubTFlat (markArgPublic (stepLetPub pubEnv opB) (.var 0 : Arg K .bool))
                      blkPub T plan.seqK.branchT &&
                     checkPubTFlat (markArgPublic (stepLetPub pubEnv opB) (.var 0 : Arg K .bool))
                      blkPub F plan.seqK.branchE) = true := hchk
                rw [hpubEq] at hc1; exact Bool.and_eq_true _ _ |>.mp hc1
              rw [denote_let_eq] at hw; dsimp only [opB, denoteArgs] at hw
              cases hda : denoteArg vs a with
              | none => rw [hda] at hw; exact False.elim hw
              | some va =>
              rw [hda] at hw; cases hdb : denoteArg vs b with
              | none => rw [hdb] at hw; exact False.elim hw
              | some vb =>
                  rw [hdb] at hw
                  have hc12 : ∃ (v1 v2 : Arg Val .bool),
                      denoteArg vs c1 = some v1 ∧ denoteArg vs c2 = some v2 ∧
                      (if isOr then (va.val || vb.val) else (va.val && vb.val)) =
                        (if isOr then (v1.val || v2.val) else (v1.val && v2.val)) := by
                    rcases hcomm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                    · exact ⟨va, vb, hda, hdb, rfl⟩
                    · exact ⟨vb, va, hdb, hda,
                        by cases isOr <;> simp [Bool.and_comm, Bool.or_comm]⟩
                  obtain ⟨v1, v2, hdc1, hdc2, hbwEq⟩ := hc12
                  have hevc1 := PublicFlow_evalPubArg_sound hm hpub1 hdc1
                  let bw := if isOr then (v1.val || v2.val) else (v1.val && v2.val)
                  have hwJ : wpGen (ObsSem.ctDefault prof) Γ (PostOf R Q) (XPostOf R X)
                      (denote Val (ContG LeakTrace) (.jnz (.var 0) T F) (⟨.bool, bw⟩ :: vs) ls₁)
                      m tr_src := by
                    cases isOr <;> simp only [Bool.false_eq_true, ↓reduceIte] at hbwEq hw ⊢
                    · change wpGen (ObsSem.ctDefault prof) Γ (PostOf R Q) (XPostOf R X)
                        (denote Val (ContG LeakTrace) (.jnz (.var 0) T F)
                          (⟨.bool, va.val && vb.val⟩ :: vs) ls₁) m (tr_src ++ []) at hw
                      rw [List.append_nil, hbwEq] at hw
                      simpa only [bw, Bool.false_eq_true, ↓reduceIte] using hw
                    · change wpGen (ObsSem.ctDefault prof) Γ (PostOf R Q) (XPostOf R X)
                        (denote Val (ContG LeakTrace) (.jnz (.var 0) T F)
                          (⟨.bool, va.val || vb.val⟩ :: vs) ls₁) m (tr_src ++ []) at hw
                      rw [List.append_nil, hbwEq] at hw; simpa only [bw, ↓reduceIte] using hw
                  rw [denote_jnz_eq] at hwJ; change (_ ∧ _) at hwJ
                  refine emitShortcircuitPublic_wpCt prof (Γ.mapLeak σCal) Q X isOr c1 c2
                    (collapseTFlat 0 1 T') (collapseTFlat 0 1 F') vs ls₂ hdc1 hdc2 m tr_tgt
                    (fun hbwT => ?_) (fun hbwF => ?_)
                  · dsimp only
                    have hcolT := denote_collapseTFlat Val (ContG LeakTrace) [] [⟨.bool, true⟩]
                      vs ls₂ T' hnoPair.1
                    dsimp only [List.length, List.nil_append] at hcolT; rw [hcolT]
                    have h1 := hwJ.1 hbwT; dsimp only [Arg.val] at h1
                    let evsT := if isOr then
                        (if v1.val then [LeakEvent.branch true] else [.branch false, .branch true])
                      else [.branch true, .branch true]
                    exact ih T
                      (Nat.le_trans (Nat.le_add_right _ _)
                        (Nat.le_of_succ_le hbound)) plan.seqK.branchT
                      (true :: pubEnv) blkPub hchkTF.1 (⟨.bool, true⟩ :: vs)
                      (some ⟨.bool, true⟩ :: pv) (.consTrue hm) benv ls₁ ls₂ hls m
                      (tr_src ++ [.branch true]) (tr_tgt ++ evsT)
                      (hcbs.step [.branch true] evsT fun Δ_rem _ hsim => .let_ (by
                        rw [hstepPre]; dsimp only [stepLetRestSim, opB]
                        simp only [hsc, hmB, hc0, hpick, T', F', hno, hevc1, ↓reduceIte]
                        dsimp only [evsT]; cases isOr
                        · simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hbwT ⊢
                          simp [hbwT.1]
                        · rfl) hsim) (by simpa only [bw, hbwT] using h1)
                  · dsimp only
                    have hcolF := denote_collapseTFlat Val (ContG LeakTrace) [] [⟨.bool, false⟩]
                      vs ls₂ F' hnoPair.2
                    dsimp only [List.length, List.nil_append] at hcolF; rw [hcolF]
                    have h2 := hwJ.2 hbwF; dsimp only [Arg.val] at h2
                    let evsF := if isOr then [LeakEvent.branch false, .branch false]
                      else (if !v1.val then [.branch false] else [.branch true, .branch false])
                    exact ih F
                      (Nat.le_trans (Nat.le_add_left _ _)
                        (Nat.le_of_succ_le hbound)) plan.seqK.branchE
                      (true :: pubEnv) blkPub hchkTF.2 (⟨.bool, false⟩ :: vs)
                      (some ⟨.bool, false⟩ :: pv) (.consTrue hm) benv ls₁ ls₂ hls m
                      (tr_src ++ [.branch false]) (tr_tgt ++ evsF)
                      (hcbs.step [.branch false] evsF fun Δ_rem _ hsim => .let_ (by
                        rw [hstepPre]; dsimp only [stepLetRestSim, opB]
                        simp only [hsc, hmB, hc0, hpick, T', F', hno, hevc1, ↓reduceIte]
                        dsimp only [evsF]; cases isOr
                        · rfl
                        · simp only [↓reduceIte, Bool.or_eq_false_iff] at hbwF ⊢
                          simp [hbwF.1]) hsim) (by simpa only [bw, hbwF] using h2)
            · have hnof := Bool.eq_false_iff.mpr hno
              simp only [T', F', hnof, Bool.false_eq_true, ↓reduceIte]
              have hchkK : checkPubTFlat (stepLetPub pubEnv op) blkPub (.jnz c T F)
                  plan.seqK = true := hchk
              exact sim_let_default prof cfg σCal ih hbound hchkK hm hls
                (fun Δ => by
                  rw [hstepPre]; dsimp only [stepLetRestSim]
                  simp only [hsc, hmB, hc0, hpick, T', F', hnof, Bool.false_eq_true, ↓reduceIte])
                hcbs hw
      · have hfb := fallback fun _ => by
          dsimp only [stepLetRestSim]; simp only [hsc, hmB, ↓reduceIte]
        cases k with
        | jnz c T F => exact absurd rfl (hne c T F)
        | _ => exact hfb
  · have hscf := Bool.eq_false_iff.mpr hsc
    simp only [hscf, Bool.false_eq_true, ↓reduceIte]
    exact fallback fun _ => by
      dsimp only [stepLetRestSim]; simp only [hscf, Bool.false_eq_true, ↓reduceIte]
private theorem sim_optPublicWalkBlocks (prof : DoitProfile) (cfg : OptPublicCfg)
    (σCal : Sym → LeakTrace → LeakTrace) {Γ : WpEnvG LeakTrace} {rs : List Ty}
    (R : LeakTrace → LeakTrace → Prop) (Q : PostG LeakTrace rs) (X : XPostG LeakTrace)
    {fuel : Nat} (ih : SimIHAt prof cfg σCal Γ R Q X fuel)
    (pubAmb : List Bool) (blkPubGrp : List (List Bool))
    (vsAmb : List ((t : Ty) × Val t)) (benvGrp : BlockSyntaxEnv rs)
    (ls₁Grp ls₂Grp : List ((ts : List Ty) × ContG LeakTrace ts))
    (hlsGrp : OptLabelInv prof cfg σCal R benvGrp blkPubGrp ls₁Grp ls₂Grp) :
    {sig : List (List Ty)} → (bodies : TBlocks rs sig) → nodeCountTBlocks bodies ≤ fuel →
    (bp : PubPlanB) → (ms : List (List Bool)) → (Js₂ : Tup (ContG LeakTrace) sig) →
    ms.length = sig.length → checkPubTBlocks pubAmb blkPubGrp ms bodies bp = true →
    ClosedG (ObsSem.ctDefault prof) (Γ.mapLeak σCal) Q X
      (denoteB Val (ContG LeakTrace)
        (optPublicWalkBlocks prof cfg pubAmb blkPubGrp ms bodies bp) vsAmb ls₂Grp) Js₂ →
    ClosedG (ObsSem.ctDefault prof) Γ (PostOf R Q) (XPostOf R X)
      (denoteB Val (ContG LeakTrace) bodies vsAmb ls₁Grp)
      (buildGroupJs₁ (OptOblig prof cfg σCal R) pubAmb blkPubGrp vsAmb benvGrp bodies bp ms Js₂)
  | _, .nil, _, _, _, (), _, _, _ => trivial
  | _, .cons (ts := ts) body bs, hbB, bp, ms, (J₂, Js₂), hlen, hchkB, hcl₂ => by
    cases ms with
    | nil => cases hlen
    | cons m₀ msTail =>
      cases bp with
      | nil => nomatch hchkB
      | cons bp₀ bpTail =>
        dsimp only [optPublicWalkBlocks] at hcl₂
        dsimp only [checkPubTBlocks] at hchkB; simp only [Bool.and_eq_true] at hchkB
        dsimp only [List.headD, List.tail, denoteB, ClosedG] at hcl₂
        rcases hcl₂ with ⟨hhead₂, htail₂⟩
        have hbBody : nodeCountTFlat body ≤ fuel :=
      Nat.le_trans (Nat.le_add_right _ _) (Nat.le_of_succ_le hbB)
        have hbBs : nodeCountTBlocks bs ≤ fuel :=
      Nat.le_trans (Nat.le_add_left _ _) (Nat.le_of_succ_le hbB)
        refine ⟨?_, sim_optPublicWalkBlocks prof cfg σCal R Q X ih
          pubAmb blkPubGrp vsAmb benvGrp ls₁Grp ls₂Grp hlsGrp bs hbBs bpTail msTail Js₂
          (Nat.succ.inj hlen) hchkB.2 htail₂⟩
        intro xs m' tr_src hw_b pvIn hmIn tr_tgt hcbsB
        exact hhead₂ xs m' tr_tgt
          (ih body hbBody bp₀ (pushMask ts m₀ pubAmb) blkPubGrp hchkB.1
            (pushTup xs vsAmb) pvIn hmIn benvGrp ls₁Grp ls₂Grp hlsGrp m' tr_src tr_tgt
            hcbsB hw_b)
private theorem optPublicWalk_goBlks_congr {rs : List Ty}
    {w₁ w₂ : List Bool → TFlat rs → PubPlan → TFlat rs} (pubEnv : List Bool) {bound : Nat}
    (hf : ∀ pe b bp, nodeCountTFlat b ≤ bound → w₁ pe b bp = w₂ pe b bp) :
    {sig : List (List Ty)} → (bs : TBlocks rs sig) → nodeCountTBlocks bs ≤ bound → ∀ ms bp,
      optPublicWalk.goBlks w₁ pubEnv ms bs bp = optPublicWalk.goBlks w₂ pubEnv ms bs bp
  | _, .nil, _, _, _ => rfl
  | _, .cons b bs, hle, ms, bp => by
    dsimp only [nodeCountTBlocks] at hle
    dsimp only [optPublicWalk.goBlks]
    rw [hf _ b _ (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_of_succ_le hle)),
      optPublicWalk_goBlks_congr pubEnv hf bs
        (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_of_succ_le hle))]
private theorem optPublicWalk_goBlks_eq (prof : DoitProfile) (cfg : OptPublicCfg) {rs : List Ty}
    {w : List Bool → TFlat rs → PubPlan → TFlat rs} (pubEnv : List Bool)
    (blkPub' : List (List Bool)) {bound : Nat}
    (hf : ∀ pe b bp, nodeCountTFlat b ≤ bound →
      w pe b bp = optPublicWalk prof cfg pe blkPub' b bp) :
    {sig : List (List Ty)} → (bs : TBlocks rs sig) → nodeCountTBlocks bs ≤ bound → ∀ ms bp,
      optPublicWalk.goBlks w pubEnv ms bs bp = optPublicWalkBlocks prof cfg pubEnv blkPub' ms bs bp
  | _, .nil, _, _, _ => rfl
  | _, .cons b bs, hle, ms, bp => by
    dsimp only [nodeCountTBlocks] at hle
    dsimp only [optPublicWalk.goBlks, optPublicWalkBlocks]
    rw [hf _ b _ (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_of_succ_le hle)),
      optPublicWalk_goBlks_eq prof cfg pubEnv blkPub' hf bs
        (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_of_succ_le hle))]
private theorem optPublicWalk_go_eq (prof : DoitProfile) (cfg : OptPublicCfg) {rs : List Ty} :
    ∀ (f₁ f₂ : Nat) (pubEnv : List Bool) (blkPub : List (List Bool)) (tf : TFlat rs)
      (plan : PubPlan), nodeCountTFlat tf ≤ f₁ → nodeCountTFlat tf ≤ f₂ →
      optPublicWalk.go prof cfg f₁ pubEnv blkPub tf plan =
      optPublicWalk.go prof cfg f₂ pubEnv blkPub tf plan := by
  intro f₁; induction f₁ with
  | zero =>
    intro _ _ _ tf _ h1 _
    exact False.elim (Nat.not_lt_zero _ (Nat.lt_of_lt_of_le (nodeCountTFlat_pos tf) h1))
  | succ f₁ ih =>
    intro f₂; cases f₂ with
    | zero =>
      intro _ _ tf _ _ h2
      exact False.elim (Nat.not_lt_zero _ (Nat.lt_of_lt_of_le (nodeCountTFlat_pos tf) h2))
    | succ f₂ =>
    intro pubEnv blkPub tf plan h1 h2
    have hrec : ∀ pe bp (sub : TFlat rs) pl, nodeCountTFlat sub < nodeCountTFlat tf →
        optPublicWalk.go prof cfg f₁ pe bp sub pl = optPublicWalk.go prof cfg f₂ pe bp sub pl :=
      fun pe bp sub pl hlt => ih f₂ pe bp sub pl
        (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le hlt h1))
        (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le hlt h2))
    cases tf with
    | let_ op k =>
      dsimp only [optPublicWalk.go]
      have hK := hrec (stepLetPub pubEnv op) blkPub k plan.seqK (Nat.lt_succ_self _)
      cases cfg.boolShortcircuit
      · simp only [Bool.false_eq_true, ↓reduceIte, hK]
      · simp only [↓reduceIte]
        cases matchBoolOrAndCode op.code op.args with
        | none => simp only [hK]
        | some p =>
          rcases p with ⟨_, a, b, _⟩
          rcases tflat_jnz_or k with ⟨c, T, F, rfl⟩ | hne
          · dsimp only
            have hT := hrec (true :: pubEnv) blkPub T plan.seqK.branchT
              (Nat.lt_succ_of_le (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_succ _)))
            have hF := hrec (true :: pubEnv) blkPub F plan.seqK.branchE
              (Nat.lt_succ_of_le (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_succ _)))
            cases argEq c (.var 0) <;>
              (cases pickPublicFirstBool? pubEnv a b <;> simp only [hK, hT, hF])
          · have hsel := walkSel_congr cfg pubEnv op hK
            cases k with
            | jnz c T F => exact absurd rfl (hne c T F)
            | _ => exact hsel
    | roAddr _ k | fnAddr _ k | store _ _ k | call _ _ _ k _ | callTable _ _ _ _ k
    | callInd _ _ _ k =>
      dsimp only [optPublicWalk.go]; rw [hrec _ _ k _ (Nat.lt_succ_self _)]
    | load t a k =>
      dsimp only [optPublicWalk.go]
      have hK := hrec (false :: markArgPublic pubEnv a) blkPub k plan.seqK (Nat.lt_succ_self _)
      cases cfg.ctScan
      · simp only [Bool.false_eq_true, ↓reduceIte, hK]
      · simp only [↓reduceIte]
        cases matchCtScanRoot? prof pubEnv t a k plan with
        | none => simp only [hK]
        | some sr =>
          rcases sr with ⟨_, _, pubF, planF, _, ⟨kF, hlt⟩⟩
          simp only [hK, hrec pubF blkPub kF planF (Nat.lt_succ_of_lt hlt)]
    | stackalloc _ _ _ body k =>
      dsimp only [optPublicWalk.go]
      rw [hrec _ _ body _ (Nat.lt_succ_of_le (Nat.le_add_right _ _)),
          hrec _ _ k _ (Nat.lt_succ_of_le (Nat.le_add_left _ _))]
    | jnz _ t e =>
      dsimp only [optPublicWalk.go]
      rw [hrec _ _ t _ (Nat.lt_succ_of_le (Nat.le_add_right _ _)),
          hrec _ _ e _ (Nat.lt_succ_of_le (Nat.le_add_left _ _))]
    | jump _ _ | ret _ | exit _ _ | hlt => rfl
    | group bodies k =>
      rename_i sig; dsimp only [optPublicWalk.go]
      have hK := hrec pubEnv (pushTypes (unpackGroupPlan sig plan).1 blkPub) k
        (unpackGroupPlan sig plan).2.2 (Nat.lt_succ_of_le (Nat.le_add_left _ _))
      have hB := optPublicWalk_goBlks_congr pubEnv (bound := nodeCountTBlocks bodies)
        (fun pe b bp hb => hrec pe (pushTypes (unpackGroupPlan sig plan).1 blkPub) b bp
          (Nat.lt_succ_of_le (Nat.le_trans hb (Nat.le_add_right _ _))))
        bodies (Nat.le_refl _) (unpackGroupPlan sig plan).1 (unpackGroupPlan sig plan).2.1
      rw [hB, hK]
private theorem optPublicWalk_step (prof : DoitProfile) (cfg : OptPublicCfg)
    (pubEnv : List Bool) (blkPub : List (List Bool)) {rs : List Ty}
    (tf : TFlat rs) (plan : PubPlan) :
    optPublicWalk prof cfg pubEnv blkPub tf plan =
      optPublicWalk.go prof cfg (nodeCountTFlat tf + 1) pubEnv blkPub tf plan :=
  optPublicWalk_go_eq prof cfg (nodeCountTFlat tf) (nodeCountTFlat tf + 1)
    pubEnv blkPub tf plan (Nat.le_refl _) (Nat.le_succ _)
private theorem optPublicWalk_go_of_le (prof : DoitProfile) (cfg : OptPublicCfg) {rs : List Ty}
    {f : Nat} (pubEnv : List Bool) (blkPub : List (List Bool)) (tf : TFlat rs) (plan : PubPlan)
    (h : nodeCountTFlat tf ≤ f) :
    optPublicWalk.go prof cfg f pubEnv blkPub tf plan =
      optPublicWalk prof cfg pubEnv blkPub tf plan :=
  optPublicWalk_go_eq prof cfg f (nodeCountTFlat tf) pubEnv blkPub tf plan h (Nat.le_refl _)
private theorem optPublicWalk_let_eq (prof : DoitProfile) (cfg : OptPublicCfg)
    (pubEnv : List Bool) (blkPub : List (List Bool)) {rs ts : List Ty}
    (op : Op K ts) (k : TFlat rs) (plan : PubPlan) :
    optPublicWalk prof cfg pubEnv blkPub (.let_ op k) plan =
      optPublicWalkLetRest prof cfg pubEnv blkPub op k plan := by
  rw [optPublicWalk_step]
  dsimp only [optPublicWalk.go, optPublicWalkLetRest, optPublicWalkSelectOrDefault]
  have hK := optPublicWalk_go_of_le prof cfg (f := nodeCountTFlat (.let_ op k))
    (stepLetPub pubEnv op) blkPub k plan.seqK (Nat.le_succ _)
  cases cfg.boolShortcircuit
  · simp only [Bool.false_eq_true, ↓reduceIte, hK]
  · simp only [↓reduceIte]
    cases matchBoolOrAndCode op.code op.args with
    | none => simp only [hK]
    | some p =>
      rcases p with ⟨_, a, b, _⟩
      rcases tflat_jnz_or k with ⟨c, T, F, rfl⟩ | hne
      · dsimp only
        have hT := optPublicWalk_go_of_le prof cfg (f := nodeCountTFlat (.let_ op (.jnz c T F)))
          (true :: pubEnv) blkPub T plan.seqK.branchT
          (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans (Nat.le_succ _) (Nat.le_succ _)))
        have hF := optPublicWalk_go_of_le prof cfg (f := nodeCountTFlat (.let_ op (.jnz c T F)))
          (true :: pubEnv) blkPub F plan.seqK.branchE
          (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_trans (Nat.le_succ _) (Nat.le_succ _)))
        cases argEq c (.var 0) <;>
          (cases pickPublicFirstBool? pubEnv a b <;> simp only [hK, hT, hF])
      · have hsel := walkSel_congr cfg pubEnv op hK
        cases k with
        | jnz c T F => exact absurd rfl (hne c T F)
        | _ => exact hsel
private theorem mapLeak_call_lift {Γ : WpEnvG LeakTrace} (hΓ : Γ.CtWf)
    (σCal : Sym → LeakTrace → LeakTrace) (f : Sym) {as_cal bs : List Ty}
    (vs : Tup Val as_cal) (m : Mem 64) (tr_s tr_t : LeakTrace)
    (P : PostG LeakTrace bs) (E : XPostG LeakTrace)
    (hsp : Γ.call f as_cal bs vs m tr_s P E) :
    (Γ.mapLeak σCal).call f as_cal bs vs m tr_t
      (fun r m₁ w => ∃ Δ, w = tr_t ++ σCal f Δ ∧ IsRetTrace Δ ∧ P r m₁ (tr_s ++ Δ))
      (fun g cs ys m₁ w => ∃ Δ, w = tr_t ++ σCal f Δ ∧ IsExitTrace Δ ∧ E g cs ys m₁ (tr_s ++ Δ)) :=
  hΓ.mono f as_cal bs vs m [] _ _ _ _
    (fun _ _ Δ ⟨hr, hp⟩ => ⟨Δ, rfl, hr, hp⟩) (fun _ _ _ _ Δ ⟨he, hx⟩ => ⟨Δ, rfl, he, hx⟩)
    (hΓ.balanced f as_cal bs vs m _ _
      ((hΓ.shiftInv f as_cal bs vs m tr_s [] P E).mp (by simpa using hsp)))
private theorem sim_optPublicWalk_fuel (prof : DoitProfile) (cfg : OptPublicCfg)
    (σCal : Sym → LeakTrace → LeakTrace) {Γ : WpEnvG LeakTrace} (hΓ : Γ.CtWf) {rs : List Ty}
    (R : LeakTrace → LeakTrace → Prop) :
    ∀ (fuel : Nat), SimIH (rs := rs) prof cfg σCal Γ R fuel := by
  intro fuel; induction fuel with
  | zero =>
    intro _ _ tf hfuel
    exact False.elim (Nat.not_lt_zero _ (Nat.lt_of_lt_of_le (nodeCountTFlat_pos tf) hfuel))
  | succ fuel ih =>
    intro Q X tf hfuel plan pubEnv blkPub hchk vs pv hm benv ls₁ ls₂ hls m tr_src tr_tgt hcbs hw
    let ih0 := ih Q X
    have hsub : ∀ pe bp (sub : TFlat rs) pl, nodeCountTFlat sub ≤ nodeCountTFlat tf →
        optPublicWalk.go prof cfg (nodeCountTFlat tf) pe bp sub pl =
        optPublicWalk prof cfg pe bp sub pl := fun pe bp sub pl h =>
      optPublicWalk_go_of_le prof cfg pe bp sub pl h
    cases tf with
    | let_ op k =>
      have hbK : nodeCountTFlat k ≤ fuel := Nat.le_of_succ_le_succ hfuel
      rw [optPublicWalk_let_eq]
      exact sim_optPublicWalkLetRest prof cfg σCal R Q X ih0 op k hbK plan pubEnv blkPub
        hchk vs pv hm benv ls₁ ls₂ hls m tr_src tr_tgt (fun _ => rfl) hcbs hw
    | roAddr _ _ | fnAddr _ _ => exact False.elim hw
    | load t a k =>
      rw [optPublicWalk_step]; dsimp only [optPublicWalk.go]
      have hbK : nodeCountTFlat k ≤ fuel := Nat.le_of_succ_le_succ hfuel
      rw [hsub (false :: markArgPublic pubEnv a) blkPub k plan.seqK (Nat.le_succ _)]
      have hchkK : checkPubTFlat (false :: markArgPublic pubEnv a) blkPub k plan.seqK = true := hchk
      have defLoad := fun hEq => sim_load_default prof cfg σCal ih0 hbK hchkK hm hls hEq hcbs hw
      by_cases hcs : cfg.ctScan = true
      · simp only [hcs, ↓reduceIte]
        cases hmS : matchCtScanRoot? prof pubEnv t a k plan with
        | none =>
          exact defLoad fun _ _ => by
            dsimp only [stepLoadOptSim]; simp only [hcs, hmS, beq_self_eq_true, ↓reduceIte]
        | some scanRes =>
          rcases scanRes with ⟨idx, numEntries, pubFinal, planFinal, fullStep, ⟨kFinal, hlt⟩⟩
          dsimp only
          have hbF : nodeCountTFlat kFinal ≤ fuel := Nat.le_trans (Nat.le_of_lt hlt) hbK
          rw [hsub pubFinal blkPub kFinal planFinal
            (Nat.le_trans (Nat.le_of_lt hlt) (Nat.le_succ _))]
          let kFinal' := optPublicWalk prof cfg pubFinal blkPub kFinal planFinal
          let dropK := 4 * (numEntries - 1)
          by_cases hno : noVarRangeTFlat 1 dropK kFinal' = true
          · simp only [kFinal', dropK, hno, ↓reduceIte]
            obtain ⟨vBase, vIdx, accEnd, midEnd, pvEnd, evsAll, hdb, hdi, hevi,
                _, hle65, hmid, hchkF, hmF, hfull, hload, hwF⟩ :=
              matchCtScanRoot?_wpCt prof Γ hmS hchk hm hw
            dsimp only at hchkF hwF
            refine emitIndexedLoad_wpCt prof (Γ.mapLeak σCal) Q X t a idx numEntries
              (collapseTFlat 1 dropK kFinal') vs ls₂ hdb hdi hle65 m tr_tgt hload ?_
            dsimp only
            let effBv := if vIdx.val.ult (BitVec.ofNat 64 numEntries) then vIdx.val else 0#64
            let adr := vBase.val + effBv * BitVec.ofNat 64 t.bytes
            have hcol :
                denote Val (ContG LeakTrace) (collapseTFlat 1 (4 * (numEntries - 1)) kFinal')
                  (⟨t, accEnd⟩ :: vs) ls₂ =
                denote Val (ContG LeakTrace) kFinal' (⟨t, accEnd⟩ :: (midEnd ++ vs)) ls₂ := by
              have hc := denote_collapseTFlat Val (ContG LeakTrace)
                [⟨t, accEnd⟩] midEnd vs ls₂ kFinal' (by simpa [hmid, dropK] using hno)
              simpa only [List.length, Nat.zero_add, List.cons_append, List.nil_append, hmid]
                using hc
            change wpGen (ObsSem.ctDefault prof) (Γ.mapLeak σCal) Q X
              (denote Val (ContG LeakTrace) (collapseTFlat 1 (4 * (numEntries - 1)) kFinal')
                (⟨t, accEnd⟩ :: vs) ls₂) m (tr_tgt ++ [.load t adr])
            rw [hcol]
            exact ih0 kFinal hbF planFinal pubFinal blkPub hchkF _ pvEnd hmF benv ls₁ ls₂ hls m
              (tr_src ++ evsAll) (tr_tgt ++ [.load t adr])
              (hcbs.step evsAll [.load t adr] fun Δ_rem _ hsim => .load
                (by dsimp only [stepLoadOptSim]
                    simp only [hcs, hmS, kFinal', dropK, hno, hevi, hfull Δ_rem, ↓reduceIte]
                    rfl) hsim) hwF
          · have hnof := Bool.eq_false_iff.mpr hno
            simp only [kFinal', dropK, hnof, Bool.false_eq_true, ↓reduceIte]
            exact defLoad fun _ _ => by
              dsimp only [stepLoadOptSim]
              simp only [hcs, hmS, kFinal', dropK, hnof, Bool.false_eq_true,
                beq_self_eq_true, ↓reduceIte]
      · have hcsf := Bool.eq_false_iff.mpr hcs
        simp only [hcsf, Bool.false_eq_true, ↓reduceIte]
        exact defLoad fun _ _ => by
          dsimp only [stepLoadOptSim]
          simp only [hcsf, Bool.false_eq_true, beq_self_eq_true, ↓reduceIte]
    | store v a k =>
      rw [optPublicWalk_step]; dsimp only [optPublicWalk.go]
      rw [hsub _ blkPub k plan.seqK (Nat.le_succ _)]
      have hbK : nodeCountTFlat k ≤ fuel := Nat.le_of_succ_le_succ hfuel
      rw [denote_store_eq] at hw ⊢
      cases hdv : denoteArg vs v with
      | none => rw [hdv] at hw; exact False.elim hw
      | some _ =>
        rw [hdv] at hw
        cases hda : denoteArg vs a with
        | none => rw [hda] at hw; exact False.elim hw
        | some a' =>
          rw [hda] at hw; rcases hw with ⟨hok, hk⟩
          change wpGen (ObsSem.ctDefault prof) Γ (PostOf R Q) (XPostOf R X) _ _
            (tr_src ++ [.store _ a'.val]) at hk
          have hchkK : checkPubTFlat (markArgPublic pubEnv a) blkPub k plan.seqK = true := hchk
          refine ⟨hok, ?_⟩
          change wpGen (ObsSem.ctDefault prof) _ _ _ _ _ (tr_tgt ++ [.store _ a'.val])
          exact ih0 k hbK plan.seqK (markArgPublic pubEnv a) blkPub hchkK vs
            (markArgPubVal pv a a'.val) (hm.markArg hda) benv ls₁ ls₂ hls _
            (tr_src ++ [.store _ a'.val]) (tr_tgt ++ [.store _ a'.val])
            (hcbs.step [.store _ a'.val] [.store _ a'.val] fun _ _ => .store) hk
    | call f bs args k hint =>
      rename_i as_cal; rw [optPublicWalk_step]; dsimp only [optPublicWalk.go]
      rw [hsub _ blkPub k plan.seqK (Nat.le_succ _)]
      have hbK : nodeCountTFlat k ≤ fuel := Nat.le_of_succ_le_succ hfuel
      rw [denote_call_eq] at hw ⊢
      cases hda : denoteArgs vs args with
      | none => rw [hda] at hw; exact False.elim hw
      | some args' =>
        rw [hda] at hw; dsimp only [wpGen, ObsSem.ctDefault] at hw ⊢
        rcases hw with ⟨P, E, hsp, hk, hex⟩
        refine ⟨_, _, mapLeak_call_lift hΓ σCal f (vals args') m _ _ P E hsp, ?_, ?_⟩
        · rintro r_cal m₁ _ ⟨Δ_cal, rfl, hretCal, hp⟩
          simp only [List.append_assoc, List.singleton_append] at hp ⊢
          exact ih0 k hbK plan.seqK (pushRepeatedBool bs false pubEnv) blkPub hchk
            (pushTup r_cal vs) (pushNonePubVals bs pv) (hm.pushNone bs r_cal) benv ls₁ ls₂ hls m₁
            (tr_src ++ (.call f :: Δ_cal)) (tr_tgt ++ (.call f :: σCal f Δ_cal))
            (hcbs.step (.call f :: Δ_cal) (.call f :: σCal f Δ_cal) fun Δ_k _ hsim =>
              .callRet (splitAtMatchingRet_retTrace hretCal Δ_k) hsim) (hk r_cal m₁ _ hp)
        · rintro g cs ys m₁ _ ⟨Δ_cal, rfl, hexCal, he⟩
          have hx₀ := hex g cs ys m₁ _ he
          simp only [List.append_assoc, List.singleton_append] at hx₀ ⊢
          exact hx₀ _ (hcbs _ _ (.callExit (splitAtMatchingRet_exitTrace hexCal)))
    | callTable tbl bs idx args k =>
      rename_i as_cal; rw [optPublicWalk_step]; dsimp only [optPublicWalk.go]
      rw [hsub _ blkPub k plan.seqK (Nat.le_succ _)]
      have hbK : nodeCountTFlat k ≤ fuel := Nat.le_of_succ_le_succ hfuel
      rw [denote_callTable_eq] at hw ⊢
      cases hdi : denoteArg vs idx with
      | none => rw [hdi] at hw; exact False.elim hw
      | some idx' =>
        cases hda : denoteArgs vs args with
        | none => rw [hdi, hda] at hw; exact False.elim hw
        | some args' =>
          rw [hdi, hda] at hw; dsimp only [wpGen, ObsSem.ctDefault] at hw ⊢
          rcases hw with ⟨f, hf, P, E, hsp, hk, hex⟩
          refine ⟨f, hf, _, _, mapLeak_call_lift hΓ σCal f (vals args') m _ _ P E hsp, ?_, ?_⟩
          · rintro r_cal m₁ _ ⟨Δ_cal, rfl, hretCal, hp⟩
            simp only [List.append_assoc, List.cons_append, List.nil_append] at hp ⊢
            exact ih0 k hbK plan.seqK (pushRepeatedBool bs false pubEnv) blkPub hchk
              (pushTup r_cal vs) (pushNonePubVals bs pv) (hm.pushNone bs r_cal) benv ls₁ ls₂ hls m₁
              (tr_src ++ (.callTable tbl.name idx'.val :: .call f :: Δ_cal))
              (tr_tgt ++ (.callTable tbl.name idx'.val :: .call f :: σCal f Δ_cal))
              (hcbs.step (.callTable tbl.name idx'.val :: .call f :: Δ_cal)
                (.callTable tbl.name idx'.val :: .call f :: σCal f Δ_cal) fun Δ_k _ hsim =>
                .callTableRet (splitAtMatchingRet_retTrace hretCal Δ_k) hsim) (hk r_cal m₁ _ hp)
          · rintro g cs ys m₁ _ ⟨Δ_cal, rfl, hexCal, he⟩
            have hx₀ := hex g cs ys m₁ _ he
            simp only [List.append_assoc, List.cons_append, List.nil_append] at hx₀ ⊢
            exact hx₀ _ (hcbs _ _ (.callTableExit (splitAtMatchingRet_exitTrace hexCal)))
    | callInd fn _ args _ =>
      dsimp only [denote] at hw
      cases hf : denoteArg vs fn <;> cases ha : denoteArgs vs args <;>
        simp only [hf, ha] at hw <;> exact False.elim hw
    | stackalloc sz al ts body k =>
      rw [optPublicWalk_step]; dsimp only [optPublicWalk.go]
      rw [hsub _ _ body _ (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_succ _)),
          hsub _ _ k _ (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_succ _))]
      have hbB : nodeCountTFlat body ≤ fuel :=
        Nat.le_trans (Nat.le_add_right _ _) (Nat.le_of_succ_le_succ hfuel)
      have hbK : nodeCountTFlat k ≤ fuel :=
        Nat.le_trans (Nat.le_add_left _ _) (Nat.le_of_succ_le_succ hfuel)
      have hchkP : checkPubTFlat (false :: pubEnv) [[]] body plan.branchT = true ∧
          checkPubTFlat (pushRepeatedBool ts false pubEnv) blkPub k plan.branchE = true :=
        Bool.and_eq_true _ _ |>.mp (hchk)
      dsimp only [denote, wpGen, ObsSem.ctDefault] at hw ⊢
      refine ⟨hw.1, fun p bs hal hlen m_all hm_all done₂ hdone₂ => ?_⟩
      let benvB : BlockSyntaxEnv rs := .done ts k plan.branchE pubEnv blkPub pv benv
      let done₁ : ContG LeakTrace ts := fun res m_out tr_b =>
        ∀ (pvIn : PubValEnv), EnvMatchesPub (pushMask ts [] pubEnv) pvIn (pushTup res vs) →
          OptOblig prof cfg σCal R (pushMask ts [] pubEnv) blkPub k plan.branchE
            pvIn benv tr_b (done₂ res m_out)
      have hlsB : OptLabelInv prof cfg σCal R benvB [[]] [⟨ts, done₁⟩] [⟨ts, done₂⟩] :=
        .done hm fun _ _ _ hd pvIn hmIn => hd pvIn hmIn
      have hdone₁ : ∀ res m_out tr_b,
          (∃ m', (Std.ExtHashMap.sep (Eq m') (region p sz)) m_out ∧
            wpGen (ObsSem.ctDefault prof) Γ (PostOf R Q) (XPostOf R X)
              (denote Val (ContG LeakTrace) k (pushTup res vs) ls₁) m' tr_b) →
          done₁ res m_out tr_b := by
        intro res m_out tr_b ⟨m', hm', hwk⟩ pvIn hmIn tr_bt hcbsK
        rw [pushMask_nil] at hmIn hcbsK
        exact hdone₂ res m_out tr_bt ⟨m', hm',
          ih Q X k hbK plan.branchE (pushRepeatedBool ts false pubEnv) blkPub hchkP.2
            (pushTup res vs) pvIn hmIn benv ls₁ ls₂ hls m' tr_b tr_bt hcbsK hwk⟩
      exact ih
        (fun r m_out w => ∃ m', (Std.ExtHashMap.sep (Eq m') (region p sz)) m_out ∧ Q r m' w)
        (fun g cs ys m_out w =>
          (Std.ExtHashMap.sep (fun m' => X g cs ys m' w) (region p sz)) m_out)
        body hbB plan.branchT (false :: pubEnv) [[]] hchkP.1 (⟨i64, p⟩ :: vs) (none :: pv)
        (.consFalse hm) benvB [⟨ts, done₁⟩] [⟨ts, done₂⟩] hlsB m_all tr_src tr_tgt
        (hcbs.step00 fun _ _ => .stackalloc)
        (wpGen_mono (ObsSem.ctDefault_mono prof) Γ
          (fun _ _ _ ⟨m', hm', hq⟩ w₂ hr => ⟨m', hm', hq w₂ hr⟩)
          (fun _ _ _ _ _ hsep w₂ hr =>
            Std.ExtHashMap.sep_mono (fun _ hx => hx w₂ hr) (fun _ h => h) hsep)
          _ m_all tr_src (hw.2 p bs hal hlen m_all hm_all done₁ hdone₁))
    | jnz c t e =>
      rw [optPublicWalk_step]; dsimp only [optPublicWalk.go]
      rw [hsub _ _ t _ (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_succ _)),
          hsub _ _ e _ (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_succ _))]
      have hbT : nodeCountTFlat t ≤ fuel :=
        Nat.le_trans (Nat.le_add_right _ _) (Nat.le_of_succ_le_succ hfuel)
      have hbE : nodeCountTFlat e ≤ fuel :=
        Nat.le_trans (Nat.le_add_left _ _) (Nat.le_of_succ_le_succ hfuel)
      rw [denote_jnz_eq] at hw ⊢
      cases hdc : denoteArg vs c with
      | none => rw [hdc] at hw; exact False.elim hw
      | some c' =>
        rw [hdc] at hw
        have hchkPair : checkPubTFlat (markArgPublic pubEnv c) blkPub t plan.branchT = true ∧
            checkPubTFlat (markArgPublic pubEnv c) blkPub e plan.branchE = true :=
          Bool.and_eq_true _ _ |>.mp (hchk)
        refine ⟨fun hc1 => ?_, fun hc0 => ?_⟩
        · have hmc : EnvMatchesPub (markArgPublic pubEnv c) (markArgPubVal pv c true) vs := by
            simpa [hc1] using hm.markArg hdc
          have hw1 := hw.1 hc1; rw [hc1] at hw1 ⊢
          exact ih0 t hbT plan.branchT (markArgPublic pubEnv c) blkPub hchkPair.1 vs _ hmc
            benv ls₁ ls₂ hls m (tr_src ++ [.branch true]) (tr_tgt ++ [.branch true])
            (hcbs.step [.branch true] [.branch true] fun _ _ => .jnzTrue) hw1
        · have hmc : EnvMatchesPub (markArgPublic pubEnv c) (markArgPubVal pv c false) vs := by
            simpa [hc0] using hm.markArg hdc
          have hw2 := hw.2 hc0; rw [hc0] at hw2 ⊢
          exact ih0 e hbE plan.branchE (markArgPublic pubEnv c) blkPub hchkPair.2 vs _ hmc
            benv ls₁ ls₂ hls m (tr_src ++ [.branch false]) (tr_tgt ++ [.branch false])
            (hcbs.step [.branch false] [.branch false] fun _ _ => .jnzFalse) hw2
    | jump j args =>
      rename_i ts; rw [optPublicWalk_step]; dsimp only [optPublicWalk.go]
      rw [denote_jump_eq] at hw ⊢
      cases hl₁ : lookupL ls₁ ts j with
      | none => rw [hl₁] at hw; exact False.elim hw
      | some J₁ =>
      rw [hl₁] at hw
      cases hda : denoteArgs vs args with
      | none => rw [hda] at hw; exact False.elim hw
      | some args' =>
      rw [hda] at hw
      obtain ⟨J₂, body, bPlan, bMask, pAmb, bpGrp, pvA, vsA, benvG, hl₂, hres, hmask, hmA, hstep⟩ :=
        hls.resolve j hl₁
      rw [hl₂]; dsimp only [wpGen, ObsSem.ctDefault] at hw ⊢
      exact hstep (vals args') m tr_src hw (pushJumpPubVals pv args bMask pvA)
        (hm.pushJump bMask hmA (by dsimp only [checkPubTFlat] at hchk; rwa [← hmask] at hchk) hda)
        tr_tgt (hcbs.step00 fun _ _ => .jump hres)
    | ret vsRet =>
      rw [optPublicWalk_step]; dsimp only [optPublicWalk.go]; rw [denote_ret_eq] at hw ⊢
      cases hda : denoteArgs vs vsRet with
      | none => rw [hda] at hw; exact False.elim hw
      | some _ =>
      rw [hda] at hw; exact hw _ (hcbs [.retFn] [.retFn] .ret)
    | exit f args =>
      rw [optPublicWalk_step]; dsimp only [optPublicWalk.go]; rw [denote_exit_eq] at hw ⊢
      cases hda : denoteArgs vs args with
      | none => rw [hda] at hw; exact False.elim hw
      | some _ =>
      rw [hda] at hw; exact hw _ (hcbs [.exitFn f] [.exitFn f] .exit)
    | hlt => rw [optPublicWalk_step]; dsimp only [optPublicWalk.go]; exact hw
    | group bodies k =>
      rename_i sig; rw [optPublicWalk_step]; dsimp only [optPublicWalk.go]
      rw [optPublicWalk_goBlks_eq prof cfg pubEnv _ (bound := nodeCountTBlocks bodies)
        (fun pe b bp hb => hsub pe _ b bp
          (Nat.le_trans hb (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_succ _))))
        bodies (Nat.le_refl _), hsub _ _ k _ (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_succ _))]
      have hbB : nodeCountTBlocks bodies ≤ fuel :=
        Nat.le_trans (Nat.le_add_right _ _) (Nat.le_of_succ_le_succ hfuel)
      have hbK : nodeCountTFlat k ≤ fuel :=
        Nat.le_trans (Nat.le_add_left _ _) (Nat.le_of_succ_le_succ hfuel)
      rw [denote_group_eq] at hw ⊢; dsimp only [wpGen] at hw ⊢
      intro Js₂ hcl₂
      have hv := unpackGroupPlan_valid (hchk)
      let masks := (unpackGroupPlan sig plan).1
      let bsPlan := (unpackGroupPlan sig plan).2.1
      let kPlan := (unpackGroupPlan sig plan).2.2
      let grpLayer : GroupLayer rs := ⟨sig, bodies, bsPlan, masks, pubEnv, blkPub, pv⟩
      let Js₁ := buildGroupJs₁ (OptOblig prof cfg σCal R)
        pubEnv (pushTypes masks blkPub) vs (.cons grpLayer benv) bodies bsPlan masks Js₂
      have hls' : OptLabelInv prof cfg σCal R (.cons grpLayer benv)
          (pushTypes masks blkPub) (pushTup Js₁ ls₁) (pushTup Js₂ ls₂) :=
        .layer hv.1 hv.2.1 hm
          (buildGroupJs₁_lookup (OptOblig prof cfg σCal R)
            pubEnv (pushTypes masks blkPub) vs (.cons grpLayer benv) bodies bsPlan masks Js₂) hls
      have hcl₁ := sim_optPublicWalkBlocks prof cfg σCal R Q X ih0
        pubEnv (pushTypes masks blkPub) vs (.cons grpLayer benv)
        (pushTup Js₁ ls₁) (pushTup Js₂ ls₂) hls' bodies hbB bsPlan masks Js₂ hv.1 hv.2.1 hcl₂
      exact ih0 k hbK kPlan pubEnv (pushTypes masks blkPub) hv.2.2 vs pv hm
        (.cons grpLayer benv) (pushTup Js₁ ls₁) (pushTup Js₂ ls₂) hls' m tr_src tr_tgt
        (hcbs.step00 fun _ _ => .group) (hw Js₁ hcl₁)

/-! ## 6. Exported `.Wf` and `PassLeakRefines` Theorems for All 4 Passes & `OptPublic` -/
theorem optPublicWith_wf (prof : DoitProfile) (cfg : OptPublicCfg)
    {as rs : List Ty} (f : Func as rs) : (optPublicWith prof cfg f).Wf :=
  Func.wf_of_denote (optPublicFlatWith prof cfg as (reifyFunc f)) rfl
theorem optPublicWith_passLeakRefines (prof : DoitProfile) (cfg : OptPublicCfg) :
    PassLeakRefines prof (optPublicWith prof cfg) := by
  refine PassLeakRefines.ofRel (fun {as rs} f hf σCal => ?_)
  let tf := reifyFunc f
  let plan := inferPublicPlan as tf
  refine ⟨SimSuffix prof cfg σCal (initPubEnv as) [] tf plan (initPubValEnv as) .nil,
    fun _ _ _ h₁ h₂ => SimSuffix.unique h₁ h₂, fun Γ hΓ xs m tr₀ Q X hsrc => ?_⟩
  rw [← Func.renorm_wpCt_iff prof hf] at hsrc
  let R : LeakTrace → LeakTrace → Prop := fun w₁ w₂ =>
    ∃ Δ_tgt, w₂ = tr₀ ++ Δ_tgt ∧
      SimSuffix prof cfg σCal (initPubEnv as) [] tf plan (initPubValEnv as) .nil w₁ Δ_tgt
  have hsrc' : wpGen (ObsSem.ctDefault prof) Γ (PostOf R Q) (XPostOf R X)
      (denote Val (ContG LeakTrace) tf (pushTup xs []) []) m [] :=
    wpGen_mono (ObsSem.ctDefault_mono prof) Γ
      (fun _ _ _ hq _ ⟨_, heq, hsim⟩ => heq ▸ hq _ hsim)
      (fun _ _ _ _ _ hx _ ⟨_, heq, hsim⟩ => heq ▸ hx _ hsim) _ m [] hsrc
  exact sim_optPublicWalk_fuel prof cfg σCal hΓ R (nodeCountTFlat tf) Q X tf (Nat.le_refl _)
    plan (initPubEnv as) [] (inferPublicPlan_valid as tf) (pushTup xs []) (initPubValEnv as)
    (EnvMatchesPub.init as xs) .nil [] [] .nil m [] tr₀
    (fun _ Δ_tgt hsim => ⟨Δ_tgt, rfl, hsim⟩) hsrc'
theorem selectToBranchPublic_wf (prof : DoitProfile := .portable) {as rs : List Ty}
    (f : Func as rs) : (selectToBranchPublic prof f).Wf := optPublicWith_wf prof _ f
theorem selectToBranchPublic_passLeakRefines (prof : DoitProfile := .portable) :
    PassLeakRefines prof (selectToBranchPublic prof) := optPublicWith_passLeakRefines prof _
theorem boolShortcircuitPublic_wf (prof : DoitProfile := .portable) {as rs : List Ty}
    (f : Func as rs) : (boolShortcircuitPublic prof f).Wf := optPublicWith_wf prof _ f
theorem boolShortcircuitPublic_passLeakRefines (prof : DoitProfile := .portable) :
    PassLeakRefines prof (boolShortcircuitPublic prof) := optPublicWith_passLeakRefines prof _
theorem ctScanToIndexedLoadPublic_wf (prof : DoitProfile := .portable) {as rs : List Ty}
    (f : Func as rs) : (ctScanToIndexedLoadPublic prof f).Wf := optPublicWith_wf prof _ f
theorem ctScanToIndexedLoadPublic_passLeakRefines (prof : DoitProfile := .portable) :
    PassLeakRefines prof (ctScanToIndexedLoadPublic prof) := optPublicWith_passLeakRefines prof _
theorem OptPublic_wf (prof : DoitProfile := .portable) {as rs : List Ty}
    (f : Func as rs) : (OptPublic prof f).Wf := boolShortcircuitPublic_wf prof _

/-- **Headline Theorem (`OptPublic_passLeakRefines`)**: the full composed `OptPublic`
(`Func.optPublic`) non-CT public-optimization pipeline satisfies `PassLeakRefines` (`<= std3`). -/
theorem OptPublic_passLeakRefines (prof : DoitProfile := .portable) :
    PassLeakRefines prof (OptPublic prof) :=
  PassLeakRefines.comp
    (fun f _ => selectToBranchPublic_wf prof (ctScanToIndexedLoadPublic prof f))
    (PassLeakRefines.comp
      (fun f _ => ctScanToIndexedLoadPublic_wf prof f)
      (ctScanToIndexedLoadPublic_passLeakRefines prof)
      (selectToBranchPublic_passLeakRefines prof))
    (boolShortcircuitPublic_passLeakRefines prof)

end LeanQbe.T.CT

namespace LeanQbe.T

open LeanQbe.T.CT
theorem Func.selectToBranchPublic_wf (prof : DoitProfile := .portable) {as rs : List Ty}
    (f : Func as rs) : (f.selectToBranchPublic prof).Wf := CT.selectToBranchPublic_wf prof f
theorem Func.selectToBranchPublic_passLeakRefines (prof : DoitProfile := .portable) :
    PassLeakRefines prof (Func.selectToBranchPublic prof) :=
  CT.selectToBranchPublic_passLeakRefines prof
theorem Func.boolShortcircuitPublic_wf (prof : DoitProfile := .portable) {as rs : List Ty}
    (f : Func as rs) : (f.boolShortcircuitPublic prof).Wf := CT.boolShortcircuitPublic_wf prof f
theorem Func.boolShortcircuitPublic_passLeakRefines (prof : DoitProfile := .portable) :
    PassLeakRefines prof (Func.boolShortcircuitPublic prof) :=
  CT.boolShortcircuitPublic_passLeakRefines prof
theorem Func.ctScanToIndexedLoadPublic_wf (prof : DoitProfile := .portable) {as rs : List Ty}
    (f : Func as rs) : (f.ctScanToIndexedLoadPublic prof).Wf :=
  CT.ctScanToIndexedLoadPublic_wf prof f
theorem Func.ctScanToIndexedLoadPublic_passLeakRefines (prof : DoitProfile := .portable) :
    PassLeakRefines prof (Func.ctScanToIndexedLoadPublic prof) :=
  LeanQbe.T.CT.ctScanToIndexedLoadPublic_passLeakRefines prof
theorem Func.optPublic_wf (prof : DoitProfile := .portable) {as rs : List Ty}
    (f : Func as rs) : (f.optPublic prof).Wf := OptPublic_wf prof f
theorem Func.optPublic_passLeakRefines (prof : DoitProfile := .portable) :
    PassLeakRefines prof (Func.optPublic prof) := LeanQbe.T.CT.OptPublic_passLeakRefines prof
end LeanQbe.T
end
