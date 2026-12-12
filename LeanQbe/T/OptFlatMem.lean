module

public import LeanQbe.T.Flat
public import LeanQbe.T.OptFlatPlanKit
public import LeanQbe.T.Trie
public import LeanQbe.T.MemLoad
public import LeanQbe.T.AssumeBits
public import LeanQbe.T.DivConst

/-!
# First-Order `Trie`-Env Memory & Known-Bits Passes (`OptFlatMem`)

Native `Trie`-env `TFlat → TFlat` implementations matching `Func.memLoad`, `Func.assumeBits`,
and full `Func.divConst` (`memLoadFlat`, `assumeBitsFlat`, `divConstFlat`) without intermediate
PHOAS closures or de Bruijn index shifting:

* `OptFlatMem.memLoadFlat`: two-pass `TFlat` lexical load CSE and store-to-load forwarding
  (`analyzeMemFlat` + `memLoadSweepFlat`).
* `OptFlatMem.assumeBitsFlat`: `TFlat` known-bits and branch-implied simplification reusing
  `Op.abLet` / `ABVal`.
* `OptFlatMem.divConstFlat`: `O(N)` `hasDivRem` fast-path + full `TFlat` constant
  division/remainder lowering (`emit{U,S}{Div,Rem}ConstPlan`) supporting `d = 1`, power-of-two
  shifts, and Granlund-Montgomery certificates.
-/

set_option autoImplicit false

@[expose] public section

namespace LeanQbe.T
namespace OptFlatMem

open OptFlatPlanKit

/-! ## 1. Native `TFlat` `memLoadFlat` (Phase 1 `analyzeMemFlat` + Phase 2 `memLoadSweepFlat`) -/

/-- Convert a de Bruijn index operand at depth `next` into its `FKey` level. -/
abbrev lvlArg (next : Nat) {t : Ty} : Arg K t → FKey t := levelArg next

/-- Convert a tuple of de Bruijn index operands at depth `next` into `FKey` levels. -/
abbrev lvlArgs (next : Nat) : {ts : List Ty} → Tup (Arg K) ts → Tup FKey ts := levelArgs next

mutual
/-- Phase 1 of `memLoadFlat`: compute conservative `MemSumTree` directly over `TFlat`. -/
def analyzeMemFlat {rs : List Ty} (next nl : Nat) (baseOff : BaseOffMap)
    (immCache : List SymImmEntry) :
    TFlat rs → MemSummary × Trie ReachTarget × MemSumTree
  | .let_ (ts := ts) op k =>
    let baseOff' := stepBaseOff next baseOff op.code (lvlArgs next op.args)
    let (s, r, kt) := analyzeMemFlat (next + ts.length) nl baseOff' immCache k
    (s, r, .node1 kt)
  | .roAddr _ k | .fnAddr _ k | .load _ _ k =>
    let (s, r, kt) := analyzeMemFlat (next + 1) nl baseOff immCache k
    (s, r, .node1 kt)
  | .store (t := t) v a k =>
    let ak := resolveKey baseOff (lvlArg next a)
    let immCache' := stepImmStore ak (lvlArg next v) immCache
    let (s, r, kt) := analyzeMemFlat next nl baseOff immCache' k
    let w : WriteSpan := ⟨ak, t.bytes⟩
    (MemSummary.addWrite w s, trieMap (fun rt => { rt with sum := rt.sum.addWrite w }) r, .node1 kt)
  | .call _ bs _ k _ | .callTable _ bs _ _ k | .callInd _ bs _ k =>
    let (_, r, kt) := analyzeMemFlat (next + bs.length) nl baseOff [] k
    (.unknown, trieMap (fun rt => { rt with sum := .unknown }) r, .node1 kt)
  | .stackalloc _ _ ts body k =>
    let (_, _, ktb) := analyzeMemFlat (next + 1) 1 baseOff [] body
    let (_, r, ktk) := analyzeMemFlat (next + ts.length) nl baseOff [] k
    (.unknown, trieMap (fun rt => { rt with sum := .unknown }) r, .node2 ktb ktk)
  | .jnz _ t e =>
    let (st, rt, ktt) := analyzeMemFlat next nl baseOff immCache t
    let (se, re, kte) := analyzeMemFlat next nl baseOff immCache e
    (st.join se, trieMergeWith ReachTarget.join rt re, .node2 ktt kte)
  | .jump j _ => (.empty, (Trie.empty).insert (nl - 1 - j) ⟨.empty, some immCache⟩, .leaf)
  | .ret _ | .exit _ _ | .hlt => (.empty, .empty, .leaf)
  | .group (sig := sig) bodies k =>
    let nl' := nl + sig.length
    let (sb, blockRBs, rawBs) := analyzeMemBFlat next nl' baseOff bodies
    let (sk, rk, kt) := analyzeMemFlat next nl' baseOff immCache k
    let rbAll := blockRBs.foldl (trieMergeWith ReachTarget.join) .empty
    let bsWrapped := wrapGroupBlocks next nl rk rbAll sb sk blockRBs 0 rawBs
    (sb.join sk, combineGroupReach nl sig.length sb sk rbAll rk, .groupNode bsWrapped kt)

/-- Block-list companion of `analyzeMemFlat`. -/
def analyzeMemBFlat {rs : List Ty} (next nl : Nat) (baseOff : BaseOffMap) :
    {sig : List (List Ty)} → TBlocks rs sig →
    MemSummary × List (Trie ReachTarget) × MemSumBlocks
  | _, .nil => (.empty, [], .nil)
  | _, .cons (ts := ts) hd tl =>
    let (sh, rh, kh) := analyzeMemFlat (next + ts.length) nl baseOff [] hd
    let (st, rts, kt) := analyzeMemBFlat next nl baseOff tl
    (sh.join st, rh :: rts, .cons kh kt)
end

/-- Resolve a `TFlat` operand to its `(out, key, low)` triple in `MVal K`. -/
def resolveMVal (inDepth : Nat) (env : Trie ((t : Ty) × MVal K t)) {t : Ty} :
    Arg K t → MVal K t
  | .imm c => ⟨.imm c, .imm c, none⟩
  | .var idx =>
    match lookupEnv inDepth env t idx with
    | some m => m
    | none => ⟨.var 0, .var 0, none⟩

/-- Resolve a `TFlat` operand to `Arg (MVal K) t`. -/
def resolveMArgVal (inDepth : Nat) (env : Trie ((t : Ty) × MVal K t)) {t : Ty} :
    Arg K t → Arg (MVal K) t
  | .imm c => .imm c
  | .var idx =>
    match lookupEnv inDepth env t idx with
    | some m => .var m
    | none => .var ⟨.var 0, .var 0, none⟩

/-- Resolve a tuple of `TFlat` operands to `Tup (Arg (MVal K))`. -/
def resolveMArgVals (inDepth : Nat) (env : Trie ((t : Ty) × MVal K t)) :
    {ts : List Ty} → Tup (Arg K) ts → Tup (Arg (MVal K)) ts
  | [], () => ()
  | _ :: _, (a, as) => (resolveMArgVal inDepth env a, resolveMArgVals inDepth env as)

/-- Resolve and re-index `TFlat` output operands directly at `outDepth`. -/
def resolveMOuts (inDepth outDepth : Nat) (env : Trie ((t : Ty) × MVal K t)) :
    {ts : List Ty} → Tup (Arg K) ts → Tup (Arg K) ts
  | [], () => ()
  | _ :: _, (a, as) =>
    (idxArg outDepth (resolveMVal inDepth env a).out, resolveMOuts inDepth outDepth env as)

/-- Extract symbolic `FKey`s across a tuple of `TFlat` operands. -/
def resolveMKeys (inDepth : Nat) (env : Trie ((t : Ty) × MVal K t)) :
    {ts : List Ty} → Tup (Arg K) ts → Tup FKey ts
  | [], () => ()
  | _ :: _, (a, as) =>
    ((resolveMVal inDepth env a).key, resolveMKeys inDepth env as)

/-- Insert `.let_` output `MVal K` binders into `inEnv`, mirroring `letMVals`. -/
def insertLetMValsFlat (inD outD : Nat) {sig : List Ty} : (ts : List Ty) →
    OpCode sig ts → Tup (Arg (MVal K)) sig →
    Trie ((t : Ty) × MVal K t) → Trie ((t : Ty) × MVal K t)
  | [], _, _, env => env
  | [t], code, args, env =>
    env.insert inD ⟨t, ⟨.var outD, .var inD, lowOfOp code args⟩⟩
  | t₁ :: t₂ :: ts, _, _, env =>
    insertFreshWith (fun t inD' outD' => @MVal.fresh K t outD' inD')
      inD outD (t₁ :: t₂ :: ts) env

mutual
/-- Phase 2 of `memLoadFlat`: direct `TFlat` load-CSE and store-to-load forwarding sweep. -/
def memLoadSweepFlat {rs : List Ty} (inDepth outDepth : Nat) (baseOff : BaseOffMap)
    (cache : List (CacheEntry K)) (mst : MemSumTree) :
    TFlat rs → Trie ((t : Ty) × MVal K t) → TFlat rs
  | .let_ (ts := ts) op k, inEnv =>
    let sc := applySeed cache mst
    let margs := resolveMArgVals inDepth inEnv op.args
    let outs := idxArgs outDepth (tupMOut margs)
    let baseOff' := stepBaseOff inDepth baseOff op.code (tupMKey margs)
    let inEnv' := insertLetMValsFlat inDepth outDepth ts op.code margs inEnv
    .let_ ⟨op.code, outs⟩
      (memLoadSweepFlat (inDepth + ts.length) (outDepth + ts.length) baseOff' sc.1
        (mstNode1 sc.2) k inEnv')
  | .roAddr sym k, inEnv =>
    let sc := applySeed cache mst
    let inEnv' := inEnv.insert inDepth ⟨i64, MVal.fresh outDepth inDepth⟩
    .roAddr sym
      (memLoadSweepFlat (inDepth + 1) (outDepth + 1) baseOff sc.1 (mstNode1 sc.2) k inEnv')
  | .fnAddr sym k, inEnv =>
    let sc := applySeed cache mst
    let inEnv' := inEnv.insert inDepth ⟨i64, MVal.fresh outDepth inDepth⟩
    .fnAddr sym
      (memLoadSweepFlat (inDepth + 1) (outDepth + 1) baseOff sc.1 (mstNode1 sc.2) k inEnv')
  | .load t a k, inEnv =>
    let sc := applySeed cache mst
    let ma := resolveMVal inDepth inEnv a
    let ak := resolveKey baseOff ma.key
    match lookupCache ak t sc.1 with
    | some cached =>
      let inEnv' := inEnv.insert inDepth ⟨t, cached⟩
      memLoadSweepFlat (inDepth + 1) outDepth baseOff sc.1 (mstNode1 sc.2) k inEnv'
    | none =>
      let cache' := ⟨ak, t, .var outDepth, .var inDepth, none⟩ :: sc.1
      let inEnv' := inEnv.insert inDepth ⟨t, MVal.fresh outDepth inDepth⟩
      .load t (idxArg outDepth ma.out)
        (memLoadSweepFlat (inDepth + 1) (outDepth + 1) baseOff cache' (mstNode1 sc.2) k inEnv')
  | .store (t := t) v a k, inEnv =>
    let sc := applySeed cache mst
    let mv := resolveMVal inDepth inEnv v
    let ma := resolveMVal inDepth inEnv a
    let ak := resolveKey baseOff ma.key
    let cache' := filterCacheWrite ak t.bytes sc.1
    let cache'' :=
      if t.bytes ≤ 2 ^ 64 then ⟨ak, t, mv.out, mv.key, mv.low⟩ :: cache'
      else cache'
    .store (idxArg outDepth mv.out) (idxArg outDepth ma.out)
      (memLoadSweepFlat inDepth outDepth baseOff cache'' (mstNode1 sc.2) k inEnv)
  | .call f bs (hint := h) args k, inEnv =>
    let outs := resolveMOuts inDepth outDepth inEnv args
    let inEnv' := insertFreshWith (fun _ inD outD => MVal.fresh outD inD)
      inDepth outDepth bs inEnv
    .call f bs (hint := h) outs
      (memLoadSweepFlat (inDepth + bs.length) (outDepth + bs.length) baseOff []
        (mstNode1 (mstBody mst)) k inEnv')
  | .callTable tbl bs idx args k, inEnv =>
    let idxOut := idxArg outDepth (resolveMVal inDepth inEnv idx).out
    let outs := resolveMOuts inDepth outDepth inEnv args
    let inEnv' := insertFreshWith (fun _ inD outD => MVal.fresh outD inD)
      inDepth outDepth bs inEnv
    .callTable tbl bs idxOut outs
      (memLoadSweepFlat (inDepth + bs.length) (outDepth + bs.length) baseOff []
        (mstNode1 (mstBody mst)) k inEnv')
  | .callInd fn bs args k, inEnv =>
    let fnOut := idxArg outDepth (resolveMVal inDepth inEnv fn).out
    let outs := resolveMOuts inDepth outDepth inEnv args
    let inEnv' := insertFreshWith (fun _ inD outD => MVal.fresh outD inD)
      inDepth outDepth bs inEnv
    .callInd fnOut bs outs
      (memLoadSweepFlat (inDepth + bs.length) (outDepth + bs.length) baseOff []
        (mstNode1 (mstBody mst)) k inEnv')
  | .stackalloc size align ts body k, inEnv =>
    let bodyMst := mstBody mst
    let inEnvB := inEnv.insert inDepth ⟨i64, MVal.fresh outDepth inDepth⟩
    let inEnvK := insertFreshWith (fun _ inD outD => MVal.fresh outD inD)
      inDepth outDepth ts inEnv
    .stackalloc size align ts
      (memLoadSweepFlat (inDepth + 1) (outDepth + 1) baseOff [] (mstNode2L bodyMst) body inEnvB)
      (memLoadSweepFlat (inDepth + ts.length) (outDepth + ts.length) baseOff []
        (mstNode2R bodyMst) k inEnvK)
  | .jnz c t e, inEnv =>
    let sc := applySeed cache mst
    let mc := resolveMVal inDepth inEnv c
    .jnz (idxArg outDepth mc.out)
      (memLoadSweepFlat inDepth outDepth baseOff sc.1 (mstNode2L sc.2) t inEnv)
      (memLoadSweepFlat inDepth outDepth baseOff sc.1 (mstNode2R sc.2) e inEnv)
  | .jump j args, inEnv => .jump j (resolveMOuts inDepth outDepth inEnv args)
  | .ret vs, inEnv => .ret (resolveMOuts inDepth outDepth inEnv vs)
  | .exit f args, inEnv => .exit f (resolveMOuts inDepth outDepth inEnv args)
  | .hlt, _ => .hlt
  | .group bodies k, inEnv =>
    let sc := applySeed cache mst
    .group
      (memLoadSweepBFlat inDepth outDepth baseOff sc.1 (mstGroupB sc.2) bodies inEnv)
      (memLoadSweepFlat inDepth outDepth baseOff sc.1 (mstGroupK sc.2) k inEnv)

/-- Block-list companion of `memLoadSweepFlat`. -/
def memLoadSweepBFlat {rs : List Ty} (inDepth outDepth : Nat) (baseOff : BaseOffMap)
    (cache : List (CacheEntry K)) (bsMST : MemSumBlocks) :
    {sig : List (List Ty)} → TBlocks rs sig → Trie ((t : Ty) × MVal K t) → TBlocks rs sig
  | _, .nil, _ => .nil
  | _, .cons (ts := ts) b bs, inEnv =>
    let (kh, kt) := match bsMST with | .cons kh kt => (kh, kt) | _ => (.leaf, .nil)
    let inEnv' := insertFreshWith (fun _ inD outD => MVal.fresh outD inD)
      inDepth outDepth ts inEnv
    .cons
      (memLoadSweepFlat (inDepth + ts.length) (outDepth + ts.length) baseOff cache kh b inEnv')
      (memLoadSweepBFlat inDepth outDepth baseOff cache kt bs inEnv)
end

/-- Native `TFlat` lexical load CSE and store-to-load forwarding pass. -/
def memLoadFlat (as : List Ty) {rs : List Ty} (tf : TFlat rs) : TFlat rs :=
  let mst := (analyzeMemFlat as.length 0 .empty [] tf).2.2
  let initEnv := insertFreshWith (fun _ inD outD => MVal.fresh outD inD) 0 0 as .empty
  memLoadSweepFlat as.length as.length .empty [] mst tf initEnv

/-! ## 2. Native `TFlat` `assumeBitsFlat` -/

/-- `SweepKL` specification for `assumeBitsFlat`. -/
def assumeBitsSweep : SweepKL (ABVal K) (List BitFact) where
  dflt _ := .var ⟨.var 0, {}⟩
  argOut := Arg.abOut
  freshLoad outD t := @ABVal.fresh K t outD outD
  freshTup ts outD := freshABVals ts (Tup.levels ts outD) outD
  onLet F outD {ts} op :=
    match op.abLet F outD with
    | .elim res => .elim res F
    | .emit op' wrap => .emit1 op' (wrap (Tup.levels ts outD)) F (outD + ts.length)
  onJnz F c := .emit c.abOut (c.abInfo.nf ++ F) (c.abInfo.zf ++ F)

/-- Native `TFlat` known-bits and branch-implied simplification pass. -/
def assumeBitsFlat (as : List Ty) {rs : List Ty} (tf : TFlat rs) : TFlat rs :=
  let initEnv := insertFreshWith (fun _ _ outD => ABVal.fresh outD outD) 0 0 as .empty
  assumeBitsSweep.run tf as.length initEnv as.length []

/-! ## 3. Native `TFlat` `divConstFlat` (Fast-Path + Full `divConstGo`) -/

/-- True iff `c` is a UB division/remainder opcode (`udiv`/`urem`/`sdiv`/`srem`). -/
def opCodeIsDivRem : {as ts : List Ty} → OpCode as ts → Bool
  | _, _, .udiv _ | _, _, .urem _ | _, _, .sdiv _ | _, _, .srem _ => true
  | _, _, _ => false

mutual
/-- True iff `tf` contains any `udiv`/`urem`/`sdiv`/`srem` operation. -/
def hasDivRem {rs : List Ty} : TFlat rs → Bool
  | .let_ op k => opCodeIsDivRem op.code || hasDivRem k
  | .roAddr _ k | .fnAddr _ k | .load _ _ k | .store _ _ k | .call _ _ _ k _
  | .callTable _ _ _ _ k | .callInd _ _ _ k => hasDivRem k
  | .stackalloc _ _ _ body k => hasDivRem body || hasDivRem k
  | .jnz _ t e => hasDivRem t || hasDivRem e
  | .jump _ _ | .ret _ | .exit _ _ | .hlt => false
  | .group bodies k => hasDivRemB bodies || hasDivRem k

/-- Block-list companion of `hasDivRem`. -/
def hasDivRemB {rs : List Ty} : {sig : List (List Ty)} → TBlocks rs sig → Bool
  | _, .nil => false
  | _, .cons b bs => hasDivRem b || hasDivRemB bs
end

/-- Emitted `TFlat` instruction sequence producing a single `.bits n` result. -/
structure DivEmit (n : Nat) : Type where
  outDepth : Nat
  res : Arg K (.bits n)
  wrap : {rs : List Ty} → TFlat rs → TFlat rs

/-- Emitted `TFlat` instruction sequence producing an arbitrary result tuple. -/
structure DivPlan (ts : List Ty) : Type where
  outDepth : Nat
  res : Tup (Arg K) ts
  wrap : {rs : List Ty} → TFlat rs → TFlat rs

/-- Sequence one `DivEmit n` with a continuation producing the next `DivEmit n`. -/
def DivEmit.seq {n : Nat} (p : DivEmit n) (f : Nat → Arg K (.bits n) → DivEmit n) : DivEmit n :=
  let q := f p.outDepth p.res
  ⟨q.outDepth, q.res, fun tail => p.wrap (q.wrap tail)⟩

/-- Emit a 2-operand `OpCode [.bits n, .bits n] [.bits n]` instruction at `outD`. -/
def emitOp2E (outD : Nat) {n : Nat} (code : OpCode [.bits n, .bits n] [.bits n])
    (x y : Arg K (.bits n)) : DivEmit n :=
  ⟨outD + 1, .var outD, fun tail => .let_ (op2 code (idxArg outD x) (idxArg outD y)) tail⟩

/-- Emit a widening multiply instruction returning its upper half at `outD + 1`. -/
def emitMulwE (outD : Nat) (n : Nat) (code : OpCode [.bits n, .bits n] [.bits n, .bits n])
    (x y : Arg K (.bits n)) : DivEmit n :=
  ⟨outD + 2, .var (outD + 1),
    fun tail => .let_ (op2 code (idxArg outD x) (idxArg outD y)) tail⟩

/-- Plan certified constant unsigned division directly as `TFlat` wrappers. -/
def emitUDivConstPlan (n : Nat) (x : Arg K (.bits n)) (d : BitVec n) (outD : Nat) :
    Option (DivEmit n) :=
  if !(n == 32 || n == 64) then none
  else if d == 0#n then none
  else if d == 1#n then some ⟨outD, x, fun tail => tail⟩
  else
    match findPow2Shift n d with
    | some m =>
      if pow2ShiftCert n d m then
        some (emitOp2E outD (.lshr (.bits n)) x (.imm (BitVec.ofNat n m)))
      else none
    | none =>
      match findUMagic n d with
      | some (M, s, false) =>
        if uNoAddCert n d M s then
          some <|
            (emitMulwE outD n (.umulw n) x (.imm (BitVec.ofNat n M))).seq fun d1 hi =>
            emitOp2E d1 (.lshr (.bits n)) hi (.imm (BitVec.ofNat n s))
        else none
      | some (M, s, true) =>
        if uAddShiftCert n d M s then
          some <|
            (emitMulwE outD n (.umulw n) x (.imm (BitVec.ofNat n (M - 2 ^ n)))).seq fun d1 hi =>
            (emitOp2E d1 (.sub (.bits n)) x hi).seq fun d2 t1 =>
            (emitOp2E d2 (.lshr (.bits n)) t1 (.imm 1#n)).seq fun d3 t2 =>
            (emitOp2E d3 (.add (.bits n)) hi t2).seq fun d4 t3 =>
            emitOp2E d4 (.lshr (.bits n)) t3 (.imm (BitVec.ofNat n (s - 1)))
        else none
      | none => none

/-- Plan certified constant unsigned remainder directly as `TFlat` wrappers. -/
def emitURemConstPlan (n : Nat) (x : Arg K (.bits n)) (d : BitVec n) (outD : Nat) :
    Option (DivEmit n) :=
  if !(n == 32 || n == 64) then none
  else if d == 0#n then none
  else if d == 1#n then some ⟨outD, .imm 0#n, fun tail => tail⟩
  else
    match findPow2Shift n d with
    | some m =>
      if pow2ShiftCert n d m then
        some (emitOp2E outD (.and (.bits n)) x (.imm (BitVec.twoPow n m - 1#n)))
      else none
    | none =>
      (emitUDivConstPlan n x d outD).map fun p =>
        p.seq fun d1 q =>
        (emitOp2E d1 (.mul (.bits n)) q (.imm d)).seq fun d2 prod =>
        emitOp2E d2 (.sub (.bits n)) x prod

/-- Plan certified constant signed division directly as `TFlat` wrappers. -/
def emitSDivConstPlan (n : Nat) (x : Arg K (.bits n)) (d : BitVec n) (outD : Nat) :
    Option (DivEmit n) :=
  if !(n == 32 || n == 64) then none
  else if d == 0#n || d == BitVec.allOnes n then none
  else if d == 1#n then some ⟨outD, x, fun tail => tail⟩
  else
    match findSPow2Shift n d with
    | some m =>
      if sPow2Cert n d m then
        if m == 1 then
          some <|
            (emitOp2E outD (.lshr (.bits n)) x (.imm (BitVec.ofNat n (n - 1)))).seq fun d1 t1 =>
            (emitOp2E d1 (.add (.bits n)) x t1).seq fun d2 t2 =>
            emitOp2E d2 (.ashr (.bits n)) t2 (.imm 1#n)
        else
          some <|
            (emitOp2E outD (.ashr (.bits n)) x (.imm (BitVec.ofNat n (n - 1)))).seq fun d1 t1 =>
            (emitOp2E d1 (.lshr (.bits n)) t1 (.imm (BitVec.ofNat n (n - m)))).seq fun d2 t2 =>
            (emitOp2E d2 (.add (.bits n)) x t2).seq fun d3 t3 =>
            emitOp2E d3 (.ashr (.bits n)) t3 (.imm (BitVec.ofNat n m))
      else none
    | none =>
      match findSMagic n d with
      | some (A, s) =>
        if sDivCert n d A s then
          let mInt : Int := if 0 < d.toInt then (A : Int) else -(A : Int)
          let m : BitVec n := BitVec.ofInt n mInt
          let finish (p : DivEmit n) : DivEmit n :=
            p.seq fun d1 q0 =>
            (emitOp2E d1 (.lshr (.bits n)) q0 (.imm (BitVec.ofNat n (n - 1)))).seq fun d2 sgn =>
            emitOp2E d2 (.add (.bits n)) q0 sgn
          let afterShift (p : DivEmit n) : DivEmit n :=
            if s == 0 then finish p
            else finish (p.seq fun d1 t =>
              emitOp2E d1 (.ashr (.bits n)) t (.imm (BitVec.ofNat n s)))
          some <| afterShift <|
            let p0 := emitMulwE outD n (.smulw n) x (.imm m)
            if 0 < d.toInt && m.toInt < 0 then
              p0.seq fun d1 hi => emitOp2E d1 (.add (.bits n)) hi x
            else if d.toInt < 0 && 0 < m.toInt then
              p0.seq fun d1 hi => emitOp2E d1 (.sub (.bits n)) hi x
            else p0
        else none
      | none => none

/-- Plan certified constant signed remainder directly as `TFlat` wrappers. -/
def emitSRemConstPlan (n : Nat) (x : Arg K (.bits n)) (d : BitVec n) (outD : Nat) :
    Option (DivEmit n) :=
  if !(n == 32 || n == 64) then none
  else if d == 0#n || d == BitVec.allOnes n then none
  else if d == 1#n then some ⟨outD, .imm 0#n, fun tail => tail⟩
  else
    (emitSDivConstPlan n x d outD).map fun p =>
      p.seq fun d1 q =>
      (emitOp2E d1 (.mul (.bits n)) q (.imm d)).seq fun d2 prod =>
      emitOp2E d2 (.sub (.bits n)) x prod

/-- Dispatch constant division/remainder replacement for one `let_` operation. -/
def divConstEmit {sig ts : List Ty} :
    OpCode sig ts → Tup (Arg K) sig → Nat → Option (DivPlan ts)
  | .udiv n, (x, .imm d, ()), outD =>
    (emitUDivConstPlan n x d outD).map fun p => ⟨p.outDepth, (p.res, ()), p.wrap⟩
  | .urem n, (x, .imm d, ()), outD =>
    (emitURemConstPlan n x d outD).map fun p => ⟨p.outDepth, (p.res, ()), p.wrap⟩
  | .sdiv n, (x, .imm d, ()), outD =>
    (emitSDivConstPlan n x d outD).map fun p => ⟨p.outDepth, (p.res, ()), p.wrap⟩
  | .srem n, (x, .imm d, ()), outD =>
    (emitSRemConstPlan n x d outD).map fun p => ⟨p.outDepth, (p.res, ()), p.wrap⟩
  | _, _, _ => none

/-- `SweepKL` specification for `divConstFlat`. -/
def divConstSweep : SweepKL (Arg K) Unit where
  dflt _ := .var (.var 0)
  argOut := flattenArg
  freshLoad outD _ := .var outD
  freshTup ts outD := toArgTup (Tup.levels ts outD)
  onLet _ outD {ts} op :=
    let args' := flattenArgs op.args
    match divConstEmit op.code args' outD with
    | some p => .wrap p.wrap p.res () p.outDepth
    | none => .emit1 ⟨op.code, args'⟩ (toArgTup (Tup.levels ts outD)) () (outD + ts.length)
  onJnz _ c := .emit (flattenArg c) () ()

/-- Native `TFlat` constant division/remainder pass with `O(N)` `hasDivRem` fast-path. -/
def divConstFlat (as : List Ty) {rs : List Ty} (tf : TFlat rs) : TFlat rs :=
  if hasDivRem tf then
    let initEnv := insertFreshWith (fun _ _ outD => .var outD) 0 0 as .empty
    divConstSweep.run tf as.length initEnv as.length ()
  else tf

end OptFlatMem
end LeanQbe.T
