module

public import LeanQbe.T.Opt
public import LeanQbe.T.Legal
public import LeanQbe.T.Rega
public import LeanQbe.T.RegaStack
public import LeanQbe.T.Module

/-!
# Target-Parameterized PHOAS Compiler Driver

Executes the typed `LeanQbe.T` pipeline end-to-end above any `Target` without importing any
architecture crate or earlier untyped-IR module:

* `Fn.earlyOpt` / `Fn.lateOpt` / `Fn.mid`: `earlyOpt → Legal lt → lateOpt` staged mid-end lowering.
* `Expr.extAux` / `Fn.ext`: PHOAS traversal collecting `(calleeSym, as, bs)` triples and exit
  symbols matching `Rega.lowerExpr` (ignoring dead `.jnz (.imm b)` branches).
* `compileFn`, `compile`, `calleesBound`, `checkAndBound`, `compileModule`: verified backend
  driver taking pre-computed literal `I.Hints` (e.g. from `LeanQbe.T.MainHints`) and checking
  callee bounds by legalized `SigEntry` (`Sym × List Ty × List Ty`) via `SigEntry.beq`, exit
  permissions, and 64-bit stack-frame overflow.
* `fnNameOk`, `stringsNodup`, `checkCompileResult`, `checkCompileResultWithLabels`,
  `extractCode`, `extractBounds`: single-pass kernel-reducible validity checkers and extractors.
-/

set_option autoImplicit false
set_option backward.match.sparseCases false
set_option genSizeOf false
set_option genSizeOfSpec false

public section

namespace LeanQbe.T

/-! ## Mid-end pipeline -/

/-- Run pre-`Legal` mid-end optimizations (`Func.earlyOptWith cfg`) on a named function. -/
@[expose] def Fn.earlyOptWith (cfg : OptConfig) (f : Fn) : Fn :=
  ⟨f.name, f.as, f.rs, Func.earlyOptWith cfg f.body⟩

/-- Run pre-`Legal` mid-end optimizations (`Func.earlyOpt`) on a named function. -/
@[expose] def Fn.earlyOpt (f : Fn) : Fn :=
  ⟨f.name, f.as, f.rs, Func.earlyOpt f.body⟩

/-- Run post-`Legal` mid-end optimizations (`Func.lateOptWithCfg cfg`) on a named function. -/
@[expose] def Fn.lateOptWithCfg (cfg : OptConfig) (f : Fn) : Fn :=
  ⟨f.name, f.as, f.rs, Func.lateOptWithCfg cfg f.body⟩

/-- Run post-`Legal` mid-end optimizations (`Func.lateOpt`) on a named function. -/
@[expose] def Fn.lateOpt (f : Fn) : Fn :=
  ⟨f.name, f.as, f.rs, Func.lateOpt f.body⟩

/-- Data wrapper keeping materialized mid-end `Func` closures out of LCNF eta-expansion. -/
structure MidBody (as rs : List Ty) where
  body : Func as rs

/-- Shared pre-`lateCondThread` prefix (`legal → lateCorePre → lateCorePost → lateCfgPreWith →
lateLoopRotate`) materialized at each stage boundary via `Fn.renorm`. -/
@[expose, reducible] def Fn.midStagePre (lt : LegalTarget) (ef : Fn) : Fn :=
  let lf := ef.legal lt
  let s1 := Fn.renorm ⟨lf.name, lf.as, lf.rs, Func.lateCorePre lf.body⟩
  let s2 := Fn.renorm ⟨s1.name, s1.as, s1.rs, Func.lateCorePost s1.body⟩
  let s3 := Fn.renorm ⟨s2.name, s2.as, s2.rs,
    Func.lateCfgPreWith lt.foldAddrDisp (lt.keepsPacked v4i32) s2.body⟩
  Fn.renorm ⟨s3.name, s3.as, s3.rs, Func.lateLoopRotate s3.body⟩

/-- Materialize the post-`earlyOpt` mid-end pipeline (`Legal lt → lateCorePre → renorm →
lateCorePost → renorm → lateCfgPre → renorm → lateCfgPost → loopRotate → renorm →
lateCondThread → renorm`), using `Fn.renorm` at every stage boundary so PHOAS closures stay flat. -/
@[expose] def Fn.midStage (lt : LegalTarget) (ef : Fn) :
    MidBody (lt.legalSig ef.as) (lt.legalSig ef.rs) :=
  let s4 := Fn.midStagePre lt ef
  ⟨(Fn.renorm ⟨s4.name, s4.as, s4.rs, Func.lateCondThread s4.body⟩).body⟩

theorem Fn.midStage_eq (lt : LegalTarget) (ef : Fn) :
    (Fn.midStage lt ef).body =
      Func.renorm (Func.lateCondThread (Func.renorm (Func.lateLoopRotate
        (Func.renorm (Func.lateCfgPreWith lt.foldAddrDisp (lt.keepsPacked v4i32)
          (Func.renorm (Func.lateCorePost
            (Func.renorm (Func.lateCorePre (Func.legal lt ef.body)))))))))) := by
  dsimp only [Fn.midStage, Fn.midStagePre, Fn.renorm, Fn.legal, Func.renorm]

attribute [irreducible] Fn.midStage

/-- Wrapper exposing `(ef.name, lt.legalSig ef.as, lt.legalSig ef.rs)` transparently while
keeping `Fn.midStage` irreducible to tactics/elaboration. -/
@[expose] def Fn.midFromEarly (lt : LegalTarget) (ef : Fn) : Fn :=
  ⟨ef.name, lt.legalSig ef.as, lt.legalSig ef.rs, (Fn.midStage lt ef).body⟩

/-- Run the staged mid-end pipeline (`earlyOpt → Legal lt → lateOpt`) on a typed function,
materializing each stage boundary via `Fn.renorm`. -/
@[expose] def Fn.mid (lt : LegalTarget) (f : Fn) : Fn :=
  Fn.midFromEarly lt f.earlyOpt

/-! ## PHOAS `Rega.Ext` collection -/

@[expose] def addCalleeSig (g : Sym) (as bs : List Ty) (cs : List SigEntry) : List SigEntry :=
  let e : SigEntry := (g, as, bs)
  if cs.any (SigEntry.beq e) then cs else e :: cs

@[expose] def addExitSym (g : Sym) (xs : List Sym) : List Sym :=
  if xs.contains g then xs else g :: xs

mutual
/-- Collect deduplicated `(calleeSym, as, bs)` signatures, exit targets, and `hasStackAlloc` flag
reachable during `Rega.lowerExpr` traversal (pruning the statically dead arm of `.jnz (.imm b)`). -/
@[expose] def Expr.extAux {rs : List Ty} (e : Expr (fun _ => Unit) (fun _ => Unit) rs)
    (cs : List SigEntry) (xs : List Sym) (hsa : Bool) : List SigEntry × List Sym × Bool :=
  Expr.casesOn e
    (fun {ts} _ k => Expr.extAux (k (Tup.units ts)) cs xs hsa)
    (fun _ k => Expr.extAux (k ()) cs xs hsa)
    (fun _ k => Expr.extAux (k ()) cs xs hsa)
    (fun _ _ k => Expr.extAux (k ()) cs xs hsa)
    (fun {_} _ _ k => Expr.extAux k cs xs hsa)
    (fun g {as bs} _ k _ => Expr.extAux (k (Tup.units bs)) (addCalleeSig g as bs cs) xs hsa)
    (fun tbl {as bs} _ _ k =>
      let cs₁ := tbl.targets.foldl (fun acc g => addCalleeSig g as bs acc) cs
      Expr.extAux (k (Tup.units bs)) cs₁ xs hsa)
    (fun _ {_ bs} _ k => Expr.extAux (k (Tup.units bs)) cs xs hsa)
    (fun _ _ {ts} body k =>
      let (cs₁, xs₁, _) := Expr.extAux (body () ()) cs xs true
      Expr.extAux (k (Tup.units ts)) cs₁ xs₁ true)
    (fun c t e' =>
      Arg.casesOn c
        (fun _ =>
          let (cs₁, xs₁, hsa₁) := Expr.extAux e' cs xs hsa
          Expr.extAux t cs₁ xs₁ hsa₁)
        (fun b => if b then Expr.extAux t cs xs hsa else Expr.extAux e' cs xs hsa))
    (fun {_} _ _ => (cs, xs, hsa))
    (fun _ => (cs, xs, hsa))
    (fun g {_} _ => (cs, addExitSym g xs, hsa))
    (cs, xs, hsa)
    (fun {sig} bodies k =>
      let ls := Tup.units sig
      let (cs₁, xs₁, hsa₁) := Expr.extAux (k ls) cs xs hsa
      Blocks.extAux (bodies ls) cs₁ xs₁ hsa₁)
termination_by structural e

/-- Mutual helper for `Expr.extAux` over `Blocks`. -/
@[expose] def Blocks.extAux {rs : List Ty} {sig : List (List Ty)}
    (bs : Blocks (fun _ => Unit) (fun _ => Unit) rs sig)
    (cs : List SigEntry) (xs : List Sym) (hsa : Bool) : List SigEntry × List Sym × Bool :=
  Blocks.casesOn bs
    (cs, xs, hsa)
    (fun {ts _} b rest =>
      let (cs₁, xs₁, hsa₁) := Expr.extAux (b (Tup.units ts)) cs xs hsa
      Blocks.extAux rest cs₁ xs₁ hsa₁)
termination_by structural bs
end

mutual
/-- True iff a reachable `.callInd` occurs during `Rega.lowerExpr` traversal (pruning statically
dead `.jnz (.imm b)` arms identically to `Expr.extAux`). -/
@[expose] def Expr.hasCallInd {rs : List Ty} (e : Expr (fun _ => Unit) (fun _ => Unit) rs) : Bool :=
  Expr.casesOn e
    (fun {ts} _ k => Expr.hasCallInd (k (Tup.units ts)))
    (fun _ k => Expr.hasCallInd (k ()))
    (fun _ k => Expr.hasCallInd (k ()))
    (fun _ _ k => Expr.hasCallInd (k ()))
    (fun {_} _ _ k => Expr.hasCallInd k)
    (fun _ {_ bs} _ k _ => Expr.hasCallInd (k (Tup.units bs)))
    (fun _ {_ bs} _ _ k => Expr.hasCallInd (k (Tup.units bs)))
    (fun _ {_ _} _ _ => true)
    (fun _ _ {ts} body k => Expr.hasCallInd (body () ()) || Expr.hasCallInd (k (Tup.units ts)))
    (fun c t e' =>
      Arg.casesOn c
        (fun _ => Expr.hasCallInd e' || Expr.hasCallInd t)
        (fun b => if b then Expr.hasCallInd t else Expr.hasCallInd e'))
    (fun {_} _ _ => false)
    (fun _ => false)
    (fun _ {_} _ => false)
    false
    (fun {sig} bodies k =>
      let ls := Tup.units sig
      Expr.hasCallInd (k ls) || Blocks.hasCallInd (bodies ls))
termination_by structural e

/-- Mutual helper for `Expr.hasCallInd` over `Blocks`. -/
@[expose] def Blocks.hasCallInd {rs : List Ty} {sig : List (List Ty)}
    (bs : Blocks (fun _ => Unit) (fun _ => Unit) rs sig) : Bool :=
  Blocks.casesOn bs
    false
    (fun {ts _} b rest => Expr.hasCallInd (b (Tup.units ts)) || Blocks.hasCallInd rest)
termination_by structural bs
end

/-- Extract `Rega.Ext` (callee signatures, exit targets, `hasStackAlloc`, `hasCallInd`) from a
typed function. -/
@[expose] def Fn.ext (f : Fn) : Rega.Ext :=
  let e := f.body (fun _ => Unit) (fun _ => Unit) (Tup.units f.as)
  let (cs, xs, hsa) := Expr.extAux e [] [] false
  ⟨cs.reverse, xs.reverse, hsa, e.hasCallInd⟩

/-- Parameterized staged post-`Legal` mid-end accepting optional precomputed `CrossPlan` pairs
`p12?` and `p34?`. When both are `none`, reduces definitionally to `Fn.midStage lt ef`. -/
@[expose] def Fn.midStageWith (lt : LegalTarget)
    (p12? p34? : Option (CondThreadOpt.CrossPlan × CondThreadOpt.CrossPlan)) (ef : Fn) :
    MidBody (lt.legalSig ef.as) (lt.legalSig ef.rs) :=
  let fallback (_ : Unit) : MidBody (lt.legalSig ef.as) (lt.legalSig ef.rs) :=
    let s4 := Fn.midStagePre lt ef
    ⟨(Fn.renorm ⟨s4.name, s4.as, s4.rs, Func.lateCondThreadWith p12? p34? s4.body⟩).body⟩
  Option.casesOn p12?
    (Option.casesOn p34? (Fn.midStage lt ef) (fun _ => fallback ()))
    (fun _ => fallback ())

theorem Fn.midStageWith_eq (lt : LegalTarget)
    (p12? p34? : Option (CondThreadOpt.CrossPlan × CondThreadOpt.CrossPlan)) (ef : Fn) :
    (Fn.midStageWith lt p12? p34? ef).body =
      Func.renorm (Func.lateCondThreadWith p12? p34? (Func.renorm (Func.lateLoopRotate
        (Func.renorm (Func.lateCfgPreWith lt.foldAddrDisp (lt.keepsPacked v4i32)
          (Func.renorm (Func.lateCorePost
            (Func.renorm (Func.lateCorePre (Func.legal lt ef.body)))))))))) := by
  unfold Fn.midStageWith
  cases p12? <;> cases p34?
  · rw [Fn.midStage_eq, Func.lateCondThreadWith_eq, Func.lateCondThread_eq]
  all_goals dsimp only [Fn.midStagePre, Fn.renorm, Fn.legal, Func.renorm]

attribute [irreducible] Fn.midStageWith

/-- Config- and plan-parameterized staged post-`Legal` mid-end (`!cfg.enableLate` performs
`Legal` + `renorm` only, matching `-O0`). -/
@[expose] def Fn.midStageWithCfg (cfg : OptConfig) (lt : LegalTarget)
    (p12? p34? : Option (CondThreadOpt.CrossPlan × CondThreadOpt.CrossPlan)) (ef : Fn) :
    MidBody (lt.legalSig ef.as) (lt.legalSig ef.rs) :=
  let lf := ef.legal lt
  if !cfg.enableLate then ⟨(Fn.renorm lf).body⟩
  else
    let s1 := Fn.renorm ⟨lf.name, lf.as, lf.rs, Func.lateCorePreWith cfg lf.body⟩
    let s2 := Fn.renorm ⟨s1.name, s1.as, s1.rs, Func.lateCorePostWith cfg s1.body⟩
    let s3 :=
      Fn.renorm ⟨s2.name, s2.as, s2.rs,
        Func.lateCfgPreWithCfg cfg lt.foldAddrDisp (lt.keepsPacked v4i32) s2.body⟩
    let s4 := Fn.renorm ⟨s3.name, s3.as, s3.rs, Func.lateLoopRotateWith cfg s3.body⟩
    ⟨(Fn.renorm ⟨s4.name, s4.as, s4.rs, Func.lateCondThreadWithCfg cfg p12? p34? s4.body⟩).body⟩

theorem Fn.midStageWithCfg_eq (cfg : OptConfig) (lt : LegalTarget)
    (p12? p34? : Option (CondThreadOpt.CrossPlan × CondThreadOpt.CrossPlan)) (ef : Fn) :
    (Fn.midStageWithCfg cfg lt p12? p34? ef).body =
      if !cfg.enableLate then Func.renorm (Func.legal lt ef.body)
      else
        Func.renorm (Func.lateCondThreadWithCfg cfg p12? p34?
          (Func.renorm (Func.lateLoopRotateWith cfg
            (Func.renorm (Func.lateCfgPreWithCfg cfg lt.foldAddrDisp (lt.keepsPacked v4i32)
              (Func.renorm (Func.lateCorePostWith cfg
                (Func.renorm (Func.lateCorePreWith cfg (Func.legal lt ef.body)))))))))) := by
  dsimp only [Fn.midStageWithCfg, Fn.renorm, Fn.legal, Func.renorm]
  cases cfg.enableLate <;> rfl

attribute [irreducible] Fn.midStageWithCfg

/-- `Fn.midFromEarly` parameterized by `OptConfig` and `Hints.crossData`. -/
@[expose] def Fn.midFromEarlyWithCfg (cfg : OptConfig) (lt : LegalTarget) (crossData : List Nat)
    (ef : Fn) : Fn :=
  ⟨ef.name, lt.legalSig ef.as, lt.legalSig ef.rs,
    if !cfg.enableLate || crossData.isEmpty then (Fn.midStageWithCfg cfg lt none none ef).body
    else
      Option.casesOn (CondThreadOpt.decodeCrossPlans crossData)
        (Fn.midStageWithCfg cfg lt none none ef).body
        (fun p => (Fn.midStageWithCfg cfg lt (some (p.1, p.2.1)) p.2.2 ef).body)⟩

/-- `Fn.mid` parameterized by `OptConfig` and `Hints.crossData`. -/
@[expose] def Fn.midWithCfg (cfg : OptConfig) (lt : LegalTarget) (crossData : List Nat) (f : Fn) :
    Fn :=
  Fn.midFromEarlyWithCfg cfg lt crossData (f.earlyOptWith cfg)

/-- `Fn.midFromEarly` parameterized by `Hints.crossData`. When `crossData = []` or decoding
fails, reduces to `Fn.midFromEarly lt ef`. -/
@[expose] def Fn.midFromEarlyWith (lt : LegalTarget) (crossData : List Nat) (ef : Fn) : Fn :=
  ⟨ef.name, lt.legalSig ef.as, lt.legalSig ef.rs,
    if crossData.isEmpty then (Fn.midStage lt ef).body
    else
      Option.casesOn (CondThreadOpt.decodeCrossPlans crossData)
        (Fn.midStage lt ef).body
        (fun p => (Fn.midStageWith lt (some (p.1, p.2.1)) p.2.2 ef).body)⟩

/-- `Fn.mid` parameterized by `Hints.crossData`. Reduces to `f.mid lt` when `crossData = []`. -/
@[expose] def Fn.midWith (lt : LegalTarget) (crossData : List Nat) (f : Fn) : Fn :=
  Fn.midFromEarlyWith lt crossData f.earlyOpt

/-! ## Configurable mid-end pass schedule (`PassCfg` / `Fn.midWithPassCfg`, `sem-ext` S1/S2) -/

/-- Configurable mid-end pass schedule for property-preserving compilation (`sem-ext` S1/S2).
Named `PassCfg` / `Fn.midWithPassCfg` to avoid colliding with `Fn.midWith` (`CrossPlan` hints) or
`Fn.midWithCfg` (`OptConfig` gating). -/
structure PassCfg where
  /-- Run pre-`Legal` optimizations (`earlyOpt` vs CT-safe pre-pass vs identity). -/
  early : Bool := true
  /-- Allow load/branch-erasing passes (`memLoad`, `deadLoadElim`, `assumeElim`,
  `condThreadLateOpt`, `tailDup`, `loopRotate`). Disabled in `PassCfg.ctSafe`. -/
  allowErasing : Bool := true
  /-- Enable `ifOpt` / `ifOptBits` branchless `.select` diamond conversion. -/
  enableIfOpt : Bool := true
  /-- Enable `Func.licm` loop-invariant code motion and read-only load hoisting/forwarding.
  Disabled in `PassCfg.ctSafe` because `Func.licm` hoists non-DOIT `.udiv0`/`.sdiv0`/`.urem0`/
  `.srem0` out of 0-trip/guarded loops and forwards/erases `.load`s via `roSweep`. -/
  enableLicm : Bool := true
  /-- Run `Fn.legal lt` (`false` yields zero-pass mode when source is already legal). -/
  runLegal : Bool := true

private theorem PassCfg.eq_of_fields {a b : PassCfg}
    (h1 : a.early = b.early) (h2 : a.allowErasing = b.allowErasing)
    (h3 : a.enableIfOpt = b.enableIfOpt) (h4 : a.enableLicm = b.enableLicm)
    (h5 : a.runLegal = b.runLegal) : a = b := by
  cases a; cases b
  dsimp only at h1 h2 h3 h4 h5
  subst h1 h2 h3 h4 h5; rfl

def PassCfg.decEq (a b : PassCfg) : Decidable (a = b) :=
  if h1 : a.early = b.early then
    if h2 : a.allowErasing = b.allowErasing then
      if h3 : a.enableIfOpt = b.enableIfOpt then
        if h4 : a.enableLicm = b.enableLicm then
          if h5 : a.runLegal = b.runLegal then isTrue (PassCfg.eq_of_fields h1 h2 h3 h4 h5)
          else isFalse fun he => h5 (congrArg PassCfg.runLegal he)
        else isFalse fun he => h4 (congrArg PassCfg.enableLicm he)
      else isFalse fun he => h3 (congrArg PassCfg.enableIfOpt he)
    else isFalse fun he => h2 (congrArg PassCfg.allowErasing he)
  else isFalse fun he => h1 (congrArg PassCfg.early he)

instance instDecidableEqPassCfg : DecidableEq PassCfg := PassCfg.decEq

def PassCfg.reprPrec (c : PassCfg) (_ : Nat) : Std.Format :=
  .text (s!"\{ early := {c.early}, allowErasing := {c.allowErasing}, " ++
    s!"enableIfOpt := {c.enableIfOpt}, enableLicm := {c.enableLicm}, runLegal := {c.runLegal} }")

instance instReprPassCfg : Repr PassCfg := ⟨PassCfg.reprPrec⟩

/-- Standard full mid-end optimization pipeline (`Fn.midWithPassCfg .full lt f = f.mid lt`). -/
@[expose] def PassCfg.full : PassCfg := {}

/-- DOIT Constant-Time safe mid-end schedule (`S2`): keeps non-hoisting value passes (`canon`,
`copy`, `gvn`, `divConst`, `dceP`, `simplifyGroupFast`) and safe branchless `.select`
conversion (`ifOptBits`, which excludes `.udiv0`/`.sdiv0`), plus `Legal` (with `.urem`-free
`emitCountMod`), while disabling `Func.licm` (which hoists non-DOIT divisions and forwards/erases
`.load`s) and all load/branch-erasing passes. -/
@[expose] def PassCfg.ctSafe : PassCfg :=
  { early := true, allowErasing := false, enableIfOpt := true, enableLicm := false,
    runLegal := true }

/-- Legalization-only mid-end schedule. -/
@[expose] def PassCfg.legalOnly : PassCfg :=
  { early := false, allowErasing := false, enableIfOpt := false, enableLicm := false,
    runLegal := true }

/-- Zero-pass mid-end schedule (`S-B` backend spike: `Fn.midWithPassCfg .zeroPass lt f = f`). -/
@[expose] def PassCfg.zeroPass : PassCfg :=
  { early := false, allowErasing := false, enableIfOpt := false, enableLicm := false,
    runLegal := false }

/-- Pre-`Legal` CT-safe value/select pass sequence (`canon → copy → gvn → dceP [→ ifOptBits] →
renorm`). -/
@[expose] def Func.earlyCtSafe (enableIfOpt : Bool) {as rs : List Ty} (f : Func as rs) :
    Func as rs :=
  let f1 := Func.dceP (Func.gvn (Func.copy (Func.canon f)))
  let f2 := if enableIfOpt then Func.ifOptBits f1 else f1
  Func.renorm f2

/-- Post-`Legal` CT-safe value/CFG pass sequence (`canon → divConst → copy → gvn [→ ifOptBits] →
simplifyGroupFast [→ licm] → dceP → renorm`; `enableLicm = false` under `PassCfg.ctSafe`). -/
@[expose] def Func.lateCtSafe (enableIfOpt : Bool) (enableLicm : Bool := false)
    {as rs : List Ty} (f : Func as rs) : Func as rs :=
  let f1 := Func.gvn (Func.copy (Func.divConst (Func.canon f)))
  let f2 := if enableIfOpt then Func.ifOptBits f1 else f1
  let f2s := Func.simplifyGroupFast f2
  let f2l := if enableLicm then Func.licm f2s else f2s
  let f3 := Func.dceP f2l
  Func.renorm f3

/-- Pre-`Legal` stage selected by `PassCfg` (`Fn.earlyWithPassCfg .full f = f.earlyOpt`). -/
@[expose] def Fn.earlyWithPassCfg (cfg : PassCfg) (f : Fn) : Fn :=
  if !cfg.early then f
  else if cfg.allowErasing && cfg.enableIfOpt && cfg.enableLicm then f.earlyOpt
  else ⟨f.name, f.as, f.rs, Func.earlyCtSafe cfg.enableIfOpt f.body⟩

/-- Run the mid-end pipeline configured by `PassCfg` (`f.mid lt` when `cfg = .full`, `f` when
`cfg = .zeroPass`, `f.legal lt` when `cfg = .legalOnly`, or `PassCfg.ctSafe`). -/
@[expose] def Fn.midWithPassCfg (cfg : PassCfg) (lt : LegalTarget) (f : Fn) : Fn :=
  if !cfg.runLegal then
    let ef := f.earlyWithPassCfg cfg
    if !cfg.early && !cfg.allowErasing && !cfg.enableIfOpt && !cfg.enableLicm then f
    else ⟨ef.name, ef.as, ef.rs, Func.lateCtSafe cfg.enableIfOpt cfg.enableLicm ef.body⟩
  else if cfg.early && cfg.allowErasing && cfg.enableIfOpt && cfg.enableLicm then
    f.mid lt
  else
    let ef := f.earlyWithPassCfg cfg
    let lf := ef.legal lt
    if !cfg.early && !cfg.allowErasing && !cfg.enableIfOpt && !cfg.enableLicm then lf
    else if cfg.allowErasing then Fn.midFromEarly lt ef
    else ⟨lf.name, lf.as, lf.rs, Func.lateCtSafe cfg.enableIfOpt cfg.enableLicm lf.body⟩

/-! ## Certified backend compilation and module linking -/

/-- Shared single-function backend lowering (`midFn → Rega.lowerFn → I.postPair`). -/
@[expose, reducible] def compileFnWithMid (I : Isa) (midFn : I.Hints → Fn → Fn)
    (hints : I.Hints) (f : Fn) : Except String (List I.Directive) :=
  let mf := midFn hints f
  match Rega.lowerFn I hints mf.ext mf with
  | .ok c => .ok (I.postPair c)
  | .error e => .error e

/-- Compile a single function with mid-end (`Opt → Legal lt → Opt`), external `hints`, and the
target's optional `postPair` peephole pass. -/
@[expose] def compileFn (I : Isa) (lt : LegalTarget) (hints : I.Hints) (f : Fn) :
    Except String (List I.Directive) :=
  compileFnWithMid I (fun _ fn => fn.mid lt) hints f

/-- Compile a single function under `cfg : OptConfig` and optional precomputed `CrossPlan`
oracle hints (`hints.crossData`). -/
@[expose] def compileFnWithCfg (cfg : OptConfig) (I : Isa) (lt : LegalTarget) (hints : I.Hints)
    (f : Fn) : Except String (List I.Directive) :=
  compileFnWithMid I (fun h fn => Fn.midWithCfg cfg lt h.crossData fn) hints f

/-- Compile a single function using optional precomputed `CrossPlan` oracle hints
(`hints.crossData`). Reduces definitionally to `compileFn I lt hints f` when
`hints.crossData = []`. -/
@[expose] def compileFnWith (I : Isa) (lt : LegalTarget) (hints : I.Hints) (f : Fn) :
    Except String (List I.Directive) :=
  compileFnWithMid I (fun h fn => Fn.midWith lt h.crossData fn) hints f

/-- Compile a single function using configurable `PassCfg` (`Fn.midWithPassCfg cfg lt`). -/
@[expose] def compileFnWithPassCfg (cfg : PassCfg) (I : Isa) (lt : LegalTarget)
    (hints : I.Hints) (f : Fn) : Except String (List I.Directive) :=
  compileFnWithMid I (fun _ fn => Fn.midWithPassCfg cfg lt fn) hints f

/-- Shared sequential list compiler parameterized by per-function compilation step. -/
@[expose, reducible] def compileList (I : Isa)
    (step : I.Hints → Fn → Except String (List I.Directive)) :
    List Fn → List I.Hints → Except String (List I.Directive)
  | [], [] => .ok []
  | f :: fs, h :: hs =>
    match step h f, compileList I step fs hs with
    | .ok c, .ok cs => .ok (c ++ cs)
    | .error e, _ => .error s!"{f.name}: {e}"
    | _, .error e => .error e
  | _, _ => .error "compile: fn/hints length mismatch"

/-- Compile a list of functions with aligned externally provided `hints`. -/
@[expose] def compile (I : Isa) (lt : LegalTarget) :
    List Fn → List I.Hints → Except String (List I.Directive) :=
  compileList I (compileFn I lt)

/-- `compile` using `compileFnWith` (`hints.crossData`-aware). -/
@[expose] def compileWith (I : Isa) (lt : LegalTarget) :
    List Fn → List I.Hints → Except String (List I.Directive) :=
  compileList I (compileFnWith I lt)

/-- `compile` parameterized by `cfg : OptConfig` (using `compileFnWithCfg`). -/
def compileWithCfg (cfg : OptConfig) (I : Isa) (lt : LegalTarget) :
    List Fn → List I.Hints → Except String (List I.Directive) :=
  compileList I (compileFnWithCfg cfg I lt)

/-- `compile` using configurable `PassCfg` (`compileFnWithPassCfg cfg I lt`). -/
def compileWithPassCfg (cfg : PassCfg) (I : Isa) (lt : LegalTarget) :
    List Fn → List I.Hints → Except String (List I.Directive) :=
  compileList I (compileFnWithPassCfg cfg I lt)

/-- Look up a stack bound keyed by legalized `SigEntry := Sym × List Ty × List Ty` via
`SigEntry.beq` (avoiding slow kernel `DecidableEq` on `List Ty`). -/
@[expose] def lookupBound (bounds : List (SigEntry × Nat)) (g : SigEntry) : Option Nat :=
  (bounds.find? (fun p => SigEntry.beq p.1 g)).map Prod.snd

/-- Look up a stack bound by function name in the output of `compileModule`. -/
@[expose] def lookupFnBound (bounds : List (Sym × Nat)) (g : Sym) : Option Nat :=
  (bounds.find? (fun p => p.1 == g)).map Prod.snd

/-- Compute the required stack bound for a caller with frame size `F`, checking that every
reachable callee signature `(g, as, bs)` is present in `bounds`. -/
@[expose] def calleesBound (F raBytes : Nat) (bounds : List (SigEntry × Nat)) :
    List SigEntry → Option Nat
  | [] => some F
  | g :: gs =>
    Option.casesOn (lookupBound bounds g) none fun bg =>
      Option.casesOn (calleesBound F raBytes bounds gs) none fun rest =>
        some (Nat.max (F + raBytes + bg) rest)

/-- Compute and check the stack bound given pre-extracted `ext : Rega.Ext` and `h : I.Hints`. -/
@[expose] def checkAndBoundExt (I : Isa) (raBytes : Nat) (exits : List Sym) (nX : Nat)
    (bounds : List (SigEntry × Nat)) (h : I.Hints) (ext : Rega.Ext) : Option Nat :=
  match calleesBound (Rega.effFrame I h ext) raBytes bounds ext.callees with
  | none => none
  | some n₁ =>
    if ext.exits.all (fun g => exits.contains g) then
      let n := if ext.exits.isEmpty then n₁ else Nat.max n₁ nX
      if Nat.ble (n + raBytes) (2 ^ 64) then some n else none
    else none

/-- Compute and check the stack bound of a pre-lowered mid-end function `mf = f.mid lt`. -/
@[expose] def checkAndBoundMid (I : Isa) (raBytes : Nat) (exits : List Sym) (nX : Nat)
    (bounds : List (SigEntry × Nat)) (h : I.Hints) (mf : Fn) : Option Nat :=
  checkAndBoundExt I raBytes exits nX bounds h mf.ext

/-- Compute and check the stack bound of `f` under legalization target `lt` and hints `h`. -/
def checkAndBound (I : Isa) (lt : LegalTarget) (raBytes : Nat) (exits : List Sym)
    (nX : Nat) (bounds : List (SigEntry × Nat)) (f : Fn) (h : I.Hints) : Option Nat :=
  checkAndBoundMid I raBytes exits nX bounds h (f.mid lt)

/-- `compileModule` parameterized by `cfg : OptConfig` (`-O0` / `-O1` / `-O2` / pass ablations). -/
@[expose] def compileModuleWithCfg (cfg : OptConfig) (I : Isa) (lt : LegalTarget) (raBytes : Nat)
    (extCallees : List (SigEntry × Nat)) (exits : List Sym) (nX : Nat) :
    List Fn → List I.Hints → Except String (List I.Directive × List (Sym × Nat))
  | [], [] => .ok ([], [])
  | f :: fs, h :: hs =>
    let ef := f.earlyOptWith cfg
    if ef.body.supportsSource lt then
      let mf := Fn.midFromEarlyWithCfg cfg lt h.crossData ef
      let ext := mf.ext
      match Rega.lowerFn I h ext mf,
            checkAndBoundExt I raBytes exits nX extCallees h ext with
      | .ok c, some b =>
        match compileModuleWithCfg cfg I lt raBytes ((mf.sig, b) :: extCallees) exits nX fs hs with
        | .ok (cs, bs) => .ok (I.postPair c ++ cs, (f.name, b) :: bs)
        | .error e => .error e
      | .error e, _ => .error s!"{f.name}: {e}"
      | _, none => .error s!"{f.name}: unknown callee, undeclared exit, or stack overflow"
    else
      .error s!"{f.name}: unsupported source op for target"
  | _, _ => .error "compileModuleWithCfg: fn/hints length mismatch"

/-- Compile an acyclic callee-first list of functions with externally supplied `hints`, checking
source support (`supportsSource`), callee bounds (by legalized `SigEntry`), exit targets, and
64-bit stack bounds incrementally. -/
@[expose] def compileModule (I : Isa) (lt : LegalTarget) (raBytes : Nat)
    (extCallees : List (SigEntry × Nat)) (exits : List Sym) (nX : Nat) :
    List Fn → List I.Hints → Except String (List I.Directive × List (Sym × Nat))
  | [], [] => .ok ([], [])
  | f :: fs, h :: hs =>
    let ef := f.earlyOpt
    if ef.body.supportsSource lt then
      let mf := Fn.midFromEarlyWith lt h.crossData ef
      let ext := mf.ext
      match Rega.lowerFn I h ext mf,
            checkAndBoundExt I raBytes exits nX extCallees h ext with
      | .ok c, some b =>
        match compileModule I lt raBytes ((mf.sig, b) :: extCallees) exits nX fs hs with
        | .ok (cs, bs) => .ok (I.postPair c ++ cs, (f.name, b) :: bs)
        | .error e => .error e
      | .error e, _ => .error s!"{f.name}: {e}"
      | _, none => .error s!"{f.name}: unknown callee, undeclared exit, or stack overflow"
    else
      .error s!"{f.name}: unsupported source op for target"
  | _, _ => .error "compileModule: fn/hints length mismatch"

/-! ## Cross-function label hygiene, fast `Nodup`, and kernel check helpers -/

/-- Check whether a character list contains adjacent `'.' :: 'L'`. -/
@[expose] def hasDotLChars : List Char → Bool
  | '.' :: 'L' :: _ => true
  | _ :: cs => hasDotLChars cs
  | [] => false

/-- Structural check forbidding `".L"` anywhere in a symbol name, guaranteeing cross-function
disjointness of `Rega.lname f a` and `g` without scanning internal block labels. -/
@[expose] def fnNameOk (s : Sym) : Bool :=
  !(hasDotLChars s.toList)

/-- Fast kernel-reducible `Nodup` check on strings (reversing each string once so suffixes like
`.L14` vs `.L15` mismatch on the first character without building `Decidable` proof terms). -/
@[expose] def stringsNodup (ss : List String) : Bool :=
  listNodup (ss.map fun (s : String) => s.toList.reverse)

/-- Convenience `labelsNodup` checker built from `stringsNodup` for directive types with an
optional label extractor. -/
@[expose] def labelsNodupBy {D : Type} (labelOf? : D → Option Sym) (prog : List D) : Bool :=
  stringsNodup (prog.filterMap labelOf?)

/-- Kernel-reducible result check using structural `fnNameOk` + `stringsNodup (fnNames ++ exits)`
so cross-function label uniqueness requires no O(L²) scan over internal `.L` block labels. -/
@[expose] def checkCompileResult {D : Type} (label : Sym → D) (progSmall : List D → Bool)
    (res : Except String (List D × List (Sym × Nat)))
    (fnNames exits : List Sym) (maxBound : Nat) : Bool :=
  Except.casesOn res (fun _ => false) fun p =>
    let prog := p.1 ++ exits.map label
    fnNames.all fnNameOk &&
    exits.all fnNameOk &&
    stringsNodup (fnNames ++ exits) &&
    progSmall prog &&
    p.2.all (fun q => Nat.ble q.2 maxBound) &&
    fnNames.all (fun nm => (lookupFnBound p.2 nm).isSome)

/-- Variant of `checkCompileResult` using an explicit `labelsNodup` predicate over the emitted
directive stream (e.g. for targets that verify label uniqueness via `stringsNodup`). -/
@[expose] def checkCompileResultWithLabels {D : Type} (label : Sym → D)
    (labelsNodup progSmall : List D → Bool)
    (res : Except String (List D × List (Sym × Nat)))
    (fnNames exits : List Sym) (maxBound : Nat) : Bool :=
  Except.casesOn res (fun _ => false) fun p =>
    let prog := p.1 ++ exits.map label
    labelsNodup prog &&
    progSmall prog &&
    p.2.all (fun q => Nat.ble q.2 maxBound) &&
    fnNames.all (fun nm => (lookupFnBound p.2 nm).isSome)

/-- Extract the directive stream from a `compileModule` result. -/
@[expose] def extractCode {D : Type} (res : Except String (List D × List (Sym × Nat))) : List D :=
  Except.casesOn res (fun _ => []) Prod.fst

/-- Extract the stack-bound map from a `compileModule` result. -/
@[expose] def extractBounds {D : Type}
    (res : Except String (List D × List (Sym × Nat))) : List (Sym × Nat) :=
  Except.casesOn res (fun _ => []) Prod.snd

attribute [irreducible] extractCode extractBounds

/-- Reducible boolean tag for whether `I.postPair?` is installed (used to index `PostPairOkAux`
with a 0-argument `Bool` constructor so typeclass synthesis matches identity targets cleanly). -/
@[expose, reducible] def Isa.hasPostPair (I : Isa) : Bool :=
  Option.casesOn I.postPair? false (fun _ => true)

/-- Label-preservation obligation for `Isa.postPair` (factored out of `PostPairOk*Aux` to avoid
duplicating the quantified type across class eliminators). -/
@[expose] def PostPairLabelMemProp (T : Target) : Prop :=
  ∀ (ds : List T.Directive) (l : Sym),
    T.frame.label l ∈ ds → T.frame.label l ∈ T.toIsa.postPair ds

/-- Single-function lowering soundness obligation for `Isa.postPair`. -/
@[expose] def PostPairLowerFnProp (T : Target) : Prop :=
  ∀ (host : T.mach.Host) (hints : T.toIsa.Hints) (E : Rega.Ext)
    (f : Fn) (Γ : Env) (n nX : Nat) (bound : Sym → Nat)
    {origCode : List T.Directive} {k₀ : Nat},
    f.Wf → Rega.lowerFn T.toIsa hints E f = .ok origCode →
    (T.toIsa.postPair origCode).IsInfixAt (T.mach.prog host) k₀ →
    T.LabelsUnique host → Rega.effFrame T.toIsa hints E ≤ n → n + T.frame.raBytes ≤ 2 ^ 64 →
    (∀ g as bs, (g, as, bs) ∈ E.callees →
      T.FnSpec host g (Γ g as bs) (bound g) nX ∧
        Rega.effFrame T.toIsa hints E + T.frame.raBytes + bound g ≤ n) →
    (∀ g, g ∈ E.exits → T.Defined host g ∧ nX ≤ n) →
    T.FnSpec host f.name (Func.spec Γ f.body) n nX

/-- Indexed soundness contract for the target's optional `Isa.postPair?` pass. Indexing by
`Bool` (`hasPostPair`) lets `postPairOk_id` match `false` for every identity target (such as
`x64Target` and `x64ScalarTarget`) at reducible transparency without unfolding `FrameTarget`. -/
class PostPairOkAux (T : Target) (hasPP : Bool) : Prop where
  label_mem : T.toIsa.hasPostPair = hasPP → PostPairLabelMemProp T
  lowerFn_correct : T.toIsa.hasPostPair = hasPP → PostPairLowerFnProp T

/-- Soundness contract for the target's optional `Isa.postPair?` post-lowering directive pass.
Auto-synthesized via `postPairOk_id` for any target whose `postPair? = none` (e.g. x86-64), and
instantiated on Arm64 via `Arm64.lowerFn_pair_correct`. -/
abbrev PostPairOk (T : Target) : Prop := PostPairOkAux T T.toIsa.hasPostPair

theorem PostPairOk.label_mem {T : Target} [h : PostPairOk T]
    (ds : List T.Directive) (l : Sym) :
    T.frame.label l ∈ ds → T.frame.label l ∈ T.toIsa.postPair ds :=
  @PostPairOkAux.label_mem T T.toIsa.hasPostPair h rfl ds l

theorem PostPairOk.lowerFn_correct {T : Target} [h : PostPairOk T]
    (host : T.mach.Host) (hints : T.toIsa.Hints) (E : Rega.Ext)
    (f : Fn) (Γ : Env) (n nX : Nat) (bound : Sym → Nat)
    {origCode : List T.Directive} {k₀ : Nat}
    (hwf : f.Wf) (hl : Rega.lowerFn T.toIsa hints E f = .ok origCode)
    (hc : (T.toIsa.postPair origCode).IsInfixAt (T.mach.prog host) k₀)
    (hu : T.LabelsUnique host) (hfr : Rega.effFrame T.toIsa hints E ≤ n)
    (hn : n + T.frame.raBytes ≤ 2 ^ 64)
    (hcal : ∀ g as bs, (g, as, bs) ∈ E.callees →
      T.FnSpec host g (Γ g as bs) (bound g) nX ∧
        Rega.effFrame T.toIsa hints E + T.frame.raBytes + bound g ≤ n)
    (hex : ∀ g, g ∈ E.exits → T.Defined host g ∧ nX ≤ n) :
    T.FnSpec host f.name (Func.spec Γ f.body) n nX :=
  @PostPairOkAux.lowerFn_correct T T.toIsa.hasPostPair h rfl host hints E f Γ n nX bound
    origCode k₀ hwf hl hc hu hfr hn hcal hex

/-! ## Table-aware (`*Tables`) mid-end, lowering, and module-compilation siblings (`IC-4a`) -/

/-- Insert `tbl` into `ts` if not already present (by `CallTable.beq`). -/
@[expose] def addCallTable (tbl : CallTable) (ts : List CallTable) : List CallTable :=
  if ts.any (CallTable.beq tbl) then ts else tbl :: ts

mutual
/-- Collect deduplicated `CallTable` descriptors reachable during `Rega.lowerExpr` traversal
(pruning the statically dead arm of `.jnz (.imm b)`). -/
@[expose] def Expr.tablesAux {rs : List Ty} (e : Expr (fun _ => Unit) (fun _ => Unit) rs)
    (acc : List CallTable) : List CallTable :=
  Expr.casesOn e
    (fun {ts} _ k => Expr.tablesAux (k (Tup.units ts)) acc)
    (fun _ k => Expr.tablesAux (k ()) acc)
    (fun _ k => Expr.tablesAux (k ()) acc)
    (fun _ _ k => Expr.tablesAux (k ()) acc)
    (fun {_} _ _ k => Expr.tablesAux k acc)
    (fun _ {_ bs} _ k _ => Expr.tablesAux (k (Tup.units bs)) acc)
    (fun tbl {_ bs} _ _ k => Expr.tablesAux (k (Tup.units bs)) (addCallTable tbl acc))
    (fun _ {_ bs} _ k => Expr.tablesAux (k (Tup.units bs)) acc)
    (fun _ _ {ts} body k => Expr.tablesAux (k (Tup.units ts)) (Expr.tablesAux (body () ()) acc))
    (fun c t e' =>
      Arg.casesOn c
        (fun _ => Expr.tablesAux t (Expr.tablesAux e' acc))
        (fun b => if b then Expr.tablesAux t acc else Expr.tablesAux e' acc))
    (fun {_} _ _ => acc)
    (fun _ => acc)
    (fun _ {_} _ => acc)
    acc
    (fun {sig} bodies k =>
      let ls := Tup.units sig
      Blocks.tablesAux (bodies ls) (Expr.tablesAux (k ls) acc))
termination_by structural e

/-- Mutual helper for `Expr.tablesAux` over `Blocks`. -/
@[expose] def Blocks.tablesAux {rs : List Ty} {sig : List (List Ty)}
    (bs : Blocks (fun _ => Unit) (fun _ => Unit) rs sig) (acc : List CallTable) : List CallTable :=
  Blocks.casesOn bs
    acc
    (fun {ts _} b rest => Blocks.tablesAux rest (Expr.tablesAux (b (Tup.units ts)) acc))
termination_by structural bs
end

/-- Extract deduplicated `CallTable`s referenced by a typed function `f`. -/
@[expose] def Fn.tables (f : Fn) : List CallTable :=
  (Expr.tablesAux (f.body (fun _ => Unit) (fun _ => Unit) (Tup.units f.as)) []).reverse

/-- Collect deduplicated `CallTable`s across a list of lowered functions in first-seen order. -/
def collectFnsTables (fs : List Fn) : List CallTable :=
  (fs.foldl (fun acc f => f.tables.foldl (fun a t => addCallTable t a) acc) []).reverse

/-- Check that every `CallTable` in `used` appears verbatim in `allowed`. -/
@[expose] def checkTablesIn (used allowed : List CallTable) : Bool :=
  used.all (fun t => allowed.any (CallTable.beq t))

/-- Emit `.text` trampoline directives for all `tables` in order. -/
@[expose] def emitTables (I : Isa) (tables : List CallTable) : List I.Directive :=
  tables.flatMap I.frame.emitTable

/-- Table-aware pre-`lateCondThread` prefix (`legalTables → lateCorePre → lateCorePost →
lateCfgPreWith → lateLoopRotate`). -/
@[expose, reducible] def Fn.midStagePreTables (lt : LegalTarget) (ef : Fn) : Fn :=
  let lf := ef.legalTables lt
  let s1 := Fn.renorm ⟨lf.name, lf.as, lf.rs, Func.lateCorePre lf.body⟩
  let s2 := Fn.renorm ⟨s1.name, s1.as, s1.rs, Func.lateCorePost s1.body⟩
  let s3 := Fn.renorm ⟨s2.name, s2.as, s2.rs,
    Func.lateCfgPreWith lt.foldAddrDisp (lt.keepsPacked v4i32) s2.body⟩
  Fn.renorm ⟨s3.name, s3.as, s3.rs, Func.lateLoopRotate s3.body⟩

/-- Table-aware post-`earlyOpt` mid-end pipeline (`Fn.legalTables lt → lateOpt`). -/
@[expose] def Fn.midStageTables (lt : LegalTarget) (ef : Fn) :
    MidBody (lt.legalSig ef.as) (lt.legalSig ef.rs) :=
  let s4 := Fn.midStagePreTables lt ef
  ⟨(Fn.renorm ⟨s4.name, s4.as, s4.rs, Func.lateCondThread s4.body⟩).body⟩

theorem Fn.midStageTables_eq (lt : LegalTarget) (ef : Fn) :
    (Fn.midStageTables lt ef).body =
      Func.renorm (Func.lateCondThread (Func.renorm (Func.lateLoopRotate
        (Func.renorm (Func.lateCfgPreWith lt.foldAddrDisp (lt.keepsPacked v4i32)
          (Func.renorm (Func.lateCorePost
            (Func.renorm (Func.lateCorePre (Func.legalTables lt ef.body)))))))))) := by
  dsimp only [Fn.midStageTables, Fn.midStagePreTables, Fn.renorm, Fn.legalTables, Fn.legal,
    Func.legalTables, Func.renorm]

attribute [irreducible] Fn.midStageTables

/-- Table-aware `Fn.midFromEarly`. -/
@[expose] def Fn.midFromEarlyTables (lt : LegalTarget) (ef : Fn) : Fn :=
  ⟨ef.name, lt.legalSig ef.as, lt.legalSig ef.rs, (Fn.midStageTables lt ef).body⟩

/-- Table-aware `Fn.mid` (`earlyOpt → LegalTables lt → lateOpt`). -/
@[expose] def Fn.midTables (lt : LegalTarget) (f : Fn) : Fn :=
  Fn.midFromEarlyTables lt f.earlyOpt

/-- Table-aware `Fn.midStageWith` accepting optional `CrossPlan` pairs. -/
@[expose] def Fn.midStageWithTables (lt : LegalTarget)
    (p12? p34? : Option (CondThreadOpt.CrossPlan × CondThreadOpt.CrossPlan)) (ef : Fn) :
    MidBody (lt.legalSig ef.as) (lt.legalSig ef.rs) :=
  let fallback (_ : Unit) : MidBody (lt.legalSig ef.as) (lt.legalSig ef.rs) :=
    let s4 := Fn.midStagePreTables lt ef
    ⟨(Fn.renorm ⟨s4.name, s4.as, s4.rs, Func.lateCondThreadWith p12? p34? s4.body⟩).body⟩
  Option.casesOn p12?
    (Option.casesOn p34? (Fn.midStageTables lt ef) (fun _ => fallback ()))
    (fun _ => fallback ())

theorem Fn.midStageWithTables_eq (lt : LegalTarget)
    (p12? p34? : Option (CondThreadOpt.CrossPlan × CondThreadOpt.CrossPlan)) (ef : Fn) :
    (Fn.midStageWithTables lt p12? p34? ef).body =
      Func.renorm (Func.lateCondThreadWith p12? p34? (Func.renorm (Func.lateLoopRotate
        (Func.renorm (Func.lateCfgPreWith lt.foldAddrDisp (lt.keepsPacked v4i32)
          (Func.renorm (Func.lateCorePost
            (Func.renorm (Func.lateCorePre (Func.legalTables lt ef.body)))))))))) := by
  unfold Fn.midStageWithTables
  cases p12? <;> cases p34?
  · rw [Fn.midStageTables_eq, Func.lateCondThreadWith_eq, Func.lateCondThread_eq]
  all_goals dsimp only [Fn.midStagePreTables, Fn.renorm, Fn.legalTables, Fn.legal,
    Func.legalTables, Func.renorm]

attribute [irreducible] Fn.midStageWithTables

/-- Table-aware `Fn.midStageWithCfg`. -/
@[expose] def Fn.midStageWithCfgTables (cfg : OptConfig) (lt : LegalTarget)
    (p12? p34? : Option (CondThreadOpt.CrossPlan × CondThreadOpt.CrossPlan)) (ef : Fn) :
    MidBody (lt.legalSig ef.as) (lt.legalSig ef.rs) :=
  let lf := ef.legalTables lt
  if !cfg.enableLate then ⟨(Fn.renorm lf).body⟩
  else
    let s1 := Fn.renorm ⟨lf.name, lf.as, lf.rs, Func.lateCorePreWith cfg lf.body⟩
    let s2 := Fn.renorm ⟨s1.name, s1.as, s1.rs, Func.lateCorePostWith cfg s1.body⟩
    let s3 :=
      Fn.renorm ⟨s2.name, s2.as, s2.rs,
        Func.lateCfgPreWithCfg cfg lt.foldAddrDisp (lt.keepsPacked v4i32) s2.body⟩
    let s4 := Fn.renorm ⟨s3.name, s3.as, s3.rs, Func.lateLoopRotateWith cfg s3.body⟩
    ⟨(Fn.renorm ⟨s4.name, s4.as, s4.rs, Func.lateCondThreadWithCfg cfg p12? p34? s4.body⟩).body⟩

theorem Fn.midStageWithCfgTables_eq (cfg : OptConfig) (lt : LegalTarget)
    (p12? p34? : Option (CondThreadOpt.CrossPlan × CondThreadOpt.CrossPlan)) (ef : Fn) :
    (Fn.midStageWithCfgTables cfg lt p12? p34? ef).body =
      if !cfg.enableLate then Func.renorm (Func.legalTables lt ef.body)
      else
        Func.renorm (Func.lateCondThreadWithCfg cfg p12? p34?
          (Func.renorm (Func.lateLoopRotateWith cfg
            (Func.renorm (Func.lateCfgPreWithCfg cfg lt.foldAddrDisp (lt.keepsPacked v4i32)
              (Func.renorm (Func.lateCorePostWith cfg
                (Func.renorm (Func.lateCorePreWith cfg (Func.legalTables lt ef.body)))))))))) := by
  dsimp only [Fn.midStageWithCfgTables, Fn.renorm, Fn.legalTables, Fn.legal, Func.legalTables,
    Func.renorm]
  cases cfg.enableLate <;> rfl

attribute [irreducible] Fn.midStageWithCfgTables

/-- Table-aware `Fn.midFromEarlyWithCfg`. -/
@[expose] def Fn.midFromEarlyWithCfgTables (cfg : OptConfig) (lt : LegalTarget)
    (crossData : List Nat) (ef : Fn) : Fn :=
  ⟨ef.name, lt.legalSig ef.as, lt.legalSig ef.rs,
    if !cfg.enableLate || crossData.isEmpty then (Fn.midStageWithCfgTables cfg lt none none ef).body
    else
      Option.casesOn (CondThreadOpt.decodeCrossPlans crossData)
        (Fn.midStageWithCfgTables cfg lt none none ef).body
        (fun p => (Fn.midStageWithCfgTables cfg lt (some (p.1, p.2.1)) p.2.2 ef).body)⟩

/-- Table-aware `Fn.midWithCfg`. -/
@[expose] def Fn.midWithCfgTables (cfg : OptConfig) (lt : LegalTarget) (crossData : List Nat)
    (f : Fn) : Fn :=
  Fn.midFromEarlyWithCfgTables cfg lt crossData (f.earlyOptWith cfg)

/-- Table-aware `Fn.midFromEarlyWith`. -/
@[expose] def Fn.midFromEarlyWithTables (lt : LegalTarget) (crossData : List Nat) (ef : Fn) : Fn :=
  ⟨ef.name, lt.legalSig ef.as, lt.legalSig ef.rs,
    if crossData.isEmpty then (Fn.midStageTables lt ef).body
    else
      Option.casesOn (CondThreadOpt.decodeCrossPlans crossData)
        (Fn.midStageTables lt ef).body
        (fun p => (Fn.midStageWithTables lt (some (p.1, p.2.1)) p.2.2 ef).body)⟩

/-- Table-aware `Fn.midWith`. -/
@[expose] def Fn.midWithTables (lt : LegalTarget) (crossData : List Nat) (f : Fn) : Fn :=
  Fn.midFromEarlyWithTables lt crossData f.earlyOpt

/-- Shared table-aware single-function backend lowering (`midFn → Rega.lowerFn ... mf.tables →
I.postPair`). -/
@[expose, reducible] def compileFnWithMidTables (I : Isa) (midFn : I.Hints → Fn → Fn)
    (hints : I.Hints) (f : Fn) : Except String (List I.Directive) :=
  let mf := midFn hints f
  match Rega.lowerFn I hints mf.ext mf mf.tables with
  | .ok c => .ok (I.postPair c)
  | .error e => .error e

/-- Table-aware `compileFn`. -/
@[expose] def compileFnTables (I : Isa) (lt : LegalTarget) (hints : I.Hints) (f : Fn) :
    Except String (List I.Directive) :=
  compileFnWithMidTables I (fun _ fn => fn.midTables lt) hints f

/-- Table-aware `compileFnWithCfg`. -/
@[expose] def compileFnWithCfgTables (cfg : OptConfig) (I : Isa) (lt : LegalTarget)
    (hints : I.Hints) (f : Fn) : Except String (List I.Directive) :=
  compileFnWithMidTables I (fun h fn => Fn.midWithCfgTables cfg lt h.crossData fn) hints f

/-- Table-aware `compileFnWith`. -/
@[expose] def compileFnWithTables (I : Isa) (lt : LegalTarget) (hints : I.Hints) (f : Fn) :
    Except String (List I.Directive) :=
  compileFnWithMidTables I (fun h fn => Fn.midWithTables lt h.crossData fn) hints f

/-- Table-aware `compile`. -/
@[expose] def compileTables (I : Isa) (lt : LegalTarget) :
    List Fn → List I.Hints → Except String (List I.Directive) :=
  compileList I (compileFnTables I lt)

/-- Table-aware `compileWith`. -/
@[expose] def compileWithTables (I : Isa) (lt : LegalTarget) :
    List Fn → List I.Hints → Except String (List I.Directive) :=
  compileList I (compileFnWithTables I lt)

/-- Table-aware `compileWithCfg`. -/
def compileWithCfgTables (cfg : OptConfig) (I : Isa) (lt : LegalTarget) :
    List Fn → List I.Hints → Except String (List I.Directive) :=
  compileList I (compileFnWithCfgTables cfg I lt)

/-- Table-aware `checkAndBoundExt` accounting for `fnTables` in `Rega.effFrame` (Pitfall 5). -/
@[expose] def checkAndBoundExtTables (I : Isa) (raBytes : Nat) (exits : List Sym) (nX : Nat)
    (bounds : List (SigEntry × Nat)) (h : I.Hints) (ext : Rega.Ext)
    (fnTables : List CallTable) : Option Nat :=
  match calleesBound (Rega.effFrame I h ext fnTables) raBytes bounds ext.callees with
  | none => none
  | some n₁ =>
    if ext.exits.all (fun g => exits.contains g) then
      let n := if ext.exits.isEmpty then n₁ else Nat.max n₁ nX
      if Nat.ble (n + raBytes) (2 ^ 64) then some n else none
    else none

/-- Table-aware `checkAndBoundMid`. -/
def checkAndBoundMidTables (I : Isa) (raBytes : Nat) (exits : List Sym) (nX : Nat)
    (bounds : List (SigEntry × Nat)) (h : I.Hints) (mf : Fn) : Option Nat :=
  checkAndBoundExtTables I raBytes exits nX bounds h mf.ext mf.tables

/-- Table-aware `checkAndBound`. -/
def checkAndBoundTables (I : Isa) (lt : LegalTarget) (raBytes : Nat) (exits : List Sym)
    (nX : Nat) (bounds : List (SigEntry × Nat)) (f : Fn) (h : I.Hints) : Option Nat :=
  checkAndBoundMidTables I raBytes exits nX bounds h (f.midTables lt)

/-- Per-chunk function-list lowering helper for `compileModuleWithCfgTables` (before appending
`emitTables I tables`). -/
@[expose] def compileModuleWithCfgTablesAux (cfg : OptConfig) (I : Isa) (lt : LegalTarget)
    (raBytes : Nat) (extCallees : List (SigEntry × Nat)) (exits : List Sym) (nX : Nat)
    (tables : List CallTable) :
    List Fn → List I.Hints → Except String (List I.Directive × List (Sym × Nat))
  | [], [] => .ok ([], [])
  | f :: fs, h :: hs =>
    let ef := f.earlyOptWith cfg
    if ef.body.supportsSourceTables lt then
      let mf := Fn.midFromEarlyWithCfgTables cfg lt h.crossData ef
      let ext := mf.ext
      let ftbls := mf.tables
      if checkTablesIn ftbls tables then
        match Rega.lowerFn I h ext mf ftbls,
              checkAndBoundExtTables I raBytes exits nX extCallees h ext ftbls with
        | .ok c, some b =>
          match compileModuleWithCfgTablesAux cfg I lt raBytes ((mf.sig, b) :: extCallees)
              exits nX tables fs hs with
          | .ok (cs, bs) => .ok (I.postPair c ++ cs, (f.name, b) :: bs)
          | .error e => .error e
        | .error e, _ => .error s!"{f.name}: {e}"
        | _, none => .error s!"{f.name}: unknown callee, undeclared exit, or stack overflow"
      else
        .error s!"{f.name}: undeclared call table"
    else
      .error s!"{f.name}: unsupported source op for target"
  | _, _ => .error "compileModuleWithCfgTables: fn/hints length mismatch"

/-- Config-parameterized `compileModuleTables` appending `emitTables I tables`. -/
@[expose] def compileModuleWithCfgTables (cfg : OptConfig) (I : Isa) (lt : LegalTarget)
    (raBytes : Nat) (extCallees : List (SigEntry × Nat)) (exits : List Sym) (nX : Nat)
    (tables : List CallTable) (fs : List Fn) (hs : List I.Hints) :
    Except String (List I.Directive × List (Sym × Nat)) :=
  match compileModuleWithCfgTablesAux cfg I lt raBytes extCallees exits nX tables fs hs with
  | .ok (cs, bs) => .ok (cs ++ emitTables I tables, bs)
  | .error e => .error e

/-- Per-chunk function-list lowering helper for `compileModuleTables` (before appending
`emitTables I tables` once at the module/linked level). -/
@[expose] def compileModuleTablesAux (I : Isa) (lt : LegalTarget) (raBytes : Nat)
    (extCallees : List (SigEntry × Nat)) (exits : List Sym) (nX : Nat)
    (tables : List CallTable) :
    List Fn → List I.Hints → Except String (List I.Directive × List (Sym × Nat))
  | [], [] => .ok ([], [])
  | f :: fs, h :: hs =>
    let ef := f.earlyOpt
    if ef.body.supportsSourceTables lt then
      let mf := Fn.midFromEarlyWithTables lt h.crossData ef
      let ext := mf.ext
      let ftbls := mf.tables
      if checkTablesIn ftbls tables then
        match Rega.lowerFn I h ext mf ftbls,
              checkAndBoundExtTables I raBytes exits nX extCallees h ext ftbls with
        | .ok c, some b =>
          match compileModuleTablesAux I lt raBytes ((mf.sig, b) :: extCallees)
              exits nX tables fs hs with
          | .ok (cs, bs) => .ok (I.postPair c ++ cs, (f.name, b) :: bs)
          | .error e => .error e
        | .error e, _ => .error s!"{f.name}: {e}"
        | _, none => .error s!"{f.name}: unknown callee, undeclared exit, or stack overflow"
      else
        .error s!"{f.name}: undeclared call table"
    else
      .error s!"{f.name}: unsupported source op for target"
  | _, _ => .error "compileModuleTables: fn/hints length mismatch"

/-- Compile an acyclic callee-first list of functions supporting `.callTable` indirect dispatch
against declared `tables`, appending `.text` trampoline tables `emitTables I tables`. -/
@[expose] def compileModuleTables (I : Isa) (lt : LegalTarget) (raBytes : Nat)
    (extCallees : List (SigEntry × Nat)) (exits : List Sym) (nX : Nat)
    (tables : List CallTable) (fs : List Fn) (hs : List I.Hints) :
    Except String (List I.Directive × List (Sym × Nat)) :=
  match compileModuleTablesAux I lt raBytes extCallees exits nX tables fs hs with
  | .ok (cs, bs) => .ok (cs ++ emitTables I tables, bs)
  | .error e => .error e

/-- Stack-argument-aware `checkAndBoundExtTables`: accounts for `k_in` incoming 8-byte stack
argument slots (`n + raBytes + 8 * k_in ≤ 2 ^ 64`; reduces to `n + raBytes` when `k_in = 0`). -/
@[expose] def checkAndBoundExtStack (I : Isa) (raBytes : Nat) (exits : List Sym) (nX : Nat)
    (bounds : List (SigEntry × Nat)) (h : I.Hints) (ext : Rega.Ext)
    (fnTables : List CallTable) (k_in : Nat := 0) : Option Nat :=
  match calleesBound (Rega.effFrameStack I h ext fnTables k_in) raBytes bounds ext.callees with
  | none => none
  | some n₁ =>
    if ext.exits.all (fun g => exits.contains g) then
      let n := if ext.exits.isEmpty then n₁ else Nat.max n₁ nX
      if Nat.ble (n + raBytes + 8 * k_in) (2 ^ 64) then some n else none
    else none

/-- Per-chunk function-list lowering helper for `compileModuleTablesStack` (emitting `lowerFnStack`
directly without `postPair`, before appending `emitTables I tables`). -/
@[expose] def compileModuleTablesStackAux (I : Isa) (lt : LegalTarget) (raBytes : Nat)
    (extCallees : List (SigEntry × Nat)) (exits : List Sym) (nX : Nat)
    (tables : List CallTable) :
    List Fn → List I.Hints → Except String (List I.Directive × List (Sym × Nat))
  | [], [] => .ok ([], [])
  | f :: fs, h :: hs =>
    let ef := f.earlyOpt
    if ef.body.supportsSourceTables lt then
      let mf := Fn.midFromEarlyWithTables lt h.crossData ef
      let ext := mf.ext
      let ftbls := mf.tables
      let k_in := I.stackArgCount mf.as
      if checkTablesIn ftbls tables then
        match Rega.lowerFnStack I h ext mf ftbls,
              checkAndBoundExtStack I raBytes exits nX extCallees h ext ftbls k_in with
        | .ok c, some b =>
          match compileModuleTablesStackAux I lt raBytes ((mf.sig, b) :: extCallees)
              exits nX tables fs hs with
          | .ok (cs, bs) => .ok (c ++ cs, (f.name, b) :: bs)
          | .error e => .error e
        | .error e, _ => .error s!"{f.name}: {e}"
        | _, none => .error s!"{f.name}: unknown callee, undeclared exit, or stack overflow"
      else
        .error s!"{f.name}: undeclared call table"
    else
      .error s!"{f.name}: unsupported source op for target"
  | _, _ => .error "compileModuleTablesStack: fn/hints length mismatch"

/-- Compile an acyclic callee-first list of functions supporting `.callTable` indirect dispatch
and native stack-passed arguments (`>6` x86-64 / `>8` Arm64), appending `emitTables I tables`. -/
@[expose] def compileModuleTablesStack (I : Isa) (lt : LegalTarget) (raBytes : Nat)
    (extCallees : List (SigEntry × Nat)) (exits : List Sym) (nX : Nat)
    (tables : List CallTable) (fs : List Fn) (hs : List I.Hints) :
    Except String (List I.Directive × List (Sym × Nat)) :=
  match compileModuleTablesStackAux I lt raBytes extCallees exits nX tables fs hs with
  | .ok (cs, bs) => .ok (cs ++ emitTables I tables, bs)
  | .error e => .error e

/-- Structural result checker for `compileModuleTables`, validating `fnNameOk` and pairwise
distinctness across `fnNames ++ tableNames ++ exits`. -/
@[expose] def checkCompileTablesResult {D : Type} (label : Sym → D) (progSmall : List D → Bool)
    (res : Except String (List D × List (Sym × Nat)))
    (fnNames tableNames exits : List Sym) (maxBound : Nat) : Bool :=
  Except.casesOn res (fun _ => false) fun p =>
    let prog := p.1 ++ exits.map label
    fnNames.all fnNameOk &&
    tableNames.all fnNameOk &&
    exits.all fnNameOk &&
    stringsNodup (fnNames ++ tableNames ++ exits) &&
    progSmall prog &&
    p.2.all (fun q => Nat.ble q.2 maxBound) &&
    fnNames.all (fun nm => (lookupFnBound p.2 nm).isSome)

/-- Variant of `checkCompileTablesResult` using an explicit `labelsNodup` directive checker. -/
@[expose] def checkCompileTablesResultWithLabels {D : Type} (label : Sym → D)
    (labelsNodup progSmall : List D → Bool)
    (res : Except String (List D × List (Sym × Nat)))
    (fnNames tableNames exits : List Sym) (maxBound : Nat) : Bool :=
  Except.casesOn res (fun _ => false) fun p =>
    let prog := p.1 ++ exits.map label
    stringsNodup (fnNames ++ tableNames ++ exits) &&
    labelsNodup prog &&
    progSmall prog &&
    p.2.all (fun q => Nat.ble q.2 maxBound) &&
    fnNames.all (fun nm => (lookupFnBound p.2 nm).isSome)

/-- Structural label-hygiene predicate for `I.frame.emitTable`: each emitted jump table begins
with `I.frame.label tbl.name` followed only by non-label directives (`Rega.NoLab`). -/
@[expose] def EmitTableClean (I : Isa) : Prop :=
  ∀ (tbl : CallTable), ∃ body,
    I.frame.emitTable tbl = I.frame.label tbl.name :: body ∧ Rega.NoLab I body

/-- Table-aware single-function lowering soundness obligation for `Isa.postPair`. -/
@[expose] def PostPairLowerFnTablesProp (T : Target) : Prop :=
  ∀ (host : T.mach.Host) (hints : T.toIsa.Hints) (E : Rega.Ext)
    (tables : List CallTable) (f : Fn) (Γ : Env) (n nX : Nat) (bound : Sym → Nat)
    {origCode : List T.Directive} {k₀ : Nat},
    f.Wf → Rega.lowerFn T.toIsa hints E f tables = .ok origCode →
    (T.toIsa.postPair origCode).IsInfixAt (T.mach.prog host) k₀ →
    T.LabelsUnique host → Rega.effFrame T.toIsa hints E tables ≤ n →
    n + T.frame.raBytes ≤ 2 ^ 64 →
    (∀ g as bs, (g, as, bs) ∈ E.callees →
      T.FnSpec host g (Γ g as bs) (bound g) nX ∧
        Rega.effFrame T.toIsa hints E tables + T.frame.raBytes + bound g ≤ n) →
    (∀ g, g ∈ E.exits → T.Defined host g ∧ nX ≤ n) →
    T.TablesOk host tables →
    T.FnSpec host f.name (Func.spec Γ f.body) n nX

/-- Indexed table-aware soundness contract for `Isa.postPair?` (`Ruling Q1`). -/
class PostPairOkTablesAux (T : Target) (hasPP : Bool) : Prop where
  label_mem : T.toIsa.hasPostPair = hasPP → PostPairLabelMemProp T
  lowerFn_tables_correct : T.toIsa.hasPostPair = hasPP → PostPairLowerFnTablesProp T

/-- Table-aware soundness contract for `Isa.postPair?` (`Ruling Q1`). -/
abbrev PostPairOkTables (T : Target) : Prop := PostPairOkTablesAux T T.toIsa.hasPostPair

theorem PostPairOkTables.label_mem {T : Target} [h : PostPairOkTables T]
    (ds : List T.Directive) (l : Sym) :
    T.frame.label l ∈ ds → T.frame.label l ∈ T.toIsa.postPair ds :=
  @PostPairOkTablesAux.label_mem T T.toIsa.hasPostPair h rfl ds l

theorem PostPairOkTables.lowerFn_tables_correct {T : Target} [h : PostPairOkTables T]
    (host : T.mach.Host) (hints : T.toIsa.Hints) (E : Rega.Ext)
    (tables : List CallTable) (f : Fn) (Γ : Env) (n nX : Nat) (bound : Sym → Nat)
    {origCode : List T.Directive} {k₀ : Nat}
    (hwf : f.Wf) (hl : Rega.lowerFn T.toIsa hints E f tables = .ok origCode)
    (hc : (T.toIsa.postPair origCode).IsInfixAt (T.mach.prog host) k₀)
    (hu : T.LabelsUnique host) (hfr : Rega.effFrame T.toIsa hints E tables ≤ n)
    (hn : n + T.frame.raBytes ≤ 2 ^ 64)
    (hcal : ∀ g as bs, (g, as, bs) ∈ E.callees →
      T.FnSpec host g (Γ g as bs) (bound g) nX ∧
        Rega.effFrame T.toIsa hints E tables + T.frame.raBytes + bound g ≤ n)
    (hex : ∀ g, g ∈ E.exits → T.Defined host g ∧ nX ≤ n)
    (htables : T.TablesOk host tables) :
    T.FnSpec host f.name (Func.spec Γ f.body) n nX :=
  @PostPairOkTablesAux.lowerFn_tables_correct T T.toIsa.hasPostPair h rfl host hints E tables f Γ
    n nX bound origCode k₀ hwf hl hc hu hfr hn hcal hex htables

/-- Every `PostPairOkTables T` target also satisfies 0-table `PostPairOk T`. -/
theorem PostPairOkTables.toPostPairOk {T : Target} [h : PostPairOkTables T] : PostPairOk T where
  label_mem hpp := @PostPairOkTablesAux.label_mem T T.toIsa.hasPostPair h hpp
  lowerFn_correct hpp host hints E f Γ n nX bound {_ _} hwf hl hc hu hfr hn hcal hex :=
    @PostPairOkTablesAux.lowerFn_tables_correct T T.toIsa.hasPostPair h hpp host hints E [] f Γ
      n nX bound _ _ hwf hl hc hu hfr hn hcal hex (T.TablesOk_nil host)

end LeanQbe.T
