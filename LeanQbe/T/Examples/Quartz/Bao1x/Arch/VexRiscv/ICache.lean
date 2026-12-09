/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Arch.Prelude
public import LeanQbe.T.Examples.Quartz.Bao1x.Arch.WfHelpers
public import LeanQbe.T.Examples.Quartz.Bao1x.Arch.VexRiscv.CacheCommon
meta import LeanQbe.T.Examples.Quartz.Elab.QuartzTermElab
meta import LeanQbe.T.Examples.Quartz.Elab.EnumElab
meta import LeanQbe.T.Examples.Quartz.Elab.StructElab

/-!
# VexRiscv Instruction Cache V2 (`LeanQbe.T.Examples.Quartz.Bao1x.Arch.VexRiscv.ICache`)

Pure architectural Quartz V2 specification for the `114`-flop 4-way set-associative, 16 KiB
`InstructionCache` refactored on `CacheCommon.icacheCfg` and `.array T 4` (Spec v2 §2, §4,
Decisions 7, 8, 13, 17, 18):

- **State (`ICacheState`, `114` FF, `hasNoPadding = true`, zero dummy bits):**
    - `decode` (`70` FF): `fetchData`(32) + `mmu = {tlb(24), pageOff(12)}`(36) + `hitValid`(1) +
    `hitError`(1).
  - `loader` (`44` FF): `valid`(1) + `lineAddr`(27) + `hadError`(1) + `flushPending`(1) +
    `flushCounter`(8) + `flushReadyPrev`(1) + `cmdSent`(1) + `wayToAllocate`(2,
    `icacheCfg.victimMode`) +
    `wordIndex`(2, `icacheCfg.beatW`).
  - **Totalized `FetchOutcome` enum** (`ok | error | cacheMiss | mmuException | mmuRefilling |
  reserved5..7`).
- **Wave-2 `icacheLookup`:** 4-way physical tag lookup via `CacheCommon.wayHits4` +
  `CacheCommon.oneHotSelect4` (preserving silicon OR-of-indices way selection per Spec v2 §5),
  with post-latch Sv32 fault classification cleanly delegated to `itlbFaultClass` (Decision 17).
- **Wave-4 `icacheNext` (explicit top-level `rst : .bool`):** instantiates `CacheCommon.icacheCfg`
  (`beatLast`, `beatStep`, `victimStep`, `victimWayMask4`, `stepFlushCounter`, `tagWriteMux`,
  `mkWayRamFanout4`) to produce `(ICacheState, .array BankRamCmd 4, .array TagRamCmd 4)`.

Strictly RTL + `.Wf` proofs only (functional/invariant proofs live in
`LeanQbe.T.Examples.Quartz.Bao1x.Verify/`).
-/

set_option autoImplicit false
set_option maxRecDepth 200000

namespace LeanQbe.T.Examples.Quartz.Bao1x.Arch.VexRiscv.ICache

open LeanQbe.T.Examples.Quartz
open LeanQbe.T.Examples.Quartz.Backend (QCombModule)
open LeanQbe.T.Examples.Quartz.Elab
open LeanQbe.T.Examples.Quartz.Bao1x.Arch
open LeanQbe.T.Examples.Quartz.Bao1x.Arch.VexRiscv.CacheCommon

public section

-- 1. Totalized `FetchOutcome` Enum & Zero-Padding State Records (`quartz_struct!`, camelCase)

quartz_enum! (width := 3) FetchOutcome where
  | ok           := 0
  | error        := 1
  | cacheMiss    := 2
  | mmuException := 3
  | mmuRefilling := 4
  | reserved5    := 5
  | reserved6    := 6
  | reserved7    := 7

quartz_struct! ITlbLatchRec where
  ppn       : BitVec 20
  isPaging  : BitVec 1
  allowExec : BitVec 1
  exception : BitVec 1
  refilling : BitVec 1

quartz_struct! ICacheMmuLatchRec where
  tlb     : ITlbLatchRec
  pageOff : BitVec 12

quartz_struct! ICacheDecodeStateRec where
  fetchData : BitVec 32
  mmu       : ICacheMmuLatchRec
  hitValid  : BitVec 1
  hitError  : BitVec 1

quartz_struct! ICacheLoaderStateRec where
  valid          : BitVec 1
  lineAddr       : BitVec 27
  hadError       : BitVec 1
  flushPending   : BitVec 1
  flushCounter   : BitVec 8
  flushReadyPrev : BitVec 1
  cmdSent        : BitVec 1
  wayToAllocate  : BitVec 2
  wordIndex      : BitVec 2

quartz_struct! ICacheStateRec where
  decode : ICacheDecodeStateRec
  loader : ICacheLoaderStateRec

quartz_struct! ITlbFaultOutRec where
  mmuFault     : BitVec 1
  nonPagingErr : BitVec 1
  mmuException : BitVec 1

quartz_struct! ICacheHitOutRec where
  valid : BitVec 1
  error : BitVec 1
  word  : BitVec 32

quartz_struct! ICacheLookupOutRec where
  prefetchHalt       : BitVec 1
  fetchData          : BitVec 32
  fetchPhysAddr      : BitVec 32
  decodePhysAddr     : BitVec 32
  decodeData         : BitVec 32
  decodeCacheMiss    : BitVec 1
  decodeError        : BitVec 1
  decodeMmuRefilling : BitVec 1
  decodeMmuException : BitVec 1
  outcome            : FetchOutcome
  memCmdValid        : BitVec 1
  memCmdAddr         : BitVec 32
  memCmdSize         : BitVec 3
  hit                : ICacheHitOutRec

quartz_struct! ICacheNextCtrlInRec where
  flush       : BitVec 1
  prefetchPc  : BitVec 32
  fetchValid  : BitVec 1
  fetchStuck  : BitVec 1
  decodeStuck : BitVec 1
  fillValid   : BitVec 1
  fillAddr    : BitVec 32
  memCmdReady : BitVec 1
  memRspValid : BitVec 1
  memRspData  : BitVec 64
  memRspError : BitVec 1

-- Wave-2 `icacheLookup` input bundle (zero dependency on `fetchStuck`/`decodeStuck`).
quartz_struct! ICacheLookupInRec where
  state   : ICacheStateRec
  flush   : BitVec 1
  fetchPc : BitVec 32
  mmu     : ICacheMmuLatchRec
  banksRd : QVec (BitVec 64) 4
  tagsRd  : QVec (BitVec 22) 4

-- Wave-4 `icacheNext` standalone module input bundle (explicit top-level `rst : .bool`).
quartz_struct! ICacheNextModInRec where
  rst   : BitVec 1
  state : ICacheStateRec
  hit   : ICacheHitOutRec
  mmu   : ICacheMmuLatchRec
  ctrl  : ICacheNextCtrlInRec

end

@[expose] public section

/-- Architectural (non-reserved) predicate for `FetchOutcome` (Decision 8). -/
def FetchOutcome.isArch : FetchOutcome → Prop
  | .ok | .error | .cacheMiss | .mmuException | .mmuRefilling => True
  | .reserved5 | .reserved6 | .reserved7 => False

abbrev ITlbLatch         : QType := ITlbLatchRec.qtype
abbrev ICacheMmuLatch    : QType := ICacheMmuLatchRec.qtype
abbrev ICacheDecodeState : QType := ICacheDecodeStateRec.qtype
abbrev ICacheLoaderState : QType := ICacheLoaderStateRec.qtype
abbrev ICacheState       : QType := ICacheStateRec.qtype
abbrev ITlbFaultOut      : QType := ITlbFaultOutRec.qtype
abbrev ICacheHitOut      : QType := ICacheHitOutRec.qtype
abbrev ICacheLookupOut   : QType := ICacheLookupOutRec.qtype
abbrev ICacheNextCtrlIn  : QType := ICacheNextCtrlInRec.qtype

/-- `ICache` 4-way bank/tag SRAM command array types (`512×64` banks, `128×22` tags). -/
abbrev ICacheBanksOut : QType := .array BankRamCmd 4
abbrev ICacheTagsOut  : QType := .array TagRamCmd 4

/-- Wave-2 `icacheLookup` input bundle (zero dependency on `fetchStuck`/`decodeStuck`). -/
abbrev ICacheLookupIn : QType := ICacheLookupInRec.qtype

/-- Wave-4 `icacheNext` output tuple `(ICacheState, QVec BankRamCmd 4, QVec TagRamCmd 4)`. -/
abbrev ICacheNextOut : QType := .pair ICacheState (.pair ICacheBanksOut ICacheTagsOut)

/-- Wave-4 `icacheNext` standalone module input bundle (explicit top-level `rst : .bool`). -/
abbrev ICacheNextModIn : QType := ICacheNextModInRec.qtype

-- 2. Delegated Post-Latch Sv32 Fault Classifier (Decision 17: matches `Mmu.itlbFault`)

/-- Post-latch Sv32 ITLB fault classification (`exception || !allowExec`, split by `isPaging`).
    Designed so `Mmu.itlbFault` plugs in directly with identical signature. -/
def itlbFaultClass {var : QType → Type} {fn : QType → QType → Type}
    (tlb : QExpr var fn ITlbLatch) : QEExpr var fn ITlbFaultOut :=
  (quartz|
    let t := $tlb
    let fault := t.exception || !t.allowExec
    { mmuFault     := fault
    , nonPagingErr := !t.isPaging && fault
    , mmuException := !t.refilling && t.isPaging && fault : ITlbFaultOut })

-- 3. Wave-2 4-Way Physical Tag Lookup & FetchOutcome Classification (`QEExpr`)

/-- 4-way tag lookup using `CacheCommon.wayHits4` + silicon OR-of-indices `oneHotSelect4`. -/
def icacheWayHit {var : QType → Type} {fn : QType → QType → Type}
    (wordHi : QExpr var fn .bool) (physTag : QExpr var fn (.bits 20))
    (tagsRd : QExpr var fn (.array (.bits 22) 4))
    (banksRd : QExpr var fn (.array (.bits 64) 4)) : QEExpr var fn ICacheHitOut :=
  (quartz|
    let wh := $wordHi
    let pt := $physTag
    let tg := $tagsRd
    let bk := $banksRd
    let hits    := $wayHits4(tg, pt)
    let winTag  := $oneHotSelect4(hits, tg)
    let winBank := $oneHotSelect4(hits, bk)
    { valid := hits != 0#4
    , error := $tagError(winTag)
    , word  := if wh then winBank[63:32] else winBank[31:0] : ICacheHitOut })

/-- Wave-2 pure combinational `ICache` lookup & output evaluator (zero stall dependency). -/
def icacheLookup {var : QType → Type} {fn : QType → QType → Type}
    (inp : QExpr var fn ICacheLookupIn) : QEExpr var fn ICacheLookupOut :=
  (quartz|
    let i   := $inp
    let st  := i.state
    let dec := st.decode
    let ldr := st.loader
    let hit := $icacheWayHit((i.fetchPc)[2], i.mmu.tlb.ppn, i.tagsRd, i.banksRd)
    let flushDone    := (ldr.flushCounter)[7]
    let flushingTags := !flushDone
    let prefetchHalt :=
      ldr.valid || ldr.flushPending || flushingTags || !ldr.flushReadyPrev || i.flush
    let memCmdValid  := ldr.valid && !ldr.cmdSent
    let flt          := $itlbFaultClass(dec.mmu.tlb)
    let decMiss      := !dec.hitValid
    let decErr       := dec.hitError || flt.nonPagingErr
    let decMmuRef    := dec.mmu.tlb.refilling
    let decMmuEx     := flt.mmuException
    let outcome :=
      if decMmuRef then FetchOutcome.mmuRefilling
      else if decMmuEx then FetchOutcome.mmuException
      else if decMiss then FetchOutcome.cacheMiss
      else if decErr then FetchOutcome.error
      else FetchOutcome.ok
    { prefetchHalt       := prefetchHalt
    , fetchData          := hit.word
    , fetchPhysAddr      := i.mmu.tlb.ppn ++ i.mmu.pageOff
    , decodePhysAddr     := dec.mmu.tlb.ppn ++ dec.mmu.pageOff
    , decodeData         := dec.fetchData
    , decodeCacheMiss    := decMiss
    , decodeError        := decErr
    , decodeMmuRefilling := decMmuRef
    , decodeMmuException := decMmuEx
    , outcome            := outcome
    , memCmdValid        := memCmdValid
    , memCmdAddr         := ldr.lineAddr ++ 0#5
    , memCmdSize         := 5#3
    , hit                := hit : ICacheLookupOut })

-- 4. Wave-4 Pure Next-State Stepper (`QEExpr`, explicit top-level `rst : .bool`)

/-- Wave-4 pure next-state & 8-SRAM command generator instantiating `CacheCommon.icacheCfg`.
    Produces `(ICacheState, .array BankRamCmd 4, .array TagRamCmd 4)`. -/
def icacheNext {var : QType → Type} {fn : QType → QType → Type}
    (rst : QExpr var fn .bool) (st : QExpr var fn ICacheState)
    (hit : QExpr var fn ICacheHitOut) (mmu : QExpr var fn ICacheMmuLatch)
    (ctrl : QExpr var fn ICacheNextCtrlIn) : QEExpr var fn ICacheNextOut :=
  (quartz|
    let r   := $rst
    let s   := $st
    let h   := $hit
    let m   := $mmu
    let c   := $ctrl
    let dec := s.decode
    let ldr := s.loader

    -- Decode latch (`70` FF)
    let decCap : ICacheDecodeState :=
      { fetchData := h.word, mmu := m, hitValid := h.valid, hitError := h.error }
    let decNext := if c.decodeStuck then dec else decCap

    -- LineLoader + 128-set hardware tag-flusher (`44` FF, `CacheCommon.icacheCfg`)
    let flushDone    := (ldr.flushCounter)[7]
    let flushingTags := !flushDone
    let startFlush   := ldr.flushPending && !(ldr.valid || c.fetchValid)
    let lastBeat     := $(beatLast icacheCfg (quartz| c.memRspValid) (quartz| ldr.wordIndex))
    let flCntNext    := $(stepFlushCounter icacheCfg (quartz| r) (quartz| startFlush)
                          (quartz| false) (quartz| 0#7) (quartz| ldr.flushCounter))
    let wayNext      := $(victimStep icacheCfg.victimMode (quartz| r) (quartz| ldr.valid)
                          (quartz| ldr.wayToAllocate))
    let wordNext     := $(beatStep icacheCfg (quartz| r) (quartz| c.memRspValid)
                          (quartz| ldr.wordIndex))
    let ldrNext : ICacheLoaderState :=
      { valid          := !r && (c.fillValid || (!lastBeat && ldr.valid))
      , lineAddr       := if c.fillValid then (c.fillAddr)[31:5] else ldr.lineAddr
      , hadError       := !r && ((c.memRspValid && c.memRspError) || (!lastBeat && ldr.hadError))
      , flushPending   := r || (!startFlush && (c.flush || ldr.flushPending))
      , flushCounter   := flCntNext
      , flushReadyPrev := flushDone
      , cmdSent        := !(r || lastBeat) && (ldr.cmdSent || (ldr.valid && c.memCmdReady))
      , wayToAllocate  := wayNext
      , wordIndex      := wordNext }
    let stNext : ICacheState := { decode := decNext, loader := ldrNext }

    -- 8 × `Ram1w1rsCmd` (`4 × 512×64` banks + `4 × 128×22` tags) via `CacheCommon.mkWayRamFanout4`
    let sramRdEn   := !c.fetchStuck
    let bankRd     : RamReadPort 9 := { rd_en := sramRdEn, rd_addr := (c.prefetchPc)[11:3] }
    let tagRd      : RamReadPort 7 := { rd_en := sramRdEn, rd_addr := (c.prefetchPc)[11:5] }
    let wayMask    := $(victimWayMask4 icacheCfg.victimMode (quartz| ldr.wayToAllocate))
    let bankWrAddr := (ldr.lineAddr)[6:0] ++ ldr.wordIndex
    let tagWrPair  := $(let p := tagWriteMux (quartz| flushDone)
                          (quartz| (ldr.lineAddr)[6:0]) (quartz| (ldr.flushCounter)[6:0])
                          (quartz| (ldr.lineAddr)[26:7]) (quartz| ldr.hadError || c.memRspError)
                        (quartz| ($(p.1), $(p.2))))
    let tagWrAddr  := tagWrPair.1
    let tagWrData  := tagWrPair.2
    let tagWayMask := if flushingTags then 0b1111#4 else wayMask
    let banksOut   := $(mkWayRamFanout4 (quartz| c.memRspValid) (quartz| wayMask)
                          (quartz| 0#0) (quartz| bankWrAddr) (quartz| c.memRspData) (quartz|
                            bankRd))
    let tagsOut    := $(mkWayRamFanout4 (quartz| lastBeat || flushingTags) (quartz| tagWayMask)
                          (quartz| 0#0) (quartz| tagWrAddr) (quartz| tagWrData) (quartz| tagRd))
    (stNext, (banksOut, tagsOut)))

-- 5. Standalone Module Wrappers (`QCombModule`)

/-- Standalone Wave-2 `ICache` lookup module (`QCombModule`). -/
def qICacheLookup : QCombModule ICacheLookupIn ICacheLookupOut :=
  mkCombE "vex_icache_lookup" fun inpVar => (quartz|
    let i : ICacheLookupIn := $(.var inpVar)
    $icacheLookup(i))

/-- Standalone Wave-4 `ICache` next-state + SRAM command module (`QCombModule`). -/
def qICacheNext : QCombModule ICacheNextModIn ICacheNextOut :=
  mkCombE "vex_icache_next" fun inpVar => (quartz|
    let i : ICacheNextModIn := $(.var inpVar)
    $icacheNext(i.rst, i.state, i.hit, i.mmu, i.ctrl))

-- 6. Exact Flop Accounting (`114` FF) & Zero-Axiom `.Wf` Certificates (`<= std3`)

theorem icacheState_exact_114 :
    ITlbLatch.size = 24 ∧
    ICacheMmuLatch.size = 36 ∧
    ICacheDecodeState.size = 70 ∧
    ICacheLoaderState.size = 44 ∧
    ICacheState.size = 114 ∧
    ICacheState.hasNoPadding = true ∧
    icacheCfg.victimMode.width = 2 ∧
    icacheCfg.beatW = 2 := by decide

theorem itlbFaultClass_rel {var1 var2 : QType → Type} {fn1 fn2 : QType → QType → Type}
    {Γv : QVarCtx var1 var2} {Γf : QFnCtx fn1 fn2}
    {t1 t2 : _} (ht : QExprRel Γv Γf t1 t2) :
    QEExprRel Γv Γf (itlbFaultClass t1) (itlbFaultClass t2) := by
  unfold itlbFaultClass
  refine .letE _ ht fun _ _ => ?_
  quartz_wf_core

theorem icacheWayHit_rel {var1 var2 : QType → Type} {fn1 fn2 : QType → QType → Type}
    {Γv : QVarCtx var1 var2} {Γf : QFnCtx fn1 fn2}
    {w1 w2 p1 p2 t1 t2 b1 b2 : _}
    (hw : QExprRel Γv Γf w1 w2) (hp : QExprRel Γv Γf p1 p2)
    (ht : QExprRel Γv Γf t1 t2) (hb : QExprRel Γv Γf b1 b2) :
    QEExprRel Γv Γf (icacheWayHit w1 p1 t1 b1) (icacheWayHit w2 p2 t2 b2) := by
  unfold icacheWayHit
  refine .letE _ hw fun _ _ =>
    .letE _ (hp.mono (fun _ h => .tail _ h) (fun _ h => h)) fun _ _ =>
    .letE _ (ht.mono (fun _ h => .tail _ (.tail _ h)) (fun _ h => h)) fun _ _ =>
    .letE _ (hb.mono (fun _ h => .tail _ (.tail _ (.tail _ h))) (fun _ h => h)) fun _ _ => ?_
  quartz_wf_core

theorem icacheLookup_rel {var1 var2 : QType → Type} {fn1 fn2 : QType → QType → Type}
    {Γv : QVarCtx var1 var2} {Γf : QFnCtx fn1 fn2}
    {i1 i2 : _} (hi : QExprRel Γv Γf i1 i2) :
    QEExprRel Γv Γf (icacheLookup i1) (icacheLookup i2) := by
  unfold icacheLookup icacheWayHit itlbFaultClass
  refine .letE _ hi fun _ _ => ?_
  quartz_wf_core

theorem icacheNext_rel {var1 var2 : QType → Type} {fn1 fn2 : QType → QType → Type}
    {Γv : QVarCtx var1 var2} {Γf : QFnCtx fn1 fn2}
    {r1 r2 s1 s2 h1 h2 m1 m2 c1 c2 : _}
    (hr : QExprRel Γv Γf r1 r2) (hs : QExprRel Γv Γf s1 s2)
    (hh : QExprRel Γv Γf h1 h2) (hm : QExprRel Γv Γf m1 m2)
    (hc : QExprRel Γv Γf c1 c2) :
    QEExprRel Γv Γf (icacheNext r1 s1 h1 m1 c1) (icacheNext r2 s2 h2 m2 c2) := by
  unfold icacheNext mkWayRamFanout4 mkRamCmd
  refine .letE _ hr fun _ _ =>
    .letE _ (hs.mono (fun _ h => .tail _ h) (fun _ h => h)) fun _ _ =>
    .letE _ (hh.mono (fun _ h => .tail _ (.tail _ h)) (fun _ h => h)) fun _ _ =>
    .letE _ (hm.mono (fun _ h => .tail _ (.tail _ (.tail _ h))) (fun _ h => h)) fun _ _ =>
    .letE _ (hc.mono (fun _ h => .tail _ (.tail _ (.tail _ (.tail _ h)))) (fun _ h =>
      h)) fun _ _ => ?_
  quartz_wf_core

theorem qICacheLookup_wf : qICacheLookup.Wf := by
  dsimp only [QCombModule.Wf, qICacheLookup, mkCombE, icacheLookup, icacheWayHit, itlbFaultClass]
  quartz_wf

theorem qICacheNext_wf : qICacheNext.Wf := by
  dsimp only [QCombModule.Wf, qICacheNext, mkCombE, icacheNext, mkWayRamFanout4, mkRamCmd]
  quartz_wf

end

end LeanQbe.T.Examples.Quartz.Bao1x.Arch.VexRiscv.ICache
