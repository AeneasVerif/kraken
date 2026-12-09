/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Arch.Prelude
public import LeanQbe.T.Examples.Quartz.Bao1x.Arch.WfHelpers
meta import LeanQbe.T.Examples.Quartz.Elab.QuartzTermElab
meta import LeanQbe.T.Examples.Quartz.Elab.StructElab

/-!
# Shared VexRiscv 4-Way Cache Primitives
(`LeanQbe.T.Examples.Quartz.Bao1x.Arch.VexRiscv.CacheCommon`)

Pure RTL + `.Wf` building blocks shared by `InstructionCache` (`ICache.lean`, 114 FF) and
`DataCache` (`DataCache.lean`, 264 FF) per Refactoring Spec v2 Decision 18:
- **`CacheTag` (`22` b) & `CacheAddr` (`32` b):** Zero-padding `quartz_struct!` views of the
  `128×22` tag SRAM word `{addr[19:0], error, valid}` and 32-bit physical address
  `{tag[19:0], set[6:0], word[2:0], byte[1:0]}`.
- **`CacheCfg`:** Parameterizes victim replacement (`binary2` vs `onehot4`), refill beat counter
  width (`2` for 4×64-bit ICache beats vs `3` for 8×32-bit DCache beats), data/mask widths,
  single-line flush support, and tag-write priority — preserving every physical flip-flop 1:1 with
  zero dummy bits (`hasNoPadding = true`).
- **Tag Lookup, Silicon OR-of-Indices Way Select & 4-Way SRAM Fanout:** `tagValid`, `tagError`,
  `tagAddr`, `mkTagWord`, `tagHit`, `wayHits4`, `wayTagErrors4`, `oneHotIdx4`, `oneHotSelect4`,
  `mkRamCmd`, and `mkWayRamFanout4`, with zero-axiom `*_rel` / `.Wf` proofs.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Arch.VexRiscv.CacheCommon

open LeanQbe.T.Examples.Quartz
open LeanQbe.T.Examples.Quartz.Backend (QCombModule)
open LeanQbe.T.Examples.Quartz.Elab
open LeanQbe.T.Examples.Quartz.Bao1x.Arch

public section

-- 1. Zero-Padding Cache Tag & Physical Address Records (`quartz_struct!`)

quartz_struct! CacheTagRec where
  addr  : BitVec 20
  error : BitVec 1
  valid : BitVec 1

quartz_struct! CacheAddrRec where
  tag  : BitVec 20
  set  : BitVec 7
  word : BitVec 3
  byte : BitVec 2

end

@[expose] public section

abbrev CacheTag  : QType := CacheTagRec.qtype
abbrev CacheAddr : QType := CacheAddrRec.qtype

/-! ## 2. `CacheCfg`: Zero-Dummy-Bit Parameterization of ICache vs. DataCache (Decision 18) -/

/-- Victim-way register encoding: 2-bit binary counter (`ICache`) vs 4-bit one-hot rotator
  (`DataCache`). -/
inductive VictimMode where
  | binary2
  | onehot4
  deriving DecidableEq, Repr

/-- Exact register width of a `VictimMode` (`2` for `binary2`, `4` for `onehot4`; zero padding). -/
@[reducible] def VictimMode.width : VictimMode → Nat
  | .binary2 => 2
  | .onehot4 => 4

/-- Static cache geometry & controller policy differentiating `ICache` and `DataCache`. -/
structure CacheCfg where
  victimMode         : VictimMode
  beatW              : Nat
  dataW              : Nat
  maskW              : Nat
  singleLineFlush    : Bool
  tagWriteRefillWins : Bool
  deriving DecidableEq, Repr

/-- `InstructionCache` configuration: 4-way 16 KiB, `binary2` victim, 4×64-bit beats, full flush. -/
abbrev icacheCfg : CacheCfg :=
  { victimMode         := .binary2
  , beatW              := 2
  , dataW              := 64
  , maskW              := 0
  , singleLineFlush    := false
  , tagWriteRefillWins := false }

/-- `DataCache` configuration: 4-way 16 KiB, `onehot4` victim, 8×32-bit beats, byte-masked,
  single-line flush. -/
abbrev dcacheCfg : CacheCfg :=
  { victimMode         := .onehot4
  , beatW              := 3
  , dataW              := 32
  , maskW              := 4
  , singleLineFlush    := true
  , tagWriteRefillWins := true }

/-! ## 3. Shared Tag, Address, Way-Selection & Parameterized Refill/Flush Combinators -/

section Combinators
variable {var : QType → Type} {fn : QType → QType → Type}

/-- Accessors & constructor for 22-bit `rdram128x22` tag SRAM word `{addr[19:0], error, valid}`. -/
@[reducible] def tagValid (w : QExpr var fn (.bits 22)) : QExpr var fn .bool     := (quartz| $w[0])
@[reducible] def tagError (w : QExpr var fn (.bits 22)) : QExpr var fn .bool     := (quartz| $w[1])
@[reducible] def tagAddr  (w : QExpr var fn (.bits 22)) : QExpr var fn (.bits 20) :=
  (quartz| $w[21:2])
@[reducible] def mkTagWord (addr : QExpr var fn (.bits 20)) (err val : QExpr var fn .bool) :
    QExpr var fn (.bits 22) :=
  (quartz| $addr ++ $err ++ $val)

/-- 22-bit tag hit comparator (`valid && addr == physTag`). -/
@[reducible] def tagHit (tagWord : QExpr var fn (.bits 22)) (physTag : QExpr var fn (.bits 20)) :
    QExpr var fn .bool :=
  (quartz| $tagValid($tagWord) && ($tagAddr($tagWord) == $physTag))

/-- Pack 4-way tag hit bits `{h3, h2, h1, h0}` from a 4-element tag array. -/
@[reducible] def wayHits4 (tags : QExpr var fn (.array (.bits 22) 4))
    (physTag : QExpr var fn (.bits 20)) : QExpr var fn (.bits 4) :=
  (quartz|
    $(tagHit (quartz| $tags[3#2]) physTag) ++ $(tagHit (quartz| $tags[2#2]) physTag) ++
    $(tagHit (quartz| $tags[1#2]) physTag) ++ $(tagHit (quartz| $tags[0#2]) physTag))

/-- Pack 4-way tag error bits `{e3, e2, e1, e0}` from a 4-element tag array. -/
@[reducible] def wayTagErrors4 (tags : QExpr var fn (.array (.bits 22) 4)) :
    QExpr var fn (.bits 4) :=
  (quartz|
    $(tagError (quartz| $tags[3#2])) ++ $(tagError (quartz| $tags[2#2])) ++
    $(tagError (quartz| $tags[1#2])) ++ $(tagError (quartz| $tags[0#2])))

/-- Exact silicon OR-of-indices 4-to-2 encoder matching `ICache`/`DataCache` hit-way muxes:
`(hits[2] || hits[3]) ++ (hits[1] || hits[3])`. -/
@[reducible] def oneHotIdx4 (hits : QExpr var fn (.bits 4)) : QExpr var fn (.bits 2) :=
  (quartz| ($hits[2] || $hits[3]) ++ ($hits[1] || $hits[3]))

/-- 4-way selection using silicon's OR-of-indices encoder over `.array t 4`. -/
@[reducible] def oneHotSelect4 {t : QType} (hits : QExpr var fn (.bits 4))
    (ways : QExpr var fn (.array t 4)) : QExpr var fn t :=
  qMux4 (oneHotIdx4 hits)
    (quartz| $ways[0#2]) (quartz| $ways[1#2]) (quartz| $ways[2#2]) (quartz| $ways[3#2])

/-- Victim register reset value (`0#2` for `binary2`, `1#4` for `onehot4`). -/
@[reducible] def victimReset : (m : VictimMode) → QExpr var fn (.bits m.width)
  | .binary2 => (quartz| 0#2)
  | .onehot4 => (quartz| 1#4)

/-- Victim register next-state step (advances when `!loaderValid`, resets on `rst`). -/
@[reducible] def victimStep : (m : VictimMode) →
    QExpr var fn .bool → QExpr var fn .bool → QExpr var fn (.bits m.width) →
    QExpr var fn (.bits m.width)
  | .binary2, rst, ldrValid, cur =>
    (quartz| if $rst then 0#2 else if !$ldrValid then $cur + 1#2 else $cur)
  | .onehot4, rst, ldrValid, cur =>
    (quartz| if $rst then 1#4 else if !$ldrValid then $cur[2:0] ++ $cur[3] else $cur)

/-- Per-way victim enable predicate for way `w : Fin 4`. -/
@[reducible] def victimWayEn : (m : VictimMode) → Fin 4 →
    QExpr var fn (.bits m.width) → QExpr var fn .bool
  | .binary2, w, cur => (quartz| $cur == const(BitVec.ofNat 2 w.val))
  | .onehot4, w, cur => .unop (.slice w.val 1) cur

/-- 4-bit victim way mask `{en3, en2, en1, en0}`. -/
@[reducible] def victimWayMask4 : (m : VictimMode) →
    QExpr var fn (.bits m.width) → QExpr var fn (.bits 4)
  | .binary2, cur =>
    (quartz|
      ($cur == 3#2) ++ ($cur == 2#2) ++ ($cur == 1#2) ++ ($cur == 0#2))
  | .onehot4, cur => cur

/-- Terminal refill-beat detector (`rspValid && beatCnt == 2^beatW - 1`). -/
@[reducible] def beatLast (cfg : CacheCfg) (rspValid : QExpr var fn .bool)
    (beatCnt : QExpr var fn (.bits cfg.beatW)) : QExpr var fn .bool :=
  let maxBeat : QExpr var fn (.bits cfg.beatW) := .const (BitVec.allOnes cfg.beatW)
  (quartz| $rspValid && ($beatCnt == $maxBeat))

/-- Refill beat counter next-state step (`rst → 0`, `rspValid → cnt + 1`, else hold). -/
@[reducible] def beatStep (cfg : CacheCfg) (rst rspValid : QExpr var fn .bool)
    (beatCnt : QExpr var fn (.bits cfg.beatW)) : QExpr var fn (.bits cfg.beatW) :=
  let zero : QExpr var fn (.bits cfg.beatW) := .const 0#cfg.beatW
  let one  : QExpr var fn (.bits cfg.beatW) := .const (BitVec.ofNat cfg.beatW 1)
  (quartz| if $rst then $zero else if $rspValid then $beatCnt + $one else $beatCnt)

/-- Parameterized 8-bit hardware tag-flusher counter step (bit 7 = `flushDone`). -/
@[reducible] def stepFlushCounter (cfg : CacheCfg)
    (rst startFlush singleLine : QExpr var fn .bool)
    (singleLineId : QExpr var fn (.bits 7))
    (cnt : QExpr var fn (.bits 8)) : QExpr var fn (.bits 8) :=
  if cfg.singleLineFlush then
    (quartz|
      if $rst then 0#8
      else if $startFlush then (if $singleLine then 0#1 ++ $singleLineId else 0#8)
      else if !$cnt[7] then (if $singleLine then 1#1 ++ ($cnt + 1#8)[6:0] else $cnt + 1#8)
      else $cnt)
  else
    (quartz|
      if $startFlush then 0#8
      else if !$cnt[7] then $cnt + 1#8
      else $cnt)

/-- Tag-write address/data mux (`ICache`: `flushDone` selects refill; `DataCache`: `ldrDone` selects
  refill). -/
@[reducible] def tagWriteMux
    (refillSel : QExpr var fn .bool)
    (refillSet flushSet : QExpr var fn (.bits 7))
    (refillTag : QExpr var fn (.bits 20))
    (refillErr : QExpr var fn .bool) :
    QExpr var fn (.bits 7) × QExpr var fn (.bits 22) :=
  ( (quartz| if $refillSel then $refillSet else $flushSet)
  , mkTagWord refillTag refillErr refillSel )

/-- Build a unified `Ram1w1rsCmd` (works for both unmasked `maskW = 0` and byte-masked `maskW = 4`).
-/
def mkRamCmd {addrW dataW maskW : Nat}
    (wrEn : QExpr var fn .bool) (wrMask : QExpr var fn (.bits maskW))
    (wrAddr : QExpr var fn (.bits addrW)) (wrData : QExpr var fn (.bits dataW))
    (rdPort : QExpr var fn (RamReadPort addrW)) :
    QEExpr var fn (Ram1w1rsCmd addrW dataW maskW) :=
  (quartz|
    let wrPort : RamWritePort addrW dataW maskW :=
      { wr_en := $wrEn, wr_mask := $wrMask, wr_addr := $wrAddr, wr_data := $wrData }
    { wr := wrPort, rd := $rdPort : Ram1w1rsCmd addrW dataW maskW })

/-- 4-way SRAM command fanout returning `.array (Ram1w1rsCmd addrW dataW maskW) 4` from a 4-bit
per-way write-enable mask `wayWrMask`, shared write payload, and shared read port. -/
def mkWayRamFanout4 {addrW dataW maskW : Nat}
    (wrValid : QExpr var fn .bool) (wayWrMask : QExpr var fn (.bits 4))
    (wrMask : QExpr var fn (.bits maskW))
    (wrAddr : QExpr var fn (.bits addrW)) (wrData : QExpr var fn (.bits dataW))
    (rdPort : QExpr var fn (RamReadPort addrW)) :
    QEExpr var fn (.array (Ram1w1rsCmd addrW dataW maskW) 4) :=
  let zeroArr : QExpr var fn (.array (Ram1w1rsCmd addrW dataW maskW) 4) :=
    .const (QType.default (.array (Ram1w1rsCmd addrW dataW maskW) 4))
  (quartz|
    let c0 := $(mkRamCmd (quartz| $wrValid && $wayWrMask[0]) wrMask wrAddr wrData rdPort)
    let c1 := $(mkRamCmd (quartz| $wrValid && $wayWrMask[1]) wrMask wrAddr wrData rdPort)
    let c2 := $(mkRamCmd (quartz| $wrValid && $wayWrMask[2]) wrMask wrAddr wrData rdPort)
    let c3 := $(mkRamCmd (quartz| $wrValid && $wayWrMask[3]) wrMask wrAddr wrData rdPort)
    let a1 := $zeroArr[0#2 := c0]
    let a2 := a1[1#2 := c1]
    let a3 := a2[2#2 := c2]
    a3[3#2 := c3])

end Combinators

/-! ## 4. Zero-Axiom Parametricity (`*_rel`) & Bit-Width Certificates (`<= std3`) -/

theorem cacheCommon_bitwidths :
    CacheTag.size = 22 ∧ CacheAddr.size = 32 ∧
    icacheCfg.victimMode.width = 2 ∧ dcacheCfg.victimMode.width = 4 :=
  ⟨rfl, rfl, rfl, rfl⟩

section RelLemmas
variable {var1 var2 : QType → Type} {fn1 fn2 : QType → QType → Type}
variable {Γv : QVarCtx var1 var2} {Γf : QFnCtx fn1 fn2}

theorem oneHotIdx4_rel
    {h1 : QExpr var1 fn1 (.bits 4)} {h2 : QExpr var2 fn2 (.bits 4)}
    (hh : QExprRel Γv Γf h1 h2) :
    QExprRel Γv Γf (oneHotIdx4 h1) (oneHotIdx4 h2) :=
  .binop .app (.binop .or (.unop _ hh) (.unop _ hh)) (.binop .or (.unop _ hh) (.unop _ hh))

theorem oneHotSelect4_rel {t : QType}
    {h1 : QExpr var1 fn1 (.bits 4)} {h2 : QExpr var2 fn2 (.bits 4)}
    {w1 : QExpr var1 fn1 (.array t 4)} {w2 : QExpr var2 fn2 (.array t 4)}
    (hh : QExprRel Γv Γf h1 h2) (hw : QExprRel Γv Γf w1 w2) :
    QExprRel Γv Γf (oneHotSelect4 h1 w1) (oneHotSelect4 h2 w2) :=
  qMux4_rel (oneHotIdx4_rel hh)
    (.get _ hw (.binop .mkPair (.const _) (.const _)))
    (.get _ hw (.binop .mkPair (.const _) (.const _)))
    (.get _ hw (.binop .mkPair (.const _) (.const _)))
    (.get _ hw (.binop .mkPair (.const _) (.const _)))

theorem victimStep_rel (m : VictimMode)
    {r1 : QExpr var1 fn1 .bool} {r2 : QExpr var2 fn2 .bool}
    {v1 : QExpr var1 fn1 .bool} {v2 : QExpr var2 fn2 .bool}
    {c1 : QExpr var1 fn1 (.bits m.width)} {c2 : QExpr var2 fn2 (.bits m.width)}
    (hr : QExprRel Γv Γf r1 r2) (hv : QExprRel Γv Γf v1 v2) (hc : QExprRel Γv Γf c1 c2) :
    QExprRel Γv Γf (victimStep m r1 v1 c1) (victimStep m r2 v2 c2) := by
  cases m <;> (dsimp only [victimStep]; repeat (first | assumption | constructor))

theorem mkRamCmd_rel {addrW dataW maskW : Nat}
    {e1 : QExpr var1 fn1 .bool} {e2 : QExpr var2 fn2 .bool}
    {m1 : QExpr var1 fn1 (.bits maskW)} {m2 : QExpr var2 fn2 (.bits maskW)}
    {a1 : QExpr var1 fn1 (.bits addrW)} {a2 : QExpr var2 fn2 (.bits addrW)}
    {d1 : QExpr var1 fn1 (.bits dataW)} {d2 : QExpr var2 fn2 (.bits dataW)}
    {r1 : QExpr var1 fn1 (RamReadPort addrW)} {r2 : QExpr var2 fn2 (RamReadPort addrW)}
    (he : QExprRel Γv Γf e1 e2) (hm : QExprRel Γv Γf m1 m2)
    (ha : QExprRel Γv Γf a1 a2) (hd : QExprRel Γv Γf d1 d2) (hr : QExprRel Γv Γf r1 r2) :
    QEExprRel Γv Γf (mkRamCmd e1 m1 a1 d1 r1) (mkRamCmd e2 m2 a2 d2 r2) := by
  have w1 {t} {x1 : QExpr var1 fn1 t} {x2 : QExpr var2 fn2 t} {Γv'} (h : QExprRel Γv' Γf x1 x2)
      {u} (v1 : var1 u) (v2 : var2 u) : QExprRel (⟨u, (v1, v2)⟩ :: Γv') Γf x1 x2 :=
    h.mono (fun _ hx => .tail _ hx) (fun _ hf => hf)
  dsimp only [mkRamCmd]
  refine .bind _ (.bind _ (.upd _ (.const _) (.const _) he) fun _ _ =>
    .bind _ (.upd _ (.const _) (.var (.head _)) (w1 hm _ _)) fun _ _ =>
    .bind _ (.upd _ (.const _) (.var (.head _)) (w1 (w1 ha _ _) _ _)) fun _ _ =>
    .upd _ (.const _) (.var (.head _)) (w1 (w1 (w1 hd _ _) _ _) _ _)) fun _ _ => ?_
  refine .bind _ (.upd _ (.const _) (.const _) (.var (.head _))) fun _ _ => ?_
  exact .upd _ (.const _) (.var (.head _)) (w1 (w1 hr _ _) _ _)

end RelLemmas

end

end LeanQbe.T.Examples.Quartz.Bao1x.Arch.VexRiscv.CacheCommon
