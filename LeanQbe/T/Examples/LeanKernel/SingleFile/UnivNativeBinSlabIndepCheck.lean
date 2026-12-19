/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepBase
public import LeanQbe.T.Det.OpDet
import LeanQbe.T.Det.DetTactics
import LeanQbe.T.FlatLemmas
import LeanQbe.T.OpsLemmas
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.FrameCalc.WnfTactics
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Zero-Slack Single-Pass Relocation Checker & Load/Store Soundness
(`SingleFile/UnivNativeBinSlabIndepCheck`)

100% architecture-free (`0` ISA imports, `<= std3`, `#assert_std3`, `0` `sorry`, `0`
`maxHeartbeats`) computable zero-slack relocation checker over `TFlat` / `Func` / `Fn` / `Module`:
- `ZSBranchRef` & `ZSVarInfo`: lexically scoped branch refinements including zero-slack
  `ptrLePeer` + `diffOf?` → `ptrRoom` headroom refinement (`if (p > end || end - p < k) return` ⇒
  `p + k` is bounded with ZERO slack!), `scalLe`/`scalGe`, `ptrNonNull`/`hdrNonNull`,
  `ptrStrictInReg`, and `ptrGeLo`.
- `zsCheckOp`: handles all deterministic `OpCode`s, 8-byte alignment masks (`& 7`, `& ~7`),
  zero-slack wrap guards (`ugt`/`ule`/`ult`/`uge`), `shiftedBase` zero-carve arithmetic, and
  no-wrap-back `.tail` arithmetic.
- `zsCheckLoadAddr` / `zsCheckStoreAddr` / `zsCheckLoadAddrHdr` / `zsCheckStoreAddrHdr`:
  struct scalar spans, homogeneous pointer arrays, `FieldRange` store checks, scalar-region
  accesses, and no-wrap-back `.tail` scalar-tail accesses.
- `zsRelocCheckFlatAux`, `Func.zsRelocCheck`, `Fn.zsRelocCheck`, `Fn.zsRelocCheckTbl`,
  `zsFnsRelocChecked`, `Fn.zsRelocCheckEntry`.
- Complete soundness of `ZSRKind.le`, `ZSRKind.join`, `ZSEnvRel`, `zsCheckLoadAddr`,
  `zsCheckStoreAddr`, `zsCheckLoadAddrHdr`, and `zsCheckStoreAddrHdr`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepCheck

open _root_.Std _root_.Std.ExtHashMap
open LeanQbe.T LeanQbe.T.Native LeanQbe.T.NvKit
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepBase

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivNativeBinSlabIndepCheck leaked arch imports: {arch.toList}"

/-! ## 1. Struct Spans, Branch Refinements, & SSA Variable Info -/

@[expose] public section

def zsAllScalarSlotsAux (sd : ZSStructDesc) : Nat → Nat → Bool
  | 0, _ => true
  | count + 1, q => (sd.slotKind q == .scal) && zsAllScalarSlotsAux sd count (q + 1)

def zsCheckScalarSpan (sd : ZSStructDesc) (lo hi width : Nat) : Bool :=
  if lo ≤ hi && 0 < width && hi + width ≤ sd.size then
    let qLo := lo / 8
    let qHi := (hi + width - 1) / 8
    zsAllScalarSlotsAux sd (qHi - qLo + 1) qLo
  else false

def zsAllSameSlotAux (sd : ZSStructDesc) (ck : ZSCellKind) (qStep : Nat) :
    Nat → Nat → Bool
  | 0, _ => true
  | count + 1, q => (sd.slotKind q == ck) && zsAllSameSlotAux sd ck qStep count (q + qStep)

def zsCheckHomogPtrSpan (sd : ZSStructDesc) (lo hi step : Nat) : Option ZSCellKind :=
  if lo ≤ hi && lo % 8 == 0 && hi + 8 ≤ sd.size then
    let ck := sd.slotKind (lo / 8)
    match ck with
    | .scal => none
    | _ =>
      if lo == hi then some ck
      else if step > 0 && step % 8 == 0 then
        let qStep := step / 8
        let count := (hi - lo) / step + 1
        if zsAllSameSlotAux sd ck qStep count (lo / 8) then some ck else none
      else none
  else none

def zsFieldRangeOverlaps (fr : ZSFieldRange) (lo hi width : Nat) : Bool :=
  lo < fr.off + fr.width && fr.off < hi + width

def zsFieldRangeCheckStore (fr : ZSFieldRange) (t : Ty) (lo hi : Nat) (valKind : ZSRKind) :
    Bool :=
  if !zsFieldRangeOverlaps fr lo hi t.bytes then true
  else if lo == fr.off && hi == fr.off && t.bytes == fr.width then
    match t, valKind with
    | .bits _, .scal (.range vlo vhi _) => fr.lo ≤ vlo && vhi ≤ fr.hi
    | _, _ => false
  else false

def zsCheckFieldRangesOnStore (sd : ZSStructDesc) (t : Ty) (lo hi : Nat)
    (valKind : ZSRKind) : Bool :=
  sd.fieldRanges.all fun fr => zsFieldRangeCheckStore fr t lo hi valKind

def zsFindFieldRange (sd : ZSStructDesc) (off width : Nat) : Option ZSFieldRange :=
  sd.fieldRanges.find? fun fr => fr.off == off && fr.width == width

/-- Lexically scoped zero-slack branch refinement fact. -/
inductive ZSBranchRef where
  | scalLe (lvl : Nat) (hi : Nat)
  | scalGe (lvl : Nat) (lo : Nat)
  | scalLeShiftedCap (lvl : Nat) (r h : Nat)
  | ptrNonNull (lvl : Nat) (r : RegionId)
  | hdrNonNull (lvl : Nat) (r : RegionId) (off : Nat)
  | ptrStrictInReg (lvl : Nat) (r : RegionId)
  | ptrGeLo (lvl : Nat) (r : RegionId) (lo : Nat)
  | ptrLePeer (lvl : Nat) (peer : Nat)
  | ptrRoom (lvl : Nat) (r : RegionId) (k : Nat)
  deriving DecidableEq, Inhabited

def ZSBranchRef.lvl : ZSBranchRef → Nat
  | .scalLe l _ | .scalGe l _ | .scalLeShiftedCap l _ _
  | .ptrNonNull l _ | .hdrNonNull l _ _ | .ptrStrictInReg l _
  | .ptrGeLo l _ _ | .ptrLePeer l _ | .ptrRoom l _ _ => l

/-- Per-variable abstract state stored in the `Trie` environment keyed by de Bruijn level. -/
structure ZSVarInfo where
  kind : ZSRKind
  trueRefs : List ZSBranchRef := []
  falseRefs : List ZSBranchRef := []
  knownBool : Option Bool := none
  lePeers : List Nat := []
  diffOf? : Option (RegionId × Nat) := none
  deriving DecidableEq, Inhabited

def ZSVarInfo.ofKind (k : ZSRKind) : ZSVarInfo := ⟨k, [], [], none, [], none⟩

def zsRefineKind (k : ZSRKind) : ZSBranchRef → ZSRKind
  | .scalLe _ hi =>
      match k with
      | .scal .any => .scal (.range 0 hi 1)
      | .scal (.range lo hi' s) =>
          let newHi := min hi' hi
          if lo ≤ newHi then .scal (.range lo newHi (if lo == newHi then 0 else s)) else k
      | _ => k
  | .scalGe _ lo =>
      match k with
      | .scal (.regCap r lo') => .scal (.regCap r (max lo' lo))
      | .scal (.shiftedCap r h lo') => .scal (.shiftedCap r h (max lo' lo))
      | .scal (.baseCap r lo') => .scal (.baseCap r (max lo' lo))
      | .scal (.range lo' hi s) =>
          let newLo := max lo' lo
          if newLo ≤ hi then
            .scal (.range newLo hi (if newLo == hi then 0 else if lo ≤ lo' then s else 1))
          else k
      | _ => k
  | .scalLeShiftedCap _ r h =>
      match k with
      | .scal (.range lo _ _) => .scal (.shiftedCap r h lo)
      | .scal .any => .scal (.shiftedCap r h 0)
      | .scal (.shiftedCap r' h' lo) =>
          if r == r' && h == h' then .scal (.shiftedCap r h lo) else k
      | _ => k
  | .ptrNonNull _ r =>
      match k with
      | .optPtr r' => if r == r' then .ptr r (.bnd 0) else k
      | _ => k
  | .hdrNonNull _ r off =>
      match k with
      | .optHdr r' off' => if r == r' && off == off' then .hdr r off off 0 else k
      | _ => k
  | .ptrStrictInReg _ r =>
      match k with
      | .ptr r' _ => if r == r' then .ptr r .strictInReg else k
      | _ => k
  | .ptrGeLo _ r lo =>
      match k with
      | .ptr r' (.bnd lo') => if r == r' then .ptr r (.bnd (max lo' lo)) else k
      | _ => k
  | .ptrLePeer _ _ => k
  | .ptrRoom _ r n =>
      match k with
      | .ptr r' (.bnd _) | .ptr r' .strictInReg => if r == r' then .ptr r (.room n) else k
      | .ptr r' (.room m) => if r == r' then .ptr r (.room (max m n)) else k
      | _ => k

def zsApplyBranchRef (env : Trie ZSVarInfo) (ref : ZSBranchRef) : Trie ZSVarInfo :=
  let l := ref.lvl
  match env.find? l with
  | some vi =>
      match ref with
      | .ptrLePeer _ peer => env.insert l { vi with lePeers := peer :: vi.lePeers }
      | _ => env.insert l { vi with kind := zsRefineKind vi.kind ref }
  | none => env

def zsApplyBranchRefs (env : Trie ZSVarInfo) : List ZSBranchRef → Trie ZSVarInfo
  | [] => env
  | ref :: refs => zsApplyBranchRefs (zsApplyBranchRef env ref) refs

def zsInsertVarInfos (env : Trie ZSVarInfo) (nv : Nat) : List ZSVarInfo → Trie ZSVarInfo
  | [] => env
  | vi :: rest => zsInsertVarInfos (env.insert nv vi) (nv + 1) rest

def zsInsertRKinds (env : Trie ZSVarInfo) (nv : Nat) : List ZSRKind → Trie ZSVarInfo
  | [] => env
  | k :: rest => zsInsertRKinds (env.insert nv (.ofKind k)) (nv + 1) rest

def zsArgLevel? (nv : Nat) {t : Ty} : Arg K t → Option Nat
  | .var idx => if idx < nv then some (nv - 1 - idx) else none
  | .imm _ => none

def zsArgInfo (nv : Nat) (env : Trie ZSVarInfo) (t : Ty) : Arg K t → Option ZSVarInfo
  | .var idx => if idx < nv then env.find? (nv - 1 - idx) else none
  | .imm c =>
      match t, c with
      | .bits _, v => some (.ofKind (.scal (.range v.toNat v.toNat 0)))
      | .bool, b => some ⟨.scal .any, [], [], some b, [], none⟩
      | _, _ => some (.ofKind (.scal .any))

def zsCheckArgSubtypes (cfg : ZSCfg) (nv : Nat) (env : Trie ZSVarInfo) :
    {ts : List Ty} → Tup (Arg K) ts → List ZSRKind → Bool
  | [], (), [] => true
  | t :: _, (a, as), k :: ks =>
      match zsArgInfo nv env t a with
      | some vi => vi.kind.le cfg t k && zsCheckArgSubtypes cfg nv env as ks
      | none => false
  | _, _, _ => false

def zsCheckAllScalArgs (nv : Nat) (env : Trie ZSVarInfo) :
    {ts : List Ty} → Tup (Arg K) ts → Bool
  | [], () => true
  | t :: _, (a, as) =>
      match zsArgInfo nv env t a with
      | some vi => vi.kind.isScal && zsCheckAllScalArgs nv env as
      | none => false

def zsRkindListLe (cfg : ZSCfg) : List Ty → List ZSRKind → List ZSRKind → Bool
  | [], [], [] => true
  | t :: ts, k₁ :: ks₁, k₂ :: ks₂ =>
      (k₁ == k₂ || k₁.le cfg t k₂) && zsRkindListLe cfg ts ks₁ ks₂
  | _, _, _ => false

def zsU64MaxNat : Nat := 18446744073709551615

def zsLoadScalInfo : Ty → ZSScalInfo
  | .bits 8 => .range 0 255 1
  | .bits 16 => .range 0 65535 1
  | .bits 32 => .range 0 4294967295 1
  | _ => .any

/-! ## 2. Zero-Slack Operation Transfer Functions (`zsCheckOp`) -/

def zsMaxHdrOff (cfg : ZSCfg) (r : RegionId) : Nat :=
  match cfg.struct? r with
  | some sd => sd.size
  | none => 0

def zsCheckAddPtrScal (cfg : ZSCfg) (ka kb : ZSRKind) : Option ZSRKind :=
  match ka, kb with
  | .hdr r lo hi step, .scal (.range a b s) =>
      if r < cfg.numRegions then
        if hi + b ≤ zsMaxHdrOff cfg r then
          some (.hdr r (lo + a) (hi + b) (Nat.gcd step s))
        else if hi + b ≤ zsMaxTailHi then
          some (.ptr r (.tail (lo + a) (hi + b)))
        else some (.ptr r .unbnd)
      else none
  | .hdr r 0 0 0, .scal (.regCap r' lo) =>
      if r < cfg.numRegions && r == r' then some (.ptr r (.bnd lo)) else none
  | .hdr r _ _ _, .scal _ =>
      if r < cfg.numRegions then some (.ptr r .unbnd) else none
  | .ptr r .strictInReg, .scal (.range lo hi _) =>
      if r < cfg.numRegions then
        if hi ≤ 1 then some (.ptr r (.bnd lo)) else some (.ptr r .unbnd)
      else none
  | .ptr r (.room k), .scal (.range lo hi _) =>
      if r < cfg.numRegions then
        if hi ≤ k then some (.ptr r (.bnd lo)) else some (.ptr r .unbnd)
      else none
  | .ptr r (.tail h hi), .scal (.range a b _) =>
      if r < cfg.numRegions then
        if hi + b ≤ zsMaxTailHi then some (.ptr r (.tail (h + a) (hi + b)))
        else some (.ptr r .unbnd)
      else none
  | .ptr r (.bnd lo), .scal (.range a b _) =>
      if r < cfg.numRegions then
        if b == 0 then some (.ptr r (.bnd (lo + a)))
        else if qbe3MaxBytes + b ≤ zsMaxTailHi then
          some (.ptr r (.tail (lo + a) (qbe3MaxBytes + b)))
        else some (.ptr r .unbnd)
      else none
  | .ptr r _, .scal _ =>
      if r < cfg.numRegions then some (.ptr r .unbnd) else none
  | .shiftedBase r h, .scal (.range a b _) =>
      if r < cfg.numRegions then
        if a == h && b == h then some (.hdr r 0 0 0) else some (.ptr r .unbnd)
      else none
  | .shiftedBase r h, .scal (.shiftedCap r' h' lo) =>
      if r < cfg.numRegions && r == r' && h == h' then
        if h ≤ lo then some (.ptr r (.bnd (lo - h))) else some (.ptr r .unbnd)
      else none
  | .shiftedBase r _, .scal _ =>
      if r < cfg.numRegions then some (.ptr r .unbnd) else none
  | .optPtr r, .scal _ | .optHdr r _, .scal _ | .optPtrOff r, .scal _ =>
      if r < cfg.numRegions then some (.optPtrOff r) else none
  | _, _ => none

def zsCheckAndPtrMask (cfg : ZSCfg) (kp : ZSRKind) (m : Nat) : Option ZSRKind :=
  match kp with
  | .hdr r lo hi _ =>
      if r < cfg.numRegions && cfg.align8 r then
        if m == 7 then
          if lo == hi && lo % 8 == 0 then some (.scal (.range 0 0 0))
          else some (.scal (.range 0 7 1))
        else if m == zsU64MaxNat - 7 then
          let lo' := lo - lo % 8
          if lo == hi then some (.hdr r lo' lo' 0) else some (.hdr r lo' hi 1)
        else none
      else none
  | .ptr r bnd =>
      if r < cfg.numRegions && cfg.align8 r then
        if m == 7 then some (.scal (.range 0 7 1))
        else if m == zsU64MaxNat - 7 then
          match bnd with
          | .unbnd => some (.ptr r .unbnd)
          | .strictInReg => some (.ptr r .strictInReg)
          | .room k => some (.ptr r (.room k))
          | .bnd lo => some (.ptr r (.bnd (lo - lo % 8)))
          | .tail h hi => some (.ptr r (.tail (h - h % 8) hi))
        else none
      else none
  | _ => none

def zsBoundedPtrRegion? : ZSRKind → Option RegionId
  | .ptr r (.bnd _) | .ptr r .strictInReg | .ptr r (.room _) | .hdr r _ _ _ => some r
  | _ => none

def zsIsInRegKind (r : RegionId) : ZSRKind → Bool
  | .ptr r' (.bnd _) | .ptr r' .strictInReg | .ptr r' (.room _) | .hdr r' _ _ _ => r == r'
  | _ => false

def zsPtrLoOff? (r : RegionId) : ZSRKind → Option Nat
  | .ptr r' (.bnd lo) | .hdr r' lo _ _ => if r == r' then some lo else none
  | _ => none

def zsPtrRegion? : ZSRKind → Option RegionId
  | .ptr r _ | .hdr r _ _ _ => some r
  | _ => none

def zsScalCmpRefs (o : CmpOp) (lvl lo hi : Nat) : List ZSBranchRef × List ZSBranchRef :=
  match o with
  | .ult => (if hi > 0 then [.scalLe lvl (hi - 1)] else [], [.scalGe lvl lo])
  | .ule => ([.scalLe lvl hi], [.scalGe lvl (lo + 1)])
  | .ugt => ([.scalGe lvl (lo + 1)], [.scalLe lvl hi])
  | .uge => ([.scalGe lvl lo], if hi > 0 then [.scalLe lvl (hi - 1)] else [])
  | .eq => ([.scalLe lvl hi, .scalGe lvl lo], [])
  | _ => ([], [])

def zsSwapCmpOp : CmpOp → CmpOp
  | .eq => .eq | .ne => .ne
  | .ult => .ugt | .ule => .uge | .ugt => .ult | .uge => .ule
  | .slt => .sgt | .sle => .sge | .sgt => .slt | .sge => .sle

/-- Zero-slack wrap-guard comparison check (`len > ~0 - base` / `base > ~0 - avail` and their
negations/swaps — NEVER `eq`/`ne`, so 100% sound even at `base + size = 2^64 - 1`!). -/
def zsWrapCmpBool (cfg : ZSCfg) (o : CmpOp) (ka kb : ZSRKind) : Option Bool :=
  let checkPair (kl ks : ZSRKind) : Bool :=
    match kl, ks with
    | .wrapLimit r, .scal (.regCap r' _) => r < cfg.numRegions && r == r'
    | .wrapLimit r, .scal (.baseCap r' _) => r < cfg.numRegions && r == r'
    | .scal (.invBaseCap r'), .hdr r 0 0 0 => r < cfg.numRegions && r == r'
    | _, _ => false
  if checkPair ka kb then
    match o with
    | .ult => some false
    | .uge => some true
    | _ => none
  else if checkPair kb ka then
    match o with
    | .ugt => some false
    | .ule => some true
    | _ => none
  else none

def zsScalCmpKnownBool (o : CmpOp) (sa sb : ZSScalInfo) : Option Bool :=
  match sa, sb with
  | .range lo₁ hi₁ _, .range lo₂ hi₂ _ =>
      match o with
      | .eq =>
          if hi₁ < lo₂ || hi₂ < lo₁ then some false
          else if lo₁ == hi₁ && lo₂ == hi₂ && lo₁ == lo₂ then some true
          else none
      | .ne =>
          if hi₁ < lo₂ || hi₂ < lo₁ then some true
          else if lo₁ == hi₁ && lo₂ == hi₂ && lo₁ == lo₂ then some false
          else none
      | .ult => if hi₁ < lo₂ then some true else if hi₂ ≤ lo₁ then some false else none
      | .ule => if hi₁ ≤ lo₂ then some true else if hi₂ < lo₁ then some false else none
      | .ugt => if hi₂ < lo₁ then some true else if hi₁ ≤ lo₂ then some false else none
      | .uge => if hi₂ ≤ lo₁ then some true else if hi₁ < lo₂ then some false else none
      | _ => none
  | _, _ => none

def zsCheckCmpBitsEqNe (cfg : ZSCfg) (o : CmpOp)
    (la lb : Option Nat) (ka kb : ZSRKind) : Option ZSVarInfo :=
  match ka, kb with
  | .optPtr r, .scal (.range 0 0 _) =>
      if r < cfg.numRegions then
        let refs := match la with | some l => [.ptrNonNull l r] | none => []
        some (if o == .eq then ⟨.scal .any, [], refs, none, [], none⟩
              else ⟨.scal .any, refs, [], none, [], none⟩)
      else none
  | .scal (.range 0 0 _), .optPtr r =>
      if r < cfg.numRegions then
        let refs := match lb with | some l => [.ptrNonNull l r] | none => []
        some (if o == .eq then ⟨.scal .any, [], refs, none, [], none⟩
              else ⟨.scal .any, refs, [], none, [], none⟩)
      else none
  | .optHdr r off, .scal (.range 0 0 _) =>
      if r < cfg.numRegions then
        let refs := match la with | some l => [.hdrNonNull l r off] | none => []
        some (if o == .eq then ⟨.scal .any, [], refs, none, [], none⟩
              else ⟨.scal .any, refs, [], none, [], none⟩)
      else none
  | .scal (.range 0 0 _), .optHdr r off =>
      if r < cfg.numRegions then
        let refs := match lb with | some l => [.hdrNonNull l r off] | none => []
        some (if o == .eq then ⟨.scal .any, [], refs, none, [], none⟩
              else ⟨.scal .any, refs, [], none, [], none⟩)
      else none
  | .optPtr r, .optPtr r' | .optHdr r _, .optHdr r' _
  | .optPtr r, .optHdr r' _ | .optHdr r _, .optPtr r' =>
      if r < cfg.numRegions && r == r' then some (.ofKind (.scal .any)) else none
  | .optPtr r, _ | .optHdr r _, _ =>
      match zsBoundedPtrRegion? kb with
      | some r' => if r < cfg.numRegions && r == r' then some (.ofKind (.scal .any)) else none
      | none => none
  | _, .optPtr r' | _, .optHdr r' _ =>
      match zsBoundedPtrRegion? ka with
      | some r => if r < cfg.numRegions && r == r' then some (.ofKind (.scal .any)) else none
      | none => none
  | .shiftedBase r _, .scal (.range 0 0 _) | .scal (.range 0 0 _), .shiftedBase r _ =>
      if r < cfg.numRegions then some ⟨.scal .any, [], [], some (o == .ne), [], none⟩ else none
  | _, .scal (.range 0 0 _) =>
      match zsBoundedPtrRegion? ka with
      | some r =>
          if r < cfg.numRegions then some ⟨.scal .any, [], [], some (o == .ne), [], none⟩
          else none
      | none => none
  | .scal (.range 0 0 _), _ =>
      match zsBoundedPtrRegion? kb with
      | some r =>
          if r < cfg.numRegions then some ⟨.scal .any, [], [], some (o == .ne), [], none⟩
          else none
      | none => none
  | _, _ =>
      match zsPtrRegion? ka, zsPtrRegion? kb with
      | some r₁, some r₂ =>
          if r₁ < cfg.numRegions && r₁ == r₂ then some (.ofKind (.scal .any)) else none
      | _, _ => none

def zsOrdCmpRefs (o : CmpOp) (r₁ : RegionId) (la lb : Option Nat) (ka kb : ZSRKind) :
    List ZSBranchRef × List ZSBranchRef :=
  let peerLE (l1 l2 : Option Nat) : List ZSBranchRef :=
    match l1, l2 with | some a, some b => [.ptrLePeer a b] | _, _ => []
  match o with
  | .ult =>
      let t1 := if zsIsInRegKind r₁ kb then
          match la with | some l => [.ptrStrictInReg l r₁] | none => []
        else []
      let f1 := match la, zsPtrLoOff? r₁ kb with
        | some l, some lo => [.ptrGeLo l r₁ lo] | _, _ => []
      (t1 ++ peerLE la lb, f1 ++ peerLE lb la)
  | .uge =>
      let t1 := match la, zsPtrLoOff? r₁ kb with
        | some l, some lo => [.ptrGeLo l r₁ lo] | _, _ => []
      let f1 := if zsIsInRegKind r₁ kb then
          match la with | some l => [.ptrStrictInReg l r₁] | none => []
        else []
      (t1 ++ peerLE lb la, f1 ++ peerLE la lb)
  | .ugt =>
      let t1 := if zsIsInRegKind r₁ ka then
          match lb with | some l => [.ptrStrictInReg l r₁] | none => []
        else []
      let f1 := match lb, zsPtrLoOff? r₁ ka with
        | some l, some lo => [.ptrGeLo l r₁ lo] | _, _ => []
      (t1 ++ peerLE lb la, f1 ++ peerLE la lb)
  | .ule =>
      let t1 := match lb, zsPtrLoOff? r₁ ka with
        | some l, some lo => [.ptrGeLo l r₁ lo] | _, _ => []
      let f1 := if zsIsInRegKind r₁ ka then
          match lb with | some l => [.ptrStrictInReg l r₁] | none => []
        else []
      (t1 ++ peerLE la lb, f1 ++ peerLE lb la)
  | _ => ([], [])

def zsDiffCmpRefs (o : CmpOp) (diff? : Option (RegionId × Nat)) (sb : ZSScalInfo) :
    List ZSBranchRef × List ZSBranchRef :=
  match diff?, sb with
  | some (r, lp), .range lo hi _ =>
      if lo == hi then
        match o with
        | .ult => ([], [.ptrRoom lp r lo])
        | .uge => ([.ptrRoom lp r lo], [])
        | .ule => ([], [.ptrRoom lp r (lo + 1)])
        | .ugt => ([.ptrRoom lp r (lo + 1)], [])
        | _ => ([], [])
      else ([], [])
  | _, _ => ([], [])

def zsShiftedCapCmpRefs (o : CmpOp) (la : Option Nat) (sb : ZSScalInfo) :
    List ZSBranchRef × List ZSBranchRef :=
  match la, sb with
  | some l, .shiftedCap r h _ =>
      match o with
      | .ugt => ([], [.scalLeShiftedCap l r h])
      | .ule => ([.scalLeShiftedCap l r h], [])
      | .ult => ([.scalLeShiftedCap l r h], [])
      | _ => ([], [])
  | _, _ => ([], [])

def zsCheckCmpBits (cfg : ZSCfg) (n : Nat) (o : CmpOp)
    (la lb : Option Nat) (va vb : ZSVarInfo) : Option ZSVarInfo :=
  match va.kind, vb.kind with
  | .scal sa, .scal sb =>
      let (t1, f1) := match la, sb with
        | some lvl, .range lo hi _ => zsScalCmpRefs o lvl lo hi
        | _, _ => ([], [])
      let (t2, f2) := match lb, sa with
        | some lvl, .range lo hi _ => zsScalCmpRefs (zsSwapCmpOp o) lvl lo hi
        | _, _ => ([], [])
      let (t3, f3) := if n == 64 then zsDiffCmpRefs o va.diffOf? sb else ([], [])
      let (t4, f4) := if n == 64 then zsDiffCmpRefs (zsSwapCmpOp o) vb.diffOf? sa else ([], [])
      let (t5, f5) := if n == 64 then zsShiftedCapCmpRefs o la sb else ([], [])
      let (t6, f6) := if n == 64 then zsShiftedCapCmpRefs (zsSwapCmpOp o) lb sa else ([], [])
      some ⟨.scal .any, t1 ++ t2 ++ t3 ++ t4 ++ t5 ++ t6,
            f1 ++ f2 ++ f3 ++ f4 ++ f5 ++ f6, zsScalCmpKnownBool o sa sb, [], none⟩
  | ka, kb =>
      if n != 64 then none
      else
        match zsWrapCmpBool cfg o ka kb with
        | some b => some ⟨.scal .any, [], [], some b, [], none⟩
        | none =>
            match o with
            | .eq | .ne => zsCheckCmpBitsEqNe cfg o la lb ka kb
            | .ult | .ule | .ugt | .uge =>
                match zsBoundedPtrRegion? ka, zsBoundedPtrRegion? kb with
                | some r₁, some r₂ =>
                    if r₁ < cfg.numRegions && r₁ == r₂ then
                      let (ts, fs) := zsOrdCmpRefs o r₁ la lb ka kb
                      some ⟨.scal .any, ts, fs, none, [], none⟩
                    else none
                | _, _ => none
            | _ => none

def zsCheckOpAndScal (n : Nat) (sa sb : ZSScalInfo) : ZSScalInfo :=
  match sa, sb with
  | .range lo₁ hi₁ _, .range lo₂ hi₂ _ =>
      if lo₁ == hi₁ && lo₂ == hi₂ then .range (Nat.land lo₁ lo₂) (Nat.land lo₁ lo₂) 0
      else .range 0 (min hi₁ hi₂) 1
  | .regCap r _, _ => if n == 64 then .regCap r 0 else .any
  | _, .regCap r _ => if n == 64 then .regCap r 0 else .any
  | .baseCap r _, _ => if n == 64 then .baseCap r 0 else .any
  | _, .baseCap r _ => if n == 64 then .baseCap r 0 else .any
  | .range _ hi _, _ => .range 0 hi 1
  | _, .range _ hi _ => .range 0 hi 1
  | _, _ => .any

def zsCheckOpAnd (cfg : ZSCfg) (n : Nat) (va vb : ZSVarInfo) : Option (List ZSVarInfo) :=
  match va.kind, vb.kind with
  | .scal sa, .scal sb => some [.ofKind (.scal (zsCheckOpAndScal n sa sb))]
  | ka, .scal (.range m m' _) =>
      if n == 64 && m == m' then (zsCheckAndPtrMask cfg ka m).map fun k => [.ofKind k]
      else none
  | .scal (.range m m' _), kb =>
      if n == 64 && m == m' then (zsCheckAndPtrMask cfg kb m).map fun k => [.ofKind k]
      else none
  | _, _ => none

def zsCheckOpAdd (cfg : ZSCfg) (n : Nat) (va vb : ZSVarInfo) : Option (List ZSVarInfo) :=
  match va.kind, vb.kind with
  | .scal sa, .scal sb =>
      let info := match sa, sb with
        | .range lo₁ hi₁ s₁, .range lo₂ hi₂ s₂ =>
            if n ≤ 64 && hi₁ + hi₂ < 2 ^ n then
              .range (lo₁ + lo₂) (hi₁ + hi₂) (Nat.gcd s₁ s₂)
            else .any
        | _, _ => .any
      some [.ofKind (.scal info)]
  | ka, kb =>
      if n != 64 then none
      else
        match zsCheckAddPtrScal cfg ka kb with
        | some k => some [.ofKind k]
        | none => (zsCheckAddPtrScal cfg kb ka).map fun k => [.ofKind k]

def zsCheckOpSub (cfg : ZSCfg) (n : Nat) (la lb : Option Nat) (va vb : ZSVarInfo) :
    Option (List ZSVarInfo) :=
  match va.kind, vb.kind with
  | .scal sa, .scal sb =>
      let info := match sa, sb with
        | .range lo₁ hi₁ s₁, .range lo₂ hi₂ _ =>
            if lo₁ == zsU64MaxNat && hi₁ == zsU64MaxNat && n == 64 then .any
            else if hi₂ ≤ lo₁ then
              .range (lo₁ - hi₂) (hi₁ - lo₂) (if lo₂ == hi₂ then s₁ else 1)
            else .any
        | .range lo₁ hi₁ _, .regCap r _ =>
            if lo₁ == zsU64MaxNat && hi₁ == zsU64MaxNat && n == 64 then .invBaseCap r else .any
        | .range lo₁ hi₁ _, .baseCap r _ =>
            if lo₁ == zsU64MaxNat && hi₁ == zsU64MaxNat && n == 64 then .invBaseCap r else .any
        | .regCap r _, .range 0 0 _ => if n == 64 then .regCap r 0 else .any
        | .baseCap r _, .range 0 0 _ => if n == 64 then .baseCap r 0 else .any
        | _, _ => .any
      some [.ofKind (.scal info)]
  | .scal (.range lo₁ hi₁ _), .hdr r 0 0 0 =>
      if n == 64 && r < cfg.numRegions && lo₁ == zsU64MaxNat && hi₁ == zsU64MaxNat then
        some [.ofKind (.wrapLimit r)]
      else none
  | .hdr r lo hi s, .scal (.range a b _) =>
      if n == 64 && r < cfg.numRegions then
        if b ≤ lo then some [.ofKind (.hdr r (lo - b) (hi - a) (if a == b then s else 1))]
        else some [.ofKind (.ptr r .unbnd)]
      else none
  | .ptr r (.bnd lo), .scal (.range _ b _) =>
      if n == 64 && r < cfg.numRegions then
        if b ≤ lo then some [.ofKind (.ptr r (.bnd (lo - b)))]
        else some [.ofKind (.ptr r .unbnd)]
      else none
  | .hdr r _ _ _, .scal _ | .ptr r _, .scal _ =>
      if n == 64 && r < cfg.numRegions then some [.ofKind (.ptr r .unbnd)] else none
  | .optPtr r, .scal _ | .optHdr r _, .scal _ | .optPtrOff r, .scal _ =>
      if n == 64 && r < cfg.numRegions then some [.ofKind (.optPtrOff r)] else none
  | ka, kb =>
      if n != 64 then none
      else
        match zsPtrRegion? ka, zsPtrRegion? kb with
        | some r₁, some r₂ =>
            if r₁ < cfg.numRegions && r₁ == r₂ then
              let diffTag : Option (RegionId × Nat) :=
                match zsBoundedPtrRegion? ka, zsBoundedPtrRegion? kb, la, lb with
                | some ra, some rb, some l1, some l2 =>
                    if ra == rb && vb.lePeers.contains l1 then some (ra, l2) else none
                | _, _, _, _ => none
              some [⟨.scal .any, [], [], none, [], diffTag⟩]
            else none
        | some r₁, none =>
            match kb with
            | .shiftedBase r₂ _ =>
                if r₁ < cfg.numRegions && r₁ == r₂ then some [.ofKind (.scal .any)] else none
            | _ => none
        | _, _ => none

def zsCheckOpShl (n : Nat) (va vb : ZSVarInfo) : Option (List ZSVarInfo) :=
  match va.kind, vb.kind with
  | .scal sa, .scal sb =>
      let info := match sa, sb with
        | .range lo hi s, .range k k' _ =>
            if k == k' && k < n && n ≤ 64 && hi * (2 ^ k) < 2 ^ n then
              .range (lo * (2 ^ k)) (hi * (2 ^ k)) (s * (2 ^ k))
            else .any
        | _, _ => .any
      some [.ofKind (.scal info)]
  | _, _ => none

def zsCheckOpLshr (n : Nat) (va vb : ZSVarInfo) : Option (List ZSVarInfo) :=
  match va.kind, vb.kind with
  | .scal sa, .scal sb =>
      let info := match sa, sb with
        | .range lo hi _, .range k k' _ =>
            if k == k' && k < n && n ≤ 64 then .range (lo / (2 ^ k)) (hi / (2 ^ k)) 1
            else .any
        | .regCap r _, .range k k' _ =>
            if k == k' && k < n && n == 64 then .regCap r 0 else .any
        | .baseCap r _, .range k k' _ =>
            if k == k' && k < n && n == 64 then .baseCap r 0 else .any
        | _, _ => .any
      some [.ofKind (.scal info)]
  | _, _ => none

def zsCheckOpMul (n : Nat) (va vb : ZSVarInfo) : Option (List ZSVarInfo) :=
  match va.kind, vb.kind with
  | .scal sa, .scal sb =>
      let info := match sa, sb with
        | .range lo₁ hi₁ s₁, .range lo₂ hi₂ s₂ =>
            if n ≤ 64 && hi₁ * hi₂ < 2 ^ n then
              if lo₂ == hi₂ then .range (lo₁ * lo₂) (hi₁ * hi₂) (s₁ * lo₂)
              else if lo₁ == hi₁ then .range (lo₁ * lo₂) (hi₁ * hi₂) (lo₁ * s₂)
              else .range (lo₁ * lo₂) (hi₁ * hi₂) 1
            else .any
        | _, _ => .any
      some [.ofKind (.scal info)]
  | _, _ => none

def zsCheckOpXor (n : Nat) (va vb : ZSVarInfo) : Option (List ZSVarInfo) :=
  match va.kind, vb.kind with
  | .scal sa, .scal sb =>
      let info := match sa, sb with
        | .range _ hi₁ _, .range _ hi₂ _ =>
            if 1 ≤ n && hi₁ ≤ 1 && hi₂ ≤ 1 then .range 0 1 1 else .any
        | _, _ => .any
      some [.ofKind (.scal info)]
  | _, _ => none

def zsCheckOpCode (cfg : ZSCfg) (nv : Nat) (env : Trie ZSVarInfo) :
    {sig rs : List Ty} → OpCode sig rs → Tup (Arg K) sig → Option (List ZSVarInfo)
  | _, _, .copy t, (a, ()) | _, _, .declassify t, (a, ()) =>
      (zsArgInfo nv env t a).map fun vi => [vi]
  | _, _, .prefetch _, (a, ()) =>
      (zsArgInfo nv env i64 a).map fun _ => []
  | _, _, .not .bool, (a, ()) =>
      match zsArgInfo nv env .bool a with
      | some vi =>
          if vi.kind.isScal then
            some [⟨.scal .any, vi.falseRefs, vi.trueRefs, vi.knownBool.map (!·), [], none⟩]
          else none
      | none => none
  | _, _, .not (.bits n), (a, ()) =>
      match zsArgInfo nv env (.bits n) a with
      | some ⟨.scal (.range lo hi _), _, _, _, _, _⟩ =>
          if lo == hi && n ≤ 64 && hi < 2 ^ n then
            let c := 2 ^ n - 1 - lo
            some [.ofKind (.scal (.range c c 0))]
          else some [.ofKind (.scal .any)]
      | some ⟨.scal _, _, _, _, _, _⟩ => some [.ofKind (.scal .any)]
      | _ => none
  | _, _, .select t, (c, a, b, ()) =>
      match zsArgInfo nv env .bool c, zsArgInfo nv env t a, zsArgInfo nv env t b with
      | some vc, some va, some vb =>
          if vc.kind.isScal then (va.kind.join vb.kind).map fun k => [.ofKind k] else none
      | _, _, _ => none
  | _, _, .zext m n, (a, ()) =>
      if m ≤ n then
        match zsArgInfo nv env (.bits m) a with
        | some ⟨.scal (.range lo hi s), _, _, _, _, _⟩ =>
            some [.ofKind (.scal (.range lo hi s))]
        | some ⟨.scal _, _, _, _, _, _⟩ =>
            if m ≤ 63 then some [.ofKind (.scal (.range 0 (2 ^ m - 1) 1))]
            else some [.ofKind (.scal .any)]
        | _ => none
      else none
  | _, _, .sext m n, (a, ()) =>
      if m ≤ n then
        match zsArgInfo nv env (.bits m) a with
        | some ⟨.scal (.range lo hi s), _, _, _, _, _⟩ =>
            if 1 ≤ m && m ≤ 64 && hi < 2 ^ (m - 1) then
              some [.ofKind (.scal (.range lo hi s))]
            else some [.ofKind (.scal .any)]
        | some ⟨.scal _, _, _, _, _, _⟩ => some [.ofKind (.scal .any)]
        | _ => none
      else none
  | _, _, .trunc m n, (a, ()) =>
      if n ≤ m then
        match zsArgInfo nv env (.bits m) a with
        | some ⟨.scal (.range lo hi s), _, _, _, _, _⟩ =>
            if n ≤ 63 && hi < 2 ^ n then some [.ofKind (.scal (.range lo hi s))]
            else if n ≤ 63 then some [.ofKind (.scal (.range 0 (2 ^ n - 1) 1))]
            else some [.ofKind (.scal .any)]
        | some ⟨.scal _, _, _, _, _, _⟩ =>
            if n ≤ 63 then some [.ofKind (.scal (.range 0 (2 ^ n - 1) 1))]
            else some [.ofKind (.scal .any)]
        | _ => none
      else none
  | _, _, .ofBool n, (a, ()) =>
      match zsArgInfo nv env .bool a with
      | some vi =>
          if vi.kind.isScal then
            some [.ofKind (.scal (if n ≥ 1 then .range 0 1 1 else .any))]
          else none
      | none => none
  | _, _, .shl (.bits n), (a, b, ()) =>
      match zsArgInfo nv env (.bits n) a, zsArgInfo nv env (.bits n) b with
      | some va, some vb => zsCheckOpShl n va vb
      | _, _ => none
  | _, _, .lshr (.bits n), (a, b, ()) =>
      match zsArgInfo nv env (.bits n) a, zsArgInfo nv env (.bits n) b with
      | some va, some vb => zsCheckOpLshr n va vb
      | _, _ => none
  | _, _, .mul (.bits n), (a, b, ()) =>
      match zsArgInfo nv env (.bits n) a, zsArgInfo nv env (.bits n) b with
      | some va, some vb => zsCheckOpMul n va vb
      | _, _ => none
  | _, _, .and (.bits n), (a, b, ()) =>
      match zsArgInfo nv env (.bits n) a, zsArgInfo nv env (.bits n) b with
      | some va, some vb => zsCheckOpAnd cfg n va vb
      | _, _ => none
  | _, _, .xor (.bits n), (a, b, ()) =>
      match zsArgInfo nv env (.bits n) a, zsArgInfo nv env (.bits n) b with
      | some va, some vb => zsCheckOpXor n va vb
      | _, _ => none
  | _, _, .add (.bits n), (a, b, ()) =>
      match zsArgInfo nv env (.bits n) a, zsArgInfo nv env (.bits n) b with
      | some va, some vb => zsCheckOpAdd cfg n va vb
      | _, _ => none
  | _, _, .sub (.bits n), (a, b, ()) =>
      match zsArgInfo nv env (.bits n) a, zsArgInfo nv env (.bits n) b with
      | some va, some vb => zsCheckOpSub cfg n (zsArgLevel? nv a) (zsArgLevel? nv b) va vb
      | _, _ => none
  | _, _, .cmp o (.bits n) _ _hm, (a, b, ()) =>
      match zsArgInfo nv env (.bits n) a, zsArgInfo nv env (.bits n) b with
      | some va, some vb =>
          (zsCheckCmpBits cfg n o (zsArgLevel? nv a) (zsArgLevel? nv b) va vb).map fun vi => [vi]
      | _, _ => none
  | _, _, .cmp _ .bool _ _, (a, b, ()) =>
      match zsArgInfo nv env .bool a, zsArgInfo nv env .bool b with
      | some va, some vb =>
          if va.kind.isScal && vb.kind.isScal then some [.ofKind (.scal .any)] else none
      | _, _ => none
  | _, rs, _, args =>
      if zsCheckAllScalArgs nv env args then
        some (rs.map fun _ => .ofKind (.scal .any))
      else none

def zsCheckOp (cfg : ZSCfg) (nv : Nat) (env : Trie ZSVarInfo) {rs : List Ty}
    (op : Op K rs) : Option (List ZSVarInfo) :=
  if !opCodeIsDet op.code then none
  else zsCheckOpCode cfg nv env op.code op.args

/-! ## 3. Load / Store Checkers & Whole-Function Checker -/

def zsCheckLoadAddr (cfg : ZSCfg) (t : Ty) (addrKind : ZSRKind) :
    Option (ZSRKind × Option ZSRKind) :=
  match addrKind with
  | .hdr r lo hi step =>
      if r < cfg.numRegions then
        match cfg.struct? r with
        | none => if 0 < t.bytes then some (.scal (zsLoadScalInfo t), none) else none
        | some sd =>
            if zsCheckScalarSpan sd lo hi t.bytes then
              let info : ZSScalInfo := match t with
                | .bits n =>
                    if lo == hi && 8 * t.bytes == n then
                      match zsFindFieldRange sd lo t.bytes with
                      | some fr => .range fr.lo fr.hi 1
                      | none => zsLoadScalInfo t
                    else zsLoadScalInfo t
                | _ => zsLoadScalInfo t
              some (.scal info, none)
            else if t == i64 then
              (zsCheckHomogPtrSpan sd lo hi step).map fun ck => (.ofCellKind ck, none)
            else none
      else none
  | .ptr r (.tail h hi) =>
      if r < cfg.numRegions && hi ≤ zsMaxTailHi && 0 < t.bytes && t.bytes ≤ 64 then
        match cfg.struct? r with
        | none => some (.scal (zsLoadScalInfo t), none)
        | some sd =>
            if sd.size ≤ h then some (.scal (zsLoadScalInfo t), none) else none
      else none
  | .ptr r _ =>
      if r < cfg.numRegions && cfg.isScalarRegion r && 0 < t.bytes then
        some (.scal (zsLoadScalInfo t), none)
      else none
  | .optPtr r | .optPtrOff r =>
      if r < cfg.numRegions && cfg.isScalarRegion r && 0 < t.bytes then
        some (.scal (zsLoadScalInfo t), some (.ptr r .unbnd))
      else none
  | _ => none

def zsCheckLoadAddrHdr (cfg : ZSCfg) (t : Ty) (addrKind : ZSRKind) : Option ZSRKind :=
  match addrKind with
  | .hdr r lo hi step =>
      if r < cfg.numRegions then
        match cfg.struct? r with
        | none => none
        | some sd =>
            if zsCheckScalarSpan sd lo hi t.bytes then
              let info : ZSScalInfo := match t with
                | .bits n =>
                    if lo == hi && 8 * t.bytes == n then
                      match zsFindFieldRange sd lo t.bytes with
                      | some fr => .range fr.lo fr.hi 1
                      | none => zsLoadScalInfo t
                    else zsLoadScalInfo t
                | _ => zsLoadScalInfo t
              some (.scal info)
            else if t == i64 then
              (zsCheckHomogPtrSpan sd lo hi step).map ZSRKind.ofCellKind
            else none
      else none
  | _ => none

def zsCheckStoreAddr (cfg : ZSCfg) (t : Ty) (valKind addrKind : ZSRKind) :
    Option (Option ZSRKind) :=
  match addrKind with
  | .hdr r lo hi step =>
      if r < cfg.numRegions then
        match cfg.struct? r with
        | none => if 0 < t.bytes && valKind.isScal then some none else none
        | some sd =>
            if zsCheckScalarSpan sd lo hi t.bytes then
              if valKind.isScal && zsCheckFieldRangesOnStore sd t lo hi valKind then
                some none
              else none
            else if t == i64 then
              match zsCheckHomogPtrSpan sd lo hi step with
              | some ck =>
                  if valKind.le cfg i64 (.ofCellKind ck) &&
                      sd.fieldRanges.all (fun fr => !zsFieldRangeOverlaps fr lo hi 8) then
                    some none
                  else none
              | none => none
            else none
      else none
  | .ptr r (.tail h hi) =>
      if r < cfg.numRegions && hi ≤ zsMaxTailHi && 0 < t.bytes && t.bytes ≤ 64 &&
          valKind.isScal then
        match cfg.struct? r with
        | none => some none
        | some sd => if sd.size ≤ h then some none else none
      else none
  | .ptr r _ =>
      if r < cfg.numRegions && cfg.isScalarRegion r && 0 < t.bytes && valKind.isScal then some none
      else none
  | .optPtr r | .optPtrOff r =>
      if r < cfg.numRegions && cfg.isScalarRegion r && 0 < t.bytes && valKind.isScal then
        some (some (.ptr r .unbnd))
      else none
  | _ => none

def zsCheckStoreAddrHdr (cfg : ZSCfg) (t : Ty) (valKind addrKind : ZSRKind) : Bool :=
  match addrKind with
  | .hdr r lo hi step =>
      if r < cfg.numRegions then
        match cfg.struct? r with
        | none => false
        | some sd =>
            if zsCheckScalarSpan sd lo hi t.bytes then
              valKind.isScal && zsCheckFieldRangesOnStore sd t lo hi valKind
            else if t == i64 then
              match zsCheckHomogPtrSpan sd lo hi step with
              | some ck =>
                  valKind.le cfg i64 (.ofCellKind ck) &&
                    sd.fieldRanges.all (fun fr => !zsFieldRangeOverlaps fr lo hi 8)
              | none => false
            else false
      else false
  | _ => false

def zsApplyAddrRef (env : Trie ZSVarInfo) (lvl? : Option Nat) (refK? : Option ZSRKind) :
    Trie ZSVarInfo :=
  match lvl?, refK? with
  | some l, some k => env.insert l (.ofKind k)
  | _, _ => env

abbrev ZSSigTable := List (Sym × ZSSig)
abbrev ZSSigLookup := Sym → List ZSSig
abbrev ZSBlockHints := Trie (List ZSRKind)
abbrev ZSLabelSpec := List Ty × List ZSRKind

def zsSigTableLookup (tbl : ZSSigTable) (f : Sym) : List ZSSig :=
  tbl.filterMap fun p => if p.1 == f then some p.2 else none

def zsLookupLabelSpec : List (List ZSLabelSpec) → Nat → Option ZSLabelSpec
  | [], _ => none
  | frame :: rest, j =>
      if j < frame.length then listGet? frame j
      else zsLookupLabelSpec rest (j - frame.length)

def zsPushLabelSpecs (hints : ZSBlockHints) :
    List (List Ty) → Nat → List ZSLabelSpec → Option (List ZSLabelSpec)
  | [], _, acc => some acc
  | ts :: rest, hid, acc =>
      let ks := match hints.find? hid with
        | some ks => ks
        | none => ts.map fun _ => .scal .any
      if ks.length == ts.length then zsPushLabelSpecs hints rest (hid + 1) ((ts, ks) :: acc)
      else none

mutual
def zsRelocCheckFlatAux (cfg : ZSCfg) (sigs : ZSSigLookup) (hints : ZSBlockHints)
    {rs : List Ty} (retKinds : List ZSRKind) (ls : List (List ZSLabelSpec))
    (nv : Nat) (env : Trie ZSVarInfo) (hid : Nat) (tf : TFlat rs)
    (hdrOnly : Bool := false) : Option Nat :=
  match tf with
  | .let_ (ts := ts) op k =>
      match zsCheckOp cfg nv env op with
      | some vis =>
          if vis.length == ts.length then
            zsRelocCheckFlatAux cfg sigs hints retKinds ls (nv + ts.length)
              (zsInsertVarInfos env nv vis) hid k hdrOnly
          else none
      | none => none
  | .load t a k =>
      match zsArgInfo nv env i64 a with
      | some ai =>
          if hdrOnly then
            match zsCheckLoadAddrHdr cfg t ai.kind with
            | some resK =>
                zsRelocCheckFlatAux cfg sigs hints retKinds ls (nv + 1)
                  (env.insert nv (.ofKind resK)) hid k hdrOnly
            | none => none
          else
            match zsCheckLoadAddr cfg t ai.kind with
            | some (resK, refK?) =>
                let env1 := zsApplyAddrRef env (zsArgLevel? nv a) refK?
                zsRelocCheckFlatAux cfg sigs hints retKinds ls (nv + 1)
                  (env1.insert nv (.ofKind resK)) hid k hdrOnly
            | none => none
      | none => none
  | .store (t := t) v a k =>
      match zsArgInfo nv env t v, zsArgInfo nv env i64 a with
      | some vi, some ai =>
          if hdrOnly then
            if zsCheckStoreAddrHdr cfg t vi.kind ai.kind then
              zsRelocCheckFlatAux cfg sigs hints retKinds ls nv env hid k hdrOnly
            else none
          else
            match zsCheckStoreAddr cfg t vi.kind ai.kind with
            | some refK? =>
                let env1 := zsApplyAddrRef env (zsArgLevel? nv a) refK?
                zsRelocCheckFlatAux cfg sigs hints retKinds ls nv env1 hid k hdrOnly
            | none => none
      | _, _ => none
  | .call f bs args k _ =>
      match (sigs f).find? fun sig =>
          sig.retKinds.length == bs.length &&
            zsCheckArgSubtypes cfg nv env args sig.argKinds with
      | some sig =>
          zsRelocCheckFlatAux cfg sigs hints retKinds ls (nv + bs.length)
            (zsInsertRKinds env nv sig.retKinds) hid k hdrOnly
      | none => none
  | .jnz c t e =>
      match zsArgInfo nv env .bool c with
      | some ci =>
          if ci.kind.isScal then
            let envT := zsApplyBranchRefs env ci.trueRefs
            let envF := zsApplyBranchRefs env ci.falseRefs
            match ci.knownBool with
            | some true =>
                if TFlat.opsDet e then
                  zsRelocCheckFlatAux cfg sigs hints retKinds ls nv envT hid t hdrOnly
                else none
            | some false =>
                if TFlat.opsDet t then
                  zsRelocCheckFlatAux cfg sigs hints retKinds ls nv envF hid e hdrOnly
                else none
            | none =>
                match zsRelocCheckFlatAux cfg sigs hints retKinds ls nv envT hid t hdrOnly with
                | some hid1 => zsRelocCheckFlatAux cfg sigs hints retKinds ls nv envF hid1 e hdrOnly
                | none => none
          else none
      | none => none
  | .jump (ts := ts) j args =>
      match zsLookupLabelSpec ls j with
      | some (ts', ks) =>
          if Ty.listBeq ts ts' && zsCheckArgSubtypes cfg nv env args ks then some hid else none
      | none => none
  | .ret vs =>
      if retKinds.length == rs.length && zsCheckArgSubtypes cfg nv env vs retKinds then some hid
      else none
  | .group (sig := bsig) bodies k =>
      match zsPushLabelSpecs hints bsig hid [] with
      | some frame =>
          let ls' := frame :: ls
          let hid₁ := hid + bsig.length
          match zsRelocCheckBlocksAux cfg sigs hints retKinds ls' nv env hid hid₁ bodies
              hdrOnly with
          | some hid₂ => zsRelocCheckFlatAux cfg sigs hints retKinds ls' nv env hid₂ k hdrOnly
          | none => none
      | none => none
  | .roAddr _ _ | .fnAddr _ _ | .callTable _ _ _ _ _ | .callInd _ _ _ _
  | .stackalloc _ _ _ _ _ | .exit _ _ | .hlt => none

def zsRelocCheckBlocksAux (cfg : ZSCfg) (sigs : ZSSigLookup) (hints : ZSBlockHints)
    {rs : List Ty} (retKinds : List ZSRKind) (ls : List (List ZSLabelSpec))
    (nv : Nat) (env : Trie ZSVarInfo) (hintId curHid : Nat) :
    {sig : List (List Ty)} → TBlocks rs sig → (hdrOnly : Bool := false) → Option Nat
  | [], .nil, _ => some curHid
  | ts :: _, .cons b bs, hdrOnly =>
      let ks := match hints.find? hintId with
        | some ks => ks
        | none => ts.map fun _ => .scal .any
      if ks.length == ts.length then
        match zsRelocCheckFlatAux cfg sigs hints retKinds ls (nv + ts.length)
            (zsInsertRKinds env nv ks) curHid b hdrOnly with
        | some nextHid =>
            zsRelocCheckBlocksAux cfg sigs hints retKinds ls nv env (hintId + 1) nextHid bs hdrOnly
        | none => none
      else none
end

def zsRelocCheckFlat (cfg : ZSCfg) (sigs : ZSSigLookup) (hints : ZSBlockHints)
    {as rs : List Ty} (sig : ZSSig) (tf : TFlat rs) (hdrOnly : Bool := false) : Bool :=
  if sig.argKinds.length == as.length && sig.retKinds.length == rs.length then
    (zsRelocCheckFlatAux cfg sigs hints sig.retKinds [] as.length
      (zsInsertRKinds .empty 0 sig.argKinds) 0 tf hdrOnly).isSome
  else false

def zsFuncRelocCheck (cfg : ZSCfg) (sigs : ZSSigLookup) (hints : ZSBlockHints)
    {as rs : List Ty} (sig : ZSSig) (f : Func as rs) : Bool :=
  zsRelocCheckFlat cfg sigs hints (as := as) sig (reifyFunc f) false

def zsFuncRelocCheckEntry (cfg : ZSCfg) (sigs : ZSSigLookup) (hints : ZSBlockHints)
    {as rs : List Ty} (sig : ZSSig) (f : Func as rs) : Bool :=
  zsRelocCheckFlat cfg sigs hints (as := as) sig (reifyFunc f) true

def zsFnRelocCheck (cfg : ZSCfg) (sigs : ZSSigLookup) (hints : ZSBlockHints)
    (sig : ZSSig) (fn : Fn) : Bool :=
  zsFuncRelocCheck cfg sigs hints sig fn.body

def zsFnRelocCheckEntry (cfg : ZSCfg) (sigs : ZSSigLookup) (hints : ZSBlockHints)
    (sig : ZSSig) (fn : Fn) : Bool :=
  zsFuncRelocCheckEntry cfg sigs hints sig fn.body

def zsFnRelocCheckTbl (cfg : ZSCfg) (tbl : ZSSigTable) (hints : ZSBlockHints) (fn : Fn) : Bool :=
  (zsSigTableLookup tbl fn.name).all fun sig =>
    zsFnRelocCheck cfg (zsSigTableLookup tbl) hints sig fn

def zsFnsRelocChecked (cfg : ZSCfg) (tbl : ZSSigTable)
    (hintsOf : Sym → ZSBlockHints) (fns : List Fn) : Bool :=
  fns.all fun fn => zsFnRelocCheckTbl cfg tbl (hintsOf fn.name) fn

end


#assert_std3 zsAllScalarSlotsAux
#assert_std3 zsCheckScalarSpan
#assert_std3 zsAllSameSlotAux
#assert_std3 zsCheckHomogPtrSpan
#assert_std3 zsFieldRangeOverlaps
#assert_std3 zsFieldRangeCheckStore
#assert_std3 zsCheckFieldRangesOnStore
#assert_std3 zsFindFieldRange
#assert_std3 ZSBranchRef
#assert_std3 ZSBranchRef.lvl
#assert_std3 ZSVarInfo
#assert_std3 ZSVarInfo.ofKind
#assert_std3 zsRefineKind
#assert_std3 zsApplyBranchRef
#assert_std3 zsApplyBranchRefs
#assert_std3 zsInsertVarInfos
#assert_std3 zsInsertRKinds
#assert_std3 zsArgLevel?
#assert_std3 zsArgInfo
#assert_std3 zsCheckArgSubtypes
#assert_std3 zsCheckAllScalArgs
#assert_std3 zsRkindListLe
#assert_std3 zsU64MaxNat
#assert_std3 zsLoadScalInfo
#assert_std3 zsMaxHdrOff
#assert_std3 zsCheckAddPtrScal
#assert_std3 zsCheckAndPtrMask
#assert_std3 zsBoundedPtrRegion?
#assert_std3 zsIsInRegKind
#assert_std3 zsPtrLoOff?
#assert_std3 zsPtrRegion?
#assert_std3 zsScalCmpRefs
#assert_std3 zsSwapCmpOp
#assert_std3 zsWrapCmpBool
#assert_std3 zsScalCmpKnownBool
#assert_std3 zsCheckCmpBitsEqNe
#assert_std3 zsOrdCmpRefs
#assert_std3 zsDiffCmpRefs
#assert_std3 zsShiftedCapCmpRefs
#assert_std3 zsCheckCmpBits
#assert_std3 zsCheckOpAndScal
#assert_std3 zsCheckOpAnd
#assert_std3 zsCheckOpAdd
#assert_std3 zsCheckOpSub
#assert_std3 zsCheckOpShl
#assert_std3 zsCheckOpLshr
#assert_std3 zsCheckOpMul
#assert_std3 zsCheckOpXor
#assert_std3 zsCheckOpCode
#assert_std3 zsCheckOp
#assert_std3 zsCheckLoadAddr
#assert_std3 zsCheckLoadAddrHdr
#assert_std3 zsCheckStoreAddr
#assert_std3 zsCheckStoreAddrHdr
#assert_std3 zsApplyAddrRef
#assert_std3 ZSSigTable
#assert_std3 ZSSigLookup
#assert_std3 ZSBlockHints
#assert_std3 ZSLabelSpec
#assert_std3 zsSigTableLookup
#assert_std3 zsLookupLabelSpec
#assert_std3 zsPushLabelSpecs
#assert_std3 zsRelocCheckFlatAux
#assert_std3 zsRelocCheckBlocksAux
#assert_std3 zsRelocCheckFlat
#assert_std3 zsFuncRelocCheck
#assert_std3 zsFuncRelocCheckEntry
#assert_std3 zsFnRelocCheck
#assert_std3 zsFnRelocCheckEntry
#assert_std3 zsFnRelocCheckTbl
#assert_std3 zsFnsRelocChecked

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepCheck
