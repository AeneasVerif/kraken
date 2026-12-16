/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public meta import Lean
public meta import Lean.Compiler.Options
public meta import LeanQbe.T.Native.Std3GuardElab
public meta import LeanQbe.T.Native.QbePhoasJitBridge
import LeanQbe.T.Native.Qbe3Wp

/-!
# Arch-Free `Std3Guard` + Compile-Time `EnvPinned` Gate & IR Preparer (`QbePhoasJitBridgeElab`)

Pure, safe (`0` `unsafe`, `0` `evalConst`, `0` `@[extern]`, `0` custom axioms, `0` `Amd64`/`Arm64`,
`0` `LeanQbeNative`) meta-phase gate invoked by `test/lean_kernel/lk_phoas_jit_bridge.cpp`:

1. **P0-2 (Compile-Time Baked `EnvPinned` + `Quot.init`)**: verifies `pe.checked.get.quotInit ==
   true`, checks exact `QuotVal.kind` (`0..3`), rejects any local `map₂` shadow of ANY pinned
   constant, and checks module-origin + exact FIPS 180-4 SHA-256 structural `ConstantInfo` digests
   against a **compile-time-baked transitive closure pin table** (all core + `Qbe3Wp` constants,
   zero runtime `LEAN_PATH` trust!), plus `Std3Guard` on `evalQbe3Wp`.
2. **P0-1 (`hwp` `<= std3` Proof Gate)**: when gating an `evalQbe3Wp` trigger, runs `Std3Guard` on
   `hwp : Qbe3WpSingleton mod fn b0 b1 b2` (rejecting `sorryAx`, custom axioms,
   `unsafe`/`partial`/`opaque`/`meta`, and `@[extern]`/`@[implemented_by]`/`@[csimp]` across the
   full `.olean.private`-resolved proof closure).
3. **P0-5 (Full-Closure `isMeta := true` IR Audit + Non-`meta` Local `qbe3WrapMod` Replay)**:
   verifies structural `ConstantInfo` parity between `pe` and reloaded `irEnv` across the entire
   transitive constant closure AND runs `Std3Guard` directly on `irEnv` (exercising `checkIRRoots`
   on all transitive `.ir` decls), with per-imported-dep parity + `Std3Guard` caching.
4. **P1-1 (Strict Cache Keys)**: keys in-process caches by C++'s monotonic `map₁` identity UID
   (`envUid`), `ImportStamp`, per-module header fingerprint, and exact target `ConstantInfo`, and
   guards `Std3Guard`'s `impCache` against cross-environment reuse.
-/

set_option autoImplicit false

public meta section

namespace LeanQbe.T.Native.QbePhoasJitBridge

open Lean Std
open LeanQbe.T
open LeanQbe.T.Native
open LeanQbe.T.Native.Std3Guard

/-! ## 1. Pure FIPS 180-4 Streaming SHA-256 & Structural `ConstantInfo` Digest -/

private def sha256K : Array UInt32 := #[
  0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5,
  0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
  0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
  0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
  0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85,
  0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
  0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
  0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2
]

@[inline] private def rotr32 (x n : UInt32) : UInt32 :=
  (x >>> n) ||| (x <<< (32 - n))

private def sha256Compress (h : Array UInt32) (blk : ByteArray) : Array UInt32 := Id.run do
  let mut w : Array UInt32 := Array.replicate 64 0
  for i in [:16] do
    let j := i * 4
    let v : UInt32 :=
      ((blk.get! j).toUInt32 <<< 24) ||| ((blk.get! (j + 1)).toUInt32 <<< 16) |||
      ((blk.get! (j + 2)).toUInt32 <<< 8) ||| (blk.get! (j + 3)).toUInt32
    w := w.set! i v
  for i in [16:64] do
    let w15 := w[i - 15]!
    let w2 := w[i - 2]!
    let s0 := rotr32 w15 7 ^^^ rotr32 w15 18 ^^^ (w15 >>> 3)
    let s1 := rotr32 w2 17 ^^^ rotr32 w2 19 ^^^ (w2 >>> 10)
    w := w.set! i (w[i - 16]! + s0 + w[i - 7]! + s1)
  let mut a := h[0]!; let mut b := h[1]!; let mut c := h[2]!; let mut d := h[3]!
  let mut e := h[4]!; let mut f := h[5]!; let mut g := h[6]!; let mut hh := h[7]!
  for i in [:64] do
    let s1 := rotr32 e 6 ^^^ rotr32 e 11 ^^^ rotr32 e 25
    let ch := (e &&& f) ^^^ ((~~~e) &&& g)
    let t1 := hh + s1 + ch + sha256K[i]! + w[i]!
    let s0 := rotr32 a 2 ^^^ rotr32 a 13 ^^^ rotr32 a 22
    let maj := (a &&& b) ^^^ (a &&& c) ^^^ (b &&& c)
    let t2 := s0 + maj
    hh := g; g := f; f := e; e := d + t1; d := c; c := b; b := a; a := t1 + t2
  #[h[0]! + a, h[1]! + b, h[2]! + c, h[3]! + d,
    h[4]! + e, h[5]! + f, h[6]! + g, h[7]! + hh]

private structure Sha256Ctx where
  h : Array UInt32
  buf : ByteArray
  totalBytes : UInt64

private def Sha256Ctx.init : Sha256Ctx :=
  { h := #[0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a,
           0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19]
    buf := ByteArray.emptyWithCapacity 64
    totalBytes := 0 }

private def Sha256Ctx.pushByte (c : Sha256Ctx) (b : UInt8) : Sha256Ctx :=
  let buf := c.buf.push b
  let tot := c.totalBytes + 1
  if buf.size == 64 then
    { h := sha256Compress c.h buf, buf := ByteArray.emptyWithCapacity 64, totalBytes := tot }
  else
    { h := c.h, buf := buf, totalBytes := tot }

private def Sha256Ctx.pushBytes (c : Sha256Ctx) (bs : ByteArray) : Sha256Ctx := Id.run do
  let mut s := c
  for i in [:bs.size] do
    s := s.pushByte (bs.get! i)
  s

private partial def Sha256Ctx.pushNat (c : Sha256Ctx) (n : Nat) : Sha256Ctx :=
  let b : UInt8 := (n % 128).toUInt8
  let rest := n / 128
  if rest == 0 then c.pushByte b
  else (c.pushByte (b ||| 0x80)).pushNat rest

private def Sha256Ctx.pushBool (c : Sha256Ctx) (b : Bool) : Sha256Ctx :=
  c.pushByte (if b then 1 else 0)

private def Sha256Ctx.pushStr (c : Sha256Ctx) (s : String) : Sha256Ctx :=
  let bs := s.toUTF8
  (c.pushNat bs.size).pushBytes bs

private def Sha256Ctx.pushName (c : Sha256Ctx) : Name → Sha256Ctx
  | .anonymous => c.pushByte 0
  | .str p s => ((c.pushByte 1).pushName p).pushStr s
  | .num p n => ((c.pushByte 2).pushName p).pushNat n

private def Sha256Ctx.pushLevel (c : Sha256Ctx) : Level → Sha256Ctx
  | .zero => c.pushByte 0
  | .succ u => (c.pushByte 1).pushLevel u
  | .max u v => ((c.pushByte 2).pushLevel u).pushLevel v
  | .imax u v => ((c.pushByte 3).pushLevel u).pushLevel v
  | .param n => (c.pushByte 4).pushName n
  | .mvar m => (c.pushByte 5).pushName m.name

private def Sha256Ctx.pushList {α} (f : Sha256Ctx → α → Sha256Ctx) (c : Sha256Ctx)
    (xs : List α) : Sha256Ctx :=
  xs.foldl f (c.pushNat xs.length)

private def binderTag : BinderInfo → UInt8
  | .default => 0
  | .implicit => 1
  | .strictImplicit => 2
  | .instImplicit => 3

private partial def pushExprRec (e : Lean.Expr) (st : Sha256Ctx × Std.HashMap Lean.Expr Nat) :
    Sha256Ctx × Std.HashMap Lean.Expr Nat :=
  let e := e.consumeMData
  if let some idx := st.2[e]? then
    ((st.1.pushByte 0xFF).pushNat idx, st.2)
  else
    let st1 := match e with
      | .bvar i => ((st.1.pushByte 0).pushNat i, st.2)
      | .fvar f => ((st.1.pushByte 1).pushName f.name, st.2)
      | .mvar m => ((st.1.pushByte 2).pushName m.name, st.2)
      | .sort u => ((st.1.pushByte 3).pushLevel u, st.2)
      | .const n ls => (((st.1.pushByte 4).pushName n).pushList Sha256Ctx.pushLevel ls, st.2)
      | .app f a =>
        let s := pushExprRec f (st.1.pushByte 5, st.2)
        pushExprRec a s
      | .lam n t b bi =>
        let s := pushExprRec t ((st.1.pushByte 6).pushName n, st.2)
        let s := pushExprRec b s
        (s.1.pushByte (binderTag bi), s.2)
      | .forallE n t b bi =>
        let s := pushExprRec t ((st.1.pushByte 7).pushName n, st.2)
        let s := pushExprRec b s
        (s.1.pushByte (binderTag bi), s.2)
      | .letE n t v b nd =>
        let s := pushExprRec t ((st.1.pushByte 8).pushName n, st.2)
        let s := pushExprRec v s
        let s := pushExprRec b s
        (s.1.pushBool nd, s.2)
      | .lit (.natVal n) => (((st.1.pushByte 9).pushByte 0).pushNat n, st.2)
      | .lit (.strVal s) => (((st.1.pushByte 9).pushByte 1).pushStr s, st.2)
      | .mdata _ x => pushExprRec x st
      | .proj tn i x =>
        pushExprRec x (((st.1.pushByte 11).pushName tn).pushNat i, st.2)
    (st1.1, st1.2.insert e st1.2.size)

private def Sha256Ctx.pushExpr (c : Sha256Ctx) (e : Lean.Expr) : Sha256Ctx :=
  (pushExprRec e (c, {})).1

private def Sha256Ctx.pushHints (c : Sha256Ctx) : ReducibilityHints → Sha256Ctx
  | .opaque => c.pushByte 0
  | .abbrev => c.pushByte 1
  | .regular d => (c.pushByte 2).pushNat d.toNat

private def Sha256Ctx.pushSafety (c : Sha256Ctx) : DefinitionSafety → Sha256Ctx
  | .unsafe => c.pushByte 0
  | .safe => c.pushByte 1
  | .partial => c.pushByte 2

private def Sha256Ctx.pushQuotKind (c : Sha256Ctx) : QuotKind → Sha256Ctx
  | .type => c.pushByte 0
  | .ctor => c.pushByte 1
  | .lift => c.pushByte 2
  | .ind => c.pushByte 3

private def Sha256Ctx.finishHex (c : Sha256Ctx) : String := Id.run do
  let bitLen := c.totalBytes * 8
  let mut s := c.pushByte 0x80
  while s.buf.size != 56 do
    s := s.pushByte 0
  for i in [:8] do
    s := s.pushByte ((bitLen >>> ((7 - i) * 8).toUInt64).toUInt8)
  let hexDigits : Array Char :=
    #['0', '1', '2', '3', '4', '5', '6', '7', '8', '9', 'a', 'b', 'c', 'd', 'e', 'f']
  let mut out := ""
  for v in s.h do
    for k in [:8] do
      out := out.push hexDigits[((v >>> ((7 - k) * 4).toUInt32) &&& 0xF).toNat]!
  out

private def hashConstantSig (ci : ConstantInfo) : String :=
  let c := ((Sha256Ctx.init.pushName ci.name).pushList Sha256Ctx.pushName ci.levelParams)
    |>.pushExpr ci.type |>.pushBool ci.isUnsafe
  c.finishHex

private def hashConstantInfo (ci : ConstantInfo) : String :=
  let base (tag : UInt8) (cv : ConstantVal) : Sha256Ctx :=
    (((Sha256Ctx.init.pushByte tag).pushName cv.name).pushList Sha256Ctx.pushName cv.levelParams)
      |>.pushExpr cv.type
  let ctx : Sha256Ctx := match ci with
    | .defnInfo x =>
      ((((base 1 x.toConstantVal).pushExpr x.value).pushHints x.hints).pushSafety x.safety)
        |>.pushList Sha256Ctx.pushName x.all
    | .thmInfo x =>
      (base 2 x.toConstantVal).pushList Sha256Ctx.pushName x.all
    | .opaqueInfo x =>
      (((base 3 x.toConstantVal).pushExpr x.value).pushBool x.isUnsafe)
        |>.pushList Sha256Ctx.pushName x.all
    | .quotInfo x =>
      (base 4 x.toConstantVal).pushQuotKind x.kind
    | .inductInfo x =>
      (((((((base 5 x.toConstantVal).pushNat x.numParams).pushNat x.numIndices)
        |>.pushList Sha256Ctx.pushName x.all |>.pushList Sha256Ctx.pushName x.ctors)
        |>.pushNat x.numNested).pushBool x.isRec).pushBool x.isUnsafe).pushBool x.isNested
    | .ctorInfo x =>
      (((((base 6 x.toConstantVal).pushName x.induct).pushNat x.cidx).pushNat x.numParams)
        |>.pushNat x.numFields).pushBool x.isUnsafe
    | .recInfo x =>
      let c := (((((((base 7 x.toConstantVal).pushList Sha256Ctx.pushName x.all)
        |>.pushNat x.numParams).pushNat x.numIndices).pushNat x.numMotives).pushNat x.numMinors)
        |>.pushBool x.k).pushBool x.isUnsafe
      c.pushList (fun s r => ((s.pushName r.ctor).pushNat r.nfields).pushExpr r.rhs) x.rules
    | x =>
      (base 0 x.toConstantVal).pushBool x.isUnsafe
  ctx.finishHex

/-! ## 2. Compile-Time Baked Transitive-Closure Pin Table (Zero Runtime `LEAN_PATH` Trust) -/

private def corePinRoots : Array Name := #[
  `LeanQbe.T.Module, `LeanQbe.T.Fn,
  `ByteArray, `ByteArray.mk, `ByteArray.empty,
  `UInt64, `UInt64.ofNat, `UInt8, `UInt8.ofNat, `UInt8.instOfNat,
  `UInt8.ofBitVec, `BitVec.ofNat,
  `Nat, `Nat.zero, `OfNat.ofNat, `instOfNatNat,
  `Prod, `Prod.mk, `Array.mk, `List.nil, `List.cons,
  `Quot, `Quot.mk, `Quot.lift, `Quot.ind, `Quot.sound,
  `propext, `Classical.choice
]

private def qbe3PinRoots : Array Name := #[
  `LeanQbe.T.Func.wp,
  `LeanQbe.T.Native.SizedBytes, `LeanQbe.T.Native.SizedBytes.mk,
  `LeanQbe.T.Native.SizedBytes.toByteArray, `LeanQbe.T.Native.decodeByteArray,
  `LeanQbe.T.Native.evalQbe3Wp, `LeanQbe.T.Native.Qbe3WpSingleton,
  `LeanQbe.T.Native.Qbe3Wp, `LeanQbe.T.Native.zeroByteArray,
  `LeanQbe.T.Native.paddedByteArray
]

private def collectPinClosure (env : Environment) (roots : Array Name) : Std.HashSet Name :=
  Id.run do
    let ke := env.checked.get
    let mut vis : Std.HashSet Name := {}
    let mut stk := roots
    while !stk.isEmpty do
      let nm := stk.back!
      stk := stk.pop
      if vis.contains nm then continue
      vis := vis.insert nm
      if let some ci := ke.find? nm then
        stk := ci.type.foldConsts stk (fun d s => if vis.contains d then s else s.push d)
        if !(ci matches .thmInfo _) then
          if let some v := ci.value? true then
            stk := v.foldConsts stk (fun d s => if vis.contains d then s else s.push d)
        let extra : List Name := match ci with
          | .defnInfo v | .opaqueInfo v => v.all
          | .inductInfo v => v.all ++ v.ctors
          | .ctorInfo v => [v.induct]
          | .recInfo v => v.all ++ v.rules.map (·.ctor)
          | _ => []
        for d in extra do
          if !vis.contains d then stk := stk.push d
    vis

private def escPinStr (s : String) : String :=
  let hex : Array Char :=
    #['0', '1', '2', '3', '4', '5', '6', '7', '8', '9', 'a', 'b', 'c', 'd', 'e', 'f']
  s.foldl (init := "") fun acc ch =>
    if ch == '%' || ch == ',' || ch == '|' || ch == '\n' then
      let n := ch.toNat
      acc.push '%' |>.push hex[(n / 16) % 16]! |>.push hex[n % 16]!
    else acc.push ch

private def unescPinStr (s : String) : String := Id.run do
  let cs := s.toList.toArray
  let hexVal (c : Char) : Nat :=
    if '0' ≤ c && c ≤ '9' then c.toNat - '0'.toNat
    else if 'a' ≤ c && c ≤ 'f' then 10 + (c.toNat - 'a'.toNat)
    else 0
  let mut out := ""
  let mut i := 0
  while i < cs.size do
    if cs[i]! == '%' && i + 2 < cs.size then
      out := out.push (Char.ofNat (hexVal cs[i + 1]! * 16 + hexVal cs[i + 2]!))
      i := i + 3
    else
      out := out.push cs[i]!
      i := i + 1
  out

private def encodePinName : Name → String
  | .anonymous => ""
  | .str p s => encodePinName p ++ ",s" ++ escPinStr s
  | .num p n => encodePinName p ++ ",n" ++ toString n

private def decodePinName (s : String) : Name :=
  (s.splitOn ",").foldl (init := .anonymous) fun acc part =>
    if part.isEmpty then acc
    else
      let tag := part.front
      let rest := (part.drop 1).toString
      if tag == 's' then .str acc (unescPinStr rest)
      else if tag == 'n' then .num acc (rest.toNat?.getD 0)
      else acc

private def buildBakedPinTableStr : MetaM String := do
  let pubEnv := (← getEnv).setExporting false
  let pubKe := pubEnv.checked.get
  let corePub := collectPinClosure pubEnv corePinRoots
  let allPub := collectPinClosure pubEnv (corePinRoots ++ qbe3PinRoots)
  let imp : Import := {
    module := `LeanQbe.T.Native.Qbe3Wp
    importAll := true
    isExported := false
    isMeta := false
  }
  let privEnv ← importModules #[imp] {} (level := .private) (loadExts := false)
  let privKe := privEnv.checked.get
  let coreAll := collectPinClosure privEnv corePinRoots
  let fullAll := collectPinClosure privEnv (corePinRoots ++ qbe3PinRoots)
  let mkLine (tier : String) (pubReq : Bool) (nm : Name) : Except String String := do
    let some ci := privKe.find? nm
      | throw s!"bakedPinTable: missing '{nm}' in canonical private Qbe3Wp env"
    let some mIdx := privEnv.getModuleIdxFor? nm
      | throw s!"bakedPinTable: missing module index for '{nm}'"
    let some modNm := privEnv.header.moduleNames[mIdx.toNat]?
      | throw s!"bakedPinTable: invalid module index for '{nm}'"
    -- Compute `stubKind` strictly from the canonical exported `pubKe` view (NOT `privKe`!):
    -- every `@[expose] public def`, inductive, ctor, rec, quot, std3 axiom gets `"0"` and MUST
    -- match `fullHash` directly. `"1"` (unexposed `def`) and `"3"` (`opaque` stub) require
    -- `.olean.private` `fullHash` verification; only `"2"` (`.thm`) may match via `sigHash`.
    let stubKind := match pubKe.find? nm with
      | some pci =>
        if pci.isAxiom then
          match getOriginalConstKind? pubEnv nm with
          | some .defn => "1"
          | some .thm => "2"
          | some .opaque => "3"
          | _ => "0"
        else "0"
      | none => "0"
    let pr := if pubReq then "1" else "0"
    return s!"{tier}|{encodePinName nm}|{encodePinName modNm}|{pr}|{stubKind}|" ++
      s!"{hashConstantInfo ci}|{hashConstantSig ci}"
  let mut lines : Array String := #[]
  for nm in coreAll.toArray.qsort Name.lt do
    match mkLine "0" (corePub.contains nm) nm with
    | .ok ln => lines := lines.push ln
    | .error e => throwError "{e}"
  let extraArr := fullAll.toArray.filter (!coreAll.contains ·) |>.qsort Name.lt
  for nm in extraArr do
    match mkLine "1" (allPub.contains nm) nm with
    | .ok ln => lines := lines.push ln
    | .error e => throwError "{e}"
  return "\n".intercalate lines.toList

local elab "bakedPinTableStr!" : term => do
  let s ← buildBakedPinTableStr
  return mkStrLit s

private def bakedPinTableStr : String := bakedPinTableStr!

private structure BakedPinEntry where
  name : Name
  expMod : Name
  pubReq : Bool
  stubKind : UInt8
  fullHash : String
  sigHash : String

private structure BakedPinStore where
  corePins : Array BakedPinEntry
  qbe3ExtraPins : Array BakedPinEntry
  coreNames : Std.HashSet Name
  allNames : Std.HashSet Name
  deriving Inhabited

private initialize bakedPins : BakedPinStore ← do
  let mut corePins : Array BakedPinEntry := #[]
  let mut qbe3Pins : Array BakedPinEntry := #[]
  let mut coreNames : Std.HashSet Name := {}
  let mut allNames : Std.HashSet Name := {}
  for ln in bakedPinTableStr.splitOn "\n" do
    if ln.isEmpty then continue
    let parts := ln.splitOn "|"
    if parts.length != 7 then
      throw (IO.userError "phoas-jit: corrupt baked pin table line")
    let tier := parts[0]!
    let nm := decodePinName parts[1]!
    let expMod := decodePinName parts[2]!
    let pubReq := parts[3]! == "1"
    let stubKind : UInt8 := (parts[4]!.toNat?.getD 0).toUInt8
    let ent : BakedPinEntry := {
      name := nm, expMod := expMod, pubReq := pubReq, stubKind := stubKind,
      fullHash := parts[5]!, sigHash := parts[6]!
    }
    allNames := allNames.insert nm
    if tier == "0" then
      corePins := corePins.push ent
      coreNames := coreNames.insert nm
    else
      qbe3Pins := qbe3Pins.push ent
  if corePins.isEmpty || qbe3Pins.isEmpty then
    throw (IO.userError "phoas-jit: empty baked pin table")
  return { corePins, qbe3ExtraPins := qbe3Pins, coreNames, allNames }

/-! ## 3. Strict Environment Keys & Process-Local Caches (P1-1) -/

/-- Strict environment fingerprint keyed on C++'s monotonic `map₁` identity UID (`envUid != 0`),
`ImportStamp`, trust level, and per-module header counts so distinct envs never collide. -/
private abbrev StrictEnvKey :=
  UInt64 × ImportStamp × UInt32 × Array (Nat × Nat × Nat)

private def mkStrictEnvKey (envUid : UInt64) (pe : Environment) (st : ImportStamp) :
    Option StrictEnvKey :=
  if envUid == 0 then none
  else
    let md := pe.header.moduleData.map fun d => (d.constNames.size, d.imports.size, d.entries.size)
    some (envUid, st, pe.header.trustLevel, md)

private def map2ShadowsImported (pe : Environment) : Bool :=
  pe.checked.get.constants.map₂.foldl (init := false) fun bad nm _ =>
    bad || (pe.getModuleIdxFor? nm).isSome

/-- In-process cache of `<= std3`-verified `(StrictEnvKey, constName, type, val?)` entries. -/
private initialize std3VerifiedCache :
    Mutex (Std.HashMap (StrictEnvKey × Name × Lean.Expr × Option Lean.Expr) Unit) ←
  Mutex.new {}

/-- In-process cache of `EnvPinned`-verified `(StrictEnvKey, requireQbe3Pins)` entries. -/
private initialize envPinnedCache : Mutex (Std.HashMap (StrictEnvKey × Bool) Unit) ←
  Mutex.new {}

/-- In-process cache of `(peStrictKey, irEnvUid, importedRoot)` transitive parity verifications. -/
private initialize depParityCache : Mutex (Std.HashSet (StrictEnvKey × UInt64 × Name)) ←
  Mutex.new {}

/-- In-process cache of `isMeta := true` environments loaded for non-`meta` imported modules,
paired with a monotonic `irEnvUid` (`>= 2^60`). -/
private initialize irEnvCache :
    Mutex (Std.HashMap (List System.FilePath × Array Name) (Environment × UInt64)) ←
  Mutex.new {}

/-- In-process cache of on-demand cloned+compiled `(irEnvUid, modConst) → (env, evalName)`
for uncompiled `addCertDef` / `inline_mod!` / `materialize_flat_mod!` modules (keyed strictly by
monotonic `irEnvUid` AFTER P0-5 full-closure parity + `Std3Guard` pass). -/
private initialize compiledCertCache :
    Mutex (Std.HashMap (UInt64 × Name) (Environment × Name)) ←
  Mutex.new {}

private initialize nextIrEnvUid : Mutex UInt64 ← Mutex.new ((1 : UInt64) <<< 60)

/-- In-process cache of private `.olean.private` environments loaded to verify full SHA-256
hashes of unexposed `def` (`stubKind = 1`), `opaque` (`stubKind = 3`), and private helper pins. -/
private initialize pinPrivEnvCache :
    Mutex (Std.HashMap (List System.FilePath × Array Name) Environment) ←
  Mutex.new {}

/-- Maps each `ImportStamp` to the single `map₁` UID permitted to reuse `Std3GuardElab.impCache`,
blocking cross-environment `ImportStamp` collisions (P1-1) while keeping `irEnv` fast. -/
private initialize impCacheOwnerMap : Mutex (Std.HashMap ImportStamp UInt64) ← Mutex.new {}

private def ensureSearchPathInit : IO Unit := do
  if (← searchPathRef.get).isEmpty then
    initSearchPath (← findSysroot)

private def canUseImpCache (pe : Environment) (envUid : UInt64) : IO Bool := do
  if envUid == 0 then return false
  if map2ShadowsImported pe then return false
  let some st ← importStamp? pe | return false
  impCacheOwnerMap.atomically do
    match (← get)[st]? with
    | some owner => return owner == envUid
    | none =>
      modify (·.insert st envUid)
      return true

private def strictConstantInfoEq (a b : ConstantInfo) : Bool :=
  if a.isAxiom && b.isAxiom then
    a.name == b.name && a.levelParams == b.levelParams && a.type == b.type &&
      a.isUnsafe == b.isUnsafe
  else match a, b with
  | .defnInfo x, .defnInfo y =>
    x.name == y.name && x.levelParams == y.levelParams && x.type == y.type &&
      x.value == y.value && x.hints == y.hints && x.safety == y.safety && x.all == y.all
  | .thmInfo x, .thmInfo y =>
    x.name == y.name && x.levelParams == y.levelParams && x.type == y.type &&
      x.value == y.value && x.all == y.all
  | .opaqueInfo x, .opaqueInfo y =>
    x.name == y.name && x.levelParams == y.levelParams && x.type == y.type &&
      x.value == y.value && x.isUnsafe == y.isUnsafe && x.all == y.all
  | .quotInfo x, .quotInfo y =>
    x.name == y.name && x.levelParams == y.levelParams && x.type == y.type &&
      x.kind == y.kind
  | .inductInfo x, .inductInfo y =>
    x.name == y.name && x.levelParams == y.levelParams && x.type == y.type &&
      x.numParams == y.numParams && x.numIndices == y.numIndices && x.all == y.all &&
      x.ctors == y.ctors && x.numNested == y.numNested && x.isRec == y.isRec &&
      x.isUnsafe == y.isUnsafe && x.isNested == y.isNested
  | .ctorInfo x, .ctorInfo y =>
    x.name == y.name && x.levelParams == y.levelParams && x.type == y.type &&
      x.induct == y.induct && x.cidx == y.cidx && x.numParams == y.numParams &&
      x.numFields == y.numFields && x.isUnsafe == y.isUnsafe
  | .recInfo x, .recInfo y =>
    x.name == y.name && x.levelParams == y.levelParams && x.type == y.type &&
      x.all == y.all && x.numParams == y.numParams && x.numIndices == y.numIndices &&
      x.numMotives == y.numMotives && x.numMinors == y.numMinors &&
      x.k == y.k && x.isUnsafe == y.isUnsafe && x.rules.length == y.rules.length &&
      (x.rules.zip y.rules).all fun (r1, r2) =>
        r1.ctor == r2.ctor && r1.nfields == r2.nfields && r1.rhs == r2.rhs
  | _, _ => false

private def runCheckDeclStd3 (env : Environment) (decl : Name) (envUid : UInt64) :
    IO (Except String Unit) := do
  let useCache ← canUseImpCache env envUid
  let ctx : Core.Context := {
    fileName := "<phoas-jit-std3>"
    fileMap := default
    options := {}
    maxHeartbeats := 0
  }
  let state : Core.State := { env := env }
  try
    let act : CoreM Unit :=
      if useCache then Std3Guard.checkDeclStd3 decl {}
      else do
        let rep ← Std3Guard.auditDeclStd3 decl {}
        let lbl := s!"declaration `{decl}`"
        unless rep.isOk do throwError "{rep.formatErrors lbl}"
    let _ ← act.toIO ctx state
    return .ok ()
  catch e =>
    return .error s!"phoas-jit: std3 guard rejected '{decl}': {e}"

/-! ## 4. P0-2 Verification (`Quot.init` + Compile-Time Baked SHA-256 Transitive Pins) -/

private def verifyQuotInit (pe : Environment) : Except String Unit := do
  let ke := pe.checked.get
  if !ke.quotInit then
    throw "phoas-jit: environment does not have Quot initialized (quotInit = false)"
  let expected : Array (Name × QuotKind) := #[
    (`Quot, .type), (`Quot.mk, .ctor), (`Quot.lift, .lift), (`Quot.ind, .ind)
  ]
  for (nm, kind) in expected do
    if (ke.constants.map₂.find? nm).isSome then
      throw s!"phoas-jit: local shadow of canonical Quot constant '{nm}'"
    match ke.find? nm with
    | some (.quotInfo qv) =>
      if qv.kind != kind then
        throw s!"phoas-jit: Quot constant '{nm}' has unexpected kind"
    | _ =>
      throw s!"phoas-jit: canonical Quot constant '{nm}' missing or not quotInfo"

private def getOrLoadPinPrivEnv (modNames : Array Name) : IO (Except String Environment) := do
  ensureSearchPathInit
  let sp ← searchPathRef.get
  let key := (sp, modNames)
  if let some cached ← pinPrivEnvCache.atomically (return (← get)[key]?) then
    return .ok cached
  try
    let imps : Array Import := modNames.map fun m => {
      module := m
      importAll := true
      isExported := false
      isMeta := false
    }
    let privEnv ← importModules imps {} (level := .private) (loadExts := false)
    pinPrivEnvCache.atomically <| modify (·.insert key privEnv)
    return .ok privEnv
  catch e =>
    return .error s!"phoas-jit: failed to load .olean.private for pinned modules {modNames}: {e}"

private def checkBakedPinArray (pe : Environment) (pins : Array BakedPinEntry) :
    IO (Except String Unit) := do
  let ke := pe.checked.get
  let mut needPriv : Array BakedPinEntry := #[]
  for p in pins do
    if (ke.constants.map₂.find? p.name).isSome then
      return .error s!"phoas-jit: pinned constant '{p.name}' is locally shadowed"
    match ke.find? p.name with
    | none =>
      if p.pubReq then
        return .error s!"phoas-jit: pinned constant '{p.name}' missing in env"
      if (pe.getModuleIdx? p.expMod).isSome then
        needPriv := needPriv.push p
    | some gotCi =>
      let mod? := (pe.getModuleIdxFor? p.name).bind fun idx => pe.header.moduleNames[idx.toNat]?
      if mod? != some p.expMod then
        return .error s!"phoas-jit: pinned '{p.name}' origin mismatch (got {mod?}, want {p.expMod})"
      if hashConstantInfo gotCi != p.fullHash then
        if gotCi.isAxiom && p.stubKind == 2 && getOriginalConstKind? pe p.name == some .thm &&
            hashConstantSig gotCi == p.sigHash then
          pure ()
        else if gotCi.isAxiom && hashConstantSig gotCi == p.sigHash &&
            ((p.stubKind == 1 && getOriginalConstKind? pe p.name == some .defn) ||
             (p.stubKind == 3 && getOriginalConstKind? pe p.name == some .opaque)) then
          needPriv := needPriv.push p
        else
          return .error
            s!"phoas-jit: pinned constant '{p.name}' diverges from compile-time SHA-256 pin"
  if needPriv.isEmpty then
    return .ok ()
  let mut modSet : Std.HashSet Name := {}
  for p in needPriv do modSet := modSet.insert p.expMod
  let mods := modSet.toArray.qsort Name.lt
  let privEnv ← match ← getOrLoadPinPrivEnv mods with
    | .ok e => pure e
    | .error e => return .error e
  let privKe := privEnv.checked.get
  for p in needPriv do
    let some privCi := privKe.find? p.name
      | return .error s!"phoas-jit: pinned stub '{p.name}' missing in .olean.private"
    let pMod? := (privEnv.getModuleIdxFor? p.name).bind fun idx =>
      privEnv.header.moduleNames[idx.toNat]?
    if pMod? != some p.expMod then
      return .error
        s!"phoas-jit: private pin '{p.name}' origin mismatch (got {pMod?}, want {p.expMod})"
    if hashConstantInfo privCi != p.fullHash then
      return .error s!"phoas-jit: private pin '{p.name}' diverges from compile-time SHA-256 pin"
  return .ok ()

/-- P0-2: Verify `quotInit == true`, zero local `map₂` shadows of ANY pinned constant, and exact
module-origin + compile-time-baked SHA-256 structural match across the full transitive closure of
core (and, when `requireQbe3Pins`, `Qbe3Wp`) constants. Zero runtime `LEAN_PATH` trust! -/
private def verifyEnvPinned (pe : Environment) (requireQbe3Pins : Bool)
    (strictKey? : Option StrictEnvKey) (envUid : UInt64) : IO (Except String Unit) := do
  if let .error e := verifyQuotInit pe then
    return .error e
  let ke := pe.checked.get
  let pinNames := if requireQbe3Pins then bakedPins.allNames else bakedPins.coreNames
  let shadowed := ke.constants.map₂.foldl (init := false) fun bad nm _ =>
    bad || pinNames.contains nm
  if shadowed then
    return .error "phoas-jit: local map₂ shadows a canonical pinned constant"
  if let some sk := strictKey? then
    if ← envPinnedCache.atomically (return (← get).contains (sk, requireQbe3Pins)) then
      return .ok ()
  if let .error e ← checkBakedPinArray pe bakedPins.corePins then
    return .error e
  if requireQbe3Pins then
    if let .error e ← checkBakedPinArray pe bakedPins.qbe3ExtraPins then
      return .error e
    if let .error e ← runCheckDeclStd3 pe `LeanQbe.T.Native.evalQbe3Wp envUid then
      return .error s!"phoas-jit: pinned evalQbe3Wp failed std3 guard: {e}"
  if let some sk := strictKey? then
    envPinnedCache.atomically <| modify (·.insert (sk, requireQbe3Pins) ())
    if let some st2 ← importStamp? pe then
      if let some sk2 := mkStrictEnvKey envUid pe st2 then
        envPinnedCache.atomically <| modify (·.insert (sk2, requireQbe3Pins) ())
  return .ok ()

/-! ## 5. P0-5 Full-Closure `isMeta := true` IR Audit & Local `qbe3WrapMod` Replay -/

private def getOrLoadIrEnvMany (modNames : Array Name) :
    IO (Except String (Environment × UInt64)) := do
  ensureSearchPathInit
  let sp ← searchPathRef.get
  let key := (sp, modNames)
  if let some cached ← irEnvCache.atomically (return (← get)[key]?) then
    return .ok cached
  try
    let imps : Array Import := modNames.map fun m => {
      module := m
      importAll := true
      isExported := false
      isMeta := true
    }
    let irEnv ← importModules imps {} (level := .private) (loadExts := false)
    let uid ← nextIrEnvUid.atomically do
      let u ← get
      set (u + 1)
      return u
    irEnvCache.atomically <| modify (·.insert key (irEnv, uid))
    return .ok (irEnv, uid)
  catch e =>
    return .error s!"phoas-jit: failed to load IR for modules {modNames}: {e}"

private def getOrLoadIrEnv (modName : Name) : IO (Except String (Environment × UInt64)) :=
  getOrLoadIrEnvMany #[modName]

private def constantInfoMatchesStub (pe : Environment) (peCi irCi : ConstantInfo) : Bool :=
  if strictConstantInfoEq peCi irCi then true
  else if peCi.isAxiom then
    match getOriginalConstKind? pe peCi.name with
    | some .thm =>
      peCi.name == irCi.name && peCi.levelParams == irCi.levelParams &&
        peCi.type == irCi.type && (irCi matches .thmInfo _)
    | some .defn =>
      peCi.name == irCi.name && peCi.levelParams == irCi.levelParams &&
        peCi.type == irCi.type && (irCi matches .defnInfo _)
    | _ => false
  else false

/-- P0-5: Verify structural `ConstantInfo` parity between `pe` and reloaded `irEnv` across the
entire transitive constant closure of `root` (blocking poisoned on-disk transitive deps). -/
private def verifyTransitiveClosureMatches (pe irEnv : Environment) (root : Name) :
    Except String Unit := Id.run do
  let peKe := pe.checked.get
  let irKe := irEnv.checked.get
  let mut vis : Std.HashSet Name := {}
  let mut stk : Array Name := #[root]
  let pushConst (s : Array Name) (v : Std.HashSet Name) (d : Name) : Array Name :=
    if v.contains d then s else s.push d
  while !stk.isEmpty do
    let nm := stk.back!
    stk := stk.pop
    if vis.contains nm then continue
    if vis.size > 4000000 then
      return .error "phoas-jit: irEnv closure exceeded 4M constants"
    vis := vis.insert nm
    let some irCi := irKe.find? nm
      | return .error s!"phoas-jit: constant '{nm}' missing in reloaded IR env"
    if (peKe.constants.map₂.find? nm).isSome then
      return .error s!"phoas-jit: imported closure constant '{nm}' shadowed in local map₂"
    match peKe.find? nm with
    | some peCi =>
      if !constantInfoMatchesStub pe peCi irCi then
        return .error s!"phoas-jit: reloaded IR constant '{nm}' diverges from caller env"
    | none =>
      if (irEnv.getModuleIdxFor? nm).isNone then
        return .error s!"phoas-jit: constant '{nm}' not imported in reloaded IR env"
    stk := irCi.type.foldConsts stk (fun d s => pushConst s vis d)
    if let some val := irCi.value? true then
      stk := val.foldConsts stk (fun d s => pushConst s vis d)
    let extra : List Name := match irCi with
      | .defnInfo v | .thmInfo v | .opaqueInfo v => v.all
      | .inductInfo v => v.all ++ v.ctors
      | .ctorInfo v => [v.induct]
      | .recInfo v => v.all ++ v.rules.map (·.ctor)
      | _ => []
    for d in extra do
      stk := pushConst stk vis d
  return .ok ()

private def verifyImportedDepInIrEnv (pe irEnv : Environment) (peStrictKey? : Option StrictEnvKey)
    (irUid : UInt64) (irStrictKey? : Option StrictEnvKey) (dep : Name) :
    IO (Except String Unit) := do
  let parityCached ← match peStrictKey? with
    | some psk => depParityCache.atomically (return (← get).contains (psk, irUid, dep))
    | none => pure false
  if !parityCached then
    if let .error e := verifyTransitiveClosureMatches pe irEnv dep then
      return .error e
    if let some psk := peStrictKey? then
      depParityCache.atomically <| modify (·.insert (psk, irUid, dep))
  let irCi? := irEnv.checked.get.find? dep
  let irCacheKey? := match irStrictKey?, irCi? with
    | some isk, some ici => some (isk, dep, ici.type, ici.value? true)
    | _, _ => none
  let std3Cached ← match irCacheKey? with
    | some ck => std3VerifiedCache.atomically (return (← get).contains ck)
    | none => pure false
  if !std3Cached then
    if let .error e ← runCheckDeclStd3 irEnv dep irUid then
      return .error e
    if let some ck := irCacheKey? then
      std3VerifiedCache.atomically <| modify (·.insert ck ())
  return .ok ()

private structure LocalClosurePlan where
  localGroups : Array (Array Name)
  uncompiledLocalSccs : Array (Array Name)
  importedRoots : Array Name

private partial def irBodyCalls : IR.FnBody → Array Name → Array Name
  | .vdecl _ _ e k, a =>
    let a := match e with
      | .fap f _ | .pap f _ => a.push f
      | _ => a
    irBodyCalls k a
  | .jdecl _ _ v k, a => irBodyCalls k (irBodyCalls v a)
  | .set _ _ _ k, a | .uset _ _ _ k, a | .sset _ _ _ _ _ k, a
  | .setTag _ _ k, a | .inc _ _ _ _ k, a | .dec _ _ _ _ k, a | .del _ k, a => irBodyCalls k a
  | .case _ _ _ alts, a => alts.foldl (fun s alt => irBodyCalls alt.body s) a
  | .ret _, a | .jmp _ _, a | .unreachable, a => a

private def isOpaqueIrStub : IR.Decl → Bool
  | .extern _ _ _ extData => extData.entries.any (· == .opaque)
  | _ => false

private def hasValidIr (env : Environment) (nm : Name) : Bool :=
  match IR.findEnvDecl env nm with
  | some d => !isOpaqueIrStub d
  | none => isExtern env nm

private partial def findOwningConst (ke : Kernel.Environment) (nm : Name) : Option Name :=
  if (ke.find? nm).isSome then some nm
  else match nm with
    | .str p _ | .num p _ => findOwningConst ke p
    | .anonymous => none

private def irReachableToMissing (env : Environment) (root : Name) (missing : Array Name) :
    Std.HashSet Name := Id.run do
  if missing.isEmpty then return {}
  let ke := env.checked.get
  let mut revEdges : Std.HashMap Name (Array Name) := {}
  let mut vis : Std.HashSet Name := {}
  let mut stk : Array Name := #[root]
  while !stk.isEmpty do
    let nm := stk.back!
    stk := stk.pop
    if vis.contains nm then continue
    vis := vis.insert nm
    if let some d := IR.findEnvDecl env nm then
      if !isOpaqueIrStub d then
        match d with
        | .fdecl _ _ _ body _ =>
          for c in irBodyCalls body #[] do
            revEdges := revEdges.insert c ((revEdges[c]?.getD #[]).push nm)
            if !vis.contains c then stk := stk.push c
        | .extern .. => pure ()
  let mut reach : Std.HashSet Name := {}
  let mut q : Array Name := missing
  while !q.isEmpty do
    let nm := q.back!
    q := q.pop
    if reach.contains nm then continue
    reach := reach.insert nm
    if let some owner := findOwningConst ke nm then
      reach := reach.insert owner
    for parent in revEdges[nm]?.getD #[] do
      if !reach.contains parent then q := q.push parent
  reach

private def collectUncompiledDefnSccs (pe : Environment) (root : Name)
    (forceClone : Std.HashSet Name := {}) : Array (Array Name) := Id.run do
  let ke := pe.checked.get
  let needsCompile (c : Name) : Bool := !hasValidIr pe c || forceClone.contains c
  let mut visited : Std.HashSet Name := {}
  let mut order : Array (Array Name) := #[]
  let mut stk : Array (Name × Bool) := #[(root, false)]
  while !stk.isEmpty do
    let (nm, done) := stk.back!
    stk := stk.pop
    if done then
      if let some (.defnInfo dv) := ke.find? nm then
        let scc := dv.all.toArray
        if scc.any needsCompile then
          order := order.push scc
      continue
    if visited.contains nm then continue
    if !needsCompile nm then continue
    visited := visited.insert nm
    if let some (.defnInfo dv) := ke.find? nm then
      for c in dv.all do
        visited := visited.insert c
      stk := stk.push (nm, true)
      for c in dv.all do
        if let some ci := ke.find? c then
          if let some v := ci.value? true then
            for dep in v.getUsedConstants do
              if !visited.contains dep && needsCompile dep then
                stk := stk.push (dep, false)
  order

private partial def freshCloneNameAux (env : Environment) (base : Name) (idx : Nat) : Name :=
  let cand := if idx == 0 then base else Name.num base idx
  if !env.contains cand && (IR.findEnvDecl env cand).isNone then cand
  else freshCloneNameAux env base (idx + 1)

private def freshCloneName (env : Environment) (c : Name) : Name :=
  freshCloneNameAux env (`_phoas_jit_local ++ c) 0

private def replaceConsts (map : Std.HashMap Name Name) (e : Lean.Expr) : Lean.Expr :=
  if map.isEmpty then e
  else
    e.replace fun sub =>
      match sub with
      | .const n us => (map[n]?).map (fun n' => .const n' us)
      | _ => none

private def exprUsesAnyKey (map : Std.HashMap Name Name) (e : Lean.Expr) : Bool :=
  if map.isEmpty then false
  else e.getUsedConstants.any (map.contains ·)

/-- `[J1]`-clean on-demand clone-to-local compiler for uncompiled `addCertDef` / `inline_mod!` /
`materialize_flat_mod!` definitions: clones safe `defnInfo`s onto a fresh local name via kernel
`Lean.addDecl` + `Lean.compileDecls` (0 `unsafe`, 0 `IR.declMapExt` mutation). -/
private def compileUncompiledSccs (pe : Environment) (modConst : Name)
    (forceClone : Std.HashSet Name := {}) : IO (Except String (Environment × Name)) := do
  let sccs := collectUncompiledDefnSccs pe modConst forceClone
  if sccs.isEmpty then
    if hasValidIr pe modConst then
      return .ok (pe, modConst)
    return .error s!"phoas-jit: no compilable defnInfo found for '{modConst}'"
  let opts := Elab.async.set (Lean.Compiler.compiler.postponeCompile.set {} false) false
  let ctx : Core.Context := {
    fileName := "<phoas-jit-compile>"
    fileMap := default
    options := opts
    maxHeartbeats := 0
  }
  let state : Core.State := { env := pe }
  try
    let (evalName, st') ← (show CoreM Name from do
      let ke := pe.checked.get
      let mut renameMap : Std.HashMap Name Name := {}
      for scc in sccs do
        let mut needClone := false
        for c in scc do
          if (pe.getModuleIdxFor? c).isSome || forceClone.contains c then
            needClone := true
          else if let some (.defnInfo dv) := ke.find? c then
            if exprUsesAnyKey renameMap dv.type || exprUsesAnyKey renameMap dv.value then
              needClone := true
        let mut toCompile : Array Name := #[]
        let mut declsToAdd : Array DefinitionVal := #[]
        if needClone then
          let curEnv ← getEnv
          for c in scc do
            if let some (.defnInfo dv) := ke.find? c then
              if dv.safety == .safe then
                let c' := freshCloneName curEnv c
                renameMap := renameMap.insert c c'
                declsToAdd := declsToAdd.push dv
                toCompile := toCompile.push c'
        else
          for c in scc do
            toCompile := toCompile.push c
        if !declsToAdd.isEmpty then
          let mapped := declsToAdd.map fun dv => {
            dv with
            name := renameMap[dv.name]?.getD dv.name
            type := replaceConsts renameMap dv.type
            value := replaceConsts renameMap dv.value
            all := dv.all.map fun a => renameMap[a]?.getD a
          }
          try
            match mapped.toList with
            | [d] => Lean.addDecl (.defnDecl d)
            | ds => Lean.addDecl (.mutualDefnDecl ds)
            Lean.compileDecls toCompile (logErrors := false)
            let afterEnv ← getEnv
            if !toCompile.any (hasValidIr afterEnv ·) then
              for dv in declsToAdd do
                renameMap := renameMap.erase dv.name
          catch _ =>
            for dv in declsToAdd do
              renameMap := renameMap.erase dv.name
        else if !toCompile.isEmpty then
          Lean.compileDecls toCompile (logErrors := false)
      return renameMap[modConst]?.getD modConst).toIO ctx state
    if hasValidIr st'.env evalName then
      return .ok (st'.env, evalName)
    return .error s!"phoas-jit: on-demand compileDecls produced no IR for '{modConst}'"
  catch e =>
    return .error s!"phoas-jit: on-demand IR compile failed for '{modConst}': {e}"

private partial def findOwningImportedConst (pe : Environment) (nm : Name) : Option Name :=
  if (pe.getModuleIdxFor? nm).isSome then some nm
  else match nm with
    | .str p _ | .num p _ => findOwningImportedConst pe p
    | .anonymous => none

/-- Walk the compiled `IR.FnBody` call graph from `root` in `env`, returning:
1. All reachable local `IR.Decl`s (for audited transfer into `irBaseEnv`).
2. All missing/opaque-stub imported IR callees (empty iff `env` already has complete IR). -/
private def scanIrClosure (env : Environment) (root : Name) :
    Array IR.Decl × Array Name := Id.run do
  let mut vis : Std.HashSet Name := {}
  let mut stk : Array Name := #[root]
  let mut localDecls : Array IR.Decl := #[]
  let mut missing : Array Name := #[]
  let mut missSeen : Std.HashSet Name := {}
  while !stk.isEmpty do
    let nm := stk.back!
    stk := stk.pop
    if vis.contains nm then continue
    vis := vis.insert nm
    match IR.findEnvDecl env nm with
    | some d =>
      if isOpaqueIrStub d then
        if !missSeen.contains nm then
          missSeen := missSeen.insert nm
          missing := missing.push nm
      else
        if (env.getModuleIdxFor? nm).isNone then
          localDecls := localDecls.push d
        match d with
        | .fdecl _ _ _ body _ =>
          for c in irBodyCalls body #[] do
            if !vis.contains c then stk := stk.push c
        | .extern .. => pure ()
    | none =>
      if !(isExtern env nm) then
        if !missSeen.contains nm then
          missSeen := missSeen.insert nm
          missing := missing.push nm
  (localDecls, missing)

private def analyzeLocalClosure (pe : Environment) (root : Name) : LocalClosurePlan := Id.run do
  let ke := pe.checked.get
  let mut visited : Std.HashSet Name := {}
  let mut impSeen : Std.HashSet Name := {}
  let mut impRoots : Array Name := #[]
  let mut localGroups : Array (Array Name) := #[]
  let mut uncompSccs : Array (Array Name) := #[]
  let mut stk : Array (Name × Bool) := #[(root, false)]
  while !stk.isEmpty do
    let (nm, done) := stk.back!
    stk := stk.pop
    if done then
      match ke.find? nm with
      | some (.defnInfo dv) =>
        let scc := dv.all.toArray
        localGroups := localGroups.push scc
        if !scc.any (fun c => match IR.findEnvDecl pe c with
            | some d => !isOpaqueIrStub d
            | none => false) then
          uncompSccs := uncompSccs.push scc
      | some (.thmInfo tv) =>
        localGroups := localGroups.push tv.all.toArray
      | _ => pure ()
      continue
    if visited.contains nm then continue
    if (pe.getModuleIdxFor? nm).isSome then
      if !impSeen.contains nm then
        impSeen := impSeen.insert nm
        impRoots := impRoots.push nm
      continue
    visited := visited.insert nm
    match ke.find? nm with
    | some (.defnInfo dv) =>
      for c in dv.all do visited := visited.insert c
      stk := stk.push (nm, true)
      for c in dv.all do
        if let some ci := ke.find? c then
          for dep in ci.type.getUsedConstants do
            if !visited.contains dep then stk := stk.push (dep, false)
          if let some v := ci.value? true then
            for dep in v.getUsedConstants do
              if !visited.contains dep then stk := stk.push (dep, false)
    | some (.thmInfo tv) =>
      for c in tv.all do visited := visited.insert c
      stk := stk.push (nm, true)
      for c in tv.all do
        if let some ci := ke.find? c then
          for dep in ci.type.getUsedConstants do
            if !visited.contains dep then stk := stk.push (dep, false)
          if let some v := ci.value? true then
            for dep in v.getUsedConstants do
              if !visited.contains dep then stk := stk.push (dep, false)
    | _ => pure ()
  { localGroups, uncompiledLocalSccs := uncompSccs, importedRoots := impRoots }

private def replayLocalGroupToEnv (ke : Kernel.Environment) (grp : Array Name) : CoreM Unit := do
  if grp.isEmpty then return
  match ke.find? grp[0]! with
  | some (.defnInfo dv) =>
    if grp.size == 1 then
      Lean.addDecl (.defnDecl dv)
    else
      let mut dvs : List DefinitionVal := []
      for c in grp do
        if let some (.defnInfo d) := ke.find? c then
          dvs := dvs ++ [d]
      Lean.addDecl (.mutualDefnDecl dvs)
  | some (.thmInfo tv) =>
    Lean.addDecl (.thmDecl tv)
  | _ =>
    throwError "phoas-jit: unsupported local declaration kind in replay: {grp[0]!}"

private def compileLocalSccs (pe : Environment) (modConst : Name)
    (peStrictKey? : Option StrictEnvKey) : IO (Except String (Environment × Name)) := do
  let plan := analyzeLocalClosure pe modConst
  let opts := Elab.async.set (Lean.Compiler.compiler.postponeCompile.set {} false) false
  let peCompiled ←
    if plan.uncompiledLocalSccs.isEmpty then
      pure pe
    else
      let ctx : Core.Context := {
        fileName := "<phoas-jit-compile>"
        fileMap := default
        options := opts
        maxHeartbeats := 0
      }
      let state : Core.State := { env := pe }
      try
        let (_, st') ← (do
          for scc in plan.uncompiledLocalSccs do
            Lean.compileDecls scc (logErrors := false)).toIO ctx state
        pure st'.env
      catch e =>
        return .error s!"phoas-jit: local IR compile failed for '{modConst}': {e}"
  let (_, missingIr) := scanIrClosure peCompiled modConst
  if missingIr.isEmpty then
    return .ok (peCompiled, modConst)
  let mut impMods : Array Name := #[]
  let mut depsToVerify : Array Name := #[]
  let mut depSeen : Std.HashSet Name := {}
  for dep in plan.importedRoots do
    if !depSeen.contains dep then
      depSeen := depSeen.insert dep
      depsToVerify := depsToVerify.push dep
  for m in missingIr do
    if let some owner := findOwningImportedConst pe m then
      if !depSeen.contains owner then
        depSeen := depSeen.insert owner
        depsToVerify := depsToVerify.push owner
      if let some mIdx := pe.getModuleIdxFor? owner then
        if let some mNm := pe.header.moduleNames[mIdx.toNat]? then
          if !impMods.contains mNm then
            impMods := impMods.push mNm
  for dep in plan.importedRoots do
    if let some mIdx := pe.getModuleIdxFor? dep then
      if let some mNm := pe.header.moduleNames[mIdx.toNat]? then
        if !impMods.contains mNm then
          impMods := impMods.push mNm
  if impMods.isEmpty then
    return .error s!"phoas-jit: missing imported IR modules for local '{modConst}'"
  let (irBaseEnv, irUid) ← match ← getOrLoadIrEnvMany impMods with
    | .ok p => pure p
    | .error e => return .error e
  let irStrictKey? := (← importStamp? irBaseEnv).bind (mkStrictEnvKey irUid irBaseEnv)
  for dep in depsToVerify do
    if let .error e ← verifyImportedDepInIrEnv pe irBaseEnv peStrictKey? irUid irStrictKey? dep then
      return .error e
  let ctx : Core.Context := {
    fileName := "<phoas-jit-local-ir>"
    fileMap := default
    options := opts
    maxHeartbeats := 0
  }
  let state : Core.State := { env := irBaseEnv }
  try
    let (_, st') ← (do
      let ke := pe.checked.get
      for grp in plan.localGroups do
        replayLocalGroupToEnv ke grp
        if !grp.isEmpty then
          if let some (.defnInfo _) := ke.find? grp[0]! then
            Lean.compileDecls grp (logErrors := false)).toIO ctx state
    let (_, stillMissing) := scanIrClosure st'.env modConst
    if stillMissing.isEmpty then
      return .ok (st'.env, modConst)
    let forceClone := irReachableToMissing st'.env modConst stillMissing
    compileUncompiledSccs st'.env modConst forceClone
  catch e =>
    return .error s!"phoas-jit: local IR replay failed for '{modConst}': {e}"

/-! ## 6. P0-1 `hwp` Proof Gate & Top-Level `gateAndPrepareIrEnv` -/

/-- P0-1: Gate `hwpExpr : expTyExpr` on `<= std3` + `0` `sorryAx` + `0` custom axioms + `0` user
`@[extern]`/`@[implemented_by]`/`@[csimp]`/`unsafe`/`partial`/`opaque` via `Std3GuardElab`. -/
def gateProofExprStd3 (env : Environment) (hwpExpr expTyExpr : Lean.Expr)
    (envUid : UInt64 := 0) : IO (Except String Unit) := do
  let pe := env.setExporting false
  ensureSearchPathInit
  let useCache ← canUseImpCache pe envUid
  let ctx : Core.Context := {
    fileName := "<phoas-jit-hwp>"
    fileMap := default
    options := {}
    maxHeartbeats := 0
  }
  let state : Core.State := { env := pe }
  try
    let act : Meta.MetaM Unit :=
      if useCache then do
        let _ ← Std3Guard.ensureStd3ClosedOfTypeIn default hwpExpr expTyExpr {}
      else
        Std3Guard.ensureStd3ClosedOfType hwpExpr expTyExpr {}
    let _ ← (act.run' {} {}).toIO ctx state
    return .ok ()
  catch e =>
    return .error s!"phoas-jit: hwp std3 proof gate rejected: {e}"

/-- Full gate:
1. Checks `trustLevel ∈ {0, 1024, 1025}`.
2. Runs P0-2 `verifyEnvPinned` (`quotInit`, zero `map₂` shadows, exact compile-time-baked SHA-256
   transitive closure parity).
3. If `hwpCheck? = some (hwp, expTy)`, runs P0-1 `gateProofExprStd3` on `hwp : expTy`.
4. Verifies `modConst` is monomorphic and kernel-defeq to pinned `LeanQbe.T.Module`.
5. Gates `modConst` via `Std3Guard` (with P1-1 strict cache key).
6. Prepares an `Environment` with compiled IR for `modConst`; when reloading `irEnv`
   (`isMeta := true`), enforces P0-5 full transitive closure parity AND runs `Std3Guard`
   directly on `irEnv` (caching per-imported-dep checks for local `qbe3WrapMod` wrappers). -/
def gateAndPrepareIrEnv (env : Environment) (modConst : Name)
    (requireQbe3Pins : Bool := false)
    (hwpCheck? : Option (Lean.Expr × Lean.Expr) := none)
    (envUid : UInt64 := 0) :
    IO (Except String (Environment × Name × Nat)) := do
  let pe := env.setExporting false
  let tl := pe.header.trustLevel
  if tl != 0 && tl != 1024 && tl != 1025 then
    return .error s!"phoas-jit: unexpected environment trustLevel ({tl})"
  ensureSearchPathInit
  let stamp? ← importStamp? pe
  let noMap2Shadow := !map2ShadowsImported pe
  let strictKey? := if noMap2Shadow then stamp?.bind (mkStrictEnvKey envUid pe) else none
  if let .error e ← verifyEnvPinned pe requireQbe3Pins strictKey? envUid then
    return .error e
  if let some (hwpExpr, expTyExpr) := hwpCheck? then
    if let .error e ← gateProofExprStd3 pe hwpExpr expTyExpr envUid then
      return .error e
  let ke := pe.checked.get
  let some ci := ke.find? modConst
    | return .error s!"phoas-jit: unknown module constant '{modConst}'"
  if !ci.levelParams.isEmpty then
    return .error s!"phoas-jit: module constant '{modConst}' must be monomorphic"
  match Kernel.isDefEq pe {} ci.type (mkConst `LeanQbe.T.Module) with
  | .ok true => pure ()
  | .ok false =>
    return .error s!"phoas-jit: constant '{modConst}' does not have type LeanQbe.T.Module"
  | .error ex =>
    let msg ← (ex.toMessageData {}).toString
    return .error s!"phoas-jit: type check error for '{modConst}': {msg}"
  -- Refresh `stamp?` after `verifyEnvPinned`/`gateProofExprStd3` (which may load `.olean.private`
  -- into `Std3GuardElab.privCache` and bump `privGen`).
  let stamp2? ← importStamp? pe
  let strictKey2? := if noMap2Shadow then stamp2?.bind (mkStrictEnvKey envUid pe) else none
  let isImported := (pe.getModuleIdxFor? modConst).isSome &&
    (ke.constants.map₂.find? modConst).isNone
  let modCacheKey? := if isImported then
      strictKey2?.map fun sk => (sk, modConst, ci.type, ci.value? true)
    else none
  let mut alreadyGated := false
  if let some ck := modCacheKey? then
    alreadyGated ← std3VerifiedCache.atomically (return (← get).contains ck)
  let mut gateFlags : Nat := 0
  if !alreadyGated then
    if let .error e ← runCheckDeclStd3 pe modConst envUid then
      return .error e
    if isImported && noMap2Shadow then
      if let some st3 ← importStamp? pe then
        if let some sk3 := mkStrictEnvKey envUid pe st3 then
          std3VerifiedCache.atomically <|
            modify (·.insert (sk3, modConst, ci.type, ci.value? true) ())
          gateFlags := 2
  else
    gateFlags := 2
  let finalStrictKey? ←
    if noMap2Shadow then pure ((← importStamp? pe).bind (mkStrictEnvKey envUid pe))
    else pure none
  if let some mIdx := pe.getModuleIdxFor? modConst then
    let (_, missingIr) := scanIrClosure pe modConst
    if missingIr.isEmpty then
      return .ok (pe, modConst, gateFlags)
    if let some modName := pe.header.moduleNames[mIdx.toNat]? then
      match ← getOrLoadIrEnv modName with
      | .error loadErr => return .error loadErr
      | .ok (irEnv, irUid) =>
        let irStrictKey? := (← importStamp? irEnv).bind (mkStrictEnvKey irUid irEnv)
        if let .error e ←
            verifyImportedDepInIrEnv pe irEnv finalStrictKey? irUid irStrictKey? modConst then
          return .error e
        let (_, irMissing) := scanIrClosure irEnv modConst
        if irMissing.isEmpty then
          return .ok (irEnv, modConst, gateFlags)
        if let some (cEnv, cNm) ← compiledCertCache.atomically (return (← get)[(irUid, modConst)]?)
        then
          return .ok (cEnv, cNm, gateFlags)
        let forceClone := irReachableToMissing irEnv modConst irMissing
        match ← compileUncompiledSccs irEnv modConst forceClone with
        | .ok (compiledEnv, evalName) =>
          compiledCertCache.atomically <|
            modify (·.insert (irUid, modConst) (compiledEnv, evalName))
          return .ok (compiledEnv, evalName, gateFlags)
        | .error err => return .error err
    else
      return .error s!"phoas-jit: invalid module index for '{modConst}'"
  else
    match ← compileLocalSccs pe modConst finalStrictKey? with
    | .ok (compiledEnv, evalName) => return .ok (compiledEnv, evalName, 0)
    | .error err => return .error err

/-- Return the number of verified entries in `std3VerifiedCache`. -/
def std3CacheSize : IO Nat :=
  std3VerifiedCache.atomically (return (← get).size)

end LeanQbe.T.Native.QbePhoasJitBridge

end
