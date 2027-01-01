/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Amd64.Isa
public import LeanQbe.T.MainFlat

/-!
# Lightweight No-Layout `-O0` / `simplifyGroup` Guest Cert Core (`NativeAriscaWasm.GuestO0Core`)

Zero-proof-import core definitions (`x64RawIsa`, `guestCfgSg`, `GuestFnCert`, staged compilation
lemmas) imported by individual `CertG*` sub-shards so per-shard elaboration never loads `Targ`,
`GuestWm`, `GuestFlat`, or any `*Lemmas*` modules.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Amd64.Examples.NativeAriscaWasm.GuestO0Core

open LeanQbe.T LeanQbe.T.Amd64 LeanQbe.T.Rega
open Kraken.X64

/-- Direct SysV x86-64 `Isa` identical to `x64Isa` except `postPair? := none` (skipping
`BlockLayout` kernel reduction while preserving `x64Target.{FnSpec,Defined,LabelsUnique}`). -/
@[expose, reducible] def x64RawIsa : Isa where
  Reg := Reg64
  VReg := RegMm
  Cond := CondCode
  Directive := Kraken.X64.Directive
  gpr := x64Gpr
  vec := x64Vec
  frame := x64Frame
  supportsAddrDisp := x64SupportsAddrDisp
  supportsAddrIdx := x64SupportsAddrIdx
  supportsTestFuse := true
  supportsCmpMem := x64SupportsCmpMem
  supportsTestMem := x64SupportsCmpMem
  supportsAddrZextIdx := x64SupportsAddrIdx
  supportsCmpMemZextIdx := x64SupportsCmpMem
  addrZextGprZOnly := true
  postPair? := none

/-- Minimal late-only `simplifyGroup` config (`dceP := false`) used for the `6/310` guest functions
whose `-O0` IR requires `simplifyGroup` before register allocation. -/
@[expose, reducible] def guestCfgSg : OptConfig :=
  { enableEarly := false, enableLate := true, dceP := false, dcePRounds := 0,
    ifOpt := false, simplifyGroup := true, peel := false, zeroPeel := false,
    divConst := false, memLoad := false, loadGather := false, assumeBits := false,
    assumeElim := false, deadLoadElim := false, copyWiden := false, addrRange := false,
    gvn := false, licm := false, loopRotate := false, pathCond := false,
    condThread := false, tailDup := false, mergeRets := false }

/-- Staged `compileFlatFnWithCfg OptConfig.o0` + `midStageFlatWithCfg OptConfig.o0` witness. -/
theorem guest_compile_o0_eq (h : x64RawIsa.Hints) (f : TFlatFn)
    (m0 : TFlat (x64LegalTarget.legalSig f.rs))
    (ext : Rega.Ext) (code : List Kraken.X64.Directive)
    (hwf : f.wfCheck = true)
    (hlegal : legalFlat x64LegalTarget (as := f.as) f.body = m0)
    (hext : TFlat.ext m0 = ext)
    (hlow : Rega.lowerFlatFn x64RawIsa h ext
      ⟨f.name, x64LegalTarget.legalSig f.as, x64LegalTarget.legalSig f.rs, m0⟩ = .ok code) :
    compileFlatFnWithCfg OptConfig.o0 x64RawIsa x64LegalTarget h f = .ok code ∧
      midStageFlatWithCfg OptConfig.o0 x64LegalTarget h.crossData
        (earlyOptFlatWith OptConfig.o0 f) =
        ⟨f.name, x64LegalTarget.legalSig f.as, x64LegalTarget.legalSig f.rs, m0⟩ := by
  have hm : midStageFlatWithCfg OptConfig.o0 x64LegalTarget h.crossData
      (earlyOptFlatWith OptConfig.o0 f) =
      ⟨f.name, x64LegalTarget.legalSig f.as, x64LegalTarget.legalSig f.rs, m0⟩ := by
    dsimp only [midStageFlatWithCfg, midStageFlatCore, earlyOptFlatWith, OptConfig.o0]
    simp only [Bool.not_false, Bool.true_or, ↓reduceIte, hlegal]
  refine ⟨?_, hm⟩
  dsimp only [compileFlatFnWithCfg, lowerFlatFnPost]
  rw [hwf]
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  rw [hm]
  dsimp only
  rw [hext, hlow]

/-- Staged `compileFlatFnWithCfg guestCfgSg` + `midStageFlatWithCfg guestCfgSg` witness. -/
theorem guest_compile_sg_eq (h : x64RawIsa.Hints) (f : TFlatFn)
    (m0 m1a m1 m2 m3 m4 m5 m6 : TFlat (x64LegalTarget.legalSig f.rs))
    (ext : Rega.Ext) (code : List Kraken.X64.Directive)
    (hcd : h.crossData = [])
    (hwf : f.wfCheck = true)
    (hm0 : legalFlat x64LegalTarget (as := f.as) f.body = m0)
    (hm1a : OptFlatValue.canonFlat (x64LegalTarget.legalSig f.as)
      (OptFlatValue.foldFlat (x64LegalTarget.legalSig f.as) m0) = m1a)
    (hm1 : OptFlatValue.copyFlat (x64LegalTarget.legalSig f.as) m1a = m1)
    (hm2 : OptFlatValue.foldFlat (x64LegalTarget.legalSig f.as) m1 = m2)
    (hm3 : simplifyGroupFastFlat (x64LegalTarget.legalSig f.as) m2 = m3)
    (hm4 : OptFlatValue.foldFlat (x64LegalTarget.legalSig f.as) m3 = m4)
    (hm5 : OptFlatValue.foldFlat (x64LegalTarget.legalSig f.as) m4 = m5)
    (hm6 : lateTailCleanFlatWithCfg guestCfgSg none (x64LegalTarget.legalSig f.as) m5 = m6)
    (hext : TFlat.ext m6 = ext)
    (hlow : Rega.lowerFlatFn x64RawIsa h ext
      ⟨f.name, x64LegalTarget.legalSig f.as, x64LegalTarget.legalSig f.rs, m6⟩ = .ok code) :
    compileFlatFnWithCfg guestCfgSg x64RawIsa x64LegalTarget h f = .ok code ∧
      midStageFlatWithCfg guestCfgSg x64LegalTarget h.crossData
        (earlyOptFlatWith guestCfgSg f) =
        ⟨f.name, x64LegalTarget.legalSig f.as, x64LegalTarget.legalSig f.rs, m6⟩ := by
  have hm : midStageFlatWithCfg guestCfgSg x64LegalTarget h.crossData
      (earlyOptFlatWith guestCfgSg f) =
      ⟨f.name, x64LegalTarget.legalSig f.as, x64LegalTarget.legalSig f.rs, m6⟩ := by
    rw [hcd]
    let as' := x64LegalTarget.legalSig f.as
    change (⟨f.name, as', x64LegalTarget.legalSig f.rs,
      lateTailCleanFlatWithCfg guestCfgSg none as'
        (OptFlatValue.foldFlat as'
          (OptFlatValue.foldFlat as'
            (simplifyGroupFastFlat as'
              (OptFlatValue.foldFlat as'
                (OptFlatValue.copyFlat as'
                  (OptFlatValue.canonFlat as'
                    (OptFlatValue.foldFlat as'
                      (legalFlat x64LegalTarget (as := f.as) f.body))))))))⟩ : TFlatFn) = _
    dsimp only [as']
    rw [hm0, hm1a, hm1, hm2, hm3, hm4, hm5, hm6]
  refine ⟨?_, hm⟩
  dsimp only [compileFlatFnWithCfg, lowerFlatFnPost]
  rw [hwf]
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  rw [hm]
  dsimp only
  rw [hext, hlow]

/-- Kernel-verified compilation + stack-bound predicate for a single Wasm guest function,
existentializing `cfg` and `hints` inside `Prop` so proof artifacts stay in `.olean.private`. -/
@[expose] def GuestFnCertOk (flat : TFlatFn) (extIn : List (SigEntry × Nat))
    (code : List Kraken.X64.Directive) (sig : SigEntry) (bnd : Nat) : Prop :=
  ∃ (cfg : OptConfig) (hints : x64RawIsa.Hints),
    flat.wfCheck = true ∧
    (earlyOptFlatWith cfg flat).supportsSource x64LegalTarget = true ∧
    sig = (flat.name, x64LegalTarget.legalSig flat.as, x64LegalTarget.legalSig flat.rs) ∧
    stringsNodup (extIn.map (fun p => p.1.1)) = true ∧
    compileFlatFnWithCfg cfg x64RawIsa x64LegalTarget hints flat = .ok code ∧
    checkAndBoundExt x64RawIsa 8 [] 0 extIn hints
      (TFlat.ext (midStageFlatWithCfg cfg x64LegalTarget hints.crossData
        (earlyOptFlatWith cfg flat)).body) = some bnd ∧
    bnd ≤ 30720

theorem guestFnCert_ok_intro (flat : TFlatFn) (extIn : List (SigEntry × Nat))
    (code : List Kraken.X64.Directive) (sig : SigEntry) (bnd : Nat)
    (cfg : OptConfig) (hints : x64RawIsa.Hints)
    (h_wf : flat.wfCheck = true)
    (h_supp : (earlyOptFlatWith cfg flat).supportsSource x64LegalTarget = true)
    (h_sig : sig = (flat.name, x64LegalTarget.legalSig flat.as, x64LegalTarget.legalSig flat.rs))
    (h_extNd : stringsNodup (extIn.map (fun p => p.1.1)) = true)
    (h_cm : compileFlatFnWithCfg cfg x64RawIsa x64LegalTarget hints flat = .ok code)
    (h_bnd : checkAndBoundExt x64RawIsa 8 [] 0 extIn hints
      (TFlat.ext (midStageFlatWithCfg cfg x64LegalTarget hints.crossData
        (earlyOptFlatWith cfg flat)).body) = some bnd)
    (h_bnd_le : bnd ≤ 30720) :
    GuestFnCertOk flat extIn code sig bnd :=
  ⟨cfg, hints, h_wf, h_supp, h_sig, h_extNd, h_cm, h_bnd, h_bnd_le⟩

/-- Self-contained kernel-verified single-function x86-64 certificate for a Wasm guest function. -/
structure GuestFnCert where
  flat : TFlatFn
  extIn : List (SigEntry × Nat)
  code : List Kraken.X64.Directive
  sig : SigEntry
  bnd : Nat
  h_ok : GuestFnCertOk flat extIn code sig bnd

/-! ## Staged `Rega.lowerFlatFn` Splitting Lemmas (<= 250-node Kernel Chunks) -/

/-- Check prologue/ABI setup of `Rega.lowerFlatFn` and return initial `SymState`. -/
@[expose] def fnInitState (I : Isa) (h : I.Hints) (f : TFlatFn) : Option (SymState I) :=
  if !(listNodup h.saved && h.saved.all (I.frame.calleeSaved.contains ·)) then none
  else match I.assignArgs f.as, I.assignRets f.rs with
    | some argLocs, some _ =>
      bindAbiParams I argLocs 0
        { regs := [], slots := .empty, defs := .empty, vecWidths := .empty }
    | _, _ => none

theorem lowerFlatFn_of_body (I : Isa) (h : I.Hints) (E : Ext) (f : TFlatFn)
    (st0 : SymState I) (c code : List I.Directive) (nv nl ip : Nat)
    (hinit : fnInitState I h f = some st0)
    (hymm : flatFnUsesYmm h f = false)
    (hbody : lowerFlatExpr I h E f.name f.body f.as.length
      (insertVLevels f.as.length 0 0 .empty) [] f.as.length 0 0 st0 none =
      .ok (c, nv, nl, ip))
    (hcode : I.frame.label f.name :: (fnPrologueSave I h E ++ c) = code) :
    Rega.lowerFlatFn I h E f = .ok code := by
  dsimp only [fnInitState] at hinit
  dsimp only [Rega.lowerFlatFn, lowerFlatFnTables]
  rw [hymm]
  split at hinit
  · cases hinit
  · rename_i hsaved
    simp only [hsaved]
    cases ha : I.assignArgs f.as with
    | none => rw [ha] at hinit; cases hinit
    | some argLocs =>
      cases hr : I.assignRets f.rs with
      | none => rw [ha, hr] at hinit; cases hinit
      | some retLocs =>
        rw [ha, hr] at hinit
        dsimp only at hinit ⊢
        rw [hinit]
        dsimp only
        rw [hbody]
        exact congrArg Except.ok hcode

/-- Step through at most `n` sequential (`let_`/`load`/`store`/`call`) nodes of `tf`, returning
`(code, rest, vd', ve', nv', ip', st')` for chunked kernel verification of `lowerFlatExpr`. -/
@[expose] def lowerFlatPrefix (I : Isa) (h : I.Hints) (E : Ext) (fn : Sym) {rs : List Ty} :
    Nat → TFlat rs → Nat → Trie Nat → List Nat → Nat → Nat → Nat → SymState I →
    Except String (List I.Directive × TFlat rs × Nat × Trie Nat × Nat × Nat × SymState I)
  | 0, tf, vd, ve, _, nv, _, ip, st => .ok ([], tf, vd, ve, nv, ip, st)
  | n + 1, .let_ (ts := ts) op k, vd, ve, le, nv, nl, ip, st =>
    match stepPre I h ip st with
    | none => .error "let: pre"
    | some (mc, st1) =>
      let op' := flatOp vd ve op
      let vd' := vd + ts.length
      let ve' := insertVLevels ts.length vd nv ve
      let df := deferJnzNextFlat I h fn vd' ve' nv nl ip st1 op' k ||
        deferLeaNextFlat I h vd' ve' nv ip st1 op' k ||
        deferExtraNextFlat I h fn vd' ve' le nv nl ip st1 op' k
      match lowerOp I h nv ip st1 op' df (h.mulHiIps.getD ip false) with
      | none => .error "let: op"
      | some (c, st2) =>
        match lowerFlatPrefix I h E fn n k vd' ve' le (nv + ts.length) nl (ip + 1) st2 with
        | .error e => .error e
        | .ok (cr, rest, vd2, ve2, nv2, ip2, st3) =>
          .ok ((mc ++ c) ++ cr, rest, vd2, ve2, nv2, ip2, st3)
  | n + 1, .load t a k, vd, ve, le, nv, nl, ip, st =>
    match stepPre I h ip st with
    | none => .error "load: pre"
    | some (mc, st1) =>
      let a' := flatArg vd ve a
      let vd' := vd + 1
      let ve' := ve.insert vd nv
      match lowerLoad I h nv ip st1 t a' (loadSextNextFlat I h vd' ve' le nv ip st1 t a' k) with
      | none => .error "load: dst/addr"
      | some (c, st2) =>
        match lowerFlatPrefix I h E fn n k vd' ve' le (nv + 1) nl (ip + 1) st2 with
        | .error e => .error e
        | .ok (cr, rest, vd2, ve2, nv2, ip2, st3) =>
          .ok ((mc ++ c) ++ cr, rest, vd2, ve2, nv2, ip2, st3)
  | n + 1, .store (t := t) v a k, vd, ve, le, nv, nl, ip, st =>
    match stepPre I h ip st with
    | none => .error "store: pre"
    | some (mc, st1) =>
      let v' := flatArg vd ve v
      let a' := flatArg vd ve a
      match lowerStore I st1 (h.variant.getD ip .default) t v' a' with
      | none => .error "store: op/addr"
      | some (c, st2) =>
        match lowerFlatPrefix I h E fn n k vd ve le nv nl (ip + 1) st2 with
        | .error e => .error e
        | .ok (cr, rest, vd2, ve2, nv2, ip2, st3) =>
          .ok ((mc ++ c) ++ cr, rest, vd2, ve2, nv2, ip2, st3)
  | n + 1, .call f (as := as) bs args k _, vd, ve, le, nv, nl, ip, st =>
    match stepPre I h ip st with
    | none => .error "call: pre"
    | some (mc, st1) =>
      if !calleeAllowed E f as bs then .error "call: callee"
      else match I.assignArgs as, I.assignRets bs with
        | some argLocs, some retLocs =>
          let args' := flatArgs vd ve args
          match abiTargets I args' argLocs with
          | none => .error "call: imm"
          | some tgts => match shuffle I h.nslots h.saved st1 tgts (h.deadFlags.getD ip false) with
            | none => .error "call: shuffle"
            | some (sc, st2) => match bindAbiParams I retLocs nv (afterCallState I h.saved st2) with
              | none => .error "call: ret bind"
              | some st4 =>
                let vd' := vd + bs.length
                let ve' := insertVLevels bs.length vd nv ve
                let c0 := mc ++ sc ++
                  canonAbiCode I argLocs (abiSkips I st2.regs st2.zeroExt32 args' argLocs) ++
                  I.frame.call f
                match lowerFlatPrefix I h E fn n k vd' ve' le (nv + bs.length) nl (ip + 1) st4 with
                | .error e => .error e
                | .ok (cr, rest, vd2, ve2, nv2, ip2, st3) =>
                  .ok (c0 ++ cr, rest, vd2, ve2, nv2, ip2, st3)
        | _, _ => .error "call: abi"
  | _ + 1, tf, vd, ve, _, nv, _, ip, st => .ok ([], tf, vd, ve, nv, ip, st)

theorem lowerFlatExpr_of_prefix (I : Isa) (h : I.Hints) (E : Ext) (fn : Sym) {rs : List Ty} :
    ∀ (n : Nat) (tf rest : TFlat rs) (vd vd1 : Nat) (ve ve1 : Trie Nat)
      (le : List Nat) (nv nv1 nl ip ip1 : Nat) (st st1 : SymState I)
      (ft : Option Nat) (fwd : Trie Nat) (fwdTgts : Trie Bool)
      (cp cr : List I.Directive) (nv2 nl2 ip2 : Nat),
      lowerFlatPrefix I h E fn n tf vd ve le nv nl ip st =
        .ok (cp, rest, vd1, ve1, nv1, ip1, st1) →
      lowerFlatExpr I h E fn rest vd1 ve1 le nv1 nl ip1 st1 ft fwd fwdTgts =
        .ok (cr, nv2, nl2, ip2) →
      lowerFlatExpr I h E fn tf vd ve le nv nl ip st ft fwd fwdTgts =
        .ok (cp ++ cr, nv2, nl2, ip2)
  | 0, tf, rest, vd, vd1, ve, ve1, le, nv, nv1, nl, ip, ip1, st, st1, ft, fwd, fwdTgts,
      cp, cr, nv2, nl2, ip2, hp, hr => by
    simp only [lowerFlatPrefix, Except.ok.injEq, Prod.mk.injEq] at hp
    rcases hp with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    simpa only [List.nil_append] using hr
  | n + 1, tf, rest, vd, vd1, ve, ve1, le, nv, nv1, nl, ip, ip1, st, st1, ft, fwd, fwdTgts,
      cp, cr, nv2, nl2, ip2, hp, hr => by
    cases tf with
    | let_ op k =>
      dsimp only [lowerFlatPrefix] at hp
      dsimp only [lowerFlatExpr]
      cases hpre : stepPre I h ip st with
      | none => rw [hpre] at hp; cases hp
      | some p =>
        rw [hpre] at hp
        dsimp only at hp ⊢
        cases hop : lowerOp I h nv ip p.2 (flatOp vd ve op)
            (deferJnzNextFlat I h fn (vd + _) (insertVLevels _ vd nv ve) nv nl ip p.2
              (flatOp vd ve op) k ||
              deferLeaNextFlat I h (vd + _) (insertVLevels _ vd nv ve) nv ip p.2
                (flatOp vd ve op) k ||
              deferExtraNextFlat I h fn (vd + _) (insertVLevels _ vd nv ve) le nv nl ip p.2
                (flatOp vd ve op) k)
            (h.mulHiIps.getD ip false) with
        | none => rw [hop] at hp; cases hp
        | some q =>
          rw [hop] at hp
          dsimp only at hp ⊢
          cases hrec : lowerFlatPrefix I h E fn n k (vd + _) (insertVLevels _ vd nv ve) le
              (nv + _) nl (ip + 1) q.2 with
          | error e => rw [hrec] at hp; cases hp
          | ok r =>
            rw [hrec] at hp
            simp only [Except.ok.injEq, Prod.mk.injEq] at hp
            rcases hp with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
            have ih := lowerFlatExpr_of_prefix I h E fn n k r.2.1 (vd + _) r.2.2.1
              (insertVLevels _ vd nv ve) r.2.2.2.1 le (nv + _) r.2.2.2.2.1 nl (ip + 1)
              r.2.2.2.2.2.1 q.2 r.2.2.2.2.2.2 ft fwd fwdTgts r.1 cr nv2 nl2 ip2 hrec hr
            rw [ih]
            simp only [prepend, List.append_assoc]
    | load t a k =>
      dsimp only [lowerFlatPrefix] at hp
      dsimp only [lowerFlatExpr]
      cases hpre : stepPre I h ip st with
      | none => rw [hpre] at hp; cases hp
      | some p =>
        rw [hpre] at hp
        dsimp only at hp ⊢
        cases hl : lowerLoad I h nv ip p.2 t (flatArg vd ve a)
            (loadSextNextFlat I h (vd + 1) (ve.insert vd nv) le nv ip p.2 t
              (flatArg vd ve a) k) with
        | none => rw [hl] at hp; cases hp
        | some q =>
          rw [hl] at hp
          dsimp only at hp ⊢
          cases hrec : lowerFlatPrefix I h E fn n k (vd + 1) (ve.insert vd nv) le
              (nv + 1) nl (ip + 1) q.2 with
          | error e => rw [hrec] at hp; cases hp
          | ok r =>
            rw [hrec] at hp
            simp only [Except.ok.injEq, Prod.mk.injEq] at hp
            rcases hp with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
            have ih := lowerFlatExpr_of_prefix I h E fn n k r.2.1 (vd + 1) r.2.2.1
              (ve.insert vd nv) r.2.2.2.1 le (nv + 1) r.2.2.2.2.1 nl (ip + 1)
              r.2.2.2.2.2.1 q.2 r.2.2.2.2.2.2 ft fwd fwdTgts r.1 cr nv2 nl2 ip2 hrec hr
            rw [ih]
            simp only [prepend, List.append_assoc]
    | store v a k =>
      dsimp only [lowerFlatPrefix] at hp
      dsimp only [lowerFlatExpr]
      cases hpre : stepPre I h ip st with
      | none => rw [hpre] at hp; cases hp
      | some p =>
        rw [hpre] at hp
        dsimp only at hp ⊢
        cases hs : lowerStore I p.2 (h.variant.getD ip .default) _
            (flatArg vd ve v) (flatArg vd ve a) with
        | none => rw [hs] at hp; cases hp
        | some q =>
          rw [hs] at hp
          dsimp only at hp ⊢
          cases hrec : lowerFlatPrefix I h E fn n k vd ve le nv nl (ip + 1) q.2 with
          | error e => rw [hrec] at hp; cases hp
          | ok r =>
            rw [hrec] at hp
            simp only [Except.ok.injEq, Prod.mk.injEq] at hp
            rcases hp with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
            have ih := lowerFlatExpr_of_prefix I h E fn n k r.2.1 vd r.2.2.1 ve r.2.2.2.1 le
              nv r.2.2.2.2.1 nl (ip + 1) r.2.2.2.2.2.1 q.2 r.2.2.2.2.2.2 ft fwd fwdTgts
              r.1 cr nv2 nl2 ip2 hrec hr
            rw [ih]
            simp only [prepend, List.append_assoc]
    | call f bs args k _ =>
      dsimp only [lowerFlatPrefix] at hp
      dsimp only [lowerFlatExpr]
      cases hpre : stepPre I h ip st with
      | none => rw [hpre] at hp; cases hp
      | some p =>
        rw [hpre] at hp
        dsimp only at hp ⊢
        split at hp
        · cases hp
        · rename_i hcal
          simp only [hcal, Bool.false_eq_true, ↓reduceIte]
          cases ha : I.assignArgs _ with
          | none => rw [ha] at hp; cases hp
          | some argLocs =>
            cases hrA : I.assignRets bs with
            | none => rw [ha, hrA] at hp; cases hp
            | some retLocs =>
              rw [ha, hrA] at hp
              dsimp only at hp ⊢
              cases ht : abiTargets I (flatArgs vd ve args) argLocs with
              | none => rw [ht] at hp; cases hp
              | some tgts =>
                rw [ht] at hp
                dsimp only at hp ⊢
                cases hsh : shuffle I h.nslots h.saved p.2 tgts (h.deadFlags.getD ip false) with
                | none => rw [hsh] at hp; cases hp
                | some sc2 =>
                  rw [hsh] at hp
                  dsimp only at hp ⊢
                  cases hbi : bindAbiParams I retLocs nv (afterCallState I h.saved sc2.2) with
                  | none => rw [hbi] at hp; cases hp
                  | some st4 =>
                    rw [hbi] at hp
                    dsimp only at hp ⊢
                    cases hrec : lowerFlatPrefix I h E fn n k (vd + bs.length)
                        (insertVLevels bs.length vd nv ve) le (nv + bs.length) nl (ip + 1) st4 with
                    | error e => rw [hrec] at hp; cases hp
                    | ok r =>
                      rw [hrec] at hp
                      simp only [Except.ok.injEq, Prod.mk.injEq] at hp
                      rcases hp with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
                      have ih := lowerFlatExpr_of_prefix I h E fn n k r.2.1 (vd + bs.length)
                        r.2.2.1 (insertVLevels bs.length vd nv ve) r.2.2.2.1 le (nv + bs.length)
                        r.2.2.2.2.1 nl (ip + 1) r.2.2.2.2.2.1 st4 r.2.2.2.2.2.2 ft fwd fwdTgts
                        r.1 cr nv2 nl2 ip2 hrec hr
                      rw [ih]
                      simp only [prepend, FrameIsa.preCallVzero, Bool.false_and,
                        Bool.false_eq_true, ↓reduceIte, List.nil_append, List.append_assoc]
    | roAddr _ _ | fnAddr _ _ | callTable _ _ _ _ _ | callInd _ _ _ _ | stackalloc _ _ _ _ _
    | jnz _ _ _ | jump _ _ | ret _ | exit _ _ | hlt | group _ _ =>
      simp only [lowerFlatPrefix, Except.ok.injEq, Prod.mk.injEq] at hp
      rcases hp with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      simpa only [List.nil_append] using hr

theorem lowerFlatExpr_of_group (I : Isa) (h : I.Hints) (E : Ext) (fn : Sym) {rs : List Ty}
    {sig : List (List Ty)} (bodies : TBlocks rs sig) (k : TFlat rs)
    (vd : Nat) (ve : Trie Nat) (le : List Nat) (nv nl ip : Nat) (st : SymState I)
    (ft : Option Nat) (fwd fwd' : Trie Nat) (fwdTgts tgts' : Trie Bool)
    (ck cb : List I.Directive) (nv1 nl1 ip1 nv2 nl2 ip2 : Nat)
    (hfw : findGroupFwdsFlat I h st vd ve (pushLLevels sig nl le) bodies k nv nl ip fwd fwdTgts =
      (fwd', tgts'))
    (hk : lowerFlatExpr I h E fn k vd ve (pushLLevels sig nl le) nv (nl + sig.length) ip st
      (firstNonFwdFlat fwd' bodies nl ft) fwd' tgts' = .ok (ck, nv1, nl1, ip1))
    (hbs : lowerFlatBlocks I h E fn bodies nl vd ve (pushLLevels sig nl le) nv1 nl1 ip1
      st.defs st.vecWidths ft fwd' tgts' = .ok (cb, nv2, nl2, ip2)) :
    lowerFlatExpr I h E fn (.group bodies k) vd ve le nv nl ip st ft fwd fwdTgts =
      .ok (ck ++ cb, nv2, nl2, ip2) := by
  dsimp only [lowerFlatExpr]
  rw [hfw]
  dsimp only
  rw [hk]
  dsimp only
  rw [hbs]
  rfl

/-- Compute `jnz (.var cx)` setup metadata on `x64RawIsa` (where `ccmp? = none`). -/
@[expose] def jnzVarHeader {rs : List Ty} (h : x64RawIsa.Hints) (fn : Sym)
    (vd : Nat) (ve : Trie Nat) (le : List Nat) (nv nl ip : Nat) (st : SymState x64RawIsa)
    (cx : Nat) (t e : TFlat rs) (ft : Option Nat) (fwd : Trie Nat) :
    Option (List Kraken.X64.Directive × Bool × Option Nat × List Kraken.X64.Directive ×
      SymState x64RawIsa) :=
  match stepPre x64RawIsa h ip st with
  | none => none
  | some (mc, st1) =>
    match findJnzCond x64RawIsa h.nslots st1 (flatVar vd ve cx) with
    | none => none
    | some cond =>
      match jnzSetupFlat x64RawIsa h fn nl (jnzIpTFlat nv nl ip t e) (ip + 1) st1
          vd ve le t e ft cond fwd with
      | none => none
      | some (inv, tgt?, br, stBr) => some (mc, inv, tgt?, br, stBr)

theorem lowerFlatExpr_of_jnz_var {rs : List Ty} (h : x64RawIsa.Hints) (E : Ext) (fn : Sym)
    (cx : Nat) (t e : TFlat rs) (vd : Nat) (ve : Trie Nat) (le : List Nat) (nv nl ip : Nat)
    (st stBr : SymState x64RawIsa) (ft : Option Nat) (fwd : Trie Nat) (fwdTgts : Trie Bool)
    (mc br ce ct cfin : List Kraken.X64.Directive) (inv : Bool) (tgt? : Option Nat)
    (nv1 nl1 ip1 nv2 nl2 ip2 : Nat)
    (hhdr : jnzVarHeader h fn vd ve le nv nl ip st cx t e ft fwd = some (mc, inv, tgt?, br, stBr))
    (he : lowerFlatExpr x64RawIsa h E fn e vd ve le nv (nl + 1) (ip + 1) stBr
      (if inv then (match tgt? with | some j => some (tgtLab fwd j) | none => ft)
        else (match tgt? with | some _ => ft | none => none)) fwd fwdTgts = .ok (ce, nv1, nl1, ip1))
    (ht : lowerFlatExpr x64RawIsa h E fn t vd ve le nv1 nl1 ip1 stBr
      (if inv then (match tgt? with | some _ => ft | none => none)
        else (match tgt? with | some j => some (tgtLab fwd j) | none => ft)) fwd fwdTgts =
      .ok (ct, nv2, nl2, ip2))
    (hfin : (if inv then
        finishJnzBranchFlat x64RawIsa fn le nl tgt? e br ct ce nv2 nl2 ip2
      else
        finishJnzBranchFlat x64RawIsa fn le nl tgt? t br ce ct nv2 nl2 ip2) =
      .ok (cfin, nv2, nl2, ip2)) :
    lowerFlatExpr x64RawIsa h E fn (.jnz (.var cx) t e) vd ve le nv nl ip st ft fwd fwdTgts =
      .ok (mc ++ cfin, nv2, nl2, ip2) := by
  dsimp only [jnzVarHeader] at hhdr
  dsimp only [lowerFlatExpr]
  cases hpre : stepPre x64RawIsa h ip st with
  | none => rw [hpre] at hhdr; cases hhdr
  | some p =>
    rw [hpre] at hhdr
    dsimp only at hhdr ⊢
    cases hco : findJnzCond x64RawIsa h.nslots p.2 (flatVar vd ve cx) with
    | none => rw [hco] at hhdr; cases hhdr
    | some cond =>
      rw [hco] at hhdr
      dsimp only at hhdr ⊢
      have hccmp : ccmpStart?Flat x64RawIsa h nv nl ip p.2 cond vd ve le t e = none := rfl
      rw [hccmp]
      dsimp only
      cases hset : jnzSetupFlat x64RawIsa h fn nl (jnzIpTFlat nv nl ip t e) (ip + 1) p.2
          vd ve le t e ft cond fwd with
      | none => rw [hset] at hhdr; cases hhdr
      | some s =>
        rw [hset] at hhdr
        simp only [Option.some.injEq, Prod.mk.injEq] at hhdr
        rcases hhdr with ⟨rfl, rfl, rfl, rfl, rfl⟩
        rcases s with ⟨inv, tgt?, br, stBr⟩
        cases inv <;> cases tgt? <;>
          simp only [Bool.false_eq_true, ↓reduceIte] at he ht hfin ⊢ <;>
          rw [he] <;> dsimp only <;> rw [ht] <;> dsimp only <;> rw [hfin] <;> rfl

theorem lowerFlatExpr_of_jnz_imm (I : Isa) (h : I.Hints) (E : Ext) (fn : Sym) {rs : List Ty}
    (b : Bool) (t e : TFlat rs) (vd : Nat) (ve : Trie Nat) (le : List Nat) (nv nl ip : Nat)
    (st st1 : SymState I) (ft : Option Nat) (fwd : Trie Nat) (fwdTgts : Trie Bool)
    (mc cb : List I.Directive) (nv1 nl1 ip1 : Nat)
    (hpre : stepPre I h ip st = some (mc, st1))
    (hb : lowerFlatExpr I h E fn (if b then t else e) vd ve le nv nl (ip + 1) st1 ft fwd fwdTgts =
      .ok (cb, nv1, nl1, ip1)) :
    lowerFlatExpr I h E fn (.jnz (.imm b) t e) vd ve le nv nl ip st ft fwd fwdTgts =
      .ok (mc ++ cb, nv1, nl1, ip1) := by
  dsimp only [lowerFlatExpr]
  rw [hpre]
  cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] at hb ⊢ <;> rw [hb] <;> rfl

/-- Check non-forwarded block entry setup for `lowerFlatBlocks (.cons b bs)`. -/
@[expose] def blockInitState (I : Isa) (h : I.Hints) (defs : Trie DefFact) (vw : Trie SlotWidth)
    (fwd : Trie Nat) (lid nv : Nat) (ts : List Ty) : Option (SymState I) :=
  match fwd.find? lid with
  | some _ => none
  | none =>
    match h.entry.find? lid with
    | none => none
    | some en =>
      if !entryScopeOk nv en then none
      else match buildEntryBaseZ I h.nslots vw en.live en.liveZ
          { regs := [], slots := .empty, defs := defs, vecWidths := vw } with
        | none => none
        | some baseSt => bindBlockParamsZ I h.nslots ts en.ploc en.plocZ nv baseSt

theorem lowerFlatBlocks_of_cons_body (I : Isa) (h : I.Hints) (E : Ext) (fn : Sym) {rs : List Ty}
    {ts : List Ty} {sig : List (List Ty)} (b : TFlat rs) (bs : TBlocks rs sig)
    (lid vd : Nat) (ve : Trie Nat) (le : List Nat) (nv nl ip : Nat)
    (defs : Trie DefFact) (vw : Trie SlotWidth) (ft : Option Nat)
    (fwd : Trie Nat) (fwdTgts : Trie Bool)
    (initSt : SymState I) (cb crest : List I.Directive) (nv1 nl1 ip1 nv2 nl2 ip2 : Nat)
    (hinit : blockInitState I h defs vw fwd lid nv ts = some initSt)
    (hb : lowerFlatExpr I h E fn b (vd + ts.length) (insertVLevels ts.length vd nv ve) le
      (nv + ts.length) nl ip initSt (firstNonFwdFlat fwd bs (lid + 1) ft) fwd fwdTgts =
      .ok (cb, nv1, nl1, ip1))
    (hbs : lowerFlatBlocks I h E fn bs (lid + 1) vd ve le nv1 nl1 ip1 defs vw ft fwd fwdTgts =
      .ok (crest, nv2, nl2, ip2)) :
    lowerFlatBlocks I h E fn (.cons (ts := ts) b bs) lid vd ve le nv nl ip defs vw ft fwd fwdTgts =
      .ok ((I.frame.label (lname fn lid) :: cb) ++ crest, nv2, nl2, ip2) := by
  dsimp only [blockInitState] at hinit
  dsimp only [lowerFlatBlocks]
  cases hf : fwd.find? lid with
  | some _ => rw [hf] at hinit; cases hinit
  | none =>
    rw [hf] at hinit
    dsimp only at hinit ⊢
    cases he : h.entry.find? lid with
    | none => rw [he] at hinit; cases hinit
    | some en =>
      rw [he] at hinit
      dsimp only at hinit ⊢
      split at hinit
      · cases hinit
      · rename_i hsc
        simp only [hsc]
        cases hbase : buildEntryBaseZ I h.nslots vw en.live en.liveZ
            { regs := [], slots := .empty, defs := defs, vecWidths := vw } with
        | none => rw [hbase] at hinit; cases hinit
        | some baseSt =>
          rw [hbase] at hinit
          dsimp only at hinit ⊢
          rw [hinit]
          dsimp only
          rw [hb]
          dsimp only
          rw [hbs]
          rfl

/-- Check trampoline-forwarded block header for `lowerFlatBlocks (.cons b bs)`. -/
@[expose] def blockFwdOk {rs : List Ty} (I : Isa) (h : I.Hints) (defs : Trie DefFact)
    (vw : Trie SlotWidth) (fwd : Trie Nat) (lid vd : Nat) (ve : Trie Nat) (le : List Nat)
    (nv ip : Nat) (ts : List Ty) (b : TFlat rs) : Bool :=
  match fwd.find? lid with
  | none => false
  | some fwdTgt =>
    match blockTrampoline?Flat I h defs vw lid vd ve le nv ip ts b with
    | some j' => Nat.beq (tgtLab fwd j') fwdTgt && (fwd.find? fwdTgt).isNone
    | none => false

theorem lowerFlatBlocks_of_cons_fwd (I : Isa) (h : I.Hints) (E : Ext) (fn : Sym) {rs : List Ty}
    {ts : List Ty} {sig : List (List Ty)} (b : TFlat rs) (bs : TBlocks rs sig)
    (lid vd : Nat) (ve : Trie Nat) (le : List Nat) (nv nl ip : Nat)
    (defs : Trie DefFact) (vw : Trie SlotWidth) (ft : Option Nat)
    (fwd : Trie Nat) (fwdTgts : Trie Bool)
    (crest : List I.Directive) (nv2 nl2 ip2 : Nat)
    (hfwd : blockFwdOk I h defs vw fwd lid vd ve le nv ip ts b = true)
    (hbs : lowerFlatBlocks I h E fn bs (lid + 1) vd ve le (nv + ts.length) nl (ip + 1)
      defs vw ft fwd fwdTgts = .ok (crest, nv2, nl2, ip2)) :
    lowerFlatBlocks I h E fn (.cons (ts := ts) b bs) lid vd ve le nv nl ip defs vw ft fwd fwdTgts =
      .ok (crest, nv2, nl2, ip2) := by
  dsimp only [blockFwdOk] at hfwd
  dsimp only [lowerFlatBlocks]
  cases hf : fwd.find? lid with
  | none => rw [hf] at hfwd; cases hfwd
  | some fwdTgt =>
    rw [hf] at hfwd
    dsimp only at hfwd ⊢
    cases ht : blockTrampoline?Flat I h defs vw lid vd ve le nv ip ts b with
    | none => rw [ht] at hfwd; cases hfwd
    | some j' =>
      rw [ht] at hfwd
      dsimp only at hfwd ⊢
      rw [hfwd]
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      exact hbs

end LeanQbe.T.Amd64.Examples.NativeAriscaWasm.GuestO0Core
