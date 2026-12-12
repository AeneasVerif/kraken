/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.LeanLCNF.Sem.LowerSound4
public import LeanQbe.T.LeanLCNF.Sem.Perceus
import LeanQbe.T.OpsLemmas
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Full
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.RtState
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.RtHeap
import LeanQbe.T.LeanLCNF.Sem.SpecNormEnv

/-!
# Tier-H → `LeanQbe.T` Lowering Soundness for FBIP In-Place Reuse & Mutation (`LowerSoundMut`)

Extends the Phase-1 first-order `LeanLCNF` lowering soundness engine (`LowerSound0..4`) to the
full Functional-But-In-Place (FBIP) mutation fragment (`LcModule.inFirstOrderMutFragment`),
covering all 6 Perceus exclusivity & in-place mutation operations:
- `LcVal.isShared`: runtime uniqueness check (`m_rc != 1` as `uint8`),
- `LcCode.oset`: in-place boxed/tagged pointer field overwrite (`8 + 8 * i`),
- `LcCode.uset`: in-place 64-bit `usize` scalar field overwrite (`8 + 8 * i`),
- `LcCode.sset`: in-place narrow/64-bit scalar byte-offset overwrite (`8 + 8 * n + off`),
- `LcCode.setTag`: in-place constructor header tag byte overwrite (`+7`),
- `LcCode.del`: shallow exclusive cell reclamation via `lcnf_free_obj`.

Lifts body-level simulation (`lowerCodeMut_sound`) through declarations (`lowerDeclMut_sound`,
`lowerDeclMut_sound_loop`), acyclic linked modules (`lowerModuleMut_moduleOk`,
`lowerModuleMut_moduleOk_idx`), and mutually-recursive fixed-point semantics
(`lowerModuleMut_moduleSccOk`, `lowerModuleMut_semScc`), plus direct bridges from `HModuleOk`,
`HModuleOkIdx`, `hOfP`, and `hOfPIdx`.
-/

set_option autoImplicit false

namespace LeanQbe.T.LeanLCNF

open LeanQbe.T
open LeanQbe.T.LeanLCNF.Sem

/-! ## 1. First-Order + FBIP Mutation Fragment (`inFirstOrderMutFragment`) & Classifiers -/

/-- First-order + FBIP fragment check for an `LcVal` bound at type `ty`: admits `.isShared`
bound at `.uint8` alongside all Phase-1 `LcVal.inFirstOrder` constructs. -/
@[expose] public def LcVal.inFirstOrderMut (decls : List LcDecl) (ty : LcTy) : LcVal → Bool
  | .isShared _ => ty == .uint8
  | v => v.inFirstOrder decls ty

mutual
/-- First-order + FBIP fragment check for impure `LcCode`, admitting `.oset`, `.uset`, `.sset`,
`.setTag`, and `.del` alongside all Phase-1 constructs. -/
@[expose] public def LcCode.inFirstOrderMut (decls : List LcDecl)
    (jps : List (Nat × List LcTy)) : LcCode → Bool
  | .let_ _ ty v k => v.inFirstOrderMut decls ty && k.inFirstOrderMut decls jps
  | .jp j ps body k =>
    let jps' := (j, ps.map (·.ty)) :: jps
    body.inFirstOrderMut decls jps' && k.inFirstOrderMut decls jps'
  | .jmp j as =>
    match jps.lookup j with
    | some ts => argsOkForTys as ts
    | none => false
  | .cases _ alts => LcAlts.inFirstOrderMut decls jps alts
  | .ret _ | .unreach => true
  | .inc _ _ _ k | .dec _ _ _ k => k.inFirstOrderMut decls jps
  | .oset _ _ _ k => k.inFirstOrderMut decls jps
  | .uset _ _ _ k => k.inFirstOrderMut decls jps
  | .sset _ _ _ _ ty k => ty.isScalar && k.inFirstOrderMut decls jps
  | .setTag _ cidx k => decide (cidx < 256) && k.inFirstOrderMut decls jps
  | .del _ k => k.inFirstOrderMut decls jps

/-- `inFirstOrderMut` over `cases` alternatives (all constructor tags `< 256`). -/
@[expose] public def LcAlts.inFirstOrderMut (decls : List LcDecl)
    (jps : List (Nat × List LcTy)) : List (LcPat × LcCode) → Bool
  | [] => true
  | (p, b) :: rest =>
    let patOk := match p with | .ctor ci _ => decide (ci < 256) | .dflt => true
    patOk && b.inFirstOrderMut decls jps && LcAlts.inFirstOrderMut decls jps rest
end

/-- First-order + FBIP fragment check for a single declaration in `decls`. -/
@[expose] public def LcDecl.inFirstOrderMut (decls : List LcDecl) (d : LcDecl) : Bool :=
  !isPrimName d.name &&
  !(d.params.isEmpty && !d.retTy.isScalar) &&
  decide (d.params.length ≤ regArgs + rtExtraSlots) &&
  d.body.inFirstOrderMut decls []

/-- Whole-module first-order + FBIP mutation fragment predicate. -/
@[expose] public def LcModule.inFirstOrderMutFragment (m : LcModule) : Bool :=
  symsNodup (m.decls.map (·.name)) &&
  symsNodup (m.decls.map fun d => mangleLc d.name) &&
  m.decls.all (LcDecl.inFirstOrderMut m.decls)

mutual
/-- Decidable classifier for code whose mutation operations use only `.isShared` and `.oset`
(without `.uset`, `.sset`, `.setTag`, or `.del`), where `HWp` and `HWpMut` coincide identically
without object-header `LcnfObj.Wf` side conditions. -/
@[expose] public def LcCode.isOsetOnlyMut : LcCode → Bool
  | .let_ _ _ _ k => k.isOsetOnlyMut
  | .jp _ _ body k => body.isOsetOnlyMut && k.isOsetOnlyMut
  | .jmp _ _ | .ret _ | .unreach => true
  | .cases _ alts => LcAlts.isOsetOnlyMut alts
  | .oset _ _ _ k | .inc _ _ _ k | .dec _ _ _ k => k.isOsetOnlyMut
  | .uset _ _ _ _ | .sset _ _ _ _ _ _ | .setTag _ _ _ | .del _ _ => false

/-- `isOsetOnlyMut` across `cases` alternatives. -/
@[expose] public def LcAlts.isOsetOnlyMut : List (LcPat × LcCode) → Bool
  | [] => true
  | (_, b) :: rest => b.isOsetOnlyMut && LcAlts.isOsetOnlyMut rest
end

/-- Module-level `isOsetOnlyMut` classifier. -/
@[expose] public def LcModule.isOsetOnlyMut (m : LcModule) : Bool :=
  m.decls.all fun d => d.body.isOsetOnlyMut

/-- Built-in primitives whose `HPrim.wp` transitions unconditionally preserve `∀ o ∈ σ.objs, o.Wf`
(all pure `UIntN`/`USize` ops, `getObjTagNat`, `System.Platform.getNumBits`,
`outOfBounds._redArg`). -/
@[expose] public def isObjsWfSafePrim (name : String) (arity : Nat) : Bool :=
  match splitDot name with
  | [p0] => p0 == "getObjTagNat" && (arity == 1 || arity == 2)
  | [p0, op] =>
    if p0 == "outOfBounds" && op == "_redArg" then arity == 1
    else
      match uintWidth? p0 with
      | some _ =>
        op != "ofNat" && op != "ofNatLT" && op != "ofBitVec" &&
          op != "repr" && op != "toNat" && op != "toBitVec"
      | none => false
  | [p0, p1, p2] =>
    p0 == "System" && p1 == "Platform" && p2 == "getNumBits" && arity == 0
  | _ => false

/-- `LcVal` classifier ensuring `HVal.wp` preserves `∀ o ∈ σ.objs, o.Wf`. -/
@[expose] public def LcVal.objsWfSafe (decls : List LcDecl) : LcVal → Bool
  | .fap f as =>
    if (decls.find? (·.name == f)).isSome then !isPrimName f
    else isObjsWfSafePrim f as.length
  | .ap _ _ | .pap _ _ | .reset _ _ | .reuse _ _ _ _ => false
  | _ => true

mutual
/-- `LcCode` classifier ensuring `HWp` preserves `∀ o ∈ σ.objs, o.Wf` at every step, lifting
`HWp` directly to `HWpMut` even when `.uset`, `.sset`, `.setTag`, and `.del` are used. -/
@[expose] public def LcCode.objsWfSafe (decls : List LcDecl) : LcCode → Bool
  | .let_ _ _ v k => v.objsWfSafe decls && k.objsWfSafe decls
  | .jp _ _ body k => body.objsWfSafe decls && k.objsWfSafe decls
  | .jmp _ _ | .ret _ | .unreach => true
  | .cases _ alts => LcAlts.objsWfSafe decls alts
  | .oset _ _ _ k | .uset _ _ _ k | .sset _ _ _ _ _ k | .setTag _ _ k
  | .inc _ _ _ k | .dec _ _ _ k | .del _ k => k.objsWfSafe decls

/-- `objsWfSafe` across `cases` alternatives. -/
@[expose] public def LcAlts.objsWfSafe (decls : List LcDecl) : List (LcPat × LcCode) → Bool
  | [] => true
  | (_, b) :: rest => b.objsWfSafe decls && LcAlts.objsWfSafe decls rest
end

/-- Module-level `objsWfSafe` classifier. -/
@[expose] public def LcModule.objsWfSafe (m : LcModule) : Bool :=
  m.decls.all fun d => d.body.objsWfSafe m.decls

end LeanQbe.T.LeanLCNF

namespace LeanQbe.T.LeanLCNF.Perceus

open LeanQbe.T
open LeanQbe.T.Frontend.C0
open LeanQbe.T.LeanLCNF
open LeanQbe.T.LeanLCNF.Sem
open LeanQbe.T.LeanLCNF.Runtime.Spec
open LeanQbe.T.LeanLCNF.Runtime.Spec.Rt
open LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum
open LeanQbe.T.LeanLCNF.Runtime.Proofs.Full
open LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib
open LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib.RtCommon
open Std.ExtHashMap
open scoped LeanQbe.T.FC

mutual
/-- Tier-H weakest precondition for the FBIP mutation fragment: identical to `Sem.H.HWp`, adding
the heap-object well-formedness witness `o.Wf` required by byte-level lowering on `.uset`, `.sset`,
`.setTag`, and `.del`. -/
@[expose] public def HWpMut (Δ : HEnv) (rt : BitVec 64) (retTy : LcTy)
    (J : HJEnv) (ρ : HValEnv) (Q : HPost) (X : HXPost) : LcCode → HState → Prop
  | .let_ x ty v k, σ =>
    HVal.wp Δ rt ρ ty v (fun r σ' => HWpMut Δ rt retTy J (ρ.set x ty r) Q X k σ') X σ
  | .jp j ps body k, σ =>
    ∀ (Jj : List Word → HState → Prop),
      (∀ as σ', paramsMatch ps as →
        HWpMut Δ rt retTy (J.set j Jj) (ρ.bindAll ps as) Q X body σ' → Jj as σ') →
      HWpMut Δ rt retTy (J.set j Jj) ρ Q X k σ
  | .jmp j as, σ =>
    match ρ.evalArgsOwn as with
    | some ws => J j ws σ
    | none => False
  | .cases x alts, σ =>
    ∃ tag, σ.casesTag ρ x tag ∧
      HWpMutCtorAlts Δ rt retTy J ρ Q X tag alts (HWpMutDfltAlts Δ rt retTy J ρ Q X alts) σ
  | .ret a, σ =>
    match ρ.evalArgAt a retTy with
    | some w => Q w σ
    | none => False
  | .unreach, σ => X (BitVec.ofNat 64 panicUnreachable) σ
  | .oset x i y k, σ =>
    match ρ.getBV64? x, (ρ.evalArgAt y .tobject).bind Word.toBV64? with
    | some addr, some yv =>
      ∃ (idx : Nat) (hidx : idx < σ.objs.length),
        let o := σ.objs[idx]'hidx
        o.addr = addr ∧ o.tag ≤ 244 ∧ i < o.fields.length ∧
        HWpMut Δ rt retTy J ρ Q X k
          { σ with objs := σ.objs.set idx { o with fields := o.fields.set i yv } }
    | _, _ => False
  | .uset x i y k, σ =>
    match ρ.getBV64? x, ρ.getBV64? y with
    | some addr, some yv =>
      ∃ (idx : Nat) (hidx : idx < σ.objs.length),
        let o := σ.objs[idx]'hidx
        o.Wf ∧ o.addr = addr ∧ o.tag ≤ 244 ∧ o.fields.length ≤ i ∧
        let bOff := 8 * (i - o.fields.length)
        bOff + 8 ≤ o.scalarData.length ∧
        let scal' := writeBytesAt o.scalarData bOff (writeNatLE yv.toNat 8)
        HWpMut Δ rt retTy J ρ Q X k
          { σ with objs := σ.objs.set idx { o with scalarData := scal' } }
    | _, _ => False
  | .sset x n off y ty k, σ =>
    match ρ.getBV64? x, (ρ.evalArgAt (.var y) ty).bind Word.toNat? with
    | some addr, some yNat =>
      ∃ (idx : Nat) (hidx : idx < σ.objs.length),
        let o := σ.objs[idx]'hidx
        o.Wf ∧ o.addr = addr ∧ o.tag ≤ 244 ∧ o.fields.length ≤ n ∧
        let bOff := 8 * (n - o.fields.length) + off
        let nbytes := ty.toTTy.bytes
        bOff + nbytes ≤ o.scalarData.length ∧
        let scal' := writeBytesAt o.scalarData bOff (writeNatLE yNat nbytes)
        HWpMut Δ rt retTy J ρ Q X k
          { σ with objs := σ.objs.set idx { o with scalarData := scal' } }
    | _, _ => False
  | .setTag x cidx k, σ =>
    match ρ.getBV64? x with
    | some addr =>
      ∃ (idx : Nat) (hidx : idx < σ.objs.length),
        let o := σ.objs[idx]'hidx
        o.Wf ∧ o.addr = addr ∧ o.tag ≤ 244 ∧ cidx ≤ 244 ∧
        HWpMut Δ rt retTy J ρ Q X k { σ with objs := σ.objs.set idx { o with tag := cidx } }
    | none => False
  | .inc x n chk k, σ =>
    match ρ.getTypedBV64? x with
    | some (ty, addr) =>
      if !ty.needsRc || n == 0 then HWpMut Δ rt retTy J ρ Q X k σ
      else if (addr &&& 1#64) ≠ 0#64 then
        chk = true ∧ ty = .tobject ∧ HWpMut Δ rt retTy J ρ Q X k σ
      else
        ∃ (idx : Nat) (hidx : idx < σ.objs.length),
          let o := σ.objs[idx]'hidx
          o.addr = addr ∧ o.Wf ∧ (0 < o.rc.toInt → o.rc.toNat + n < 2 ^ 31 - 1) ∧
          let rc' := if 0 < o.rc.toInt then o.rc + BitVec.ofNat 32 n else o.rc
          HWpMut Δ rt retTy J ρ Q X k { σ with objs := σ.objs.set idx (o.withRc rc') }
    | none => False
  | .dec x n chk k, σ =>
    match ρ.getTypedBV64? x with
    | some (ty, addr) => HDecN addr ty chk n (HWpMut Δ rt retTy J ρ Q X k) σ
    | none => False
  | .del x k, σ =>
    match ρ.getBV64? x with
    | some addr =>
      if (addr &&& 1#64) ≠ 0#64 then HWpMut Δ rt retTy J ρ Q X k σ
      else
        ∃ (idx : Nat) (hidx : idx < σ.objs.length),
          (σ.objs[idx]'hidx).Wf ∧ (σ.objs[idx]'hidx).addr = addr ∧
          ∀ st', st'.PreservesMeta σ.st → st'.rem = σ.st.rem → st'.workBuf = σ.st.workBuf →
            HWpMut Δ rt retTy J ρ Q X k { σ with st := st', objs := σ.objs.eraseIdx idx }
    | none => False

/-- Pass 1 of `cases` dispatch for `HWpMut`. -/
@[expose] public def HWpMutCtorAlts (Δ : HEnv) (rt : BitVec 64) (retTy : LcTy)
    (J : HJEnv) (ρ : HValEnv) (Q : HPost) (X : HXPost) (tag : Nat) :
    List (LcPat × LcCode) → (HState → Prop) → HState → Prop
  | [], kDflt, σ => kDflt σ
  | (.ctor ci _, b) :: rest, kDflt, σ =>
    if ci = tag then HWpMut Δ rt retTy J ρ Q X b σ
    else HWpMutCtorAlts Δ rt retTy J ρ Q X tag rest kDflt σ
  | (.dflt, _) :: rest, kDflt, σ => HWpMutCtorAlts Δ rt retTy J ρ Q X tag rest kDflt σ

/-- Pass 2 of `cases` dispatch for `HWpMut`. -/
@[expose] public def HWpMutDfltAlts (Δ : HEnv) (rt : BitVec 64) (retTy : LcTy)
    (J : HJEnv) (ρ : HValEnv) (Q : HPost) (X : HXPost) : List (LcPat × LcCode) → HState → Prop
  | [], _ => False
  | (.dflt, b) :: _, σ => HWpMut Δ rt retTy J ρ Q X b σ
  | (.ctor _ _, _) :: rest, σ => HWpMutDfltAlts Δ rt retTy J ρ Q X rest σ
end

/-- Closed / acyclic Tier-H module correctness for the FBIP mutation fragment. -/
@[expose] public def HModuleMutOk (Δ : HEnv) (m : LcModule) : Prop :=
  ∀ d ∈ m.decls, ∀ rt as σ Q X,
    HInv rt σ → paramsMatch d.params as → Δ d.name as σ Q X →
    HWpMut Δ rt d.retTy HJEnv.empty (HValEnv.empty.bindAll d.params as) Q X d.body σ

/-- Measure-indexed Tier-H module correctness for the FBIP mutation fragment. -/
@[expose] public def HModuleMutOkIdx (Δ : Nat → HEnv) (m : LcModule) : Prop :=
  (∀ k, HEnv.le (Δ k) (Δ (k + 1))) ∧
  ∀ k, ∀ d ∈ m.decls, ∀ rt as σ Q X,
    HInv rt σ → paramsMatch d.params as → Δ k d.name as σ Q X →
    HWpMut (match k with | 0 => HEnv.bot | k' + 1 => Δ k')
      rt d.retTy HJEnv.empty (HValEnv.empty.bindAll d.params as) Q X d.body σ

/-- Body-level simulation interface for `inFirstOrderMut`. -/
@[expose] public def HCodeMutSim (m : LcModule) (env : LEnv) : Prop :=
  ∀ (Δ : HEnv) (Γ : Env) (rt : BitVec 64) (R : Mem 64 → Prop)
    (c : LCtx) (n n' : Nat) (code : LcCode) (e : LExpr)
    (QH : HPost) (XH : HXPost) (QT : Post [c.retTy.toTTy]) (XT : XPost)
    (JH : HJEnv) (ρH : HValEnv) (ρL : Frontend.C0.VEnv) (JL : JEnv)
    (σ : HState) (mem : Mem 64),
    HCallEnvOk m Δ Γ →
    HEnv.RetTyped m Δ →
    code.inFirstOrderMut m.decls (c.jps.map fun p => (p.1, p.2.2)) = true →
    (lowerCode env c code).run n = .ok (e, n') →
    HSimInv Δ rt R c n QH XH QT XT JH ρH ρL JL →
    (∀ lbl, c.loop? = some lbl →
      ∃ d, m.decls.find? (·.name == c.fn) = some d ∧ c.params = d.params.map (·.ty)) →
    HInv rt σ →
    (σ.mem rt ⋆ R) mem →
    HWpMut Δ rt c.retTy JH ρH QH XH code σ →
    LExpr.wp Γ QT XT e ρL JL mem

/-! ## 2. Memory Footprint Store & Reclamation Lemmas for FBIP Operations -/

private theorem tag_ne_special_mut {t : Nat} (ht : t ≤ 244) :
    t ≠ closureTag ∧ t ≠ arrayTag ∧ t ≠ sarrayTag ∧ t ≠ stringTag ∧ t ≠ mpzTag := by
  unfold closureTag arrayTag sarrayTag stringTag mpzTag
  omega

private theorem lcnfObjMem_ctor_eq (o : LcnfObj) (htag : o.tag ≤ 244) :
    lcnfObjMem o =
      (cell64 o.addr o.header ⋆ array64 (o.addr + 8#64) o.fields ⋆
        bytes (o.addr + BitVec.ofNat 64 (8 + 8 * o.fields.length)) o.scalarData ⋆
        region (o.addr + BitVec.ofNat 64 (8 + 8 * o.fields.length + o.scalarData.length))
          (o.csSz - (8 + 8 * o.fields.length + o.scalarData.length))) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := tag_ne_special_mut htag
  simp only [lcnfObjMem, h1, h2, h3, h4, h5, ↓reduceIte]

private theorem array64_split_at :
    ∀ (fs : List (BitVec 64)) (base : BitVec 64) {i : Nat} (hi : i < fs.length),
      array64 base fs =
        (array64 base (fs.take i) ⋆
          cell64 (base + BitVec.ofNat 64 (8 * i)) (fs[i]'hi) ⋆
          array64 (base + BitVec.ofNat 64 (8 * (i + 1))) (fs.drop (i + 1)))
  | [], _, _, hi => by simp at hi
  | f :: fs, base, 0, _ => by
    ext m
    have h0 : base + BitVec.ofNat 64 (8 * 0) = base := by simp
    have h1 : base + BitVec.ofNat 64 (8 * (0 + 1)) = base + 8 := by rfl
    simp only [List.take_zero, List.getElem_cons_zero, List.drop_succ_cons, List.drop_zero,
      array64, h0, h1]
    constructor <;> intro hm <;> exact sep_cast hm (by ac_rfl)
  | f :: fs, base, i + 1, hi => by
    have hi' : i < fs.length := Nat.lt_of_succ_lt_succ hi
    have ih := array64_split_at fs (base + 8) hi'
    have h1 : base + 8 + BitVec.ofNat 64 (8 * i) = base + BitVec.ofNat 64 (8 * (i + 1)) := by
      change base + 8#64 + BitVec.ofNat 64 (8 * i) = base + BitVec.ofNat 64 (8 * (i + 1))
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      congr 2; omega
    have h2 : base + 8 + BitVec.ofNat 64 (8 * (i + 1)) =
        base + BitVec.ofNat 64 (8 * (i + 1 + 1)) := by
      change base + 8#64 + BitVec.ofNat 64 (8 * (i + 1)) = base + BitVec.ofNat 64 (8 * (i + 1 + 1))
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      congr 2; omega
    rw [h1, h2] at ih
    simp only [List.take_succ_cons, List.getElem_cons_succ, List.drop_succ_cons, array64]
    rw [ih]
    ext m
    constructor <;> intro hm <;> exact sep_cast hm (by ac_rfl)

/-- Store a 64-bit pointer/tagged word into object field `i` (`8 + 8 * i`), updating `lcnfObjMem`
from `o` to `{ o with fields := o.fields.set i yv }` (requires zero `o.Wf` assumptions). -/
public theorem lcnfObjMem_store_field {o : LcnfObj} {i : Nat} (yv : BitVec 64)
    {F : Mem 64 → Prop} {m : Mem 64}
    (htag : o.tag ≤ 244) (hi : i < o.fields.length) (hm : (lcnfObjMem o ⋆ F) m) :
    let addr := o.addr + BitVec.ofNat 64 (8 + 8 * i)
    storeOk m i64 addr ∧
      (lcnfObjMem { o with fields := o.fields.set i yv } ⋆ F) (storeMem m i64 addr yv) := by
  intro addr
  have haddrEq : o.addr + 8#64 + BitVec.ofNat 64 (8 * i) = addr := by
    dsimp only [addr]
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  rw [lcnfObjMem_ctor_eq o htag, array64_split_at o.fields (o.addr + 8#64) hi, haddrEq] at hm
  let rest : Mem 64 → Prop :=
    cell64 o.addr o.header ⋆
    array64 (o.addr + 8#64) (o.fields.take i) ⋆
    array64 (o.addr + 8#64 + BitVec.ofNat 64 (8 * (i + 1))) (o.fields.drop (i + 1)) ⋆
    bytes (o.addr + BitVec.ofNat 64 (8 + 8 * o.fields.length)) o.scalarData ⋆
    region (o.addr + BitVec.ofNat 64 (8 + 8 * o.fields.length + o.scalarData.length))
      (o.csSz - (8 + 8 * o.fields.length + o.scalarData.length)) ⋆ F
  have hmFoc : (cell64 addr (o.fields[i]'hi) ⋆ rest) m :=
    sep_cast hm (by dsimp only [rest]; ac_rfl)
  obtain ⟨hok, hmSt⟩ := store_cell64 yv hmFoc
  refine ⟨hok, ?_⟩
  let o' : LcnfObj := { o with fields := o.fields.set i yv }
  have htag' : o'.tag ≤ 244 := htag
  have hlen' : o'.fields.length = o.fields.length := List.length_set
  have hi' : i < o'.fields.length := hlen' ▸ hi
  have hhdr' : o'.header = o.header := rfl
  have htake' : o'.fields.take i = o.fields.take i := by
    apply List.ext_getElem
    · simp [o', List.length_take]
    · intro j hj1 hj2
      have hjlt : j < i := by simp [List.length_take] at hj2; omega
      rw [List.getElem_take, List.getElem_take]
      dsimp only [o']
      exact List.getElem_set_ne (by omega : i ≠ j) _
  have hdrop' : o'.fields.drop (i + 1) = o.fields.drop (i + 1) := by
    apply List.ext_getElem
    · simp [o']
    · intro j hj1 hj2
      rw [List.getElem_drop, List.getElem_drop]
      dsimp only [o']
      exact List.getElem_set_ne (by omega : i ≠ i + 1 + j) _
  have hget' : o'.fields[i]'hi' = yv := by
    dsimp only [o']; exact List.getElem_set_self _
  rw [lcnfObjMem_ctor_eq o' htag', array64_split_at o'.fields (o'.addr + 8#64) hi']
  have haddr' : o'.addr = o.addr := rfl
  rw [haddr', haddrEq, hhdr', hlen', htake', hdrop', hget']
  exact sep_cast hmSt (by dsimp only [rest, o']; ac_rfl)

private theorem bytes_split_three (base : BitVec 64) (bs : List UInt8) (off k : Nat)
    (hoff : off + k ≤ bs.length) (hlen : bs.length ≤ 2 ^ 64) :
    bytes base bs =
      (bytes base (bs.take off) ⋆
        bytes (base + BitVec.ofNat 64 off) ((bs.drop off).take k) ⋆
        bytes (base + BitVec.ofNat 64 (off + k)) (bs.drop (off + k))) := by
  have h1 : bs = bs.take off ++ bs.drop off := (List.take_append_drop off bs).symm
  have h2 : bs.drop off = (bs.drop off).take k ++ (bs.drop off).drop k :=
    (List.take_append_drop k (bs.drop off)).symm
  have hdrop2 : (bs.drop off).drop k = bs.drop (off + k) := by rw [List.drop_drop, Nat.add_comm]
  rw [hdrop2] at h2
  have hlen1 : (bs.take off).length = off := List.length_take_of_le (by omega)
  have hlen2 : ((bs.drop off).take k).length = k := by
    rw [List.length_take, List.length_drop]; omega
  have hfit1 : (bs.take off).length + (bs.drop off).length ≤ 2 ^ 64 := by
    rw [hlen1, List.length_drop]; omega
  have hfit2 : ((bs.drop off).take k).length + (bs.drop (off + k)).length ≤ 2 ^ 64 := by
    rw [hlen2, List.length_drop]; omega
  have ha1 : bytes base bs =
      (bytes base (bs.take off) ⋆ bytes (base + BitVec.ofNat 64 off) (bs.drop off)) := by
    conv => lhs; rw [bytes.eq_1, h1]
    have hap := Mem.At_append_sep (bs.take off) (bs.drop off) base hfit1
    simpa [bytes.eq_1, hlen1] using hap
  have ha2 : bytes (base + BitVec.ofNat 64 off) (bs.drop off) =
      (bytes (base + BitVec.ofNat 64 off) ((bs.drop off).take k) ⋆
        bytes (base + BitVec.ofNat 64 (off + k)) (bs.drop (off + k))) := by
    conv => lhs; rw [bytes.eq_1, h2]
    have hap := Mem.At_append_sep ((bs.drop off).take k) (bs.drop (off + k))
      (base + BitVec.ofNat 64 off) hfit2
    rw [hlen2] at hap
    have had : base + BitVec.ofNat 64 off + BitVec.ofNat 64 k =
        base + BitVec.ofNat 64 (off + k) := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    rw [had] at hap
    simpa only [bytes.eq_1] using hap
  rw [ha1, ha2]
  ext m0; constructor <;> intro hm0 <;> exact sep_cast hm0 (by ac_rfl)

private theorem bytes_reassemble_patch (base : BitVec 64) (bs patch : List UInt8) (off k : Nat)
    (hk : patch.length = k) (hoff : off + k ≤ bs.length) (hlen : bs.length ≤ 2 ^ 64) :
    bytes base (writeBytesAt bs off patch) =
      (bytes base (bs.take off) ⋆
        bytes (base + BitVec.ofNat 64 off) patch ⋆
        bytes (base + BitVec.ofNat 64 (off + k)) (bs.drop (off + k))) := by
  unfold writeBytesAt
  rw [hk]
  have hlen1 : (bs.take off).length = off := List.length_take_of_le (by omega)
  have hfitA : (bs.take off ++ patch).length + (bs.drop (off + k)).length ≤ 2 ^ 64 := by
    simp [hlen1, hk, List.length_drop]; omega
  have hfitB : (bs.take off).length + patch.length ≤ 2 ^ 64 := by
    simp [hlen1, hk]; omega
  have haA : bytes base (bs.take off ++ patch ++ bs.drop (off + k)) =
      (bytes base (bs.take off ++ patch) ⋆
        bytes (base + BitVec.ofNat 64 (off + k)) (bs.drop (off + k))) := by
    rw [bytes.eq_1]
    have hap := Mem.At_append_sep (bs.take off ++ patch) (bs.drop (off + k)) base hfitA
    have hsum : (bs.take off ++ patch).length = off + k := by simp [hlen1, hk]
    rw [hsum] at hap
    simpa only [bytes.eq_1] using hap
  have haB : bytes base (bs.take off ++ patch) =
      (bytes base (bs.take off) ⋆ bytes (base + BitVec.ofNat 64 off) patch) := by
    rw [bytes.eq_1]
    have hap := Mem.At_append_sep (bs.take off) patch base hfitB
    rw [hlen1] at hap
    simpa only [bytes.eq_1] using hap
  rw [haA, haB]

/-- Store an `8/16/32/64`-bit scalar `yv : BitVec w` at byte offset `bOff` inside `o.scalarData`,
updating `lcnfObjMem` to `{ o with scalarData := writeBytesAt o.scalarData bOff ... }`. -/
public theorem lcnfObjMem_store_scalar {o : LcnfObj} {bOff w : Nat} (yv : BitVec w)
    {F : Mem 64 → Prop} {m : Mem 64}
    (hwf : o.Wf) (htag : o.tag ≤ 244)
    (hw : w = 8 ∨ w = 16 ∨ w = 32 ∨ w = 64)
    (hoff : bOff + (Ty.bits w).bytes ≤ o.scalarData.length)
    (hm : (lcnfObjMem o ⋆ F) m) :
    let nb := (Ty.bits w).bytes
    let addr := o.addr + BitVec.ofNat 64 (8 + 8 * o.fields.length + bOff)
    let scal' := writeBytesAt o.scalarData bOff (writeNatLE yv.toNat nb)
    storeOk m (.bits w) addr ∧
      (lcnfObjMem { o with scalarData := scal' } ⋆ F) (storeMem m (.bits w) addr yv) := by
  intro nb addr scal'
  obtain ⟨h1, h2, h3, h4, h5⟩ := tag_ne_special_mut htag
  have hspec := hwf.2.2.2.2.2.2.2.2.2
  simp only [h1, h2, h3, h4, h5, ↓reduceIte] at hspec
  have hlen64 : o.scalarData.length ≤ 2 ^ 64 := by have := hwf.2.2.2.1; omega
  have hwMul : w = 8 * nb := by
    dsimp only [nb]; rcases hw with rfl | rfl | rfl | rfl <;> rfl
  let sbase := o.addr + BitVec.ofNat 64 (8 + 8 * o.fields.length)
  have haddrEq : sbase + BitVec.ofNat 64 bOff = addr := by
    dsimp only [sbase, addr]
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  rw [lcnfObjMem_ctor_eq o htag, bytes_split_three sbase o.scalarData bOff nb hoff hlen64,
    haddrEq] at hm
  -- Convert `(o.scalarData.drop bOff).take nb` into `Int.toBytes nb _`.
  let midSlice := (o.scalarData.drop bOff).take nb
  have hmidLen : midSlice.length = nb := by
    dsimp only [midSlice]; rw [List.length_take, List.length_drop]; omega
  have hmidToBytes : midSlice = Int.toBytes nb (Int.ofBytes midSlice) := by
    rw [← hmidLen, Int.toBytes_ofBytes_all]
  let rest : Mem 64 → Prop :=
    cell64 o.addr o.header ⋆
    array64 (o.addr + 8#64) o.fields ⋆
    bytes sbase (o.scalarData.take bOff) ⋆
    bytes (sbase + BitVec.ofNat 64 (bOff + nb)) (o.scalarData.drop (bOff + nb)) ⋆
    region (o.addr + BitVec.ofNat 64 (8 + 8 * o.fields.length + o.scalarData.length))
      (o.csSz - (8 + 8 * o.fields.length + o.scalarData.length)) ⋆ F
  have hmFoc : (Eq ((Int.toBytes nb (Int.ofBytes midSlice)).At addr) ⋆ rest) m := by
    have h0 : (bytes addr midSlice ⋆ rest) m :=
      sep_cast hm (by dsimp only [rest, midSlice]; ac_rfl)
    rwa [bytes.eq_1, hmidToBytes] at h0
  obtain ⟨hok, hmSt⟩ := store_toBytes_bits (n := w) yv hwMul (by dsimp [nb]; omega) hmFoc
  refine ⟨hok, ?_⟩
  have hpatchEq : Eq ((Int.toBytes nb (yv.toNat : Int)).At addr) =
      bytes (sbase + BitVec.ofNat 64 bOff) (writeNatLE yv.toNat nb) := by
    rw [bytes.eq_1, writeNatLE_eq_toBytes, haddrEq]
  rw [hpatchEq] at hmSt
  have hpatchLen : (writeNatLE yv.toNat nb).length = nb := by
    rw [writeNatLE_eq_toBytes, Int.toBytes_length]
  have hscalLen : scal'.length = o.scalarData.length := by
    dsimp only [scal', writeBytesAt]
    simp only [List.length_append, List.length_take, List.length_drop, hpatchLen]
    omega
  let o' : LcnfObj := { o with scalarData := scal' }
  rw [lcnfObjMem_ctor_eq o' htag]
  have hreasm := bytes_reassemble_patch sbase o.scalarData (writeNatLE yv.toNat nb)
    bOff nb hpatchLen hoff hlen64
  have ho'Addr : o'.addr = o.addr := rfl
  have ho'Hdr : o'.header = o.header := rfl
  have ho'Fs : o'.fields = o.fields := rfl
  have ho'Cs : o'.csSz = o.csSz := rfl
  have ho'Sc : o'.scalarData = scal' := rfl
  rw [ho'Addr, ho'Hdr, ho'Fs, ho'Cs, ho'Sc, hscalLen]
  change (cell64 o.addr o.header ⋆ array64 (o.addr + 8#64) o.fields ⋆
    bytes sbase scal' ⋆
    region (o.addr + BitVec.ofNat 64 (8 + 8 * o.fields.length + o.scalarData.length))
      (o.csSz - (8 + 8 * o.fields.length + o.scalarData.length)) ⋆ F)
    (storeMem m (.bits w) addr yv)
  rw [hreasm]
  exact sep_cast hmSt (by dsimp only [rest]; ac_rfl)

private theorem toBytes8_setTag_eq (o : LcnfObj) (cidx : Nat)
    (hwf : o.Wf) (hcidx : cidx ≤ 244) :
    Int.toBytes 8 (({ o with tag := cidx } : LcnfObj).header.toNat : Int) =
      (Int.toBytes 8 (o.header.toNat : Int)).take 7 ++ [UInt8.ofNat cidx] := by
  have hcs : o.csSz < 65536 := hwf.2.2.2.1
  have hoth : o.other < 256 := hwf.2.2.2.2.1
  have htagLt : o.tag < 256 := hwf.2.2.2.2.2.1
  have hcidxLt : cidx < 256 := by omega
  let low : BitVec 64 :=
    BitVec.ofNat 64 o.rc.toNat |||
    (BitVec.ofNat 64 o.csSz <<< 32) |||
    (BitVec.ofNat 64 o.other <<< 48)
  have hlowMask : (low &&& 0x00ffffffffffffff#64) = low := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi64
    rw [BitVec.getLsbD_and, BitVec.getLsbD_ofNat,
      show (0x00ffffffffffffff : Nat) = 2 ^ 56 - 1 by decide, Nat.testBit_two_pow_sub_one]
    by_cases h56 : i < 56
    · simp [hi64, h56]
    · have hbit : low.getLsbD i = false := by
        dsimp only [low]
        simp only [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ofNat,
          hi64, decide_true, Bool.true_and, Bool.or_eq_false_iff, Bool.and_eq_false_iff]
        refine ⟨⟨?_, ?_⟩, ?_⟩
        · exact Nat.testBit_lt_two_pow
            (Nat.lt_of_lt_of_le o.rc.isLt (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)))
        · right; right
          exact Nat.testBit_lt_two_pow
            (Nat.lt_of_lt_of_le (show o.csSz < 2 ^ 16 from hcs)
              (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)))
        · right; right
          exact Nat.testBit_lt_two_pow
            (Nat.lt_of_lt_of_le (show o.other < 2 ^ 8 from hoth)
              (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)))
      simp only [hi64, h56, decide_true, decide_false, Bool.and_false]
      exact hbit.symm
  have hlowLt : low.toNat < 2 ^ 56 := by
    have hm := congrArg BitVec.toNat hlowMask
    rw [BitVec.toNat_and, show (0x00ffffffffffffff#64).toNat = 2 ^ 56 - 1 by decide,
      Nat.and_two_pow_sub_one_eq_mod] at hm
    rw [← hm]
    exact Nat.mod_lt _ (by decide)
  have hhdrVal : ∀ t : Nat, t < 256 →
      (low ||| (BitVec.ofNat 64 t <<< 56)).toNat = low.toNat + t * 2 ^ 56 := by
    intro t ht
    have hshNat : (BitVec.ofNat 64 t <<< 56).toNat = t * 2 ^ 56 := by
      rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : t < 2 ^ 64),
        Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega : t * 2 ^ 56 < 2 ^ 64)]
    have hand0 : (low &&& (BitVec.ofNat 64 t <<< 56)) = 0#64 := by
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero, Bool.and_eq_false_iff]
      by_cases h56 : i < 56
      · right
        simp [BitVec.getLsbD_shiftLeft, show ¬(56 ≤ i) by omega]
      · left
        rw [BitVec.getLsbD]
        exact Nat.testBit_lt_two_pow
          (Nat.lt_of_lt_of_le hlowLt (Nat.pow_le_pow_right (by decide) (by omega)))
    have haddEq : low + (BitVec.ofNat 64 t <<< 56) = low ||| (BitVec.ofNat 64 t <<< 56) :=
      BitVec.add_eq_or_of_and_eq_zero low (BitVec.ofNat 64 t <<< 56) hand0
    rw [← haddEq, BitVec.toNat_add, hshNat,
      Nat.mod_eq_of_lt (by omega : low.toNat + t * 2 ^ 56 < 2 ^ 64)]
  have hoHdr : o.header.toNat = low.toNat + o.tag * 2 ^ 56 := hhdrVal o.tag htagLt
  have hnHdr : ({ o with tag := cidx } : LcnfObj).header.toNat = low.toNat + cidx * 2 ^ 56 :=
    hhdrVal cidx hcidxLt
  have hdecomp : ∀ (t : Nat), t < 256 →
      Int.toBytes 8 ((low.toNat + t * 2 ^ 56 : Nat) : Int) =
        Int.toBytes 7 (low.toNat : Int) ++ [UInt8.ofNat t] := by
    intro t ht
    have hstep : ∀ (k : Nat) (x : Nat),
        x < 2 ^ (8 * k) →
        Int.toBytes (k + 1) ((x + t * 2 ^ (8 * k) : Nat) : Int) =
          Int.toBytes k (x : Int) ++ [UInt8.ofNat t] := by
      intro k
      induction k with
      | zero =>
        intro x hx
        have hx0 : x = 0 := by simp at hx; omega
        subst hx0
        rw [Nat.mul_zero, Nat.pow_zero, Nat.mul_one, Nat.zero_add]
        rw [← writeNatLE_eq_toBytes, writeNatLE.eq_2, writeNatLE.eq_1, Int.toBytes.eq_1,
          List.nil_append, Nat.zero_add, Nat.mod_eq_of_lt ht]
      | succ k' ih =>
        intro x hx
        conv => lhs; rw [Int.toBytes.eq_2]
        conv => rhs; arg 1; rw [Int.toBytes.eq_2]
        simp only [List.cons_append, List.cons.injEq]
        have hpow : 2 ^ (8 * (k' + 1)) = 256 * 2 ^ (8 * k') := by
          rw [show 8 * (k' + 1) = 8 + 8 * k' by omega, Nat.pow_add]
        have hmod : (x + t * 2 ^ (8 * (k' + 1))) % 256 = x % 256 := by
          rw [hpow, ← Nat.mul_assoc, Nat.mul_comm t 256, Nat.mul_assoc]
          exact Nat.add_mul_mod_self_left x 256 (t * 2 ^ (8 * k'))
        have hdiv : (x + t * 2 ^ (8 * (k' + 1))) / 256 = x / 256 + t * 2 ^ (8 * k') := by
          rw [hpow, ← Nat.mul_assoc, Nat.mul_comm t 256, Nat.mul_assoc]
          exact Nat.add_mul_div_left x (t * 2 ^ (8 * k')) (by decide : 0 < 256)
        constructor
        · simp only [Int.take, show (2 ^ 8 : Int) = 256 by decide]
          have hm1 : ((x + t * 2 ^ (8 * (k' + 1)) : Nat) : Int) % 256 =
              (((x + t * 2 ^ (8 * (k' + 1))) % 256 : Nat) : Int) := by omega
          have hm2 : (x : Int) % 256 = ((x % 256 : Nat) : Int) := by omega
          rw [hm1, hm2, hmod]
        · have hd1 : ((x + t * 2 ^ (8 * (k' + 1)) : Nat) : Int) / 256 =
              (((x + t * 2 ^ (8 * (k' + 1))) / 256 : Nat) : Int) := by omega
          have hd2 : (x : Int) / 256 = ((x / 256 : Nat) : Int) := by omega
          rw [hd1, hd2, hdiv]
          exact ih (x / 256) (by rw [hpow] at hx; omega)
    exact hstep 7 low.toNat hlowLt
  rw [hoHdr, hnHdr, hdecomp o.tag htagLt, hdecomp cidx hcidxLt]
  have hlen7 : (Int.toBytes 7 (low.toNat : Int)).length = 7 := Int.toBytes_length 7 _
  rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]

/-- Store an 8-bit tag byte `cidx ≤ 244` at `o.addr + 7#64`, updating `lcnfObjMem` from `o` to
`{ o with tag := cidx }`. -/
public theorem lcnfObjMem_store_i8_tag {o : LcnfObj} {cidx : Nat}
    {F : Mem 64 → Prop} {m : Mem 64}
    (hwf : o.Wf) (htag : o.tag ≤ 244) (hcidx : cidx ≤ 244)
    (hm : (lcnfObjMem o ⋆ F) m) :
    let addr := o.addr + 7#64
    storeOk m i8 addr ∧
      (lcnfObjMem { o with tag := cidx } ⋆ F) (storeMem m i8 addr (BitVec.ofNat 8 cidx)) := by
  intro addr
  rw [lcnfObjMem_ctor_eq o htag] at hm
  let bs0 := Int.toBytes 8 (o.header.toNat : Int)
  have hbs0Len : bs0.length = 8 := Int.toBytes_length 8 _
  have hcell0 : cell64 o.addr o.header = bytes o.addr bs0 := by
    rw [bytes.eq_1, cell64_eq_word8]; rfl
  rw [hcell0, bytes_split_three o.addr bs0 7 1 (by omega) (by omega)] at hm
  let midSlice := (bs0.drop 7).take 1
  have hmidLen : midSlice.length = 1 := by
    dsimp only [midSlice]; rw [List.length_take, List.length_drop]; omega
  have hmidTo : midSlice = Int.toBytes 1 (Int.ofBytes midSlice) := by
    rw [← hmidLen, Int.toBytes_ofBytes_all]
  let rest : Mem 64 → Prop :=
    bytes o.addr (bs0.take 7) ⋆
    bytes (o.addr + 8#64) (bs0.drop 8) ⋆
    array64 (o.addr + 8#64) o.fields ⋆
    bytes (o.addr + BitVec.ofNat 64 (8 + 8 * o.fields.length)) o.scalarData ⋆
    region (o.addr + BitVec.ofNat 64 (8 + 8 * o.fields.length + o.scalarData.length))
      (o.csSz - (8 + 8 * o.fields.length + o.scalarData.length)) ⋆ F
  have hmFoc : (Eq ((Int.toBytes 1 (Int.ofBytes midSlice)).At addr) ⋆ rest) m := by
    have h0 : (bytes addr midSlice ⋆ rest) m :=
      sep_cast hm (by dsimp only [rest, midSlice, addr]; ac_rfl)
    rwa [bytes.eq_1, hmidTo] at h0
  obtain ⟨hok, hmSt⟩ := store_toBytes_bits (n := 8) (BitVec.ofNat 8 cidx) rfl (by decide) hmFoc
  refine ⟨hok, ?_⟩
  let o' : LcnfObj := { o with tag := cidx }
  rw [lcnfObjMem_ctor_eq o' hcidx]
  have hbvNat : (BitVec.ofNat 8 cidx).toNat = cidx :=
    Nat.mod_eq_of_lt (by omega : cidx < 256)
  have hto1 : Int.toBytes 1 ((BitVec.ofNat 8 cidx).toNat : Int) = [UInt8.ofNat cidx] := by
    rw [hbvNat, ← writeNatLE_eq_toBytes, writeNatLE.eq_2, writeNatLE.eq_1]
    simp [Nat.mod_eq_of_lt (by omega : cidx < 256)]
  change (Eq ((Int.toBytes 1 ((BitVec.ofNat 8 cidx).toNat : Int)).At addr) ⋆ rest)
    (storeMem m (Ty.bits 8) addr (BitVec.ofNat 8 cidx)) at hmSt
  rw [hto1, ← bytes.eq_1] at hmSt
  have hdrop8 : bs0.drop 8 = [] := List.drop_eq_nil_of_le (by omega)
  have hcell' : cell64 o'.addr o'.header =
      (bytes o.addr (bs0.take 7) ⋆ bytes addr [UInt8.ofNat cidx] ⋆
        bytes (o.addr + 8#64) (bs0.drop 8)) := by
    have hc1 : cell64 o'.addr o'.header =
        bytes o.addr (Int.toBytes 8 (o'.header.toNat : Int)) := by
      rw [bytes.eq_1, cell64_eq_word8]; rfl
    have hwEq : writeBytesAt bs0 7 [UInt8.ofNat cidx] =
        bs0.take 7 ++ [UInt8.ofNat cidx] := by
      simp [writeBytesAt, hdrop8]
    rw [hc1, toBytes8_setTag_eq o cidx hwf hcidx, ← hwEq]
    exact bytes_reassemble_patch o.addr bs0 [UInt8.ofNat cidx] 7 1 rfl (by omega) (by omega)
  rw [hcell']
  dsimp only [rest] at hmSt
  exact sep_cast hmSt (by dsimp only [o']; ac_rfl)

/-! ## 3. Monotonicity & Stepwise Simulation for FBIP Operations -/

private theorem lowerIsShared_mono {c : LCtx} {x : Nat} {k : LArg → LM LExpr}
    (hk : ∀ r, LMMono (k r)) :
    LMMono (do
      let p ← c.var x
      loadAt i32 p.1 0 fun rc => cmpOp .ne 32 rc (imm 32 1) fun b => boolToU8 b k) :=
  bind_mono (var_mono c x) fun _ => loadAt_mono fun _ => cmpOp_mono fun _ => boolToU8_mono hk

private theorem lowerValMut_mono {m : LcModule} {env : LEnv}
    (_hndNames : symsNodup (m.decls.map (·.name)) = true)
    (hnoConst : ∀ d ∈ m.decls, !(d.params.isEmpty && !d.retTy.isScalar) = true)
    (henv : LEnvOk m env)
    (c : LCtx) (ty : LcTy) (v : LcVal)
    (hv : v.inFirstOrderMut m.decls ty = true)
    {k : LArg → LM LExpr} (hk : ∀ r, LMMono (k r)) :
    LMMono (lowerVal env c ty v k) := by
  cases v with
  | isShared x =>
    unfold lowerVal
    exact lowerIsShared_mono hk
  | _ =>
    dsimp only [LcVal.inFirstOrderMut] at hv
    exact lowerVal_mono_core hnoConst henv c ty _ hv hk

private theorem inFirstOrderMut_of_mem_alts {decls : List LcDecl}
    {jps : List (Nat × List LcTy)} {alts : List (LcPat × LcCode)}
    (h : LcAlts.inFirstOrderMut decls jps alts = true) :
    ∀ p ∈ alts, (∀ ci nm, p.1 = .ctor ci nm → ci < 256) ∧ p.2.inFirstOrderMut decls jps = true := by
  induction alts with
  | nil => intro _ hp; cases hp
  | cons a rest ih =>
    dsimp only [LcAlts.inFirstOrderMut] at h
    simp only [Bool.and_eq_true] at h
    intro p hp
    rcases List.mem_cons.mp hp with rfl | hrest
    · refine ⟨fun ci nm hp1 => ?_, h.1.2⟩
      rw [hp1] at h
      exact of_decide_eq_true h.1.1
    · exact ih h.2 p hrest

mutual
private theorem lowerCodeMut_mono {m : LcModule} {env : LEnv}
    (hfrag : m.inFirstOrderMutFragment = true) (henv : LEnvOk m env) :
    ∀ (code : LcCode) (c : LCtx),
      code.inFirstOrderMut m.decls (c.jps.map fun p => (p.1, p.2.2)) = true →
      LMMono (lowerCode env c code)
  | .let_ x ty v k, c, hc => by
    dsimp only [LcCode.inFirstOrderMut] at hc; rw [Bool.and_eq_true] at hc
    dsimp only [lowerCode]
    cases hst : selfTailJump? c (.let_ x ty v k) with
    | some jump =>
      dsimp only [selfTailJump?] at hst
      cases v with
      | fap f as =>
        cases hcl : c.loop? with
        | none => rw [hcl] at hst; cases hst
        | some lbl =>
          rw [hcl] at hst; dsimp only at hst
          by_cases hself : isSelfTail c.fn c.params.length (.let_ x ty (.fap f as) k) = true
          · rw [ite_eq_left hself] at hst
            injection hst with hj; subst hj
            exact bind_mono (mapM_mono _ fun _ _ => argAt_mono _ _ _) fun _ => pure_mono _
          · rw [ite_eq_right hself] at hst; cases hst
      | _ => cases hcl : c.loop? <;> (rw [hcl] at hst; cases hst)
    | none =>
      have hfrag' := hfrag
      simp only [LcModule.inFirstOrderMutFragment, Bool.and_eq_true, List.all_eq_true] at hfrag'
      have hnoConst : ∀ d ∈ m.decls, !(d.params.isEmpty && !d.retTy.isScalar) = true := by
        intro d hd
        have hd0 := hfrag'.2 d hd
        simp only [LcDecl.inFirstOrderMut, Bool.and_eq_true] at hd0
        exact hd0.1.1.2
      exact lowerValMut_mono hfrag'.1.1 hnoConst henv c ty v hc.1
        (fun r => lowerCodeMut_mono hfrag henv k (c.bind x r ty) hc.2)
  | .jp j ps body k, c, hc => by
    dsimp only [LcCode.inFirstOrderMut] at hc; rw [Bool.and_eq_true] at hc
    dsimp only [lowerCode]
    refine bind_mono fresh_mono fun lbl =>
      bind_mono (mapM_mono ps fun p _ => freshVar_mono p.ty.toTTy) fun pvs => ?_
    let c' : LCtx := { c with jps := (j, lbl, ps.map (·.ty)) :: c.jps }
    have hcb : body.inFirstOrderMut m.decls
        ((c'.bindAll ps (pvs.map vArg)).jps.map fun p => (p.1, p.2.2)) = true := by
      rw [bindAll_jps]; exact hc.1
    have hck : k.inFirstOrderMut m.decls (c'.jps.map fun p => (p.1, p.2.2)) = true := hc.2
    exact bind_mono (lowerCodeMut_mono hfrag henv body _ hcb) fun _ =>
      bind_mono (lowerCodeMut_mono hfrag henv k c' hck) fun _ => pure_mono _
  | .jmp j as, c, _ => by
    dsimp only [lowerCode]
    cases c.jps.lookup j with
    | none => exact lfail_mono
    | some pair =>
      rcases pair with ⟨lbl, ts⟩
      dsimp only
      split
      · exact lfail_mono
      · exact bind_mono (mapM_mono _ fun _ _ => argAt_mono _ _ _) fun _ => pure_mono _
  | .cases x alts, c, hc => by
    dsimp only [LcCode.inFirstOrderMut] at hc
    dsimp only [lowerCode]; rw [lowerAlts_eq_map]
    refine lowerCases_mono c x (alts.map fun p => (p.1, lowerCode env c p.2)) ?_
    intro p hp
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hp
    exact lowerAltsMut_mono hfrag henv alts c hc a ha
  | .ret a, c, _ => by
    dsimp only [lowerCode]
    exact bind_mono (argAt_mono c a c.retTy) fun _ => pure_mono _
  | .unreach, _, _ => by
    dsimp only [lowerCode]
    exact pure_mono _
  | .oset x _ y k, c, hc => by
    dsimp only [LcCode.inFirstOrderMut] at hc
    dsimp only [lowerCode]
    exact bind_mono (var_mono c x) fun _ =>
      bind_mono (argAt_mono c y .tobject) fun _ =>
        storeAt_mono (lowerCodeMut_mono hfrag henv k c hc)
  | .uset x _ y k, c, hc => by
    dsimp only [LcCode.inFirstOrderMut] at hc
    dsimp only [lowerCode]
    exact bind_mono (var_mono c y) fun _ =>
      bind_mono (var_mono c x) fun _ =>
        storeAt_mono (lowerCodeMut_mono hfrag henv k c hc)
  | .sset x _ _ y ty k, c, hc => by
    dsimp only [LcCode.inFirstOrderMut] at hc; rw [Bool.and_eq_true] at hc
    dsimp only [lowerCode]
    exact bind_mono (argAt_mono c (.var y) ty) fun _ =>
      bind_mono (var_mono c x) fun _ =>
        storeAt_mono (lowerCodeMut_mono hfrag henv k c hc.2)
  | .setTag x _ k, c, hc => by
    dsimp only [LcCode.inFirstOrderMut] at hc; rw [Bool.and_eq_true] at hc
    dsimp only [lowerCode]
    exact bind_mono (var_mono c x) fun _ =>
      storeAt_mono (lowerCodeMut_mono hfrag henv k c hc.2)
  | .inc x _ _ k, c, hc => by
    dsimp only [LcCode.inFirstOrderMut] at hc
    dsimp only [lowerCode]
    exact bind_mono (var_mono c x) fun _ =>
      emitInc_mono (lowerCodeMut_mono hfrag henv k c hc)
  | .dec x cnt _ k, c, hc => by
    dsimp only [LcCode.inFirstOrderMut] at hc
    dsimp only [lowerCode]
    exact bind_mono (var_mono c x) fun _ =>
      emitDec_mono (lowerCodeMut_mono hfrag henv k c hc) cnt
  | .del x k, c, hc => by
    dsimp only [LcCode.inFirstOrderMut] at hc
    dsimp only [lowerCode]
    exact bind_mono (var_mono c x) fun _ =>
      call0_mono (lowerCodeMut_mono hfrag henv k c hc)

private theorem lowerAltsMut_mono {m : LcModule} {env : LEnv}
    (hfrag : m.inFirstOrderMutFragment = true) (henv : LEnvOk m env) :
    ∀ (alts : List (LcPat × LcCode)) (c : LCtx),
      LcAlts.inFirstOrderMut m.decls (c.jps.map fun p => (p.1, p.2.2)) alts = true →
      ∀ a ∈ alts, LMMono (lowerCode env c a.2)
  | [], _, _, _, ha => by cases ha
  | (_, b) :: rest, c, hc, a, ha => by
    dsimp only [LcAlts.inFirstOrderMut] at hc; simp only [Bool.and_eq_true] at hc
    rcases List.mem_cons.mp ha with rfl | hrest
    · exact lowerCodeMut_mono hfrag henv b c hc.1.2
    · exact lowerAltsMut_mono hfrag henv rest c hc.2 a hrest
end

/-- Value simulation for `LcVal.inFirstOrderMut` (extending `lowerVal_sound_core` with
`LcVal.isShared`). -/
private theorem lowerValMut_sound {m : LcModule} {env : LEnv} {Δ : HEnv} {Γ : Env}
    {rt : BitVec 64} {R : Mem 64 → Prop}
    {c : LCtx} {ty : LcTy} {v : LcVal}
    {k : LArg → LM LExpr} {n n' : Nat} {e : LExpr}
    {QH : HPost} {XH : HXPost} {QT : Post [c.retTy.toTTy]} {XT : XPost}
    {JH : HJEnv} {ρH : HValEnv} {ρL : Frontend.C0.VEnv} {JL : JEnv}
    {σ : HState} {mem : Mem 64} {K : HPost} {X : HXPost}
    (hfrag : m.inFirstOrderMutFragment = true)
    (henv : LEnvOk m env)
    (hΓ : HCallEnvOk m Δ Γ) (hret : HEnv.RetTyped m Δ)
    (hval : LcVal.inFirstOrderMut m.decls ty v = true)
    (hrun : (lowerVal env c ty v k).run n = .ok (e, n'))
    (hkMono : ∀ r, LMMono (k r))
    (hsim : HSimInv Δ rt R c n QH XH QT XT JH ρH ρL JL)
    (hinv : HInv rt σ) (hm : (σ.mem rt ⋆ R) mem)
    (hX : HXPostRel rt R X XT)
    (hwp : HVal.wp Δ rt ρH ty v K X σ)
    (hk : ∀ (r : LArg) (ek : LExpr) (ρ' : Frontend.C0.VEnv) (J' : JEnv)
        (nr nk : Nat) (w : Word) (σ' : HState) (m' : Mem 64),
      n ≤ nr → (k r).run nr = .ok (ek, nk) → argIdsBelow r nr →
      VEnvAgreeBelow n ρ' ρL → JEnvAgreeBelow n J' JL →
      (hw : w.1 = ty.toTTy) → LArg.eval ρ' ty.toTTy r = some (hw ▸ w.2) →
      HInv rt σ' → (σ'.mem rt ⋆ R) m' → K w σ' →
      LExpr.wp Γ QT XT ek ρ' J' m') :
    LExpr.wp Γ QT XT e ρL JL mem := by
  cases v with
  | isShared x =>
    have htyEq : ty = .uint8 := by
      dsimp only [LcVal.inFirstOrderMut] at hval
      cases ty <;> first | rfl | cases hval
    subst htyEq
    unfold lowerVal at hrun
    dsimp only at hrun
    rw [lm_bind_run] at hrun
    rcases hrun with ⟨⟨xa, xt⟩, n1, hvar, hrest⟩
    obtain ⟨hn1, hluVar⟩ := ctxVar_run_eq hvar
    subst n1
    dsimp only [HVal.wp] at hwp
    cases hgbv : ρH.getBV64? x with
    | none => rw [hgbv] at hwp; exact False.elim hwp
    | some addr =>
      rw [hgbv] at hwp; dsimp only at hwp
      rcases hwp with ⟨o, hoMem, haddrO, hK⟩
      obtain ⟨la, xt0, hlu0, _, hEvLa⟩ := hsim.varRel.getBV64? hgbv
      rw [hlu0] at hluVar
      injection hluVar with hpair
      have hxaEq : xa = la := (congrArg Prod.fst hpair).symm
      subst hxaEq
      have hxaId : argIdsBelow xa n := ctxIdsBelow_lookup_var hsim.idsOk hlu0
      obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hoMem
      obtain ⟨F, hmObj⟩ := hmem_focus_obj hidx hm
      have hload : loadVal mem i32 (addr + BitVec.ofNat 64 0) = some σ.objs[idx].rc := by
        have h0 := lcnfObjMem_load_i32_rc hmObj
        rw [haddrO] at h0
        simpa using h0
      refine lm_loadAt_wp hrest hEvLa hxaId hload ?_
      intro rcArg ek1 ρ1 n2 hn2 hek1 _ hagr1 hrcEv
      refine cmpOp_wp hek1 hrcEv (LArg.eval_imm_self ρ1 i32 1#32) ?_
      intro bArg ek2 ρ2 hek2 _ hagr2 hbEv
      have hneEval : CmpOp.evalBits .ne σ.objs[idx].rc 1#32 = decide (σ.objs[idx].rc ≠ 1#32) := rfl
      rw [hneEval] at hbEv
      refine boolToU8_wp hek2 hbEv ?_
      intro rArg ek3 ρ3 hek3 hrId hagr3 hrEv
      have hagrAll : VEnvAgreeBelow n ρ3 ρL :=
        ((hagr3.mono (by omega : n ≤ n2 + 1)).trans
          ((hagr2.mono (by omega : n ≤ n2)).trans hagr1))
      have hresEq : (if decide (σ.objs[idx].rc ≠ 1#32) = true then (1#8 : BitVec 8) else 0#8) =
          (if σ.objs[idx].rc ≠ 1#32 then 1#8 else 0#8) := by
        by_cases hne : σ.objs[idx].rc ≠ 1#32 <;> simp [hne]
      rw [hresEq] at hrEv
      exact hk rArg ek3 ρ3 JL (n2 + 2) n'
        (Word.i8 (if σ.objs[idx].rc ≠ 1#32 then 1#8 else 0#8))
        σ mem (by omega) hek3 hrId hagrAll (fun _ _ _ => rfl) (Eq.refl i8) hrEv hinv hm hK
  | _ =>
    dsimp only [LcVal.inFirstOrderMut] at hval
    simp only [LcModule.inFirstOrderMutFragment, Bool.and_eq_true, List.all_eq_true] at hfrag
    have hnoConst : ∀ d ∈ m.decls, !(d.params.isEmpty && !d.retTy.isScalar) = true := by
      intro d hd
      have hd0 := hfrag.2 d hd
      simp only [LcDecl.inFirstOrderMut, Bool.and_eq_true] at hd0
      exact hd0.1.1.2
    exact lowerVal_sound_core hfrag.1.1 hnoConst henv hΓ hret hval hrun hkMono
      hsim hinv hm hX hwp hk

private theorem evalArgAt_tobject_spec {c : LCtx} {ρH : HValEnv} {ρL : Frontend.C0.VEnv}
    {n : Nat} (hids : ctxIdsBelow c n) (hvr : VarRel c ρH ρL)
    {y : LcArg} {yv : BitVec 64}
    (hev : (ρH.evalArgAt y .tobject).bind Word.toBV64? = some yv)
    {ya : LArg} {n1 : Nat} (hrun : (argAt c y .tobject).run n = .ok (ya, n1)) :
    n1 = n ∧ argIdsBelow ya n ∧ LArg.eval ρL i64 ya = some yv := by
  have hyOk : argsOkForTys [y] [.tobject] = true := by
    cases y <;> rfl
  have hevOwn : ∃ ws, ρH.evalArgsOwn [y] = some ws ∧ ws = [Word.i64 yv] := by
    cases y with
    | erased =>
      dsimp only [HValEnv.evalArgAt, LcTy.toTTy, LcTy.width, LcTy.isScalar,
        Option.bind, Word.toBV64?] at hev
      injection hev with hev'
      subst hev'
      exact ⟨[Word.i64 1#64], rfl, rfl⟩
    | var yid =>
      dsimp only [HValEnv.evalArgAt] at hev
      cases hρy : ρH yid with
      | none => simp [hρy] at hev
      | some p =>
        rcases p with ⟨yty, w⟩
        simp only [hρy] at hev
        split at hev
        · rename_i htyEq
          rcases w with ⟨wt, wv⟩
          dsimp only at htyEq
          change wt = i64 at htyEq
          subst htyEq
          dsimp only [Option.bind, Word.toBV64?] at hev
          injection hev with hev'
          subst hev'
          exact ⟨[⟨i64, wv⟩], by simp [HValEnv.evalArgsOwn, HValEnv.evalArgOwn, hρy], rfl⟩
        · cases hev
  obtain ⟨ws, hwsEv, rfl⟩ := hevOwn
  have hmap : ([ (y, LcTy.tobject) ].mapM (fun (a, t) => argAt c a t)).run n =
      .ok ([ya], n1) := by
    simp only [List.mapM_cons, List.mapM_nil, lm_bind_run]
    exact ⟨ya, n1, hrun, [], n1, rfl, rfl⟩
  obtain ⟨rfl, hlt, xs, hevL, hwords⟩ := mapM_argAt_tys_spec hyOk hwsEv hids hvr hmap
  rcases xs with ⟨v0, ⟨⟩⟩
  change ([⟨i64, v0⟩] : List Word) = [⟨i64, yv⟩] at hwords
  change evalArgs ρL [i64] [ya] = some (v0, ()) at hevL
  injection hwords with hw0
  injection hw0 with _ hvEq
  rw [hvEq, evalArgs.eq_2, evalArgs.eq_1] at hevL
  cases hyaEv : LArg.eval ρL i64 ya with
  | none => simp [hyaEv] at hevL
  | some val =>
    rw [hyaEv] at hevL
    injection hevL with hp
    injection hp with hvalEq _
    subst hvalEq
    exact ⟨rfl, hlt ya List.mem_cons_self, rfl⟩

private theorem heap_replace_at_idx {rt : BitVec 64} {σ : HState} {R : Mem 64 → Prop}
    {idx : Nat} (hidx : idx < σ.objs.length) (o' : LcnfObj) {m' : Mem 64}
    (hmSt : (lcnfObjMem o' ⋆
      (bigNumRtInv rt σ.st σ.scr σ.scrLimbs ⋆
        (lcnfHeap (σ.objs.take idx) ⋆ lcnfHeap (σ.objs.drop (idx + 1))) ⋆ R)) m') :
    (({ σ with objs := σ.objs.set idx o' } : HState).mem rt ⋆ R) m' := by
  rw [HState.mem.eq_1]
  dsimp only
  rw [lcnfHeap_set σ.objs hidx o']
  exact sep_cast hmSt (by ac_rfl)

private theorem lowerOset_step {Γ : Env} {rt : BitVec 64} {R : Mem 64 → Prop}
    {c : LCtx} {x i : Nat} {y : LcArg} {k : LcCode} {env : LEnv}
    {n n' : Nat} {e : LExpr} {Δ : HEnv}
    {QH : HPost} {XH : HXPost} {QT : Post [c.retTy.toTTy]} {XT : XPost}
    {JH : HJEnv} {ρH : HValEnv} {ρL : Frontend.C0.VEnv} {JL : JEnv}
    {σ : HState} {mem : Mem 64}
    (hrun : (lowerCode env c (.oset x i y k)).run n = .ok (e, n'))
    (hsim : HSimInv Δ rt R c n QH XH QT XT JH ρH ρL JL)
    (hinv : HInv rt σ) (hm : (σ.mem rt ⋆ R) mem)
    (hwp : HWpMut Δ rt c.retTy JH ρH QH XH (.oset x i y k) σ)
    (hk : ∀ (ek : LExpr) (ρ' : Frontend.C0.VEnv) (nr : Nat) (σ' : HState) (m' : Mem 64),
      n ≤ nr → (lowerCode env c k).run nr = .ok (ek, n') → VEnvAgreeBelow n ρ' ρL →
      HInv rt σ' → (σ'.mem rt ⋆ R) m' → HWpMut Δ rt c.retTy JH ρH QH XH k σ' →
      LExpr.wp Γ QT XT ek ρ' JL m') :
    LExpr.wp Γ QT XT e ρL JL mem := by
  dsimp only [lowerCode] at hrun
  dsimp only [HWpMut] at hwp
  cases hgx : ρH.getBV64? x with
  | none => rw [hgx] at hwp; exact False.elim hwp
  | some addr =>
    cases hgy : (ρH.evalArgAt y .tobject).bind Word.toBV64? with
    | none => rw [hgx, hgy] at hwp; exact False.elim hwp
    | some yv =>
      rw [hgx, hgy] at hwp; dsimp only at hwp
      rcases hwp with ⟨idx, hidx, haddr, htag, hi, hwpK⟩
      obtain ⟨la, _, hluX, _, hEvX⟩ := hsim.varRel.getBV64? hgx
      have hxaId : argIdsBelow la n := ctxIdsBelow_lookup_var hsim.idsOk hluX
      rw [lm_bind_run] at hrun
      rcases hrun with ⟨⟨xa, _⟩, n1, hvarX, hrest⟩
      obtain ⟨hn1, hluX2⟩ := ctxVar_run_eq hvarX
      subst n1
      rw [hluX] at hluX2
      injection hluX2 with hpair
      have hxaEq : xa = la := (congrArg Prod.fst hpair).symm
      subst hxaEq
      rw [lm_bind_run] at hrest
      rcases hrest with ⟨ya, n2, hyaRun, hstRun⟩
      obtain ⟨hn2, hyaId, hEvY⟩ := evalArgAt_tobject_spec hsim.idsOk hsim.varRel hgy hyaRun
      subst n2
      let o := σ.objs[idx]'hidx
      let o' : LcnfObj := { o with fields := o.fields.set i yv }
      let frame : Mem 64 → Prop :=
        bigNumRtInv rt σ.st σ.scr σ.scrLimbs ⋆
          (lcnfHeap (σ.objs.take idx) ⋆ lcnfHeap (σ.objs.drop (idx + 1))) ⋆ R
      have hmObj : (lcnfObjMem o ⋆ frame) mem := by
        rw [HState.mem.eq_1, lcnfHeap_focus σ.objs hidx] at hm
        exact sep_cast hm (by dsimp only [frame, o]; ac_rfl)
      obtain ⟨hok, hmSt⟩ := lcnfObjMem_store_field yv htag hi hmObj
      rw [← haddr] at hEvX
      refine storeAt_wp hstRun hEvY hyaId hEvX hxaId hok ?_
      intro ek ρ' nr hnr hek hagr
      exact hk ek ρ' nr { σ with objs := σ.objs.set idx o' } _
        hnr hek hagr hinv (heap_replace_at_idx hidx o' hmSt) hwpK

private theorem lowerUset_step {Γ : Env} {rt : BitVec 64} {R : Mem 64 → Prop}
    {c : LCtx} {x i y : Nat} {k : LcCode} {env : LEnv}
    {n n' : Nat} {e : LExpr} {Δ : HEnv}
    {QH : HPost} {XH : HXPost} {QT : Post [c.retTy.toTTy]} {XT : XPost}
    {JH : HJEnv} {ρH : HValEnv} {ρL : Frontend.C0.VEnv} {JL : JEnv}
    {σ : HState} {mem : Mem 64}
    (hrun : (lowerCode env c (.uset x i y k)).run n = .ok (e, n'))
    (hsim : HSimInv Δ rt R c n QH XH QT XT JH ρH ρL JL)
    (hinv : HInv rt σ) (hm : (σ.mem rt ⋆ R) mem)
    (hwp : HWpMut Δ rt c.retTy JH ρH QH XH (.uset x i y k) σ)
    (hk : ∀ (ek : LExpr) (ρ' : Frontend.C0.VEnv) (nr : Nat) (σ' : HState) (m' : Mem 64),
      n ≤ nr → (lowerCode env c k).run nr = .ok (ek, n') → VEnvAgreeBelow n ρ' ρL →
      HInv rt σ' → (σ'.mem rt ⋆ R) m' → HWpMut Δ rt c.retTy JH ρH QH XH k σ' →
      LExpr.wp Γ QT XT ek ρ' JL m') :
    LExpr.wp Γ QT XT e ρL JL mem := by
  dsimp only [lowerCode] at hrun
  dsimp only [HWpMut] at hwp
  cases hgx : ρH.getBV64? x with
  | none => rw [hgx] at hwp; exact False.elim hwp
  | some addr =>
    cases hgy : ρH.getBV64? y with
    | none => rw [hgx, hgy] at hwp; exact False.elim hwp
    | some yv =>
      rw [hgx, hgy] at hwp; dsimp only at hwp
      rcases hwp with ⟨idx, hidx, hwf, haddr, htag, hle, hoff, hwpK⟩
      obtain ⟨lax, _, hluX, _, hEvX⟩ := hsim.varRel.getBV64? hgx
      obtain ⟨lay, _, hluY, _, hEvY⟩ := hsim.varRel.getBV64? hgy
      have hxaId : argIdsBelow lax n := ctxIdsBelow_lookup_var hsim.idsOk hluX
      have hyaId : argIdsBelow lay n := ctxIdsBelow_lookup_var hsim.idsOk hluY
      rw [lm_bind_run] at hrun
      rcases hrun with ⟨⟨ya, _⟩, n1, hvarY, hrest⟩
      obtain ⟨hn1, hluY2⟩ := ctxVar_run_eq hvarY
      subst n1
      rw [hluY] at hluY2; injection hluY2 with hpY
      have hyaEq : ya = lay := (congrArg Prod.fst hpY).symm; subst hyaEq
      rw [lm_bind_run] at hrest
      rcases hrest with ⟨⟨xa, _⟩, n2, hvarX, hstRun⟩
      obtain ⟨hn2, hluX2⟩ := ctxVar_run_eq hvarX
      subst n2
      rw [hluX] at hluX2; injection hluX2 with hpX
      have hxaEq : xa = lax := (congrArg Prod.fst hpX).symm; subst hxaEq
      let frame : Mem 64 → Prop :=
        bigNumRtInv rt σ.st σ.scr σ.scrLimbs ⋆
          (lcnfHeap (σ.objs.take idx) ⋆ lcnfHeap (σ.objs.drop (idx + 1))) ⋆ R
      have hmObj : (lcnfObjMem (σ.objs[idx]'hidx) ⋆ frame) mem := by
        rw [HState.mem.eq_1, lcnfHeap_focus σ.objs hidx] at hm
        exact sep_cast hm (by dsimp only [frame]; ac_rfl)
      obtain ⟨hok, hmSt⟩ :=
        lcnfObjMem_store_scalar (bOff := 8 * (i - (σ.objs[idx]'hidx).fields.length))
          (w := 64) yv hwf htag (Or.inr (Or.inr (Or.inr rfl))) hoff hmObj
      have hoffEq :
          8 + 8 * (σ.objs[idx]'hidx).fields.length +
            8 * (i - (σ.objs[idx]'hidx).fields.length) = 8 + 8 * i := by omega
      rw [hoffEq] at hok hmSt
      rw [← haddr] at hEvX
      refine storeAt_wp hstRun hEvY hyaId hEvX hxaId hok ?_
      intro ek ρ' nr hnr hek hagr
      exact hk ek ρ' nr { σ with objs := σ.objs.set idx _ } _
        hnr hek hagr hinv (heap_replace_at_idx hidx _ hmSt) hwpK

private theorem scalar_width_cases {ty : LcTy} (hsc : ty.isScalar = true) :
    ty.width = 8 ∨ ty.width = 16 ∨ ty.width = 32 ∨ ty.width = 64 := by
  cases ty <;> simp [LcTy.isScalar, LcTy.width] at hsc ⊢

private theorem lowerSset_step {Γ : Env} {rt : BitVec 64} {R : Mem 64 → Prop}
    {c : LCtx} {x mOff off y : Nat} {ty : LcTy} {k : LcCode} {env : LEnv}
    {n n' : Nat} {e : LExpr} {Δ : HEnv}
    {QH : HPost} {XH : HXPost} {QT : Post [c.retTy.toTTy]} {XT : XPost}
    {JH : HJEnv} {ρH : HValEnv} {ρL : Frontend.C0.VEnv} {JL : JEnv}
    {σ : HState} {mem : Mem 64}
    (hsc : ty.isScalar = true)
    (hrun : (lowerCode env c (.sset x mOff off y ty k)).run n = .ok (e, n'))
    (hsim : HSimInv Δ rt R c n QH XH QT XT JH ρH ρL JL)
    (hinv : HInv rt σ) (hm : (σ.mem rt ⋆ R) mem)
    (hwp : HWpMut Δ rt c.retTy JH ρH QH XH (.sset x mOff off y ty k) σ)
    (hk : ∀ (ek : LExpr) (ρ' : Frontend.C0.VEnv) (nr : Nat) (σ' : HState) (m' : Mem 64),
      n ≤ nr → (lowerCode env c k).run nr = .ok (ek, n') → VEnvAgreeBelow n ρ' ρL →
      HInv rt σ' → (σ'.mem rt ⋆ R) m' → HWpMut Δ rt c.retTy JH ρH QH XH k σ' →
      LExpr.wp Γ QT XT ek ρ' JL m') :
    LExpr.wp Γ QT XT e ρL JL mem := by
  dsimp only [lowerCode] at hrun
  dsimp only [HWpMut] at hwp
  cases hgx : ρH.getBV64? x with
  | none => rw [hgx] at hwp; exact False.elim hwp
  | some addr =>
    cases hgy : (ρH.evalArgAt (.var y) ty).bind Word.toNat? with
    | none => rw [hgx, hgy] at hwp; exact False.elim hwp
    | some yNat =>
      rw [hgx, hgy] at hwp; dsimp only at hwp
      rcases hwp with ⟨idx, hidx, hwf, haddr, htag, hle, hoff, hwpK⟩
      -- Unpack `ρH.evalArgAt (.var y) ty = some ⟨.bits ty.width, ybv⟩`.
      have hyWord : ∃ ybv : BitVec ty.width,
          ρH.evalArgAt (.var y) ty = some ⟨.bits ty.width, ybv⟩ ∧ ybv.toNat = yNat := by
        cases hEvAt : ρH.evalArgAt (.var y) ty with
        | none => simp [hEvAt] at hgy
        | some w =>
          rw [hEvAt] at hgy
          dsimp only [HValEnv.evalArgAt] at hEvAt
          cases hρy : ρH y with
          | none => simp [hρy] at hEvAt
          | some p =>
            rcases p with ⟨yty, rw0⟩
            simp only [hρy] at hEvAt
            split at hEvAt
            · rename_i htyEq
              injection hEvAt with hwEq; subst hwEq
              rcases rw0 with ⟨wt, wv⟩
              dsimp only [LcTy.toTTy] at htyEq
              subst htyEq
              simp only [Option.bind_some, Word.toNat?, Option.some.injEq] at hgy
              exact ⟨wv, rfl, hgy⟩
            · cases hEvAt
      obtain ⟨ybv, hyEvAt, rfl⟩ := hyWord
      obtain ⟨lay, htyEq, hargRun, hEvLaY⟩ := hsim.varRel.evalArgAt hyEvAt
      obtain ⟨lax, _, hluX, _, hEvX⟩ := hsim.varRel.getBV64? hgx
      have hxaId : argIdsBelow lax n := ctxIdsBelow_lookup_var hsim.idsOk hluX
      rw [lm_bind_run] at hrun
      rcases hrun with ⟨ya, n1, hyRun, hrest⟩
      rw [hargRun n] at hyRun
      injection hyRun with hpY
      have hyaEq : ya = lay := (congrArg Prod.fst hpY).symm
      have hn1Eq : n1 = n := (congrArg Prod.snd hpY).symm
      subst hyaEq; subst n1
      have hyaId : argIdsBelow ya n := by
        dsimp only [argAt] at hargRun
        have hr0 := hargRun n
        rw [lm_bind_run] at hr0
        rcases hr0 with ⟨⟨v, vt⟩, n0, hvRun, hif⟩
        obtain ⟨hn0, hluV⟩ := ctxVar_run_eq hvRun
        subst n0
        split at hif
        · obtain ⟨hpEq, _⟩ := pure_run_eq hif
          subst hpEq
          exact ctxIdsBelow_lookup_var hsim.idsOk hluV
        · cases hif
      rw [lm_bind_run] at hrest
      rcases hrest with ⟨⟨xa, _⟩, n2, hvarX, hstRun⟩
      obtain ⟨hn2, hluX2⟩ := ctxVar_run_eq hvarX
      subst n2
      rw [hluX] at hluX2; injection hluX2 with hpX
      have hxaEq : xa = lax := (congrArg Prod.fst hpX).symm; subst hxaEq
      have htyRefl : htyEq = rfl := rfl
      rw [htyRefl] at hEvLaY
      let frame : Mem 64 → Prop :=
        bigNumRtInv rt σ.st σ.scr σ.scrLimbs ⋆
          (lcnfHeap (σ.objs.take idx) ⋆ lcnfHeap (σ.objs.drop (idx + 1))) ⋆ R
      have hmObj : (lcnfObjMem (σ.objs[idx]'hidx) ⋆ frame) mem := by
        rw [HState.mem.eq_1, lcnfHeap_focus σ.objs hidx] at hm
        exact sep_cast hm (by dsimp only [frame]; ac_rfl)
      obtain ⟨hok, hmSt⟩ :=
        lcnfObjMem_store_scalar
          (bOff := 8 * (mOff - (σ.objs[idx]'hidx).fields.length) + off) (w := ty.width)
          ybv hwf htag (scalar_width_cases hsc) hoff hmObj
      have hoffEq :
          8 + 8 * (σ.objs[idx]'hidx).fields.length +
            (8 * (mOff - (σ.objs[idx]'hidx).fields.length) + off) =
              8 + 8 * mOff + off := by omega
      rw [hoffEq] at hok hmSt
      rw [← haddr] at hEvX
      have hEvLaY' : LArg.eval ρL (.bits ty.width) ya = some ybv := hEvLaY
      refine storeAt_wp hstRun hEvLaY' hyaId hEvX hxaId hok ?_
      intro ek ρ' nr hnr hek hagr
      exact hk ek ρ' nr { σ with objs := σ.objs.set idx _ } _
        hnr hek hagr hinv (heap_replace_at_idx hidx _ hmSt) hwpK

private theorem lowerSetTag_step {Γ : Env} {rt : BitVec 64} {R : Mem 64 → Prop}
    {c : LCtx} {x cidx : Nat} {k : LcCode} {env : LEnv}
    {n n' : Nat} {e : LExpr} {Δ : HEnv}
    {QH : HPost} {XH : HXPost} {QT : Post [c.retTy.toTTy]} {XT : XPost}
    {JH : HJEnv} {ρH : HValEnv} {ρL : Frontend.C0.VEnv} {JL : JEnv}
    {σ : HState} {mem : Mem 64}
    (hrun : (lowerCode env c (.setTag x cidx k)).run n = .ok (e, n'))
    (hsim : HSimInv Δ rt R c n QH XH QT XT JH ρH ρL JL)
    (hinv : HInv rt σ) (hm : (σ.mem rt ⋆ R) mem)
    (hwp : HWpMut Δ rt c.retTy JH ρH QH XH (.setTag x cidx k) σ)
    (hk : ∀ (ek : LExpr) (ρ' : Frontend.C0.VEnv) (nr : Nat) (σ' : HState) (m' : Mem 64),
      n ≤ nr → (lowerCode env c k).run nr = .ok (ek, n') → VEnvAgreeBelow n ρ' ρL →
      HInv rt σ' → (σ'.mem rt ⋆ R) m' → HWpMut Δ rt c.retTy JH ρH QH XH k σ' →
      LExpr.wp Γ QT XT ek ρ' JL m') :
    LExpr.wp Γ QT XT e ρL JL mem := by
  dsimp only [lowerCode] at hrun
  dsimp only [HWpMut] at hwp
  cases hgx : ρH.getBV64? x with
  | none => rw [hgx] at hwp; exact False.elim hwp
  | some addr =>
    rw [hgx] at hwp; dsimp only at hwp
    rcases hwp with ⟨idx, hidx, hwf, haddr, htag, hcidx, hwpK⟩
    obtain ⟨lax, _, hluX, _, hEvX⟩ := hsim.varRel.getBV64? hgx
    have hxaId : argIdsBelow lax n := ctxIdsBelow_lookup_var hsim.idsOk hluX
    rw [lm_bind_run] at hrun
    rcases hrun with ⟨⟨xa, _⟩, n1, hvarX, hstRun⟩
    obtain ⟨hn1, hluX2⟩ := ctxVar_run_eq hvarX
    subst n1
    rw [hluX] at hluX2; injection hluX2 with hpX
    have hxaEq : xa = lax := (congrArg Prod.fst hpX).symm; subst hxaEq
    let frame : Mem 64 → Prop :=
      bigNumRtInv rt σ.st σ.scr σ.scrLimbs ⋆
        (lcnfHeap (σ.objs.take idx) ⋆ lcnfHeap (σ.objs.drop (idx + 1))) ⋆ R
    have hmObj : (lcnfObjMem (σ.objs[idx]'hidx) ⋆ frame) mem := by
      rw [HState.mem.eq_1, lcnfHeap_focus σ.objs hidx] at hm
      exact sep_cast hm (by dsimp only [frame]; ac_rfl)
    obtain ⟨hok, hmSt⟩ := lcnfObjMem_store_i8_tag hwf htag hcidx hmObj
    rw [← haddr] at hEvX
    have himm : LArg.eval ρL i8 (imm 8 cidx) = some (BitVec.ofNat 8 cidx) :=
      LArg.eval_imm_self ρL i8 _
    refine storeAt_wp hstRun himm (argIdsBelow_imm _ _ _) hEvX hxaId hok ?_
    intro ek ρ' nr hnr hek hagr
    exact hk ek ρ' nr { σ with objs := σ.objs.set idx _ } _
      hnr hek hagr hinv (heap_replace_at_idx hidx _ hmSt) hwpK

private theorem lowerDel_step {m : LcModule} {Δ : HEnv} {Γ : Env}
    {rt : BitVec 64} {R : Mem 64 → Prop}
    {c : LCtx} {x : Nat} {k : LcCode} {env : LEnv}
    {n n' : Nat} {e : LExpr}
    {QH : HPost} {XH : HXPost} {QT : Post [c.retTy.toTTy]} {XT : XPost}
    {JH : HJEnv} {ρH : HValEnv} {ρL : Frontend.C0.VEnv} {JL : JEnv}
    {σ : HState} {mem : Mem 64}
    (hΓ : HCallEnvOk m Δ Γ)
    (hrun : (lowerCode env c (.del x k)).run n = .ok (e, n'))
    (hsim : HSimInv Δ rt R c n QH XH QT XT JH ρH ρL JL)
    (hinv : HInv rt σ) (hm : (σ.mem rt ⋆ R) mem)
    (hwp : HWpMut Δ rt c.retTy JH ρH QH XH (.del x k) σ)
    (hk : ∀ (ek : LExpr) (ρ' : Frontend.C0.VEnv) (nr : Nat) (σ' : HState) (m' : Mem 64),
      n ≤ nr → (lowerCode env c k).run nr = .ok (ek, n') → VEnvAgreeBelow n ρ' ρL →
      HInv rt σ' → (σ'.mem rt ⋆ R) m' → HWpMut Δ rt c.retTy JH ρH QH XH k σ' →
      LExpr.wp Γ QT XT ek ρ' JL m') :
    LExpr.wp Γ QT XT e ρL JL mem := by
  dsimp only [lowerCode] at hrun
  dsimp only [HWpMut] at hwp
  cases hgx : ρH.getBV64? x with
  | none => rw [hgx] at hwp; exact False.elim hwp
  | some addr =>
    rw [hgx] at hwp; dsimp only at hwp
    obtain ⟨lax, _, hluX, _, hEvX⟩ := hsim.varRel.getBV64? hgx
    rw [lm_bind_run] at hrun
    rcases hrun with ⟨⟨xa, _⟩, n1, hvarX, hcallRun⟩
    obtain ⟨hn1, hluX2⟩ := ctxVar_run_eq hvarX
    subst n1
    rw [hluX] at hluX2; injection hluX2 with hpX
    have hxaEq : xa = lax := (congrArg Prod.fst hpX).symm; subst hxaEq
    have hsig : ("lcnf_free_obj", [i64, i64], []) ∈ rtCoreCallSigs := by decide
    have hevArgs : evalArgs ρL [i64, i64] [c.rt, xa] = some (rt, addr, ()) :=
      evalArgs_cons hsim.rtOk (evalArgs_cons hEvX (evalArgs_nil ρL))
    by_cases hsc : (addr &&& 1#64) ≠ 0#64
    · rw [ite_eq_left hsc] at hwp
      let frameSc : Mem 64 → Prop :=
        cell64 (rt + 33672#64) σ.scr ⋆
        cell64 (rt + 33680#64) (BitVec.ofNat 64 σ.scrLimbs.length) ⋆
        array64 σ.scr σ.scrLimbs ⋆ lcnfHeap σ.objs ⋆ R
      have hmRt : (rtC0Inv rt σ.st ⋆ frameSc) mem := by
        rw [hstate_mem_unfold] at hm
        exact sep_cast hm (by dsimp only [frameSc]; ac_rfl)
      let P : Post [] := fun () m' => m' = mem
      let E : XPost := fun _ _ _ _ => False
      have hspec : lcnfFreeObjSpec (rt, addr, ()) mem P E := by
        unfold lcnfFreeObjSpec
        dsimp only
        rw [ite_eq_left hsc]
        exact ⟨σ.st, frameSc, hmRt, rfl⟩
      refine call0_wp hcallRun hevArgs
        (hΓ.rt hsig (rtC0CoreEnv_lcnf_free_obj hspec))
        (fun _ _ _ _ hf => False.elim hf) ?_
      intro ek hek m' hmEq
      dsimp only [P] at hmEq
      subst m'
      exact hk ek ρL n σ mem (Nat.le_refl n) hek (fun _ _ _ => rfl) hinv hm hwp
    · rw [ite_eq_right hsc] at hwp
      obtain ⟨idx, hidx, hwf, haddr, hwpK⟩ := hwp
      let o := σ.objs[idx]'hidx
      let restFrame : Mem 64 → Prop :=
        cell64 (rt + 33672#64) σ.scr ⋆
        cell64 (rt + 33680#64) (BitVec.ofNat 64 σ.scrLimbs.length) ⋆
        array64 σ.scr σ.scrLimbs ⋆ lcnfHeap (σ.objs.eraseIdx idx) ⋆ R
      have hmFree : (rtC0Inv rt σ.st ⋆ freeObjLayout addr o.totalBytes o.header ⋆ restFrame)
          mem := by
        rw [hstate_mem_unfold, lcnfHeap_focus σ.objs hidx,
          ← lcnfHeap_eraseIdx σ.objs (i := idx)] at hm
        have hm1 : (lcnfObjMem o ⋆ (rtC0Inv rt σ.st ⋆ restFrame)) mem :=
          sep_cast hm (by dsimp only [restFrame, o]; ac_rfl)
        have hm2' : (freeObjLayout addr o.totalBytes o.header ⋆ (rtC0Inv rt σ.st ⋆ restFrame))
            mem :=
          sep_mono (fun _ hm1Obj => haddr ▸ lcnfObjMem_to_freeObjLayout hwf hm1Obj) hm1
        exact sep_cast hm2' (by ac_rfl)
      let P : Post [] := fun () m' =>
        ∃ st', st'.PreservesMeta σ.st ∧ st'.rem = σ.st.rem ∧ st'.workBuf = σ.st.workBuf ∧
          (rtC0Inv rt st' ⋆ restFrame) m'
      let E : XPost := fun _ _ _ _ => False
      have hspec : lcnfFreeObjSpec (rt, addr, ()) mem P E := by
        unfold lcnfFreeObjSpec
        dsimp only
        rw [ite_eq_right hsc]
        have hnz : addr ≠ 0#64 := haddr ▸ hwf.1
        have hal : addr.toNat % 8 = 0 := haddr ▸ hwf.2.1
        exact ⟨σ.st, o.header, o.totalBytes, restFrame, hnz, hal,
          hwf.2.2.2.2.2.2.1, hwf.2.2.2.2.2.2.2.1, hwf.2.2.2.2.2.2.2.2.1, hmFree,
          fun st' m' hpm hrem hwb hm' => ⟨st', hpm, hrem, hwb, hm'⟩⟩
      refine call0_wp hcallRun hevArgs
        (hΓ.rt hsig (rtC0CoreEnv_lcnf_free_obj hspec))
        (fun _ _ _ _ hf => False.elim hf) ?_
      intro ek hek m' ⟨st', hpm, hrem, hwb, hm'⟩
      let σ' : HState := { σ with st := st', objs := σ.objs.eraseIdx idx }
      have hmOut : (σ'.mem rt ⋆ R) m' := by
        rw [hstate_mem_unfold]
        exact sep_cast hm' (by dsimp only [restFrame, σ']; ac_rfl)
      exact hk ek ρL n σ' m' (Nat.le_refl n) hek (fun _ _ _ => rfl)
        (hinv_of_preservesMeta hinv hpm) hmOut (hwpK st' hpm hrem hwb)

/-! ## 4. Whole-Body Simulation (`lowerCodeMut_sound`) -/

private theorem LcVal.inFirstOrderMut_fap_of_find {decls : List LcDecl} {ty : LcTy}
    {f : String} {as : List LcArg} {d : LcDecl}
    (hf : LcVal.inFirstOrderMut decls ty (.fap f as) = true)
    (hfind : decls.find? (·.name == f) = some d) :
    !Sem.isPrimName f = true ∧ d.params.length ≤ regArgs + rtExtraSlots ∧
      argsOkForTys as (d.params.map (·.ty)) = true := by
  dsimp only [LcVal.inFirstOrderMut, LcVal.inFirstOrder] at hf
  rw [hfind] at hf; dsimp only at hf
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hf
  exact ⟨hf.1.1, hf.1.2, hf.2⟩

private theorem evalArgAt_selfTail_ret_mut {ρH : HValEnv} {x : Nat} {ty retTy : LcTy}
    {r r' w : Word}
    (htoW : Word.toWidth ty.width r = some r')
    (hev : (ρH.set x ty r').evalArgAt (.var x) retTy = some w) :
    ∃ rw, Word.toWidth retTy.width r = some rw ∧ rw = w := by
  have hset : (ρH.set x ty r') x = some (ty, r') := by simp [HValEnv.set]
  simp only [HValEnv.evalArgAt, hset] at hev
  split at hev
  · next heq =>
    injection hev with hw
    subst hw
    rcases r with ⟨rt0, rv0⟩
    cases rt0 with
    | bits n0 =>
      dsimp only [Word.toWidth] at htoW
      injection htoW with hr'
      subst hr'
      dsimp only [LcTy.toTTy] at heq
      have hwid : ty.width = retTy.width := Ty.bits.inj heq
      have hwordEq : ∀ {w1 w2 : Nat}, w1 = w2 →
          (⟨Ty.bits w2, BitVec.setWidth w2 rv0⟩ : Word) =
            ⟨Ty.bits w1, BitVec.setWidth w1 rv0⟩ := by
        intro _ _ h; subst h; rfl
      exact ⟨⟨Ty.bits retTy.width, BitVec.setWidth retTy.width rv0⟩, rfl, hwordEq hwid⟩
    | bool => simp [Word.toWidth] at htoW
    | float _ => simp [Word.toWidth] at htoW
    | pair _ _ => simp [Word.toWidth] at htoW
  · cases hev

public theorem bindAll_fields_mut (ps : List LcParam) (as : List LArg) (c : LCtx) :
    (c.bindAll ps as).jps = c.jps ∧
      (c.bindAll ps as).loop? = c.loop? ∧
      (c.bindAll ps as).fn = c.fn ∧
      (c.bindAll ps as).params = c.params ∧
      (c.bindAll ps as).retTy = c.retTy ∧
      (c.bindAll ps as).rt = c.rt := by
  dsimp only [LCtx.bindAll]
  induction ps.zip as generalizing c with
  | nil => exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  | cons _ _ ih => simp only [List.foldl_cons]; exact ih _

private theorem hwpMut_alts_iff_pred {Δ : HEnv} {rt : BitVec 64} {retTy : LcTy}
    {JH : HJEnv} {ρH : HValEnv} {QH : HPost} {XH : HXPost} {σ : HState} (tag : Nat) :
    ∀ (alts : List (LcPat × LcCode)),
      (HWpMutDfltAlts Δ rt retTy JH ρH QH XH alts σ ↔
        dfltPred (fun b => HWpMut Δ rt retTy JH ρH QH XH b σ) alts) ∧
      ∀ {k1 : HState → Prop} {k2 : Prop}, (k1 σ ↔ k2) →
        (HWpMutCtorAlts Δ rt retTy JH ρH QH XH tag alts k1 σ ↔
          altsPred tag (fun b => HWpMut Δ rt retTy JH ρH QH XH b σ) alts k2)
  | [] => ⟨Iff.rfl, fun hk => hk⟩
  | (p, b) :: rest => by
    obtain ⟨hd, hc⟩ := hwpMut_alts_iff_pred tag rest
    constructor
    · cases p with
      | dflt => exact Iff.rfl
      | ctor _ _ => exact hd
    · intro k1 k2 hk
      cases p with
      | dflt => exact hc hk
      | ctor ci _ =>
        dsimp only [HWpMutCtorAlts, altsPred]
        by_cases hci : ci = tag
        · rw [ite_eq_left hci, ite_eq_left hci]
        · rw [ite_eq_right hci, ite_eq_right hci]; exact hc hk

private theorem lowerSelfTail_step {m : LcModule} {Δ : HEnv} {Γ : Env}
    {c : LCtx} {x : Nat} {ty : LcTy} {v : LcVal} {k : LcCode}
    {jump : LM LExpr} {n n' : Nat} {e : LExpr}
    {rt : BitVec 64} {R : Mem 64 → Prop} {QH : HPost} {XH : HXPost}
    {QT : Post [c.retTy.toTTy]} {XT : XPost} {JH : HJEnv} {ρH : HValEnv}
    {ρL : Frontend.C0.VEnv} {JL : Frontend.C0.JEnv} {σ : HState} {mem : Mem 64}
    (hvFo : v.inFirstOrderMut m.decls ty = true)
    (hst : selfTailJump? c (.let_ x ty v k) = some jump)
    (hrun : jump.run n = .ok (e, n'))
    (hsim : HSimInv Δ rt R c n QH XH QT XT JH ρH ρL JL)
    (hloop : ∀ lbl, c.loop? = some lbl →
      ∃ d, m.decls.find? (·.name == c.fn) = some d ∧ c.params = d.params.map (·.ty))
    (hinv : HInv rt σ) (hm : (HState.mem rt σ ⋆ R) mem)
    (hwp : HWpMut Δ rt c.retTy JH ρH QH XH (.let_ x ty v k) σ) :
    LExpr.wp Γ QT XT e ρL JL mem := by
  dsimp only [selfTailJump?] at hst
  cases hv : v with
  | fap f as =>
    subst hv
    cases hcl : c.loop? with
    | none => rw [hcl] at hst; cases hst
    | some lbl =>
      rw [hcl] at hst; dsimp only at hst
      by_cases hself : isSelfTail c.fn c.params.length (.let_ x ty (.fap f as) k) = true
      · rw [ite_eq_left hself] at hst
        injection hst with hj; subst hj
        cases hk : k with
        | ret arg =>
          cases arg with
          | var y =>
            rw [hk] at hself
            dsimp only [isSelfTail] at hself
            simp only [Bool.and_eq_true, beq_iff_eq] at hself
            rcases hself with ⟨⟨rfl, rfl⟩, _⟩
            obtain ⟨d, hfind, hcParams⟩ := hloop lbl hcl
            obtain ⟨hnPrim, _, hargsOk⟩ := LcVal.inFirstOrderMut_fap_of_find hvFo hfind
            have hargsOkC : argsOkForTys as c.params = true := hcParams ▸ hargsOk
            dsimp only [HWpMut, HVal.wp] at hwp
            cases hevH : ρH.evalArgsOwn as with
            | none => rw [hevH] at hwp; exact False.elim hwp
            | some ws =>
              have hnp : isPrimName c.fn = false := by
                revert hnPrim; cases isPrimName c.fn <;> decide
              rw [hevH] at hwp; dsimp only at hwp
              rw [ite_eq_right (Bool.eq_false_iff.mp hnp)] at hwp
              have ⟨P, E, hcall, hP, hE⟩ :
                  ∃ P E, Δ c.fn ws σ P E ∧
                    (∀ r σ', P r σ' → ∃ r', r.toWidth ty.width = some r' ∧
                      HWpMut Δ rt c.retTy JH (ρH.set x ty r') QH XH (.ret (.var x)) σ') ∧
                    (∀ c0 σ', E c0 σ' → XH c0 σ') := by
                rw [hk] at hwp
                by_cases hreg : as.length ≤ regArgs
                · rw [ite_eq_left hreg] at hwp; exact hwp
                · rw [ite_eq_right hreg] at hwp; exact hwp σ.st.extraArgs σ.st.extraLen
              rw [lm_bind_run] at hrun
              rcases hrun with ⟨las, n1, hmap, hpure⟩
              obtain ⟨hpe1, hn1Eq⟩ := pure_run_eq hpure
              subst hpe1; subst hn1Eq
              obtain ⟨rfl, _, xs, hevL, hws⟩ :=
                mapM_argAt_tys_spec hargsOkC hevH hsim.idsOk hsim.varRel hmap
              obtain ⟨kLoop, hgetLoop, hkLoop⟩ := hsim.loopRel lbl hcl
              refine Sem.wp_jump hgetLoop hevL (hkLoop ws σ P E hcall hinv ?_ hE xs hws mem hm)
              intro r σ' hrP
              obtain ⟨r', htoW, hretWp⟩ := hP r σ' hrP
              dsimp only [HWpMut] at hretWp
              cases hevRet : (ρH.set x ty r').evalArgAt (.var x) c.retTy with
              | none => rw [hevRet] at hretWp; exact False.elim hretWp
              | some w =>
                rw [hevRet] at hretWp; dsimp only at hretWp
                obtain ⟨rw, hrw, rfl⟩ := evalArgAt_selfTail_ret_mut htoW hevRet
                exact ⟨rw, hrw, hretWp⟩
          | erased => rw [hk] at hself; cases hself
        | _ => rw [hk] at hself; cases hself
      · rw [ite_eq_right hself] at hst; cases hst
  | _ => subst hv; cases hcl : c.loop? <;> (rw [hcl] at hst; cases hst)

private theorem loopRel_of_eq_mut {Δ : HEnv} {rt : BitVec 64} {R : Mem 64 → Prop}
    {c1 c2 : LCtx} {QH : HPost} {XH : HXPost} {JL : Frontend.C0.JEnv}
    (hloop : c1.loop? = c2.loop?) (hfn : c1.fn = c2.fn)
    (hps : c1.params = c2.params) (hret : c1.retTy = c2.retTy)
    (hRel : LoopRel Δ rt R c2 QH XH JL) : LoopRel Δ rt R c1 QH XH JL := by
  rcases c1 with ⟨f1, r1, rt1, ps1, v1, j1, l1⟩
  rcases c2 with ⟨f2, r2, rt2, ps2, v2, j2, l2⟩
  dsimp only at hloop hfn hps hret
  subst hloop; subst hfn; subst hps; subst hret
  exact hRel

private theorem postRel_cast_mut {rt : BitVec 64} {t1 t2 : LcTy} (h : t1 = t2)
    {R : Mem 64 → Prop} {QH : HPost} {QT : Post [t2.toTTy]}
    (hP : HPostRel rt t2 R QH QT) : HPostRel rt t1 R QH (h.symm ▸ QT) := by
  subst h; exact hP

private theorem post_cast_wp_mut {Γ : Env} {t1 t2 : LcTy} (h : t1 = t2)
    {Q : Post [t2.toTTy]} {X : XPost} {e : LExpr} {ρ : Frontend.C0.VEnv}
    {J : JEnv} {m : Mem 64} :
    LExpr.wp Γ (h.symm ▸ Q) X e ρ J m → LExpr.wp Γ Q X e ρ J m := by
  subst h; exact id

private theorem jprel_push_jp_params_mut {rt : BitVec 64} {R : Mem 64 → Prop} {c : LCtx}
    {JH : HJEnv} {JL : Frontend.C0.JEnv} {n j lbl : Nat} {ps : List LcParam}
    {k : Cont (ps.map (·.ty.toTTy))}
    (hids : ctxIdsBelow c n) (hjp : JpRel rt R c JH JL) (hle : n ≤ lbl) :
    let Jj := fun ws σ => HInv rt σ →
      ∀ (xs : Tup Val (ps.map (·.ty.toTTy))), wordsOfTup xs = ws →
        ∀ m', (HState.mem rt σ ⋆ R) m' → k xs m'
    JpRel rt R { c with jps := (j, lbl, ps.map (·.ty)) :: c.jps }
      (JH.set j Jj) (JL.set lbl (ps.map (·.ty.toTTy)) k) := by
  have hmap : ps.map (·.ty.toTTy) = (ps.map (·.ty)).map LcTy.toTTy := by
    simp only [List.map_map]; rfl
  revert k
  rw [hmap]
  intro k
  exact JpRel.push_jp hids hjp hle

private theorem list_mapM_map_mut {α β γ : Type} (f : α → β) (g : β → LM γ) (xs : List α) :
    xs.mapM (fun x => g (f x)) = (xs.map f).mapM g := by
  induction xs with
  | nil => rfl
  | cons _ _ ih => simp only [List.mapM_cons, List.map_cons, ih]

private theorem jenv_set_cast_eq_mut (JL : JEnv) (n : Nat) {ts1 ts2 : List Ty}
    (h : ts1 = ts2) (k : Cont ts1) :
    JL.set n ts1 k = JL.set n ts2 (h ▸ k) := by
  cases h; rfl

private theorem tup_apply_cast_mut {ts1 ts2 : List Ty} (h : ts1 = ts2) (k : Cont ts1)
    (xs : Tup Val ts2) (m : Mem 64) : k (h.symm ▸ xs) m → (h ▸ k) xs m := by
  cases h; exact id

private theorem lowerJpMut_step {m : LcModule} {env : LEnv} {Δ : HEnv} {Γ : Env}
    (hfrag : m.inFirstOrderMutFragment = true) (henv : LEnvOk m env)
    {c : LCtx} {j : Nat} {ps : List LcParam} {body k : LcCode}
    {n n' : Nat} {e : LExpr}
    {rt : BitVec 64} {R : Mem 64 → Prop} {QH : HPost} {XH : HXPost}
    {QT : Post [c.retTy.toTTy]} {XT : XPost} {JH : HJEnv} {ρH : HValEnv}
    {ρL : Frontend.C0.VEnv} {JL : Frontend.C0.JEnv} {σ : HState} {mem : Mem 64}
    (hc : (LcCode.jp j ps body k).inFirstOrderMut m.decls (c.jps.map fun p => (p.1, p.2.2)) = true)
    (hrun : (lowerCode env c (.jp j ps body k)).run n = .ok (e, n'))
    (hsim : HSimInv Δ rt R c n QH XH QT XT JH ρH ρL JL)
    (hloop : ∀ lbl, c.loop? = some lbl →
      ∃ d, m.decls.find? (·.name == c.fn) = some d ∧ c.params = d.params.map (·.ty))
    (_hinv : HInv rt σ) (_hm : (HState.mem rt σ ⋆ R) mem)
    (hwp : HWpMut Δ rt c.retTy JH ρH QH XH (.jp j ps body k) σ)
    (ihBody : ∀ (cB : LCtx) (nB nB' : Nat) (eB : LExpr)
        {QT_b : Post [cB.retTy.toTTy]} {JH_b : HJEnv} {ρH_b : HValEnv}
        {ρL_b : Frontend.C0.VEnv} {JL_b : Frontend.C0.JEnv} {σ_b : HState} {m_b : Mem 64},
      body.inFirstOrderMut m.decls (cB.jps.map fun p => (p.1, p.2.2)) = true →
      (lowerCode env cB body).run nB = .ok (eB, nB') →
      HSimInv Δ rt R cB nB QH XH QT_b XT JH_b ρH_b ρL_b JL_b →
      (∀ lbl, cB.loop? = some lbl →
        ∃ d, m.decls.find? (·.name == cB.fn) = some d ∧ cB.params = d.params.map (·.ty)) →
      HInv rt σ_b → (HState.mem rt σ_b ⋆ R) m_b →
      HWpMut Δ rt cB.retTy JH_b ρH_b QH XH body σ_b →
      LExpr.wp Γ QT_b XT eB ρL_b JL_b m_b)
    (ihK : ∀ (nK nK' : Nat) (eK : LExpr)
        {JH_k : HJEnv} {JL_k : Frontend.C0.JEnv},
      let cK : LCtx := { c with jps := (j, n, ps.map (·.ty)) :: c.jps }
      k.inFirstOrderMut m.decls (cK.jps.map fun p => (p.1, p.2.2)) = true →
      (lowerCode env cK k).run nK = .ok (eK, nK') →
      HSimInv Δ rt R cK nK QH XH QT XT JH_k ρH ρL JL_k →
      HWpMut Δ rt cK.retTy JH_k ρH QH XH k σ →
      LExpr.wp Γ QT XT eK ρL JL_k mem) :
    LExpr.wp Γ QT XT e ρL JL mem := by
  dsimp only [lowerCode] at hrun
  dsimp only [LcCode.inFirstOrderMut] at hc; rw [Bool.and_eq_true] at hc
  simp only [lm_bind_run] at hrun
  rcases hrun with ⟨lbl, n1, hfresh, pvs, n2, hpvs, b, n3, hbRun, kk, n4, hkkRun, hpure⟩
  simp only [fresh, modifyGet, StateT.run, MonadStateOf.modifyGet, StateT.modifyGet,
    Except.pure, Pure.pure, Except.ok.injEq, Prod.mk.injEq] at hfresh
  rcases hfresh with ⟨rfl, rfl⟩
  rw [list_mapM_map_mut (fun p : LcParam => p.ty.toTTy) freshVar ps, mapM_freshVar_run] at hpvs
  injection hpvs with hpvPair
  have hpvEq : pvs = mkFreshVars (ps.map (·.ty.toTTy)) (n + 1) :=
    (congrArg Prod.fst hpvPair).symm
  have hn2Eq : n2 = n + 1 + ps.length := by
    have h2 := congrArg Prod.snd hpvPair
    simp only [List.length_map] at h2
    exact h2.symm
  subst hpvEq; subst hn2Eq
  obtain ⟨hpe1, hn4Eq⟩ := pure_run_eq hpure
  subst hpe1; subst hn4Eq
  let c' : LCtx := { c with jps := (j, n, ps.map (·.ty)) :: c.jps }
  have hpvTy : (mkFreshVars (ps.map (·.ty.toTTy)) (n + 1)).map (·.ty) = ps.map (·.ty.toTTy) :=
    mkFreshVars_map_ty _ (n + 1)
  dsimp only [LExpr.wp]
  intro Js hcl
  rcases Js with ⟨kL, ⟨⟩⟩
  have hJLbind : JL.bind (lBlockIds [(n, mkFreshVars (ps.map (·.ty.toTTy)) (n + 1), b)])
      (lBlockSig [(n, mkFreshVars (ps.map (·.ty.toTTy)) (n + 1), b)]) (kL, PUnit.unit) =
      JL.set n ((mkFreshVars (ps.map (·.ty.toTTy)) (n + 1)).map (·.ty)) kL := rfl
  rw [hJLbind] at hcl ⊢
  dsimp only [LExpr.closed] at hcl
  let kTyped : Cont (ps.map (·.ty.toTTy)) := hpvTy ▸ kL
  have hkSetEq : JL.set n ((mkFreshVars (ps.map (·.ty.toTTy)) (n + 1)).map (·.ty)) kL =
      JL.set n (ps.map (·.ty.toTTy)) kTyped :=
    jenv_set_cast_eq_mut JL n hpvTy kL
  rw [hkSetEq] at hcl ⊢
  let Jj : List Word → HState → Prop := fun ws σ' =>
    HInv rt σ' → ∀ (xs : Tup Val (ps.map (·.ty.toTTy))), wordsOfTup xs = ws →
      ∀ m', (HState.mem rt σ' ⋆ R) m' → kTyped xs m'
  dsimp only [HWpMut] at hwp
  have hjp' : JpRel rt R c' (JH.set j Jj) (JL.set n (ps.map (·.ty.toTTy)) kTyped) :=
    jprel_push_jp_params_mut hsim.idsOk hsim.jpRel (Nat.le_refl n)
  have hBodyRule : ∀ (as : List Word) (σ' : HState), paramsMatch ps as →
      HWpMut Δ rt c.retTy (JH.set j Jj) (ρH.bindAll ps as) QH XH body σ' → Jj as σ' := by
    intro as σ' hpm hbodyWp hinv' xs hws m' hm'
    refine tup_apply_cast_mut hpvTy kL xs m' (hcl.1 (hpvTy.symm ▸ xs) m' ?_)
    let pvsL := (mkFreshVars (ps.map (·.ty.toTTy)) (n + 1)).map vArg
    let cBody : LCtx := c'.bindAll ps pvsL
    obtain ⟨hJpsEq, hLoopEq, hFnEq, hParamsEq, hRetEq, hRtEq⟩ := bindAll_fields_mut ps pvsL c'
    have hc'Ids1 : ctxIdsBelow c' (n + 1) :=
      ctxIdsBelow_pushJp (ctxIdsBelow_mono (Nat.le_succ n) hsim.idsOk) (Nat.lt_succ_self n)
    have hc'BindIds : ctxIdsBelow cBody (n + 1 + ps.length) :=
      ctxIdsBelow_bindAll (ctxIdsBelow_mono (by omega) hc'Ids1) (fun a ha => by
        have ha' := mkFreshVars_vArg_ltBound a ha
        simpa [List.length_map] using ha')
    have hrt' : LArg.eval
        (ρL.bind (mkFreshVars (ps.map (·.ty.toTTy)) (n + 1))
          ((mkFreshVars (ps.map (·.ty.toTTy)) (n + 1)).map (·.ty)) (hpvTy.symm ▸ xs))
        i64 cBody.rt = some rt := by
      rw [hRtEq, LArg.eval_bind_of_ltBound (n := n + 1)]
      · exact hsim.rtOk
      · exact argIdsBelow_mono (Nat.le_succ n) hsim.idsOk.1
      · intro b1 hb1
        exact (mkFreshVars_id_bounds _ (n + 1) b1 hb1).1
    have hvar' : VarRel cBody (ρH.bindAll ps as)
        (ρL.bind (mkFreshVars (ps.map (·.ty.toTTy)) (n + 1))
          ((mkFreshVars (ps.map (·.ty.toTTy)) (n + 1)).map (·.ty)) (hpvTy.symm ▸ xs)) :=
      VarRel.bindAll_of_pushJp hc'Ids1 hsim.varRel hpm hws
    have hjpBind : JpRel rt R cBody (JH.set j Jj) (JL.set n (ps.map (·.ty.toTTy)) kTyped) := by
      intro jj ll ts hlu; rw [hJpsEq] at hlu; exact hjp' jj ll ts hlu
    have hloopRel' : LoopRel Δ rt R c' QH XH (JL.set n (ps.map (·.ty.toTTy)) kTyped) :=
      LoopRel.push_jp hsim.idsOk hsim.loopRel (Nat.le_refl n)
    have hloopBind : LoopRel Δ rt R cBody QH XH (JL.set n (ps.map (·.ty.toTTy)) kTyped) :=
      loopRel_of_eq_mut hLoopEq hFnEq hParamsEq hRetEq hloopRel'
    have hpostBody : HPostRel rt cBody.retTy R QH (hRetEq.symm ▸ QT) :=
      postRel_cast_mut hRetEq hsim.postRel
    have hsimBody : HSimInv Δ rt R cBody (n + 1 + ps.length) QH XH (hRetEq.symm ▸ QT) XT
        (JH.set j Jj) (ρH.bindAll ps as)
        (ρL.bind (mkFreshVars (ps.map (·.ty.toTTy)) (n + 1))
          ((mkFreshVars (ps.map (·.ty.toTTy)) (n + 1)).map (·.ty)) (hpvTy.symm ▸ xs))
        (JL.set n (ps.map (·.ty.toTTy)) kTyped) :=
      HSimInv.mk hc'BindIds hrt' hvar' hjpBind hloopBind hpostBody hsim.xpostRel
    have hcBodyFo : body.inFirstOrderMut m.decls (cBody.jps.map fun p => (p.1, p.2.2)) = true := by
      rw [hJpsEq]; exact hc.1
    have hloopBody : ∀ lbl_l, cBody.loop? = some lbl_l →
        ∃ d, m.decls.find? (·.name == cBody.fn) = some d ∧
          cBody.params = d.params.map (·.ty) := by
      intro lbl_l heq; rw [hLoopEq] at heq; rw [hFnEq, hParamsEq]; exact hloop lbl_l heq
    have hbodyWp' : HWpMut Δ rt cBody.retTy (JH.set j Jj) (ρH.bindAll ps as) QH XH body σ' := by
      rw [hRetEq]; exact hbodyWp
    have hres := ihBody cBody (n + 1 + ps.length) n3 b hcBodyFo hbRun hsimBody hloopBody
      hinv' hm' hbodyWp'
    exact post_cast_wp_mut hRetEq hres
  have hkWp := hwp Jj hBodyRule
  have hc1Bind : body.inFirstOrderMut m.decls
      ((c'.bindAll ps ((mkFreshVars (ps.map (·.ty.toTTy)) (n + 1)).map vArg)).jps.map
        fun p => (p.1, p.2.2)) = true := by
    rw [bindAll_jps]; exact hc.1
  have hn3 : n + 1 + ps.length ≤ n3 :=
    lowerCodeMut_mono hfrag henv body _ hc1Bind _ _ _ hbRun
  have hc'IdsN3 : ctxIdsBelow c' n3 :=
    ctxIdsBelow_mono hn3 (ctxIdsBelow_mono (by omega)
      (ctxIdsBelow_pushJp (ctxIdsBelow_mono (Nat.le_succ n) hsim.idsOk) (Nat.lt_succ_self n)))
  have hsimK : HSimInv Δ rt R c' n3 QH XH QT XT (JH.set j Jj) ρH ρL
      (JL.set n (ps.map (·.ty.toTTy)) kTyped) :=
    HSimInv.mk hc'IdsN3 hsim.rtOk hsim.varRel hjp'
      (LoopRel.push_jp hsim.idsOk hsim.loopRel (Nat.le_refl n)) hsim.postRel hsim.xpostRel
  exact ihK n3 n4 kk hc.2 hkkRun hsimK hkWp

private theorem lookup_map_jps_none_mut (j : Nat) :
    ∀ (jps : List (Nat × Nat × List LcTy)),
      jps.lookup j = none → (jps.map fun p => (p.1, p.2.2)).lookup j = none
  | [], _ => rfl
  | (k, _, _) :: rest, h => by
    simp only [List.lookup, List.map_cons] at h ⊢
    cases hbeq : (j == k)
    · simp only [hbeq] at h; exact lookup_map_jps_none_mut j rest h
    · simp only [hbeq] at h; cases h

private theorem lookup_map_jps_some_mut (j lbl : Nat) (ts : List LcTy) :
    ∀ (jps : List (Nat × Nat × List LcTy)),
      jps.lookup j = some (lbl, ts) → (jps.map fun p => (p.1, p.2.2)).lookup j = some ts
  | [], h => by cases h
  | (k, _, _) :: rest, h => by
    simp only [List.lookup, List.map_cons] at h ⊢
    cases hbeq : (j == k)
    · simp only [hbeq] at h; exact lookup_map_jps_some_mut j lbl ts rest h
    · simp only [hbeq] at h; injection h with hp; cases hp; rfl

mutual
private theorem lowerCodeMut_sound_aux {m : LcModule} {env : LEnv}
    (hfrag : m.inFirstOrderMutFragment = true) (henv : LEnvOk m env)
    {Δ : HEnv} {Γ : Env} (hΓ : HCallEnvOk m Δ Γ) (hret : HEnv.RetTyped m Δ) :
    ∀ (code : LcCode) (c : LCtx) (n n' : Nat) (e : LExpr)
      {rt : BitVec 64} {R : Mem 64 → Prop} {QH : HPost} {XH : HXPost}
      {QT : Post [c.retTy.toTTy]} {XT : XPost} {JH : HJEnv} {ρH : HValEnv}
      {ρL : Frontend.C0.VEnv} {JL : Frontend.C0.JEnv} {σ : HState} {mem : Mem 64},
      code.inFirstOrderMut m.decls (c.jps.map fun p => (p.1, p.2.2)) = true →
      (lowerCode env c code).run n = .ok (e, n') →
      HSimInv Δ rt R c n QH XH QT XT JH ρH ρL JL →
      (∀ lbl, c.loop? = some lbl →
        ∃ d, m.decls.find? (·.name == c.fn) = some d ∧ c.params = d.params.map (·.ty)) →
      HInv rt σ → (HState.mem rt σ ⋆ R) mem →
      HWpMut Δ rt c.retTy JH ρH QH XH code σ →
      LExpr.wp Γ QT XT e ρL JL mem
  | .let_ x ty v k, c, n, n', e, _, _, _, _, _, _, _, _, _, _, _, _, hc, hrun, hsim, hloop,
      hinv, hm, hwp => by
    dsimp only [lowerCode] at hrun
    dsimp only [LcCode.inFirstOrderMut] at hc; rw [Bool.and_eq_true] at hc
    cases hst : selfTailJump? c (.let_ x ty v k) with
    | some jump =>
      rw [hst] at hrun
      exact lowerSelfTail_step hc.1 hst hrun hsim hloop hinv hm hwp
    | none =>
      rw [hst] at hrun
      dsimp only [HWpMut] at hwp
      have hkMono : ∀ r, LMMono (lowerCode env (c.bind x r ty) k) :=
        fun r => lowerCodeMut_mono hfrag henv k (c.bind x r ty) hc.2
      refine lowerValMut_sound hfrag henv hΓ hret hc.1 hrun hkMono hsim hinv hm
        hsim.xpostRel hwp ?_
      intro r ek ρ' J' nr nk w σ' m' hnr hek hrId hagr hJ hw hrEv hinv' hm' hwpK
      have hsim' := (hsim.transfer hnr hagr hJ).bind_lcVar (x := x) hrId hw hrEv
      exact lowerCodeMut_sound_aux hfrag henv hΓ hret k (c.bind x r ty) nr nk ek
        hc.2 hek hsim' hloop hinv' hm' hwpK
  | .jp j ps body k, c, n, n', e, _, _, _, _, _, _, _, _, _, _, _, _, hc, hrun, hsim, hloop,
      hinv, hm, hwp =>
    lowerJpMut_step hfrag henv hc hrun hsim hloop hinv hm hwp
      (fun cB nB nB' eB {_ _ _ _ _ _ _} hcB hrB hsB hlB hiB hmB hwB =>
        lowerCodeMut_sound_aux hfrag henv hΓ hret body cB nB nB' eB hcB hrB hsB hlB hiB hmB hwB)
      (fun nK nK' eK {_ _} hcK hrK hsK hwK =>
        lowerCodeMut_sound_aux hfrag henv hΓ hret k
          { c with jps := (j, n, ps.map (·.ty)) :: c.jps }
          nK nK' eK hcK hrK hsK hloop hinv hm hwK)
  | .jmp j as, c, n, n', e, _, _, _, _, _, _, _, ρH, ρL, _, σ, mem, hc, hrun, hsim, _,
      hinv, hm, hwp => by
    dsimp only [lowerCode] at hrun
    dsimp only [LcCode.inFirstOrderMut] at hc
    dsimp only [HWpMut] at hwp
    cases hlu : List.lookup j c.jps with
    | none =>
      have hluMap := lookup_map_jps_none_mut j c.jps hlu
      rw [hluMap] at hc; cases hc
    | some p =>
      rcases p with ⟨lbl, ts⟩
      have hluMap := lookup_map_jps_some_mut j lbl ts c.jps hlu
      rw [hluMap] at hc; dsimp only at hc
      have hneB : (as.length != ts.length) = false := by simp [argsOkForTys_length hc]
      rw [hlu] at hrun; dsimp only at hrun
      simp only [hneB, Bool.false_eq_true, ↓reduceIte] at hrun
      cases hevH : ρH.evalArgsOwn as with
      | none => rw [hevH] at hwp; exact False.elim hwp
      | some ws =>
        rw [hevH] at hwp; dsimp only at hwp
        rw [lm_bind_run] at hrun
        rcases hrun with ⟨las, n1, hmap, hpure⟩
        obtain ⟨hpe1, hn1Eq⟩ := pure_run_eq hpure
        subst hpe1; subst hn1Eq
        obtain ⟨rfl, _, xs, hevL, hws⟩ :=
          mapM_argAt_tys_spec hc hevH hsim.idsOk hsim.varRel hmap
        obtain ⟨kL, hgetL, hkL⟩ := hsim.jpRel j lbl ts hlu
        exact Sem.wp_jump hgetL hevL (hkL ws σ hwp hinv xs hws mem hm)
  | .cases x alts, c, n, n', e, rt, R, QH, XH, QT, XT, JH, ρH, ρL, JL, σ, mem, hc, hrun, hsim,
      hloop, hinv, hm, hwp => by
    dsimp only [lowerCode] at hrun
    dsimp only [LcCode.inFirstOrderMut] at hc
    dsimp only [HWpMut] at hwp
    rcases hwp with ⟨tag, hctag, haltsWp⟩
    obtain ⟨hdIff, hcIff⟩ :=
      hwpMut_alts_iff_pred (Δ := Δ) (rt := rt) (retTy := c.retTy) (JH := JH) (ρH := ρH)
        (QH := QH) (XH := XH) (σ := σ) tag alts
    have hwpPred : ∃ tg, σ.casesTag ρH x tg ∧
        altsPred tg (fun b => HWpMut Δ rt c.retTy JH ρH QH XH b σ) alts
          (dfltPred (fun b => HWpMut Δ rt c.retTy JH ρH QH XH b σ) alts) :=
      ⟨tag, hctag, (hcIff hdIff).mp haltsWp⟩
    refine lowerCases_sound_generic (lowerCode env c)
      (fun b => HWpMut Δ rt c.retTy JH ρH QH XH b σ)
      (lowerAlts_eq_map env c alts)
      (fun p hp => (inFirstOrderMut_of_mem_alts hc p hp).1)
      (fun p hp => lowerAltsMut_mono hfrag henv alts c hc p hp)
      hrun hsim hm hwpPred ?_
    intro p hp nr nr' ek _ _ _ _ _ hek hsim' hwpP
    exact lowerAltsMut_sound_aux hfrag henv hΓ hret alts c hc hloop hinv hm
      p hp nr nr' ek hek hsim' hwpP
  | .ret a, c, n, n', e, _, _, _, _, _, _, _, ρH, ρL, _, σ, mem, _,
      hrun, hsim, _, hinv, hm, hwp => by
    dsimp only [lowerCode] at hrun
    dsimp only [HWpMut] at hwp
    cases hevH : ρH.evalArgAt a c.retTy with
    | none => rw [hevH] at hwp; exact False.elim hwp
    | some w =>
      rw [hevH] at hwp; dsimp only at hwp
      obtain ⟨la, htyEq, hargRun, hEvLa⟩ := hsim.varRel.evalArgAt hevH
      rw [lm_bind_run] at hrun
      rcases hrun with ⟨la', n1, hlaRun, hpure⟩
      rw [hargRun n] at hlaRun
      injection hlaRun with hlaPair
      have hlaEq : la' = la := (congrArg Prod.fst hlaPair).symm
      rw [hlaEq] at hpure
      obtain ⟨hpe1, hn1Eq⟩ := pure_run_eq hpure
      subst hpe1; subst hn1Eq
      have hevArgs : evalArgs ρL [c.retTy.toTTy] [la] = some (htyEq ▸ w.snd, ()) := by
        rw [evalArgs.eq_2, evalArgs.eq_1, hEvLa]
      exact Sem.wp_ret hevArgs (hsim.postRel w σ hwp htyEq mem hinv hm)
  | .unreach, c, n, n', e, rt, _, _, _, _, _, _, _, ρL, _, σ, mem, _,
      hrun, hsim, _, _, hm, hwp => by
    dsimp only [lowerCode] at hrun
    dsimp only [HWpMut] at hwp
    obtain ⟨hpe1, hnEq⟩ := pure_run_eq hrun
    subst hpe1; subst hnEq
    have himm : LArg.eval ρL i64 (imm64 panicUnreachable) =
        some (BitVec.ofNat 64 panicUnreachable) :=
      LArg.eval_imm_self ρL i64 _
    have hevExit : evalArgs ρL [i64, i64] [c.rt, imm64 panicUnreachable] =
        some (rt, BitVec.ofNat 64 panicUnreachable, ()) := by
      rw [evalArgs.eq_2, evalArgs.eq_2, evalArgs.eq_1, hsim.rtOk, himm]
    exact Sem.wp_exit hevExit (hsim.xpostRel _ σ hwp mem hm)
  | .oset x i y k, c, n, n', e, _, _, _, _, _, _, _, _, _, _, _, _, hc, hrun, hsim, hloop,
      hinv, hm, hwp => by
    dsimp only [LcCode.inFirstOrderMut] at hc
    exact lowerOset_step hrun hsim hinv hm hwp fun ek ρ' nr σ' m' hnr hek hagr hinv' hm' hwpK =>
      lowerCodeMut_sound_aux hfrag henv hΓ hret k c nr n' ek hc hek
        (hsim.transfer hnr hagr (fun _ _ _ => rfl)) hloop hinv' hm' hwpK
  | .uset x i y k, c, n, n', e, _, _, _, _, _, _, _, _, _, _, _, _, hc, hrun, hsim, hloop,
      hinv, hm, hwp => by
    dsimp only [LcCode.inFirstOrderMut] at hc
    exact lowerUset_step hrun hsim hinv hm hwp fun ek ρ' nr σ' m' hnr hek hagr hinv' hm' hwpK =>
      lowerCodeMut_sound_aux hfrag henv hΓ hret k c nr n' ek hc hek
        (hsim.transfer hnr hagr (fun _ _ _ => rfl)) hloop hinv' hm' hwpK
  | .sset x mOff off y ty k, c, n, n', e, _, _, _, _, _, _, _, _, _, _, _, _, hc, hrun, hsim,
      hloop, hinv, hm, hwp => by
    dsimp only [LcCode.inFirstOrderMut] at hc; rw [Bool.and_eq_true] at hc
    exact lowerSset_step hc.1 hrun hsim hinv hm hwp
      fun ek ρ' nr σ' m' hnr hek hagr hinv' hm' hwpK =>
        lowerCodeMut_sound_aux hfrag henv hΓ hret k c nr n' ek hc.2 hek
          (hsim.transfer hnr hagr (fun _ _ _ => rfl)) hloop hinv' hm' hwpK
  | .setTag x cidx k, c, n, n', e, _, _, _, _, _, _, _, _, _, _, _, _, hc, hrun, hsim, hloop,
      hinv, hm, hwp => by
    dsimp only [LcCode.inFirstOrderMut] at hc; rw [Bool.and_eq_true] at hc
    exact lowerSetTag_step hrun hsim hinv hm hwp fun ek ρ' nr σ' m' hnr hek hagr hinv' hm' hwpK =>
      lowerCodeMut_sound_aux hfrag henv hΓ hret k c nr n' ek hc.2 hek
        (hsim.transfer hnr hagr (fun _ _ _ => rfl)) hloop hinv' hm' hwpK
  | .inc x cnt chk k, c, n, n', e, _, _, _, _, _, _, _, ρH, _, _, σ, mem, hc, hrun, hsim, hloop,
      hinv, hm, hwp => by
    dsimp only [lowerCode] at hrun
    dsimp only [LcCode.inFirstOrderMut] at hc
    dsimp only [HWpMut] at hwp
    cases hρ : ρH.getTypedBV64? x with
    | none => rw [hρ] at hwp; exact False.elim hwp
    | some p =>
      rcases p with ⟨ty, addr⟩
      obtain ⟨la, hlu, _, hEvLa⟩ := hsim.varRel.getTypedBV64? hρ
      have hlaId : argIdsBelow la n := ctxIdsBelow_lookup_var hsim.idsOk hlu
      rw [lm_bind_run] at hrun
      rcases hrun with ⟨⟨xa, xt⟩, n1, hvar, hrunInc⟩
      obtain ⟨hn1, hlu2⟩ := ctxVar_run_eq hvar
      subst n1
      rw [hlu] at hlu2; injection hlu2 with hlap
      have hxa : xa = la := (congrArg Prod.fst hlap).symm
      have hxt : xt = ty := (congrArg Prod.snd hlap).symm
      subst hxa; subst hxt
      have hkMono : LMMono (lowerCode env c k) := lowerCodeMut_mono hfrag henv k c hc
      refine emitInc_wp hrunInc hkMono hEvLa hlaId hinv hm ?_
      rw [hρ] at hwp; dsimp only at hwp
      split
      · next hskip =>
        rw [ite_eq_left hskip] at hwp
        intro ek hek
        exact lowerCodeMut_sound_aux hfrag henv hΓ hret k c n n' ek hc hek hsim hloop hinv hm hwp
      · next hnoSkip =>
        rw [ite_eq_right hnoSkip] at hwp
        split
        · next hbit =>
          rw [ite_eq_left hbit] at hwp
          rcases hwp with ⟨rfl, rfl, hwpK⟩
          refine ⟨rfl, rfl, fun ek ρ' J' nr nk hnr hek hagr hJ => ?_⟩
          exact lowerCodeMut_sound_aux hfrag henv hΓ hret k c nr nk ek hc hek
            (HSimInv.transfer hsim hnr hagr hJ) hloop hinv hm hwpK
        · next hnbit =>
          rw [ite_eq_right hnbit] at hwp
          rcases hwp with ⟨idx, hidx, haddr, hwf, _, hwpK⟩
          refine ⟨idx, hidx, haddr, hwf, fun ek ρ' J' nr nk m' hnr hek hagr hJ hinv' hm' => ?_⟩
          exact lowerCodeMut_sound_aux hfrag henv hΓ hret k c nr nk ek hc hek
            (HSimInv.transfer hsim hnr hagr hJ) hloop hinv' hm' hwpK
  | .dec x cnt chk k, c, n, n', e, _, _, _, _, _, _, _, ρH, ρL, JL, σ, mem, hc, hrun, hsim, hloop,
      hinv, hm, hwp => by
    dsimp only [lowerCode] at hrun
    dsimp only [LcCode.inFirstOrderMut] at hc
    dsimp only [HWpMut] at hwp
    cases hρ : ρH.getTypedBV64? x with
    | none => rw [hρ] at hwp; exact False.elim hwp
    | some p =>
      rcases p with ⟨ty, addr⟩
      obtain ⟨la, hlu, _, hEvLa⟩ := hsim.varRel.getTypedBV64? hρ
      have hlaId : argIdsBelow la n := ctxIdsBelow_lookup_var hsim.idsOk hlu
      rw [lm_bind_run] at hrun
      rcases hrun with ⟨⟨xa, xt⟩, n1, hvar, hrunDec⟩
      obtain ⟨hn1, hlu2⟩ := ctxVar_run_eq hvar
      subst n1
      rw [hlu] at hlu2; injection hlu2 with hlap
      have hxa : xa = la := (congrArg Prod.fst hlap).symm
      have hxt : xt = ty := (congrArg Prod.snd hlap).symm
      subst hxa; subst hxt
      have hkMono : LMMono (lowerCode env c k) := lowerCodeMut_mono hfrag henv k c hc
      rw [hρ] at hwp; dsimp only at hwp
      refine emitDec_wp hΓ hkMono cnt n n' e ρL JL σ mem hrunDec hsim.rtOk hsim.idsOk.1
        hEvLa hlaId hinv hm hwp ?_
      intro ek ρ' J' nr nk σ' m' hnr hek hagr hJ hinv' hm' hwpK
      exact lowerCodeMut_sound_aux hfrag henv hΓ hret k c nr nk ek hc hek
        (HSimInv.transfer hsim hnr hagr hJ) hloop hinv' hm' hwpK
  | .del x k, c, n, n', e, _, _, _, _, _, _, _, _, _, _, _, _, hc, hrun, hsim, hloop,
      hinv, hm, hwp => by
    dsimp only [LcCode.inFirstOrderMut] at hc
    exact lowerDel_step hΓ hrun hsim hinv hm hwp fun ek ρ' nr σ' m' hnr hek hagr hinv' hm' hwpK =>
      lowerCodeMut_sound_aux hfrag henv hΓ hret k c nr n' ek hc hek
        (hsim.transfer hnr hagr (fun _ _ _ => rfl)) hloop hinv' hm' hwpK

private theorem lowerAltsMut_sound_aux {m : LcModule} {env : LEnv}
    (hfrag : m.inFirstOrderMutFragment = true) (henv : LEnvOk m env)
    {Δ : HEnv} {Γ : Env} (hΓ : HCallEnvOk m Δ Γ) (hret : HEnv.RetTyped m Δ) :
    ∀ (alts : List (LcPat × LcCode)) (c : LCtx)
      {rt : BitVec 64} {R : Mem 64 → Prop} {QH : HPost} {XH : HXPost}
      {QT : Post [c.retTy.toTTy]} {XT : XPost} {JH : HJEnv} {ρH : HValEnv}
      {σ : HState} {mem : Mem 64},
      LcAlts.inFirstOrderMut m.decls (c.jps.map fun p => (p.1, p.2.2)) alts = true →
      (∀ lbl, c.loop? = some lbl →
        ∃ d, m.decls.find? (·.name == c.fn) = some d ∧ c.params = d.params.map (·.ty)) →
      HInv rt σ → (HState.mem rt σ ⋆ R) mem →
      ∀ p ∈ alts, ∀ (nr nr' : Nat) (ek : LExpr)
        {ρL' : Frontend.C0.VEnv} {JL' : Frontend.C0.JEnv},
        (lowerCode env c p.2).run nr = .ok (ek, nr') →
        HSimInv Δ rt R c nr QH XH QT XT JH ρH ρL' JL' →
        HWpMut Δ rt c.retTy JH ρH QH XH p.2 σ →
        LExpr.wp Γ QT XT ek ρL' JL' mem
  | [] => by
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp
    cases hp
  | (_, b) :: rest => by
    intro c _ _ _ _ _ _ _ _ _ _ hc hloop hinv hm p hp nr nr' ek _ _ hek hsim' hwpP
    dsimp only [LcAlts.inFirstOrderMut] at hc; simp only [Bool.and_eq_true] at hc
    rcases List.mem_cons.mp hp with rfl | hrest
    · exact lowerCodeMut_sound_aux hfrag henv hΓ hret b c nr nr' ek
        hc.1.2 hek hsim' hloop hinv hm hwpP
    · exact lowerAltsMut_sound_aux hfrag henv hΓ hret rest c
        hc.2 hloop hinv hm p hrest nr nr' ek hek hsim' hwpP
end

/-! ## 5. `lowerModule`, Declaration, `ModuleOk`, and `semScc` Soundness -/

private theorem lookup_foldl_cons_mut :
    ∀ (decls : List LcDecl) (acc : List (String × LcDecl)),
      (decls.map (·.name)).Nodup →
      (∀ d ∈ decls, ∀ p ∈ acc, d.name ≠ p.1) →
      (∀ f d, acc.lookup f = some d ↔ (f, d) ∈ acc) →
      ∀ f d, (decls.foldl (fun s x => (x.name, x) :: s) acc).lookup f = some d ↔
        (d ∈ decls ∧ d.name = f) ∨ (f, d) ∈ acc
  | [], acc, _, _, hacc, f, d => by simp [hacc]
  | x :: xs, acc, hnd, hdisj, hacc, f, d => by
    rcases List.nodup_cons.mp hnd with ⟨hxnot, hxsnd⟩
    have hdisj' : ∀ d' ∈ xs, ∀ p ∈ (x.name, x) :: acc, d'.name ≠ p.1 := by
      intro d' hd' p hp
      rcases List.mem_cons.mp hp with rfl | hp'
      · intro heq; exact hxnot (List.mem_map.mpr ⟨d', hd', heq⟩)
      · exact hdisj d' (List.mem_cons_of_mem _ hd') p hp'
    have hacc' : ∀ g d',
        ((x.name, x) :: acc).lookup g = some d' ↔ (g, d') ∈ (x.name, x) :: acc := by
      intro g d'
      dsimp only [List.lookup]
      cases hg : (g == x.name) with
      | true =>
        have heq : g = x.name := eq_of_beq hg
        subst heq
        simp only [Option.some.injEq, List.mem_cons, Prod.mk.injEq, true_and]
        constructor
        · intro h; exact Or.inl h.symm
        · rintro (rfl | hmem)
          · rfl
          · exact False.elim (hdisj x List.mem_cons_self (x.name, d') hmem rfl)
      | false =>
        have hne : x.name ≠ g := fun h => by subst h; simp at hg
        simp only [hacc g d', List.mem_cons, Prod.mk.injEq]
        exact ⟨fun h => Or.inr h, fun h => h.elim (fun h1 => absurd h1.1.symm hne) id⟩
    simp only [List.foldl_cons, lookup_foldl_cons_mut xs ((x.name, x) :: acc) hxsnd hdisj' hacc',
      List.mem_cons, Prod.mk.injEq]
    constructor
    · rintro (⟨hd', rfl⟩ | ⟨rfl, rfl⟩ | hmem)
      · exact Or.inl ⟨Or.inr hd', rfl⟩
      · exact Or.inl ⟨Or.inl rfl, rfl⟩
      · exact Or.inr hmem
    · rintro (⟨rfl | hd', rfl⟩ | hmem)
      · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
      · exact Or.inl ⟨hd', rfl⟩
      · exact Or.inr (Or.inr hmem)

private theorem firstOrderLEnv_mut_ok {m : LcModule} (hfrag : m.inFirstOrderMutFragment = true) :
    LEnvOk m (firstOrderLEnv m) := by
  simp only [LcModule.inFirstOrderMutFragment, Bool.and_eq_true] at hfrag
  have hnd := nodup_of_symsNodup hfrag.1.1
  intro f d
  have h := lookup_foldl_cons_mut m.decls [] hnd (fun _ _ _ hp => by cases hp)
    (fun _ _ => by simp [List.lookup]) f d
  simpa [firstOrderLEnv] using h

/-- Full body simulation theorem for `inFirstOrderMutFragment` modules. -/
public theorem lowerCodeMut_sound {m : LcModule} (hfrag : m.inFirstOrderMutFragment = true) :
    HCodeMutSim m (firstOrderLEnv m) := by
  intro Δ Γ rt R c n n' code e QH XH QT XT JH ρH ρL JL σ mem
    hΓ hret hc hrun hsim hloop hinv hm hwp
  exact lowerCodeMut_sound_aux hfrag (firstOrderLEnv_mut_ok hfrag) hΓ hret code c n n' e
    hc hrun hsim hloop hinv hm hwp

end LeanQbe.T.LeanLCNF.Perceus
