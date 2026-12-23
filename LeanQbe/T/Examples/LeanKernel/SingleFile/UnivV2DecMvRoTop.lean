/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2DriverWpRo
public import LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpCanon
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2DriverWpTopBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivDecodeHelpersWp2
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivDecodeHelpersWp7
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2CapstoneWireGates
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivArenaDriverWpModeV
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2DecMvRoGlue
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2DecMvRoLifts
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2DecMvRoBlob
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2DecMvRoSpec
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivDecodeHelpersWp8
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivDecodeHelpersWp9
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Unconditional Arch-Free Closure of `lk_sf_decode_mode_v_blob` on `.rodata`
(`SingleFile/UnivV2DecMvRoTop`)

100% architecture-free (`0` ISA imports `#eval` guard, `set_option framecalc.check true`,
`set_option autoImplicit false`, `XPost := False`, `<= std3`, `100%` direct `#assert_std3`,
`0` `sorry`, `0` `unsafe`, `0` `maxHeartbeats`, ZERO new public/open `structure`/`inductive`/
`class`/`abbrev .*Hyp`) unconditional closure of Gap 1 (`hDecMvRo`):

- `sfCanonΓL1_has_decode_mode_v_blob_ro`: proves
  `(sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_sf_decode_mode_v_blob"
     (lkSfV2RoDisjSpec ro.mem (univDecodeModeVBlobRoSpec ro lkDecodeModel))`
  for EVERY `ro : RoState`!
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2DecMvRoTop

open _root_.Std _root_.Std.ExtHashMap
open LeanQbe.T LeanQbe.T.LinkRec LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Growable.Src.MultiHeap
open LeanQbe.T.Examples.LeanKernel
open SingleFile SingleFile.Kernel SingleFile.FullWpCanon SingleFile.FullWpDecode
open SingleFile.Decode SingleFile.UnivDecodeSpec
open SingleFile.UnivDecodeBridgeWpBase
open SingleFile.UnivDecodeHelpersWp SingleFile.UnivDecodeHelpersWp2
open SingleFile.UnivDecodeHelpersWp7 SingleFile.UnivV2CapstoneWireGates
open SingleFile.UnivArenaDriverWpModeV
open SingleFile.UnivDecodeHelpersWp8 SingleFile.UnivDecodeHelpersWp9
open SingleFile.UnivV2DriverWpRo SingleFile.UnivV2DriverWpTopBase
open SingleFile.UnivV2DecMvRoGlue SingleFile.UnivV2DecMvRoLifts
open SingleFile.UnivV2DecMvRoBlob SingleFile.UnivV2DecMvRoSpec
open scoped LeanQbe.T.FC

#eval show Lean.Elab.Command.CommandElabM Unit from do
  let env ← Lean.getEnv
  let arch := env.header.moduleNames.filter fun nm =>
    let s := nm.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivV2DecMvRoTop leaked arch imports: {arch.toList}"

/-! ## 5. `drCheckPlain` Checker (`drCallPreFreeMv`) & `dr_roLifted_dec_mode_v_spec` -/

private def drCallPreFreeMv (roMem : Mem 64) : DrCallPreFn :=
  fun f a xs _ => f = "lk_sf_free_mode_v_spec" →
    ∀ h : a = [i64, i64], drNotInRo roMem (h ▸ xs).2.1 72

private def drCallPostPlain (roMem : Mem 64) : DrCallPostFn :=
  fun f a b xs _ r _ => drCallAllocGuard roMem f a b xs r

private inductive DrPlainVal : Type
  | top
  | var (vid : Nat)
  | ptr (id : Nat) (off : Nat)
  | mul32 (iVid : Nat)
  | alloc80 (vid : Nat)
  | ptr80 (vid : Nat) (off : Nat)
  | allocArr32 (pVid : Nat) (lVid : Nat)
  | arr32Elem (pVid : Nat) (lVid : Nat) (iVid : Nat) (off : Nat)
  | bUltVar (iVid : Nat) (lVid : Nat)
  | bUltConst (c : Nat) (vid : Nat)
  | bUleConst (vid : Nat) (c : Nat)
  | bEqZero (vid : Nat)
  | bNeZero (vid : Nat)
  deriving DecidableEq

private inductive DrPlainFact : Type
  | nz (vid : Nat)
  | ltVar (iVid : Nat) (lVid : Nat)
  | le256 (vid : Nat)
  deriving DecidableEq

private def drPlainValLt (n : Nat) : DrPlainVal → Prop
  | .top | .ptr _ _ => True
  | .var v | .mul32 v | .alloc80 v | .ptr80 v _ | .bUltConst _ v
  | .bUleConst v _ | .bEqZero v | .bNeZero v => v < n
  | .allocArr32 p l | .bUltVar p l => p < n ∧ l < n
  | .arr32Elem p l i _ => p < n ∧ l < n ∧ i < n

private theorem drPlainValLt_mono {n m : Nat} (hle : n ≤ m) :
    ∀ {av : DrPlainVal}, drPlainValLt n av → drPlainValLt m av
  | .top, _ | .ptr _ _, _ => trivial
  | .var _, h | .mul32 _, h | .alloc80 _, h | .ptr80 _ _, h | .bUltConst _ _, h
  | .bUleConst _ _, h | .bEqZero _, h | .bNeZero _, h => Nat.lt_of_lt_of_le h hle
  | .allocArr32 _ _, ⟨h1, h2⟩ | .bUltVar _ _, ⟨h1, h2⟩ =>
      ⟨Nat.lt_of_lt_of_le h1 hle, Nat.lt_of_lt_of_le h2 hle⟩
  | .arr32Elem _ _ _ _, ⟨h1, h2, h3⟩ =>
      ⟨Nat.lt_of_lt_of_le h1 hle, Nat.lt_of_lt_of_le h2 hle, Nat.lt_of_lt_of_le h3 hle⟩

private def drPlainFactLt (n : Nat) : DrPlainFact → Prop
  | .nz v | .le256 v => v < n
  | .ltVar a b => a < n ∧ b < n

private theorem drPlainFactLt_mono {n m : Nat} (hle : n ≤ m) :
    ∀ {f : DrPlainFact}, drPlainFactLt n f → drPlainFactLt m f
  | .nz _, h | .le256 _, h => Nat.lt_of_lt_of_le h hle
  | .ltVar _ _, ⟨h1, h2⟩ => ⟨Nat.lt_of_lt_of_le h1 hle, Nat.lt_of_lt_of_le h2 hle⟩

private def drPlainValSem64 (roMem : Mem 64) (bases : List (BitVec 64 × Nat))
    (env : Nat → BitVec 64) (av : DrPlainVal) (v : BitVec 64) : Prop :=
  match av with
  | .top => True
  | .var vid => v = env vid
  | .ptr id off =>
      match bases[id]? with
      | some (b, _) => v = b + BitVec.ofNat 64 off
      | none => False
  | .mul32 iVid => v = env iVid * 32#64
  | .alloc80 vid => v = env vid ∧ (v = 0#64 ∨ drNotInRo roMem v 80)
  | .ptr80 vid off =>
      v = env vid + BitVec.ofNat 64 off ∧ (env vid = 0#64 ∨ drNotInRo roMem (env vid) 80)
  | .allocArr32 pVid lVid =>
      v = env pVid ∧ (v = 0#64 ∨ drNotInRo roMem v ((env lVid).toNat * 32))
  | .arr32Elem pVid lVid iVid off =>
      v = env pVid + env iVid * 32#64 + BitVec.ofNat 64 off ∧
      (env pVid = 0#64 ∨ drNotInRo roMem (env pVid) ((env lVid).toNat * 32))
  | _ => False

private def drPlainValSemBool (env : Nat → BitVec 64) (av : DrPlainVal) (b : Bool) : Prop :=
  match av with
  | .top => True
  | .bUltVar iVid lVid => b = (env iVid).ult (env lVid)
  | .bUltConst c vid => b = (BitVec.ofNat 64 c).ult (env vid)
  | .bUleConst vid c => b = (env vid).ule (BitVec.ofNat 64 c)
  | .bEqZero vid => b = decide (env vid = 0#64)
  | .bNeZero vid => b = !decide (env vid = 0#64)
  | _ => False

private def drPlainValSem (roMem : Mem 64) (bases : List (BitVec 64 × Nat))
    (env : Nat → BitVec 64) : {t : Ty} → DrPlainVal → Val t → Prop
  | .bits k, av, v =>
      if h : k = 64 then drPlainValSem64 roMem bases env av (h ▸ v) else av = .top
  | .bool, av, b => drPlainValSemBool env av b
  | .float _, av, _ => av = .top
  | .pair _ _, av, _ => av = .top

private def drPlainFactSem (env : Nat → BitVec 64) : DrPlainFact → Prop
  | .nz vid => env vid ≠ 0#64
  | .ltVar a b => (env a).toNat < (env b).toNat
  | .le256 vid => (env vid).toNat ≤ 256

private def drPEnvUpd (env : Nat → BitVec 64) (n : Nat) (v : BitVec 64) : Nat → BitVec 64 :=
  fun k => if k = n then v else env k

private theorem drPlainValSem_top {roMem : Mem 64} {bases : List (BitVec 64 × Nat)}
    {env : Nat → BitVec 64} {t : Ty} (v : Val t) : drPlainValSem roMem bases env .top v := by
  cases t with
  | bool => trivial
  | bits k =>
    dsimp only [drPlainValSem]; by_cases hk : k = 64
    · rw [dite_eq_left hk]; trivial
    · rw [dite_eq_right hk]
  | float _ => rfl
  | pair _ _ => rfl

private theorem drPlainValSem_upd {roMem : Mem 64} {bases : List (BitVec 64 × Nat)}
    {env : Nat → BitVec 64} {n : Nat} {w : BitVec 64} {t : Ty} {av : DrPlainVal} {v : Val t}
    (hlt : drPlainValLt n av) (hsem : drPlainValSem roMem bases env av v) :
    drPlainValSem roMem bases (drPEnvUpd env n w) av v := by
  cases t with
  | bool =>
    cases av <;>
      dsimp only [drPlainValSem, drPlainValSemBool, drPlainValLt, drPEnvUpd] at hlt hsem ⊢ <;>
      try exact hsem
    · rw [ite_eq_right (Nat.ne_of_lt hlt.1), ite_eq_right (Nat.ne_of_lt hlt.2)]; exact hsem
    · rw [ite_eq_right (Nat.ne_of_lt hlt)]; exact hsem
    · rw [ite_eq_right (Nat.ne_of_lt hlt)]; exact hsem
    · simp only [ite_eq_right (Nat.ne_of_lt hlt)]; exact hsem
    · simp only [ite_eq_right (Nat.ne_of_lt hlt)]; exact hsem
  | bits k =>
    dsimp only [drPlainValSem] at hsem ⊢
    by_cases hk : k = 64
    · rw [dite_eq_left hk] at hsem ⊢
      cases av <;> dsimp only [drPlainValSem64, drPlainValLt, drPEnvUpd] at hlt hsem ⊢ <;>
        try exact hsem
      · rw [ite_eq_right (Nat.ne_of_lt hlt)]; exact hsem
      · rw [ite_eq_right (Nat.ne_of_lt hlt)]; exact hsem
      · rw [ite_eq_right (Nat.ne_of_lt hlt)]; exact hsem
      · rw [ite_eq_right (Nat.ne_of_lt hlt)]; exact hsem
      · rw [ite_eq_right (Nat.ne_of_lt hlt.1), ite_eq_right (Nat.ne_of_lt hlt.2)]; exact hsem
      · rw [ite_eq_right (Nat.ne_of_lt hlt.1), ite_eq_right (Nat.ne_of_lt hlt.2.1),
            ite_eq_right (Nat.ne_of_lt hlt.2.2)]; exact hsem
    · rw [dite_eq_right hk] at hsem ⊢; exact hsem
  | float _ => exact hsem
  | pair _ _ => exact hsem

private theorem drPlainFactSem_upd {env : Nat → BitVec 64} {n : Nat} {w : BitVec 64}
    {f : DrPlainFact} (hlt : drPlainFactLt n f) (hsem : drPlainFactSem env f) :
    drPlainFactSem (drPEnvUpd env n w) f := by
  cases f <;> dsimp only [drPlainFactSem, drPlainFactLt, drPEnvUpd] at hlt hsem ⊢
  · rw [ite_eq_right (Nat.ne_of_lt hlt)]; exact hsem
  · rw [ite_eq_right (Nat.ne_of_lt hlt.1), ite_eq_right (Nat.ne_of_lt hlt.2)]; exact hsem
  · rw [ite_eq_right (Nat.ne_of_lt hlt)]; exact hsem

private def drPOpIsTotal {sig rs : List Ty} : OpCode sig rs → Bool
  | .udiv _ | .sdiv _ | .urem _ | .srem _
  | .fadd _ | .fsub _ | .fmul _ | .fdiv _ | .ffma _ | .fsqrt _
  | .fptoui _ _ | .fptosi _ _ | .fcvt _ _ | .vfcvt _ _ => false
  | _ => true

private theorem dr_pOpCode_wp_of_total {sig rs : List Ty} (code : OpCode sig rs)
    (htot : drPOpIsTotal code = true) (xs : Tup Val sig) (post : Tup Val rs → Prop)
    (h : ∀ r, post r) : code.wp xs post := by
  cases code <;> try (subst_vars)
  all_goals dsimp only [drPOpIsTotal, OpCode.wp] at htot ⊢
  all_goals first | exact Bool.noConfusion htot | exact h _

private def drPFreshTup (n : Nat) : (ts : List Ty) → Nat × Tup (fun _ => DrPlainVal) ts
  | [] => (n, ())
  | t :: ts =>
    match t with
    | .bits k =>
      if k = 64 then let (n', rest) := drPFreshTup (n + 1) ts; (n', (.var n, rest))
      else let (n', rest) := drPFreshTup n ts; (n', (.top, rest))
    | _ => let (n', rest) := drPFreshTup n ts; (n', (.top, rest))

private def drPFreshEnv (env : Nat → BitVec 64) (n : Nat) :
    {ts : List Ty} → Tup Val ts → Nat → BitVec 64
  | [], () => env
  | .bits k :: _, (v, rest) =>
    if h : k = 64 then drPFreshEnv (drPEnvUpd env n (h ▸ v)) (n + 1) rest
    else drPFreshEnv env n rest
  | .bool :: _, (_, rest) => drPFreshEnv env n rest
  | .float _ :: _, (_, rest) => drPFreshEnv env n rest
  | .pair _ _ :: _, (_, rest) => drPFreshEnv env n rest

private def drPEvalAdd (a b : Arg (fun _ => DrPlainVal) (.bits 64)) : Option DrPlainVal :=
  let pair (x y : Arg (fun _ => DrPlainVal) (.bits 64)) : Option DrPlainVal :=
    match x, y with
    | .var (.ptr id off), .imm c =>
        if off + c.toNat < 2 ^ 64 then some (.ptr id (off + c.toNat)) else none
    | .var (.alloc80 vid), .imm c =>
        if c.toNat < 2 ^ 64 then some (.ptr80 vid c.toNat) else none
    | .var (.ptr80 vid off), .imm c =>
        if off + c.toNat < 2 ^ 64 then some (.ptr80 vid (off + c.toNat)) else none
    | .var (.allocArr32 pVid lVid), .var (.mul32 iVid) => some (.arr32Elem pVid lVid iVid 0)
    | .var (.arr32Elem pVid lVid iVid off), .imm c =>
        if off + c.toNat < 2 ^ 64 then some (.arr32Elem pVid lVid iVid (off + c.toNat)) else none
    | _, _ => none
  match pair a b with | some r => some r | none => pair b a

private def drPVidOf (x : Arg (fun _ => DrPlainVal) (.bits 64)) : Option Nat :=
  match x with
  | .var (.alloc80 v) | .var (.allocArr32 v _) | .var (.var v) => some v
  | _ => none

private def drPEvalCmp (o : CmpOp) (a b : Arg (fun _ => DrPlainVal) (.bits 64)) : DrPlainVal :=
  match o, a, b with
  | .ult, .var (.var iVid), .var (.var lVid) => .bUltVar iVid lVid
  | .ult, .imm c, .var (.var vid) => .bUltConst c.toNat vid
  | .ugt, .var (.var vid), .imm c => .bUltConst c.toNat vid
  | .ule, .var (.var vid), .imm c => .bUleConst vid c.toNat
  | .eq, x, .imm c =>
    if c = 0#64 then match drPVidOf x with | some v => .bEqZero v | none => .top else .top
  | .eq, .imm c, x =>
    if c = 0#64 then match drPVidOf x with | some v => .bEqZero v | none => .top else .top
  | .ne, x, .imm c =>
    if c = 0#64 then match drPVidOf x with | some v => .bNeZero v | none => .top else .top
  | .ne, .imm c, x =>
    if c = 0#64 then match drPVidOf x with | some v => .bNeZero v | none => .top else .top
  | _, _, _ => .top

private def drPEvalCode {sig rs : List Ty} (code : OpCode sig rs)
    (args : Tup (Arg (fun _ => DrPlainVal)) sig) (n : Nat) : Nat × Tup (fun _ => DrPlainVal) rs :=
  match code, args with
  | .copy (.bits k), (a, ()) =>
    if h : k = 64 then
      match h ▸ a with | .var v => (n, (v, ())) | .imm _ => drPFreshTup n [.bits k]
    else drPFreshTup n [.bits k]
  | .add (.bits k), (a, b, ()) =>
    if h : k = 64 then
      match drPEvalAdd (h ▸ a) (h ▸ b) with
      | some v => (n, (v, ()))
      | none => (n + 1, (.var n, ()))
    else drPFreshTup n [.bits k]
  | .mul (.bits k), (a, b, ()) =>
    if h : k = 64 then
      match h ▸ a, h ▸ b with
      | .var (.var iVid), .imm c =>
        if c = 32#64 then (n, (.mul32 iVid, ())) else (n + 1, (.var n, ()))
      | .imm c, .var (.var iVid) =>
        if c = 32#64 then (n, (.mul32 iVid, ())) else (n + 1, (.var n, ()))
      | _, _ => (n + 1, (.var n, ()))
    else drPFreshTup n [.bits k]
  | .shl (.bits k), (a, b, ()) =>
    if h : k = 64 then
      match h ▸ a, h ▸ b with
      | .var (.var iVid), .imm c =>
        if c = 5#64 then (n, (.mul32 iVid, ())) else (n + 1, (.var n, ()))
      | _, _ => (n + 1, (.var n, ()))
    else drPFreshTup n [.bits k]
  | .cmp o (.bits k) mTy _, (a, b, ()) =>
    if h : k = 64 then (n, (drPEvalCmp o (h ▸ a) (h ▸ b), ())) else drPFreshTup n [mTy]
  | _, _ => drPFreshTup n rs

private def drPCheckStore (baseLens : List Nat) (facts : List DrPlainFact) (t : Ty)
    (a : Arg (fun _ => DrPlainVal) i64) : Bool :=
  match a with
  | .var (.ptr id off) =>
    match baseLens[id]? with | some len => decide (off + t.bytes ≤ len) | none => false
  | .var (.alloc80 vid) => facts.contains (.nz vid) && decide (t.bytes ≤ 80)
  | .var (.ptr80 vid off) => facts.contains (.nz vid) && decide (off + t.bytes ≤ 80)
  | .var (.arr32Elem pVid lVid iVid off) =>
    facts.contains (.nz pVid) && facts.contains (.ltVar iVid lVid) && decide (off + t.bytes ≤ 32)
  | _ => false

private def drPCheckCallPre (baseLens : List Nat) (f : Sym) {as : List Ty}
    (args : Tup (Arg (fun _ => DrPlainVal)) as) : Bool :=
  if f = "lk_sf_free_mode_v_spec" then
    match as, args with
    | [.bits 64, .bits 64], (_, .var (.ptr id 0), ()) =>
      match baseLens[id]? with | some len => decide (72 ≤ len) | none => false
    | _, _ => false
  else true

private def drPCallRes (facts : List DrPlainFact) (f : Sym) {as bs : List Ty}
    (args : Tup (Arg (fun _ => DrPlainVal)) as) (n : Nat) : Nat × Tup (fun _ => DrPlainVal) bs :=
  if f = "c0_mheap_malloc" then
    match as, bs, args with
    | [.bits 64, .bits 64], [.bits 64], (_, .imm c, ()) =>
      if c = 80#64 then (n + 1, (.alloc80 n, ())) else (n + 1, (.var n, ()))
    | [.bits 64, .bits 64], [.bits 64], (_, .var (.mul32 lVid), ()) =>
      if facts.contains (.le256 lVid) then (n + 1, (.allocArr32 n lVid, ()))
      else (n + 1, (.var n, ()))
    | _, bs, _ => drPFreshTup n bs
  else drPFreshTup n bs

private def drPBranchFacts (c : Arg (fun _ => DrPlainVal) .bool) :
    List DrPlainFact × List DrPlainFact :=
  match c with
  | .var (.bUltVar a b) => ([.ltVar a b], [])
  | .var (.bUltConst k v) => if k = 256 then ([], [.le256 v]) else ([], [])
  | .var (.bUleConst v k) => if k = 256 then ([.le256 v], []) else ([], [])
  | .var (.bEqZero v) => ([], [.nz v])
  | .var (.bNeZero v) => ([.nz v], [])
  | _ => ([], [])

private def drPUnitJs : (sig : List (List Ty)) → Tup (fun _ => Unit) sig
  | [] => ()
  | _ :: sig => ((), drPUnitJs sig)

private def drPTrueJs : (sig : List (List Ty)) → Tup Cont sig
  | [] => ()
  | _ :: sig => (fun _ _ => True, drPTrueJs sig)

private def drCheckPBlocksAux {rs : List Ty}
    (checkE : Nat → Expr (fun _ => DrPlainVal) (fun _ => Unit) rs → Bool) (n : Nat) :
    {sig : List (List Ty)} → Blocks (fun _ => DrPlainVal) (fun _ => Unit) rs sig → Bool
  | [], .nil => true
  | ts :: _, .cons b bs =>
    let (n', xs) := drPFreshTup n ts
    checkE n' (b xs) && drCheckPBlocksAux checkE n bs

private def drCheckPlain (baseLens : List Nat) :
    Nat → List DrPlainFact → Nat → {rs : List Ty} →
      Expr (fun _ => DrPlainVal) (fun _ => Unit) rs → Bool
  | 0, _, _, _, _ => false
  | fuel + 1, facts, n, _, e =>
    match e with
    | .let_ op k =>
      if !drPOpIsTotal op.code then false
      else let (n', res) := drPEvalCode op.code op.args n
        drCheckPlain baseLens fuel facts n' (k res)
    | .roAddr _ _ | .fnAddr _ _ | .callInd _ _ _ | .jump _ _ | .ret _ | .exit _ _ | .hlt => true
    | .load _ _ k => drCheckPlain baseLens fuel facts n (k .top)
    | .store (t := t) _ a k =>
      drPCheckStore baseLens facts t a && drCheckPlain baseLens fuel facts n k
    | .call f args k _ =>
      drPCheckCallPre baseLens f args &&
        let (n', res) := drPCallRes facts f args n; drCheckPlain baseLens fuel facts n' (k res)
    | .callTable _ _ _ _ | .stackalloc _ _ _ _ => false
    | .jnz c t e =>
      let (ft, fe) := drPBranchFacts c
      drCheckPlain baseLens fuel (ft ++ facts) n t && drCheckPlain baseLens fuel (fe ++ facts) n e
    | .group bodies k =>
      drCheckPBlocksAux (fun n' e' => drCheckPlain baseLens fuel facts n' e') n
        (bodies (drPUnitJs _)) &&
        drCheckPlain baseLens fuel facts n (k (drPUnitJs _))

private def drPCtxSem (roMem : Mem 64) (bases : List (BitVec 64 × Nat)) (env : Nat → BitVec 64)
    (n : Nat) (G : Ctx (fun _ => DrPlainVal) Val) : Prop :=
  ∀ p ∈ G, drPlainValLt n p.2.1 ∧ drPlainValSem roMem bases env p.2.1 p.2.2

private def drPFactsSem (env : Nat → BitVec 64) (n : Nat) (facts : List DrPlainFact) : Prop :=
  ∀ f ∈ facts, drPlainFactLt n f ∧ drPlainFactSem env f

private theorem drPCtxSem_upd {roMem : Mem 64} {bases : List (BitVec 64 × Nat)}
    {env : Nat → BitVec 64} {n : Nat} {w : BitVec 64} {G : Ctx (fun _ => DrPlainVal) Val}
    (hG : drPCtxSem roMem bases env n G) :
    drPCtxSem roMem bases (drPEnvUpd env n w) (n + 1) G :=
  fun p hp => let ⟨h1, h2⟩ := hG p hp
    ⟨drPlainValLt_mono (Nat.le_succ n) h1, drPlainValSem_upd h1 h2⟩

private theorem drPFactsSem_upd {env : Nat → BitVec 64} {n : Nat} {w : BitVec 64}
    {facts : List DrPlainFact} (hF : drPFactsSem env n facts) :
    drPFactsSem (drPEnvUpd env n w) (n + 1) facts :=
  fun f hf => let ⟨h1, h2⟩ := hF f hf
    ⟨drPlainFactLt_mono (Nat.le_succ n) h1, drPlainFactSem_upd h1 h2⟩

private theorem drPCtxSem_cons_var {roMem : Mem 64} {bases : List (BitVec 64 × Nat)}
    {env : Nat → BitVec 64} {n : Nat} {v : BitVec 64} {G : Ctx (fun _ => DrPlainVal) Val}
    (hG : drPCtxSem roMem bases env n G) :
    drPCtxSem roMem bases (drPEnvUpd env n v) (n + 1) (⟨i64, .var n, v⟩ :: G) := by
  intro p hp; rcases List.mem_cons.mp hp with rfl | hp'
  · exact ⟨Nat.lt_succ_self n, by dsimp only [drPlainValSem, drPlainValSem64, drPEnvUpd]; simp⟩
  · exact drPCtxSem_upd hG p hp'

private theorem drPCtxSem_cons_any {roMem : Mem 64} {bases : List (BitVec 64 × Nat)}
    {env : Nat → BitVec 64} {n : Nat} {t : Ty} {av : DrPlainVal} {v : Val t}
    {G : Ctx (fun _ => DrPlainVal) Val} (hG : drPCtxSem roMem bases env n G)
    (hlt : drPlainValLt n av) (hsem : drPlainValSem roMem bases env av v) :
    drPCtxSem roMem bases env n (⟨t, av, v⟩ :: G) := by
  intro p hp; rcases List.mem_cons.mp hp with rfl | hp'; exact ⟨hlt, hsem⟩; exact hG p hp'

private theorem drPFreshTup_sem {roMem : Mem 64} {bases : List (BitVec 64 × Nat)}
    {facts : List DrPlainFact} :
    ∀ {ts : List Ty} {n : Nat} {env : Nat → BitVec 64} {G : Ctx (fun _ => DrPlainVal) Val}
      (xs : Tup Val ts), drPCtxSem roMem bases env n G → drPFactsSem env n facts →
      let (n', absXs) := drPFreshTup n ts
      let env' := drPFreshEnv env n xs
      drPCtxSem roMem bases env' n' (Tup.zip absXs xs ++ G) ∧ drPFactsSem env' n' facts
  | [], _, _, _, (), hG, hF => ⟨hG, hF⟩
  | t :: ts, n, env, G, (v, rest), hG, hF => by
    have hPerm : ∀ {env' : Nat → BitVec 64} {n' : Nat} {av : DrPlainVal}
        {absRest : Tup (fun _ => DrPlainVal) ts},
        drPCtxSem roMem bases env' n' (Tup.zip absRest rest ++ ⟨t, av, v⟩ :: G) →
        drPCtxSem roMem bases env' n' ((⟨t, av, v⟩ :: Tup.zip absRest rest) ++ G) := by
      intro env' n' av absRest h p hp
      rcases List.mem_append.mp hp with h1 | h2
      · rcases List.mem_cons.mp h1 with rfl | h1'
        · exact h _ (List.mem_append_right _ List.mem_cons_self)
        · exact h _ (List.mem_append_left _ h1')
      · exact h _ (List.mem_append_right _ (List.mem_cons_of_mem _ h2))
    cases t with
    | bits k =>
      dsimp only [drPFreshTup, drPFreshEnv]
      by_cases hk : k = 64
      · subst hk; rw [ite_eq_left rfl, dite_eq_left rfl]
        have hIH := drPFreshTup_sem (roMem := roMem) (bases := bases) (facts := facts) rest
          (drPCtxSem_cons_var (v := v) hG) (drPFactsSem_upd (w := v) hF)
        exact ⟨hPerm hIH.1, hIH.2⟩
      · rw [ite_eq_right hk, dite_eq_right hk]
        have hIH := drPFreshTup_sem (roMem := roMem) (bases := bases) (facts := facts) rest
          (drPCtxSem_cons_any (av := .top) hG trivial (drPlainValSem_top v)) hF
        exact ⟨hPerm hIH.1, hIH.2⟩
    | bool | float _ | pair _ _ =>
      have hIH := drPFreshTup_sem (roMem := roMem) (bases := bases) (facts := facts) rest
        (drPCtxSem_cons_any (av := .top) hG trivial (drPlainValSem_top v)) hF
      exact ⟨hPerm hIH.1, hIH.2⟩

private theorem dr_parg_var64 {roMem : Mem 64} {bases : List (BitVec 64 × Nat)}
    {env : Nat → BitVec 64} {n : Nat} {G : Ctx (fun _ => DrPlainVal) Val}
    (hG : drPCtxSem roMem bases env n G) {av : DrPlainVal} {a2 : Arg Val i64}
    (hrel : ArgRel G i64 (.var av) a2) :
    drPlainValLt n av ∧ drPlainValSem64 roMem bases env av a2.val := by
  cases hrel with | var hmem =>
    have ⟨h1, h2⟩ := hG _ hmem; dsimp only [drPlainValSem] at h2; rw [dite_eq_left rfl] at h2
    exact ⟨h1, h2⟩

private theorem dr_parg_varBool {roMem : Mem 64} {bases : List (BitVec 64 × Nat)}
    {env : Nat → BitVec 64} {n : Nat} {G : Ctx (fun _ => DrPlainVal) Val}
    (hG : drPCtxSem roMem bases env n G) {av : DrPlainVal} {a2 : Arg Val .bool}
    (hrel : ArgRel G .bool (.var av) a2) :
    drPlainValLt n av ∧ drPlainValSemBool env av a2.val := by
  cases hrel with | var hmem => exact hG _ hmem

private theorem dr_parg_imm {G : Ctx (fun _ => DrPlainVal) Val} {t : Ty} {c : Val t}
    {a2 : Arg Val t} (hrel : ArgRel G t (.imm c) a2) : a2.val = c := by cases hrel; rfl

private theorem dr_pEvalAdd_sound {roMem : Mem 64} {bases : List (BitVec 64 × Nat)}
    {env : Nat → BitVec 64} {n : Nat} {G : Ctx (fun _ => DrPlainVal) Val}
    (hG : drPCtxSem roMem bases env n G)
    {a1 b1 : Arg (fun _ => DrPlainVal) (.bits 64)} {a2 b2 : Arg Val (.bits 64)}
    (ha : ArgRel G i64 a1 a2) (hb : ArgRel G i64 b1 b2) {av : DrPlainVal}
    (hEv : drPEvalAdd a1 b1 = some av) :
    drPlainValLt n av ∧ drPlainValSem64 roMem bases env av (a2.val + b2.val) := by
  have hPair : ∀ {x1 y1 : Arg (fun _ => DrPlainVal) (.bits 64)} {x2 y2 : Arg Val (.bits 64)},
      ArgRel G i64 x1 x2 → ArgRel G i64 y1 y2 →
      (match x1, y1 with
       | .var (.ptr id off), .imm c =>
           if off + c.toNat < 2 ^ 64 then some (.ptr id (off + c.toNat)) else none
       | .var (.alloc80 vid), .imm c =>
           if c.toNat < 2 ^ 64 then some (.ptr80 vid c.toNat) else none
       | .var (.ptr80 vid off), .imm c =>
           if off + c.toNat < 2 ^ 64 then some (.ptr80 vid (off + c.toNat)) else none
       | .var (.allocArr32 pVid lVid), .var (.mul32 iVid) => some (.arr32Elem pVid lVid iVid 0)
       | .var (.arr32Elem pVid lVid iVid off), .imm c =>
           if off + c.toNat < 2 ^ 64 then some (.arr32Elem pVid lVid iVid (off + c.toNat)) else none
       | _, _ => none) = some av →
      drPlainValLt n av ∧ drPlainValSem64 roMem bases env av (x2.val + y2.val) := by
    intro x1 y1 x2 y2 hx hy hp
    cases x1 with
    | imm _ => cases hp
    | var vx =>
      cases y1 with
      | imm c =>
        have hye := dr_parg_imm hy; rw [hye]
        cases vx <;> dsimp only at hp <;> try cases hp
        · rename_i id off; have ⟨_, hxs⟩ := dr_parg_var64 hG hx
          split at hp <;> try cases hp
          refine ⟨trivial, ?_⟩; dsimp only [drPlainValSem64] at hxs ⊢
          cases hbd : bases[id]? with
          | none => rw [hbd] at hxs; exact hxs
          | some p =>
            rw [hbd] at hxs; rw [hxs]
            have : BitVec.ofNat 64 (off + c.toNat) = BitVec.ofNat 64 off + c := by bv_omega
            rw [this, BitVec.add_assoc]
        · rename_i vid; have ⟨hxl, hxs⟩ := dr_parg_var64 hG hx
          split at hp <;> try cases hp
          dsimp only [drPlainValSem64] at hxs ⊢
          exact ⟨hxl, by rw [hxs.1, BitVec.ofNat_toNat]; simp [BitVec.setWidth_eq], hxs.1 ▸ hxs.2⟩
        · rename_i vid off; have ⟨hxl, hxs⟩ := dr_parg_var64 hG hx
          split at hp <;> try cases hp
          dsimp only [drPlainValSem64] at hxs ⊢
          have : BitVec.ofNat 64 (off + c.toNat) = BitVec.ofNat 64 off + c := by bv_omega
          exact ⟨hxl, by rw [hxs.1, this, BitVec.add_assoc], hxs.2⟩
        · rename_i pVid lVid iVid off; have ⟨hxl, hxs⟩ := dr_parg_var64 hG hx
          split at hp <;> try cases hp
          dsimp only [drPlainValSem64] at hxs ⊢
          have : BitVec.ofNat 64 (off + c.toNat) = BitVec.ofNat 64 off + c := by bv_omega
          exact ⟨hxl, by rw [hxs.1, this, BitVec.add_assoc], hxs.2⟩
      | var vy =>
        cases vx <;> cases vy <;> dsimp only at hp <;> try cases hp
        rename_i pVid lVid iVid
        have ⟨hxl, hxs⟩ := dr_parg_var64 hG hx; have ⟨hyl, hys⟩ := dr_parg_var64 hG hy
        dsimp only [drPlainValSem64] at hxs hys ⊢
        refine ⟨⟨hxl.1, hxl.2, hyl⟩, ?_, hxs.1 ▸ hxs.2⟩
        rw [hxs.1, hys]
        change env pVid + env iVid * 32#64 = env pVid + env iVid * 32#64 + 0#64
        rw [BitVec.add_zero]
  dsimp only [drPEvalAdd] at hEv; split at hEv
  · cases hEv; exact hPair ha hb ‹_›
  · rw [BitVec.add_comm]; exact hPair hb ha hEv

private theorem dr_pEvalCmp_sound {roMem : Mem 64} {bases : List (BitVec 64 × Nat)}
    {env : Nat → BitVec 64} {n : Nat} {G : Ctx (fun _ => DrPlainVal) Val}
    (hG : drPCtxSem roMem bases env n G)
    (o : CmpOp) {a1 b1 : Arg (fun _ => DrPlainVal) (.bits 64)} {a2 b2 : Arg Val (.bits 64)}
    (ha : ArgRel G i64 a1 a2) (hb : ArgRel G i64 b1 b2) :
    drPlainValLt n (drPEvalCmp o a1 b1) ∧
    drPlainValSemBool env (drPEvalCmp o a1 b1) (o.evalBits a2.val b2.val) := by
  have hVid : ∀ {x1 : Arg (fun _ => DrPlainVal) (.bits 64)} {x2 : Arg Val (.bits 64)} {v : Nat},
      ArgRel G i64 x1 x2 → drPVidOf x1 = some v → v < n ∧ x2.val = env v := by
    intro x1 x2 v hx hv; cases x1 with
    | imm _ => cases hv
    | var vx =>
      have ⟨h1, h2⟩ := dr_parg_var64 hG hx
      cases vx <;> dsimp only [drPVidOf, drPlainValSem64] at hv h2 <;> try cases hv
      · exact ⟨h1, h2⟩
      · exact ⟨h1, h2.1⟩
      · exact ⟨h1.1, h2.1⟩
  dsimp only [drPEvalCmp]; split
  · have ⟨h1, h2⟩ := dr_parg_var64 hG ha; have ⟨h3, h4⟩ := dr_parg_var64 hG hb
    exact ⟨⟨h1, h3⟩, by dsimp only [drPlainValSem64, drPlainValSemBool, CmpOp.evalBits] at h2 h4 ⊢
                        rw [h2, h4]⟩
  · have hci := dr_parg_imm ha; have ⟨h3, h4⟩ := dr_parg_var64 hG hb
    refine ⟨h3, ?_⟩; dsimp only [drPlainValSem64, drPlainValSemBool, CmpOp.evalBits] at h4 ⊢
    rw [hci, h4, BitVec.ofNat_toNat]; simp [BitVec.setWidth_eq]
  · have ⟨h1, h2⟩ := dr_parg_var64 hG ha; have hci := dr_parg_imm hb
    refine ⟨h1, ?_⟩; dsimp only [drPlainValSem64, drPlainValSemBool, CmpOp.evalBits] at h2 ⊢
    rw [h2, hci]; simp [BitVec.ult, BitVec.ofNat_toNat]
  · have ⟨h1, h2⟩ := dr_parg_var64 hG ha; have hci := dr_parg_imm hb
    refine ⟨h1, ?_⟩; dsimp only [drPlainValSem64, drPlainValSemBool, CmpOp.evalBits] at h2 ⊢
    rw [h2, hci, BitVec.ofNat_toNat]; simp [BitVec.setWidth_eq]
  · split
    · rename_i hc0; subst hc0; cases hv : drPVidOf a1 with
      | none => exact ⟨trivial, trivial⟩
      | some v =>
        have ⟨hvl, hve⟩ := hVid ha hv; have hci := dr_parg_imm hb
        exact ⟨hvl, by dsimp only [drPlainValSemBool, CmpOp.evalBits]; rw [hve, hci]⟩
    · exact ⟨trivial, trivial⟩
  · split
    · rename_i hc0; subst hc0; cases hv : drPVidOf b1 with
      | none => exact ⟨trivial, trivial⟩
      | some v =>
        have hci := dr_parg_imm ha; have ⟨hvl, hve⟩ := hVid hb hv
        exact ⟨hvl, by dsimp only [drPlainValSemBool, CmpOp.evalBits]; rw [hve, hci]
                       by_cases h0 : env v = 0#64 <;> simp [h0, Ne.symm]⟩
    · exact ⟨trivial, trivial⟩
  · split
    · rename_i hc0; subst hc0; cases hv : drPVidOf a1 with
      | none => exact ⟨trivial, trivial⟩
      | some v =>
        have ⟨hvl, hve⟩ := hVid ha hv; have hci := dr_parg_imm hb
        exact ⟨hvl, by dsimp only [drPlainValSemBool, CmpOp.evalBits]; rw [hve, hci]
                       by_cases h0 : env v = 0#64 <;> simp [h0]⟩
    · exact ⟨trivial, trivial⟩
  · split
    · rename_i hc0; subst hc0; cases hv : drPVidOf b1 with
      | none => exact ⟨trivial, trivial⟩
      | some v =>
        have hci := dr_parg_imm ha; have ⟨hvl, hve⟩ := hVid hb hv
        exact ⟨hvl, by dsimp only [drPlainValSemBool, CmpOp.evalBits]; rw [hve, hci]
                       by_cases h0 : env v = 0#64 <;> simp [h0, Ne.symm]⟩
    · exact ⟨trivial, trivial⟩
  · exact ⟨trivial, trivial⟩

private theorem dr_pEvalCode_sound {roMem : Mem 64} {bases : List (BitVec 64 × Nat)}
    {facts : List DrPlainFact} {env : Nat → BitVec 64} {n : Nat}
    {G : Ctx (fun _ => DrPlainVal) Val} {rs : List Ty}
    {op1 : Op (fun _ => DrPlainVal) rs} {op2 : Op Val rs}
    (hop : OpRel G op1 op2) (htot : drPOpIsTotal op1.code = true)
    (hG : drPCtxSem roMem bases env n G) (hF : drPFactsSem env n facts) :
    let (n', res1) := drPEvalCode op1.code op1.args n
    op2.wp fun res2 =>
      ∃ env', drPCtxSem roMem bases env' n' (Tup.zip res1 res2 ++ G) ∧
        drPFactsSem env' n' facts := by
  cases hop with
  | mk code hargs =>
    rename_i sig args1 args2; dsimp only at htot ⊢
    have hFresh : drPEvalCode code args1 n = drPFreshTup n _ →
        Op.wp ⟨code, args2⟩ fun res2 =>
          ∃ env', drPCtxSem roMem bases env' (drPEvalCode code args1 n).1
              (Tup.zip (drPEvalCode code args1 n).2 res2 ++ G) ∧
            drPFactsSem env' (drPEvalCode code args1 n).1 facts := by
      intro hEq; rw [hEq]
      exact dr_pOpCode_wp_of_total code htot _ _ fun res2 =>
        ⟨drPFreshEnv env n res2, drPFreshTup_sem res2 hG hF⟩
    have hStep1 : ∀ (av : DrPlainVal) (v : BitVec 64),
        drPlainValLt n av → drPlainValSem64 roMem bases env av v →
        ∃ env', drPCtxSem roMem bases env' n (⟨i64, av, v⟩ :: G) ∧ drPFactsSem env' n facts :=
      fun av v h1 h2 =>
        ⟨env, drPCtxSem_cons_any hG h1
          (by dsimp only [drPlainValSem]; rw [dite_eq_left rfl]; exact h2), hF⟩
    have hStepFresh1 : ∀ (v : BitVec 64),
        ∃ env', drPCtxSem roMem bases env' (n + 1) (⟨i64, .var n, v⟩ :: G) ∧
          drPFactsSem env' (n + 1) facts :=
      fun v => ⟨drPEnvUpd env n v, drPCtxSem_cons_var hG, drPFactsSem_upd hF⟩
    cases code with
    | copy t =>
      cases t with
      | bits k =>
        by_cases hk : k = 64
        · subst hk; rcases args1 with ⟨a1, ⟨⟩⟩; rcases args2 with ⟨a2, ⟨⟩⟩
          cases hargs with | cons ha _ =>
          cases a1 with
          | imm _ => exact hFresh (by dsimp only [drPEvalCode]; rw [dite_eq_left rfl])
          | var v =>
            dsimp only [drPEvalCode, Op.wp, OpCode.wp, vals]; rw [dite_eq_left rfl]
            have ⟨h1, h2⟩ := dr_parg_var64 hG ha; exact hStep1 v _ h1 h2
        · exact hFresh (by dsimp only [drPEvalCode]; rw [dite_eq_right hk])
      | bool | float _ | pair _ _ => exact hFresh rfl
    | add t =>
      cases t with
      | bits k =>
        by_cases hk : k = 64
        · subst hk; rcases args1 with ⟨a1, b1, ⟨⟩⟩; rcases args2 with ⟨a2, b2, ⟨⟩⟩
          cases hargs with | cons ha hr => cases hr with | cons hb _ =>
          dsimp only [drPEvalCode, Op.wp, OpCode.wp, vals, lift2]; rw [dite_eq_left rfl]
          cases hEv : drPEvalAdd a1 b1 with
          | none => exact hStepFresh1 _
          | some av => have ⟨h1, h2⟩ := dr_pEvalAdd_sound hG ha hb hEv; exact hStep1 av _ h1 h2
        · exact hFresh (by dsimp only [drPEvalCode]; rw [dite_eq_right hk])
      | bool | float _ | pair _ _ => exact hFresh rfl
    | mul t =>
      cases t with
      | bits k =>
        by_cases hk : k = 64
        · subst hk; rcases args1 with ⟨a1, b1, ⟨⟩⟩; rcases args2 with ⟨a2, b2, ⟨⟩⟩
          cases hargs with | cons ha hr => cases hr with | cons hb _ =>
          dsimp only [drPEvalCode, Op.wp, OpCode.wp, vals, lift2]; rw [dite_eq_left rfl]
          cases a1 with
          | var va =>
            cases va with
            | var iVid =>
              cases b1 with
              | imm c =>
                dsimp only; have ⟨h1, h2⟩ := dr_parg_var64 hG ha; have hci := dr_parg_imm hb
                by_cases h32 : c = 32#64
                · subst h32; rw [ite_eq_left rfl]
                  exact hStep1 _ _ h1 (by dsimp only [drPlainValSem64] at h2 ⊢; rw [h2, hci])
                · rw [ite_eq_right h32]; exact hStepFresh1 _
              | var _ => exact hStepFresh1 _
            | _ => exact hStepFresh1 _
          | imm c =>
            cases b1 with
            | var vb =>
              cases vb with
              | var iVid =>
                dsimp only; have hci := dr_parg_imm ha; have ⟨h1, h2⟩ := dr_parg_var64 hG hb
                by_cases h32 : c = 32#64
                · subst h32; rw [ite_eq_left rfl]
                  exact hStep1 _ _ h1
                    (by dsimp only [drPlainValSem64] at h2 ⊢; rw [h2, hci, BitVec.mul_comm])
                · rw [ite_eq_right h32]; exact hStepFresh1 _
              | _ => exact hStepFresh1 _
            | imm _ => exact hStepFresh1 _
        · exact hFresh (by dsimp only [drPEvalCode]; rw [dite_eq_right hk])
      | bool | float _ | pair _ _ => exact hFresh rfl
    | shl t =>
      cases t with
      | bits k =>
        by_cases hk : k = 64
        · subst hk; rcases args1 with ⟨a1, b1, ⟨⟩⟩; rcases args2 with ⟨a2, b2, ⟨⟩⟩
          cases hargs with | cons ha hr => cases hr with | cons hb _ =>
          dsimp only [drPEvalCode, Op.wp, OpCode.wp, vals, lift2]; rw [dite_eq_left rfl]
          cases a1 with
          | var va =>
            cases va with
            | var iVid =>
              cases b1 with
              | imm c =>
                dsimp only; have ⟨h1, h2⟩ := dr_parg_var64 hG ha; have hci := dr_parg_imm hb
                by_cases h5 : c = 5#64
                · subst h5; rw [ite_eq_left rfl]
                  refine hStep1 _ _ h1 ?_
                  dsimp only [drPlainValSem64] at h2 ⊢; rw [h2, hci]
                  change env _ <<< 5 = env _ * 32#64; bv_omega
                · rw [ite_eq_right h5]; exact hStepFresh1 _
              | var _ => exact hStepFresh1 _
            | _ => exact hStepFresh1 _
          | imm _ => exact hStepFresh1 _
        · exact hFresh (by dsimp only [drPEvalCode]; rw [dite_eq_right hk])
      | bool | float _ | pair _ _ => exact hFresh rfl
    | cmp o t mTy hmEq =>
      subst hmEq
      cases t with
      | bits k =>
        by_cases hk : k = 64
        · subst hk; rcases args1 with ⟨a1, b1, ⟨⟩⟩; rcases args2 with ⟨a2, b2, ⟨⟩⟩
          cases hargs with | cons ha hr => cases hr with | cons hb _ =>
          dsimp only [drPEvalCode, Op.wp, OpCode.wp, vals, liftCmp]; rw [dite_eq_left rfl]
          have ⟨h1, h2⟩ := dr_pEvalCmp_sound hG o ha hb
          exact ⟨env, drPCtxSem_cons_any hG h1 h2, hF⟩
        · exact hFresh (by dsimp only [drPEvalCode]; rw [dite_eq_right hk])
      | bool | float _ | pair _ _ => exact hFresh rfl
    | _ => exact hFresh rfl

private theorem dr_pCheckStore_sound {roMem : Mem 64} {bases : List (BitVec 64 × Nat)}
    {env : Nat → BitVec 64} {n : Nat} {G : Ctx (fun _ => DrPlainVal) Val}
    {facts : List DrPlainFact} (hB : ∀ b ∈ bases, drNotInRo roMem b.1 b.2)
    (hG : drPCtxSem roMem bases env n G) (hF : drPFactsSem env n facts)
    {t : Ty} {a1 : Arg (fun _ => DrPlainVal) i64} {a2 : Arg Val i64}
    (ha : ArgRel G i64 a1 a2) (hOk : drPCheckStore (bases.map Prod.snd) facts t a1 = true) :
    ∀ i < t.bytes, a2.val + BitVec.ofNat 64 i ∉ roMem := by
  cases a1 with
  | imm _ => simp [drPCheckStore] at hOk
  | var av =>
    cases av <;> simp only [drPCheckStore] at hOk <;> try exact Bool.noConfusion hOk
    case ptr id off =>
      have hsem := (dr_parg_var64 hG ha).2; rw [List.getElem?_map] at hOk
      cases hbd : bases[id]? with
      | none => rw [hbd] at hOk; cases hOk
      | some p =>
        rw [hbd] at hOk; dsimp only [Option.map] at hOk
        dsimp only [drPlainValSem64] at hsem; rw [hbd] at hsem; rw [hsem]
        exact dr_notInRo_shift (hB p (List.mem_of_getElem? hbd)) (of_decide_eq_true hOk)
    case alloc80 vid =>
      have hsem := (dr_parg_var64 hG ha).2; simp only [Bool.and_eq_true] at hOk
      have hnz := (hF _ (List.contains_iff_mem.mp hOk.1)).2; dsimp only [drPlainFactSem] at hnz
      have hle : t.bytes ≤ 80 := of_decide_eq_true hOk.2
      dsimp only [drPlainValSem64] at hsem
      have hNot := hsem.2.resolve_left (hsem.1 ▸ hnz)
      intro i hi; exact hNot i (by omega)
    case ptr80 vid off =>
      have hsem := (dr_parg_var64 hG ha).2; simp only [Bool.and_eq_true] at hOk
      have hnz := (hF _ (List.contains_iff_mem.mp hOk.1)).2; dsimp only [drPlainFactSem] at hnz
      have hle : off + t.bytes ≤ 80 := of_decide_eq_true hOk.2
      dsimp only [drPlainValSem64] at hsem; rw [hsem.1]
      exact dr_notInRo_shift (hsem.2.resolve_left hnz) hle
    case arr32Elem pVid lVid iVid off =>
      have hsem := (dr_parg_var64 hG ha).2; simp only [Bool.and_eq_true] at hOk
      have hnz := (hF _ (List.contains_iff_mem.mp hOk.1.1)).2
      have hlt := (hF _ (List.contains_iff_mem.mp hOk.1.2)).2
      dsimp only [drPlainFactSem] at hnz hlt
      have hle : off + t.bytes ≤ 32 := of_decide_eq_true hOk.2
      dsimp only [drPlainValSem64] at hsem; rw [hsem.1]
      have hNot := hsem.2.resolve_left hnz; intro i hi
      have hEq : env pVid + env iVid * 32#64 + BitVec.ofNat 64 off + BitVec.ofNat 64 i =
          env pVid + BitVec.ofNat 64 ((env iVid).toNat * 32 + off + i) := by
        have hm : env iVid * 32#64 = BitVec.ofNat 64 ((env iVid).toNat * 32) := by
          apply BitVec.eq_of_toNat_eq; simp
        rw [hm, BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add,
            Nat.add_assoc]
      rw [hEq]
      have hmul : ((env iVid).toNat + 1) * 32 ≤ (env lVid).toNat * 32 :=
        Nat.mul_le_mul_right 32 hlt
      rw [Nat.add_mul, Nat.one_mul] at hmul
      exact hNot _ (by omega)

private theorem dr_pCheckCallPre_sound {roMem : Mem 64} {bases : List (BitVec 64 × Nat)}
    {env : Nat → BitVec 64} {n : Nat} {G : Ctx (fun _ => DrPlainVal) Val}
    (hB : ∀ b ∈ bases, drNotInRo roMem b.1 b.2) (hG : drPCtxSem roMem bases env n G)
    {f : Sym} {as : List Ty} {args1 : Tup (Arg (fun _ => DrPlainVal)) as}
    {args2 : Tup (Arg Val) as} (hargs : TRel (ArgRel G) args1 args2)
    (hOk : drPCheckCallPre (bases.map Prod.snd) f args1 = true) {m : Mem 64} :
    drCallPreFreeMv roMem f as (vals args2) m := by
  intro hf ha; subst hf; subst ha
  rcases args1 with ⟨a1, b1, ⟨⟩⟩; rcases args2 with ⟨a2, b2, ⟨⟩⟩
  cases hargs with | cons _ hr => cases hr with | cons hb _ =>
  dsimp only [drPCheckCallPre, i64] at hOk; rw [ite_eq_left rfl] at hOk
  cases b1 with
  | imm _ => simp at hOk
  | var av =>
    cases av <;> simp at hOk
    rename_i id off
    cases off with
    | succ _ => simp at hOk
    | zero =>
      simp only [i64] at hOk
      cases hbd : bases[id]? with
      | none => rw [hbd] at hOk; cases hOk
      | some p =>
        rw [hbd] at hOk; dsimp only [Option.map] at hOk
        have h72 : 72 ≤ p.2 := of_decide_eq_true hOk
        have hsem := (dr_parg_var64 hG hb).2
        dsimp only [drPlainValSem64] at hsem; rw [hbd] at hsem
        have hEq : b2.val = p.1 := by
          rw [hsem]; change p.1 + 0#64 = p.1; rw [BitVec.add_zero]
        dsimp only [vals]; rw [hEq]
        intro i hi; exact hB p (List.mem_of_getElem? hbd) i (by omega)

private theorem dr_checkPBlocksAux_sound {roMem : Mem 64} {bases : List (BitVec 64 × Nat)}
    {rs : List Ty} {facts : List DrPlainFact}
    {checkE : Nat → Expr (fun _ => DrPlainVal) (fun _ => Unit) rs → Bool}
    (hE : ∀ {G : Ctx (fun _ => DrPlainVal) Val} {D : Ctx (fun _ => Unit) Cont}
      {e1 : Expr (fun _ => DrPlainVal) (fun _ => Unit) rs} {e2 : Expr Val Cont rs}
      {env : Nat → BitVec 64} {n : Nat} {m : Mem 64},
      Wf G D e1 e2 → drPCtxSem roMem bases env n G → drPFactsSem env n facts →
      (∀ p ∈ D, p.2.2 = fun _ _ => True) → checkE n e1 = true →
      wpNoBadGen roMem (drCallPreFreeMv roMem) (drCallPostPlain roMem) e2 m) :
    ∀ {G : Ctx (fun _ => DrPlainVal) Val} {D : Ctx (fun _ => Unit) Cont}
      {sig : List (List Ty)} {bs1 : Blocks (fun _ => DrPlainVal) (fun _ => Unit) rs sig}
      {bs2 : Blocks Val Cont rs sig} {env : Nat → BitVec 64} {n : Nat},
      WfB G D bs1 bs2 → drPCtxSem roMem bases env n G → drPFactsSem env n facts →
      (∀ p ∈ D, p.2.2 = fun _ _ => True) → drCheckPBlocksAux checkE n bs1 = true →
      HoareNoBadGen roMem (drCallPreFreeMv roMem) (drCallPostPlain roMem) bs2 (drPTrueJs sig)
  | _, _, [], .nil, .nil, _, _, .nil, _, _, _, _ => trivial
  | _, _, _ :: _, .cons _ _, .cons _ _, _, n, .cons hb hbs, hG, hF, hD, hOk => by
    unfold drCheckPBlocksAux at hOk; simp only [Bool.and_eq_true] at hOk
    refine ⟨fun xs m _ => ?_, dr_checkPBlocksAux_sound hE hbs hG hF hD hOk.2⟩
    have hS := drPFreshTup_sem xs hG hF
    exact hE (hb (drPFreshTup n _).2 xs) hS.1 hS.2 hD hOk.1

private theorem dr_pCallRes_sound {roMem : Mem 64} {bases : List (BitVec 64 × Nat)}
    {facts : List DrPlainFact} {env : Nat → BitVec 64} {n : Nat}
    {G : Ctx (fun _ => DrPlainVal) Val} {f : Sym} {as bs : List Ty}
    {args1 : Tup (Arg (fun _ => DrPlainVal)) as} {args2 : Tup (Arg Val) as}
    (hargs : TRel (ArgRel G) args1 args2) (hG : drPCtxSem roMem bases env n G)
    (hF : drPFactsSem env n facts) {m m' : Mem 64} (r : Tup Val bs)
    (hga : drCallPostPlain roMem f as bs (vals args2) m r m') :
    let (n', res1) := drPCallRes facts f args1 n
    ∃ env', drPCtxSem roMem bases env' n' (Tup.zip res1 r ++ G) ∧ drPFactsSem env' n' facts := by
  dsimp only [drPCallRes]
  by_cases hm : f = "c0_mheap_malloc"
  · subst hm; rw [ite_eq_left rfl]; split
    · rename_i _ c; rcases r with ⟨raw, ⟨⟩⟩
      cases hargs with | cons _ hr => cases hr with | cons hsz _ =>
      by_cases h80 : c = 80#64
      · subst h80; rw [ite_eq_left rfl]
        have hci := dr_parg_imm hsz
        have hRaw : raw = 0#64 ∨ drNotInRo roMem raw 80 := by
          have h0 := hga.1 rfl rfl rfl; dsimp only [vals] at h0; rw [hci] at h0; exact h0
        refine ⟨drPEnvUpd env n raw, ?_, drPFactsSem_upd hF⟩
        exact drPCtxSem_cons_any (drPCtxSem_upd hG) (Nat.lt_succ_self n)
          (by dsimp only [drPlainValSem, drPlainValSem64, drPEnvUpd]
              rw [dite_eq_left rfl, ite_eq_left rfl]; exact ⟨rfl, hRaw⟩)
      · rw [ite_eq_right h80]
        exact ⟨drPEnvUpd env n raw, drPCtxSem_cons_var hG, drPFactsSem_upd hF⟩
    · rename_i _ lVid; rcases r with ⟨raw, ⟨⟩⟩
      cases hargs with | cons _ hr => cases hr with | cons hsz _ =>
      by_cases hleC : facts.contains (.le256 lVid) = true
      · rw [ite_eq_left hleC]
        have hle := (hF _ (List.contains_iff_mem.mp hleC)).2; dsimp only [drPlainFactSem] at hle
        have ⟨hvl, hszS⟩ := dr_parg_var64 hG hsz; dsimp only [drPlainValSem64] at hszS
        have hRaw := hga.1 rfl rfl rfl
        have hSzNat : (env lVid * 32#64).toNat = (env lVid).toNat * 32 := by
          have h1 : (32#64 : BitVec 64).toNat = 32 := rfl
          rw [BitVec.toNat_mul, h1, Nat.mod_eq_of_lt (by omega)]
        dsimp only [vals] at hRaw; rw [hszS, hSzNat] at hRaw
        refine ⟨drPEnvUpd env n raw, ?_, drPFactsSem_upd hF⟩
        exact drPCtxSem_cons_any (drPCtxSem_upd hG)
          ⟨Nat.lt_succ_self n, Nat.lt_trans hvl (Nat.lt_succ_self n)⟩
          (by dsimp only [drPlainValSem, drPlainValSem64, drPEnvUpd]
              rw [dite_eq_left rfl, ite_eq_left rfl, ite_eq_right (Nat.ne_of_lt hvl)]
              exact ⟨rfl, hRaw⟩)
      · rw [ite_eq_right hleC]
        exact ⟨drPEnvUpd env n raw, drPCtxSem_cons_var hG, drPFactsSem_upd hF⟩
    · exact ⟨drPFreshEnv env n r, drPFreshTup_sem r hG hF⟩
  · rw [ite_eq_right hm]; exact ⟨drPFreshEnv env n r, drPFreshTup_sem r hG hF⟩

private theorem dr_pTrueJs_zip_D {D : Ctx (fun _ => Unit) Cont}
    (hD : ∀ p ∈ D, p.2.2 = fun _ _ => True) :
    ∀ s : List (List Ty), ∀ p ∈ Tup.zip (drPUnitJs s) (drPTrueJs s) ++ D, p.2.2 = fun _ _ => True
  | [] => hD
  | _ :: s => fun p hp => by
    rcases List.mem_cons.mp hp with rfl | hp'; rfl; exact dr_pTrueJs_zip_D hD s p hp'

private theorem dr_checkPlain_sound {roMem : Mem 64} {bases : List (BitVec 64 × Nat)} {rs : List Ty}
    (hB : ∀ b ∈ bases, drNotInRo roMem b.1 b.2) :
    ∀ (fuel : Nat) {G : Ctx (fun _ => DrPlainVal) Val} {D : Ctx (fun _ => Unit) Cont}
      {e1 : Expr (fun _ => DrPlainVal) (fun _ => Unit) rs} {e2 : Expr Val Cont rs}
      {env : Nat → BitVec 64} {n : Nat} {facts : List DrPlainFact} {m : Mem 64},
      Wf G D e1 e2 → drPCtxSem roMem bases env n G → drPFactsSem env n facts →
      (∀ p ∈ D, p.2.2 = fun _ _ => True) →
      drCheckPlain (bases.map Prod.snd) fuel facts n e1 = true →
      wpNoBadGen roMem (drCallPreFreeMv roMem) (drCallPostPlain roMem) e2 m
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, hOk => Bool.noConfusion hOk
  | fuel + 1, G, D, _, _, env, n, facts, m, .let_ hop hk, hG, hF, hD, hOk => by
    dsimp only [drCheckPlain] at hOk
    cases htot : drPOpIsTotal _ with
    | false => rw [htot] at hOk; simp at hOk
    | true =>
      rw [htot] at hOk; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hOk
      exact Op.wp_mono (fun res2 ⟨env', hG', hF'⟩ =>
        dr_checkPlain_sound hB fuel (hk _ res2) hG' hF' hD hOk) (dr_pEvalCode_sound hop htot hG hF)
  | fuel + 1, _, _, _, _, _, _, _, _, .roAddr _ _, _, _, _, _ => trivial
  | fuel + 1, _, _, _, _, _, _, _, _, .fnAddr _ _, _, _, _, _ => trivial
  | fuel + 1, G, D, _, _, env, n, facts, m, .load _ _ hk, hG, hF, hD, hOk => by
    dsimp only [drCheckPlain] at hOk; intro v _
    exact dr_checkPlain_sound hB fuel (hk .top v)
      (drPCtxSem_cons_any (av := .top) hG trivial (drPlainValSem_top v)) hF hD hOk
  | fuel + 1, G, D, _, _, env, n, facts, m, .store _ ha hk, hG, hF, hD, hOk => by
    dsimp only [drCheckPlain] at hOk; simp only [Bool.and_eq_true] at hOk
    exact ⟨dr_pCheckStore_sound hB hG hF ha hOk.1,
      dr_checkPlain_sound hB fuel hk hG hF hD hOk.2⟩
  | fuel + 1, G, D, .call _ args1 _ _, _, env, n, facts, m,
      .call f hargs hk, hG, hF, hD, hOk => by
    dsimp only [drCheckPlain] at hOk; simp only [Bool.and_eq_true] at hOk
    refine ⟨dr_pCheckCallPre_sound hB hG hargs hOk.1, fun r m' _ hga => ?_⟩
    obtain ⟨env', hG', hF'⟩ := dr_pCallRes_sound hargs hG hF r hga
    exact dr_checkPlain_sound hB fuel (hk _ r) hG' hF' hD hOk.2
  | fuel + 1, _, _, _, _, _, _, _, _, .callTable _ _ _ _, _, _, _, hOk => Bool.noConfusion hOk
  | fuel + 1, _, _, _, _, _, _, _, _, .callInd _ _ _, _, _, _, _ => trivial
  | fuel + 1, _, _, _, _, _, _, _, _, .stackalloc _ _ _ _, _, _, _, hOk => Bool.noConfusion hOk
  | fuel + 1, G, D, .jnz c1 _ _, _, env, n, facts, m, .jnz hc ht he, hG, hF, hD, hOk => by
    dsimp only [drCheckPlain] at hOk; simp only [Bool.and_eq_true] at hOk
    refine ⟨fun hct => dr_checkPlain_sound hB fuel ht hG ?_ hD hOk.1,
      fun hcf => dr_checkPlain_sound hB fuel he hG ?_ hD hOk.2⟩
    · intro f hf; rcases List.mem_append.mp hf with h1 | h2
      · cases c1 with
        | imm _ => simp [drPBranchFacts] at h1
        | var av =>
          cases av <;> simp only [drPBranchFacts, List.mem_cons, List.not_mem_nil, or_false] at h1
          case bUltVar a b =>
            have ⟨hvl, hvs⟩ := dr_parg_varBool hG hc; subst h1
            dsimp only [drPlainValSemBool] at hvs
            have hlt := hvs.symm.trans hct; unfold BitVec.ult at hlt
            exact ⟨hvl, by dsimp only [drPlainFactSem]; exact of_decide_eq_true hlt⟩
          case bUltConst k vid => split at h1 <;> simp at h1
          case bUleConst vid k =>
            split at h1
            · rename_i hk256; subst hk256
              simp only [List.mem_cons, List.not_mem_nil, or_false] at h1; subst h1
              have ⟨hvl, hvs⟩ := dr_parg_varBool hG hc; dsimp only [drPlainValSemBool] at hvs
              have hle := hvs.symm.trans hct; unfold BitVec.ule at hle
              exact ⟨hvl, Nat.le_trans (of_decide_eq_true hle) (Nat.mod_le _ _)⟩
            · simp at h1
          case bNeZero vid =>
            have ⟨hvl, hvs⟩ := dr_parg_varBool hG hc; subst h1
            dsimp only [drPlainValSemBool] at hvs
            have hne := hvs.symm.trans hct; simp only [Bool.not_eq_true'] at hne
            exact ⟨hvl, of_decide_eq_false hne⟩
      · exact hF f h2
    · intro f hf; rcases List.mem_append.mp hf with h1 | h2
      · cases c1 with
        | imm _ => simp [drPBranchFacts] at h1
        | var av =>
          cases av <;> simp only [drPBranchFacts, List.mem_cons, List.not_mem_nil, or_false] at h1
          case bUleConst vid k => split at h1 <;> simp at h1
          case bUltConst k vid =>
            split at h1
            · rename_i hk256; subst hk256
              simp only [List.mem_cons, List.not_mem_nil, or_false] at h1; subst h1
              have ⟨hvl, hvs⟩ := dr_parg_varBool hG hc; dsimp only [drPlainValSemBool] at hvs
              have hle := hvs.symm.trans hcf; unfold BitVec.ult at hle
              have hle' := of_decide_eq_false hle
              have h256 : (BitVec.ofNat 64 256).toNat = 256 := rfl
              rw [h256] at hle'
              exact ⟨hvl, by dsimp only [drPlainFactSem]; omega⟩
            · simp at h1
          case bEqZero vid =>
            have ⟨hvl, hvs⟩ := dr_parg_varBool hG hc; subst h1
            dsimp only [drPlainValSemBool] at hvs
            exact ⟨hvl, of_decide_eq_false (hvs.symm.trans hcf)⟩
      · exact hF f h2
  | fuel + 1, _, D, _, _, _, _, _, _, .jump hj _, _, _, hD, _ => by
    have hEq := hD _ hj; dsimp only at hEq; unfold wpNoBadGen; rw [hEq]; trivial
  | fuel + 1, _, _, _, _, _, _, _, _, .ret _, _, _, _, _ => trivial
  | fuel + 1, _, _, _, _, _, _, _, _, .exit _ _, _, _, _, _ => trivial
  | fuel + 1, _, _, _, _, _, _, _, _, .hlt, _, _, _, _ => trivial
  | fuel + 1, G, D, _, _, env, n, facts, m, .group (sig := sig) hbs hk, hG, hF, hD, hOk => by
    dsimp only [drCheckPlain] at hOk; simp only [Bool.and_eq_true] at hOk
    have hD' := dr_pTrueJs_zip_D hD sig
    exact ⟨drPTrueJs sig,
      dr_checkPBlocksAux_sound
        (fun hwf hG0 hF0 hD0 hOk0 => dr_checkPlain_sound hB fuel hwf hG0 hF0 hD0 hOk0)
        (hbs (drPUnitJs sig) (drPTrueJs sig)) hG hF hD' hOk.1,
      dr_checkPlain_sound hB fuel (hk (drPUnitJs sig) (drPTrueJs sig)) hG hF hD' hOk.2⟩



private theorem dr_nbPlain_dec_mode_v_spec {roMem : Mem 64}
    {rt c tbl mv numPins : BitVec 64} {m : Mem 64}
    (hc : drNotInRo roMem c 32) (hmv : drNotInRo roMem mv 72) :
    wpNoBadGen roMem (drCallPreFreeMv roMem) (drCallPostPlain roMem)
      (lk_sf_dec_mode_v_spec.body Val Cont (rt, c, tbl, mv, numPins, ())) m :=
  dr_checkPlain_sound (fuel := 1024) (bases := [(c, 32), (mv, 72)])
    (by intro b hb; simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
        rcases hb with rfl | rfl; exact hc; exact hmv)
    (lk_sf_dec_mode_v_spec_wf (fun _ => DrPlainVal) Val (fun _ => Unit) Cont
      (.top, .ptr 0 0, .top, .ptr 1 0, .var 0, ()) (rt, c, tbl, mv, numPins, ()))
    (env := fun _ => numPins) (n := 1) (facts := [])
    (by intro p hp; simp only [Tup.zip, List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl <;>
          (first | exact ⟨trivial, drPlainValSem_top _⟩ |
            exact ⟨trivial, by simp [drPlainValSem, drPlainValSem64]⟩ |
            exact ⟨Nat.zero_lt_one, by simp [drPlainValSem, drPlainValSem64]⟩))
    (fun _ h => absurd h List.not_mem_nil) (fun _ h => absurd h List.not_mem_nil) (by t_kernel_rfl)

private theorem dr_nbPlain_decode_mode_v_blob {roMem : Mem 64} {rt mvPtr outMv : BitVec 64}
    {m : Mem 64} (hout : drNotInRo roMem outMv 72) :
    wpNoBadGen roMem (drCallPreFreeMv roMem) (drCallPostPlain roMem)
      (lk_sf_decode_mode_v_blob.body Val Cont (rt, mvPtr, outMv, ())) m :=
  dr_checkPlain_sound (fuel := 1024) (bases := [(outMv, 72)])
    (by intro b hb; simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
        subst hb; exact hout)
    (lk_sf_decode_mode_v_blob_wf (fun _ => DrPlainVal) Val (fun _ => Unit) Cont
      (.top, .top, .ptr 0 0, ()) (rt, mvPtr, outMv, ()))
    (env := fun _ => 0#64) (n := 0) (facts := [])
    (by intro p hp; simp only [Tup.zip, List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl <;>
          (first | exact ⟨trivial, drPlainValSem_top _⟩ |
            exact ⟨trivial, by simp [drPlainValSem, drPlainValSem64]⟩))
    (fun _ h => absurd h List.not_mem_nil) (fun _ h => absurd h List.not_mem_nil) (by t_kernel_rfl)

private theorem dr_preGuard_none {roMem : Mem 64} {f : Sym} {a : List Ty} {xs : Tup Val a}
    {m : Mem 64}
    (h1 : f ≠ "lk_sf_cur_u8" ∧ f ≠ "lk_sf_cur_u32" ∧ f ≠ "lk_sf_cur_u64")
    (h2 : f ≠ "lk_sf_dec_string" ∧ f ≠ "lk_sf_dec_nat_limbs_expr" ∧ f ≠ "lk_sf_dec_hints")
    (h3 : f ≠ "lk_sf_dec_idx_list") (h4 : f ≠ "lk_sf_dec_names") (h5 : f ≠ "lk_sf_dec_levels")
    (h6 : f ≠ "lk_sf_dec_expr_one") (h7 : f ≠ "lk_sf_dec_exprs") (h8 : f ≠ "lk_sf_dec_pin_one")
    (h9 : f ≠ "lk_sf_dec_mode_v_spec") (h10 : f ≠ "lk_alloc_mpz_limbs")
    (h11 : f ≠ "lk_sf_opt_table_get") (h12 : f ≠ "lk_sf_free_mode_v_spec") :
    drCallPreGuard roMem f a xs m :=
  ⟨fun h => False.elim (by rcases h with h | h | h; exact h1.1 h; exact h1.2.1 h; exact h1.2.2 h),
   fun h => False.elim (by rcases h with h | h | h; exact h2.1 h; exact h2.2.1 h; exact h2.2.2 h),
   fun h => absurd h h3, fun h => absurd h h4, fun h => absurd h h5, fun h => absurd h h6,
   fun h => absurd h h7, fun h => absurd h h8, fun h => absurd h h9, fun h => absurd h h10,
   fun h => absurd h h11, fun h => absurd h h12⟩

attribute [local irreducible] sfCanonΓL1 lkSfRtLiveMod

private theorem dr_roLifted_dec_mode_v_spec (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (drRoLiftedEnv ro (sfCanonΓL1 lkSfRtLiveMod ro)).Has "lk_sf_dec_mode_v_spec"
      (univDecModeVSpecSpec (lkDecodeModelRo ro.mem)) := by
  refine dr_roLifted_of_sub_xf (f := lk_sf_dec_mode_v_spec)
    (callees := [c0_mheap_malloc, lk_sf_cur_u32, lk_sf_dec_pin_one,
      lk_sf_free_mode_v_spec, lk_sf_opt_table_get]) hnd
    dr_sublist_dec_mode_v_spec
    lk_sf_dec_mode_v_spec_wf (Fn.callsOk_of_checkCallsOk (by t_kernel_rfl))
    (by decide) (by decide) (by decide) (fun _ _ _ _ _ h => h) ?_
  rintro ⟨rt, c, tbl, mv, numPins, ⟨⟩⟩ m_mut Q hd hpre
    ⟨hrt, hmv, buf, bs, pos, pad, st, np, nn, lp, nl, ep, ne, nps, eps, nvs, evs, mvPad,
     roots, R, hpos, hfit, hfitN, hfitE, hlenN, hszN, hlenE, hszE, htdN, htdE, hsubN, hsubE,
     hm, hk⟩
  have ⟨hcRo, hmvRo, hnmPre, hexPre⟩ := hpre.2.2.2.2.2.2.2.2.1 rfl rfl
  let B := bytes buf bs ⋆ lkSfDecTablesMem tbl np nn lp nl ep ne ⋆ array64 np nps ⋆ array64 ep eps
  have hBdet : ∀ m1 m2, B m1 → B m2 → m1 = m2 := fun _ _ =>
    dr_sep_det (fun _ _ => dr_sep_det
      (fun _ _ => dr_sep_det (fun _ _ => dr_bytes_det) (fun _ _ => dr_decTables_det))
      (fun _ _ => dr_array64_det)) (fun _ _ => dr_array64_det)
  have hm0 : (((lkDecodeModelRo ro.mem).inv rt st roots ⋆
      sfCursorMem c buf (BitVec.ofNat 64 bs.length) (BitVec.ofNat 64 pos) 0#32 pad ⋆
      sfModeVSpecMem mv 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#32 mvPad) ⋆ B ⋆ R)
      (m_mut.union ro.mem) := by dsimp only [B]; fperm hm
  obtain ⟨_, mRest, mRmut, _, _, _, _, hmSplit, hToRo, hRej⟩ :=
    dr_sep_split_ro_frame hd hm0
      (fun _ => dr_disj_of_sep
        (fun _ => dr_disj_of_sep (fun _ h => h.2) (fun _ => dr_disj_of_cursor_notInRo hcRo))
        (fun _ => dr_disj_of_modeVSpec_notInRo hmvRo))
  let Γp := drRoLiftedEnvGen ro (drCallPreFreeMv ro.mem) (drCallPostPlain ro.mem)
    (sfCanonΓL1 lkSfRtLiveMod ro)
  have hB := dr_roLiftedEnv_decodeBaseSpecs ro hnd
  have hMV := dr_roLiftedEnv_decodeHelpers_and_modeV ro hnd
  have hMalP : Γp.Has "c0_mheap_malloc" (mheapMallocObjSpec (lkDecodeModelRo ro.mem)) := by
    rintro xs m P E hs _ m_m rfl hdM; exact hB.hMal xs (m_m.union ro.mem) P E hs
      (dr_preGuard_none (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) m_m rfl hdM
  have hU32P : Γp.Has "lk_sf_cur_u32" (drBlobCurU32Spec ro.mem) := by
    rintro ⟨c1, ⟨⟩⟩ m P E ⟨hc1, hs⟩ _ m_m rfl hdM
    exact dr_roLifted_cur_u32 ro hnd (c1, ()) (m_m.union ro.mem) P E hs
      ⟨fun _ h => by cases h; exact hc1, fun h => (by rcases h with h | h | h <;> cases h),
       fun h => absurd h (by decide), fun h => absurd h (by decide), fun h => absurd h (by decide),
       fun h => absurd h (by decide), fun h => absurd h (by decide), fun h => absurd h (by decide),
       fun h => absurd h (by decide), fun h => absurd h (by decide), fun h => absurd h (by decide),
       fun h => absurd h (by decide)⟩ m_m rfl hdM
  have hOptP : Γp.Has "lk_sf_opt_table_get" (drSpecOptGetSpec ro.mem) := by
    rintro ⟨t1, len1, idx1, e1, ⟨⟩⟩ m P E ⟨ht1, he1, hs⟩ _ m_m rfl hdM
    exact hMV.2.2.1 (t1, len1, idx1, e1, ()) (m_m.union ro.mem) P E hs
      ⟨fun h => (by rcases h with h | h | h <;> cases h),
       fun h => (by rcases h with h | h | h <;> cases h),
       fun h => absurd h (by decide), fun h => absurd h (by decide), fun h => absurd h (by decide),
       fun h => absurd h (by decide), fun h => absurd h (by decide), fun h => absurd h (by decide),
       fun h => absurd h (by decide), fun h => absurd h (by decide),
       fun _ h => by cases h; exact ⟨ht1, he1⟩, fun h => absurd h (by decide)⟩ m_m rfl hdM
  have hFreeMvP : Γp.Has "lk_sf_free_mode_v_spec"
      (univFreeModeVSpecSpec (lkDecodeModelRo ro.mem)) := by
    rintro ⟨rt1, mv1, ⟨⟩⟩ m P E hs hpf m_m rfl hdM
    exact hMV.2.2.2.1 (rt1, mv1, ()) (m_m.union ro.mem) P E hs
      ⟨fun h => (by rcases h with h | h | h <;> cases h),
       fun h => (by rcases h with h | h | h <;> cases h),
       fun h => absurd h (by decide), fun h => absurd h (by decide), fun h => absurd h (by decide),
       fun h => absurd h (by decide), fun h => absurd h (by decide), fun h => absurd h (by decide),
       fun h => absurd h (by decide), fun h => absurd h (by decide), fun h => absurd h (by decide),
       fun _ h => by cases h; exact hpf rfl rfl⟩ m_m rfl hdM
  have hPinP : Γp.Has "lk_sf_dec_pin_one" (drSpecPinOneSpec ro.mem) := by
    rintro ⟨rt1, c1, tbl1, out1, ⟨⟩⟩ m P E ⟨hc1, ho1, hs⟩ _ m_m rfl hdM
    exact dr_roLifted_dec_pin_one ro hnd (rt1, c1, tbl1, out1, ()) (m_m.union ro.mem) P E hs
      ⟨fun h => (by rcases h with h | h | h <;> cases h),
       fun h => (by rcases h with h | h | h <;> cases h),
       fun h => absurd h (by decide), fun h => absurd h (by decide), fun h => absurd h (by decide),
       fun h => absurd h (by decide), fun h => absurd h (by decide),
       fun _ h => by cases h; exact ⟨hc1, ho1⟩,
       fun h => absurd h (by decide), fun h => absurd h (by decide), fun h => absurd h (by decide),
       fun h => absurd h (by decide)⟩ m_m rfl hdM
  have hwp := lk_sf_dec_mode_v_spec_liveRo_wp ro.mem Γp hMalP hU32P hOptP hFreeMvP hPinP
    rt c tbl mv numPins (m_mut.union ro.mem)
    (fun r m' => ((fun r m1 => Q r (m1.union ro.mem)) r ⋆ Eq ro.mem) m') (fun _ _ _ _ => False)
    hcRo hnmPre hexPre
    ⟨hrt, hmv, buf, bs, pos, pad, st, np, nn, lp, nl, ep, ne, nps, eps, nvs, evs, mvPad,
      roots, Eq mRest, hpos, hfit, hfitN, hfitE, hlenN, hszN, hlenE, hszE, htdN, htdE,
      hsubN, hsubE, by dsimp only [B] at hmSplit; fperm hmSplit,
      fun ok pos' err' st' rsl' ev' ro' pm' cw' cs' pins' npOut en pinEntries tokP' ex m'
          p1 p2 p3 hm' =>
        let P' := (lkDecodeModelRo ro.mem).inv rt st' (bagAdd ex roots) ⋆
          sfCursorMem c buf (BitVec.ofNat 64 bs.length) (BitVec.ofNat 64 pos') err' pad ⋆
          sfModeVSpecMem mv rsl' ev' ro' pm' cw' cs' pins' npOut en mvPad ⋆
          univPinArrayMem pins' pinEntries ⋆
          tokP'.elim emp (fun t => (lkDecodeModelRo ro.mem).rawSlack pins' (numPins.toNat * 32) t)
        sep_mono
          (fun m1 ⟨hm1, hd1⟩ => hk ok pos' err' st' rsl' ev' ro' pm' cw' cs' pins' npOut en
            pinEntries tokP' ex (m1.union ro.mem) p1 p2 p3
            (by have hr := hRej P' m1 hm1 hd1; dsimp only [P', B] at hr; fperm hr))
          (hToRo P' m' (by dsimp only [P', B]; fperm hm') hBdet)⟩
  exact wpRoInd_mono (fun r m' ⟨hq, hd'⟩ => ⟨hd', hq⟩) (fun _ _ _ _ hf => hf.elim) _ m_mut
    (dr_wp_and_noBadGen_to_wpRoInd lk_sf_dec_mode_v_spec_wf hd hwp
      (dr_nbPlain_dec_mode_v_spec hcRo hmvRo))

/-! ## 6. Headline Gap 1 Closure: `sfCanonΓL1_has_decode_mode_v_blob_ro` -/

private def drDecodeMvRoOnlySpec (ro : RoState) : Spec [i64, i64, i64] [i32] :=
  fun (rt, mvPtr, outMv, ()) m Q _ =>
    rt ≠ 0#64 ∧ mvPtr ≠ 0#64 ∧ outMv ≠ 0#64 ∧ m.inter ro.mem = ∅ ∧
    ∃ (bs : List UInt8) (st : DecodeSt) (roots : Bag) (mvPad : BitVec 32)
      (Rmut Rro : Mem 64 → Prop),
      8 ≤ bs.length ∧ bs.length < 2 ^ 64 ∧
      (∀ totalLen rest, univDecU64 bs = some (totalLen, rest) →
        32 ≤ totalLen → totalLen ≤ 16777216 → totalLen ≤ bs.length) ∧
      (bytes mvPtr bs ⋆ Rro) ro.mem ∧
      (lkDecodeModel.inv rt st roots ⋆
        sfModeVSpecMem outMv 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#32 mvPad ⋆ Rmut) m ∧
      (∀ (rc : BitVec 32) (st' : DecodeSt) (extra : Bag) (m' : Mem 64),
        rc ≠ 0#32 → lkDecodeModel.PreservesRoots st st' roots →
        (lkDecodeModel.inv rt st' (bagAdd extra roots) ⋆
          sfModeVSpecMem outMv 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#32 mvPad ⋆ Rmut) m' →
        Q (rc, ()) m') ∧
      (∀ (st' : DecodeSt) (extra : Bag) (rsl ev roH pm cw cs pins np : BitVec 64)
        (pes : List PinEntryTuple) (tokP : Nat) (mvM : UnivModeVBlob) (m' : Mem 64),
        lkDecodeModel.PreservesRoots st st' roots →
        univDecodeModeVBlobPure bs = some mvM →
        1 ≤ np.toNat ∧ np.toNat ≤ 256 ∧ pins ≠ 0#64 ∧ pes.length = np.toNat ∧
        lkDecodeModel.rawLive st' pins (np.toNat * 32) tokP ∧
        ModeVBlobDen lkDecodeModel st' rsl ev roH pm cw cs pes mvM →
        (lkDecodeModel.inv rt st' (bagAdd extra (bagAdd (bagOfOpt rsl) (bagAdd (bagOfOpt ev)
          (bagAdd (bagOfOpt roH) (bagAdd (bagOfOpt pm) (bagAdd (bagOfOpt cw)
            (bagAdd (bagOfOpt cs) (bagAdd (bagOfPins (pes.map fun e => (e.1, e.2.1)))
              roots)))))))) ⋆
          sfModeVSpecMem outMv rsl ev roH pm cw cs pins np 1#32 mvPad ⋆
          univPinArrayMem pins pes ⋆ lkDecodeModel.rawSlack pins (np.toNat * 32) tokP ⋆ Rmut) m' →
        Q (0#32, ()) m')

private theorem drDecodeMvRoOnlySpec_has (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_sf_decode_mode_v_blob"
      (lkSfV2RoDisjSpec ro.mem (drDecodeMvRoOnlySpec ro)) := by
  refine dr_sfCanonΓL1_has_of_sub_wpRoInd ro hnd (f := lk_sf_decode_mode_v_blob)
    (callees := [c0_mheap_malloc, c0_mheap_free, lk_sf_cur_u32, lk_sf_cur_u64,
      lk_sf_free_obj_array, lk_sf_alloc_zero_u64s, lk_sf_dec_names, lk_sf_dec_levels,
      lk_sf_dec_exprs, lk_sf_free_mode_v_spec, lk_sf_dec_mode_v_spec])
    dr_sublist_decode_mode_v_blob
    lk_sf_decode_mode_v_blob_wf (Fn.callsOk_of_checkCallsOk (by t_kernel_rfl))
    (fun _ _ _ _ _ ⟨hd, h1, h2, h3, hd2, bs, st, roots, mvPad, Rmut, Rro, h8, hfit, htl,
        hro, hm, herr, hok⟩ =>
      ⟨hd, h1, h2, h3, hd2, bs, st, roots, mvPad, Rmut, Rro, h8, hfit, htl, hro, hm,
        herr, hok⟩) ?_
  rintro ⟨rt, mvPtr, outMv, ⟨⟩⟩ m_mut Q
    ⟨hd, hrt, hmv, hout, _, bs, st, roots, mvPad, Rmut, Rro, h8, hfit, htl, hro, hm, herr, hok⟩
  have houtRo : drNotInRo ro.mem outMv 72 :=
    dr_modeVSpec_notInRo_of_disj hd (by framecalc using hm)
  have hmRo : ((lkDecodeModelRo ro.mem).inv rt st roots ⋆
      sfModeVSpecMem outMv 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#32 mvPad ⋆ Rmut) m_mut := by
    have hm1 : (lkDecodeModel.inv rt st roots ⋆
        (sfModeVSpecMem outMv 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#32 mvPad ⋆ Rmut))
        m_mut := by fperm hm
    obtain ⟨mI, mRest, hu, hdI, hI, hRest⟩ := sep_iff.mp hm1
    have hdi : mI.inter ro.mem = ∅ := by
      rw [dr_mem_inter_empty_iff]; intro a ha haRo
      exact dr_mem_inter_empty_iff.mp hd a
        (by rw [← hu, ExtHashMap.union_eq, ExtHashMap.mem_union_iff]; exact Or.inl ha) haRo
    have h0 : ((lkDecodeModelRo ro.mem).inv rt st roots ⋆
        (sfModeVSpecMem outMv 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#32 mvPad ⋆ Rmut))
        m_mut := sep_iff.mpr ⟨mI, mRest, hu, hdI, ⟨hI, hdi⟩, hRest⟩
    fperm h0
  have hFramed := univDecodeModeVBlobRoSpec_to_framed ro (lkDecodeModelRo ro.mem)
    (rt, mvPtr, outMv, ()) m_mut (fun r m' => m'.inter ro.mem = ∅ → Q r m')
    (fun _ _ _ _ => False) hd
    (Or.inr ⟨hrt, hmv, hout, hd, bs, st, roots, mvPad, Rmut, Rro, h8, hfit, htl, hro, hmRo,
      fun rc st' ex m' hrc hpr hm' =>
        herr rc st' ex m' hrc hpr (by
          have h0 : ((lkDecodeModelRo ro.mem).inv rt st' (bagAdd ex roots) ⋆
              (sfModeVSpecMem outMv 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#32 mvPad ⋆ Rmut))
              m' := by fperm hm'
          have h1 : (lkDecodeModel.inv rt st' (bagAdd ex roots) ⋆
              (sfModeVSpecMem outMv 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#32 mvPad ⋆ Rmut))
              m' := sep_mono (fun _ h => h.1) h0
          fperm h1),
      fun st' ex rsl ev roH pm cw cs pins np pes tokP mvM m' hpr hdec hmeta hm' =>
        hok st' ex rsl ev roH pm cw cs pins np pes tokP mvM m' hpr hdec hmeta (by
          have h0 : (((lkDecodeModelRo ro.mem).inv rt st'
              (bagAdd ex (bagAdd (bagOfOpt rsl) (bagAdd (bagOfOpt ev)
                (bagAdd (bagOfOpt roH) (bagAdd (bagOfOpt pm) (bagAdd (bagOfOpt cw)
                  (bagAdd (bagOfOpt cs) (bagAdd (bagOfPins (pes.map fun e => (e.1, e.2.1)))
                    roots)))))))) ⋆
              (lkDecodeModelRo ro.mem).rawSlack pins (np.toNat * 32) tokP) ⋆
              (sfModeVSpecMem outMv rsl ev roH pm cw cs pins np 1#32 mvPad ⋆
               univPinArrayMem pins pes ⋆ Rmut)) m' := by fperm hm'
          have h1 : ((lkDecodeModel.inv rt st'
              (bagAdd ex (bagAdd (bagOfOpt rsl) (bagAdd (bagOfOpt ev)
                (bagAdd (bagOfOpt roH) (bagAdd (bagOfOpt pm) (bagAdd (bagOfOpt cw)
                  (bagAdd (bagOfOpt cs) (bagAdd (bagOfPins (pes.map fun e => (e.1, e.2.1)))
                    roots)))))))) ⋆
              lkDecodeModel.rawSlack pins (np.toNat * 32) tokP) ⋆
              (sfModeVSpecMem outMv rsl ev roH pm cw cs pins np 1#32 mvPad ⋆
               univPinArrayMem pins pes ⋆ Rmut)) m' :=
            sep_mono (fun _ h => sep_mono (fun _ h1 => h1.1)
              (sep_mono_r (fun _ h2 => h2.1) h)) h0
          fperm h1)⟩)
  let Γp := drRoLiftedEnvGen ro (drCallPreFreeMv ro.mem) (drCallPostPlain ro.mem)
    (sfCanonΓL1 lkSfRtLiveMod ro)
  have hB := dr_roLiftedEnv_decodeBaseSpecs ro hnd
  have hMV := dr_roLiftedEnv_decodeHelpers_and_modeV ro hnd
  have hMalP : Γp.Has "c0_mheap_malloc" (mheapMallocObjSpec (lkDecodeModelRo ro.mem)) := by
    rintro xs m P E hs _ m_m rfl hdM; exact hB.hMal xs (m_m.union ro.mem) P E hs
      (dr_preGuard_none (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) m_m rfl hdM
  have hFreeP : Γp.Has "c0_mheap_free" (mheapFreeObjSpec (lkDecodeModelRo ro.mem)) := by
    rintro xs m P E hs _ m_m rfl hdM; exact hB.hFree xs (m_m.union ro.mem) P E hs
      (dr_preGuard_none (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) m_m rfl hdM
  have hU32P : Γp.Has "lk_sf_cur_u32" (drBlobCurU32Spec ro.mem) := by
    rintro ⟨c1, ⟨⟩⟩ m P E ⟨hc1, hs⟩ _ m_m rfl hdM
    exact dr_roLifted_cur_u32 ro hnd (c1, ()) (m_m.union ro.mem) P E hs
      ⟨fun _ h => by cases h; exact hc1, fun h => (by rcases h with h | h | h <;> cases h),
       fun h => absurd h (by decide), fun h => absurd h (by decide), fun h => absurd h (by decide),
       fun h => absurd h (by decide), fun h => absurd h (by decide), fun h => absurd h (by decide),
       fun h => absurd h (by decide), fun h => absurd h (by decide), fun h => absurd h (by decide),
       fun h => absurd h (by decide)⟩ m_m rfl hdM
  have hU64P : Γp.Has "lk_sf_cur_u64" (drBlobCurU64Spec ro.mem) := by
    rintro ⟨c1, ⟨⟩⟩ m P E ⟨hc1, hs⟩ _ m_m rfl hdM
    exact dr_roLifted_cur_u64 ro hnd (c1, ()) (m_m.union ro.mem) P E hs
      ⟨fun _ h => by cases h; exact hc1, fun h => (by rcases h with h | h | h <;> cases h),
       fun h => absurd h (by decide), fun h => absurd h (by decide), fun h => absurd h (by decide),
       fun h => absurd h (by decide), fun h => absurd h (by decide), fun h => absurd h (by decide),
       fun h => absurd h (by decide), fun h => absurd h (by decide), fun h => absurd h (by decide),
       fun h => absurd h (by decide)⟩ m_m rfl hdM
  have hAllocP : Γp.Has "lk_sf_alloc_zero_u64s"
      (univAllocZeroU64sSpec (lkDecodeModelRo ro.mem)) := by
    rintro xs m P E hs _ m_m rfl hdM; exact hMV.2.1 xs (m_m.union ro.mem) P E hs
      (dr_preGuard_none (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) m_m rfl hdM
  have hFreeArrP : Γp.Has "lk_sf_free_obj_array"
      (univFreeObjArraySpec (lkDecodeModelRo ro.mem)) := by
    rintro xs m P E hs _ m_m rfl hdM; exact hMV.1 xs (m_m.union ro.mem) P E hs
      (dr_preGuard_none (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) m_m rfl hdM
  have hFreeMvP : Γp.Has "lk_sf_free_mode_v_spec"
      (univFreeModeVSpecSpec (lkDecodeModelRo ro.mem)) := by
    rintro ⟨rt1, mv1, ⟨⟩⟩ m P E hs hpf m_m rfl hdM
    exact hMV.2.2.2.1 (rt1, mv1, ()) (m_m.union ro.mem) P E hs
      ⟨fun h => (by rcases h with h | h | h <;> cases h),
       fun h => (by rcases h with h | h | h <;> cases h),
       fun h => absurd h (by decide), fun h => absurd h (by decide), fun h => absurd h (by decide),
       fun h => absurd h (by decide), fun h => absurd h (by decide), fun h => absurd h (by decide),
       fun h => absurd h (by decide), fun h => absurd h (by decide), fun h => absurd h (by decide),
       fun _ h => by cases h; exact hpf rfl rfl⟩ m_m rfl hdM
  have hDecNamesP : Γp.Has "lk_sf_dec_names" (drBlobDecNamesSpec ro.mem) := by
    rintro ⟨rt1, c1, nm1, nn1, ⟨⟩⟩ m P E ⟨hc1, hnm1, hs⟩ _ m_m rfl hdM
    exact dr_roLifted_dec_names ro hnd (rt1, c1, nm1, nn1, ()) (m_m.union ro.mem) P E hs
      ⟨fun h => (by rcases h with h | h | h <;> cases h),
       fun h => (by rcases h with h | h | h <;> cases h),
       fun h => absurd h (by decide),
       fun _ h => by cases h; exact ⟨hc1, hnm1⟩,
       fun h => absurd h (by decide), fun h => absurd h (by decide), fun h => absurd h (by decide),
       fun h => absurd h (by decide), fun h => absurd h (by decide), fun h => absurd h (by decide),
       fun h => absurd h (by decide), fun h => absurd h (by decide)⟩ m_m rfl hdM
  have hDecLevelsP : Γp.Has "lk_sf_dec_levels" (drBlobDecLevelsSpec ro.mem) := by
    rintro ⟨rt1, c1, tbl1, ⟨⟩⟩ m P E ⟨hc1, htbl1, hlv1, hs⟩ _ m_m rfl hdM
    exact dr_roLifted_dec_levels ro hnd (rt1, c1, tbl1, ()) (m_m.union ro.mem) P E hs
      ⟨fun h => (by rcases h with h | h | h <;> cases h),
       fun h => (by rcases h with h | h | h <;> cases h),
       fun h => absurd h (by decide), fun h => absurd h (by decide),
       fun _ h => by cases h; exact ⟨hc1, htbl1, hlv1⟩,
       fun h => absurd h (by decide), fun h => absurd h (by decide), fun h => absurd h (by decide),
       fun h => absurd h (by decide), fun h => absurd h (by decide), fun h => absurd h (by decide),
       fun h => absurd h (by decide)⟩ m_m rfl hdM
  have hDecExprsP : Γp.Has "lk_sf_dec_exprs" (drBlobDecExprsSpec ro.mem) := by
    rintro ⟨rt1, c1, tbl1, ⟨⟩⟩ m P E ⟨hc1, htbl1, hex1, hs⟩ _ m_m rfl hdM
    exact dr_roLifted_dec_exprs ro hnd (rt1, c1, tbl1, ()) (m_m.union ro.mem) P E hs
      ⟨fun h => (by rcases h with h | h | h <;> cases h),
       fun h => (by rcases h with h | h | h <;> cases h),
       fun h => absurd h (by decide), fun h => absurd h (by decide), fun h => absurd h (by decide),
       fun h => absurd h (by decide),
       fun _ h => by cases h; exact ⟨hc1, htbl1, hex1⟩,
       fun h => absurd h (by decide), fun h => absurd h (by decide), fun h => absurd h (by decide),
       fun h => absurd h (by decide), fun h => absurd h (by decide)⟩ m_m rfl hdM
  have hDecMvP : Γp.Has "lk_sf_dec_mode_v_spec" (drBlobDecMvSpec ro.mem) := by
    rintro ⟨rt1, c1, tbl1, mv1, np1, ⟨⟩⟩ m P E ⟨hc1, hmv1, hnm1, hex1, hs⟩ _ m_m rfl hdM
    exact dr_roLifted_dec_mode_v_spec ro hnd (rt1, c1, tbl1, mv1, np1, ()) (m_m.union ro.mem) P E hs
      ⟨fun h => (by rcases h with h | h | h <;> cases h),
       fun h => (by rcases h with h | h | h <;> cases h),
       fun h => absurd h (by decide), fun h => absurd h (by decide), fun h => absurd h (by decide),
       fun h => absurd h (by decide), fun h => absurd h (by decide), fun h => absurd h (by decide),
       fun _ h => by cases h; exact ⟨hc1, hmv1, hnm1, hex1⟩,
       fun h => absurd h (by decide), fun h => absurd h (by decide), fun h => absurd h (by decide)⟩
      m_m rfl hdM
  have hwp := lk_sf_decode_mode_v_blob_liveRo_wp ro.mem Γp hMalP hFreeP hU32P hU64P hAllocP
    hFreeArrP hFreeMvP hDecNamesP hDecLevelsP hDecExprsP hDecMvP
    rt mvPtr outMv (m_mut.union ro.mem)
    (fun r m' => ((fun r m1 => m1.inter ro.mem = ∅ → Q r m1) r ⋆ Eq ro.mem) m')
    (fun _ _ _ _ => False) houtRo hFramed
  exact wpRoInd_mono (fun r m' ⟨hq, hd'⟩ => hq hd') (fun _ _ _ _ hf => hf.elim) _ m_mut
    (dr_wp_and_noBadGen_to_wpRoInd lk_sf_decode_mode_v_blob_wf hd hwp
      (dr_nbPlain_decode_mode_v_blob houtRo))

/-- **Gap 1 (`hDecMvRo`) Unconditional Arch-Free Closure (`sfCanonΓL1_has_decode_mode_v_blob_ro`):**
proves `(sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_sf_decode_mode_v_blob"
  (lkSfV2RoDisjSpec ro.mem (univDecodeModeVBlobRoSpec ro lkDecodeModel))`
for EVERY `ro : RoState` (`0` ISA imports, `XPost := False`, `<= std3`)! -/
public theorem sfCanonΓL1_has_decode_mode_v_blob_ro (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_sf_decode_mode_v_blob"
      (lkSfV2RoDisjSpec ro.mem (univDecodeModeVBlobRoSpec ro lkDecodeModel)) := by
  rintro ⟨rt, mvPtr, outMv, ⟨⟩⟩ m_mut Q X ⟨hd, hSpec⟩
  rcases hSpec with hMut | hRo
  · exact sfCanonΓL1_has_roDisj_of_has ro (sfCanonΓL1_has_decode_mode_v_blob_live ro hnd)
      (rt, mvPtr, outMv, ()) m_mut Q X ⟨hd, hMut⟩
  · exact drDecodeMvRoOnlySpec_has ro hnd (rt, mvPtr, outMv, ()) m_mut Q X ⟨hd, hRo⟩

#assert_std3 sfCanonΓL1_has_decode_mode_v_blob_ro

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2DecMvRoTop
