/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivSafeAddIndGlueProofGate
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivSafeSnapPrepBase
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivProofGateCoreSafeCore
import LeanQbe.T.Examples.LeanKernel.Accel.Hook.ProofsBase
import LeanQbe.T.Examples.LeanKernel.Accel.Hook.ProofGateCoreProofs
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivModeVTotalSafeGates
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Wave-E6 Rooted Mode-V & NativeBin Callback Total Safety — Rooted Recognizers
(`SingleFile/UnivModeVRootedCbSafeBase`)

100% architecture-free (`0` ISA imports `#eval` guard, `set_option framecalc.check true`,
`set_option autoImplicit false`, `XPost := False`, `<= std3`, `100%` direct `#assert_std3`,
`0` `sorry`, `0` custom axioms, `0` `unsafe`, `0` `maxHeartbeats`) rooted trigger recognizers
tracking `HeapReach` from the trigger expression `e` onto every extracted handle:

1. **Mode-V Rooted Gate 1 (`lk_ro_recognize_wp_trigger`):**
   - `heapReach_of_ctor_field`, `lkRoFillWpBaseRootedSpec`, `lkRoRecognizeWpTriggerRootedSpec`,
     `lk_ro_fill_wp_base_rooted_wp`, `lk_ro_recognize_wp_trigger_rooted_wp`,
     `sfCanonΓL1_has_ro_recognize_wp_trigger_rooted`, and
     `lkRoRecognizeWpTrigger_mObj_rooted_total_safe` directly inside `sfCanonΓL1 lkSfRtLiveMod ro`.
-/

set_option framecalc.check true
set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivModeVRootedCbSafeBase

open _root_.Std _root_.Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Spec.Slab
open LeanQbe.T.Std.Alloc.Growable.Src.MultiHeap LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open Runtime.LeanObj Runtime.MpzBridge Runtime.Spec Runtime.ProofsLeanObj
open Core.Spec Core.Expr Core.ExprMap Core.ProofsTwoZone
open Env.Spec Env.Decl Env.ProofsDecl Env.ProofsEnv Env.ProofsUpstreamBase
open TypeChecker.LocalCtx TypeChecker.LocalCtxProofs TypeChecker.State TypeChecker.Spec
open TypeChecker.EngineWpState
  hiding lkFieldGetSpec_mono lkListHeadSpec_mono lkCps_mono lkIncSpec_mono
open Accel Accel.CoreVM Accel.Hook.Codec Accel.Hook.EnvPinned Accel.Hook.Dispatch
open Accel.Hook.ProofGate Accel.Hook.Spec Accel.Hook.Cert Accel.Hook.ProofGateSpec
open Accel.Hook.DispatchWp Accel.Hook.DispatchWpCert Accel.Hook.ProofsBase
open Accel.Hook.ProofGateCoreProofs
open Decode Kernel Wp Wp2 ByteSemBridge KissatWitness
open FullWpCanon FullWpEmbed FullWpBadHdr FullWpPlain FullWpL1Env FullWpL1Env2
open NativeBinCb NativeBinWp NativeBinWpCore NativeBinMulti
open UnivCanonAxiomsWpBase
open UnivHeapDen hiding LkHeapDen
open UnivDecodeSpec UnivDecodeHelpersWp UnivDecodeHelpersWp8
open UnivDecodeBridgeWpBase UnivDecodeBridgeWpOps UnivDecodeBridgeWpSpecs UnivDecodeBridgeWp
open UnivArenaDriverWpBase UnivArenaDriverWpExt UnivArenaDriverWpModeV
open UnivArenaTotalSafetyWpBase UnivArenaTotalSafetyWpLoop
open UnivDeclStepTotalSafeBase
  hiding sfSafeEnvInv sfSafeEnvInv_empty sfSafeExprMapInv sfSafeExprMapInv_empty
    sfSafeExprMapInv_preserve sfSafeExprPsetInv sfSafeExprPsetInv_empty
    sfSafeExprPsetInv_preserve
open UnivDeclStepTotalSafeDec UnivDeclStepTotalSafeTcBase UnivDeclStepTotalSafeTc
open UnivModeVTotalSafeBase
  hiding sfSafeEnvInv sfSafeEnvInv_empty sfSafeExprMapInv sfSafeExprMapInv_empty
    sfSafeExprMapInv_preserve sfSafeExprPsetInv sfSafeExprPsetInv_empty
    sfSafeExprPsetInv_preserve sfSafeMvTcInv sfSafeMvTcInv_init sfSafeTcInv_init
open UnivModeVTotalSafeRo UnivModeVTotalSafeGates
open UnivSafeAddIndGlueBase UnivSafeAddIndGlueProofGate
open UnivSafeSnapPrepBase
open scoped LeanQbe.T.FC LeanQbe.T.BvHom LeanQbe.T.FC.Ext

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivModeVRootedCbSafeBase leaked arch imports: {arch.toList}"

attribute [local irreducible] sfCanonΓL1 sfCanonΓ1b sfCanonΓ2 sfCanonΓ3aPre sfCanonΓ3a
  sfCanonΓ3bPre sfCanonΓ sfCanonΓplain sfCanonΓ1bPlain sfCanonΓ2Plain sfCanonΓSyncPlain

public section

/-! ## 1. `HeapReach` Sub-Object Lemmas & Rooted Mode-V Trigger Recognizer -/

/-- One-step `HeapReach` closure from any live constructor object `p` to any child field `q`. -/
theorem heapReach_of_ctor_field {H : LkHeapMap} {R : BitVec 64 → Prop} {p q : BitVec 64}
    {tag : Nat} {objs : List (BitVec 64)} {sc : List UInt8}
    (hp : HeapReach H R p) (hct : LkTwoZoneCtor H LkPersistMap.empty p tag objs sc)
    (hq : q ∈ objs) : HeapReach H R q :=
  TwoZoneReach.step hp (Or.inl ⟨tag, objs, sc, hct, hq⟩)

/-- Rooted specification for `lk_ro_fill_wp_base` over `LkDecodeObjsRo H m_ro` + `LiveExprIn`,
preserving `HeapReach H S` onto extracted `(prog_nat, inbuf_nat, proof_expr)`! -/
@[expose] def lkRoFillWpBaseRootedSpec : Spec [i64, i64, i64, i64, i64] [i32] :=
  fun (aProg, aInBuf, aScr, aProof, outPtr, ()) m Q _ =>
    ∃ (H : LkHeapMap) (S : BitVec 64 → Prop) (m_ro : Mem 64)
      (eProg eInBuf eScr eProof : LkExpr)
      (tK tP : BitVec 32) (tPr tIn tSc tFu tPf : BitVec 64) (R : Mem 64 → Prop),
      LkDecodeObjsRo H m_ro ∧
      LiveExprIn H aProg eProg ∧ HeapReach H S aProg ∧
      LiveExprIn H aInBuf eInBuf ∧ HeapReach H S aInBuf ∧
      LiveExprIn H aScr eScr ∧
      LiveExprIn H aProof eProof ∧ HeapReach H S aProof ∧
      (Eq m_ro ⋆ triggerMem outPtr tK tP tPr tIn tSc tFu tPf ⋆ R) m ∧
      ∀ (rc : BitVec 32) (tPr' tIn' tSc' tPf' : BitVec 64) (m' : Mem 64),
        (rc = 0#32 →
          ∃ progNat inBufNat scrLen,
            eProg = .lit (.natVal progNat) ∧
            eInBuf = .lit (.natVal inBufNat) ∧
            eScr = .lit (.natVal scrLen) ∧
            scrLen ≤ maxArenaLen ∧
            exprDataIsGround (lkExprToRo eProof).data = true ∧
            LiveNatIn H tPr' progNat ∧ HeapReach H S tPr' ∧
            LiveNatIn H tIn' inBufNat ∧ HeapReach H S tIn' ∧
            tSc'.toNat = scrLen ∧ tPf' = aProof) →
        (Eq m_ro ⋆ triggerMem outPtr tK tP tPr' tIn' tSc' tFu tPf' ⋆ R) m' →
        Q (rc, ()) m'

/-- Rooted specification for `lk_ro_recognize_wp_trigger` over `LkDecodeObjsRo H m_ro` +
`LiveExprIn H exprPtr eE` + `HeapReach H S exprPtr`, delivering `LiveNatIn` / `LiveExprIn` AND
`HeapReach H S` on all three extracted trigger handles `(prog_nat, inbuf_nat, proof_expr)`! -/
@[expose] def lkRoRecognizeWpTriggerRootedSpec : Spec [i64, i64, i64, i64] [i32] :=
  fun (exprPtr, rslPtr, evalPtr, outPtr, ()) m Q _ =>
    ∃ (H : LkHeapMap) (S : BitVec 64 → Prop) (m_ro : Mem 64) (eE : LkExpr)
      (rslOpt evalOpt : Option RoNameVal)
      (tK tP : BitVec 32) (tPr tIn tSc tFu tPf : BitVec 64) (R : Mem 64 → Prop),
      LkDecodeObjsRo H m_ro ∧
      LiveExprIn H exprPtr eE ∧ HeapReach H S exprPtr ∧
      (match rslOpt with
       | none => rslPtr = 0#64
       | some nm => rslPtr ≠ 0#64 ∧ RoName m_ro rslPtr nm ∧ nm.depth ≤ 64) ∧
      (match evalOpt with
       | none => evalPtr = 0#64
       | some nm => evalPtr ≠ 0#64 ∧ RoName m_ro evalPtr nm ∧ nm.depth ≤ 64) ∧
      outPtr ≠ 0#64 ∧
      (Eq m_ro ⋆ triggerMem outPtr tK tP tPr tIn tSc tFu tPf ⋆ R) m ∧
      ∀ (rc : BitVec 32) (tK' : BitVec 32) (tPr' tIn' tSc' tFu' tPf' : BitVec 64) (m' : Mem 64),
        (rc = 0#32 →
          ∃ (tr : RoWpTrigVal) (pfE : LkExpr),
            roRecognizeWpTriggerPure (lkExprToRo eE) rslOpt evalOpt = some tr ∧
            tK' = tr.kind ∧
            LiveNatIn H tPr' tr.progNat ∧ HeapReach H S tPr' ∧
            LiveNatIn H tIn' tr.inBufNat ∧ HeapReach H S tIn' ∧
            tSc'.toNat = tr.scrLen ∧
            tFu'.toNat = tr.fuel ∧
            LiveExprIn H tPf' pfE ∧ lkExprToRo pfE = tr.proofExpr ∧ HeapReach H S tPf') →
        (Eq m_ro ⋆ triggerMem outPtr tK' tP tPr' tIn' tSc' tFu' tPf' ⋆ R) m' →
        Q (rc, ()) m'

theorem lkRoRecognizeWpTriggerRootedSpec_mono : SpecMono lkRoRecognizeWpTriggerRootedSpec := by
  rintro ⟨e, rsl, ev, out, ⟨⟩⟩ m Q1 Q2 _ _
    ⟨H, S, m_ro, eE, rslOpt, evalOpt, tK, tP, tPr, tIn, tSc, tFu, tPf, R,
     hRo, hE, hRE, hrsl, hev, hout, hm, hQ⟩ himp
  exact ⟨H, S, m_ro, eE, rslOpt, evalOpt, tK, tP, tPr, tIn, tSc, tFu, tPf, R,
    hRo, hE, hRE, hrsl, hev, hout, hm,
    fun rc tK' tPr' tIn' tSc' tFu' tPf' m' hok hm' =>
      himp _ _ (hQ rc tK' tPr' tIn' tSc' tFu' tPf' m' hok hm')⟩

end

private theorem rb_roCell64_f0 {m_ro : Mem 64} {p v : BitVec 64}
    (h : RoCell64 m_ro (p + 8#64) v) :
    RoCell64 m_ro (p + 8#64 + (0#32 : BitVec 32).setWidth 64 * 8#64) v := by
  simpa using h

private theorem rb_roCell64_f1 {m_ro : Mem 64} {p v : BitVec 64}
    (h : RoCell64 m_ro (p + 16#64) v) :
    RoCell64 m_ro (p + 8#64 + (1#32 : BitVec 32).setWidth 64 * 8#64) v := by
  have ha : p + 8#64 + (1#32 : BitVec 32).setWidth 64 * 8#64 = p + 16#64 := by bv_omega
  rwa [ha]

private theorem rb_bv64_lit8 (x : BitVec 64) : x + 8 = x + 8#64 := rfl
private theorem rb_bv64_lit16 (x : BitVec 64) : x + 16 = x + 16#64 := rfl
private theorem rb_bv64_lit24 (x : BitVec 64) : x + 24 = x + 24#64 := rfl
private theorem rb_bv64_lit32 (x : BitVec 64) : x + 32 = x + 32#64 := rfl

private theorem rb_ctor_ro_fields {H : LkHeapMap} {m_ro : Mem 64} {p : BitVec 64}
    {tag : Nat} {objs : List (BitVec 64)} {sc : List UInt8}
    (hRo : LkDecodeObjsRo H m_ro) (hct : LkTwoZoneCtor H LkPersistMap.empty p tag objs sc) :
    ∃ hdr : BitVec 64, p ≠ 0#64 ∧ (p &&& 1#64) = 0#64 ∧ hdrTag hdr = BitVec.ofNat 32 tag ∧
      RoCell64 m_ro p hdr ∧
      (∀ (a : BitVec 64), objs = [a] → RoCell64 m_ro (p + 8#64) a) ∧
      (∀ (a b : BitVec 64), objs = [a, b] →
        RoCell64 m_ro (p + 8#64) a ∧ RoCell64 m_ro (p + 16#64) b) := by
  obtain ⟨hdr, hne, hev, htag, _, hcH, harr, _, _⟩ := lkDecodeObjsRo_ctor_ro hRo hct
  refine ⟨hdr, hne, hev, htag, hcH, ?_, ?_⟩
  · intro a heq; subst heq; rcases harr with ⟨Ra, hma⟩
    simp only [array64] at hma; exact ⟨_, by fperm hma⟩
  · intro a b heq; subst heq; rcases harr with ⟨Ra, hma⟩
    simp only [array64, BitVec.add_assoc] at hma
    have h16 : (8#64 : BitVec 64) + 8 = 16#64 := rfl
    rw [h16] at hma
    exact ⟨⟨_, by fperm hma⟩, ⟨_, by fperm hma⟩⟩

private theorem rb_wp_call_extract_nat_lit_live {Γ : Env}
    (h : Γ.Has "lk_ro_extract_nat_lit" lkRoExtractNatLitSpec)
    {H : LkHeapMap} {S : BitVec 64 → Prop} {rs : List Ty} {Q : Post rs} {X : XPost}
    {m_ro m : Mem 64} {F : Mem 64 → Prop} {a outPtr : Arg Val i64} {eE : LkExpr} {old : BitVec 64}
    {k : Tup Val [i32] → LeanQbe.T.Expr Val Cont rs}
    (hRo : LkDecodeObjsRo H m_ro) (he : LiveExprIn H a.val eE) (hRe : HeapReach H S a.val)
    (hm : (Eq m_ro ⋆ cell64 outPtr.val old ⋆ F) m)
    (hkNat : ∀ (n : Nat) (natPtr : BitVec 64),
      eE = .lit (.natVal n) → LiveNatIn H natPtr n → HeapReach H S natPtr →
      ∀ m', (Eq m_ro ⋆ cell64 outPtr.val natPtr ⋆ F) m' → wp Γ Q X (k (1#32, ())) m')
    (hkFail : (∀ n, eE ≠ .lit (.natVal n)) → wp Γ Q X (k (0#32, ())) m) :
    wp Γ Q X (.call "lk_ro_extract_nat_lit" (as := [i64, i64]) (bs := [i32])
      (a, outPtr, ()) k) m := by
  cases eE with
  | lit lv =>
    rcases he with ⟨litPtr, hctE, hlit⟩
    obtain ⟨eHdr, ene, eev, etag, hceH, hfE, _⟩ := rb_ctor_ro_fields hRo hctE
    have hce0 := hfE litPtr rfl
    have hRlit : HeapReach H S litPtr := heapReach_of_ctor_field hRe hctE (by simp)
    cases lv with
    | natVal n =>
      rcases hlit with ⟨natPtr, hctL, hnat⟩
      obtain ⟨lHdr, lne, lev, ltag, hclH, hfL, _⟩ := rb_ctor_ro_fields hRo hctL
      have hcl0 := hfL natPtr rfl
      have hRnat : HeapReach H S natPtr := heapReach_of_ctor_field hRlit hctL (by simp)
      apply wp_call_of_spec; apply h
      exact .inr (.inr (.inr (.inr (.inr (.inr (.inr
        ⟨m_ro, eHdr, litPtr, lHdr, natPtr, old, F, ene, eev, lne, lev,
          hceH, hce0, hclH, hcl0, etag, ltag, hm,
          hkNat n natPtr rfl hnat hRnat⟩))))))
    | strVal s =>
      rcases hlit with ⟨strPtr, hctL, _⟩
      obtain ⟨lHdr, lne, lev, ltag, hclH, _, _⟩ := rb_ctor_ro_fields hRo hctL
      apply wp_call_of_spec; apply h
      exact .inr (.inr (.inr (.inr (.inr (.inr (.inl
        ⟨m_ro, eHdr, litPtr, lHdr, cell64 outPtr.val old ⋆ F, ene, eev, lne, lev,
          hceH, hce0, hclH, etag, by rw [ltag]; decide, by framecalc using hm,
          hkFail (fun _ h => by cases h)⟩))))))
  | bvar _ | fvar _ | mvar _ | sort _ | const _ _ | app _ _
  | lam _ _ _ _ | forallE _ _ _ _ | letE _ _ _ _ _ | mdata _ _ | proj _ _ _ =>
    have hRoE := lkDecodeObjsRo_roExpr hRo he
    obtain ⟨_, _, hdr, hne, hev, htag, _, hcH, _⟩ := pgExpr_hdr_props hRoE
    obtain ⟨R', hR'⟩ := roCell64_lift hcH (by fperm hm : (Eq m_ro ⋆ (cell64 outPtr.val old ⋆ F)) m)
    apply wp_call_of_spec; apply h
    refine .inr (.inl ⟨hdr, R', hne, hev, hR', ?_, hkFail (fun _ h => by cases h)⟩)
    rw [htag]; dsimp only [lkExprToRo, pgExprTag]; decide

private theorem rb_wp_call_nat_to_u64 {Γ : Env}
    (h : Γ.Has "lk_ro_nat_to_u64" lkRoNatToU64Spec)
    {rs : List Ty} {Q : Post rs} {X : XPost} {m_ro m : Mem 64} {F : Mem 64 → Prop}
    {a outPtr : Arg Val i64} {n : Nat} {old : BitVec 64}
    {k : Tup Val [i32] → LeanQbe.T.Expr Val Cont rs}
    (ha : RoNat m_ro a.val n) (hm : (Eq m_ro ⋆ cell64 outPtr.val old ⋆ F) m)
    (hkOk : n < u64Mod → ∀ m', (Eq m_ro ⋆ cell64 outPtr.val (BitVec.ofNat 64 n) ⋆ F) m' →
      wp Γ Q X (k (1#32, ())) m')
    (hkBig : u64Mod ≤ n → wp Γ Q X (k (0#32, ())) m) :
    wp Γ Q X (.call "lk_ro_nat_to_u64" (as := [i64, i64]) (bs := [i32]) (a, outPtr, ()) k) m := by
  apply wp_call_of_spec; apply h
  exact .inr (.inr ⟨m_ro, n, old, F, ha, hm, hkOk, hkBig⟩)

private theorem rb_wp_peel_app_live {Γ : Env}
    (hIsPtr : Γ.Has "lk_ro_is_ptr" lkRoIsPtrSpec)
    (hTag : Γ.Has "lk_ro_obj_tag" lkRoObjTagSpec)
    (hGet : Γ.Has "lk_ro_ctor_get" lkRoCtorGetSpec)
    {H : LkHeapMap} {S : BitVec 64 → Prop} {Q : Post [i32]} {X : XPost}
    {m_ro m : Mem 64} {F : Mem 64 → Prop} {ePtr : BitVec 64} {eE : LkExpr} {ok1 ok2}
    {k : Tup Val [i64] → Tup Val [i64] → LeanQbe.T.Expr Val Cont [i32]}
    (hRo : LkDecodeObjsRo H m_ro) (he : LiveExprIn H ePtr eE) (hRe : HeapReach H S ePtr)
    (hm : (Eq m_ro ⋆ F) m) (hFail : Q (1#32, ()) m)
    (hk : ∀ fnE argE fnP argP, eE = .app fnE argE →
      LiveExprIn H fnP fnE → HeapReach H S fnP →
      LiveExprIn H argP argE → HeapReach H S argP →
      wp Γ Q X (k (argP, ()) (fnP, ())) m) :
    wp Γ Q X
      (.call "lk_ro_is_ptr" (as := [i64]) (bs := [i32]) (Arg.var ePtr, ()) fun p1 =>
       .let_ (ts := [Ty.bool])
        { sig := [i32, i32], code := OpCode.cmp .eq i32 Ty.bool ok1,
          args := (Arg.var p1.fst, Arg.imm 0, ()) } fun p2 =>
       .jnz (Arg.var p2.fst) (.ret (Arg.imm 1, ()))
       (.call "lk_ro_obj_tag" (as := [i64]) (bs := [i32]) (Arg.var ePtr, ()) fun p3 =>
        .let_ (ts := [Ty.bool])
         { sig := [i32, i32], code := OpCode.cmp .ne i32 Ty.bool ok2,
           args := (Arg.var p3.fst, Arg.imm 5, ()) } fun p4 =>
        .jnz (Arg.var p4.fst) (.ret (Arg.imm 1, ()))
        (.call "lk_ro_ctor_get" (as := [i64, i32]) (bs := [i64])
          (Arg.var ePtr, Arg.imm 1, ()) fun p5 =>
         .call "lk_ro_ctor_get" (as := [i64, i32]) (bs := [i64])
          (Arg.var ePtr, Arg.imm 0, ()) fun p6 =>
         k p5 p6))) m := by
  have hRoE := lkDecodeObjsRo_roExpr hRo he
  obtain ⟨_, _, hdr, hne, hev, htag, _, hcH, _⟩ := pgExpr_hdr_props hRoE
  apply wp_call_ro_is_ptr hIsPtr
  simp only [Arg.val, bne_iff_ne.mpr hne, hev, beq_self_eq_true, Bool.and_self, ↓reduceIte]
  refine wp_cmp_eq_jnz (fun h => by cases h) (fun _ => ?_)
  refine wp_call_ro_obj_tag_ptr hTag hne hev hcH hm ?_; rw [htag]
  cases eE with
  | app fnE argE =>
    rcases he with ⟨fnP, argP, hct, hfn, harg⟩
    obtain ⟨_, _, _, _, _, _, hf2⟩ := rb_ctor_ro_fields hRo hct
    obtain ⟨hcfn, hcarg⟩ := hf2 fnP argP rfl
    dsimp only [lkExprToRo, pgExprTag]
    refine wp_cmp_ne_jnz (fun h => absurd rfl h) (fun _ => ?_)
    refine wp_call_ro_ctor_get hGet (rb_roCell64_f1 hcarg) hm ?_
    refine wp_call_ro_ctor_get hGet (rb_roCell64_f0 hcfn) hm ?_
    exact hk fnE argE fnP argP rfl hfn (heapReach_of_ctor_field hRe hct (by simp))
      harg (heapReach_of_ctor_field hRe hct (by simp))
  | bvar _ | fvar _ | mvar _ | sort _ | const _ _ | lam _ _ _ _ | forallE _ _ _ _
  | letE _ _ _ _ _ | lit _ | mdata _ _ | proj _ _ _ =>
    dsimp only [lkExprToRo, pgExprTag]
    exact wp_cmp_ne_jnz (fun _ => by rw [wp_ret]; exact hFail) (fun h => by cases h)

public section

/-- Rooted compiled `Func.wp` theorem for `lk_ro_fill_wp_base.body`. -/
theorem lk_ro_fill_wp_base_rooted_wp (Γ : Env)
    (hIsPtr : Γ.Has "lk_ro_is_ptr" lkRoIsPtrSpec)
    (hNatU64 : Γ.Has "lk_ro_nat_to_u64" lkRoNatToU64Spec)
    (hGround : Γ.Has "lk_ro_expr_is_ground" lkRoExprIsGroundSpec)
    (hExtNat : Γ.Has "lk_ro_extract_nat_lit" lkRoExtractNatLitSpec) :
    ∀ xs m Q X, lkRoFillWpBaseRootedSpec xs m Q X →
      Func.wp Γ lk_ro_fill_wp_base.body xs m Q X := by
  dsimp [lk_ro_fill_wp_base]
  rintro ⟨aProg, aInBuf, aScr, aProof, outPtr, ⟨⟩⟩ m Q X
    ⟨H, S, m_ro, eProg, eInBuf, eScr, eProof, tK, tP, tPr, tIn, tSc, tFu, tPf, R,
     hRo, hProg, hRProg, hIn, hRIn, hScr, hProof, hRProof, hm, hQ⟩
  unfold Func.wp lk_ro_fill_wp_base_body; dsimp only
  have hFail : ∀ rc tPr' tIn' tSc' tPf' m', rc ≠ 0#32 →
      (Eq m_ro ⋆ triggerMem outPtr tK tP tPr' tIn' tSc' tFu tPf' ⋆ R) m' → Q (rc, ()) m' :=
    fun rc tPr' tIn' tSc' tPf' m' hne hm' =>
      hQ rc tPr' tIn' tSc' tPf' m' (fun h => absurd h hne) hm'
  unfold triggerMem at hm
  sym =>
    fsteps_nogrp
    ftactic =>
      refine rb_wp_call_extract_nat_lit_live hExtNat hRo hProg hRProg
        (F := cell (t := i32) outPtr tK ⋆ cell (t := i32) (outPtr + 4#64) tP ⋆
          cell64 (outPtr + 16#64) tIn ⋆ cell64 (outPtr + 24#64) tSc ⋆
          cell64 (outPtr + 32#64) tFu ⋆ cell64 (outPtr + 40#64) tPf ⋆ R)
        (by dsimp only [Arg.val]; rw [rb_bv64_lit8]; framecalc using hm) ?_ ?_
      · intro progNat progPtr heProg hProgNat hRProgN m1 hm1
        dsimp only [Arg.val] at hm1; rw [rb_bv64_lit8] at hm1
        sym =>
          fsteps_nogrp
          ftactic =>
            refine rb_wp_call_extract_nat_lit_live hExtNat hRo hIn hRIn
              (F := cell (t := i32) outPtr tK ⋆ cell (t := i32) (outPtr + 4#64) tP ⋆
                cell64 (outPtr + 8#64) progPtr ⋆ cell64 (outPtr + 24#64) tSc ⋆
                cell64 (outPtr + 32#64) tFu ⋆ cell64 (outPtr + 40#64) tPf ⋆ R)
              (by dsimp only [Arg.val]; rw [rb_bv64_lit16]; framecalc using hm1) ?_ ?_
            · intro inBufNat inBufPtr heIn hInNat hRInN m2 hm2
              dsimp only [Arg.val] at hm2; rw [rb_bv64_lit16] at hm2
              sym =>
                fsteps_nogrp
                ftactic =>
                  refine rb_wp_call_extract_nat_lit_live hExtNat hRo hScr (TwoZoneReach.root rfl)
                    (F := cell (t := i32) outPtr tK ⋆ cell (t := i32) (outPtr + 4#64) tP ⋆
                      cell64 (outPtr + 8#64) progPtr ⋆ cell64 (outPtr + 16#64) inBufPtr ⋆
                      cell64 (outPtr + 32#64) tFu ⋆ cell64 (outPtr + 40#64) tPf ⋆ R)
                    (by dsimp only [Arg.val]; rw [rb_bv64_lit24]; framecalc using hm2) ?_ ?_
                  · intro scrLen scrNatPtr heScr hScrNat _ m3 hm3
                    dsimp only [Arg.val] at hm3; rw [rb_bv64_lit24] at hm3
                    sym =>
                      fsteps_nogrp
                      ftactic =>
                        rename_i hm4
                        refine rb_wp_call_nat_to_u64 hNatU64 (lkDecodeObjsRo_roNat hRo hScrNat)
                          (F := cell (t := i32) outPtr tK ⋆ cell (t := i32) (outPtr + 4#64) tP ⋆
                            cell64 (outPtr + 8#64) progPtr ⋆ cell64 (outPtr + 16#64) inBufPtr ⋆
                            cell64 (outPtr + 32#64) tFu ⋆ cell64 (outPtr + 40#64) tPf ⋆ R)
                          (by dsimp only [Arg.val]; rw [rb_bv64_lit24]; framecalc using hm4) ?_ ?_
                        · intro hScr64 m5 hm5
                          dsimp only [Arg.val] at hm5; rw [rb_bv64_lit24] at hm5
                          have hScrToNat : (BitVec.ofNat 64 scrLen).toNat = scrLen := by
                            rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hScr64]
                          sym =>
                            fsteps_nogrp
                            · tactic =>
                                rename_i hm6
                                exact hFail 4#32 0#64 0#64 0#64 tPf _ (by decide)
                                  (by unfold triggerMem; framecalc using hm6)
                            · ftactic =>
                                have hScrLe : scrLen ≤ maxArenaLen := by
                                  unfold maxArenaLen; bv_omega
                                have hRoPrf := lkDecodeObjsRo_roExpr hRo hProof
                                obtain ⟨_, _, _, hpNe, hpEv, _⟩ := pgExpr_hdr_props hRoPrf
                                apply wp_call_ro_is_ptr hIsPtr
                                simp only [Arg.val, bne_iff_ne.mpr hpNe, hpEv, beq_self_eq_true,
                                  Bool.and_self, ↓reduceIte]
                              fsteps_nogrp
                              ftactic =>
                                refine wp_call_pg_expr_is_ground hGround hRoPrf
                                  (F := cell (t := i32) outPtr tK ⋆
                                    cell (t := i32) (outPtr + 4#64) tP ⋆
                                    cell64 (outPtr + 8#64) progPtr ⋆
                                    cell64 (outPtr + 16#64) inBufPtr ⋆
                                    cell64 (outPtr + 24#64) (BitVec.ofNat 64 scrLen) ⋆
                                    cell64 (outPtr + 32#64) tFu ⋆
                                    cell64 (outPtr + 40#64) tPf ⋆ R)
                                  (by framecalc using hm5) ?_
                                cases hgP : exprDataIsGround (lkExprToRo eProof).data with
                                | false =>
                                  sym =>
                                    fsteps
                                    tactic =>
                                      rename_i hm6
                                      exact hFail 2#32 0#64 0#64 0#64 tPf _ (by decide)
                                        (by unfold triggerMem; framecalc using hm6)
                                | true =>
                                  sym =>
                                    fsteps
                                    tactic =>
                                      rename_i hm6
                                      refine hQ 0#32 progPtr inBufPtr (BitVec.ofNat 64 scrLen)
                                        aProof _ (fun _ =>
                                          ⟨progNat, inBufNat, scrLen, heProg, heIn, heScr,
                                           hScrLe, hgP, hProgNat, hRProgN, hInNat, hRInN,
                                           hScrToNat, rfl⟩)
                                        (by unfold triggerMem; framecalc using hm6)
                        · intro _
                          sym =>
                            fsteps
                            tactic =>
                              rename_i hm5
                              exact hFail 4#32 0#64 0#64 0#64 tPf _ (by decide)
                                (by unfold triggerMem; framecalc using hm5)
                  · intro _
                    sym =>
                      fsteps
                      tactic =>
                        rename_i hm3
                        exact hFail 4#32 0#64 0#64 0#64 tPf _ (by decide)
                          (by unfold triggerMem; framecalc using hm3)
            · intro _
              sym =>
                fsteps
                tactic =>
                  rename_i hm2
                  exact hFail 4#32 0#64 0#64 tSc tPf _ (by decide)
                    (by unfold triggerMem; framecalc using hm2)
      · intro _
        sym =>
          fsteps
          tactic =>
            rename_i hm1
            exact hFail 4#32 0#64 tIn tSc tPf _ (by decide)
              (by unfold triggerMem; framecalc using hm1)

/-- Rooted compiled `Func.wp` theorem for `lk_ro_recognize_wp_trigger.body`. -/
theorem lk_ro_recognize_wp_trigger_rooted_wp (Γ : Env)
    (hIsPtr : Γ.Has "lk_ro_is_ptr" lkRoIsPtrSpec)
    (hTag : Γ.Has "lk_ro_obj_tag" lkRoObjTagSpec)
    (hGet : Γ.Has "lk_ro_ctor_get" lkRoCtorGetSpec)
    (hNatU64 : Γ.Has "lk_ro_nat_to_u64" lkRoNatToU64Spec)
    (hNameEq : Γ.Has "lk_ro_name_eq" lkRoNameEqSpec)
    (hGround : Γ.Has "lk_ro_expr_is_ground" lkRoExprIsGroundSpec)
    (hExtNat : Γ.Has "lk_ro_extract_nat_lit" lkRoExtractNatLitSpec)
    (hFill : Γ.Has "lk_ro_fill_wp_base" lkRoFillWpBaseRootedSpec) :
    ∀ xs m Q X, lkRoRecognizeWpTriggerRootedSpec xs m Q X →
      Func.wp Γ lk_ro_recognize_wp_trigger.body xs m Q X := by
  dsimp [lk_ro_recognize_wp_trigger]
  rintro ⟨exprPtr, rslPtr, evalPtr, outPtr, ⟨⟩⟩ m Q X
    ⟨H, S, m_ro, eE, rslOpt, evalOpt, tK, tP, tPr, tIn, tSc, tFu, tPf, R,
     hRo, he, hRe, hrsl, heval, houtNe, hm, hQ⟩
  unfold Func.wp lk_ro_recognize_wp_trigger_body; dsimp only
  have hFail : ∀ rc tK' tPr' tIn' tSc' tFu' tPf' m', rc ≠ 0#32 →
      (Eq m_ro ⋆ triggerMem outPtr tK' tP tPr' tIn' tSc' tFu' tPf' ⋆ R) m' → Q (rc, ()) m' :=
    fun rc tK' tPr' tIn' tSc' tFu' tPf' m' hne hm' =>
      hQ rc tK' tPr' tIn' tSc' tFu' tPf' m' (fun h => absurd h hne) hm'
  unfold triggerMem at hm
  have hmS : (Eq m_ro ⋆ (cell (t := i32) outPtr tK ⋆ cell (t := i32) (outPtr + 4#64) tP ⋆
      cell64 (outPtr + 8#64) tPr ⋆ cell64 (outPtr + 16#64) tIn ⋆
      cell64 (outPtr + 24#64) tSc ⋆ cell64 (outPtr + 32#64) tFu ⋆
      cell64 (outPtr + 40#64) tPf ⋆ R)) m := by framecalc using hm
  clear hm
  sym =>
    fsteps_nogrp
    ftactic =>
      rename_i m1 hm1 m2 hm2 m3 hm3 m4 hm4 m5 hm5 m6 hm6
      have hTrig0 : (Eq m_ro ⋆ triggerMem outPtr 0#32 tP 0#64 0#64 0#64 0#64 0#64 ⋆ R) m6 := by
        unfold triggerMem; framecalc using hm6
      have hm6R : (Eq m_ro ⋆ (triggerMem outPtr 0#32 tP 0#64 0#64 0#64 0#64 0#64 ⋆ R)) m6 := by
        framecalc using hTrig0
      have hFail1 : Q (1#32, ()) m6 := hFail 1#32 _ _ _ _ _ _ _ (by decide) hTrig0
      have hRoE := lkDecodeObjsRo_roExpr hRo he
      obtain ⟨_, _, hdr0, hne0, hev0, htag0, _, hc0H, _⟩ := pgExpr_hdr_props hRoE
      apply wp_call_ro_is_ptr hIsPtr
      simp only [Arg.val, bne_iff_ne.mpr hne0, hev0, beq_self_eq_true, Bool.and_self, ↓reduceIte]
      refine wp_cmp_eq_jnz (fun h => by cases h) (fun _ => ?_)
      refine wp_call_ro_obj_tag_ptr hTag hne0 hev0 hc0H hm6R ?_; rw [htag0]
      cases eE with
      | app e1E aLastE =>
        rcases he with ⟨e1Ptr, aLastPtr, hct0, he1, haLast⟩
        obtain ⟨_, _, _, _, _, _, hf0⟩ := rb_ctor_ro_fields hRo hct0
        obtain ⟨hce1, hcaLast⟩ := hf0 e1Ptr aLastPtr rfl
        have hRe1 : HeapReach H S e1Ptr := heapReach_of_ctor_field hRe hct0 (by simp)
        have hRaLast : HeapReach H S aLastPtr := heapReach_of_ctor_field hRe hct0 (by simp)
        dsimp only [lkExprToRo, pgExprTag]
        refine wp_cmp_ne_jnz (fun h => absurd rfl h) (fun _ => ?_)
        refine wp_call_pg_expr_is_ground hGround hRoE hm6R ?_
        dsimp only [lkExprToRo, RoExprVal.data]
        by_cases hg0 : exprDataIsGround (LkExpr.app e1E aLastE).data = true
        · simp only [hg0, ↓reduceIte]
          refine wp_cmp_eq_jnz (fun h => by cases h) (fun _ => ?_)
          refine wp_call_ro_ctor_get hGet (rb_roCell64_f1 hcaLast) hm6R ?_
          refine wp_call_ro_ctor_get hGet (rb_roCell64_f0 hce1) hm6R ?_
          refine rb_wp_peel_app_live hIsPtr hTag hGet hRo he1 hRe1 hm6R hFail1
            fun e2E aM1E e2Ptr aM1Ptr h1 he2 hRe2 haM1 hRaM1 => ?_
          subst h1
          refine rb_wp_peel_app_live hIsPtr hTag hGet hRo he2 hRe2 hm6R hFail1
            fun e3E aM2E e3Ptr aM2Ptr h2 he3 hRe3 haM2 hRaM2 => ?_
          subst h2
          refine rb_wp_peel_app_live hIsPtr hTag hGet hRo he3 hRe3 hm6R hFail1
            fun e4E aM3E e4Ptr aM3Ptr h3 he4 hRe4 haM3 hRaM3 => ?_
          subst h3
          have hRo4 := lkDecodeObjsRo_roExpr hRo he4
          obtain ⟨_, _, hdr4, hne4, hev4, htag4, _, hc4H, _⟩ := pgExpr_hdr_props hRo4
          apply wp_call_ro_is_ptr hIsPtr
          simp only [Arg.val, bne_iff_ne.mpr hne4, hev4, beq_self_eq_true, Bool.and_self,
            ↓reduceIte]
          refine wp_cmp_eq_jnz (fun h => by cases h) (fun _ => ?_)
          refine wp_call_ro_obj_tag_ptr hTag hne4 hev4 hc4H hm6R ?_; rw [htag4]
          cases e4E with
          | const hnm us =>
            rcases he4 with ⟨hnPtr, usPtr, hct4, hHn, hUs, _⟩
            obtain ⟨_, _, _, _, _, _, hf4⟩ := rb_ctor_ro_fields hRo hct4
            obtain ⟨hcHn, hcUs⟩ := hf4 hnPtr usPtr rfl
            dsimp only [lkExprToRo, pgExprTag]
            refine wp_cmp_eq_jnz (fun _ => ?_) (fun h => absurd rfl h)
            refine wp_call_ro_ctor_get hGet (rb_roCell64_f1 hcUs) hm6R ?_
            cases us with
            | cons _ _ =>
              rcases hUs with ⟨_, _, hctU, _, _⟩
              obtain ⟨_, _, hevU, _, _, _, _⟩ := rb_ctor_ro_fields hRo hctU
              have hne1 : usPtr ≠ 1#64 := fun h => by rw [h] at hevU; cases hevU
              exact wp_cmp_ne_jnz (fun _ => hFail1) (fun h => absurd h hne1)
            | nil =>
              have hu1 : usPtr = 1#64 := hUs; subst hu1
              refine wp_cmp_ne_jnz (fun h => absurd rfl h) (fun _ => ?_)
              cases evalOpt with
              | none =>
                have hev0' : evalPtr = 0#64 := heval; subst hev0'
                exact wp_cmp_eq_jnz (fun _ => hFail1) (fun h => absurd rfl h)
              | some evNm =>
                rcases heval with ⟨hevNe, hevRo, _⟩
                refine wp_cmp_eq_jnz (fun h => absurd h hevNe) (fun _ => ?_)
                refine wp_call_ro_ctor_get hGet (rb_roCell64_f0 hcHn) hm6R ?_
                refine wp_call_ro_name_eq hNameEq (lkDecodeObjsRo_roName hRo hHn) hevRo hm6R ?_
                intro rE hrE _ hrE01; rcases hrE01 with rfl | rfl
                · exact wp_cmp_eq_jnz (fun _ => hFail1) (fun h => absurd rfl h)
                have hnmEq : lkNameToRo hnm = evNm := hrE rfl
                refine wp_cmp_eq_jnz (fun h => by cases h) (fun _ => ?_)
                apply wp_call_of_spec; apply hFill
                dsimp only [lkRoFillWpBaseRootedSpec, vals, Arg.val]
                refine ⟨H, S, m_ro, aM3E, aM2E, aM1E, aLastE,
                  0#32, tP, 0#64, 0#64, 0#64, 0#64, 0#64, R, hRo,
                  haM3, hRaM3, haM2, hRaM2, haM1, haLast, hRaLast, hTrig0, ?_⟩
                intro brc tPr' tIn' tSc' tPf' m1 hbrc hm1
                refine wp_cmp_ne_jnz
                  (fun hne => hFail brc 0#32 tPr' tIn' tSc' 0#64 tPf' m1 hne hm1)
                  (fun hb0 => ?_)
                subst hb0
                obtain ⟨progNat, inBufNat, scrLen, heP, heI, heS, hScrLe, hgP,
                  hProgN, hRProgN, hInN, hRInN, hScrN, hPfEq⟩ := hbrc rfl
                subst heP; subst heI; subst heS; rw [hPfEq] at hm1
                unfold triggerMem at hm1
                sym =>
                  fsteps
                  tactic =>
                    rename_i hm2
                    refine hQ 0#32 3#32 tPr' tIn' tSc' 0#64 aLastPtr _ (fun _ => ?_)
                      (by unfold triggerMem; framecalc using hm2)
                    refine ⟨⟨3#32, progNat, inBufNat, scrLen, 0, lkExprToRo aLastE⟩, aLastE, ?_,
                      rfl, hProgN, hRProgN, hInN, hRInN, hScrN, rfl, haLast, rfl, hRaLast⟩
                    unfold roRecognizeWpTriggerPure
                    dsimp only [lkExprToRo, lkLitToRo]
                    change (if exprDataIsGround (LkExpr.app _ _).data then _ else none) = _
                    simp [hg0, hnmEq, hScrLe, hgP]
          | app hdE aProgE =>
            rcases he4 with ⟨hdPtr, aProgPtr, hct4, hHd, hProg⟩
            obtain ⟨_, _, _, _, _, _, hf4⟩ := rb_ctor_ro_fields hRo hct4
            obtain ⟨hcHd, hcProg⟩ := hf4 hdPtr aProgPtr rfl
            have hRProg : HeapReach H S aProgPtr := heapReach_of_ctor_field hRe4 hct4 (by simp)
            dsimp only [lkExprToRo, pgExprTag]
            refine wp_cmp_eq_jnz (fun h => by cases h) (fun _ =>
              wp_cmp_eq_jnz (fun _ => ?_) (fun h => absurd rfl h))
            refine wp_call_ro_ctor_get hGet (rb_roCell64_f1 hcProg) hm6R ?_
            refine wp_call_ro_ctor_get hGet (rb_roCell64_f0 hcHd) hm6R ?_
            have hRoH := lkDecodeObjsRo_roExpr hRo hHd
            obtain ⟨_, _, hdrH, hneH, hevH, htagH, _, hcHH, _⟩ := pgExpr_hdr_props hRoH
            apply wp_call_ro_is_ptr hIsPtr
            simp only [Arg.val, bne_iff_ne.mpr hneH, hevH, beq_self_eq_true, Bool.and_self,
              ↓reduceIte]
            refine wp_cmp_eq_jnz (fun h => by cases h) (fun _ => ?_)
            refine wp_call_ro_obj_tag_ptr hTag hneH hevH hcHH hm6R ?_; rw [htagH]
            cases hdE with
            | const hnm us =>
              rcases hHd with ⟨hnPtr, usPtr, hctH, hHn, hUs, _⟩
              obtain ⟨_, _, _, _, _, _, hfH⟩ := rb_ctor_ro_fields hRo hctH
              obtain ⟨hcHn, hcUs⟩ := hfH hnPtr usPtr rfl
              dsimp only [lkExprToRo, pgExprTag]
              refine wp_cmp_ne_jnz (fun h => absurd rfl h) (fun _ => ?_)
              refine wp_call_ro_ctor_get hGet (rb_roCell64_f1 hcUs) hm6R ?_
              cases us with
              | cons _ _ =>
                rcases hUs with ⟨_, _, hctU, _, _⟩
                obtain ⟨_, _, hevU, _, _, _, _⟩ := rb_ctor_ro_fields hRo hctU
                have hne1 : usPtr ≠ 1#64 := fun h => by rw [h] at hevU; cases hevU
                exact wp_cmp_ne_jnz (fun _ => hFail1) (fun h => absurd h hne1)
              | nil =>
                have hu1 : usPtr = 1#64 := hUs; subst hu1
                refine wp_cmp_ne_jnz (fun h => absurd rfl h) (fun _ => ?_)
                cases rslOpt with
                | none =>
                  have hr0 : rslPtr = 0#64 := hrsl; subst hr0
                  exact wp_cmp_eq_jnz (fun _ => hFail1) (fun h => absurd rfl h)
                | some rsNm =>
                  rcases hrsl with ⟨hrNe, hrRo, _⟩
                  refine wp_cmp_eq_jnz (fun h => absurd h hrNe) (fun _ => ?_)
                  refine wp_call_ro_ctor_get hGet (rb_roCell64_f0 hcHn) hm6R ?_
                  refine wp_call_ro_name_eq hNameEq (lkDecodeObjsRo_roName hRo hHn) hrRo hm6R ?_
                  intro rR hrR _ hrR01; rcases hrR01 with rfl | rfl
                  · exact wp_cmp_eq_jnz (fun _ => hFail1) (fun h => absurd rfl h)
                  have hnmEq : lkNameToRo hnm = rsNm := hrR rfl
                  refine wp_cmp_eq_jnz (fun h => by cases h) (fun _ => ?_)
                  apply wp_call_of_spec; apply hFill
                  dsimp only [lkRoFillWpBaseRootedSpec, vals, Arg.val]
                  refine ⟨H, S, m_ro, aProgE, aM3E, aM2E, aLastE,
                    0#32, tP, 0#64, 0#64, 0#64, 0#64, 0#64, R, hRo,
                    hProg, hRProg, haM3, hRaM3, haM2, haLast, hRaLast, hTrig0, ?_⟩
                  intro brc tPr' tIn' tSc' tPf' m1 hbrc hm1
                  refine wp_cmp_ne_jnz
                    (fun hne => hFail brc 0#32 tPr' tIn' tSc' 0#64 tPf' m1 hne hm1)
                    (fun hb0 => ?_)
                  subst hb0
                  obtain ⟨progNat, inBufNat, scrLen, heP, heI, heS, hScrLe, hgP,
                    hProgN, hRProgN, hInN, hRInN, hScrN, hPfEq⟩ := hbrc rfl
                  subst heP; subst heI; subst heS; rw [hPfEq] at hm1
                  unfold triggerMem at hm1
                  sym =>
                    fsteps_nogrp
                    ftactic =>
                      refine rb_wp_call_extract_nat_lit_live hExtNat hRo haM1 hRaM1
                        (F := cell (t := i32) outPtr 0#32 ⋆ cell (t := i32) (outPtr + 4#64) tP ⋆
                          cell64 (outPtr + 8#64) tPr' ⋆ cell64 (outPtr + 16#64) tIn' ⋆
                          cell64 (outPtr + 24#64) tSc' ⋆ cell64 (outPtr + 40#64) aLastPtr ⋆ R)
                        (by dsimp only [Arg.val]; rw [rb_bv64_lit32]; framecalc using hm1) ?_ ?_
                      · intro fuel fuelNatPtr heFu hFuNat _ m2 hm2
                        dsimp only [Arg.val] at hm2; rw [rb_bv64_lit32] at hm2
                        subst heFu
                        sym =>
                          fsteps_nogrp
                          ftactic =>
                            rename_i hm3
                            refine rb_wp_call_nat_to_u64 hNatU64 (lkDecodeObjsRo_roNat hRo hFuNat)
                              (F := cell (t := i32) outPtr 0#32 ⋆
                                cell (t := i32) (outPtr + 4#64) tP ⋆
                                cell64 (outPtr + 8#64) tPr' ⋆ cell64 (outPtr + 16#64) tIn' ⋆
                                cell64 (outPtr + 24#64) tSc' ⋆ cell64 (outPtr + 40#64) aLastPtr ⋆ R)
                              (by dsimp only [Arg.val]; rw [rb_bv64_lit32]; framecalc using hm3)
                              ?_ ?_
                            · intro hFu64 m4 hm4
                              dsimp only [Arg.val] at hm4; rw [rb_bv64_lit32] at hm4
                              have hFuToNat : (BitVec.ofNat 64 fuel).toNat = fuel := by
                                rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hFu64]
                              sym =>
                                fsteps
                                tactic =>
                                  rename_i hm5
                                  refine hQ 0#32 2#32 tPr' tIn' tSc' (BitVec.ofNat 64 fuel)
                                    aLastPtr _ (fun _ => ?_)
                                    (by unfold triggerMem; framecalc using hm5)
                                  refine ⟨⟨2#32, progNat, inBufNat, scrLen, fuel,
                                      lkExprToRo aLastE⟩, aLastE, ?_,
                                    rfl, hProgN, hRProgN, hInN, hRInN, hScrN, hFuToNat,
                                    haLast, rfl, hRaLast⟩
                                  unfold roRecognizeWpTriggerPure
                                  dsimp only [lkExprToRo, lkLitToRo]
                                  change (if exprDataIsGround (LkExpr.app _ _).data then _
                                    else none) = _
                                  simp [hg0, hnmEq, hScrLe, hFu64, hgP]
                            · intro _
                              sym =>
                                fsteps
                                tactic =>
                                  rename_i hm4
                                  exact hFail 4#32 0#32 0#64 0#64 0#64 0#64 0#64 _ (by decide)
                                    (by unfold triggerMem; framecalc using hm4)
                      · intro _
                        sym =>
                          fsteps
                          tactic =>
                            rename_i hm2
                            exact hFail 4#32 0#32 0#64 0#64 0#64 0#64 0#64 _ (by decide)
                              (by unfold triggerMem; framecalc using hm2)
            | bvar _ | fvar _ | mvar _ | sort _ | app _ _ | lam _ _ _ _ | forallE _ _ _ _
            | letE _ _ _ _ _ | lit _ | mdata _ _ | proj _ _ _ =>
              dsimp only [lkExprToRo, pgExprTag]
              exact wp_cmp_ne_jnz (fun _ => by rw [wp_ret]; exact hFail1) (fun h => by cases h)
          | bvar _ | fvar _ | mvar _ | sort _ | lam _ _ _ _ | forallE _ _ _ _
          | letE _ _ _ _ _ | lit _ | mdata _ _ | proj _ _ _ =>
            dsimp only [lkExprToRo, pgExprTag]
            exact wp_cmp_eq_jnz (fun h => by cases h)
              (fun _ => wp_cmp_eq_jnz (fun h => by cases h)
                (fun _ => by rw [wp_ret]; exact hFail1))
        · have hg0f : exprDataIsGround (LkExpr.app e1E aLastE).data = false :=
            Bool.eq_false_iff.mpr hg0
          simp only [hg0f, Bool.false_eq_true, ↓reduceIte]
          exact wp_cmp_eq_jnz (fun _ => by
            rw [wp_ret]; exact hFail 2#32 _ _ _ _ _ _ _ (by decide) hTrig0)
            (fun h => absurd rfl h)
      | bvar _ | fvar _ | mvar _ | sort _ | const _ _ | lam _ _ _ _ | forallE _ _ _ _
      | letE _ _ _ _ _ | lit _ | mdata _ _ | proj _ _ _ =>
        dsimp only [lkExprToRo, pgExprTag]
        exact wp_cmp_ne_jnz (fun _ => by rw [wp_ret]; exact hFail1) (fun h => by cases h)

/-- Direct Layer-1 lift of `lk_ro_recognize_wp_trigger` (`lkRoRecognizeWpTriggerRootedSpec`) into
`sfCanonΓL1 lkSfRtLiveMod ro` (`0` mocks, `0` `Env.override`, `XPost := False`). -/
theorem sfCanonΓL1_has_ro_recognize_wp_trigger_rooted (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_ro_recognize_wp_trigger"
      lkRoRecognizeWpTriggerRootedSpec := by
  have hEm : ∀ {f : Fn} {S : Spec f.as f.rs},
      f ∈ lkWpHookMod.fns → sfIsLiveName f.name = true →
      (⟨f.name, f.as, f.rs, S, false⟩ : SpecEntry) ∈ lkWpHookFullSpecs →
      (sfCanonΓL1 lkSfRtLiveMod ro).Has f.name S := by
    intro f S hmem hlive hsp xs m Q X hs
    exact sfCanonΓL1_embeds_wpHook ro hnd f hmem hlive xs m Q X X
      (Env.Sat.has_of_noExit_false lkWpHookFullEnv_sat hsp rfl xs m Q X hs)
  have hPtr : (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_ro_is_ptr" lkRoIsPtrSpec :=
    hEm (f := lk_ro_is_ptr)
      (by simp [lkWpHookMod, lkHookDispatchMod, lkHookEnvMod, lkHookCodecMod, lkHookCodec_fns])
      (by t_kernel_rfl)
      (by show (⟨"lk_ro_is_ptr", [i64], [i32], lkRoIsPtrSpec, false⟩ : SpecEntry) ∈ _
          simp [lkWpHookFullSpecs, lkHookFullSpecs, lkHookCodecSpecs])
  have hTag : (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_ro_obj_tag" lkRoObjTagSpec :=
    hEm (f := lk_ro_obj_tag)
      (by simp [lkWpHookMod, lkHookDispatchMod, lkHookEnvMod, lkHookCodecMod, lkHookCodec_fns])
      (by t_kernel_rfl)
      (by show (⟨"lk_ro_obj_tag", [i64], [i32], lkRoObjTagSpec, false⟩ : SpecEntry) ∈ _
          simp [lkWpHookFullSpecs, lkHookFullSpecs, lkHookCodecSpecs])
  have hGet : (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_ro_ctor_get" lkRoCtorGetSpec :=
    hEm (f := lk_ro_ctor_get)
      (by simp [lkWpHookMod, lkHookDispatchMod, lkHookEnvMod, lkHookCodecMod, lkHookCodec_fns])
      (by t_kernel_rfl)
      (by show (⟨"lk_ro_ctor_get", [i64, i32], [i64], lkRoCtorGetSpec, false⟩ : SpecEntry) ∈ _
          simp [lkWpHookFullSpecs, lkHookFullSpecs, lkHookCodecSpecs])
  have hNatU64 : (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_ro_nat_to_u64" lkRoNatToU64Spec :=
    hEm (f := lk_ro_nat_to_u64)
      (by simp [lkWpHookMod, lkHookDispatchMod, lkHookEnvMod, lkHookCodecMod, lkHookCodec_fns])
      (by t_kernel_rfl)
      (by show (⟨"lk_ro_nat_to_u64", [i64, i64], [i32], lkRoNatToU64Spec, false⟩ : SpecEntry) ∈ _
          simp [lkWpHookFullSpecs, lkHookFullSpecs, lkHookCodecSpecs])
  have hNameEq : (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_ro_name_eq" lkRoNameEqSpec :=
    hEm (f := lk_ro_name_eq)
      (by simp [lkWpHookMod, lkHookDispatchMod, lkHookEnvMod, lkHookEnv_fns, lkHookEnvCore_fns])
      (by t_kernel_rfl)
      (by show (⟨"lk_ro_name_eq", [i64, i64], [i32], lkRoNameEqSpec, false⟩ : SpecEntry) ∈ _
          simp [lkWpHookFullSpecs, lkHookFullSpecs, lkHookEnvSpecs])
  have hGround : (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_ro_expr_is_ground" lkRoExprIsGroundSpec :=
    hEm (f := lk_ro_expr_is_ground)
      (by simp [lkWpHookMod, lkHookDispatchMod, lkHookEnvMod, lkHookEnv_fns, lkHookEnvCore_fns])
      (by t_kernel_rfl)
      (by show (⟨"lk_ro_expr_is_ground", [i64], [i32], lkRoExprIsGroundSpec, false⟩ : SpecEntry) ∈ _
          simp [lkWpHookFullSpecs, lkHookFullSpecs, lkHookEnvSpecs])
  have hExtNat : (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_ro_extract_nat_lit" lkRoExtractNatLitSpec :=
    hEm (f := lk_ro_extract_nat_lit)
      (by simp [lkWpHookMod, lkHookDispatchMod, lkHookDispatch_fns, lkHookDispatchTrigger_fns])
      (by t_kernel_rfl)
      (by show (⟨"lk_ro_extract_nat_lit", [i64, i64], [i32], lkRoExtractNatLitSpec, false⟩ :
            SpecEntry) ∈ _
          simp [lkWpHookFullSpecs, lkHookFullSpecs, lkHookDispatchSpecs])
  have hFillSub : List.Sublist
      ([lk_ro_is_ptr, lk_ro_nat_to_u64, lk_ro_expr_is_ground, lk_ro_extract_nat_lit] ++
        [lk_ro_fill_wp_base]) lkWpHookMod.fns := by
    have h := List.filter_sublist (p := fun f : Fn =>
      (["lk_ro_is_ptr", "lk_ro_nat_to_u64", "lk_ro_expr_is_ground", "lk_ro_extract_nat_lit",
        "lk_ro_fill_wp_base"] : List Sym).contains f.name) (l := lkWpHookMod.fns)
    have heq : lkWpHookMod.fns.filter (fun f : Fn =>
        (["lk_ro_is_ptr", "lk_ro_nat_to_u64", "lk_ro_expr_is_ground", "lk_ro_extract_nat_lit",
          "lk_ro_fill_wp_base"] : List Sym).contains f.name) =
        [lk_ro_is_ptr, lk_ro_nat_to_u64, lk_ro_expr_is_ground, lk_ro_extract_nat_lit,
          lk_ro_fill_wp_base] := by t_kernel_rfl
    change List.Sublist [lk_ro_is_ptr, lk_ro_nat_to_u64, lk_ro_expr_is_ground,
      lk_ro_extract_nat_lit, lk_ro_fill_wp_base] lkWpHookMod.fns
    rw [← heq]; exact h
  have hFill : (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_ro_fill_wp_base" lkRoFillWpBaseRootedSpec :=
    sfL1_has_of_sub_d2 ro hnd
      (callees := [lk_ro_is_ptr, lk_ro_nat_to_u64, lk_ro_expr_is_ground, lk_ro_extract_nat_lit])
      (f := lk_ro_fill_wp_base) (hFillSub.trans lkWpHookMod_sublist_rtCoreEnv)
      (by t_kernel_rfl) lk_ro_fill_wp_base_wf (by t_kernel_rfl) (by t_kernel_rfl)
      (fun _ _ _ _ _ h => h)
      (fun xs m Q hs => lk_ro_fill_wp_base_rooted_wp _ hPtr hNatU64 hGround hExtNat xs m Q _ hs)
  have hRecSub : List.Sublist
      ([lk_ro_is_ptr, lk_ro_obj_tag, lk_ro_ctor_get, lk_ro_nat_to_u64, lk_ro_name_eq,
        lk_ro_expr_is_ground, lk_ro_extract_nat_lit, lk_ro_fill_wp_base] ++
        [lk_ro_recognize_wp_trigger]) lkWpHookMod.fns := by
    have h := List.filter_sublist (p := fun f : Fn =>
      (["lk_ro_is_ptr", "lk_ro_obj_tag", "lk_ro_ctor_get", "lk_ro_nat_to_u64", "lk_ro_name_eq",
        "lk_ro_expr_is_ground", "lk_ro_extract_nat_lit", "lk_ro_fill_wp_base",
        "lk_ro_recognize_wp_trigger"] : List Sym).contains f.name) (l := lkWpHookMod.fns)
    have heq : lkWpHookMod.fns.filter (fun f : Fn =>
        (["lk_ro_is_ptr", "lk_ro_obj_tag", "lk_ro_ctor_get", "lk_ro_nat_to_u64", "lk_ro_name_eq",
          "lk_ro_expr_is_ground", "lk_ro_extract_nat_lit", "lk_ro_fill_wp_base",
          "lk_ro_recognize_wp_trigger"] : List Sym).contains f.name) =
        [lk_ro_is_ptr, lk_ro_obj_tag, lk_ro_ctor_get, lk_ro_nat_to_u64, lk_ro_name_eq,
          lk_ro_expr_is_ground, lk_ro_extract_nat_lit, lk_ro_fill_wp_base,
          lk_ro_recognize_wp_trigger] := by t_kernel_rfl
    change List.Sublist [lk_ro_is_ptr, lk_ro_obj_tag, lk_ro_ctor_get, lk_ro_nat_to_u64,
      lk_ro_name_eq, lk_ro_expr_is_ground, lk_ro_extract_nat_lit, lk_ro_fill_wp_base,
      lk_ro_recognize_wp_trigger] lkWpHookMod.fns
    rw [← heq]; exact h
  exact sfL1_has_of_sub_d2 ro hnd
    (callees := [lk_ro_is_ptr, lk_ro_obj_tag, lk_ro_ctor_get, lk_ro_nat_to_u64, lk_ro_name_eq,
      lk_ro_expr_is_ground, lk_ro_extract_nat_lit, lk_ro_fill_wp_base])
    (f := lk_ro_recognize_wp_trigger) (hRecSub.trans lkWpHookMod_sublist_rtCoreEnv)
    (by t_kernel_rfl) lk_ro_recognize_wp_trigger_wf (by t_kernel_rfl) (by t_kernel_rfl)
    (fun _ _ _ _ _ h => h)
    (fun xs m Q hs => lk_ro_recognize_wp_trigger_rooted_wp _ hPtr hTag hGet hNatU64 hNameEq
      hGround hExtNat hFill xs m Q _ hs)

/-- **Rooted Gate 1 Total Safety (`lkRoRecognizeWpTrigger_mObj_rooted_total_safe`):**
discharges `lkRoRecognizeWpTriggerRootedSpec` on `mObj`, returning `LiveNatIn`/`LiveExprIn`,
`roExprNamesDepthOk`, AND `HeapReach st.1 S` on all three extracted trigger handles! -/
theorem lkRoRecognizeWpTrigger_mObj_rooted_total_safe
    {e rsl ev trBuf : BitVec 64} {t0 t1 : BitVec 32} {t2 t3 t4 t5 t6 : BitVec 64}
    {eE : LkExpr} {rslNm evNm : LkName} {st : DecodeSt} {S : BitVec 64 → Prop} {mObj : Mem 64}
    {F : Mem 64 → Prop} {m : Mem 64} {Q : Post [i32]}
    (htrNe : trBuf ≠ 0#64) (hRo : LkDecodeObjsRo st.1 mObj)
    (hE : lkDecodeModel.den st e (.expr eE)) (hRE : HeapReach st.1 S e)
    (hEdep : roExprNamesDepthOk (lkExprToRo eE))
    (hRsl : rsl = 0#64 ∨ (lkDecodeModel.denName st rsl rslNm ∧ (lkNameToRo rslNm).depth ≤ 64))
    (hEv : ev = 0#64 ∨ (lkDecodeModel.denName st ev evNm ∧ (lkNameToRo evNm).depth ≤ 64))
    (hm : (Eq mObj ⋆ lkSfWpTriggerMem trBuf t0 t1 t2 t3 t4 t5 t6 ⋆ F) m)
    (hOut : ∀ (rc : BitVec 32) (t0' : BitVec 32)
       (t2' t3' t4' t5' t6' : BitVec 64) (m' : Mem 64),
       (rc = 0#32 → ∃ (tr : RoWpTrigVal) (pfE : LkExpr),
         t0' = tr.kind ∧
         LiveNatIn st.1 t2' tr.progNat ∧ HeapReach st.1 S t2' ∧
         LiveNatIn st.1 t3' tr.inBufNat ∧ HeapReach st.1 S t3' ∧
         t4'.toNat = tr.scrLen ∧ t5'.toNat = tr.fuel ∧
         LiveExprIn st.1 t6' pfE ∧ lkExprToRo pfE = tr.proofExpr ∧
         roExprNamesDepthOk (lkExprToRo pfE) ∧ HeapReach st.1 S t6') →
       (Eq mObj ⋆ lkSfWpTriggerMem trBuf t0' t1 t2' t3' t4' t5' t6' ⋆ F) m' →
       Q (rc, ()) m') :
    lkCps lkRoRecognizeWpTriggerRootedSpec (e, rsl, ev, trBuf, ()) Q m := by
  let rslOpt : Option RoNameVal := if rsl = 0#64 then none else some (lkNameToRo rslNm)
  let evalOpt : Option RoNameVal := if ev = 0#64 then none else some (lkNameToRo evNm)
  have hRslOpt : match rslOpt with
      | none => rsl = 0#64
      | some nm => rsl ≠ 0#64 ∧ RoName mObj rsl nm ∧ nm.depth ≤ 64 := by
    dsimp only [rslOpt]; by_cases h0 : rsl = 0#64
    · rw [ite_eq_left h0]; exact h0
    · rw [ite_eq_right h0]
      rcases hRsl with h | ⟨hd, hdp⟩
      · exact absurd h h0
      · exact ⟨h0, lkDecodeObjsRo_roName hRo hd.2, hdp⟩
  have hEvOpt : match evalOpt with
      | none => ev = 0#64
      | some nm => ev ≠ 0#64 ∧ RoName mObj ev nm ∧ nm.depth ≤ 64 := by
    dsimp only [evalOpt]; by_cases h0 : ev = 0#64
    · rw [ite_eq_left h0]; exact h0
    · rw [ite_eq_right h0]
      rcases hEv with h | ⟨hd, hdp⟩
      · exact absurd h h0
      · exact ⟨h0, lkDecodeObjsRo_roName hRo hd.2, hdp⟩
  refine ⟨st.1, S, mObj, eE, rslOpt, evalOpt, t0, t1, t2, t3, t4, t5, t6, F,
    hRo, hE.2, hRE, hRslOpt, hEvOpt, htrNe,
    by unfold triggerMem; unfold lkSfWpTriggerMem at hm; framecalc using hm,
    fun rc t0' t2' t3' t4' t5' t6' m' hrc hm' => ?_⟩
  refine hOut rc t0' t2' t3' t4' t5' t6' m' (fun hrc0 => ?_)
    (by unfold lkSfWpTriggerMem; unfold triggerMem at hm'; framecalc using hm')
  obtain ⟨tr, pfE, hrec, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := hrc hrc0
  have hdep := roRecognizeWpTriggerPure_proofExpr_depth hrec hEdep
  rw [← h9] at hdep
  exact ⟨tr, pfE, h1, h2, h3, h4, h5, h6, h7, h8, h9, hdep, h10⟩

end

#assert_std3 heapReach_of_ctor_field
#assert_std3 lkRoFillWpBaseRootedSpec
#assert_std3 lkRoRecognizeWpTriggerRootedSpec
#assert_std3 lkRoRecognizeWpTriggerRootedSpec_mono
#assert_std3 lk_ro_fill_wp_base_rooted_wp
#assert_std3 lk_ro_recognize_wp_trigger_rooted_wp
#assert_std3 sfCanonΓL1_has_ro_recognize_wp_trigger_rooted
#assert_std3 lkRoRecognizeWpTrigger_mObj_rooted_total_safe

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivModeVRootedCbSafeBase
