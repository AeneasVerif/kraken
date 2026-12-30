/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2Tc4Part2PolyExprBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeCache
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLePin
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpState
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalcExt.OomFrame
import LeanQbe.T.Logic.FrameCalcExt.GrindPacks
import LeanQbe.T.Logic.C0Grind
import LeanQbe.T.Logic.FrameCalc.WnfTactics
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.Std.Loop
import LeanQbe.T.Logic.FrameCalc.Std.Join
import LeanQbe.T.Logic.FrameCalc.Std.BytesLemmas
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Wave-E6 Polymorphic `instantiate_lparams`: Ascent & Main `lk_expr_instantiate_lparams_pin_le_wp`
(`SingleFile/UnivPolyInstStrictExpr`)

Architecture-free (`0` ISA imports, `0` `@[extern]`, `0` `unsafe`, `0` `maxHeartbeats`, `<= std3`,
`100%` direct `#assert_std3` on ALL public declarations, `0` `sorry`) shard 2/2 completing the
real compiled exact-RC `LkTwoZoneExtInv` + `LkHeapPin` WP proof for
**`lk_expr_instantiate_lparams.body`** (`lk_expr_instantiate_lparams_pin_le_wp`, `0`
`LkBaseWorld`!):

1. **Exact-RC Post-Update & Ascent Helpers**:
   - `linst_post_upd_pin_wp`: `out == 0` OOM transition + conditional `lk_rep_cache_insert` on
     `was_shared != 0`, preserving exact `linstTotalRcP` and `LkHeapPin`.
   - `linst_ascent_tail_pin_wp` & `linst_ascent_pin_wp`: all 6 compound expression constructors
     (`.app`, `.lam`, `.forallE`, `.letE`, `.mdata`, `.proj`) using `UnivAlgExprWpCache`'s exact-RC
     `lkAlgLe_expr_update_*` and `lkExpr_instLP_mdataDepth_p` (`0` extra MData-depth hyp!).
2. **Main Real Compiled C0 WP (`lk_expr_instantiate_lparams_pin_le_wp`)**:
   - Handles BOTH the `0`-param fast path AND the full polymorphic DAG-memoized 4-word DFS path
     (`e.structHasLevelParam = true ∧ lps ≠ [] ∧ lvs ≠ []`) with exact-RC `LkTwoZoneExtInv` +
     `LkHeapPin`!
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2Tc4Part2PolyExpr

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Index64 LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.Spec
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObjDec
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsTwoZoneExt
open LeanQbe.T.Examples.LeanKernel.Core.Instantiate
open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Core.ProofsData
open LeanQbe.T.Examples.LeanKernel.Core.ProofsTwoZone
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgLevel (region_sep_unpack)
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgCommon (LkRepCacheBuf bytes64_length_eq)
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpFullCic (lkMDataDepth)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivHeapDen
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpZoneEx
  (lkDecExtCoreSpec lkTwoZoneExt_malloc_buf lkTwoZoneExt_free_buf)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpCtors
  (lkExprMkSortExtSpec lkExprMkConstExtSpec)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpState (liveExpr_ptr_props)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicUnifiedWpBase (rcUnit)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcWhnfDeepWpBase
  (rcAdd1 rcSupp liveExprIn_liveObjAtH heapReach_mono_root)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgExprWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgExprWpCache
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgExprWpInstCore
  (cacheBaseExtD allocMap_er_ins_d lkExtFramed_dfs_craw_only
   kLetD kLoadD kCallD kJnzTD kJnzED kGrpB0D kGrpED kFD kL0D)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgNatRecWpBase (LkAlgHeapInvLe)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeCoreOps (lkAlgLe_inc lkAlgLe_weaken_R)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLePin (lkPinBase_of_algLe)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeCache (lkAlgLe_expr_update_app
  lkAlgLe_expr_update_binder lkAlgLe_expr_update_let lkAlgLe_expr_update_mdata
  lkAlgLe_expr_update_proj)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivPolyInstStrictBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivPolyInstStrictLevel
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivPolyInstStrictExprBase hiding LkLInstLoopMemP
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2Tc4Part2PolyBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2Tc4Part2PolyLevel
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2Tc4Part2PolyRel
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2Tc4Part2PolyExprBase
open scoped LeanQbe.T.FC LeanQbe.T.BvHom LeanQbe.T.FC.Ext

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivV2Tc4Part2PolyExpr leaked arch imports: {arch.toList}"

/-! ## 1. Local Stepper & Shared Ascent Helpers -/

private theorem opEq_eq (t : Ty) : OpCode.eq t = .cmp .eq t t.mask rfl := rfl
private theorem opNe_eq (t : Ty) : OpCode.ne t = .cmp .ne t t.mask rfl := rfl
private theorem opUlt_eq (t : Ty) : OpCode.ult t = .cmp .ult t t.mask rfl := rfl
private theorem opUle_eq (t : Ty) : OpCode.ule t = .cmp .ule t t.mask rfl := rfl
private theorem opUgt_eq (t : Ty) : OpCode.ugt t = .cmp .ugt t t.mask rfl := rfl
private theorem opUge_eq (t : Ty) : OpCode.uge t = .cmp .uge t t.mask rfl := rfl
private theorem lift1_bits {f : ∀ {n}, BitVec n → BitVec n} {g} {n} (a : BitVec n) :
    lift1 f g (.bits n) a = f a := rfl
private theorem lift2_bits {f : ∀ {n}, BitVec n → BitVec n → BitVec n} {g} {n} (a b : BitVec n) :
    lift2 f g (.bits n) a b = f a b := rfl
private theorem liftCmp_bits {f : ∀ {n}, BitVec n → BitVec n → Bool} {g} {n} (a b : BitVec n) :
    liftCmp f g (.bits n) a b = f a b := rfl
private theorem liftCmp_bool {f : ∀ {n}, BitVec n → BitVec n → Bool} {g} (a b : Bool) :
    liftCmp f g .bool a b = g a b := rfl
private theorem wpu_dec_f (p : Prop) [Decidable p] : (decide p = false) = ¬p :=
  propext decide_eq_false_iff_not
private theorem wpu_beq_t {α : Type} [BEq α] [LawfulBEq α] (a b : α) :
    ((a == b) = true) = (a = b) := propext beq_iff_eq
private theorem wpu_bne_t {α : Type} [BEq α] [LawfulBEq α] (a b : α) :
    ((a != b) = true) = (a ≠ b) := propext bne_iff_ne
private theorem wpu_beq_f {α : Type} [BEq α] [LawfulBEq α] (a b : α) :
    ((a == b) = false) = (a ≠ b) := propext beq_eq_false_iff_ne
private theorem wpu_bne_f {α : Type} [BEq α] [LawfulBEq α] (a b : α) :
    ((a != b) = false) = (a = b) := propext bne_eq_false_iff_eq
private theorem wpu_not_t (b : Bool) : ((!b) = true) = (b = false) := by cases b <;> simp
private theorem wpu_ex_l {α : Sort _} {a' : α} {p : α → Prop} :
    (∃ a, a' = a ∧ p a) = p a' := propext exists_eq_left'

local fc_simp_set! wpa := [
  op1_eq_mk, op2_eq_mk, wp_let_copy_eq, wp_let_add_eq, wp_let_sub_eq, wp_let_mul_eq,
  wp_let_and_eq, wp_let_or_eq, wp_let_shl_eq, wp_let_lshr_eq, wp_let_cmp_eq,
  wp_let_select_eq, wp_let_zext_eq, wp_let_trunc_eq, wp_let_ofBool_eq,
  wp_load, wp_store, wp_jnz, wp_jump, wp_ret,
  opEq_eq, opNe_eq, opUlt_eq, opUle_eq, opUgt_eq, opUge_eq,
  vals_nil, vals_cons, Arg.val_var, Arg.val_imm, Blocks.get_here, Blocks.get_there,
  evalBits_eq_beq, evalBits_ne_bne, evalBits_ult_eq, evalBits_ule_eq,
  evalBits_ugt_eq, evalBits_uge_eq, evalBool_eq_beq, evalBool_ne_bne,
  lift1_bits, lift2_bits, liftCmp_bits, liftCmp_bool, shl_three,
  cast_eq, ite_self, Bool.false_or, Bool.or_false, Bool.true_and, Bool.and_true,
  Bool.not_true, Bool.not_false, Bool.false_eq_true, Bool.true_eq_false, ite_true, ite_false,
  true_and, and_true, false_implies, true_implies, Option.some.injEq, wpu_ex_l,
  decide_eq_true_eq, wpu_dec_f, wpu_beq_t, wpu_bne_t, ne_eq,
  wpu_not_t, wpu_beq_f, wpu_bne_f, beq_self_eq_true,
  BitVec.reduceToNat, Nat.reduceMod, Nat.reduceLeDiff
]

private theorem jnz_t {b : Bool} {P Q : Prop} (hb : b = true) (hp : P) :
    (b = true → P) ∧ (b = false → Q) := ⟨fun _ => hp, fun h => (by rw [hb] at h; cases h)⟩
private theorem jnz_f {b : Bool} {P Q : Prop} (hb : b = false) (hq : Q) :
    (b = true → P) ∧ (b = false → Q) := ⟨fun h => (by rw [hb] at h; cases h), fun _ => hq⟩
private theorem jnz_p {P A B : Prop} (hp : P) (ha : A) : (P → A) ∧ (¬P → B) :=
  ⟨fun _ => ha, fun h => absurd hp h⟩
private theorem jnz_np {P A B : Prop} (hp : ¬P) (hb : B) : (P → A) ∧ (¬P → B) :=
  ⟨fun h => absurd h hp, fun _ => hb⟩
private theorem jnz_ne_t {α : Type} {a b : α} {A B : Prop} (h : a ≠ b) (ha : A) :
    (¬a = b → A) ∧ (a = b → B) := ⟨fun _ => ha, fun heq => absurd heq h⟩
private theorem jnz_ne_f {α : Type} {a b : α} {A B : Prop} (h : a = b) (hb : B) :
    (¬a = b → A) ∧ (a = b → B) := ⟨fun hne => absurd h hne, fun _ => hb⟩
private theorem sep_pull2_p {A B C D : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ ((B ⋆ C) ⋆ D)) m) : (B ⋆ (A ⋆ C ⋆ D)) m := by fperm h

private theorem wpCall {Γ : Env} {as bs cs : List Ty} {nm : Sym} {S : Spec as bs}
    {xs : Tup (Arg Val) as} {k : Tup Val bs → Expr Val Cont cs} {m : Mem 64} {Q : Post cs}
    {X : XPost} (h : Γ.Has nm S) (hs : S (vals xs) m (fun r m' => wp Γ Q X (k r) m') X) :
    wp Γ Q X (Expr.call nm xs k) m := wp_call_of_spec xs k (h _ _ _ _ hs)
private theorem wp_fwd_join {Γ : Env} {rs ts : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {b : Tup Val ts → Expr Val Cont rs} {entry : Tup Cont [ts] → Expr Val Cont rs}
    (h : ∀ J : Cont ts, (∀ xs ml, wp Γ Q X (b xs) ml → J xs ml) → wp Γ Q X (entry (J, ())) m) :
    wp Γ Q X (.group (sig := [ts]) (fun _ => .cons b .nil) entry) m :=
  wp_join_group (fun xs ml => wp Γ Q X (b xs) ml) (fun _ _ _ hb => hb) h

private abbrev wasSharedExprP (ep : BitVec 64) (Jws : Cont [i32]) : Expr Val Cont [i64] :=
  .call "lk_is_likely_unshared" (as := [i64]) (bs := [i32]) (.var ep, ()) fun pu =>
    .let_ { sig := [i32, i32], code := .cmp .eq i32 .bool (by decide),
            args := (.var pu.fst, .imm 0, ()) } fun pc =>
      .jnz (.var pc.fst) (.jump Jws (.imm 1, ())) (.jump Jws (.imm 0, ()))

private structure EnvPE (Γ : Env) : Prop where
  mk ::
  (hRealloc : Γ.Has "c0_mheap_realloc" c0MheapReallocSpec)
  (hFree : Γ.Has "c0_mheap_free" c0MheapFreeSpec)
  (hTag : Γ.Has "lk_obj_tag" lkObjTagSpec)
  (hInc : Γ.Has "lk_inc" lkIncSpec)
  (hDec : Γ.Has "lk_dec" lkDecExtCoreSpec)
  (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec)
  (hHasLP : Γ.Has "lk_expr_has_level_param" lkExprHasLevelParamSpec)
  (hMkSort : Γ.Has "lk_expr_mk_sort" lkExprMkSortExtSpec)
  (hMkConst : Γ.Has "lk_expr_mk_const" lkExprMkConstExtSpec)
  (hLvlInst : Γ.Has "lk_level_instantiate" lkLevelInstantiatePinLeSpec)
  (hLvlListInst : Γ.Has "lk_level_list_instantiate" lkLevelListInstantiatePinLeSpec)
  (hUnsh : Γ.Has "lk_is_likely_unshared" lkIsLikelyUnsharedSpec)
  (hRepLk : Γ.Has "lk_rep_cache_lookup" lkRepCacheLookupSpec)
  (hRepIns : Γ.Has "lk_rep_cache_insert" lkRepCacheInsertRcSpec)
  (hRepDes : Γ.Has "lk_rep_cache_destroy" lkRepCacheDestroyExtSpec)
  (hUpdApp : Γ.Has "lk_expr_update_app" lkExprUpdateAppExtSpec)
  (hUpdLam : Γ.Has "lk_expr_update_lam" (lkExprUpdateBinderExtSpec 6 29#32))
  (hUpdFor : Γ.Has "lk_expr_update_forall" (lkExprUpdateBinderExtSpec 7 31#32))
  (hUpdLet : Γ.Has "lk_expr_update_let" lkExprUpdateLetExtSpec)
  (hUpdMd : Γ.Has "lk_expr_update_mdata" lkExprUpdateMDataExtSpec)
  (hUpdProj : Γ.Has "lk_expr_update_proj" lkExprUpdateProjExtSpec)

private theorem linst_was_shared_join_p {Γ : Env} {rt ep : BitVec 64} {H : LkHeapMap}
    {ext : AllocMap} {F : Mem 64 → Prop} {e : LkExpr} {m : Mem 64} {Q : Post [i64]} {X : XPost}
    {body : Tup Val [i32] → Expr Val Cont [i64]}
    (env : EnvPE Γ) (he : LiveExprIn H ep e)
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m)
    (hbody : ∀ ws : BitVec 32, wp Γ Q X (body (ws, ())) m) :
    wp Γ Q X (.group (sig := [[i32]]) (fun _ => .cons body .nil)
      fun Jws => wasSharedExprP ep Jws.fst) m :=
  wp_join_state1 (t := i32) (α := BitVec 32) id (fun _ ml => m = ml)
    (fun _ ws _ h => h ▸ hbody ws) fun Jws hJws => by
      refine wpCall env.hUnsh <| lkAlgRc_is_likely_unshared he hm fun b hb => ?_; fsimp [wpa]
      rcases hb with rfl | rfl
      · exact jnz_p rfl (hJws 1#32 m rfl)
      · exact jnz_np (by decide) (hJws 0#32 m rfl)

private abbrev postUpdGroupExprP {craw : BitVec 64} (rt craw' : BitVec 64) (fr : LkLInstFrameP)
    (st : LkLInstLoopStP craw) (wasShared : BitVec 32) (out : BitVec 64)
    (JaOut : Cont LInstAscTsP) : Expr Val Cont [i64] :=
  .group (sig := [[i64, i32]])
    (fun _ => .cons (fun p3 =>
      .jump JaOut (.var (st.top - (1 : BitVec 64)), .var st.cur,
        .var st.hasRes, .var p3.fst, .var p3.snd.fst, ())) .nil)
    fun Ju =>
      .let_ { sig := [i64, i64], code := .cmp .eq i64 .bool (by decide),
              args := (.var out, .imm 0, ()) } fun pc =>
        .jnz (.var pc.fst) (.jump Ju.fst (.var st.res, .imm 1, ()))
          (.group (sig := [[]])
            (fun _ => .cons (fun _ => .jump Ju.fst (.var out, .var st.oom, ())) .nil)
            fun J2 =>
              .let_ { sig := [i32, i32], code := .cmp .ne i32 .bool (by decide),
                      args := (.var wasShared, .imm 0, ()) } fun pw =>
                .jnz (.var pw.fst)
                  (.call "lk_rep_cache_insert" (as := [i64, i64, i64, i32, i64])
                    (bs := [i64]) (.var rt, .var craw', .var fr.origp, .imm 0, .var out, ())
                    fun _ => .jump J2.fst ())
                  (.jump J2.fst ()))

private theorem linst_post_upd_pin_wp {Γ : Env} {M : Nat} {rt craw out : BitVec 64}
    {wasShared : BitVec 32} {H0 H1 : LkHeapMap} {R : BitVec 64 → Nat} {ext0 : AllocMap}
    {crawCap : Nat} {e0 : LkExpr} {lps : List LkName} {lvs : List LkLevel} {F : Mem 64 → Prop}
    {Q : Post [i64]} {X : XPost} {st : LkLInstLoopStP craw} {fr : LkLInstFrameP}
    {rest : List LkLInstFrameP} {JaOut : Cont LInstAscTsP} {m1 : Mem 64}
    (env : EnvPE Γ) (hFr0 : LkExtFramed ext0 F)
    (hinv : LkLInstLoopInvLe M H0 R ext0 crawCap e0 lps lvs st) (hfrEq : st.frames = fr :: rest)
    (hoom0 : st.oom = 0#32) (hhr1 : st.hasRes = 1#32)
    (hfrSt : lkExprInstLPFrameWorkP fr.orig fr.st = 1)
    (hPin1 : LkHeapPin H0 H1) (hle01 : LkHeapLeOn
      (HeapReach st.H (rcSupp (fun q => R q + lkRepSlotRc st.cb.slots q + linstStackRcP rest q)))
      st.H H1)
    (hSt1 : LkAlgHeapInvLe M H1 (if out = 0#64 then
        fun q => R q + lkRepSlotRc st.cb.slots q + linstStackRcP rest q
      else rcAdd1 (fun q => R q + lkRepSlotRc st.cb.slots q + linstStackRcP rest q) out))
    (hout : out ≠ 0#64 → ∃ rE, LiveExprIn H1 out rE ∧ v2ExprInstRel lps lvs fr.orig rE)
    (hm1 : (LkTwoZoneExtInv rt H1 LkPersistMap.empty st.ext ⋆ st.cb.mem ⋆
      bytes st.stk (bytes64 (linstFramesWordsP rest.reverse) ++ (bytes64 fr.words ++ st.tail)) ⋆
      (region (craw + 408#64) (crawCap - 408) ⋆ F)) m1)
    (hJa : LInstAscContOkLe M rt H0 R ext0 crawCap e0 lps lvs
      (region (craw + 408#64) (crawCap - 408) ⋆ F) st JaOut) :
    wp Γ Q X (postUpdGroupExprP rt craw fr st wasShared out JaOut) m1 := by
  let F1 := region (craw + 408#64) (crawCap - 408) ⋆ F
  rcases hinv with ⟨hPin0, hSt0, hstk0, hstkCraw, hstkNone, hbase, hcbWf0, hcbKeys0, hflen, htopLe,
    hcapPos, hcapLe, hstkCapLe, hstkCapLt, hstkFit, htotLen, _, hstLe, hok⟩
  obtain ⟨_, hfrs0, _, _⟩ := hok hoom0
  rw [hfrEq] at hfrs0 hflen htotLen hstLe
  rcases hfrs0 with ⟨⟨horig0, _⟩, _, hrest0⟩
  simp only [List.length_cons] at hflen htotLen
  obtain ⟨htpSub, htlPop⟩ := linst_pop_arith_p (fr := fr) hflen htotLen
  have hstkPos : 0 < st.stkCap := by omega
  have hbsLen : (bytes64 (linstFramesWordsP rest.reverse) ++ (bytes64 fr.words ++ st.tail)).length =
      st.stkCap := by
    rw [List.length_append, bytes64_length_eq, linstFramesWordsP_length, List.length_reverse]; omega
  have hcbWf1 := v2RepCacheWfOn_mono_pin hSt0.1 hPin0 hPin1
    (R := fun q => R q + linstStackRcP rest q)
    (hle01.anti (heapReach_mono_root fun q hq => by
      unfold rcSupp at hq ⊢; dsimp only at hq ⊢; omega)) hcbKeys0 hcbWf0
  have hrest1 := v2LInstFramesOk_mono_on (Rbase := fun q => R q + lkRepSlotRc st.cb.slots q)
    (hle01.anti (heapReach_mono_root fun q hq => by
      unfold rcSupp at hq ⊢; dsimp only at hq ⊢; omega)) hrest0
  unfold postUpdGroupExprP; refine wp_fwd_join fun Ju hJu => ?_; fsimp [wpa]
  have hmeasPop : ∀ (o' hr' : BitVec 32) (H' : LkHeapMap) (ext' : AllocMap)
      (cb' : LkRepCacheBuf craw) (r' : BitVec 64) (e' : LkExpr), hr' = 1#32 →
      ({ st with
          top := st.top - 1#64, hasRes := hr', res := r', oom := o', H := H',
          ext := ext', cb := cb', frames := rest, tail := bytes64 fr.words ++ st.tail,
          topE := e' } : LkLInstLoopStP craw).meas < st.meas := by
    intro o' hr' _ _ _ _ _ hhr'; dsimp only [LkLInstLoopStP.meas]; rw [hoom0, hhr1, hfrEq, hhr']
    simp only [List.map_cons, lkExprInstLPStackWorkP, hfrSt,
      show (1#32 : BitVec 32) ≠ 0#32 by decide, ↓reduceIte]
    split <;> omega
  by_cases hout0 : out = 0#64
  · rw [ite_eq_left hout0] at hSt1
    exact jnz_p hout0 (hJu _ m1 (hJa { st with
      top := st.top - 1#64, oom := 1#32, H := H1,
      frames := rest, tail := bytes64 fr.words ++ st.tail } m1
      (by simpa [hhr1] using hmeasPop 1#32 1#32 H1 st.ext st.cb st.res st.topE rfl)
      ⟨hPin1, by
        have hEq : (fun q => R q + lkRepSlotRc st.cb.slots q + linstStackRcP rest q) =
            linstTotalRcP R st.cb rest 1#32 st.hasRes st.res := by
          funext q; simp [linstTotalRcP, show (1#32 : BitVec 32) ≠ 0#32 by decide]
        exact hEq ▸ hSt1, hstk0, hstkCraw, hstkNone, hbase, hcbWf1,
        hcbKeys0, htpSub.symm, by change (st.top - 1#64).toNat ≤ st.cap.toNat; rw [htpSub]; omega,
        hcapPos, hcapLe, hstkCapLe, hstkCapLt, hstkFit, htlPop, Or.inr rfl,
        fun f hf => hstLe f (List.mem_cons_of_mem fr hf), fun h => by cases h⟩
      hm1 rfl rfl))
  · obtain ⟨rE, houtL, houtRel⟩ := hout hout0; rw [ite_eq_right hout0] at hSt1
    refine jnz_np hout0 (wp_join_state0 (α := LkHeapMap × AllocMap × LkRepCacheBuf craw)
      (fun a m2 => let (H2, ext2, cb2) := a
        LkHeapPin H0 H2 ∧
        LkAlgHeapInvLe M H2 (linstTotalRcP R cb2 rest 0#32 1#32 out) ∧
        cacheBaseExtD craw cb2 ext2 = (ext0.insert craw crawCap).insert st.stk st.stkCap ∧
        v2RepCacheWfOn cb2 ext2 H2 (v2ExprInstRel lps lvs) ∧
        (∀ ent ∈ cb2.slots, ent.key ≠ 0#64 → ∃ e, LiveExprIn H0 ent.key e) ∧
        v2LInstFramesOk H0 H2 lps lvs e0 rest fr.orig ∧
        LiveExprIn H2 out rE ∧
        (LkTwoZoneExtInv rt H2 LkPersistMap.empty ext2 ⋆ cb2.mem ⋆
          bytes st.stk (bytes64 (linstFramesWordsP rest.reverse) ++ (bytes64 fr.words ++ st.tail)) ⋆
          F1) m2) ?_ ?_)
    · rintro _J2 ⟨H2, ext2, cb2⟩ m2 ⟨hP2, hS2, hb2, hc2, hk2, hfr2, ho2, hm2⟩
      refine hJu _ m2 ?_; dsimp only [wp, vals, Arg.val]; rw [hhr1]
      exact hJa { st with
        top := st.top - 1#64, hasRes := 1#32, res := out, H := H2,
        ext := ext2, cb := cb2, frames := rest, tail := bytes64 fr.words ++ st.tail,
        topE := fr.orig } m2 (hmeasPop st.oom 1#32 H2 ext2 cb2 out fr.orig rfl)
        ⟨hP2, by rw [hoom0]; exact hS2, hstk0, hstkCraw, hstkNone, hb2, hc2, hk2, htpSub.symm,
          by change (st.top - 1#64).toNat ≤ st.cap.toNat; rw [htpSub]; omega,
          hcapPos, hcapLe, hstkCapLe, hstkCapLt, hstkFit, htlPop, Or.inl hoom0,
          fun f hf => hstLe f (List.mem_cons_of_mem fr hf),
          fun _ => ⟨Or.inr rfl, hfr2, (fun h => by cases h), fun _ => ⟨rE, ho2, houtRel⟩⟩⟩
        hm2 rfl rfl
    · intro J2 hJ2; fsimp [wpa]
      have hSt1Tot : LkAlgHeapInvLe M H1 (linstTotalRcP R st.cb rest 0#32 1#32 out) := by
        have hEq : rcAdd1 (fun q => R q + lkRepSlotRc st.cb.slots q + linstStackRcP rest q) out =
            linstTotalRcP R st.cb rest 0#32 1#32 out := by
          funext q; simp only [linstTotalRcP, rcAdd1, rcUnit]
          by_cases h : q = out <;> simp [h] <;> omega
        exact hEq ▸ hSt1
      by_cases hws0 : wasShared = 0#32
      · exact jnz_ne_f hws0 (hJ2 (H1, st.ext, st.cb) m1
          ⟨hPin1, hSt1Tot, hbase, hcbWf1, hcbKeys0, hrest1, houtL, hm1⟩)
      · refine jnz_ne_t hws0 ?_
        have hcExt : st.ext craw ≠ none := by
          rw [cacheBaseExtD_craw_some_p hstkCraw hbase]; simp
        have hStIns : LkAlgHeapInvLe M H1 (fun q => (R q + linstStackRcP rest q + rcUnit out q) +
            lkRepSlotRc st.cb.slots q) := by
          have hEq : linstTotalRcP R st.cb rest 0#32 1#32 out =
              (fun q => (R q + linstStackRcP rest q + rcUnit out q) +
                lkRepSlotRc st.cb.slots q) := by
            funext q; simp only [linstTotalRcP, and_self, ↓reduceIte]; omega
          exact hEq ▸ hSt1Tot
        exact wpCall env.hRepIns <| by
          dsimp only [vals, Arg.val]
          exact v2RepCacheBuf_le_insert
            (F := bytes st.stk (bytes64 (linstFramesWordsP rest.reverse) ++
              (bytes64 fr.words ++ st.tail)) ⋆ F1) hcExt
            (fun hne => by
              have h := lkExtFramed_linst_erase_cb hFr0 hstkPos hbsLen hne hbase
              intro p c hp m2 hm2; exact h p c hp m2 (by fperm hm2))
            hStIns hcbWf1 (liveExprIn_mono hPin1.1 horig0) houtL houtRel (by fperm hm1)
            fun _ H2 ext2 cb2 m2 hPin12 hExt2 hcb2 hk2 hSt2 hm2 =>
              hJ2 (H2, ext2, cb2) m2 ⟨lkHeapPin_trans hPin1 hPin12,
                by
                  have hEq : (fun q => (R q + linstStackRcP rest q + rcUnit out q) +
                      lkRepSlotRc cb2.slots q) = linstTotalRcP R cb2 rest 0#32 1#32 out := by
                    funext q; simp only [linstTotalRcP, and_self, ↓reduceIte]; omega
                  exact hEq ▸ hSt2,
                (cacheBaseExtD_ins_pres_p hExt2).trans hbase, hcb2,
                fun ent he hk => by
                  rcases hk2 ent he hk with ⟨e', he', heq⟩ | heq
                  · rw [← heq]; exact hcbKeys0 e' he' (heq ▸ hk)
                  · exact ⟨fr.orig, heq ▸ horig0⟩,
                v2LInstFramesOk_mono hPin12.1 hrest1, liveExprIn_mono hPin12.1 houtL, by fperm hm2⟩

private theorem linst_adv_finish_pin_wp {M : Nat} {rt craw : BitVec 64}
    {H0 : LkHeapMap} {R : BitVec 64 → Nat} {ext0 : AllocMap} {crawCap : Nat}
    {e0 : LkExpr} {lps : List LkName} {lvs : List LkLevel} {F : Mem 64 → Prop}
    {st : LkLInstLoopStP craw} {fr : LkLInstFrameP} (fr2 : LkLInstFrameP)
    {rest : List LkLInstFrameP} {ch : LkExpr} {chp : BitVec 64} {m1 : Mem 64}
    {J : Cont LInstAscTsP}
    (hinv : LkLInstLoopInvLe M H0 R ext0 crawCap e0 lps lvs st) (hfrEq : st.frames = fr :: rest)
    (hoom0 : st.oom = 0#32) (hhr1 : st.hasRes = 1#32)
    (horigEq : fr2.orig = fr.orig) (horigpEq : fr2.origp = fr.origp) (hfr2Le : fr2.st ≤ 2)
    (hrcEq : ∀ q, fr2.rc q = fr.rc q + rcUnit st.res q)
    (hfrStWf : v2LInstFrameStWf st.H lps lvs fr2) (hexp2 : fr2.expectChild =
      ch) (hch0 : LiveExprIn H0 chp ch)
    (hwk : lkExprInstLPFrameWorkP fr2.orig fr2.st + lkExprInstLPWorkP ch <
      lkExprInstLPFrameWorkP fr.orig fr.st)
    (hm1 : (bytes st.stk (bytes64 (linstFramesWordsP (fr2 :: rest).reverse) ++ st.tail) ⋆
      (LkTwoZoneExtInv rt st.H LkPersistMap.empty st.ext ⋆ st.cb.mem ⋆
        (region (craw + 408#64) (crawCap - 408) ⋆ F))) m1)
    (hJ : LInstAscContOkLe M rt H0 R ext0 crawCap e0 lps lvs
      (region (craw + 408#64) (crawCap - 408) ⋆ F) st J) :
    J (st.top, chp, 0#32, 0#64, st.oom, ()) m1 := by
  rcases hinv with ⟨hPin, hSt, hstk0, hstkCraw, hstkNone, hbase, hcbWf, hcbKeys0, hflen, htopLe,
    hcapPos, hcapLe, hstkCapLe, hstkCapLt, hstkFit, htotLen, _, hstLe, hok⟩
  obtain ⟨_, hfrs, _, _⟩ := hok hoom0; rw [hfrEq] at hfrs hflen htotLen hstLe
  let stN : LkLInstLoopStP craw :=
    { st with cur := chp, hasRes := 0#32, res := 0#64, frames := fr2 :: rest, topE := ch }
  have hRcMove : linstTotalRcP R st.cb st.frames st.oom st.hasRes st.res =
      linstTotalRcP R st.cb (fr2 :: rest) st.oom 0#32 0#64 := by
    funext q; rw [hfrEq]; simp only [linstTotalRcP, linstStackRcP, hoom0, hhr1, hrcEq q]
    simp only [and_self, ↓reduceIte, show (0#32 : BitVec 32) ≠ 1#32 by decide, and_false]
    omega
  exact hJ stN m1 (by
    simp only [stN, LkLInstLoopStP.meas, hoom0, hhr1, hfrEq, List.map_cons, lkExprInstLPStackWorkP,
      show (1#32 : BitVec 32) ≠ 0#32 by decide, ↓reduceIte]; omega)
    ⟨hPin, hRcMove ▸ hSt, hstk0, hstkCraw, hstkNone, hbase, hcbWf, hcbKeys0,
      by simpa [stN] using hflen, htopLe, hcapPos, hcapLe, hstkCapLe, hstkCapLt, hstkFit,
      by simpa [stN] using htotLen, Or.inl hoom0,
      fun f hf => by
        rcases List.mem_cons.mp hf with rfl | h
        · exact hfr2Le
        · exact hstLe f (List.mem_cons_of_mem fr h),
      fun _ => ⟨Or.inl rfl, ⟨⟨horigEq.symm ▸ horigpEq.symm ▸ hfrs.1.1, hfrStWf⟩, hexp2,
        horigEq ▸ hfrs.2.2⟩, fun _ => hch0, (fun h => by cases h)⟩⟩
    (by unfold LkLInstLoopMemP; dsimp only [stN]; fperm hm1) rfl rfl

private theorem linst_ascent_prep_p {M : Nat} {rt craw : BitVec 64}
    {H0 : LkHeapMap} {R : BitVec 64 → Nat} {ext0 : AllocMap} {crawCap : Nat}
    {e0 : LkExpr} {lps : List LkName} {lvs : List LkLevel} {F : Mem 64 → Prop}
    {st : LkLInstLoopStP craw} {fr : LkLInstFrameP} {rest : List LkLInstFrameP} {m : Mem 64}
    (hFr0 : LkExtFramed ext0 F)
    (hinv : LkLInstLoopInvLe M H0 R ext0 crawCap e0 lps lvs st) (hfrEq : st.frames = fr :: rest)
    (hoom0 : st.oom = 0#32) (hhr1 : st.hasRes = 1#32)
    (hm : LkLInstLoopMemP rt (region (craw + 408#64) (crawCap - 408) ⋆ F) st m) :
    let F1 := region (craw + 408#64) (crawCap - 408) ⋆ F
    st.top ≠ 0#64 ∧ 32 * (rest.length + 1) + st.tail.length < 2 ^ 64 ∧
    v2LInstFrameWf H0 st.H lps lvs fr ∧ fr.expectChild = st.topE ∧
    (∃ rE, LiveExprIn st.H st.res rE ∧ v2ExprInstRel lps lvs st.topE rE) ∧
    LkExtFramed st.ext (st.cb.mem ⋆ bytes st.stk
      (bytes64 (linstFramesWordsP rest.reverse) ++ (bytes64 fr.words ++ st.tail)) ⋆ F1) ∧
    (∀ j < 4, st.stk + ((((st.top - 1#64) <<< (2 : BitVec 64)) + BitVec.ofNat 64 j) *
      (8 : BitVec 64)) = st.stk + BitVec.ofNat 64 (8 * (4 * rest.length + j))) ∧
    (bytes st.stk (bytes64 (linstFramesWordsP (fr :: rest).reverse) ++ st.tail) ⋆
      (LkTwoZoneExtInv rt st.H LkPersistMap.empty st.ext ⋆ st.cb.mem ⋆ F1)) m ∧
    (LkTwoZoneExtInv rt st.H LkPersistMap.empty st.ext ⋆ (st.cb.mem ⋆
      bytes st.stk (bytes64 (linstFramesWordsP (fr :: rest).reverse) ++ st.tail) ⋆ F1)) m ∧
    (LkTwoZoneExtInv rt st.H LkPersistMap.empty st.ext ⋆ (st.cb.mem ⋆
      bytes st.stk (bytes64 (linstFramesWordsP rest.reverse) ++ (bytes64 fr.words ++ st.tail)) ⋆
      F1)) m := by
  rcases hinv with ⟨_, _, _, hstkCraw, _, hbase, hcbWf, _, hflen, _, hcapPos, _, hstkCapLe,
    hstkCapLt, _, htotLen, _, _, hok⟩
  obtain ⟨_, hfrs, _, hhr1Ok⟩ := hok hoom0
  unfold LkLInstLoopMemP at hm; rw [hfrEq] at hflen htotLen hfrs hm
  simp only [List.length_cons] at hflen htotLen; rcases hfrs with ⟨hfrWf, hexp, _⟩
  obtain ⟨htopSub, htlPop⟩ := linst_pop_arith_p (fr := fr) hflen htotLen
  have hbsLen : (bytes64 (linstFramesWordsP rest.reverse) ++ (bytes64 fr.words ++ st.tail)).length =
      st.stkCap := by
    rw [List.length_append, bytes64_length_eq, linstFramesWordsP_length, List.length_reverse]; omega
  have hm_w : (LkTwoZoneExtInv rt st.H LkPersistMap.empty st.ext ⋆ (st.cb.mem ⋆
      bytes st.stk (bytes64 (linstFramesWordsP (fr :: rest).reverse) ++ st.tail) ⋆
        (region (craw + 408#64) (crawCap - 408) ⋆ F))) m := by fperm hm
  refine ⟨fun h => by have := congrArg BitVec.toNat h; change st.top.toNat = 0 at this; omega,
    by omega, hfrWf, hexp, hhr1Ok hhr1,
    fun p c hp m1 hm1 =>
      v2ExtFramed_dfs_full hFr0 (by omega) hbsLen hstkCraw hbase hcbWf p c hp m1 (by fperm hm1),
    fun j _ => by have h := bv64_word4_off_p st.stk (st.top - 1#64) j; rwa [htopSub] at h,
    by fperm hm, hm_w, by rw [← bytes64_linst_pop_p]; exact hm_w⟩

private theorem linst_ascent_bin_upd_pin_wp {Γ : Env} {M : Nat} {rt craw : BitVec 64}
    {H0 : LkHeapMap} {R : BitVec 64 → Nat} {ext0 : AllocMap} {crawCap : Nat}
    {e0 : LkExpr} {lps : List LkName} {lvs : List LkLevel} {F : Mem 64 → Prop}
    {Q : Post [i64]} {X : XPost} {st : LkLInstLoopStP craw} {fr : LkLInstFrameP}
    {rest : List LkLInstFrameP} {JaOut : Cont LInstAscTsP} {m : Mem 64}
    {selBody : Tup Cont [[i64]] → Expr Val Cont [i64]}
    (env : EnvPE Γ) (hFr0 : LkExtFramed ext0 F)
    (hinv : LkLInstLoopInvLe M H0 R ext0 crawCap e0 lps lvs st) (hfrEq : st.frames = fr :: rest)
    (hoom0 : st.oom = 0#32) (hhr1 : st.hasRes = 1#32)
    (hfrSt : lkExprInstLPFrameWorkP fr.orig fr.st = 1)
    (horigH : LiveExprIn st.H fr.origp fr.orig)
    (hm_w : (LkTwoZoneExtInv rt st.H LkPersistMap.empty st.ext ⋆ (st.cb.mem ⋆
      bytes st.stk (bytes64 (linstFramesWordsP (fr :: rest).reverse) ++ st.tail) ⋆
        (region (craw + 408#64) (crawCap - 408) ⋆ F))) m)
    (hsel : ∀ (Jo : Cont [i64]),
      (∀ (out : BitVec 64) (H1 : LkHeapMap) (m1 : Mem 64),
        LkHeapPin H0 H1 →
        LkHeapLeOn (HeapReach st.H (rcSupp (fun q => R q + lkRepSlotRc st.cb.slots q +
          linstStackRcP rest q))) st.H H1 →
        LkAlgHeapInvLe M H1 (if out = 0#64 then
            fun q => R q + lkRepSlotRc st.cb.slots q + linstStackRcP rest q
          else rcAdd1 (fun q => R q + lkRepSlotRc st.cb.slots q + linstStackRcP rest q) out) →
        (LkTwoZoneExtInv rt H1 LkPersistMap.empty st.ext ⋆ st.cb.mem ⋆
          bytes st.stk (bytes64 (linstFramesWordsP rest.reverse) ++ (bytes64 fr.words ++ st.tail)) ⋆
          (region (craw + 408#64) (crawCap - 408) ⋆ F)) m1 →
        (out ≠ 0#64 → ∃ rE, LiveExprIn H1 out rE ∧ v2ExprInstRel lps lvs fr.orig rE) →
        Jo (out, ()) m1) → wp Γ Q X (selBody (Jo, ())) m)
    (hJa : LInstAscContOkLe M rt H0 R ext0 crawCap e0 lps lvs
      (region (craw + 408#64) (crawCap - 408) ⋆ F) st JaOut) :
    wp Γ Q X (.group (sig := [[i32]]) (fun _ => .cons (fun p1 =>
      .group (sig := [[i64]])
        (fun _ => .cons (fun p2 => postUpdGroupExprP rt craw fr st p1.fst p2.fst JaOut) .nil)
        selBody) .nil) fun Jws => wasSharedExprP fr.origp Jws.fst) m := by
  refine linst_was_shared_join_p env horigH hm_w fun _ => ?_
  exact wp_join_state1 (t := i64) (α := BitVec 64 × LkHeapMap) Prod.fst
    (fun p m1 => LkHeapPin H0 p.2 ∧
      LkHeapLeOn (HeapReach st.H (rcSupp (fun q => R q + lkRepSlotRc st.cb.slots q +
        linstStackRcP rest q))) st.H p.2 ∧
      LkAlgHeapInvLe M p.2 (if p.1 = 0#64 then
          fun q => R q + lkRepSlotRc st.cb.slots q + linstStackRcP rest q
        else rcAdd1 (fun q => R q + lkRepSlotRc st.cb.slots q + linstStackRcP rest q) p.1) ∧
      (LkTwoZoneExtInv rt p.2 LkPersistMap.empty st.ext ⋆ st.cb.mem ⋆
        bytes st.stk (bytes64 (linstFramesWordsP rest.reverse) ++ (bytes64 fr.words ++ st.tail)) ⋆
        (region (craw + 408#64) (crawCap - 408) ⋆ F)) m1 ∧
      (p.1 ≠ 0#64 → ∃ rE, LiveExprIn p.2 p.1 rE ∧ v2ExprInstRel lps lvs fr.orig rE))
    (fun _ ⟨out, H1⟩ m1 ⟨hPin1, hle01, hSt1, hm1, hout⟩ =>
      linst_post_upd_pin_wp env hFr0 (fr := fr) (rest := rest) hinv hfrEq hoom0 hhr1 hfrSt
        hPin1 hle01 hSt1 hout hm1 hJa)
    fun Jo hJo => hsel Jo fun out H1 m1 hPin1 hle01 hSt1 hm1 hout =>
      hJo (out, H1) m1 ⟨hPin1, hle01, hSt1, hm1, hout⟩

/-! ## 2. Ascent Tail (`.letE`, `.mdata`, `.proj`) & Full Ascent (`linst_ascent_pin_wp`) -/

private theorem linst_ascent_tail_pin_wp {Γ : Env} {M : Nat}
    {rt pool e0p psp vsp craw sraw : BitVec 64} {H0 : LkHeapMap} {R : BitVec 64 → Nat}
    {ext0 : AllocMap} {crawCap : Nat} {e0 : LkExpr} {lps : List LkName} {lvs : List LkLevel}
    {F : Mem 64 → Prop} {Q : Post [i64]} {X : XPost} {B L Jc : Cont LInstLoopTsP}
    {Ja1 : Cont LInstAscTsP} {st : LkLInstLoopStP craw} {fr : LkLInstFrameP}
    {rest : List LkLInstFrameP} {m : Mem 64}
    (env : EnvPE Γ) (hFr0 : LkExtFramed ext0 F) (hPinBase : LkPinBase H0 R)
    (hinv : LkLInstLoopInvLe M H0 R ext0 crawCap e0 lps lvs st)
    (hfrEq : st.frames = fr :: rest) (hoom0 : st.oom = 0#32) (hhr1 : st.hasRes = 1#32)
    (htailC : match fr.orig with | .letE _ _ _ _ _ | .mdata _ _ | .proj _ _ _ => True | _ => False)
    (hm : LkLInstLoopMemP rt (region (craw + 408#64) (crawCap - 408) ⋆ F) st m)
    (hJa1 : LInstAscContOkLe M rt H0 R ext0 crawCap e0 lps lvs
      (region (craw + 408#64) (crawCap - 408) ⋆ F) st Ja1) :
    wp Γ Q X (linstAscentTailExprP rt pool e0p psp vsp craw sraw B L Jc Ja1
      fr.origp (BitVec.ofNat 64 fr.st) (lkExprTagP fr.orig) st.proj) m := by
  have hPin0 := hinv.1; have hSt0 := hinv.2.1
  obtain ⟨_, hfitL, hfrWf, hexp, ⟨rRes, hresReal, hresRel⟩, hFrPop, haddrJ, hm_stk, hm_w, hm_pop⟩ :=
    linst_ascent_prep_p hFr0 hinv hfrEq hoom0 hhr1 hm
  simp only [linstAscentTailExprP, linstAscentExprP, linstIterExprP, linstLoopRootP, kFD, kL0D,
    kLetD, kLoadD, kCallD, kJnzTD, kJnzED, kGrpB0D, kGrpED, lk_expr_instantiate_lparams_body,
    Blocks.get, LkLInstLoopStP.proj, ↓reduceDIte]
  refine wp_fwd_join fun Ja2 hJa2 => ?_
  rcases fr with ⟨orig, origp, fst, s2, s3⟩; rcases hfrWf with ⟨horig0, hstWf⟩
  have horigH := liveExprIn_mono hPin0.1 horig0
  dsimp only [LkLInstFrameP.expectChild] at hexp; cases he : orig with
  | letE nm ty val b nd =>
    have horig0L : LiveExprIn H0 origp (.letE nm ty val b nd) := he ▸ horig0
    rcases horig0L with ⟨_, _, valp0, bp0, hc0, _, _, hval0, hb0⟩
    rw [he] at hexp; dsimp only [v2LInstFrameStWf] at hstWf; rw [he] at hstWf
    dsimp only [lkExprTagP]
    fsimp [wpa]; refine jnz_p rfl (wp_fwd_join fun Ja3 hJa3 => ?_); fsimp [wpa]
    rcases hstWf with rfl | ⟨rfl, rt, hs2R, hs2Rel⟩ | ⟨rfl, ⟨rt, hs2R, hs2Rel⟩, ⟨rv, hs3R, hs3Rel⟩⟩
    · simp only [↓reduceIte] at hexp; rw [← hexp] at hresRel
      refine jnz_p rfl ?_; let fr2 : LkLInstFrameP := ⟨orig, origp, 1, st.res, s3⟩
      refine stk4_adv_store2_p (fr := ⟨orig, origp, 0, s2, s3⟩)
        (fr1 := ⟨orig, origp, 1, s2, s3⟩) (fr2 := fr2) 2 (by decide) rfl rfl hfitL hm_stk
        haddrJ fun m1 hm1 => wpCall env.hGet <| liveCtor_get_spec_le hSt0
        (lkTwoZoneCtor_mono hPin0.1.to_lkHeapMono hc0) (sep_pull2_p hm1) (by simp)
        (linst_adv_finish_pin_wp fr2 hinv hfrEq hoom0 hhr1 rfl rfl (by dsimp [fr2]; omega)
          (fun q => by simp [fr2, LkLInstFrameP.rc])
          (by dsimp only [v2LInstFrameStWf, fr2]; rw [he]; exact Or.inr (Or.inl ⟨rfl, rRes,
            hresReal, hresRel⟩))
          (by simp [fr2, LkLInstFrameP.expectChild, he]) hval0
          (by simp [fr2, he, lkExprInstLPFrameWorkP]; omega) hm1
          fun st' m' hmt hi' hm' hc hs => hJa3 _ m' (hJa2 _ m' (hJa1 st' m' hmt hi' hm' hc hs)))
    · simp only [Nat.one_ne_zero, ↓reduceIte] at hexp; rw [← hexp] at hresRel
      refine jnz_np (by decide) (wp_fwd_join fun Ja4 hJa4 => ?_); fsimp [wpa]; refine jnz_p rfl ?_
      let fr2 : LkLInstFrameP := ⟨orig, origp, 2, s2, st.res⟩
      refine stk4_adv_store2_p (fr := ⟨orig, origp, 1, s2, s3⟩)
        (fr1 := ⟨orig, origp, 2, s2, s3⟩) (fr2 := fr2) 3 (by decide) rfl rfl hfitL hm_stk
        haddrJ fun m1 hm1 => wpCall env.hGet <| liveCtor_get_spec_le hSt0
        (lkTwoZoneCtor_mono hPin0.1.to_lkHeapMono hc0) (sep_pull2_p hm1) (by simp)
        (linst_adv_finish_pin_wp fr2 hinv hfrEq hoom0 hhr1 rfl rfl (by dsimp [fr2]; omega)
          (fun q => by simp [fr2, LkLInstFrameP.rc])
          (by dsimp only [v2LInstFrameStWf, fr2]; rw [he]
              exact Or.inr (Or.inr ⟨rfl, ⟨rt, hs2R, hs2Rel⟩, ⟨rRes, hresReal, hresRel⟩⟩))
          (by simp only [fr2, LkLInstFrameP.expectChild, he, show (2 : Nat) ≠ 0 by decide,
            show (2 : Nat) ≠ 1 by decide, ↓reduceIte]) hb0
          (by simp [fr2, he, lkExprInstLPFrameWorkP]) hm1
          fun st' m' hmt hi' hm' hc hs =>
            hJa4 _ m' (hJa3 _ m' (hJa2 _ m' (hJa1 st' m' hmt hi' hm' hc hs))))
    · simp only [show (2 : Nat) ≠ 0 by decide, show (2 : Nat) ≠ 1 by decide, ↓reduceIte] at hexp
      rw [← hexp] at hresRel
      refine jnz_np (by decide) (wp_fwd_join fun Ja4 hJa4 => ?_); fsimp [wpa]
      refine jnz_np (by decide) ?_
      refine stk4_load_word_p 2 s2 (by decide) rfl hfitL hm_stk (haddrJ 2 (by decide)) ?_
      refine stk4_load_word_p 3 s3 (by decide) rfl hfitL hm_stk (haddrJ 3 (by decide)) ?_
      have hStLet : LkAlgHeapInvLe M st.H
          (rcAdd1 (rcAdd1 (rcAdd1 (fun q => R q + lkRepSlotRc st.cb.slots q + linstStackRcP rest q)
            s2) s3) st.res) := by
        have hEq : linstTotalRcP R st.cb st.frames st.oom st.hasRes st.res =
            rcAdd1 (rcAdd1 (rcAdd1 (fun q => R q + lkRepSlotRc st.cb.slots q + linstStackRcP rest q)
              s2) s3) st.res := by
          funext q; rw [hfrEq]
          simp only [linstTotalRcP, linstStackRcP, LkLInstFrameP.rc, hoom0, hhr1, and_self,
            ↓reduceIte, rcAdd1, rcUnit]
          by_cases h1 : q = s2 <;> by_cases h2 : q = s3 <;> by_cases h3 : q = st.res <;>
            simp [h1, h2, h3] <;> omega
        exact hEq ▸ hSt0
      refine linst_was_shared_join_p env horigH hm_w fun _ => wpCall env.hUpdLet <|
        lkAlgLe_expr_update_let hFrPop hPinBase hPin0 (fun q => by omega) hStLet (he ▸ horig0)
        hs2R hs3R hresReal hm_pop fun out H1 m1 hPin1 hle01 hSt1 hm1 hout =>
        linst_post_upd_pin_wp env hFr0 (fr := ⟨orig, origp, 2, s2, s3⟩) (rest := rest)
          hinv hfrEq hoom0 hhr1 (by rw [he]; rfl) hPin1 hle01 hSt1
          (fun ho => ⟨.letE nm rt rv rRes nd, hout ho,
            by rw [he]; exact ⟨rt, rv, rRes, hs2Rel, hs3Rel, hresRel, rfl⟩⟩)
          (by fperm hm1) fun st' m' hmt hi' hm' hc hs =>
            hJa4 _ m' (hJa3 _ m' (hJa2 _ m' (hJa1 st' m' hmt hi' hm' hc hs)))
  | mdata md e' =>
    rw [he] at hexp; dsimp only [v2LInstFrameStWf] at hstWf; rw [he] at hstWf
    subst hstWf; rw [← hexp] at hresRel
    have hSt1 : LkAlgHeapInvLe M st.H
        (rcAdd1 (fun q => R q + lkRepSlotRc st.cb.slots q + linstStackRcP rest q) st.res) := by
      have hEq : linstTotalRcP R st.cb st.frames st.oom st.hasRes st.res =
          rcAdd1 (fun q => R q + lkRepSlotRc st.cb.slots q + linstStackRcP rest q) st.res := by
        funext q; rw [hfrEq]
        simp only [linstTotalRcP, linstStackRcP, LkLInstFrameP.rc, hoom0, hhr1, and_self,
          ↓reduceIte, rcAdd1, rcUnit]; by_cases h : q = st.res <;> simp [h] <;> omega
      exact hEq ▸ hSt0
    have hMdDepth : lkMDataDepth rRes + 1 ≤ M := by
      rw [v2ExprInstRel_mdataDepth hresRel]
      have hmd := (hSt0.2.2.1 origp (.mdata md e') (he ▸ horigH)).1
      simpa [lkMDataDepth] using hmd
    dsimp only [lkExprTagP]; fsimp [wpa]
    refine jnz_np (by decide) (linst_ascent_bin_upd_pin_wp env hFr0
      (fr := ⟨orig, origp, 0, s2, s3⟩) (rest := rest) (JaOut := Ja2) hinv hfrEq hoom0 hhr1
      (by rw [he]; rfl) horigH hm_w (fun Jo hJo => by
        fsimp [wpa]; refine jnz_p rfl (wpCall env.hUpdMd <|
          lkAlgLe_expr_update_mdata hFrPop hPinBase hPin0 (fun q => by omega) hSt1 (he ▸ horig0)
            hresReal hMdDepth hm_pop fun out H1 m1 hPin1 hle01 hSt1' hm1 hout =>
            hJo out H1 m1 hPin1 hle01 hSt1' (by fperm hm1) fun ho =>
              ⟨.mdata md rRes, hout ho, by rw [he]; exact ⟨rRes, hresRel, rfl⟩⟩))
      fun st' m' hmt hi' hm' hcp' hsk' => hJa2 _ m' (hJa1 st' m' hmt hi' hm' hcp' hsk'))
  | proj sn idx e' =>
    rw [he] at hexp; dsimp only [v2LInstFrameStWf] at hstWf; rw [he] at hstWf
    subst hstWf; rw [← hexp] at hresRel
    have hSt1 : LkAlgHeapInvLe M st.H
        (rcAdd1 (fun q => R q + lkRepSlotRc st.cb.slots q + linstStackRcP rest q) st.res) := by
      have hEq : linstTotalRcP R st.cb st.frames st.oom st.hasRes st.res =
          rcAdd1 (fun q => R q + lkRepSlotRc st.cb.slots q + linstStackRcP rest q) st.res := by
        funext q; rw [hfrEq]
        simp only [linstTotalRcP, linstStackRcP, LkLInstFrameP.rc, hoom0, hhr1, and_self,
          ↓reduceIte, rcAdd1, rcUnit]; by_cases h : q = st.res <;> simp [h] <;> omega
      exact hEq ▸ hSt0
    dsimp only [lkExprTagP]; fsimp [wpa]
    refine jnz_np (by decide) (linst_ascent_bin_upd_pin_wp env hFr0
      (fr := ⟨orig, origp, 0, s2, s3⟩) (rest := rest) (JaOut := Ja2) hinv hfrEq hoom0 hhr1
      (by rw [he]; rfl) horigH hm_w (fun Jo hJo => by
        fsimp [wpa]; refine jnz_np (by decide) (wpCall env.hUpdProj <|
          lkAlgLe_expr_update_proj hFrPop hPinBase hPin0 (fun q => by omega) hSt1 (he ▸ horig0)
            hresReal hm_pop fun out H1 m1 hPin1 hle01 hSt1' hm1 hout =>
            hJo out H1 m1 hPin1 hle01 hSt1' (by fperm hm1) fun ho =>
              ⟨.proj sn idx rRes, hout ho, by rw [he]; exact ⟨rRes, hresRel, rfl⟩⟩))
      fun st' m' hmt hi' hm' hcp' hsk' => hJa2 _ m' (hJa1 st' m' hmt hi' hm' hcp' hsk'))
  | _ => rw [he] at htailC; exact False.elim htailC

private theorem linst_ascent_pin_wp {Γ : Env} {M : Nat}
    {rt pool e0p psp vsp craw sraw : BitVec 64} {H0 : LkHeapMap} {R : BitVec 64 → Nat}
    {ext0 : AllocMap} {crawCap : Nat} {e0 : LkExpr} {lps : List LkName} {lvs : List LkLevel}
    {F : Mem 64 → Prop} {Q : Post [i64]} {X : XPost} {B L Jc : Cont LInstLoopTsP}
    {st : LkLInstLoopStP craw} {m : Mem 64}
    (env : EnvPE Γ) (hFr0 : LkExtFramed ext0 F) (hPinBase : LkPinBase H0 R)
    (hinv : LkLInstLoopInvLe M H0 R ext0 crawCap e0 lps lvs st)
    (hoom0 : st.oom = 0#32) (hhr1 : st.hasRes = 1#32)
    (hm : LkLInstLoopMemP rt (region (craw + 408#64) (crawCap - 408) ⋆ F) st m)
    (hB : ∀ (bst : LkLInstLoopStP craw) m', LkLInstBrkInvLe M H0 R ext0 crawCap e0 lps lvs bst →
      LkLInstLoopMemP rt (region (craw + 408#64) (crawCap - 408) ⋆ F) bst m' → B bst.proj m')
    (hJc : LInstContOkLe M rt H0 R ext0 crawCap e0 lps lvs
      (region (craw + 408#64) (crawCap - 408) ⋆ F) st Jc) :
    wp Γ Q X (linstAscentExprP rt pool e0p psp vsp craw sraw B L Jc st.proj) m := by
  have hPin0 := hinv.1; have hSt0 := hinv.2.1
  simp only [linstAscentExprP, linstIterExprP, linstLoopRootP, kFD, kL0D, kLetD, kCallD, kJnzTD,
    kJnzED, kGrpB0D, kGrpED, lk_expr_instantiate_lparams_body, Blocks.get, LkLInstLoopStP.proj,
    ↓reduceDIte]
  apply FC.Head.head_wp_cmp_eq rfl rfl; cases hfrEq : st.frames with
  | nil =>
    have hflen := hinv.2.2.2.2.2.2.2.2.1; rw [hfrEq] at hflen
    obtain ⟨_, hfrs, _, hhr1Ok⟩ := hinv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hoom0
    rw [hfrEq] at hfrs; dsimp only [v2LInstFramesOk] at hfrs
    have htop0 : st.top = 0#64 := BitVec.eq_of_toNat_eq (by
      simp only [List.length_nil] at hflen; rw [show (0#64 : BitVec 64).toNat = 0 from rfl]; omega)
    exact jnz_t (beq_iff_eq.mpr htop0)
      (hB st m ⟨hinv, fun _ => ⟨hfrEq, hhr1, by rw [← hfrs]; exact hhr1Ok hhr1⟩⟩ hm)
  | cons fr rest =>
    obtain ⟨htopNe0, hfitL, hfrWf, hexp, ⟨rRes, hresReal, hresRel⟩, hFrPop, haddrJ, hm_stk, hm_w,
      hm_pop⟩ :=
      linst_ascent_prep_p hFr0 hinv hfrEq hoom0 hhr1 hm
    have horigH := liveExprIn_mono hPin0.1 hfrWf.1
    refine jnz_f (beq_false_of_ne htopNe0) ?_; fsimp [wpa]
    refine stk4_load_word_p 0 fr.origp (by decide) rfl hfitL hm_stk
      (by simpa using haddrJ 0 (by decide)) ?_
    refine stk4_load_word_p 1 (BitVec.ofNat 64 fr.st) (by decide) rfl hfitL hm_stk
      (haddrJ 1 (by decide)) ?_
    refine wpCall env.hTag <| liveExpr_objTag_spec_le hSt0 horigH hm_w (wp_fwd_join fun Ja hJa =>
      ?_)
    have hJa' : LInstAscContOkLe M rt H0 R ext0 crawCap e0 lps lvs
        (region (craw + 408#64) (crawCap - 408) ⋆ F) st Ja :=
      fun st' m' hmt hi' hm' hc hs => hJa _ m' (by
        dsimp only [wp, vals, Arg.val]; rw [← hc, ← hs]; exact hJc st' m' hmt hi' hm')
    have hbranch : (∃ fn arg, fr.orig = .app fn arg) ∨
        (∃ nm ty b bi, fr.orig = .lam nm ty b bi ∨ fr.orig = .forallE nm ty b bi) ∨
        (lkExprTagP fr.orig ≠ 5#32 ∧ lkExprTagP fr.orig ≠ 6#32 ∧ lkExprTagP fr.orig ≠ 7#32 ∧
          match fr.orig with
          | .letE _ _ _ _ _ | .mdata _ _ | .proj _ _ _ => True | _ => False) := by
      have hwf := hfrWf.2; unfold v2LInstFrameStWf at hwf; cases he : fr.orig with
      | app _ _ => exact Or.inl ⟨_, _, rfl⟩
      | lam _ _ _ _ => exact Or.inr (Or.inl ⟨_, _, _, _, Or.inl rfl⟩)
      | forallE _ _ _ _ => exact Or.inr (Or.inl ⟨_, _, _, _, Or.inr rfl⟩)
      | letE _ _ _ _ _ | mdata _ _ | proj _ _ _ =>
        exact Or.inr (Or.inr ⟨by dsimp [lkExprTagP]; decide, by dsimp [lkExprTagP]; decide,
          by dsimp [lkExprTagP]; decide, trivial⟩)
      | _ => rw [he] at hwf; exact False.elim hwf
    rcases hbranch with ⟨fn, arg, he⟩ | ⟨nm, ty, b, bi, hlf⟩ | ⟨hne5, hne6, hne7, htailC⟩
    · rcases fr with ⟨orig, origp, fst, s2, s3⟩; rcases hfrWf with ⟨horig0, hstWf⟩
      dsimp only [LkLInstFrameP.expectChild] at hexp he
      have horig0A : LiveExprIn H0 origp (.app fn arg) := he ▸ horig0
      rcases horig0A with ⟨_, argp0, hc0, _, harg0⟩
      rw [he] at hexp; dsimp only [v2LInstFrameStWf] at hstWf; rw [he] at hstWf
      rw [show lkExprTagP orig = 5#32 from by rw [he]; rfl]
      fsimp [wpa]; refine jnz_p rfl (wp_fwd_join fun Ja1 hJa1 => ?_); fsimp [wpa]
      rcases hstWf with rfl | ⟨rfl, rf, hs2R, hs2Rel⟩
      · simp only [↓reduceIte] at hexp; rw [← hexp] at hresRel
        refine jnz_p rfl ?_; let fr2 : LkLInstFrameP := ⟨orig, origp, 1, st.res, s3⟩
        refine stk4_adv_store2_p (fr := ⟨orig, origp, 0, s2, s3⟩)
          (fr1 := ⟨orig, origp, 1, s2, s3⟩) (fr2 := fr2) 2 (by decide) rfl rfl hfitL hm_stk
          haddrJ fun m1 hm1 => wpCall env.hGet <| liveCtor_get_spec_le hSt0
          (lkTwoZoneCtor_mono hPin0.1.to_lkHeapMono hc0) (sep_pull2_p hm1) (by simp)
          (linst_adv_finish_pin_wp fr2 hinv hfrEq hoom0 hhr1 rfl rfl (by dsimp [fr2]; omega)
            (fun q => by simp [fr2, LkLInstFrameP.rc])
            (by dsimp only [v2LInstFrameStWf, fr2]; rw [he]; exact Or.inr ⟨rfl, rRes, hresReal,
              hresRel⟩)
            (by simp [fr2, LkLInstFrameP.expectChild, he]) harg0
            (by simp [fr2, he, lkExprInstLPFrameWorkP]) hm1
            fun st' m' hmt hi' hm' hc hs => hJa1 _ m' (hJa' st' m' hmt hi' hm' hc hs))
      · simp only [Nat.one_ne_zero, ↓reduceIte] at hexp; rw [← hexp] at hresRel
        refine jnz_np (by decide) ?_
        refine stk4_load_word_p 2 s2 (by decide) rfl hfitL hm_stk (haddrJ 2 (by decide)) ?_
        have hStApp : LkAlgHeapInvLe M st.H (rcAdd1 (rcAdd1
            (fun q => R q + lkRepSlotRc st.cb.slots q + linstStackRcP rest q) s2) st.res) := by
          have hEq : linstTotalRcP R st.cb st.frames st.oom st.hasRes st.res =
              rcAdd1 (rcAdd1 (fun q => R q + lkRepSlotRc st.cb.slots q + linstStackRcP rest q)
                s2) st.res := by
            funext q; rw [hfrEq]
            simp only [linstTotalRcP, linstStackRcP, LkLInstFrameP.rc, hoom0, hhr1, and_self,
              ↓reduceIte, rcAdd1, rcUnit]
            by_cases h1 : q = s2 <;> by_cases h2 : q = st.res <;> simp [h1, h2] <;> omega
          exact hEq ▸ hSt0
        refine linst_was_shared_join_p env horigH hm_w fun _ => wpCall env.hUpdApp <|
          lkAlgLe_expr_update_app hFrPop hPinBase hPin0 (fun q => by omega) hStApp (he ▸ horig0)
          hs2R hresReal hm_pop fun out H1 m1 hPin1 hle01 hSt1 hm1 hout =>
          linst_post_upd_pin_wp env hFr0 (fr := ⟨orig, origp, 1, s2, s3⟩) (rest := rest)
            hinv hfrEq hoom0 hhr1 (by rw [he]; rfl) hPin1 hle01 hSt1
            (fun ho => ⟨.app rf rRes, hout ho, by rw [he]; exact ⟨rf, rRes, hs2Rel, hresRel, rfl⟩⟩)
            (by fperm hm1) fun st' m' hmt hi' hm' hc hs => hJa1 _ m' (hJa' st' m' hmt hi' hm' hc hs)
    · rcases fr with ⟨orig, origp, fst, s2, s3⟩; rcases hfrWf with ⟨horig0, hstWf⟩
      dsimp only [LkLInstFrameP.expectChild] at hexp hlf
      rcases hlf with he | he <;>
        (have horig0B := he ▸ horig0
         rcases horig0B with ⟨_, _, bp0, hc0, _, _, hb0⟩
         rw [he] at hexp; dsimp only [v2LInstFrameStWf] at hstWf; rw [he] at hstWf
         rw [show lkExprTagP orig = _ from by rw [he]]; dsimp only [lkExprTagP]
         fsimp [wpa]; refine jnz_np (by decide) (wp_fwd_join fun Ja1 hJa1 => ?_)
         refine wp_join_state0 (α := Unit) (fun _ ml => m = ml)
           (fun _ _ _ hmEq => by
             subst hmEq; refine wp_fwd_join fun Ja2 hJa2 => ?_; fsimp [wpa]
             rcases hstWf with rfl | ⟨rfl, rt, hs2R, hs2Rel⟩
             · simp only [↓reduceIte] at hexp; rw [← hexp] at hresRel
               refine jnz_p rfl ?_; let fr2 : LkLInstFrameP := ⟨orig, origp, 1, st.res, s3⟩
               refine stk4_adv_store2_p (fr := ⟨orig, origp, 0, s2, s3⟩)
                 (fr1 := ⟨orig, origp, 1, s2, s3⟩) (fr2 := fr2) 2 (by decide) rfl rfl hfitL
                 hm_stk haddrJ fun m1 hm1 => wpCall env.hGet <| liveCtor_get_spec_le hSt0
                 (lkTwoZoneCtor_mono hPin0.1.to_lkHeapMono hc0) (sep_pull2_p hm1) (by simp)
                 (linst_adv_finish_pin_wp fr2 hinv hfrEq hoom0 hhr1 rfl rfl (by dsimp [fr2]; omega)
                   (fun q => by simp [fr2, LkLInstFrameP.rc])
                   (by dsimp only [v2LInstFrameStWf, fr2]; rw [he]; exact Or.inr ⟨rfl, rRes,
                     hresReal, hresRel⟩)
                   (by simp only [fr2, LkLInstFrameP.expectChild, he, Nat.one_ne_zero, ↓reduceIte])
                   hb0 (by simp [fr2, he, lkExprInstLPFrameWorkP]) hm1
                   fun st' m' hmt hi' hm' hc hs =>
                     hJa2 _ m' (hJa1 _ m' (hJa' st' m' hmt hi' hm' hc hs)))
             · simp only [Nat.one_ne_zero, ↓reduceIte] at hexp; rw [← hexp] at hresRel
               refine jnz_np (by decide) ?_
               refine stk4_load_word_p 2 s2 (by decide) rfl hfitL hm_stk (haddrJ 2 (by decide)) ?_
               have hStBin : LkAlgHeapInvLe M st.H (rcAdd1 (rcAdd1
                   (fun q => R q + lkRepSlotRc st.cb.slots q + linstStackRcP rest q) s2)
                   st.res) := by
                 have hEq : linstTotalRcP R st.cb st.frames st.oom st.hasRes st.res =
                     rcAdd1 (rcAdd1 (fun q =>
                       R q + lkRepSlotRc st.cb.slots q + linstStackRcP rest q) s2) st.res := by
                   funext q; rw [hfrEq]
                   simp only [linstTotalRcP, linstStackRcP, LkLInstFrameP.rc, hoom0, hhr1, and_self,
                     ↓reduceIte, rcAdd1, rcUnit]
                   by_cases h1 : q = s2 <;> by_cases h2 : q = st.res <;> simp [h1, h2] <;> omega
                 exact hEq ▸ hSt0
               refine linst_ascent_bin_upd_pin_wp env hFr0 (fr := ⟨orig, origp, 1, s2, s3⟩)
                 (rest := rest) (JaOut := Ja2) hinv hfrEq hoom0 hhr1 (by rw [he]; rfl)
                 horigH hm_w (fun Jo hJo => by
                   fsimp [wpa]; first
                   | (refine jnz_p rfl (wpCall env.hUpdLam <|
                        lkAlgLe_expr_update_binder false hFrPop hPinBase hPin0 (fun q => by omega)
                          hStBin (he ▸ horig0) hs2R hresReal hm_pop
                          fun out H1 m1 hPin1 hle01 hSt1 hm1 hout =>
                          hJo out H1 m1 hPin1 hle01 hSt1 (by fperm hm1) fun ho =>
                            ⟨.lam nm rt rRes bi, hout ho,
                              by rw [he]; exact ⟨rt, rRes, hs2Rel, hresRel, rfl⟩⟩))
                   | (refine jnz_np (by decide) (wpCall env.hUpdFor <|
                        lkAlgLe_expr_update_binder true hFrPop hPinBase hPin0 (fun q => by omega)
                          hStBin (he ▸ horig0) hs2R hresReal hm_pop
                          fun out H1 m1 hPin1 hle01 hSt1 hm1 hout =>
                          hJo out H1 m1 hPin1 hle01 hSt1 (by fperm hm1) fun ho =>
                            ⟨.forallE nm rt rRes bi, hout ho,
                              by rw [he]; exact ⟨rt, rRes, hs2Rel, hresRel, rfl⟩⟩)))
                 fun st' m' hmt hi' hm' hc hs =>
                   hJa2 _ m' (hJa1 _ m' (hJa' st' m' hmt hi' hm' hc hs)))
           fun Jb0 hJb0 => by sym => fsteps; tactic => exact hJb0 () m rfl)
    · apply FC.Head.head_wp_cmp_eq rfl rfl
      refine jnz_f (beq_false_of_ne hne5) (wp_fwd_join fun Ja1 hJa1 =>
        wp_join_state0 (α := Unit) (fun _ _ => False) (fun _ _ _ hf => False.elim hf) fun _ _ => ?_)
      apply FC.Head.head_wp_cmp_eq rfl rfl; refine jnz_f (beq_false_of_ne hne6) ?_
      apply FC.Head.head_wp_cmp_eq rfl rfl; refine jnz_f (beq_false_of_ne hne7) ?_
      dsimp only [Prod.fst]
      exact linst_ascent_tail_pin_wp (pool := pool) (e0p := e0p) (psp := psp) (vsp := vsp)
        (sraw := sraw) (B := B) (L := L) (Jc := Jc) (Ja1 := Ja1) (fr := fr) (rest := rest)
        env hFr0 hPinBase hinv hfrEq hoom0 hhr1 htailC hm
        fun st' m' hmt hi' hm' hc hs => hJa1 _ m' (hJa' st' m' hmt hi' hm' hc hs)

/-! ## 3. Main Real Compiled C0 WP Theorem: `lk_expr_instantiate_lparams_pin_le_wp` -/

public section

/-- **Real compiled C0 WP for `lk_expr_instantiate_lparams.body`** on exact-RC `LkTwoZoneExtInv` +
`LkHeapPin` (`0` `LkBaseWorld`, `0` mocks, `0` `Env.override`), discharging BOTH the `0`-param fast
path AND the full polymorphic DAG-memoized 4-word DFS path! -/
theorem lk_expr_instantiate_lparams_pin_le_wp (Γ : Env)
    (hMalloc : Γ.Has "c0_mheap_malloc" c0MheapMallocSpec)
    (hRealloc : Γ.Has "c0_mheap_realloc" c0MheapReallocSpec)
    (hFree : Γ.Has "c0_mheap_free" c0MheapFreeSpec)
    (hTag : Γ.Has "lk_obj_tag" lkObjTagSpec)
    (hInc : Γ.Has "lk_inc" lkIncSpec)
    (hDec : Γ.Has "lk_dec" lkDecExtCoreSpec)
    (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec)
    (hHasLP : Γ.Has "lk_expr_has_level_param" lkExprHasLevelParamSpec)
    (hMkSort : Γ.Has "lk_expr_mk_sort" lkExprMkSortExtSpec)
    (hMkConst : Γ.Has "lk_expr_mk_const" lkExprMkConstExtSpec)
    (hLvlInst : Γ.Has "lk_level_instantiate" lkLevelInstantiatePinLeSpec)
    (hLvlListInst : Γ.Has "lk_level_list_instantiate" lkLevelListInstantiatePinLeSpec)
    (hUnsh : Γ.Has "lk_is_likely_unshared" lkIsLikelyUnsharedSpec)
    (hRepInit : Γ.Has "lk_rep_cache_init" lkRepCacheInitSpec)
    (hRepLk : Γ.Has "lk_rep_cache_lookup" lkRepCacheLookupSpec)
    (hRepIns : Γ.Has "lk_rep_cache_insert" lkRepCacheInsertRcSpec)
    (hRepDes : Γ.Has "lk_rep_cache_destroy" lkRepCacheDestroyExtSpec)
    (hUpdApp : Γ.Has "lk_expr_update_app" lkExprUpdateAppExtSpec)
    (hUpdLam : Γ.Has "lk_expr_update_lam" (lkExprUpdateBinderExtSpec 6 29#32))
    (hUpdFor : Γ.Has "lk_expr_update_forall" (lkExprUpdateBinderExtSpec 7 31#32))
    (hUpdLet : Γ.Has "lk_expr_update_let" lkExprUpdateLetExtSpec)
    (hUpdMd : Γ.Has "lk_expr_update_mdata" lkExprUpdateMDataExtSpec)
    (hUpdProj : Γ.Has "lk_expr_update_proj" lkExprUpdateProjExtSpec) :
    ∀ xs m Q X, lkExprInstantiateLParamsPinLeSpec xs m Q X →
      Func.wp Γ lk_expr_instantiate_lparams.body xs m Q X := by
  have env : EnvPE Γ := ⟨hRealloc, hFree, hTag, hInc, hDec, hGet, hHasLP, hMkSort, hMkConst,
    hLvlInst, hLvlListInst, hUnsh, hRepLk, hRepIns, hRepDes, hUpdApp, hUpdLam, hUpdFor, hUpdLet,
    hUpdMd, hUpdProj⟩
  have envL : LkLInstPinLeEnv Γ := ⟨hRealloc, hFree, hTag, hInc, hDec, hGet, hHasLP, hMkSort,
    hMkConst, hLvlInst, hLvlListInst, hUnsh, hRepLk, hRepIns, hRepDes, hUpdApp, hUpdLam, hUpdFor,
    hUpdLet, hUpdMd, hUpdProj⟩
  dsimp [lk_expr_instantiate_lparams]
  rintro ⟨rt, pool, e0p, psp, vsp, ⟨⟩⟩ m0 Q X
    ⟨M, H0, R0, ext0, F, e0, lps, lvs, hFr0, hSt0', he0, hps0, hvs0, hlvDb,
      he0Nb, hlpsNb, hlvNb, hm0, hQ0'⟩
  obtain ⟨R, hR0Le, hPinBase, hSt0, _⟩ := lkPinBase_of_algLe hSt0'
  have hQ0 : ∀ r H' m', LkHeapPin H0 H' →
      LkAlgHeapInvLe M H' (if r = 0#64 then R else rcAdd1 R r) →
      (LkTwoZoneExtInv rt H' LkPersistMap.empty ext0 ⋆ F) m' →
      (r ≠ 0#64 → ∃ rE, LiveExprIn H' r rE ∧ v2ExprInstRel lps lvs e0 rE) → Q (r, ()) m' :=
    fun r H' m' hP hS hm' hr =>
      hQ0' r H' m' hP (lkAlgLe_weaken_R (fun q => by
        by_cases h : r = 0#64 <;> simp [h, rcAdd1, hR0Le q]) hS) hm' hr
  unfold Func.wp lk_expr_instantiate_lparams_body
  refine wp_join_state0 (α := Unit)
    (fun _ m' => m' = m0 ∧ (e0.structHasLevelParam = false ∨ lps = [] ∨ lvs = []))
    (fun _ _ _ ⟨hm', hsc⟩ => by
      subst hm'
      have heNe : e0p ≠ 0#64 := (liveExpr_ptr_props he0).1
      exact wpCall hInc <| lkAlgLe_inc hSt0 (liveExprIn_liveObjAtH he0) hm0 fun m1 hle1 hSt1 hm1 =>
        hQ0 e0p (H0.incAtN e0p 1) m1 (lkHeapPin_incAtN e0p (lkHeapPin_refl H0))
          (by rw [ite_eq_right heNe]; exact hSt1) hm1 fun _ =>
          ⟨e0, liveExprIn_mono hle1 he0, v2ExprInstRel_self e0 hsc⟩)
    fun Jsc hJsc => ?_
  fsimp [wpa]; by_cases hpsNil : lps = []
  · have hand : (psp &&& 1#64) ≠ 0#64 := by subst hpsNil; rcases hps0 with rfl; decide
    exact jnz_ne_t hand (hJsc () m0 ⟨rfl, Or.inr (Or.inl hpsNil)⟩)
  · have handP : (psp &&& 1#64) = 0#64 := by
      cases lps with
      | nil => exact absurd rfl hpsNil
      | cons _ _ =>
        rcases hps0 with ⟨_, _, hc, _, _⟩
        exact (isTaggedScalar_false_iff_and1_eq psp).mp hc.2.1
    refine jnz_ne_f handP ?_
    by_cases hvsNil : lvs = []
    · have hand : (vsp &&& 1#64) ≠ 0#64 := by subst hvsNil; rcases hvs0 with rfl; decide
      exact jnz_ne_t hand (hJsc () m0 ⟨rfl, Or.inr (Or.inr hvsNil)⟩)
    · have handV : (vsp &&& 1#64) = 0#64 := by
        cases lvs with
        | nil => exact absurd rfl hvsNil
        | cons _ _ =>
          rcases hvs0 with ⟨_, _, hc, _, _⟩
          exact (isTaggedScalar_false_iff_and1_eq vsp).mp hc.2.1
      refine jnz_ne_f handV ?_
      refine wpCall hHasLP <| lkAlgLe_expr_has_level_param hSt0 he0
        (liveExprIn_bVarRangeBounded he0) hm0 ?_; fsimp [wpa]
      cases hlp : e0.structHasLevelParam
      · exact jnz_p rfl (hJsc () m0 ⟨rfl, Or.inl hlp⟩)
      · refine jnz_np (by decide) (wpCall hMalloc <| lkTwoZoneExt_malloc_buf hm0
          fun craw m1 hresC => ?_)
        rcases hresC with ⟨rfl, hm1⟩ |
          ⟨crawCap, hcraw0, _, hcrawLe, _, _, _, hcrawFit, hcrawNone, _, hm1⟩
        · fsimp [wpa]
          exact jnz_p rfl (hQ0 0#64 H0 m1 (lkHeapPin_refl H0) (by rw [ite_eq_left rfl]; exact hSt0)
            hm1 fun h => absurd rfl h)
        · fsimp [wpa]; refine jnz_np hcraw0 ?_
          have hcrawLe' : 408 ≤ crawCap := by simpa using hcrawLe
          have hcrawLt : crawCap < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.le_add_left _ _) hcrawFit
          rw [region_split_at (p := craw) (a := 408) (b := crawCap) hcrawLe' (by omega)] at hm1
          let F1 := region (craw + 408#64) (crawCap - 408) ⋆ F
          apply wpCall hRepInit; dsimp only [vals, Arg.val]
          refine v2RepCacheBuf_le_init (Rel := v2ExprInstRel lps lvs)
            (ext := ext0.insert craw crawCap) (H := H0)
            (F := LkTwoZoneExtInv rt H0 LkPersistMap.empty (ext0.insert craw crawCap) ⋆ F1)
            hcraw0 (by dsimp only [F1]; fperm hm1)
            fun cb0 hcb0Es hcb0Rc hcb0Keys hcb0Wf m2 hm2 => ?_
          fsimp [wpa]
          apply wpCall hMalloc; dsimp only [vals, Arg.val]
          refine lkTwoZoneExt_malloc_buf (H := H0)
            (ext := ext0.insert craw crawCap) (F := cb0.mem ⋆ F1) (by fperm hm2)
            fun sraw m3 hresS => ?_
          rcases hresS with ⟨rfl, hm3⟩ |
            ⟨stkCap, hsraw0, _, hstkLe, _, _, _, hstkFit, hstkNone1, _, hm3⟩
          · fsimp [wpa]
            have hFrC : LkExtFramed (if cb0.es = craw then ext0.insert craw crawCap
                else (ext0.insert craw crawCap).erase cb0.es) (region craw 408 ⋆ F1) := by
              rw [ite_eq_left hcb0Es]
              exact fun p c hp m' hm' =>
                lkExtFramed_dfs_craw_only hFr0 p c hp m' (by dsimp only [F1] at hm'; fperm hm')
            refine jnz_p rfl ?_
            apply wpCall hRepDes; dsimp only [vals, Arg.val]
            refine v2RepCacheBuf_le_destroy hFrC hPinBase
              (lkHeapPin_refl H0) (fun _ => Nat.le_refl _)
              (by simpa [hcb0Rc] using hSt0) hcb0Wf (by fperm hm3)
              fun H4 m4 hPin4 _ hSt4 hm4 => ?_
            rw [ite_eq_left hcb0Es] at hm4
            apply wpCall hFree; dsimp only [vals, Arg.val]
            refine lkTwoZoneExt_free_buf hcraw0 (by omega)
              (AllocMap.insert_self ext0 craw crawCap)
              (by rw [allocMap_er_ins_d hcrawNone]; exact hFr0)
              (region_craw_rejoin_p hcrawLe' hcrawLt (by fperm hm4)) fun m5 hm5 => ?_
            rw [allocMap_er_ins_d hcrawNone] at hm5
            exact hQ0 0#64 H4 m5 hPin4 (by rw [ite_eq_left rfl]; exact hSt4) hm5
              fun h => absurd rfl h
          · fsimp [wpa]; refine jnz_np hsraw0 ?_
            have hsrawCraw : sraw ≠ craw := fun h => by
              subst h; unfold AllocMap.insert at hstkNone1; simp at hstkNone1
            have hsrawNone0 : ext0 sraw = none := by
              unfold AllocMap.insert at hstkNone1; rwa [ite_eq_right hsrawCraw] at hstkNone1
            have hstkLt : stkCap < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.le_add_left _ _) hstkFit
            obtain ⟨bs0, hbs0Len, hm3u⟩ := region_sep_unpack (by fperm hm3 :
              (region sraw stkCap ⋆ (LkTwoZoneExtInv rt H0 LkPersistMap.empty _ ⋆ cb0.mem ⋆ F1)) m3)
            let st0 : LkLInstLoopStP craw :=
              ⟨32#64, sraw, 0#64, e0p, 0#32, 0#64, 0#32, H0,
                AllocMap.insert (AllocMap.insert ext0 craw crawCap) sraw stkCap,
                cb0, stkCap, [], bs0, e0⟩
            refine wp_while_record_break (brkTs := LInstLoopTsP) (lpTs := LInstLoopTsP)
              (β := LkLInstLoopStP craw) (α := LkLInstLoopStP craw)
              LkLInstLoopStP.proj (LkLInstBrkInvLe M H0 R ext0 crawCap e0 lps lvs)
              (LkLInstLoopMemP rt F1) LkLInstLoopStP.proj LkLInstLoopStP.meas
              (LkLInstLoopInvLe M H0 R ext0 crawCap e0 lps lvs) (LkLInstLoopMemP rt F1) emp
              (fun B bst ml hbrk hml => lk_linst_after_loop_pin_le_wp (pool := pool) (e0p := e0p)
                (psp := psp) (vsp := vsp) (sraw := sraw) (B := B) envL hFr0 hPinBase hcraw0
                hcrawNone hcrawLe' hcrawLt hQ0 hbrk (by rwa [sep_emp] at hml))
              (fun B L stL ml hB ih hinvL hml => by
                rw [sep_emp] at hml; dsimp only [Blocks.get, LkLInstLoopStP.proj]
                apply FC.Head.head_wp_cmp_eq rfl rfl
                rcases hinvL.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 with hoom0 | hoom1
                · refine jnz_t (beq_iff_eq.mpr hoom0) (wp_join_state (ts := LInstLoopTsP)
                    (α := LkLInstLoopStP craw) LkLInstLoopStP.proj
                    (fun st' m' => st'.meas < stL.meas ∧
                      LkLInstLoopInvLe M H0 R ext0 crawCap e0 lps lvs st' ∧
                      LkLInstLoopMemP rt F1 st' m')
                    (fun _ st' m' ⟨hmt, hi', hm'⟩ => ih st' m' hmt hi' (by rw [sep_emp]; exact hm'))
                    fun Jc hJc => ?_)
                  apply FC.Head.head_wp_cmp_eq rfl rfl
                  rcases (hinvL.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hoom0).1 with hhr0 | hhr1
                  · exact jnz_t (beq_iff_eq.mpr hhr0) (lk_linst_descent_pin_le_wp (pool := pool)
                      (e0p := e0p) (psp := psp) (vsp := vsp) (sraw := sraw) (B := B) (L := L)
                      (Jc := Jc) envL hFr0 hPinBase hlvDb he0Nb hlpsNb hlvNb
                      hps0 hvs0 hinvL
                      hoom0 hhr0 hml (fun st' m' hmt hi' hm' => ih st' m' hmt hi'
                        (by rw [sep_emp]; exact hm')) fun st' m' hmt hi' hm' =>
                        hJc st' m' ⟨hmt, hi', hm'⟩)
                  · exact jnz_f (by dsimp only [Arg.val, Prod.fst, Prod.snd]; rw [hhr1]; decide)
                      (linst_ascent_pin_wp (pool := pool) (e0p := e0p) (psp := psp) (vsp := vsp)
                        (sraw := sraw) (B := B) (L := L) (Jc := Jc) env hFr0 hPinBase
                        hinvL hoom0 hhr1 hml
                        (fun bst m' hbk hmb => hB bst m' hbk (by rw [sep_emp]; exact hmb))
                        fun st' m' hmt hi' hm' => hJc st' m' ⟨hmt, hi', hm'⟩)
                · exact jnz_f (by dsimp only [Arg.val, Prod.fst, Prod.snd]; rw [hoom1]; decide)
                    (hB stL ml ⟨hinvL, fun h => absurd (hoom1.symm.trans h) (by decide)⟩
                      (by rw [sep_emp]; exact hml)))
              fun _ _ _ hL => hL st0 m3
                ⟨lkHeapPin_refl H0,
                 by
                   have hEq : linstTotalRcP R cb0 [] 0#32 0#32 0#64 = R := by
                     funext q; simp [linstTotalRcP, linstStackRcP, hcb0Rc q]
                   exact hEq.symm ▸ hSt0,
                 hsraw0, hsrawCraw, hsrawNone0, by simp [cacheBaseExtD, st0, hcb0Es],
                 v2RepCacheWfOn_mono_ext (LkHeapLe.refl H0) (fun h => absurd hcb0Es h) hcb0Wf,
                 fun ent he hk => absurd (hcb0Keys ent he) hk,
                 rfl, by dsimp only [st0]; decide, by dsimp only [st0]; decide,
                 by dsimp only [st0]; decide,
                 by change 1024 ≤ stkCap at hstkLe; dsimp [st0]; omega,
                 hstkLt, hstkFit, by simp [st0, hbs0Len], Or.inl rfl, (fun _ h => by cases h),
                 fun _ => ⟨Or.inl rfl, rfl, fun _ => he0, (fun h => by cases h)⟩⟩
                (by rw [sep_emp]; unfold LkLInstLoopMemP; dsimp only [st0, List.reverse_nil,
                  linstFramesWordsP, List.flatMap_nil, bytes64, List.nil_append]; fperm hm3u)

end

/-! ## 4. `#assert_std3` Axiom Hygiene Guards (100% Direct Public Coverage) -/

#assert_std3 lk_expr_instantiate_lparams_pin_le_wp

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2Tc4Part2PolyExpr
