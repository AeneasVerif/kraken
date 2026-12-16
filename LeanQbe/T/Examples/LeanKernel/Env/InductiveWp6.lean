/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.MainLinkGen
public import LeanQbe.T.Examples.LeanKernel.Env.InductiveWp4
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.Std.Loop
import LeanQbe.T.Logic.FrameCalc.Std.Join
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Native.Std3Guard
import Kraken.Separation

/-!
# Wave 4e `c0++1` `add_inductive_fn` Core Pipeline FrameCalc WPs (`Env/InductiveWp6.lean`)
Architecture-isolated (`0` ISA / `Accel/` imports, `XPost := False`, `<= std3`, `0` `maxHeartbeats`)
FrameCalc V2.10 `Func.wp` proofs for the 6 remaining large `add_inductive_fn` methods (`run`,
`declare_recursors`, `check_constructors`, `check_recursors`, `mk_rec_rules`, `mk_rec_infos`).
-/
set_option autoImplicit false
set_option framecalc.check true
namespace LeanQbe.T.Examples.LeanKernel.Env.InductiveWp6
open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Index64 LeanQbe.T.Rep LeanQbe.T.Native
  LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Spec.Slab
  LeanQbe.T.Std.Alloc.Growable.Src.MultiHeap LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj LeanQbe.T.Examples.LeanKernel.Runtime.Spec
  LeanQbe.T.Examples.LeanKernel.Core.Name LeanQbe.T.Examples.LeanKernel.Core.Level
  LeanQbe.T.Examples.LeanKernel.Core.Expr LeanQbe.T.Examples.LeanKernel.Core.Spec
  LeanQbe.T.Examples.LeanKernel.Core.Cert LeanQbe.T.Examples.LeanKernel.Env.Decl
  LeanQbe.T.Examples.LeanKernel.Env.Environment LeanQbe.T.Examples.LeanKernel.Env.C0pp1Prelude
  LeanQbe.T.Examples.LeanKernel.Env.Spec LeanQbe.T.Examples.LeanKernel.Env.Inductive
  LeanQbe.T.Examples.LeanKernel.Env.InductiveProofs LeanQbe.T.Examples.LeanKernel.Env.InductiveWp
  LeanQbe.T.Examples.LeanKernel.Env.InductiveWp2 LeanQbe.T.Examples.LeanKernel.Env.InductiveWp3
  LeanQbe.T.Examples.LeanKernel.Env.InductiveWp4 LeanQbe.T.Examples.LeanKernel.TypeChecker.LocalCtx
open scoped LeanQbe.T.FC
-- Architecture & Accel isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 / Accel imports!
#eval show Lean.CoreM Unit from do
  let bad := (← Lean.getEnv).allImportedModuleNames.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" || s.startsWith "Kraken.AArch64" ||
      s.startsWith "LeanQbe.T.Arm64" || s.startsWith "LeanQbe.T.Examples.LeanKernel.Accel"
  if !bad.isEmpty then throwError "Env.InductiveWp6 leaked forbidden imports: {bad.toList}"
public section

/-! ## 1. Compositional Exit-Free CPS, Memory, & `c0++1` Combinators -/
/-- Environment refinement (`Γ₁ ≤ Γ₂`): every call valid in `Γ₁` is valid in `Γ₂`. -/
@[expose] def EnvSub (Γ₁ Γ₂ : Env) : Prop :=
  ∀ f as bs xs m Q X, Γ₁ f as bs xs m Q X → Γ₂ f as bs xs m Q X
/-- Automatically monotonic, exit-free (`XPost := False`) CPS call combinator against `Γc`. -/
@[expose] def cCall (Γc : Env) (f : Sym) (as bs : List Ty) (xs : Tup Val as) (k : Post bs)
    (m : Mem 64) : Prop :=
  ∃ Q' : Post bs, Γc f as bs xs m Q' (fun _ _ _ _ => False) ∧ ∀ r m', Q' r m' → k r m'
@[expose] def mRd64 (a : BitVec 64) (k : BitVec 64 → Mem 64 → Prop) (m : Mem 64) : Prop :=
  ∃ (v : BitVec 64) (R : Mem 64 → Prop), (cell64 a v ⋆ R) m ∧ k v m
@[expose] def mRd32 (a : BitVec 64) (k : BitVec 32 → Mem 64 → Prop) (m : Mem 64) : Prop :=
  ∃ (v : BitVec 32) (R : Mem 64 → Prop), (cell (t := i32) a v ⋆ R) m ∧ k v m
@[expose] def mWr64 (a v : BitVec 64) (k : Mem 64 → Prop) (m : Mem 64) : Prop :=
  ∃ (old : BitVec 64) (R : Mem 64 → Prop), (cell64 a old ⋆ R) m ∧ ∀ m', (cell64 a v ⋆ R) m' → k m'
abbrev t1 : List Ty := [i64]
abbrev t2 : List Ty := [i64, i64]
abbrev t3 : List Ty := [i64, i64, i64]
abbrev t4 : List Ty := [i64, i64, i64, i64]
abbrev t5 : List Ty := [i64, i64, i64, i64, i64]
abbrev t6 : List Ty := [i64, i64, i64, i64, i64, i64]
abbrev tExpV : List Ty := [.bool, i32]
abbrev tExpE : List Ty := [.bool, i64, i32]
abbrev tExpB : List Ty := [.bool, .bool, i32]
abbrev tExpOU : List Ty := [.bool, .bool, i64, i32]
abbrev cCall1 (G : Env) (f : Sym) (as : List Ty) (b : Ty) (xs : Tup Val as)
    (k : Val b → Mem 64 → Prop) : Mem 64 → Prop := cCall G f as [b] xs (fun r => k r.1)
abbrev cCall0 (G : Env) (f : Sym) (as : List Ty) (xs : Tup Val as)
    (k : Mem 64 → Prop) : Mem 64 → Prop := cCall G f as [] xs (fun _ => k)
abbrev cInc (G : Env) (o : BitVec 64) := cCall0 G "lk_inc" t1 (o, ())
abbrev cDec (G : Env) (rt o : BitVec 64) (k : Mem 64 → Prop) :=
  cCall G "lk_dec" t2 [i32] (rt, o, ()) (fun _ => k)
abbrev cVecDel (G : Env) (rt v : BitVec 64) := cCall0 G "lk_ind_objvec_delete" t2 (rt, v, ())
abbrev cFree (G : Env) (rt p : BitVec 64) := cCall0 G "c0_mheap_free" t2 (rt, p, ())
abbrev cEraseVec (G : Env) (rt pool env names : BitVec 64) :=
  cCall0 G "lk_env_erase_vec" t4 (rt, pool, env, names, ())
abbrev cGet (G : Env) (e : BitVec 64) (i : BitVec 32) :=
  cCall1 G "lk_ctor_get" [i64, i32] i64 (e, i, ())
abbrev cTag (G : Env) (e : BitVec 64) := cCall1 G "lk_obj_tag" t1 i32 (e, ())
abbrev cBox (G : Env) (x : BitVec 64) := cCall1 G "lk_box" t1 i64 (x, ())
abbrev cListHead (G : Env) (cs : BitVec 64) := cCall1 G "lk_list_head" t1 i64 (cs, ())
abbrev cListTail (G : Env) (cs : BitVec 64) := cCall1 G "lk_list_tail" t1 i64 (cs, ())
abbrev cIndName (G : Env) (it : BitVec 64) := cCall1 G "lk_indtype_name" t1 i64 (it, ())
abbrev cIndCtors (G : Env) (it : BitVec 64) := cCall1 G "lk_indtype_ctors" t1 i64 (it, ())
abbrev cCtorName (G : Env) (c : BitVec 64) := cCall1 G "lk_ctor_decl_name" t1 i64 (c, ())
abbrev cCtorType (G : Env) (c : BitVec 64) := cCall1 G "lk_ctor_decl_type" t1 i64 (c, ())
abbrev mVecSzD (v : BitVec 64) (k : BitVec 64 → BitVec 64 → Mem 64 → Prop) : Mem 64 → Prop :=
  mRd64 (v + 8#64) fun sz => mRd64 v fun d => k sz d
abbrev mVecSzDOff (a o1 o2 : BitVec 64) (k : BitVec 64 → BitVec 64 → Mem 64 → Prop) :
    Mem 64 → Prop := mRd64 (a + o2) fun sz => mRd64 (a + o1) fun d => k sz d
abbrev mArrAt (a off i : BitVec 64) (k : BitVec 64 → Mem 64 → Prop) : Mem 64 → Prop :=
  mRd64 (a + off) fun d => mRd64 (d + i * 8#64) k
abbrev mIndAt (self i : BitVec 64) := mArrAt self 168#64 i
abbrev mParamAt (self i : BitVec 64) := mArrAt self 192#64 i
abbrev mRecAt (self i off : BitVec 64) (k : BitVec 64 → Mem 64 → Prop) : Mem 64 → Prop :=
  mRd64 (self + 152#64) fun r => mRd64 (r + i * 64#64 + off) k
abbrev mRecWr (self i off v : BitVec 64) (k : Mem 64 → Prop) : Mem 64 → Prop :=
  mRd64 (self + 152#64) fun r => mWr64 (r + i * 64#64 + off) v k
@[expose] def cDecs (G : Env) (rt : BitVec 64) : List (BitVec 64) → (Mem 64 → Prop) → Mem 64 → Prop
  | [], k, m => k m
  | x :: xs, k, m => cDec G rt x (cDecs G rt xs k) m
@[expose] def cTryV (G : Env) (f : Sym) (as : List Ty) (xs : Tup Val as)
    (onErr : BitVec 32 → Mem 64 → Prop) (onOk : Mem 64 → Prop) : Mem 64 → Prop :=
  cCall G f as tExpV xs fun (ok, err, ()) m1 => if ok = false then onErr err m1 else onOk m1
@[expose] def cTryE (G : Env) (f : Sym) (as : List Ty) (xs : Tup Val as)
    (onErr : BitVec 32 → Mem 64 → Prop) (onOk : BitVec 64 → Mem 64 → Prop) : Mem 64 → Prop :=
  cCall G f as tExpE xs fun (ok, v, err, ()) m1 => if ok = false then onErr err m1 else onOk v m1
@[expose] def cTryB (G : Env) (f : Sym) (as : List Ty) (xs : Tup Val as)
    (onErr : BitVec 32 → Mem 64 → Prop) (onOk : Bool → Mem 64 → Prop) : Mem 64 → Prop :=
  cCall G f as tExpB xs fun (ok, v, err, ()) m1 => if ok = false then onErr err m1 else onOk v m1
@[expose] def cTryOU (G : Env) (f : Sym) (as : List Ty) (xs : Tup Val as)
    (onErr : BitVec 32 → Mem 64 → Prop) (onOk : Bool → BitVec 64 → Mem 64 → Prop) : Mem 64 → Prop :=
  cCall G f as tExpOU xs fun (ok, hv, v, err, ()) m1 =>
    if ok = false then onErr err m1 else onOk hv v m1
@[expose] def cWrapRc (G : Env) (f : Sym) (as : List Ty) (xs : Tup Val as)
    (onErr : BitVec 32 → Mem 64 → Prop) (onOk : Mem 64 → Prop) : Mem 64 → Prop :=
  cCall1 G f as i32 xs fun rc m1 => if rc ≠ 0#32 then onErr rc m1 else onOk m1
@[expose] def cPushV (G : Env) (f : Sym) (as : List Ty) (xs : Tup Val as)
    (onErr : BitVec 32 → Mem 64 → Prop) (onOk : Mem 64 → Prop) : Mem 64 → Prop :=
  cCall1 G f as i32 xs fun rc m1 => if rc = 0#32 then onErr 1#32 m1 else onOk m1
@[expose] def cStructChk (G : Env) (rt e : BitVec 64)
    (onErr : BitVec 32 → Mem 64 → Prop) (onOk : Mem 64 → Prop) : Mem 64 → Prop :=
  cCall1 G "lk_expr_check_structural" t2 i32 (rt, e, ()) fun r m1 =>
    if r = 0#32 then onOk m1 else onErr (lkIndMapStructRc r) m1
@[expose] def cAdopt (G : Env) (f : Sym) (as : List Ty) (xs : Tup Val as)
    (onErr : BitVec 32 → Mem 64 → Prop) (onOk : BitVec 64 → Mem 64 → Prop) : Mem 64 → Prop :=
  cCall1 G f as i64 xs fun raw m1 => if raw = 0#64 then onErr 1#32 m1 else onOk raw m1
@[expose] def cMkBind (G : Env) (mkFn : Sym) (rt lctx n fvs body : BitVec 64)
    (onErr : BitVec 32 → Mem 64 → Prop) (onOk : BitVec 64 → Mem 64 → Prop) : Mem 64 → Prop :=
  cCall1 G "lk_lctx_validate_fvars" t3 i32 (lctx, n, fvs, ()) fun v m1 =>
    if v = 0#32 then onErr 2#32 m1
    else cCall1 G mkFn [i64, i64, i64, i64, i64, i32] i64 (rt, lctx, n, fvs, body, 0#32, ())
      (fun raw m2 => if raw = 0#64 then onErr 1#32 m2 else onOk raw m2) m1
@[expose] def mLctxEnter (G : Env) (lctx : BitVec 64)
    (k : BitVec 64 → BitVec 64 → Mem 64 → Prop) : Mem 64 → Prop :=
  mRd64 lctx fun sh => mRd64 (lctx + 8#64) fun sn => cInc G sh (k sh sn)
@[expose] def mLctxExit (G : Env) (rt lctx sh sn : BitVec 64) (k : Mem 64 → Prop) : Mem 64 → Prop :=
  mRd64 lctx fun cur => mWr64 lctx sh (mWr64 (lctx + 8#64) sn (cDec G rt cur k))
abbrev cNewVec (G : Env) (rt : BitVec 64) := cAdopt G "lk_ind_objvec_new" t1 (rt, ())
abbrev cPushOwn (G : Env) (r v x : BitVec 64) :=
  cPushV G "lk_ind_objvec_push_owned" t3 (r, v, x, ())
abbrev cPushBor (G : Env) (r v x : BitVec 64) :=
  cPushV G "lk_ind_objvec_push_borrowed" t3 (r, v, x, ())
abbrev cAppN (G : Env) (rt fn n a : BitVec 64) := cAdopt G "lk_ind_mk_app_n" t4 (rt, fn, n, a, ())
abbrev cAppB (G : Env) (rt fn n a : BitVec 64) :=
  cAdopt G "lk_ind_mk_app_borrowed" t4 (rt, fn, n, a, ())
abbrev cMkApp (G : Env) (rt f a : BitVec 64) := cAdopt G "lk_expr_mk_app" t3 (rt, f, a, ())
abbrev cMkConst (G : Env) (rt n l : BitVec 64) := cAdopt G "lk_expr_mk_const" t3 (rt, n, l, ())
abbrev cInst1 (G : Env) (rt b a : BitVec 64) := cAdopt G "lk_expr_instantiate1" t3 (rt, b, a, ())
abbrev cMkLocFor (G : Env) (s t : BitVec 64) := cAdopt G "lk_ind_mk_local_decl_for" t2 (s, t, ())
abbrev cMkLoc (G : Env) (s n t : BitVec 64) :=
  cAdopt G "lk_ind_mk_local_decl" [i64, i64, i64, i32] (s, n, t, 0#32, ())
abbrev cMkRecNm (G : Env) (rt nm : BitVec 64) := cAdopt G "lk_mk_rec_name" t2 (rt, nm, ())
abbrev cMkPi (G : Env) (rt self : BitVec 64) := cMkBind G "lk_lctx_mk_pi" rt (self + 48#64)
abbrev cMkLam (G : Env) (rt self : BitVec 64) := cMkBind G "lk_lctx_mk_lambda" rt (self + 48#64)
abbrev cWhnf (G : Env) (r s e : BitVec 64) :=
  cTryE G "lean__add_inductive_fn__whnf" t3 (r, s, e, ())
abbrev cInfer (G : Env) (r s e : BitVec 64) :=
  cTryE G "lean__add_inductive_fn__infer_type" t3 (r, s, e, ())
abbrev cDefEq (G : Env) (r s a b : BitVec 64) :=
  cTryB G "lean__add_inductive_fn__is_def_eq" t4 (r, s, a, b, ())
abbrev cGetIdxs (G : Env) (r s e v : BitVec 64) :=
  cTryE G "lean__add_inductive_fn__get_I_indices" t4 (r, s, e, v, ())
abbrev cAppVecN (G : Env) (r f v : BitVec 64) (e : BitVec 32 → Mem 64 → Prop)
    (k : BitVec 64 → Mem 64 → Prop) := mVecSzD v fun sz d => cAppN G r f sz d e k
abbrev cAppVecB (G : Env) (r f v : BitVec 64) (e : BitVec 32 → Mem 64 → Prop)
    (k : BitVec 64 → Mem 64 → Prop) := mVecSzD v fun sz d => cAppB G r f sz d e k
abbrev cPiVec (G : Env) (r s v b : BitVec 64) (e : BitVec 32 → Mem 64 → Prop)
    (k : BitVec 64 → Mem 64 → Prop) := mVecSzD v fun sz d => cMkPi G r s sz d b e k
abbrev cLamVec (G : Env) (r s v b : BitVec 64) (e : BitVec 32 → Mem 64 → Prop)
    (k : BitVec 64 → Mem 64 → Prop) := mVecSzD v fun sz d => cMkLam G r s sz d b e k
theorem cCall_mono {Γc : Env} {f : Sym} {as bs : List Ty} {xs : Tup Val as} {k1 k2 : Post bs}
    {m : Mem 64} (h : cCall Γc f as bs xs k1 m) (himp : ∀ r m', k1 r m' → k2 r m') :
    cCall Γc f as bs xs k2 m := by
  rcases h with ⟨Q0, hΓ, hQ⟩; exact ⟨Q0, hΓ, fun r m' h0 => himp r m' (hQ r m' h0)⟩
theorem cCall_intro {Γc : Env} {f : Sym} {as bs : List Ty} {xs : Tup Val as} {k : Post bs}
    {m : Mem 64} (h : Γc f as bs xs m k (fun _ _ _ _ => False)) : cCall Γc f as bs xs k m :=
  ⟨k, h, fun _ _ h0 => h0⟩
theorem wp_cCall {Γ Γc : Env} (hsub : EnvSub Γc Γ) {as bs rs : List Ty} {hint : InlineHint}
    {f : Sym} {args : Tup (Arg Val) as} {k : Tup Val bs → Expr Val Cont rs} {m : Mem 64}
    {Q : Post rs} {X : XPost} {Q' : Post bs} (hpre : cCall Γc f as bs (vals args) Q' m)
    (hcont : ∀ r m', Q' r m' → wp Γ Q X (k r) m') : wp Γ Q X (.call f (hint := hint) args k) m := by
  rcases hpre with ⟨Q0, hΓc, hQ0⟩
  exact ⟨Q0, fun _ _ _ _ => False, hsub f as bs (vals args) m Q0 _ hΓc,
    fun r m' h => hcont r m' (hQ0 r m' h), fun _ _ _ _ h => h.elim⟩
end
section
variable {Γ Γc : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
private abbrev eAdd (a b : Arg Val i64) (k : Tup Val t1 → Expr Val Cont rs) : Expr Val Cont rs :=
  .let_ { sig := t2, code := .add i64, args := (a, b, ()) } k
private abbrev eMul (a b : Arg Val i64) (k : Tup Val t1 → Expr Val Cont rs) : Expr Val Cont rs :=
  .let_ { sig := t2, code := .mul i64, args := (a, b, ()) } k
private abbrev eCmp {w : Nat} (op : CmpOp) (a b : Arg Val (.bits w))
    (e1 e2 : Expr Val Cont rs) : Expr Val Cont rs :=
  .let_ { sig := [.bits w, .bits w], code := .cmp op (.bits w) .bool rfl, args := (a, b, ()) }
    fun p => .jnz (.var p.1) e1 e2
private abbrev eAdopt (J : Cont tExpE) (v : Arg Val i64) : Expr Val Cont rs :=
  eCmp .eq v (.imm 0#64) (.jump J (.imm false, .imm 0#64, .imm 1#32, ()))
    (.jump J (.imm true, v, .imm 0#32, ()))
private theorem wp_jnz_t {c : Arg Val .bool} {e1 e2 : Expr Val Cont rs} (hc : c.val = true)
    (h : wp Γ Q X e1 m) : wp Γ Q X (.jnz c e1 e2) m := ⟨fun _ => h, fun hf => by simp [hc] at hf⟩
private theorem wp_jnz_f {c : Arg Val .bool} {e1 e2 : Expr Val Cont rs} (hc : c.val = false)
    (h : wp Γ Q X e2 m) : wp Γ Q X (.jnz c e1 e2) m := ⟨fun ht => by simp [hc] at ht, fun _ => h⟩
private theorem wp_hv_push {hv : Bool} {P1 P2 : Prop} (h : if hv = true then P1 else P2)
    {e1 e2 : Expr Val Cont rs} (h1 : P1 → wp Γ Q X e1 m) (h2 : P2 → wp Γ Q X e2 m) :
    wp Γ Q X (.jnz (.var hv) e1 e2) m := by
  cases hv; · exact wp_jnz_f rfl (h2 (by simpa using h))
  exact wp_jnz_t rfl (h1 (by simpa using h))
private theorem wp_exp_dtor_t (hsub : EnvSub Γc Γ) {hint : InlineHint} {c : Arg Val .bool}
    {rt v : BitVec 64} {P : Mem 64 → Prop} {bodies : Tup Cont [[]] → Blocks Val Cont rs [[]]}
    (hc : c.val = true) (hpre : cDec Γc rt v P m)
    (h : ∀ (J : Cont []) m', P m' → wp Γ Q X (Blocks.get (bodies (J, ())) .here ()) m') :
    wp Γ Q X (.group (sig := [[]]) bodies fun Js => .jnz c
      (.call (as := t2) (bs := [i32]) "lk_dec" (hint := hint) (.var rt, .var v, ())
        fun _ => .jump Js.1 ()) (.jump Js.1 ())) m :=
  wp_join_group (fun _ m' => P m') (fun J _ m' hp => h J m' hp)
    (fun _ hJ => wp_jnz_t hc (wp_cCall hsub hpre fun _ m' hp => hJ () m' hp))
private theorem wp_move_assign (hsub : EnvSub Γc Γ) {hint : InlineHint}
    {rt : BitVec 64} {oldX newX : Arg Val i64} {P : Mem 64 → Prop}
    {bodies : Tup Cont [t2] → Blocks Val Cont rs [t2]} {eElse : Tup Cont [t2] → Expr Val Cont rs}
    (hpre : cDec Γc rt oldX.val P m)
    (hk : ∀ (J : Cont t2) m', P m' →
      wp Γ Q X (Blocks.get (bodies (J, ())) .here (newX.val, 1#64, ())) m') :
    wp Γ Q X (.group (sig := [t2]) bodies fun Js => .jnz (.imm true)
      (.call (as := t2) (bs := [i32]) "lk_dec" (hint := hint) (.var rt, oldX, ()) fun _ =>
        .jump Js.1 (newX, .imm 1#64, ())) (eElse Js)) m :=
  wp_join_group (fun xs m' => xs = (newX.val, 1#64, ()) ∧ P m')
    (fun J _ m' ⟨hx, hp⟩ => hx ▸ hk J m' hp)
    (fun _ hJ => wp_jnz_t rfl (wp_cCall hsub hpre fun _ m' hp => hJ _ m' ⟨rfl, hp⟩))
private theorem wp_jnz_move {ts : List Ty} {c1 c2 : Arg Val .bool}
    {bodies : Tup Cont [ts] → Blocks Val Cont rs [ts]} {a b : Tup (Arg Val) ts}
    {eErr : Expr Val Cont rs} (hc1 : c1.val = true) (hc2 : c2.val = true)
    (h : ∀ J : Cont ts, wp Γ Q X (Blocks.get (bodies (J, ())) .here (vals a)) m) :
    wp Γ Q X (.jnz c1 (.group (sig := [ts]) bodies fun Js =>
      .jnz c2 (.jump Js.1 a) (.jump Js.1 b)) eErr) m :=
  wp_jnz_t hc1 (wp_join_group (fun xs m' => xs = vals a ∧ m' = m)
    (fun J _ _ ⟨hx, hm⟩ => hx ▸ hm ▸ h J) (fun _ hJ => wp_jnz_t hc2 (hJ (vals a) m ⟨rfl, rfl⟩)))
private theorem wp_jnz_err {c1 c2 : Arg Val .bool} {eOk : Expr Val Cont rs}
    {bodies : Tup Cont [[]] → Blocks Val Cont rs [[]]} {eDtor : Tup Cont [[]] → Expr Val Cont rs}
    (hc1 : c1.val = false) (hc2 : c2.val = false)
    (h : ∀ J : Cont [], wp Γ Q X (Blocks.get (bodies (J, ())) .here ()) m) :
    wp Γ Q X (.jnz c1 eOk (.group (sig := [[]]) bodies fun Js =>
      .jnz c2 (eDtor Js) (.jump Js.1 ()))) m :=
  wp_jnz_f hc1 (wp_join_group (fun _ m' => m' = m) (fun J _ _ hm => hm ▸ h J)
    (fun _ hJ => wp_jnz_f hc2 (hJ () m rfl)))
private theorem wp_add64 {a b : Arg Val i64} {k : Tup Val t1 → Expr Val Cont rs}
    (hk : wp Γ Q X (k (a.val + b.val, ())) m) : wp Γ Q X (eAdd a b k) m := by
  rw [wp_let_add_eq]; exact hk
private theorem wp_mul64 {a b : Arg Val i64} {k : Tup Val t1 → Expr Val Cont rs}
    (hk : wp Γ Q X (k (a.val * b.val, ())) m) : wp Γ Q X (eMul a b k) m := by
  rw [wp_let_mul_eq]; exact hk
private theorem wp_mRd64 {a : Arg Val i64} {k : BitVec 64 → Expr Val Cont rs}
    {P : BitVec 64 → Mem 64 → Prop} (h : mRd64 a.val P m) (hk : ∀ v, P v m → wp Γ Q X (k v) m) :
    wp Γ Q X (.load i64 a k) m := by rcases h with ⟨v, _, hm, hp⟩; exact wp_load_cell64 hm (hk v hp)
private theorem wp_mRd64_off {a : Arg Val i64} {off : BitVec 64} {k : BitVec 64 → Expr Val Cont rs}
    {P : BitVec 64 → Mem 64 → Prop} (h : mRd64 (a.val + off) P m)
    (hk : ∀ v, P v m → wp Γ Q X (k v) m) :
    wp Γ Q X (eAdd a (.imm off) fun p => .load i64 (.var p.1) k) m := wp_add64 (wp_mRd64 h hk)
private theorem wp_mRd64_idx {base idx : Arg Val i64} {k : BitVec 64 → Expr Val Cont rs}
    {P : BitVec 64 → Mem 64 → Prop} (h : mRd64 (base.val + idx.val * 8#64) P m)
    (hk : ∀ v, P v m → wp Γ Q X (k v) m) :
    wp Γ Q X (eMul idx (.imm 8#64) fun p1 => eAdd base (.var p1.1) fun p2 =>
      .load i64 (.var p2.1) k) m := wp_mul64 (wp_add64 (wp_mRd64 h hk))
private theorem wp_mWr64 {a v : Arg Val i64} {k : Expr Val Cont rs} {P : Mem 64 → Prop}
    (h : mWr64 a.val v.val P m) (hk : ∀ m', P m' → wp Γ Q X k m') : wp Γ Q X (.store v a k) m := by
  rcases h with ⟨_, _, hm, hn⟩; exact wp_store_cell64 hm fun m' hm' => hk m' (hn m' hm')
private theorem wp_mWr64_off {a v : Arg Val i64} {off : BitVec 64} {k : Expr Val Cont rs}
    {P : Mem 64 → Prop} (h : mWr64 (a.val + off) v.val P m) (hk : ∀ m', P m' → wp Γ Q X k m') :
    wp Γ Q X (eAdd a (.imm off) fun p => .store v (.var p.1) k) m := wp_add64 (wp_mWr64 h hk)
private theorem wp_mRd32_off {a : Arg Val i64} {off : BitVec 64} {k : BitVec 32 → Expr Val Cont rs}
    {P : BitVec 32 → Mem 64 → Prop} (h : mRd32 (a.val + off) P m)
    (hk : ∀ v, P v m → wp Γ Q X (k v) m) :
    wp Γ Q X (eAdd a (.imm off) fun p => .load i32 (.var p.1) k) m := by
  rcases h with ⟨v, _, hm, hp⟩; rw [wp_let_add_eq]; exact wp_load_cell (by decide) hm (hk v hp)
private theorem wp_mVecSzD {v : Arg Val i64} {k : BitVec 64 → BitVec 64 → Expr Val Cont rs}
    {P : BitVec 64 → BitVec 64 → Mem 64 → Prop} (h : mVecSzD v.val P m)
    (hk : ∀ sz d, P sz d m → wp Γ Q X (k sz d) m) :
    wp Γ Q X (eAdd v (.imm 8#64) fun p => .load i64 (.var p.1) fun sz => .load i64 v fun d =>
      k sz d) m := wp_mRd64_off h fun sz h => wp_mRd64 h fun d h => hk sz d h
private theorem wp_mVecSzD_off {a : Arg Val i64} {o1 o2 : BitVec 64}
    {k : BitVec 64 → BitVec 64 → Expr Val Cont rs} {P : BitVec 64 → BitVec 64 → Mem 64 → Prop}
    (h : mVecSzDOff a.val o1 o2 P m) (hk : ∀ sz d, P sz d m → wp Γ Q X (k sz d) m) :
    wp Γ Q X (eAdd a (.imm o2) fun p1 => .load i64 (.var p1.1) fun sz =>
      eAdd a (.imm o1) fun p2 => .load i64 (.var p2.1) fun d => k sz d) m :=
  wp_mRd64_off h fun sz h => wp_mRd64_off h fun d h => hk sz d h
private theorem wp_mArrAt {a idx : Arg Val i64} {off : BitVec 64}
    {k : BitVec 64 → Expr Val Cont rs} {P : BitVec 64 → Mem 64 → Prop}
    (h : mArrAt a.val off idx.val P m) (hk : ∀ v, P v m → wp Γ Q X (k v) m) :
    wp Γ Q X (eAdd a (.imm off) fun p0 => .load i64 (.var p0.1) fun d =>
      eMul idx (.imm 8#64) fun p1 => eAdd (.var d) (.var p1.1) fun p2 =>
        .load i64 (.var p2.1) k) m := wp_mRd64_off h fun _ h => wp_mRd64_idx h hk
private theorem wp_mRecRd_off {a idx : Arg Val i64} {off : BitVec 64}
    {k : BitVec 64 → Expr Val Cont rs} {P : BitVec 64 → Mem 64 → Prop}
    (h : mRecAt a.val idx.val off P m) (hk : ∀ v, P v m → wp Γ Q X (k v) m) :
    wp Γ Q X (eAdd a (.imm 152#64) fun p0 => .load i64 (.var p0.1) fun ri =>
      eMul idx (.imm 64#64) fun p1 => eAdd (.var ri) (.var p1.1) fun p2 =>
        eAdd (.var p2.1) (.imm off) fun p3 => .load i64 (.var p3.1) k) m :=
  wp_mRd64_off h fun _ h => wp_mul64 <| wp_add64 <| wp_mRd64_off h hk
private theorem wp_while1 {Inv : Nat → BitVec 64 → Mem 64 → Prop} {init : Arg Val i64}
    {bodies : Tup Cont [t1] → Blocks Val Cont rs [t1]}
    (h0 : ∃ n, Inv n init.val m) (hzero : ∀ x ml, Inv 0 x ml → False)
    (hstep : ∀ (J : Cont t1) n x ml, Inv (n + 1) x ml → (∀ x' m', Inv n x' m' → J (x', ()) m') →
      wp Γ Q X (Blocks.get (bodies (J, ())) .here (x, ())) ml) :
    wp Γ Q X (.group (sig := [t1]) bodies fun Js => .jump Js.1 (init, ())) m := by
  rcases h0 with ⟨n0, hn0⟩
  refine wp_while_record_mem (ts := t1) (α := Nat × BitVec 64) (fun s => (s.2, ())) (fun s => s.1)
    (fun s ml => Inv s.1 s.2 ml) (fun _ hL => hL (n0, init.val) m hn0) fun J ⟨n, x⟩ ml hInv ih => ?_
  cases n
  · exact (hzero x ml hInv).elim
  · exact hstep J _ x ml hInv fun x' m' h' => ih (_, x') m' (Nat.lt_succ_self _) h'
private theorem wp_while2 {Inv : Nat → BitVec 64 → BitVec 64 → Mem 64 → Prop}
    {i1 i2 : Arg Val i64} {bodies : Tup Cont [t2] → Blocks Val Cont rs [t2]}
    (h0 : ∃ n, Inv n i1.val i2.val m) (hzero : ∀ x y ml, Inv 0 x y ml → False)
    (hstep : ∀ (J : Cont t2) n x y ml, Inv (n + 1) x y ml →
      (∀ x' y' m', Inv n x' y' m' → J (x', y', ()) m') →
      wp Γ Q X (Blocks.get (bodies (J, ())) .here (x, y, ())) ml) :
    wp Γ Q X (.group (sig := [t2]) bodies fun Js => .jump Js.1 (i1, i2, ())) m := by
  rcases h0 with ⟨n0, hn0⟩
  refine wp_while_record_mem (ts := t2) (α := Nat × BitVec 64 × BitVec 64)
    (fun s => (s.2.1, s.2.2, ())) (fun s => s.1) (fun s ml => Inv s.1 s.2.1 s.2.2 ml)
    (fun _ hL => hL (n0, i1.val, i2.val) m hn0) fun J ⟨n, x, y⟩ ml hInv ih => ?_
  cases n
  · exact (hzero x y ml hInv).elim
  · exact hstep J _ x y ml hInv fun x' y' m' h' => ih (_, x', y') m' (Nat.lt_succ_self _) h'
private theorem wp_cmp_bits {op : CmpOp} {w : Nat} {a b : Arg Val (.bits w)}
    {e1 e2 : Expr Val Cont rs} (h1 : CmpOp.evalBits op a.val b.val = true → wp Γ Q X e1 m)
    (h2 : CmpOp.evalBits op a.val b.val = false → wp Γ Q X e2 m) :
    wp Γ Q X (eCmp op a b e1 e2) m := by
  rw [wp_let_cmp_eq]; cases hc : CmpOp.evalBits op a.val b.val
  · exact wp_jnz_f (by simpa [liftCmp] using hc) (h2 hc)
  · exact wp_jnz_t (by simpa [liftCmp] using hc) (h1 hc)
private theorem wp_cmp_ne32 {a b : BitVec 32} {e1 e2 : Expr Val Cont rs}
    (h1 : a ≠ b → wp Γ Q X e1 m) (h2 : a = b → wp Γ Q X e2 m) :
    wp Γ Q X (eCmp .ne (.var a) (.imm b) e1 e2) m :=
  wp_cmp_bits (fun h => h1 (by dsimp [CmpOp.evalBits] at h; exact of_decide_eq_true h))
    (fun h => h2 (by
      dsimp [CmpOp.evalBits] at h; exact Classical.not_not.mp (of_decide_eq_false h)))
private theorem wp_cmp_ult64 {a b : BitVec 64} {e1 e2 : Expr Val Cont rs}
    (h1 : a.ult b = true → wp Γ Q X e1 m) (h2 : a.ult b = false → wp Γ Q X e2 m) :
    wp Γ Q X (eCmp .ult (.var a) (.var b) e1 e2) m :=
  wp_cmp_bits (fun h => h1 (by simpa [CmpOp.evalBits] using h))
    (fun h => h2 (by simpa [CmpOp.evalBits] using h))
private theorem wp_cmp_ugt64_imm {a b : BitVec 64} {e1 e2 : Expr Val Cont rs}
    (h1 : b.ult a = true → wp Γ Q X e1 m) (h2 : b.ult a = false → wp Γ Q X e2 m) :
    wp Γ Q X (eCmp .ugt (.var a) (.imm b) e1 e2) m :=
  wp_cmp_bits (fun h => h1 (by simpa [CmpOp.evalBits] using h))
    (fun h => h2 (by simpa [CmpOp.evalBits] using h))
private theorem wp_cmp_eq32 {a b : BitVec 32} {e1 e2 : Expr Val Cont rs}
    (h1 : a = b → wp Γ Q X e1 m) (h2 : a ≠ b → wp Γ Q X e2 m) :
    wp Γ Q X (eCmp .eq (.var a) (.imm b) e1 e2) m :=
  wp_cmp_bits (fun h => h1 (by dsimp [CmpOp.evalBits] at h; exact of_decide_eq_true h))
    (fun h => h2 (by dsimp [CmpOp.evalBits] at h; exact of_decide_eq_false h))
private theorem wp_cmp_eq64 {a b : BitVec 64} {e1 e2 : Expr Val Cont rs}
    (h1 : a = b → wp Γ Q X e1 m) (h2 : a ≠ b → wp Γ Q X e2 m) :
    wp Γ Q X (eCmp .eq (.var a) (.imm b) e1 e2) m :=
  wp_cmp_bits (fun h => h1 (by dsimp [CmpOp.evalBits] at h; exact of_decide_eq_true h))
    (fun h => h2 (by dsimp [CmpOp.evalBits] at h; exact of_decide_eq_false h))
private theorem wp_ternary_u32 {a b errA : BitVec 32}
    {bodies : Tup Cont [[i32]] → Blocks Val Cont rs [[i32]]}
    (hk : ∀ J : Cont [i32],
      wp Γ Q X (Blocks.get (bodies (J, ())) .here (if a = b then errA else a, ())) m) :
    wp Γ Q X (.group (sig := [[i32]]) bodies fun Js =>
      eCmp .eq (.var a) (.imm b) (.jump Js.1 (.imm errA, ())) (.jump Js.1 (.var a, ()))) m :=
  wp_join_group (fun xs m' => xs = (if a = b then errA else a, ()) ∧ m' = m)
    (fun J _ _ ⟨hx, hm⟩ => hx ▸ hm ▸ hk J) (fun _ hJ =>
      wp_cmp_eq32 (fun h => hJ _ m ⟨by simp [h], rfl⟩) (fun h => hJ _ m ⟨by simp [h], rfl⟩))
private theorem wp_is_cons {cs : BitVec 64}
    {bodies : Tup Cont [[.bool]] → Blocks Val Cont rs [[.bool]]}
    (hT : ∀ J : Cont [.bool], cs ≠ 0#64 → (cs &&& 1#64) = 0#64 →
      wp Γ Q X (Blocks.get (bodies (J, ())) .here (true, ())) m)
    (hF : ∀ J : Cont [.bool], (cs = 0#64 ∨ (cs &&& 1#64) ≠ 0#64) →
      wp Γ Q X (Blocks.get (bodies (J, ())) .here (false, ())) m) :
    wp Γ Q X (.group (sig := [[.bool]]) bodies fun Js =>
      eCmp .ne (.var cs) (.imm 0#64)
        (.let_ { sig := t2, code := .and i64, args := (.var cs, .imm 1#64, ()) } fun p1 =>
          eCmp .eq (.var p1.1) (.imm 0#64)
            (.jump Js.1 (.imm true, ())) (.jump Js.1 (.imm false, ())))
        (.jump Js.1 (.imm false, ()))) m := by
  refine wp_join_group (fun (b, ()) m' => m' = m ∧ ((b = true ∧ cs ≠ 0#64 ∧ (cs &&& 1#64) = 0#64) ∨
      (b = false ∧ (cs = 0#64 ∨ (cs &&& 1#64) ≠ 0#64)))) ?_ (fun _ hJ => by
    by_cases h0 : cs = 0#64
    · subst h0; sym => fsteps; ftactic => exact ⟨rfl, Or.inr ⟨rfl, Or.inl rfl⟩⟩
    · by_cases ha : (cs &&& 1#64) = 0#64
      · sym => fsteps; ftactic => exact ⟨rfl, Or.inl ⟨rfl, h0, ha⟩⟩
      · sym => fsteps; ftactic => exact ⟨rfl, Or.inr ⟨rfl, Or.inr ha⟩⟩)
  rintro J ⟨_, ⟨⟩⟩ _ ⟨rfl, ⟨rfl, h1, h2⟩ | ⟨rfl, h1⟩⟩
  · exact hT J h1 h2
  · exact hF J h1
private theorem wp_wrap_rc (hsub : EnvSub Γc Γ) {as : List Ty} {hint : InlineHint} {f : Sym}
    {args : Tup (Arg Val) as} {bodies : Tup Cont [tExpV] → Blocks Val Cont rs [tExpV]}
    {onErr : BitVec 32 → Mem 64 → Prop} {onOk : Mem 64 → Prop}
    (hpre : cWrapRc Γc f as (vals args) onErr onOk m)
    (hErr : ∀ (J : Cont tExpV) rc m', rc ≠ 0#32 → onErr rc m' →
      wp Γ Q X (Blocks.get (bodies (J, ())) .here (false, rc, ())) m')
    (hOk : ∀ (J : Cont tExpV) m', onOk m' →
      wp Γ Q X (Blocks.get (bodies (J, ())) .here (true, 0#32, ())) m') :
    wp Γ Q X (.call (as := as) (bs := [i32]) f (hint := hint) args fun r =>
      .group (sig := [tExpV]) bodies fun Js => eCmp .ne (.var r.1) (.imm 0#32)
        (.jump Js.1 (.imm false, .var r.1, ())) (.jump Js.1 (.imm true, .imm 0#32, ()))) m := by
  refine wp_cCall hsub hpre ?_; rintro ⟨rc, ⟨⟩⟩ m' h1
  refine wp_join_group (fun (ok, e, ()) m2 => m2 = m' ∧
      ((ok = false ∧ e = rc ∧ rc ≠ 0#32 ∧ onErr rc m') ∨ (ok = true ∧ e = 0#32 ∧ onOk m'))) ?_ ?_
  · rintro J ⟨_, _, ⟨⟩⟩ _ ⟨hm2, ⟨rfl, heq, hne, he⟩ | ⟨rfl, rfl, ho⟩⟩
    · exact hm2 ▸ heq ▸ hErr J rc m' hne he
    · exact hm2 ▸ hOk J m' ho
  · exact fun _ hJ => wp_cmp_ne32
      (fun hne => hJ (false, rc, ()) m' ⟨rfl, Or.inl ⟨rfl, rfl, by simpa using hne,
        by simpa [show rc ≠ 0#32 by simpa using hne] using h1⟩⟩)
      (fun h0 => hJ (true, 0#32, ()) m' ⟨rfl, Or.inr ⟨rfl, rfl,
        by simpa [show rc = 0#32 by simpa using h0] using h1⟩⟩)
private theorem wp_try_push (hsub : EnvSub Γc Γ) {as : List Ty} {hint : InlineHint} {f : Sym}
    {args : Tup (Arg Val) as} {bodies : Tup Cont [tExpV] → Blocks Val Cont rs [tExpV]}
    {onErr : BitVec 32 → Mem 64 → Prop} {onOk : Mem 64 → Prop}
    (hpre : cPushV Γc f as (vals args) onErr onOk m)
    (hErr : ∀ (J : Cont tExpV) m', onErr 1#32 m' →
      wp Γ Q X (Blocks.get (bodies (J, ())) .here (false, 1#32, ())) m')
    (hOk : ∀ (J : Cont tExpV) m', onOk m' →
      wp Γ Q X (Blocks.get (bodies (J, ())) .here (true, 0#32, ())) m') :
    wp Γ Q X (.group (sig := [tExpV]) bodies fun Js =>
      .call (as := as) (bs := [i32]) f (hint := hint) args fun r => eCmp .eq (.var r.1) (.imm 0#32)
        (.jump Js.1 (.imm false, .imm 1#32, ())) (.jump Js.1 (.imm true, .imm 0#32, ()))) m := by
  refine wp_join_group (fun (ok, e, ()) m' =>
      (ok = false ∧ e = 1#32 ∧ onErr 1#32 m') ∨ (ok = true ∧ e = 0#32 ∧ onOk m')) ?_ ?_
  · rintro J ⟨_, _, ⟨⟩⟩ m' (⟨rfl, rfl, he⟩ | ⟨rfl, rfl, ho⟩)
    · exact hErr J m' he
    · exact hOk J m' ho
  · refine fun _ hJ => wp_cCall hsub hpre ?_; rintro ⟨rc, ⟨⟩⟩ m' h1
    exact wp_cmp_eq32
      (fun h0 => hJ (false, 1#32, ()) m' (Or.inl ⟨rfl, rfl,
        by simpa [show rc = 0#32 by simpa using h0] using h1⟩))
      (fun hne => hJ (true, 0#32, ()) m' (Or.inr ⟨rfl, rfl,
        by simpa [show rc ≠ 0#32 by simpa using hne] using h1⟩))
private theorem wp_lctx_enter (hsub : EnvSub Γc Γ) {hint : InlineHint} {lctx : BitVec 64}
    {k : BitVec 64 → BitVec 64 → Expr Val Cont rs} {P : BitVec 64 → BitVec 64 → Mem 64 → Prop}
    (h : mLctxEnter Γc lctx P m) (hk : ∀ sh sn m', P sh sn m' → wp Γ Q X (k sh sn) m') :
    wp Γ Q X (.load i64 (.var lctx) fun sh => eAdd (.var lctx) (.imm 8#64) fun p =>
      .load i64 (.var p.1) fun sn =>
        .call (as := t1) (bs := []) "lk_inc" (hint := hint) (.var sh, ()) fun _ => k sh sn) m :=
  wp_mRd64 h fun sh h => wp_mRd64_off h fun sn h => wp_cCall hsub h fun ⟨⟩ m' h' => hk sh sn m' h'
private theorem wp_lctx_exit (hsub : EnvSub Γc Γ) {hint : InlineHint} {rt lctx sh sn : BitVec 64}
    {k : Expr Val Cont rs} {P : Mem 64 → Prop} (h : mLctxExit Γc rt lctx sh sn P m)
    (hk : ∀ m', P m' → wp Γ Q X k m') :
    wp Γ Q X (.load i64 (.var lctx) fun cur => .store (t := i64) (.var sh) (.var lctx)
      (eAdd (.var lctx) (.imm 8#64) fun p => .store (t := i64) (.var sn) (.var p.1)
        (.call (as := t2) (bs := [i32]) "lk_dec" (hint := hint) (.var rt, .var cur, ())
          fun _ => k))) m :=
  wp_mRd64 h fun _ h => wp_mWr64 h fun _ h => wp_mWr64_off h fun _ h =>
    wp_cCall hsub h fun _ m' h' => hk m' h'
private theorem wp_try_alloc (hsub : EnvSub Γc Γ) {as : List Ty} {hint : InlineHint} {f : Sym}
    {args : Tup (Arg Val) as} {bodies : Tup Cont [tExpE] → Blocks Val Cont rs [tExpE]}
    {onErr : BitVec 32 → Mem 64 → Prop} {onOk : BitVec 64 → Mem 64 → Prop}
    (hpre : cAdopt Γc f as (vals args) onErr onOk m)
    (hErr : ∀ (J : Cont tExpE) m', onErr 1#32 m' →
      wp Γ Q X (Blocks.get (bodies (J, ())) .here (false, 0#64, 1#32, ())) m')
    (hOk : ∀ (J : Cont tExpE) raw m', raw ≠ 0#64 → onOk raw m' →
      wp Γ Q X (Blocks.get (bodies (J, ())) .here (true, raw, 0#32, ())) m') :
    wp Γ Q X (.group (sig := [tExpE]) bodies fun Js =>
      .call (as := as) (bs := [i64]) f (hint := hint) args fun r => eAdopt Js.1 (.var r.1)) m := by
  refine wp_join_group (fun (ok, raw, err, ()) m' =>
      (ok = false ∧ raw = 0#64 ∧ err = 1#32 ∧ onErr 1#32 m') ∨
      (ok = true ∧ raw ≠ 0#64 ∧ err = 0#32 ∧ onOk raw m')) ?_ ?_
  · rintro J ⟨_, raw, _, ⟨⟩⟩ m' (⟨rfl, rfl, rfl, he⟩ | ⟨rfl, hne, rfl, ho⟩)
    · exact hErr J m' he
    · exact hOk J raw m' hne ho
  · refine fun _ hJ => wp_cCall hsub hpre ?_; rintro ⟨raw, ⟨⟩⟩ m' h1
    exact wp_cmp_eq64
      (fun hr => hJ (false, 0#64, 1#32, ()) m' (Or.inl ⟨rfl, rfl, rfl,
        by simpa [show raw = 0#64 by simpa using hr] using h1⟩))
      (fun hne => hJ (true, raw, 0#32, ()) m' (Or.inr ⟨rfl, by simpa using hne, rfl,
        by simpa [show raw ≠ 0#64 by simpa using hne] using h1⟩))
private theorem wp_try_adopt {bodies : Tup Cont [tExpE] → Blocks Val Cont rs [tExpE]}
    {raw : BitVec 64} {PErr POk : Prop} (hpre : if raw = 0#64 then PErr else POk)
    (hErr : ∀ (J : Cont tExpE), raw = 0#64 → PErr →
      wp Γ Q X (Blocks.get (bodies (J, ())) .here (false, 0#64, 1#32, ())) m)
    (hOk : ∀ (J : Cont tExpE), raw ≠ 0#64 → POk →
      wp Γ Q X (Blocks.get (bodies (J, ())) .here (true, raw, 0#32, ())) m) :
    wp Γ Q X (.group (sig := [tExpE]) bodies fun Js => eAdopt Js.1 (.var raw)) m := by
  refine wp_join_group (fun (ok, v, err, ()) m' => m' = m ∧
      ((ok = false ∧ v = 0#64 ∧ raw = 0#64 ∧ err = 1#32 ∧ PErr) ∨
       (ok = true ∧ v = raw ∧ raw ≠ 0#64 ∧ err = 0#32 ∧ POk))) ?_ ?_
  · rintro J ⟨_, _, _, ⟨⟩⟩ _ ⟨rfl, ⟨rfl, rfl, h0, rfl, he⟩ | ⟨rfl, rfl, hne, rfl, ho⟩⟩
    · exact hErr J h0 he
    · exact hOk J hne ho
  · exact fun _ hJ => wp_cmp_eq64
      (fun hr => hJ (false, 0#64, 1#32, ()) m ⟨rfl, Or.inl ⟨rfl, rfl, by simpa using hr, rfl,
        by rwa [ite_eq_left (by simpa using hr)] at hpre⟩⟩)
      (fun hne => hJ (true, raw, 0#32, ()) m ⟨rfl, Or.inr ⟨rfl, rfl, by simpa using hne, rfl,
        by rwa [ite_eq_right (by simpa using hne)] at hpre⟩⟩)
private theorem wp_call_adopt (hsub : EnvSub Γc Γ) {as : List Ty} {hint : InlineHint} {f : Sym}
    {args : Tup (Arg Val) as} {bodies : Tup Cont [tExpE] → Blocks Val Cont rs [tExpE]}
    {onErr : BitVec 32 → Mem 64 → Prop} {onOk : BitVec 64 → Mem 64 → Prop}
    (hpre : cAdopt Γc f as (vals args) onErr onOk m)
    (hErr : ∀ (J : Cont tExpE) m', onErr 1#32 m' →
      wp Γ Q X (Blocks.get (bodies (J, ())) .here (false, 0#64, 1#32, ())) m')
    (hOk : ∀ (J : Cont tExpE) raw m', raw ≠ 0#64 → onOk raw m' →
      wp Γ Q X (Blocks.get (bodies (J, ())) .here (true, raw, 0#32, ())) m') :
    wp Γ Q X (.call (as := as) (bs := [i64]) f (hint := hint) args fun r =>
      .group (sig := [tExpE]) bodies fun Js => eAdopt Js.1 (.var r.1)) m :=
  wp_cCall hsub hpre fun ⟨raw, ⟨⟩⟩ m' h1 =>
    wp_try_adopt h1 (fun J _ he => hErr J m' he) (fun J hne ho => hOk J raw m' hne ho)
private theorem wp_try_mkbind (hsub : EnvSub Γc Γ) {h1 h2 : InlineHint} {mkFn : Sym}
    {rt lctx fvs body : BitVec 64} {nArg : Arg Val i64}
    {bodies : Tup Cont [tExpE] → Blocks Val Cont rs [tExpE]}
    {onErr : BitVec 32 → Mem 64 → Prop} {onOk : BitVec 64 → Mem 64 → Prop}
    (hpre : cMkBind Γc mkFn rt lctx nArg.val fvs body onErr onOk m)
    (hErr : ∀ (J : Cont tExpE) e m', onErr e m' →
      wp Γ Q X (Blocks.get (bodies (J, ())) .here (false, 0#64, e, ())) m')
    (hOk : ∀ (J : Cont tExpE) raw m', raw ≠ 0#64 → onOk raw m' →
      wp Γ Q X (Blocks.get (bodies (J, ())) .here (true, raw, 0#32, ())) m') :
    wp Γ Q X (.group (sig := [tExpE]) bodies fun Js =>
      .call (as := t3) (bs := [i32]) "lk_lctx_validate_fvars" (hint := h1)
        (.var lctx, nArg, .var fvs, ()) fun vr =>
        eCmp .eq (.var vr.1) (.imm 0#32) (.jump Js.1 (.imm false, .imm 0#64, .imm 2#32, ()))
          (.call (as := [i64, i64, i64, i64, i64, i32]) (bs := [i64]) mkFn (hint := h2)
            (.var rt, .var lctx, nArg, .var fvs, .var body, .imm 0#32, ()) fun rr =>
            .group (sig := [tExpE])
              (fun _ => .cons (fun r => .jump Js.1 (.var r.1, .var r.2.1, .var r.2.2.1, ())) .nil)
              fun Js2 => eAdopt Js2.1 (.var rr.1))) m := by
  refine wp_join_group (fun (ok, raw, err, ()) m' => (ok = false ∧ raw = 0#64 ∧ onErr err m') ∨
      (ok = true ∧ raw ≠ 0#64 ∧ err = 0#32 ∧ onOk raw m')) ?_ ?_
  · rintro J ⟨_, raw, err, ⟨⟩⟩ m' (⟨rfl, rfl, he⟩ | ⟨rfl, hne, rfl, ho⟩)
    · exact hErr J err m' he
    · exact hOk J raw m' hne ho
  · refine fun _ hJ => wp_cCall hsub hpre ?_; rintro ⟨v, ⟨⟩⟩ m1 h1
    refine wp_cmp_eq32
      (fun hv => hJ (false, 0#64, 2#32, ()) m1 (Or.inl ⟨rfl, rfl,
        by simpa [show v = 0#32 by simpa using hv] using h1⟩)) (fun hne => ?_)
    have h1' : cCall1 Γc mkFn [i64, i64, i64, i64, i64, i32] i64
        (rt, lctx, nArg.val, fvs, body, 0#32, ())
        (fun raw m2 => if raw = 0#64 then onErr 1#32 m2 else onOk raw m2) m1 := by
      simpa [show v ≠ 0#32 by simpa using hne] using h1
    refine wp_cCall hsub h1' ?_; rintro ⟨raw, ⟨⟩⟩ m2 h2
    exact wp_try_adopt h2
      (fun _ _ he => hJ (false, 0#64, 1#32, ()) m2 (Or.inl ⟨rfl, rfl, he⟩))
      (fun _ hne ho => hJ (true, raw, 0#32, ()) m2 (Or.inr ⟨rfl, hne, rfl, ho⟩))
end
local macro "cmrd" b:ident x:ident : tactic => `(tactic| refine wp_mRd64_off $b fun $x $b => ?_)
local macro "cmvec" b:ident x:ident y:ident : tactic =>
  `(tactic| refine wp_mVecSzD $b fun $x $y $b => ?_)
local macro "cmvec_o" b:ident x:ident y:ident : tactic =>
  `(tactic| refine wp_mVecSzD_off $b fun $x $y $b => ?_)
local macro "cmarr" b:ident x:ident : tactic => `(tactic| refine wp_mArrAt $b fun $x $b => ?_)
local macro "cmrec" b:ident x:ident : tactic => `(tactic| refine wp_mRecRd_off $b fun $x $b => ?_)
local macro "cstep1" a:ident b:ident v:ident : tactic =>
  `(tactic| (refine wp_cCall $a $b ?_; clear $b; rintro ⟨$v, ⟨⟩⟩ _ $b))
local macro "cstep0" a:ident b:ident : tactic =>
  `(tactic| (refine wp_cCall $a $b ?_; clear $b; rintro ⟨⟩ _ $b))
local macro "cdec" a:ident b:ident : tactic =>
  `(tactic| (refine wp_cCall $a $b ?_; clear $b; rintro _ _ $b))
local macro "cdecs" a:ident b:ident : tactic =>
  `(tactic| ((try dsimp only [cDecs] at $b:ident);
             repeat (refine wp_cCall $a $b ?_; clear $b; rintro _ _ $b)))
local macro "cstepB" a:ident b:ident o:ident v:ident e:ident : tactic =>
  `(tactic| (refine wp_cCall $a $b ?_; clear $b; rintro ⟨$o, $v, $e, ⟨⟩⟩ _ $b))
local macro "ctryv" a:ident b:ident q:tactic : tactic =>
  `(tactic| (refine wp_cCall $a $b ?_; clear $b; rintro ⟨ok, _, ⟨⟩⟩ _ $b; cases ok
             · simp only [↓reduceIte] at $b:ident; exact wp_jnz_f rfl (by skip; $q)
             simp only [Bool.true_eq_false, ↓reduceIte] at $b:ident; refine wp_jnz_t rfl ?_))
local macro "ctrye" a:ident b:ident v:ident q:tactic : tactic =>
  `(tactic| (refine wp_cCall $a $b ?_; clear $b; rintro ⟨ok, $v, _, ⟨⟩⟩ _ $b; cases ok
             · simp only [↓reduceIte] at $b:ident; exact wp_jnz_err rfl rfl fun _ => by skip; $q
             simp only [Bool.true_eq_false, ↓reduceIte] at $b:ident
             refine wp_jnz_move rfl rfl fun _ => ?_))
local macro "ctrye_t" a:ident b:ident v:ident q:tactic : tactic =>
  `(tactic| (refine wp_cCall $a $b ?_; clear $b; rintro ⟨ok, $v, _, ⟨⟩⟩ _ $b; cases ok
             · simp only [↓reduceIte] at $b:ident; exact wp_jnz_f rfl (by skip; $q)
             simp only [Bool.true_eq_false, ↓reduceIte] at $b:ident; refine wp_jnz_t rfl ?_))
local macro "ctrye_tern" a:ident b:ident v:ident q:tactic : tactic =>
  `(tactic| ctrye_t $a $b $v (exact wp_ternary_u32 fun _ => by dsimp only [Blocks.get]; $q))
local macro "ctryou" a:ident b:ident hv:ident q:tactic : tactic =>
  `(tactic| (refine wp_cCall $a $b ?_; clear $b; rintro ⟨ok, $hv, _, _, ⟨⟩⟩ _ $b; cases ok
             · simp only [↓reduceIte] at $b:ident; exact wp_jnz_f rfl (by skip; $q)
             simp only [Bool.true_eq_false, ↓reduceIte] at $b:ident; refine wp_jnz_t rfl ?_))
local macro "crun_v" a:ident b:ident : tactic =>
  `(tactic| ctryv $a $b (sym => fsteps; ftactic => cstep0 $a $b; sym => fsteps))
local macro "crun_rc" a:ident b:ident : tactic =>
  `(tactic| (refine wp_wrap_rc $a $b (fun _ _ _ _ h => wp_jnz_f rfl
               (by sym => fsteps; ftactic => cstep0 $a h; sym => fsteps))
               (fun _ _ $b => wp_jnz_t rfl ?_)))
local macro "cq" a:ident b:ident : tactic => `(tactic| (cdecs $a $b; exact $b))
local macro "clctx_out" a:ident b:ident : tactic =>
  `(tactic| refine wp_lctx_exit $a $b fun _ $b => ?_)
local macro "cql" a:ident b:ident : tactic => `(tactic| (cdecs $a $b; clctx_out $a $b; cq $a $b))
local macro "cql2" a:ident b:ident : tactic => `(tactic| (cdecs $a $b; clctx_out $a $b; cql $a $b))
local macro "cqk" a:ident b:ident : tactic =>
  `(tactic| (cdecs $a $b; refine wp_exp_dtor_t $a rfl $b fun _ _ $b => ?_; cq $a $b))
local macro "cqkl" a:ident b:ident : tactic => `(tactic| (cdecs $a $b; clctx_out $a $b; cqk $a $b))
local macro "calq" a:ident b:ident x:ident q:tactic : tactic =>
  `(tactic| (refine wp_try_alloc $a $b (fun _ _ $b => wp_jnz_err rfl rfl fun _ => by skip; $q)
               (fun _ $x _ _ $b => wp_jnz_move rfl rfl fun _ => ?_)))
local macro "cadq" a:ident b:ident x:ident q:tactic : tactic =>
  `(tactic| (refine wp_call_adopt $a $b (fun _ _ $b => wp_jnz_err rfl rfl fun _ => by skip; $q)
               (fun _ $x _ _ $b => wp_jnz_move rfl rfl fun _ => ?_)))
local macro "cmkq" a:ident b:ident x:ident q:tactic : tactic =>
  `(tactic| (refine wp_try_mkbind $a $b (fun _ _ _ $b => wp_jnz_err rfl rfl fun _ => by skip; $q)
               (fun _ $x _ _ $b => wp_jnz_move rfl rfl fun _ => ?_)))
local macro "cpsq" a:ident b:ident q:tactic : tactic =>
  `(tactic| (refine wp_try_push $a $b (fun _ _ $b => wp_jnz_f rfl (by skip; $q))
               (fun _ _ $b => wp_jnz_t rfl ?_)))
local macro "cwrap" a:ident b:ident : tactic =>
  `(tactic| (refine wp_wrap_rc $a $b (fun _ _ _ _ h => wp_jnz_f rfl (by cq $a h))
               (fun _ _ $b => wp_jnz_t rfl ?_)))
local macro "calloc" a:ident b:ident x:ident : tactic => `(tactic| calq $a $b $x (cq $a $b))
local macro "cadopt" a:ident b:ident x:ident : tactic => `(tactic| cadq $a $b $x (cq $a $b))
local macro "cmkbind" a:ident b:ident x:ident : tactic => `(tactic| cmkq $a $b $x (cq $a $b))
local macro "cpush" a:ident b:ident : tactic => `(tactic| cpsq $a $b (cq $a $b))
local macro "calloc_l" a:ident b:ident x:ident : tactic => `(tactic| calq $a $b $x (cql $a $b))
local macro "cadopt_l" a:ident b:ident x:ident : tactic => `(tactic| cadq $a $b $x (cql $a $b))
local macro "cmkbind_l" a:ident b:ident x:ident : tactic => `(tactic| cmkq $a $b $x (cql $a $b))
local macro "cpush_l" a:ident b:ident : tactic => `(tactic| cpsq $a $b (cql $a $b))
local macro "calloc_l2" a:ident b:ident x:ident : tactic => `(tactic| calq $a $b $x (cql2 $a $b))
local macro "cadopt_l2" a:ident b:ident x:ident : tactic => `(tactic| cadq $a $b $x (cql2 $a $b))
local macro "cmkbind_l2" a:ident b:ident x:ident : tactic => `(tactic| cmkq $a $b $x (cql2 $a $b))
local macro "cpush_l2" a:ident b:ident : tactic => `(tactic| cpsq $a $b (cql2 $a $b))
local macro "cadopt_chk" a:ident b:ident x:ident : tactic => `(tactic| cadq $a $b $x (cqk $a $b))
local macro "cadopt_chkl" a:ident b:ident x:ident : tactic => `(tactic| cadq $a $b $x (cqkl $a $b))
local macro "cxs_step" a:ident b:ident ih:ident : tactic =>
  `(tactic| (cadopt_l2 $a $b x; cpush_l2 $a $b; cstep1 $a $b xbody; cadopt_l2 $a $b xinst;
             ctrye $a $b nw (cql2 $a $b); dsimp only [cDecs] at $b:ident;
             refine wp_move_assign $a $b fun _ _ $b => ?_; cdecs $a $b; exact $ih nw _ $b))
local macro "cpi_rec_ge" a:ident b:ident l:ident j:ident inv:term : tactic =>
  `(tactic| (cadopt_l $a $b $l; cpush_l $a $b; cstep1 $a $b dom; ctryou $a $b hv (cql $a $b);
             refine wp_join_group (fun _ mA => $inv mA) (fun _ _ _ hA => by
               dsimp only [Blocks.get]; cstep1 $a hA bd; cadopt_l $a hA nx; dsimp only [cDecs] at hA
               refine wp_move_assign $a hA fun _ _ hA => ?_; cdecs $a hA; exact $j (nx, ()) _ hA)
               fun _ hJA => wp_hv_push $b (fun $b => by cpush_l $a $b; exact hJA () _ $b)
                 (hJA () _)))
local macro "cui_enter" a:ident b:ident xsh:ident xsn:ident xs:ident : tactic =>
  `(tactic| (refine wp_mRd64 $b fun uD $b => wp_mRd64_idx $b fun uiObj $b => ?_;
             ctrye $a $b uInf (cql $a $b); ctrye $a $b uTy0 (cql $a $b);
             refine wp_add64 <| wp_lctx_enter $a $b fun $xsh $xsn _ $b => ?_; calloc_l2 $a $b $xs))

/-! ## 2. `lean__add_inductive_fn__run` FrameCalc WP -/
public section
@[expose] def lkAddIndRunSpec (Γc : Env) : Spec t2 tExpV :=
  fun (rt, self, ()) m Q _ =>
    mRd64 (self + 176#64) (fun sz m0 => if sz = 0#64 then Q (false, 2#32, ()) m0 else
      (mRd64 (self + 8#64) fun pool => mRd64 (self + 16#64) fun env =>
      let rb e := cEraseVec Γc rt pool env (self + 240#64) fun m' => Q (false, e, ()) m'
      mRd64 (self + 72#64) fun lps =>
      cWrapRc Γc "lk_ind_check_dup_lparams" t2 (pool, lps, ()) rb <|
      cTryV Γc "lean__add_inductive_fn__check_inductive_types" t2 (rt, self, ()) rb <|
      cTryV Γc "lean__add_inductive_fn__init_projs_eta" t2 (rt, self, ()) rb <|
      cWrapRc Γc "lk_ind_init_k_target" t1 (self, ()) rb <|
      cWrapRc Γc "lk_ind_check_large_elim" t1 (self, ()) rb <|
      cWrapRc Γc "lk_ind_init_elim_level" t1 (self, ()) rb <|
      cTryV Γc "lean__add_inductive_fn__check_constructors" t2 (rt, self, ()) rb <|
      cTryV Γc "lean__add_inductive_fn__declare_inductive_types" t2 (rt, self, ()) rb <|
      cTryV Γc "lean__add_inductive_fn__declare_constructors" t2 (rt, self, ()) rb <|
      cTryV Γc "lean__add_inductive_fn__mk_rec_infos" t2 (rt, self, ()) rb <|
      cTryV Γc "lean__add_inductive_fn__declare_recursors" t2 (rt, self, ()) rb <|
      cTryV Γc "lean__add_inductive_fn__check_recursors" t2 (rt, self, ()) rb <|
      mRd64 (self + 8#64) fun pool2 => mRd64 (self + 16#64) fun env2 =>
      mRd64 (self + 240#64) fun addD => mRd64 (self + 248#64) fun addSz =>
      cCall Γc "lk_env_update_clean_induct_block" t5 [i32] (rt, pool2, env2, addD, addSz, ())
        (fun _ m' => Q (true, 0#32, ()) m')) m0) m

theorem lean__add_inductive_fn__run_wp (Γ Γc : Env) (hsub : EnvSub Γc Γ) :
    ∀ xs m Q X, lkAddIndRunSpec Γc xs m Q X →
      Func.wp Γ lean__add_inductive_fn__run.body xs m Q X := by
  dsimp [lean__add_inductive_fn__run]; rintro ⟨rt, self, ⟨⟩⟩ m Q X h
  unfold Func.wp lean__add_inductive_fn__run_body; dsimp only [lkAddIndRunSpec] at h
  refine wp_mRd64_off h fun sz h => wp_cmp_eq64 (fun h0 => ?_) (fun hne => ?_)
  · rw [ite_eq_left (by simpa using h0)] at h; exact h
  rw [ite_eq_right (by simpa using hne)] at h
  rcases h with ⟨pool, _, hm1, env, _, hm2, lps, _, hm4, h⟩
  sym => fsteps_nogrp; ftactic =>
    clear hm1 hm2 hm4
    crun_rc hsub h; crun_v hsub h; crun_v hsub h; crun_rc hsub h; crun_rc hsub h; crun_rc hsub h
    crun_v hsub h; crun_v hsub h; crun_v hsub h; crun_v hsub h; crun_v hsub h; crun_v hsub h
    cmrd h pool2; cmrd h env2; cmrd h addD; cmrd h addSz
    refine wp_cCall hsub h ?_; clear h; rintro _ _ h
    sym => fsteps

/-! ## 3. `lean__add_inductive_fn__declare_recursors` FrameCalc WP -/
@[expose] def lkAddIndDeclRecsTail (Γc : Env) (rt self cs minors all recLps dIdx : BitVec 64)
    (flags : BitVec 32) (rnm rules recTy : BitVec 64) (live : List (BitVec 64))
    (exitOut : Bool → BitVec 32 → Mem 64 → Prop) (kNext : Mem 64 → Prop) : Mem 64 → Prop :=
  mRd64 (self + 8#64) fun pool => mRd64 (self + 16#64) fun env =>
  cCall1 Γc "lk_env_contains" t3 i32 (pool, env, rnm, ()) fun has m1 =>
    if has ≠ 0#32 then cDecs Γc rt (rnm :: rules :: recTy :: live) (exitOut false 4#32) m1
    else
      (cInc Γc rnm <| cInc Γc recLps <|
      cAdopt Γc "lk_cval_mk" t4 (rt, rnm, recLps, recTy, ())
        (fun e => cDecs Γc rt (rnm :: rules :: 1#64 :: live) (exitOut false e)) fun cval =>
      cInc Γc all <| mRd64 (self + 80#64) fun np => cBox Γc np fun npB =>
      mArrAt self 144#64 dIdx fun ni => cBox Γc ni fun niB =>
      mRd64 (cs + 8#64) fun csSz => cBox Γc csSz fun csB =>
      cAdopt Γc "lk_rec_val_mk" t6 (rt, cval, all, npB, niB, csB, ())
        (fun e => cDecs Γc rt (1#64 :: rnm :: rules :: 1#64 :: live) (exitOut false e)) fun rval0 =>
      mRd64 (minors + 8#64) fun miSz => cBox Γc miSz fun miB =>
      cAdopt Γc "lk_rec_val_finish" [i64, i64, i64, i64, i32] (rt, rval0, miB, rules, flags, ())
        (fun e => cDecs Γc rt (1#64 :: 1#64 :: rnm :: 1#64 :: 1#64 :: live) (exitOut false e))
      fun rval => cAdopt Γc "lk_cinfo_mk_rec" t2 (rt, rval, ())
        (fun e => cDecs Γc rt (1#64 :: 1#64 :: 1#64 :: rnm :: 1#64 :: 1#64 :: live)
          (exitOut false e)) fun ci =>
      let cl k := cDecs Γc rt (ci :: 1#64 :: 1#64 :: 1#64 :: rnm :: 1#64 :: 1#64 :: live) k
      cTryV Γc "lean__add_inductive_fn__add_const_tracked" t4 (rt, self, ci, rnm, ())
        (fun e => cl (exitOut false e)) (cl kNext)) m1
@[expose] def lkAddIndDeclRecsLoop (Γc : Env) (rt self cs minors all recLps midx : BitVec 64)
    (flags : BitVec 32) (Q : Post tExpV) : Nat → BitVec 64 → Mem 64 → Prop
  | 0, _, _ => False
  | n + 1, dIdx, m =>
    let exitOut (ok : Bool) (e : BitVec 32) :=
      cFree Γc rt midx <| cDecs Γc rt [recLps, all] <|
        cVecDel Γc rt minors <| cVecDel Γc rt cs fun m' => Q (ok, e, ()) m'
    mRd64 (self + 176#64) (fun sz m0 =>
      if dIdx.ult sz = false then exitOut true 0#32 m0
      else
        (mRd64 (self + 152#64) fun riBase => let info := riBase + dIdx * 64#64
        mRd64 info fun mC => mVecSzDOff info 16#64 24#64 fun idxSz idxD =>
        cAppB Γc rt mC idxSz idxD (exitOut false) fun capp0 =>
        mRd64 (info + 8#64) fun maj1 => cInc Γc maj1 <| mRd64 (info + 8#64) fun maj2 =>
        cMkApp Γc rt capp0 maj2 (fun e => cDec Γc rt 1#64 (exitOut false e)) fun capp =>
        mRd64 (info + 8#64) fun maj3 => mWr64 (self + 136#64) maj3 <|
        cMkPi Γc rt self 1#64 (self + 136#64) capp
          (fun e => cDecs Γc rt [capp, 1#64] (exitOut false e)) fun rt1 =>
        mVecSzDOff info 16#64 24#64 fun iSz2 iD2 => cMkPi Γc rt self iSz2 iD2 rt1
          (fun e => cDecs Γc rt [rt1, capp, 1#64] (exitOut false e)) fun rt2 =>
        cPiVec Γc rt self minors rt2
          (fun e => cDecs Γc rt [rt2, rt1, capp, 1#64] (exitOut false e)) fun rt3 =>
        cPiVec Γc rt self cs rt3
          (fun e => cDecs Γc rt [rt3, rt2, rt1, capp, 1#64] (exitOut false e)) fun rt4 =>
        mVecSzDOff self 192#64 200#64 fun pSz pD => cMkPi Γc rt self pSz pD rt4
          (fun e => cDecs Γc rt [rt4, rt3, rt2, rt1, capp, 1#64] (exitOut false e)) fun rt5 =>
        let live := [rt5, rt4, rt3, rt2, rt1, capp, 1#64]
        cAdopt Γc "lk_expr_infer_implicit" [i64, i64, i32] (rt, rt5, 1#32, ())
          (fun e => cDecs Γc rt live (exitOut false e)) fun recTy =>
        cTryE Γc "lean__add_inductive_fn__mk_rec_rules" t6 (rt, self, dIdx, cs, minors, midx, ())
          (fun e => cDecs Γc rt (recTy :: live) (exitOut false e)) fun rules =>
        mIndAt self dIdx fun it => cIndName Γc it fun inm =>
        cMkRecNm Γc rt inm
          (fun e => cDecs Γc rt (rules :: recTy :: live) (exitOut false e)) fun rnm =>
        lkAddIndDeclRecsTail Γc rt self cs minors all recLps dIdx flags rnm rules recTy live exitOut
          (lkAddIndDeclRecsLoop Γc rt self cs minors all recLps midx flags Q n (dIdx + 1#64))) m0) m
@[expose] def lkAddIndDeclRecsSpec (Γc : Env) : Spec t2 tExpV :=
  fun (rt, self, ()) m Q _ =>
    (cNewVec Γc rt (fun e m' => Q (false, e, ()) m') fun cs =>
    cNewVec Γc rt (fun e => cVecDel Γc rt cs fun m' => Q (false, e, ()) m') fun minors =>
    let cl2 e := cVecDel Γc rt minors <| cVecDel Γc rt cs fun m' => Q (false, e, ()) m'
    cTryV Γc "lean__add_inductive_fn__collect_Cs" t3 (rt, self, cs, ()) cl2 <|
    cTryV Γc "lean__add_inductive_fn__collect_minor_premises" t3 (rt, self, minors, ()) cl2 <|
    cAdopt Γc "lk_ind_all_names_list" t1 (self, ()) cl2 fun all =>
    let cl3 e := cDec Γc rt all (cl2 e)
    cAdopt Γc "lk_ind_get_rec_lparams" t1 (self, ()) cl3 fun recLps =>
    cAdopt Γc "c0_mheap_malloc" t2 (rt, 8#64, ()) (fun e => cDec Γc rt recLps (cl3 e)) fun midx =>
    mWr64 midx 0#64 <| mRd32 (self + 124#64) fun kt => mRd32 (self + 88#64) fun iu m1 =>
      let flags : BitVec 32 := (kt &&& 1#32) ||| ((iu &&& 1#32) <<< (1#32 : BitVec 32))
      ∃ n : Nat, lkAddIndDeclRecsLoop Γc rt self cs minors all recLps midx flags Q n 0#64 m1) m
set_option maxRecDepth 4096 in
theorem lean__add_inductive_fn__declare_recursors_wp (Γ Γc : Env) (hsub : EnvSub Γc Γ) :
    ∀ xs m Q X, lkAddIndDeclRecsSpec Γc xs m Q X →
      Func.wp Γ lean__add_inductive_fn__declare_recursors.body xs m Q X := by
  dsimp [lean__add_inductive_fn__declare_recursors]; rintro ⟨rt, self, ⟨⟩⟩ m Q X h
  unfold Func.wp lean__add_inductive_fn__declare_recursors_body
  dsimp only [lkAddIndDeclRecsSpec] at h
  calloc hsub h cs; calloc hsub h minors; ctryv hsub h (cq hsub h); ctryv hsub h (cq hsub h)
  cadopt hsub h all; cadopt hsub h recLps; calloc hsub h midx
  refine wp_mWr64 h fun _ ⟨kt, _, hmKt, iu, _, hmIu, hn0⟩ => ?_
  sym => fsteps_nogrp; ftactic =>
  clear hmKt hmIu
  refine wp_while1 hn0 (fun _ _ h => h) fun _ n dIdx _ hInv ih => ?_
  dsimp only [Blocks.get, lkAddIndDeclRecsLoop, lkAddIndDeclRecsTail] at hInv ⊢
  cmrd hInv sz; refine wp_cmp_ult64 (fun hlt => ?_) (fun hge => ?_)
  · simp only [hlt, Bool.true_eq_false, ↓reduceIte] at hInv
    refine wp_mRd64_off hInv fun riBase hInv => wp_mul64 <| wp_add64 <|
      wp_mRd64 hInv fun mC hInv => ?_
    cmvec_o hInv idxSz idxD; cadopt hsub hInv capp0; cmrd hInv maj1; cstep0 hsub hInv
    cmrd hInv maj2; cadopt hsub hInv capp; cmrd hInv maj3
    refine wp_mWr64_off hInv fun _ hInv => wp_add64 <| wp_add64 ?_; cmkbind hsub hInv rt1
    cmvec_o hInv iSz2 iD2; refine wp_add64 ?_; cmkbind hsub hInv rt2
    cmvec hInv mSz mD; refine wp_add64 ?_; cmkbind hsub hInv rt3
    cmvec hInv cSz cD; refine wp_add64 ?_; cmkbind hsub hInv rt4
    cmvec_o hInv pSz pD; refine wp_add64 ?_; cmkbind hsub hInv rt5; cadopt hsub hInv recTy
    ctrye hsub hInv rules (cq hsub hInv)
    cmarr hInv it; cstep1 hsub hInv inm; cadopt hsub hInv rnm; cmrd hInv pool; cmrd hInv env
    cstep1 hsub hInv has; refine wp_cmp_ne32 (fun hne => ?_) (fun heq => ?_)
    · rw [ite_eq_left (by simpa using hne)] at hInv; cq hsub hInv
    · rw [ite_eq_right (by simpa using heq)] at hInv
      cstep0 hsub hInv; cstep0 hsub hInv; cadopt hsub hInv cval; cstep0 hsub hInv
      cmrd hInv np; cstep1 hsub hInv npB; cmarr hInv ni; cstep1 hsub hInv niB
      cmrd hInv csSz; cstep1 hsub hInv csB; cadopt hsub hInv rval0
      cmrd hInv miSz; cstep1 hsub hInv miB; cadopt hsub hInv rval; cadopt hsub hInv ci
      ctryv hsub hInv (cq hsub hInv); refine wp_add64 ?_
      cdecs hsub hInv; exact ih (dIdx + 1#64) _ hInv
  · rw [ite_eq_left hge] at hInv; cq hsub hInv

/-! ## 4. `lean__add_inductive_fn__check_constructors` FrameCalc WP -/
@[expose] def lkAddIndChkCtorsPiLoop (Γc : Env) (rt self idx : BitVec 64)
    (onErr : BitVec 32 → BitVec 64 → Mem 64 → Prop) (onDone : BitVec 64 → Mem 64 → Prop) :
    Nat → BitVec 64 → BitVec 64 → Mem 64 → Prop
  | 0, _, _, _ => False
  | n + 1, t, i, m =>
    (cTag Γc t fun tag m0 =>
      if tag ≠ 7#32 then onDone t m0
      else
        (cGet Γc t 1#32 fun dom => mRd64 (self + 80#64) fun nparams m1 =>
          if i.ult nparams = true then
            (mParamAt self i fun pI => cGet Γc pI 0#32 fun pNm =>
            cCall1 Γc "lk_lctx_get_type" t2 i64 (self + 48#64, pNm, ()) fun pTy =>
            cDefEq Γc rt self dom pTy (fun e => onErr e t) fun deq m2 =>
              if deq = false then onErr 8#32 t m2
              else
                (cGet Γc t 2#32 fun body => mParamAt self i fun pI2 =>
                cInst1 Γc rt body pI2 (fun e => onErr e t) fun inst => cDec Γc rt t <|
                  lkAddIndChkCtorsPiLoop Γc rt self idx onErr onDone n inst (i + 1#64)) m2) m1
          else
            (cTryE Γc "lean__add_inductive_fn__ensure_type" t3 (rt, self, dom, ())
              (fun e => onErr e t) fun s =>
              let errS e := cDec Γc rt s (onErr e t)
              let afterPos := cMkLocFor Γc self t errS fun loc => cGet Γc t 2#32 fun body =>
                cInst1 Γc rt body loc (fun e => cDecs Γc rt [loc, s] (onErr e t)) fun inst =>
                cDecs Γc rt [t, loc, s] <|
                  lkAddIndChkCtorsPiLoop Γc rt self idx onErr onDone n inst (i + 1#64)
              let afterImp := mRd32 (self + 88#64) fun iu m3 =>
                if iu = 0#32 then cWrapRc Γc "lk_ind_check_positivity" t2 (self, dom, ())
                  errS afterPos m3 else afterPos m3
              mRd32 (self + 264#64) fun imp m2 =>
                if imp = 0#32 then
                  (mRd64 (self + 8#64) fun pool => mRd64 (self + 112#64) fun rLvl =>
                  cGet Γc s 0#32 fun sLvl =>
                  cCall1 Γc "lk_level_is_geq" t4 i32 (rt, pool, rLvl, sLvl, ()) fun geq m3 =>
                    if geq = 2#32 then errS 1#32 m3
                    else if geq = 0#32 then errS 11#32 m3 else afterImp m3) m2
                else afterImp m2) m1) m0) m
@[expose] def lkAddIndChkCtorsAfterStruct (Γc : Env) (rt self idx cs t0 : BitVec 64)
    (onErr : BitVec 32 → Mem 64 → Prop) (kNext : BitVec 64 → Mem 64 → Prop) : Mem 64 → Prop :=
  cWrapRc Γc "lk_ind_check_no_mvar_fvar" t1 (t0, ()) onErr <|
  mRd64 (self + 72#64) fun lps =>
  cTryE Γc "lean__add_inductive_fn__tc_check" t4 (rt, self, t0, lps, ()) onErr fun chk =>
  mLctxEnter Γc (self + 48#64) fun sh sn => cInc Γc t0 fun m3 =>
    let errL (e : BitVec 32) (tCur : BitVec 64) :=
      cDec Γc rt tCur <| mLctxExit Γc rt (self + 48#64) sh sn (cDec Γc rt chk (onErr e))
    ∃ np : Nat, lkAddIndChkCtorsPiLoop Γc rt self idx errL
      (fun tEnd =>
        cTryB Γc "lean__add_inductive_fn__is_valid_ind_app_i" t4 (rt, self, tEnd, idx, ())
          (fun e => errL e tEnd) fun okRet m4 =>
          if okRet = false then errL 13#32 tEnd m4
          else (cDec Γc rt tEnd <| mLctxExit Γc rt (self + 48#64) sh sn <|
            cListTail Γc cs fun csNxt => cDec Γc rt chk (kNext csNxt)) m4) np t0 0#64 m3
@[expose] def lkAddIndChkCtorsCtorLoop (Γc : Env) (rt self idx seen : BitVec 64)
    (onErr : BitVec 32 → Mem 64 → Prop) (onDone : Mem 64 → Prop) :
    Nat → BitVec 64 → Mem 64 → Prop
  | 0, _, _ => False
  | n + 1, cs, m =>
    if cs = 0#64 ∨ (cs &&& 1#64) ≠ 0#64 then onDone m
    else
      (cListHead Γc cs fun cnstr => cCtorName Γc cnstr fun nm => cCtorType Γc cnstr fun t0 =>
      mRd64 (self + 8#64) fun pool =>
      cCall1 Γc "ind_name_in_vec" t3 i32 (pool, seen, nm, ()) fun dup m1 =>
        if dup ≠ 0#32 then onErr 2#32 m1
        else
          (cPushBor Γc rt seen nm onErr <|
          mRd64 (self + 8#64) fun pool2 => mRd64 (self + 16#64) fun env2 =>
          cCall1 Γc "lk_env_contains" t3 i32 (pool2, env2, nm, ()) fun has m2 =>
            if has ≠ 0#32 then onErr 4#32 m2
            else cStructChk Γc rt t0 onErr
              (lkAddIndChkCtorsAfterStruct Γc rt self idx cs t0 onErr
                (lkAddIndChkCtorsCtorLoop Γc rt self idx seen onErr onDone n)) m2) m1) m
@[expose] def lkAddIndChkCtorsIndLoop (Γc : Env) (rt self pool env axNames : BitVec 64)
    (Q : Post tExpV) : Nat → BitVec 64 → Mem 64 → Prop
  | 0, _, _ => False
  | n + 1, idx, m =>
    let exitAx (ok : Bool) (e : BitVec 32) :=
      cEraseVec Γc rt pool env axNames <| cVecDel Γc rt axNames fun m' => Q (ok, e, ()) m'
    (mRd64 (self + 176#64) fun sz m0 =>
      if idx.ult sz = false then exitAx true 0#32 m0
      else
        (mIndAt self idx fun it => cNewVec Γc rt (exitAx false) fun seen =>
        cIndCtors Γc it fun cs0 m1 =>
          ∃ nc : Nat, lkAddIndChkCtorsCtorLoop Γc rt self idx seen
            (fun e => cVecDel Γc rt seen (exitAx false e))
            (cVecDel Γc rt seen <|
              lkAddIndChkCtorsIndLoop Γc rt self pool env axNames Q n (idx + 1#64)) nc cs0 m1) m0) m
@[expose] def lkAddIndChkCtorsSpec (Γc : Env) : Spec t2 tExpV :=
  fun (rt, self, ()) m Q _ =>
    (cNewVec Γc rt (fun e m' => Q (false, e, ()) m') fun axNames =>
    mRd64 (self + 8#64) fun pool => mRd64 (self + 16#64) fun env =>
    let exitAx (e : BitVec 32) :=
      cEraseVec Γc rt pool env axNames <| cVecDel Γc rt axNames fun m' => Q (false, e, ()) m'
    cTryV Γc "lean__add_inductive_fn__declare_inductive_types_as_axioms" t3
      (rt, self, axNames, ()) exitAx fun m1 =>
      ∃ n : Nat, lkAddIndChkCtorsIndLoop Γc rt self pool env axNames Q n 0#64 m1) m
set_option maxRecDepth 4096 in
theorem lean__add_inductive_fn__check_constructors_wp (Γ Γc : Env) (hsub : EnvSub Γc Γ) :
    ∀ xs m Q X, lkAddIndChkCtorsSpec Γc xs m Q X →
      Func.wp Γ lean__add_inductive_fn__check_constructors.body xs m Q X := by
  dsimp [lean__add_inductive_fn__check_constructors]; rintro ⟨rt, self, ⟨⟩⟩ m Q X h
  unfold Func.wp lean__add_inductive_fn__check_constructors_body
  dsimp only [lkAddIndChkCtorsSpec] at h
  calloc hsub h axNames; cmrd h pool; cmrd h env; ctryv hsub h (cdecs hsub h; exact h)
  refine wp_while1 h (fun _ _ h => h) fun _ ni idx _ hI ihI => ?_
  dsimp only [Blocks.get, lkAddIndChkCtorsIndLoop] at hI ⊢
  cmrd hI sz; refine wp_cmp_ult64 (fun hlt => ?_) (fun hge => ?_)
  · simp only [hlt, Bool.true_eq_false, ↓reduceIte] at hI
    cmarr hI it; calloc hsub hI seen; cstep1 hsub hI cs0
    refine wp_while1 hI (fun _ _ h => h) fun _ nc cs _ hC ihC => ?_
    dsimp only [Blocks.get, lkAddIndChkCtorsCtorLoop] at hC ⊢
    refine wp_is_cons (fun _ hne ha => ?_) (fun _ hnil => ?_)
    · refine wp_jnz_t rfl ?_
      rw [ite_eq_right (by rintro (h0 | ha'); exact hne h0; exact ha' ha)] at hC
      cstep1 hsub hC cnstr; cstep1 hsub hC nm; cstep1 hsub hC t0; cmrd hC pool1; cstep1 hsub hC dup
      refine wp_cmp_ne32 (fun hdn => ?_) (fun hd0 => ?_)
      · rw [ite_eq_left (by simpa using hdn)] at hC; cdecs hsub hC; exact hC
      rw [ite_eq_right (by simpa using hd0)] at hC; cpush hsub hC; cmrd hC pool2; cmrd hC env2
      cstep1 hsub hC has; refine wp_cmp_ne32 (fun hhn => ?_) (fun hh0 => ?_)
      · rw [ite_eq_left (by simpa using hhn)] at hC; cdecs hsub hC; exact hC
      rw [ite_eq_right (by simpa using hh0)] at hC
      let errS0 e := cVecDel Γc rt seen <| cEraseVec Γc rt pool env axNames <|
        cVecDel Γc rt axNames fun m' => Q (false, e, ()) m'
      let doneC := cVecDel Γc rt seen <|
        lkAddIndChkCtorsIndLoop Γc rt self pool env axNames Q ni (idx + 1#64)
      let kAfter := lkAddIndChkCtorsAfterStruct Γc rt self idx cs t0 errS0
        (lkAddIndChkCtorsCtorLoop Γc rt self idx seen errS0 doneC nc)
      refine wp_join_group (fun (ok, ec, ()) m' =>
          (ok = false ∧ errS0 ec m') ∨ (ok = true ∧ ec = 0#32 ∧ kAfter m'))
        ?_ (fun _ hJ => by
          dsimp only [cStructChk] at hC; cstep1 hsub hC r
          by_cases hr0 : r = 0#32
          · rw [ite_eq_left hr0] at hC; subst hr0
            sym => fsteps; ftactic => exact Or.inr ⟨rfl, rfl, hC⟩
          · rw [ite_eq_right hr0] at hC; unfold lkIndMapStructRc at hC
            by_cases h15 : r = 15#32
            · rw [ite_eq_left h15] at hC; subst h15
              sym => fsteps; ftactic => exact Or.inl ⟨rfl, hC⟩
            · rw [ite_eq_right h15] at hC; by_cases h4 : r = 4#32
              · rw [ite_eq_left h4] at hC; subst h4
                sym => fsteps; ftactic => exact Or.inl ⟨rfl, hC⟩
              · rw [ite_eq_right h4] at hC; by_cases h5 : r = 5#32
                · rw [ite_eq_left h5] at hC; subst h5
                  sym => fsteps; ftactic => exact Or.inl ⟨rfl, hC⟩
                · rw [ite_eq_right h5] at hC
                  sym => fsteps; ftactic => exact Or.inl ⟨rfl, hC⟩)
      rintro _ ⟨_, _, ⟨⟩⟩ _ (⟨rfl, hE⟩ | ⟨rfl, rfl, hC⟩)
      · dsimp only [Blocks.get]; exact wp_jnz_f rfl (by cdecs hsub hE; exact hE)
      dsimp only [Blocks.get, kAfter, lkAddIndChkCtorsAfterStruct] at hC ⊢
      refine wp_jnz_t rfl ?_; cwrap hsub hC; cmrd hC lps; ctrye hsub hC chk (cq hsub hC)
      refine wp_add64 <| wp_lctx_enter hsub hC fun sh sn _ hC => ?_; cstep0 hsub hC
      refine wp_while2 hC (fun _ _ _ h => h) fun _ np t i _ hP ihP => ?_
      dsimp only [Blocks.get, lkAddIndChkCtorsPiLoop] at hP ⊢
      cstep1 hsub hP tag; refine wp_cmp_eq32 (fun ht7 => ?_) (fun hne7 => ?_)
      · rw [ite_eq_right (by simpa using ht7)] at hP; cstep1 hsub hP dom
        let errL e tCur :=
          cDec Γc rt tCur <| mLctxExit Γc rt (self + 48#64) sh sn (cDec Γc rt chk (errS0 e))
        let donePi tEnd :=
          cTryB Γc "lean__add_inductive_fn__is_valid_ind_app_i" t4 (rt, self, tEnd, idx, ())
            (fun e => errL e tEnd) fun okRet m4 => if okRet = false then errL 13#32 tEnd m4
            else (cDec Γc rt tEnd <| mLctxExit Γc rt (self + 48#64) sh sn <|
              cListTail Γc cs fun csNxt => cDec Γc rt chk
                (lkAddIndChkCtorsCtorLoop Γc rt self idx seen errS0 doneC nc csNxt)) m4
        refine wp_join_group (fun (tNxt, ()) mJ =>
            lkAddIndChkCtorsPiLoop Γc rt self idx errL donePi np tNxt (i + 1#64) mJ)
          (fun _ ⟨tNxt, ⟨⟩⟩ _ hJ => by
            dsimp only [Blocks.get]; exact wp_add64 (ihP tNxt (i + 1#64) _ hJ)) (fun _ hJ => ?_)
        cmrd hP nparams; refine wp_cmp_ult64 (fun hltP => ?_) (fun hgeP => ?_)
        · simp only [hltP, ↓reduceIte] at hP; refine wp_add64 ?_; cmarr hP pI
          cstep1 hsub hP pNm; cstep1 hsub hP pTy; ctrye_t hsub hP deq (cql hsub hP); cases deq
          · simp only [↓reduceIte] at hP; exact wp_jnz_f rfl (by cql hsub hP)
          simp only [Bool.true_eq_false, ↓reduceIte] at hP; refine wp_jnz_t rfl ?_
          cstep1 hsub hP body; cmarr hP pI2; cadopt_l hsub hP inst
          exact wp_move_assign hsub hP fun _ _ hP => hJ (inst, ()) _ hP
        · simp only [hgeP, Bool.false_eq_true, ↓reduceIte] at hP; ctrye hsub hP s (cql hsub hP)
          let errS e := cDec Γc rt s (errL e t)
          let afterPos := cMkLocFor Γc self t errS fun loc => cGet Γc t 2#32 fun body =>
            cInst1 Γc rt body loc (fun e => cDecs Γc rt [loc, s] (errL e t)) fun inst =>
            cDecs Γc rt [t, loc, s] <|
              lkAddIndChkCtorsPiLoop Γc rt self idx errL donePi np inst (i + 1#64)
          let afterImp := mRd32 (self + 88#64) fun iu m3 =>
            if iu = 0#32 then cWrapRc Γc "lk_ind_check_positivity" t2 (self, dom, ())
              errS afterPos m3 else afterPos m3
          refine wp_join_group (fun _ mA => afterImp mA) (fun _ _ _ hA => ?_) (fun _ hJA => ?_)
          · dsimp only [Blocks.get, afterImp] at hA ⊢
            refine wp_join_group (fun _ mB => afterPos mB) (fun _ _ _ hB => ?_) (fun _ hJB => ?_)
            · dsimp only [Blocks.get, afterPos] at hB ⊢
              cadopt_l hsub hB loc; cstep1 hsub hB body; cadopt_l hsub hB inst
              dsimp only [cDecs] at hB; refine wp_move_assign hsub hB fun _ _ hB => ?_
              cdecs hsub hB; exact hJ (inst, ()) _ hB
            · refine wp_mRd32_off hA fun iu hA => wp_cmp_eq32 (fun hiu => ?_) (fun hiuN => ?_)
              · rw [ite_eq_left (by simpa using hiu)] at hA
                refine wp_wrap_rc hsub hA (fun _ _ _ _ h => wp_jnz_f rfl (by cql hsub h))
                  (fun _ _ h => wp_jnz_t rfl (hJB () _ h))
              · rw [ite_eq_right (by simpa using hiuN)] at hA; exact hJB () _ hA
          · refine wp_mRd32_off hP fun imp hP => wp_cmp_eq32 (fun himp => ?_) (fun himpN => ?_)
            · rw [ite_eq_left (by simpa using himp)] at hP; cmrd hP pool3; cmrd hP rLvl
              cstep1 hsub hP sLvl; cstep1 hsub hP geq
              refine wp_cmp_eq32 (fun h2 => ?_) (fun hne2 => ?_)
              · rw [ite_eq_left (by simpa using h2)] at hP; cql hsub hP
              rw [ite_eq_right (by simpa using hne2)] at hP
              refine wp_cmp_eq32 (fun h0 => ?_) (fun hne0 => ?_)
              · rw [ite_eq_left (by simpa using h0)] at hP; cql hsub hP
              rw [ite_eq_right (by simpa using hne0)] at hP; exact hJA () _ hP
            · rw [ite_eq_right (by simpa using himpN)] at hP; exact hJA () _ hP
      · rw [ite_eq_left (by simpa using hne7)] at hP; ctrye_t hsub hP okRet (cql hsub hP)
        cases okRet
        · simp only [↓reduceIte] at hP; exact wp_jnz_f rfl (by cql hsub hP)
        simp only [Bool.true_eq_false, ↓reduceIte] at hP; refine wp_jnz_t rfl ?_
        cdecs hsub hP; clctx_out hsub hP; cstep1 hsub hP csNxt; cdecs hsub hP; exact ihC csNxt _ hP
    · refine wp_jnz_f rfl ?_; rw [ite_eq_left hnil] at hC
      refine wp_add64 ?_; cdecs hsub hC; exact ihI (idx + 1#64) _ hC
  · rw [ite_eq_left hge] at hI; cdecs hsub hI; exact hI

/-! ## 5. `lean__add_inductive_fn__check_recursors` FrameCalc WP -/
@[expose] def lkAddIndChkRecPiLoop (Γc : Env) (rt self bu : BitVec 64)
    (onErr : BitVec 32 → BitVec 64 → Mem 64 → Prop) (onDone : BitVec 64 → Mem 64 → Prop) :
    Nat → BitVec 64 → BitVec 64 → Mem 64 → Prop
  | 0, _, _, _ => False
  | n + 1, t, i, m =>
    (cTag Γc t fun tag m0 =>
      if tag ≠ 7#32 then onDone t m0
      else
        (mRd64 (self + 80#64) fun nparams m1 =>
          if i.ult nparams = true then
            (cGet Γc t 2#32 fun body => mParamAt self i fun pI =>
            cInst1 Γc rt body pI (fun e => onErr e t) fun nxt =>
            cDec Γc rt t <| lkAddIndChkRecPiLoop Γc rt self bu onErr onDone n nxt (i + 1#64)) m1
          else
            (cMkLocFor Γc self t (fun e => onErr e t) fun l =>
            cPushOwn Γc rt bu l (fun e => cDec Γc rt 1#64 (onErr e t)) <|
            cGet Γc t 2#32 fun body => cInst1 Γc rt body l (fun e => cDec Γc rt 1#64 (onErr e t))
            fun nxt => cDecs Γc rt [t, 1#64] <|
              lkAddIndChkRecPiLoop Γc rt self bu onErr onDone n nxt (i + 1#64)) m1) m0) m
@[expose] def lkAddIndChkRecCtorTail (Γc : Env) (rt self recPre cnm bu tEnd cs : BitVec 64)
    (errL : BitVec 32 → Mem 64 → Prop) (onNext : BitVec 64 → Mem 64 → Prop) : Mem 64 → Prop :=
  cNewVec Γc rt errL fun itIdxs => let errI e := cVecDel Γc rt itIdxs (errL e)
  cGetIdxs Γc rt self tEnd itIdxs (fun ce => errI (if ce = 13#32 then 15#32 else ce)) fun _ =>
  mRd64 (self + 104#64) fun lv1 => cInc Γc lv1 <| cInc Γc cnm <| mRd64 (self + 104#64) fun lv2 =>
  cMkConst Γc rt cnm lv2 errI fun intro0 =>
  mVecSzDOff self 192#64 200#64 fun pSz pD =>
  cAppN Γc rt intro0 pSz pD (fun e => cDec Γc rt 1#64 (errI e)) fun intro1 =>
  cAppVecN Γc rt intro1 bu (fun e => cDecs Γc rt [1#64, 1#64] (errI e)) fun intro =>
  cAppVecB Γc rt recPre itIdxs (fun e => cDecs Γc rt [intro, 1#64, 1#64] (errI e)) fun lhs0 =>
  cMkApp Γc rt lhs0 intro (fun e => cDecs Γc rt [1#64, 1#64, 1#64, 1#64] (errI e)) fun lhs =>
  let clL k := cDecs Γc rt [lhs, 1#64, 1#64, 1#64, 1#64] k
  cInfer Γc rt self lhs (fun _ => clL (errI 15#32)) fun expTy =>
  cWhnf Γc rt self lhs (fun _ => cDec Γc rt expTy (clL (errI 15#32))) fun reduct =>
  cInfer Γc rt self reduct (fun _ => cDecs Γc rt [reduct, expTy] (clL (errI 15#32))) fun actTy =>
  cDefEq Γc rt self actTy expTy (fun _ => cDecs Γc rt [actTy, reduct, expTy] (clL (errI 15#32)))
  fun eq m1 =>
    if eq = false then cDecs Γc rt [actTy, reduct, expTy] (clL (errI 15#32)) m1
    else (cListTail Γc cs fun csNxt =>
      cDecs Γc rt [actTy, reduct, expTy, lhs, 1#64, 1#64, 1#64, 1#64] <|
        cVecDel Γc rt itIdxs (onNext csNxt)) m1
@[expose] def lkAddIndChkRecCtorLoop (Γc : Env) (rt self recPre : BitVec 64)
    (onErr : BitVec 32 → Mem 64 → Prop) (onDone : Mem 64 → Prop) :
    Nat → BitVec 64 → Mem 64 → Prop
  | 0, _, _ => False
  | n + 1, cs, m =>
    if cs = 0#64 ∨ (cs &&& 1#64) ≠ 0#64 then onDone m
    else
      (cListHead Γc cs fun cnstr => cCtorName Γc cnstr fun cnm =>
      mLctxEnter Γc (self + 48#64) fun sh sn =>
      let errG e := mLctxExit Γc rt (self + 48#64) sh sn (onErr e)
      cNewVec Γc rt errG fun bu => let errB e := cVecDel Γc rt bu (errG e)
      cCtorType Γc cnstr fun cty => cInc Γc cty fun m1 =>
        ∃ np : Nat, lkAddIndChkRecPiLoop Γc rt self bu (fun e tCur => cDec Γc rt tCur (errB e))
          (fun tEnd => lkAddIndChkRecCtorTail Γc rt self recPre cnm bu tEnd cs
            (fun e => cDec Γc rt tEnd (errB e)) (fun csNxt => cDec Γc rt tEnd <|
              cVecDel Γc rt bu <| mLctxExit Γc rt (self + 48#64) sh sn <|
              lkAddIndChkRecCtorLoop Γc rt self recPre onErr onDone n csNxt)) np cty 0#64 m1) m
@[expose] def lkAddIndChkRecIndLoop (Γc : Env) (rt self cs minors recLps recLvls : BitVec 64)
    (Q : Post tExpV) : Nat → BitVec 64 → Mem 64 → Prop
  | 0, _, _ => False
  | n + 1, dIdx, m =>
    let exitOut (ok : Bool) (e : BitVec 32) :=
      cDecs Γc rt [recLvls, recLps] <| cVecDel Γc rt minors <|
        cVecDel Γc rt cs fun m' => Q (ok, e, ()) m'
    (mRd64 (self + 176#64) fun sz m0 =>
      if dIdx.ult sz = false then exitOut true 0#32 m0
      else
        (mIndAt self dIdx fun it => cIndName Γc it fun inm =>
        cMkRecNm Γc rt inm (exitOut false) fun rnm =>
        let errR e := cDec Γc rt rnm (exitOut false e)
        mRd64 (self + 8#64) fun pool => mRd64 (self + 16#64) fun env =>
        cCall1 Γc "lk_env_find_rt" t4 i64 (rt, pool, env, rnm, ()) fun recCi m1 =>
          if recCi = 0#64 then errR 15#32 m1
          else
            (cCall1 Γc "lk_cinfo_type" t1 i64 (recCi, ()) fun rty =>
            cTryE Γc "lean__add_inductive_fn__tc_check" t4 (rt, self, rty, recLps, ())
              (fun _ => errR 15#32) fun chkV =>
            let errC e := cDec Γc rt chkV (errR e)
            cInc Γc rnm <| cInc Γc recLvls <| cMkConst Γc rt rnm recLvls errC fun rp0 =>
            mVecSzDOff self 192#64 200#64 fun pSz pD =>
            cAppN Γc rt rp0 pSz pD (fun e => cDec Γc rt 1#64 (errC e)) fun rp1 =>
            cAppVecN Γc rt rp1 cs (fun e => cDecs Γc rt [1#64, 1#64] (errC e)) fun rp2 =>
            cAppVecN Γc rt rp2 minors
              (fun e => cDecs Γc rt [1#64, 1#64, 1#64] (errC e)) fun recPre =>
            let clP k := cDecs Γc rt [recPre, 1#64, 1#64, 1#64, chkV, rnm] k
            cIndCtors Γc it fun cs0 m2 =>
              ∃ nc : Nat, lkAddIndChkRecCtorLoop Γc rt self recPre (fun e => clP (exitOut false e))
                (clP (lkAddIndChkRecIndLoop Γc rt self cs minors recLps recLvls Q n (dIdx + 1#64)))
                nc cs0 m2) m1) m0) m
@[expose] def lkAddIndChkRecsSpec (Γc : Env) : Spec t2 tExpV :=
  fun (rt, self, ()) m Q _ =>
    (cNewVec Γc rt (fun e m' => Q (false, e, ()) m') fun cs =>
    cNewVec Γc rt (fun e => cVecDel Γc rt cs fun m' => Q (false, e, ()) m') fun minors =>
    let cl2 e := cVecDel Γc rt minors <| cVecDel Γc rt cs fun m' => Q (false, e, ()) m'
    cTryV Γc "lean__add_inductive_fn__collect_Cs" t3 (rt, self, cs, ()) cl2 <|
    cTryV Γc "lean__add_inductive_fn__collect_minor_premises" t3 (rt, self, minors, ()) cl2 <|
    cAdopt Γc "lk_ind_get_rec_lparams" t1 (self, ()) cl2 fun recLps =>
    cAdopt Γc "lk_ind_get_rec_levels" t1 (self, ()) (fun e => cDec Γc rt recLps (cl2 e))
    fun recLvls m1 =>
      ∃ n : Nat, lkAddIndChkRecIndLoop Γc rt self cs minors recLps recLvls Q n 0#64 m1) m
set_option maxRecDepth 4096 in
theorem lean__add_inductive_fn__check_recursors_wp (Γ Γc : Env) (hsub : EnvSub Γc Γ) :
    ∀ xs m Q X, lkAddIndChkRecsSpec Γc xs m Q X →
      Func.wp Γ lean__add_inductive_fn__check_recursors.body xs m Q X := by
  dsimp [lean__add_inductive_fn__check_recursors]; rintro ⟨rt, self, ⟨⟩⟩ m Q X h
  unfold Func.wp lean__add_inductive_fn__check_recursors_body; dsimp only [lkAddIndChkRecsSpec] at h
  calloc hsub h cs; calloc hsub h minors
  ctryv hsub h (cdecs hsub h; exact h); ctryv hsub h (cdecs hsub h; exact h)
  cadopt hsub h recLps; cadopt hsub h recLvls
  refine wp_while1 h (fun _ _ h => h) fun _ ni dIdx _ hI ihI => ?_
  dsimp only [Blocks.get, lkAddIndChkRecIndLoop] at hI ⊢
  cmrd hI sz; refine wp_cmp_ult64 (fun hlt => ?_) (fun hge => ?_)
  · simp only [hlt, Bool.true_eq_false, ↓reduceIte] at hI
    cmarr hI it; cstep1 hsub hI inm; cadopt hsub hI rnm; cmrd hI pool; cmrd hI env
    cstep1 hsub hI recCi; refine wp_cmp_eq64 (fun hnull => ?_) (fun hnn => ?_)
    · rw [ite_eq_left (by simpa using hnull)] at hI; cdecs hsub hI; exact hI
    rw [ite_eq_right (by simpa using hnn)] at hI; cstep1 hsub hI rty
    refine wp_cCall hsub hI ?_; clear hI; rintro ⟨okCk, chkV, _, ⟨⟩⟩ _ hI; cases okCk
    · simp only [↓reduceIte] at hI; exact wp_jnz_err rfl rfl fun _ => by cdecs hsub hI; exact hI
    simp only [Bool.true_eq_false, ↓reduceIte] at hI; refine wp_jnz_t rfl ?_
    cstep0 hsub hI; cstep0 hsub hI; cadopt_chk hsub hI rp0; cmvec_o hI pSz pD
    cadopt_chk hsub hI rp1; cmvec hI cSz cD; cadopt_chk hsub hI rp2; cmvec hI mSz mD
    cadopt_chk hsub hI recPre; cstep1 hsub hI cs0
    refine wp_while1 hI (fun _ _ h => h) fun _ nc csCur _ hC ihC => ?_
    dsimp only [Blocks.get, lkAddIndChkRecCtorLoop] at hC ⊢
    refine wp_is_cons (fun _ hne ha => ?_) (fun _ hnil => ?_)
    · refine wp_jnz_t rfl ?_
      rw [ite_eq_right (by rintro (h0 | ha'); exact hne h0; exact ha' ha)] at hC
      cstep1 hsub hC cnstr; cstep1 hsub hC cnm
      refine wp_add64 <| wp_lctx_enter hsub hC fun sh sn _ hC => ?_
      calq hsub hC bu (cqkl hsub hC); cstep1 hsub hC cty; cstep0 hsub hC
      refine wp_while2 hC (fun _ _ _ h => h) fun _ np t i _ hP ihP => ?_
      dsimp only [Blocks.get, lkAddIndChkRecPiLoop] at hP ⊢
      cstep1 hsub hP tag; refine wp_cmp_eq32 (fun ht7 => ?_) (fun hne7 => ?_)
      · rw [ite_eq_right (by simpa using ht7)] at hP
        let exitOut ok e := cDecs Γc rt [recLvls, recLps] <| cVecDel Γc rt minors <|
          cVecDel Γc rt cs fun m' => Q (ok, e, ()) m'
        let clP k := cDecs Γc rt [recPre, 1#64, 1#64, 1#64, chkV, rnm] k
        let errB e :=
          cVecDel Γc rt bu <| mLctxExit Γc rt (self + 48#64) sh sn (clP (exitOut false e))
        let donePi tEnd := lkAddIndChkRecCtorTail Γc rt self recPre cnm bu tEnd csCur
          (fun e => cDec Γc rt tEnd (errB e)) (fun csNxt => cDec Γc rt tEnd <| cVecDel Γc rt bu <|
            mLctxExit Γc rt (self + 48#64) sh sn <| lkAddIndChkRecCtorLoop Γc rt self recPre
              (fun e => clP (exitOut false e)) (clP (lkAddIndChkRecIndLoop Γc rt self cs minors
                recLps recLvls Q ni (dIdx + 1#64))) nc csNxt)
        refine wp_join_group (fun (tNxt, ()) mJ => lkAddIndChkRecPiLoop Γc rt self bu
            (fun e tCur => cDec Γc rt tCur (errB e)) donePi np tNxt (i + 1#64) mJ)
          (fun _ ⟨tNxt, ⟨⟩⟩ _ hJ => by
            dsimp only [Blocks.get]; exact wp_add64 (ihP tNxt (i + 1#64) _ hJ)) (fun _ hJ => ?_)
        cmrd hP nparams; refine wp_cmp_ult64 (fun hltP => ?_) (fun hgeP => ?_)
        · simp only [hltP, ↓reduceIte] at hP; cstep1 hsub hP body; cmarr hP pI2
          cadopt_chkl hsub hP nxt; exact wp_move_assign hsub hP fun _ _ hP => hJ (nxt, ()) _ hP
        · simp only [hgeP, Bool.false_eq_true, ↓reduceIte] at hP
          cadopt_chkl hsub hP l; cpsq hsub hP (cqkl hsub hP); cstep1 hsub hP body
          cadopt_chkl hsub hP nxt; dsimp only [cDecs] at hP
          refine wp_move_assign hsub hP fun _ _ hP => ?_; cdecs hsub hP; exact hJ (nxt, ()) _ hP
      · rw [ite_eq_left (by simpa using hne7)] at hP; dsimp only [lkAddIndChkRecCtorTail] at hP
        calq hsub hP itIdxs (cqkl hsub hP); ctrye_tern hsub hP gIdx (cqkl hsub hP)
        cmrd hP lv1; cstep0 hsub hP; cstep0 hsub hP; cmrd hP lv2; cadopt_chkl hsub hP intro0
        cmvec_o hP pSz2 pD2; cadopt_chkl hsub hP intro1; cmvec hP buSz buD
        cadopt_chkl hsub hP intro; cmvec hP iiSz iiD; cadopt_chkl hsub hP lhs0
        cadopt_chkl hsub hP lhs; ctrye hsub hP expTy (cqkl hsub hP)
        ctrye hsub hP reduct (cqkl hsub hP); ctrye hsub hP actTy (cqkl hsub hP)
        cstepB hsub hP okEq eq eEq
        let exitOut ok e := cDecs Γc rt [recLvls, recLps] <| cVecDel Γc rt minors <|
          cVecDel Γc rt cs fun m' => Q (ok, e, ()) m'
        let clP k := cDecs Γc rt [recPre, 1#64, 1#64, 1#64, chkV, rnm] k
        let errB e :=
          cVecDel Γc rt bu <| mLctxExit Γc rt (self + 48#64) sh sn (clP (exitOut false e))
        refine wp_join_group (fun _ m' => cDecs Γc rt [actTy, reduct, expTy, lhs, 1#64, 1#64,
            1#64, 1#64] (cVecDel Γc rt itIdxs (cDec Γc rt t (errB 15#32))) m')
          (fun _ _ _ hE => by dsimp only [Blocks.get]; cqkl hsub hE)
          (fun _ hJ => by
            cases okEq
            · simp only [↓reduceIte] at hP; exact wp_jnz_f rfl (hJ () _ hP)
            simp only [Bool.true_eq_false, ↓reduceIte] at hP; refine wp_jnz_t rfl ?_; cases eq
            · simp only [↓reduceIte] at hP; exact wp_jnz_f rfl (hJ () _ hP)
            simp only [Bool.true_eq_false, ↓reduceIte] at hP; refine wp_jnz_t rfl ?_
            cstep1 hsub hP csNxt; cdecs hsub hP; clctx_out hsub hP; exact ihC csNxt _ hP)
    · refine wp_jnz_f rfl ?_; rw [ite_eq_left hnil] at hC
      refine wp_add64 ?_; cdecs hsub hC; refine wp_exp_dtor_t hsub rfl hC fun _ _ hC => ?_
      cdecs hsub hC; exact ihI (dIdx + 1#64) _ hC
  · rw [ite_eq_left hge] at hI; cdecs hsub hI; exact hI

/-! ## 6. Shared Recursor Sub-Loops & `lean__add_inductive_fn__mk_rec_rules` WP -/
@[expose] def lkAddIndRecPiLoop (Γc : Env) (rt self bu uVec : BitVec 64)
    (onErr : BitVec 32 → BitVec 64 → Mem 64 → Prop) (onDone : BitVec 64 → Mem 64 → Prop) :
    Nat → BitVec 64 → BitVec 64 → Mem 64 → Prop
  | 0, _, _, _ => False
  | n + 1, t, i, m =>
    (cTag Γc t fun tag m0 =>
      if tag ≠ 7#32 then onDone t m0
      else
        (mRd64 (self + 80#64) fun nparams m1 =>
          if i.ult nparams = true then
            (cGet Γc t 2#32 fun body => mParamAt self i fun pI =>
            cInst1 Γc rt body pI (fun e => onErr e t) fun nxt =>
            cDec Γc rt t <| lkAddIndRecPiLoop Γc rt self bu uVec onErr onDone n nxt (i + 1#64)) m1
          else
            (cMkLocFor Γc self t (fun e => onErr e t) fun l =>
            let errL e := cDec Γc rt 1#64 (onErr e t)
            cPushOwn Γc rt bu l errL <| cGet Γc t 1#32 fun dom =>
            cTryOU Γc "lean__add_inductive_fn__is_rec_argument" t3 (rt, self, dom, ()) errL
            fun hv _ m2 =>
              let afterPush := cGet Γc t 2#32 fun body => cInst1 Γc rt body l errL fun nxt =>
                cDecs Γc rt [t, 1#64] <|
                  lkAddIndRecPiLoop Γc rt self bu uVec onErr onDone n nxt (i + 1#64)
              if hv = true then cPushBor Γc rt uVec l errL afterPush m2 else afterPush m2) m1) m0) m
@[expose] def lkAddIndRecXsLoop (Γc : Env) (rt self xs : BitVec 64)
    (onErr : BitVec 32 → BitVec 64 → Mem 64 → Prop) (onDone : BitVec 64 → Mem 64 → Prop) :
    Nat → BitVec 64 → Mem 64 → Prop
  | 0, _, _ => False
  | n + 1, uTy, m =>
    (cTag Γc uTy fun tag m0 =>
      if tag ≠ 7#32 then onDone uTy m0
      else
        (cMkLocFor Γc self uTy (fun e => onErr e uTy) fun x =>
        let errX e := cDec Γc rt 1#64 (onErr e uTy)
        cPushOwn Γc rt xs x errX <| cGet Γc uTy 2#32 fun body =>
        cInst1 Γc rt body x errX fun inst =>
        cWhnf Γc rt self inst (fun e => cDec Γc rt inst (errX e)) fun nw =>
        cDecs Γc rt [uTy, inst, 1#64] <| lkAddIndRecXsLoop Γc rt self xs onErr onDone n nw) m0) m
@[expose] def lkAddIndRecUiLoop (G : Env) (rt self uVec : BitVec 64)
    (errG : BitVec 32 → Mem 64 → Prop)
    (onItem : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 →
      (Mem 64 → Prop) → Mem 64 → Prop)
    (onDone : Mem 64 → Prop) : Nat → BitVec 64 → Mem 64 → Prop
  | 0, _, _ => False
  | n + 1, ui, m =>
    (mRd64 (uVec + 8#64) fun uSz m0 => if ui.ult uSz = false then onDone m0 else
      (mRd64 uVec fun uD => mRd64 (uD + ui * 8#64) fun uiObj =>
      cInfer G rt self uiObj errG fun uInf =>
      cWhnf G rt self uInf (fun e => cDec G rt uInf (errG e)) fun uTy0 =>
      mLctxEnter G (self + 48#64) fun xsh xsn =>
      let errX0 e uCur :=
        mLctxExit G rt (self + 48#64) xsh xsn <| cDecs G rt [1#64, uCur, uInf] (errG e)
      cNewVec G rt (fun e => errX0 e uTy0) fun xs m1 =>
        ∃ nx : Nat, lkAddIndRecXsLoop G rt self xs (fun e uCur => cVecDel G rt xs (errX0 e uCur))
          (fun uTy => onItem uiObj xs xsh xsn uInf uTy
            (lkAddIndRecUiLoop G rt self uVec errG onItem onDone n (ui + 1#64))) nx uTy0 m1) m0) m
@[expose] def lkAddIndRecCtorEnter (G : Env) (rt self cs : BitVec 64)
    (exitErr : BitVec 32 → Mem 64 → Prop)
    (kAfterPi : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 →
      BitVec 64 → Mem 64 → Prop) : Mem 64 → Prop :=
  cListHead G cs fun cnstr => cCtorName G cnstr fun cnm =>
  mLctxEnter G (self + 48#64) fun sh sn =>
  let errG0 e := mLctxExit G rt (self + 48#64) sh sn <| cDec G rt 1#64 (exitErr e)
  cNewVec G rt errG0 fun bu => let errB e := cVecDel G rt bu (errG0 e)
  cNewVec G rt errB fun uVec => let errU e := cVecDel G rt uVec (errB e)
  cNewVec G rt errU fun vVec => let errV e := cVecDel G rt vVec (errU e)
  cCtorType G cnstr fun cty => cInc G cty fun m1 =>
    ∃ np : Nat, lkAddIndRecPiLoop G rt self bu uVec (fun e tCur => cDec G rt tCur (errV e))
      (fun tEnd => kAfterPi cnm sh sn bu uVec vVec tEnd) np cty 0#64 m1
@[expose] def lkAddIndMkRecRulesAfterXs (Γc : Env)
    (rt self csVec minors recLvls vVec uiObj xs xsh xsn uInf uTy : BitVec 64)
    (errG : BitVec 32 → Mem 64 → Prop) (kNext : Mem 64 → Prop) : Mem 64 → Prop :=
  let errXs e := cVecDel Γc rt xs <| mLctxExit Γc rt (self + 48#64) xsh xsn <|
    cDecs Γc rt [1#64, uTy, uInf] (errG e)
  cNewVec Γc rt errXs fun uIdxs => let errU e := cVecDel Γc rt uIdxs (errXs e)
  cGetIdxs Γc rt self uTy uIdxs (fun ue => errU (if ue = 13#32 then 14#32 else ue)) fun uItIdx =>
  mIndAt self uItIdx fun uIt => cIndName Γc uIt fun uNm =>
  cMkRecNm Γc rt uNm errU fun rnm => cInc Γc recLvls <|
  cMkConst Γc rt rnm recLvls (fun e => cDec Γc rt 1#64 (errU e)) fun r0 =>
  mVecSzDOff self 192#64 200#64 fun pSz pD =>
  cAppN Γc rt r0 pSz pD (fun e => cDecs Γc rt [1#64, 1#64] (errU e)) fun r1 =>
  cAppVecN Γc rt r1 csVec (fun e => cDecs Γc rt [1#64, 1#64, 1#64] (errU e)) fun r2 =>
  cAppVecN Γc rt r2 minors (fun e => cDecs Γc rt [1#64, 1#64, 1#64, 1#64] (errU e)) fun r3 =>
  cAppVecN Γc rt r3 uIdxs (fun e => cDecs Γc rt [1#64, 1#64, 1#64, 1#64, 1#64] (errU e)) fun rapp =>
  cAppVecB Γc rt uiObj xs
    (fun e => cDecs Γc rt [rapp, 1#64, 1#64, 1#64, 1#64, 1#64] (errU e)) fun uApp =>
  cMkApp Γc rt rapp uApp
    (fun e => cDecs Γc rt [1#64, 1#64, 1#64, 1#64, 1#64, 1#64, 1#64] (errU e)) fun rappFull =>
  cLamVec Γc rt self xs rappFull
    (fun e => cDecs Γc rt [rappFull, 1#64, 1#64, 1#64, 1#64, 1#64, 1#64, 1#64] (errU e)) fun vLam =>
  cDecs Γc rt [1#64, rappFull, 1#64, 1#64, 1#64, 1#64, 1#64, 1#64, 1#64] <|
  cVecDel Γc rt uIdxs <| cVecDel Γc rt xs <| mLctxExit Γc rt (self + 48#64) xsh xsn <|
  cPushOwn Γc rt vVec vLam (fun e => cDecs Γc rt [1#64, uTy, uInf] (errG e)) <|
  cDecs Γc rt [1#64, uTy, uInf] kNext
@[expose] def lkAddIndMkRecRulesAfterUi (Γc : Env)
    (rt self csVec minors midxP rules cnm sh sn bu uVec vVec tEnd nfields cs : BitVec 64)
    (exitErr : BitVec 32 → Mem 64 → Prop) (kNext : BitVec 64 → Mem 64 → Prop) : Mem 64 → Prop :=
  let errT e := cDec Γc rt tEnd <| cVecDel Γc rt vVec <| cVecDel Γc rt uVec <|
    cVecDel Γc rt bu <| mLctxExit Γc rt (self + 48#64) sh sn <| cDec Γc rt 1#64 (exitErr e)
  mRd64 minors fun miD => mRd64 midxP fun midx => mRd64 (miD + midx * 8#64) fun mEl =>
  cAppVecB Γc rt mEl bu errT fun e0 =>
  cAppVecN Γc rt e0 vVec (fun e => cDec Γc rt 1#64 (errT e)) fun eApp =>
  cLamVec Γc rt self bu eApp (fun e => cDecs Γc rt [eApp, 1#64] (errT e)) fun l1 =>
  cLamVec Γc rt self minors l1 (fun e => cDecs Γc rt [l1, eApp, 1#64] (errT e)) fun l2 =>
  cLamVec Γc rt self csVec l2 (fun e => cDecs Γc rt [l2, l1, eApp, 1#64] (errT e)) fun l3 =>
  mVecSzDOff self 192#64 200#64 fun pSz2 pD2 =>
  cMkLam Γc rt self pSz2 pD2 l3 (fun e => cDecs Γc rt [l3, l2, l1, eApp, 1#64] (errT e))
  fun compRhs =>
  cDecs Γc rt [1#64, l3, l2, l1, eApp, 1#64, tEnd] <| cVecDel Γc rt vVec <| cVecDel Γc rt uVec <|
  cVecDel Γc rt bu <| mLctxExit Γc rt (self + 48#64) sh sn <|
  cInc Γc cnm <| cBox Γc nfields fun nfB =>
  cAdopt Γc "lk_rec_rule_mk" t4 (rt, cnm, nfB, compRhs, ())
    (fun e => cDec Γc rt 1#64 (exitErr e)) fun rule =>
  cPushOwn Γc rt rules rule (fun e => cDecs Γc rt [1#64, 1#64] (exitErr e)) <|
  mRd64 midxP fun midx2 => mWr64 midxP (midx2 + 1#64) <|
  cListTail Γc cs fun csNxt => cDecs Γc rt [1#64, 1#64] (kNext csNxt)
@[expose] def lkAddIndMkRecRulesLoop (Γc : Env)
    (rt self csVec minors midxP recLvls rules : BitVec 64) (Q : Post tExpE) :
    Nat → BitVec 64 → Mem 64 → Prop
  | 0, _, _ => False
  | n + 1, cs, m =>
    let exitErr e := cVecDel Γc rt rules <| cDec Γc rt recLvls fun m' => Q (false, 0#64, e, ()) m'
    if cs = 0#64 ∨ (cs &&& 1#64) ≠ 0#64 then
      (mRd64 rules fun rD => mRd64 (rules + 8#64) fun rSz =>
      cAdopt Γc "lk_ind_vec_to_list" t3 (rt, rD, rSz, ()) exitErr fun raw =>
        cVecDel Γc rt rules <| cDec Γc rt recLvls fun m' => Q (true, raw, 0#32, ()) m') m
    else lkAddIndRecCtorEnter Γc rt self cs exitErr (fun cnm sh sn bu uVec vVec tEnd =>
      let errT e := cDec Γc rt tEnd <| cVecDel Γc rt vVec <| cVecDel Γc rt uVec <|
        cVecDel Γc rt bu <| mLctxExit Γc rt (self + 48#64) sh sn <| cDec Γc rt 1#64 (exitErr e)
      mRd64 (bu + 8#64) fun nfields m2 =>
        ∃ nu : Nat, lkAddIndRecUiLoop Γc rt self uVec errT
          (fun uiObj xs xsh xsn uInf uTy kNext => lkAddIndMkRecRulesAfterXs Γc rt self csVec minors
            recLvls vVec uiObj xs xsh xsn uInf uTy errT kNext)
          (lkAddIndMkRecRulesAfterUi Γc rt self csVec minors midxP rules cnm sh sn bu uVec vVec
            tEnd nfields cs exitErr
            (lkAddIndMkRecRulesLoop Γc rt self csVec minors midxP recLvls rules Q n)) nu 0#64 m2) m
@[expose] def lkAddIndMkRecRulesSpec (Γc : Env) : Spec t6 tExpE :=
  fun (rt, self, dIdx, csVec, minors, midxP, ()) m Q _ =>
    (mRd32 (self + 268#64) fun mle m0 =>
      if mle = 0#32 then
        cCall1 Γc "lk_list_nil" [] i64 () (fun nil m1 => Q (true, nil, 0#32, ()) m1) m0
      else
        (cAdopt Γc "lk_ind_get_rec_levels" t1 (self, ())
          (fun e m' => Q (false, 0#64, e, ()) m') fun recLvls =>
        cNewVec Γc rt (fun e => cDec Γc rt recLvls fun m' => Q (false, 0#64, e, ()) m') fun rules =>
        mIndAt self dIdx fun it => cIndCtors Γc it fun cs0 m1 =>
          ∃ n : Nat, lkAddIndMkRecRulesLoop Γc rt self csVec minors midxP recLvls rules Q n cs0 m1)
          m0) m
set_option maxRecDepth 4096 in
theorem lean__add_inductive_fn__mk_rec_rules_wp (Γ Γc : Env) (hsub : EnvSub Γc Γ) :
    ∀ xs m Q X, lkAddIndMkRecRulesSpec Γc xs m Q X →
      Func.wp Γ lean__add_inductive_fn__mk_rec_rules.body xs m Q X := by
  dsimp [lean__add_inductive_fn__mk_rec_rules]
  rintro ⟨rt, self, dIdx, csVec, minors, midxP, ⟨⟩⟩ m Q X h
  unfold Func.wp lean__add_inductive_fn__mk_rec_rules_body; dsimp only [lkAddIndMkRecRulesSpec] at h
  refine wp_mRd32_off h fun mle h => wp_cmp_eq32 (fun h0 => ?_) (fun hne => ?_)
  · rw [ite_eq_left (by simpa using h0)] at h; cstep1 hsub h nil; exact h
  rw [ite_eq_right (by simpa using hne)] at h; cadopt hsub h recLvls; calloc hsub h rules
  cmarr h it; cstep1 hsub h cs0
  refine wp_while1 h (fun _ _ h => h) fun _ nc cs _ hC ihC => ?_
  dsimp only [Blocks.get, lkAddIndMkRecRulesLoop] at hC ⊢
  refine wp_is_cons (fun _ hne ha => ?_) (fun _ hnil => ?_)
  · refine wp_jnz_t rfl ?_
    rw [ite_eq_right (by rintro (h0 | ha'); exact hne h0; exact ha' ha)] at hC
    dsimp only [lkAddIndRecCtorEnter] at hC
    cstep1 hsub hC cnstr; cstep1 hsub hC cnm
    refine wp_add64 <| wp_lctx_enter hsub hC fun sh sn _ hC => ?_
    calloc_l hsub hC bu; calloc_l hsub hC uVec; calloc_l hsub hC vVec
    cstep1 hsub hC cty; cstep0 hsub hC
    let exitErr e := cVecDel Γc rt rules <| cDec Γc rt recLvls fun m' => Q (false, 0#64, e, ()) m'
    let errV e := cVecDel Γc rt vVec <| cVecDel Γc rt uVec <| cVecDel Γc rt bu <|
      mLctxExit Γc rt (self + 48#64) sh sn <| cDec Γc rt 1#64 (exitErr e)
    let afterPi tEnd := mRd64 (bu + 8#64) fun nfields m2 =>
      ∃ nu : Nat, lkAddIndRecUiLoop Γc rt self uVec (fun e => cDec Γc rt tEnd (errV e))
        (fun uiObj xs xsh xsn uInf uTy kNext => lkAddIndMkRecRulesAfterXs Γc rt self csVec minors
          recLvls vVec uiObj xs xsh xsn uInf uTy (fun e => cDec Γc rt tEnd (errV e)) kNext)
        (lkAddIndMkRecRulesAfterUi Γc rt self csVec minors midxP rules cnm sh sn bu uVec vVec tEnd
          nfields cs exitErr
          (lkAddIndMkRecRulesLoop Γc rt self csVec minors midxP recLvls rules Q nc)) nu 0#64 m2
    refine wp_while2 hC (fun _ _ _ h => h) fun _ np t i _ hP ihP => ?_
    dsimp only [Blocks.get, lkAddIndRecPiLoop] at hP ⊢
    cstep1 hsub hP tag; refine wp_cmp_eq32 (fun ht7 => ?_) (fun hne7 => ?_)
    · rw [ite_eq_right (by simpa using ht7)] at hP
      refine wp_join_group (fun (tNxt, ()) mJ => lkAddIndRecPiLoop Γc rt self bu uVec
          (fun e tCur => cDec Γc rt tCur (errV e)) afterPi np tNxt (i + 1#64) mJ)
        (fun _ ⟨tNxt, ⟨⟩⟩ _ hJ => by
          dsimp only [Blocks.get]; exact wp_add64 (ihP tNxt (i + 1#64) _ hJ)) (fun _ hJ => ?_)
      cmrd hP nparams; refine wp_cmp_ult64 (fun hltP => ?_) (fun hgeP => ?_)
      · simp only [hltP, ↓reduceIte] at hP; cstep1 hsub hP body; cmarr hP pI; cadopt_l hsub hP nxt
        exact wp_move_assign hsub hP fun _ _ hP => hJ (nxt, ()) _ hP
      · simp only [hgeP, Bool.false_eq_true, ↓reduceIte] at hP
        cpi_rec_ge hsub hP l hJ (cGet Γc t 2#32 fun body =>
          cInst1 Γc rt body l (fun e => cDec Γc rt 1#64 (cDec Γc rt t (errV e))) fun nxt =>
          cDecs Γc rt [t, 1#64] <| lkAddIndRecPiLoop Γc rt self bu uVec
            (fun e tCur => cDec Γc rt tCur (errV e)) afterPi np nxt (i + 1#64))
    · rw [ite_eq_left (by simpa using hne7)] at hP; cmrd hP nfields
      refine wp_while1 hP (fun _ _ h => h) fun _ nu ui _ hU ihU => ?_
      dsimp only [Blocks.get, lkAddIndRecUiLoop] at hU ⊢
      cmrd hU uSz; refine wp_cmp_ult64 (fun hltU => ?_) (fun hgeU => ?_)
      · simp only [hltU, Bool.true_eq_false, ↓reduceIte] at hU; cui_enter hsub hU xsh xsn xs
        refine wp_while1 hU (fun _ _ h => h) fun _ nx uTy _ hX ihX => ?_
        dsimp only [Blocks.get, lkAddIndRecXsLoop] at hX ⊢
        cstep1 hsub hX xtag; refine wp_cmp_eq32 (fun hxt7 => ?_) (fun hxne7 => ?_)
        · rw [ite_eq_right (by simpa using hxt7)] at hX; cxs_step hsub hX ihX
        · rw [ite_eq_left (by simpa using hxne7)] at hX
          dsimp only [lkAddIndMkRecRulesAfterXs] at hX; calloc_l2 hsub hX uIdxs
          ctrye_tern hsub hX uItIdx (cql2 hsub hX); cmarr hX uIt; cstep1 hsub hX uNm
          cadopt_l2 hsub hX rnm; cstep0 hsub hX; cadopt_l2 hsub hX r0; cmvec_o hX pSz pD
          cadopt_l2 hsub hX r1; cmvec hX cSz cD; cadopt_l2 hsub hX r2; cmvec hX mSz mD
          cadopt_l2 hsub hX r3; cmvec hX uiSz uiD; cadopt_l2 hsub hX rapp; cmvec hX xsSz xsD
          cadopt_l2 hsub hX uApp; cadopt_l2 hsub hX rappFull; cmvec hX xsSz2 xsD2
          refine wp_add64 ?_; cmkbind_l2 hsub hX vLam; dsimp only [cDecs] at hX
          refine wp_move_assign hsub hX fun _ _ hX => ?_; cdecs hsub hX; clctx_out hsub hX
          cpush_l hsub hX; refine wp_add64 ?_; cdecs hsub hX; exact ihU (ui + 1#64) _ hX
      · rw [ite_eq_left hgeU] at hU; dsimp only [lkAddIndMkRecRulesAfterUi] at hU
        refine wp_mRd64 hU fun miD hU => wp_mRd64 hU fun midx hU => wp_mRd64_idx hU fun mEl hU => ?_
        cmvec hU buSz buD; cadopt_l hsub hU e0; cmvec hU vSz vD; cadopt_l hsub hU eApp
        cmvec hU buSz2 buD2; refine wp_add64 ?_; cmkbind_l hsub hU l1
        cmvec hU mSz2 mD2; refine wp_add64 ?_; cmkbind_l hsub hU l2
        cmvec hU cSz2 cD2; refine wp_add64 ?_; cmkbind_l hsub hU l3
        cmvec_o hU pSz2 pD2; refine wp_add64 ?_; cmkbind_l hsub hU compRhs; dsimp only [cDecs] at hU
        refine wp_move_assign hsub hU fun _ _ hU => ?_; cdecs hsub hU; clctx_out hsub hU
        cstep0 hsub hU; cstep1 hsub hU nfB; cadopt hsub hU rule; cpush hsub hU
        refine wp_mRd64 hU fun midx2 hU => wp_add64 <| wp_mWr64 hU fun _ hU => ?_
        cstep1 hsub hU csNxt; cdecs hsub hU; exact ihC csNxt _ hU
  · refine wp_jnz_f rfl ?_; rw [ite_eq_left hnil] at hC
    refine wp_mRd64 hC fun rD hC => wp_mRd64_off hC fun rSz hC => ?_
    exact wp_call_adopt hsub hC (fun _ _ h => by cq hsub h) (fun _ _ _ _ h => by cq hsub h)

/-! ## 7. `lean__add_inductive_fn__mk_rec_infos` FrameCalc WP -/
@[expose] def lkAddIndMkRecInfosInit (Γc : Env) (self M : BitVec 64)
    (onDone : Mem 64 → Prop) : Nat → BitVec 64 → Mem 64 → Prop
  | 0, _, _ => False
  | n + 1, k, m =>
    if k.ult M = false then onDone m
    else (mRd64 (self + 152#64) fun r1 => mWr64 (r1 + k * 64#64) 1#64 <|
      mRecWr self k 8#64 1#64 <|
      mRd64 (self + 152#64) fun r3 =>
        cCall0 Γc "lk_ind_objvec_init" t1 (r3 + k * 64#64 + 16#64, ()) <|
      mRd64 (self + 152#64) fun r4 =>
        cCall0 Γc "lk_ind_objvec_init" t1 (r4 + k * 64#64 + 40#64, ()) <|
        lkAddIndMkRecInfosInit Γc self M onDone n (k + 1#64)) m
@[expose] def lkAddIndMkRecInfosP1Pi (Γc : Env) (rt self dIdx : BitVec 64)
    (onErr : BitVec 32 → BitVec 64 → Mem 64 → Prop) (onDone : BitVec 64 → Mem 64 → Prop) :
    Nat → BitVec 64 → BitVec 64 → Mem 64 → Prop
  | 0, _, _, _ => False
  | n + 1, t, i, m =>
    (cTag Γc t fun tag m0 =>
      if tag ≠ 7#32 then onDone t m0
      else
        let stepWhnf t1 := cWhnf Γc rt self t1 (fun e => onErr e t1) fun nw =>
          cDec Γc rt t1 <| lkAddIndMkRecInfosP1Pi Γc rt self dIdx onErr onDone n nw (i + 1#64)
        (mRd64 (self + 80#64) fun nparams m1 =>
          if i.ult nparams = true then
            (cGet Γc t 2#32 fun body => mParamAt self i fun pI =>
            cInst1 Γc rt body pI (fun e => onErr e t) fun nxt => cDec Γc rt t (stepWhnf nxt)) m1
          else
            (cMkLocFor Γc self t (fun e => onErr e t) fun fv =>
            mRd64 (self + 152#64) fun ri =>
            cCall1 Γc "lk_ind_objvec_push_owned" t3 i32 (rt, ri + dIdx * 64#64 + 16#64, fv, ())
            fun rc m2 =>
              if rc = 0#32 then cDec Γc rt 1#64 (onErr 1#32 t) m2
              else (cGet Γc t 2#32 fun body => cInst1 Γc rt body fv
                (fun e => cDec Γc rt 1#64 (onErr e t)) fun nxt =>
                cDecs Γc rt [t, 1#64] (stepWhnf nxt)) m2) m1) m0) m
@[expose] def lkAddIndMkRecInfosP1Tail (Γc : Env) (rt self M nmT nmMot ihStr dIdx tEnd : BitVec 64)
    (Q : Post tExpV) (kNext : Mem 64 → Prop) : Mem 64 → Prop :=
  let exitOut e := cDecs Γc rt [ihStr, nmMot, nmT] fun m' => Q (false, e, ()) m'
  let errT e := cDec Γc rt tEnd (exitOut e)
  mArrAt self 216#64 dIdx fun ic => mVecSzDOff self 192#64 200#64 fun pSz pD =>
  cAppB Γc rt ic pSz pD errT fun mty0 =>
  mRecAt self dIdx 24#64 fun iSz => mRecAt self dIdx 16#64 fun iD =>
  cAppN Γc rt mty0 iSz iD (fun e => cDec Γc rt 1#64 (errT e)) fun mty =>
  cMkLoc Γc self nmT mty (fun e => cDecs Γc rt [mty, 1#64] (errT e)) fun maj =>
  mRecWr self dIdx 8#64 maj <|
  mRd64 (self + 128#64) fun el1 => cInc Γc el1 <| mRd64 (self + 128#64) fun el2 =>
  cAdopt Γc "lk_expr_mk_sort" t2 (rt, el2, ())
    (fun e => cDecs Γc rt [1#64, mty, 1#64] (errT e)) fun cty =>
  mWr64 (self + 136#64) maj <| cMkPi Γc rt self 1#64 (self + 136#64) cty
    (fun e => cDecs Γc rt [cty, 1#64, mty, 1#64] (errT e)) fun cty1 =>
  mRecAt self dIdx 24#64 fun iSz2 => mRecAt self dIdx 16#64 fun iD2 =>
  cMkPi Γc rt self iSz2 iD2 cty1 (fun e => cDecs Γc rt [cty1, cty, 1#64, mty, 1#64] (errT e))
  fun cty2 =>
  let afterCnm cnm := cMkLoc Γc self cnm cty2
    (fun e => cDecs Γc rt [cnm, cty2, cty1, cty, 1#64, mty, 1#64] (errT e)) fun cfv =>
    mRd64 (self + 152#64) fun ri4 => mWr64 (ri4 + dIdx * 64#64) cfv <|
    cDecs Γc rt [1#64, cnm, cty2, cty1, cty, 1#64, mty, 1#64, tEnd] kNext
  fun m1 =>
    if (1#64 : BitVec 64).ult M = true then
      cAdopt Γc "lk_name_append_index_after" t3 (rt, nmMot, dIdx + 1#64, ())
        (fun e => cDecs Γc rt [1#64, cty2, cty1, cty, 1#64, mty, 1#64] (errT e))
        (fun cnmI => cDec Γc rt 1#64 (afterCnm cnmI)) m1
    else cInc Γc nmMot (cDec Γc rt 1#64 (afterCnm nmMot)) m1
@[expose] def lkAddIndMkRecInfosP1 (Γc : Env) (rt self M nmT nmMot ihStr : BitVec 64)
    (Q : Post tExpV) (onDone : Mem 64 → Prop) : Nat → BitVec 64 → Mem 64 → Prop
  | 0, _, _ => False
  | n + 1, dIdx, m =>
    let exitOut e := cDecs Γc rt [ihStr, nmMot, nmT] fun m' => Q (false, e, ()) m'
    if dIdx.ult M = false then onDone m
    else (mIndAt self dIdx fun it => cCall1 Γc "lk_indtype_type" t1 i64 (it, ()) fun ity =>
      cWhnf Γc rt self ity exitOut fun t0 m1 =>
        ∃ np : Nat, lkAddIndMkRecInfosP1Pi Γc rt self dIdx
          (fun e tCur => cDec Γc rt tCur (exitOut e))
          (fun tEnd => lkAddIndMkRecInfosP1Tail Γc rt self M nmT nmMot ihStr dIdx tEnd Q
            (lkAddIndMkRecInfosP1 Γc rt self M nmT nmMot ihStr Q onDone n (dIdx + 1#64)))
          np t0 0#64 m1) m
@[expose] def lkAddIndMkRecInfosP2AfterXs (Γc : Env)
    (rt self ihStr vVec uiObj xs xsh xsn uInf uTy : BitVec 64)
    (errG : BitVec 32 → Mem 64 → Prop) (kNext : Mem 64 → Prop) : Mem 64 → Prop :=
  let errXs e := cVecDel Γc rt xs <| mLctxExit Γc rt (self + 48#64) xsh xsn <|
    cDecs Γc rt [1#64, uTy, uInf] (errG e)
  cNewVec Γc rt errXs fun uIdxs => let errU e := cVecDel Γc rt uIdxs (errXs e)
  cGetIdxs Γc rt self uTy uIdxs (fun ue => errU (if ue = 13#32 then 12#32 else ue)) fun uItIdx =>
  mRd64 (self + 152#64) fun ri => mRd64 (ri + uItIdx * 64#64) fun uMC =>
  cAppVecB Γc rt uMC uIdxs errU fun ucApp =>
  cAppVecB Γc rt uiObj xs (fun e => cDec Γc rt ucApp (errU e)) fun uApp =>
  cMkApp Γc rt ucApp uApp (fun e => cDecs Γc rt [1#64, 1#64] (errU e)) fun uc2 =>
  cPiVec Γc rt self xs uc2 (fun e => cDecs Γc rt [uc2, 1#64, 1#64] (errU e)) fun viTy =>
  cDecs Γc rt [1#64, uc2, 1#64, 1#64] <| cVecDel Γc rt uIdxs <| cVecDel Γc rt xs <|
  mLctxExit Γc rt (self + 48#64) xsh xsn <| cGet Γc uiObj 0#32 fun uFvNm =>
  cCall1 Γc "lk_lctx_find_decl" t2 i64 (self + 48#64, uFvNm, ()) fun udecl =>
  cCall1 Γc "lk_ldecl_user_name" t1 i64 (udecl, ()) fun uUnm =>
  cAdopt Γc "lk_name_append_after" t3 (rt, uUnm, ihStr, ())
    (fun e => cDecs Γc rt [viTy, uTy, uInf] (errG e)) fun vnm =>
  cMkLoc Γc self vnm viTy (fun e => cDecs Γc rt [vnm, viTy, uTy, uInf] (errG e)) fun vI =>
  cPushOwn Γc rt vVec vI (fun e => cDecs Γc rt [1#64, vnm, viTy, uTy, uInf] (errG e)) <|
  cDecs Γc rt [1#64, vnm, viTy, uTy, uInf] kNext
@[expose] def lkAddIndMkRecInfosP2AfterUi (Γc : Env)
    (rt self dIdx indNm cnm sh sn bu uVec vVec tEnd itIdxs cApp cs : BitVec 64)
    (exitOut : BitVec 32 → Mem 64 → Prop) (kNext : BitVec 64 → Mem 64 → Prop) : Mem 64 → Prop :=
  let errC e := cDecs Γc rt [cApp, 1#64, 1#64, 1#64, 1#64] <| cVecDel Γc rt itIdxs <|
    cDec Γc rt tEnd <| cVecDel Γc rt vVec <| cVecDel Γc rt uVec <| cVecDel Γc rt bu <|
    mLctxExit Γc rt (self + 48#64) sh sn <| cDec Γc rt 1#64 (exitOut e)
  cPiVec Γc rt self vVec cApp errC fun mty1 =>
  cPiVec Γc rt self bu mty1 (fun e => cDec Γc rt mty1 (errC e)) fun minorTy =>
  cDecs Γc rt [1#64, mty1, cApp, 1#64, 1#64, 1#64, 1#64] <| cVecDel Γc rt itIdxs <|
  cDec Γc rt tEnd <| cVecDel Γc rt vVec <| cVecDel Γc rt uVec <| cVecDel Γc rt bu <|
  mLctxExit Γc rt (self + 48#64) sh sn <|
  mRd64 (self + 8#64) fun pool => cCall1 Γc "lk_name_anon" [] i64 () fun anon =>
  cAdopt Γc "lk_name_replace_prefix" t5 (rt, pool, cnm, indNm, anon, ())
    (fun e => cDec Γc rt minorTy (exitOut e)) fun mnm =>
  cMkLoc Γc self mnm minorTy (fun e => cDecs Γc rt [mnm, minorTy] (exitOut e)) fun mfv =>
  mRd64 (self + 152#64) fun riM =>
  cCall1 Γc "lk_ind_objvec_push_owned" t3 i32 (rt, riM + dIdx * 64#64 + 40#64, mfv, ())
  fun rc m2 =>
    if rc = 0#32 then cDecs Γc rt [1#64, mnm, minorTy] (exitOut 1#32) m2
    else (cListTail Γc cs fun csNxt => cDecs Γc rt [1#64, mnm, minorTy] (kNext csNxt)) m2
@[expose] def lkAddIndMkRecInfosP2AfterPi (Γc : Env)
    (rt self ihStr dIdx indNm cnm sh sn bu uVec vVec tEnd cs : BitVec 64)
    (exitOut : BitVec 32 → Mem 64 → Prop) (kNext : BitVec 64 → Mem 64 → Prop) : Mem 64 → Prop :=
  let errT e := cDec Γc rt tEnd <| cVecDel Γc rt vVec <| cVecDel Γc rt uVec <|
    cVecDel Γc rt bu <| mLctxExit Γc rt (self + 48#64) sh sn <| cDec Γc rt 1#64 (exitOut e)
  cNewVec Γc rt errT fun itIdxs => let errI e := cVecDel Γc rt itIdxs (errT e)
  cGetIdxs Γc rt self tEnd itIdxs errI fun itIdx =>
  mRd64 (self + 152#64) fun ri => mRd64 (ri + itIdx * 64#64) fun mC =>
  cAppVecB Γc rt mC itIdxs errI fun cApp0 =>
  mRd64 (self + 104#64) fun lv1 => cInc Γc lv1 <| cInc Γc cnm <| mRd64 (self + 104#64) fun lv2 =>
  cMkConst Γc rt cnm lv2 (fun e => cDec Γc rt cApp0 (errI e)) fun intro0 =>
  mVecSzDOff self 192#64 200#64 fun pSz pD =>
  cAppN Γc rt intro0 pSz pD (fun e => cDecs Γc rt [1#64, cApp0] (errI e)) fun intro1 =>
  cAppVecN Γc rt intro1 bu (fun e => cDecs Γc rt [1#64, 1#64, cApp0] (errI e)) fun intro =>
  cMkApp Γc rt cApp0 intro (fun e => cDecs Γc rt [1#64, 1#64, 1#64, 1#64] (errI e)) fun cApp =>
  let errC e := cDecs Γc rt [cApp, 1#64, 1#64, 1#64, 1#64] (errI e)
  fun m1 => ∃ nu : Nat, lkAddIndRecUiLoop Γc rt self uVec errC
    (fun uiObj xs xsh xsn uInf uTy kNext =>
      lkAddIndMkRecInfosP2AfterXs Γc rt self ihStr vVec uiObj xs xsh xsn uInf uTy errC kNext)
    (lkAddIndMkRecInfosP2AfterUi Γc rt self dIdx indNm cnm sh sn bu uVec vVec tEnd itIdxs cApp cs
      exitOut kNext) nu 0#64 m1
@[expose] def lkAddIndMkRecInfosP2Ctor (Γc : Env) (rt self ihStr dIdx indNm : BitVec 64)
    (exitOut : BitVec 32 → Mem 64 → Prop) (onDone : Mem 64 → Prop) :
    Nat → BitVec 64 → Mem 64 → Prop
  | 0, _, _ => False
  | n + 1, cs, m =>
    if cs = 0#64 ∨ (cs &&& 1#64) ≠ 0#64 then onDone m
    else lkAddIndRecCtorEnter Γc rt self cs exitOut (fun cnm sh sn bu uVec vVec tEnd =>
      lkAddIndMkRecInfosP2AfterPi Γc rt self ihStr dIdx indNm cnm sh sn bu uVec vVec tEnd cs exitOut
        (lkAddIndMkRecInfosP2Ctor Γc rt self ihStr dIdx indNm exitOut onDone n)) m
@[expose] def lkAddIndMkRecInfosP2 (Γc : Env) (rt self M nmT nmMot ihStr : BitVec 64)
    (Q : Post tExpV) : Nat → BitVec 64 → Mem 64 → Prop
  | 0, _, _ => False
  | n + 1, dIdx, m =>
    let exitOut (ok : Bool) (e : BitVec 32) :=
      cDecs Γc rt [ihStr, nmMot, nmT] fun m' => Q (ok, e, ()) m'
    if dIdx.ult M = false then exitOut true 0#32 m
    else (mIndAt self dIdx fun it => cIndName Γc it fun indNm =>
      cIndCtors Γc it fun cs0 m1 =>
        ∃ nc : Nat, lkAddIndMkRecInfosP2Ctor Γc rt self ihStr dIdx indNm (exitOut false)
          (lkAddIndMkRecInfosP2 Γc rt self M nmT nmMot ihStr Q n (dIdx + 1#64)) nc cs0 m1) m
@[expose] def lkAddIndMkRecInfosAfterInit (Γc : Env) (rt self M : BitVec 64) (Q : Post tExpV) :
    Mem 64 → Prop :=
  cAdopt Γc "lk_ind_mk_t_name" t1 (rt, ()) (fun e m' => Q (false, e, ()) m') fun nmT =>
  cAdopt Γc "lk_ind_mk_motive_name" t1 (rt, ())
    (fun e => cDec Γc rt nmT fun m' => Q (false, e, ()) m') fun nmMot =>
  cAdopt Γc "lk_ind_mk_ih_str" t1 (rt, ())
    (fun e => cDecs Γc rt [nmMot, nmT] fun m' => Q (false, e, ()) m') fun ihStr m2 =>
    ∃ n1 : Nat, lkAddIndMkRecInfosP1 Γc rt self M nmT nmMot ihStr Q
      (fun m3 => ∃ n2 : Nat, lkAddIndMkRecInfosP2 Γc rt self M nmT nmMot ihStr Q n2 0#64 m3)
      n1 0#64 m2
@[expose] def lkAddIndMkRecInfosSpec (Γc : Env) : Spec t2 tExpV :=
  fun (rt, self, ()) m Q _ =>
    (mRd64 (self + 176#64) fun M =>
    cCall1 Γc "c0_mheap_malloc" t2 i64 (rt, M * 64#64, ()) fun raw m0 =>
      if raw = 0#64 then Q (false, 1#32, ()) m0
      else (mWr64 (self + 152#64) raw <| mWr64 (self + 160#64) M fun m1 =>
        ∃ nk : Nat, lkAddIndMkRecInfosInit Γc self M (lkAddIndMkRecInfosAfterInit Γc rt self M Q)
          nk 0#64 m1) m0) m
set_option maxRecDepth 4096 in
theorem lean__add_inductive_fn__mk_rec_infos_wp (Γ Γc : Env) (hsub : EnvSub Γc Γ) :
    ∀ xs m Q X, lkAddIndMkRecInfosSpec Γc xs m Q X →
      Func.wp Γ lean__add_inductive_fn__mk_rec_infos.body xs m Q X := by
  dsimp [lean__add_inductive_fn__mk_rec_infos]; rintro ⟨rt, self, ⟨⟩⟩ m Q X h
  unfold Func.wp lean__add_inductive_fn__mk_rec_infos_body; dsimp only [lkAddIndMkRecInfosSpec] at h
  refine wp_mRd64_off h fun M h => wp_mul64 ?_; cstep1 hsub h raw
  refine wp_cmp_eq64 (fun h0 => ?_) (fun hne => ?_)
  · rw [ite_eq_left (by simpa using h0)] at h; exact h
  rw [ite_eq_right (by simpa using hne)] at h
  refine wp_mWr64_off h fun _ h => wp_mWr64_off h fun _ h => ?_
  refine wp_while1 h (fun _ _ h => h) fun _ nk k _ hK ihK => ?_
  dsimp only [Blocks.get, lkAddIndMkRecInfosInit] at hK ⊢
  refine wp_cmp_ult64 (fun hltK => ?_) (fun hgeK => ?_)
  · simp only [hltK, Bool.true_eq_false, ↓reduceIte] at hK
    refine wp_mRd64_off hK fun r1 hK => wp_mul64 <| wp_add64 <| wp_mWr64 hK fun _ hK => ?_
    refine wp_mRd64_off hK fun r2 hK => wp_mul64 <| wp_add64 <| wp_mWr64_off hK fun _ hK => ?_
    refine wp_mRd64_off hK fun r3 hK => wp_mul64 <| wp_add64 <| wp_add64 ?_; cstep0 hsub hK
    refine wp_mRd64_off hK fun r4 hK => wp_mul64 <| wp_add64 <| wp_add64 ?_; cstep0 hsub hK
    refine wp_add64 (ihK (k + 1#64) _ hK)
  rw [ite_eq_left hgeK] at hK; dsimp only [lkAddIndMkRecInfosAfterInit] at hK
  cadopt hsub hK nmT; cadopt hsub hK nmMot; cadopt hsub hK ihStr
  let exitOut (ok : Bool) (e : BitVec 32) :=
    cDecs Γc rt [ihStr, nmMot, nmT] fun m' => Q (ok, e, ()) m'
  refine wp_while1 hK (fun _ _ h => h) fun _ n1 dIdx _ h1 ih1 => ?_
  dsimp only [Blocks.get, lkAddIndMkRecInfosP1] at h1 ⊢
  refine wp_cmp_ult64 (fun hlt1 => ?_) (fun hge1 => ?_)
  · simp only [hlt1, Bool.true_eq_false, ↓reduceIte] at h1
    cmarr h1 it; cstep1 hsub h1 ity; ctrye hsub h1 t0 (cdecs hsub h1; exact h1)
    let p1Tail tEnd := lkAddIndMkRecInfosP1Tail Γc rt self M nmT nmMot ihStr dIdx tEnd Q
      (lkAddIndMkRecInfosP1 Γc rt self M nmT nmMot ihStr Q
        (fun m3 => ∃ n2 : Nat, lkAddIndMkRecInfosP2 Γc rt self M nmT nmMot ihStr Q n2 0#64 m3)
        n1 (dIdx + 1#64))
    refine wp_while2 h1 (fun _ _ _ h => h) fun _ np t i _ hP ihP => ?_
    dsimp only [Blocks.get, lkAddIndMkRecInfosP1Pi] at hP ⊢
    cstep1 hsub hP tag; refine wp_cmp_eq32 (fun ht7 => ?_) (fun hne7 => ?_)
    · rw [ite_eq_right (by simpa using ht7)] at hP
      refine wp_join_group (fun (t1, ()) mJ => cWhnf Γc rt self t1
          (fun e => cDec Γc rt t1 (exitOut false e)) (fun nw => cDec Γc rt t1 <|
            lkAddIndMkRecInfosP1Pi Γc rt self dIdx (fun e tCur => cDec Γc rt tCur (exitOut false e))
              p1Tail np nw (i + 1#64)) mJ)
        (fun _ ⟨t1, ⟨⟩⟩ _ hT1 => by
          dsimp only [Blocks.get]; refine wp_add64 ?_; ctrye hsub hT1 nw (cdecs hsub hT1; exact hT1)
          exact wp_move_assign hsub hT1 fun _ _ hT1 => ihP nw (i + 1#64) _ hT1) (fun _ hJ => ?_)
      cmrd hP nparams; refine wp_cmp_ult64 (fun hltP => ?_) (fun hgeP => ?_)
      · simp only [hltP, ↓reduceIte] at hP; cstep1 hsub hP body; cmarr hP pI; cadopt hsub hP nxt
        exact wp_move_assign hsub hP fun _ _ hP => hJ (nxt, ()) _ hP
      · simp only [hgeP, Bool.false_eq_true, ↓reduceIte] at hP; cadopt hsub hP fv
        cmrd hP ri; refine wp_mul64 <| wp_add64 <| wp_add64 ?_; cstep1 hsub hP rc
        refine wp_cmp_eq32 (fun h0 => ?_) (fun hne => ?_)
        · rw [ite_eq_left (by simpa using h0)] at hP; cdecs hsub hP; exact hP
        rw [ite_eq_right (by simpa using hne)] at hP; cstep1 hsub hP body; cadopt hsub hP nxt
        dsimp only [cDecs] at hP
        refine wp_move_assign hsub hP fun _ _ hP => ?_; cdecs hsub hP; exact hJ (nxt, ()) _ hP
    · rw [ite_eq_left (by simpa using hne7)] at hP; dsimp only [lkAddIndMkRecInfosP1Tail] at hP
      cmarr hP ic; cmvec_o hP pSz pD; cadopt hsub hP mty0; cmrec hP iSz; cmrec hP iD
      cadopt hsub hP mty; cadopt hsub hP maj
      refine wp_mRd64_off hP fun ri2 hP => wp_mul64 <| wp_add64 <| wp_mWr64_off hP fun _ hP => ?_
      cmrd hP el1; cstep0 hsub hP; cmrd hP el2; cadopt hsub hP cty
      refine wp_mWr64_off hP fun _ hP => wp_add64 <| wp_add64 ?_; cmkbind hsub hP cty1
      cmrec hP iSz2; cmrec hP iD2; refine wp_add64 ?_; cmkbind hsub hP cty2
      refine wp_join_group (fun (cnm, ()) mJ => (cMkLoc Γc self cnm cty2
          (fun e => cDecs Γc rt [cnm, cty2, cty1, cty, 1#64, mty, 1#64, t] (exitOut false e))
          fun cfv => mRd64 (self + 152#64) fun ri4 => mWr64 (ri4 + dIdx * 64#64) cfv <|
            cDecs Γc rt [1#64, cnm, cty2, cty1, cty, 1#64, mty, 1#64, t] <|
              lkAddIndMkRecInfosP1 Γc rt self M nmT nmMot ihStr Q
                (fun m3 => ∃ n2 : Nat, lkAddIndMkRecInfosP2 Γc rt self M nmT nmMot ihStr Q n2
                  0#64 m3) n1 (dIdx + 1#64)) mJ)
        (fun _ ⟨cnm, ⟨⟩⟩ _ hJ => by
          dsimp only [Blocks.get]; cadopt hsub hJ cfv
          refine wp_mRd64_off hJ fun ri4 hJ => wp_mul64 <| wp_add64 <| wp_mWr64 hJ fun _ hJ => ?_
          refine wp_add64 ?_; cdecs hsub hJ; exact ih1 (dIdx + 1#64) _ hJ) (fun _ hJ => ?_)
      refine wp_cmp_ugt64_imm (fun hgt => ?_) (fun hle => ?_)
      · rw [ite_eq_left (by simpa using hgt)] at hP; refine wp_add64 ?_; cadopt hsub hP cnmI
        exact wp_move_assign hsub hP fun _ _ hP => hJ (cnmI, ()) _ hP
      · rw [ite_eq_right (by simpa using hle)] at hP
        cstep0 hsub hP; cdec hsub hP; exact hJ (nmMot, ()) _ hP
  · rw [ite_eq_left hge1] at h1
    refine wp_while1 h1 (fun _ _ h => h) fun _ n2 dIdx _ h2 ih2 => ?_
    dsimp only [Blocks.get, lkAddIndMkRecInfosP2] at h2 ⊢
    refine wp_cmp_ult64 (fun hlt2 => ?_) (fun hge2 => ?_)
    · simp only [hlt2, Bool.true_eq_false, ↓reduceIte] at h2
      cmarr h2 it; cstep1 hsub h2 indNm; cstep1 hsub h2 cs0
      refine wp_while1 h2 (fun _ _ h => h) fun _ nc cs _ hC ihC => ?_
      dsimp only [Blocks.get, lkAddIndMkRecInfosP2Ctor] at hC ⊢
      refine wp_is_cons (fun _ hne ha => ?_) (fun _ hnil => ?_)
      · refine wp_jnz_t rfl ?_
        rw [ite_eq_right (by rintro (h0 | ha'); exact hne h0; exact ha' ha)] at hC
        dsimp only [lkAddIndRecCtorEnter] at hC
        cstep1 hsub hC cnstr; cstep1 hsub hC cnm
        refine wp_add64 <| wp_lctx_enter hsub hC fun sh sn _ hC => ?_
        calloc_l hsub hC bu; calloc_l hsub hC uVec; calloc_l hsub hC vVec
        cstep1 hsub hC cty; cstep0 hsub hC
        let errV e := cVecDel Γc rt vVec <| cVecDel Γc rt uVec <| cVecDel Γc rt bu <|
          mLctxExit Γc rt (self + 48#64) sh sn <| cDec Γc rt 1#64 (exitOut false e)
        let afterPi tEnd := lkAddIndMkRecInfosP2AfterPi Γc rt self ihStr dIdx indNm cnm sh sn bu
          uVec vVec tEnd cs (exitOut false) (lkAddIndMkRecInfosP2Ctor Γc rt self ihStr dIdx indNm
            (exitOut false)
            (lkAddIndMkRecInfosP2 Γc rt self M nmT nmMot ihStr Q n2 (dIdx + 1#64)) nc)
        refine wp_while2 hC (fun _ _ _ h => h) fun _ np t i _ hP ihP => ?_
        dsimp only [Blocks.get, lkAddIndRecPiLoop] at hP ⊢
        cstep1 hsub hP tag; refine wp_cmp_eq32 (fun ht7 => ?_) (fun hne7 => ?_)
        · rw [ite_eq_right (by simpa using ht7)] at hP
          refine wp_join_group (fun (tNxt, ()) mJ => lkAddIndRecPiLoop Γc rt self bu uVec
              (fun e tCur => cDec Γc rt tCur (errV e)) afterPi np tNxt (i + 1#64) mJ)
            (fun _ ⟨tNxt, ⟨⟩⟩ _ hJ => by
              dsimp only [Blocks.get]; exact wp_add64 (ihP tNxt (i + 1#64) _ hJ)) (fun _ hJ => ?_)
          cmrd hP nparams; refine wp_cmp_ult64 (fun hltP => ?_) (fun hgeP => ?_)
          · simp only [hltP, ↓reduceIte] at hP; cstep1 hsub hP body; cmarr hP pI
            cadopt_l hsub hP nxt; exact wp_move_assign hsub hP fun _ _ hP => hJ (nxt, ()) _ hP
          · simp only [hgeP, Bool.false_eq_true, ↓reduceIte] at hP
            cpi_rec_ge hsub hP l hJ (cGet Γc t 2#32 fun body =>
              cInst1 Γc rt body l (fun e => cDec Γc rt 1#64 (cDec Γc rt t (errV e))) fun nxt =>
              cDecs Γc rt [t, 1#64] <| lkAddIndRecPiLoop Γc rt self bu uVec
                (fun e tCur => cDec Γc rt tCur (errV e)) afterPi np nxt (i + 1#64))
        · rw [ite_eq_left (by simpa using hne7)] at hP
          dsimp only [lkAddIndMkRecInfosP2AfterPi] at hP
          calloc_l hsub hP itIdxs; ctrye_t hsub hP itIdx (cql hsub hP)
          refine wp_mRd64_off hP fun ri hP => wp_mul64 <| wp_add64 <| wp_mRd64 hP fun mC hP => ?_
          cmvec hP iiSz iiD; cadopt_l hsub hP cApp0; cmrd hP lv1; cstep0 hsub hP; cstep0 hsub hP
          cmrd hP lv2; cadopt_l hsub hP intro0; cmvec_o hP pSz pD; cadopt_l hsub hP intro1
          cmvec hP buSz buD; cadopt_l hsub hP intro; cadopt_l hsub hP cApp
          refine wp_while1 hP (fun _ _ h => h) fun _ nu ui _ hU ihU => ?_
          dsimp only [Blocks.get, lkAddIndRecUiLoop] at hU ⊢
          cmrd hU uSz; refine wp_cmp_ult64 (fun hltU => ?_) (fun hgeU => ?_)
          · simp only [hltU, Bool.true_eq_false, ↓reduceIte] at hU; cui_enter hsub hU xsh xsn xs
            refine wp_while1 hU (fun _ _ h => h) fun _ nx uTy _ hX ihX => ?_
            dsimp only [Blocks.get, lkAddIndRecXsLoop] at hX ⊢
            cstep1 hsub hX xtag; refine wp_cmp_eq32 (fun hxt7 => ?_) (fun hxne7 => ?_)
            · rw [ite_eq_right (by simpa using hxt7)] at hX; cxs_step hsub hX ihX
            · rw [ite_eq_left (by simpa using hxne7)] at hX
              dsimp only [lkAddIndMkRecInfosP2AfterXs] at hX; calloc_l2 hsub hX uIdxs
              ctrye_tern hsub hX uItIdx (cql2 hsub hX)
              refine wp_mRd64_off hX fun ri2 hX => wp_mul64 <| wp_add64 <|
                wp_mRd64 hX fun uMC hX => ?_
              cmvec hX uiSz uiD; cadopt_l2 hsub hX ucApp; cmvec hX xsSz xsD
              cadopt_l2 hsub hX uApp; cadopt_l2 hsub hX uc2; cmvec hX xsSz2 xsD2; refine wp_add64 ?_
              cmkbind_l2 hsub hX viTy; dsimp only [cDecs] at hX
              refine wp_move_assign hsub hX fun _ _ hX => ?_; cdecs hsub hX; clctx_out hsub hX
              refine wp_add64 ?_; cstep1 hsub hX uFvNm; cstep1 hsub hX udecl; cstep1 hsub hX uUnm
              cadopt_l hsub hX vnm; cadopt_l hsub hX vI; cpush_l hsub hX; refine wp_add64 ?_
              cdecs hsub hX; exact ihU (ui + 1#64) _ hX
          · rw [ite_eq_left hgeU] at hU; dsimp only [lkAddIndMkRecInfosP2AfterUi] at hU
            cmvec hU vSz vD; refine wp_add64 ?_; cmkbind_l hsub hU mty1; cmvec hU buSz2 buD2
            refine wp_add64 ?_; cmkbind_l hsub hU minorTy; dsimp only [cDecs] at hU
            refine wp_move_assign hsub hU fun _ _ hU => ?_; cdecs hsub hU; clctx_out hsub hU
            cmrd hU pool; cstep1 hsub hU anon; cadopt hsub hU mnm; cadopt hsub hU mfv
            cmrd hU riM; refine wp_mul64 <| wp_add64 <| wp_add64 ?_; cstep1 hsub hU rc
            refine wp_cmp_eq32 (fun h0 => ?_) (fun hne => ?_)
            · rw [ite_eq_left (by simpa using h0)] at hU; cdecs hsub hU; exact hU
            rw [ite_eq_right (by simpa using hne)] at hU; cstep1 hsub hU csNxt; cdecs hsub hU
            exact ihC csNxt _ hU
      · refine wp_jnz_f rfl ?_; rw [ite_eq_left hnil] at hC
        exact wp_add64 (ih2 (dIdx + 1#64) _ hC)
    · rw [ite_eq_left hge2] at h2; cdecs hsub h2; exact h2

/-! ## 8. Concrete Finite-`Mem 64` Non-Vacuity Witnesses & `#assert_std3` -/
private theorem nv_put64 {a : BitVec 64} (v : BitVec 64) {R : Mem 64 → Prop} {m : Mem 64}
    (h : (region a 8 ⋆ R) m) : ∃ m', (cell64 a v ⋆ R) m' := by
  obtain ⟨_, h0⟩ := sep_ex_l.mp (sep_mono (fun _ hx => region_to_cell_bits (b := 8) hx) h)
  exact ⟨_, (store_cell64 v h0).2⟩
private theorem nv_put32 {a : BitVec 64} (v : BitVec 32) {R : Mem 64 → Prop} {m : Mem 64}
    (h : (region a 4 ⋆ R) m) : ∃ m', (cell (t := i32) a v ⋆ R) m' := by
  obtain ⟨_, h0⟩ := sep_ex_l.mp (sep_mono (fun _ hx => region_to_cell_bits (b := 4) hx) h)
  exact ⟨_, (store_cell (t := i32) v (by decide) h0).2⟩
private theorem lkIndWp6_wp4_has_nil : lkIndWp4CertEnv.Has "lk_list_nil" lkListNilSpec := by
  have hSat : lkIndWp4CertEnv.Sat lkIndWp4CertSpecs :=
    Env.Sat.ofTable_self (nodup_of_checkAcyclicTrie lkIndWp4CertMod_checkAcyclicTrie
      (by have h := congrArg (List.map Prod.fst) lkIndWp4CertSpecs_sigs
          simpa only [List.map_map, Function.comp_def, SpecEntry.sig, Fn.sig] using h))
  have hCore : ⟨"lk_list_nil", [], [i64], lkListNilSpec, false⟩ ∈ lkCoreCertSpecs := by
    dsimp only [lkCoreCertSpecs]
    exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
      (by simp [lkCoreNameLevelSpecs])))
  exact Env.Sat.has_of_noExit_false hSat (by
    dsimp only [lkIndWp4CertSpecs, lkIndWpCertSpecs, lkIndCoreCertSpecs]
    exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_left _ hCore)))) rfl
/-- Witness 1: concrete 288B `LkIndState` (`ind_types.size = 0`) fails `run` with `(false, 2)`. -/
theorem nv_lk_ind_run_empty_err :
    ∃ m0 : Mem 64, Func.wp lkIndWp4CertEnv lean__add_inductive_fn__run.body
      (0x0800#64, 0x3000#64, ()) m0
      (fun (ok, err, ()) m' => ok = false ∧ err = 2#32 ∧ m' = m0) (fun _ _ _ _ => False) := by
  let b := 0x3000#64; let mI : Mem 64 := (List.replicate 288 0).At b
  have hR : region b 288 mI := ⟨_, List.length_replicate, rfl⟩
  rw [show (288 : Nat) = 176 + (8 + 104) from rfl, region_split (by decide),
    region_split (by decide)] at hR
  obtain ⟨m0, hm0⟩ := nv_put64 0#64 (show (region (b + 176#64) 8 ⋆ _) mI by framecalc using hR)
  exact ⟨m0, lean__add_inductive_fn__run_wp lkIndWp4CertEnv lkIndWp4CertEnv
    (fun _ _ _ _ _ _ _ h => h) _ m0 _ _ ⟨0#64, _, hm0, by simp⟩⟩
/-- Witness 2: concrete 288B `LkIndState` (`m_has_large_elim = 0`) runs `mk_rec_rules` -> `nil`. -/
theorem nv_lk_ind_mk_rec_rules_non_large_elim :
    ∃ m0 : Mem 64, Func.wp lkIndWp4CertEnv lean__add_inductive_fn__mk_rec_rules.body
      (0x0800#64, 0x3000#64, 0#64, 0x4000#64, 0x4100#64, 0x4200#64, ()) m0
      (fun (ok, lst, err, ()) m' => ok = true ∧ lst = 1#64 ∧ err = 0#32 ∧ m' = m0)
      (fun _ _ _ _ => False) := by
  let b := 0x3000#64; let mI : Mem 64 := (List.replicate 288 0).At b
  have hR : region b 288 mI := ⟨_, List.length_replicate, rfl⟩
  rw [show (288 : Nat) = 268 + (4 + 16) from rfl, region_split (by decide),
    region_split (by decide)] at hR
  obtain ⟨m0, hm0⟩ := nv_put32 0#32 (show (region (b + 268#64) 4 ⋆ _) mI by framecalc using hR)
  refine ⟨m0, lean__add_inductive_fn__mk_rec_rules_wp lkIndWp4CertEnv lkIndWp4CertEnv
    (fun _ _ _ _ _ _ _ h => h) _ m0 _ _ ⟨0#32, _, hm0, ?_⟩⟩
  simp only [↓reduceIte]
  exact cCall_intro (lkIndWp6_wp4_has_nil () m0 _ _ (by simp [lkListNilSpec]))
/-- Witness 3: concrete 288B `LkIndState` runs all 12 pipeline steps of `run` to `(true, 0)`. -/
theorem nv_lk_ind_run_12step_concrete :
    let Γok : Env := fun _ _ bs _ m Q _ => match bs, Q with
      | [.bits 32], Q => Q (0#32, ()) m
      | [.bool, .bits 32], Q => Q (true, 0#32, ()) m
      | _, _ => False
    ∃ m0 : Mem 64, Func.wp Γok lean__add_inductive_fn__run.body (0x0800#64, 0x3000#64, ()) m0
      (fun (ok, err, ()) m' => ok = true ∧ err = 0#32 ∧ m' = m0) (fun _ _ _ _ => False) := by
  intro Γok; let b := 0x3000#64; let mI : Mem 64 := (List.replicate 288 0).At b
  have hR : region b 288 mI := ⟨_, List.length_replicate, rfl⟩
  rw [show (288 : Nat) = 8 + (8 + (8 + (48 + (8 + (96 + (8 + (56 + (8 + (8 + 32))))))))) from rfl]
    at hR
  repeat rw [region_split (by decide)] at hR
  rw [show b + 8#64 + 8#64 = b + 16#64 by decide,
    show b + 16#64 + 8#64 + 48#64 = b + 72#64 by decide,
    show b + 72#64 + 8#64 + 96#64 = b + 176#64 by decide,
    show b + 176#64 + 8#64 + 56#64 = b + 240#64 by decide,
    show b + 240#64 + 8#64 = b + 248#64 by decide] at hR
  obtain ⟨m1, hm1⟩ := nv_put64 0x1000#64 (show (region (b + 8#64) 8 ⋆ _) mI by framecalc using hR)
  obtain ⟨m2, hm2⟩ := nv_put64 0x2000#64 (show (region (b + 16#64) 8 ⋆ _) m1 by framecalc using hm1)
  obtain ⟨m3, hm3⟩ := nv_put64 1#64 (show (region (b + 72#64) 8 ⋆ _) m2 by framecalc using hm2)
  obtain ⟨m4, hm4⟩ := nv_put64 1#64 (show (region (b + 176#64) 8 ⋆ _) m3 by framecalc using hm3)
  obtain ⟨m5, hm5⟩ := nv_put64 0#64 (show (region (b + 240#64) 8 ⋆ _) m4 by framecalc using hm4)
  obtain ⟨m0, hm0⟩ := nv_put64 0#64 (show (region (b + 248#64) 8 ⋆ _) m5 by framecalc using hm5)
  refine ⟨m0, lean__add_inductive_fn__run_wp Γok Γok (fun _ _ _ _ _ _ _ h => h) _ m0 _ _ ?_⟩
  refine ⟨1#64, _, by framecalc using hm0, ?_⟩
  simp only [show (1#64 : BitVec 64) ≠ 0#64 by decide, ↓reduceIte]
  refine ⟨0x1000#64, _, by framecalc using hm0, 0x2000#64, _, by framecalc using hm0,
    1#64, _, by framecalc using hm0, ?_⟩
  dsimp only [cWrapRc, cTryV]
  repeat (refine cCall_intro ?_; simp only [Γok, ne_eq, not_true_eq_false, Bool.true_eq_false,
    ↓reduceIte])
  refine ⟨0x1000#64, _, by framecalc using hm0, 0x2000#64, _, by framecalc using hm0,
    0#64, _, by framecalc using hm0, 0#64, _, by framecalc using hm0, ?_⟩
  refine cCall_intro ?_; exact ⟨trivial, trivial, rfl⟩
end
private theorem lkIndWp6_std3_bundle : True := by
  let _ := @cCall_mono; let _ := @cCall_intro; let _ := @wp_cCall
  let _ := @lean__add_inductive_fn__run_wp; let _ := @lean__add_inductive_fn__declare_recursors_wp
  let _ := @lean__add_inductive_fn__check_constructors_wp
  let _ := @lean__add_inductive_fn__check_recursors_wp
  let _ := @lean__add_inductive_fn__mk_rec_rules_wp
  let _ := @lean__add_inductive_fn__mk_rec_infos_wp
  let _ := @nv_lk_ind_run_empty_err; let _ := @nv_lk_ind_mk_rec_rules_non_large_elim
  let _ := @nv_lk_ind_run_12step_concrete; trivial
#assert_std3 lkIndWp6_std3_bundle
end LeanQbe.T.Examples.LeanKernel.Env.InductiveWp6
