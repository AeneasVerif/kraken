/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.SimpleInductV2
public import LeanQbe.T.Examples.LeanKernel.SingleFile.Wp
public import LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpL2Api
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicCastEnv
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.Loop
import LeanQbe.T.Logic.FrameCalc.Std.Join
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Option-B `SimpleInductV2` Functional Soundness Foundation (`SingleFile/UnivV2SimpleIndSoundBase`)

Architecture-free (`0` ISA imports `#eval` guard, `set_option framecalc.check true`,
`set_option autoImplicit false`, `<= std3`, `100%` direct `#assert_std3`, `0` `sorry`, `0`
`maxHeartbeats`, ZERO new `structure`/`inductive`/`class`/`abbrev .*Hyp`) foundation for
`S2-C1` functional soundness of all `32` compiled functions in `lkSfV2SimpleIndMod`:

1. **Compositional Exit-Free CPS & Memory Combinators (`v2EnvSub`, `v2Call`, `v2Rd*`, `v2Wr*`)**:
   - Generic, automatically monotonic CPS combinators and `Func.wp` stepping lemmas with zero
     `Env/Inductive*` imports.
2. **Acyclic `lkSfV2SimpleIndMod` Environment (`sfV2SimpleIndEnv`)**:
   - `sfV2SimpleIndEnv`, `sfV2SimpleIndEnv_xFree`, and `sfV2SimpleIndEnv_base_le` over the
     `32`-function acyclic DAG `lkSfV2SimpleInd_fns`.
3. **Exact `LkSimpleIndSt` Byte-Offset Map & Clamped `(64, 128)` TC-Alloc Semantics**.
4. **Compiled `Func.wp` Proofs for `11/32` Core & Helper Functions** (`4` `lkSfV2SyncSrc` +
   first `7` `lkSfV2IndHelperSrc`):
   - `lk_sf_v2_tc_err_to_ad_err`, `lk_sf_v2_sync_ctx_env`, `lk_sf_v2_alloc_tc`, `lk_sf_v2_free_tc`,
   - `lk_v2_ind_dec_arr`, `lk_v2_ind_mk_short_str`, `lk_v2_ind_mk_short_name`,
     `lk_v2_ind_name_in_list`, `lk_v2_ind_check_dup_lparams`, `lk_v2_ind_check_no_mvar_fvar`,
     `lk_v2_ind_mk_app_n`.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2SimpleIndSoundBase

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Ext LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Examples.LeanKernel
open Runtime.LeanObj Runtime.Spec Core.Spec Core.ProofsTwoZone Env.Spec Env.QuotProofs
open Spec Spec.Model Spec.ModelCast Spec.TcEnvMetaCastCore
open SingleFile.Kernel SingleFile.SimpleInductV2 SingleFile.Wp SingleFile.FullWpCanon
open SingleFile.FullWpL2Api SingleFile.UnivTcFullCicBase SingleFile.UnivTcFullCicCastEnv
open scoped LeanQbe.T.FC

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivV2SimpleIndSoundBase leaked arch imports: {arch.toList}"

public section

/-! ## 1. Compositional Exit-Free CPS & Memory Combinators -/

/-- Environment refinement (`Γ₁ ≤ Γ₂`): every call valid in `Γ₁` is valid in `Γ₂`. -/
@[expose] def v2EnvSub (Γ₁ Γ₂ : Env) : Prop :=
  ∀ f as bs xs m Q X, Γ₁ f as bs xs m Q X → Γ₂ f as bs xs m Q X

/-- Automatically monotonic, exit-free (`XPost := False`) CPS call combinator against `Γc`. -/
@[expose] def v2Call (Γc : Env) (f : Sym) (as bs : List Ty) (xs : Tup Val as) (k : Post bs)
    (m : Mem 64) : Prop :=
  ∃ Q' : Post bs, Γc f as bs xs m Q' (fun _ _ _ _ => False) ∧ ∀ r m', Q' r m' → k r m'

/-- Single-result CPS call combinator. -/
@[expose] def v2Call1 (Γc : Env) (f : Sym) (as : List Ty) (b : Ty) (xs : Tup Val as)
    (k : Val b → Mem 64 → Prop) (m : Mem 64) : Prop :=
  v2Call Γc f as [b] xs (fun r => k r.1) m

/-- Void-result CPS call combinator. -/
@[expose] def v2Call0 (Γc : Env) (f : Sym) (as : List Ty) (xs : Tup Val as)
    (k : Mem 64 → Prop) (m : Mem 64) : Prop :=
  v2Call Γc f as [] xs (fun _ => k) m

/-- Read 64-bit word at `a` and continue with `k v m`. -/
@[expose] def v2Rd64 (a : BitVec 64) (k : BitVec 64 → Mem 64 → Prop) (m : Mem 64) : Prop :=
  ∃ (v : BitVec 64) (R : Mem 64 → Prop), (cell64 a v ⋆ R) m ∧ k v m

/-- Read 32-bit word at `a` and continue with `k v m`. -/
@[expose] def v2Rd32 (a : BitVec 64) (k : BitVec 32 → Mem 64 → Prop) (m : Mem 64) : Prop :=
  ∃ (v : BitVec 32) (R : Mem 64 → Prop), (cell (t := i32) a v ⋆ R) m ∧ k v m

/-- Write 64-bit word `v` at `a` and continue with `k m'`. -/
@[expose] def v2Wr64 (a v : BitVec 64) (k : Mem 64 → Prop) (m : Mem 64) : Prop :=
  ∃ (old : BitVec 64) (R : Mem 64 → Prop),
    (cell64 a old ⋆ R) m ∧ ∀ m', (cell64 a v ⋆ R) m' → k m'

/-- Write 32-bit word `v` at `a` and continue with `k m'`. -/
@[expose] def v2Wr32 (a : BitVec 64) (v : BitVec 32) (k : Mem 64 → Prop) (m : Mem 64) : Prop :=
  ∃ (old : BitVec 32) (R : Mem 64 → Prop),
    (cell (t := i32) a old ⋆ R) m ∧ ∀ m', (cell (t := i32) a v ⋆ R) m' → k m'

/-- Write 8-bit byte `v` at `a` and continue with `k m'`. -/
@[expose] def v2Wr8 (a : BitVec 64) (v : BitVec 8) (k : Mem 64 → Prop) (m : Mem 64) : Prop :=
  ∃ (old : BitVec 8) (R : Mem 64 → Prop),
    (cell (t := i8) a old ⋆ R) m ∧ ∀ m', (cell (t := i8) a v ⋆ R) m' → k m'

theorem v2EnvSub_refl (Γ : Env) : v2EnvSub Γ Γ := fun _ _ _ _ _ _ _ h => h

theorem v2EnvSub_trans {Γ₁ Γ₂ Γ₃ : Env} (h12 : v2EnvSub Γ₁ Γ₂) (h23 : v2EnvSub Γ₂ Γ₃) :
    v2EnvSub Γ₁ Γ₃ := fun f as bs xs m Q X h => h23 f as bs xs m Q X (h12 f as bs xs m Q X h)

theorem v2Call_mono {Γc : Env} {f : Sym} {as bs : List Ty} {xs : Tup Val as} {k1 k2 : Post bs}
    {m : Mem 64} (h : v2Call Γc f as bs xs k1 m) (himp : ∀ r m', k1 r m' → k2 r m') :
    v2Call Γc f as bs xs k2 m := by
  rcases h with ⟨Q0, hΓ, hQ⟩
  exact ⟨Q0, hΓ, fun r m' h0 => himp r m' (hQ r m' h0)⟩

theorem v2Call1_mono {Γc : Env} {f : Sym} {as : List Ty} {b : Ty} {xs : Tup Val as}
    {k1 k2 : Val b → Mem 64 → Prop} {m : Mem 64} (h : v2Call1 Γc f as b xs k1 m)
    (himp : ∀ r m', k1 r m' → k2 r m') : v2Call1 Γc f as b xs k2 m :=
  v2Call_mono h fun ⟨r, ⟨⟩⟩ m' hr => himp r m' hr

theorem v2Call_intro {Γc : Env} {f : Sym} {as bs : List Ty} {xs : Tup Val as} {k : Post bs}
    {m : Mem 64} (h : Γc f as bs xs m k (fun _ _ _ _ => False)) : v2Call Γc f as bs xs k m :=
  ⟨k, h, fun _ _ h0 => h0⟩

theorem v2Call_envSub {Γ₁ Γ₂ : Env} (hsub : v2EnvSub Γ₁ Γ₂) {f : Sym} {as bs : List Ty}
    {xs : Tup Val as} {k : Post bs} {m : Mem 64} (h : v2Call Γ₁ f as bs xs k m) :
    v2Call Γ₂ f as bs xs k m := by
  rcases h with ⟨Q0, hΓ, hQ⟩
  exact ⟨Q0, hsub f as bs xs m Q0 _ hΓ, hQ⟩

theorem v2Rd64_mono {a : BitVec 64} {k1 k2 : BitVec 64 → Mem 64 → Prop} {m : Mem 64}
    (h : v2Rd64 a k1 m) (hi : ∀ v m', k1 v m' → k2 v m') : v2Rd64 a k2 m := by
  rcases h with ⟨v, R, hm, hk⟩; exact ⟨v, R, hm, hi v m hk⟩

theorem v2Rd32_mono {a : BitVec 64} {k1 k2 : BitVec 32 → Mem 64 → Prop} {m : Mem 64}
    (h : v2Rd32 a k1 m) (hi : ∀ v m', k1 v m' → k2 v m') : v2Rd32 a k2 m := by
  rcases h with ⟨v, R, hm, hk⟩; exact ⟨v, R, hm, hi v m hk⟩

theorem v2Wr64_mono {a v : BitVec 64} {k1 k2 : Mem 64 → Prop} {m : Mem 64}
    (h : v2Wr64 a v k1 m) (hi : ∀ m', k1 m' → k2 m') : v2Wr64 a v k2 m := by
  rcases h with ⟨old, R, hm, hk⟩; exact ⟨old, R, hm, fun m' h' => hi m' (hk m' h')⟩

theorem v2Wr32_mono {a : BitVec 64} {v : BitVec 32} {k1 k2 : Mem 64 → Prop} {m : Mem 64}
    (h : v2Wr32 a v k1 m) (hi : ∀ m', k1 m' → k2 m') : v2Wr32 a v k2 m := by
  rcases h with ⟨old, R, hm, hk⟩; exact ⟨old, R, hm, fun m' h' => hi m' (hk m' h')⟩

theorem v2Wr8_mono {a : BitVec 64} {v : BitVec 8} {k1 k2 : Mem 64 → Prop} {m : Mem 64}
    (h : v2Wr8 a v k1 m) (hi : ∀ m', k1 m' → k2 m') : v2Wr8 a v k2 m := by
  rcases h with ⟨old, R, hm, hk⟩; exact ⟨old, R, hm, fun m' h' => hi m' (hk m' h')⟩

theorem wp_v2Call {Γ Γc : Env} (hsub : v2EnvSub Γc Γ) {as bs rs : List Ty} {hint : InlineHint}
    {f : Sym} {args : Tup (Arg Val) as} {k : Tup Val bs → Expr Val Cont rs} {m : Mem 64}
    {Q : Post rs} {X : XPost} {Q' : Post bs} (hpre : v2Call Γc f as bs (vals args) Q' m)
    (hcont : ∀ r m', Q' r m' → wp Γ Q X (k r) m') :
    wp Γ Q X (.call f (hint := hint) args k) m := by
  rcases hpre with ⟨Q0, hΓc, hQ0⟩
  exact ⟨Q0, fun _ _ _ _ => False, hsub f as bs (vals args) m Q0 _ hΓc,
    fun r m' h => hcont r m' (hQ0 r m' h), fun _ _ _ _ h => h.elim⟩

theorem wp_v2Call1 {Γ Γc : Env} (hsub : v2EnvSub Γc Γ) {as rs : List Ty} {b : Ty}
    {hint : InlineHint} {f : Sym} {args : Tup (Arg Val) as}
    {k : Tup Val [b] → Expr Val Cont rs} {m : Mem 64} {Q : Post rs} {X : XPost}
    {k' : Val b → Mem 64 → Prop} (hpre : v2Call1 Γc f as b (vals args) k' m)
    (hcont : ∀ r m', k' r m' → wp Γ Q X (k (r, ())) m') :
    wp Γ Q X (.call f (hint := hint) args k) m :=
  wp_v2Call hsub hpre fun ⟨r, ⟨⟩⟩ m' h => hcont r m' h

theorem wp_v2Call0 {Γ Γc : Env} (hsub : v2EnvSub Γc Γ) {as rs : List Ty}
    {hint : InlineHint} {f : Sym} {args : Tup (Arg Val) as}
    {k : Tup Val [] → Expr Val Cont rs} {m : Mem 64} {Q : Post rs} {X : XPost}
    {k' : Mem 64 → Prop} (hpre : v2Call0 Γc f as (vals args) k' m)
    (hcont : ∀ m', k' m' → wp Γ Q X (k ()) m') :
    wp Γ Q X (.call f (hint := hint) args k) m :=
  wp_v2Call hsub hpre fun () m' h => hcont m' h

theorem wp_v2Rd64 {Γ : Env} {rs : List Ty} {a : Arg Val i64} {k : BitVec 64 → Expr Val Cont rs}
    {m : Mem 64} {Q : Post rs} {X : XPost} {k' : BitVec 64 → Mem 64 → Prop}
    (hpre : v2Rd64 a.val k' m) (hcont : ∀ v, k' v m → wp Γ Q X (k v) m) :
    wp Γ Q X (.load i64 a k) m := by
  rcases hpre with ⟨v, _, hm, hk⟩; exact wp_load_cell64 hm (hcont v hk)

theorem wp_v2Rd32 {Γ : Env} {rs : List Ty} {a : Arg Val i64} {k : BitVec 32 → Expr Val Cont rs}
    {m : Mem 64} {Q : Post rs} {X : XPost} {k' : BitVec 32 → Mem 64 → Prop}
    (hpre : v2Rd32 a.val k' m) (hcont : ∀ v, k' v m → wp Γ Q X (k v) m) :
    wp Γ Q X (.load i32 a k) m := by
  rcases hpre with ⟨v, _, hm, hk⟩; exact wp_load_cell (by decide) hm (hcont v hk)

theorem wp_v2Wr64 {Γ : Env} {rs : List Ty} {a v : Arg Val i64} {k : Expr Val Cont rs}
    {m : Mem 64} {Q : Post rs} {X : XPost} {k' : Mem 64 → Prop}
    (hpre : v2Wr64 a.val v.val k' m) (hcont : ∀ m', k' m' → wp Γ Q X k m') :
    wp Γ Q X (.store v a k) m := by
  rcases hpre with ⟨_, _, hm, hn⟩; exact wp_store_cell64 hm fun m' hm' => hcont m' (hn m' hm')

theorem wp_v2Wr32 {Γ : Env} {rs : List Ty} {a : Arg Val i64} {v : Arg Val i32}
    {k : Expr Val Cont rs} {m : Mem 64} {Q : Post rs} {X : XPost} {k' : Mem 64 → Prop}
    (hpre : v2Wr32 a.val v.val k' m) (hcont : ∀ m', k' m' → wp Γ Q X k m') :
    wp Γ Q X (.store v a k) m := by
  rcases hpre with ⟨_, _, hm, hn⟩
  exact wp_store_cell (by decide) hm fun m' hm' => hcont m' (hn m' hm')

theorem wp_v2Wr8 {Γ : Env} {rs : List Ty} {a : Arg Val i64} {v : Arg Val i8}
    {k : Expr Val Cont rs} {m : Mem 64} {Q : Post rs} {X : XPost} {k' : Mem 64 → Prop}
    (hpre : v2Wr8 a.val v.val k' m) (hcont : ∀ m', k' m' → wp Γ Q X k m') :
    wp Γ Q X (.store v a k) m := by
  rcases hpre with ⟨_, _, hm, hn⟩
  exact wp_store_cell (by decide) hm fun m' hm' => hcont m' (hn m' hm')

/-- Zero-grind `Expr` constructors matching compiled C++0 QBE IR. -/
abbrev v2Add {rs : List Ty} (a b : Arg Val i64) (k : Tup Val [i64] → Expr Val Cont rs) :
    Expr Val Cont rs :=
  .let_ { sig := [i64, i64], code := .add i64, args := (a, b, ()) } k

abbrev v2Sub {rs : List Ty} (a b : Arg Val i64) (k : Tup Val [i64] → Expr Val Cont rs) :
    Expr Val Cont rs :=
  .let_ { sig := [i64, i64], code := .sub i64, args := (a, b, ()) } k

abbrev v2Mul {rs : List Ty} (a b : Arg Val i64) (k : Tup Val [i64] → Expr Val Cont rs) :
    Expr Val Cont rs :=
  .let_ { sig := [i64, i64], code := .mul i64, args := (a, b, ()) } k

abbrev v2Cmp {rs : List Ty} {w : Nat} (op : CmpOp) (a b : Arg Val (.bits w))
    (e1 e2 : Expr Val Cont rs) : Expr Val Cont rs :=
  .let_ { sig := [.bits w, .bits w], code := .cmp op (.bits w) .bool rfl, args := (a, b, ()) }
    fun p => .jnz (.var p.1) e1 e2

theorem wp_v2Add {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {a b : Arg Val i64} {k : Tup Val [i64] → Expr Val Cont rs}
    (hk : wp Γ Q X (k (a.val + b.val, ())) m) : wp Γ Q X (v2Add a b k) m := by
  rw [wp_let_add_eq]; exact hk

theorem wp_v2Sub {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {a b : Arg Val i64} {k : Tup Val [i64] → Expr Val Cont rs}
    (hk : wp Γ Q X (k (a.val - b.val, ())) m) : wp Γ Q X (v2Sub a b k) m := by
  rw [wp_let_sub_eq]; exact hk

theorem wp_v2Mul {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {a b : Arg Val i64} {k : Tup Val [i64] → Expr Val Cont rs}
    (hk : wp Γ Q X (k (a.val * b.val, ())) m) : wp Γ Q X (v2Mul a b k) m := by
  rw [wp_let_mul_eq]; exact hk

theorem wp_v2JnzT {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {c : Arg Val .bool} {e1 e2 : Expr Val Cont rs} (hc : c.val = true) (h : wp Γ Q X e1 m) :
    wp Γ Q X (.jnz c e1 e2) m := ⟨fun _ => h, fun hf => by simp [hc] at hf⟩

theorem wp_v2JnzF {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {c : Arg Val .bool} {e1 e2 : Expr Val Cont rs} (hc : c.val = false) (h : wp Γ Q X e2 m) :
    wp Γ Q X (.jnz c e1 e2) m := ⟨fun ht => by simp [hc] at ht, fun _ => h⟩

theorem wp_v2CmpBits {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {op : CmpOp} {w : Nat} {a b : Arg Val (.bits w)} {e1 e2 : Expr Val Cont rs}
    (h1 : CmpOp.evalBits op a.val b.val = true → wp Γ Q X e1 m)
    (h2 : CmpOp.evalBits op a.val b.val = false → wp Γ Q X e2 m) :
    wp Γ Q X (v2Cmp op a b e1 e2) m := by
  rw [wp_let_cmp_eq]; cases hc : CmpOp.evalBits op a.val b.val
  · exact wp_v2JnzF (by simpa [liftCmp] using hc) (h2 hc)
  · exact wp_v2JnzT (by simpa [liftCmp] using hc) (h1 hc)

theorem wp_v2Eq64 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {a b : BitVec 64} {e1 e2 : Expr Val Cont rs}
    (h1 : a = b → wp Γ Q X e1 m) (h2 : a ≠ b → wp Γ Q X e2 m) :
    wp Γ Q X (v2Cmp .eq (.var a) (.imm b) e1 e2) m :=
  wp_v2CmpBits (fun h => h1 (by dsimp [CmpOp.evalBits] at h; exact of_decide_eq_true h))
    (fun h => h2 (by dsimp [CmpOp.evalBits] at h; exact of_decide_eq_false h))

theorem wp_v2Ne64 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {a b : BitVec 64} {e1 e2 : Expr Val Cont rs}
    (h1 : a ≠ b → wp Γ Q X e1 m) (h2 : a = b → wp Γ Q X e2 m) :
    wp Γ Q X (v2Cmp .ne (.var a) (.imm b) e1 e2) m :=
  wp_v2CmpBits (fun h => h1 (by dsimp [CmpOp.evalBits] at h; exact of_decide_eq_true h))
    (fun h => h2 (by
      dsimp [CmpOp.evalBits] at h; exact Classical.not_not.mp (of_decide_eq_false h)))

theorem wp_v2Ne64v {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {a b : BitVec 64} {e1 e2 : Expr Val Cont rs}
    (h1 : a ≠ b → wp Γ Q X e1 m) (h2 : a = b → wp Γ Q X e2 m) :
    wp Γ Q X (v2Cmp .ne (.var a) (.var b) e1 e2) m :=
  wp_v2CmpBits (fun h => h1 (by dsimp [CmpOp.evalBits] at h; exact of_decide_eq_true h))
    (fun h => h2 (by
      dsimp [CmpOp.evalBits] at h; exact Classical.not_not.mp (of_decide_eq_false h)))

theorem wp_v2Eq32 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {a b : BitVec 32} {e1 e2 : Expr Val Cont rs}
    (h1 : a = b → wp Γ Q X e1 m) (h2 : a ≠ b → wp Γ Q X e2 m) :
    wp Γ Q X (v2Cmp .eq (.var a) (.imm b) e1 e2) m :=
  wp_v2CmpBits (fun h => h1 (by dsimp [CmpOp.evalBits] at h; exact of_decide_eq_true h))
    (fun h => h2 (by dsimp [CmpOp.evalBits] at h; exact of_decide_eq_false h))

theorem wp_v2Ne32 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {a b : BitVec 32} {e1 e2 : Expr Val Cont rs}
    (h1 : a ≠ b → wp Γ Q X e1 m) (h2 : a = b → wp Γ Q X e2 m) :
    wp Γ Q X (v2Cmp .ne (.var a) (.imm b) e1 e2) m :=
  wp_v2CmpBits (fun h => h1 (by dsimp [CmpOp.evalBits] at h; exact of_decide_eq_true h))
    (fun h => h2 (by
      dsimp [CmpOp.evalBits] at h; exact Classical.not_not.mp (of_decide_eq_false h)))

theorem wp_v2Ult64 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {a b : BitVec 64} {e1 e2 : Expr Val Cont rs}
    (h1 : a.ult b = true → wp Γ Q X e1 m)
    (h2 : a.ult b = false → wp Γ Q X e2 m) :
    wp Γ Q X (v2Cmp .ult (.var a) (.var b) e1 e2) m :=
  wp_v2CmpBits (fun h => h1 (by simpa [CmpOp.evalBits] using h))
    (fun h => h2 (by simpa [CmpOp.evalBits] using h))

theorem wp_v2Ult64i {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {a b : BitVec 64} {e1 e2 : Expr Val Cont rs}
    (h1 : a.ult b = true → wp Γ Q X e1 m)
    (h2 : a.ult b = false → wp Γ Q X e2 m) :
    wp Γ Q X (v2Cmp .ult (.var a) (.imm b) e1 e2) m :=
  wp_v2CmpBits (fun h => h1 (by simpa [CmpOp.evalBits] using h))
    (fun h => h2 (by simpa [CmpOp.evalBits] using h))

theorem wp_v2Uge64 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {a b : BitVec 64} {e1 e2 : Expr Val Cont rs}
    (h1 : a.ult b = false → wp Γ Q X e1 m)
    (h2 : a.ult b = true → wp Γ Q X e2 m) :
    wp Γ Q X (v2Cmp .uge (.var a) (.imm b) e1 e2) m :=
  wp_v2CmpBits (fun h => h1 (by
      simp only [CmpOp.evalBits, BitVec.ule, BitVec.ult, decide_eq_true_eq,
        decide_eq_false_iff_not, Nat.not_lt] at h ⊢; exact h))
    (fun h => h2 (by
      simp only [CmpOp.evalBits, BitVec.ule, BitVec.ult, decide_eq_false_iff_not,
        decide_eq_true_eq, Nat.not_le] at h ⊢; exact h))

theorem wp_v2Ugt64 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {a b : BitVec 64} {e1 e2 : Expr Val Cont rs}
    (h1 : b.ult a = true → wp Γ Q X e1 m)
    (h2 : b.ult a = false → wp Γ Q X e2 m) :
    wp Γ Q X (v2Cmp .ugt (.var a) (.imm b) e1 e2) m :=
  wp_v2CmpBits (fun h => h1 (by simpa [CmpOp.evalBits] using h))
    (fun h => h2 (by simpa [CmpOp.evalBits] using h))

theorem wp_v2Rd64_off {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {a : Arg Val i64} {off : BitVec 64} {k : BitVec 64 → Expr Val Cont rs}
    {P : BitVec 64 → Mem 64 → Prop} (h : v2Rd64 (a.val + off) P m)
    (hk : ∀ v, P v m → wp Γ Q X (k v) m) :
    wp Γ Q X (v2Add a (.imm off) fun p => .load i64 (.var p.1) k) m :=
  wp_v2Add (wp_v2Rd64 h hk)

theorem wp_v2Rd32_off {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {a : Arg Val i64} {off : BitVec 64} {k : BitVec 32 → Expr Val Cont rs}
    {P : BitVec 32 → Mem 64 → Prop} (h : v2Rd32 (a.val + off) P m)
    (hk : ∀ v, P v m → wp Γ Q X (k v) m) :
    wp Γ Q X (v2Add a (.imm off) fun p => .load i32 (.var p.1) k) m :=
  wp_v2Add (wp_v2Rd32 h hk)

theorem wp_v2Wr64_off {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {a v : Arg Val i64} {off : BitVec 64} {k : Expr Val Cont rs} {P : Mem 64 → Prop}
    (h : v2Wr64 (a.val + off) v.val P m) (hk : ∀ m', P m' → wp Γ Q X k m') :
    wp Γ Q X (v2Add a (.imm off) fun p => .store v (.var p.1) k) m :=
  wp_v2Add (wp_v2Wr64 h hk)

theorem wp_v2Wr32_off {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {a : Arg Val i64} {v : Arg Val i32} {off : BitVec 64} {k : Expr Val Cont rs}
    {P : Mem 64 → Prop} (h : v2Wr32 (a.val + off) v.val P m)
    (hk : ∀ m', P m' → wp Γ Q X k m') :
    wp Γ Q X (v2Add a (.imm off) fun p => .store v (.var p.1) k) m :=
  wp_v2Add (wp_v2Wr32 h hk)

theorem wp_v2Rd64_arr {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {a idx : Arg Val i64} {off : BitVec 64} {k : BitVec 64 → Expr Val Cont rs}
    {P : BitVec 64 → Mem 64 → Prop} (h : v2Rd64 (a.val + off + idx.val * 8#64) P m)
    (hk : ∀ v, P v m → wp Γ Q X (k v) m) :
    wp Γ Q X (v2Add a (.imm off) fun p0 => v2Mul idx (.imm 8#64) fun p1 =>
      v2Add (.var p0.1) (.var p1.1) fun p2 => .load i64 (.var p2.1) k) m :=
  wp_v2Add (wp_v2Mul (wp_v2Add (wp_v2Rd64 h hk)))

theorem wp_v2Wr64_arr {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {a idx v : Arg Val i64} {off : BitVec 64} {k : Expr Val Cont rs} {P : Mem 64 → Prop}
    (h : v2Wr64 (a.val + off + idx.val * 8#64) v.val P m) (hk : ∀ m', P m' → wp Γ Q X k m') :
    wp Γ Q X (v2Add a (.imm off) fun p0 => v2Mul idx (.imm 8#64) fun p1 =>
      v2Add (.var p0.1) (.var p1.1) fun p2 => .store v (.var p2.1) k) m :=
  wp_v2Add (wp_v2Mul (wp_v2Add (wp_v2Wr64 h hk)))

theorem wp_v2Rd64_idx {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {base idx : Arg Val i64} {k : BitVec 64 → Expr Val Cont rs}
    {P : BitVec 64 → Mem 64 → Prop} (h : v2Rd64 (base.val + idx.val * 8#64) P m)
    (hk : ∀ v, P v m → wp Γ Q X (k v) m) :
    wp Γ Q X (v2Mul idx (.imm 8#64) fun p1 => v2Add base (.var p1.1) fun p2 =>
      .load i64 (.var p2.1) k) m :=
  wp_v2Mul (wp_v2Add (wp_v2Rd64 h hk))

theorem wp_v2Wr64_idx {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {base idx v : Arg Val i64} {k : Expr Val Cont rs} {P : Mem 64 → Prop}
    (h : v2Wr64 (base.val + idx.val * 8#64) v.val P m) (hk : ∀ m', P m' → wp Γ Q X k m') :
    wp Γ Q X (v2Mul idx (.imm 8#64) fun p1 => v2Add base (.var p1.1) fun p2 =>
      .store v (.var p2.1) k) m :=
  wp_v2Mul (wp_v2Add (wp_v2Wr64 h hk))

/-! ## 2. Acyclic `lkSfV2SimpleIndMod` Environment (`sfV2SimpleIndEnv`) -/

/-- Compiled acyclic `32`-function environment for `lkSfV2SimpleIndMod` over base environment
`Γbase` (instantiated in `UnivV2SimpleIndSoundTop` with `MR 123`'s Pass-1 Plain `sfCanonΓ2` at
`M = 0, fl = 128`, `sfTcSoundBudgetC 0 = 26`). -/
@[expose] def sfV2SimpleIndEnv (ro : RoState) (Ψ : CodeSpecEnv) (Γbase : Env) : Env :=
  foldFnEnv ro Ψ Γbase lkSfV2SimpleInd_fns

theorem sfV2SimpleIndEnv_xFree (ro : RoState) (Ψ : CodeSpecEnv) (Γbase : Env) :
    EnvXFree (sfV2SimpleIndEnv ro Ψ Γbase) :=
  foldFnEnv_xFree ro Ψ Γbase lkSfV2SimpleInd_fns

theorem sfV2SimpleIndEnv_base_le {ro : RoState} {Ψ : CodeSpecEnv} {Γ : Env} {dom : List Sym}
    (hx : EnvXFree Γ) (hdom : EnvDomSub Γ dom)
    (hdisj : ∀ nm ∈ lkSfV2SimpleInd_fns.map Fn.name, nm ∉ dom) :
    Env.le Γ (sfV2SimpleIndEnv ro Ψ Γ) :=
  foldFnEnv_le hx hdom lkSfV2SimpleInd_names_nodup hdisj

/-! ## 3. Exact `LkSimpleIndSt` Byte-Offset Layout & Clamped `(64, 128)` Budget Functions -/

/-- Explicit Option-B finite clamping for `max_rec_depth` (`0` or `> 64` clamped to `64`). -/
@[expose] def lkSfV2ClampRecDepth (mrd : BitVec 64) : BitVec 64 :=
  if mrd = 0#64 ∨ (64#64 : BitVec 64).ult mrd = true then 64#64 else mrd

/-- Explicit Option-B finite clamping for `fuel` (`0` or `> 128` clamped to `128`). -/
@[expose] def lkSfV2ClampFuel (fl : BitVec 64) : BitVec 64 :=
  if fl = 0#64 ∨ (128#64 : BitVec 64).ult fl = true then 128#64 else fl

theorem lkSfV2ClampRecDepth_bounds (mrd : BitVec 64) :
    1 ≤ (lkSfV2ClampRecDepth mrd).toNat ∧ (lkSfV2ClampRecDepth mrd).toNat ≤ 64 := by
  unfold lkSfV2ClampRecDepth
  by_cases hc : mrd = 0#64 ∨ (64#64 : BitVec 64).ult mrd = true
  · rw [ite_eq_left hc]; decide
  · rw [ite_eq_right hc]
    have h0 : mrd ≠ 0#64 := fun h => hc (Or.inl h)
    have hlt : ¬ (64 < mrd.toNat) := fun h =>
      hc (Or.inr (by simp [BitVec.ult, h]))
    have hpos : 0 < mrd.toNat := by
      cases h : mrd.toNat with
      | zero => exact absurd (BitVec.eq_of_toNat_eq (by simpa using h)) h0
      | succ _ => exact Nat.succ_pos _
    omega

theorem lkSfV2ClampFuel_bounds (fl : BitVec 64) :
    1 ≤ (lkSfV2ClampFuel fl).toNat ∧ (lkSfV2ClampFuel fl).toNat ≤ 128 := by
  unfold lkSfV2ClampFuel
  by_cases hc : fl = 0#64 ∨ (128#64 : BitVec 64).ult fl = true
  · rw [ite_eq_left hc]; decide
  · rw [ite_eq_right hc]
    have h0 : fl ≠ 0#64 := fun h => hc (Or.inl h)
    have hlt : ¬ (128 < fl.toNat) := fun h =>
      hc (Or.inr (by simp [BitVec.ult, h]))
    have hpos : 0 < fl.toNat := by
      cases h : fl.toNat with
      | zero => exact absurd (BitVec.eq_of_toNat_eq (by simpa using h)) h0
      | succ _ => exact Nat.succ_pos _
    omega

/-- Exact `LkSimpleIndSt` byte-size (`4952` bytes). -/
abbrev v2IndStSize : BitVec 64 := 4952#64

/-- `LkSimpleIndSt` field offsets (`0..4952`). -/
abbrev v2OffRt : BitVec 64 := 0#64
abbrev v2OffPool : BitVec 64 := 8#64
abbrev v2OffEnv : BitVec 64 := 16#64
abbrev v2OffTcSt : BitVec 64 := 24#64
abbrev v2OffHooks : BitVec 64 := 32#64
abbrev v2OffLParams : BitVec 64 := 40#64
abbrev v2OffNParams : BitVec 64 := 48#64
abbrev v2OffIndType : BitVec 64 := 56#64
abbrev v2OffIndName : BitVec 64 := 64#64
abbrev v2OffOrigTy : BitVec 64 := 72#64
abbrev v2OffCtors : BitVec 64 := 80#64
abbrev v2OffNCtors : BitVec 64 := 88#64
abbrev v2OffLevels : BitVec 64 := 96#64
abbrev v2OffIndConst : BitVec 64 := 104#64
abbrev v2OffResultLevel : BitVec 64 := 112#64
abbrev v2OffElimLevel : BitVec 64 := 120#64
abbrev v2OffRecName : BitVec 64 := 128#64
abbrev v2OffIsNotZero : BitVec 64 := 136#64
abbrev v2OffIsImpred : BitVec 64 := 140#64
abbrev v2OffIsK : BitVec 64 := 144#64
abbrev v2OffHasProjs : BitVec 64 := 148#64
abbrev v2OffHasEta : BitVec 64 := 152#64
abbrev v2OffHasLargeElim : BitVec 64 := 156#64
abbrev v2OffIsRec : BitVec 64 := 160#64
abbrev v2OffTmpErr : BitVec 64 := 164#64
abbrev v2OffLctx : BitVec 64 := 168#64
abbrev v2OffLctxNum : BitVec 64 := 176#64
abbrev v2OffLctxPool : BitVec 64 := 184#64
abbrev v2OffNgen : BitVec 64 := 192#64
abbrev v2OffNParamsInit : BitVec 64 := 208#64
abbrev v2OffNIndices : BitVec 64 := 216#64
abbrev v2OffNIndicesInit : BitVec 64 := 224#64
abbrev v2OffMMajor : BitVec 64 := 232#64
abbrev v2OffMC : BitVec 64 := 240#64
abbrev v2OffNMinors : BitVec 64 := 248#64
abbrev v2OffNAdded : BitVec 64 := 256#64
abbrev v2OffTmpFvar : BitVec 64 := 264#64
abbrev v2OffParams : BitVec 64 := 272#64
abbrev v2OffIndices : BitVec 64 := 400#64
abbrev v2OffMinors : BitVec 64 := 528#64
abbrev v2OffAdded : BitVec 64 := 1040#64
abbrev v2OffSeenCtors : BitVec 64 := 1584#64
abbrev v2OffTmpArgs : BitVec 64 := 2096#64
abbrev v2OffTmpIdxs : BitVec 64 := 2352#64
abbrev v2OffUIdxs : BitVec 64 := 2480#64
abbrev v2OffBU : BitVec 64 := 2608#64
abbrev v2OffUVec : BitVec 64 := 3120#64
abbrev v2OffVVec : BitVec 64 := 3632#64
abbrev v2OffXs : BitVec 64 := 4144#64
abbrev v2OffRulesArr : BitVec 64 := 4400#64
abbrev v2OffTcCtx : BitVec 64 := 4912#64

/-! ## 4. Group 1 Compiled WPs (`lkSfV2SyncSrc_fns`, `4/32`) -/

/-- Function `1/32`: `lk_sf_v2_tc_err_to_ad_err` exact mapping `lkSfTcErrToAdErrSpec`. -/
theorem lk_sf_v2_tc_err_to_ad_err_wp (Γ : Env) :
    ∀ xs m Q X, lkSfTcErrToAdErrSpec xs m Q X →
      Func.wp Γ lk_sf_v2_tc_err_to_ad_err.body xs m Q X := by
  dsimp [lk_sf_v2_tc_err_to_ad_err]; rintro ⟨e, ⟨⟩⟩ m Q X h
  unfold Func.wp lk_sf_v2_tc_err_to_ad_err_body
  dsimp only [lkSfTcErrToAdErrSpec, lkSfTcErrToAdErr] at h
  by_cases h13 : e.ule 13#32 = true; · rw [ite_eq_left h13] at h; sym => fsteps
  rw [ite_eq_right h13] at h; have h13f : e.ule 13#32 = false := Bool.eq_false_iff.mpr h13
  by_cases h14 : e = 14#32; · rw [ite_eq_left h14] at h; subst h14; sym => fsteps
  rw [ite_eq_right h14] at h
  by_cases h15 : e = 15#32; · rw [ite_eq_left h15] at h; subst h15; sym => fsteps
  rw [ite_eq_right h15] at h
  by_cases h16 : e = 16#32; · rw [ite_eq_left h16] at h; subst h16; sym => fsteps
  rw [ite_eq_right h16] at h
  by_cases h17 : e = 17#32; · rw [ite_eq_left h17] at h; subst h17; sym => fsteps
  rw [ite_eq_right h17] at h; sym => fsteps

/-- Function `2/32`: `lk_sf_v2_sync_ctx_env` exact bijective `env_ver` cache sync. -/
theorem lk_sf_v2_sync_ctx_env_wp (Γ : Env) {S_clr : Spec [i64] []} (hM : SpecMono S_clr)
    (hClr : Γ.Has "lk_tc_state_clear_caches" S_clr) :
    ∀ xs m Q X, lkSfSyncCtxEnvSpec S_clr xs m Q X →
      Func.wp Γ lk_sf_v2_sync_ctx_env.body xs m Q X := by
  dsimp [lk_sf_v2_sync_ctx_env]; rintro ⟨st, env, ⟨⟩⟩ m Q X h
  unfold Func.wp lk_sf_v2_sync_ctx_env_body; dsimp only [lkSfSyncCtxEnvSpec] at h
  rcases h with ⟨ce, cv, ev, R0, hm0, hbr⟩
  by_cases he0 : env = 0#64
  · subst he0; simp only [↓reduceIte, lkSfMixEnvVer] at hm0 hbr
    by_cases hne : ce ≠ 0#64
    · rw [ite_eq_left hne] at hbr; sym => fsteps; ftactic =>
        refine wp_call_m hClr hM hbr fun () m1 ⟨e1, v1, R1, hm1, hk⟩ => ?_
        sym => fsteps; ftactic => framecalc
    · rw [ite_eq_right hne] at hbr
      have hce0 : ce = 0#64 := Classical.not_not.mp hne; subst hce0
      by_cases hv : cv ≠ 0#64
      · rw [ite_eq_left hv] at hbr; sym => fsteps; ftactic =>
          refine wp_call_m hClr hM hbr fun () m1 ⟨v1, R1, hm1, hk⟩ => ?_
          sym => fsteps; ftactic => framecalc
      · rw [ite_eq_right hv] at hbr
        have hcv0 : cv = 0#64 := Classical.not_not.mp hv; subst hcv0; sym => fsteps
  · simp only [he0, ↓reduceIte, lkSfMixEnvVer] at hm0 hbr
    by_cases hne : ce ≠ env
    · rw [ite_eq_left hne] at hbr; sym => fsteps; ftactic =>
        refine wp_call_m hClr hM hbr fun () m1 ⟨e1, v1, R1, hm1, hk⟩ => ?_
        sym => fsteps; ftactic => framecalc
    · rw [ite_eq_right hne] at hbr
      have hceq : ce = env := Classical.not_not.mp hne; subst ce
      by_cases hv : cv ≠ ev ^^^ env * 0x9E3779B97F4A7C15#64
      · rw [ite_eq_left hv] at hbr; sym => fsteps; ftactic =>
          refine wp_call_m hClr hM hbr fun () m1 ⟨v1, R1, hm1, hk⟩ => ?_
          sym => fsteps; ftactic => framecalc
      · rw [ite_eq_right hv] at hbr
        have hveq : cv = ev ^^^ env * 0x9E3779B97F4A7C15#64 := Classical.not_not.mp hv
        subst hveq; sym => fsteps

/-- CPS spec for `lk_sf_v2_alloc_tc(ctx, env, lctx, safety)` enforcing explicit finite
Option-B clamping `max_rec_depth ∈ [1, 64]` and `fuel ∈ [1, 128]`. -/
@[expose] def lkSfV2AllocTcSpec (S_sync : Spec [i64, i64] [])
    (S_mal : Spec [i64, i64] [i64]) (S_init : Spec [i64, i64, i32, i64, i64, i64] []) :
    Spec [i64, i64, i64, i32] [i64] :=
  fun (ctx, env, lctx, safety, ()) m Q _ =>
    if ctx = 0#64 then Q (0#64, ()) m
    else ∃ (st : BitVec 64) (R0 : Mem 64 → Prop), (cell64 ctx st ⋆ R0) m ∧
      if st = 0#64 then Q (0#64, ()) m
      else lkCps S_sync (st, env, ()) (fun () m1 =>
        ∃ (rt : BitVec 64) (R1 : Mem 64 → Prop), (cell64 st rt ⋆ R1) m1 ∧
        lkCps S_mal (rt, 120#64, ()) (fun (raw, ()) m2 =>
          if raw = 0#64 then Q (0#64, ()) m2
          else ∃ (hooks mrd fuel : BitVec 64) (R2 : Mem 64 → Prop),
            (cell64 (ctx + 8#64) hooks ⋆ cell64 (ctx + 16#64) mrd ⋆
             cell64 (ctx + 24#64) fuel ⋆ R2) m2 ∧
            lkCps S_init
              (raw, st, safety, lkSfV2ClampRecDepth mrd, lkSfV2ClampFuel fuel, hooks, ())
              (fun () m3 =>
                if lctx = 0#64 then Q (raw, ()) m3
                else ∃ (lh : BitVec 64) (R3 : Mem 64 → Prop), (cell64 lctx lh ⋆ R3) m3 ∧
                  lkCps lkIncSpec (lh, ()) (fun () m4 =>
                    ∃ (lh2 ln2 lp2 oh on op : BitVec 64) (R4 : Mem 64 → Prop),
                      (cell64 lctx lh2 ⋆ cell64 (lctx + 8#64) ln2 ⋆ cell64 (lctx + 16#64) lp2 ⋆
                       cell64 (raw + 8#64) oh ⋆ cell64 (raw + 16#64) on ⋆
                       cell64 (raw + 24#64) op ⋆ R4) m4 ∧
                      ∀ m5, (cell64 lctx lh2 ⋆ cell64 (lctx + 8#64) ln2 ⋆
                             cell64 (lctx + 16#64) lp2 ⋆ cell64 (raw + 8#64) lh2 ⋆
                             cell64 (raw + 16#64) ln2 ⋆ cell64 (raw + 24#64) lp2 ⋆ R4) m5 →
                        Q (raw, ()) m5) m3) m2) m1) m

theorem lkSfV2AllocTcSpec_mono {S_sync : Spec [i64, i64] []}
    {S_mal : Spec [i64, i64] [i64]} {S_init : Spec [i64, i64, i32, i64, i64, i64] []}
    (hSy : SpecMono S_sync) (hMa : SpecMono S_mal) (hIn : SpecMono S_init) :
    SpecMono (lkSfV2AllocTcSpec S_sync S_mal S_init) := by
  rintro ⟨ctx, env, lctx, safety, ⟨⟩⟩ m Q1 Q2 _ _ h himp
  dsimp only [lkSfV2AllocTcSpec] at h ⊢
  by_cases hc : ctx = 0#64
  · rw [ite_eq_left hc] at h ⊢; exact himp _ _ h
  · rw [ite_eq_right hc] at h ⊢; rcases h with ⟨st, R0, hm0, hbr⟩
    refine ⟨st, R0, hm0, ?_⟩
    by_cases hs : st = 0#64
    · rw [ite_eq_left hs] at hbr ⊢; exact himp _ _ hbr
    · rw [ite_eq_right hs] at hbr ⊢
      refine lkCps_mono hSy hbr fun () m1 ⟨rt, R1, hm1, hma⟩ => ⟨rt, R1, hm1, ?_⟩
      refine lkCps_mono hMa hma fun ⟨raw, ⟨⟩⟩ m2 h2 => ?_
      by_cases hr : raw = 0#64
      · rw [ite_eq_left hr] at h2 ⊢; exact himp _ _ h2
      · rw [ite_eq_right hr] at h2 ⊢
        rcases h2 with ⟨hk, mrd, fl, R2, hm2, hin⟩
        refine ⟨hk, mrd, fl, R2, hm2, lkCps_mono hIn hin fun () m3 h3 => ?_⟩
        by_cases hl : lctx = 0#64
        · rw [ite_eq_left hl] at h3 ⊢; exact himp _ _ h3
        · rw [ite_eq_right hl] at h3 ⊢
          rcases h3 with ⟨lh, R3, hm3, hinc⟩
          exact ⟨lh, R3, hm3, lkCps_mono lkIncSpec_mono hinc
            fun () m4 ⟨a, b, c, d, e, f, R4, hm4, k⟩ =>
            ⟨a, b, c, d, e, f, R4, hm4, fun m5 hm5 => himp _ _ (k m5 hm5)⟩⟩

/-- Function `3/32`: `lk_sf_v2_alloc_tc` WP enforcing explicit `(64, 128)` budget clamping. -/
theorem lk_sf_v2_alloc_tc_wp (Γ : Env)
    {S_sync : Spec [i64, i64] []} {S_mal : Spec [i64, i64] [i64]}
    {S_init : Spec [i64, i64, i32, i64, i64, i64] []}
    (hSyM : SpecMono S_sync) (hMaM : SpecMono S_mal) (hInM : SpecMono S_init)
    (hSync : Γ.Has "lk_sf_v2_sync_ctx_env" S_sync)
    (hMal : Γ.Has "c0_mheap_malloc" S_mal)
    (hInit : Γ.Has "lk_tc_init" S_init)
    (hInc : Γ.Has "lk_inc" lkIncSpec) :
    ∀ xs m Q X, lkSfV2AllocTcSpec S_sync S_mal S_init xs m Q X →
      Func.wp Γ lk_sf_v2_alloc_tc.body xs m Q X := by
  dsimp [lk_sf_v2_alloc_tc]; rintro ⟨ctx, env, lctx, safety, ⟨⟩⟩ m Q X h
  unfold Func.wp lk_sf_v2_alloc_tc_body; dsimp only [lkSfV2AllocTcSpec] at h
  by_cases hc : ctx = 0#64
  · rw [ite_eq_left hc] at h; subst hc; sym => fsteps
  · rw [ite_eq_right hc] at h; rcases h with ⟨st, R0, hm0, hbr⟩
    by_cases hs : st = 0#64
    · rw [ite_eq_left hs] at hbr; subst hs; sym => fsteps
    · rw [ite_eq_right hs] at hbr; sym => fsteps; ftactic =>
        refine wp_call_m hSync hSyM hbr fun () m1 ⟨rt, R1, hm1, hma⟩ => ?_
        sym => fsteps; ftactic =>
          refine wp_call_m hMal hMaM hma fun ⟨raw, ⟨⟩⟩ m2 h2 => ?_
          by_cases hr : raw = 0#64
          · rw [ite_eq_left hr] at h2; subst hr; sym => fsteps
          · rw [ite_eq_right hr] at h2; rcases h2 with ⟨hk, mrd, fl, R2, hm2, hin⟩
            have hStep : (mrd = 0#64 ∨ (64#64 : BitVec 64).ult mrd = true ∨
                (mrd ≠ 0#64 ∧ (64#64 : BitVec 64).ult mrd = false)) ∧
                (fl = 0#64 ∨ (128#64 : BitVec 64).ult fl = true ∨
                (fl ≠ 0#64 ∧ (128#64 : BitVec 64).ult fl = false)) := by
              constructor
              · by_cases h1 : mrd = 0#64; · exact Or.inl h1
                by_cases h2 : (64#64 : BitVec 64).ult mrd = true; · exact Or.inr (Or.inl h2)
                exact Or.inr (Or.inr ⟨h1, Bool.eq_false_iff.mpr h2⟩)
              · by_cases h1 : fl = 0#64; · exact Or.inl h1
                by_cases h2 : (128#64 : BitVec 64).ult fl = true; · exact Or.inr (Or.inl h2)
                exact Or.inr (Or.inr ⟨h1, Bool.eq_false_iff.mpr h2⟩)
            rcases hStep with ⟨hm1 | hm2' | ⟨hm1, hm2'⟩, hf1 | hf2 | ⟨hf1, hf2⟩⟩
            all_goals simp only [lkSfV2ClampRecDepth, lkSfV2ClampFuel, *, true_or, or_true,
              Bool.false_eq_true, or_self, ↓reduceIte] at hin
            all_goals (
              sym => fsteps; ftactic =>
                refine wp_call_m hInit hInM hin fun () m3 h3 => ?_
                by_cases hl : lctx = 0#64
                · rw [ite_eq_left hl] at h3; subst hl; sym => fsteps
                · rw [ite_eq_right hl] at h3; rcases h3 with ⟨lh, R3, hm3, hinc⟩
                  sym => fsteps; ftactic =>
                    refine wp_call_m hInc lkIncSpec_mono hinc
                      fun () m4 ⟨lh2, ln2, lp2, oh, on, op, R4, hm4, hkQ⟩ => ?_
                    sym => fsteps; ftactic => framecalc)

/-- Function `4/32`: `lk_sf_v2_free_tc` WP (`lk_tc_destroy` + `c0_mheap_free`). -/
theorem lk_sf_v2_free_tc_wp (Γ : Env) {S_dest : Spec [i64] []} {S_free : Spec [i64, i64] []}
    (hDM : SpecMono S_dest) (hFM : SpecMono S_free)
    (hDest : Γ.Has "lk_tc_destroy" S_dest) (hFree : Γ.Has "c0_mheap_free" S_free) :
    ∀ xs m Q X, lkSfFreeTcSpec S_dest S_free xs m Q X →
      Func.wp Γ lk_sf_v2_free_tc.body xs m Q X := by
  dsimp [lk_sf_v2_free_tc]; rintro ⟨tc, ⟨⟩⟩ m Q X h
  unfold Func.wp lk_sf_v2_free_tc_body; dsimp only [lkSfFreeTcSpec] at h
  by_cases h0 : tc = 0#64
  · rw [ite_eq_left h0] at h; subst h0; sym => fsteps
  · rw [ite_eq_right h0] at h; rcases h with ⟨st, rt, R, hm, hd⟩
    sym => fsteps; ftactic =>
      refine wp_call_m hDest hDM hd fun () m1 hf => ?_
      sym => fsteps; ftactic =>
        exact wp_call_m hFree hFM hf fun () m2 hq => by sym => fsteps

/-! ## 5. Group 2 Compiled WPs (`lkSfV2IndHelperSrc_fns`, `5..12` of `32`) -/

/-- Loop CPS spec for `lk_v2_ind_dec_arr(rt, arr, n)` starting at index `i` with `fuel` steps. -/
@[expose] def v2IndDecArrLoop (Γc : Env) (rt arr n : BitVec 64) (Q : Mem 64 → Prop) :
    Nat → BitVec 64 → Mem 64 → Prop
  | 0, i, m => ¬ (i.ult n = true) ∧ Q m
  | k + 1, i, m =>
      if i.ult n = true then
        v2Rd64 (arr + i * 8#64) (fun o =>
          v2Wr64 (arr + i * 8#64) 0#64 (fun m1 =>
            if o = 0#64 then v2IndDecArrLoop Γc rt arr n Q k (i + 1#64) m1
            else v2Call Γc "lk_dec" [i64, i64] [i32] (rt, o, ())
              (fun _ m2 => v2IndDecArrLoop Γc rt arr n Q k (i + 1#64) m2) m1)) m
      else Q m

/-- CPS spec for `lk_v2_ind_dec_arr(rt, arr, n)`. -/
@[expose] def v2IndDecArrSpec (Γc : Env) : Spec [i64, i64, i64] [] :=
  fun (rt, arr, n, ()) m Q _ => ∃ k, v2IndDecArrLoop Γc rt arr n (Q ()) k 0#64 m

/-- Function `5/32`: `lk_v2_ind_dec_arr` WP. -/
theorem lk_v2_ind_dec_arr_wp {Γ Γc : Env} (hsub : v2EnvSub Γc Γ) :
    ∀ xs m Q X, v2IndDecArrSpec Γc xs m Q X →
      Func.wp Γ lk_v2_ind_dec_arr.body xs m Q X := by
  dsimp [lk_v2_ind_dec_arr]; rintro ⟨rt, arr, n, ⟨⟩⟩ m Q X ⟨k0, hk0⟩
  unfold Func.wp lk_v2_ind_dec_arr_body
  sym => fsteps; ftactic =>
    refine wp_loop_group (ts := [i64])
      (fun k xs ml => v2IndDecArrLoop Γc rt arr n (Q ()) k xs.1 ml) ?_ ?_
    · intro J k ⟨i, ⟨⟩⟩ ml ih hL
      cases k with
      | zero =>
        rcases hL with ⟨hge, hq⟩
        have hgf : i.ult n = false := Bool.eq_false_iff.mpr hge
        sym => fsteps
      | succ k' =>
        dsimp only [v2IndDecArrLoop] at hL
        by_cases hlt : i.ult n = true
        · rw [ite_eq_left hlt] at hL
          sym => fsteps; ftactic =>
            refine wp_v2Rd64 hL fun o hW => ?_
            sym => fsteps; ftactic =>
              refine wp_v2Wr64 hW fun m1 hBr => ?_
              by_cases ho : o = 0#64
              · subst ho; rw [ite_eq_left rfl] at hBr
                sym => fsteps; ftactic => exact ih k' (i + 1#64, ()) m1 (Nat.lt_succ_self _) hBr
              · rw [ite_eq_right ho] at hBr
                sym => fsteps; ftactic =>
                  refine wp_v2Call hsub hBr fun _ m2 hN => ?_
                  sym => fsteps; ftactic =>
                    exact ih k' (i + 1#64, ()) m2 (Nat.lt_succ_self _) hN
        · rw [ite_eq_right hlt] at hL
          have hgf : i.ult n = false := Bool.eq_false_iff.mpr hlt
          sym => fsteps
    · intro J hJ; exact hJ k0 (0#64, ()) m hk0

/-- Loop CPS spec for byte-packing in `lk_v2_ind_mk_short_str`. -/
@[expose] def v2IndShortStrLoop (w_le len d : BitVec 64) (Q : Mem 64 → Prop) :
    Nat → BitVec 64 → Mem 64 → Prop
  | 0, i, m => ¬ (i.ult len = true) ∧ Q m
  | k + 1, i, m =>
      if i.ult len = true then
        let b : BitVec 8 := ((w_le >>> ((i <<< 3#64).toNat % 64)) &&& 255#64).setWidth 8
        v2Wr8 (d + i) b (v2IndShortStrLoop w_le len d Q k (i + 1#64)) m
      else Q m

/-- CPS spec for `lk_v2_ind_mk_short_str(rt, w_le, len)`. -/
@[expose] def v2IndMkShortStrSpec (Γc : Env) : Spec [i64, i64, i64] [i64] :=
  fun (rt, w_le, len, ()) m Q _ =>
    v2Call1 Γc "lk_alloc_string" [i64, i64, i64, i64] i64
      (rt, len + 1#64, len + 1#64, len, ())
      (fun s m1 =>
        if s = 0#64 then Q (0#64, ()) m1
        else ∃ k, v2IndShortStrLoop w_le len (s + 32#64)
          (v2Wr8 (s + 32#64 + len) 0#8 (Q (s, ()))) k 0#64 m1) m

/-- Function `6/32`: `lk_v2_ind_mk_short_str` WP. -/
theorem lk_v2_ind_mk_short_str_wp {Γ Γc : Env} (hsub : v2EnvSub Γc Γ) :
    ∀ xs m Q X, v2IndMkShortStrSpec Γc xs m Q X →
      Func.wp Γ lk_v2_ind_mk_short_str.body xs m Q X := by
  dsimp [lk_v2_ind_mk_short_str]; rintro ⟨rt, w_le, len, ⟨⟩⟩ m Q X h
  unfold Func.wp lk_v2_ind_mk_short_str_body; dsimp only [v2IndMkShortStrSpec] at h
  sym => fsteps; ftactic =>
    refine wp_v2Call1 hsub h fun s m1 hs => ?_
    by_cases hs0 : s = 0#64
    · subst hs0; rw [ite_eq_left rfl] at hs; sym => fsteps
    · rw [ite_eq_right hs0] at hs; rcases hs with ⟨k0, hk0⟩
      sym => fsteps; ftactic =>
        refine wp_loop_group (ts := [i64])
          (fun k xs ml => v2IndShortStrLoop w_le len (s + 32#64)
            (v2Wr8 (s + 32#64 + len) 0#8 (Q (s, ()))) k xs.1 ml) ?_ ?_
        · intro J k ⟨i, ⟨⟩⟩ ml ih hL
          cases k with
          | zero =>
            rcases hL with ⟨hge, hW⟩
            have hgf : i.ult len = false := Bool.eq_false_iff.mpr hge
            sym => fsteps; ftactic =>
              exact wp_v2Wr8 hW fun m2 hq => by sym => fsteps
          | succ k' =>
            dsimp only [v2IndShortStrLoop] at hL
            by_cases hlt : i.ult len = true
            · rw [ite_eq_left hlt] at hL
              sym => fsteps; ftactic =>
                refine wp_v2Wr8 hL fun m2 hN => ?_
                sym => fsteps; ftactic =>
                  exact ih k' (i + 1#64, ()) m2 (Nat.lt_succ_self _) hN
            · rw [ite_eq_right hlt] at hL
              have hgf : i.ult len = false := Bool.eq_false_iff.mpr hlt
              sym => fsteps; ftactic =>
                exact wp_v2Wr8 hL fun m2 hq => by sym => fsteps
        · intro J hJ; exact hJ k0 (0#64, ()) m1 hk0

/-- CPS spec for `lk_v2_ind_mk_short_name(rt, w_le, len)`. -/
@[expose] def v2IndMkShortNameSpec (Γc : Env) : Spec [i64, i64, i64] [i64] :=
  fun (rt, w_le, len, ()) m Q _ =>
    v2Call1 Γc "lk_v2_ind_mk_short_str" [i64, i64, i64] i64 (rt, w_le, len, ())
      (fun s m1 =>
        if s = 0#64 then Q (0#64, ()) m1
        else v2Call1 Γc "lk_name_anon" [] i64 ()
          (fun a m2 => v2Call1 Γc "lk_name_mk_str" [i64, i64, i64] i64 (rt, a, s, ())
            (fun r m3 => Q (r, ()) m3) m2) m1) m

/-- Function `7/32`: `lk_v2_ind_mk_short_name` WP. -/
theorem lk_v2_ind_mk_short_name_wp {Γ Γc : Env} (hsub : v2EnvSub Γc Γ) :
    ∀ xs m Q X, v2IndMkShortNameSpec Γc xs m Q X →
      Func.wp Γ lk_v2_ind_mk_short_name.body xs m Q X := by
  dsimp [lk_v2_ind_mk_short_name]; rintro ⟨rt, w_le, len, ⟨⟩⟩ m Q X h
  unfold Func.wp lk_v2_ind_mk_short_name_body; dsimp only [v2IndMkShortNameSpec] at h
  sym => fsteps; ftactic =>
    refine wp_v2Call1 hsub h fun s m1 hs => ?_
    by_cases hs0 : s = 0#64
    · subst hs0; rw [ite_eq_left rfl] at hs; sym => fsteps
    · rw [ite_eq_right hs0] at hs
      sym => fsteps; ftactic =>
        refine wp_v2Call1 hsub hs fun a m2 ha => ?_
        sym => fsteps; ftactic =>
          exact wp_v2Call1 hsub ha fun r m3 hr => by sym => fsteps

/-- Loop CPS spec for `lk_v2_ind_name_in_list(pool, xs, target)`. -/
@[expose] def v2IndNameInListLoop (Γc : Env) (pool target : BitVec 64) (Q : Post [i32]) :
    Nat → BitVec 64 → Mem 64 → Prop
  | 0, xs, m =>
      v2Call1 Γc "lk_is_scalar" [i64] i32 (xs, ())
        (fun sc m1 => sc ≠ 0#32 ∧ Q (0#32, ()) m1) m
  | k + 1, xs, m =>
      v2Call1 Γc "lk_is_scalar" [i64] i32 (xs, ())
        (fun sc m1 =>
          if sc = 0#32 then
            v2Call1 Γc "lk_ctor_get" [i64, i32] i64 (xs, 0#32, ())
              (fun hd m2 =>
                v2Call1 Γc "lk_name_eq" [i64, i64, i64] i32 (pool, hd, target, ())
                  (fun eq m3 =>
                    if eq ≠ 0#32 then Q (1#32, ()) m3
                    else v2Call1 Γc "lk_ctor_get" [i64, i32] i64 (xs, 1#32, ())
                      (fun tl m4 => v2IndNameInListLoop Γc pool target Q k tl m4) m3) m2) m1
          else Q (0#32, ()) m1) m

/-- CPS spec for `lk_v2_ind_name_in_list(pool, xs, target)`. -/
@[expose] def v2IndNameInListSpec (Γc : Env) : Spec [i64, i64, i64] [i32] :=
  fun (pool, xs, target, ()) m Q _ => ∃ k, v2IndNameInListLoop Γc pool target Q k xs m

/-- Function `8/32`: `lk_v2_ind_name_in_list` WP. -/
theorem lk_v2_ind_name_in_list_wp {Γ Γc : Env} (hsub : v2EnvSub Γc Γ) :
    ∀ xs m Q X, v2IndNameInListSpec Γc xs m Q X →
      Func.wp Γ lk_v2_ind_name_in_list.body xs m Q X := by
  dsimp [lk_v2_ind_name_in_list]; rintro ⟨pool, xs0, target, ⟨⟩⟩ m Q X ⟨k0, hk0⟩
  unfold Func.wp lk_v2_ind_name_in_list_body
  sym => fsteps; ftactic =>
    refine wp_loop_group (ts := [i64])
      (fun k xs ml => v2IndNameInListLoop Γc pool target Q k xs.1 ml) ?_ ?_
    · intro J k ⟨xs, ⟨⟩⟩ ml ih hL
      cases k with
      | zero =>
        dsimp only [v2IndNameInListLoop] at hL
        sym => fsteps; ftactic =>
          refine wp_v2Call1 hsub hL fun sc m1 ⟨hne, hq⟩ => ?_
          sym => fsteps
      | succ k' =>
        dsimp only [v2IndNameInListLoop] at hL
        sym => fsteps; ftactic =>
          refine wp_v2Call1 hsub hL fun sc m1 hsc => ?_
          by_cases h0 : sc = 0#32
          · subst h0; rw [ite_eq_left rfl] at hsc
            sym => fsteps; ftactic =>
              refine wp_v2Call1 hsub hsc fun hd m2 hhd => ?_
              sym => fsteps; ftactic =>
                refine wp_v2Call1 hsub hhd fun eq m3 heq => ?_
                by_cases hne : eq ≠ 0#32
                · rw [ite_eq_left hne] at heq; sym => fsteps
                · rw [ite_eq_right hne] at heq
                  have he0 : eq = 0#32 := Classical.not_not.mp hne; subst he0
                  sym => fsteps; ftactic =>
                    refine wp_v2Call1 hsub heq fun tl m4 htl => ?_
                    sym => fsteps; ftactic =>
                      exact ih k' (tl, ()) m4 (Nat.lt_succ_self _) htl
          · rw [ite_eq_right h0] at hsc; sym => fsteps
    · intro J hJ; exact hJ k0 (xs0, ()) m hk0

/-- Loop CPS spec for `lk_v2_ind_check_dup_lparams(pool, lparams)`. -/
@[expose] def v2IndCheckDupLParamsLoop (Γc : Env) (pool : BitVec 64) (Q : Post [i32]) :
    Nat → BitVec 64 → Mem 64 → Prop
  | 0, cur, m =>
      v2Call1 Γc "lk_is_scalar" [i64] i32 (cur, ())
        (fun sc m1 => sc ≠ 0#32 ∧ Q (0#32, ()) m1) m
  | k + 1, cur, m =>
      v2Call1 Γc "lk_is_scalar" [i64] i32 (cur, ())
        (fun sc m1 =>
          if sc = 0#32 then
            v2Call1 Γc "lk_ctor_get" [i64, i32] i64 (cur, 0#32, ())
              (fun p m2 =>
                v2Call1 Γc "lk_ctor_get" [i64, i32] i64 (cur, 1#32, ())
                  (fun tl m3 =>
                    v2Call1 Γc "lk_v2_ind_name_in_list" [i64, i64, i64] i32 (pool, tl, p, ())
                      (fun hit m4 =>
                        if hit ≠ 0#32 then Q (4#32, ()) m4
                        else v2IndCheckDupLParamsLoop Γc pool Q k tl m4) m3) m2) m1
          else Q (0#32, ()) m1) m

/-- CPS spec for `lk_v2_ind_check_dup_lparams(pool, lparams)`. -/
@[expose] def v2IndCheckDupLParamsSpec (Γc : Env) : Spec [i64, i64] [i32] :=
  fun (pool, lps, ()) m Q _ => ∃ k, v2IndCheckDupLParamsLoop Γc pool Q k lps m

/-- Function `9/32`: `lk_v2_ind_check_dup_lparams` WP. -/
theorem lk_v2_ind_check_dup_lparams_wp {Γ Γc : Env} (hsub : v2EnvSub Γc Γ) :
    ∀ xs m Q X, v2IndCheckDupLParamsSpec Γc xs m Q X →
      Func.wp Γ lk_v2_ind_check_dup_lparams.body xs m Q X := by
  dsimp [lk_v2_ind_check_dup_lparams]; rintro ⟨pool, lps, ⟨⟩⟩ m Q X ⟨k0, hk0⟩
  unfold Func.wp lk_v2_ind_check_dup_lparams_body
  sym => fsteps; ftactic =>
    refine wp_loop_group (ts := [i64])
      (fun k xs ml => v2IndCheckDupLParamsLoop Γc pool Q k xs.1 ml) ?_ ?_
    · intro J k ⟨cur, ⟨⟩⟩ ml ih hL
      cases k with
      | zero =>
        dsimp only [v2IndCheckDupLParamsLoop] at hL
        sym => fsteps; ftactic =>
          refine wp_v2Call1 hsub hL fun sc m1 ⟨hne, hq⟩ => ?_
          sym => fsteps
      | succ k' =>
        dsimp only [v2IndCheckDupLParamsLoop] at hL
        sym => fsteps; ftactic =>
          refine wp_v2Call1 hsub hL fun sc m1 hsc => ?_
          by_cases h0 : sc = 0#32
          · subst h0; rw [ite_eq_left rfl] at hsc
            sym => fsteps; ftactic =>
              refine wp_v2Call1 hsub hsc fun p m2 hp => ?_
              sym => fsteps; ftactic =>
                refine wp_v2Call1 hsub hp fun tl m3 htl => ?_
                sym => fsteps; ftactic =>
                  refine wp_v2Call1 hsub htl fun hit m4 hhit => ?_
                  by_cases hne : hit ≠ 0#32
                  · rw [ite_eq_left hne] at hhit; sym => fsteps
                  · rw [ite_eq_right hne] at hhit
                    have hhi0 : hit = 0#32 := Classical.not_not.mp hne; subst hhi0
                    sym => fsteps; ftactic =>
                      exact ih k' (tl, ()) m4 (Nat.lt_succ_self _) hhit
          · rw [ite_eq_right h0] at hsc; sym => fsteps
    · intro J hJ; exact hJ k0 (lps, ()) m hk0

/-- CPS spec for `lk_v2_ind_check_no_mvar_fvar(e)`. -/
@[expose] def v2IndCheckNoMVarFVarSpec (Γc : Env) : Spec [i64] [i32] :=
  fun (e, ()) m Q _ =>
    if e = 0#64 then Q (13#32, ()) m
    else
      v2Call1 Γc "lk_is_scalar" [i64] i32 (e, ()) (fun sc m1 =>
        if sc ≠ 0#32 then Q (13#32, ()) m1
        else v2Rd64 e (fun hdr m2 =>
          let tag : BitVec 32 := (hdr >>> 56).setWidth 32
          let cs : BitVec 64 := (hdr >>> 32) &&& 0xFFFF#64
          let no : BitVec 64 := (hdr >>> 48) &&& 255#64
          if tag = 2#32 ∨ tag = 1#32 ∨ (11#32 : BitVec 32).ult tag = true then
            Q (13#32, ()) m2
          else if cs.ult (16#64 + (no <<< 3)) = true then Q (13#32, ()) m2
          else v2Call1 Γc "lk_expr_has_mvar" [i64] i32 (e, ()) (fun hm m3 =>
            if hm ≠ 0#32 then Q (13#32, ()) m3
            else v2Call1 Γc "lk_expr_has_fvar" [i64] i32 (e, ()) (fun hf m4 =>
              if hf ≠ 0#32 then Q (13#32, ()) m4 else Q (0#32, ()) m4) m3) m2) m1) m

/-- Function `10/32`: `lk_v2_ind_check_no_mvar_fvar` WP. -/
theorem lk_v2_ind_check_no_mvar_fvar_wp {Γ Γc : Env} (hsub : v2EnvSub Γc Γ) :
    ∀ xs m Q X, v2IndCheckNoMVarFVarSpec Γc xs m Q X →
      Func.wp Γ lk_v2_ind_check_no_mvar_fvar.body xs m Q X := by
  dsimp [lk_v2_ind_check_no_mvar_fvar]; rintro ⟨e, ⟨⟩⟩ m Q X h
  unfold Func.wp lk_v2_ind_check_no_mvar_fvar_body; dsimp only [v2IndCheckNoMVarFVarSpec] at h
  by_cases he0 : e = 0#64
  · subst he0; rw [ite_eq_left rfl] at h; sym => fsteps
  · rw [ite_eq_right he0] at h
    sym => fsteps; ftactic =>
      refine wp_v2Call1 hsub h fun sc m1 hsc => ?_
      by_cases hne : sc ≠ 0#32
      · rw [ite_eq_left hne] at hsc; sym => fsteps
      · rw [ite_eq_right hne] at hsc
        have hsc0 : sc = 0#32 := Classical.not_not.mp hne; subst hsc0
        sym => fsteps; ftactic =>
          refine wp_v2Rd64 hsc fun hdr hhdr => ?_
          by_cases ht2 : (hdr >>> 56).setWidth 32 = 2#32
          · rw [ite_eq_left (Or.inl ht2)] at hhdr; sym => fsteps
          · by_cases ht1 : (hdr >>> 56).setWidth 32 = 1#32
            · rw [ite_eq_left (Or.inr (Or.inl ht1))] at hhdr; sym => fsteps
            · by_cases ht11 : (11#32 : BitVec 32).ult ((hdr >>> 56).setWidth 32) = true
              · rw [ite_eq_left (Or.inr (Or.inr ht11))] at hhdr
                have ht11' : (11#32 : BitVec 32).toNat < ((hdr >>> 56).setWidth 32).toNat := by
                  simpa [BitVec.ult] using ht11
                sym => fsteps
              · have ht11f : (11#32 : BitVec 32).ult ((hdr >>> 56).setWidth 32) = false :=
                  Bool.eq_false_iff.mpr ht11
                have ht11n : ¬ ((11#32 : BitVec 32).toNat < ((hdr >>> 56).setWidth 32).toNat) := by
                  simpa [BitVec.ult] using ht11
                rw [ite_eq_right (by rintro (h | h | h); exact ht2 h; exact ht1 h; exact ht11 h)]
                  at hhdr
                by_cases hcs :
                    ((hdr >>> 32) &&& 0xFFFF#64).ult
                      (16#64 + (((hdr >>> 48) &&& 255#64) <<< 3)) = true
                · rw [ite_eq_left hcs] at hhdr
                  have hcs' : ((hdr >>> 32) &&& 0xFFFF#64).toNat <
                      (16#64 + (((hdr >>> 48) &&& 255#64) <<< 3)).toNat := by
                    simpa [BitVec.ult] using hcs
                  sym => fsteps
                · have hcsn : ¬ (((hdr >>> 32) &&& 0xFFFF#64).toNat <
                      (16#64 + (((hdr >>> 48) &&& 255#64) <<< 3)).toNat) := by
                    simpa [BitVec.ult] using hcs
                  rw [ite_eq_right hcs] at hhdr
                  sym => fsteps; ftactic =>
                    refine wp_v2Call1 hsub hhdr fun hm m3 hhm => ?_
                    by_cases hmn : hm ≠ 0#32
                    · rw [ite_eq_left hmn] at hhm; sym => fsteps
                    · rw [ite_eq_right hmn] at hhm
                      have hm0 : hm = 0#32 := Classical.not_not.mp hmn; subst hm0
                      sym => fsteps; ftactic =>
                        refine wp_v2Call1 hsub hhm fun hf m4 hhf => ?_
                        by_cases hfn : hf ≠ 0#32
                        · rw [ite_eq_left hfn] at hhf; sym => fsteps
                        · rw [ite_eq_right hfn] at hhf
                          have hf0 : hf = 0#32 := Classical.not_not.mp hfn; subst hf0
                          sym => fsteps

/-- Loop CPS spec for `lk_v2_ind_mk_app_n(rt, fn_owned, n, args)`. -/
@[expose] def v2IndMkAppNLoop (Γc : Env) (rt n args : BitVec 64) (Q : Post [i64]) :
    Nat → BitVec 64 → BitVec 64 → Mem 64 → Prop
  | 0, acc, i, m => ¬ (i.ult n = true) ∧ Q (acc, ()) m
  | k + 1, acc, i, m =>
      if i.ult n = true then
        v2Rd64 (args + i * 8#64) (fun a =>
          v2Call0 Γc "lk_inc" [i64] (a, ()) (fun m1 =>
            v2Call1 Γc "lk_expr_mk_app" [i64, i64, i64] i64 (rt, acc, a, ()) (fun acc' m2 =>
              if acc' = 0#64 then Q (0#64, ()) m2
              else v2IndMkAppNLoop Γc rt n args Q k acc' (i + 1#64) m2) m1)) m
      else Q (acc, ()) m

/-- CPS spec for `lk_v2_ind_mk_app_n(rt, fn_owned, n, args)`. -/
@[expose] def v2IndMkAppNSpec (Γc : Env) : Spec [i64, i64, i64, i64] [i64] :=
  fun (rt, fn_owned, n, args, ()) m Q _ =>
    ∃ k, v2IndMkAppNLoop Γc rt n args Q k fn_owned 0#64 m

/-- Function `11/32`: `lk_v2_ind_mk_app_n` WP. -/
theorem lk_v2_ind_mk_app_n_wp {Γ Γc : Env} (hsub : v2EnvSub Γc Γ) :
    ∀ xs m Q X, v2IndMkAppNSpec Γc xs m Q X →
      Func.wp Γ lk_v2_ind_mk_app_n.body xs m Q X := by
  dsimp [lk_v2_ind_mk_app_n]; rintro ⟨rt, fn0, n, args, ⟨⟩⟩ m Q X ⟨k0, hk0⟩
  unfold Func.wp lk_v2_ind_mk_app_n_body
  sym => fsteps; ftactic =>
    refine wp_loop_group (ts := [i64, i64])
      (fun k xs ml => v2IndMkAppNLoop Γc rt n args Q k xs.1 xs.2.1 ml) ?_ ?_
    · intro J k ⟨acc, i, ⟨⟩⟩ ml ih hL
      cases k with
      | zero =>
        rcases hL with ⟨hge, hq⟩
        have hgf : i.ult n = false := Bool.eq_false_iff.mpr hge
        sym => fsteps
      | succ k' =>
        dsimp only [v2IndMkAppNLoop] at hL
        by_cases hlt : i.ult n = true
        · rw [ite_eq_left hlt] at hL
          sym => fsteps; ftactic =>
            refine wp_v2Rd64 hL fun a ha => ?_
            sym => fsteps; ftactic =>
              refine wp_v2Call0 hsub ha fun m1 hm1 => ?_
              sym => fsteps; ftactic =>
                refine wp_v2Call1 hsub hm1 fun acc' m2 hm2 => ?_
                by_cases ha0 : acc' = 0#64
                · subst ha0; rw [ite_eq_left rfl] at hm2; sym => fsteps
                · rw [ite_eq_right ha0] at hm2
                  sym => fsteps; ftactic =>
                    exact ih k' (acc', i + 1#64, ()) m2 (Nat.lt_succ_self _) hm2
        · rw [ite_eq_right hlt] at hL
          have hgf : i.ult n = false := Bool.eq_false_iff.mpr hlt
          sym => fsteps
    · intro J hJ; exact hJ k0 (fn0, 0#64, ()) m hk0


end

#assert_std3 v2EnvSub
#assert_std3 v2Call
#assert_std3 v2Call1
#assert_std3 v2Call0
#assert_std3 v2Rd64
#assert_std3 v2Rd32
#assert_std3 v2Wr64
#assert_std3 v2Wr32
#assert_std3 v2Wr8
#assert_std3 v2EnvSub_refl
#assert_std3 v2EnvSub_trans
#assert_std3 v2Call_mono
#assert_std3 v2Call1_mono
#assert_std3 v2Call_intro
#assert_std3 v2Call_envSub
#assert_std3 v2Rd64_mono
#assert_std3 v2Rd32_mono
#assert_std3 v2Wr64_mono
#assert_std3 v2Wr32_mono
#assert_std3 v2Wr8_mono
#assert_std3 wp_v2Call
#assert_std3 wp_v2Call1
#assert_std3 wp_v2Call0
#assert_std3 wp_v2Rd64
#assert_std3 wp_v2Rd32
#assert_std3 wp_v2Wr64
#assert_std3 wp_v2Wr32
#assert_std3 wp_v2Wr8
#assert_std3 wp_v2Add
#assert_std3 wp_v2Sub
#assert_std3 wp_v2Mul
#assert_std3 wp_v2JnzT
#assert_std3 wp_v2JnzF
#assert_std3 wp_v2CmpBits
#assert_std3 wp_v2Eq64
#assert_std3 wp_v2Ne64
#assert_std3 wp_v2Ne64v
#assert_std3 wp_v2Eq32
#assert_std3 wp_v2Ne32
#assert_std3 wp_v2Ult64
#assert_std3 wp_v2Ult64i
#assert_std3 wp_v2Uge64
#assert_std3 wp_v2Ugt64
#assert_std3 wp_v2Rd64_off
#assert_std3 wp_v2Rd32_off
#assert_std3 wp_v2Wr64_off
#assert_std3 wp_v2Wr32_off
#assert_std3 wp_v2Rd64_arr
#assert_std3 wp_v2Wr64_arr
#assert_std3 wp_v2Rd64_idx
#assert_std3 wp_v2Wr64_idx
#assert_std3 sfV2SimpleIndEnv
#assert_std3 sfV2SimpleIndEnv_xFree
#assert_std3 sfV2SimpleIndEnv_base_le
#assert_std3 lkSfV2ClampRecDepth
#assert_std3 lkSfV2ClampFuel
#assert_std3 lkSfV2ClampRecDepth_bounds
#assert_std3 lkSfV2ClampFuel_bounds
#assert_std3 lk_sf_v2_tc_err_to_ad_err_wp
#assert_std3 lk_sf_v2_sync_ctx_env_wp
#assert_std3 lkSfV2AllocTcSpec
#assert_std3 lkSfV2AllocTcSpec_mono
#assert_std3 lk_sf_v2_alloc_tc_wp
#assert_std3 lk_sf_v2_free_tc_wp
#assert_std3 v2IndDecArrLoop
#assert_std3 v2IndDecArrSpec
#assert_std3 lk_v2_ind_dec_arr_wp
#assert_std3 v2IndShortStrLoop
#assert_std3 v2IndMkShortStrSpec
#assert_std3 lk_v2_ind_mk_short_str_wp
#assert_std3 v2IndMkShortNameSpec
#assert_std3 lk_v2_ind_mk_short_name_wp
#assert_std3 v2IndNameInListLoop
#assert_std3 v2IndNameInListSpec
#assert_std3 lk_v2_ind_name_in_list_wp
#assert_std3 v2IndCheckDupLParamsLoop
#assert_std3 v2IndCheckDupLParamsSpec
#assert_std3 lk_v2_ind_check_dup_lparams_wp
#assert_std3 v2IndCheckNoMVarFVarSpec
#assert_std3 lk_v2_ind_check_no_mvar_fvar_wp
#assert_std3 v2IndMkAppNLoop
#assert_std3 v2IndMkAppNSpec
#assert_std3 lk_v2_ind_mk_app_n_wp
#assert_std3 v2Add
#assert_std3 v2Sub
#assert_std3 v2Mul
#assert_std3 v2Cmp
#assert_std3 v2IndStSize
#assert_std3 v2OffRt
#assert_std3 v2OffPool
#assert_std3 v2OffEnv
#assert_std3 v2OffTcSt
#assert_std3 v2OffHooks
#assert_std3 v2OffLParams
#assert_std3 v2OffNParams
#assert_std3 v2OffIndType
#assert_std3 v2OffIndName
#assert_std3 v2OffOrigTy
#assert_std3 v2OffCtors
#assert_std3 v2OffNCtors
#assert_std3 v2OffLevels
#assert_std3 v2OffIndConst
#assert_std3 v2OffResultLevel
#assert_std3 v2OffElimLevel
#assert_std3 v2OffRecName
#assert_std3 v2OffIsNotZero
#assert_std3 v2OffIsImpred
#assert_std3 v2OffIsK
#assert_std3 v2OffHasProjs
#assert_std3 v2OffHasEta
#assert_std3 v2OffHasLargeElim
#assert_std3 v2OffIsRec
#assert_std3 v2OffTmpErr
#assert_std3 v2OffLctx
#assert_std3 v2OffLctxNum
#assert_std3 v2OffLctxPool
#assert_std3 v2OffNgen
#assert_std3 v2OffNParamsInit
#assert_std3 v2OffNIndices
#assert_std3 v2OffNIndicesInit
#assert_std3 v2OffMMajor
#assert_std3 v2OffMC
#assert_std3 v2OffNMinors
#assert_std3 v2OffNAdded
#assert_std3 v2OffTmpFvar
#assert_std3 v2OffParams
#assert_std3 v2OffIndices
#assert_std3 v2OffMinors
#assert_std3 v2OffAdded
#assert_std3 v2OffSeenCtors
#assert_std3 v2OffTmpArgs
#assert_std3 v2OffTmpIdxs
#assert_std3 v2OffUIdxs
#assert_std3 v2OffBU
#assert_std3 v2OffUVec
#assert_std3 v2OffVVec
#assert_std3 v2OffXs
#assert_std3 v2OffRulesArr
#assert_std3 v2OffTcCtx

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2SimpleIndSoundBase
