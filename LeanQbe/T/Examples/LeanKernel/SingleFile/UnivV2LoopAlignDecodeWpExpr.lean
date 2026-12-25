/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2LoopAlignDecodeWpDec
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivDecodeHelpersWp4
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.Loop
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# V2 Loop Invariant Alignment — No-Tag-13 `lk_sf_dec_expr_{one,s}` WPs on `lkDecodeModelV2NoMd`
(`SingleFile/UnivV2LoopAlignDecodeWpExpr`)

100% architecture-free (`0` ISA imports `#eval` guard, `set_option framecalc.check true`,
`set_option autoImplicit false`, `XPost := False`, `<= std3`, `100%` direct `#assert_std3`,
`0` `sorry`, `0` `unsafe`, `0` `maxHeartbeats`, **ZERO new public/open
`structure`/`inductive`/`class`/`abbrev .*Hyp`**):

1. `univDecExprOneNo13Spec` & `lk_sf_dec_expr_one_v2NoMd_wp`: lifts `lk_sf_dec_expr_one` onto
   `lkDecodeModelV2NoMd` whenever the next cursor byte is `≠ 13` (reusing
   `UnivDecodeHelpersWp4.lk_sf_dec_expr_one_univ_wp` via `wp_and_wpGuard_transfer` — ZERO
   duplication of tags `0, 3..12`!).
2. `univDecExprsNo13Spec` & `lk_sf_dec_exprs_no13_wp`: lifts `lk_sf_dec_exprs` onto
   `lkDecodeModelV2NoMd` whenever `sfExprsNoTag13Aux nn nl ne 0 (bs.drop pos) = true`
   (using `sfExprsNoTag13Aux_step_ne13`!).
3. Pure header-skipping bridges `sfExprsNoTag13Aux_of_lksf` and `sfExprsNoTag13Aux_of_lkmv`
   (combining `sfSkipNames_of_dec` and `sfSkipLevels_of_dec`).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2LoopAlignDecodeWpExpr

open _root_.Std _root_.Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Index64 LeanQbe.T.Rep LeanQbe.T.Native
open Core.Spec Env.Spec
open SingleFile.Decode SingleFile.FullWpDecode
open SingleFile.UnivDecodeHelpersWp SingleFile.UnivDecodeHelpersWp2 SingleFile.UnivDecodeHelpersWp3
open SingleFile.UnivDecodeHelpersWp4
open SingleFile.UnivV2LoopInvAlignState
open SingleFile.UnivV2LoopAlignDecodeWpOps
open SingleFile.UnivV2LoopAlignDecodeWpDec
open scoped LeanQbe.T.FC

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivV2LoopAlignDecodeWpExpr leaked arch imports: {arch.toList}"

public section

/-! ## 1. No-Tag-13 `lk_sf_dec_expr_one` Spec & WP (`wp_and_wpGuard_transfer`) -/

/-- No-`.mdata` (`tag ≠ 13`) single-expression decoder spec over any `M : DecodeModel`. -/
@[expose] def univDecExprOneNo13Spec (M : DecodeModel) : Spec [i64, i64, i64, i64] [i64] :=
  fun (rt, c, tbl, curI, ()) m Q _ =>
    ∃ (buf : BitVec 64) (bs : List UInt8) (pos : Nat) (pad : BitVec 32)
      (st : M.St) (np nn lp nl ep ne : BitVec 64)
      (nps lps eps : List (BitVec 64))
      (nvs : Array LkName) (lvs : Array LkLevel) (evs : Array LkExpr)
      (roots : Bag) (R : Mem 64 → Prop),
      pos ≤ bs.length ∧ bs.length < 2 ^ 64 ∧
      (∀ b tl, bs.drop pos = b :: tl → b.toNat ≠ 13) ∧
      nn.toNat * 8 < 2 ^ 64 ∧ nl.toNat * 8 < 2 ^ 64 ∧ ne.toNat * 8 < 2 ^ 64 ∧
      nps.length = nn.toNat ∧ nvs.size = nn.toNat ∧
      lps.length = nl.toNat ∧ lvs.size = nl.toNat ∧
      eps.length = ne.toNat ∧ evs.size = curI.toNat ∧ curI.toNat ≤ ne.toNat ∧
      TableDen M st nps nvs LkDecVal.name ∧
      TableDen M st lps lvs LkDecVal.level ∧
      TableDen M st eps evs LkDecVal.expr ∧
      (∀ q, 0 < bagOfNzList nps q → 0 < roots q) ∧
      (∀ q, 0 < bagOfNzList lps q → 0 < roots q) ∧
      (∀ q, 0 < bagOfNzList eps q → 0 < roots q) ∧
      (M.inv rt st roots ⋆
        sfCursorMem c buf (BitVec.ofNat 64 bs.length) (BitVec.ofNat 64 pos) 0#32 pad ⋆
        bytes buf bs ⋆ lkSfDecTablesMem tbl np nn lp nl ep ne ⋆
        array64 np nps ⋆ array64 lp lps ⋆ array64 ep eps ⋆ R) m ∧
      ∀ (ex : BitVec 64) (pos' : Nat) (err' : BitVec 32) (st' : M.St) (extra : Bag) (m' : Mem 64),
        pos' ≤ bs.length → M.PreservesRoots st st' roots →
        (M.inv rt st' (bagAdd extra roots) ⋆
          sfCursorMem c buf (BitVec.ofNat 64 bs.length) (BitVec.ofNat 64 pos') err' pad ⋆
          bytes buf bs ⋆ lkSfDecTablesMem tbl np nn lp nl ep ne ⋆
          array64 np nps ⋆ array64 lp lps ⋆ array64 ep eps ⋆ R) m' →
        (ex ≠ 0#64 → err' = 0#32 ∧ extra = bagSingle ex ∧
          ∃ eM, univDecExprOne nvs lvs evs (bs.drop pos) = some (eM, bs.drop pos') ∧
            M.denExpr st' ex eM) →
        Q (ex, ()) m'

theorem univDecExprOneNo13Spec_mono (M : DecodeModel) : SfSpecMono (univDecExprOneNo13Spec M) := by
  rintro ⟨rt, c, tbl, curI, ⟨⟩⟩ m Q1 Q2 _ _
    ⟨buf, bs, pos, pad, st, np, nn, lp, nl, ep, ne, nps, lps, eps, nvs, lvs, evs, roots, R,
     h1, h2, hno13, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18,
     hm, hk⟩ imp
  exact ⟨buf, bs, pos, pad, st, np, nn, lp, nl, ep, ne, nps, lps, eps, nvs, lvs, evs, roots, R,
    h1, h2, hno13, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, hm,
    fun ex pos' err' st' exB m' a b c d => imp _ _ (hk ex pos' err' st' exB m' a b c d)⟩

end

private theorem wpGuard_step_call {target : Sym} {as_t : List Ty}
    {G_call : Tup Val as_t → Mem 64 → Prop} {Γ_info : Env} {rs as bs : List Ty}
    {G : Ctx (fun _ => Unit) Val} {D : Ctx (fun _ => Unit) Cont}
    {f : Sym} {xs₁ : Tup (Arg (fun _ => Unit)) as} {xs₂ : Tup (Arg Val) as}
    {k₁ : Tup (fun _ => Unit) bs → Expr (fun _ => Unit) (fun _ => Unit) rs}
    {k₂ : Tup Val bs → Expr Val Cont rs} {h1 : _} {h2 : _}
    (hwf : Wf G D (.call f xs₁ k₁ h1) (.call f xs₂ k₂ h2))
    (hne : f ≠ target) {P₂ : Post bs} {m : Mem 64}
    (hcall : Γ_info f as bs (vals xs₂) m P₂ (fun _ _ _ _ => False))
    (hk : ∀ r m', P₂ r m' →
      Wf (Tup.zip (as := bs) (Tup.units bs) r ++ G) D (k₁ (Tup.units bs)) (k₂ r) →
      wpGuard target as_t G_call Γ_info (k₂ r) m') :
    wpGuard target as_t G_call Γ_info (.call f xs₂ k₂ h2) m := by
  cases hwf with | call _ _ hkWf =>
  exact ⟨fun h => absurd h hne,
    Or.inr ⟨P₂, hcall, fun r m' hp => hk r m' hp (hkWf (Tup.units bs) r)⟩⟩

private theorem wpGuard_step_add64 {target : Sym} {as_t : List Ty}
    {G_call : Tup Val as_t → Mem 64 → Prop} {Γ_info : Env} {rs : List Ty}
    {G : Ctx (fun _ => Unit) Val} {D : Ctx (fun _ => Unit) Cont}
    {op₁ : Op (fun _ => Unit) [i64]} {a b : BitVec 64}
    {k₁ : Tup (fun _ => Unit) [i64] → Expr (fun _ => Unit) (fun _ => Unit) rs}
    {k₂ : Tup Val [i64] → Expr Val Cont rs}
    (hwf : Wf G D (.let_ op₁ k₁)
      (.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var a, Arg.imm b, ()) } k₂))
    {m : Mem 64}
    (hk : Wf (Tup.zip (as := [i64]) ((), ()) (a + b, ()) ++ G) D (k₁ ((), ())) (k₂ (a + b, ())) →
      wpGuard target as_t G_call Γ_info (k₂ (a + b, ())) m) :
    wpGuard target as_t G_call Γ_info
      (.let_ { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var a, Arg.imm b, ()) } k₂)
      m := by
  cases hwf with | let_ _ hkWf =>
  dsimp only [wpGuard, Op.wp, OpCode.wp, vals, Arg.val, lift2]
  exact hk (hkWf ((), ()) (a + b, ()))

private theorem wpGuard_step_load32 {target : Sym} {as_t : List Ty}
    {G_call : Tup Val as_t → Mem 64 → Prop} {Γ_info : Env} {rs : List Ty}
    {G : Ctx (fun _ => Unit) Val} {D : Ctx (fun _ => Unit) Cont}
    {p₁ : Arg (fun _ => Unit) i64} {p : BitVec 64}
    {k₁ : Unit → Expr (fun _ => Unit) (fun _ => Unit) rs}
    {k₂ : BitVec 32 → Expr Val Cont rs}
    (hwf : Wf G D (.load i32 p₁ k₁) (.load i32 (Arg.var p) k₂))
    {v₀ : BitVec 32} {m : Mem 64} (hld : loadVal m i32 p = some v₀)
    (hk : Wf (⟨i32, (), v₀⟩ :: G) D (k₁ ()) (k₂ v₀) →
      wpGuard target as_t G_call Γ_info (k₂ v₀) m) :
    wpGuard target as_t G_call Γ_info (.load i32 (Arg.var p) k₂) m := by
  cases hwf with | load _ _ hkWf =>
  intro v hv
  have hveq : v = v₀ := Option.some.inj (hv.symm.trans hld)
  subst hveq; exact hk (hkWf () v)

private theorem wpGuard_step_cmpNe_jnz_ret {target : Sym} {as_t : List Ty}
    {G_call : Tup Val as_t → Mem 64 → Prop} {Γ_info : Env} {rs : List Ty}
    {G : Ctx (fun _ => Unit) Val} {D : Ctx (fun _ => Unit) Cont}
    {op₁ : Op (fun _ => Unit) [Ty.bool]} {x c : BitVec 32} {h : _}
    {r₂ : Tup (Arg Val) rs}
    {t₁ e₁ : Expr (fun _ => Unit) (fun _ => Unit) rs} {e₂ : Expr Val Cont rs}
    (hwf : Wf G D (.let_ op₁ fun p => .jnz (Arg.var p.fst) t₁ e₁)
      (.let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.ne i32 Ty.bool h,
               args := (Arg.var x, Arg.imm c, ()) }
        fun p => .jnz (Arg.var p.fst) (.ret r₂) e₂))
    {m : Mem 64}
    (he : x = c → Wf (Tup.zip (as := [Ty.bool]) ((), ()) (x != c, ()) ++ G) D e₁ e₂ →
      wpGuard target as_t G_call Γ_info e₂ m) :
    wpGuard target as_t G_call Γ_info
      (.let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.ne i32 Ty.bool h,
               args := (Arg.var x, Arg.imm c, ()) }
        fun p => .jnz (Arg.var p.fst) (.ret r₂) e₂) m := by
  cases hwf with | let_ _ hk =>
  have hwfJ := hk ((), ()) (x != c, ())
  cases hwfJ with | jnz _ _ hf =>
  dsimp only [wpGuard, Op.wp, OpCode.wp, vals, Arg.val, liftCmp, CmpOp.evalBits]
  exact ⟨fun _ => trivial, fun hne => he (bne_eq_false_iff_eq.mp hne) hf⟩

private theorem wpGuard_step_group1 {target : Sym} {as_t : List Ty}
    {G_call : Tup Val as_t → Mem 64 → Prop} {Γ_info : Env} {rs ts : List Ty}
    {G : Ctx (fun _ => Unit) Val} {D : Ctx (fun _ => Unit) Cont}
    {bs₁ : Tup (fun _ => Unit) [ts] → Blocks (fun _ => Unit) (fun _ => Unit) rs [ts]}
    {bs₂ : Tup Cont [ts] → Blocks Val Cont rs [ts]}
    {k₁ : Tup (fun _ => Unit) [ts] → Expr (fun _ => Unit) (fun _ => Unit) rs}
    {k₂ : Tup Cont [ts] → Expr Val Cont rs}
    (hwf : Wf G D (.group bs₁ k₁) (.group bs₂ k₂))
    (hD : ∀ p ∈ D, p.2.2 = fun _ _ => True)
    (hbsNo : blocksNoCallTotal target (bs₁ ((), ())) = true) (m : Mem 64)
    (hk : (∀ p ∈ Tup.zip (as := [ts]) ((), ()) ((fun _ _ => True, ()) : Tup Cont [ts]) ++ D,
        p.2.2 = fun _ _ => True) →
      Wf G (Tup.zip (as := [ts]) ((), ()) ((fun _ _ => True, ()) : Tup Cont [ts]) ++ D)
        (k₁ ((), ())) (k₂ (fun _ _ => True, ())) →
      wpGuard target as_t G_call Γ_info (k₂ (fun _ _ => True, ())) m) :
    wpGuard target as_t G_call Γ_info (.group bs₂ k₂) m := by
  cases hwf with | group hbs hkWf =>
  have hD' : ∀ p ∈ Tup.zip (as := [ts]) ((), ()) ((fun _ _ => True, ()) : Tup Cont [ts]) ++ D,
      p.2.2 = fun _ _ => True := by
    intro p hp; rcases List.mem_cons.mp hp with rfl | hrest
    · rfl
    · exact hD p hrest
  refine ⟨(fun _ _ => True, ()), ?_, hk hD' (hkWf ((), ()) (fun _ _ => True, ()))⟩
  have hB := hbs ((), ()) (fun _ _ => True, ())
  generalize hbs₁ : bs₁ ((), ()) = b1 at hB hbsNo
  generalize hbs₂ : bs₂ (fun _ _ => True, ()) = b2 at hB ⊢
  cases hB with | cons hb hnil =>
  cases hnil
  simp only [blocksNoCallTotal, Bool.and_true] at hbsNo
  exact ⟨fun xs m' _ => wpGuard_of_noCall (hb (Tup.units ts) xs) hD' hbsNo m', trivial⟩

private theorem wpGuard_step_cmpEq_jnz_noCall {target : Sym} {as_t : List Ty}
    {G_call : Tup Val as_t → Mem 64 → Prop} {Γ_info : Env} {rs : List Ty}
    {G : Ctx (fun _ => Unit) Val} {D : Ctx (fun _ => Unit) Cont}
    {op₁ : Op (fun _ => Unit) [Ty.bool]} {c tag : BitVec 32} {h : _}
    {t₁ e₁ : Expr (fun _ => Unit) (fun _ => Unit) rs} {t₂ e₂ : Expr Val Cont rs}
    (hwf : Wf G D (.let_ op₁ fun p => .jnz (Arg.var p.fst) t₁ e₁)
      (.let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.eq i32 Ty.bool h,
               args := (Arg.var tag, Arg.imm c, ()) }
        fun p => .jnz (Arg.var p.fst) t₂ e₂))
    (hD : ∀ p ∈ D, p.2.2 = fun _ _ => True)
    (htNo : exprNoCallTotal target t₁ = true) (m : Mem 64)
    (he : Wf (Tup.zip (as := [Ty.bool]) ((), ()) (tag == c, ()) ++ G) D e₁ e₂ →
      wpGuard target as_t G_call Γ_info e₂ m) :
    wpGuard target as_t G_call Γ_info
      (.let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.eq i32 Ty.bool h,
               args := (Arg.var tag, Arg.imm c, ()) }
        fun p => .jnz (Arg.var p.fst) t₂ e₂) m := by
  cases hwf with | let_ _ hk =>
  have hwfJ := hk ((), ()) (tag == c, ())
  cases hwfJ with | jnz _ ht hf =>
  dsimp only [wpGuard, Op.wp, OpCode.wp, vals, Arg.val, liftCmp, CmpOp.evalBits]
  exact ⟨fun _ => wpGuard_of_noCall ht hD htNo m, fun _ => he hf⟩

private theorem wpGuard_step_cmpEq_jnz_false {target : Sym} {as_t : List Ty}
    {G_call : Tup Val as_t → Mem 64 → Prop} {Γ_info : Env} {rs : List Ty}
    {G : Ctx (fun _ => Unit) Val} {D : Ctx (fun _ => Unit) Cont}
    {op₁ : Op (fun _ => Unit) [Ty.bool]} {c tag : BitVec 32} {h : _}
    {t₁ e₁ : Expr (fun _ => Unit) (fun _ => Unit) rs} {t₂ e₂ : Expr Val Cont rs}
    (hwf : Wf G D (.let_ op₁ fun p => .jnz (Arg.var p.fst) t₁ e₁)
      (.let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.eq i32 Ty.bool h,
               args := (Arg.var tag, Arg.imm c, ()) }
        fun p => .jnz (Arg.var p.fst) t₂ e₂))
    (hD : ∀ p ∈ D, p.2.2 = fun _ _ => True)
    (hne : tag ≠ c) (heNo : exprNoCallTotal target e₁ = true) (m : Mem 64) :
    wpGuard target as_t G_call Γ_info
      (.let_ { sig := [i32, i32], code := OpCode.cmp CmpOp.eq i32 Ty.bool h,
               args := (Arg.var tag, Arg.imm c, ()) }
        fun p => .jnz (Arg.var p.fst) t₂ e₂) m := by
  cases hwf with | let_ _ hk =>
  have hwfJ := hk ((), ()) (tag == c, ())
  cases hwfJ with | jnz _ _ hf =>
  dsimp only [wpGuard, Op.wp, OpCode.wp, vals, Arg.val, liftCmp, CmpOp.evalBits]
  exact ⟨fun ht => absurd (beq_iff_eq.mp ht) hne, fun _ => wpGuard_of_noCall hf hD heNo m⟩

private theorem dec_expr_one_wpGuard_ne13 {Γ_info : Env}
    (hU8 : Γ_info.Has "lk_sf_cur_u8" univCurU8Spec)
    {rt c tbl curI buf : BitVec 64} {bs : List UInt8} {pos : Nat} {pad : BitVec 32}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hpos : pos ≤ bs.length) (hfit : bs.length < 2 ^ 64)
    (hno13 : ∀ b tl, bs.drop pos = b :: tl → b.toNat ≠ 13)
    (hm : (sfCursorMem c buf (BitVec.ofNat 64 bs.length) (BitVec.ofNat 64 pos) 0#32 pad ⋆
      bytes buf bs ⋆ R) m) :
    wpGuard "lk_expr_mk_mdata" [i64, i64, i64] (fun _ _ => False) Γ_info
      (lk_sf_dec_expr_one.body Val Cont (rt, c, tbl, curI, ())) m := by
  have hwf0 := lk_sf_dec_expr_one_wf (fun _ => Unit) Val (fun _ => Unit) Cont
    ((), (), (), (), ()) (rt, c, tbl, curI, ())
  dsimp only [lk_sf_dec_expr_one, lk_sf_dec_expr_one_body] at hwf0 ⊢
  refine wpGuard_step_call hwf0 (by decide)
    (P₂ := fun r m1 => ∃ err1,
      (∃ Rf, (cell (t := i32) (c + 24#64) err1 ⋆ Rf) m1) ∧ (err1 = 0#32 → r.1 ≠ 13#32))
    (hU8 (c, ()) m _ _ ⟨buf, bs, pos, 0#32, pad, R,
      hpos, hfit, hm, fun tag pos1 err1 m1 _ hm1 _ hu8 =>
        ⟨err1, ⟨cell64 c buf ⋆ cell64 (c + 8#64) (BitVec.ofNat 64 bs.length) ⋆
          cell64 (c + 16#64) (BitVec.ofNat 64 pos1) ⋆ cell (t := i32) (c + 28#64) pad ⋆
          bytes buf bs ⋆ R, by unfold sfCursorMem at hm1; framecalc using hm1⟩,
        fun he0 => by
          obtain ⟨_, hu8Eq⟩ := hu8 he0
          cases hdrop : bs.drop pos with
          | nil => rw [hdrop] at hu8Eq; simp [univDecU8] at hu8Eq
          | cons b tl =>
            rw [hdrop] at hu8Eq; simp only [univDecU8, Option.some.injEq, Prod.mk.injEq] at hu8Eq
            intro h13; subst h13
            exact hno13 b tl hdrop (by simpa using hu8Eq.1)⟩⟩) ?_
  rintro ⟨tag, ⟨⟩⟩ m1 ⟨err0, ⟨Rf, hmErr⟩, hne13⟩ hwf
  refine wpGuard_step_add64 hwf fun hwf => ?_
  refine wpGuard_step_load32 hwf (loadVal_cell (by decide) hmErr) fun hwf => ?_
  refine wpGuard_step_cmpNe_jnz_ret hwf fun he0 hwf => ?_
  have htagNe : tag ≠ 13#32 := hne13 he0
  have hD0 : ∀ p ∈ ([] : Ctx (fun _ => Unit) Cont), p.2.2 = fun _ _ => True := fun _ h => nomatch h
  -- Outer `ex` join group
  refine wpGuard_step_group1 hwf hD0 (by decide) m1 fun hD hwf => ?_
  -- Tag 0
  refine wpGuard_step_cmpEq_jnz_noCall hwf hD (by decide) m1 fun hwf => ?_
  -- Tag 3
  refine wpGuard_step_group1 hwf hD (by decide) m1 fun hD hwf =>
    wpGuard_step_cmpEq_jnz_noCall hwf hD (by decide) m1 fun hwf => ?_
  -- Tag 4
  refine wpGuard_step_group1 hwf hD (by decide) m1 fun hD hwf =>
    wpGuard_step_cmpEq_jnz_noCall hwf hD (by decide) m1 fun hwf => ?_
  -- Tag 5
  refine wpGuard_step_group1 hwf hD (by decide) m1 fun hD hwf =>
    wpGuard_step_cmpEq_jnz_noCall hwf hD (by decide) m1 fun hwf => ?_
  -- Tag 6 || 7
  refine wpGuard_step_group1 hwf hD (by decide) m1 fun hD hwf =>
    wpGuard_step_group1 hwf hD (by decide) m1 fun hD hwf =>
    wpGuard_step_cmpEq_jnz_noCall hwf hD (by decide) m1 fun hwf =>
    wpGuard_step_cmpEq_jnz_noCall hwf hD (by decide) m1 fun hwf => ?_
  -- Tag 8
  refine wpGuard_step_group1 hwf hD (by decide) m1 fun hD hwf =>
    wpGuard_step_cmpEq_jnz_noCall hwf hD (by decide) m1 fun hwf => ?_
  -- Tag 9
  refine wpGuard_step_group1 hwf hD (by decide) m1 fun hD hwf =>
    wpGuard_step_cmpEq_jnz_noCall hwf hD (by decide) m1 fun hwf => ?_
  -- Tag 10
  refine wpGuard_step_group1 hwf hD (by decide) m1 fun hD hwf =>
    wpGuard_step_cmpEq_jnz_noCall hwf hD (by decide) m1 fun hwf => ?_
  -- Tag 11
  refine wpGuard_step_group1 hwf hD (by decide) m1 fun hD hwf =>
    wpGuard_step_cmpEq_jnz_noCall hwf hD (by decide) m1 fun hwf => ?_
  -- Tag 12 (`then` returns directly — no join group!)
  refine wpGuard_step_cmpEq_jnz_noCall hwf hD (by decide) m1 fun hwf => ?_
  -- Tag 13 (impossible by `htagNe : tag ≠ 13#32`) & `else` branch (returns — no join group!)
  refine wpGuard_step_cmpEq_jnz_false hwf hD htagNe (by decide) m1

public section

/-- **Master No-`.mdata` `lk_sf_dec_expr_one` WP on `lkDecodeModelV2NoMdGeom G`:**
reuses `UnivDecodeHelpersWp4.lk_sf_dec_expr_one_univ_wp` with ZERO tag duplication! -/
theorem lk_sf_dec_expr_one_v2NoMd_wp
    {G : List LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap.RegionEntry → Prop} (Γ : Env)
    (hConjU8 : ∀ xs m P₁ P₂ E,
      Γ "lk_sf_cur_u8" [i64] [i32] xs m P₁ E →
      univCurU8Spec xs m P₂ (fun _ _ _ _ => False) →
      Γ "lk_sf_cur_u8" [i64] [i32] xs m (fun r m' => P₁ r m' ∧ P₂ r m') E)
    (hU8 : Γ.Has "lk_sf_cur_u8" univCurU8Spec)
    (hU32 : Γ.Has "lk_sf_cur_u32" univCurU32Spec)
    (hU64 : Γ.Has "lk_sf_cur_u64" univCurU64Spec)
    (hDecStr : Γ.Has "lk_sf_dec_string" (univDecStringSpec (lkDecodeModelV2NoMdGeom G)))
    (hIdx : Γ.Has "lk_sf_dec_idx_list" (univDecIdxListSpec (lkDecodeModelV2NoMdGeom G)))
    (hNatLimbs : Γ.Has "lk_sf_dec_nat_limbs_expr"
      (univDecNatLimbsExprSpec (lkDecodeModelV2NoMdGeom G)))
    (hB : ∀ Γ', (∀ g a b xs m P E, g ≠ "lk_expr_mk_mdata" → Γ g a b xs m P E → Γ' g a b xs m P E) →
      Γ'.Has "lk_expr_mk_mdata" (lkCtor2ObjSpec (lkDecodeModelV2NoMdGeom G) (fun a b c =>
        ∃ e, a = .mdataNil ∧ b = .expr e ∧ c = .expr (.mdata [] e))) →
      DecodeBaseSpecs (lkDecodeModelV2NoMdGeom G) Γ') :
    ∀ xs m Q X, univDecExprOneNo13Spec (lkDecodeModelV2NoMdGeom G) xs m Q X →
      Func.wp Γ lk_sf_dec_expr_one.body xs m Q X := by
  rintro ⟨rt, c, tbl, curI, ⟨⟩⟩ m Q X
    ⟨buf, bs, pos, pad, st, np, nn, lp, nl, ep, ne, nps, lps, eps, nvs, lvs, evs, roots, R,
     h1, h2, hno13, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18,
     hm, hk⟩
  let Γ₁ : Env := fun g a b ys m' P E =>
    if g = "lk_expr_mk_mdata" then
      ∃ (ha : a = [i64, i64, i64]) (hb : b = [i64]),
        lkCtor2ObjSpec (lkDecodeModelV2NoMdGeom G)
          (fun x y z => ∃ e, x = .mdataNil ∧ y = .expr e ∧ z = .expr (.mdata [] e))
          (ha ▸ ys) m' (hb ▸ P) E
    else Γ g a b ys m' P E
  let Γ_info : Env := fun g a b ys m' P E =>
    if g = "lk_sf_cur_u8" then
      ∃ (ha : a = [i64]) (hb : b = [i32]), univCurU8Spec (ha ▸ ys) m' (hb ▸ P) E
    else False
  have hNe : ∀ g a b ys m' P E, g ≠ "lk_expr_mk_mdata" → Γ g a b ys m' P E → Γ₁ g a b ys m' P E :=
    fun g _ _ _ _ _ _ hne h => by dsimp only [Γ₁]; rw [ite_eq_right hne]; exact h
  have hMd1 : Γ₁.Has "lk_expr_mk_mdata" (lkCtor2ObjSpec (lkDecodeModelV2NoMdGeom G) (fun a b c =>
      ∃ e, a = .mdataNil ∧ b = .expr e ∧ c = .expr (.mdata [] e))) :=
    fun ys m' P E h => by dsimp only [Γ₁]; rw [ite_eq_left rfl]; exact ⟨rfl, rfl, h⟩
  have hwp1 := lk_sf_dec_expr_one_univ_wp (lkDecodeModelV2NoMdGeom G) Γ₁
    (fun ys m' P E h => hNe _ _ _ ys m' P E (by decide) (hU8 ys m' P E h))
    (fun ys m' P E h => hNe _ _ _ ys m' P E (by decide) (hU32 ys m' P E h))
    (fun ys m' P E h => hNe _ _ _ ys m' P E (by decide) (hU64 ys m' P E h))
    (fun ys m' P E h => hNe _ _ _ ys m' P E (by decide) (hDecStr ys m' P E h))
    (fun ys m' P E h => hNe _ _ _ ys m' P E (by decide) (hIdx ys m' P E h))
    (fun ys m' P E h => hNe _ _ _ ys m' P E (by decide) (hNatLimbs ys m' P E h))
    (hB Γ₁ hNe hMd1) (rt, c, tbl, curI, ()) m Q X
    ⟨buf, bs, pos, pad, st, np, nn, lp, nl, ep, ne, nps, lps, eps, nvs, lvs, evs, roots, R,
     h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, hm, hk⟩
  have hgd := dec_expr_one_wpGuard_ne13 (Γ_info := Γ_info) (rt := rt) (tbl := tbl) (curI := curI)
    (fun ys m' P E h => by dsimp only [Γ_info]; rw [ite_eq_left rfl]; exact ⟨rfl, rfl, h⟩)
    h1 h2 hno13 (by framecalc using hm : (sfCursorMem c buf _ _ 0#32 pad ⋆ bytes buf bs ⋆ _) m)
  refine wp_and_wpGuard_transfer lk_sf_dec_expr_one_wf
    (fun g a b ys m' P E hne h => by dsimp only [Γ₁] at h; rwa [ite_eq_right hne] at h)
    (fun a b ys m' P E h hG => by
      dsimp only [Γ₁] at h; rw [ite_eq_left rfl] at h
      rcases h with ⟨rfl, _, _⟩; exact False.elim (hG rfl))
    (fun g a b ys m' P₁ P₂ E _ h1 h2 => by
      dsimp only [Γ_info] at h2
      by_cases hg : g = "lk_sf_cur_u8"
      · subst hg; rw [ite_eq_left rfl] at h2; rcases h2 with ⟨rfl, rfl, h2⟩
        dsimp only [Γ₁] at h1; rw [ite_eq_right (by decide)] at h1
        exact hConjU8 ys m' P₁ P₂ E h1 h2
      · rw [ite_eq_right hg] at h2; exact False.elim h2) hwp1 hgd

/-! ## 2. No-Tag-13 `lk_sf_dec_exprs` Spec & WP (`sfExprsNoTag13Aux_step_ne13`) -/

/-- No-`.mdata` expression-table decoder spec over any `M : DecodeModel` requiring
`sfExprsNoTag13Aux nn nl ne 0 (bs.drop pos) = true`. -/
@[expose] def univDecExprsNo13Spec (M : DecodeModel) : Spec [i64, i64, i64] [i32] :=
  fun (rt, c, tbl, ()) m Q _ =>
    ∃ (buf : BitVec 64) (bs : List UInt8) (pos : Nat) (pad : BitVec 32)
      (st : M.St) (np nn lp nl ep ne : BitVec 64)
      (nps lps : List (BitVec 64)) (nvs : Array LkName) (lvs : Array LkLevel)
      (rest : Bag) (R : Mem 64 → Prop),
      pos ≤ bs.length ∧ bs.length < 2 ^ 64 ∧
      sfExprsNoTag13Aux nn.toNat nl.toNat ne.toNat 0 (bs.drop pos) = true ∧
      nn.toNat * 8 < 2 ^ 64 ∧ nl.toNat * 8 < 2 ^ 64 ∧ ne.toNat * 8 < 2 ^ 64 ∧
      nps.length = nn.toNat ∧ nvs.size = nn.toNat ∧
      lps.length = nl.toNat ∧ lvs.size = nl.toNat ∧
      TableDen M st nps nvs LkDecVal.name ∧ TableDen M st lps lvs LkDecVal.level ∧
      (∀ q, 0 < bagOfNzList nps q → 0 < rest q) ∧
      (∀ q, 0 < bagOfNzList lps q → 0 < rest q) ∧
      (M.inv rt st rest ⋆
        sfCursorMem c buf (BitVec.ofNat 64 bs.length) (BitVec.ofNat 64 pos) 0#32 pad ⋆
        bytes buf bs ⋆ lkSfDecTablesMem tbl np nn lp nl ep ne ⋆
        array64 np nps ⋆ array64 lp lps ⋆ array64 ep (List.replicate ne.toNat 0#64) ⋆ R) m ∧
      ∀ (ok : BitVec 32) (pos' : Nat) (err' : BitVec 32) (st' : M.St)
        (eps' : List (BitVec 64)) (extra : Bag) (m' : Mem 64),
        pos' ≤ bs.length → eps'.length = ne.toNat → M.PreservesRoots st st' rest →
        (M.inv rt st' (bagAdd extra (bagAdd (bagOfNzList eps') rest)) ⋆
          sfCursorMem c buf (BitVec.ofNat 64 bs.length) (BitVec.ofNat 64 pos') err' pad ⋆
          bytes buf bs ⋆ lkSfDecTablesMem tbl np nn lp nl ep ne ⋆
          array64 np nps ⋆ array64 lp lps ⋆ array64 ep eps' ⋆ R) m' →
        (ok ≠ 0#32 → err' = 0#32 ∧ extra = bagEmpty ∧
          ∃ (evs : Array LkExpr), evs.size = ne.toNat ∧
            TableDen M st' eps' evs LkDecVal.expr ∧
            univDecExprsAux nvs lvs ne.toNat #[] (bs.drop pos) = some (evs, bs.drop pos')) →
        Q (ok, ()) m'

theorem univDecExprsNo13Spec_mono (M : DecodeModel) : SfSpecMono (univDecExprsNo13Spec M) := by
  rintro ⟨rt, c, tbl, ⟨⟩⟩ m Q1 Q2 _ _
    ⟨buf, bs, pos, pad, st, np, nn, lp, nl, ep, ne, nps, lps, nvs, lvs, rest, R,
     h1, h2, hno13, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, hm, hk⟩ imp
  exact ⟨buf, bs, pos, pad, st, np, nn, lp, nl, ep, ne, nps, lps, nvs, lvs, rest, R,
    h1, h2, hno13, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, hm,
    fun ok pos' err' st' eps' ex m' a b c d e => imp _ _ (hk ok pos' err' st' eps' ex m' a b c d e)⟩

private theorem univDecExprsAux_concat' (names : Array LkName) (levels : Array LkLevel) :
    ∀ (k1 k2 : Nat) (acc : Array LkExpr) (bs0 bs1 bs2 : List UInt8) (a1 a2 : Array LkExpr),
      univDecExprsAux names levels k1 acc bs0 = some (a1, bs1) →
      univDecExprsAux names levels k2 a1 bs1 = some (a2, bs2) →
      univDecExprsAux names levels (k1 + k2) acc bs0 = some (a2, bs2)
  | 0, _, _, _, _, _, _, _, h1, h2 => by
    simp only [univDecExprsAux, Option.some.injEq, Prod.mk.injEq] at h1
    rcases h1 with ⟨rfl, rfl⟩; simpa using h2
  | k1 + 1, k2, acc, bs0, bs1, bs2, a1, a2, h1, h2 => by
    rw [show k1 + 1 + k2 = (k1 + k2) + 1 by omega]
    dsimp only [univDecExprsAux, bind, Option.bind] at h1 ⊢
    cases he : univDecExprOne names levels acc bs0 with
    | none => rw [he] at h1; cases h1
    | some p1 =>
      rw [he] at h1; dsimp only at h1 ⊢
      exact univDecExprsAux_concat' names levels k1 k2 (acc.push p1.1) p1.2 bs1 bs2 a1 a2 h1 h2

theorem lk_sf_dec_exprs_no13_wp (M : DecodeModel) (Γ : Env)
    (hOne : Γ.Has "lk_sf_dec_expr_one" (univDecExprOneNo13Spec M)) :
    ∀ xs m Q X, univDecExprsNo13Spec M xs m Q X →
      Func.wp Γ lk_sf_dec_exprs.body xs m Q X := by
  dsimp [lk_sf_dec_exprs]
  rintro ⟨rt, c, tbl, ⟨⟩⟩ m Q X
    ⟨buf, bs, pos, pad, st, np, nn, lp, nl, ep, ne, nps, lps, nvs, lvs, rest, R,
     hpos, hfit, hno13, hfitN, hfitL, hfitE, hlenN, hszN, hlenL, hszL, htdN, htdL,
     hsubN, hsubL, hm, hk⟩
  unfold Func.wp lk_sf_dec_exprs_body
  let Ftbl := lkSfDecTablesMem tbl np nn lp nl ep ne ⋆ array64 np nps ⋆ array64 lp lps ⋆ R
  refine wp_while_record_mem (ts := [i64]) (α := BitVec 64)
    (fun i => (i, ())) (fun i => ne.toNat - i.toNat)
    (fun i ml => ∃ (stL : M.St) (posL : Nat) (epsL : List (BitVec 64)) (evsL : Array LkExpr),
      i.toNat ≤ ne.toNat ∧ posL ≤ bs.length ∧
      epsL.length = ne.toNat ∧ evsL.size = i.toNat ∧
      M.PreservesRoots st stL rest ∧ TableDen M stL epsL evsL LkDecVal.expr ∧
      univDecExprsAux nvs lvs i.toNat #[] (bs.drop pos) = some (evsL, bs.drop posL) ∧
      (M.inv rt stL (bagAdd (bagOfNzList epsL) rest) ⋆
        sfCursorMem c buf (BitVec.ofNat 64 bs.length) (BitVec.ofNat 64 posL) 0#32 pad ⋆
        bytes buf bs ⋆ array64 ep epsL ⋆ Ftbl) ml)
    (fun _L hL => by
      dsimp only [wp, vals, Arg.val]
      refine hL 0#64 m ⟨st, pos, List.replicate ne.toNat 0#64, #[], Nat.zero_le _, hpos,
        List.length_replicate, rfl, DecodeModel.PreservesRoots.refl _ _,
        TableDen.init M st ne.toNat LkDecVal.expr, rfl, ?_⟩
      rw [bagOfNzList_replicate_zero, bagAdd_empty_left]; dsimp only [Ftbl]; framecalc using hm)
    fun _L i ml ⟨stL, posL, epsL, evsL, hile, hposL, hlenE, hszE, hpL, htdE, hdecL, hml⟩ ih => ?_
  dsimp only [Blocks.get] at hile hposL hlenE hszE hpL htdE hdecL hml ⊢
  obtain ⟨Rne, hmlNe⟩ : ∃ Rne, (cell64 (tbl + 40#64) ne ⋆ Rne) ml := by
    dsimp only [Ftbl] at hml; unfold lkSfDecTablesMem at hml; exact ⟨_, by framecalc using hml⟩
  by_cases hilt : i.toNat < ne.toNat
  · have hult : i.ult ne = true := by simp [BitVec.ult, hilt]
    have hi1 : (i + 1#64).toNat = i.toNat + 1 := by
      rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
        Nat.mod_eq_of_lt (by omega)]
    have hm8 : i * 8#64 = BitVec.ofNat 64 (i.toNat * 8) := sfBv64MulEq i 8 (by decide) (by omega)
    have hstepNe13 : ∀ b tl, bs.drop posL = b :: tl → b.toNat ≠ 13 :=
      sfExprsNoTag13Aux_step_ne13 nvs lvs hilt (by simpa [hszN, hszL] using hno13) hdecL
    let curRoots := bagAdd (bagOfNzList epsL) rest
    sym => fsteps; ftactic =>
      refine sf_wp_call_m hOne (univDecExprOneNo13Spec_mono M) ?_ (fun _ _ h => h)
      refine ⟨buf, bs, posL, pad, stL, np, nn, lp, nl, ep, ne, nps, lps, epsL, nvs, lvs, evsL,
        curRoots, R, hposL, hfit, hstepNe13, hfitN, hfitL, hfitE, hlenN, hszN, hlenL, hszL, hlenE,
        hszE, hile, htdN.preserve hsubN hpL.1, htdL.preserve hsubL hpL.1, htdE,
        fun _ h => bagAdd_pos_right (hsubN _ h), fun _ h => bagAdd_pos_right (hsubL _ h),
        fun _ h => bagAdd_pos_left h,
        by dsimp only [Ftbl] at hml; framecalc using hml,
        fun ex pos1 err1 st1 ex1 m1 hpos1 hp1 hm1 hexOk => ?_⟩
      by_cases hex0 : ex = 0#64
      · subst hex0; clear ih
        sym => fsteps; ftactic =>
          exact hk 0#32 pos1 err1 st1 epsL ex1 m1 hpos1 hlenE
            (hpL.trans (DecodeModel.PreservesRoots.of_add_right hp1))
            (by framecalc using hm1) (fun h => absurd rfl h)
      · obtain ⟨he10, hex1, eM, hdec1, hdenEx⟩ := hexOk hex0
        subst he10; subst hex1
        have hiLt : i.toNat < epsL.length := by omega
        have hcell := univ_array64_cell_at hiLt (by omega)
          (R := M.inv rt st1 (bagAdd (bagSingle ex) curRoots) ⋆
            sfCursorMem c buf (BitVec.ofNat 64 bs.length) (BitVec.ofNat 64 pos1) 0#32 pad ⋆
            bytes buf bs ⋆ Ftbl) (m := m1) (by dsimp only [Ftbl]; framecalc using hm1)
        rw [← hm8] at hcell; dsimp only [Ftbl] at hcell; unfold lkSfDecTablesMem at hcell
        have hNext : ∃ _ : Unit, ∀ y my, ne.toNat - y.toNat < ne.toNat - i.toNat →
            (∃ stY posY epsY evsY, y.toNat ≤ ne.toNat ∧ posY ≤ bs.length ∧
              epsY.length = ne.toNat ∧ evsY.size = y.toNat ∧
              M.PreservesRoots st stY rest ∧ TableDen M stY epsY evsY LkDecVal.expr ∧
              univDecExprsAux nvs lvs y.toNat #[] (bs.drop pos) = some (evsY, bs.drop posY) ∧
              (M.inv rt stY (bagAdd (bagOfNzList epsY) rest) ⋆
                sfCursorMem c buf (BitVec.ofNat 64 bs.length) (BitVec.ofNat 64 posY) 0#32 pad ⋆
                bytes buf bs ⋆ array64 ep epsY ⋆ Ftbl) my) → _L (y, ()) my := ⟨(), ih⟩
        clear ih hml hm1
        sym => fsteps_nogrp; ftactic =>
          rename_i m2 hm2; rcases hNext with ⟨_, ih⟩
          have hset := univ_array64_set_at hiLt (v := ex) (by omega)
            (R := M.inv rt st1 (bagAdd (bagSingle ex) curRoots) ⋆
              sfCursorMem c buf (BitVec.ofNat 64 bs.length) (BitVec.ofNat 64 pos1) 0#32 pad ⋆
              bytes buf bs ⋆ Ftbl) (m := m2)
            (by dsimp only [Ftbl]; unfold lkSfDecTablesMem; rw [← hm8]; framecalc using hm2)
          have hbagEq := bagOfNzList_set_zero hiLt (htdE.2.2 i.toNat hiLt (by omega)) hex0
          have htdNext : TableDen M st1 (epsL.set i.toNat ex) (evsL.push eM) LkDecVal.expr := by
            rw [← hszE]
            exact (htdE.preserve (fun _ hq => bagAdd_pos_left hq) hp1.1).push (by omega) hdenEx
          have hdecStep : univDecExprsAux nvs lvs 1 evsL (bs.drop posL) =
              some (evsL.push eM, bs.drop pos1) := by
            dsimp only [univDecExprsAux, bind, Option.bind]; rw [hdec1]
          exact ih (i + 1#64) m2 (by rw [hi1]; omega)
            ⟨st1, pos1, epsL.set i.toNat ex, evsL.push eM, by rw [hi1]; omega, hpos1,
              by simp [hlenE], by simp [hszE, hi1],
              hpL.trans (DecodeModel.PreservesRoots.of_add_right hp1), htdNext,
              by rw [hi1]; exact univDecExprsAux_concat' nvs lvs i.toNat 1 #[] (bs.drop pos)
                  (bs.drop posL) (bs.drop pos1) evsL (evsL.push eM) hdecL hdecStep,
              by rw [hbagEq, bagAdd_assoc]; framecalc using hset⟩
  · have hult : i.ult ne = false := by simp [BitVec.ult, hilt]
    have hiEq : i.toNat = ne.toNat := by omega
    rw [hiEq] at hszE hdecL; clear ih
    sym => fsteps; ftactic =>
      exact hk 1#32 posL 0#32 stL epsL bagEmpty ml hposL hlenE hpL
        (by rw [bagAdd_empty_left]; dsimp only [Ftbl] at hml; framecalc using hml)
        fun _ => ⟨rfl, rfl, evsL, hszE, htdE, hdecL⟩

/-! ## 3. Header-Skipping Bridges (`sfLksfNoTag13` / `sfLkmvNoTag13` → `sfExprsNoTag13Aux`) -/

theorem sfExprsNoTag13Aux_of_lksf {bs : List UInt8}
    {nn nl ne nd pos5 pos6 pos7 : Nat} {nvs : Array LkName} {lvs : Array LkLevel}
    (hno13 : sfLksfNoTag13 bs = true) (hlenGe : 20 ≤ bs.length)
    (hu1 : univDecU32 (bs.drop 0) = some ((0x46534B4C#32 : BitVec 32).toNat, bs.drop 4))
    (hu2 : univDecU32 (bs.drop 4) = some (nn, bs.drop 8))
    (hu3 : univDecU32 (bs.drop 8) = some (nl, bs.drop 12))
    (hu4 : univDecU32 (bs.drop 12) = some (ne, bs.drop 16))
    (hu5 : univDecU32 (bs.drop 16) = some (nd, bs.drop pos5))
    (hbn : nn ≤ 65536) (hbl : nl ≤ 65536) (hbe : ne ≤ 65536) (hbd : nd ≤ 65536)
    (hszN : nvs.size = nn)
    (hdN : univDecNamesAux nn #[] (bs.drop pos5) = some (nvs, bs.drop pos6))
    (hdL : univDecLevelsAux nvs nl #[] (bs.drop pos6) = some (lvs, bs.drop pos7)) :
    sfExprsNoTag13Aux nn nl ne 0 (bs.drop pos7) = true := by
  unfold sfLksfNoTag13 at hno13
  rw [ite_eq_right (by omega : ¬ bs.length < 20)] at hno13
  rw [List.drop_zero] at hu1
  rw [hu1] at hno13; dsimp only at hno13
  rw [ite_eq_right (by unfold univMagicLksf; decide)] at hno13
  rw [hu2] at hno13; dsimp only at hno13
  rw [hu3] at hno13; dsimp only at hno13
  rw [hu4] at hno13; dsimp only at hno13
  rw [hu5] at hno13; dsimp only at hno13
  have hBnd : (nn > 65536 || nl > 65536 || ne > 65536 || nd > 65536) = false := by
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, gt_iff_lt, Nat.not_lt]
    exact ⟨⟨⟨hbn, hbl⟩, hbe⟩, hbd⟩
  rw [ite_eq_right (by simp [hBnd])] at hno13
  have hskN : sfSkipNames nn 0 (bs.drop pos5) = some (bs.drop pos6) := sfSkipNames_of_dec hdN
  rw [hskN] at hno13; dsimp only at hno13
  have hskL := sfSkipLevels_of_dec nvs (ds := #[]) (by simp) hdL
  rw [hszN] at hskL; rw [hskL] at hno13; exact hno13

theorem sfExprsNoTag13Aux_of_lkmv {bs : List UInt8}
    {tl nn nl ne np pos7 pos8 pos9 : Nat} {nvs : Array LkName} {lvs : Array LkLevel}
    (hno13 : sfLkmvNoTag13 bs = true)
    (h32 : 32 ≤ tl) (htlLe : tl ≤ bs.length)
    (hu64 : univDecU64 bs = some (tl, bs.drop 8))
    (hmag : univDecU32 ((bs.take tl).drop 8) = some (univMagicLkmv, (bs.take tl).drop 12))
    (hnn : univDecU32 ((bs.take tl).drop 12) = some (nn, (bs.take tl).drop 16))
    (hnl : univDecU32 ((bs.take tl).drop 16) = some (nl, (bs.take tl).drop 20))
    (hne : univDecU32 ((bs.take tl).drop 20) = some (ne, (bs.take tl).drop 24))
    (hnp : univDecU32 ((bs.take tl).drop 24) = some (np, (bs.take tl).drop 28))
    (hres : univDecU32 ((bs.take tl).drop 28) = some (0, (bs.take tl).drop pos7))
    (hbn : nn ≤ 65536) (hbl : nl ≤ 65536) (hbe : ne ≤ 65536) (hbp1 : 1 ≤ np) (hbp2 : np ≤ 256)
    (hszN : nvs.size = nn)
    (hdN : univDecNamesAux nn #[] ((bs.take tl).drop pos7) = some (nvs, (bs.take tl).drop pos8))
    (hdL : univDecLevelsAux nvs nl #[] ((bs.take tl).drop pos8) =
      some (lvs, (bs.take tl).drop pos9)) :
    sfExprsNoTag13Aux nn nl ne 0 ((bs.take tl).drop pos9) = true := by
  unfold sfLkmvNoTag13 at hno13
  rw [ite_eq_right (by omega : ¬ bs.length < 32)] at hno13
  rw [hu64] at hno13; dsimp only at hno13
  have htlBnd : (tl < 32 || tl > bs.length) = false := by
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, gt_iff_lt, Nat.not_lt]
    exact ⟨h32, htlLe⟩
  rw [ite_eq_right (by simp [htlBnd])] at hno13
  have htakeDrop : (bs.drop 8).take (tl - 8) = (bs.take tl).drop 8 := by
    rw [List.drop_take]
  rw [htakeDrop, hmag] at hno13; dsimp only at hno13
  rw [ite_eq_right (by simp)] at hno13
  rw [hnn] at hno13; dsimp only at hno13
  rw [hnl] at hno13; dsimp only at hno13
  rw [hne] at hno13; dsimp only at hno13
  rw [hnp] at hno13; dsimp only at hno13
  rw [hres] at hno13; dsimp only at hno13
  have hBnd : (nn > 65536 || nl > 65536 || ne > 65536 || np == 0 || np > 256) = false := by
    simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, decide_eq_false_iff_not, gt_iff_lt,
      Nat.not_lt]
    exact ⟨⟨⟨⟨hbn, hbl⟩, hbe⟩, by omega⟩, hbp2⟩
  rw [ite_eq_right (by simp [hBnd])] at hno13
  have hskN : sfSkipNames nn 0 ((bs.take tl).drop pos7) = some ((bs.take tl).drop pos8) :=
    sfSkipNames_of_dec hdN
  rw [hskN] at hno13; dsimp only at hno13
  have hskL := sfSkipLevels_of_dec nvs (ds := #[]) (by simp) hdL
  rw [hszN] at hskL; rw [hskL] at hno13; exact hno13

end

#assert_std3 univDecExprOneNo13Spec
#assert_std3 univDecExprOneNo13Spec_mono
#assert_std3 lk_sf_dec_expr_one_v2NoMd_wp
#assert_std3 univDecExprsNo13Spec
#assert_std3 univDecExprsNo13Spec_mono
#assert_std3 lk_sf_dec_exprs_no13_wp
#assert_std3 sfExprsNoTag13Aux_of_lksf
#assert_std3 sfExprsNoTag13Aux_of_lkmv

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2LoopAlignDecodeWpExpr
