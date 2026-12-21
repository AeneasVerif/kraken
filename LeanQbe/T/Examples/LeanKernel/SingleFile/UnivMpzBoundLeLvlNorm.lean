/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeLvlNormSub2
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgLevelWpNorm
import LeanQbe.T.Std.Alloc.Growable.Proofs.MultiHeapLib
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.C0Stepper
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
# Wave-E6 Inclusive-MPZ `lk_level_normalize` (`SingleFile/UnivMpzBoundLeLvlNorm`)

Architecture-free (`0` ISA imports, `0` `@[extern]`, `0` `unsafe`, `0` `maxHeartbeats`, `<= std3`,
`#assert_std3` on 100% of public declarations, `0` `sorry`) real compiled C0 WP proof of
`Core/Level.lean:lk_level_normalize` on `LkTwoZoneExtInv` + exact `LkTempState` with:
- **ZERO `LkBaseWorld`**
- **ZERO `lkLevelSize lu < 2^60` precondition**
  (offsets `< 2^60` come for free from `LkHeapAlign16`!)
- **Exact temporary-handle RC accounting** across all descent, ascent, flatten, `finish_max`, and
  OOM cleanup paths (`T' = T` on OOM, `T' = rcAdd1 T r` on success).
-/

set_option autoImplicit false
set_option framecalc.check true
set_option Elab.async false

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeLvlNorm

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Index64 LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Spec.Slab
open LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap LeanQbe.T.Std.Alloc.Growable.Proofs.MultiHeap
open LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.Spec
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObjDec
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObjDecOom
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsTwoZoneExt
open LeanQbe.T.Examples.LeanKernel.Core.Level
open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Core.ProofsTwoZone
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgLevel
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgLevel2
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgLevelNormLt
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgLevel3
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgLevel5
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgLevel6Base
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgCommon
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivHeapDen
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicRuntimeWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicRuntimeWpCore
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpZoneEx
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpLvlChk
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcWhnfDeepWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgLevelWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgLevelWpNormBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgLevelWpNormSub hiding
  eNormPendDrainDescTz eNormPendDrainAscTz eNormFstkLoopTz
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeNats
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeLvlBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeLvlDec
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeLvlNorm1
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeLvlNorm2
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeLvlNormSub1
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeLvlNormSub2
open scoped LeanQbe.T.FC

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivAlgLevelWpNorm leaked arch imports: {arch.toList}"

local fc_simp_set! wpNM := [
  op1_eq_mk, op2_eq_mk, wp_let_copy_eq, wp_let_add_eq, wp_let_sub_eq, wp_let_mul_eq,
  wp_let_and_eq, wp_let_or_eq, wp_let_shl_eq, wp_let_lshr_eq, wp_let_cmp_eq, wp_let_select_eq,
  wp_let_zext_eq, wp_let_trunc_eq, wp_let_ofBool_eq, wp_load, wp_store, wp_jnz, wp_jump, wp_ret,
  OpCode.eq, OpCode.ne, OpCode.ult, OpCode.ule, OpCode.ugt, OpCode.uge, vals_nil, vals_cons,
  Arg.val_var, Arg.val_imm, Blocks.get_here, Blocks.get_there, evalBits_eq_beq, evalBits_ne_bne,
  evalBits_ult_eq, evalBits_ule_eq, evalBits_ugt_eq, evalBits_uge_eq, lift1, lift2, liftCmp,
  shl_three, cast_eq, ite_self, Bool.false_or, Bool.or_false, Bool.true_and, Bool.and_true,
  Bool.not_true, Bool.not_false, Bool.false_eq_true, Bool.true_eq_false, ite_true, ite_false,
  true_and, and_true, false_implies, true_implies, Option.some.injEq, exists_eq_left',
  decide_eq_true_eq, decide_eq_false_iff_not, beq_iff_eq, bne_iff_ne, ne_eq, Bool.not_eq_true,
  beq_eq_false_iff_ne, bne_eq_false_iff_eq, beq_self_eq_true, BitVec.reduceToNat, Nat.reduceMod,
  Nat.reduceLeDiff]

public section

/-! ## 1. Public Specification (`lkLevelNormalizeLeSpec`) -/

/-- Exact-RC two-zone FrameCalc WP specification of `Core/Level.lean:lk_level_normalize`
(ZERO `LkBaseWorld`, ZERO `lkLevelSize < 2^60` precondition!). -/
@[expose] def lkLevelNormalizeLeSpec : Spec [i64, i64, i64] [i64] :=
  fun (rt, _pool, u, ()) m Q _ =>
    ∃ (H0 H : LkHeapMap) (R0 T : BitVec 64 → Nat) (lu : LkLevel) (ext : AllocMap)
      (F : Mem 64 → Prop),
      LkTempStateLe H0 R0 H T ∧ LkExtFramed ext F ∧ LiveLevelIn H u lu ∧
      LkLevelNatsBound lu ∧ LkProtected H0 H T u ∧
      (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m ∧
      ∀ r H' m',
        LkHeapLeOn (LkProtected H0 H T) H H' →
        LkTempStateLe H0 R0 H' (if r = 0#64 then T else rcAdd1 T r) →
        (r ≠ 0#64 → LiveLevelIn H' r (lkLevelNormalizeLex lu)) →
        (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆ F) m' → Q (r, ()) m'

theorem lkLevelNormalizeLeSpec_xfree : lkLevelNormalizeLeSpec.XFree := by xfree

end

/-! ## 2. Sub-Expression Selectors & Modular Descent / Ascent Proofs -/

private abbrev T13 := [i64, i64, i64, i64, i64, i64, i64, i64, i64, i64, i32, i64, i32]
private abbrev J8 := Cont [i64, i64, i64, i64, i64, i64, i64, i32]
private abbrev J10 := Cont [i64, i64, i64, i64, i64, i64, i64, i32, i64, i32]
private abbrev J11 := Cont [i64, i64, i64, i64, i64, i64, i64, i64, i32, i64, i32]

private abbrev nKLet64 (v : BitVec 64) : Expr Val Cont [i64] → Expr Val Cont [i64]
  | .let_ (ts := [Ty.bits 64]) _ k => k (v, ()) | _ => .ret (.imm 0, ())
private abbrev nKLetB (v : Bool) : Expr Val Cont [i64] → Expr Val Cont [i64]
  | .let_ (ts := [Ty.bool]) _ k => k (v, ()) | _ => .ret (.imm 0, ())
private abbrev nKLoad64 (v : BitVec 64) : Expr Val Cont [i64] → Expr Val Cont [i64]
  | .load (Ty.bits 64) _ k => k v | _ => .ret (.imm 0, ())
private abbrev nKCall32 (v : BitVec 32) : Expr Val Cont [i64] → Expr Val Cont [i64]
  | .call (bs := [Ty.bits 32]) _ _ k => k (v, ()) | _ => .ret (.imm 0, ())
private abbrev nKCall64 (v : BitVec 64) : Expr Val Cont [i64] → Expr Val Cont [i64]
  | .call (bs := [Ty.bits 64]) _ _ k => k (v, ()) | _ => .ret (.imm 0, ())
private abbrev nKJnzT : Expr Val Cont [i64] → Expr Val Cont [i64]
  | .jnz _ t _ => t | _ => .ret (.imm 0, ())
private abbrev nKJnzF : Expr Val Cont [i64] → Expr Val Cont [i64]
  | .jnz _ _ f => f | _ => .ret (.imm 0, ())
private abbrev nKGrpIn13 (J : J13) : Expr Val Cont [i64] → Expr Val Cont [i64]
  | .group (sig := [[Ty.bits 64, Ty.bits 64, Ty.bits 64, Ty.bits 64, Ty.bits 64, Ty.bits 64,
      Ty.bits 64, Ty.bits 64, Ty.bits 64, Ty.bits 64, Ty.bits 32, Ty.bits 64, Ty.bits 32]]) _ e =>
    e (J, ()) | _ => .ret (.imm 0, ())
private abbrev nKGrpB013 (J : J13) (x : Tup Val T13) : Expr Val Cont [i64] → Expr Val Cont [i64]
  | .group (sig := [[Ty.bits 64, Ty.bits 64, Ty.bits 64, Ty.bits 64, Ty.bits 64, Ty.bits 64,
      Ty.bits 64, Ty.bits 64, Ty.bits 64, Ty.bits 64, Ty.bits 32, Ty.bits 64, Ty.bits 32]]) b _ =>
    Blocks.get (b (J, ())) .here x | _ => .ret (.imm 0, ())
private abbrev nKGrpIn10 (J : J10) : Expr Val Cont [i64] → Expr Val Cont [i64]
  | .group (sig := [[Ty.bits 64, Ty.bits 64, Ty.bits 64, Ty.bits 64, Ty.bits 64, Ty.bits 64,
      Ty.bits 64, Ty.bits 32, Ty.bits 64, Ty.bits 32]]) _ e => e (J, ()) | _ => .ret (.imm 0, ())
private abbrev nKGrpIn8 (J : J8) : Expr Val Cont [i64] → Expr Val Cont [i64]
  | .group (sig := [[Ty.bits 64, Ty.bits 64, Ty.bits 64, Ty.bits 64, Ty.bits 64, Ty.bits 64,
      Ty.bits 64, Ty.bits 32]]) _ e => e (J, ()) | _ => .ret (.imm 0, ())
private abbrev nKGrpIn11 (J : J11) : Expr Val Cont [i64] → Expr Val Cont [i64]
  | .group (sig := [[Ty.bits 64, Ty.bits 64, Ty.bits 64, Ty.bits 64, Ty.bits 64, Ty.bits 64,
      Ty.bits 64, Ty.bits 64, Ty.bits 32, Ty.bits 64, Ty.bits 32]]) _ e =>
    e (J, ()) | _ => .ret (.imm 0, ())
private abbrev nKGrpB02 (x : Tup Val [i32, i32]) : Expr Val Cont [i64] → Expr Val Cont [i64]
  | .group (sig := [[Ty.bits 32, Ty.bits 32]]) b _ => Blocks.get (b (fun _ _ => True, ())) .here x
  | _ => .ret (.imm 0, ())
private abbrev nKGrpB00 : Expr Val Cont [i64] → Expr Val Cont [i64]
  | .group (sig := [[]]) b _ => Blocks.get (b (fun _ _ => True, ())) .here ()
  | _ => .ret (.imm 0, ())

private abbrev normBranchBase (rt pool : BitVec 64) (Jexit Jloop Jcont : J13)
    (p12 : Tup Val T13) : Expr Val Cont [i64] :=
  lk_level_normalize_body Val Cont (rt, pool, 0#64, ())
  |> nKCall32 0#32 |> nKLetB false |> nKJnzF
  |> nKLet64 512#64 |> nKCall64 0#64 |> nKLetB false |> nKJnzF
  |> nKLet64 128#64 |> nKCall64 0#64 |> nKLetB false |> nKJnzF
  |> nKLet64 128#64 |> nKCall64 0#64 |> nKLetB false |> nKJnzF
  |> nKGrpIn13 Jexit |> nKGrpB013 Jloop p12
  |> nKLetB true |> nKJnzT |> nKGrpIn13 Jcont |> nKLetB true

private abbrev normDescentExpr (rt pool : BitVec 64) (Jloop Jcont : J13) (p12 : Tup Val T13) :
    Expr Val Cont [i64] := nKJnzT (normBranchBase rt pool (fun _ _ => True) Jloop Jcont p12)

private abbrev normDescentMaxExpr (rt pool : BitVec 64) (Jloop : J13) (J5 : J8)
    (p12 : Tup Val T13) (kBv bp : BitVec 64) (isNzBv : BitVec 32) : Expr Val Cont [i64] :=
  normDescentExpr rt pool Jloop (fun _ _ => True) p12
  |> nKGrpIn10 (fun _ _ => True) |> nKCall32 0#32 |> nKLetB false |> nKJnzF
  |> nKCall64 kBv |> nKCall64 bp |> nKCall32 0#32
  |> nKGrpB02 (0#32, isNzBv, ()) |> nKGrpIn8 J5 |> nKGrpB00

private abbrev normAscentExpr (rt pool : BitVec 64) (Jexit Jloop Jcont : J13) (p12 : Tup Val T13) :
    Expr Val Cont [i64] := nKJnzF (normBranchBase rt pool Jexit Jloop Jcont p12)

private abbrev normAscentMaxExpr (rt pool : BitVec 64) (Jloop : J13) (J5 : J11)
    (p12 : Tup Val T13) (k abase pbase : BitVec 64) : Expr Val Cont [i64] :=
  normAscentExpr rt pool (fun _ _ => True) Jloop (fun _ _ => True) p12 |> nKLetB false |> nKJnzF
  |> nKLet64 0#64 |> nKLet64 0#64 |> nKLet64 0#64 |> nKLet64 0#64 |> nKLoad64 0#64
  |> nKGrpIn11 (fun _ _ => True) |> nKLetB false |> nKJnzF
  |> nKGrpIn11 (fun _ _ => True) |> nKLetB false |> nKJnzF
  |> nKGrpIn11 J5 |> nKLetB false |> nKJnzF
  |> nKLet64 0#64 |> nKLet64 0#64 |> nKLet64 0#64 |> nKLoad64 k
  |> nKLet64 0#64 |> nKLet64 0#64 |> nKLet64 0#64 |> nKLoad64 abase
  |> nKLet64 0#64 |> nKLet64 0#64 |> nKLet64 0#64 |> nKLoad64 pbase

local macro "wp_op" : tactic =>
  `(tactic| (first | rw [wp_let_add_eq] | rw [wp_let_sub_eq] | rw [wp_let_mul_eq] |
    rw [wp_let_shl_eq]) <;> dsimp only [Arg.val, lift2, i64, i32] <;>
    try simp only [BitVec.toNat_ofNat, Nat.reduceMod])
local macro "wp_jnz" : tactic =>
  `(tactic| rw [wp_let_cmp_eq, wp_jnz] <;>
    dsimp only [Arg.val, liftCmp, i64, i32] <;>
    try simp only [cast_eq, evalBits_eq_beq, evalBits_ne_bne, evalBits_ugt_eq, evalBits_ult_eq,
      evalBits_ule_eq, beq_iff_eq, bne_iff_ne, beq_eq_false_iff_ne, bne_eq_false_iff_eq])
local macro "wp_st" : tactic => `(tactic| rw [wp_store] <;> dsimp only [Arg.val])
local macro "wp_ld" : tactic => `(tactic| wp_op <;> wp_op <;> rw [wp_load] <;> dsimp only [Arg.val])
local macro "wp_ld3" : tactic =>
  `(tactic| wp_op <;> wp_op <;> wp_op <;> rw [wp_load] <;> dsimp only [Arg.val])

private theorem liveLevelIn_ne_zero_nm {H : LkHeapMap} {p : BitVec 64} {u : LkLevel}
    (h : LiveLevelIn H p u) : p ≠ 0#64 := by
  cases u with
  | zero => rw [h]; decide
  | succ _ | param _ | mvar _ => rcases h with ⟨_, hc, _⟩; exact hc.1
  | max _ _ | imax _ _ => rcases h with ⟨_, _, hc, _, _⟩; exact hc.1

private theorem lkProtected_step_sub {H0 H1 H2 : LkHeapMap} {R0 Tsub T1 T2 : BitVec 64 → Nat}
    (hs1 : LkTempStateLe H0 R0 H1 T1) (hTsub1 : ∀ q, Tsub q ≤ T1 q)
    (hTsub2 : ∀ q, Tsub q ≤ T2 q) (hle : LkHeapLeOn (LkProtected H0 H1 T2) H1 H2) :
    LkHeapLeOn (LkProtected H0 H1 Tsub) H1 H2 ∧
    (∀ p, LkProtected H0 H1 Tsub p → LkProtected H0 H2 Tsub p) ∧
    (∀ p u, LkProtected H0 H1 Tsub p → LiveLevelIn H1 p u → LiveLevelIn H2 p u) := by
  have hle0 : LkHeapLeOn (LkProtected H0 H1 Tsub) H1 H2 :=
    LkHeapLeOn.anti (fun _ hp => lkProtected_mono_T hTsub2 hp) hle
  refine ⟨hle0, fun p hp => hp.elim Or.inl fun hR => ?_, fun p u hp hu => ?_⟩
  · exact Or.inr (heapReach_of_heapLeOn
      (liveFootprint_reach hs1.2.2.1 fun q hq => hs1.2.2.2.1 q (Nat.lt_of_lt_of_le hq (hTsub1 q)))
      (LkHeapLeOn.anti (fun _ h => Or.inr h) hle0) (fun _ hr => TwoZoneReach.root hr) p hR)
  · exact liveLevelIn_mono_on hle0 (fun a b ha he => ha.elim
      (fun h0 => Or.inl ((lkTempStateLe_rev_H0 hs1).2 a b h0 he))
      (fun hR => Or.inr (TwoZoneReach.step hR he))) hp hu

private theorem lkNormFramesWfTz_mono_sub {H0 H1 H2 : LkHeapMap} {R0 T0 Tsub T1 : BitVec 64 → Nat}
    {lu0 : LkLevel} (hs1 : LkTempStateLe H0 R0 H1 T1) (hTsub1 : ∀ q, Tsub q ≤ T1 q)
    (hle : LkHeapLeOn (LkProtected H0 H1 Tsub) H1 H2) (hT0 : ∀ q, T0 q ≤ Tsub q) :
    ∀ {fs : List LkNormFrame} {aOff pOff : Nat},
      (∀ q, rcList ((lkNormAllArgs fs).map Prod.snd) q ≤ Tsub q) →
      (∀ q, lkNormQuadsRc (lkNormQuadWords fs) q ≤ Tsub q) →
      LkNormFramesWfTz H0 T0 H1 lu0 fs aOff pOff →
      LkNormFramesWfTz H0 T0 H2 lu0 fs aOff pOff
  | [], _, _, _, _, _ => trivial
  | f :: rest, aOff, pOff, hTa, hTf, ⟨hf, hrest⟩ => by
    have hstep0 := lkProtected_step_sub hs1 (fun q => Nat.le_trans (hT0 q) (hTsub1 q)) hT0 hle
    have hstepSub := lkProtected_step_sub hs1 hTsub1 (fun _ => Nat.le_refl _) hle
    have hTaRest : ∀ q, rcList ((lkNormAllArgs rest).map Prod.snd) q ≤ Tsub q := fun q => by
      have h := hTa q
      simp only [lkNormAllArgs, List.map_append, rcList_append, rcAdd] at h; omega
    have hTfRest : ∀ q, lkNormQuadsRc (lkNormQuadWords rest) q ≤ Tsub q := fun q => by
      have h := hTf q
      simp only [lkNormQuadWords, lkNormQuadsRc] at h
      split at h
      · simp only [rcAdd1] at h; split at h <;> omega
      · exact h
    refine ⟨?_, lkNormFramesWfTz_mono_sub hs1 hTsub1 hle hT0 hTaRest hTfRest hrest⟩
    cases f with
    | maxFrame k ab pb orig args pend =>
      rcases hf with ⟨h1, h2, h3, h4, ha, hp⟩
      refine ⟨h1, h2, h3, h4, fun e he => ?_, fun e he => ?_⟩
      · have hpos : 0 < Tsub e.2 := by
          have hmem : e.2 ∈ (lkNormAllArgs (LkNormFrame.maxFrame k ab pb orig args pend ::
              rest)).map Prod.snd := by
            simp only [lkNormAllArgs, LkNormFrame.argSlice, List.map_append, List.mem_append]
            exact Or.inl (List.mem_map_of_mem (f := Prod.snd) he)
          exact Nat.lt_of_lt_of_le (rcList_pos_of_mem hmem) (hTa e.2)
        exact hstepSub.2.2 e.2 e.1 (lkProtected_of_T hpos) (ha e he)
      · exact ⟨hstep0.2.2 e.2 e.1 (hp e he).2.1 (hp e he).1,
          hstep0.2.1 e.2 (hp e he).2.1, (hp e he).2.2⟩
    | imaxLhs _ _ _ rp =>
      rcases hf with ⟨h1, h2, hr, hrP, hs⟩
      exact ⟨h1, h2, hstep0.2.2 rp _ hrP hr, hstep0.2.1 rp hrP, hs⟩
    | imaxRhs k orig lhsNorm lp rp =>
      rcases hf with ⟨h1, h2, hl⟩
      have hpos : 0 < Tsub lp :=
        Nat.lt_of_lt_of_le (lkNormQuadsRc_pos_of_frame (List.mem_cons_self)) (hTf lp)
      exact ⟨h1, h2, hstepSub.2.2 lp lhsNorm (lkProtected_of_T hpos) hl⟩
    | addOff _ _ => exact hf

section NormMainHelpers
variable {Γ : Env} {rt pool : BitVec 64} {H0 H1 : LkHeapMap} {R0 T0 : BitVec 64 → Nat}
  {ext : AllocMap} {lu0 : LkLevel} {st : LkNormTzSt}
  {F : Mem 64 → Prop} {Q : Post [i64]} {X : XPost} {Jloop Jcont : J13}

private theorem lkNormDescentMax_le_wp {bp : BitVec 64} {isNz : Bool} {l1 l2 : LkLevel}
    {m1 : Mem 64} {J5 : J8}
    (hRealloc : Γ.Has "c0_mheap_realloc" c0MheapReallocSpec)
    (hTag : Γ.Has "lk_obj_tag" lkObjTagSpec) (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec)
    (hRaw : lkNormTzStRawInvLe H0 H1 R0 T0 ext st) (hSem : st.SemInv H0 T0 lu0)
    (hNb : lkNormTzStNb st)
    (hoom : st.oom = 0#32) (hhr : st.hasRes = 0#32)
    (hbp : LiveLevelIn st.H bp st.curLvl.getLevelOffset) (hbpProt : LkProtected H0 st.H T0 bp)
    (hkind : (st.curLvl.getLevelOffset = .max l1 l2 ∧ isNz = false) ∨
      (st.curLvl.getLevelOffset = .imax l1 l2 ∧ isNz = true ∧ l2.isNeverZero = true))
    (hm1 : st.Mem rt ext F m1)
    (hJ5 : ∀ (fcap' fPtr' ftop' pcap' pPtr' ptop' cur' : BitVec 64) (oom' : BitVec 32) m',
      Jcont (fcap', fPtr', ftop', st.acap, st.aPtr, st.atop, pcap', pPtr', ptop', cur',
        st.hasRes, st.res, oom', ()) m' →
      J5 (fcap', fPtr', ftop', pcap', pPtr', ptop', cur', oom', ()) m')
    (hStep : ∀ (st' : LkNormTzSt) m', st'.work < st.work → lkNormTzStInvLe H0 H1 R0 T0 ext lu0 st' →
      st'.Mem rt ext F m' → Jloop st'.args m' ∧ Jcont st'.args m') :
    wp Γ Q X (normDescentMaxExpr rt pool Jloop J5 st.args
      (BitVec.ofNat 64 st.curLvl.getOffset) bp (if isNz then 1#32 else 0#32)) m1 := by
  conv => arg 4; whnf
  dsimp only [LkNormTzSt.args]; dsimp only [LkNormTzSt.Mem] at hm1; have hRawOrig := hRaw
  have hcurNb : LkLevelNatsBound st.curLvl := hNb.2.1 hhr
  have hbaseNb : LkLevelNatsBound st.curLvl.getLevelOffset :=
    lkLevelNatsBound_getLevelOffset hcurNb
  have hl12Nb : LkLevelNatsBound l1 ∧ LkLevelNatsBound l2 := by
    rcases hkind with ⟨hb, _⟩ | ⟨hb, _, _⟩ <;> (rw [hb] at hbaseNb; exact hbaseNb)
  rcases hRaw with ⟨hle1, hsSt, hfresh, hflen, hftopLe, hfPos, hfCap, hfRawGe, hfRawLt, hfTot,
    halen, hatopLe, haPos, haCap, haRawGe, haRawLt, haTot, hplen, hptopLe, hpPos, hpCap,
    hpRawGe, hpRawLt, hpTot⟩
  rcases hSem with ⟨hfW, haW, hpW, hfrWf, _, hcur0, _⟩
  obtain ⟨hcurReal, _, hchain⟩ := hcur0 hhr
  have hcurSz : lkLevelSize st.curLvl ≤ lkLevelSize lu0 := LkNormChainRev.size_le hchain
  have hcurOffLt : st.curLvl.getOffset < 2 ^ 60 :=
    liveLevelIn_getOffset_lt_2_60 (lkTwoZoneExt_align16 (sep_h5 hm1)) hcurReal
  let kBv := BitVec.ofNat 64 st.curLvl.getOffset
  have hkNat : kBv.toNat = st.curLvl.getOffset := by
    dsimp only [kBv]; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hbaseSize := lkLevel_size_eq_offset_add_base st.curLvl
  have hbaseWork := lkNormWork_eq_offset_add_base st.curLvl
  have hrcEq0 : ∀ fW', lkNormQuadsRc fW' = lkNormQuadsRc st.fWords →
      lkNormStateRc T0 st.aWords fW' st.hasRes st.res 1#32 = st.rcT T0 := fun fW' hq => by
    simp [LkNormTzSt.rcT, lkNormStateRc, hhr, hq]
  have hOom0 : ∀ (st' : LkNormTzSt) m', st'.oom = 1#32 → lkNormTzStRawInvLe H0 H1 R0 T0 ext st' →
      st'.Mem rt ext F m' → Jloop st'.args m' ∧ Jcont st'.args m' := fun st' m' ho hr hm' =>
    hStep st' m' (by simp [LkNormTzSt.work, lkNormStateWork, hoom, ho]; omega)
      ⟨hr, fun h => absurd (ho.symm.trans h) (by decide)⟩ hm'
  have hbp12 : (∀ {ext' : AllocMap} {F' m' Q' X'},
      (LkTwoZoneExtInv rt st.H LkPersistMap.empty ext' ⋆ F') m' →
      (∀ up, LiveLevelIn st.H up l1 → LkProtected H0 st.H T0 up → Q' (up, ()) m') →
      lkCtorGetSpec (bp, 0#32, ()) m' Q' X') ∧
    (∀ {ext' : AllocMap} {F' m' Q' X'},
      (LkTwoZoneExtInv rt st.H LkPersistMap.empty ext' ⋆ F') m' →
      (∀ vp, LiveLevelIn st.H vp l2 → LkProtected H0 st.H T0 vp → Q' (vp, ()) m') →
      lkCtorGetSpec (bp, 1#32, ()) m' Q' X') ∧
    lkLevelSize st.curLvl = st.curLvl.getOffset + (lkLevelSize l1 + lkLevelSize l2 + 1) ∧
    lkNormWork st.curLvl = 2 * st.curLvl.getOffset + (6 + lkNormWork l1 + lkNormWork l2) := by
    rcases hkind with ⟨hb, _⟩ | ⟨hb, _, _⟩
    · rw [hb] at hbp hbaseSize hbaseWork; simp only [lkLevelSize, lkNormWork] at hbaseSize hbaseWork
      exact ⟨fun hm' hq => lkTwoZoneExt_level_max_lhsLe hsSt hm' hbp hbpProt hq,
        fun hm' hq => lkTwoZoneExt_level_max_rhsLe hsSt hm' hbp hbpProt hq, hbaseSize, hbaseWork⟩
    · rw [hb] at hbp hbaseSize hbaseWork; simp only [lkLevelSize, lkNormWork] at hbaseSize hbaseWork
      exact ⟨fun hm' hq => lkTwoZoneExt_level_imax_lhsLe hsSt hm' hbp hbpProt hq,
        fun hm' hq => lkTwoZoneExt_level_imax_rhsLe hsSt hm' hbp hbpProt hq, hbaseSize, hbaseWork⟩
  refine wp_fwd_join fun J7 hJ7 => lkTwoZoneExt_growFramesPlus2_wp
    (onOk := fun nc np => Expr.jump J7 (Arg.var nc, Arg.var np, Arg.var 0#32, ()))
    hRealloc hfresh hflen hfPos hfCap hftopLe hfRawGe hfRawLt hfTot
    (by fperm hm1 : (LkTwoZoneExtInv rt st.H LkPersistMap.empty
        (allocMap3 ext st.fPtr st.fRawCap st.aPtr st.aRawCap st.pPtr st.pRawCap) ⋆
      bytes st.fPtr (bytes64 st.fWords ++ st.fTail) ⋆
      (bytes st.aPtr (bytes64 st.aWords ++ st.aTail) ⋆
        bytes st.pPtr (bytes64 st.pWords ++ st.pTail) ⋆ F)) m1)
    (fun m' hm' => (hOom0 { st with oom := 1#32 } m' rfl
      ⟨hle1, by dsimp only [LkNormTzSt.rcT]; rw [hrcEq0 st.fWords rfl]; exact hsSt,
        hfresh, hflen, hftopLe, hfPos, hfCap, hfRawGe, hfRawLt, hfTot, halen, hatopLe, haPos,
        haCap, haRawGe, haRawLt, haTot, hplen, hptopLe, hpPos, hpCap, hpRawGe, hpRawLt, hpTot⟩
      (by dsimp only [LkNormTzSt.Mem]; fperm hm')).1)
    fun fcap' fPtr' fRawCap' fTail' m2 hfr1 hft2 hfP1 hfC1 hfRG1 hfRL1 hfT1 h64 hm2 => ?_
  refine hJ7 _ m2 <| wpCall hGet <| hbp12.1 (sep_h3 hm2) fun s0p hs0 hs0P =>
    wpCall hGet <| hbp12.2.1 (sep_h3 hm2) fun s1p hs1 hs1P => wp_fwd_join fun J8 hJ8 => ?_
  have hOomP : ∀ m', (LkTwoZoneExtInv rt st.H LkPersistMap.empty
        (allocMap3 ext fPtr' fRawCap' st.aPtr st.aRawCap st.pPtr st.pRawCap) ⋆
      bytes st.pPtr (bytes64 st.pWords ++ st.pTail) ⋆
      (bytes fPtr' (bytes64 st.fWords ++ fTail') ⋆
        bytes st.aPtr (bytes64 st.aWords ++ st.aTail) ⋆ F)) m' →
      Jloop (fcap', fPtr', st.ftop, st.acap, st.aPtr, st.atop, st.pcap, st.pPtr, st.ptop,
        st.cur, st.hasRes, st.res, 1#32, ()) m' := fun m' hm' =>
    (hOom0 { st with
        fcap := fcap', fPtr := fPtr', fRawCap := fRawCap', fTail := fTail', oom := 1#32 } m' rfl
      ⟨hle1, by dsimp only [LkNormTzSt.rcT]; rw [hrcEq0 st.fWords rfl]; exact hsSt,
        hfr1, hflen, by dsimp only; omega, hfP1, hfC1, hfRG1, hfRL1, hfT1, halen, hatopLe,
        haPos, haCap, haRawGe, haRawLt, haTot, hplen, hptopLe, hpPos, hpCap, hpRawGe, hpRawLt,
        hpTot⟩ (by dsimp only [LkNormTzSt.Mem]; fperm hm')).1
  refine lkTwoZoneExt_growU64Plus2_wp
    (onOk := fun nc np => Expr.jump J8 (Arg.var nc, Arg.var np, Arg.var 0#32, ()))
    hRealloc hfr1 hplen hpPos hpCap hptopLe hpRawGe hpRawLt hpTot
    (by fperm hm2) (hOomP m2 (by fperm hm2)) hOomP
    fun pcap' pPtr' pRawCap' pTail' m3 hfr2 hpt2 hpP2 hpC2 hpRG2 hpRL2 hpT2 h16 hm3 => ?_
  refine hJ8 _ m3 ?_; wp_op; wp_op; wp_st
  refine lkU64Push1 (ws := st.pWords) (top := st.ptop) (w := s1p) hplen (by omega)
    (by omega) (sep_2of3 hm3) fun m4 hm4 => ?_
  have hpt1 := bv64_add1 (a := st.ptop) (by omega)
  have hpt2v := bv64_add1 (a := st.ptop + (1 : BitVec 64)) (by omega)
  wp_op; wp_op; wp_op; wp_st
  refine lkU64Push1 (ws := st.pWords ++ [s1p]) (top := st.ptop + (1 : BitVec 64)) (w := s0p)
    (by rw [List.length_append, List.length_singleton, hplen, hpt1])
    (by simp [List.length_drop]; omega) (by simp [List.length_drop]; omega) hm4 fun m5 hm5 => ?_
  wp_op; have hm5' : (LkTwoZoneExtInv rt st.H LkPersistMap.empty
        (allocMap3 ext fPtr' fRawCap' st.aPtr st.aRawCap pPtr' pRawCap') ⋆
      bytes fPtr' (bytes64 st.fWords ++ fTail') ⋆ bytes st.aPtr (bytes64 st.aWords ++ st.aTail) ⋆
      bytes pPtr' (bytes64 (st.pWords ++ [(l2, s1p), (l1, s0p)].map Prod.snd) ++
        pTail'.drop 16) ⋆ F) m5 := by
    rw [List.drop_drop, show (st.pWords ++ [s1p]) ++ [s0p] =
      st.pWords ++ [(l2, s1p), (l1, s0p)].map Prod.snd by simp [List.append_assoc]] at hm5
    dsimp only [vals, Arg.val] at hm5; fperm hm5
  refine wp_join_state (ts := [i64, i64])
    (α := BitVec 64 × BitVec 64 × List LkNormFrame × List (BitVec 64) × List UInt8 × LkLevel)
    (fun x => (x.1, x.2.1, ()))
    (fun x m6 => let (ft', mk', fs', fw', ftl', mOrig) := x
      fw' = lkNormQuadWords fs' ∧ fw'.length = 4 * ft'.toNat ∧ ft'.toNat + 1 ≤ fcap'.toNat ∧
      lkNormQuadsRc fw' = lkNormQuadsRc st.fWords ∧
      8 * fw'.length + ftl'.length = fRawCap' ∧ 32 ≤ ftl'.length ∧
      lkNormAllArgs fs' = lkNormAllArgs st.frames ∧ lkNormAllPend fs' = lkNormAllPend st.frames ∧
      LkNormFramesWfTz H0 T0 st.H lu0 fs' 0 0 ∧ mk'.toNat < 2 ^ 60 ∧
      lkLevelSize mOrig ≤ lkLevelSize lu0 ∧ lkLevelSize l1 ≤ lkLevelSize mOrig ∧
      lkLevelSize l2 ≤ lkLevelSize mOrig ∧
      lkFinishMaxLex (lkFlattenMax (lkLevelNormalizeLex l1) ++
        lkFlattenMax (lkLevelNormalizeLex l2)) mk'.toNat = lkLevelNormalizeLex mOrig ∧
      LkNormChainRev lu0 fs'.reverse mOrig ∧ lkNormFramesWork fs' ≤ lkNormFramesWork st.frames + 1 ∧
      (∀ f ∈ fs', lkNormFrameNb f) ∧ LkLevelNatsBound mOrig ∧
      (LkTwoZoneExtInv rt st.H LkPersistMap.empty
          (allocMap3 ext fPtr' fRawCap' st.aPtr st.aRawCap pPtr' pRawCap') ⋆
        bytes fPtr' (bytes64 fw' ++ ftl') ⋆ bytes st.aPtr (bytes64 st.aWords ++ st.aTail) ⋆
        bytes pPtr' (bytes64 (st.pWords ++ [(l2, s1p), (l1, s0p)].map Prod.snd) ++
          pTail'.drop 16) ⋆ F) m6) ?_ ?_
  · rintro _ ⟨ft', mk', fs', fw', ftl', mOrig⟩ m6
      ⟨hfw', hfl', hft1', hqrc', hfT', h32', hAA', hAP', hWf', hmkLt, hmoSz, hl1Sz, hl2Sz,
        hfinEq, hch', hfwk', hfsNb', hmOrigNb, hm6⟩
    rw [Blocks.get_here]; wp_op; wp_op; wp_op; wp_st; wp_op; wp_op; wp_op; wp_st
    wp_op; wp_op; wp_op; wp_st; wp_op; wp_op; wp_op; wp_st
    refine lkQuadPush4Step hfl' (by omega) h32' (by omega) (sep_2of5 hm6) fun m7 hm7 => ?_
    wp_op; have hftn := bv64_add1 (a := ft') (by omega)
    have hqrcPush : lkNormQuadsRc (fw' ++ [0#64, mk', st.atop, st.ptop]) =
        lkNormQuadsRc st.fWords := by
      rw [lkNormQuadsRc_append4 hfl', ite_eq_right (by decide), hqrc']
    have hm7' : (LkTwoZoneExtInv rt st.H LkPersistMap.empty
          (allocMap3 ext fPtr' fRawCap' st.aPtr st.aRawCap pPtr' pRawCap') ⋆
        bytes pPtr' (bytes64 (st.pWords ++ [(l2, s1p), (l1, s0p)].map Prod.snd) ++ pTail'.drop 16) ⋆
        (bytes fPtr' (bytes64 (fw' ++ [0#64, mk', st.atop, st.ptop]) ++ ftl'.drop 32) ⋆
          bytes st.aPtr (bytes64 st.aWords ++ st.aTail) ⋆ F)) m7 := by
      dsimp only [vals, Arg.val] at hm7; fperm hm7
    refine wp_fwd_join fun J10 hJ10 => lkNormPendDrainDesc_le_wp hRealloc hTag hGet hsSt hfr2
      hplen (by simp [hplen]; omega) (by simp)
      (by dsimp only [vals, Arg.val]; rw [hpt2v, hpt1]; omega) hpP2 hpC2 hpRG2 hpRL2
      (by simp [List.length_drop]; omega)
      (fun e he => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl
        · exact ⟨hs1, hs1P, hl2Sz⟩
        · exact ⟨hs0, hs0P, hl1Sz⟩)
      (fun e he => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl
        · exact hl12Nb.2
        · exact hl12Nb.1) hm7'
      (fun pcap2 pPtr2 ptop2 pRawCap2 pWords2 pTail2 m8 hfr3 hpw3 hpt3 hpP3 hpC3 hpRG3 hpRL3
          hpT3 hm8 => hJ10 _ m8 <| jump_apply <| hJ5 _ _ _ _ _ _ _ _ m8 (hOom0
        { st with
          fcap := fcap', fPtr := fPtr', ftop := ft' + (1 : BitVec 64), pcap := pcap2, pPtr := pPtr2,
          ptop := ptop2, oom := 1#32, fRawCap := fRawCap', fTail := ftl'.drop 32,
          fWords := fw' ++ [0#64, mk', st.atop, st.ptop], pRawCap := pRawCap2, pWords := pWords2,
          pTail := pTail2 } m8 rfl
        ⟨hle1, by dsimp only [LkNormTzSt.rcT]; rw [hrcEq0 _ hqrcPush]; exact hsSt,
          hfr3, by simp [hfl']; omega, by dsimp only; omega, hfP1, hfC1, hfRG1, hfRL1,
          by simp [List.length_drop]; omega, halen, hatopLe, haPos, haCap, haRawGe, haRawLt, haTot,
          hpw3, hpt3, hpP3, hpC3, hpRG3, hpRL3, hpT3⟩
        (by dsimp only [LkNormTzSt.Mem]; fperm hm8)).2)
      fun pcap2 pPtr2 ptop2 item itemLvl pRawCap2 pend2 pTail2 m8 hfr3 hpt3 hpLe3 hpP3 hpC3
        hpRG3 hpRL3 hpT3 hitReal hitProt hitSz hitNb hpend3 hpendNb3 hred3 hwk3 hm8 => ?_
    let fMax2 := LkNormFrame.maxFrame mk' st.atop st.ptop mOrig [] pend2
    exact hJ10 _ m8 <| jump_apply <| hJ5 _ _ _ _ _ _ _ _ m8 (hStep
      { st with
        fcap := fcap', fPtr := fPtr', ftop := ft' + (1 : BitVec 64), pcap := pcap2, pPtr := pPtr2,
        ptop := ptop2, cur := item, oom := 0#32, fRawCap := fRawCap', fTail := ftl'.drop 32,
        fWords := fw' ++ [0#64, mk', st.atop, st.ptop], pRawCap := pRawCap2,
        pWords := st.pWords ++ pend2.map Prod.snd, pTail := pTail2, curLvl := itemLvl,
        frames := fs' ++ [fMax2] } m8
      (by simp only [LkNormTzSt.work, lkNormStateWork, hoom, hhr, ne_eq, not_true_eq_false,
            ↓reduceIte, lkNormFramesWork_append, lkNormFramesWork, lkNormFrameWork, fMax2]
          simp only [lkNormPendWork] at hwk3; omega)
      ⟨⟨hle1, by dsimp only [LkNormTzSt.rcT]
                 simpa [LkNormTzSt.rcT, lkNormStateRc, hoom, hhr, hqrcPush] using hsSt,
          hfr3, by simp [hfl']; omega, by dsimp only; omega, hfP1, hfC1, hfRG1, hfRL1,
          by simp [List.length_drop]; omega, halen, hatopLe, haPos, haCap, haRawGe, haRawLt, haTot,
          by simp [hplen]; omega, hpLe3, hpP3, hpC3, hpRG3, hpRL3, by simp [hpT3]⟩,
        fun _ => ⟨⟨by simp [lkNormQuadWords_append, lkNormQuadWords, LkNormFrame.words,
            hfw', fMax2],
          by simp [lkNormAllArgs_append, lkNormAllArgs, LkNormFrame.argSlice, hAA', haW, fMax2],
          by simp [lkNormAllPend_append, lkNormAllPend, LkNormFrame.pendSlice, hAP', hpW, fMax2],
          by rw [lkNormFramesWfTz_append]
             exact ⟨hWf', ⟨⟨by have h := congrArg List.length haW; simp [halen, ← hAA'] at h; omega,
               by have h := congrArg List.length hpW; simp [hplen, ← hAP'] at h; omega,
               hmkLt, hmoSz, fun _ h => by simp at h, hpend3⟩, trivial⟩⟩,
          Or.inl hhr, fun _ => ⟨hitReal, hitProt, by
            rw [List.reverse_append]; refine ⟨?_, hitSz, hch'⟩
            dsimp only [lkNormFrameApply, LkNormFrame.orig, fMax2]
            rw [List.map_nil, List.nil_append, lkFinishMaxLex_eq_of_reduce_eq hred3, ← hfinEq]
            simp [lkNormPendFlat]⟩, fun h => absurd (hhr.symm.trans h) (by decide)⟩,
          ⟨fun f hf => by
            rcases List.mem_append.mp hf with hf | hf
            · exact hfsNb' f hf
            · rw [List.mem_singleton.mp hf]
              exact ⟨hmOrigNb, fun _ h => by simp at h, hpendNb3⟩,
           fun _ => hitNb, fun h => absurd (hhr.symm.trans h) (by decide)⟩⟩⟩
      (by dsimp only [LkNormTzSt.Mem]; fperm hm8)).2
  · intro J9 hJ9
    rcases hkind with ⟨hb, rfl⟩ | ⟨hb, rfl, hnzT⟩
    · wp_jnz; exact jnz_ne_f rfl (hJ9 (st.ftop, kBv, st.frames, st.fWords, fTail', st.curLvl) m5
        ⟨hfW, hflen, by omega, rfl, hfT1, by omega, rfl, rfl, hfrWf, by omega, hcurSz, by omega,
          by omega, by rw [hkNat, ← lkLevelNormalizeLex_of_base_max hb], hchain, Nat.le_succ _,
          hNb.1, hcurNb, hm5'⟩)
    · wp_jnz; refine jnz_ne_t (by decide) <| wp_fwd_join fun J10 hJ10 => ?_
      have hbaseSz : lkLevelSize (.imax l1 l2) ≤ lkLevelSize st.curLvl := by
        rw [← hb]; exact lkLevel_getLevelOffset_size_le st.curLvl
      have hbaseNorm : lkFinishMaxLex (lkFlattenMax (lkLevelNormalizeLex l1) ++
          lkFlattenMax (lkLevelNormalizeLex l2)) 0 = lkLevelNormalizeLex (.imax l1 l2) := by
        simpa [LkLevel.getOffset, LkLevel.addOffset] using
          (lkLevelNormalizeLex_of_base_imax_nz (u := .imax l1 l2) (l1 := l1) (l2 := l2)
            rfl hnzT).symm
      by_cases hkPos : 0 < st.curLvl.getOffset
      · wp_jnz; refine jnz_t (bv64_ult_t (by change 0 < kBv.toNat; omega)) ?_
        wp_op; wp_op; wp_op; wp_st; wp_op; wp_op; wp_op; wp_st
        wp_op; wp_op; wp_op; wp_st; wp_op; wp_op; wp_op; wp_st
        refine lkQuadPush4Step hflen (by omega) (by omega) (by omega) (sep_2of5 hm5')
          fun m6 hm6 => ?_
        wp_op; have hft1 := bv64_add1 (a := st.ftop) (by omega)
        let fAdd := LkNormFrame.addOff kBv st.curLvl
        exact hJ10 _ m6 <| jump_apply <| hJ9 (st.ftop + (1 : BitVec 64), 0#64, st.frames ++ [fAdd],
            st.fWords ++ [3#64, kBv, 0#64, 0#64], fTail'.drop 32, .imax l1 l2) m6
          ⟨by simp [lkNormQuadWords_append, lkNormQuadWords, LkNormFrame.words, hfW, fAdd],
            by rw [List.length_append, hflen, hft1]; simp; omega, by omega,
            by rw [lkNormQuadsRc_append4 hflen, ite_eq_right (by decide)],
            by simp [List.length_drop]; omega, by simp [List.length_drop]; omega,
            by simp [lkNormAllArgs_append, lkNormAllArgs, LkNormFrame.argSlice, fAdd],
            by simp [lkNormAllPend_append, lkNormAllPend, LkNormFrame.pendSlice, fAdd],
            by rw [lkNormFramesWfTz_append]; exact ⟨hfrWf, ⟨⟨by omega, hcurSz⟩, trivial⟩⟩,
            by decide, Nat.le_trans hbaseSz hcurSz, by simp [lkLevelSize]; omega,
            by simp [lkLevelSize]; omega, hbaseNorm,
            by rw [List.reverse_append]; refine ⟨?_, hbaseSz, hchain⟩
               dsimp only [lkNormFrameApply, LkNormFrame.orig, fAdd]
               rw [← hbaseNorm, hkNat, ← lkLevelNormalizeLex_of_base_imax_nz hb hnzT],
            by simp [lkNormFramesWork_append, lkNormFramesWork, lkNormFrameWork, fAdd],
            fun f hf => by
              rcases List.mem_append.mp hf with hf | hf
              · exact hNb.1 f hf
              · rw [List.mem_singleton.mp hf]; exact hcurNb,
            hl12Nb,
            by dsimp only [vals, Arg.val] at hm6; fperm hm6⟩
      · have hcurEq : st.curLvl = .imax l1 l2 := by
          rw [← lkLevel_addOffset_getOffset st.curLvl, show st.curLvl.getOffset = 0 by omega, hb]
          rfl
        wp_jnz; exact jnz_f (bv64_ult_f (by change ¬ 0 < kBv.toNat; omega)) (hJ10 _ m5 <|
          jump_apply <| hJ9 (st.ftop, 0#64, st.frames, st.fWords, fTail', st.curLvl) m5
            ⟨hfW, hflen, by omega, rfl, hfT1, by omega, rfl, rfl, hfrWf,
              by decide, hcurSz, by omega, by omega,
              by rw [hcurEq]; exact hbaseNorm, hchain, Nat.le_succ _, hNb.1, hcurNb, hm5'⟩)

private theorem lkNormDescent_le_wp {m : Mem 64}
    (hRealloc : Γ.Has "c0_mheap_realloc" c0MheapReallocSpec) (hInc : Γ.Has "lk_inc" lkIncSpec)
    (hTag : Γ.Has "lk_obj_tag" lkObjTagSpec) (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec)
    (hCheap : Γ.Has "lk_level_is_already_norm_cheap" lkLevelIsAlreadyNormCheapSpec)
    (hGOff : Γ.Has "lk_level_get_offset" lkLevelGetOffsetSpec)
    (hGLOff : Γ.Has "lk_level_get_level_offset" lkLevelGetLevelOffsetLiveSpec)
    (hNZ : Γ.Has "lk_level_is_never_zero" lkLevelIsNeverZeroSpec)
    (hRaw : lkNormTzStRawInvLe H0 H1 R0 T0 ext st) (hSem : st.SemInv H0 T0 lu0)
    (hNb : lkNormTzStNb st) (hoom : st.oom = 0#32)
    (hhr : st.hasRes = 0#32) (hm : st.Mem rt ext F m)
    (hStep : ∀ (st' : LkNormTzSt) m', st'.work < st.work → lkNormTzStInvLe H0 H1 R0 T0 ext lu0 st' →
      st'.Mem rt ext F m' → Jloop st'.args m' ∧ Jcont st'.args m') :
    wp Γ Q X (normDescentExpr rt pool Jloop Jcont st.args) m := by
  conv => arg 4; whnf
  dsimp only [LkNormTzSt.args]; have hRawOrig := hRaw; have hSemOrig := hSem
  rcases hRaw with ⟨hle1, hsSt, hfresh, hflen, hftopLe, hfPos, hfCap, hfRawGe, hfRawLt, hfTot,
    halen, hatopLe, haPos, haCap, haRawGe, haRawLt, haTot, hplen, hptopLe, hpPos, hpCap,
    hpRawGe, hpRawLt, hpTot⟩
  rcases hSem with ⟨hfW, haW, hpW, hfrWf, _, hcur0, _⟩
  obtain ⟨hcurReal, hcurProt, hchain⟩ := hcur0 hhr
  have hcurSz : lkLevelSize st.curLvl ≤ lkLevelSize lu0 := LkNormChainRev.size_le hchain
  have hcurOffLt : st.curLvl.getOffset < 2 ^ 60 :=
    liveLevelIn_getOffset_lt_2_60 (lkTwoZoneExt_align16 (sep_h5 hm)) hcurReal
  have hcs := lkTempStateLe_objWf_csSz hsSt
  have hLH := lkTwoZoneExt_to_liveHeapInv (sep_h5 hm) hcs
  have hrcEqOom : lkNormStateRc T0 st.aWords st.fWords st.hasRes st.res 1#32 = st.rcT T0 := by
    simp [LkNormTzSt.rcT, lkNormStateRc, hhr]
  have hOom0 : ∀ (st' : LkNormTzSt) m', st'.oom = 1#32 → lkNormTzStRawInvLe H0 H1 R0 T0 ext st' →
      st'.Mem rt ext F m' → Jloop st'.args m' ∧ Jcont st'.args m' := fun st' m' ho hr hm' =>
    hStep st' m' (by simp [LkNormTzSt.work, lkNormStateWork, hoom, ho]; omega)
      ⟨hr, fun h => absurd (ho.symm.trans h) (by decide)⟩ hm'
  refine wp_fwd_join fun J3 hJ3 => wpCall hCheap <|
    lkTwoZoneExt_level_is_already_norm_cheap (sep_h5 hm) hcurReal ?_
  cases hch : lkLevelIsAlreadyNormCheap st.curLvl with
  | true =>
    have hcurL := liveLevelIn_liveObjAt hcurReal
    wp_jnz; refine jnz_ne_t (by decide) <| wpCall hInc <|
      lkTwoZoneExt_inc_step (sep_h5 hm) hcurL fun m1 hm1 => ?_
    obtain ⟨hsInc, hleInc⟩ := lkTempStateLe_inc hsSt hcurL
    have hrcInc : rcAdd1 (st.rcT T0) st.cur =
        lkNormStateRc T0 st.aWords st.fWords 1#32 st.cur 0#32 := by
      simp [LkNormTzSt.rcT, lkNormStateRc, hoom, hhr, rcList_cons, rcList_nil,
        rcAdd_rcAdd1_right, rcAdd_zero_right]
    rw [hrcInc] at hsInc
    have hT0Le : ∀ q, T0 q ≤ st.rcT T0 q := fun q => rcAdd_le_left _ _ q
    have hfrWf1 : LkNormFramesWfTz H0 T0 (st.H.incAtN st.cur 1) lu0 st.frames 0 0 :=
      lkNormFramesWfTz_mono_stepLe hsSt hleInc.to_on hT0Le
        (fun q => by rw [← haW]; exact Nat.le_trans (rcAdd_le_left _ _ q) (rcAdd_le_right _ _ q))
        (fun q => by
          rw [← hfW]
          exact Nat.le_trans (rcAdd_le_left _ _ q)
            (Nat.le_trans (rcAdd_le_right _ _ q) (rcAdd_le_right _ _ q)))
        hfrWf
    exact hJ3 _ m1 <| jump_apply <| (hStep
      { st with hasRes := 1#32, res := st.cur, H := st.H.incAtN st.cur 1, resOrig := st.curLvl } m1
      (by simp [LkNormTzSt.work, lkNormStateWork, hoom, hhr]; omega)
      ⟨⟨LkHeapLeOn.trans hle1 (LkHeapLeOn.anti (fun _ _ => trivial) hleInc.to_on),
          by dsimp only [LkNormTzSt.rcT]; rw [hoom]; exact hsInc,
          hfresh, hflen, hftopLe, hfPos, hfCap, hfRawGe, hfRawLt, hfTot, halen, hatopLe, haPos,
          haCap, haRawGe, haRawLt, haTot, hplen, hptopLe, hpPos, hpCap, hpRawGe, hpRawLt, hpTot⟩,
        fun _ => ⟨⟨hfW, haW, hpW, hfrWf1, Or.inr rfl, fun h => absurd h (by dsimp; decide),
          fun _ => ⟨by
            rw [lkLevelNormalizeLex_of_cheap hch]
            exact liveLevelIn_mono hleInc hcurReal,
            hchain⟩⟩,
          ⟨hNb.1, fun h => absurd h (by dsimp; decide), fun _ => hNb.2.1 hhr⟩⟩⟩ (sep_uh5 hm1)).2
  | false =>
    wp_jnz; refine jnz_ne_f rfl <| wpCall hGOff <|
      lkTwoZoneExt_level_get_offset (sep_h5 hm) hcurReal <|
      wpCall hGLOff ⟨rt, st.H, st.curLvl, hLH, hcurReal, fun bp hbp hclBp =>
      wpCall hTag <| lkTwoZoneExt_level_tag hcs (sep_h5 hm) hbp ?_⟩
    have hbpProt : LkProtected H0 st.H T0 bp :=
      hclBp (LkProtected H0 st.H T0) (fun a b ha he => ha.elim
        (fun h0 => Or.inl ((lkTempStateLe_rev_H0 hsSt).2 a b h0 he))
        (fun hR => Or.inr (TwoZoneReach.step hR he))) hcurProt
    let kBv := BitVec.ofNat 64 st.curLvl.getOffset
    have hkNat : kBv.toNat = st.curLvl.getOffset := by
      dsimp only [kBv]; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have hbaseCases : (∃ l1 l2, st.curLvl.getLevelOffset = .max l1 l2) ∨
        (∃ l1 l2, st.curLvl.getLevelOffset = .imax l1 l2) := by
      cases hb : st.curLvl.getLevelOffset with
      | max a b => exact Or.inl ⟨a, b, rfl⟩
      | imax a b => exact Or.inr ⟨a, b, rfl⟩
      | succ v => exact absurd hb (lkLevel_getLevelOffset_ne_succ st.curLvl v)
      | zero | param _ | mvar _ =>
        have := (lkLevelIsAlreadyNormCheap_iff_base st.curLvl).mpr (by simp [hb])
        rw [hch] at this; cases this
    have hbaseSize := lkLevel_size_eq_offset_add_base st.curLvl
    have hbaseWork := lkNormWork_eq_offset_add_base st.curLvl
    refine wp_join_state (ts := [i32, i32]) (α := BitVec 32 × Bool)
      (fun x => (x.1, if x.2 then 1#32 else 0#32, ()))
      (fun x m1 => x.1 = 0#32 ∧ st.Mem rt ext F m1 ∧
        ((∃ l1 l2, st.curLvl.getLevelOffset = .max l1 l2 ∧ x.2 = false) ∨
         (∃ l1 l2, st.curLvl.getLevelOffset = .imax l1 l2 ∧ x.2 = l2.isNeverZero))) ?_ ?_
    · rintro _ ⟨oom1, isNz⟩ m1 ⟨hoom1, hm1, hcase⟩
      dsimp only at hoom1 hm1 hcase; subst hoom1; rw [Blocks.get_here]
      refine wp_fwd_join fun J5 hJ5 => wp_fwd_join fun J6 hJ6 => ?_
      have hDoMax : ∀ (l1 l2 : LkLevel),
          (st.curLvl.getLevelOffset = .max l1 l2 ∧ isNz = false) ∨
          (st.curLvl.getLevelOffset = .imax l1 l2 ∧ isNz = true ∧ l2.isNeverZero = true) →
          J6 () m1 := fun l1 l2 hkind => hJ6 () m1 <|
        lkNormDescentMax_le_wp (pool := pool) hRealloc hTag hGet hRawOrig hSemOrig hNb hoom hhr hbp
          hbpProt hkind hm1
          (fun _ _ _ _ _ _ _ _ m' h => hJ5 _ m' <| jump_apply <| hJ3 _ m' <| jump_apply h) hStep
      rcases hcase with ⟨l1, l2, hb, rfl⟩ | ⟨l1, l2, hb, rfl⟩
      · rw [hb] at hbp ⊢; dsimp only [lkLevelTag]; wp_jnz
        exact jnz_p rfl (hDoMax l1 l2 (Or.inl ⟨hb, rfl⟩))
      · rw [hb] at hbp ⊢; dsimp only [lkLevelTag]
        cases hnz : l2.isNeverZero with
        | true =>
          wp_jnz; refine jnz_np (by decide) ?_; wp_jnz
          exact jnz_ne_t (by decide) (hDoMax l1 l2 (Or.inr ⟨hb, hnz, hnz⟩))
        | false =>
          dsimp only [LkNormTzSt.Mem] at hm1; wp_jnz; refine jnz_np (by decide) ?_; wp_jnz
          refine jnz_ne_f rfl <| wp_fwd_join fun J7 hJ7 => lkTwoZoneExt_growFramesEq_wp
            (onOk := fun nc np => Expr.jump J7 (Arg.var nc, Arg.var np, Arg.var 0#32, ()))
            hRealloc hfresh hflen hfPos hfCap hftopLe hfRawGe hfRawLt hfTot
            (by fperm hm1 : (LkTwoZoneExtInv rt st.H LkPersistMap.empty
                (allocMap3 ext st.fPtr st.fRawCap st.aPtr st.aRawCap st.pPtr st.pRawCap) ⋆
              bytes st.fPtr (bytes64 st.fWords ++ st.fTail) ⋆
              (bytes st.aPtr (bytes64 st.aWords ++ st.aTail) ⋆
                bytes st.pPtr (bytes64 st.pWords ++ st.pTail) ⋆ F)) m1)
            (fun m' hm' => (hOom0 { st with oom := 1#32 } m' rfl
              ⟨hle1, by dsimp only [LkNormTzSt.rcT]; rw [hrcEqOom]; exact hsSt,
                hfresh, hflen, hftopLe, hfPos, hfCap, hfRawGe, hfRawLt, hfTot, halen, hatopLe,
                haPos, haCap, haRawGe, haRawLt, haTot, hplen, hptopLe, hpPos, hpCap, hpRawGe,
                hpRawLt, hpTot⟩ (by dsimp only [LkNormTzSt.Mem]; fperm hm')).1)
            fun fcap' fPtr' fRawCap' fTail' m2 hfr1 hft1 hfP1 hfC1 hfRG1 hfRL1 hfT1 h32 hm2 => ?_
          refine hJ7 _ m2 ?_; wp_op; wp_op; wp_op; wp_st
          obtain ⟨ha0, ha1, ha2, ha3⟩ := lkQuadAddr fPtr' st.ftop (by omega)
          obtain ⟨_, _, _, _, hsp⟩ := lkQuadPushPrep h32 (by omega) (sep_2of3 hm2)
          obtain ⟨h0, hm2a⟩ := lkQuadStore0
            (a := fPtr' + (st.ftop <<< (2 : Nat)) * (8 : BitVec 64)) 1#64 hsp
            (by rw [ha0, hflen]; congr 1; congr 1; omega)
          refine ⟨h0, ?_⟩; wp_op; wp_op; wp_op; wp_st
          obtain ⟨h1, hm2b⟩ := lkQuadStore1
            (a := fPtr' + ((st.ftop <<< (2 : Nat)) + (1 : BitVec 64)) * (8 : BitVec 64)) kBv hm2a
            (by rw [ha1, hflen]; congr 1; congr 1; omega)
          refine ⟨h1, ?_⟩; wp_op; wp_op; wp_op
          refine wpCall hGet <| lkTwoZoneExt_level_imax_rhsLe hsSt
            (by dsimp only [vals, Arg.val, kBv] at hm2b ⊢
                simp only [BitVec.reduceToNat, Nat.reduceMod]; fperm hm2b :
              (LkTwoZoneExtInv rt st.H LkPersistMap.empty
                (allocMap3 ext fPtr' fRawCap' st.aPtr st.aRawCap st.pPtr st.pRawCap) ⋆
              (cell64 (fPtr' + BitVec.ofNat 64 (8 * st.fWords.length)) 1#64 ⋆
                cell64 (fPtr' + BitVec.ofNat 64 (8 * st.fWords.length + 8)) kBv ⋆
                cell64 (fPtr' + BitVec.ofNat 64 (8 * st.fWords.length + 16)) _ ⋆
                cell64 (fPtr' + BitVec.ofNat 64 (8 * st.fWords.length + 24)) _ ⋆
                bytes fPtr' (bytes64 st.fWords) ⋆
                bytes (fPtr' + BitVec.ofNat 64 (8 * (st.fWords.length + 4))) (fTail'.drop 32) ⋆
                bytes st.aPtr (bytes64 st.aWords ++ st.aTail) ⋆
                bytes st.pPtr (bytes64 st.pWords ++ st.pTail) ⋆ F)) _) hbp hbpProt
            fun rp hrp hrpP => ?_
          wp_st; obtain ⟨h2, hm2c⟩ := lkQuadStore2
            (a := fPtr' + ((st.ftop <<< (2 : Nat)) + (2 : BitVec 64)) * (8 : BitVec 64)) rp hm2b
            (by rw [ha2, hflen]; congr 1; congr 1; omega)
          refine ⟨h2, ?_⟩; wp_op; wp_op; wp_op; wp_st
          obtain ⟨h3, hm2d⟩ := lkQuadStore3
            (a := fPtr' + ((st.ftop <<< (2 : Nat)) + (3 : BitVec 64)) * (8 : BitVec 64)) 0#64 hm2c
            (by rw [ha3, hflen]; congr 1; congr 1; omega)
          have hm3 := lkQuadPushFinish (by omega) (by simp [List.length_drop]; omega) hm2d
          refine ⟨h3, ?_⟩; wp_op; refine wpCall hGet <| lkTwoZoneExt_level_imax_lhsLe hsSt
            (by dsimp only [vals, Arg.val, kBv] at hm3 ⊢
                simp only [BitVec.reduceToNat, Nat.reduceMod]; fperm hm3 :
              (LkTwoZoneExtInv rt st.H LkPersistMap.empty
                (allocMap3 ext fPtr' fRawCap' st.aPtr st.aRawCap st.pPtr st.pRawCap) ⋆
              (bytes fPtr' (bytes64 (st.fWords ++ [1#64, kBv, rp, 0#64]) ++ fTail'.drop 32) ⋆
                bytes st.aPtr (bytes64 st.aWords ++ st.aTail) ⋆
                bytes st.pPtr (bytes64 st.pWords ++ st.pTail) ⋆ F)) _) hbp hbpProt
            fun lp hlp hlpP => ?_
          have hftn := bv64_add1 (a := st.ftop) (by omega)
          rw [hb] at hbaseSize hbaseWork; simp only [lkLevelSize, lkNormWork] at hbaseSize hbaseWork
          let fIm := LkNormFrame.imaxLhs kBv st.curLvl l2 rp
          have hqrcPush : lkNormQuadsRc (st.fWords ++ [1#64, kBv, rp, 0#64]) =
              lkNormQuadsRc st.fWords := by
            rw [lkNormQuadsRc_append4 hflen, ite_eq_right (by decide)]
          exact hJ5 _ _ <| jump_apply <| hJ3 _ _ <| jump_apply <| (hStep
            { st with
              fcap := fcap', fPtr := fPtr', ftop := st.ftop + (1 : BitVec 64), cur := lp,
              oom := 0#32, fRawCap := fRawCap', fWords := st.fWords ++ [1#64, kBv, rp, 0#64],
              fTail := fTail'.drop 32, curLvl := l1, frames := st.frames ++ [fIm] } _
            (by simp [LkNormTzSt.work, lkNormStateWork, hoom, hhr, lkNormFramesWork_append,
                  lkNormFramesWork, lkNormFrameWork, fIm]; omega)
            ⟨⟨hle1, by dsimp only [LkNormTzSt.rcT]
                       simpa [LkNormTzSt.rcT, lkNormStateRc, hoom, hhr, hqrcPush] using hsSt,
                hfr1, by rw [List.length_append, hflen, hftn]; simp; omega, by dsimp; omega,
                hfP1, hfC1, hfRG1, hfRL1, by simp [List.length_drop]; omega, halen, hatopLe, haPos,
                haCap, haRawGe, haRawLt, haTot, hplen, hptopLe, hpPos, hpCap, hpRawGe, hpRawLt,
                hpTot⟩,
              fun _ => ⟨⟨by simp [lkNormQuadWords_append, lkNormQuadWords, LkNormFrame.words, hfW,
                  fIm],
                by simp [lkNormAllArgs_append, lkNormAllArgs, LkNormFrame.argSlice, haW, fIm],
                by simp [lkNormAllPend_append, lkNormAllPend, LkNormFrame.pendSlice, hpW, fIm],
                by rw [lkNormFramesWfTz_append]
                   exact ⟨hfrWf, ⟨⟨by omega, hcurSz, hrp, hrpP, by omega⟩, trivial⟩⟩,
                Or.inl hhr, fun _ => ⟨hlp, hlpP, by
                  rw [List.reverse_append]
                  refine ⟨?_, by dsimp only [LkNormFrame.orig, fIm]; omega, hchain⟩
                  dsimp only [lkNormFrameApply, LkNormFrame.orig, fIm]
                  rw [hkNat, ← lkLevelNormalizeLex_of_base_imax_not_nz hb hnz]⟩,
                fun h => absurd (hhr.symm.trans h) (by decide)⟩,
                have h12Nb : LkLevelNatsBound l1 ∧ LkLevelNatsBound l2 := by
                  have hbn := lkLevelNatsBound_getLevelOffset (hNb.2.1 hhr)
                  rw [hb] at hbn; exact hbn
                ⟨fun f hf => by
                  rcases List.mem_append.mp hf with hf | hf
                  · exact hNb.1 f hf
                  · rw [List.mem_singleton.mp hf]; exact ⟨hNb.2.1 hhr, h12Nb.2⟩,
                 fun _ => h12Nb.1, fun h => absurd (hhr.symm.trans h) (by decide)⟩⟩⟩
            (by dsimp only [LkNormTzSt.Mem, vals, Arg.val, kBv] at hm3 ⊢
                simp only [BitVec.reduceToNat, Nat.reduceMod]; fperm hm3)).2
    · intro J4 hJ4
      rcases hbaseCases with ⟨l1, l2, hb⟩ | ⟨l1, l2, hb⟩
      · rw [hb] at hbp ⊢; dsimp only [lkLevelTag]; wp_jnz
        exact jnz_np (by decide) (by
          rw [wp_jump, hoom]; exact hJ4 (0#32, false) m ⟨rfl, hm, Or.inl ⟨l1, l2, hb, rfl⟩⟩)
      · rw [hb] at hbp ⊢; dsimp only [lkLevelTag]; wp_jnz
        refine jnz_p rfl <| wpCall hGet <|
          lkTwoZoneExt_level_imax_rhsLe hsSt (sep_h5 hm) hbp hbpProt
          fun r2 hr2 _ => wpCall hNZ <| lkTwoZoneExt_level_is_never_zero (sep_h5 hm) hr2
            fun nz m1 hm1 hnz => ?_
        rcases hnz with rfl | rfl
        · wp_jnz; exact jnz_np (by cases l2.isNeverZero <;> decide) (by
            rw [wp_jump, hoom]
            exact hJ4 (0#32, l2.isNeverZero) m1 ⟨rfl, sep_uh5 hm1, Or.inr ⟨l1, l2, hb, rfl⟩⟩)
        · wp_jnz; exact jnz_p rfl (hOom0 { st with oom := 1#32 } m1 rfl
            ⟨hle1, by dsimp only [LkNormTzSt.rcT]; rw [hrcEqOom]; exact hsSt,
              hfresh, hflen, hftopLe, hfPos, hfCap, hfRawGe, hfRawLt, hfTot, halen, hatopLe, haPos,
              haCap, haRawGe, haRawLt, haTot, hplen, hptopLe, hpPos, hpCap, hpRawGe, hpRawLt,
              hpTot⟩ (sep_uh5 hm1)).1

private theorem lkNormAscentMax_le_wp {k abase pbase : BitVec 64}
    {orig : LkLevel} {fsInit : List LkNormFrame} {argSlice pendSlice : List (LkLevel × BitVec 64)}
    {m : Mem 64} {J5 : J11}
    (hMalloc : Γ.Has "c0_mheap_malloc" c0MheapMallocSpec)
    (hRealloc : Γ.Has "c0_mheap_realloc" c0MheapReallocSpec)
    (hFree : Γ.Has "c0_mheap_free" c0MheapFreeSpec) (hInc : Γ.Has "lk_inc" lkIncSpec)
    (hDec : Γ.Has "lk_dec" lkDecExtCoreSpec) (hTag : Γ.Has "lk_obj_tag" lkObjTagSpec)
    (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec)
    (hFinish : Γ.Has "lk_level_finish_max" lkLevelFinishMaxLeSpec)
    (hs1 : LkTempStateLe H0 R0 H1 T0) (hExtFr : LkExtFramed ext F)
    (hRaw : lkNormTzStRawInvLe H0 H1 R0 T0 ext st) (hSem : st.SemInv H0 T0 lu0)
    (hNb : lkNormTzStNb st)
    (hoom : st.oom = 0#32) (hhr : st.hasRes = 1#32)
    (hfsEq : st.frames = fsInit ++ [.maxFrame k abase pbase orig argSlice pendSlice])
    (hm : st.Mem rt ext F m)
    (hJ5 : ∀ ftop' acap' aPtr' atop' pcap' pPtr' ptop' cur' hasRes' res' oom' m',
      Jcont (st.fcap, st.fPtr, ftop', acap', aPtr', atop', pcap', pPtr', ptop', cur',
        hasRes', res', oom', ()) m' →
      J5 (ftop', acap', aPtr', atop', pcap', pPtr', ptop', cur', hasRes', res', oom', ()) m')
    (hStep : ∀ (st' : LkNormTzSt) m', st'.work < st.work → lkNormTzStInvLe H0 H1 R0 T0 ext lu0 st' →
      st'.Mem rt ext F m' → Jloop st'.args m' ∧ Jcont st'.args m') :
    wp Γ Q X (normAscentMaxExpr rt pool Jloop J5 st.args k abase pbase) m := by
  conv => arg 4; whnf
  have hExtFr3 := lkNormTzSt_extFramedLe hRaw hExtFr
  have hinitNb : ∀ f ∈ fsInit, lkNormFrameNb f := fun f hf =>
    hNb.1 f (by rw [hfsEq]; exact List.mem_append_left _ hf)
  have hmaxNb : LkLevelNatsBound orig ∧ (∀ e ∈ argSlice, LkLevelNatsBound e.1) ∧
      (∀ e ∈ pendSlice, LkLevelNatsBound e.1) :=
    hNb.1 (.maxFrame k abase pbase orig argSlice pendSlice)
      (by rw [hfsEq]; exact List.mem_append_right _ (List.mem_singleton_self _))
  have hresNb : LkLevelNatsBound st.resOrig := hNb.2.2 hhr
  dsimp only [LkNormTzSt.args]; rcases hRaw with ⟨hle1, hsSt, hfresh, hflen, hftopLe, hfPos, hfCap,
    hfRawGe, hfRawLt, hfTot, halen, hatopLe, haPos, haCap, haRawGe, haRawLt, haTot, hplen, hptopLe,
    hpPos, hpCap, hpRawGe, hpRawLt, hpTot⟩
  rcases hSem with ⟨hfW, haW, hpW, hfrWf, _, _, hres1⟩; obtain ⟨hresReal, hchain⟩ := hres1 hhr
  have hOom0 : ∀ (st' : LkNormTzSt) m', st'.oom = 1#32 → lkNormTzStRawInvLe H0 H1 R0 T0 ext st' →
      st'.Mem rt ext F m' → Jloop st'.args m' ∧ Jcont st'.args m' := fun st' m' ho hr hm' =>
    hStep st' m' (by simp [LkNormTzSt.work, lkNormStateWork, hoom, ho]; omega)
      ⟨hr, fun h => absurd (ho.symm.trans h) (by decide)⟩ hm'
  have hftPos : 0 < st.ftop.toNat := by
    rw [hfsEq, lkNormQuadWords_append] at hfW; rw [hfW] at hflen
    simp [lkNormQuadWords, lkNormQuadWords_length] at hflen; omega
  have hfm1 := bv64_sub1 hftPos
  have hfsInitLen : (lkNormQuadWords fsInit).length = 4 * (st.ftop - (1 : BitVec 64)).toNat := by
    rw [hfsEq, lkNormQuadWords_append] at hfW; rw [hfW] at hflen
    simp only [List.length_append, lkNormQuadWords, List.length_cons, List.length_nil] at hflen
    rw [lkNormQuadWords_length] at hflen ⊢; omega
  have hqrcInit : lkNormQuadsRc (lkNormQuadWords fsInit) = lkNormQuadsRc st.fWords := by
    rw [hfW, hfsEq, lkNormQuadWords_append]
    simp only [lkNormQuadWords, LkNormFrame.words]
    rw [lkNormQuadsRc_append4 (lkNormQuadWords_length fsInit), ite_eq_right (by decide)]
  let fTailPop := bytes64 [0#64, k, abase, pbase] ++ st.fTail
  have hfTailPopLen : 8 * (lkNormQuadWords fsInit).length + fTailPop.length = st.fRawCap := by
    rw [hfW, hfsEq, lkNormQuadWords_append] at hfTot
    simp only [fTailPop, List.length_append, bytes64_length, lkNormQuadWords, LkNormFrame.words,
      List.length_cons, List.length_nil] at hfTot ⊢; omega
  have hfeq : bytes64 st.fWords ++ st.fTail = bytes64 (lkNormQuadWords fsInit) ++ fTailPop := by
    rw [hfW, hfsEq, lkNormQuadWords_append]
    simp [fTailPop, lkNormQuadWords, LkNormFrame.words, bytes64_append, List.append_assoc]
  have hwfSplit := (lkNormFramesWfTz_append (H0 := H0) (T0 := T0) (H := st.H) (lu0 := lu0)).mp
    (hfsEq ▸ hfrWf)
  rw [hfsEq, List.reverse_append] at hchain; obtain ⟨happly, _, hchainInit⟩ := hchain
  obtain ⟨⟨habEq, hpbEq, hkLt, horigSz, hargsOk, hpendOk⟩, _⟩ := hwfSplit.2
  let aBelow := (lkNormAllArgs fsInit).map Prod.snd
  let pBelow := (lkNormAllPend fsInit).map Prod.snd
  have haSplit : st.aWords = aBelow ++ argSlice.map Prod.snd := by
    rw [haW, hfsEq, lkNormAllArgs_append]; simp [aBelow, lkNormAllArgs, LkNormFrame.argSlice]
  have hpSplit : st.pWords = pBelow ++ pendSlice.map Prod.snd := by
    rw [hpW, hfsEq, lkNormAllPend_append]; simp [pBelow, lkNormAllPend, LkNormFrame.pendSlice]
  have haBelowLen : aBelow.length = abase.toNat := by simp [aBelow, habEq]
  have hpBelowLen : pBelow.length = pbase.toNat := by simp [pBelow, hpbEq]
  have hatopEq : aBelow.length + argSlice.length = st.atop.toNat := by
    rw [haSplit] at halen; simpa using halen
  have hptopEq : pBelow.length + pendSlice.length = st.ptop.toNat := by
    rw [hpSplit] at hplen; simpa using hplen
  let Tbase : BitVec 64 → Nat := rcAdd T0 (rcAdd (rcList aBelow) (lkNormQuadsRc st.fWords))
  have hT0LeBase : ∀ q, T0 q ≤ Tbase q := fun q => rcAdd_le_left _ _ q
  have hsCurFstk : LkTempStateLe H0 R0 st.H
      (rcAdd Tbase (rcAdd (rcList (argSlice.map Prod.snd)) (rcList [st.res]))) := by
    have hEq : st.rcT T0 =
        rcAdd Tbase (rcAdd (rcList (argSlice.map Prod.snd)) (rcList [st.res])) := by
      simp only [LkNormTzSt.rcT, lkNormStateRc, hoom, hhr, and_self, ↓reduceIte, haSplit,
        rcList_append, Tbase]
      funext q; simp only [rcAdd]; omega
    rwa [← hEq]
  have hsCurDec : LkTempStateLe H0 R0 st.H
      (rcAdd1 (rcAdd T0 (rcAdd (rcList st.aWords) (lkNormQuadsRc st.fWords))) st.res) := by
    have hEq : st.rcT T0 =
        rcAdd1 (rcAdd T0 (rcAdd (rcList st.aWords) (lkNormQuadsRc st.fWords))) st.res := by
      simp [LkNormTzSt.rcT, lkNormStateRc, hoom, hhr, rcList_cons, rcList_nil,
        rcAdd_rcAdd1_right, rcAdd_zero_right]
    rwa [← hEq]
  wp_op; refine wpCall hMalloc <| lkTwoZoneExt_malloc (sep_h5 hm) fun fsPtr0 m1 hresM => ?_
  rcases hresM with ⟨rfl, _, hm1⟩ | ⟨fsRawCap0, hfs0, _, hfsSz, hfs16, _, hfsLt, hfsNone0, _, hm1⟩
  · wp_jnz; refine jnz_p rfl <| wpCall hDec <| lkTempStateLe_dec hsCurDec hExtFr3 hm1
      fun _ H2 m2 hs2 hleS2 hm2 => ?_
    exact (hOom0 { st with oom := 1#32, H := H2 } m2 rfl
      ⟨lkHeapLeOn_protectedLe_trans_sub hs1 (rcAdd_le_left _ _) hle1 hleS2,
        by dsimp only [LkNormTzSt.rcT, lkNormStateRc]; simpa [rcAdd_zero_right] using hs2,
        hfresh, hflen, hftopLe, hfPos, hfCap, hfRawGe, hfRawLt, hfTot, halen, hatopLe, haPos,
        haCap, haRawGe, haRawLt, haTot, hplen, hptopLe, hpPos, hpCap, hpRawGe, hpRawLt, hpTot⟩
      (sep_uh5 hm2)).1
  · dsimp only [vals, Arg.val] at hfsSz hfsNone0 hm1
    have hfsGe64 : 64 ≤ fsRawCap0 := by
      simpa [show ((8 : BitVec 64) <<< (3 : Nat)).toNat = 64 by decide] using hfsSz
    have hfBsPos : 0 < (bytes64 st.fWords ++ st.fTail).length := by
      rw [List.length_append, bytes64_length]; omega
    have hpBsPos : 0 < (bytes64 st.pWords ++ st.pTail).length := by
      rw [List.length_append, bytes64_length]; omega
    have hExtFr4Base : ∀ aP aC fsP fsC bsA bsFs, 0 < bsA.length → 0 < bsFs.length →
        LkExtFramed (AllocMap.insert (allocMap3 ext st.fPtr st.fRawCap aP aC st.pPtr st.pRawCap)
          fsP fsC)
          (bytes aP bsA ⋆ bytes fsP bsFs ⋆ (bytes st.fPtr (bytes64 st.fWords ++ st.fTail) ⋆
            bytes st.pPtr (bytes64 st.pWords ++ st.pTail) ⋆ F)) :=
              fun aP aC fsP fsC bsA bsFs ha hfs =>
      lkExtFramed_perm (fun _ h => by fperm h)
        (lkExtFramed_insert_bytes (p := fsP) (cap := fsC) hfs
          (lkExtFramed_allocMap3 hfBsPos ha hpBsPos hExtFr))
    obtain ⟨bsFs, hbsFsLen, hm1r⟩ := region_sep_unpack (by fperm hm1 :
      (region fsPtr0 fsRawCap0 ⋆ (LkTwoZoneExtInv rt st.H LkPersistMap.empty
        (AllocMap.insert (allocMap3 ext st.fPtr st.fRawCap st.aPtr st.aRawCap st.pPtr st.pRawCap)
          fsPtr0 fsRawCap0) ⋆
        bytes st.fPtr (bytes64 st.fWords ++ st.fTail) ⋆
        bytes st.aPtr (bytes64 st.aWords ++ st.aTail) ⋆
        bytes st.pPtr (bytes64 st.pWords ++ st.pTail) ⋆ F)) m1)
    wp_jnz; refine jnz_np hfs0 ?_; wp_op; wp_op; wp_st
    refine lkU64Push1 (stk := fsPtr0) (ws := []) (tail := bsFs) (top := 0#64) (w := st.res) rfl
      (by omega) (by simp; omega) (by simpa [bytes64] using hm1r) fun m2 hm2 => ?_
    have hm2' : (LkTwoZoneExtInv rt st.H LkPersistMap.empty
          (AllocMap.insert (allocMap3 ext st.fPtr st.fRawCap st.aPtr st.aRawCap st.pPtr st.pRawCap)
            fsPtr0 fsRawCap0) ⋆
        bytes st.aPtr (bytes64 (aBelow ++ argSlice.map Prod.snd) ++ st.aTail) ⋆
        bytes fsPtr0 (bytes64 [st.res] ++ bsFs.drop 8) ⋆
        (bytes st.fPtr (bytes64 st.fWords ++ st.fTail) ⋆
          bytes st.pPtr (bytes64 st.pWords ++ st.pTail) ⋆ F)) m2 := by
      rw [haSplit] at hm2; fperm hm2
    refine wp_fwd_join fun J6 hJ6 => ?_; rw [hoom]
    refine lkNormFstkLoop_le_wp hRealloc hInc hDec hTag hGet hs1 hle1 hT0LeBase hsCurFstk
      hExtFr4Base hfresh hfs0 hfsNone0 hatopEq hatopLe haPos haCap haRawGe haRawLt
      (by rw [haSplit] at haTot; simp [List.length_append, List.length_map] at haTot
          simpa [aBelow] using haTot) hfsGe64 (by omega)
      (by simp [List.length_drop, hbsFsLen]; omega)
      hresReal hargsOk hm2'
      fun acap1 aPtr1 atop1 oom1 fcap1 fsPtr1 fslen1 H2 aRawCap1 fsRawCap1 aWords1 aTail1
        fsWords1 fsTail1 topArgs1 m3 hleS2 hle12 hs2 hfr1 hfs1 hfsNone1 haWLen1 hatopLe1 haP1 haC1
        haRG1 haRL1 haT1 hfsWLen1 hfsLe1 hfsP1 hfsC1 hfsRG1 hfsRL1 hfsT1 haWEq1 htopReal1
        hfsOk1 hm3 => ?_
    have hExtFr4_1 := hExtFr4Base aPtr1 aRawCap1 fsPtr1 fsRawCap1
      (bytes64 aWords1 ++ aTail1) (bytes64 fsWords1 ++ fsTail1)
      (by rw [List.length_append, bytes64_length]; omega)
      (by rw [List.length_append, bytes64_length]; omega)
    let Tmid : BitVec 64 → Nat := rcAdd Tbase (rcList (topArgs1.map Prod.snd))
    have hTbaseLeMid : ∀ q, Tbase q ≤ Tmid q := fun q => rcAdd_le_left _ _ q
    have hSubS2 : ∀ p, LkProtected H0 st.H Tbase p → LkProtected H0 H2 Tbase p := fun p hp =>
      hp.elim Or.inl fun hR => Or.inr (heapReach_of_heapLeOn
        (liveFootprint_reach hsCurFstk.2.2.1 fun q hq => hsCurFstk.2.2.2.1 q
          (Nat.lt_of_lt_of_le hq (rcAdd_le_left _ _ q)))
        (LkHeapLeOn.anti (fun _ h => Or.inr h) hleS2) (fun _ hr => TwoZoneReach.root hr) p hR)
    refine hJ6 _ m3 <| wp_while_record (ts := [i64]) (α := BitVec 64 × LkHeapMap)
      (fun x => (x.1, ())) (fun x => x.1.toNat)
      (fun x => x.1.toNat ≤ fslen1.toNat ∧
        LkHeapLeOn (LkProtected H0 H2 Tmid) H2 x.2 ∧
        LkHeapLeOn (LkProtected H0 H1 T0) H1 x.2 ∧
        LkTempStateLe H0 R0 x.2 (rcAdd Tmid (rcList (fsWords1.take x.1.toNat))))
      (fun x => LkTwoZoneExtInv rt x.2 LkPersistMap.empty
          (AllocMap.insert (allocMap3 ext st.fPtr st.fRawCap aPtr1 aRawCap1 st.pPtr st.pRawCap)
            fsPtr1 fsRawCap1) ⋆
        bytes aPtr1 (bytes64 aWords1 ++ aTail1) ⋆
        bytes fsPtr1 (bytes64 fsWords1 ++ fsTail1) ⋆
        (bytes st.fPtr (bytes64 st.fWords ++ st.fTail) ⋆
          bytes st.pPtr (bytes64 st.pWords ++ st.pTail) ⋆ F)) emp
      (fun _ hL7 => hL7 (fslen1, H2) m3
        ⟨Nat.le_refl _, LkHeapLeOn.refl _ H2, hle12,
          by rw [← hfsWLen1, List.take_length]; dsimp only [Tmid]
             simpa only [rcAdd_assoc] using hs2⟩
        (by rw [sep_emp]; exact hm3))
      fun _ ⟨fsi, H3⟩ m4 ⟨hfsiLe, hle23, hle13, hs3⟩ hm4 ih7 => ?_
    rw [sep_emp] at hm4; dsimp only at hfsiLe hle23 hle13 hs3 hm4; dsimp only [Blocks.get] at ⊢
    by_cases hfsPos : 0 < fsi.toNat
    · have hfm1' := bv64_sub1 hfsPos
      have hstepRc : rcAdd Tmid (rcList (fsWords1.take fsi.toNat)) =
          rcAdd1 (rcAdd Tmid (rcList (fsWords1.take (fsi - (1 : BitVec 64)).toNat)))
            (fsWords1[(fsi - (1 : BitVec 64)).toNat]'(by omega)) := by
        rw [show fsi.toNat = (fsi - (1 : BitVec 64)).toNat + 1 by omega,
          rcList_take_step (by omega), rcAdd_rcAdd1_right]
      rw [hstepRc] at hs3
      rw [Blocks.get_here]; wp_jnz
      refine jnz_t (bv64_ult_t (by change 0 < fsi.toNat; exact hfsPos)) ?_
      wp_op; wp_ld
      refine lkU64LoadAt
        (idx := fsi - (1 : BitVec 64)) (ws := fsWords1) (tail := fsTail1) (by omega) (by omega)
        (sep_3of4 hm4) <| wpCall hDec <| lkTempStateLe_dec hs3 hExtFr4_1 (sep_h4 hm4)
          fun _ H4 m5 hs4 hle34 hm5 => ?_
      rw [wp_jump]
      have hsub23 : ∀ p, LkProtected H0 H2 Tmid p → LkProtected H0 H3 Tmid p := fun p hp =>
        hp.elim Or.inl fun hR => Or.inr (heapReach_of_heapLeOn
          (liveFootprint_reach hs2.2.2.1 fun q hq => hs2.2.2.2.1 q (by
            have hle : Tmid q ≤ rcAdd Tbase (rcAdd (rcList (topArgs1.map Prod.snd))
              (rcList fsWords1)) q := by
              dsimp only [Tmid, rcAdd]; omega
            exact Nat.lt_of_lt_of_le hq hle))
          (LkHeapLeOn.anti (fun _ h => Or.inr h) hle23) (fun _ hr => TwoZoneReach.root hr) p hR)
      exact ih7 (fsi - (1 : BitVec 64), H4) m5 (by dsimp only; omega)
        ⟨by dsimp only; omega,
          LkHeapLeOn.trans hle23 (LkHeapLeOn.anti
            (fun p hp => lkProtected_mono_T (rcAdd_le_left _ _) (hsub23 p hp)) hle34),
          lkHeapLeOn_protectedLe_trans_sub hs1
            (fun q => Nat.le_trans (hT0LeBase q) (Nat.le_trans (hTbaseLeMid q)
              (rcAdd_le_left _ _ q)))
            hle13 hle34,
          hs4⟩ (by rw [sep_emp]; exact sep_uh4 hm5)
    · clear ih7
      have hfsi0 : fsi.toNat = 0 := by omega
      rw [hfsi0, List.take_zero, rcList_nil, rcAdd_zero_right] at hs3
      rw [Blocks.get_here]; wp_jnz
      refine jnz_f (bv64_ult_f (by change ¬ 0 < fsi.toNat; exact hfsPos)) <|
        wpCall hFree <| lkTwoZoneExt_free_bytes hfs1 (by omega) hfsNone1
          (by rw [List.length_append, bytes64_length]; omega)
          (by fperm hm4 : (LkTwoZoneExtInv rt H3 LkPersistMap.empty
            (AllocMap.insert (allocMap3 ext st.fPtr st.fRawCap aPtr1 aRawCap1 st.pPtr st.pRawCap)
              fsPtr1 fsRawCap1) ⋆
            bytes fsPtr1 (bytes64 fsWords1 ++ fsTail1) ⋆ (bytes aPtr1 (bytes64 aWords1 ++ aTail1) ⋆
              bytes st.fPtr (bytes64 st.fWords ++ st.fTail) ⋆
              bytes st.pPtr (bytes64 st.pWords ++ st.pTail) ⋆ F)) m4) fun m5 hm5 => ?_
      have hleS3 : LkHeapLeOn (LkProtected H0 st.H Tbase) st.H H3 :=
        LkHeapLeOn.trans hleS2
          (LkHeapLeOn.anti (fun p hp => lkProtected_mono_T hTbaseLeMid (hSubS2 p hp)) hle23)
      have hrc3Eq : Tmid = rcAdd T0 (rcAdd (rcList aWords1) (lkNormQuadsRc st.fWords)) := by
        simp only [Tmid, Tbase, haWEq1, rcList_append]; funext q; simp only [rcAdd]; omega
      have htopReal3 : ∀ e ∈ topArgs1, LiveLevelIn H3 e.2 e.1 := fun e he =>
        liveLevelIn_mono_on hle23 (fun a b ha he' => ha.elim
          (fun h0 => Or.inl ((lkTempStateLe_rev_H0 hs2).2 a b h0 he'))
          (fun hR => Or.inr (TwoZoneReach.step hR he')))
          (lkProtected_of_T (Nat.lt_of_lt_of_le
            (rcList_pos_of_mem (List.mem_map_of_mem (f := Prod.snd) he))
            (rcAdd_le_right _ _ _))) (htopReal1 e he)
      have hstepS3 := lkProtected_step_sub hsCurFstk
        (fun q => Nat.le_trans (hT0LeBase q) (rcAdd_le_left _ _ q)) hT0LeBase hleS3
      by_cases hoom1 : oom1 = 0#32
      · subst hoom1; obtain ⟨_, _, hatop1Eq, hflat1Eq⟩ := hfsOk1 rfl
        have hm5p : (LkTwoZoneExtInv rt H3 LkPersistMap.empty
              (allocMap3 ext st.fPtr st.fRawCap aPtr1 aRawCap1 st.pPtr st.pRawCap) ⋆
            bytes st.pPtr (bytes64 (pBelow ++ pendSlice.map Prod.snd) ++ st.pTail) ⋆
            (bytes st.fPtr (bytes64 st.fWords ++ st.fTail) ⋆
              bytes aPtr1 (bytes64 aWords1 ++ aTail1) ⋆ F)) m5 := by rw [hpSplit] at hm5; fperm hm5
        have htopArgs1Nb : ∀ e ∈ topArgs1, LkLevelNatsBound e.1 := fun e he => by
          have hmem : e.1 ∈ topArgs1.map Prod.fst := List.mem_map_of_mem he
          rw [hflat1Eq] at hmem
          rcases List.mem_append.mp hmem with h1 | h2
          · obtain ⟨e0, he0, heq⟩ := List.mem_map.mp h1; rw [← heq]; exact hmaxNb.2.1 e0 he0
          · exact lkLevelNatsBound_flattenMax (lkLevelNatsBound_normalizeLex _ hresNb) _ h2
        wp_jnz; refine jnz_ne_f rfl <| wp_fwd_join fun J8 hJ8 =>
          lkNormPendDrainAsc_le_wp hRealloc hTag hGet hs3 hfr1 hpBelowLen hptopEq hptopLe hpPos
          hpCap
            hpRawGe hpRawLt (by rw [hpSplit] at hpTot; simp [List.length_append, List.length_map]
                                  at hpTot; simpa [pBelow] using hpTot)
            (fun e he => ⟨hstepS3.2.2 e.2 e.1 (hpendOk e he).2.1 (hpendOk e he).1,
              hstepS3.2.1 e.2 (hpendOk e he).2.1, (hpendOk e he).2.2⟩)
            hmaxNb.2.2 hm5p
            (fun pcap2 pPtr2 ptop2 pRawCap2 pWords2 pTail2 m6 hfr2 hpw2 hpt2 hpP2 hpC2 hpRG2
                hpRL2 hpT2 hm6 => hJ8 _ m6 <| wp_fwd_join fun J9 hJ9 => by
              wp_jnz; refine jnz_p rfl ?_; wp_jnz; refine jnz_np (by decide) ?_
              rw [wp_jump]; exact hJ9 _ m6 <| jump_apply <|
                hJ5 _ _ _ _ _ _ _ _ _ _ _ m6 (hOom0
                  { st with
                    acap := acap1, aPtr := aPtr1, atop := atop1, pcap := pcap2, pPtr := pPtr2,
                    ptop := ptop2, res := 0#64, oom := 1#32, aRawCap := aRawCap1, aWords := aWords1,
                    aTail := aTail1, pRawCap := pRawCap2, pWords := pWords2, pTail := pTail2,
                    H := H3 } m6 rfl
                  ⟨hle13, by dsimp only [LkNormTzSt.rcT, lkNormStateRc]
                             simpa [hrc3Eq, rcAdd_zero_right] using hs3,
                    hfr2, hflen, hftopLe, hfPos, hfCap, hfRawGe, hfRawLt, hfTot, haWLen1,
                    hatopLe1, haP1, haC1, haRG1, haRL1, haT1, hpw2, hpt2, hpP2, hpC2, hpRG2, hpRL2,
                    hpT2⟩ (by dsimp only [LkNormTzSt.Mem]; fperm hm6)).2)
            (fun hpendNil m6 hm6 => hJ8 _ m6 <| wp_fwd_join fun J9 hJ9 => by
              have hm6a : (LkTwoZoneExtInv rt H3 LkPersistMap.empty
                    (allocMap3 ext st.fPtr st.fRawCap aPtr1 aRawCap1 st.pPtr st.pRawCap) ⋆
                  bytes aPtr1 (bytes64 (aBelow ++ topArgs1.map Prod.snd) ++ aTail1) ⋆
                  (bytes st.fPtr (bytes64 st.fWords ++ st.fTail) ⋆
                    bytes st.pPtr (bytes64 (pBelow ++ pendSlice.map Prod.snd) ++ st.pTail) ⋆
                    F)) m6 := by rw [haWEq1] at hm6; fperm hm6
              have hExtFrReg : LkExtFramed
                  (allocMap3 ext st.fPtr st.fRawCap aPtr1 aRawCap1 st.pPtr st.pRawCap)
                  (region aPtr1 aRawCap1 ⋆ (bytes st.fPtr (bytes64 st.fWords ++ st.fTail) ⋆
                    bytes st.pPtr (bytes64 (pBelow ++ pendSlice.map Prod.snd) ++ st.pTail) ⋆
                      F)) := by
                have hreg3 := lkExtFramed_allocMap3_reg (ext := ext) (fPtr := st.fPtr)
                  (aPtr := aPtr1) (pPtr := st.pPtr) (fCap := st.fRawCap) (aCap := aRawCap1)
                  (pCap := st.pRawCap) (by omega) (by omega) (by omega) hExtFr
                refine lkExtFramed_perm (fun m' hm' => ?_) hreg3
                have hmA : (bytes st.fPtr (bytes64 st.fWords ++ st.fTail) ⋆
                    (bytes st.pPtr (bytes64 (pBelow ++ pendSlice.map Prod.snd) ++ st.pTail) ⋆
                    region aPtr1 aRawCap1 ⋆ F)) m' := by fperm hm'
                have h1 : (region st.fPtr st.fRawCap ⋆
                    (bytes st.pPtr (bytes64 (pBelow ++ pendSlice.map Prod.snd) ++ st.pTail) ⋆
                    region aPtr1 aRawCap1 ⋆ F)) m' := sep_mono (fun _ hb => by
                  rw [show st.fRawCap = (bytes64 st.fWords ++ st.fTail).length by
                    rw [List.length_append, bytes64_length]; omega]
                  exact bytes_to_region hb) hmA
                have hmB : (bytes st.pPtr (bytes64 (pBelow ++ pendSlice.map Prod.snd) ++ st.pTail) ⋆
                    (region st.fPtr st.fRawCap ⋆ region aPtr1 aRawCap1 ⋆ F)) m' := by fperm h1
                have h2 : (region st.pPtr st.pRawCap ⋆
                    (region st.fPtr st.fRawCap ⋆ region aPtr1 aRawCap1 ⋆ F)) m' :=
                  sep_mono (fun _ hb => by
                    rw [show st.pRawCap =
                      (bytes64 (pBelow ++ pendSlice.map Prod.snd) ++ st.pTail).length by
                        rw [← hpSplit, List.length_append, bytes64_length]; omega]
                    exact bytes_to_region hb) hmB
                fperm h2
              wp_jnz; refine jnz_p rfl ?_; wp_jnz; refine jnz_p rfl ?_
              exact lkNormFinishMaxDec_le_wp hDec
                hFinish hs1 hle13 hT0LeBase hs3 hExtFrReg haBelowLen hatop1Eq haRL1
                (by rw [haWEq1] at haT1; simp [List.length_append, List.length_map] at haT1
                    simpa [aBelow] using haT1) hkLt htopReal3 htopArgs1Nb hm6a
                (fun H4 aTail2 m7 _ hle14 hs4 haT2 hm7 => (hOom0
                  { st with
                    ftop := st.ftop - (1 : BitVec 64), acap := acap1, aPtr := aPtr1, atop := abase,
                    res := 0#64, oom := 1#32, fWords := lkNormQuadWords fsInit, fTail := fTailPop,
                    aRawCap := aRawCap1, aWords := aBelow, aTail := aTail2, H := H4 } m7 rfl
                  ⟨hle14, by dsimp only [LkNormTzSt.rcT, lkNormStateRc]
                             simpa [hqrcInit, Tbase, rcAdd_zero_right] using hs4,
                    hfr1, hfsInitLen, by dsimp only; omega, hfPos, hfCap, hfRawGe, hfRawLt,
                    hfTailPopLen, haBelowLen, by dsimp only; omega, haP1, haC1, haRG1, haRL1, haT2,
                    hplen, hptopLe, hpPos, hpCap, hpRawGe, hpRawLt, hpTot⟩
                  (by dsimp only [LkNormTzSt.Mem]; rw [hfeq, ← hpSplit] at hm7; fperm hm7)).1)
                fun out H4 aTail2 m7 hle34 hle14 hout0 hs4 houtReal haT2 hm7 =>
                  have hSubS3 : ∀ p, LkProtected H0 st.H Tbase p → LkProtected H0 H3 Tbase p :=
                    fun p hp => hp.elim Or.inl fun hR => Or.inr (heapReach_of_heapLeOn
                      (liveFootprint_reach hsCurFstk.2.2.1 fun q hq => hsCurFstk.2.2.2.1 q
                        (Nat.lt_of_lt_of_le hq (rcAdd_le_left _ _ q)))
                      (LkHeapLeOn.anti (fun _ h => Or.inr h) hleS3)
                      (fun _ hr => TwoZoneReach.root hr) p hR)
                  have hleS4 : LkHeapLeOn (LkProtected H0 st.H Tbase) st.H H4 :=
                    LkHeapLeOn.trans hleS3 (LkHeapLeOn.anti hSubS3 hle34)
                  have hwfInit4 : LkNormFramesWfTz H0 T0 H4 lu0 fsInit 0 0 :=
                    lkNormFramesWfTz_mono_sub hsCurFstk (rcAdd_le_left _ _) hleS4 hT0LeBase
                      (fun q => Nat.le_trans (rcAdd_le_left _ _ q) (rcAdd_le_right _ _ q))
                      (fun q => by
                        rw [hqrcInit]
                        exact Nat.le_trans (rcAdd_le_right _ _ q) (rcAdd_le_right _ _ q))
                      hwfSplit.1
                  hJ9 _ m7 <| jump_apply <| hJ5 _ _ _ _ _ _ _ _ _ _ _ m7 (hStep
                    { st with
                      ftop := st.ftop - (1 : BitVec 64), acap := acap1, aPtr := aPtr1,
                      atop := abase, res := out, oom := 0#32, fWords := lkNormQuadWords fsInit,
                      fTail := fTailPop, aRawCap := aRawCap1, aWords := aBelow, aTail := aTail2,
                      H := H4, resOrig := orig, frames := fsInit } m7
                    (by simp [LkNormTzSt.work, lkNormStateWork, hoom, hhr, hfsEq,
                          lkNormFramesWork_append, lkNormFramesWork, lkNormFrameWork]; omega)
                    ⟨⟨hle14, by dsimp only [LkNormTzSt.rcT, lkNormStateRc]
                                simpa [hqrcInit, hhr, Tbase, rcList_cons, rcList_nil,
                                  rcAdd_rcAdd1_right, rcAdd_zero_right] using hs4,
                        hfr1, hfsInitLen, by dsimp only; omega, hfPos, hfCap, hfRawGe, hfRawLt,
                        hfTailPopLen, haBelowLen, by dsimp only; omega, haP1, haC1, haRG1, haRL1,
                        haT2, hplen, hptopLe, hpPos, hpCap, hpRawGe, hpRawLt, hpTot⟩,
                      fun _ => ⟨⟨rfl, rfl, by rw [hpSplit, hpendNil]; simp [pBelow],
                        hwfInit4, Or.inr hhr,
                        fun h => absurd (hhr.symm.trans h) (by decide), fun _ => ⟨by
                          dsimp only; rw [hflat1Eq] at houtReal
                          dsimp only [LkNormFrame.orig] at happly
                          have heq : lkFinishMaxLex (argSlice.map Prod.fst ++
                              lkFlattenMax (lkLevelNormalizeLex st.resOrig)) k.toNat =
                              lkLevelNormalizeLex orig := by
                            rw [← happly]; simp [lkNormFrameApply, hpendNil, lkNormPendFlat]
                          rwa [heq] at houtReal, hchainInit⟩⟩,
                        ⟨hinitNb, fun h => absurd (hhr.symm.trans h) (by decide),
                         fun _ => hmaxNb.1⟩⟩⟩
                    (by dsimp only [LkNormTzSt.Mem]; rw [hfeq, ← hpSplit] at hm7; fperm hm7)).2)
            fun pcap2 pPtr2 ptop2 item itemLvl pRawCap2 pend2 pTail2 m6 hfr2 hpt2 hpLe2 hpP2
              hpC2 hpRG2 hpRL2 hpT2 hitReal hitProt hitSz hitNb hpend2 hpendNb2 hred2 hwk2 hm6 =>
            hJ8 _ m6 <| wp_fwd_join fun J9 hJ9 => by
              let fUpd := LkNormFrame.maxFrame k abase pbase orig topArgs1 pend2
              have hwfInit3 : LkNormFramesWfTz H0 T0 H3 lu0 fsInit 0 0 :=
                lkNormFramesWfTz_mono_sub hsCurFstk (rcAdd_le_left _ _) hleS3 hT0LeBase
                  (fun q => Nat.le_trans (rcAdd_le_left _ _ q) (rcAdd_le_right _ _ q))
                  (fun q => by
                    rw [hqrcInit]
                    exact Nat.le_trans (rcAdd_le_right _ _ q) (rcAdd_le_right _ _ q))
                  hwfSplit.1
              wp_jnz; refine jnz_np (by decide) ?_; rw [wp_jump]
              exact hJ9 _ m6 <| jump_apply <| hJ5 _ _ _ _ _ _ _ _ _ _ _ m6
                (hStep
                { st with
                  acap := acap1, aPtr := aPtr1, atop := atop1, pcap := pcap2, pPtr := pPtr2,
                  ptop := ptop2, cur := item, hasRes := 0#32, res := 0#64, oom := 0#32,
                  aRawCap := aRawCap1, aWords := aWords1, aTail := aTail1, pRawCap := pRawCap2,
                  pWords := pBelow ++ pend2.map Prod.snd, pTail := pTail2, H := H3,
                  curLvl := itemLvl, frames := fsInit ++ [fUpd] } m6
                (by simp only [LkNormTzSt.work, lkNormStateWork, hoom, hhr, hfsEq, ne_eq,
                      not_true_eq_false, ↓reduceIte, lkNormFramesWork_append, lkNormFramesWork,
                      lkNormFrameWork, fUpd, show (1#32 : BitVec 32) ≠ 0#32 by decide]; omega)
                ⟨⟨hle13, by dsimp only [LkNormTzSt.rcT, lkNormStateRc]
                            simpa [hrc3Eq, rcAdd_zero_right] using hs3,
                    hfr2, hflen, hftopLe, hfPos, hfCap, hfRawGe, hfRawLt, hfTot, haWLen1,
                    hatopLe1, haP1, haC1, haRG1, haRL1, haT1, by simp [hpt2], hpLe2, hpP2, hpC2,
                    hpRG2, hpRL2, by simp [hpT2]⟩,
                  fun _ => ⟨⟨by rw [hfW, hfsEq]; simp [lkNormQuadWords_append, lkNormQuadWords,
                      LkNormFrame.words, fUpd],
                    by rw [haWEq1]; simp [aBelow, lkNormAllArgs_append, lkNormAllArgs,
                      LkNormFrame.argSlice, fUpd],
                    by simp [pBelow, lkNormAllPend_append, lkNormAllPend, LkNormFrame.pendSlice,
                      fUpd],
                    by rw [lkNormFramesWfTz_append]
                       exact ⟨hwfInit3, ⟨⟨habEq, hpbEq, hkLt, horigSz, htopReal3, hpend2⟩,
                         trivial⟩⟩, Or.inl rfl, fun _ => ⟨hitReal, hitProt, by
                      rw [List.reverse_append]; refine ⟨?_, hitSz, hchainInit⟩
                      dsimp only [lkNormFrameApply, LkNormFrame.orig, fUpd]
                      rw [hflat1Eq, List.append_assoc,
                        lkFinishMaxLex_eq_of_reduce_eq (lkReduceMax_append_congr rfl hred2)]
                      exact happly⟩, fun h => absurd h (by dsimp; decide)⟩,
                    ⟨fun f hf => by
                      rcases List.mem_append.mp hf with hf | hf
                      · exact hinitNb f hf
                      · rw [List.mem_singleton.mp hf]; exact ⟨hmaxNb.1, htopArgs1Nb, hpendNb2⟩,
                     fun _ => hitNb, fun h => absurd h (by dsimp; decide)⟩⟩⟩
                (by dsimp only [LkNormTzSt.Mem]; fperm hm6)).2
      · wp_jnz; exact jnz_ne_t hoom1 (by
          rw [wp_jump]; exact (hStep
          { st with
            acap := acap1, aPtr := aPtr1, atop := atop1, res := 0#64, oom := oom1,
            aRawCap := aRawCap1, aWords := aWords1, aTail := aTail1, H := H3 } m5
          (by simp [LkNormTzSt.work, lkNormStateWork, hoom, hoom1]; omega)
          ⟨⟨hle13, by dsimp only [LkNormTzSt.rcT, lkNormStateRc]
                      simpa [hoom1, hrc3Eq, rcAdd_zero_right] using hs3,
            hfr1, hflen, hftopLe, hfPos, hfCap, hfRawGe, hfRawLt, hfTot, haWLen1,
            hatopLe1, haP1, haC1, haRG1, haRL1, haT1, hplen, hptopLe, hpPos, hpCap, hpRawGe,
            hpRawLt, hpTot⟩, fun h => absurd h hoom1⟩
          (by dsimp only [LkNormTzSt.Mem]; fperm hm5)).1)

private theorem lkNormAscent_le_wp {m : Mem 64} {Jexit : J13}
    (hMalloc : Γ.Has "c0_mheap_malloc" c0MheapMallocSpec)
    (hRealloc : Γ.Has "c0_mheap_realloc" c0MheapReallocSpec)
    (hFree : Γ.Has "c0_mheap_free" c0MheapFreeSpec) (hInc : Γ.Has "lk_inc" lkIncSpec)
    (hDec : Γ.Has "lk_dec" lkDecExtCoreSpec) (hTag : Γ.Has "lk_obj_tag" lkObjTagSpec)
    (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec)
    (hAddOff : Γ.Has "lk_level_add_offset" lkLevelAddOffsetLeSpec)
    (hMkIMaxAux : Γ.Has "lk_level_mk_imax_aux" lkLevelMkIMaxAuxLeSpec)
    (hFinish : Γ.Has "lk_level_finish_max" lkLevelFinishMaxLeSpec)
    (hs1 : LkTempStateLe H0 R0 H1 T0) (hExtFr : LkExtFramed ext F)
    (hRaw : lkNormTzStRawInvLe H0 H1 R0 T0 ext st) (hSem : st.SemInv H0 T0 lu0)
    (hNb : lkNormTzStNb st) (hoom : st.oom = 0#32)
    (hhr : st.hasRes = 1#32) (hm : st.Mem rt ext F m)
    (hExit : ∀ (st' : LkNormTzSt) m', lkNormTzStRawInvLe H0 H1 R0 T0 ext st' → st'.Mem rt ext F m' →
      (st'.oom = 0#32 → st'.aWords = [] ∧ st'.fWords = [] ∧ st'.hasRes = 1#32 ∧ st'.res ≠ 0#64 ∧
        LiveLevelIn st'.H st'.res (lkLevelNormalizeLex lu0)) → Jexit st'.args m')
    (hStep : ∀ (st' : LkNormTzSt) m', st'.work < st.work → lkNormTzStInvLe H0 H1 R0 T0 ext lu0 st' →
      st'.Mem rt ext F m' → Jloop st'.args m' ∧ Jcont st'.args m') :
    wp Γ Q X (normAscentExpr rt pool Jexit Jloop Jcont st.args) m := by
  conv => arg 4; whnf
  dsimp only [LkNormTzSt.args]; have hRawOrig := hRaw; have hSemOrig := hSem
  have hExtFr3 := lkNormTzSt_extFramedLe hRaw hExtFr
  rcases hRaw with ⟨hle1, hsSt, hfresh, hflen, hftopLe, hfPos, hfCap, hfRawGe, hfRawLt, hfTot,
    halen, hatopLe, haPos, haCap, haRawGe, haRawLt, haTot, hplen, hptopLe, hpPos, hpCap,
    hpRawGe, hpRawLt, hpTot⟩
  rcases hSem with ⟨hfW, haW, hpW, hfrWf, _, _, hres1⟩; obtain ⟨hresReal, hchain⟩ := hres1 hhr
  have hOom0 : ∀ (st' : LkNormTzSt) m', st'.oom = 1#32 → lkNormTzStRawInvLe H0 H1 R0 T0 ext st' →
      st'.Mem rt ext F m' → Jloop st'.args m' ∧ Jcont st'.args m' := fun st' m' ho hr hm' =>
    hStep st' m' (by simp [LkNormTzSt.work, lkNormStateWork, hoom, ho]; omega)
      ⟨hr, fun h => absurd (ho.symm.trans h) (by decide)⟩ hm'
  cases hfr : st.frames with
  | nil =>
    have hft0 : st.ftop = 0#64 := BitVec.eq_of_toNat_eq (by
      rw [hfr] at hfW; simp [lkNormQuadWords] at hfW; rw [hfW] at hflen; simp at hflen ⊢; omega)
    rw [hfr] at hchain hfW haW; dsimp only [List.reverse_nil, LkNormChainRev] at hchain
    have haNil : st.aWords = [] := by simpa [lkNormAllArgs] using haW
    have hfNil : st.fWords = [] := by simpa [lkNormQuadWords] using hfW
    wp_jnz; exact jnz_p hft0 (hExit st m hRawOrig hm fun _ =>
      ⟨haNil, hfNil, hhr, liveLevelIn_ne_zero_nm hresReal, hchain.1 ▸ hresReal⟩)
  | cons f0 fRest =>
    obtain ⟨fsInit, fTop, hfsEq⟩ := list_exists_snoc (xs := f0 :: fRest) (by simp)
    rw [← hfr] at hfsEq; have hftPos : 0 < st.ftop.toNat := by
      rw [hfsEq, lkNormQuadWords_append] at hfW; rw [hfW] at hflen
      simp [lkNormQuadWords, lkNormQuadWords_length] at hflen; omega
    have hftNe0 : st.ftop ≠ 0#64 := fun h => by rw [h] at hftPos; simp at hftPos
    have hfm1 := bv64_sub1 hftPos
    have hfsInitLen : (lkNormQuadWords fsInit).length = 4 * (st.ftop - (1 : BitVec 64)).toNat := by
      rw [hfsEq, lkNormQuadWords_append] at hfW; rw [hfW] at hflen
      simp only [List.length_append, lkNormQuadWords, List.length_cons, List.length_nil] at hflen
      rw [lkNormQuadWords_length] at hflen ⊢; omega
    obtain ⟨ha0, ha1, ha2, ha3⟩ := lkQuadAddr st.fPtr (st.ftop - (1 : BitVec 64)) (by omega)
    have hslotEq := lkQuadSlotEq st.fPtr fTop.words.1 fTop.words.2.1 fTop.words.2.2.1
      fTop.words.2.2.2 (lkNormQuadWords fsInit) st.fTail (by rw [lkNormQuadWords_length]; omega)
      (by rw [hfsEq, lkNormQuadWords_append] at hfW; rw [hfW] at hfTot
          simp only [List.length_append, lkNormQuadWords, List.length_cons,
            List.length_nil] at hfTot; omega)
    have h1 : lkNormQuadWords [fTop] =
        [fTop.words.1, fTop.words.2.1, fTop.words.2.2.1, fTop.words.2.2.2] := rfl
    have hmF : (bytes st.fPtr (bytes64 (lkNormQuadWords fsInit ++ [fTop.words.1, fTop.words.2.1,
          fTop.words.2.2.1, fTop.words.2.2.2]) ++ st.fTail) ⋆
        (LkTwoZoneExtInv rt st.H LkPersistMap.empty
            (allocMap3 ext st.fPtr st.fRawCap st.aPtr st.aRawCap st.pPtr st.pRawCap) ⋆
          bytes st.aPtr (bytes64 st.aWords ++ st.aTail) ⋆
          bytes st.pPtr (bytes64 st.pWords ++ st.pTail) ⋆ F)) m := by
      have h := sep_2of5 hm; rw [hfW, hfsEq, lkNormQuadWords_append, h1] at h; exact h
    have hmSlot : (cell64 (st.fPtr + BitVec.ofNat 64 (8 * (lkNormQuadWords fsInit).length))
        fTop.words.1 ⋆
      cell64 (st.fPtr + BitVec.ofNat 64 (8 * (lkNormQuadWords fsInit).length + 8)) fTop.words.2.1 ⋆
      cell64 (st.fPtr + BitVec.ofNat 64 (8 * (lkNormQuadWords fsInit).length + 16))
        fTop.words.2.2.1 ⋆
      cell64 (st.fPtr + BitVec.ofNat 64 (8 * (lkNormQuadWords fsInit).length + 24))
        fTop.words.2.2.2 ⋆
      (bytes st.fPtr (bytes64 (lkNormQuadWords fsInit)) ⋆
        bytes (st.fPtr + BitVec.ofNat 64 (8 * ((lkNormQuadWords fsInit).length + 4))) st.fTail ⋆
        (LkTwoZoneExtInv rt st.H LkPersistMap.empty
            (allocMap3 ext st.fPtr st.fRawCap st.aPtr st.aRawCap st.pPtr st.pRawCap) ⋆
          bytes st.aPtr (bytes64 st.aWords ++ st.aTail) ⋆
          bytes st.pPtr (bytes64 st.pWords ++ st.pTail) ⋆ F))) m := by
      rw [hslotEq] at hmF; fperm hmF
    let fTailPop := bytes64 [fTop.words.1, fTop.words.2.1, fTop.words.2.2.1, fTop.words.2.2.2] ++
      st.fTail
    have hfTailPopLen : 8 * (lkNormQuadWords fsInit).length + fTailPop.length = st.fRawCap := by
      rw [hfW, hfsEq, lkNormQuadWords_append] at hfTot
      simp only [fTailPop, List.length_append, bytes64_length, lkNormQuadWords, List.length_cons,
        List.length_nil] at hfTot ⊢; omega
    have hmPop : (LkTwoZoneExtInv rt st.H LkPersistMap.empty
          (allocMap3 ext st.fPtr st.fRawCap st.aPtr st.aRawCap st.pPtr st.pRawCap) ⋆
        (bytes st.fPtr (bytes64 (lkNormQuadWords fsInit) ++ fTailPop) ⋆
          bytes st.aPtr (bytes64 st.aWords ++ st.aTail) ⋆
          bytes st.pPtr (bytes64 st.pWords ++ st.pTail) ⋆ F)) m := by
      rw [bytes64_append, List.append_assoc] at hmF; fperm hmF
    have hExtFrPop : LkExtFramed
        (allocMap3 ext st.fPtr st.fRawCap st.aPtr st.aRawCap st.pPtr st.pRawCap)
        (bytes st.fPtr (bytes64 (lkNormQuadWords fsInit) ++ fTailPop) ⋆
          bytes st.aPtr (bytes64 st.aWords ++ st.aTail) ⋆
          bytes st.pPtr (bytes64 st.pWords ++ st.pTail) ⋆ F) :=
      lkExtFramed_allocMap3 (by rw [List.length_append, bytes64_length]; omega)
        (by rw [List.length_append, bytes64_length]; omega)
        (by rw [List.length_append, bytes64_length]; omega) hExtFr
    have hwfSplit := (lkNormFramesWfTz_append (H0 := H0) (T0 := T0) (H := st.H) (lu0 := lu0)).mp
      (hfsEq ▸ hfrWf)
    rw [hfsEq, List.reverse_append] at hchain; obtain ⟨happly, _, hchainInit⟩ := hchain
    let stOom (H' : LkHeapMap) : LkNormTzSt :=
      { st with
        ftop := st.ftop - (1 : BitVec 64), oom := 1#32,
        fWords := lkNormQuadWords fsInit, fTail := fTailPop, H := H' }
    have hOomPop : ∀ {Tinit : BitVec 64 → Nat} {H' : LkHeapMap} {m' : Mem 64},
        Tinit = rcAdd T0 (rcAdd (rcList st.aWords) (lkNormQuadsRc (lkNormQuadWords fsInit))) →
        LkHeapLeOn (LkProtected H0 H1 T0) H1 H' → LkTempStateLe H0 R0 H' Tinit →
        (LkTwoZoneExtInv rt H' LkPersistMap.empty
            (allocMap3 ext st.fPtr st.fRawCap st.aPtr st.aRawCap st.pPtr st.pRawCap) ⋆
          (bytes st.fPtr (bytes64 (lkNormQuadWords fsInit) ++ fTailPop) ⋆
            bytes st.aPtr (bytes64 st.aWords ++ st.aTail) ⋆
            bytes st.pPtr (bytes64 st.pWords ++ st.pTail) ⋆ F)) m' →
        Jloop (stOom H').args m' :=
      fun {_} {H'} {m'} hTi hle' hs' hm' => (hOom0 (stOom H') m' rfl
        ⟨hle', by dsimp only [LkNormTzSt.rcT, lkNormStateRc, stOom]
                  simpa [hTi, rcAdd_zero_right] using hs',
          hfresh, hfsInitLen, by dsimp only [stOom]; omega, hfPos, hfCap, hfRawGe, hfRawLt,
          hfTailPopLen, halen, hatopLe, haPos, haCap, haRawGe, haRawLt, haTot, hplen, hptopLe,
          hpPos, hpCap, hpRawGe, hpRawLt, hpTot⟩ (sep_uh5 hm')).1
    wp_jnz; refine jnz_np hftNe0 ?_; wp_op; wp_op; wp_ld
    refine lkQuadLoad0 (a := st.fPtr + ((st.ftop - (1 : BitVec 64)) <<< (2 : Nat)) *
        (8 : BitVec 64)) hmSlot (by rw [ha0, hfsInitLen]; congr 1; congr 1; omega) <|
      wp_fwd_join fun J3 hJ3 => ?_
    cases fTop with
    | imaxLhs k orig rhs rp =>
      dsimp only [LkNormFrame.words] at hmSlot ⊢
      obtain ⟨⟨hkLt, horigSz, hrpReal, hrpProt, hrhsSz⟩, _⟩ := hwfSplit.2
      obtain ⟨hs0, hm1⟩ := lkQuadStore0
        (a := st.fPtr + ((st.ftop - (1 : BitVec 64)) <<< (2 : Nat)) * (8 : BitVec 64)) 2#64 hmSlot
        (by rw [ha0, hfsInitLen]; congr 1; congr 1; omega)
      obtain ⟨hs3, hm2⟩ := lkQuadStore3
        (a := st.fPtr + (((st.ftop - (1 : BitVec 64)) <<< (2 : Nat)) + (3 : BitVec 64)) *
          (8 : BitVec 64)) st.res hm1 (by rw [ha3, hfsInitLen]; congr 1; congr 1; omega)
      wp_jnz; refine jnz_p rfl ?_; wp_op; wp_op; wp_st; refine ⟨hs0, ?_⟩
      wp_op; wp_op; wp_op; wp_st; refine ⟨hs3, ?_⟩; wp_ld3
      refine lkQuadLoad2 (a := st.fPtr + (((st.ftop - (1 : BitVec 64)) <<< (2 : Nat)) +
          (2 : BitVec 64)) * (8 : BitVec 64)) hm2
          (by rw [ha2, hfsInitLen]; congr 1; congr 1; omega) ?_
      have hm3 := lkQuadPushFinish (by rw [lkNormQuadWords_length]; omega)
        (by rw [hfsInitLen]; rw [hflen] at hfTot; omega) hm2
      let fNew := LkNormFrame.imaxRhs k orig (lkLevelNormalizeLex st.resOrig) st.res rp
      have hrcSwap : st.rcT T0 =
          lkNormStateRc T0 st.aWords (lkNormQuadWords fsInit ++ [2#64, k, rp, st.res])
            0#32 0#64 0#32 := by
        have hqOld : lkNormQuadsRc st.fWords = lkNormQuadsRc (lkNormQuadWords fsInit) := by
          rw [hfW, hfsEq, lkNormQuadWords_append]
          simp only [lkNormQuadWords, LkNormFrame.words]
          rw [lkNormQuadsRc_append4 (lkNormQuadWords_length fsInit), ite_eq_right (by decide)]
        have hqNew : lkNormQuadsRc (lkNormQuadWords fsInit ++ [2#64, k, rp, st.res]) =
            rcAdd1 (lkNormQuadsRc (lkNormQuadWords fsInit)) st.res := by
          rw [lkNormQuadsRc_append4 (lkNormQuadWords_length fsInit), ite_eq_left rfl]
        simp only [LkNormTzSt.rcT, lkNormStateRc, hoom, hhr, and_self, ↓reduceIte,
          show (0#32 : BitVec 32) ≠ 1#32 by decide, and_false, hqOld, hqNew,
          rcList_cons, rcList_nil, rcAdd_rcAdd1_right, rcAdd_zero_right]
      exact hJ3 _ _ <| (hStep
        { st with
          cur := rp, hasRes := 0#32, res := 0#64,
          fWords := lkNormQuadWords fsInit ++ [2#64, k, rp, st.res],
          curLvl := rhs, frames := fsInit ++ [fNew] } _
        (by simp [LkNormTzSt.work, lkNormStateWork, hoom, hhr, hfsEq, lkNormFramesWork_append,
              lkNormFramesWork, lkNormFrameWork, fNew]; omega)
        ⟨⟨hle1, by dsimp only [LkNormTzSt.rcT]; rw [hoom, ← hrcSwap]; exact hsSt,
            hfresh, by simp [hfsInitLen]; omega, hftopLe, hfPos, hfCap, hfRawGe, hfRawLt,
            by simp [hfsInitLen] at hfTot ⊢; rw [hflen] at hfTot; omega,
            halen, hatopLe, haPos, haCap, haRawGe, haRawLt, haTot, hplen, hptopLe, hpPos, hpCap,
            hpRawGe, hpRawLt, hpTot⟩,
          fun _ => ⟨⟨by simp [lkNormQuadWords_append, lkNormQuadWords, LkNormFrame.words, fNew],
            by rw [hfsEq, lkNormAllArgs_append] at haW
               simpa [lkNormAllArgs_append, lkNormAllArgs, LkNormFrame.argSlice, fNew] using haW,
            by rw [hfsEq, lkNormAllPend_append] at hpW
               simpa [lkNormAllPend_append, lkNormAllPend, LkNormFrame.pendSlice, fNew] using hpW,
            by rw [lkNormFramesWfTz_append]; exact ⟨hwfSplit.1, ⟨⟨hkLt, horigSz, hresReal⟩,
              trivial⟩⟩,
            Or.inl rfl, fun _ => ⟨hrpReal, hrpProt, by
              rw [List.reverse_append]; exact ⟨happly, hrhsSz, hchainInit⟩⟩,
            fun h => absurd h (by dsimp; decide)⟩,
            have hlastNb : LkLevelNatsBound orig ∧ LkLevelNatsBound rhs :=
              hNb.1 (.imaxLhs k orig rhs rp)
                (by rw [hfsEq]; exact List.mem_append_right _ (List.mem_singleton_self _))
            ⟨fun f hf => by
              rcases List.mem_append.mp hf with hf | hf
              · exact hNb.1 f (by rw [hfsEq]; exact List.mem_append_left _ hf)
              · rw [List.mem_singleton.mp hf]
                exact ⟨hlastNb.1, lkLevelNatsBound_normalizeLex _ (hNb.2.2 hhr)⟩,
             fun _ => hlastNb.2, fun h => absurd h (by dsimp; decide)⟩⟩⟩
          (by dsimp only [LkNormTzSt.Mem]
              simp only [BitVec.reduceToNat, Nat.reduceMod]; fperm hm3)).2
    | imaxRhs k orig lhsNorm lp rp =>
      dsimp only [LkNormFrame.words] at hmSlot fTailPop hfTailPopLen hmPop hExtFrPop ⊢
      obtain ⟨⟨_, _, hlpReal⟩, _⟩ := hwfSplit.2
      have haInit : st.aWords = (lkNormAllArgs fsInit).map Prod.snd := by
        rw [hfsEq, lkNormAllArgs_append] at haW
        simpa [lkNormAllArgs, LkNormFrame.argSlice] using haW
      let Tinit := rcAdd T0 (rcAdd (rcList st.aWords) (lkNormQuadsRc (lkNormQuadWords fsInit)))
      have hrcSplit : st.rcT T0 = rcAdd1 (rcAdd1 Tinit lp) st.res := by
        have hq : lkNormQuadsRc st.fWords =
            rcAdd1 (lkNormQuadsRc (lkNormQuadWords fsInit)) lp := by
          rw [hfW, hfsEq, lkNormQuadWords_append]
          simp only [lkNormQuadWords, LkNormFrame.words]
          rw [lkNormQuadsRc_append4 (lkNormQuadWords_length fsInit), ite_eq_left rfl]
        simp only [LkNormTzSt.rcT, lkNormStateRc, hoom, hhr, and_self, ↓reduceIte, hq, Tinit,
          rcList_cons, rcList_nil, rcAdd_rcAdd1_right, rcAdd_zero_right]
      have hsSt2 : LkTempStateLe H0 R0 st.H (rcAdd1 (rcAdd1 Tinit lp) st.res) := hrcSplit ▸ hsSt
      wp_jnz; refine jnz_np (by decide) <| wp_fwd_join fun J4 hJ4 => ?_; wp_jnz; refine jnz_p rfl ?_
      wp_ld3; refine lkQuadLoad1 (a := st.fPtr + (((st.ftop - (1 : BitVec 64)) <<< (2 : Nat)) +
          (1 : BitVec 64)) * (8 : BitVec 64)) hmSlot
          (by rw [ha1, hfsInitLen]; congr 1; congr 1; omega) ?_
      wp_ld3; refine lkQuadLoad3 (a := st.fPtr + (((st.ftop - (1 : BitVec 64)) <<< (2 : Nat)) +
          (3 : BitVec 64)) * (8 : BitVec 64)) hmSlot
          (by rw [ha3, hfsInitLen]; congr 1; congr 1; omega) ?_
      have hlastNb : LkLevelNatsBound orig ∧ LkLevelNatsBound lhsNorm :=
        hNb.1 (.imaxRhs k orig lhsNorm lp rp)
          (by rw [hfsEq]; exact List.mem_append_right _ (List.mem_singleton_self _))
      wp_op; refine wpCall hMkIMaxAux ⟨H0, st.H, R0, rcAdd1 (rcAdd1 Tinit lp) st.res,
          lhsNorm, lkLevelNormalizeLex st.resOrig,
          allocMap3 ext st.fPtr st.fRawCap st.aPtr st.aRawCap st.pPtr st.pRawCap, _,
          hsSt2, hExtFrPop, hlpReal, hresReal, hlastNb.2,
          lkLevelNatsBound_normalizeLex _ (hNb.2.2 hhr), hmPop,
          fun im H2 m1 hleS2 hs2 himL hm1 => ?_⟩
      let Tim := if im = 0#64 then Tinit else rcAdd1 Tinit im
      have hTimLe : ∀ q, Tinit q ≤ Tim q := fun q => by
        dsimp only [Tim]; split
        · exact Nat.le_refl _
        · exact rc_le_add1 Tinit im q
      have hs2Sw : LkTempStateLe H0 R0 H2 (rcAdd1 (rcAdd1 Tim st.res) lp) := by
        dsimp only [Tim]; by_cases h0 : im = 0#64
        · simp only [h0, ↓reduceIte] at hs2 ⊢; rwa [rcAdd1_comm]
        · simp only [h0, ↓reduceIte] at hs2 ⊢
          have hEq : rcAdd1 (rcAdd1 (rcAdd1 Tinit lp) st.res) im =
              rcAdd1 (rcAdd1 (rcAdd1 Tinit im) st.res) lp := by
            funext q; simp only [rcAdd1]; split <;> split <;> split <;> omega
          exact hEq ▸ hs2
      refine wpCall hDec <| lkTempStateLe_dec hs2Sw hExtFrPop hm1 fun _ H3 m2 hs3 hle23 hm2 =>
        wpCall hDec <| lkTempStateLe_dec hs3 hExtFrPop hm2 fun _ H4 m3 hs4 hle34 hm3 => ?_
      have hT0Init : ∀ q, T0 q ≤ Tinit q := fun q => rcAdd_le_left _ _ q
      have hTinitLe2 : ∀ q, Tinit q ≤ rcAdd1 (rcAdd1 Tinit lp) st.res q := fun q =>
        Nat.le_trans (rc_le_add1 _ lp q) (rc_le_add1 _ st.res q)
      have hle12 : LkHeapLeOn (LkProtected H0 H1 T0) H1 H2 :=
        lkHeapLeOn_protectedLe_trans_sub hs1 (fun q => Nat.le_trans (hT0Init q) (hTinitLe2 q))
          hle1 hleS2
      have hle13 : LkHeapLeOn (LkProtected H0 H1 T0) H1 H3 :=
        lkHeapLeOn_protectedLe_trans_sub hs1
          (fun q => Nat.le_trans (hT0Init q) (Nat.le_trans (hTimLe q) (rc_le_add1 _ st.res q)))
          hle12 hle23
      have hle14 : LkHeapLeOn (LkProtected H0 H1 T0) H1 H4 :=
        lkHeapLeOn_protectedLe_trans_sub hs1
          (fun q => Nat.le_trans (hT0Init q) (hTimLe q)) hle13 hle34
      have hstepS2 := lkProtectedLe_step hsSt2 hTinitLe2 hleS2
      have hstep23 := lkProtected_step_sub hs2Sw
        (fun q => Nat.le_trans (hTimLe q) (Nat.le_trans (rc_le_add1 _ st.res q)
          (rc_le_add1 _ lp q)))
        (fun q => Nat.le_trans (hTimLe q) (rc_le_add1 _ st.res q)) hle23
      have hleS4 : LkHeapLeOn (LkProtected H0 st.H Tinit) st.H H4 :=
        LkHeapLeOn.trans hstepS2.1 (LkHeapLeOn.trans
          (LkHeapLeOn.anti hstepS2.2.1 hstep23.1)
          (LkHeapLeOn.anti (fun p hp => lkProtected_mono_T hTimLe (hstep23.2.1 p
            (hstepS2.2.1 p hp)))
            hle34))
      by_cases him0 : im = 0#64
      · subst him0; dsimp only [Tim] at hs4; rw [ite_eq_left rfl] at hs4
        wp_jnz; exact jnz_p rfl (by rw [wp_jump]; exact hOomPop rfl hle14 hs4 hm3)
      · dsimp only [Tim] at hs3 hs4 hle23 hle34 hTimLe hs2Sw
        rw [ite_eq_right him0] at hs3 hs4 hle23 hle34 hTimLe hs2Sw
        have hstep23Im := lkProtected_step_sub hs2Sw
          (fun q => Nat.le_trans (rc_le_add1 _ st.res q) (rc_le_add1 _ lp q))
          (rc_le_add1 _ st.res) hle23
        have him4 : LiveLevelIn H4 im (lkMkIMaxAux lhsNorm (lkLevelNormalizeLex st.resOrig)) :=
          liveLevelIn_mono_on hle34 (fun a b ha he => ha.elim
            (fun h0 => Or.inl ((lkTempStateLe_rev_H0 hs3).2 a b h0 he))
            (fun hR => Or.inr (TwoZoneReach.step hR he)))
            (lkProtected_of_T (rcAdd1_self_pos Tinit im))
            (hstep23Im.2.2 im _ (lkProtected_of_T (rcAdd1_self_pos Tinit im)) (himL him0))
        wp_jnz; refine jnz_np him0 <| wpCall hAddOff ⟨H0, H4, R0, rcAdd1 Tinit im,
            lkMkIMaxAux lhsNorm (lkLevelNormalizeLex st.resOrig),
            allocMap3 ext st.fPtr st.fRawCap st.aPtr st.aRawCap st.pPtr st.pRawCap, _,
            hs4, hExtFrPop, him4, hm3, fun out H5 m4 hle45 hs5 houtL hm4 => ?_⟩
        have hs5Sw : LkTempStateLe H0 R0 H5 (rcAdd1
          (if out = 0#64 then Tinit else rcAdd1 Tinit out) im) := by
          by_cases h0 : out = 0#64
          · simp only [h0, ↓reduceIte] at hs5 ⊢; exact hs5
          · simp only [h0, ↓reduceIte] at hs5 ⊢; rwa [rcAdd1_comm]
        refine wpCall hDec <| lkTempStateLe_dec hs5Sw hExtFrPop hm4 fun _ H6 m5 hs6 hle56 hm5 => ?_
        have hle15 : LkHeapLeOn (LkProtected H0 H1 T0) H1 H5 :=
          lkHeapLeOn_protectedLe_trans_sub hs1
            (fun q => Nat.le_trans (hT0Init q) (rc_le_add1 _ im q)) hle14 hle45
        have hle16 : LkHeapLeOn (LkProtected H0 H1 T0) H1 H6 :=
          lkHeapLeOn_protectedLe_trans_sub hs1 (fun q => by
            split
            · exact hT0Init q
            · exact Nat.le_trans (hT0Init q) (rc_le_add1 _ out q)) hle15 hle56
        by_cases hout0 : out = 0#64
        · subst hout0; rw [ite_eq_left rfl] at hs6
          wp_jnz; exact jnz_p rfl (by rw [wp_jump]; exact hOomPop rfl hle16 hs6 hm5)
        · rw [ite_eq_right hout0] at hs6 hle56 hs5Sw
          have hstep45 := lkProtectedLe_step hs4 (rc_le_add1 Tinit im) hle45
          have hSubS4 : ∀ p, LkProtected H0 st.H Tinit p → LkProtected H0 H4 Tinit p :=
            fun p hp => hstep23.2.1 p (hstepS2.2.1 p hp) |> fun h3 =>
              h3.elim Or.inl fun hR => Or.inr (heapReach_of_heapLeOn
                (liveFootprint_reach hs3.2.2.1 fun q hq => hs3.2.2.2.1 q
                  (Nat.lt_of_lt_of_le hq (Nat.le_trans (rc_le_add1 Tinit im q)
                    (rc_le_add1 _ st.res q))))
                (LkHeapLeOn.anti (fun _ h => Or.inr h)
                  (LkHeapLeOn.anti (fun _ hp => lkProtected_mono_T (rc_le_add1 Tinit im) hp) hle34))
                (fun _ hr => TwoZoneReach.root hr) p hR)
          have hleS6 : LkHeapLeOn (LkProtected H0 st.H Tinit) st.H H6 :=
            LkHeapLeOn.trans hleS4 (LkHeapLeOn.trans (LkHeapLeOn.anti hSubS4 hstep45.1)
              (LkHeapLeOn.anti (fun p hp => lkProtected_mono_T (rc_le_add1 Tinit out)
                (hstep45.2.1 p (hSubS4 p hp))) hle56))
          have hwfInit6 : LkNormFramesWfTz H0 T0 H6 lu0 fsInit 0 0 :=
            lkNormFramesWfTz_mono_sub hsSt2 hTinitLe2 hleS6 hT0Init
              (fun q => by
                rw [← haInit]; exact Nat.le_trans (rcAdd_le_left _ _ q) (rcAdd_le_right _ _ q))
              (fun q => Nat.le_trans (rcAdd_le_right _ _ q) (rcAdd_le_right _ _ q))
              hwfSplit.1
          have hout6 : LiveLevelIn H6 out (lkLevelNormalizeLex orig) := by
            have h1 := liveLevelIn_mono_on hle56
              (fun a b ha he => ha.elim
                (fun h0 => Or.inl ((lkTempStateLe_rev_H0 hs5Sw).2 a b h0 he))
                (fun hR => Or.inr (TwoZoneReach.step hR he)))
              (lkProtected_of_T (rcAdd1_self_pos Tinit out)) (houtL hout0)
            dsimp only [vals, Arg.val] at h1; dsimp only [LkNormFrame.orig] at happly
            rwa [← happly]
          wp_jnz; exact jnz_np hout0 <| by
            rw [wp_jump]; exact hJ4 _ m5 <| jump_apply <| hJ3 _ m5 <| (hStep
              { st with
                ftop := st.ftop - (1 : BitVec 64), res := out, fWords := lkNormQuadWords fsInit,
                fTail := fTailPop, H := H6, resOrig := orig, frames := fsInit } m5
              (by simp [LkNormTzSt.work, lkNormStateWork, hoom, hhr, hfsEq,
                    lkNormFramesWork_append, lkNormFramesWork, lkNormFrameWork])
              ⟨⟨hle16, by dsimp only [LkNormTzSt.rcT, lkNormStateRc]
                          simpa [hoom, hhr, Tinit, rcList_cons, rcList_nil, rcAdd_rcAdd1_right,
                            rcAdd_zero_right] using hs6,
                hfresh, hfsInitLen, by dsimp only; omega, hfPos, hfCap, hfRawGe, hfRawLt,
                hfTailPopLen, halen, hatopLe, haPos, haCap, haRawGe, haRawLt, haTot, hplen,
                hptopLe, hpPos, hpCap, hpRawGe, hpRawLt, hpTot⟩, fun _ => ⟨⟨rfl, haInit,
                by rw [hfsEq, lkNormAllPend_append] at hpW
                   simpa [lkNormAllPend, LkNormFrame.pendSlice] using hpW,
                hwfInit6, Or.inr hhr, fun h => absurd (hhr.symm.trans h) (by decide),
                fun _ => ⟨hout6, hchainInit⟩⟩,
                ⟨fun f hf => hNb.1 f (by rw [hfsEq]; exact List.mem_append_left _ hf),
                 fun h => absurd (hhr.symm.trans h) (by decide),
                 fun _ => hlastNb.1⟩⟩⟩ (sep_uh5 hm5)).2
    | addOff k orig =>
      dsimp only [LkNormFrame.words] at hmSlot fTailPop hfTailPopLen hmPop hExtFrPop ⊢
      have haInit : st.aWords = (lkNormAllArgs fsInit).map Prod.snd := by
        rw [hfsEq, lkNormAllArgs_append] at haW
        simpa [lkNormAllArgs, LkNormFrame.argSlice] using haW
      let Tinit := rcAdd T0 (rcAdd (rcList st.aWords) (lkNormQuadsRc (lkNormQuadWords fsInit)))
      have hrcSplit : st.rcT T0 = rcAdd1 Tinit st.res := by
        have hq : lkNormQuadsRc st.fWords = lkNormQuadsRc (lkNormQuadWords fsInit) := by
          rw [hfW, hfsEq, lkNormQuadWords_append]; simp only [lkNormQuadWords, LkNormFrame.words]
          rw [lkNormQuadsRc_append4 (lkNormQuadWords_length fsInit), ite_eq_right (by decide)]
        simp only [LkNormTzSt.rcT, lkNormStateRc, hoom, hhr, and_self, ↓reduceIte, hq, Tinit,
          rcList_cons, rcList_nil, rcAdd_rcAdd1_right, rcAdd_zero_right]
      have hsSt1 : LkTempStateLe H0 R0 st.H (rcAdd1 Tinit st.res) := hrcSplit ▸ hsSt
      wp_jnz; refine jnz_np (by decide) <| wp_fwd_join fun J4 hJ4 => ?_
      wp_jnz; refine jnz_np (by decide) <| wp_fwd_join fun J5 hJ5 => ?_; wp_jnz; refine jnz_p rfl ?_
      wp_ld3; refine lkQuadLoad1 (a := st.fPtr + (((st.ftop - (1 : BitVec 64)) <<< (2 : Nat)) +
          (1 : BitVec 64)) * (8 : BitVec 64)) hmSlot
          (by rw [ha1, hfsInitLen]; congr 1; congr 1; omega) ?_
      wp_op; refine wpCall hAddOff ⟨H0, st.H, R0, rcAdd1 Tinit st.res,
          lkLevelNormalizeLex st.resOrig,
          allocMap3 ext st.fPtr st.fRawCap st.aPtr st.aRawCap st.pPtr st.pRawCap, _,
          hsSt1, hExtFrPop, hresReal, hmPop, fun out H2 m1 hleS2 hs2 houtL hm1 => ?_⟩
      have hs2Sw : LkTempStateLe H0 R0 H2
          (rcAdd1 (if out = 0#64 then Tinit else rcAdd1 Tinit out) st.res) := by
        by_cases h0 : out = 0#64
        · simp only [h0, ↓reduceIte] at hs2 ⊢; exact hs2
        · simp only [h0, ↓reduceIte] at hs2 ⊢; rwa [rcAdd1_comm]
      refine wpCall hDec <| lkTempStateLe_dec hs2Sw hExtFrPop hm1 fun _ H3 m2 hs3 hle23 hm2 => ?_
      have hT0Init : ∀ q, T0 q ≤ Tinit q := fun q => rcAdd_le_left _ _ q
      have hle12 : LkHeapLeOn (LkProtected H0 H1 T0) H1 H2 :=
        lkHeapLeOn_protectedLe_trans_sub hs1
          (fun q => Nat.le_trans (hT0Init q) (rc_le_add1 _ st.res q)) hle1 hleS2
      have hle13 : LkHeapLeOn (LkProtected H0 H1 T0) H1 H3 :=
        lkHeapLeOn_protectedLe_trans_sub hs1 (fun q => by
          split
          · exact hT0Init q
          · exact Nat.le_trans (hT0Init q) (rc_le_add1 _ out q)) hle12 hle23
      by_cases hout0 : out = 0#64
      · subst hout0; rw [ite_eq_left rfl] at hs3
        wp_jnz; exact jnz_p rfl (by rw [wp_jump]; exact hOomPop rfl hle13 hs3 hm2)
      · rw [ite_eq_right hout0] at hs3 hle23 hs2Sw
        have hstepS2 := lkProtectedLe_step hsSt1 (rc_le_add1 Tinit st.res) hleS2
        have hleS3 : LkHeapLeOn (LkProtected H0 st.H Tinit) st.H H3 :=
          LkHeapLeOn.trans hstepS2.1 (LkHeapLeOn.anti
            (fun p hp => lkProtected_mono_T (rc_le_add1 Tinit out) (hstepS2.2.1 p hp)) hle23)
        have hwfInit3 : LkNormFramesWfTz H0 T0 H3 lu0 fsInit 0 0 :=
          lkNormFramesWfTz_mono_sub hsSt1 (rc_le_add1 Tinit st.res) hleS3 hT0Init
            (fun q => by
              rw [← haInit]; exact Nat.le_trans (rcAdd_le_left _ _ q) (rcAdd_le_right _ _ q))
            (fun q => Nat.le_trans (rcAdd_le_right _ _ q) (rcAdd_le_right _ _ q)) hwfSplit.1
        have hout3 : LiveLevelIn H3 out (lkLevelNormalizeLex orig) := by
          have h1 := liveLevelIn_mono_on hle23
            (fun a b ha he => ha.elim (fun h0 => Or.inl ((lkTempStateLe_rev_H0 hs2Sw).2 a b h0 he))
              (fun hR => Or.inr (TwoZoneReach.step hR he)))
            (lkProtected_of_T (rcAdd1_self_pos Tinit out)) (houtL hout0)
          dsimp only [vals, Arg.val] at h1; dsimp only [LkNormFrame.orig] at happly; rwa [← happly]
        wp_jnz; exact jnz_np hout0 <| by
          rw [wp_jump]; exact hJ5 _ m2 <| jump_apply <| hJ4 _ m2 <| jump_apply <| hJ3 _ m2 <| (hStep
            { st with
              ftop := st.ftop - (1 : BitVec 64), res := out, fWords := lkNormQuadWords fsInit,
              fTail := fTailPop, H := H3, resOrig := orig, frames := fsInit } m2
            (by simp [LkNormTzSt.work, lkNormStateWork, hoom, hhr, hfsEq, lkNormFramesWork_append,
                  lkNormFramesWork, lkNormFrameWork])
            ⟨⟨hle13, by dsimp only [LkNormTzSt.rcT, lkNormStateRc]
                        simpa [hoom, hhr, Tinit, rcList_cons, rcList_nil, rcAdd_rcAdd1_right,
                          rcAdd_zero_right] using hs3,
              hfresh, hfsInitLen, by dsimp only; omega, hfPos, hfCap, hfRawGe, hfRawLt,
              hfTailPopLen, halen, hatopLe, haPos, haCap, haRawGe, haRawLt, haTot, hplen, hptopLe,
              hpPos, hpCap, hpRawGe, hpRawLt, hpTot⟩, fun _ => ⟨⟨rfl, haInit,
              by rw [hfsEq, lkNormAllPend_append] at hpW
                 simpa [lkNormAllPend, LkNormFrame.pendSlice] using hpW,
              hwfInit3, Or.inr hhr, fun h => absurd (hhr.symm.trans h) (by decide),
              fun _ => ⟨hout3, hchainInit⟩⟩,
              ⟨fun f hf => hNb.1 f (by rw [hfsEq]; exact List.mem_append_left _ hf),
               fun h => absurd (hhr.symm.trans h) (by decide),
               fun _ => hNb.1 (.addOff k orig)
                 (by rw [hfsEq]; exact List.mem_append_right _ (List.mem_singleton_self _))⟩⟩⟩
            (sep_uh5 hm2)).2
    | maxFrame k abase pbase orig argSlice pendSlice =>
      dsimp only [LkNormFrame.words] at hmSlot ⊢
      wp_jnz; refine jnz_np (by decide) <| wp_fwd_join fun J4 hJ4 => ?_
      wp_jnz; refine jnz_np (by decide) <| wp_fwd_join fun J5 hJ5 => ?_
      wp_jnz; refine jnz_np (by decide) ?_
      wp_ld3; refine lkQuadLoad1 (a := st.fPtr + (((st.ftop - (1 : BitVec 64)) <<< (2 : Nat)) +
          (1 : BitVec 64)) * (8 : BitVec 64)) hmSlot
          (by rw [ha1, hfsInitLen]; congr 1; congr 1; omega) ?_
      wp_ld3; refine lkQuadLoad2 (a := st.fPtr + (((st.ftop - (1 : BitVec 64)) <<< (2 : Nat)) +
          (2 : BitVec 64)) * (8 : BitVec 64)) hmSlot
          (by rw [ha2, hfsInitLen]; congr 1; congr 1; omega) ?_
      wp_ld3; refine lkQuadLoad3 (a := st.fPtr + (((st.ftop - (1 : BitVec 64)) <<< (2 : Nat)) +
          (3 : BitVec 64)) * (8 : BitVec 64)) hmSlot
          (by rw [ha3, hfsInitLen]; congr 1; congr 1; omega) ?_
      exact lkNormAscentMax_le_wp (pool := pool) hMalloc hRealloc hFree hInc hDec hTag hGet hFinish
        hs1 hExtFr hRawOrig hSemOrig hNb hoom hhr hfsEq hm
        (fun _ _ _ _ _ _ _ _ _ _ _ m' h =>
          hJ5 _ m' <| jump_apply <| hJ4 _ m' <| jump_apply <| hJ3 _ m' <| jump_apply h) hStep

end NormMainHelpers

public section

/-! ## 3. Main Theorem: `lk_level_normalize_le_wp` -/

/-- Exact-RC two-zone FrameCalc WP soundness proof of `Core/Level.lean:lk_level_normalize`
(ZERO `LkBaseWorld`, ZERO `lkLevelSize < 2^60`!). -/
theorem lk_level_normalize_le_wp (Γ : Env)
    (hMalloc : Γ.Has "c0_mheap_malloc" c0MheapMallocSpec)
    (hRealloc : Γ.Has "c0_mheap_realloc" c0MheapReallocSpec)
    (hFree : Γ.Has "c0_mheap_free" c0MheapFreeSpec)
    (hInc : Γ.Has "lk_inc" lkIncSpec)
    (hDec : Γ.Has "lk_dec" lkDecExtCoreSpec)
    (hTag : Γ.Has "lk_obj_tag" lkObjTagSpec)
    (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec)
    (hCheap : Γ.Has "lk_level_is_already_norm_cheap" lkLevelIsAlreadyNormCheapSpec)
    (hGOff : Γ.Has "lk_level_get_offset" lkLevelGetOffsetSpec)
    (hGLOff : Γ.Has "lk_level_get_level_offset" lkLevelGetLevelOffsetLiveSpec)
    (hNZ : Γ.Has "lk_level_is_never_zero" lkLevelIsNeverZeroSpec)
    (hAddOff : Γ.Has "lk_level_add_offset" lkLevelAddOffsetLeSpec)
    (hMkIMaxAux : Γ.Has "lk_level_mk_imax_aux" lkLevelMkIMaxAuxLeSpec)
    (hFinish : Γ.Has "lk_level_finish_max" lkLevelFinishMaxLeSpec) :
    ∀ xs m Q X, lkLevelNormalizeLeSpec xs m Q X →
      Func.wp Γ lk_level_normalize.body xs m Q X := by
  dsimp [lk_level_normalize]
  rintro ⟨rt, pool, u0, ⟨⟩⟩ m0 Q X
    ⟨H0, H1, R0, T0, lu0, ext, F, hs1, hExtFr, hu0, hlu0Nb, hu0Prot, hm0, hQ0⟩
  unfold Func.wp lk_level_normalize_body
  refine wpCall hCheap <| lkTwoZoneExt_level_is_already_norm_cheap hm0 hu0 ?_
  cases hch : lkLevelIsAlreadyNormCheap lu0 with
  | true =>
    have hu0L := liveLevelIn_liveObjAt hu0; have hu0Ne0 := liveLevelIn_ne_zero_nm hu0
    fsimp [wpNM]; refine jnz_ne_t (by decide) <| wpCall hInc <|
      lkTwoZoneExt_inc_step hm0 hu0L fun m1 hm1 => ?_
    obtain ⟨hsInc, hleInc⟩ := lkTempStateLe_inc hs1 hu0L
    exact hQ0 u0 (H1.incAtN u0 1) m1 hleInc.to_on (by rw [ite_eq_right hu0Ne0]; exact hsInc)
      (fun _ => by rw [lkLevelNormalizeLex_of_cheap hch]; exact liveLevelIn_mono hleInc hu0) hm1
  | false =>
    fsimp [wpNM]
    refine jnz_ne_f rfl <| wpCall hMalloc <| lkTwoZoneExt_malloc hm0 fun fPtr0 m1 hfM => ?_
    rcases hfM with ⟨rfl, _, hm1⟩ | ⟨fRawCap0, hf0, _, hfSz, _, _, hfLt, hfNone, _, hm1⟩
    · fsimp [wpNM]; exact jnz_p rfl (hQ0 0#64 H1 m1 (LkHeapLeOn.refl _ H1) (by simp [hs1])
        (fun h => absurd rfl h) hm1)
    · dsimp only [vals, Arg.val] at hfSz hfNone hm1
      have hfGe : 512 ≤ fRawCap0 := by
        simpa [show ((16 : BitVec 64) * (32 : BitVec 64)).toNat = 512 by decide] using hfSz
      fsimp [wpNM]; refine jnz_np hf0 <| wpCall hMalloc <| lkTwoZoneExt_malloc (by fperm hm1 :
        (LkTwoZoneExtInv rt H1 LkPersistMap.empty (AllocMap.insert ext fPtr0 fRawCap0) ⋆
          (region fPtr0 fRawCap0 ⋆ F)) m1) fun aPtr0 m2 haM => ?_
      rcases haM with ⟨rfl, _, hm2⟩ | ⟨aRawCap0, ha0, _, haSz, _, _, haLt, haNone, _, hm2⟩
      · fsimp [wpNM]; refine jnz_p rfl <| wpCall hFree <|
          lkTwoZoneExt_free (H_heap := H1) (H_persist := LkPersistMap.empty)
            (ext := AllocMap.insert ext fPtr0 fRawCap0) (cap := fRawCap0) (F := F) hf0
          (by omega) (by simp [AllocMap.insert]) (by dsimp only [vals, Arg.val]; fperm hm2)
          fun m3 _ hm3 => ?_
        dsimp only [vals, Arg.val] at hm3; rw [allocMap_erase_insert6 hfNone] at hm3
        exact hQ0 0#64 H1 m3 (LkHeapLeOn.refl _ H1) (by simp [hs1]) (fun h => absurd rfl h) hm3
      · dsimp only [vals, Arg.val] at haSz haNone hm2
        have haGe : 128 ≤ aRawCap0 := by
          simpa [show ((16 : BitVec 64) <<< (3 : Nat)).toNat = 128 by decide] using haSz
        fsimp [wpNM]; refine jnz_np ha0 <| wpCall hMalloc <| lkTwoZoneExt_malloc (by fperm hm2 :
          (LkTwoZoneExtInv rt H1 LkPersistMap.empty
              (AllocMap.insert (AllocMap.insert ext fPtr0 fRawCap0) aPtr0 aRawCap0) ⋆
            (region aPtr0 aRawCap0 ⋆ region fPtr0 fRawCap0 ⋆ F)) m2) fun pPtr0 m3 hpM => ?_
        rcases hpM with ⟨rfl, _, hm3⟩ | ⟨pRawCap0, hp0, _, hpSz, _, _, hpLt, hpNone, _, hm3⟩
        · fsimp [wpNM]; refine jnz_p rfl <| wpCall hFree <|
            lkTwoZoneExt_free (H_heap := H1) (H_persist := LkPersistMap.empty)
              (ext := AllocMap.insert (AllocMap.insert ext fPtr0 fRawCap0) aPtr0 aRawCap0)
              (cap := aRawCap0) (F := region fPtr0 fRawCap0 ⋆ F) ha0 (by omega)
              (by simp [AllocMap.insert]) (by dsimp only [vals, Arg.val]; fperm hm3) fun m4 _ hm4 =>
            wpCall hFree <| lkTwoZoneExt_free (H_heap := H1) (H_persist := LkPersistMap.empty)
              (ext := AllocMap.insert ext fPtr0 fRawCap0) (cap := fRawCap0) (F := F) hf0 (by omega)
              (by simp [AllocMap.insert])
              (by dsimp only [vals, Arg.val] at hm4 ⊢; rw [allocMap_erase_insert6 haNone] at hm4
                  fperm hm4) fun m5 _ hm5 => ?_
          dsimp only [vals, Arg.val] at hm5; rw [allocMap_erase_insert6 hfNone] at hm5
          exact hQ0 0#64 H1 m5 (LkHeapLeOn.refl _ H1) (by simp [hs1]) (fun h => absurd rfl h) hm5
        · dsimp only [vals, Arg.val] at hpSz hpNone hm3
          have hpGe : 128 ≤ pRawCap0 := by
            simpa [show ((16 : BitVec 64) <<< (3 : Nat)).toNat = 128 by decide] using hpSz
          have hfresh0 : Alloc3Fresh ext fPtr0 aPtr0 pPtr0 := by
            have hfa : fPtr0 ≠ aPtr0 := fun h => by subst h; simp [AllocMap.insert] at haNone
            have hap : aPtr0 ≠ pPtr0 := fun h => by subst h; simp [AllocMap.insert] at hpNone
            have hfp : fPtr0 ≠ pPtr0 := fun h => by
              subst h; simp [AllocMap.insert, Ne.symm hap] at hpNone
            exact ⟨hf0, ha0, hp0, hfNone, by simpa [AllocMap.insert, Ne.symm hfa] using haNone,
              by simpa [AllocMap.insert, Ne.symm hfp, Ne.symm hap] using hpNone, hfa, hfp, hap⟩
          let ext3 := allocMap3 ext fPtr0 fRawCap0 aPtr0 aRawCap0 pPtr0 pRawCap0
          obtain ⟨bsF, hbsFLen, hm3a⟩ := region_sep_unpack (by fperm [ext3, allocMap3] hm3 :
            (region fPtr0 fRawCap0 ⋆ (LkTwoZoneExtInv rt H1 LkPersistMap.empty ext3 ⋆
              region aPtr0 aRawCap0 ⋆ region pPtr0 pRawCap0 ⋆ F)) m3)
          obtain ⟨bsA, hbsALen, hm3b⟩ := region_sep_unpack (by fperm hm3a :
            (region aPtr0 aRawCap0 ⋆ (LkTwoZoneExtInv rt H1 LkPersistMap.empty ext3 ⋆
              bytes fPtr0 bsF ⋆ region pPtr0 pRawCap0 ⋆ F)) m3)
          obtain ⟨bsP, hbsPLen, hm3c⟩ := region_sep_unpack (by fperm hm3b :
            (region pPtr0 pRawCap0 ⋆ (LkTwoZoneExtInv rt H1 LkPersistMap.empty ext3 ⋆
              bytes fPtr0 bsF ⋆ bytes aPtr0 bsA ⋆ F)) m3)
          fsimp [wpNM]; refine jnz_np hp0 <| wp_join_state (ts := T13) (α := LkNormTzSt)
            LkNormTzSt.args
            (fun st m' => lkNormTzStRawInvLe H0 H1 R0 T0 ext st ∧ st.Mem rt ext F m' ∧
              (st.oom = 0#32 → st.aWords = [] ∧ st.fWords = [] ∧ st.hasRes = 1#32 ∧
                st.res ≠ 0#64 ∧ LiveLevelIn st.H st.res (lkLevelNormalizeLex lu0)))
            (fun _ st m' ⟨hRaw, hm', hDone⟩ =>
              lkNormExit_le_wp hFree hDec hs1 hExtFr hRaw hm' hDone hQ0) fun Jexit hJexit => ?_
          let stInit : LkNormTzSt :=
            { fcap := 16#64, fPtr := fPtr0, ftop := 0#64, acap := 16#64, aPtr := aPtr0,
              atop := 0#64, pcap := 16#64, pPtr := pPtr0, ptop := 0#64, cur := u0, res := 0#64,
              hasRes := 0#32, oom := 0#32, fRawCap := fRawCap0, aRawCap := aRawCap0,
              pRawCap := pRawCap0, fWords := [], aWords := [], pWords := [], fTail := bsF,
              aTail := bsA, pTail := bsP, H := H1, curLvl := lu0, resOrig := lu0, frames := [] }
          refine wp_while_record (ts := T13) (α := LkNormTzSt) LkNormTzSt.args LkNormTzSt.work
            (fun st => lkNormTzStInvLe H0 H1 R0 T0 ext lu0 st) (fun st => st.Mem rt ext F) emp
            (fun _ hL => hL stInit m3
              ⟨⟨LkHeapLeOn.refl _ H1,
                  by dsimp only [LkNormTzSt.rcT, lkNormStateRc, stInit]
                     simpa [rcList_nil, lkNormQuadsRc_nil, rcAdd_zero_right] using hs1,
                  hfresh0, rfl, by simp [stInit], by simp [stInit], by simp [stInit],
                  hfGe, by dsimp only [stInit]; omega, by simp [stInit, hbsFLen],
                  rfl, by simp [stInit], by simp [stInit], by simp [stInit],
                  haGe, by dsimp only [stInit]; omega, by simp [stInit, hbsALen],
                  rfl, by simp [stInit], by simp [stInit], by simp [stInit],
                  hpGe, by dsimp only [stInit]; omega, by simp [stInit, hbsPLen]⟩,
                fun _ => ⟨⟨rfl, rfl, rfl, trivial, Or.inl rfl,
                  fun _ => ⟨hu0, hu0Prot, ⟨rfl, Nat.le_refl _⟩⟩,
                  fun h => by simp [stInit] at h⟩,
                  ⟨fun _ h => by simp [stInit] at h,
                   fun _ => hlu0Nb, fun h => by simp [stInit] at h⟩⟩⟩
              (by rw [sep_emp]; dsimp only [LkNormTzSt.Mem, stInit]
                  simp only [bytes64, List.flatMap_nil, List.nil_append]; fperm [ext3] hm3c))
            fun Jloop st m' ⟨hRaw, hSem0⟩ hm' ih => ?_
          rw [sep_emp] at hm'; rw [Blocks.get_here]; dsimp only [LkNormTzSt.args] at ⊢
          by_cases hoom : st.oom = 0#32
          · obtain ⟨hSem, hNb⟩ := hSem0 hoom
            wp_jnz; refine jnz_p hoom <| wp_fwd_join fun Jcont hJcont => ?_
            have hStep : ∀ (st' : LkNormTzSt) m'', st'.work < st.work →
              lkNormTzStInvLe H0 H1 R0 T0 ext lu0 st' →
                st'.Mem rt ext F m'' → Jloop st'.args m'' ∧ Jcont st'.args m'' :=
              fun st' m'' hlt hI' hm'' =>
              ⟨ih st' m'' hlt hI' (by rw [sep_emp]; exact hm''),
                hJcont st'.args m'' (ih st' m'' hlt hI' (by rw [sep_emp]; exact hm''))⟩
            rcases hSem.2.2.2.2.1 with hhr | hhr
            · wp_jnz; exact jnz_p hhr (lkNormDescent_le_wp (pool := pool) hRealloc hInc hTag hGet
                hCheap hGOff hGLOff hNZ hRaw hSem hNb hoom hhr hm' hStep)
            · wp_jnz; exact jnz_np (by rw [hhr]; decide) (lkNormAscent_le_wp (pool := pool)
                hMalloc hRealloc hFree hInc hDec hTag hGet hAddOff hMkIMaxAux hFinish hs1 hExtFr
                hRaw hSem hNb hoom hhr hm'
                (fun st' m'' hr' hm'' hd' => hJexit st' m'' ⟨hr', hm'', hd'⟩) hStep)
          · clear ih; wp_jnz
            exact jnz_np hoom (hJexit st m' ⟨hRaw, hm', fun h => absurd h hoom⟩)

end

/-! ## 4. `#assert_std3` Axiom Hygiene Guards (100% Direct Public Coverage) -/

#assert_std3 lkLevelNormalizeLeSpec
#assert_std3 lkLevelNormalizeLeSpec_xfree
#assert_std3 lk_level_normalize_le_wp

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeLvlNorm
