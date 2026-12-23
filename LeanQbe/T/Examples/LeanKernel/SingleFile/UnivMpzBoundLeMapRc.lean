/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicUnifiedWpBase
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicUnifiedWpMapRc
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeBase
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpMaps
import LeanQbe.T.Examples.LeanKernel.Runtime.ProofsContainers
import LeanQbe.T.Std.Alloc.Growable.Proofs.MultiHeapLib
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.Loop
import LeanQbe.T.Logic.FrameCalc.Std.Join
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.WPLemmas
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Wave-D Exact-`sfMapSlotRc` `lk_expr_map_rehash` & `lk_expr_map_insert` WPs
(`SingleFile/UnivTcCicUnifiedWpMapRc`)

Architecture-free (`0` ISA imports, `0` `@[extern]`, `0` `unsafe`, `0` `maxHeartbeats`, `<= std3`,
`#assert_std3` on 100% of public declarations, `0` `sorry`) exact refcount-multiset-preserving
FrameCalc WPs for the REAL compiled `lk_expr_map_rehash.body` and `lk_expr_map_insert.body`
(from the same 801-fn `sfLowerCompiledMod` — ZERO mocks, ZERO externs!):

1. **`lkExprMapRehashRcSpec` & `lk_expr_map_rehash_rc_wp`**: strengthens `lkExprMapRehashSpec`
   under `SfMapState01 es` with exact refcount-bag conservation
   `∀ q, sfMapSlotRc newEs q = if entries = 0#64 then 0 else sfMapSlotRc es q` across rehashes.
2. **`lkExprMapInsertRcLiveSpec` & `lk_expr_map_insert_rc_live_wp`**: exact-RC live WP for
   `lk_expr_map_insert.body` using `lkExprMapRehashRcSpec` and parametric `SDec`, enabling
   unconditional `LkRcAcc` preservation on rehash, empty-slot insert, and overwrite+`lk_dec` with
   ZERO `SfMapEvictSafe`!
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeMapRc

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Index64 LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Spec.Slab
open LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap LeanQbe.T.Std.Alloc.Growable.Proofs.MultiHeap
open LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.Spec
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsContainers
open LeanQbe.T.Examples.LeanKernel.Core.Expr
open LeanQbe.T.Examples.LeanKernel.Core.ExprMap
open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Core.ProofsData
open LeanQbe.T.Examples.LeanKernel.Core.ProofsTwoZone
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgReplace
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgCommon
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgExprEq2Base
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgExprEq2
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgExprHelpers
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgExprMap
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgExprMap2
open LeanQbe.T.Examples.LeanKernel.TypeChecker.Spec
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineProofs
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpState
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivHeapDen
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicRuntimeWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicRuntimeWpCore
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpBridges
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpMaps
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicUnifiedWpBase
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpFullCic (lkMDataDepth)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcWhnfDeepWpBase (LkHeapNoDanglingH)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcWhnfDeepWpInstBase (LkHeapMpzBoundWf)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicUnifiedWpExprEq
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicUnifiedWpMapRc
  (lkExprMapRehashRcSpec lkExprMapRehashRcSpec_mono lkExprPsetRehashRcSpec
   lkExprPsetInsStateRcOk)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeBase
open scoped LeanQbe.T.FC

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivMpzBoundLeMapRc leaked arch imports: {arch.toList}"

private theorem bv64_add1_mr {a : BitVec 64} (h : a.toNat + 1 < 2 ^ 64) :
    (a + 1#64).toNat = a.toNat + 1 := by
  rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl, Nat.mod_eq_of_lt h]

private theorem bv64_mul24_mr (idx : BitVec 64) (h : idx.toNat < 2 ^ 59) :
    BitVec.ofNat 64 (idx.toNat * 24) = idx * 24#64 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_mul, BitVec.toNat_ofNat, show (24#64 : BitVec 64).toNat = 24 from rfl,
    Nat.mod_eq_of_lt (by omega)]

private theorem bv64_and_sub1_lt_mr (x cap : BitVec 64) (hcap : cap ≠ 0#64) :
    (x &&& (cap - 1#64)).toNat < cap.toNat := by
  have hpos : 0 < cap.toNat := Nat.pos_of_ne_zero fun h0 => hcap (BitVec.eq_of_toNat_eq h0)
  have hsub : (cap - 1#64).toNat = cap.toNat - 1 := by
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; change 1 ≤ cap.toNat; omega),
      show (1#64 : BitVec 64).toNat = 1 from rfl]
  rw [BitVec.toNat_and, hsub]; exact Nat.lt_of_le_of_lt Nat.and_le_right (by omega)

private theorem sep_eq_unpack_mr {P F : Mem 64 → Prop} {mR m : Mem 64}
    (h1 : P mR) (h2 : (F ⋆ Eq mR) m) : (F ⋆ P) m := by
  have h2' : (Eq mR ⋆ F) m := by fperm h2
  have h3 : (P ⋆ F) m := sep_mono (fun _ h => by subst h; exact h1) h2'
  fperm h3

private theorem cell64_eq_mr {p v1 v2 : BitVec 64} {F1 F2 : Mem 64 → Prop} {m : Mem 64}
    (h1 : (cell64 p v1 ⋆ F1) m) (h2 : (cell64 p v2 ⋆ F2) m) : v1 = v2 :=
  Option.some.inj ((loadVal_cell64 h1).symm.trans (loadVal_cell64 h2))

private theorem allocMap_live_new_mr {live : AllocMap} {entries ne : BitVec 64}
    {oldCap newCap : Nat} (hnone : live ne = none)
    (hold : entries ≠ 0#64 → live entries = some oldCap) :
    (if entries = 0#64 then AllocMap.insert live ne newCap
     else (AllocMap.insert live ne newCap).erase entries) ne = some newCap := by
  by_cases he0 : entries = 0#64
  · rw [ite_eq_left he0]; simp [AllocMap.insert]
  · rw [ite_eq_right he0]
    have hne : ne ≠ entries := fun h => by
      subst h; have := hold he0; rw [hnone] at this; cases this
    simp [AllocMap.erase, AllocMap.insert, hne]

private theorem wp_pset_ternary_mr {Γ : Env} {t : Ty} {rs : List Ty} {Q : Post rs} {X : XPost}
    {m : Mem 64} {body : Tup Val [t] → Expr Val Cont rs}
    {entry : Tup Cont [[t]] → Expr Val Cont rs} (v : Val t)
    (hBody : wp Γ Q X (body (v, ())) m)
    (hEntry : ∀ J : Cont [t], (∀ x m', m' = m ∧ x = v → J (x, ()) m') →
      wp Γ Q X (entry (J, ())) m) :
    wp Γ Q X (.group (sig := [[t]]) (fun _ => .cons body .nil) entry) m :=
  wp_join_state1 (t := t) (α := Val t) (fun x => x) (fun x m' => m' = m ∧ x = v)
    (fun _ _ _ ⟨rfl, rfl⟩ => hBody) hEntry

private theorem lkHeapObjsMem_split_sub_mr {H H_real : LkHeapMap}
    (hsub : ∀ p o, H p = some o → H_real p = some o) :
    ∀ (addrs : List (BitVec 64)) (F : Mem 64 → Prop) (m : Mem 64),
      (lkHeapObjsMem H_real addrs ⋆ F) m →
      (lkHeapObjsMem H (addrs.filter fun p => (H p).isSome) ⋆
        (lkHeapObjsMem H_real (addrs.filter fun p => (H p).isNone) ⋆ F)) m
  | [], F, m, hm => by
    simp only [List.filter_nil, lkHeapObjsMem] at hm ⊢
    rw [emp_sep] at hm ⊢; rw [emp_sep]; exact hm
  | p :: ps, F, m, hm => by
    cases hRp : H_real p with
    | none =>
      unfold lkHeapObjsMem at hm; rw [hRp] at hm
      obtain ⟨_, _, _, _, h1, _⟩ := sep_iff.mp hm
      obtain ⟨_, _, _, _, hF, _⟩ := sep_iff.mp h1; exact False.elim hF
    | some oR =>
      unfold lkHeapObjsMem at hm; rw [hRp] at hm
      have ih := lkHeapObjsMem_split_sub_mr hsub ps (oR.atPtr p ⋆ F) m (by fperm hm)
      cases hHp : H p with
      | none =>
        simp only [List.filter_cons, hHp, Option.isSome_none, Option.isNone_none,
          Bool.false_eq_true, ↓reduceIte, lkHeapObjsMem]
        rw [hRp]; fperm ih
      | some o =>
        have hEq : o = oR := Option.some.inj ((hsub p o hHp).symm.trans hRp)
        subst hEq
        simp only [List.filter_cons, hHp, Option.isSome_some, Option.isNone_some,
          Bool.false_eq_true, ↓reduceIte, lkHeapObjsMem]
        fperm ih

public section

/-- Reachable-strict / global-inclusive tracked-heap well-formedness for `ExprMap` / `PSet`
compiled WPs: physical heap `H` carries all allocations, while `TwoZoneEdge`-closed subheap
`H_sub ⊆ H` carries strict `LkHeapMpzBoundWf H_sub` covering every live expression in the map! -/
@[expose] def LkMapHeapRcWfLe (M : Nat) (live : AllocMap) (H_sub H : LkHeapMap)
    (addrs : List (BitVec 64)) : Prop :=
  addrs.Nodup ∧ (∀ p, (∃ o, H p = some o) ↔ p ∈ addrs) ∧
  (∀ p o, H_sub p = some o → H p = some o) ∧
  LkHeapTcWf M H_sub ∧
  ∀ p o, H p = some o →
    p ≠ 0#64 ∧ isTaggedScalar p = false ∧ p.toNat % 16 = 0 ∧ o.hdr.rc ≠ 0#32 ∧
    live p = some o.cap ∧ o.pay.Wf o.hdr o.cap ∧ LkObjCsSzWf o ∧
    (∀ mpD lcap, o.pay.mpzBuf? = some (mpD, lcap) →
      mpD ≠ 0#64 ∧ mpD ≠ p ∧ live mpD = some lcap)

end

private theorem lkMapHeapRcWfLe_lkHeapWf {M live H_sub H addrs}
    (h : LkMapHeapRcWfLe M live H_sub H addrs) : LkHeapWf H :=
  fun p o ho => ⟨(h.2.2.2.2 p o ho).1, (h.2.2.2.2 p o ho).2.1⟩

private theorem lkMapHeapRcWfLe_lkHeapWf_sub {M live H_sub H addrs}
    (h : LkMapHeapRcWfLe M live H_sub H addrs) : LkHeapWf H_sub :=
  fun p o ho => lkMapHeapRcWfLe_lkHeapWf h p o (h.2.2.1 p o ho)

private theorem lkMapHeapRcWfLe_to_liveHeapInv {M rt regs live rm H_sub H addrs F m}
    (hwf : LkMapHeapRcWfLe M live H_sub H addrs)
    (hm : (MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ lkHeapObjsMem H addrs ⋆ F) m) :
    LkLiveHeapInv rt H m :=
  lkLiveHeapInv_of_core (sep_mono (fun _ hc =>
    ⟨regs, live, rm, addrs, hwf.1, hwf.2.1, hwf.2.2.2.2, hc⟩)
    (by fperm hm : ((MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ lkHeapObjsMem H addrs) ⋆ F) m))

private theorem lkMapHeapRcWfLe_sub_le {M live H_sub H addrs}
    (hwf : LkMapHeapRcWfLe M live H_sub H addrs) : H_sub ⊆_heap H :=
  fun p o _ hp => ⟨o, hwf.2.2.1 p o hp, rfl, rfl, rfl, rfl⟩

private theorem lkMapHeapRcWfLe_insert_buf {M live H_sub H addrs}
    (hwf : LkMapHeapRcWfLe M live H_sub H addrs) {b : BitVec 64} {c : Nat} (hnone : live b = none) :
    LkMapHeapRcWfLe M (live.insert b c) H_sub H addrs := by
  refine ⟨hwf.1, hwf.2.1, hwf.2.2.1, hwf.2.2.2.1, fun p o ho => ?_⟩
  have w := hwf.2.2.2.2 p o ho
  have hpb : p ≠ b := fun heq => by subst heq; rw [hnone] at w; cases w.2.2.2.2.1
  refine ⟨w.1, w.2.1, w.2.2.1, w.2.2.2.1, by simp [AllocMap.insert, hpb, w.2.2.2.2.1],
    w.2.2.2.2.2.1, w.2.2.2.2.2.2.1, fun md lc hmp => ?_⟩
  have wm := w.2.2.2.2.2.2.2 md lc hmp
  have hmdb : md ≠ b := fun heq => by subst heq; rw [hnone] at wm; cases wm.2.2
  exact ⟨wm.1, wm.2.1, by simp [AllocMap.insert, hmdb, wm.2.2]⟩

private theorem lkMapHeapRcWfLe_erase_buf {M live H_sub H addrs}
    (hwf : LkMapHeapRcWfLe M live H_sub H addrs) {b : BitVec 64} (hb : LkBufDisjH H b) :
    LkMapHeapRcWfLe M (live.erase b) H_sub H addrs := by
  refine ⟨hwf.1, hwf.2.1, hwf.2.2.1, hwf.2.2.2.1, fun p o ho => ?_⟩
  have w := hwf.2.2.2.2 p o ho
  by_cases hb0 : b = 0#64
  · subst hb0
    exact ⟨w.1, w.2.1, w.2.2.1, w.2.2.2.1, by simp [AllocMap.erase, w.1, w.2.2.2.2.1],
      w.2.2.2.2.2.1, w.2.2.2.2.2.2.1, fun md lc hmp =>
        let wm := w.2.2.2.2.2.2.2 md lc hmp
        ⟨wm.1, wm.2.1, by simp [AllocMap.erase, wm.1, wm.2.2]⟩⟩
  · obtain ⟨hHb, hMp⟩ := hb hb0
    have hpb : p ≠ b := fun heq => by rw [heq, hHb] at ho; cases ho
    refine ⟨w.1, w.2.1, w.2.2.1, w.2.2.2.1, by simp [AllocMap.erase, hpb, w.2.2.2.2.1],
      w.2.2.2.2.2.1, w.2.2.2.2.2.2.1, fun md lc hmp => ?_⟩
    have wm := w.2.2.2.2.2.2.2 md lc hmp
    have hmdb : md ≠ b := fun heq => by subst heq; exact hMp p o ho lc hmp
    exact ⟨wm.1, wm.2.1, by simp [AllocMap.erase, hmdb, wm.2.2]⟩

private theorem lkMapHeapRcWfLe_to_exprEqv {M : Nat} {rt pool a b : BitVec 64} {ea eb : LkExpr}
    {regs : List RegionEntry} {live : AllocMap} {H_sub H : LkHeapMap} {addrs : List (BitVec 64)}
    {R : Mem 64 → Prop} {mR m1 : Mem 64} {Q : Post [i32]} {X : XPost}
    (hwf : LkMapHeapRcWfLe M live H_sub H addrs)
    (hm1 : (MultiHeapInv rt regs live ⋆ Eq mR) m1)
    (hmR : (lkHeapObjsMem H addrs ⋆ R) mR)
    (ha : LiveExprIn H_sub a ea) (hb : LiveExprIn H_sub b eb)
    (hQ : ∀ res regs' m', SameRegionsGeom regs regs' → (MultiHeapInv rt regs' live ⋆ Eq mR) m' →
      (res = (if ea.eqv eb then 1#32 else 0#32) ∨ res = 2#32) → Q (res, ()) m') :
    lkExprEqvHeapSpec (rt, pool, a, b, ()) m1 Q X := by
  have hsub := hwf.2.2.1
  have hdomSub : ∀ p, (∃ o, H_sub p = some o) ↔ p ∈ addrs.filter (fun q => (H_sub q).isSome) := by
    intro p; rw [List.mem_filter]
    constructor
    · rintro ⟨o, ho⟩; exact ⟨(hwf.2.1 p).mp ⟨o, hsub p o ho⟩, by simp [ho]⟩
    · rintro ⟨_, hs⟩; cases hp : H_sub p with
      | none => simp [hp] at hs
      | some o => exact ⟨o, rfl⟩
  exact ⟨M, H_sub, addrs.filter (fun q => (H_sub q).isSome),
    lkHeapObjsMem H (addrs.filter fun q => (H_sub q).isNone) ⋆ R,
    ea, eb, regs, live, mR, hwf.1.filter _, hdomSub,
    lkMapHeapRcWfLe_lkHeapWf_sub hwf,
    fun p o ho => (hwf.2.2.2.2 p o (hsub p o ho)).2.2.2.2.2.1,
    hwf.2.2.2.1, hm1, lkHeapObjsMem_split_sub_mr hsub addrs R mR hmR, ha, hb, hQ⟩

/-! ## 2. Exact-`sfMapSlotRc` `lk_expr_map_insert` Live WP (`lk_expr_map_insert_rc_le_wp`) -/

public section

/-- Post-rehash contract for `lk_expr_map_insert` using `LkMapHeapRcWf` (ZERO
`LkNoNonMissingSyntaxMData`!). -/
@[expose] def lkExprMapInsertAfterRcLeSpec (SDec : Spec [i64, i64] [i32])
    (rt _pool p key val : BitVec 64) (m : Mem 64) (Q : Post [i32]) : Prop :=
  ∃ (M : Nat) (H_sub H : LkHeapMap) (keyOf : BitVec 64 → LkExpr) (kExpr : LkExpr)
    (regs : List RegionEntry) (live : AllocMap) (rm : LkRtMeta) (addrs : List (BitVec 64))
    (entries cap len : BitVec 64) (es : List LkExprMapEntryVal) (allocCap : Nat)
    (R : Mem 64 → Prop) (mR : Mem 64),
    LkMapHeapRcWfLe M live H_sub H addrs ∧ cap ≠ 0#64 ∧ entries ≠ 0#64 ∧ es.length = cap.toNat ∧
    cap.toNat < 2 ^ 59 ∧ (MultiHeapInv rt regs live ⋆ Eq mR) m ∧
    (lkRtMetaMem rt rm ⋆ lkHeapObjsMem H addrs ⋆
     lkExprMapHdrMem p entries cap len ⋆ lkExprMapBufFoot entries cap es allocCap ⋆ R) mR ∧
    LiveExprIn H_sub key kExpr ∧
    (∀ e ∈ es, e.state ≠ 0#32 → e.keyHash = lkDataHash kExpr.data →
      LiveExprIn H_sub e.key (keyOf e.key)) ∧
    (∀ regs' m', SameRegionsGeom regs regs' → (MultiHeapInv rt regs' live ⋆ Eq mR) m' →
      Q (2#32, ()) m') ∧
    (∀ (dst : Nat) (hdst : dst < es.length) regs' m1,
      (es[dst]'hdst).state = 0#32 → SameRegionsGeom regs regs' →
      (MultiHeapInv rt regs' live ⋆ Eq mR) m1 →
      lkCps lkIncSpec (key, ()) (fun () m2 =>
        ∃ R2 : Mem 64 → Prop,
          (lkExprMapHdrMem p entries cap len ⋆ lkExprMapBufFoot entries cap es allocCap ⋆ R2) m2 ∧
          lkCps lkIncSpec (val, ()) (fun () m3 =>
            ∃ R3 : Mem 64 → Prop,
              (lkExprMapHdrMem p entries cap len ⋆
               lkExprMapBufFoot entries cap es allocCap ⋆ R3) m3 ∧
              ∀ m4, (lkExprMapHdrMem p entries cap (len + 1#64) ⋆
                lkExprMapBufFoot entries cap
                  (es.set dst ⟨key, val, lkDataHash kExpr.data, 1#32⟩) allocCap ⋆ R3) m4 →
                Q (1#32, ()) m4) m2) m1) ∧
    (∀ (dst : Nat) (hdst : dst < es.length) regs' m1,
      let ent := es[dst]'hdst
      ent.state ≠ 0#32 → ent.keyHash = lkDataHash kExpr.data →
      (keyOf ent.key).eqv kExpr = true → SameRegionsGeom regs regs' →
      (MultiHeapInv rt regs' live ⋆ Eq mR) m1 →
      lkCps lkIncSpec (val, ()) (fun () m2 =>
        ∃ R2 : Mem 64 → Prop,
          (lkExprMapHdrMem p entries cap len ⋆ lkExprMapBufFoot entries cap es allocCap ⋆ R2) m2 ∧
          ∀ m3, (lkExprMapHdrMem p entries cap len ⋆
            lkExprMapBufFoot entries cap (es.set dst { ent with val := val }) allocCap ⋆ R2) m3 →
            lkCps SDec (rt, ent.val, ()) (fun _ m4 => Q (0#32, ()) m4) m3) m1)

/-- Exact-RC relational tracked-heap WP spec for `lk_expr_map_insert(rt, pool, m, key, val)`
using `lkExprMapRehashRcSpec` + `LkMapHeapRcWf` (ZERO `LkNoNonMissingSyntaxMData`!). -/
@[expose] def lkExprMapInsertRcLeSpec (SDec : Spec [i64, i64] [i32]) :
    Spec [i64, i64, i64, i64, i64] [i32] :=
  fun (rt, pool, p, key, val, ()) m Q _ =>
    ∃ (entries cap len : BitVec 64) (R0 : Mem 64 → Prop),
      (lkExprMapHdrMem p entries cap len ⋆ R0) m ∧
      if cap = 0#64 then
        lkCps lkExprMapRehashRcSpec (rt, p, 16#64, ()) (fun (ok, ()) m1 =>
          if ok = 0#64 then Q (2#32, ()) m1
          else lkExprMapInsertAfterRcLeSpec SDec rt pool p key val m1 Q) m
      else if cap.ult ((len + 1#64) * 2#64) = true then
        lkCps lkExprMapRehashRcSpec (rt, p, cap <<< (1#64 : BitVec 64), ()) (fun (ok, ()) m1 =>
          if ok = 0#64 then Q (2#32, ()) m1
          else lkExprMapInsertAfterRcLeSpec SDec rt pool p key val m1 Q) m
      else lkExprMapInsertAfterRcLeSpec SDec rt pool p key val m Q

theorem lk_expr_map_insert_rc_le_wp (Γ : Env)
    (SDec : Spec [i64, i64] [i32]) (hDecM : SpecMono SDec)
    (hRehash : Γ.Has "lk_expr_map_rehash" lkExprMapRehashRcSpec)
    (hExprHash : Γ.Has "lk_expr_hash" lkExprHashSpec)
    (hHashU64 : Γ.Has "lk_hash_u64" Runtime.ProofsContainers.lkHashU64Spec)
    (hEqv : Γ.Has "lk_expr_eqv" lkExprEqvHeapSpec)
    (hInc : Γ.Has "lk_inc" lkIncSpec) (hDec : Γ.Has "lk_dec" SDec) :
    ∀ xs m Q X, lkExprMapInsertRcLeSpec SDec xs m Q X →
      Func.wp Γ lk_expr_map_insert.body xs m Q X := by
  rintro ⟨rt, pool, p, key, val, ⟨⟩⟩ m0 Q X ⟨entries0, cap0, len0, R0, hm0, hbr0⟩
  dsimp only [Func.wp, lk_expr_map_insert, lk_expr_map_insert_body]
  have hm0Hdr : (cell64 p entries0 ⋆ cell64 (p + 8#64) cap0 ⋆ cell64 (p + 16#64) len0 ⋆ R0) m0 := by
    unfold lkExprMapHdrMem at hm0; fperm hm0
  sym => fsteps_nogrp; ftactic =>
  refine wp_join_state1 (t := i64) (α := BitVec 64) (fun c => c)
    (fun capJ m1 => (∃ Rcap : Mem 64 → Prop, (cell64 (p + 8#64) capJ ⋆ Rcap) m1) ∧
      lkExprMapInsertAfterRcLeSpec SDec rt pool p key val m1 Q)
    (fun _ capJ m1 ⟨⟨Rcap, hcapCell⟩, hAfter⟩ => ?_) (fun Jmain hJmain => ?_)
  · rcases hAfter with ⟨M, H_sub, H, keyOf, kExpr, regs, live, rm, addrs, entries, cap, len, es,
    allocCap,
      R, mR, hwf, hcap0, hent0, hesLen, hcapLt, hm1, hmRFull, hKeyLive, hSlotKeys, hOom,
      hInsEmpty, hInsUpd⟩
    have hmUnp : (MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ lkHeapObjsMem H addrs ⋆
        lkExprMapHdrMem p entries cap len ⋆ lkExprMapBufFoot entries cap es allocCap ⋆ R) m1 := by
      have h := sep_eq_unpack_mr hmRFull hm1; fperm h
    have hm1Hdr : (cell64 p entries ⋆ cell64 (p + 8#64) cap ⋆ cell64 (p + 16#64) len ⋆
        (lkExprMapBufFoot entries cap es allocCap ⋆ R ⋆ MultiHeapInv rt regs live ⋆
         lkRtMetaMem rt rm ⋆ lkHeapObjsMem H addrs)) m1 := by
      unfold lkExprMapHdrMem at hmUnp; fperm hmUnp
    have hcapEq : capJ = cap := cell64_eq_mr hcapCell (by fperm hm1Hdr); subst capJ
    let kh := lkDataHash kExpr.data
    have hInv1 : LkLiveHeapInv rt H m1 :=
      lkMapHeapRcWfLe_to_liveHeapInv hwf (by fperm hmUnp)
    clear hm0 hm0Hdr hbr0 hcapCell hmUnp; sym => fsteps_nogrp; ftactic =>
    apply wp_call_of_spec; refine hExprHash _ _ _ _ ?_; dsimp only [vals, Arg.val]
    refine liveExprIn_to_exprHash hInv1 (liveExprIn_mono (lkMapHeapRcWfLe_sub_le hwf) hKeyLive)
      ?_; sym => fsteps_nogrp; ftactic =>
    apply wp_call_of_spec; refine hHashU64 _ _ _ _ ?_
    dsimp only [Runtime.ProofsContainers.lkHashU64Spec, vals, Arg.val]
    clear hm1Hdr hInv1; sym => fsteps_nogrp; ftactic =>
    refine wp_while_record_mem (ts := [i64, i64]) (α := BitVec 64 × BitVec 64 × List RegionEntry)
      (fun s => (s.1, s.2.1, ())) (fun s => cap.toNat - s.2.1.toNat)
      (fun s m2 => s.2.1.toNat ≤ cap.toNat ∧ s.1.toNat < cap.toNat ∧
        SameRegionsGeom regs s.2.2 ∧ (MultiHeapInv rt s.2.2 live ⋆ Eq mR) m2)
      (fun _ hL => hL (Runtime.ProofsContainers.lkHashU64 (kh.setWidth 64) &&& (cap - 1#64),
        0#64, regs) m1
        ⟨Nat.zero_le _, bv64_and_sub1_lt_mr _ _ hcap0, SameRegionsGeom.refl regs, hm1⟩) ?_
    rintro L ⟨idx, step, regsC⟩ m2 ⟨hsle, hilt, hgeomC, hm2⟩ ih
    dsimp only [Blocks.get] at hsle hilt hgeomC hm2 ⊢
    by_cases hslt : step.toNat < cap.toNat
    · have hult : step.ult cap = true := by simp [BitVec.ult, hslt]
      have hidxB : idx.toNat < es.length := by omega
      have hstep1 := bv64_add1_mr (a := step) (by omega)
      let ent := es[idx.toNat]'hidxB
      let tailR := region (entries + BitVec.ofNat 64 (cap.toNat * 24)) (allocCap - cap.toNat * 24)
      have hm2Buf : (lkExprMapEntriesMem entries es ⋆
          (lkExprMapHdrMem p entries cap len ⋆ tailR ⋆ R ⋆ MultiHeapInv rt regsC live ⋆
           lkRtMetaMem rt rm ⋆ lkHeapObjsMem H addrs)) m2 := by
        have h1 := sep_eq_unpack_mr hmRFull hm2
        unfold lkExprMapBufFoot at h1; rw [ite_eq_right hent0] at h1; dsimp only [tailR]; fperm h1
      obtain ⟨R', hslot, _⟩ := lkExprMapEntriesMem_focus_frame (m := m2) hidxB hm2Buf
      rw [bv64_mul24_mr idx (by omega)] at hslot; unfold LkExprMapEntryVal.atPtr at hslot
      by_cases hst0 : ent.state = 0#32
      · clear ih hm2Buf
        sym => fsteps_nogrp; ftactic =>
        clear hslot
        refine wp_call_m hInc lkIncSpec_mono (hInsEmpty idx.toNat hidxB regsC m2 hst0 hgeomC hm2)
          fun () m3 ⟨R3, hm3, hIncVal⟩ => ?_
        refine wp_call_m hInc lkIncSpec_mono hIncVal fun () m4 ⟨R4, hm4, hFin⟩ => ?_
        have hm4Buf : (lkExprMapEntriesMem entries es ⋆
            (cell64 p entries ⋆ cell64 (p + 8#64) cap ⋆ cell64 (p + 16#64) len ⋆
             tailR ⋆ R4)) m4 := by
          unfold lkExprMapHdrMem lkExprMapBufFoot at hm4
          rw [ite_eq_right hent0] at hm4; dsimp only [tailR]; fperm hm4
        obtain ⟨R4', hslot4, hClose4⟩ := lkExprMapEntriesMem_focus_frame (m := m4) hidxB hm4Buf
        rw [bv64_mul24_mr idx (by omega)] at hslot4 hClose4
        unfold LkExprMapEntryVal.atPtr at hslot4
        clear hm4 hm4Buf hm3; sym => fsteps; tactic =>
          rename_i hm5
          have hm5' := hClose4 (cell64 p entries ⋆ cell64 (p + 8#64) cap ⋆
            cell64 (p + 16#64) (len + 1#64) ⋆ tailR ⋆ R4) ⟨key, val, kh, 1#32⟩ _
            (by unfold LkExprMapEntryVal.atPtr; fperm hm5)
          apply hFin; unfold lkExprMapHdrMem lkExprMapBufFoot; rw [ite_eq_right hent0]
          dsimp only [tailR] at hm5'; fperm hm5'
      · have hnext : ∀ (regsN : List RegionEntry) (mN : Mem 64), SameRegionsGeom regs regsN →
            (MultiHeapInv rt regsN live ⋆ Eq mR) mN →
            L (((idx + 1#64) &&& (cap - 1#64)), step + 1#64, ()) mN := fun regsN mN hgN hmN =>
          ih (((idx + 1#64) &&& (cap - 1#64)), step + 1#64, regsN) mN (by dsimp only; omega)
            ⟨by dsimp only; omega, bv64_and_sub1_lt_mr _ _ hcap0, hgN, hmN⟩
        clear ih hm2Buf; sym => fsteps_nogrp; ftactic =>
        refine wp_join_group
          (fun _ mN => ∃ regsN, SameRegionsGeom regs regsN ∧
            (MultiHeapInv rt regsN live ⋆ Eq mR) mN)
          (fun _ _ mN ⟨regsN, hgN, hmN⟩ => by
            dsimp only [Blocks.get]; have hS := hnext regsN mN hgN hmN
            sym => fsteps; tactic => exact hS)
          (fun JN hJN => ?_)
        by_cases hkh : ent.keyHash = kh
        · have hEntLive := hSlotKeys ent (List.getElem_mem hidxB) hst0 hkh
          sym => fsteps_nogrp; ftactic =>
          refine wp_join_state1 (t := i32) (α := BitVec 32 × List RegionEntry) (fun s => s.1)
            (fun s mM => SameRegionsGeom regs s.2 ∧ (MultiHeapInv rt s.2 live ⋆ Eq mR) mM ∧
              (s.1 ≠ 0#32 → (keyOf ent.key).eqv kExpr = true))
            (fun _ ⟨matched, regsM⟩ mM ⟨hgeomM, hmM, hmatch⟩ => ?_) (fun Jm hJm => ?_)
          · by_cases hm0' : matched = 0#32
            · subst hm0'; sym => fsteps; tactic => exact ⟨regsM, hgeomM, hmM⟩
            · clear hslot; sym => fsteps_nogrp; ftactic =>
              refine wp_call_m hInc lkIncSpec_mono
                (hInsUpd idx.toNat hidxB regsM mM hst0 hkh (hmatch hm0') hgeomM hmM)
                fun () m3 ⟨R3, hm3, hDecCont⟩ => ?_
              have hm3Buf : (lkExprMapEntriesMem entries es ⋆
                  (lkExprMapHdrMem p entries cap len ⋆ tailR ⋆ R3)) m3 := by
                unfold lkExprMapBufFoot at hm3
                rw [ite_eq_right hent0] at hm3; dsimp only [tailR]; fperm hm3
              obtain ⟨R3', hslot3, hClose3⟩ :=
                lkExprMapEntriesMem_focus_frame (m := m3) hidxB hm3Buf
              rw [bv64_mul24_mr idx (by omega)] at hslot3 hClose3
              unfold LkExprMapEntryVal.atPtr at hslot3; clear hm3 hm3Buf
              sym => fsteps_nogrp; ftactic =>
              rename_i m4 hm4
              have hm4' := hClose3 (lkExprMapHdrMem p entries cap len ⋆ tailR ⋆ R3)
                { ent with val := val } m4 (by unfold LkExprMapEntryVal.atPtr; fperm hm4)
              have hm4Fin : (lkExprMapHdrMem p entries cap len ⋆
                  lkExprMapBufFoot entries cap (es.set idx.toNat { ent with val := val })
                    allocCap ⋆ R3) m4 := by
                unfold lkExprMapBufFoot; rw [ite_eq_right hent0]
                dsimp only [tailR] at hm4'; fperm hm4'
              exact wp_call_m hDec hDecM (hDecCont m4 hm4Fin) fun _ _ hQ5 => by
                sym => fsteps; tactic => exact hQ5
          · by_cases hkeq : ent.key = key
            · have heqvT : (keyOf ent.key).eqv kExpr = true := by
                have hkEq : keyOf ent.key = kExpr :=
                  liveExprIn_func (lkMapHeapRcWfLe_lkHeapWf_sub hwf) (hkeq ▸ hEntLive) hKeyLive
                rw [hkEq]; exact lkExpr_eqWith_refl false kExpr
              sym => fsteps; tactic => exact hJm (1#32, regsC) m2 ⟨hgeomC, hm2, fun _ => heqvT⟩
            · sym => fsteps_nogrp; ftactic =>
              apply wp_call_of_spec; refine hEqv _ _ _ _ ?_; dsimp only [vals, Arg.val]
              refine lkMapHeapRcWfLe_to_exprEqv hwf hm2 (by fperm hmRFull) hEntLive hKeyLive
                fun res regs2 m3 hgeom2 hm3 hres => ?_
              have hgeom02 := SameRegionsGeom.trans hgeomC hgeom2
              rcases hres with rfl | rfl
              · have hne2 : (if (keyOf ent.key).eqv kExpr then 1#32 else 0#32) ≠ 2#32 := by
                  cases (keyOf ent.key).eqv kExpr <;> decide
                sym => fsteps; tactic =>
                  refine hJm (_, regs2) m3 ⟨hgeom02, hm3, fun hne => ?_⟩
                  cases hq : (keyOf ent.key).eqv kExpr
                  · rw [hq] at hne; exact absurd rfl hne
                  · rfl
              · sym => fsteps; tactic => exact hOom regs2 m3 hgeom02 hm3
        · sym => fsteps; tactic => exact ⟨regsC, hgeomC, hm2⟩
    · have hult : step.ult cap = false := by simp [BitVec.ult, hslt]
      clear ih; sym => fsteps; tactic => exact hOom regsC m2 hgeomC hm2
  · have hMkJ : ∀ m1, lkExprMapInsertAfterRcLeSpec SDec rt pool p key val m1 Q →
        ∃ cap1, (∃ Rcap, (cell64 (p + 8#64) cap1 ⋆ Rcap) m1) ∧
          lkExprMapInsertAfterRcLeSpec SDec rt pool p key val m1 Q := fun m1 hA => by
      rcases hA with ⟨M, H_sub, H, keyOf, kExpr, regs, live, rm, addrs, entries, cap, len, es,
        allocCap,
        R, mR, hwf, hcap0, hent0, hesLen, hcapLt, hm1, hmR, hKeyLive, hSlotKeys,
        hOom, hE, hU⟩
      have h1 := sep_eq_unpack_mr hmR hm1; unfold lkExprMapHdrMem at h1
      exact ⟨cap, ⟨_, by fperm h1⟩, ⟨M, H_sub, H, keyOf, kExpr, regs, live, rm, addrs, entries,
        cap, len,
        es, allocCap, R, mR, hwf, hcap0, hent0, hesLen, hcapLt, hm1, hmR, hKeyLive,
        hSlotKeys, hOom, hE, hU⟩⟩
    by_cases hc0 : cap0 = 0#64
    · rw [ite_eq_left hc0] at hbr0; subst hc0; clear hm0Hdr hm0
      sym => fsteps_nogrp; ftactic =>
      apply wp_call_of_spec; apply hRehash; dsimp only [vals, Arg.val]
      refine lkExprMapRehashRcSpec_mono _ _ _ _ _ _ hbr0 fun (ok, ()) m1 h1 => ?_
      dsimp only at h1
      by_cases hok0 : ok = 0#64
      · rw [ite_eq_left hok0] at h1; subst hok0; sym => fsteps
      · rw [ite_eq_right hok0] at h1
        obtain ⟨cap1, ⟨Rcap, hcell⟩, hA⟩ := hMkJ m1 h1
        sym => fsteps; tactic => exact ⟨⟨Rcap, hcell⟩, hA⟩
    · rw [ite_eq_right hc0] at hbr0; sym => fsteps_nogrp; ftactic =>
      refine wp_join_state1 (t := i64) (α := BitVec 64) (fun c => c)
        (fun capJ m1 => (∃ Rcap : Mem 64 → Prop, (cell64 (p + 8#64) capJ ⋆ Rcap) m1) ∧
          lkExprMapInsertAfterRcLeSpec SDec rt pool p key val m1 Q)
        (fun _ capJ m1 h => hJmain capJ m1 h) (fun Jsub hJsub => ?_)
      by_cases hgrow : cap0.ult ((len0 + 1#64) * 2#64) = true
      · rw [ite_eq_left hgrow] at hbr0
        sym => fsteps_nogrp; ftactic =>
        clear hm0Hdr hm0
        apply wp_call_of_spec; apply hRehash; dsimp only [vals, Arg.val]
        refine lkExprMapRehashRcSpec_mono _ _ _ _ _ _ hbr0 fun (ok, ()) m1 h1 => ?_
        dsimp only at h1
        by_cases hok0 : ok = 0#64
        · rw [ite_eq_left hok0] at h1; subst hok0; sym => fsteps
        · rw [ite_eq_right hok0] at h1
          obtain ⟨cap1, ⟨Rcap, hcell⟩, hA⟩ := hMkJ m1 h1
          sym => fsteps; tactic => exact ⟨⟨Rcap, hcell⟩, hA⟩
      · have hgrowF : cap0.ult ((len0 + 1#64) * 2#64) = false := Bool.eq_false_iff.mpr hgrow
        rw [ite_eq_right hgrow] at hbr0
        sym => fsteps; tactic =>
          exact ⟨⟨cell64 p entries0 ⋆ cell64 (p + 16#64) len0 ⋆ R0, by fperm hm0Hdr⟩, hbr0⟩

/-! ## 3. Zero-`hNoSyn` `lk_expr_map_find` & `lk_expr_pset_*` Live WPs -/

/-- Relational tracked-heap WP spec for `lk_expr_map_find(rt, pool, m, key)` over `LkMapHeapRcWf`
(ZERO `LkNoNonMissingSyntaxMData`!). -/
@[expose] def lkExprMapFindRcLeSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (rt, _pool, p, key, ()) m Q _ =>
    ∃ (M : Nat) (H_sub H : LkHeapMap) (keyOf : BitVec 64 → LkExpr) (kExpr : LkExpr)
      (regs : List RegionEntry) (live : AllocMap) (rm : LkRtMeta) (addrs : List (BitVec 64))
      (entries cap len : BitVec 64) (es : List LkExprMapEntryVal) (allocCap : Nat)
      (R : Mem 64 → Prop) (mR : Mem 64),
      LkMapHeapRcWfLe M live H_sub H addrs ∧ (MultiHeapInv rt regs live ⋆ Eq mR) m ∧
      (lkRtMetaMem rt rm ⋆ lkHeapObjsMem H addrs ⋆
       lkExprMapHdrMem p entries cap len ⋆ lkExprMapBufFoot entries cap es allocCap ⋆ R) mR ∧
      LiveExprIn H_sub key kExpr ∧
      (cap ≠ 0#64 → entries ≠ 0#64 → es.length = cap.toNat ∧ cap.toNat < 2 ^ 59 ∧
        ∀ e ∈ es, e.state ≠ 0#32 → e.keyHash = lkDataHash kExpr.data →
          LiveExprIn H_sub e.key (keyOf e.key)) ∧
      ∀ (ret : BitVec 64) (regs' : List RegionEntry) (m' : Mem 64),
        SameRegionsGeom regs regs' → (MultiHeapInv rt regs' live ⋆ Eq mR) m' →
        (ret = 0#64 ∨ ret = 2#64 ∨
          ∃ ent ∈ es, ent.state ≠ 0#32 ∧ ent.keyHash = lkDataHash kExpr.data ∧
            (keyOf ent.key).eqv kExpr = true ∧ ent.val = ret) → Q (ret, ()) m'

theorem lk_expr_map_find_rc_le_wp (Γ : Env)
    (hExprHash : Γ.Has "lk_expr_hash" lkExprHashSpec)
    (hHashU64 : Γ.Has "lk_hash_u64" Runtime.ProofsContainers.lkHashU64Spec)
    (hEqv : Γ.Has "lk_expr_eqv" lkExprEqvHeapSpec) :
    ∀ xs m Q X, lkExprMapFindRcLeSpec xs m Q X → Func.wp Γ lk_expr_map_find.body xs m Q X := by
  rintro ⟨rt, pool, p, key, ⟨⟩⟩ m0 Q X
    ⟨M, H_sub, H, keyOf, kExpr, regs, live, rm, addrs, entries, cap, len, es, allocCap, R, mR,
      hwf, hm0, hmR, hKeyLive, hSlots, hQ⟩
  dsimp only [Func.wp, lk_expr_map_find, lk_expr_map_find_body]
  have hmUnp : (MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ lkHeapObjsMem H addrs ⋆
      lkExprMapHdrMem p entries cap len ⋆ lkExprMapBufFoot entries cap es allocCap ⋆ R) m0 := by
    have h := sep_eq_unpack_mr hmR hm0; fperm h
  have hmHdr : (cell64 p entries ⋆ cell64 (p + 8#64) cap ⋆ cell64 (p + 16#64) len ⋆
      (lkExprMapBufFoot entries cap es allocCap ⋆ R ⋆ MultiHeapInv rt regs live ⋆
       lkRtMetaMem rt rm ⋆ lkHeapObjsMem H addrs)) m0 := by
    unfold lkExprMapHdrMem at hmUnp; fperm hmUnp
  by_cases hcap0 : cap = 0#64
  · subst hcap0; sym => fsteps; tactic =>
      exact hQ 0#64 regs m0 (SameRegionsGeom.refl regs) hm0 (Or.inl rfl)
  by_cases hent0 : entries = 0#64
  · subst hent0; sym => fsteps; tactic =>
      exact hQ 0#64 regs m0 (SameRegionsGeom.refl regs) hm0 (Or.inl rfl)
  obtain ⟨hesLen, hcapLt, hSlotKeys⟩ := hSlots hcap0 hent0
  let kh := lkDataHash kExpr.data
  have hInv0 : LkLiveHeapInv rt H m0 :=
    lkMapHeapRcWfLe_to_liveHeapInv hwf (by fperm hmUnp)
  sym => fsteps_nogrp; ftactic =>
  apply wp_call_of_spec; refine hExprHash _ _ _ _ ?_; dsimp only [vals, Arg.val]
  refine liveExprIn_to_exprHash hInv0 (liveExprIn_mono (lkMapHeapRcWfLe_sub_le hwf) hKeyLive) ?_
  sym => fsteps_nogrp; ftactic =>
  apply wp_call_of_spec; refine hHashU64 _ _ _ _ ?_
  dsimp only [Runtime.ProofsContainers.lkHashU64Spec, vals, Arg.val]
  clear hmHdr hmUnp hInv0; sym => fsteps_nogrp; ftactic =>
  refine wp_while_record_mem (ts := [i64, i64]) (α := BitVec 64 × BitVec 64 × List RegionEntry)
    (fun s => (s.1, s.2.1, ())) (fun s => cap.toNat - s.2.1.toNat)
    (fun s m1 => s.2.1.toNat ≤ cap.toNat ∧ s.1.toNat < cap.toNat ∧
      SameRegionsGeom regs s.2.2 ∧ (MultiHeapInv rt s.2.2 live ⋆ Eq mR) m1)
    (fun _ hL => hL (Runtime.ProofsContainers.lkHashU64 (kh.setWidth 64) &&& (cap - 1#64),
      0#64, regs) m0
      ⟨Nat.zero_le _, bv64_and_sub1_lt_mr _ _ hcap0, SameRegionsGeom.refl regs, hm0⟩) ?_
  rintro L ⟨idx, step, regsC⟩ m1 ⟨hsle, hilt, hgeomC, hm1⟩ ih
  dsimp only [Blocks.get] at hsle hilt hgeomC hm1 ⊢
  by_cases hslt : step.toNat < cap.toNat
  · have hult : step.ult cap = true := by simp [BitVec.ult, hslt]
    have hidxB : idx.toNat < es.length := by omega
    have hstep1 := bv64_add1_mr (a := step) (by omega)
    let ent := es[idx.toNat]'hidxB
    have hm1Buf : (lkExprMapEntriesMem entries es ⋆
        (lkExprMapHdrMem p entries cap len ⋆
         region (entries + BitVec.ofNat 64 (cap.toNat * 24)) (allocCap - cap.toNat * 24) ⋆
         R ⋆ MultiHeapInv rt regsC live ⋆ lkRtMetaMem rt rm ⋆ lkHeapObjsMem H addrs)) m1 := by
      have h1 := sep_eq_unpack_mr hmR hm1
      unfold lkExprMapBufFoot at h1; rw [ite_eq_right hent0] at h1; fperm h1
    obtain ⟨R', hslot, _⟩ := lkExprMapEntriesMem_focus_frame (m := m1) hidxB hm1Buf
    rw [bv64_mul24_mr idx (by omega)] at hslot; unfold LkExprMapEntryVal.atPtr at hslot
    by_cases hst0 : ent.state = 0#32
    · clear ih hm1Buf; sym => fsteps; tactic => exact hQ 0#64 regsC m1 hgeomC hm1 (Or.inl rfl)
    · have hnext : ∀ (regsN : List RegionEntry) (mN : Mem 64), SameRegionsGeom regs regsN →
          (MultiHeapInv rt regsN live ⋆ Eq mR) mN →
          L (((idx + 1#64) &&& (cap - 1#64)), step + 1#64, ()) mN := fun regsN mN hgN hmN =>
        ih (((idx + 1#64) &&& (cap - 1#64)), step + 1#64, regsN) mN (by dsimp only; omega)
          ⟨by dsimp only; omega, bv64_and_sub1_lt_mr _ _ hcap0, hgN, hmN⟩
      clear ih hm1Buf; sym => fsteps_nogrp; ftactic =>
      refine wp_join_group
        (fun _ mN => ∃ regsN, SameRegionsGeom regs regsN ∧ (MultiHeapInv rt regsN live ⋆ Eq mR) mN)
        (fun _ _ mN ⟨regsN, hgN, hmN⟩ => by
          dsimp only [Blocks.get]; have hS := hnext regsN mN hgN hmN
          sym => fsteps; tactic => exact hS)
        (fun JN hJN => ?_)
      by_cases hkh : ent.keyHash = kh
      · have hEntLive := hSlotKeys ent (List.getElem_mem hidxB) hst0 hkh
        by_cases hkeq : ent.key = key
        · have heqvT : (keyOf ent.key).eqv kExpr = true := by
            have hkEq : keyOf ent.key = kExpr :=
              liveExprIn_func (lkMapHeapRcWfLe_lkHeapWf_sub hwf) (hkeq ▸ hEntLive) hKeyLive
            rw [hkEq]; exact lkExpr_eqWith_refl false kExpr
          sym => fsteps; tactic =>
            exact hQ ent.val regsC m1 hgeomC hm1
              (Or.inr (Or.inr ⟨ent, List.getElem_mem hidxB, hst0, hkh, heqvT, rfl⟩))
        · sym => fsteps_nogrp; ftactic =>
          apply wp_call_of_spec; refine hEqv _ _ _ _ ?_; dsimp only [vals, Arg.val]
          refine lkMapHeapRcWfLe_to_exprEqv hwf hm1 (by fperm hmR) hEntLive hKeyLive
            fun res regs2 m2 hgeom2 hm2 hres => ?_
          have hgeom02 := SameRegionsGeom.trans hgeomC hgeom2
          rcases hres with rfl | rfl
          · by_cases heqv : (keyOf ent.key).eqv kExpr = true
            · rw [ite_eq_left heqv]
              have hm2Buf : (lkExprMapEntriesMem entries es ⋆
                  (lkExprMapHdrMem p entries cap len ⋆
                   region (entries + BitVec.ofNat 64 (cap.toNat * 24)) (allocCap - cap.toNat * 24) ⋆
                   R ⋆ MultiHeapInv rt regs2 live ⋆ lkRtMetaMem rt rm ⋆
                   lkHeapObjsMem H addrs)) m2 := by
                have h1 := sep_eq_unpack_mr hmR hm2
                unfold lkExprMapBufFoot at h1; rw [ite_eq_right hent0] at h1; fperm h1
              obtain ⟨R2, hslot2, _⟩ := lkExprMapEntriesMem_focus_frame (m := m2) hidxB hm2Buf
              rw [bv64_mul24_mr idx (by omega)] at hslot2; unfold LkExprMapEntryVal.atPtr at hslot2
              clear hslot hm2Buf; sym => fsteps; tactic =>
                exact hQ ent.val regs2 m2 hgeom02 hm2
                  (Or.inr (Or.inr ⟨ent, List.getElem_mem hidxB, hst0, hkh, heqv, rfl⟩))
            · rw [ite_eq_right heqv]; sym => fsteps; tactic => exact ⟨regs2, hgeom02, hm2⟩
          · sym => fsteps; tactic => exact hQ 2#64 regs2 m2 hgeom02 hm2 (Or.inr (Or.inl rfl))
      · sym => fsteps; tactic => exact ⟨regsC, hgeomC, hm1⟩
  · have hult : step.ult cap = false := by simp [BitVec.ult, hslt]
    clear ih; sym => fsteps; tactic => exact hQ 0#64 regsC m1 hgeomC hm1 (Or.inl rfl)

/-- Relational tracked-heap WP spec for `lk_expr_pset_contains_ordered` over `LkMapHeapRcWf`
(ZERO `LkNoNonMissingSyntaxMData`!). -/
@[expose] def lkExprPsetContainsOrderedRcLeSpec : Spec [i64, i64, i64, i64, i64] [i32] :=
  fun (rt, _pool, s, a, b, ()) m Q _ =>
    ∃ (M : Nat) (H_sub H : LkHeapMap) (exprOf : BitVec 64 → LkExpr) (ea eb : LkExpr)
      (regs : List RegionEntry) (live : AllocMap) (rm : LkRtMeta) (addrs : List (BitVec 64))
      (entries cap len : BitVec 64) (es : List LkExprPairEntryVal) (allocCap : Nat)
      (R : Mem 64 → Prop) (mR : Mem 64),
      LkMapHeapRcWfLe M live H_sub H addrs ∧ (MultiHeapInv rt regs live ⋆ Eq mR) m ∧
      (lkRtMetaMem rt rm ⋆ lkHeapObjsMem H addrs ⋆
       lkExprPsetHdrMem s entries cap len ⋆ lkExprPsetBufFoot entries cap es allocCap ⋆ R) mR ∧
      LiveExprIn H_sub a ea ∧ LiveExprIn H_sub b eb ∧
      (cap ≠ 0#64 → entries ≠ 0#64 → es.length = cap.toNat ∧ cap.toNat < 2 ^ 58 ∧
        ∀ e ∈ es, e.state ≠ 0#64 → e.ha = lkDataHash ea.data → e.hb = lkDataHash eb.data →
          LiveExprIn H_sub e.a (exprOf e.a) ∧ LiveExprIn H_sub e.b (exprOf e.b)) ∧
      ∀ (res : BitVec 32) (regs' : List RegionEntry) (m' : Mem 64),
        SameRegionsGeom regs regs' → (MultiHeapInv rt regs' live ⋆ Eq mR) m' →
        (res = 0#32 ∨ res = 2#32 ∨
          (res = 1#32 ∧ ∃ ent ∈ es, ent.state ≠ 0#64 ∧
            (exprOf ent.a).eqv ea = true ∧ (exprOf ent.b).eqv eb = true)) → Q (res, ()) m'

theorem lk_expr_pset_contains_ordered_rc_le_wp (Γ : Env)
    (hExprHash : Γ.Has "lk_expr_hash" lkExprHashSpec)
    (hPair : Γ.Has "lk_hash_pair" lkHashPairSpec)
    (hEqv : Γ.Has "lk_expr_eqv" lkExprEqvHeapSpec) :
    ∀ xs m Q X, lkExprPsetContainsOrderedRcLeSpec xs m Q X →
      Func.wp Γ lk_expr_pset_contains_ordered.body xs m Q X := by
  rintro ⟨rt, pool, s, a, b, ⟨⟩⟩ m0 Q X
    ⟨M, H_sub, H, exprOf, ea, eb, regs, live, rm, addrs, entries, cap, len, es, allocCap, R, mR,
      hwf, hm0, hmR, haLive, hbLive, hSlots, hQ⟩
  dsimp only [Func.wp, lk_expr_pset_contains_ordered, lk_expr_pset_contains_ordered_body]
  have hmUnp : (MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ lkHeapObjsMem H addrs ⋆
      lkExprPsetHdrMem s entries cap len ⋆ lkExprPsetBufFoot entries cap es allocCap ⋆ R) m0 := by
    have h := sep_eq_unpack_mr hmR hm0; fperm h
  have hmHdr : (cell64 s entries ⋆ cell64 (s + 8#64) cap ⋆ cell64 (s + 16#64) len ⋆
      (lkExprPsetBufFoot entries cap es allocCap ⋆ R ⋆ MultiHeapInv rt regs live ⋆
       lkRtMetaMem rt rm ⋆ lkHeapObjsMem H addrs)) m0 := by
    unfold lkExprPsetHdrMem at hmUnp; fperm hmUnp
  by_cases hcap0 : cap = 0#64
  · subst hcap0; sym => fsteps; tactic =>
      exact hQ 0#32 regs m0 (SameRegionsGeom.refl regs) hm0 (Or.inl rfl)
  by_cases hent0 : entries = 0#64
  · subst hent0; sym => fsteps; tactic =>
      exact hQ 0#32 regs m0 (SameRegionsGeom.refl regs) hm0 (Or.inl rfl)
  obtain ⟨hesLen, hcapLt, hSlotPairs⟩ := hSlots hcap0 hent0
  let ha := lkDataHash ea.data; let hb := lkDataHash eb.data
  have hInv0 : LkLiveHeapInv rt H m0 :=
    lkMapHeapRcWfLe_to_liveHeapInv hwf (by fperm hmUnp)
  sym => fsteps_nogrp; ftactic =>
  apply wp_call_of_spec; refine hExprHash _ _ _ _ ?_; dsimp only [vals, Arg.val]
  refine liveExprIn_to_exprHash hInv0 (liveExprIn_mono (lkMapHeapRcWfLe_sub_le hwf) haLive) ?_
  apply wp_call_of_spec; refine hExprHash _ _ _ _ ?_; dsimp only [vals, Arg.val]
  refine liveExprIn_to_exprHash hInv0 (liveExprIn_mono (lkMapHeapRcWfLe_sub_le hwf) hbLive) ?_;
    sym => fsteps_nogrp; ftactic =>
  apply wp_call_of_spec; refine hPair _ _ _ _ ?_; dsimp only [lkHashPairSpec, vals, Arg.val]
  clear hmHdr hmUnp hInv0; sym => fsteps_nogrp; ftactic =>
  refine wp_while_record_mem (ts := [i64, i64]) (α := BitVec 64 × BitVec 64 × List RegionEntry)
    (fun st => (st.1, st.2.1, ())) (fun st => cap.toNat - st.2.1.toNat)
    (fun st m1 => st.2.1.toNat ≤ cap.toNat ∧ st.1.toNat < cap.toNat ∧
      SameRegionsGeom regs st.2.2 ∧ (MultiHeapInv rt st.2.2 live ⋆ Eq mR) m1)
    (fun _ hL => hL (lkHashPair (ha.setWidth 64) (hb.setWidth 64) &&& (cap - 1#64), 0#64, regs) m0
      ⟨Nat.zero_le _, bv64_and_sub1_lt_mr _ _ hcap0, SameRegionsGeom.refl regs, hm0⟩) ?_
  rintro L ⟨idx, step, regsC⟩ m1 ⟨hsle, hilt, hgeomC, hm1⟩ ih
  dsimp only [Blocks.get] at hsle hilt hgeomC hm1 ⊢
  by_cases hslt : step.toNat < cap.toNat
  · have hult : step.ult cap = true := by simp [BitVec.ult, hslt]
    have hidxB : idx.toNat < es.length := by omega
    have hstep1 := bv64_add1_mr (a := step) (by omega)
    let ent := es[idx.toNat]'hidxB
    let tailR := region (entries + BitVec.ofNat 64 (cap.toNat * 32)) (allocCap - cap.toNat * 32)
    have hm1Buf : (lkExprPsetEntriesMem entries es ⋆
        (lkExprPsetHdrMem s entries cap len ⋆ tailR ⋆ R ⋆ MultiHeapInv rt regsC live ⋆
         lkRtMetaMem rt rm ⋆ lkHeapObjsMem H addrs)) m1 := by
      have h1 := sep_eq_unpack_mr hmR hm1
      unfold lkExprPsetBufFoot at h1; rw [ite_eq_right hent0] at h1; dsimp only [tailR]; fperm h1
    obtain ⟨R', hslot, _⟩ := lkExprPsetEntriesMem_focus_frame (m := m1) hidxB hm1Buf
    rw [Core.ProofsCoreAlgExprMap.bv64_mul32_eq idx (by omega)] at hslot
    unfold LkExprPairEntryVal.atPtr at hslot
    by_cases hst0 : ent.state = 0#64
    · clear ih hm1Buf; sym => fsteps; tactic => exact hQ 0#32 regsC m1 hgeomC hm1 (Or.inl rfl)
    · have hnext : ∀ (regsN : List RegionEntry) (mN : Mem 64), SameRegionsGeom regs regsN →
          (MultiHeapInv rt regsN live ⋆ Eq mR) mN →
          L (((idx + 1#64) &&& (cap - 1#64)), step + 1#64, ()) mN := fun regsN mN hgN hmN =>
        ih (((idx + 1#64) &&& (cap - 1#64)), step + 1#64, regsN) mN (by dsimp only; omega)
          ⟨by dsimp only; omega, bv64_and_sub1_lt_mr _ _ hcap0, hgN, hmN⟩
      clear ih hm1Buf; sym => fsteps_nogrp; ftactic =>
      refine wp_join_group
        (fun _ mN => ∃ regsN, SameRegionsGeom regs regsN ∧ (MultiHeapInv rt regsN live ⋆ Eq mR) mN)
        (fun _ _ mN ⟨regsN, hgN, hmN⟩ => by
          dsimp only [Blocks.get]; have hS := hnext regsN mN hgN hmN
          sym => fsteps; tactic => exact hS)
        (fun JN hJN => ?_)
      by_cases hha : ent.ha = ha
      · by_cases hhb : ent.hb = hb
        · obtain ⟨hEntA, hEntB⟩ := hSlotPairs ent (List.getElem_mem hidxB) hst0 hha hhb
          sym => fsteps_nogrp; ftactic =>
          refine wp_join_state1 (t := i32) (α := BitVec 32 × List RegionEntry) (fun p => p.1)
            (fun p mA => SameRegionsGeom regs p.2 ∧ (MultiHeapInv rt p.2 live ⋆ Eq mR) mA ∧
              (p.1 = 0#32 ∨ p.1 = 2#32 ∨ (p.1 = 1#32 ∧ (exprOf ent.a).eqv ea = true)))
            (fun _ ⟨eqA, regsA⟩ mA ⟨hgeomA, hmA, heqA⟩ => ?_) (fun Ja hJa => ?_)
          · rcases heqA with rfl | rfl | ⟨rfl, haEqv⟩
            · sym => fsteps; tactic => exact ⟨regsA, hgeomA, hmA⟩
            · sym => fsteps; tactic => exact hQ 2#32 regsA mA hgeomA hmA (Or.inr (Or.inl rfl))
            · have hmABuf : (lkExprPsetEntriesMem entries es ⋆
                  (lkExprPsetHdrMem s entries cap len ⋆ tailR ⋆ R ⋆ MultiHeapInv rt regsA live ⋆
                   lkRtMetaMem rt rm ⋆ lkHeapObjsMem H addrs)) mA := by
                have h1 := sep_eq_unpack_mr hmR hmA
                unfold lkExprPsetBufFoot at h1; rw [ite_eq_right hent0] at h1
                dsimp only [tailR]; fperm h1
              obtain ⟨RA', hslotA, _⟩ := lkExprPsetEntriesMem_focus_frame (m := mA) hidxB hmABuf
              rw [Core.ProofsCoreAlgExprMap.bv64_mul32_eq idx (by omega)] at hslotA
              unfold LkExprPairEntryVal.atPtr at hslotA
              clear hslot hmABuf; sym => fsteps_nogrp; ftactic =>
              refine wp_join_group
                (fun _ mN => ∃ regsN, SameRegionsGeom regs regsN ∧
                  (MultiHeapInv rt regsN live ⋆ Eq mR) mN)
                (fun _ _ mN hN => hJN () mN hN) (fun JN2 hJN2 => ?_)
              sym => fsteps_nogrp; ftactic =>
              refine wp_join_state1 (t := i32) (α := BitVec 32 × List RegionEntry) (fun p => p.1)
                (fun p mB => SameRegionsGeom regs p.2 ∧ (MultiHeapInv rt p.2 live ⋆ Eq mR) mB ∧
                  (p.1 = 0#32 ∨ p.1 = 2#32 ∨ (p.1 = 1#32 ∧ (exprOf ent.b).eqv eb = true)))
                (fun _ ⟨eqB, regsB⟩ mB ⟨hgeomB, hmB, heqB⟩ => ?_) (fun Jb hJb => ?_)
              · rcases heqB with rfl | rfl | ⟨rfl, hbEqv⟩
                · sym => fsteps; tactic => exact ⟨regsB, hgeomB, hmB⟩
                · sym => fsteps; tactic => exact hQ 2#32 regsB mB hgeomB hmB (Or.inr (Or.inl rfl))
                · sym => fsteps; tactic =>
                    exact hQ 1#32 regsB mB hgeomB hmB
                      (Or.inr (Or.inr ⟨rfl, ent, List.getElem_mem hidxB, hst0, haEqv, hbEqv⟩))
              · by_cases hbeq : ent.b = b
                · have hbT : (exprOf ent.b).eqv eb = true := by
                    have hbEq : exprOf ent.b = eb :=
                      liveExprIn_func (lkMapHeapRcWfLe_lkHeapWf_sub hwf) (hbeq ▸ hEntB) hbLive
                    rw [hbEq]; exact lkExpr_eqWith_refl false eb
                  sym => fsteps; tactic =>
                    exact hJb (1#32, regsA) mA ⟨hgeomA, hmA, Or.inr (Or.inr ⟨rfl, hbT⟩)⟩
                · sym => fsteps_nogrp; ftactic =>
                  apply wp_call_of_spec; refine hEqv _ _ _ _ ?_; dsimp only [vals, Arg.val]
                  refine lkMapHeapRcWfLe_to_exprEqv hwf hmA (by fperm hmR) hEntB hbLive
                    fun res regsB mB hgeomB hmB hres => ?_
                  refine hJb (res, regsB) mB ⟨SameRegionsGeom.trans hgeomA hgeomB, hmB, ?_⟩
                  rcases hres with rfl | rfl
                  · cases hqb : (exprOf ent.b).eqv eb
                    · exact Or.inl rfl
                    · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
                  · exact Or.inr (Or.inl rfl)
          · by_cases haeq : ent.a = a
            · have haT : (exprOf ent.a).eqv ea = true := by
                have haEq : exprOf ent.a = ea :=
                  liveExprIn_func (lkMapHeapRcWfLe_lkHeapWf_sub hwf) (haeq ▸ hEntA) haLive
                rw [haEq]; exact lkExpr_eqWith_refl false ea
              sym => fsteps; tactic =>
                exact hJa (1#32, regsC) m1 ⟨hgeomC, hm1, Or.inr (Or.inr ⟨rfl, haT⟩)⟩
            · sym => fsteps_nogrp; ftactic =>
              apply wp_call_of_spec; refine hEqv _ _ _ _ ?_; dsimp only [vals, Arg.val]
              refine lkMapHeapRcWfLe_to_exprEqv hwf hm1 (by fperm hmR) hEntA haLive
                fun res regsA mA hgeomA hmA hres => ?_
              refine hJa (res, regsA) mA ⟨SameRegionsGeom.trans hgeomC hgeomA, hmA, ?_⟩
              rcases hres with rfl | rfl
              · cases hqa : (exprOf ent.a).eqv ea
                · exact Or.inl rfl
                · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
              · exact Or.inr (Or.inl rfl)
        · sym => fsteps; tactic => exact ⟨regsC, hgeomC, hm1⟩
      · sym => fsteps; tactic => exact ⟨regsC, hgeomC, hm1⟩
  · have hult : step.ult cap = false := by simp [BitVec.ult, hslt]
    clear ih; sym => fsteps; tactic => exact hQ 0#32 regsC m1 hgeomC hm1 (Or.inl rfl)

/-- Relational symmetric tracked-heap WP spec for `lk_expr_pset_contains` over `LkMapHeapRcWf`
(ZERO `LkNoNonMissingSyntaxMData`!). -/
@[expose] def lkExprPsetContainsRcLeSpec : Spec [i64, i64, i64, i64, i64] [i32] :=
  fun (rt, _pool, s, t, u, ()) m Q _ =>
    ∃ (M : Nat) (H_sub H : LkHeapMap) (exprOf : BitVec 64 → LkExpr) (et eu : LkExpr)
      (regs : List RegionEntry) (live : AllocMap) (rm : LkRtMeta) (addrs : List (BitVec 64))
      (entries cap len : BitVec 64) (es : List LkExprPairEntryVal) (allocCap : Nat)
      (R : Mem 64 → Prop) (mR : Mem 64),
      LkMapHeapRcWfLe M live H_sub H addrs ∧ (MultiHeapInv rt regs live ⋆ Eq mR) m ∧
      (lkRtMetaMem rt rm ⋆ lkHeapObjsMem H addrs ⋆
       lkExprPsetHdrMem s entries cap len ⋆ lkExprPsetBufFoot entries cap es allocCap ⋆ R) mR ∧
      LiveExprIn H_sub t et ∧ LiveExprIn H_sub u eu ∧
      (cap ≠ 0#64 → entries ≠ 0#64 → es.length = cap.toNat ∧ cap.toNat < 2 ^ 58 ∧
        let ht := lkDataHash et.data; let hu := lkDataHash eu.data
        ∀ e ∈ es, e.state ≠ 0#64 → e.ha = (if ht.ult hu then ht else hu) →
          e.hb = (if ht.ult hu then hu else ht) →
          LiveExprIn H_sub e.a (exprOf e.a) ∧ LiveExprIn H_sub e.b (exprOf e.b)) ∧
      ∀ (res : BitVec 32) (regs' : List RegionEntry) (m' : Mem 64),
        SameRegionsGeom regs regs' → (MultiHeapInv rt regs' live ⋆ Eq mR) m' →
        (res = 0#32 ∨ res = 2#32 ∨
          (res = 1#32 ∧ ∃ ent ∈ es, ent.state ≠ 0#64 ∧
            (((exprOf ent.a).eqv et = true ∧ (exprOf ent.b).eqv eu = true) ∨
             ((exprOf ent.a).eqv eu = true ∧ (exprOf ent.b).eqv et = true)))) → Q (res, ()) m'

theorem lk_expr_pset_contains_rc_le_wp (Γ : Env)
    (hExprHash : Γ.Has "lk_expr_hash" lkExprHashSpec)
    (hOrd : Γ.Has "lk_expr_pset_contains_ordered" lkExprPsetContainsOrderedRcLeSpec) :
    ∀ xs m Q X, lkExprPsetContainsRcLeSpec xs m Q X →
      Func.wp Γ lk_expr_pset_contains.body xs m Q X := by
  rintro ⟨rt, pool, s, t, u, ⟨⟩⟩ m0 Q X
    ⟨M, H_sub, H, exprOf, et, eu, regs, live, rm, addrs, entries, cap, len, es, allocCap, R, mR,
      hwf, hm0, hmR, htLive, huLive, hSlots, hQ⟩
  dsimp only [Func.wp, lk_expr_pset_contains, lk_expr_pset_contains_body]
  have hInv0 : LkLiveHeapInv rt H m0 := by
    have h := sep_eq_unpack_mr hmR hm0
    exact lkMapHeapRcWfLe_to_liveHeapInv hwf (by fperm h)
  apply wp_call_of_spec; refine hExprHash _ _ _ _ ?_; dsimp only [vals, Arg.val]
  refine liveExprIn_to_exprHash hInv0 (liveExprIn_mono (lkMapHeapRcWfLe_sub_le hwf) htLive) ?_
  apply wp_call_of_spec; refine hExprHash _ _ _ _ ?_; dsimp only [vals, Arg.val]
  refine liveExprIn_to_exprHash hInv0 (liveExprIn_mono (lkMapHeapRcWfLe_sub_le hwf) huLive) ?_
  by_cases hlt : (lkDataHash et.data).ult (lkDataHash eu.data) = true
  · sym => fsteps_nogrp; ftactic =>
    apply wp_call_of_spec; refine hOrd _ _ _ _ ?_
    dsimp only [vals, Arg.val, lkExprPsetContainsOrderedRcLeSpec]
    refine ⟨M, H_sub, H, exprOf, et, eu, regs, live, rm, addrs, entries, cap, len, es, allocCap,
      R, mR,
      hwf, hm0, hmR, htLive, huLive, fun hc he =>
        let ⟨h1, h2, h3⟩ := hSlots hc he
        ⟨h1, h2, fun e hm hs ha hb => h3 e hm hs (by simpa [hlt] using ha)
          (by simpa [hlt] using hb)⟩,
      fun res regs' m' hg hm' hr => hQ res regs' m' hg hm' (by
        rcases hr with rfl | rfl | ⟨rfl, ent, hm, hs, h1, h2⟩
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr ⟨rfl, ent, hm, hs, Or.inl ⟨h1, h2⟩⟩))⟩
  · have hltF : (lkDataHash et.data).ult (lkDataHash eu.data) = false := Bool.eq_false_iff.mpr hlt
    by_cases hgt : (lkDataHash eu.data).ult (lkDataHash et.data) = true
    · sym => fsteps_nogrp; ftactic =>
      apply wp_call_of_spec; refine hOrd _ _ _ _ ?_
      dsimp only [vals, Arg.val, lkExprPsetContainsOrderedRcLeSpec]
      refine ⟨M, H_sub, H, exprOf, eu, et, regs, live, rm, addrs, entries, cap, len, es,
        allocCap, R, mR,
        hwf, hm0, hmR, huLive, htLive, fun hc he =>
          let ⟨h1, h2, h3⟩ := hSlots hc he
          ⟨h1, h2, fun e hm hs ha hb => h3 e hm hs (by simpa [hltF] using ha)
            (by simpa [hltF] using hb)⟩,
        fun res regs' m' hg hm' hr => hQ res regs' m' hg hm' (by
          rcases hr with rfl | rfl | ⟨rfl, ent, hm, hs, h1, h2⟩
          · exact Or.inl rfl
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr ⟨rfl, ent, hm, hs, Or.inr ⟨h1, h2⟩⟩))⟩
    · have hgtF : (lkDataHash eu.data).ult (lkDataHash et.data) = false := Bool.eq_false_iff.mpr hgt
      have hheq : lkDataHash et.data = lkDataHash eu.data := by
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.ult, decide_eq_false_iff_not] at hltF hgtF; omega
      sym => fsteps_nogrp; ftactic =>
      apply wp_call_of_spec; refine hOrd _ _ _ _ ?_
      dsimp only [vals, Arg.val, lkExprPsetContainsOrderedRcLeSpec]
      refine ⟨M, H_sub, H, exprOf, et, eu, regs, live, rm, addrs, entries, cap, len, es,
        allocCap, R, mR,
        hwf, hm0, hmR, htLive, huLive, fun hc he =>
          let ⟨h1, h2, h3⟩ := hSlots hc he
          ⟨h1, h2, fun e hm hs ha hb => h3 e hm hs (by simpa [hltF, hheq] using ha)
            (by simpa [hltF, hheq] using hb)⟩,
        fun r1 regs1 m1 hg1 hm1 hr1 => ?_⟩
      rcases hr1 with rfl | rfl | ⟨rfl, ent, hm, hs, h1, h2⟩
      · sym => fsteps_nogrp; ftactic =>
        apply wp_call_of_spec; refine hOrd _ _ _ _ ?_
        dsimp only [vals, Arg.val, lkExprPsetContainsOrderedRcLeSpec]
        refine ⟨M, H_sub, H, exprOf, eu, et, regs1, live, rm, addrs, entries, cap, len, es,
          allocCap,
          R, mR, hwf, hm1, hmR, huLive, htLive, fun hc he =>
            let ⟨h1', h2', h3'⟩ := hSlots hc he
            ⟨h1', h2', fun e hm hs ha hb => h3' e hm hs (by simpa [hltF, hheq] using ha)
              (by simpa [hltF, hheq] using hb)⟩,
          fun r2 regs2 m2 hg2 hm2 hr2 => hQ r2 regs2 m2 (SameRegionsGeom.trans hg1 hg2) hm2 (by
            rcases hr2 with rfl | rfl | ⟨rfl, ent, hm, hs, h1, h2⟩
            · exact Or.inl rfl
            · exact Or.inr (Or.inl rfl)
            · exact Or.inr (Or.inr ⟨rfl, ent, hm, hs, Or.inr ⟨h1, h2⟩⟩))⟩
      · sym => fsteps; tactic => exact hQ 2#32 regs1 m1 hg1 hm1 (Or.inr (Or.inl rfl))
      · sym => fsteps; tactic =>
          exact hQ 1#32 regs1 m1 hg1 hm1 (Or.inr (Or.inr ⟨rfl, ent, hm, hs, Or.inl ⟨h1, h2⟩⟩))

/-- Relational tracked-heap WP spec for `lk_expr_pset_insert` over `LkMapHeapRcWf` (ZERO
`LkNoNonMissingSyntaxMData`!). -/
@[expose] def lkExprPsetInsertRcLeSpec : Spec [i64, i64, i64, i64, i64] [i32] :=
  fun (rt, _pool, s, t, u, ()) m Q _ =>
    ∃ (M : Nat) (H_sub H : LkHeapMap) (exprOf : BitVec 64 → LkExpr) (et eu : LkExpr)
      (regs : List RegionEntry) (live : AllocMap) (rm : LkRtMeta) (addrs : List (BitVec 64))
      (entries cap len : BitVec 64) (es : List LkExprPairEntryVal) (allocCap : Nat)
      (R : Mem 64 → Prop) (mObj mR : Mem 64),
      LkMapHeapRcWfLe M live H_sub H addrs ∧ (entries = 0#64 ↔ cap = 0#64) ∧
      (entries ≠ 0#64 → es.length = cap.toNat ∧ cap.toNat < 2 ^ 58 ∧
        lkExprPsetCountUsed es ≤ len.toNat ∧ cap.toNat * 32 ≤ allocCap ∧ allocCap ≤ 2 ^ 64 ∧
        live entries = some allocCap ∧ LkBufDisjH H entries) ∧
      (MultiHeapInv rt regs live ⋆ Eq mR) m ∧
      (lkExprPsetHdrMem s entries cap len ⋆
       lkExprPsetBufFoot entries cap es allocCap ⋆ Eq mObj) mR ∧
      (lkRtMetaMem rt rm ⋆ lkHeapObjsMem H addrs ⋆ R) mObj ∧
      LiveExprIn H_sub t et ∧ LiveExprIn H_sub u eu ∧
      (cap ≠ 0#64 → entries ≠ 0#64 →
        let ht := lkDataHash et.data; let hu := lkDataHash eu.data
        ∀ e ∈ es, e.state ≠ 0#64 → e.ha = (if ht.ult hu then ht else hu) →
          e.hb = (if ht.ult hu then hu else ht) →
          LiveExprIn H_sub e.a (exprOf e.a) ∧ LiveExprIn H_sub e.b (exprOf e.b)) ∧
      (∀ r regs' m', (r = 0#32 ∨ r = 2#32) → SameRegionsGeom regs regs' →
        (MultiHeapInv rt regs' live ⋆ lkExprPsetHdrMem s entries cap len ⋆
         lkExprPsetBufFoot entries cap es allocCap ⋆ Eq mObj) m' → Q (r, ()) m') ∧
      (∀ regs1 live1 entries1 cap1 es1 allocCap1 m1,
        lkExprPsetInsStateRcOk rt s regs live entries cap len es mObj
          regs1 live1 entries1 cap1 es1 allocCap1 m1 →
        Q (2#32, ()) m1 ∧
        let (a, b, ha, hb) := lkExprPsetCanonPair t u (lkDataHash et.data) (lkDataHash eu.data)
        ∀ (dst : Nat) (hdst : dst < es1.length), (es1[dst]'hdst).state = 0#64 →
          lkCps lkIncSpec (a, ()) (fun () m2 =>
            ∃ R2 : Mem 64 → Prop,
              (MultiHeapInv rt regs1 live1 ⋆ lkExprPsetHdrMem s entries1 cap1 len ⋆
               lkExprPsetBufFoot entries1 cap1 es1 allocCap1 ⋆ R2) m2 ∧
              lkCps lkIncSpec (b, ()) (fun () m3 =>
                ∃ R3 : Mem 64 → Prop,
                  (MultiHeapInv rt regs1 live1 ⋆ lkExprPsetHdrMem s entries1 cap1 len ⋆
                   lkExprPsetBufFoot entries1 cap1 es1 allocCap1 ⋆ R3) m3 ∧
                  ∀ m4, (MultiHeapInv rt regs1 live1 ⋆
                    lkExprPsetHdrMem s entries1 cap1 (len + 1#64) ⋆
                    lkExprPsetBufFoot entries1 cap1
                      (es1.set dst ⟨a, b, ha, hb, 1#64⟩) allocCap1 ⋆ R3) m4 →
                    Q (1#32, ()) m4) m2) m1)

theorem lk_expr_pset_insert_rc_le_wp (Γ : Env)
    (hCont : Γ.Has "lk_expr_pset_contains" lkExprPsetContainsRcLeSpec)
    (hRehash : Γ.Has "lk_expr_pset_rehash" lkExprPsetRehashRcSpec)
    (hExprHash : Γ.Has "lk_expr_hash" lkExprHashSpec)
    (hPair : Γ.Has "lk_hash_pair" lkHashPairSpec)
    (hInc : Γ.Has "lk_inc" lkIncSpec) :
    ∀ xs m Q X, lkExprPsetInsertRcLeSpec xs m Q X →
      Func.wp Γ lk_expr_pset_insert.body xs m Q X := by
  rintro ⟨rt, pool, s, t, u, ⟨⟩⟩ m0 Q X
    ⟨M, H_sub, H, exprOf, et, eu, regs, live, rm, addrs, entries, cap, len, es, allocCap, R,
      mObj, mR,
      hwf, hec, hes, hm0, hmR, hmObj, htLive, huLive, hSlots, hDoneNoMut, hInsPost⟩
  dsimp only [Func.wp, lk_expr_pset_insert, lk_expr_pset_insert_body]
  have hmRFull : (lkRtMetaMem rt rm ⋆ lkHeapObjsMem H addrs ⋆
      lkExprPsetHdrMem s entries cap len ⋆ lkExprPsetBufFoot entries cap es allocCap ⋆ R) mR := by
    have h := sep_eq_unpack_mr hmObj (by fperm hmR :
      ((lkExprPsetHdrMem s entries cap len ⋆
        lkExprPsetBufFoot entries cap es allocCap) ⋆ Eq mObj) mR)
    fperm h
  apply wp_call_of_spec; refine hCont _ _ _ _ ?_
  dsimp only [vals, Arg.val, lkExprPsetContainsRcLeSpec]
  refine ⟨M, H_sub, H, exprOf, et, eu, regs, live, rm, addrs, entries, cap, len, es, allocCap, R,
    mR,
    hwf, hm0, hmRFull, htLive, huLive, fun hc he => ⟨(hes he).1, (hes he).2.1, hSlots hc he⟩,
    fun pres regs1 m1 hgeom1 hm1 hpres => ?_⟩
  rcases hpres with rfl | rfl | ⟨rfl, _⟩
  · have hm1Unp : (MultiHeapInv rt regs1 live ⋆ lkExprPsetHdrMem s entries cap len ⋆
        lkExprPsetBufFoot entries cap es allocCap ⋆ Eq mObj) m1 := by
      have h := sep_eq_unpack_mr hmR hm1; fperm h
    have hm1Hdr : (cell64 s entries ⋆ cell64 (s + 8#64) cap ⋆ cell64 (s + 16#64) len ⋆
        (MultiHeapInv rt regs1 live ⋆ lkExprPsetBufFoot entries cap es allocCap ⋆ Eq mObj)) m1 := by
      unfold lkExprPsetHdrMem at hm1Unp; fperm hm1Unp
    sym => fsteps_nogrp; ftactic =>
    let JoinS := BitVec 64 × List RegionEntry × AllocMap × BitVec 64 × List LkExprPairEntryVal × Nat
    refine wp_join_state1 (t := i64) (α := JoinS) (fun st => st.1)
      (fun st m2 => lkExprPsetInsStateRcOk rt s regs live entries cap len es mObj
        st.2.1 st.2.2.1 st.2.2.2.1 st.1 st.2.2.2.2.1 st.2.2.2.2.2 m2)
      (fun _ ⟨cap1, regs2, live2, entries1, es1, allocCap1⟩ m2 hStRc => ?_)
      (fun Jmain hJmain => ?_)
    · dsimp only at hStRc
      rcases hStRc with ⟨⟨hgeom2, he1, hc1, hes1, hcapLt1, hle1, hfit1, hlive1, hcnt1, hmem1,
        hnoReh, hReh, hm2⟩, hRehRc⟩
      obtain ⟨hFullQ, hInsSlot⟩ := hInsPost regs2 live2 entries1 cap1 es1 allocCap1 m2
        ⟨⟨hgeom2, he1, hc1, hes1, hcapLt1, hle1, hfit1, hlive1, hcnt1, hmem1, hnoReh, hReh, hm2⟩,
         hRehRc⟩
      have hwf2 : LkMapHeapRcWfLe M live2 H_sub H addrs := by
        by_cases hrg : cap = 0#64 ∨ cap.ult ((len + 1#64) * 2#64) = true
        · obtain ⟨hnone1, _, _, hliveEq⟩ := hReh hrg; rw [hliveEq]
          by_cases he0' : entries = 0#64
          · rw [ite_eq_left he0']; exact lkMapHeapRcWfLe_insert_buf hwf hnone1
          · rw [ite_eq_right he0']
            exact lkMapHeapRcWfLe_erase_buf (lkMapHeapRcWfLe_insert_buf hwf hnone1)
              (hes he0').2.2.2.2.2.2
        · obtain ⟨hlEq, _, _, _⟩ := hnoReh (fun h => hrg (Or.inl h))
            (Bool.eq_false_iff.mpr fun h => hrg (Or.inr h)); rwa [hlEq]
      have hInv2 : LkLiveHeapInv rt H m2 := by
        have h := sep_eq_unpack_mr hmObj (by fperm hm2 :
          ((MultiHeapInv rt regs2 live2 ⋆ lkExprPsetHdrMem s entries1 cap1 len ⋆
            lkExprPsetBufFoot entries1 cap1 es1 allocCap1) ⋆ Eq mObj) m2)
        exact lkMapHeapRcWfLe_to_liveHeapInv hwf2 (by fperm h)
      clear hm0 hm1 hm1Unp hm1Hdr hmR hmRFull
      apply wp_call_of_spec; refine hExprHash _ _ _ _ ?_; dsimp only [vals, Arg.val]
      refine liveExprIn_to_exprHash hInv2 (liveExprIn_mono (lkMapHeapRcWfLe_sub_le hwf2) htLive) ?_
      apply wp_call_of_spec; refine hExprHash _ _ _ _ ?_; dsimp only [vals, Arg.val]
      refine liveExprIn_to_exprHash hInv2 (liveExprIn_mono (lkMapHeapRcWfLe_sub_le hwf2) huLive)
        ?_; clear hInv2
      let pCanon := lkExprPsetCanonPair t u (lkDataHash et.data) (lkDataHash eu.data)
      let a := pCanon.1; let b := pCanon.2.1; let ha := pCanon.2.2.1; let hb := pCanon.2.2.2
      have hleC : (lkDataHash et.data).ule (lkDataHash eu.data) = true ∨
          (lkDataHash et.data).ule (lkDataHash eu.data) = false := by
        cases (lkDataHash et.data).ule (lkDataHash eu.data) <;> simp
      refine wp_pset_ternary_mr a ?_ (fun J hJ => by
        rcases hleC with hle | hle <;>
          (sym => fsteps; tactic => exact ⟨rfl, by simp [a, pCanon, lkExprPsetCanonPair, hle]⟩))
      refine wp_pset_ternary_mr b ?_ (fun J hJ => by
        rcases hleC with hle | hle <;>
          (sym => fsteps; tactic => exact ⟨rfl, by simp [b, pCanon, lkExprPsetCanonPair, hle]⟩))
      refine wp_pset_ternary_mr ha ?_ (fun J hJ => by
        rcases hleC with hle | hle <;>
          (sym => fsteps; tactic => exact ⟨rfl, by simp [ha, pCanon, lkExprPsetCanonPair, hle]⟩))
      refine wp_pset_ternary_mr hb ?_ (fun J hJ => by
        rcases hleC with hle | hle <;>
          (sym => fsteps; tactic => exact ⟨rfl, by simp [hb, pCanon, lkExprPsetCanonPair, hle]⟩))
      have hm2Hdr : (cell64 s entries1 ⋆ cell64 (s + 8#64) cap1 ⋆ cell64 (s + 16#64) len ⋆
          (MultiHeapInv rt regs2 live2 ⋆ lkExprPsetBufFoot entries1 cap1 es1 allocCap1 ⋆
           Eq mObj)) m2 := by unfold lkExprPsetHdrMem at hm2; fperm hm2
      sym => fsteps_nogrp; ftactic =>
      apply wp_call_of_spec; refine hPair _ _ _ _ ?_; dsimp only [lkHashPairSpec, vals, Arg.val]
      sym => fsteps_nogrp; ftactic =>
      refine wp_while_record_pure (ts := [i64, i64]) (α := BitVec 64 × BitVec 64)
        (fun st => (st.1, st.2, ())) (fun st => cap1.toNat - st.2.toNat)
        (fun st => st.2.toNat ≤ cap1.toNat ∧ st.1.toNat < cap1.toNat)
        (fun _ hL => hL (lkHashPair (ha.setWidth 64) (hb.setWidth 64) &&& (cap1 - 1#64), 0#64)
          ⟨Nat.zero_le _, bv64_and_sub1_lt_mr _ _ hc1⟩)
        fun L ⟨idx, step⟩ ⟨hsle, hilt⟩ ih => ?_
      dsimp only [Blocks.get] at hsle hilt ⊢
      by_cases hslt : step.toNat < cap1.toNat
      · have hult : step.ult cap1 = true := by simp [BitVec.ult, hslt]
        have hidxB : idx.toNat < es1.length := by omega
        have hstep1 := bv64_add1_mr (a := step) (by omega)
        let ent := es1[idx.toNat]'hidxB
        let tail1 := region (entries1 + BitVec.ofNat 64 (cap1.toNat * 32))
          (allocCap1 - cap1.toNat * 32)
        have hm2Buf : (lkExprPsetEntriesMem entries1 es1 ⋆
            (lkExprPsetHdrMem s entries1 cap1 len ⋆ tail1 ⋆ MultiHeapInv rt regs2 live2 ⋆
             Eq mObj)) m2 := by
          unfold lkExprPsetBufFoot at hm2; rw [ite_eq_right he1] at hm2
          dsimp only [tail1]; fperm hm2
        obtain ⟨R', hslot, _⟩ := lkExprPsetEntriesMem_focus_frame (m := m2) hidxB hm2Buf
        rw [Core.ProofsCoreAlgExprMap.bv64_mul32_eq idx (by omega)] at hslot
        unfold LkExprPairEntryVal.atPtr at hslot
        by_cases hst0 : ent.state = 0#64
        · clear ih hm2Buf hm2Hdr
          sym => fsteps_nogrp; ftactic =>
          clear hslot
          refine wp_call_m hInc lkIncSpec_mono (hInsSlot idx.toNat hidxB hst0)
            fun () m3 ⟨R2, hm3, hIncB⟩ => ?_
          refine wp_call_m hInc lkIncSpec_mono hIncB fun () m4 ⟨R3, hm4, hFin⟩ => ?_
          have hm4Buf : (lkExprPsetEntriesMem entries1 es1 ⋆
              (cell64 s entries1 ⋆ cell64 (s + 8#64) cap1 ⋆ cell64 (s + 16#64) len ⋆
               tail1 ⋆ MultiHeapInv rt regs2 live2 ⋆ R3)) m4 := by
            unfold lkExprPsetHdrMem lkExprPsetBufFoot at hm4
            rw [ite_eq_right he1] at hm4; dsimp only [tail1]; fperm hm4
          obtain ⟨R4', hslot4, hClose4⟩ := lkExprPsetEntriesMem_focus_frame (m := m4) hidxB hm4Buf
          rw [Core.ProofsCoreAlgExprMap.bv64_mul32_eq idx (by omega)] at hslot4 hClose4
          unfold LkExprPairEntryVal.atPtr at hslot4; clear hm4 hm4Buf hm3
          sym => fsteps; tactic =>
            rename_i hm5
            have hm5' := hClose4 (cell64 s entries1 ⋆ cell64 (s + 8#64) cap1 ⋆
              cell64 (s + 16#64) (len + 1#64) ⋆ tail1 ⋆ MultiHeapInv rt regs2 live2 ⋆ R3)
              ⟨a, b, ha, hb, 1#64⟩ _ (by unfold LkExprPairEntryVal.atPtr; fperm hm5)
            apply hFin
            change (MultiHeapInv rt regs2 live2 ⋆
              (cell64 s entries1 ⋆ cell64 (s + 8#64) cap1 ⋆ cell64 (s + 16#64) (len + 1#64)) ⋆
              (if entries1 = 0#64 then emp else lkExprPsetEntriesMem entries1
                (es1.set idx.toNat ⟨a, b, ha, hb, 1#64⟩) ⋆ tail1) ⋆ R3) _
            rw [ite_eq_right he1]; fperm hm5'
        · have hnext := ih (((idx + 1#64) &&& (cap1 - 1#64)), step + 1#64) (by dsimp only; omega)
            ⟨by dsimp only; omega, bv64_and_sub1_lt_mr _ _ hc1⟩
          clear ih hm2Buf hm2Hdr; sym => fsteps
      · have hult : step.ult cap1 = false := by simp [BitVec.ult, hslt]
        clear ih; sym => fsteps; tactic => exact hFullQ
    · by_cases hc0 : cap = 0#64
      · have he0 : entries = 0#64 := hec.mpr hc0; subst hc0; subst he0
        sym => fsteps_nogrp; ftactic =>
        clear hm1Hdr
        apply wp_call_of_spec; refine hRehash _ _ _ _ ?_
        dsimp only [vals, Arg.val, lkExprPsetRehashRcSpec]
        refine ⟨regs1, live, 0#64, 0#64, len, es, allocCap, Eq mObj, fun h => absurd rfl h,
          hm1Unp, fun ok m2 hok => ?_⟩
        rcases hok with ⟨rfl, _, hm2⟩ |
          ⟨rfl, hc1, hpow1, hleMax, hlenLt, regs2, ne, newEs, newAllocCap,
            hgeom2, hne0, _, hliveNone, hle1, hfit1, hesLen1, hcnt1, hst1, hmem1, hrc1, hac1,
            hm2⟩
        · sym => fsteps; tactic => exact hDoneNoMut 2#32 regs1 m2 (Or.inr rfl) hgeom1 hm2
        · have hm2Cap : (cell64 (s + 8#64) 16#64 ⋆
              (cell64 s ne ⋆ cell64 (s + 16#64) len ⋆ MultiHeapInv rt regs2
                (AllocMap.insert live ne newAllocCap) ⋆
                lkExprPsetBufFoot ne 16#64 newEs newAllocCap ⋆ Eq mObj)) m2 := by
            unfold lkExprPsetHdrMem at hm2; simp only [↓reduceIte] at hm2; fperm hm2
          sym => fsteps; tactic =>
            exact hJmain (16#64, regs2, AllocMap.insert live ne newAllocCap, ne, newEs,
              newAllocCap) m2
              ⟨⟨SameRegionsGeom.trans hgeom1 hgeom2, hne0, hc1, hesLen1, by dsimp only; decide,
                hle1, hfit1, by simp [AllocMap.insert], hcnt1, hmem1, fun h => absurd rfl h,
                fun _ => ⟨hliveNone, hlenLt, hst1, by simp⟩, by simpa using hm2⟩,
               fun _ => ⟨hpow1, hac1, hrc1⟩⟩
      · have he0 : entries ≠ 0#64 := fun h => hc0 (hec.mp h)
        sym => fsteps_nogrp; ftactic =>
        refine wp_join_state1 (t := i64) (α := JoinS) (fun st => st.1)
          (fun st m2 => lkExprPsetInsStateRcOk rt s regs live entries cap len es mObj
            st.2.1 st.2.2.1 st.2.2.2.1 st.1 st.2.2.2.2.1 st.2.2.2.2.2 m2)
          (fun _ st m2 h => hJmain st m2 h) (fun Jsub hJsub => ?_)
        by_cases hgrow : cap.ult ((len + 1#64) * 2#64) = true
        · sym => fsteps_nogrp; ftactic =>
          clear hm1Hdr
          apply wp_call_of_spec; refine hRehash _ _ _ _ ?_
          dsimp only [vals, Arg.val, lkExprPsetRehashRcSpec]
          refine ⟨regs1, live, entries, cap, len, es, allocCap, Eq mObj,
            fun h => let x := hes h; ⟨x.1, x.2.1, x.2.2.1, x.2.2.2.1, x.2.2.2.2.1, x.2.2.2.2.2.1⟩,
            hm1Unp, fun ok m2 hok => ?_⟩
          rcases hok with ⟨rfl, _, hm2⟩ |
            ⟨rfl, hc1, hpow1, hleMax, hlenLt, regs2, ne, newEs, newAllocCap,
              hgeom2, hne0, _, hliveNone, hle1, hfit1, hesLen1, hcnt1, hst1, hmem1, hrc1, hac1,
              hm2⟩
          · sym => fsteps; tactic => exact hDoneNoMut 2#32 regs1 m2 (Or.inr rfl) hgeom1 hm2
          · have hm2Cap : (cell64 (s + 8#64) (cap <<< 1#64) ⋆
                (cell64 s ne ⋆ cell64 (s + 16#64) len ⋆ MultiHeapInv rt regs2
                  ((AllocMap.insert live ne newAllocCap).erase entries) ⋆
                  lkExprPsetBufFoot ne (cap <<< 1#64) newEs newAllocCap ⋆ Eq mObj)) m2 := by
              unfold lkExprPsetHdrMem at hm2; rw [ite_eq_right he0] at hm2; fperm hm2
            have hliveNew := allocMap_live_new_mr (newCap := newAllocCap) hliveNone
              (fun h => (hes h).2.2.2.2.2.1); rw [ite_eq_right he0] at hliveNew
            sym => fsteps; tactic =>
              exact hJsub (cap <<< 1#64, regs2,
                (AllocMap.insert live ne newAllocCap).erase entries, ne, newEs, newAllocCap) m2
                ⟨⟨SameRegionsGeom.trans hgeom1 hgeom2, hne0, hc1, hesLen1,
                  by change (cap <<< 1).toNat < 2 ^ 58; omega, hle1, hfit1, hliveNew, hcnt1, hmem1,
                  fun _ hno => absurd hgrow (by rw [hno]; decide),
                  fun _ => ⟨hliveNone, hlenLt, hst1, by rw [ite_eq_right he0]⟩,
                  by rw [ite_eq_right he0] at hm2; exact hm2⟩,
                 fun _ => ⟨hpow1, hac1, hrc1⟩⟩
        · have hgrowF : cap.ult ((len + 1#64) * 2#64) = false := Bool.eq_false_iff.mpr hgrow
          obtain ⟨hesLen, hcapLt, _, hcapLe, hfit, hliveOld, _⟩ := hes he0
          sym => fsteps; tactic =>
            exact hJsub (cap, regs1, live, entries, es, allocCap) m1
              ⟨⟨hgeom1, he0, hc0, hesLen, hcapLt, hcapLe, hfit, hliveOld, by rw [ite_eq_right he0],
                fun _ _ _ _ => ⟨fun h => ⟨he0, h⟩, fun h => h.2⟩,
                fun _ _ => ⟨rfl, rfl, rfl, rfl⟩,
                fun h => h.elim (fun h0 => absurd h0 hc0) (fun hg => absurd hg hgrow), hm1Unp⟩,
               fun h => h.elim (fun h0 => absurd h0 hc0) (fun hg => absurd hg hgrow)⟩
  · sym => fsteps_nogrp; ftactic =>
    refine wp_pset_ternary_mr 2#32
      (by sym => fsteps; tactic =>
        have h := sep_eq_unpack_mr hmR hm1
        exact hDoneNoMut 2#32 regs1 m1 (Or.inr rfl) hgeom1 (by fperm h))
      (fun J hJ => by sym => fsteps; tactic => exact ⟨rfl, rfl⟩)
  · sym => fsteps_nogrp; ftactic =>
    refine wp_pset_ternary_mr 0#32
      (by sym => fsteps; tactic =>
        have h := sep_eq_unpack_mr hmR hm1
        exact hDoneNoMut 0#32 regs1 m1 (Or.inl rfl) hgeom1 (by fperm h))
      (fun J hJ => by sym => fsteps; tactic => exact ⟨rfl, rfl⟩)

end

/-! ## 4. `#assert_std3` Axiom Hygiene Guards (100% Direct Public Coverage) -/

#assert_std3 LkMapHeapRcWfLe
#assert_std3 lkExprMapInsertAfterRcLeSpec
#assert_std3 lkExprMapInsertRcLeSpec
#assert_std3 lk_expr_map_insert_rc_le_wp
#assert_std3 lkExprMapFindRcLeSpec
#assert_std3 lk_expr_map_find_rc_le_wp
#assert_std3 lkExprPsetContainsOrderedRcLeSpec
#assert_std3 lk_expr_pset_contains_ordered_rc_le_wp
#assert_std3 lkExprPsetContainsRcLeSpec
#assert_std3 lk_expr_pset_contains_rc_le_wp
#assert_std3 lkExprPsetInsertRcLeSpec
#assert_std3 lk_expr_pset_insert_rc_le_wp

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeMapRc
