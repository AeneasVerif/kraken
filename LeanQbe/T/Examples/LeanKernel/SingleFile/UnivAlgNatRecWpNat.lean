/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgNatRecWpBase
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgNatRecWpMpzAdd
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgNatRecWpMpzDiv
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgNatRecWpMpzPow
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgNatRecWpMpzBit
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicUnifiedWpCore
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpState
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.Join
import LeanQbe.T.WPLemmas
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Wave-E3 Real Compiled C0 Nat/MPZ & Literal-to-Ctor WPs (`SingleFile/UnivAlgNatRecWpNat`)

Architecture-free (`0` ISA imports, `0` `@[extern]`, `0` `unsafe`, `0` `maxHeartbeats`, `<= std3`,
`#assert_std3` on 100% of public declarations, `0` `sorry`) real compiled C0 WP proofs over
`LkTwoZoneExtInv` + `LkRcInv` + `SfUnifiedTcInvAt` for ALL `4` Nat/MPZ & literal-to-ctor target
functions (`ZERO` mocks, `ZERO` `Env.override` shadowing):

1. **`lk_expr_to_nat_val`** (`lkExprToNatValLiveSpec`, `lk_expr_to_nat_val_live_wp`,
   `sfu_exprToNatVal_ok`): read-only (`H' = H`, `m' = m`) real compiled C0 WP extracting `val` from
   `.lit (.natVal n)` or `.const Nat.zero []` with exact `LiveNatIn`, reachability, and
   `TrExprS → e' = trNatLit n`.
2. **`lk_nat_lit_to_ctor`** (`lkNatLitToCtorLiveSpec`, `lk_nat_lit_to_ctor_live_wp`,
   `sfu_natLitToCtor_ok`): real compiled C0 WP unconditionally preserving STRICT `LkAlgHeapInv` /
   `SfUnifiedTcInvAt`, exact `LkRcInv` (`R` on OOM/null, `rcAdd1 R r` on fresh owned `r ≠ 0`),
   and 19-rule `IsDefEqCastB` (`r' = e'`).
3. **`lk_nat_succ`** (`lkAlgLe_natSucc_alg`, `lkAlg_natSucc_alg`, `sfuLe_natSucc_ok`,
   `sfu_natSucc_ok`): lifts our real compiled C0 `lk_nat_succ_view_wp` onto inductive `0`-extra-hyp
   `LkAlgHeapInvLe` / `SfUnifiedTcInvAtLe` AND strict `LkAlgHeapInv` / `SfUnifiedTcInvAt` under
   `limbLenNat (n + 1) ≠ lkMaxMpzLimbs` (exact boundary guard; overflow forces `p = 0#64 ∧ H' = H`).
4. **`lk_reduce_nat_binop`** (`lkReduceNatBinopLiveSpec`, `lk_reduce_nat_binop_live_wp`,
   `lkAlgLe_reduceNatBinop_alg`, `sfuLe_reduceNatBinop_ok`, `sfu_reduceNatBinop_ok`): real compiled
   C0 WP dispatching ALL `14` kernel `Nat` operations (`BEQ`, `BLE`, `ADD`, `SUB`, `MUL`, `DIV`,
   `MOD`, `GCD`, `POW`, `LAND`, `LOR`, `XOR`, `SHL`, `SHR`) with unconditional `0`-extra-hyp
   inductive `LkAlgHeapInvLe` / `SfUnifiedTcInvAtLe`, strict `LkAlgHeapInv` / `SfUnifiedTcInvAt`
   (unconditional for all `10` non-growing ops and under `lkNatBinOpStrictOk op n1 n2` using
   `≠ lkMaxMpzLimbs` for `ADD`/`MUL`/`POW`/`SHL`), AND explicit overflow `res = 0#64 ∧ H' = H`!
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgNatRecWpNat

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open LeanQbe.T.Std.BigNum LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum
open LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.MpzBridge
open LeanQbe.T.Examples.LeanKernel.Runtime.Spec
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObjDec
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsMpzBridge
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsMpzBridge2
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsTwoZoneExt
open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Core.ProofsTwoZone
open LeanQbe.T.Examples.LeanKernel.Core.ProofsExprCtors
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgExprHelpers
open LeanQbe.T.Examples.LeanKernel.Env.Spec
open LeanQbe.T.Examples.LeanKernel.Env.WhnfLit
open LeanQbe.T.Examples.LeanKernel.Spec
open LeanQbe.T.Examples.LeanKernel.Spec.Model
open LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaCastCore
open LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaSound
open LeanQbe.T.Examples.LeanKernel.TypeChecker.Spec
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineProofs
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpState
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpState2
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpFullCic
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivHeapDen
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicRuntimeWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicRuntimeWpCore
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpZoneEx
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpCtors
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpCacheBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpInv
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpFreshRc
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpState
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcWhnfDeepWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcWhnfDeepWpInstBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicUnifiedWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicUnifiedWpCore
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgNatRecWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgNatRecWpMpzAdd
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgNatRecWpMpzDiv
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgNatRecWpMpzPow
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgNatRecWpMpzBit
open scoped LeanQbe.T.FC

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivAlgNatRecWpNat leaked arch imports: {arch.toList}"

/-! ## 0. Private Helpers for `wp` Calls, Heap Reach Composition, & `SfUnifiedTcInvAt` Repack -/

private theorem wp_call_spec_an {Γ : Env} {nm : Sym} {as bs rs : List Ty} {S : Spec as bs}
    (h : Γ.Has nm S) {xs : Tup (Arg Val) as} {k : Tup Val bs → Expr Val Cont rs}
    {m : Mem 64} {Q : Post rs} {X : XPost}
    (hs : S (vals xs) m (fun r m' => wp Γ Q X (k r) m') X) :
    wp Γ Q X (.call nm xs k) m :=
  wp_call_of_spec xs k (h _ _ _ _ hs)

private theorem wp_call_cps_an {Γ : Env} {nm : Sym} {as bs rs : List Ty} {S : Spec as bs}
    (h : Γ.Has nm S) (hX : S.XFree) {xs : Tup (Arg Val) as} {k : Tup Val bs → Expr Val Cont rs}
    {m : Mem 64} {Q : Post rs} {X : XPost}
    (hs : lkCps S (vals xs) (fun r m' => wp Γ Q X (k r) m') m) :
    wp Γ Q X (.call nm xs k) m :=
  wp_call_of_spec xs k (h _ _ _ _ (hX _ _ _ _ _ hs))

private theorem heapLe_trans_leOn_an {H H1 H2 : LkHeapMap} {R : BitVec 64 → Nat}
    (hnd : LkHeapNoDanglingH H) (hRlive : ∀ p, rcSupp R p → LkLiveObjAtH H p)
    (hle1 : H ⊆_heap H1) (hle2 : LkHeapLeOn (HeapReach H1 (rcSupp R)) H1 H2) :
    LkHeapLeOn (HeapReach H (rcSupp R)) H H2 := by
  have hfp : LiveFootprint H (HeapReach H (rcSupp R)) := liveFootprint_reach hnd hRlive
  have hreach : ∀ p, HeapReach H (rcSupp R) p → HeapReach H1 (rcSupp R) p := fun p hp =>
    heapReach_of_heapLeOn hfp hle1.to_on (fun _ h => TwoZoneReach.root h) p hp
  exact hle1.to_on.trans (hle2.anti hreach)

private theorem heapNone_of_le_an {H H1 : LkHeapMap} {p : BitVec 64}
    (hle : H ⊆_heap H1) (hnone : H1 p = none) : H p = none := by
  cases h : H p with
  | none => rfl
  | some o =>
    obtain ⟨o1, ho1, _⟩ := hle p o trivial h
    rw [hnone] at ho1; cases ho1

private theorem liveNatIn_ne_one_pos_an {H : LkHeapMap} {v : BitVec 64} {n : Nat}
    (hv : LiveNatIn H v n) (hne1 : v ≠ 1#64) : 0 < n := by
  cases n with
  | zero =>
    exfalso
    rcases hv with (⟨_, rfl⟩ | ⟨hgt, _⟩) | ⟨hgt, _⟩
    · exact hne1 rfl
    · omega
    · omega
  | succ _ => exact Nat.succ_pos _

private theorem lkExpr_const_natZero_eq :
    LkExpr.const (.str (.str .anonymous (lkAsciiPackedBytes 3 0x000000000074614E#64))
      (lkAsciiPackedBytes 4 0x000000006F72657A#64)) [] =
    .const (lkStrName2 "Nat" "zero") [] := by
  rw [lkAsciiPackedBytes_nat, lkAsciiPackedBytes_zero]; rfl

private theorem lkExpr_const_natSucc_eq :
    LkExpr.const (.str (.str .anonymous (lkAsciiPackedBytes 3 0x000000000074614E#64))
      (lkAsciiPackedBytes 4 0x0000000063637573#64)) [] =
    .const (lkStrName2 "Nat" "succ") [] := by
  rw [lkAsciiPackedBytes_nat, lkAsciiPackedBytes_succ]; rfl

private theorem lkExpr_const_boolTrue_eq :
    LkExpr.const (.str (.str .anonymous (lkAsciiPackedBytes 4 0x000000006C6F6F42#64))
      (lkAsciiPackedBytes 4 0x0000000065757274#64)) [] =
    .const (lkStrName2 "Bool" "true") [] := by
  rw [lkAsciiPackedBytes_bool, lkAsciiPackedBytes_true]; rfl

private theorem lkExpr_const_boolFalse_eq :
    LkExpr.const (.str (.str .anonymous (lkAsciiPackedBytes 4 0x000000006C6F6F42#64))
      (lkAsciiPackedBytes 5 0x00000065736C6166#64)) [] =
    .const (lkStrName2 "Bool" "false") [] := by
  rw [lkAsciiPackedBytes_bool, lkAsciiPackedBytes_false]; rfl

private theorem rcAdd1_tot_eq_an (R_base R_env R : BitVec 64 → Nat) (x : BitVec 64) :
    rcAdd1 (fun p => R_base p + rcFull R_env R p) x =
      (fun p => R_base p + rcFull R_env (rcAdd1 R x) p) := by
  funext p; unfold rcAdd1 rcFull
  by_cases h : p = x <;> simp [h] <;> omega

private theorem lkInDeg_perm_an {H : LkHeapMap} {xs ys : List (BitVec 64)}
    (hperm : xs.Perm ys) (p : BitVec 64) : lkInDeg H xs p = lkInDeg H ys p := by
  induction hperm with
  | nil => rfl
  | cons _ _ ih => simp only [lkInDeg, ih]
  | swap _ _ _ => simp only [lkInDeg]; omega
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

private theorem lkFresh_expr_no_mdata_an {H0 H : LkHeapMap}
    (hobj : ∀ q o, H q = some o → H0 q = none → LkFreshObjWf H0 H q o) :
    ∀ {e : LkExpr} {p : BitVec 64}, H0 p = none → LiveExprIn H p e →
      lkMDataDepth e = 0 ∧ LkExprEmptyMData e := by
  have hfrChild : ∀ {p c e' o}, H0 p = none → H p = some o → c ∈ o.pay.children →
      LiveExprIn H c e' → H0 c = none := fun {p c e' o} hp ho hc he' => by
    rcases (hobj p o ho hp).2.2.2.2.2 c hc with h0 | hsc | ⟨hnone, _⟩
    · exact absurd h0 (UnivTcCicRuntimeWpBase.liveExprIn_heap_some he').1
    · rw [(UnivTcCicRuntimeWpBase.liveExprIn_heap_some he').2.1] at hsc; cases hsc
    · exact hnone
  intro e
  induction e with
  | bvar _ | fvar _ | mvar _ | sort _ | const _ _ | lit _ =>
    intro _ _ _; exact ⟨rfl, trivial⟩
  | app f a ihf iha =>
    intro p hp ⟨fp, ap, hc, hf, ha⟩
    rcases hc with ⟨_, _, ⟨o, ho, _, _, hpay⟩ | ⟨_, hp0, _⟩⟩
    · have h1 := ihf (hfrChild hp ho (by rw [hpay]; simp [LkObjPayload.children]) hf) hf
      have h2 := iha (hfrChild hp ho (by rw [hpay]; simp [LkObjPayload.children]) ha) ha
      exact ⟨rfl, ⟨h1.2, h2.2⟩⟩
    · cases hp0
  | lam _ t b _ iht ihb | forallE _ t b _ iht ihb =>
    intro p hp ⟨_, tp, bp, hc, _, ht, hb⟩
    rcases hc with ⟨_, _, ⟨o, ho, _, _, hpay⟩ | ⟨_, hp0, _⟩⟩
    · have h1 := iht (hfrChild hp ho (by rw [hpay]; simp [LkObjPayload.children]) ht) ht
      have h2 := ihb (hfrChild hp ho (by rw [hpay]; simp [LkObjPayload.children]) hb) hb
      exact ⟨rfl, ⟨h1.2, h2.2⟩⟩
    · cases hp0
  | letE _ t v b _ iht ihv ihb =>
    intro p hp ⟨_, tp, vp, bp, hc, _, ht, hv, hb⟩
    rcases hc with ⟨_, _, ⟨o, ho, _, _, hpay⟩ | ⟨_, hp0, _⟩⟩
    · have h1 := iht (hfrChild hp ho (by rw [hpay]; simp [LkObjPayload.children]) ht) ht
      have h2 := ihv (hfrChild hp ho (by rw [hpay]; simp [LkObjPayload.children]) hv) hv
      have h3 := ihb (hfrChild hp ho (by rw [hpay]; simp [LkObjPayload.children]) hb) hb
      exact ⟨rfl, ⟨h1.2, h2.2, h3.2⟩⟩
    · cases hp0
  | mdata _ _ =>
    intro p hp ⟨_, _, hc, _, _⟩
    rcases hc with ⟨_, _, ⟨o, ho, htag, _, _⟩ | ⟨_, hp0, _⟩⟩
    · exact absurd (BitVec.eq_of_toNat_eq (by simpa using htag)) (hobj p o ho hp).2.2.1
    · cases hp0
  | proj _ _ _ ihe =>
    intro p hp ⟨_, _, ep, hc, _, _, he⟩
    rcases hc with ⟨_, _, ⟨o, ho, _, _, hpay⟩ | ⟨_, hp0, _⟩⟩
    · have h1 := ihe (hfrChild hp ho (by rw [hpay]; simp [LkObjPayload.children]) he) he
      exact ⟨rfl, h1.2⟩
    · cases hp0

private theorem lkFreshRcOk_to_algLe {M : Nat} {H0 H : LkHeapMap} {R0 : BitVec 64 → Nat}
    {roots : List (BitVec 64)}
    (hinv : LkAlgHeapInvLe M H0 R0) (hfr : LkFreshRcOk H0 H roots) :
    LkAlgHeapInvLe M H (fun p => R0 p + roots.count p) ∧
    (LkHeapMpzBoundWf H0 → LkAlgHeapInv M H (fun p => R0 p + roots.count p)) := by
  obtain ⟨hwf0, hnd0, hmd0, hmpz0, hmpzLe0, hcs0, ⟨addrs0, hacc0⟩, hR0live⟩ := hinv
  have hcsH : ∀ q o, H q = some o → LkObjCsSzWf o := lkFreshRcOk_to_csSzWf hcs0 hfr
  obtain ⟨h0Sub, _, _, _, _, hFrObj, _, _, hRootsFr, addrs, hndA, hdomA, hFrRc⟩ := hfr
  have hwfH : LkHeapWf H := fun p o hp => by
    cases h0 : H0 p with
    | some o0 => exact hwf0 p o0 h0
    | none => exact ⟨(hFrObj p o hp h0).1, (hFrObj p o hp h0).2.1⟩
  have hliveUp : ∀ p, LkLiveObjAtH H0 p → LkLiveObjAtH H p := fun p hp =>
    hp.elim Or.inl fun h1 => h1.elim (Or.inr ∘ Or.inl) fun ⟨o, ho⟩ =>
      Or.inr (Or.inr ⟨o, (h0Sub p o ho).2.2⟩)
  have hndH : LkHeapNoDanglingH H := fun p o hp c hc => by
    cases h0 : H0 p with
    | some o0 =>
      have hoEq : o = o0 := Option.some.inj (hp.symm.trans (h0Sub p o0 h0).2.2)
      subst hoEq; exact hliveUp c (hnd0 p o h0 c hc)
    | none =>
      rcases (hFrObj p o hp h0).2.2.2.2.2 c hc with rfl | hsc | ⟨_, oc, hoc⟩
      · exact Or.inl rfl
      · exact Or.inr (Or.inl hsc)
      · exact Or.inr (Or.inr ⟨oc, hoc⟩)
  have hmdH : ∀ q e, LiveExprIn H q e → lkMDataDepth e ≤ M ∧ LkExprEmptyMData e := fun q e he => by
    cases h0 : H0 q with
    | none =>
      have ⟨hd, hem⟩ := lkFresh_expr_no_mdata_an hFrObj h0 he
      exact ⟨by omega, hem⟩
    | some oq =>
      have hmono : LkHeapMonoOn (LkLiveObjAt H0) H H0 := fun r obj hr hobj => by
        cases h0r : H0 r with
        | some o0 =>
          have heq := (h0Sub r o0 h0r).2.2; rw [hobj] at heq; cases heq
          exact ⟨obj, rfl, rfl, rfl, rfl⟩
        | none =>
          have hw := hFrObj r obj hobj h0r
          rcases hr with r0 | rsc | ⟨o0, ho0⟩
          · exact absurd r0 hw.1
          · rw [hw.2.1] at rsc; cases rsc
          · rw [h0r] at ho0; cases ho0
      have hcl : TwoZoneClosed H LkPersistMap.empty (LkLiveObjAt H0) := by
        intro r s hr hedge
        have hEdgeO : ∃ o, H r = some o ∧ s ∈ o.pay.children ∧ r ≠ 0#64 ∧
            isTaggedScalar r = false := by
          rcases hedge with ⟨_, objs, sc, hc, hs⟩ | ⟨elems, ha, hs⟩
          · rcases hc with ⟨hr0, hrns, ⟨obj, hobj, _, _, hpay⟩ | ⟨_, hp, _⟩⟩
            · exact ⟨obj, hobj, by rw [hpay]; exact hs, hr0, hrns⟩
            · cases hp
          · rcases ha with ⟨hr0, hrns, ⟨obj, _, hobj, _, hpay⟩ | ⟨_, _, _, hp, _⟩⟩
            · exact ⟨obj, hobj, by rw [hpay]; exact hs, hr0, hrns⟩
            · cases hp
        obtain ⟨o, hHr, hsIn, hr0, hrns⟩ := hEdgeO
        rcases hr with r0 | rsc | ⟨o0, ho0⟩
        · exact absurd r0 hr0
        · rw [hrns] at rsc; cases rsc
        · have heq := (h0Sub r o0 ho0).2.2; rw [hHr] at heq; cases heq
          exact hnd0 r o ho0 s hsIn
      exact hmd0 q e (lkExpr_realizes_monoOn hmono hcl (Or.inr (Or.inr ⟨oq, h0⟩)) he)
  have hmpzH : LkHeapMpzWf H := fun p o a s d ls c hp hpay => by
    cases h0 : H0 p with
    | some o0 =>
      have hoEq : o = o0 := Option.some.inj (hp.symm.trans (h0Sub p o0 h0).2.2)
      subst hoEq; exact hmpz0 p o a s d ls c h0 hpay
    | none => exact absurd hpay ((hFrObj p o hp h0).2.2.2.1 a s d ls c)
  have hmpzLeH : LkHeapMpzBoundLe H := fun p o a s d ls c hp hpay => by
    cases h0 : H0 p with
    | some o0 =>
      have hoEq : o = o0 := Option.some.inj (hp.symm.trans (h0Sub p o0 h0).2.2)
      subst hoEq; exact hmpzLe0 p o a s d ls c h0 hpay
    | none => exact absurd hpay ((hFrObj p o hp h0).2.2.2.1 a s d ls c)
  have hInDegFresh : ∀ (xs : List (BitVec 64)) (p : BitVec 64) (op : LkHeapObj),
      (∀ x ∈ xs, ∃ o, H x = some o) → H p = some op → H0 p = none →
      lkInDeg H xs p = lkFreshMapRefs H0 H xs p := by
    intro xs p op hdom hp hp0
    induction xs with
    | nil => rfl
    | cons a tl ih =>
      obtain ⟨oa, hoa⟩ := hdom a List.mem_cons_self
      simp only [lkInDeg, lkFreshMapRefs, List.map_cons, List.sum_cons, lkFreshObjRefs, hoa]
      cases ha0 : H0 a with
      | none =>
        simp only [Option.isNone_none, ↓reduceIte]
        rw [ih (fun x hx => hdom x (List.mem_cons_of_mem _ hx))]; rfl
      | some oa0 =>
        have hoaEq : oa = oa0 := Option.some.inj (hoa.symm.trans (h0Sub a oa0 ha0).2.2)
        subst hoaEq
        have hcnt0 : oa.pay.children.count p = 0 := List.count_eq_zero.mpr fun hmem => by
          rcases hnd0 a oa ha0 p hmem with h0 | hsc | ⟨_, hop0⟩
          · exact (hFrObj p op hp hp0).1 h0
          · rw [(hFrObj p op hp hp0).2.1] at hsc; exact Bool.noConfusion hsc
          · rw [hp0] at hop0; cases hop0
        simp only [Option.isNone_some, Bool.false_eq_true, ↓reduceIte, hcnt0, Nat.zero_add]
        exact ih (fun x hx => hdom x (List.mem_cons_of_mem _ hx))
  have hInDegOld : ∀ (xs : List (BitVec 64)) (p : BitVec 64) (o0 : LkHeapObj),
      (∀ x ∈ xs, ∃ o, H x = some o) → H0 p = some o0 →
      lkInDeg H xs p = lkInDeg H0 (xs.filter fun q => (H0 q).isSome) p := by
    intro xs p o0 hdom hp0
    induction xs with
    | nil => rfl
    | cons a tl ih =>
      obtain ⟨oa, hoa⟩ := hdom a List.mem_cons_self
      simp only [lkInDeg, hoa, List.filter_cons]
      cases ha0 : H0 a with
      | none =>
        have hcnt0 : oa.pay.children.count p = 0 := List.count_eq_zero.mpr fun hmem => by
          rcases (hFrObj a oa hoa ha0).2.2.2.2.2 p hmem with h0 | hsc | ⟨hnone, _⟩
          · exact (hwf0 p o0 hp0).1 h0
          · rw [(hwf0 p o0 hp0).2] at hsc; exact Bool.noConfusion hsc
          · rw [hp0] at hnone; cases hnone
        simp [Option.isSome_none, hcnt0, ih (fun x hx => hdom x (List.mem_cons_of_mem _ hx))]
      | some oa0 =>
        have hoaEq : oa = oa0 := Option.some.inj (hoa.symm.trans (h0Sub a oa0 ha0).2.2)
        subst hoaEq
        simp only [Option.isSome_some, ↓reduceIte, lkInDeg, ha0,
          ih (fun x hx => hdom x (List.mem_cons_of_mem _ hx))]
  have hFiltPerm : (addrs.filter fun q => (H0 q).isSome).Perm addrs0 :=
    (List.perm_ext_iff_of_nodup (hndA.filter _) hacc0.1).mpr fun q => by
      simp only [List.mem_filter, Option.isSome_iff_exists, ← hdomA q, ← hacc0.2.1 q]
      exact ⟨fun ⟨_, h0⟩ => h0, fun ⟨o0, ho0⟩ => ⟨⟨o0, (h0Sub q o0 ho0).2.2⟩, ⟨o0, ho0⟩⟩⟩
  have hLeOut : LkAlgHeapInvLe M H (fun p => R0 p + roots.count p) :=
    ⟨hwfH, hndH, hmdH, hmpzH, hmpzLeH, hcsH, ⟨addrs, hndA, hdomA, fun p o hp => by
      cases hp0 : H0 p with
      | some o0 =>
        have hoEq : o = o0 := Option.some.inj (hp.symm.trans (h0Sub p o0 hp0).2.2)
        subst hoEq
        have hrcCnt0 : roots.count p = 0 := List.count_eq_zero.mpr fun hmem => by
          rcases hRootsFr p hmem with h0 | hsc | ⟨hnone, _⟩
          · exact (hwf0 p o hp0).1 h0
          · rw [(hwf0 p o hp0).2] at hsc; exact Bool.noConfusion hsc
          · rw [hp0] at hnone; cases hnone
        have hindEq : lkInDeg H addrs p = lkInDeg H0 addrs0 p :=
          (hInDegOld addrs p o (fun x hx => (hdomA x).mpr hx) hp0).trans
            (lkInDeg_perm_an hFiltPerm p)
        dsimp only; rw [hindEq, hrcCnt0, Nat.add_zero]; exact hacc0.2.2 p o hp0
      | none =>
        have hR0z : R0 p = 0 := by
          by_cases hz : R0 p = 0
          · exact hz
          · exfalso
            rcases hR0live p (Nat.pos_of_ne_zero hz) with h0 | hsc | ⟨o0, ho0⟩
            · exact (hFrObj p o hp hp0).1 h0
            · rw [(hFrObj p o hp hp0).2.1] at hsc; exact Bool.noConfusion hsc
            · rw [hp0] at ho0; cases ho0
        have hindEq := hInDegFresh addrs p o (fun x hx => (hdomA x).mpr hx) hp hp0
        rcases hFrRc p o hp hp0 with hsk | ⟨_, _, heq⟩
        · exact Or.inl hsk
        · right; dsimp only; rw [hindEq, hR0z, Nat.zero_add]
          simp only [List.count_nil, Nat.add_zero, lkFreshMapRefs, List.map_nil, List.sum_nil]
            at heq
          unfold lkFreshMapRefs; omega⟩,
     fun p hsupp => by
      unfold rcSupp at hsupp; dsimp only at hsupp
      by_cases h1 : 0 < R0 p
      · exact hliveUp p (hR0live p h1)
      · have h2 : 0 < roots.count p := by omega
        rcases hRootsFr p (List.count_pos_iff.mp h2) with rfl | hsc | ⟨_, o, ho⟩
        · exact Or.inl rfl
        · exact Or.inr (Or.inl hsc)
        · exact Or.inr (Or.inr ⟨o, ho⟩)⟩
  refine ⟨hLeOut, fun hmpzB0 => hLeOut.to_strict fun p o a s d ls c hp hpay => ?_⟩
  cases h0 : H0 p with
  | some o0 =>
    have hoEq : o = o0 := Option.some.inj (hp.symm.trans (h0Sub p o0 h0).2.2)
    subst hoEq; exact hmpzB0 p o a s d ls c h0 hpay
  | none => exact absurd hpay ((hFrObj p o hp h0).2.2.2.1 a s d ls c)

private theorem lkAlg_mkConstStr2_nil_step_le {M : Nat} {rt l1 w1 l2 w2 : BitVec 64}
    {H : LkHeapMap} {R : BitVec 64 → Nat} {ext : AllocMap} {F : Mem 64 → Prop} {m : Mem 64}
    {Q : Post [i64]} {X : XPost}
    (hl1 : l1.toNat ≤ 8) (hl2 : l2.toNat ≤ 8)
    (hExtFr : LkExtFramed ext F) (hinv : LkAlgHeapInvLe M H R)
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m)
    (hQ : ∀ p H' m',
      ((p = 0#64 ∧ H ⊆_heap H' ∧ LkAlgHeapInvLe M H' R ∧
        (LkHeapMpzBoundWf H → LkAlgHeapInv M H' R) ∧
        (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆ F) m') ∨
       (p ≠ 0#64 ∧ H ⊆_heap H' ∧ H p = none ∧
        LkAlgHeapInvLe M H' (rcAdd1 R p) ∧
        (LkHeapMpzBoundWf H → LkAlgHeapInv M H' (rcAdd1 R p)) ∧
        LiveExprIn H' p
          (.const (.str (.str .anonymous (lkAsciiPackedBytes l1.toNat w1))
            (lkAsciiPackedBytes l2.toNat w2)) []) ∧
        (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆ F) m')) → Q (p, ()) m') :
    lkMkConstStr2ExtSpec (rt, l1, w1, l2, w2, 1#64, ()) m Q X := by
  have hcs := hinv.2.2.2.2.2.1
  have hFr0 : LkFreshRcOk H H [1#64] :=
    lkFreshRcOk_add_scalar (s := 1#64) (Or.inr (by decide)) (lkFreshRcOk_init hm)
  refine lkFresh_mkConstStr2_step hl1 hl2 hExtFr hcs hFr0 (us := []) rfl (fun _ h => by cases h)
    hm fun p H' m' hres => ?_
  rcases hres with ⟨rfl, hFr', hm'⟩ | ⟨hp0, hle', hFr', hE', _, hm'⟩
  · obtain ⟨hLe', hSt'⟩ := lkFreshRcOk_to_algLe hinv hFr'
    have hEqR : (fun q => R q + ([] : List (BitVec 64)).count q) = R := by funext q; simp
    rw [hEqR] at hLe' hSt'
    exact hQ 0#64 H' m' (Or.inl ⟨rfl, lkFreshRcOk_to_heapLe hFr', hLe', hSt', hm'⟩)
  · obtain ⟨hLe', hSt'⟩ := lkFreshRcOk_to_algLe hinv hFr'
    have hEqR : (fun q => R q + [p].count q) = rcAdd1 R p := by
      funext q; unfold rcAdd1; by_cases hqp : q = p
      · subst hqp; simp
      · simp [hqp, Ne.symm hqp]
    rw [hEqR] at hLe' hSt'
    have hHpNone : H p = none := by
      obtain ⟨_, _, _, _, _, _, _, _, hRootsFr, _⟩ := hFr'
      rcases hRootsFr p (by simp) with h0 | hsc | ⟨hnone, _⟩
      · exact absurd h0 hp0
      · have hns := (UnivTcCicRuntimeWpBase.liveExprIn_heap_some hE').2.1
        rw [hns] at hsc; cases hsc
      · exact hnone
    exact hQ p H' m' (Or.inr ⟨hp0, hle', hHpNone, hLe', hSt', hE', hm'⟩)

private theorem sfu_repack_alg_leOn {InBound bud env oc lkenv v okV}
    {cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV} {Ψ fvSt H H' R R' A F Δ lps k}
    {dyn : SfTcDyn} {cs : SfTcCaches} {R_pin : BitVec 64 → Nat} {m' : Mem 64}
    (hFr : LkExtFramed A F) (hdisjA : ∀ p, cs.bufLive p = none ∨ A p = none)
    (hndH : LkHeapNoDanglingH H)
    (hRlive : ∀ p, rcSupp (fun q => (rcUnit dyn.head q + sfTcCachesMapRc cs q + R_pin q) +
      rcFull cfg.R_env R q) p → LkLiveObjAtH H p)
    (hcs : SfUnifiedCachesWf InBound bud env oc lkenv lps v fvSt H R_pin cs)
    (hfl : dyn.fl.toNat ≤ k)
    (hcompat : SfCtxCompatCastB InBound bud env oc lkenv lps v fvSt Δ)
    (hndV : VLCtx.FVarsNodup Δ.entries)
    (hch : LiveVLCtxChainWfCastB InBound bud env oc lkenv lps v H dyn.head Δ.entries)
    (hlp : LiveLpsIn H dyn.lpP lps)
    (hrlp : dyn.lpP = 1#64 ∨ HeapReach H (rcSupp (fun q => R_pin q + cfg.R_env q)) dyn.lpP)
    (hleTot : LkHeapLeOn
      (HeapReach H (rcSupp (fun q => (rcUnit dyn.head q + sfTcCachesMapRc cs q + R_pin q) +
        rcFull cfg.R_env R q))) H H')
    (hAlg' : LkAlgHeapInv cfg.base.M H'
      (fun q => (rcUnit dyn.head q + sfTcCachesMapRc cs q + R_pin q) + rcFull cfg.R_env R' q))
    (hm' : (LkTwoZoneExtInv cfg.base.rt H' LkPersistMap.empty (allocMapUnion cs.bufLive A) ⋆
      lkTypeCheckerMem cfg.base.tc cfg.base.st dyn.head dyn.numIdx cfg.base.pool cfg.base.defSafety
        dyn.er dyn.lpP dyn.recD dyn.maxRecD dyn.fl dyn.err dyn.pad dyn.d1 dyn.d2 dyn.dn
        cfg.base.hooks cfg.base.natMax ⋆
      cell64 cfg.base.st cfg.base.rt ⋆ cell64 (cfg.base.st + 8#64) cfg.base.pool ⋆
      cell64 (cfg.base.st + 16#64) cfg.base.envP ⋆ region (cfg.base.st + 24#64) 16 ⋆
      cs.mem cfg.base.st ⋆
      cell64 (cfg.base.st + 208#64) (lkTcEnvVerTag cfg.base.envP cfg.base.envVer) ⋆
      lkEnvLiveMemVerCov H cfg.R_env cfg.base.envP cfg.base.envVer lkenv ⋆
      SfUnifiedHooksMem cfg Ψ ⋆ F) m') :
    LkHeapLeOn (sfRcReach cfg H R) H H' ∧ SfUnifiedTcInvAt cfg Ψ fvSt H' (R', A, F) Δ lps k m' := by
  let R_tot : BitVec 64 → Nat :=
    fun q => (rcUnit dyn.head q + sfTcCachesMapRc cs q + R_pin q) + rcFull cfg.R_env R q
  obtain ⟨hwf', hnd', htc', hmpz', hmpzB', hcs0', hrc', hRlive'⟩ := hAlg'
  have hleRc : LkHeapLeOn (sfRcReach cfg H R) H H' :=
    LkHeapLeOn.anti (heapReach_mono_root fun q hq => by
      unfold rcSupp at hq ⊢; dsimp only [R_tot]; omega) hleTot
  have hleCs : LkHeapLeOn (HeapReach H (rcSupp (fun q => sfTcCachesMapRc cs q + R_pin q))) H H' :=
    LkHeapLeOn.anti (heapReach_mono_root fun q hq => by
      unfold rcSupp at hq ⊢; dsimp only [R_tot] at hq ⊢; omega) hleTot
  have hcs' := sfUnifiedCachesWf_mono_on hndH
    (fun q hq => hRlive q (by unfold rcSupp at hq ⊢; dsimp only [R_tot] at hq ⊢; omega)) hleCs hcs
  have hheadR : HeapReach H (rcSupp R_tot) dyn.head :=
    TwoZoneReach.root (by
      unfold rcSupp; dsimp only [R_tot]; unfold rcUnit; rw [ite_eq_left rfl]; omega)
  have hch' := liveVLCtxChainWfCastB_mono_on hleTot (heapClosed_reach H _) hheadR hch
  have hlePinEnv : LkHeapLeOn (HeapReach H (rcSupp (fun q => R_pin q + cfg.R_env q))) H H' :=
    LkHeapLeOn.anti (heapReach_mono_root fun q hq => by
      unfold rcSupp at hq ⊢; dsimp only [R_tot] at hq ⊢; unfold rcFull; omega) hleTot
  have hfpPinEnv : LiveFootprint H (HeapReach H (rcSupp (fun q => R_pin q + cfg.R_env q))) :=
    liveFootprint_reach hndH fun q hq =>
      hRlive q (by unfold rcSupp at hq ⊢; dsimp only [R_tot] at hq ⊢; unfold rcFull; omega)
  have hlp' : LiveLpsIn H' dyn.lpP lps := by
    rcases hrlp with h1 | hhr
    · cases lps with
      | nil => exact hlp
      | cons _ _ => rcases hlp with ⟨_, _, hc, _, _⟩; rw [h1] at hc; exact absurd hc.2.1 (by decide)
    · exact liveLpsIn_mono_on hlePinEnv (heapClosed_reach H _) hhr hlp
  have hrlp' :
      dyn.lpP = 1#64 ∨ HeapReach H' (rcSupp (fun q => R_pin q + cfg.R_env q)) dyn.lpP :=
    hrlp.imp id fun hhr =>
      heapReach_of_heapLeOn hfpPinEnv hlePinEnv (fun _ hp => TwoZoneReach.root hp) dyn.lpP hhr
  have hleEnv : LkHeapLeOn (HeapReach H (rcSupp cfg.R_env)) H H' :=
    LkHeapLeOn.anti (heapReach_mono_root fun q hq => by
      unfold rcSupp at hq ⊢; dsimp only [R_tot] at hq ⊢; unfold rcFull; omega) hleTot
  have hmEnv : (lkEnvLiveMemVerCov H' cfg.R_env cfg.base.envP cfg.base.envVer lkenv ⋆
      (LkTwoZoneExtInv cfg.base.rt H' LkPersistMap.empty (allocMapUnion cs.bufLive A) ⋆
       lkTypeCheckerMem cfg.base.tc cfg.base.st dyn.head dyn.numIdx cfg.base.pool
         cfg.base.defSafety dyn.er dyn.lpP dyn.recD dyn.maxRecD dyn.fl dyn.err dyn.pad dyn.d1
         dyn.d2 dyn.dn cfg.base.hooks cfg.base.natMax ⋆
       cell64 cfg.base.st cfg.base.rt ⋆ cell64 (cfg.base.st + 8#64) cfg.base.pool ⋆
       cell64 (cfg.base.st + 16#64) cfg.base.envP ⋆ region (cfg.base.st + 24#64) 16 ⋆
       cs.mem cfg.base.st ⋆
       cell64 (cfg.base.st + 208#64) (lkTcEnvVerTag cfg.base.envP cfg.base.envVer) ⋆
       SfUnifiedHooksMem cfg Ψ ⋆ F)) m' :=
    sep_mono (fun _ hx => lkEnvLiveMemVerCov_mono_on hndH
      (fun p hp => hRlive p (by
        unfold rcSupp at hp ⊢; dsimp only [R_tot] at hp ⊢; unfold rcFull; omega))
      hleEnv hx) (by fperm hm')
  exact ⟨hleRc, ⟨hFr, dyn, cs, R_pin, hdisjA, hwf', hnd', htc', hmpz', hmpzB',
    hcs0', hrc', hRlive', hcs', hfl, hcompat, hndV, hch', hlp', hrlp', by fperm hmEnv⟩⟩

public section

/-! ## 1. `lk_expr_to_nat_val` — Real Compiled C0 WP & `SfUnifiedTcInvAt` Lift -/

/-- Exact live-heap specification for compiled `lk_expr_to_nat_val(e)` (`Env/WhnfLit.lean:345`). -/
@[expose] def lkExprToNatValLiveSpec : Spec [i64] [i64] :=
  fun (e, ()) m Q _ =>
    ∃ (rt : BitVec 64) (H : LkHeapMap) (eE : LkExpr),
      LkLiveHeapInv rt H m ∧ LiveExprIn H e eE ∧
      ∀ val : BitVec 64,
        (val ≠ 0#64 → ∃ n : Nat, LiveNatIn H val n ∧
          (isTaggedScalar val = true ∨ HeapReach H (fun p => p = e) val) ∧
          (eE = .lit (.natVal n) ∨ (n = 0 ∧ eE = .const (lkStrName2 "Nat" "zero") []))) →
        Q (val, ()) m

theorem lkExprToNatValLiveSpec_xfree : lkExprToNatValLiveSpec.XFree := by xfree

theorem lkExprToNatValLiveSpec_mono : SpecMono lkExprToNatValLiveSpec := by
  rintro ⟨e, ⟨⟩⟩ m Q1 Q2 _ _ ⟨rt, H, eE, hinv, he, hQ⟩ himp
  exact ⟨rt, H, eE, hinv, he, fun val hval => himp _ _ (hQ val hval)⟩

/-- Real compiled C0 WP for `lk_expr_to_nat_val.body` (`0` mocks, `0` shadowing!). -/
theorem lk_expr_to_nat_val_live_wp (Γ : Env)
    (hTag : Γ.Has "lk_obj_tag" lkObjTagSpec)
    (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec)
    (hNatOp : Γ.Has "lk_name_is_nat_op" lkNameIsNatOpSpec) :
    ∀ xs m Q X, lkExprToNatValLiveSpec xs m Q X →
      Func.wp Γ lk_expr_to_nat_val.body xs m Q X := by
  dsimp [lk_expr_to_nat_val]; rintro ⟨e, ⟨⟩⟩ m Q X ⟨rt, H, eE, hinv, he, hQ⟩
  unfold Func.wp lk_expr_to_nat_val_body
  have hTagX : lkObjTagSpec.XFree := by xfree
  have hGetX : lkCtorGetSpec.XFree := by xfree
  have hNatOpX : lkNameIsNatOpSpec.XFree := by xfree
  refine wp_call_cps_an hTag hTagX (liveExpr_objTag_ctor hinv he fun t _ _ h4 _ h9 => ?_)
  by_cases ht9 : t = 9#32
  · subst ht9; obtain ⟨l, rfl⟩ := h9 rfl; rcases he with ⟨lp, hcE, hl⟩
    have hEdgeEL : TwoZoneEdge H LkPersistMap.empty e lp := Or.inl ⟨_, _, _, hcE, by simp⟩
    sym => fsteps_nogrp; ftactic =>
      refine wp_call_cps_an hGet hGetX
        (liveCtor_ctorGet hinv hcE (i := 0) (v := lp) (by simp) (by decide) rfl ?_)
      cases l with
      | strVal _ =>
        rcases hl with ⟨_, hcL, _⟩
        refine wp_call_cps_an hTag hTagX (liveCtor_objTag hinv hcL (by decide) ?_)
        sym => fsteps; ftactic => exact fun h => absurd rfl h
      | natVal n =>
        rcases hl with ⟨np, hcL, hnp⟩
        have hEdgeLN : TwoZoneEdge H LkPersistMap.empty lp np := Or.inl ⟨_, _, _, hcL, by simp⟩
        have hReach : HeapReach H (fun p => p = e) np :=
          TwoZoneReach.step (TwoZoneReach.step (TwoZoneReach.root rfl) hEdgeEL) hEdgeLN
        refine wp_call_cps_an hTag hTagX (liveCtor_objTag hinv hcL (by decide) ?_)
        sym => fsteps_nogrp; ftactic =>
          refine wp_call_cps_an hGet hGetX
            (liveCtor_ctorGet hinv hcL (i := 0) (v := np) (by simp) (by decide) rfl ?_)
          exact hQ np fun _ => ⟨n, hnp, Or.inr hReach, Or.inl rfl⟩
  · sym => fsteps_nogrp; ftactic =>
      refine wp_join_group (fun _ mJ => mJ = m)
        (fun _ _ mJ hmJ => by subst mJ; exact hQ 0#64 fun h => absurd rfl h) (fun J hJ => ?_)
      by_cases ht4 : t = 4#32
      · subst ht4; obtain ⟨nm, us, rfl⟩ := h4 rfl; rcases he with ⟨nmp, usp, hcE, hnm, hus, _⟩
        sym => fsteps_nogrp; ftactic =>
          refine wp_call_cps_an hGet hGetX
            (liveCtor_ctorGet hinv hcE (i := 0) (v := nmp) (by simp) (by decide) rfl ?_)
          refine wp_call_cps_an hNatOp hNatOpX (lkAlg_liveName_isNatOp hinv hnm fun op h16 _ => ?_)
          by_cases hop : op = 16#32
          · subst hop; have hnmEq := h16 rfl
            sym => fsteps_nogrp; ftactic =>
              refine wp_call_cps_an hGet hGetX
                (liveCtor_ctorGet hinv hcE (i := 1) (v := usp) (by simp) (by decide) rfl ?_)
              by_cases hsc : (usp &&& 1#64) ≠ 0#64
              · have husNil : us = [] := by
                  cases us with
                  | nil => rfl
                  | cons _ _ =>
                    rcases hus with ⟨_, _, huc, _, _⟩
                    exact absurd (isTaggedScalar_false_and1 huc.2.1) hsc
                subst hnmEq; subst husNil
                sym => fsteps; ftactic =>
                  exact fun _ =>
                    ⟨0, Or.inl (Or.inl ⟨Nat.zero_le _, rfl⟩), Or.inl (by decide),
                     Or.inr ⟨rfl, rfl⟩⟩
              · have hsc0 : (usp &&& 1#64) = 0#64 := Decidable.of_not_not hsc
                sym => fsteps; ftactic => rfl
          · sym => fsteps; ftactic => rfl
      · sym => fsteps; ftactic => rfl

/-- `SfUnifiedTcInvAt` discharge of `WhnfCastBLowerExtH.exprToNatVal_ok` from compiled
`lk_expr_to_nat_val`! -/
theorem sfu_exprToNatVal_ok {InBound bud env oc lkenv v okV cfg Ψ} {Γ : Env}
    {fvSt H Fr Δ lps k e eE m} {Q : Post [i64]}
    (hToNat : Γ.Has "lk_expr_to_nat_val" lkExprToNatValLiveSpec)
    (hm : SfUnifiedTcInvAt (InBound := InBound) (bud := bud) (env := env) (oc := oc)
      (lkenv := lkenv) (v := v) (okV := okV) cfg Ψ fvSt H Fr Δ lps k m)
    (he : LiveExprIn H e eE)
    (hQ : ∀ val,
      (val ≠ 0#64 → ∃ n : Nat, LiveNatIn H val n ∧
        (isTaggedScalar val = true ∨ HeapReach H (fun p => p = e) val) ∧
        ∀ e', TrExprS env lkenv lps Δ eE e' → e' = trNatLit n) → Q (val, ()) m) :
    Γ "lk_expr_to_nat_val" [i64] [i64] (e, ()) m Q (fun _ _ _ _ => False) := by
  apply hToNat
  refine ⟨cfg.base.rt, H, eE, hm.to_liveHeapInv, he, fun val hval => hQ val fun hne => ?_⟩
  obtain ⟨n, hnat, hreach, hcase⟩ := hval hne
  refine ⟨n, hnat, hreach, fun e' htr => ?_⟩
  rcases hcase with rfl | ⟨rfl, rfl⟩
  · cases htr; rfl
  · cases htr with
    | const hl => simp [lkLevelsToVLevels] at hl; subst hl; rfl

/-! ## 2. `lk_nat_lit_to_ctor` — Real Compiled C0 WP & `SfUnifiedTcInvAt` Lift -/

/-- Exact `LkTwoZoneExtInv` + `LkAlgHeapInv` specification for compiled
`lk_nat_lit_to_ctor(rt, pool, lit_expr)` (`Env/WhnfLit.lean:363`): unconditionally preserves
STRICT `LkAlgHeapInv` and exact `LkRcInv` (`R` on OOM/null, `rcAdd1 R r` on fresh owned `r ≠ 0`)!
-/
@[expose] def lkNatLitToCtorLiveSpec : Spec [i64, i64, i64] [i64] :=
  fun (rt, _pool, e, ()) m Q _ =>
    ∃ (M : Nat) (H : LkHeapMap) (R : BitVec 64 → Nat) (eE : LkExpr)
      (ext : AllocMap) (F : Mem 64 → Prop),
      LkExtFramed ext F ∧ LkAlgHeapInv M H R ∧ LiveExprIn H e eE ∧
      (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m ∧
      ∀ (r : BitVec 64) (H' : LkHeapMap) (m' : Mem 64),
        LkHeapLeOn (HeapReach H (rcSupp R)) H H' →
        LkAlgHeapInv M H' (if r = 0#64 then R else rcAdd1 R r) →
        (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆ F) m' →
        (r ≠ 0#64 → H ⊆_heap H' ∧ H r = none ∧ ∃ n : Nat,
          (eE = .lit (.natVal n) ∨ (n = 0 ∧ eE = .const (lkStrName2 "Nat" "zero") [])) ∧
          ((n = 0 ∧ LiveExprIn H' r (.const (lkStrName2 "Nat" "zero") [])) ∨
           (0 < n ∧ LiveExprIn H' r
             (.app (.const (lkStrName2 "Nat" "succ") []) (.lit (.natVal (n - 1))))))) →
        Q (r, ()) m'

theorem lkNatLitToCtorLiveSpec_xfree : lkNatLitToCtorLiveSpec.XFree := by xfree

theorem lkNatLitToCtorLiveSpec_mono : SpecMono lkNatLitToCtorLiveSpec := by
  rintro ⟨rt, pool, e, ⟨⟩⟩ m Q1 Q2 _ _ ⟨M, H, R, eE, ext, F, hFr, hinv, he, hm, hQ⟩ himp
  exact ⟨M, H, R, eE, ext, F, hFr, hinv, he, hm,
    fun r H' m' hle hinv' hm' hr => himp _ _ (hQ r H' m' hle hinv' hm' hr)⟩

/-- Real compiled C0 WP for `lk_nat_lit_to_ctor.body` (`0` mocks, `0` shadowing!). -/
theorem lk_nat_lit_to_ctor_live_wp (Γ : Env)
    (hToNat : Γ.Has "lk_expr_to_nat_val" lkExprToNatValLiveSpec)
    (hNil : Γ.Has "lk_list_nil" lkListNilSpec)
    (hMkC2 : Γ.Has "lk_mk_const_str2" lkMkConstStr2ExtSpec)
    (hSub : Γ.Has "lk_nat_sub" lkNatSubViewSpec)
    (hLitNat : Γ.Has "lk_lit_mk_nat" (lkLitMkExtSpec 0))
    (hMkLit : Γ.Has "lk_expr_mk_lit" lkExprMkLitExtSpec)
    (hDec : Γ.Has "lk_dec" lkDecExtCoreSpec)
    (hMkApp : Γ.Has "lk_expr_mk_app" lkExprMkAppExtSpec) :
    ∀ xs m Q X, lkNatLitToCtorLiveSpec xs m Q X →
      Func.wp Γ lk_nat_lit_to_ctor.body xs m Q X := by
  dsimp [lk_nat_lit_to_ctor]; rintro ⟨rt, pool, e, ⟨⟩⟩ m Q X
    ⟨M, H, R, eE, ext, F, hExtFr, hinv, he, hm, hQ⟩
  unfold Func.wp lk_nat_lit_to_ctor_body
  have hinvL : LkLiveHeapInv rt H m := lkTwoZoneExt_to_liveHeapInv hm hinv.2.2.2.2.2.1
  refine wp_call_spec_an hToNat ⟨rt, H, eE, hinvL, he, fun v hv => ?_⟩
  by_cases hv0 : v = 0#64
  · subst hv0; sym => fsteps; ftactic =>
      exact hQ 0#64 H m (LkHeapLeOn.refl _ H) (by rw [ite_eq_left rfl]; exact hinv) hm
        fun h => absurd rfl h
  · obtain ⟨n, hnat, _, hcase⟩ := hv hv0
    by_cases hv1 : v = 1#64
    · subst hv1
      have hn0 : n = 0 := liveNatIn_func hinv.1 hnat (Or.inl (Or.inl ⟨Nat.zero_le _, rfl⟩))
      subst hn0
      sym => fsteps_nogrp; ftactic =>
        refine wp_call_spec_an hNil ?_; dsimp only [vals, Arg.val, lkListNilSpec]
        refine wp_call_spec_an hMkC2 (lkAlg_mkConstStr2_nil_step (by decide) (by decide)
          hExtFr hinv hm fun p H1 m1 hres => ?_)
        rcases hres with ⟨rfl, hle1, hinv1, hm1⟩ | ⟨hp0, hle1, hnone1, hinv1, hE1, hm1⟩
        · exact hQ 0#64 H1 m1 (LkHeapLe.to_on hle1) (by rw [ite_eq_left rfl]; exact hinv1) hm1
            fun h => absurd rfl h
        · have hE1' : LiveExprIn H1 p (.const (lkStrName2 "Nat" "zero") []) :=
            lkExpr_const_natZero_eq ▸ hE1
          exact hQ p H1 m1 (LkHeapLe.to_on hle1) (by rw [ite_eq_right hp0]; exact hinv1) hm1
            fun _ => ⟨hle1, hnone1, 0, hcase, Or.inl ⟨rfl, hE1'⟩⟩
    · have hnPos : 0 < n := liveNatIn_ne_one_pos_an hnat hv1
      have hOne : LiveNatIn H 3#64 1 := Or.inl (Or.inl ⟨by unfold lkMaxSmallNat; decide, rfl⟩)
      sym => fsteps_nogrp; ftactic =>
        refine wp_call_spec_an hSub (lkAlg_natSub_twoZoneExt hinv.to_le.2.2.2.2.1 hnat hOne hm
          fun pred H1 m1 hStep1 hLim1 hm1 => ?_)
        obtain ⟨hle1, _, hSt1⟩ := lkAlgHeapInv_of_freshMpzStep hinv hStep1
        have hinv1 := hSt1 (Nat.ne_of_lt (hLim1 hinv.2.2.2.2.1))
        by_cases hp0 : pred = 0#64
        · subst hp0; rw [ite_eq_left rfl] at hinv1
          sym => fsteps; ftactic =>
            exact hQ 0#64 H1 m1 (LkHeapLe.to_on hle1) (by rw [ite_eq_left rfl]; exact hinv1) hm1
              fun h => absurd rfl h
        · rw [ite_eq_right hp0] at hinv1
          have hPredNat : LiveNatIn H1 pred (n - 1) := (hStep1.2 hp0).1
          sym => fsteps_nogrp; ftactic =>
            refine wp_call_spec_an hLitNat (lkAlg_litMkNat_step_le hExtFr hinv1.to_le hPredNat hm1
              fun plit H2 m2 hres2 => ?_)
            rcases hres2 with ⟨rfl, hle2, _, hSt2, hm2⟩ | ⟨hl0, hle2, _, _, hSt2, hLit2, hm2⟩
            · have hinv2 := hSt2 hinv1.2.2.2.2.1
              have hle02 := heapLe_trans_leOn_an hinv.2.1 hinv.2.2.2.2.2.2.2 hle1 hle2
              sym => fsteps; ftactic =>
                exact hQ 0#64 H2 m2 hle02 (by rw [ite_eq_left rfl]; exact hinv2) hm2
                  fun h => absurd rfl h
            · have hinv2 := hSt2 hinv1.2.2.2.2.1
              have hle02 := hle1.trans hle2
              sym => fsteps_nogrp; ftactic =>
                refine wp_call_spec_an hMkLit (lkAlg_exprMkLit_nat_step_le hExtFr hinv2.to_le hLit2
                  hm2 fun pexpr H3 m3 hres3 => ?_)
                rcases hres3 with ⟨rfl, hle3, _, hSt3, hm3⟩ | ⟨he0, hle3, _, _, hSt3, hPE3, hm3⟩
                · have hinv3 := hSt3 hinv2.2.2.2.2.1
                  have hle03 := heapLe_trans_leOn_an hinv.2.1 hinv.2.2.2.2.2.2.2 hle02 hle3
                  sym => fsteps; ftactic =>
                    exact hQ 0#64 H3 m3 hle03 (by rw [ite_eq_left rfl]; exact hinv3) hm3
                      fun h => absurd rfl h
                · have hinv3 := hSt3 hinv2.2.2.2.2.1
                  have hle03 := hle02.trans hle3
                  sym => fsteps_nogrp; ftactic =>
                    refine wp_call_spec_an hNil ?_; dsimp only [vals, Arg.val, lkListNilSpec]
                    refine wp_call_spec_an hMkC2 (lkAlg_mkConstStr2_nil_step (by decide)
                      (by decide) hExtFr hinv3 hm3 fun succC H4 m4 hres4 => ?_)
                    rcases hres4 with ⟨rfl, hle4, hinv4, hm4⟩ |
                        ⟨hs0, hle4, _, hinv4, hSucc4, hm4⟩
                    · have hle04 := hle03.trans hle4
                      sym => fsteps_nogrp; ftactic =>
                        refine wp_call_spec_an hDec (lkAlg_dec_step hExtFr hinv4 hm4
                          fun _ H5 m5 hle5 hinv5 hm5 => ?_)
                        have hle05 := heapLe_trans_leOn_an hinv.2.1 hinv.2.2.2.2.2.2.2 hle04 hle5
                        sym => fsteps; ftactic =>
                          exact hQ 0#64 H5 m5 hle05 (by rw [ite_eq_left rfl]; exact hinv5) hm5
                            fun h => absurd rfl h
                    · have hSucc4' : LiveExprIn H4 succC (.const (lkStrName2 "Nat" "succ") []) :=
                        lkExpr_const_natSucc_eq ▸ hSucc4
                      have hle04 := hle03.trans hle4
                      have hPE4 : LiveExprIn H4 pexpr (.lit (.natVal (n - 1))) :=
                        liveExprIn_mono hle4 hPE3
                      sym => fsteps_nogrp; ftactic =>
                        refine wp_call_spec_an hMkApp (lkAlg_exprMkApp_step hExtFr hinv4 hSucc4'
                          hPE4 hm4 fun out H5 m5 hres5 => ?_)
                        rcases hres5 with ⟨rfl, hle5, hinv5, hm5⟩ |
                            ⟨ho0, hle5, hnone5, hinv5, hOut5, hm5⟩
                        · have hle05 := heapLe_trans_leOn_an hinv.2.1 hinv.2.2.2.2.2.2.2 hle04 hle5
                          exact hQ 0#64 H5 m5 hle05 (by rw [ite_eq_left rfl]; exact hinv5) hm5
                            fun h => absurd rfl h
                        · exact hQ out H5 m5 (LkHeapLe.to_on (hle04.trans hle5))
                            (by rw [ite_eq_right ho0]; exact hinv5) hm5
                            fun _ => ⟨hle04.trans hle5, heapNone_of_le_an hle04 hnone5, n, hcase,
                              Or.inr ⟨hnPos, hOut5⟩⟩

/-- `SfUnifiedTcInvAt` discharge of `WhnfCastBLowerExtH.natLitToCtor_ok` from compiled
`lk_nat_lit_to_ctor` (with exact `LkRcInv` and 19-rule `IsDefEqCastB`, ZERO extra hyps)! -/
theorem sfu_natLitToCtor_ok {InBound bud env oc lkenv v okV cfg Ψ} {Γ : Env}
    {fvSt H R A F Δ lps k e eE m} {Q : Post [i64]}
    (hNatToCtor : Γ.Has "lk_nat_lit_to_ctor" lkNatLitToCtorLiveSpec)
    (hm : SfUnifiedTcInvAt (InBound := InBound) (bud := bud) (env := env) (oc := oc)
      (lkenv := lkenv) (v := v) (okV := okV) cfg Ψ fvSt H (R, A, F) Δ lps k m)
    (he : LiveExprIn H e eE)
    (hQ : ∀ r H' m', LkHeapLeOn (sfRcReach cfg H R) H H' →
      SfUnifiedTcInvAt cfg Ψ fvSt H' (if r = 0#64 then R else rcAdd1 R r, A, F) Δ lps k m' →
      (r ≠ 0#64 → H ⊆_heap H' ∧ H r = none ∧
        ∀ e' Aty, TrExprS env lkenv lps Δ eE e' →
          HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx e' Aty →
          ∃ r', denVOfHC InBound bud env oc lkenv lps v H' Δ r r' ∧
            IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx e' r' Aty) →
      Q (r, ()) m') :
    Γ "lk_nat_lit_to_ctor" [i64, i64, i64] [i64] (cfg.base.rt, cfg.base.pool, e, ()) m Q
      (fun _ _ _ _ => False) := by
  rcases hm with ⟨hFr, dyn, cs, R_pin, hdisjA, hwfH, hndH, htc, hmpz, hmpzB, hcs0, hrc, hRlive,
    hcs, hfl, hcompat, hndV, hch, hlp, hrlp, hmem⟩
  let R_base : BitVec 64 → Nat := fun q => rcUnit dyn.head q + sfTcCachesMapRc cs q + R_pin q
  let R_tot : BitVec 64 → Nat := fun q => R_base q + rcFull cfg.R_env R q
  let Frest : Mem 64 → Prop :=
    (lkTypeCheckerMem cfg.base.tc cfg.base.st dyn.head dyn.numIdx cfg.base.pool cfg.base.defSafety
      dyn.er dyn.lpP dyn.recD dyn.maxRecD dyn.fl dyn.err dyn.pad dyn.d1 dyn.d2 dyn.dn
      cfg.base.hooks cfg.base.natMax ⋆
     cell64 cfg.base.st cfg.base.rt ⋆ cell64 (cfg.base.st + 8#64) cfg.base.pool ⋆
     cell64 (cfg.base.st + 16#64) cfg.base.envP ⋆ region (cfg.base.st + 24#64) 16 ⋆
     cell64 (cfg.base.st + 208#64) (lkTcEnvVerTag cfg.base.envP cfg.base.envVer) ⋆
     lkEnvLiveMemVerCov H cfg.R_env cfg.base.envP cfg.base.envVer lkenv ⋆
     SfUnifiedHooksMem cfg Ψ) ⋆ cs.mem cfg.base.st ⋆ F
  have hExtFr : LkExtFramed (allocMapUnion cs.bufLive A) Frest := sfu_extFramed hFr hcs
  have hAlg0 : LkAlgHeapInv cfg.base.M H R_tot :=
    ⟨hwfH, hndH, htc, hmpz, hmpzB, hcs0, hrc, hRlive⟩
  apply hNatToCtor
  refine ⟨cfg.base.M, H, R_tot, eE, allocMapUnion cs.bufLive A, Frest, hExtFr, hAlg0, he,
    by dsimp only [Frest]; fperm hmem, fun r H' m' hleTot hAlg' hm' hr => ?_⟩
  have hAlgR' : LkAlgHeapInv cfg.base.M H'
      (fun q => R_base q + rcFull cfg.R_env (if r = 0#64 then R else rcAdd1 R r) q) := by
    by_cases hr0 : r = 0#64
    · rw [ite_eq_left hr0] at hAlg' ⊢; exact hAlg'
    · rw [ite_eq_right hr0] at hAlg' ⊢; rwa [rcAdd1_tot_eq_an] at hAlg'
  obtain ⟨hleRc, hm'Inv⟩ := sfu_repack_alg_leOn hFr hdisjA hndH hRlive hcs hfl hcompat hndV hch
    hlp hrlp hleTot hAlgR' (by dsimp only [Frest] at hm'; fperm hm')
  refine hQ r H' m' hleRc hm'Inv fun hr0 => ?_
  obtain ⟨hleM, hnone, n, hcase, hres⟩ := hr hr0
  refine ⟨hleM, hnone, fun e' Aty htr heT => ?_⟩
  have heEq : e' = trNatLit n := by
    rcases hcase with rfl | ⟨rfl, rfl⟩
    · cases htr; rfl
    · cases htr with
      | const hl => simp [lkLevelsToVLevels] at hl; subst hl; rfl
  subst heEq
  rcases hres with ⟨rfl, hZero⟩ | ⟨hnPos, hSucc⟩
  · refine ⟨trNatLit 0, ⟨.const (lkStrName2 "Nat" "zero") [], hZero, rfl,
      trExprCohSub_of_noProj trivial, ?_⟩, heT⟩
    exact .const (by simp [lkLevelsToVLevels])
  · cases n with
    | zero => omega
    | succ k =>
      refine ⟨trNatLit (k + 1), ⟨.app (.const (lkStrName2 "Nat" "succ") []) (.lit (.natVal k)),
        by simpa using hSucc, (lkExprLC_app_iff _ _).mpr ⟨rfl, rfl⟩,
        trExprCohSub_of_noProj ⟨trivial, trivial⟩, ?_⟩, heT⟩
      exact .app (.const (by simp [lkLevelsToVLevels])) .lit

/-! ## 3. Inclusive-Bound `SfUnifiedTcInvAtLe` & `lk_nat_succ` Lifts -/

/-- **Inclusive-MPZ-Bound Unified TypeChecker Invariant (`SfUnifiedTcInvAtLe`)**:
exact mirror of `SfUnifiedTcInvAt` replacing strict `LkHeapMpzBoundWf` (`< lkMaxMpzLimbs`) with
inductive `LkHeapMpzBoundLe` (`≤ lkMaxMpzLimbs`), so `lk_nat_succ` and all `14` ops of
`lk_reduce_nat_binop` preserve `SfUnifiedTcInvAtLe` with **ZERO extra hypotheses**! -/
@[expose] def SfUnifiedTcInvAtLe {InBound bud env oc lkenv v okV}
    (cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV) (Ψ : CodeSpecEnv)
    (fvSt : SfFVarStore) (H : LkHeapMap) (Fr : SfUnifiedFrame) (Δ : VLCtx)
    (lps : List LkName) (k : Nat) (m : Mem 64) : Prop :=
  let R := Fr.1
  let A := Fr.2.1
  let F := Fr.2.2
  LkExtFramed A F ∧
  ∃ (dyn : SfTcDyn) (cs : SfTcCaches) (R_pin : BitVec 64 → Nat),
    let R_loc : BitVec 64 → Nat := fun p => rcUnit dyn.head p + sfTcCachesMapRc cs p + R_pin p
    (∀ p, cs.bufLive p = none ∨ A p = none) ∧
    LkHeapWf H ∧ LkHeapNoDanglingH H ∧
    (∀ p e, LiveExprIn H p e → lkMDataDepth e ≤ cfg.base.M ∧ LkExprEmptyMData e) ∧
    LkHeapMpzWf H ∧ LkHeapMpzBoundLe H ∧
    (∀ p o, H p = some o → LkObjCsSzWf o) ∧
    LkRcInv H (fun p => R_loc p + rcFull cfg.R_env R p) ∧
    (∀ p, rcSupp (fun q => R_loc q + rcFull cfg.R_env R q) p → LkLiveObjAtH H p) ∧
    SfUnifiedCachesWf InBound bud env oc lkenv lps v fvSt H R_pin cs ∧
    dyn.fl.toNat ≤ k ∧
    SfCtxCompatCastB InBound bud env oc lkenv lps v fvSt Δ ∧
    VLCtx.FVarsNodup Δ.entries ∧
    LiveVLCtxChainWfCastB InBound bud env oc lkenv lps v H dyn.head Δ.entries ∧
    LiveLpsIn H dyn.lpP lps ∧
    (dyn.lpP = 1#64 ∨ HeapReach H (rcSupp (fun q => R_pin q + cfg.R_env q)) dyn.lpP) ∧
    (LkTwoZoneExtInv cfg.base.rt H LkPersistMap.empty (allocMapUnion cs.bufLive A) ⋆
     lkTypeCheckerMem cfg.base.tc cfg.base.st dyn.head dyn.numIdx cfg.base.pool
       cfg.base.defSafety dyn.er dyn.lpP dyn.recD dyn.maxRecD dyn.fl dyn.err dyn.pad
       dyn.d1 dyn.d2 dyn.dn cfg.base.hooks cfg.base.natMax ⋆
     cell64 cfg.base.st cfg.base.rt ⋆ cell64 (cfg.base.st + 8#64) cfg.base.pool ⋆
     cell64 (cfg.base.st + 16#64) cfg.base.envP ⋆ region (cfg.base.st + 24#64) 16 ⋆
     cs.mem cfg.base.st ⋆
     cell64 (cfg.base.st + 208#64) (lkTcEnvVerTag cfg.base.envP cfg.base.envVer) ⋆
     lkEnvLiveMemVerCov H cfg.R_env cfg.base.envP cfg.base.envVer lkenv ⋆
     SfUnifiedHooksMem cfg Ψ ⋆ F) m

/-- Existentialized `fvSt` wrapper for `SfUnifiedTcInvAtLe` matching `WhnfCastBLowerExtH`. -/
@[expose] def SfUnifiedTcInvHLe {InBound bud env oc lkenv v okV}
    (cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV) (Ψ : CodeSpecEnv)
    (H : LkHeapMap) (Fr : SfUnifiedFrame) (Δ : VLCtx) (lps : List LkName)
    (k : Nat) (m : Mem 64) : Prop :=
  ∃ fvSt, SfUnifiedTcInvAtLe cfg Ψ fvSt H Fr Δ lps k m

/-- Any strict `SfUnifiedTcInvAt` state immediately inhabits inclusive `SfUnifiedTcInvAtLe`. -/
theorem SfUnifiedTcInvAt.to_le {InBound bud env oc lkenv v okV cfg Ψ fvSt H Fr Δ lps k m}
    (h : SfUnifiedTcInvAt (InBound := InBound) (bud := bud) (env := env) (oc := oc)
      (lkenv := lkenv) (v := v) (okV := okV) cfg Ψ fvSt H Fr Δ lps k m) :
    SfUnifiedTcInvAtLe cfg Ψ fvSt H Fr Δ lps k m := by
  rcases h with ⟨hFr, dyn, cs, R_pin, hdisj, hwf, hnd, htc, hmpz, hmpzB, hcs0, hrc, hRlive,
    hcs, hfl, hcompat, hndV, hch, hlp, hrlp, hmem⟩
  exact ⟨hFr, dyn, cs, R_pin, hdisj, hwf, hnd, htc.2.2, hmpz,
    fun p o a s d ls c hp hpay => Nat.le_of_lt (hmpzB p o a s d ls c hp hpay),
    hcs0, hrc, hRlive, hcs, hfl, hcompat, hndV, hch, hlp, hrlp, hmem⟩

/-- Upgrade `SfUnifiedTcInvAtLe` back to strict `SfUnifiedTcInvAt` under `LkHeapMpzBoundWf H`. -/
theorem SfUnifiedTcInvAtLe.to_strict {InBound bud env oc lkenv v okV cfg Ψ fvSt H Fr Δ lps k m}
    (h : SfUnifiedTcInvAtLe (InBound := InBound) (bud := bud) (env := env) (oc := oc)
      (lkenv := lkenv) (v := v) (okV := okV) cfg Ψ fvSt H Fr Δ lps k m)
    (hmpzB : LkHeapMpzBoundWf H) :
    SfUnifiedTcInvAt cfg Ψ fvSt H Fr Δ lps k m := by
  rcases h with ⟨hFr, dyn, cs, R_pin, hdisj, hwf, hnd, hmd, hmpz, _, hcs0, hrc, hRlive,
    hcs, hfl, hcompat, hndV, hch, hlp, hrlp, hmem⟩
  exact ⟨hFr, dyn, cs, R_pin, hdisj, hwf, hnd, ⟨hmpzB, hnd, hmd⟩, hmpz, hmpzB,
    hcs0, hrc, hRlive, hcs, hfl, hcompat, hndV, hch, hlp, hrlp, hmem⟩

theorem SfUnifiedTcInvAtLe.to_liveHeapInv {InBound bud env oc lkenv v okV cfg Ψ fvSt H Fr Δ lps k m}
    (h : SfUnifiedTcInvAtLe (InBound := InBound) (bud := bud) (env := env) (oc := oc)
      (lkenv := lkenv) (v := v) (okV := okV) cfg Ψ fvSt H Fr Δ lps k m) :
    LkLiveHeapInv cfg.base.rt H m := by
  rcases h with ⟨_, dyn, cs, R_pin, _, _, _, _, _, _, hcs0, _, _, _, _, _, _, _, _, _, hm⟩
  exact lkTwoZoneExt_to_liveHeapInv (by fperm hm) hcs0

private theorem sfuLe_repack_alg_leOn {InBound bud env oc lkenv v okV}
    {cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV} {Ψ fvSt H H' R R' A F Δ lps k}
    {dyn : SfTcDyn} {cs : SfTcCaches} {R_pin : BitVec 64 → Nat} {m' : Mem 64}
    (hFr : LkExtFramed A F) (hdisjA : ∀ p, cs.bufLive p = none ∨ A p = none)
    (hndH : LkHeapNoDanglingH H)
    (hRlive : ∀ p, rcSupp (fun q => (rcUnit dyn.head q + sfTcCachesMapRc cs q + R_pin q) +
      rcFull cfg.R_env R q) p → LkLiveObjAtH H p)
    (hcs : SfUnifiedCachesWf InBound bud env oc lkenv lps v fvSt H R_pin cs)
    (hfl : dyn.fl.toNat ≤ k)
    (hcompat : SfCtxCompatCastB InBound bud env oc lkenv lps v fvSt Δ)
    (hndV : VLCtx.FVarsNodup Δ.entries)
    (hch : LiveVLCtxChainWfCastB InBound bud env oc lkenv lps v H dyn.head Δ.entries)
    (hlp : LiveLpsIn H dyn.lpP lps)
    (hrlp : dyn.lpP = 1#64 ∨ HeapReach H (rcSupp (fun q => R_pin q + cfg.R_env q)) dyn.lpP)
    (hleTot : LkHeapLeOn
      (HeapReach H (rcSupp (fun q => (rcUnit dyn.head q + sfTcCachesMapRc cs q + R_pin q) +
        rcFull cfg.R_env R q))) H H')
    (hAlg' : LkAlgHeapInvLe cfg.base.M H'
      (fun q => (rcUnit dyn.head q + sfTcCachesMapRc cs q + R_pin q) + rcFull cfg.R_env R' q))
    (hm' : (LkTwoZoneExtInv cfg.base.rt H' LkPersistMap.empty (allocMapUnion cs.bufLive A) ⋆
      lkTypeCheckerMem cfg.base.tc cfg.base.st dyn.head dyn.numIdx cfg.base.pool cfg.base.defSafety
        dyn.er dyn.lpP dyn.recD dyn.maxRecD dyn.fl dyn.err dyn.pad dyn.d1 dyn.d2 dyn.dn
        cfg.base.hooks cfg.base.natMax ⋆
      cell64 cfg.base.st cfg.base.rt ⋆ cell64 (cfg.base.st + 8#64) cfg.base.pool ⋆
      cell64 (cfg.base.st + 16#64) cfg.base.envP ⋆ region (cfg.base.st + 24#64) 16 ⋆
      cs.mem cfg.base.st ⋆
      cell64 (cfg.base.st + 208#64) (lkTcEnvVerTag cfg.base.envP cfg.base.envVer) ⋆
      lkEnvLiveMemVerCov H cfg.R_env cfg.base.envP cfg.base.envVer lkenv ⋆
      SfUnifiedHooksMem cfg Ψ ⋆ F) m') :
    LkHeapLeOn (sfRcReach cfg H R) H H' ∧
      SfUnifiedTcInvAtLe cfg Ψ fvSt H' (R', A, F) Δ lps k m' := by
  let R_tot : BitVec 64 → Nat :=
    fun q => (rcUnit dyn.head q + sfTcCachesMapRc cs q + R_pin q) + rcFull cfg.R_env R q
  obtain ⟨hwf', hnd', hmd', hmpz', hmpzLe', hcs0', hrc', hRlive'⟩ := hAlg'
  have hleRc : LkHeapLeOn (sfRcReach cfg H R) H H' :=
    LkHeapLeOn.anti (heapReach_mono_root fun q hq => by
      unfold rcSupp at hq ⊢; dsimp only [R_tot]; omega) hleTot
  have hleCs : LkHeapLeOn (HeapReach H (rcSupp (fun q => sfTcCachesMapRc cs q + R_pin q))) H H' :=
    LkHeapLeOn.anti (heapReach_mono_root fun q hq => by
      unfold rcSupp at hq ⊢; dsimp only [R_tot] at hq ⊢; omega) hleTot
  have hcs' := sfUnifiedCachesWf_mono_on hndH
    (fun q hq => hRlive q (by unfold rcSupp at hq ⊢; dsimp only [R_tot] at hq ⊢; omega)) hleCs hcs
  have hheadR : HeapReach H (rcSupp R_tot) dyn.head :=
    TwoZoneReach.root (by
      unfold rcSupp; dsimp only [R_tot]; unfold rcUnit; rw [ite_eq_left rfl]; omega)
  have hch' := liveVLCtxChainWfCastB_mono_on hleTot (heapClosed_reach H _) hheadR hch
  have hlePinEnv : LkHeapLeOn (HeapReach H (rcSupp (fun q => R_pin q + cfg.R_env q))) H H' :=
    LkHeapLeOn.anti (heapReach_mono_root fun q hq => by
      unfold rcSupp at hq ⊢; dsimp only [R_tot] at hq ⊢; unfold rcFull; omega) hleTot
  have hfpPinEnv : LiveFootprint H (HeapReach H (rcSupp (fun q => R_pin q + cfg.R_env q))) :=
    liveFootprint_reach hndH fun q hq =>
      hRlive q (by unfold rcSupp at hq ⊢; dsimp only [R_tot] at hq ⊢; unfold rcFull; omega)
  have hlp' : LiveLpsIn H' dyn.lpP lps := by
    rcases hrlp with h1 | hhr
    · cases lps with
      | nil => exact hlp
      | cons _ _ => rcases hlp with ⟨_, _, hc, _, _⟩; rw [h1] at hc; exact absurd hc.2.1 (by decide)
    · exact liveLpsIn_mono_on hlePinEnv (heapClosed_reach H _) hhr hlp
  have hrlp' :
      dyn.lpP = 1#64 ∨ HeapReach H' (rcSupp (fun q => R_pin q + cfg.R_env q)) dyn.lpP :=
    hrlp.imp id fun hhr =>
      heapReach_of_heapLeOn hfpPinEnv hlePinEnv (fun _ hp => TwoZoneReach.root hp) dyn.lpP hhr
  have hleEnv : LkHeapLeOn (HeapReach H (rcSupp cfg.R_env)) H H' :=
    LkHeapLeOn.anti (heapReach_mono_root fun q hq => by
      unfold rcSupp at hq ⊢; dsimp only [R_tot] at hq ⊢; unfold rcFull; omega) hleTot
  have hmEnv : (lkEnvLiveMemVerCov H' cfg.R_env cfg.base.envP cfg.base.envVer lkenv ⋆
      (LkTwoZoneExtInv cfg.base.rt H' LkPersistMap.empty (allocMapUnion cs.bufLive A) ⋆
       lkTypeCheckerMem cfg.base.tc cfg.base.st dyn.head dyn.numIdx cfg.base.pool
         cfg.base.defSafety dyn.er dyn.lpP dyn.recD dyn.maxRecD dyn.fl dyn.err dyn.pad dyn.d1
         dyn.d2 dyn.dn cfg.base.hooks cfg.base.natMax ⋆
       cell64 cfg.base.st cfg.base.rt ⋆ cell64 (cfg.base.st + 8#64) cfg.base.pool ⋆
       cell64 (cfg.base.st + 16#64) cfg.base.envP ⋆ region (cfg.base.st + 24#64) 16 ⋆
       cs.mem cfg.base.st ⋆
       cell64 (cfg.base.st + 208#64) (lkTcEnvVerTag cfg.base.envP cfg.base.envVer) ⋆
       SfUnifiedHooksMem cfg Ψ ⋆ F)) m' :=
    sep_mono (fun _ hx => lkEnvLiveMemVerCov_mono_on hndH
      (fun p hp => hRlive p (by
        unfold rcSupp at hp ⊢; dsimp only [R_tot] at hp ⊢; unfold rcFull; omega))
      hleEnv hx) (by fperm hm')
  exact ⟨hleRc, ⟨hFr, dyn, cs, R_pin, hdisjA, hwf', hnd', hmd', hmpz', hmpzLe',
    hcs0', hrc', hRlive', hcs', hfl, hcompat, hndV, hch', hlp', hrlp', by fperm hmEnv⟩⟩

/-- **Unconditional `0`-extra-hypothesis inductive `LkAlgHeapInvLe` lift** of compiled
`lkNatSuccViewSpec` (both input AND output are `LkAlgHeapInvLe`, plus exact small-Nat box
equality and strict `LkAlgHeapInv` whenever `limbLenNat (n + 1) ≠ lkMaxMpzLimbs`)! -/
theorem lkAlgLe_natSucc_alg {M : Nat} {rt pool a : BitVec 64} {n : Nat}
    {H : LkHeapMap} {R : BitVec 64 → Nat} {ext : AllocMap} {F : Mem 64 → Prop} {m : Mem 64}
    {Q : Post [i64]} {X : XPost}
    (hinv : LkAlgHeapInvLe M H R) (ha : LiveNatIn H a n)
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m)
    (hQ : ∀ p H' m', H ⊆_heap H' →
      LkAlgHeapInvLe M H' (if p = 0#64 then R else rcAdd1 R p) →
      (LkHeapMpzBoundWf H → limbLenNat (n + 1) ≠ lkMaxMpzLimbs →
        LkAlgHeapInv M H' (if p = 0#64 then R else rcAdd1 R p)) →
      (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆ F) m' →
      (p ≠ 0#64 → LiveNatIn H' p (n + 1) ∧ (H p = none ∨ isTaggedScalar p = true)) →
      (n + 1 ≤ lkMaxSmallNat → p = lkBox (BitVec.ofNat 64 (n + 1))) →
      Q (p, ()) m') :
    lkNatSuccViewSpec (rt, pool, a, ()) m Q X :=
  lkAlg_natSucc_twoZoneExt hinv.2.2.2.2.1 ha hm fun p H' m' hStep hSmall hm' =>
    let ⟨hle, hLe, hSt⟩ := lkAlgHeapInvLe_of_freshMpzStep hinv hStep
    hQ p H' m' hle hLe hSt hm' hStep.2 hSmall

/-- Strict `LkAlgHeapInv` specialization of `lkAlgLe_natSucc_alg`: unconditionally yields
`LkAlgHeapInvLe`, and strict `LkAlgHeapInv` whenever `limbLenNat (n + 1) ≠ lkMaxMpzLimbs`. -/
theorem lkAlg_natSucc_alg {M : Nat} {rt pool a : BitVec 64} {n : Nat}
    {H : LkHeapMap} {R : BitVec 64 → Nat} {ext : AllocMap} {F : Mem 64 → Prop} {m : Mem 64}
    {Q : Post [i64]} {X : XPost}
    (hinv : LkAlgHeapInv M H R) (ha : LiveNatIn H a n)
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m)
    (hQ : ∀ p H' m', H ⊆_heap H' →
      LkAlgHeapInvLe M H' (if p = 0#64 then R else rcAdd1 R p) →
      (limbLenNat (n + 1) ≠ lkMaxMpzLimbs →
        LkAlgHeapInv M H' (if p = 0#64 then R else rcAdd1 R p)) →
      (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆ F) m' →
      (p ≠ 0#64 → LiveNatIn H' p (n + 1) ∧ (H p = none ∨ isTaggedScalar p = true)) →
      (n + 1 ≤ lkMaxSmallNat → p = lkBox (BitVec.ofNat 64 (n + 1))) →
      Q (p, ()) m') :
    lkNatSuccViewSpec (rt, pool, a, ()) m Q X :=
  lkAlgLe_natSucc_alg hinv.to_le ha hm fun p H' m' hle hLe hSt hm' hp hSmall =>
    hQ p H' m' hle hLe (hSt hinv.2.2.2.2.1) hm' hp hSmall

/-- **Unconditional `0`-extra-hypothesis `SfUnifiedTcInvAtLe` discharge** of
`WhnfCastBLowerExtH.natSucc_ok` from real compiled `lk_nat_succ` (ZERO `hLim` guard!). -/
theorem sfuLe_natSucc_ok {InBound bud env oc lkenv v okV cfg Ψ} {Γ : Env}
    {fvSt H R A F Δ lps k a n m} {Q : Post [i64]}
    (hNatSucc : Γ.Has "lk_nat_succ" lkNatSuccViewSpec)
    (hm : SfUnifiedTcInvAtLe (InBound := InBound) (bud := bud) (env := env) (oc := oc)
      (lkenv := lkenv) (v := v) (okV := okV) cfg Ψ fvSt H (R, A, F) Δ lps k m)
    (ha : LiveNatIn H a n)
    (hQ : ∀ p H' m', H ⊆_heap H' →
      SfUnifiedTcInvAtLe cfg Ψ fvSt H' (if p = 0#64 then R else rcAdd1 R p, A, F) Δ lps k m' →
      (p ≠ 0#64 → LiveNatIn H' p (n + 1) ∧ (H p = none ∨ isTaggedScalar p = true)) →
      (n + 1 ≤ lkMaxSmallNat → p = lkBox (BitVec.ofNat 64 (n + 1))) →
      Q (p, ()) m') :
    Γ "lk_nat_succ" [i64, i64, i64] [i64] (cfg.base.rt, cfg.base.pool, a, ()) m Q
      (fun _ _ _ _ => False) := by
  rcases hm with ⟨hFr, dyn, cs, R_pin, hdisjA, hwfH, hndH, hmdH, hmpz, hmpzLe, hcs0, hrc, hRlive,
    hcs, hfl, hcompat, hndV, hch, hlp, hrlp, hmem⟩
  let R_base : BitVec 64 → Nat := fun q => rcUnit dyn.head q + sfTcCachesMapRc cs q + R_pin q
  let R_tot : BitVec 64 → Nat := fun q => R_base q + rcFull cfg.R_env R q
  let Frest : Mem 64 → Prop :=
    (lkTypeCheckerMem cfg.base.tc cfg.base.st dyn.head dyn.numIdx cfg.base.pool cfg.base.defSafety
      dyn.er dyn.lpP dyn.recD dyn.maxRecD dyn.fl dyn.err dyn.pad dyn.d1 dyn.d2 dyn.dn
      cfg.base.hooks cfg.base.natMax ⋆
     cell64 cfg.base.st cfg.base.rt ⋆ cell64 (cfg.base.st + 8#64) cfg.base.pool ⋆
     cell64 (cfg.base.st + 16#64) cfg.base.envP ⋆ region (cfg.base.st + 24#64) 16 ⋆
     cell64 (cfg.base.st + 208#64) (lkTcEnvVerTag cfg.base.envP cfg.base.envVer) ⋆
     lkEnvLiveMemVerCov H cfg.R_env cfg.base.envP cfg.base.envVer lkenv ⋆
     SfUnifiedHooksMem cfg Ψ) ⋆ cs.mem cfg.base.st ⋆ F
  have hAlg0 : LkAlgHeapInvLe cfg.base.M H R_tot :=
    ⟨hwfH, hndH, hmdH, hmpz, hmpzLe, hcs0, hrc, hRlive⟩
  apply hNatSucc
  refine lkAlgLe_natSucc_alg (F := Frest) hAlg0 ha (by dsimp only [Frest]; fperm hmem)
    fun p H' m' hle hLe _ hm' hp hSmall => ?_
  have hAlgR' : LkAlgHeapInvLe cfg.base.M H'
      (fun q => R_base q + rcFull cfg.R_env (if p = 0#64 then R else rcAdd1 R p) q) := by
    by_cases hp0 : p = 0#64
    · rw [ite_eq_left hp0] at hLe ⊢; exact hLe
    · rw [ite_eq_right hp0] at hLe ⊢; rwa [rcAdd1_tot_eq_an] at hLe
  obtain ⟨_, hm'Inv⟩ := sfuLe_repack_alg_leOn hFr hdisjA hndH hRlive hcs hfl hcompat hndV hch
    hlp hrlp (LkHeapLe.to_on hle) hAlgR' (by dsimp only [Frest] at hm'; fperm hm')
  exact hQ p H' m' hle hm'Inv hp hSmall

/-- `SfUnifiedTcInvAt` discharge of `WhnfCastBLowerExtH.natSucc_ok` from real compiled
`lk_nat_succ` (under the exact boundary guard `limbLenNat (n + 1) ≠ lkMaxMpzLimbs`)! -/
theorem sfu_natSucc_ok {InBound bud env oc lkenv v okV cfg Ψ} {Γ : Env}
    {fvSt H R A F Δ lps k a n m} {Q : Post [i64]}
    (hNatSucc : Γ.Has "lk_nat_succ" lkNatSuccViewSpec)
    (hm : SfUnifiedTcInvAt (InBound := InBound) (bud := bud) (env := env) (oc := oc)
      (lkenv := lkenv) (v := v) (okV := okV) cfg Ψ fvSt H (R, A, F) Δ lps k m)
    (ha : LiveNatIn H a n) (hLim : limbLenNat (n + 1) ≠ lkMaxMpzLimbs)
    (hQ : ∀ p H' m', H ⊆_heap H' →
      SfUnifiedTcInvAt cfg Ψ fvSt H' (if p = 0#64 then R else rcAdd1 R p, A, F) Δ lps k m' →
      (p ≠ 0#64 → LiveNatIn H' p (n + 1) ∧ (H p = none ∨ isTaggedScalar p = true)) →
      (n + 1 ≤ lkMaxSmallNat → p = lkBox (BitVec.ofNat 64 (n + 1))) →
      Q (p, ()) m') :
    Γ "lk_nat_succ" [i64, i64, i64] [i64] (cfg.base.rt, cfg.base.pool, a, ()) m Q
      (fun _ _ _ _ => False) := by
  rcases hm with ⟨hFr, dyn, cs, R_pin, hdisjA, hwfH, hndH, htc, hmpz, hmpzB, hcs0, hrc, hRlive,
    hcs, hfl, hcompat, hndV, hch, hlp, hrlp, hmem⟩
  let R_base : BitVec 64 → Nat := fun q => rcUnit dyn.head q + sfTcCachesMapRc cs q + R_pin q
  let R_tot : BitVec 64 → Nat := fun q => R_base q + rcFull cfg.R_env R q
  let Frest : Mem 64 → Prop :=
    (lkTypeCheckerMem cfg.base.tc cfg.base.st dyn.head dyn.numIdx cfg.base.pool cfg.base.defSafety
      dyn.er dyn.lpP dyn.recD dyn.maxRecD dyn.fl dyn.err dyn.pad dyn.d1 dyn.d2 dyn.dn
      cfg.base.hooks cfg.base.natMax ⋆
     cell64 cfg.base.st cfg.base.rt ⋆ cell64 (cfg.base.st + 8#64) cfg.base.pool ⋆
     cell64 (cfg.base.st + 16#64) cfg.base.envP ⋆ region (cfg.base.st + 24#64) 16 ⋆
     cell64 (cfg.base.st + 208#64) (lkTcEnvVerTag cfg.base.envP cfg.base.envVer) ⋆
     lkEnvLiveMemVerCov H cfg.R_env cfg.base.envP cfg.base.envVer lkenv ⋆
     SfUnifiedHooksMem cfg Ψ) ⋆ cs.mem cfg.base.st ⋆ F
  have hAlg0 : LkAlgHeapInv cfg.base.M H R_tot :=
    ⟨hwfH, hndH, htc, hmpz, hmpzB, hcs0, hrc, hRlive⟩
  apply hNatSucc
  refine lkAlg_natSucc_alg (F := Frest) hAlg0 ha (by dsimp only [Frest]; fperm hmem)
    fun p H' m' hle _ hSt hm' hp hSmall => ?_
  have hAlg' := hSt hLim
  have hAlgR' : LkAlgHeapInv cfg.base.M H'
      (fun q => R_base q + rcFull cfg.R_env (if p = 0#64 then R else rcAdd1 R p) q) := by
    by_cases hp0 : p = 0#64
    · rw [ite_eq_left hp0] at hAlg' ⊢; exact hAlg'
    · rw [ite_eq_right hp0] at hAlg' ⊢; rwa [rcAdd1_tot_eq_an] at hAlg'
  obtain ⟨_, hm'Inv⟩ := sfu_repack_alg_leOn hFr hdisjA hndH hRlive hcs hfl hcompat hndV hch
    hlp hrlp (LkHeapLe.to_on hle) hAlgR' (by dsimp only [Frest] at hm'; fperm hm')
  exact hQ p H' m' hle hm'Inv hp hSmall

/-! ## 4. `lk_reduce_nat_binop` — Real Compiled C0 WP (All 14 Ops) & `SfUnifiedTcInvAt` Lifts -/

/-- Exact limb-length condition for preserving strict `< lkMaxMpzLimbs` across
`lk_reduce_nat_binop`: trivially `True` for all `10` non-growing ops (`SUB`, `DIV`, `MOD`, `GCD`,
`BEQ`, `BLE`, `LAND`, `LOR`, `XOR`, `SHR`), invalid ops, AND all overflow inputs
(`limbLenNat res > lkMaxMpzLimbs`, where C0 returns `0#64` and `H' = H`); excludes ONLY the exact
boundary `limbLenNat res = lkMaxMpzLimbs` for the `4` growing ops (`ADD`, `MUL`, `POW`, `SHL`). -/
@[expose] def lkNatBinOpStrictOk (op : BitVec 32) (n1 n2 : Nat) : Prop :=
  (op = 2#32 ∨ op = 4#32 ∨ op = 8#32 ∨ op = 14#32) →
    limbLenNat (lkNatBinOpEval op n1 n2) ≠ lkMaxMpzLimbs

/-- Exact `LkTwoZoneExtInv` + inductive `LkAlgHeapInvLe` specification for compiled
`lk_reduce_nat_binop(rt, pool, op, na, nb)` (`Env/WhnfLit.lean:596`) covering all `14` ops!
Preserves `LkAlgHeapInvLe` unconditionally (`0` extra hypotheses), strict `LkAlgHeapInv` under
`LkHeapMpzBoundWf H → lkNatBinOpStrictOk op n1 n2`, and proves `res = 0#64 ∧ H' = H` on overflow! -/
@[expose] def lkReduceNatBinopLiveSpec : Spec [i64, i64, i32, i64, i64] [i64] :=
  fun (rt, _pool, op, v1, v2, ()) m Q _ =>
    ∃ (M : Nat) (H : LkHeapMap) (R : BitVec 64 → Nat) (n1 n2 : Nat)
      (ext : AllocMap) (F : Mem 64 → Prop),
      LkExtFramed ext F ∧ LkAlgHeapInvLe M H R ∧ LiveNatIn H v1 n1 ∧ LiveNatIn H v2 n2 ∧
      (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m ∧
      ∀ (res : BitVec 64) (H' : LkHeapMap) (m' : Mem 64),
        LkHeapLeOn (HeapReach H (rcSupp R)) H H' →
        LkAlgHeapInvLe M H' (if res = 0#64 then R else rcAdd1 R res) →
        (LkHeapMpzBoundWf H → lkNatBinOpStrictOk op n1 n2 →
          LkAlgHeapInv M H' (if res = 0#64 then R else rcAdd1 R res)) →
        (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆ F) m' →
        ((op = 2#32 ∨ op = 4#32 ∨ op = 8#32 ∨ op = 14#32) →
          lkMaxMpzLimbs < limbLenNat (lkNatBinOpEval op n1 n2) → res = 0#64 ∧ H' = H) →
        (res ≠ 0#64 → H ⊆_heap H' ∧ H res = none ∧
          ((op = 2#32 ∨ op = 3#32 ∨ op = 4#32 ∨ op = 5#32 ∨ op = 6#32 ∨ op = 7#32 ∨
            op = 8#32 ∨ op = 11#32 ∨ op = 12#32 ∨ op = 13#32 ∨ op = 14#32 ∨ op = 15#32) →
            LiveExprIn H' res (.lit (.natVal (lkNatBinOpEval op n1 n2)))) ∧
          ((op = 9#32 ∨ op = 10#32) →
            LiveExprIn H' res (.const
              (if lkNatPredEval op n1 n2 then lkStrName2 "Bool" "true"
               else lkStrName2 "Bool" "false") []))) →
        Q (res, ()) m'

theorem lkReduceNatBinopLiveSpec_xfree : lkReduceNatBinopLiveSpec.XFree := by xfree

theorem lkReduceNatBinopLiveSpec_mono : SpecMono lkReduceNatBinopLiveSpec := by
  rintro ⟨rt, pool, op, v1, v2, ⟨⟩⟩ m Q1 Q2 _ _
    ⟨M, H, R, n1, n2, ext, F, hFr, hinv, hv1, hv2, hm, hQ⟩ himp
  exact ⟨M, H, R, n1, n2, ext, F, hFr, hinv, hv1, hv2, hm,
    fun res H' m' hle hLe hSt hm' hOv hr => himp _ _ (hQ res H' m' hle hLe hSt hm' hOv hr)⟩

/-- Real compiled C0 WP for `lk_reduce_nat_binop.body` (`0` mocks, `0` shadowing, all `14` ops,
inductively closed on `LkAlgHeapInvLe` with `0` extra hypotheses)! -/
theorem lk_reduce_nat_binop_live_wp (Γ : Env)
    (hBeq : Γ.Has "lk_nat_beq" lkNatBeqViewSpec)
    (hBle : Γ.Has "lk_nat_ble" lkNatBleViewSpec)
    (hNil : Γ.Has "lk_list_nil" lkListNilSpec)
    (hMkC2 : Γ.Has "lk_mk_const_str2" lkMkConstStr2ExtSpec)
    (hAdd : Γ.Has "lk_nat_add" lkNatAddViewSpec)
    (hSub : Γ.Has "lk_nat_sub" lkNatSubViewSpec)
    (hMul : Γ.Has "lk_nat_mul" lkNatMulSpec)
    (hDiv : Γ.Has "lk_nat_div" lkNatDivViewSpec)
    (hMod : Γ.Has "lk_nat_mod" lkNatModViewSpec)
    (hGcd : Γ.Has "lk_nat_gcd" lkNatGcdViewSpec)
    (hPow : Γ.Has "lk_nat_pow" lkNatPowTwoZoneExtSpec)
    (hLand : Γ.Has "lk_nat_land" lkNatLandViewSpec)
    (hLor : Γ.Has "lk_nat_lor" lkNatLorViewSpec)
    (hLxor : Γ.Has "lk_nat_lxor" lkNatLxorViewSpec)
    (hShl : Γ.Has "lk_nat_shl" lkNatShlViewSpec)
    (hShr : Γ.Has "lk_nat_shr" lkNatShrViewSpec)
    (hLitNat : Γ.Has "lk_lit_mk_nat" (lkLitMkExtSpec 0))
    (hMkLit : Γ.Has "lk_expr_mk_lit" lkExprMkLitExtSpec) :
    ∀ xs m Q X, lkReduceNatBinopLiveSpec xs m Q X →
      Func.wp Γ lk_reduce_nat_binop.body xs m Q X := by
  dsimp [lk_reduce_nat_binop]; rintro ⟨rt, pool, op, v1, v2, ⟨⟩⟩ m Q X
    ⟨M, H, R, n1, n2, ext, F, hExtFr, hinv, hv1, hv2, hm, hQ⟩
  unfold Func.wp lk_reduce_nat_binop_body
  have hmpzLe : LkHeapMpzBoundLe H := hinv.2.2.2.2.1
  by_cases hpred : op = 9#32 ∨ op = 10#32
  · have hNotGr : ¬ (op = 2#32 ∨ op = 4#32 ∨ op = 8#32 ∨ op = 14#32) := fun h => by
      rcases hpred with rfl | rfl <;> rcases h with h | h | h | h <;> cases h
    obtain ⟨va, vb, Rro, hwfA, hwfB, hmRo⟩ :=
      lkTwoZoneExt_liveNatPairView_readOnly_le hmpzLe hv1 hv2 hm
    refine wp_join_group (fun _ mJ => mJ = m) (fun _ _ mJ hmJ => ?_) (fun J hJ => ?_)
    · subst mJ
      refine wp_join_group
        (fun (p : Tup Val [i64]) mJ =>
          mJ = m ∧ (p.1 ≠ 0#64 ↔ lkNatPredEval op n1 n2 = true))
        (fun _ ⟨b, ⟨⟩⟩ mJ ⟨hmJ, hbIff⟩ => ?_) (fun J2 hJ2 => ?_)
      · dsimp only at hbIff; subst mJ
        by_cases hb0 : b ≠ 0#64
        · have hpt : lkNatPredEval op n1 n2 = true := hbIff.mp hb0
          sym => fsteps_nogrp; ftactic =>
            refine wp_call_spec_an hNil ?_; dsimp only [vals, Arg.val, lkListNilSpec]
            refine wp_call_spec_an hMkC2 (lkAlg_mkConstStr2_nil_step_le (by decide) (by decide)
              hExtFr hinv hm fun res H1 m1 hres => ?_)
            rcases hres with ⟨rfl, hle1, hLe1, hSt1, hm1⟩ |
                ⟨hr0, hle1, hnone1, hLe1, hSt1, hE1, hm1⟩
            · exact hQ 0#64 H1 m1 (LkHeapLe.to_on hle1)
                (by rw [ite_eq_left rfl]; exact hLe1)
                (fun hB _ => by rw [ite_eq_left rfl]; exact hSt1 hB) hm1
                (fun hgr => absurd hgr hNotGr) fun h => absurd rfl h
            · have hE1' : LiveExprIn H1 res (.const (lkStrName2 "Bool" "true") []) :=
                lkExpr_const_boolTrue_eq ▸ hE1
              exact hQ res H1 m1 (LkHeapLe.to_on hle1)
                (by rw [ite_eq_right hr0]; exact hLe1)
                (fun hB _ => by rw [ite_eq_right hr0]; exact hSt1 hB) hm1
                (fun hgr => absurd hgr hNotGr) fun _ =>
                  ⟨hle1, hnone1,
                   (fun h => by
                     rcases hpred with rfl | rfl <;>
                       rcases h with h | h | h | h | h | h | h | h | h | h | h | h <;> cases h),
                   fun _ => by rw [hpt]; exact hE1'⟩
        · have hbEq0 : b = 0#64 := Decidable.of_not_not hb0
          have hpf : lkNatPredEval op n1 n2 = false := by
            cases h : lkNatPredEval op n1 n2
            · rfl
            · exact absurd (hbIff.mpr h) hb0
          subst hbEq0
          sym => fsteps_nogrp; ftactic =>
            refine wp_call_spec_an hNil ?_; dsimp only [vals, Arg.val, lkListNilSpec]
            refine wp_call_spec_an hMkC2 (lkAlg_mkConstStr2_nil_step_le (by decide) (by decide)
              hExtFr hinv hm fun res H1 m1 hres => ?_)
            rcases hres with ⟨rfl, hle1, hLe1, hSt1, hm1⟩ |
                ⟨hr0, hle1, hnone1, hLe1, hSt1, hE1, hm1⟩
            · exact hQ 0#64 H1 m1 (LkHeapLe.to_on hle1)
                (by rw [ite_eq_left rfl]; exact hLe1)
                (fun hB _ => by rw [ite_eq_left rfl]; exact hSt1 hB) hm1
                (fun hgr => absurd hgr hNotGr) fun h => absurd rfl h
            · have hE1' : LiveExprIn H1 res (.const (lkStrName2 "Bool" "false") []) :=
                lkExpr_const_boolFalse_eq ▸ hE1
              exact hQ res H1 m1 (LkHeapLe.to_on hle1)
                (by rw [ite_eq_right hr0]; exact hLe1)
                (fun hB _ => by rw [ite_eq_right hr0]; exact hSt1 hB) hm1
                (fun hgr => absurd hgr hNotGr) fun _ =>
                  ⟨hle1, hnone1,
                   (fun h => by
                     rcases hpred with rfl | rfl <;>
                       rcases h with h | h | h | h | h | h | h | h | h | h | h | h <;> cases h),
                   fun _ => by rw [hpf]; exact hE1'⟩
      · rcases hpred with rfl | rfl
        · sym => fsteps_nogrp; ftactic =>
            refine wp_call_spec_an hBeq ⟨n1, n2, va, vb, Rro, hwfA, hwfB, hmRo, ?_⟩
            sym => fsteps; ftactic =>
              refine ⟨rfl, ?_⟩; dsimp only [lkNatPredEval]; simp only [↓reduceIte]
              by_cases heq : n1 = n2 <;> simp [heq]
        · sym => fsteps_nogrp; ftactic =>
            refine wp_call_spec_an hBle ⟨n1, n2, va, vb, Rro, hwfA, hwfB, hmRo, ?_⟩
            sym => fsteps; ftactic =>
              refine ⟨rfl, ?_⟩; dsimp only [lkNatPredEval]
              simp only [show (10#32 : BitVec 32) ≠ 9#32 by decide, ↓reduceIte]
              by_cases hle : n1 ≤ n2 <;> simp [hle]
    · rcases hpred with rfl | rfl <;> (sym => fsteps; ftactic => rfl)
  · have hne9 : op ≠ 9#32 := fun h => hpred (Or.inl h)
    have hne10 : op ≠ 10#32 := fun h => hpred (Or.inr h)
    let PBin : Tup Val [i64] → Mem 64 → Prop := fun p m1 =>
      ∃ H1, LkFreshMpzStep H H1 p.1 (lkNatBinOpEval op n1 n2) ∧
        (¬ (op = 2#32 ∨ op = 4#32 ∨ op = 8#32 ∨ op = 14#32) →
          LkHeapMpzBoundWf H → limbLenNat (lkNatBinOpEval op n1 n2) < lkMaxMpzLimbs) ∧
        (LkTwoZoneExtInv rt H1 LkPersistMap.empty ext ⋆ F) m1
    refine wp_join_group (fun _ _ => False) (fun _ _ _ hf => False.elim hf) fun _ _ => ?_
    sym => fsteps_nogrp; ftactic =>
      refine wp_join_group PBin (fun _ ⟨r, ⟨⟩⟩ m1 ⟨H1, hStep1, hNonGr, hm1⟩ => ?_)
        (fun J0 hJ0 => ?_)
      · dsimp only at hStep1 hNonGr hm1
        obtain ⟨hle1, hLe1, hSt1⟩ := lkAlgHeapInvLe_of_freshMpzStep hinv hStep1
        have hStrict1 : LkHeapMpzBoundWf H → lkNatBinOpStrictOk op n1 n2 →
            LkAlgHeapInv M H1 (if r = 0#64 then R else rcAdd1 R r) := fun hB hOk => by
          by_cases hgr : op = 2#32 ∨ op = 4#32 ∨ op = 8#32 ∨ op = 14#32
          · exact hSt1 hB (hOk hgr)
          · exact hSt1 hB (Nat.ne_of_lt (hNonGr hgr hB))
        by_cases hr0 : r = 0#64
        · subst hr0; rw [ite_eq_left rfl] at hLe1 hStrict1
          sym => fsteps; ftactic =>
            exact hQ 0#64 H1 m1 (LkHeapLe.to_on hle1) (by rw [ite_eq_left rfl]; exact hLe1)
              (fun hB hOk => by rw [ite_eq_left rfl]; exact hStrict1 hB hOk) hm1
              (fun _ hOv => lkFreshMpzStep_overflow_zero hinv.1 hStep1 hOv)
              fun h => absurd rfl h
        · rw [ite_eq_right hr0] at hLe1 hStrict1
          have hNoOv : ∀ {P : Prop},
              (op = 2#32 ∨ op = 4#32 ∨ op = 8#32 ∨ op = 14#32) →
              lkMaxMpzLimbs < limbLenNat (lkNatBinOpEval op n1 n2) → P := fun _ hOv =>
            absurd (lkFreshMpzStep_overflow_zero hinv.1 hStep1 hOv).1 hr0
          have hRNat : LiveNatIn H1 r (lkNatBinOpEval op n1 n2) := (hStep1.2 hr0).1
          sym => fsteps_nogrp; ftactic =>
            refine wp_call_spec_an hLitNat (lkAlg_litMkNat_step_le hExtFr hLe1 hRNat hm1
              fun lit H2 m2 hres2 => ?_)
            rcases hres2 with ⟨rfl, hle2, hLe2, hSt2, hm2⟩ |
                ⟨hl0, hle2, _, hLe2, hSt2, hLit2, hm2⟩
            · have hle02 := heapLe_trans_leOn_an hinv.2.1 hinv.2.2.2.2.2.2.2 hle1 hle2
              sym => fsteps; ftactic =>
                exact hQ 0#64 H2 m2 hle02 (by rw [ite_eq_left rfl]; exact hLe2)
                  (fun hB hOk => by
                    rw [ite_eq_left rfl]; exact hSt2 (hStrict1 hB hOk).2.2.2.2.1)
                  hm2 hNoOv fun h => absurd rfl h
            · have hle02 := hle1.trans hle2
              sym => fsteps_nogrp; ftactic =>
                refine wp_call_spec_an hMkLit (lkAlg_exprMkLit_nat_step_le hExtFr hLe2 hLit2 hm2
                  fun res H3 m3 hres3 => ?_)
                rcases hres3 with ⟨rfl, hle3, hLe3, hSt3, hm3⟩ |
                    ⟨he0, hle3, hnone3, hLe3, hSt3, hE3, hm3⟩
                · have hle03 := heapLe_trans_leOn_an hinv.2.1 hinv.2.2.2.2.2.2.2 hle02 hle3
                  exact hQ 0#64 H3 m3 hle03 (by rw [ite_eq_left rfl]; exact hLe3)
                    (fun hB hOk => by
                      rw [ite_eq_left rfl]
                      exact hSt3 (hSt2 (hStrict1 hB hOk).2.2.2.2.1).2.2.2.2.1)
                    hm3 hNoOv fun h => absurd rfl h
                · exact hQ res H3 m3 (LkHeapLe.to_on (hle02.trans hle3))
                    (by rw [ite_eq_right he0]; exact hLe3)
                    (fun hB hOk => by
                      rw [ite_eq_right he0]
                      exact hSt3 (hSt2 (hStrict1 hB hOk).2.2.2.2.1).2.2.2.2.1)
                    hm3 hNoOv fun _ =>
                      ⟨hle02.trans hle3, heapNone_of_le_an hle02 hnone3,
                       fun _ => hE3, fun h => absurd h hpred⟩
      · by_cases h2 : op = 2#32
        · subst h2; sym => fsteps_nogrp; ftactic =>
            refine wp_call_spec_an hAdd (lkAlg_natAdd_twoZoneExt hmpzLe hv1 hv2 hm
              fun r H1 m1 hS1 hm1 => ?_)
            exact hJ0 (r, ()) m1 ⟨H1, by simpa [lkNatBinOpEval] using hS1,
              fun h _ => absurd (Or.inl rfl) h, hm1⟩
        · sym => fsteps_nogrp; ftactic =>
            refine wp_join_group PBin (fun _ p m1 hp => hJ0 p m1 hp) fun J1 hJ1 => ?_
            by_cases h3 : op = 3#32
            · subst h3; sym => fsteps_nogrp; ftactic =>
                refine wp_call_spec_an hSub (lkAlg_natSub_twoZoneExt hmpzLe hv1 hv2 hm
                  fun r H1 m1 hS1 hLim1 hm1 => ?_)
                exact hJ1 (r, ()) m1 ⟨H1, by simpa [lkNatBinOpEval] using hS1,
                  fun _ hB => by simpa [lkNatBinOpEval] using hLim1 hB, hm1⟩
            · sym => fsteps_nogrp; ftactic =>
                refine wp_join_group PBin (fun _ p m1 hp => hJ1 p m1 hp) fun J2 hJ2 => ?_
                by_cases h4 : op = 4#32
                · subst h4; sym => fsteps_nogrp; ftactic =>
                    refine wp_call_spec_an hMul (lkAlg_natMul_twoZoneExt hmpzLe hv1 hv2 hm
                      fun r H1 m1 hS1 hm1 => ?_)
                    exact hJ2 (r, ()) m1 ⟨H1, by simpa [lkNatBinOpEval] using hS1,
                      fun h _ => absurd (Or.inr (Or.inl rfl)) h, hm1⟩
                · sym => fsteps_nogrp; ftactic =>
                    refine wp_join_group PBin (fun _ p m1 hp => hJ2 p m1 hp) fun J3 hJ3 => ?_
                    by_cases h5 : op = 5#32
                    · subst h5; sym => fsteps_nogrp; ftactic =>
                        refine wp_call_spec_an hDiv (lkAlg_natDiv_twoZoneExt hmpzLe hv1 hv2 hm
                          fun r H1 m1 hS1 hLim1 hm1 => ?_)
                        exact hJ3 (r, ()) m1 ⟨H1, by simpa [lkNatBinOpEval] using hS1,
                          fun _ hB => by simpa [lkNatBinOpEval] using hLim1 hB, hm1⟩
                    · sym => fsteps_nogrp; ftactic =>
                        refine wp_join_group PBin (fun _ p m1 hp => hJ3 p m1 hp) fun J4 hJ4 => ?_
                        by_cases h6 : op = 6#32
                        · subst h6; sym => fsteps_nogrp; ftactic =>
                            refine wp_call_spec_an hMod (lkAlg_natMod_twoZoneExt hmpzLe hv1 hv2 hm
                              fun r H1 m1 hS1 hLim1 hm1 => ?_)
                            exact hJ4 (r, ()) m1 ⟨H1, by simpa [lkNatBinOpEval] using hS1,
                              fun _ hB => by simpa [lkNatBinOpEval] using hLim1 hB, hm1⟩
                        · sym => fsteps_nogrp; ftactic =>
                            refine wp_join_group PBin (fun _ p m1 hp => hJ4 p m1 hp)
                              fun J5 hJ5 => ?_
                            by_cases h7 : op = 7#32
                            · subst h7; sym => fsteps_nogrp; ftactic =>
                                refine wp_call_spec_an hGcd (lkAlg_natGcd_twoZoneExt hmpzLe hv1 hv2
                                  hm fun r H1 m1 hS1 hLim1 hm1 => ?_)
                                exact hJ5 (r, ()) m1 ⟨H1, by simpa [lkNatBinOpEval] using hS1,
                                  fun _ hB => by simpa [lkNatBinOpEval] using hLim1 hB, hm1⟩
                            · sym => fsteps_nogrp; ftactic =>
                                refine wp_join_group PBin (fun _ p m1 hp => hJ5 p m1 hp)
                                  fun J6 hJ6 => ?_
                                by_cases h8 : op = 8#32
                                · subst h8; sym => fsteps_nogrp; ftactic =>
                                    refine wp_call_spec_an hPow ⟨H, ext, n1, n2, F, hExtFr, hv1,
                                      hv2, hm, fun r H1 m1 hS1 hm1 => ?_⟩
                                    exact hJ6 (r, ()) m1 ⟨H1, by simpa [lkNatBinOpEval] using hS1,
                                      fun h _ => absurd (Or.inr (Or.inr (Or.inl rfl))) h, hm1⟩
                                · sym => fsteps_nogrp; ftactic =>
                                    refine wp_join_group PBin (fun _ p m1 hp => hJ6 p m1 hp)
                                      fun J7 hJ7 => ?_
                                    by_cases h11 : op = 11#32
                                    · subst h11; sym => fsteps_nogrp; ftactic =>
                                        refine wp_call_spec_an hLand (lkAlg_natLand_twoZoneExt
                                          hmpzLe hv1 hv2 hm fun r H1 m1 hS1 hLim1 hm1 => ?_)
                                        exact hJ7 (r, ()) m1 ⟨H1,
                                          by simpa [lkNatBinOpEval] using hS1,
                                          fun _ hB => by simpa [lkNatBinOpEval] using hLim1 hB, hm1⟩
                                    · sym => fsteps_nogrp; ftactic =>
                                        refine wp_join_group PBin (fun _ p m1 hp => hJ7 p m1 hp)
                                          fun J8 hJ8 => ?_
                                        by_cases h12 : op = 12#32
                                        · subst h12; sym => fsteps_nogrp; ftactic =>
                                            refine wp_call_spec_an hLor (lkAlg_natLor_twoZoneExt
                                              hmpzLe hv1 hv2 hm fun r H1 m1 hS1 hLim1 hm1 => ?_)
                                            exact hJ8 (r, ()) m1 ⟨H1,
                                              by simpa [lkNatBinOpEval] using hS1,
                                              fun _ hB => by simpa [lkNatBinOpEval] using hLim1 hB,
                                              hm1⟩
                                        · sym => fsteps_nogrp; ftactic =>
                                            refine wp_join_group PBin
                                              (fun _ p m1 hp => hJ8 p m1 hp) fun J9 hJ9 => ?_
                                            by_cases h13 : op = 13#32
                                            · subst h13; sym => fsteps_nogrp; ftactic =>
                                                refine wp_call_spec_an hLxor
                                                  (lkAlg_natLxor_twoZoneExt hmpzLe hv1 hv2 hm
                                                    fun r H1 m1 hS1 hLim1 hm1 => ?_)
                                                exact hJ9 (r, ()) m1 ⟨H1,
                                                  by simpa [lkNatBinOpEval] using hS1,
                                                  fun _ hB => by
                                                    simpa [lkNatBinOpEval] using hLim1 hB, hm1⟩
                                            · sym => fsteps_nogrp; ftactic =>
                                                refine wp_join_group PBin
                                                  (fun _ p m1 hp => hJ9 p m1 hp) fun J10 hJ10 => ?_
                                                by_cases h14 : op = 14#32
                                                · subst h14; sym => fsteps_nogrp; ftactic =>
                                                    refine wp_call_spec_an hShl
                                                      (lkAlg_natShl_twoZoneExt hmpzLe hv1 hv2 hm
                                                        fun r H1 m1 hS1 hm1 => ?_)
                                                    exact hJ10 (r, ()) m1 ⟨H1,
                                                      by simpa [lkNatBinOpEval] using hS1,
                                                      fun h _ =>
                                                        absurd (Or.inr (Or.inr (Or.inr rfl))) h,
                                                      hm1⟩
                                                · by_cases h15 : op = 15#32
                                                  · subst h15; sym => fsteps_nogrp; ftactic =>
                                                      refine wp_call_spec_an hShr
                                                        (lkAlg_natShr_twoZoneExt hmpzLe hv1 hv2 hm
                                                          fun r H1 m1 hS1 hLim1 hm1 => ?_)
                                                      exact hJ10 (r, ()) m1 ⟨H1,
                                                        by simpa [lkNatBinOpEval] using hS1,
                                                        fun _ hB => by
                                                          simpa [lkNatBinOpEval] using hLim1 hB,
                                                        hm1⟩
                                                  · sym => fsteps; ftactic =>
                                                      exact hQ 0#64 H m (LkHeapLeOn.refl _ H)
                                                        (by rw [ite_eq_left rfl]; exact hinv)
                                                        (fun hB _ => by
                                                          rw [ite_eq_left rfl]
                                                          exact hinv.to_strict hB)
                                                        hm (fun _ _ => ⟨rfl, rfl⟩)
                                                        fun h => absurd rfl h

/-- **Unconditional `0`-extra-hypothesis inductive `LkAlgHeapInvLe` lift** of compiled
`lk_reduce_nat_binop` (all `14` ops, ZERO `hStrict` guard, plus overflow `res = 0#64 ∧ H' = H`)! -/
theorem lkAlgLe_reduceNatBinop_alg {M : Nat} {rt pool v1 v2 : BitVec 64} {op : BitVec 32}
    {n1 n2 : Nat} {H : LkHeapMap} {R : BitVec 64 → Nat} {ext : AllocMap}
    {F : Mem 64 → Prop} {m : Mem 64} {Q : Post [i64]} {X : XPost}
    (hExtFr : LkExtFramed ext F) (hinv : LkAlgHeapInvLe M H R)
    (hv1 : LiveNatIn H v1 n1) (hv2 : LiveNatIn H v2 n2)
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m)
    (hQ : ∀ res H' m', LkHeapLeOn (HeapReach H (rcSupp R)) H H' →
      LkAlgHeapInvLe M H' (if res = 0#64 then R else rcAdd1 R res) →
      (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆ F) m' →
      ((op = 2#32 ∨ op = 4#32 ∨ op = 8#32 ∨ op = 14#32) →
        lkMaxMpzLimbs < limbLenNat (lkNatBinOpEval op n1 n2) → res = 0#64 ∧ H' = H) →
      (res ≠ 0#64 → H ⊆_heap H' ∧ H res = none ∧
        ((op = 2#32 ∨ op = 3#32 ∨ op = 4#32 ∨ op = 5#32 ∨ op = 6#32 ∨ op = 7#32 ∨
          op = 8#32 ∨ op = 11#32 ∨ op = 12#32 ∨ op = 13#32 ∨ op = 14#32 ∨ op = 15#32) →
          LiveExprIn H' res (.lit (.natVal (lkNatBinOpEval op n1 n2)))) ∧
        ((op = 9#32 ∨ op = 10#32) →
          LiveExprIn H' res (.const
            (if lkNatPredEval op n1 n2 then lkStrName2 "Bool" "true"
             else lkStrName2 "Bool" "false") []))) →
      Q (res, ()) m') :
    lkReduceNatBinopLiveSpec (rt, pool, op, v1, v2, ()) m Q X :=
  ⟨M, H, R, n1, n2, ext, F, hExtFr, hinv, hv1, hv2, hm,
   fun res H' m' hle hLe _ hm' hOv hres => hQ res H' m' hle hLe hm' hOv hres⟩

/-- **Unconditional `0`-extra-hypothesis `SfUnifiedTcInvAtLe` discharge** of
`WhnfCastBLowerExtH.reduceNatBinop_ok` from real compiled `lk_reduce_nat_binop` (all `14` ops,
ZERO `hStrict` guard, plus explicit overflow `res = 0#64 ∧ H' = H`)! -/
theorem sfuLe_reduceNatBinop_ok {InBound bud env oc lkenv v okV cfg Ψ} {Γ : Env}
    {fvSt H R A F Δ lps k op v1 v2 n1 n2 m} {Q : Post [i64]}
    (hRed : Γ.Has "lk_reduce_nat_binop" lkReduceNatBinopLiveSpec)
    (hm : SfUnifiedTcInvAtLe (InBound := InBound) (bud := bud) (env := env) (oc := oc)
      (lkenv := lkenv) (v := v) (okV := okV) cfg Ψ fvSt H (R, A, F) Δ lps k m)
    (hv1 : LiveNatIn H v1 n1) (hv2 : LiveNatIn H v2 n2)
    (hQ : ∀ res H' m', LkHeapLeOn (sfRcReach cfg H R) H H' →
      SfUnifiedTcInvAtLe cfg Ψ fvSt H' (if res = 0#64 then R else rcAdd1 R res, A, F) Δ lps k m' →
      ((op = 2#32 ∨ op = 4#32 ∨ op = 8#32 ∨ op = 14#32) →
        lkMaxMpzLimbs < limbLenNat (lkNatBinOpEval op n1 n2) → res = 0#64 ∧ H' = H) →
      (res ≠ 0#64 → H ⊆_heap H' ∧ H res = none ∧
        ((op = 2#32 ∨ op = 3#32 ∨ op = 4#32 ∨ op = 5#32 ∨ op = 6#32 ∨ op = 7#32 ∨
          op = 8#32 ∨ op = 11#32 ∨ op = 12#32 ∨ op = 13#32 ∨ op = 14#32 ∨ op = 15#32) →
          LiveExprIn H' res (.lit (.natVal (lkNatBinOpEval op n1 n2)))) ∧
        ((op = 9#32 ∨ op = 10#32) →
          LiveExprIn H' res (.const
            (if lkNatPredEval op n1 n2 then lkStrName2 "Bool" "true"
             else lkStrName2 "Bool" "false") []))) →
      Q (res, ()) m') :
    Γ "lk_reduce_nat_binop" [i64, i64, i32, i64, i64] [i64]
      (cfg.base.rt, cfg.base.pool, op, v1, v2, ()) m Q (fun _ _ _ _ => False) := by
  rcases hm with ⟨hFr, dyn, cs, R_pin, hdisjA, hwfH, hndH, hmdH, hmpz, hmpzLe, hcs0, hrc, hRlive,
    hcs, hfl, hcompat, hndV, hch, hlp, hrlp, hmem⟩
  let R_base : BitVec 64 → Nat := fun q => rcUnit dyn.head q + sfTcCachesMapRc cs q + R_pin q
  let R_tot : BitVec 64 → Nat := fun q => R_base q + rcFull cfg.R_env R q
  let Frest : Mem 64 → Prop :=
    (lkTypeCheckerMem cfg.base.tc cfg.base.st dyn.head dyn.numIdx cfg.base.pool cfg.base.defSafety
      dyn.er dyn.lpP dyn.recD dyn.maxRecD dyn.fl dyn.err dyn.pad dyn.d1 dyn.d2 dyn.dn
      cfg.base.hooks cfg.base.natMax ⋆
     cell64 cfg.base.st cfg.base.rt ⋆ cell64 (cfg.base.st + 8#64) cfg.base.pool ⋆
     cell64 (cfg.base.st + 16#64) cfg.base.envP ⋆ region (cfg.base.st + 24#64) 16 ⋆
     cell64 (cfg.base.st + 208#64) (lkTcEnvVerTag cfg.base.envP cfg.base.envVer) ⋆
     lkEnvLiveMemVerCov H cfg.R_env cfg.base.envP cfg.base.envVer lkenv ⋆
     SfUnifiedHooksMem cfg Ψ) ⋆ cs.mem cfg.base.st ⋆ F
  have hExtFr : LkExtFramed (allocMapUnion cs.bufLive A) Frest := sfu_extFramed hFr hcs
  have hAlg0 : LkAlgHeapInvLe cfg.base.M H R_tot :=
    ⟨hwfH, hndH, hmdH, hmpz, hmpzLe, hcs0, hrc, hRlive⟩
  apply hRed
  refine lkAlgLe_reduceNatBinop_alg hExtFr hAlg0 hv1 hv2 (by dsimp only [Frest]; fperm hmem)
    fun res H' m' hleTot hLe hm' hOv hres => ?_
  have hAlgR' : LkAlgHeapInvLe cfg.base.M H'
      (fun q => R_base q + rcFull cfg.R_env (if res = 0#64 then R else rcAdd1 R res) q) := by
    by_cases hr0 : res = 0#64
    · rw [ite_eq_left hr0] at hLe ⊢; exact hLe
    · rw [ite_eq_right hr0] at hLe ⊢; rwa [rcAdd1_tot_eq_an] at hLe
  obtain ⟨hleRc, hm'Inv⟩ := sfuLe_repack_alg_leOn hFr hdisjA hndH hRlive hcs hfl hcompat hndV hch
    hlp hrlp hleTot hAlgR' (by dsimp only [Frest] at hm'; fperm hm')
  exact hQ res H' m' hleRc hm'Inv hOv hres

/-- `SfUnifiedTcInvAt` discharge of `WhnfCastBLowerExtH.reduceNatBinop_ok` from real compiled
`lk_reduce_nat_binop` (unconditional for all `10` non-growing ops AND all overflow inputs;
excludes only exact boundary `limbLenNat res = lkMaxMpzLimbs` on `ADD`/`MUL`/`POW`/`SHL`)! -/
theorem sfu_reduceNatBinop_ok {InBound bud env oc lkenv v okV cfg Ψ} {Γ : Env}
    {fvSt H R A F Δ lps k op v1 v2 n1 n2 m} {Q : Post [i64]}
    (hRed : Γ.Has "lk_reduce_nat_binop" lkReduceNatBinopLiveSpec)
    (hm : SfUnifiedTcInvAt (InBound := InBound) (bud := bud) (env := env) (oc := oc)
      (lkenv := lkenv) (v := v) (okV := okV) cfg Ψ fvSt H (R, A, F) Δ lps k m)
    (hv1 : LiveNatIn H v1 n1) (hv2 : LiveNatIn H v2 n2)
    (hStrict : lkNatBinOpStrictOk op n1 n2)
    (hQ : ∀ res H' m', LkHeapLeOn (sfRcReach cfg H R) H H' →
      SfUnifiedTcInvAt cfg Ψ fvSt H' (if res = 0#64 then R else rcAdd1 R res, A, F) Δ lps k m' →
      ((op = 2#32 ∨ op = 4#32 ∨ op = 8#32 ∨ op = 14#32) →
        lkMaxMpzLimbs < limbLenNat (lkNatBinOpEval op n1 n2) → res = 0#64 ∧ H' = H) →
      (res ≠ 0#64 → H ⊆_heap H' ∧ H res = none ∧
        ((op = 2#32 ∨ op = 3#32 ∨ op = 4#32 ∨ op = 5#32 ∨ op = 6#32 ∨ op = 7#32 ∨
          op = 8#32 ∨ op = 11#32 ∨ op = 12#32 ∨ op = 13#32 ∨ op = 14#32 ∨ op = 15#32) →
          LiveExprIn H' res (.lit (.natVal (lkNatBinOpEval op n1 n2)))) ∧
        ((op = 9#32 ∨ op = 10#32) →
          LiveExprIn H' res (.const
            (if lkNatPredEval op n1 n2 then lkStrName2 "Bool" "true"
             else lkStrName2 "Bool" "false") []))) →
      Q (res, ()) m') :
    Γ "lk_reduce_nat_binop" [i64, i64, i32, i64, i64] [i64]
      (cfg.base.rt, cfg.base.pool, op, v1, v2, ()) m Q (fun _ _ _ _ => False) := by
  rcases hm with ⟨hFr, dyn, cs, R_pin, hdisjA, hwfH, hndH, htc, hmpz, hmpzB, hcs0, hrc, hRlive,
    hcs, hfl, hcompat, hndV, hch, hlp, hrlp, hmem⟩
  let R_base : BitVec 64 → Nat := fun q => rcUnit dyn.head q + sfTcCachesMapRc cs q + R_pin q
  let R_tot : BitVec 64 → Nat := fun q => R_base q + rcFull cfg.R_env R q
  let Frest : Mem 64 → Prop :=
    (lkTypeCheckerMem cfg.base.tc cfg.base.st dyn.head dyn.numIdx cfg.base.pool cfg.base.defSafety
      dyn.er dyn.lpP dyn.recD dyn.maxRecD dyn.fl dyn.err dyn.pad dyn.d1 dyn.d2 dyn.dn
      cfg.base.hooks cfg.base.natMax ⋆
     cell64 cfg.base.st cfg.base.rt ⋆ cell64 (cfg.base.st + 8#64) cfg.base.pool ⋆
     cell64 (cfg.base.st + 16#64) cfg.base.envP ⋆ region (cfg.base.st + 24#64) 16 ⋆
     cell64 (cfg.base.st + 208#64) (lkTcEnvVerTag cfg.base.envP cfg.base.envVer) ⋆
     lkEnvLiveMemVerCov H cfg.R_env cfg.base.envP cfg.base.envVer lkenv ⋆
     SfUnifiedHooksMem cfg Ψ) ⋆ cs.mem cfg.base.st ⋆ F
  have hExtFr : LkExtFramed (allocMapUnion cs.bufLive A) Frest := sfu_extFramed hFr hcs
  have hAlg0 : LkAlgHeapInv cfg.base.M H R_tot :=
    ⟨hwfH, hndH, htc, hmpz, hmpzB, hcs0, hrc, hRlive⟩
  apply hRed
  refine ⟨cfg.base.M, H, R_tot, n1, n2, allocMapUnion cs.bufLive A, Frest, hExtFr, hAlg0.to_le,
    hv1, hv2, by dsimp only [Frest]; fperm hmem, fun res H' m' hleTot _ hSt hm' hOv hres => ?_⟩
  have hAlg' := hSt hmpzB hStrict
  have hAlgR' : LkAlgHeapInv cfg.base.M H'
      (fun q => R_base q + rcFull cfg.R_env (if res = 0#64 then R else rcAdd1 R res) q) := by
    by_cases hr0 : res = 0#64
    · rw [ite_eq_left hr0] at hAlg' ⊢; exact hAlg'
    · rw [ite_eq_right hr0] at hAlg' ⊢; rwa [rcAdd1_tot_eq_an] at hAlg'
  obtain ⟨hleRc, hm'Inv⟩ := sfu_repack_alg_leOn hFr hdisjA hndH hRlive hcs hfl hcompat hndV hch
    hlp hrlp hleTot hAlgR' (by dsimp only [Frest] at hm'; fperm hm')
  exact hQ res H' m' hleRc hm'Inv hOv hres

end

/-! ## 5. Direct `#assert_std3` Audit Guards (100% of Public Declarations) -/

#assert_std3 lkExprToNatValLiveSpec
#assert_std3 lkExprToNatValLiveSpec_xfree
#assert_std3 lkExprToNatValLiveSpec_mono
#assert_std3 lk_expr_to_nat_val_live_wp
#assert_std3 sfu_exprToNatVal_ok
#assert_std3 lkNatLitToCtorLiveSpec
#assert_std3 lkNatLitToCtorLiveSpec_xfree
#assert_std3 lkNatLitToCtorLiveSpec_mono
#assert_std3 lk_nat_lit_to_ctor_live_wp
#assert_std3 sfu_natLitToCtor_ok
#assert_std3 SfUnifiedTcInvAtLe
#assert_std3 SfUnifiedTcInvHLe
#assert_std3 SfUnifiedTcInvAt.to_le
#assert_std3 SfUnifiedTcInvAtLe.to_strict
#assert_std3 SfUnifiedTcInvAtLe.to_liveHeapInv
#assert_std3 lkAlgLe_natSucc_alg
#assert_std3 lkAlg_natSucc_alg
#assert_std3 sfuLe_natSucc_ok
#assert_std3 sfu_natSucc_ok
#assert_std3 lkNatBinOpStrictOk
#assert_std3 lkReduceNatBinopLiveSpec
#assert_std3 lkReduceNatBinopLiveSpec_xfree
#assert_std3 lkReduceNatBinopLiveSpec_mono
#assert_std3 lk_reduce_nat_binop_live_wp
#assert_std3 lkAlgLe_reduceNatBinop_alg
#assert_std3 sfuLe_reduceNatBinop_ok
#assert_std3 sfu_reduceNatBinop_ok

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgNatRecWpNat
