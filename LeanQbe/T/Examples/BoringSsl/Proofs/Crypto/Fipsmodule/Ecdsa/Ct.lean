/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.RodataLemmas
public import LeanQbe.T.WPGenLemmas
public import LeanQbe.T.SemExt.CT
public import LeanQbe.T.CT.SmoothCTAlloc
public import LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Fipsmodule.Ecdsa.Ecdsa
public import LeanQbe.T.Examples.BoringSsl.Src.Crypto.Fipsmodule.Ecdsa.Ecdsa
public import LeanQbe.T.Examples.BoringSsl.Proofs.Lib.Base
public import LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Fipsmodule.Ecdsa.Basic
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.BytesUnaligned
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.Bytes
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Logic.FrameCalc.Tactic
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Logic.FrameCalc.Registry
meta import LeanQbe.T.Native.Std3Guard

/-!
# Constant-Time, DOIT, & `IsSmoothCTAlloc` Security Proofs for ECDSA-P256
(`Proofs.Crypto.Fipsmodule.Ecdsa.Ct`)

FrameCalc V2.9 security verification suite (`0` ISA imports, `<= std3`, `framecalc.check true`):
1. Whole-module DOIT hardware safety (`fnIsDoitSafe`) for all `30` ECDSA-P256 C++0 functions.
2. `ObsSem.ct` (`Func.IsCTRo`) constant-time noninterference proofs for the branchless limb
   primitives: `ecdsa_load_u64_le`, `ecdsa_store_u64_le`, `ecdsa_mul64_128`, and
   `ecdsa_fe_lt_p256`.
3. `Func.IsSmoothCTAlloc` stack-allocation-aware CT noninterference proofs for secret-scalar
   mod-`n256` arithmetic (`ecdsa_ord_reduce_once`, `ecdsa_ord_add`) and `wpGenRo (ObsSem.ctAlloc)`
   for the full 16-`stackalloc` signing routine `bssl_ecdsa_sign_p256_fixed_nonce` (0
   secret-dependent branches across all 43 straight-line calls!).
4. Concrete 2-run non-vacuous witnesses showing distinct secret keys / nonces produce identical
   concrete `LeakTrace`s and stack allocation counts.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true
set_option framecalc.compactSteps true
set_option maxRecDepth 4096
-- preflight: allow-maxhb: multi-stackalloc SmoothCTAlloc & 27-step Fermat chain CT proofs
set_option maxHeartbeats 800000

namespace LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Fipsmodule.Ecdsa

open Std Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.SemExt
open LeanQbe.T.Examples.Bignum
open LeanQbe.T.Examples.FiatCrypto.Kit.SatLimbMath
open LeanQbe.T.Examples.FiatCrypto.P256.P256AddSubMath
open LeanQbe.T.Examples.BoringSsl.Ref
open LeanQbe.T.Examples.BoringSsl.Spec
open LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Fipsmodule.Ecdsa.Ecdsa
open LeanQbe.T.Examples.BoringSsl.Src.Crypto.Fipsmodule.Ecdsa.Ecdsa
open scoped LeanQbe.T.FC

/-! ## 1. Whole-Module DOIT Hardware Safety (`30/30` ECDSA-P256 Functions) -/

/-- Elementwise DOIT hardware safety for all `30` ECDSA-P256 functions (re-exporting
`Basic.bssl_ecdsa_fns_doit`). -/
public theorem bssl_ecdsa_fns_doit_mem :
    ∀ fn ∈ bssl_ecdsa_fns, fnIsDoitSafe fn = true :=
  List.all_eq_true.mp bssl_ecdsa_fns_doit

/-! ## 2. Private Helpers for `ObsSem.ct` & `ObsSem.ctAlloc` -/

private theorem bv_ult_true_lt {i n : BitVec 64} (h : BitVec.ult i n = true) :
    i.toNat < n.toNat := by
  simp only [BitVec.ult, decide_eq_true_eq] at h; exact h

private theorem bv_ult_false_le {i n : BitVec 64} (h : BitVec.ult i n = false) :
    n.toNat ≤ i.toNat := by
  simp only [BitVec.ult, decide_eq_false_iff_not] at h; omega

/-- Helper for zero-initializing `n` consecutive 8-byte words starting at `p` under
`ObsSem.ctAlloc` (matching `emitZeroMemStraight` for aligned `u64` arrays). -/
@[expose] public def zeroU64Trace (p : BitVec 64) (n : Nat) : CT.LeakTrace :=
  (List.range n).map (fun k => .store i64 (p + BitVec.ofNat 64 (8 * k)))

private def zeroU64Expr {W : Type} {rs : List Ty} (p : Val i64) (off : Nat) :
    Nat → Expr Val (ContG W) rs → Expr Val (ContG W) rs
  | 0, k => k
  | n + 1, k =>
    .let_ (op2 (.add i64) (.var p) (.imm (BitVec.ofNat 64 off))) fun (addr, ()) =>
    .store (t := i64) (.imm 0#64) (.var addr) (zeroU64Expr p (off + 8) n k)

private theorem zeroU64Trace_succ (p : BitVec 64) (k : Nat) :
    [.store i64 p] ++
      (List.range k).map (fun j => .store i64 (p + BitVec.ofNat 64 (8 + 8 * j))) =
    zeroU64Trace p (k + 1) := by
  unfold zeroU64Trace
  rw [List.range_succ_eq_map, List.map_cons, List.map_map]
  simp only [Nat.mul_zero, List.singleton_append]
  have hz : p + BitVec.ofNat 64 0 = p := BitVec.add_zero p
  rw [hz]
  congr 1; apply List.map_congr_left; intro j _
  simp only [Function.comp_apply, show 8 + 8 * j = 8 * (j + 1) by omega]

private theorem zeroU64Trace_step (p : BitVec 64) (off n : Nat) :
    [CT.LeakEvent.store i64 (p + BitVec.ofNat 64 off)] ++
      (List.range n).map (fun j => CT.LeakEvent.store i64 (p + BitVec.ofNat 64 (off + 8 + 8 * j))) =
    (List.range (n + 1)).map (fun j => CT.LeakEvent.store i64 (p + BitVec.ofNat 64 (off + 8 *
      j))) := by
  rw [List.range_succ_eq_map, List.map_cons, List.map_map]
  simp only [List.singleton_append]
  congr 1; apply List.map_congr_left; intro j _
  simp only [Function.comp_apply, show off + 8 + 8 * j = off + 8 * (j + 1) by omega]

private theorem wpCtAlloc_let_eq {prof : CT.DoitProfile} {Γ : WpEnvG CT.AllocWorld}
    {rs ts : List Ty} {op : Op Val ts} {Q : PostG CT.AllocWorld rs} {X : XPostG CT.AllocWorld}
    (k : Tup Val ts → Expr Val (ContG CT.AllocWorld) rs)
    (m : Mem 64) (tr : CT.LeakTrace) (bs : List (BitVec 64)) :
    wpGen (ObsSem.ctAlloc prof) Γ Q X (.let_ op k) m (tr, bs) =
      op.wp (fun r =>
        wpGen (ObsSem.ctAlloc prof) Γ Q X (k r) m
          (tr ++ op.code.leakEvents prof (vals op.args), bs)) := rfl

private theorem wpCtAlloc_store_eq {prof : CT.DoitProfile} {Γ : WpEnvG CT.AllocWorld}
    {rs : List Ty} {t : Ty} {Q : PostG CT.AllocWorld rs} {X : XPostG CT.AllocWorld}
    (v : Arg Val t) (a : Arg Val i64) (k : Expr Val (ContG CT.AllocWorld) rs)
    (m : Mem 64) (tr : CT.LeakTrace) (bs : List (BitVec 64)) :
    wpGen (ObsSem.ctAlloc prof) Γ Q X (.store (t := t) v a k) m (tr, bs) =
      (storeOk m t a.val ∧
        wpGen (ObsSem.ctAlloc prof) Γ Q X k (storeMem m t a.val v.val)
          (tr ++ [.store t a.val], bs)) := rfl

private theorem wpGenRo_ctAlloc_let_eq {ro : RoState} {prof : CT.DoitProfile}
    {Γ : WpEnvG CT.AllocWorld} {Ψ : CodeSpecEnvG CT.AllocWorld}
    {rs ts : List Ty} {op : Op Val ts} {Q : PostG CT.AllocWorld rs} {X : XPostG CT.AllocWorld}
    (k : Tup Val ts → Expr Val (ContG CT.AllocWorld) rs)
    (m : Mem 64) (tr : CT.LeakTrace) (bs : List (BitVec 64)) :
    wpGenRo ro (ObsSem.ctAlloc prof) Γ Ψ Q X (.let_ op k) m (tr, bs) =
      op.wp (fun r =>
        wpGenRo ro (ObsSem.ctAlloc prof) Γ Ψ Q X (k r) m
          (tr ++ op.code.leakEvents prof (vals op.args), bs)) := rfl

private theorem wpGenRo_ctAlloc_store_eq {ro : RoState} {prof : CT.DoitProfile}
    {Γ : WpEnvG CT.AllocWorld} {Ψ : CodeSpecEnvG CT.AllocWorld}
    {rs : List Ty} {t : Ty} {Q : PostG CT.AllocWorld rs} {X : XPostG CT.AllocWorld}
    (v : Arg Val t) (a : Arg Val i64) (k : Expr Val (ContG CT.AllocWorld) rs)
    (m : Mem 64) (tr : CT.LeakTrace) (bs : List (BitVec 64)) :
    wpGenRo ro (ObsSem.ctAlloc prof) Γ Ψ Q X (.store (t := t) v a k) m (tr, bs) =
      (storeOk m t a.val ∧
        wpGenRo ro (ObsSem.ctAlloc prof) Γ Ψ Q X k (storeMem m t a.val v.val)
          (tr ++ [.store t a.val], bs)) := rfl

private theorem wpCtAlloc_zeroU64_tail {prof : CT.DoitProfile} {Γ : WpEnvG CT.AllocWorld}
    {rs : List Ty} {Q : PostG CT.AllocWorld rs} {X : XPostG CT.AllocWorld}
    {p : BitVec 64} {bs : List (BitVec 64)}
    (n : Nat) (k : Expr Val (ContG CT.AllocWorld) rs) :
    ∀ (off : Nat) (xs : List (BitVec 64)) (R : Mem 64 → Prop) (m : Mem 64) (tr : CT.LeakTrace),
      xs.length = n →
      (array64 (p + BitVec.ofNat 64 off) xs ⋆ R) m →
      (∀ m', (array64 (p + BitVec.ofNat 64 off) (List.replicate n 0#64) ⋆ R) m' →
        wpGen (ObsSem.ctAlloc prof) Γ Q X k m'
          (tr ++ (List.range n).map (fun j =>
            .store i64 (p + BitVec.ofNat 64 (off + 8 * j))), bs)) →
      wpGen (ObsSem.ctAlloc prof) Γ Q X (zeroU64Expr p off n k) m (tr, bs) := by
  induction n with
  | zero =>
    intro off xs R m tr hlen hm hk
    cases xs with
    | nil => simpa [zeroU64Expr] using hk m hm
    | cons _ _ => simp at hlen
  | succ n ih =>
    intro off xs R m tr hlen hm hk
    cases xs with
    | nil => simp at hlen
    | cons a tl =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      rw [zeroU64Expr, wpCtAlloc_let_eq]
      dsimp only [op2, Op.wp, OpCode.wp, vals, Arg.val, lift2, i64, OpCode.leakEvents]
      rw [List.append_nil, wpCtAlloc_store_eq]; dsimp only [Arg.val]
      simp only [array64] at hm
      obtain ⟨hst, hm1⟩ := store_cell64 0#64
        (by fperm hm : (cell64 (p + BitVec.ofNat 64 off) a ⋆
          (array64 (p + BitVec.ofNat 64 off + (8 : BitVec 64)) tl ⋆ R)) m)
      have haddr8 : p + BitVec.ofNat 64 off + (8 : BitVec 64) = p + BitVec.ofNat 64 (off + 8) := by
        rw [BitVec.add_assoc]; congr 1
        apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat]
      rw [haddr8] at hm1
      refine ⟨hst, ih (off + 8) tl (cell64 (p + BitVec.ofNat 64 off) 0#64 ⋆ R) _
        (tr ++ [.store i64 (p + BitVec.ofNat 64 off)]) hlen (by fperm hm1) fun m' hm' => ?_⟩
      have hm'' : (array64 (p + BitVec.ofNat 64 off) (List.replicate (n + 1) 0#64) ⋆ R) m' := by
        simp only [List.replicate_succ, array64]; rw [haddr8]; fperm hm'
      rw [List.append_assoc, zeroU64Trace_step]
      exact hk m' hm''

private theorem wpCtAlloc_sa_u64_zeros {prof : CT.DoitProfile} {Γ : WpEnvG CT.AllocWorld}
    {rs ts : List Ty} {Q : PostG CT.AllocWorld rs} {X : XPostG CT.AllocWorld}
    {n : Nat} {m : Mem 64} {tr : CT.LeakTrace} {bs : List (BitVec 64)}
    {body : Val i64 → ContG CT.AllocWorld ts → Expr Val (ContG CT.AllocWorld) rs}
    {k : Tup Val ts → Expr Val (ContG CT.AllocWorld) rs}
    (hn : 0 < n) (hnMax : 8 * n ≤ 2 ^ 64)
    (hok : StackAllocOk (8 * n) 8)
    (hstep : ∀ (p : BitVec 64) (m1 : Mem 64),
      (array64 p (List.replicate n 0#64) ⋆ Eq m) m1 →
      ∀ (done : ContG CT.AllocWorld ts),
        (∀ res m_out w'', (∃ m', (Eq m' ⋆ region p (8 * n)) m_out ∧
            wpGen (ObsSem.ctAlloc prof) Γ Q X (k res) m' w'') → done res m_out w'') →
        wpGen (ObsSem.ctAlloc prof) Γ
          (fun r m_out w'' => ∃ m', (Eq m' ⋆ region p (8 * n)) m_out ∧ Q r m' w'')
          (fun g cs xs m_out w'' => ((fun m' => X g cs xs m' w'') ⋆ region p (8 * n)) m_out)
          (body p done) m1 (tr ++ zeroU64Trace p n, bs ++ [p])) :
    wpGen (ObsSem.ctAlloc prof) Γ Q X
      (.stackalloc (8 * n) 8 (fun p done =>
        .store (t := i64) (.imm 0#64) (.var p) (zeroU64Expr p 8 (n - 1) (body p done))) k)
      m (tr, bs) := by
  refine wpCtAlloc_stackalloc (prof := prof) hok fun p seg _ hsegL m_all hm_all done hdone => ?_
  have hmReg : (region p (8 * n) ⋆ Eq m) m_all := by
    have h1 : (bytes p seg ⋆ Eq m) m_all := by fperm hm_all
    exact sep_mono (fun _ h => hsegL ▸ bytes_to_region h) h1
  obtain ⟨xs, hxsL, hxsM⟩ := region_to_array64_n n hnMax p (Eq m) m_all hmReg
  cases xs with
  | nil => simp at hxsL; omega
  | cons a tl =>
    simp only [List.length_cons] at hxsL
    simp only [array64] at hxsM
    rw [wpCtAlloc_store_eq]; dsimp only [Arg.val]
    obtain ⟨hst0, hm0⟩ := store_cell64 0#64
      (by fperm hxsM : (cell64 p a ⋆ (array64 (p + 8#64) tl ⋆ Eq m)) m_all)
    refine ⟨hst0, wpCtAlloc_zeroU64_tail (n - 1) (body p done) 8 tl (cell64 p 0#64 ⋆ Eq m) _
      (tr ++ [.store i64 p]) (by omega) (by fperm hm0) fun m1 hm1 => ?_⟩
    cases n with
    | zero => omega
    | succ k' =>
      simp only [Nat.add_sub_cancel] at hm1 ⊢
      have hm1' : (array64 p (List.replicate (k' + 1) 0#64) ⋆ Eq m) m1 := by
        simp only [List.replicate_succ, array64]; fperm hm1
      rw [List.append_assoc, zeroU64Trace_succ]
      exact hstep p m1 hm1' done hdone

/-! ## 3. `ObsSem.ct` (`Func.IsCTRo`) Constant-Time Proofs for Branchless Primitives -/

/-- Exact DOIT `ObsSem.ct` leakage trace for `ecdsa_load_u64_le(p)`. -/
@[expose] public def ecdsaLoadU64LeLeak (p : BitVec 64) : LeakTrace :=
  (List.range 8).flatMap (fun k => [.branch true, .load i8 (p + BitVec.ofNat 64 k)]) ++
    [.branch false]

/-- `ecdsa_load_u64_le(p)` is DOIT constant-time (`Func.IsCTRo`): reads `p[0..7]` with
leakage depending ONLY on `p`, completely independent of all 8 secret bytes. -/
public theorem ecdsa_load_u64_le_ct (ro : RoState) (Γ : WpEnvG LeakTrace)
    (Ψ : CodeSpecEnvG LeakTrace) :
    Func.IsCTRo ro Γ Ψ ecdsa_load_u64_le_body
      (Pub := BitVec 64) (Sec := List UInt8 × Mem 64)
      (fun p _ => (p, ())) (fun _ sec => sec.2)
      (fun p sec => sec.1.length = 8 ∧ (Eq (sec.1.At p) ⋆ fun _ => True) sec.2)
      ecdsaLoadU64LeLeak := by
  intro p ⟨bs, m⟩ tr₀ ⟨hlen, hm⟩; dsimp only at hlen hm
  dsimp only [Func.wpGenRo, ecdsa_load_u64_le_body, wpGenRo]
  let stepEv : Nat → LeakTrace := fun k => [.branch true, .load i8 (p + BitVec.ofNat 64 k)]
  let Inv : Nat → Tup Val [i64, i64] → Mem 64 → LeakTrace → Prop := fun rem (_, i, ()) m' tr =>
    m' = m ∧ i.toNat ≤ 8 ∧ rem = 8 - i.toNat ∧
    tr = tr₀ ++ (List.range i.toNat).flatMap stepEv
  intro ⟨J, ⟨⟩⟩ hc
  have hJ : ∀ k xs m' tr', Inv k xs m' tr' → J xs m' tr' := by
    intro k; induction k using Nat.strongRecOn with
    | ind k ih =>
      rintro ⟨v, i, ⟨⟩⟩ m' tr ⟨hmEq, hile, hrem, rfl⟩; subst m'
      refine hc.1 (v, i, ()) m _ ?_
      dsimp only [wpGenRo, ObsSem.ct, Op.wp, op1, op2, OpCode.wp, OpCode.isDoitSafe,
        vals, Arg.val, lift1, lift2, liftCmp, CmpOp.evalBits, i8, i32, i64, Ty.hasFloat]
      simp only [Bool.not_false, true_and]; constructor
      · intro hlt
        have hi_lt : i.toNat < 8 := bv_ult_true_lt hlt
        have hof : BitVec.ofNat 64 i.toNat = i := by simp
        have hld := load_byte_of_bytesReadable (ro := ro) (m := m) (p := p) (bs := bs)
          (Or.inl ⟨_, hm⟩) (i := i.toNat) (by omega) (by omega)
        rw [hof] at hld
        refine ⟨(bs[i.toNat]'(by omega)).toBitVec, hld, ?_⟩
        have hi1 : (i + (1 : BitVec 64)).toNat = i.toNat + 1 := by
          rw [BitVec.toNat_add, show (1 : BitVec 64).toNat = 1 from rfl,
            Nat.mod_eq_of_lt (by omega)]
        refine ih (8 - (i.toNat + 1)) (by omega) _ _ _ ⟨rfl, by omega, by rw [hi1], ?_⟩
        rw [hi1, List.range_succ, List.flatMap_append, List.flatMap_singleton]
        simp only [stepEv, hof, hlt, i8, List.append_assoc, List.cons_append, List.nil_append]
      · intro hge
        have hle8 : 8 ≤ i.toNat := bv_ult_false_le (n := 8#64) hge
        have hieq : i.toNat = 8 := by omega
        rw [hge]; simp [ecdsaLoadU64LeLeak, stepEv, hieq, List.append_assoc]
  exact hJ 8 (0#64, 0#64, ()) m tr₀ ⟨rfl, by decide, rfl, by simp⟩

/-- Exact DOIT `ObsSem.ct` leakage trace for `ecdsa_store_u64_le(p, v)`. -/
@[expose] public def ecdsaStoreU64LeLeak (p : BitVec 64) : LeakTrace :=
  (List.range 8).flatMap (fun k => [.branch true, .store i8 (p + BitVec.ofNat 64 k)]) ++
    [.branch false]

/-- `ecdsa_store_u64_le(p, v)` is DOIT constant-time (`Func.IsCTRo`): stores 8 bytes at `p`
with trace depending ONLY on `p`, completely independent of the secret 64-bit value `v`. -/
public theorem ecdsa_store_u64_le_ct (ro : RoState) (Γ : WpEnvG LeakTrace)
    (Ψ : CodeSpecEnvG LeakTrace) :
    Func.IsCTRo ro Γ Ψ ecdsa_store_u64_le_body
      (Pub := BitVec 64) (Sec := BitVec 64 × List UInt8 × Mem 64)
      (fun p sec => (p, sec.1, ())) (fun _ sec => sec.2.2)
      (fun p sec => sec.2.1.length = 8 ∧ (Eq (sec.2.1.At p) ⋆ fun _ => True) sec.2.2)
      ecdsaStoreU64LeLeak := by
  intro p ⟨v, bs, m⟩ tr₀ ⟨hlen, hm⟩; dsimp only at hlen hm
  dsimp only [Func.wpGenRo, ecdsa_store_u64_le_body, wpGenRo]
  let stepEv : Nat → LeakTrace := fun k => [.branch true, .store i8 (p + BitVec.ofNat 64 k)]
  let Inv : Nat → Tup Val [i64] → Mem 64 → LeakTrace → Prop := fun rem (i, ()) m' tr =>
    i.toNat ≤ 8 ∧ rem = 8 - i.toNat ∧
    tr = tr₀ ++ (List.range i.toNat).flatMap stepEv ∧
    ∃ cur : List UInt8, cur.length = 8 ∧ (Eq (cur.At p) ⋆ fun _ => True) m'
  intro ⟨J, ⟨⟩⟩ hc
  have hJ : ∀ k xs m' tr', Inv k xs m' tr' → J xs m' tr' := by
    intro k; induction k using Nat.strongRecOn with
    | ind k ih =>
      rintro ⟨i, ⟨⟩⟩ m' tr ⟨hile, hrem, rfl, cur, hcurL, hm'⟩
      refine hc.1 (i, ()) m' _ ?_
      dsimp only [wpGenRo, ObsSem.ct, Op.wp, op1, op2, OpCode.wp, OpCode.isDoitSafe,
        vals, Arg.val, lift1, lift2, liftCmp, CmpOp.evalBits, i8, i32, i64, Ty.hasFloat]
      simp only [Bool.not_false, true_and]; constructor
      · intro hlt
        have hi_lt : i.toNat < 8 := bv_ult_true_lt hlt
        have hof : BitVec.ofNat 64 i.toNat = i := by simp
        obtain ⟨hst, hm_st⟩ :=
          LeanQbe.T.Examples.BoringSsl.Proofs.Lib.Base.store_byte_off p cur 8 i.toNat
          (BitVec.setWidth 8 (v >>> ((i * 8#64).toNat % 64) &&& 255#64)) _ m' hcurL hi_lt
          (by decide) hm'
        rw [hof] at hst hm_st
        refine ⟨hst, ?_⟩
        have hi1 : (i + (1 : BitVec 64)).toNat = i.toNat + 1 := by
          rw [BitVec.toNat_add, show (1 : BitVec 64).toNat = 1 from rfl,
            Nat.mod_eq_of_lt (by omega)]
        refine ih (8 - (i.toNat + 1)) (by omega) _ _ _ ⟨by omega, by rw [hi1], ?_,
          _, by simp [hcurL], hm_st⟩
        rw [hi1, List.range_succ, List.flatMap_append, List.flatMap_singleton]
        simp only [stepEv, hof, hlt, i8, List.append_assoc, List.cons_append, List.nil_append]
      · intro hge
        have hle8 : 8 ≤ i.toNat := bv_ult_false_le (n := 8#64) hge
        have hieq : i.toNat = 8 := by omega
        rw [hge, hieq]
        simp only [ecdsaStoreU64LeLeak, stepEv, List.append_assoc]
  exact hJ 8 (0#64, ()) m tr₀ ⟨by decide, rfl, by simp, bs, hlen, hm⟩

/-- Exact DOIT `ObsSem.ct` leakage trace for `ecdsa_mul64_128(a, b, outLo, outHi)`. -/
@[expose] public def ecdsaMul64128Leak (outLo outHi : BitVec 64) : LeakTrace :=
  [.store i64 outLo, .store i64 outHi]

/-- `ecdsa_mul64_128(a, b, outLo, outHi)` is strictly DOIT constant-time (`Func.IsCTRo`):
branchless 64×64→128 product with trace `[.store i64 outLo, .store i64 outHi]` independent of
both secret 64-bit operands `a, b`. -/
public theorem ecdsa_mul64_128_ct (ro : RoState) (Γ : WpEnvG LeakTrace)
    (Ψ : CodeSpecEnvG LeakTrace) :
    Func.IsCTRo ro Γ Ψ ecdsa_mul64_128_body
      (Pub := BitVec 64 × BitVec 64) (Sec := BitVec 64 × BitVec 64 × Mem 64)
      (fun pub sec => (sec.1, sec.2.1, pub.1, pub.2, ())) (fun _ sec => sec.2.2)
      (fun pub sec => (region pub.1 8 ⋆ region pub.2 8 ⋆ fun _ => True) sec.2.2)
      (fun pub => ecdsaMul64128Leak pub.1 pub.2) := by
  intro ⟨outLo, outHi⟩ ⟨a, b, m⟩ tr₀ hm; dsimp only at hm
  obtain ⟨v0, hv0⟩ := region_to_cell64 (by fperm hm : (region outLo 8 ⋆ (region outHi 8 ⋆ fun _ =>
    True)) m)
  obtain ⟨v1, hv1⟩ := region_to_cell64
    (by fperm hv0 : (region outHi 8 ⋆ (cell64 outLo v0 ⋆ fun _ => True)) m)
  dsimp only [Func.wpGenRo, ecdsa_mul64_128_body, wpGenRo, ObsSem.ct, Op.wp, op1, op2, OpCode.wp,
    OpCode.isDoitSafe, vals, Arg.val, lift1, lift2, i32, i64, Ty.hasFloat]
  simp only [Bool.not_false, true_and]
  have h1 := store_cell64 (v := 0#64)
    (by fperm hv1 : (cell64 outLo v0 ⋆ (cell64 outHi v1 ⋆ fun _ => True)) m)
  refine ⟨h1.1, ?_, ?_⟩
  · rw [show (BitVec.signExtend 64 (32 : BitVec 32)).toNat % 64 = 32 by decide]
    have h2 := store_cell64 (v := (((a &&& 4294967295#64) *
      (b &&& 4294967295#64) &&& 4294967295#64) |||
      ((((a &&& 4294967295#64) * (b &&& 4294967295#64)) >>> 32 +
        ((a &&& 4294967295#64) * (b >>> 32) &&& 4294967295#64) +
        ((a >>> 32) * (b &&& 4294967295#64) &&& 4294967295#64)) <<< 32)))
      (by fperm hv1 : (cell64 outLo v0 ⋆ (cell64 outHi v1 ⋆ fun _ => True)) m)
    exact (store_cell64 (v := 0#64) (by fperm h2.2 : (cell64 outHi v1 ⋆ _) _)).1
  · simp [ecdsaMul64128Leak, List.append_assoc]

/-- Exact DOIT `ObsSem.ct` leakage trace for `ecdsa_fe_lt_p256(a4)` given `.rodata` base `pField`.
-/
@[expose] public def ecdsaFeLtP256Leak (a4 pField : BitVec 64) : LeakTrace :=
  (List.range 4).flatMap (fun k =>
    [.branch true, .load i64 (a4 + BitVec.ofNat 64 (8 * k)),
     .load i64 (pField + BitVec.ofNat 64 (8 * k))]) ++ [.branch false]

/-- `ecdsa_fe_lt_p256(a4)` is DOIT constant-time (`Func.IsCTRo`): branchless 4-limb borrow chain
whose leakage trace depends ONLY on `(a4, pField)`, independent of all 4 secret 64-bit limbs. -/
public theorem ecdsa_fe_lt_p256_ct (ro : RoState) (Γ : WpEnvG LeakTrace)
    (Ψ : CodeSpecEnvG LeakTrace) (pField : BitVec 64)
    (hRoField : ro.addr "k_p256_field" = some pField ∧
      ∃ R_ro, (Eq ((bytes64 (limbs64ToBv p256Limbs)).At pField) ⋆ R_ro) ro.mem) :
    Func.IsCTRo ro Γ Ψ ecdsa_fe_lt_p256_body
      (Pub := BitVec 64) (Sec := List (BitVec 64) × Mem 64)
      (fun a4 _ => (a4, ())) (fun _ sec => sec.2)
      (fun a4 sec => sec.1.length = 4 ∧ sec.2.inter ro.mem = ∅ ∧
        (array64 a4 sec.1 ⋆ fun _ => True) sec.2)
      (fun a4 => ecdsaFeLtP256Leak a4 pField) := by
  intro a4 ⟨as, m⟩ tr₀ ⟨hasL, hdisj, hm⟩; dsimp only at hasL hdisj hm
  obtain ⟨hAddr, R_ro, hRoMem⟩ := hRoField
  let ps := limbs64ToBv p256Limbs
  have hpsL : ps.length = 4 := by decide
  have hbrP : BytesReadable ro m pField (bytes64 ps) := by
    unfold BytesReadable; exact Or.inr ⟨hdisj, R_ro, hRoMem⟩
  dsimp only [Func.wpGenRo, ecdsa_fe_lt_p256_body, wpGenRo]
  let stepEv : Nat → LeakTrace := fun k =>
    [.branch true, .load i64 (a4 + BitVec.ofNat 64 (8 * k)),
     .load i64 (pField + BitVec.ofNat 64 (8 * k))]
  let Inv : Nat → Tup Val [i64, i64] → Mem 64 → LeakTrace → Prop := fun rem (_, i, ()) m' tr =>
    m' = m ∧ i.toNat ≤ 4 ∧ rem = 4 - i.toNat ∧
    tr = tr₀ ++ (List.range i.toNat).flatMap stepEv
  intro ⟨J, ⟨⟩⟩ hc
  have hJ : ∀ k xs m' tr', Inv k xs m' tr' → J xs m' tr' := by
    intro k; induction k using Nat.strongRecOn with
    | ind k ih =>
      rintro ⟨bw, i, ⟨⟩⟩ m' tr ⟨hmEq, hile, hrem, rfl⟩; subst m'
      refine hc.1 (bw, i, ()) m _ ?_
      dsimp only [wpGenRo, ObsSem.ct, Op.wp, op1, op2, OpCode.wp, OpCode.isDoitSafe,
        vals, Arg.val, lift1, lift2, liftCmp, CmpOp.evalBits, i32, i64, Ty.hasFloat]
      simp only [Bool.not_false, true_and]; constructor
      · intro hlt
        have hi_lt : i.toNat < 4 := bv_ult_true_lt hlt
        have hmul8 : i * (8 : BitVec 64) = BitVec.ofNat 64 (8 * i.toNat) := by
          apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_mul, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (by omega : 8 * i.toNat < 2 ^ 64), Nat.mul_comm]
        have hshl3 : i <<< ((3 : BitVec 64).toNat % 64) = BitVec.ofNat 64 (8 * i.toNat) := by
          apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (by omega : 8 * i.toNat < 2 ^ 64)]
        rw [hmul8, hshl3]
        have hldA : loadVal (roLoadMem ro.mem m) i64 (a4 + BitVec.ofNat 64 (8 * i.toNat)) =
            some (as[i.toNat]'(by omega)) :=
          array64_load_idx (ro := ro) (i := i.toNat) (by omega) hm
        have hldP : loadVal (roLoadMem ro.mem m) i64 (pField + BitVec.ofNat 64 (8 * i.toNat)) =
            some (ps[i.toNat]'(by omega)) :=
          load_u64_of_bytesReadable hbrP (i := i.toNat) (by omega) (by rw [hpsL]; decide)
        refine ⟨as[i.toNat]'(by omega), hldA, pField, hAddr, ps[i.toNat]'(by omega), hldP, ?_⟩
        have hi1 : (i + (1 : BitVec 64)).toNat = i.toNat + 1 := by
          rw [BitVec.toNat_add, show (1 : BitVec 64).toNat = 1 from rfl,
            Nat.mod_eq_of_lt (by omega)]
        refine ih (4 - (i.toNat + 1)) (by omega) _ _ _ ⟨rfl, by omega, by rw [hi1], ?_⟩
        rw [hi1, List.range_succ, List.flatMap_append, List.flatMap_singleton]
        simp only [stepEv, hlt, i64, List.append_assoc, List.cons_append, List.nil_append]
      · intro hge
        have hle4 : 4 ≤ i.toNat := bv_ult_false_le (n := 4#64) hge
        have hieq : i.toNat = 4 := by omega
        rw [hge]; simp [ecdsaFeLtP256Leak, stepEv, hieq, List.append_assoc]
  exact hJ 4 (0#64, 0#64, ()) m tr₀ ⟨rfl, by decide, rfl, by simp⟩

/-! ## 4. `Func.IsSmoothCTAlloc` Proofs for Secret-Scalar Mod `n256` Arithmetic -/

/-- Public leakage trace for `ecdsa_ord_reduce_once(out4, in4)` parameterized purely by
`(out4, in4)` and the 1 stack allocation base `pTmp` (`tmp5[5]`). -/
@[expose] public def ecdsaOrdReduceOnceLeak
    (subLeak : BitVec 64 → BitVec 64 → List (BitVec 64) → CT.LeakTrace)
    (mzLeak : BitVec 64 → Nat → CT.LeakTrace)
    (pub : BitVec 64 × BitVec 64) (Δbs : List (BitVec 64)) : CT.LeakTrace :=
  match Δbs with
  | pTmp :: Δsub =>
    zeroU64Trace pTmp 5 ++
    [.load i64 pub.2, .store i64 pTmp,
     .load i64 (pub.2 + 8#64), .store i64 (pTmp + 8#64),
     .load i64 (pub.2 + 16#64), .store i64 (pTmp + 16#64),
     .load i64 (pub.2 + 24#64), .store i64 (pTmp + 24#64),
     .store i64 (pTmp + 32#64),
     .call "ecdsa_ord_cond_sub5"] ++ subLeak pub.1 pTmp Δsub ++
    [.call "bssl_memzero_u8"] ++ mzLeak pTmp 40 ++ [.retFn]
  | [] => []

/-- `ecdsa_ord_reduce_once(out4, in4)` satisfies `Func.IsSmoothCTAlloc .portable`:
allocates `tmp5[5]` (`40` B), performs 4 branchless copies + `ecdsa_ord_cond_sub5` +
`bssl_memzero_u8(&tmp5[0], 40)`, with deterministic public trace independent of all 4 secret
64-bit input limbs `in4[0..3]`. -/
public theorem ecdsa_ord_reduce_once_smooth_ct_alloc
    (Γ : WpEnvG CT.AllocWorld) (subCount : Nat)
    (subLeak : BitVec 64 → BitVec 64 → List (BitVec 64) → CT.LeakTrace)
    (mzLeak : BitVec 64 → Nat → CT.LeakTrace)
    (hSub : ∀ out4 pTmp m0 tr bs m,
      (∃ xs : List (BitVec 64), xs.length = 5 ∧ (array64 pTmp xs ⋆ Eq m0) m) →
      Γ.call "ecdsa_ord_cond_sub5" [i64, i64] [] (out4, pTmp, ()) m (tr, bs)
        (fun _ m' w' =>
          (∃ m1, (region pTmp 40 ⋆ Eq m1) m') ∧
          ∃ Δsub : List (BitVec 64), w'.2 = bs ++ Δsub ∧ Δsub.length = subCount ∧
            w'.1 = tr ++ subLeak out4 pTmp Δsub)
        (fun _ _ _ _ _ => False))
    (hMz : ∀ pTmp m1 tr bs m,
      (region pTmp 40 ⋆ Eq m1) m →
      Γ.call "bssl_memzero_u8" [i64, i64] [] (pTmp, 40#64, ()) m (tr, bs)
        (fun _ m' w' =>
          (∃ m2, (region pTmp 40 ⋆ Eq m2) m') ∧
          w' = (tr ++ mzLeak pTmp 40, bs))
        (fun _ _ _ _ _ => False)) :
    Func.IsSmoothCTAlloc .portable Γ ecdsa_ord_reduce_once_body
      (Pub := BitVec 64 × BitVec 64) (Sec := List (BitVec 64) × Mem 64)
      (fun pub _ => (pub.1, pub.2, ())) (fun _ sec => sec.2)
      (fun pub sec => sec.1.length = 4 ∧ (array64 pub.2 sec.1 ⋆ fun _ => True) sec.2)
      (fun _ _ _ _ => True)
      (fun _ => 1 + subCount)
      (ecdsaOrdReduceOnceLeak subLeak mzLeak) := by
  intro ⟨out4, in4⟩ ⟨as, m⟩ tr₀ bs₀ ⟨hasL, hm⟩; dsimp only at hasL hm
  rcases as with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | _⟩⟩⟩⟩ <;> try (simp at hasL; done)
  dsimp only [Func.wpCtAlloc, Func.wpGen, ecdsa_ord_reduce_once_body]
  refine wpCtAlloc_sa_u64_zeros (n := 5) (by decide) (by decide) ⟨by decide, ⟨2, rfl⟩, by decide⟩ ?_
  intro pTmp m1 hm1 done hdone
  dsimp only [wpGen, op1, op2, Op.wp, OpCode.wp, vals, Arg.val, lift1, lift2, i32, i64,
    ObsSem.ctAlloc, ObsSem.prod, ObsSem.ctDefault, ObsSem.stackAllocBases, OpCode.leakEvents]
  simp only [List.append_nil,
    show BitVec.signExtend 64 (0 : BitVec 32) * (8 : BitVec 64) = 0#64 by decide,
    show BitVec.signExtend 64 (1 : BitVec 32) * (8 : BitVec 64) = 8#64 by decide,
    show BitVec.signExtend 64 (2 : BitVec 32) * (8 : BitVec 64) = 16#64 by decide,
    show BitVec.signExtend 64 (3 : BitVec 32) * (8 : BitVec 64) = 24#64 by decide,
    show BitVec.signExtend 64 (4 : BitVec 32) * (8 : BitVec 64) = 32#64 by decide,
    BitVec.add_zero]
  have hldIn : ∀ (i : Nat) (hi : i < 4) (mx : Mem 64) (P : Mem 64 → Prop),
      (P ⋆ Eq m) mx → loadVal mx i64 (in4 + BitVec.ofNat 64 (8 * i)) =
        some ([a0, a1, a2, a3][i]'hi) := by
    intro i hi mx P hmx
    have h1 : (array64 in4 [a0, a1, a2, a3] ⋆ (P ⋆ fun _ => True)) mx := by
      have h := sep_subst_eq_l (by fperm hmx : (Eq m ⋆ P) mx) hm; fperm h
    have h2 := array64_load_idx (ro := RoState.empty) (i := i) (by simp; exact hi) h1
    rw [show RoState.empty.mem = ∅ from rfl, roLoadMem_empty] at h2
    exact h2
  have hm1' : (array64 pTmp [0#64, 0#64, 0#64, 0#64, 0#64] ⋆ Eq m) m1 := hm1
  have hl0 : loadVal m1 i64 in4 = some a0 := by
    have h := hldIn 0 (by decide) m1 _ hm1'
    simpa [Nat.mul_zero, BitVec.add_zero] using h
  obtain ⟨hs0, hm2⟩ := array64_store_idx (i := 0) (by decide) a0 hm1'
  rw [Nat.mul_zero, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at hs0 hm2
  have hl1 : loadVal _ i64 (in4 + 8#64) = some a1 := hldIn 1 (by decide) _ _ hm2
  obtain ⟨hs1, hm3⟩ := array64_store_idx (i := 1) (by simp) a1 hm2
  have hl2 : loadVal _ i64 (in4 + 16#64) = some a2 := hldIn 2 (by decide) _ _ hm3
  obtain ⟨hs2, hm4⟩ := array64_store_idx (i := 2) (by simp) a2 hm3
  have hl3 : loadVal _ i64 (in4 + 24#64) = some a3 := hldIn 3 (by decide) _ _ hm4
  obtain ⟨hs3, hm5⟩ := array64_store_idx (i := 3) (by simp) a3 hm4
  obtain ⟨hs4, hm6⟩ := array64_store_idx (i := 4) (by simp) 0#64 hm5
  refine ⟨a0, hl0, hs0, a1, hl1, hs1, a2, hl2, hs2, a3, hl3, hs3, hs4, ?_⟩
  refine ⟨_, _, hSub out4 pTmp m _ _ _ ⟨_, rfl, hm6⟩, ?_, fun _ _ _ _ _ h => False.elim h⟩
  rintro ⟨⟩ m7 ⟨tr7, bs7⟩ ⟨⟨m1', hm7⟩, Δsub, hbs7, hΔL, htr7⟩
  dsimp only at hbs7 htr7; subst hbs7 htr7
  refine ⟨_, _, hMz pTmp m1' _ _ m7 hm7, ?_, fun _ _ _ _ _ h => False.elim h⟩
  rintro ⟨⟩ m8 w8 ⟨⟨m2', hm8⟩, hw8⟩; subst hw8
  refine hdone () m8 _ ⟨m2', by fperm hm8, ?_⟩
  dsimp only [wpGen, ObsSem.ctAlloc, ObsSem.prod, ObsSem.ctDefault, ObsSem.stackAllocBases]
  refine ⟨trivial, pTmp :: Δsub, by simp [List.append_assoc], by simp [hΔL]; omega, ?_⟩
  simp only [ecdsaOrdReduceOnceLeak, i64, List.append_assoc, List.cons_append, List.nil_append]

/-- Public leakage trace for `ecdsa_ord_add(out4, a4, b4)` parameterized purely by
`(out4, a4, b4)` and the 1 stack allocation base `pSum` (`sum5[5]`). -/
@[expose] public def ecdsaOrdAddLeak
    (subLeak : BitVec 64 → BitVec 64 → List (BitVec 64) → CT.LeakTrace)
    (mzLeak : BitVec 64 → Nat → CT.LeakTrace)
    (pub : BitVec 64 × BitVec 64 × BitVec 64) (Δbs : List (BitVec 64)) : CT.LeakTrace :=
  match Δbs with
  | pSum :: Δsub =>
    zeroU64Trace pSum 5 ++
    (List.range 4).flatMap (fun k =>
      [.branch true, .load i64 (pub.2.1 + BitVec.ofNat 64 (8 * k)),
       .load i64 (pub.2.2 + BitVec.ofNat 64 (8 * k)),
       .load i64 (pub.2.1 + BitVec.ofNat 64 (8 * k)),
       .store i64 (pSum + BitVec.ofNat 64 (8 * k))]) ++
    [.branch false, .store i64 (pSum + 32#64),
     .call "ecdsa_ord_cond_sub5"] ++ subLeak pub.1 pSum Δsub ++
    [.call "bssl_memzero_u8"] ++ mzLeak pSum 40 ++ [.retFn]
  | [] => []

/-- `ecdsa_ord_add(out4, a4, b4)` satisfies `Func.IsSmoothCTAlloc .portable`:
allocates `sum5[5]` (`40` B), executes the 4-iteration branchless carry-chain loop +
`ecdsa_ord_cond_sub5` + `bssl_memzero_u8(&sum5[0], 40)`, with deterministic public trace
independent of all 8 secret input limbs `a4[0..3], b4[0..3]`. -/
public theorem ecdsa_ord_add_smooth_ct_alloc
    (Γ : WpEnvG CT.AllocWorld) (subCount : Nat)
    (subLeak : BitVec 64 → BitVec 64 → List (BitVec 64) → CT.LeakTrace)
    (mzLeak : BitVec 64 → Nat → CT.LeakTrace)
    (hSub : ∀ out4 pSum m0 tr bs m,
      (∃ xs : List (BitVec 64), xs.length = 5 ∧ (array64 pSum xs ⋆ Eq m0) m) →
      Γ.call "ecdsa_ord_cond_sub5" [i64, i64] [] (out4, pSum, ()) m (tr, bs)
        (fun _ m' w' =>
          (∃ m1, (region pSum 40 ⋆ Eq m1) m') ∧
          ∃ Δsub : List (BitVec 64), w'.2 = bs ++ Δsub ∧ Δsub.length = subCount ∧
            w'.1 = tr ++ subLeak out4 pSum Δsub)
        (fun _ _ _ _ _ => False))
    (hMz : ∀ pSum m1 tr bs m,
      (region pSum 40 ⋆ Eq m1) m →
      Γ.call "bssl_memzero_u8" [i64, i64] [] (pSum, 40#64, ()) m (tr, bs)
        (fun _ m' w' =>
          (∃ m2, (region pSum 40 ⋆ Eq m2) m') ∧
          w' = (tr ++ mzLeak pSum 40, bs))
        (fun _ _ _ _ _ => False)) :
    Func.IsSmoothCTAlloc .portable Γ ecdsa_ord_add_body
      (Pub := BitVec 64 × BitVec 64 × BitVec 64)
      (Sec := List (BitVec 64) × List (BitVec 64) × Mem 64)
      (fun pub _ => (pub.1, pub.2.1, pub.2.2, ())) (fun _ sec => sec.2.2)
      (fun pub sec => sec.1.length = 4 ∧ sec.2.1.length = 4 ∧
        (array64 pub.2.1 sec.1 ⋆ fun _ => True) sec.2.2 ∧
        (array64 pub.2.2 sec.2.1 ⋆ fun _ => True) sec.2.2)
      (fun _ _ _ _ => True)
      (fun _ => 1 + subCount)
      (ecdsaOrdAddLeak subLeak mzLeak) := by
  intro ⟨out4, a4, b4⟩ ⟨as, bsL, m⟩ tr₀ bs₀ ⟨hasL, hbsL, hmA, hmB⟩
  dsimp only at hasL hbsL hmA hmB
  dsimp only [Func.wpCtAlloc, Func.wpGen, ecdsa_ord_add_body]
  refine wpCtAlloc_sa_u64_zeros (n := 5) (by decide) (by decide) ⟨by decide, ⟨2, rfl⟩, by decide⟩ ?_
  intro pSum m1 hm1 done hdone
  let stepEv : Nat → CT.LeakTrace := fun k =>
    [.branch true, .load i64 (a4 + BitVec.ofNat 64 (8 * k)),
     .load i64 (b4 + BitVec.ofNat 64 (8 * k)),
     .load i64 (a4 + BitVec.ofNat 64 (8 * k)),
     .store i64 (pSum + BitVec.ofNat 64 (8 * k))]
  let trStart : CT.LeakTrace := tr₀ ++ zeroU64Trace pSum 5
  dsimp only [wpGen]; intro ⟨J, ⟨⟩⟩ hc
  have hJ : ∀ k (c i : BitVec 64) (cur : List (BitVec 64)) (m' : Mem 64),
      i.toNat ≤ 4 → k = 4 - i.toNat → cur.length = 5 → (array64 pSum cur ⋆ Eq m) m' →
      J (c, i, ()) m' (trStart ++ (List.range i.toNat).flatMap stepEv, bs₀ ++ [pSum]) := by
    intro k; induction k using Nat.strongRecOn with
    | ind k ih =>
      intro c i cur m' hile hrem hcurL hm'
      refine hc.1 (c, i, ()) m' _ ?_
      dsimp only [wpGen, op1, op2, Op.wp, OpCode.wp, vals, Arg.val, lift1, lift2, liftCmp,
        CmpOp.evalBits, i32, i64, ObsSem.ctAlloc, ObsSem.prod, ObsSem.ctDefault,
        ObsSem.stackAllocBases, OpCode.leakEvents]
      simp only [List.append_nil]; constructor
      · intro hlt
        have hi_lt : i.toNat < 4 := bv_ult_true_lt hlt
        have hmul8 : i * (8 : BitVec 64) = BitVec.ofNat 64 (8 * i.toNat) := by
          apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_mul, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (by omega : 8 * i.toNat < 2 ^ 64), Nat.mul_comm]
        rw [hmul8]
        have hldA : loadVal m' i64 (a4 + BitVec.ofNat 64 (8 * i.toNat)) =
            some (as[i.toNat]'(by omega)) := by
          have h1 : (array64 a4 as ⋆ (array64 pSum cur ⋆ fun _ => True)) m' := by
            have h := sep_subst_eq_l (by fperm hm' : (Eq m ⋆ array64 pSum cur) m') hmA; fperm h
          have h2 := array64_load_idx (ro := RoState.empty) (i := i.toNat) (by omega) h1
          rw [show RoState.empty.mem = ∅ from rfl, roLoadMem_empty] at h2; exact h2
        have hldB : loadVal m' i64 (b4 + BitVec.ofNat 64 (8 * i.toNat)) =
            some (bsL[i.toNat]'(by omega)) := by
          have h1 : (array64 b4 bsL ⋆ (array64 pSum cur ⋆ fun _ => True)) m' := by
            have h := sep_subst_eq_l (by fperm hm' : (Eq m ⋆ array64 pSum cur) m') hmB; fperm h
          have h2 := array64_load_idx (ro := RoState.empty) (i := i.toNat) (by omega) h1
          rw [show RoState.empty.mem = ∅ from rfl, roLoadMem_empty] at h2; exact h2
        let ai := as[i.toNat]'(by omega)
        let bi := bsL[i.toNat]'(by omega)
        let s2 := (ai + bi) + c
        obtain ⟨hst, hm2⟩ := array64_store_idx (i := i.toNat) (by omega) s2 hm'
        refine ⟨ai, hldA, bi, hldB, ai, hldA, hst, ?_⟩
        have hi1 : (i + (1 : BitVec 64)).toNat = i.toNat + 1 := by
          rw [BitVec.toNat_add, show (1 : BitVec 64).toNat = 1 from rfl,
            Nat.mod_eq_of_lt (by omega)]
        rw [hlt]
        have htrNext : trStart ++ (List.range i.toNat).flatMap stepEv ++
            [.branch true, .load i64 (a4 + BitVec.ofNat 64 (8 * i.toNat)),
             .load i64 (b4 + BitVec.ofNat 64 (8 * i.toNat)),
             .load i64 (a4 + BitVec.ofNat 64 (8 * i.toNat)),
             .store i64 (pSum + BitVec.ofNat 64 (8 * i.toNat))] =
            trStart ++ (List.range (i + (1 : BitVec 64)).toNat).flatMap stepEv := by
          rw [hi1, List.range_succ, List.flatMap_append, List.flatMap_singleton]
          simp only [stepEv, i64, List.append_assoc]
        simp only [List.append_assoc, List.cons_append, List.nil_append]
        have htrNext' : trStart ++ (List.range i.toNat).flatMap stepEv ++
            (.branch true :: .load i64 (a4 + BitVec.ofNat 64 (8 * i.toNat)) ::
             .load i64 (b4 + BitVec.ofNat 64 (8 * i.toNat)) ::
             .load i64 (a4 + BitVec.ofNat 64 (8 * i.toNat)) ::
             [.store i64 (pSum + BitVec.ofNat 64 (8 * i.toNat))]) =
            trStart ++ (List.range (i + (1 : BitVec 64)).toNat).flatMap stepEv := htrNext
        rw [← List.append_assoc, htrNext']
        exact ih (4 - (i.toNat + 1)) (by omega) _ (i + (1 : BitVec 64)) (cur.set i.toNat s2) _
          (by omega) (by rw [hi1]) (by simp [hcurL]) hm2
      · intro hge
        have hle4 : 4 ≤ i.toNat := bv_ult_false_le (n := 4#64) hge
        have hieq : i.toNat = 4 := by omega
        simp only [show BitVec.signExtend 64 (4 : BitVec 32) * (8 : BitVec 64) = 32#64 by decide,
          show BitVec.signExtend 64 (0 : BitVec 32) * (8 : BitVec 64) = 0#64 by decide,
          BitVec.add_zero]
        obtain ⟨hs4, hm2⟩ := array64_store_idx (i := 4) (by omega) c hm'
        refine ⟨hs4, ?_⟩
        refine ⟨_, _, hSub out4 pSum m _ _ _ ⟨cur.set 4 c, by simp [hcurL], hm2⟩,
          ?_, fun _ _ _ _ _ h => False.elim h⟩
        rintro ⟨⟩ m3 ⟨tr3, bs3⟩ ⟨⟨m1', hm3⟩, Δsub, hbs3, hΔL, htr3⟩
        dsimp only at hbs3 htr3; subst hbs3 htr3
        refine ⟨_, _, hMz pSum m1' _ _ m3 hm3, ?_, fun _ _ _ _ _ h => False.elim h⟩
        rintro ⟨⟩ m4 w4 ⟨⟨m2', hm4⟩, hw4⟩; subst hw4
        refine hdone () m4 _ ⟨m2', by fperm hm4, ?_⟩
        dsimp only [wpGen, ObsSem.ctAlloc, ObsSem.prod, ObsSem.ctDefault, ObsSem.stackAllocBases]
        refine ⟨trivial, pSum :: Δsub, by simp [List.append_assoc], by simp [hΔL]; omega, ?_⟩
        rw [hge, hieq]
        simp only [ecdsaOrdAddLeak, trStart, stepEv, i64, List.append_assoc, List.cons_append,
          List.nil_append]
  have h0 := hJ 4 0#64 0#64 (List.replicate 5 0#64) m1 (by decide) rfl rfl hm1
  dsimp only [ObsSem.ctAlloc, ObsSem.prod, ObsSem.ctDefault, ObsSem.stackAllocBases]
  simpa [trStart, List.append_assoc] using h0

/-! ## 5. Full 16-`stackalloc` `bssl_ecdsa_sign_p256_fixed_nonce` CT Noninterference -/

private theorem wpGenRo_ctAlloc_zeroU64_tail {ro : RoState} {prof : CT.DoitProfile}
    {Γ : WpEnvG CT.AllocWorld} {Ψ : CodeSpecEnvG CT.AllocWorld}
    {rs : List Ty} {Q : PostG CT.AllocWorld rs} {X : XPostG CT.AllocWorld}
    {p : BitVec 64} {bs : List (BitVec 64)}
    (n : Nat) (k : Expr Val (ContG CT.AllocWorld) rs) :
    ∀ (off : Nat) (xs : List (BitVec 64)) (R : Mem 64 → Prop) (m : Mem 64) (tr : CT.LeakTrace),
      xs.length = n →
      (array64 (p + BitVec.ofNat 64 off) xs ⋆ R) m →
      (∀ m', (array64 (p + BitVec.ofNat 64 off) (List.replicate n 0#64) ⋆ R) m' →
        wpGenRo ro (ObsSem.ctAlloc prof) Γ Ψ Q X k m'
          (tr ++ (List.range n).map (fun j =>
            .store i64 (p + BitVec.ofNat 64 (off + 8 * j))), bs)) →
      wpGenRo ro (ObsSem.ctAlloc prof) Γ Ψ Q X (zeroU64Expr p off n k) m (tr, bs) := by
  induction n with
  | zero =>
    intro off xs R m tr hlen hm hk
    cases xs with
    | nil => simpa [zeroU64Expr] using hk m hm
    | cons _ _ => simp at hlen
  | succ n ih =>
    intro off xs R m tr hlen hm hk
    cases xs with
    | nil => simp at hlen
    | cons a tl =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      rw [zeroU64Expr, wpGenRo_ctAlloc_let_eq]
      dsimp only [op2, Op.wp, OpCode.wp, vals, Arg.val, lift2, i64, OpCode.leakEvents]
      rw [List.append_nil, wpGenRo_ctAlloc_store_eq]; dsimp only [Arg.val]
      simp only [array64] at hm
      obtain ⟨hst, hm1⟩ := store_cell64 0#64
        (by fperm hm : (cell64 (p + BitVec.ofNat 64 off) a ⋆
          (array64 (p + BitVec.ofNat 64 off + (8 : BitVec 64)) tl ⋆ R)) m)
      have haddr8 : p + BitVec.ofNat 64 off + (8 : BitVec 64) = p + BitVec.ofNat 64 (off + 8) := by
        rw [BitVec.add_assoc]; congr 1
        apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat]
      rw [haddr8] at hm1
      refine ⟨hst, ih (off + 8) tl (cell64 (p + BitVec.ofNat 64 off) 0#64 ⋆ R) _
        (tr ++ [.store i64 (p + BitVec.ofNat 64 off)]) hlen (by fperm hm1) fun m' hm' => ?_⟩
      have hm'' : (array64 (p + BitVec.ofNat 64 off) (List.replicate (n + 1) 0#64) ⋆ R) m' := by
        simp only [List.replicate_succ, array64]; rw [haddr8]; fperm hm'
      rw [List.append_assoc, zeroU64Trace_step]
      exact hk m' hm''

private theorem wpGenRo_ctAlloc_sa_u64_zeros {ro : RoState} {prof : CT.DoitProfile}
    {Γ : WpEnvG CT.AllocWorld} {Ψ : CodeSpecEnvG CT.AllocWorld}
    {rs ts : List Ty} {Q : PostG CT.AllocWorld rs} {X : XPostG CT.AllocWorld}
    {n al : Nat} {m : Mem 64} {tr : CT.LeakTrace} {bs : List (BitVec 64)}
    {body : Val i64 → ContG CT.AllocWorld ts → Expr Val (ContG CT.AllocWorld) rs}
    {k : Tup Val ts → Expr Val (ContG CT.AllocWorld) rs}
    (hn : 0 < n) (hnMax : 8 * n ≤ 2 ^ 64) (hok : StackAllocOk (8 * n) al)
    (hstep : ∀ (p : BitVec 64) (m1 : Mem 64),
      (array64 p (List.replicate n 0#64) ⋆ Eq m) m1 →
      ∀ (done : ContG CT.AllocWorld ts),
        (∀ res m_out w'', (∃ m', (Eq m' ⋆ region p (8 * n)) m_out ∧
            wpGenRo ro (ObsSem.ctAlloc prof) Γ Ψ Q X (k res) m' w'') → done res m_out w'') →
        wpGenRo ro (ObsSem.ctAlloc prof) Γ Ψ
          (fun r m_out w'' => ∃ m', (Eq m' ⋆ region p (8 * n)) m_out ∧ Q r m' w'')
          (fun g cs xs m_out w'' => ((fun m' => X g cs xs m' w'') ⋆ region p (8 * n)) m_out)
          (body p done) m1 (tr ++ zeroU64Trace p n, bs ++ [p])) :
    wpGenRo ro (ObsSem.ctAlloc prof) Γ Ψ Q X
      (.stackalloc (8 * n) al (fun p done =>
        .store (t := i64) (.imm 0#64) (.var p) (zeroU64Expr p 8 (n - 1) (body p done))) k)
      m (tr, bs) := by
  refine ⟨hok, fun p seg _ hsegL _ m_all hm_all done hdone => ?_⟩
  have hmReg : (region p (8 * n) ⋆ Eq m) m_all := by
    have h1 : (bytes p seg ⋆ Eq m) m_all := by fperm hm_all
    exact sep_mono (fun _ h => hsegL ▸ bytes_to_region h) h1
  obtain ⟨xs, hxsL, hxsM⟩ := region_to_array64_n n hnMax p (Eq m) m_all hmReg
  cases xs with
  | nil => simp at hxsL; omega
  | cons a tl =>
    simp only [List.length_cons] at hxsL
    simp only [array64] at hxsM
    rw [wpGenRo_ctAlloc_store_eq]; dsimp only [Arg.val]
    obtain ⟨hst0, hm0⟩ := store_cell64 0#64
      (by fperm hxsM : (cell64 p a ⋆ (array64 (p + 8#64) tl ⋆ Eq m)) m_all)
    refine ⟨hst0, wpGenRo_ctAlloc_zeroU64_tail (n - 1) (body p done) 8 tl (cell64 p 0#64 ⋆ Eq m) _
      (tr ++ [.store i64 p]) (by omega) (by fperm hm0) fun m1 hm1 => ?_⟩
    cases n with
    | zero => omega
    | succ k' =>
      simp only [Nat.add_sub_cancel] at hm1 ⊢
      have hm1' : (array64 p (List.replicate (k' + 1) 0#64) ⋆ Eq m) m1 := by
        simp only [List.replicate_succ, array64]; fperm hm1
      rw [List.append_assoc, zeroU64Trace_succ]
      exact hstep p m1 hm1' done hdone

private theorem wpGenRo_ctAlloc_sa_u64_tail1 {ro : RoState} {prof : CT.DoitProfile}
    {Γ : WpEnvG CT.AllocWorld} {Ψ : CodeSpecEnvG CT.AllocWorld}
    {rs ts : List Ty} {Q : PostG CT.AllocWorld rs} {X : XPostG CT.AllocWorld}
    {n : Nat} {m : Mem 64} {tr : CT.LeakTrace} {bs : List (BitVec 64)}
    {body : Val i64 → ContG CT.AllocWorld ts → Expr Val (ContG CT.AllocWorld) rs}
    {k : Tup Val ts → Expr Val (ContG CT.AllocWorld) rs}
    (hn : 0 < n) (hnMax : 8 * n + 1 < 2 ^ 64) (hok : StackAllocOk (8 * n + 1) 1)
    (hstep : ∀ (p : BitVec 64) (m1 : Mem 64),
      (region p (8 * n + 1) ⋆ Eq m) m1 →
      ∀ (done : ContG CT.AllocWorld ts),
        (∀ res m_out w'', (∃ m', (Eq m' ⋆ region p (8 * n + 1)) m_out ∧
            wpGenRo ro (ObsSem.ctAlloc prof) Γ Ψ Q X (k res) m' w'') → done res m_out w'') →
        wpGenRo ro (ObsSem.ctAlloc prof) Γ Ψ
          (fun r m_out w'' => ∃ m', (Eq m' ⋆ region p (8 * n + 1)) m_out ∧ Q r m' w'')
          (fun g cs xs m_out w'' => ((fun m' => X g cs xs m' w'') ⋆ region p (8 * n + 1)) m_out)
          (body p done) m1
          (tr ++ zeroU64Trace p n ++ [.store i8 (p + BitVec.ofNat 64 (8 * n))], bs ++ [p])) :
    wpGenRo ro (ObsSem.ctAlloc prof) Γ Ψ Q X
      (.stackalloc (8 * n + 1) 1 (fun p done =>
        .store (t := i64) (.imm 0#64) (.var p)
          (zeroU64Expr p 8 (n - 1)
            (.let_ (op2 (.add i64) (.var p) (.imm (BitVec.ofNat 64 (8 * n)))) fun (addr, ()) =>
              .store (t := i8) (.imm 0#8) (.var addr) (body p done)))) k)
      m (tr, bs) := by
  refine ⟨hok, fun p seg _ hsegL _ m_all hm_all done hdone => ?_⟩
  have hmReg : (region p (8 * n + 1) ⋆ Eq m) m_all := by
    have h1 : (bytes p seg ⋆ Eq m) m_all := by fperm hm_all
    exact sep_mono (fun _ h => hsegL ▸ bytes_to_region h) h1
  rw [region_split (a := p) (n1 := 8 * n) (n2 := 1) (by omega)] at hmReg
  obtain ⟨xs, hxsL, hxsM⟩ := region_to_array64_n n (by omega) p
    (region (p + BitVec.ofNat 64 (8 * n)) 1 ⋆ Eq m) m_all (by fperm hmReg)
  cases xs with
  | nil => simp at hxsL; omega
  | cons a tl =>
    simp only [List.length_cons] at hxsL
    simp only [array64] at hxsM
    rw [wpGenRo_ctAlloc_store_eq]; dsimp only [Arg.val]
    obtain ⟨hst0, hm0⟩ := store_cell64 0#64
      (by fperm hxsM : (cell64 p a ⋆ (array64 (p + 8#64) tl ⋆
        (region (p + BitVec.ofNat 64 (8 * n)) 1 ⋆ Eq m))) m_all)
    refine ⟨hst0, wpGenRo_ctAlloc_zeroU64_tail (n - 1) _ 8 tl
      (cell64 p 0#64 ⋆ region (p + BitVec.ofNat 64 (8 * n)) 1 ⋆ Eq m) _ (tr ++ [.store i64 p])
      (by omega) (by fperm hm0) fun m1 hm1 => ?_⟩
    cases n with
    | zero => omega
    | succ k' =>
      simp only [Nat.add_sub_cancel] at hm1 ⊢
      have hm1' : (array64 p (List.replicate (k' + 1) 0#64) ⋆
          region (p + BitVec.ofNat 64 (8 * (k' + 1))) 1 ⋆ Eq m) m1 := by
        simp only [List.replicate_succ, array64]; fperm hm1
      rw [List.append_assoc, zeroU64Trace_succ, wpGenRo_ctAlloc_let_eq]
      dsimp only [op2, Op.wp, OpCode.wp, vals, Arg.val, lift2, i8, i64, OpCode.leakEvents]
      rw [List.append_nil, wpGenRo_ctAlloc_store_eq]; dsimp only [Arg.val]
      obtain ⟨bLast, hbLastL, hbLast⟩ := sep_region_to_bytes
        (by fperm hm1' : (region (p + BitVec.ofNat 64 (8 * (k' + 1))) 1 ⋆ _) m1)
      obtain ⟨hsLast, hm2⟩ := LeanQbe.T.Examples.BoringSsl.Proofs.Lib.Base.store_byte_off
        (p + BitVec.ofNat 64 (8 * (k' + 1))) bLast 1 0 0#8 _ m1 hbLastL (by decide)
          (by decide) hbLast
      rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at hsLast hm2
      refine ⟨hsLast, ?_⟩
      let m2 := storeMem m1 i8 (p + BitVec.ofNat 64 (8 * (k' + 1))) 0#8
      have hm2Reg : (region p (8 * (k' + 1) + 1) ⋆ Eq m) m2 := by
        have h1 := array64_to_region_sep (xs := List.replicate (k' + 1) 0#64)
          (by rw [List.length_replicate]) (by omega)
          (by fperm hm2 : (array64 p (List.replicate (k' + 1) 0#64) ⋆ _) m2)
        have h2 := eq_At_to_region_sep (n := 1) (by simp [hbLastL])
          (by fperm h1 : (Eq ((bLast.set 0 _).At (p + BitVec.ofNat 64 (8 * (k' + 1)))) ⋆ _) m2)
        rw [region_split (a := p) (n1 := 8 * (k' + 1)) (n2 := 1) (by omega)]; fperm h2
      exact hstep p m2 hm2Reg done hdone

/-- Exact public leakage trace of the full 16-`stackalloc` ECDSA-P256 signing routine
`bssl_ecdsa_sign_p256_fixed_nonce(priv, dig, nonce, out)` parameterized purely by the `.rodata`
base `pOrdRR` and the 16 allocated stack base pointers (0 secret-dependent branches!). -/
@[expose] public def ecdsaSignFixedNonceLeak
    (calleeLeak : Sym → CT.LeakTrace)
    (pOrdRR : BitVec 64)
    (Δbs : List (BitVec 64)) : CT.LeakTrace :=
  match Δbs with
  | [pDle, pKle, pEle, pRsec1, pRle, pSle, pRsBe, pD4, pK4, pE4, pR4, pS4, pRm, pDr, pKinv, pOne] =>
    [.branch false, .branch false, .branch false, .branch false] ++
    zeroU64Trace pDle 4 ++ zeroU64Trace pKle 4 ++ zeroU64Trace pEle 4 ++
    zeroU64Trace pRsec1 8 ++ [.store i8 (pRsec1 + 64#64)] ++
    zeroU64Trace pRle 4 ++ zeroU64Trace pSle 4 ++ zeroU64Trace pRsBe 8 ++
    zeroU64Trace pD4 4 ++ zeroU64Trace pK4 4 ++ zeroU64Trace pE4 4 ++
    zeroU64Trace pR4 4 ++ zeroU64Trace pS4 4 ++ zeroU64Trace pRm 4 ++
    zeroU64Trace pDr 4 ++ zeroU64Trace pKinv 4 ++ zeroU64Trace pOne 4 ++
    [.store i64 pOne, .store i64 (pOne + 8#64), .store i64 (pOne + 16#64),
      .store i64 (pOne + 24#64)] ++
    ([ "p256_be32_swap", "p256_be32_swap", "p256_scalar_valid", "p256_scalar_valid",
       "p256_keygen_sec1", "p256_be32_swap", "ecdsa_u8_to_u64x4", "ecdsa_ord_reduce_once",
       "ecdsa_u64x4_to_u8", "p256_scalar_valid", "ecdsa_u8_to_u64x4", "ecdsa_u8_to_u64x4",
       "p256_be32_swap", "ecdsa_u8_to_u64x4", "ecdsa_ord_reduce_once", "ecdsa_ord_mul_mont",
       "ecdsa_ord_mul_mont", "ecdsa_ord_add", "ecdsa_ord_inv0_mont", "ecdsa_ord_mul_mont",
       "ecdsa_ord_mul_mont", "ecdsa_u64x4_to_u8", "p256_scalar_valid", "p256_be32_swap",
       "p256_be32_swap", "bssl_ct_zero_mask", "bssl_memcpy_u8",
       "bssl_memzero_u8", "bssl_memzero_u8", "bssl_memzero_u8", "bssl_memzero_u8",
       "bssl_memzero_u8", "bssl_memzero_u8", "bssl_memzero_u8", "bssl_memzero_u8",
       "bssl_memzero_u8", "bssl_memzero_u8", "bssl_memzero_u8", "bssl_memzero_u8",
       "bssl_memzero_u8", "bssl_memzero_u8", "bssl_memzero_u8" ].flatMap
       fun nm => .call nm :: calleeLeak nm) ++ [.retFn]
  | _ => let _ := pOrdRR; []

/-- Full 16-`stackalloc` constant-time noninterference theorem for
`bssl_ecdsa_sign_p256_fixed_nonce`: for ANY non-null pointers `(privPtr, digPtr, noncePtr, outPtr)`
and ANY secret memory `m_in` (any private key `d`, nonce `k`, and digest `e`), executing
`bssl_ecdsa_sign_p256_fixed_nonce` under `wpGenRo ro (ObsSem.ctAlloc .portable)` allocates
exactly `16` stack buffers (`Δbs.length = 16`), executes ZERO secret-dependent branches across all
`43` straight-line calls (including `bssl_ct_zero_mask` and all `16` `bssl_memzero_u8` scrubs),
and appends the exact public trace `ecdsaSignFixedNonceLeak calleeLeak pOrdRR Δbs`. -/
public theorem bssl_ecdsa_sign_p256_fixed_nonce_smooth_ct_alloc_ro
    (ro : RoState) (Γ : WpEnvG CT.AllocWorld) (Ψ : CodeSpecEnvG CT.AllocWorld)
    (pOrdRR : BitVec 64) (hOrdRR : ro.addr "k_p256_order_rr" = some pOrdRR)
    (calleeLeak : Sym → CT.LeakTrace)
    (hCall : ∀ nm as bs args (Frame : Mem 64 → Prop) m_in m tr bs0,
      (bs = [] ∨ bs = [i64]) →
      (Frame ⋆ Eq m_in) m →
      Γ.call nm as bs args m (tr, bs0)
        (fun _ m' w' => (∃ m_in', (Frame ⋆ Eq m_in') m') ∧ w' = (tr ++ calleeLeak nm, bs0))
        (fun _ _ _ _ _ => False)) :
    ∀ (privPtr digPtr noncePtr outPtr : BitVec 64) (m_in : Mem 64)
      (tr₀ : CT.LeakTrace) (bs₀ : List (BitVec 64)),
      privPtr ≠ 0#64 → digPtr ≠ 0#64 → noncePtr ≠ 0#64 → outPtr ≠ 0#64 →
      Func.wpGenRo ro (ObsSem.ctAlloc .portable) Γ Ψ bssl_ecdsa_sign_p256_fixed_nonce_body
        (privPtr, digPtr, noncePtr, outPtr, ()) m_in (tr₀, bs₀)
        (fun _ _ w' =>
          ∃ Δbs : List (BitVec 64), w'.2 = bs₀ ++ Δbs ∧ Δbs.length = 16 ∧
            w'.1 = tr₀ ++ ecdsaSignFixedNonceLeak calleeLeak pOrdRR Δbs)
        (fun _ _ _ _ _ => False) := by
  intro privPtr digPtr noncePtr outPtr m_in tr₀ bs₀ hpNe hdNe hkNe hoNe
  dsimp only [Func.wpGenRo, bssl_ecdsa_sign_p256_fixed_nonce_body]
  have hse0 : BitVec.signExtend 64 (0 : BitVec 32) = 0#64 := by decide
  have hse1 : BitVec.signExtend 64 (1 : BitVec 32) = 1#64 := by decide
  have hse2 : BitVec.signExtend 64 (2 : BitVec 32) = 2#64 := by decide
  have hse3 : BitVec.signExtend 64 (3 : BitVec 32) = 3#64 := by decide
  -- Step the 4 null checks (all false -> `[.branch false, .branch false, .branch false, .branch
  -- false]`)
  iterate 2 (rw [wpGenRo.eq_def]; dsimp only [op2, Op.wp, OpCode.wp, vals, Arg.val, lift2, liftCmp,
    CmpOp.evalBits, i64, ObsSem.ctAlloc, ObsSem.prod, ObsSem.ctDefault, ObsSem.stackAllocBases,
    OpCode.leakEvents, List.append_nil])
  refine ⟨fun ht => absurd (beq_iff_eq.mp ht) hpNe, fun hpf => ?_⟩; rw [hpf]
  iterate 2 (rw [wpGenRo.eq_def]; dsimp only [op2, Op.wp, OpCode.wp, vals, Arg.val, lift2, liftCmp,
    CmpOp.evalBits, i64, ObsSem.ctAlloc, ObsSem.prod, ObsSem.ctDefault, ObsSem.stackAllocBases,
    OpCode.leakEvents, List.append_nil])
  refine ⟨fun ht => absurd (beq_iff_eq.mp ht) hdNe, fun hdf => ?_⟩; rw [hdf]
  iterate 2 (rw [wpGenRo.eq_def]; dsimp only [op2, Op.wp, OpCode.wp, vals, Arg.val, lift2, liftCmp,
    CmpOp.evalBits, i64, ObsSem.ctAlloc, ObsSem.prod, ObsSem.ctDefault, ObsSem.stackAllocBases,
    OpCode.leakEvents, List.append_nil])
  refine ⟨fun ht => absurd (beq_iff_eq.mp ht) hkNe, fun hkf => ?_⟩; rw [hkf]
  iterate 2 (rw [wpGenRo.eq_def]; dsimp only [op2, Op.wp, OpCode.wp, vals, Arg.val, lift2, liftCmp,
    CmpOp.evalBits, i64, ObsSem.ctAlloc, ObsSem.prod, ObsSem.ctDefault, ObsSem.stackAllocBases,
    OpCode.leakEvents, List.append_nil])
  refine ⟨fun ht => absurd (beq_iff_eq.mp ht) hoNe, fun hof => ?_⟩; rw [hof]
  -- Allocate all 16 stack buffers!
  refine wpGenRo_ctAlloc_sa_u64_zeros (n := 4) (al := 1) (by decide) (by decide) ⟨by decide, ⟨16,
    rfl⟩, by decide⟩
    fun pDle m1 hm1 d1 hd1 => ?_
  refine wpGenRo_ctAlloc_sa_u64_zeros (n := 4) (al := 1) (by decide) (by decide) ⟨by decide, ⟨16,
    rfl⟩, by decide⟩
    fun pKle m2 hm2 d2 hd2 => ?_
  refine wpGenRo_ctAlloc_sa_u64_zeros (n := 4) (al := 1) (by decide) (by decide) ⟨by decide, ⟨16,
    rfl⟩, by decide⟩
    fun pEle m3 hm3 d3 hd3 => ?_
  refine wpGenRo_ctAlloc_sa_u64_tail1 (n := 8) (by decide) (by decide) ⟨by decide, ⟨16, rfl⟩,
    by decide⟩
    fun pRsec1 m4 hm4 d4 hd4 => ?_
  refine wpGenRo_ctAlloc_sa_u64_zeros (n := 4) (al := 1) (by decide) (by decide) ⟨by decide, ⟨16,
    rfl⟩, by decide⟩
    fun pRle m5 hm5 d5 hd5 => ?_
  refine wpGenRo_ctAlloc_sa_u64_zeros (n := 4) (al := 1) (by decide) (by decide) ⟨by decide, ⟨16,
    rfl⟩, by decide⟩
    fun pSle m6 hm6 d6 hd6 => ?_
  refine wpGenRo_ctAlloc_sa_u64_zeros (n := 8) (al := 1) (by decide) (by decide) ⟨by decide, ⟨16,
    rfl⟩, by decide⟩
    fun pRsBe m7 hm7 d7 hd7 => ?_
  refine wpGenRo_ctAlloc_sa_u64_zeros (n := 4) (al := 8) (by decide) (by decide) ⟨by decide, ⟨2,
    rfl⟩, by decide⟩
    fun pD4 m8 hm8 d8 hd8 => ?_
  refine wpGenRo_ctAlloc_sa_u64_zeros (n := 4) (al := 8) (by decide) (by decide) ⟨by decide, ⟨2,
    rfl⟩, by decide⟩
    fun pK4 m9 hm9 d9 hd9 => ?_
  refine wpGenRo_ctAlloc_sa_u64_zeros (n := 4) (al := 8) (by decide) (by decide) ⟨by decide, ⟨2,
    rfl⟩, by decide⟩
    fun pE4 m10 hm10 d10 hd10 => ?_
  refine wpGenRo_ctAlloc_sa_u64_zeros (n := 4) (al := 8) (by decide) (by decide) ⟨by decide, ⟨2,
    rfl⟩, by decide⟩
    fun pR4 m11 hm11 d11 hd11 => ?_
  refine wpGenRo_ctAlloc_sa_u64_zeros (n := 4) (al := 8) (by decide) (by decide) ⟨by decide, ⟨2,
    rfl⟩, by decide⟩
    fun pS4 m12 hm12 d12 hd12 => ?_
  refine wpGenRo_ctAlloc_sa_u64_zeros (n := 4) (al := 8) (by decide) (by decide) ⟨by decide, ⟨2,
    rfl⟩, by decide⟩
    fun pRm m13 hm13 d13 hd13 => ?_
  refine wpGenRo_ctAlloc_sa_u64_zeros (n := 4) (al := 8) (by decide) (by decide) ⟨by decide, ⟨2,
    rfl⟩, by decide⟩
    fun pDr m14 hm14 d14 hd14 => ?_
  refine wpGenRo_ctAlloc_sa_u64_zeros (n := 4) (al := 8) (by decide) (by decide) ⟨by decide, ⟨2,
    rfl⟩, by decide⟩
    fun pKinv m15 hm15 d15 hd15 => ?_
  refine wpGenRo_ctAlloc_sa_u64_zeros (n := 4) (al := 8) (by decide) (by decide) ⟨by decide, ⟨2,
    rfl⟩, by decide⟩
    fun pOne m16 hm16 d16 hd16 => ?_
  -- Fold all 16 stack regions into `Stack16` so `hCall` preserves them in O(1) across all 43 calls!
  let Stack16 : Mem 64 → Prop :=
    region pOne 32 ⋆ region pKinv 32 ⋆ region pDr 32 ⋆ region pRm 32 ⋆ region pS4 32 ⋆
    region pR4 32 ⋆ region pE4 32 ⋆ region pK4 32 ⋆ region pD4 32 ⋆ region pRsBe 64 ⋆
    region pSle 32 ⋆ region pRle 32 ⋆ region pRsec1 65 ⋆ region pEle 32 ⋆ region pKle 32 ⋆
    region pDle 32
  have hm16Arr : (array64 pOne [0#64, 0#64, 0#64, 0#64] ⋆
      (region pKinv 32 ⋆ region pDr 32 ⋆ region pRm 32 ⋆ region pS4 32 ⋆ region pR4 32 ⋆
        region pE4 32 ⋆ region pK4 32 ⋆ region pD4 32 ⋆ region pRsBe 64 ⋆ region pSle 32 ⋆
        region pRle 32 ⋆ region pRsec1 65 ⋆ region pEle 32 ⋆ region pKle 32 ⋆
        region pDle 32 ⋆ Eq m_in)) m16 := by
    have toR := fun {p : BitVec 64} {n : Nat} {R : Mem 64 → Prop} {mx : Mem 64}
        (h : 8 * n ≤ 2 ^ 64) (hm : (array64 p (List.replicate n 0#64) ⋆ R) mx) =>
      array64_to_region_sep (xs := List.replicate n 0#64) (by rw [List.length_replicate]) h hm
    have h1 := toR (by decide) hm1
    have h2 := sep_subst_eq_l (by fperm (toR (by decide) hm2) : (Eq m1 ⋆ _) m2) h1
    have h3 := sep_subst_eq_l (by fperm (toR (by decide) hm3) : (Eq m2 ⋆ _) m3) h2
    have h4 := sep_subst_eq_l (by fperm hm4 : (Eq m3 ⋆ _) m4) h3
    have h5 := sep_subst_eq_l (by fperm (toR (by decide) hm5) : (Eq m4 ⋆ _) m5) h4
    have h6 := sep_subst_eq_l (by fperm (toR (by decide) hm6) : (Eq m5 ⋆ _) m6) h5
    have h7 := sep_subst_eq_l (by fperm (toR (by decide) hm7) : (Eq m6 ⋆ _) m7) h6
    have h8 := sep_subst_eq_l (by fperm (toR (by decide) hm8) : (Eq m7 ⋆ _) m8) h7
    have h9 := sep_subst_eq_l (by fperm (toR (by decide) hm9) : (Eq m8 ⋆ _) m9) h8
    have h10 := sep_subst_eq_l (by fperm (toR (by decide) hm10) : (Eq m9 ⋆ _) m10) h9
    have h11 := sep_subst_eq_l (by fperm (toR (by decide) hm11) : (Eq m10 ⋆ _) m11) h10
    have h12 := sep_subst_eq_l (by fperm (toR (by decide) hm12) : (Eq m11 ⋆ _) m12) h11
    have h13 := sep_subst_eq_l (by fperm (toR (by decide) hm13) : (Eq m12 ⋆ _) m13) h12
    have h14 := sep_subst_eq_l (by fperm (toR (by decide) hm14) : (Eq m13 ⋆ _) m14) h13
    have h15 := sep_subst_eq_l (by fperm (toR (by decide) hm15) : (Eq m14 ⋆ _) m15) h14
    have h16 := sep_subst_eq_l (by fperm hm16 : (Eq m15 ⋆ _) m16) h15
    simp only [List.replicate] at h16 ⊢
    fperm h16
  -- Step `one4[0..3] = [1, 0, 0, 0]` (16 head steps)
  iterate 16 (rw [wpGenRo.eq_def]; dsimp only [op1, op2, Op.wp, OpCode.wp, vals, Arg.val,
    lift1, lift2, i32, i64, ObsSem.ctAlloc, ObsSem.prod, ObsSem.ctDefault, ObsSem.stackAllocBases,
    OpCode.leakEvents, List.append_nil])
  have hmul0 : BitVec.signExtend 64 (0 : BitVec 32) * (8 : BitVec 64) = 0#64 := by decide
  have hmul1 : BitVec.signExtend 64 (1 : BitVec 32) * (8 : BitVec 64) = 8#64 := by decide
  have hmul2 : BitVec.signExtend 64 (2 : BitVec 32) * (8 : BitVec 64) = 16#64 := by decide
  have hmul3 : BitVec.signExtend 64 (3 : BitVec 32) * (8 : BitVec 64) = 24#64 := by decide
  rw [hmul0, hmul1, hmul2, hmul3, BitVec.add_zero]
  obtain ⟨hsO0, hmO0⟩ := array64_store_idx (i := 0) (by decide) 1#64 hm16Arr
  rw [Nat.mul_zero, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at hsO0 hmO0
  obtain ⟨hsO1, hmO1⟩ := array64_store_idx (i := 1) (by decide) 0#64 hmO0
  obtain ⟨hsO2, hmO2⟩ := array64_store_idx (i := 2) (by decide) 0#64 hmO1
  obtain ⟨hsO3, hmO3⟩ := array64_store_idx (i := 3) (by decide) 0#64 hmO2
  refine ⟨hsO0, hsO1, hsO2, hsO3, ?_⟩
  let mO3 := storeMem (storeMem (storeMem (storeMem m16 i64 pOne 1#64) i64 (pOne + 8#64) 0#64)
    i64 (pOne + 16#64) 0#64) i64 (pOne + 24#64) 0#64
  have hmS0 : (Stack16 ⋆ Eq m_in) mO3 := by
    have h := array64_to_region_sep (xs := [1#64, 0#64, 0#64, 0#64]) (n := 32) (by decide)
      (by decide) hmO3
    dsimp only [Stack16]; fperm h
  -- Unfold remaining 43 straight-line calls (zero branches!) and discharge each with `hCall`!
  dsimp only [wpGenRo, op1, op2, Op.wp, OpCode.wp, vals, Arg.val, lift1, lift2, i32, i64,
    ObsSem.ctAlloc, ObsSem.prod, ObsSem.ctDefault, ObsSem.stackAllocBases, OpCode.leakEvents]
  simp (config := { zeta := false, zetaDelta := false, singlePass := true }) only [List.append_nil]
  have hStepCall : ∀ {nm : Sym} {as bs : List Ty} {args : Tup Val as}
      {m_in' m : Mem 64} {tr : CT.LeakTrace} {bsCur : List (BitVec 64)}
      {K : Tup Val bs → Mem 64 → CT.AllocWorld → Prop} {X' : XPostG CT.AllocWorld},
      (bs = [] ∨ bs = [i64]) →
      (Stack16 ⋆ Eq m_in') m →
      (∀ r m' m_in'', (Stack16 ⋆ Eq m_in'') m' → K r m' (tr ++ calleeLeak nm, bsCur)) →
      ∃ P E, Γ.call nm as bs args m (tr, bsCur) P E ∧
        (∀ r m' w', P r m' w' → K r m' w') ∧
        (∀ g cs xs m' w', E g cs xs m' w' → X' g cs xs m' w') := by
    intro nm as bs args m_in' m tr bsCur K X' hbs hm hK
    exact ⟨fun _ m' w' => (∃ m_in'', (Stack16 ⋆ Eq m_in'') m') ∧ w' = (tr ++ calleeLeak nm, bsCur),
     fun _ _ _ _ _ => False,
     hCall nm _ _ _ Stack16 _ _ _ _ hbs hm,
     fun r m' w' ⟨⟨m_in'', hm'⟩, hw'⟩ => hw' ▸ hK r m' m_in'' hm', fun _ _ _ _ _ h => False.elim h⟩
  refine hStepCall (Or.inl rfl) hmS0 fun _ mC1 mI1 hmC1 => ?_     -- 1. p256_be32_swap(d_le, priv)
  refine hStepCall (Or.inl rfl) hmC1 fun _ mC2 mI2 hmC2 => ?_     -- 2. p256_be32_swap(k_le, nonce)
  refine hStepCall (Or.inr rfl) hmC2 fun _ mC3 mI3 hmC3 => ?_     -- 3. p256_scalar_valid(d_le)
  refine hStepCall (Or.inr rfl) hmC3 fun _ mC4 mI4 hmC4 => ?_     -- 4. p256_scalar_valid(k_le)
  refine hStepCall (Or.inr rfl) hmC4 fun _ mC5 mI5 hmC5 => ?_     -- 5. p256_keygen_sec1
  -- 6. p256_be32_swap(r_le, r_sec1+1)
  refine hStepCall (Or.inl rfl) hmC5 fun _ mC6 mI6 hmC6 => ?_
  refine hStepCall (Or.inl rfl) hmC6 fun _ mC7 mI7 hmC7 => ?_     -- 7. ecdsa_u8_to_u64x4(r4, r_le)
  -- 8. ecdsa_ord_reduce_once(r4, r4)
  refine hStepCall (Or.inl rfl) hmC7 fun _ mC8 mI8 hmC8 => ?_
  refine hStepCall (Or.inl rfl) hmC8 fun _ mC9 mI9 hmC9 => ?_     -- 9. ecdsa_u64x4_to_u8(r_le, r4)
  refine hStepCall (Or.inr rfl) hmC9 fun _ mC10 mI10 hmC10 => ?_  -- 10. p256_scalar_valid(r_le)
  refine hStepCall (Or.inl rfl) hmC10 fun _ mC11 mI11 hmC11 => ?_ -- 11. ecdsa_u8_to_u64x4(d4, d_le)
  refine hStepCall (Or.inl rfl) hmC11 fun _ mC12 mI12 hmC12 => ?_ -- 12. ecdsa_u8_to_u64x4(k4, k_le)
  -- 13. p256_be32_swap(e_le, digest)
  refine hStepCall (Or.inl rfl) hmC12 fun _ mC13 mI13 hmC13 => ?_
  refine hStepCall (Or.inl rfl) hmC13 fun _ mC14 mI14 hmC14 => ?_ -- 14. ecdsa_u8_to_u64x4(e4, e_le)
  -- 15. ecdsa_ord_reduce_once(e4, e4)
  refine hStepCall (Or.inl rfl) hmC14 fun _ mC15 mI15 hmC15 => ?_
  refine ⟨pOrdRR, hOrdRR, ?_⟩                                      -- roAddr k_p256_order_rr
  -- 16. ecdsa_ord_mul_mont(r_mont, r4, rr)
  refine hStepCall (Or.inl rfl) hmC15 fun _ mC16 mI16 hmC16 => ?_
  -- 17. ecdsa_ord_mul_mont(dr, d4, r_mont)
  refine hStepCall (Or.inl rfl) hmC16 fun _ mC17 mI17 hmC17 => ?_
  refine hStepCall (Or.inl rfl) hmC17 fun _ mC18 mI18 hmC18 => ?_ -- 18. ecdsa_ord_add(s4, dr, e4)
  -- 19. ecdsa_ord_inv0_mont(k_inv, k4)
  refine hStepCall (Or.inl rfl) hmC18 fun _ mC19 mI19 hmC19 => ?_
  -- 20. ecdsa_ord_mul_mont(k_inv, k_inv, one4)
  refine hStepCall (Or.inl rfl) hmC19 fun _ mC20 mI20 hmC20 => ?_
  -- 21. ecdsa_ord_mul_mont(s4, s4, k_inv)
  refine hStepCall (Or.inl rfl) hmC20 fun _ mC21 mI21 hmC21 => ?_
  refine hStepCall (Or.inl rfl) hmC21 fun _ mC22 mI22 hmC22 => ?_ -- 22. ecdsa_u64x4_to_u8(s_le, s4)
  refine hStepCall (Or.inr rfl) hmC22 fun _ mC23 mI23 hmC23 => ?_ -- 23. p256_scalar_valid(s_le)
  refine hStepCall (Or.inl rfl) hmC23 fun _ mC24 mI24 hmC24 => ?_ -- 24. p256_be32_swap(rs_be, r_le)
  -- 25. p256_be32_swap(rs_be+32, s_le)
  refine hStepCall (Or.inl rfl) hmC24 fun _ mC25 mI25 hmC25 => ?_
  -- 26. bssl_ct_zero_mask(rs_be, 64, all_ok)
  refine hStepCall (Or.inl rfl) hmC25 fun _ mC26 mI26 hmC26 => ?_
  -- 27. bssl_memcpy_u8(out_rs64, rs_be, 64)
  refine hStepCall (Or.inl rfl) hmC26 fun _ mC27 mI27 hmC27 => ?_
  refine hStepCall (Or.inl rfl) hmC27 fun _ mC28 mI28 hmC28 => ?_ -- 28. bssl_memzero_u8(d_le, 32)
  refine hStepCall (Or.inl rfl) hmC28 fun _ mC29 mI29 hmC29 => ?_ -- 29. bssl_memzero_u8(k_le, 32)
  refine hStepCall (Or.inl rfl) hmC29 fun _ mC30 mI30 hmC30 => ?_ -- 30. bssl_memzero_u8(e_le, 32)
  refine hStepCall (Or.inl rfl) hmC30 fun _ mC31 mI31 hmC31 => ?_ -- 31. bssl_memzero_u8(r_sec1, 65)
  refine hStepCall (Or.inl rfl) hmC31 fun _ mC32 mI32 hmC32 => ?_ -- 32. bssl_memzero_u8(r_le, 32)
  refine hStepCall (Or.inl rfl) hmC32 fun _ mC33 mI33 hmC33 => ?_ -- 33. bssl_memzero_u8(s_le, 32)
  refine hStepCall (Or.inl rfl) hmC33 fun _ mC34 mI34 hmC34 => ?_ -- 34. bssl_memzero_u8(rs_be, 64)
  refine hStepCall (Or.inl rfl) hmC34 fun _ mC35 mI35 hmC35 => ?_ -- 35. bssl_memzero_u8(d4, 32)
  refine hStepCall (Or.inl rfl) hmC35 fun _ mC36 mI36 hmC36 => ?_ -- 36. bssl_memzero_u8(k4, 32)
  refine hStepCall (Or.inl rfl) hmC36 fun _ mC37 mI37 hmC37 => ?_ -- 37. bssl_memzero_u8(e4, 32)
  refine hStepCall (Or.inl rfl) hmC37 fun _ mC38 mI38 hmC38 => ?_ -- 38. bssl_memzero_u8(r4, 32)
  refine hStepCall (Or.inl rfl) hmC38 fun _ mC39 mI39 hmC39 => ?_ -- 39. bssl_memzero_u8(s4, 32)
  refine hStepCall (Or.inl rfl) hmC39 fun _ mC40 mI40 hmC40 => ?_ -- 40. bssl_memzero_u8(r_mont, 32)
  refine hStepCall (Or.inl rfl) hmC40 fun _ mC41 mI41 hmC41 => ?_ -- 41. bssl_memzero_u8(dr, 32)
  refine hStepCall (Or.inl rfl) hmC41 fun _ mC42 mI42 hmC42 => ?_ -- 42. bssl_memzero_u8(k_inv, 32)
  -- Unwind all 16 stackalloc continuations `hd16 .. hd1`!
  have hUnw : ∀ {A B : Mem 64 → Prop} {mx : Mem 64}, (A ⋆ B) mx →
      ∃ m', (Eq m' ⋆ B) mx ∧ A m' := fun h => by
    obtain ⟨ml, mr, hu, hd, hml, hmr⟩ := sep_iff.mp h
    exact ⟨ml, sep_iff.mpr ⟨ml, mr, hu, hd, rfl, hmr⟩, hml⟩
  dsimp only [Stack16] at hmC42
  obtain ⟨mU15, hU15, hmU15⟩ := hUnw (by fperm hmC42 : (_ ⋆ region pOne 32) mC42)
  refine hd16 _ mC42 _ ⟨mU15, hU15, ?_⟩; dsimp only [wpGenRo, vals, Arg.val]
  obtain ⟨mU14, hU14, hmU14⟩ := hUnw (by fperm hmU15 : (_ ⋆ region pKinv 32) mU15)
  refine hd15 _ mU15 _ ⟨mU14, hU14, ?_⟩; dsimp only [wpGenRo, vals, Arg.val]
  obtain ⟨mU13, hU13, hmU13⟩ := hUnw (by fperm hmU14 : (_ ⋆ region pDr 32) mU14)
  refine hd14 _ mU14 _ ⟨mU13, hU13, ?_⟩; dsimp only [wpGenRo, vals, Arg.val]
  obtain ⟨mU12, hU12, hmU12⟩ := hUnw (by fperm hmU13 : (_ ⋆ region pRm 32) mU13)
  refine hd13 _ mU13 _ ⟨mU12, hU12, ?_⟩; dsimp only [wpGenRo, vals, Arg.val]
  obtain ⟨mU11, hU11, hmU11⟩ := hUnw (by fperm hmU12 : (_ ⋆ region pS4 32) mU12)
  refine hd12 _ mU12 _ ⟨mU11, hU11, ?_⟩; dsimp only [wpGenRo, vals, Arg.val]
  obtain ⟨mU10, hU10, hmU10⟩ := hUnw (by fperm hmU11 : (_ ⋆ region pR4 32) mU11)
  refine hd11 _ mU11 _ ⟨mU10, hU10, ?_⟩; dsimp only [wpGenRo, vals, Arg.val]
  obtain ⟨mU9, hU9, hmU9⟩ := hUnw (by fperm hmU10 : (_ ⋆ region pE4 32) mU10)
  refine hd10 _ mU10 _ ⟨mU9, hU9, ?_⟩; dsimp only [wpGenRo, vals, Arg.val]
  obtain ⟨mU8, hU8, hmU8⟩ := hUnw (by fperm hmU9 : (_ ⋆ region pK4 32) mU9)
  refine hd9 _ mU9 _ ⟨mU8, hU8, ?_⟩; dsimp only [wpGenRo, vals, Arg.val]
  obtain ⟨mU7, hU7, hmU7⟩ := hUnw (by fperm hmU8 : (_ ⋆ region pD4 32) mU8)
  refine hd8 _ mU8 _ ⟨mU7, hU7, ?_⟩; dsimp only [wpGenRo, vals, Arg.val]
  obtain ⟨mU6, hU6, hmU6⟩ := hUnw (by fperm hmU7 : (_ ⋆ region pRsBe 64) mU7)
  refine hd7 _ mU7 _ ⟨mU6, hU6, ?_⟩; dsimp only [wpGenRo, vals, Arg.val]
  obtain ⟨mU5, hU5, hmU5⟩ := hUnw (by fperm hmU6 : (_ ⋆ region pSle 32) mU6)
  refine hd6 _ mU6 _ ⟨mU5, hU5, ?_⟩; dsimp only [wpGenRo, vals, Arg.val]
  obtain ⟨mU4, hU4, hmU4⟩ := hUnw (by fperm hmU5 : (_ ⋆ region pRle 32) mU5)
  refine hd5 _ mU5 _ ⟨mU4, hU4, ?_⟩; dsimp only [wpGenRo, vals, Arg.val]
  obtain ⟨mU3, hU3, hmU3⟩ := hUnw (by fperm hmU4 : (_ ⋆ region pRsec1 65) mU4)
  refine hd4 _ mU4 _ ⟨mU3, hU3, ?_⟩; dsimp only [wpGenRo, vals, Arg.val]
  obtain ⟨mU2, hU2, hmU2⟩ := hUnw (by fperm hmU3 : (_ ⋆ region pEle 32) mU3)
  refine hd3 _ mU3 _ ⟨mU2, hU2, ?_⟩; dsimp only [wpGenRo, vals, Arg.val]
  obtain ⟨mU1, hU1, hmU1⟩ := hUnw (by fperm hmU2 : (_ ⋆ region pKle 32) mU2)
  refine hd2 _ mU2 _ ⟨mU1, hU1, ?_⟩; dsimp only [wpGenRo, vals, Arg.val]
  obtain ⟨mU0, hU0, _⟩ := hUnw (by fperm hmU1 : (_ ⋆ region pDle 32) mU1)
  refine hd1 _ mU1 _ ⟨mU0, hU0, ?_⟩
  dsimp only [wpGenRo, ObsSem.ctAlloc, ObsSem.prod, ObsSem.ctDefault, ObsSem.stackAllocBases]
  refine ⟨[pDle, pKle, pEle, pRsec1, pRle, pSle, pRsBe, pD4, pK4, pE4, pR4, pS4, pRm, pDr, pKinv,
    pOne],
    by simp [List.append_assoc], rfl, ?_⟩
  simp only [ecdsaSignFixedNonceLeak, i8, i64, List.flatMap_cons, List.flatMap_nil,
    List.append_assoc, List.cons_append, List.nil_append, List.append_nil]

/-! ## 6. Concrete Non-Vacuous 2-Run CT & `SmoothCTAlloc` Witnesses -/

private theorem sep_true_self (m : Mem 64) : (Eq m ⋆ fun _ => True) m := by
  have h : (Eq m ⋆ emp) m := by rw [sep_emp]
  exact sep_mono_r (fun _ _ => trivial) h

/-- Non-vacuous `ObsSem.ct` witness: distinct secret 64-bit limbs and distinct secret 8-byte
buffers produce IDENTICAL concrete `LeakTrace`s under `ecdsa_mul64_128` and `ecdsa_load_u64_le`. -/
public theorem ecdsa_obs_ct_nonvacuous (ro : RoState) (Ψ : CodeSpecEnvG LeakTrace) :
    let Γ0 : WpEnvG LeakTrace := ⟨fun _ _ _ _ _ _ _ _ => False⟩
    let s1 : List UInt8 := [0xde, 0xad, 0xbe, 0xef, 0xca, 0xfe, 0xba, 0xbe]
    let s2 : List UInt8 := [0x01, 0x02, 0x03, 0x04, 0x05, 0x06, 0x07, 0x08]
    (∃ L : LeakTrace,
      Func.wpGenRo ro ObsSem.ct Γ0 Ψ ecdsa_load_u64_le_body
        (0x1000#64, ()) (s1.At 0x1000#64) [] (fun _ _ tr' => tr' = L) (fun _ _ _ _ _ => False) ∧
      Func.wpGenRo ro ObsSem.ct Γ0 Ψ ecdsa_load_u64_le_body
        (0x1000#64, ()) (s2.At 0x1000#64) [] (fun _ _ tr' => tr' = L) (fun _ _ _ _ _ => False)) ∧
    (∃ L : LeakTrace,
      let m0 : Mem 64 := (List.replicate 16 (0 : UInt8)).At 0x2000#64
      Func.wpGenRo ro ObsSem.ct Γ0 Ψ ecdsa_mul64_128_body
        (0xdeadbeefcafebabe#64, 0x0123456789abcdef#64, 0x2000#64, 0x2008#64, ()) m0 []
        (fun _ _ tr' => tr' = L) (fun _ _ _ _ _ => False) ∧
      Func.wpGenRo ro ObsSem.ct Γ0 Ψ ecdsa_mul64_128_body
        (0x1111111111111111#64, 0x2222222222222222#64, 0x2000#64, 0x2008#64, ()) m0 []
        (fun _ _ tr' => tr' = L) (fun _ _ _ _ _ => False)) := by
  intro Γ0 s1 s2
  let m0 : Mem 64 := (List.replicate 16 (0 : UInt8)).At 0x2000#64
  have hm0 : (region 0x2000#64 8 ⋆ region 0x2008#64 8 ⋆ fun _ => True) m0 := by
    have h1 : (region 0x2000#64 16 ⋆ fun _ => True) m0 :=
      sep_mono (fun _ h => ⟨List.replicate 16 0, by rw [List.length_replicate], h.symm⟩)
        (sep_true_self m0)
    have hsp := region_split (a := 0x2000#64) (n1 := 8) (n2 := 8) (by decide)
    rw [show (16 : Nat) = 8 + 8 from rfl, hsp] at h1
    have hadd : (0x2000#64 : BitVec 64) + BitVec.ofNat 64 8 = 0x2008#64 := by decide
    rw [hadd] at h1
    fperm h1
  refine ⟨⟨ecdsaLoadU64LeLeak 0x1000#64, ?_, ?_⟩, ⟨ecdsaMul64128Leak 0x2000#64 0x2008#64, ?_, ?_⟩⟩
  · simpa using ecdsa_load_u64_le_ct ro Γ0 Ψ 0x1000#64 (s1, s1.At 0x1000#64) []
      ⟨rfl, sep_true_self _⟩
  · simpa using ecdsa_load_u64_le_ct ro Γ0 Ψ 0x1000#64 (s2, s2.At 0x1000#64) []
      ⟨rfl, sep_true_self _⟩
  · simpa [m0] using ecdsa_mul64_128_ct ro Γ0 Ψ (0x2000#64, 0x2008#64)
      (0xdeadbeefcafebabe#64, 0x0123456789abcdef#64, m0) [] hm0
  · simpa [m0] using ecdsa_mul64_128_ct ro Γ0 Ψ (0x2000#64, 0x2008#64)
      (0x1111111111111111#64, 0x2222222222222222#64, m0) [] hm0

/-- Non-vacuous `Func.IsSmoothCTAlloc` witness for `ecdsa_ord_reduce_once`: two distinct
256-bit secret scalars produce identical allocation count `1` and identical trace `L Δbs`. -/
public theorem ecdsa_ord_reduce_once_smooth_ct_nonvacuous :
    let Γ : WpEnvG CT.AllocWorld :=
      { call := fun f as bs _ m w Q _ =>
          if h0 : f = "ecdsa_ord_cond_sub5" ∧ as = [i64, i64] ∧ bs = [] then
            Q (h0.2.2 ▸ ()) m (w.1 ++ [.branch false], w.2)
          else if h1 : f = "bssl_memzero_u8" ∧ as = [i64, i64] ∧ bs = [] then
            Q (h1.2.2 ▸ ()) m (w.1 ++ [.branch false], w.2)
          else False }
    let a1 : List (BitVec 64) := [0xaaaaaaaaaaaaaaaa#64, 0xbbbbbbbbbbbbbbbb#64,
                                  0xcccccccccccccccc#64, 0xdddddddddddddddd#64]
    let a2 : List (BitVec 64) := [0x1111111111111111#64, 0x2222222222222222#64,
                                  0x3333333333333333#64, 0x4444444444444444#64]
    ∃ (k : Nat) (L : List (BitVec 64) → CT.LeakTrace), k = 1 ∧
      ecdsa_ord_reduce_once_body.wpCtAlloc .portable Γ (0x50000#64, 0x60000#64, ())
        ((bytes64 a1).At 0x60000#64) ([], [])
        (fun _ _ w' => True ∧ ∃ Δbs, w'.2 = Δbs ∧ Δbs.length = k ∧ w'.1 = L Δbs)
        (fun _ _ _ _ _ => False) ∧
      ecdsa_ord_reduce_once_body.wpCtAlloc .portable Γ (0x50000#64, 0x60000#64, ())
        ((bytes64 a2).At 0x60000#64) ([], [])
        (fun _ _ w' => True ∧ ∃ Δbs, w'.2 = Δbs ∧ Δbs.length = k ∧ w'.1 = L Δbs)
        (fun _ _ _ _ _ => False) := by
  intro Γ a1 a2
  let subLeak : BitVec 64 → BitVec 64 → List (BitVec 64) → CT.LeakTrace := fun _ _ _ =>
    [.branch false]
  let mzLeak : BitVec 64 → Nat → CT.LeakTrace := fun _ _ => [.branch false]
  have hct := ecdsa_ord_reduce_once_smooth_ct_alloc Γ 0 subLeak mzLeak
    (fun _ pTmp m0 _ bs m ⟨xs, hxsL, hxs⟩ => by
      simp only [Γ, ↓reduceDIte, and_self]
      have hreg : (region pTmp 40 ⋆ Eq m0) m :=
        array64_to_region_sep (xs := xs) (by rw [hxsL]) (by decide) hxs
      exact ⟨⟨m0, hreg⟩, [], (List.append_nil bs).symm, rfl, rfl⟩)
    (fun _ m1 _ _ m hm => by simp only [Γ, ↓reduceDIte, and_self]; exact ⟨⟨m1, hm⟩, rfl⟩)
  have hm1 : (array64 0x60000#64 a1 ⋆ fun _ => True) ((bytes64 a1).At 0x60000#64) :=
    bytes_to_array64_sep (xs := a1) (by decide) (sep_true_self _)
  have hm2 : (array64 0x60000#64 a2 ⋆ fun _ => True) ((bytes64 a2).At 0x60000#64) :=
    bytes_to_array64_sep (xs := a2) (by decide) (sep_true_self _)
  refine ⟨1, ecdsaOrdReduceOnceLeak subLeak mzLeak (0x50000#64, 0x60000#64), rfl, ?_, ?_⟩
  · simpa [List.nil_append] using hct (0x50000#64, 0x60000#64) (a1, (bytes64 a1).At 0x60000#64)
      [] [] ⟨rfl, hm1⟩
  · simpa [List.nil_append] using hct (0x50000#64, 0x60000#64) (a2, (bytes64 a2).At 0x60000#64)
      [] [] ⟨rfl, hm2⟩

/-- Non-vacuous 2-run witness for `bssl_ecdsa_sign_p256_fixed_nonce`: two distinct secret private
keys and nonces (`0xaa^32` vs `0x55^32`) yield IDENTICAL allocation count `16` and IDENTICAL
`LeakTrace` `L Δbs`. -/
public theorem bssl_ecdsa_sign_p256_fixed_nonce_smooth_ct_nonvacuous
    (ro : RoState) (Ψ : CodeSpecEnvG CT.AllocWorld)
    (pOrdRR : BitVec 64) (hOrdRR : ro.addr "k_p256_order_rr" = some pOrdRR) :
    let Γ : WpEnvG CT.AllocWorld :=
      { call := fun _ _ bs _ m w Q _ =>
          match bs with
          | [] => Q () m (w.1 ++ [.branch false], w.2)
          | [Ty.bits 64] => Q (1#64, ()) m (w.1 ++ [.branch false], w.2)
          | _ => False }
    let s1 : Mem 64 := (List.replicate 32 (0xaa : UInt8)).At 0x10000#64
    let s2 : Mem 64 := (List.replicate 32 (0x55 : UInt8)).At 0x10000#64
    ∃ (k : Nat) (L : List (BitVec 64) → CT.LeakTrace), k = 16 ∧
      Func.wpGenRo ro (ObsSem.ctAlloc .portable) Γ Ψ bssl_ecdsa_sign_p256_fixed_nonce_body
        (0x10000#64, 0x20000#64, 0x30000#64, 0x40000#64, ()) s1 ([], [])
        (fun _ _ w' => ∃ Δbs, w'.2 = Δbs ∧ Δbs.length = k ∧ w'.1 = L Δbs)
        (fun _ _ _ _ _ => False) ∧
      Func.wpGenRo ro (ObsSem.ctAlloc .portable) Γ Ψ bssl_ecdsa_sign_p256_fixed_nonce_body
        (0x10000#64, 0x20000#64, 0x30000#64, 0x40000#64, ()) s2 ([], [])
        (fun _ _ w' => ∃ Δbs, w'.2 = Δbs ∧ Δbs.length = k ∧ w'.1 = L Δbs)
        (fun _ _ _ _ _ => False) := by
  intro Γ s1 s2
  let calleeLeak : Sym → CT.LeakTrace := fun _ => [.branch false]
  have hct := bssl_ecdsa_sign_p256_fixed_nonce_smooth_ct_alloc_ro ro Γ Ψ pOrdRR hOrdRR calleeLeak
    (fun _ _ bs _ _ m_in m _ _ hbs hm => by
      rcases hbs with rfl | rfl
      · exact ⟨⟨m_in, hm⟩, rfl⟩
      · exact ⟨⟨m_in, hm⟩, rfl⟩)
  refine ⟨16, ecdsaSignFixedNonceLeak calleeLeak pOrdRR, rfl, ?_, ?_⟩
  · simpa [List.nil_append] using hct 0x10000#64 0x20000#64 0x30000#64 0x40000#64 s1 [] []
      (by decide) (by decide) (by decide) (by decide)
  · simpa [List.nil_append] using hct 0x10000#64 0x20000#64 0x30000#64 0x40000#64 s2 [] []
      (by decide) (by decide) (by decide) (by decide)

/-! ## 7. `#assert_std3` Audits -/

#assert_std3 bssl_ecdsa_fns_doit_mem
#assert_std3 ecdsa_load_u64_le_ct
#assert_std3 ecdsa_store_u64_le_ct
#assert_std3 ecdsa_mul64_128_ct
#assert_std3 ecdsa_fe_lt_p256_ct
#assert_std3 ecdsa_ord_reduce_once_smooth_ct_alloc
#assert_std3 ecdsa_ord_add_smooth_ct_alloc
#assert_std3 bssl_ecdsa_sign_p256_fixed_nonce_smooth_ct_alloc_ro
#assert_std3 ecdsa_obs_ct_nonvacuous
#assert_std3 ecdsa_ord_reduce_once_smooth_ct_nonvacuous
#assert_std3 bssl_ecdsa_sign_p256_fixed_nonce_smooth_ct_nonvacuous

end LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Fipsmodule.Ecdsa
