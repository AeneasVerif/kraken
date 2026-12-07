module

public import LeanQbe.T.MemLoad
public import LeanQbe.T.OptUtilLemmas
public import LeanQbe.T.PassEnvKit
import LeanQbe.T.OpsLemmas

/-!
# `MemLoad` Correctness Part 1: Symbolic Address Tracking & Context Invariants

* `BaseOffGood`, `stepBaseOff_good`
* `KGood`, `LowGood`, `MGood`, `letMVals_good`
-/

set_option autoImplicit false

namespace LeanQbe.T


/-! ## Key equality, disjointness, `BaseOffGood`, and `stepBaseOff_good` -/
namespace MemLoadImpl
public theorem fkey64Beq_iff_eq : {a b : FKey i64} → fkey64Beq a b = true ↔ a = b
  | a, b => by cases a <;> cases b <;> simp [fkey64Beq]
public theorem fkey32Beq_iff_eq : {a b : FKey (.bits 32)} → fkey32Beq a b = true ↔ a = b
  | a, b => by cases a <;> cases b <;> simp [fkey32Beq]
public theorem idxKeyBeq_iff_eq : {a b : IdxKey} → idxKeyBeq a b = true ↔ a = b
  | a, b => by cases a <;> cases b <;> simp [idxKeyBeq, fkey64Beq_iff_eq, fkey32Beq_iff_eq]
end MemLoadImpl
open MemLoadImpl
public theorem MemAddrKey.sameBase_iff {a b : MemAddrKey} :
    a.sameBase b = true ↔ a.base = b.base ∧ a.idx = b.idx ∧ a.scale = b.scale := by
  simp only [MemAddrKey.sameBase, Bool.and_eq_true, fkey64Beq_iff_eq, idxKeyBeq_iff_eq,
    beq_iff_eq, and_assoc]
public theorem MemAddrKey.beq_iff {a b : MemAddrKey} : a.beq b = true ↔ a = b := by
  cases a; cases b
  simp only [MemAddrKey.beq, Bool.and_eq_true, MemAddrKey.sameBase_iff, beq_iff_eq,
    MemAddrKey.mk.injEq, and_assoc]
namespace MemLoadImpl
public theorem spanDisjoint_sound {off₁ : BitVec 64} {bytes₁ : Nat}
    {off₂ : BitVec 64} {bytes₂ : Nat}
    (h : spanDisjoint off₁ bytes₁ off₂ bytes₂ = true) (base : BitVec 64) :
    ∀ i j, i < bytes₁ → j < bytes₂ →
      (base + off₂) + BitVec.ofNat 64 j ≠ (base + off₁) + BitVec.ofNat 64 i := by
  intro i j hi hj heq; rw [BitVec.add_assoc, BitVec.add_assoc] at heq
  have heq' : off₂ + BitVec.ofNat 64 j = off₁ + BitVec.ofNat 64 i := by
    simpa [BitVec.add_assoc] using congrArg (-base + ·) heq
  simp only [spanDisjoint, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  have htn := congrArg BitVec.toNat heq'
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at htn
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
    (rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
       Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at htn; omega)
end MemLoadImpl

/-- Evaluation of an `IdxKey` under valuation `ρ`. -/
@[expose] public def IdxKey.eval (ρ : FEnv) : IdxKey → BitVec 64
  | .none => 0#64 | .k64 k => k.fev ρ
  | .zext32 k => (k.fev ρ).setWidth 64 | .sext32 k => (k.fev ρ).signExtend 64
/-- All variable levels inside an `IdxKey` are `< next`. -/
@[expose] public def IdxKey.FLt (next : Nat) : IdxKey → Prop
  | .none => True | .k64 k => k.FLt next | .zext32 k => k.FLt next | .sext32 k => k.FLt next
public theorem IdxKey.FLt.le {b₁ b₂ : Nat} (h : b₁ ≤ b₂) : ∀ {ik : IdxKey}, ik.FLt b₁ → ik.FLt b₂
  | .none, _ => trivial | .k64 _, hk | .zext32 _, hk | .sext32 _, hk => FKey.FLt.le h hk
public theorem IdxKey.FLt.mono {b : Nat} {ik : IdxKey} (h : ik.FLt b) : ik.FLt (b + 1) :=
  h.le (Nat.le_succ b)
public theorem IdxKey.FLt.add {b k : Nat} {ik : IdxKey} (h : ik.FLt b) : ik.FLt (b + k) :=
  h.le (Nat.le_add_right b k)
private theorem IdxKey.eval_congr {ρ₁ ρ₂ : FEnv} {b : Nat}
    (h : ∀ {u} {k : FKey u}, k.FLt b → k.fev ρ₁ = k.fev ρ₂) :
    {ik : IdxKey} → ik.FLt b → ik.eval ρ₁ = ik.eval ρ₂
  | .none, _ => rfl | .k64 _, hk => h hk
  | .zext32 _, hk => congrArg (BitVec.setWidth 64) (h hk)
  | .sext32 _, hk => congrArg (BitVec.signExtend 64) (h hk)
public theorem IdxKey.eval_fupd {ρ : FEnv} {b : Nat} {u : Ty} (v : Val u) :
    {ik : IdxKey} → ik.FLt b → ik.eval (fupd ρ b v) = ik.eval ρ :=
  fun h => IdxKey.eval_congr (fun hk => FKey.fev_fupd v hk) h
public theorem IdxKey.eval_fupdTup {ρ : FEnv} {b : Nat} {ts : List Ty} (xs : Tup Val ts) :
    {ik : IdxKey} → ik.FLt b → ik.eval (fupdTup ρ b xs) = ik.eval ρ :=
  fun h => IdxKey.eval_congr (fun hk => FKey.fev_fupdTup xs hk) h
/-- Base part `base + idx * scale` of an `MemAddrKey` under valuation `ρ`. -/
@[expose] public def MemAddrKey.baseEval (ρ : FEnv) (ak : MemAddrKey) : BitVec 64 :=
  ak.base.fev ρ + ak.idx.eval ρ * ak.scale
/-- Full `BitVec 64` evaluation `base + idx * scale + off` of an `MemAddrKey`. -/
@[expose] public def MemAddrKey.eval (ρ : FEnv) (ak : MemAddrKey) : BitVec 64 :=
  ak.baseEval ρ + ak.off
/-- Variable-level bound for `MemAddrKey`. -/
@[expose] public def MemAddrKey.FLt (next : Nat) (ak : MemAddrKey) : Prop :=
  ak.base.FLt next ∧ ak.idx.FLt next
public theorem MemAddrKey.FLt.le {b₁ b₂ : Nat} (h : b₁ ≤ b₂) {ak : MemAddrKey} (hk : ak.FLt b₁) :
    ak.FLt b₂ := ⟨hk.1.le h, hk.2.le h⟩
public theorem MemAddrKey.FLt.mono {b : Nat} {ak : MemAddrKey} (h : ak.FLt b) : ak.FLt (b + 1) :=
  h.le (Nat.le_succ b)
public theorem MemAddrKey.FLt.add {b k : Nat} {ak : MemAddrKey} (h : ak.FLt b) : ak.FLt (b + k) :=
  h.le (Nat.le_add_right b k)
public theorem MemAddrKey.eval_fupd {ρ : FEnv} {b : Nat} {u : Ty} (v : Val u) {ak : MemAddrKey}
    (h : ak.FLt b) : ak.eval (fupd ρ b v) = ak.eval ρ := by
  simp only [MemAddrKey.eval, MemAddrKey.baseEval, FKey.fev_fupd v h.1, IdxKey.eval_fupd v h.2]
public theorem MemAddrKey.eval_fupdTup {ρ : FEnv} {b : Nat} {ts : List Ty} (xs : Tup Val ts)
    {ak : MemAddrKey} (h : ak.FLt b) : ak.eval (fupdTup ρ b xs) = ak.eval ρ := by
  simp only [MemAddrKey.eval, MemAddrKey.baseEval, FKey.fev_fupdTup xs h.1,
    IdxKey.eval_fupdTup xs h.2]
public theorem MemAddrKey.baseEval_eq_of_sameBase (ρ : FEnv) {a b : MemAddrKey}
    (h : a.sameBase b = true) : a.baseEval ρ = b.baseEval ρ := by
  obtain ⟨h1, h2, h3⟩ := MemAddrKey.sameBase_iff.1 h; simp only [MemAddrKey.baseEval, h1, h2, h3]
/-- Symbolic address map agrees with valuation `ρ` below `next` and is empty above. -/
@[expose] public def BaseOffGood (ρ : FEnv) (next : Nat) (m : BaseOffMap) : Prop :=
  (∀ i < next, let e := m.getD i ⟨.var i, .k64 (.var i)⟩
    e.ak.FLt next ∧ e.ak.eval ρ = ρ i64 i ∧ e.idxSelf.FLt next ∧ e.idxSelf.eval ρ = ρ i64 i) ∧
  (∀ i ≥ next, m.find? i = none)
public theorem BaseOffGood.empty (ρ : FEnv) (next : Nat) : BaseOffGood ρ next .empty :=
  ⟨fun i hi => by
    simp only [Trie.getD_empty]
    exact ⟨⟨hi, trivial⟩,
      by simp [MemAddrKey.eval, MemAddrKey.baseEval, MemAddrKey.var, IdxKey.eval, FKey.fev],
      hi, rfl⟩,
   fun _ _ => rfl⟩
private theorem BaseOffGood.entry_fupd {ρ : FEnv} {next i : Nat} {m : BaseOffMap}
    (hm : BaseOffGood ρ next m) {u : Ty} (v : Val u) (hlt : i < next) :
    let e := m.getD i ⟨.var i, .k64 (.var i)⟩
    e.ak.FLt (next + 1) ∧ e.ak.eval (fupd ρ next v) = fupd ρ next v i64 i ∧
    e.idxSelf.FLt (next + 1) ∧ e.idxSelf.eval (fupd ρ next v) = fupd ρ next v i64 i := by
  obtain ⟨hflt, hev, hiflt, hiev⟩ := hm.1 i hlt
  exact ⟨hflt.mono, by rw [MemAddrKey.eval_fupd v hflt, fupd_ne ρ v (Nat.ne_of_lt hlt)]; exact hev,
    hiflt.mono, by rw [IdxKey.eval_fupd v hiflt, fupd_ne ρ v (Nat.ne_of_lt hlt)]; exact hiev⟩
public theorem BaseOffGood.upd_fupd {ρ : FEnv} {next : Nat} {m : BaseOffMap}
    (hm : BaseOffGood ρ next m) {u : Ty} (v : Val u) :
    BaseOffGood (fupd ρ next v) (next + 1) m := by
  refine ⟨fun i hi => ?_, fun i hi => hm.2 i (by omega)⟩
  rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.1 hi) with hlt | rfl
  · exact hm.entry_fupd v hlt
  · simp only [Trie.getD, hm.2 i (Nat.le_refl i), Option.getD_none]
    exact ⟨⟨hi, trivial⟩,
      by simp [MemAddrKey.eval, MemAddrKey.baseEval, MemAddrKey.var, IdxKey.eval, FKey.fev],
      hi, rfl⟩
public theorem BaseOffGood.upd_fupdTup {ρ : FEnv} {next : Nat} {m : BaseOffMap}
    (hm : BaseOffGood ρ next m) :
    {ts : List Ty} → (xs : Tup Val ts) → BaseOffGood (fupdTup ρ next xs) (next + ts.length) m
  | [], () => hm
  | _ :: ts, (x, xs) => by
    simp only [fupdTup, List.length_cons]
    have h1 := (hm.upd_fupd x).upd_fupdTup xs
    rwa [show next + 1 + ts.length = next + (ts.length + 1) by omega] at h1
public theorem BaseOffGood.insert_next {ρ : FEnv} {next : Nat} {m : BaseOffMap}
    (hm : BaseOffGood ρ next m) (v : Val i64) {e : BaseOffEntry}
    (hakFlt : e.ak.FLt (next + 1)) (hakEv : e.ak.eval (fupd ρ next v) = v)
    (hiFlt : e.idxSelf.FLt (next + 1)) (hiEv : e.idxSelf.eval (fupd ρ next v) = v) :
    BaseOffGood (fupd ρ next v) (next + 1) (m.insert next e) :=
  ⟨fun i hi => by
    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.1 hi) with hlt | rfl
    · rw [Trie.getD_insert_ne m e ⟨.var i, .k64 (.var i)⟩ (Nat.ne_of_lt hlt)]
      exact hm.entry_fupd v hlt
    · simp only [Trie.getD_insert_self]
      exact ⟨hakFlt, by rw [fupd_eq]; exact hakEv, hiFlt, by rw [fupd_eq]; exact hiEv⟩,
   fun i hi => by rw [Trie.find?_insert_ne m e (by omega)]; exact hm.2 i (by omega)⟩
public theorem BaseOffGood.insert_old {ρ : FEnv} {next : Nat} {m : BaseOffMap}
    (hm : BaseOffGood ρ next m) (v : Val i64) {e : BaseOffEntry}
    (hakFlt : e.ak.FLt next) (hakEv : e.ak.eval ρ = v)
    (hiFlt : e.idxSelf.FLt next) (hiEv : e.idxSelf.eval ρ = v) :
    BaseOffGood (fupd ρ next v) (next + 1) (m.insert next e) :=
  hm.insert_next v hakFlt.mono ((MemAddrKey.eval_fupd v hakFlt).trans hakEv)
    hiFlt.mono ((IdxKey.eval_fupd v hiFlt).trans hiEv)
namespace MemLoadImpl
public theorem resolveEntry_good {ρ : FEnv} {next : Nat} {m : BaseOffMap}
    (hm : BaseOffGood ρ next m) {k : FKey i64} (hk : k.FLt next) :
    (resolveEntry m k).ak.FLt next ∧ (resolveEntry m k).ak.eval ρ = k.fev ρ ∧
    (resolveEntry m k).idxSelf.FLt next ∧ (resolveEntry m k).idxSelf.eval ρ = k.fev ρ := by
  cases k with
  | var i => exact hm.1 i hk
  | imm _ =>
    dsimp only [resolveEntry]
    refine ⟨⟨trivial, trivial⟩, by simp [MemAddrKey.eval, MemAddrKey.baseEval, MemAddrKey.const,
      IdxKey.eval, FKey.fev], ?_, ?_⟩
    · split <;> trivial
    · split
      · next h => simp [IdxKey.eval, beq_iff_eq.1 h, FKey.fev]
      · rfl
public theorem resolveKey_good {ρ : FEnv} {next : Nat} {m : BaseOffMap}
    (hm : BaseOffGood ρ next m) {k : FKey i64} (hk : k.FLt next) :
    (resolveKey m k).FLt next ∧ (resolveKey m k).eval ρ = k.fev ρ :=
  ⟨(resolveEntry_good hm hk).1, (resolveEntry_good hm hk).2.1⟩
public theorem resolveIdx_good {ρ : FEnv} {next : Nat} {m : BaseOffMap}
    (hm : BaseOffGood ρ next m) {k : FKey i64} (hk : k.FLt next) :
    (resolveIdx m k).FLt next ∧ (resolveIdx m k).eval ρ = k.fev ρ :=
  ⟨(resolveEntry_good hm hk).2.2.1, (resolveEntry_good hm hk).2.2.2⟩
end MemLoadImpl
private theorem bv_add4 (a b c d : BitVec 64) : (a + c) + (b + d) = (a + b) + (c + d) := by
  rw [BitVec.add_assoc a c, BitVec.add_comm c (b + d), BitVec.add_assoc b d c,
    ← BitVec.add_assoc a b (d + c), BitVec.add_comm d c]
private theorem addAddr_off_l {ρ : FEnv} {next : Nat} {ka kb : MemAddrKey} {vx vy : Val i64}
    (hkB : kb.FLt next) (evA : ka.eval ρ = vx) (evB : kb.eval ρ = vy)
    (hc : (fkey64Beq ka.base (.imm 0#64) && ka.scale == 0#64) = true) :
    ({ kb with off := kb.off + ka.off } : MemAddrKey).FLt next ∧
      ({ kb with off := kb.off + ka.off } : MemAddrKey).eval ρ = vx + vy := by
  simp only [Bool.and_eq_true, fkey64Beq_iff_eq, beq_iff_eq] at hc
  have ha : ka.off = vx := by
    simpa [MemAddrKey.eval, MemAddrKey.baseEval, hc.1, hc.2, FKey.fev] using evA
  refine ⟨hkB, ?_⟩; simp only [MemAddrKey.eval, MemAddrKey.baseEval] at evB ⊢
  rw [← BitVec.add_assoc, evB, ha, BitVec.add_comm]
private theorem addAddr_bs_l {ρ : FEnv} {next : Nat} {ka kb : MemAddrKey} {vx vy : Val i64}
    (hkA : ka.FLt next) (hkB : kb.FLt next) (evA : ka.eval ρ = vx) (evB : kb.eval ρ = vy)
    (hc : (ka.scale == 0#64 && fkey64Beq kb.base (.imm 0#64)) = true) :
    ({ base := ka.base, idx := kb.idx, scale := kb.scale,
       off := ka.off + kb.off } : MemAddrKey).FLt next ∧
      ({ base := ka.base, idx := kb.idx, scale := kb.scale,
         off := ka.off + kb.off } : MemAddrKey).eval ρ = vx + vy := by
  simp only [Bool.and_eq_true, fkey64Beq_iff_eq, beq_iff_eq] at hc
  have ha1 : ka.base.fev ρ + ka.off = vx := by
    simpa [MemAddrKey.eval, MemAddrKey.baseEval, hc.1] using evA
  have ha2 : kb.idx.eval ρ * kb.scale + kb.off = vy := by
    simpa [MemAddrKey.eval, MemAddrKey.baseEval, hc.2, FKey.fev] using evB
  refine ⟨⟨hkA.1, hkB.2⟩, ?_⟩; simp only [MemAddrKey.eval, MemAddrKey.baseEval]
  rw [bv_add4, ha1, ha2]
private theorem addAddr_var2 {ρ : FEnv} {next : Nat} {v₁ v₂ : Nat} {k₂ : IdxKey}
    {o₁ o₂ : BitVec 64} {x y : Val i64} (hv : FKey.FLt next (.var v₁ : FKey i64))
    (hkf : k₂.FLt next) (hke : k₂.eval ρ = FKey.fev ρ (.var v₂ : FKey i64))
    (hx : FKey.fev ρ (.var v₁ : FKey i64) + o₁ = x)
    (hy : FKey.fev ρ (.var v₂ : FKey i64) + o₂ = y) :
    ({ base := .var v₁, idx := k₂, scale := 1#64, off := o₁ + o₂ : MemAddrKey }).FLt next ∧
      ({ base := .var v₁, idx := k₂, scale := 1#64,
         off := o₁ + o₂ : MemAddrKey }).eval ρ = x + y :=
  ⟨⟨hv, hkf⟩, by simp only [MemAddrKey.eval, MemAddrKey.baseEval, hke, BitVec.mul_one]
                 rw [bv_add4, hx, hy]⟩
namespace MemLoadImpl
public theorem addAddr_good {ρ : FEnv} {next : Nat} {m : BaseOffMap} (hm : BaseOffGood ρ next m)
    {x y : FKey i64} (hx : x.FLt next) (hy : y.FLt next) {ak : MemAddrKey}
    (h : addAddr m x y = some ak) : ak.FLt next ∧ ak.eval ρ = x.fev ρ + y.fev ρ := by
  obtain ⟨h1Flt, h1Ev⟩ := resolveKey_good hm hx; obtain ⟨h2Flt, h2Ev⟩ := resolveKey_good hm hy
  dsimp only [addAddr] at h
  split at h; · cases h; exact addAddr_off_l h2Flt h1Ev h2Ev ‹_›
  split at h; · cases h; simpa [BitVec.add_comm] using addAddr_off_l h1Flt h2Ev h1Ev ‹_›
  split at h; · cases h; exact addAddr_bs_l h1Flt h2Flt h1Ev h2Ev ‹_›
  split at h; ·
    cases h; have r := addAddr_bs_l h2Flt h1Flt h2Ev h1Ev ‹_›
    exact ⟨r.1, by simpa [BitVec.add_comm (resolveKey m x).off,
      BitVec.add_comm (y.fev ρ)] using r.2⟩
  split at h
  · rename_i c5; simp only [Bool.and_eq_true, beq_iff_eq] at c5
    have ha1 : (resolveKey m x).base.fev ρ + (resolveKey m x).off = x.fev ρ := by
      simpa [MemAddrKey.eval, MemAddrKey.baseEval, c5.1] using h1Ev
    have ha2 : (resolveKey m y).base.fev ρ + (resolveKey m y).off = y.fev ρ := by
      simpa [MemAddrKey.eval, MemAddrKey.baseEval, c5.2] using h2Ev
    cases hb1 : (resolveKey m x).base <;> cases hb2 : (resolveKey m y).base <;>
      rw [hb1, hb2] at h <;> try cases h
    next v₁ v₂ =>
      have hv1 : FKey.FLt next (.var v₁) := hb1 ▸ h1Flt.1
      have hv2 : FKey.FLt next (.var v₂) := hb2 ▸ h2Flt.1
      obtain ⟨hi1Flt, hi1Ev⟩ := resolveIdx_good hm hv1
      obtain ⟨hi2Flt, hi2Ev⟩ := resolveIdx_good hm hv2
      by_cases hlt1 : v₁ < v₂
      · simp only [hlt1, ↓reduceIte, Option.some.injEq] at h; subst h
        exact addAddr_var2 hv1 hi2Flt hi2Ev (hb1 ▸ ha1) (hb2 ▸ ha2)
      · by_cases hlt2 : v₂ < v₁
        · simp only [hlt1, hlt2, ↓reduceIte, Option.some.injEq] at h; subst h
          have r := addAddr_var2 hv2 hi1Flt hi1Ev (hb2 ▸ ha2) (hb1 ▸ ha1)
          exact ⟨r.1, by rw [BitVec.add_comm (resolveKey m x).off, r.2, BitVec.add_comm]⟩
        · simp only [hlt1, hlt2, ↓reduceIte, Option.some.injEq] at h; subst h
          have heqv : v₁ = v₂ := Nat.le_antisymm (Nat.le_of_not_lt hlt2) (Nat.le_of_not_lt hlt1)
          subst heqv; rw [hb1] at ha1; rw [hb2] at ha2; refine ⟨⟨trivial, hi1Flt⟩, ?_⟩
          simp only [MemAddrKey.eval, MemAddrKey.baseEval, hi1Ev]
          rw [show FKey.fev ρ (.imm 0#64 : FKey i64) = 0#64 from rfl, BitVec.zero_add,
            show (2#64 : BitVec 64) = 1#64 + 1#64 from rfl, BitVec.mul_add, BitVec.mul_one,
            bv_add4, ha1, ha2]
  · cases h
public theorem subAddr_good {ρ : FEnv} {next : Nat} {m : BaseOffMap} (hm : BaseOffGood ρ next m)
    {x y : FKey i64} (hx : x.FLt next) (hy : y.FLt next) {ak : MemAddrKey}
    (h : subAddr m x y = some ak) : ak.FLt next ∧ ak.eval ρ = x.fev ρ - y.fev ρ := by
  obtain ⟨h1Flt, h1Ev⟩ := resolveKey_good hm hx; obtain ⟨_, h2Ev⟩ := resolveKey_good hm hy
  dsimp only [subAddr] at h; split at h
  · rename_i c; cases h; simp only [Bool.and_eq_true, fkey64Beq_iff_eq, beq_iff_eq] at c
    have ha2 : (resolveKey m y).off = y.fev ρ := by
      simpa [MemAddrKey.eval, MemAddrKey.baseEval, c.1, c.2, FKey.fev] using h2Ev
    refine ⟨h1Flt, ?_⟩; simp only [MemAddrKey.eval, MemAddrKey.baseEval] at h1Ev ⊢
    rw [BitVec.sub_eq_add_neg, ← BitVec.add_assoc, h1Ev, ha2, ← BitVec.sub_eq_add_neg]
  · cases h
public theorem scaleAddr_good {ρ : FEnv} {next : Nat} {m : BaseOffMap} (hm : BaseOffGood ρ next m)
    {arg : FKey i64} (harg : arg.FLt next) (d : BitVec 64) {ak : MemAddrKey}
    (h : scaleAddr m arg d = some ak) : ak.FLt next ∧ ak.eval ρ = arg.fev ρ * d := by
  obtain ⟨haFlt, haEv⟩ := resolveKey_good hm harg; dsimp only [scaleAddr] at h
  have h0 : FKey.fev ρ (Arg.imm 0#64 : FKey i64) = 0#64 := rfl
  split at h
  · next cd0 => cases h; rw [beq_iff_eq.1 cd0]; exact ⟨⟨trivial, trivial⟩,
      by simp [MemAddrKey.eval, MemAddrKey.baseEval, MemAddrKey.const, IdxKey.eval, FKey.fev]⟩
  split at h
  · next cd1 => cases h; rw [beq_iff_eq.1 cd1]; exact ⟨haFlt, by rw [haEv, BitVec.mul_one]⟩
  split at h
  · next c1 =>
    cases h; simp only [Bool.and_eq_true, fkey64Beq_iff_eq, beq_iff_eq] at c1
    have ha : (resolveKey m arg).off = arg.fev ρ := by
      simpa [MemAddrKey.eval, MemAddrKey.baseEval, c1.1, c1.2, FKey.fev] using haEv
    refine ⟨⟨trivial, trivial⟩, ?_⟩; simp only [MemAddrKey.eval, MemAddrKey.baseEval,
      MemAddrKey.const, IdxKey.eval]; rw [h0, BitVec.zero_mul, BitVec.add_zero, BitVec.zero_add, ha]
  split at h
  · next c2 =>
    cases h; have hb : (resolveKey m arg).base = .imm 0#64 := fkey64Beq_iff_eq.1 c2
    have ha : (resolveKey m arg).idx.eval ρ * (resolveKey m arg).scale +
        (resolveKey m arg).off = arg.fev ρ := by
      simpa [MemAddrKey.eval, MemAddrKey.baseEval, hb, FKey.fev] using haEv
    refine ⟨⟨trivial, haFlt.2⟩, ?_⟩; simp only [MemAddrKey.eval, MemAddrKey.baseEval]
    rw [h0, BitVec.zero_add, ← BitVec.mul_assoc, ← BitVec.add_mul, ha]
  split at h
  · next c3 =>
    cases h; have hs : (resolveKey m arg).scale = 0#64 := beq_iff_eq.1 c3
    have ha : (resolveKey m arg).base.fev ρ + (resolveKey m arg).off = arg.fev ρ := by
      simpa [MemAddrKey.eval, MemAddrKey.baseEval, hs] using haEv
    obtain ⟨hiFlt, hiEv⟩ := resolveIdx_good hm haFlt.1; refine ⟨⟨trivial, hiFlt⟩, ?_⟩
    simp only [MemAddrKey.eval, MemAddrKey.baseEval, hiEv]
    rw [h0, BitVec.zero_add, ← BitVec.add_mul, ha]
  · cases h
end MemLoadImpl
public theorem BaseOffGood.insertAddrOpt {ρ : FEnv} {next : Nat} {m : BaseOffMap}
    (hm : BaseOffGood ρ next m) (v : Val i64) {o : Option MemAddrKey}
    (ho : ∀ ak, o = some ak → ak.FLt next ∧ ak.eval ρ = v) :
    BaseOffGood (fupd ρ next v) (next + 1) (insertAddrOpt next m o) := by
  cases o with
  | none => exact hm.upd_fupd v
  | some ak =>
    obtain ⟨hflt, hev⟩ := ho ak rfl
    exact hm.insert_next v hflt.mono ((MemAddrKey.eval_fupd v hflt).trans hev)
      (Nat.lt_succ_self next) (fupd_eq ρ next v)
private theorem bv64_shiftLeft_eq_mul_twoPow (x d : BitVec 64) :
    x <<< (d.toNat % 64) = x * BitVec.twoPow 64 (d.toNat % 64) := by
  apply BitVec.eq_of_toNat_eq
  have hpow : 2 ^ (d.toNat % 64) < 2 ^ 64 :=
    Nat.pow_lt_pow_right (by omega) (Nat.mod_lt _ (by omega))
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_mul, BitVec.toNat_twoPow, Nat.shiftLeft_eq,
    Nat.mod_eq_of_lt hpow]

/-- Evaluate a tuple of `FKey`s under valuation `ρ`. -/
@[expose] public def tupFev (ρ : FEnv) : {ts : List Ty} → Tup FKey ts → Tup Val ts
  | [], () => () | _ :: _, (a, as) => (a.fev ρ, tupFev ρ as)

/-- Every `FKey` in a tuple has variable levels `< next`. -/
@[expose] public def TupFLt (next : Nat) : {ts : List Ty} → Tup FKey ts → Prop
  | [], () => True | _ :: _, (a, as) => a.FLt next ∧ TupFLt next as
public theorem BaseOffGood.stepBaseOff_same {ρ : FEnv} {next : Nat} {m : BaseOffMap}
    (hm : BaseOffGood ρ next m) {sig ts : List Ty} (code : OpCode sig ts)
    (kargs : Tup FKey sig) (heq : stepBaseOff next m code kargs = m)
    (args₂ : Tup (Arg Val) sig) (P : Tup Val ts → Prop) (hw : code.wp (vals args₂) P) :
    code.wp (vals args₂) (fun xs =>
      P xs ∧ BaseOffGood (fupdTup ρ next xs) (next + ts.length)
        (stepBaseOff next m code kargs)) := by
  rw [heq]; exact OpCode.wp_mono _ _ (fun xs h => ⟨h, hm.upd_fupdTup xs⟩) hw
namespace MemLoadImpl
public theorem stepBaseOff_good (ρ : FEnv) (next : Nat) (m : BaseOffMap)
    (hm : BaseOffGood ρ next m) {sig ts : List Ty} (code : OpCode sig ts)
    (kargs : Tup FKey sig) (hklt : TupFLt next kargs)
    (args₂ : Tup (Arg Val) sig) (hvals : tupFev ρ kargs = vals args₂)
    (P : Tup Val ts → Prop) (hw : code.wp (vals args₂) P) :
    code.wp (vals args₂) (fun xs =>
      P xs ∧ BaseOffGood (fupdTup ρ next xs) (next + ts.length)
        (stepBaseOff next m code kargs)) := by
  by_cases h2 : sig = [i64, i64] ∧ ts = [i64]
  · rcases h2 with ⟨rfl, rfl⟩; rcases kargs with ⟨x, y, ⟨⟩⟩; rcases args₂ with ⟨a₂, b₂, ⟨⟩⟩
    rcases hklt with ⟨hx, hy, _⟩; dsimp only [tupFev, vals] at hvals
    simp only [Prod.mk.injEq] at hvals; rcases hvals with ⟨hxa, hyb, _⟩
    by_cases hadd : code = .add i64
    · subst hadd
      simp only [OpCode.wp_add, Ty.hasFloat, Bool.false_eq_true, ↓reduceIte, lift2, vals] at hw ⊢
      exact ⟨hw, by simpa [stepBaseOff, stepBaseOff2, fupdTup] using (hm.insertAddrOpt _
        fun _ hak => let ⟨h1, h2⟩ := addAddr_good hm hx hy hak; ⟨h1, by rw [h2, hxa, hyb]⟩)⟩
    · by_cases hsub : code = .sub i64
      · subst hsub
        simp only [OpCode.wp_sub, Ty.hasFloat, Bool.false_eq_true, ↓reduceIte, lift2, vals] at hw ⊢
        exact ⟨hw, by simpa [stepBaseOff, stepBaseOff2, fupdTup] using (hm.insertAddrOpt _
          fun _ hak => let ⟨h1, h2⟩ := subAddr_good hm hx hy hak; ⟨h1, by rw [h2, hxa, hyb]⟩)⟩
      · by_cases hmul : code = .mul i64
        · subst hmul
          simp only [OpCode.wp_mul, Ty.hasFloat, Bool.false_eq_true, ↓reduceIte, lift2, vals]
            at hw ⊢
          refine ⟨hw, ?_⟩
          cases y with
          | imm d => simpa [stepBaseOff, stepBaseOff2, fupdTup] using (hm.insertAddrOpt _
              fun _ hak =>
                let ⟨h1, h2⟩ := scaleAddr_good hm hx d hak; ⟨h1, by rw [h2, hxa, ← hyb]; rfl⟩)
          | var _ => cases x with
            | imm d => simpa [stepBaseOff, stepBaseOff2, fupdTup] using (hm.insertAddrOpt _
                fun _ hak => let ⟨h1, h2⟩ := scaleAddr_good hm hy d hak
                  ⟨h1, by rw [h2, hyb, ← hxa]; exact BitVec.mul_comm _ _⟩)
            | var _ => simpa [stepBaseOff, stepBaseOff2, insertAddrOpt, fupdTup] using
                hm.upd_fupd _
        · by_cases hshl : code = .shl i64
          · subst hshl
            simp only [OpCode.wp_shl, Ty.hasFloat, Bool.false_eq_true, ↓reduceIte, lift2, vals]
              at hw ⊢
            refine ⟨hw, ?_⟩
            cases y with
            | imm d => simpa [stepBaseOff, stepBaseOff2, fupdTup] using (hm.insertAddrOpt _
                fun _ hak =>
                  let ⟨h1, h2⟩ := scaleAddr_good hm hx (BitVec.twoPow 64 (d.toNat % 64)) hak
                  ⟨h1, by rw [h2, hxa, bv64_shiftLeft_eq_mul_twoPow, ← hyb]; rfl⟩)
            | var _ => simpa [stepBaseOff, stepBaseOff2, fupdTup] using hm.upd_fupd _
          · exact hm.stepBaseOff_same code _
              (by simp [stepBaseOff, stepBaseOff2, hadd, hsub, hmul, hshl]) (a₂, b₂, ()) P hw
  · by_cases h1 : sig = [i64] ∧ ts = [i64]
    · rcases h1 with ⟨rfl, rfl⟩; rcases kargs with ⟨x, ⟨⟩⟩; rcases args₂ with ⟨a₂, ⟨⟩⟩
      rcases hklt with ⟨hx, _⟩; dsimp only [tupFev, vals] at hvals
      simp only [Prod.mk.injEq] at hvals
      by_cases hcopy : code = .copy i64
      · subst hcopy; obtain ⟨hakFlt, hakEv, hiFlt, hiEv⟩ := resolveEntry_good hm hx
        dsimp only [vals] at hw ⊢; simp only [OpCode.wp_copy, stepBaseOff] at hw ⊢
        exact ⟨hw, hm.insert_old _ hakFlt (hakEv.trans hvals.1) hiFlt (hiEv.trans hvals.1)⟩
      · exact hm.stepBaseOff_same code _ (by simp [stepBaseOff, hcopy]) (a₂, ()) P hw
    · by_cases h32 : sig = [.bits 32] ∧ ts = [i64]
      · rcases h32 with ⟨rfl, rfl⟩; rcases kargs with ⟨x, ⟨⟩⟩; rcases args₂ with ⟨a₂, ⟨⟩⟩
        rcases hklt with ⟨hx, _⟩; dsimp only [tupFev, vals] at hvals
        simp only [Prod.mk.injEq] at hvals
        have insIdx (v : Val i64) (ik : IdxKey) (hif : ik.FLt (next + 1))
            (hie : ik.eval (fupd ρ next v) = v) := hm.insert_next v (e := ⟨.var next, ik⟩)
          ⟨Nat.lt_succ_self next, trivial⟩
          (by simp [MemAddrKey.eval, MemAddrKey.baseEval, MemAddrKey.var,
            IdxKey.eval, FKey.fev, fupd_eq]) hif hie
        by_cases hz : code = .zext 32 64
        · subst hz; dsimp only [vals] at hw ⊢; simp only [OpCode.wp_zext, stepBaseOff] at hw ⊢
          exact ⟨hw.1, hw.2, insIdx _ _ hx.mono
            (by simp [IdxKey.eval, FKey.fev_fupd _ hx, hvals.1])⟩
        · by_cases hsx : code = .sext 32 64
          · subst hsx; dsimp only [vals] at hw ⊢; simp only [OpCode.wp_sext, stepBaseOff] at hw ⊢
            exact ⟨hw.1, hw.2, insIdx _ _ hx.mono
              (by simp [IdxKey.eval, FKey.fev_fupd _ hx, hvals.1])⟩
          · exact hm.stepBaseOff_same code _ (by simp [stepBaseOff, hz, hsx]) (a₂, ()) P hw
      · exact hm.stepBaseOff_same code kargs (by
          dsimp only [stepBaseOff]; split
          · split <;> first | exact absurd ⟨‹_›, ‹_›⟩ h2 | rfl
          · split
            · split <;> first | exact absurd ⟨‹_›, ‹_›⟩ h1 | rfl
            · split <;>
                first | (split <;> first | exact absurd ⟨‹_›, ‹_›⟩ h32 | rfl) | rfl) args₂ P hw
end MemLoadImpl

/-! ## Context invariants (`KGood`, `MGood`), cache invariants, and group summaries -/

/-- `K`-context agreement with valuation `ρ` below `next`. -/
@[expose] public def KGood (ρ : FEnv) (next : Nat) (Gk : Ctx K Val) : Prop :=
  CtxPred (fun t k v => k < next ∧ ρ t k = v) Gk
public theorem KGood.cons {ρ : FEnv} {next : Nat} {Gk : Ctx K Val}
    (hG : KGood ρ next Gk) {t : Ty} (v : Val t) :
    KGood (fupd ρ next v) (next + 1) (⟨t, next, v⟩ :: Gk) :=
  CtxPred.cons ⟨Nat.lt_succ_self _, fupd_eq ρ next v⟩
    (CtxPred.mono (fun ⟨hlt, heq⟩ => ⟨Nat.lt_succ_of_lt hlt,
      (fupd_ne ρ v (Nat.ne_of_lt hlt)).trans heq⟩) hG)
public theorem KGood.upd_all {ρ : FEnv} {next : Nat} {Gk : Ctx K Val}
    (hG : KGood ρ next Gk) {ts : List Ty} (xs : Tup Val ts) :
    KGood (fupdTup ρ next xs) (next + ts.length) Gk :=
  CtxPred.mono (fun ⟨hlt, heq⟩ =>
    ⟨Nat.lt_of_lt_of_le hlt (Nat.le_add_right _ _), (fupdTup_lt ρ xs hlt).trans heq⟩) hG
public theorem KGood.freshTup {ρ : FEnv} {next : Nat} {Gk : Ctx K Val}
    (hG : KGood ρ next Gk) {ts : List Ty} (xs : Tup Val ts) :
    KGood (fupdTup ρ next xs) (next + ts.length) (Tup.zip (Tup.levels ts next) xs ++ Gk) := by
  let rec go (ρ₀ : FEnv) : ∀ (us : List Ty) (ys : Tup Val us) (b : Nat),
      KGood (fupdTup ρ₀ b ys) (b + us.length) (Tup.zip (Tup.levels us b) ys)
    | [], (), _, _ => fun hp => nomatch hp
    | _ :: us, (y, ys), b, p => fun hp => by simp only [Tup.levels, Tup.zip] at hp; cases hp with
      | head => exact ⟨Nat.lt_add_of_pos_right (Nat.succ_pos _), by
          dsimp only [fupdTup]; rw [fupdTup_lt (fupd ρ₀ b y) ys (Nat.lt_succ_self b), fupd_eq]⟩
      | tail _ hp =>
        have ih := go (fupd ρ₀ b y) us ys (b + 1) p hp
        rwa [show b + 1 + us.length = b + (us.length + 1) by omega] at ih
  exact fun p hp => (List.mem_append.1 hp).elim (go ρ ts xs next p) (hG.upd_all xs p)
public theorem ArgRel.k_lt {ρ : FEnv} {next : Nat} {Gk : Ctx K Val} (hG : KGood ρ next Gk)
    {t : Ty} {ak : Arg K t} {a₂ : Arg Val t} (h : ArgRel Gk t ak a₂) : FKey.FLt next ak := by
  cases h with | var hm => exact (hG _ hm).1 | imm _ => trivial
public theorem ArgRel.k_ev {ρ : FEnv} {next : Nat} {Gk : Ctx K Val} (hG : KGood ρ next Gk)
    {t : Ty} {ak : Arg K t} {a₂ : Arg Val t} (h : ArgRel Gk t ak a₂) : FKey.fev ρ ak = a₂.val := by
  cases h with | var hm => exact (hG _ hm).2 | imm _ => rfl
public theorem TRel.k_lt {ρ : FEnv} {next : Nat} {Gk : Ctx K Val} (hG : KGood ρ next Gk) :
    {ts : List Ty} → {aks : Tup FKey ts} → {as₂ : Tup (Arg Val) ts} →
    TRel (ArgRel Gk) aks as₂ → TupFLt next aks
  | [], (), (), .nil => trivial
  | _ :: _, (_, _), (_, _), .cons h hs => ⟨ArgRel.k_lt hG h, TRel.k_lt hG hs⟩
public theorem TRel.k_vals {ρ : FEnv} {next : Nat} {Gk : Ctx K Val} (hG : KGood ρ next Gk) :
    {ts : List Ty} → {aks : Tup FKey ts} → {as₂ : Tup (Arg Val) ts} →
    TRel (ArgRel Gk) aks as₂ → tupFev ρ aks = vals as₂
  | [], (), (), .nil => rfl
  | _ :: _, (_, _), (_, _), .cons h hs => Prod.ext (ArgRel.k_ev hG h) (TRel.k_vals hG hs)

/-! ## Subword `LowView` provenance, `MGood`, and `lookupCache_mem` -/
public theorem IdxKey.fltBool_iff_FLt {next : Nat} :
    {ik : IdxKey} → ik.fltBool next = true ↔ ik.FLt next
  | .none => by simp [IdxKey.fltBool, IdxKey.FLt]
  | .k64 (.var _) | .zext32 (.var _) | .sext32 (.var _) | .k64 (.imm _) | .zext32 (.imm _)
  | .sext32 (.imm _) => by simp [IdxKey.fltBool, IdxKey.FLt, FKey.FLt]
public theorem MemAddrKey.fltBool_iff_FLt {next : Nat} {ak : MemAddrKey} :
    ak.fltBool next = true ↔ ak.FLt next := by
  rcases ak with ⟨base, _, _, _⟩
  cases base <;> simp [MemAddrKey.fltBool, MemAddrKey.FLt, FKey.FLt, IdxKey.fltBool_iff_FLt]

/-- Semantic invariant for optional narrow low-bit provenance on `Val t`. -/
@[expose] public def LowGood (ρ : FEnv) (next : Nat) {t : Ty}
    (lv : Option (LowView Val t)) (v : Val t) : Prop :=
  match lv with
  | none => True
  | some (.bits lw mw lout lkey) =>
    0 < lw ∧ lw = 8 * (Ty.bits lw).bytes ∧ 0 < mw ∧ mw = 8 * (Ty.bits mw).bytes ∧ lw ≤ mw ∧
    lkey.FLt next ∧ lkey.fev ρ = lout.val ∧ (v : BitVec mw).setWidth lw = (lout.val : BitVec lw)
public theorem LowGood.mono {ρ : FEnv} {b₁ b₂ : Nat} (h : b₁ ≤ b₂) {t : Ty} :
    {lv : Option (LowView Val t)} → {v : Val t} → LowGood ρ b₁ lv v → LowGood ρ b₂ lv v
  | none, _, _ => trivial
  | some (.bits _ _ _ _), _, hl =>
    ⟨hl.1, hl.2.1, hl.2.2.1, hl.2.2.2.1, hl.2.2.2.2.1, hl.2.2.2.2.2.1.le h, hl.2.2.2.2.2.2⟩
public theorem LowGood.upd_one {ρ : FEnv} {b : Nat} {u : Ty} (w : Val u) {t : Ty} :
    {lv : Option (LowView Val t)} → {v : Val t} →
    LowGood ρ b lv v → LowGood (fupd ρ b w) (b + 1) lv v
  | none, _, _ => trivial
  | some (.bits _ _ _ _), _, hl =>
    ⟨hl.1, hl.2.1, hl.2.2.1, hl.2.2.2.1, hl.2.2.2.2.1, hl.2.2.2.2.2.1.mono,
      by rw [FKey.fev_fupd w hl.2.2.2.2.2.1]; exact hl.2.2.2.2.2.2.1, hl.2.2.2.2.2.2.2⟩
public theorem LowGood.upd_fupdTup {ρ : FEnv} {b : Nat} {ts : List Ty} (xs : Tup Val ts) {t : Ty} :
    {lv : Option (LowView Val t)} → {v : Val t} →
    LowGood ρ b lv v → LowGood (fupdTup ρ b xs) (b + ts.length) lv v
  | none, _, _ => trivial
  | some (.bits _ _ _ _), _, hl =>
    ⟨hl.1, hl.2.1, hl.2.2.1, hl.2.2.2.1, hl.2.2.2.2.1, hl.2.2.2.2.2.1.add,
      by rw [FKey.fev_fupdTup xs hl.2.2.2.2.2.1]; exact hl.2.2.2.2.2.2.1, hl.2.2.2.2.2.2.2⟩

/-- Base `FCtxGood` portion of `MGood`. -/
@[expose] public def MGoodBase (ρ : FEnv) (next : Nat) (G : Ctx (MVal Val) Val) : Prop :=
  ∀ p ∈ G, p.2.1.out.val = p.2.2 ∧ p.2.1.key.FLt next ∧ p.2.1.key.fev ρ = p.2.2

/-- `MVal`-context agreement with valuation `ρ` below `next`, including `LowGood`. -/
@[expose] public def MGood (ρ : FEnv) (next : Nat) (G : Ctx (MVal Val) Val) : Prop :=
  MGoodBase ρ next G ∧ ∀ p ∈ G, LowGood ρ next p.2.1.low p.2.2
public theorem MGood.cons_fupd {ρ : FEnv} {next : Nat} {G : Ctx (MVal Val) Val}
    (hG : MGood ρ next G) {t : Ty} {mv : MVal Val t} {v : Val t}
    (h1 : mv.out.val = v) (h2 : mv.key.FLt (next + 1)) (h3 : mv.key.fev (fupd ρ next v) = v)
    (h4 : LowGood (fupd ρ next v) (next + 1) mv.low v) :
    MGood (fupd ρ next v) (next + 1) (⟨t, mv, v⟩ :: G) :=
  ⟨FCtxGood.cons ⟨h1, h2, h3⟩ (FCtxGood.fupd v (Nat.le_succ _) (Nat.le_refl _) hG.1),
   fun _ hp => by cases hp with | head => exact h4 | tail _ h => exact (hG.2 _ h).upd_one v⟩
public theorem MGood.cons_fresh {ρ : FEnv} {next : Nat} {G : Ctx (MVal Val) Val}
    (hG : MGood ρ next G) {t : Ty} (v : Val t) :
    MGood (fupd ρ next v) (next + 1) (⟨t, MVal.fresh v next, v⟩ :: G) :=
  hG.cons_fupd rfl (Nat.lt_succ_self _) (fupd_eq ρ next v) trivial
private theorem freshMVals_low_none {ρ : FEnv} :
    ∀ (us : List Ty) (ys : Tup Val us) (b : Nat) (p : (t : Ty) × MVal Val t × Val t),
      p ∈ Tup.zip (freshMVals us ys b) ys → LowGood ρ (b + us.length) p.2.1.low p.2.2
  | [], (), _, _, hp => nomatch hp
  | _ :: us, (_, ys), b, p, hp => by cases hp with
    | head => trivial
    | tail _ hp =>
      have ih := @freshMVals_low_none ρ us ys (b + 1) p hp
      rwa [List.length_cons, show b + (us.length + 1) = b + 1 + us.length by omega]
public theorem MGood.freshMVals {ρ : FEnv} {next : Nat} {G : Ctx (MVal Val) Val}
    (hG : MGood ρ next G) {ts : List Ty} (xs : Tup Val ts) :
    MGood (fupdTup ρ next xs) (next + ts.length) (Tup.zip (freshMVals ts xs next) xs ++ G) :=
  ⟨FCtxGood.freshTup (out := MVal.out) (key := MVal.key)
    (fun _ _ => rfl) (fun _ _ => rfl) xs next hG.1,
   fun p hp => (List.mem_append.1 hp).elim (freshMVals_low_none ts xs next p)
     (fun h => (hG.2 p h).upd_fupdTup xs)⟩
public theorem ArgRel.mout_val {ρ : FEnv} {next : Nat} {G : Ctx (MVal Val) Val}
    (hG : MGood ρ next G) {t : Ty} {a₁ : Arg (MVal Val) t} {a₂ : Arg Val t}
    (h : ArgRel G t a₁ a₂) : a₁.mout.val = a₂.val := by
  have hr := FCtxGood.argRel_val (out := MVal.out) (key := MVal.key) hG.1 h; cases a₁ <;> exact hr
public theorem ArgRel.mkey_lt {ρ : FEnv} {next : Nat} {G : Ctx (MVal Val) Val}
    (hG : MGood ρ next G) {t : Ty} {a₁ : Arg (MVal Val) t} {a₂ : Arg Val t}
    (h : ArgRel G t a₁ a₂) : a₁.mkey.FLt next :=
  by have hr := FCtxGood.argRel_lt (out := MVal.out) (key := MVal.key) hG.1 h; cases a₁ <;> exact hr
public theorem ArgRel.mkey_ev {ρ : FEnv} {next : Nat} {G : Ctx (MVal Val) Val}
    (hG : MGood ρ next G) {t : Ty} {a₁ : Arg (MVal Val) t} {a₂ : Arg Val t}
    (h : ArgRel G t a₁ a₂) : a₁.mkey.fev ρ = a₂.val :=
  by have hr := FCtxGood.argRel_ev (out := MVal.out) (key := MVal.key) hG.1 h; cases a₁ <;> exact hr
public theorem ArgRel.mlow_good {ρ : FEnv} {next : Nat} {G : Ctx (MVal Val) Val}
    (hG : MGood ρ next G) {t : Ty} {a₁ : Arg (MVal Val) t} {a₂ : Arg Val t}
    (h : ArgRel G t a₁ a₂) : LowGood ρ next a₁.mlow a₂.val := by
  cases h with | var hm => exact hG.2 _ hm | imm _ => trivial
public theorem TRel.mout_vals {ρ : FEnv} {next : Nat} {G : Ctx (MVal Val) Val}
    (hG : MGood ρ next G) {ts : List Ty} {as₁ : Tup (Arg (MVal Val)) ts} {as₂ : Tup (Arg Val) ts}
    (h : TRel (ArgRel G) as₁ as₂) : vals (tupMOut as₁) = vals as₂ :=
  FCtxGood.trel_vals (out := MVal.out) (key := MVal.key) (fun _ => Arg.mout)
    (fun a => by cases a <;> rfl) hG.1 h
public theorem TRel.mkey_lt {ρ : FEnv} {next : Nat} {G : Ctx (MVal Val) Val} (hG : MGood ρ next G) :
    {ts : List Ty} → {as₁ : Tup (Arg (MVal Val)) ts} → {as₂ : Tup (Arg Val) ts} →
    TRel (ArgRel G) as₁ as₂ → TupFLt next (tupMKey as₁)
  | [], (), (), .nil => trivial
  | _ :: _, (_, _), (_, _), .cons h hs => ⟨h.mkey_lt hG, TRel.mkey_lt hG hs⟩
public theorem TRel.mkey_vals {ρ : FEnv} {next : Nat} {G : Ctx (MVal Val) Val}
    (hG : MGood ρ next G) :
    {ts : List Ty} → {as₁ : Tup (Arg (MVal Val)) ts} → {as₂ : Tup (Arg Val) ts} →
    TRel (ArgRel G) as₁ as₂ → tupFev ρ (tupMKey as₁) = vals as₂
  | [], (), (), .nil => rfl
  | _ :: _, (_, _), (_, _), .cons h hs => Prod.ext (h.mkey_ev hG) (TRel.mkey_vals hG hs)
private theorem bv_setWidth_signExtend_le {m n : Nat} (h : m ≤ n) (x : BitVec m) :
    (x.signExtend n).setWidth m = x := by
  apply BitVec.eq_of_getElem_eq; intro i hi
  simp [BitVec.getElem_signExtend, hi, Nat.lt_of_lt_of_le hi h]
private theorem extLowView_good {ρ : FEnv} {next : Nat} {G : Ctx (MVal Val) Val}
    (hG : MGood ρ next G) {m n : Nat} {x₁ : Arg (MVal Val) (.bits m)} {x₂ : Arg Val (.bits m)}
    (hx : ArgRel G (.bits m) x₁ x₂) (hmn : m ≤ n) {res : BitVec n}
    (hsw : res.setWidth m = x₂.val) : LowGood ρ next (extLowView m n x₁) res := by
  dsimp only [extLowView]
  by_cases hn : (m ≤ n && 0 < n && n == 8 * (Ty.bits n).bytes) = true
  · simp only [hn, ↓reduceIte]; simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hn
    cases hlow : x₁.mlow with
    | none =>
      dsimp only; by_cases hm : (0 < m && m == 8 * (Ty.bits m).bytes) = true
      · simp only [hm, ↓reduceIte]
        simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hm
        exact ⟨hm.1, hm.2, hn.1.2, hn.2, hmn, hx.mkey_lt hG,
          (hx.mkey_ev hG).trans (hx.mout_val hG).symm, by rw [hsw, hx.mout_val hG]⟩
      · simp only [hm, Bool.false_eq_true, ↓reduceIte]; exact trivial
    | some lv => cases lv with | bits _ _ _ _ =>
      have hlx := ArgRel.mlow_good hG hx; rw [hlow] at hlx
      rcases hlx with ⟨hlw0, hlw8, _, _, hlm, hlt, hev, hbv⟩
      exact ⟨hlw0, hlw8, hn.1.2, hn.2, Nat.le_trans hlm hmn, hlt, hev,
        by rw [← BitVec.setWidth_setWidth_of_le res hlm, hsw, hbv]⟩
  · simp only [hn, Bool.false_eq_true, ↓reduceIte]; exact trivial
namespace MemLoadImpl
public theorem letMVals_good {ρ : FEnv} {next : Nat} {G : Ctx (MVal Val) Val}
    (hG : MGood ρ next G) {sig ts : List Ty} (code : OpCode sig ts)
    {args₁ : Tup (Arg (MVal Val)) sig} {args₂ : Tup (Arg Val) sig}
    (hargs : TRel (ArgRel G) args₁ args₂) {P : Tup Val ts → Prop} (hw : code.wp (vals args₂) P) :
    code.wp (vals args₂) (fun xs =>
      P xs ∧ MGood (fupdTup ρ next xs) (next + ts.length)
        (Tup.zip (letMVals ts xs next code args₁) xs ++ G)) := by
  cases ts with
  | nil => exact OpCode.wp_mono _ _ (fun xs h => ⟨h, by cases xs; exact hG⟩) hw
  | cons _ ts' => cases ts' with
    | cons _ _ => exact OpCode.wp_mono _ _ (fun xs h => ⟨h, hG.freshMVals xs⟩) hw
    | nil => cases code with
      | copy _ =>
        rcases args₁ with ⟨x₁, ⟨⟩⟩; rcases args₂ with ⟨x₂, ⟨⟩⟩; cases hargs; next hx _ =>
        dsimp only [vals] at hw ⊢; simp only [OpCode.wp_copy] at hw ⊢
        exact ⟨hw, hG.cons_fupd rfl (Nat.lt_succ_self _) (fupd_eq _ _ _)
          ((ArgRel.mlow_good hG hx).upd_one _)⟩
      | zext m n =>
        rcases args₁ with ⟨x₁, ⟨⟩⟩; rcases args₂ with ⟨x₂, ⟨⟩⟩; cases hargs; next hx _ =>
        dsimp only [vals] at hw ⊢; simp only [OpCode.wp_zext] at hw ⊢
        refine ⟨hw.1, hw.2, hG.cons_fupd rfl (Nat.lt_succ_self _) (fupd_eq _ _ _)
          ((extLowView_good hG hx hw.1 (by
            apply BitVec.eq_of_getElem_eq; intro i hi
            simp [BitVec.getElem_setWidth, hi, Nat.lt_of_lt_of_le hi hw.1])).upd_one _)⟩
      | sext m n =>
        rcases args₁ with ⟨x₁, ⟨⟩⟩; rcases args₂ with ⟨x₂, ⟨⟩⟩; cases hargs; next hx _ =>
        dsimp only [vals] at hw ⊢; simp only [OpCode.wp_sext] at hw ⊢
        refine ⟨hw.1, hw.2, hG.cons_fupd rfl (Nat.lt_succ_self _) (fupd_eq _ _ _)
          ((extLowView_good hG hx hw.1 (bv_setWidth_signExtend_le hw.1 x₂.val)).upd_one _)⟩
      | _ => exact OpCode.wp_mono _ _ (fun ⟨_, ⟨⟩⟩ h =>
          ⟨h, hG.cons_fupd rfl (Nat.lt_succ_self _) (fupd_eq _ _ _) trivial⟩) hw


public theorem memLoadSweep_load' {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (next : Nat) (baseOff : BaseOffMap) (cache : List (CacheEntry V)) (mst : MemSumTree)
    (t : Ty) (a : Arg (MVal V) i64) (k : MVal V t → Expr (MVal V) L rs) :
    memLoadSweep next baseOff cache mst (.load t a k) =
      let sc := applySeed cache mst; let kt := mstNode1 sc.2
      match lookupCache (resolveKey baseOff a.mkey) t sc.1 with
      | some cached => memLoadSweep (next + 1) baseOff sc.1 kt (k cached)
      | none => .load t a.mout fun v =>
          memLoadSweep (next + 1) baseOff
            (⟨resolveKey baseOff a.mkey, t, .var v, .var next, none⟩ :: sc.1)
            kt (k (MVal.fresh v next)) := by
  delta memLoadSweep; dsimp only [Expr.brecOn, Expr.rec, memLoadSweep._f]
  cases lookupCache (resolveKey baseOff a.mkey) t (applySeed cache mst).1 <;> rfl
end MemLoadImpl

end LeanQbe.T
