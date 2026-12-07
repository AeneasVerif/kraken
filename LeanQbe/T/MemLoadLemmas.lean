module

public import LeanQbe.T.MemLoad
public import LeanQbe.T.OptUtilLemmas
import LeanQbe.T.OpsLemmas
import LeanQbe.T.PassEnvKit
import LeanQbe.T.PassFlatKit

/-!
# Correctness of `MemLoad` and `AssumeElim`

* `spanDisjoint_sound`: `BitVec 64` offset-interval disjointness cancels common `base + idx * scale`
  even across wraparound, connecting to `OpsLemmas.loadVal_storeMem_disjoint`.
* `stepBaseOff_good`: symbolic `(base, idx, scale, off)` tracking preserves `BaseOffGood` across
  `add i64`, `sub i64`, `mul i64`, `shl i64`, `copy i64`, `zext 32 64`, `sext 32 64`, and all other
  opcodes.
* `memLoad_wp`, `memLoad_wf`, `Func.memLoad_wf`, `Func.memLoad_spec`: soundness and
  well-formedness of indexed lexical load CSE, store-to-load forwarding, and acyclic/cyclic group
  kill-set preservation.
* `assumeElim_wp`, `assumeElim_wf`, `Func.assumeElim_wf`, `Func.assumeElim_spec`: soundness and
  well-formedness of `.jnz c t .hlt → t` and `.jnz c .hlt e → e`.
-/

set_option autoImplicit false

namespace LeanQbe.T

open PassFlatKit (DiagCtx)

/-! ## Key equality, disjointness, `BaseOffGood`, and `stepBaseOff_good` -/
theorem fkey64Beq_iff_eq : {a b : FKey i64} → fkey64Beq a b = true ↔ a = b
  | a, b => by cases a <;> cases b <;> simp [fkey64Beq]
theorem fkey32Beq_iff_eq : {a b : FKey (.bits 32)} → fkey32Beq a b = true ↔ a = b
  | a, b => by cases a <;> cases b <;> simp [fkey32Beq]
theorem idxKeyBeq_iff_eq : {a b : IdxKey} → idxKeyBeq a b = true ↔ a = b
  | a, b => by cases a <;> cases b <;> simp [idxKeyBeq, fkey64Beq_iff_eq, fkey32Beq_iff_eq]
theorem MemAddrKey.sameBase_iff {a b : MemAddrKey} :
    a.sameBase b = true ↔ a.base = b.base ∧ a.idx = b.idx ∧ a.scale = b.scale := by
  simp only [MemAddrKey.sameBase, Bool.and_eq_true, fkey64Beq_iff_eq, idxKeyBeq_iff_eq,
    beq_iff_eq, and_assoc]
theorem MemAddrKey.beq_iff {a b : MemAddrKey} : a.beq b = true ↔ a = b := by
  cases a; cases b
  simp only [MemAddrKey.beq, Bool.and_eq_true, MemAddrKey.sameBase_iff, beq_iff_eq,
    MemAddrKey.mk.injEq, and_assoc]
theorem spanDisjoint_sound {off₁ : BitVec 64} {bytes₁ : Nat} {off₂ : BitVec 64} {bytes₂ : Nat}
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

/-- Evaluation of an `IdxKey` under valuation `ρ`. -/
public def IdxKey.eval (ρ : FEnv) : IdxKey → BitVec 64
  | .none => 0#64 | .k64 k => k.fev ρ
  | .zext32 k => (k.fev ρ).setWidth 64 | .sext32 k => (k.fev ρ).signExtend 64
/-- All variable levels inside an `IdxKey` are `< next`. -/
public def IdxKey.FLt (next : Nat) : IdxKey → Prop
  | .none => True | .k64 k => k.FLt next | .zext32 k => k.FLt next | .sext32 k => k.FLt next
theorem IdxKey.FLt.le {b₁ b₂ : Nat} (h : b₁ ≤ b₂) : ∀ {ik : IdxKey}, ik.FLt b₁ → ik.FLt b₂
  | .none, _ => trivial | .k64 _, hk | .zext32 _, hk | .sext32 _, hk => FKey.FLt.le h hk
theorem IdxKey.FLt.mono {b : Nat} {ik : IdxKey} (h : ik.FLt b) : ik.FLt (b + 1) :=
  h.le (Nat.le_succ b)
theorem IdxKey.FLt.add {b k : Nat} {ik : IdxKey} (h : ik.FLt b) : ik.FLt (b + k) :=
  h.le (Nat.le_add_right b k)
private theorem IdxKey.eval_congr {ρ₁ ρ₂ : FEnv} {b : Nat}
    (h : ∀ {u} {k : FKey u}, k.FLt b → k.fev ρ₁ = k.fev ρ₂) :
    {ik : IdxKey} → ik.FLt b → ik.eval ρ₁ = ik.eval ρ₂
  | .none, _ => rfl | .k64 _, hk => h hk
  | .zext32 _, hk => congrArg (BitVec.setWidth 64) (h hk)
  | .sext32 _, hk => congrArg (BitVec.signExtend 64) (h hk)
theorem IdxKey.eval_fupd {ρ : FEnv} {b : Nat} {u : Ty} (v : Val u) :
    {ik : IdxKey} → ik.FLt b → ik.eval (fupd ρ b v) = ik.eval ρ :=
  fun h => IdxKey.eval_congr (fun hk => FKey.fev_fupd v hk) h
theorem IdxKey.eval_fupdTup {ρ : FEnv} {b : Nat} {ts : List Ty} (xs : Tup Val ts) :
    {ik : IdxKey} → ik.FLt b → ik.eval (fupdTup ρ b xs) = ik.eval ρ :=
  fun h => IdxKey.eval_congr (fun hk => FKey.fev_fupdTup xs hk) h
/-- Base part `base + idx * scale` of an `MemAddrKey` under valuation `ρ`. -/
public def MemAddrKey.baseEval (ρ : FEnv) (ak : MemAddrKey) : BitVec 64 :=
  ak.base.fev ρ + ak.idx.eval ρ * ak.scale
/-- Full `BitVec 64` evaluation `base + idx * scale + off` of an `MemAddrKey`. -/
public def MemAddrKey.eval (ρ : FEnv) (ak : MemAddrKey) : BitVec 64 := ak.baseEval ρ + ak.off
/-- Variable-level bound for `MemAddrKey`. -/
public def MemAddrKey.FLt (next : Nat) (ak : MemAddrKey) : Prop :=
  ak.base.FLt next ∧ ak.idx.FLt next
theorem MemAddrKey.FLt.le {b₁ b₂ : Nat} (h : b₁ ≤ b₂) {ak : MemAddrKey} (hk : ak.FLt b₁) :
    ak.FLt b₂ := ⟨hk.1.le h, hk.2.le h⟩
theorem MemAddrKey.FLt.mono {b : Nat} {ak : MemAddrKey} (h : ak.FLt b) : ak.FLt (b + 1) :=
  h.le (Nat.le_succ b)
theorem MemAddrKey.FLt.add {b k : Nat} {ak : MemAddrKey} (h : ak.FLt b) : ak.FLt (b + k) :=
  h.le (Nat.le_add_right b k)
theorem MemAddrKey.eval_fupd {ρ : FEnv} {b : Nat} {u : Ty} (v : Val u) {ak : MemAddrKey}
    (h : ak.FLt b) : ak.eval (fupd ρ b v) = ak.eval ρ := by
  simp only [MemAddrKey.eval, MemAddrKey.baseEval, FKey.fev_fupd v h.1, IdxKey.eval_fupd v h.2]
theorem MemAddrKey.eval_fupdTup {ρ : FEnv} {b : Nat} {ts : List Ty} (xs : Tup Val ts)
    {ak : MemAddrKey} (h : ak.FLt b) : ak.eval (fupdTup ρ b xs) = ak.eval ρ := by
  simp only [MemAddrKey.eval, MemAddrKey.baseEval, FKey.fev_fupdTup xs h.1,
    IdxKey.eval_fupdTup xs h.2]
theorem MemAddrKey.baseEval_eq_of_sameBase (ρ : FEnv) {a b : MemAddrKey}
    (h : a.sameBase b = true) : a.baseEval ρ = b.baseEval ρ := by
  obtain ⟨h1, h2, h3⟩ := MemAddrKey.sameBase_iff.1 h; simp only [MemAddrKey.baseEval, h1, h2, h3]
/-- Symbolic address map agrees with valuation `ρ` below `next` and is empty above. -/
public def BaseOffGood (ρ : FEnv) (next : Nat) (m : BaseOffMap) : Prop :=
  (∀ i < next, let e := m.getD i ⟨.var i, .k64 (.var i)⟩
    e.ak.FLt next ∧ e.ak.eval ρ = ρ i64 i ∧ e.idxSelf.FLt next ∧ e.idxSelf.eval ρ = ρ i64 i) ∧
  (∀ i ≥ next, m.find? i = none)
theorem BaseOffGood.empty (ρ : FEnv) (next : Nat) : BaseOffGood ρ next .empty :=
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
theorem BaseOffGood.upd_fupd {ρ : FEnv} {next : Nat} {m : BaseOffMap}
    (hm : BaseOffGood ρ next m) {u : Ty} (v : Val u) :
    BaseOffGood (fupd ρ next v) (next + 1) m := by
  refine ⟨fun i hi => ?_, fun i hi => hm.2 i (by omega)⟩
  rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.1 hi) with hlt | rfl
  · exact hm.entry_fupd v hlt
  · simp only [Trie.getD, hm.2 i (Nat.le_refl i), Option.getD_none]
    exact ⟨⟨hi, trivial⟩,
      by simp [MemAddrKey.eval, MemAddrKey.baseEval, MemAddrKey.var, IdxKey.eval, FKey.fev],
      hi, rfl⟩
theorem BaseOffGood.upd_fupdTup {ρ : FEnv} {next : Nat} {m : BaseOffMap}
    (hm : BaseOffGood ρ next m) :
    {ts : List Ty} → (xs : Tup Val ts) → BaseOffGood (fupdTup ρ next xs) (next + ts.length) m
  | [], () => hm
  | _ :: ts, (x, xs) => by
    simp only [fupdTup, List.length_cons]
    have h1 := (hm.upd_fupd x).upd_fupdTup xs
    rwa [show next + 1 + ts.length = next + (ts.length + 1) by omega] at h1
theorem BaseOffGood.insert_next {ρ : FEnv} {next : Nat} {m : BaseOffMap}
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
theorem BaseOffGood.insert_old {ρ : FEnv} {next : Nat} {m : BaseOffMap}
    (hm : BaseOffGood ρ next m) (v : Val i64) {e : BaseOffEntry}
    (hakFlt : e.ak.FLt next) (hakEv : e.ak.eval ρ = v)
    (hiFlt : e.idxSelf.FLt next) (hiEv : e.idxSelf.eval ρ = v) :
    BaseOffGood (fupd ρ next v) (next + 1) (m.insert next e) :=
  hm.insert_next v hakFlt.mono ((MemAddrKey.eval_fupd v hakFlt).trans hakEv)
    hiFlt.mono ((IdxKey.eval_fupd v hiFlt).trans hiEv)
theorem resolveEntry_good {ρ : FEnv} {next : Nat} {m : BaseOffMap}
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
theorem resolveKey_good {ρ : FEnv} {next : Nat} {m : BaseOffMap}
    (hm : BaseOffGood ρ next m) {k : FKey i64} (hk : k.FLt next) :
    (resolveKey m k).FLt next ∧ (resolveKey m k).eval ρ = k.fev ρ :=
  ⟨(resolveEntry_good hm hk).1, (resolveEntry_good hm hk).2.1⟩
theorem resolveIdx_good {ρ : FEnv} {next : Nat} {m : BaseOffMap}
    (hm : BaseOffGood ρ next m) {k : FKey i64} (hk : k.FLt next) :
    (resolveIdx m k).FLt next ∧ (resolveIdx m k).eval ρ = k.fev ρ :=
  ⟨(resolveEntry_good hm hk).2.2.1, (resolveEntry_good hm hk).2.2.2⟩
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
theorem addAddr_good {ρ : FEnv} {next : Nat} {m : BaseOffMap} (hm : BaseOffGood ρ next m)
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
theorem subAddr_good {ρ : FEnv} {next : Nat} {m : BaseOffMap} (hm : BaseOffGood ρ next m)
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
theorem scaleAddr_good {ρ : FEnv} {next : Nat} {m : BaseOffMap} (hm : BaseOffGood ρ next m)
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
theorem BaseOffGood.insertAddrOpt {ρ : FEnv} {next : Nat} {m : BaseOffMap}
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
def tupFev (ρ : FEnv) : {ts : List Ty} → Tup FKey ts → Tup Val ts
  | [], () => () | _ :: _, (a, as) => (a.fev ρ, tupFev ρ as)

/-- Every `FKey` in a tuple has variable levels `< next`. -/
def TupFLt (next : Nat) : {ts : List Ty} → Tup FKey ts → Prop
  | [], () => True | _ :: _, (a, as) => a.FLt next ∧ TupFLt next as
theorem BaseOffGood.stepBaseOff_same {ρ : FEnv} {next : Nat} {m : BaseOffMap}
    (hm : BaseOffGood ρ next m) {sig ts : List Ty} (code : OpCode sig ts)
    (kargs : Tup FKey sig) (heq : stepBaseOff next m code kargs = m)
    (args₂ : Tup (Arg Val) sig) (P : Tup Val ts → Prop) (hw : code.wp (vals args₂) P) :
    code.wp (vals args₂) (fun xs =>
      P xs ∧ BaseOffGood (fupdTup ρ next xs) (next + ts.length)
        (stepBaseOff next m code kargs)) := by
  rw [heq]; exact OpCode.wp_mono _ _ (fun xs h => ⟨h, hm.upd_fupdTup xs⟩) hw
theorem stepBaseOff_good (ρ : FEnv) (next : Nat) (m : BaseOffMap)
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

/-! ## Context invariants (`KGood`, `MGood`), cache invariants, and group summaries -/

/-- `K`-context agreement with valuation `ρ` below `next`. -/
public def KGood (ρ : FEnv) (next : Nat) (Gk : Ctx K Val) : Prop :=
  CtxPred (fun t k v => k < next ∧ ρ t k = v) Gk
theorem KGood.cons {ρ : FEnv} {next : Nat} {Gk : Ctx K Val}
    (hG : KGood ρ next Gk) {t : Ty} (v : Val t) :
    KGood (fupd ρ next v) (next + 1) (⟨t, next, v⟩ :: Gk) :=
  CtxPred.cons ⟨Nat.lt_succ_self _, fupd_eq ρ next v⟩
    (CtxPred.mono (fun ⟨hlt, heq⟩ => ⟨Nat.lt_succ_of_lt hlt,
      (fupd_ne ρ v (Nat.ne_of_lt hlt)).trans heq⟩) hG)
theorem KGood.upd_all {ρ : FEnv} {next : Nat} {Gk : Ctx K Val}
    (hG : KGood ρ next Gk) {ts : List Ty} (xs : Tup Val ts) :
    KGood (fupdTup ρ next xs) (next + ts.length) Gk :=
  CtxPred.mono (fun ⟨hlt, heq⟩ =>
    ⟨Nat.lt_of_lt_of_le hlt (Nat.le_add_right _ _), (fupdTup_lt ρ xs hlt).trans heq⟩) hG
theorem KGood.freshTup {ρ : FEnv} {next : Nat} {Gk : Ctx K Val}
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
theorem ArgRel.k_lt {ρ : FEnv} {next : Nat} {Gk : Ctx K Val} (hG : KGood ρ next Gk)
    {t : Ty} {ak : Arg K t} {a₂ : Arg Val t} (h : ArgRel Gk t ak a₂) : FKey.FLt next ak := by
  cases h with | var hm => exact (hG _ hm).1 | imm _ => trivial
theorem ArgRel.k_ev {ρ : FEnv} {next : Nat} {Gk : Ctx K Val} (hG : KGood ρ next Gk)
    {t : Ty} {ak : Arg K t} {a₂ : Arg Val t} (h : ArgRel Gk t ak a₂) : FKey.fev ρ ak = a₂.val := by
  cases h with | var hm => exact (hG _ hm).2 | imm _ => rfl
theorem TRel.k_lt {ρ : FEnv} {next : Nat} {Gk : Ctx K Val} (hG : KGood ρ next Gk) :
    {ts : List Ty} → {aks : Tup FKey ts} → {as₂ : Tup (Arg Val) ts} →
    TRel (ArgRel Gk) aks as₂ → TupFLt next aks
  | [], (), (), .nil => trivial
  | _ :: _, (_, _), (_, _), .cons h hs => ⟨ArgRel.k_lt hG h, TRel.k_lt hG hs⟩
theorem TRel.k_vals {ρ : FEnv} {next : Nat} {Gk : Ctx K Val} (hG : KGood ρ next Gk) :
    {ts : List Ty} → {aks : Tup FKey ts} → {as₂ : Tup (Arg Val) ts} →
    TRel (ArgRel Gk) aks as₂ → tupFev ρ aks = vals as₂
  | [], (), (), .nil => rfl
  | _ :: _, (_, _), (_, _), .cons h hs => Prod.ext (ArgRel.k_ev hG h) (TRel.k_vals hG hs)

/-- True iff `mst` does not have `.blockSeed` at root. -/
def MemSumTree.noSeed : MemSumTree → Bool | .blockSeed _ _ _ => false | _ => true
theorem applySeed_of_noSeed {V : Ty → Type} (c : List (CacheEntry V)) {t : MemSumTree}
    (ht : t.noSeed = true) : applySeed c t = (c, t) := by
  cases t <;> simp_all [MemSumTree.noSeed, applySeed]
theorem mstBody_of_noSeed {t : MemSumTree} (ht : t.noSeed = true) : mstBody t = t := by
  cases t <;> simp_all [MemSumTree.noSeed, mstBody]
theorem memLoadSweep_blockSeed {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (next : Nat) (baseOff : BaseOffMap) (cache : List (CacheEntry V))
    (pre : MemSummary) (extra : List SymImmEntry) (body : MemSumTree)
    (hns : body.noSeed = true) (e : Expr (MVal V) L rs) :
    memLoadSweep next baseOff cache (.blockSeed pre extra body) e =
      memLoadSweep next baseOff (seedImmCache extra (filterCacheSummary pre cache)) body e := by
  cases body with
  | blockSeed _ _ _ => cases hns
  | _ =>
    cases e with
    | load => delta memLoadSweep; dsimp only [Expr.brecOn, Expr.rec, memLoadSweep._f, applySeed]
    | jump | ret | exit | hlt => rfl
    | _ => dsimp only [memLoadSweep, applySeed, mstBody]

/-! ## Subword `LowView` provenance, `MGood`, and `lookupCache_mem` -/
theorem IdxKey.fltBool_iff_FLt {next : Nat} : {ik : IdxKey} → ik.fltBool next = true ↔ ik.FLt next
  | .none => by simp [IdxKey.fltBool, IdxKey.FLt]
  | .k64 (.var _) | .zext32 (.var _) | .sext32 (.var _) | .k64 (.imm _) | .zext32 (.imm _)
  | .sext32 (.imm _) => by simp [IdxKey.fltBool, IdxKey.FLt, FKey.FLt]
theorem MemAddrKey.fltBool_iff_FLt {next : Nat} {ak : MemAddrKey} :
    ak.fltBool next = true ↔ ak.FLt next := by
  rcases ak with ⟨base, _, _, _⟩
  cases base <;> simp [MemAddrKey.fltBool, MemAddrKey.FLt, FKey.FLt, IdxKey.fltBool_iff_FLt]

/-- Semantic invariant for optional narrow low-bit provenance on `Val t`. -/
public def LowGood (ρ : FEnv) (next : Nat) {t : Ty} (lv : Option (LowView Val t)) (v : Val t) :
    Prop :=
  match lv with
  | none => True
  | some (.bits lw mw lout lkey) =>
    0 < lw ∧ lw = 8 * (Ty.bits lw).bytes ∧ 0 < mw ∧ mw = 8 * (Ty.bits mw).bytes ∧ lw ≤ mw ∧
    lkey.FLt next ∧ lkey.fev ρ = lout.val ∧ (v : BitVec mw).setWidth lw = (lout.val : BitVec lw)
theorem LowGood.mono {ρ : FEnv} {b₁ b₂ : Nat} (h : b₁ ≤ b₂) {t : Ty} :
    {lv : Option (LowView Val t)} → {v : Val t} → LowGood ρ b₁ lv v → LowGood ρ b₂ lv v
  | none, _, _ => trivial
  | some (.bits _ _ _ _), _, hl =>
    ⟨hl.1, hl.2.1, hl.2.2.1, hl.2.2.2.1, hl.2.2.2.2.1, hl.2.2.2.2.2.1.le h, hl.2.2.2.2.2.2⟩
theorem LowGood.upd_one {ρ : FEnv} {b : Nat} {u : Ty} (w : Val u) {t : Ty} :
    {lv : Option (LowView Val t)} → {v : Val t} →
    LowGood ρ b lv v → LowGood (fupd ρ b w) (b + 1) lv v
  | none, _, _ => trivial
  | some (.bits _ _ _ _), _, hl =>
    ⟨hl.1, hl.2.1, hl.2.2.1, hl.2.2.2.1, hl.2.2.2.2.1, hl.2.2.2.2.2.1.mono,
      by rw [FKey.fev_fupd w hl.2.2.2.2.2.1]; exact hl.2.2.2.2.2.2.1, hl.2.2.2.2.2.2.2⟩
theorem LowGood.upd_fupdTup {ρ : FEnv} {b : Nat} {ts : List Ty} (xs : Tup Val ts) {t : Ty} :
    {lv : Option (LowView Val t)} → {v : Val t} →
    LowGood ρ b lv v → LowGood (fupdTup ρ b xs) (b + ts.length) lv v
  | none, _, _ => trivial
  | some (.bits _ _ _ _), _, hl =>
    ⟨hl.1, hl.2.1, hl.2.2.1, hl.2.2.2.1, hl.2.2.2.2.1, hl.2.2.2.2.2.1.add,
      by rw [FKey.fev_fupdTup xs hl.2.2.2.2.2.1]; exact hl.2.2.2.2.2.2.1, hl.2.2.2.2.2.2.2⟩

/-- Base `FCtxGood` portion of `MGood`. -/
public def MGoodBase (ρ : FEnv) (next : Nat) (G : Ctx (MVal Val) Val) : Prop :=
  ∀ p ∈ G, p.2.1.out.val = p.2.2 ∧ p.2.1.key.FLt next ∧ p.2.1.key.fev ρ = p.2.2

/-- `MVal`-context agreement with valuation `ρ` below `next`, including `LowGood`. -/
public def MGood (ρ : FEnv) (next : Nat) (G : Ctx (MVal Val) Val) : Prop :=
  MGoodBase ρ next G ∧ ∀ p ∈ G, LowGood ρ next p.2.1.low p.2.2
theorem MGood.cons_fupd {ρ : FEnv} {next : Nat} {G : Ctx (MVal Val) Val}
    (hG : MGood ρ next G) {t : Ty} {mv : MVal Val t} {v : Val t}
    (h1 : mv.out.val = v) (h2 : mv.key.FLt (next + 1)) (h3 : mv.key.fev (fupd ρ next v) = v)
    (h4 : LowGood (fupd ρ next v) (next + 1) mv.low v) :
    MGood (fupd ρ next v) (next + 1) (⟨t, mv, v⟩ :: G) :=
  ⟨FCtxGood.cons ⟨h1, h2, h3⟩ (FCtxGood.fupd v (Nat.le_succ _) (Nat.le_refl _) hG.1),
   fun _ hp => by cases hp with | head => exact h4 | tail _ h => exact (hG.2 _ h).upd_one v⟩
theorem MGood.cons_fresh {ρ : FEnv} {next : Nat} {G : Ctx (MVal Val) Val}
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
theorem MGood.freshMVals {ρ : FEnv} {next : Nat} {G : Ctx (MVal Val) Val}
    (hG : MGood ρ next G) {ts : List Ty} (xs : Tup Val ts) :
    MGood (fupdTup ρ next xs) (next + ts.length) (Tup.zip (freshMVals ts xs next) xs ++ G) :=
  ⟨FCtxGood.freshTup (out := MVal.out) (key := MVal.key)
    (fun _ _ => rfl) (fun _ _ => rfl) xs next hG.1,
   fun p hp => (List.mem_append.1 hp).elim (freshMVals_low_none ts xs next p)
     (fun h => (hG.2 p h).upd_fupdTup xs)⟩
theorem ArgRel.mout_val {ρ : FEnv} {next : Nat} {G : Ctx (MVal Val) Val}
    (hG : MGood ρ next G) {t : Ty} {a₁ : Arg (MVal Val) t} {a₂ : Arg Val t}
    (h : ArgRel G t a₁ a₂) : a₁.mout.val = a₂.val := by
  have hr := FCtxGood.argRel_val (out := MVal.out) (key := MVal.key) hG.1 h; cases a₁ <;> exact hr
theorem ArgRel.mkey_lt {ρ : FEnv} {next : Nat} {G : Ctx (MVal Val) Val}
    (hG : MGood ρ next G) {t : Ty} {a₁ : Arg (MVal Val) t} {a₂ : Arg Val t}
    (h : ArgRel G t a₁ a₂) : a₁.mkey.FLt next :=
  by have hr := FCtxGood.argRel_lt (out := MVal.out) (key := MVal.key) hG.1 h; cases a₁ <;> exact hr
theorem ArgRel.mkey_ev {ρ : FEnv} {next : Nat} {G : Ctx (MVal Val) Val}
    (hG : MGood ρ next G) {t : Ty} {a₁ : Arg (MVal Val) t} {a₂ : Arg Val t}
    (h : ArgRel G t a₁ a₂) : a₁.mkey.fev ρ = a₂.val :=
  by have hr := FCtxGood.argRel_ev (out := MVal.out) (key := MVal.key) hG.1 h; cases a₁ <;> exact hr
theorem ArgRel.mlow_good {ρ : FEnv} {next : Nat} {G : Ctx (MVal Val) Val}
    (hG : MGood ρ next G) {t : Ty} {a₁ : Arg (MVal Val) t} {a₂ : Arg Val t}
    (h : ArgRel G t a₁ a₂) : LowGood ρ next a₁.mlow a₂.val := by
  cases h with | var hm => exact hG.2 _ hm | imm _ => trivial
theorem TRel.mout_vals {ρ : FEnv} {next : Nat} {G : Ctx (MVal Val) Val}
    (hG : MGood ρ next G) {ts : List Ty} {as₁ : Tup (Arg (MVal Val)) ts} {as₂ : Tup (Arg Val) ts}
    (h : TRel (ArgRel G) as₁ as₂) : vals (tupMOut as₁) = vals as₂ :=
  FCtxGood.trel_vals (out := MVal.out) (key := MVal.key) (fun _ => Arg.mout)
    (fun a => by cases a <;> rfl) hG.1 h
theorem TRel.mkey_lt {ρ : FEnv} {next : Nat} {G : Ctx (MVal Val) Val} (hG : MGood ρ next G) :
    {ts : List Ty} → {as₁ : Tup (Arg (MVal Val)) ts} → {as₂ : Tup (Arg Val) ts} →
    TRel (ArgRel G) as₁ as₂ → TupFLt next (tupMKey as₁)
  | [], (), (), .nil => trivial
  | _ :: _, (_, _), (_, _), .cons h hs => ⟨h.mkey_lt hG, TRel.mkey_lt hG hs⟩
theorem TRel.mkey_vals {ρ : FEnv} {next : Nat} {G : Ctx (MVal Val) Val} (hG : MGood ρ next G) :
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
theorem letMVals_good {ρ : FEnv} {next : Nat} {G : Ctx (MVal Val) Val}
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

/-- Semantic agreement of a dominating cache entry with valuation `ρ` and memory `m`. -/
public def MemEntryGood (ρ : FEnv) (next : Nat) (e : CacheEntry Val) (m : Mem 64) : Prop :=
  e.ak.FLt next ∧ e.valKey.FLt next ∧ e.valKey.fev ρ = e.val.val ∧
    loadVal m e.ty (e.ak.eval ρ) = some e.val.val ∧ LowGood ρ next e.low e.val.val
/-- Dominating cache invariant: every cached entry agrees with `ρ` and `m`. -/
public def MemCacheGood (ρ : FEnv) (next : Nat) (cache : List (CacheEntry Val))
    (m : Mem 64) : Prop :=
  ∀ e ∈ cache, MemEntryGood ρ next e m
/-- Static invariant entry captured at `.group` entry (`addr` is fixed across inner binders). -/
public structure InvEntry : Type where
  ak : MemAddrKey
  addr : BitVec 64
  ty : Ty
  val : Val ty
/-- Memory-only agreement for group invariant entries (independent of `ρ` and `next`). -/
public def InvMemGood (inv : List InvEntry) (m : Mem 64) : Prop :=
  ∀ e ∈ inv, loadVal m e.ty e.addr = some e.val
/-- Static address-key agreement for group invariant entries below `next`. -/
public def InvKeysGood (ρ : FEnv) (next : Nat) (inv : List InvEntry) : Prop :=
  ∀ e ∈ inv, e.ak.FLt next ∧ e.ak.eval ρ = e.addr
/-- Combined semantic invariant `MemLoadGood` pairing dominating cache and enclosing group frame. -/
public def MemLoadGood (ρ : FEnv) (next : Nat)
    (cache : List (CacheEntry Val)) (inv : List InvEntry) (m : Mem 64) : Prop :=
  MemCacheGood ρ next cache m ∧ InvMemGood inv m ∧ InvKeysGood ρ next inv
private theorem MemLoadGood.empty (ρ : FEnv) (next : Nat) (m : Mem 64) :
    MemLoadGood ρ next [] [] m :=
  ⟨(fun _ h => nomatch h), (fun _ h => nomatch h), (fun _ h => nomatch h)⟩
/-- Summary preservation condition: `s` has no `.call` (`≠ .unknown`) and every write span in `s`
is provably disjoint from every entry in `inv`. -/
public def SummaryPreserves (s : MemSummary) (inv : List InvEntry) : Prop :=
  ∀ e ∈ inv, match s with
    | .unknown => False
    | .exact ws => ∀ w ∈ ws, e.ak.sameBase w.ak = true ∧
        spanDisjoint w.ak.off w.bytes e.ak.off e.ty.bytes = true
/-- Label carrying a unique de Bruijn level alongside its `Cont` continuation. -/
public abbrev LCont : List Ty → Type := fun ts => Nat × Cont ts
/-- Tag a continuation tuple with consecutive de Bruijn levels starting at `nl`. -/
def tagConts (nl : Nat) : {sig : List (List Ty)} → Tup Cont sig → Tup LCont sig
  | [], () => ()
  | _ :: _, (J, Js) => ((nl, J), tagConts (nl + 1) Js)
/-- Context invariant linking `K`-level labels `KL` to `LCont`. -/
public def KLGood (nl : Nat) (Dk : Ctx KL LCont) : Prop := ∀ p ∈ Dk, p.2.1 = p.2.2.1 ∧ p.2.2.1 < nl
/-- Context invariant linking `Val` identically between `eL` and `e₂`. -/
public def EqG (G₂ : Ctx Val Val) : Prop := ∀ p ∈ G₂, p.2.1 = p.2.2
/-- Context invariant linking `Cont` to `LCont` between `e₂` and `eL`. -/
public def EqD (D₂ : Ctx Cont LCont) : Prop := ∀ p ∈ D₂, p.2.1 = p.2.2.2
/-- Static `ImmReqSat` requirement linking symbolic reaching `rt.imm` to fixed `InvEntry`s. -/
public def ImmReqSat (imms? : Option (List SymImmEntry)) (req : List InvEntry) : Prop :=
  match imms? with
  | none => req = []
  | some imms => ∀ r ∈ req, (⟨r.ak, r.ty, r.val⟩ : SymImmEntry) ∈ imms
/-- Context level bound `p.2.2.1 < nl` on continuation context `D`. -/
public def MLDGood (nl : Nat) (D : Ctx Cont LCont) : Prop := ∀ p ∈ D, p.2.2.1 < nl
/-- Dominating symbolic constant-store invariant under `(ρ, next, m)`. -/
public def ImmGood (ρ : FEnv) (next : Nat) (immCache : List SymImmEntry) (m : Mem 64) : Prop :=
  ∀ e ∈ immCache, e.ak.FLt next ∧ loadVal m e.ty (e.ak.eval ρ) = some e.val
theorem MemCacheGood.upd_one {ρ : FEnv} {next : Nat} {cache : List (CacheEntry Val)} {m : Mem 64}
    (hc : MemCacheGood ρ next cache m) {u : Ty} (v : Val u) :
    MemCacheGood (fupd ρ next v) (next + 1) cache m := fun e he =>
  let ⟨hak, hv, hev, hld, hlow⟩ := hc e he
  ⟨hak.mono, hv.mono, by rw [FKey.fev_fupd v hv]; exact hev,
    by rw [MemAddrKey.eval_fupd v hak]; exact hld, hlow.upd_one v⟩
theorem MemCacheGood.upd_fupdTup {ρ : FEnv} {next : Nat} {cache : List (CacheEntry Val)}
    {m : Mem 64} (hc : MemCacheGood ρ next cache m) {ts : List Ty} (xs : Tup Val ts) :
    MemCacheGood (fupdTup ρ next xs) (next + ts.length) cache m := fun e he =>
  let ⟨hak, hv, hev, hld, hlow⟩ := hc e he
  ⟨hak.add, hv.add, by rw [FKey.fev_fupdTup xs hv]; exact hev,
    by rw [MemAddrKey.eval_fupdTup xs hak]; exact hld, hlow.upd_fupdTup xs⟩
theorem InvKeysGood.upd_one {ρ : FEnv} {next : Nat} {inv : List InvEntry}
    (hi : InvKeysGood ρ next inv) {u : Ty} (v : Val u) :
    InvKeysGood (fupd ρ next v) (next + 1) inv :=
  fun e he => let ⟨hak, heq⟩ := hi e he; ⟨hak.mono, (MemAddrKey.eval_fupd v hak).trans heq⟩
theorem InvKeysGood.upd_fupdTup {ρ : FEnv} {next : Nat} {inv : List InvEntry}
    (hi : InvKeysGood ρ next inv) {ts : List Ty} (xs : Tup Val ts) :
    InvKeysGood (fupdTup ρ next xs) (next + ts.length) inv :=
  fun e he => let ⟨hak, heq⟩ := hi e he; ⟨hak.add, (MemAddrKey.eval_fupdTup xs hak).trans heq⟩
private theorem loadVal_storeMem_disjoint_key {ρ : FEnv} (m : Mem 64) {akW akE : MemAddrKey}
    {tW tE : Ty} {ptr addr : BitVec 64} {vW : Val tW} {vE : Val tE}
    (hptr : akW.eval ρ = ptr) (haddr : akE.eval ρ = addr)
    (hsb : akE.sameBase akW = true) (hsp : spanDisjoint akW.off tW.bytes akE.off tE.bytes = true)
    (hld : loadVal m tE addr = some vE) : loadVal (storeMem m tW ptr vW) tE addr = some vE := by
  have hbase := MemAddrKey.baseEval_eq_of_sameBase ρ hsb
  have hdisj := spanDisjoint_sound hsp (akW.baseEval ρ)
  have heW : akW.baseEval ρ + akW.off = ptr := hptr
  have heE : akW.baseEval ρ + akE.off = addr := by rw [← haddr]; simp only [MemAddrKey.eval, hbase]
  rw [← heW, ← heE, loadVal_storeMem_disjoint m tW tE (akW.baseEval ρ + akW.off)
    (akW.baseEval ρ + akE.off) vW hdisj, heE]; exact hld
theorem MemCacheGood.store_filter {ρ : FEnv} {next : Nat} {cache : List (CacheEntry Val)}
    {m : Mem 64} (hc : MemCacheGood ρ next cache m) (akW : MemAddrKey)
    (t : Ty) (ptr : BitVec 64) (v : Val t) (hptr : akW.eval ρ = ptr) :
    MemCacheGood ρ next (filterCacheWrite akW t.bytes cache) (storeMem m t ptr v) :=
  fun e he => by
  simp only [filterCacheWrite, List.mem_filter, entryDisjointWrite, Bool.and_eq_true] at he
  obtain ⟨hakflt, hvflt, hev, hld, hlow⟩ := hc e he.1
  exact ⟨hakflt, hvflt, hev, loadVal_storeMem_disjoint_key m hptr rfl he.2.1 he.2.2 hld, hlow⟩
theorem MemCacheGood.store_push {ρ : FEnv} {next : Nat} {cache : List (CacheEntry Val)} {m : Mem 64}
    (hc : MemCacheGood ρ next cache m) {akW : MemAddrKey} {t : Ty}
    {vout : Arg Val t} {vkey : FKey t} {vlow : Option (LowView Val t)}
    {ptr : BitVec 64} {v : Val t} (hakflt : akW.FLt next) (hvflt : vkey.FLt next)
    (hev : vkey.fev ρ = vout.val) (hv : vout.val = v) (hlow : LowGood ρ next vlow vout.val)
    (hptr : akW.eval ρ = ptr) (hbytes : t.bytes ≤ 2 ^ 64) :
    MemCacheGood ρ next (⟨akW, t, vout, vkey, vlow⟩ :: filterCacheWrite akW t.bytes cache)
      (storeMem m t ptr v) := fun e he => by cases he with
  | head =>
    refine ⟨hakflt, hvflt, hev, ?_, hlow⟩; rw [hptr, hv]; exact loadVal_storeMem m t ptr v hbytes
  | tail _ he => exact hc.store_filter akW t ptr v hptr e he
theorem MemCacheGood.cons_load {ρ : FEnv} {next : Nat} {cache : List (CacheEntry Val)} {m : Mem 64}
    (hc : MemCacheGood ρ next cache m) {ak : MemAddrKey} {t : Ty} {v : Val t}
    (hakflt : ak.FLt next) (hld : loadVal m t (ak.eval ρ) = some v) :
    MemCacheGood (fupd ρ next v) (next + 1) (⟨ak, t, .var v, .var next, none⟩ :: cache) m :=
  fun e he => by cases he with
  | head => refine ⟨hakflt.mono, Nat.lt_succ_self _, fupd_eq ρ next v,
      by rw [MemAddrKey.eval_fupd v hakflt]; exact hld, trivial⟩
  | tail _ he => exact hc.upd_one v e he
private theorem int_ofBytes_append (xs ys : List UInt8) :
    Int.ofBytes (xs ++ ys) = Int.ofBytes xs + (256 : Int) ^ xs.length * Int.ofBytes ys := by
  induction xs with
  | nil => simp [Int.ofBytes]
  | cons b xs ih =>
    simp only [List.cons_append, Int.ofBytes_cons, ih, List.length_cons, Int.pow_succ]
    calc (Int.ofBytes xs + (256 : Int) ^ xs.length * Int.ofBytes ys) * 256 + (b.toNat : Int)
        = Int.ofBytes xs * 256 + (256 : Int) ^ xs.length * 256 * Int.ofBytes ys + b.toNat := by
            rw [Int.add_mul, Int.mul_assoc, Int.mul_comm (Int.ofBytes ys) 256, ← Int.mul_assoc]
      _ = Int.ofBytes xs * 256 + b.toNat + (256 : Int) ^ xs.length * 256 * Int.ofBytes ys :=
            Int.add_right_comm _ _ (b.toNat : Int)
private theorem mapM_id_getElem {α : Type} :
    ∀ (xs : List (Option α)) (ys : List α), xs.mapM id = some ys →
      ∃ (hlen : ys.length = xs.length), ∀ i (hi : i < xs.length), xs[i] = some (ys[i]'(hlen ▸ hi))
  | [], [], _ => ⟨rfl, fun _ hi => nomatch hi⟩ | [], _ :: _, h => by simp at h
  | x :: xs, _, h => by cases x with | none => simp at h | some _ =>
    simp only [List.mapM_cons, id_eq] at h
    cases hrest : xs.mapM id with
    | none => rw [hrest] at h; cases h
    | some ys' =>
      rw [hrest] at h; cases h; obtain ⟨hlen, hget⟩ := mapM_id_getElem xs ys' hrest
      exact ⟨by simp [hlen],
        fun i hi => match i with | 0 => rfl | i' + 1 => hget i' (by simpa using hi)⟩
private theorem mapM_id_map_some {α : Type} : ∀ (xs : List α), (xs.map some).mapM id = some xs
  | [] => rfl
  | x :: xs => by simp only [List.map_cons, List.mapM_cons, id_eq, mapM_id_map_some xs]; rfl
private theorem loadBytes_slice {m : Mem 64} {aW aL : BitVec 64} {nW nL delta : Nat}
    {bs : List UInt8} (hld : m.loadBytes aW nW = some bs)
    (hle : delta + nL ≤ nW) (ha : aW + BitVec.ofNat 64 delta = aL) :
    m.loadBytes aL nL = some ((bs.drop delta).take nL) := by
  rw [mem_loadBytes_def] at hld ⊢; obtain ⟨hlen, hget⟩ := mapM_id_getElem _ _ hld
  simp only [List.length_map, List.length_range] at hlen hget
  let mid := (bs.drop delta).take nL
  have hmidlen : mid.length = nL := by
    simp only [mid, List.length_take, List.length_drop, hlen]; omega
  have hmap : (List.range nL).map (fun i => m.get? (aL + BitVec.ofNat 64 i)) = mid.map some := by
    apply List.ext_getElem; · simp [hmidlen]
    intro i hi1 _; simp only [List.length_map, List.length_range] at hi1
    simp only [List.getElem_map, List.getElem_range]
    rw [show aL + BitVec.ofNat 64 i = aW + BitVec.ofNat 64 (delta + i) from
      by rw [← ha, BitVec.add_assoc, ← BitVec.ofNat_add]]
    have hg := hget (delta + i) (by omega); simp only [List.getElem_map, List.getElem_range] at hg
    rw [hg]; simp [mid]
  rw [hmap]; exact mapM_id_map_some mid

/-- Extracting a byte-aligned narrow load from a wide cached load/store at `[delta, delta + nL)`. -/
theorem loadVal_subword (m : Mem 64) {mw nw : Nat} (aW aL : BitVec 64) (c : BitVec mw)
    (hmw : 0 < mw ∧ mw = 8 * (Ty.bits mw).bytes)
    (hnw : 0 < nw ∧ nw = 8 * (Ty.bits nw).bytes)
    (delta : Nat) (hdelta : delta + (Ty.bits nw).bytes ≤ (Ty.bits mw).bytes)
    (ha : aW + BitVec.ofNat 64 delta = aL)
    (hld : loadVal m (.bits mw) aW = some c) :
    loadVal m (.bits nw) aL = some ((c >>> (8 * delta)).setWidth nw) := by
  dsimp only [loadVal] at hld ⊢; rw [mem_loadInt_def] at hld ⊢
  simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff, Option.some.injEq] at hld
  rcases hld with ⟨iW, ⟨bs, hbs, rfl⟩, rfl⟩
  simp only [loadBytes_slice hbs hdelta ha, Option.bind_some, Option.some.injEq, Option.map_some]
  rw [mem_loadBytes_def] at hbs
  have hlenW := (mapM_id_getElem _ _ hbs).1; simp only [List.length_map, List.length_range] at hlenW
  let bs1 := bs.take delta; let bsMid := (bs.drop delta).take (Ty.bits nw).bytes
  let bs2 := bs.drop (delta + (Ty.bits nw).bytes)
  have hsplit : bs1 ++ (bsMid ++ bs2) = bs := by
    have hd : bsMid ++ bs2 = bs.drop delta := by
      simpa [bsMid, bs2, List.drop_drop, Nat.add_comm] using
        List.take_append_drop (Ty.bits nw).bytes (bs.drop delta)
    rw [hd, List.take_append_drop]
  have hlen1 : bs1.length = delta := by simp [bs1, hlenW]; omega
  have hlenMid : bsMid.length = (Ty.bits nw).bytes := by simp [bsMid, hlenW]; omega
  have h256 (k : Nat) : (256 : Int) ^ k = ((2 ^ (8 * k) : Nat) : Int) := by
    rw [show (256 : Int) = (2 : Int) ^ 8 by decide, ← Int.pow_mul, Int.natCast_pow]; rfl
  have h256n : (256 : Int) ^ (Ty.bits nw).bytes = ((2 ^ nw : Nat) : Int) := by rw [h256, ← hnw.2]
  have h256m : (256 : Int) ^ (Ty.bits mw).bytes = ((2 ^ mw : Nat) : Int) := by rw [h256, ← hmw.2]
  have hof : Int.ofBytes bs = Int.ofBytes bs1 + (256 : Int) ^ delta *
      (Int.ofBytes bsMid + (256 : Int) ^ (Ty.bits nw).bytes * Int.ofBytes bs2) := by
    rw [← hsplit, int_ofBytes_append, int_ofBytes_append, hlen1, hlenMid]
  have hnn1 := Int.ofBytes_ge_zero bs1; have hlt1 : Int.ofBytes bs1 < (256 : Int) ^ delta := by
    simpa [hlen1] using Int.ofBytes_lt bs1
  have hnnM := Int.ofBytes_ge_zero bsMid
  have hltM : Int.ofBytes bsMid < (256 : Int) ^ (Ty.bits nw).bytes := by
    simpa [hlenMid] using Int.ofBytes_lt bsMid
  have hnn2 := Int.ofBytes_ge_zero bs2; have hnnB := Int.ofBytes_ge_zero bs
  have hltB : Int.ofBytes bs < ((2 ^ mw : Nat) : Int) := by
    rw [← h256m, ← hlenW]; exact Int.ofBytes_lt bs
  apply BitVec.eq_of_toNat_eq; dsimp only [ofBits, bsMid]
  simp only [BitVec.toNat_ofInt, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight]
  rw [Int.emod_eq_of_lt hnnB hltB, Int.emod_eq_of_lt hnnM (h256n ▸ hltM)]
  have hofN : (Int.ofBytes bs).toNat = (Int.ofBytes bs1).toNat +
      2 ^ (8 * delta) * ((Int.ofBytes bsMid).toNat + 2 ^ nw * (Int.ofBytes bs2).toNat) := by
    rw [h256, h256n] at hof; rw [← Int.ofNat_inj, Int.toNat_of_nonneg hnnB]
    simp only [Int.natCast_add, Int.natCast_mul, Int.toNat_of_nonneg hnn1,
      Int.toNat_of_nonneg hnnM, Int.toNat_of_nonneg hnn2]; exact hof
  have h1N : (Int.ofBytes bs1).toNat < 2 ^ (8 * delta) := by
    rw [← Int.ofNat_lt, Int.toNat_of_nonneg hnn1, ← h256]; exact hlt1
  have hmN : (Int.ofBytes bsMid).toNat < 2 ^ nw := by
    rw [← Int.ofNat_lt, Int.toNat_of_nonneg hnnM, ← h256n]; exact hltM
  rw [Nat.shiftRight_eq_div_pow, hofN, Nat.add_mul_div_left _ _ (Nat.pow_pos (by omega)),
    Nat.div_eq_of_lt h1N, Nat.zero_add, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hmN]
private theorem MemAddrKey.off_add_sub {aW aL : MemAddrKey} (h : aW.off.toNat ≤ aL.off.toNat) :
    aW.off + BitVec.ofNat 64 (aL.off.toNat - aW.off.toNat) = aL.off := by
  apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
private theorem matchImmSubword_mem {ρ : FEnv} {next : Nat} {e : CacheEntry Val} {m : Mem 64}
    (he : MemEntryGood ρ next e m) {ak : MemAddrKey} {t : Ty} {mv : MVal Val t}
    (hm : matchImmSubword ak t e = some mv) :
    mv.key.FLt next ∧ mv.key.fev ρ = mv.out.val ∧
      LowGood ρ next mv.low mv.out.val ∧ loadVal m t (ak.eval ρ) = some mv.out.val := by
  rcases e with ⟨eak, ety, eval, _, _⟩
  cases ety <;> cases eval <;> cases t <;> dsimp only [matchImmSubword] at hm <;> try cases hm
  case bits.imm.bits mw c nw =>
    split at hm
    · rename_i hc; cases hm
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
      rcases hc with ⟨⟨⟨⟨⟨⟨⟨hmw0, hmw8⟩, hnw0⟩, hnw8⟩, hsb⟩, hleOff⟩, hspan⟩, _⟩
      have haddr : eak.eval ρ + BitVec.ofNat 64 (ak.off.toNat - eak.off.toNat) = ak.eval ρ := by
        simp only [MemAddrKey.eval, ← MemAddrKey.baseEval_eq_of_sameBase ρ hsb, BitVec.add_assoc,
          MemAddrKey.off_add_sub hleOff]
      exact ⟨trivial, rfl, trivial, loadVal_subword m _ _ c ⟨hmw0, hmw8⟩ ⟨hnw0, hnw8⟩
        (ak.off.toNat - eak.off.toNat) (by omega) haddr he.2.2.2.1⟩
    · cases hm
private theorem matchLowView_mem {ρ : FEnv} {next : Nat} {e : CacheEntry Val} {m : Mem 64}
    (he : MemEntryGood ρ next e m) {ak : MemAddrKey} {t : Ty} {mv : MVal Val t}
    (hbeq : e.ak = ak) (hm : matchLowView e.low t = some mv) :
    mv.key.FLt next ∧ mv.key.fev ρ = mv.out.val ∧
      LowGood ρ next mv.low mv.out.val ∧ loadVal m t (ak.eval ρ) = some mv.out.val := by
  obtain ⟨_, _, _, hld, hlow⟩ := he; rcases e with ⟨eak, ety, eval, _, elow⟩
  dsimp only at hbeq hld hlow hm; subst hbeq
  cases ety <;> cases hel : elow <;> simp only [hel, matchLowView] at hm <;> try cases hm
  case bits.some mw lv => cases lv with | bits lw _ lout lkey => cases t with
    | bool | float _ | pair _ _ => cases hm
    | bits nw =>
      dsimp only at hm; split at hm
      · subst ‹lw = nw›; cases hm; rw [hel] at hlow
        rcases hlow with ⟨hlw0, hlw8, hmw0, hmw8, _, hkflt, hkev, hbv⟩
        refine ⟨hkflt, hkev, trivial, ?_⟩
        simpa [Nat.mul_zero, BitVec.ushiftRight_zero, hbv] using
          loadVal_subword m (eak.eval ρ) (eak.eval ρ) eval.val ⟨hmw0, hmw8⟩ ⟨hlw0, hlw8⟩ 0
            (by omega) (BitVec.add_zero _) hld
      · cases hm
theorem lookupCache_mem {ρ : FEnv} {next : Nat} {cache : List (CacheEntry Val)} {m : Mem 64}
    (hc : MemCacheGood ρ next cache m) {ak : MemAddrKey} {t : Ty}
    {mv : MVal Val t} (hl : lookupCache ak t cache = some mv) :
    mv.key.FLt next ∧ mv.key.fev ρ = mv.out.val ∧
      LowGood ρ next mv.low mv.out.val ∧ loadVal m t (ak.eval ρ) = some mv.out.val := by
  induction cache with
  | nil => cases hl
  | cons e _ ih =>
    dsimp only [lookupCache] at hl
    cases hme : matchCacheEntry ak t e with
    | none => rw [hme] at hl; exact ih (fun x hx => hc x (List.mem_cons_of_mem _ hx)) hl
    | some _ =>
      rw [hme] at hl; cases hl; have he := hc e List.mem_cons_self
      dsimp only [matchCacheEntry] at hme
      by_cases hbo : e.ak.beq ak = true
      · simp only [hbo, ↓reduceIte] at hme; have hak := MemAddrKey.beq_iff.1 hbo
        cases hty : tyDecEq e.ty t with
        | isTrue heq =>
          simp only [hty, Option.some.injEq] at hme; subst hme; subst heq
          obtain ⟨_, hvflt, hvev, hld, hlow⟩ := he; exact ⟨hvflt, hvev, hlow, hak ▸ hld⟩
        | isFalse _ =>
          simp only [hty] at hme
          cases hml : matchLowView e.low t with
          | some _ =>
            simp only [hml, Option.some.injEq] at hme; subst hme
            exact matchLowView_mem he hak hml
          | none => simp only [hml] at hme; exact matchImmSubword_mem he hme
      · simp only [hbo, Bool.false_eq_true, ↓reduceIte] at hme; exact matchImmSubword_mem he hme

/-- Snapshot symbolic immediate facts into `InvEntry`s evaluated under `ρ`. -/
def immToInv (ρ : FEnv) (extra : List SymImmEntry) : List InvEntry :=
  extra.map fun e => ⟨e.ak, e.ak.eval ρ, e.ty, e.val⟩

/-- Snapshot a cache into static `InvEntry`s evaluated under `ρ`. -/
def cacheToInv (ρ : FEnv) (cache : List (CacheEntry Val)) : List InvEntry :=
  cache.map fun e => ⟨e.ak, e.ak.eval ρ, e.ty, e.val.val⟩
theorem MemCacheGood.seedImmCache {ρ : FEnv} {next : Nat}
    {extra : List SymImmEntry} {cache : List (CacheEntry Val)} {m : Mem 64}
    (hc : MemCacheGood ρ next cache m) (hext : ∀ e ∈ extra, e.ak.FLt next)
    (hinv : InvMemGood (immToInv ρ extra) m) :
    MemCacheGood ρ next (LeanQbe.T.seedImmCache extra cache) m := fun ce hce => by
  rw [LeanQbe.T.seedImmCache, List.mem_append] at hce
  rcases hce with hce | hce
  · simp only [List.mem_map] at hce; rcases hce with ⟨e, he, rfl⟩
    exact ⟨hext e he, trivial, rfl, hinv _ (List.mem_map.2 ⟨e, he, rfl⟩), trivial⟩
  · exact hc ce hce
private theorem invKeys_immToInv {ρ : FEnv} {next : Nat} {extra : List SymImmEntry}
    (hext : ∀ e ∈ extra, e.ak.FLt next) : InvKeysGood ρ next (immToInv ρ extra) := fun _ hr => by
  simp only [immToInv, List.mem_map] at hr; rcases hr with ⟨e, he, rfl⟩; exact ⟨hext e he, rfl⟩
theorem MemCacheGood.filterSummary {ρ : FEnv} {next : Nat}
    {cache : List (CacheEntry Val)} {m : Mem 64}
    (hc : MemCacheGood ρ next cache m) (s : MemSummary) :
    MemCacheGood ρ next (filterCacheSummary s cache) m := fun e he => hc e (List.mem_filter.1 he).1
theorem InvMemGood.of_cache {ρ : FEnv} {next : Nat} {cache : List (CacheEntry Val)} {m : Mem 64}
    (hc : MemCacheGood ρ next cache m) : InvMemGood (cacheToInv ρ cache) m := fun _ he => by
  simp only [cacheToInv, List.mem_map] at he; rcases he with ⟨ce, hce, rfl⟩
  exact (hc ce hce).2.2.2.1
theorem InvKeysGood.of_cache {ρ : FEnv} {next : Nat} {cache : List (CacheEntry Val)} {m : Mem 64}
    (hc : MemCacheGood ρ next cache m) : InvKeysGood ρ next (cacheToInv ρ cache) := fun _ he => by
  simp only [cacheToInv, List.mem_map] at he; rcases he with ⟨ce, hce, rfl⟩
  exact ⟨(hc ce hce).1, rfl⟩
theorem MemCacheGood.of_inv {ρ : FEnv} {next : Nat} {cache : List (CacheEntry Val)} {m m' : Mem 64}
    (hc : MemCacheGood ρ next cache m) (hi : InvMemGood (cacheToInv ρ cache) m') :
    MemCacheGood ρ next cache m' := fun e he =>
  let ⟨hb, hv, hev, _, hlow⟩ := hc e he
  ⟨hb, hv, hev, hi _ (List.mem_map.2 ⟨e, he, rfl⟩), hlow⟩
theorem InvMemGood.append {inv₁ inv₂ : List InvEntry} {m : Mem 64} :
    InvMemGood (inv₁ ++ inv₂) m ↔ InvMemGood inv₁ m ∧ InvMemGood inv₂ m :=
  ⟨fun h => ⟨fun e he => h e (List.mem_append_left _ he),
      fun e he => h e (List.mem_append_right _ he)⟩,
   fun ⟨h1, h2⟩ e he => (List.mem_append.1 he).elim (h1 e) (h2 e)⟩
theorem InvKeysGood.append {ρ : FEnv} {next : Nat} {inv₁ inv₂ : List InvEntry} :
    InvKeysGood ρ next (inv₁ ++ inv₂) ↔ InvKeysGood ρ next inv₁ ∧ InvKeysGood ρ next inv₂ :=
  ⟨fun h => ⟨fun e he => h e (List.mem_append_left _ he),
      fun e he => h e (List.mem_append_right _ he)⟩,
   fun ⟨h1, h2⟩ e he => (List.mem_append.1 he).elim (h1 e) (h2 e)⟩
theorem SummaryPreserves.join {s₁ s₂ : MemSummary} {inv : List InvEntry} :
    SummaryPreserves (s₁.join s₂) inv ↔ SummaryPreserves s₁ inv ∧ SummaryPreserves s₂ inv := by
  cases s₁ with
  | unknown =>
    cases s₂ <;> dsimp only [SummaryPreserves, MemSummary.join]
    · exact ⟨fun h => ⟨h, fun e he _ _ => (h e he).elim⟩, fun ⟨h, _⟩ => h⟩
    · exact ⟨fun h => ⟨h, h⟩, fun ⟨h, _⟩ => h⟩
  | exact _ =>
    cases s₂ <;> dsimp only [SummaryPreserves, MemSummary.join]
    · exact ⟨fun h => ⟨fun e he w hw => h e he w (List.mem_append_left _ hw),
          fun e he w hw => h e he w (List.mem_append_right _ hw)⟩,
        fun ⟨h1, h2⟩ e he w hw => (List.mem_append.1 hw).elim (h1 e he w) (h2 e he w)⟩
    · exact ⟨fun h => ⟨fun e he _ _ => (h e he).elim, h⟩, fun ⟨_, h⟩ => h⟩
theorem SummaryPreserves.addWrite {w : WriteSpan} {s : MemSummary} {inv : List InvEntry} :
    SummaryPreserves (s.addWrite w) inv ↔
      (∀ e ∈ inv, e.ak.sameBase w.ak = true ∧
        spanDisjoint w.ak.off w.bytes e.ak.off e.ty.bytes = true) ∧ SummaryPreserves s inv := by
  cases s with
  | unknown => simp only [SummaryPreserves, MemSummary.addWrite]
               exact ⟨fun h => ⟨fun e he => False.elim (h e he), h⟩, fun ⟨_, h⟩ => h⟩
  | exact _ =>
    simp only [SummaryPreserves, MemSummary.addWrite]
    exact ⟨fun h => ⟨fun e he => h e he w List.mem_cons_self,
        fun e he w' hw' => h e he w' (List.mem_cons_of_mem _ hw')⟩,
      fun ⟨hw, hws⟩ e he w' hw' => by
        cases hw' with | head => exact hw e he | tail _ h => exact hws e he w' h⟩
theorem SummaryPreserves.filterSummary (ρ : FEnv) (s : MemSummary) (cache : List (CacheEntry Val)) :
    SummaryPreserves s (cacheToInv ρ (filterCacheSummary s cache)) := fun _ he => by
  simp only [cacheToInv, filterCacheSummary, List.mem_map, List.mem_filter] at he
  rcases he with ⟨ce, ⟨_, hdisj⟩, rfl⟩
  cases s <;> simp_all [summaryDisjointEntry, entryDisjointWrite]
theorem SummaryPreserves.append {s : MemSummary} {inv₁ inv₂ : List InvEntry} :
    SummaryPreserves s (inv₁ ++ inv₂) ↔ SummaryPreserves s inv₁ ∧ SummaryPreserves s inv₂ :=
  ⟨fun h => ⟨fun e he => h e (List.mem_append_left _ he),
      fun e he => h e (List.mem_append_right _ he)⟩,
   fun ⟨h1, h2⟩ e he => (List.mem_append.1 he).elim (h1 e) (h2 e)⟩
theorem InvMemGood.store_disjoint {ρ : FEnv} {next : Nat} {inv : List InvEntry} {m : Mem 64}
    (hk : InvKeysGood ρ next inv) (hm : InvMemGood inv m)
    {akW : MemAddrKey} {t : Ty} {ptr : BitVec 64} (v : Val t) (hptr : akW.eval ρ = ptr)
    (hdisj : ∀ e ∈ inv, e.ak.sameBase akW = true ∧
      spanDisjoint akW.off t.bytes e.ak.off e.ty.bytes = true) :
    InvMemGood inv (storeMem m t ptr v) := fun e he =>
  loadVal_storeMem_disjoint_key m hptr (hk e he).2 (hdisj e he).1 (hdisj e he).2 (hm e he)
theorem KLGood.append_levels {nl : Nat} {Dk : Ctx KL LCont} (hKL : KLGood nl Dk) :
    {sig : List (List Ty)} → (Js : Tup Cont sig) →
    KLGood (nl + sig.length) (Tup.zip (Tup.levels sig nl) (tagConts nl Js) ++ Dk)
  | [], () => hKL
  | _ :: sig, (_, Js) => by
    simp only [Tup.levels, tagConts, Tup.zip, List.length_cons]; intro p hp; cases hp with
    | head => exact ⟨rfl, Nat.lt_add_of_pos_right (Nat.succ_pos _)⟩
    | tail _ hp =>
      have ih := KLGood.append_levels (nl := nl + 1) (Dk := Dk)
        (fun q hq => ⟨(hKL q hq).1, Nat.lt_succ_of_lt (hKL q hq).2⟩) Js p hp
      rwa [show nl + 1 + sig.length = nl + (sig.length + 1) by omega] at ih
theorem EqD.append_tag {D₂ : Ctx Cont LCont} (hD : EqD D₂) :
    {sig : List (List Ty)} → (nl : Nat) → (Js : Tup Cont sig) →
    EqD (Tup.zip Js (tagConts nl Js) ++ D₂)
  | [], _, () => hD
  | _ :: _, nl, (_, Js) => fun _ hp => by cases hp with
    | head => rfl | tail _ hp => exact EqD.append_tag hD (nl + 1) Js _ hp
theorem mem_zip_tagConts_bounds :
    {sig : List (List Ty)} → (nl : Nat) → (Js : Tup Cont sig) → (Js' : Tup Cont sig) →
    ∀ p ∈ Tup.zip Js (tagConts nl Js'), nl ≤ p.2.2.1 ∧ p.2.2.1 < nl + sig.length
  | [], _, (), (), _, hp => nomatch hp
  | _ :: sig, nl, (_, Js), (_, Js'), p, hp => by cases hp with
    | head => exact ⟨Nat.le_refl _, Nat.lt_add_of_pos_right (Nat.succ_pos _)⟩
    | tail _ hp => have ih := mem_zip_tagConts_bounds (nl + 1) Js Js' p hp
                   exact ⟨by omega, by simp [List.length_cons]; omega⟩
theorem SummaryPreserves.of_filter_join_left {ρ : FEnv} {s₁ s₂ : MemSummary}
    {cache : List (CacheEntry Val)} {e : InvEntry}
    (he : e ∈ cacheToInv ρ (filterCacheSummary (s₁.join s₂) cache)) :
    ∃ ce ∈ filterCacheSummary s₁ cache, e = ⟨ce.ak, ce.ak.eval ρ, ce.ty, ce.val.val⟩ := by
  simp only [cacheToInv, filterCacheSummary, List.mem_map, List.mem_filter] at he
  rcases he with ⟨ce, ⟨hmem, hdisj⟩, rfl⟩; refine ⟨ce, List.mem_filter.2 ⟨hmem, ?_⟩, rfl⟩
  cases s₁ with
  | unknown => cases s₂ <;> simp [MemSummary.join, summaryDisjointEntry] at hdisj
  | exact _ => cases s₂ with
    | unknown => simp [MemSummary.join, summaryDisjointEntry] at hdisj
    | exact _ => simp only [MemSummary.join, summaryDisjointEntry, List.all_eq_true] at hdisj ⊢
                 exact fun w hw => hdisj w (List.mem_append_left _ hw)
theorem MLDGood.append_tag {nl : Nat} {D : Ctx Cont LCont} (hD : MLDGood nl D)
    {sig : List (List Ty)} (Js Js' : Tup Cont sig) :
    MLDGood (nl + sig.length) (Tup.zip Js (tagConts nl Js') ++ D) := fun p hp =>
  (List.mem_append.1 hp).elim (fun h => (mem_zip_tagConts_bounds nl Js Js' p h).2)
    (fun h => Nat.lt_of_lt_of_le (hD p h) (Nat.le_add_right _ _))
theorem trieMap_find? {α β : Type} (f : α → β) :
    ∀ (t : Trie α) (i : Nat), (trieMap f t).find? i = (t.find? i).map f
  | .empty, _ | .node _ _ _, 0 => rfl
  | .node _ e o, n + 1 => by
    dsimp only [trieMap, Trie.find?]
    split <;> first | exact trieMap_find? f e (n / 2) | exact trieMap_find? f o (n / 2)
theorem trieMergeWith_find? {α : Type} (f : α → α → α) :
    ∀ (t₁ t₂ : Trie α) (i : Nat), (trieMergeWith f t₁ t₂).find? i =
      match t₁.find? i, t₂.find? i with
      | none, b => b | some a, none => some a | some a, some b => some (f a b)
  | .empty, _, _ => rfl
  | .node v e o, .empty, i => by dsimp only [trieMergeWith]; cases (Trie.node v e o).find? i <;> rfl
  | .node (some _) _ _, .node (some _) _ _, 0 | .node (some _) _ _, .node none _ _, 0
  | .node none _ _, .node (some _) _ _, 0 | .node none _ _, .node none _ _, 0 => rfl
  | .node (some _) e₁ o₁, .node (some _) e₂ o₂, n + 1
  | .node (some _) e₁ o₁, .node none e₂ o₂, n + 1
  | .node none e₁ o₁, .node (some _) e₂ o₂, n + 1
  | .node none e₁ o₁, .node none e₂ o₂, n + 1 => by
    dsimp only [trieMergeWith, Trie.find?]
    split <;> first | exact trieMergeWith_find? f e₁ e₂ _ | exact trieMergeWith_find? f o₁ o₂ _
theorem trieEraseRange_find? {α : Type} :
    ∀ (nl k : Nat) (t : Trie α) (i : Nat),
      (trieEraseRange nl k t).find? i = if nl ≤ i ∧ i < nl + k then none else t.find? i
  | _, 0, _, _ => by simp only [trieEraseRange]; split <;> first | omega | rfl
  | nl, k + 1, t, i => by
    dsimp only [trieEraseRange]
    rw [trieEraseRange_find? (nl + 1) k (t.erase nl) i, Trie.find?_erase]
    by_cases h1 : nl + 1 ≤ i ∧ i < nl + 1 + k
    · simp [h1, show nl ≤ i ∧ i < nl + (k + 1) by omega]
    · by_cases hi : i = nl
      · simp [hi, show nl ≤ nl ∧ nl < nl + (k + 1) by omega]
      · simp [h1, hi, show ¬ (nl ≤ i ∧ i < nl + (k + 1)) by omega]
theorem ImmGood.upd_one {ρ : FEnv} {next : Nat} {ic : List SymImmEntry} {m : Mem 64}
    (hi : ImmGood ρ next ic m) {u : Ty} (v : Val u) : ImmGood (fupd ρ next v) (next + 1) ic m :=
  fun e he => let ⟨hak, hld⟩ := hi e he; ⟨hak.mono, by rw [MemAddrKey.eval_fupd v hak]; exact hld⟩
theorem ImmGood.upd_fupdTup {ρ : FEnv} {next : Nat} {ic : List SymImmEntry} {m : Mem 64}
    (hi : ImmGood ρ next ic m) {ts : List Ty} (xs : Tup Val ts) :
    ImmGood (fupdTup ρ next xs) (next + ts.length) ic m := fun e he =>
  let ⟨hak, hld⟩ := hi e he; ⟨hak.add, by rw [MemAddrKey.eval_fupdTup xs hak]; exact hld⟩
theorem ImmGood.stepImmStore {ρ : FEnv} {next : Nat} {ic : List SymImmEntry} {m : Mem 64}
    (hi : ImmGood ρ next ic m) {akW : MemAddrKey} (hakW : akW.FLt next)
    {t : Ty} (v : Arg K t) (vVal : Val t) (hv : ∀ c, v = .imm c → c = vVal)
    {ptr : BitVec 64} (hptr : akW.eval ρ = ptr) :
    ImmGood ρ next (stepImmStore akW v ic) (storeMem m t ptr vVal) := by
  have hkept : ∀ e ∈ ic.filter (fun e =>
      e.ak.sameBase akW && spanDisjoint akW.off t.bytes e.ak.off e.ty.bytes),
      e.ak.FLt next ∧ loadVal (storeMem m t ptr vVal) e.ty (e.ak.eval ρ) = some e.val := by
    intro e he; simp only [List.mem_filter, Bool.and_eq_true] at he
    exact ⟨(hi e he.1).1, loadVal_storeMem_disjoint_key m hptr rfl he.2.1 he.2.2 (hi e he.1).2⟩
  cases v with | var _ => exact hkept | imm c =>
    rw [LeanQbe.T.stepImmStore]; split
    · next hbytes => intro e he; cases he with
      | head => refine ⟨hakW, ?_⟩; rw [hptr, hv c rfl]; exact loadVal_storeMem m t ptr vVal hbytes
      | tail _ he => exact hkept e he
    · exact hkept

/-! ## Group block helpers, `analyzeMem_noSeed`, `analyzeMem_reach_sum`, and `memLoad_wp` -/
theorem MemSumTree.noSeed_eq {rs : List Ty} :
    ∀ (next nl : Nat) (bo : BaseOffMap) (ic : List SymImmEntry) (e : Expr K KL rs),
      (analyzeMem next nl bo ic e).2.2.noSeed = true
  | _, _, _, _, .let_ _ _ | _, _, _, _, .load _ _ _ | _, _, _, _, .store _ _ _
  | _, _, _, _, .call _ _ _ | _, _, _, _, .jnz _ _ _ | _, _, _, _, .jump _ _
  | _, _, _, _, .ret _ | _, _, _, _, .exit _ _ | _, _, _, _, .hlt
  | _, _, _, _, .group _ _ => rfl
def memberIdx : {sig : List (List Ty)} → {ts : List Ty} → Member ts sig → Nat
  | _ :: _, _, .here => 0 | _ :: _, _, .there i => memberIdx i + 1
theorem memberIdx_lt : {sig : List (List Ty)} → {ts : List Ty} → (i : Member ts sig) →
    memberIdx i < sig.length
  | _ :: _, _, .here => Nat.zero_lt_succ _
  | _ :: _, _, .there i => Nat.succ_lt_succ (memberIdx_lt i)
theorem analyzeMemB_get_summary {rs : List Ty} (next nl : Nat) (baseOff : BaseOffMap)
    {inv : List InvEntry} :
    {sig : List (List Ty)} → (bs : Blocks K KL rs sig) → {ts : List Ty} → (i : Member ts sig) →
    SummaryPreserves (analyzeMemB next nl baseOff bs).1 inv →
    SummaryPreserves
      (analyzeMem (next + ts.length) nl baseOff [] (bs.get i (Tup.levels ts next))).1 inv
  | _ :: _, .cons _ _, _, .here, h => (SummaryPreserves.join.1 h).1
  | _ :: _, .cons _ tl, _, .there i, h =>
    analyzeMemB_get_summary next nl baseOff tl i (SummaryPreserves.join.1 h).2
theorem analyzeMemB_get_reach {rs : List Ty} (next nl : Nat) (baseOff : BaseOffMap) :
    {sig : List (List Ty)} → (bs : Blocks K KL rs sig) → {ts : List Ty} → (i : Member ts sig) →
    (analyzeMemB next nl baseOff bs).2.1[memberIdx i]? =
      some (analyzeMem (next + ts.length) nl baseOff [] (bs.get i (Tup.levels ts next))).2.1
  | _ :: _, .cons _ _, _, .here => rfl
  | _ :: _, .cons _ tl, _, .there i => analyzeMemB_get_reach next nl baseOff tl i
theorem analyzeMemB_reach_len {rs : List Ty} (next nl : Nat) (baseOff : BaseOffMap) :
    {sig : List (List Ty)} → (bs : Blocks K KL rs sig) →
    (analyzeMemB next nl baseOff bs).2.1.length = sig.length
  | _, .nil => rfl | _, .cons _ tl => congrArg Nat.succ (analyzeMemB_reach_len next nl baseOff tl)
theorem foldl_trieMergeWith_some (rbs : List (Trie ReachTarget)) (lvl : Nat) :
    ∀ (acc : Trie ReachTarget), ((acc.find? lvl).isSome ∨ ∃ rb ∈ rbs, (rb.find? lvl).isSome) ↔
      ((rbs.foldl (trieMergeWith ReachTarget.join) acc).find? lvl).isSome := by
  induction rbs with | nil => exact fun _ => by simp | cons rb _ ih =>
    intro acc; dsimp only [List.foldl]
    have hstep : ((trieMergeWith ReachTarget.join acc rb).find? lvl).isSome =
        ((acc.find? lvl).isSome || (rb.find? lvl).isSome) := by
      rw [trieMergeWith_find?]; cases acc.find? lvl <;> cases rb.find? lvl <;> rfl
    rw [← ih (trieMergeWith ReachTarget.join acc rb), hstep]
    simp only [Bool.or_eq_true, List.mem_cons, exists_eq_or_imp, or_assoc]
theorem analyzeMemB_get_rbAll {rs : List Ty} (next nl : Nat) (baseOff : BaseOffMap)
    {sig : List (List Ty)} (bs : Blocks K KL rs sig) {ts : List Ty} (i : Member ts sig)
    {lvl : Nat} {rt : ReachTarget}
    (h : (analyzeMem (next + ts.length) nl baseOff []
      (bs.get i (Tup.levels ts next))).2.1.find? lvl = some rt) :
    (((analyzeMemB next nl baseOff bs).2.1.foldl (trieMergeWith ReachTarget.join) .empty).find?
      lvl).isSome = true := by
  rw [← foldl_trieMergeWith_some]; right
  exact ⟨_, List.mem_of_getElem? (analyzeMemB_get_reach next nl baseOff bs i), by rw [h]; rfl⟩
theorem memLoadSweepB_wrapGroupBlocks_get {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (next nl nlBody kIdx : Nat) (rk rbAll : Trie ReachTarget) (sb sk : MemSummary)
    (blockRBs : List (Trie ReachTarget)) (baseOff baseOffK : BaseOffMap)
    (cache : List (CacheEntry V)) :
    {sig : List (List Ty)} → (bk : Blocks K KL rs sig) → (bs : Blocks (MVal V) L rs sig) →
    ∀ {ts : List Ty} (i : Member ts sig) (xs : Tup V ts),
    (memLoadSweepB next baseOff cache
      (wrapGroupBlocks next nl rk rbAll sb sk blockRBs kIdx
        (analyzeMemB next nlBody baseOffK bk).2.2) bs).get i xs =
      let plan := planForBlock next nl rk rbAll sb sk blockRBs (kIdx + memberIdx i)
      memLoadSweep (next + ts.length) baseOff cache
        (.blockSeed plan.preSum plan.extra
          (analyzeMem (next + ts.length) nlBody baseOffK [] (bk.get i (Tup.levels ts next))).2.2)
        (bs.get i (freshMVals ts xs next))
  | _ :: _, .cons _ _, .cons _ _, _, .here, _ => rfl
  | _ :: _, .cons _ bkt, .cons _ bst, _, .there i', xs => by
    have ih := memLoadSweepB_wrapGroupBlocks_get next nl nlBody (kIdx + 1) rk rbAll sb sk blockRBs
      baseOff baseOffK cache bkt bst i' xs
    change (memLoadSweepB next baseOff cache (wrapGroupBlocks next nl rk rbAll sb sk blockRBs
      (kIdx + 1) (analyzeMemB next nlBody baseOffK bkt).2.2) bst).get i' xs = _
    rw [ih]; simp only [memberIdx, Blocks.get, Nat.add_assoc, Nat.add_comm]
private theorem uniqueOtherPredAux_acc_none (nl targetIdx : Nat) :
    ∀ (idx : Nat) (rbs : List (Trie ReachTarget)) (p0 p : Nat) (rt0 rt : ReachTarget),
      uniqueOtherPredAux nl targetIdx idx rbs (some (p0, rt0)) = some (p, rt) →
      (∀ rb ∈ rbs, rb.find? (nl + targetIdx) = none) ∧ p0 = p ∧ rt0 = rt
  | _, [], _, _, _, _, h => by cases h; exact ⟨(fun _ hm => nomatch hm), rfl, rfl⟩
  | idx, rb :: rest, p0, p, rt0, rt, h => by
    dsimp only [uniqueOtherPredAux] at h; cases hrb : rb.find? (nl + targetIdx) with
    | none =>
      rw [hrb] at h; obtain ⟨hrest, hp, hrt⟩ :=
        uniqueOtherPredAux_acc_none nl targetIdx (idx + 1) rest p0 p rt0 rt h
      exact ⟨fun _ hr => by cases hr with | head => exact hrb | tail _ h => exact hrest _ h,
        hp, hrt⟩
    | some _ => rw [hrb] at h; by_cases hp : (idx == targetIdx) = true <;> simp [hp] at h
theorem uniqueOtherPredAux_spec (nl targetIdx : Nat) :
    ∀ (idx : Nat) (rbs : List (Trie ReachTarget)) (acc : Option (Nat × ReachTarget))
      (p : Nat) (rt : ReachTarget), uniqueOtherPredAux nl targetIdx idx rbs acc = some (p, rt) →
      (∀ rb ∈ rbs, rb.find? (nl + targetIdx) = none) ∨
        (idx ≤ p ∧ p < idx + rbs.length ∧ p ≠ targetIdx ∧ acc = none ∧
          ∃ (hlt : p - idx < rbs.length), (rbs[p - idx]'hlt).find? (nl + targetIdx) = some rt ∧
            ∀ q (hq : q < rbs.length), q ≠ p - idx → (rbs[q]'hq).find? (nl + targetIdx) = none)
  | _, [], _, _, _, h => Or.inl (fun _ hm => nomatch hm)
  | idx, rb :: rest, acc, p, rt, h => by
    dsimp only [uniqueOtherPredAux] at h; cases hrb : rb.find? (nl + targetIdx) with
    | none =>
      rw [hrb] at h; rcases uniqueOtherPredAux_spec nl targetIdx (idx + 1) rest acc p rt h with
        hnone | ⟨hle, hlt, hne, rfl, _, hfind, hothers⟩
      · exact Or.inl fun _ hr => by cases hr with | head => exact hrb | tail _ h => exact hnone _ h
      · refine Or.inr ⟨by omega, by simp; omega, hne, rfl, by simp; omega,
          by simpa [show p - idx = (p - (idx + 1)) + 1 by omega] using hfind, fun q hq hqn => ?_⟩
        cases q with
        | zero => exact hrb | succ q' => exact hothers q' (by simp at hq; omega) (by omega)
    | some rt0 =>
      rw [hrb] at h; by_cases hp : (idx == targetIdx) = true
      · simp [hp] at h
      · simp only [hp, Bool.false_eq_true, ↓reduceIte] at h; cases acc with
        | some _ => cases h
        | none =>
          obtain ⟨hnone, rfl, rfl⟩ :=
            uniqueOtherPredAux_acc_none nl targetIdx (idx + 1) rest idx p rt0 rt h
          refine Or.inr ⟨Nat.le_refl _, by simp, fun heq => hp (beq_iff_eq.2 heq), rfl, by simp,
            by simpa using hrb, fun q hq hqn => ?_⟩
          cases q with
          | zero => exact absurd (Nat.sub_self idx).symm hqn
          | succ _ => exact hnone _ (List.getElem_mem _)
theorem analyzeMem_reach_sum {rs : List Ty} :
    ∀ (next nl : Nat) (bo : BaseOffMap) (ic : List SymImmEntry) (e : Expr K KL rs)
      (inv : List InvEntry) (lvl : Nat) (rt : ReachTarget),
      (analyzeMem next nl bo ic e).2.1.find? lvl = some rt →
      SummaryPreserves (analyzeMem next nl bo ic e).1 inv → SummaryPreserves rt.sum inv
  | next, nl, bo, ic, .let_ _ _, inv, lvl, rt, hf, hsp =>
    analyzeMem_reach_sum (next + _) nl _ ic _ inv lvl rt hf hsp
  | next, nl, bo, ic, .load _ _ _, inv, lvl, rt, hf, hsp =>
    analyzeMem_reach_sum (next + 1) nl bo ic _ inv lvl rt hf hsp
  | next, nl, bo, ic, .store _ _ k, inv, lvl, rt, hf, hsp => by
    dsimp only [analyzeMem] at hf hsp; rw [trieMap_find?] at hf
    rcases Option.map_eq_some_iff.1 hf with ⟨rt', hrt', rfl⟩
    obtain ⟨hw, hsp'⟩ := SummaryPreserves.addWrite.1 hsp
    exact SummaryPreserves.addWrite.2
      ⟨hw, analyzeMem_reach_sum next nl bo _ k inv lvl rt' hrt' hsp'⟩
  | _, _, _, _, .call _ _ _, _, _, _, hf, hsp => by
    dsimp only [analyzeMem] at hf hsp; rw [trieMap_find?] at hf
    rcases Option.map_eq_some_iff.1 hf with ⟨_, _, rfl⟩; exact fun e he => False.elim (hsp e he)
  | next, nl, bo, ic, .jnz _ t e, inv, lvl, rt, hf, hsp => by
    dsimp only [analyzeMem] at hf hsp; rw [trieMergeWith_find?] at hf
    obtain ⟨hspt, hspe⟩ := SummaryPreserves.join.1 hsp
    cases ht : (analyzeMem next nl bo ic t).2.1.find? lvl <;>
      cases he : (analyzeMem next nl bo ic e).2.1.find? lvl <;> rw [ht, he] at hf <;> cases hf
    · exact analyzeMem_reach_sum next nl bo ic e inv lvl rt he hspe
    · exact analyzeMem_reach_sum next nl bo ic t inv lvl rt ht hspt
    · exact SummaryPreserves.join.2 ⟨analyzeMem_reach_sum next nl bo ic t inv lvl _ ht hspt,
        analyzeMem_reach_sum next nl bo ic e inv lvl _ he hspe⟩
  | _, _, _, _, .jump _ _, _, _, _, hf, _ => by
    dsimp only [analyzeMem] at hf; rw [Trie.find?_insert] at hf
    split at hf
    · cases hf; intro _ _ _ hw; nomatch hw
    · cases hf
  | _, _, _, _, .ret _, _, _, _, hf, _ | _, _, _, _, .exit _ _, _, _, _, hf, _
  | _, _, _, _, .hlt, _, _, _, hf, _ => by cases hf
  | next, nl, bo, ic, .group (sig := sig) bodies k, inv, lvl, rt, hf, hsp => by
    dsimp only [analyzeMem, combineGroupReach] at hf hsp; rw [trieEraseRange_find?] at hf
    split at hf
    · cases hf
    · rw [trieMergeWith_find?, trieMap_find?] at hf
      let ls := Tup.levels sig nl; let nl' := nl + sig.length
      cases hrb : ((analyzeMemB next nl' bo (bodies ls)).2.1.foldl
          (trieMergeWith ReachTarget.join) .empty).find? lvl with
      | some _ => rw [hrb] at hf; cases hrk : (analyzeMem next nl' bo ic (k ls)).2.1.find? lvl <;>
          rw [hrk] at hf <;> cases hf <;> exact hsp
      | none =>
        rw [hrb] at hf
        exact analyzeMem_reach_sum next nl' bo ic (k ls) inv lvl rt hf
          (SummaryPreserves.join.1 hsp).2

/-- Collect all `preInvOf` invariants for outer labels reachable in `rb`. -/
def collectReachInv (rb : Trie ReachTarget) (preInvOf : Nat → List InvEntry) :
    Ctx Cont LCont → List InvEntry
  | [] => []
  | p :: D =>
    if (rb.find? p.2.2.1).isSome then preInvOf p.2.2.1 ++ collectReachInv rb preInvOf D
    else collectReachInv rb preInvOf D
theorem collectReachInv_all (P : List InvEntry → Prop)
    (hNil : P []) (hApp : ∀ a b, P (a ++ b) ↔ P a ∧ P b)
    (rb : Trie ReachTarget) (preInvOf : Nat → List InvEntry) :
    ∀ (D : Ctx Cont LCont), P (collectReachInv rb preInvOf D) ↔
      ∀ p ∈ D, (rb.find? p.2.2.1).isSome = true → P (preInvOf p.2.2.1)
  | [] => ⟨(fun _ _ hp => nomatch hp), (fun _ => hNil)⟩
  | p :: D => by
    dsimp only [collectReachInv]
    cases h : (rb.find? p.2.2.1).isSome with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, List.mem_cons, collectReachInv_all P hNil hApp]
      exact ⟨fun hd q hq hqb => hq.elim (fun he => by rw [he, h] at hqb; cases hqb) (hd q · hqb),
        fun hd q hq => hd q (Or.inr hq)⟩
    | true =>
      simp only [↓reduceIte, List.mem_cons, hApp, collectReachInv_all P hNil hApp]
      exact ⟨fun ⟨hp, hD⟩ q hq hqb => hq.elim (fun he => he ▸ hp) (hD q · hqb),
        fun hd => ⟨hd p (Or.inl rfl) h, fun q hq => hd q (Or.inr hq)⟩⟩

/-- Per-target label invariant guarded by reaching map `r`, enclosing `frame`, fixed
`preInvOf`, and `immInvOf`. -/
public def ReachDGood (frame : List InvEntry) (preInvOf immInvOf : Nat → List InvEntry)
    (r : Trie ReachTarget) (D : Ctx Cont LCont) : Prop :=
  ∀ p ∈ D, ∀ rt, r.find? p.2.2.1 = some rt →
    SummaryPreserves rt.sum (preInvOf p.2.2.1 ++ frame) ∧ ImmReqSat rt.imm (immInvOf p.2.2.1) ∧
    (∀ xs m, InvMemGood (preInvOf p.2.2.1) m → InvMemGood (immInvOf p.2.2.1) m →
      InvMemGood frame m → p.2.2.2 xs m → p.2.1 xs m)
private theorem memLoadSweep_load' {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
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

/-- Wrap a group's continuations `Js` with per-block precondition `P (base + idx) m'`. -/
private def mkGroupJs (P : Nat → Mem 64 → Prop) :
    {sig : List (List Ty)} → Nat → Tup Cont sig → Tup Cont sig
  | [], _, () => ()
  | _ :: _, base, (J, Js') => ((fun xs m' => P base m' → J xs m'), mkGroupJs P (base + 1) Js')
private theorem mkGroupJs_get (P : Nat → Mem 64 → Prop) :
    {sig : List (List Ty)} → (base : Nat) → (JsA : Tup Cont sig) →
    {ts : List Ty} → (j : Member ts sig) →
    (mkGroupJs P base JsA).get j = fun xs m' => P (base + memberIdx j) m' → JsA.get j xs m'
  | _ :: _, _, (_, _), _, .here => rfl
  | _ :: _, base, (_, JsR), _, .there j' => by
    change (mkGroupJs P (base + 1) JsR).get j' = _
    rw [mkGroupJs_get P (base + 1) JsR j', Nat.add_assoc, Nat.add_comm 1]; rfl
private theorem mem_zip_tagConts_mkGroupJs (P : Nat → Mem 64 → Prop) :
    {sig : List (List Ty)} → (base n0 : Nat) → (JsA : Tup Cont sig) →
    ∀ p ∈ Tup.zip JsA (tagConts n0 (mkGroupJs P base JsA)),
      ∀ xs m', P (base + (p.2.2.1 - n0)) m' → p.2.2.2 xs m' → p.2.1 xs m'
  | [], _, _, (), _, hp => nomatch hp
  | _ :: _, base, n0, (_, JsR), p, hp => by
    dsimp only [mkGroupJs, tagConts, Tup.zip] at hp; cases hp with
    | head =>
      intro xs m' hpre hJ; dsimp only at hpre
      simpa [Nat.sub_self, Nat.add_zero] using
        hJ (by simpa [Nat.sub_self, Nat.add_zero] using hpre)
    | tail _ hp =>
      intro xs m' hpre hJ
      have hb := mem_zip_tagConts_bounds (n0 + 1) JsR (mkGroupJs P (base + 1) JsR) p hp
      exact mem_zip_tagConts_mkGroupJs P (base + 1) (n0 + 1) JsR p hp xs m'
        ((show (base + 1) + (p.2.2.1 - (n0 + 1)) = base + (p.2.2.1 - n0) by omega) ▸ hpre) hJ
private theorem planForBlock_extra_flt (next nl : Nat) (rk rbAll : Trie ReachTarget)
    (sb sk : MemSummary) (blockRBs : List (Trie ReachTarget)) (idx : Nat) :
    ∀ e ∈ (planForBlock next nl rk rbAll sb sk blockRBs idx).extra, e.ak.FLt next := by
  intro e he
  cases hrb : rbAll.find? (nl + idx) <;> simp only [planForBlock, hrb] at he
  · cases hrk : rk.find? (nl + idx) with
    | none => simp [hrk] at he
    | some _ => simp only [hrk, List.mem_filter, MemAddrKey.fltBool_iff_FLt] at he; exact he.2
  · split at he
    · split at he
      · simp only [List.mem_filter, MemAddrKey.fltBool_iff_FLt] at he; exact he.2
      · cases he
    · cases he
private theorem immReqSat_of_filter (next : Nat) (ρ : FEnv) (imms? : Option (List SymImmEntry)) :
    ImmReqSat imms? (immToInv ρ ((imms?.getD []).filter (·.ak.fltBool next))) := by
  cases imms? with
  | none => rfl
  | some _ => intro r hr; simp only [immToInv, List.mem_map, List.mem_filter] at hr
              rcases hr with ⟨_, ⟨he, _⟩, rfl⟩; exact he
private theorem immReqSat_nil {α : Option (List SymImmEntry)} : ImmReqSat α [] := by
  cases α <;> first | rfl | exact fun _ hm => nomatch hm
private theorem memberOfIdx {sig : List (List Ty)} :
    ∀ {pIdx : Nat}, pIdx < sig.length → ∃ (tsP : List Ty) (mP : Member tsP sig), memberIdx mP = pIdx
  | 0, h => match sig, h with | ts :: _, _ => ⟨ts, .here, rfl⟩
  | _ + 1, h => match sig, h with
    | _ :: rest, h => let ⟨tsP, mP, hm⟩ := memberOfIdx (sig := rest) (Nat.succ_lt_succ_iff.1 h)
                      ⟨tsP, .there mP, congrArg Nat.succ hm⟩
private theorem singDisj_iff (ρ : FEnv) (s : MemSummary) (ce : CacheEntry Val) :
    SummaryPreserves s [⟨ce.ak, ce.ak.eval ρ, ce.ty, ce.val.val⟩] ↔
      summaryDisjointEntry s ce = true := by
  cases s <;> simp [SummaryPreserves, summaryDisjointEntry, entryDisjointWrite]
private theorem planForBlock_entryOrC {rs : List Ty} (next nl : Nat) (ρ : FEnv)
    (baseOffK : BaseOffMap) (immCache : List SymImmEntry) (kk : Expr K KL rs)
    (sb : MemSummary) (ce : CacheEntry Val)
    (hce : SummaryPreserves (sb.join (analyzeMem next nl baseOffK immCache kk).1)
      [⟨ce.ak, ce.ak.eval ρ, ce.ty, ce.val.val⟩]) (idx : Nat) :
    SummaryPreserves (match (analyzeMem next nl baseOffK immCache kk).2.1.find? idx with
        | none => sb.join (analyzeMem next nl baseOffK immCache kk).1 | some rt => rt.sum)
      [⟨ce.ak, ce.ak.eval ρ, ce.ty, ce.val.val⟩] := by
  cases hrk : (analyzeMem next nl baseOffK immCache kk).2.1.find? idx with
  | none => exact hce
  | some rt =>
    exact analyzeMem_reach_sum next nl baseOffK immCache kk _ idx rt hrk
      (SummaryPreserves.join.1 hce).2
private theorem planForBlock_mono {rs : List Ty} {sig : List (List Ty)}
    (next nl : Nat) (ρ : FEnv) (baseOffK : BaseOffMap) (immCache : List SymImmEntry)
    (ls : Tup KL sig) (bk : Tup KL sig → Blocks K KL rs sig) (kk : Expr K KL rs)
    (ce : CacheEntry Val) :
    let resB := analyzeMemB next (nl + sig.length) baseOffK (bk ls)
    let resK := analyzeMem next (nl + sig.length) baseOffK immCache kk
    let rbAll := resB.2.1.foldl (trieMergeWith ReachTarget.join) .empty
    summaryDisjointEntry (resB.1.join resK.1) ce = true →
    ∀ idx, summaryDisjointEntry
      (planForBlock next nl resK.2.1 rbAll resB.1 resK.1 resB.2.1 idx).preSum ce = true := by
  intro resB resK rbAll hsub idx; rw [← singDisj_iff ρ] at hsub ⊢
  have hEC := planForBlock_entryOrC next (nl + sig.length) ρ baseOffK immCache kk resB.1 ce hsub
  dsimp only [planForBlock]
  cases hrb : rbAll.find? (nl + idx) with
  | none =>
    cases hrk : resK.2.1.find? (nl + idx) <;>
      (have h1 := hEC (nl + idx); rw [hrk] at h1; exact h1)
  | some _ =>
    cases hrk : resK.2.1.find? (nl + idx) with
    | some _ => exact hsub
    | none =>
      cases hup : uniqueOtherPredAux nl idx 0 resB.2.1 none with
      | none => exact hsub
      | some prt =>
        rcases prt with ⟨pIdx, rt_pi⟩; dsimp only; split
        · rcases uniqueOtherPredAux_spec nl idx 0 resB.2.1 none pIdx rt_pi hup with
            hnone | ⟨_, hplt, _, _, _, hfind, _⟩
          · rcases (foldl_trieMergeWith_some resB.2.1 (nl + idx) .empty).2
                (by rw [hrb]; rfl) with hf | ⟨rb0, hmem0, hs0⟩
            · exact Bool.noConfusion hf
            · rw [hnone rb0 hmem0] at hs0; exact Bool.noConfusion hs0
          · have hplt' : pIdx < resB.2.1.length := by simpa [Nat.sub_zero] using hplt
            have hfind' : resB.2.1[pIdx].find? (nl + idx) = some rt_pi := by simpa using hfind
            obtain ⟨tsP, mP, hmP⟩ :=
              memberOfIdx (analyzeMemB_reach_len next (nl + sig.length) baseOffK (bk ls) ▸ hplt')
            have hgetR := analyzeMemB_get_reach next (nl + sig.length) baseOffK (bk ls) mP
            rw [hmP] at hgetR
            have heqRb : resB.2.1[pIdx] = (analyzeMem (next + tsP.length) (nl + sig.length)
                baseOffK [] ((bk ls).get mP (Tup.levels tsP next))).2.1 := by
              simpa using (List.getElem_eq_iff _).2 hgetR
            rw [heqRb] at hfind'
            have hrtSP := analyzeMem_reach_sum (next + tsP.length) (nl + sig.length) baseOffK []
              _ _ _ _ hfind' (analyzeMemB_get_summary next (nl + sig.length) baseOffK (bk ls) mP
                (SummaryPreserves.join.1 hsub).1)
            have hEp := hEC (nl + pIdx)
            cases rbAll.find? (nl + pIdx) with
            | some _ => exact SummaryPreserves.join.2 ⟨hsub, hrtSP⟩
            | none =>
              dsimp only; cases hrkp : resK.2.1.find? (nl + pIdx) <;>
                (rw [hrkp] at hEp; exact SummaryPreserves.join.2 ⟨hEp, hrtSP⟩)
        · exact hsub
private theorem planForBlock_reachB {rs : List Ty} {sig : List (List Ty)}
    (next nl : Nat) (ρ : FEnv) (baseOffK : BaseOffMap)
    (ls : Tup KL sig) (bk : Tup KL sig → Blocks K KL rs sig)
    (rk : Trie ReachTarget) (sk : MemSummary) (cache : List (CacheEntry Val))
    {ts : List Ty} (i : Member ts sig) (jIdx : Nat) (_hj : jIdx < sig.length) (rt : ReachTarget) :
    let resB := analyzeMemB next (nl + sig.length) baseOffK (bk ls)
    let rbAll := resB.2.1.foldl (trieMergeWith ReachTarget.join) .empty
    let blkK := (bk ls).get i (Tup.levels ts next)
    let planOf (idx : Nat) := planForBlock next nl rk rbAll resB.1 sk resB.2.1 idx
    (analyzeMem (next + ts.length) (nl + sig.length) baseOffK [] blkK).2.1.find?
        (nl + jIdx) = some rt →
    (∀ idx (ce : CacheEntry Val), summaryDisjointEntry (resB.1.join sk) ce = true →
        summaryDisjointEntry (planOf idx).preSum ce = true) →
    ∀ m', InvMemGood (cacheToInv ρ (filterCacheSummary (planOf (memberIdx i)).preSum cache)) m' →
      SummaryPreserves rt.sum (cacheToInv ρ (filterCacheSummary (planOf jIdx).preSum cache)) ∧
        ImmReqSat rt.imm (immToInv ρ (planOf jIdx).extra) ∧
        InvMemGood (cacheToInv ρ (filterCacheSummary (planOf jIdx).preSum cache)) m' := by
  intro resB rbAll blkK planOf hfindJ hMono m' hpreM
  let preI (idx : Nat) := cacheToInv ρ (filterCacheSummary (planOf idx).preSum cache)
  change ∀ idx, _ at hMono
  have hFiltMono : ∀ idx, InvMemGood (preI idx) m' →
      InvMemGood (cacheToInv ρ (filterCacheSummary (resB.1.join sk) cache)) m' := by
    intro idx hm' _ he
    simp only [cacheToInv, filterCacheSummary, List.mem_map, List.mem_filter] at he
    rcases he with ⟨ce, ⟨hmem, hdisj⟩, rfl⟩
    exact hm' _ (List.mem_map.2 ⟨ce, List.mem_filter.2 ⟨hmem, hMono idx ce hdisj⟩, rfl⟩)
  have hrbSome := analyzeMemB_get_rbAll next (nl + sig.length) baseOffK (bk ls) i hfindJ
  have hcaseC : (planOf jIdx).preSum = resB.1.join sk → (planOf jIdx).extra = [] →
      SummaryPreserves rt.sum (preI jIdx) ∧
        ImmReqSat rt.imm (immToInv ρ (planOf jIdx).extra) ∧ InvMemGood (preI jIdx) m' := by
    intro hpreEq hexEq; rw [show preI jIdx = cacheToInv ρ
        (filterCacheSummary (resB.1.join sk) cache) by simp [preI, hpreEq], hexEq]
    exact ⟨analyzeMem_reach_sum (next + ts.length) (nl + sig.length) baseOffK [] blkK _
        (nl + jIdx) rt hfindJ (analyzeMemB_get_summary next (nl + sig.length) baseOffK (bk ls) i
          (SummaryPreserves.join.1 (SummaryPreserves.filterSummary ρ (resB.1.join sk) cache)).1),
      immReqSat_nil, hFiltMono (memberIdx i) hpreM⟩
  cases hrb : rbAll.find? (nl + jIdx) with
  | none => rw [hrb] at hrbSome; cases hrbSome
  | some _ =>
    cases hrkj : rk.find? (nl + jIdx) with
    | some _ =>
      exact hcaseC (by simp [planOf, planForBlock, hrb, hrkj])
        (by simp [planOf, planForBlock, hrb, hrkj])
    | none =>
      cases hup : uniqueOtherPredAux nl jIdx 0 resB.2.1 none with
      | none =>
        exact hcaseC (by simp [planOf, planForBlock, hrb, hrkj, hup])
          (by simp [planOf, planForBlock, hrb, hrkj, hup])
      | some prt =>
        rcases prt with ⟨pIdx, rt_pj⟩
        by_cases hcond : ((rk.find? (nl + pIdx)).isSome ||
            (uniqueOtherPredAux nl pIdx 0 resB.2.1 none).isNone) = true
        · rcases uniqueOtherPredAux_spec nl jIdx 0 resB.2.1 none pIdx rt_pj hup with
            hnone | ⟨_, _, _, _, _, hfindP, hothers⟩
          · have hmemRb := hnone _ (List.mem_of_getElem?
              (analyzeMemB_get_reach next (nl + sig.length) baseOffK (bk ls) i))
            rw [hfindJ] at hmemRb; cases hmemRb
          · have hgetR := analyzeMemB_get_reach next (nl + sig.length) baseOffK (bk ls) i
            have hltI : memberIdx i < resB.2.1.length := by
              rw [analyzeMemB_reach_len]; exact memberIdx_lt i
            have heqE : resB.2.1[memberIdx i]'hltI =
                (analyzeMem (next + ts.length) (nl + sig.length) baseOffK [] blkK).2.1 :=
              (List.getElem_eq_iff _).2 hgetR
            have heqIdx : memberIdx i = pIdx := by
              by_cases heq : memberIdx i = pIdx; exact heq
              have h0 := hothers (memberIdx i) hltI heq; rw [heqE, hfindJ] at h0; cases h0
            subst heqIdx
            have hfindP' : (resB.2.1[memberIdx i]'hltI).find? (nl + jIdx) = some rt_pj := by
              simpa using hfindP
            rw [heqE, hfindJ, Option.some.injEq] at hfindP'; subst hfindP'
            have hprePl : (planOf jIdx).preSum =
                (match rbAll.find? (nl + memberIdx i) with
                  | none => match rk.find? (nl + memberIdx i) with
                    | none => resB.1.join sk | some rt => rt.sum
                  | some _ => resB.1.join sk).join rt.sum := by
              dsimp only [planOf, planForBlock]; simp [hrb, hrkj, hup, hcond]
              cases rbAll.find? (nl + memberIdx i) <;> cases rk.find? (nl + memberIdx i) <;> rfl
            have hexPl : (planOf jIdx).extra = (rt.imm.getD []).filter (·.ak.fltBool next) := by
              dsimp only [planOf, planForBlock]; simp [hrb, hrkj, hup, hcond]
            refine ⟨by rw [hprePl]; exact (SummaryPreserves.join.1
                (SummaryPreserves.filterSummary ρ _ cache)).2,
              by rw [hexPl]; exact immReqSat_of_filter next ρ rt.imm, fun _ he => ?_⟩
            obtain ⟨ce, hmemCe, rfl⟩ := SummaryPreserves.of_filter_join_left (by rwa [hprePl] at he)
            simp only [filterCacheSummary, List.mem_filter] at hmemCe
            refine hpreM _ (List.mem_map.2 ⟨ce, List.mem_filter.2 ⟨hmemCe.1, ?_⟩, rfl⟩)
            dsimp only [planOf, planForBlock] at hmemCe ⊢
            cases hrbI : rbAll.find? (nl + memberIdx i) with
            | none => simp only [hrbI] at hmemCe ⊢; cases hrkm : rk.find? (nl + memberIdx i) <;>
                simp only [hrkm] at hmemCe ⊢ <;> exact hmemCe.2
            | some _ => cases hrkI : rk.find? (nl + memberIdx i) with
              | some _ => simp only [hrbI] at hmemCe ⊢; exact hmemCe.2
              | none => cases hupI : uniqueOtherPredAux nl (memberIdx i) 0 resB.2.1 none with
                | none => simp only [hrbI] at hmemCe ⊢; exact hmemCe.2 | some _ => simp_all
        · exact hcaseC (by dsimp only [planOf, planForBlock]; simp [hrb, hrkj, hup, hcond])
            (by dsimp only [planOf, planForBlock]; simp [hrb, hrkj, hup, hcond])
private theorem memLoad_wp_jnz_arm {next : Nat} {ρ : FEnv}
    {preInvOf immInvOf : Nat → List InvEntry} {frame : List InvEntry} {D : Ctx Cont LCont}
    {rA rJ : Trie ReachTarget} (hSub : ∀ {lvl : Nat} {rt : ReachTarget},
      rA.find? lvl = some rt → ∃ rtJ, rJ.find? lvl = some rtJ ∧ (rtJ = rt ∨
        (∃ rt2, rtJ = ReachTarget.join rt rt2) ∨ ∃ rt1, rtJ = ReachTarget.join rt1 rt))
    (hInvK : ∀ p ∈ D, rJ.find? p.2.2.1 ≠ none →
      InvKeysGood ρ next (preInvOf p.2.2.1) ∧ InvKeysGood ρ next (immInvOf p.2.2.1))
    (hD : ReachDGood frame preInvOf immInvOf rJ D)
    {m : Mem 64} (hInvM : ∀ p ∈ D, rJ.find? p.2.2.1 ≠ none → InvMemGood (preInvOf p.2.2.1) m) :
    (∀ p ∈ D, rA.find? p.2.2.1 ≠ none →
      InvKeysGood ρ next (preInvOf p.2.2.1) ∧ InvKeysGood ρ next (immInvOf p.2.2.1)) ∧
    ReachDGood frame preInvOf immInvOf rA D ∧
    (∀ p ∈ D, rA.find? p.2.2.1 ≠ none → InvMemGood (preInvOf p.2.2.1) m) := by
  have hNe : ∀ {p : Σ ts, Cont ts × LCont ts}, rA.find? p.2.2.1 ≠ none → rJ.find? p.2.2.1 ≠ none :=
    fun {p} hf => by cases hft : rA.find? p.2.2.1 with
    | none => exact absurd hft hf | some _ => obtain ⟨_, hJ, _⟩ := hSub hft; rw [hJ]; simp
  refine ⟨fun p hp hf => hInvK p hp (hNe hf), fun p hp rt hft => ?_,
    fun p hp hf => hInvM p hp (hNe hf)⟩
  obtain ⟨rtJ, hJ, hcase⟩ := hSub hft; obtain ⟨hspJ, himmJ, hcont⟩ := hD p hp rtJ hJ
  rcases hcase with rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩
  · exact ⟨hspJ, himmJ, hcont⟩
  · exact ⟨(SummaryPreserves.join.1 hspJ).1, by rw [himmJ]; exact immReqSat_nil, hcont⟩
  · exact ⟨(SummaryPreserves.join.1 hspJ).2, by rw [himmJ]; exact immReqSat_nil, hcont⟩

/-- Induction hypothesis for `memLoad_wp`. -/
public abbrev MemLoadWPHyp (Γ : Env) {rs : List Ty} (Q : Post rs) (X : XPost)
    (G : Ctx (MVal Val) Val) (D : Ctx Cont LCont) (e₁ : Expr (MVal Val) Cont rs)
    (eL : Expr Val LCont rs) : Prop :=
  ∀ {Gk : Ctx K Val} {Dk : Ctx KL LCont} {G₂ : Ctx Val Val} {D₂ : Ctx Cont LCont}
    (next nl : Nat) (ρ : FEnv) (baseOff baseOffK : BaseOffMap)
    (immCache : List SymImmEntry) (cache : List (CacheEntry Val))
    (preInvOf immInvOf : Nat → List InvEntry) (frame : List InvEntry)
    (ek : Expr K KL rs) (e₂ : Expr Val Cont rs),
    Wf Gk Dk ek eL → Wf G₂ D₂ e₂ eL → KGood ρ next Gk → MGood ρ next G → EqG G₂ → EqD D₂ →
    KLGood nl Dk → MLDGood nl D → BaseOffGood ρ next baseOff → BaseOffGood ρ next baseOffK →
    InvKeysGood ρ next frame → SummaryPreserves (analyzeMem next nl baseOffK immCache ek).1 frame →
    (∀ p ∈ D, (analyzeMem next nl baseOffK immCache ek).2.1.find? p.2.2.1 ≠ none →
      InvKeysGood ρ next (preInvOf p.2.2.1) ∧ InvKeysGood ρ next (immInvOf p.2.2.1)) →
    ReachDGood frame preInvOf immInvOf (analyzeMem next nl baseOffK immCache ek).2.1 D →
    ∀ m, MemCacheGood ρ next cache m → ImmGood ρ next immCache m → InvMemGood frame m →
      (∀ p ∈ D, (analyzeMem next nl baseOffK immCache ek).2.1.find? p.2.2.1 ≠ none →
        InvMemGood (preInvOf p.2.2.1) m) →
      wp Γ Q X e₂ m →
      wp Γ Q X (memLoadSweep next baseOff cache (analyzeMem next nl baseOffK immCache ek).2.2 e₁) m
private theorem reachDGood_outer_step {sum : MemSummary} {preI outerList frame immI : List InvEntry}
    {immO : Option (List SymImmEntry)} {ts : List Ty} {J₁ J₂ : Cont ts}
    (hsp_out : SummaryPreserves sum outerList) (hsp_pf : SummaryPreserves sum (preI ++ frame))
    (himmS : ImmReqSat immO immI)
    (hcont : ∀ xs m, InvMemGood preI m → InvMemGood immI m → InvMemGood frame m →
      J₂ xs m → J₁ xs m) :
    SummaryPreserves sum (preI ++ (outerList ++ frame)) ∧ ImmReqSat immO immI ∧
      (∀ xs m, InvMemGood preI m → InvMemGood immI m → InvMemGood (outerList ++ frame) m →
        J₂ xs m → J₁ xs m) := by
  rw [SummaryPreserves.append] at hsp_pf
  exact ⟨SummaryPreserves.append.2 ⟨hsp_pf.1, SummaryPreserves.append.2 ⟨hsp_out, hsp_pf.2⟩⟩,
    himmS, fun xs' m'' hpre'' himm'' hfr'' hJ =>
      hcont xs' m'' hpre'' himm'' (InvMemGood.append.1 hfr'').2 hJ⟩
private theorem memLoad_wp_group {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {G : Ctx (MVal Val) Val} {D : Ctx Cont LCont} {sig : List (List Ty)}
    {b₁ : Tup Cont sig → Blocks (MVal Val) Cont rs sig}
    {bL : Tup LCont sig → Blocks Val LCont rs sig}
    {k₁ : Tup Cont sig → Expr (MVal Val) Cont rs}
    {kL : Tup LCont sig → Expr Val LCont rs}
    (ihb : ∀ Js₁ Js₂ {ts} (i : Member ts sig) (xs₁ : Tup (MVal Val) ts) xs₂,
      MemLoadWPHyp Γ Q X (xs₁.zip xs₂ ++ G) (Js₁.zip Js₂ ++ D)
        ((b₁ Js₁).get i xs₁) ((bL Js₂).get i xs₂))
    (ihk : ∀ Js₁ Js₂, MemLoadWPHyp Γ Q X G (Js₁.zip Js₂ ++ D) (k₁ Js₁) (kL Js₂)) :
    MemLoadWPHyp Γ Q X G D (.group b₁ k₁) (.group bL kL) := by
  intro Gk Dk G₂ D₂ next nl ρ baseOff baseOffK immCache cache preInvOf immInvOf frame ek e₂
    hwk hw2 hGk hG hG2 hD2 hKL hDn hbo hboK hfrK hfrSP hInvK hD m hcM himm hfrM hInvM hw
  rcases hwk.rhs_group with ⟨bk, kk, rfl, hbk, hkk⟩
  rcases hw2.rhs_group with ⟨b₂, k₂, rfl, hb2, hk2⟩
  dsimp only [analyzeMem, memLoadSweep, applySeed,
    mstGroupB, mstGroupK, wp] at hfrSP hInvK hD hInvM hw ⊢
  intro Js hclosed
  let ls := Tup.levels sig nl; let nl' := nl + sig.length
  let resB := analyzeMemB next nl' baseOffK (bk ls); let sb := resB.1; let blockRBs := resB.2.1
  let rbAll := blockRBs.foldl (trieMergeWith ReachTarget.join) .empty
  let resK := analyzeMem next nl' baseOffK immCache (kk ls); let sk := resK.1; let rk := resK.2.1
  let planOf (idx : Nat) := planForBlock next nl rk rbAll sb sk blockRBs idx
  let preI (idx : Nat) := cacheToInv ρ (filterCacheSummary (planOf idx).preSum cache)
  let immI (idx : Nat) := immToInv ρ (planOf idx).extra
  let outerList := collectReachInv rbAll preInvOf D; let frame' := outerList ++ frame
  let preOf (lvl : Nat) := if nl ≤ lvl ∧ lvl < nl' then preI (lvl - nl) else preInvOf lvl
  let immOf (lvl : Nat) := if nl ≤ lvl ∧ lvl < nl' then immI (lvl - nl) else immInvOf lvl
  let preBlockOk (idx : Nat) (m' : Mem 64) : Prop :=
    InvMemGood (preI idx) m' ∧ InvMemGood (immI idx) m' ∧ InvMemGood frame' m'
  let Js' := mkGroupJs preBlockOk 0 Js; let JsL := tagConts nl Js'
  have hKL' := hKL.append_levels Js'; have hD2' := hD2.append_tag nl Js'
  have hDn' := hDn.append_tag Js Js'; have hbounds := mem_zip_tagConts_bounds nl Js Js'
  have hmemJs := fun p hp xs m' hpre hJ => mem_zip_tagConts_mkGroupJs preBlockOk 0 nl Js p hp xs m'
    (by simpa [Nat.zero_add] using hpre) hJ
  have hReachOut_eq : ∀ p ∈ D, (combineGroupReach nl sig.length sb sk rbAll rk).find? p.2.2.1 =
      if (rbAll.find? p.2.2.1).isSome then some ⟨sb.join sk, none⟩ else rk.find? p.2.2.1 := by
    intro p hp; dsimp only [combineGroupReach]; rw [trieEraseRange_find?]
    have hlt := hDn p hp
    simp only [show ¬ (nl ≤ p.2.2.1 ∧ p.2.2.1 < nl + sig.length) by omega, ↓reduceIte,
      trieMergeWith_find?, trieMap_find?]
    cases rbAll.find? p.2.2.1 <;> cases rk.find? p.2.2.1 <;> rfl
  have hReachOut_some : ∀ p ∈ D, (rbAll.find? p.2.2.1).isSome = true →
      (combineGroupReach nl sig.length sb sk rbAll rk).find? p.2.2.1 = some ⟨sb.join sk, none⟩ :=
    fun p hp hrb => by rw [hReachOut_eq p hp, hrb]; rfl
  have hOuterK : InvKeysGood ρ next outerList :=
    (collectReachInv_all (InvKeysGood ρ next) (fun _ h => nomatch h)
      (fun _ _ => InvKeysGood.append) rbAll preInvOf D).2 fun p hp hrb =>
        (hInvK p hp (by rw [hReachOut_some p hp hrb]; simp)).1
  have hFrameK' := InvKeysGood.append.2 ⟨hOuterK, hfrK⟩
  have hOuterM : InvMemGood outerList m :=
    (collectReachInv_all (fun inv => InvMemGood inv m) (fun _ h => nomatch h)
      (fun _ _ => InvMemGood.append) rbAll preInvOf D).2 fun p hp hrb =>
        hInvM p hp (by rw [hReachOut_some p hp hrb]; simp)
  have hFrameM' := InvMemGood.append.2 ⟨hOuterM, hfrM⟩
  have hOuterSP : SummaryPreserves (sb.join sk) outerList :=
    (collectReachInv_all (SummaryPreserves (sb.join sk)) (fun _ h => nomatch h)
      (fun _ _ => SummaryPreserves.append) rbAll preInvOf D).2 fun p hp hrb =>
        (SummaryPreserves.append.1 (hD p hp _ (hReachOut_some p hp hrb)).1).1
  have hFrameSP' := SummaryPreserves.append.2 ⟨hOuterSP, hfrSP⟩
  have hPlan_flt := planForBlock_extra_flt next nl rk rbAll sb sk blockRBs
  have hInvKeys_plan : ∀ idx, InvKeysGood ρ next (preI idx) ∧ InvKeysGood ρ next (immI idx) :=
    fun idx => ⟨InvKeysGood.of_cache (hcM.filterSummary _), invKeys_immToInv (hPlan_flt idx)⟩
  have hPre_lt : ∀ p ∈ D, preOf p.2.2.1 = preInvOf p.2.2.1 := fun p hp =>
    ite_eq_right (by have := hDn p hp; omega)
  have hImm_lt : ∀ p ∈ D, immOf p.2.2.1 = immInvOf p.2.2.1 := fun p hp =>
    ite_eq_right (by have := hDn p hp; omega)
  have hPre_in : ∀ idx < sig.length, preOf (nl + idx) = preI idx := fun idx h => by
    simp [preOf, show nl ≤ nl + idx ∧ nl + idx < nl' by omega]
  have hImm_in : ∀ idx < sig.length, immOf (nl + idx) = immI idx := fun idx h => by
    simp [immOf, show nl ≤ nl + idx ∧ nl + idx < nl' by omega]
  have inPre : ∀ p ∈ Tup.zip Js JsL, preOf p.2.2.1 = preI (p.2.2.1 - nl) := fun p hp => by
    obtain ⟨hlo, hhi⟩ := hbounds p hp
    simpa [Nat.add_sub_cancel' hlo] using hPre_in (p.2.2.1 - nl) (by omega)
  have inImm : ∀ p ∈ Tup.zip Js JsL, immOf p.2.2.1 = immI (p.2.2.1 - nl) := fun p hp => by
    obtain ⟨hlo, hhi⟩ := hbounds p hp
    simpa [Nat.add_sub_cancel' hlo] using hImm_in (p.2.2.1 - nl) (by omega)
  have reachOutNe : ∀ p ∈ D, rk.find? p.2.2.1 ≠ none →
      (combineGroupReach nl sig.length sb sk rbAll rk).find? p.2.2.1 ≠ none := fun p hp h => by
    rw [hReachOut_eq p hp]; cases rbAll.find? p.2.2.1 with | none => exact h | some _ => simp
  have hMono := fun ce hsub idx =>
    planForBlock_mono next nl ρ baseOffK immCache ls bk (kk ls) ce hsub idx
  have hcl2 : Closed Γ Q X (b₂ Js') Js' := by
    rw [closed_iff] at hclosed ⊢; intro ts i xs m' hb₂; change (Js'.get i) xs m'
    rw [show Js' = mkGroupJs preBlockOk 0 Js from rfl, mkGroupJs_get preBlockOk 0 Js i,
      Nat.zero_add]
    rintro ⟨hpreM, himmM, houterM⟩; apply hclosed i xs m'
    rw [memLoadSweepB_wrapGroupBlocks_get next nl nl' 0 rk rbAll sb sk blockRBs baseOff baseOffK
        cache (bk ls) _ i xs, Nat.zero_add,
      memLoadSweep_blockSeed _ _ _ _ _ _ (MemSumTree.noSeed_eq _ _ _ _ _)]
    have hcb_m' : MemCacheGood (fupdTup ρ next xs) (next + ts.length)
        (seedImmCache (planOf (memberIdx i)).extra
          (filterCacheSummary (planOf (memberIdx i)).preSum cache)) m' := by
      refine MemCacheGood.seedImmCache (((hcM.filterSummary _).of_inv hpreM).upd_fupdTup xs)
        (fun e he => (hPlan_flt (memberIdx i) e he).add) fun r hr => ?_
      simp only [immToInv, List.mem_map] at hr; rcases hr with ⟨e, he, rfl⟩
      rw [MemAddrKey.eval_fupdTup xs (hPlan_flt (memberIdx i) e he)]
      exact himmM _ (List.mem_map.2 ⟨e, he, rfl⟩)
    let blkK := (bk ls).get i (Tup.levels ts next)
    let rbI := (analyzeMem (next + ts.length) nl' baseOffK [] blkK).2.1
    have hRb : ∀ {p} (_hp : p ∈ Tup.zip Js JsL) {rt}, rbI.find? p.2.2.1 = some rt →
        SummaryPreserves rt.sum (preI (p.2.2.1 - nl)) ∧
        ImmReqSat rt.imm (immI (p.2.2.1 - nl)) ∧ InvMemGood (preI (p.2.2.1 - nl)) m' :=
      fun {p} hp {rt} hfind =>
        let ⟨hlo, _⟩ := hbounds p hp
        planForBlock_reachB next nl ρ baseOffK ls bk rk sk cache i (p.2.2.1 - nl) (by omega) _
          (by simpa [Nat.add_sub_cancel' hlo] using hfind) (fun idx ce hc => hMono ce hc idx) m'
          hpreM
    refine ihb Js JsL i (freshMVals ts xs next) xs (next + ts.length) nl' (fupdTup ρ next xs)
      baseOff baseOffK [] _ preOf immOf frame' blkK ((b₂ Js').get i xs)
      ((hbk ls JsL).get i (Tup.levels ts next) xs) ((hb2 Js' JsL).get i xs xs)
      (hGk.freshTup xs) (hG.freshMVals xs) (DiagCtx.append (DiagCtx.zip_self xs) hG2) hD2' hKL' hDn'
      (hbo.upd_fupdTup xs) (hboK.upd_fupdTup xs) (hFrameK'.upd_fupdTup xs)
      (analyzeMemB_get_summary next nl' baseOffK (bk ls) i (SummaryPreserves.join.1 hFrameSP').1)
      (fun p hp hf => by
        rcases List.mem_append.1 hp with hp | hp
        · rw [inPre p hp, inImm p hp]
          exact ⟨(hInvKeys_plan _).1.upd_fupdTup xs, (hInvKeys_plan _).2.upd_fupdTup xs⟩
        · rw [hPre_lt p hp, hImm_lt p hp]; cases hf' : rbI.find? p.2.2.1 with
          | none => exact absurd hf' hf
          | some _ =>
            have hne : (combineGroupReach nl sig.length sb sk rbAll rk).find? p.2.2.1 ≠ none := by
              rw [hReachOut_some p hp (analyzeMemB_get_rbAll next nl' baseOffK (bk ls) i hf')]
              simp
            exact ⟨(hInvK p hp hne).1.upd_fupdTup xs, (hInvK p hp hne).2.upd_fupdTup xs⟩)
      (fun p hp rt hfind => by
        rcases List.mem_append.1 hp with hp | hp
        · rw [inPre p hp, inImm p hp]; have ⟨hspR, himmR, _⟩ := hRb hp hfind
          exact ⟨SummaryPreserves.append.2 ⟨hspR, analyzeMem_reach_sum (next + ts.length) nl'
              baseOffK [] blkK frame' p.2.2.1 rt hfind (analyzeMemB_get_summary next nl' baseOffK
                (bk ls) i (SummaryPreserves.join.1 hFrameSP').1)⟩,
            himmR, fun xs' m'' hpre'' himm'' hfr'' hJ =>
              hmemJs p hp xs' m'' ⟨hpre'', himm'', hfr''⟩ hJ⟩
        · rw [hPre_lt p hp, hImm_lt p hp]
          obtain ⟨hsp, himmS, hcont⟩ := hD p hp _
            (hReachOut_some p hp (analyzeMemB_get_rbAll next nl' baseOffK (bk ls) i hfind))
          have hr1 := reachDGood_outer_step
            (analyzeMem_reach_sum (next + ts.length) nl' baseOffK [] blkK _ p.2.2.1 rt hfind
              (analyzeMemB_get_summary next nl' baseOffK (bk ls) i
                (SummaryPreserves.join.1 hOuterSP).1))
            (analyzeMem_reach_sum (next + ts.length) nl' baseOffK [] blkK _ p.2.2.1 rt hfind
              (analyzeMemB_get_summary next nl' baseOffK (bk ls) i (SummaryPreserves.join.1 hsp).1))
            himmS hcont
          exact ⟨hr1.1, by rw [hr1.2.1]; exact immReqSat_nil, hr1.2.2⟩)
      m' hcb_m' (fun _ h => nomatch h) houterM (fun p hp hf => by
        cases hfind : rbI.find? p.2.2.1 with
        | none => exact absurd hfind hf
        | some _ =>
          rcases List.mem_append.1 hp with hp | hp
          · rw [inPre p hp]; exact (hRb hp hfind).2.2
          · rw [hPre_lt p hp]
            exact (collectReachInv_all (fun inv => InvMemGood inv m') (fun _ h => nomatch h)
              (fun _ _ => InvMemGood.append) rbAll preInvOf D).1
              (InvMemGood.append.1 houterM).1 p hp
              (analyzeMemB_get_rbAll next nl' baseOffK (bk ls) i hfind)) hb₂
  refine ihk Js JsL next nl' ρ baseOff baseOffK immCache cache preOf immOf frame' (kk ls) (k₂ Js')
    (hkk ls JsL) (hk2 Js' JsL) hGk hG hG2 hD2' hKL' hDn' hbo hboK hFrameK'
    (SummaryPreserves.join.1 hFrameSP').2 ?_ ?_ m hcM himm hFrameM' ?_ (hw Js' hcl2)
  · intro p hp hf; rcases List.mem_append.1 hp with hp | hp
    · rw [inPre p hp, inImm p hp]; exact hInvKeys_plan _
    · rw [hPre_lt p hp, hImm_lt p hp]; exact hInvK p hp (reachOutNe p hp hf)
  · intro p hp rt hfind; rcases List.mem_append.1 hp with hp | hp
    · obtain ⟨hlo, _⟩ := hbounds p hp; let idx := p.2.2.1 - nl
      rw [inPre p hp, inImm p hp]
      have hspF := analyzeMem_reach_sum next nl' baseOffK immCache (kk ls) frame' (nl + idx) rt
        (by simpa [idx, Nat.add_sub_cancel' hlo] using hfind) (SummaryPreserves.join.1 hFrameSP').2
      rcases rt with ⟨rtSum, rtImm⟩
      have hrkEq : rk.find? (nl + idx) = some ⟨rtSum, rtImm⟩ := by
        simpa [idx, Nat.add_sub_cancel' hlo] using hfind
      have hrt : SummaryPreserves rtSum (preI idx) ∧ ImmReqSat rtImm (immI idx) := by
        dsimp only [planOf, planForBlock, preI, immI]; cases hrb : rbAll.find? (nl + idx) with
        | none => simp only [hrkEq]; exact ⟨SummaryPreserves.filterSummary ρ rtSum cache,
            immReqSat_of_filter next ρ rtImm⟩
        | some _ => simp only [hrkEq]; exact ⟨analyzeMem_reach_sum next nl' baseOffK immCache
            (kk ls) _ (nl + idx) ⟨rtSum, rtImm⟩ hrkEq
            (SummaryPreserves.join.1 (SummaryPreserves.filterSummary ρ (sb.join sk) cache)).2,
            immReqSat_nil⟩
      exact ⟨SummaryPreserves.append.2 ⟨hrt.1, hspF⟩, hrt.2, fun xs' m' hpre' himm' hfr' hJ =>
        hmemJs p hp xs' m' ⟨hpre', himm', hfr'⟩ hJ⟩
    · rw [hPre_lt p hp, hImm_lt p hp]
      have hsp_out := analyzeMem_reach_sum next nl' baseOffK immCache (kk ls) outerList p.2.2.1 rt
        hfind (SummaryPreserves.join.1 hOuterSP).2
      have hReachOut := hReachOut_eq p hp
      cases hrb : rbAll.find? p.2.2.1 with
      | none =>
        rw [hrb] at hReachOut
        simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at hReachOut
        obtain ⟨hsp, himmS, hcont⟩ := hD p hp rt (by rw [← hReachOut] at hfind; exact hfind)
        exact reachDGood_outer_step hsp_out hsp himmS hcont
      | some _ =>
        obtain ⟨hsp, himmS, hcont⟩ :=
          hD p hp ⟨sb.join sk, none⟩ (hReachOut_some p hp (by rw [hrb]; rfl))
        have hr1 := reachDGood_outer_step hsp_out
          (analyzeMem_reach_sum next nl' baseOffK immCache (kk ls) _ p.2.2.1 rt hfind
            (SummaryPreserves.join.1 hsp).2) himmS hcont
        exact ⟨hr1.1, by rw [hr1.2.1]; exact immReqSat_nil, hr1.2.2⟩
  · intro p hp hf; rcases List.mem_append.1 hp with hp | hp
    · rw [inPre p hp]; exact InvMemGood.of_cache (hcM.filterSummary _)
    · rw [hPre_lt p hp]; exact hInvM p hp (reachOutNe p hp hf)

/-- Weakest-precondition preservation for `memLoadSweep`, proved via `Wf.induct`. -/
public theorem memLoad_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {G : Ctx (MVal Val) Val} {D : Ctx Cont LCont}
    {e₁ : Expr (MVal Val) Cont rs} {eL : Expr Val LCont rs} (hwf : Wf G D e₁ eL) :
    MemLoadWPHyp Γ Q X G D e₁ eL := by
  induction hwf using Wf.induct with
  | @let_ G D ts op₁ opL k₁ kL hop _ ih =>
    intro Gk Dk G₂ D₂ next nl ρ baseOff baseOffK immCache cache preInvOf immInvOf frame ek e₂
      hwk hw2 hGk hG hG2 hD2 hKL hDn hbo hboK hfrK hfrSP hInvK hD m hc himm hfrM hInvM hw
    rcases hwk.rhs_let with ⟨opk, kk, rfl, hopk, hkk⟩
    rcases hw2.rhs_let with ⟨op₂, k₂, rfl, hop2, hkk2⟩
    cases hop with | @mk sig _ code args₁ argsL hargs => cases hopk with
    | @mk _ _ _ argsk _ hargsk =>
      dsimp only [analyzeMem, memLoadSweep, applySeed, mstNode1, wp] at hfrSP hInvK hD hInvM hw ⊢
      rw [DiagCtx.opRel_eq hG2 hop2] at hw; dsimp only [Op.wp] at hw ⊢
      have hw1 := stepBaseOff_good ρ next baseOff hbo code (tupMKey args₁) (hargs.mkey_lt hG)
        argsL (hargs.mkey_vals hG) _ (letMVals_good hG code hargs hw)
      have hw2' := stepBaseOff_good ρ next baseOffK hboK code argsk (hargsk.k_lt hGk) argsL
        (hargsk.k_vals hGk) _ hw1
      rw [hargs.mout_vals hG]
      refine OpCode.wp_mono code _ (fun xs ⟨⟨⟨hk2, hMG⟩, hbo'⟩, hboK'⟩ => ?_) hw2'
      exact ih (letMVals ts xs next code args₁) xs (next + ts.length) nl (fupdTup ρ next xs) _ _
        immCache cache preInvOf immInvOf frame (kk (Tup.levels ts next)) (k₂ xs)
        (hkk (Tup.levels ts next) xs) (hkk2 xs xs) (hGk.freshTup xs) hMG (DiagCtx.append
          (DiagCtx.zip_self xs) hG2) hD2 hKL hDn hbo' hboK' (hfrK.upd_fupdTup xs) hfrSP
        (fun p hp hf => ⟨(hInvK p hp hf).1.upd_fupdTup xs, (hInvK p hp hf).2.upd_fupdTup xs⟩)
        hD m (hc.upd_fupdTup xs) (himm.upd_fupdTup xs) hfrM hInvM hk2
  | @load G D t a₁ aL k₁ kL ha _ ih =>
    intro Gk Dk G₂ D₂ next nl ρ baseOff baseOffK immCache cache preInvOf immInvOf frame ek e₂
      hwk hw2 hGk hG hG2 hD2 hKL hDn hbo hboK hfrK hfrSP hInvK hD m hc himm hfrM hInvM hw
    rcases hwk.rhs_load with ⟨ak, kk, rfl, _, hkk⟩
    rcases hw2.rhs_load with ⟨a₂, k₂, rfl, ha2, hkk2⟩
    dsimp only [analyzeMem] at hfrSP hInvK hD hInvM ⊢; rw [memLoadSweep_load']
    dsimp only [applySeed, mstNode1]; rw [DiagCtx.argRel_eq hG2 ha2] at hw
    rcases hw with ⟨v, hv, hk⟩; obtain ⟨hakflt, hakev⟩ := resolveKey_good hbo (ha.mkey_lt hG)
    have haddr : (resolveKey baseOff a₁.mkey).eval ρ = aL.val := hakev.trans (ha.mkey_ev hG)
    have updK := fun p hp hf =>
      And.intro ((hInvK p hp hf).1.upd_one v) ((hInvK p hp hf).2.upd_one v)
    cases hlook : lookupCache (resolveKey baseOff a₁.mkey) t cache with
    | some cached =>
      dsimp only; obtain ⟨hkeyflt, hkeyev, hlow, hld⟩ := lookupCache_mem hc hlook
      rw [haddr, hv, Option.some.injEq] at hld; have hv_eq : cached.out.val = v := hld.symm
      exact ih cached v (next + 1) nl (fupd ρ next v) baseOff baseOffK immCache cache preInvOf
        immInvOf frame (kk next) (k₂ v) (hkk next v) (hkk2 v v) (hGk.cons v)
        (hG.cons_fupd hv_eq hkeyflt.mono (by rw [FKey.fev_fupd v hkeyflt, hkeyev, hv_eq])
          (hv_eq ▸ hlow.upd_one v)) (DiagCtx.cons hG2) hD2 hKL hDn (hbo.upd_fupd v)
        (hboK.upd_fupd v) (hfrK.upd_one v) hfrSP updK hD m (hc.upd_one v) (himm.upd_one v)
        hfrM hInvM hk
    | none =>
      dsimp only [wp]; rw [ha.mout_val hG]
      exact ⟨v, hv, ih (MVal.fresh v next) v (next + 1) nl (fupd ρ next v) baseOff baseOffK
        immCache _ preInvOf immInvOf frame (kk next) (k₂ v) (hkk next v) (hkk2 v v) (hGk.cons v)
        (hG.cons_fresh v) (DiagCtx.cons hG2) hD2 hKL hDn (hbo.upd_fupd v) (hboK.upd_fupd v)
        (hfrK.upd_one v) hfrSP updK hD m (hc.cons_load hakflt (by rw [haddr]; exact hv))
        (himm.upd_one v) hfrM hInvM hk⟩
  | @store G D t v₁ vL a₁ aL k₁ kL hv ha _ ih =>
    intro Gk Dk G₂ D₂ next nl ρ baseOff baseOffK immCache cache preInvOf immInvOf frame ek e₂
      hwk hw2 hGk hG hG2 hD2 hKL hDn hbo hboK hfrK hfrSP hInvK hD m hc himm hfrM hInvM hw
    rcases hwk.rhs_store with ⟨vk, ak, kk, rfl, hvk, hak, hkk⟩
    rcases hw2.rhs_store with ⟨v₂, a₂, k₂, rfl, hv2, ha2, hkk2⟩
    dsimp only [analyzeMem, memLoadSweep, applySeed, mstNode1, wp] at hfrSP hInvK hD hInvM hw ⊢
    rw [DiagCtx.argRel_eq hG2 hv2, DiagCtx.argRel_eq hG2 ha2] at hw
    obtain ⟨hakflt, hakev⟩ := resolveKey_good hbo (ha.mkey_lt hG)
    have haddr : (resolveKey baseOff a₁.mkey).eval ρ = aL.val := hakev.trans (ha.mkey_ev hG)
    have haddrK : (resolveKey baseOffK ak).eval ρ = aL.val :=
      (resolveKey_good hboK (hak.k_lt hGk)).2.trans (hak.k_ev hGk)
    have hImm' := himm.stepImmStore (resolveKey_good hboK (hak.k_lt hGk)).1 vk vL.val
      (fun c h => by rw [h] at hvk; cases hvk; rfl) haddrK
    obtain ⟨hfrDisj, hfrSP'⟩ := SummaryPreserves.addWrite.1 hfrSP
    rw [ha.mout_val hG, hv.mout_val hG]; refine ⟨hw.1, ?_⟩
    let rK :=
      (analyzeMem next nl baseOffK (stepImmStore (resolveKey baseOffK ak) vk immCache) kk).2.1
    let rM := trieMap (fun rt => { rt with
      sum := rt.sum.addWrite ⟨resolveKey baseOffK ak, t.bytes⟩ }) rK
    have hMap : ∀ {lvl rt}, rK.find? lvl = some rt → rM.find? lvl = some
        { rt with sum := rt.sum.addWrite ⟨resolveKey baseOffK ak, t.bytes⟩ } :=
      fun hf => by simp only [rM, trieMap_find?, hf]; rfl
    refine ih (Gk := Gk) (Dk := Dk) (G₂ := G₂) (D₂ := D₂) next nl ρ baseOff baseOffK _ _ preInvOf
      immInvOf frame kk k₂ hkk hkk2 hGk hG hG2 hD2 hKL hDn hbo hboK hfrK hfrSP' (fun p hp hf =>
        hInvK p hp (by rw [trieMap_find?]; cases hf' : rK.find? p.2.2.1 with
          | none => exact absurd hf' hf | some _ => simp)) (fun p hp rt hf =>
        let ⟨hsp, hi, hc⟩ := hD p hp _ (hMap hf); ⟨(SummaryPreserves.addWrite.1 hsp).2, hi, hc⟩)
      (storeMem m t aL.val vL.val) ?_ hImm' (hfrM.store_disjoint hfrK vL.val haddrK hfrDisj)
      (fun p hp hf => by cases hfind : rK.find? p.2.2.1 with
        | none => exact absurd hfind hf
        | some _ =>
          have hne : rM.find? p.2.2.1 ≠ none := by rw [hMap hfind]; simp
          exact (hInvM p hp hne).store_disjoint (hInvK p hp hne).1 vL.val haddrK (fun e he =>
            (SummaryPreserves.addWrite.1 (hD p hp _ (hMap hfind)).1).1 e
              (List.mem_append_left _ he))) hw.2
    split
    · next hbytes =>
      exact hc.store_push hakflt (hv.mkey_lt hG) ((hv.mkey_ev hG).trans (hv.mout_val hG).symm)
        (hv.mout_val hG) (hv.mout_val hG ▸ hv.mlow_good hG) haddr hbytes
    · exact hc.store_filter _ t aL.val vL.val haddr
  | @call G D f as bs args₁ argsL k₁ kL hargs _ ih =>
    intro Gk Dk G₂ D₂ next nl ρ baseOff baseOffK immCache _ preInvOf immInvOf frame ek e₂
      hwk hw2 hGk hG hG2 hD2 hKL hDn hbo hboK _ hfrSP hInvK hD m _ _ _ hInvM hw
    rcases hwk.rhs_call with ⟨_, kk, rfl, _, hkk⟩
    rcases hw2.rhs_call with ⟨args₂, k₂, rfl, hargs2, hkk2⟩
    dsimp only [analyzeMem, memLoadSweep, mstBody, mstNode1, wp] at hfrSP hInvK hD hInvM hw ⊢
    have hfrNil : frame = [] := by
      cases frame with | nil => rfl | cons e _ => exact False.elim (hfrSP e List.mem_cons_self)
    subst hfrNil; rw [DiagCtx.trel_eq hG2 hargs2] at hw; rcases hw with ⟨P, E, hΓ, hP, hE⟩
    rw [hargs.mout_vals hG]; refine ⟨P, E, hΓ, fun r m' hp => ?_, hE⟩
    let rC := (analyzeMem (next + bs.length) nl baseOffK [] (kk (Tup.levels bs next))).2.1
    let rM := trieMap (fun rt => { rt with sum := .unknown }) rC
    have hMap : ∀ {lvl rt},
        rC.find? lvl = some rt → rM.find? lvl = some { rt with sum := .unknown } :=
      fun hf => by simp only [rM, trieMap_find?, hf]; rfl
    exact ih (freshMVals _ r next) r (next + _) nl (fupdTup ρ next r) baseOff baseOffK [] []
      preInvOf immInvOf [] (kk (Tup.levels _ next)) (k₂ r) (hkk (Tup.levels _ next) r) (hkk2 r r)
      (hGk.freshTup r) (hG.freshMVals r) (DiagCtx.append (DiagCtx.zip_self r) hG2) hD2 hKL hDn
      (hbo.upd_fupdTup r) (hboK.upd_fupdTup r) (fun _ h => nomatch h) (fun _ h => nomatch h)
      (fun p hp hf =>
        let hm : rM.find? p.2.2.1 ≠ none := by
          rw [trieMap_find?]; cases hfd : rC.find? p.2.2.1 with
          | none => dsimp only [rC] at hfd; rw [hfd] at hf; exact absurd rfl hf | some _ => simp
        ⟨(hInvK p hp hm).1.upd_fupdTup r, (hInvK p hp hm).2.upd_fupdTup r⟩)
      (fun p hp rt hfind => let ⟨_, himmS, hcont⟩ := hD p hp _ (hMap hfind)
        ⟨fun e he => False.elim ((hD p hp _ (hMap hfind)).1 e
          ((List.mem_append.1 he).elim (List.mem_append_left _) (fun h => nomatch h))),
          himmS, hcont⟩)
      m' (fun _ h => nomatch h) (fun _ h => nomatch h) (fun _ h => nomatch h)
      (fun p hp hf => by cases hfind : rC.find? p.2.2.1 with
        | none => exact absurd hfind hf
        | some _ =>
          intro e he
          exact False.elim ((hD p hp _ (hMap hfind)).1 e (List.mem_append_left _ he)))
      (hP r m' hp)
  | @jnz G D c₁ cL t₁ tL e₁' eL' hc _ _ iht ihe =>
    intro Gk Dk G₂ D₂ next nl ρ baseOff baseOffK immCache cache preInvOf immInvOf frame ek e₂
      hwk hw2 hGk hG hG2 hD2 hKL hDn hbo hboK hfrK hfrSP hInvK hD m hcM himm hfrM hInvM hw
    rcases hwk.rhs_jnz with ⟨ck, tk, ek', rfl, _, htk, hek⟩
    rcases hw2.rhs_jnz with ⟨c₂, t₂, e₂', rfl, hc2, ht2, he2⟩
    dsimp only [analyzeMem, memLoadSweep, applySeed, mstNode2L, mstNode2R, wp]
      at hfrSP hInvK hD hInvM hw ⊢
    obtain ⟨hfrSPT, hfrSPE⟩ := SummaryPreserves.join.1 hfrSP
    rw [hc.mout_val hG]; rw [DiagCtx.argRel_eq hG2 hc2] at hw
    let rtT := (analyzeMem next nl baseOffK immCache tk).2.1
    let reE := (analyzeMem next nl baseOffK immCache ek').2.1
    have armL := memLoad_wp_jnz_arm (rA := rtT) (rJ := trieMergeWith ReachTarget.join rtT reE)
      (fun {lvl rt} hrt => by rw [trieMergeWith_find?, hrt]; cases reE.find? lvl with
        | none => exact ⟨rt, rfl, Or.inl rfl⟩
        | some rt2 => exact ⟨ReachTarget.join rt rt2, rfl, Or.inr (Or.inl ⟨rt2, rfl⟩)⟩)
      hInvK hD hInvM
    have armR := memLoad_wp_jnz_arm (rA := reE) (rJ := trieMergeWith ReachTarget.join rtT reE)
      (fun {lvl re} hre => by rw [trieMergeWith_find?, hre]; cases rtT.find? lvl with
        | none => exact ⟨re, rfl, Or.inl rfl⟩
        | some rt1 => exact ⟨ReachTarget.join rt1 re, rfl, Or.inr (Or.inr ⟨rt1, rfl⟩)⟩)
      hInvK hD hInvM
    exact ⟨fun h => iht next nl ρ baseOff baseOffK immCache cache preInvOf immInvOf frame tk t₂
        htk ht2 hGk hG hG2 hD2 hKL hDn hbo hboK hfrK hfrSPT armL.1 armL.2.1 m hcM himm hfrM
        armL.2.2 (hw.1 h),
      fun h => ihe next nl ρ baseOff baseOffK immCache cache preInvOf immInvOf frame ek' e₂'
        hek he2 hGk hG hG2 hD2 hKL hDn hbo hboK hfrK hfrSPE armR.1 armR.2.1 m hcM himm hfrM
        armR.2.2 (hw.2 h)⟩
  | @jump G D ts j₁ jL args₁ argsL hj hargs =>
    intro Gk Dk G₂ D₂ next nl ρ baseOff baseOffK immCache _ preInvOf immInvOf frame ek e₂
      hwk hw2 hGk hG hG2 hD2 hKL hDn hbo hboK _ _ hInvK hD m hcM himm hfrM hInvM hw
    rcases hwk.rhs_jump with ⟨jk, _, rfl, hjk, _⟩
    rcases hw2.rhs_jump with ⟨j₂, args₂, rfl, hj2, hargs2⟩
    dsimp only [analyzeMem, memLoadSweep, wp] at hInvK hD hInvM hw ⊢
    have hj2eq : j₂ = jL.2 := hD2 _ hj2
    rw [hargs.mout_vals hG]; rw [DiagCtx.trel_eq hG2 hargs2, hj2eq] at hw
    have hjkeq : jk = jL.1 := (hKL _ hjk).1
    have hfind : ((Trie.empty : Trie ReachTarget).insert jk ⟨.empty, some immCache⟩).find? jL.1 =
        some ⟨.empty, some immCache⟩ := by rw [hjkeq, Trie.find?_insert_self]
    have hne : ((Trie.empty : Trie ReachTarget).insert jk ⟨.empty, some immCache⟩).find? jL.1 ≠
        none := by rw [hfind]; simp
    obtain ⟨_, himmS, hcont⟩ := hD _ hj _ hfind
    exact hcont (vals argsL) m (hInvM _ hj hne)
      (fun r hr => by rw [← ((hInvK _ hj hne).2 r hr).2]; exact (himm _ (himmS r hr)).2) hfrM hw
  | @ret _ _ _ _ hvs =>
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ e₂ hwk hw2 _ hG hG2 _ _ _ _ _ _ _ _ _ _ _ _ _ _ hw
    rcases hwk.rhs_ret with ⟨_, rfl, _⟩; rcases hw2.rhs_ret with ⟨vs₂, rfl, hvs2⟩
    dsimp only [memLoadSweep, wp] at hw ⊢; rw [hvs.mout_vals hG]
    rwa [DiagCtx.trel_eq hG2 hvs2] at hw
  | @exit _ _ _ _ _ _ hargs =>
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ e₂ hwk hw2 _ hG hG2 _ _ _ _ _ _ _ _ _ _ _ _ _ _ hw
    rcases hwk.rhs_exit with ⟨_, rfl, _⟩; rcases hw2.rhs_exit with ⟨args₂, rfl, hargs2⟩
    dsimp only [memLoadSweep, wp] at hw ⊢; rw [hargs.mout_vals hG]
    rwa [DiagCtx.trel_eq hG2 hargs2] at hw
  | hlt =>
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ e₂ hwk hw2 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hw
    rw [hw2.rhs_hlt] at hw; rw [hwk.rhs_hlt]; exact hw
  | @group _ _ _ _ _ _ _ _ _ ihb ihk => exact memLoad_wp_group ihb ihk

/-! ## Relational well-formedness for `memLoadSweep` (`MValRel`, `RelCache`, `memLoad_wf`) -/

section
variable {V₁ V₂ : Ty → Type}

/-- Pointwise relation on `LowView`. -/
public inductive LowViewRel (G' : Ctx V₁ V₂) : {t : Ty} → LowView V₁ t → LowView V₂ t → Prop
  | bits {lw mw : Nat} {out₁ : Arg V₁ (.bits lw)} {out₂ : Arg V₂ (.bits lw)}
      {key : FKey (.bits lw)} :
      ArgRel G' (.bits lw) out₁ out₂ → LowViewRel G' (.bits lw mw out₁ key) (.bits lw mw out₂ key)
/-- Pointwise relation on optional `LowView`. -/
public def OptLowViewRel (G' : Ctx V₁ V₂) {t : Ty} :
    Option (LowView V₁ t) → Option (LowView V₂ t) → Prop
  | none, none => True | some lv₁, some lv₂ => LowViewRel G' lv₁ lv₂ | _, _ => False
theorem OptLowViewRel.weaken {G₁ G₂ : Ctx V₁ V₂} (hsub : ∀ p ∈ G₁, p ∈ G₂) {t : Ty} :
    {l₁ : Option (LowView V₁ t)} → {l₂ : Option (LowView V₂ t)} →
    OptLowViewRel G₁ l₁ l₂ → OptLowViewRel G₂ l₁ l₂
  | none, none, _ => trivial
  | some (.bits _ _ _ _), some (.bits _ _ _ _), .bits harg => .bits (harg.weaken hsub)
  | none, some _, h | some _, none, h => h
/-- Two `MVal`s are related when outputs are `ArgRel`, keys match, and `low` views relate. -/
public def MValRel (G' : Ctx V₁ V₂) {t : Ty} (m₁ : MVal V₁ t) (m₂ : MVal V₂ t) : Prop :=
  ArgRel G' t m₁.out m₂.out ∧ m₁.key = m₂.key ∧ OptLowViewRel G' m₁.low m₂.low
/-- Context relation for `memLoad_wf`. -/
public def MRelG (G' : Ctx V₁ V₂) (G : Ctx (MVal V₁) (MVal V₂)) : Prop :=
  ∀ p ∈ G, MValRel G' p.2.1 p.2.2
theorem MRelG.cons {G' : Ctx V₁ V₂} {G : Ctx (MVal V₁) (MVal V₂)} {t : Ty}
    {m₁ : MVal V₁ t} {m₂ : MVal V₂ t} (hm : MValRel G' m₁ m₂) (hG : MRelG G' G) :
    MRelG G' (⟨t, m₁, m₂⟩ :: G) :=
  fun _ hp => by cases hp with | head => exact hm | tail _ h => exact hG _ h
theorem MRelG.weaken {G₁ G₂ : Ctx V₁ V₂} {G : Ctx (MVal V₁) (MVal V₂)}
    (hsub : ∀ p ∈ G₁, p ∈ G₂) (hG : MRelG G₁ G) : MRelG G₂ G := fun p hp =>
  let ⟨h1, h2, h3⟩ := hG p hp; ⟨h1.weaken hsub, h2, h3.weaken hsub⟩
theorem MRelG.freshOne {G' : Ctx V₁ V₂} {G : Ctx (MVal V₁) (MVal V₂)} {t : Ty}
    (v₁ : V₁ t) (v₂ : V₂ t) (next : Nat) (hG : MRelG G' G) :
    MRelG (⟨t, v₁, v₂⟩ :: G') (⟨t, MVal.fresh v₁ next, MVal.fresh v₂ next⟩ :: G) :=
  MRelG.cons ⟨.var List.mem_cons_self, rfl, trivial⟩ (hG.weaken fun _ => List.mem_cons_of_mem _)
theorem MRelG.freshTup {G' : Ctx V₁ V₂} {G : Ctx (MVal V₁) (MVal V₂)} :
    ∀ (ts : List Ty) (xs₁ : Tup V₁ ts) (xs₂ : Tup V₂ ts) (next : Nat), MRelG G' G →
      MRelG (Tup.zip xs₁ xs₂ ++ G') (Tup.zip (freshMVals ts xs₁ next) (freshMVals ts xs₂ next) ++ G)
  | [], (), (), _, hG => hG
  | _ :: ts, (_, xs₁), (_, xs₂), next, hG =>
    MRelG.cons ⟨.var List.mem_cons_self, rfl, trivial⟩
      ((MRelG.freshTup ts xs₁ xs₂ (next + 1) hG).weaken fun _ => List.mem_cons_of_mem _)
theorem ArgRel.mout {G' : Ctx V₁ V₂} {G : Ctx (MVal V₁) (MVal V₂)} (hG : MRelG G' G)
    {t : Ty} {a₁ : Arg (MVal V₁) t} {a₂ : Arg (MVal V₂) t} :
    ArgRel G t a₁ a₂ → ArgRel G' t a₁.mout a₂.mout
  | .var h => (hG _ h).1 | .imm c => .imm c
theorem ArgRel.mkey_eq {G' : Ctx V₁ V₂} {G : Ctx (MVal V₁) (MVal V₂)} (hG : MRelG G' G)
    {t : Ty} {a₁ : Arg (MVal V₁) t} {a₂ : Arg (MVal V₂) t} : ArgRel G t a₁ a₂ → a₁.mkey = a₂.mkey
  | .var h => (hG _ h).2.1 | .imm _ => rfl
theorem ArgRel.mlow_rel {G' : Ctx V₁ V₂} {G : Ctx (MVal V₁) (MVal V₂)} (hG : MRelG G' G)
    {t : Ty} {a₁ : Arg (MVal V₁) t} {a₂ : Arg (MVal V₂) t} :
    ArgRel G t a₁ a₂ → OptLowViewRel G' a₁.mlow a₂.mlow
  | .var h => (hG _ h).2.2 | .imm _ => trivial
theorem TRel.mout {G' : Ctx V₁ V₂} {G : Ctx (MVal V₁) (MVal V₂)} (hG : MRelG G' G)
    {ts : List Ty} {as₁ : Tup (Arg (MVal V₁)) ts} {as₂ : Tup (Arg (MVal V₂)) ts}
    (h : TRel (ArgRel G) as₁ as₂) : TRel (ArgRel G') (tupMOut as₁) (tupMOut as₂) :=
  TRel.tupMapArg_rel (fun _ => Arg.mout) (fun _ => Arg.mout) (fun ha => ha.mout hG) h
theorem TRel.mkey_eq {G' : Ctx V₁ V₂} {G : Ctx (MVal V₁) (MVal V₂)} (hG : MRelG G' G) :
    {ts : List Ty} → {as₁ : Tup (Arg (MVal V₁)) ts} → {as₂ : Tup (Arg (MVal V₂)) ts} →
    TRel (ArgRel G) as₁ as₂ → tupMKey as₁ = tupMKey as₂
  | [], (), (), .nil => rfl
  | _ :: _, (_, _), (_, _), .cons h hs => Prod.ext (h.mkey_eq hG) (TRel.mkey_eq hG hs)
private theorem extLowView_rel {G' : Ctx V₁ V₂} {G : Ctx (MVal V₁) (MVal V₂)} (hG : MRelG G' G)
    (m n : Nat) {x₁ : Arg (MVal V₁) (.bits m)} {x₂ : Arg (MVal V₂) (.bits m)}
    (hx : ArgRel G (.bits m) x₁ x₂) : OptLowViewRel G' (extLowView m n x₁) (extLowView m n x₂) := by
  dsimp only [extLowView]
  by_cases hn : (m ≤ n && 0 < n && n == 8 * (Ty.bits n).bytes) = true
  · simp only [hn, ↓reduceIte]; have hl := ArgRel.mlow_rel hG hx
    cases hx₁ : x₁.mlow <;> cases hx₂ : x₂.mlow <;> simp only [hx₁, hx₂] at hl
    · by_cases hm : (0 < m && m == 8 * (Ty.bits m).bytes) = true
      · simp only [hm, ↓reduceIte]; rw [hx.mkey_eq hG]; exact .bits (hx.mout hG)
      · simp only [hm, Bool.false_eq_true, ↓reduceIte]; exact trivial
    · exact False.elim hl
    · exact False.elim hl
    · cases hl with | bits harg => exact .bits harg
  · simp only [hn, Bool.false_eq_true, ↓reduceIte]; exact trivial
private theorem lowOfOp_rel {G' : Ctx V₁ V₂} {G : Ctx (MVal V₁) (MVal V₂)} (hG : MRelG G' G)
    {sig : List Ty} {t : Ty} (code : OpCode sig [t])
    {args₁ : Tup (Arg (MVal V₁)) sig} {args₂ : Tup (Arg (MVal V₂)) sig}
    (hargs : TRel (ArgRel G) args₁ args₂) :
    OptLowViewRel G' (lowOfOp code args₁) (lowOfOp code args₂) := by
  cases code with
  | copy _ => cases hargs with | cons hx _ => exact ArgRel.mlow_rel hG hx
  | zext m n | sext m n => cases hargs with | cons hx _ => exact extLowView_rel hG m n hx
  | _ => exact trivial
theorem MRelG.letMVals {G' : Ctx V₁ V₂} {G : Ctx (MVal V₁) (MVal V₂)} (hG : MRelG G' G) :
    ∀ {sig ts : List Ty} (xs₁ : Tup V₁ ts) (xs₂ : Tup V₂ ts) (next : Nat)
      (code : OpCode sig ts) {args₁ : Tup (Arg (MVal V₁)) sig} {args₂ : Tup (Arg (MVal V₂)) sig},
      TRel (ArgRel G) args₁ args₂ →
      MRelG (Tup.zip xs₁ xs₂ ++ G')
        (Tup.zip (letMVals ts xs₁ next code args₁) (letMVals ts xs₂ next code args₂) ++ G)
  | _, [], (), (), _, _, _, _, _ => hG
  | _, [t], (x₁, ()), (x₂, ()), _next, code, _, _, hargs =>
    let hsub := fun _ => List.mem_cons_of_mem (⟨t, x₁, x₂⟩ : Σ t, V₁ t × V₂ t)
    MRelG.cons ⟨.var List.mem_cons_self, rfl, (lowOfOp_rel hG code hargs).weaken hsub⟩
      (hG.weaken hsub)
  | _, _ :: _ :: _, xs₁, xs₂, next, _, _, _, _ => MRelG.freshTup _ xs₁ xs₂ next hG

/-- Pointwise relation on `CacheEntry` pairs sharing `(ak, ty, valKey)`. -/
public inductive RelCacheEntry (G' : Ctx V₁ V₂) : CacheEntry V₁ → CacheEntry V₂ → Prop
  | mk {ak : MemAddrKey} {t : Ty} {v₁ : Arg V₁ t} {v₂ : Arg V₂ t} {k : FKey t}
      {l₁ : Option (LowView V₁ t)} {l₂ : Option (LowView V₂ t)} :
      ArgRel G' t v₁ v₂ → OptLowViewRel G' l₁ l₂ →
      RelCacheEntry G' ⟨ak, t, v₁, k, l₁⟩ ⟨ak, t, v₂, k, l₂⟩

/-- Pointwise relation on dominating memory caches. -/
public inductive RelCache (G' : Ctx V₁ V₂) : List (CacheEntry V₁) → List (CacheEntry V₂) → Prop
  | nil : RelCache G' [] []
  | cons {e₁ e₂ c₁ c₂} :
      RelCacheEntry G' e₁ e₂ → RelCache G' c₁ c₂ → RelCache G' (e₁ :: c₁) (e₂ :: c₂)
theorem RelCache.weaken {G₁ G₂ : Ctx V₁ V₂} (hsub : ∀ p ∈ G₁, p ∈ G₂) :
    {c₁ : List (CacheEntry V₁)} → {c₂ : List (CacheEntry V₂)} →
    RelCache G₁ c₁ c₂ → RelCache G₂ c₁ c₂
  | _, _, .nil => .nil
  | _, _, .cons (.mk ha hl) hr =>
    .cons (.mk (ha.weaken hsub) (hl.weaken hsub)) (RelCache.weaken hsub hr)
theorem RelCache.append {G' : Ctx V₁ V₂} :
    {a₁ b₁ : List (CacheEntry V₁)} → {a₂ b₂ : List (CacheEntry V₂)} →
    RelCache G' a₁ a₂ → RelCache G' b₁ b₂ → RelCache G' (a₁ ++ b₁) (a₂ ++ b₂)
  | _, _, _, _, .nil, hb => hb | _, _, _, _, .cons he ha, hb => .cons he (RelCache.append ha hb)
theorem RelCache.filterWrite {G' : Ctx V₁ V₂} (ak : MemAddrKey) (bytes : Nat) :
    {c₁ : List (CacheEntry V₁)} → {c₂ : List (CacheEntry V₂)} → RelCache G' c₁ c₂ →
    RelCache G' (filterCacheWrite ak bytes c₁) (filterCacheWrite ak bytes c₂)
  | _, _, .nil => .nil
  | _, _, .cons (@RelCacheEntry.mk _ _ _ ak' t' v₁ v₂ k l₁ l₂ harg hlow) hr => by
    simp only [filterCacheWrite, List.filter, entryDisjointWrite]
    cases ak'.sameBase ak && spanDisjoint ak.off bytes ak'.off t'.bytes
    · exact RelCache.filterWrite ak bytes hr
    · exact .cons (.mk harg hlow) (RelCache.filterWrite ak bytes hr)
theorem RelCache.filterSummary {G' : Ctx V₁ V₂} (s : MemSummary) :
    {c₁ : List (CacheEntry V₁)} → {c₂ : List (CacheEntry V₂)} → RelCache G' c₁ c₂ →
    RelCache G' (filterCacheSummary s c₁) (filterCacheSummary s c₂)
  | _, _, .nil => .nil
  | _, _, .cons (@RelCacheEntry.mk _ _ _ ak' t' v₁ v₂ k l₁ l₂ harg hlow) hr => by
    simp only [filterCacheSummary, List.filter, summaryDisjointEntry, entryDisjointWrite]
    cases s with
    | unknown => exact RelCache.filterSummary .unknown hr
    | exact ws =>
      dsimp only
      cases ws.all fun w => ak'.sameBase w.ak && spanDisjoint w.ak.off w.bytes ak'.off t'.bytes
      · exact RelCache.filterSummary (.exact ws) hr
      · exact .cons (.mk harg hlow) (RelCache.filterSummary (.exact ws) hr)
theorem RelCache.seedImmCache {G' : Ctx V₁ V₂} (extra : List SymImmEntry)
    {c₁ : List (CacheEntry V₁)} {c₂ : List (CacheEntry V₂)} (hc : RelCache G' c₁ c₂) :
    RelCache G' (LeanQbe.T.seedImmCache extra c₁) (LeanQbe.T.seedImmCache extra c₂) := by
  rw [LeanQbe.T.seedImmCache, LeanQbe.T.seedImmCache]; refine RelCache.append ?_ hc
  induction extra with | nil => exact .nil | cons _ _ ih => exact .cons (.mk (.imm _) trivial) ih
theorem RelCache.applySeed {G' : Ctx V₁ V₂} {c₁ : List (CacheEntry V₁)} {c₂ : List (CacheEntry V₂)}
    (hc : RelCache G' c₁ c₂) (mst : MemSumTree) :
    RelCache G' (applySeed c₁ mst).1 (applySeed c₂ mst).1 ∧
      (applySeed c₁ mst).2 = (applySeed c₂ mst).2 := by
  cases mst with
  | blockSeed pre extra body => exact ⟨(hc.filterSummary pre).seedImmCache extra, rfl⟩
  | _ => exact ⟨hc, rfl⟩
inductive MLookupRel (G' : Ctx V₁ V₂) (t : Ty) : Option (MVal V₁ t) → Option (MVal V₂ t) → Prop
  | none : MLookupRel G' t none none
  | some {m₁ : MVal V₁ t} {m₂ : MVal V₂ t} : MValRel G' m₁ m₂ → MLookupRel G' t (some m₁) (some m₂)
private theorem relMatchImmSubword {G' : Ctx V₁ V₂} (ak : MemAddrKey) (t : Ty)
    {e₁ : CacheEntry V₁} {e₂ : CacheEntry V₂} (he : RelCacheEntry G' e₁ e₂) :
    MLookupRel G' t (matchImmSubword ak t e₁) (matchImmSubword ak t e₂) := by
  cases he with | @mk _ t' v₁ v₂ _ _ _ harg _ => cases t' with
  | bool | float _ | pair _ _ => cases v₁ <;> cases v₂ <;> cases t <;> exact .none
  | bits _ => cases t with
    | bool | float _ | pair _ _ => cases v₁ <;> cases v₂ <;> exact .none
    | bits _ => cases harg with | var _ => exact .none | imm _ =>
      dsimp only [matchImmSubword]
      split <;> first | exact .some ⟨.imm _, rfl, trivial⟩ | exact .none
private theorem relMatchLowView {G' : Ctx V₁ V₂} (t : Ty)
    {u : Ty} {l₁ : Option (LowView V₁ u)} {l₂ : Option (LowView V₂ u)}
    (hl : OptLowViewRel G' l₁ l₂) : MLookupRel G' t (matchLowView l₁ t) (matchLowView l₂ t) := by
  cases l₁ <;> cases l₂ <;> first | exact .none | exact False.elim hl | cases hl with
  | bits harg => cases t with | bool | float _ | pair _ _ => exact .none | bits _ =>
    dsimp only [matchLowView]
    split
    · next hlw => subst hlw; exact .some ⟨harg, rfl, trivial⟩
    · exact .none
theorem RelCache.lookup {G' : Ctx V₁ V₂} (ak : MemAddrKey) (t : Ty) :
    {c₁ : List (CacheEntry V₁)} → {c₂ : List (CacheEntry V₂)} → RelCache G' c₁ c₂ →
    MLookupRel G' t (lookupCache ak t c₁) (lookupCache ak t c₂)
  | _, _, .nil => .none
  | _, _, .cons (@RelCacheEntry.mk _ _ _ ak' t' v₁ v₂ k l₁ l₂ harg hlow) hr => by
    dsimp only [lookupCache, matchCacheEntry]
    have stepImm : MLookupRel G' t (matchImmSubword ak t ⟨ak', t', v₁, k, l₁⟩)
        (matchImmSubword ak t ⟨ak', t', v₂, k, l₂⟩) := relMatchImmSubword ak t (.mk harg hlow)
    by_cases hbo : ak'.beq ak = true
    · simp only [hbo, ↓reduceIte]; cases hty : tyDecEq t' t with
      | isTrue heq => subst heq; exact .some ⟨harg, rfl, hlow⟩
      | isFalse _ =>
        have hml := relMatchLowView t hlow
        generalize matchLowView l₁ t = r₁ at hml; generalize matchLowView l₂ t = r₂ at hml
        cases hml with
        | some hm => exact .some hm
        | none =>
          generalize matchImmSubword ak t ⟨ak', t', v₁, k, l₁⟩ = s₁ at stepImm
          generalize matchImmSubword ak t ⟨ak', t', v₂, k, l₂⟩ = s₂ at stepImm
          cases stepImm with | none => exact RelCache.lookup ak t hr | some hm => exact .some hm
    · simp only [hbo, Bool.false_eq_true, ↓reduceIte]
      generalize matchImmSubword ak t ⟨ak', t', v₁, k, l₁⟩ = s₁ at stepImm
      generalize matchImmSubword ak t ⟨ak', t', v₂, k, l₂⟩ = s₂ at stepImm
      cases stepImm with | none => exact RelCache.lookup ak t hr | some hm => exact .some hm

end

private def mstGet {sig : List (List Ty)} (bsMST : MemSumBlocks) {ts : List Ty}
    (i : Member ts sig) : MemSumTree :=
  match bsMST with
  | .nil => .leaf | .cons kh kt => match i with | .here => kh | .there i' => mstGet kt i'
private theorem memLoadSweepB_get {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (next : Nat) (baseOff : BaseOffMap) (cache : List (CacheEntry V)) :
    {sig : List (List Ty)} → (bsMST : MemSumBlocks) → (bs : Blocks (MVal V) L rs sig) →
    ∀ {ts : List Ty} (i : Member ts sig) (xs : Tup V ts),
      (memLoadSweepB next baseOff cache bsMST bs).get i xs = memLoadSweep (next + ts.length)
        baseOff cache (mstGet bsMST i) (bs.get i (freshMVals ts xs next))
  | _ :: _, .nil, .cons _ _, _, .here, _ | _ :: _, .cons _ _, .cons _ _, _, .here, _ => rfl
  | _ :: _, .nil, .cons _ bst, _, .there i', xs =>
    memLoadSweepB_get next baseOff cache .nil bst i' xs
  | _ :: _, .cons _ ktt, .cons _ bst, _, .there i', xs =>
    memLoadSweepB_get next baseOff cache ktt bst i' xs

/-- Well-formedness preservation for `memLoadSweep`, proved via `Wf.induct`. -/
public theorem memLoad_wf {V₁ V₂ : Ty → Type} {L₁ L₂ : List Ty → Type} {rs : List Ty}
    {G : Ctx (MVal V₁) (MVal V₂)} {D : Ctx L₁ L₂} {e₁ : Expr (MVal V₁) L₁ rs}
    {e₂ : Expr (MVal V₂) L₂ rs} (hwf : Wf G D e₁ e₂) :
    ∀ {G' : Ctx V₁ V₂} (next : Nat) (baseOff : BaseOffMap) (c₁ : List (CacheEntry V₁))
      (c₂ : List (CacheEntry V₂)) (mst : MemSumTree), MRelG G' G → RelCache G' c₁ c₂ →
      Wf G' D (memLoadSweep next baseOff c₁ mst e₁) (memLoadSweep next baseOff c₂ mst e₂) := by
  induction hwf using Wf.induct with
  | @let_ G D ts op₁ op₂ k₁ k₂ hop _ ih =>
    intro G' next baseOff c₁ c₂ mst hG hc; cases hop with | @mk _ _ code _ _ hargs =>
      dsimp only [memLoadSweep]; rw [TRel.mkey_eq hG hargs]
      refine .let_ (.mk code (TRel.mout hG hargs)) fun xs₁ xs₂ => ?_
      obtain ⟨hc', hmst'⟩ := hc.applySeed mst; rw [hmst']
      exact ih _ _ (next + ts.length) _ _ _ _ (hG.letMVals xs₁ xs₂ next code hargs)
        (hc'.weaken fun _ => List.mem_append_right _)
  | @load G D t a₁ a₂ k₁ k₂ ha _ ih =>
    intro G' next baseOff c₁ c₂ mst hG hc
    rw [memLoadSweep_load', memLoadSweep_load', ha.mkey_eq hG]; dsimp only
    obtain ⟨hc', hmst'⟩ := hc.applySeed mst; rw [hmst']
    have hlook := hc'.lookup (resolveKey baseOff a₂.mkey) t
    generalize lookupCache _ t (applySeed c₁ mst).1 = r₁ at hlook
    generalize lookupCache _ t (applySeed c₂ mst).1 = r₂ at hlook
    cases hlook with
    | none =>
      refine .load t (ha.mout hG) fun v₁ v₂ => ih (MVal.fresh v₁ next) (MVal.fresh v₂ next)
        (next + 1) baseOff _ _ _ (hG.freshOne v₁ v₂ next)
        (.cons (.mk (.var List.mem_cons_self) trivial) (hc'.weaken fun _ => List.mem_cons_of_mem _))
    | some hm => exact ih _ _ (next + 1) baseOff _ _ _ (hG.cons hm) hc'
  | store hv ha _ ih =>
    intro G' next baseOff c₁ c₂ mst hG hc; dsimp only [memLoadSweep]
    rw [ha.mkey_eq hG, hv.mkey_eq hG]; refine .store (hv.mout hG) (ha.mout hG) ?_
    obtain ⟨hc', hmst'⟩ := hc.applySeed mst; rw [hmst']; split
    · exact ih next baseOff _ _ _ hG
        (.cons (.mk (hv.mout hG) (hv.mlow_rel hG)) (hc'.filterWrite _ _))
    · exact ih next baseOff _ _ _ hG (hc'.filterWrite _ _)
  | call f hargs _ ih =>
    intro G' next baseOff _ _ _ hG _; exact .call f (TRel.mout hG hargs) fun xs₁ xs₂ => ih
      (freshMVals _ xs₁ next) (freshMVals _ xs₂ next) (next + _) baseOff [] [] _
      (hG.freshTup _ xs₁ xs₂ next) .nil
  | jnz hcj _ _ iht ihe =>
    intro G' next baseOff c₁ c₂ mst hG hc; dsimp only [memLoadSweep]
    obtain ⟨hc', hmst'⟩ := hc.applySeed mst; rw [hmst']
    exact .jnz (hcj.mout hG) (iht next baseOff _ _ _ hG hc') (ihe next baseOff _ _ _ hG hc')
  | jump hj hargs => exact fun _ _ _ _ _ hG _ => .jump hj (TRel.mout hG hargs)
  | ret hvs => exact fun _ _ _ _ _ hG _ => .ret (TRel.mout hG hvs)
  | exit f hargs => exact fun _ _ _ _ _ hG _ => .exit f (TRel.mout hG hargs)
  | hlt => exact fun _ _ _ _ _ _ _ => .hlt
  | @group G D sig b₁ b₂ k₁ k₂ _ _ ihb ihk =>
    intro G' next baseOff c₁ c₂ mst hG hc; dsimp only [memLoadSweep]
    obtain ⟨hc', hmst'⟩ := hc.applySeed mst; rw [hmst']
    refine .group (fun Js₁ Js₂ => WfB.of_get fun i xs₁ xs₂ => ?_) (fun Js₁ Js₂ => ?_)
    · rw [memLoadSweepB_get, memLoadSweepB_get]
      exact ihb Js₁ Js₂ i (freshMVals _ xs₁ next) (freshMVals _ xs₂ next) (next + _) baseOff
        _ _ _ (hG.freshTup _ xs₁ xs₂ next) (hc'.weaken fun _ => List.mem_append_right _)
    · exact ihk Js₁ Js₂ next baseOff _ _ _ hG hc'

public theorem Func.memLoad_wf {as rs : List Ty} {f : Func as rs} (hf : f.Wf) :
    (Func.memLoad f).Wf := by
  intro V₁ V₂ L₁ L₂ xs₁ xs₂
  have h0 : MRelG (Tup.zip xs₁ xs₂ ++ [])
      (Tup.zip (freshMVals as xs₁ 0) (freshMVals as xs₂ 0) ++ []) :=
    MRelG.freshTup as xs₁ xs₂ 0 (fun _ hp => nomatch hp)
  exact LeanQbe.T.memLoad_wf (hf _ _ L₁ L₂ (freshMVals as xs₁ 0) (freshMVals as xs₂ 0))
    as.length .empty [] [] _ (by simpa using h0) .nil
public theorem Func.memLoad_spec {as rs : List Ty} {f : Func as rs} (hf : f.Wf) {Γ : Env}
    {xs : Tup Val as} {m : Mem 64} {Q : Post rs} {X : XPost}
    (h : Func.spec Γ f xs m Q X) : Func.spec Γ (Func.memLoad f) xs m Q X := by
  let ρ := fupdTup (fun _ _ => default) 0 xs
  have hGk0 := KGood.freshTup (ρ := fun _ _ => default) (next := 0) (Gk := [])
    (fun _ h => nomatch h) xs
  have hMG0 := MGood.freshMVals (ρ := fun _ _ => default) (next := 0) (G := [])
    (⟨(fun _ h => nomatch h), (fun _ h => nomatch h)⟩ : MGood _ 0 []) xs
  exact memLoad_wp (hf (MVal Val) Val Cont LCont (freshMVals as xs 0) xs)
    as.length 0 ρ .empty .empty [] [] (fun _ => []) (fun _ => []) [] (f K KL (Tup.levels as 0))
    (f Val Cont xs) (hf K Val KL LCont (Tup.levels as 0) xs) (hf Val Val Cont LCont xs xs)
    (by simpa [ρ] using hGk0) (by simpa [ρ] using hMG0) (DiagCtx.zip_self xs)
    (fun _ h => nomatch h) (fun _ h => nomatch h) (fun _ h => nomatch h)
    (BaseOffGood.empty ρ as.length) (BaseOffGood.empty ρ as.length) (fun _ h => nomatch h)
    (fun _ h => nomatch h) (fun _ h => nomatch h) (fun _ h => nomatch h) m
    (fun _ h => nomatch h) (fun _ h => nomatch h) (fun _ h => nomatch h) (fun _ h => nomatch h) h

/-! ## `AssumeElim` correctness (`assumeElim_wp`, `assumeElim_wf`, `Func.assumeElim_*`) -/
theorem Expr.isHlt_true_eq {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    {e : Expr V L rs} (h : e.isHlt = true) : e = .hlt := by
  cases e <;> first | rfl | exact Bool.noConfusion h
theorem Wf.isHlt_eq {V₁ V₂ : Ty → Type} {L₁ L₂ : List Ty → Type} {rs : List Ty}
    {G : Ctx V₁ V₂} {D : Ctx L₁ L₂} {e₁ : Expr V₁ L₁ rs} {e₂ : Expr V₂ L₂ rs}
    (h : Wf G D e₁ e₂) : e₁.isHlt = e₂.isHlt := by cases h <;> rfl
theorem assumeElimB_get {V : Ty → Type} {L : List Ty → Type} {rs : List Ty} :
    {sig : List (List Ty)} → {ts : List Ty} → (bs : Blocks V L rs sig) →
    (i : Member ts sig) → (xs : Tup V ts) → (assumeElimB bs).get i xs = assumeElim (bs.get i xs)
  | _, _, .cons _ _, .here, _ => rfl | _, _, .cons _ bs, .there i, xs => assumeElimB_get bs i xs

/-- Weakest-precondition preservation for `assumeElim`, proved via `Expr.induct`. -/
public theorem assumeElim_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    (e : Expr Val Cont rs) : ∀ m, wp Γ Q X e m → wp Γ Q X (assumeElim e) m := by
  induction e using Expr.induct with
  | let_ _ _ ih => exact fun m h => Op.wp_mono (fun r => ih r m) h
  | load _ _ _ ih => exact fun m ⟨v, hv, hk⟩ => ⟨v, hv, ih v m hk⟩
  | store _ _ k ih =>
    intro m ⟨hok, hk⟩; dsimp only [assumeElim]; cases hk' : (assumeElim k).isHlt with
    | false => exact ⟨hok, ih _ hk⟩
    | true => exact False.elim (by have h := ih _ hk; rwa [Expr.isHlt_true_eq hk'] at h)
  | call _ _ _ ih =>
    exact fun m ⟨P, E, hΓ, hP, hE⟩ => ⟨P, E, hΓ, fun r m' hr => ih r m' (hP r m' hr), hE⟩
  | jnz c t e iht ihe =>
    intro m h; dsimp only [assumeElim, mkJnzAssume]; cases he : (assumeElim e).isHlt with
    | true =>
      simp only [↓reduceIte]; cases hc : c.val with
      | true => exact iht m (h.1 hc)
      | false =>
        exact False.elim (by have hw' := ihe m (h.2 hc); rwa [Expr.isHlt_true_eq he] at hw')
    | false =>
      cases ht : (assumeElim t).isHlt with
      | false => simp only [Bool.false_eq_true, ↓reduceIte]
                 exact ⟨fun hc => iht m (h.1 hc), fun hc => ihe m (h.2 hc)⟩
      | true =>
        simp only [Bool.false_eq_true, ↓reduceIte]; cases hc : c.val with
        | false => exact ihe m (h.2 hc)
        | true =>
          exact False.elim (by have hw' := iht m (h.1 hc); rwa [Expr.isHlt_true_eq ht] at hw')
  | jump _ _ | ret _ | exit _ _ | hlt => exact fun _ h => h
  | group bodies k ihb ihk =>
    intro m h Js hc; refine ihk Js m (h Js ?_); rw [closed_iff] at hc ⊢
    exact fun i xs m' hb => hc i xs m' (assumeElimB_get (bodies Js) i xs ▸ ihb Js i xs m' hb)

/-- Relational well-formedness preservation for `assumeElim`, proved via `Wf.induct`. -/
public theorem assumeElim_wf {V₁ V₂ : Ty → Type} {L₁ L₂ : List Ty → Type} {rs : List Ty}
    {G : Ctx V₁ V₂} {D : Ctx L₁ L₂} {e₁ : Expr V₁ L₁ rs} {e₂ : Expr V₂ L₂ rs}
    (hwf : Wf G D e₁ e₂) : Wf G D (assumeElim e₁) (assumeElim e₂) := by
  induction hwf using Wf.induct with
  | let_ hop _ ih => exact .let_ hop ih | load t ha _ ih => exact .load t ha ih
  | store hv ha _ ih =>
    dsimp only [assumeElim]; rw [ih.isHlt_eq]; split; exact .hlt; exact .store hv ha ih
  | call f hargs _ ih => exact .call f hargs ih
  | jnz hc _ _ iht ihe => dsimp only [assumeElim, mkJnzAssume]; rw [iht.isHlt_eq, ihe.isHlt_eq]
                          split; exact iht; split; exact ihe; exact .jnz hc iht ihe
  | jump hj hargs => exact .jump hj hargs | ret hvs => exact .ret hvs
  | exit f hargs => exact .exit f hargs | hlt => exact .hlt
  | group _ _ ihb ihk => refine .group (fun Js₁ Js₂ => WfB.of_get fun i xs₁ xs₂ => ?_) ihk
                         rw [assumeElimB_get, assumeElimB_get]; exact ihb Js₁ Js₂ i xs₁ xs₂
private def trueTupCont : (sig : List (List Ty)) → Tup Cont sig
  | [] => () | _ :: sig => (fun _ _ => True, trueTupCont sig)
private theorem closed_trueTupCont (Γ : Env) {rs : List Ty} (Q : Post rs) (X : XPost) :
    {sig : List (List Ty)} → (bs : Blocks Val Cont rs sig) → Closed Γ Q X bs (trueTupCont sig)
  | [], .nil => trivial | _ :: _, .cons _ bs => ⟨fun _ _ _ => trivial, closed_trueTupCont Γ Q X bs⟩

mutual
/-- `TFlat.assumeElim` preserves `TFlat.wfCheck`. -/
public theorem TFlat.wfCheck_assumeElim {rs : List Ty} :
    {Γ : List Ty} → {Δ : List (List Ty)} → {tf : TFlat rs} →
    tf.wfCheck Γ Δ = true → tf.assumeElim.wfCheck Γ Δ = true
  | Γ, Δ, .let_ _ k, hwf | Γ, Δ, .load _ _ k, hwf | Γ, Δ, .store _ _ k, hwf => by
    simp only [TFlat.wfCheck, Bool.and_eq_true] at hwf; dsimp only [TFlat.assumeElim]
    split <;> simp_all [TFlat.wfCheck, TFlat.wfCheck_assumeElim]
  | Γ, Δ, .call f bs args k, hwf => by
    simp only [TFlat.wfCheck, TFlat.assumeElim, Bool.and_eq_true] at hwf ⊢
    exact ⟨hwf.1, TFlat.wfCheck_assumeElim hwf.2⟩
  | Γ, Δ, .jnz c t e, hwf => by
    simp only [TFlat.wfCheck, Bool.and_eq_true] at hwf
    have ht := TFlat.wfCheck_assumeElim hwf.1.2; have he := TFlat.wfCheck_assumeElim hwf.2
    dsimp only [TFlat.assumeElim, TFlat.mkJnzAssume]; split <;> split <;> simp_all [TFlat.wfCheck]
  | _, _, .jump _ _, hwf | _, _, .ret _, hwf | _, _, .exit _ _, hwf | _, _, .hlt, hwf => hwf
  | Γ, Δ, .group bodies k, hwf => by
    simp only [TFlat.wfCheck, Bool.and_eq_true] at hwf
    have hb := TBlocks.wfCheck_assumeElim hwf.1; have hk := TFlat.wfCheck_assumeElim hwf.2
    dsimp only [TFlat.assumeElim]; split <;> simp_all [TFlat.wfCheck]
/-- Block-list companion of `TFlat.wfCheck_assumeElim`. -/
public theorem TBlocks.wfCheck_assumeElim {rs : List Ty} :
    {sig : List (List Ty)} → {Γ : List Ty} → {Δ : List (List Ty)} → {tb : TBlocks rs sig} →
    tb.wfCheck Γ Δ = true → tb.assumeElim.wfCheck Γ Δ = true
  | _, _, _, .nil, hwf => hwf | _, Γ, Δ, .cons b bs, hwf => by
    simp only [TBlocks.wfCheck, TBlocks.assumeElim, Bool.and_eq_true] at hwf ⊢
    exact ⟨TFlat.wfCheck_assumeElim hwf.1, TBlocks.wfCheck_assumeElim hwf.2⟩
end

/-- Soundness of semantic `.hlt` recognition on `TFlat`: `tf.isHlt = true` contradicts `wp`. -/
public theorem TFlat.isHlt_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {vs : List ((t : Ty) × Val t)} {ls : List ((ts : List Ty) × Cont ts)} (m : Mem 64) :
    (tf : TFlat rs) → tf.isHlt = true → wp Γ Q X (denote Val Cont tf vs ls) m → False
  | .hlt, _, hw => hw
  | .let_ op k, hk, hw => by
    dsimp only [denote] at hw; cases ha : denoteArgs vs op.args with
    | none => rw [ha] at hw; exact hw
    | some _ => rw [ha] at hw; exact op.code.wp_false _ (OpCode.wp_mono _ _ (fun _ =>
        TFlat.isHlt_wp m k hk) hw)
  | .load t a k, hk, hw => by
    dsimp only [denote] at hw; cases ha : denoteArg vs a with
    | none => rw [ha] at hw; exact hw
    | some _ => rw [ha] at hw; obtain ⟨_, _, hkv⟩ := hw; exact TFlat.isHlt_wp m k hk hkv
  | .store v a k, hk, hw => by
    dsimp only [denote] at hw; cases hv : denoteArg vs v <;> cases ha : denoteArg vs a <;>
      simp only [hv, ha] at hw <;> first | exact hw | exact TFlat.isHlt_wp _ k hk hw.2
  | .jnz c t e, hte, hw => by
    simp only [TFlat.isHlt, Bool.and_eq_true] at hte; dsimp only [denote] at hw
    cases hc : denoteArg vs c with
    | none => rw [hc] at hw; exact hw
    | some c' => rw [hc] at hw; cases hv : c'.val with
      | true => exact TFlat.isHlt_wp m t hte.1 (hw.1 hv)
      | false => exact TFlat.isHlt_wp m e hte.2 (hw.2 hv)
  | .group (sig := sig) _ k, hk, hw =>
    TFlat.isHlt_wp m k hk (hw (trueTupCont sig) (closed_trueTupCont Γ Q X _))

mutual
/-- Weakest-precondition preservation for semantic `TFlat.assumeElim`. -/
public theorem TFlat.assumeElim_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} :
    (tf : TFlat rs) → ∀ vs ls m,
    wp Γ Q X (denote Val Cont tf vs ls) m → wp Γ Q X (denote Val Cont tf.assumeElim vs ls) m
  | .let_ op k, vs, ls, m, hw => by
    dsimp only [TFlat.assumeElim, denote] at hw ⊢; cases ha : denoteArgs vs op.args with
    | none => rw [ha] at hw; split; exact hw; simpa [denote, ha] using hw
    | some args' =>
      rw [ha] at hw; dsimp only [wp] at hw ⊢; split
      · next hk => exact op.code.wp_false _ (Op.wp_mono (fun _ => TFlat.isHlt_wp m k.assumeElim hk)
          (Op.wp_mono (fun r hr => TFlat.assumeElim_wp k (pushTup r vs) ls m hr) hw))
      · simpa [denote, ha, wp] using
          Op.wp_mono (fun r => TFlat.assumeElim_wp k (pushTup r vs) ls m) hw
  | .load t a k, vs, ls, m, hw => by
    dsimp only [TFlat.assumeElim, denote] at hw ⊢; cases ha : denoteArg vs a with
    | none => rw [ha] at hw; split; exact hw; simpa [denote, ha] using hw
    | some _ =>
      rw [ha] at hw; obtain ⟨v, hv, hkv⟩ := hw; split
      · next hk => exact TFlat.isHlt_wp m _ hk (TFlat.assumeElim_wp k (⟨t, v⟩ :: vs) ls m hkv)
      · simpa [denote, ha] using ⟨v, hv, TFlat.assumeElim_wp k (⟨t, v⟩ :: vs) ls m hkv⟩
  | .store v a k, vs, ls, m, hw => by
    dsimp only [TFlat.assumeElim, denote] at hw ⊢; cases hv : denoteArg vs v with
    | none => rw [hv] at hw; split <;> simp [denote, hv, hw]
    | some _ => cases ha : denoteArg vs a with
      | none => rw [hv, ha] at hw; split <;> simp [denote, hv, ha, hw]
      | some _ =>
        simp only [hv, ha] at hw; split
        · next hk => exact TFlat.isHlt_wp _ k.assumeElim hk (TFlat.assumeElim_wp k vs ls _ hw.2)
        · simpa [denote, hv, ha] using ⟨hw.1, TFlat.assumeElim_wp k vs ls _ hw.2⟩
  | .call f bs args k, vs, ls, m, hw => by
    dsimp only [TFlat.assumeElim, denote] at hw ⊢; cases ha : denoteArgs vs args with
    | none => rw [ha] at hw; exact hw
    | some _ => rw [ha] at hw; obtain ⟨P, E, hΓ, hP, hE⟩ := hw; exact ⟨P, E, hΓ,
        fun r m' hr => TFlat.assumeElim_wp k (pushTup r vs) ls m' (hP r m' hr), hE⟩
  | .jnz c t e, vs, ls, m, hw => by
    dsimp only [denote] at hw; cases hc : denoteArg vs c with
    | none => rw [hc] at hw; exact False.elim hw
    | some c' =>
      rw [hc] at hw; dsimp only [TFlat.assumeElim, TFlat.mkJnzAssume]; split <;> split
      · next he ht => cases hv : c'.val with
        | true => exact TFlat.isHlt_wp m t.assumeElim ht (TFlat.assumeElim_wp t vs ls m (hw.1 hv))
        | false => exact TFlat.isHlt_wp m e.assumeElim he (TFlat.assumeElim_wp e vs ls m (hw.2 hv))
      · next he _ => cases hv : c'.val with
        | true => exact TFlat.assumeElim_wp t vs ls m (hw.1 hv)
        | false => exact False.elim (TFlat.isHlt_wp m _ he (TFlat.assumeElim_wp _ _ _ _ (hw.2 hv)))
      · next _ ht => cases hv : c'.val with
        | true => exact False.elim (TFlat.isHlt_wp m _ ht (TFlat.assumeElim_wp _ _ _ _ (hw.1 hv)))
        | false => exact TFlat.assumeElim_wp e vs ls m (hw.2 hv)
      · simpa [denote, hc] using ⟨fun hv => TFlat.assumeElim_wp t vs ls m (hw.1 hv),
          fun hv => TFlat.assumeElim_wp e vs ls m (hw.2 hv)⟩
  | .jump _ _, _, _, _, hw | .ret _, _, _, _, hw | .exit _ _, _, _, _, hw | .hlt, _, _, _, hw => hw
  | .group (sig := sig) bodies k, vs, ls, m, hw => by
    dsimp only [TFlat.assumeElim]; split
    · next hk => exact TFlat.isHlt_wp m k.assumeElim hk (TFlat.assumeElim_wp k vs
        (pushTup (trueTupCont sig) ls) m (hw (trueTupCont sig) (closed_trueTupCont Γ Q X _)))
    · intro Js hcl; exact TFlat.assumeElim_wp k vs (pushTup Js ls) m
        (hw Js (TBlocks.assumeElim_closed bodies vs (pushTup Js ls) Js hcl))
/-- Block-list companion of `TFlat.assumeElim_wp` for `Closed`. -/
public theorem TBlocks.assumeElim_closed {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} :
    {sig : List (List Ty)} → (tb : TBlocks rs sig) → ∀ vs ls (Js : Tup Cont sig),
    Closed Γ Q X (denoteB Val Cont tb.assumeElim vs ls) Js →
    Closed Γ Q X (denoteB Val Cont tb vs ls) Js
  | _, .nil, _, _, (), hc => hc | _, .cons b bs, vs, ls, (_, Js), hc =>
    ⟨fun xs m hb => hc.1 xs m (TFlat.assumeElim_wp b (pushTup xs vs) ls m hb),
      TBlocks.assumeElim_closed bs vs ls Js hc.2⟩
end

public theorem Func.assumeElim_wf {as rs : List Ty} {f : Func as rs} (_hf : f.Wf) :
    (Func.assumeElim f).Wf := Func.wf_of_denote (TFlat.assumeElim (reifyFunc f)) rfl
public theorem Func.assumeElim_spec {as rs : List Ty} {f : Func as rs} (hf : f.Wf) {Γ : Env}
    {xs : Tup Val as} {m : Mem 64} {Q : Post rs} {X : XPost}
    (h : Func.spec Γ f xs m Q X) : Func.spec Γ (Func.assumeElim f) xs m Q X :=
  TFlat.assumeElim_wp (reifyFunc f) (pushTup xs []) [] m (Func.renorm_spec hf h)
end LeanQbe.T
