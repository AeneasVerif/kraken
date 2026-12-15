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
private theorem ite_some_elim {α : Type} {p : Prop} [Decidable p] {a : α} {o : Option α}
    {x : α} {R : Prop} (h : (if p then some a else o) = some x)
    (ht : p → a = x → R) (hf : ¬p → o = some x → R) : R := by
  by_cases hp : p
  · rw [ite_eq_left hp] at h; exact ht hp (Option.some.inj h)
  · rw [ite_eq_right hp] at h; exact hf hp h

namespace MemLoadImpl
public theorem fkey64Beq_iff_eq {a b : FKey i64} : fkey64Beq a b = true ↔ a = b := by
  cases a <;> cases b
  · exact beq_iff_eq.trans ⟨congrArg Arg.var, Arg.var.inj⟩
  · exact ⟨Bool.noConfusion, fun h => nomatch h⟩
  · exact ⟨Bool.noConfusion, fun h => nomatch h⟩
  · exact beq_iff_eq.trans ⟨congrArg Arg.imm, Arg.imm.inj⟩
public theorem fkey32Beq_iff_eq {a b : FKey (.bits 32)} : fkey32Beq a b = true ↔ a = b := by
  cases a <;> cases b
  · exact beq_iff_eq.trans ⟨congrArg Arg.var, Arg.var.inj⟩
  · exact ⟨Bool.noConfusion, fun h => nomatch h⟩
  · exact ⟨Bool.noConfusion, fun h => nomatch h⟩
  · exact beq_iff_eq.trans ⟨congrArg Arg.imm, Arg.imm.inj⟩
public theorem idxKeyBeq_iff_eq {a b : IdxKey} : idxKeyBeq a b = true ↔ a = b := by
  cases a <;> cases b <;> first
    | exact ⟨fun _ => rfl, fun _ => rfl⟩
    | exact fkey64Beq_iff_eq.trans ⟨congrArg IdxKey.k64, IdxKey.k64.inj⟩
    | exact fkey32Beq_iff_eq.trans ⟨congrArg IdxKey.zext32, IdxKey.zext32.inj⟩
    | exact fkey32Beq_iff_eq.trans ⟨congrArg IdxKey.sext32, IdxKey.sext32.inj⟩
    | exact ⟨Bool.noConfusion, IdxKey.noConfusion⟩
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
private theorem spanDisjoint_aux {o₁ o₂ : BitVec 64} {b₁ b₂ i j : Nat}
    (h1 : o₁.toNat + b₁ ≤ o₂.toNat) (h2 : o₂.toNat + b₂ ≤ 2 ^ 64)
    (hi : i < b₁) (hj : j < b₂) : o₂ + BitVec.ofNat 64 j ≠ o₁ + BitVec.ofNat 64 i := by
  intro heq; have htn := congrArg BitVec.toNat heq
  have hj_lt : o₂.toNat + j < 2 ^ 64 := Nat.lt_of_lt_of_le (Nat.add_lt_add_left hj _) h2
  have hi_le : o₁.toNat + i < o₂.toNat := Nat.lt_of_lt_of_le (Nat.add_lt_add_left hi _) h1
  have hi_lt : o₁.toNat + i < 2 ^ 64 :=
    Nat.lt_of_lt_of_le hi_le (Nat.le_trans (Nat.le_add_right _ _) h2)
  rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.le_add_left _ _) hj_lt),
    Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.le_add_left _ _) hi_lt),
    Nat.mod_eq_of_lt hj_lt, Nat.mod_eq_of_lt hi_lt] at htn
  exact Nat.ne_of_gt (Nat.lt_of_lt_of_le hi_le (Nat.le_add_right _ _)) htn
namespace MemLoadImpl
public theorem spanDisjoint_sound {off₁ : BitVec 64} {bytes₁ : Nat}
    {off₂ : BitVec 64} {bytes₂ : Nat}
    (h : spanDisjoint off₁ bytes₁ off₂ bytes₂ = true) (base : BitVec 64) :
    ∀ i j, i < bytes₁ → j < bytes₂ →
      (base + off₂) + BitVec.ofNat 64 j ≠ (base + off₁) + BitVec.ofNat 64 i := by
  intro i j hi hj heq; rw [BitVec.add_assoc, BitVec.add_assoc] at heq
  have heq' : off₂ + BitVec.ofNat 64 j = off₁ + BitVec.ofNat 64 i := by
    have h0 := congrArg (-base + ·) heq
    rw [← BitVec.add_assoc (-base) base (off₂ + BitVec.ofNat 64 j),
      ← BitVec.add_assoc (-base) base (off₁ + BitVec.ofNat 64 i), BitVec.add_comm (-base) base,
      ← BitVec.sub_eq_add_neg, BitVec.sub_self, BitVec.zero_add, BitVec.zero_add] at h0
    exact h0
  simp only [spanDisjoint, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact spanDisjoint_aux h1 h2 hi hj heq'
  · exact spanDisjoint_aux h1 h2 hj hi heq'.symm
end MemLoadImpl

/-- Evaluation of an `IdxKey` under valuation `ρ`. -/
@[expose] public def IdxKey.eval (ρ : FEnv) (ik : IdxKey) : BitVec 64 :=
  IdxKey.casesOn ik 0#64 (fun k => k.fev ρ) (fun k => (k.fev ρ).setWidth 64)
    (fun k => (k.fev ρ).signExtend 64)
/-- All variable levels inside an `IdxKey` are `< next`. -/
@[expose] public def IdxKey.FLt (next : Nat) (ik : IdxKey) : Prop :=
  IdxKey.casesOn ik True (fun k => k.FLt next) (fun k => k.FLt next) (fun k => k.FLt next)
public theorem IdxKey.FLt.le {b₁ b₂ : Nat} (h : b₁ ≤ b₂) {ik : IdxKey} (hk : ik.FLt b₁) :
    ik.FLt b₂ := by
  cases ik with | none => trivial | k64 _ | zext32 _ | sext32 _ => exact FKey.FLt.le h hk
public theorem IdxKey.FLt.mono {b : Nat} {ik : IdxKey} (h : ik.FLt b) : ik.FLt (b + 1) :=
  h.le (Nat.le_succ b)
public theorem IdxKey.FLt.add {b k : Nat} {ik : IdxKey} (h : ik.FLt b) : ik.FLt (b + k) :=
  h.le (Nat.le_add_right b k)
private theorem IdxKey.eval_congr {ρ₁ ρ₂ : FEnv} {b : Nat}
    (h : ∀ {u} {k : FKey u}, k.FLt b → k.fev ρ₁ = k.fev ρ₂) {ik : IdxKey} (hk : ik.FLt b) :
    ik.eval ρ₁ = ik.eval ρ₂ := by
  cases ik with
  | none => rfl | k64 _ => exact h hk
  | zext32 _ => exact congrArg (BitVec.setWidth 64) (h hk)
  | sext32 _ => exact congrArg (BitVec.signExtend 64) (h hk)
public theorem IdxKey.eval_fupd {ρ : FEnv} {b : Nat} {u : Ty} (v : Val u) {ik : IdxKey}
    (h : ik.FLt b) : ik.eval (fupd ρ b v) = ik.eval ρ :=
  IdxKey.eval_congr (fun hk => FKey.fev_fupd v hk) h
public theorem IdxKey.eval_fupdTup {ρ : FEnv} {b : Nat} {ts : List Ty} (xs : Tup Val ts)
    {ik : IdxKey} (h : ik.FLt b) : ik.eval (fupdTup ρ b xs) = ik.eval ρ :=
  IdxKey.eval_congr (fun hk => FKey.fev_fupdTup xs hk) h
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
private theorem eval_var_eq (ρ : FEnv) (i : Nat) : (MemAddrKey.var i).eval ρ = ρ i64 i := by
  dsimp only [MemAddrKey.eval, MemAddrKey.baseEval, MemAddrKey.var, IdxKey.eval, FKey.fev]
  rw [BitVec.zero_mul, BitVec.add_zero, BitVec.add_zero]
private theorem eval_const_eq (ρ : FEnv) (c : BitVec 64) : (MemAddrKey.const c).eval ρ = c := by
  dsimp only [MemAddrKey.eval, MemAddrKey.baseEval, MemAddrKey.const, IdxKey.eval, FKey.fev]
  rw [BitVec.zero_mul, BitVec.add_zero, BitVec.zero_add]
/-- Symbolic address map agrees with valuation `ρ` below `next` and is empty above. -/
@[expose] public def BaseOffGood (ρ : FEnv) (next : Nat) (m : BaseOffMap) : Prop :=
  (∀ i < next, let e := m.getD i ⟨.var i, .k64 (.var i)⟩
    e.ak.FLt next ∧ e.ak.eval ρ = ρ i64 i ∧ e.idxSelf.FLt next ∧ e.idxSelf.eval ρ = ρ i64 i) ∧
  (∀ i ≥ next, m.find? i = none)
public theorem BaseOffGood.empty (ρ : FEnv) (next : Nat) : BaseOffGood ρ next .empty :=
  ⟨fun i hi => by simp only [Trie.getD_empty]; exact ⟨⟨hi, trivial⟩, eval_var_eq ρ i, hi, rfl⟩,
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
  refine ⟨fun i hi => ?_, fun i hi => hm.2 i (Nat.le_of_succ_le hi)⟩
  rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.1 hi) with hlt | rfl
  · exact hm.entry_fupd v hlt
  · simp only [Trie.getD, hm.2 i (Nat.le_refl i), Option.getD_none]
    exact ⟨⟨hi, trivial⟩, eval_var_eq _ i, hi, rfl⟩
public theorem BaseOffGood.upd_fupdTup {ρ : FEnv} {next : Nat} {m : BaseOffMap}
    (hm : BaseOffGood ρ next m) {ts : List Ty} (xs : Tup Val ts) :
    BaseOffGood (fupdTup ρ next xs) (next + ts.length) m := by
  induction ts generalizing ρ next with
  | nil => cases xs; exact hm
  | cons _ ts ih =>
    rcases xs with ⟨x, xs⟩; have h1 := ih (hm.upd_fupd x) xs
    dsimp only [fupdTup, List.length_cons]; rwa [Nat.add_assoc, Nat.add_comm 1 ts.length] at h1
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
   fun i hi => by
     rw [Trie.find?_insert_ne m e (Nat.ne_of_gt hi)]; exact hm.2 i (Nat.le_of_succ_le hi)⟩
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
  | imm c =>
    dsimp only [resolveEntry]
    refine ⟨⟨trivial, trivial⟩, eval_const_eq ρ c, ?_, ?_⟩
    · by_cases h0 : (c == 0#64) = true
      · rw [ite_eq_left h0]; trivial
      · rw [ite_eq_right h0]; trivial
    · by_cases h0 : (c == 0#64) = true
      · rw [ite_eq_left h0, beq_iff_eq.1 h0]; rfl
      · rw [ite_eq_right h0]; rfl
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
private theorem ak_eval_of_const {ρ : FEnv} {ak : MemAddrKey} {v : BitVec 64}
    (ev : ak.eval ρ = v) (hb : ak.base = .imm 0#64) (hs : ak.scale = 0#64) : ak.off = v := by
  dsimp only [MemAddrKey.eval, MemAddrKey.baseEval] at ev
  rw [hb, hs, show FKey.fev ρ (.imm 0#64 : FKey i64) = 0#64 from rfl,
    BitVec.mul_zero, BitVec.add_zero, BitVec.zero_add] at ev; exact ev
private theorem ak_eval_of_scale0 {ρ : FEnv} {ak : MemAddrKey} {v : BitVec 64}
    (ev : ak.eval ρ = v) (hs : ak.scale = 0#64) : ak.base.fev ρ + ak.off = v := by
  dsimp only [MemAddrKey.eval, MemAddrKey.baseEval] at ev
  rw [hs, BitVec.mul_zero, BitVec.add_zero] at ev; exact ev
private theorem ak_eval_of_base0 {ρ : FEnv} {ak : MemAddrKey} {v : BitVec 64}
    (ev : ak.eval ρ = v) (hb : ak.base = .imm 0#64) : ak.idx.eval ρ * ak.scale + ak.off = v := by
  dsimp only [MemAddrKey.eval, MemAddrKey.baseEval] at ev
  rw [hb, show FKey.fev ρ (.imm 0#64 : FKey i64) = 0#64 from rfl, BitVec.zero_add] at ev; exact ev
private theorem addAddr_off_l {ρ : FEnv} {next : Nat} {ka kb : MemAddrKey} {vx vy : Val i64}
    (hkB : kb.FLt next) (evA : ka.eval ρ = vx) (evB : kb.eval ρ = vy)
    (hc : (fkey64Beq ka.base (.imm 0#64) && ka.scale == 0#64) = true) :
    ({ kb with off := kb.off + ka.off } : MemAddrKey).FLt next ∧
      ({ kb with off := kb.off + ka.off } : MemAddrKey).eval ρ = vx + vy := by
  have hcp := (Bool.and_eq_true _ _).mp hc
  have ha := ak_eval_of_const evA (fkey64Beq_iff_eq.1 hcp.1) (beq_iff_eq.1 hcp.2)
  refine ⟨hkB, ?_⟩; dsimp only [MemAddrKey.eval, MemAddrKey.baseEval] at evB ⊢
  rw [← BitVec.add_assoc, evB, ha, BitVec.add_comm]
private theorem addAddr_bs_l {ρ : FEnv} {next : Nat} {ka kb : MemAddrKey} {vx vy : Val i64}
    (hkA : ka.FLt next) (hkB : kb.FLt next) (evA : ka.eval ρ = vx) (evB : kb.eval ρ = vy)
    (hc : (ka.scale == 0#64 && fkey64Beq kb.base (.imm 0#64)) = true) :
    ({ base := ka.base, idx := kb.idx, scale := kb.scale,
       off := ka.off + kb.off } : MemAddrKey).FLt next ∧
      ({ base := ka.base, idx := kb.idx, scale := kb.scale,
         off := ka.off + kb.off } : MemAddrKey).eval ρ = vx + vy := by
  have hcp := (Bool.and_eq_true _ _).mp hc
  refine ⟨⟨hkA.1, hkB.2⟩, ?_⟩; dsimp only [MemAddrKey.eval, MemAddrKey.baseEval]
  rw [bv_add4, ak_eval_of_scale0 evA (beq_iff_eq.1 hcp.1),
    ak_eval_of_base0 evB (fkey64Beq_iff_eq.1 hcp.2)]
private theorem addAddr_var2 {ρ : FEnv} {next : Nat} {v₁ v₂ : Nat} {k₂ : IdxKey}
    {o₁ o₂ : BitVec 64} {x y : Val i64} (hv : FKey.FLt next (.var v₁ : FKey i64))
    (hkf : k₂.FLt next) (hke : k₂.eval ρ = FKey.fev ρ (.var v₂ : FKey i64))
    (hx : FKey.fev ρ (.var v₁ : FKey i64) + o₁ = x)
    (hy : FKey.fev ρ (.var v₂ : FKey i64) + o₂ = y) :
    ({ base := .var v₁, idx := k₂, scale := 1#64, off := o₁ + o₂ : MemAddrKey }).FLt next ∧
      ({ base := .var v₁, idx := k₂, scale := 1#64,
         off := o₁ + o₂ : MemAddrKey }).eval ρ = x + y :=
  ⟨⟨hv, hkf⟩, by
    dsimp only [MemAddrKey.eval, MemAddrKey.baseEval]; rw [hke, BitVec.mul_one, bv_add4, hx, hy]⟩
namespace MemLoadImpl
public theorem addAddr_good {ρ : FEnv} {next : Nat} {m : BaseOffMap} (hm : BaseOffGood ρ next m)
    {x y : FKey i64} (hx : x.FLt next) (hy : y.FLt next) {ak : MemAddrKey}
    (h : addAddr m x y = some ak) : ak.FLt next ∧ ak.eval ρ = x.fev ρ + y.fev ρ := by
  obtain ⟨h1Flt, h1Ev⟩ := resolveKey_good hm hx; obtain ⟨h2Flt, h2Ev⟩ := resolveKey_good hm hy
  dsimp only [addAddr] at h
  refine ite_some_elim h (fun c1 he => he ▸ addAddr_off_l h2Flt h1Ev h2Ev c1) fun _ h => ?_
  refine ite_some_elim h (fun c2 he => by
    subst he; have r := addAddr_off_l h1Flt h2Ev h1Ev c2
    exact ⟨r.1, r.2.trans (BitVec.add_comm _ _)⟩)
    fun _ h => ?_
  refine ite_some_elim h (fun c3 he => he ▸ addAddr_bs_l h1Flt h2Flt h1Ev h2Ev c3) fun _ h => ?_
  refine ite_some_elim h (fun c4 he => by
    subst he; have r := addAddr_bs_l h2Flt h1Flt h2Ev h1Ev c4; refine ⟨r.1, ?_⟩
    dsimp only [MemAddrKey.eval, MemAddrKey.baseEval] at r ⊢
    rw [BitVec.add_comm (resolveKey m x).off, r.2, BitVec.add_comm]) fun _ h => ?_
  by_cases c5 : ((resolveKey m x).scale == 0#64 && (resolveKey m y).scale == 0#64) = true
  · rw [ite_eq_left c5] at h; have c5p := (Bool.and_eq_true _ _).mp c5
    have ha1 := ak_eval_of_scale0 h1Ev (beq_iff_eq.1 c5p.1)
    have ha2 := ak_eval_of_scale0 h2Ev (beq_iff_eq.1 c5p.2)
    cases hb1 : (resolveKey m x).base <;> cases hb2 : (resolveKey m y).base <;>
      rw [hb1, hb2] at h <;> try cases h
    next v₁ v₂ =>
      have hv1 : FKey.FLt next (.var v₁) := hb1 ▸ h1Flt.1
      have hv2 : FKey.FLt next (.var v₂) := hb2 ▸ h2Flt.1
      obtain ⟨hi1Flt, hi1Ev⟩ := resolveIdx_good hm hv1
      obtain ⟨hi2Flt, hi2Ev⟩ := resolveIdx_good hm hv2
      refine ite_some_elim h
        (fun _ he => he ▸ addAddr_var2 hv1 hi2Flt hi2Ev (hb1 ▸ ha1) (hb2 ▸ ha2))
        fun hlt1 h => ?_
      refine ite_some_elim h (fun _ he => by
        subst he; have r := addAddr_var2 hv2 hi1Flt hi1Ev (hb2 ▸ ha2) (hb1 ▸ ha1)
        exact ⟨r.1, by rw [BitVec.add_comm (resolveKey m x).off, r.2, BitVec.add_comm]⟩)
        fun hlt2 h => ?_
      cases h
      have heqv : v₁ = v₂ := Nat.le_antisymm (Nat.le_of_not_lt hlt2) (Nat.le_of_not_lt hlt1)
      subst heqv; rw [hb1] at ha1; rw [hb2] at ha2; refine ⟨⟨trivial, hi1Flt⟩, ?_⟩
      dsimp only [MemAddrKey.eval, MemAddrKey.baseEval]
      rw [hi1Ev, show FKey.fev ρ (.imm 0#64 : FKey i64) = 0#64 from rfl, BitVec.zero_add,
        show (2#64 : BitVec 64) = 1#64 + 1#64 from rfl, BitVec.mul_add, BitVec.mul_one,
        bv_add4, ha1, ha2]
  · rw [ite_eq_right c5] at h; cases h
public theorem subAddr_good {ρ : FEnv} {next : Nat} {m : BaseOffMap} (hm : BaseOffGood ρ next m)
    {x y : FKey i64} (hx : x.FLt next) (hy : y.FLt next) {ak : MemAddrKey}
    (h : subAddr m x y = some ak) : ak.FLt next ∧ ak.eval ρ = x.fev ρ - y.fev ρ := by
  obtain ⟨h1Flt, h1Ev⟩ := resolveKey_good hm hx; have h2Ev := (resolveKey_good hm hy).2
  dsimp only [subAddr] at h; refine ite_some_elim h (fun c he => ?_) (fun _ h => nomatch h)
  subst he; have cp := (Bool.and_eq_true _ _).mp c
  have ha2 := ak_eval_of_const h2Ev (fkey64Beq_iff_eq.1 cp.1) (beq_iff_eq.1 cp.2)
  refine ⟨h1Flt, ?_⟩; dsimp only [MemAddrKey.eval, MemAddrKey.baseEval] at h1Ev ⊢
  rw [BitVec.sub_eq_add_neg, ← BitVec.add_assoc, h1Ev, ha2, ← BitVec.sub_eq_add_neg]
public theorem scaleAddr_good {ρ : FEnv} {next : Nat} {m : BaseOffMap} (hm : BaseOffGood ρ next m)
    {arg : FKey i64} (harg : arg.FLt next) (d : BitVec 64) {ak : MemAddrKey}
    (h : scaleAddr m arg d = some ak) : ak.FLt next ∧ ak.eval ρ = arg.fev ρ * d := by
  obtain ⟨haFlt, haEv⟩ := resolveKey_good hm harg; dsimp only [scaleAddr] at h
  have h0 : FKey.fev ρ (Arg.imm 0#64 : FKey i64) = 0#64 := rfl
  refine ite_some_elim h (fun cd0 he => by
    subst he; rw [beq_iff_eq.1 cd0, BitVec.mul_zero]
    exact ⟨⟨trivial, trivial⟩, eval_const_eq ρ 0#64⟩)
    fun _ h => ?_
  refine ite_some_elim h (fun cd1 he => by
    subst he; rw [beq_iff_eq.1 cd1, BitVec.mul_one]; exact ⟨haFlt, haEv⟩) fun _ h => ?_
  refine ite_some_elim h (fun c1 he => by
    subst he; have c1p := (Bool.and_eq_true _ _).mp c1
    have ha := ak_eval_of_const haEv (fkey64Beq_iff_eq.1 c1p.1) (beq_iff_eq.1 c1p.2)
    exact ⟨⟨trivial, trivial⟩, (eval_const_eq ρ _).trans (ha ▸ rfl)⟩) fun _ h => ?_
  refine ite_some_elim h (fun c2 he => by
    subst he; have ha := ak_eval_of_base0 haEv (fkey64Beq_iff_eq.1 c2)
    refine ⟨⟨trivial, haFlt.2⟩, ?_⟩; dsimp only [MemAddrKey.eval, MemAddrKey.baseEval]
    rw [h0, BitVec.zero_add, ← BitVec.mul_assoc, ← BitVec.add_mul, ha]) fun _ h => ?_
  refine ite_some_elim h (fun c3 he => by
    subst he; have ha := ak_eval_of_scale0 haEv (beq_iff_eq.1 c3)
    obtain ⟨hiFlt, hiEv⟩ := resolveIdx_good hm haFlt.1; refine ⟨⟨trivial, hiFlt⟩, ?_⟩
    dsimp only [MemAddrKey.eval, MemAddrKey.baseEval]
    rw [hiEv, h0, BitVec.zero_add, ← BitVec.add_mul, ha])
    (fun _ h => nomatch h)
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
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_mul, BitVec.toNat_twoPow, Nat.shiftLeft_eq,
    Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (Nat.le_refl 2) (Nat.mod_lt _ (Nat.succ_pos 63)))]

/-- Evaluate a tuple of `FKey`s under valuation `ρ`. -/
@[expose] public def tupFev (ρ : FEnv) : {ts : List Ty} → Tup FKey ts → Tup Val ts
  | [] => fun _ => () | _ :: _ => fun p => (p.1.fev ρ, tupFev ρ p.2)
/-- Every `FKey` in a tuple has variable levels `< next`. -/
@[expose] public def TupFLt (next : Nat) : {ts : List Ty} → Tup FKey ts → Prop
  | [] => fun _ => True | _ :: _ => fun p => p.1.FLt next ∧ TupFLt next p.2
public theorem BaseOffGood.stepBaseOff_same {ρ : FEnv} {next : Nat} {m : BaseOffMap}
    (hm : BaseOffGood ρ next m) {sig ts : List Ty} (code : OpCode sig ts)
    (kargs : Tup FKey sig) (heq : stepBaseOff next m code kargs = m)
    (args₂ : Tup (Arg Val) sig) (P : Tup Val ts → Prop) (hw : code.wp (vals args₂) P) :
    code.wp (vals args₂) (fun xs =>
      P xs ∧ BaseOffGood (fupdTup ρ next xs) (next + ts.length)
        (stepBaseOff next m code kargs)) := by
  rw [heq]; exact OpCode.wp_mono _ _ (fun xs h => ⟨h, hm.upd_fupdTup xs⟩) hw
private theorem stepBaseOff_eq_m_of_ne (next : Nat) (m : BaseOffMap) {sig ts : List Ty}
    (code : OpCode sig ts) (kargs : Tup FKey sig)
    (h2 : ¬ (sig = [i64, i64] ∧ ts = [i64])) (h1 : ¬ (sig = [i64] ∧ ts = [i64]))
    (h32 : ¬ (sig = [.bits 32] ∧ ts = [i64])) : stepBaseOff next m code kargs = m := by
  dsimp only [stepBaseOff]
  by_cases hs2 : sig = [i64, i64]
  · rw [dite_eq_left hs2, dite_eq_right (fun ht => h2 ⟨hs2, ht⟩)]
  · rw [dite_eq_right hs2]
    by_cases hs1 : sig = [i64]
    · rw [dite_eq_left hs1, dite_eq_right (fun ht => h1 ⟨hs1, ht⟩)]
    · rw [dite_eq_right hs1]
      by_cases hs32 : sig = [.bits 32]
      · rw [dite_eq_left hs32, dite_eq_right (fun ht => h32 ⟨hs32, ht⟩)]
      · rw [dite_eq_right hs32]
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
    have hxa : x.fev ρ = a₂.val := congrArg Prod.fst hvals
    have hyb : y.fev ρ = b₂.val := congrArg (fun p => p.2.1) hvals
    have hst : stepBaseOff next m code (x, y, ()) = stepBaseOff2 next m code x y := rfl
    by_cases hadd : code = .add i64
    · subst hadd; dsimp only [vals] at hw ⊢; rw [OpCode.wp_add] at hw ⊢
      refine ⟨hw, ?_⟩; rw [hst]; dsimp only [stepBaseOff2, lift2, fupdTup]
      exact hm.insertAddrOpt _ fun _ hak =>
        have hr := addAddr_good hm hx hy hak; ⟨hr.1, by rw [hr.2, hxa, hyb]⟩
    · by_cases hsub : code = .sub i64
      · subst hsub; dsimp only [vals] at hw ⊢; rw [OpCode.wp_sub] at hw ⊢
        refine ⟨hw, ?_⟩; rw [hst]; dsimp only [stepBaseOff2, lift2, fupdTup]
        exact hm.insertAddrOpt _ fun _ hak =>
          have hr := subAddr_good hm hx hy hak; ⟨hr.1, by rw [hr.2, hxa, hyb]⟩
      · by_cases hmul : code = .mul i64
        · subst hmul; dsimp only [vals] at hw ⊢; rw [OpCode.wp_mul] at hw ⊢
          refine ⟨hw, ?_⟩; rw [hst]; dsimp only [stepBaseOff2, lift2, fupdTup]
          cases y with
          | imm d => exact hm.insertAddrOpt _ fun _ hak =>
              have hr := scaleAddr_good hm hx d hak; ⟨hr.1, by rw [hr.2, hxa, ← hyb]; rfl⟩
          | var _ => cases x with
            | imm d => exact hm.insertAddrOpt _ fun _ hak =>
                have hr := scaleAddr_good hm hy d hak
                ⟨hr.1, by rw [hr.2, hyb, ← hxa]; exact BitVec.mul_comm _ _⟩
            | var _ => exact hm.upd_fupd _
        · by_cases hshl : code = .shl i64
          · subst hshl; dsimp only [vals] at hw ⊢; rw [OpCode.wp_shl] at hw ⊢
            refine ⟨hw, ?_⟩; rw [hst]; dsimp only [stepBaseOff2, lift2, fupdTup]
            cases y with
            | imm d => exact hm.insertAddrOpt _ fun _ hak =>
                have hr := scaleAddr_good hm hx (BitVec.twoPow 64 (d.toNat % 64)) hak
                ⟨hr.1, by rw [hr.2, hxa, bv64_shiftLeft_eq_mul_twoPow, ← hyb]; rfl⟩
            | var _ => exact hm.upd_fupd _
          · refine hm.stepBaseOff_same code _ ?_ (a₂, b₂, ()) P hw
            rw [hst]; dsimp only [stepBaseOff2]
            rw [ite_eq_right hadd, ite_eq_right hsub, ite_eq_right hmul, ite_eq_right hshl]
  · by_cases h1 : sig = [i64] ∧ ts = [i64]
    · rcases h1 with ⟨rfl, rfl⟩; rcases kargs with ⟨x, ⟨⟩⟩; rcases args₂ with ⟨a₂, ⟨⟩⟩
      rcases hklt with ⟨hx, _⟩; dsimp only [tupFev, vals] at hvals
      have hxa : x.fev ρ = a₂.val := congrArg Prod.fst hvals
      by_cases hcopy : code = .copy i64
      · subst hcopy; obtain ⟨hakFlt, hakEv, hiFlt, hiEv⟩ := resolveEntry_good hm hx
        dsimp only [vals] at hw ⊢; rw [OpCode.wp_copy] at hw ⊢
        exact ⟨hw, hm.insert_old _ hakFlt (hakEv.trans hxa) hiFlt (hiEv.trans hxa)⟩
      · refine hm.stepBaseOff_same code _ ?_ (a₂, ()) P hw
        dsimp only [stepBaseOff]
        rw [dite_eq_right (fun h => nomatch h), dite_eq_left rfl, dite_eq_left rfl,
          ite_eq_right hcopy]
    · by_cases h32 : sig = [.bits 32] ∧ ts = [i64]
      · rcases h32 with ⟨rfl, rfl⟩; rcases kargs with ⟨x, ⟨⟩⟩; rcases args₂ with ⟨a₂, ⟨⟩⟩
        rcases hklt with ⟨hx, _⟩; dsimp only [tupFev, vals] at hvals
        have hxa : x.fev ρ = a₂.val := congrArg Prod.fst hvals
        have insIdx (v : Val i64) (ik : IdxKey) (hif : ik.FLt (next + 1))
            (hie : ik.eval (fupd ρ next v) = v) := hm.insert_next v (e := ⟨.var next, ik⟩)
          ⟨Nat.lt_succ_self next, trivial⟩
          ((eval_var_eq (fupd ρ next v) next).trans (fupd_eq ρ next v)) hif hie
        by_cases hz : code = .zext 32 64
        · subst hz; dsimp only [vals] at hw ⊢; rw [OpCode.wp_zext] at hw ⊢
          refine ⟨hw, insIdx _ _ hx.mono ?_⟩
          dsimp only [IdxKey.eval]; rw [FKey.fev_fupd _ hx, hxa]
        · by_cases hsx : code = .sext 32 64
          · subst hsx; dsimp only [vals] at hw ⊢; rw [OpCode.wp_sext] at hw ⊢
            refine ⟨hw, insIdx _ _ hx.mono ?_⟩
            dsimp only [IdxKey.eval]; rw [FKey.fev_fupd _ hx, hxa]
          · refine hm.stepBaseOff_same code _ ?_ (a₂, ()) P hw
            dsimp only [stepBaseOff]
            rw [dite_eq_right (fun h => nomatch h), dite_eq_right (fun h => nomatch h),
              dite_eq_left rfl, dite_eq_left rfl, ite_eq_right hz, ite_eq_right hsx]
      · exact hm.stepBaseOff_same code kargs (stepBaseOff_eq_m_of_ne next m code kargs h2 h1 h32)
          args₂ P hw
end MemLoadImpl

/-! ## Context invariants (`KGood`, `MGood`), cache invariants, and group summaries -/
/-- `K`-context agreement with valuation `ρ` below `next`. -/
@[expose] public def KGood (ρ : FEnv) (next : Nat) (Gk : Ctx K Val) : Prop :=
  CtxPred (fun t k v => k < next ∧ ρ t k = v) Gk
public theorem KGood.cons {ρ : FEnv} {next : Nat} {Gk : Ctx K Val}
    (hG : KGood ρ next Gk) {t : Ty} (v : Val t) :
    KGood (fupd ρ next v) (next + 1) (⟨t, next, v⟩ :: Gk) :=
  CtxPred.cons ⟨Nat.lt_succ_self _, fupd_eq ρ next v⟩
    (CtxPred.mono (fun h => ⟨Nat.lt_succ_of_lt h.1, (fupd_ne ρ v (Nat.ne_of_lt h.1)).trans h.2⟩) hG)
public theorem KGood.upd_all {ρ : FEnv} {next : Nat} {Gk : Ctx K Val}
    (hG : KGood ρ next Gk) {ts : List Ty} (xs : Tup Val ts) :
    KGood (fupdTup ρ next xs) (next + ts.length) Gk :=
  CtxPred.mono (fun h =>
    ⟨Nat.lt_of_lt_of_le h.1 (Nat.le_add_right _ _), (fupdTup_lt ρ xs h.1).trans h.2⟩) hG
private theorem kGood_zip_levels (us : List Ty) (ρ₀ : FEnv) (ys : Tup Val us) (b : Nat) :
    KGood (fupdTup ρ₀ b ys) (b + us.length) (Tup.zip (Tup.levels us b) ys) := by
  induction us generalizing ρ₀ b with
  | nil => cases ys; exact fun _ hp => nomatch hp
  | cons _ us ih =>
    rcases ys with ⟨y, ys⟩; intro p hp; dsimp only [Tup.levels, Tup.zip] at hp; cases hp with
    | head => exact ⟨Nat.lt_add_of_pos_right (Nat.succ_pos _), by
        dsimp only [fupdTup]; rw [fupdTup_lt (fupd ρ₀ b y) ys (Nat.lt_succ_self b), fupd_eq]⟩
    | tail _ hp =>
      have h1 := ih (fupd ρ₀ b y) ys (b + 1) p hp
      dsimp only [fupdTup, List.length_cons]; rwa [Nat.add_assoc, Nat.add_comm 1 us.length] at h1
public theorem KGood.freshTup {ρ : FEnv} {next : Nat} {Gk : Ctx K Val}
    (hG : KGood ρ next Gk) {ts : List Ty} (xs : Tup Val ts) :
    KGood (fupdTup ρ next xs) (next + ts.length) (Tup.zip (Tup.levels ts next) xs ++ Gk) :=
  fun p hp => (List.mem_append.1 hp).elim (kGood_zip_levels ts ρ xs next p) (hG.upd_all xs p)
public theorem ArgRel.k_lt {ρ : FEnv} {next : Nat} {Gk : Ctx K Val} (hG : KGood ρ next Gk)
    {t : Ty} {ak : Arg K t} {a₂ : Arg Val t} (h : ArgRel Gk t ak a₂) : FKey.FLt next ak := by
  cases h with | var hm => exact (hG _ hm).1 | imm _ => trivial
public theorem ArgRel.k_ev {ρ : FEnv} {next : Nat} {Gk : Ctx K Val} (hG : KGood ρ next Gk)
    {t : Ty} {ak : Arg K t} {a₂ : Arg Val t} (h : ArgRel Gk t ak a₂) : FKey.fev ρ ak = a₂.val := by
  cases h with | var hm => exact (hG _ hm).2 | imm _ => rfl
public theorem TRel.k_lt {ρ : FEnv} {next : Nat} {Gk : Ctx K Val} (hG : KGood ρ next Gk)
    {ts : List Ty} {aks : Tup FKey ts} {as₂ : Tup (Arg Val) ts}
    (h : TRel (ArgRel Gk) aks as₂) : TupFLt next aks := by
  induction h with | nil => trivial | cons ha _ ih => exact ⟨ArgRel.k_lt hG ha, ih⟩
public theorem TRel.k_vals {ρ : FEnv} {next : Nat} {Gk : Ctx K Val} (hG : KGood ρ next Gk)
    {ts : List Ty} {aks : Tup FKey ts} {as₂ : Tup (Arg Val) ts}
    (h : TRel (ArgRel Gk) aks as₂) : tupFev ρ aks = vals as₂ := by
  induction h with | nil => rfl | cons ha _ ih => exact Prod.ext (ArgRel.k_ev hG ha) ih

/-! ## Subword `LowView` provenance, `MGood`, and `lookupCache_mem` -/
public theorem IdxKey.fltBool_iff_FLt {next : Nat} {ik : IdxKey} :
    ik.fltBool next = true ↔ ik.FLt next := by
  cases ik with
  | none => exact ⟨fun _ => trivial, fun _ => rfl⟩
  | k64 k | zext32 k | sext32 k =>
    cases k with
    | var _ => exact Iff.of_eq decide_eq_true_eq
    | imm _ => exact ⟨fun _ => trivial, fun _ => rfl⟩
public theorem MemAddrKey.fltBool_iff_FLt {next : Nat} {ak : MemAddrKey} :
    ak.fltBool next = true ↔ ak.FLt next := by
  rcases ak with ⟨base, _, _, _⟩
  cases base with
  | var _ =>
    dsimp only [MemAddrKey.fltBool, MemAddrKey.FLt, FKey.FLt]
    rw [Bool.and_eq_true, decide_eq_true_eq, IdxKey.fltBool_iff_FLt]
  | imm _ =>
    dsimp only [MemAddrKey.fltBool, MemAddrKey.FLt, FKey.FLt]
    rw [Bool.true_and, IdxKey.fltBool_iff_FLt]; exact ⟨fun h => ⟨trivial, h⟩, fun h => h.2⟩
/-- Semantic invariant for optional narrow low-bit provenance on `Val t`. -/
@[expose] public def LowGood (ρ : FEnv) (next : Nat) {t : Ty}
    (lv : Option (LowView Val t)) (v : Val t) : Prop :=
  Option.casesOn lv True fun l =>
    LowView.casesOn (motive := fun t' _ => Val t' → Prop) l
      (fun lw mw lout lkey v =>
        0 < lw ∧ lw = 8 * (Ty.bits lw).bytes ∧ 0 < mw ∧ mw = 8 * (Ty.bits mw).bytes ∧ lw ≤ mw ∧
        lkey.FLt next ∧ lkey.fev ρ = lout.val ∧
        (v : BitVec mw).setWidth lw = (lout.val : BitVec lw))
      v
public theorem LowGood.mono {ρ : FEnv} {b₁ b₂ : Nat} (h : b₁ ≤ b₂) {t : Ty}
    {lv : Option (LowView Val t)} {v : Val t} (hl : LowGood ρ b₁ lv v) : LowGood ρ b₂ lv v := by
  cases lv with | none => trivial | some l => cases l with | bits _ _ _ _ =>
    exact ⟨hl.1, hl.2.1, hl.2.2.1, hl.2.2.2.1, hl.2.2.2.2.1, hl.2.2.2.2.2.1.le h, hl.2.2.2.2.2.2⟩
public theorem LowGood.upd_one {ρ : FEnv} {b : Nat} {u : Ty} (w : Val u) {t : Ty}
    {lv : Option (LowView Val t)} {v : Val t} (hl : LowGood ρ b lv v) :
    LowGood (fupd ρ b w) (b + 1) lv v := by
  cases lv with | none => trivial | some l => cases l with | bits _ _ _ _ =>
    exact ⟨hl.1, hl.2.1, hl.2.2.1, hl.2.2.2.1, hl.2.2.2.2.1, hl.2.2.2.2.2.1.mono,
      by rw [FKey.fev_fupd w hl.2.2.2.2.2.1]; exact hl.2.2.2.2.2.2.1, hl.2.2.2.2.2.2.2⟩
public theorem LowGood.upd_fupdTup {ρ : FEnv} {b : Nat} {ts : List Ty} (xs : Tup Val ts) {t : Ty}
    {lv : Option (LowView Val t)} {v : Val t} (hl : LowGood ρ b lv v) :
    LowGood (fupdTup ρ b xs) (b + ts.length) lv v := by
  cases lv with | none => trivial | some l => cases l with | bits _ _ _ _ =>
    exact ⟨hl.1, hl.2.1, hl.2.2.1, hl.2.2.2.1, hl.2.2.2.2.1, hl.2.2.2.2.2.1.add,
      by rw [FKey.fev_fupdTup xs hl.2.2.2.2.2.1]; exact hl.2.2.2.2.2.2.1, hl.2.2.2.2.2.2.2⟩
/-- `MVal`-context agreement with valuation `ρ` below `next`, including `LowGood`. -/
@[expose] public def MGood (ρ : FEnv) (next : Nat) (G : Ctx (MVal Val) Val) : Prop :=
  (∀ p ∈ G, p.2.1.out.val = p.2.2 ∧ p.2.1.key.FLt next ∧ p.2.1.key.fev ρ = p.2.2) ∧
  ∀ p ∈ G, LowGood ρ next p.2.1.low p.2.2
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
private theorem freshMVals_low_none {ρ : FEnv} (us : List Ty) (ys : Tup Val us) (b : Nat) :
    ∀ p ∈ Tup.zip (freshMVals us ys b) ys, LowGood ρ (b + us.length) p.2.1.low p.2.2 := by
  induction us generalizing b with
  | nil => cases ys; exact fun _ hp => nomatch hp
  | cons _ us ih =>
    rcases ys with ⟨_, ys⟩; intro p hp; cases hp with
    | head => trivial
    | tail _ hp =>
      have h1 := ih ys (b + 1) p hp
      dsimp only [List.length_cons]; rwa [Nat.add_assoc, Nat.add_comm 1 us.length] at h1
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
    (h : ArgRel G t a₁ a₂) : a₁.mkey.FLt next := by
  have hr := FCtxGood.argRel_lt (out := MVal.out) (key := MVal.key) hG.1 h; cases a₁ <;> exact hr
public theorem ArgRel.mkey_ev {ρ : FEnv} {next : Nat} {G : Ctx (MVal Val) Val}
    (hG : MGood ρ next G) {t : Ty} {a₁ : Arg (MVal Val) t} {a₂ : Arg Val t}
    (h : ArgRel G t a₁ a₂) : a₁.mkey.fev ρ = a₂.val := by
  have hr := FCtxGood.argRel_ev (out := MVal.out) (key := MVal.key) hG.1 h; cases a₁ <;> exact hr
public theorem ArgRel.mlow_good {ρ : FEnv} {next : Nat} {G : Ctx (MVal Val) Val}
    (hG : MGood ρ next G) {t : Ty} {a₁ : Arg (MVal Val) t} {a₂ : Arg Val t}
    (h : ArgRel G t a₁ a₂) : LowGood ρ next a₁.mlow a₂.val := by
  cases h with | var hm => exact hG.2 _ hm | imm _ => trivial
public theorem TRel.mout_vals {ρ : FEnv} {next : Nat} {G : Ctx (MVal Val) Val}
    (hG : MGood ρ next G) {ts : List Ty} {as₁ : Tup (Arg (MVal Val)) ts} {as₂ : Tup (Arg Val) ts}
    (h : TRel (ArgRel G) as₁ as₂) : vals (tupMOut as₁) = vals as₂ :=
  FCtxGood.trel_vals (out := MVal.out) (key := MVal.key) (fun _ => Arg.mout)
    (fun a => by cases a <;> rfl) hG.1 h
public theorem TRel.mkey_lt {ρ : FEnv} {next : Nat} {G : Ctx (MVal Val) Val} (hG : MGood ρ next G)
    {ts : List Ty} {as₁ : Tup (Arg (MVal Val)) ts} {as₂ : Tup (Arg Val) ts}
    (h : TRel (ArgRel G) as₁ as₂) : TupFLt next (tupMKey as₁) := by
  induction h with | nil => trivial | cons ha _ ih => exact ⟨ha.mkey_lt hG, ih⟩
public theorem TRel.mkey_vals {ρ : FEnv} {next : Nat} {G : Ctx (MVal Val) Val}
    (hG : MGood ρ next G) {ts : List Ty} {as₁ : Tup (Arg (MVal Val)) ts} {as₂ : Tup (Arg Val) ts}
    (h : TRel (ArgRel G) as₁ as₂) : tupFev ρ (tupMKey as₁) = vals as₂ := by
  induction h with | nil => rfl | cons ha _ ih => exact Prod.ext (ha.mkey_ev hG) ih
private theorem bv_setWidth_signExtend_le {m n : Nat} (h : m ≤ n) (x : BitVec m) :
    (x.signExtend n).setWidth m = x := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [BitVec.getLsbD_setWidth, BitVec.getLsbD_signExtend, decide_eq_true hi, Bool.true_and,
    decide_eq_true (Nat.lt_of_lt_of_le hi h), Bool.true_and, ite_eq_left hi]
private theorem bv_setWidth_setWidth_le {m n : Nat} (h : m ≤ n) (x : BitVec m) :
    (x.setWidth n).setWidth m = x := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [BitVec.getLsbD_setWidth, BitVec.getLsbD_setWidth, decide_eq_true hi,
    decide_eq_true (Nat.lt_of_lt_of_le hi h), Bool.true_and, Bool.true_and]
private theorem extLowView_good {ρ : FEnv} {next : Nat} {G : Ctx (MVal Val) Val}
    (hG : MGood ρ next G) {m n : Nat} {x₁ : Arg (MVal Val) (.bits m)} {x₂ : Arg Val (.bits m)}
    (hx : ArgRel G (.bits m) x₁ x₂) (hmn : m ≤ n) {res : BitVec n}
    (hsw : res.setWidth m = x₂.val) : LowGood ρ next (extLowView m n x₁) res := by
  dsimp only [extLowView]
  by_cases hn : (m ≤ n && 0 < n && n == 8 * (Ty.bits n).bytes) = true
  · rw [ite_eq_left hn]; have hnp := (Bool.and_eq_true _ _).mp hn
    have hnp1 := (Bool.and_eq_true _ _).mp hnp.1
    cases hlow : x₁.mlow with
    | none =>
      dsimp only
      by_cases hm : (0 < m && m == 8 * (Ty.bits m).bytes) = true
      · rw [ite_eq_left hm]; have hmp := (Bool.and_eq_true _ _).mp hm
        exact ⟨of_decide_eq_true hmp.1, beq_iff_eq.1 hmp.2, of_decide_eq_true hnp1.2,
          beq_iff_eq.1 hnp.2, hmn, hx.mkey_lt hG, (hx.mkey_ev hG).trans (hx.mout_val hG).symm,
          by rw [hsw, hx.mout_val hG]⟩
      · rw [ite_eq_right hm]; trivial
    | some lv => cases lv with | bits _ _ _ _ =>
      have hlx := ArgRel.mlow_good hG hx; rw [hlow] at hlx
      rcases hlx with ⟨hlw0, hlw8, _, _, hlm, hlt, hev, hbv⟩
      exact ⟨hlw0, hlw8, of_decide_eq_true hnp1.2, beq_iff_eq.1 hnp.2, Nat.le_trans hlm hmn,
        hlt, hev, by rw [← BitVec.setWidth_setWidth_of_le res hlm, hsw, hbv]⟩
  · rw [ite_eq_right hn]; trivial
private theorem extLowView_eq_none_of_not_le {m n : Nat} (hmn : ¬ m ≤ n)
    (x₁ : Arg (MVal Val) (.bits m)) : extLowView m n x₁ = none := by
  dsimp only [extLowView]
  rw [ite_eq_right (fun h => hmn (of_decide_eq_true ((Bool.and_eq_true _ _).mp
    ((Bool.and_eq_true _ _).mp h).1).1))]
private def LetMValGoal (ρ : FEnv) (next : Nat) (G : Ctx (MVal Val) Val)
    {sig ts : List Ty} (code : OpCode sig ts) : Prop :=
  ∀ {args₁ : Tup (Arg (MVal Val)) sig} {args₂ : Tup (Arg Val) sig},
    TRel (ArgRel G) args₁ args₂ → ∀ {P : Tup Val ts → Prop}, code.wp (vals args₂) P →
      code.wp (vals args₂) (fun xs =>
        P xs ∧ MGood (fupdTup ρ next xs) (next + ts.length)
          (Tup.zip (letMVals ts xs next code args₁) xs ++ G))
private theorem letMVals_single_none {ρ : FEnv} {next : Nat} {G : Ctx (MVal Val) Val}
    (hG : MGood ρ next G) {sig : List Ty} {t : Ty} (code : OpCode sig [t])
    (hnone : ∀ args₁ : Tup (Arg (MVal Val)) sig, lowOfOp code args₁ = none) :
    LetMValGoal ρ next G code :=
  fun {args₁ _} _ {_} hw => OpCode.wp_mono _ _ (fun xs h => by
    rcases xs with ⟨v, ⟨⟩⟩; refine ⟨h, ?_⟩
    dsimp only [letMVals, Tup.zip, List.cons_append, List.nil_append, fupdTup, List.length_cons,
      List.length_nil, Nat.add_zero]
    rw [hnone args₁]; exact hG.cons_fupd rfl (Nat.lt_succ_self _) (fupd_eq _ _ _) trivial) hw
private theorem letMVals_good_core {ρ : FEnv} {next : Nat} {G : Ctx (MVal Val) Val}
    (hG : MGood ρ next G) {sig ts : List Ty} (code : OpCode sig ts) :
    ts.length = 1 → LetMValGoal ρ next G code := by
  cases code with
  | copy t =>
    intro _ args₁ args₂ hargs P hw
    rcases args₁ with ⟨x₁, ⟨⟩⟩; rcases args₂ with ⟨x₂, ⟨⟩⟩; cases hargs; next hx _ =>
    dsimp only [vals] at hw ⊢; rw [OpCode.wp_copy] at hw ⊢
    exact ⟨hw, hG.cons_fupd rfl (Nat.lt_succ_self _) (fupd_eq _ _ _)
      ((ArgRel.mlow_good hG hx).upd_one _)⟩
  | zext m n =>
    intro _ args₁ args₂ hargs P hw
    rcases args₁ with ⟨x₁, ⟨⟩⟩; rcases args₂ with ⟨x₂, ⟨⟩⟩; cases hargs; next hx _ =>
    dsimp only [vals] at hw ⊢; rw [OpCode.wp_zext] at hw ⊢
    refine ⟨hw, hG.cons_fupd rfl (Nat.lt_succ_self _) (fupd_eq _ _ _) ?_⟩
    by_cases hmn : m ≤ n
    · exact (extLowView_good hG hx hmn (bv_setWidth_setWidth_le hmn x₂.val)).upd_one _
    · change LowGood _ _ (extLowView m n x₁) _; rw [extLowView_eq_none_of_not_le hmn]; trivial
  | sext m n =>
    intro _ args₁ args₂ hargs P hw
    rcases args₁ with ⟨x₁, ⟨⟩⟩; rcases args₂ with ⟨x₂, ⟨⟩⟩; cases hargs; next hx _ =>
    dsimp only [vals] at hw ⊢; rw [OpCode.wp_sext] at hw ⊢
    refine ⟨hw, hG.cons_fupd rfl (Nat.lt_succ_self _) (fupd_eq _ _ _) ?_⟩
    by_cases hmn : m ≤ n
    · exact (extLowView_good hG hx hmn (bv_setWidth_signExtend_le hmn x₂.val)).upd_one _
    · change LowGood _ _ (extLowView m n x₁) _; rw [extLowView_eq_none_of_not_le hmn]; trivial
  | addc _ | subb _ | umulw _ | smulw _ | unpair _ _ | prefetch _ => intro h; cases h
  | _ => exact fun _ => letMVals_single_none hG _ (fun _ => rfl)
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
    | nil => exact letMVals_good_core hG code rfl hargs hw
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
