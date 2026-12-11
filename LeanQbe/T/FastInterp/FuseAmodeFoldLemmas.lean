/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.FastInterp.FuseAmode
public import LeanQbe.T.FastInterp.CleanJmpLemmas
import LeanQbe.T.OpsLemmas

/-!
# Soundness Proofs for `FuseAmode` (`LeanQbe.T.FastInterp.FuseAmodeLemmas`)

Establishes `<= std3`, `0`-sorry, `0`-unsafe preservation theorems for `fuseAmode`:
* `fuseAmode_wf`, `fuseAmode_closed`, `fuseAmode_fn_spec`
* Stage 1 (`foldAmodeProg_sound`): lockstep 1-to-1 `AVM.run` preservation via `EnvValid`
* Stage 2 (`elimDeadProg1_sound`): liveness-validated dead pure-op elimination simulation
* Top-level `fuseAmode_sound`
-/

set_option autoImplicit false

namespace LeanQbe.T.FastInterp

open LeanQbe.T

/-! ## 1. Algebraic & Environment-Validity Helpers (Stage 1) -/

private theorem u64_shl_add_3 (x disp : UInt64) :
    (x + disp) <<< 3 = (x <<< 3) + (disp <<< 3) := by
  apply UInt64.toNat.inj
  rw [UInt64.toNat_shiftLeft, UInt64.toNat_add, UInt64.toNat_add,
    UInt64.toNat_shiftLeft, UInt64.toNat_shiftLeft]
  have hm3 : (3 : UInt64).toNat % 64 = 3 := by decide
  rw [hm3, Nat.shiftLeft_eq, Nat.shiftLeft_eq, Nat.shiftLeft_eq]
  change ((x.toNat + disp.toNat) % 2 ^ 64 * 8) % 2 ^ 64 =
    ((x.toNat * 8) % 2 ^ 64 + (disp.toNat * 8) % 2 ^ 64) % 2 ^ 64
  rw [Nat.mod_mul_mod, Nat.add_mod_mod, Nat.mod_add_mod, Nat.add_mul]

private theorem u64_shl_add_k (x disp : UInt64) (amt : UInt8) (h : amt = 2 ∨ amt = 3) :
    (x + disp) <<< amt.toUInt64 = (x <<< amt.toUInt64) + (disp <<< amt.toUInt64) := by
  rcases h with rfl | rfl
  · exact u64_shl_add_disp x disp
  · exact u64_shl_add_3 x disp

private theorem u64_and_amodeFullMask (x : UInt64) : x &&& amodeFullMask64 = x :=
  u64_and_fullMask x

private theorem int_ediv_emod_of_emod_mul (a d M : Int) (hd : 0 < d) (hM : 0 < M) :
    (a / d) % M = (a % (d * M)) / d := by
  have hdM : 0 < d * M := Int.mul_pos hd hM
  have hdM_ne : d * M ≠ 0 := Int.ne_of_gt hdM
  have hd_ne : d ≠ 0 := Int.ne_of_gt hd
  have h1 : a = (d * M) * (a / (d * M)) + a % (d * M) := (Int.mul_ediv_add_emod a (d * M)).symm
  have h2 : a / d = M * (a / (d * M)) + (a % (d * M)) / d := by
    have hmul : (d * M) * (a / (d * M)) = d * (M * (a / (d * M))) := by rw [Int.mul_assoc]
    conv => lhs; rw [h1, hmul, Int.add_comm]
    rw [Int.add_mul_ediv_left _ _ hd_ne, Int.add_comm]
  rw [h2, Int.mul_add_emod_self_left]
  have hr := Int.emod_nonneg a hdM_ne
  have hr2 : a % (d * M) < M * d := by rw [Int.mul_comm M d]; exact Int.emod_lt_of_pos a hdM
  exact Int.emod_eq_of_lt (Int.ediv_nonneg hr (Int.le_of_lt hd))
    (Int.ediv_lt_of_lt_mul hd hr2)

private theorem int_toBytes_eq_of_emod :
    ∀ (n : Nat) (a b : Int), a % (2 : Int) ^ (8 * n) = b % (2 : Int) ^ (8 * n) →
      Int.toBytes n a = Int.toBytes n b
  | 0, _, _, _ => rfl
  | n + 1, a, b, h => by
    have hpow : (2 : Int) ^ (8 * (n + 1)) = 256 * (2 : Int) ^ (8 * n) := by
      rw [show 8 * (n + 1) = 8 + 8 * n by omega, Int.pow_add]; rfl
    have hM : 0 < (2 : Int) ^ (8 * n) := Int.pow_pos (by decide)
    have h256 : a % 256 = b % 256 := by
      have ha : a % 256 = (a % (256 * (2 : Int) ^ (8 * n))) % 256 := by
        rw [Int.emod_emod_of_dvd _ ⟨(2 : Int) ^ (8 * n), rfl⟩]
      have hb : b % 256 = (b % (2 : Int) ^ (8 * (n + 1))) % 256 := by
        rw [hpow, Int.emod_emod_of_dvd _ ⟨(2 : Int) ^ (8 * n), rfl⟩]
      rw [ha, ← hpow, h, ← hb]
    have hdiv : (a / 256) % (2 : Int) ^ (8 * n) = (b / 256) % (2 : Int) ^ (8 * n) := by
      rw [int_ediv_emod_of_emod_mul a 256 _ (by decide) hM,
        int_ediv_emod_of_emod_mul b 256 _ (by decide) hM, ← hpow, h]
    simp only [Int.toBytes, Int.take]
    rw [show (2 : Int) ^ 8 = 256 by decide, h256,
      int_toBytes_eq_of_emod n (a / 256) (b / 256) hdiv]

private theorem u64_and_emod_low {k : Nat} (x m : UInt64)
    (hm : m.toNat % 2 ^ k = 2 ^ k - 1) :
    (x &&& m).toNat % 2 ^ k = x.toNat % 2 ^ k := by
  rw [UInt64.toNat_and, Nat.and_mod_two_pow, hm, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_mod]

public theorem memStore_and_mask (mem : Mem 64) (addr x m : UInt64) (bytes : Nat)
    (hm : m.toNat % 2 ^ (8 * bytes) = 2 ^ (8 * bytes) - 1) :
    AVM.memStore mem bytes addr (x &&& m) = AVM.memStore mem bytes addr x := by
  unfold AVM.memStore
  cases mem.loadInt addr.toBitVec bytes with
  | none => rfl
  | some _ =>
    dsimp only
    congr 1
    rw [LeanQbe.T.mem_storeInt_def, LeanQbe.T.mem_storeInt_def]
    congr 1
    apply int_toBytes_eq_of_emod
    have hnat := u64_and_emod_low x m hm
    exact_mod_cast hnat

/-- Evaluate symbolic address expression `e` against abstract frame `f`. -/
private def evalAddrExpr (f : List UInt64) : AddrExpr → UInt64
  | .scaled i sh d => (AVM.frameGet f i <<< sh.toUInt64) + d
  | .disp b off => AVM.frameGet f b + off
  | .baseIdx b i sh off => AVM.frameGet f b + (AVM.frameGet f i <<< sh.toUInt64) + off

/-- Validity invariant: every symbolic binding `env[r] = some e` accurately predicts `f[r]`. -/
private def EnvValid (ns : Nat) (env : Array (Option AddrExpr)) (f : List UInt64) : Prop :=
  env.size = ns ∧ f.length = ns ∧
  ∀ (s : Slot) (e : AddrExpr), s.toNat < ns → env.getD s.toNat none = some e →
    e.valid ns = true ∧ AVM.frameGet f s = evalAddrExpr f e

private theorem envValid_empty {ns : Nat} {f : List UInt64} (hf : f.length = ns) :
    EnvValid ns (Array.replicate ns none) f := by
  refine ⟨by simp, hf, fun s e hs hget => ?_⟩
  rw [array_getD_lt _ none (by simp; exact hs)] at hget
  simp at hget

private theorem foldInstrWithEnv_dstep {P P' : Prog} {ns : Nat}
    {env : Array (Option AddrExpr)} {s : AVM.State} {ins ins' : Instr}
    (hev : EnvValid ns env s.frame)
    (hns_lt : ∀ p : Slot, env.getD p.toNat none ≠ none → p.toNat < ns)
    (hfold : foldInstrWithEnv env ins = some ins') :
    AVM.dstep P' ins'.sem s = AVM.dstep P ins.sem s := by
  have handleDisp : ∀ (p : Slot) (b : Slot) (off : UInt64),
      env.getD p.toNat none = some (.disp b off) →
      AVM.frameGet s.frame p = AVM.frameGet s.frame b + off := fun p b off hg =>
    (hev.2.2 p (.disp b off) (hns_lt p (by rw [hg]; intro h; cases h)) hg).2
  have handleBaseIdx : ∀ (p : Slot) (b i : Slot) (sh : UInt8) (off : UInt64),
      env.getD p.toNat none = some (.baseIdx b i sh off) →
      AVM.frameGet s.frame p =
        AVM.frameGet s.frame b + (AVM.frameGet s.frame i <<< sh.toUInt64) + off :=
    fun p b i sh off hg =>
      (hev.2.2 p (.baseIdx b i sh off) (hns_lt p (by rw [hg]; intro h; cases h)) hg).2
  cases ins <;> dsimp only [foldInstrWithEnv] at hfold <;> try cases hfold
  case ld8 d p m | ld4 d p m | ld1 d p m | st8 d p | st4 d p | st1 d p =>
    split at hfold
    · cases hg : env.getD p.toNat none with
      | none => rw [hg] at hfold; cases hfold
      | some e =>
        rw [hg] at hfold
        cases e with
        | scaled _ _ _ => cases hfold
        | disp b off =>
          dsimp only at hfold; split at hfold
          · cases hfold; dsimp only [Instr.sem, AVM.dstep]; rw [handleDisp p b off hg]
          · cases hfold
        | baseIdx b i sh off =>
          first
          | unfold foldInstrWithEnv.match_1 at hfold
          | unfold foldInstrWithEnv.match_4 at hfold
          | unfold foldInstrWithEnv.match_6 at hfold
          unfold amodeNewDef?._sparseCasesOn_3 foldInstrWithEnv._sparseCasesOn_1 at hfold
          dsimp only at hfold
          split at hfold
          · next hsh =>
            subst hsh
            split at hfold
            · cases hfold; dsimp only [Instr.sem, AVM.dstep]
              rw [handleBaseIdx p b i _ off hg]
              rfl
            · cases hfold
          · cases hfold
    · cases hfold
  case ld8d d p off0 m | ld4d d p off0 m | ld1d d p off0 m
     | st8d d p off0 | st4d d p off0 | st1d d p off0 =>
    split at hfold
    · cases hg : env.getD p.toNat none with
      | none => rw [hg] at hfold; cases hfold
      | some e =>
        rw [hg] at hfold
        cases e with
        | scaled _ _ _ => cases hfold
        | disp b off =>
          dsimp only at hfold; split at hfold
          · cases hfold; dsimp only [Instr.sem, AVM.dstep]
            rw [handleDisp p b off hg, UInt64.add_assoc]
          · cases hfold
        | baseIdx b i sh off =>
          first
          | unfold foldInstrWithEnv.match_1 at hfold
          | unfold foldInstrWithEnv.match_4 at hfold
          | unfold foldInstrWithEnv.match_6 at hfold
          unfold amodeNewDef?._sparseCasesOn_3 foldInstrWithEnv._sparseCasesOn_1 at hfold
          dsimp only at hfold
          split at hfold
          · next hsh =>
            subst hsh
            split at hfold
            · cases hfold; dsimp only [Instr.sem, AVM.dstep]
              rw [handleBaseIdx p b i _ off hg]
              rw [UInt64.add_assoc _ off off0]
              rfl
            · cases hfold
          · cases hfold
    · cases hfold

private theorem envValid_getD_lt {ns : Nat} {env : Array (Option AddrExpr)} {f : List UInt64}
    (hev : EnvValid ns env f) (p : Slot) (hne : env.getD p.toNat none ≠ none) :
    p.toNat < ns := by
  rcases Nat.lt_or_ge p.toNat ns with hlt | hge
  · exact hlt
  · exfalso
    have hnone : env.getD p.toNat none = none := by
      simp [Array.getD, show ¬(p.toNat < env.size) by rw [hev.1]; omega]
    exact hne hnone

private theorem evalAddrExpr_congr {f1 f2 : List UInt64} {e : AddrExpr}
    (h : ∀ s : Slot, e.usesSlot s.toNat = true → AVM.frameGet f1 s = AVM.frameGet f2 s) :
    evalAddrExpr f1 e = evalAddrExpr f2 e := by
  cases e with
  | scaled i sh d =>
    dsimp only [evalAddrExpr]
    rw [h i (by simp [AddrExpr.usesSlot])]
  | disp b off =>
    dsimp only [evalAddrExpr]
    rw [h b (by simp [AddrExpr.usesSlot])]
  | baseIdx b i sh off =>
    dsimp only [evalAddrExpr]
    rw [h b (by simp [AddrExpr.usesSlot]), h i (by simp [AddrExpr.usesSlot])]

private theorem frameSet_get_ne (f : List UInt64) (d s : Slot) (x : UInt64)
    (hne : s.toNat ≠ d.toNat) :
    AVM.frameGet (AVM.frameSet f d x) s = AVM.frameGet f s := by
  simp only [AVM.frameGet, AVM.frameSet, List.getD_eq_getElem?_getD, List.getElem?_set]
  rw [ite_eq_right_iff.mpr (fun heq => absurd heq.symm hne)]

private theorem frameSet_get_eq (f : List UInt64) (d : Slot) (x : UInt64)
    (hd : d.toNat < f.length) :
    AVM.frameGet (AVM.frameSet f d x) d = x := by
  simp only [AVM.frameGet, AVM.frameSet, List.getD_eq_getElem?_getD, List.getElem?_set,
    ↓reduceIte, hd, Option.getD_some]

private theorem frame_pres_set1 {s : AVM.State} {d : Slot} {v : UInt64} :
    let s₁ : AVM.State := { s with pc := s.pc + 1, frame := AVM.frameSet s.frame d v }
    s₁.frame.length = s.frame.length ∧ s₁.pc = s.pc + 1 ∧
    s₁.stk = s.stk ∧ s₁.retCount = s.retCount ∧
    ∀ u : Slot, (u.toNat == d.toNat) = false →
      AVM.frameGet s₁.frame u = AVM.frameGet s.frame u :=
  ⟨frameSet_length s.frame d v, rfl, rfl, rfl, fun u hu =>
    frameSet_get_ne s.frame d u v (beq_eq_false_iff_ne.mp hu)⟩

private theorem frame_pres_set2 {s : AVM.State} {d0 d1 : Slot} {r0 r1 : UInt64} :
    let f2 := AVM.frameSet (AVM.frameSet s.frame d0 r0) d1 r1
    let s₁ : AVM.State := { s with pc := s.pc + 1, frame := f2 }
    s₁.frame.length = s.frame.length ∧ s₁.pc = s.pc + 1 ∧
    s₁.stk = s.stk ∧ s₁.retCount = s.retCount ∧
    ∀ u : Slot, (u.toNat == d0.toNat || u.toNat == d1.toNat) = false →
      AVM.frameGet s₁.frame u = AVM.frameGet s.frame u := by
  refine ⟨by rw [frameSet_length, frameSet_length], rfl, rfl, rfl, fun u hu => ?_⟩
  simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hu
  rw [frameSet_get_ne _ _ _ _ hu.2, frameSet_get_ne _ _ _ _ hu.1]

private theorem descr_nonBarrier_frame_pres {P : Prog} {s s₁ : AVM.State} {ins : Instr}
    (hnb : isAmodeBarrier ins = false)
    (hd : AVM.dstep P ins.sem s = .next s₁) :
    s₁.frame.length = s.frame.length ∧ s₁.pc = s.pc + 1 ∧
    s₁.stk = s.stk ∧ s₁.retCount = s.retCount ∧
    ∀ u : Slot, isDefSlot P.fns ins u.toNat = false →
      AVM.frameGet s₁.frame u = AVM.frameGet s.frame u := by
  simp only [ins_def_descr]
  have hnotCtrl : match ins.sem with
      | .br .. | .brc .. | .brcI .. | .brv .. | .incbr ..
      | .call .. | .callTable .. | .ret _ | .trap => False
      | _ => True := by
    cases ins <;> first | exact Bool.noConfusion hnb | trivial
  generalize hsem : ins.sem = d at hd hnotCtrl ⊢
  cases d <;> try (exact False.elim hnotCtrl)
  case const _ _ | stackAddr _ _ | un _ _ _ | bin _ _ _ _ | binI _ _ _ _ | tern _ _ _ _ _ =>
    dsimp only [AVM.dstep] at hd; cases hd
    dsimp only [descrDef]; exact frame_pres_set1
  case bin2 _ _ _ _ _ | tern2 _ _ _ _ _ _ =>
    dsimp only [AVM.dstep] at hd; cases hd
    dsimp only [descrDef]; exact frame_pres_set2
  case binTrap op dst a b =>
    dsimp only [AVM.dstep] at hd
    cases hv : op (AVM.frameGet s.frame a) (AVM.frameGet s.frame b) with
    | none => rw [hv] at hd; cases hd
    | some v => rw [hv] at hd; cases hd; dsimp only [descrDef]; exact frame_pres_set1
  case ld k isB dst a m =>
    dsimp only [AVM.dstep] at hd
    cases hv : AVM.memLoad s.mem k isB (AVM.frameGet s.frame a) m with
    | none => rw [hv] at hd; cases hd
    | some v => rw [hv] at hd; cases hd; dsimp only [descrDef]; exact frame_pres_set1
  case ldx k sh dst b i disp m =>
    dsimp only [AVM.dstep] at hd
    cases hv : AVM.memLoad s.mem k false
        (AVM.frameGet s.frame b + (AVM.frameGet s.frame i <<< sh) + disp) m with
    | none => rw [hv] at hd; cases hd
    | some v => rw [hv] at hd; cases hd; dsimp only [descrDef]; exact frame_pres_set1
  case ldd k dst b disp m =>
    dsimp only [AVM.dstep] at hd
    cases hv : AVM.memLoad s.mem k false (AVM.frameGet s.frame b + disp) m with
    | none => rw [hv] at hd; cases hd
    | some v => rw [hv] at hd; cases hd; dsimp only [descrDef]; exact frame_pres_set1
  case st k v a =>
    dsimp only [AVM.dstep] at hd
    cases hm : AVM.memStore s.mem k (AVM.frameGet s.frame a) (AVM.frameGet s.frame v) with
    | none => rw [hm] at hd; cases hd
    | some m' => rw [hm] at hd; cases hd; exact ⟨rfl, rfl, rfl, rfl, fun _ _ => rfl⟩
  case stx k sh v b i disp =>
    dsimp only [AVM.dstep] at hd
    cases hm : AVM.memStore s.mem k
        (AVM.frameGet s.frame b + (AVM.frameGet s.frame i <<< sh) + disp)
        (AVM.frameGet s.frame v) with
    | none => rw [hm] at hd; cases hd
    | some m' => rw [hm] at hd; cases hd; exact ⟨rfl, rfl, rfl, rfl, fun _ _ => rfl⟩
  case std k v b disp =>
    dsimp only [AVM.dstep] at hd
    cases hm : AVM.memStore s.mem k (AVM.frameGet s.frame b + disp) (AVM.frameGet s.frame v) with
    | none => rw [hm] at hd; cases hd
    | some m' => rw [hm] at hd; cases hd; exact ⟨rfl, rfl, rfl, rfl, fun _ _ => rfl⟩

private theorem killAmodeDefs_valid {P : Prog} {ns : Nat}
    {env : Array (Option AddrExpr)} {s s₁ : AVM.State} {ins : Instr}
    (hev : EnvValid ns env s.frame) (hnb : isAmodeBarrier ins = false)
    (hd : AVM.dstep P ins.sem s = .next s₁) :
    EnvValid ns (killAmodeDefs P.fns env ins) s₁.frame := by
  have ⟨hlen, _, _, _, hpres⟩ := descr_nonBarrier_frame_pres hnb hd
  refine ⟨by unfold killAmodeDefs; rw [Array.size_mapIdx]; exact hev.1,
    hlen.trans hev.2.1, fun sl e hsl hget => ?_⟩
  have hlt_env : sl.toNat < env.size := hev.1 ▸ hsl
  rw [array_getD_lt _ none
    (by unfold killAmodeDefs; simp only [Array.size_mapIdx]; exact hlt_env)] at hget
  unfold killAmodeDefs at hget; rw [Array.getElem_mapIdx] at hget
  split at hget
  · cases hget
  · rename_i hnd
    have hnd' : isDefSlot P.fns ins sl.toNat = false := Bool.eq_false_iff.mpr hnd
    cases hcur : env[sl.toNat]'hlt_env with
    | none => rw [hcur] at hget; cases hget
    | some e0 =>
      have hcurD : env.getD sl.toNat none = some e0 := by
        rw [array_getD_lt _ none hlt_env]; exact hcur
      have ⟨hval0, heq0⟩ := hev.2.2 sl e0 hsl hcurD
      rw [hcur] at hget
      cases e0 with
      | scaled i sh d =>
        dsimp only at hget
        split at hget
        · cases hget
        · rename_i hni
          cases hget
          refine ⟨hval0, ?_⟩
          rw [hpres sl hnd', heq0]
          exact evalAddrExpr_congr fun u hu => by
            have huEq : u.toNat = i.toNat := by simpa [AddrExpr.usesSlot] using hu
            exact (hpres u (huEq ▸ Bool.eq_false_iff.mpr hni)).symm
      | disp b off =>
        dsimp only at hget
        split at hget
        · cases hget
        · rename_i hnb0
          cases hget
          refine ⟨hval0, ?_⟩
          rw [hpres sl hnd', heq0]
          exact evalAddrExpr_congr fun u hu => by
            have huEq : u.toNat = b.toNat := by simpa [AddrExpr.usesSlot] using hu
            exact (hpres u (huEq ▸ Bool.eq_false_iff.mpr hnb0)).symm
      | baseIdx b i sh off =>
        dsimp only at hget
        split at hget
        · cases hget
        · rename_i hnbi
          cases hget
          have hnbi' :
              isDefSlot P.fns ins b.toNat = false ∧ isDefSlot P.fns ins i.toNat = false := by
            simpa [Bool.or_eq_true] using hnbi
          refine ⟨hval0, ?_⟩
          rw [hpres sl hnd', heq0]
          exact evalAddrExpr_congr fun u hu => by
            simp only [AddrExpr.usesSlot, Bool.or_eq_true, beq_iff_eq] at hu
            rcases hu with huEq | huEq
            · exact (hpres u (huEq ▸ hnbi'.1)).symm
            · exact (hpres u (huEq ▸ hnbi'.2)).symm

private theorem u64_add_ac1 (a b c : UInt64) : a + (b + c) = b + a + c := by
  rw [← UInt64.add_assoc, UInt64.add_comm a b]

private theorem u64_add_ac2 (a b c : UInt64) : (a + b) + c = a + c + b := by
  rw [UInt64.add_assoc, UInt64.add_comm b c, ← UInt64.add_assoc]

private theorem u64_add_ac3 (a b c d : UInt64) : (a + b) + (c + d) = a + c + (b + d) := by
  rw [UInt64.add_assoc a b (c + d), ← UInt64.add_assoc b c d, UInt64.add_comm b c,
    UInt64.add_assoc c b d, ← UInt64.add_assoc a c (b + d)]

private theorem u64_shl_u8_zero (x : UInt64) : x <<< (0 : UInt8).toUInt64 = x :=
  u64_shl_zero' x

private theorem amodeNewDef?_eval {P : Prog} {ns : Nat}
    {env : Array (Option AddrExpr)} {s s₁ : AVM.State} {ins : Instr} {d : Slot} {e : AddrExpr}
    (hev : EnvValid ns env s.frame) (hd_lt : d.toNat < ns) (hnoSelf : e.usesSlot d.toNat = false)
    (hnd : amodeNewDef? env ins = some (d, e))
    (hstep : AVM.dstep P ins.sem s = .next s₁) :
    AVM.frameGet s₁.frame d = evalAddrExpr s₁.frame e := by
  have hd_flen : d.toNat < s.frame.length := hev.2.1 ▸ hd_lt
  cases ins <;> dsimp only [amodeNewDef?] at hnd <;> try cases hnd
  case mov d0 a | zext d0 a =>
    cases hga : env.getD a.toNat none with
    | none => rw [hga] at hnd; cases hnd
    | some ea =>
      rw [hga] at hnd; cases hnd
      dsimp only [Instr.sem, AVM.dstep, id] at hstep; cases hstep
      have ha_lt : a.toNat < ns := envValid_getD_lt hev a (by rw [hga]; intro h; cases h)
      have ⟨_, hva⟩ := hev.2.2 a e ha_lt hga
      rw [frameSet_get_eq _ _ _ hd_flen, hva]
      exact evalAddrExpr_congr fun u hu => by
        have hne : u.toNat ≠ d.toNat := fun heq => by
          rw [← heq, hu] at hnoSelf; cases hnoSelf
        exact (frameSet_get_ne _ _ _ _ hne).symm
  case shlI d0 a amt m =>
    split at hnd
    · rename_i hc
      simp only [Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true] at hc
      obtain ⟨hmEq, hamt⟩ := hc
      dsimp only [Instr.sem, AVM.dstep] at hstep; cases hstep
      cases hga : env.getD a.toNat none with
      | some ea =>
        rw [hga] at hnd
        cases ea with
        | disp b off =>
          cases hnd
          have ha_lt : a.toNat < ns := envValid_getD_lt hev a (by rw [hga]; intro h; cases h)
          have ⟨_, hva⟩ := hev.2.2 a (.disp b off) ha_lt hga
          rw [frameSet_get_eq _ _ _ hd_flen, hmEq, u64_and_amodeFullMask, hva]
          dsimp only [evalAddrExpr]
          have hne : b.toNat ≠ d.toNat :=
            Ne.symm (by simpa [AddrExpr.usesSlot, beq_eq_false_iff_ne] using hnoSelf)
          rw [frameSet_get_ne _ _ _ _ hne]
          exact u64_shl_add_k _ _ amt hamt
        | _ =>
          cases hnd
          rw [frameSet_get_eq _ _ _ hd_flen, hmEq, u64_and_amodeFullMask]
          dsimp only [evalAddrExpr]
          have hne : a.toNat ≠ d.toNat :=
            Ne.symm (by simpa [AddrExpr.usesSlot, beq_eq_false_iff_ne] using hnoSelf)
          rw [frameSet_get_ne _ _ _ _ hne, u64_add_zero']
      | none =>
        rw [hga] at hnd; cases hnd
        rw [frameSet_get_eq _ _ _ hd_flen, hmEq, u64_and_amodeFullMask]
        dsimp only [evalAddrExpr]
        have hne : a.toNat ≠ d.toNat :=
          Ne.symm (by simpa [AddrExpr.usesSlot, beq_eq_false_iff_ne] using hnoSelf)
        rw [frameSet_get_ne _ _ _ _ hne, u64_add_zero']
    · cases hnd
  case addI d0 a imm m =>
    split at hnd
    · rename_i hm
      have hmEq : m = amodeFullMask64 := beq_iff_eq.mp hm
      dsimp only [Instr.sem, AVM.dstep] at hstep; cases hstep
      cases hga : env.getD a.toNat none with
      | none =>
        rw [hga] at hnd; cases hnd
        rw [frameSet_get_eq _ _ _ hd_flen, hmEq, u64_and_amodeFullMask]
        dsimp only [evalAddrExpr]
        have hne : a.toNat ≠ d.toNat :=
          Ne.symm (by simpa [AddrExpr.usesSlot, beq_eq_false_iff_ne] using hnoSelf)
        rw [frameSet_get_ne _ _ _ _ hne]
      | some ea =>
        rw [hga] at hnd
        have ha_lt : a.toNat < ns := envValid_getD_lt hev a (by rw [hga]; intro h; cases h)
        have ⟨_, hva⟩ := hev.2.2 a ea ha_lt hga
        cases ea with
        | disp b off =>
          cases hnd
          rw [frameSet_get_eq _ _ _ hd_flen, hmEq, u64_and_amodeFullMask, hva]
          dsimp only [evalAddrExpr]
          have hne : b.toNat ≠ d.toNat :=
            Ne.symm (by simpa [AddrExpr.usesSlot, beq_eq_false_iff_ne] using hnoSelf)
          rw [frameSet_get_ne _ _ _ _ hne, UInt64.add_assoc]
        | scaled i sh off =>
          cases hnd
          rw [frameSet_get_eq _ _ _ hd_flen, hmEq, u64_and_amodeFullMask, hva]
          dsimp only [evalAddrExpr]
          have hne : i.toNat ≠ d.toNat :=
            Ne.symm (by simpa [AddrExpr.usesSlot, beq_eq_false_iff_ne] using hnoSelf)
          rw [frameSet_get_ne _ _ _ _ hne, UInt64.add_assoc]
        | baseIdx b i sh off =>
          cases hnd
          rw [frameSet_get_eq _ _ _ hd_flen, hmEq, u64_and_amodeFullMask, hva]
          dsimp only [evalAddrExpr]
          simp only [AddrExpr.usesSlot, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hnoSelf
          rw [frameSet_get_ne _ _ _ _ hnoSelf.1.symm, frameSet_get_ne _ _ _ _ hnoSelf.2.symm,
            UInt64.add_assoc]
    · cases hnd
  case addM d0 a b m =>
    split at hnd
    · rename_i hm
      have hmEq : m = amodeFullMask64 := beq_iff_eq.mp hm
      dsimp only [Instr.sem, AVM.dstep] at hstep; cases hstep
      have finishBase :
          ∀ {base idx : Slot} {sh : UInt8} {off : UInt64},
            d0 = d →
            e = .baseIdx base idx sh off →
            AVM.frameGet s.frame a + AVM.frameGet s.frame b =
              AVM.frameGet s.frame base + (AVM.frameGet s.frame idx <<< sh.toUInt64) + off →
            AVM.frameGet (AVM.frameSet s.frame d0
              ((AVM.frameGet s.frame a + AVM.frameGet s.frame b) &&& m)) d =
            evalAddrExpr (AVM.frameSet s.frame d0
              ((AVM.frameGet s.frame a + AVM.frameGet s.frame b) &&& m)) e := by
        intro base idx sh off hd_eq he hval
        subst hd_eq; subst he
        rw [frameSet_get_eq _ _ _ hd_flen, hmEq, u64_and_amodeFullMask, hval]
        dsimp only [evalAddrExpr]
        simp only [AddrExpr.usesSlot, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hnoSelf
        rw [frameSet_get_ne _ _ _ _ hnoSelf.1.symm, frameSet_get_ne _ _ _ _ hnoSelf.2.symm]
      cases hga : env.getD a.toNat none with
      | none =>
        rw [hga] at hnd
        cases hgb : env.getD b.toNat none with
        | none =>
          rw [hgb] at hnd; cases hnd
          exact finishBase rfl rfl (by rw [u64_shl_u8_zero, u64_add_zero'])
        | some eb =>
          rw [hgb] at hnd
          have hb_lt : b.toNat < ns := envValid_getD_lt hev b (by rw [hgb]; intro h; cases h)
          have ⟨_, hvb⟩ := hev.2.2 b eb hb_lt hgb
          cases eb with
          | scaled i sh off =>
            cases hnd
            exact finishBase rfl rfl (by rw [hvb]; dsimp only [evalAddrExpr]; rw [UInt64.add_assoc])
          | disp base off =>
            cases hnd
            exact finishBase rfl rfl (by
              rw [hvb]; dsimp only [evalAddrExpr]; rw [u64_shl_u8_zero]; exact u64_add_ac1 _ _ _)
          | baseIdx _ _ _ _ =>
            cases hnd
            exact finishBase rfl rfl (by rw [u64_shl_u8_zero, u64_add_zero'])
      | some ea =>
        rw [hga] at hnd
        have ha_lt : a.toNat < ns := envValid_getD_lt hev a (by rw [hga]; intro h; cases h)
        have ⟨_, hva⟩ := hev.2.2 a ea ha_lt hga
        cases hgb : env.getD b.toNat none with
        | none =>
          rw [hgb] at hnd
          cases ea with
          | scaled i sh off =>
            cases hnd
            exact finishBase rfl rfl (by
              rw [hva]; dsimp only [evalAddrExpr]
              rw [UInt64.add_comm _ (AVM.frameGet s.frame b), UInt64.add_assoc])
          | disp base off =>
            cases hnd
            exact finishBase rfl rfl (by
              rw [hva]; dsimp only [evalAddrExpr]; rw [u64_shl_u8_zero]; exact u64_add_ac2 _ _ _)
          | baseIdx _ _ _ _ =>
            cases hnd
            exact finishBase rfl rfl (by rw [u64_shl_u8_zero, u64_add_zero'])
        | some eb =>
          rw [hgb] at hnd
          have hb_lt : b.toNat < ns := envValid_getD_lt hev b (by rw [hgb]; intro h; cases h)
          have ⟨_, hvb⟩ := hev.2.2 b eb hb_lt hgb
          cases ea with
          | disp base1 off1 =>
            cases eb with
            | scaled i sh off2 =>
              cases hnd
              exact finishBase rfl rfl (by
                rw [hva, hvb]; dsimp only [evalAddrExpr]; exact u64_add_ac3 _ _ _ _)
            | disp base2 off2 =>
              cases hnd
              exact finishBase rfl rfl (by
                rw [hva, hvb]; dsimp only [evalAddrExpr]; rw [u64_shl_u8_zero]
                exact u64_add_ac3 _ _ _ _)
            | baseIdx _ _ _ _ =>
              cases hnd
              exact finishBase rfl rfl (by
                rw [hva]; dsimp only [evalAddrExpr]; rw [u64_shl_u8_zero]; exact u64_add_ac2 _ _ _)
          | scaled i1 sh1 off1 =>
            cases eb with
            | disp base2 off2 =>
              cases hnd
              exact finishBase rfl rfl (by
                rw [hva, hvb]; dsimp only [evalAddrExpr]; rw [UInt64.add_comm]
                exact u64_add_ac3 _ _ _ _)
            | scaled i2 sh2 off2 =>
              cases hnd
              exact finishBase rfl rfl
                (by rw [hvb]; dsimp only [evalAddrExpr]; rw [UInt64.add_assoc])
            | baseIdx _ _ _ _ =>
              cases hnd
              exact finishBase rfl rfl (by
                rw [hva]; dsimp only [evalAddrExpr]
                rw [UInt64.add_comm _ (AVM.frameGet s.frame b), UInt64.add_assoc])
          | baseIdx _ _ _ _ =>
            cases eb with
            | scaled i2 sh2 off2 =>
              cases hnd
              exact finishBase rfl rfl
                (by rw [hvb]; dsimp only [evalAddrExpr]; rw [UInt64.add_assoc])
            | disp base2 off2 =>
              cases hnd
              exact finishBase rfl rfl (by
                rw [hvb]; dsimp only [evalAddrExpr]; rw [u64_shl_u8_zero]; exact u64_add_ac1 _ _ _)
            | baseIdx _ _ _ _ =>
              cases hnd
              exact finishBase rfl rfl (by rw [u64_shl_u8_zero, u64_add_zero'])
    · cases hnd

private theorem amodeStepEnv_barrier {fns : Array FnInfo} {ns : Nat}
    {env : Array (Option AddrExpr)} {ins : Instr} (h : isAmodeBarrier ins = true) :
    amodeStepEnv fns ns env ins = Array.replicate ns none := by
  unfold amodeStepEnv
  split
  · rfl
  · next hnf => exact absurd h hnf

private theorem amodeStepEnv_valid {P : Prog} {ns : Nat}
    {env : Array (Option AddrExpr)} {s s₁ : AVM.State} {ins : Instr}
    (hev : EnvValid ns env s.frame) (hnb : isAmodeBarrier ins = false)
    (hd : AVM.dstep P ins.sem s = .next s₁) :
    EnvValid ns (amodeStepEnv P.fns ns env ins) s₁.frame := by
  have hkill := killAmodeDefs_valid hev hnb hd
  unfold amodeStepEnv
  split
  · next hbt => exact False.elim (Bool.noConfusion (hnb.symm.trans hbt))
  · cases hnd : amodeNewDef? env ins with
    | none => exact hkill
    | some p =>
      rcases p with ⟨d, e⟩
      dsimp only
      split
      · rename_i hc
        simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hc
        obtain ⟨⟨hd_lt, hval_e⟩, hnoSelf⟩ := hc
        refine ⟨by rw [Array.size_setIfInBounds]; exact hkill.1, hkill.2.1,
          fun sl e' hsl hget => ?_⟩
        have hsz : (killAmodeDefs P.fns env ins).size = ns := hkill.1
        rw [array_getD_lt _ none (by rw [Array.size_setIfInBounds, hsz]; exact hsl)] at hget
        rw [Array.getElem_setIfInBounds] at hget
        by_cases heq : d.toNat = sl.toNat
        · simp only [heq, ↓reduceIte, Option.some.injEq] at hget
          subst hget
          have hdEq : sl = d := UInt16.toNat.inj heq.symm
          subst hdEq
          exact ⟨hval_e, amodeNewDef?_eval hev hd_lt hnoSelf hnd hd⟩
        · simp only [heq, ↓reduceIte] at hget
          exact hkill.2.2 sl e' hsl (by rw [array_getD_lt _ none (hsz ▸ hsl)]; exact hget)
      · exact hkill

/-- Low-byte mask associated with `TruncExpr.width` (`1 ↦ 0xff`, `4 ↦ 0xffffffff`). -/
private def truncWidthMask : UInt8 → UInt64
  | 1 => 0xff
  | _ => 0xffffffff

/-- Validity invariant for `tenv`: every binding `tenv[r] = some e` accurately predicts
`f[r] = f[e.src] &&& truncWidthMask e.width`. -/
private def TruncEnvValid (ns : Nat) (tenv : Array (Option TruncExpr)) (f : List UInt64) : Prop :=
  tenv.size = ns ∧ f.length = ns ∧
  ∀ (s : Slot) (e : TruncExpr), s.toNat < ns → tenv.getD s.toNat none = some e →
    e.valid ns = true ∧ AVM.frameGet f s = (AVM.frameGet f e.src &&& truncWidthMask e.width)

private theorem truncEnvValid_empty {ns : Nat} {f : List UInt64} (hf : f.length = ns) :
    TruncEnvValid ns (Array.replicate ns none) f := by
  refine ⟨by simp, hf, fun s e hs hget => ?_⟩
  rw [array_getD_lt _ none (by simp; exact hs)] at hget
  simp at hget

private theorem truncEnvValid_getD_lt {ns : Nat} {tenv : Array (Option TruncExpr)}
    {f : List UInt64} (htev : TruncEnvValid ns tenv f) (p : Slot)
    (hne : tenv.getD p.toNat none ≠ none) : p.toNat < ns := by
  rcases Nat.lt_or_ge p.toNat ns with hlt | hge
  · exact hlt
  · exfalso
    have hnone : tenv.getD p.toNat none = none := by
      simp [Array.getD, show ¬(p.toNat < tenv.size) by rw [htev.1]; omega]
    exact hne hnone

private theorem foldStoreTruncWithEnv_dstep {P P' : Prog} {ns : Nat}
    {tenv : Array (Option TruncExpr)} {s : AVM.State} {ins ins' : Instr}
    (htev : TruncEnvValid ns tenv s.frame)
    (hfold : foldStoreTruncWithEnv tenv ins = some ins') :
    AVM.dstep P' ins'.sem s = AVM.dstep P ins.sem s := by
  cases ins <;> dsimp only [foldStoreTruncWithEnv] at hfold <;> try cases hfold
  case st4 v p | st4x v b i disp | st4d v b disp =>
    cases hg : tenv.getD v.toNat none with
    | none => rw [hg] at hfold; cases hfold
    | some e =>
      rw [hg] at hfold; dsimp only at hfold
      split at hfold
      · rename_i hc
        cases hfold
        simp only [Bool.and_eq_true, beq_iff_eq] at hc
        have hv_lt := truncEnvValid_getD_lt htev v (by rw [hg]; intro h; cases h)
        have ⟨_, hveq⟩ := htev.2.2 v e hv_lt hg
        rw [hc.2, show truncWidthMask 4 = 0xffffffff from rfl] at hveq
        dsimp only [Instr.sem, AVM.dstep]
        rw [hveq, memStore_and_mask _ _ _ 0xffffffff 4 (by decide)]
      · cases hfold
  case st1 v p | st1x v b i disp | st1d v b disp =>
    cases hg : tenv.getD v.toNat none with
    | none => rw [hg] at hfold; cases hfold
    | some e =>
      rw [hg] at hfold; dsimp only at hfold
      split at hfold
      · rename_i hc
        cases hfold
        simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hc
        have hv_lt := truncEnvValid_getD_lt htev v (by rw [hg]; intro h; cases h)
        have ⟨_, hveq⟩ := htev.2.2 v e hv_lt hg
        dsimp only [Instr.sem, AVM.dstep]
        rw [hveq]
        rcases hc.2 with hw1 | hw4
        · rw [hw1, show truncWidthMask 1 = 0xff from rfl,
            memStore_and_mask _ _ _ 0xff 1 (by decide)]
        · rw [hw4, show truncWidthMask 4 = 0xffffffff from rfl,
            memStore_and_mask _ _ _ 0xffffffff 1 (by decide)]
      · cases hfold

private theorem foldIndexedIdxWithEnv_dstep {P P' : Prog} {ns : Nat}
    {env : Array (Option AddrExpr)} {s : AVM.State} {ins ins' : Instr}
    (hev : EnvValid ns env s.frame)
    (hfold : foldIndexedIdxWithEnv env ins = some ins') :
    AVM.dstep P' ins'.sem s = AVM.dstep P ins.sem s := by
  have handleDisp : ∀ (p b : Slot) (off : UInt64),
      env.getD p.toNat none = some (.disp b off) →
      AVM.frameGet s.frame p = AVM.frameGet s.frame b + off := fun p b off hg =>
    (hev.2.2 p (.disp b off) (envValid_getD_lt hev p (by rw [hg]; intro h; cases h)) hg).2
  cases ins <;> dsimp only [foldIndexedIdxWithEnv] at hfold <;> try cases hfold
  case ld8x d b i off0 m | st8x d b i off0 =>
    split at hfold
    · cases hg : env.getD i.toNat none with
      | none => rw [hg] at hfold; cases hfold
      | some e =>
        rw [hg] at hfold
        cases e with
        | disp i0 offI =>
          dsimp only at hfold; split at hfold
          · cases hfold; dsimp only [Instr.sem, AVM.dstep]
            rw [handleDisp i i0 offI hg, u64_shl_add_3,
              ← UInt64.add_assoc (AVM.frameGet s.frame b) _ (offI <<< 3),
              UInt64.add_assoc _ (offI <<< 3) off0]
          · cases hfold
        | _ => cases hfold
    · cases hfold
  case ld4x d b i off0 m | st4x d b i off0 =>
    split at hfold
    · cases hg : env.getD i.toNat none with
      | none => rw [hg] at hfold; cases hfold
      | some e =>
        rw [hg] at hfold
        cases e with
        | disp i0 offI =>
          dsimp only at hfold; split at hfold
          · cases hfold; dsimp only [Instr.sem, AVM.dstep]
            rw [handleDisp i i0 offI hg, u64_shl_add_disp,
              ← UInt64.add_assoc (AVM.frameGet s.frame b) _ (offI <<< 2),
              UInt64.add_assoc _ (offI <<< 2) off0]
          · cases hfold
        | _ => cases hfold
    · cases hfold
  case ld1x d b i off0 m | st1x d b i off0 =>
    split at hfold
    · cases hg : env.getD i.toNat none with
      | none => rw [hg] at hfold; cases hfold
      | some e =>
        rw [hg] at hfold
        cases e with
        | disp i0 offI =>
          dsimp only at hfold; split at hfold
          · cases hfold; dsimp only [Instr.sem, AVM.dstep]
            rw [handleDisp i i0 offI hg, u64_shl_zero', u64_shl_zero',
              ← UInt64.add_assoc (AVM.frameGet s.frame b) _ offI,
              UInt64.add_assoc _ offI off0]
          · cases hfold
        | _ => cases hfold
    · cases hfold

private theorem foldIndexedBaseWithEnv_dstep {P P' : Prog} {ns : Nat}
    {env : Array (Option AddrExpr)} {s : AVM.State} {ins ins' : Instr}
    (hev : EnvValid ns env s.frame)
    (hfold : foldIndexedBaseWithEnv env ins = some ins') :
    AVM.dstep P' ins'.sem s = AVM.dstep P ins.sem s := by
  have handleDisp : ∀ (p b : Slot) (off : UInt64),
      env.getD p.toNat none = some (.disp b off) →
      AVM.frameGet s.frame p = AVM.frameGet s.frame b + off := fun p b off hg =>
    (hev.2.2 p (.disp b off) (envValid_getD_lt hev p (by rw [hg]; intro h; cases h)) hg).2
  cases ins <;> dsimp only [foldIndexedBaseWithEnv] at hfold <;> try cases hfold
  case ld8x d b i off0 m | st8x d b i off0 | ld4x d b i off0 m | st4x d b i off0
     | ld1x d b i off0 m | st1x d b i off0 =>
    split at hfold
    · cases hg : env.getD b.toNat none with
      | none => rw [hg] at hfold; cases hfold
      | some e =>
        rw [hg] at hfold
        cases e with
        | disp b0 offB =>
          dsimp only at hfold; split at hfold
          · cases hfold; dsimp only [Instr.sem, AVM.dstep]
            rw [handleDisp b b0 offB hg, u64_add_ac2 (AVM.frameGet s.frame b0) offB _,
              UInt64.add_assoc _ offB off0]
          · cases hfold
        | _ => cases hfold
    · cases hfold

private theorem sext64_56_and_ff (imm : UInt64) :
    sext64 56 imm = sext64 56 (imm &&& 0xff) := by
  have hshl : imm <<< (56 : UInt8).toUInt64 = (imm &&& 0xff) <<< (56 : UInt8).toUInt64 := by
    apply UInt64.toNat.inj
    rw [UInt64.toNat_shiftLeft, UInt64.toNat_shiftLeft, UInt64.toNat_and]
    have hm56 : ((56 : UInt8).toUInt64).toNat % 64 = 56 := by decide
    rw [hm56, show (0xff : UInt64).toNat = 2 ^ 8 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod, Nat.shiftLeft_eq, Nat.shiftLeft_eq]
    have hsplit : imm.toNat = imm.toNat % 256 + 256 * (imm.toNat / 256) := by omega
    change imm.toNat * 2 ^ 56 % 2 ^ 64 = (imm.toNat % 256) * 2 ^ 56 % 2 ^ 64
    calc imm.toNat * 2 ^ 56 % 2 ^ 64
        = (imm.toNat % 256 + 256 * (imm.toNat / 256)) * 2 ^ 56 % 2 ^ 64 := by rw [← hsplit]
      _ = ((imm.toNat % 256) * 2 ^ 56 + 2 ^ 64 * (imm.toNat / 256)) % 2 ^ 64 := by
          rw [Nat.add_mul, Nat.mul_right_comm 256 (imm.toNat / 256) (2 ^ 56),
            show 256 * 2 ^ 56 = 2 ^ 64 from by decide, Nat.mul_comm (2 ^ 64) _]
      _ = (imm.toNat % 256) * 2 ^ 56 % 2 ^ 64 := by rw [Nat.add_mul_mod_self_left]
  unfold sext64; dsimp only; rw [hshl]

private theorem evalJs8CmpKind?_sound {o : CmpCode} {imm : UInt64} {isSgt inv : Bool}
    (hk : evalJs8CmpKind? o imm = some (isSgt, inv)) (x : UInt64) :
    evalCmpBool o 56 x imm = ((if isSgt then isSgt8 x else isSlt8 x) != inv) := by
  have hs0 : (sext64 56 0).toInt = 0 := by decide
  have hs1 : (sext64 56 1).toInt = 1 := by decide
  have hsff : (sext64 56 0xff).toInt = -1 := by decide
  have h8 : decide (sext64 56 0 < sext64 56 x) = isSgt8 x := evalCmpBool_8_56 x
  have h6 : decide (sext64 56 x < sext64 56 0) = isSlt8 x := evalCmpBool_6_56 x
  unfold evalJs8CmpKind? at hk
  dsimp only at hk
  by_cases c1 : ((o == 8 && (imm &&& 0xff) == 0) || (o == 9 && (imm &&& 0xff) == 1)) = true
  · simp only [c1, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hk
    obtain ⟨rfl, rfl⟩ := hk
    simp only [Bool.bne_false, ↓reduceIte, ← h8]
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at c1
    rcases c1 with ⟨rfl, hb⟩ | ⟨rfl, hb⟩
    · change decide (sext64 56 imm < sext64 56 x) = decide (sext64 56 0 < sext64 56 x)
      rw [sext64_56_and_ff imm, hb]
    · change decide (sext64 56 imm ≤ sext64 56 x) = decide (sext64 56 0 < sext64 56 x)
      rw [sext64_56_and_ff imm, hb]
      apply decide_eq_decide.mpr
      rw [Int64.le_iff_toInt_le, Int64.lt_iff_toInt_lt, hs0, hs1]; omega
  · simp only [c1, Bool.false_eq_true, ↓reduceIte] at hk
    by_cases c2 : ((o == 6 && (imm &&& 0xff) == 1) || (o == 7 && (imm &&& 0xff) == 0)) = true
    · simp only [c2, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hk
      obtain ⟨rfl, rfl⟩ := hk
      simp only [Bool.bne_true, ↓reduceIte, ← h8]
      simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at c2
      rcases c2 with ⟨rfl, hb⟩ | ⟨rfl, hb⟩
      · change decide (sext64 56 x < sext64 56 imm) = !decide (sext64 56 0 < sext64 56 x)
        rw [sext64_56_and_ff imm, hb]
        apply Bool.eq_iff_iff.mpr
        simp only [decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not,
          Int64.lt_iff_toInt_lt, hs0, hs1]; omega
      · change decide (sext64 56 x ≤ sext64 56 imm) = !decide (sext64 56 0 < sext64 56 x)
        rw [sext64_56_and_ff imm, hb]
        apply Bool.eq_iff_iff.mpr
        simp only [decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not,
          Int64.le_iff_toInt_le, Int64.lt_iff_toInt_lt, hs0]; omega
    · simp only [c2, Bool.false_eq_true, ↓reduceIte] at hk
      by_cases c3 : ((o == 6 && (imm &&& 0xff) == 0) || (o == 7 && (imm &&& 0xff) == 0xff)) = true
      · simp only [c3, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hk
        obtain ⟨rfl, rfl⟩ := hk
        simp only [Bool.bne_false, Bool.false_eq_true, ↓reduceIte, ← h6]
        simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at c3
        rcases c3 with ⟨rfl, hb⟩ | ⟨rfl, hb⟩
        · change decide (sext64 56 x < sext64 56 imm) = decide (sext64 56 x < sext64 56 0)
          rw [sext64_56_and_ff imm, hb]
        · change decide (sext64 56 x ≤ sext64 56 imm) = decide (sext64 56 x < sext64 56 0)
          rw [sext64_56_and_ff imm, hb]
          apply decide_eq_decide.mpr
          rw [Int64.le_iff_toInt_le, Int64.lt_iff_toInt_lt, hs0, hsff]; omega
      · simp only [c3, Bool.false_eq_true, ↓reduceIte] at hk
        by_cases c4 : ((o == 9 && (imm &&& 0xff) == 0) || (o == 8 && (imm &&& 0xff) == 0xff)) = true
        · simp only [c4, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hk
          obtain ⟨rfl, rfl⟩ := hk
          simp only [Bool.bne_true, Bool.false_eq_true, ↓reduceIte, ← h6]
          simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at c4
          rcases c4 with ⟨rfl, hb⟩ | ⟨rfl, hb⟩
          · change decide (sext64 56 imm ≤ sext64 56 x) = !decide (sext64 56 x < sext64 56 0)
            rw [sext64_56_and_ff imm, hb]
            apply Bool.eq_iff_iff.mpr
            simp only [decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not,
              Int64.le_iff_toInt_le, Int64.lt_iff_toInt_lt, hs0]; omega
          · change decide (sext64 56 imm < sext64 56 x) = !decide (sext64 56 x < sext64 56 0)
            rw [sext64_56_and_ff imm, hb]
            apply Bool.eq_iff_iff.mpr
            simp only [decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not,
              Int64.lt_iff_toInt_lt, hs0, hsff]; omega
        · simp only [c4, Bool.false_eq_true, ↓reduceIte] at hk; cases hk

private theorem amodeZeroBr?_cases {ins : Instr} {c : Slot} {pos : Bool} {tgt : UInt32}
    (h : amodeZeroBr? ins = some (c, pos, tgt)) :
    (ins = .jnz c tgt ∧ pos = true) ∨
    (ins = .jneI c 0 tgt ∧ pos = true) ∨
    (ins = .jeqI c 0 tgt ∧ pos = false) := by
  cases ins <;> dsimp only [amodeZeroBr?] at h <;> try cases h
  case jnz => exact Or.inl ⟨rfl, rfl⟩
  case jneI c' imm tgt' =>
    unfold amodeZeroBr?.match_1 amodeZeroBr?._sparseCasesOn_1 at h; dsimp only at h
    by_cases h0 : imm = 0
    · subst h0; simp only [↓reduceDIte] at h; cases h; exact Or.inr (Or.inl ⟨rfl, rfl⟩)
    · simp only [h0, ↓reduceDIte] at h; cases h
  case jeqI c' imm tgt' =>
    unfold amodeZeroBr?.match_1 amodeZeroBr?._sparseCasesOn_1 at h; dsimp only at h
    by_cases h0 : imm = 0
    · subst h0; simp only [↓reduceDIte] at h; cases h; exact Or.inr (Or.inr ⟨rfl, rfl⟩)
    · simp only [h0, ↓reduceDIte] at h; cases h

/-- Evaluate a symbolic `Cmp8Expr` binding to `0` or `1` in `f`. -/
private def evalCmp8Val (f : List UInt64) (e : Cmp8Expr) : UInt64 :=
  if ((if e.isSgt then isSgt8 (AVM.frameGet f e.src) else isSlt8 (AVM.frameGet f e.src)) != e.inv)
  then 1 else 0

/-- Validity invariant for `cenv`: every binding `cenv[r] = some e` predicts `f[r]`. -/
private def Cmp8EnvValid (ns : Nat) (cenv : Array (Option Cmp8Expr)) (f : List UInt64) : Prop :=
  cenv.size = ns ∧ f.length = ns ∧
  ∀ (s : Slot) (e : Cmp8Expr), s.toNat < ns → cenv.getD s.toNat none = some e →
    e.valid ns = true ∧ AVM.frameGet f s = evalCmp8Val f e

private theorem cmp8EnvValid_empty {ns : Nat} {f : List UInt64} (hf : f.length = ns) :
    Cmp8EnvValid ns (Array.replicate ns none) f := by
  refine ⟨by simp, hf, fun s e hs hget => ?_⟩
  rw [array_getD_lt _ none (by simp; exact hs)] at hget
  simp at hget

private theorem cmp8EnvValid_getD_lt {ns : Nat} {cenv : Array (Option Cmp8Expr)}
    {f : List UInt64} (hcev : Cmp8EnvValid ns cenv f) (p : Slot)
    (hne : cenv.getD p.toNat none ≠ none) : p.toNat < ns := by
  rcases Nat.lt_or_ge p.toNat ns with hlt | hge
  · exact hlt
  · exfalso
    have hnone : cenv.getD p.toNat none = none := by
      simp [Array.getD, show ¬(p.toNat < cenv.size) by rw [hcev.1]; omega]
    exact hne hnone

private theorem foldBrCmp8WithEnv_dstep {P P' : Prog} {ns : Nat}
    {cenv : Array (Option Cmp8Expr)} {s : AVM.State} {ins ins' : Instr}
    (hcev : Cmp8EnvValid ns cenv s.frame)
    (hfold : foldBrCmp8WithEnv cenv ins = some ins') :
    AVM.dstep P' ins'.sem s = AVM.dstep P ins.sem s := by
  unfold foldBrCmp8WithEnv at hfold
  cases hbr : amodeZeroBr? ins with
  | none => rw [hbr] at hfold; cases hfold
  | some cpt =>
    rcases cpt with ⟨c, pos, tgt⟩
    rw [hbr] at hfold; dsimp only at hfold
    cases hg : cenv.getD c.toNat none with
    | none => rw [hg] at hfold; cases hfold
    | some e =>
      rw [hg] at hfold; dsimp only at hfold
      split at hfold
      · rename_i hc
        cases hfold
        simp only [Bool.and_eq_true] at hc
        have hc_lt := cmp8EnvValid_getD_lt hcev c (by rw [hg]; intro h; cases h)
        have ⟨_, hceq⟩ := hcev.2.2 c e hc_lt hg
        rcases e with ⟨src, isSgt, inv⟩
        unfold evalCmp8Val at hceq
        dsimp only at hc hceq
        have hpos : (pos != inv) = true := hc.2
        by_cases hb1 : isSlt8 (AVM.frameGet s.frame src) = true <;>
        by_cases hb2 : isSgt8 (AVM.frameGet s.frame src) = true <;>
        (rcases amodeZeroBr?_cases hbr with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
          (cases isSgt <;> cases inv <;> try cases hpos) <;>
          (dsimp only [Instr.sem, AVM.dstep]; simp [hceq, hb1, hb2]))
      · cases hfold

private theorem killCmp8Defs_valid {P : Prog} {ns : Nat}
    {cenv : Array (Option Cmp8Expr)} {s s₁ : AVM.State} {ins : Instr}
    (hcev : Cmp8EnvValid ns cenv s.frame) (hnb : isAmodeBarrier ins = false)
    (hd : AVM.dstep P ins.sem s = .next s₁) :
    Cmp8EnvValid ns (killCmp8Defs P.fns cenv ins) s₁.frame := by
  have ⟨hlen, _, _, _, hpres⟩ := descr_nonBarrier_frame_pres hnb hd
  refine ⟨by unfold killCmp8Defs; rw [Array.size_mapIdx]; exact hcev.1,
    hlen.trans hcev.2.1, fun sl e hsl hget => ?_⟩
  have hlt_env : sl.toNat < cenv.size := hcev.1 ▸ hsl
  rw [array_getD_lt _ none
    (by unfold killCmp8Defs; simp only [Array.size_mapIdx]; exact hlt_env)] at hget
  unfold killCmp8Defs at hget; rw [Array.getElem_mapIdx] at hget
  split at hget
  · cases hget
  · rename_i hnd
    have hnd' : isDefSlot P.fns ins sl.toNat = false := Bool.eq_false_iff.mpr hnd
    cases hcur : cenv[sl.toNat]'hlt_env with
    | none => rw [hcur] at hget; cases hget
    | some e0 =>
      have hcurD : cenv.getD sl.toNat none = some e0 := by
        rw [array_getD_lt _ none hlt_env]; exact hcur
      have ⟨hval0, heq0⟩ := hcev.2.2 sl e0 hsl hcurD
      rw [hcur] at hget; dsimp only at hget
      split at hget
      · cases hget
      · rename_i hnsrc
        cases hget
        refine ⟨hval0, ?_⟩
        rw [hpres sl hnd', heq0]
        unfold evalCmp8Val
        rw [hpres e.src (Bool.eq_false_iff.mpr hnsrc)]

private theorem cmp8NewDef?_eval {P : Prog} {ns : Nat}
    {s s₁ : AVM.State} {ins : Instr} {d : Slot} {e : Cmp8Expr}
    (hlen : s.frame.length = ns) (hd_lt : d.toNat < ns) (hnoSelf : e.src ≠ d)
    (hnd : cmp8NewDef? ins = some (d, e))
    (hstep : AVM.dstep P ins.sem s = .next s₁) :
    AVM.frameGet s₁.frame d = evalCmp8Val s₁.frame e := by
  have hd_flen : d.toNat < s.frame.length := hlen ▸ hd_lt
  have hne : e.src.toNat ≠ d.toNat := fun h => hnoSelf (UInt16.toNat.inj h)
  cases ins <;> dsimp only [cmp8NewDef?] at hnd <;> try cases hnd
  case cmpI o d0 a imm sh =>
    unfold cmp8NewDef?.match_3 cmp8NewDef?._sparseCasesOn_3 at hnd; dsimp only at hnd
    by_cases hsh : sh = 56
    · subst hsh; simp only [↓reduceDIte] at hnd
      split at hnd
      · cases hkind : evalJs8CmpKind? o imm with
        | none => rw [hkind] at hnd; cases hnd
        | some ki =>
          rcases ki with ⟨isSgt, inv⟩
          rw [hkind] at hnd; cases hnd
          dsimp only [Instr.sem, AVM.dstep, evalCmp] at hstep; cases hstep
          rw [frameSet_get_eq _ _ _ hd_flen, evalJs8CmpKind?_sound hkind]
          unfold evalCmp8Val
          rw [frameSet_get_ne _ _ _ _ hne]
      · cases hnd
    · simp only [hsh, ↓reduceDIte] at hnd; cases hnd

private theorem cmp8StepEnv_barrier {fns : Array FnInfo} {ns : Nat}
    {cenv : Array (Option Cmp8Expr)} {ins : Instr} (h : isAmodeBarrier ins = true) :
    cmp8StepEnv fns ns cenv ins = Array.replicate ns none := by
  unfold cmp8StepEnv
  split
  · rfl
  · next hnf => exact absurd h hnf

private theorem cmp8StepEnv_valid {P : Prog} {ns : Nat}
    {cenv : Array (Option Cmp8Expr)} {s s₁ : AVM.State} {ins : Instr}
    (hcev : Cmp8EnvValid ns cenv s.frame) (hnb : isAmodeBarrier ins = false)
    (hd : AVM.dstep P ins.sem s = .next s₁) :
    Cmp8EnvValid ns (cmp8StepEnv P.fns ns cenv ins) s₁.frame := by
  have hkill := killCmp8Defs_valid hcev hnb hd
  unfold cmp8StepEnv
  split
  · next hbt => exact False.elim (Bool.noConfusion (hnb.symm.trans hbt))
  · cases hnd : cmp8NewDef? ins with
    | none => exact hkill
    | some p =>
      rcases p with ⟨d, e⟩
      dsimp only
      split
      · rename_i hc
        simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at hc
        obtain ⟨⟨hd_lt, hval_e⟩, hnoSelf⟩ := hc
        refine ⟨by rw [Array.size_setIfInBounds]; exact hkill.1, hkill.2.1,
          fun sl e' hsl hget => ?_⟩
        have hsz : (killCmp8Defs P.fns cenv ins).size = ns := hkill.1
        rw [array_getD_lt _ none (by rw [Array.size_setIfInBounds, hsz]; exact hsl)] at hget
        rw [Array.getElem_setIfInBounds] at hget
        by_cases heq : d.toNat = sl.toNat
        · simp only [heq, ↓reduceIte, Option.some.injEq] at hget
          subst hget
          have hdEq : sl = d := UInt16.toNat.inj heq.symm
          subst hdEq
          exact ⟨hval_e, cmp8NewDef?_eval hcev.2.1 hd_lt hnoSelf hnd hd⟩
        · simp only [heq, ↓reduceIte] at hget
          exact hkill.2.2 sl e' hsl (by rw [array_getD_lt _ none (hsz ▸ hsl)]; exact hget)
      · exact hkill

private theorem optStepReach_dstep {P' : Prog} {s : AVM.State} {ins' : Instr}
    (step : Instr → Option Instr) (next : Instr → Bool)
    (hstep : ∀ x y, step x = some y → AVM.dstep P' y.sem s = AVM.dstep P' x.sem s)
    (hnext : ∀ x, next x = true → AVM.dstep P' ins'.sem s = AVM.dstep P' x.sem s)
    {x : Instr} (h : optStepReach step next x = true) :
    AVM.dstep P' ins'.sem s = AVM.dstep P' x.sem s := by
  unfold optStepReach at h
  simp only [Bool.or_eq_true] at h
  rcases h with hn | hm
  · exact hnext x hn
  · cases hy : step x with
    | none => rw [hy] at hm; cases hm
    | some y => rw [hy] at hm; exact (hnext y hm).trans (hstep x y hy)

private theorem checkFoldInstrAt_dstep {P P' : Prog} {ns : Nat}
    {env : Array (Option AddrExpr)} {tenv : Array (Option TruncExpr)}
    {cenv : Array (Option Cmp8Expr)} {s : AVM.State} {ins ins' : Instr}
    (hfns_eq : P'.fns = P.fns) (hct_eq : P'.callTables = P.callTables)
    (hfsb_eq : P'.fnStackBytes = P.fnStackBytes) (hspi_eq : P'.spInit = P.spInit)
    (hev : EnvValid ns env s.frame) (htev : TruncEnvValid ns tenv s.frame)
    (hcev : Cmp8EnvValid ns cenv s.frame)
    (hchk : checkFoldInstrAt env tenv cenv ins ins' = true) :
    AVM.dstep P' ins'.sem s = AVM.dstep P ins.sem s := by
  have heq_p : AVM.dstep P' ins.sem s = AVM.dstep P ins.sem s := by
    cases hd : ins.sem with
    | br oc _ => cases oc <;> rfl
    | call _ _ _ => dsimp only [AVM.dstep]; rw [hfns_eq]
    | callTable _ _ _ _ _ _ => dsimp only [AVM.dstep]; rw [hct_eq, hfns_eq]
    | stackAddr _ _ => dsimp only [AVM.dstep, Prog.evalSp]; rw [hfns_eq, hfsb_eq, hspi_eq]
    | _ => rfl
  rw [← heq_p]
  unfold checkFoldInstrAt at hchk
  apply optStepReach_dstep (foldInstrWithEnv env) _
    (fun _ _ hf => foldInstrWithEnv_dstep hev (envValid_getD_lt hev) hf) _ hchk
  intro x1 h1
  apply optStepReach_dstep (foldIndexedIdxWithEnv env) _
    (fun _ _ hf => foldIndexedIdxWithEnv_dstep hev hf) _ h1
  intro x2 h2
  apply optStepReach_dstep (foldIndexedBaseWithEnv env) _
    (fun _ _ hf => foldIndexedBaseWithEnv_dstep hev hf) _ h2
  intro x3 h3
  apply optStepReach_dstep (foldStoreTruncWithEnv tenv) _
    (fun _ _ hf => foldStoreTruncWithEnv_dstep htev hf) _ h3
  intro x4 h4
  apply optStepReach_dstep (foldBrCmp8WithEnv cenv) _
    (fun _ _ hf => foldBrCmp8WithEnv_dstep hcev hf) _ h4
  intro x5 h5
  rw [beq_iff_eq.mp h5]

private theorem killTruncDefs_valid {P : Prog} {ns : Nat}
    {tenv : Array (Option TruncExpr)} {s s₁ : AVM.State} {ins : Instr}
    (htev : TruncEnvValid ns tenv s.frame) (hnb : isAmodeBarrier ins = false)
    (hd : AVM.dstep P ins.sem s = .next s₁) :
    TruncEnvValid ns (killTruncDefs P.fns tenv ins) s₁.frame := by
  have ⟨hlen, _, _, _, hpres⟩ := descr_nonBarrier_frame_pres hnb hd
  refine ⟨by unfold killTruncDefs; rw [Array.size_mapIdx]; exact htev.1,
    hlen.trans htev.2.1, fun sl e hsl hget => ?_⟩
  have hlt_env : sl.toNat < tenv.size := htev.1 ▸ hsl
  rw [array_getD_lt _ none
    (by unfold killTruncDefs; simp only [Array.size_mapIdx]; exact hlt_env)] at hget
  unfold killTruncDefs at hget; rw [Array.getElem_mapIdx] at hget
  split at hget
  · cases hget
  · rename_i hnd
    have hnd' : isDefSlot P.fns ins sl.toNat = false := Bool.eq_false_iff.mpr hnd
    cases hcur : tenv[sl.toNat]'hlt_env with
    | none => rw [hcur] at hget; cases hget
    | some e0 =>
      have hcurD : tenv.getD sl.toNat none = some e0 := by
        rw [array_getD_lt _ none hlt_env]; exact hcur
      have ⟨hval0, heq0⟩ := htev.2.2 sl e0 hsl hcurD
      rw [hcur] at hget; dsimp only at hget
      split at hget
      · cases hget
      · rename_i hnsrc
        cases hget
        refine ⟨hval0, ?_⟩
        rw [hpres sl hnd', hpres e.src (Bool.eq_false_iff.mpr hnsrc), heq0]

private theorem truncNewDef?_eval {P : Prog} {ns : Nat}
    {s s₁ : AVM.State} {ins : Instr} {d : Slot} {e : TruncExpr}
    (hlen : s.frame.length = ns) (hd_lt : d.toNat < ns) (hnoSelf : e.src ≠ d)
    (hnd : truncNewDef? ins = some (d, e))
    (hstep : AVM.dstep P ins.sem s = .next s₁) :
    AVM.frameGet s₁.frame d = (AVM.frameGet s₁.frame e.src &&& truncWidthMask e.width) := by
  have hd_flen : d.toNat < s.frame.length := hlen ▸ hd_lt
  have hne : e.src.toNat ≠ d.toNat := fun h => hnoSelf (UInt16.toNat.inj h)
  cases ins <;> dsimp only [truncNewDef?] at hnd <;> try cases hnd
  case trunc d0 a m | andI d0 a m =>
    split at hnd
    · split at hnd
      · rename_i hm4
        cases hnd
        have hmEq : m = 0xffffffff := beq_iff_eq.mp hm4
        dsimp only [Instr.sem, AVM.dstep] at hstep; cases hstep
        rw [frameSet_get_eq _ _ _ hd_flen, frameSet_get_ne _ _ _ _ hne, hmEq]; rfl
      · split at hnd
        · rename_i hm1
          cases hnd
          have hmEq : m = 0xff := beq_iff_eq.mp hm1
          dsimp only [Instr.sem, AVM.dstep] at hstep; cases hstep
          rw [frameSet_get_eq _ _ _ hd_flen, frameSet_get_ne _ _ _ _ hne, hmEq]; rfl
        · cases hnd
    · cases hnd

private theorem truncStepEnv_barrier {fns : Array FnInfo} {ns : Nat}
    {tenv : Array (Option TruncExpr)} {ins : Instr} (h : isAmodeBarrier ins = true) :
    truncStepEnv fns ns tenv ins = Array.replicate ns none := by
  unfold truncStepEnv
  split
  · rfl
  · next hnf => exact absurd h hnf

private theorem truncStepEnv_valid {P : Prog} {ns : Nat}
    {tenv : Array (Option TruncExpr)} {s s₁ : AVM.State} {ins : Instr}
    (htev : TruncEnvValid ns tenv s.frame) (hnb : isAmodeBarrier ins = false)
    (hd : AVM.dstep P ins.sem s = .next s₁) :
    TruncEnvValid ns (truncStepEnv P.fns ns tenv ins) s₁.frame := by
  have hkill := killTruncDefs_valid htev hnb hd
  unfold truncStepEnv
  split
  · next hbt => exact False.elim (Bool.noConfusion (hnb.symm.trans hbt))
  · cases hnd : truncNewDef? ins with
    | none => exact hkill
    | some p =>
      rcases p with ⟨d, e⟩
      dsimp only
      split
      · rename_i hc
        simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at hc
        obtain ⟨⟨hd_lt, hval_e⟩, hnoSelf⟩ := hc
        refine ⟨by rw [Array.size_setIfInBounds]; exact hkill.1, hkill.2.1,
          fun sl e' hsl hget => ?_⟩
        have hsz : (killTruncDefs P.fns tenv ins).size = ns := hkill.1
        rw [array_getD_lt _ none (by rw [Array.size_setIfInBounds, hsz]; exact hsl)] at hget
        rw [Array.getElem_setIfInBounds] at hget
        by_cases heq : d.toNat = sl.toNat
        · simp only [heq, ↓reduceIte, Option.some.injEq] at hget
          subst hget
          have hdEq : sl = d := UInt16.toNat.inj heq.symm
          subst hdEq
          exact ⟨hval_e, truncNewDef?_eval htev.2.1 hd_lt hnoSelf hnd hd⟩
        · simp only [heq, ↓reduceIte] at hget
          exact hkill.2.2 sl e' hsl (by rw [array_getD_lt _ none (hsz ▸ hsl)]; exact hget)
      · exact hkill

/-! ## 2. `amodeEnvLoop` & `computeTargets` Indexing Invariants -/

public theorem computeTargets_hit (entry : Nat) (slice : Array Instr) :
    ∀ k (hk : k < slice.size) (tgt : UInt32),
      instrTgt? slice[k] = some tgt →
      tgt.toNat - entry < slice.size →
      (computeTargets entry slice).getD (tgt.toNat - entry) false = true := by
  intro k hk tgt htgt hlt
  have hstep : ∀ (xs : List Instr) (acc : Array Bool) (off : Nat),
      acc.size = slice.size → off < slice.size →
      (acc.getD off false = true ∨ ∃ ins ∈ xs, instrTgt? ins = some tgt ∧ tgt.toNat - entry = off) →
      (xs.foldl (fun arr ins =>
        match instrTgt? ins with
        | none => arr
        | some t => arr.setIfInBounds (t.toNat - entry) true) acc).getD off false = true := by
    intro xs
    induction xs with
    | nil =>
      intro acc off _ _ h
      rcases h with h | ⟨_, hmem, _⟩
      · exact h
      · cases hmem
    | cons x rest ih =>
      intro acc off hsz hoff h
      dsimp only [List.foldl]
      have hsz' : (match instrTgt? x with
          | none => acc
          | some t => acc.setIfInBounds (t.toNat - entry) true).size = slice.size := by
        cases instrTgt? x <;> simp [hsz]
      apply ih _ off hsz' hoff
      rcases h with hacc | ⟨ins, hmem, ht, ho⟩
      · left
        cases htx : instrTgt? x with
        | none => exact hacc
        | some tx =>
          dsimp only
          rw [array_getD_lt _ false (by rw [Array.size_setIfInBounds, hsz]; exact hoff)]
          rw [Array.getElem_setIfInBounds]
          split
          · rfl
          · rwa [array_getD_lt _ false (hsz ▸ hoff)] at hacc
      · rcases List.mem_cons.mp hmem with rfl | hrest
        · left
          rw [ht]; dsimp only
          rw [array_getD_lt _ false (by rw [Array.size_setIfInBounds, hsz]; exact hoff)]
          simp [ho]
        · right; exact ⟨ins, hrest, ht, ho⟩
  unfold computeTargets
  rw [← Array.foldl_toList]
  exact hstep slice.toList _ (tgt.toNat - entry) (by simp) hlt
    (Or.inr ⟨slice[k], Array.mem_toList_iff.mpr (Array.getElem_mem hk), htgt, rfl⟩)

private theorem amodeEnvLoop_spec (fns : Array FnInfo) (ns : Nat) (targets : Array Bool)
    (slice : Array Instr) :
    ∀ k (hk_le : k ≤ slice.size) (env : Array (Option AddrExpr))
      (acc : Array (Array (Option AddrExpr))) (hsz : acc.size = k),
      (∀ i (hi : i < k),
        let envIn := acc.getD i #[]
        (i = 0 ∨ targets.getD i false = true → envIn = Array.replicate ns none) ∧
        (i + 1 < k →
          acc.getD (i + 1) #[] =
            if targets.getD (i + 1) false then Array.replicate ns none
            else amodeStepEnv fns ns envIn (slice[i]'(by omega)))) →
      (∀ (_ : 0 < k), env = amodeStepEnv fns ns (acc.getD (k - 1) #[]) (slice[k - 1]'(by omega))) →
      let res := amodeEnvLoop fns ns targets slice k env acc
      res.size = slice.size ∧
      ∀ i (hi : i < slice.size),
        let envIn := res.getD i #[]
        (i = 0 ∨ targets.getD i false = true → envIn = Array.replicate ns none) ∧
        (i + 1 < slice.size →
          res.getD (i + 1) #[] =
            if targets.getD (i + 1) false then Array.replicate ns none
            else amodeStepEnv fns ns envIn (slice[i]'hi)) := by
  intro k hk_le env acc hsz hprev hlast
  unfold amodeEnvLoop
  split
  · next hk =>
    let envIn := if k == 0 || targets.getD k false then Array.replicate ns none else env
    let envNext := amodeStepEnv fns ns envIn slice[k]
    have hacc' : (acc.push envIn).size = k + 1 := by simp [hsz]
    apply amodeEnvLoop_spec fns ns targets slice (k + 1) (by omega) envNext (acc.push envIn) hacc'
    · intro i hi
      by_cases hik : i < k
      · have hgi : (acc.push envIn).getD i #[] = acc.getD i #[] := by
          rw [array_getD_lt _ #[] (by omega), array_getD_lt _ #[] (by omega)]
          exact Array.getElem_push_lt (by omega)
        rw [hgi]
        refine ⟨(hprev i hik).1, fun hi1 => ?_⟩
        by_cases hik1 : i + 1 < k
        · rw [array_getD_lt _ #[] (by omega), Array.getElem_push_lt (by omega),
            ← array_getD_lt _ #[] (by omega)]
          exact (hprev i hik).2 hik1
        · have heq : i + 1 = k := by omega
          have hgk : (acc.push envIn).getD (i + 1) #[] = envIn := by
            rw [array_getD_lt _ #[] (by omega)]
            simp only [heq, ← hsz]; exact Array.getElem_push_eq
          rw [hgk]
          dsimp only [envIn]
          have hknz : (k == 0) = false := beq_false_of_ne (by omega)
          simp only [heq, hknz, Bool.false_or]
          have hkm1 : k - 1 = i := by omega
          have hl := hlast (by omega)
          have h1 : acc.getD (k - 1) #[] = acc.getD i #[] := by rw [hkm1]
          have h2 : slice[k - 1]'(by omega) = slice[i]'(by omega) := by simp only [hkm1]
          have hstep_eq : amodeStepEnv fns ns (acc.getD (k - 1) #[]) (slice[k - 1]'(by omega)) =
              amodeStepEnv fns ns (acc.getD i #[]) (slice[i]'(by omega)) := by
            rw [h1]; exact congrArg (amodeStepEnv fns ns (acc.getD i #[])) h2
          have hEqEnv : env = amodeStepEnv fns ns (acc.getD i #[]) (slice[i]'(by omega)) :=
            hl.trans hstep_eq
          exact congrArg
            (fun x => if targets.getD k false then Array.replicate ns none else x) hEqEnv
      · have heq : i = k := by omega
        subst heq
        have hgk : (acc.push envIn).getD i #[] = envIn := by
          rw [array_getD_lt _ #[] (by omega)]
          simp only [← hsz]; exact Array.getElem_push_eq
        rw [hgk]
        refine ⟨fun h => ?_, fun h => by omega⟩
        dsimp only [envIn]
        rcases h with rfl | ht
        · simp
        · simp [ht]
    · intro _
      have hgk : (acc.push envIn).getD (k + 1 - 1) #[] = envIn := by
        rw [Nat.add_sub_cancel, array_getD_lt _ #[] (by omega)]
        simp only [← hsz]; exact Array.getElem_push_eq
      rw [hgk]; simp only [Nat.add_sub_cancel]; rfl
  · next hge =>
    have hk_eq : k = slice.size := by omega
    subst hk_eq
    exact ⟨hsz, hprev⟩
termination_by k => slice.size - k

private theorem computeAmodeEnvs_spec (fns : Array FnInfo) (fn : FnInfo) (slice : Array Instr) :
    let envs := computeAmodeEnvs fns fn slice
    let targets := computeTargets fn.entry.toNat slice
    envs.size = slice.size ∧
    ∀ i (hi : i < slice.size),
      let envIn := envs.getD i #[]
      (i = 0 ∨ targets.getD i false = true → envIn = Array.replicate fn.numSlots.toNat none) ∧
      (i + 1 < slice.size →
        envs.getD (i + 1) #[] =
          if targets.getD (i + 1) false then Array.replicate fn.numSlots.toNat none
          else amodeStepEnv fns fn.numSlots.toNat envIn (slice[i]'hi)) := by
  exact amodeEnvLoop_spec fns fn.numSlots.toNat (computeTargets fn.entry.toNat slice) slice 0
    (Nat.zero_le _) (Array.replicate fn.numSlots.toNat none) (Array.mkEmpty slice.size) rfl
    (fun _ hi => by omega) (fun h => by omega)

private theorem truncEnvLoop_spec (fns : Array FnInfo) (ns : Nat) (targets : Array Bool)
    (slice : Array Instr) :
    ∀ k (hk_le : k ≤ slice.size) (tenv : Array (Option TruncExpr))
      (acc : Array (Array (Option TruncExpr))) (hsz : acc.size = k),
      (∀ i (hi : i < k),
        let tenvIn := acc.getD i #[]
        (i = 0 ∨ targets.getD i false = true → tenvIn = Array.replicate ns none) ∧
        (i + 1 < k →
          acc.getD (i + 1) #[] =
            if targets.getD (i + 1) false then Array.replicate ns none
            else truncStepEnv fns ns tenvIn (slice[i]'(by omega)))) →
      (∀ (_ : 0 < k), tenv = truncStepEnv fns ns (acc.getD (k - 1) #[]) (slice[k - 1]'(by omega))) →
      let res := truncEnvLoop fns ns targets slice k tenv acc
      res.size = slice.size ∧
      ∀ i (hi : i < slice.size),
        let tenvIn := res.getD i #[]
        (i = 0 ∨ targets.getD i false = true → tenvIn = Array.replicate ns none) ∧
        (i + 1 < slice.size →
          res.getD (i + 1) #[] =
            if targets.getD (i + 1) false then Array.replicate ns none
            else truncStepEnv fns ns tenvIn (slice[i]'hi)) := by
  intro k hk_le tenv acc hsz hprev hlast
  unfold truncEnvLoop
  split
  · next hk =>
    let tenvIn := if k == 0 || targets.getD k false then Array.replicate ns none else tenv
    let tenvNext := truncStepEnv fns ns tenvIn slice[k]
    have hacc' : (acc.push tenvIn).size = k + 1 := by simp [hsz]
    apply truncEnvLoop_spec fns ns targets slice (k + 1) (by omega) tenvNext (acc.push tenvIn) hacc'
    · intro i hi
      by_cases hik : i < k
      · have hgi : (acc.push tenvIn).getD i #[] = acc.getD i #[] := by
          rw [array_getD_lt _ #[] (by omega), array_getD_lt _ #[] (by omega)]
          exact Array.getElem_push_lt (by omega)
        rw [hgi]
        refine ⟨(hprev i hik).1, fun hi1 => ?_⟩
        by_cases hik1 : i + 1 < k
        · rw [array_getD_lt _ #[] (by omega), Array.getElem_push_lt (by omega),
            ← array_getD_lt _ #[] (by omega)]
          exact (hprev i hik).2 hik1
        · have heq : i + 1 = k := by omega
          have hgk : (acc.push tenvIn).getD (i + 1) #[] = tenvIn := by
            rw [array_getD_lt _ #[] (by omega)]
            simp only [heq, ← hsz]; exact Array.getElem_push_eq
          rw [hgk]
          dsimp only [tenvIn]
          have hknz : (k == 0) = false := beq_false_of_ne (by omega)
          simp only [heq, hknz, Bool.false_or]
          have hkm1 : k - 1 = i := by omega
          have hl := hlast (by omega)
          have h1 : acc.getD (k - 1) #[] = acc.getD i #[] := by rw [hkm1]
          have h2 : slice[k - 1]'(by omega) = slice[i]'(by omega) := by simp only [hkm1]
          have hstep_eq : truncStepEnv fns ns (acc.getD (k - 1) #[]) (slice[k - 1]'(by omega)) =
              truncStepEnv fns ns (acc.getD i #[]) (slice[i]'(by omega)) := by
            rw [h1]; exact congrArg (truncStepEnv fns ns (acc.getD i #[])) h2
          have hEqEnv : tenv = truncStepEnv fns ns (acc.getD i #[]) (slice[i]'(by omega)) :=
            hl.trans hstep_eq
          exact congrArg
            (fun x => if targets.getD k false then Array.replicate ns none else x) hEqEnv
      · have heq : i = k := by omega
        subst heq
        have hgk : (acc.push tenvIn).getD i #[] = tenvIn := by
          rw [array_getD_lt _ #[] (by omega)]
          simp only [← hsz]; exact Array.getElem_push_eq
        rw [hgk]
        refine ⟨fun h => ?_, fun h => by omega⟩
        dsimp only [tenvIn]
        rcases h with rfl | ht
        · simp
        · simp [ht]
    · intro _
      have hgk : (acc.push tenvIn).getD (k + 1 - 1) #[] = tenvIn := by
        rw [Nat.add_sub_cancel, array_getD_lt _ #[] (by omega)]
        simp only [← hsz]; exact Array.getElem_push_eq
      rw [hgk]; simp only [Nat.add_sub_cancel]; rfl
  · next hge =>
    have hk_eq : k = slice.size := by omega
    subst hk_eq
    exact ⟨hsz, hprev⟩
termination_by k => slice.size - k

private theorem computeTruncEnvs_spec (fns : Array FnInfo) (fn : FnInfo) (slice : Array Instr) :
    let tenvs := computeTruncEnvs fns fn slice
    let targets := computeTargets fn.entry.toNat slice
    tenvs.size = slice.size ∧
    ∀ i (hi : i < slice.size),
      let tenvIn := tenvs.getD i #[]
      (i = 0 ∨ targets.getD i false = true → tenvIn = Array.replicate fn.numSlots.toNat none) ∧
      (i + 1 < slice.size →
        tenvs.getD (i + 1) #[] =
          if targets.getD (i + 1) false then Array.replicate fn.numSlots.toNat none
          else truncStepEnv fns fn.numSlots.toNat tenvIn (slice[i]'hi)) := by
  exact truncEnvLoop_spec fns fn.numSlots.toNat (computeTargets fn.entry.toNat slice) slice 0
    (Nat.zero_le _) (Array.replicate fn.numSlots.toNat none) (Array.mkEmpty slice.size) rfl
    (fun _ hi => by omega) (fun h => by omega)

private theorem cmp8EnvLoop_spec (fns : Array FnInfo) (ns : Nat) (targets : Array Bool)
    (slice : Array Instr) :
    ∀ k (hk_le : k ≤ slice.size) (cenv : Array (Option Cmp8Expr))
      (acc : Array (Array (Option Cmp8Expr))) (hsz : acc.size = k),
      (∀ i (hi : i < k),
        let cenvIn := acc.getD i #[]
        (i = 0 ∨ targets.getD i false = true → cenvIn = Array.replicate ns none) ∧
        (i + 1 < k →
          acc.getD (i + 1) #[] =
            if targets.getD (i + 1) false then Array.replicate ns none
            else cmp8StepEnv fns ns cenvIn (slice[i]'(by omega)))) →
      (∀ (_ : 0 < k), cenv = cmp8StepEnv fns ns (acc.getD (k - 1) #[]) (slice[k - 1]'(by omega))) →
      let res := cmp8EnvLoop fns ns targets slice k cenv acc
      res.size = slice.size ∧
      ∀ i (hi : i < slice.size),
        let cenvIn := res.getD i #[]
        (i = 0 ∨ targets.getD i false = true → cenvIn = Array.replicate ns none) ∧
        (i + 1 < slice.size →
          res.getD (i + 1) #[] =
            if targets.getD (i + 1) false then Array.replicate ns none
            else cmp8StepEnv fns ns cenvIn (slice[i]'hi)) := by
  intro k hk_le cenv acc hsz hprev hlast
  unfold cmp8EnvLoop
  split
  · next hk =>
    let cenvIn := if k == 0 || targets.getD k false then Array.replicate ns none else cenv
    let cenvNext := cmp8StepEnv fns ns cenvIn slice[k]
    have hacc' : (acc.push cenvIn).size = k + 1 := by simp [hsz]
    apply cmp8EnvLoop_spec fns ns targets slice (k + 1) (by omega) cenvNext (acc.push cenvIn) hacc'
    · intro i hi
      by_cases hik : i < k
      · have hgi : (acc.push cenvIn).getD i #[] = acc.getD i #[] := by
          rw [array_getD_lt _ #[] (by omega), array_getD_lt _ #[] (by omega)]
          exact Array.getElem_push_lt (by omega)
        rw [hgi]
        refine ⟨(hprev i hik).1, fun hi1 => ?_⟩
        by_cases hik1 : i + 1 < k
        · rw [array_getD_lt _ #[] (by omega), Array.getElem_push_lt (by omega),
            ← array_getD_lt _ #[] (by omega)]
          exact (hprev i hik).2 hik1
        · have heq : i + 1 = k := by omega
          have hgk : (acc.push cenvIn).getD (i + 1) #[] = cenvIn := by
            rw [array_getD_lt _ #[] (by omega)]
            simp only [heq, ← hsz]; exact Array.getElem_push_eq
          rw [hgk]
          dsimp only [cenvIn]
          have hknz : (k == 0) = false := beq_false_of_ne (by omega)
          simp only [heq, hknz, Bool.false_or]
          have hkm1 : k - 1 = i := by omega
          have hl := hlast (by omega)
          have h1 : acc.getD (k - 1) #[] = acc.getD i #[] := by rw [hkm1]
          have h2 : slice[k - 1]'(by omega) = slice[i]'(by omega) := by simp only [hkm1]
          have hstep_eq : cmp8StepEnv fns ns (acc.getD (k - 1) #[]) (slice[k - 1]'(by omega)) =
              cmp8StepEnv fns ns (acc.getD i #[]) (slice[i]'(by omega)) := by
            rw [h1]; exact congrArg (cmp8StepEnv fns ns (acc.getD i #[])) h2
          have hEqEnv : cenv = cmp8StepEnv fns ns (acc.getD i #[]) (slice[i]'(by omega)) :=
            hl.trans hstep_eq
          exact congrArg
            (fun x => if targets.getD k false then Array.replicate ns none else x) hEqEnv
      · have heq : i = k := by omega
        subst heq
        have hgk : (acc.push cenvIn).getD i #[] = cenvIn := by
          rw [array_getD_lt _ #[] (by omega)]
          simp only [← hsz]; exact Array.getElem_push_eq
        rw [hgk]
        refine ⟨fun h => ?_, fun h => by omega⟩
        dsimp only [cenvIn]
        rcases h with rfl | ht
        · simp
        · simp [ht]
    · intro _
      have hgk : (acc.push cenvIn).getD (k + 1 - 1) #[] = cenvIn := by
        rw [Nat.add_sub_cancel, array_getD_lt _ #[] (by omega)]
        simp only [← hsz]; exact Array.getElem_push_eq
      rw [hgk]; simp only [Nat.add_sub_cancel]; rfl
  · next hge =>
    have hk_eq : k = slice.size := by omega
    subst hk_eq
    exact ⟨hsz, hprev⟩
termination_by k => slice.size - k

private theorem computeCmp8Envs_spec (fns : Array FnInfo) (fn : FnInfo) (slice : Array Instr) :
    let cenvs := computeCmp8Envs fns fn slice
    let targets := computeTargets fn.entry.toNat slice
    cenvs.size = slice.size ∧
    ∀ i (hi : i < slice.size),
      let cenvIn := cenvs.getD i #[]
      (i = 0 ∨ targets.getD i false = true → cenvIn = Array.replicate fn.numSlots.toNat none) ∧
      (i + 1 < slice.size →
        cenvs.getD (i + 1) #[] =
          if targets.getD (i + 1) false then Array.replicate fn.numSlots.toNat none
          else cmp8StepEnv fns fn.numSlots.toNat cenvIn (slice[i]'hi)) := by
  exact cmp8EnvLoop_spec fns fn.numSlots.toNat (computeTargets fn.entry.toNat slice) slice 0
    (Nat.zero_le _) (Array.replicate fn.numSlots.toNat none) (Array.mkEmpty slice.size) rfl
    (fun _ hi => by omega) (fun h => by omega)

/-! ## 3. Stage 1 Soundness (`foldAmodeProg_wf`, `foldAmodeProg_closed`, `foldAmodeProg_sound`) -/

/-- Stack invariant for Stage 1: every saved return point has empty `amodeEnv`, `truncEnv`, and
`cmp8Env` (since `.call` is a barrier!) and valid frame/return-slot metadata. -/
private inductive FoldStackOk (P : Prog) : Nat → List AVM.SavedFrame → Prop where
  | nil (rc : Nat) : FoldStackOk P rc []
  | cons {rc : Nat} {sf : AVM.SavedFrame} {rest : List AVM.SavedFrame}
      (cIdx : Nat) (hcIdx : cIdx < P.fns.size) (rk : Nat)
      (hrk : rk < P.fns[cIdx].codeLen.toNat)
      (hpc : sf.pc = P.fns[cIdx].entry.toNat + rk)
      (hrc : sf.retCount = P.fns[cIdx].retCount.toNat)
      (hlen : sf.frame.length = P.fns[cIdx].numSlots.toNat)
      (henv : (computeAmodeEnvs P.fns P.fns[cIdx] (extractSlice P.code P.fns[cIdx])).getD rk #[] =
        Array.replicate P.fns[cIdx].numSlots.toNat none)
      (htenv : (computeTruncEnvs P.fns P.fns[cIdx] (extractSlice P.code P.fns[cIdx])).getD rk #[] =
        Array.replicate P.fns[cIdx].numSlots.toNat none)
      (hcenv : (computeCmp8Envs P.fns P.fns[cIdx] (extractSlice P.code P.fns[cIdx])).getD rk #[] =
        Array.replicate P.fns[cIdx].numSlots.toNat none)
      (hrest : FoldStackOk P sf.retCount rest) :
      FoldStackOk P rc (sf :: rest)

public theorem prog_fn_wf {P : Prog} (hwf : P.wf = true) {idx : Nat} (hidx : idx < P.fns.size) :
    0 < P.fns[idx].codeLen.toNat ∧
    P.fns[idx].entry.toNat + P.fns[idx].codeLen.toNat ≤ P.code.size ∧
    P.fns[idx].arity.toNat ≤ P.fns[idx].numSlots.toNat ∧
    wfRange P.code P.fns P.fns[idx] P.fns[idx].entry.toNat P.fns[idx].codeLen.toNat = true := by
  simp only [Prog.wf, Bool.and_eq_true, Array.all_eq_true'] at hwf
  have hf := hwf.2 P.fns[idx] (Array.getElem_mem hidx)
  simp only [decide_eq_true_eq] at hf
  exact ⟨hf.1.1.1, hf.1.1.2, hf.1.2, hf.2⟩

private theorem prog_fn_last_term {P : Prog} (hcl : P.closed = true) {idx : Nat}
    (hidx : idx < P.fns.size) :
    ∃ ins, P.code[P.fns[idx].entry.toNat + P.fns[idx].codeLen.toNat - 1]? = some ins ∧
      isTerm ins = true := by
  simp only [Prog.closed, Array.all_eq_true', FnInfo.closed] at hcl
  have h := hcl P.fns[idx] (Array.getElem_mem hidx)
  cases hc : P.code[P.fns[idx].entry.toNat + P.fns[idx].codeLen.toNat - 1]? with
  | none => rw [hc] at h; cases h
  | some ins =>
    rw [hc] at h
    exact ⟨ins, rfl, by rw [isTerm_eq_isTerminator]; exact h⟩

private theorem checkFoldProg_step {P P' : Prog}
    (hwf : P.wf = true) (hcl : P.closed = true) (hfold : checkFoldProg P P' = true)
    (hfsb_eq : P'.fnStackBytes = P.fnStackBytes) (hspi_eq : P'.spInit = P.spInit)
    {s : AVM.State} {idx : Nat} (hidx : idx < P.fns.size) {k : Nat}
    (hk : k < P.fns[idx].codeLen.toNat) (hpc : s.pc = P.fns[idx].entry.toNat + k)
    (hrc : s.retCount = P.fns[idx].retCount.toNat)
    (hev : EnvValid P.fns[idx].numSlots.toNat
      ((computeAmodeEnvs P.fns P.fns[idx] (extractSlice P.code P.fns[idx])).getD k #[]) s.frame)
    (htev : TruncEnvValid P.fns[idx].numSlots.toNat
      ((computeTruncEnvs P.fns P.fns[idx] (extractSlice P.code P.fns[idx])).getD k #[]) s.frame)
    (hcev : Cmp8EnvValid P.fns[idx].numSlots.toNat
      ((computeCmp8Envs P.fns P.fns[idx] (extractSlice P.code P.fns[idx])).getD k #[]) s.frame)
    (hstk : FoldStackOk P s.retCount s.stk) :
    AVM.step P' s = AVM.step P s ∧
    ∀ s₁, AVM.step P s = .next s₁ →
      ∃ (idx1 : Nat) (hidx1 : idx1 < P.fns.size) (k1 : Nat),
        k1 < P.fns[idx1].codeLen.toNat ∧
        s₁.pc = P.fns[idx1].entry.toNat + k1 ∧
        s₁.retCount = P.fns[idx1].retCount.toNat ∧
        EnvValid P.fns[idx1].numSlots.toNat
          ((computeAmodeEnvs P.fns P.fns[idx1] (extractSlice P.code P.fns[idx1])).getD k1 #[])
          s₁.frame ∧
        TruncEnvValid P.fns[idx1].numSlots.toNat
          ((computeTruncEnvs P.fns P.fns[idx1] (extractSlice P.code P.fns[idx1])).getD k1 #[])
          s₁.frame ∧
        Cmp8EnvValid P.fns[idx1].numSlots.toNat
          ((computeCmp8Envs P.fns P.fns[idx1] (extractSlice P.code P.fns[idx1])).getD k1 #[])
          s₁.frame ∧
        FoldStackOk P s₁.retCount s₁.stk := by
  unfold checkFoldProg at hfold
  simp only [Bool.and_eq_true, beq_iff_eq] at hfold
  obtain ⟨⟨⟨⟨hfns_eq, _⟩, hct_eq⟩, hcsz_eq⟩, hall⟩ := hfold
  have hchkSlice := (allBelow_iff P.fns.size _).mp hall idx hidx
  rw [Array.getElem?_eq_getElem hidx] at hchkSlice
  dsimp only [checkFoldSlice] at hchkSlice
  simp only [Bool.and_eq_true, beq_iff_eq] at hchkSlice
  obtain ⟨hsz_eq, hall_k⟩ := hchkSlice
  have ⟨hpos, hbound, _, hwfr⟩ := prog_fn_wf hwf hidx
  have ⟨ins, hcode, hins_wf⟩ :=
    wfRange_get P.fns[idx].entry.toNat P.fns[idx].codeLen.toNat k hwfr hk
  have hslice_sz : (extractSlice P.code P.fns[idx]).size = P.fns[idx].codeLen.toNat :=
    extractSlice_size P.code P.fns[idx]
  have hslice_get : (extractSlice P.code P.fns[idx]).getD k .trap = ins := by
    rw [array_getD_lt _ Instr.trap (by omega), extractSlice_get hk]
    have hlt_c : P.fns[idx].entry.toNat + k < P.code.size := by omega
    rw [array_getD_lt _ Instr.trap hlt_c]
    have := Array.getElem?_eq_getElem hlt_c
    rw [this] at hcode; exact Option.some.inj hcode
  have hlt_c' : P.fns[idx].entry.toNat + k < P'.code.size := by omega
  let ins' := P'.code[P.fns[idx].entry.toNat + k]'hlt_c'
  have hcode' : P'.code[P.fns[idx].entry.toNat + k]? = some ins' := Array.getElem?_eq_getElem hlt_c'
  have hslice'_get : (extractSlice P'.code P.fns[idx]).getD k .trap = ins' := by
    rw [array_getD_lt _ Instr.trap (by rw [extractSlice_size]; exact hk),
      extractSlice_get hk, array_getD_lt _ Instr.trap hlt_c']
  have hk_ok := (allBelow_iff (extractSlice P.code P.fns[idx]).size _).mp hall_k k (by omega)
  rw [hslice_get, hslice'_get] at hk_ok
  have hstep_eq : AVM.step P' s = AVM.step P s := by
    unfold AVM.step
    rw [hpc, hcode', hcode]
    exact checkFoldInstrAt_dstep hfns_eq hct_eq hfsb_eq hspi_eq hev htev hcev hk_ok
  refine ⟨hstep_eq, fun s₁ hs₁ => ?_⟩
  unfold AVM.step at hs₁
  rw [hpc, hcode] at hs₁
  have ⟨henvs_sz, henvs_step⟩ :=
    computeAmodeEnvs_spec P.fns P.fns[idx] (extractSlice P.code P.fns[idx])
  have ⟨htenvs_sz, htenvs_step⟩ :=
    computeTruncEnvs_spec P.fns P.fns[idx] (extractSlice P.code P.fns[idx])
  have ⟨hcenvs_sz, hcenvs_step⟩ :=
    computeCmp8Envs_spec P.fns P.fns[idx] (extractSlice P.code P.fns[idx])
  by_cases hbar : isAmodeBarrier ins = false
  · have ⟨hlen1, hpc1, hstk1, hrc1, _⟩ := descr_nonBarrier_frame_pres hbar hs₁
    have hnt : isTerm ins = false := by cases ins <;> first | rfl | exact Bool.noConfusion hbar
    have hk1 : k + 1 < P.fns[idx].codeLen.toNat := by
      rcases Nat.lt_or_ge (k + 1) P.fns[idx].codeLen.toNat with hlt | hge
      · exact hlt
      · exfalso
        obtain ⟨insL, hcodeL, htermL⟩ := prog_fn_last_term hcl hidx
        rw [show P.fns[idx].entry.toNat + P.fns[idx].codeLen.toNat - 1 =
          P.fns[idx].entry.toNat + k by omega] at hcodeL
        have : ins = insL := Option.some.inj (hcode.symm.trans hcodeL)
        rw [this, htermL] at hnt; cases hnt
    have hgk : (extractSlice P.code P.fns[idx])[k]'(by omega) = ins := by
      rw [← array_getD_lt _ Instr.trap (by omega)]; exact hslice_get
    have hstepEnv := (henvs_step k (by omega)).2 (by omega)
    have hnextEnv :
        (computeAmodeEnvs P.fns P.fns[idx] (extractSlice P.code P.fns[idx])).getD (k + 1) #[] =
        if (computeTargets P.fns[idx].entry.toNat
            (extractSlice P.code P.fns[idx])).getD (k + 1) false
        then Array.replicate P.fns[idx].numSlots.toNat none
        else amodeStepEnv P.fns P.fns[idx].numSlots.toNat
          ((computeAmodeEnvs P.fns P.fns[idx]
            (extractSlice P.code P.fns[idx])).getD k #[]) ins := by
      rw [hstepEnv, hgk]
    have hstepTenv := (htenvs_step k (by omega)).2 (by omega)
    have hnextTenv :
        (computeTruncEnvs P.fns P.fns[idx] (extractSlice P.code P.fns[idx])).getD (k + 1) #[] =
        if (computeTargets P.fns[idx].entry.toNat
            (extractSlice P.code P.fns[idx])).getD (k + 1) false
        then Array.replicate P.fns[idx].numSlots.toNat none
        else truncStepEnv P.fns P.fns[idx].numSlots.toNat
          ((computeTruncEnvs P.fns P.fns[idx]
            (extractSlice P.code P.fns[idx])).getD k #[]) ins := by
      rw [hstepTenv, hgk]
    have hstepCenv := (hcenvs_step k (by omega)).2 (by omega)
    have hnextCenv :
        (computeCmp8Envs P.fns P.fns[idx] (extractSlice P.code P.fns[idx])).getD (k + 1) #[] =
        if (computeTargets P.fns[idx].entry.toNat
            (extractSlice P.code P.fns[idx])).getD (k + 1) false
        then Array.replicate P.fns[idx].numSlots.toNat none
        else cmp8StepEnv P.fns P.fns[idx].numSlots.toNat
          ((computeCmp8Envs P.fns P.fns[idx]
            (extractSlice P.code P.fns[idx])).getD k #[]) ins := by
      rw [hstepCenv, hgk]
    refine ⟨idx, hidx, k + 1, hk1, by omega, hrc1.trans hrc, ?_, ?_, ?_, hrc1 ▸ hstk1 ▸ hstk⟩
    · rw [hnextEnv]
      split
      · exact envValid_empty (hlen1.trans hev.2.1)
      · exact amodeStepEnv_valid hev hbar hs₁
    · rw [hnextTenv]
      split
      · exact truncEnvValid_empty (hlen1.trans htev.2.1)
      · exact truncStepEnv_valid htev hbar hs₁
    · rw [hnextCenv]
      split
      · exact cmp8EnvValid_empty (hlen1.trans hcev.2.1)
      · exact cmp8StepEnv_valid hcev hbar hs₁
  · have hbarT : isAmodeBarrier ins = true := by cases h : isAmodeBarrier ins <;> simp_all
    have hgk : (extractSlice P.code P.fns[idx])[k]'(by omega) = ins := by
      rw [← array_getD_lt _ Instr.trap (by omega)]; exact hslice_get
    have hnext_empty : ∀ (k' : Nat) (hk' : k' < P.fns[idx].codeLen.toNat),
        (k' = 0 ∨
         (computeTargets P.fns[idx].entry.toNat
           (extractSlice P.code P.fns[idx])).getD k' false = true ∨
          k' = k + 1) →
        (computeAmodeEnvs P.fns P.fns[idx] (extractSlice P.code P.fns[idx])).getD k' #[] =
          Array.replicate P.fns[idx].numSlots.toNat none := by
      intro k' hk' hor
      rcases hor with rfl | ht | rfl
      · exact (henvs_step 0 (by omega)).1 (Or.inl rfl)
      · exact (henvs_step k' (by omega)).1 (Or.inr ht)
      · have hst := (henvs_step k (by omega)).2 (by omega)
        rw [hst, hgk, amodeStepEnv_barrier hbarT]
        split <;> rfl
    have hnext_tempty : ∀ (k' : Nat) (hk' : k' < P.fns[idx].codeLen.toNat),
        (k' = 0 ∨
         (computeTargets P.fns[idx].entry.toNat
           (extractSlice P.code P.fns[idx])).getD k' false = true ∨
          k' = k + 1) →
        (computeTruncEnvs P.fns P.fns[idx] (extractSlice P.code P.fns[idx])).getD k' #[] =
          Array.replicate P.fns[idx].numSlots.toNat none := by
      intro k' hk' hor
      rcases hor with rfl | ht | rfl
      · exact (htenvs_step 0 (by omega)).1 (Or.inl rfl)
      · exact (htenvs_step k' (by omega)).1 (Or.inr ht)
      · have hst := (htenvs_step k (by omega)).2 (by omega)
        rw [hst, hgk, truncStepEnv_barrier hbarT]
        split <;> rfl
    have hnext_cempty : ∀ (k' : Nat) (hk' : k' < P.fns[idx].codeLen.toNat),
        (k' = 0 ∨
         (computeTargets P.fns[idx].entry.toNat
           (extractSlice P.code P.fns[idx])).getD k' false = true ∨
          k' = k + 1) →
        (computeCmp8Envs P.fns P.fns[idx] (extractSlice P.code P.fns[idx])).getD k' #[] =
          Array.replicate P.fns[idx].numSlots.toNat none := by
      intro k' hk' hor
      rcases hor with rfl | ht | rfl
      · exact (hcenvs_step 0 (by omega)).1 (Or.inl rfl)
      · exact (hcenvs_step k' (by omega)).1 (Or.inr ht)
      · have hst := (hcenvs_step k (by omega)).2 (by omega)
        rw [hst, hgk, cmp8StepEnv_barrier hbarT]
        split <;> rfl
    have hbr_helper : ∀ (tgt : UInt32) (htgt : instrTgt? ins = some tgt),
        P.fns[idx].entry.toNat ≤ tgt.toNat ∧
        tgt.toNat - P.fns[idx].entry.toNat < P.fns[idx].codeLen.toNat ∧
        (computeTargets P.fns[idx].entry.toNat (extractSlice P.code P.fns[idx])).getD
          (tgt.toNat - P.fns[idx].entry.toNat) false = true := by
      intro tgt htgt
      have hrange := jmpTgtLocal?_wf hins_wf htgt
      have hlt' : tgt.toNat - P.fns[idx].entry.toNat < (extractSlice P.code P.fns[idx]).size := by
        omega
      have hhit := computeTargets_hit P.fns[idx].entry.toNat (extractSlice P.code P.fns[idx]) k
        (by omega) tgt (by rw [hgk]; exact htgt) hlt'
      exact ⟨hrange.1, by omega, hhit⟩
    have hft_lt : isTerm ins = false → k + 1 < P.fns[idx].codeLen.toNat := by
      intro hnt
      rcases Nat.lt_or_ge (k + 1) P.fns[idx].codeLen.toNat with hlt | hge
      · exact hlt
      · exfalso
        obtain ⟨insL, hcodeL, htermL⟩ := prog_fn_last_term hcl hidx
        rw [show P.fns[idx].entry.toNat + P.fns[idx].codeLen.toNat - 1 =
          P.fns[idx].entry.toNat + k by omega] at hcodeL
        have : ins = insL := Option.some.inj (hcode.symm.trans hcodeL)
        rw [this, htermL] at hnt; cases hnt
    have brIte : ∀ (cond : Prop) [Decidable cond] (tgt : UInt32) (f' : List UInt64),
        f'.length = P.fns[idx].numSlots.toNat →
        instrTgt? ins = some tgt → isTerm ins = false →
        AVM.StepResult.next
          { s with pc := if cond then tgt.toNat else s.pc + 1, frame := f' } = .next s₁ →
        ∃ (idx1 : Nat) (hidx1 : idx1 < P.fns.size) (k1 : Nat),
          k1 < P.fns[idx1].codeLen.toNat ∧
          s₁.pc = P.fns[idx1].entry.toNat + k1 ∧
          s₁.retCount = P.fns[idx1].retCount.toNat ∧
          EnvValid P.fns[idx1].numSlots.toNat
            ((computeAmodeEnvs P.fns P.fns[idx1] (extractSlice P.code P.fns[idx1])).getD k1 #[])
            s₁.frame ∧
          TruncEnvValid P.fns[idx1].numSlots.toNat
            ((computeTruncEnvs P.fns P.fns[idx1] (extractSlice P.code P.fns[idx1])).getD k1 #[])
            s₁.frame ∧
          Cmp8EnvValid P.fns[idx1].numSlots.toNat
            ((computeCmp8Envs P.fns P.fns[idx1] (extractSlice P.code P.fns[idx1])).getD k1 #[])
            s₁.frame ∧
          FoldStackOk P s₁.retCount s₁.stk := by
      intro cond _ tgt f' hflen htgt hnt hif
      cases hif
      obtain ⟨hle, hlt', hhit⟩ := hbr_helper tgt htgt
      by_cases hc : cond
      · refine ⟨idx, hidx, tgt.toNat - P.fns[idx].entry.toNat, hlt', ?_, hrc, ?_, ?_, ?_, hstk⟩
        · dsimp only; simp only [hc, ↓reduceIte]; omega
        · rw [hnext_empty _ hlt' (Or.inr (Or.inl hhit))]; exact envValid_empty hflen
        · rw [hnext_tempty _ hlt' (Or.inr (Or.inl hhit))]; exact truncEnvValid_empty hflen
        · rw [hnext_cempty _ hlt' (Or.inr (Or.inl hhit))]; exact cmp8EnvValid_empty hflen
      · have hk1 := hft_lt hnt
        refine ⟨idx, hidx, k + 1, hk1, ?_, hrc, ?_, ?_, ?_, hstk⟩
        · dsimp only; simp only [hc, ↓reduceIte]; rw [hpc]; omega
        · rw [hnext_empty _ hk1 (Or.inr (Or.inr rfl))]; exact envValid_empty hflen
        · rw [hnext_tempty _ hk1 (Or.inr (Or.inr rfl))]; exact truncEnvValid_empty hflen
        · rw [hnext_cempty _ hk1 (Or.inr (Or.inr rfl))]; exact cmp8EnvValid_empty hflen
    cases ins <;> first | exact Bool.noConfusion hbarT | skip
    case trap => cases hs₁
    case jmp tgt =>
      dsimp only [Instr.sem, AVM.dstep] at hs₁; cases hs₁
      obtain ⟨hle, hlt', hhit⟩ := hbr_helper tgt rfl
      refine ⟨idx, hidx, tgt.toNat - P.fns[idx].entry.toNat, hlt',
        by dsimp only; omega, hrc, ?_, ?_, ?_, hstk⟩
      · rw [hnext_empty _ hlt' (Or.inr (Or.inl hhit))]; exact envValid_empty hev.2.1
      · rw [hnext_tempty _ hlt' (Or.inr (Or.inl hhit))]; exact truncEnvValid_empty htev.2.1
      · rw [hnext_cempty _ hlt' (Or.inr (Or.inl hhit))]; exact cmp8EnvValid_empty hcev.2.1
    case jnz c tgt =>
      dsimp only [Instr.sem, AVM.dstep] at hs₁
      exact brIte _ tgt s.frame hev.2.1 rfl rfl hs₁
    case jeq a b tgt | jne a b tgt | jult a b tgt | juge a b tgt
       | jeqI a imm tgt | jneI a imm tgt | jtst a imm tgt | jntst a imm tgt
       | jsgt8 a tgt | jslt8 a tgt =>
      dsimp only [Instr.sem, AVM.dstep] at hs₁
      exact brIte _ tgt s.frame hev.2.1 rfl rfl hs₁
    case jvgt b i tgt | jvge b i tgt =>
      dsimp only [Instr.sem, AVM.dstep] at hs₁
      cases hm : AVM.memLoad s.mem 1 false
          (AVM.frameGet s.frame b + AVM.frameGet s.frame i) 0xff with
      | none => rw [hm] at hs₁; cases hs₁
      | some v => rw [hm] at hs₁; exact brIte _ tgt s.frame hev.2.1 rfl rfl hs₁
    case incjlt i lim tgt =>
      dsimp only [Instr.sem, AVM.dstep] at hs₁
      exact brIte _ tgt _ (by simpa [AVM.frameSet] using hev.2.1) rfl rfl hs₁
    case call fnIdx ab rb =>
      dsimp only [Instr.sem, AVM.dstep] at hs₁
      cases hcf : P.fns[fnIdx.toNat]? with
      | none => rw [hcf] at hs₁; cases hs₁
      | some callee =>
        rw [hcf] at hs₁; cases hs₁
        have hcIdx : fnIdx.toNat < P.fns.size := (Array.getElem?_eq_some_iff.mp hcf).1
        have hcal_eq : P.fns[fnIdx.toNat]'hcIdx = callee := (Array.getElem?_eq_some_iff.mp hcf).2
        have ⟨hcPos, _, hcAr, _⟩ := prog_fn_wf hwf hcIdx
        have hk1 := hft_lt rfl
        have hs0 := computeAmodeEnvs_spec P.fns P.fns[fnIdx.toNat]
          (extractSlice P.code P.fns[fnIdx.toNat])
        have hts0 := computeTruncEnvs_spec P.fns P.fns[fnIdx.toNat]
          (extractSlice P.code P.fns[fnIdx.toNat])
        have hcs0 := computeCmp8Envs_spec P.fns P.fns[fnIdx.toNat]
          (extractSlice P.code P.fns[fnIdx.toNat])
        have henv0 : (computeAmodeEnvs P.fns P.fns[fnIdx.toNat]
            (extractSlice P.code P.fns[fnIdx.toNat])).getD 0 #[] =
            Array.replicate P.fns[fnIdx.toNat].numSlots.toNat none :=
          (hs0.2 0 (by rw [extractSlice_size]; exact hcPos)).1 (Or.inl rfl)
        have htenv0 : (computeTruncEnvs P.fns P.fns[fnIdx.toNat]
            (extractSlice P.code P.fns[fnIdx.toNat])).getD 0 #[] =
            Array.replicate P.fns[fnIdx.toNat].numSlots.toNat none :=
          (hts0.2 0 (by rw [extractSlice_size]; exact hcPos)).1 (Or.inl rfl)
        have hcenv0 : (computeCmp8Envs P.fns P.fns[fnIdx.toNat]
            (extractSlice P.code P.fns[fnIdx.toNat])).getD 0 #[] =
            Array.replicate P.fns[fnIdx.toNat].numSlots.toNat none :=
          (hcs0.2 0 (by rw [extractSlice_size]; exact hcPos)).1 (Or.inl rfl)
        have hinitLen : (AVM.initFrame callee.numSlots.toNat
            (AVM.readSlice s.frame ab.toNat callee.arity.toNat)).length =
            callee.numSlots.toNat := by
          unfold AVM.initFrame
          rw [List.length_append, List.length_take, readSlice_length, List.length_replicate]
          have : callee.arity.toNat ≤ callee.numSlots.toNat := hcal_eq ▸ hcAr
          omega
        refine ⟨fnIdx.toNat, hcIdx, 0, hcPos, by dsimp only; rw [hcal_eq]; omega,
          by dsimp only; rw [hcal_eq], ?_, ?_, ?_, ?_⟩
        · rw [henv0]; exact envValid_empty (hcal_eq ▸ hinitLen)
        · rw [htenv0]; exact truncEnvValid_empty (hcal_eq ▸ hinitLen)
        · rw [hcenv0]; exact cmp8EnvValid_empty (hcal_eq ▸ hinitLen)
        · exact .cons idx hidx (k + 1) hk1 (by dsimp only; rw [hpc]; omega) hrc hev.2.1
            (hnext_empty (k + 1) hk1 (Or.inr (Or.inr rfl)))
            (hnext_tempty (k + 1) hk1 (Or.inr (Or.inr rfl)))
            (hnext_cempty (k + 1) hk1 (Or.inr (Or.inr rfl))) hstk
    case callTable tblIdx idxSlot ab rb arity retCount =>
      dsimp only [Instr.sem, AVM.dstep] at hs₁
      by_cases hv32 : (AVM.frameGet s.frame idxSlot).toNat < 2 ^ 32
      · simp only [hv32, ↓reduceIte] at hs₁
        cases htbl : P.callTables[tblIdx.toNat]? with
        | none => rw [htbl] at hs₁; cases hs₁
        | some tbl =>
          rw [htbl] at hs₁; dsimp only at hs₁
          cases hfnI : tbl[(AVM.frameGet s.frame idxSlot).toNat]? with
          | none => rw [hfnI] at hs₁; cases hs₁
          | some fnIdx =>
            rw [hfnI] at hs₁; dsimp only at hs₁
            cases hcf : P.fns[fnIdx.toNat]? with
            | none => rw [hcf] at hs₁; cases hs₁
            | some callee =>
              rw [hcf] at hs₁; dsimp only at hs₁
              by_cases hsig : (callee.arity == arity && callee.retCount == retCount) = true
              · simp only [hsig, ↓reduceIte] at hs₁
                cases hs₁
                have hcIdx : fnIdx.toNat < P.fns.size := (Array.getElem?_eq_some_iff.mp hcf).1
                have hcal_eq : P.fns[fnIdx.toNat]'hcIdx = callee :=
                  (Array.getElem?_eq_some_iff.mp hcf).2
                have ⟨hcPos, _, hcAr, _⟩ := prog_fn_wf hwf hcIdx
                have hk1 := hft_lt rfl
                have hs0 := computeAmodeEnvs_spec P.fns P.fns[fnIdx.toNat]
                  (extractSlice P.code P.fns[fnIdx.toNat])
                have hts0 := computeTruncEnvs_spec P.fns P.fns[fnIdx.toNat]
                  (extractSlice P.code P.fns[fnIdx.toNat])
                have hcs0 := computeCmp8Envs_spec P.fns P.fns[fnIdx.toNat]
                  (extractSlice P.code P.fns[fnIdx.toNat])
                have henv0 : (computeAmodeEnvs P.fns P.fns[fnIdx.toNat]
                    (extractSlice P.code P.fns[fnIdx.toNat])).getD 0 #[] =
                    Array.replicate P.fns[fnIdx.toNat].numSlots.toNat none :=
                  (hs0.2 0 (by rw [extractSlice_size]; exact hcPos)).1 (Or.inl rfl)
                have htenv0 : (computeTruncEnvs P.fns P.fns[fnIdx.toNat]
                    (extractSlice P.code P.fns[fnIdx.toNat])).getD 0 #[] =
                    Array.replicate P.fns[fnIdx.toNat].numSlots.toNat none :=
                  (hts0.2 0 (by rw [extractSlice_size]; exact hcPos)).1 (Or.inl rfl)
                have hcenv0 : (computeCmp8Envs P.fns P.fns[fnIdx.toNat]
                    (extractSlice P.code P.fns[fnIdx.toNat])).getD 0 #[] =
                    Array.replicate P.fns[fnIdx.toNat].numSlots.toNat none :=
                  (hcs0.2 0 (by rw [extractSlice_size]; exact hcPos)).1 (Or.inl rfl)
                have hinitLen : (AVM.initFrame callee.numSlots.toNat
                    (AVM.readSlice s.frame ab.toNat callee.arity.toNat)).length =
                    callee.numSlots.toNat := by
                  unfold AVM.initFrame
                  rw [List.length_append, List.length_take, readSlice_length, List.length_replicate]
                  have : callee.arity.toNat ≤ callee.numSlots.toNat := hcal_eq ▸ hcAr
                  omega
                refine ⟨fnIdx.toNat, hcIdx, 0, hcPos, by dsimp only; rw [hcal_eq]; omega,
                  by dsimp only; rw [hcal_eq], ?_, ?_, ?_, ?_⟩
                · rw [henv0]; exact envValid_empty (hcal_eq ▸ hinitLen)
                · rw [htenv0]; exact truncEnvValid_empty (hcal_eq ▸ hinitLen)
                · rw [hcenv0]; exact cmp8EnvValid_empty (hcal_eq ▸ hinitLen)
                · exact .cons idx hidx (k + 1) hk1 (by dsimp only; rw [hpc]; omega) hrc hev.2.1
                    (hnext_empty (k + 1) hk1 (Or.inr (Or.inr rfl)))
                    (hnext_tempty (k + 1) hk1 (Or.inr (Or.inr rfl)))
                    (hnext_cempty (k + 1) hk1 (Or.inr (Or.inr rfl))) hstk
              · simp only [hsig] at hs₁; cases hs₁
      · simp only [hv32, ↓reduceIte] at hs₁; cases hs₁
    case ret resBase =>
      dsimp only [Instr.sem, AVM.dstep] at hs₁
      generalize hstk_eq : s.stk = stk0 at hs₁ hstk
      cases hstk with
      | nil => cases hs₁
      | cons cIdx hcIdx rk hrk hpcC hrcC hlenC henvC htenvC hcenvC hrest =>
        cases hs₁
        refine ⟨cIdx, hcIdx, rk, hrk, hpcC, hrcC, ?_, ?_, ?_, hrest⟩
        · rw [henvC]; exact envValid_empty (by rw [writeSlice_length]; exact hlenC)
        · rw [htenvC]; exact truncEnvValid_empty (by rw [writeSlice_length]; exact hlenC)
        · rw [hcenvC]; exact cmp8EnvValid_empty (by rw [writeSlice_length]; exact hlenC)

private theorem checkFoldProg_run_eq {P P' : Prog}
    (hwf : P.wf = true) (hcl : P.closed = true) (hfold : checkFoldProg P P' = true)
    (hfsb_eq : P'.fnStackBytes = P.fnStackBytes) (hspi_eq : P'.spInit = P.spInit) :
    ∀ n (s : AVM.State) (idx : Nat) (hidx : idx < P.fns.size) (k : Nat),
      k < P.fns[idx].codeLen.toNat → s.pc = P.fns[idx].entry.toNat + k →
      s.retCount = P.fns[idx].retCount.toNat →
      EnvValid P.fns[idx].numSlots.toNat
        ((computeAmodeEnvs P.fns P.fns[idx] (extractSlice P.code P.fns[idx])).getD k #[]) s.frame →
      TruncEnvValid P.fns[idx].numSlots.toNat
        ((computeTruncEnvs P.fns P.fns[idx] (extractSlice P.code P.fns[idx])).getD k #[]) s.frame →
      Cmp8EnvValid P.fns[idx].numSlots.toNat
        ((computeCmp8Envs P.fns P.fns[idx] (extractSlice P.code P.fns[idx])).getD k #[]) s.frame →
      FoldStackOk P s.retCount s.stk →
      AVM.run P' n s = AVM.run P n s := by
  intro n
  induction n with
  | zero => intro _ _ _ _ _ _ _ _ _ _ _; rfl
  | succ m ih =>
    intro s idx hidx k hk hpc hrc hev htev hcev hstk
    obtain ⟨hstep_eq, hnext⟩ :=
      checkFoldProg_step hwf hcl hfold hfsb_eq hspi_eq hidx hk hpc hrc hev htev hcev hstk
    dsimp only [AVM.run]
    rw [hstep_eq]
    cases hs : AVM.step P s with
    | done rs mem' => rfl
    | trap => rfl
    | next s₁ =>
      obtain ⟨idx1, hidx1, k1, hk1, hpc1, hrc1, hev1, htev1, hcev1, hstk1⟩ := hnext s₁ hs
      exact ih s₁ idx1 hidx1 k1 hk1 hpc1 hrc1 hev1 htev1 hcev1 hstk1

private theorem foldAmodeProg_cases (P : Prog) (prot : Array (Array Bool)) (wholeFn : Array Bool) :
    foldAmodeProg P prot wholeFn = P ∨
    ∃ c', foldAmodeProg P prot wholeFn = { P with code := c' } ∧
      P.wf = true ∧ P.closed = true ∧
      checkFoldProg P { P with code := c' } = true ∧
      ({ P with code := c' } : Prog).wf = true ∧
      ({ P with code := c' } : Prog).closed = true := by
  unfold foldAmodeProg
  split
  · exact Or.inl rfl
  · next hg =>
    have hwf : P.wf = true := by
      simp only [Bool.or_eq_true, Bool.not_eq_true', not_or, Bool.not_eq_false] at hg
      exact hg.1.1
    have hcl : P.closed = true := by
      simp only [Bool.or_eq_true, Bool.not_eq_true', not_or, Bool.not_eq_false] at hg
      rw [← progClosed_eq_closed]; exact hg.1.2
    generalize (Id.run do
      let mut c := P.code
      let mut anyChg := false
      for i in [:P.fns.size] do
        if !(wholeFn.getD i false) then
          let fn := P.fns[i]!
          let slice := extractSlice P.code fn
          let (folded, chg) := foldAmodeSliceRaw P.fns fn slice (prot.getD i #[])
          if chg && checkFoldSlice P.fns fn slice folded then
            let e := fn.entry.toNat
            if e + folded.size ≤ c.size then
              for k in [:folded.size] do
                c := c.setIfInBounds (e + k) (folded.getD k .trap)
              anyChg := true
      return (c, anyChg)) = res
    rcases res with ⟨c', anyF⟩
    dsimp only
    split
    · exact Or.inl rfl
    · split
      · next hchk =>
        simp only [Bool.and_eq_true] at hchk
        exact Or.inr ⟨c', rfl, hwf, hcl, hchk.1.1, hchk.1.2,
          by rw [← progClosed_eq_closed]; exact hchk.2⟩
      · exact Or.inl rfl

public theorem foldAmodeProg_wf (P : Prog) (prot : Array (Array Bool)) (wholeFn : Array Bool)
    (hwf : P.wf = true) : (foldAmodeProg P prot wholeFn).wf = true := by
  rcases foldAmodeProg_cases P prot wholeFn with h | ⟨_, heq, _, _, _, hwf', _⟩
  · rw [h]; exact hwf
  · rw [heq]; exact hwf'

public theorem foldAmodeProg_closed (P : Prog) (prot : Array (Array Bool)) (wholeFn : Array Bool)
    (hc : P.closed = true) : (foldAmodeProg P prot wholeFn).closed = true := by
  rcases foldAmodeProg_cases P prot wholeFn with h | ⟨_, heq, _, _, _, _, hc'⟩
  · rw [h]; exact hc
  · rw [heq]; exact hc'

public theorem foldAmodeProg_fn_spec (P : Prog) (prot : Array (Array Bool)) (wholeFn : Array Bool)
    (name : String) {idx : Nat} {fn : FnInfo}
    (hfind : P.findFn name = some idx) (hfn : P.fns[idx]? = some fn) :
    let fn' := (foldAmodeProg P prot wholeFn).fns[idx]?.getD default
    (foldAmodeProg P prot wholeFn).findFn name = some idx ∧
    (foldAmodeProg P prot wholeFn).fns[idx]? = some fn' ∧
    fn'.arity = fn.arity ∧ fn'.retCount = fn.retCount ∧ fn'.numSlots = fn.numSlots := by
  dsimp only
  rcases foldAmodeProg_cases P prot wholeFn with h | ⟨c', heq, _⟩
  · rw [h]; simp [hfind, hfn]
  · rw [heq]; simp [Prog.findFn] at hfind ⊢; simp [hfind, hfn]

public theorem foldAmodeProg_sound {P : Prog} {prot : Array (Array Bool)} {wholeFn : Array Bool}
    {fn : String} {args : List UInt64} {m m' : Mem 64} {n : Nat} {rs : List UInt64}
    (_hwf : P.wf = true)
    (hrun : AVM.run P n (AVM.init P fn args m) = .done rs m') :
    ∃ n', AVM.run (foldAmodeProg P prot wholeFn) n'
      (AVM.init (foldAmodeProg P prot wholeFn) fn args m) = .done rs m' := by
  rcases foldAmodeProg_cases P prot wholeFn with h | ⟨code', heq, hwf, hcl, hfp, _, _⟩
  · rw [h]; exact ⟨n, hrun⟩
  · rw [heq]
    cases hfind : P.findFn fn with
    | none => exact False.elim (run_of_init_none_false fn args m m' n rs hfind hrun)
    | some idx =>
      have hcsz : code'.size = P.code.size := by
        unfold checkFoldProg at hfp
        simp only [Bool.and_eq_true, beq_iff_eq] at hfp; exact hfp.1.2
      have hinit_eq : AVM.init { P with code := code' } fn args m = AVM.init P fn args m := by
        unfold AVM.init Prog.findFn; simp only [hcsz]
      rw [hinit_eq]
      unfold AVM.init at hrun ⊢
      rw [hfind] at hrun ⊢
      dsimp only at hrun ⊢
      cases hfn : P.fns[idx]? with
      | none =>
        rw [hfn] at hrun
        cases n with
        | zero => cases hrun
        | succ _ =>
          dsimp only [AVM.run, AVM.step] at hrun
          rw [Array.getElem?_eq_none (Nat.le_refl _)] at hrun
          cases hrun
      | some info =>
        have hidx : idx < P.fns.size := (Array.getElem?_eq_some_iff.mp hfn).1
        have hinfo_eq : P.fns[idx]'hidx = info := (Array.getElem?_eq_some_iff.mp hfn).2
        have ⟨hpos, _, _, _⟩ := prog_fn_wf hwf hidx
        have hinitLen : (AVM.initFrame info.numSlots.toNat args).length =
            info.numSlots.toNat := by
          unfold AVM.initFrame; simp [List.length_take]; omega
        have hs0 := computeAmodeEnvs_spec P.fns P.fns[idx] (extractSlice P.code P.fns[idx])
        have hts0 := computeTruncEnvs_spec P.fns P.fns[idx] (extractSlice P.code P.fns[idx])
        have hcs0 := computeCmp8Envs_spec P.fns P.fns[idx] (extractSlice P.code P.fns[idx])
        have henv0 : (computeAmodeEnvs P.fns P.fns[idx]
            (extractSlice P.code P.fns[idx])).getD 0 #[] =
            Array.replicate P.fns[idx].numSlots.toNat none :=
          (hs0.2 0 (by rw [extractSlice_size]; exact hpos)).1 (Or.inl rfl)
        have htenv0 : (computeTruncEnvs P.fns P.fns[idx]
            (extractSlice P.code P.fns[idx])).getD 0 #[] =
            Array.replicate P.fns[idx].numSlots.toNat none :=
          (hts0.2 0 (by rw [extractSlice_size]; exact hpos)).1 (Or.inl rfl)
        have hcenv0 : (computeCmp8Envs P.fns P.fns[idx]
            (extractSlice P.code P.fns[idx])).getD 0 #[] =
            Array.replicate P.fns[idx].numSlots.toNat none :=
          (hcs0.2 0 (by rw [extractSlice_size]; exact hpos)).1 (Or.inl rfl)
        rw [hfn] at hrun
        dsimp only at hrun ⊢
        refine ⟨n, ?_⟩
        rw [checkFoldProg_run_eq hwf hcl hfp rfl rfl n _ idx hidx 0 hpos
          (by dsimp only; rw [hinfo_eq]; omega) (by dsimp only; rw [hinfo_eq])
          (by rw [henv0]; exact envValid_empty (hinfo_eq ▸ hinitLen))
          (by rw [htenv0]; exact truncEnvValid_empty (hinfo_eq ▸ hinitLen))
          (by rw [hcenv0]; exact cmp8EnvValid_empty (hinfo_eq ▸ hinitLen)) (.nil _)]
        exact hrun

/-! ## 4. Stage-2 `JS8-NORM` Self-Pair & Target Helper Lemmas -/

/-- Map any branch/jump target in `d : Descr` through `f : UInt32 → UInt32`. -/
public abbrev amodeDescrMapTgt (f : UInt32 → UInt32) : Descr → Descr
  | .br oc tgt => .br oc (f tgt)
  | .brc p a b tgt => .brc p a b (f tgt)
  | .brcI p a imm tgt => .brcI p a imm (f tgt)
  | .brv p b i tgt => .brv p b i (f tgt)
  | .incbr i lim tgt => .incbr i lim (f tgt)
  | other => other

private theorem computeTargets_size (entry : Nat) (slice : Array Instr) :
    (computeTargets entry slice).size = slice.size := by
  have hstep : ∀ (xs : List Instr) (acc : Array Bool),
      acc.size = slice.size →
      (xs.foldl (fun arr ins =>
        match instrTgt? ins with
        | none => arr
        | some t => arr.setIfInBounds (t.toNat - entry) true) acc).size = slice.size := by
    intro xs
    induction xs with
    | nil => intro acc h; exact h
    | cons x rest ih =>
      intro acc h
      dsimp only [List.foldl]
      apply ih
      cases instrTgt? x <;> simp [h]
  unfold computeTargets
  rw [← Array.foldl_toList]
  exact hstep slice.toList _ (by simp)

private theorem isSelfJs8BrPair_cases {ins1 ins2 : Instr} {d : Slot} {repBr : Instr}
    {tgt : UInt32} (h : isSelfJs8BrPair ins1 ins2 = some (d, repBr, tgt)) :
    ∃ (o : CmpCode) (imm : UInt64) (pos isSgt inv : Bool),
      ins1 = .cmpI o d d imm 56 ∧
      amodeZeroBr? ins2 = some (d, pos, tgt) ∧
      amodeRegOk d = true ∧
      evalJs8CmpKind? o imm = some (isSgt, inv) ∧
      (pos != inv) = true ∧
      repBr = (if isSgt then .jsgt8 d tgt else .jslt8 d tgt) := by
  cases ins1 <;> dsimp only [isSelfJs8BrPair] at h <;> try cases h
  case cmpI o d0 a imm sh =>
    unfold isSelfJs8BrPair.match_1 cmp8NewDef?._sparseCasesOn_3 at h; dsimp only at h
    by_cases hsh : sh = 56
    · subst hsh; simp only [↓reduceDIte] at h
      cases h2 : amodeZeroBr? ins2 with
      | none => rw [h2] at h; unfold amodeNewDef?._sparseCasesOn_3 at h; cases h
      | some cpt =>
        rcases cpt with ⟨c, pos, tgt0⟩
        rw [h2] at h
        unfold amodeNewDef?._sparseCasesOn_3 at h; dsimp only at h
        split at h
        · rename_i hc
          simp only [Bool.and_eq_true, beq_iff_eq] at hc
          obtain ⟨⟨rfl, rfl⟩, hreg⟩ := hc
          cases hk : evalJs8CmpKind? o imm with
          | none => rw [hk] at h; cases h
          | some ki =>
            rcases ki with ⟨isSgt, inv⟩
            rw [hk] at h; dsimp only at h
            split at h
            · rename_i hp
              cases h
              exact ⟨o, imm, pos, isSgt, inv, rfl, rfl, hreg, hk, hp, rfl⟩
            · cases h
        · cases h
    · simp only [hsh, ↓reduceDIte] at h; cases h

public theorem isValidSelfJs8At_false_of_target {s0 out : Array Instr}
    {liveIn : Array (Array Bool)} {pcMap : Array Nat} {t : Nat}
    (ht_lt : t < s0.size)
    (ht_hit : (computeTargets 0 s0).getD t false = true) :
    (t > 0 && isValidSelfJs8At s0 out (computeTargets 0 s0) liveIn pcMap (t - 1)) = false := by
  by_cases hpos : t > 0
  · simp only [hpos, decide_true, Bool.true_and]
    unfold isValidSelfJs8At
    have h1 : t - 1 + 1 = t := by omega
    have hsz : (computeTargets 0 s0).size = s0.size := computeTargets_size 0 s0
    have hgt : (computeTargets 0 s0).getD (t - 1 + 1) true = true := by
      rw [h1, array_getD_lt _ true (hsz ▸ ht_lt)]
      rwa [array_getD_lt _ false (hsz ▸ ht_lt)] at ht_hit
    simp [hgt]
  · simp [hpos]

private theorem isValidSelfJs8At_false_of_next_zeroBr {s0 out : Array Instr}
    {targets : Array Bool} {liveIn : Array (Array Bool)} {pcMap : Array Nat} {k : Nat}
    {c : Slot} {pos : Bool} {tgt : UInt32}
    (hk1 : k + 1 < s0.size)
    (hbr : amodeZeroBr? (s0[k + 1]'hk1) = some (c, pos, tgt)) :
    ((k + 2 > 0) && isValidSelfJs8At s0 out targets liveIn pcMap ((k + 2) - 1)) = false := by
  simp only [show k + 2 > 0 by omega, decide_true, Bool.true_and,
    show (k + 2) - 1 = k + 1 by omega]
  unfold isValidSelfJs8At
  rw [array_getD_lt s0 .trap hk1]
  have hnone : isSelfJs8BrPair (s0[k + 1]'hk1) (s0.getD (k + 1 + 1) .trap) = none := by
    rcases amodeZeroBr?_cases hbr with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;> rfl
  rw [hnone]; simp

public theorem isValidSelfJs8At_false_of_selfTrunc {s0 out : Array Instr}
    {targets : Array Bool} {liveIn : Array (Array Bool)} {pcMap : Array Nat} {k : Nat}
    {d : Slot} (hk2 : k + 2 < s0.size)
    (hpair : isSelfTruncStorePair (s0[k]'(by omega)) (s0[k + 1]'(by omega)) = some d) :
    ((k + 2 > 0) && isValidSelfJs8At s0 out targets liveIn pcMap ((k + 2) - 1)) = false := by
  have hk1 : k + 1 < s0.size := by omega
  simp only [show k + 2 > 0 by omega, decide_true, Bool.true_and,
    show (k + 2) - 1 = k + 1 by omega]
  unfold isValidSelfJs8At
  rw [array_getD_lt s0 .trap hk1]
  unfold isSelfTruncStorePair at hpair
  cases hst : selfTruncWidth? (s0[k]'(by omega)) with
  | none => rw [hst] at hpair; cases hpair
  | some dw =>
    rcases dw with ⟨d0, w⟩
    rw [hst] at hpair; dsimp only at hpair
    by_cases hns : isNarrowStoreOf d0 w (s0[k + 1]'hk1) = true
    · have hnone : isSelfJs8BrPair (s0[k + 1]'hk1) (s0.getD (k + 1 + 1) .trap) = none := by
        cases h : s0[k + 1]'hk1 <;> rw [h] at hns <;> first | exact Bool.noConfusion hns | rfl
      rw [hnone]; simp
    · simp [hns] at hpair

public theorem isValidSelfJs8At_spec {s0 out : Array Instr}
    {liveIn : Array (Array Bool)} {pcMap : Array Nat} {k : Nat}
    (hv : isValidSelfJs8At s0 out (computeTargets 0 s0) liveIn pcMap k = true) :
    ∃ (hk2 : k + 2 < s0.size) (d : Slot) (repBr : Instr) (tgt : UInt32),
      let j := pcMap.getD k out.size
      j + 1 < out.size ∧
      isSelfJs8BrPair (s0[k]'(by omega)) (s0[k + 1]'(by omega)) = some (d, repBr, tgt) ∧
      tgt.toNat < s0.size ∧
      deadAt liveIn (k + 2) d = true ∧
      deadAt liveIn tgt.toNat d = true ∧
      pcMap.getD (k + 1) out.size = j ∧
      pcMap.getD (k + 2) out.size = j + 1 ∧
      pcMap.getD tgt.toNat out.size < out.size ∧
      out[j]! = remapInstr pcMap 0 0 repBr ∧
      (computeTargets 0 s0).getD tgt.toNat false = true ∧
      ((k + 2 > 0) && isValidSelfJs8At s0 out (computeTargets 0 s0) liveIn pcMap ((k + 2) - 1)) =
        false := by
  unfold isValidSelfJs8At at hv
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hv
  obtain ⟨⟨⟨hk2, hj1⟩, _⟩, hrest⟩ := hv
  have hk0 : k < s0.size := by omega
  have hk1 : k + 1 < s0.size := by omega
  rw [array_getD_lt s0 .trap hk0, array_getD_lt s0 .trap hk1] at hrest
  cases hp : isSelfJs8BrPair (s0[k]'hk0) (s0[k + 1]'hk1) with
  | none => rw [hp] at hrest; cases hrest
  | some drt =>
    rcases drt with ⟨d, repBr, tgt⟩
    rw [hp] at hrest
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hrest
    obtain ⟨⟨⟨⟨⟨⟨hkt, hd2⟩, hdt⟩, hpm1⟩, hpm2⟩, hjt⟩, hout⟩ := hrest
    obtain ⟨_, _, pos, _, _, _, hbr, _, _, _, _⟩ := isSelfJs8BrPair_cases hp
    have htgt_k1 : instrTgt? (s0[k + 1]'hk1) = some tgt := by
      rcases amodeZeroBr?_cases hbr with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;> rfl
    have hhit : (computeTargets 0 s0).getD tgt.toNat false = true := by
      have h := computeTargets_hit 0 s0 (k + 1) hk1 tgt htgt_k1 (by simpa using hkt)
      simpa using h
    exact ⟨hk2, d, repBr, tgt, hj1, hp, hkt, hd2, hdt, hpm1, hpm2, hjt, hout, hhit,
      isValidSelfJs8At_false_of_next_zeroBr hk1 hbr⟩

public theorem isSelfJs8BrPair_sim {fns : Array FnInfo} {fn : FnInfo}
    {P0 P' : Prog} {ins1 ins2 repBr : Instr} {d : Slot} {tgt : UInt32}
    {row0 : Array Bool} {f0 f1 : UInt32 → UInt32} {s s' : AVM.State}
    (hp : isSelfJs8BrPair ins1 ins2 = some (d, repBr, tgt))
    (hwf1 : ins1.wf fns fn = true)
    (huse1 : forEachUse fns fn ins1 (fun u => row0.getD u false) = true)
    (hfa : FrameAgree fn.numSlots.toNat row0 s.frame s'.frame) :
    isTerm ins1 = false ∧ instrTgt? ins1 = none ∧
    isTerm ins2 = false ∧ instrTgt? ins2 = some tgt ∧
    instrTgt? repBr = some tgt ∧
    (∀ t, instrTgt? repBr = some t → t = tgt) ∧
    d.toNat < fn.numSlots.toNat ∧
    (∀ u, u ≠ d.toNat → isDefSlot fns ins1 u = false) ∧
    (∀ u, isDefSlot fns ins2 u = false) ∧
    ∃ (vd : UInt64) (cond : Bool),
      AVM.dstep P0 (amodeDescrMapTgt f0 ins1.sem) s =
        .next { s with pc := s.pc + 1, frame := AVM.frameSet s.frame d vd } ∧
      AVM.dstep P0 (amodeDescrMapTgt f0 ins2.sem)
          { s with pc := s.pc + 1, frame := AVM.frameSet s.frame d vd } =
        .next { s with pc := if cond then (f0 tgt).toNat else (s.pc + 1) + 1,
                       frame := AVM.frameSet s.frame d vd } ∧
      AVM.dstep P' (amodeDescrMapTgt f1 repBr.sem) s' =
        .next { s' with pc := if cond then (f1 tgt).toNat else s'.pc + 1 } := by
  obtain ⟨o, imm, pos, isSgt, inv, rfl, hbr, _, hkind, hpos, rfl⟩ := isSelfJs8BrPair_cases hp
  dsimp only [Instr.wf, forEachUse] at hwf1 huse1
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hwf1
  have hd_lt : d.toNat < fn.numSlots.toNat := hwf1.1.1.1
  have hd_flen : d.toNat < s.frame.length := hfa.f_len ▸ hd_lt
  have hd_eq : AVM.frameGet s.frame d = AVM.frameGet s'.frame d :=
    frameAgree_get hfa hd_lt huse1
  have hnt2 : isTerm ins2 = false := by
    rcases amodeZeroBr?_cases hbr with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> rfl
  have htgt2 : instrTgt? ins2 = some tgt := by
    rcases amodeZeroBr?_cases hbr with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> rfl
  have hdef2 : ∀ u, isDefSlot fns ins2 u = false := by
    intro u; rcases amodeZeroBr?_cases hbr with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> rfl
  have htgtR : instrTgt? (if isSgt then Instr.jsgt8 d tgt else .jslt8 d tgt) = some tgt := by
    cases isSgt <;> rfl
  refine ⟨rfl, rfl, hnt2, htgt2, htgtR,
    fun t ht => Option.some.inj (ht.symm.trans htgtR), hd_lt,
    fun _ hne => beq_false_of_ne hne, hdef2,
    evalCmp o 56 (AVM.frameGet s.frame d) imm,
    if isSgt then isSgt8 (AVM.frameGet s'.frame d) else isSlt8 (AVM.frameGet s'.frame d),
    rfl, ?_, ?_⟩
  · have hget_d : AVM.frameGet (AVM.frameSet s.frame d
        (evalCmp o 56 (AVM.frameGet s.frame d) imm)) d =
        if ((if isSgt then isSgt8 (AVM.frameGet s'.frame d)
             else isSlt8 (AVM.frameGet s'.frame d)) != inv)
        then 1 else 0 := by
      rw [frameSet_get_eq _ _ _ hd_flen, hd_eq]
      unfold evalCmp
      rw [evalJs8CmpKind?_sound hkind]
    by_cases hb1 : isSlt8 (AVM.frameGet s'.frame d) = true <;>
    by_cases hb2 : isSgt8 (AVM.frameGet s'.frame d) = true <;>
    (rcases amodeZeroBr?_cases hbr with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      (cases isSgt <;> cases inv <;> try cases hpos) <;>
      (dsimp only [Instr.sem, amodeDescrMapTgt, AVM.dstep]; simp [hget_d, hb1, hb2]))
  · cases isSgt <;> dsimp only [Instr.sem, amodeDescrMapTgt, AVM.dstep] <;>
      first
      | (cases isSgt8 (AVM.frameGet s'.frame d) <;> rfl)
      | (cases isSlt8 (AVM.frameGet s'.frame d) <;> rfl)

public theorem amodeRemapFnSlice_eq (slice : Array Instr) (oldEntry newEntry : Nat) :
    amodeRemapFnSlice slice oldEntry newEntry = remapFnSlice slice oldEntry newEntry := by
  unfold amodeRemapFnSlice remapFnSlice
  by_cases he : (oldEntry == newEntry) = true
  · rw [ite_eq_left he, ite_eq_left he]
  · rw [ite_eq_right he, ite_eq_right he]
    congr 1; funext ins
    cases ins with
    | jmp tgt | jnz _ tgt | jeq _ _ tgt | jne _ _ tgt | jult _ _ tgt | juge _ _ tgt
    | jeqI _ _ tgt | jneI _ _ tgt | jtst _ _ tgt | jntst _ _ tgt | jvgt _ _ tgt
    | jvge _ _ tgt | jsgt8 _ tgt | jslt8 _ tgt | incjlt _ _ tgt =>
      dsimp only [instrTgt?, jmpTgtLocal?]
      by_cases hc : (tgt.toNat ≥ oldEntry && tgt.toNat - oldEntry < slice.size) = true
      · rw [ite_eq_left hc, ite_eq_left hc]; rfl
      · rw [ite_eq_right hc, ite_eq_right hc]
    | _ => rfl

public theorem amodePackSlices0_eq (fnNames : Array String) (fns : Array FnInfo)
    (slices : Array (Array Instr)) (callTables : Array (Array UInt32)) :
    amodePackSlices0 fnNames fns slices callTables =
      packSlicesZero fnNames fns slices callTables := by
  unfold amodePackSlices0 packSlicesZero
  suffices h : ∀ i newEntry codeAcc fnsAcc,
      amodePackSlices0.go fnNames fns slices callTables i newEntry codeAcc fnsAcc =
      packSlicesZero.go fnNames fns slices callTables i newEntry codeAcc fnsAcc from h 0 0 _ _
  intro i
  induction hn : fns.size - i generalizing i with
  | zero =>
    intro _ _ _; unfold amodePackSlices0.go packSlicesZero.go
    have hge : ¬(i < fns.size) := by omega
    simp [hge]
  | succ d ih =>
    intro _ _ _; unfold amodePackSlices0.go packSlicesZero.go
    have hi : i < fns.size := by omega
    simp only [hi, ↓reduceDIte, amodeRemapFnSlice_eq]; exact ih (i + 1) (by omega) _ _ _

private theorem packSlicesZero_go_stackMeta (fnNames : Array String) (fns : Array FnInfo)
    (slices : Array (Array Instr)) (callTables : Array (Array UInt32))
    (i newEntry : Nat) (codeAcc : Array Instr) (fnsAcc : Array FnInfo) :
    (packSlicesZero.go fnNames fns slices callTables i newEntry codeAcc fnsAcc).fnStackBytes =
      #[] ∧
    (packSlicesZero.go fnNames fns slices callTables i newEntry codeAcc fnsAcc).spInit = 0 := by
  unfold packSlicesZero.go
  split
  · exact packSlicesZero_go_stackMeta fnNames fns slices callTables (i + 1) _ _ _
  · exact ⟨rfl, rfl⟩
termination_by fns.size - i

public theorem packSlicesZero_stackMeta (fnNames : Array String) (fns : Array FnInfo)
    (slices : Array (Array Instr)) (callTables : Array (Array UInt32) := #[]) :
    (packSlicesZero fnNames fns slices callTables).fnStackBytes = #[] ∧
    (packSlicesZero fnNames fns slices callTables).spInit = 0 :=
  packSlicesZero_go_stackMeta fnNames fns slices callTables 0 0 _ _

public theorem packSlicesFor_eq_zero_of_empty {P : Prog} (hns : P.fnStackBytes = #[])
    (slices : Array (Array Instr)) :
    packSlicesFor P slices = packSlicesZero P.fnNames P.fns slices P.callTables := by
  have hsm := packSlicesZero_stackMeta P.fnNames P.fns slices P.callTables
  cases hq : packSlicesZero P.fnNames P.fns slices P.callTables with
  | mk code fns fnNames ct fsb sp =>
    rw [hq] at hsm; dsimp only at hsm
    rcases hsm with ⟨rfl, rfl⟩
    simp [packSlicesFor, Prog.copyStackMeta, Prog.stackActive, stackLayoutOk, hns, hq]

public theorem foldAmodeProg_fnStackBytes_empty (P : Prog) (prot : Array (Array Bool))
    (wholeFn : Array Bool) (hns : P.fnStackBytes = #[]) :
    (foldAmodeProg P prot wholeFn).fnStackBytes = #[] := by
  rcases foldAmodeProg_cases P prot wholeFn with h | ⟨_, heq, _⟩
  · rw [h]; exact hns
  · rw [heq]; exact hns

public theorem elimDeadProg1_fnStackBytes_empty (P : Prog) (prot : Array (Array Bool))
    (wholeFn : Array Bool) (hns : P.fnStackBytes = #[]) :
    (elimDeadProg1 P prot wholeFn).1.fnStackBytes = #[] := by
  unfold elimDeadProg1
  split
  · exact hns
  · dsimp only
    split
    · exact hns
    · split
      · rw [amodePackSlices0_eq]
        exact (packSlicesZero_stackMeta P.fnNames P.fns
          (elimDeadSlices0 P prot wholeFn) P.callTables).1
      · exact hns

end LeanQbe.T.FastInterp
