/-
Copyright (c) 2026 LeanQbe contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import LeanQbe.T.FastInterp.MemKernelBaseLemmas
/-! # Loop Induction, Indirect Scatter & Public Soundness for `MemKernel` (`MemKernelLemmas`) -/
namespace LeanQbe.T.FastInterp
open LeanQbe.T LeanQbe.T.Native
set_option autoImplicit false
private theorem if_true_eq {α : Type _} {p : Prop} [Decidable p] (hp : p) (a b : α) :
    (if p then a else b) = a := ite_eq_left hp
private theorem if_false_eq {α : Type _} {p : Prop} [Decidable p] (hp : ¬ p) (a b : α) :
    (if p then a else b) = b := ite_eq_right hp
private theorem ite_some_cps {p : Prop} [Decidable p] {β : Type} {y : β} {t : Option β} {R : Prop}
    (h : (if p then t else none) = some y) (k : p → t = some y → R) : R := by
  by_cases hp : p; · exact k hp (by rwa [ite_eq_left hp] at h)
  · rw [ite_eq_right hp] at h; exact opt_none_ne_some h
private theorem dite_ndrec_cps {α β : Type} [DecidableEq α] {x c : α} {y : β}
    {t : Option β} {R : Prop}
    (h : dite (x = c) (Eq.ndrec_symm (motive := fun _ => Option β) t) (fun _ => none) = some y)
    (k : x = c → t = some y → R) : R := by
  by_cases hc : x = c; · subst hc; exact k rfl (by rwa [dite_eq_left rfl] at h)
  · rw [dite_eq_right hc] at h; exact opt_none_ne_some h
private theorem bool_not_true {b : Bool} (h : (!b) = true) : b = false := by cases b; rfl; cases h
private theorem and2_elim {a1 a2 : Bool} {R : Prop} (h : (a1 && a2) = true)
    (k : a1 = true → a2 = true → R) : R := by
  cases a1; exact Bool.noConfusion h; cases a2; exact Bool.noConfusion h; exact k rfl rfl
private theorem and5_elim {a1 a2 a3 a4 a5 : Bool} {R : Prop}
    (h : ((((a1 && a2) && a3) && a4) && a5) = true)
    (k : a1 = true → a2 = true → a3 = true → a4 = true → a5 = true → R) : R := by
  cases a1; cases h; cases a2; cases h; cases a3; cases h; cases a4; cases h; cases a5; cases h
  exact k rfl rfl rfl rfl rfl
private theorem and8_elim {a1 a2 a3 a4 a5 a6 a7 a8 : Bool} {R : Prop}
    (h : (((((((a1 && a2) && a3) && a4) && a5) && a6) && a7) && a8) = true)
    (k : a1 = true → a2 = true → a3 = true → a4 = true →
      a5 = true → a6 = true → a7 = true → a8 = true → R) : R := by
  cases a1; cases h; cases a2; cases h; cases a3; cases h; cases a4; cases h
  cases a5; cases h; cases a6; cases h; cases a7; cases h; cases a8; cases h
  exact k rfl rfl rfl rfl rfl rfl rfl rfl
private theorem and16_elim {a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 : Bool}
    {R : Prop} (h : (((((((((((((((a1 && a2) && a3) && a4) && a5) && a6) && a7) && a8) && a9) &&
      a10) && a11) && a12) && a13) && a14) && a15) && a16) = true)
    (k : a1 = true → a2 = true → a3 = true → a4 = true → a5 = true → a6 = true → a7 = true →
      a8 = true → a9 = true → a10 = true → a11 = true → a12 = true → a13 = true → a14 = true →
      a15 = true → a16 = true → R) : R :=
  and8_elim h fun h1 h10 h11 h12 h13 h14 h15 h16 =>
    and8_elim h1 fun h1' h3 h4 h5 h6 h7 h8 h9 =>
      and2_elim h1' fun ha1 ha2 =>
        k ha1 ha2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16
private abbrev spO {α : Type} (x : Option Instr) (f : Instr → Option α) : Option α :=
  execMemKernelFrame._sparseCasesOn_7 (motive := fun _ => Option α) x f (fun _ => none)
local macro "sp_elim" x:ident y:ident r:ident h:ident e:term : tactic =>
  `(tactic| (
    rcases $x:ident with _ | v; rotate_left
    let em : (none : Option _) = some $y:ident → $r:ident := opt_none_ne_some
    revert $h:ident; induction v <;> first | (intro $h:ident; exact $e) | exact em
    exact opt_none_ne_some $h:ident))
private abbrev OM (α : Type) : Instr → Type := fun _ => Option α
private theorem sp_ld4x_some {α : Type} {x : Option Instr} {y : α} {R : Prop}
    {f : Slot → Slot → Slot → UInt64 → UInt64 → Option α}
    (h : spO x (fun v => @checkMemIndScatter4At._sparseCasesOn_1 (OM α) v f fun _ => none) = some y)
    (k : ∀ d b i disp m, x = some (.ld4x d b i disp m) → f d b i disp m = some y → R) : R := by
  sp_elim x y R h (k _ _ _ _ _ rfl h)
private theorem sp_st4x_some {α : Type} {x : Option Instr} {y : α} {R : Prop}
    {f : Slot → Slot → Slot → UInt64 → Option α}
    (h : spO x (fun v => @checkMemIndScatter4At._sparseCasesOn_2 (OM α) v f fun _ => none) = some y)
    (k : ∀ v b i disp, x = some (.st4x v b i disp) → f v b i disp = some y → R) : R := by
  sp_elim x y R h (k _ _ _ _ rfl h)
private theorem sp_addI_some {α : Type} {x : Option Instr} {y : α} {R : Prop}
    {f : Slot → Slot → UInt64 → UInt64 → Option α}
    (h : spO x (fun v => @checkMemIndScatter4At._sparseCasesOn_3 (OM α) v f fun _ => none) = some y)
    (k : ∀ d a imm m, x = some (.addI d a imm m) → f d a imm m = some y → R) : R := by
  sp_elim x y R h (k _ _ _ _ rfl h)
private theorem sp_jult_some {α : Type} {x : Option Instr} {y : α} {R : Prop}
    {f : Slot → Slot → UInt32 → Option α}
    (h : spO x (fun v => @checkMemIndScatter4At._sparseCasesOn_4 (OM α) v f fun _ => none) = some y)
    (k : ∀ a b tgt, x = some (.jult a b tgt) → f a b tgt = some y → R) : R := by
  sp_elim x y R h (k _ _ _ rfl h)
private theorem sp_shlI_some {α : Type} {x : Option Instr} {y : α} {R : Prop}
    {f : Slot → Slot → UInt8 → UInt64 → Option α}
    (h : spO x (fun v => @checkMemIndScatter4At._sparseCasesOn_9 (OM α) v f fun _ => none) = some y)
    (k : ∀ d a amt m, x = some (.shlI d a amt m) → f d a amt m = some y → R) : R := by
  sp_elim x y R h (k _ _ _ _ rfl h)
private theorem sp_addM_some {α : Type} {x : Option Instr} {y : α} {R : Prop}
    {f : Slot → Slot → Slot → UInt64 → Option α}
    (h : spO x (fun v => @checkMemIndScatter4At._sparseCasesOn_10 (OM α) v f fun _ => none) =
      some y) (k : ∀ d a b m, x = some (.addM d a b m) → f d a b m = some y → R) : R := by
  sp_elim x y R h (k _ _ _ _ rfl h)
private theorem sp_movI_some {α : Type} {x : Option Instr} {y : α} {R : Prop}
    {f : Slot → UInt64 → Option α}
    (h : spO x (fun v => @checkMemIndScatter4At._sparseCasesOn_11 (OM α) v f fun _ => none) =
      some y) (k : ∀ d imm, x = some (.movI d imm) → f d imm = some y → R) : R := by
  sp_elim x y R h (k _ _ rfl h)
private theorem sp_st4_some {α : Type} {x : Option Instr} {y : α} {R : Prop}
    {f : Slot → Slot → Option α}
    (h : spO x (fun v => @checkMemIndScatter4At._sparseCasesOn_12 (OM α) v f fun _ => none) =
      some y) (k : ∀ v a, x = some (.st4 v a) → f v a = some y → R) : R := by
  sp_elim x y R h (k _ _ rfl h)
private theorem sp_ld1x_some {α : Type} {x : Option Instr} {y : α} {R : Prop}
    {f : Slot → Slot → Slot → UInt64 → UInt64 → Option α}
    (h : spO x (fun v => @checkMemCondCopy1S2At._sparseCasesOn_1 (OM α) v f fun _ => none) = some y)
    (k : ∀ d b i disp m, x = some (.ld1x d b i disp m) → f d b i disp m = some y → R) : R := by
  sp_elim x y R h (k _ _ _ _ _ rfl h)
private theorem sp_jeqI_some {α : Type} {x : Option Instr} {y : α} {R : Prop}
    {f : Slot → UInt64 → UInt32 → Option α}
    (h : spO x (fun v => @checkMemCondCopy1S2At._sparseCasesOn_2 (OM α) v f fun _ => none) = some y)
    (k : ∀ a imm tgt, x = some (.jeqI a imm tgt) → f a imm tgt = some y → R) : R := by
  sp_elim x y R h (k _ _ _ rfl h)
private theorem sp_st1x_some {α : Type} {x : Option Instr} {y : α} {R : Prop}
    {f : Slot → Slot → Slot → UInt64 → Option α}
    (h : spO x (fun v => @checkMemCondCopy1S2At._sparseCasesOn_3 (OM α) v f fun _ => none) = some y)
    (k : ∀ v b i disp, x = some (.st1x v b i disp) → f v b i disp = some y → R) : R := by
  sp_elim x y R h (k _ _ _ _ rfl h)
private theorem sp_incjlt_some {α : Type} {x : Option Instr} {y : α} {R : Prop}
    {f : Slot → Slot → UInt32 → Option α}
    (h : spO x (fun v => @checkMemCondCopy1S2At._sparseCasesOn_4 (OM α) v f fun _ => none) = some y)
    (k : ∀ i lim tgt, x = some (.incjlt i lim tgt) → f i lim tgt = some y → R) : R := by
  sp_elim x y R h (k _ _ _ rfl h)
private theorem mk_sc4A_match_some {α : Type} {x0 x1 x2 x3 : Option Instr} {y : α} {R : Prop}
    {f : Slot → Slot → Slot → Slot → Slot → Slot → Slot → Slot → UInt64 → Slot → Slot → UInt32 →
      Option α}
    (h : checkMemIndScatter4At.match_1 (fun _ _ _ _ => Option α) x0 x1 x2 x3 f
      (fun _ _ _ _ => none) = some y)
    (k : ∀ tmp sSrc sIdx sVal sDst tmp1 d2 s2 maskIdx i3 sLim backPc,
      x0 = some (.ld4x tmp sSrc sIdx 0 0xffffffff) → x1 = some (.st4x sVal sDst tmp1 0) →
      x2 = some (.addI d2 s2 1 maskIdx) → x3 = some (.jult i3 sLim backPc) →
      f tmp sSrc sIdx sVal sDst tmp1 d2 s2 maskIdx i3 sLim backPc = some y → R) : R := by
  unfold checkMemIndScatter4At.match_1 at h; dsimp only at h
  exact sp_ld4x_some h fun tmp sSrc sIdx _ _ h0 h =>
    dite_ndrec_cps h fun hd0 h => dite_ndrec_cps h fun hm0 h =>
    sp_st4x_some h fun sVal sDst tmp1 _ h1 h => dite_ndrec_cps h fun hd1 h =>
    sp_addI_some h fun d2 s2 _ maskIdx h2 h => dite_ndrec_cps h fun hi2 h =>
    sp_jult_some h fun i3 sLim backPc h3 h =>
    k tmp sSrc sIdx sVal sDst tmp1 d2 s2 maskIdx i3 sLim backPc
      (hd0 ▸ hm0 ▸ h0) (hd1 ▸ h1) (hi2 ▸ h2) h3 h
private theorem mk_sc4B_match_some {α : Type} {x0 x1 x2 x3 x4 x5 x6 : Option Instr} {y : α}
    {R : Prop}
    {f : Slot → Slot → Slot → Slot → Slot → Slot → Slot → Slot → Slot → UInt64 → Slot → Slot →
      Slot → Slot → UInt64 → Slot → Slot → UInt32 → Option α}
    (h : checkMemIndScatter4At.match_9 (fun _ _ _ _ _ _ _ => Option α) x0 x1 x2 x3 x4 x5 x6 f
      (fun _ _ _ _ _ _ _ => none) = some y)
    (k : ∀ tmp sSrc sIdx t1d t1s t2d a2 b2 sC cVal sC4 t4 d5 s5 maskIdx i6 sLim backPc,
      x0 = some (.ld4x tmp sSrc sIdx 0 0xffffffff) →
      x1 = some (.shlI t1d t1s 2 0xffffffffffffffff) →
      x2 = some (.addM t2d a2 b2 0xffffffffffffffff) →
      x3 = some (.movI sC cVal) → x4 = some (.st4 sC4 t4) →
      x5 = some (.addI d5 s5 1 maskIdx) → x6 = some (.jult i6 sLim backPc) →
      f tmp sSrc sIdx t1d t1s t2d a2 b2 sC cVal sC4 t4 d5 s5 maskIdx i6 sLim backPc = some y →
      R) : R := by
  unfold checkMemIndScatter4At.match_9 at h; dsimp only at h
  exact sp_ld4x_some h fun tmp sSrc sIdx _ _ h0 h =>
    dite_ndrec_cps h fun hd0 h => dite_ndrec_cps h fun hm0 h =>
    sp_shlI_some h fun t1d t1s _ _ h1 h =>
    dite_ndrec_cps h fun ha1 h => dite_ndrec_cps h fun hm1 h =>
    sp_addM_some h fun t2d a2 b2 _ h2 h => dite_ndrec_cps h fun hm2 h =>
    sp_movI_some h fun sC cVal h3 h => sp_st4_some h fun sC4 t4 h4 h =>
    sp_addI_some h fun d5 s5 _ maskIdx h5 h => dite_ndrec_cps h fun hi5 h =>
    sp_jult_some h fun i6 sLim backPc h6 h =>
    k tmp sSrc sIdx t1d t1s t2d a2 b2 sC cVal sC4 t4 d5 s5 maskIdx i6 sLim backPc
      (hd0 ▸ hm0 ▸ h0) (ha1 ▸ hm1 ▸ h1) (hm2 ▸ h2) h3 h4 (hi5 ▸ h5) h6 h
private theorem mk_cc1s2_match_some {α : Type} {x0 x1 x2 x3 x4 : Option Instr} {y : α} {R : Prop}
    {f : Slot → Slot → Slot → Slot → Slot → Slot → UInt32 → Slot → Slot → Slot → Slot → Slot →
      UInt32 → Option α}
    (h : checkMemCondCopy1S2At.match_1 (fun _ _ _ _ _ => Option α) x0 x1 x2 x3 x4 f
      (fun _ _ _ _ _ => none) = some y)
    (k : ∀ t sIdx b sSrc t1 b1 skipPc b2 sDst sIdx1 sIdx2 sLim backPc,
      x0 = some (.shlI t sIdx 1 0xffffffffffffffff) → x1 = some (.ld1x b sSrc t1 0 0xff) →
      x2 = some (.jeqI b1 0 skipPc) → x3 = some (.st1x b2 sDst sIdx1 0) →
      x4 = some (.incjlt sIdx2 sLim backPc) →
      f t sIdx b sSrc t1 b1 skipPc b2 sDst sIdx1 sIdx2 sLim backPc = some y → R) : R := by
  unfold checkMemCondCopy1S2At.match_1 at h; dsimp only at h
  exact sp_shlI_some h fun t sIdx _ _ h0 h =>
    dite_ndrec_cps h fun ha0 h => dite_ndrec_cps h fun hm0 h =>
    sp_ld1x_some h fun b sSrc t1 _ _ h1 h =>
    dite_ndrec_cps h fun hd1 h => dite_ndrec_cps h fun hm1 h =>
    sp_jeqI_some h fun b1 _ skipPc h2 h => dite_ndrec_cps h fun hi2 h =>
    sp_st1x_some h fun b2 sDst sIdx1 _ h3 h => dite_ndrec_cps h fun hd3 h =>
    sp_incjlt_some h fun sIdx2 sLim backPc h4 h =>
    k t sIdx b sSrc t1 b1 skipPc b2 sDst sIdx1 sIdx2 sLim backPc
      (ha0 ▸ hm0 ▸ h0) (hd1 ▸ hm1 ▸ h1) (hi2 ▸ h2) (hd3 ▸ h3) h4 h
private theorem nat_fit_k {base j r n k mSz : Nat} (hj : j + r = n) (hfit : base + n * k ≤ mSz) :
    base + j * k + r * k ≤ mSz := by rw [Nat.add_assoc, ← Nat.add_mul, hj]; exact hfit
private theorem nat_j_lt_of_sum {j r n : Nat} (hj : j + (r + 1) = n) : j < n :=
  Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (Nat.succ_pos r)) (Nat.le_of_eq hj)
private theorem nat_j1_sum {j r n : Nat} (hj : j + (r + 1 + 1) = n) : j + 1 + (r + 1) = n := by
  rw [Nat.add_assoc, Nat.add_comm 1 (r + 1), ← Nat.add_assoc]; exact hj
private theorem nat_j1_lt_of_sum {j r n : Nat} (hj : j + (r + 1 + 1) = n) : j + 1 < n :=
  nat_j_lt_of_sum (nat_j1_sum hj)
private theorem nat_add1_r_of_sum {j r n : Nat} (hj : j + (r + 1) = n) : j + 1 + r = n := by
  rw [Nat.add_assoc, Nat.add_comm 1 r]; exact hj
private theorem nat_add_lt_mem {off r k mSz : Nat} (h : off + (r + 1) * k ≤ mSz) (d : Nat)
    (hd : d < k) : off + d < mSz := Nat.lt_of_lt_of_le
  (Nat.add_lt_add_left (Nat.lt_of_lt_of_le hd (Nat.le_mul_of_pos_left k (Nat.succ_pos r))) off) h
private theorem sc_usize_sub1 {rem : USize} {r : Nat} (h : rem.toNat = r + 1) :
    (rem - 1).toNat = r := by
  have hle : (1 : USize) ≤ rem :=
    USize.le_iff_toNat_le.mpr (by rw [usize_one_toNat, h]; exact Nat.succ_le_succ (Nat.zero_le r))
  rw [USize.toNat_sub_of_le _ _ hle, usize_one_toNat, h]; exact Nat.add_sub_cancel r 1
private theorem sc_usize_sub1_eq_zero {rem : USize} (h : rem.toNat = 1) : ((rem - 1) == 0) = true :=
  beq_iff_eq.mpr (USize.toNat.inj (by rw [sc_usize_sub1 (r := 0) h]; rfl))
private theorem usize_add_step_toNat {off kU : USize} {base j r n k mSz : Nat} (hk : kU.toNat = k)
    (hoff : off.toNat = base + j * k) (hj : j + (r + 1) = n) (hfit : base + n * k ≤ mSz)
    (hsz : mSz < USize.size) : (off + kU).toNat = base + (j + 1) * k := by
  have hlt : base + j * k + k < 2 ^ System.Platform.numBits := Nat.lt_of_le_of_lt (Nat.le_trans
    (Nat.add_le_add_left (Nat.le_mul_of_pos_left k (Nat.succ_pos r)) _) (nat_fit_k hj hfit)) hsz
  rw [USize.toNat_add, hoff, hk, Nat.mod_eq_of_lt hlt, Nat.add_mul, Nat.one_mul, Nat.add_assoc]
private theorem usize_add4_lt {pa : USize} {mSz : Nat} (hpa : pa.toNat + 3 < mSz)
    (hsz : mSz < USize.size) : (pa + 4).toNat = pa.toNat + 4 := by
  rw [USize.toNat_add, usize_four_toNat,
    Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.succ_le_of_lt hpa) hsz)]
private theorem sc_pc_add1 {P : Prog} {fn : FnInfo} {slice : Array Instr} {off : Nat} {pc : USize}
    (hwf : Prog.wf P = true) (hcode : ∀ k, k < slice.size → fn.entry.toNat + k < P.code.size ∧
      P.code[fn.entry.toNat + k]? = slice[k]?)
    (hpc : pc.toNat = fn.entry.toNat + off) (hnext : off + 1 < slice.size) :
    (pc + 1).toNat = fn.entry.toNat + (off + 1) := by
  have hlt := (hcode (off + 1) hnext).1
  rw [pc_add1_toNat hwf (by rw [hpc]; exact hlt), hpc, Nat.add_assoc]
private theorem mem_not_in_w4 {pa off endU b : Nat}
    (hd : pa + 4 ≤ off ∨ endU ≤ pa) (h1 : off + b < endU) :
    ¬ (pa ≤ off + b ∧ off + b < pa + 4) := fun ⟨hlo, hhi⟩ =>
  match hd with
  | Or.inl h => Nat.not_lt_of_ge h (Nat.lt_of_le_of_lt (Nat.le_add_right off b) hhi)
  | Or.inr h => Nat.not_lt_of_ge h (Nat.lt_of_le_of_lt hlo h1)
private theorem nat_u64_add1_of_lt {i0 : UInt64} {n j : Nat} (hj : j < n)
    (hbound : i0.toNat + n < 2 ^ 64) (h1 : (i0 + UInt64.ofNat j).toNat = i0.toNat + j) :
    (i0 + UInt64.ofNat j) + 1 = i0 + UInt64.ofNat (j + 1) := by
  have hj1Le : j + 1 ≤ n := Nat.succ_le_of_lt hj
  have hltSum : i0.toNat + (j + 1) < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (Nat.add_le_add_left hj1Le _) hbound
  have hltJ1 : j + 1 < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.le_add_left _ _) hltSum
  have hlt1 : i0.toNat + j + 1 < 2 ^ 64 := by rw [Nat.add_assoc]; exact hltSum
  apply UInt64.toNat.inj
  rw [UInt64.toNat_add, h1, UInt64.toNat_one, Nat.mod_eq_of_lt hlt1,
    UInt64.toNat_add, UInt64.toNat_ofNat', Nat.mod_eq_of_lt hltJ1, Nat.mod_eq_of_lt hltSum,
    Nat.add_assoc]
private theorem nat_sub1_succ_of_pos {n : Nat} (h : 0 < n) : n - 1 + 1 = n :=
  Nat.sub_add_cancel (Nat.succ_le_of_lt h)
private theorem nat_zero_add_sub1_succ {n : Nat} (h : 0 < n) : 0 + (n - 1 + 1) = n := by
  rw [Nat.zero_add]; exact nat_sub1_succ_of_pos h
private theorem inv_slots_agree_addr {ns : Nat} {w : MemWidth} {addr : MemAddrSpec}
    {wr : Array Bool} {hiA hiB : ByteArray} (hinv : memAddrInvariant addr wr ns = true)
    (hag : ∀ s : Slot, s.toNat < ns → wr.getD s.toNat false = false →
      getSlotD hiA s = getSlotD hiB s)
    (idxVal : UInt64) : evalAddrSlotD w addr hiA idxVal = evalAddrSlotD w addr hiB idxVal := by
  unfold memAddrInvariant at hinv; unfold evalAddrSlotD
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hinv
  rw [hag addr.sBase hinv.1.1 hinv.1.2]
  cases ho : addr.sOff? with | none => rfl | some sO =>
    rw [ho] at hinv; simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hinv
    dsimp only; rw [hag sO hinv.2.1 hinv.2.2]
private theorem inv_slots_agree_lim {ns : Nat} {lim : MemLim} {wr : Array Bool}
    {hiA hiB : ByteArray} (hinv : memLimInvariant lim wr ns = true)
    (hag : ∀ s : Slot, s.toNat < ns → wr.getD s.toNat false = false →
      getSlotD hiA s = getSlotD hiB s) : evalLimSlotD lim hiA = evalLimSlotD lim hiB := by
  cases lim with
  | imm _ => rfl
  | slot sL =>
    unfold memLimInvariant at hinv
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hinv
    exact hag sL hinv.1 hinv.2
private def IterPost (ns : Nat) (liveIn : Array (Array Bool)) (hdr exitOff k : Nat)
    (sIdx : Slot) (stEnd : MemSymState) (desc : MemKernelDesc) (hiStart hi0 hi1 mem0 mem1 :
    ByteArray) (i0 dstIdx0 dstStart srcStart : UInt64) (hmem0 : mem0.size < USize.size) : Prop :=
  (hi1.size = hi0.size ∧ mem1.size = mem0.size ∧
   getSlotD hi1 sIdx = i0 + UInt64.ofNat (k + 1) ∧
   (∀ sO, desc.sDstIdx? = some sO → getSlotD hi1 sO = dstIdx0 + UInt64.ofNat (k + 1))) ∧
  ((∀ sC cVal, desc.constFixup? = some (sC, cVal) → getSlotD hi1 sC = cVal) ∧
   (∀ s : Slot, s.toNat < ns → stEnd.written.getD s.toNat false = false →
     getSlotD hi1 s = getSlotD hiStart s) ∧
   (∀ s : Slot, s.toNat < ns → ((liveIn.getD hdr #[]).getD s.toNat false = true ∨
     (liveIn.getD exitOff #[]).getD s.toNat false = true) → s ≠ sIdx →
     (∀ sO, desc.sDstIdx? = some sO → s ≠ sO) →
     (∀ sC cVal, desc.constFixup? = some (sC, cVal) → s ≠ sC) →
     getSlotD hi1 s = getSlotD hiStart s)) ∧
  ((∀ valSrc, desc.op = .memset valSrc →
     ∃ hf : (USize.ofNat (dstStart.toNat + k * desc.width.bytes)).toNat +
         desc.width.bytes ≤ mem0.size,
       mem1 = storeWidthBA desc.width mem0 (USize.ofNat (dstStart.toNat + k * desc.width.bytes))
         (evalValSrcD valSrc hiStart) hf hmem0) ∧
   (∀ src, desc.op = .memcpy src →
     ∃ (hfD : (USize.ofNat (dstStart.toNat + k * desc.width.bytes)).toNat +
           desc.width.bytes ≤ mem0.size)
       (hfS : (USize.ofNat (srcStart.toNat + k * desc.width.bytes)).toNat +
           desc.width.bytes ≤ mem0.size),
       mem1 = storeWidthBA desc.width mem0 (USize.ofNat (dstStart.toNat + k * desc.width.bytes))
         (loadWidthBA desc.width mem0 (USize.ofNat (srcStart.toNat + k * desc.width.bytes))
           hfS hmem0) hfD hmem0) ∧
   (∀ src valSrc, desc.op = .copyFill src valSrc →
     ∃ (hfD : (USize.ofNat (dstStart.toNat + k * desc.width.bytes)).toNat +
           desc.width.bytes ≤ mem0.size)
       (hfS : (USize.ofNat (srcStart.toNat + k * desc.width.bytes)).toNat +
           desc.width.bytes ≤ mem0.size),
       let m1 := storeWidthBA desc.width mem0 (USize.ofNat (dstStart.toNat + k * desc.width.bytes))
         (loadWidthBA desc.width mem0 (USize.ofNat (srcStart.toNat + k * desc.width.bytes))
           hfS hmem0) hfD hmem0
       mem1 = storeWidthBA desc.width m1 (USize.ofNat (srcStart.toNat + k * desc.width.bytes))
         (evalValSrcD valSrc hiStart)
         (by dsimp only [m1]; rw [storeWidthBA_size]; exact hfS)
         (by dsimp only [m1]; rw [storeWidthBA_size]; exact hmem0)))
private def LoopData (P : Prog) (fn : FnInfo) (slice : Array Instr)
    (desc : MemKernelDesc) (hiStart memStart : ByteArray)
    (i0 dstIdx0 dstStart srcStart nU64 : UInt64) : Prop :=
  (memStart.size < USize.size ∧
   dstStart.toNat + nU64.toNat * desc.width.bytes ≤ memStart.size ∧
   (∀ src, MemOpHasSrc desc.op src →
     srcStart.toNat + nU64.toNat * desc.width.bytes ≤ memStart.size)) ∧
  (Prog.wf P = true ∧
   (∀ k, k < slice.size → fn.entry.toNat + k < P.code.size ∧
     P.code[fn.entry.toNat + k]? = slice[k]?) ∧
   fn.numSlots.toNat * 8 ≤ hiStart.size ∧ hiStart.size < USize.size) ∧
  ((desc.sDstIdx? = none → dstIdx0 = i0) ∧
   (∀ k, k < nU64.toNat → stepMemIdx desc.idx32 (i0 + UInt64.ofNat k) = i0 + UInt64.ofNat (k + 1)) ∧
   (∀ sO, desc.sDstIdx? = some sO → ∀ k, k < nU64.toNat →
     stepMemIdx desc.idx32 (dstIdx0 + UInt64.ofNat k) = dstIdx0 + UInt64.ofNat (k + 1))) ∧
  ((∀ k, k < nU64.toNat →
     evalAddrSlotD desc.width desc.dst hiStart
         (memSub1 desc.dstIdxSub1 (dstIdx0 + UInt64.ofNat k)) =
       dstStart + UInt64.ofNat (k * desc.width.bytes) ∧
     (dstStart + UInt64.ofNat (k * desc.width.bytes)).toNat =
       dstStart.toNat + k * desc.width.bytes ∧
     (dstStart + UInt64.ofNat (k * desc.width.bytes)).toUSize.toNat =
       dstStart.toNat + k * desc.width.bytes ∧
     dstStart.toNat + k * desc.width.bytes + desc.width.bytes ≤ memStart.size) ∧
   (∀ src, MemOpHasSrc desc.op src → ∀ k, k < nU64.toNat →
     evalAddrSlotD desc.width src hiStart (i0 + UInt64.ofNat k) =
       srcStart + UInt64.ofNat (k * desc.width.bytes) ∧
     (srcStart + UInt64.ofNat (k * desc.width.bytes)).toNat =
       srcStart.toNat + k * desc.width.bytes ∧
     (srcStart + UInt64.ofNat (k * desc.width.bytes)).toUSize.toNat =
       srcStart.toNat + k * desc.width.bytes ∧
     srcStart.toNat + k * desc.width.bytes + desc.width.bytes ≤ memStart.size))
private def LoopPost (P : Prog) (fn : FnInfo) (liveIn : Array (Array Bool))
    (desc : MemKernelDesc) (hiStart memStart : ByteArray)
    (i0 dstIdx0 dstStart srcStart nU64 : UInt64) (hmemS : memStart.size < USize.size)
    (fitD : dstStart.toNat + nU64.toNat * desc.width.bytes ≤ memStart.size)
    (fitS : ∀ src, MemOpHasSrc desc.op src →
      srcStart.toNat + nU64.toNat * desc.width.bytes ≤ memStart.size)
    (k rem : Nat) (hk : k + rem = nU64.toNat) (pc : USize) (hi mem : ByteArray)
    (hmemSz : mem.size = memStart.size) : Prop :=
  ∃ (pcEnd : USize) (hiEnd memEnd : ByteArray),
    (pcEnd.toNat = fn.entry.toNat + desc.exitOff ∧ LocalSteps P pc hi mem pcEnd hiEnd memEnd ∧
     hiEnd.size = hiStart.size ∧ memEnd.size = memStart.size) ∧
    (getSlotD hiEnd desc.sIdx = i0 + UInt64.ofNat nU64.toNat ∧
     (∀ sO, desc.sDstIdx? = some sO → getSlotD hiEnd sO = dstIdx0 + UInt64.ofNat nU64.toNat) ∧
     (∀ sC cVal, desc.constFixup? = some (sC, cVal) → getSlotD hiEnd sC = cVal) ∧
     (∀ s : Slot, s.toNat < fn.numSlots.toNat →
       (liveIn.getD desc.exitOff #[]).getD s.toNat false = true → s ≠ desc.sIdx →
       (∀ sO, desc.sDstIdx? = some sO → s ≠ sO) →
       (∀ sC cVal, desc.constFixup? = some (sC, cVal) → s ≠ sC) →
       getSlotD hiEnd s = getSlotD hiStart s)) ∧
    ((∀ valSrc, desc.op = .memset valSrc →
       memEnd = seqMemSetBA desc.width (evalValSrcD valSrc hiStart)
         (dstStart.toNat + k * desc.width.bytes) rem mem (hmemSz.symm ▸ hmemS)
         (by rw [hmemSz]; exact nat_fit_k hk fitD)) ∧
     (∀ src (hOp : desc.op = .memcpy src),
       memEnd = seqMemCpyBA desc.width (dstStart.toNat + k * desc.width.bytes)
         (srcStart.toNat + k * desc.width.bytes) rem mem (hmemSz.symm ▸ hmemS)
         (by rw [hmemSz]; exact nat_fit_k hk fitD)
         (by rw [hmemSz]; exact nat_fit_k hk (fitS src (by rw [hOp]; rfl)))) ∧
     (∀ src valSrc (hOp : desc.op = .copyFill src valSrc),
       memEnd = seqMemCopyFillBA desc.width (evalValSrcD valSrc hiStart)
         (dstStart.toNat + k * desc.width.bytes)
         (srcStart.toNat + k * desc.width.bytes) rem mem (hmemSz.symm ▸ hmemS)
         (by rw [hmemSz]; exact nat_fit_k hk fitD)
         (by rw [hmemSz]; exact nat_fit_k hk (fitS src (by rw [hOp]; rfl)))))
private theorem iter_post_step {ns : Nat} {liveIn : Array (Array Bool)}
    {hdr bodyOff exitOff k : Nat} {sIdx : Slot} {lim : MemLim} {inclusive isRotated : Bool}
    {hCmp? : Option Slot} {stEnd : MemSymState} {desc : MemKernelDesc}
    {hiStart hi0 hi1 mem0 mem1 : ByteArray} {i0 dstIdx0 dstStart srcStart : UInt64}
    {hmem0 : mem0.size < USize.size}
    (hv : ValidMemDesc ns liveIn hdr bodyOff exitOff sIdx lim inclusive isRotated hCmp? stEnd desc)
    (hinv0 : ∀ s : Slot, s.toNat < ns → stEnd.written.getD s.toNat false = false →
      getSlotD hi0 s = getSlotD hiStart s)
    (hidx0 : getSlotD hi0 sIdx = i0 + UInt64.ofNat k)
    (hdidx0 : getSlotD hi0 (desc.sDstIdx?.getD sIdx) = dstIdx0 + UInt64.ofNat k)
    (hstepI : stepMemIdx desc.idx32 (i0 + UInt64.ofNat k) = i0 + UInt64.ofNat (k + 1))
    (hstepD : ∀ sO, desc.sDstIdx? = some sO →
      stepMemIdx desc.idx32 (dstIdx0 + UInt64.ofNat k) = dstIdx0 + UInt64.ofNat (k + 1))
    (hinvStep : MemSymInv ns sIdx hi0 mem0 hmem0 stEnd hi1 mem1)
    (hdElem : evalAddrSlotD desc.width desc.dst hiStart
        (memSub1 desc.dstIdxSub1 (dstIdx0 + UInt64.ofNat k)) =
        dstStart + UInt64.ofNat (k * desc.width.bytes) ∧
      (dstStart + UInt64.ofNat (k * desc.width.bytes)).toNat =
        dstStart.toNat + k * desc.width.bytes ∧
      (dstStart + UInt64.ofNat (k * desc.width.bytes)).toUSize.toNat =
        dstStart.toNat + k * desc.width.bytes ∧
      dstStart.toNat + k * desc.width.bytes + desc.width.bytes ≤ mem0.size)
    (hsElem : ∀ src, MemOpHasSrc desc.op src →
      evalAddrSlotD desc.width src hiStart (i0 + UInt64.ofNat k) =
        srcStart + UInt64.ofNat (k * desc.width.bytes) ∧
      (srcStart + UInt64.ofNat (k * desc.width.bytes)).toNat =
        srcStart.toNat + k * desc.width.bytes ∧
      (srcStart + UInt64.ofNat (k * desc.width.bytes)).toUSize.toNat =
        srcStart.toNat + k * desc.width.bytes ∧
      srcStart.toNat + k * desc.width.bytes + desc.width.bytes ≤ mem0.size) :
    IterPost ns liveIn hdr exitOff k sIdx stEnd desc hiStart hi0 hi1 mem0 mem1 i0 dstIdx0 dstStart
      srcStart hmem0 := by
  have addrUsz : ∀ {addr start idx} {slot : Slot} {sub1 : Bool},
      memAddrInvariant addr stEnd.written ns = true →
      getSlotD hi0 slot = idx →
      evalAddrSlotD desc.width addr hiStart (memSub1 sub1 idx) =
        start + UInt64.ofNat (k * desc.width.bytes) →
      (start + UInt64.ofNat (k * desc.width.bytes)).toNat = start.toNat + k * desc.width.bytes →
      (start + UInt64.ofNat (k * desc.width.bytes)).toUSize.toNat =
        start.toNat + k * desc.width.bytes →
      (evalAddrSlotD desc.width addr hi0 (memSub1 sub1 (getSlotD hi0 slot))).toUSize =
        USize.ofNat (start.toNat + k * desc.width.bytes) ∧
      (USize.ofNat (start.toNat + k * desc.width.bytes)).toNat =
        start.toNat + k * desc.width.bytes := by
    intro addr start idx slot sub1 hI hg heq hnat husz
    have hA : evalAddrSlotD desc.width addr hi0 (memSub1 sub1 (getSlotD hi0 slot)) =
        start + UInt64.ofNat (k * desc.width.bytes) := by
      rw [hg, inv_slots_agree_addr (w := desc.width) hI hinv0]; exact heq
    have hU : (evalAddrSlotD desc.width addr hi0 (memSub1 sub1 (getSlotD hi0 slot))).toUSize =
        USize.ofNat (start.toNat + k * desc.width.bytes) := by
      rw [hA, ← hnat]; exact usize_ofNat_eq_u64_toUSize (husz.trans hnat.symm)
    exact ⟨hU, by rw [← hU, hA]; exact husz⟩
  obtain ⟨w, dstIdx, dstAddr, op, hsw, hdi, hda, hop, hfitM, heff⟩ := hinvStep.memInv.2 hv.stored
  rw [hv.swEq] at hsw; rw [hv.diEq] at hdi; rw [hv.daEq] at hda; rw [hv.opEq] at hop
  cases Option.some.inj hsw; cases Option.some.inj hdi
  cases Option.some.inj hda; cases Option.some.inj hop
  have hsub1 := hv.sub1Eq; revert hfitM heff; rw [hsub1]; intro hfitM heff
  obtain ⟨hdUsz, hdUszNat⟩ :=
    addrUsz (sub1 := desc.dstIdxSub1) hv.dstInv hdidx0 hdElem.1 hdElem.2.1 hdElem.2.2.1
  refine ⟨⟨hinvStep.hiSz, hinvStep.memSz, ?_, ?_⟩,
    ⟨?_, fun s hs hu => (hinvStep.unwr s hs hu).trans (hinv0 s hs hu), ?_⟩, ⟨?_, ?_, ?_⟩⟩
  · have h := hinvStep.sem sIdx hv.sIdxLt; rw [hv.sIdxNext] at h; dsimp only [MemSymValSem] at h
    rw [hidx0] at h; exact h.2.trans hstepI
  · intro sO hO; rcases hv.dstIdxProp with hN | ⟨_, hS, _, hLt, hNx⟩
    · rw [hN] at hO; cases hO
    · rw [hS] at hO; cases Option.some.inj hO
      have h := hinvStep.sem sO hLt; rw [hNx] at h; dsimp only [MemSymValSem] at h
      rw [(by simpa [hS] using hdidx0 : getSlotD hi0 sO = dstIdx0 + UInt64.ofNat k)] at h
      exact h.2.trans (hstepD _ hS)
  · intro sC cVal hF; obtain ⟨hsCLt, _, _, _, hConst, _⟩ := hv.fixOk sC cVal hF
    have h := hinvStep.sem sC hsCLt; rw [hConst] at h; exact h
  · intro s hs hlv hneI hneO hneC
    rcases hv.wrLiveOk s.toNat hs with hu | hi | ⟨sO, hO, hvO⟩ | ⟨sC, cVal, hC, hvC⟩ | ⟨hdH, hdE⟩
    · exact (hinvStep.unwr s hs hu).trans (hinv0 s hs hu)
    · exact absurd (UInt16.toNat.inj hi) hneI
    · exact absurd (UInt16.toNat.inj hvO) (hneO sO hO)
    · exact absurd (UInt16.toNat.inj hvC) (hneC sC cVal hC)
    · rcases hlv with h1 | h2; (· rw [hdH] at h1; cases h1); rw [hdE] at h2; cases h2
  · intro valSrc hOp
    rw [hOp] at heff; dsimp only [MemStoredEffect] at heff
    have hvEq : evalValSrcD valSrc hi0 = evalValSrcD valSrc hiStart := by
      have hInvV := hv.opInv; rw [hOp] at hInvV; cases valSrc with
      | const _ => rfl
      | slot sV =>
        dsimp only [memOpInvariant] at hInvV
        rw [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hInvV
        exact hinv0 sV hInvV.1 hInvV.2
    rw [hvEq] at heff; revert hfitM heff; rw [hdUsz]; intro hfitM heff; exact ⟨hfitM, heff⟩
  · intro src hOp
    have hHas : MemOpHasSrc desc.op src := (by rw [hOp]; rfl); have hsE := hsElem src hHas
    obtain ⟨hsUsz, _⟩ :=
      addrUsz (sub1 := false) (memOpInvariant_src hv.opInv hHas)
        hidx0 hsE.1 hsE.2.1 hsE.2.2.1
    simp only [memSub1, Bool.false_eq_true, ↓reduceIte] at hsUsz
    rw [hOp] at heff; dsimp only [MemStoredEffect] at heff; obtain ⟨hfitS0, heff⟩ := heff
    revert hfitM hfitS0 heff; rw [hdUsz, hsUsz]; intro hfitM hfitS0 heff
    exact ⟨hfitM, hfitS0, heff⟩
  · intro src valSrc hOp
    have hHas : MemOpHasSrc desc.op src := (by rw [hOp]; rfl); have hsE := hsElem src hHas
    obtain ⟨hsUsz, _⟩ :=
      addrUsz (sub1 := false) (memOpInvariant_src hv.opInv hHas)
        hidx0 hsE.1 hsE.2.1 hsE.2.2.1
    simp only [memSub1, Bool.false_eq_true, ↓reduceIte] at hsUsz
    rw [hOp] at heff; dsimp only [MemStoredEffect] at heff; obtain ⟨hfitS0, heff⟩ := heff
    have hvEq : evalValSrcD valSrc hi0 = evalValSrcD valSrc hiStart := by
      cases valSrc with
      | const _ => rfl
      | slot sV =>
        have hFS := memOpInvariant_fillSlot (by rw [← hOp]; exact hv.opInv)
        exact hinv0 sV hFS.1 hFS.2
    rw [hvEq] at heff
    have hcongrCF : ∀ {d1 d2 s1 s2 : USize} (hd : d1 = d2) (hs : s1 = s2)
        (h1d h1s h1s' h1z h2d h2s h2s' h2z),
        storeWidthBA desc.width
          (storeWidthBA desc.width mem0 d1 (loadWidthBA desc.width mem0 s1 h1s hmem0) h1d hmem0)
          s1 (evalValSrcD valSrc hiStart) h1s' h1z =
        storeWidthBA desc.width
          (storeWidthBA desc.width mem0 d2 (loadWidthBA desc.width mem0 s2 h2s hmem0) h2d hmem0)
          s2 (evalValSrcD valSrc hiStart) h2s' h2z := by
      rintro _ _ _ _ rfl rfl _ _ _ _ _ _ _ _; rfl
    exact ⟨hdUsz ▸ hfitM, hsUsz ▸ hfitS0, heff.trans (hcongrCF hdUsz hsUsz _ _ _ _ _ _ _ _)⟩
section LoopInd
variable {P : Prog} {fn : FnInfo} {slice : Array Instr} {liveIn : Array (Array Bool)}
  {desc : MemKernelDesc} {hiStart memStart : ByteArray} {i0 dstIdx0 dstStart srcStart nU64 : UInt64}
private theorem loop_iter_fits {hdr bodyOff exitOff k : Nat} {sIdx : Slot} {lim : MemLim}
    {inclusive isRotated : Bool} {hCmp? : Option Slot} {stEnd : MemSymState} {hi mem : ByteArray}
    (ld : LoopData P fn slice desc hiStart memStart i0 dstIdx0 dstStart srcStart nU64)
    (hv : ValidMemDesc fn.numSlots.toNat liveIn hdr bodyOff exitOff sIdx lim inclusive isRotated
      hCmp? stEnd desc)
    (hkLt : k < nU64.toNat) (hmemSz : mem.size = memStart.size)
    (hidx : getSlotD hi desc.sIdx = i0 + UInt64.ofNat k)
    (hdidx : getSlotD hi (desc.sDstIdx?.getD desc.sIdx) = dstIdx0 + UInt64.ofNat k)
    (hinv0 : ∀ s : Slot, s.toNat < fn.numSlots.toNat → stEnd.written.getD s.toNat false = false →
      getSlotD hi s = getSlotD hiStart s) :
    ((evalAddrSlotD desc.width desc.dst hi
        (memSub1 desc.dstIdxSub1 (getSlotD hi (desc.sDstIdx?.getD sIdx)))).toUSize.toNat +
      desc.width.bytes ≤ mem.size) ∧
    (∀ src, MemOpHasSrc desc.op src →
      (evalAddrSlotD desc.width src hi (getSlotD hi sIdx)).toUSize.toNat +
        desc.width.bytes ≤ mem.size) := by
  have hdE := ld.2.2.2.1 k hkLt
  refine ⟨by rw [← hv.sIdxEq, hdidx, inv_slots_agree_addr (w := desc.width) hv.dstInv hinv0,
      hdE.1, hdE.2.2.1, hmemSz]; exact hdE.2.2.2,
    fun src hOp => by
      have hsE := ld.2.2.2.2 src hOp k hkLt; have hI := memOpInvariant_src hv.opInv hOp
      rw [← hv.sIdxEq, hidx, inv_slots_agree_addr (w := desc.width) hI hinv0,
        hsE.1, hsE.2.2.1, hmemSz]
      exact hsE.2.2.2⟩
private theorem hcmp_dead_unrot {hdr : Nat} {hinfo : MemHeaderInfo} {stEnd : MemSymState}
    (heval : evalMemBody fn.entry.toNat slice hinfo.sIdx hdr false slice.size hinfo.bodyOff
      (initMemSymState fn.numSlots.toNat hinfo.hCmp?) = some stEnd)
    (hv : ValidMemDesc fn.numSlots.toNat liveIn hdr hinfo.bodyOff hinfo.exitOff hinfo.sIdx
      hinfo.lim hinfo.inclusive false hinfo.hCmp? stEnd desc)
    {hc : Slot} (hC : hinfo.hCmp? = some hc) :
    (liveIn.getD desc.exitOff #[]).getD hc.toNat false = false := by
  obtain ⟨hcLt, hneI, hneO, _⟩ := hv.hCmpOk hc hC
  have hwrInit : (initMemSymState fn.numSlots.toNat hinfo.hCmp?).written.getD hc.toNat false =
      true := by
    unfold initMemSymState; rw [hC]; dsimp only; rw [if_true_eq hcLt]
    simpa using array_getD_setBang (Array.replicate fn.numSlots.toNat false)
      hc.toNat hc.toNat true false (by simp [Array.size_replicate]; exact hcLt)
  have hinitSz : (initMemSymState fn.numSlots.toNat hinfo.hCmp?).slots.size = fn.numSlots.toNat ∧
      (initMemSymState fn.numSlots.toNat hinfo.hCmp?).written.size = fn.numSlots.toNat := by
    unfold initMemSymState; rw [hC]; dsimp only; rw [if_true_eq hcLt]
    simp [Array.size_ofFn, Array.size_replicate]
  have hwrEnd := (evalMemBody_trace hinitSz heval).2.2.1 hc.toNat hwrInit
  rcases hv.wrLiveOk hc.toNat hcLt with hu | hi | ⟨sO, hO, hvO⟩ | ⟨_, _, hF, _⟩ | ⟨_, hdE⟩
  · rw [hwrEnd] at hu; cases hu
  · exact absurd (UInt16.toNat.inj hi) hneI
  · exact absurd (UInt16.toNat.inj hvO) (hneO sO hO)
  · rw [hv.fixUnrot rfl] at hF; cases hF
  · rw [hv.exitEq]; exact hdE
private theorem loopPost_succ {hdr exitOff k r : Nat} {sIdx : Slot} {stEnd : MemSymState}
    {pc pcN : USize} {hi mem hiN memN : ByteArray} {hmemSz : mem.size = memStart.size}
    {hmemN : memN.size = memStart.size} {hk : k + (r + 1) = nU64.toNat}
    (ld : LoopData P fn slice desc hiStart memStart i0 dstIdx0 dstStart srcStart nU64)
    (hsteps1 : LocalSteps P pc hi mem pcN hiN memN)
    (ip : IterPost fn.numSlots.toNat liveIn hdr exitOff k sIdx stEnd desc hiStart hi hiN mem memN
      i0 dstIdx0 dstStart srcStart (hmemSz.symm ▸ ld.1.1))
    (hpR : LoopPost P fn liveIn desc hiStart memStart i0 dstIdx0 dstStart srcStart nU64
      ld.1.1 ld.1.2.1 ld.1.2.2 (k + 1) r (nat_add1_r_of_sum hk) pcN hiN memN hmemN) :
    LoopPost P fn liveIn desc hiStart memStart i0 dstIdx0 dstStart srcStart nU64
      ld.1.1 ld.1.2.1 ld.1.2.2 k (r + 1) hk pc hi mem hmemSz := by
  obtain ⟨pcE, hiE, memE, ⟨hpcE, hstepsR, hhiE, hmemE⟩, hSlE, hSetE, hCpyE, hCfE⟩ := hpR
  refine ⟨pcE, hiE, memE, ⟨hpcE, .trans hsteps1 hstepsR, hhiE, hmemE⟩, hSlE,
    fun valSrc hOp => ?_, fun src hOp => ?_, fun src valSrc hOp => ?_⟩
  · obtain ⟨_, hm1⟩ := ip.2.2.1 valSrc hOp
    rw [hSetE valSrc hOp]
    exact (seqMemSetBA_congr
      ((congrArg (dstStart.toNat + ·) (Nat.succ_mul k _)).trans (Nat.add_assoc ..).symm)
      rfl hm1).trans rfl
  · obtain ⟨_, _, hm1⟩ := ip.2.2.2.1 src hOp
    rw [hCpyE src hOp]
    exact (seqMemCpyBA_congr
      ((congrArg (dstStart.toNat + ·) (Nat.succ_mul k _)).trans (Nat.add_assoc ..).symm)
      ((congrArg (srcStart.toNat + ·) (Nat.succ_mul k _)).trans (Nat.add_assoc ..).symm)
      rfl hm1).trans rfl
  · obtain ⟨_, _, hm1⟩ := ip.2.2.2.2 src valSrc hOp
    rw [hCfE src valSrc hOp]
    exact (seqMemCopyFillBA_congr rfl
      ((congrArg (dstStart.toNat + ·) (Nat.succ_mul k _)).trans (Nat.add_assoc ..).symm)
      ((congrArg (srcStart.toNat + ·) (Nat.succ_mul k _)).trans (Nat.add_assoc ..).symm)
      rfl hm1).trans rfl
private theorem memKernel_unrot_loop {hdr : Nat} {hinfo : MemHeaderInfo} {stEnd : MemSymState}
    (ld : LoopData P fn slice desc hiStart memStart i0 dstIdx0 dstStart srcStart nU64)
    (hmemL : hinfo ∈ matchMemHeaders? fn.entry.toNat slice hdr)
    (heval : evalMemBody fn.entry.toNat slice hinfo.sIdx hdr false slice.size hinfo.bodyOff
      (initMemSymState fn.numSlots.toNat hinfo.hCmp?) = some stEnd)
    (hv : ValidMemDesc fn.numSlots.toNat liveIn hdr hinfo.bodyOff hinfo.exitOff hinfo.sIdx
      hinfo.lim hinfo.inclusive false hinfo.hCmp? stEnd desc)
    (hcondT : ∀ k, k < nU64.toNat →
      loopCond hinfo.inclusive (i0 + UInt64.ofNat k) (evalLimSlotD hinfo.lim hiStart) = true)
    (hcondF : loopCond hinfo.inclusive (i0 + UInt64.ofNat nU64.toNat)
      (evalLimSlotD hinfo.lim hiStart) = false) :
    ∀ (rem k : Nat) (hk : k + rem = nU64.toNat) (pc : USize) (hi mem : ByteArray)
      (_hpc : pc.toNat = fn.entry.toNat + hdr) (_hhiSz : hi.size = hiStart.size)
      (hmemSz : mem.size = memStart.size) (_hidx : getSlotD hi desc.sIdx = i0 + UInt64.ofNat k)
      (_hdidx : getSlotD hi (desc.sDstIdx?.getD desc.sIdx) = dstIdx0 + UInt64.ofNat k)
      (_hinv0 : ∀ s : Slot, s.toNat < fn.numSlots.toNat → stEnd.written.getD s.toNat false = false →
        getSlotD hi s = getSlotD hiStart s)
      (_hlive0 : ∀ s : Slot, s.toNat < fn.numSlots.toNat →
        (liveIn.getD desc.exitOff #[]).getD s.toNat false = true → s ≠ desc.sIdx →
        (∀ sO, desc.sDstIdx? = some sO → s ≠ sO) → getSlotD hi s = getSlotD hiStart s),
      LoopPost P fn liveIn desc hiStart memStart i0 dstIdx0 dstStart srcStart nU64
        ld.1.1 ld.1.2.1 ld.1.2.2 k rem hk pc hi mem hmemSz := by
  have ld' := ld
  obtain ⟨⟨hmemS, _, _⟩, ⟨hwf, hcode, hns, hhiS⟩, ⟨hdst0Eq, hstepI, hstepD⟩, hdElem, hsElem⟩ := ld'
  intro rem; induction rem with
  | zero =>
    intro k hk pc hi mem hpc hhiSz hmemSz hidx hdidx hinv0 hlive0
    have hkEq : k = nU64.toNat := hk; subst hkEq
    obtain ⟨_, _, _, pc', hi', hpc', hsteps, hhi'Sz, hag⟩ := matchMemHeaders?_exec hwf hcode
      (hhiSz.symm ▸ hns) (hhiSz.symm ▸ hhiS) (hmemSz.symm ▸ hmemS) hmemL
      hv.sIdxLt hv.lim_lt (fun hc hC => (hv.hCmpOk hc hC).1) hpc
    rw [show loopCond hinfo.inclusive (getSlotD hi hinfo.sIdx) (evalLimSlotD hinfo.lim hi) =
        false from by rw [← hv.sIdxEq, hidx, inv_slots_agree_lim hv.limInv hinv0]; exact hcondF]
      at hpc'
    simp only [Bool.false_eq_true, ↓reduceIte, ← hv.exitEq] at hpc'
    refine ⟨pc', hi', mem, ⟨hpc', hsteps, hhi'Sz.trans hhiSz, hmemSz⟩,
      ⟨(hag desc.sIdx (hv.sIdxEq.symm ▸ hv.sIdxLt)
        (fun h => (hv.hCmpOk _ h).2.1 hv.sIdxEq)).trans hidx,
       fun sO hO => ?_, (fun _ _ hF => by rw [hv.fixUnrot rfl] at hF; cases hF),
       fun s hs hlv hneI hneO _ =>
         (hag s hs (fun h => by rw [hcmp_dead_unrot heval hv h] at hlv; cases hlv)).trans
           (hlive0 s hs hlv hneI hneO)⟩,
      fun _ _ => rfl, fun _ _ => rfl, fun _ _ _ => rfl⟩
    rcases hv.dstIdxProp with hN | ⟨_, hS, _, hL, _⟩
    · rw [hN] at hO; cases hO
    · rw [hS] at hO; cases Option.some.inj hO
      rw [hag sO hL (fun h => (hv.hCmpOk sO h).2.2.1 sO hS rfl)]; simpa [hS] using hdidx
  | succ r ih =>
    intro k hk pc hi mem hpc hhiSz hmemSz hidx hdidx hinv0 hlive0
    have hkLt : k < nU64.toNat := nat_j_lt_of_sum hk
    have hmem0 : mem.size < USize.size := hmemSz.symm ▸ hmemS
    obtain ⟨hhdrLt, _, _, pcB, hiB, hpcB, hstepH, hhiBSz, hagH⟩ := matchMemHeaders?_exec hwf
      hcode (hhiSz.symm ▸ hns) (hhiSz.symm ▸ hhiS) hmem0 hmemL hv.sIdxLt hv.lim_lt
      (fun hc hC => (hv.hCmpOk hc hC).1) hpc
    rw [show loopCond hinfo.inclusive (getSlotD hi hinfo.sIdx) (evalLimSlotD hinfo.lim hi) =
        true from by
          rw [← hv.sIdxEq, hidx, inv_slots_agree_lim hv.limInv hinv0]; exact hcondT k hkLt] at hpcB
    simp only [↓reduceIte] at hpcB
    obtain ⟨hdstFit, hsrcFit⟩ := loop_iter_fits ld hv hkLt hmemSz hidx hdidx hinv0
    obtain ⟨pcNext, hiNext, memNext, hpcNext, hstepsB, hinvEnd⟩ :=
      evalMemBody_exec hwf hhdrLt hcode (hhiSz.symm ▸ hns) (hhiSz.symm ▸ hhiS) hmem0
        (initMemSymState_inv hv.nsLe hhiBSz hmem0 hagH) heval hv.stored hv.swEq hv.diEq hv.daEq
        hv.sub1Eq hv.opEq hdstFit hsrcFit pcB hpcB
    have hsteps1 : LocalSteps P pc hi mem pcNext hiNext memNext := by
      rcases hstepsB with ⟨rfl, rfl, rfl, _⟩ | hloc; · exact hstepH
      exact .trans hstepH hloc
    have hdE := hdElem k hkLt
    have ip := iter_post_step (hmem0 := hmem0) hv hinv0 (hv.sIdxEq ▸ hidx) (hv.sIdxEq ▸ hdidx)
      (hstepI k hkLt) (fun sO hO => hstepD sO hO k hkLt) hinvEnd
      ⟨hdE.1, hdE.2.1, hdE.2.2.1, hmemSz.symm ▸ hdE.2.2.2⟩
      (fun src hOp => let hsE := hsElem src hOp k hkLt
        ⟨hsE.1, hsE.2.1, hsE.2.2.1, hmemSz.symm ▸ hsE.2.2.2⟩)
    have ip' := ip; obtain ⟨⟨ipHi, ipMem, ipI1, ipD1⟩, ⟨_, ipUnwr, ipLive⟩, _⟩ := ip'
    have hI1' : getSlotD hiNext desc.sIdx = i0 + UInt64.ofNat (k + 1) := hv.sIdxEq.symm ▸ ipI1
    have hdidx1 : getSlotD hiNext (desc.sDstIdx?.getD desc.sIdx) =
        dstIdx0 + UInt64.ofNat (k + 1) := by
      cases hsd : desc.sDstIdx? with
      | none => rw [hdst0Eq hsd]; simpa [hsd] using hI1'
      | some sO => simpa [hsd] using ipD1 sO hsd
    exact loopPost_succ ld hsteps1 ip (ih (k + 1) (nat_add1_r_of_sum hk) pcNext hiNext memNext
      hpcNext (ipHi.trans hhiSz) (ipMem.trans hmemSz) hI1' hdidx1 ipUnwr
      (fun s hs hlv hneI hneO => ipLive s hs (Or.inr (hv.exitEq ▸ hlv)) (hv.sIdxEq ▸ hneI) hneO
        (fun _ _ hF => by rw [hv.fixUnrot rfl] at hF; cases hF)))
private theorem memKernel_rot_loop {hdr latch : Nat} {linfo : MemRotLatchInfo}
    {stBody stEnd : MemSymState}
    (ld : LoopData P fn slice desc hiStart memStart i0 dstIdx0 dstStart srcStart nU64)
    (hm : matchMemRotLatch? fn.entry.toNat slice hdr latch = some linfo)
    (heval : evalMemBody fn.entry.toNat slice linfo.sIdx linfo.latchOff true slice.size hdr
      (initMemSymState fn.numSlots.toNat none) = some stBody)
    (hsym : stepMemRotLatchSym linfo stBody = some stEnd)
    (hv : ValidMemDesc fn.numSlots.toNat liveIn hdr hdr linfo.exitOff linfo.sIdx
      linfo.lim linfo.inclusive true linfo.hCmp? stEnd desc)
    (hcondT : ∀ k, k + 1 < nU64.toNat →
      loopCond linfo.inclusive (i0 + UInt64.ofNat (k + 1)) (evalLimSlotD linfo.lim hiStart) = true)
    (hcondF : loopCond linfo.inclusive (i0 + UInt64.ofNat nU64.toNat)
      (evalLimSlotD linfo.lim hiStart) = false) :
    ∀ (rem k : Nat) (hk : k + (rem + 1) = nU64.toNat) (pc : USize) (hi mem : ByteArray)
      (_hpc : pc.toNat = fn.entry.toNat + hdr) (_hhiSz : hi.size = hiStart.size)
      (hmemSz : mem.size = memStart.size) (_hidx : getSlotD hi desc.sIdx = i0 + UInt64.ofNat k)
      (_hdidx : getSlotD hi (desc.sDstIdx?.getD desc.sIdx) = dstIdx0 + UInt64.ofNat k)
      (_hinv0 : ∀ s : Slot, s.toNat < fn.numSlots.toNat → stEnd.written.getD s.toNat false = false →
        getSlotD hi s = getSlotD hiStart s),
      LoopPost P fn liveIn desc hiStart memStart i0 dstIdx0 dstStart srcStart nU64
        ld.1.1 ld.1.2.1 ld.1.2.2 k (rem + 1) hk pc hi mem hmemSz := by
  have ld' := ld
  obtain ⟨⟨hmemS, _, _⟩, ⟨hwf, hcode, hns, hhiS⟩, ⟨hdst0Eq, hstepI, hstepD⟩, hdElem, hsElem⟩ := ld'
  let BodySt := stBody.stored = true ∧ stBody.storeWidth? = some desc.width ∧
      stBody.dstIdx? = some (desc.sDstIdx?.getD linfo.sIdx) ∧ stBody.dstAddr? = some desc.dst ∧
      stBody.dstIdxSub1 = desc.dstIdxSub1 ∧ stBody.op? = some desc.op
  have hbodySt : BodySt := by
    have hszB := evalMemBody_trace (ns := fn.numSlots.toNat)
      ⟨Array.size_ofFn, Array.size_replicate⟩ heval
    have fromSet : ∀ {s v}, stBody.setSlot s v = some stEnd → BodySt := fun h =>
      let hp := setSlot_props ⟨hszB.1, hszB.2.1⟩ h
      ⟨hp.2.2.2.2.1.symm.trans hv.stored, hp.2.2.2.2.2.1.symm.trans hv.swEq,
       hp.2.2.2.2.2.2.1.symm.trans hv.diEq, hp.2.2.2.2.2.2.2.1.symm.trans hv.daEq,
       hp.2.2.2.2.2.2.2.2.1.symm.trans hv.sub1Eq,
       hp.2.2.2.2.2.2.2.2.2.1.symm.trans hv.opEq⟩
    unfold stepMemRotLatchSym at hsym; split at hsym
    · split at hsym; rotate_left; cases hsym
      exact fromSet hsym
    · cases hhc : linfo.hCmp? with
      | none =>
        rw [hhc] at hsym; cases Option.some.inj hsym
        exact ⟨hv.stored, hv.swEq, hv.diEq, hv.daEq, hv.sub1Eq, hv.opEq⟩
      | some _ => rw [hhc] at hsym; exact fromSet hsym
  have hlatchLt := matchMemRotLatch?_latch_lt hm
  have hstepOne : ∀ (k : Nat) (hkLt : k < nU64.toNat) (pc : USize) (hi mem : ByteArray)
      (_hpc : pc.toNat = fn.entry.toNat + hdr) (_hhiSz : hi.size = hiStart.size)
      (hmemSz : mem.size = memStart.size) (_hidx : getSlotD hi desc.sIdx = i0 + UInt64.ofNat k)
      (_hdidx : getSlotD hi (desc.sDstIdx?.getD desc.sIdx) = dstIdx0 + UInt64.ofNat k)
      (_hinv0 : ∀ s : Slot, s.toNat < fn.numSlots.toNat → stEnd.written.getD s.toNat false = false →
        getSlotD hi s = getSlotD hiStart s),
      ∃ (pcNext : USize) (hiNext memNext : ByteArray),
        pcNext.toNat = fn.entry.toNat +
          (if loopCond linfo.inclusive (i0 + UInt64.ofNat (k + 1)) (evalLimSlotD linfo.lim hiStart)
           then hdr else linfo.exitOff) ∧ LocalSteps P pc hi mem pcNext hiNext memNext ∧
        IterPost fn.numSlots.toNat liveIn hdr linfo.exitOff k linfo.sIdx stEnd desc hiStart
          hi hiNext mem memNext i0 dstIdx0 dstStart srcStart (hmemSz.symm ▸ hmemS) := by
    intro k hkLt pc hi mem hpc hhiSz hmemSz hidx hdidx hinv0
    have hmem0 : mem.size < USize.size := hmemSz.symm ▸ hmemS
    obtain ⟨hdstFit, hsrcFit⟩ := loop_iter_fits ld hv hkLt hmemSz hidx hdidx hinv0
    obtain ⟨pcL, hiL, memL, hpcL, hstepsB, hinvB⟩ :=
      evalMemBody_exec hwf hlatchLt hcode (hhiSz.symm ▸ hns) (hhiSz.symm ▸ hhiS) hmem0
        (initMemSymState_inv hv.nsLe rfl hmem0 (fun _ _ _ => rfl)) heval hbodySt.1 hbodySt.2.1
        hbodySt.2.2.1 hbodySt.2.2.2.1 hbodySt.2.2.2.2.1 hbodySt.2.2.2.2.2 hdstFit hsrcFit pc hpc
    obtain ⟨_, _, _, pcNext, hiNext, hpcNext, hstepL, hinvEnd⟩ :=
      matchMemRotLatch?_exec hwf hcode (hhiSz.symm ▸ hns) (hhiSz.symm ▸ hhiS) hmem0
        hm hsym hinvB hv.sIdxLt hv.lim_lt (fun hc hC => (hv.hCmpOk hc hC).1) hpcL
    have hdE := hdElem k hkLt
    have ip := iter_post_step (hmem0 := hmem0) hv hinv0 (hv.sIdxEq ▸ hidx) (hv.sIdxEq ▸ hdidx)
      (hstepI k hkLt) (fun sO hO => hstepD sO hO k hkLt) hinvEnd
      ⟨hdE.1, hdE.2.1, hdE.2.2.1, hmemSz.symm ▸ hdE.2.2.2⟩
      (fun src hOp => let hsE := hsElem src hOp k hkLt
        ⟨hsE.1, hsE.2.1, hsE.2.2.1, hmemSz.symm ▸ hsE.2.2.2⟩)
    rw [ip.1.2.2.1, inv_slots_agree_lim hv.limInv ip.2.1.2.1] at hpcNext
    refine ⟨pcNext, hiNext, memL, hpcNext, ?_, ip⟩
    rcases hstepsB with ⟨rfl, rfl, rfl, _⟩ | hloc; · exact hstepL
    exact .trans hloc hstepL
  intro rem; induction rem with
  | zero =>
    intro k hk pc hi mem hpc hhiSz hmemSz hidx hdidx hinv0; have hk1 : k + 1 = nU64.toNat := hk
    obtain ⟨pcE, hiE, memE, hpcE, hsteps1, ip⟩ :=
      hstepOne k (nat_j_lt_of_sum hk) pc hi mem hpc hhiSz hmemSz hidx hdidx hinv0
    obtain ⟨⟨ipHi, ipMem, ipI1, ipD1⟩, ⟨ipF1, _, ipLive⟩, ipSet, ipCpy, ipCf⟩ := ip
    rw [hk1, hcondF] at hpcE; simp only [Bool.false_eq_true, ↓reduceIte, ← hv.exitEq] at hpcE
    exact ⟨pcE, hiE, memE, ⟨hpcE, hsteps1, ipHi.trans hhiSz, ipMem.trans hmemSz⟩,
      ⟨hk1 ▸ hv.sIdxEq.symm ▸ ipI1, fun sO hO => hk1 ▸ ipD1 sO hO, ipF1,
       fun s hs hlv hneI hneO hneC =>
         ipLive s hs (Or.inr (hv.exitEq ▸ hlv)) (hv.sIdxEq ▸ hneI) hneO hneC⟩,
      fun valSrc hOp => (ipSet valSrc hOp).2, fun src hOp => (ipCpy src hOp).2.2,
      fun src valSrc hOp => (ipCf src valSrc hOp).2.2⟩
  | succ r ih =>
    intro k hk pc hi mem hpc hhiSz hmemSz hidx hdidx hinv0
    obtain ⟨pcN, hiN, memN, hpcN, hsteps1, ip⟩ :=
      hstepOne k (nat_j_lt_of_sum hk) pc hi mem hpc hhiSz hmemSz hidx hdidx hinv0
    have ip' := ip; obtain ⟨⟨ipHi, ipMem, ipI1, ipD1⟩, ⟨_, ipUnwr, _⟩, _⟩ := ip'
    rw [hcondT k (nat_j1_lt_of_sum hk)] at hpcN; simp only [↓reduceIte] at hpcN
    have hI1' : getSlotD hiN desc.sIdx = i0 + UInt64.ofNat (k + 1) := hv.sIdxEq.symm ▸ ipI1
    have hdidx1 : getSlotD hiN (desc.sDstIdx?.getD desc.sIdx) =
        dstIdx0 + UInt64.ofNat (k + 1) := by
      cases hsd : desc.sDstIdx? with
      | none => rw [hdst0Eq hsd]; simpa [hsd] using hI1'
      | some sO => simpa [hsd] using ipD1 sO hsd
    exact loopPost_succ ld hsteps1 ip (ih (k + 1) (nat_j1_sum hk) pcN hiN memN hpcN
      (ipHi.trans hhiSz) (ipMem.trans hmemSz) hI1' hdidx1 ipUnwr)
end LoopInd
/-! ## 7. Public Soundness, Side-Table & `FrameLiveRel` Refinement Theorems -/
private theorem execMemKernelHi_to_core {desc : MemKernelDesc}
    {hi mem hi' mem' : ByteArray} {hhi : hi.size < USize.size}
    (hrun : execMemKernelHi desc hi mem hhi = .ok () hi' mem') :
    ∃ (hmem : mem.size < USize.size) (nU64 iEnd : UInt64),
      computeTripCount? (getSlotD hi desc.sIdx) (evalLimSlotD desc.lim hi)
        desc.inclusive desc.idx32 desc.isRotated = some (nU64, iEnd) ∧
      ((nU64 = 0 ∧ hi' = hi ∧ mem' = mem) ∨
       (nU64 ≠ 0 ∧ ∃ (hsIdx : Frame.SlotOk hi desc.sIdx)
         (hfix : memConstFixupOkU desc.constFixup? hi.usize = true)
         (dstIdx0 : UInt64) (hasDstUpd : Bool) (sO : Slot)
         (hsO : hasDstUpd = true → Frame.SlotOk hi sO) (oEnd : UInt64),
         dstIdx0 = getSlotD hi (desc.sDstIdx?.getD desc.sIdx) ∧
         (desc.sDstIdx? = none → hasDstUpd = false) ∧
         (∀ sO', desc.sDstIdx? = some sO' → hasDstUpd = true ∧ sO = sO' ∧
           oEnd = dstIdx0 + nU64 ∧ checkDstIdxWrap dstIdx0 nU64 desc.idx32 = true) ∧
         execMemKernelCore desc hi mem hhi hmem (getSlotD hi desc.sIdx)
           (getSlotD hi desc.dst.sBase) (evalOptSlotD desc.dst.sOff? hi) dstIdx0
           hasDstUpd sO hsIdx hsO hfix nU64 iEnd oEnd = .ok () hi' mem')) := by
  unfold execMemKernelHi at hrun
  by_cases hmem : mem.size < USize.size; rotate_left; rw [dite_eq_right hmem] at hrun; cases hrun
  rw [dite_eq_left hmem] at hrun; obtain ⟨hsIdx, hrun⟩ := withMemSlotHi_ok hrun
  split at hrun; rotate_left; cases hrun
  rename_i hfix; have hrun := withLimHi_ok desc.lim _ hrun
  obtain ⟨_, hrun⟩ := withMemSlotHi_ok hrun; have hrun := withMemOptSlotHi_ok hrun
  rw [withTripCount_eq] at hrun
  cases htc : computeTripCount? (getSlotD hi desc.sIdx) (evalLimSlotD desc.lim hi)
      desc.inclusive desc.idx32 desc.isRotated with
  | none => rw [htc] at hrun; cases hrun
  | some p =>
    rcases p with ⟨nU64, iEnd⟩
    rw [htc] at hrun; dsimp only at hrun
    by_cases hn0 : (nU64 == 0) = true
    · rw [ite_eq_left hn0] at hrun; cases hrun
      exact ⟨hmem, nU64, iEnd, rfl, Or.inl ⟨beq_iff_eq.mp hn0, rfl, rfl⟩⟩
    · rw [ite_eq_right hn0] at hrun
      have hn0' : nU64 ≠ 0 := fun h => hn0 (beq_iff_eq.mpr h)
      cases hsd : desc.sDstIdx? with
      | none =>
        rw [hsd] at hrun; dsimp only at hrun
        exact ⟨hmem, nU64, iEnd, rfl, Or.inr ⟨hn0', hsIdx, hfix, getSlotD hi desc.sIdx, false, 0,
          fun h => Bool.noConfusion h, 0, rfl, fun _ => rfl,
          (fun _ h => by cases h), hrun⟩⟩
      | some sO' =>
        rw [hsd] at hrun; dsimp only at hrun; obtain ⟨hso, hrun⟩ := withMemSlotHi_ok hrun
        by_cases hw : checkDstIdxWrap (getSlotD hi sO') nU64 desc.idx32 = true
        · rw [ite_eq_left hw] at hrun
          exact ⟨hmem, nU64, iEnd, rfl, Or.inr ⟨hn0', hsIdx, hfix, getSlotD hi sO', true, sO',
            fun _ => hso, getSlotD hi sO' + nU64, rfl, (fun h => by cases h),
            (fun _ h => by cases Option.some.inj h; exact ⟨rfl, rfl, rfl, hw⟩), hrun⟩⟩
        · rw [ite_eq_right hw] at hrun; cases hrun
private theorem execMemKernelHi_indScatter4_unpack {desc : MemKernelDesc}
    {hi mem hi' mem' : ByteArray} {hhi : hi.size < USize.size} (hsc : desc.isIndScatter4 = true)
    (hrun : execMemKernelHi desc hi mem hhi = .ok () hi' mem') :
    ∃ (hmem : mem.size < USize.size) (nU64 iEnd : UInt64),
      hi'.size = hi.size ∧ mem'.size = mem.size ∧
      computeTripCount? (getSlotD hi desc.sIdx) (evalLimSlotD desc.lim hi)
        desc.inclusive desc.idx32 desc.isRotated = some (nU64, iEnd) ∧
      ((nU64 = 0 ∧ hi' = hi ∧ mem' = mem) ∨
       (nU64 ≠ 0 ∧ ∃ src dstIdx0 srcStart,
         desc.op = .memcpy src ∧ dstIdx0 = getSlotD hi (desc.sDstIdx?.getD desc.sIdx) ∧
         (∀ sO, desc.sDstIdx? = some sO → checkDstIdxWrap dstIdx0 nU64 desc.idx32 = true) ∧
         (∃ hsrc : checkAddrRangeU64 mem.size.toUInt64 .w4 (getSlotD hi desc.sIdx) nU64
             (getSlotD hi src.sBase) 0 0 false false = some srcStart,
           let hfitS := checkAddrRangeU64_fit (w := .w4) hmem hsrc
           checkMemIndScatter4U mem.size.toUInt64 (getSlotD hi desc.dst.sBase)
             srcStart nU64 mem hmem hfitS = true ∧
           mem' = runMemIndScatter4U mem.size.toUInt64 (getSlotD hi desc.dst.sBase)
             (if desc.dst.sOff?.isSome then evalOptSlotD desc.dst.sOff? hi else src.disp)
             srcStart nU64 mem hmem rfl hfitS) ∧
         (∀ s : Slot, (∀ sO, desc.sDstIdx? = some sO → sO ≠ desc.sIdx) →
           (∀ sC cVal, desc.constFixup? = some (sC, cVal) → sC ≠ desc.sIdx ∧
             (∀ sO, desc.sDstIdx? = some sO → sC ≠ sO)) →
           getSlotD hi' s = applyKernelSlots desc iEnd dstIdx0 nU64 (getSlotD hi) s))) := by
  obtain ⟨hmem, nU64, iEnd, htc, hcore⟩ := execMemKernelHi_to_core hrun
  rcases hcore with ⟨hn0, rfl, rfl⟩ |
    ⟨hn0', hsIdx, hfix, dstIdx0, hasDstUpd, sO, hsO, oEnd, hdst0, hdstNone, hdstSome, hc⟩
  · exact ⟨hmem, nU64, iEnd, rfl, rfl, htc, Or.inl ⟨hn0, rfl, rfl⟩⟩
  unfold execMemKernelCore at hc; dsimp only at hc; rw [ite_eq_left hsc] at hc
  cases hop : desc.op with
  | memset _ | copyFill _ _ => rw [hop] at hc; cases hc
  | memcpy src =>
    rw [hop] at hc; dsimp only at hc; obtain ⟨_, hc⟩ := withMemSlotHi_ok hc
    obtain ⟨srcStart, hsarRaw, hc⟩ := withAddrRangeU64_ok hc
    have hsrc : checkAddrRangeU64 mem.size.toUInt64 .w4 (getSlotD hi desc.sIdx) nU64
        (getSlotD hi src.sBase) 0 0 false false = some srcStart := by
      rw [← mem_usize_toUInt64 hmem]; exact hsarRaw
    split at hc; rotate_left; cases hc
    rename_i hckRaw
    have hck : checkMemIndScatter4U mem.size.toUInt64 (getSlotD hi desc.dst.sBase)
        srcStart nU64 mem hmem (checkAddrRangeU64_fit (w := .w4) hmem hsrc) = true := by
      simpa only [mem_usize_toUInt64 hmem] using hckRaw
    obtain ⟨hmEq, hhi'Sz, hSlots⟩ := memFinishHi_unpack hsIdx hsO hfix hdstNone
      (fun sO' h => let p := hdstSome sO' h; ⟨p.1, p.2.1, p.2.2.1⟩) hc
    have hmEq' : runMemIndScatter4U mem.size.toUInt64 (getSlotD hi desc.dst.sBase)
        (if desc.dst.sOff?.isSome then evalOptSlotD desc.dst.sOff? hi else src.disp)
        srcStart nU64 mem hmem rfl (checkAddrRangeU64_fit (w := .w4) hmem hsrc) = mem' :=
      (runMemIndScatter4U_congr_sz rfl (mem_usize_toUInt64 hmem)).trans hmEq
    exact ⟨hmem, nU64, iEnd, hhi'Sz, by rw [← hmEq']; exact runMemIndScatter4U_size .., htc,
      Or.inr ⟨hn0', src, dstIdx0, srcStart, rfl, hdst0, fun sO' h => (hdstSome sO' h).2.2.2,
        ⟨hsrc, hck, hmEq'.symm⟩, hSlots⟩⟩
private theorem sc4_mask_step {maskIdx : UInt64} {idx32 : Bool}
    (hm : (if maskIdx == 0xffffffff then some true
           else if maskIdx == 0xffffffffffffffff then some false else none) = some idx32)
    (x : UInt64) : (x + 1) &&& maskIdx = stepMemIdx idx32 x := by
  by_cases h32 : (maskIdx == 0xffffffff) = true
  · simp only [h32, ↓reduceIte, Option.some.injEq] at hm; subst hm
    rw [beq_iff_eq.mp h32]; rfl
  · simp only [h32, Bool.false_eq_true, ↓reduceIte] at hm
    by_cases h64 : (maskIdx == 0xffffffffffffffff) = true; rotate_left; simp [h64] at hm
    simp only [h64, ↓reduceIte, Option.some.injEq] at hm; subst hm
    rw [beq_iff_eq.mp h64, u64_and_all1]; rfl
private abbrev sc4_step_ld4x := @kp_step_ld4x0
private theorem sc4_step_latch {P : Prog} {fn : FnInfo} {slice : Array Instr}
    {hdr off : Nat} {sIdx sLim : Slot} {maskIdx : UInt64} {backPc : UInt32} {idx32 : Bool}
    {pc : USize} {hi mem : ByteArray} (hwf : Prog.wf P = true)
    (hcode : ∀ k, k < slice.size → fn.entry.toNat + k < P.code.size ∧
      P.code[fn.entry.toNat + k]? = slice[k]?)
    (hns : fn.numSlots.toNat * 8 ≤ hi.size) (hmem : mem.size < USize.size)
    (hhi : hi.size < USize.size) (hIdxLt : sIdx.toNat < fn.numSlots.toNat)
    (hLimLt : sLim.toNat < fn.numSlots.toNat) (hILim : sIdx ≠ sLim)
    (hinsA : slice[off]? = some (.addI sIdx sIdx 1 maskIdx))
    (hinsJ : slice[off + 1]? = some (.jult sIdx sLim backPc))
    (hnext : off + 2 < slice.size) (hback : backPc.toNat = fn.entry.toNat + hdr)
    (hmask : (if maskIdx == 0xffffffff then some true
              else if maskIdx == 0xffffffffffffffff then some false else none) = some idx32)
    (hstepI : stepMemIdx idx32 (getSlotD hi sIdx) = getSlotD hi sIdx + 1)
    (hpc : pc.toNat = fn.entry.toNat + off) :
    ∃ pcNext,
      pcNext.toNat = fn.entry.toNat +
        (if getSlotD hi sIdx + 1 < getSlotD hi sLim then hdr else off + 2) ∧
      LocalSteps P pc hi mem pcNext
        (Frame.set hi sIdx (getSlotD hi sIdx + 1) (slotOk_of_lt hns hIdxLt) hhi) mem := by
  have okI := slotOk_of_lt hns hIdxLt; obtain ⟨hltA, hcdA⟩ := code_at_pc hcode hpc hinsA
  have hoff1 : off + 1 < slice.size :=
    Nat.lt_of_le_of_lt (Nat.add_le_add_left (by decide : 1 ≤ 2) off) hnext
  have hpc1 := sc_pc_add1 hwf hcode hpc hoff1
  have hstA : LocalSteps P pc hi mem (pc + 1) (Frame.set hi sIdx (getSlotD hi sIdx + 1) okI hhi)
      mem := by
    refine .one hltA hmem hhi hcdA rfl ⟨okI, okI⟩ ?_
    dsimp only [vmStep0, VM.stepSafeAux]; rw [← getSlotD_eq okI hhi, sc4_mask_step hmask, hstepI]
  let hi1 := Frame.set hi sIdx (getSlotD hi sIdx + 1) okI hhi
  have hsz1 : hi1.size = hi.size := Frame.set_size ..
  have hns1 : fn.numSlots.toNat * 8 ≤ hi1.size := by rw [hsz1]; exact hns
  have hhi1 : hi1.size < USize.size := by rw [hsz1]; exact hhi
  obtain ⟨pcNext, hpcNext, hstJ⟩ := jcmp_step (isJuge := false) hwf hcode hns1 hhi1 hmem
    hnext (hback ▸ Nat.le_add_right _ _) hIdxLt hLimLt hinsJ hpc1
  rw [getSlotD_set_same okI hhi, getSlotD_set_ne okI hhi hILim.symm] at hpcNext
  refine ⟨pcNext, ?_, hstA.trans hstJ⟩
  by_cases hlt : getSlotD hi sIdx + 1 < getSlotD hi sLim
  · rw [ite_eq_right Bool.false_ne_true, decide_eq_true hlt, ite_eq_left rfl, hback,
      Nat.add_sub_cancel_left] at hpcNext
    rw [ite_eq_left hlt]; exact hpcNext
  · rw [ite_eq_right Bool.false_ne_true, decide_eq_false hlt, ite_eq_right Bool.false_ne_true]
      at hpcNext
    rw [ite_eq_right hlt]; exact hpcNext
private theorem sc4_indScatter4_loop {P : Prog} {fn : FnInfo}
    {liveIn : Array (Array Bool)} {desc : MemKernelDesc}
    {pc : USize} {hi mem hi' mem' : ByteArray} {hhi : hi.size < USize.size}
    {hdr exitOff : Nat} {sIdx sLim sSrc sDst : Slot} {sVal? : Option Slot}
    {cVal : UInt64} {idx32 : Bool} {cFix? : Option (Slot × UInt64)}
    (hpc : pc.toNat = fn.entry.toNat + hdr) (hns : fn.numSlots.toNat * 8 ≤ hi.size)
    (hrun : execMemKernelHi desc hi mem hhi = .ok () hi' mem')
    (hdesc : desc = { width := .w4, op := .memcpy ⟨sSrc, none, true, cVal⟩,
                      dst := ⟨sDst, sVal?, false, 0⟩, sIdx := sIdx, sDstIdx? := none,
                      lim := .slot sLim, inclusive := false, idx32 := idx32, constFixup? := cFix?,
                      headerOff := hdr, bodyOff := hdr, exitOff := exitOff,
                      isRotated := true, dstIdxSub1 := false })
    (hExSz : (liveIn.getD exitOff #[]).size = fn.numSlots.toNat)
    (hFixNe : ∀ sC cv, cFix? = some (sC, cv) → sC ≠ sIdx)
    (hstep1 :
      let val0 := if sVal?.isSome then evalOptSlotD sVal? hi else cVal
      ∀ (pcC : USize) (hiC memC : ByteArray), hiC.size = hi.size →
        ∀ (hmemCLt : memC.size < USize.size),
        pcC.toNat = fn.entry.toNat + hdr →
        getSlotD hiC sLim = getSlotD hi sLim → getSlotD hiC sSrc = getSlotD hi sSrc →
        getSlotD hiC sDst = getSlotD hi sDst →
        (∀ sV, sVal? = some sV → getSlotD hiC sV = getSlotD hi sV) →
        stepMemIdx idx32 (getSlotD hiC sIdx) = getSlotD hiC sIdx + 1 →
        ∀ (hfitSA : (getSlotD hi sSrc + (getSlotD hiC sIdx <<< 2)).toUSize.toNat + 3 < memC.size),
          let k := ld4 memC (getSlotD hi sSrc + (getSlotD hiC sIdx <<< 2)).toUSize hfitSA hmemCLt
          ∀ (hfitDA : (memScatterDstAddr (getSlotD hi sDst) k).toUSize.toNat + 3 < memC.size),
            ∃ pcN hiN,
              pcN.toNat = fn.entry.toNat +
                (if getSlotD hiC sIdx + 1 < getSlotD hi sLim then hdr else exitOff) ∧
              LocalSteps P pcC hiC memC pcN hiN
                (st4 memC (memScatterDstAddr (getSlotD hi sDst) k).toUSize val0 hfitDA hmemCLt) ∧
              hiN.size = hi.size ∧ getSlotD hiN sIdx = getSlotD hiC sIdx + 1 ∧
              getSlotD hiN sLim = getSlotD hi sLim ∧ getSlotD hiN sSrc = getSlotD hi sSrc ∧
              getSlotD hiN sDst = getSlotD hi sDst ∧
              (∀ sV, sVal? = some sV → getSlotD hiN sV = getSlotD hi sV) ∧
              (∀ sC cv, cFix? = some (sC, cv) → getSlotD hiN sC = cv) ∧
              (∀ s : Slot, s.toNat < fn.numSlots.toNat →
                (liveIn.getD exitOff #[]).getD s.toNat false = true → s ≠ sIdx →
                (∀ sC cv, cFix? = some (sC, cv) → s ≠ sC) →
                getSlotD hiN s = getSlotD hiC s)) :
    ∃ pcEnd hiEnd, pcEnd.toNat = fn.entry.toNat + desc.exitOff ∧
      LocalSteps P pc hi mem pcEnd hiEnd mem' ∧
      FrameLiveAgree fn.numSlots (liveIn.getD desc.exitOff #[]) hiEnd hi' ∧
      hiEnd.size = hi.size ∧ hi'.size = hi.size ∧ mem'.size = mem.size := by
    subst hdesc
    have hsc : MemKernelDesc.isIndScatter4 {
        width := .w4, op := .memcpy ⟨sSrc, none, true, cVal⟩, dst := ⟨sDst, sVal?, false, 0⟩,
        sIdx := sIdx, sDstIdx? := none, lim := .slot sLim, inclusive := false, idx32 := idx32,
        constFixup? := cFix?, headerOff := hdr, bodyOff := hdr, exitOff := exitOff,
        isRotated := true, dstIdxSub1 := false } = true := rfl
    obtain ⟨hmem, nU64, iEnd, hhi'Sz, hmem'Sz, htc, hcases⟩ :=
      execMemKernelHi_indScatter4_unpack hsc hrun
    dsimp only [evalLimSlotD] at htc hcases
    obtain ⟨_, _, hiEndEq, hstepI0, _, hRotTC⟩ := computeTripCount?_props htc
    obtain ⟨hnPos, hcondT0, hcondF0⟩ := hRotTC rfl
    rcases hcases with ⟨rfl, _, _⟩ |
      ⟨_, src', dstIdx0, srcStart, hopEq, hdi0, _, ⟨hsrc, hckU, hm'Eq⟩, hSlots⟩
    · simp at hnPos
    cases MemKernelOp.memcpy.inj hopEq
    dsimp only at hsrc hckU hm'Eq hdi0; let i0 := getSlotD hi sIdx
    let val0 := if sVal?.isSome then evalOptSlotD sVal? hi else cVal
    have hfitS : srcStart.toNat + nU64.toNat * 4 ≤ mem.size :=
      checkAddrRangeU64_fit (w := .w4) hmem hsrc
    let srcOff0 := srcStart.toUSize; let rem0 := nU64.toUSize; let srcEndU := srcOff0 + rem0 * 4
    have hsU0 : srcOff0.toNat = srcStart.toNat :=
      u64_toUSize_toNat_of_lt hmem (Nat.le_trans (Nat.le_add_right _ _) hfitS)
    have hmul4Le : nU64.toNat * 4 ≤ mem.size := Nat.le_trans (Nat.le_add_left _ _) hfitS
    have hnLt : nU64.toNat < USize.size :=
      Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_mul_of_pos_right nU64.toNat (by decide)) hmul4Le)
        hmem
    have hnU0 : rem0.toNat = nU64.toNat := by
      dsimp only [rem0]; rw [UInt64.toNat_toUSize, ← USize.size_eq_two_pow, Nat.mod_eq_of_lt hnLt]
    have hendNat : srcEndU.toNat = srcStart.toNat + nU64.toNat * 4 := by
      have hm4 : (rem0 * 4).toNat = nU64.toNat * 4 := by
        rw [USize.toNat_mul, hnU0, usize_four_toNat]
        exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hmul4Le hmem)
      dsimp only [srcEndU]; rw [USize.toNat_add, hsU0, hm4]
      exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hfitS hmem)
    have hofNatEq : UInt64.ofNat nU64.toNat = nU64 := UInt64.ofNat_toNat
    have hElemU : ∀ j, j < nU64.toNat →
        (getSlotD hi sSrc + ((i0 + UInt64.ofNat j) <<< 2)).toUSize.toNat =
          srcStart.toNat + j * 4 := by
      intro j hj
      have hE := checkAddrRangeU64_elem (spec := ⟨sSrc, none, false, 0⟩) hmem hsrc hj
        (hstepI0 j hj).1
      unfold evalMemAddr at hE; dsimp only at hE
      rw [UInt64.add_zero, show MemWidth.w4.shift.toUInt64 = 2 from rfl] at hE
      dsimp only [i0]; rw [hE.1]; exact hE.2.2.1
    have hadd1OfLt : ∀ j, j < nU64.toNat →
        (i0 + UInt64.ofNat j) + 1 = i0 + UInt64.ofNat (j + 1) :=
      fun j hj => nat_u64_add1_of_lt hj (computeTripCount?_props htc).1 (hstepI0 j hj).1
    have hrec : ∀ (r j : Nat) (hj : j + (r + 1) = nU64.toNat) (srcOff rem : USize)
        (hsOff : srcOff.toNat = srcStart.toNat + j * 4) (hremN : rem.toNat = r + 1)
        (pcC : USize) (hiC memC : ByteArray) (hhiC : hiC.size = hi.size)
        (hmemC : memC.size = mem.size) (hpcC : pcC.toNat = fn.entry.toNat + hdr)
        (hIC : getSlotD hiC sIdx = i0 + UInt64.ofNat j)
        (hLC : getSlotD hiC sLim = getSlotD hi sLim)
        (hSC : getSlotD hiC sSrc = getSlotD hi sSrc)
        (hDC : getSlotD hiC sDst = getSlotD hi sDst)
        (hVC : ∀ sV, sVal? = some sV → getSlotD hiC sV = getSlotD hi sV)
        (hPrC : ∀ s : Slot, s.toNat < fn.numSlots.toNat →
          (liveIn.getD exitOff #[]).getD s.toNat false = true → s ≠ sIdx →
          (∀ sC cv, cFix? = some (sC, cv) → s ≠ sC) → getSlotD hiC s = getSlotD hi s)
        (hfitSC : srcOff.toNat + rem.toNat * 4 ≤ memC.size)
        (hckC : memIndScatter4Check mem.size.toUInt64 (getSlotD hi sDst) srcOff srcEndU rem memC
          (by rw [hmemC]; exact hmem) hfitSC = true),
        ∃ pcEnd hiEnd, pcEnd.toNat = fn.entry.toNat + exitOff ∧
          LocalSteps P pcC hiC memC pcEnd hiEnd
            (memIndScatter4Exec mem.size.toUInt64 (getSlotD hi sDst) val0 srcOff rem memC
              (by rw [hmemC]; exact hmem) (by rw [hmemC]) hfitSC) ∧
          hiEnd.size = hi.size ∧ getSlotD hiEnd sIdx = iEnd ∧
          (∀ sC cv, cFix? = some (sC, cv) → getSlotD hiEnd sC = cv) ∧
          (∀ s : Slot, s.toNat < fn.numSlots.toNat →
            (liveIn.getD exitOff #[]).getD s.toNat false = true → s ≠ sIdx →
            (∀ sC cv, cFix? = some (sC, cv) → s ≠ sC) → getSlotD hiEnd s = getSlotD hi s) := by
      intro r; induction r with
      | zero =>
        intro j hj srcOff rem hsOff hremN pcC hiC memC hhiC hmemC hpcC hIC hLC hSC hDC hVC hPrC
          hfitSC hckC
        have hbeqF : (rem == 0) = false := beq_false_of_ne fun h => by subst h; simp at hremN
        have hmemCLt : memC.size < USize.size := hmemC ▸ hmem
        rw [memIndScatter4Check] at hckC; simp only [hbeqF, Bool.false_eq_true, ↓reduceDIte] at hckC
        split at hckC; rotate_left; cases hckC; rename_i hok
        have hjLt : j < nU64.toNat := nat_j_lt_of_sum hj
        have hsrc4 : srcOff.toNat + 3 < memC.size := nat_add_lt_mem (hremN ▸ hfitSC) 3 (by decide)
        have hsaEq : (getSlotD hi sSrc + (getSlotD hiC sIdx <<< 2)).toUSize = srcOff :=
          USize.toNat.inj (by rw [hIC, hElemU j hjLt, hsOff])
        have hfitSA : (getSlotD hi sSrc + (getSlotD hiC sIdx <<< 2)).toUSize.toNat + 3 <
            memC.size := hsaEq.symm ▸ hsrc4
        have hkEq : ld4 memC (getSlotD hi sSrc + (getSlotD hiC sIdx <<< 2)).toUSize hfitSA hmemCLt =
            ld4 memC srcOff hsrc4 hmemCLt := ld4_off_congr hsaEq _ _
        have hpa := memScatterDstOk_fit hmem hok
        have hfitDA : (memScatterDstAddr (getSlotD hi sDst)
            (ld4 memC (getSlotD hi sSrc + (getSlotD hiC sIdx <<< 2)).toUSize hfitSA
              hmemCLt)).toUSize.toNat + 3 < memC.size := by
          have h0 : (memScatterDstAddr (getSlotD hi sDst)
              (ld4 memC srcOff hsrc4 hmemCLt)).toUSize.toNat + 3 < memC.size := by
            rw [hpa.2]; exact Nat.lt_of_lt_of_eq (Nat.lt_of_succ_le hpa.1) hmemC.symm
          rwa [hkEq]
        have hstepJ := (hstepI0 j hjLt).2; have hadd1Eq := hadd1OfLt j hjLt
        obtain ⟨pcN, hiN, hpcN, hst1, hszN, hIN, _, _, _, _, hFN, hPN⟩ :=
          hstep1 pcC hiC memC hhiC hmemCLt hpcC hLC hSC hDC hVC
            (by rw [hIC, hstepJ, hadd1Eq]) hfitSA hfitDA
        have hiEndJ : getSlotD hiC sIdx + 1 = iEnd := by rw [hIC, hadd1Eq, hj, hofNatEq, hiEndEq]
        have hnlt : ¬ (getSlotD hiC sIdx + 1 < getSlotD hi sLim) := by
          rw [hiEndJ]; simpa [loopCond] using hcondF0
        simp only [hnlt, ↓reduceIte] at hpcN
        have hrem1_0 : ((rem - 1) == 0) = true := sc_usize_sub1_eq_zero hremN
        have hexecEq : memIndScatter4Exec mem.size.toUInt64 (getSlotD hi sDst) val0 srcOff rem memC
            hmemCLt (by rw [hmemC]) hfitSC =
            st4 memC (memScatterDstAddr (getSlotD hi sDst)
              (ld4 memC (getSlotD hi sSrc + (getSlotD hiC sIdx <<< 2)).toUSize hfitSA
                hmemCLt)).toUSize val0 hfitDA hmemCLt := by
          rw [memIndScatter4Exec]; simp only [hbeqF, Bool.false_eq_true, ↓reduceDIte, hok]
          rw [memIndScatter4Exec]; simp only [hrem1_0, ↓reduceDIte]
          exact st4_off_congr (by rw [hkEq]) _ _
        rw [hexecEq]
        exact ⟨pcN, hiN, hpcN, hst1, hszN, hIN.trans hiEndJ, hFN,
          fun s hs hlv hI hF => (hPN s hs hlv hI hF).trans (hPrC s hs hlv hI hF)⟩
      | succ r' ih =>
        intro j hj srcOff rem hsOff hremN pcC hiC memC hhiC hmemC hpcC hIC hLC hSC hDC hVC hPrC
          hfitSC hckC
        have hbeqF : (rem == 0) = false := beq_false_of_ne fun h => by subst h; simp at hremN
        have hmemCLt : memC.size < USize.size := hmemC ▸ hmem
        rw [memIndScatter4Check] at hckC; simp only [hbeqF, Bool.false_eq_true, ↓reduceDIte] at hckC
        split at hckC; rotate_left; cases hckC; rename_i hok
        split at hckC; rotate_left; cases hckC; rename_i hdisj
        have hjLt : j < nU64.toNat := nat_j_lt_of_sum hj
        have hsrc4 : srcOff.toNat + 3 < memC.size := nat_add_lt_mem (hremN ▸ hfitSC) 3 (by decide)
        have hsaEq : (getSlotD hi sSrc + (getSlotD hiC sIdx <<< 2)).toUSize = srcOff :=
          USize.toNat.inj (by rw [hIC, hElemU j hjLt, hsOff])
        have hfitSA : (getSlotD hi sSrc + (getSlotD hiC sIdx <<< 2)).toUSize.toNat + 3 <
            memC.size := hsaEq.symm ▸ hsrc4
        have hkEq : ld4 memC (getSlotD hi sSrc + (getSlotD hiC sIdx <<< 2)).toUSize hfitSA hmemCLt =
            ld4 memC srcOff hsrc4 hmemCLt := ld4_off_congr hsaEq _ _
        have hpa := memScatterDstOk_fit hmem hok
        have hfitDA : (memScatterDstAddr (getSlotD hi sDst)
            (ld4 memC (getSlotD hi sSrc + (getSlotD hiC sIdx <<< 2)).toUSize hfitSA
              hmemCLt)).toUSize.toNat + 3 < memC.size := by
          have h0 : (memScatterDstAddr (getSlotD hi sDst)
              (ld4 memC srcOff hsrc4 hmemCLt)).toUSize.toNat + 3 < memC.size := by
            rw [hpa.2]; exact Nat.lt_of_lt_of_eq (Nat.lt_of_succ_le hpa.1) hmemC.symm
          rwa [hkEq]
        have hadd1Eq := hadd1OfLt j hjLt
        obtain ⟨pcN, hiN, hpcN, hst1, hszN, hIN, hLN, hSN, hDN, hVN, _, hPN⟩ :=
          hstep1 pcC hiC memC hhiC hmemCLt hpcC hLC hSC hDC hVC
            (by rw [hIC, (hstepI0 j hjLt).2, hadd1Eq]) hfitSA hfitDA
        have hlt1 : getSlotD hiC sIdx + 1 < getSlotD hi sLim := by
          rw [hIC, hadd1Eq]; simpa [loopCond] using hcondT0 j (nat_j1_lt_of_sum hj)
        simp only [hlt1, ↓reduceIte] at hpcN
        let paU := (memScatterDstAddr (getSlotD hi sDst) (ld4 memC srcOff hsrc4 hmemCLt)).toUSize
        have hpaFitC : paU.toNat + 3 < memC.size := by
          dsimp only [paU]; rw [hpa.2]
          exact Nat.lt_of_lt_of_eq (Nat.lt_of_succ_le hpa.1) hmemC.symm
        let memN := st4 memC paU val0 hpaFitC hmemCLt
        have hst1' : LocalSteps P pcC hiC memC pcN hiN memN := by
          rwa [st4_off_congr (by rw [hkEq]) hfitDA hpaFitC] at hst1
        have hmemNC : memN.size = memC.size := by
          unfold memN st4; exact ByteArray.size_usetUInt32LE ..
        have hmemN : memN.size = mem.size := hmemNC.trans hmemC
        have hnextOff : (srcOff + 4).toNat = srcStart.toNat + (j + 1) * 4 :=
          usize_add_step_toNat usize_four_toNat hsOff hj hfitS hmem
        have hsubN : (rem - 1).toNat = r' + 1 := sc_usize_sub1 hremN
        have hpa4 : (paU + 4).toNat = paU.toNat + 4 := usize_add4_lt hpaFitC hmemCLt
        have hdisjN : paU.toNat + 4 ≤ (srcOff + 4).toNat ∨ srcEndU.toNat ≤ paU.toNat := by
          change (decide (paU + 4 ≤ srcOff + 4) || decide (srcEndU ≤ paU)) = true at hdisj
          simp only [Bool.or_eq_true, decide_eq_true_eq, USize.le_iff_toNat_le] at hdisj
          rcases hdisj with h | h
          · exact Or.inl (hpa4 ▸ h)
          · exact Or.inr h
        have hfitN_C : (srcOff + 4).toNat + (rem - 1).toNat * 4 ≤ memC.size := by
          rw [hmemC, hnextOff, hsubN]; exact nat_fit_k (nat_j1_sum hj) hfitS
        have hfitN_N : (srcOff + 4).toNat + (rem - 1).toNat * 4 ≤ memN.size := hmemNC.symm ▸ hfitN_C
        have hckN : memIndScatter4Check mem.size.toUInt64 (getSlotD hi sDst) (srcOff + 4) srcEndU
            (rem - 1) memN (hmemN ▸ hmem) hfitN_N = true := by
          rw [memIndScatter4Check_congr _ _ _ _ _ memN memC _ hmemCLt _ hfitN_C fun b hb => by
              have hpaW4 : paU.toNat + MemWidth.w4.bytes ≤ memC.size := Nat.succ_le_of_lt hpaFitC
              have hbEnd : (srcOff + 4).toNat + b < srcEndU.toNat := by
                rw [hnextOff, hendNat]; rw [hsubN] at hb
                exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left hb _)
                  (nat_fit_k (nat_j1_sum hj) (Nat.le_refl _))
              have hjLt : (srcOff + 4).toNat + b <
                  (storeWidthBA .w4 memC paU val0 hpaW4 hmemCLt).size := by
                rw [storeWidthBA_size, hmemC]; exact Nat.lt_of_lt_of_le hbEnd (hendNat ▸ hfitS)
              change (storeWidthBA .w4 memC paU val0 hpaW4 hmemCLt)[(srcOff + 4).toNat + b]'hjLt = _
              rw [storeWidthBA_getElem]; exact ite_eq_right (mem_not_in_w4 hdisjN hbEnd)]
          exact hckC
        obtain ⟨pcE, hiE, hpcE, hst2, hszE, hIE, hFE, hPE⟩ :=
          ih (j + 1) (nat_j1_sum hj) (srcOff + 4) (rem - 1) hnextOff hsubN pcN hiN memN hszN hmemN
            hpcN (by rw [hIN, hIC, hadd1Eq]) hLN hSN hDN hVN
            (fun s hs hlv hI hF => (hPN s hs hlv hI hF).trans (hPrC s hs hlv hI hF)) hfitN_N hckN
        have hexecStep : memIndScatter4Exec mem.size.toUInt64 (getSlotD hi sDst) val0 srcOff rem
            memC hmemCLt (by rw [hmemC]) hfitSC =
            memIndScatter4Exec mem.size.toUInt64 (getSlotD hi sDst) val0 (srcOff + 4) (rem - 1)
              memN (hmemN ▸ hmem) (by rw [hmemN]) hfitN_N := by
          conv => lhs; rw [memIndScatter4Exec]
          simp only [hbeqF, Bool.false_eq_true, ↓reduceDIte, hok]; rfl
        rw [hexecStep]; exact ⟨pcE, hiE, hpcE, hst1'.trans hst2, hszE, hIE, hFE, hPE⟩
    obtain ⟨pcE, hiE, hpcE, hsteps, hszE, hIE, hFE, hPE⟩ :=
      hrec (nU64.toNat - 1) 0 (nat_zero_add_sub1_succ hnPos) srcOff0 rem0
        (by rw [Nat.zero_mul, Nat.add_zero]; exact hsU0)
        (hnU0.trans (nat_sub1_succ_of_pos hnPos).symm)
        pc hi mem rfl rfl hpc (by simp [i0]) rfl rfl rfl (fun _ _ => rfl)
        (fun _ _ _ _ _ => rfl) (by rw [hsU0, hnU0]; exact hfitS) hckU
    have hmExecEq : mem' = memIndScatter4Exec mem.size.toUInt64 (getSlotD hi sDst) val0
        srcOff0 rem0 mem hmem rfl (by rw [hsU0, hnU0]; exact hfitS) := hm'Eq
    rw [← hmExecEq] at hsteps
    refine ⟨pcE, hiE, hpcE, hsteps,
      ⟨hExSz, hszE.symm ▸ hns, hszE.symm ▸ hhi, hhi'Sz.symm ▸ hns, hhi'Sz.symm ▸ hhi,
        fun s hs hlv ha hb hza hzb => ?_⟩, hszE, hhi'Sz, hmem'Sz⟩
    rw [← getSlotD_eq ha hza, ← getSlotD_eq hb hzb]
    rw [hSlots s (fun _ h => by cases h) (fun sC cv h => ⟨hFixNe sC cv h, fun _ h2 => by cases h2⟩)]
    unfold applyKernelSlots; dsimp only
    by_cases hs1 : s = sIdx
    · subst hs1; simp [hIE]
    · simp only [hs1, reduceCtorEq, ↓reduceIte]
      cases hcf : cFix? with
      | none => exact (hPE s hs hlv hs1 (fun _ _ h => by rw [hcf] at h; cases h)).symm
      | some p =>
        rcases p with ⟨sC, cv⟩
        by_cases hs2 : s = sC
        · subst hs2; simp [hFE s cv hcf]
        · simp only [hs2, ↓reduceIte]
          exact (hPE s hs hlv hs1
            (fun _ _ h => by rw [hcf] at h; cases Option.some.inj h; exact hs2)).symm
private theorem sc4_formB_body {P : Prog} {fn : FnInfo} {slice : Array Instr}
    {hdr : Nat} {tmp sSrc sIdx sDst a2 b2 sC : Slot} {cVal : UInt64}
    {pcC : USize} {hi hiC memC : ByteArray} (hwf : Prog.wf P = true)
    (hcode : ∀ k, k < slice.size → fn.entry.toNat + k < P.code.size ∧
      P.code[fn.entry.toNat + k]? = slice[k]?)
    (hst7 : hdr + 7 < slice.size) (hs0 : slice[hdr]? = some (.ld4x tmp sSrc sIdx 0 0xffffffff))
    (hs1 : slice[hdr + 1]? = some (.shlI tmp tmp 2 0xffffffffffffffff))
    (hs2 : slice[hdr + 2]? = some (.addM tmp a2 b2 0xffffffffffffffff))
    (hs3 : slice[hdr + 3]? = some (.movI sC cVal)) (hs4 : slice[hdr + 4]? = some (.st4 sC tmp))
    (hAddComm : (a2 = tmp ∧ b2 = sDst) ∨ (b2 = tmp ∧ a2 = sDst))
    (hhi : hi.size < USize.size) (hns : fn.numSlots.toNat * 8 ≤ hi.size)
    (hhiC : hiC.size = hi.size) (hmemCLt : memC.size < USize.size)
    (hpcC : pcC.toNat = fn.entry.toNat + hdr)
    (hIdxLt : sIdx.toNat < fn.numSlots.toNat) (hSrcLt : sSrc.toNat < fn.numSlots.toNat)
    (hDstLt : sDst.toNat < fn.numSlots.toNat) (hCLt : sC.toNat < fn.numSlots.toNat)
    (hTmpLt : tmp.toNat < fn.numSlots.toNat) (hTDst : tmp ≠ sDst) (hTC : tmp ≠ sC)
    (hSC : getSlotD hiC sSrc = getSlotD hi sSrc) (hDC : getSlotD hiC sDst = getSlotD hi sDst)
    (hfitSA : (getSlotD hi sSrc + (getSlotD hiC sIdx <<< 2)).toUSize.toNat + 3 < memC.size)
    (hfitDA : (memScatterDstAddr (getSlotD hi sDst)
      (ld4 memC (getSlotD hi sSrc + (getSlotD hiC sIdx <<< 2)).toUSize hfitSA
        hmemCLt)).toUSize.toNat + 3 < memC.size) :
    ∃ hi4,
      LocalSteps P pcC hiC memC (pcC + 1 + 1 + 1 + 1 + 1) hi4
        (st4 memC (memScatterDstAddr (getSlotD hi sDst)
          (ld4 memC (getSlotD hi sSrc + (getSlotD hiC sIdx <<< 2)).toUSize hfitSA
            hmemCLt)).toUSize cVal hfitDA hmemCLt) ∧
      (pcC + 1 + 1 + 1 + 1 + 1).toNat = fn.entry.toNat + (hdr + 5) ∧
      hi4.size = hi.size ∧ getSlotD hi4 sC = cVal ∧
      (∀ s : Slot, s ≠ tmp → s ≠ sC → getSlotD hi4 s = getSlotD hiC s) := by
  have hhiCLt : hiC.size < USize.size := by rw [hhiC]; exact hhi
  have hnsC : fn.numSlots.toNat * 8 ≤ hiC.size := by rw [hhiC]; exact hns
  have okT := slotOk_of_lt hnsC hTmpLt
  have hfitSA' : (getSlotD hiC sSrc + (getSlotD hiC sIdx <<< 2)).toUSize.toNat + 3 <
      memC.size := by rw [hSC]; exact hfitSA
  obtain ⟨st0, hpc1⟩ := sc4_step_ld4x hwf hcode hs0 hpcC
    (Nat.lt_of_le_of_lt (Nat.add_le_add_left (by decide : 1 ≤ 7) hdr) hst7) hmemCLt hhiCLt okT
    (slotOk_of_lt hnsC hSrcLt) (slotOk_of_lt hnsC hIdxLt) hfitSA'
  let k := ld4 memC (getSlotD hi sSrc + (getSlotD hiC sIdx <<< 2)).toUSize hfitSA hmemCLt
  rw [ld4_off_congr (by rw [hSC]) hfitSA' hfitSA] at st0; let hi1 := Frame.set hiC tmp k okT hhiCLt
  have hsz1 : hi1.size = hi.size := (Frame.set_size ..).trans hhiC
  have hhi1Lt : hi1.size < USize.size := by rw [hsz1]; exact hhi
  have hns1 : fn.numSlots.toNat * 8 ≤ hi1.size := by rw [hsz1]; exact hns
  have okT1 := slotOk_of_lt hns1 hTmpLt; obtain ⟨hlt1, hcd1⟩ := code_at_pc hcode hpc1 hs1
  have st1 : LocalSteps P (pcC + 1) hi1 memC (pcC + 1 + 1)
      (Frame.set hi1 tmp (k <<< 2) okT1 hhi1Lt) memC := by
    refine .one hlt1 hmemCLt hhi1Lt hcd1 rfl ⟨okT1, okT1⟩ ?_
    dsimp only [vmStep0, VM.stepSafeAux]
    rw [← getSlotD_eq okT1 hhi1Lt, getSlotD_set_same okT hhiCLt, u64_and_all1]; rfl
  have hpc2 := sc_pc_add1 hwf hcode hpc1
    (Nat.lt_of_le_of_lt (Nat.add_le_add_left (by decide : 2 ≤ 7) hdr) hst7)
  let hi2 := Frame.set hi1 tmp (k <<< 2) okT1 hhi1Lt
  have hsz2 : hi2.size = hi.size := (Frame.set_size ..).trans hsz1
  have hhi2Lt : hi2.size < USize.size := by rw [hsz2]; exact hhi
  have hns2 : fn.numSlots.toNat * 8 ≤ hi2.size := by rw [hsz2]; exact hns
  have okT2 := slotOk_of_lt hns2 hTmpLt
  have okA2 : Frame.SlotOk hi2 a2 := by
    rcases hAddComm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact okT2
    · exact slotOk_of_lt hns2 hDstLt
  have okB2 : Frame.SlotOk hi2 b2 := by
    rcases hAddComm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact slotOk_of_lt hns2 hDstLt
    · exact okT2
  obtain ⟨hlt2, hcd2⟩ := code_at_pc hcode hpc2 hs2
  have hAddV : Frame.get hi2 a2 okA2 hhi2Lt + Frame.get hi2 b2 okB2 hhi2Lt =
      memScatterDstAddr (getSlotD hi sDst) k := by
    rw [← getSlotD_eq okA2 hhi2Lt, ← getSlotD_eq okB2 hhi2Lt]
    have h2T : getSlotD hi2 tmp = k <<< 2 := getSlotD_set_same okT1 hhi1Lt
    have h2D : getSlotD hi2 sDst = getSlotD hi sDst := by
      rw [getSlotD_set_ne okT1 hhi1Lt hTDst.symm, getSlotD_set_ne okT hhiCLt hTDst.symm, hDC]
    rcases hAddComm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [h2T, h2D, UInt64.add_comm]; rfl
    · rw [h2D, h2T]; rfl
  have st2 : LocalSteps P (pcC + 1 + 1) hi2 memC (pcC + 1 + 1 + 1)
      (Frame.set hi2 tmp (memScatterDstAddr (getSlotD hi sDst) k) okT2 hhi2Lt) memC := by
    refine .one hlt2 hmemCLt hhi2Lt hcd2 rfl ⟨okT2, okA2, okB2⟩ ?_
    dsimp only [vmStep0, VM.stepSafeAux]; rw [hAddV, u64_and_all1]
  have hpc3 := sc_pc_add1 hwf hcode hpc2
    (Nat.lt_of_le_of_lt (Nat.add_le_add_left (by decide : 3 ≤ 7) hdr) hst7)
  let hi3 := Frame.set hi2 tmp (memScatterDstAddr (getSlotD hi sDst) k) okT2 hhi2Lt
  have hsz3 : hi3.size = hi.size := (Frame.set_size ..).trans hsz2
  have hhi3Lt : hi3.size < USize.size := by rw [hsz3]; exact hhi
  have hns3 : fn.numSlots.toNat * 8 ≤ hi3.size := by rw [hsz3]; exact hns
  have okC3 := slotOk_of_lt hns3 hCLt; obtain ⟨hlt3, hcd3⟩ := code_at_pc hcode hpc3 hs3
  have st3 : LocalSteps P (pcC + 1 + 1 + 1) hi3 memC (pcC + 1 + 1 + 1 + 1)
      (Frame.set hi3 sC cVal okC3 hhi3Lt) memC :=
    .one hlt3 hmemCLt hhi3Lt hcd3 rfl okC3 rfl
  have hpc4 := sc_pc_add1 hwf hcode hpc3
    (Nat.lt_of_le_of_lt (Nat.add_le_add_left (by decide : 4 ≤ 7) hdr) hst7)
  let hi4 := Frame.set hi3 sC cVal okC3 hhi3Lt
  have hsz4 : hi4.size = hi.size := (Frame.set_size ..).trans hsz3
  have hhi4Lt : hi4.size < USize.size := by rw [hsz4]; exact hhi
  have hns4 : fn.numSlots.toNat * 8 ≤ hi4.size := by rw [hsz4]; exact hns
  have okC4 := slotOk_of_lt hns4 hCLt; have okT4 := slotOk_of_lt hns4 hTmpLt
  obtain ⟨hlt4, hcd4⟩ := code_at_pc hcode hpc4 hs4
  have h4T : (Frame.get hi4 tmp okT4 hhi4Lt).toUSize =
      (memScatterDstAddr (getSlotD hi sDst) k).toUSize := by
    rw [← getSlotD_eq okT4 hhi4Lt, getSlotD_set_ne okC3 hhi3Lt hTC, getSlotD_set_same okT2 hhi2Lt]
  have hfitDA4 : (memScatterDstAddr (getSlotD hi sDst) k).toUSize.toNat + MemWidth.w4.bytes ≤
      memC.size := Nat.succ_le_of_lt hfitDA
  obtain ⟨hins4, hvm4⟩ := stPtr_vm (P := P) (pc := pcC + 1 + 1 + 1 + 1) (w := .w4)
    okC4 okT4 hmemCLt hhi4Lt h4T hfitDA4
  dsimp only [mkStPtr, storeWidthBA] at hins4 hvm4; rw [getSlotD_set_same okC3 hhi3Lt] at hvm4
  have st4S : LocalSteps P (pcC + 1 + 1 + 1 + 1) hi4 memC (pcC + 1 + 1 + 1 + 1 + 1) hi4
      (st4 memC (memScatterDstAddr (getSlotD hi sDst) k).toUSize cVal hfitDA hmemCLt) :=
    .one hlt4 hmemCLt hhi4Lt hcd4 rfl hins4 hvm4
  have hpc5 := sc_pc_add1 hwf hcode hpc4
    (Nat.lt_of_le_of_lt (Nat.add_le_add_left (by decide : 5 ≤ 7) hdr) hst7)
  refine ⟨hi4, (((st0.trans st1).trans st2).trans st3).trans st4S, hpc5, hsz4,
    getSlotD_set_same okC3 hhi3Lt, fun s hT hC => ?_⟩
  rw [getSlotD_set_ne okC3 hhi3Lt hC, getSlotD_set_ne okT2 hhi2Lt hT,
    getSlotD_set_ne okT1 hhi1Lt hT, getSlotD_set_ne okT hhiCLt hT]
private theorem checkMemIndScatter4At_sound {P : Prog} {fn : FnInfo} {slice : Array Instr}
    {liveIn : Array (Array Bool)} {desc : MemKernelDesc}
    {pc : USize} {hi mem hi' mem' : ByteArray} {hhi : hi.size < USize.size} (hwf : Prog.wf P = true)
    (hcode : ∀ k, k < slice.size → fn.entry.toNat + k < P.code.size ∧
      P.code[fn.entry.toNat + k]? = slice[k]?)
    (hchk : checkMemIndScatter4At fn slice liveIn desc.headerOff = some desc)
    (hpc : pc.toNat = fn.entry.toNat + desc.headerOff) (hns : fn.numSlots.toNat * 8 ≤ hi.size)
    (hrun : execMemKernelHi desc hi mem hhi = .ok () hi' mem') :
    ∃ pcEnd hiEnd, pcEnd.toNat = fn.entry.toNat + desc.exitOff ∧
      LocalSteps P pc hi mem pcEnd hiEnd mem' ∧
      FrameLiveAgree fn.numSlots (liveIn.getD desc.exitOff #[]) hiEnd hi' ∧
      hiEnd.size = hi.size ∧ hi'.size = hi.size ∧ mem'.size = mem.size := by
  generalize hhdr : desc.headerOff = hdr at hchk hpc
  unfold checkMemIndScatter4At at hchk; dsimp only at hchk
  split at hchk
  · rename_i dA hfA0; cases Option.some.inj hchk
    refine ite_some_cps hfA0 fun hst4 hfA => ?_; clear hfA0
    refine mk_sc4A_match_some hfA fun tmp sSrc sIdx sVal sDst tmp1 d2 s2 maskIdx i3 sLim backPc
      hs0 hs1 hs2 hs3 hfA => ?_
    generalize hidxDef : (if maskIdx == 0xffffffff then some true
      else if maskIdx == 0xffffffffffffffff then some false else none) = idx32? at hfA
    cases hidx32 : idx32? with
    | none => rw [hidx32] at hfA; exact opt_none_ne_some hfA
    | some idx32 =>
      rw [hidx32] at hfA; dsimp only at hfA; have hidx32' := hidxDef.trans hidx32
      refine ite_some_cps hfA fun hc hfADesc => ?_; clear hfA
      replace hfADesc := Option.some.inj hfADesc
      refine and16_elim hc fun hc hSrcLt hDstLt hValLt hTmpLt hILim hISrc hIDst hIVal hTI hTLim
          hTSrc hTDst hTVal _ hTmpEx =>
        and8_elim hc fun hc hS2 hI3 hBack _ hExSz hIdxLt hLimLt =>
          and2_elim hc fun hT hD2 => ?_
      rcases (beq_iff_eq.mp hT).symm with rfl; rcases (beq_iff_eq.mp hD2).symm with rfl
      rcases (beq_iff_eq.mp hS2).symm with rfl; rcases (beq_iff_eq.mp hI3).symm with rfl
      have hBack := beq_iff_eq.mp hBack; have hExSz := beq_iff_eq.mp hExSz
      have hIdxLt := of_decide_eq_true hIdxLt; have hLimLt := of_decide_eq_true hLimLt
      have hSrcLt := of_decide_eq_true hSrcLt; have hDstLt := of_decide_eq_true hDstLt
      have hValLt := of_decide_eq_true hValLt; have hTmpLt := of_decide_eq_true hTmpLt
      have hILim := bne_iff_ne.mp hILim; have hISrc := bne_iff_ne.mp hISrc
      have hIDst := bne_iff_ne.mp hIDst; have hIVal := bne_iff_ne.mp hIVal
      have hTI := bne_iff_ne.mp hTI; have hTLim := bne_iff_ne.mp hTLim
      have hTSrc := bne_iff_ne.mp hTSrc; have hTDst := bne_iff_ne.mp hTDst
      have hTVal := bne_iff_ne.mp hTVal; have hTmpEx := bool_not_true hTmpEx
      refine sc4_indScatter4_loop hpc hns hrun hfADesc.symm hExSz (fun _ _ h => by cases h)
        fun pcC hiC memC hhiC hmemCLt hpcC hLC hSC hDC hVC hstepI hfitSA hfitDA => ?_
      have hhiCLt : hiC.size < USize.size := by rw [hhiC]; exact hhi
      have hnsC : fn.numSlots.toNat * 8 ≤ hiC.size := by rw [hhiC]; exact hns
      have okT := slotOk_of_lt hnsC hTmpLt
      have hfitSA' : (getSlotD hiC sSrc + (getSlotD hiC sIdx <<< 2)).toUSize.toNat + 3 <
          memC.size := by rw [hSC]; exact hfitSA
      obtain ⟨st0, hpc1⟩ := sc4_step_ld4x hwf hcode hs0 hpcC
        (Nat.lt_of_le_of_lt (Nat.add_le_add_left (by decide : 1 ≤ 4) hdr) hst4) hmemCLt hhiCLt okT
        (slotOk_of_lt hnsC hSrcLt) (slotOk_of_lt hnsC hIdxLt) hfitSA'
      let k := ld4 memC (getSlotD hi sSrc + (getSlotD hiC sIdx <<< 2)).toUSize hfitSA hmemCLt
      have hkEq : ld4 memC (getSlotD hiC sSrc + (getSlotD hiC sIdx <<< 2)).toUSize hfitSA' hmemCLt =
          k := ld4_off_congr (by rw [hSC]) _ _
      rw [hkEq] at st0; let hi1 := Frame.set hiC tmp k okT hhiCLt
      have hsz1 : hi1.size = hi.size := (Frame.set_size ..).trans hhiC
      have hhi1Lt : hi1.size < USize.size := by rw [hsz1]; exact hhi
      have hns1 : fn.numSlots.toNat * 8 ≤ hi1.size := by rw [hsz1]; exact hns
      obtain ⟨hlt1, hcd1⟩ := code_at_pc hcode hpc1 hs1
      have haEq1 : (Frame.get hi1 sDst (slotOk_of_lt hns1 hDstLt) hhi1Lt +
          (Frame.get hi1 tmp (slotOk_of_lt hns1 hTmpLt) hhi1Lt <<< 2) + 0).toUSize =
          (memScatterDstAddr (getSlotD hi sDst) k).toUSize := by
        rw [← getSlotD_eq (slotOk_of_lt hns1 hDstLt) hhi1Lt,
          ← getSlotD_eq (slotOk_of_lt hns1 hTmpLt) hhi1Lt, UInt64.add_zero,
          getSlotD_set_ne okT hhiCLt hTDst.symm, getSlotD_set_same okT hhiCLt, hDC]; rfl
      have st1 : LocalSteps P (pcC + 1) hi1 memC (pcC + 1 + 1) hi1
          (st4 memC (memScatterDstAddr (getSlotD hi sDst) k).toUSize (getSlotD hi sVal)
            hfitDA hmemCLt) := by
        refine .one hlt1 hmemCLt hhi1Lt hcd1 rfl ⟨slotOk_of_lt hns1 hValLt,
          slotOk_of_lt hns1 hDstLt, slotOk_of_lt hns1 hTmpLt,
          fun _ _ _ => by dsimp only; rw [haEq1]; exact hfitDA⟩ ?_
        dsimp only [vmStep0, VM.stepSafeAux]; simp only [Bool.false_eq_true, ↓reduceDIte]
        have hv1 : Frame.get hi1 sVal (slotOk_of_lt hns1 hValLt) hhi1Lt = getSlotD hi sVal := by
          rw [← getSlotD_eq (slotOk_of_lt hns1 hValLt) hhi1Lt,
            getSlotD_set_ne okT hhiCLt hTVal.symm, hVC sVal rfl]
        rw [hv1]; congr 1; exact st4_congr _ haEq1 _ hfitDA hmemCLt
      have hpc2 : (pcC + 1 + 1).toNat = fn.entry.toNat + (hdr + 2) :=
        sc_pc_add1 hwf hcode hpc1
          (Nat.lt_of_le_of_lt (Nat.add_le_add_left (by decide : 2 ≤ 4) hdr) hst4)
      let memN := st4 memC (memScatterDstAddr (getSlotD hi sDst) k).toUSize (getSlotD hi sVal)
        hfitDA hmemCLt
      have hmemNLt : memN.size < USize.size := by
        have hszM : memN.size = memC.size := by
          unfold memN st4; exact ByteArray.size_usetUInt32LE ..
        rw [hszM]; exact hmemCLt
      obtain ⟨pcN, hpcN, st2⟩ := sc4_step_latch hwf hcode hns1 hmemNLt hhi1Lt hIdxLt hLimLt hILim
        hs2 hs3 hst4 hBack hidx32' (by rwa [getSlotD_set_ne okT hhiCLt hTI.symm]) hpc2
      rw [getSlotD_set_ne okT hhiCLt hTI.symm, getSlotD_set_ne okT hhiCLt hTLim.symm, hLC] at hpcN
      let okI1 := slotOk_of_lt hns1 hIdxLt
      let hi2 := Frame.set hi1 sIdx (getSlotD hi1 sIdx + 1) okI1 hhi1Lt
      have hpres : ∀ s : Slot, s ≠ sIdx → s ≠ tmp → getSlotD hi2 s = getSlotD hiC s :=
        fun s hI hT => by rw [getSlotD_set_ne okI1 hhi1Lt hI, getSlotD_set_ne okT hhiCLt hT]
      exact ⟨pcN, hi2, hpcN, (st0.trans st1).trans st2, (Frame.set_size ..).trans hsz1,
        by rw [getSlotD_set_same okI1 hhi1Lt, getSlotD_set_ne okT hhiCLt hTI.symm],
        (hpres sLim hILim.symm hTLim.symm).trans hLC,
        (hpres sSrc hISrc.symm hTSrc.symm).trans hSC,
        (hpres sDst hIDst.symm hTDst.symm).trans hDC,
        (fun sV hV => by
          rcases Option.some.inj hV with rfl
          exact (hpres sVal hIVal.symm hTVal.symm).trans (hVC sVal rfl)),
        (fun _ _ h => by cases h),
        fun s _ hlv hI _ => hpres s hI (fun h => by subst h; rw [hTmpEx] at hlv; cases hlv)⟩
  · refine ite_some_cps hchk fun hst7 hchkB => ?_; clear hchk
    refine mk_sc4B_match_some hchkB fun tmp sSrc sIdx t1d t1s t2d a2 b2 sC cVal sC4 t4 d5 s5
      maskIdx i6 sLim backPc hs0 hs1 hs2 hs3 hs4 hs5 hs6 hchkB => ?_
    generalize hidxDef : (if maskIdx == 0xffffffff then some true
      else if maskIdx == 0xffffffffffffffff then some false else none) = idx32? at hchkB
    generalize hdstDef : (if a2 == tmp && b2 != tmp then some b2
      else if b2 == tmp && a2 != tmp then some a2 else none) = sDst? at hchkB
    cases hidx32 : idx32? with
    | none => rw [hidx32] at hchkB; exact opt_none_ne_some hchkB
    | some idx32 =>
    cases hdst : sDst? with
    | none => rw [hidx32, hdst] at hchkB; exact opt_none_ne_some hchkB
    | some sDst =>
      rw [hidx32, hdst] at hchkB; dsimp only at hchkB
      have hidx32' := hidxDef.trans hidx32; have hdst' := hdstDef.trans hdst
      refine ite_some_cps hchkB fun hc hdescEq => ?_; clear hchkB
      replace hdescEq := Option.some.inj hdescEq
      refine and16_elim hc fun hc hILim hISrc hIDst hIC hTI hTLim hTSrc hTDst hTC hCLim hCSrc
          hDstC _ hTmpEx _ =>
        and16_elim hc fun hc h2d hC4 hT4 h5d h5s h6 hBack _ hExSz hIdxLt hLimLt hSrcLt hDstLt
            hCLt hTmpLt =>
          and2_elim hc fun h1d h1s => ?_
      rcases (beq_iff_eq.mp h1d).symm with rfl; rcases (beq_iff_eq.mp h1s).symm with rfl
      rcases (beq_iff_eq.mp h2d).symm with rfl; rcases (beq_iff_eq.mp hC4).symm with rfl
      rcases (beq_iff_eq.mp hT4).symm with rfl; rcases (beq_iff_eq.mp h5d).symm with rfl
      rcases (beq_iff_eq.mp h5s).symm with rfl; rcases (beq_iff_eq.mp h6).symm with rfl
      have hBack := beq_iff_eq.mp hBack; have hExSz := beq_iff_eq.mp hExSz
      have hIdxLt := of_decide_eq_true hIdxLt; have hLimLt := of_decide_eq_true hLimLt
      have hSrcLt := of_decide_eq_true hSrcLt; have hDstLt := of_decide_eq_true hDstLt
      have hCLt := of_decide_eq_true hCLt; have hTmpLt := of_decide_eq_true hTmpLt
      have hILim := bne_iff_ne.mp hILim; have hISrc := bne_iff_ne.mp hISrc
      have hIDst := bne_iff_ne.mp hIDst; have hIC := bne_iff_ne.mp hIC
      have hTI := bne_iff_ne.mp hTI; have hTLim := bne_iff_ne.mp hTLim
      have hTSrc := bne_iff_ne.mp hTSrc; have hTDst := bne_iff_ne.mp hTDst
      have hTC := bne_iff_ne.mp hTC; have hCLim := bne_iff_ne.mp hCLim
      have hCSrc := bne_iff_ne.mp hCSrc; have hDstC := bne_iff_ne.mp hDstC
      have hTmpEx := bool_not_true hTmpEx
      have hAddComm : (a2 = tmp ∧ b2 = sDst) ∨ (b2 = tmp ∧ a2 = sDst) := by
        by_cases h1 : (a2 == tmp && b2 != tmp) = true
        · simp only [h1, ↓reduceIte, Option.some.injEq] at hdst'
          simp only [Bool.and_eq_true, beq_iff_eq] at h1; exact Or.inl ⟨h1.1, hdst'⟩
        · simp only [h1, Bool.false_eq_true, ↓reduceIte] at hdst'
          by_cases h2 : (b2 == tmp && a2 != tmp) = true; rotate_left; simp [h2] at hdst'
          simp only [h2, ↓reduceIte, Option.some.injEq] at hdst'
          simp only [Bool.and_eq_true, beq_iff_eq] at h2; exact Or.inr ⟨h2.1, hdst'⟩
      refine sc4_indScatter4_loop hpc hns hrun hdescEq.symm hExSz
        (fun sC' cv' hF => by
          by_cases hE : (liveIn.getD (hdr + 7) #[]).getD sC.toNat false = true
          · simp only [hE, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hF
            rcases hF with ⟨rfl, rfl⟩; exact hIC.symm
          · rw [ite_eq_right hE] at hF; cases hF)
        fun pcC hiC memC hhiC hmemCLt hpcC hLC hSC hDC _ hstepI hfitSA hfitDA => ?_
      obtain ⟨hi4, stBody, hpc5, hsz4, h4C, hpres4⟩ := sc4_formB_body hwf hcode hst7
        hs0 hs1 hs2 hs3 hs4 hAddComm hhi hns hhiC hmemCLt hpcC hIdxLt hSrcLt hDstLt hCLt hTmpLt
        hTDst hTC hSC hDC hfitSA hfitDA
      have hhi4Lt : hi4.size < USize.size := by rw [hsz4]; exact hhi
      have hns4 : fn.numSlots.toNat * 8 ≤ hi4.size := by rw [hsz4]; exact hns
      let k := ld4 memC (getSlotD hi sSrc + (getSlotD hiC sIdx <<< 2)).toUSize hfitSA hmemCLt
      let memN := st4 memC (memScatterDstAddr (getSlotD hi sDst) k).toUSize cVal hfitDA hmemCLt
      have hmemNLt : memN.size < USize.size := by
        have hszM : memN.size = memC.size := by
          unfold memN st4; exact ByteArray.size_usetUInt32LE ..
        rw [hszM]; exact hmemCLt
      obtain ⟨pcN, hpcN, st5⟩ := sc4_step_latch hwf hcode hns4 hmemNLt hhi4Lt hIdxLt hLimLt hILim
        hs5 hs6 hst7 hBack hidx32' (by rwa [hpres4 sIdx hTI.symm hIC]) hpc5
      rw [hpres4 sIdx hTI.symm hIC, hpres4 sLim hTLim.symm hCLim.symm, hLC] at hpcN
      let okI4 := slotOk_of_lt hns4 hIdxLt
      let hi5 := Frame.set hi4 sIdx (getSlotD hi4 sIdx + 1) okI4 hhi4Lt
      have hpres5 : ∀ s : Slot, s ≠ sIdx → s ≠ tmp → s ≠ sC → getSlotD hi5 s = getSlotD hiC s :=
        fun s hI hT hC => by rw [getSlotD_set_ne okI4 hhi4Lt hI, hpres4 s hT hC]
      refine ⟨pcN, hi5, hpcN, stBody.trans st5, (Frame.set_size ..).trans hsz4,
        by rw [getSlotD_set_same okI4 hhi4Lt, hpres4 sIdx hTI.symm hIC],
        (hpres5 sLim hILim.symm hTLim.symm hCLim.symm).trans hLC,
        (hpres5 sSrc hISrc.symm hTSrc.symm hCSrc.symm).trans hSC,
        (hpres5 sDst hIDst.symm hTDst.symm hDstC).trans hDC,
        (fun _ h => by cases h),
        fun sC' cv' hF => ?_,
        fun s _ hlv hI hNotFix => ?_⟩
      · by_cases hE : (liveIn.getD (hdr + 7) #[]).getD sC.toNat false = true
        · simp only [hE, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hF
          rcases hF with ⟨rfl, rfl⟩
          rw [getSlotD_set_ne okI4 hhi4Lt hIC.symm, h4C]
        · rw [ite_eq_right hE] at hF; cases hF
      · refine hpres5 s hI (fun h => by subst h; rw [hTmpEx] at hlv; cases hlv) (fun h => ?_)
        subst h; exact hNotFix s cVal (ite_eq_left hlv) rfl
private theorem execMemKernelHi_condCopy1S2_unpack {desc : MemKernelDesc}
    {hi mem hi' mem' : ByteArray} {hhi : hi.size < USize.size}
    (hnotSc : desc.isIndScatter4 = false) (hcc : desc.isCondCopy1Stride2 = true)
    (hrun : execMemKernelHi desc hi mem hhi = .ok () hi' mem') :
    ∃ (hmem : mem.size < USize.size) (nU64 iEnd : UInt64),
      hi'.size = hi.size ∧ mem'.size = mem.size ∧
      computeTripCount? (getSlotD hi desc.sIdx) (evalLimSlotD desc.lim hi)
        desc.inclusive desc.idx32 desc.isRotated = some (nU64, iEnd) ∧
      ((nU64 = 0 ∧ hi' = hi ∧ mem' = mem) ∨
       (nU64 ≠ 0 ∧ ∃ src dstIdx0 dstStart srcStart,
         desc.op = .memcpy src ∧ dstIdx0 = getSlotD hi (desc.sDstIdx?.getD desc.sIdx) ∧
         (∀ sO, desc.sDstIdx? = some sO → checkDstIdxWrap dstIdx0 nU64 desc.idx32 = true) ∧
         (∃ (hnw : checkCondCopy1S2NoWrap (getSlotD hi desc.sIdx) nU64 = true)
            (hdst : checkAddrRangeU64 mem.size.toUInt64 .w1 (getSlotD hi desc.sIdx) nU64
              (getSlotD hi desc.dst.sBase) 0 0 false false = some dstStart)
            (hsrc : checkAddrRangeU64 mem.size.toUInt64 .w1 (getSlotD hi desc.sIdx <<< 1)
              (nU64 <<< 1) (getSlotD hi src.sBase) 0 0 false false = some srcStart),
           mem' = runMemCondCopy1S2U dstStart srcStart nU64 mem hmem
             (by have h0 := checkAddrRangeU64_fit (w := .w1) hmem hdst
                 dsimp only [MemWidth.bytes] at h0; rwa [Nat.mul_one] at h0)
             (by have h0 := checkAddrRangeU64_fit (w := .w1) hmem hsrc
                 dsimp only [MemWidth.bytes] at h0
                 rwa [Nat.mul_one, (condCopy1S2_shl1_toNat hnw).2.1] at h0)) ∧
         (∀ s : Slot, (∀ sO, desc.sDstIdx? = some sO → sO ≠ desc.sIdx) →
           (∀ sC cVal, desc.constFixup? = some (sC, cVal) → sC ≠ desc.sIdx ∧
             (∀ sO, desc.sDstIdx? = some sO → sC ≠ sO)) →
           getSlotD hi' s = applyKernelSlots desc iEnd dstIdx0 nU64 (getSlotD hi) s))) := by
  obtain ⟨hmem, nU64, iEnd, htc, hcore⟩ := execMemKernelHi_to_core hrun
  rcases hcore with ⟨hn0, rfl, rfl⟩ |
    ⟨hn0', hsIdx, hfix, dstIdx0, hasDstUpd, sO, hsO, oEnd, hdst0, hdstNone, hdstSome, hc⟩
  · exact ⟨hmem, nU64, iEnd, rfl, rfl, htc, Or.inl ⟨hn0, rfl, rfl⟩⟩
  unfold execMemKernelCore at hc; dsimp only at hc
  rw [hnotSc, ite_eq_right Bool.false_ne_true, ite_eq_left hcc] at hc
  cases hop : desc.op with
  | memset _ | copyFill _ _ => rw [hop] at hc; cases hc
  | memcpy src =>
    rw [hop] at hc; dsimp only at hc
    by_cases hnw : checkCondCopy1S2NoWrap (getSlotD hi desc.sIdx) nU64 = true; rotate_left
    · rw [dite_eq_right hnw] at hc; cases hc
    rw [dite_eq_left hnw] at hc; obtain ⟨_, hc⟩ := withMemSlotHi_ok hc
    obtain ⟨dstStart, hdarRaw, hc⟩ := withAddrRangeU64_ok hc
    obtain ⟨srcStart, hsarRaw, hc⟩ := withAddrRangeU64_ok hc
    have hdst : checkAddrRangeU64 mem.size.toUInt64 .w1 (getSlotD hi desc.sIdx) nU64
        (getSlotD hi desc.dst.sBase) 0 0 false false = some dstStart := by
      rw [← mem_usize_toUInt64 hmem]; exact hdarRaw
    have hsrc : checkAddrRangeU64 mem.size.toUInt64 .w1 (getSlotD hi desc.sIdx <<< 1)
        (nU64 <<< 1) (getSlotD hi src.sBase) 0 0 false false = some srcStart := by
      rw [← mem_usize_toUInt64 hmem]; exact hsarRaw
    obtain ⟨hmEq, hhi'Sz, hSlots⟩ := memFinishHi_unpack hsIdx hsO hfix hdstNone
      (fun sO' h => let p := hdstSome sO' h; ⟨p.1, p.2.1, p.2.2.1⟩) hc
    exact ⟨hmem, nU64, iEnd, hhi'Sz, by rw [← hmEq]; exact runMemCondCopy1S2U_size .., htc,
      Or.inr ⟨hn0', src, dstIdx0, dstStart, srcStart, rfl, hdst0,
        fun sO' h => (hdstSome sO' h).2.2.2, ⟨hnw, hdst, hsrc, hmEq.symm⟩, hSlots⟩⟩
private theorem nat_shl1_add_eq {i0 nU64 : UInt64} {j : Nat} (hj : j < nU64.toNat)
    (h1 : (i0 + UInt64.ofNat j).toNat = i0.toNat + j)
    (hsh1 : (i0 <<< 1).toNat = i0.toNat * 2) (hsum63 : i0.toNat + nU64.toNat < 2 ^ 63) :
    ((i0 <<< 1) + UInt64.ofNat (2 * j)).toNat = (i0 <<< 1).toNat + 2 * j ∧
    (i0 + UInt64.ofNat j) <<< 1 = (i0 <<< 1) + UInt64.ofNat (2 * j) := by
  have hsumLt : i0.toNat + j < 2 ^ 63 := Nat.lt_trans (Nat.add_lt_add_left hj i0.toNat) hsum63
  have h2sum : (i0.toNat + j) * 2 < 2 ^ 64 := by
    have h := Nat.mul_lt_mul_of_pos_right hsumLt (by decide : 0 < 2)
    exact Nat.lt_of_lt_of_eq h (by decide)
  have h2eq : i0.toNat * 2 + 2 * j = (i0.toNat + j) * 2 := by rw [Nat.add_mul, Nat.mul_comm 2 j]
  have h2jLt : 2 * j < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.le_add_left _ _) (h2eq.symm ▸ h2sum)
  have hadd2 : ((i0 <<< 1) + UInt64.ofNat (2 * j)).toNat = (i0 <<< 1).toNat + 2 * j := by
    rw [UInt64.toNat_add, hsh1, UInt64.toNat_ofNat', Nat.mod_eq_of_lt h2jLt,
      Nat.mod_eq_of_lt (h2eq.symm ▸ h2sum)]
  refine ⟨hadd2, UInt64.toNat.inj ?_⟩
  rw [hadd2, hsh1, UInt64.toNat_shiftLeft, h1]
  change ((i0.toNat + j) <<< 1) % 2 ^ 64 = i0.toNat * 2 + 2 * j
  rw [Nat.shiftLeft_eq, Nat.pow_one, Nat.mod_eq_of_lt h2sum, h2eq]
private theorem condCopy1S2_step1 {P : Prog} {fn : FnInfo} {slice : Array Instr}
    {hdr j : Nat} {t sIdx b sSrc sDst sLim : Slot} {skipPc backPc : UInt32}
    {i0 dstStart srcStart nU64 : UInt64} {dstOff srcOff pcC : USize}
    {hi mem hiC memC : ByteArray} (hwf : Prog.wf P = true)
    (hcode : ∀ k, k < slice.size → fn.entry.toNat + k < P.code.size ∧
      P.code[fn.entry.toNat + k]? = slice[k]?)
    (hst5 : hdr + 5 < slice.size) (hs0 : slice[hdr]? = some (.shlI t sIdx 1 0xffffffffffffffff))
    (hs1 : slice[hdr + 1]? = some (.ld1x b sSrc t 0 0xff))
    (hs2 : slice[hdr + 2]? = some (.jeqI b 0 skipPc))
    (hs3 : slice[hdr + 3]? = some (.st1x b sDst sIdx 0))
    (hs4 : slice[hdr + 4]? = some (.incjlt sIdx sLim backPc))
    (hSkip : skipPc.toNat = fn.entry.toNat + (hdr + 4))
    (hBack : backPc.toNat = fn.entry.toNat + hdr)
    (hIdxLt : sIdx.toNat < fn.numSlots.toNat) (hLimLt : sLim.toNat < fn.numSlots.toNat)
    (hSrcLt : sSrc.toNat < fn.numSlots.toNat) (hDstLt : sDst.toNat < fn.numSlots.toNat)
    (hTLt : t.toNat < fn.numSlots.toNat) (hBLt : b.toNat < fn.numSlots.toNat)
    (hILim : sIdx ≠ sLim) (hISrc : sIdx ≠ sSrc) (hIDst : sIdx ≠ sDst)
    (hTI : t ≠ sIdx) (hTLim : t ≠ sLim) (hTSrc : t ≠ sSrc) (hTDst : t ≠ sDst)
    (hBI : b ≠ sIdx) (hBLim : b ≠ sLim) (hBSrc : b ≠ sSrc) (hBDst : b ≠ sDst)
    (hhi : hi.size < USize.size) (hmem : mem.size < USize.size)
    (hns : fn.numSlots.toNat * 8 ≤ hi.size) (hfitD : dstStart.toNat + nU64.toNat ≤ mem.size)
    (hfitS : srcStart.toNat + nU64.toNat * 2 ≤ mem.size)
    (hElemD : ∀ j, j < nU64.toNat →
      (getSlotD hi sDst + (i0 + UInt64.ofNat j)).toUSize.toNat = dstStart.toNat + j)
    (hElemS : ∀ j, j < nU64.toNat →
      (getSlotD hi sSrc + ((i0 + UInt64.ofNat j) <<< 1)).toUSize.toNat = srcStart.toNat + j * 2)
    (hj : j < nU64.toNat) (hdOff : dstOff.toNat = dstStart.toNat + j)
    (hsOff : srcOff.toNat = srcStart.toNat + j * 2)
    (hhiC : hiC.size = hi.size) (hmemC : memC.size = mem.size)
    (hpcC : pcC.toNat = fn.entry.toNat + hdr) (hIC : getSlotD hiC sIdx = i0 + UInt64.ofNat j)
    (hLC : getSlotD hiC sLim = getSlotD hi sLim) (hSC : getSlotD hiC sSrc = getSlotD hi sSrc)
    (hDC : getSlotD hiC sDst = getSlotD hi sDst) :
    have hfitDC : dstOff.toNat < memC.size :=
      hmemC.symm ▸ hdOff.symm ▸ Nat.lt_of_lt_of_le (Nat.add_lt_add_left hj dstStart.toNat) hfitD
    have hfitSC : srcOff.toNat < memC.size := by
      rw [hmemC, hsOff]; exact Nat.lt_of_lt_of_le
        (Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_right hj (by decide)) srcStart.toNat) hfitS
    let bv := memC.uget srcOff hfitSC
    let memN := if bv == 0 then memC else memC.uset dstOff bv hfitDC
    ∃ pcN hiN,
      pcN.toNat = fn.entry.toNat +
        (if getSlotD hiC sIdx + 1 < getSlotD hi sLim then hdr else hdr + 5) ∧
      LocalSteps P pcC hiC memC pcN hiN memN ∧
      hiN.size = hi.size ∧ getSlotD hiN sIdx = getSlotD hiC sIdx + 1 ∧
      getSlotD hiN sLim = getSlotD hi sLim ∧ getSlotD hiN sSrc = getSlotD hi sSrc ∧
      getSlotD hiN sDst = getSlotD hi sDst ∧
      (∀ s : Slot, s ≠ sIdx → s ≠ t → s ≠ b → getSlotD hiN s = getSlotD hiC s) := by
  have hhiCLt : hiC.size < USize.size := hhiC ▸ hhi
  have hmemCLt : memC.size < USize.size := hmemC ▸ hmem
  have hnsC : fn.numSlots.toNat * 8 ≤ hiC.size := hhiC ▸ hns
  have hfitDC : dstOff.toNat < memC.size :=
    hmemC.symm ▸ hdOff.symm ▸ Nat.lt_of_lt_of_le (Nat.add_lt_add_left hj dstStart.toNat) hfitD
  have hfitSC : srcOff.toNat < memC.size := by
    rw [hmemC, hsOff]; exact Nat.lt_of_lt_of_le
      (Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_right hj (by decide)) srcStart.toNat) hfitS
  obtain ⟨hlt0, hcd0⟩ := code_at_pc hcode hpcC hs0
  have okTC := slotOk_of_lt hnsC hTLt; have okIC := slotOk_of_lt hnsC hIdxLt
  have st0 : LocalSteps P pcC hiC memC (pcC + 1)
      (Frame.set hiC t (getSlotD hiC sIdx <<< 1) okTC hhiCLt) memC := by
    refine .one hlt0 hmemCLt hhiCLt hcd0 rfl ⟨okTC, okIC⟩ ?_
    dsimp only [vmStep0, VM.stepSafeAux]
    rw [← getSlotD_eq okIC hhiCLt, show (1 : UInt8).toUInt64 = 1 from rfl, u64_and_all1]
  have hpc1 := sc_pc_add1 hwf hcode hpcC
    (Nat.lt_of_le_of_lt (Nat.add_le_add_left (by decide : 1 ≤ 5) hdr) hst5)
  obtain ⟨hi1, hhi1Def⟩ : ∃ x, x = Frame.set hiC t (getSlotD hiC sIdx <<< 1) okTC hhiCLt := ⟨_, rfl⟩
  rw [← hhi1Def] at st0; have hsz1 : hi1.size = hi.size := (hhi1Def ▸ Frame.set_size ..).trans hhiC
  have hhi1Lt : hi1.size < USize.size := hsz1 ▸ hhi
  have hns1 : fn.numSlots.toNat * 8 ≤ hi1.size := hsz1 ▸ hns
  obtain ⟨hlt1, hcd1⟩ := code_at_pc hcode hpc1 hs1
  have okB1 := slotOk_of_lt hns1 hBLt; have okSrc1 := slotOk_of_lt hns1 hSrcLt
  have okT1 := slotOk_of_lt hns1 hTLt
  have haS1 : (Frame.get hi1 sSrc okSrc1 hhi1Lt + Frame.get hi1 t okT1 hhi1Lt + 0).toUSize =
      srcOff := USize.toNat.inj (by
    rw [← getSlotD_eq okSrc1 hhi1Lt, ← getSlotD_eq okT1 hhi1Lt, UInt64.add_zero, hhi1Def,
      getSlotD_set_ne okTC hhiCLt hTSrc.symm, getSlotD_set_same okTC hhiCLt, hSC, hIC,
      hElemS j hj, hsOff])
  have hmask1 : (ld1 memC (Frame.get hi1 sSrc okSrc1 hhi1Lt + Frame.get hi1 t okT1 hhi1Lt +
      0).toUSize (by rw [haS1]; exact hfitSC)) &&& 0xff = (memC.uget srcOff hfitSC).toUInt64 := by
    have hm := loadWidthBA_mask (w := .w1) (mem := memC) (off := srcOff)
      (Nat.succ_le_of_lt hfitSC) hmemCLt
    dsimp only [loadWidthBA, MemWidth.loadMask] at hm; rw [ld1_off_congr haS1 _ hfitSC]; exact hm
  have st1 : LocalSteps P (pcC + 1) hi1 memC (pcC + 1 + 1)
      (Frame.set hi1 b (memC.uget srcOff hfitSC).toUInt64 okB1 hhi1Lt) memC := by
    refine .one hlt1 hmemCLt hhi1Lt hcd1 rfl
      ⟨okB1, okSrc1, okT1, fun _ _ _ => by rw [haS1]; exact hfitSC⟩ ?_
    dsimp only [vmStep0, VM.stepSafeAux]; rw [hmask1]
  have hpc2 := sc_pc_add1 hwf hcode hpc1
    (Nat.lt_of_le_of_lt (Nat.add_le_add_left (by decide : 2 ≤ 5) hdr) hst5)
  obtain ⟨hi2, hhi2Def⟩ :
      ∃ x, x = Frame.set hi1 b (memC.uget srcOff hfitSC).toUInt64 okB1 hhi1Lt := ⟨_, rfl⟩
  rw [← hhi2Def] at st1; have hsz2 : hi2.size = hi.size := (hhi2Def ▸ Frame.set_size ..).trans hsz1
  have hhi2Lt : hi2.size < USize.size := hsz2 ▸ hhi
  have hns2 : fn.numSlots.toNat * 8 ≤ hi2.size := hsz2 ▸ hns
  have h2B : getSlotD hi2 b = (memC.uget srcOff hfitSC).toUInt64 :=
    hhi2Def ▸ getSlotD_set_same okB1 hhi1Lt
  have h2P : ∀ s : Slot, s ≠ t → s ≠ b → getSlotD hi2 s = getSlotD hiC s := fun s hT hB =>
    (hhi2Def ▸ getSlotD_set_ne okB1 hhi1Lt hB).trans (hhi1Def ▸ getSlotD_set_ne okTC hhiCLt hT)
  have h2I : getSlotD hi2 sIdx = getSlotD hiC sIdx := h2P sIdx hTI.symm hBI.symm
  have h2L : getSlotD hi2 sLim = getSlotD hi sLim := (h2P sLim hTLim.symm hBLim.symm).trans hLC
  have h2D : getSlotD hi2 sDst = getSlotD hi sDst := (h2P sDst hTDst.symm hBDst.symm).trans hDC
  obtain ⟨hlt2, hcd2⟩ := code_at_pc hcode hpc2 hs2; have okB2 := slotOk_of_lt hns2 hBLt
  have st2 : LocalSteps P (pcC + 1 + 1) hi2 memC
      (if (memC.uget srcOff hfitSC).toUInt64 == 0 then skipPc.toUSize else pcC + 1 + 1 + 1)
      hi2 memC := by
    refine .one hlt2 hmemCLt hhi2Lt hcd2 rfl okB2 ?_
    dsimp only [vmStep0, VM.stepSafeAux]; rw [← getSlotD_eq okB2 hhi2Lt, h2B]
  have hbeq0 : ((memC.uget srcOff hfitSC).toUInt64 == 0) = (memC.uget srcOff hfitSC == 0) := by
    rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]
    exact ⟨fun h => UInt8.toNat.inj (by have := congrArg UInt64.toNat h; simpa using this),
      fun h => by rw [h]; rfl⟩
  rw [hbeq0] at st2
  have hAt4 : ∃ pc4, pc4.toNat = fn.entry.toNat + (hdr + 4) ∧
      LocalSteps P pcC hiC memC pc4 hi2
        (if memC.uget srcOff hfitSC == 0 then memC
         else memC.uset dstOff (memC.uget srcOff hfitSC) hfitDC) := by
    by_cases hbz : (memC.uget srcOff hfitSC == 0) = true
    · rw [ite_eq_left hbz] at st2 ⊢
      exact ⟨skipPc.toUSize, UInt32.toNat_toUSize skipPc ▸ hSkip, (st0.trans st1).trans st2⟩
    · rw [ite_eq_right hbz] at st2 ⊢
      have hpc3 := sc_pc_add1 hwf hcode hpc2
        (Nat.lt_of_le_of_lt (Nat.add_le_add_left (by decide : 3 ≤ 5) hdr) hst5)
      obtain ⟨hlt3, hcd3⟩ := code_at_pc hcode hpc3 hs3
      have okDst2 := slotOk_of_lt hns2 hDstLt; have okIdx2 := slotOk_of_lt hns2 hIdxLt
      have haD2 : (Frame.get hi2 sDst okDst2 hhi2Lt + Frame.get hi2 sIdx okIdx2 hhi2Lt +
          0).toUSize = dstOff := USize.toNat.inj (by
        rw [← getSlotD_eq okDst2 hhi2Lt, ← getSlotD_eq okIdx2 hhi2Lt, UInt64.add_zero,
          h2D, h2I, hIC, hElemD j hj, hdOff])
      have hu8Eq : ((memC.uget srcOff hfitSC).toUInt64).toUInt8 = memC.uget srcOff hfitSC :=
        UInt8.toNat.inj (by
          rw [UInt64.toNat_toUInt8, UInt8.toNat_toUInt64, Nat.mod_eq_of_lt (UInt8.toNat_lt _)])
      have st3 : LocalSteps P (pcC + 1 + 1 + 1) hi2 memC (pcC + 1 + 1 + 1 + 1) hi2
          (memC.uset dstOff (memC.uget srcOff hfitSC) hfitDC) := by
        refine .one hlt3 hmemCLt hhi2Lt hcd3 rfl
          ⟨okB2, okDst2, okIdx2, fun _ _ _ => by rw [haD2]; exact hfitDC⟩ ?_
        dsimp only [vmStep0, VM.stepSafeAux, FastInterp.st1]
        rw [← getSlotD_eq okB2 hhi2Lt, h2B, hu8Eq]
        congr 1
        have : ∀ (o1 o2 : USize) (ho : o1 = o2) (p1 : o1.toNat < memC.size)
            (p2 : o2.toNat < memC.size) (v : UInt8),
            memC.uset o1 v p1 = memC.uset o2 v p2 := by intro _ _ ho _ _ _; subst ho; rfl
        exact this _ _ haD2 _ hfitDC _
      have hpc4 := sc_pc_add1 hwf hcode hpc3
        (Nat.lt_of_le_of_lt (Nat.add_le_add_left (by decide : 4 ≤ 5) hdr) hst5)
      exact ⟨pcC + 1 + 1 + 1 + 1, hpc4, ((st0.trans st1).trans st2).trans st3⟩
  obtain ⟨pc4, hpc4, stTo4⟩ := hAt4
  let memN := if memC.uget srcOff hfitSC == 0 then memC
    else memC.uset dstOff (memC.uget srcOff hfitSC) hfitDC
  have hmemNSz : memN.size = memC.size := by
    dsimp only [memN]
    by_cases hbz : (memC.uget srcOff hfitSC == 0) = true
    · rw [ite_eq_left hbz]
    · rw [ite_eq_right hbz]; exact Array.size_uset _
  have hmemNLt : memN.size < USize.size := hmemNSz ▸ hmemCLt
  obtain ⟨hlt4, hcd4⟩ := code_at_pc hcode hpc4 hs4
  have okI2 := slotOk_of_lt hns2 hIdxLt; have okL2 := slotOk_of_lt hns2 hLimLt
  have st4I : LocalSteps P pc4 hi2 memN
      (if getSlotD hiC sIdx + 1 < getSlotD hi sLim then backPc.toUSize else pc4 + 1)
      (Frame.set hi2 sIdx (getSlotD hiC sIdx + 1) okI2 hhi2Lt) memN := by
    refine .one hlt4 hmemNLt hhi2Lt hcd4 rfl ⟨okI2, okL2⟩ ?_
    dsimp only [vmStep0, VM.stepSafeAux]
    rw [Frame.get_set_other hi2 sIdx sLim _ hILim okI2 okL2 hhi2Lt,
      ← getSlotD_eq okI2 hhi2Lt, ← getSlotD_eq okL2 hhi2Lt, h2I, h2L]
  have hpc5 := sc_pc_add1 hwf hcode hpc4 hst5
  obtain ⟨hi3, hhi3Def⟩ :
      ∃ x, x = Frame.set hi2 sIdx (getSlotD hiC sIdx + 1) okI2 hhi2Lt := ⟨_, rfl⟩
  rw [← hhi3Def] at st4I
  have h3P : ∀ s : Slot, s ≠ sIdx → s ≠ t → s ≠ b → getSlotD hi3 s = getSlotD hiC s :=
    fun s hI hT hB => (hhi3Def ▸ getSlotD_set_ne okI2 hhi2Lt hI).trans (h2P s hT hB)
  refine ⟨if getSlotD hiC sIdx + 1 < getSlotD hi sLim then backPc.toUSize else pc4 + 1,
    hi3, ?_, stTo4.trans st4I, (hhi3Def ▸ Frame.set_size ..).trans hsz2,
    hhi3Def ▸ getSlotD_set_same okI2 hhi2Lt,
    (h3P sLim hILim.symm hTLim.symm hBLim.symm).trans hLC,
    (h3P sSrc hISrc.symm hTSrc.symm hBSrc.symm).trans hSC,
    (h3P sDst hIDst.symm hTDst.symm hBDst.symm).trans hDC, h3P⟩
  by_cases hlt : getSlotD hiC sIdx + 1 < getSlotD hi sLim
  · rw [ite_eq_left hlt, ite_eq_left hlt, UInt32.toNat_toUSize, hBack]
  · rw [ite_eq_right hlt, ite_eq_right hlt, hpc5]
private theorem checkMemCondCopy1S2At_sound {P : Prog} {fn : FnInfo} {slice : Array Instr}
    {liveIn : Array (Array Bool)} {desc : MemKernelDesc}
    {pc : USize} {hi mem hi' mem' : ByteArray} {hhi : hi.size < USize.size} (hwf : Prog.wf P = true)
    (hcode : ∀ k, k < slice.size → fn.entry.toNat + k < P.code.size ∧
      P.code[fn.entry.toNat + k]? = slice[k]?)
    (hchk : checkMemCondCopy1S2At fn slice liveIn desc.headerOff = some desc)
    (hpc : pc.toNat = fn.entry.toNat + desc.headerOff) (hns : fn.numSlots.toNat * 8 ≤ hi.size)
    (hrun : execMemKernelHi desc hi mem hhi = .ok () hi' mem') :
    ∃ pcEnd hiEnd, pcEnd.toNat = fn.entry.toNat + desc.exitOff ∧
      LocalSteps P pc hi mem pcEnd hiEnd mem' ∧
      FrameLiveAgree fn.numSlots (liveIn.getD desc.exitOff #[]) hiEnd hi' ∧
      hiEnd.size = hi.size ∧ hi'.size = hi.size ∧ mem'.size = mem.size := by
  generalize hhdr : desc.headerOff = hdr at hchk hpc
  unfold checkMemCondCopy1S2At at hchk; dsimp only at hchk
  refine ite_some_cps hchk fun hst5 hchkC => ?_; clear hchk
  refine mk_cc1s2_match_some hchkC fun t sIdx b sSrc t1 b1 skipPc b2 sDst sIdx1 sIdx2 sLim backPc
    hs0 hs1 hs2 hs3 hs4 hchkC => ?_
  refine ite_some_cps hchkC fun hc hdescEq => ?_; clear hchkC
  replace hdescEq := Option.some.inj hdescEq
  refine and16_elim hc fun hc hILim hISrc hIDst hTI hTLim hTSrc hTDst hBI hBLim hBSrc hBDst _
      hTEx _ hBEx =>
    and8_elim hc fun hc hExSz hIdxLt hLimLt hSrcLt hDstLt hTLt hBLt =>
      and8_elim hc fun hT1 hB1 hB2 hI1 hI2 hSkip hBack _ => ?_
  rcases (beq_iff_eq.mp hT1).symm with rfl; rcases (beq_iff_eq.mp hB1).symm with rfl
  rcases (beq_iff_eq.mp hB2).symm with rfl; rcases (beq_iff_eq.mp hI1).symm with rfl
  rcases (beq_iff_eq.mp hI2).symm with rfl; subst hdescEq; dsimp only at *
  have hSkip := beq_iff_eq.mp hSkip; have hBack := beq_iff_eq.mp hBack
  have hExSz := beq_iff_eq.mp hExSz; have hIdxLt := of_decide_eq_true hIdxLt
  have hLimLt := of_decide_eq_true hLimLt; have hSrcLt := of_decide_eq_true hSrcLt
  have hDstLt := of_decide_eq_true hDstLt; have hTLt := of_decide_eq_true hTLt
  have hBLt := of_decide_eq_true hBLt; have hILim := bne_iff_ne.mp hILim
  have hISrc := bne_iff_ne.mp hISrc; have hIDst := bne_iff_ne.mp hIDst
  have hTI := bne_iff_ne.mp hTI; have hTLim := bne_iff_ne.mp hTLim
  have hTSrc := bne_iff_ne.mp hTSrc; have hTDst := bne_iff_ne.mp hTDst
  have hBI := bne_iff_ne.mp hBI; have hBLim := bne_iff_ne.mp hBLim
  have hBSrc := bne_iff_ne.mp hBSrc; have hBDst := bne_iff_ne.mp hBDst
  have hTEx := bool_not_true hTEx; have hBEx := bool_not_true hBEx
  obtain ⟨hmem, nU64, iEnd, hhi'Sz, hmem'Sz, htc, hcases⟩ :=
    execMemKernelHi_condCopy1S2_unpack rfl rfl hrun
  dsimp only [evalLimSlotD] at htc hcases
  obtain ⟨hSum64, _, hiEndEq, hstepI0, _, hRotTC⟩ := computeTripCount?_props htc
  obtain ⟨hnPos, hcondT0, hcondF0⟩ := hRotTC rfl
  rcases hcases with ⟨rfl, _, _⟩ |
    ⟨_, src', dstIdx0, dstStart, srcStart, hopEq, _, _, ⟨hnw, hdst, hsrc, hm'Eq⟩, hSlots⟩
  · simp at hnPos
  cases MemKernelOp.memcpy.inj hopEq
  dsimp only at hnw hdst hsrc hm'Eq; let i0 := getSlotD hi sIdx
  have hshP := condCopy1S2_shl1_toNat hnw
  have hfitD : dstStart.toNat + nU64.toNat ≤ mem.size := by
    have h0 := checkAddrRangeU64_fit (w := .w1) hmem hdst
    dsimp only [MemWidth.bytes] at h0; rwa [Nat.mul_one] at h0
  have hfitS : srcStart.toNat + nU64.toNat * 2 ≤ mem.size := by
    have h0 := checkAddrRangeU64_fit (w := .w1) hmem hsrc
    dsimp only [MemWidth.bytes] at h0; rwa [Nat.mul_one, hshP.2.1] at h0
  let dstOff0 := dstStart.toUSize; let srcOff0 := srcStart.toUSize; let rem0 := nU64.toUSize
  have hdU0 : dstOff0.toNat = dstStart.toNat :=
    u64_toUSize_toNat_of_lt hmem (Nat.le_trans (Nat.le_add_right _ _) hfitD)
  have hsU0 : srcOff0.toNat = srcStart.toNat :=
    u64_toUSize_toNat_of_lt hmem (Nat.le_trans (Nat.le_add_right _ _) hfitS)
  have hnLt : nU64.toNat < USize.size :=
    Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_left _ _) hfitD) hmem
  have hnU0 : rem0.toNat = nU64.toNat := by
    dsimp only [rem0]; rw [UInt64.toNat_toUSize, ← USize.size_eq_two_pow, Nat.mod_eq_of_lt hnLt]
  have hofNatEq : UInt64.ofNat nU64.toNat = nU64 := UInt64.ofNat_toNat
  have hElemD : ∀ j, j < nU64.toNat →
      (getSlotD hi sDst + (i0 + UInt64.ofNat j)).toUSize.toNat = dstStart.toNat + j := by
    intro j hj
    have hE := checkAddrRangeU64_elem (spec := ⟨sDst, none, false, 0⟩) hmem hdst hj (hstepI0 j hj).1
    unfold evalMemAddr at hE; dsimp only at hE
    rw [UInt64.add_zero, show MemWidth.w1.shift.toUInt64 = 0 from rfl, u64_shl0] at hE
    dsimp only [i0]; rw [hE.1]
    have h2 := hE.2.2.1; dsimp only [MemWidth.bytes] at h2 ⊢; rw [Nat.mul_one] at h2 ⊢; exact h2
  have hElemS : ∀ j, j < nU64.toNat →
      (getSlotD hi sSrc + ((i0 + UInt64.ofNat j) <<< 1)).toUSize.toNat =
        srcStart.toNat + j * 2 := by
    intro j hj
    have hj2Lt : 2 * j < (nU64 <<< 1).toNat := by
      rw [hshP.2.1, Nat.mul_comm 2 j]; exact Nat.mul_lt_mul_of_pos_right hj (by decide)
    obtain ⟨hadd2, hshEq⟩ := nat_shl1_add_eq hj (hstepI0 j hj).1 hshP.1 hshP.2.2
    have hE := checkAddrRangeU64_elem (spec := ⟨sSrc, none, false, 0⟩) hmem hsrc hj2Lt hadd2
    unfold evalMemAddr at hE; dsimp only at hE
    rw [UInt64.add_zero, show MemWidth.w1.shift.toUInt64 = 0 from rfl, u64_shl0] at hE
    dsimp only [i0] at hshEq ⊢; rw [hshEq, hE.1]
    have h2 := hE.2.2.1; dsimp only [MemWidth.bytes] at h2 ⊢
    rw [Nat.mul_one, Nat.mul_comm 2 j] at h2 ⊢; exact h2
  have hadd1OfLt : ∀ j, j < nU64.toNat →
      (i0 + UInt64.ofNat j) + 1 = i0 + UInt64.ofNat (j + 1) :=
    fun j hj => nat_u64_add1_of_lt hj hSum64 (hstepI0 j hj).1
  have hrec : ∀ (r j : Nat) (hj : j + (r + 1) = nU64.toNat) (dstOff srcOff rem : USize)
      (hdOff : dstOff.toNat = dstStart.toNat + j)
      (hsOff : srcOff.toNat = srcStart.toNat + j * 2) (hremN : rem.toNat = r + 1)
      (pcC : USize) (hiC memC : ByteArray) (hhiC : hiC.size = hi.size)
      (hmemC : memC.size = mem.size) (hpcC : pcC.toNat = fn.entry.toNat + hdr)
      (hIC : getSlotD hiC sIdx = i0 + UInt64.ofNat j)
      (hLC : getSlotD hiC sLim = getSlotD hi sLim)
      (hSC : getSlotD hiC sSrc = getSlotD hi sSrc)
      (hDC : getSlotD hiC sDst = getSlotD hi sDst)
      (hPrC : ∀ s : Slot, s ≠ sIdx → s ≠ t → s ≠ b → getSlotD hiC s = getSlotD hi s)
      (hfitDC : dstOff.toNat + rem.toNat ≤ memC.size)
      (hfitSC : srcOff.toNat + rem.toNat * 2 ≤ memC.size),
      ∃ pcEnd hiEnd, pcEnd.toNat = fn.entry.toNat + (hdr + 5) ∧
        LocalSteps P pcC hiC memC pcEnd hiEnd
          (memCondCopy1S2Exec dstOff srcOff rem memC (hmemC ▸ hmem) hfitDC hfitSC) ∧
        hiEnd.size = hi.size ∧ getSlotD hiEnd sIdx = iEnd ∧
        (∀ s : Slot, s ≠ sIdx → s ≠ t → s ≠ b → getSlotD hiEnd s = getSlotD hi s) := by
    intro r; induction r with
    | zero =>
      intro j hj dstOff srcOff rem hdOff hsOff hremN pcC hiC memC hhiC hmemC hpcC
        hIC hLC hSC hDC hPrC hfitDC hfitSC
      have hbeqF : (rem == 0) = false := beq_false_of_ne fun h => by subst h; simp at hremN
      have hjLt : j < nU64.toNat := nat_j_lt_of_sum hj; have hadd1Eq := hadd1OfLt j hjLt
      obtain ⟨pcN, hiN, hpcN, hst1, hszN, hIN, _, _, _, hPN⟩ :=
        condCopy1S2_step1 hwf hcode hst5 hs0 hs1 hs2 hs3 hs4 hSkip hBack hIdxLt hLimLt hSrcLt
          hDstLt hTLt hBLt hILim hISrc hIDst hTI hTLim hTSrc hTDst hBI hBLim hBSrc hBDst
          hhi hmem hns hfitD hfitS hElemD hElemS hjLt hdOff hsOff hhiC hmemC hpcC hIC hLC hSC hDC
      have hiEndJ : getSlotD hiC sIdx + 1 = iEnd := by rw [hIC, hadd1Eq, hj, hofNatEq, hiEndEq]
      have hnlt : ¬ (getSlotD hiC sIdx + 1 < getSlotD hi sLim) := by
        rw [hiEndJ]; simpa [loopCond] using hcondF0
      simp only [hnlt, ↓reduceIte] at hpcN
      have hrem1_0 : ((rem - 1) == 0) = true := sc_usize_sub1_eq_zero hremN
      have hS0 : srcOff.toNat < memC.size := nat_add_lt_mem (hremN ▸ hfitSC) 0 (by decide)
      have hD0 : dstOff.toNat < memC.size :=
        nat_add_lt_mem (k := 1) (by simpa [hremN] using hfitDC) 0 (by decide)
      have hexecEq : memCondCopy1S2Exec dstOff srcOff rem memC (hmemC ▸ hmem) hfitDC hfitSC =
          (if memC.uget srcOff hS0 == 0 then memC
           else memC.uset dstOff (memC.uget srcOff hS0) hD0) := by
        rw [memCondCopy1S2Exec]; simp only [hbeqF, Bool.false_eq_true, ↓reduceDIte]
        rw [memCondCopy1S2Exec]; simp only [hrem1_0, ↓reduceDIte]
      rw [hexecEq]
      exact ⟨pcN, hiN, hpcN, hst1, hszN, hIN.trans hiEndJ,
        fun s hI hT hB => (hPN s hI hT hB).trans (hPrC s hI hT hB)⟩
    | succ r' ih =>
      intro j hj dstOff srcOff rem hdOff hsOff hremN pcC hiC memC hhiC hmemC hpcC
        hIC hLC hSC hDC hPrC hfitDC hfitSC
      have hbeqF : (rem == 0) = false := beq_false_of_ne fun h => by subst h; simp at hremN
      have hjLt : j < nU64.toNat := nat_j_lt_of_sum hj; have hadd1Eq := hadd1OfLt j hjLt
      obtain ⟨pcN, hiN, hpcN, hst1, hszN, hIN, hLN, hSN, hDN, hPN⟩ :=
        condCopy1S2_step1 hwf hcode hst5 hs0 hs1 hs2 hs3 hs4 hSkip hBack hIdxLt hLimLt hSrcLt
          hDstLt hTLt hBLt hILim hISrc hIDst hTI hTLim hTSrc hTDst hBI hBLim hBSrc hBDst
          hhi hmem hns hfitD hfitS hElemD hElemS hjLt hdOff hsOff hhiC hmemC hpcC hIC hLC hSC hDC
      have hlt1 : getSlotD hiC sIdx + 1 < getSlotD hi sLim := by
        rw [hIC, hadd1Eq]; simpa [loopCond] using hcondT0 j (nat_j1_lt_of_sum hj)
      simp only [hlt1, ↓reduceIte] at hpcN
      have hS0 : srcOff.toNat < memC.size := nat_add_lt_mem (hremN ▸ hfitSC) 0 (by decide)
      have hD0 : dstOff.toNat < memC.size :=
        nat_add_lt_mem (k := 1) (by simpa [hremN] using hfitDC) 0 (by decide)
      let memN := if memC.uget srcOff hS0 == 0 then memC
        else memC.uset dstOff (memC.uget srcOff hS0) hD0
      have hmemN : memN.size = mem.size :=
        (by dsimp only [memN]
            by_cases hbz : (memC.uget srcOff hS0 == 0) = true
            · rw [ite_eq_left hbz]
            · rw [ite_eq_right hbz]; exact Array.size_uset _ : memN.size = memC.size).trans hmemC
      have hnextD : (dstOff + 1).toNat = dstStart.toNat + (j + 1) := by
        simpa [Nat.mul_one] using usize_add_step_toNat (k := 1) usize_one_toNat
          (by simpa [Nat.mul_one] using hdOff) hj (by simpa [Nat.mul_one] using hfitD) hmem
      have hnextS : (srcOff + 2).toNat = srcStart.toNat + (j + 1) * 2 :=
        usize_add_step_toNat usize_two_toNat hsOff hj hfitS hmem
      have hsubN : (rem - 1).toNat = r' + 1 := sc_usize_sub1 hremN
      have hfitDN : (dstOff + 1).toNat + (rem - 1).toNat ≤ memN.size := by
        rw [hmemN, hnextD, hsubN]
        have hf1 : dstStart.toNat + nU64.toNat * 1 ≤ mem.size := by simpa [Nat.mul_one] using hfitD
        simpa [Nat.mul_one] using nat_fit_k (k := 1) (nat_j1_sum hj) hf1
      have hfitSN : (srcOff + 2).toNat + (rem - 1).toNat * 2 ≤ memN.size := by
        rw [hmemN, hnextS, hsubN]; exact nat_fit_k (nat_j1_sum hj) hfitS
      obtain ⟨pcE, hiE, hpcE, hst2, hszE, hIE, hPE⟩ :=
        ih (j + 1) (nat_j1_sum hj) (dstOff + 1) (srcOff + 2) (rem - 1) hnextD hnextS hsubN
          pcN hiN memN hszN hmemN hpcN (by rw [hIN, hIC, hadd1Eq]) hLN hSN hDN
          (fun s hI hT hB => (hPN s hI hT hB).trans (hPrC s hI hT hB)) hfitDN hfitSN
      have hexecStep : memCondCopy1S2Exec dstOff srcOff rem memC (hmemC ▸ hmem) hfitDC hfitSC =
          memCondCopy1S2Exec (dstOff + 1) (srcOff + 2) (rem - 1) memN (hmemN ▸ hmem)
            hfitDN hfitSN := by
        conv => lhs; rw [memCondCopy1S2Exec]
        simp only [hbeqF, Bool.false_eq_true, ↓reduceDIte]; rfl
      rw [hexecStep]; exact ⟨pcE, hiE, hpcE, hst1.trans hst2, hszE, hIE, hPE⟩
  obtain ⟨pcE, hiE, hpcE, hsteps, hszE, hIE, hPE⟩ :=
    hrec (nU64.toNat - 1) 0 (nat_zero_add_sub1_succ hnPos) dstOff0 srcOff0 rem0
      (by rw [Nat.add_zero]; exact hdU0) (by rw [Nat.zero_mul, Nat.add_zero]; exact hsU0)
      (hnU0.trans (nat_sub1_succ_of_pos hnPos).symm)
      pc hi mem rfl rfl hpc (by simp [i0]) rfl rfl rfl (fun _ _ _ _ => rfl)
      (by rw [hdU0, hnU0]; exact hfitD) (by rw [hsU0, hnU0]; exact hfitS)
  have hmExecEq : mem' = memCondCopy1S2Exec dstOff0 srcOff0 rem0 mem hmem
      (by rw [hdU0, hnU0]; exact hfitD) (by rw [hsU0, hnU0]; exact hfitS) := hm'Eq
  rw [← hmExecEq] at hsteps
  refine ⟨pcE, hiE, hpcE, hsteps,
    ⟨hExSz, hszE.symm ▸ hns, hszE.symm ▸ hhi, hhi'Sz.symm ▸ hns, hhi'Sz.symm ▸ hhi,
      fun s hs hlv ha hb hza hzb => ?_⟩, hszE, hhi'Sz, hmem'Sz⟩
  rw [← getSlotD_eq ha hza, ← getSlotD_eq hb hzb,
    hSlots s (fun _ h => by cases h) (fun _ _ h => by cases h)]
  unfold applyKernelSlots; dsimp only
  by_cases hs1 : s = sIdx
  · subst hs1; simp [hIE]
  · simp only [hs1, reduceCtorEq, ↓reduceIte]
    have hT : s ≠ t := fun h => by subst h; rw [hTEx] at hlv; cases hlv
    have hB : s ≠ b := fun h => by subst h; rw [hBEx] at hlv; cases hlv
    exact (hPE s hs1 hT hB).symm
private theorem memKernel_mkAgree {ns : UInt16} {exitRow : Array Bool}
    {hi hi' hiEnd : ByteArray} {hhi : hi.size < USize.size}
    (hns : ns.toNat * 8 ≤ hi.size) (hhi'Sz : hi'.size = hi.size)
    (hESz : hiEnd.size = hi.size) (hRowSz : exitRow.size = ns.toNat)
    (hag : ∀ s : Slot, s.toNat < ns.toNat → exitRow.getD s.toNat false = true →
      getSlotD hiEnd s = getSlotD hi' s) :
    FrameLiveAgree ns exitRow hiEnd hi' :=
  ⟨hRowSz, hESz.symm ▸ hns, hESz.symm ▸ hhi, hhi'Sz.symm ▸ hns, hhi'Sz.symm ▸ hhi,
    fun s hs hlv ha hb hza hzb => by
      rw [← getSlotD_eq ha hza, ← getSlotD_eq hb hzb]; exact (hag s hs hlv).symm⟩
private theorem memKernel_mkLD {P : Prog} {fn : FnInfo} {slice : Array Instr}
    {desc : MemKernelDesc} {hi mem mem' : ByteArray} {hhi : hi.size < USize.size}
    {hmem : mem.size < USize.size} {nU64 dstIdx0 dstStart srcStart : UInt64}
    (hwf : Prog.wf P = true)
    (hcode : ∀ k, k < slice.size → fn.entry.toNat + k < P.code.size ∧
      P.code[fn.entry.toNat + k]? = slice[k]?)
    (hns : fn.numSlots.toNat * 8 ≤ hi.size)
    (hstepI0 : ∀ k, k < nU64.toNat →
      (getSlotD hi desc.sIdx + UInt64.ofNat k).toNat = (getSlotD hi desc.sIdx).toNat + k ∧
      stepMemIdx desc.idx32 (getSlotD hi desc.sIdx + UInt64.ofNat k) =
        getSlotD hi desc.sIdx + UInt64.ofNat (k + 1))
    (hdi0N : desc.sDstIdx? = none → dstIdx0 = getSlotD hi desc.sIdx)
    (hwrap : ∀ sO, desc.sDstIdx? = some sO → checkDstIdxWrap dstIdx0 nU64 desc.idx32 = true)
    (hsubNz : desc.dstIdxSub1 = true → dstIdx0 ≠ 0)
    (hdar : checkAddrRangeU64 mem.size.toUInt64 desc.width (memSub1 desc.dstIdxSub1 dstIdx0) nU64
      (getSlotD hi desc.dst.sBase) (evalOptSlotD desc.dst.sOff? hi) desc.dst.disp
      desc.dst.sOff?.isSome desc.dst.off32 = some dstStart)
    (hCpyM : ∀ src, desc.op = .memcpy src →
      checkAddrRangeU64 mem.size.toUInt64 desc.width (getSlotD hi desc.sIdx) nU64
        (getSlotD hi src.sBase) (evalOptSlotD src.sOff? hi)
        src.disp src.sOff?.isSome src.off32 = some srcStart ∧
      mem' = runMemCpy desc.width dstStart srcStart nU64.toNat mem)
    (hCfM : ∀ src valSrc, desc.op = .copyFill src valSrc →
      checkAddrRangeU64 mem.size.toUInt64 desc.width (getSlotD hi desc.sIdx) nU64
        (getSlotD hi src.sBase) (evalOptSlotD src.sOff? hi)
        src.disp src.sOff?.isSome src.off32 = some srcStart ∧
      checkDisjointU64 dstStart srcStart (nU64 <<< desc.width.shift.toUInt64) = true ∧
      mem' = runMemCopyFill desc.width (evalValSrcD valSrc hi)
        dstStart srcStart nU64.toNat mem) :
    LoopData P fn slice desc hi mem (getSlotD hi desc.sIdx) dstIdx0 dstStart srcStart nU64 :=
  let hstepD := fun sO hO k hk => (checkDstIdxWrap_elem (hwrap sO hO)).2.2 k hk
  let hSrcAr : ∀ src, MemOpHasSrc desc.op src →
      checkAddrRangeU64 mem.size.toUInt64 desc.width (getSlotD hi desc.sIdx) nU64
        (getSlotD hi src.sBase) (evalOptSlotD src.sOff? hi)
        src.disp src.sOff?.isSome src.off32 = some srcStart := fun src hSrc => by
    cases hop : desc.op with
    | memset _ => rw [hop] at hSrc; cases hSrc
    | memcpy s => rw [hop] at hSrc; cases hSrc; exact (hCpyM src hop).1
    | copyFill s v => rw [hop] at hSrc; cases hSrc; exact (hCfM src v hop).1
  ⟨⟨hmem, checkAddrRangeU64_fit hmem hdar,
    fun src hOp => checkAddrRangeU64_fit hmem (hSrcAr src hOp)⟩,
   ⟨hwf, hcode, hns, hhi⟩,
   ⟨hdi0N, fun k hk => (hstepI0 k hk).2, fun sO hO k hk => (hstepD sO hO k hk).2⟩,
   ⟨fun k hk => by
      have haddK : (dstIdx0 + UInt64.ofNat k).toNat = dstIdx0.toNat + k := by
        cases hsd : desc.sDstIdx? with
        | none => rw [hdi0N hsd]; exact (hstepI0 k hk).1
        | some sO => exact (hstepD sO hsd k hk).1
      obtain ⟨hsubEq, hsubAdd⟩ := memSub1_add_ofNat hsubNz haddK
      rw [hsubEq]; exact checkAddrRangeU64_elem hmem hdar hk hsubAdd,
    fun src hOp k hk => checkAddrRangeU64_elem hmem (hSrcAr src hOp) hk (hstepI0 k hk).1⟩⟩
private theorem memKernel_finishNonZero {P : Prog} {fn : FnInfo} {slice : Array Instr}
    {liveIn : Array (Array Bool)} {desc : MemKernelDesc} {pc : USize}
    {hi mem hi' mem' : ByteArray} {hhi : hi.size < USize.size} {hmem : mem.size < USize.size}
    {nU64 iEnd dstIdx0 dstStart srcStart : UInt64} {mCount : Nat}
    (hns : fn.numSlots.toNat * 8 ≤ hi.size) (hhi'Sz : hi'.size = hi.size)
    (hmem'Sz : mem'.size = mem.size) (hiEndEq : getSlotD hi desc.sIdx + nU64 = iEnd)
    (ld : LoopData P fn slice desc hi mem (getSlotD hi desc.sIdx) dstIdx0 dstStart srcStart nU64)
    (hmEqN : mCount = nU64.toNat) (hk0 : 0 + mCount = nU64.toNat)
    (lp : LoopPost P fn liveIn desc hi mem (getSlotD hi desc.sIdx) dstIdx0 dstStart srcStart
      nU64 ld.1.1 ld.1.2.1 ld.1.2.2 0 mCount hk0 pc hi mem rfl)
    (hRowSz : (liveIn.getD desc.exitOff #[]).size = fn.numSlots.toNat)
    (hSetM : ∀ valSrc, desc.op = .memset valSrc →
      ∃ hfitD', mem' = runMemSet desc.width (evalValSrcD valSrc hi)
        dstStart nU64.toNat mem hmem hfitD')
    (hCpyM : ∀ src, desc.op = .memcpy src →
      checkAddrRangeU64 mem.size.toUInt64 desc.width (getSlotD hi desc.sIdx) nU64
        (getSlotD hi src.sBase) (evalOptSlotD src.sOff? hi)
        src.disp src.sOff?.isSome src.off32 = some srcStart ∧
      mem' = runMemCpy desc.width dstStart srcStart nU64.toNat mem)
    (hCfM : ∀ src valSrc, desc.op = .copyFill src valSrc →
      checkAddrRangeU64 mem.size.toUInt64 desc.width (getSlotD hi desc.sIdx) nU64
        (getSlotD hi src.sBase) (evalOptSlotD src.sOff? hi)
        src.disp src.sOff?.isSome src.off32 = some srcStart ∧
      checkDisjointU64 dstStart srcStart (nU64 <<< desc.width.shift.toUInt64) = true ∧
      mem' = runMemCopyFill desc.width (evalValSrcD valSrc hi)
        dstStart srcStart nU64.toNat mem)
    (hSlot : ∀ s : Slot,
      getSlotD hi' s = applyKernelSlots desc iEnd dstIdx0 nU64 (getSlotD hi) s) :
    ∃ pcEnd hiEnd, pcEnd.toNat = fn.entry.toNat + desc.exitOff ∧
      LocalSteps P pc hi mem pcEnd hiEnd mem' ∧
      FrameLiveAgree fn.numSlots (liveIn.getD desc.exitOff #[]) hiEnd hi' ∧
      hiEnd.size = hi.size ∧ hi'.size = hi.size ∧ mem'.size = mem.size := by
  have hofNatEq : UInt64.ofNat nU64.toNat = nU64 := UInt64.ofNat_toNat
  obtain ⟨pcEnd, hiEnd, memEnd, ⟨hpcEnd, hsteps, hESz, _⟩, ⟨hIE, hDE, hFE, hLE⟩,
    hSetE, hCpyE, hCfE⟩ := lp
  have hmemEq : memEnd = mem' := by
    cases hOp : desc.op with
    | memset valSrc =>
      obtain ⟨_, hmR⟩ := hSetM valSrc hOp; rw [hSetE valSrc hOp, hmR, runMemSet_eq_seq]
      exact seqMemSetBA_congr (by rw [Nat.zero_mul, Nat.add_zero]) hmEqN rfl
    | memcpy src =>
      obtain ⟨_, hmR⟩ := hCpyM src hOp
      rw [hCpyE src hOp, hmR, runMemCpy_eq_seq_any desc.width dstStart srcStart nU64.toNat mem
        hmem ld.1.2.1 (ld.1.2.2 src (by rw [hOp]; rfl))]
      exact seqMemCpyBA_congr (by rw [Nat.zero_mul, Nat.add_zero])
        (by rw [Nat.zero_mul, Nat.add_zero]) hmEqN rfl
    | copyFill src valSrc =>
      obtain ⟨_, _, hmR⟩ := hCfM src valSrc hOp
      rw [hCfE src valSrc hOp, hmR,
        runMemCopyFill_eq_seq_any desc.width _ dstStart srcStart nU64.toNat mem
          hmem ld.1.2.1 (ld.1.2.2 src (by rw [hOp]; rfl))]
      exact seqMemCopyFillBA_congr rfl (by rw [Nat.zero_mul, Nat.add_zero])
        (by rw [Nat.zero_mul, Nat.add_zero]) hmEqN rfl
  subst hmemEq
  refine ⟨pcEnd, hiEnd, hpcEnd, hsteps,
    memKernel_mkAgree (hhi := hhi) hns hhi'Sz hESz hRowSz fun s hs hlv => ?_,
    hESz, hhi'Sz, hmem'Sz⟩
  rw [hSlot s]; unfold applyKernelSlots
  by_cases hs1 : s = desc.sIdx
  · subst hs1; simp [hIE, hofNatEq, hiEndEq]
  · by_cases hs2 : desc.sDstIdx? = some s
    · simp [hs1, hs2, hDE s hs2, hofNatEq]
    · simp only [hs1, hs2, ↓reduceIte]
      cases hcf : desc.constFixup? with
      | none =>
        exact hLE s hs hlv hs1 (fun sO hO hEq => hs2 (hEq ▸ hO))
          (fun _ _ h => by rw [hcf] at h; cases h)
      | some p =>
        rcases p with ⟨sC, cVal⟩; by_cases hs3 : s = sC
        · subst hs3; simp [hFE s cVal hcf]
        · simp only [hs3, ↓reduceIte]
          exact hLE s hs hlv hs1 (fun sO hO hEq => hs2 (hEq ▸ hO))
            (fun _ _ hEq => by rw [hcf] at hEq; cases Option.some.inj hEq; exact hs3)
private theorem checkMemKernelAt_localSteps_sound {P : Prog} {fn : FnInfo} {slice : Array Instr}
    {liveIn : Array (Array Bool)} {desc : MemKernelDesc}
    {pc : USize} {hi mem hi' mem' : ByteArray} {hhi : hi.size < USize.size}
    (hwf : Prog.wf P = true) (hbound : fn.entry.toNat + fn.codeLen.toNat ≤ P.code.size)
    (hslice : slice = extractSlice P.code fn)
    (hchk : checkMemKernelAt P.fns fn slice liveIn desc.headerOff = some desc)
    (hpc : pc.toNat = fn.entry.toNat + desc.headerOff) (hns : fn.numSlots.toNat * 8 ≤ hi.size)
    (hrun : execMemKernelHi desc hi mem hhi = .ok () hi' mem') :
    ∃ pcEnd hiEnd, pcEnd.toNat = fn.entry.toNat + desc.exitOff ∧
      LocalSteps P pc hi mem pcEnd hiEnd mem' ∧
      FrameLiveAgree fn.numSlots (liveIn.getD desc.exitOff #[]) hiEnd hi' ∧
      hiEnd.size = hi.size ∧ hi'.size = hi.size ∧ mem'.size = mem.size := by
  have hcode := extractSlice_code_props hbound hslice
  rcases checkMemKernelAt_cases hchk with
    ⟨hinfo, stEnd, hmemL, heval, hv⟩ |
    ⟨latch, linfo, stBody, stEnd, hm, heval, hsym, hv⟩ |
    hScat | hCond
  · obtain ⟨hmem, nU64, iEnd, hhi'Sz, hmem'Sz, htc, hcases⟩ :=
      execMemKernelHi_unpack hv.not_isIndScatter4 hv.not_isCondCopy1Stride2 hrun
    obtain ⟨_, _, hiEndEq, hstepI0, hUnrotTC, _⟩ := computeTripCount?_props htc
    have hofNatEq : UInt64.ofNat nU64.toNat = nU64 := UInt64.ofNat_toNat
    rcases hcases with
      ⟨hn0, hhiEq, hmemEq⟩ |
      ⟨hnNe, dstIdx0, dstStart, srcStart, hdi0, hdi0N, hwrap, hsubNz, hdar,
       hSetM, hCpyM, hCfM, hhi'Slot⟩
    · subst hi'; subst mem'
      obtain ⟨hcond0, _⟩ := (hUnrotTC hv.rotEq).1 hn0
      obtain ⟨_, _, _, pcEnd, hiEnd, hpcEnd, hsteps, hESz, hagH⟩ := matchMemHeaders?_exec hwf hcode
        hns hhi hmem hmemL hv.sIdxLt hv.lim_lt (fun hc hC => (hv.hCmpOk hc hC).1) hpc
      rw [show loopCond hinfo.inclusive (getSlotD hi hinfo.sIdx) (evalLimSlotD hinfo.lim hi) =
          false from by rw [← hv.sIdxEq, ← hv.limEq, ← hv.inclEq]; exact hcond0] at hpcEnd
      simp only [Bool.false_eq_true, ↓reduceIte, ← hv.exitEq] at hpcEnd
      exact ⟨pcEnd, hiEnd, hpcEnd, hsteps,
        memKernel_mkAgree (hhi := hhi) hns rfl hESz (hv.exitEq ▸ hv.exitLiveSz)
          (fun s hs hlv =>
            hagH s hs (fun h => by rw [hcmp_dead_unrot heval hv h] at hlv; cases hlv)),
        hESz, rfl, rfl⟩
    · obtain ⟨hcondT0, hcondF0⟩ := (hUnrotTC hv.rotEq).2 hnNe
      have ld := memKernel_mkLD (hhi := hhi) (hmem := hmem) hwf hcode hns hstepI0
        hdi0N hwrap hsubNz hdar hCpyM hCfM
      exact memKernel_finishNonZero (hhi := hhi) (hmem := hmem) hns hhi'Sz hmem'Sz hiEndEq.symm
        ld rfl (Nat.zero_add _)
        (memKernel_unrot_loop ld hmemL heval hv (by rw [← hv.inclEq, ← hv.limEq]; exact hcondT0)
          (by rw [← hv.inclEq, ← hv.limEq, hofNatEq, ← hiEndEq]; exact hcondF0)
          nU64.toNat 0 (Nat.zero_add _) pc hi mem (hv.hdrEq ▸ hpc) rfl rfl (by simp)
          (by simp [hdi0]) (fun _ _ _ => rfl) (fun _ _ _ _ _ => rfl))
        (hv.exitEq ▸ hv.exitLiveSz) hSetM hCpyM hCfM
        (fun s => hhi'Slot s hv.dstIdx_ne (fun _ _ hF => by rw [hv.fixUnrot rfl] at hF; cases hF))
  · obtain ⟨hmem, nU64, iEnd, hhi'Sz, hmem'Sz, htc, hcases⟩ :=
      execMemKernelHi_unpack hv.not_isIndScatter4 hv.not_isCondCopy1Stride2 hrun
    obtain ⟨_, _, hiEndEq, hstepI0, _, hRotTC⟩ := computeTripCount?_props htc
    have hofNatEq : UInt64.ofNat nU64.toNat = nU64 := UInt64.ofNat_toNat
    obtain ⟨hnPos, hcondT0, hcondF0⟩ := hRotTC hv.rotEq
    rcases hcases with
      ⟨rfl, _, _⟩ |
      ⟨_, dstIdx0, dstStart, srcStart, hdi0, hdi0N, hwrap, hsubNz, hdar,
       hSetM, hCpyM, hCfM, hhi'Slot⟩
    · simp at hnPos
    · have ld := memKernel_mkLD (hhi := hhi) (hmem := hmem) hwf hcode hns hstepI0
        hdi0N hwrap hsubNz hdar hCpyM hCfM
      have hrem0 : nU64.toNat - 1 + 1 = nU64.toNat := nat_sub1_succ_of_pos hnPos
      exact memKernel_finishNonZero (hhi := hhi) (hmem := hmem) hns hhi'Sz hmem'Sz hiEndEq.symm
        ld hrem0 (nat_zero_add_sub1_succ hnPos)
        (memKernel_rot_loop ld hm heval hsym hv (by rw [← hv.inclEq, ← hv.limEq]; exact hcondT0)
          (by rw [← hv.inclEq, ← hv.limEq, hofNatEq, ← hiEndEq]; exact hcondF0)
          (nU64.toNat - 1) 0 (nat_zero_add_sub1_succ hnPos) pc hi mem (hv.hdrEq ▸ hpc) rfl rfl
          (by simp) (by simp [hdi0]) (fun _ _ _ => rfl))
        (hv.exitEq ▸ hv.exitLiveSz) hSetM hCpyM hCfM
        (fun s => hhi'Slot s hv.dstIdx_ne
          (fun sC cVal hF => let h := hv.fixOk sC cVal hF; ⟨hv.sIdxEq.symm ▸ h.2.1, h.2.2.1⟩))
  · exact checkMemIndScatter4At_sound hwf hcode hScat hpc hns hrun
  · exact checkMemCondCopy1S2At_sound hwf hcode hCond hpc hns hrun
/-- Main Wave-2 soundness theorem directly against `BankCfg` / `stepBank` / `PackedStepRel`. -/
public theorem checkMemKernelAt_packedStepRel_sound {P : Prog} {fn : FnInfo}
    {slice : Array Instr} {liveIn : Array (Array Bool)} {desc : MemKernelDesc}
    {c : BankCfg} {hi' mem' : ByteArray} {hhi : c.hi.size < USize.size}
    (hwf : Prog.wf P = true) (hbound : fn.entry.toNat + fn.codeLen.toNat ≤ P.code.size)
    (hslice : slice = extractSlice P.code fn)
    (hchk : checkMemKernelAt P.fns fn slice liveIn desc.headerOff = some desc)
    (hpc : c.pc.toNat = fn.entry.toNat + desc.headerOff)
    (hns : fn.numSlots.toNat * 8 ≤ c.hi.size) (hbank : CallBankOk c.bank)
    (hrun : execMemKernelHi desc c.hi c.mem hhi = .ok () hi' mem') :
    ∃ pcEnd hiEnd, pcEnd.toNat = fn.entry.toNat + desc.exitOff ∧
      PackedStepRel P c (.next pcEnd hiEnd mem' c.bank) ∧
      FrameLiveAgree fn.numSlots (liveIn.getD desc.exitOff #[]) hiEnd hi' ∧
      hiEnd.size = c.hi.size ∧ hi'.size = c.hi.size ∧ mem'.size = c.mem.size := by
  obtain ⟨pcEnd, hiEnd, hpcEnd, hloc, hag, hESz, hhi'Sz, hmem'Sz⟩ :=
    checkMemKernelAt_localSteps_sound hwf hbound hslice hchk hpc hns hrun
  exact ⟨pcEnd, hiEnd, hpcEnd, hloc.toPackedStepRel hbank, hag, hESz, hhi'Sz, hmem'Sz⟩
/-- Direct multi-step `VM.stepSafe` soundness theorem for `MemKernel`. -/
public theorem checkMemKernelAt_vmStepSafe_sound {P : Prog} {fn : FnInfo}
    {slice : Array Instr} {liveIn : Array (Array Bool)} {desc : MemKernelDesc}
    {s : VM.State} {hi' mem' : ByteArray} {hhi : s.hi.size < USize.size}
    (hwf : Prog.wf P = true) (hbound : fn.entry.toNat + fn.codeLen.toNat ≤ P.code.size)
    (hslice : slice = extractSlice P.code fn)
    (hchk : checkMemKernelAt P.fns fn slice liveIn desc.headerOff = some desc)
    (hpc : s.pc.toNat = fn.entry.toNat + desc.headerOff) (hns : fn.numSlots.toNat * 8 ≤ s.hi.size)
    (hrun : execMemKernelHi desc s.hi s.mem hhi = .ok () hi' mem') :
    ∃ pcEnd hiEnd, pcEnd.toNat = fn.entry.toNat + desc.exitOff ∧
      VMSafeSteps P s ⟨pcEnd, hiEnd, mem', s.stk, s.retCount⟩ ∧
      FrameLiveAgree fn.numSlots (liveIn.getD desc.exitOff #[]) hiEnd hi' ∧
      hiEnd.size = s.hi.size ∧ hi'.size = s.hi.size ∧ mem'.size = s.mem.size := by
  obtain ⟨pcEnd, hiEnd, hpcEnd, hloc, hag, hESz, hhi'Sz, hmem'Sz⟩ :=
    checkMemKernelAt_localSteps_sound hwf hbound hslice hchk hpc hns hrun
  exact ⟨pcEnd, hiEnd, hpcEnd, hloc.toVMSafeSteps s.stk s.retCount, hag, hESz, hhi'Sz, hmem'Sz⟩
/-- Side-table validator soundness (matching `Pack64.checkLimbSideTable_sound`). -/
public theorem checkMemSideTable_sound {P : Prog} {entries : Array (Nat × MemKernelDesc)}
    (hchk : checkMemSideTable P entries = true) {i : Nat} {fnIdx : Nat} {desc : MemKernelDesc}
    (hget : entries[i]? = some (fnIdx, desc)) :
    ∃ fn, P.fns[fnIdx]? = some fn ∧
      let slice := extractSlice P.code fn; let liveIn := computeLiveHints P.fns fn slice
      checkFnLive P.fns fn slice liveIn = true ∧
      checkMemKernelAt P.fns fn slice liveIn desc.headerOff = some desc ∧
      memDescSlotsLive (liveIn.getD desc.headerOff #[]) desc = true :=
  checkKernelSideTable_sound_of memKernelDesc_eq_of_beq
    (fun fn slice liveIn d => checkMemKernelAt P.fns fn slice liveIn d.headerOff)
    (fun _ _ liveIn d => memDescSlotsLive (liveIn.getD d.headerOff #[]) d) hchk hget
/-- `n`-step `PackedStepRel` loop harness matching `Pack64Lemmas.limbKernel_packedStepRel_iter`. -/
public theorem memKernel_packedStepRel_iter {P : Prog} (Inv : Nat → BankCfg → Prop)
    (hiter : ∀ rem c, Inv (rem + 1) c →
      ∃ c', PackedStepRel P c (.next c'.pc c'.hi c'.mem c'.bank) ∧ Inv rem c')
    (n : Nat) (hn : 0 < n) (c0 : BankCfg) (h0 : Inv n c0) :
    ∃ cEnd, PackedStepRel P c0 (.next cEnd.pc cEnd.hi cEnd.mem cEnd.bank) ∧ Inv 0 cEnd := by
  cases n with
  | zero => exact absurd hn (Nat.lt_irrefl 0)
  | succ k => exact PackedStepRel.of_iter Inv hiter k c0 h0
/-- Slot-bounds predicate for `MemKernelDesc` (matching `LimbDescSlotsInBounds`). -/
public def MemDescSlotsInBounds (ns : Nat) (d : MemKernelDesc) : Prop :=
  d.sIdx.toNat < ns ∧ (∀ sO, d.sDstIdx? = some sO → sO.toNat < ns) ∧
  (∀ sL, d.lim = .slot sL → sL.toNat < ns) ∧ d.dst.sBase.toNat < ns ∧
  (∀ sO, d.dst.sOff? = some sO → sO.toNat < ns) ∧
  (∀ sV, d.op = .memset (.slot sV) → sV.toNat < ns) ∧
  (∀ src, MemOpHasSrc d.op src → src.sBase.toNat < ns ∧ ∀ sO, src.sOff? = some sO → sO.toNat < ns) ∧
  (∀ src sV, d.op = .copyFill src (.slot sV) → sV.toNat < ns) ∧
  (∀ sC cVal, d.constFixup? = some (sC, cVal) → sC.toNat < ns)
private theorem refines_zero_trips {ns : UInt16} {hdrRow exitRow : Array Bool}
    {desc : MemKernelDesc} {af : List UInt64} {hi : ByteArray} {iEnd : UInt64}
    (hrel : FrameLiveRel ns hdrRow af hi) (hexitSz : exitRow.size = ns.toNat)
    (hlIdx : hdrRow.getD desc.sIdx.toNat false = true)
    (hlDstI : match desc.sDstIdx? with
      | none => true | some sO => hdrRow.getD sO.toNat false = true)
    (hrot0 : desc.isRotated = false → desc.constFixup? = none)
    (htc : computeTripCount? (getSlotD hi desc.sIdx) (evalLimSlotD desc.lim hi)
      desc.inclusive desc.idx32 desc.isRotated = some (0, iEnd))
    (hprop : ∀ u, u < ns.toNat → exitRow.getD u false = true →
      u ≠ desc.sIdx.toNat → (∀ sO, desc.sDstIdx? = some sO → u ≠ sO.toNat) →
      (∀ sC cVal, desc.constFixup? = some (sC, cVal) → u ≠ sC.toNat) →
      hdrRow.getD u false = true) :
    FrameLiveRel ns exitRow af hi := by
  have hcfNone : desc.constFixup? = none := by
    cases hr : desc.isRotated with
    | false => exact hrot0 hr
    | true =>
      exact absurd ((computeTripCount?_props htc).2.2.2.2.2 hr).1 (Nat.lt_irrefl 0)
  refine ⟨hrel.1, hexitSz, hrel.2.2.1, hrel.2.2.2.1, fun s hs hlv hok hsz => ?_⟩
  by_cases h1 : s = desc.sIdx; · subst h1; exact hrel.get hs hlIdx hok hsz
  by_cases h2 : desc.sDstIdx? = some s; · rw [h2] at hlDstI; exact hrel.get hs hlDstI hok hsz
  exact hrel.get hs (hprop s.toNat hs hlv (fun h => h1 (UInt16.toNat.inj h))
    (fun sO hO h => h2 (UInt16.toNat.inj h ▸ hO))
    (fun _ _ hF => by rw [hcfNone] at hF; cases hF)) hok hsz
private theorem refines_slotRel {ns : UInt16} {hdrRow exitRow : Array Bool} {desc : MemKernelDesc}
    {af : List UInt64} {hi hi' : ByteArray} {hhi : hi.size < USize.size}
    {nU64 iEnd dstIdx0 : UInt64}
    (hrel : FrameLiveRel ns hdrRow af hi) (hIdx : desc.sIdx.toNat < ns.toNat)
    (hDstI : ∀ sO, desc.sDstIdx? = some sO → sO.toNat < ns.toNat)
    (hFixB : ∀ sC cVal, desc.constFixup? = some (sC, cVal) → sC.toNat < ns.toNat)
    (hdisj1 : ∀ sO, desc.sDstIdx? = some sO → sO ≠ desc.sIdx)
    (hdisj2 : ∀ sC cVal, desc.constFixup? = some (sC, cVal) →
      sC ≠ desc.sIdx ∧ ∀ sO, desc.sDstIdx? = some sO → sC ≠ sO)
    (hexitSz : exitRow.size = ns.toNat)
    (hprop : ∀ u, u < ns.toNat → exitRow.getD u false = true →
      u ≠ desc.sIdx.toNat → (∀ sO, desc.sDstIdx? = some sO → u ≠ sO.toNat) →
      (∀ sC cVal, desc.constFixup? = some (sC, cVal) → u ≠ sC.toNat) →
      hdrRow.getD u false = true)
    (hhi'Sz : hi'.size = hi.size)
    (hhi'Slot : ∀ s : Slot, (∀ sO, desc.sDstIdx? = some sO → sO ≠ desc.sIdx) →
      (∀ sC cVal, desc.constFixup? = some (sC, cVal) → sC ≠ desc.sIdx ∧
        (∀ sO, desc.sDstIdx? = some sO → sC ≠ sO)) →
      getSlotD hi' s = applyKernelSlots desc iEnd dstIdx0 nU64 (getSlotD hi) s) :
    let f1 := AVM.frameSet af desc.sIdx iEnd
    let f2 := match desc.sDstIdx?.map fun sO => (sO, dstIdx0 + nU64) with
      | none => f1 | some (sO, oEnd) => AVM.frameSet f1 sO oEnd
    let f3 := match desc.constFixup? with
      | none => f2 | some (sC, cVal) => AVM.frameSet f2 sC cVal
    FrameLiveRel ns exitRow f3 hi' := by
  intro f1 f2 f3
  have hf2Eq : f2 = match desc.sDstIdx? with
      | none => f1 | some sO => AVM.frameSet f1 sO (dstIdx0 + nU64) := by
    dsimp only [f2]; cases desc.sDstIdx? <;> rfl
  have hlen1 : f1.length = ns.toNat := by simp [f1, AVM.frameSet, hrel.1]
  have hlen2 : f2.length = ns.toNat := by
    rw [hf2Eq]; cases hsd : desc.sDstIdx? <;> simp [AVM.frameSet, hlen1]
  have hlen3 : f3.length = ns.toNat := by
    cases hcf : desc.constFixup? <;> simp [f3, hcf, AVM.frameSet, hlen2]
  refine ⟨hlen3, hexitSz, hhi'Sz.symm ▸ hrel.2.2.1, hhi'Sz.symm ▸ hhi, fun s hs hlv hok hsz => ?_⟩
  rw [← getSlotD_eq hok hsz, hhi'Slot s hdisj1 hdisj2,
    applyKernelSlots_eq (desc := desc) (iEnd := iEnd) (dstIdx0 := dstIdx0) (nU64 := nU64)
      (g0 := AVM.frameGet af) (g1 := AVM.frameGet f1) (g2 := AVM.frameGet f2)
      (g3 := AVM.frameGet f3) (fun _ => frameGet_frameSet hrel.1 hIdx)
      (fun _ => by rw [hf2Eq]; cases hsd : desc.sDstIdx? with
        | none => rfl | some sO => exact frameGet_frameSet hlen1 (hDstI sO hsd))
      (fun _ => by cases hcf : desc.constFixup? with
        | none => simp [f3, hcf]
        | some p =>
          rcases p with ⟨sC, cVal⟩; simp [f3, hcf, frameGet_frameSet hlen2 (hFixB sC cVal hcf)])
      hdisj1 hdisj2 s]
  unfold applyKernelSlots
  by_cases h1 : s = desc.sIdx; simp [h1]
  by_cases h2 : desc.sDstIdx? = some s; simp [h1, h2]
  simp only [h1, h2, ↓reduceIte]
  cases hcf : desc.constFixup? with
  | none =>
    exact frameLiveRel_getSlotD_eq hrel hs (hprop s.toNat hs hlv (fun h => h1 (UInt16.toNat.inj h))
      (fun sO hO h => h2 (UInt16.toNat.inj h ▸ hO)) (fun _ _ h => by rw [hcf] at h; cases h))
  | some p =>
    rcases p with ⟨sC, cVal⟩; by_cases h3 : s = sC; simp [h3]
    simp only [h3, ↓reduceIte]
    exact frameLiveRel_getSlotD_eq hrel hs (hprop s.toNat hs hlv (fun h => h1 (UInt16.toNat.inj h))
      (fun sO hO h => h2 (UInt16.toNat.inj h ▸ hO))
      (fun _ _ hEq => by
        rw [hcf] at hEq; cases Option.some.inj hEq; exact fun h => h3 (UInt16.toNat.inj h)))
/-- Flat-`ByteArray` `execMemKernelHi` refines `execMemKernelFrame` under dirty `FrameLiveRel`
(matching `Pack64Lemmas.execLimbKernelHi_refines_frame`). -/
public theorem execMemKernelHi_refines_frame {ns : UInt16} {hdrRow exitRow : Array Bool}
    {desc : MemKernelDesc} {af : List UInt64} {hi mem hi' mem' : ByteArray}
    (hhi : hi.size < USize.size) (hrel : FrameLiveRel ns hdrRow af hi)
    (hbounds : MemDescSlotsInBounds ns.toNat desc) (hlive : memDescSlotsLive hdrRow desc = true)
    (hdisj : (∀ sO, desc.sDstIdx? = some sO → sO ≠ desc.sIdx) ∧
      (desc.isRotated = false → desc.constFixup? = none) ∧
      (∀ sC cVal, desc.constFixup? = some (sC, cVal) →
        sC ≠ desc.sIdx ∧ ∀ sO, desc.sDstIdx? = some sO → sC ≠ sO))
    (hexitSz : exitRow.size = ns.toNat)
    (hprop : ∀ u, u < ns.toNat → exitRow.getD u false = true →
      u ≠ desc.sIdx.toNat → (∀ sO, desc.sDstIdx? = some sO → u ≠ sO.toNat) →
      (∀ sC cVal, desc.constFixup? = some (sC, cVal) → u ≠ sC.toNat) →
      hdrRow.getD u false = true)
    (hrun : execMemKernelHi desc hi mem hhi = .ok () hi' mem') :
    ∃ f', execMemKernelFrame desc af mem = some (f', mem') ∧
      hi'.size = hi.size ∧ FrameLiveRel ns exitRow f' hi' := by
  rcases hbounds with ⟨hIdx, hDstI, hLimB, hDB, hDO, hValB, hSrcB, hFillB, hFixB⟩
  unfold memDescSlotsLive at hlive
  refine and5_elim hlive fun hlIdx hlDstI hlLim hlDst hlOp => ?_
  unfold memAddrSlotsLive at hlDst; refine and2_elim hlDst fun hlDB hlDO => ?_
  have hslotEq : ∀ (s : Slot), s.toNat < ns.toNat → hdrRow.getD s.toNat false = true →
      getSlotD hi s = AVM.frameGet af s := fun _ hs hlv => frameLiveRel_getSlotD_eq hrel hs hlv
  have hdbEq := (hslotEq desc.dst.sBase hDB hlDB).symm
  have hi0Eq := (hslotEq desc.sIdx hIdx hlIdx).symm
  have hDstIL : match desc.sDstIdx? with
      | none => true | some sO => hdrRow.getD sO.toNat false = true := by
    cases hsd : desc.sDstIdx? with | none => rfl | some sO => rw [hsd] at hlDstI; exact hlDstI
  have hEqOpt : ∀ {x : Option ByteArray} {fOut : List UInt64},
      x = some mem' →
      (match x with | none => none | some m => some (fOut, m)) = some (fOut, mem') := by
    rintro _ _ rfl; rfl
  have hLimEq : (match desc.lim with | .imm v => v | .slot s => AVM.frameGet af s) =
      evalLimSlotD desc.lim hi := by
    cases hl : desc.lim with
    | imm _ => rfl
    | slot sL => rw [hl] at hlLim; exact (hslotEq sL (hLimB sL hl) hlLim).symm
  have hTcEq : ∀ {r} (limV : UInt64), limV = evalLimSlotD desc.lim hi →
      computeTripCount? (getSlotD hi desc.sIdx) (evalLimSlotD desc.lim hi)
        desc.inclusive desc.idx32 desc.isRotated = r →
      computeTripCount? (AVM.frameGet af desc.sIdx) limV
        desc.inclusive desc.idx32 desc.isRotated = r :=
    fun _ hlv h => by rw [hi0Eq, hlv]; exact h
  have hZeroOk : ∀ {iEnd : UInt64} (hmem : mem.size < USize.size)
      (htc : computeTripCount? (getSlotD hi desc.sIdx) (evalLimSlotD desc.lim hi)
        desc.inclusive desc.idx32 desc.isRotated = some (0, iEnd)),
      ∃ f', execMemKernelFrame desc af mem = some (f', mem) ∧
        hi.size = hi.size ∧ FrameLiveRel ns exitRow f' hi := fun {iEnd} hmem htc => by
    refine ⟨af, ?_, rfl, refines_zero_trips hrel hexitSz hlIdx hDstIL hdisj.2.1 htc hprop⟩
    unfold execMemKernelFrame; rw [dite_eq_left hmem]; dsimp only
    rw [hTcEq _ (by exact hLimEq) htc]; rfl
  by_cases hsc : desc.isIndScatter4 = true
  · obtain ⟨hmem, nU64, iEnd, hhi'Sz, _, htc, hcases⟩ := execMemKernelHi_indScatter4_unpack hsc hrun
    rcases hcases with ⟨rfl, rfl, rfl⟩ |
      ⟨hnNe, src, dstIdx0, srcStart, hOp, hdi0, hwrap, ⟨hsrc, hck, hmR⟩, hhi'Slot⟩
    · exact hZeroOk hmem htc
    · refine ⟨_, ?_, hhi'Sz, refines_slotRel (hhi := hhi) hrel hIdx hDstI hFixB
        hdisj.1 hdisj.2.2 hexitSz hprop hhi'Sz hhi'Slot⟩
      rw [hOp] at hlOp; unfold memAddrSlotsLive at hlOp
      obtain ⟨hlSB, _⟩ := (Bool.and_eq_true _ _).mp hlOp
      have hsbEq := (hslotEq src.sBase (hSrcB src (by rw [hOp]; rfl)).1 hlSB).symm
      have hsrcF : checkAddrRangeU64 mem.size.toUInt64 .w4 (AVM.frameGet af desc.sIdx) nU64
          (AVM.frameGet af src.sBase) 0 0 false false = some srcStart := by
        rw [hi0Eq, hsbEq]; exact hsrc
      have hckF : checkMemIndScatter4U mem.size.toUInt64 (AVM.frameGet af desc.dst.sBase)
          srcStart nU64 mem hmem (checkAddrRangeU64_fit (w := .w4) hmem hsrcF) = true := by
        simpa only [hdbEq] using hck
      have hRunEq : ∀ {d1 d2 v1 v2 : UInt64}
          {hf1 hf2 : srcStart.toNat + nU64.toNat * 4 ≤ mem.size}, d1 = d2 → v1 = v2 →
          some (runMemIndScatter4U mem.size.toUInt64 d1 v1 srcStart nU64 mem hmem rfl hf1) =
          some (runMemIndScatter4U mem.size.toUInt64 d2 v2 srcStart nU64 mem hmem rfl hf2) := by
        rintro _ _ _ _ _ _ rfl rfl; rfl
      have hdoEq : (match desc.dst.sOff? with | none => 0 | some s => AVM.frameGet af s) =
          evalOptSlotD desc.dst.sOff? hi := by
        cases ho : desc.dst.sOff? with
        | none => rfl | some sO => rw [ho] at hlDO; exact (hslotEq sO (hDO sO ho) hlDO).symm
      unfold execMemKernelFrame; rw [dite_eq_left hmem]; dsimp only
      rw [hTcEq _ (by exact hLimEq) htc]; dsimp only
      simp only [beq_false_of_ne hnNe, hsc, hOp, Bool.false_eq_true, ↓reduceIte]
      cases hsd : desc.sDstIdx? <;> dsimp only
      all_goals
        try (rename_i sO; rw [hsd] at hlDstI; dsimp only at hlDstI
             have hoEq : AVM.frameGet af sO = dstIdx0 := by
               rw [hdi0, hsd]; exact (hslotEq sO (hDstI sO hsd) hlDstI).symm
             simp only [hoEq, hwrap sO hsd, ↓reduceIte])
        apply hEqOpt; split
        · rename_i hnone; rw [hsrcF] at hnone; cases hnone
        · rename_i ss hsome; cases Option.some.inj (hsome.symm.trans hsrcF)
          rw [ite_eq_left hckF, hmR]
          exact hRunEq hdbEq (congrArg (fun x => if desc.dst.sOff?.isSome then x else src.disp)
            hdoEq)
  have hnotSc : desc.isIndScatter4 = false := Bool.eq_false_iff.mpr hsc
  by_cases hcc : desc.isCondCopy1Stride2 = true
  · obtain ⟨hmem, nU64, iEnd, hhi'Sz, _, htc, hcases⟩ :=
      execMemKernelHi_condCopy1S2_unpack hnotSc hcc hrun
    rcases hcases with ⟨rfl, rfl, rfl⟩ |
      ⟨hnNe, src, dstIdx0, dstStart, srcStart, hOp, hdi0, hwrap, ⟨hnw, hdst, hsrc, hmR⟩, hhi'Slot⟩
    · exact hZeroOk hmem htc
    · refine ⟨_, ?_, hhi'Sz, refines_slotRel (hhi := hhi) hrel hIdx hDstI hFixB
        hdisj.1 hdisj.2.2 hexitSz hprop hhi'Sz hhi'Slot⟩
      rw [hOp] at hlOp; unfold memAddrSlotsLive at hlOp
      obtain ⟨hlSB, _⟩ := (Bool.and_eq_true _ _).mp hlOp
      have hsbEq := (hslotEq src.sBase (hSrcB src (by rw [hOp]; rfl)).1 hlSB).symm
      have hnwF : checkCondCopy1S2NoWrap (AVM.frameGet af desc.sIdx) nU64 = true := by
        rw [hi0Eq]; exact hnw
      have hdstF : checkAddrRangeU64 mem.size.toUInt64 .w1 (AVM.frameGet af desc.sIdx) nU64
          (AVM.frameGet af desc.dst.sBase) 0 0 false false = some dstStart := by
        rw [hi0Eq, hdbEq]; exact hdst
      have hsrcF : checkAddrRangeU64 mem.size.toUInt64 .w1 (AVM.frameGet af desc.sIdx <<< 1)
          (nU64 <<< 1) (AVM.frameGet af src.sBase) 0 0 false false = some srcStart := by
        rw [hi0Eq, hsbEq]; exact hsrc
      unfold execMemKernelFrame; rw [dite_eq_left hmem]; dsimp only
      rw [hTcEq _ (by exact hLimEq) htc]; dsimp only
      simp only [beq_false_of_ne hnNe, hnotSc, hcc, hOp, Bool.false_eq_true, ↓reduceIte]
      cases hsd : desc.sDstIdx? <;> dsimp only
      all_goals
        try (rename_i sO; rw [hsd] at hlDstI; dsimp only at hlDstI
             have hoEq : AVM.frameGet af sO = dstIdx0 := by
               rw [hdi0, hsd]; exact (hslotEq sO (hDstI sO hsd) hlDstI).symm
             simp only [hoEq, hwrap sO hsd, ↓reduceIte])
        apply hEqOpt; rw [dite_eq_left hnwF]; split
        · rename_i ds ss hD hS
          cases Option.some.inj (hD.symm.trans hdstF); cases Option.some.inj (hS.symm.trans hsrcF)
          rw [hmR]
        · rename_i hbad; exact False.elim (hbad dstStart srcStart hdstF hsrcF)
  have hnotCc : desc.isCondCopy1Stride2 = false := Bool.eq_false_iff.mpr hcc
  obtain ⟨hmem, nU64, iEnd, hhi'Sz, _, htc, hcases⟩ := execMemKernelHi_unpack hnotSc hnotCc hrun
  rcases hcases with
    ⟨rfl, rfl, rfl⟩ |
    ⟨hnNe, dstIdx0, dstStart, srcStart, hdi0, hdi0N, hwrap, hsubNz, hdar,
     hSetM, hCpyM, hCfM, hhi'Slot⟩
  · exact hZeroOk hmem htc
  · refine ⟨_, ?_, hhi'Sz, refines_slotRel (hhi := hhi) hrel hIdx hDstI hFixB
      hdisj.1 hdisj.2.2 hexitSz hprop hhi'Sz hhi'Slot⟩
    have hsubF : (desc.dstIdxSub1 && dstIdx0 == 0) = false := by
      cases h1 : desc.dstIdxSub1 with
      | false => rfl | true => rw [Bool.true_and, beq_false_of_ne (hsubNz h1)]
    have hdoEq : (match desc.dst.sOff? with | none => 0 | some s => AVM.frameGet af s) =
        evalOptSlotD desc.dst.sOff? hi := by
      cases ho : desc.dst.sOff? with
      | none => rfl | some sO => rw [ho] at hlDO; exact (hslotEq sO (hDO sO ho) hlDO).symm
    have hdstF : ∀ d0 dO, d0 = dstIdx0 → dO = evalOptSlotD desc.dst.sOff? hi →
        checkAddrRangeU64 mem.size.toUInt64 desc.width
          (if desc.dstIdxSub1 then d0 - 1 else d0) nU64 (AVM.frameGet af desc.dst.sBase)
          dO desc.dst.disp desc.dst.sOff?.isSome desc.dst.off32 = some dstStart :=
      fun _ _ h1 h2 => by rw [h1, hdbEq, h2]; exact hdar
    have hsrcOf : ∀ {src : MemAddrSpec} sOVal,
        (sOVal = match src.sOff? with | none => 0 | some s => AVM.frameGet af s) →
        memAddrSlotsLive hdrRow src = true →
        (src.sBase.toNat < ns.toNat ∧ ∀ sO, src.sOff? = some sO → sO.toNat < ns.toNat) →
        checkAddrRangeU64 mem.size.toUInt64 desc.width (getSlotD hi desc.sIdx) nU64
          (getSlotD hi src.sBase) (evalOptSlotD src.sOff? hi) src.disp
          src.sOff?.isSome src.off32 = some srcStart →
        checkAddrRangeU64 mem.size.toUInt64 desc.width (AVM.frameGet af desc.sIdx) nU64
          (AVM.frameGet af src.sBase) sOVal src.disp src.sOff?.isSome src.off32 =
          some srcStart := by
      intro src sOVal hsov hlS ⟨hSB, hSO⟩ hsar
      unfold memAddrSlotsLive at hlS; obtain ⟨hlS, hlSO⟩ := (Bool.and_eq_true _ _).mp hlS
      have hsoEq : sOVal = evalOptSlotD src.sOff? hi := by
        rw [hsov]; cases ho : src.sOff? with
        | none => rfl | some sO => rw [ho] at hlSO; exact (hslotEq sO (hSO sO ho) hlSO).symm
      rw [hi0Eq, (hslotEq src.sBase hSB hlS).symm, hsoEq]; exact hsar
    unfold execMemKernelFrame; rw [dite_eq_left hmem]; dsimp only
    simp only [hnotSc, hnotCc, Bool.false_eq_true, ↓reduceIte]
    rw [hTcEq _ (by exact hLimEq) htc]; dsimp only
    simp only [beq_false_of_ne hnNe, Bool.false_eq_true, ↓reduceIte]
    cases hsd : desc.sDstIdx? <;> dsimp only
    all_goals
      try (rename_i sO; rw [hsd] at hlDstI; dsimp only at hlDstI
           have hoEq : AVM.frameGet af sO = dstIdx0 := by
             rw [hdi0, hsd]; exact (hslotEq sO (hDstI sO hsd) hlDstI).symm
           simp only [hoEq, hwrap sO hsd, ↓reduceIte])
      first
      | (have hd0Eq : AVM.frameGet af desc.sIdx = dstIdx0 := hi0Eq.trans (hdi0N hsd).symm
         have hsubF' : (desc.dstIdxSub1 && AVM.frameGet af desc.sIdx == 0) = false := by
           rw [hd0Eq]; exact hsubF)
      | (have hd0Eq : dstIdx0 = dstIdx0 := rfl; have hsubF' := hsubF)
      simp only [hsubF', Bool.false_eq_true, ↓reduceIte]; apply hEqOpt; split
      · rename_i hnone; rw [hdstF _ _ hd0Eq (by exact hdoEq)] at hnone; cases hnone
      · rename_i ds hsome
        cases Option.some.inj (hsome.symm.trans (hdstF _ _ hd0Eq (by exact hdoEq)))
        cases hOp : desc.op with
        | memset valSrc =>
          obtain ⟨_, hmR⟩ := hSetM valSrc hOp
          cases valSrc with
          | const _ => dsimp only [evalValSrcD] at hmR ⊢; rw [hmR]
          | slot sV =>
            rw [hOp] at hlOp; dsimp only [evalValSrcD] at hlOp hmR ⊢
            rw [(hslotEq sV (hValB sV hOp) hlOp).symm, hmR]
        | memcpy src =>
          obtain ⟨hsar, hmR⟩ := hCpyM src hOp; rw [hOp] at hlOp; dsimp only
          rw [hsrcOf _ (by rfl) hlOp (hSrcB src (by rw [hOp]; rfl)) hsar, hmR]
        | copyFill src valSrc =>
          obtain ⟨hsar, hdisjCF, hmR⟩ := hCfM src valSrc hOp; rw [hOp] at hlOp; dsimp only at hlOp ⊢
          cases valSrc with
          | const _ =>
            rw [hsrcOf _ (by rfl) hlOp (hSrcB src (by rw [hOp]; rfl)) hsar]
            dsimp only [evalValSrcD] at hmR ⊢; rw [ite_eq_left hdisjCF, hmR]
          | slot sV =>
            dsimp only [evalValSrcD] at hlOp hmR ⊢
            obtain ⟨hlOp, hlVal⟩ := (Bool.and_eq_true _ _).mp hlOp
            rw [hsrcOf _ (by rfl) hlOp (hSrcB src (by rw [hOp]; rfl)) hsar]
            dsimp only; rw [ite_eq_left hdisjCF, (hslotEq sV (hFillB src sV hOp) hlVal).symm, hmR]
end LeanQbe.T.FastInterp
