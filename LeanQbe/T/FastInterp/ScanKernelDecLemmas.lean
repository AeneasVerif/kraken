/-
Copyright (c) 2026 LeanQbe contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import LeanQbe.T.FastInterp.ScanKernel
public import LeanQbe.T.FastInterp.ScanKernelRefLemmas
public import LeanQbe.T.FastInterp.MemLemmas
public import LeanQbe.T.FastInterp.AVMFrameLemmas
public import LeanQbe.T.FastInterp.KernelProofBase
import LeanQbe.T.FastInterp.FrameLemmas
import LeanQbe.T.FastInterp.FuseLiveLemmas
import LeanQbe.T.FastInterp.KernelMatchKit
/-!
# Bytecode Soundness for `scanU8ParseDec` (`LeanQbe.T.FastInterp.ScanKernelDecLemmas`)
Establishes `checkScanU8DecAt_sound` and `scanU8Dec_concrete_equiv` (`<= std3`, `0` sorry).
-/
namespace LeanQbe.T.FastInterp
open LeanQbe.T
set_option autoImplicit false
private theorem not_mp {b : Bool} (h : (!b) = true) : b = false := by cases b; rfl; cases h
private theorem ne_mp {a b : Slot} (h : (a != b) = true) : a ≠ b := bne_iff_ne.mp h
private theorem dec_mp {p : Prop} [Decidable p] (h : decide p = true) : p := of_decide_eq_true h
private theorem eq_mp {α : Type} [BEq α] [LawfulBEq α] {a b : α} (h : (a == b) = true) : a = b :=
  beq_iff_eq.mp h
private theorem dite_ndrec_cps {α β : Type} [DecidableEq α] {x c : α} {y : β}
    {t : Option β} {R : Prop}
    (h : dite (x = c) (Eq.ndrec_symm (motive := fun _ => Option β) t) (fun _ => none) = some y)
    (k : x = c → t = some y → R) : R := by
  by_cases hc : x = c; · subst hc; exact k rfl (by rwa [dite_eq_left rfl] at h)
  · rw [dite_eq_right hc] at h; exact km_none_elim h
private theorem and2_elim {a1 a2 : Bool} {R : Prop} (h : (a1 && a2) = true)
    (k : a1 = true → a2 = true → R) : R := by
  cases a1; cases h; cases a2; cases h; exact k rfl rfl
private theorem and3_elim {a1 a2 a3 : Bool} {R : Prop} (h : ((a1 && a2) && a3) = true)
    (k : a1 = true → a2 = true → a3 = true → R) : R := by
  cases a1; cases h; cases a2; cases h; cases a3; cases h; exact k rfl rfl rfl
private theorem and4_elim {a1 a2 a3 a4 : Bool} {R : Prop} (h : (((a1 && a2) && a3) && a4) = true)
    (k : a1 = true → a2 = true → a3 = true → a4 = true → R) : R := by
  cases a1; cases h; cases a2; cases h; cases a3; cases h; cases a4; cases h
  exact k rfl rfl rfl rfl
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
private theorem list_all4_elim {α : Type} {p : α → Bool} {a b c d : α} {R : Prop}
    (h : [a, b, c, d].all p = true)
    (k : p a = true → p b = true → p c = true → p d = true → R) : R := by
  dsimp only [List.all] at h; cases ha : p a <;> rw [ha] at h; cases h
  cases hb : p b <;> rw [hb] at h; cases h; cases hc : p c <;> rw [hc] at h; cases h
  cases hd : p d <;> rw [hd] at h; cases h; exact k ha hb hc hd
private theorem list_all5_elim {α : Type} {p : α → Bool} {a b c d e : α} {R : Prop}
    (h : [a, b, c, d, e].all p = true)
    (k : p a = true → p b = true → p c = true → p d = true → p e = true → R) : R := by
  dsimp only [List.all] at h; cases ha : p a <;> rw [ha] at h; cases h
  cases hb : p b <;> rw [hb] at h; cases h; cases hc : p c <;> rw [hc] at h; cases h
  cases hd : p d <;> rw [hd] at h; cases h; cases he : p e <;> rw [he] at h; cases h
  exact k ha hb hc hd he
private abbrev skO {α β : Type} (x : Option β) (f : β → Option α) : Option α :=
  skU64Ld8x0._sparseCasesOn_1 (motive := fun _ => Option α) x f (fun _ => none)
private abbrev OM (α : Type) : Instr → Type := fun _ => Option α
private theorem sp_some {α β : Type} {x : Option β} {y : α} {R : Prop} {f : β → Option α}
    (h : skO x f = some y) (k : ∀ v, x = some v → f v = some y → R) : R := by
  cases x with | none => exact km_none_elim h | some v => exact k v rfl h
private theorem sp_ld1 {α} {x : Option Instr} {y : α} {R : Prop}
    {f : Slot → Slot → UInt64 → Option α}
    (h : skO x (fun v => @checkScanU8WsFormAAt._sparseCasesOn_8 (OM α) v f fun _ => none) = some y)
    (k : ∀ d a m, x = some (.ld1 d a m) → f d a m = some y → R) : R :=
  sp_some h fun v hx h => by
    let e : (none : Option α) = some y → R := km_none_elim; revert h
    induction v <;> first | (intro h; exact k _ _ _ hx h) | exact e
private theorem sp_subI {α} {x : Option Instr} {y : α} {R : Prop}
    {f : Slot → Slot → UInt64 → UInt64 → Option α}
    (h : skO x (fun v => @checkScanU8WsFormAAt._sparseCasesOn_10 (OM α) v f fun _ => none) =
      some y) (k : ∀ d a imm m, x = some (.subI d a imm m) → f d a imm m = some y → R) : R :=
  sp_some h fun v hx h => by
    let e : (none : Option α) = some y → R := km_none_elim; revert h
    induction v <;> first | (intro h; exact k _ _ _ _ hx h) | exact e
private theorem sp_cmpI {α} {x : Option Instr} {y : α} {R : Prop}
    {f : CmpCode → Slot → Slot → UInt64 → UInt8 → Option α}
    (h : skO x (fun v => @checkScanU8WsFormAAt._sparseCasesOn_9 (OM α) v f fun _ => none) = some y)
    (k : ∀ o d a imm sh, x = some (.cmpI o d a imm sh) → f o d a imm sh = some y → R) : R :=
  sp_some h fun v hx h => by
    let e : (none : Option α) = some y → R := km_none_elim; revert h
    induction v <;> first | (intro h; exact k _ _ _ _ _ hx h) | exact e
private theorem sp_jnz {α} {x : Option Instr} {y : α} {R : Prop} {f : Slot → UInt32 → Option α}
    (h : skO x (fun v => @checkScanU8WsFormAAt._sparseCasesOn_12 (OM α) v f fun _ => none) =
      some y) (k : ∀ c tgt, x = some (.jnz c tgt) → f c tgt = some y → R) : R :=
  sp_some h fun v hx h => by
    let e : (none : Option α) = some y → R := km_none_elim; revert h
    induction v <;> first | (intro h; exact k _ _ hx h) | exact e
private theorem sp_mulI {α} {x : Option Instr} {y : α} {R : Prop}
    {f : Slot → Slot → UInt64 → UInt64 → Option α}
    (h : skO x (fun v => @checkScanU8DecBody._sparseCasesOn_12 (OM α) v f fun _ => none) = some y)
    (k : ∀ d a imm m, x = some (.mulI d a imm m) → f d a imm m = some y → R) : R :=
  sp_some h fun v hx h => by
    let e : (none : Option α) = some y → R := km_none_elim; revert h
    induction v <;> first | (intro h; exact k _ _ _ _ hx h) | exact e
private theorem sp_addM {α} {x : Option Instr} {y : α} {R : Prop}
    {f : Slot → Slot → Slot → UInt64 → Option α}
    (h : skO x (fun v => @skU64AddM64._sparseCasesOn_1 (OM α) v f fun _ => none) = some y)
    (k : ∀ d a b m, x = some (.addM d a b m) → f d a b m = some y → R) : R :=
  sp_some h fun v hx h => by
    let e : (none : Option α) = some y → R := km_none_elim; revert h
    induction v <;> first | (intro h; exact k _ _ _ _ hx h) | exact e
private theorem sp_jeqI {α} {x : Option Instr} {y : α} {R : Prop}
    {f : Slot → UInt64 → UInt32 → Option α}
    (h : skO x (fun v => @checkScanU8DecBody._sparseCasesOn_13 (OM α) v f fun _ => none) = some y)
    (k : ∀ a imm tgt, x = some (.jeqI a imm tgt) → f a imm tgt = some y → R) : R :=
  sp_some h fun v hx h => by
    let e : (none : Option α) = some y → R := km_none_elim; revert h
    induction v <;> first | (intro h; exact k _ _ _ hx h) | exact e
private theorem sp_addI {α} {x : Option Instr} {y : α} {R : Prop}
    {f : Slot → Slot → UInt64 → UInt64 → Option α}
    (h : skO x (fun v => @skU64AddI1._sparseCasesOn_1 (OM α) v f fun _ => none) = some y)
    (k : ∀ d a imm m, x = some (.addI d a imm m) → f d a imm m = some y → R) : R :=
  sp_some h fun v hx h => by
    let e : (none : Option α) = some y → R := km_none_elim; revert h
    induction v <;> first | (intro h; exact k _ _ _ _ hx h) | exact e
private theorem sp_jmp_ins {α} {v : Instr} {y : α} {R : Prop} {f : UInt32 → Option α}
    (h : @checkScanU8WsFormAAt._sparseCasesOn_2 (OM α) v f (fun _ => none) = some y)
    (k : ∀ tgt, v = .jmp tgt → f tgt = some y → R) : R := by
  let e : (none : Option α) = some y → R := km_none_elim; revert h
  induction v <;> first | (intro h; exact k _ rfl h) | exact e
private theorem sp_jne_jeq_ins {α} {v : Instr} {y : α} {R : Prop}
    {f1 f2 : Slot → Slot → UInt32 → Option α}
    (h : @checkScanU8DecBody._sparseCasesOn_5 (OM α) v f1 f2 (fun _ => none) = some y)
    (k1 : ∀ a b tgt, v = .jne a b tgt → f1 a b tgt = some y → R)
    (k2 : ∀ a b tgt, v = .jeq a b tgt → f2 a b tgt = some y → R) : R := by
  let e : (none : Option α) = some y → R := km_none_elim; revert h
  induction v <;>
    first | (intro h; exact k1 _ _ _ rfl h) | (intro h; exact k2 _ _ _ rfl h) | exact e
private theorem sp_and {α} {x : Option Instr} {y : α} {R : Prop}
    {f : Slot → Slot → Slot → Option α}
    (h : skO x (fun v => @skU64And._sparseCasesOn_1 (OM α) v f fun _ => none) = some y)
    (k : ∀ d a b, x = some (.and d a b) → f d a b = some y → R) : R :=
  sp_some h fun v hx h => by
    let e : (none : Option α) = some y → R := km_none_elim; revert h
    induction v <;> first | (intro h; exact k _ _ _ hx h) | exact e
private theorem sp_or {α} {x : Option Instr} {y : α} {R : Prop}
    {f : Slot → Slot → Slot → Option α}
    (h : skO x (fun v => @checkScanU8WsFormAAt._sparseCasesOn_11 (OM α) v f fun _ => none) =
      some y) (k : ∀ d a b, x = some (.or d a b) → f d a b = some y → R) : R :=
  sp_some h fun v hx h => by
    let e : (none : Option α) = some y → R := km_none_elim; revert h
    induction v <;> first | (intro h; exact k _ _ _ hx h) | exact e
private theorem sp_incjlt {α} {x : Option Instr} {y : α} {R : Prop}
    {f : Slot → Slot → UInt32 → Option α}
    (h : skO x (fun v => @skU64Incjlt._sparseCasesOn_1 (OM α) v f fun _ => none) = some y)
    (k : ∀ i lim tgt, x = some (.incjlt i lim tgt) → f i lim tgt = some y → R) : R :=
  sp_some h fun v hx h => by
    let e : (none : Option α) = some y → R := km_none_elim; revert h
    induction v <;> first | (intro h; exact k _ _ _ hx h) | exact e
private theorem sp_jeq {α} {x : Option Instr} {y : α} {R : Prop}
    {f : Slot → Slot → UInt32 → Option α}
    (h : skO x (fun v => @checkScanU8WsFormAAt._sparseCasesOn_7 (OM α) v f fun _ => none) = some y)
    (k : ∀ a b tgt, x = some (.jeq a b tgt) → f a b tgt = some y → R) : R :=
  sp_some h fun v hx h => by
    let e : (none : Option α) = some y → R := km_none_elim; revert h
    induction v <;> first | (intro h; exact k _ _ _ hx h) | exact e
private theorem sp_ld4x {α} {x : Option Instr} {y : α} {R : Prop}
    {f : Slot → Slot → Slot → UInt64 → UInt64 → Option α}
    (h : skO x (fun v => @checkScanU32OrEqAt._sparseCasesOn_3 (OM α) v f fun _ => none) = some y)
    (k : ∀ d b i disp m, x = some (.ld4x d b i disp m) → f d b i disp m = some y → R) : R :=
  sp_some h fun v hx h => by
    let e : (none : Option α) = some y → R := km_none_elim; revert h
    induction v <;> first | (intro h; exact k _ _ _ _ _ hx h) | exact e
private theorem sp_jneI {α} {x : Option Instr} {y : α} {R : Prop}
    {f : Slot → UInt64 → UInt32 → Option α}
    (h : skO x (fun v => @checkScanU32NeSentAt._sparseCasesOn_1 (OM α) v f fun _ => none) = some y)
    (k : ∀ a imm tgt, x = some (.jneI a imm tgt) → f a imm tgt = some y → R) : R :=
  sp_some h fun v hx h => by
    let e : (none : Option α) = some y → R := km_none_elim; revert h
    induction v <;> first | (intro h; exact k _ _ _ hx h) | exact e
private theorem sk_decBody_hdr_match {α : Type} {x0 x1 x2 x3 : Option Instr} {y : α} {R : Prop}
    {f : Slot → Slot → Slot → Slot → Slot → Slot → UInt8 → Slot → UInt32 → Option α}
    (h : checkScanU8DecBody.match_16 (fun _ _ _ _ => Option α) x0 x1 x2 x3 f
      (fun _ _ _ _ => none) = some y)
    (k : ∀ sC sP sD sC1 t1 sD2 sh1 t1' bodyPc,
      x0 = some (.ld1 sC sP 255) → x1 = some (.subI sD sC1 48 0xffffffffffffffff) →
      x2 = some (.cmpI 2 t1 sD2 10 sh1) → x3 = some (.jnz t1' bodyPc) →
      f sC sP sD sC1 t1 sD2 sh1 t1' bodyPc = some y → R) : R := by
  unfold checkScanU8DecBody.match_16 at h; dsimp only at h
  exact sp_ld1 h fun sC sP _ h0 h => dite_ndrec_cps h fun hm0 h =>
    sp_subI h fun sD sC1 _ _ h1 h => dite_ndrec_cps h fun hi1 h => dite_ndrec_cps h fun hm1 h =>
    sp_cmpI h fun _ t1 sD2 _ sh1 h2 h => dite_ndrec_cps h fun hk2 h => dite_ndrec_cps h fun hi2 h =>
    sp_jnz h fun t1' bodyPc h3 h =>
    k sC sP sD sC1 t1 sD2 sh1 t1' bodyPc (hm0 ▸ h0) (hi1 ▸ hm1 ▸ h1) (hk2 ▸ hi2 ▸ h2) h3 h
private theorem sk_decBody_bdy_match {α : Type} {x0 x1 x2 x3 x4 x5 : Option Instr} {y : α}
    {R : Prop}
    {f : Slot → Slot → Slot → Slot → Slot → Slot → Slot → UInt64 → UInt8 → Slot → UInt32 →
      Slot → Slot → Instr → Option α}
    (h : checkScanU8DecBody.match_12 (fun _ _ _ _ _ _ => Option α) x0 x1 x2 x3 x4 x5 f
      (fun _ _ _ _ _ _ => none) = some y)
    (k : ∀ sVal sVal0 sVal1 a1 b1 t2 sVal2 lim sh2 t2' ovfPc sP4d sP4s i5,
      x0 = some (.mulI sVal sVal0 10 0xffffffffffffffff) →
      x1 = some (.addM sVal1 a1 b1 0xffffffffffffffff) → x2 = some (.cmpI 2 t2 sVal2 lim sh2) →
      x3 = some (.jeqI t2' 0 ovfPc) → x4 = some (.addI sP4d sP4s 1 0xffffffffffffffff) →
      x5 = some i5 → f sVal sVal0 sVal1 a1 b1 t2 sVal2 lim sh2 t2' ovfPc sP4d sP4s i5 = some y →
      R) : R := by
  unfold checkScanU8DecBody.match_12 at h; dsimp only at h
  exact sp_mulI h fun sVal sVal0 _ _ hb0 h =>
    dite_ndrec_cps h fun hi0 h => dite_ndrec_cps h fun hm0 h =>
    sp_addM h fun sVal1 a1 b1 _ hb1 h => dite_ndrec_cps h fun hm1 h =>
    sp_cmpI h fun _ t2 sVal2 lim sh2 hb2 h => dite_ndrec_cps h fun hk2 h =>
    sp_jeqI h fun t2' _ ovfPc hb3 h => dite_ndrec_cps h fun hi3 h =>
    sp_addI h fun sP4d sP4s _ _ hb4 h => dite_ndrec_cps h fun hi4 h => dite_ndrec_cps h fun hm4 h =>
    sp_some h fun i5 hb5 h => k sVal sVal0 sVal1 a1 b1 t2 sVal2 lim sh2 t2' ovfPc sP4d sP4s i5
      (hi0 ▸ hm0 ▸ hb0) (hm1 ▸ hb1) (hk2 ▸ hb2) (hi3 ▸ hb3) (hi4 ▸ hm4 ▸ hb4) hb5 h
private theorem sk_dec2Cmp_hdr_match {α : Type} {x0 x1 x2 x3 x4 : Option Instr} {y : α} {R : Prop}
    {f : Slot → Slot → Slot → Slot → UInt8 → Slot → Slot → UInt8 → Slot → Slot → Slot → Slot →
      UInt32 → Option α}
    (h : checkScanU8Dec2CmpAt.match_3 (fun _ _ _ _ _ => Option α) x0 x1 x2 x3 x4 f
      (fun _ _ _ _ _ => none) = some y)
    (k : ∀ sC sP t1 sC1 sh1 t2 sC2 sh2 t3 a3 b3 t3' bodyPc,
      x0 = some (.ld1 sC sP 255) → x1 = some (.cmpI 2 t1 sC1 58 sh1) →
      x2 = some (.cmpI 5 t2 sC2 48 sh2) → x3 = some (.and t3 a3 b3) → x4 = some (.jnz t3' bodyPc) →
      f sC sP t1 sC1 sh1 t2 sC2 sh2 t3 a3 b3 t3' bodyPc = some y → R) : R := by
  unfold checkScanU8Dec2CmpAt.match_3 at h; dsimp only at h
  exact sp_ld1 h fun sC sP _ h0 h => dite_ndrec_cps h fun hm0 h =>
    sp_cmpI h fun _ t1 sC1 _ sh1 h1 h => dite_ndrec_cps h fun hk1 h => dite_ndrec_cps h fun hi1 h =>
    sp_cmpI h fun _ t2 sC2 _ sh2 h2 h => dite_ndrec_cps h fun hk2 h => dite_ndrec_cps h fun hi2 h =>
    sp_and h fun t3 a3 b3 h3 h => sp_jnz h fun t3' bodyPc h4 h =>
    k sC sP t1 sC1 sh1 t2 sC2 sh2 t3 a3 b3 t3' bodyPc
      (hm0 ▸ h0) (hk1 ▸ hi1 ▸ h1) (hk2 ▸ hi2 ▸ h2) h3 h4 h
private theorem sk_dec2Cmp_bdy_match {α : Type} {x0 x1 x2 x3 x4 x5 : Option Instr} {y : α}
    {R : Prop}
    {f : Slot → Slot → Slot → Slot → Slot → Slot → Slot → Slot → Slot → UInt64 → UInt8 → Slot →
      UInt32 → Slot → Slot → UInt32 → Option α}
    (h : checkScanU8Dec2CmpAt.match_1 (fun _ _ _ _ _ _ => Option α) x0 x1 x2 x3 x4 x5 f
      (fun _ _ _ _ _ _ => none) = some y)
    (k : ∀ sVal sVal0 tD sC3 sVal1 a1 b1 tOvf sVal2 lim shOvf tOvf' ovfPc sPc sEnd backPc,
      x0 = some (.mulI sVal sVal0 10 0xffffffffffffffff) →
      x1 = some (.subI tD sC3 48 0xffffffffffffffff) →
      x2 = some (.addM sVal1 a1 b1 0xffffffffffffffff) → x3 = some (.cmpI 5 tOvf sVal2 lim shOvf) →
      x4 = some (.jnz tOvf' ovfPc) → x5 = some (.incjlt sPc sEnd backPc) →
      f sVal sVal0 tD sC3 sVal1 a1 b1 tOvf sVal2 lim shOvf tOvf' ovfPc sPc sEnd backPc = some y →
      R) : R := by
  unfold checkScanU8Dec2CmpAt.match_1 at h; dsimp only at h
  exact sp_mulI h fun sVal sVal0 _ _ hb0 h =>
    dite_ndrec_cps h fun hi0 h => dite_ndrec_cps h fun hm0 h =>
    sp_subI h fun tD sC3 _ _ hb1 h => dite_ndrec_cps h fun hi1 h => dite_ndrec_cps h fun hm1 h =>
    sp_addM h fun sVal1 a1 b1 _ hb2 h => dite_ndrec_cps h fun hm2 h =>
    sp_cmpI h fun _ tOvf sVal2 lim shOvf hb3 h => dite_ndrec_cps h fun hk3 h =>
    sp_jnz h fun tOvf' ovfPc hb4 h => sp_incjlt h fun sPc sEnd backPc hb5 h =>
    k sVal sVal0 tD sC3 sVal1 a1 b1 tOvf sVal2 lim shOvf tOvf' ovfPc sPc sEnd backPc
      (hi0 ▸ hm0 ▸ hb0) (hi1 ▸ hm1 ▸ hb1) (hm2 ▸ hb2) (hk3 ▸ hb3) hb4 hb5 h
private theorem sk_wsRot_hdr_match {α : Type} {x0 x1 x2 x3 x4 x5 x6 : Option Instr} {y : α}
    {R : Prop}
    {f : Slot → Slot → Slot → Slot → UInt8 → Slot → Slot → UInt8 → Slot → Slot → Slot → Slot →
      Slot → UInt8 → Slot → Slot → Slot → Slot → UInt32 → Option α}
    (h : checkScanU8WsRotAt.match_1 (fun _ _ _ _ _ _ _ => Option α) x0 x1 x2 x3 x4 x5 x6 f
      (fun _ _ _ _ _ _ _ => none) = some y)
    (k : ∀ sC sP t1 sC1 sh1 t2 sC2 sh2 t3 a3 b3 t4 sC4 sh4 t5 a5 b5 t5' contPc,
      x0 = some (.ld1 sC sP 255) → x1 = some (.cmpI 2 t1 sC1 14 sh1) →
      x2 = some (.cmpI 5 t2 sC2 9 sh2) → x3 = some (.and t3 a3 b3) →
      x4 = some (.cmpI 0 t4 sC4 32 sh4) → x5 = some (.or t5 a5 b5) → x6 = some (.jnz t5' contPc) →
      f sC sP t1 sC1 sh1 t2 sC2 sh2 t3 a3 b3 t4 sC4 sh4 t5 a5 b5 t5' contPc = some y → R) : R := by
  unfold checkScanU8WsRotAt.match_1 at h; dsimp only at h
  exact sp_ld1 h fun sC sP _ hs0 h => dite_ndrec_cps h fun hm0 h =>
    sp_cmpI h fun _ t1 sC1 _ sh1 hs1 h =>
      dite_ndrec_cps h fun hk1 h => dite_ndrec_cps h fun hi1 h =>
    sp_cmpI h fun _ t2 sC2 _ sh2 hs2 h =>
      dite_ndrec_cps h fun hk2 h => dite_ndrec_cps h fun hi2 h =>
    sp_and h fun t3 a3 b3 hs3 h =>
    sp_cmpI h fun _ t4 sC4 _ sh4 hs4 h =>
      dite_ndrec_cps h fun hk4 h => dite_ndrec_cps h fun hi4 h =>
    sp_or h fun t5 a5 b5 hs5 h => sp_jnz h fun t5' contPc hs6 h =>
    k sC sP t1 sC1 sh1 t2 sC2 sh2 t3 a3 b3 t4 sC4 sh4 t5 a5 b5 t5' contPc
      (hm0 ▸ hs0) (hk1 ▸ hi1 ▸ hs1) (hk2 ▸ hi2 ▸ hs2) hs3 (hk4 ▸ hi4 ▸ hs4) hs5 hs6 h
private theorem sc_lt_add {a b c d : Nat} (h : a + b < c) (hd : Nat.ble d b = true := by rfl) :
    a + d < c := Nat.lt_of_le_of_lt (Nat.add_le_add_left (Nat.le_of_ble_eq_true hd) a) h
private theorem sc_lt_add1 {a b c d : Nat} (h : a + b < c)
    (hd : Nat.ble (d + 1) b = true := by rfl) : a + d + 1 < c :=
  Nat.lt_of_le_of_lt (Nat.add_assoc a d 1 ▸ Nat.add_le_add_left (Nat.le_of_ble_eq_true hd) a) h
private theorem sc_lt_base {a b c : Nat} (h : a + b < c) : a < c :=
  Nat.lt_of_le_of_lt (Nat.le_add_right a b) h
private theorem nat_lt_of_or_ge_false {b : Bool} {a c : Nat}
    (h : (b || decide (a ≥ c)) = false) : a < c :=
  Nat.lt_of_not_ge (of_decide_eq_false (Bool.or_eq_false_iff.mp h).2)
private theorem frameSet_len (f : List UInt64) (s : Slot) (v : UInt64) :
    (AVM.frameSet f s v).length = f.length := List.length_set
private theorem avm_run_add {P : Prog} {k1 k2 : Nat} {s0 s1 s2 : AVM.State}
    (h1 : ∀ r, AVM.run P (k1 + r) s0 = AVM.run P r s1)
    (h2 : ∀ r, AVM.run P (k2 + r) s1 = AVM.run P r s2) :
    ∀ r, AVM.run P (k1 + k2 + r) s0 = AVM.run P r s2 :=
  fun r => by rw [Nat.add_assoc, h1, h2]
private theorem avm_run_trap_add {P : Prog} {k1 k2 : Nat} {s0 s1 : AVM.State}
    (h1 : ∀ r, AVM.run P (k1 + r) s0 = AVM.run P r s1)
    (h2 : ∀ r, AVM.run P (k2 + 1 + r) s1 = .trap) :
    ∀ r, AVM.run P (k1 + k2 + 1 + r) s0 = .trap :=
  fun r => by rw [Nat.add_assoc k1 k2 1, Nat.add_assoc k1, h1]; exact h2 r
private theorem avm_run_prepend1 {P : Prog} {s0 s1 s2 : AVM.State} {k : Nat}
    (hs : AVM.step P s0 = .next s1) (hk : ∀ r, AVM.run P (k + r) s1 = AVM.run P r s2) :
    ∀ r, AVM.run P (1 + k + r) s0 = AVM.run P r s2 :=
  avm_run_add (avm_run_1 hs) hk
private theorem avm_run_trap_prepend1 {P : Prog} {s0 s1 : AVM.State} {k : Nat}
    (hs : AVM.step P s0 = .next s1) (hk : ∀ r, AVM.run P (k + 1 + r) s1 = .trap) :
    ∀ r, AVM.run P (1 + k + 1 + r) s0 = .trap :=
  avm_run_trap_add (avm_run_1 hs) hk
private theorem u64_inc_toNat {p pEnd : UInt64} (hlt : p < pEnd) :
    (p + 1).toNat = p.toNat + 1 := by
  have hno : p.toNat + 1 < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (Nat.succ_le_of_lt (UInt64.lt_iff_toNat_lt.mp hlt)) pEnd.toNat_lt
  rw [UInt64.toNat_add, UInt64.toNat_one]; exact Nat.mod_eq_of_lt hno
private theorem u64_eq_of_le_sub_zero {a b : UInt64} (hle : a ≤ b)
    (hdiff : b.toNat - a.toNat = 0) : a = b :=
  UInt64.toNat.inj (Nat.le_antisymm (UInt64.le_iff_toNat_le.mp hle) (Nat.le_of_sub_eq_zero hdiff))
private theorem u64_lt_of_le_sub_succ {a b : UInt64} {m : Nat} (hle : a ≤ b)
    (hdiff : b.toNat - a.toNat = m + 1) : a < b :=
  UInt64.lt_iff_toNat_lt.mpr (Nat.lt_of_le_of_ne (UInt64.le_iff_toNat_le.mp hle)
    (fun heq => by rw [heq, Nat.sub_self] at hdiff; cases hdiff))
private theorem u64_add1_eq_of_sub_one {a b : UInt64} (hlt : a < b)
    (hdiff : b.toNat - a.toNat = 1) : a + 1 = b := by
  apply UInt64.toNat.inj; rw [u64_inc_toNat hlt]
  have h := Nat.add_sub_of_le (Nat.le_of_lt (UInt64.lt_iff_toNat_lt.mp hlt))
  rw [hdiff] at h; exact h
private theorem u64_add1_lt_of_sub_succ {a b : UInt64} {m : Nat} (hlt : a < b)
    (hdiff : b.toNat - a.toNat = m + 1 + 1) : a + 1 < b := by
  rw [UInt64.lt_iff_toNat_lt, u64_inc_toNat hlt]
  have h := Nat.add_sub_of_le (Nat.le_of_lt (UInt64.lt_iff_toNat_lt.mp hlt))
  rw [hdiff, ← Nat.add_assoc] at h
  exact Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (Nat.succ_pos m))
    (Nat.le_of_eq (by rw [Nat.add_assoc, Nat.add_comm 1 (m + 1), ← Nat.add_assoc]; exact h))
private theorem u64_sub_lt_iff_range {c lo w : UInt64} (hlo : lo.toNat + w.toNat < 2 ^ 64) :
    (c.toNat < lo.toNat + w.toNat ∧ lo.toNat ≤ c.toNat) ↔ c - lo < w := by
  rw [UInt64.lt_iff_toNat_lt]
  by_cases hge : lo.toNat ≤ c.toNat
  · rw [UInt64.toNat_sub_of_le c lo (UInt64.le_iff_toNat_le.mpr hge)]
    refine ⟨fun ⟨hlt, _⟩ => Nat.sub_lt_left_of_lt_add hge (Nat.add_comm lo.toNat w.toNat ▸ hlt),
      fun hlt => ⟨?_, hge⟩⟩
    have := Nat.add_lt_add_left hlt lo.toNat; rwa [Nat.add_sub_of_le hge] at this
  · have hltC : c.toNat < lo.toNat := Nat.lt_of_not_ge hge
    have hltMod : 2 ^ 64 - lo.toNat + c.toNat < 2 ^ 64 := by
      have h1 := Nat.add_lt_add_left hltC (2 ^ 64 - lo.toNat)
      rwa [Nat.sub_add_cancel (Nat.le_of_lt lo.toNat_lt)] at h1
    rw [UInt64.toNat_sub, Nat.mod_eq_of_lt hltMod]
    refine ⟨fun ⟨_, h⟩ => absurd h hge, fun hlt => False.elim ?_⟩
    have h1 : w.toNat ≤ 2 ^ 64 - lo.toNat :=
      Nat.le_sub_of_add_le (Nat.le_of_lt (Nat.add_comm w.toNat lo.toNat ▸ hlo))
    exact Nat.not_lt_of_ge (Nat.le_trans h1 (Nat.le_add_right _ c.toNat)) hlt
private theorem u64_lt_add1_iff_ne {p pEnd : UInt64} (hlt : p < pEnd) :
    (p + 1 < pEnd) ↔ ((p + 1 == pEnd) = false) := by
  have hle : (p + 1).toNat ≤ pEnd.toNat := by
    rw [u64_inc_toNat hlt]; exact Nat.succ_le_of_lt (UInt64.lt_iff_toNat_lt.mp hlt)
  rw [UInt64.lt_iff_toNat_lt, beq_eq_false_iff_ne, ne_eq]
  exact ⟨fun h heq => Nat.ne_of_lt h (congrArg UInt64.toNat heq),
    fun hne => Nat.lt_of_le_of_ne hle (fun h => hne (UInt64.toNat.inj h))⟩
private theorem u64_lt_nat_sub1_le {i lim : UInt64} {m : Nat} (hlt : i < lim)
    (hle : lim.toNat - i.toNat ≤ m + 1) : lim.toNat - (i + 1).toNat ≤ m := by
  rw [u64_inc_toNat hlt, ← Nat.sub_sub]; exact Nat.sub_le_of_le_add hle
private theorem u64_add1_not_lt_of_sub_one {p pEnd : UInt64} (hlt : p < pEnd)
    (hdiff : pEnd.toNat - p.toNat = 1) : ¬ (p + 1 < pEnd) := by
  rw [u64_add1_eq_of_sub_one hlt hdiff]; exact UInt64.lt_irrefl pEnd
private theorem u64_sub_add1_eq {p pEnd : UInt64} {m : Nat} (hlt : p < pEnd)
    (hdiff : pEnd.toNat - p.toNat = m + 1) : pEnd.toNat - (p + 1).toNat = m := by
  rw [u64_inc_toNat hlt, ← Nat.sub_sub, hdiff]; rfl
private theorem evalCmp0_eq (sh : UInt8) (a b : UInt64) :
    evalCmp 0 sh a b = if a == b then 1 else 0 := rfl
private theorem evalCmp2_eq (sh : UInt8) (a b : UInt64) :
    evalCmp 2 sh a b = if a < b then 1 else 0 := by
  unfold evalCmp evalCmpBool; by_cases h : a < b <;> simp [h]
private theorem evalCmp5_eq (sh : UInt8) (a b : UInt64) :
    evalCmp 5 sh a b = if b ≤ a then 1 else 0 := by
  unfold evalCmp evalCmpBool; by_cases h : b ≤ a <;> simp [h]
private theorem opt_none_some_bind {α β : Type} {o : Option α} {f : α → Option β} {d : β}
    (h : (match o with | none => none | some v => f v) = some d) :
    ∃ v, o = some v ∧ f v = some d := by
  cases o with | none => cases h | some v => exact ⟨v, rfl, h⟩
/-! ## 5. Bytecode Soundness for `scanU8ParseDec` (`checkScanU8DecAt_sound`) -/
private abbrev ScanU8DecStep (P : Prog) (fn : FnInfo) (liveIn : Array (Array Bool))
    (sP sEnd sVal sC sD : Slot) (lim : UInt64) (isRotated : Bool)
    (loopOff nonDigOff ovfOff eofOff : Nat) (s : AVM.State) : Prop :=
  match AVM.memLoad s.mem 1 false (AVM.frameGet s.frame sP) 0xff with
  | none => ∃ k, ∀ r, AVM.run P (k + 1 + r) s = .trap
  | some c =>
    let d := c - 48; if d < 10 then
      let val' := AVM.frameGet s.frame sVal * 10 + d; if val' < lim then
        let p' := AVM.frameGet s.frame sP + 1
        let isEofNext := isRotated && (p' == AVM.frameGet s.frame sEnd)
        ∃ k s1, 0 < k ∧ (∀ r, AVM.run P (k + r) s = AVM.run P r s1) ∧
          s1.pc = fn.entry.toNat + (if isEofNext then eofOff else loopOff) ∧
          s1.mem = s.mem ∧ s1.stk = s.stk ∧ s1.retCount = s.retCount ∧
          s1.frame.length = fn.numSlots.toNat ∧ AVM.frameGet s1.frame sP = p' ∧
          AVM.frameGet s1.frame sEnd = AVM.frameGet s.frame sEnd ∧
          AVM.frameGet s1.frame sVal = val' ∧
          ((liveIn.getD eofOff #[]).getD sC.toNat false = true → AVM.frameGet s1.frame sC = c) ∧
          ((liveIn.getD eofOff #[]).getD sD.toNat false = true → AVM.frameGet s1.frame sD = d) ∧
          (∀ u, u < fn.numSlots.toNat → u ≠ sP.toNat → u ≠ sVal.toNat →
            u ≠ sC.toNat → u ≠ sD.toNat →
            ((liveIn.getD nonDigOff #[]).getD u false = true ∨
             (liveIn.getD ovfOff #[]).getD u false = true ∨
             (liveIn.getD eofOff #[]).getD u false = true) →
            s1.frame.getD u 0 = s.frame.getD u 0)
      else
        ∃ k s1, 0 < k ∧ (∀ r, AVM.run P (k + r) s = AVM.run P r s1) ∧
          s1.pc = fn.entry.toNat + ovfOff ∧ s1.mem = s.mem ∧ s1.stk = s.stk ∧
          s1.retCount = s.retCount ∧ s1.frame.length = fn.numSlots.toNat ∧
          AVM.frameGet s1.frame sP = AVM.frameGet s.frame sP ∧ AVM.frameGet s1.frame sVal = val' ∧
          ((liveIn.getD ovfOff #[]).getD sC.toNat false = true → AVM.frameGet s1.frame sC = c) ∧
          ((liveIn.getD ovfOff #[]).getD sD.toNat false = true → AVM.frameGet s1.frame sD = d) ∧
          (∀ u, u < fn.numSlots.toNat → u ≠ sP.toNat → u ≠ sVal.toNat →
            u ≠ sC.toNat → u ≠ sD.toNat → (liveIn.getD ovfOff #[]).getD u false = true →
            s1.frame.getD u 0 = s.frame.getD u 0)
    else
      ∃ k s1, 0 < k ∧ (∀ r, AVM.run P (k + r) s = AVM.run P r s1) ∧
        s1.pc = fn.entry.toNat + nonDigOff ∧ s1.mem = s.mem ∧ s1.stk = s.stk ∧
        s1.retCount = s.retCount ∧ s1.frame.length = fn.numSlots.toNat ∧
        AVM.frameGet s1.frame sP = AVM.frameGet s.frame sP ∧
        AVM.frameGet s1.frame sVal = AVM.frameGet s.frame sVal ∧ AVM.frameGet s1.frame sC = c ∧
        ((liveIn.getD nonDigOff #[]).getD sD.toNat false = true → AVM.frameGet s1.frame sD = d) ∧
        (∀ u, u < fn.numSlots.toNat → u ≠ sP.toNat → u ≠ sVal.toNat →
          u ≠ sC.toNat → u ≠ sD.toNat → (liveIn.getD nonDigOff #[]).getD u false = true →
          s1.frame.getD u 0 = s.frame.getD u 0)
private def ScanU8DecIterContract (P : Prog) (fn : FnInfo) (liveIn : Array (Array Bool))
    (desc : ScanU8DecDesc) : Prop :=
  desc.sP.toNat < fn.numSlots.toNat ∧ desc.sVal.toNat < fn.numSlots.toNat ∧
  desc.sC.toNat < fn.numSlots.toNat ∧ desc.sD.toNat < fn.numSlots.toNat ∧
  desc.sP ≠ desc.sVal ∧ desc.sP ≠ desc.sC ∧ desc.sP ≠ desc.sD ∧
  desc.sVal ≠ desc.sC ∧ desc.sVal ≠ desc.sD ∧ desc.sC ≠ desc.sD ∧
  (liveIn.getD desc.nonDigOff #[]).size = fn.numSlots.toNat ∧
  (liveIn.getD desc.ovfOff #[]).size = fn.numSlots.toNat ∧
  (liveIn.getD desc.eofOff #[]).size = fn.numSlots.toNat ∧
  (desc.isRotated = false → ∀ s : AVM.State, s.pc = fn.entry.toNat + desc.headerOff →
    s.frame.length = fn.numSlots.toNat →
    AVM.frameGet s.frame desc.sP = AVM.frameGet s.frame desc.sEnd →
    ∃ k s1, 0 < k ∧ (∀ r, AVM.run P (k + r) s = AVM.run P r s1) ∧
      s1.pc = fn.entry.toNat + desc.eofOff ∧ s1.mem = s.mem ∧
      s1.stk = s.stk ∧ s1.retCount = s.retCount ∧ s1.frame = s.frame) ∧
  (∀ s : AVM.State, s.pc = fn.entry.toNat + desc.headerOff →
    s.frame.length = fn.numSlots.toNat →
    AVM.frameGet s.frame desc.sP < AVM.frameGet s.frame desc.sEnd →
    ScanU8DecStep P fn liveIn desc.sP desc.sEnd desc.sVal desc.sC desc.sD desc.lim desc.isRotated
      desc.headerOff desc.nonDigOff desc.ovfOff desc.eofOff s)
private theorem step_dec_hdr3 {P : Prog} {fn : FnInfo} {slice : Array Instr}
    {hdrOff : Nat} {sC sP sD t1 : Slot} {sh1 : UInt8} {s : AVM.State} {c : UInt64}
    (hcode : ∀ k, k < slice.size → P.code[fn.entry.toNat + k]? = slice[k]?)
    (hbd : hdrOff + 3 < slice.size) (h0 : slice[hdrOff]? = some (.ld1 sC sP 255))
    (h1 : slice[hdrOff + 1]? = some (.subI sD sC 48 0xffffffffffffffff))
    (h2 : slice[hdrOff + 2]? = some (.cmpI 2 t1 sD 10 sh1))
    (hpc : s.pc = fn.entry.toNat + hdrOff) (hlen : s.frame.length = fn.numSlots.toNat)
    (hCLt : sC.toNat < fn.numSlots.toNat) (hDLt : sD.toNat < fn.numSlots.toNat)
    (ht1Lt : t1.toNat < fn.numSlots.toNat) (hCD : sC ≠ sD) (ht1C : sC ≠ t1) (ht1D : sD ≠ t1)
    (hld : AVM.memLoad s.mem 1 false (AVM.frameGet s.frame sP) 0xff = some c) :
    let d := c - 48; let v1 := evalCmp 2 sh1 d 10
    let f3 := AVM.frameSet (AVM.frameSet (AVM.frameSet s.frame sC c) sD d) t1 v1
    (∀ r, AVM.run P (3 + r) s =
      AVM.run P r { s with pc := fn.entry.toNat + (hdrOff + 3), frame := f3 }) ∧
    f3.length = fn.numSlots.toNat ∧
    AVM.frameGet f3 t1 = v1 ∧ AVM.frameGet f3 sC = c ∧ AVM.frameGet f3 sD = d ∧
    (∀ u, u ≠ sC.toNat → u ≠ sD.toNat → u ≠ t1.toNat → f3.getD u 0 = s.frame.getD u 0) := by
  let f1 := AVM.frameSet s.frame sC c; let e0 := fn.entry.toNat; let d := c - 48
  let f2 := AVM.frameSet f1 sD d; let v1 := evalCmp 2 sh1 d 10; let f3 := AVM.frameSet f2 t1 v1
  let s1 : AVM.State := { s with pc := e0 + (hdrOff + 1), frame := f1 }
  let s2 : AVM.State := { s with pc := e0 + (hdrOff + 2), frame := f2 }
  let s3 : AVM.State := { s with pc := e0 + (hdrOff + 3), frame := f3 }
  have hlen1 : f1.length = fn.numSlots.toNat := (frameSet_len ..).trans hlen
  have hlen2 : f2.length = fn.numSlots.toNat := (frameSet_len ..).trans hlen1
  have hs0 : AVM.step P s = .next s1 := avm_step_ld hcode (sc_lt_base hbd) h0 rfl hpc rfl hld
  have hs1 : AVM.step P s1 = .next s2 := avm_step_binI hcode (sc_lt_add hbd) h1 rfl rfl
    (by dsimp only [s1]; rw [frameGet_frameSet_self _ (hlen ▸ hCLt), u64_and_allOnes_eq])
  have hs2 : AVM.step P s2 = .next s3 := avm_step_binI hcode (sc_lt_add hbd) h2 rfl rfl
    (by dsimp only [s2]; rw [frameGet_frameSet_self _ (hlen1 ▸ hDLt)])
  exact ⟨avm_run_3 hs0 hs1 hs2, (frameSet_len ..).trans hlen2,
    frameGet_frameSet_self _ (hlen2 ▸ ht1Lt),
    by rw [frameGet_set_ne _ ht1C, frameGet_set_ne _ hCD, frameGet_frameSet_self _ (hlen ▸ hCLt)],
    by rw [frameGet_set_ne _ ht1D, frameGet_frameSet_self _ (hlen1 ▸ hDLt)],
    fun u huC huD hu1 => by
      rw [frameSet_getD_ne _ _ _ hu1, frameSet_getD_ne _ _ _ huD, frameSet_getD_ne _ _ _ huC]⟩
private theorem step_dec_body4 {P : Prog} {fn : FnInfo} {slice : Array Instr}
    {hdrOff : Nat} {t1 sVal a1 b1 sD t2 : Slot} {bodyPc : UInt32} {lim : UInt64} {sh2 : UInt8}
    {s : AVM.State} {f3 : List UInt64} {v1 val0 d : UInt64}
    (hcode : ∀ k, k < slice.size → P.code[fn.entry.toNat + k]? = slice[k]?)
    (hhdr4 : hdrOff + 4 < slice.size) (hBodyLe : fn.entry.toNat ≤ bodyPc.toNat)
    (hBt5 : bodyPc.toNat - fn.entry.toNat + 5 < slice.size)
    (h3 : slice[hdrOff + 3]? = some (.jnz t1 bodyPc))
    (hb0 : slice[bodyPc.toNat - fn.entry.toNat]? = some (.mulI sVal sVal 10 0xffffffffffffffff))
    (hb1 : slice[bodyPc.toNat - fn.entry.toNat + 1]? = some (.addM sVal a1 b1 0xffffffffffffffff))
    (hb2 : slice[bodyPc.toNat - fn.entry.toNat + 2]? = some (.cmpI 2 t2 sVal lim sh2))
    (hAddArgs : (a1 = sVal ∧ b1 = sD) ∨ (a1 = sD ∧ b1 = sVal))
    (hlen3 : f3.length = fn.numSlots.toNat)
    (hValLt : sVal.toNat < fn.numSlots.toNat) (ht2Lt : t2.toNat < fn.numSlots.toNat)
    (hValD : sVal ≠ sD) (ht2Val : t2 ≠ sVal)
    (hf3t1 : AVM.frameGet f3 t1 = v1) (hv1nz : (v1 != 0) = true)
    (hf3Val : AVM.frameGet f3 sVal = val0) (hf3D : AVM.frameGet f3 sD = d) :
    let bt := bodyPc.toNat - fn.entry.toNat; let val' := val0 * 10 + d
    let v2 := evalCmp 2 sh2 val' lim
    let fB3 := AVM.frameSet (AVM.frameSet (AVM.frameSet f3 sVal (val0 * 10)) sVal val') t2 v2
    (∀ r, AVM.run P (4 + r) { s with pc := fn.entry.toNat + (hdrOff + 3), frame := f3 } =
      AVM.run P r { s with pc := fn.entry.toNat + (bt + 3), frame := fB3 }) ∧
    fB3.length = fn.numSlots.toNat ∧ AVM.frameGet fB3 t2 = v2 ∧ AVM.frameGet fB3 sVal = val' ∧
    (∀ u, u ≠ sVal.toNat → u ≠ t2.toNat → fB3.getD u 0 = f3.getD u 0) := by
  let e0 := fn.entry.toNat; let bt := bodyPc.toNat - e0; let val' := val0 * 10 + d
  let fB1 := AVM.frameSet f3 sVal (val0 * 10); let fB2 := AVM.frameSet fB1 sVal val'
  let v2 := evalCmp 2 sh2 val' lim; let fB3 := AVM.frameSet fB2 t2 v2
  let s3 : AVM.State := { s with pc := e0 + (hdrOff + 3), frame := f3 }
  let sB0 : AVM.State := { s with pc := e0 + bt, frame := f3 }
  let sB1 : AVM.State := { s with pc := e0 + (bt + 1), frame := fB1 }
  let sB2 : AVM.State := { s with pc := e0 + (bt + 2), frame := fB2 }
  let sB3 : AVM.State := { s with pc := e0 + (bt + 3), frame := fB3 }
  have hlenB1 : fB1.length = fn.numSlots.toNat := (frameSet_len ..).trans hlen3
  have hlenB2 : fB2.length = fn.numSlots.toNat := (frameSet_len ..).trans hlenB1
  have hs3 : AVM.step P s3 = .next sB0 := avm_step_jnz hcode (sc_lt_add hhdr4) h3 rfl
    (by dsimp only [s3]; rw [hf3t1, hv1nz]; exact (Nat.add_sub_of_le hBodyLe).symm)
  have hsb0 : AVM.step P sB0 = .next sB1 := avm_step_binI hcode (sc_lt_base hBt5) hb0 rfl rfl
    (by dsimp only [sB0]; rw [hf3Val, u64_and_allOnes_eq])
  have haddVal : (AVM.frameGet fB1 a1 + AVM.frameGet fB1 b1) &&& 0xffffffffffffffff = val' := by
    have hVal1 : AVM.frameGet fB1 sVal = val0 * 10 := frameGet_frameSet_self _ (hlen3 ▸ hValLt)
    have hD1 : AVM.frameGet fB1 sD = d := by rw [frameGet_set_ne _ hValD.symm, hf3D]
    rcases hAddArgs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [hVal1, hD1, u64_and_allOnes_eq]
    · rw [hVal1, hD1, UInt64.add_comm, u64_and_allOnes_eq]
  have hsb1 : AVM.step P sB1 = .next sB2 := avm_step_bin hcode (sc_lt_add hBt5) hb1 rfl rfl haddVal
  have hfB2Val : AVM.frameGet fB2 sVal = val' := frameGet_frameSet_self _ (hlenB1 ▸ hValLt)
  have hsb2 : AVM.step P sB2 = .next sB3 :=
    avm_step_binI hcode (sc_lt_add hBt5) hb2 rfl rfl (by dsimp only [sB2]; rw [hfB2Val])
  exact ⟨avm_run_4 hs3 hsb0 hsb1 hsb2, (frameSet_len ..).trans hlenB2,
    frameGet_frameSet_self _ (hlenB2 ▸ ht2Lt), by rw [frameGet_set_ne _ ht2Val.symm, hfB2Val],
    fun u huV hu2 => by
      rw [frameSet_getD_ne _ _ _ hu2, frameSet_getD_ne _ _ _ huV, frameSet_getD_ne _ _ _ huV]⟩
private def DecLatchSpec (fnEntry st bt : Nat) (slice : Array Instr)
    (topEof? : Option (Slot × Nat)) (sP : Slot) (i5 : Instr)
    (sEnd : Slot) (eofOff : Nat) (isRotated : Bool) : Prop :=
  (∃ backPc, topEof? = some (sEnd, eofOff) ∧ i5 = .jmp backPc ∧
    backPc.toNat = fnEntry + st ∧ isRotated = false) ∨
  (∃ a5 b5 backPc, topEof? = none ∧ i5 = .jne a5 b5 backPc ∧
    backPc.toNat = fnEntry + st ∧ bt + 6 < slice.size ∧
    matchCommArg? a5 b5 sP = some sEnd ∧ eofOff = bt + 6 ∧ isRotated = true) ∨
  (∃ a5 b5 eofPc backPc, topEof? = none ∧ i5 = .jeq a5 b5 eofPc ∧
    fnEntry ≤ eofPc.toNat ∧ bt + 6 < slice.size ∧
    matchCommArg? a5 b5 sP = some sEnd ∧ slice[bt + 6]? = some (.jmp backPc) ∧
    backPc.toNat = fnEntry + st ∧ eofOff = eofPc.toNat - fnEntry ∧ isRotated = true)
private theorem decLatchSpec_rot {fnEntry st bt : Nat} {slice : Array Instr}
    {topEof? : Option (Slot × Nat)} {sP sEnd : Slot} {i5 : Instr} {eofOff : Nat} {isRotated : Bool}
    (h : DecLatchSpec fnEntry st bt slice topEof? sP i5 sEnd eofOff isRotated) :
    (isRotated = false → ∃ eofOffTop, topEof? = some (sEnd, eofOffTop) ∧ eofOff = eofOffTop) ∧
    (∀ p, topEof? = some p → isRotated = false) := by
  refine ⟨fun hRotF => ?_, fun p hp => ?_⟩
  · rcases h with ⟨_, htop, _, _, _⟩ | ⟨_, _, _, _, _, _, _, _, _, hr⟩ |
      ⟨_, _, _, _, _, _, _, _, _, _, _, _, hr⟩
    · exact ⟨eofOff, htop, rfl⟩
    all_goals rw [hr] at hRotF; cases hRotF
  · rcases h with ⟨_, _, _, _, hr⟩ | ⟨_, _, _, htop, _⟩ | ⟨_, _, _, _, htop, _⟩
    · exact hr
    all_goals rw [htop] at hp; cases hp
private theorem step_dec_latch {P : Prog} {fn : FnInfo} {slice : Array Instr}
    {st bt eofOff : Nat} {sP sEnd : Slot} {isRotated : Bool} {topEof? : Option (Slot × Nat)}
    {i5 : Instr} {s : AVM.State} {fB5 : List UInt64} {p' : UInt64}
    (hcode : ∀ k, k < slice.size → P.code[fn.entry.toNat + k]? = slice[k]?)
    (hbt5 : bt + 5 < slice.size) (hb5 : slice[bt + 5]? = some i5)
    (hLatch : DecLatchSpec fn.entry.toNat st bt slice topEof? sP i5 sEnd eofOff isRotated)
    (hfB5P : AVM.frameGet fB5 sP = p')
    (hfB5End : AVM.frameGet fB5 sEnd = AVM.frameGet s.frame sEnd) :
    ∃ k, 0 < k ∧ ∀ r, AVM.run P (k + r) { s with pc := fn.entry.toNat + (bt + 5), frame := fB5 } =
      AVM.run P r { s with
        pc := fn.entry.toNat +
          (if isRotated && (p' == AVM.frameGet s.frame sEnd) then eofOff else st)
        frame := fB5 } := by
  let sB5 : AVM.State := { s with pc := fn.entry.toNat + (bt + 5), frame := fB5 }
  rcases hLatch with ⟨backPc, _, rfl, hBackEq, rfl⟩ |
    ⟨a5, b5, backPc, _, rfl, hBackEq, _, hmEnd5, rfl, rfl⟩ |
    ⟨a5, b5, eofPc, backPc, _, rfl, hEofLe, hBt6Lt, hmEnd5, hbt6, hBackEq, rfl, rfl⟩
  · exact ⟨1, Nat.zero_lt_succ 0, avm_run_1 (avm_step_jmp (s := sB5) hcode hbt5 hb5 rfl hBackEq)⟩
  · have hjne5 : (AVM.frameGet fB5 a5 != AVM.frameGet fB5 b5) =
        !(p' == AVM.frameGet s.frame sEnd) := by
      rcases matchCommArg?_spec hmEnd5 with ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩
      · rw [hfB5P, hfB5End]; rfl
      · rw [hfB5P, hfB5End, u64_bne_comm]; rfl
    have hsb5 := avm_step_brc (s := sB5) hcode hbt5 hb5 rfl rfl (pc' := fn.entry.toNat +
      (if true && (p' == AVM.frameGet s.frame sEnd) then bt + 6 else st)) (by
      dsimp only [sB5]; rw [hjne5]
      cases (p' == AVM.frameGet s.frame sEnd)
      · exact hBackEq
      · rfl)
    exact ⟨1, Nat.zero_lt_succ 0, avm_run_1 hsb5⟩
  · have hjeq5 : (AVM.frameGet fB5 a5 == AVM.frameGet fB5 b5) =
        (p' == AVM.frameGet s.frame sEnd) := by
      rcases matchCommArg?_spec hmEnd5 with ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩
      · rw [hfB5P, hfB5End]
      · rw [hfB5P, hfB5End, u64_beq_comm]
    by_cases heof : (p' == AVM.frameGet s.frame sEnd) = true
    · have hsb5 := avm_step_brc (s := sB5) hcode hbt5 hb5 rfl rfl
        (pc' := fn.entry.toNat + (if true && (p' == AVM.frameGet s.frame sEnd)
          then eofPc.toNat - fn.entry.toNat else st))
        (by dsimp only [sB5]; rw [hjeq5, heof, Bool.true_and, ite_eq_left rfl, ite_eq_left rfl]
            exact (Nat.add_sub_of_le hEofLe).symm)
      exact ⟨1, Nat.zero_lt_succ 0, avm_run_1 hsb5⟩
    · have heofF : (p' == AVM.frameGet s.frame sEnd) = false := Bool.eq_false_iff.mpr heof
      let sB6 : AVM.State := { s with pc := fn.entry.toNat + (bt + 6), frame := fB5 }
      have hsb5 : AVM.step P sB5 = .next sB6 :=
        avm_step_brc hcode hbt5 hb5 rfl rfl
          (by dsimp only [sB5]; rw [hjeq5, heofF, ite_eq_right Bool.false_ne_true])
      have hsb6 := avm_step_jmp (s := sB6) hcode hBt6Lt hbt6 rfl
        (pc' := fn.entry.toNat + (if true && (p' == AVM.frameGet s.frame sEnd)
          then eofPc.toNat - fn.entry.toNat else st))
        (by rw [heofF, Bool.true_and, ite_eq_right Bool.false_ne_true]; exact hBackEq)
      exact ⟨2, Nat.zero_lt_succ 1, avm_run_2 hsb5 hsb6⟩
private theorem checkScanU8DecBody_fromHdr {P : Prog} {fn : FnInfo} {slice : Array Instr}
    {liveIn : Array (Array Bool)} {st hdrOff eofOff : Nat} {topEof? : Option (Slot × Nat)}
    {sC sP sD t1 sVal a1 b1 t2 sEnd : Slot} {sh1 sh2 : UInt8}
    {bodyPc ovfPc : UInt32} {lim : UInt64} {i5 : Instr} {isRotated : Bool}
    (hcode : ∀ k, k < slice.size → P.code[fn.entry.toNat + k]? = slice[k]?)
    (hhdr4 : hdrOff + 4 < slice.size) (hBodyLe : fn.entry.toNat ≤ bodyPc.toNat)
    (hBt5 : bodyPc.toNat - fn.entry.toNat + 5 < slice.size) (hOvfLe : fn.entry.toNat ≤ ovfPc.toNat)
    (h0 : slice[hdrOff]? = some (.ld1 sC sP 255))
    (h1 : slice[hdrOff + 1]? = some (.subI sD sC 48 0xffffffffffffffff))
    (h2 : slice[hdrOff + 2]? = some (.cmpI 2 t1 sD 10 sh1))
    (h3 : slice[hdrOff + 3]? = some (.jnz t1 bodyPc))
    (hb0 : slice[bodyPc.toNat - fn.entry.toNat]? = some (.mulI sVal sVal 10 0xffffffffffffffff))
    (hb1 : slice[bodyPc.toNat - fn.entry.toNat + 1]? = some (.addM sVal a1 b1 0xffffffffffffffff))
    (hb2 : slice[bodyPc.toNat - fn.entry.toNat + 2]? = some (.cmpI 2 t2 sVal lim sh2))
    (hb3 : slice[bodyPc.toNat - fn.entry.toNat + 3]? = some (.jeqI t2 0 ovfPc))
    (hb4 : slice[bodyPc.toNat - fn.entry.toNat + 4]? = some (.addI sP sP 1 0xffffffffffffffff))
    (hb5 : slice[bodyPc.toNat - fn.entry.toNat + 5]? = some i5)
    (hAddArgs : (a1 = sVal ∧ b1 = sD) ∨ (a1 = sD ∧ b1 = sVal))
    (hLatch : DecLatchSpec fn.entry.toNat st (bodyPc.toNat - fn.entry.toNat) slice
      topEof? sP i5 sEnd eofOff isRotated)
    (hPLt : sP.toNat < fn.numSlots.toNat) (hValLt : sVal.toNat < fn.numSlots.toNat)
    (hCLt : sC.toNat < fn.numSlots.toNat) (hDLt : sD.toNat < fn.numSlots.toNat)
    (ht1Lt : t1.toNat < fn.numSlots.toNat) (ht2Lt : t2.toNat < fn.numSlots.toNat)
    (hPEnd : sP ≠ sEnd) (hPVal : sP ≠ sVal) (hPC : sP ≠ sC) (hPD : sP ≠ sD)
    (hEndVal : sEnd ≠ sVal) (hEndC : sEnd ≠ sC) (hEndD : sEnd ≠ sD)
    (hValC : sVal ≠ sC) (hValD : sVal ≠ sD) (hCD : sC ≠ sD)
    (ht1P : t1 ≠ sP) (ht1End : t1 ≠ sEnd) (ht1Val : t1 ≠ sVal) (ht1C : t1 ≠ sC) (ht1D : t1 ≠ sD)
    (ht2P : t2 ≠ sP) (ht2End : t2 ≠ sEnd) (ht2Val : t2 ≠ sVal)
    (ht1Nd : (liveIn.getD (hdrOff + 4) #[]).getD t1.toNat false = false)
    (ht1Ovf : (liveIn.getD (ovfPc.toNat - fn.entry.toNat) #[]).getD t1.toNat false = false)
    (ht1Eof : (liveIn.getD eofOff #[]).getD t1.toNat false = false)
    (ht2Ovf : (liveIn.getD (ovfPc.toNat - fn.entry.toNat) #[]).getD t2.toNat false = false)
    (ht2Eof : (liveIn.getD eofOff #[]).getD t2.toNat false = false)
    (ht2Nd : (t2 = sC ∨ t2 = sD) ∨ (liveIn.getD (hdrOff + 4) #[]).getD t2.toNat false = false) :
    ∀ s : AVM.State, s.pc = fn.entry.toNat + hdrOff → s.frame.length = fn.numSlots.toNat →
      ScanU8DecStep P fn liveIn sP sEnd sVal sC sD lim isRotated st (hdrOff + 4)
        (ovfPc.toNat - fn.entry.toNat) eofOff s := by
  intro s hpc hlen; dsimp only [ScanU8DecStep]
  cases hld : AVM.memLoad s.mem 1 false (AVM.frameGet s.frame sP) 0xff with
  | none => exact ⟨0, avm_run_trap_0 (avm_step_ld hcode (sc_lt_base hhdr4) h0 rfl hpc rfl hld)⟩
  | some c =>
    let d := c - 48; let v1 := evalCmp 2 sh1 d 10
    let f1 := AVM.frameSet s.frame sC c; let f2 := AVM.frameSet f1 sD d
    let f3 := AVM.frameSet f2 t1 v1
    let s3 : AVM.State := { s with pc := fn.entry.toNat + (hdrOff + 3), frame := f3 }
    obtain ⟨hrun3, hlen3, hf3t1, hf3C, hf3D, hpres3⟩ :=
      step_dec_hdr3 hcode (sc_lt_add hhdr4) h0 h1 h2 hpc hlen hCLt hDLt ht1Lt hCD
        ht1C.symm ht1D.symm hld
    have hf3P : AVM.frameGet f3 sP = AVM.frameGet s.frame sP :=
      hpres3 _ (slot_toNat_ne_of_ne hPC) (slot_toNat_ne_of_ne hPD) (slot_toNat_ne_of_ne ht1P.symm)
    have hf3End : AVM.frameGet f3 sEnd = AVM.frameGet s.frame sEnd :=
      hpres3 _ (slot_toNat_ne_of_ne hEndC) (slot_toNat_ne_of_ne hEndD)
        (slot_toNat_ne_of_ne ht1End.symm)
    have hf3Val : AVM.frameGet f3 sVal = AVM.frameGet s.frame sVal :=
      hpres3 _ (slot_toNat_ne_of_ne hValC) (slot_toNat_ne_of_ne hValD)
        (slot_toNat_ne_of_ne ht1Val.symm)
    dsimp only; by_cases hdig : c - 48 < 10
    · rw [ite_eq_left hdig]
      have hv1nz : (v1 != 0) = true := by
        dsimp only [v1, d]; rw [evalCmp2_eq, ite_eq_left hdig]; rfl
      let bt := bodyPc.toNat - fn.entry.toNat
      let val' := AVM.frameGet s.frame sVal * 10 + d; let v2 := evalCmp 2 sh2 val' lim
      let fB1 := AVM.frameSet f3 sVal (AVM.frameGet s.frame sVal * 10)
      let fB2 := AVM.frameSet fB1 sVal val'; let fB3 := AVM.frameSet fB2 t2 v2
      let sB3 : AVM.State := { s with pc := fn.entry.toNat + (bt + 3), frame := fB3 }
      obtain ⟨hrunB4, (hlenB3 : fB3.length = fn.numSlots.toNat),
          (hfB3t2 : AVM.frameGet fB3 t2 = v2), (hfB3Val : AVM.frameGet fB3 sVal = val'), hpresB4⟩ :=
        step_dec_body4 hcode hhdr4 hBodyLe hBt5 h3 hb0 hb1 hb2 hAddArgs hlen3
          hValLt ht2Lt hValD ht2Val hf3t1 hv1nz hf3Val hf3D (s := s)
      have hrunB3 : ∀ r, AVM.run P (7 + r) s = AVM.run P r sB3 := avm_run_add hrun3 hrunB4
      have hfB3P : AVM.frameGet fB3 sP = AVM.frameGet s.frame sP :=
        (hpresB4 _ (slot_toNat_ne_of_ne hPVal) (slot_toNat_ne_of_ne ht2P.symm)).trans hf3P
      have hfB3End : AVM.frameGet fB3 sEnd = AVM.frameGet s.frame sEnd :=
        (hpresB4 _ (slot_toNat_ne_of_ne hEndVal) (slot_toNat_ne_of_ne ht2End.symm)).trans hf3End
      have hpresB3 : ∀ u, u ≠ sVal.toNat → u ≠ sC.toNat → u ≠ sD.toNat →
          u ≠ t1.toNat → u ≠ t2.toNat → fB3.getD u 0 = s.frame.getD u 0 :=
        fun u huV huC huD hu1 hu2 => (hpresB4 u huV hu2).trans (hpres3 u huC huD hu1)
      by_cases hovf : AVM.frameGet s.frame sVal * 10 + (c - 48) < lim
      · rw [ite_eq_left hovf]
        have hv2ne0 : (v2 == 0) = false := by
          dsimp only [v2, val', d]; rw [evalCmp2_eq, ite_eq_left hovf]; rfl
        let sB4 : AVM.State := { s with pc := fn.entry.toNat + (bt + 4), frame := fB3 }
        have hsb3 : AVM.step P sB3 = .next sB4 :=
          avm_step_brcI hcode (sc_lt_add hBt5) hb3 rfl rfl
            (by dsimp only [sB3, bt]; rw [hfB3t2, hv2ne0]; rfl)
        let p' := AVM.frameGet s.frame sP + 1; let fB5 := AVM.frameSet fB3 sP p'
        let sB5 : AVM.State := { s with pc := fn.entry.toNat + (bt + 5), frame := fB5 }
        have hsb4 : AVM.step P sB4 = .next sB5 :=
          avm_step_binI hcode (sc_lt_add hBt5) hb4 rfl rfl
            (by dsimp only [sB4]; rw [hfB3P, u64_and_allOnes_eq])
        have hrunB5 : ∀ r, AVM.run P (9 + r) s = AVM.run P r sB5 :=
          avm_run_add hrunB3 (avm_run_2 hsb3 hsb4)
        have hlenB5 : fB5.length = fn.numSlots.toNat := by rw [frameSet_len, hlenB3]
        have hfB5P : AVM.frameGet fB5 sP = p' :=
          frameGet_frameSet_self _ (by rw [hlenB3]; exact hPLt)
        have hfB5End : AVM.frameGet fB5 sEnd = AVM.frameGet s.frame sEnd :=
          (frameGet_set_ne _ hPEnd.symm _).trans hfB3End
        have hfB5Val : AVM.frameGet fB5 sVal = val' :=
          (frameGet_set_ne _ hPVal.symm _).trans hfB3Val
        have hfB5C : (liveIn.getD eofOff #[]).getD sC.toNat false = true →
            AVM.frameGet fB5 sC = c := fun hCLive => by
          have hneT2 : sC ≠ t2 := fun heq => by subst heq; rw [ht2Eof] at hCLive; cases hCLive
          rw [frameGet_set_ne _ hPC.symm, frameGet_set_ne _ hneT2,
            frameGet_set_ne _ hValC.symm, frameGet_set_ne _ hValC.symm, hf3C]
        have hfB5D : (liveIn.getD eofOff #[]).getD sD.toNat false = true →
            AVM.frameGet fB5 sD = d := fun hDLive => by
          have hneT2 : sD ≠ t2 := fun heq => by subst heq; rw [ht2Eof] at hDLive; cases hDLive
          rw [frameGet_set_ne _ hPD.symm, frameGet_set_ne _ hneT2,
            frameGet_set_ne _ hValD.symm, frameGet_set_ne _ hValD.symm, hf3D]
        have hpresB5 : ∀ u, u < fn.numSlots.toNat → u ≠ sP.toNat → u ≠ sVal.toNat →
            u ≠ sC.toNat → u ≠ sD.toNat →
            ((liveIn.getD (hdrOff + 4) #[]).getD u false = true ∨
             (liveIn.getD (ovfPc.toNat - fn.entry.toNat) #[]).getD u false = true ∨
             (liveIn.getD eofOff #[]).getD u false = true) →
            fB5.getD u 0 = s.frame.getD u 0 := fun u _ huP huV huC huD huLive => by
          have hu1 : u ≠ t1.toNat := fun heq => by
            subst heq; rcases huLive with hl | hl | hl <;>
              first | (rw [ht1Nd] at hl; cases hl) | (rw [ht1Ovf] at hl; cases hl) |
                (rw [ht1Eof] at hl; cases hl)
          have hu2 : u ≠ t2.toNat := fun heq => by
            subst heq; rcases huLive with hl | hl | hl
            · rcases ht2Nd with (rfl | rfl) | hd
              · exact huC rfl
              · exact huD rfl
              · rw [hd] at hl; cases hl
            · rw [ht2Ovf] at hl; cases hl
            · rw [ht2Eof] at hl; cases hl
          rw [frameSet_getD_ne _ _ _ huP]; exact hpresB3 u huV huC huD hu1 hu2
        obtain ⟨kL, hkLPos, hrunL⟩ := step_dec_latch hcode hBt5 hb5 hLatch hfB5P hfB5End (s := s)
        exact ⟨9 + kL, { s with
          pc := fn.entry.toNat +
            (if isRotated && (p' == AVM.frameGet s.frame sEnd) then eofOff else st)
          frame := fB5 }, Nat.add_pos_right 9 hkLPos, avm_run_add hrunB5 hrunL,
          rfl, rfl, rfl, rfl, hlenB5, hfB5P, hfB5End, hfB5Val, hfB5C, hfB5D, hpresB5⟩
      · rw [ite_eq_right hovf]
        have hv2eq0 : (v2 == 0) = true := by
          dsimp only [v2, val', d]; rw [evalCmp2_eq, ite_eq_right hovf]; rfl
        let sOvf : AVM.State :=
          { s with pc := fn.entry.toNat + (ovfPc.toNat - fn.entry.toNat), frame := fB3 }
        have hsb3 : AVM.step P sB3 = .next sOvf :=
          avm_step_brcI hcode (sc_lt_add hBt5) hb3 rfl rfl (by
            dsimp only [sB3]; rw [hfB3t2, hv2eq0, ite_eq_left rfl]
            exact (Nat.add_sub_of_le hOvfLe).symm)
        refine ⟨8, sOvf, Nat.zero_lt_succ 7, avm_run_add hrunB3 (avm_run_1 hsb3),
          rfl, rfl, rfl, rfl, hlenB3, hfB3P, hfB3Val, ?_, ?_, ?_⟩
        · intro hCLive
          have hneT2 : sC ≠ t2 := fun heq => by subst heq; rw [ht2Ovf] at hCLive; cases hCLive
          rw [frameGet_set_ne _ hneT2, frameGet_set_ne _ hValC.symm,
            frameGet_set_ne _ hValC.symm, hf3C]
        · intro hDLive
          have hneT2 : sD ≠ t2 := fun heq => by subst heq; rw [ht2Ovf] at hDLive; cases hDLive
          rw [frameGet_set_ne _ hneT2, frameGet_set_ne _ hValD.symm,
            frameGet_set_ne _ hValD.symm, hf3D]
        · intro u _ _ huV huC huD huLive
          exact hpresB3 u huV huC huD
            (fun heq => by rw [heq, ht1Ovf] at huLive; cases huLive)
            (fun heq => by rw [heq, ht2Ovf] at huLive; cases huLive)
    · rw [ite_eq_right hdig]
      have hv1z : (v1 != 0) = false := by
        dsimp only [v1, d]; rw [evalCmp2_eq, ite_eq_right hdig]; rfl
      let sNd : AVM.State := { s with pc := fn.entry.toNat + (hdrOff + 4), frame := f3 }
      have hs3 : AVM.step P s3 = .next sNd :=
        avm_step_jnz hcode (sc_lt_add hhdr4) h3 rfl (by dsimp only [s3]; rw [hf3t1, hv1z]; rfl)
      refine ⟨4, sNd, Nat.zero_lt_succ 3, avm_run_add hrun3 (avm_run_1 hs3), rfl, rfl, rfl, rfl,
        hlen3, hf3P, hf3Val, hf3C, fun _ => hf3D,
        fun u _ _ _ huC huD huLive =>
          hpres3 u huC huD (fun heq => by rw [heq, ht1Nd] at huLive; cases huLive)⟩
private theorem checkScanU8DecBody_unpack {fn : FnInfo} {slice : Array Instr}
    {liveIn : Array (Array Bool)} {st hdrOff : Nat} {topEof? : Option (Slot × Nat)}
    {desc : ScanU8DecDesc} {R : Prop}
    (hchk : checkScanU8DecBody fn slice liveIn st hdrOff topEof? = some desc)
    (k : ∀ (sC sP sD t1 sVal a1 b1 t2 sEnd : Slot) (sh1 sh2 : UInt8)
      (bodyPc ovfPc : UInt32) (lim : UInt64) (i5 : Instr) (eofOff : Nat) (isRotated : Bool),
      hdrOff + 4 < slice.size → fn.entry.toNat ≤ bodyPc.toNat →
      bodyPc.toNat - fn.entry.toNat + 5 < slice.size → fn.entry.toNat ≤ ovfPc.toNat →
      slice[hdrOff]? = some (.ld1 sC sP 255) →
      slice[hdrOff + 1]? = some (.subI sD sC 48 0xffffffffffffffff) →
      slice[hdrOff + 2]? = some (.cmpI 2 t1 sD 10 sh1) →
      slice[hdrOff + 3]? = some (.jnz t1 bodyPc) →
      slice[bodyPc.toNat - fn.entry.toNat]? = some (.mulI sVal sVal 10 0xffffffffffffffff) →
      slice[bodyPc.toNat - fn.entry.toNat + 1]? = some (.addM sVal a1 b1 0xffffffffffffffff) →
      slice[bodyPc.toNat - fn.entry.toNat + 2]? = some (.cmpI 2 t2 sVal lim sh2) →
      slice[bodyPc.toNat - fn.entry.toNat + 3]? = some (.jeqI t2 0 ovfPc) →
      slice[bodyPc.toNat - fn.entry.toNat + 4]? = some (.addI sP sP 1 0xffffffffffffffff) →
      slice[bodyPc.toNat - fn.entry.toNat + 5]? = some i5 →
      ((a1 = sVal ∧ b1 = sD) ∨ (a1 = sD ∧ b1 = sVal)) →
      DecLatchSpec fn.entry.toNat st (bodyPc.toNat - fn.entry.toNat) slice topEof? sP i5
        sEnd eofOff isRotated →
      (let ns := fn.numSlots.toNat; let nonDigOff := hdrOff + 4
       let ovfOff := ovfPc.toNat - fn.entry.toNat
       let nonDigLive := liveIn.getD nonDigOff #[]; let ovfLive := liveIn.getD ovfOff #[]
       let eofLive := liveIn.getD eofOff #[]; let core : List Slot := [sP, sEnd, sVal, sC, sD]
       (ovfOff < slice.size && eofOff < slice.size &&
        nonDigLive.size == ns && ovfLive.size == ns && eofLive.size == ns) &&
       (core.all (·.toNat < ns) && t1.toNat < ns && t2.toNat < ns) &&
       (sP != sEnd && sP != sVal && sP != sC && sP != sD &&
        sEnd != sVal && sEnd != sC && sEnd != sD &&
        sVal != sC && sVal != sD && sC != sD && scanSlotNotIn t1 core &&
        t2 != sP && t2 != sEnd && t2 != sVal) &&
       (!(nonDigLive.getD t1.toNat false) && !(ovfLive.getD t1.toNat false) &&
        !(eofLive.getD t1.toNat false) && !(ovfLive.getD t2.toNat false) &&
        !(eofLive.getD t2.toNat false) &&
        (t2 == sC || t2 == sD || !(nonDigLive.getD t2.toNat false)))) = true →
      desc = { sP, sEnd, sVal, sC, sD, lim, isRotated, headerOff := st,
               nonDigOff := hdrOff + 4, ovfOff := ovfPc.toNat - fn.entry.toNat, eofOff } → R) :
    R := by
  unfold checkScanU8DecBody at hchk; dsimp only at hchk
  obtain ⟨hpreF, hchk0⟩ := km_ite_none hchk; clear hchk
  have hhdr4 : hdrOff + 4 < slice.size := nat_lt_of_or_ge_false hpreF
  refine sk_decBody_hdr_match hchk0 fun sC sP sD sC1 t1 sD2 sh1 t1' bodyPc h0 h1 h2 h3 hchk0 => ?_
  obtain ⟨hHdrC, hchk1⟩ := km_ite_bind hchk0; clear hchk0
  refine and4_elim hHdrC fun hsCEq hsDEq ht1Eq hBodyLe => ?_
  rcases (beq_iff_eq.mp hsCEq).symm with rfl; rcases (beq_iff_eq.mp hsDEq).symm with rfl
  rcases (beq_iff_eq.mp ht1Eq).symm with rfl; have hBodyLe := of_decide_eq_true hBodyLe
  obtain ⟨hBt5, hchk2⟩ := km_prop_ite hchk1; clear hchk1
  refine sk_decBody_bdy_match hchk2 fun sVal sVal0 sVal1 a1 b1 t2 sVal2 lim sh2 t2' ovfPc sP4d sP4s
    i5 hb0 hb1 hb2 hb3 hb4 hb5 hchk2 => ?_
  obtain ⟨hBdyC, hchk3⟩ := km_ite_bind hchk2; clear hchk2
  refine and8_elim hBdyC fun hsVal0 hsVal1 hsVal2 hAddB ht2Eq hsP4d hsP4s hOvfLe => ?_
  rcases (beq_iff_eq.mp hsVal0).symm with rfl; rcases (beq_iff_eq.mp hsVal1).symm with rfl
  rcases (beq_iff_eq.mp hsVal2).symm with rfl; rcases (beq_iff_eq.mp ht2Eq).symm with rfl
  rcases (beq_iff_eq.mp hsP4d).symm with rfl; rcases (beq_iff_eq.mp hsP4s).symm with rfl
  have hOvfLe := of_decide_eq_true hOvfLe
  have hAddArgs : (a1 = sVal ∧ b1 = sD) ∨ (a1 = sD ∧ b1 = sVal) := by
    rcases Bool.or_eq_true .. |>.mp hAddB with h | h <;>
      obtain ⟨ha, hb⟩ := Bool.and_eq_true .. |>.mp h
    · exact Or.inl ⟨beq_iff_eq.mp ha, beq_iff_eq.mp hb⟩
    · exact Or.inr ⟨beq_iff_eq.mp ha, beq_iff_eq.mp hb⟩
  obtain ⟨⟨sEnd, eofOff, isRotated⟩, hL, hchk4⟩ := by
    set_option smartUnfolding false in exact opt_none_some_bind hchk3
  clear hchk3; obtain ⟨hcond, hchkEq⟩ := km_ite_some hchk4; clear hchk4
  have hLatch : DecLatchSpec fn.entry.toNat st (bodyPc.toNat - fn.entry.toNat) slice topEof?
      sP i5 sEnd eofOff isRotated := by
    clear hb5
    cases htop : topEof? with
    | some pTop =>
      rcases pTop with ⟨sEndT, eofOffT⟩; rw [htop] at hL
      unfold checkScanU8DecBody.match_1 at hL; dsimp only at hL
      refine sp_jmp_ins hL fun backPc hi5 hL => ?_; subst hi5
      obtain ⟨hb, he⟩ := km_ite_some hL
      obtain ⟨rfl, he2⟩ := Prod.mk.inj he; obtain ⟨rfl, hRot⟩ := Prod.mk.inj he2
      exact Or.inl ⟨backPc, rfl, rfl, beq_iff_eq.mp hb, hRot.symm⟩
    | none =>
      rw [htop] at hL; unfold checkScanU8DecBody.match_5 at hL; dsimp only at hL
      refine sp_jne_jeq_ins hL (fun a5 b5 backPc hi5 hL => ?_) (fun a5 b5 eofPc hi5 hL => ?_)
      · subst hi5; obtain ⟨hc, hL1⟩ := km_ite_bind hL; clear hL
        rcases hm : matchCommArg? a5 b5 sP with _ | sEnd'; · rw [hm] at hL1; cases hL1
        rw [hm] at hL1; dsimp only at hL1; injection hL1 with he
        refine and2_elim hc fun hBack hBt6 => ?_
        obtain ⟨rfl, he2⟩ := Prod.mk.inj he; obtain ⟨heof, hRot⟩ := Prod.mk.inj he2
        exact Or.inr (Or.inl ⟨a5, b5, backPc, rfl, rfl, beq_iff_eq.mp hBack,
          of_decide_eq_true hBt6, hm, heof.symm, hRot.symm⟩)
      · subst hi5; obtain ⟨hc, hL1⟩ := km_ite_bind hL; clear hL
        unfold checkScanU8DecBody.match_3 at hL1; dsimp only at hL1
        refine sp_some hL1 fun sEnd' hm hL1 =>
          sp_some hL1 fun _ hv hL1 => sp_jmp_ins hL1 fun backPc he hL1 => ?_
        have h6 := he ▸ hv; obtain ⟨hb, he⟩ := km_ite_some hL1
        refine and2_elim hc fun hEofLe hBt6 => ?_
        obtain ⟨rfl, he2⟩ := Prod.mk.inj he; obtain ⟨heof, hRot⟩ := Prod.mk.inj he2
        exact Or.inr (Or.inr ⟨a5, b5, eofPc, backPc, rfl, rfl, of_decide_eq_true hEofLe,
          of_decide_eq_true hBt6, hm, h6, beq_iff_eq.mp hb, heof.symm, hRot.symm⟩)
  exact k sC sP sD t1 sVal a1 b1 t2 sEnd sh1 sh2 bodyPc ovfPc lim i5 eofOff isRotated
    hhdr4 hBodyLe hBt5 hOvfLe h0 h1 h2 h3 hb0 hb1 hb2 hb3 hb4 hb5 hAddArgs hLatch hcond hchkEq.symm
private theorem checkScanU8DecBody_contract {P : Prog} {fn : FnInfo} {slice : Array Instr}
    {liveIn : Array (Array Bool)} {st hdrOff : Nat} {topEof? : Option (Slot × Nat)}
    {desc : ScanU8DecDesc} (hcode : ∀ k, k < slice.size → P.code[fn.entry.toNat + k]? = slice[k]?)
    (htop : match topEof? with
      | none => hdrOff = st
      | some (sEndTop, eofOffTop) =>
        hdrOff = st + 1 ∧ st < slice.size ∧
        ∃ a0 b0 eofPc, slice[st]? = some (.jeq a0 b0 eofPc) ∧
          fn.entry.toNat ≤ eofPc.toNat ∧ eofOffTop = eofPc.toNat - fn.entry.toNat ∧
          matchCommArg? a0 b0 desc.sP = some sEndTop)
    (hchk : checkScanU8DecBody fn slice liveIn st hdrOff topEof? = some desc) :
    ScanU8DecIterContract P fn liveIn desc := by
  refine checkScanU8DecBody_unpack hchk fun sC sP sD t1 sVal a1 b1 t2 sEnd sh1 sh2
    bodyPc ovfPc lim i5 eofOff isRotated hhdr4 hBodyLe hBt5 hOvfLe
    h0 h1 h2 h3 hb0 hb1 hb2 hb3 hb4 hb5 hAddArgs hLatch hcond hchkEq => ?_
  rw [hchkEq] at htop ⊢
  focus
    dsimp only at hcond
    refine and4_elim hcond fun hPcs hBds hDisj hDead =>
      and5_elim hPcs fun _ _ hNdSz hOvfSz hEofSz =>
      and3_elim hBds fun hCore ht1Lt ht2Lt =>
      list_all5_elim hCore fun hPLt _ hValLt hCLt hDLt =>
      and8_elim hDisj fun hD1 hValC hValD hCD ht1Core ht2P ht2End ht2Val =>
      and4_elim hD1 fun hD0 hEndVal hEndC hEndD =>
      and4_elim hD0 fun hPEnd hPVal hPC hPD =>
      list_all5_elim ht1Core fun ht1P ht1End ht1Val ht1C ht1D =>
      and4_elim hDead fun hDead0 ht2Ovf ht2Eof ht2NdB =>
      and3_elim hDead0 fun ht1Nd ht1Ovf ht1Eof => ?_
    have hNdSz := eq_mp hNdSz; have hOvfSz := eq_mp hOvfSz; have hEofSz := eq_mp hEofSz
    have hPLt := dec_mp hPLt; have hValLt := dec_mp hValLt; have hCLt := dec_mp hCLt
    have hDLt := dec_mp hDLt; have ht1Lt := dec_mp ht1Lt; have ht2Lt := dec_mp ht2Lt
    have hPEnd := ne_mp hPEnd; have hPVal := ne_mp hPVal; have hPC := ne_mp hPC
    have hPD := ne_mp hPD
    have hEndVal := ne_mp hEndVal; have hEndC := ne_mp hEndC; have hEndD := ne_mp hEndD
    have hValC := ne_mp hValC; have hValD := ne_mp hValD; have hCD := ne_mp hCD
    have ht1P := ne_mp ht1P; have ht1End := ne_mp ht1End; have ht1Val := ne_mp ht1Val
    have ht1C := ne_mp ht1C; have ht1D := ne_mp ht1D; have ht2P := ne_mp ht2P
    have ht2End := ne_mp ht2End; have ht2Val := ne_mp ht2Val
    have ht1Nd := not_mp ht1Nd; have ht1Ovf := not_mp ht1Ovf; have ht1Eof := not_mp ht1Eof
    have ht2Ovf := not_mp ht2Ovf; have ht2Eof := not_mp ht2Eof
    have ht2Nd : (t2 = sC ∨ t2 = sD) ∨
        (liveIn.getD (hdrOff + 4) #[]).getD t2.toNat false = false := by
      rcases Bool.or_eq_true .. |>.mp ht2NdB with h | h
      · rcases Bool.or_eq_true .. |>.mp h with h1 | h2
        · exact Or.inl (Or.inl (eq_mp h1))
        · exact Or.inl (Or.inr (eq_mp h2))
      · exact Or.inr (not_mp h)
    have hRotSpec : (isRotated = false →
        ∃ (eofOffTop : Nat) (a0 b0 : Slot) (eofPc : UInt32),
          topEof? = some (sEnd, eofOffTop) ∧ eofOff = eofOffTop ∧ hdrOff = st + 1 ∧
          st < slice.size ∧ slice[st]? = some (.jeq a0 b0 eofPc) ∧
          fn.entry.toNat ≤ eofPc.toNat ∧ eofOffTop = eofPc.toNat - fn.entry.toNat ∧
          matchCommArg? a0 b0 sP = some sEnd) := fun hRotF => by
      obtain ⟨eofOffTop, htopEq, rfl⟩ := (decLatchSpec_rot hLatch).1 hRotF; rw [htopEq] at htop
      obtain ⟨hhdr, hstLt, a0, b0, eofPc, hstEq, heofLe, heofEq, hm⟩ := htop
      exact ⟨eofOff, a0, b0, eofPc, htopEq, rfl, hhdr, hstLt, hstEq, heofLe, heofEq, hm⟩
    have hFromHdr := checkScanU8DecBody_fromHdr hcode hhdr4 hBodyLe hBt5 hOvfLe
      h0 h1 h2 h3 hb0 hb1 hb2 hb3 hb4 hb5 hAddArgs hLatch hPLt hValLt hCLt hDLt ht1Lt ht2Lt
      hPEnd hPVal hPC hPD hEndVal hEndC hEndD hValC hValD hCD
      ht1P.symm ht1End.symm ht1Val.symm ht1C.symm ht1D.symm
      ht2P ht2End ht2Val ht1Nd ht1Ovf ht1Eof ht2Ovf ht2Eof ht2Nd
    refine ⟨hPLt, hValLt, hCLt, hDLt, hPVal, hPC, hPD, hValC, hValD, hCD,
      hNdSz, hOvfSz, hEofSz, ?_, ?_⟩
    · intro hRotF s hpc hlen heq
      obtain ⟨eofOffTop, a0, b0, eofPc, _, rfl, _, hstLt, hstEq, heofLe, rfl, hm⟩ := hRotSpec hRotF
      have hjeq : (AVM.frameGet s.frame a0 == AVM.frameGet s.frame b0) =
          (AVM.frameGet s.frame sP == AVM.frameGet s.frame sEnd) := by
        rcases matchCommArg?_spec hm with ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩
        · rfl
        · exact u64_beq_comm _ _
      let sEof : AVM.State := { s with pc := fn.entry.toNat + (eofPc.toNat - fn.entry.toNat) }
      exact ⟨1, sEof, Nat.zero_lt_succ 0, avm_run_1 (avm_step_brc hcode hstLt hstEq rfl hpc
        (by rw [hjeq, heq, beq_self_eq_true, ite_eq_left rfl]
            exact (Nat.add_sub_of_le heofLe).symm)),
        rfl, rfl, rfl, rfl, rfl⟩
    · intro s hpc hlen hlt
      have hne : AVM.frameGet s.frame sP ≠ AVM.frameGet s.frame sEnd := by
        intro heq; rw [heq] at hlt; exact UInt64.lt_irrefl _ hlt
      cases hRot : isRotated with
      | true =>
        have hhdrEq : hdrOff = st := by
          cases htopEq : topEof? with
          | none => rw [htopEq] at htop; exact htop
          | some pTop =>
            have hF := (decLatchSpec_rot hLatch).2 pTop htopEq; rw [hRot] at hF; cases hF
        rw [hRot] at hFromHdr; exact hFromHdr s (hhdrEq.symm ▸ hpc) hlen
      | false =>
        obtain ⟨eofOffTop, a0, b0, eofPc, _, rfl, hhdrEq, hstLt, hstEq, _, _, hm⟩ := hRotSpec hRot
        have hjeq : (AVM.frameGet s.frame a0 == AVM.frameGet s.frame b0) =
            (AVM.frameGet s.frame sP == AVM.frameGet s.frame sEnd) := by
          rcases matchCommArg?_spec hm with ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩
          · rfl
          · exact u64_beq_comm _ _
        let sHdr : AVM.State := { s with pc := fn.entry.toNat + hdrOff }
        have hs0 : AVM.step P s = .next sHdr :=
          avm_step_brc hcode hstLt hstEq rfl hpc
            (by rw [hjeq, beq_false_of_ne hne, ite_eq_right Bool.false_ne_true, hhdrEq])
        have hMain := hFromHdr sHdr rfl hlen; dsimp only [ScanU8DecStep]
        dsimp only [sHdr, ScanU8DecStep] at hMain
        cases hld : AVM.memLoad s.mem 1 false (AVM.frameGet s.frame sP) 0xff with
        | none =>
          rw [hld] at hMain; obtain ⟨kt, hkt⟩ := hMain
          exact ⟨1 + kt, avm_run_trap_prepend1 hs0 hkt⟩
        | some c =>
          have prepend1 : ∀ {Q : AVM.State → Prop},
              (∃ k1 s1, 0 < k1 ∧ (∀ r, AVM.run P (k1 + r) sHdr = AVM.run P r s1) ∧ Q s1) →
              ∃ k1 s1, 0 < k1 ∧ (∀ r, AVM.run P (k1 + r) s = AVM.run P r s1) ∧ Q s1 := by
            rintro Q ⟨k1, s1, hk1Pos, hrun1, hq⟩
            exact ⟨1 + k1, s1, Nat.add_pos_right 1 hk1Pos, avm_run_prepend1 hs0 hrun1, hq⟩
          rw [hld] at hMain; dsimp only at hMain ⊢
          by_cases hdig : c - 48 < 10
          · rw [ite_eq_left hdig] at hMain ⊢
            by_cases hovf : AVM.frameGet s.frame sVal * 10 + (c - 48) < lim
            · rw [hRot] at hMain; rw [ite_eq_left hovf, Bool.false_and] at hMain ⊢
              exact prepend1 hMain
            · rw [ite_eq_right hovf] at hMain ⊢; exact prepend1 hMain
          · rw [ite_eq_right hdig] at hMain ⊢; exact prepend1 hMain
private theorem u64_dig2cmp_iff (c : UInt64) : (c < 58 ∧ 48 ≤ c) ↔ c - 48 < 10 := by
  rw [UInt64.lt_iff_toNat_lt, UInt64.le_iff_toNat_le]
  exact u64_sub_lt_iff_range (lo := 48) (w := 10) (by decide)
private theorem evalCmp_dig2cmp_and (sh1 sh2 : UInt8) (c : UInt64) :
    ((evalCmp 2 sh1 c 58 &&& evalCmp 5 sh2 c 48) != 0) = decide (c - 48 < 10) ∧
    ((evalCmp 5 sh2 c 48 &&& evalCmp 2 sh1 c 58) != 0) = decide (c - 48 < 10) := by
  have hiff := u64_dig2cmp_iff c
  rw [evalCmp2_eq, evalCmp5_eq]; by_cases ha : c < 58 <;> by_cases hb : 48 ≤ c
  · simp [ha, hb, hiff.mp ⟨ha, hb⟩]
  · simp [ha, hb, show ¬ (c - 48 < 10) from fun h => hb (hiff.mpr h).2]
  all_goals simp [ha, hb, show ¬ (c - 48 < 10) from fun h => ha (hiff.mpr h).1]
private theorem checkScanU8Dec2CmpAt_unpack {fn : FnInfo} {slice : Array Instr}
    {liveIn : Array (Array Bool)} {st : Nat} {desc : ScanU8DecDesc} {R : Prop}
    (hchk : checkScanU8Dec2CmpAt fn slice liveIn st = some desc)
    (k : ∀ (sC sP t1 t2 t3 a3 b3 sVal tD a1 b1 tOvf sEnd : Slot) (sh1 sh2 shOvf : UInt8)
      (bodyPc ovfPc backPc : UInt32) (lim : UInt64),
      st + 5 < slice.size → fn.entry.toNat ≤ bodyPc.toNat →
      bodyPc.toNat - fn.entry.toNat + 6 < slice.size →
      backPc.toNat = fn.entry.toNat + st → fn.entry.toNat ≤ ovfPc.toNat →
      slice[st]? = some (.ld1 sC sP 255) → slice[st + 1]? = some (.cmpI 2 t1 sC 58 sh1) →
      slice[st + 2]? = some (.cmpI 5 t2 sC 48 sh2) → slice[st + 3]? = some (.and t3 a3 b3) →
      slice[st + 4]? = some (.jnz t3 bodyPc) →
      slice[bodyPc.toNat - fn.entry.toNat]? = some (.mulI sVal sVal 10 0xffffffffffffffff) →
      slice[bodyPc.toNat - fn.entry.toNat + 1]? = some (.subI tD sC 48 0xffffffffffffffff) →
      slice[bodyPc.toNat - fn.entry.toNat + 2]? = some (.addM sVal a1 b1 0xffffffffffffffff) →
      slice[bodyPc.toNat - fn.entry.toNat + 3]? = some (.cmpI 5 tOvf sVal lim shOvf) →
      slice[bodyPc.toNat - fn.entry.toNat + 4]? = some (.jnz tOvf ovfPc) →
      slice[bodyPc.toNat - fn.entry.toNat + 5]? = some (.incjlt sP sEnd backPc) →
      ((a3 = t1 ∧ b3 = t2) ∨ (a3 = t2 ∧ b3 = t1)) →
      ((a1 = sVal ∧ b1 = tD) ∨ (a1 = tD ∧ b1 = sVal)) →
      (let ns := fn.numSlots.toNat; let nonDigOff := st + 5
       let ovfOff := ovfPc.toNat - fn.entry.toNat; let eofOff := bodyPc.toNat - fn.entry.toNat + 6
       let nonDigLive := liveIn.getD nonDigOff #[]; let ovfLive := liveIn.getD ovfOff #[]
       let eofLive := liveIn.getD eofOff #[]
       let core : List Slot := [sP, sEnd, sVal, sC]; let temps : List Slot := [t1, t2, t3, tD, tOvf]
       let deadAll (t : Slot) : Bool :=
         !(nonDigLive.getD t.toNat false) && !(ovfLive.getD t.toNat false) &&
         !(eofLive.getD t.toNat false)
       (ovfOff < slice.size && nonDigLive.size == ns && ovfLive.size == ns && eofLive.size == ns) &&
       (core.all (·.toNat < ns) && temps.all (·.toNat < ns)) &&
       (sP != sEnd && sP != sVal && sP != sC && sEnd != sVal && sEnd != sC && sVal != sC &&
        t1 != sC && t2 != sC && t2 != t1 && t3 != sC &&
        t1 != sP && t1 != sEnd && t1 != sVal && t2 != sP && t2 != sEnd && t2 != sVal &&
        t3 != sP && t3 != sEnd && t3 != sVal && tD != sP && tD != sEnd && tD != sVal &&
        tOvf != sP && tOvf != sEnd && tOvf != sVal) &&
       (deadAll t1 && deadAll t2 && deadAll t3 &&
        !(ovfLive.getD tD.toNat false) && !(eofLive.getD tD.toNat false) &&
        !(ovfLive.getD tOvf.toNat false) && !(eofLive.getD tOvf.toNat false) &&
        (tD == sC || !(nonDigLive.getD tD.toNat false)) &&
        (tOvf == sC || !(nonDigLive.getD tOvf.toNat false)))) = true →
      desc = { sP, sEnd, sVal, sC, sD := t1, lim, isRotated := true, headerOff := st,
               nonDigOff := st + 5, ovfOff := ovfPc.toNat - fn.entry.toNat,
               eofOff := bodyPc.toNat - fn.entry.toNat + 6 } → R) : R := by
  unfold checkScanU8Dec2CmpAt at hchk; dsimp only at hchk
  obtain ⟨hpreF, hchk0⟩ := km_ite_none hchk; clear hchk
  have hst5 : st + 5 < slice.size := nat_lt_of_or_ge_false hpreF
  refine sk_dec2Cmp_hdr_match hchk0 fun sC sP t1 sC1 sh1 t2 sC2 sh2 t3 a3 b3 t3' bodyPc
    h0 h1 h2 h3 h4 hchk0 => ?_
  obtain ⟨hHdrC, hchk1⟩ := km_ite_bind hchk0; clear hchk0
  refine and5_elim hHdrC fun hsC1 hsC2 ht3Eq hAndB hBodyLe => ?_
  rcases (beq_iff_eq.mp hsC1).symm with rfl; rcases (beq_iff_eq.mp hsC2).symm with rfl
  rcases (beq_iff_eq.mp ht3Eq).symm with rfl; have hBodyLe := of_decide_eq_true hBodyLe
  have hAndArgs : (a3 = t1 ∧ b3 = t2) ∨ (a3 = t2 ∧ b3 = t1) := by
    rcases Bool.or_eq_true .. |>.mp hAndB with h | h <;>
      obtain ⟨ha, hb⟩ := Bool.and_eq_true .. |>.mp h
    · exact Or.inl ⟨beq_iff_eq.mp ha, beq_iff_eq.mp hb⟩
    · exact Or.inr ⟨beq_iff_eq.mp ha, beq_iff_eq.mp hb⟩
  obtain ⟨hBt6, hchk2⟩ := km_prop_ite hchk1; clear hchk1
  refine sk_dec2Cmp_bdy_match hchk2 fun sVal sVal0 tD sC3 sVal1 a1 b1 tOvf sVal2 lim shOvf tOvf'
    ovfPc sPc sEnd backPc hb0 hb1 hb2 hb3 hb4 hb5 hchk2 => ?_
  obtain ⟨hBdyC, hchk3⟩ := km_ite_bind hchk2; clear hchk2
  refine and8_elim hBdyC fun hB1 hsVal1 hsVal2 hAddB htOvf' hsPc hBackEq hOvfLe =>
    and2_elim hB1 fun hsVal0 hsC3 => ?_
  rcases (beq_iff_eq.mp hsVal0).symm with rfl; rcases (beq_iff_eq.mp hsC3).symm with rfl
  rcases (beq_iff_eq.mp hsVal1).symm with rfl; rcases (beq_iff_eq.mp hsVal2).symm with rfl
  rcases (beq_iff_eq.mp htOvf').symm with rfl; rcases (beq_iff_eq.mp hsPc).symm with rfl
  have hBackEq := beq_iff_eq.mp hBackEq; have hOvfLe := of_decide_eq_true hOvfLe
  have hAddArgs : (a1 = sVal ∧ b1 = tD) ∨ (a1 = tD ∧ b1 = sVal) := by
    rcases Bool.or_eq_true .. |>.mp hAddB with h | h <;>
      obtain ⟨ha, hb⟩ := Bool.and_eq_true .. |>.mp h
    · exact Or.inl ⟨beq_iff_eq.mp ha, beq_iff_eq.mp hb⟩
    · exact Or.inr ⟨beq_iff_eq.mp ha, beq_iff_eq.mp hb⟩
  obtain ⟨hcond, hchkEq⟩ := km_ite_some hchk3; clear hchk3
  exact k sC sP t1 t2 t3 a3 b3 sVal tD a1 b1 tOvf sEnd sh1 sh2 shOvf bodyPc ovfPc backPc lim
    hst5 hBodyLe hBt6 hBackEq hOvfLe h0 h1 h2 h3 h4 hb0 hb1 hb2 hb3 hb4 hb5 hAndArgs hAddArgs
    hcond hchkEq.symm
private theorem checkScanU8Dec2CmpAt_contract {P : Prog} {fn : FnInfo} {slice : Array Instr}
    {liveIn : Array (Array Bool)} {st : Nat} {desc : ScanU8DecDesc}
    (hcode : ∀ k, k < slice.size → P.code[fn.entry.toNat + k]? = slice[k]?)
    (hchk : checkScanU8Dec2CmpAt fn slice liveIn st = some desc) :
    ScanU8DecIterContract P fn liveIn desc := by
  refine checkScanU8Dec2CmpAt_unpack hchk fun sC sP t1 t2 t3 a3 b3 sVal tD a1 b1 tOvf sEnd
    sh1 sh2 shOvf bodyPc ovfPc backPc lim hst5 hBodyLe hBt6 hBackEq hOvfLe
    h0 h1 h2 h3 h4 hb0 hb1 hb2 hb3 hb4 hb5 hAndArgs hAddArgs hcond hchkEq => ?_
  rw [hchkEq]
  focus
    dsimp only at hcond
    refine and4_elim hcond fun hPcs hBds hDisj hDead =>
      and4_elim hPcs fun _ hNdSz hOvfSz hEofSz =>
      and2_elim hBds fun hCore hTps =>
      list_all4_elim hCore fun hPLt _ hValLt hCLt =>
      list_all5_elim hTps fun ht1Lt ht2Lt ht3Lt htDLt htOvfLt =>
      and16_elim hDisj fun hD1 ht1P ht1End ht1Val ht2P ht2End ht2Val ht3P ht3End ht3Val
          htDP htDEnd htDVal htOvfP htOvfEnd htOvfVal =>
      and8_elim hD1 fun hD0 hEndVal hEndC hValC ht1C ht2C ht21 ht3C =>
      and3_elim hD0 fun hPEnd hPVal hPC =>
      and8_elim hDead fun hDead0 hd3 htDOvf htDEof htOvfOvf htOvfEof htDNdB htOvfNdB =>
      and2_elim hDead0 fun hd1 hd2 =>
      and3_elim hd1 fun ht1Nd ht1Ovf ht1Eof =>
      and3_elim hd2 fun ht2Nd ht2Ovf ht2Eof =>
      and3_elim hd3 fun ht3Nd ht3Ovf ht3Eof => ?_
    have hNdSz := eq_mp hNdSz; have hOvfSz := eq_mp hOvfSz; have hEofSz := eq_mp hEofSz
    have hPLt := dec_mp hPLt; have hValLt := dec_mp hValLt; have hCLt := dec_mp hCLt
    have ht1Lt := dec_mp ht1Lt; have ht2Lt := dec_mp ht2Lt; have ht3Lt := dec_mp ht3Lt
    have htDLt := dec_mp htDLt; have htOvfLt := dec_mp htOvfLt; have hPEnd := ne_mp hPEnd
    have hPVal := ne_mp hPVal; have hPC := ne_mp hPC; have hEndVal := ne_mp hEndVal
    have hEndC := ne_mp hEndC; have hValC := ne_mp hValC; have ht1C := ne_mp ht1C
    have ht2C := ne_mp ht2C; have ht21 := ne_mp ht21; have ht3C := ne_mp ht3C
    have ht1P := ne_mp ht1P; have ht1End := ne_mp ht1End; have ht1Val := ne_mp ht1Val
    have ht2P := ne_mp ht2P; have ht2End := ne_mp ht2End; have ht2Val := ne_mp ht2Val
    have ht3P := ne_mp ht3P; have ht3End := ne_mp ht3End; have ht3Val := ne_mp ht3Val
    have htDP := ne_mp htDP; have htDEnd := ne_mp htDEnd; have htDVal := ne_mp htDVal
    have htOvfP := ne_mp htOvfP; have htOvfEnd := ne_mp htOvfEnd; have htOvfVal := ne_mp htOvfVal
    have ht1Nd := not_mp ht1Nd; have ht1Ovf := not_mp ht1Ovf; have ht1Eof := not_mp ht1Eof
    have ht2Nd := not_mp ht2Nd; have ht2Ovf := not_mp ht2Ovf; have ht2Eof := not_mp ht2Eof
    have ht3Nd := not_mp ht3Nd; have ht3Ovf := not_mp ht3Ovf; have ht3Eof := not_mp ht3Eof
    have htDOvf := not_mp htDOvf; have htDEof := not_mp htDEof
    have htOvfOvf := not_mp htOvfOvf; have htOvfEof := not_mp htOvfEof
    have htDNd : tD = sC ∨ (liveIn.getD (st + 5) #[]).getD tD.toNat false = false := by
      rcases Bool.or_eq_true .. |>.mp htDNdB with h | h
      · exact Or.inl (eq_mp h)
      · exact Or.inr (not_mp h)
    have htOvfNd : tOvf = sC ∨ (liveIn.getD (st + 5) #[]).getD tOvf.toNat false = false := by
      rcases Bool.or_eq_true .. |>.mp htOvfNdB with h | h
      · exact Or.inl (eq_mp h)
      · exact Or.inr (not_mp h)
    refine ⟨hPLt, hValLt, hCLt, ht1Lt, hPVal, hPC, ht1P.symm, hValC, ht1Val.symm, ht1C.symm,
      hNdSz, hOvfSz, hEofSz, (fun h => by cases h), fun s hpc hlen hlt => ?_⟩
    dsimp only [ScanU8DecStep]
    cases hld : AVM.memLoad s.mem 1 false (AVM.frameGet s.frame sP) 0xff with
    | none => exact ⟨0, avm_run_trap_0 (avm_step_ld hcode (sc_lt_base hst5) h0 rfl hpc rfl hld)⟩
    | some c =>
      let f1 := AVM.frameSet s.frame sC c; let v1 := evalCmp 2 sh1 c 58
      let f2 := AVM.frameSet f1 t1 v1; let v2 := evalCmp 5 sh2 c 48
      let f3 := AVM.frameSet f2 t2 v2; let v3 := AVM.frameGet f3 a3 &&& AVM.frameGet f3 b3
      let f4 := AVM.frameSet f3 t3 v3; let e0 := fn.entry.toNat
      let s1 : AVM.State := { s with pc := e0 + (st + 1), frame := f1 }
      let s2 : AVM.State := { s with pc := e0 + (st + 2), frame := f2 }
      let s3 : AVM.State := { s with pc := e0 + (st + 3), frame := f3 }
      let s4 : AVM.State := { s with pc := e0 + (st + 4), frame := f4 }
      have hlen1 : f1.length = fn.numSlots.toNat := (frameSet_len ..).trans hlen
      have hlen2 : f2.length = fn.numSlots.toNat := (frameSet_len ..).trans hlen1
      have hlen3 : f3.length = fn.numSlots.toNat := (frameSet_len ..).trans hlen2
      have hlen4 : f4.length = fn.numSlots.toNat := (frameSet_len ..).trans hlen3
      have hs0 : AVM.step P s = .next s1 := avm_step_ld hcode (sc_lt_base hst5) h0 rfl hpc rfl hld
      have hs1 : AVM.step P s1 = .next s2 := avm_step_binI hcode (sc_lt_add hst5) h1 rfl rfl
        (by dsimp only [s1]; rw [frameGet_frameSet_self _ (by rw [hlen]; exact hCLt)])
      have hs2 : AVM.step P s2 = .next s3 := avm_step_binI hcode (sc_lt_add hst5) h2 rfl rfl
        (by dsimp only [s2]
            rw [frameGet_set_ne _ ht1C.symm, frameGet_frameSet_self _ (by rw [hlen]; exact hCLt)])
      have hs3 : AVM.step P s3 = .next s4 := avm_step_bin hcode (sc_lt_add hst5) h3 rfl rfl rfl
      have hf3t1 : AVM.frameGet f3 t1 = v1 := by
        rw [frameGet_set_ne _ ht21.symm, frameGet_frameSet_self _ (hlen1 ▸ ht1Lt)]
      have hf3t2 : AVM.frameGet f3 t2 = v2 := frameGet_frameSet_self _ (hlen2 ▸ ht2Lt)
      have hv3Eq : (v3 != 0) = decide (c - 48 < 10) := by
        dsimp only [v3]; rcases hAndArgs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rw [hf3t1, hf3t2]
        · exact (evalCmp_dig2cmp_and sh1 sh2 c).1
        · exact (evalCmp_dig2cmp_and sh1 sh2 c).2
      have hf4t3 : AVM.frameGet f4 t3 = v3 := frameGet_frameSet_self _ (hlen3 ▸ ht3Lt)
      have hf4C : AVM.frameGet f4 sC = c := by
        rw [frameGet_set_ne _ ht3C.symm, frameGet_set_ne _ ht2C.symm,
          frameGet_set_ne _ ht1C.symm, frameGet_frameSet_self _ (hlen ▸ hCLt)]
      have hpres4 : ∀ u, u ≠ sC.toNat → u ≠ t1.toNat → u ≠ t2.toNat → u ≠ t3.toNat →
          f4.getD u 0 = s.frame.getD u 0 := fun u huC hu1 hu2 hu3 => by
        dsimp only [f4, f3, f2, f1]; rw [frameSet_getD_ne _ _ _ hu3, frameSet_getD_ne _ _ _ hu2,
          frameSet_getD_ne _ _ _ hu1, frameSet_getD_ne _ _ _ huC]
      have hf4P : AVM.frameGet f4 sP = AVM.frameGet s.frame sP := hpres4 _ (slot_toNat_ne_of_ne hPC)
        (slot_toNat_ne_of_ne ht1P.symm) (slot_toNat_ne_of_ne ht2P.symm)
        (slot_toNat_ne_of_ne ht3P.symm)
      have hf4End : AVM.frameGet f4 sEnd = AVM.frameGet s.frame sEnd :=
        hpres4 _ (slot_toNat_ne_of_ne hEndC) (slot_toNat_ne_of_ne ht1End.symm)
          (slot_toNat_ne_of_ne ht2End.symm) (slot_toNat_ne_of_ne ht3End.symm)
      have hf4Val : AVM.frameGet f4 sVal = AVM.frameGet s.frame sVal :=
        hpres4 _ (slot_toNat_ne_of_ne hValC) (slot_toNat_ne_of_ne ht1Val.symm)
          (slot_toNat_ne_of_ne ht2Val.symm) (slot_toNat_ne_of_ne ht3Val.symm)
      have hrun4 : ∀ r, AVM.run P (4 + r) s = AVM.run P r s4 := avm_run_4 hs0 hs1 hs2 hs3
      dsimp only; by_cases hdig : c - 48 < 10
      · rw [ite_eq_left hdig]; have hv3nz : (v3 != 0) = true := hv3Eq ▸ decide_eq_true hdig
        let bt := bodyPc.toNat - e0; let d := c - 48
        let val' := AVM.frameGet s.frame sVal * 10 + d; let vOvf := evalCmp 5 shOvf val' lim
        let fB1 := AVM.frameSet f4 sVal (AVM.frameGet s.frame sVal * 10)
        let fB2 := AVM.frameSet fB1 tD d; let fB3 := AVM.frameSet fB2 sVal val'
        let fB4 := AVM.frameSet fB3 tOvf vOvf
        let sB0 : AVM.State := { s with pc := e0 + bt, frame := f4 }
        let sB1 : AVM.State := { s with pc := e0 + (bt + 1), frame := fB1 }
        let sB2 : AVM.State := { s with pc := e0 + (bt + 2), frame := fB2 }
        let sB3 : AVM.State := { s with pc := e0 + (bt + 3), frame := fB3 }
        let sB4 : AVM.State := { s with pc := e0 + (bt + 4), frame := fB4 }
        have hlenB1 : fB1.length = fn.numSlots.toNat := (frameSet_len ..).trans hlen4
        have hlenB2 : fB2.length = fn.numSlots.toNat := (frameSet_len ..).trans hlenB1
        have hlenB3 : fB3.length = fn.numSlots.toNat := (frameSet_len ..).trans hlenB2
        have hlenB4 : fB4.length = fn.numSlots.toNat := (frameSet_len ..).trans hlenB3
        have hs4 : AVM.step P s4 = .next sB0 := avm_step_jnz hcode (sc_lt_add hst5) h4 rfl
          (by dsimp only [s4]; rw [hf4t3, hv3nz]; exact (Nat.add_sub_of_le hBodyLe).symm)
        have hsb0 : AVM.step P sB0 = .next sB1 := avm_step_binI hcode (sc_lt_base hBt6) hb0 rfl rfl
          (by dsimp only [sB0]; rw [hf4Val, u64_and_allOnes_eq])
        have hsb1 : AVM.step P sB1 = .next sB2 := avm_step_binI hcode (sc_lt_add hBt6) hb1 rfl rfl
          (by dsimp only [sB1]; rw [frameGet_set_ne _ hValC.symm, hf4C, u64_and_allOnes_eq])
        have haddVal : (AVM.frameGet fB2 a1 + AVM.frameGet fB2 b1) &&& 0xffffffffffffffff =
            val' := by
          have hfB2Val : AVM.frameGet fB2 sVal = AVM.frameGet s.frame sVal * 10 := by
            rw [frameGet_set_ne _ htDVal.symm, frameGet_frameSet_self _ (hlen4 ▸ hValLt)]
          have hfB2D : AVM.frameGet fB2 tD = d := frameGet_frameSet_self _ (hlenB1 ▸ htDLt)
          rcases hAddArgs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · rw [hfB2Val, hfB2D, u64_and_allOnes_eq]
          · rw [hfB2Val, hfB2D, UInt64.add_comm, u64_and_allOnes_eq]
        have hsb2 : AVM.step P sB2 = .next sB3 :=
          avm_step_bin hcode (sc_lt_add hBt6) hb2 rfl rfl haddVal
        have hfB3Val : AVM.frameGet fB3 sVal = val' := frameGet_frameSet_self _ (hlenB2 ▸ hValLt)
        have hsb3 : AVM.step P sB3 = .next sB4 := avm_step_binI hcode (sc_lt_add hBt6) hb3 rfl rfl
          (by dsimp only [sB3]; rw [hfB3Val])
        have hrunB4 : ∀ r, AVM.run P (9 + r) s = AVM.run P r sB4 :=
          avm_run_add hrun4 (avm_run_5 hs4 hsb0 hsb1 hsb2 hsb3)
        have hfB4Ovf : AVM.frameGet fB4 tOvf = vOvf :=
          frameGet_frameSet_self _ (by rw [hlenB3]; exact htOvfLt)
        have hfB4Val : AVM.frameGet fB4 sVal = val' :=
          (frameGet_set_ne _ htOvfVal.symm _).trans hfB3Val
        have hpresB4 : ∀ u, u ≠ sVal.toNat → u ≠ sC.toNat → u ≠ t1.toNat → u ≠ t2.toNat →
            u ≠ t3.toNat → u ≠ tD.toNat → u ≠ tOvf.toNat → fB4.getD u 0 = s.frame.getD u 0 :=
          fun u huV huC hu1 hu2 hu3 huD huO => by
            dsimp only [fB4, fB3, fB2, fB1]; rw [frameSet_getD_ne _ _ _ huO,
              frameSet_getD_ne _ _ _ huV, frameSet_getD_ne _ _ _ huD, frameSet_getD_ne _ _ _ huV]
            exact hpres4 u huC hu1 hu2 hu3
        have hfB4P : AVM.frameGet fB4 sP = AVM.frameGet s.frame sP := hpresB4 _
          (slot_toNat_ne_of_ne hPVal) (slot_toNat_ne_of_ne hPC) (slot_toNat_ne_of_ne ht1P.symm)
          (slot_toNat_ne_of_ne ht2P.symm) (slot_toNat_ne_of_ne ht3P.symm)
          (slot_toNat_ne_of_ne htDP.symm) (slot_toNat_ne_of_ne htOvfP.symm)
        have hfB4End : AVM.frameGet fB4 sEnd = AVM.frameGet s.frame sEnd := hpresB4 _
          (slot_toNat_ne_of_ne hEndVal) (slot_toNat_ne_of_ne hEndC)
          (slot_toNat_ne_of_ne ht1End.symm) (slot_toNat_ne_of_ne ht2End.symm)
          (slot_toNat_ne_of_ne ht3End.symm) (slot_toNat_ne_of_ne htDEnd.symm)
          (slot_toNat_ne_of_ne htOvfEnd.symm)
        by_cases hovf : AVM.frameGet s.frame sVal * 10 + (c - 48) < lim
        · rw [ite_eq_left hovf]
          have hvOvfZ : (vOvf != 0) = false := by
            dsimp only [vOvf]; rw [evalCmp5_eq, ite_eq_right (fun h =>
              Nat.not_le_of_lt (UInt64.lt_iff_toNat_lt.mp hovf) (UInt64.le_iff_toNat_le.mp h))]; rfl
          let sB5 : AVM.State := { s with pc := e0 + (bt + 5), frame := fB4 }
          have hsb4 : AVM.step P sB4 = .next sB5 := avm_step_jnz hcode (sc_lt_add hBt6) hb4 rfl
            (by dsimp only [sB4, bt, e0]; rw [hfB4Ovf, hvOvfZ]; rfl)
          let p' := AVM.frameGet s.frame sP + 1; let fB6 := AVM.frameSet fB4 sP p'
          have hltIffNe := u64_lt_add1_iff_ne hlt
          let sEndLoop : AVM.State := { s with
            pc := e0 + (if (p' == AVM.frameGet s.frame sEnd) then bt + 6 else st), frame := fB6 }
          have hsb5 : AVM.step P sB5 = .next sEndLoop := avm_step_incjlt hcode (sc_lt_add hBt6)
            hb5 rfl (congrArg (· + 1) hfB4P) ((frameGet_set_ne fB4 hPEnd.symm p').trans hfB4End)
            (by dsimp only [bt, e0]; by_cases heq : (p' == AVM.frameGet s.frame sEnd) = true
                · rw [ite_eq_right (fun h => by rw [hltIffNe.mp h] at heq; cases heq),
                    ite_eq_left heq]
                · rw [ite_eq_left (hltIffNe.mpr (Bool.eq_false_iff.mpr heq)), ite_eq_right heq,
                    hBackEq])
          refine ⟨11, sEndLoop, Nat.zero_lt_succ 10, avm_run_add hrunB4 (avm_run_2 hsb4 hsb5),
            (by dsimp only [sEndLoop, p', bt, e0]; rw [Bool.true_and]), rfl, rfl, rfl,
            (frameSet_len ..).trans hlenB4, frameGet_frameSet_self _ (hlenB4 ▸ hPLt),
            (frameGet_set_ne _ hPEnd.symm _).trans hfB4End,
            (frameGet_set_ne _ hPVal.symm _).trans hfB4Val, ?_, ?_, ?_⟩
          · intro hCLive
            have hneD : sC ≠ tD := fun heq => by subst heq; rw [htDEof] at hCLive; cases hCLive
            have hneO : sC ≠ tOvf := fun heq => by subst heq; rw [htOvfEof] at hCLive; cases hCLive
            rw [frameGet_set_ne _ hPC.symm, frameGet_set_ne _ hneO,
              frameGet_set_ne _ hValC.symm, frameGet_set_ne _ hneD,
              frameGet_set_ne _ hValC.symm, hf4C]
          · intro hDLive; rw [ht1Eof] at hDLive; cases hDLive
          · intro u _ huP huV huC hu1 huLive
            have hdead3 : ∀ {w : Slot},
                (liveIn.getD (st + 5) #[]).getD w.toNat false = false →
                (liveIn.getD (ovfPc.toNat - fn.entry.toNat) #[]).getD w.toNat false = false →
                (liveIn.getD (bt + 6) #[]).getD w.toNat false = false → u ≠ w.toNat := by
              intro w h1 h2 h3 heq; subst heq; rcases huLive with hl | hl | hl <;>
                first | (rw [h1] at hl; cases hl) | (rw [h2] at hl; cases hl) |
                  (rw [h3] at hl; cases hl)
            have huD : u ≠ tD.toNat := fun heq => by
              subst heq; rcases huLive with hl | hl | hl
              · rcases htDNd with rfl | hd; exact huC rfl; rw [hd] at hl; cases hl
              · rw [htDOvf] at hl; cases hl
              · rw [htDEof] at hl; cases hl
            have huO : u ≠ tOvf.toNat := fun heq => by
              subst heq; rcases huLive with hl | hl | hl
              · rcases htOvfNd with rfl | hd; exact huC rfl; rw [hd] at hl; cases hl
              · rw [htOvfOvf] at hl; cases hl
              · rw [htOvfEof] at hl; cases hl
            rw [frameSet_getD_ne _ _ _ huP]; exact hpresB4 u huV huC hu1
              (hdead3 ht2Nd ht2Ovf ht2Eof) (hdead3 ht3Nd ht3Ovf ht3Eof) huD huO
        · rw [ite_eq_right hovf]
          have hvOvfNz : (vOvf != 0) = true := by
            dsimp only [vOvf]; rw [evalCmp5_eq, ite_eq_left (UInt64.le_iff_toNat_le.mpr
              (Nat.le_of_not_lt fun h => hovf (UInt64.lt_iff_toNat_lt.mpr h)))]; rfl
          let sOvf : AVM.State := { s with pc := e0 + (ovfPc.toNat - e0), frame := fB4 }
          have hsb4 : AVM.step P sB4 = .next sOvf := avm_step_jnz hcode (sc_lt_add hBt6) hb4 rfl
            (by dsimp only [sB4, e0]; rw [hfB4Ovf, hvOvfNz, ite_eq_left rfl]
                exact (Nat.add_sub_of_le hOvfLe).symm)
          refine ⟨10, sOvf, Nat.zero_lt_succ 9, avm_run_add hrunB4 (avm_run_1 hsb4),
            rfl, rfl, rfl, rfl, hlenB4, hfB4P, hfB4Val, ?_,
            (fun hDLive => by rw [ht1Ovf] at hDLive; cases hDLive), ?_⟩
          · intro hCLive
            have hneD : sC ≠ tD := fun heq => by subst heq; rw [htDOvf] at hCLive; cases hCLive
            have hneO : sC ≠ tOvf := fun heq => by subst heq; rw [htOvfOvf] at hCLive; cases hCLive
            rw [frameGet_set_ne _ hneO, frameGet_set_ne _ hValC.symm,
              frameGet_set_ne _ hneD, frameGet_set_ne _ hValC.symm, hf4C]
          · intro u _ _ huV huC hu1 huLive
            exact hpresB4 u huV huC hu1 (fun heq => by rw [heq, ht2Ovf] at huLive; cases huLive)
              (fun heq => by rw [heq, ht3Ovf] at huLive; cases huLive)
              (fun heq => by rw [heq, htDOvf] at huLive; cases huLive)
              (fun heq => by rw [heq, htOvfOvf] at huLive; cases huLive)
      · rw [ite_eq_right hdig]
        have hv3z : (v3 != 0) = false := hv3Eq ▸ decide_eq_false hdig
        let sNd : AVM.State := { s with pc := e0 + (st + 5), frame := f4 }
        have hs4 : AVM.step P s4 = .next sNd := avm_step_jnz hcode (sc_lt_add hst5) h4 rfl
          (by dsimp only [s4, e0]; rw [hf4t3, hv3z]; rfl)
        exact ⟨5, sNd, Nat.zero_lt_succ 4, avm_run_add hrun4 (avm_run_1 hs4), rfl, rfl, rfl, rfl,
          hlen4, hf4P, hf4Val, hf4C, (fun hDLive => by rw [ht1Nd] at hDLive; cases hDLive),
          fun u _ _ _ huC hu1 huLive => hpres4 u huC hu1
            (fun heq => by rw [heq, ht2Nd] at huLive; cases huLive)
            (fun heq => by rw [heq, ht3Nd] at huLive; cases huLive)⟩
private theorem scanU8DecLoopMem64_congr_cd {pEnd lim : UInt64} {m : Mem 64}
    (n : Nat) (p val cA dA cB dB : UInt64) (hPos : 0 < n) (hlt : p < pEnd) :
    scanU8DecLoopMem64 pEnd lim m n p val cA dA =
      scanU8DecLoopMem64 pEnd lim m n p val cB dB := by
  cases n with
  | zero => exact absurd hPos (Nat.lt_irrefl 0)
  | succ k =>
    have hne : (p == pEnd) = false := beq_false_of_ne (fun heq => UInt64.lt_irrefl p (heq ▸ hlt))
    unfold scanU8DecLoopMem64; dsimp only; rw [hne, ite_eq_right Bool.false_ne_true]; rfl
private theorem frameSet_len4 (f : List UInt64) (s1 s2 s3 s4 : Slot) (v1 v2 v3 v4 : UInt64) :
    (AVM.frameSet (AVM.frameSet (AVM.frameSet (AVM.frameSet f s1 v1) s2 v2) s3 v3) s4 v4).length =
      f.length := by
  rw [frameSet_len, frameSet_len, frameSet_len, frameSet_len]
private theorem scanU8Dec_frameAgree4 {ns : Nat} {f0 f1 : List UInt64}
    {sP sVal sC sD : Slot} {pF valF cF dF : UInt64} (hlen0 : f0.length = ns)
    (hsPLt : sP.toNat < ns) (hsValLt : sVal.toNat < ns)
    (hsCLt : sC.toNat < ns) (hsDLt : sD.toNat < ns) {u : Nat}
    (hP : u = sP.toNat → AVM.frameGet f1 sP = pF)
    (hVal : u = sVal.toNat → AVM.frameGet f1 sVal = valF)
    (hC : u = sC.toNat → AVM.frameGet f1 sC = cF) (hD : u = sD.toNat → AVM.frameGet f1 sD = dF)
    (hPres : u ≠ sP.toNat → u ≠ sVal.toNat → u ≠ sC.toNat → u ≠ sD.toNat →
      f1.getD u 0 = f0.getD u 0) :
    (AVM.frameSet (AVM.frameSet (AVM.frameSet (AVM.frameSet f0 sP pF) sVal valF) sC cF)
      sD dF).getD u 0 = f1.getD u 0 := by
  by_cases huD : u = sD.toNat
  · rw [list_getD_eq_frameGet _ sD huD, list_getD_eq_frameGet _ sD huD,
      frameGet_frameSet_self _
        (by rw [frameSet_len, frameSet_len, frameSet_len, hlen0]; exact hsDLt),
      hD huD]
  · rw [frameSet_getD_ne _ _ _ huD]
    by_cases huC : u = sC.toNat
    · rw [list_getD_eq_frameGet _ sC huC, list_getD_eq_frameGet _ sC huC,
        frameGet_frameSet_self _ (by rw [frameSet_len, frameSet_len, hlen0]; exact hsCLt), hC huC]
    · rw [frameSet_getD_ne _ _ _ huC]
      by_cases huV : u = sVal.toNat
      · rw [list_getD_eq_frameGet _ sVal huV, list_getD_eq_frameGet _ sVal huV,
          frameGet_frameSet_self _ (by rw [frameSet_len, hlen0]; exact hsValLt), hVal huV]
      · rw [frameSet_getD_ne _ _ _ huV]
        by_cases huP : u = sP.toNat
        · rw [list_getD_eq_frameGet _ sP huP, list_getD_eq_frameGet _ sP huP,
            frameGet_frameSet_self _ (by rw [hlen0]; exact hsPLt), hP huP]
        · rw [frameSet_getD_ne _ _ _ huP]; exact (hPres huP huV huC huD).symm
private def decExitOff (desc : ScanU8DecDesc) : ScanDecExit → Nat
  | .nonDig => desc.nonDigOff | .ovf => desc.ovfOff | .eof => desc.eofOff
private theorem scanU8Dec_contract_sound {P : Prog} {fn : FnInfo} {liveIn : Array (Array Bool)}
    {desc : ScanU8DecDesc} (hc : ScanU8DecIterContract P fn liveIn desc) :
    ∀ n s, s.pc = fn.entry.toNat + desc.headerOff → s.frame.length = fn.numSlots.toNat →
      (if desc.isRotated then AVM.frameGet s.frame desc.sP < AVM.frameGet s.frame desc.sEnd
       else AVM.frameGet s.frame desc.sP ≤ AVM.frameGet s.frame desc.sEnd) →
      (AVM.frameGet s.frame desc.sEnd).toNat - (AVM.frameGet s.frame desc.sP).toNat = n →
      (execScanU8DecAVM desc fn.entry.toNat s = none → ∃ k, ∀ r, AVM.run P (k + 1 + r) s = .trap) ∧
      (∀ sExec, execScanU8DecAVM desc fn.entry.toNat s = some sExec →
        ∃ k s' exitOff, 0 < k ∧ (∀ r, AVM.run P (k + r) s = AVM.run P r s') ∧
          sExec.pc = fn.entry.toNat + exitOff ∧ s'.pc = sExec.pc ∧ s'.mem = sExec.mem ∧
          s'.stk = sExec.stk ∧ s'.retCount = sExec.retCount ∧
          FrameAgree fn.numSlots.toNat (liveIn.getD exitOff #[]) sExec.frame s'.frame) := by
  obtain ⟨hcPLt, hcValLt, hcCLt, hcDLt, hcPNeVal, hcPNeC, hcPNeD, hcValNeC, hcValNeD, hcCNeD,
    hcNdSz, hcOvfSz, hcEofSz, hcEofStep, hcIter⟩ := hc
  intro n; induction n with
  | zero =>
    intro s hpc hlen hbd hdiff
    have hRotF : desc.isRotated = false := by
      cases hr : desc.isRotated; · rfl
      rw [hr, ite_eq_left rfl] at hbd
      exact absurd (UInt64.lt_iff_toNat_lt.mp hbd) (Nat.not_lt_of_ge (Nat.le_of_sub_eq_zero hdiff))
    rw [hRotF, ite_eq_right Bool.false_ne_true] at hbd; have heq := u64_eq_of_le_sub_zero hbd hdiff
    obtain ⟨k1, s1, hk1Pos, hrun1, hpc1, hmem1, hstk1, hrc1, hf1⟩ := hcEofStep hRotF s hpc hlen heq
    unfold execScanU8DecAVM; dsimp only; rw [hdiff]; dsimp only [scanU8DecLoopMem64]
    refine ⟨(fun h => by cases h), fun sExec hsEq => ?_⟩
    cases Option.some.inj hsEq
    refine ⟨k1, s1, desc.eofOff, hk1Pos, hrun1, rfl, hpc1, hmem1, hstk1, hrc1,
      (frameSet_len4 ..).trans hlen, by rw [hf1, hlen], hcEofSz, fun u _ _ =>
        scanU8Dec_frameAgree4 hlen hcPLt hcValLt hcCLt hcDLt
          (fun _ => by rw [hf1]) (fun _ => by rw [hf1]) (fun _ => by rw [hf1])
          (fun _ => by rw [hf1]) (fun _ _ _ _ => by rw [hf1])⟩
  | succ m ih =>
    intro s hpc hlen hbd hdiff
    have hle : AVM.frameGet s.frame desc.sP ≤ AVM.frameGet s.frame desc.sEnd := by
      cases hr : desc.isRotated <;> rw [hr] at hbd
      · rw [ite_eq_right Bool.false_ne_true] at hbd; exact hbd
      · rw [ite_eq_left rfl] at hbd; exact UInt64.le_of_lt hbd
    have hlt := u64_lt_of_le_sub_succ hle hdiff
    have hneB : (AVM.frameGet s.frame desc.sP == AVM.frameGet s.frame desc.sEnd) = false :=
      beq_false_of_ne (fun heq => UInt64.lt_irrefl _ (heq ▸ hlt))
    have h1 := hcIter s hpc hlen hlt; dsimp only [ScanU8DecStep] at h1
    unfold execScanU8DecAVM; dsimp only; rw [hdiff]; dsimp only [scanU8DecLoopMem64]
    rw [hneB, ite_eq_right Bool.false_ne_true]
    cases hld : AVM.memLoad s.mem 1 false (AVM.frameGet s.frame desc.sP) 0xff with
    | none => rw [hld] at h1; exact ⟨fun _ => h1, fun _ h => by cases h⟩
    | some c =>
      rw [hld] at h1; dsimp only at h1 ⊢; by_cases hdig : c - 48 < 10
      · rw [ite_eq_left hdig] at h1 ⊢
        by_cases hovf : AVM.frameGet s.frame desc.sVal * 10 + (c - 48) < desc.lim
        · rw [ite_eq_left hovf] at h1 ⊢
          obtain ⟨k1, s1, hk1Pos, hrun1, hpc1, hmem1, hstk1, hrc1, hlen1,
            hP1, hEnd1, hVal1, hC1, hD1, hLive1⟩ := h1
          cases m with
          | zero =>
            have heqEnd := u64_add1_eq_of_sub_one hlt hdiff; dsimp only [scanU8DecLoopMem64]
            refine ⟨(fun h => by cases h), fun sExec hsEq => ?_⟩
            cases Option.some.inj hsEq
            cases hRot : desc.isRotated with
            | true =>
              rw [hRot, heqEnd, beq_self_eq_true, Bool.true_and, ite_eq_left rfl] at hpc1
              refine ⟨k1, s1, desc.eofOff, hk1Pos, hrun1, rfl, hpc1, hmem1, hstk1, hrc1,
                (frameSet_len4 ..).trans hlen, hlen1, hcEofSz, fun u huLt huLive =>
                  scanU8Dec_frameAgree4 hlen hcPLt hcValLt hcCLt hcDLt
                    (fun _ => hP1) (fun _ => hVal1) (fun huC => hC1 (huC ▸ huLive))
                    (fun huD => hD1 (huD ▸ huLive))
                    (fun huP huV huC huD => hLive1 u huLt huP huV huC huD (Or.inr (Or.inr huLive)))⟩
            | false =>
              rw [hRot, Bool.false_and, ite_eq_right Bool.false_ne_true] at hpc1
              obtain ⟨k2, s2, hk2Pos, hrun2, hpc2, hmem2, hstk2, hrc2, hf2⟩ :=
                hcEofStep hRot s1 hpc1 hlen1 (by rw [hP1, hEnd1, heqEnd])
              refine ⟨k1 + k2, s2, desc.eofOff, Nat.add_pos_left hk1Pos k2,
                avm_run_add hrun1 hrun2, rfl, hpc2,
                hmem2.trans hmem1, hstk2.trans hstk1, hrc2.trans hrc1,
                (frameSet_len4 ..).trans hlen, by rw [hf2, hlen1], hcEofSz,
                fun u huLt huLive =>
                  scanU8Dec_frameAgree4 hlen hcPLt hcValLt hcCLt hcDLt
                    (fun _ => by rw [hf2, hP1]) (fun _ => by rw [hf2, hVal1])
                    (fun huC => by rw [hf2]; exact hC1 (huC ▸ huLive))
                    (fun huD => by rw [hf2]; exact hD1 (huD ▸ huLive))
                    (fun huP huV huC huD => by
                      rw [hf2]; exact hLive1 u huLt huP huV huC huD (Or.inr (Or.inr huLive)))⟩
          | succ m' =>
            have hlt1 := u64_add1_lt_of_sub_succ hlt hdiff
            have hne1B :
                (AVM.frameGet s.frame desc.sP + 1 == AVM.frameGet s.frame desc.sEnd) = false :=
              beq_false_of_ne (fun heq => UInt64.lt_irrefl _ (heq ▸ hlt1))
            rw [hne1B, Bool.and_false, ite_eq_right Bool.false_ne_true] at hpc1
            have hbd1 : (if desc.isRotated then
                AVM.frameGet s1.frame desc.sP < AVM.frameGet s1.frame desc.sEnd
              else AVM.frameGet s1.frame desc.sP ≤ AVM.frameGet s1.frame desc.sEnd) := by
              rw [hP1, hEnd1]; cases desc.isRotated; exact UInt64.le_of_lt hlt1; exact hlt1
            have hdiff1 : (AVM.frameGet s1.frame desc.sEnd).toNat -
                (AVM.frameGet s1.frame desc.sP).toNat = m' + 1 := by
              rw [hEnd1, hP1]; exact u64_sub_add1_eq hlt hdiff
            obtain ⟨ihNone, ihSome⟩ := ih s1 hpc1 hlen1 hbd1 hdiff1
            have hloopEq :
                scanU8DecLoopMem64 (AVM.frameGet s.frame desc.sEnd) desc.lim s.mem (m' + 1)
                  (AVM.frameGet s.frame desc.sP + 1)
                  (AVM.frameGet s.frame desc.sVal * 10 + (c - 48)) c (c - 48) =
                scanU8DecLoopMem64 (AVM.frameGet s1.frame desc.sEnd) desc.lim s1.mem (m' + 1)
                  (AVM.frameGet s1.frame desc.sP) (AVM.frameGet s1.frame desc.sVal)
                  (AVM.frameGet s1.frame desc.sC) (AVM.frameGet s1.frame desc.sD) := by
              rw [hEnd1, hmem1, hP1, hVal1]
              exact scanU8DecLoopMem64_congr_cd (m' + 1) _ _ _ _ _ _ (Nat.succ_pos m') hlt1
            rw [hloopEq]; refine ⟨fun hnone => ?_, fun sExec hexec => ?_⟩
            · have hnone1 : execScanU8DecAVM desc fn.entry.toNat s1 = none := by
                unfold execScanU8DecAVM; dsimp only; rw [hdiff1]
                cases htl : scanU8DecLoopMem64 (AVM.frameGet s1.frame desc.sEnd) desc.lim s1.mem
                    (m' + 1) (AVM.frameGet s1.frame desc.sP) (AVM.frameGet s1.frame desc.sVal)
                    (AVM.frameGet s1.frame desc.sC) (AVM.frameGet s1.frame desc.sD) with
                | none => rfl
                | some _ => rw [htl] at hnone; cases hnone
              obtain ⟨k2, hk2⟩ := ihNone hnone1; exact ⟨k1 + k2, avm_run_trap_add hrun1 hk2⟩
            · cases htl : scanU8DecLoopMem64 (AVM.frameGet s1.frame desc.sEnd) desc.lim s1.mem
                  (m' + 1) (AVM.frameGet s1.frame desc.sP) (AVM.frameGet s1.frame desc.sVal)
                  (AVM.frameGet s1.frame desc.sC) (AVM.frameGet s1.frame desc.sD) with
              | none => rw [htl] at hexec; cases hexec
              | some p2 =>
                obtain ⟨ex, pF, valF, cF, dF⟩ := p2; rw [htl] at hexec; cases Option.some.inj hexec
                let nextOff := decExitOff desc ex
                let sExec1 : AVM.State := { s1 with
                  pc := fn.entry.toNat + nextOff
                  frame := AVM.frameSet (AVM.frameSet (AVM.frameSet (AVM.frameSet s1.frame
                    desc.sP pF) desc.sVal valF) desc.sC cF) desc.sD dF }
                have hexec1 : execScanU8DecAVM desc fn.entry.toNat s1 = some sExec1 := by
                  unfold execScanU8DecAVM; dsimp only; rw [hdiff1, htl]
                  dsimp only [sExec1, nextOff, decExitOff]; cases ex <;> rfl
                obtain ⟨k2, s', exitOff, hk2Pos, hrun2, hpcE1, hpc2, hmem2, hstk2, hrc2, hag2⟩ :=
                  ihSome sExec1 hexec1
                have hexitEq : exitOff = nextOff := (Nat.add_left_cancel hpcE1).symm; subst hexitEq
                have hpcMatch : fn.entry.toNat +
                    (match (generalizing := false) ex with
                     | .nonDig => desc.nonDigOff | .ovf => desc.ovfOff | .eof => desc.eofOff) =
                    fn.entry.toNat + nextOff := by cases ex <;> rfl
                refine ⟨k1 + k2, s', nextOff, Nat.add_pos_left hk1Pos k2,
                  avm_run_add hrun1 hrun2, hpcMatch, hpc2.trans hpcMatch.symm,
                  hmem2.trans hmem1, hstk2.trans hstk1, hrc2.trans hrc1,
                  (frameSet_len4 ..).trans hlen, hag2.2.1, hag2.2.2.1, fun u huLt huLive => ?_⟩
                rw [← hag2.2.2.2 u huLt huLive]; dsimp only [sExec1]
                exact scanU8Dec_frameAgree4 hlen hcPLt hcValLt hcCLt hcDLt
                  (fun _ => by
                    rw [frameGet_set_ne _ hcPNeD, frameGet_set_ne _ hcPNeC,
                      frameGet_set_ne _ hcPNeVal,
                      frameGet_frameSet_self _ (by rw [hlen1]; exact hcPLt)])
                  (fun _ => by
                    rw [frameGet_set_ne _ hcValNeD, frameGet_set_ne _ hcValNeC,
                      frameGet_frameSet_self _ (by rw [frameSet_len, hlen1]; exact hcValLt)])
                  (fun _ => by
                    rw [frameGet_set_ne _ hcCNeD,
                      frameGet_frameSet_self _
                        (by rw [frameSet_len, frameSet_len, hlen1]; exact hcCLt)])
                  (fun _ => frameGet_frameSet_self _
                    (by rw [frameSet_len, frameSet_len, frameSet_len, hlen1]; exact hcDLt))
                  (fun huP huV huC huD => by
                    rw [frameSet_getD_ne _ _ _ huD, frameSet_getD_ne _ _ _ huC,
                      frameSet_getD_ne _ _ _ huV, frameSet_getD_ne _ _ _ huP]
                    exact hLive1 u huLt huP huV huC huD (by
                      dsimp only [nextOff, decExitOff] at huLive
                      cases ex; exact Or.inl huLive; exact Or.inr (Or.inl huLive)
                      exact Or.inr (Or.inr huLive)))
        · rw [ite_eq_right hovf] at h1 ⊢
          obtain ⟨k1, s1, hk1Pos, hrun1, hpc1, hmem1, hstk1, hrc1, hlen1,
            hP1, hVal1, hC1, hD1, hLive1⟩ := h1
          refine ⟨(fun h => by cases h), fun sExec hsEq => ?_⟩
          cases Option.some.inj hsEq
          refine ⟨k1, s1, desc.ovfOff, hk1Pos, hrun1, rfl, hpc1, hmem1, hstk1, hrc1,
            (frameSet_len4 ..).trans hlen, hlen1, hcOvfSz, fun u huLt huLive =>
              scanU8Dec_frameAgree4 hlen hcPLt hcValLt hcCLt hcDLt
                (fun _ => hP1) (fun _ => hVal1) (fun huC => hC1 (huC ▸ huLive))
                (fun huD => hD1 (huD ▸ huLive))
                (fun huP huV huC huD => hLive1 u huLt huP huV huC huD huLive)⟩
      · rw [ite_eq_right hdig] at h1 ⊢
        obtain ⟨k1, s1, hk1Pos, hrun1, hpc1, hmem1, hstk1, hrc1, hlen1,
          hP1, hVal1, hC1, hD1, hLive1⟩ := h1
        refine ⟨(fun h => by cases h), fun sExec hsEq => ?_⟩
        cases Option.some.inj hsEq
        refine ⟨k1, s1, desc.nonDigOff, hk1Pos, hrun1, rfl, hpc1, hmem1, hstk1, hrc1,
          (frameSet_len4 ..).trans hlen, hlen1, hcNdSz, fun u huLt huLive =>
            scanU8Dec_frameAgree4 hlen hcPLt hcValLt hcCLt hcDLt
              (fun _ => hP1) (fun _ => hVal1) (fun _ => hC1) (fun huD => hD1 (huD ▸ huLive))
              (fun huP huV huC huD => hLive1 u huLt huP huV huC huD huLive)⟩
private theorem checkScanU8DecAt_top_unpack {fn : FnInfo} {slice : Array Instr}
    {liveIn : Array (Array Bool)} {st : Nat} {desc : ScanU8DecDesc}
    (h : checkScanU8DecAt.match_1 (fun _ _ => Option ScanU8DecDesc) slice[st]? slice[st + 1]?
      (fun a0 b0 eofPc _ sP =>
        if fn.entry.toNat ≤ eofPc.toNat then
          match matchCommArg? a0 b0 sP with
          | some sEnd =>
            checkScanU8DecBody fn slice liveIn st (st + 1)
              (some (sEnd, eofPc.toNat - fn.entry.toNat))
          | none => none
        else none) (fun _ _ => none) = some desc) :
    ∃ a0 b0 eofPc sC0 sP0 sEnd0,
      slice[st]? = some (.jeq a0 b0 eofPc) ∧ slice[st + 1]? = some (.ld1 sC0 sP0 255) ∧
      fn.entry.toNat ≤ eofPc.toNat ∧ matchCommArg? a0 b0 sP0 = some sEnd0 ∧
      checkScanU8DecBody fn slice liveIn st (st + 1)
        (some (sEnd0, eofPc.toNat - fn.entry.toNat)) = some desc := by
  unfold checkScanU8DecAt.match_1 at h; dsimp only at h
  refine sp_jeq h fun a0 b0 eofPc h0 h => sp_ld1 h fun sC0 sP0 _ h1 h =>
    dite_ndrec_cps h fun hm0 h => ?_
  have h1 := hm0 ▸ h1; obtain ⟨heLe, h⟩ := km_prop_ite h
  rcases hm : matchCommArg? a0 b0 sP0 with _ | sEnd0
  · rw [hm] at h; cases h
  · rw [hm] at h; exact ⟨a0, b0, eofPc, sC0, sP0, sEnd0, h0, h1, heLe, hm, h⟩
/-- End-to-end bytecode soundness for `scanU8ParseDec` (`checkScanU8DecAt_sound`, `<= std3`). -/
public theorem checkScanU8DecAt_sound {P : Prog} {fn : FnInfo} {slice : Array Instr}
    {liveIn : Array (Array Bool)} {st : Nat} {desc : ScanU8DecDesc} {s : AVM.State}
    (hwf : Prog.wf P = true) (hfn : fn ∈ P.fns.toList) (hslice : slice = extractSlice P.code fn)
    (hchk : checkScanU8DecAt fn slice liveIn st = some desc)
    (hpc : s.pc = fn.entry.toNat + desc.headerOff) (hlen : s.frame.length = fn.numSlots.toNat)
    (hbd : if desc.isRotated then AVM.frameGet s.frame desc.sP < AVM.frameGet s.frame desc.sEnd
           else AVM.frameGet s.frame desc.sP ≤ AVM.frameGet s.frame desc.sEnd) :
    (execScanU8DecAVM desc fn.entry.toNat s = none → ∃ k, ∀ r, AVM.run P (k + 1 + r) s = .trap) ∧
    (∀ sExec, execScanU8DecAVM desc fn.entry.toNat s = some sExec →
      ∃ k s' exitOff, 0 < k ∧ (∀ r, AVM.run P (k + r) s = AVM.run P r s') ∧
        sExec.pc = fn.entry.toNat + exitOff ∧ s'.pc = sExec.pc ∧ s'.mem = sExec.mem ∧
        s'.stk = sExec.stk ∧ s'.retCount = sExec.retCount ∧
        FrameAgree fn.numSlots.toNat (liveIn.getD exitOff #[]) sExec.frame s'.frame) := by
  have hcode : ∀ k, k < slice.size → P.code[fn.entry.toNat + k]? = slice[k]? :=
    hslice ▸ prog_code_eq_extractSlice_scan hwf hfn
  unfold checkScanU8DecAt at hchk
  cases h1 : checkScanU8DecBody fn slice liveIn st st none with
  | some d =>
    rw [h1] at hchk; injection hchk with hchk; subst hchk
    exact scanU8Dec_contract_sound (checkScanU8DecBody_contract hcode rfl h1) _ s hpc hlen hbd rfl
  | none =>
    rw [h1] at hchk
    cases h2 : checkScanU8Dec2CmpAt fn slice liveIn st with
    | some d =>
      rw [h2] at hchk; injection hchk with hchk; subst hchk
      exact scanU8Dec_contract_sound (checkScanU8Dec2CmpAt_contract hcode h2) _ s hpc hlen hbd rfl
    | none =>
      rw [h2] at hchk
      obtain ⟨a0, b0, eofPc, sC0, sP0, sEnd0, hst0, hst1, heLe, hmEnd, hchk⟩ :=
        checkScanU8DecAt_top_unpack hchk
      have hspEq : desc.sP = sP0 :=
        checkScanU8DecBody_unpack hchk fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
          h0 _ _ _ _ _ _ _ _ _ _ _ _ hd => by subst hd; rw [hst1] at h0; cases h0; rfl
      have hstLt : st < slice.size :=
        Nat.lt_of_not_ge fun hge => by rw [Array.getElem?_eq_none hge] at hst0; cases hst0
      exact scanU8Dec_contract_sound
        (checkScanU8DecBody_contract (topEof? := some (sEnd0, eofPc.toNat - fn.entry.toNat))
          hcode ⟨rfl, hstLt, a0, b0, eofPc, hst0, heLe, rfl, hspEq ▸ hmEnd⟩ hchk)
        _ s hpc hlen hbd rfl
public theorem scanU8Dec_concrete_equiv {P : Prog} {fn : FnInfo} {slice : Array Instr}
    {liveIn : Array (Array Bool)} {st : Nat} {desc : ScanU8DecDesc}
    {s sExec : AVM.State} {mem : ByteArray}
    (hwf : Prog.wf P = true) (hfn : fn ∈ P.fns.toList) (hslice : slice = extractSlice P.code fn)
    (hchk : checkScanU8DecAt fn slice liveIn st = some desc)
    (hpc : s.pc = fn.entry.toNat + desc.headerOff) (hlen : s.frame.length = fn.numSlots.toNat)
    (href : MemRefines mem s.mem) (hexec : execScanU8DecAVM desc fn.entry.toNat s = some sExec)
    (hbds : checkScanU8DecBounds desc.isRotated (AVM.frameGet s.frame desc.sP)
      (AVM.frameGet s.frame desc.sEnd) mem = true) :
    ∃ k s' exitOff, 0 < k ∧ (∀ r, AVM.run P (k + r) s = AVM.run P r s') ∧
      execScanU8DecFrame desc s.frame mem = some (exitOff, sExec.frame) ∧
      s'.pc = fn.entry.toNat + exitOff ∧ s'.mem = s.mem ∧
      s'.stk = s.stk ∧ s'.retCount = s.retCount ∧
      FrameAgree fn.numSlots.toNat (liveIn.getD exitOff #[]) sExec.frame s'.frame := by
  have hbd : if desc.isRotated then AVM.frameGet s.frame desc.sP < AVM.frameGet s.frame desc.sEnd
      else AVM.frameGet s.frame desc.sP ≤ AVM.frameGet s.frame desc.sEnd := by
    by_cases hsz : mem.size < USize.size
    · simp only [checkScanU8DecBounds, hsz, ↓reduceDIte, Bool.and_eq_true] at hbds
      cases hr : desc.isRotated <;>
        simp only [hr, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at hbds ⊢ <;> exact hbds.1
    · simp [checkScanU8DecBounds, hsz] at hbds
  obtain ⟨k, s', exitOff, hkPos, hrun, hpcE, hpc', hmem', hstk', hrc', hag⟩ :=
    (checkScanU8DecAt_sound hwf hfn hslice hchk hpc hlen hbd).2 sExec hexec
  obtain ⟨nextOff, hfr, hpcF⟩ := execScanU8DecFrame_refines_AVM href hexec hbds
  have hoffEq : nextOff = exitOff := Nat.add_left_cancel (hpcF.symm.trans hpcE); subst hoffEq
  obtain ⟨_, _, _, _, _, _, hsEq⟩ := scanU8ParseDec_refines_execAVM href hexec hbds
  exact ⟨k, s', nextOff, hkPos, hrun, hfr, hpc'.trans hpcE, by rw [hmem', hsEq],
    by rw [hstk', hsEq], by rw [hrc', hsEq], hag⟩
/-! ## 6. Shared `LocalSteps` Helpers & `checkScanU8WsRotAt_sound` (`ScanKernel v2`) -/
private theorem u64_ws2cmp_iff (c : UInt64) : ((c < 14 ∧ 9 ≤ c) ∨ c = 32) ↔ isAsciiWs c = true := by
  unfold isAsciiWs; simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq]
  have h : (c < 14 ∧ 9 ≤ c) ↔ c - 9 < 5 := by
    rw [UInt64.lt_iff_toNat_lt, UInt64.le_iff_toNat_le]
    exact u64_sub_lt_iff_range (lo := 9) (w := 5) (by decide)
  exact ⟨fun | .inl hp => .inr (h.mp hp) | .inr rfl => .inl rfl,
         fun | .inl rfl => .inr rfl | .inr hp => .inl (h.mpr hp)⟩
private theorem vmEvalCmp_ws2cmp (sh1 sh2 sh4 : UInt8) (c : UInt64) :
    let v1 := VM.vmEvalCmp 2 sh1 c 14; let v2 := VM.vmEvalCmp 5 sh2 c 9
    let v4 := VM.vmEvalCmp 0 sh4 c 32
    (((v1 &&& v2) ||| v4) != 0) = isAsciiWs c ∧ (((v2 &&& v1) ||| v4) != 0) = isAsciiWs c ∧
    ((v4 ||| (v1 &&& v2)) != 0) = isAsciiWs c ∧ ((v4 ||| (v2 &&& v1)) != 0) = isAsciiWs c := by
  have h1 : VM.vmEvalCmp 2 sh1 c 14 = if c < 14 then 1 else 0 := by
    rw [VM.vmEvalCmp_eq]; exact evalCmp2_eq sh1 c 14
  have h2 : VM.vmEvalCmp 5 sh2 c 9 = if 9 ≤ c then 1 else 0 := by
    rw [VM.vmEvalCmp_eq]; exact evalCmp5_eq sh2 c 9
  have h4 : VM.vmEvalCmp 0 sh4 c 32 = if c = 32 then 1 else 0 := by
    rw [VM.vmEvalCmp_eq, evalCmp0_eq]; by_cases h : c = 32 <;> simp [h]
  have hiff := u64_ws2cmp_iff c; dsimp only; rw [h1, h2, h4]
  by_cases hws : isAsciiWs c = true
  · rw [hws]; rcases hiff.mpr hws with ⟨ha, hb⟩ | rfl
    · rw [ite_eq_left ha, ite_eq_left hb]; by_cases hc : c = 32 <;> simp [hc]
    · simp
  · have hwsF : isAsciiWs c = false := Bool.eq_false_iff.mpr hws
    have hn : ¬ ((c < 14 ∧ 9 ≤ c) ∨ c = 32) := fun h => hws (hiff.mp h)
    by_cases hc : c = 32; · exact False.elim (hn (Or.inr hc))
    by_cases ha : c < 14 <;> by_cases hb : 9 ≤ c
    · exact False.elim (hn (Or.inl ⟨ha, hb⟩))
    all_goals simp [hc, ha, hb, hwsF]
public theorem sc_vmEvalCmp_eq0 (sh : UInt8) (a b : UInt64) :
    VM.vmEvalCmp 0 sh a b = if a == b then 1 else 0 := by
  rw [VM.vmEvalCmp_eq]; exact evalCmp0_eq sh a b
private abbrev sc_and255_ld1 := @ld1_and_255
private abbrev sc_and32_ld4 := @ld4_and_u32Max
private theorem sc_shl0_u32_ld4 {mem : ByteArray} {off : USize}
    (h : off.toNat + 3 < mem.size) (hsz : mem.size < USize.size) :
    (ld4 mem off h hsz <<< (0 : UInt8).toUInt64) &&& 0xffffffff = ld4 mem off h hsz := by
  rw [show (0 : UInt8).toUInt64 = 0 from rfl, UInt64.shiftLeft_zero]; exact ld4_and_u32Max h hsz
private abbrev sc_step_ld1 := @kp_step_ld1
public theorem sc_step_ld4x {P : Prog} {fn : FnInfo} {slice : Array Instr} {off : Nat}
    {pc : USize} {hi mem : ByteArray} {d b i : Slot}
    (hwf : Prog.wf P = true) (hcode : SliceCode P fn slice)
    (hins : slice[off]? = some (.ld4x d b i 0 0xffffffff))
    (hpc : pc.toNat = fn.entry.toNat + off) (hnext : off + 1 < slice.size)
    (hsz : mem.size < USize.size) (hhi : hi.size < USize.size)
    (hd : Frame.SlotOk hi d) (hb : Frame.SlotOk hi b) (hiOk : Frame.SlotOk hi i)
    (hfit : (scanU32Addr (getSlotD hi b) (getSlotD hi i)).toUSize.toNat + 3 < mem.size) :
    LocalSteps P pc hi mem (pc + 1)
      (Frame.set hi d (ld4 mem (scanU32Addr (getSlotD hi b) (getSlotD hi i)).toUSize hfit hsz)
        hd hhi) mem ∧ (pc + 1).toNat = fn.entry.toNat + (off + 1) :=
  kp_step_ld4x0 hwf hcode hins hpc hnext hsz hhi hd hb hiOk hfit
private abbrev sc_step_cmpI := @kp_step_cmpI
public abbrev sc_step_shlI := @kp_step_shlI
private abbrev sc_step_jnz := @kp_step_jnz
public abbrev sc_step_jeq := @kp_step_jeq
public abbrev sc_step_jult := @kp_step_jult
public abbrev sc_step_jmp := @kp_step_jmp
private abbrev sc_step_incjlt := @kp_step_incjlt
public abbrev sc_frameLiveAgree_of_getSlotD := @frameLiveAgree_of_getSlotD
private theorem sc_step_cmp0 {P : Prog} {fn : FnInfo} {slice : Array Instr}
    {off : Nat} {d a b : Slot} {sh : UInt8} {pc : USize} {hi mem : ByteArray}
    (hwf : Prog.wf P = true) (hcode : SkCode P fn slice)
    (hins : slice[off]? = some (.cmp 0 d a b sh)) (hpc : pc.toNat = fn.entry.toNat + off)
    (hnext : off + 1 < slice.size) (hsz : mem.size < USize.size) (hhi : hi.size < USize.size)
    (hd : Frame.SlotOk hi d) (ha : Frame.SlotOk hi a) (hb : Frame.SlotOk hi b) :
    LocalSteps P pc hi mem (pc + 1)
      (Frame.set hi d (if getSlotD hi a == getSlotD hi b then 1 else 0) hd hhi) mem ∧
      (pc + 1).toNat = fn.entry.toNat + (off + 1) :=
  kp_step_seq hwf hcode hins hpc hnext hsz hhi rfl ⟨hd, ha, hb⟩
    (by dsimp only [vmStep0, VM.stepSafeAux]
        rw [← getSlotD_eq ha hhi, ← getSlotD_eq hb hhi, sc_vmEvalCmp_eq0])
private theorem sc_step_and {P : Prog} {fn : FnInfo} {slice : Array Instr}
    {off : Nat} {d a b : Slot} {pc : USize} {hi mem : ByteArray}
    (hwf : Prog.wf P = true) (hcode : SkCode P fn slice) (hins : slice[off]? = some (.and d a b))
    (hpc : pc.toNat = fn.entry.toNat + off) (hnext : off + 1 < slice.size)
    (hsz : mem.size < USize.size) (hhi : hi.size < USize.size)
    (hd : Frame.SlotOk hi d) (ha : Frame.SlotOk hi a) (hb : Frame.SlotOk hi b) :
    LocalSteps P pc hi mem (pc + 1) (Frame.set hi d (getSlotD hi a &&& getSlotD hi b) hd hhi) mem ∧
      (pc + 1).toNat = fn.entry.toNat + (off + 1) :=
  kp_step_seq hwf hcode hins hpc hnext hsz hhi rfl ⟨hd, ha, hb⟩
    (by dsimp only [vmStep0, VM.stepSafeAux]; rw [← getSlotD_eq ha hhi, ← getSlotD_eq hb hhi])
private theorem sc_step_or {P : Prog} {fn : FnInfo} {slice : Array Instr}
    {off : Nat} {d a b : Slot} {pc : USize} {hi mem : ByteArray}
    (hwf : Prog.wf P = true) (hcode : SkCode P fn slice) (hins : slice[off]? = some (.or d a b))
    (hpc : pc.toNat = fn.entry.toNat + off) (hnext : off + 1 < slice.size)
    (hsz : mem.size < USize.size) (hhi : hi.size < USize.size)
    (hd : Frame.SlotOk hi d) (ha : Frame.SlotOk hi a) (hb : Frame.SlotOk hi b) :
    LocalSteps P pc hi mem (pc + 1) (Frame.set hi d (getSlotD hi a ||| getSlotD hi b) hd hhi) mem ∧
      (pc + 1).toNat = fn.entry.toNat + (off + 1) :=
  kp_step_seq hwf hcode hins hpc hnext hsz hhi rfl ⟨hd, ha, hb⟩
    (by dsimp only [vmStep0, VM.stepSafeAux]; rw [← getSlotD_eq ha hhi, ← getSlotD_eq hb hhi])
public theorem sc_step_addI1 {P : Prog} {fn : FnInfo} {slice : Array Instr}
    {off : Nat} {d a : Slot} {mask : UInt64} {pc : USize} {hi mem : ByteArray}
    (hwf : Prog.wf P = true) (hcode : SkCode P fn slice)
    (hins : slice[off]? = some (.addI d a 1 mask)) (hpc : pc.toNat = fn.entry.toNat + off)
    (hnext : off + 1 < slice.size) (hsz : mem.size < USize.size) (hhi : hi.size < USize.size)
    (hd : Frame.SlotOk hi d) (ha : Frame.SlotOk hi a) :
    LocalSteps P pc hi mem (pc + 1) (Frame.set hi d ((getSlotD hi a + 1) &&& mask) hd hhi) mem ∧
      (pc + 1).toNat = fn.entry.toNat + (off + 1) :=
  kp_step_addI hwf hcode hins hpc hnext hsz hhi hd ha
private theorem scanU8SkipWsCore_step_ws {pEnd : UInt64} {mem : ByteArray}
    {hsz : mem.size < USize.size} {hend : pEnd.toNat ≤ mem.size} {p lastC lastP1 : UInt64}
    (hlt : p < pEnd) (hws : isAsciiWs (ld1 mem p.toUSize (scanU8_ptr_lt hsz hlt hend)) = true) :
    let c := ld1 mem p.toUSize (scanU8_ptr_lt hsz hlt hend)
    scanU8SkipWsCore pEnd mem hsz hend p lastC lastP1 =
      scanU8SkipWsCore pEnd mem hsz hend (p + 1) c (p + 1) := by
  dsimp only; conv => lhs; rw [scanU8SkipWsCore_eq_unfold]
  simp only [hlt, ↓reduceDIte, hws, ↓reduceIte]
private theorem scanU8SkipWsCore_step_stop {pEnd : UInt64} {mem : ByteArray}
    {hsz : mem.size < USize.size} {hend : pEnd.toNat ≤ mem.size} {p lastC lastP1 : UInt64}
    (hlt : p < pEnd) (hws : isAsciiWs (ld1 mem p.toUSize (scanU8_ptr_lt hsz hlt hend)) = false) :
    let c := ld1 mem p.toUSize (scanU8_ptr_lt hsz hlt hend)
    scanU8SkipWsCore pEnd mem hsz hend p lastC lastP1 = (false, p, c, p + 1) := by
  dsimp only; conv => lhs; rw [scanU8SkipWsCore_eq_unfold]
  simp only [hlt, ↓reduceDIte, hws, Bool.false_eq_true, ↓reduceIte]
private theorem scanU8SkipWsCore_done {pEnd : UInt64} {mem : ByteArray}
    {hsz : mem.size < USize.size} {hend : pEnd.toNat ≤ mem.size}
    {p lastC lastP1 : UInt64} (hnlt : ¬ (p < pEnd)) :
    scanU8SkipWsCore pEnd mem hsz hend p lastC lastP1 = (true, p, lastC, lastP1) := by
  conv => lhs; rw [scanU8SkipWsCore_eq_unfold]; simp only [hnlt, ↓reduceDIte]
private theorem scanU8SkipWsCore_congr_init {pEnd : UInt64} {mem : ByteArray}
    {hsz : mem.size < USize.size} {hend : pEnd.toNat ≤ mem.size}
    {p c1 p1 c2 p2 : UInt64} (hlt : p < pEnd) :
    scanU8SkipWsCore pEnd mem hsz hend p c1 p1 = scanU8SkipWsCore pEnd mem hsz hend p c2 p2 := by
  conv => lhs; rw [scanU8SkipWsCore_eq_unfold]
  conv => rhs; rw [scanU8SkipWsCore_eq_unfold]
  simp only [hlt, ↓reduceDIte]
private theorem sc_set_opaque {hi0 hi : ByteArray} {ns : Nat} {s : Slot} {v : UInt64}
    (hsz : hi0.size = hi.size) (hhi : hi.size < USize.size) (hns : ns * 8 ≤ hi.size)
    (hs : Frame.SlotOk hi0 s) :
    ∃ hi', hi' = Frame.set hi0 s v hs (hsz ▸ hhi) ∧ hi'.size = hi.size ∧
      hi'.size < USize.size ∧ ns * 8 ≤ hi'.size ∧
      ∀ t, getSlotD hi' t = if t = s then v else getSlotD hi0 t := by
  obtain ⟨hi', h1, h2, h3⟩ := setSlot_opaque (v := v) hs (hsz ▸ hhi)
  exact ⟨hi', h1, h2.trans hsz, (h2.trans hsz) ▸ hhi, (h2.trans hsz) ▸ hns, h3⟩
private theorem checkScanU8WsRotAt_loop {P : Prog} {fn : FnInfo} {slice : Array Instr}
    {liveIn : Array (Array Bool)} {st : Nat} {hi mem : ByteArray}
    {sC sP t1 t2 t3 a3 b3 t4 t5 a5 b5 sEnd : Slot} {sh1 sh2 sh4 : UInt8}
    {contPc backPc : UInt32} {sC? : Option Slot} (hwf : Prog.wf P = true)
    (hcode : ∀ k, k < slice.size → fn.entry.toNat + k < P.code.size ∧
      P.code[fn.entry.toNat + k]? = slice[k]?)
    (hsz : mem.size < USize.size) (hhi : hi.size < USize.size)
    (hns : fn.numSlots.toNat * 8 ≤ hi.size) (hend : (getSlotD hi sEnd).toNat ≤ mem.size)
    (hst7 : st + 7 < slice.size) (hContBd : contPc.toNat - fn.entry.toNat + 1 < slice.size)
    (hContLe : fn.entry.toNat ≤ contPc.toNat) (hBackEq : backPc.toNat = fn.entry.toNat + st)
    (hs0 : slice[st]? = some (.ld1 sC sP 255)) (hs1 : slice[st + 1]? = some (.cmpI 2 t1 sC 14 sh1))
    (hs2 : slice[st + 2]? = some (.cmpI 5 t2 sC 9 sh2))
    (hs3 : slice[st + 3]? = some (.and t3 a3 b3))
    (hs4 : slice[st + 4]? = some (.cmpI 0 t4 sC 32 sh4))
    (hs5 : slice[st + 5]? = some (.or t5 a5 b5)) (hs6 : slice[st + 6]? = some (.jnz t5 contPc))
    (hContIns : slice[contPc.toNat - fn.entry.toNat]? = some (.incjlt sP sEnd backPc))
    (hAndA : (a3 = t1 ∧ b3 = t2) ∨ (a3 = t2 ∧ b3 = t1))
    (hOrA : (a5 = t3 ∧ b5 = t4) ∨ (a5 = t4 ∧ b5 = t3))
    (hsCdef : (if (t4 != sC && t5 != sC) &&
        ((liveIn.getD (contPc.toNat - fn.entry.toNat + 1) #[]).getD sC.toNat false ||
          (liveIn.getD (st + 7) #[]).getD sC.toNat false) then some sC else none) = sC?)
    (hPLt : sP.toNat < fn.numSlots.toNat) (hEndLt : sEnd.toNat < fn.numSlots.toNat)
    (hCLt : sC.toNat < fn.numSlots.toNat) (ht1Lt : t1.toNat < fn.numSlots.toNat)
    (ht2Lt : t2.toNat < fn.numSlots.toNat) (ht3Lt : t3.toNat < fn.numSlots.toNat)
    (ht4Lt : t4.toNat < fn.numSlots.toNat) (ht5Lt : t5.toNat < fn.numSlots.toNat)
    (hPEnd : sP ≠ sEnd) (hCP : sC ≠ sP) (hCEnd : sC ≠ sEnd)
    (ht1C : t1 ≠ sC) (ht2C : t2 ≠ sC) (ht21 : t2 ≠ t1) (ht3C : t3 ≠ sC) (ht43 : t4 ≠ t3)
    (ht1P : t1 ≠ sP) (ht1End : t1 ≠ sEnd) (ht2P : t2 ≠ sP) (ht2End : t2 ≠ sEnd) (ht3P : t3 ≠ sP)
    (ht3End : t3 ≠ sEnd) (ht4P : t4 ≠ sP) (ht4End : t4 ≠ sEnd) (ht5P : t5 ≠ sP) (ht5End : t5 ≠ sEnd)
    (hCDead : sC?.isSome = true ∨
      ((liveIn.getD (contPc.toNat - fn.entry.toNat + 1) #[]).getD sC.toNat false ||
        (liveIn.getD (st + 7) #[]).getD sC.toNat false) = false)
    (htD : ∀ t, t ∈ ([t1, t2, t3, t4, t5] : List Slot) → sC? = some t ∨
      ((liveIn.getD (contPc.toNat - fn.entry.toNat + 1) #[]).getD t.toNat false = false ∧
        (liveIn.getD (st + 7) #[]).getD t.toNat false = false)) :
    ∀ (n : Nat) (pcC : USize) (hiC : ByteArray),
      hiC.size = hi.size → pcC.toNat = fn.entry.toNat + st →
      getSlotD hiC sEnd = getSlotD hi sEnd → getSlotD hiC sP < getSlotD hi sEnd →
      (getSlotD hi sEnd).toNat - (getSlotD hiC sP).toNat = n →
      let (eF, pF, cF, _) := scanU8SkipWsCore (getSlotD hi sEnd) mem hsz hend (getSlotD hiC sP) 0 0
      ∃ pcEnd hiEnd,
        pcEnd.toNat = fn.entry.toNat + (if eF then contPc.toNat - fn.entry.toNat + 1 else st + 7) ∧
        LocalSteps P pcC hiC mem pcEnd hiEnd mem ∧ hiEnd.size = hi.size ∧
        getSlotD hiEnd sP = pF ∧ (∀ sc, sC? = some sc → getSlotD hiEnd sc = cF) ∧
        (∀ s : Slot, s.toNat < fn.numSlots.toNat → s ≠ sP → sC? ≠ some s →
          ((liveIn.getD (contPc.toNat - fn.entry.toNat + 1) #[]).getD s.toNat false = true ∨
           (liveIn.getD (st + 7) #[]).getD s.toNat false = true) →
          getSlotD hiEnd s = getSlotD hiC s) := by
  intro n; induction n with
  | zero =>
    intro _ hiC _ _ _ hltC hdiffC
    exact absurd (UInt64.lt_iff_toNat_lt.mp hltC) (Nat.not_lt_of_ge (Nat.le_of_sub_eq_zero hdiffC))
  | succ m ih =>
    intro pcC hiC hszC hpcC hEndC hltC hdiffC; have hhiC : hiC.size < USize.size := hszC ▸ hhi
    have hnsC : fn.numSlots.toNat * 8 ≤ hiC.size := hszC ▸ hns; have okC0 := slotOk_of_lt hnsC hCLt
    let p := getSlotD hiC sP; let c := ld1 mem p.toUSize (scanU8_ptr_lt hsz hltC hend)
    have hdiffP : (getSlotD hi sEnd).toNat - p.toNat = m + 1 := hdiffC
    obtain ⟨st0, hpc1⟩ := sc_step_ld1 hwf hcode hs0 hpcC (sc_lt_add hst7) hsz hhiC
      okC0 (slotOk_of_lt hnsC hPLt) (scanU8_ptr_lt hsz hltC hend)
    obtain ⟨hi1, h1eq, hsz1, hhi1, hns1, hg1⟩ := sc_set_opaque (v := c) hszC hhi hns okC0
    rw [← h1eq] at st0; clear h1eq; have ok1_1 := slotOk_of_lt hns1 ht1Lt
    obtain ⟨st1, hpc2⟩ := sc_step_cmpI hwf hcode hs1 hpc1 (sc_lt_add1 hst7) hsz hhi1 ok1_1
      (slotOk_of_lt hns1 hCLt)
    have hC1 : getSlotD hi1 sC = c := (hg1 sC).trans (ite_eq_left rfl)
    let v1 := VM.vmEvalCmp 2 sh1 c 14; rw [hC1] at st1
    obtain ⟨hi2, h2eq, hsz2, hhi2, hns2, hg2⟩ := sc_set_opaque (v := v1) hsz1 hhi hns ok1_1
    rw [← h2eq] at st1; clear h2eq; have ok2_2 := slotOk_of_lt hns2 ht2Lt
    obtain ⟨st2, hpc3⟩ := sc_step_cmpI hwf hcode hs2 hpc2 (sc_lt_add1 hst7) hsz hhi2 ok2_2
      (slotOk_of_lt hns2 hCLt)
    have hC2 : getSlotD hi2 sC = c := (hg2 sC).trans ((ite_eq_right ht1C.symm).trans hC1)
    let v2 := VM.vmEvalCmp 5 sh2 c 9; rw [hC2] at st2
    obtain ⟨hi3, h3eq, hsz3, hhi3, hns3, hg3⟩ := sc_set_opaque (v := v2) hsz2 hhi hns ok2_2
    rw [← h3eq] at st2; clear h3eq; have ok3_3 := slotOk_of_lt hns3 ht3Lt
    have ⟨okA3, okB3⟩ : Frame.SlotOk hi3 a3 ∧ Frame.SlotOk hi3 b3 := by
      rcases hAndA with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        exact ⟨slotOk_of_lt hns3 ‹_›, slotOk_of_lt hns3 ‹_›⟩
    obtain ⟨st3, hpc4⟩ := sc_step_and hwf hcode hs3 hpc3 (sc_lt_add1 hst7) hsz hhi3 ok3_3 okA3 okB3
    have h3_1 := (hg3 t1).trans ((ite_eq_right ht21.symm).trans ((hg2 t1).trans (ite_eq_left rfl)))
    have h3_2 := (hg3 t2).trans (ite_eq_left rfl); let v3 := getSlotD hi3 a3 &&& getSlotD hi3 b3
    obtain ⟨hi4, h4eq, hsz4, hhi4, hns4, hg4⟩ := sc_set_opaque (v := v3) hsz3 hhi hns ok3_3
    rw [← h4eq] at st3; clear h4eq; have ok4_4 := slotOk_of_lt hns4 ht4Lt
    obtain ⟨st4, hpc5⟩ := sc_step_cmpI hwf hcode hs4 hpc4 (sc_lt_add1 hst7) hsz hhi4 ok4_4
      (slotOk_of_lt hns4 hCLt)
    have hC4 := (hg4 sC).trans ((ite_eq_right ht3C.symm).trans
      ((hg3 sC).trans ((ite_eq_right ht2C.symm).trans hC2)))
    let v4 := VM.vmEvalCmp 0 sh4 c 32; rw [hC4] at st4
    obtain ⟨hi5, h5eq, hsz5, hhi5, hns5, hg5⟩ := sc_set_opaque (v := v4) hsz4 hhi hns ok4_4
    rw [← h5eq] at st4; clear h5eq; have ok5_5 := slotOk_of_lt hns5 ht5Lt
    have ⟨okA5, okB5⟩ : Frame.SlotOk hi5 a5 ∧ Frame.SlotOk hi5 b5 := by
      rcases hOrA with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        exact ⟨slotOk_of_lt hns5 ‹_›, slotOk_of_lt hns5 ‹_›⟩
    obtain ⟨st5, hpc6⟩ := sc_step_or hwf hcode hs5 hpc5 (sc_lt_add1 hst7) hsz hhi5 ok5_5 okA5 okB5
    have h5_3 := (hg5 t3).trans ((ite_eq_right ht43.symm).trans ((hg4 t3).trans (ite_eq_left rfl)))
    have h5_4 := (hg5 t4).trans (ite_eq_left rfl)
    let v5 := getSlotD hi5 a5 ||| getSlotD hi5 b5
    obtain ⟨hi6, h6eq, hsz6, hhi6, hns6, hg6⟩ := sc_set_opaque (v := v5) hsz5 hhi hns ok5_5
    rw [← h6eq] at st5; clear h6eq
    have hv5Eq : (v5 != 0) = isAsciiWs c := by
      have hwsAll := vmEvalCmp_ws2cmp sh1 sh2 sh4 c; dsimp only [v5]
      rcases hOrA with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rw [h5_3, h5_4] <;> dsimp only [v3] <;>
        rcases hAndA with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rw [h3_1, h3_2] <;>
        first | exact hwsAll.1 | exact hwsAll.2.1 | exact hwsAll.2.2.1 | exact hwsAll.2.2.2
    have h05 : LocalSteps P pcC hiC mem (pcC + 1 + 1 + 1 + 1 + 1 + 1) hi6 mem :=
      ((((st0.trans st1).trans st2).trans st3).trans st4).trans st5
    have hpres6 : ∀ s : Slot, s ≠ sC → s ≠ t1 → s ≠ t2 → s ≠ t3 → s ≠ t4 → s ≠ t5 →
        getSlotD hi6 s = getSlotD hiC s := fun s hSC h1 h2 h3 h4 h5 => by
      rw [hg6, ite_eq_right h5, hg5, ite_eq_right h4, hg4, ite_eq_right h3,
        hg3, ite_eq_right h2, hg2, ite_eq_right h1, hg1, ite_eq_right hSC]
    have h6P : getSlotD hi6 sP = p :=
      hpres6 sP hCP.symm ht1P.symm ht2P.symm ht3P.symm ht4P.symm ht5P.symm
    have h6End := (hpres6 sEnd hCEnd.symm ht1End.symm ht2End.symm ht3End.symm ht4End.symm
      ht5End.symm).trans hEndC
    have h6C : ∀ sc, sC? = some sc → getSlotD hi6 sc = c := fun sc hsc => by
      rw [← hsCdef] at hsc; split at hsc
      · rename_i hcondC; cases hsc; simp only [Bool.and_eq_true, bne_iff_ne] at hcondC
        rw [hg6, ite_eq_right hcondC.1.2.symm, hg5, ite_eq_right hcondC.1.1.symm, hC4]
      · cases hsc
    have h6Live : ∀ s : Slot, s.toNat < fn.numSlots.toNat → s ≠ sP → sC? ≠ some s →
        ((liveIn.getD (contPc.toNat - fn.entry.toNat + 1) #[]).getD s.toNat false = true ∨
         (liveIn.getD (st + 7) #[]).getD s.toNat false = true) →
        getSlotD hi6 s = getSlotD hiC s := fun s _ _ hneSc hlv => by
      have hneC : s ≠ sC := fun heq => by
        subst heq; rcases hCDead with hIsSome | hdead
        · rw [← hsCdef] at hIsSome hneSc; split at hIsSome
          · rename_i hcs; exact hneSc (ite_eq_left hcs)
          · cases hIsSome
        · simp only [Bool.or_eq_false_iff] at hdead
          rcases hlv with h1 | h2; (· rw [hdead.1] at h1; cases h1); rw [hdead.2] at h2; cases h2
      have neT : ∀ t : Slot, (sC? = some t ∨
          ((liveIn.getD (contPc.toNat - fn.entry.toNat + 1) #[]).getD t.toNat false = false ∧
           (liveIn.getD (st + 7) #[]).getD t.toNat false = false)) → s ≠ t := fun t ht heq => by
        subst heq; rcases ht with h1 | ⟨hdE, hdN⟩; · exact hneSc h1
        rcases hlv with hl | hl; (· rw [hdE] at hl; cases hl); rw [hdN] at hl; cases hl
      exact hpres6 s hneC (neT t1 (htD t1 (by simp))) (neT t2 (htD t2 (by simp)))
        (neT t3 (htD t3 (by simp))) (neT t4 (htD t4 (by simp))) (neT t5 (htD t5 (by simp)))
    obtain ⟨st6, hpc7⟩ := sc_step_jnz hwf hcode hs6 hpc6 hst7 hsz hhi6 (slotOk_of_lt hns6 ht5Lt)
    rw [hg6, ite_eq_left rfl, hv5Eq] at st6
    by_cases hws : isAsciiWs c = true
    · rw [scanU8SkipWsCore_step_ws hltC hws]; simp only [hws, ↓reduceIte] at st6
      have h06 := h05.trans st6
      have hpcCont : contPc.toUSize.toNat = fn.entry.toNat + (contPc.toNat - fn.entry.toNat) :=
        UInt32.toNat_toUSize contPc ▸ (Nat.add_sub_of_le hContLe).symm
      have okP_6 := slotOk_of_lt hns6 hPLt
      obtain ⟨st7, hpcEof⟩ := sc_step_incjlt hwf hcode hContIns hpcCont hContBd hsz hhi6
        okP_6 (slotOk_of_lt hns6 hEndLt) hPEnd
      rw [h6P, h6End] at st7; let hi7 := Frame.set hi6 sP (p + 1) okP_6 hhi6
      have hsz7 : hi7.size = hi.size := (Frame.set_size ..).trans hsz6
      cases m with
      | zero =>
        have hnlt := u64_add1_not_lt_of_sub_one hltC hdiffP
        rw [ite_eq_right hnlt] at st7; rw [scanU8SkipWsCore_done hnlt]
        refine ⟨contPc.toUSize + 1, hi7, hpcEof, h06.trans st7, hsz7,
          getSlotD_set_same okP_6 hhi6, (fun sc hsc => ?_), (fun s hsLt hsP hsc hlv => ?_)⟩
        · have hscNeP : sc ≠ sP := by rw [← hsCdef] at hsc; split at hsc <;> cases hsc; exact hCP
          rw [getSlotD_set_ne okP_6 hhi6 hscNeP]; exact h6C sc hsc
        · rw [getSlotD_set_ne okP_6 hhi6 hsP]; exact h6Live s hsLt hsP hsc hlv
      | succ m' =>
        have hlt1 := u64_add1_lt_of_sub_succ hltC hdiffP; rw [ite_eq_left hlt1] at st7
        rw [scanU8SkipWsCore_congr_init (c2 := 0) (p2 := 0) hlt1]
        have h7P : getSlotD hi7 sP = p + 1 := getSlotD_set_same okP_6 hhi6
        have h7End : getSlotD hi7 sEnd = getSlotD hi sEnd :=
          (getSlotD_set_ne okP_6 hhi6 hPEnd.symm).trans h6End
        have hih := ih backPc.toUSize hi7 hsz7 (UInt32.toNat_toUSize backPc ▸ hBackEq) h7End
          (h7P ▸ hlt1) (by rw [h7P]; exact u64_sub_add1_eq hltC hdiffP)
        rw [h7P] at hih
        obtain ⟨pcEnd, hiEnd, hpcEnd, hsteps2, hszEnd, hEndP, hEndC', hEndLive⟩ := hih
        exact ⟨pcEnd, hiEnd, hpcEnd, (h06.trans st7).trans hsteps2, hszEnd, hEndP, hEndC',
          fun s hsLt hsP hsc hlv => (hEndLive s hsLt hsP hsc hlv).trans
            ((getSlotD_set_ne okP_6 hhi6 hsP).trans (h6Live s hsLt hsP hsc hlv))⟩
    · have hwsF := Bool.eq_false_iff.mpr hws; rw [scanU8SkipWsCore_step_stop hltC hwsF]
      rw [hwsF, ite_eq_right Bool.false_ne_true] at st6
      exact ⟨pcC + 1 + 1 + 1 + 1 + 1 + 1 + 1, hi6, hpc7, h05.trans st6, hsz6, h6P, h6C, h6Live⟩
private theorem checkScanU8WsRotAt_unpack {fn : FnInfo} {slice : Array Instr}
    {liveIn : Array (Array Bool)} {st : Nat} {desc : ScanU8WsDesc} {R : Prop}
    (hchk : checkScanU8WsRotAt fn slice liveIn st = some desc)
    (k : ∀ (sC sP t1 t2 t3 a3 b3 t4 t5 a5 b5 sEnd : Slot) (sh1 sh2 sh4 : UInt8)
      (contPc backPc : UInt32) (sC? : Option Slot),
      st + 7 < slice.size → fn.entry.toNat ≤ contPc.toNat →
      contPc.toNat - fn.entry.toNat + 1 < slice.size →
      slice[st]? = some (.ld1 sC sP 255) → slice[st + 1]? = some (.cmpI 2 t1 sC 14 sh1) →
      slice[st + 2]? = some (.cmpI 5 t2 sC 9 sh2) → slice[st + 3]? = some (.and t3 a3 b3) →
      slice[st + 4]? = some (.cmpI 0 t4 sC 32 sh4) → slice[st + 5]? = some (.or t5 a5 b5) →
      slice[st + 6]? = some (.jnz t5 contPc) →
      slice[contPc.toNat - fn.entry.toNat]? = some (.incjlt sP sEnd backPc) →
      ((a3 = t1 ∧ b3 = t2) ∨ (a3 = t2 ∧ b3 = t1)) → ((a5 = t3 ∧ b5 = t4) ∨ (a5 = t4 ∧ b5 = t3)) →
      (if (t4 != sC && t5 != sC) &&
          ((liveIn.getD (contPc.toNat - fn.entry.toNat + 1) #[]).getD sC.toNat false ||
            (liveIn.getD (st + 7) #[]).getD sC.toNat false) then some sC else none) = sC? →
      (let ns := fn.numSlots.toNat; let eofOff := contPc.toNat - fn.entry.toNat + 1
       let eofLive := liveIn.getD eofOff #[]; let nonWsLive := liveIn.getD (st + 7) #[]
       let sCLive := eofLive.getD sC.toNat false || nonWsLive.getD sC.toNat false
       let temps : List Slot := [t1, t2, t3, t4, t5]
       (backPc.toNat == fn.entry.toNat + st && eofLive.size == ns && nonWsLive.size == ns) &&
       (sP.toNat < ns && sEnd.toNat < ns && sC.toNat < ns && temps.all (·.toNat < ns)) &&
       (sP != sEnd && sC != sP && sC != sEnd && t1 != sC && t2 != sC && t2 != t1 &&
        t3 != sC && t4 != t3 && temps.all (fun t => t != sP && t != sEnd)) &&
       ((sC?.isSome || !sCLive) && temps.all (fun t => sC? == some t ||
         (!(eofLive.getD t.toNat false) && !(nonWsLive.getD t.toNat false))))) = true →
      desc = { sP, sEnd, sC?, sP1? := none, headerOff := st,
               eofOff := contPc.toNat - fn.entry.toNat + 1, nonWsOff := st + 7 } → R) : R := by
  unfold checkScanU8WsRotAt at hchk; dsimp only at hchk
  obtain ⟨hpreF, hchk0⟩ := km_ite_none hchk; clear hchk
  have hst7 : st + 7 < slice.size := nat_lt_of_or_ge_false hpreF
  refine sk_wsRot_hdr_match hchk0 fun sC sP t1 sC1 sh1 t2 sC2 sh2 t3 a3 b3 t4 sC4 sh4 t5 a5 b5 t5'
    contPc hs0 hs1 hs2 hs3 hs4 hs5 hs6 hchk0 => ?_
  obtain ⟨hHdrC, hchk1⟩ := km_ite_bind hchk0; clear hchk0
  refine and4_elim hHdrC fun hH0 hAndB hOrB hContLe =>
    and4_elim hH0 fun hsC1 hsC2 hsC4 ht5Eq => ?_
  rcases (beq_iff_eq.mp hsC1).symm with rfl; rcases (beq_iff_eq.mp hsC2).symm with rfl
  rcases (beq_iff_eq.mp hsC4).symm with rfl; rcases (beq_iff_eq.mp ht5Eq).symm with rfl
  have hContLe := of_decide_eq_true hContLe
  have hAndA : (a3 = t1 ∧ b3 = t2) ∨ (a3 = t2 ∧ b3 = t1) := by
    rcases Bool.or_eq_true .. |>.mp hAndB with h | h <;>
      obtain ⟨ha, hb⟩ := Bool.and_eq_true .. |>.mp h
    · exact Or.inl ⟨beq_iff_eq.mp ha, beq_iff_eq.mp hb⟩
    · exact Or.inr ⟨beq_iff_eq.mp ha, beq_iff_eq.mp hb⟩
  have hOrA : (a5 = t3 ∧ b5 = t4) ∨ (a5 = t4 ∧ b5 = t3) := by
    rcases Bool.or_eq_true .. |>.mp hOrB with h | h <;>
      obtain ⟨ha, hb⟩ := Bool.and_eq_true .. |>.mp h
    · exact Or.inl ⟨beq_iff_eq.mp ha, beq_iff_eq.mp hb⟩
    · exact Or.inr ⟨beq_iff_eq.mp ha, beq_iff_eq.mp hb⟩
  obtain ⟨hContBd, hchk2⟩ := km_prop_ite hchk1; clear hchk1
  unfold skU64Incjlt.match_1 at hchk2; dsimp only at hchk2
  refine sp_incjlt hchk2 fun sPc sEnd backPc hCI hchk2 => ?_
  obtain ⟨hcond0, hchkEq⟩ := km_ite_some hchk2; clear hchk2
  generalize hsCdef : (if (t4 != sC && t5 != sC) &&
      ((liveIn.getD (contPc.toNat - fn.entry.toNat + 1) #[]).getD sC.toNat false ||
        (liveIn.getD (st + 7) #[]).getD sC.toNat false) then some sC else none) = sC?
    at hcond0 hchkEq
  have hPcEq : sPc = sP :=
    and4_elim hcond0 fun hPcs _ _ _ => and4_elim hPcs fun h _ _ _ => beq_iff_eq.mp h
  subst sPc; rw [beq_self_eq_true, Bool.true_and] at hcond0
  exact k sC sP t1 t2 t3 a3 b3 t4 t5 a5 b5 sEnd sh1 sh2 sh4 contPc backPc sC?
    hst7 hContLe hContBd hs0 hs1 hs2 hs3 hs4 hs5 hs6 hCI hAndA hOrA hsCdef hcond0 hchkEq.symm
/-- Soundness of `checkScanU8WsRotAt` + `execScanU8WsRotHi` (`<= std3`). -/
public theorem checkScanU8WsRotAt_sound {P : Prog} {fn : FnInfo} {slice : Array Instr}
    {liveIn : Array (Array Bool)} {st : Nat} {desc : ScanU8WsDesc}
    {pc : USize} {hi hi' mem : ByteArray} {bank : CallBank} {nextOff : Nat}
    (hwf : Prog.wf P = true) (hfn : fn ∈ P.fns.toList) (hslice : slice = extractSlice P.code fn)
    (hchk : checkScanU8WsRotAt fn slice liveIn st = some desc)
    (hsz : mem.size < USize.size) (hhi : hi.size < USize.size)
    (hns : fn.numSlots.toNat * 8 ≤ hi.size) (hbank : CallBankOk bank)
    (hpc : pc.toNat = fn.entry.toNat + desc.headerOff)
    (hexec : execScanU8WsRotHi desc hi mem hhi = some (nextOff, hi')) :
    ∃ pcEnd hiEnd,
      pcEnd.toNat = fn.entry.toNat + nextOff ∧
      PackedStepRel P ⟨pc, hi, mem, bank⟩ (.next pcEnd hiEnd mem bank) ∧
      FrameLiveAgree fn.numSlots (liveIn.getD nextOff #[]) hiEnd hi' := by
  have hcode := extractSlice_code_props (prog_wf_fn_code_bound hwf hfn) hslice
  refine checkScanU8WsRotAt_unpack hchk fun sC sP t1 t2 t3 a3 b3 t4 t5 a5 b5 sEnd
    sh1 sh2 sh4 contPc backPc sC? hst7 hContLe hContBd
    hs0 hs1 hs2 hs3 hs4 hs5 hs6 hContIns hAndA hOrA hsCdef hcond hchkEq => ?_
  rw [hchkEq] at hpc hexec
  focus
    dsimp only at hcond
    refine and4_elim hcond fun hPcs hBds hDisj hDead =>
      and3_elim hPcs fun hBackEq hEofSz hNwSz =>
      and4_elim hBds fun hPLt hEndLt hCLt hTps =>
      list_all5_elim hTps fun ht1Lt ht2Lt ht3Lt ht4Lt ht5Lt =>
      and8_elim hDisj fun hD0 hCEnd ht1C ht2C ht21 ht3C ht43 hTpsD =>
      and2_elim hD0 fun hPEnd hCP =>
      list_all5_elim hTpsD fun h1PE h2PE h3PE h4PE h5PE =>
      and2_elim h1PE fun ht1P ht1End => and2_elim h2PE fun ht2P ht2End =>
      and2_elim h3PE fun ht3P ht3End => and2_elim h4PE fun ht4P ht4End =>
      and2_elim h5PE fun ht5P ht5End =>
      and2_elim hDead fun hDead hTpsDead =>
      list_all5_elim hTpsDead fun ht1D ht2D ht3D ht4D ht5D => ?_
    have hBackEq := eq_mp hBackEq; have hEofSz := eq_mp hEofSz; have hNwSz := eq_mp hNwSz
    have hPLt := dec_mp hPLt; have hEndLt := dec_mp hEndLt; have hCLt := dec_mp hCLt
    have ht1Lt := dec_mp ht1Lt; have ht2Lt := dec_mp ht2Lt; have ht3Lt := dec_mp ht3Lt
    have ht4Lt := dec_mp ht4Lt; have ht5Lt := dec_mp ht5Lt; have hPEnd := ne_mp hPEnd
    have hCP := ne_mp hCP; have hCEnd := ne_mp hCEnd; have ht1C := ne_mp ht1C
    have ht2C := ne_mp ht2C; have ht21 := ne_mp ht21; have ht3C := ne_mp ht3C
    have ht43 := ne_mp ht43; have ht1P := ne_mp ht1P; have ht1End := ne_mp ht1End
    have ht2P := ne_mp ht2P; have ht2End := ne_mp ht2End; have ht3P := ne_mp ht3P
    have ht3End := ne_mp ht3End; have ht4P := ne_mp ht4P; have ht4End := ne_mp ht4End
    have ht5P := ne_mp ht5P; have ht5End := ne_mp ht5End
    have hCDead : sC?.isSome = true ∨
        ((liveIn.getD (contPc.toNat - fn.entry.toNat + 1) #[]).getD sC.toNat false ||
          (liveIn.getD (st + 7) #[]).getD sC.toNat false) = false := by
      rcases Bool.or_eq_true .. |>.mp hDead with h | h
      · exact Or.inl h
      · exact Or.inr (not_mp h)
    have mkDead : ∀ {t : Slot}, (sC? == some t ||
        (!(liveIn.getD (contPc.toNat - fn.entry.toNat + 1) #[]).getD t.toNat false &&
          !(liveIn.getD (st + 7) #[]).getD t.toNat false)) = true →
        sC? = some t ∨
          ((liveIn.getD (contPc.toNat - fn.entry.toNat + 1) #[]).getD t.toNat false = false ∧
            (liveIn.getD (st + 7) #[]).getD t.toNat false = false) := fun h => by
      rcases Bool.or_eq_true .. |>.mp h with h1 | h2
      · exact Or.inl (eq_mp h1)
      · obtain ⟨ha, hb⟩ := Bool.and_eq_true .. |>.mp h2
        exact Or.inr ⟨not_mp ha, not_mp hb⟩
    have ht1D := mkDead ht1D; have ht2D := mkDead ht2D; have ht3D := mkDead ht3D
    have ht4D := mkDead ht4D; have ht5D := mkDead ht5D
    have hOkP : sP.toNat * 8 + 7 < hi.size := slotOk_of_lt hns hPLt
    have hOkEnd : sEnd.toNat * 8 + 7 < hi.size := slotOk_of_lt hns hEndLt
    unfold execScanU8WsRotHi at hexec; dsimp only at hexec
    rw [dite_eq_left hOkP, dite_eq_left hOkEnd] at hexec
    cases hrot : scanU8SkipWsRot (Frame.get hi sP hOkP hhi)
        (Frame.get hi sEnd hOkEnd hhi) mem with
    | none => rw [hrot] at hexec; cases hexec
    | some res =>
      obtain ⟨isEof, pFinal, lastC⟩ := res; rw [hrot] at hexec; dsimp only at hexec
      unfold scanU8SkipWsRot at hrot; split at hrot; rotate_left; cases hrot
      rename_i hBdsChk; simp only [Option.some.injEq, Prod.mk.injEq] at hrot
      have hBdsParts : Frame.get hi sP hOkP hhi < Frame.get hi sEnd hOkEnd hhi ∧
          (Frame.get hi sEnd hOkEnd hhi).toNat ≤ mem.size := by
        have hszNat : mem.size.toUInt64.toNat = mem.size := by
          rw [Nat.toUInt64, UInt64.toNat_ofNat']
          exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le hsz USize.size_le)
        unfold checkScanU8WsRotBounds at hBdsChk
        rw [dite_eq_left hsz, scanMemU64Size_eq_toUInt64 hsz] at hBdsChk
        obtain ⟨hltU, hleU⟩ := (Bool.and_eq_true _ _).mp hBdsChk
        exact ⟨of_decide_eq_true hltU, hszNat ▸ UInt64.le_iff_toNat_le.mp (of_decide_eq_true hleU)⟩
      have hend : (getSlotD hi sEnd).toNat ≤ mem.size := getSlotD_eq hOkEnd hhi ▸ hBdsParts.2
      have hlt0 : getSlotD hi sP < getSlotD hi sEnd := by
        rw [getSlotD_eq hOkP hhi, getSlotD_eq hOkEnd hhi]; exact hBdsParts.1
      have hmain := checkScanU8WsRotAt_loop hwf hcode hsz hhi hns hend hst7 hContBd hContLe
        hBackEq hs0 hs1 hs2 hs3 hs4 hs5 hs6 hContIns hAndA hOrA hsCdef hPLt hEndLt hCLt ht1Lt
        ht2Lt ht3Lt ht4Lt ht5Lt hPEnd hCP hCEnd ht1C ht2C ht21 ht3C ht43 ht1P ht1End ht2P ht2End
        ht3P ht3End ht4P ht4End ht5P ht5End hCDead (fun t ht => by
          rcases List.mem_cons.mp ht with rfl | ht; exact ht1D
          rcases List.mem_cons.mp ht with rfl | ht; exact ht2D
          rcases List.mem_cons.mp ht with rfl | ht; exact ht3D
          rcases List.mem_cons.mp ht with rfl | ht; exact ht4D
          rcases List.mem_cons.mp ht with rfl | ht; exact ht5D; cases ht)
        ((getSlotD hi sEnd).toNat - (getSlotD hi sP).toNat) pc hi rfl hpc rfl hlt0 rfl
      have hcoreEq : (scanU8SkipWsCore (getSlotD hi sEnd) mem hsz hend (getSlotD hi sP) 0 0).1 =
          isEof ∧ (scanU8SkipWsCore (getSlotD hi sEnd) mem hsz hend (getSlotD hi sP) 0 0).2.1 =
          pFinal ∧ (scanU8SkipWsCore (getSlotD hi sEnd) mem hsz hend (getSlotD hi sP) 0 0).2.2.1 =
          lastC := by simp only [getSlotD_eq hOkEnd hhi, getSlotD_eq hOkP hhi]; exact hrot
      dsimp only at hmain; rw [hcoreEq.1, hcoreEq.2.1, hcoreEq.2.2] at hmain
      obtain ⟨pcEnd, hiEnd, hpcEnd, hsteps, hszEnd, hEndP, hEndC, hEndLive⟩ := hmain
      let hi1 := Frame.set hi sP pFinal hOkP hhi; have hsz1 := Frame.set_size hi sP pFinal hOkP hhi
      have hhi1 : hi1.size < USize.size := hsz1 ▸ hhi
      have hoptEq : frameSetOptHi (Frame.set hi sP pFinal hOkP hhi) sC? lastC
          (Frame.set_size hi sP pFinal hOkP hhi ▸ hhi) = frameSetOptHi hi1 sC? lastC hhi1 := rfl
      rw [hoptEq] at hexec; cases hopt : frameSetOptHi hi1 sC? lastC hhi1 with
      | none => rw [hopt] at hexec; cases hexec
      | some hi2 =>
        rw [hopt] at hexec; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hexec)
        have hsz2 : hi2.size = hi.size := by
          unfold frameSetOptHi at hopt; cases hsC : sC? with
          | none => simp only [hsC, Option.some.injEq] at hopt; subst hopt; exact hsz1
          | some sc =>
            simp only [hsC] at hopt; split at hopt; rotate_left; cases hopt
            simp only [Option.some.injEq] at hopt; subst hopt; exact (Frame.set_size ..).trans hsz1
        refine ⟨pcEnd, hiEnd, hpcEnd, hsteps.toPackedStepRel hbank,
          sc_frameLiveAgree_of_getSlotD (by cases isEof <;> assumption)
            (hszEnd ▸ hns) (hszEnd ▸ hhi) (hsz2 ▸ hns) (hsz2 ▸ hhi) fun s hsLt hlv => ?_⟩
        have hlvOr : (liveIn.getD (contPc.toNat - fn.entry.toNat + 1) #[]).getD s.toNat false = true
            ∨ (liveIn.getD (st + 7) #[]).getD s.toNat false = true := by
          cases isEof; exact Or.inr hlv; exact Or.inl hlv
        unfold frameSetOptHi at hopt; cases hsC : sC? with
        | none =>
          simp only [hsC, Option.some.injEq] at hopt; subst hopt
          by_cases hsP : s = sP; · subst hsP; rw [hEndP, getSlotD_set_same hOkP hhi]
          rw [hEndLive s hsLt hsP (by simp [hsC]) hlvOr, getSlotD_set_ne hOkP hhi hsP]
        | some sc =>
          simp only [hsC] at hopt; split at hopt; rotate_left; cases hopt; rename_i okSc
          simp only [Option.some.injEq] at hopt; subst hopt
          by_cases hsSc : s = sc; · rw [hsSc, hEndC sc hsC, getSlotD_set_same okSc hhi1]
          rw [getSlotD_set_ne okSc hhi1 hsSc]
          by_cases hsP : s = sP; · subst hsP; rw [hEndP, getSlotD_set_same hOkP hhi]
          rw [hEndLive s hsLt hsP (by simp [hsC, Ne.symm hsSc]) hlvOr, getSlotD_set_ne hOkP hhi hsP]
public theorem sc_mask_step {maskIdx : UInt64} {idx32 : Bool}
    (hidx32 : (if maskIdx == 0xffffffff then some true
      else if maskIdx == 0xffffffffffffffff then some false else none) = some idx32)
    (x : UInt64) : (x + 1) &&& maskIdx = stepScanIdx idx32 x := by
  unfold stepScanIdx; by_cases hm32 : maskIdx == 0xffffffff
  · simp only [hm32, ↓reduceIte, Option.some.injEq] at hidx32; subst hidx32
    simp only [beq_iff_eq] at hm32; subst hm32; simp
  · simp only [hm32, Bool.false_eq_true, ↓reduceIte] at hidx32
    by_cases hm64 : maskIdx == 0xffffffffffffffff
    · simp only [hm64, ↓reduceIte, Option.some.injEq] at hidx32; subst hidx32
      simp only [beq_iff_eq] at hm64; subst hm64; simp [u64_and_allOnes_eq]
    · simp [hm64] at hidx32
public theorem sc_u64_or1_of_bit0 {a : UInt64} (h : ((a &&& 1) != 0) = true) : a ||| 1 = a := by
  have h1 : (a &&& 1) = 1 := by
    have hlt : (a &&& 1).toNat < 2 := by
      rw [UInt64.toNat_and]; change (a.toNat &&& (2 ^ 1 - 1)) < 2
      rw [Nat.and_two_pow_sub_one_eq_mod]; exact Nat.mod_lt _ (by decide)
    have hne : (a &&& 1).toNat ≠ 0 := fun hz => by
      have h0 : (a &&& 1) = 0 := UInt64.toNat.inj hz; rw [h0] at h; cases h
    apply UInt64.toNat.inj
    cases hn : (a &&& 1).toNat with
    | zero => exact absurd hn hne
    | succ k =>
      cases k with
      | zero => rfl
      | succ k' =>
        rw [hn] at hlt
        exact absurd hlt (Nat.not_lt_of_ge (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le k'))))
  apply UInt64.eq_of_toBitVec_eq; apply BitVec.eq_of_getElem_eq; intro k hk
  cases k with
  | zero =>
    have h0 : (a &&& 1).toBitVec[0] = true := by rw [h1]; simp
    simp only [UInt64.toBitVec_and, BitVec.getElem_and, Bool.and_eq_true] at h0; simp [h0.1]
  | succ k' => simp
public theorem scanU32OrEq_step1 {P : Prog} {fn : FnInfo} {slice : Array Instr} {st : Nat}
    {t0 sBase sIdx t1 a1 b1 sAcc a2 b2 sLim sTarget : Slot} {sh1 : UInt8}
    {maskIdx : UInt64} {backPc : UInt32} {idx32 : Bool} (hwf : Prog.wf P = true)
    (hcode : ∀ k, k < slice.size → fn.entry.toNat + k < P.code.size ∧
      P.code[fn.entry.toNat + k]? = slice[k]?)
    (hst5 : st + 5 < slice.size) (hBackEq : backPc.toNat = fn.entry.toNat + st)
    (hs0 : slice[st]? = some (.ld4x t0 sBase sIdx 0 0xffffffff))
    (hs1 : slice[st + 1]? = some (.cmp 0 t1 a1 b1 sh1))
    (hs2 : slice[st + 2]? = some (.or sAcc a2 b2))
    (hs3 : slice[st + 3]? = some (.addI sIdx sIdx 1 maskIdx))
    (hs4 : slice[st + 4]? = some (.jult sIdx sLim backPc))
    (hidx32 : (if maskIdx == 0xffffffff then some true
      else if maskIdx == 0xffffffffffffffff then some false else none) = some idx32)
    (hm1 : matchCommArg? a1 b1 t0 = some sTarget) (hm2 : matchCommArg? a2 b2 t1 = some sAcc)
    (hBds : sIdx.toNat < fn.numSlots.toNat ∧ sLim.toNat < fn.numSlots.toNat ∧
      sBase.toNat < fn.numSlots.toNat ∧ sTarget.toNat < fn.numSlots.toNat ∧
      sAcc.toNat < fn.numSlots.toNat ∧ t0.toNat < fn.numSlots.toNat ∧ t1.toNat < fn.numSlots.toNat)
    (hDisj : sIdx ≠ sLim ∧ sIdx ≠ sBase ∧ sIdx ≠ sTarget ∧ sIdx ≠ sAcc ∧
      sLim ≠ sAcc ∧ sBase ≠ sAcc ∧ sTarget ≠ sAcc ∧
      t0 ≠ sIdx ∧ t0 ≠ sLim ∧ t0 ≠ sBase ∧ t0 ≠ sTarget ∧ t0 ≠ sAcc ∧
      t1 ≠ sIdx ∧ t1 ≠ sLim ∧ t1 ≠ sBase ∧ t1 ≠ sTarget ∧ t1 ≠ sAcc)
    {pcC : USize} {hiC mem : ByteArray} (hsz : mem.size < USize.size)
    (hhiC : hiC.size < USize.size) (hnsC : fn.numSlots.toNat * 8 ≤ hiC.size)
    (hpcC : pcC.toNat = fn.entry.toNat + st)
    (hnw : scanIdxNoWrap idx32 (getSlotD hiC sIdx) (getSlotD hiC sLim))
    (hfitC : (scanU32Addr (getSlotD hiC sBase) (getSlotD hiC sIdx)).toUSize.toNat + 3 < mem.size) :
    let iC := getSlotD hiC sIdx
    let vC := ld4 mem (scanU32Addr (getSlotD hiC sBase) iC).toUSize hfitC hsz
    let accN := if vC == getSlotD hiC sTarget then getSlotD hiC sAcc ||| 1 else getSlotD hiC sAcc
    ∃ pcN hiN,
      pcN.toNat = fn.entry.toNat + (if iC + 1 < getSlotD hiC sLim then st else st + 5) ∧
      LocalSteps P pcC hiC mem pcN hiN mem ∧ hiN.size = hiC.size ∧
      getSlotD hiN sIdx = iC + 1 ∧ getSlotD hiN sAcc = accN ∧
      getSlotD hiN sLim = getSlotD hiC sLim ∧ getSlotD hiN sBase = getSlotD hiC sBase ∧
      getSlotD hiN sTarget = getSlotD hiC sTarget ∧
      (∀ s : Slot, s ≠ sIdx → s ≠ sAcc → s ≠ t0 → s ≠ t1 → getSlotD hiN s = getSlotD hiC s) := by
  rcases hBds with ⟨hIdxLt, hLimLt, hBaseLt, hTgtLt, hAccLt, ht0Lt, ht1Lt⟩
  rcases hDisj with ⟨hILim, hIBase, hITgt, hIAcc, hLimAcc, hBaseAcc, hTgtAcc,
    ht0I, ht0Lim, ht0Base, ht0Tgt, ht0Acc, ht1I, ht1Lim, ht1Base, ht1Tgt, ht1Acc⟩
  let iC := getSlotD hiC sIdx; let ok0 := slotOk_of_lt hnsC ht0Lt
  let vC := ld4 mem (scanU32Addr (getSlotD hiC sBase) iC).toUSize hfitC hsz
  obtain ⟨st0, hpc1⟩ := sc_step_ld4x hwf hcode hs0 hpcC (sc_lt_add hst5) hsz hhiC
    ok0 (slotOk_of_lt hnsC hBaseLt) (slotOk_of_lt hnsC hIdxLt) hfitC
  obtain ⟨hi1, h1eq, hsz1, hhi1, hns1, hg1⟩ := sc_set_opaque (v := vC) rfl hhiC hnsC ok0
  rw [← h1eq] at st0; clear h1eq; have ok1_1 := slotOk_of_lt hns1 ht1Lt
  have ⟨okA1, okB1⟩ : Frame.SlotOk hi1 a1 ∧ Frame.SlotOk hi1 b1 := by
    rcases matchCommArg?_spec hm1 with ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩
    · exact ⟨slotOk_of_lt hns1 ht0Lt, slotOk_of_lt hns1 hTgtLt⟩
    · exact ⟨slotOk_of_lt hns1 hTgtLt, slotOk_of_lt hns1 ht0Lt⟩
  obtain ⟨st1, hpc2⟩ := sc_step_cmp0 hwf hcode hs1 hpc1 (sc_lt_add1 hst5) hsz hhi1 ok1_1 okA1 okB1
  have hCmpV : (getSlotD hi1 a1 == getSlotD hi1 b1) = (vC == getSlotD hiC sTarget) := by
    rcases matchCommArg?_spec hm1 with ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩
    · rw [hg1, ite_eq_left rfl, hg1, ite_eq_right ht0Tgt.symm]
    · rw [hg1, ite_eq_right ht0Tgt.symm, hg1, ite_eq_left rfl, u64_beq_comm]
  let bit : UInt64 := if vC == getSlotD hiC sTarget then 1 else 0; rw [hCmpV] at st1
  obtain ⟨hi2, h2eq, hsz2, hhi2, hns2, hg2⟩ := sc_set_opaque (v := bit) hsz1 hhiC hnsC ok1_1
  rw [← h2eq] at st1; clear h2eq; have okAcc_2 := slotOk_of_lt hns2 hAccLt
  have ⟨okA2, okB2⟩ : Frame.SlotOk hi2 a2 ∧ Frame.SlotOk hi2 b2 := by
    rcases matchCommArg?_spec hm2 with ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩
    · exact ⟨slotOk_of_lt hns2 ht1Lt, okAcc_2⟩
    · exact ⟨okAcc_2, slotOk_of_lt hns2 ht1Lt⟩
  obtain ⟨st2, hpc3⟩ := sc_step_or hwf hcode hs2 hpc2 (sc_lt_add1 hst5) hsz hhi2 okAcc_2 okA2 okB2
  have hAcc2 : getSlotD hi2 sAcc = getSlotD hiC sAcc := by
    rw [hg2, ite_eq_right ht1Acc.symm, hg1, ite_eq_right ht0Acc.symm]
  have hOrV : getSlotD hi2 a2 ||| getSlotD hi2 b2 =
      if vC == getSlotD hiC sTarget then getSlotD hiC sAcc ||| 1 else getSlotD hiC sAcc := by
    rcases matchCommArg?_spec hm2 with ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩ <;>
      (rw [hAcc2, hg2, ite_eq_left rfl]; dsimp only [bit];
       by_cases h : (vC == getSlotD hiC sTarget) = true <;> simp [h, UInt64.or_comm])
  let accN := if vC == getSlotD hiC sTarget then getSlotD hiC sAcc ||| 1 else getSlotD hiC sAcc
  rw [hOrV] at st2
  obtain ⟨hi3, h3eq, hsz3, hhi3, hns3, hg3⟩ := sc_set_opaque (v := accN) hsz2 hhiC hnsC okAcc_2
  rw [← h3eq] at st2; clear h3eq; have okIdx_3 := slotOk_of_lt hns3 hIdxLt
  obtain ⟨st3, hpc4⟩ := sc_step_addI1 hwf hcode hs3 hpc3 (sc_lt_add1 hst5) hsz hhi3 okIdx_3 okIdx_3
  have hIdx3 : getSlotD hi3 sIdx = iC := by
    rw [hg3, ite_eq_right hIAcc, hg2, ite_eq_right ht1I.symm, hg1, ite_eq_right ht0I.symm]
  rw [hIdx3, sc_mask_step hidx32, (stepScanIdx_eq_add1 hnw).1] at st3
  obtain ⟨hi4, h4eq, hsz4, hhi4, hns4, hg4⟩ := sc_set_opaque (v := iC + 1) hsz3 hhiC hnsC okIdx_3
  rw [← h4eq] at st3; clear h4eq
  obtain ⟨st4, hpc5⟩ := sc_step_jult hwf hcode hs4 hpc4 hst5 hsz hhi4
    (slotOk_of_lt hns4 hIdxLt) (slotOk_of_lt hns4 hLimLt)
  have hIdx4 : getSlotD hi4 sIdx = iC + 1 := (hg4 sIdx).trans (ite_eq_left rfl)
  have hpres4 : ∀ s : Slot, s ≠ sIdx → s ≠ sAcc → s ≠ t0 → s ≠ t1 →
      getSlotD hi4 s = getSlotD hiC s := fun s hI hA h0 h1 => by
    rw [hg4, ite_eq_right hI, hg3, ite_eq_right hA, hg2, ite_eq_right h1, hg1, ite_eq_right h0]
  have hLim4 : getSlotD hi4 sLim = getSlotD hiC sLim :=
    hpres4 sLim hILim.symm hLimAcc ht0Lim.symm ht1Lim.symm
  rw [hIdx4, hLim4] at st4
  refine ⟨if iC + 1 < getSlotD hiC sLim then backPc.toUSize else pcC + 1 + 1 + 1 + 1 + 1,
    hi4, by by_cases hlt : iC + 1 < getSlotD hiC sLim <;>
      simp [iC, hlt, UInt32.toNat_toUSize, hBackEq, hpc5],
    (((st0.trans st1).trans st2).trans st3).trans st4, hsz4, hIdx4,
    (hg4 sAcc).trans ((ite_eq_right hIAcc.symm).trans ((hg3 sAcc).trans (ite_eq_left rfl))),
    hLim4, hpres4 sBase hIBase.symm hBaseAcc ht0Base.symm ht1Base.symm,
    hpres4 sTarget hITgt.symm hTgtAcc ht0Tgt.symm ht1Tgt.symm, hpres4⟩
public theorem sk_isNeSent_false_of_lt64 {d : ScanU32ShlEqDesc} (h : d.sh.toNat < 64) :
    d.isNeSent = false := by
  unfold ScanU32ShlEqDesc.isNeSent; rw [beq_eq_false_iff_ne]; intro heq
  rw [heq] at h; exact absurd h (by decide)
private abbrev sc_step_jneI := @kp_step_jneI
private theorem checkScanU32NeSentAt_unpack {fn : FnInfo} {slice : Array Instr}
    {liveIn : Array (Array Bool)} {st : Nat} {desc : ScanU32ShlEqDesc} {R : Prop}
    (hchk : checkScanU32NeSentAt fn slice liveIn st = some desc)
    (k : ∀ (sIdx sLim sVal sBase : Slot) (bodyPc exitPc backPc : UInt32) (sent : UInt64),
      st + 4 < slice.size → fn.entry.toNat ≤ exitPc.toNat →
      bodyPc.toNat = fn.entry.toNat + st + 2 → backPc.toNat = fn.entry.toNat + st →
      slice[st]? = some (.incjlt sIdx sLim bodyPc) → slice[st + 1]? = some (.jmp exitPc) →
      slice[st + 2]? = some (.ld4x sVal sBase sIdx 0 0xffffffff) →
      slice[st + 3]? = some (.jneI sVal sent backPc) →
      (let ns := fn.numSlots.toNat; let exitOff := exitPc.toNat - fn.entry.toNat
       let foundLive := liveIn.getD (st + 4) #[]; let exitLive := liveIn.getD exitOff #[]
       exitOff < slice.size && foundLive.size == ns && exitLive.size == ns &&
       sIdx.toNat < ns && sLim.toNat < ns && sBase.toNat < ns && sVal.toNat < ns &&
       sIdx != sLim && sIdx != sBase && sIdx != sVal &&
       sLim != sBase && sLim != sVal && sBase != sVal &&
       !(foundLive.getD sVal.toNat false) && !(exitLive.getD sVal.toNat false)) = true →
      desc = { sIdx, sLim, sBase, sTarget := sIdx, sh := 0x40, maskSh := sent,
               idx32 := false, isRotated := false, headerOff := st, foundOff := st + 4,
               exitOff := exitPc.toNat - fn.entry.toNat, postInc := false } → R) : R := by
  unfold checkScanU32NeSentAt at hchk; dsimp only at hchk
  obtain ⟨hst4, hchk0⟩ := km_prop_ite hchk; clear hchk
  unfold checkScanU32NeSentAt.match_1 at hchk0; dsimp only at hchk0
  refine sp_incjlt hchk0 fun sIdx sLim bodyPc hs0 hchk0 =>
    sp_some hchk0 fun _ hv1 hchk0 => sp_jmp_ins hchk0 fun exitPc he1 hchk0 =>
    sp_ld4x hchk0 fun sVal sBase sIdx0 _ _ hs2 hchk0 =>
      dite_ndrec_cps hchk0 fun hd2 hchk0 => dite_ndrec_cps hchk0 fun hm2 hchk0 =>
    sp_jneI hchk0 fun sVal1 sent backPc hs3 hchk0 => ?_
  have hs1 := he1 ▸ hv1; have hs2 := hd2 ▸ hm2 ▸ hs2
  obtain ⟨hr1, hchk1⟩ := km_ite_bind hchk0; clear hchk0
  refine and5_elim hr1 fun hExLe hBodyEq hBackEq hsIdx0 hsVal1 => ?_
  rcases (beq_iff_eq.mp hsIdx0).symm with rfl; rcases (beq_iff_eq.mp hsVal1).symm with rfl
  obtain ⟨hr2, hchkEq⟩ := km_ite_some hchk1; clear hchk1
  exact k sIdx sLim sVal sBase bodyPc exitPc backPc sent hst4 (of_decide_eq_true hExLe)
    (beq_iff_eq.mp hBodyEq) (beq_iff_eq.mp hBackEq) hs0 hs1 hs2 hs3 hr2 hchkEq.symm
/-- Soundness of top-tested `checkScanU32NeSentAt` (`<= std3`). -/
public theorem checkScanU32NeSentAt_sound {P : Prog} {fn : FnInfo} {slice : Array Instr}
    {liveIn : Array (Array Bool)} {st : Nat} {desc : ScanU32ShlEqDesc}
    {pc : USize} {hi hi' mem : ByteArray} {bank : CallBank} {nextOff : Nat}
    (hwf : Prog.wf P = true) (hcode : SkCode P fn slice)
    (hsz : mem.size < USize.size) (hhi : hi.size < USize.size)
    (hns : fn.numSlots.toNat * 8 ≤ hi.size) (hbank : CallBankOk bank)
    (hpc : pc.toNat = fn.entry.toNat + desc.headerOff)
    (hchk : checkScanU32NeSentAt fn slice liveIn st = some desc)
    (hexec : execScanU32ShlEqHi desc hi mem hhi = some (nextOff, hi')) :
    ∃ pcEnd hiEnd,
      pcEnd.toNat = fn.entry.toNat + nextOff ∧
      PackedStepRel P ⟨pc, hi, mem, bank⟩ (.next pcEnd hiEnd mem bank) ∧
      FrameLiveAgree fn.numSlots (liveIn.getD nextOff #[]) hiEnd hi' := by
  refine checkScanU32NeSentAt_unpack hchk fun sIdx sLim sVal sBase bodyPc exitPc backPc sent
    hst4 hExLe hBodyEq hBackEq hs0 hs1 hs2 hs3 hr2 hchkEq => ?_
  rw [hchkEq] at hpc hexec; dsimp only at hpc hr2
  refine and8_elim hr2 fun hr2' hIBase hIVal hLimBase hLimVal hBaseVal hValFnd hValEx =>
    and8_elim hr2' fun hExLt hFndSz hExSz hIdxLt hLimLt hBaseLt hValLt hILim => ?_
  have hExLt := dec_mp hExLt; have hFndSz := eq_mp hFndSz; have hExSz := eq_mp hExSz
  have hIdxLt := dec_mp hIdxLt; have hLimLt := dec_mp hLimLt; have hBaseLt := dec_mp hBaseLt
  have hValLt := dec_mp hValLt; have hILim := ne_mp hILim; have hIBase := ne_mp hIBase
  have hIVal := ne_mp hIVal; have hLimBase := ne_mp hLimBase; have hLimVal := ne_mp hLimVal
  have hBaseVal := ne_mp hBaseVal; have hValFnd := not_mp hValFnd; have hValEx := not_mp hValEx
  have hOkIdx : sIdx.toNat * 8 + 7 < hi.size := slotOk_of_lt hns hIdxLt
  have hOkLim : sLim.toNat * 8 + 7 < hi.size := slotOk_of_lt hns hLimLt
  have hOkBase : sBase.toNat * 8 + 7 < hi.size := slotOk_of_lt hns hBaseLt
  unfold execScanU32ShlEqHi execScanU32ShlEqStep at hexec
  dsimp only [ScanU32ShlEqDesc.isAndNz, ScanU32ShlEqDesc.isNeSent] at hexec
  rw [dite_eq_left hOkIdx, dite_eq_left hOkLim, dite_eq_left hOkBase, dite_eq_left hOkIdx] at hexec
  have hnotAnd : (((0x40 : UInt8) &&& 0x80) != 0) = false := by decide
  have hisNe : ((0x40 : UInt8) == 0x40) = true := rfl
  simp only [hnotAnd, hisNe, Bool.false_eq_true, ↓reduceIte] at hexec
  by_cases hnw0 : Frame.get hi sIdx hOkIdx hhi < 0xffffffffffffffff; rotate_left
  · simp [hnw0] at hexec
  simp only [hnw0, ↓reduceIte] at hexec
  cases hrun : scanU32ShlEq false false 0 0xffffffff (Frame.get hi sIdx hOkIdx hhi + 1)
      (Frame.get hi sLim hOkLim hhi) (Frame.get hi sBase hOkBase hhi) sent mem with
  | none => rw [hrun] at hexec; cases hexec
  | some res =>
    rcases res with ⟨found, iFinal⟩; rw [hrun] at hexec
    simp only [Option.some.injEq, Prod.mk.injEq] at hexec; rcases hexec with ⟨rfl, hhi'Eq⟩
    obtain ⟨st0, hpc1⟩ := sc_step_incjlt hwf hcode hs0 hpc (sc_lt_add hst4) hsz hhi
      hOkIdx hOkLim hILim
    obtain ⟨hi0, hhi0Def⟩ : ∃ x, x = Frame.set hi sIdx (getSlotD hi sIdx + 1) hOkIdx hhi := ⟨_, rfl⟩
    rw [← hhi0Def] at st0; have hsz0 : hi0.size = hi.size := hhi0Def ▸ Frame.set_size ..
    have hi1Eq := congrArg (· + 1) (getSlotD_eq hOkIdx hhi).symm
    unfold scanU32ShlEq at hrun; split at hrun; rotate_left; cases hrun; rename_i hBdsChk
    simp only [Bool.false_eq_true, ↓reduceDIte] at hrun
    by_cases hlt0 : Frame.get hi sIdx hOkIdx hhi + 1 < Frame.get hi sLim hOkLim hhi
    · simp only [hlt0, ↓reduceDIte, Option.some.injEq] at hrun
      have hlt0' : getSlotD hi sIdx + 1 < getSlotD hi sLim := by
        rwa [getSlotD_eq hOkIdx hhi, getSlotD_eq hOkLim hhi]
      simp only [hlt0', ↓reduceIte] at st0
      have hokRg : scanRange4OkU64 mem.size.toUInt64 (Frame.get hi sIdx hOkIdx hhi + 1)
          (Frame.get hi sLim hOkLim hhi) (Frame.get hi sBase hOkBase hhi) = true := by
        simpa [checkScanU32ShlEqBounds, hsz, decide_eq_true hlt0, scanMemU64Size_eq_toUInt64 hsz,
          Bool.and_eq_true] using hBdsChk
      have hfit : (getSlotD hi sBase).toNat + (getSlotD hi sLim).toNat * 4 ≤ mem.size := by
        rw [getSlotD_eq hOkBase hhi, getSlotD_eq hOkLim hhi]
        exact scanRange4OkU64_fit hsz hlt0 hokRg
      have hCore : ∀ (n : Nat) (pcC : USize) (hiC : ByteArray) (i : UInt64),
          hiC.size = hi.size → pcC.toNat = fn.entry.toNat + (st + 2) → getSlotD hiC sIdx = i →
          getSlotD hiC sLim = getSlotD hi sLim → getSlotD hiC sBase = getSlotD hi sBase →
          i < getSlotD hi sLim → (getSlotD hi sLim).toNat - i.toNat ≤ n →
          ∃ pcE hiE, pcE.toNat = fn.entry.toNat +
              (if (scanU32ShlEqCore (getSlotD hi sBase) sent 0xffffffff
                  (getSlotD hi sLim) 0 mem hsz hfit i).1
               then st + 4 else exitPc.toNat - fn.entry.toNat) ∧
            LocalSteps P pcC hiC mem pcE hiE mem ∧ hiE.size = hi.size ∧
            getSlotD hiE sIdx = (scanU32ShlEqCore (getSlotD hi sBase) sent 0xffffffff
              (getSlotD hi sLim) 0 mem hsz hfit i).2 ∧
            (∀ s : Slot, s ≠ sIdx → s ≠ sVal → getSlotD hiE s = getSlotD hiC s) := by
        intro n; induction n with
        | zero =>
          intro _ _ _ _ _ _ _ _ hltC hle
          exact absurd (UInt64.lt_iff_toNat_lt.mp hltC)
            (Nat.not_lt_of_ge (Nat.le_of_sub_eq_zero (Nat.eq_zero_of_le_zero hle)))
        | succ m ih =>
          intro pcC hiC i hszC hpcC hiC_eq hLimC hBaseC hltC hle
          have hhiC : hiC.size < USize.size := hszC ▸ hhi
          have hnsC : fn.numSlots.toNat * 8 ≤ hiC.size := hszC ▸ hns
          have hfitC : (scanU32Addr (getSlotD hiC sBase) (getSlotD hiC sIdx)).toUSize.toNat + 3 <
              mem.size := by rw [hBaseC, hiC_eq]; exact scanRange4_addr_ok hfit hsz hltC
          have okVal := slotOk_of_lt hnsC hValLt
          obtain ⟨stL, hpc3⟩ := sc_step_ld4x hwf hcode hs2 hpcC (sc_lt_add1 hst4) hsz hhiC
            okVal (slotOk_of_lt hnsC hBaseLt) (slotOk_of_lt hnsC hIdxLt) hfitC
          let vC := ld4 mem (scanU32Addr (getSlotD hi sBase) i).toUSize
            (scanRange4_addr_ok hfit hsz hltC) hsz
          rw [show ld4 mem (scanU32Addr (getSlotD hiC sBase) (getSlotD hiC sIdx)).toUSize
            hfitC hsz = vC from ld4_off_congr (by rw [hBaseC, hiC_eq]) hfitC _] at stL
          obtain ⟨hiA, hhiADef, hszA, hhiA, hnsA, hgA⟩ := sc_set_opaque (v := vC) hszC hhi hns okVal
          rw [← hhiADef] at stL; clear hhiADef
          obtain ⟨stJ, hpc4⟩ := sc_step_jneI hwf hcode hs3 hpc3 hst4 hsz hhiA
            (slotOk_of_lt hnsA hValLt)
          have hAV : getSlotD hiA sVal = vC := (hgA sVal).trans (ite_eq_left rfl)
          have hAI : getSlotD hiA sIdx = i := (hgA sIdx).trans ((ite_eq_right hIVal).trans hiC_eq)
          have hAL := (hgA sLim).trans ((ite_eq_right hLimVal).trans hLimC)
          have hAB := (hgA sBase).trans ((ite_eq_right hBaseVal).trans hBaseC)
          have hAP : ∀ s : Slot, s ≠ sVal → getSlotD hiA s = getSlotD hiC s :=
            fun s hV => by rw [hgA, ite_eq_right hV]
          rw [hAV] at stJ; rw [scanU32ShlEqCore_eq_unfold]; simp only [hltC, ↓reduceDIte]
          rw [sc_shl0_u32_ld4]; by_cases heq : (vC == sent) = true
          · rw [show (vC != sent) = false by rw [bne_eq_false_iff_eq]; exact beq_iff_eq.mp heq]
              at stJ
            dsimp only [vC] at heq; simp only [heq, Bool.false_eq_true, ↓reduceIte] at stJ ⊢
            exact ⟨pcC + 1 + 1, hiA, hpc4, stL.trans stJ, hszA, hAI, fun s _ hV => hAP s hV⟩
          · have heqF := Bool.eq_false_iff.mpr heq
            rw [show (vC != sent) = true from bne_iff_ne.mpr (beq_eq_false_iff_ne.mp heqF)] at stJ
            dsimp only [vC] at heqF; simp only [heqF, Bool.false_eq_true, ↓reduceIte] at stJ ⊢
            have okIA := slotOk_of_lt hnsA hIdxLt
            obtain ⟨stI, hpcB1⟩ := sc_step_incjlt hwf hcode hs0
              (by rw [UInt32.toNat_toUSize]; exact hBackEq) (sc_lt_add hst4) hsz hhiA
              okIA (slotOk_of_lt hnsA hLimLt) hILim
            rw [hAI, hAL] at stI
            obtain ⟨hiB, hhiBDef, hszB, hhiB, _, hgB⟩ :=
              sc_set_opaque (v := i + 1) hszA hhi hns okIA
            rw [← hhiBDef] at stI; clear hhiBDef
            have hBI : getSlotD hiB sIdx = i + 1 := by rw [hgB, ite_eq_left rfl]
            have hBP : ∀ s : Slot, s ≠ sIdx → s ≠ sVal → getSlotD hiB s = getSlotD hiC s :=
              fun s hI hV => by rw [hgB, ite_eq_right hI, hAP s hV]
            by_cases hNext : i + 1 < getSlotD hi sLim
            · rw [ite_eq_left hNext] at stI
              obtain ⟨pcE, hiE, hpcE, stR, hszE, hIE, hPE⟩ := ih bodyPc.toUSize hiB (i + 1) hszB
                (by rw [UInt32.toNat_toUSize]; exact hBodyEq) hBI
                (by rw [hgB, ite_eq_right hILim.symm, hAL])
                (by rw [hgB, ite_eq_right hIBase.symm, hAB])
                hNext (u64_lt_nat_sub1_le hltC hle)
              exact ⟨pcE, hiE, hpcE, ((stL.trans stJ).trans stI).trans stR, hszE, hIE,
                fun s hI hV => (hPE s hI hV).trans (hBP s hI hV)⟩
            · simp only [hNext, ↓reduceIte] at stI
              have stJmp := sc_step_jmp hcode hs1 hpcB1 hsz hhiB
              have hDone : scanU32ShlEqCore (getSlotD hi sBase) sent 0xffffffff
                  (getSlotD hi sLim) 0 mem hsz hfit (i + 1) = (false, i + 1) := by
                rw [scanU32ShlEqCore_eq_unfold]; simp [hNext]
              rw [hDone]; simp only [Bool.false_eq_true, ↓reduceIte]
              exact ⟨exitPc.toUSize, hiB,
                by rw [UInt32.toNat_toUSize]; exact (Nat.add_sub_of_le hExLe).symm,
                ((stL.trans stJ).trans stI).trans stJmp, hszB, hBI, hBP⟩
      obtain ⟨pcE, hiE, hpcE, stLoop, hszE, hIE, hPE⟩ :=
        hCore _ bodyPc.toUSize hi0 (getSlotD hi sIdx + 1) hsz0
          (by rw [UInt32.toNat_toUSize]; exact hBodyEq) (hhi0Def ▸ getSlotD_set_same hOkIdx hhi)
          (hhi0Def ▸ getSlotD_set_ne hOkIdx hhi hILim.symm)
          (hhi0Def ▸ getSlotD_set_ne hOkIdx hhi hIBase.symm) hlt0' (Nat.le_refl _)
      have hCoreEq : ∀ p1,
          scanU32ShlEqCore (Frame.get hi sBase hOkBase hhi) sent 0xffffffff
            (Frame.get hi sLim hOkLim hhi) 0 mem hsz p1 (Frame.get hi sIdx hOkIdx hhi + 1) =
          scanU32ShlEqCore (getSlotD hi sBase) sent 0xffffffff
            (getSlotD hi sLim) 0 mem hsz hfit (getSlotD hi sIdx + 1) := fun _ => by
        simp only [getSlotD_eq hOkBase hhi, getSlotD_eq hOkLim hhi, getSlotD_eq hOkIdx hhi]
      rw [hCoreEq] at hrun; rw [congrArg Prod.fst hrun] at hpcE; rw [congrArg Prod.snd hrun] at hIE
      have hRowSz : (liveIn.getD (if found then st + 4 else exitPc.toNat - fn.entry.toNat) #[]).size
          = fn.numSlots.toNat := by cases found; exact hExSz; exact hFndSz
      have hszF : (Frame.set hi sIdx iFinal hOkIdx hhi).size = hi.size := Frame.set_size ..
      refine ⟨pcE, hiE, hpcE, (st0.trans stLoop).toPackedStepRel hbank,
        hhi'Eq ▸ sc_frameLiveAgree_of_getSlotD hRowSz (hszE ▸ hns) (hszE ▸ hhi)
          (hszF ▸ hns) (hszF ▸ hhi) fun s _ hlv => ?_⟩
      by_cases hI : s = sIdx; · subst hI; rw [hIE, getSlotD_set_same hOkIdx hhi]
      rw [getSlotD_set_ne hOkIdx hhi hI]
      have hV : s ≠ sVal := fun h => by
        subst h; cases found <;> simp only [Bool.false_eq_true, ↓reduceIte] at hlv
        · rw [hValEx] at hlv; cases hlv
        · rw [hValFnd] at hlv; cases hlv
      exact (hPE s hI hV).trans (hhi0Def ▸ getSlotD_set_ne hOkIdx hhi hI)
    · simp only [hlt0, ↓reduceDIte, Option.some.injEq, Prod.mk.injEq] at hrun
      rcases hrun with ⟨rfl, rfl⟩
      have hlt0' : ¬ (getSlotD hi sIdx + 1 < getSlotD hi sLim) := by
        rwa [getSlotD_eq hOkIdx hhi, getSlotD_eq hOkLim hhi]
      simp only [hlt0', ↓reduceIte] at st0; have st1 := sc_step_jmp hcode hs1 hpc1 hsz (hsz0 ▸ hhi)
      have hszF : (Frame.set hi sIdx (Frame.get hi sIdx hOkIdx hhi + 1) hOkIdx hhi).size =
          hi.size := Frame.set_size ..
      refine ⟨exitPc.toUSize, hi0,
        by rw [UInt32.toNat_toUSize]; exact (Nat.add_sub_of_le hExLe).symm,
        (st0.trans st1).toPackedStepRel hbank,
        hhi'Eq ▸ sc_frameLiveAgree_of_getSlotD hExSz (hsz0 ▸ hns) (hsz0 ▸ hhi)
          (hszF ▸ hns) (hszF ▸ hhi) fun s _ _ => ?_⟩
      rw [hhi0Def, hi1Eq]
end LeanQbe.T.FastInterp
