/-
Copyright (c) 2026 LeanQbe contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.FastInterp.ScanKernel
public import LeanQbe.T.FastInterp.ScanKernelRefLemmas
public import LeanQbe.T.FastInterp.MemLemmas
public import LeanQbe.T.FastInterp.FrameLemmas
public import LeanQbe.T.FastInterp.FuseLiveLemmas
public import LeanQbe.T.FastInterp.AVMFrameLemmas
public import LeanQbe.T.FastInterp.KernelProofBase

/-!
# Bytecode Soundness for `scanU8ParseDec` (`LeanQbe.T.FastInterp.ScanKernelDecLemmas`)

Establishes `checkScanU8DecAt_sound` and `scanU8Dec_concrete_equiv` (`<= std3`, `0` sorry).
-/

namespace LeanQbe.T.FastInterp

open LeanQbe.T
set_option autoImplicit false

public theorem sc_none_elim {α : Type} {P : Prop} {d : α} (h : (none : Option α) = some d) : P :=
  nomatch h
public theorem sc_ite_none {c : Bool} {α : Type} {e : Option α} {d : α}
    (h : (if c then none else e) = some d) : c = false ∧ e = some d := by
  cases c with | true => cases h | false => exact ⟨rfl, h⟩
public theorem sc_ite_bind {c : Bool} {α : Type} {t : Option α} {d : α}
    (h : (if c then t else none) = some d) : c = true ∧ t = some d := by
  cases c with | false => cases h | true => exact ⟨rfl, h⟩
public theorem sc_prop_ite {P : Prop} [Decidable P] {α : Type} {t : Option α} {d : α}
    (h : (if P then t else none) = some d) : P ∧ t = some d := by
  by_cases hp : P
  · rw [ite_eq_left hp] at h; exact ⟨hp, h⟩
  · rw [ite_eq_right hp] at h; cases h
public theorem sc_ite_some {c : Bool} {α : Type} {x y : α}
    (h : (if c then some x else none) = some y) : c = true ∧ x = y := by
  cases c with | false => cases h | true => exact ⟨rfl, Option.some.inj h⟩
public theorem sc_peel_opt {α β : Type} {f : Option α → Option β} {x : Option α} {d : β}
    {R : Prop} (hn : f none = none) (k : ∀ v, x = some v → f (some v) = some d → R) :
    ∀ o, x = o → f o = some d → R := by
  rintro (_ | v) rfl h; · rw [hn] at h; cases h
  exact k v rfl h
public theorem sc_dn {α : Type} {Q : Prop} [Decidable Q] {t : Q → Option α}
    (h : ∀ (hq : Q), t hq = none) : dite Q t (fun _ => none) = none :=
  if hq : Q then (dite_eq_left hq).trans (h hq) else dite_eq_right hq
public theorem sc_peel_g {α β : Type} {f : Option Instr → Option α} {x : Option Instr} {d : α}
    {R : Prop} (p : Instr → Option β) (hn : f none = none)
    (hd : ∀ ins, p ins = none → f (some ins) = none)
    (k : ∀ ins v, x = some ins → p ins = some v → f (some ins) = some d → R) :
    ∀ o, x = o → f o = some d → R := by
  rintro (_ | ins) rfl h; · rw [hn] at h; cases h
  cases hp : p ins with
  | none => rw [hd ins hp] at h; cases h | some v => exact k ins v rfl hp h
public theorem sc_eq1 {α β : Type} {a b : α} [BEq α] [LawfulBEq α] {x y : β}
    (h : (if a == b then some x else none) = some y) : a = b ∧ x = y :=
  let ⟨hc, hq⟩ := sc_ite_some h; ⟨beq_iff_eq.mp hc, hq⟩
private theorem sc_eq2 {α β γ : Type} {a b : α} [BEq α] [LawfulBEq α]
    {c d : γ} [BEq γ] [LawfulBEq γ] {x y : β}
    (h : (if (a == b && c == d) then some x else none) = some y) : (a = b ∧ c = d) ∧ x = y :=
  let ⟨hc, hq⟩ := sc_ite_some h; let ⟨h1, h2⟩ := Bool.and_eq_true .. |>.mp hc
  ⟨⟨beq_iff_eq.mp h1, beq_iff_eq.mp h2⟩, hq⟩
public abbrev scAny (i : Instr) : Option Instr := some i
public theorem scAny_eq {i j : Instr} (h : scAny i = some j) : i = j := Option.some.inj h
public abbrev scLd1_255 : Instr → Option (Slot × Slot)
  | .ld1 d a m => if m == 255 then some (d, a) else none | _ => none
public theorem scLd1_255_eq {i d a} : scLd1_255 i = some (d, a) → i = .ld1 d a 255 := by
  (induction i <;> intro h <;> try exact sc_none_elim h); obtain ⟨rfl, ⟨⟩⟩ := sc_eq1 h; rfl
public abbrev scSubI64 (k : UInt64) : Instr → Option (Slot × Slot)
  | .subI d a imm m => if imm == k && m == 0xffffffffffffffff then some (d, a) else none | _ => none
public theorem scSubI64_eq {k : UInt64} {i d a} :
    scSubI64 k i = some (d, a) → i = .subI d a k 0xffffffffffffffff := by
  (induction i <;> intro h <;> try exact sc_none_elim h); obtain ⟨⟨rfl, rfl⟩, ⟨⟩⟩ := sc_eq2 h; rfl
public abbrev scCmpI_ci (c0 : CmpCode) (imm0 : UInt64) : Instr → Option (Slot × Slot × UInt8)
  | .cmpI c d a imm sh => if c == c0 && imm == imm0 then some (d, a, sh) else none | _ => none
public theorem scCmpI_ci_eq {c0 : CmpCode} {imm0 : UInt64} {i d a sh} :
    scCmpI_ci c0 imm0 i = some (d, a, sh) → i = .cmpI c0 d a imm0 sh := by
  (induction i <;> intro h <;> try exact sc_none_elim h); obtain ⟨⟨rfl, rfl⟩, ⟨⟩⟩ := sc_eq2 h; rfl
private abbrev scCmpI_c (c0 : CmpCode) : Instr → Option (Slot × Slot × UInt64 × UInt8)
  | .cmpI c d a imm sh => if c == c0 then some (d, a, imm, sh) else none | _ => none
private theorem scCmpI_c_eq {c0 : CmpCode} {i d a imm sh} :
    scCmpI_c c0 i = some (d, a, imm, sh) → i = .cmpI c0 d a imm sh := by
  (induction i <;> intro h <;> try exact sc_none_elim h); obtain ⟨rfl, ⟨⟩⟩ := sc_eq1 h; rfl
public abbrev scJnz : Instr → Option (Slot × UInt32) | .jnz c t => some (c, t) | _ => none
public theorem scJnz_eq {i c t} : scJnz i = some (c, t) → i = .jnz c t := by
  (induction i <;> intro h <;> try exact sc_none_elim h); obtain ⟨⟩ := Option.some.inj h; rfl
private abbrev scMulI10 : Instr → Option (Slot × Slot)
  | .mulI d a k m => if k == 10 && m == 0xffffffffffffffff then some (d, a) else none | _ => none
private theorem scMulI10_eq {i d a} :
    scMulI10 i = some (d, a) → i = .mulI d a 10 0xffffffffffffffff := by
  (induction i <;> intro h <;> try exact sc_none_elim h); obtain ⟨⟨rfl, rfl⟩, ⟨⟩⟩ := sc_eq2 h; rfl
private abbrev scAddM64 : Instr → Option (Slot × Slot × Slot)
  | .addM d a b m => if m == 0xffffffffffffffff then some (d, a, b) else none | _ => none
private theorem scAddM64_eq {i d a b} :
    scAddM64 i = some (d, a, b) → i = .addM d a b 0xffffffffffffffff := by
  (induction i <;> intro h <;> try exact sc_none_elim h); obtain ⟨rfl, ⟨⟩⟩ := sc_eq1 h; rfl
private abbrev scJeqI0 : Instr → Option (Slot × UInt32)
  | .jeqI a imm t => if imm == 0 then some (a, t) else none | _ => none
private theorem scJeqI0_eq {i a t} : scJeqI0 i = some (a, t) → i = .jeqI a 0 t := by
  (induction i <;> intro h <;> try exact sc_none_elim h); obtain ⟨rfl, ⟨⟩⟩ := sc_eq1 h; rfl
public abbrev scAddI1_64 : Instr → Option (Slot × Slot)
  | .addI d a k m => if k == 1 && m == 0xffffffffffffffff then some (d, a) else none | _ => none
public theorem scAddI1_64_eq {i d a} :
    scAddI1_64 i = some (d, a) → i = .addI d a 1 0xffffffffffffffff := by
  (induction i <;> intro h <;> try exact sc_none_elim h); obtain ⟨⟨rfl, rfl⟩, ⟨⟩⟩ := sc_eq2 h; rfl
public abbrev scJmp : Instr → Option UInt32 | .jmp t => some t | _ => none
public theorem scJmp_eq {i t} : scJmp i = some t → i = .jmp t := by
  (induction i <;> intro h <;> try exact sc_none_elim h); obtain ⟨⟩ := Option.some.inj h; rfl
public abbrev scJeq : Instr → Option (Slot × Slot × UInt32)
  | .jeq a b t => some (a, b, t) | _ => none
public theorem scJeq_eq {i a b t} : scJeq i = some (a, b, t) → i = .jeq a b t := by
  (induction i <;> intro h <;> try exact sc_none_elim h); obtain ⟨⟩ := Option.some.inj h; rfl
private abbrev scAnd : Instr → Option (Slot × Slot × Slot)
  | .and d a b => some (d, a, b) | _ => none
private theorem scAnd_eq {i d a b} : scAnd i = some (d, a, b) → i = .and d a b := by
  (induction i <;> intro h <;> try exact sc_none_elim h); obtain ⟨⟩ := Option.some.inj h; rfl
public abbrev scOr : Instr → Option (Slot × Slot × Slot) | .or d a b => some (d, a, b) | _ => none
public theorem scOr_eq {i d a b} : scOr i = some (d, a, b) → i = .or d a b := by
  (induction i <;> intro h <;> try exact sc_none_elim h); obtain ⟨⟩ := Option.some.inj h; rfl
private abbrev scIncjlt : Instr → Option (Slot × Slot × UInt32)
  | .incjlt a b t => some (a, b, t) | _ => none
private theorem scIncjlt_eq {i a b t} : scIncjlt i = some (a, b, t) → i = .incjlt a b t := by
  (induction i <;> intro h <;> try exact sc_none_elim h); obtain ⟨⟩ := Option.some.inj h; rfl
public abbrev scLd4x0 : Instr → Option (Slot × Slot × Slot)
  | .ld4x d b j dp m => if dp == 0 && m == 0xffffffff then some (d, b, j) else none | _ => none
public theorem scLd4x0_eq {i d b j} :
    scLd4x0 i = some (d, b, j) → i = .ld4x d b j 0 0xffffffff := by
  (induction i <;> intro h <;> try exact sc_none_elim h); obtain ⟨⟨rfl, rfl⟩, ⟨⟩⟩ := sc_eq2 h; rfl
private abbrev scJneI : Instr → Option (Slot × UInt64 × UInt32)
  | .jneI a imm t => some (a, imm, t) | _ => none
private theorem scJneI_eq {i a imm t} : scJneI i = some (a, imm, t) → i = .jneI a imm t := by
  (induction i <;> intro h <;> try exact sc_none_elim h); obtain ⟨⟩ := Option.some.inj h; rfl
local macro "sc_pg " e:term " , " p:term " , " peq:term " => "
    v:rintroPat " , " h:ident : tactic =>
  `(tactic| ((try dsimp only); generalize h_g : $e = o_g; revert o_g h_g
             refine sc_peel_g $p (Eq.refl none)
               (by intro ins; induction ins <;> intro hp <;>
                   first | exact Eq.refl none |
                     (repeat' (first | exact sc_none_elim hp.symm |
                                 (apply sc_dn; intro h_eq; subst h_eq)))) ?_
             rintro ins_g $v $h:ident hp_g; have he_g := $peq hp_g; subst ins_g; clear hp_g))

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

private structure ScanU8DecIterContract (P : Prog) (fn : FnInfo) (liveIn : Array (Array Bool))
    (desc : ScanU8DecDesc) : Prop where
  (sPLt : desc.sP.toNat < fn.numSlots.toNat) (sValLt : desc.sVal.toNat < fn.numSlots.toNat)
  (sCLt : desc.sC.toNat < fn.numSlots.toNat) (sDLt : desc.sD.toNat < fn.numSlots.toNat)
  (sPNeVal : desc.sP ≠ desc.sVal) (sPNeC : desc.sP ≠ desc.sC) (sPNeD : desc.sP ≠ desc.sD)
  (sValNeC : desc.sVal ≠ desc.sC) (sValNeD : desc.sVal ≠ desc.sD) (sCNeD : desc.sC ≠ desc.sD)
  (nonDigLiveSz : (liveIn.getD desc.nonDigOff #[]).size = fn.numSlots.toNat)
  (ovfLiveSz : (liveIn.getD desc.ovfOff #[]).size = fn.numSlots.toNat)
  (eofLiveSz : (liveIn.getD desc.eofOff #[]).size = fn.numSlots.toNat)
  eofStep : desc.isRotated = false → ∀ s : AVM.State, s.pc = fn.entry.toNat + desc.headerOff →
    s.frame.length = fn.numSlots.toNat →
    AVM.frameGet s.frame desc.sP = AVM.frameGet s.frame desc.sEnd →
    ∃ k s1, 0 < k ∧ (∀ r, AVM.run P (k + r) s = AVM.run P r s1) ∧
      s1.pc = fn.entry.toNat + desc.eofOff ∧ s1.mem = s.mem ∧
      s1.stk = s.stk ∧ s1.retCount = s.retCount ∧ s1.frame = s.frame
  iter : ∀ s : AVM.State, s.pc = fn.entry.toNat + desc.headerOff →
    s.frame.length = fn.numSlots.toNat →
    AVM.frameGet s.frame desc.sP < AVM.frameGet s.frame desc.sEnd →
    ScanU8DecStep P fn liveIn desc.sP desc.sEnd desc.sVal desc.sC desc.sD desc.lim desc.isRotated
      desc.headerOff desc.nonDigOff desc.ovfOff desc.eofOff s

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
  let f1 := AVM.frameSet s.frame sC c; let e0 := fn.entry.toNat
  let s1 : AVM.State := { s with pc := e0 + (hdrOff + 1), frame := f1 }
  have hs0 : AVM.step P s = .next s1 := by
    unfold AVM.step; rw [hpc, hcode hdrOff (by omega), h0]; dsimp only [Instr.sem, AVM.dstep]
    rw [hld]; simp [f1, s1, e0, hpc, Nat.add_assoc]
  let d := c - 48; let f2 := AVM.frameSet f1 sD d
  let s2 : AVM.State := { s with pc := e0 + (hdrOff + 2), frame := f2 }
  have hs1 : AVM.step P s1 = .next s2 := by
    unfold AVM.step; dsimp only [s1]; rw [hcode (hdrOff + 1) (by omega), h1]
    dsimp only [Instr.sem, AVM.dstep]
    rw [frameGet_frameSet_self _ (by rw [hlen]; exact hCLt), u64_and_allOnes_eq]
    simp [d, f2, s2, e0, show e0 + (hdrOff + 1) + 1 = e0 + (hdrOff + 2) by omega]
  let v1 := evalCmp 2 sh1 d 10; let f3 := AVM.frameSet f2 t1 v1
  let s3 : AVM.State := { s with pc := e0 + (hdrOff + 3), frame := f3 }
  have hs2 : AVM.step P s2 = .next s3 := by
    unfold AVM.step; dsimp only [s2]; rw [hcode (hdrOff + 2) (by omega), h2]
    dsimp only [Instr.sem, AVM.dstep]
    rw [frameGet_frameSet_self _ (by simp [f1, AVM.frameSet, hlen, hDLt])]
    simp [v1, f3, s3, e0, show e0 + (hdrOff + 2) + 1 = e0 + (hdrOff + 3) by omega]
  refine ⟨fun r => ?_, by simp [AVM.frameSet, hlen],
    frameGet_frameSet_self _ (by simp [AVM.frameSet, hlen, ht1Lt]),
    by rw [frameGet_set_ne _ ht1C, frameGet_set_ne _ hCD,
         frameGet_frameSet_self _ (by rw [hlen]; exact hCLt)],
    by rw [frameGet_set_ne _ ht1D, frameGet_frameSet_self _ (by simp [AVM.frameSet, hlen, hDLt])],
    fun u huC huD hu1 => by
      rw [frameSet_getD_ne _ _ _ hu1, frameSet_getD_ne _ _ _ huD, frameSet_getD_ne _ _ _ huC]⟩
  rw [show 3 + r = 1 + (1 + (1 + r)) by omega, Nat.add_comm 1 (1 + (1 + r))]
  dsimp only [AVM.run]; rw [hs0, Nat.add_comm 1 (1 + r)]; dsimp only [AVM.run]
  rw [hs1, Nat.add_comm 1 r]; dsimp only [AVM.run]; rw [hs2]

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
  let e0 := fn.entry.toNat; let bt := bodyPc.toNat - e0
  let s3 : AVM.State := { s with pc := e0 + (hdrOff + 3), frame := f3 }
  let sB0 : AVM.State := { s with pc := e0 + bt, frame := f3 }
  have hs3 : AVM.step P s3 = .next sB0 := by
    unfold AVM.step; dsimp only [s3]; rw [hcode (hdrOff + 3) (by omega), h3]
    dsimp only [Instr.sem, AVM.dstep]; rw [hf3t1, hv1nz]
    simp [sB0, bt, e0, Nat.add_sub_of_le hBodyLe]
  let fB1 := AVM.frameSet f3 sVal (val0 * 10)
  let sB1 : AVM.State := { s with pc := e0 + (bt + 1), frame := fB1 }
  have hsb0 : AVM.step P sB0 = .next sB1 := by
    unfold AVM.step; dsimp only [sB0]; rw [hcode bt (by omega), hb0]
    dsimp only [Instr.sem, AVM.dstep]; rw [hf3Val, u64_and_allOnes_eq]
    simp [fB1, sB1, e0, Nat.add_assoc]
  let val' := val0 * 10 + d; let fB2 := AVM.frameSet fB1 sVal val'
  let sB2 : AVM.State := { s with pc := e0 + (bt + 2), frame := fB2 }
  have haddVal : (AVM.frameGet fB1 a1 + AVM.frameGet fB1 b1) &&& 0xffffffffffffffff = val' := by
    have hVal1 : AVM.frameGet fB1 sVal = val0 * 10 :=
      frameGet_frameSet_self _ (by rw [hlen3]; exact hValLt)
    have hD1 : AVM.frameGet fB1 sD = d := by rw [frameGet_set_ne _ hValD.symm, hf3D]
    rcases hAddArgs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      simp [hVal1, hD1, u64_and_allOnes_eq, UInt64.add_comm, val']
  have hsb1 : AVM.step P sB1 = .next sB2 := by
    unfold AVM.step; dsimp only [sB1]; rw [hcode (bt + 1) (by omega), hb1]
    dsimp only [Instr.sem, AVM.dstep]; rw [haddVal, show e0 + (bt + 1) + 1 = e0 + (bt + 2) by omega]
  let v2 := evalCmp 2 sh2 val' lim; let fB3 := AVM.frameSet fB2 t2 v2
  let sB3 : AVM.State := { s with pc := e0 + (bt + 3), frame := fB3 }
  have hfB2Val : AVM.frameGet fB2 sVal = val' :=
    frameGet_frameSet_self _ (by simp [fB1, AVM.frameSet, hlen3, hValLt])
  have hsb2 : AVM.step P sB2 = .next sB3 := by
    unfold AVM.step; dsimp only [sB2]; rw [hcode (bt + 2) (by omega), hb2]
    dsimp only [Instr.sem, AVM.dstep]; rw [hfB2Val]
    simp [v2, fB3, sB3, e0, show e0 + (bt + 2) + 1 = e0 + (bt + 3) by omega]
  refine ⟨fun r => ?_, by simp [AVM.frameSet, hlen3],
    frameGet_frameSet_self _ (by simp [AVM.frameSet, hlen3, ht2Lt]),
    by rw [frameGet_set_ne _ ht2Val.symm, hfB2Val], fun u huV hu2 => by
      rw [frameSet_getD_ne _ _ _ hu2, frameSet_getD_ne _ _ _ huV, frameSet_getD_ne _ _ _ huV]⟩
  rw [show 4 + r = 1 + (1 + (1 + (1 + r))) by omega, Nat.add_comm 1 (1 + (1 + (1 + r)))]
  dsimp only [AVM.run]; rw [hs3, Nat.add_comm 1 (1 + (1 + r))]; dsimp only [AVM.run]
  rw [hsb0, Nat.add_comm 1 (1 + r)]; dsimp only [AVM.run]; rw [hsb1, Nat.add_comm 1 r]
  dsimp only [AVM.run]; rw [hsb2]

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
  · let sEndLoop : AVM.State := { s with pc := fn.entry.toNat + st, frame := fB5 }
    have hsb5 : AVM.step P sB5 = .next sEndLoop := by
      unfold AVM.step; dsimp only [sB5]; rw [hcode (bt + 5) hbt5, hb5]
      dsimp only [Instr.sem, AVM.dstep]; simp [hBackEq, sEndLoop]
    exact ⟨1, by omega, fun r => by rw [Nat.add_comm 1 r]; dsimp only [AVM.run]; rw [hsb5]; rfl⟩
  · have hjne5 : (AVM.frameGet fB5 a5 != AVM.frameGet fB5 b5) =
        !(p' == AVM.frameGet s.frame sEnd) := by
      rcases matchCommArg?_spec hmEnd5 with ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩
      · rw [hfB5P, hfB5End]; rfl
      · rw [hfB5P, hfB5End, u64_bne_comm]; rfl
    let sOut : AVM.State := { s with
      pc := fn.entry.toNat + (if p' == AVM.frameGet s.frame sEnd then bt + 6 else st)
      frame := fB5 }
    have hsb5 : AVM.step P sB5 = .next sOut := by
      unfold AVM.step; dsimp only [sB5]; rw [hcode (bt + 5) hbt5, hb5]
      dsimp only [Instr.sem, AVM.dstep]; simp only [hjne5]
      by_cases heof : (p' == AVM.frameGet s.frame sEnd) = true
      · simp [heof, sOut, show fn.entry.toNat + (bt + 5) + 1 = fn.entry.toNat + (bt + 6) by omega]
      · simp [Bool.eq_false_iff.mpr heof, hBackEq, sOut]
    exact ⟨1, by omega, fun r => by
      rw [Nat.add_comm 1 r]; dsimp only [AVM.run]; rw [hsb5]; simp only [Bool.true_and]; rfl⟩
  · have hjeq5 : (AVM.frameGet fB5 a5 == AVM.frameGet fB5 b5) =
        (p' == AVM.frameGet s.frame sEnd) := by
      rcases matchCommArg?_spec hmEnd5 with ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩ <;>
        simp [hfB5P, hfB5End, u64_beq_comm]
    by_cases heof : (p' == AVM.frameGet s.frame sEnd) = true
    · let sOut : AVM.State :=
        { s with pc := fn.entry.toNat + (eofPc.toNat - fn.entry.toNat), frame := fB5 }
      have hsb5 : AVM.step P sB5 = .next sOut := by
        unfold AVM.step; dsimp only [sB5]; rw [hcode (bt + 5) hbt5, hb5]
        dsimp only [Instr.sem, AVM.dstep]; simp [hjeq5, heof, sOut, Nat.add_sub_of_le hEofLe]
      exact ⟨1, by omega, fun r => by
        rw [Nat.add_comm 1 r]; dsimp only [AVM.run]; rw [hsb5]
        simp only [Bool.true_and, heof, ↓reduceIte]; rfl⟩
    · have heofF : (p' == AVM.frameGet s.frame sEnd) = false := Bool.eq_false_iff.mpr heof
      let e0 := fn.entry.toNat; let sB6 : AVM.State := { s with pc := e0 + (bt + 6), frame := fB5 }
      have hsb5 : AVM.step P sB5 = .next sB6 := by
        unfold AVM.step; dsimp only [sB5]; rw [hcode (bt + 5) hbt5, hb5]
        dsimp only [Instr.sem, AVM.dstep]; simp only [hjeq5, heofF]
        simp [sB6, e0, show e0 + (bt + 5) + 1 = e0 + (bt + 6) by omega]
      let sOut : AVM.State := { s with pc := e0 + st, frame := fB5 }
      have hsb6 : AVM.step P sB6 = .next sOut := by
        unfold AVM.step; dsimp only [sB6]; rw [hcode (bt + 6) hBt6Lt, hbt6]
        dsimp only [Instr.sem, AVM.dstep]; simp [hBackEq, e0, sOut]
      refine ⟨2, by omega, fun r => ?_⟩
      rw [show 2 + r = 1 + (1 + r) by omega, Nat.add_comm 1 (1 + r)]; dsimp only [AVM.run]
      rw [hsb5, Nat.add_comm 1 r]; dsimp only [AVM.run]; rw [hsb6]
      simp only [Bool.true_and, heofF, Bool.false_eq_true, ↓reduceIte]; rfl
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
  | none =>
    refine ⟨0, fun r => ?_⟩; rw [Nat.zero_add, Nat.add_comm 1 r]; dsimp only [AVM.run]
    have htrap : AVM.step P s = .trap := by
      unfold AVM.step; rw [hpc, hcode hdrOff (by omega), h0]
      dsimp only [Instr.sem, AVM.dstep]; rw [hld]
    rw [htrap]
  | some c =>
    let d := c - 48; let v1 := evalCmp 2 sh1 d 10
    let f1 := AVM.frameSet s.frame sC c; let f2 := AVM.frameSet f1 sD d
    let f3 := AVM.frameSet f2 t1 v1
    let s3 : AVM.State := { s with pc := fn.entry.toNat + (hdrOff + 3), frame := f3 }
    obtain ⟨hrun3, hlen3, hf3t1, hf3C, hf3D, hpres3⟩ :=
      step_dec_hdr3 hcode (by omega) h0 h1 h2 hpc hlen hCLt hDLt ht1Lt hCD ht1C.symm ht1D.symm hld
    have hf3P : AVM.frameGet f3 sP = AVM.frameGet s.frame sP :=
      hpres3 _ (slot_toNat_ne_of_ne hPC) (slot_toNat_ne_of_ne hPD) (slot_toNat_ne_of_ne ht1P.symm)
    have hf3End : AVM.frameGet f3 sEnd = AVM.frameGet s.frame sEnd :=
      hpres3 _ (slot_toNat_ne_of_ne hEndC) (slot_toNat_ne_of_ne hEndD)
        (slot_toNat_ne_of_ne ht1End.symm)
    have hf3Val : AVM.frameGet f3 sVal = AVM.frameGet s.frame sVal :=
      hpres3 _ (slot_toNat_ne_of_ne hValC) (slot_toNat_ne_of_ne hValD)
        (slot_toNat_ne_of_ne ht1Val.symm)
    dsimp only; by_cases hdig : c - 48 < 10
    · simp only [hdig, ↓reduceIte]
      have hv1nz : (v1 != 0) = true := by unfold v1 evalCmp evalCmpBool; simp [d, hdig]
      let bt := bodyPc.toNat - fn.entry.toNat
      let val' := AVM.frameGet s.frame sVal * 10 + d; let v2 := evalCmp 2 sh2 val' lim
      let fB1 := AVM.frameSet f3 sVal (AVM.frameGet s.frame sVal * 10)
      let fB2 := AVM.frameSet fB1 sVal val'; let fB3 := AVM.frameSet fB2 t2 v2
      let sB3 : AVM.State := { s with pc := fn.entry.toNat + (bt + 3), frame := fB3 }
      obtain ⟨hrunB4, (hlenB3 : fB3.length = fn.numSlots.toNat),
          (hfB3t2 : AVM.frameGet fB3 t2 = v2), (hfB3Val : AVM.frameGet fB3 sVal = val'), hpresB4⟩ :=
        step_dec_body4 hcode hhdr4 hBodyLe hBt5 h3 hb0 hb1 hb2 hAddArgs hlen3
          hValLt ht2Lt hValD ht2Val hf3t1 hv1nz hf3Val hf3D (s := s)
      have hrunB3 : ∀ r, AVM.run P (7 + r) s = AVM.run P r sB3 := fun r => by
        rw [show 7 + r = 3 + (4 + r) by omega, hrun3, hrunB4]
      have hfB3P : AVM.frameGet fB3 sP = AVM.frameGet s.frame sP :=
        (hpresB4 _ (slot_toNat_ne_of_ne hPVal) (slot_toNat_ne_of_ne ht2P.symm)).trans hf3P
      have hfB3End : AVM.frameGet fB3 sEnd = AVM.frameGet s.frame sEnd :=
        (hpresB4 _ (slot_toNat_ne_of_ne hEndVal) (slot_toNat_ne_of_ne ht2End.symm)).trans hf3End
      have hpresB3 : ∀ u, u ≠ sVal.toNat → u ≠ sC.toNat → u ≠ sD.toNat →
          u ≠ t1.toNat → u ≠ t2.toNat → fB3.getD u 0 = s.frame.getD u 0 :=
        fun u huV huC huD hu1 hu2 => (hpresB4 u huV hu2).trans (hpres3 u huC huD hu1)
      by_cases hovf : AVM.frameGet s.frame sVal * 10 + (c - 48) < lim
      · simp only [hovf, ↓reduceIte]
        have hv2ne0 : (v2 == 0) = false := by unfold v2 evalCmp evalCmpBool; simp [val', d, hovf]
        let sB4 : AVM.State := { s with pc := fn.entry.toNat + (bt + 4), frame := fB3 }
        have hsb3 : AVM.step P sB3 = .next sB4 := by
          unfold AVM.step; dsimp only [sB3]; rw [hcode (bt + 3) (by omega), hb3]
          dsimp only [Instr.sem, AVM.dstep]; simp only [hfB3t2, hv2ne0]
          simp [sB4, show fn.entry.toNat + (bt + 3) + 1 = fn.entry.toNat + (bt + 4) by omega]
        let p' := AVM.frameGet s.frame sP + 1; let fB5 := AVM.frameSet fB3 sP p'
        let sB5 : AVM.State := { s with pc := fn.entry.toNat + (bt + 5), frame := fB5 }
        have hsb4 : AVM.step P sB4 = .next sB5 := by
          unfold AVM.step; dsimp only [sB4]; rw [hcode (bt + 4) (by omega), hb4]
          dsimp only [Instr.sem, AVM.dstep]; rw [hfB3P, u64_and_allOnes_eq]
          simp [p', fB5, sB5,
            show fn.entry.toNat + (bt + 4) + 1 = fn.entry.toNat + (bt + 5) by omega]
        have hrunB5 : ∀ r, AVM.run P (9 + r) s = AVM.run P r sB5 := fun r => by
          rw [show 9 + r = 7 + (1 + (1 + r)) by omega, hrunB3, Nat.add_comm 1 (1 + r)]
          dsimp only [AVM.run]; rw [hsb3, Nat.add_comm 1 r]; dsimp only [AVM.run]; rw [hsb4]
        have hlenB5 : fB5.length = fn.numSlots.toNat := by simp [fB5, AVM.frameSet, hlenB3]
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
          frame := fB5 }, by omega, fun r => by
          rw [show 9 + kL + r = 9 + (kL + r) by omega, hrunB5, hrunL],
          rfl, rfl, rfl, rfl, hlenB5, hfB5P, hfB5End, hfB5Val, hfB5C, hfB5D, hpresB5⟩
      · simp only [hovf, ↓reduceIte]
        have hv2eq0 : (v2 == 0) = true := by unfold v2 evalCmp evalCmpBool; simp [val', d, hovf]
        let sOvf : AVM.State :=
          { s with pc := fn.entry.toNat + (ovfPc.toNat - fn.entry.toNat), frame := fB3 }
        have hsb3 : AVM.step P sB3 = .next sOvf := by
          unfold AVM.step; dsimp only [sB3]; rw [hcode (bt + 3) (by omega), hb3]
          dsimp only [Instr.sem, AVM.dstep]; simp only [hfB3t2, hv2eq0]
          simp [sOvf, Nat.add_sub_of_le hOvfLe]
        refine ⟨8, sOvf, by omega, fun r => ?_, rfl, rfl, rfl, rfl, hlenB3,
          hfB3P, hfB3Val, ?_, ?_, ?_⟩
        · rw [show 8 + r = 7 + (1 + r) by omega, hrunB3, Nat.add_comm 1 r]
          dsimp only [AVM.run]; rw [hsb3]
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
    · simp only [hdig, ↓reduceIte]
      have hv1z : (v1 != 0) = false := by unfold v1 evalCmp evalCmpBool; simp [d, hdig]
      let sNd : AVM.State := { s with pc := fn.entry.toNat + (hdrOff + 4), frame := f3 }
      have hs3 : AVM.step P s3 = .next sNd := by
        unfold AVM.step; dsimp only [s3]; rw [hcode (hdrOff + 3) (by omega), h3]
        dsimp only [Instr.sem, AVM.dstep]; rw [hf3t1, hv1z]
        simp [sNd, show fn.entry.toNat + (hdrOff + 3) + 1 = fn.entry.toNat + (hdrOff + 4) by omega]
      refine ⟨4, sNd, by omega, fun r => by
        rw [show 4 + r = 3 + (1 + r) by omega, hrun3, Nat.add_comm 1 r]
        dsimp only [AVM.run]; rw [hs3], rfl, rfl, rfl, rfl,
        by simp [sNd, f3, f2, f1, AVM.frameSet, hlen], hf3P, hf3Val, hf3C, fun _ => hf3D,
        fun u _ _ _ huC huD huLive =>
          hpres3 u huC huD (fun heq => by rw [heq, ht1Nd] at huLive; cases huLive)⟩

set_option smartUnfolding false in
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
  unfold checkScanU8DecBody at hchk; obtain ⟨hpreF, hchk0⟩ := sc_ite_none hchk; clear hchk
  have hhdr4 : hdrOff + 4 < slice.size := by
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not] at hpreF; omega
  revert hchk0
  sc_pg slice[hdrOff]?, scLd1_255, scLd1_255_eq => ⟨sC, sP⟩, h0
  sc_pg slice[hdrOff + 1]?, (scSubI64 48), scSubI64_eq => ⟨sD, sC1⟩, h1
  sc_pg slice[hdrOff + 2]?, (scCmpI_ci 2 10), scCmpI_ci_eq => ⟨t1, sD2, sh1⟩, h2
  sc_pg slice[hdrOff + 3]?, scJnz, scJnz_eq => ⟨t1', bodyPc⟩, h3
  intro hchk1; obtain ⟨hHdrC, hchk2⟩ := sc_ite_bind hchk1; clear hchk1
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hHdrC
  rcases hHdrC with ⟨⟨⟨_, _⟩, _⟩, hBodyLe⟩; subst sC1 sD2 t1'
  obtain ⟨hBt5, hchk3⟩ := sc_prop_ite hchk2; clear hchk2; revert hchk3
  sc_pg slice[bodyPc.toNat - fn.entry.toNat]?, scMulI10, scMulI10_eq => ⟨sVal, sVal0⟩, hb0
  sc_pg slice[bodyPc.toNat - fn.entry.toNat + 1]?, scAddM64, scAddM64_eq => ⟨sVal1, a1, b1⟩, hb1
  sc_pg slice[bodyPc.toNat - fn.entry.toNat + 2]?, (scCmpI_c 2), scCmpI_c_eq =>
    ⟨t2, sVal2, lim, sh2⟩, hb2
  sc_pg slice[bodyPc.toNat - fn.entry.toNat + 3]?, scJeqI0, scJeqI0_eq => ⟨t2', ovfPc⟩, hb3
  sc_pg slice[bodyPc.toNat - fn.entry.toNat + 4]?, scAddI1_64, scAddI1_64_eq => ⟨sP4d, sP4s⟩, hb4
  sc_pg slice[bodyPc.toNat - fn.entry.toNat + 5]?, scAny, scAny_eq => i5, hb5
  intro hchk4; obtain ⟨hBdyC, hchk5⟩ := sc_ite_bind hchk4; clear hchk4
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hBdyC
  rcases hBdyC with ⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, hAddArgs⟩, _⟩, _⟩, _⟩, hOvfLe⟩
  subst sVal0 sVal1 sVal2 t2' sP4d sP4s
  (try dsimp only at hchk5); split at hchk5; · cases hchk5
  rename_i sEnd eofOff isRotated hL
  obtain ⟨hcond, hchkEq⟩ := sc_ite_some hchk5
  have hLatch : DecLatchSpec fn.entry.toNat st (bodyPc.toNat - fn.entry.toNat) slice topEof?
      sP i5 sEnd eofOff isRotated := by
    clear hb5 hchk5
    cases htop : topEof? with
    | some pTop =>
      rcases pTop with ⟨sEndT, eofOffT⟩; rw [htop] at hL; (try dsimp only at hL)
      induction i5 <;> try exact sc_none_elim hL
      case jmp backPc =>
        obtain ⟨hb, he⟩ := sc_ite_some hL
        simp only [Prod.mk.injEq] at he; rcases he with ⟨_, _, hRot⟩; subst sEndT eofOffT
        exact Or.inl ⟨backPc, rfl, rfl, beq_iff_eq.mp hb, hRot.symm⟩
    | none =>
      rw [htop] at hL; (try dsimp only at hL)
      induction i5 <;> try exact sc_none_elim hL
      case jne a5 b5 backPc =>
        obtain ⟨hc, hL1⟩ := sc_ite_bind hL; clear hL
        rcases hm : matchCommArg? a5 b5 sP with _ | sEnd'; · rw [hm] at hL1; cases hL1
        rw [hm] at hL1; (try dsimp only at hL1); injection hL1 with he
        simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, Prod.mk.injEq] at hc he
        rcases he with ⟨_, heof, hRot⟩; subst sEnd'
        exact Or.inr (Or.inl ⟨a5, b5, backPc, rfl, rfl, hc.1, hc.2, hm, heof.symm, hRot.symm⟩)
      case jeq a5 b5 eofPc =>
        obtain ⟨hc, hL1⟩ := sc_ite_bind hL; clear hL
        rcases hm : matchCommArg? a5 b5 sP with _ | sEnd'; · rw [hm] at hL1; cases hL1
        rw [hm] at hL1; revert hL1
        sc_pg slice[bodyPc.toNat - fn.entry.toNat + 6]?, scJmp, scJmp_eq => backPc, h6
        intro hL2; obtain ⟨hb, he⟩ := sc_ite_some hL2
        simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, Prod.mk.injEq] at hc hb he
        rcases he with ⟨_, heof, hRot⟩; subst sEnd'
        exact Or.inr (Or.inr
          ⟨a5, b5, eofPc, backPc, rfl, rfl, hc.1, hc.2, hm, h6, hb, heof.symm, hRot.symm⟩)
  exact k sC sP sD t1 sVal a1 b1 t2 sEnd sh1 sh2 bodyPc ovfPc lim i5 eofOff isRotated
    hhdr4 hBodyLe hBt5 hOvfLe h0 h1 h2 h3 hb0 hb1 hb2 hb3 hb4 hb5 hAddArgs hLatch hcond hchkEq.symm

private theorem checkScanU8DecBody_contract {P : Prog} {fn : FnInfo} {slice : Array Instr}
    {liveIn : Array (Array Bool)} {st hdrOff : Nat} {topEof? : Option (Slot × Nat)}
    {desc : ScanU8DecDesc}
    (hcode : ∀ k, k < slice.size → P.code[fn.entry.toNat + k]? = slice[k]?)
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
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, bne_iff_ne, decide_eq_true_eq,
      List.all_cons, List.all_nil, Bool.and_true, scanSlotNotIn, Bool.not_eq_true'] at hcond
    rcases hcond with ⟨⟨⟨hPcs, hBds⟩, hDisj⟩, hDead⟩
    rcases hPcs with ⟨⟨⟨⟨hOvfLt, hEofLt⟩, hNdSz⟩, hOvfSz⟩, hEofSz⟩
    rcases hBds with ⟨⟨⟨hPLt, hEndLt, hValLt, hCLt, hDLt⟩, ht1Lt⟩, ht2Lt⟩
    rcases hDisj with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hPEnd, hPVal⟩, hPC⟩, hPD⟩, hEndVal⟩, hEndC⟩, hEndD⟩,
      hValC⟩, hValD⟩, hCD⟩, ⟨ht1P, ht1End, ht1Val, ht1C, ht1D⟩⟩, ht2P⟩, ht2End⟩, ht2Val⟩
    rcases hDead with ⟨⟨⟨⟨⟨ht1Nd, ht1Ovf⟩, ht1Eof⟩, ht2Ovf⟩, ht2Eof⟩, ht2Nd⟩
    have hRotSpec : (isRotated = false →
        ∃ (eofOffTop : Nat) (a0 b0 : Slot) (eofPc : UInt32),
          topEof? = some (sEnd, eofOffTop) ∧ eofOff = eofOffTop ∧ hdrOff = st + 1 ∧
          st < slice.size ∧ slice[st]? = some (.jeq a0 b0 eofPc) ∧
          fn.entry.toNat ≤ eofPc.toNat ∧ eofOffTop = eofPc.toNat - fn.entry.toNat ∧
          matchCommArg? a0 b0 sP = some sEnd) := fun hRotF => by
      obtain ⟨eofOffTop, htopEq, rfl⟩ := (decLatchSpec_rot hLatch).1 hRotF
      rw [htopEq] at htop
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
      refine ⟨1, sEof, by omega, fun r => ?_, rfl, rfl, rfl, rfl, rfl⟩
      rw [Nat.add_comm 1 r]; dsimp only [AVM.run]
      have hs0 : AVM.step P s = .next sEof := by
        unfold AVM.step; rw [hpc, hcode st hstLt, hstEq]
        dsimp only [Instr.sem, AVM.dstep]; simp only [hjeq, heq]
        simp [sEof, Nat.add_sub_of_le heofLe]
      rw [hs0]
    · intro s hpc hlen hlt
      have hne : AVM.frameGet s.frame sP ≠ AVM.frameGet s.frame sEnd := by
        intro heq; rw [heq] at hlt; exact UInt64.lt_irrefl _ hlt
      cases hRot : isRotated with
      | true =>
        have hhdrEq : hdrOff = st := by
          cases htopEq : topEof? with
          | none => simpa [htopEq] using htop
          | some pTop =>
            have hF := (decLatchSpec_rot hLatch).2 pTop htopEq
            rw [hRot] at hF; cases hF
        simpa [hRot, hhdrEq] using hFromHdr s (hhdrEq.symm ▸ hpc) hlen
      | false =>
        obtain ⟨eofOffTop, a0, b0, eofPc, _, rfl, hhdrEq, hstLt, hstEq, _, _, hm⟩ := hRotSpec hRot
        have hjeq : (AVM.frameGet s.frame a0 == AVM.frameGet s.frame b0) =
            (AVM.frameGet s.frame sP == AVM.frameGet s.frame sEnd) := by
          rcases matchCommArg?_spec hm with ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩
          · rfl
          · exact u64_beq_comm _ _
        let sHdr : AVM.State := { s with pc := fn.entry.toNat + hdrOff }
        have hs0 : AVM.step P s = .next sHdr := by
          unfold AVM.step; rw [hpc, hcode st hstLt, hstEq]
          dsimp only [Instr.sem, AVM.dstep]; simp only [hjeq]
          have hneB : (AVM.frameGet s.frame sP == AVM.frameGet s.frame sEnd) = false :=
            beq_false_of_ne hne
          simp [hneB, sHdr, hhdrEq, hpc, Nat.add_assoc]
        have hMain := hFromHdr sHdr rfl hlen
        dsimp only [ScanU8DecStep]
        dsimp only [sHdr, ScanU8DecStep] at hMain
        cases hld : AVM.memLoad s.mem 1 false (AVM.frameGet s.frame sP) 0xff with
        | none =>
          simp only [hld] at hMain ⊢; obtain ⟨kt, hkt⟩ := hMain
          refine ⟨1 + kt, fun r => ?_⟩
          rw [show 1 + kt + 1 + r = 1 + (kt + 1 + r) by omega, Nat.add_comm 1 (kt + 1 + r)]
          dsimp only [AVM.run]; rw [hs0]; exact hkt r
        | some c =>
          have prepend1 : ∀ {Q : AVM.State → Prop},
              (∃ k1 s1, 0 < k1 ∧ (∀ r, AVM.run P (k1 + r) sHdr = AVM.run P r s1) ∧ Q s1) →
              ∃ k1 s1, 0 < k1 ∧ (∀ r, AVM.run P (k1 + r) s = AVM.run P r s1) ∧ Q s1 := by
            rintro Q ⟨k1, s1, hk1Pos, hrun1, hq⟩; refine ⟨1 + k1, s1, by omega, fun r => ?_, hq⟩
            rw [show 1 + k1 + r = 1 + (k1 + r) by omega, Nat.add_comm 1 (k1 + r)]
            dsimp only [AVM.run]; rw [hs0]; exact hrun1 r
          simp only [hld] at hMain ⊢
          by_cases hdig : c - 48 < 10
          · simp only [hdig, ↓reduceIte] at hMain ⊢
            by_cases hovf : AVM.frameGet s.frame sVal * 10 + (c - 48) < lim
            · simp only [hovf, ↓reduceIte, hRot, Bool.false_and] at hMain ⊢; exact prepend1 hMain
            · simp only [hovf, ↓reduceIte] at hMain ⊢; exact prepend1 hMain
          · simp only [hdig, ↓reduceIte] at hMain ⊢; exact prepend1 hMain

private theorem u64_dig2cmp_iff (c : UInt64) : (c < 58 ∧ 48 ≤ c) ↔ c - 48 < 10 := by
  have hcLt := c.toNat_lt
  rw [UInt64.lt_iff_toNat_lt, UInt64.le_iff_toNat_le, UInt64.lt_iff_toNat_lt,
    show (48 : UInt64).toNat = 48 from rfl, show (58 : UInt64).toNat = 58 from rfl,
    show (10 : UInt64).toNat = 10 from rfl]
  by_cases hge : 48 ≤ c.toNat
  · rw [UInt64.toNat_sub_of_le c 48 (by rw [UInt64.le_iff_toNat_le]; exact hge),
      show (48 : UInt64).toNat = 48 from rfl]; omega
  · rw [UInt64.toNat_sub, show (48 : UInt64).toNat = 48 from rfl,
      Nat.mod_eq_of_lt (by omega)]; omega
private theorem evalCmp_dig2cmp_and (sh1 sh2 : UInt8) (c : UInt64) :
    ((evalCmp 2 sh1 c 58 &&& evalCmp 5 sh2 c 48) != 0) = decide (c - 48 < 10) ∧
    ((evalCmp 5 sh2 c 48 &&& evalCmp 2 sh1 c 58) != 0) = decide (c - 48 < 10) := by
  have hiff := u64_dig2cmp_iff c
  have h1 : evalCmp 2 sh1 c 58 = if c < 58 then 1 else 0 := by
    unfold evalCmp evalCmpBool; by_cases h : c < 58 <;> simp [h]
  have h2 : evalCmp 5 sh2 c 48 = if 48 ≤ c then 1 else 0 := by
    unfold evalCmp evalCmpBool; by_cases h : 48 ≤ c <;> simp [h]
  rw [h1, h2]; by_cases ha : c < 58 <;> by_cases hb : 48 ≤ c
  · simp [ha, hb, hiff.mp ⟨ha, hb⟩]
  · simp [ha, hb, show ¬ (c - 48 < 10) from fun h => hb (hiff.mpr h).2]
  all_goals simp [ha, hb, show ¬ (c - 48 < 10) from fun h => ha (hiff.mpr h).1]

set_option smartUnfolding false in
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
  unfold checkScanU8Dec2CmpAt at hchk; obtain ⟨hpreF, hchk0⟩ := sc_ite_none hchk; clear hchk
  have hst5 : st + 5 < slice.size := by
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not] at hpreF; omega
  revert hchk0
  sc_pg slice[st]?, scLd1_255, scLd1_255_eq => ⟨sC, sP⟩, h0
  sc_pg slice[st + 1]?, (scCmpI_ci 2 58), scCmpI_ci_eq => ⟨t1, sC1, sh1⟩, h1
  sc_pg slice[st + 2]?, (scCmpI_ci 5 48), scCmpI_ci_eq => ⟨t2, sC2, sh2⟩, h2
  sc_pg slice[st + 3]?, scAnd, scAnd_eq => ⟨t3, a3, b3⟩, h3
  sc_pg slice[st + 4]?, scJnz, scJnz_eq => ⟨t3', bodyPc⟩, h4
  intro hchk1; obtain ⟨hHdrC, hchk2⟩ := sc_ite_bind hchk1; clear hchk1
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hHdrC
  rcases hHdrC with ⟨⟨⟨⟨_, _⟩, _⟩, hAndArgs⟩, hBodyLe⟩; subst sC1 sC2 t3'
  obtain ⟨hBt6, hchk3⟩ := sc_prop_ite hchk2; clear hchk2; revert hchk3
  sc_pg slice[bodyPc.toNat - fn.entry.toNat]?, scMulI10, scMulI10_eq => ⟨sVal, sVal0⟩, hb0
  sc_pg slice[bodyPc.toNat - fn.entry.toNat + 1]?, (scSubI64 48), scSubI64_eq => ⟨tD, sC3⟩, hb1
  sc_pg slice[bodyPc.toNat - fn.entry.toNat + 2]?, scAddM64, scAddM64_eq => ⟨sVal1, a1, b1⟩, hb2
  sc_pg slice[bodyPc.toNat - fn.entry.toNat + 3]?, (scCmpI_c 5), scCmpI_c_eq =>
    ⟨tOvf, sVal2, lim, shOvf⟩, hb3
  sc_pg slice[bodyPc.toNat - fn.entry.toNat + 4]?, scJnz, scJnz_eq => ⟨tOvf', ovfPc⟩, hb4
  sc_pg slice[bodyPc.toNat - fn.entry.toNat + 5]?, scIncjlt, scIncjlt_eq => ⟨sPc, sEnd, backPc⟩, hb5
  intro hchk4; obtain ⟨hBdyC, hchk5⟩ := sc_ite_bind hchk4; clear hchk4
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hBdyC
  rcases hBdyC with ⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, hAddArgs⟩, _⟩, _⟩, hBackEq⟩, hOvfLe⟩
  subst sVal0 sC3 sVal1 sVal2 tOvf' sPc
  obtain ⟨hcond, hchkEq⟩ := sc_ite_some hchk5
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
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, bne_iff_ne,
      decide_eq_true_eq, List.all_cons, List.all_nil, Bool.and_true, Bool.not_eq_true'] at hcond
    rcases hcond with ⟨⟨⟨hPcs, hBds⟩, hDisj⟩, hDead⟩
    rcases hPcs with ⟨⟨⟨hOvfLt, hNdSz⟩, hOvfSz⟩, hEofSz⟩
    rcases hBds with ⟨⟨hPLt, hEndLt, hValLt, hCLt⟩, ht1Lt, ht2Lt, ht3Lt, htDLt, htOvfLt⟩
    rcases hDisj with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hPEnd, hPVal⟩, hPC⟩, hEndVal⟩, hEndC⟩, hValC⟩,
      ht1C⟩, ht2C⟩, ht21⟩, ht3C⟩, ht1P⟩, ht1End⟩, ht1Val⟩, ht2P⟩, ht2End⟩, ht2Val⟩,
      ht3P⟩, ht3End⟩, ht3Val⟩, htDP⟩, htDEnd⟩, htDVal⟩, htOvfP⟩, htOvfEnd⟩, htOvfVal⟩
    rcases hDead with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨ht1Nd, ht1Ovf⟩, ht1Eof⟩, ⟨⟨ht2Nd, ht2Ovf⟩, ht2Eof⟩⟩,
      ⟨⟨ht3Nd, ht3Ovf⟩, ht3Eof⟩⟩, htDOvf⟩, htDEof⟩, htOvfOvf⟩, htOvfEof⟩, htDNd⟩, htOvfNd⟩
    refine ⟨hPLt, hValLt, hCLt, ht1Lt, hPVal, hPC, ht1P.symm, hValC, ht1Val.symm, ht1C.symm,
      hNdSz, hOvfSz, hEofSz, (fun h => by cases h), fun s hpc hlen hlt => ?_⟩
    dsimp only [ScanU8DecStep]
    cases hld : AVM.memLoad s.mem 1 false (AVM.frameGet s.frame sP) 0xff with
    | none =>
      refine ⟨0, fun r => ?_⟩; rw [Nat.zero_add, Nat.add_comm 1 r]; dsimp only [AVM.run]
      have htrap : AVM.step P s = .trap := by
        unfold AVM.step; rw [hpc, hcode st (by omega), h0]; dsimp only [Instr.sem, AVM.dstep]
        rw [hld]
      rw [htrap]
    | some c =>
      let f1 := AVM.frameSet s.frame sC c; let v1 := evalCmp 2 sh1 c 58
      let f2 := AVM.frameSet f1 t1 v1; let v2 := evalCmp 5 sh2 c 48
      let f3 := AVM.frameSet f2 t2 v2; let v3 := AVM.frameGet f3 a3 &&& AVM.frameGet f3 b3
      let f4 := AVM.frameSet f3 t3 v3; let e0 := fn.entry.toNat
      let s1 : AVM.State := { s with pc := e0 + (st + 1), frame := f1 }
      let s2 : AVM.State := { s with pc := e0 + (st + 2), frame := f2 }
      let s3 : AVM.State := { s with pc := e0 + (st + 3), frame := f3 }
      let s4 : AVM.State := { s with pc := e0 + (st + 4), frame := f4 }
      have hs0 : AVM.step P s = .next s1 := by
        unfold AVM.step; rw [hpc, hcode st (by omega), h0]; dsimp only [Instr.sem, AVM.dstep]
        rw [hld]; simp [f1, s1, e0, hpc, Nat.add_assoc]
      have hs1 : AVM.step P s1 = .next s2 := by
        unfold AVM.step; dsimp only [s1]; rw [hcode (st + 1) (by omega), h1]
        dsimp only [Instr.sem, AVM.dstep]; rw [frameGet_frameSet_self _ (by rw [hlen]; exact hCLt)]
        simp [v1, f2, s2, e0, show e0 + (st + 1) + 1 = e0 + (st + 2) by omega]
      have hs2 : AVM.step P s2 = .next s3 := by
        unfold AVM.step; dsimp only [s2]; rw [hcode (st + 2) (by omega), h2]
        dsimp only [Instr.sem, AVM.dstep]
        rw [frameGet_set_ne _ ht1C.symm, frameGet_frameSet_self _ (by rw [hlen]; exact hCLt)]
        simp [v2, f3, s3, e0, show e0 + (st + 2) + 1 = e0 + (st + 3) by omega]
      have hs3 : AVM.step P s3 = .next s4 := by
        unfold AVM.step; dsimp only [s3]; rw [hcode (st + 3) (by omega), h3]
        dsimp only [Instr.sem, AVM.dstep]
        simp [v3, f4, s4, e0, show e0 + (st + 3) + 1 = e0 + (st + 4) by omega]
      have hlen4 : f4.length = fn.numSlots.toNat := by simp [f4, f3, f2, f1, AVM.frameSet, hlen]
      have hf3t1 : AVM.frameGet f3 t1 = v1 := by
        rw [frameGet_set_ne _ ht21.symm,
          frameGet_frameSet_self _ (by simp [f1, AVM.frameSet, hlen, ht1Lt])]
      have hf3t2 : AVM.frameGet f3 t2 = v2 :=
        frameGet_frameSet_self _ (by simp [f2, f1, AVM.frameSet, hlen, ht2Lt])
      have hv3Eq : (v3 != 0) = decide (c - 48 < 10) := by
        dsimp only [v3]; rcases hAndArgs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rw [hf3t1, hf3t2]
        · exact (evalCmp_dig2cmp_and sh1 sh2 c).1
        · exact (evalCmp_dig2cmp_and sh1 sh2 c).2
      have hf4t3 : AVM.frameGet f4 t3 = v3 :=
        frameGet_frameSet_self _ (by simp [f3, f2, f1, AVM.frameSet, hlen, ht3Lt])
      have hf4C : AVM.frameGet f4 sC = c := by
        rw [frameGet_set_ne _ ht3C.symm, frameGet_set_ne _ ht2C.symm,
          frameGet_set_ne _ ht1C.symm, frameGet_frameSet_self _ (by rw [hlen]; exact hCLt)]
      have hpres4 : ∀ u, u ≠ sC.toNat → u ≠ t1.toNat → u ≠ t2.toNat → u ≠ t3.toNat →
          f4.getD u 0 = s.frame.getD u 0 := fun u huC hu1 hu2 hu3 => by
        simp only [f4, f3, f2, f1]; rw [frameSet_getD_ne _ _ _ hu3, frameSet_getD_ne _ _ _ hu2,
          frameSet_getD_ne _ _ _ hu1, frameSet_getD_ne _ _ _ huC]
      have hf4P : AVM.frameGet f4 sP = AVM.frameGet s.frame sP :=
        hpres4 _ (slot_toNat_ne_of_ne hPC) (slot_toNat_ne_of_ne ht1P.symm)
          (slot_toNat_ne_of_ne ht2P.symm) (slot_toNat_ne_of_ne ht3P.symm)
      have hf4End : AVM.frameGet f4 sEnd = AVM.frameGet s.frame sEnd :=
        hpres4 _ (slot_toNat_ne_of_ne hEndC) (slot_toNat_ne_of_ne ht1End.symm)
          (slot_toNat_ne_of_ne ht2End.symm) (slot_toNat_ne_of_ne ht3End.symm)
      have hf4Val : AVM.frameGet f4 sVal = AVM.frameGet s.frame sVal :=
        hpres4 _ (slot_toNat_ne_of_ne hValC) (slot_toNat_ne_of_ne ht1Val.symm)
          (slot_toNat_ne_of_ne ht2Val.symm) (slot_toNat_ne_of_ne ht3Val.symm)
      have hrun4 : ∀ r, AVM.run P (4 + r) s = AVM.run P r s4 := fun r => by
        rw [show 4 + r = 1 + (1 + (1 + (1 + r))) by omega, Nat.add_comm 1 (1 + (1 + (1 + r)))]
        dsimp only [AVM.run]; rw [hs0, Nat.add_comm 1 (1 + (1 + r))]; dsimp only [AVM.run]
        rw [hs1, Nat.add_comm 1 (1 + r)]; dsimp only [AVM.run]; rw [hs2, Nat.add_comm 1 r]
        dsimp only [AVM.run]; rw [hs3]
      dsimp only; by_cases hdig : c - 48 < 10
      · simp only [hdig, ↓reduceIte]; have hv3nz : (v3 != 0) = true := hv3Eq ▸ decide_eq_true hdig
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
        have hs4 : AVM.step P s4 = .next sB0 := by
          unfold AVM.step; dsimp only [s4]; rw [hcode (st + 4) (by omega), h4]
          dsimp only [Instr.sem, AVM.dstep]; rw [hf4t3, hv3nz]
          simp [sB0, bt, e0, Nat.add_sub_of_le hBodyLe]
        have hsb0 : AVM.step P sB0 = .next sB1 := by
          unfold AVM.step; dsimp only [sB0]; rw [hcode bt (by omega), hb0]
          dsimp only [Instr.sem, AVM.dstep]; rw [hf4Val, u64_and_allOnes_eq]
          simp [fB1, sB1, e0, Nat.add_assoc]
        have hsb1 : AVM.step P sB1 = .next sB2 := by
          unfold AVM.step; dsimp only [sB1]; rw [hcode (bt + 1) (by omega), hb1]
          dsimp only [Instr.sem, AVM.dstep]
          rw [frameGet_set_ne _ hValC.symm, hf4C, u64_and_allOnes_eq]
          simp [d, fB2, sB2, e0, show e0 + (bt + 1) + 1 = e0 + (bt + 2) by omega]
        have haddVal : (AVM.frameGet fB2 a1 + AVM.frameGet fB2 b1) &&& 0xffffffffffffffff =
            val' := by
          have hfB2Val : AVM.frameGet fB2 sVal = AVM.frameGet s.frame sVal * 10 := by
            rw [frameGet_set_ne _ htDVal.symm,
              frameGet_frameSet_self _ (by rw [hlen4]; exact hValLt)]
          have hfB2D : AVM.frameGet fB2 tD = d :=
            frameGet_frameSet_self _ (by simp [fB1, AVM.frameSet, hlen4, htDLt])
          rcases hAddArgs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
            simp [hfB2Val, hfB2D, u64_and_allOnes_eq, UInt64.add_comm, val']
        have hsb2 : AVM.step P sB2 = .next sB3 := by
          unfold AVM.step; dsimp only [sB2]; rw [hcode (bt + 2) (by omega), hb2]
          dsimp only [Instr.sem, AVM.dstep]
          rw [haddVal, show e0 + (bt + 2) + 1 = e0 + (bt + 3) by omega]
        have hfB3Val : AVM.frameGet fB3 sVal = val' :=
          frameGet_frameSet_self _ (by simp [fB2, fB1, AVM.frameSet, hlen4, hValLt])
        have hsb3 : AVM.step P sB3 = .next sB4 := by
          unfold AVM.step; dsimp only [sB3]; rw [hcode (bt + 3) (by omega), hb3]
          dsimp only [Instr.sem, AVM.dstep]; rw [hfB3Val]
          simp [vOvf, fB4, sB4, e0, show e0 + (bt + 3) + 1 = e0 + (bt + 4) by omega]
        have hrunB4 : ∀ r, AVM.run P (9 + r) s = AVM.run P r sB4 := fun r => by
          rw [show 9 + r = 4 + (1 + (1 + (1 + (1 + (1 + r))))) by omega, hrun4,
            Nat.add_comm 1 (1 + (1 + (1 + (1 + r))))]; dsimp only [AVM.run]; rw [hs4]
          rw [Nat.add_comm 1 (1 + (1 + (1 + r)))]; dsimp only [AVM.run]; rw [hsb0]
          rw [Nat.add_comm 1 (1 + (1 + r))]; dsimp only [AVM.run]; rw [hsb1]
          rw [Nat.add_comm 1 (1 + r)]; dsimp only [AVM.run]; rw [hsb2]
          rw [Nat.add_comm 1 r]; dsimp only [AVM.run]; rw [hsb3]
        have hlenB4 : fB4.length = fn.numSlots.toNat := by
          simp [fB4, fB3, fB2, fB1, AVM.frameSet, hlen4]
        have hfB4Ovf : AVM.frameGet fB4 tOvf = vOvf :=
          frameGet_frameSet_self _ (by simp [fB3, fB2, fB1, AVM.frameSet, hlen4, htOvfLt])
        have hfB4Val : AVM.frameGet fB4 sVal = val' := by
          rw [frameGet_set_ne _ htOvfVal.symm, hfB3Val]
        have hpresB4 : ∀ u, u ≠ sVal.toNat → u ≠ sC.toNat → u ≠ t1.toNat → u ≠ t2.toNat →
            u ≠ t3.toNat → u ≠ tD.toNat → u ≠ tOvf.toNat → fB4.getD u 0 = s.frame.getD u 0 :=
          fun u huV huC hu1 hu2 hu3 huD huO => by
            simp only [fB4, fB3, fB2, fB1]
            rw [frameSet_getD_ne _ _ _ huO, frameSet_getD_ne _ _ _ huV,
              frameSet_getD_ne _ _ _ huD, frameSet_getD_ne _ _ _ huV]
            exact hpres4 u huC hu1 hu2 hu3
        have hfB4P : AVM.frameGet fB4 sP = AVM.frameGet s.frame sP :=
          hpresB4 _ (slot_toNat_ne_of_ne hPVal) (slot_toNat_ne_of_ne hPC)
            (slot_toNat_ne_of_ne ht1P.symm) (slot_toNat_ne_of_ne ht2P.symm)
            (slot_toNat_ne_of_ne ht3P.symm) (slot_toNat_ne_of_ne htDP.symm)
            (slot_toNat_ne_of_ne htOvfP.symm)
        have hfB4End : AVM.frameGet fB4 sEnd = AVM.frameGet s.frame sEnd :=
          hpresB4 _ (slot_toNat_ne_of_ne hEndVal) (slot_toNat_ne_of_ne hEndC)
            (slot_toNat_ne_of_ne ht1End.symm) (slot_toNat_ne_of_ne ht2End.symm)
            (slot_toNat_ne_of_ne ht3End.symm) (slot_toNat_ne_of_ne htDEnd.symm)
            (slot_toNat_ne_of_ne htOvfEnd.symm)
        by_cases hovf : AVM.frameGet s.frame sVal * 10 + (c - 48) < lim
        · simp only [hovf, ↓reduceIte]
          have hvOvfZ : (vOvf != 0) = false := by
            unfold vOvf evalCmp evalCmpBool
            have hnotle : ¬ (lim ≤ val') := by
              rw [UInt64.le_iff_toNat_le]; have : val'.toNat < lim.toNat := hovf; omega
            simp [hnotle]
          let sB5 : AVM.State := { s with pc := e0 + (bt + 5), frame := fB4 }
          have hsb4 : AVM.step P sB4 = .next sB5 := by
            unfold AVM.step; dsimp only [sB4]; rw [hcode (bt + 4) (by omega), hb4]
            dsimp only [Instr.sem, AVM.dstep]; rw [hfB4Ovf, hvOvfZ]
            simp [sB5, e0, show e0 + (bt + 4) + 1 = e0 + (bt + 5) by omega]
          let p' := AVM.frameGet s.frame sP + 1; let fB6 := AVM.frameSet fB4 sP p'
          have hincNat : p'.toNat = (AVM.frameGet s.frame sP).toNat + 1 := by
            have hltNat : (AVM.frameGet s.frame sP).toNat < (AVM.frameGet s.frame sEnd).toNat := hlt
            have hlt64 := (AVM.frameGet s.frame sEnd).toNat_lt
            have h1 : (1 : UInt64).toNat = 1 := rfl
            rw [UInt64.toNat_add, h1]; exact Nat.mod_eq_of_lt (by omega)
          have hltIffNe : (p' < AVM.frameGet s.frame sEnd) ↔
              ((p' == AVM.frameGet s.frame sEnd) = false) := by
            have hltNat : (AVM.frameGet s.frame sP).toNat < (AVM.frameGet s.frame sEnd).toNat := hlt
            rw [UInt64.lt_iff_toNat_lt, beq_eq_false_iff_ne, ne_eq,
              show (p' = AVM.frameGet s.frame sEnd) ↔
                p'.toNat = (AVM.frameGet s.frame sEnd).toNat from
                ⟨fun h => congrArg UInt64.toNat h,
                  fun h => UInt64.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq h)⟩]
            omega
          let sEndLoop : AVM.State :=
            { s with
              pc := e0 + (if (p' == AVM.frameGet s.frame sEnd) then bt + 6 else st)
              frame := fB6 }
          have hsb5 : AVM.step P sB5 = .next sEndLoop := by
            unfold AVM.step; dsimp only [sB5]; rw [hcode (bt + 5) (by omega), hb5]
            dsimp only [Instr.sem, AVM.dstep]; rw [hfB4P, frameGet_set_ne _ hPEnd.symm, hfB4End]
            by_cases heq : (p' == AVM.frameGet s.frame sEnd) = true
            · have hnotlt : ¬ (p' < AVM.frameGet s.frame sEnd) := fun h => by
                rw [hltIffNe.mp h] at heq; cases heq
              simp [p', fB6, heq, hnotlt, sEndLoop, e0,
                show e0 + (bt + 5) + 1 = e0 + (bt + 6) by omega]
            · have heqF : (p' == AVM.frameGet s.frame sEnd) = false := Bool.eq_false_iff.mpr heq
              have hlt' : p' < AVM.frameGet s.frame sEnd := hltIffNe.mpr heqF
              simp [p', fB6, heqF, hlt', hBackEq, sEndLoop, e0]
          refine ⟨11, sEndLoop, by omega, fun r => ?_,
            (by dsimp only [sEndLoop, p', bt, e0]; simp only [Bool.true_and]), rfl, rfl, rfl,
            (by dsimp only [sEndLoop, fB6, AVM.frameSet]; rw [List.length_set, hlenB4]),
            frameGet_frameSet_self _ (by rw [hlenB4]; exact hPLt),
            (frameGet_set_ne _ hPEnd.symm _).trans hfB4End,
            (frameGet_set_ne _ hPVal.symm _).trans hfB4Val, ?_, ?_, ?_⟩
          · rw [show 11 + r = 9 + (1 + (1 + r)) by omega, hrunB4, Nat.add_comm 1 (1 + r)]
            dsimp only [AVM.run]; rw [hsb4, Nat.add_comm 1 r]; dsimp only [AVM.run]; rw [hsb5]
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
            rw [frameSet_getD_ne _ _ _ huP]
            exact hpresB4 u huV huC hu1 (hdead3 ht2Nd ht2Ovf ht2Eof)
              (hdead3 ht3Nd ht3Ovf ht3Eof) huD huO
        · simp only [hovf, ↓reduceIte]
          have hvOvfNz : (vOvf != 0) = true := by
            unfold vOvf evalCmp evalCmpBool
            have hle : lim ≤ val' := by
              rw [UInt64.le_iff_toNat_le]; rw [UInt64.lt_iff_toNat_lt] at hovf
              change lim.toNat ≤ (AVM.frameGet s.frame sVal * 10 + (c - 48)).toNat; omega
            simp [hle]
          let sOvf : AVM.State :=
            { s with pc := fn.entry.toNat + (ovfPc.toNat - fn.entry.toNat), frame := fB4 }
          have hsb4 : AVM.step P sB4 = .next sOvf := by
            unfold AVM.step; dsimp only [sB4]; rw [hcode (bt + 4) (by omega), hb4]
            dsimp only [Instr.sem, AVM.dstep]; rw [hfB4Ovf, hvOvfNz]
            simp [sOvf, Nat.add_sub_of_le hOvfLe]
          refine ⟨10, sOvf, by omega, fun r => ?_, rfl, rfl, rfl, rfl, hlenB4,
            hfB4P, hfB4Val, ?_, ?_, ?_⟩
          · rw [show 10 + r = 9 + (1 + r) by omega, hrunB4, Nat.add_comm 1 r]
            dsimp only [AVM.run]; rw [hsb4]
          · intro hCLive
            have hneD : sC ≠ tD := fun heq => by subst heq; rw [htDOvf] at hCLive; cases hCLive
            have hneO : sC ≠ tOvf := fun heq => by subst heq; rw [htOvfOvf] at hCLive; cases hCLive
            rw [frameGet_set_ne _ hneO, frameGet_set_ne _ hValC.symm,
              frameGet_set_ne _ hneD, frameGet_set_ne _ hValC.symm, hf4C]
          · intro hDLive; rw [ht1Ovf] at hDLive; cases hDLive
          · intro u _ _ huV huC hu1 huLive
            exact hpresB4 u huV huC hu1
              (fun heq => by rw [heq, ht2Ovf] at huLive; cases huLive)
              (fun heq => by rw [heq, ht3Ovf] at huLive; cases huLive)
              (fun heq => by rw [heq, htDOvf] at huLive; cases huLive)
              (fun heq => by rw [heq, htOvfOvf] at huLive; cases huLive)
      · simp only [hdig, ↓reduceIte]
        have hv3z : (v3 != 0) = false := by rw [hv3Eq]; exact decide_eq_false hdig
        let sNd : AVM.State := { s with pc := e0 + (st + 5), frame := f4 }
        have hs4 : AVM.step P s4 = .next sNd := by
          unfold AVM.step; dsimp only [s4]; rw [hcode (st + 4) (by omega), h4]
          dsimp only [Instr.sem, AVM.dstep]; rw [hf4t3, hv3z]
          simp [sNd, e0, show e0 + (st + 4) + 1 = e0 + (st + 5) by omega]
        refine ⟨5, sNd, by omega, fun r => ?_, rfl, rfl, rfl, rfl, hlen4,
          hf4P, hf4Val, hf4C, (fun hDLive => by rw [ht1Nd] at hDLive; cases hDLive), ?_⟩
        · rw [show 5 + r = 4 + (1 + r) by omega, hrun4, Nat.add_comm 1 r]
          dsimp only [AVM.run]; rw [hs4]
        · intro u _ _ _ huC hu1 huLive
          exact hpres4 u huC hu1 (fun heq => by rw [heq, ht2Nd] at huLive; cases huLive)
            (fun heq => by rw [heq, ht3Nd] at huLive; cases huLive)

private theorem scanU8DecLoopMem64_congr_cd {pEnd lim : UInt64} {m : Mem 64}
    (n : Nat) (p val cA dA cB dB : UInt64) (hPos : 0 < n) (hlt : p < pEnd) :
    scanU8DecLoopMem64 pEnd lim m n p val cA dA =
      scanU8DecLoopMem64 pEnd lim m n p val cB dB := by
  cases n with
  | zero => omega
  | succ k =>
    have hne : (p == pEnd) = false := by
      simp only [beq_eq_false_iff_ne]; intro heq; subst heq; exact UInt64.lt_irrefl p hlt
    unfold scanU8DecLoopMem64
    simp only [hne, Bool.false_eq_true, ↓reduceIte]

private theorem scanU8Dec_frameAgree4 {ns : Nat} {f0 f1 : List UInt64}
    {sP sVal sC sD : Slot} {pF valF cF dF : UInt64} (hlen0 : f0.length = ns)
    (hsPLt : sP.toNat < ns) (hsValLt : sVal.toNat < ns)
    (hsCLt : sC.toNat < ns) (hsDLt : sD.toNat < ns) {u : Nat}
    (hP : u = sP.toNat → AVM.frameGet f1 sP = pF)
    (hVal : u = sVal.toNat → AVM.frameGet f1 sVal = valF)
    (hC : u = sC.toNat → AVM.frameGet f1 sC = cF)
    (hD : u = sD.toNat → AVM.frameGet f1 sD = dF)
    (hPres : u ≠ sP.toNat → u ≠ sVal.toNat → u ≠ sC.toNat → u ≠ sD.toNat →
      f1.getD u 0 = f0.getD u 0) :
    (AVM.frameSet (AVM.frameSet (AVM.frameSet (AVM.frameSet f0 sP pF) sVal valF) sC cF)
      sD dF).getD u 0 = f1.getD u 0 := by
  by_cases huD : u = sD.toNat
  · rw [list_getD_eq_frameGet _ sD huD, list_getD_eq_frameGet _ sD huD,
      frameGet_frameSet_self _ (by simp [AVM.frameSet, hlen0, hsDLt]), hD huD]
  · rw [frameSet_getD_ne _ _ _ huD]
    by_cases huC : u = sC.toNat
    · rw [list_getD_eq_frameGet _ sC huC, list_getD_eq_frameGet _ sC huC,
        frameGet_frameSet_self _ (by simp [AVM.frameSet, hlen0, hsCLt]), hC huC]
    · rw [frameSet_getD_ne _ _ _ huC]
      by_cases huV : u = sVal.toNat
      · rw [list_getD_eq_frameGet _ sVal huV, list_getD_eq_frameGet _ sVal huV,
          frameGet_frameSet_self _ (by simp [AVM.frameSet, hlen0, hsValLt]), hVal huV]
      · rw [frameSet_getD_ne _ _ _ huV]
        by_cases huP : u = sP.toNat
        · rw [list_getD_eq_frameGet _ sP huP, list_getD_eq_frameGet _ sP huP,
            frameGet_frameSet_self _ (by rw [hlen0]; exact hsPLt), hP huP]
        · rw [frameSet_getD_ne _ _ _ huP]; exact (hPres huP huV huC huD).symm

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
  intro n; induction n with
  | zero =>
    intro s hpc hlen hbd hdiff
    have hRotF : desc.isRotated = false := by
      cases hr : desc.isRotated; · rfl
      simp only [hr, ↓reduceIte] at hbd
      have : (AVM.frameGet s.frame desc.sP).toNat < (AVM.frameGet s.frame desc.sEnd).toNat := hbd
      omega
    simp only [hRotF, Bool.false_eq_true, ↓reduceIte] at hbd
    have heq : AVM.frameGet s.frame desc.sP = AVM.frameGet s.frame desc.sEnd := UInt64.toNat.inj (by
      have : (AVM.frameGet s.frame desc.sP).toNat ≤ (AVM.frameGet s.frame desc.sEnd).toNat := hbd
      omega)
    obtain ⟨k1, s1, hk1Pos, hrun1, hpc1, hmem1, hstk1, hrc1, hf1⟩ := hc.eofStep hRotF s hpc hlen heq
    unfold execScanU8DecAVM; simp only [hdiff, scanU8DecLoopMem64, Option.some.injEq]
    refine ⟨(fun h => by cases h), fun sExec hsEq => ?_⟩; subst hsEq
    refine ⟨k1, s1, desc.eofOff, hk1Pos, hrun1, rfl, hpc1, hmem1, hstk1, hrc1,
      by simp [AVM.frameSet, hlen], by rw [hf1, hlen], hc.eofLiveSz, fun u _ _ =>
        scanU8Dec_frameAgree4 hlen hc.sPLt hc.sValLt hc.sCLt hc.sDLt
          (fun _ => by rw [hf1]) (fun _ => by rw [hf1]) (fun _ => by rw [hf1])
          (fun _ => by rw [hf1]) (fun _ _ _ _ => by rw [hf1])⟩
  | succ m ih =>
    intro s hpc hlen hbd hdiff
    have hle : AVM.frameGet s.frame desc.sP ≤ AVM.frameGet s.frame desc.sEnd := by
      cases hr : desc.isRotated <;> simp only [hr, Bool.false_eq_true, ↓reduceIte] at hbd
      · exact hbd
      · exact UInt64.le_of_lt hbd
    have hlt : AVM.frameGet s.frame desc.sP < AVM.frameGet s.frame desc.sEnd := by
      show (AVM.frameGet s.frame desc.sP).toNat < (AVM.frameGet s.frame desc.sEnd).toNat
      have : (AVM.frameGet s.frame desc.sP).toNat ≤ (AVM.frameGet s.frame desc.sEnd).toNat := hle
      omega
    have hneB : (AVM.frameGet s.frame desc.sP == AVM.frameGet s.frame desc.sEnd) = false :=
      beq_false_of_ne (fun heq => UInt64.lt_irrefl _ (heq ▸ hlt))
    have h1 := hc.iter s hpc hlen hlt; dsimp only [ScanU8DecStep] at h1; unfold execScanU8DecAVM
    simp only [hdiff, scanU8DecLoopMem64, hneB, Bool.false_eq_true, ↓reduceIte]
    cases hld : AVM.memLoad s.mem 1 false (AVM.frameGet s.frame desc.sP) 0xff with
    | none => simp only [hld] at h1 ⊢; exact ⟨fun _ => h1, fun _ h => by cases h⟩
    | some c =>
      simp only [hld] at h1 ⊢; by_cases hdig : c - 48 < 10
      · simp only [hdig, ↓reduceIte] at h1 ⊢
        by_cases hovf : AVM.frameGet s.frame desc.sVal * 10 + (c - 48) < desc.lim
        · simp only [hovf, ↓reduceIte] at h1 ⊢
          obtain ⟨k1, s1, hk1Pos, hrun1, hpc1, hmem1, hstk1, hrc1, hlen1,
            hP1, hEnd1, hVal1, hC1, hD1, hLive1⟩ := h1
          have hno : (AVM.frameGet s.frame desc.sP).toNat + 1 < 2 ^ 64 := by
            have := (AVM.frameGet s.frame desc.sEnd).toNat_lt
            have : (AVM.frameGet s.frame desc.sP).toNat <
              (AVM.frameGet s.frame desc.sEnd).toNat := hlt; omega
          have hinc : (AVM.frameGet s.frame desc.sP + 1).toNat =
              (AVM.frameGet s.frame desc.sP).toNat + 1 := by
            rw [UInt64.toNat_add]; exact Nat.mod_eq_of_lt hno
          cases m with
          | zero =>
            have heqEnd : AVM.frameGet s.frame desc.sP + 1 = AVM.frameGet s.frame desc.sEnd :=
              UInt64.toNat.inj (by
                have : (AVM.frameGet s.frame desc.sP).toNat <
                  (AVM.frameGet s.frame desc.sEnd).toNat := hlt; omega)
            simp only [scanU8DecLoopMem64, Option.some.injEq]
            refine ⟨(fun h => by cases h), fun sExec hsEq => ?_⟩; subst hsEq
            cases hRot : desc.isRotated with
            | true =>
              simp only [hRot, heqEnd, beq_self_eq_true, Bool.true_and, ↓reduceIte] at hpc1
              refine ⟨k1, s1, desc.eofOff, hk1Pos, hrun1, rfl, hpc1, hmem1, hstk1, hrc1,
                by simp [AVM.frameSet, hlen], hlen1, hc.eofLiveSz, fun u huLt huLive =>
                  scanU8Dec_frameAgree4 hlen hc.sPLt hc.sValLt hc.sCLt hc.sDLt
                    (fun _ => hP1) (fun _ => hVal1) (fun huC => hC1 (huC ▸ huLive))
                    (fun huD => hD1 (huD ▸ huLive))
                    (fun huP huV huC huD => hLive1 u huLt huP huV huC huD (Or.inr (Or.inr huLive)))⟩
            | false =>
              simp only [hRot, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hpc1
              obtain ⟨k2, s2, hk2Pos, hrun2, hpc2, hmem2, hstk2, hrc2, hf2⟩ :=
                hc.eofStep hRot s1 hpc1 hlen1 (by rw [hP1, hEnd1, heqEnd])
              refine ⟨k1 + k2, s2, desc.eofOff, by omega, fun r => by
                rw [show k1 + k2 + r = k1 + (k2 + r) by omega, hrun1, hrun2], rfl, hpc2,
                hmem2.trans hmem1, hstk2.trans hstk1, hrc2.trans hrc1,
                by simp [AVM.frameSet, hlen], by rw [hf2, hlen1], hc.eofLiveSz,
                fun u huLt huLive =>
                  scanU8Dec_frameAgree4 hlen hc.sPLt hc.sValLt hc.sCLt hc.sDLt
                    (fun _ => by rw [hf2, hP1]) (fun _ => by rw [hf2, hVal1])
                    (fun huC => by rw [hf2]; exact hC1 (huC ▸ huLive))
                    (fun huD => by rw [hf2]; exact hD1 (huD ▸ huLive))
                    (fun huP huV huC huD => by
                      rw [hf2]; exact hLive1 u huLt huP huV huC huD (Or.inr (Or.inr huLive)))⟩
          | succ m' =>
            have hlt1 : AVM.frameGet s.frame desc.sP + 1 < AVM.frameGet s.frame desc.sEnd := by
              show (AVM.frameGet s.frame desc.sP + 1).toNat < (AVM.frameGet s.frame desc.sEnd).toNat
              have : (AVM.frameGet s.frame desc.sP).toNat <
                (AVM.frameGet s.frame desc.sEnd).toNat := hlt; omega
            have hne1B :
                (AVM.frameGet s.frame desc.sP + 1 == AVM.frameGet s.frame desc.sEnd) = false := by
              simp only [beq_eq_false_iff_ne]; intro heq; rw [heq] at hlt1
              exact UInt64.lt_irrefl _ hlt1
            simp only [hne1B, Bool.and_false, Bool.false_eq_true, ↓reduceIte] at hpc1
            have hbd1 : (if desc.isRotated then
                AVM.frameGet s1.frame desc.sP < AVM.frameGet s1.frame desc.sEnd
              else AVM.frameGet s1.frame desc.sP ≤ AVM.frameGet s1.frame desc.sEnd) := by
              rw [hP1, hEnd1]; cases desc.isRotated; · exact UInt64.le_of_lt hlt1
              exact hlt1
            have hdiff1 : (AVM.frameGet s1.frame desc.sEnd).toNat -
                (AVM.frameGet s1.frame desc.sP).toNat = m' + 1 := by rw [hEnd1, hP1, hinc]; omega
            obtain ⟨ihNone, ihSome⟩ := ih s1 hpc1 hlen1 hbd1 hdiff1
            have hloopEq :
                scanU8DecLoopMem64 (AVM.frameGet s.frame desc.sEnd) desc.lim s.mem (m' + 1)
                  (AVM.frameGet s.frame desc.sP + 1)
                  (AVM.frameGet s.frame desc.sVal * 10 + (c - 48)) c (c - 48) =
                scanU8DecLoopMem64 (AVM.frameGet s1.frame desc.sEnd) desc.lim s1.mem (m' + 1)
                  (AVM.frameGet s1.frame desc.sP) (AVM.frameGet s1.frame desc.sVal)
                  (AVM.frameGet s1.frame desc.sC) (AVM.frameGet s1.frame desc.sD) := by
              rw [hEnd1, hmem1, hP1, hVal1]
              exact scanU8DecLoopMem64_congr_cd (m' + 1) _ _ _ _ _ _ (by omega) hlt1
            rw [hloopEq]; refine ⟨fun hnone => ?_, fun sExec hexec => ?_⟩
            · have hnone1 : execScanU8DecAVM desc fn.entry.toNat s1 = none := by
                unfold execScanU8DecAVM; dsimp only; rw [hdiff1]
                cases htl : scanU8DecLoopMem64 (AVM.frameGet s1.frame desc.sEnd) desc.lim s1.mem
                    (m' + 1) (AVM.frameGet s1.frame desc.sP) (AVM.frameGet s1.frame desc.sVal)
                    (AVM.frameGet s1.frame desc.sC) (AVM.frameGet s1.frame desc.sD) <;> simp_all
              obtain ⟨k2, hk2⟩ := ihNone hnone1
              exact ⟨k1 + k2, fun r => by
                rw [show k1 + k2 + 1 + r = k1 + (k2 + 1 + r) by omega, hrun1]; exact hk2 r⟩
            · cases htl : scanU8DecLoopMem64 (AVM.frameGet s1.frame desc.sEnd) desc.lim s1.mem
                  (m' + 1) (AVM.frameGet s1.frame desc.sP) (AVM.frameGet s1.frame desc.sVal)
                  (AVM.frameGet s1.frame desc.sC) (AVM.frameGet s1.frame desc.sD) with
              | none => rw [htl] at hexec; cases hexec
              | some p2 =>
                obtain ⟨ex, pF, valF, cF, dF⟩ := p2
                simp only [htl, Option.some.injEq] at hexec; subst hexec
                let nextOff := match ex with
                  | .nonDig => desc.nonDigOff | .ovf => desc.ovfOff | .eof => desc.eofOff
                let sExec1 : AVM.State := { s1 with
                  pc := fn.entry.toNat + nextOff
                  frame := AVM.frameSet (AVM.frameSet (AVM.frameSet (AVM.frameSet s1.frame
                    desc.sP pF) desc.sVal valF) desc.sC cF) desc.sD dF }
                have hexec1 : execScanU8DecAVM desc fn.entry.toNat s1 = some sExec1 := by
                  unfold execScanU8DecAVM; dsimp only; rw [hdiff1, htl]; rfl
                obtain ⟨k2, s', exitOff, hk2Pos, hrun2, hpcE1, hpc2, hmem2, hstk2, hrc2, hag2⟩ :=
                  ihSome sExec1 hexec1
                have hexitEq : exitOff = nextOff := by dsimp only [sExec1] at hpcE1; omega
                subst hexitEq
                refine ⟨k1 + k2, s', nextOff, by omega, fun r => by
                  rw [show k1 + k2 + r = k1 + (k2 + r) by omega, hrun1, hrun2], rfl, hpc2,
                  hmem2.trans hmem1, hstk2.trans hstk1, hrc2.trans hrc1,
                  by simp [AVM.frameSet, hlen], hag2.2.1, hag2.2.2.1, fun u huLt huLive => ?_⟩
                rw [← hag2.2.2.2 u huLt huLive]; dsimp only [sExec1]
                exact scanU8Dec_frameAgree4 hlen hc.sPLt hc.sValLt hc.sCLt hc.sDLt
                  (fun _ => by
                    rw [frameGet_set_ne _ hc.sPNeD, frameGet_set_ne _ hc.sPNeC,
                      frameGet_set_ne _ hc.sPNeVal,
                      frameGet_frameSet_self _ (by rw [hlen1]; exact hc.sPLt)])
                  (fun _ => by
                    rw [frameGet_set_ne _ hc.sValNeD, frameGet_set_ne _ hc.sValNeC,
                      frameGet_frameSet_self _ (by simp [AVM.frameSet, hlen1, hc.sValLt])])
                  (fun _ => by
                    rw [frameGet_set_ne _ hc.sCNeD,
                      frameGet_frameSet_self _ (by simp [AVM.frameSet, hlen1, hc.sCLt])])
                  (fun _ => frameGet_frameSet_self _ (by simp [AVM.frameSet, hlen1, hc.sDLt]))
                  (fun huP huV huC huD => by
                    rw [frameSet_getD_ne _ _ _ huD, frameSet_getD_ne _ _ _ huC,
                      frameSet_getD_ne _ _ _ huV, frameSet_getD_ne _ _ _ huP]
                    exact hLive1 u huLt huP huV huC huD (by
                      cases ex; exact Or.inl huLive; exact Or.inr (Or.inl huLive)
                      exact Or.inr (Or.inr huLive)))
        · simp only [hovf, ↓reduceIte, Option.some.injEq] at h1 ⊢
          obtain ⟨k1, s1, hk1Pos, hrun1, hpc1, hmem1, hstk1, hrc1, hlen1,
            hP1, hVal1, hC1, hD1, hLive1⟩ := h1
          refine ⟨(fun h => by cases h), fun sExec hsEq => ?_⟩; subst hsEq
          refine ⟨k1, s1, desc.ovfOff, hk1Pos, hrun1, rfl, hpc1, hmem1, hstk1, hrc1,
            by simp [AVM.frameSet, hlen], hlen1, hc.ovfLiveSz, fun u huLt huLive => ?_⟩
          exact scanU8Dec_frameAgree4 hlen hc.sPLt hc.sValLt hc.sCLt hc.sDLt
            (fun _ => hP1) (fun _ => hVal1) (fun huC => hC1 (huC ▸ huLive))
            (fun huD => hD1 (huD ▸ huLive))
            (fun huP huV huC huD => hLive1 u huLt huP huV huC huD huLive)
      · simp only [hdig, ↓reduceIte, Option.some.injEq] at h1 ⊢
        obtain ⟨k1, s1, hk1Pos, hrun1, hpc1, hmem1, hstk1, hrc1, hlen1,
          hP1, hVal1, hC1, hD1, hLive1⟩ := h1
        refine ⟨(fun h => by cases h), fun sExec hsEq => ?_⟩; subst hsEq
        refine ⟨k1, s1, desc.nonDigOff, hk1Pos, hrun1, rfl, hpc1, hmem1, hstk1, hrc1,
          by simp [AVM.frameSet, hlen], hlen1, hc.nonDigLiveSz, fun u huLt huLive => ?_⟩
        exact scanU8Dec_frameAgree4 hlen hc.sPLt hc.sValLt hc.sCLt hc.sDLt
          (fun _ => hP1) (fun _ => hVal1) (fun _ => hC1) (fun huD => hD1 (huD ▸ huLive))
          (fun huP huV huC huD => hLive1 u huLt huP huV huC huD huLive)

set_option smartUnfolding false in
private theorem checkScanU8DecAt_top_unpack {fn : FnInfo} {slice : Array Instr}
    {liveIn : Array (Array Bool)} {st : Nat} {desc : ScanU8DecDesc}
    (h : (let e := fn.entry.toNat
      match slice[st]?, slice[st + 1]? with
      | some (.jeq a0 b0 eofPc), some (.ld1 _ sP 255) =>
        if e ≤ eofPc.toNat then
          match matchCommArg? a0 b0 sP with
          | some sEnd =>
            checkScanU8DecBody fn slice liveIn st (st + 1) (some (sEnd, eofPc.toNat - e))
          | none => none
        else none
      | _, _ => none) = some desc) :
    ∃ a0 b0 eofPc sC0 sP0 sEnd0,
      slice[st]? = some (.jeq a0 b0 eofPc) ∧ slice[st + 1]? = some (.ld1 sC0 sP0 255) ∧
      fn.entry.toNat ≤ eofPc.toNat ∧ matchCommArg? a0 b0 sP0 = some sEnd0 ∧
      checkScanU8DecBody fn slice liveIn st (st + 1)
        (some (sEnd0, eofPc.toNat - fn.entry.toNat)) = some desc := by
  suffices ∀ (R : Prop), (∀ a0 b0 eofPc sC0 sP0 sEnd0,
      slice[st]? = some (.jeq a0 b0 eofPc) → slice[st + 1]? = some (.ld1 sC0 sP0 255) →
      fn.entry.toNat ≤ eofPc.toNat → matchCommArg? a0 b0 sP0 = some sEnd0 →
      checkScanU8DecBody fn slice liveIn st (st + 1)
        (some (sEnd0, eofPc.toNat - fn.entry.toNat)) = some desc → R) → R from
    this _ fun a0 b0 eofPc sC0 sP0 sEnd0 h0 h1 he hm hb =>
      ⟨a0, b0, eofPc, sC0, sP0, sEnd0, h0, h1, he, hm, hb⟩
  intro R k; revert h
  sc_pg slice[st]?, scJeq, scJeq_eq => ⟨a0, b0, eofPc⟩, h0
  sc_pg slice[st + 1]?, scLd1_255, scLd1_255_eq => ⟨sC0, sP0⟩, h1
  intro h1_chk; obtain ⟨heLe, h2_chk⟩ := sc_prop_ite h1_chk
  rcases hm : matchCommArg? a0 b0 sP0 with _ | sEnd0
  · rw [hm] at h2_chk; cases h2_chk
  · rw [hm] at h2_chk; exact k a0 b0 eofPc sC0 sP0 sEnd0 h0 h1 heLe hm h2_chk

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
  have hoffEq : nextOff = exitOff := by omega
  subst hoffEq
  obtain ⟨_, _, _, _, _, _, hsEq⟩ := scanU8ParseDec_refines_execAVM href hexec hbds
  exact ⟨k, s', nextOff, hkPos, hrun, hfr, hpc'.trans hpcE, by rw [hmem', hsEq],
    by rw [hstk', hsEq], by rw [hrc', hsEq], hag⟩

/-! ## 6. Shared `LocalSteps` Helpers & `checkScanU8WsRotAt_sound` (`ScanKernel v2`) -/

private theorem u64_ws2cmp_iff (c : UInt64) : ((c < 14 ∧ 9 ≤ c) ∨ c = 32) ↔ isAsciiWs c = true := by
  have hcLt := c.toNat_lt
  have h9 : (9 : UInt64).toNat = 9 := rfl
  unfold isAsciiWs; simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq]
  rw [UInt64.lt_iff_toNat_lt, UInt64.le_iff_toNat_le, UInt64.lt_iff_toNat_lt, h9,
    show (14 : UInt64).toNat = 14 from rfl, show (5 : UInt64).toNat = 5 from rfl]
  by_cases hge : 9 ≤ c.toNat
  · rw [UInt64.toNat_sub_of_le c 9 (by rw [UInt64.le_iff_toNat_le]; exact hge), h9]
    exact ⟨fun | .inl ⟨_, _⟩ => .inr (by omega) | .inr rfl => .inl rfl,
           fun | .inl rfl => .inr rfl | .inr _ => .inl ⟨by omega, hge⟩⟩
  · rw [UInt64.toNat_sub, h9, Nat.mod_eq_of_lt (by omega)]
    exact ⟨fun | .inl ⟨_, _⟩ => by omega | .inr rfl => .inl rfl,
           fun | .inl rfl => .inr rfl | .inr _ => by omega⟩

private theorem vmEvalCmp_ws2cmp (sh1 sh2 sh4 : UInt8) (c : UInt64) :
    let v1 := VM.vmEvalCmp 2 sh1 c 14; let v2 := VM.vmEvalCmp 5 sh2 c 9
    let v4 := VM.vmEvalCmp 0 sh4 c 32
    (((v1 &&& v2) ||| v4) != 0) = isAsciiWs c ∧ (((v2 &&& v1) ||| v4) != 0) = isAsciiWs c ∧
    ((v4 ||| (v1 &&& v2)) != 0) = isAsciiWs c ∧ ((v4 ||| (v2 &&& v1)) != 0) = isAsciiWs c := by
  have h1 : VM.vmEvalCmp 2 sh1 c 14 = if c < 14 then 1 else 0 := by
    rw [VM.vmEvalCmp_eq]; unfold evalCmp evalCmpBool; by_cases h : c < 14 <;> simp [h]
  have h2 : VM.vmEvalCmp 5 sh2 c 9 = if 9 ≤ c then 1 else 0 := by
    rw [VM.vmEvalCmp_eq]; unfold evalCmp evalCmpBool; by_cases h : 9 ≤ c <;> simp [h]
  have h4 : VM.vmEvalCmp 0 sh4 c 32 = if c = 32 then 1 else 0 := by
    rw [VM.vmEvalCmp_eq]; unfold evalCmp evalCmpBool; by_cases h : c = 32 <;> simp [h]
  have hiff := u64_ws2cmp_iff c; dsimp only; rw [h1, h2, h4]
  by_cases hws : isAsciiWs c = true
  · rcases hiff.mpr hws with ⟨ha, hb⟩ | rfl <;> simp_all
  · have hwsF : isAsciiWs c = false := Bool.eq_false_iff.mpr hws
    have hn : ¬ ((c < 14 ∧ 9 ≤ c) ∨ c = 32) := fun h => hws (hiff.mp h)
    by_cases hc : c = 32; · exact False.elim (hn (Or.inr hc))
    by_cases ha : c < 14 <;> by_cases hb : 9 ≤ c
    · exact False.elim (hn (Or.inl ⟨ha, hb⟩))
    all_goals simp [hc, ha, hb, hwsF]

public theorem sc_vmEvalCmp_eq0 (sh : UInt8) (a b : UInt64) :
    VM.vmEvalCmp 0 sh a b = if a == b then 1 else 0 := by
  rw [VM.vmEvalCmp_eq]; unfold evalCmp evalCmpBool; by_cases h : a = b <;> simp [h]
public theorem sc_and255_ld1 {mem : ByteArray} {off : USize} (h : off.toNat < mem.size) :
    ld1 mem off h &&& 255 = ld1 mem off h := by
  have hlt : (ld1 mem off h).toNat < 256 := by
    unfold ld1; simp only [UInt8.toNat_toUInt64]; exact (mem.uget off h).toNat_lt
  apply UInt64.toNat.inj; rw [UInt64.toNat_and]
  change ((ld1 mem off h).toNat &&& (2 ^ 8 - 1)) = (ld1 mem off h).toNat
  rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hlt]
public theorem sc_and32_ld4 {mem : ByteArray} {off : USize}
    (h : off.toNat + 3 < mem.size) (hsz : mem.size < USize.size) :
    ld4 mem off h hsz &&& 0xffffffff = ld4 mem off h hsz := sk_ld4_and_u32Max h hsz
public theorem sc_shl0_u32_ld4 {mem : ByteArray} {off : USize}
    (h : off.toNat + 3 < mem.size) (hsz : mem.size < USize.size) :
    (ld4 mem off h hsz <<< (0 : UInt8).toUInt64) &&& 0xffffffff = ld4 mem off h hsz := by
  rw [show (0 : UInt8).toUInt64 = 0 from rfl,
    show ld4 mem off h hsz <<< (0 : UInt64) = ld4 mem off h hsz from UInt64.toNat.inj (by
      rw [UInt64.toNat_shiftLeft]; simp [Nat.shiftLeft_zero, Nat.mod_eq_of_lt (UInt64.toNat_lt _)])]
  exact sc_and32_ld4 h hsz
public theorem sc_step_ld1 {P : Prog} {fn : FnInfo} {slice : Array Instr}
    {off : Nat} {d a : Slot} {pc : USize} {hi mem : ByteArray}
    (hwf : Prog.wf P = true) (hcode : SkCode P fn slice) (hins : slice[off]? = some (.ld1 d a 255))
    (hpc : pc.toNat = fn.entry.toNat + off) (hnext : off + 1 < slice.size)
    (hsz : mem.size < USize.size) (hhi : hi.size < USize.size)
    (hd : Frame.SlotOk hi d) (ha : Frame.SlotOk hi a)
    (hfit : (getSlotD hi a).toUSize.toNat < mem.size) :
    LocalSteps P pc hi mem (pc + 1)
      (Frame.set hi d (ld1 mem (getSlotD hi a).toUSize hfit) hd hhi) mem ∧
      (pc + 1).toNat = fn.entry.toNat + (off + 1) := by
  obtain ⟨hlt, hcd⟩ := code_at_pc hcode hpc hins; have h1 := (hcode (off + 1) hnext).1
  refine ⟨.one hlt hsz hhi hcd rfl ⟨hd, ha, fun _ _ => by rwa [← getSlotD_eq ha hhi]⟩ ?_,
    by rw [pc_add1_toNat hwf (by omega), hpc]; omega⟩
  dsimp only [vmStep0, VM.stepSafeAux]
  rw [ld1_off_congr (congrArg UInt64.toUSize (getSlotD_eq ha hhi).symm)
    (by rwa [← getSlotD_eq ha hhi]) hfit, sc_and255_ld1]
public theorem sc_step_ld4x {P : Prog} {fn : FnInfo} {slice : Array Instr}
    {off : Nat} {d b i : Slot} {pc : USize} {hi mem : ByteArray}
    (hwf : Prog.wf P = true) (hcode : SkCode P fn slice)
    (hins : slice[off]? = some (.ld4x d b i 0 0xffffffff))
    (hpc : pc.toNat = fn.entry.toNat + off) (hnext : off + 1 < slice.size)
    (hsz : mem.size < USize.size) (hhi : hi.size < USize.size)
    (hd : Frame.SlotOk hi d) (hb : Frame.SlotOk hi b) (hiOk : Frame.SlotOk hi i)
    (hfit : (scanU32Addr (getSlotD hi b) (getSlotD hi i)).toUSize.toNat + 3 < mem.size) :
    LocalSteps P pc hi mem (pc + 1)
      (Frame.set hi d (ld4 mem (scanU32Addr (getSlotD hi b) (getSlotD hi i)).toUSize hfit hsz)
        hd hhi) mem ∧ (pc + 1).toNat = fn.entry.toNat + (off + 1) :=
  sk_step_ld4x hwf hcode hins hpc hnext hsz hhi hd hb hiOk hfit
public theorem sc_step_cmpI {P : Prog} {fn : FnInfo} {slice : Array Instr}
    {off : Nat} {o : CmpCode} {d a : Slot} {imm : UInt64} {sh : UInt8}
    {pc : USize} {hi mem : ByteArray} (hwf : Prog.wf P = true) (hcode : SkCode P fn slice)
    (hins : slice[off]? = some (.cmpI o d a imm sh)) (hpc : pc.toNat = fn.entry.toNat + off)
    (hnext : off + 1 < slice.size) (hsz : mem.size < USize.size) (hhi : hi.size < USize.size)
    (hd : Frame.SlotOk hi d) (ha : Frame.SlotOk hi a) :
    LocalSteps P pc hi mem (pc + 1)
      (Frame.set hi d (VM.vmEvalCmp o sh (getSlotD hi a) imm) hd hhi) mem ∧
      (pc + 1).toNat = fn.entry.toNat + (off + 1) := by
  obtain ⟨hlt, hcd⟩ := code_at_pc hcode hpc hins; have h1 := (hcode (off + 1) hnext).1
  refine ⟨.one hlt hsz hhi hcd rfl ⟨hd, ha⟩
    (by dsimp only [vmStep0, VM.stepSafeAux]; rw [← getSlotD_eq ha hhi]),
    by rw [pc_add1_toNat hwf (by omega), hpc]; omega⟩
public theorem sc_step_cmp0 {P : Prog} {fn : FnInfo} {slice : Array Instr}
    {off : Nat} {d a b : Slot} {sh : UInt8} {pc : USize} {hi mem : ByteArray}
    (hwf : Prog.wf P = true) (hcode : SkCode P fn slice)
    (hins : slice[off]? = some (.cmp 0 d a b sh)) (hpc : pc.toNat = fn.entry.toNat + off)
    (hnext : off + 1 < slice.size) (hsz : mem.size < USize.size) (hhi : hi.size < USize.size)
    (hd : Frame.SlotOk hi d) (ha : Frame.SlotOk hi a) (hb : Frame.SlotOk hi b) :
    LocalSteps P pc hi mem (pc + 1)
      (Frame.set hi d (if getSlotD hi a == getSlotD hi b then 1 else 0) hd hhi) mem ∧
      (pc + 1).toNat = fn.entry.toNat + (off + 1) := by
  obtain ⟨hlt, hcd⟩ := code_at_pc hcode hpc hins; have h1 := (hcode (off + 1) hnext).1
  refine ⟨.one hlt hsz hhi hcd rfl ⟨hd, ha, hb⟩ ?_,
    by rw [pc_add1_toNat hwf (by omega), hpc]; omega⟩
  dsimp only [vmStep0, VM.stepSafeAux]
  rw [← getSlotD_eq ha hhi, ← getSlotD_eq hb hhi, sc_vmEvalCmp_eq0]
public theorem sc_step_and {P : Prog} {fn : FnInfo} {slice : Array Instr}
    {off : Nat} {d a b : Slot} {pc : USize} {hi mem : ByteArray}
    (hwf : Prog.wf P = true) (hcode : SkCode P fn slice) (hins : slice[off]? = some (.and d a b))
    (hpc : pc.toNat = fn.entry.toNat + off) (hnext : off + 1 < slice.size)
    (hsz : mem.size < USize.size) (hhi : hi.size < USize.size)
    (hd : Frame.SlotOk hi d) (ha : Frame.SlotOk hi a) (hb : Frame.SlotOk hi b) :
    LocalSteps P pc hi mem (pc + 1) (Frame.set hi d (getSlotD hi a &&& getSlotD hi b) hd hhi) mem ∧
      (pc + 1).toNat = fn.entry.toNat + (off + 1) := by
  obtain ⟨hlt, hcd⟩ := code_at_pc hcode hpc hins; have h1 := (hcode (off + 1) hnext).1
  refine ⟨.one hlt hsz hhi hcd rfl ⟨hd, ha, hb⟩
    (by dsimp only [vmStep0, VM.stepSafeAux]; rw [← getSlotD_eq ha hhi, ← getSlotD_eq hb hhi]),
    by rw [pc_add1_toNat hwf (by omega), hpc]; omega⟩
public theorem sc_step_or {P : Prog} {fn : FnInfo} {slice : Array Instr}
    {off : Nat} {d a b : Slot} {pc : USize} {hi mem : ByteArray}
    (hwf : Prog.wf P = true) (hcode : SkCode P fn slice) (hins : slice[off]? = some (.or d a b))
    (hpc : pc.toNat = fn.entry.toNat + off) (hnext : off + 1 < slice.size)
    (hsz : mem.size < USize.size) (hhi : hi.size < USize.size)
    (hd : Frame.SlotOk hi d) (ha : Frame.SlotOk hi a) (hb : Frame.SlotOk hi b) :
    LocalSteps P pc hi mem (pc + 1) (Frame.set hi d (getSlotD hi a ||| getSlotD hi b) hd hhi) mem ∧
      (pc + 1).toNat = fn.entry.toNat + (off + 1) := by
  obtain ⟨hlt, hcd⟩ := code_at_pc hcode hpc hins; have h1 := (hcode (off + 1) hnext).1
  refine ⟨.one hlt hsz hhi hcd rfl ⟨hd, ha, hb⟩
    (by dsimp only [vmStep0, VM.stepSafeAux]; rw [← getSlotD_eq ha hhi, ← getSlotD_eq hb hhi]),
    by rw [pc_add1_toNat hwf (by omega), hpc]; omega⟩
public theorem sc_step_shlI {P : Prog} {fn : FnInfo} {slice : Array Instr}
    {off : Nat} {d a : Slot} {sh : UInt8} {mask : UInt64} {pc : USize} {hi mem : ByteArray}
    (hwf : Prog.wf P = true) (hcode : SkCode P fn slice)
    (hins : slice[off]? = some (.shlI d a sh mask)) (hpc : pc.toNat = fn.entry.toNat + off)
    (hnext : off + 1 < slice.size) (hsz : mem.size < USize.size) (hhi : hi.size < USize.size)
    (hd : Frame.SlotOk hi d) (ha : Frame.SlotOk hi a) :
    LocalSteps P pc hi mem (pc + 1)
      (Frame.set hi d ((getSlotD hi a <<< sh.toUInt64) &&& mask) hd hhi) mem ∧
      (pc + 1).toNat = fn.entry.toNat + (off + 1) := by
  obtain ⟨hlt, hcd⟩ := code_at_pc hcode hpc hins; have h1 := (hcode (off + 1) hnext).1
  refine ⟨.one hlt hsz hhi hcd rfl ⟨hd, ha⟩
    (by dsimp only [vmStep0, VM.stepSafeAux]; rw [← getSlotD_eq ha hhi]),
    by rw [pc_add1_toNat hwf (by omega), hpc]; omega⟩
public theorem sc_step_addI1 {P : Prog} {fn : FnInfo} {slice : Array Instr}
    {off : Nat} {d a : Slot} {mask : UInt64} {pc : USize} {hi mem : ByteArray}
    (hwf : Prog.wf P = true) (hcode : SkCode P fn slice)
    (hins : slice[off]? = some (.addI d a 1 mask)) (hpc : pc.toNat = fn.entry.toNat + off)
    (hnext : off + 1 < slice.size) (hsz : mem.size < USize.size) (hhi : hi.size < USize.size)
    (hd : Frame.SlotOk hi d) (ha : Frame.SlotOk hi a) :
    LocalSteps P pc hi mem (pc + 1) (Frame.set hi d ((getSlotD hi a + 1) &&& mask) hd hhi) mem ∧
      (pc + 1).toNat = fn.entry.toNat + (off + 1) := by
  obtain ⟨hlt, hcd⟩ := code_at_pc hcode hpc hins; have h1 := (hcode (off + 1) hnext).1
  refine ⟨.one hlt hsz hhi hcd rfl ⟨hd, ha⟩
    (by dsimp only [vmStep0, VM.stepSafeAux]; rw [← getSlotD_eq ha hhi]),
    by rw [pc_add1_toNat hwf (by omega), hpc]; omega⟩
public theorem sc_step_jnz {P : Prog} {fn : FnInfo} {slice : Array Instr}
    {off : Nat} {c : Slot} {tgt : UInt32} {pc : USize} {hi mem : ByteArray}
    (hwf : Prog.wf P = true) (hcode : SkCode P fn slice) (hins : slice[off]? = some (.jnz c tgt))
    (hpc : pc.toNat = fn.entry.toNat + off) (hnext : off + 1 < slice.size)
    (hsz : mem.size < USize.size) (hhi : hi.size < USize.size) (hc : Frame.SlotOk hi c) :
    LocalSteps P pc hi mem (if getSlotD hi c != 0 then tgt.toUSize else pc + 1) hi mem ∧
      (pc + 1).toNat = fn.entry.toNat + (off + 1) := by
  obtain ⟨hlt, hcd⟩ := code_at_pc hcode hpc hins; have h1 := (hcode (off + 1) hnext).1
  refine ⟨.one hlt hsz hhi hcd rfl hc
    (by dsimp only [vmStep0, VM.stepSafeAux]; rw [← getSlotD_eq hc hhi]),
    by rw [pc_add1_toNat hwf (by omega), hpc]; omega⟩
public theorem sc_step_jeq {P : Prog} {fn : FnInfo} {slice : Array Instr}
    {off : Nat} {a b : Slot} {tgt : UInt32} {pc : USize} {hi mem : ByteArray}
    (hwf : Prog.wf P = true) (hcode : SkCode P fn slice) (hins : slice[off]? = some (.jeq a b tgt))
    (hpc : pc.toNat = fn.entry.toNat + off) (hnext : off + 1 < slice.size)
    (hsz : mem.size < USize.size) (hhi : hi.size < USize.size)
    (ha : Frame.SlotOk hi a) (hb : Frame.SlotOk hi b) :
    LocalSteps P pc hi mem (if getSlotD hi a == getSlotD hi b then tgt.toUSize else pc + 1) hi mem ∧
      (pc + 1).toNat = fn.entry.toNat + (off + 1) := by
  obtain ⟨hlt, hcd⟩ := code_at_pc hcode hpc hins; have h1 := (hcode (off + 1) hnext).1
  refine ⟨.one hlt hsz hhi hcd rfl ⟨ha, hb⟩
    (by dsimp only [vmStep0, VM.stepSafeAux]; rw [← getSlotD_eq ha hhi, ← getSlotD_eq hb hhi]),
    by rw [pc_add1_toNat hwf (by omega), hpc]; omega⟩
public theorem sc_step_jult {P : Prog} {fn : FnInfo} {slice : Array Instr}
    {off : Nat} {a b : Slot} {tgt : UInt32} {pc : USize} {hi mem : ByteArray}
    (hwf : Prog.wf P = true) (hcode : SkCode P fn slice) (hins : slice[off]? = some (.jult a b tgt))
    (hpc : pc.toNat = fn.entry.toNat + off) (hnext : off + 1 < slice.size)
    (hsz : mem.size < USize.size) (hhi : hi.size < USize.size)
    (ha : Frame.SlotOk hi a) (hb : Frame.SlotOk hi b) :
    LocalSteps P pc hi mem (if getSlotD hi a < getSlotD hi b then tgt.toUSize else pc + 1) hi mem ∧
      (pc + 1).toNat = fn.entry.toNat + (off + 1) :=
  sk_step_jult hwf hcode hins hpc hnext hsz hhi ha hb
public theorem sc_step_jmp {P : Prog} {fn : FnInfo} {slice : Array Instr}
    {off : Nat} {tgt : UInt32} {pc : USize} {hi mem : ByteArray}
    (hcode : SkCode P fn slice) (hins : slice[off]? = some (.jmp tgt))
    (hpc : pc.toNat = fn.entry.toNat + off) (hsz : mem.size < USize.size)
    (hhi : hi.size < USize.size) : LocalSteps P pc hi mem tgt.toUSize hi mem := by
  obtain ⟨hlt, hcd⟩ := code_at_pc hcode hpc hins; exact .one hlt hsz hhi hcd rfl trivial rfl
public theorem sc_step_incjlt {P : Prog} {fn : FnInfo} {slice : Array Instr}
    {off : Nat} {i lim : Slot} {tgt : UInt32} {pc : USize} {hi mem : ByteArray}
    (hwf : Prog.wf P = true) (hcode : SkCode P fn slice)
    (hins : slice[off]? = some (.incjlt i lim tgt)) (hpc : pc.toNat = fn.entry.toNat + off)
    (hnext : off + 1 < slice.size) (hsz : mem.size < USize.size) (hhi : hi.size < USize.size)
    (hiOk : Frame.SlotOk hi i) (hlimOk : Frame.SlotOk hi lim) (hne : i ≠ lim) :
    let v := getSlotD hi i + 1; let hi' := Frame.set hi i v hiOk hhi
    LocalSteps P pc hi mem (if v < getSlotD hi lim then tgt.toUSize else pc + 1) hi' mem ∧
      (pc + 1).toNat = fn.entry.toNat + (off + 1) :=
  sk_step_incjlt hwf hcode hins hpc hnext hsz hhi hiOk hlimOk hne
public theorem sc_frameLiveAgree_of_getSlotD {ns : UInt16} {row : Array Bool}
    {hiA hiB : ByteArray} (hrow : row.size = ns.toNat)
    (hnsA : ns.toNat * 8 ≤ hiA.size) (hszA : hiA.size < USize.size)
    (hnsB : ns.toNat * 8 ≤ hiB.size) (hszB : hiB.size < USize.size)
    (hget : ∀ s : Slot, s.toNat < ns.toNat → row.getD s.toNat false = true →
      getSlotD hiA s = getSlotD hiB s) :
    FrameLiveAgree ns row hiA hiB :=
  ⟨hrow, hnsA, hszA, hnsB, hszB, fun s hs hlv hA hB hsA hsB => by
    have := hget s hs hlv; rw [getSlotD_eq hA hsA, getSlotD_eq hB hsB] at this; exact this.symm⟩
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
private theorem sc_frame_sz {hi' hi : ByteArray} {ns : Nat}
    (heq : hi'.size = hi.size) (hhi : hi.size < USize.size) (hns : ns * 8 ≤ hi.size) :
    hi'.size < USize.size ∧ ns * 8 ≤ hi'.size := ⟨heq ▸ hhi, heq ▸ hns⟩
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
    (ht1D : sC? = some t1 ∨
      ((liveIn.getD (contPc.toNat - fn.entry.toNat + 1) #[]).getD t1.toNat false = false ∧
        (liveIn.getD (st + 7) #[]).getD t1.toNat false = false))
    (ht2D : sC? = some t2 ∨
      ((liveIn.getD (contPc.toNat - fn.entry.toNat + 1) #[]).getD t2.toNat false = false ∧
        (liveIn.getD (st + 7) #[]).getD t2.toNat false = false))
    (ht3D : sC? = some t3 ∨
      ((liveIn.getD (contPc.toNat - fn.entry.toNat + 1) #[]).getD t3.toNat false = false ∧
        (liveIn.getD (st + 7) #[]).getD t3.toNat false = false))
    (ht4D : sC? = some t4 ∨
      ((liveIn.getD (contPc.toNat - fn.entry.toNat + 1) #[]).getD t4.toNat false = false ∧
        (liveIn.getD (st + 7) #[]).getD t4.toNat false = false))
    (ht5D : sC? = some t5 ∨
      ((liveIn.getD (contPc.toNat - fn.entry.toNat + 1) #[]).getD t5.toNat false = false ∧
        (liveIn.getD (st + 7) #[]).getD t5.toNat false = false)) :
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
    intro _ hiC _ _ _ hltC _; exact absurd (UInt64.lt_iff_toNat_lt.mp hltC) (by omega)
  | succ m ih =>
    intro pcC hiC hszC hpcC hEndC hltC hdiffC
    obtain ⟨hhiC, hnsC⟩ := sc_frame_sz hszC hhi hns; have okC0 := slotOk_of_lt hnsC hCLt
    let p := getSlotD hiC sP; let c := ld1 mem p.toUSize (scanU8_ptr_lt hsz hltC hend)
    have hdiffP : (getSlotD hi sEnd).toNat - p.toNat = m + 1 := hdiffC
    obtain ⟨st0, hpc1⟩ := sc_step_ld1 hwf hcode hs0 hpcC (by omega) hsz hhiC
      okC0 (slotOk_of_lt hnsC hPLt) (scanU8_ptr_lt hsz hltC hend)
    let hi1 := Frame.set hiC sC c okC0 hhiC
    have hsz1 : hi1.size = hi.size := (Frame.set_size ..).trans hszC
    obtain ⟨hhi1, hns1⟩ := sc_frame_sz hsz1 hhi hns; have ok1_1 := slotOk_of_lt hns1 ht1Lt
    obtain ⟨st1, hpc2⟩ := sc_step_cmpI hwf hcode hs1 hpc1 (by omega) hsz hhi1
      ok1_1 (slotOk_of_lt hns1 hCLt)
    have hC1 : getSlotD hi1 sC = c := getSlotD_set_same okC0 hhiC
    let v1 := VM.vmEvalCmp 2 sh1 c 14; let hi2 := Frame.set hi1 t1 v1 ok1_1 hhi1
    have hsz2 : hi2.size = hi.size := (Frame.set_size ..).trans hsz1
    obtain ⟨hhi2, hns2⟩ := sc_frame_sz hsz2 hhi hns
    have st1' : LocalSteps P (pcC + 1) hi1 mem (pcC + 1 + 1) hi2 mem := by
      simpa [hi2, v1, hC1] using st1
    have ok2_2 := slotOk_of_lt hns2 ht2Lt
    obtain ⟨st2, hpc3⟩ := sc_step_cmpI hwf hcode hs2 hpc2 (by omega) hsz hhi2
      ok2_2 (slotOk_of_lt hns2 hCLt)
    have hC2 : getSlotD hi2 sC = c := by rw [getSlotD_set_ne ok1_1 hhi1 ht1C.symm, hC1]
    let v2 := VM.vmEvalCmp 5 sh2 c 9; let hi3 := Frame.set hi2 t2 v2 ok2_2 hhi2
    have hsz3 : hi3.size = hi.size := (Frame.set_size ..).trans hsz2
    obtain ⟨hhi3, hns3⟩ := sc_frame_sz hsz3 hhi hns
    have st2' : LocalSteps P (pcC + 1 + 1) hi2 mem (pcC + 1 + 1 + 1) hi3 mem := by
      simpa [hi3, v2, hC2] using st2
    have ok3_3 := slotOk_of_lt hns3 ht3Lt; have ok1_3 := slotOk_of_lt hns3 ht1Lt
    have ok2_3 := slotOk_of_lt hns3 ht2Lt
    have okA3 : Frame.SlotOk hi3 a3 := by rcases hAndA with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
    have okB3 : Frame.SlotOk hi3 b3 := by rcases hAndA with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
    obtain ⟨st3, hpc4⟩ := sc_step_and hwf hcode hs3 hpc3 (by omega) hsz hhi3 ok3_3 okA3 okB3
    have h3_1 : getSlotD hi3 t1 = v1 := by
      rw [getSlotD_set_ne ok2_2 hhi2 ht21.symm, getSlotD_set_same ok1_1 hhi1]
    have h3_2 : getSlotD hi3 t2 = v2 := getSlotD_set_same ok2_2 hhi2
    let v3 := getSlotD hi3 a3 &&& getSlotD hi3 b3; let hi4 := Frame.set hi3 t3 v3 ok3_3 hhi3
    have hsz4 : hi4.size = hi.size := (Frame.set_size ..).trans hsz3
    obtain ⟨hhi4, hns4⟩ := sc_frame_sz hsz4 hhi hns; have ok4_4 := slotOk_of_lt hns4 ht4Lt
    obtain ⟨st4, hpc5⟩ := sc_step_cmpI hwf hcode hs4 hpc4 (by omega) hsz hhi4
      ok4_4 (slotOk_of_lt hns4 hCLt)
    have hC4 : getSlotD hi4 sC = c := by
      rw [getSlotD_set_ne ok3_3 hhi3 ht3C.symm, getSlotD_set_ne ok2_2 hhi2 ht2C.symm, hC2]
    let v4 := VM.vmEvalCmp 0 sh4 c 32; let hi5 := Frame.set hi4 t4 v4 ok4_4 hhi4
    have hsz5 : hi5.size = hi.size := (Frame.set_size ..).trans hsz4
    obtain ⟨hhi5, hns5⟩ := sc_frame_sz hsz5 hhi hns
    have st4' : LocalSteps P (pcC + 1 + 1 + 1 + 1) hi4 mem (pcC + 1 + 1 + 1 + 1 + 1) hi5 mem := by
      simpa [hi5, v4, hC4] using st4
    have ok5_5 := slotOk_of_lt hns5 ht5Lt; have ok3_5 := slotOk_of_lt hns5 ht3Lt
    have ok4_5 := slotOk_of_lt hns5 ht4Lt
    have okA5 : Frame.SlotOk hi5 a5 := by rcases hOrA with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
    have okB5 : Frame.SlotOk hi5 b5 := by rcases hOrA with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
    obtain ⟨st5, hpc6⟩ := sc_step_or hwf hcode hs5 hpc5 (by omega) hsz hhi5 ok5_5 okA5 okB5
    have h5_3 : getSlotD hi5 t3 = v3 := by
      rw [getSlotD_set_ne ok4_4 hhi4 ht43.symm, getSlotD_set_same ok3_3 hhi3]
    have h5_4 : getSlotD hi5 t4 = v4 := getSlotD_set_same ok4_4 hhi4
    let v5 := getSlotD hi5 a5 ||| getSlotD hi5 b5; let hi6 := Frame.set hi5 t5 v5 ok5_5 hhi5
    have hsz6 : hi6.size = hi.size := (Frame.set_size ..).trans hsz5
    obtain ⟨hhi6, hns6⟩ := sc_frame_sz hsz6 hhi hns
    have hv5Eq : (v5 != 0) = isAsciiWs c := by
      have hwsAll := vmEvalCmp_ws2cmp sh1 sh2 sh4 c; dsimp only [v5]
      rcases hOrA with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rw [h5_3, h5_4] <;> dsimp only [v3] <;>
        rcases hAndA with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rw [h3_1, h3_2] <;>
        first | exact hwsAll.1 | exact hwsAll.2.1 | exact hwsAll.2.2.1 | exact hwsAll.2.2.2
    have h05 : LocalSteps P pcC hiC mem (pcC + 1 + 1 + 1 + 1 + 1 + 1) hi6 mem :=
      ((((st0.trans st1').trans st2').trans st3).trans st4').trans st5
    have hpres6 : ∀ s : Slot, s ≠ sC → s ≠ t1 → s ≠ t2 → s ≠ t3 → s ≠ t4 → s ≠ t5 →
        getSlotD hi6 s = getSlotD hiC s := fun s hSC h1 h2 h3 h4 h5 => by
      rw [getSlotD_set_ne ok5_5 hhi5 h5, getSlotD_set_ne ok4_4 hhi4 h4,
        getSlotD_set_ne ok3_3 hhi3 h3, getSlotD_set_ne ok2_2 hhi2 h2,
        getSlotD_set_ne ok1_1 hhi1 h1, getSlotD_set_ne okC0 hhiC hSC]
    have h6P : getSlotD hi6 sP = p :=
      hpres6 sP hCP.symm ht1P.symm ht2P.symm ht3P.symm ht4P.symm ht5P.symm
    have h6End := (hpres6 sEnd hCEnd.symm ht1End.symm ht2End.symm ht3End.symm ht4End.symm
      ht5End.symm).trans hEndC
    have h6C : ∀ sc, sC? = some sc → getSlotD hi6 sc = c := fun sc hsc => by
      rw [← hsCdef] at hsc; split at hsc
      · rename_i hcondC; cases hsc; simp only [Bool.and_eq_true, bne_iff_ne] at hcondC
        rw [getSlotD_set_ne ok5_5 hhi5 hcondC.1.2.symm,
          getSlotD_set_ne ok4_4 hhi4 hcondC.1.1.symm, hC4]
      · cases hsc
    have h6Live : ∀ s : Slot, s.toNat < fn.numSlots.toNat → s ≠ sP → sC? ≠ some s →
        ((liveIn.getD (contPc.toNat - fn.entry.toNat + 1) #[]).getD s.toNat false = true ∨
         (liveIn.getD (st + 7) #[]).getD s.toNat false = true) →
        getSlotD hi6 s = getSlotD hiC s := fun s _ _ hneSc hlv => by
      have hneC : s ≠ sC := fun heq => by
        subst heq; rcases hCDead with hIsSome | hdead
        · rw [← hsCdef] at hIsSome hneSc; split at hIsSome <;> simp_all
        · simp only [Bool.or_eq_false_iff] at hdead; rcases hlv with h1 | h2 <;> simp_all
      have neT : ∀ t : Slot,
          (sC? = some t ∨
            ((liveIn.getD (contPc.toNat - fn.entry.toNat + 1) #[]).getD t.toNat false = false ∧
             (liveIn.getD (st + 7) #[]).getD t.toNat false = false)) → s ≠ t :=
        fun t ht heq => by
          subst heq; rcases ht with h1 | ⟨hdE, hdN⟩; · exact hneSc h1
          rcases hlv with hl | hl <;> simp_all
      exact hpres6 s hneC (neT t1 ht1D) (neT t2 ht2D) (neT t3 ht3D) (neT t4 ht4D) (neT t5 ht5D)
    obtain ⟨st6, hpc7⟩ := sc_step_jnz hwf hcode hs6 hpc6 (by omega) hsz hhi6
      (slotOk_of_lt hns6 ht5Lt)
    rw [getSlotD_set_same ok5_5 hhi5, hv5Eq] at st6
    by_cases hws : isAsciiWs c = true
    · rw [scanU8SkipWsCore_step_ws hltC hws]; simp only [hws, ↓reduceIte] at st6
      have h06 := h05.trans st6
      have hpcCont : contPc.toUSize.toNat = fn.entry.toNat + (contPc.toNat - fn.entry.toNat) := by
        rw [UInt32.toNat_toUSize]; omega
      have okP_6 := slotOk_of_lt hns6 hPLt
      obtain ⟨st7, hpcEof⟩ := sc_step_incjlt hwf hcode hContIns hpcCont hContBd hsz hhi6
        okP_6 (slotOk_of_lt hns6 hEndLt) hPEnd
      rw [h6P, h6End] at st7; let hi7 := Frame.set hi6 sP (p + 1) okP_6 hhi6
      have hsz7 : hi7.size = hi.size := (Frame.set_size ..).trans hsz6
      have hinc : (p + 1).toNat = p.toNat + 1 := by
        have hltN : p.toNat < (getSlotD hi sEnd).toNat := hltC
        have hlt64 := (getSlotD hi sEnd).toNat_lt; have h1 : (1 : UInt64).toNat = 1 := rfl
        rw [UInt64.toNat_add, h1]; exact Nat.mod_eq_of_lt (by omega)
      cases m with
      | zero =>
        have hnlt : ¬ (p + 1 < getSlotD hi sEnd) := fun h => by
          have : (p + 1).toNat < (getSlotD hi sEnd).toNat := h; omega
        simp only [hnlt, ↓reduceIte] at st7; rw [scanU8SkipWsCore_done hnlt]
        refine ⟨contPc.toUSize + 1, hi7, hpcEof, h06.trans st7, hsz7,
          getSlotD_set_same okP_6 hhi6, (fun sc hsc => ?_), (fun s hsLt hsP hsc hlv => ?_)⟩
        · have hscNeP : sc ≠ sP := by rw [← hsCdef] at hsc; split at hsc <;> cases hsc; exact hCP
          rw [getSlotD_set_ne okP_6 hhi6 hscNeP]; exact h6C sc hsc
        · rw [getSlotD_set_ne okP_6 hhi6 hsP]; exact h6Live s hsLt hsP hsc hlv
      | succ m' =>
        have hlt1 : p + 1 < getSlotD hi sEnd := UInt64.lt_iff_toNat_lt.mpr (by omega)
        simp only [hlt1, ↓reduceIte] at st7
        rw [scanU8SkipWsCore_congr_init (c2 := 0) (p2 := 0) hlt1]
        have hpcBack : backPc.toUSize.toNat = fn.entry.toNat + st := by
          rw [UInt32.toNat_toUSize, hBackEq]
        have h7P : getSlotD hi7 sP = p + 1 := getSlotD_set_same okP_6 hhi6
        have h7End : getSlotD hi7 sEnd = getSlotD hi sEnd :=
          (getSlotD_set_ne okP_6 hhi6 hPEnd.symm).trans h6End
        have hih := ih backPc.toUSize hi7 hsz7 hpcBack h7End (by rw [h7P]; exact hlt1)
          (by rw [h7P, hinc]; exact Nat.sub_eq_of_eq_add (by omega))
        rw [h7P] at hih
        obtain ⟨pcEnd, hiEnd, hpcEnd, hsteps2, hszEnd, hEndP, hEndC', hEndLive⟩ := hih
        exact ⟨pcEnd, hiEnd, hpcEnd, (h06.trans st7).trans hsteps2, hszEnd, hEndP, hEndC',
          fun s hsLt hsP hsc hlv => (hEndLive s hsLt hsP hsc hlv).trans
            ((getSlotD_set_ne okP_6 hhi6 hsP).trans (h6Live s hsLt hsP hsc hlv))⟩
    · have hwsF := Bool.eq_false_iff.mpr hws; rw [scanU8SkipWsCore_step_stop hltC hwsF]
      simp only [hwsF, Bool.false_eq_true, ↓reduceIte] at st6
      exact ⟨pcC + 1 + 1 + 1 + 1 + 1 + 1 + 1, hi6, hpc7, h05.trans st6, hsz6, h6P, h6C, h6Live⟩
set_option smartUnfolding false in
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
  unfold checkScanU8WsRotAt at hchk; obtain ⟨hpreF, hchk0⟩ := sc_ite_none hchk; clear hchk
  have hst7 : st + 7 < slice.size := by
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not] at hpreF; omega
  revert hchk0
  sc_pg slice[st]?, scLd1_255, scLd1_255_eq => ⟨sC, sP⟩, hs0
  sc_pg slice[st + 1]?, (scCmpI_ci 2 14), scCmpI_ci_eq => ⟨t1, sC1, sh1⟩, hs1
  sc_pg slice[st + 2]?, (scCmpI_ci 5 9), scCmpI_ci_eq => ⟨t2, sC2, sh2⟩, hs2
  sc_pg slice[st + 3]?, scAnd, scAnd_eq => ⟨t3, a3, b3⟩, hs3
  sc_pg slice[st + 4]?, (scCmpI_ci 0 32), scCmpI_ci_eq => ⟨t4, sC4, sh4⟩, hs4
  sc_pg slice[st + 5]?, scOr, scOr_eq => ⟨t5, a5, b5⟩, hs5
  sc_pg slice[st + 6]?, scJnz, scJnz_eq => ⟨t5', contPc⟩, hs6
  intro hchk1; obtain ⟨hHdrC, hchk2⟩ := sc_ite_bind hchk1; clear hchk1
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hHdrC
  rcases hHdrC with ⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, hAndA⟩, hOrA⟩, hContLe⟩; subst sC1 sC2 sC4 t5'
  obtain ⟨hContBd, hchk3⟩ := sc_prop_ite hchk2; clear hchk2; revert hchk3
  sc_pg slice[contPc.toNat - fn.entry.toNat]?, scIncjlt, scIncjlt_eq => ⟨sPc, sEnd, backPc⟩, hCI
  intro hchk4; obtain ⟨hcond0, hchkEq⟩ := sc_ite_some hchk4; clear hchk4
  generalize hsCdef : (if (t4 != sC && t5 != sC) &&
      ((liveIn.getD (contPc.toNat - fn.entry.toNat + 1) #[]).getD sC.toNat false ||
        (liveIn.getD (st + 7) #[]).getD sC.toNat false) then some sC else none) = sC?
    at hcond0 hchkEq
  have hPcEq : sPc = sP := by
    have hc := hcond0; simp only [Bool.and_eq_true, beq_iff_eq] at hc; exact hc.1.1.1.1.1.1
  subst sPc; rw [beq_self_eq_true, Bool.true_and] at hcond0
  exact k sC sP t1 t2 t3 a3 b3 t4 t5 a5 b5 sEnd sh1 sh2 sh4 contPc backPc sC?
    hst7 hContLe hContBd hs0 hs1 hs2 hs3 hs4 hs5 hs6 hCI hAndA hOrA hsCdef hcond0 hchkEq.symm

/-- Soundness of `checkScanU8WsRotAt` + `execScanU8WsRotHi` (`<= std3`). -/
public theorem checkScanU8WsRotAt_sound {P : Prog} {fn : FnInfo} {slice : Array Instr}
    {liveIn : Array (Array Bool)} {st : Nat} {desc : ScanU8WsDesc}
    {pc : USize} {hi hi' mem : ByteArray} {bank : CallBank} {nextOff : Nat}
    (hwf : Prog.wf P = true) (hfn : fn ∈ P.fns.toList)
    (hslice : slice = extractSlice P.code fn)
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
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, bne_iff_ne, decide_eq_true_eq,
      List.all_cons, List.all_nil, Bool.and_true, Bool.not_eq_true'] at hcond
    rcases hcond with ⟨⟨⟨⟨⟨hBackEq, hEofSz⟩, hNwSz⟩, hBds⟩, hDisj⟩, hDead⟩
    rcases hBds with ⟨⟨⟨hPLt, hEndLt⟩, hCLt⟩, ht1Lt, ht2Lt, ht3Lt, ht4Lt, ht5Lt⟩
    rcases hDisj with ⟨⟨⟨⟨⟨⟨⟨⟨hPEnd, hCP⟩, hCEnd⟩, ht1C⟩, ht2C⟩, ht21⟩, ht3C⟩, ht43⟩,
      ⟨ht1P, ht1End⟩, ⟨ht2P, ht2End⟩, ⟨ht3P, ht3End⟩, ⟨ht4P, ht4End⟩, ⟨ht5P, ht5End⟩⟩
    rcases hDead with ⟨hCDead, ht1D, ht2D, ht3D, ht4D, ht5D⟩
    have hOkP : sP.toNat * 8 + 7 < hi.size := slotOk_of_lt hns hPLt
    have hOkEnd : sEnd.toNat * 8 + 7 < hi.size := slotOk_of_lt hns hEndLt
    unfold execScanU8WsRotHi at hexec; simp only [hOkP, hOkEnd, ↓reduceDIte] at hexec
    cases hrot : scanU8SkipWsRot (Frame.get hi sP hOkP hhi)
        (Frame.get hi sEnd hOkEnd hhi) mem with
    | none => rw [hrot] at hexec; cases hexec
    | some res =>
      obtain ⟨isEof, pFinal, lastC⟩ := res; rw [hrot] at hexec; dsimp only at hexec
      unfold scanU8SkipWsRot at hrot; split at hrot; rotate_left; cases hrot
      rename_i hBdsChk; simp only [Option.some.injEq, Prod.mk.injEq] at hrot
      have hBdsParts : Frame.get hi sP hOkP hhi < Frame.get hi sEnd hOkEnd hhi ∧
          (Frame.get hi sEnd hOkEnd hhi).toNat ≤ mem.size := by
        have husz : USize.size ≤ 2 ^ 64 := USize.size_le
        have hszNat : mem.size.toUInt64.toNat = mem.size := by
          rw [Nat.toUInt64, UInt64.toNat_ofNat']; exact Nat.mod_eq_of_lt (by omega)
        simp only [checkScanU8WsRotBounds, hsz, scanMemU64Size_eq_toUInt64 hsz, ↓reduceDIte,
          Bool.and_eq_true, decide_eq_true_eq] at hBdsChk
        exact ⟨hBdsChk.1, by have : (Frame.get hi sEnd hOkEnd hhi).toNat ≤
          mem.size.toUInt64.toNat := hBdsChk.2; omega⟩
      have hend : (getSlotD hi sEnd).toNat ≤ mem.size := getSlotD_eq hOkEnd hhi ▸ hBdsParts.2
      have hlt0 : getSlotD hi sP < getSlotD hi sEnd := by
        rw [getSlotD_eq hOkP hhi, getSlotD_eq hOkEnd hhi]; exact hBdsParts.1
      have hmain := checkScanU8WsRotAt_loop hwf hcode hsz hhi hns hend hst7 hContBd hContLe
        hBackEq hs0 hs1 hs2 hs3 hs4 hs5 hs6 hContIns hAndA hOrA hsCdef hPLt hEndLt hCLt ht1Lt
        ht2Lt ht3Lt ht4Lt ht5Lt hPEnd hCP hCEnd ht1C ht2C ht21 ht3C ht43 ht1P ht1End ht2P ht2End
        ht3P ht3End ht4P ht4End ht5P ht5End hCDead ht1D ht2D ht3D ht4D ht5D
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
    have hne : (a &&& 1).toNat ≠ 0 := by
      intro hz; have : (a &&& 1) = 0 := UInt64.toNat.inj hz; simp [this] at h
    have h1n : (1 : UInt64).toNat = 1 := rfl; exact UInt64.toNat.inj (by omega)
  apply UInt64.eq_of_toBitVec_eq; apply BitVec.eq_of_getElem_eq; intro k hk
  cases k with
  | zero =>
    have h0 : (a &&& 1).toBitVec[0] = true := by rw [h1]; simp
    simp only [UInt64.toBitVec_and, BitVec.getElem_and, Bool.and_eq_true] at h0; simp [h0.1]
  | succ k' => simp

public theorem scanU32OrEq_step1 {P : Prog} {fn : FnInfo} {slice : Array Instr} {st : Nat}
    {t0 sBase sIdx t1 a1 b1 sAcc a2 b2 sLim sTarget : Slot} {sh1 : UInt8}
    {maskIdx : UInt64} {backPc : UInt32} {idx32 : Bool}
    (hwf : Prog.wf P = true)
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
  obtain ⟨st0, hpc1⟩ := sc_step_ld4x hwf hcode hs0 hpcC (by omega) hsz hhiC
    ok0 (slotOk_of_lt hnsC hBaseLt) (slotOk_of_lt hnsC hIdxLt) hfitC
  let hi1 := Frame.set hiC t0 vC ok0 hhiC; have hsz1 : hi1.size = hiC.size := Frame.set_size ..
  obtain ⟨hhi1, hns1⟩ := sc_frame_sz hsz1 hhiC hnsC
  have ok1_1 := slotOk_of_lt hns1 ht1Lt; have ok0_1 := slotOk_of_lt hns1 ht0Lt
  have okTgt_1 := slotOk_of_lt hns1 hTgtLt
  have okA1 : Frame.SlotOk hi1 a1 := by
    rcases matchCommArg?_spec hm1 with ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩ <;> assumption
  have okB1 : Frame.SlotOk hi1 b1 := by
    rcases matchCommArg?_spec hm1 with ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩ <;> assumption
  obtain ⟨st1, hpc2⟩ := sc_step_cmp0 hwf hcode hs1 hpc1 (by omega) hsz hhi1 ok1_1 okA1 okB1
  have hCmpV : (getSlotD hi1 a1 == getSlotD hi1 b1) = (vC == getSlotD hiC sTarget) := by
    rcases matchCommArg?_spec hm1 with ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩
    · rw [getSlotD_set_same ok0 hhiC, getSlotD_set_ne ok0 hhiC ht0Tgt.symm]
    · rw [getSlotD_set_same ok0 hhiC, getSlotD_set_ne ok0 hhiC ht0Tgt.symm, u64_beq_comm]
  let bit : UInt64 := if vC == getSlotD hiC sTarget then 1 else 0
  let hi2 := Frame.set hi1 t1 bit ok1_1 hhi1
  have hsz2 : hi2.size = hiC.size := (Frame.set_size ..).trans hsz1
  obtain ⟨hhi2, hns2⟩ := sc_frame_sz hsz2 hhiC hnsC
  have st1' : LocalSteps P (pcC + 1) hi1 mem (pcC + 1 + 1) hi2 mem := by
    rw [hCmpV] at st1; exact st1
  have okAcc_2 := slotOk_of_lt hns2 hAccLt; have ok1_2 := slotOk_of_lt hns2 ht1Lt
  have okA2 : Frame.SlotOk hi2 a2 := by
    rcases matchCommArg?_spec hm2 with ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩ <;> assumption
  have okB2 : Frame.SlotOk hi2 b2 := by
    rcases matchCommArg?_spec hm2 with ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩ <;> assumption
  obtain ⟨st2, hpc3⟩ := sc_step_or hwf hcode hs2 hpc2 (by omega) hsz hhi2 okAcc_2 okA2 okB2
  have hAcc2 : getSlotD hi2 sAcc = getSlotD hiC sAcc := by
    rw [getSlotD_set_ne ok1_1 hhi1 ht1Acc.symm, getSlotD_set_ne ok0 hhiC ht0Acc.symm]
  have hOrV : getSlotD hi2 a2 ||| getSlotD hi2 b2 =
      if vC == getSlotD hiC sTarget then getSlotD hiC sAcc ||| 1 else getSlotD hiC sAcc := by
    rcases matchCommArg?_spec hm2 with ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩ <;>
      (rw [getSlotD_set_same ok1_1 hhi1, hAcc2]; dsimp only [bit];
       by_cases h : (vC == getSlotD hiC sTarget) = true <;> simp [h, UInt64.or_comm])
  let accN := if vC == getSlotD hiC sTarget then getSlotD hiC sAcc ||| 1 else getSlotD hiC sAcc
  let hi3 := Frame.set hi2 sAcc accN okAcc_2 hhi2
  have hsz3 : hi3.size = hiC.size := (Frame.set_size ..).trans hsz2
  obtain ⟨hhi3, hns3⟩ := sc_frame_sz hsz3 hhiC hnsC
  have st2' : LocalSteps P (pcC + 1 + 1) hi2 mem (pcC + 1 + 1 + 1) hi3 mem := by
    rw [hOrV] at st2; exact st2
  have okIdx_3 := slotOk_of_lt hns3 hIdxLt
  obtain ⟨st3, hpc4⟩ := sc_step_addI1 hwf hcode hs3 hpc3 (by omega) hsz hhi3 okIdx_3 okIdx_3
  have hIdx3 : getSlotD hi3 sIdx = iC := by
    rw [getSlotD_set_ne okAcc_2 hhi2 hIAcc, getSlotD_set_ne ok1_1 hhi1 ht1I.symm,
      getSlotD_set_ne ok0 hhiC ht0I.symm]
  let hi4 := Frame.set hi3 sIdx (iC + 1) okIdx_3 hhi3
  have hsz4 : hi4.size = hiC.size := (Frame.set_size ..).trans hsz3
  obtain ⟨hhi4, hns4⟩ := sc_frame_sz hsz4 hhiC hnsC
  have st3' : LocalSteps P (pcC + 1 + 1 + 1) hi3 mem (pcC + 1 + 1 + 1 + 1) hi4 mem := by
    rw [hIdx3, sc_mask_step hidx32, (stepScanIdx_eq_add1 hnw).1] at st3; exact st3
  obtain ⟨st4, hpc5⟩ := sc_step_jult hwf hcode hs4 hpc4 (by omega) hsz hhi4
    (slotOk_of_lt hns4 hIdxLt) (slotOk_of_lt hns4 hLimLt)
  have hIdx4 : getSlotD hi4 sIdx = iC + 1 := getSlotD_set_same okIdx_3 hhi3
  have hpres4 : ∀ s : Slot, s ≠ sIdx → s ≠ sAcc → s ≠ t0 → s ≠ t1 →
      getSlotD hi4 s = getSlotD hiC s := fun s hI hA h0 h1 => by
    rw [getSlotD_set_ne okIdx_3 hhi3 hI, getSlotD_set_ne okAcc_2 hhi2 hA,
      getSlotD_set_ne ok1_1 hhi1 h1, getSlotD_set_ne ok0 hhiC h0]
  have hLim4 : getSlotD hi4 sLim = getSlotD hiC sLim :=
    hpres4 sLim hILim.symm hLimAcc ht0Lim.symm ht1Lim.symm
  rw [hIdx4, hLim4] at st4
  refine ⟨if iC + 1 < getSlotD hiC sLim then backPc.toUSize else pcC + 1 + 1 + 1 + 1 + 1,
    hi4, by by_cases hlt : iC + 1 < getSlotD hiC sLim <;>
      simp [iC, hlt, UInt32.toNat_toUSize, hBackEq, hpc5],
    (((st0.trans st1').trans st2').trans st3').trans st4, hsz4, hIdx4,
    by rw [getSlotD_set_ne okIdx_3 hhi3 hIAcc.symm, getSlotD_set_same okAcc_2 hhi2],
    hLim4, hpres4 sBase hIBase.symm hBaseAcc ht0Base.symm ht1Base.symm,
    hpres4 sTarget hITgt.symm hTgtAcc ht0Tgt.symm ht1Tgt.symm, hpres4⟩

public theorem sk_isNeSent_false_of_lt64 {d : ScanU32ShlEqDesc} (h : d.sh.toNat < 64) :
    d.isNeSent = false := by
  unfold ScanU32ShlEqDesc.isNeSent; rw [beq_eq_false_iff_ne]; intro heq
  rw [heq] at h; exact absurd h (by decide)

private theorem sc_step_jneI {P : Prog} {fn : FnInfo} {slice : Array Instr}
    {off : Nat} {a : Slot} {imm : UInt64} {tgt : UInt32} {pc : USize} {hi mem : ByteArray}
    (hwf : Prog.wf P = true) (hcode : SkCode P fn slice)
    (hins : slice[off]? = some (.jneI a imm tgt))
    (hpc : pc.toNat = fn.entry.toNat + off) (hnext : off + 1 < slice.size)
    (hsz : mem.size < USize.size) (hhi : hi.size < USize.size) (ha : Frame.SlotOk hi a) :
    LocalSteps P pc hi mem (if getSlotD hi a != imm then tgt.toUSize else pc + 1) hi mem ∧
      (pc + 1).toNat = fn.entry.toNat + (off + 1) := by
  obtain ⟨hlt, hcd⟩ := code_at_pc hcode hpc hins; have h1 := (hcode (off + 1) hnext).1
  refine ⟨.one hlt hsz hhi hcd rfl ha
    (by dsimp only [vmStep0, VM.stepSafeAux]; rw [← getSlotD_eq ha hhi]),
    by rw [pc_add1_toNat hwf (by omega), hpc]; omega⟩

set_option smartUnfolding false in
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
  unfold checkScanU32NeSentAt at hchk; obtain ⟨hst4, hchk0⟩ := sc_prop_ite hchk; revert hchk0
  sc_pg slice[st]?, scIncjlt, scIncjlt_eq => ⟨sIdx, sLim, bodyPc⟩, hs0
  sc_pg slice[st + 1]?, scJmp, scJmp_eq => exitPc, hs1
  sc_pg slice[st + 2]?, scLd4x0, scLd4x0_eq => ⟨sVal, sBase, sIdx0⟩, hs2
  sc_pg slice[st + 3]?, scJneI, scJneI_eq => ⟨sVal1, sent, backPc⟩, hs3
  intro hchk1; obtain ⟨hr1, hchk2⟩ := sc_ite_bind hchk1; clear hchk1 hchk
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hr1
  rcases hr1 with ⟨⟨⟨⟨hExLe, hBodyEq⟩, hBackEq⟩, _⟩, _⟩; subst sIdx0 sVal1
  obtain ⟨hr2, hchkEq⟩ := sc_ite_some hchk2
  exact k sIdx sLim sVal sBase bodyPc exitPc backPc sent hst4 hExLe hBodyEq hBackEq
    hs0 hs1 hs2 hs3 hr2 hchkEq.symm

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
  rw [hchkEq] at hpc hexec; dsimp only at hpc
  simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, decide_eq_true_eq,
    Bool.not_eq_true'] at hr2
  rcases hr2 with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hExLt, hFndSz⟩, hExSz⟩, hIdxLt⟩, hLimLt⟩, hBaseLt⟩, hValLt⟩,
    hILim⟩, hIBase⟩, hIVal⟩, hLimBase⟩, hLimVal⟩, hBaseVal⟩, hValFnd⟩, hValEx⟩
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
    obtain ⟨st0, hpc1⟩ := sc_step_incjlt hwf hcode hs0 hpc (by omega) hsz hhi hOkIdx hOkLim hILim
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
        | zero => intro _ _ _ _ _ _ _ _ hltC hle; have := UInt64.lt_iff_toNat_lt.mp hltC; omega
        | succ m ih =>
          intro pcC hiC i hszC hpcC hiC_eq hLimC hBaseC hltC hle
          obtain ⟨hhiC, hnsC⟩ := sc_frame_sz hszC hhi hns
          have hfitC : (scanU32Addr (getSlotD hiC sBase) (getSlotD hiC sIdx)).toUSize.toNat + 3 <
              mem.size := by rw [hBaseC, hiC_eq]; exact scanRange4_addr_ok hfit hsz hltC
          have okVal := slotOk_of_lt hnsC hValLt
          obtain ⟨stL, hpc3⟩ := sc_step_ld4x hwf hcode hs2 hpcC (by omega) hsz hhiC
            okVal (slotOk_of_lt hnsC hBaseLt) (slotOk_of_lt hnsC hIdxLt) hfitC
          let vC := ld4 mem (scanU32Addr (getSlotD hi sBase) i).toUSize
            (scanRange4_addr_ok hfit hsz hltC) hsz
          rw [show ld4 mem (scanU32Addr (getSlotD hiC sBase) (getSlotD hiC sIdx)).toUSize
            hfitC hsz = vC from ld4_off_congr (by rw [hBaseC, hiC_eq]) hfitC _] at stL
          obtain ⟨hiA, hhiADef⟩ : ∃ x, x = Frame.set hiC sVal vC okVal hhiC := ⟨_, rfl⟩
          rw [← hhiADef] at stL
          have hszA : hiA.size = hi.size := (hhiADef ▸ Frame.set_size ..).trans hszC
          obtain ⟨hhiA, hnsA⟩ := sc_frame_sz hszA hhi hns
          obtain ⟨stJ, hpc4⟩ := sc_step_jneI hwf hcode hs3 hpc3 hst4 hsz hhiA
            (slotOk_of_lt hnsA hValLt)
          have hAV : getSlotD hiA sVal = vC := hhiADef ▸ getSlotD_set_same okVal hhiC
          have hAI := (hhiADef ▸ getSlotD_set_ne okVal hhiC hIVal).trans hiC_eq
          have hAL := (hhiADef ▸ getSlotD_set_ne okVal hhiC hLimVal).trans hLimC
          have hAB := (hhiADef ▸ getSlotD_set_ne okVal hhiC hBaseVal).trans hBaseC
          have hAP : ∀ s : Slot, s ≠ sVal → getSlotD hiA s = getSlotD hiC s :=
            fun s hV => hhiADef ▸ getSlotD_set_ne okVal hhiC hV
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
              (by rw [UInt32.toNat_toUSize]; exact hBackEq) (by omega) hsz hhiA
              okIA (slotOk_of_lt hnsA hLimLt) hILim
            rw [hAI, hAL] at stI
            obtain ⟨hiB, hhiBDef⟩ : ∃ x, x = Frame.set hiA sIdx (i + 1) okIA hhiA := ⟨_, rfl⟩
            rw [← hhiBDef] at stI
            have hszB : hiB.size = hi.size := (hhiBDef ▸ Frame.set_size ..).trans hszA
            have hBI : getSlotD hiB sIdx = i + 1 := hhiBDef ▸ getSlotD_set_same okIA hhiA
            have hBP : ∀ s : Slot, s ≠ sIdx → s ≠ sVal → getSlotD hiB s = getSlotD hiC s :=
              fun s hI hV => (hhiBDef ▸ getSlotD_set_ne okIA hhiA hI).trans (hAP s hV)
            by_cases hNext : i + 1 < getSlotD hi sLim
            · simp only [hNext, ↓reduceIte] at stI
              have hltNat : i.toNat < (getSlotD hi sLim).toNat := hltC
              have hLimLt64 := (getSlotD hi sLim).toNat_lt
              have hinc : (i + 1).toNat = i.toNat + 1 := by
                rw [UInt64.toNat_add, UInt64.toNat_one, Nat.mod_eq_of_lt (by omega)]
              obtain ⟨pcE, hiE, hpcE, stR, hszE, hIE, hPE⟩ := ih bodyPc.toUSize hiB (i + 1) hszB
                (by rw [UInt32.toNat_toUSize]; omega) hBI
                ((hhiBDef ▸ getSlotD_set_ne okIA hhiA hILim.symm).trans hAL)
                ((hhiBDef ▸ getSlotD_set_ne okIA hhiA hIBase.symm).trans hAB)
                hNext (by rw [hinc]; omega)
              exact ⟨pcE, hiE, hpcE, ((stL.trans stJ).trans stI).trans stR, hszE, hIE,
                fun s hI hV => (hPE s hI hV).trans (hBP s hI hV)⟩
            · simp only [hNext, ↓reduceIte] at stI
              have stJmp := sc_step_jmp hcode hs1 hpcB1 hsz (hszB ▸ hhi)
              have hDone : scanU32ShlEqCore (getSlotD hi sBase) sent 0xffffffff
                  (getSlotD hi sLim) 0 mem hsz hfit (i + 1) = (false, i + 1) := by
                rw [scanU32ShlEqCore_eq_unfold]; simp [hNext]
              rw [hDone]; simp only [Bool.false_eq_true, ↓reduceIte]
              exact ⟨exitPc.toUSize, hiB, by rw [UInt32.toNat_toUSize]; omega,
                ((stL.trans stJ).trans stI).trans stJmp, hszB, hBI, hBP⟩
      obtain ⟨pcE, hiE, hpcE, stLoop, hszE, hIE, hPE⟩ :=
        hCore _ bodyPc.toUSize hi0 (getSlotD hi sIdx + 1) hsz0
          (by rw [UInt32.toNat_toUSize]; omega) (hhi0Def ▸ getSlotD_set_same hOkIdx hhi)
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
          = fn.numSlots.toNat := by cases found <;> assumption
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
      simp only [hlt0', ↓reduceIte] at st0
      have st1 := sc_step_jmp hcode hs1 hpc1 hsz (hsz0 ▸ hhi)
      have hszF : (Frame.set hi sIdx (Frame.get hi sIdx hOkIdx hhi + 1) hOkIdx hhi).size =
          hi.size := Frame.set_size ..
      refine ⟨exitPc.toUSize, hi0, by simp [UInt32.toNat_toUSize]; omega,
        (st0.trans st1).toPackedStepRel hbank,
        hhi'Eq ▸ sc_frameLiveAgree_of_getSlotD hExSz (hsz0 ▸ hns) (hsz0 ▸ hhi)
          (hszF ▸ hns) (hszF ▸ hhi) fun s _ _ => ?_⟩
      rw [hhi0Def, hi1Eq]

end LeanQbe.T.FastInterp
