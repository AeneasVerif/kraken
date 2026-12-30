/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.XyzzEcdsa1Bio.PointDbl
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.XyzzEcdsa1Bio.PointGetCol
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.XyzzEcdsa1Bio.FieldCneg
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.XyzzEcdsa1Bio.FieldSub2u

/-!
# Verified Constant-Time XYZZ Mixed Addition `xyzz_madd` (`P256.XyzzEcdsa1Bio.PointMadd`)

Exact `XyzzRun` specification for `xyzz_madd` (`0x00d2..0x0154`, `9,289` steps when
`skipYz = false` and `6,505` steps on the final column `isHi = false, j = 0`):
- Fetches column `(isHi, j)` from `B[0..7]` via `get_col`, reading `(x2, y2)` from `.rodata`
  `tbl_2x4_{lo,hi}` (every table load classifies to `.privCombTblRead` so `xyzzMaddObs` is
  syntactically independent of secret `B`!).
- Computes exact Montgomery XYZZ mixed addition `xyzzMaddMont P x2 y2_eff`, preserving `sp`,
  `ra`, `F123Eq`, `f0.entries = []`, and `XyzzPtFrame`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.XyzzEcdsa1Bio

open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Verify1Bio

@[expose] public section

/-! ## 1. Constant-Time Table-Read Erasure & Additional `jal` Combinators -/

/-- `.rodata` words `667..950` (`0x0a6c..0x0edc`) are loaded in `m : BitVec 10 → BitVec 32`. -/
def FsRodataLoaded (m : BitVec 10 → BitVec 32) : Prop :=
  ∀ i : Nat, (hi : i < xyzzRodataWords.length) →
    m (BitVec.ofNat 10 (667 + i)) = xyzzRodataWords[i]'hi

theorem fsRodataLoaded_of_imem {c : BioCoreState} {sh : BioSharedState} {fs : XyzzFastState}
    (hrel : XyzzFastRel c sh fs) (him : XyzzImemLoaded (sh.imems.get 0)) :
    FsRodataLoaded fs.mem := by
  intro i hi
  have hlen : xyzzRodataWords.length = 284 := by decide +kernel
  rw [← hrel.memEq]
  have h1 := xyzzReadWords_rodata him i 1 (by omega)
  have h0 := congrArg (fun l => l[0]?) h1
  simp only [xyzzReadWords, List.getElem?_cons_zero, List.getElem?_take, List.getElem?_drop,
    Nat.add_zero, show 0 < 1 by decide, ↓reduceIte, List.getElem?_eq_getElem hi,
      Option.some.injEq] at h0
  exact h0

theorem fsRodataLoaded_of_frame {m₁ m₀ : BitVec 10 → BitVec 32}
    (hfr : XyzzPtFrame m₁ m₀) (hro : FsRodataLoaded m₀) : FsRodataLoaded m₁ := by
  intro i hi
  have hlen : xyzzRodataWords.length = 284 := by decide +kernel
  rw [hfr _ (Or.inl (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega))]
  exact hro i hi

theorem fsReadWords_rodata_slice {fs : XyzzFastState} (hro : FsRodataLoaded fs.mem)
    (off len : Nat) (hfit : off + len ≤ xyzzRodataWords.length) :
    fsReadWords fs (667 + off) len = (xyzzRodataWords.drop off).take len := by
  apply List.ext_getElem
  · rw [fsReadWords_length, List.length_take, List.length_drop]; omega
  · intro k hk1 hk2
    rw [fsReadWords_length] at hk1
    rw [fsReadWords_getElem fs (667 + off) len k hk1, List.getElem_take, List.getElem_drop,
      show 667 + off + k = 667 + (off + k) by omega]
    exact hro (off + k) (by omega)

theorem fsReadWords_constP_of_ro {fs : XyzzFastState} (hro : FsRodataLoaded fs.mem) :
    fsReadWords fs 667 8 = roConstPWords :=
  fsReadWords_rodata_slice hro 0 8 (by decide +kernel)

theorem fsReadWords_tbl2x4Y_of_ro {fs : XyzzFastState} (hro : FsRodataLoaded fs.mem)
    (isHi : Bool) (idx : Nat) (hidx : idx < 8) :
    fsReadWords fs (695 + (if isHi then 128 else 0) + 16 * idx + 8) 8 =
      roTbl2x4YWords isHi idx := by
  have hlen : xyzzRodataWords.length = 284 := by decide +kernel
  have h := fsReadWords_rodata_slice hro (28 + (if isHi then 128 else 0) + 16 * idx + 8) 8
    (by cases isHi <;> simp <;> omega)
  rwa [show 667 + (28 + (if isHi then 128 else 0) + 16 * idx + 8) =
    695 + (if isHi then 128 else 0) + 16 * idx + 8 by cases isHi <;> simp <;> omega] at h

private theorem list_flatMap_congr {α β : Type} {l : List α} {f g : α → List β}
    (h : ∀ x ∈ l, f x = g x) : l.flatMap f = l.flatMap g := by
  induction l with
  | nil => rfl
  | cons a rest ih =>
    simp only [List.flatMap_cons]
    rw [h a (List.mem_cons_self ..), ih fun x hx => h x (List.mem_cons_of_mem _ hx)]

private theorem p256_pos' : 0 < p256 := by decide

private theorem maddRegSetup_pres {steps : List (Nat × XyzzFastOp)} {fs : XyzzFastState}
    (hnone : steps.all (fun p => match p.2 with
      | .add .. | .addi .. | .sub .. | .and_ .. | .andi .. | .or_ .. | .xor_ .. | .xori ..
      | .slli .. | .srli .. | .srai .. | .lui .. => true | _ => false) = true) :
    let fs' := execXyzzBlock0 steps fs
    FifosEq fs' fs ∧ fs'.mem = fs.mem := by
  induction steps generalizing fs with
  | nil => exact ⟨⟨rfl, rfl, rfl, rfl⟩, rfl⟩
  | cons p rest ih =>
    simp only [List.all_cons, Bool.and_eq_true] at hnone
    rcases p with ⟨sz, op⟩
    have h1 : FifosEq (execXyzzOp 0#30 op sz fs) fs ∧ (execXyzzOp 0#30 op sz fs).mem = fs.mem := by
      cases op <;> first
        | (simp only [execXyzzOp, XyzzFastState.setR, FifosEq]; split <;>
            exact ⟨⟨rfl, rfl, rfl, rfl⟩, rfl⟩)
        | cases hnone.1
    have h2 := ih (fs := execXyzzOp 0#30 op sz fs) hnone.2
    exact ⟨⟨h2.1.1.trans h1.1.1, h2.1.2.1.trans h1.1.2.1, h2.1.2.2.1.trans h1.1.2.2.1,
      h2.1.2.2.2.trans h1.1.2.2.2⟩, h2.2.trans h1.2⟩

private theorem classify_tbl_read_eq {addr : BitVec 32}
    (hlo : 0x0adc ≤ addr.toNat) (hhi : addr.toNat < 0x0edc) :
    classifyXyzzMemAccess (some (false, addr, 4)) = .privCombTblRead := by
  unfold classifyXyzzMemAccess
  have h1 : !(addr.toNat < 0x0edc) = false := by
    simp [hhi]
  simp [hlo, hhi]

private theorem tbl_off_in_range {p : BitVec 32} {off : Nat}
    (hlo : 0x0adc ≤ p.toNat) (hhi : p.toNat + 32 ≤ 0x0edc) (hoff : off < 32) :
    0x0adc ≤ (p + BitVec.ofNat 32 off).toNat ∧
    (p + BitVec.ofNat 32 off).toNat < 0x0edc := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
    Nat.mod_eq_of_lt (by omega)]
  omega

theorem feMulObs_tbl_eq {sp dst aPtr bPtr : BitVec 32}
    (hlo : 0x0adc ≤ bPtr.toNat) (hhi : bPtr.toNat + 32 ≤ 0x0edc) :
    feMulObs sp dst aPtr bPtr = feMulObs sp dst aPtr 0x0adc#32 := by
  have hbase : 0x0adc ≤ (0x0adc#32 : BitVec 32).toNat ∧
      (0x0adc#32 : BitVec 32).toNat + 32 ≤ 0x0edc := by decide
  have hcl : ∀ (p : BitVec 32) (off : Nat), 0x0adc ≤ p.toNat → p.toNat + 32 ≤ 0x0edc →
      off < 32 →
      classifyXyzzMemAccess (some (false, p + BitVec.ofNat 32 off, 4)) = .privCombTblRead := by
    intro p off hp1 hp2 hoff
    have hr := tbl_off_in_range hp1 hp2 hoff
    exact classify_tbl_read_eq hr.1 hr.2
  have hpass : ∀ a : BitVec 32, feMulPassObs a bPtr = feMulPassObs a 0x0adc#32 := by
    intro a
    unfold feMulPassObs feMulPassLoadObs feMulLoadAObs feMulLoadCObs
    have h0 : classifyXyzzMemAccess (some (false, bPtr, 4)) =
        classifyXyzzMemAccess (some (false, 0x0adc#32, 4)) := by
      rw [classify_tbl_read_eq hlo (by omega), classify_tbl_read_eq hbase.1 (by omega)]
    have h4 : classifyXyzzMemAccess (some (false, bPtr + 4#32, 4)) =
        classifyXyzzMemAccess (some (false, 0x0adc#32 + 4#32, 4)) := by
      rw [hcl bPtr 4 hlo hhi (by decide), hcl 0x0adc#32 4 hbase.1 hbase.2 (by decide)]
    have hlp : (List.range 7).flatMap (feMulPassIterObs bPtr) =
        (List.range 7).flatMap (feMulPassIterObs 0x0adc#32) := by
      apply list_flatMap_congr
      intro j hj
      rw [List.mem_range] at hj
      unfold feMulPassIterObs
      split
      · rename_i hlt
        have heq : classifyXyzzMemAccess (some (false, bPtr + BitVec.ofNat 32 (4 * (j + 2)), 4)) =
            classifyXyzzMemAccess (some (false, 0x0adc#32 + BitVec.ofNat 32 (4 * (j + 2)), 4)) := by
          rw [hcl bPtr (4 * (j + 2)) hlo hhi (by omega),
            hcl 0x0adc#32 (4 * (j + 2)) hbase.1 hbase.2 (by omega)]
        rw [heq]
      · rfl
    dsimp only
    rw [h0, h4, hlp]
  unfold feMulObs
  rw [hpass aPtr, hpass (aPtr + 16#32)]

theorem feCnegPObs_tbl_eq {dst src : BitVec 32}
    (hlo : 0x0adc ≤ src.toNat) (hhi : src.toNat + 32 ≤ 0x0edc) :
    feCnegPObs dst src = feCnegPObs dst 0x0adc#32 := by
  have hbase : 0x0adc ≤ (0x0adc#32 : BitVec 32).toNat ∧
      (0x0adc#32 : BitVec 32).toNat + 32 ≤ 0x0edc := by decide
  unfold feCnegPObs cnegCoreObs
  have hlp : (List.range 8).flatMap (cnegIterObs dst src 0x0a6c#32) =
      (List.range 8).flatMap (cnegIterObs dst 0x0adc#32 0x0a6c#32) := by
    apply list_flatMap_congr
    intro i hi
    rw [List.mem_range] at hi
    unfold cnegIterObs
    have h1 := tbl_off_in_range hlo hhi (off := 4 * i) (by omega)
    have h2 := tbl_off_in_range hbase.1 hbase.2 (off := 4 * i) (by omega)
    dsimp only
    rw [classify_tbl_read_eq h1.1 h1.2, classify_tbl_read_eq h2.1 h2.2]
  dsimp only
  rw [hlp]

private theorem madd_getR_set_x1 {fs : XyzzFastState} {pc' v : BitVec 32} :
    let fs1 : XyzzFastState := { fs with pc := pc', regs := fs.regs.set .x1 v }
    fs1.getR .x1 = v ∧ fs1.getR .x2 = fs.getR .x2 ∧ fs1.getR .x10 = fs.getR .x10 ∧
    fs1.getR .x11 = fs.getR .x11 ∧ fs1.getR .x12 = fs.getR .x12 ∧ fs1.getR .x13 = fs.getR .x13 := by
  rcases fs with ⟨_, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩, _, _, _, _, _, _, _⟩
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem ptJal_get_col {pc j : Nat} {off : BitVec 32} {isHi : Bool} {clks : List (BitVec 30)}
    {fs : XyzzFastState}
    (hpc : fs.pc = BitVec.ofNat 32 pc) (hsp : fs.getR .x2 = 0x0eec#32)
    (ha0 : fs.getR .x10 = if isHi then 1#32 else 0#32)
    (hjMem : fs.mem 1011#10 = BitVec.ofNat 32 j) (hj : j < 32)
    (hchk : checkXyzzStep pc 2 (.jal .x1 off) = true)
    (htgt : (BitVec.ofNat 32 pc + off) &&& ~~~1#32 = 0x0008#32)
    (hret : ValidRetPc (BitVec.ofNat 32 (pc + 2)))
    (hclks : clks.length = 53) :
    let bVal := xyzzWordsVal (fsReadWords fs 1016 8)
    let neg := getColNeg bVal isHi j
    let idx := getColIdx bVal isHi j
    ∃ fs' : XyzzFastState,
      XyzzRun (BitVec.ofNat 32 pc :: getColPcs)
        ({ pc := BitVec.ofNat 32 pc, memClass := .none, status := some .stepped } ::
          getColObs isHi) fs clks fs' ∧
      fs'.pc = BitVec.ofNat 32 (pc + 2) ∧ fs'.getR .x2 = 0x0eec#32 ∧
      fs'.getR .x14 = BitVec.ofNat 32 (0x0adc + (if isHi then 512 else 0) + 64 * idx) ∧
      fs'.getR .x15 = (if neg then 1#32 else 0#32) ∧
      fs'.getR .x13 = (if !isHi && j == 0 then 1#32 else 0#32) ∧
      FifosEq fs' fs ∧ fs'.mem = fs.mem := by
  cases clks with
  | nil => simp at hclks
  | cons c0 cs =>
    have hJ := ptJal_step (clk := c0) hpc hchk htgt hret
    let fs1 := { fs with pc := 0x0008#32, regs := fs.regs.set .x1 (BitVec.ofNat 32 (pc + 2)) }
    have hR := madd_getR_set_x1 (fs := fs) (pc' := 0x0008#32) (v := BitVec.ofNat 32 (pc + 2))
    obtain ⟨fs', hC, hpc', _, hsp', hr14', hr15', hr13', hff', hm'⟩ :=
      xyzz_get_col_spec (fs := fs1) (isHi := isHi) (j := j) (ra := BitVec.ofNat 32 (pc + 2))
        (clks := cs) rfl (hR.2.1.trans hsp) (hR.2.2.1.trans ha0) hR.1
        hjMem hj hret (Nat.succ.inj hclks)
    exact ⟨fs', hJ.trans hC, hpc', hsp', hr14', hr15', hr13', hff', hm'⟩

theorem ptJal_fe_mul_tbl {pc : Nat} {off dst a b : BitVec 32} {clks : List (BitVec 30)}
    {fs : XyzzFastState}
    (hpc : fs.pc = BitVec.ofNat 32 pc) (hsp : fs.getR .x2 = 0x0eec#32)
    (hdst : fs.getR .x10 = dst) (ha : fs.getR .x11 = a) (hb : fs.getR .x12 = b)
    (hf0 : fs.f0.entries = [])
    (hdAl : dst.toNat % 4 = 0) (hdLo : 0x0eec ≤ dst.toNat) (hdHi : dst.toNat + 32 ≤ 0x0fcc)
    (haAl : a.toNat % 4 = 0) (haLo : 0x0eec ≤ a.toNat) (haHi : a.toNat + 32 ≤ 0x0fcc)
    (hbAl : b.toNat % 4 = 0) (hbLo : 0x0adc ≤ b.toNat) (hbHi : b.toNat + 32 ≤ 0x0edc)
    (hchk : checkXyzzStep pc 2 (.jal .x1 off) = true)
    (htgt : (BitVec.ofNat 32 pc + off) &&& ~~~1#32 = 0x01d8#32)
    (hret : ValidRetPc (BitVec.ofNat 32 (pc + 2)))
    (hclks : clks.length = 816) :
    ∃ (fs' : XyzzFastState) (outWs : List (BitVec 32)),
      XyzzRun (BitVec.ofNat 32 pc :: feMulPcs)
        ({ pc := BitVec.ofNat 32 pc, memClass := .none, status := some .stepped } ::
          feMulObs 0x0eec#32 dst a 0x0adc#32) fs clks fs' ∧
      outWs.length = 8 ∧
      slotVal fs' (dst.toNat / 4) % p256 =
        montMul (slotVal fs (a.toNat / 4)) (slotVal fs (b.toNat / 4)) ∧
      fs'.pc = BitVec.ofNat 32 (pc + 2) ∧ fs'.getR .x2 = 0x0eec#32 ∧ fs'.getR .x10 = dst ∧
      fs'.f0.entries = [] ∧ F123Eq fs' fs ∧
      fs'.mem = memWriteWords (memWriteWords fs.mem 952 [BitVec.ofNat 32 (pc + 2), dst, 0#32])
        (dst.toNat / 4) outWs ∧
      XyzzPtFrame fs'.mem fs.mem := by
  cases clks with
  | nil => simp at hclks
  | cons c0 cs =>
    have hJ := ptJal_step (clk := c0) hpc hchk htgt hret
    let fs1 := { fs with pc := 0x01d8#32, regs := fs.regs.set .x1 (BitVec.ofNat 32 (pc + 2)) }
    have hR := madd_getR_set_x1 (fs := fs) (pc' := 0x01d8#32) (v := BitVec.ofNat 32 (pc + 2))
    have haNe : a ≠ 0#32 := fun h => by
      subst h
      simp at haLo
    have hspN : (0x0eec#32 : BitVec 32).toNat = 3820 := rfl
    obtain ⟨fs', outWs, hC, hLen, _, hMod, hpc', _, hr2', hr10', hf0', hf123', hm'⟩ :=
      xyzz_fe_mul_spec (fs := fs1) (sp := 0x0eec#32) (dst := dst) (aPtr := a) (bPtr := b)
        (ra := BitVec.ofNat 32 (pc + 2)) (clks := cs) rfl
        (hR.2.1.trans hsp) (hR.2.2.1.trans hdst) (hR.2.2.2.1.trans ha) (hR.2.2.2.2.1.trans hb) hR.1
        hf0 (by decide) (by decide) (by decide) hdAl (by omega) (by omega) haAl haNe (by omega)
        hbAl (by omega) (Or.inr (by omega)) (Or.inl (by omega)) hret (Nat.succ.inj hclks)
    rw [feMulObs_tbl_eq hbLo hbHi] at hC
    have hspSub : (0x0eec#32 + 0xfffffff4#32 : BitVec 32).toNat / 4 = 952 := by decide +kernel
    have hm952 : fs'.mem = memWriteWords (memWriteWords fs.mem 952
        [BitVec.ofNat 32 (pc + 2), dst, 0#32]) (dst.toNat / 4) outWs := by
      rw [hspSub] at hm'
      exact hm'
    have hSlot : slotVal fs' (dst.toNat / 4) = xyzzWordsVal outWs := by
      let fs0 : XyzzFastState :=
        { fs with mem := memWriteWords fs.mem 952 [BitVec.ofNat 32 (pc + 2), dst, 0#32] }
      have h1 : fs'.mem = ({ fs0 with mem := memWriteWords fs0.mem (dst.toNat / 4) outWs }).mem :=
        hm952
      rw [slotVal_eq_of_mem_eq h1]
      exact slotVal_memWriteWords_same (fs := fs0) hLen (by omega)
    have hMod' : slotVal fs' (dst.toNat / 4) % p256 =
        montMul (slotVal fs (a.toNat / 4)) (slotVal fs (b.toNat / 4)) := by
      rw [hSlot]
      exact hMod
    have hFr : XyzzPtFrame fs'.mem fs.mem := by
      rw [hm952]
      exact (xyzzPtFrame_writeWords (by omega) (by rw [hLen]; omega)).trans
        (xyzzPtFrame_writeWords (by decide) (by simp))
    exact ⟨fs', outWs, hJ.trans hC, hLen, hMod', hpc', hr2', hr10', hf0', hf123', hm952, hFr⟩

theorem ptJal_fe_cneg_p_tbl {pc : Nat} {off dst src neg : BitVec 32} {clks : List (BitVec 30)}
    {fs : XyzzFastState}
    (hpc : fs.pc = BitVec.ofNat 32 pc) (hsp : fs.getR .x2 = 0x0eec#32)
    (hdst : fs.getR .x10 = dst) (hsrc : fs.getR .x11 = src) (hneg : fs.getR .x12 = neg)
    (hneg01 : neg = 0#32 ∨ neg = 1#32)
    (hconstP : fsReadWords fs 667 8 = roConstPWords)
    (hdAl : dst.toNat % 4 = 0) (hdLo : 0x0ee0 ≤ dst.toNat) (hdHi : dst.toNat + 32 ≤ 0x0fcc)
    (hsAl : src.toNat % 4 = 0) (hsLo : 0x0adc ≤ src.toNat) (hsHi : src.toNat + 32 ≤ 0x0edc)
    (hle : slotVal fs (src.toNat / 4) ≤ p256)
    (hchk : checkXyzzStep pc 2 (.jal .x1 off) = true)
    (htgt : (BitVec.ofNat 32 pc + off) &&& ~~~1#32 = 0x04f4#32)
    (hret : ValidRetPc (BitVec.ofNat 32 (pc + 2)))
    (hclks : clks.length = 137) :
    ∃ (fs' : XyzzFastState) (outWs : List (BitVec 32)),
      XyzzRun (BitVec.ofNat 32 pc :: feCnegPPcs)
        ({ pc := BitVec.ofNat 32 pc, memClass := .none, status := some .stepped } ::
          feCnegPObs dst 0x0adc#32) fs clks fs' ∧
      outWs.length = 8 ∧
      slotVal fs' (dst.toNat / 4) =
        (if neg = 0#32 then slotVal fs (src.toNat / 4) else p256 - slotVal fs (src.toNat / 4)) ∧
      fs'.pc = BitVec.ofNat 32 (pc + 2) ∧ fs'.getR .x2 = 0x0eec#32 ∧ fs'.getR .x10 = dst ∧
      FifosEq fs' fs ∧ fs'.mem = memWriteWords fs.mem (dst.toNat / 4) outWs ∧
      XyzzPtFrame fs'.mem fs.mem := by
  cases clks with
  | nil => simp at hclks
  | cons c0 cs =>
    have hJ := ptJal_step (clk := c0) hpc hchk htgt hret
    let fs1 := { fs with pc := 0x04f4#32, regs := fs.regs.set .x1 (BitVec.ofNat 32 (pc + 2)) }
    have hR := madd_getR_set_x1 (fs := fs) (pc' := 0x04f4#32) (v := BitVec.ofNat 32 (pc + 2))
    obtain ⟨fs', outWs, hC, hLen, hVal, hpc', _, hr2', hr10', _, _, hff', hm'⟩ :=
      xyzz_fe_cneg_p_spec (fs := fs1) (dst := dst) (src := src) (neg := neg)
        (ra := BitVec.ofNat 32 (pc + 2)) (clks := cs) rfl
        (hR.2.2.1.trans hdst) (hR.2.2.2.1.trans hsrc) (hR.2.2.2.2.1.trans hneg) hR.1
        hneg01 hconstP hdAl (by omega) (by omega) hsAl (by omega)
        (Or.inr (Or.inr (by omega))) hle hret (Nat.succ.inj hclks)
    rw [feCnegPObs_tbl_eq hsLo hsHi] at hC
    have hSlot : slotVal fs' (dst.toNat / 4) = xyzzWordsVal outWs := by
      have h1 : fs'.mem = ({ fs with mem := memWriteWords fs.mem (dst.toNat / 4) outWs }).mem := hm'
      rw [slotVal_eq_of_mem_eq h1]
      exact slotVal_memWriteWords_same hLen (by omega)
    have hFr : XyzzPtFrame fs'.mem fs.mem := by
      rw [hm']
      exact xyzzPtFrame_writeWords (by omega) (by rw [hLen]; omega)
    exact ⟨fs', outWs, hJ.trans hC, hLen, hSlot.trans hVal, hpc', hr2'.trans (hR.2.1.trans hsp),
      hr10', hff', hm', hFr⟩

theorem ptJal_fe_sub_2u {pc : Nat} {off dst a b c : BitVec 32} {clks : List (BitVec 30)}
    {fs : XyzzFastState}
    (hpc : fs.pc = BitVec.ofNat 32 pc) (hsp : fs.getR .x2 = 0x0eec#32)
    (hdst : fs.getR .x10 = dst) (ha : fs.getR .x11 = a) (hb : fs.getR .x12 = b)
    (hc : fs.getR .x13 = c) (hf0 : fs.f0.entries = [])
    (hdAl : dst.toNat % 4 = 0) (hdLo : 0x0ee0 ≤ dst.toNat) (hdHi : dst.toNat + 32 ≤ 0x0fcc)
    (haAl : a.toNat % 4 = 0) (haHi : a.toNat + 32 ≤ 0x1000)
    (hbAl : b.toNat % 4 = 0) (hbHi : b.toNat + 32 ≤ 0x1000)
    (hcAl : c.toNat % 4 = 0) (hcHi : c.toNat + 32 ≤ 0x1000)
    (hchk : checkXyzzStep pc 2 (.jal .x1 off) = true)
    (htgt : (BitVec.ofNat 32 pc + off) &&& ~~~1#32 = 0x04a4#32)
    (hret : ValidRetPc (BitVec.ofNat 32 (pc + 2)))
    (hclks : clks.length = 236) :
    ∃ (fs' : XyzzFastState) (outWs : List (BitVec 32)),
      XyzzRun (BitVec.ofNat 32 pc :: feSub2uPcs)
        ({ pc := BitVec.ofNat 32 pc, memClass := .none, status := some .stepped } ::
          feSub2uObs dst a b c) fs clks fs' ∧
      outWs.length = 8 ∧
      slotVal fs' (dst.toNat / 4) % p256 =
        fpSub (fpSub (slotVal fs (a.toNat / 4)) (slotVal fs (b.toNat / 4)))
          (fpAdd (slotVal fs (c.toNat / 4)) (slotVal fs (c.toNat / 4))) ∧
      fs'.pc = BitVec.ofNat 32 (pc + 2) ∧ fs'.getR .x2 = 0x0eec#32 ∧ fs'.getR .x10 = dst ∧
      fs'.f0.entries = [] ∧ F123Eq fs' fs ∧
      fs'.mem = memWriteWords fs.mem (dst.toNat / 4) outWs ∧
      XyzzPtFrame fs'.mem fs.mem := by
  cases clks with
  | nil => simp at hclks
  | cons c0 cs =>
    have hJ := ptJal_step (clk := c0) hpc hchk htgt hret
    let fs1 := { fs with pc := 0x04a4#32, regs := fs.regs.set .x1 (BitVec.ofNat 32 (pc + 2)) }
    have hR := madd_getR_set_x1 (fs := fs) (pc' := 0x04a4#32) (v := BitVec.ofNat 32 (pc + 2))
    obtain ⟨fs', outWs, hC, hLen, hMod, hpc', _, hr2', hr10', hf0', hf123', hm'⟩ :=
      xyzz_fe_sub_2u_spec (fs := fs1) (dst := dst) (a := a) (b := b) (c := c)
        (ra := BitVec.ofNat 32 (pc + 2)) (clks := cs) rfl
        (hR.2.2.1.trans hdst) (hR.2.2.2.1.trans ha) (hR.2.2.2.2.1.trans hb)
        (hR.2.2.2.2.2.trans hc) hR.1
        hf0 hdAl (by omega) (by omega) haAl haHi hbAl hbHi hcAl hcHi hret (Nat.succ.inj hclks)
    have hSlot : slotVal fs' (dst.toNat / 4) = xyzzWordsVal outWs := by
      have h1 : fs'.mem = ({ fs with mem := memWriteWords fs.mem (dst.toNat / 4) outWs }).mem := hm'
      rw [slotVal_eq_of_mem_eq h1]
      exact slotVal_memWriteWords_same hLen (by omega)
    have hFr : XyzzPtFrame fs'.mem fs.mem := by
      rw [hm']
      exact xyzzPtFrame_writeWords (by omega) (by rw [hLen]; omega)
    exact ⟨fs', outWs, hJ.trans hC, hLen, by rw [hSlot]; exact fpSub2u_of_add_mod hMod, hpc',
      hr2'.trans (hR.2.1.trans hsp), hr10', hf0', hf123', hm', hFr⟩

/-! ## 2. `xyzz_madd` Instruction Sequence (`0x00d2..0x0154`), Traces & Algebraic Bridge -/

noncomputable def xyzzMaddSeq : List (Nat × XyzzFastOp) :=
  [ (2, .sw .x1 .x2 0xec#32), (2, .jal .x1 0xffffff34#32)
  , (4, .addi .x12 .x14 0x20#32), (2, .sw .x12 .x2 0xe8#32)
  , (2, .slli .x13 .x13 1), (2, .or_ .x13 .x13 .x15), (2, .sw .x13 .x2 0xe4#32)
  , (2, .addi .x10 .x2 0x80#32), (2, .addi .x11 .x2 0x40#32), (2, .add .x12 .x0 .x14)
  , (2, .jal .x1 0x00f0#32)
  , (2, .add .x11 .x0 .x10), (2, .add .x12 .x0 .x2), (2, .jal .x1 0x034a#32)
  , (2, .addi .x10 .x2 0xa0#32), (2, .lw .x11 .x2 0xe8#32), (2, .lw .x12 .x2 0xe4#32)
  , (2, .andi .x12 .x12 1#32), (2, .jal .x1 0x03fc#32)
  , (2, .addi .x10 .x2 0xa0#32), (2, .addi .x12 .x2 0x60#32), (2, .jal .x1 0x00d8#32)
  , (2, .add .x11 .x0 .x10), (2, .addi .x12 .x2 0x20#32), (2, .jal .x1 0x0334#32)
  , (2, .addi .x10 .x2 0xc0#32), (2, .addi .x11 .x2 0x80#32), (2, .jal .x1 0x00c6#32)
  , (2, .addi .x10 .x2 0x80#32), (2, .addi .x12 .x2 0xc0#32), (2, .jal .x1 0x00c6#32)
  , (2, .addi .x10 .x2 0x40#32), (2, .addi .x12 .x2 0xc0#32), (2, .jal .x1 0x00c0#32)
  , (2, .addi .x10 .x2 0xc0#32), (2, .add .x12 .x0 .x2), (2, .jal .x1 0x00ba#32)
  , (2, .add .x10 .x0 .x2), (2, .addi .x11 .x2 0xa0#32), (2, .jal .x1 0x00ae#32)
  , (2, .add .x11 .x0 .x10), (2, .addi .x12 .x2 0x80#32), (2, .addi .x13 .x2 0xc0#32)
  , (2, .jal .x1 0x037a#32)
  , (2, .lw .x13 .x2 0xe4#32), (2, .srli .x13 .x13 1), (2, .bne .x13 .x0 0x22#32)
  , (2, .addi .x10 .x2 0x60#32), (2, .addi .x12 .x2 0x80#32), (2, .jal .x1 0x00a0#32)
  , (2, .addi .x10 .x2 0xc0#32), (2, .add .x11 .x0 .x10), (2, .add .x12 .x0 .x2)
  , (2, .jal .x1 0x02fa#32)
  , (2, .addi .x10 .x2 0xa0#32), (2, .addi .x12 .x2 0xc0#32), (2, .jal .x1 0x0092#32)
  , (2, .addi .x10 .x2 0x20#32), (2, .addi .x12 .x2 0x80#32), (2, .jal .x1 0x008c#32)
  , (2, .addi .x11 .x2 0xa0#32), (2, .add .x12 .x0 .x10), (2, .jal .x1 0x02e8#32)
  , (2, .lw .x1 .x2 0xec#32), (2, .jalr .x0 .x1 0#32) ]

private theorem xyzzMaddSeq_chk : checkXyzzSeq 0x00d2 xyzzMaddSeq = true := by decide +kernel

private theorem xyzzMaddRetPcs_ok :
    checkValidRetPcs [0x00d6, 0x00ea, 0x00f0, 0x00fa, 0x0100, 0x0106, 0x010c, 0x0112, 0x0118,
      0x011e, 0x0124, 0x012c, 0x0138, 0x0140, 0x0146, 0x014c, 0x0152] = true := by
  decide +kernel

private theorem xyzz_madd_ret {pc : Nat}
    (hmem : pc ∈ [0x00d6, 0x00ea, 0x00f0, 0x00fa, 0x0100, 0x0106, 0x010c, 0x0112, 0x0118,
      0x011e, 0x0124, 0x012c, 0x0138, 0x0140, 0x0146, 0x014c, 0x0152]) :
    ValidRetPc (BitVec.ofNat 32 pc) :=
  validRetPc_of_check xyzzMaddRetPcs_ok hmem

/-- PC trace of `xyzz_madd` Part 1A (`0x00d2..0x0104`, `2,164` steps). -/
noncomputable def xyzzMaddPcs1a : List (BitVec 32) :=
  [0x00d2#32, 0x00d4#32] ++ getColPcs ++
  [0x00d6#32, 0x00da#32, 0x00dc#32, 0x00de#32, 0x00e0#32, 0x00e2#32, 0x00e4#32, 0x00e6#32,
   0x00e8#32] ++ feMulPcs ++
  [0x00ea#32, 0x00ec#32, 0x00ee#32] ++ feSubPcs ++
  [0x00f0#32, 0x00f2#32, 0x00f4#32, 0x00f6#32, 0x00f8#32] ++ feCnegPPcs ++
  [0x00fa#32, 0x00fc#32, 0x00fe#32] ++ feMulIpPcs ++
  [0x0100#32, 0x0102#32, 0x0104#32] ++ feSubPcs

/-- PC trace of `xyzz_madd` Part 1B (`0x0106..0x0130`, `4,339` steps). -/
noncomputable def xyzzMaddPcs1b : List (BitVec 32) :=
  [0x0106#32, 0x0108#32, 0x010a#32] ++ feSqrPcs ++
  [0x010c#32, 0x010e#32, 0x0110#32] ++ feMulIpPcs ++
  [0x0112#32, 0x0114#32, 0x0116#32] ++ feMulIpPcs ++
  [0x0118#32, 0x011a#32, 0x011c#32] ++ feMulIpPcs ++
  [0x011e#32, 0x0120#32, 0x0122#32] ++ feSqrPcs ++
  [0x0124#32, 0x0126#32, 0x0128#32, 0x012a#32] ++ feSub2uPcs ++
  [0x012c#32, 0x012e#32, 0x0130#32]

/-- PC trace of `xyzz_madd` Part 2 (`0x0132..0x0150`, `2,784` steps). -/
noncomputable def xyzzMaddPcs2 : List (BitVec 32) :=
  [0x0132#32, 0x0134#32, 0x0136#32] ++ feMulIpPcs ++
  [0x0138#32, 0x013a#32, 0x013c#32, 0x013e#32] ++ feSubPcs ++
  [0x0140#32, 0x0142#32, 0x0144#32] ++ feMulIpPcs ++
  [0x0146#32, 0x0148#32, 0x014a#32] ++ feMulIpPcs ++
  [0x014c#32, 0x014e#32, 0x0150#32] ++ feSubPcs

/-- PC trace of `xyzz_madd` epilogue (`0x0152..0x0154`, `2` steps). -/
noncomputable def xyzzMaddPcsEpil : List (BitVec 32) := [0x0152#32, 0x0154#32]

/-- Exact constant-time PC trace of `xyzz_madd` (`9,289` or `6,505` steps). -/
noncomputable abbrev xyzzMaddPcs (skipYz : Bool) : List (BitVec 32) :=
  xyzzMaddPcs1a ++ xyzzMaddPcs1b ++ (if skipYz then [] else xyzzMaddPcs2) ++ xyzzMaddPcsEpil

/-- Observation trace of `xyzz_madd` Part 1A (`2,164` steps, secret-independent!). -/
noncomputable def xyzzMaddObs1a (isHi : Bool) : List XyzzObsStepClass :=
  let ns (pc : BitVec 32) : XyzzObsStepClass :=
    { pc := pc, memClass := .none, status := some .stepped }
  let ld (pc addr : BitVec 32) : XyzzObsStepClass :=
    { pc := pc, memClass := classifyXyzzMemAccess (some (false, addr, 4)), status := some .stepped }
  let st (pc addr : BitVec 32) : XyzzObsStepClass :=
    { pc := pc, memClass := .exact true addr 4, status := some .stepped }
  let sp : BitVec 32 := 0x0eec#32
  let pX := sp; let pY := sp + 32#32; let pZZ := sp + 64#32; let pZZZ := sp + 96#32
  let pT0 := sp + 128#32; let pT1 := sp + 160#32
  [ st 0x00d2#32 (sp + 236#32), ns 0x00d4#32 ] ++ getColObs isHi ++
  [ ns 0x00d6#32, st 0x00da#32 (sp + 232#32), ns 0x00dc#32, ns 0x00de#32
  , st 0x00e0#32 (sp + 228#32), ns 0x00e2#32, ns 0x00e4#32, ns 0x00e6#32, ns 0x00e8#32 ] ++
  feMulObs sp pT0 pZZ 0x0adc#32 ++
  [ ns 0x00ea#32, ns 0x00ec#32, ns 0x00ee#32 ] ++ feSubObs pT0 pT0 pX ++
  [ ns 0x00f0#32, ld 0x00f2#32 (sp + 232#32), ld 0x00f4#32 (sp + 228#32), ns 0x00f6#32
  , ns 0x00f8#32 ] ++ feCnegPObs pT1 0x0adc#32 ++
  [ ns 0x00fa#32, ns 0x00fc#32, ns 0x00fe#32 ] ++ feMulIpObs sp pT1 pZZZ ++
  [ ns 0x0100#32, ns 0x0102#32, ns 0x0104#32 ] ++ feSubObs pT1 pT1 pY

/-- Observation trace of `xyzz_madd` Part 1B (`4,339` steps). -/
noncomputable def xyzzMaddObs1b : List XyzzObsStepClass :=
  let ns (pc : BitVec 32) : XyzzObsStepClass :=
    { pc := pc, memClass := .none, status := some .stepped }
  let ld (pc addr : BitVec 32) : XyzzObsStepClass :=
    { pc := pc, memClass := classifyXyzzMemAccess (some (false, addr, 4)), status := some .stepped }
  let sp : BitVec 32 := 0x0eec#32
  let pX := sp; let pZZ := sp + 64#32
  let pT0 := sp + 128#32; let pT1 := sp + 160#32; let pT2 := sp + 192#32
  [ ns 0x0106#32, ns 0x0108#32, ns 0x010a#32 ] ++ feSqrObs sp pT2 pT0 ++
  [ ns 0x010c#32, ns 0x010e#32, ns 0x0110#32 ] ++ feMulIpObs sp pT0 pT2 ++
  [ ns 0x0112#32, ns 0x0114#32, ns 0x0116#32 ] ++ feMulIpObs sp pZZ pT2 ++
  [ ns 0x0118#32, ns 0x011a#32, ns 0x011c#32 ] ++ feMulIpObs sp pT2 pX ++
  [ ns 0x011e#32, ns 0x0120#32, ns 0x0122#32 ] ++ feSqrObs sp pX pT1 ++
  [ ns 0x0124#32, ns 0x0126#32, ns 0x0128#32, ns 0x012a#32 ] ++ feSub2uObs pX pX pT0 pT2 ++
  [ ld 0x012c#32 (sp + 228#32), ns 0x012e#32, ns 0x0130#32 ]

/-- Observation trace of `xyzz_madd` Part 2 (`2,784` steps). -/
noncomputable def xyzzMaddObs2 : List XyzzObsStepClass :=
  let ns (pc : BitVec 32) : XyzzObsStepClass :=
    { pc := pc, memClass := .none, status := some .stepped }
  let sp : BitVec 32 := 0x0eec#32
  let pX := sp; let pY := sp + 32#32; let pZZZ := sp + 96#32
  let pT0 := sp + 128#32; let pT1 := sp + 160#32; let pT2 := sp + 192#32
  [ ns 0x0132#32, ns 0x0134#32, ns 0x0136#32 ] ++ feMulIpObs sp pZZZ pT0 ++
  [ ns 0x0138#32, ns 0x013a#32, ns 0x013c#32, ns 0x013e#32 ] ++ feSubObs pT2 pT2 pX ++
  [ ns 0x0140#32, ns 0x0142#32, ns 0x0144#32 ] ++ feMulIpObs sp pT1 pT2 ++
  [ ns 0x0146#32, ns 0x0148#32, ns 0x014a#32 ] ++ feMulIpObs sp pY pT0 ++
  [ ns 0x014c#32, ns 0x014e#32, ns 0x0150#32 ] ++ feSubObs pY pT1 pY

/-- Observation trace of `xyzz_madd` epilogue (`2` steps). -/
noncomputable def xyzzMaddObsEpil : List XyzzObsStepClass :=
  let sp : BitVec 32 := 0x0eec#32
  [ { pc := 0x0152#32, memClass := classifyXyzzMemAccess (some (false, sp + 236#32, 4))
      status := some .stepped }
  , { pc := 0x0154#32, memClass := .none, status := some .stepped } ]

/-- Exact constant-time observation trace of `xyzz_madd` (independent of secret `B`!). -/
noncomputable abbrev xyzzMaddObs (isHi skipYz : Bool) : List XyzzObsStepClass :=
  xyzzMaddObs1a isHi ++ xyzzMaddObs1b ++ (if skipYz then [] else xyzzMaddObs2) ++ xyzzMaddObsEpil

private theorem xyzzMadd_alg_bridge (P : XyzzPt)
    (x2 y2 u2 h s2 r hh hhh zz' q r2 x' : Nat)
    (hu2 : u2 % p256 = montMul P.ZZ x2)
    (hh_ : h % p256 = fpSub u2 P.X)
    (hs2 : s2 % p256 = montMul y2 P.ZZZ)
    (hr : r % p256 = fpSub s2 P.Y)
    (hhh2 : hh % p256 = montSqr h)
    (hhhh : hhh % p256 = montMul h hh)
    (hzz' : zz' % p256 = montMul P.ZZ hh)
    (hq : q % p256 = montMul hh P.X)
    (hr2 : r2 % p256 = montSqr r)
    (hx' : x' % p256 = fpSub (fpSub r2 hhh) (fpAdd q q)) :
    let res := xyzzMaddMont P x2 y2
    x' % p256 = res.X % p256 ∧ zz' % p256 = res.ZZ % p256 ∧
    (∀ zzz' qmx rqm yhhh y',
      zzz' % p256 = montMul P.ZZZ hhh →
      qmx % p256 = fpSub q x' →
      rqm % p256 = montMul r qmx →
      yhhh % p256 = montMul P.Y hhh →
      y' % p256 = fpSub rqm yhhh →
      XyzzPtModEq ⟨x', y', zz', zzz'⟩ res) := by
  rcases P with ⟨X, Y, ZZ, ZZZ⟩
  dsimp only at hu2 hh_ hs2 hr hzz' hq ⊢
  have hModEq : ∀ a b, a % p256 = b % p256 → toFp a = toFp b := fun _ _ h => Fin.ext h
  have hFpEq : ∀ a b, toFp a = toFp b → a % p256 = b % p256 := fun _ _ h => congrArg Fin.val h
  have hMM : ∀ a b, toFp (montMul a b) = toFp a * toFp b * toFp p256RInv := fun a b => by
    apply Fin.ext
    unfold toFp montMul FiatCrypto.P256.P256AddSubMath.p256MontMul
    simp only [Fin.val_mul]
    rw [Nat.mul_mod (a * b), Nat.mul_mod a b, ← Nat.mul_mod (a % p256 * (b % p256)),
      Nat.mul_mod (a % p256 * (b % p256)), Nat.mod_mod, ← Nat.mul_mod]
  have hMS : ∀ a, toFp (montSqr a) = toFp a * toFp a * toFp p256RInv := fun a => hMM a a
  have hMod : ∀ a b, a % p256 = b → b < p256 → toFp a = toFp b := fun a b hab hb =>
    hModEq a b (hab.trans (Nat.mod_eq_of_lt hb).symm)
  let u2s := montMul x2 ZZ
  let s2s := montMul y2 ZZZ
  let hs := fpSub u2s X
  let rs := fpSub s2s Y
  let hhs := montSqr hs
  let hhhs := montMul hs hhs
  let qs := montMul X hhs
  let x3s := fpSub (fpSub (montSqr rs) hhhs) (fpAdd qs qs)
  have hU2 : toFp u2 = toFp u2s := by
    rw [hMod _ _ hu2 (Nat.mod_lt _ p256_pos'), hMM, hMM]; grobner
  have hH : toFp h = toFp hs := by
    rw [hMod _ _ hh_ (Nat.mod_lt _ p256_pos'), toFp_sub, hU2]; exact (toFp_sub u2s X).symm
  have hS2 : toFp s2 = toFp s2s := by
    rw [hMod _ _ hs2 (Nat.mod_lt _ p256_pos')]
  have hR : toFp r = toFp rs := by
    rw [hMod _ _ hr (Nat.mod_lt _ p256_pos'), toFp_sub, hS2]; exact (toFp_sub s2s Y).symm
  have hHH : toFp hh = toFp hhs := by
    rw [hMod _ _ hhh2 (Nat.mod_lt _ p256_pos'), hMS, hMS, hH]
  have hHHH : toFp hhh = toFp hhhs := by
    rw [hMod _ _ hhhh (Nat.mod_lt _ p256_pos'), hMM, hMM, hH, hHH]
  have hZZ' : toFp zz' = toFp (montMul ZZ hhs) := by
    rw [hMod _ _ hzz' (Nat.mod_lt _ p256_pos'), hMM, hMM, hHH]
  have hQ : toFp q = toFp qs := by
    rw [hMod _ _ hq (Nat.mod_lt _ p256_pos'), hMM, hMM, hHH]; grobner
  have hR2 : toFp r2 = toFp (montSqr rs) := by
    rw [hMod _ _ hr2 (Nat.mod_lt _ p256_pos'), hMS, hMS, hR]
  have hX' : toFp x' = toFp x3s := by
    rw [hMod _ _ hx' (Nat.mod_lt _ p256_pos'), toFp_sub, toFp_sub, toFp_add, hR2, hHHH, hQ]
    dsimp only [x3s]; rw [toFp_sub, toFp_sub, toFp_add]
  refine ⟨hFpEq _ _ hX', hFpEq _ _ hZZ', fun zzz' qmx rqm yhhh y' hzzz hqmx hrqm hyhhh hy' => ?_⟩
  have hZZZ' : toFp zzz' = toFp (montMul ZZZ hhhs) := by
    rw [hMod _ _ hzzz (Nat.mod_lt _ p256_pos'), hMM, hMM, hHHH]
  have hY' : toFp y' = toFp (fpSub (montMul rs (fpSub qs x3s)) (montMul Y hhhs)) := by
    rw [hMod _ _ hy' (Nat.mod_lt _ p256_pos'), toFp_sub,
      hMod _ _ hrqm (Nat.mod_lt _ p256_pos'), hMM,
      hMod _ _ hqmx (Nat.mod_lt _ p256_pos'), toFp_sub, hQ, hX', hR,
      hMod _ _ hyhhh (Nat.mod_lt _ p256_pos')]
    simp only [toFp_sub, hMM, hHHH]
  exact ⟨hFpEq _ _ hX', hFpEq _ _ hY', hFpEq _ _ hZZ', hFpEq _ _ hZZZ'⟩

private theorem madd_f123_tr {a b c : XyzzFastState} (h1 : F123Eq a b) (h2 : F123Eq b c) :
    F123Eq a c :=
  ⟨h1.1.trans h2.1, h1.2.1.trans h2.2.1, h1.2.2.trans h2.2.2⟩

private theorem madd_slots :
    (0x0edc ≤ (0x0eec#32 + 0xec#32 : BitVec 32).toNat ∧
     (0x0eec#32 + 0xec#32 : BitVec 32).toNat < 0x1000 ∧
     (0x0eec#32 + 0xec#32 : BitVec 32).extractLsb' 0 2 = 0#2 ∧
     (0x0eec#32 + 0xec#32 : BitVec 32).extractLsb' 2 10 = 1014#10) ∧
    (0x0edc ≤ (0x0eec#32 + 0xe8#32 : BitVec 32).toNat ∧
     (0x0eec#32 + 0xe8#32 : BitVec 32).toNat < 0x1000 ∧
     (0x0eec#32 + 0xe8#32 : BitVec 32).extractLsb' 0 2 = 0#2 ∧
     (0x0eec#32 + 0xe8#32 : BitVec 32).extractLsb' 2 10 = 1013#10) ∧
    (0x0edc ≤ (0x0eec#32 + 0xe4#32 : BitVec 32).toNat ∧
     (0x0eec#32 + 0xe4#32 : BitVec 32).toNat < 0x1000 ∧
     (0x0eec#32 + 0xe4#32 : BitVec 32).extractLsb' 0 2 = 0#2 ∧
     (0x0eec#32 + 0xe4#32 : BitVec 32).extractLsb' 2 10 = 1012#10) := by
  decide +kernel

private theorem maddStep_sub {pc jalPc dw aw bw : Nat} {s : List (Nat × XyzzFastOp)}
    {off dst a b : BitVec 32} {clks : List (BitVec 30)} {fs : XyzzFastState}
    (hpc : fs.pc = BitVec.ofNat 32 pc) (hf0 : fs.f0.entries = [])
    (hchkS : checkXyzzBlock pc s = true)
    (hnone : s.all (fun p => match p.2 with
      | .add .. | .addi .. | .sub .. | .and_ .. | .andi .. | .or_ .. | .xor_ .. | .xori ..
      | .slli .. | .srli .. | .srai .. | .lui .. => true | _ => false) = true)
    (hev : pc % 2 = 0)
    (hsz : s.all (fun p => isStraightXyzzOp p.2 && (p.1 == 2 || p.1 == 4)) = true)
    (hend : pc + (s.map Prod.fst).sum = jalPc)
    (hR : let fb := execXyzzBlock0 s fs
      fb.getR .x2 = 0x0eec#32 ∧ fb.getR .x10 = dst ∧ fb.getR .x11 = a ∧ fb.getR .x12 = b)
    (hchkJ : checkXyzzStep jalPc 2 (.jal .x1 off) = true)
    (htgt : (BitVec.ofNat 32 jalPc + off) &&& ~~~1#32 = 0x0438#32)
    (hret : ValidRetPc (BitVec.ofNat 32 (jalPc + 2)))
    (hdw : dst.toNat / 4 = dw) (haw : a.toNat / 4 = aw) (hbw : b.toNat / 4 = bw)
    (hdAl : dst.toNat % 4 = 0) (hdLo : 0x0ee0 ≤ dst.toNat) (hdHi : dst.toNat + 32 ≤ 0x0fcc)
    (haAl : a.toNat % 4 = 0) (haHi : a.toNat + 32 ≤ 0x1000)
    (hbAl : b.toNat % 4 = 0) (hbHi : b.toNat + 32 ≤ 0x1000)
    (hclks : clks.length = s.length + 161) :
    ∃ fs' : XyzzFastState,
      XyzzRun (blockPcs pc s ++ BitVec.ofNat 32 jalPc :: feSubPcs)
        ((blockPcs pc s).map (fun p => { pc := p, memClass := .none, status := some .stepped }) ++
          { pc := BitVec.ofNat 32 jalPc, memClass := .none, status := some .stepped } ::
          feSubObs dst a b) fs clks fs' ∧
      slotVal fs' dw % p256 = fpSub (slotVal fs aw) (slotVal fs bw) ∧
      (∀ w, 955 ≤ w → w + 8 ≤ 1011 → (dw + 8 ≤ w ∨ w + 8 ≤ dw) → slotVal fs' w = slotVal fs w) ∧
      (∀ a : BitVec 10, 1012 ≤ a.toNat → fs'.mem a = fs.mem a) ∧
      fs'.pc = BitVec.ofNat 32 (jalPc + 2) ∧ fs'.getR .x2 = 0x0eec#32 ∧ fs'.getR .x10 = dst ∧
      fs'.f0.entries = [] ∧ F123Eq fs' fs ∧ XyzzPtFrame fs'.mem fs.mem := by
  let cS := clks.take s.length
  let cJ := clks.drop s.length
  have ⟨rS, pcS⟩ := ptRegSetup_run (endPc := jalPc) (clks := cS) hpc hchkS hnone hev hsz hend
    (by rw [List.length_take, hclks]; omega)
  let fb := execXyzzBlock0 s fs
  have hP := maddRegSetup_pres (fs := fs) (steps := s) hnone
  obtain ⟨f', outWs, rJ, hLen, hMod, pc', sp', a10', f0', ff', hm', hFr⟩ :=
    ptJal_fe_sub (fs := fb) (clks := cJ) pcS hR.1 hR.2.1 hR.2.2.1 hR.2.2.2
      ((congrArg BioFifo.entries hP.1.1).trans hf0)
      hdAl hdLo hdHi haAl haHi hbAl hbHi hchkJ htgt hret
      (by rw [List.length_drop, hclks]; omega)
  rw [hdw, haw, hbw, slotVal_eq_of_mem_eq (w := aw) hP.2, slotVal_eq_of_mem_eq (w :=
    bw) hP.2] at hMod
  rw [hdw] at hm'
  refine ⟨f', xyzzRun_cast (rS.trans rJ) rfl rfl (List.take_append_drop s.length clks),
    hMod, fun w h1 h2 hdj => ?_, fun a ha => ?_, pc', sp', a10', f0',
    madd_f123_tr ff' hP.1.2, hP.2 ▸ hFr⟩
  · rw [slotVal_eq_of_mem_eq (fs₂ := { fb with mem := memWriteWords fb.mem dw outWs }) hm',
      slotVal_memWriteWords_disj (by omega) (by omega) (by omega), slotVal_eq_of_mem_eq hP.2]
  · rw [hm', memWriteWords_out (by omega) (by rw [hLen]; omega), hP.2]

private theorem maddStep_mulIp {pc jalPc dw bw : Nat} {s : List (Nat × XyzzFastOp)}
    {off dst b : BitVec 32} {clks : List (BitVec 30)} {fs : XyzzFastState}
    (hpc : fs.pc = BitVec.ofNat 32 pc) (hf0 : fs.f0.entries = [])
    (hchkS : checkXyzzBlock pc s = true)
    (hnone : s.all (fun p => match p.2 with
      | .add .. | .addi .. | .sub .. | .and_ .. | .andi .. | .or_ .. | .xor_ .. | .xori ..
      | .slli .. | .srli .. | .srai .. | .lui .. => true | _ => false) = true)
    (hev : pc % 2 = 0)
    (hsz : s.all (fun p => isStraightXyzzOp p.2 && (p.1 == 2 || p.1 == 4)) = true)
    (hend : pc + (s.map Prod.fst).sum = jalPc)
    (hR : let fb := execXyzzBlock0 s fs
      fb.getR .x2 = 0x0eec#32 ∧ fb.getR .x10 = dst ∧ fb.getR .x12 = b)
    (hchkJ : checkXyzzStep jalPc 2 (.jal .x1 off) = true)
    (htgt : (BitVec.ofNat 32 jalPc + off) &&& ~~~1#32 = 0x01d6#32)
    (hret : ValidRetPc (BitVec.ofNat 32 (jalPc + 2)))
    (hdw : dst.toNat / 4 = dw) (hbw : b.toNat / 4 = bw)
    (hdAl : dst.toNat % 4 = 0) (hdLo : 0x0eec ≤ dst.toNat) (hdHi : dst.toNat + 32 ≤ 0x0fcc)
    (hbAl : b.toNat % 4 = 0) (hbLo : 0x0eec ≤ b.toNat) (hbHi : b.toNat + 32 ≤ 0x0fcc)
    (hclks : clks.length = s.length + 817) :
    ∃ fs' : XyzzFastState,
      XyzzRun (blockPcs pc s ++ BitVec.ofNat 32 jalPc :: feMulIpPcs)
        ((blockPcs pc s).map (fun p => { pc := p, memClass := .none, status := some .stepped }) ++
          { pc := BitVec.ofNat 32 jalPc, memClass := .none, status := some .stepped } ::
          feMulIpObs 0x0eec#32 dst b) fs clks fs' ∧
      slotVal fs' dw % p256 = montMul (slotVal fs dw) (slotVal fs bw) ∧
      (∀ w, 955 ≤ w → w + 8 ≤ 1011 → (dw + 8 ≤ w ∨ w + 8 ≤ dw) → slotVal fs' w = slotVal fs w) ∧
      (∀ a : BitVec 10, 1012 ≤ a.toNat → fs'.mem a = fs.mem a) ∧
      fs'.pc = BitVec.ofNat 32 (jalPc + 2) ∧ fs'.getR .x2 = 0x0eec#32 ∧ fs'.getR .x10 = dst ∧
      fs'.f0.entries = [] ∧ F123Eq fs' fs ∧ XyzzPtFrame fs'.mem fs.mem := by
  let cS := clks.take s.length
  let cJ := clks.drop s.length
  have ⟨rS, pcS⟩ := ptRegSetup_run (endPc := jalPc) (clks := cS) hpc hchkS hnone hev hsz hend
    (by rw [List.length_take, hclks]; omega)
  let fb := execXyzzBlock0 s fs
  have hP := maddRegSetup_pres (fs := fs) (steps := s) hnone
  obtain ⟨f', outWs, rJ, hLen, hMod, pc', sp', a10', f0', ff', hm', hFr⟩ :=
    ptJal_fe_mul_ip (fs := fb) (clks := cJ) pcS hR.1 hR.2.1 hR.2.2
      ((congrArg BioFifo.entries hP.1.1).trans hf0)
      hdAl hdLo hdHi hbAl hbLo hbHi hchkJ htgt hret
      (by rw [List.length_drop, hclks]; omega)
  rw [hdw, hbw, slotVal_eq_of_mem_eq (w := dw) hP.2, slotVal_eq_of_mem_eq (w := bw) hP.2] at hMod
  rw [hdw] at hm'
  refine ⟨f', xyzzRun_cast (rS.trans rJ) rfl rfl (List.take_append_drop s.length clks),
    hMod, fun w h1 h2 hdj => ?_, fun a ha => ?_, pc', sp', a10', f0',
    madd_f123_tr ff' hP.1.2, hP.2 ▸ hFr⟩
  · rw [slotVal_mul_disj hLen hm' h1 (by omega) (by omega) hdj, slotVal_eq_of_mem_eq hP.2]
  · rw [hm', memWriteWords_out (by omega) (by rw [hLen]; omega),
      memWriteWords_out (by simp) (by simp; omega), hP.2]

private theorem maddStep_sqr {pc jalPc dw aw : Nat} {s : List (Nat × XyzzFastOp)}
    {off dst a : BitVec 32} {clks : List (BitVec 30)} {fs : XyzzFastState}
    (hpc : fs.pc = BitVec.ofNat 32 pc) (hf0 : fs.f0.entries = [])
    (hchkS : checkXyzzBlock pc s = true)
    (hnone : s.all (fun p => match p.2 with
      | .add .. | .addi .. | .sub .. | .and_ .. | .andi .. | .or_ .. | .xor_ .. | .xori ..
      | .slli .. | .srli .. | .srai .. | .lui .. => true | _ => false) = true)
    (hev : pc % 2 = 0)
    (hsz : s.all (fun p => isStraightXyzzOp p.2 && (p.1 == 2 || p.1 == 4)) = true)
    (hend : pc + (s.map Prod.fst).sum = jalPc)
    (hR : let fb := execXyzzBlock0 s fs
      fb.getR .x2 = 0x0eec#32 ∧ fb.getR .x10 = dst ∧ fb.getR .x11 = a)
    (hchkJ : checkXyzzStep jalPc 2 (.jal .x1 off) = true)
    (htgt : (BitVec.ofNat 32 jalPc + off) &&& ~~~1#32 = 0x01d0#32)
    (hret : ValidRetPc (BitVec.ofNat 32 (jalPc + 2)))
    (hdw : dst.toNat / 4 = dw) (haw : a.toNat / 4 = aw)
    (hdAl : dst.toNat % 4 = 0) (hdLo : 0x0eec ≤ dst.toNat) (hdHi : dst.toNat + 32 ≤ 0x0fcc)
    (haAl : a.toNat % 4 = 0) (haLo : 0x0eec ≤ a.toNat) (haHi : a.toNat + 32 ≤ 0x0fcc)
    (hclks : clks.length = s.length + 818) :
    ∃ fs' : XyzzFastState,
      XyzzRun (blockPcs pc s ++ BitVec.ofNat 32 jalPc :: feSqrPcs)
        ((blockPcs pc s).map (fun p => { pc := p, memClass := .none, status := some .stepped }) ++
          { pc := BitVec.ofNat 32 jalPc, memClass := .none, status := some .stepped } ::
          feSqrObs 0x0eec#32 dst a) fs clks fs' ∧
      slotVal fs' dw % p256 = montSqr (slotVal fs aw) ∧
      (∀ w, 955 ≤ w → w + 8 ≤ 1011 → (dw + 8 ≤ w ∨ w + 8 ≤ dw) → slotVal fs' w = slotVal fs w) ∧
      (∀ a : BitVec 10, 1012 ≤ a.toNat → fs'.mem a = fs.mem a) ∧
      fs'.pc = BitVec.ofNat 32 (jalPc + 2) ∧ fs'.getR .x2 = 0x0eec#32 ∧ fs'.getR .x10 = dst ∧
      fs'.f0.entries = [] ∧ F123Eq fs' fs ∧ XyzzPtFrame fs'.mem fs.mem := by
  let cS := clks.take s.length
  let cJ := clks.drop s.length
  have ⟨rS, pcS⟩ := ptRegSetup_run (endPc := jalPc) (clks := cS) hpc hchkS hnone hev hsz hend
    (by rw [List.length_take, hclks]; omega)
  let fb := execXyzzBlock0 s fs
  have hP := maddRegSetup_pres (fs := fs) (steps := s) hnone
  obtain ⟨f', outWs, rJ, hLen, hMod, pc', sp', a10', f0', ff', hm', hFr⟩ :=
    ptJal_fe_sqr (fs := fb) (clks := cJ) pcS hR.1 hR.2.1 hR.2.2
      ((congrArg BioFifo.entries hP.1.1).trans hf0)
      hdAl hdLo hdHi haAl haLo haHi hchkJ htgt hret
      (by rw [List.length_drop, hclks]; omega)
  rw [hdw, haw, slotVal_eq_of_mem_eq (w := aw) hP.2] at hMod
  rw [hdw] at hm'
  refine ⟨f', xyzzRun_cast (rS.trans rJ) rfl rfl (List.take_append_drop s.length clks),
    hMod, fun w h1 h2 hdj => ?_, fun a ha => ?_, pc', sp', a10', f0',
    madd_f123_tr ff' hP.1.2, hP.2 ▸ hFr⟩
  · rw [slotVal_mul_disj hLen hm' h1 (by omega) (by omega) hdj, slotVal_eq_of_mem_eq hP.2]
  · rw [hm', memWriteWords_out (by omega) (by rw [hLen]; omega),
      memWriteWords_out (by simp) (by simp; omega), hP.2]

/-! ## 3. `xyzz_madd` Part 1A (`0x00d2..0x0104`, `2,164` steps): `get_col`, `H`, `R` -/

private theorem xyzz_madd_post_getcol_spec {fs : XyzzFastState}
    {x2Ptr : BitVec 32} {neg skipYz : Bool} {clks : List (BitVec 30)}
    (hpc : fs.pc = 0x00d6#32) (hsp : fs.getR .x2 = 0x0eec#32)
    (hx14 : fs.getR .x14 = x2Ptr)
    (hx15 : fs.getR .x15 = if neg then 1#32 else 0#32)
    (hx13 : fs.getR .x13 = if skipYz then 1#32 else 0#32)
    (hchk : checkXyzzBlock 0x00d6 ((xyzzMaddSeq.drop 2).take 8) = true)
    (hclks : clks.length = 8) :
    let sp : BitVec 32 := 0x0eec#32
    let ns (pc : BitVec 32) : XyzzObsStepClass :=
      { pc := pc, memClass := .none, status := some .stepped }
    let st (pc addr : BitVec 32) : XyzzObsStepClass :=
      { pc := pc, memClass := .exact true addr 4, status := some .stepped }
    let flags : BitVec 32 := (if skipYz then 2#32 else 0#32) ||| (if neg then 1#32 else 0#32)
    ∃ fs' : XyzzFastState,
      XyzzRun [0x00d6#32, 0x00da#32, 0x00dc#32, 0x00de#32, 0x00e0#32, 0x00e2#32, 0x00e4#32,
        0x00e6#32]
        [ ns 0x00d6#32, st 0x00da#32 (sp + 232#32), ns 0x00dc#32, ns 0x00de#32
        , st 0x00e0#32 (sp + 228#32), ns 0x00e2#32, ns 0x00e4#32, ns 0x00e6#32 ] fs clks fs' ∧
      fs'.pc = 0x00e8#32 ∧ fs'.getR .x2 = sp ∧
      fs'.getR .x10 = sp + 128#32 ∧ fs'.getR .x11 = sp + 64#32 ∧ fs'.getR .x12 = x2Ptr ∧
      FifosEq fs' fs ∧ fs'.mem 1013#10 = x2Ptr + 32#32 ∧ fs'.mem 1012#10 = flags ∧
      fs'.mem 1014#10 = fs.mem 1014#10 ∧
      (∀ w, w + 8 ≤ 1012 → slotVal fs' w = slotVal fs w) ∧
      XyzzPtFrame fs'.mem fs.mem := by
  intro sp ns st flags
  have hS := madd_slots
  have hsh : ((if skipYz then 1#32 else 0#32) <<< 1) = (if skipYz then 2#32 else 0#32) := by
    cases skipYz <;> decide
  rcases fs with ⟨pc0, ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15⟩,
    r26, r27, m0, bf0, bf1, bf2, bf3⟩
  change pc0 = 0x00d6#32 at hpc
  change r2 = sp at hsp
  change r14 = x2Ptr at hx14
  change r15 = (if neg then 1#32 else 0#32) at hx15
  change r13 = (if skipYz then 1#32 else 0#32) at hx13
  subst pc0 r2 r14 r15 r13
  let fs0 : XyzzFastState :=
    ⟨0x00d6#32, ⟨r1, sp, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12,
      if skipYz then 1#32 else 0#32, x2Ptr, if neg then 1#32 else 0#32⟩,
      r26, r27, m0, bf0, bf1, bf2, bf3⟩
  have hRun := xyzzRun_block_anyClks 0x00d6 ((xyzzMaddSeq.drop 2).take 8) clks fs0 rfl
    (by simp [xyzzMaddSeq, hclks]) rfl hchk
    ⟨trivial, ⟨hS.2.1.1, hS.2.1.2.1, hS.2.1.2.2.1⟩, trivial, trivial,
     ⟨hS.2.2.1, hS.2.2.2.1, hS.2.2.2.2.1⟩, trivial, trivial, trivial, trivial⟩
  let fs' := execXyzzBlock0 ((xyzzMaddSeq.drop 2).take 8) fs0
  have hpc' : fs'.pc = 0x00e8#32 :=
    execXyzzBlock0_pc ((xyzzMaddSeq.drop 2).take 8) 0x00d6 fs0 rfl (by decide) (by decide)
  have hmEq : fs'.mem = fun a =>
      if a == 1012#10 then flags else if a == 1013#10 then x2Ptr + 32#32 else m0 a := by
    have hraw : fs'.mem = fun a =>
        if a == (0x0eec#32 + 0xe4#32).extractLsb' 2 10
        then (((if skipYz then 1#32 else 0#32) <<< 1) ||| (if neg then 1#32 else 0#32))
        else if a == (0x0eec#32 + 0xe8#32).extractLsb' 2 10 then x2Ptr + 32#32 else m0 a := rfl
    rw [hraw, hS.2.2.2.2.2, hS.2.1.2.2.2, hsh]
  have h1x2 : fs'.getR .x2 = sp := rfl
  have h1x10 : fs'.getR .x10 = sp + 128#32 := rfl
  have h1x11 : fs'.getR .x11 = sp + 64#32 := rfl
  have h1x12 : fs'.getR .x12 = x2Ptr := BitVec.zero_add x2Ptr
  have h1ff : FifosEq fs' fs0 :=
    ⟨(rfl : fs'.f0 = bf0), (rfl : fs'.f1 = bf1), (rfl : fs'.f2 = bf2), (rfl : fs'.f3 = bf3)⟩
  refine ⟨fs', xyzzRun_cast hRun rfl rfl rfl, hpc', h1x2, h1x10, h1x11, h1x12, h1ff,
    by rw [hmEq]; simp, by rw [hmEq]; simp, by rw [hmEq]; simp, ?_, ?_⟩
  · intro w hw
    apply slotVal_congr
    intro k hk
    rw [hmEq]
    have hn1 : BitVec.ofNat 10 (w + k) ≠ 1012#10 := fun h => by
      have hn := congrArg BitVec.toNat h; simp only [BitVec.toNat_ofNat] at hn; omega
    have hn2 : BitVec.ofNat 10 (w + k) ≠ 1013#10 := fun h => by
      have hn := congrArg BitVec.toNat h; simp only [BitVec.toNat_ofNat] at hn; omega
    simp [beq_false_of_ne hn1, beq_false_of_ne hn2]
  · rw [hmEq]
    exact (xyzzPtFrame_writeWord_ctrl (Or.inl rfl)).trans
      (xyzzPtFrame_writeWord_ctrl (Or.inr (Or.inl rfl)))

private theorem xyzz_madd_part1a {fs : XyzzFastState} {isHi : Bool} {j : Nat} {ra : BitVec 32}
    {clks : List (BitVec 30)}
    (hpc : fs.pc = 0x00d2#32) (hsp : fs.getR .x2 = 0x0eec#32)
    (ha0 : fs.getR .x10 = if isHi then 1#32 else 0#32) (hra : fs.getR .x1 = ra)
    (hf0 : fs.f0.entries = []) (hro : FsRodataLoaded fs.mem)
    (hjMem : fs.mem 1011#10 = BitVec.ofNat 32 j) (hj : j < 32)
    (hclks : clks.length = 2164) :
    let P := fsXyzzPt fs
    let bVal := xyzzWordsVal (fsReadWords fs 1016 8)
    let neg := getColNeg bVal isHi j
    let idx := getColIdx bVal isHi j
    let x2W := 695 + (if isHi then 128 else 0) + 16 * idx
    let x2 := slotVal fs x2W
    let y2 := slotVal fs (x2W + 8)
    let y2Eff := if neg then p256 - y2 else y2
    let skipYz := !isHi && j == 0
    let flags : BitVec 32 := (if skipYz then 2#32 else 0#32) ||| (if neg then 1#32 else 0#32)
    ∃ (fs' : XyzzFastState) (u2 s2 : Nat),
      XyzzRun xyzzMaddPcs1a (xyzzMaddObs1a isHi) fs clks fs' ∧
      u2 % p256 = montMul P.ZZ x2 ∧
      slotVal fs' 987 % p256 = fpSub u2 P.X ∧
      s2 % p256 = montMul y2Eff P.ZZZ ∧
      slotVal fs' 995 % p256 = fpSub s2 P.Y ∧
      slotVal fs' 955 = P.X ∧ slotVal fs' 963 = P.Y ∧
      slotVal fs' 971 = P.ZZ ∧ slotVal fs' 979 = P.ZZZ ∧
      fs'.pc = 0x0106#32 ∧ fs'.getR .x2 = 0x0eec#32 ∧ fs'.f0.entries = [] ∧
      F123Eq fs' fs ∧ fs'.mem 1012#10 = flags ∧ fs'.mem 1014#10 = ra ∧
      XyzzPtFrame fs'.mem fs.mem := by
  intro P bVal neg idx x2W x2 y2 y2Eff skipYz flags
  let sp : BitVec 32 := 0x0eec#32
  let pX := sp; let pY := sp + 32#32; let pZZ := sp + 64#32; let pZZZ := sp + 96#32
  let pT0 := sp + 128#32; let pT1 := sp + 160#32
  have hS := madd_slots
  have h0 : checkXyzzSeq 0x00d2 (xyzzMaddSeq.drop 0) = true := xyzzMaddSeq_chk
  have ⟨s0, r⟩ := checkXyzzSeq_step_drop (sz := 2) (op := .sw .x1 .x2 0xec#32) (pc' :=
    0x00d4) h0 rfl rfl
  have ⟨j0, r⟩ := checkXyzzSeq_step_drop (sz := 2) (op := .jal .x1 0xffffff34#32) (pc' :=
    0x00d6) r rfl rfl
  have ⟨b1, r⟩ := checkXyzzSeq_split_drop (n := 8) (pc' := 0x00e8) r rfl
  have ⟨j1, r⟩ := checkXyzzSeq_step_drop (sz := 2) (op := .jal .x1 0x00f0#32) (pc' :=
    0x00ea) r rfl rfl
  have ⟨b2, r⟩ := checkXyzzSeq_split_drop (n := 2) (pc' := 0x00ee) r rfl
  have ⟨j2, r⟩ := checkXyzzSeq_step_drop (sz := 2) (op := .jal .x1 0x034a#32) (pc' :=
    0x00f0) r rfl rfl
  have ⟨b3, r⟩ := checkXyzzSeq_split_drop (n := 4) (pc' := 0x00f8) r rfl
  have ⟨j3, r⟩ := checkXyzzSeq_step_drop (sz := 2) (op := .jal .x1 0x03fc#32) (pc' :=
    0x00fa) r rfl rfl
  have ⟨b4, r⟩ := checkXyzzSeq_split_drop (n := 2) (pc' := 0x00fe) r rfl
  have ⟨j4, r⟩ := checkXyzzSeq_step_drop (sz := 2) (op := .jal .x1 0x00d8#32) (pc' :=
    0x0100) r rfl rfl
  have ⟨b5, r⟩ := checkXyzzSeq_split_drop (n := 2) (pc' := 0x0104) r rfl
  have ⟨j5, _⟩ := checkXyzzSeq_step_drop (sz := 2) (op := .jal .x1 0x0334#32) (pc' :=
    0x0106) r rfl rfl
  have hidxLt : idx < 8 := getColIdx_lt bVal isHi j
  let x2Ptr : BitVec 32 := BitVec.ofNat 32 (0x0adc + (if isHi then 512 else 0) + 64 * idx)
  let y2Ptr : BitVec 32 := x2Ptr + 32#32
  have hx2Nat : x2Ptr.toNat = 0x0adc + (if isHi then 512 else 0) + 64 * idx := by
    dsimp only [x2Ptr]
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by cases isHi <;> simp <;> omega)]
  have hy2Nat : y2Ptr.toNat = x2Ptr.toNat + 32 := by
    dsimp only [y2Ptr]
    rw [BitVec.toNat_add, show (32#32 : BitVec 32).toNat = 32 from rfl,
      Nat.mod_eq_of_lt (by cases isHi <;> simp at hx2Nat ⊢ <;> omega)]
  have hx2Div : x2Ptr.toNat / 4 = x2W := by
    rw [hx2Nat]; dsimp only [x2W]; cases isHi <;> simp <;> omega
  have hy2Div : y2Ptr.toNat / 4 = x2W + 8 := by
    rw [hy2Nat, hx2Nat]; dsimp only [x2W]; cases isHi <;> simp <;> omega
  have hx2Al : x2Ptr.toNat % 4 = 0 := by rw [hx2Nat]; cases isHi <;> simp <;> omega
  have hx2Lo : 0x0adc ≤ x2Ptr.toNat := by rw [hx2Nat]; omega
  have hx2Hi : x2Ptr.toNat + 32 ≤ 0x0edc := by rw [hx2Nat]; cases isHi <;> simp <;> omega
  have hy2Al : y2Ptr.toNat % 4 = 0 := by rw [hy2Nat]; omega
  have hy2Lo : 0x0adc ≤ y2Ptr.toNat := by rw [hy2Nat]; omega
  have hy2Hi : y2Ptr.toNat + 32 ≤ 0x0edc := by rw [hy2Nat, hx2Nat]; cases isHi <;> simp <;> omega
  have hy2Le : y2 ≤ p256 := by
    have hcert := roTbl2x4_cert isHi idx hidxLt
    have hrd := fsReadWords_tbl2x4Y_of_ro hro isHi idx hidxLt
    have : y2 = xyzzWordsVal (roTbl2x4YWords isHi idx) := congrArg xyzzWordsVal hrd
    rcases hcert with ⟨_, ry, _, _, _, hyEq, _, _, _⟩
    rw [this, hyEq]
    exact Nat.le_of_lt (Nat.mod_lt _ p256_pos')
  let cSw := clks[0]'(by omega); let cGc := (clks.drop 1).take 53
  let cPg := (clks.drop 54).take 8; let c1 := (clks.drop 62).take 816
  let c2 := (clks.drop 878).take 163; let c3s := (clks.drop 1041).take 4
  let c3 := (clks.drop 1045).take 137; let c4 := (clks.drop 1182).take 819
  let c5 := clks.drop 2001
  have hSplit : clks = [cSw] ++ cGc ++ cPg ++ c1 ++ c2 ++ c3s ++ c3 ++ c4 ++ c5 := by
    calc clks = [cSw] ++ clks.drop 1 := by
          have h0 := xyzz_drop_split1 clks 0 (by omega); simpa [cSw] using h0
      _ = _ := by
        rw [xyzz_drop_cut clks 1 53, xyzz_drop_cut clks 54 8, xyzz_drop_cut clks 62 816,
          xyzz_drop_cut clks 878 163, xyzz_drop_cut clks 1041 4, xyzz_drop_cut clks 1045 137,
          xyzz_drop_cut clks 1182 819]
        simp [cGc, cPg, c1, c2, c3s, c3, c4, c5]
  -- 0. sw ra, 236(sp)
  have rSw := xyzzRun_step1 0x00d2 2 (.sw .x1 .x2 0xec#32) cSw fs hpc s0
    (fun _ _ _ h => by cases h)
    (by dsimp only [fastOpReady]; rw [hsp]; exact ⟨hS.1.1, hS.1.2.1, hS.1.2.2.1⟩)
  let fSw := execXyzzOp cSw (.sw .x1 .x2 0xec#32) 2 fs
  have hfSwObs : fastOpObs 0x00d2#32 (.sw .x1 .x2 0xec#32) fs =
      { pc := 0x00d2#32, memClass := .exact true (sp + 236#32) 4, status := some .stepped } := by
    change XyzzObsStepClass.mk 0x00d2#32 (.exact true (fs.getR .x2 + 236#32) 4) (some .stepped) = _
    rw [hsp]
  have hfSw : fSw.pc = 0x00d4#32 ∧ fSw.getR .x2 = sp ∧
      fSw.getR .x10 = (if isHi then 1#32 else 0#32) ∧ FifosEq fSw fs ∧
      fSw.mem = fun a => if a == 1014#10 then ra else fs.mem a := by
    rcases fs with ⟨pc_, ⟨r1, r2, _, _, _, _, _, _, _, r10, _, _, _, _, _⟩, _, _, m_,
      bf0, bf1, bf2, bf3⟩
    change pc_ = 0x00d2#32 at hpc; change r2 = sp at hsp
    change r10 = (if isHi then 1#32 else 0#32) at ha0; change r1 = ra at hra
    subst pc_ r2 r10 r1
    refine ⟨by change (0x00d2#32 + 2#32) &&& ~~~1#32 = 0x00d4#32; decide, rfl, rfl,
      ⟨rfl, rfl, rfl, rfl⟩, ?_⟩
    have hraw : fSw.mem = fun a =>
        if a == (0x0eec#32 + 0xec#32).extractLsb' 2 10 then ra else m_ a := rfl
    rw [hraw, hS.1.2.2.2]
  have hfrSw : XyzzPtFrame fSw.mem fs.mem := by
    rw [hfSw.2.2.2.2]; exact xyzzPtFrame_writeWord_ctrl (Or.inr (Or.inr rfl))
  have hSwB : xyzzWordsVal (fsReadWords fSw 1016 8) = bVal := by
    apply slotVal_congr; intro k hk; rw [hfSw.2.2.2.2]
    have hne : BitVec.ofNat 10 (1016 + k) ≠ 1014#10 := fun h => by
      have hn := congrArg BitVec.toNat h; simp only [BitVec.toNat_ofNat] at hn; omega
    simp [beq_false_of_ne hne]
  have hSwJ : fSw.mem 1011#10 = BitVec.ofNat 32 j := by rw [hfSw.2.2.2.2]; simp [hjMem]
  have hSwRa : fSw.mem 1014#10 = ra := by rw [hfSw.2.2.2.2]; simp
  -- 1-3. get_col + post-get_col + fe_mul(T0, ZZ, x2_ptr)
  obtain ⟨fGc, rGc, pcGc, spGc, x14Gc, x15Gc, x13Gc, ffGc, mGc⟩ :=
    ptJal_get_col (fs := fSw) (isHi := isHi) (j := j) (clks := cGc) hfSw.1 hfSw.2.1 hfSw.2.2.1
      hSwJ hj j0 (by decide) (xyzz_madd_ret (by simp)) (by simp [cGc, hclks])
  rw [hSwB] at x14Gc x15Gc
  obtain ⟨fPg, rPg, pcPg, spPg, a10Pg, a11Pg, a12Pg, ffPg, m13Pg, m12Pg, m14Pg, slPg, frPg⟩ :=
    xyzz_madd_post_getcol_spec (fs := fGc) (x2Ptr := x2Ptr) (neg := neg) (skipYz := skipYz)
      (clks := cPg) pcGc spGc x14Gc x15Gc x13Gc (checkXyzzBlock_of_seq b1 (by decide))
      (by simp [cPg, hclks])
  have m14Pg' : fPg.mem 1014#10 = ra := by rw [m14Pg, mGc]; exact hSwRa
  have hPgSl : ∀ w, w + 8 ≤ 1012 → slotVal fPg w = slotVal fs w := fun w hw => by
    rw [slPg w hw, slotVal_eq_of_mem_eq mGc]
    apply slotVal_congr; intro k hk; rw [hfSw.2.2.2.2]
    have hne : BitVec.ofNat 10 (w + k) ≠ 1014#10 := fun h => by
      have hn := congrArg BitVec.toNat h; simp only [BitVec.toNat_ofNat] at hn; omega
    simp [beq_false_of_ne hne]
  obtain ⟨f1, o1, r1, l1, hU2, pc1, sp1, a10_1, f0_1, ff1, m1, fr1⟩ :=
    ptJal_fe_mul_tbl (fs := fPg) (clks := c1) pcPg spPg a10Pg a11Pg a12Pg
      ((congrArg BioFifo.entries (ffPg.1.trans (ffGc.1.trans hfSw.2.2.2.1.1))).trans hf0)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      hx2Al hx2Lo hx2Hi j1 (by decide) (xyzz_madd_ret (by simp)) (by simp [c1, hclks])
  have hU2' : slotVal f1 987 % p256 = montMul P.ZZ x2 := by
    rw [show pT0.toNat / 4 = 987 by decide, show pZZ.toNat / 4 = 971 by decide, hx2Div,
      hPgSl 971 (by decide), hPgSl x2W (by dsimp only [x2W]; cases isHi <;> simp <;> omega)] at hU2
    exact hU2
  have h1s : ∀ w, 955 ≤ w → w + 8 ≤ 987 → slotVal f1 w = slotVal fPg w := fun w h1 h2 => by
    rw [show pT0.toNat / 4 = 987 by decide] at m1
    exact slotVal_mul_disj l1 m1 h1 (by omega) (by decide) (Or.inr (by omega))
  have h1hi : ∀ a : BitVec 10, 1012 ≤ a.toNat → f1.mem a = fPg.mem a := fun a ha => by
    rw [m1, show pT0.toNat / 4 = 987 by decide,
      memWriteWords_out (by omega) (by rw [l1]; omega),
      memWriteWords_out (by decide) (by simp; omega)]
  -- 4. fe_sub(T0, T0, X) -> H at 987
  obtain ⟨f2, r2, hH, h2s, h2hi, pc2, sp2, _, f0_2, ff2, fr2⟩ :=
    maddStep_sub (fs := f1) (pc := 0x00ea) (jalPc := 0x00ee) (dw := 987) (aw := 987) (bw := 955)
      (s := (xyzzMaddSeq.drop 11).take 2) (off := 0x034a#32) (dst := pT0) (a := pT0) (b := pX)
      (clks := c2) pc1 f0_1 (checkXyzzBlock_of_seq b2 (by decide)) (by decide) (by decide)
      (by decide) (by decide) (by
        rcases f1 with ⟨_, ⟨_, r2, _, _, _, _, _, _, _, r10, _, _, _, _, _⟩, _, _, _, _, _, _, _⟩
        change r2 = sp at sp1; change r10 = pT0 at a10_1; subst r2 r10
        exact ⟨rfl, rfl, BitVec.zero_add pT0, BitVec.zero_add sp⟩)
      j2 (by decide) (xyzz_madd_ret (by simp)) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by simp [c2, hclks, xyzzMaddSeq])
  rw [h1s 955 (by decide) (by decide), hPgSl 955 (by decide)] at hH
  have h2c : f2.mem 1012#10 = flags ∧ f2.mem 1013#10 = y2Ptr ∧ f2.mem 1014#10 = ra :=
    ⟨(h2hi 1012#10 (by decide)).trans ((h1hi 1012#10 (by decide)).trans m12Pg),
     (h2hi 1013#10 (by decide)).trans ((h1hi 1013#10 (by decide)).trans m13Pg),
     (h2hi 1014#10 (by decide)).trans ((h1hi 1014#10 (by decide)).trans m14Pg')⟩
  -- 5. load y2_ptr, neg & fe_cneg_p(T1, y2_ptr, neg) -> y2_eff at 995
  have hFlagsAnd : flags &&& 1#32 = if neg then 1#32 else 0#32 := by
    dsimp only [flags]; cases skipYz <;> cases neg <;> decide
  have r3s := xyzzRun_block_anyClks 0x00f0 ((xyzzMaddSeq.drop 14).take 4) c3s f2 pc2
    (by simp [c3s, xyzzMaddSeq, hclks]) rfl (checkXyzzBlock_of_seq b3 (by decide)) (by
      rcases f2 with ⟨_, ⟨_, q2, _, _, _, _, _, _, _, _, _, _, _, _, _⟩, _, _, _, _, _, _, _⟩
      change q2 = sp at sp2; subst q2
      exact ⟨trivial, ⟨hS.2.1.2.1, hS.2.1.2.2.1⟩, ⟨hS.2.2.2.1, hS.2.2.2.2.1⟩, trivial, trivial⟩)
  let f2b := execXyzzBlock0 ((xyzzMaddSeq.drop 14).take 4) f2
  have pc3s : f2b.pc = 0x00f8#32 :=
    execXyzzBlock0_pc ((xyzzMaddSeq.drop 14).take 4) 0x00f0 f2 pc2 (by decide) (by decide)
  have h3sObs : blockObs0 0x00f0 ((xyzzMaddSeq.drop 14).take 4) f2 =
      [ { pc := 0x00f0#32, memClass := .none, status := some .stepped }
      , { pc := 0x00f2#32, memClass := classifyXyzzMemAccess (some (false, sp + 232#32, 4)),
          status := some .stepped }
      , { pc := 0x00f4#32, memClass := classifyXyzzMemAccess (some (false, sp + 228#32, 4)),
          status := some .stepped }
      , { pc := 0x00f6#32, memClass := .none, status := some .stepped } ] := by
    rcases f2 with ⟨_, ⟨_, q2, _, _, _, _, _, _, _, _, _, _, _, _, _⟩, _, _, _, _, _, _, _⟩
    change q2 = sp at sp2; subst q2; rfl
  have h2bSt : f2b.getR .x2 = sp ∧ f2b.getR .x10 = pT1 ∧ f2b.getR .x11 = y2Ptr ∧
      f2b.getR .x12 = (if neg then 1#32 else 0#32) ∧ FifosEq f2b f2 ∧ f2b.mem = f2.mem := by
    rcases f2 with ⟨_, ⟨_, q2, _, _, _, _, _, _, _, _, _, _, _, _, _⟩, _, _, m_,
      bf0, bf1, bf2, bf3⟩
    change q2 = sp at sp2; subst q2
    refine ⟨rfl, rfl, ?_, ?_, ⟨rfl, rfl, rfl, rfl⟩, rfl⟩
    · have hraw : f2b.getR .x11 = m_ ((0x0eec#32 + 0xe8#32).extractLsb' 2 10) := rfl
      rw [hraw, hS.2.1.2.2.2]; exact h2c.2.1
    · have hraw : f2b.getR .x12 = m_ ((0x0eec#32 + 0xe4#32).extractLsb' 2 10) &&& 1#32 := rfl
      rw [hraw, hS.2.2.2.2.2]; exact (congrArg (· &&& 1#32) h2c.1).trans hFlagsAnd
  have hfr2_0 : XyzzPtFrame f2.mem fs.mem :=
    fr2.trans (fr1.trans (frPg.trans (mGc ▸ hfrSw)))
  have hf2bConstP : fsReadWords f2b 667 8 = roConstPWords := by
    have hEq : fsReadWords f2b 667 8 = fsReadWords fs 667 8 :=
      fsReadWords_congr fun k hk => by
        rw [h2bSt.2.2.2.2.2]
        exact hfr2_0 _ (Or.inl (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega))
    rw [hEq]; exact fsReadWords_constP_of_ro hro
  have hf2bY2 : slotVal f2b (y2Ptr.toNat / 4) = y2 := by
    rw [hy2Div]
    apply slotVal_congr; intro k hk
    rw [h2bSt.2.2.2.2.2]
    exact hfr2_0 _ (Or.inl (by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by dsimp only [x2W]; cases isHi <;> simp <;> omega)]
      dsimp only [x2W]; cases isHi <;> simp <;> omega))
  obtain ⟨f3, o3, r3, l3, hY2Eff, pc3, sp3, _, ff3, m3, fr3⟩ :=
    ptJal_fe_cneg_p_tbl (fs := f2b) (clks := c3) pc3s h2bSt.1 h2bSt.2.1 h2bSt.2.2.1 h2bSt.2.2.2.1
      (by cases neg <;> simp) hf2bConstP (by decide) (by decide) (by decide) hy2Al hy2Lo hy2Hi
      (by rw [hf2bY2]; exact hy2Le) j3 (by decide) (xyzz_madd_ret (by simp))
      (by simp [c3, hclks])
  have hY2Eff' : slotVal f3 995 = y2Eff := by
    rw [show pT1.toNat / 4 = 995 by decide, hf2bY2] at hY2Eff
    dsimp only [y2Eff]
    cases hneg : neg <;> rw [hneg] at hY2Eff
    · simp only [Bool.false_eq_true, ↓reduceIte] at hY2Eff ⊢; exact hY2Eff
    · simp only [↓reduceIte, show (1#32 : BitVec 32) ≠ 0#32 by decide] at hY2Eff ⊢; exact hY2Eff
  have h3s : ∀ w, 955 ≤ w → w + 8 ≤ 995 → slotVal f3 w = slotVal f2 w := fun w h1 h2 => by
    rw [show pT1.toNat / 4 = 995 by decide] at m3
    rw [slotVal_eq_of_mem_eq (fs₂ := { f2b with mem := memWriteWords f2b.mem 995 o3 }) m3,
      slotVal_memWriteWords_disj (by omega) (by omega) (Or.inr (by omega)),
      slotVal_eq_of_mem_eq h2bSt.2.2.2.2.2]
  have h3hi : ∀ a : BitVec 10, 1012 ≤ a.toNat → f3.mem a = f2.mem a := fun a ha => by
    rw [m3, show pT1.toNat / 4 = 995 by decide, memWriteWords_out (by omega) (by rw [l3]; omega),
      h2bSt.2.2.2.2.2]
  -- 6. fe_mul_ip(T1, ZZZ) -> S2 at 995
  obtain ⟨f4, r4, hS2, h4s, h4hi, pc4, sp4, a10_4, f0_4, ff4, fr4⟩ :=
    maddStep_mulIp (fs := f3) (pc := 0x00fa) (jalPc := 0x00fe) (dw := 995) (bw := 979)
      (s := (xyzzMaddSeq.drop 19).take 2) (off := 0x00d8#32) (dst := pT1) (b := pZZZ) (clks := c4)
      pc3 ((congrArg BioFifo.entries (ff3.1.trans h2bSt.2.2.2.2.1.1)).trans f0_2)
      (checkXyzzBlock_of_seq b4 (by decide)) (by decide) (by decide) (by decide) (by decide) (by
        rcases f3 with ⟨_, ⟨_, q2, _, _, _, _, _, _, _, _, _, _, _, _, _⟩, _, _, _, _, _, _, _⟩
        change q2 = sp at sp3; subst q2; exact ⟨rfl, rfl, rfl⟩)
      j4 (by decide) (xyzz_madd_ret (by simp)) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by simp [c4, hclks, xyzzMaddSeq])
  rw [hY2Eff', h3s 979 (by decide) (by decide),
    h2s 979 (by decide) (by decide) (Or.inr (by decide)),
    h1s 979 (by decide) (by decide), hPgSl 979 (by decide)] at hS2
  -- 7. fe_sub(T1, T1, Y) -> R at 995
  obtain ⟨f5, r5, hR, h5s, h5hi, pc5, sp5, _, f0_5, ff5, fr5⟩ :=
    maddStep_sub (fs := f4) (pc := 0x0100) (jalPc := 0x0104) (dw := 995) (aw := 995) (bw := 963)
      (s := (xyzzMaddSeq.drop 22).take 2) (off := 0x0334#32) (dst := pT1) (a := pT1) (b := pY)
      (clks := c5) pc4 f0_4 (checkXyzzBlock_of_seq b5 (by decide)) (by decide) (by decide)
      (by decide) (by decide) (by
        rcases f4 with ⟨_, ⟨_, q2, _, _, _, _, _, _, _, r10, _, _, _, _, _⟩, _, _, _, _, _, _, _⟩
        change q2 = sp at sp4; change r10 = pT1 at a10_4; subst q2 r10
        exact ⟨rfl, rfl, BitVec.zero_add pT1, rfl⟩)
      j5 (by decide) (xyzz_madd_ret (by simp)) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by simp [c5, hclks, xyzzMaddSeq])
  rw [h4s 963 (by decide) (by decide) (Or.inr (by decide)),
    h3s 963 (by decide) (by decide),
    h2s 963 (by decide) (by decide) (Or.inr (by decide)),
    h1s 963 (by decide) (by decide), hPgSl 963 (by decide)] at hR
  have hfull0 := (((((((rSw.trans rGc).trans rPg).trans r1).trans r2).trans r3s).trans r3).trans
    r4).trans r5
  have hfull : XyzzRun xyzzMaddPcs1a (xyzzMaddObs1a isHi) fs clks f5 := xyzzRun_cast hfull0
    (by dsimp only [xyzzMaddPcs1a, blockPcs, xyzzMaddSeq, List.drop_succ_cons, List.drop_zero,
          List.take_succ_cons, List.take_zero]
        simp only [List.append_assoc, List.cons_append, List.nil_append]; rfl)
    (by rw [hfSwObs, h3sObs]
        dsimp only [xyzzMaddObs1a, blockPcs, xyzzMaddSeq, List.drop_succ_cons, List.drop_zero,
          List.take_succ_cons, List.take_zero, List.map_cons, List.map_nil]
        simp only [List.append_assoc, List.cons_append, List.nil_append]; rfl)
    hSplit.symm
  have hPres : ∀ w, 955 ≤ w → w + 8 ≤ 987 → slotVal f5 w = slotVal fs w := fun w h1 h2 => by
    rw [h5s w h1 (by omega) (Or.inr (by omega)), h4s w h1 (by omega) (Or.inr (by omega)),
      h3s w h1 (by omega), h2s w h1 (by omega) (Or.inr h2), h1s w h1 h2, hPgSl w (by omega)]
  refine ⟨f5, slotVal f1 987, slotVal f4 995, hfull, hU2',
    by rw [h5s 987 (by decide) (by decide) (Or.inr (by decide)),
           h4s 987 (by decide) (by decide) (Or.inr (by decide)),
           h3s 987 (by decide) (by decide)]; exact hH,
    hS2, hR, hPres 955 (by decide) (by decide), hPres 963 (by decide) (by decide),
    hPres 971 (by decide) (by decide), hPres 979 (by decide) (by decide),
    pc5, sp5, f0_5,
    madd_f123_tr ff5 (madd_f123_tr ff4 (madd_f123_tr ff3.2 (madd_f123_tr h2bSt.2.2.2.2.1.2
      (madd_f123_tr ff2 (madd_f123_tr ff1 (madd_f123_tr ffPg.2
        (madd_f123_tr ffGc.2 hfSw.2.2.2.1.2))))))),
    (h5hi 1012#10 (by decide)).trans ((h4hi 1012#10 (by decide)).trans
      ((h3hi 1012#10 (by decide)).trans h2c.1)),
    (h5hi 1014#10 (by decide)).trans ((h4hi 1014#10 (by decide)).trans
      ((h3hi 1014#10 (by decide)).trans h2c.2.2)),
    fr5.trans (fr4.trans (fr3.trans (h2bSt.2.2.2.2.2 ▸ hfr2_0)))⟩

/-! ## 4. `xyzz_madd` Part 1B (`0x0106..0x0130`, `4,339` steps): `HH, HHH, ZZ', Q, X'` & Branch -/

private theorem xyzz_madd_part1b {fs : XyzzFastState} {neg skipYz : Bool} {ra : BitVec 32}
    {clks : List (BitVec 30)}
    (hpc : fs.pc = 0x0106#32) (hsp : fs.getR .x2 = 0x0eec#32) (hf0 : fs.f0.entries = [])
    (hfl : fs.mem 1012#10 = ((if skipYz then 2#32 else 0#32) ||| (if neg then 1#32 else 0#32)))
    (hraMem : fs.mem 1014#10 = ra) (hclks : clks.length = 4339) :
    let sp : BitVec 32 := 0x0eec#32
    ∃ (fs' : XyzzFastState) (hh r2 : Nat),
      XyzzRun xyzzMaddPcs1b xyzzMaddObs1b fs clks fs' ∧
      hh % p256 = montSqr (slotVal fs 987) ∧
      slotVal fs' 987 % p256 = montMul (slotVal fs 987) hh ∧
      slotVal fs' 971 % p256 = montMul (slotVal fs 971) hh ∧
      slotVal fs' 1003 % p256 = montMul hh (slotVal fs 955) ∧
      r2 % p256 = montSqr (slotVal fs 995) ∧
      slotVal fs' 955 % p256 =
        fpSub (fpSub r2 (slotVal fs' 987)) (fpAdd (slotVal fs' 1003) (slotVal fs' 1003)) ∧
      slotVal fs' 963 = slotVal fs 963 ∧ slotVal fs' 979 = slotVal fs 979 ∧
      slotVal fs' 995 = slotVal fs 995 ∧
      fs'.pc = (if skipYz then 0x0152#32 else 0x0132#32) ∧ fs'.getR .x2 = sp ∧
      fs'.f0.entries = [] ∧ F123Eq fs' fs ∧ fs'.mem 1014#10 = ra ∧ XyzzPtFrame fs'.mem fs.mem := by
  intro sp
  let pX := sp; let pZZ := sp + 64#32
  let pT0 := sp + 128#32; let pT1 := sp + 160#32; let pT2 := sp + 192#32
  have hS := madd_slots
  have h0 : checkXyzzSeq 0x00d2 (xyzzMaddSeq.drop 0) = true := xyzzMaddSeq_chk
  have ⟨_, r⟩ := checkXyzzSeq_split_drop (n := 25) (pc' := 0x0106) h0 rfl
  have ⟨b6, r⟩ := checkXyzzSeq_split_drop (n := 2) (pc' := 0x010a) r rfl
  have ⟨j6, r⟩ := checkXyzzSeq_step_drop (sz := 2) (op := .jal .x1 0x00c6#32) (pc' :=
    0x010c) r rfl rfl
  have ⟨b7, r⟩ := checkXyzzSeq_split_drop (n := 2) (pc' := 0x0110) r rfl
  have ⟨j7, r⟩ := checkXyzzSeq_step_drop (sz := 2) (op := .jal .x1 0x00c6#32) (pc' :=
    0x0112) r rfl rfl
  have ⟨b8, r⟩ := checkXyzzSeq_split_drop (n := 2) (pc' := 0x0116) r rfl
  have ⟨j8, r⟩ := checkXyzzSeq_step_drop (sz := 2) (op := .jal .x1 0x00c0#32) (pc' :=
    0x0118) r rfl rfl
  have ⟨b9, r⟩ := checkXyzzSeq_split_drop (n := 2) (pc' := 0x011c) r rfl
  have ⟨j9, r⟩ := checkXyzzSeq_step_drop (sz := 2) (op := .jal .x1 0x00ba#32) (pc' :=
    0x011e) r rfl rfl
  have ⟨b10, r⟩ := checkXyzzSeq_split_drop (n := 2) (pc' := 0x0122) r rfl
  have ⟨j10, r⟩ := checkXyzzSeq_step_drop (sz := 2) (op := .jal .x1 0x00ae#32) (pc' :=
    0x0124) r rfl rfl
  have ⟨b11, r⟩ := checkXyzzSeq_split_drop (n := 3) (pc' := 0x012a) r rfl
  have ⟨j11, r⟩ := checkXyzzSeq_step_drop (sz := 2) (op := .jal .x1 0x037a#32) (pc' :=
    0x012c) r rfl rfl
  have ⟨bBr, r⟩ := checkXyzzSeq_split_drop (n := 2) (pc' := 0x0130) r rfl
  have ⟨sBne, _⟩ := checkXyzzSeq_step_drop (sz := 2) (op := .bne .x13 .x0 0x22#32) (pc' :=
    0x0132) r rfl rfl
  let c6 := clks.take 820; let c7 := (clks.drop 820).take 819
  let c8 := (clks.drop 1639).take 819; let c9 := (clks.drop 2458).take 819
  let c10 := (clks.drop 3277).take 820
  let c11s := (clks.drop 4097).take 3; let c11 := (clks.drop 4100).take 236
  let cBr := (clks.drop 4336).take 2; let cBne := clks[4338]'(by omega)
  have hSplit : clks = c6 ++ c7 ++ c8 ++ c9 ++ c10 ++ c11s ++ c11 ++ cBr ++ [cBne] := by
    calc clks = c6 ++ clks.drop 820 := (List.take_append_drop 820 clks).symm
      _ = _ := by
        rw [xyzz_drop_cut clks 820 819, xyzz_drop_cut clks 1639 819, xyzz_drop_cut clks 2458 819,
          xyzz_drop_cut clks 3277 820, xyzz_drop_cut clks 4097 3, xyzz_drop_cut clks 4100 236,
          xyzz_drop_cut clks 4336 2, xyzz_drop_split1 clks 4338 (by omega),
          show clks.drop (4338 + 1) = [] from List.drop_eq_nil_of_le (by omega), List.append_nil]
        simp [c7, c8, c9, c10, c11s, c11, cBr, cBne]
  -- 6. fe_sqr(T2, T0) -> HH at 1003
  obtain ⟨f6, r6, hHH, h6s, h6hi, pc6, sp6, _, f0_6, ff6, fr6⟩ :=
    maddStep_sqr (fs := fs) (pc := 0x0106) (jalPc := 0x010a) (dw := 1003) (aw := 987)
      (s := (xyzzMaddSeq.drop 25).take 2) (off := 0x00c6#32) (dst := pT2) (a := pT0) (clks := c6)
      hpc hf0 (checkXyzzBlock_of_seq b6 (by decide)) (by decide) (by decide) (by decide)
      (by decide) (by
        rcases fs with ⟨_, ⟨_, r2, _, _, _, _, _, _, _, _, _, _, _, _, _⟩, _, _, _, _, _, _, _⟩
        change r2 = sp at hsp; subst r2; exact ⟨rfl, rfl, rfl⟩)
      j6 (by decide) (xyzz_madd_ret (by simp)) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by simp [c6, hclks, xyzzMaddSeq])
  -- 7. fe_mul_ip(T0, T2) -> HHH at 987
  obtain ⟨f7, r7, hHHH, h7s, h7hi, pc7, sp7, _, f0_7, ff7, fr7⟩ :=
    maddStep_mulIp (fs := f6) (pc := 0x010c) (jalPc := 0x0110) (dw := 987) (bw := 1003)
      (s := (xyzzMaddSeq.drop 28).take 2) (off := 0x00c6#32) (dst := pT0) (b := pT2) (clks := c7)
      pc6 f0_6 (checkXyzzBlock_of_seq b7 (by decide)) (by decide) (by decide) (by decide)
      (by decide) (by
        rcases f6 with ⟨_, ⟨_, r2, _, _, _, _, _, _, _, _, _, _, _, _, _⟩, _, _, _, _, _, _, _⟩
        change r2 = sp at sp6; subst r2; exact ⟨rfl, rfl, rfl⟩)
      j7 (by decide) (xyzz_madd_ret (by simp)) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by simp [c7, hclks, xyzzMaddSeq])
  rw [h6s 987 (by decide) (by decide) (Or.inr (by decide))] at hHHH
  -- 8. fe_mul_ip(ZZ, T2) -> ZZ' at 971
  obtain ⟨f8, r8, hZZ', h8s, h8hi, pc8, sp8, _, f0_8, ff8, fr8⟩ :=
    maddStep_mulIp (fs := f7) (pc := 0x0112) (jalPc := 0x0116) (dw := 971) (bw := 1003)
      (s := (xyzzMaddSeq.drop 31).take 2) (off := 0x00c0#32) (dst := pZZ) (b := pT2) (clks := c8)
      pc7 f0_7 (checkXyzzBlock_of_seq b8 (by decide)) (by decide) (by decide) (by decide)
      (by decide) (by
        rcases f7 with ⟨_, ⟨_, r2, _, _, _, _, _, _, _, _, _, _, _, _, _⟩, _, _, _, _, _, _, _⟩
        change r2 = sp at sp7; subst r2; exact ⟨rfl, rfl, rfl⟩)
      j8 (by decide) (xyzz_madd_ret (by simp)) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by simp [c8, hclks, xyzzMaddSeq])
  rw [h7s 971 (by decide) (by decide) (Or.inr (by decide)),
    h6s 971 (by decide) (by decide) (Or.inr (by decide)),
    h7s 1003 (by decide) (by decide) (Or.inl (by decide))] at hZZ'
  -- 9. fe_mul_ip(T2, X) -> Q at 1003
  obtain ⟨f9, r9, hQ, h9s, h9hi, pc9, sp9, _, f0_9, ff9, fr9⟩ :=
    maddStep_mulIp (fs := f8) (pc := 0x0118) (jalPc := 0x011c) (dw := 1003) (bw := 955)
      (s := (xyzzMaddSeq.drop 34).take 2) (off := 0x00ba#32) (dst := pT2) (b := pX) (clks := c9)
      pc8 f0_8 (checkXyzzBlock_of_seq b9 (by decide)) (by decide) (by decide) (by decide)
      (by decide) (by
        rcases f8 with ⟨_, ⟨_, r2, _, _, _, _, _, _, _, _, _, _, _, _, _⟩, _, _, _, _, _, _, _⟩
        change r2 = sp at sp8; subst r2; exact ⟨rfl, rfl, BitVec.zero_add sp⟩)
      j9 (by decide) (xyzz_madd_ret (by simp)) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by simp [c9, hclks, xyzzMaddSeq])
  rw [h8s 1003 (by decide) (by decide) (Or.inl (by decide)),
    h7s 1003 (by decide) (by decide) (Or.inl (by decide)),
    h8s 955 (by decide) (by decide) (Or.inr (by decide)),
    h7s 955 (by decide) (by decide) (Or.inr (by decide)),
    h6s 955 (by decide) (by decide) (Or.inr (by decide))] at hQ
  -- 10. fe_sqr(X, T1) -> R^2 at 955
  obtain ⟨f10, r10, hR2, h10s, h10hi, pc10, sp10, a10_10, f0_10, ff10, fr10⟩ :=
    maddStep_sqr (fs := f9) (pc := 0x011e) (jalPc := 0x0122) (dw := 955) (aw := 995)
      (s := (xyzzMaddSeq.drop 37).take 2) (off := 0x00ae#32) (dst := pX) (a := pT1) (clks := c10)
      pc9 f0_9 (checkXyzzBlock_of_seq b10 (by decide)) (by decide) (by decide) (by decide)
      (by decide) (by
        rcases f9 with ⟨_, ⟨_, r2, _, _, _, _, _, _, _, _, _, _, _, _, _⟩, _, _, _, _, _, _, _⟩
        change r2 = sp at sp9; subst r2; exact ⟨rfl, BitVec.zero_add sp, rfl⟩)
      j10 (by decide) (xyzz_madd_ret (by simp)) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by simp [c10, hclks, xyzzMaddSeq])
  have hR9 : slotVal f9 995 = slotVal fs 995 := by
    rw [h9s 995 (by decide) (by decide) (Or.inr (by decide)),
      h8s 995 (by decide) (by decide) (Or.inl (by decide)),
      h7s 995 (by decide) (by decide) (Or.inl (by decide)),
      h6s 995 (by decide) (by decide) (Or.inr (by decide))]
  rw [hR9] at hR2
  -- 11. fe_sub_2u(X, X, T0, T2) -> X' at 955
  have ⟨r11s, pc11s⟩ := ptRegSetup_run (endPc := 0x012a) (clks := c11s) pc10
    (checkXyzzBlock_of_seq b11 (by decide)) (by decide) (by decide) (by decide) (by decide)
    (by simp [c11s, hclks, xyzzMaddSeq])
  let f10b := execXyzzBlock0 ((xyzzMaddSeq.drop 40).take 3) f10
  have h10bP := maddRegSetup_pres (fs := f10) (steps := (xyzzMaddSeq.drop 40).take 3) (by decide)
  have h10bR : f10b.getR .x2 = sp ∧ f10b.getR .x10 = pX ∧ f10b.getR .x11 = pX ∧
      f10b.getR .x12 = pT0 ∧ f10b.getR .x13 = pT2 := by
    rcases f10 with ⟨_, ⟨_, q2, _, _, _, _, _, _, _, q10, _, _, _, _, _⟩, _, _, _, _, _, _, _⟩
    change q2 = sp at sp10; change q10 = pX at a10_10; subst q2 q10
    exact ⟨rfl, rfl, BitVec.zero_add sp, rfl, rfl⟩
  obtain ⟨f11, o11, r11, l11, hX', pc11, sp11, _, f0_11, ff11, m11, fr11⟩ :=
    ptJal_fe_sub_2u (fs := f10b) (clks := c11) pc11s h10bR.1 h10bR.2.1 h10bR.2.2.1
      h10bR.2.2.2.1 h10bR.2.2.2.2 ((congrArg BioFifo.entries h10bP.1.1).trans f0_10)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) j11 (by decide) (xyzz_madd_ret (by simp)) (by simp [c11, hclks])
  have h11s : ∀ w, 963 ≤ w → w + 8 ≤ 1011 → slotVal f11 w = slotVal f10 w := fun w h1 h2 => by
    rw [show pX.toNat / 4 = 955 by decide] at m11
    rw [slotVal_eq_of_mem_eq (fs₂ := { f10b with mem := memWriteWords f10b.mem 955 o11 }) m11,
      slotVal_memWriteWords_disj (by omega) (by omega) (Or.inl (by omega)),
      slotVal_eq_of_mem_eq h10bP.2]
  have h11hi : ∀ a : BitVec 10, 1012 ≤ a.toNat → f11.mem a = fs.mem a := fun a ha => by
    rw [m11, show pX.toNat / 4 = 955 by decide, memWriteWords_out (by omega) (by rw [l11]; omega),
      h10bP.2, h10hi a ha, h9hi a ha, h8hi a ha, h7hi a ha, h6hi a ha]
  -- 12. lw a3, 228(sp); srli a3, a3, 1; bne a3, x0, +0x22
  have hSh1 : (((if skipYz then 2#32 else 0#32) ||| (if neg then 1#32 else 0#32)) >>> 1) =
      (if skipYz then 1#32 else 0#32) := by cases skipYz <;> cases neg <;> decide
  have rBr := xyzzRun_block_anyClks 0x012c ((xyzzMaddSeq.drop 44).take 2) cBr f11 pc11
    (by simp [cBr, xyzzMaddSeq, hclks]) rfl (checkXyzzBlock_of_seq bBr (by decide)) (by
      rcases f11 with ⟨_, ⟨_, r2, _, _, _, _, _, _, _, _, _, _, _, _, _⟩, _, _, _, _, _, _, _⟩
      change r2 = sp at sp11; subst r2
      exact ⟨⟨hS.2.2.2.1, hS.2.2.2.2.1⟩, trivial, trivial⟩)
  let f12 := execXyzzBlock0 ((xyzzMaddSeq.drop 44).take 2) f11
  have pc12 : f12.pc = 0x0130#32 :=
    execXyzzBlock0_pc ((xyzzMaddSeq.drop 44).take 2) 0x012c f11 pc11 (by decide) (by decide)
  have hBrObs : blockObs0 0x012c ((xyzzMaddSeq.drop 44).take 2) f11 =
      [ { pc := 0x012c#32, memClass := classifyXyzzMemAccess (some (false, sp + 228#32, 4)),
          status := some .stepped }
      , { pc := 0x012e#32, memClass := .none, status := some .stepped } ] := by
    rcases f11 with ⟨_, ⟨_, r2, _, _, _, _, _, _, _, _, _, _, _, _, _⟩, _, _, _, _, _, _, _⟩
    change r2 = sp at sp11; subst r2; rfl
  have h12fl : f11.mem 1012#10 =
    ((if skipYz then 2#32 else 0#32) ||| (if neg then 1#32 else 0#32)) :=
    (h11hi 1012#10 (by decide)).trans hfl
  have h12st : f12.getR .x2 = sp ∧ f12.getR .x13 = (if skipYz then 1#32 else 0#32) ∧
      f12.f0.entries = [] ∧ F123Eq f12 f11 ∧ f12.mem = f11.mem := by
    rcases f11 with ⟨_, ⟨_, q2, _, _, _, _, _, _, _, _, _, _, _, _, _⟩, _, _, m_, ⟨f0_, _⟩,
      bf1, bf2, bf3⟩
    change q2 = sp at sp11; change f0_ = [] at f0_11; change m_ 1012#10 = _ at h12fl
    subst q2 f0_
    refine ⟨rfl, ?_, rfl, ⟨rfl, rfl, rfl⟩, rfl⟩
    have hraw : f12.getR .x13 = (m_ ((0x0eec#32 + 0xe4#32).extractLsb' 2 10)) >>> 1 := rfl
    rw [hraw, hS.2.2.2.2.2, h12fl, hSh1]
  have rBne := xyzzRun_step1 0x0130 2 (.bne .x13 .x0 0x22#32) cBne f12 pc12 sBne
    (fun _ _ _ h => by cases h) trivial
  have hEndEq : execXyzzOp cBne (.bne .x13 .x0 0x22#32) 2 f12 =
      { f12 with pc := if skipYz then 0x0152#32 else 0x0132#32 } := by
    change { f12 with pc := if (f12.getR .x13 != 0#32) = true then (f12.pc + 0x22#32) &&& ~~~1#32
      else (f12.pc + 2#32) &&& ~~~1#32 } = _
    rw [pc12, h12st.2.1]; cases skipYz <;> congr 1
  rw [hEndEq] at rBne
  let fEnd : XyzzFastState := { f12 with pc := if skipYz then 0x0152#32 else 0x0132#32 }
  have hfull0 := (((((((r6.trans r7).trans r8).trans r9).trans r10).trans r11s).trans r11).trans
    rBr).trans rBne
  have hfull : XyzzRun xyzzMaddPcs1b xyzzMaddObs1b fs clks fEnd := xyzzRun_cast hfull0
    (by dsimp only [xyzzMaddPcs1b, blockPcs, xyzzMaddSeq, List.drop_succ_cons, List.drop_zero,
          List.take_succ_cons, List.take_zero]
        simp only [List.append_assoc, List.cons_append, List.nil_append]; rfl)
    (by rw [hBrObs]
        dsimp only [xyzzMaddObs1b, blockPcs, xyzzMaddSeq, List.drop_succ_cons, List.drop_zero,
          List.take_succ_cons, List.take_zero, List.map_cons, List.map_nil, fastOpObs]
        simp only [List.append_assoc, List.cons_append, List.nil_append]; rfl)
    hSplit.symm
  have hmEnd : fEnd.mem = f11.mem := h12st.2.2.2.2
  have hEndT0 : slotVal fEnd 987 = slotVal f7 987 := by
    rw [slotVal_eq_of_mem_eq hmEnd, h11s 987 (by decide) (by decide),
      h10s 987 (by decide) (by decide) (Or.inl (by decide)),
      h9s 987 (by decide) (by decide) (Or.inr (by decide)),
      h8s 987 (by decide) (by decide) (Or.inl (by decide))]
  have hEndT2 : slotVal fEnd 1003 = slotVal f9 1003 := by
    rw [slotVal_eq_of_mem_eq hmEnd, h11s 1003 (by decide) (by decide),
      h10s 1003 (by decide) (by decide) (Or.inl (by decide))]
  have hXEnd : slotVal fEnd 955 % p256 =
      fpSub (fpSub (slotVal f10 955) (slotVal fEnd 987))
        (fpAdd (slotVal fEnd 1003) (slotVal fEnd 1003)) := by
    rw [show pX.toNat / 4 = 955 by decide, show pT0.toNat / 4 = 987 by decide,
      show pT2.toNat / 4 = 1003 by decide, slotVal_eq_of_mem_eq (w := 955) h10bP.2,
      slotVal_eq_of_mem_eq (w := 987) h10bP.2, slotVal_eq_of_mem_eq (w := 1003) h10bP.2,
      h10s 987 (by decide) (by decide) (Or.inl (by decide)),
      h9s 987 (by decide) (by decide) (Or.inr (by decide)),
      h8s 987 (by decide) (by decide) (Or.inl (by decide)),
      h10s 1003 (by decide) (by decide) (Or.inl (by decide))] at hX'
    rw [slotVal_eq_of_mem_eq hmEnd, hEndT0, hEndT2]; exact hX'
  refine ⟨fEnd, slotVal f6 1003, slotVal f10 955, hfull, hHH,
    by rw [hEndT0]; exact hHHH,
    by rw [slotVal_eq_of_mem_eq hmEnd, h11s 971 (by decide) (by decide),
           h10s 971 (by decide) (by decide) (Or.inl (by decide)),
           h9s 971 (by decide) (by decide) (Or.inr (by decide))]; exact hZZ',
    by rw [hEndT2]; exact hQ, hR2, hXEnd,
    by rw [slotVal_eq_of_mem_eq hmEnd, h11s 963 (by decide) (by decide),
           h10s 963 (by decide) (by decide) (Or.inl (by decide)),
           h9s 963 (by decide) (by decide) (Or.inr (by decide)),
           h8s 963 (by decide) (by decide) (Or.inr (by decide)),
           h7s 963 (by decide) (by decide) (Or.inr (by decide)),
           h6s 963 (by decide) (by decide) (Or.inr (by decide))],
    by rw [slotVal_eq_of_mem_eq hmEnd, h11s 979 (by decide) (by decide),
           h10s 979 (by decide) (by decide) (Or.inl (by decide)),
           h9s 979 (by decide) (by decide) (Or.inr (by decide)),
           h8s 979 (by decide) (by decide) (Or.inl (by decide)),
           h7s 979 (by decide) (by decide) (Or.inr (by decide)),
           h6s 979 (by decide) (by decide) (Or.inr (by decide))],
    by rw [slotVal_eq_of_mem_eq hmEnd, h11s 995 (by decide) (by decide),
           h10s 995 (by decide) (by decide) (Or.inl (by decide)), hR9],
    rfl, h12st.1, h12st.2.2.1,
    madd_f123_tr h12st.2.2.2.1 (madd_f123_tr ff11 (madd_f123_tr h10bP.1.2 (madd_f123_tr ff10
      (madd_f123_tr ff9 (madd_f123_tr ff8 (madd_f123_tr ff7 ff6)))))),
    by rw [hmEnd, h11hi 1014#10 (by decide)]; exact hraMem,
    hmEnd.symm ▸ fr11.trans (h10bP.2 ▸ fr10.trans (fr9.trans (fr8.trans (fr7.trans fr6))))⟩

/-! ## 5. `xyzz_madd` Part 2 (`0x0132..0x0150`, `2,784` steps) & Epilogue (`0x0152..0x0154`) -/

private theorem xyzz_madd_part2 {fs : XyzzFastState} {ra : BitVec 32} {clks : List (BitVec 30)}
    (hpc : fs.pc = 0x0132#32) (hsp : fs.getR .x2 = 0x0eec#32) (hf0 : fs.f0.entries = [])
    (hraMem : fs.mem 1014#10 = ra) (hclks : clks.length = 2784) :
    let sp : BitVec 32 := 0x0eec#32
    ∃ (fs' : XyzzFastState) (qmx rqm yhhh : Nat),
      XyzzRun xyzzMaddPcs2 xyzzMaddObs2 fs clks fs' ∧
      slotVal fs' 979 % p256 = montMul (slotVal fs 979) (slotVal fs 987) ∧
      qmx % p256 = fpSub (slotVal fs 1003) (slotVal fs 955) ∧
      rqm % p256 = montMul (slotVal fs 995) qmx ∧
      yhhh % p256 = montMul (slotVal fs 963) (slotVal fs 987) ∧
      slotVal fs' 963 % p256 = fpSub rqm yhhh ∧
      slotVal fs' 955 = slotVal fs 955 ∧ slotVal fs' 971 = slotVal fs 971 ∧
      fs'.pc = 0x0152#32 ∧ fs'.getR .x2 = sp ∧ fs'.f0.entries = [] ∧
      F123Eq fs' fs ∧ fs'.mem 1014#10 = ra ∧ XyzzPtFrame fs'.mem fs.mem := by
  intro sp
  let pX := sp; let pY := sp + 32#32; let pZZZ := sp + 96#32
  let pT0 := sp + 128#32; let pT1 := sp + 160#32; let pT2 := sp + 192#32
  have h0 : checkXyzzSeq 0x00d2 (xyzzMaddSeq.drop 0) = true := xyzzMaddSeq_chk
  have ⟨_, r⟩ := checkXyzzSeq_split_drop (n := 47) (pc' := 0x0132) h0 rfl
  have ⟨b12, r⟩ := checkXyzzSeq_split_drop (n := 2) (pc' := 0x0136) r rfl
  have ⟨j12, r⟩ := checkXyzzSeq_step_drop (sz := 2) (op := .jal .x1 0x00a0#32) (pc' :=
    0x0138) r rfl rfl
  have ⟨b13, r⟩ := checkXyzzSeq_split_drop (n := 3) (pc' := 0x013e) r rfl
  have ⟨j13, r⟩ := checkXyzzSeq_step_drop (sz := 2) (op := .jal .x1 0x02fa#32) (pc' :=
    0x0140) r rfl rfl
  have ⟨b14, r⟩ := checkXyzzSeq_split_drop (n := 2) (pc' := 0x0144) r rfl
  have ⟨j14, r⟩ := checkXyzzSeq_step_drop (sz := 2) (op := .jal .x1 0x0092#32) (pc' :=
    0x0146) r rfl rfl
  have ⟨b15, r⟩ := checkXyzzSeq_split_drop (n := 2) (pc' := 0x014a) r rfl
  have ⟨j15, r⟩ := checkXyzzSeq_step_drop (sz := 2) (op := .jal .x1 0x008c#32) (pc' :=
    0x014c) r rfl rfl
  have ⟨b16, r⟩ := checkXyzzSeq_split_drop (n := 2) (pc' := 0x0150) r rfl
  have ⟨j16, _⟩ := checkXyzzSeq_step_drop (sz := 2) (op := .jal .x1 0x02e8#32) (pc' :=
    0x0152) r rfl rfl
  let c12 := clks.take 819; let c13 := (clks.drop 819).take 164
  let c14 := (clks.drop 983).take 819; let c15 := (clks.drop 1802).take 819
  let c16 := clks.drop 2621
  have hSplit : clks = c12 ++ c13 ++ c14 ++ c15 ++ c16 := by
    calc clks = c12 ++ clks.drop 819 := (List.take_append_drop 819 clks).symm
      _ = _ := by
        rw [xyzz_drop_cut clks 819 164, xyzz_drop_cut clks 983 819, xyzz_drop_cut clks 1802 819]
        simp [c13, c14, c15, c16]
  -- 12. fe_mul_ip(ZZZ, T0) -> ZZZ' at 979
  obtain ⟨f12, r12, hZZZ', h12s, h12hi, pc12, sp12, _, f0_12, ff12, fr12⟩ :=
    maddStep_mulIp (fs := fs) (pc := 0x0132) (jalPc := 0x0136) (dw := 979) (bw := 987)
      (s := (xyzzMaddSeq.drop 47).take 2) (off := 0x00a0#32) (dst := pZZZ) (b := pT0) (clks := c12)
      hpc hf0 (checkXyzzBlock_of_seq b12 (by decide)) (by decide) (by decide) (by decide)
      (by decide) (by
        rcases fs with ⟨_, ⟨_, r2, _, _, _, _, _, _, _, _, _, _, _, _, _⟩, _, _, _, _, _, _, _⟩
        change r2 = sp at hsp; subst r2; exact ⟨rfl, rfl, rfl⟩)
      j12 (by decide) (xyzz_madd_ret (by simp)) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by simp [c12, hclks, xyzzMaddSeq])
  -- 13. fe_sub(T2, T2, X) -> Q - X' at 1003
  obtain ⟨f13, r13, hQmx, h13s, h13hi, pc13, sp13, _, f0_13, ff13, fr13⟩ :=
    maddStep_sub (fs := f12) (pc := 0x0138) (jalPc := 0x013e) (dw := 1003) (aw := 1003) (bw := 955)
      (s := (xyzzMaddSeq.drop 50).take 3) (off := 0x02fa#32) (dst := pT2) (a := pT2) (b := pX)
      (clks := c13) pc12 f0_12 (checkXyzzBlock_of_seq b13 (by decide)) (by decide) (by decide)
      (by decide) (by decide) (by
        rcases f12 with ⟨_, ⟨_, r2, _, _, _, _, _, _, _, _, _, _, _, _, _⟩, _, _, _, _, _, _, _⟩
        change r2 = sp at sp12; subst r2; exact ⟨rfl, rfl, BitVec.zero_add pT2, BitVec.zero_add sp⟩)
      j13 (by decide) (xyzz_madd_ret (by simp)) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by simp [c13, hclks, xyzzMaddSeq])
  rw [h12s 1003 (by decide) (by decide) (Or.inl (by decide)),
    h12s 955 (by decide) (by decide) (Or.inr (by decide))] at hQmx
  -- 14. fe_mul_ip(T1, T2) -> R*(Q - X') at 995
  obtain ⟨f14, r14, hRqm, h14s, h14hi, pc14, sp14, _, f0_14, ff14, fr14⟩ :=
    maddStep_mulIp (fs := f13) (pc := 0x0140) (jalPc := 0x0144) (dw := 995) (bw := 1003)
      (s := (xyzzMaddSeq.drop 54).take 2) (off := 0x0092#32) (dst := pT1) (b := pT2) (clks := c14)
      pc13 f0_13 (checkXyzzBlock_of_seq b14 (by decide)) (by decide) (by decide) (by decide)
      (by decide) (by
        rcases f13 with ⟨_, ⟨_, r2, _, _, _, _, _, _, _, _, _, _, _, _, _⟩, _, _, _, _, _, _, _⟩
        change r2 = sp at sp13; subst r2; exact ⟨rfl, rfl, rfl⟩)
      j14 (by decide) (xyzz_madd_ret (by simp)) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by simp [c14, hclks, xyzzMaddSeq])
  rw [h13s 995 (by decide) (by decide) (Or.inr (by decide)),
    h12s 995 (by decide) (by decide) (Or.inl (by decide))] at hRqm
  -- 15. fe_mul_ip(Y, T0) -> Y*HHH at 963
  obtain ⟨f15, r15, hYhhh, h15s, h15hi, pc15, sp15, a10_15, f0_15, ff15, fr15⟩ :=
    maddStep_mulIp (fs := f14) (pc := 0x0146) (jalPc := 0x014a) (dw := 963) (bw := 987)
      (s := (xyzzMaddSeq.drop 57).take 2) (off := 0x008c#32) (dst := pY) (b := pT0) (clks := c15)
      pc14 f0_14 (checkXyzzBlock_of_seq b15 (by decide)) (by decide) (by decide) (by decide)
      (by decide) (by
        rcases f14 with ⟨_, ⟨_, r2, _, _, _, _, _, _, _, _, _, _, _, _, _⟩, _, _, _, _, _, _, _⟩
        change r2 = sp at sp14; subst r2; exact ⟨rfl, rfl, rfl⟩)
      j15 (by decide) (xyzz_madd_ret (by simp)) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by simp [c15, hclks, xyzzMaddSeq])
  rw [h14s 963 (by decide) (by decide) (Or.inr (by decide)),
    h13s 963 (by decide) (by decide) (Or.inr (by decide)),
    h12s 963 (by decide) (by decide) (Or.inr (by decide)),
    h14s 987 (by decide) (by decide) (Or.inr (by decide)),
    h13s 987 (by decide) (by decide) (Or.inr (by decide)),
    h12s 987 (by decide) (by decide) (Or.inl (by decide))] at hYhhh
  -- 16. fe_sub(Y, T1, Y) -> Y' at 963
  obtain ⟨f16, r16, hY', h16s, h16hi, pc16, sp16, _, f0_16, ff16, fr16⟩ :=
    maddStep_sub (fs := f15) (pc := 0x014c) (jalPc := 0x0150) (dw := 963) (aw := 995) (bw := 963)
      (s := (xyzzMaddSeq.drop 60).take 2) (off := 0x02e8#32) (dst := pY) (a := pT1) (b := pY)
      (clks := c16) pc15 f0_15 (checkXyzzBlock_of_seq b16 (by decide)) (by decide) (by decide)
      (by decide) (by decide) (by
        rcases f15 with ⟨_, ⟨_, r2, _, _, _, _, _, _, _, r10, _, _, _, _, _⟩, _, _, _, _, _, _, _⟩
        change r2 = sp at sp15; change r10 = pY at a10_15; subst r2 r10
        exact ⟨rfl, rfl, rfl, BitVec.zero_add pY⟩)
      j16 (by decide) (xyzz_madd_ret (by simp)) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by simp [c16, hclks, xyzzMaddSeq])
  rw [h15s 995 (by decide) (by decide) (Or.inl (by decide))] at hY'
  have hfull : XyzzRun xyzzMaddPcs2 xyzzMaddObs2 fs clks f16 :=
    xyzzRun_cast ((((r12.trans r13).trans r14).trans r15).trans r16)
      (by dsimp only [xyzzMaddPcs2, blockPcs, xyzzMaddSeq, List.drop_succ_cons, List.drop_zero,
            List.take_succ_cons, List.take_zero]
          simp only [List.append_assoc, List.cons_append, List.nil_append]; rfl)
      (by dsimp only [xyzzMaddObs2, blockPcs, xyzzMaddSeq, List.drop_succ_cons, List.drop_zero,
            List.take_succ_cons, List.take_zero, List.map_cons, List.map_nil]
          simp only [List.append_assoc, List.cons_append, List.nil_append]; rfl)
      hSplit.symm
  refine ⟨f16, slotVal f13 1003, slotVal f14 995, slotVal f15 963, hfull,
    by rw [h16s 979 (by decide) (by decide) (Or.inl (by decide)),
           h15s 979 (by decide) (by decide) (Or.inl (by decide)),
           h14s 979 (by decide) (by decide) (Or.inr (by decide)),
           h13s 979 (by decide) (by decide) (Or.inr (by decide))]; exact hZZZ',
    hQmx, hRqm, hYhhh, hY',
    by rw [h16s 955 (by decide) (by decide) (Or.inr (by decide)),
           h15s 955 (by decide) (by decide) (Or.inr (by decide)),
           h14s 955 (by decide) (by decide) (Or.inr (by decide)),
           h13s 955 (by decide) (by decide) (Or.inr (by decide)),
           h12s 955 (by decide) (by decide) (Or.inr (by decide))],
    by rw [h16s 971 (by decide) (by decide) (Or.inl (by decide)),
           h15s 971 (by decide) (by decide) (Or.inl (by decide)),
           h14s 971 (by decide) (by decide) (Or.inr (by decide)),
           h13s 971 (by decide) (by decide) (Or.inr (by decide)),
           h12s 971 (by decide) (by decide) (Or.inr (by decide))],
    pc16, sp16, f0_16,
    madd_f123_tr ff16 (madd_f123_tr ff15 (madd_f123_tr ff14 (madd_f123_tr ff13 ff12))),
    (h16hi 1014#10 (by decide)).trans ((h15hi 1014#10 (by decide)).trans
      ((h14hi 1014#10 (by decide)).trans ((h13hi 1014#10 (by decide)).trans
        ((h12hi 1014#10 (by decide)).trans hraMem)))),
    fr16.trans (fr15.trans (fr14.trans (fr13.trans fr12)))⟩

private theorem xyzz_madd_epil {fs : XyzzFastState} {ra : BitVec 32} {clks : List (BitVec 30)}
    (hpc : fs.pc = 0x0152#32) (hsp : fs.getR .x2 = 0x0eec#32) (hf0 : fs.f0.entries = [])
    (hraMem : fs.mem 1014#10 = ra) (hret : ValidRetPc ra) (hclks : clks.length = 2) :
    ∃ fs' : XyzzFastState,
      XyzzRun xyzzMaddPcsEpil xyzzMaddObsEpil fs clks fs' ∧
      fs'.pc = ra ∧ fs'.getR .x1 = ra ∧ fs'.getR .x2 = 0x0eec#32 ∧ fs'.f0.entries = [] ∧
      F123Eq fs' fs ∧ fs'.mem = fs.mem := by
  have h0 : checkXyzzSeq 0x00d2 (xyzzMaddSeq.drop 0) = true := xyzzMaddSeq_chk
  have ⟨_, r⟩ := checkXyzzSeq_split_drop (n := 63) (pc' := 0x0152) h0 rfl
  have ⟨sLw, r⟩ := checkXyzzSeq_step_drop (sz := 2) (op := .lw .x1 .x2 0xec#32) (pc' :=
    0x0154) r rfl rfl
  have ⟨sRet, _⟩ := checkXyzzSeq_step_drop (sz := 2) (op := .jalr .x0 .x1 0#32) (pc' :=
    0x0156) r rfl rfl
  rcases clks with _ | ⟨c0, _ | ⟨c1, _ | ⟨_, _⟩⟩⟩
  · simp at hclks
  · simp at hclks
  · have hEx := madd_slots.1
    have rLw := xyzzRun_step1 0x0152 2 (.lw .x1 .x2 0xec#32) c0 fs hpc sLw
      (fun _ _ _ h =>
        by cases h) (by dsimp only [fastOpReady]; rw [hsp]; exact ⟨hEx.2.1, hEx.2.2.1⟩)
    let f1 := execXyzzOp c0 (.lw .x1 .x2 0xec#32) 2 fs
    have hf1 : f1.pc = 0x0154#32 ∧ f1.getR .x1 = ra ∧ f1.getR .x2 = 0x0eec#32 ∧
        f1.f0.entries = [] ∧ F123Eq f1 fs ∧ f1.mem = fs.mem := by
      rcases fs with ⟨pc_, ⟨_, r2, _, _, _, _, _, _, _, _, _, _, _, _, _⟩, _, _, m_, ⟨f0_, _⟩,
        bf1, bf2, bf3⟩
      change pc_ = 0x0152#32 at hpc; change r2 = 0x0eec#32 at hsp
      change f0_ = [] at hf0; change m_ 1014#10 = ra at hraMem
      subst pc_ r2 f0_
      refine ⟨by change (0x0152#32 + 2#32) &&& ~~~1#32 = 0x0154#32; decide,
        by change m_ ((0x0eec#32 + 0xec#32).extractLsb' 2 10) = ra; rw [hEx.2.2.2]; exact hraMem,
        rfl, rfl, ⟨rfl, rfl, rfl⟩, rfl⟩
    have rRet := xyzzRun_jr_eq (r := .x1) (tgt := ra) (clk := c1) hf1.1 hf1.2.1 hret sRet
    have hLwObs : fastOpObs 0x0152#32 (.lw .x1 .x2 0xec#32) fs =
        { pc := 0x0152#32, memClass := classifyXyzzMemAccess (some (false, 0x0eec#32 + 236#32, 4))
          status := some .stepped } := by
      change XyzzObsStepClass.mk 0x0152#32
        (classifyXyzzMemAccess (some (false, fs.getR .x2 + 236#32, 4))) (some .stepped) = _
      rw [hsp]
    exact ⟨{ f1 with pc := ra }, xyzzRun_cast (rLw.trans rRet) rfl (by rw [hLwObs]; rfl) rfl,
      rfl, hf1.2.1, hf1.2.2.1, hf1.2.2.2.1, hf1.2.2.2.2.1, hf1.2.2.2.2.2⟩
  · simp at hclks

/-! ## 6. Headline `xyzz_madd` Specification (`9,289` / `6,505` Steps) -/

/-- **Exact `xyzz_madd` (`0x00d2..0x0154`) Contract:**
Adds signed comb column `(isHi, j)` of `B[0..7]` from `.rodata` `tbl_2x4` to the Montgomery
XYZZ accumulator at `0..127(sp)` (`sp = 0x0eec`):
- Always computes `(X', ZZ')` matching `xyzzMaddMont P x2 y2Eff` (mod `p256`),
- When `skipYz = (!isHi && j == 0) = false`, computes full `XyzzPtModEq (fsXyzzPt fs')
  (xyzzMaddMont P x2 y2Eff)`,
- Preserves `sp`, `ra`, `F123Eq`, `f0.entries = []`, and `XyzzPtFrame`, with a 100%
  secret-independent observation trace `xyzzMaddObs isHi skipYz`. -/
theorem xyzz_madd_spec {fs : XyzzFastState} {isHi : Bool} {j : Nat} {ra : BitVec 32}
    {clks : List (BitVec 30)}
    (hpc : fs.pc = 0x00d2#32) (hsp : fs.getR .x2 = 0x0eec#32)
    (ha0 : fs.getR .x10 = if isHi then 1#32 else 0#32) (hra : fs.getR .x1 = ra)
    (hf0 : fs.f0.entries = []) (hro : FsRodataLoaded fs.mem)
    (hjMem : fs.mem 1011#10 = BitVec.ofNat 32 j) (hj : j < 32) (hret : ValidRetPc ra)
    (hclks : clks.length = if !isHi && j == 0 then 6505 else 9289) :
    let P := fsXyzzPt fs
    let bVal := xyzzWordsVal (fsReadWords fs 1016 8)
    let neg := getColNeg bVal isHi j
    let idx := getColIdx bVal isHi j
    let x2W := 695 + (if isHi then 128 else 0) + 16 * idx
    let x2 := slotVal fs x2W
    let y2 := slotVal fs (x2W + 8)
    let y2Eff := if neg then p256 - y2 else y2
    let skipYz := !isHi && j == 0
    let res := xyzzMaddMont P x2 y2Eff
    ∃ fs' : XyzzFastState,
      XyzzRun (xyzzMaddPcs skipYz) (xyzzMaddObs isHi skipYz) fs clks fs' ∧
      slotVal fs' 955 % p256 = res.X % p256 ∧
      slotVal fs' 971 % p256 = res.ZZ % p256 ∧
      (skipYz = false → XyzzPtModEq (fsXyzzPt fs') res) ∧
      fs'.pc = ra ∧ fs'.getR .x1 = ra ∧ fs'.getR .x2 = 0x0eec#32 ∧ fs'.f0.entries = [] ∧
      F123Eq fs' fs ∧ XyzzPtFrame fs'.mem fs.mem := by
  intro P bVal neg idx x2W x2 y2 y2Eff skipYz res
  let c1a := clks.take 2164
  let c1b := (clks.drop 2164).take 4339
  have hc1a : c1a.length = 2164 := by
    dsimp only [c1a]; rw [List.length_take, hclks]; cases (!isHi && j == 0) <;> simp
  have hc1b : c1b.length = 4339 := by
    dsimp only [c1b]; rw [List.length_take, List.length_drop, hclks]
    cases (!isHi && j == 0) <;> simp
  obtain ⟨f1a, u2, s2, r1a, hU2, hH, hS2, hR, hX1a, hY1a, hZZ1a, hZZZ1a, pc1a, sp1a, f0_1a,
    ff1a, hfl1a, hra1a, fr1a⟩ :=
    xyzz_madd_part1a (clks := c1a) hpc hsp ha0 hra hf0 hro hjMem hj hc1a
  obtain ⟨f1b, hh, r2, r1b, hHH, hHHH, hZZ', hQ, hR2, hX', hY1b, hZZZ1b, hR1b, pc1b, sp1b,
    f0_1b, ff1b, hra1b, fr1b⟩ :=
    xyzz_madd_part1b (fs := f1a) (neg := neg) (skipYz := skipYz) (clks := c1b)
      pc1a sp1a f0_1a hfl1a hra1a hc1b
  have hAlg := xyzzMadd_alg_bridge P x2 y2Eff u2 (slotVal f1a 987) s2 (slotVal f1a 995)
    hh (slotVal f1b 987) (slotVal f1b 971) (slotVal f1b 1003) r2 (slotVal f1b 955)
    hU2 hH hS2 hR hHH hHHH (by rw [← hZZ1a]; exact hZZ') (by rw [← hX1a]; exact hQ) hR2 hX'
  cases hSk : skipYz with
  | true =>
    have hclksT : clks.length = 6505 := by simpa [skipYz, hSk] using hclks
    let cE := clks.drop 6503
    have hSplit : clks = c1a ++ c1b ++ cE := by
      calc clks = c1a ++ clks.drop 2164 := (List.take_append_drop 2164 clks).symm
        _ = _ := by rw [xyzz_drop_cut clks 2164 4339]; simp [c1b, cE]
    have hcE : cE.length = 2 := by dsimp only [cE]; rw [List.length_drop, hclksT]
    rw [hSk] at pc1b
    obtain ⟨fE, rE, pcE, raE, spE, f0E, ffE, mE⟩ :=
      xyzz_madd_epil (fs := f1b) (clks := cE) pc1b sp1b f0_1b hra1b hret hcE
    have hfull : XyzzRun (xyzzMaddPcs true) (xyzzMaddObs isHi true) fs clks fE :=
      xyzzRun_cast ((r1a.trans r1b).trans rE)
        (by dsimp only [xyzzMaddPcs]; simp only [↓reduceIte, List.append_nil])
        (by dsimp only [xyzzMaddObs]; simp only [↓reduceIte, List.append_nil]) hSplit.symm
    exact ⟨fE, hfull, by rw [slotVal_eq_of_mem_eq mE]; exact hAlg.1,
      by rw [slotVal_eq_of_mem_eq mE]; exact hAlg.2.1, fun h => absurd h (by decide),
      pcE, raE, spE, f0E,
      ⟨ffE.1.trans (ff1b.1.trans ff1a.1), ffE.2.1.trans (ff1b.2.1.trans ff1a.2.1),
       ffE.2.2.trans (ff1b.2.2.trans ff1a.2.2)⟩, mE.symm ▸ fr1b.trans fr1a⟩
  | false =>
    have hclksF : clks.length = 9289 := by simpa [skipYz, hSk] using hclks
    let c2 := (clks.drop 6503).take 2784
    let cE := clks.drop 9287
    have hSplit : clks = c1a ++ c1b ++ c2 ++ cE := by
      calc clks = c1a ++ clks.drop 2164 := (List.take_append_drop 2164 clks).symm
        _ = c1a ++ c1b ++ clks.drop 6503 := by rw [xyzz_drop_cut clks 2164 4339]; simp [c1b]
        _ = _ := by rw [xyzz_drop_cut clks 6503 2784]; simp [c2, cE]
    have hc2 : c2.length = 2784 := by
      dsimp only [c2]; rw [List.length_take, List.length_drop, hclksF]; simp
    have hcE : cE.length = 2 := by dsimp only [cE]; rw [List.length_drop, hclksF]
    rw [hSk] at pc1b
    obtain ⟨f2, qmx, rqm, yhhh, r2, hZZZ', hQmx, hRqm, hYhhh, hY', hX2, hZZ2, pc2, sp2, f0_2,
      ff2, hra2, fr2⟩ := xyzz_madd_part2 (fs := f1b) (clks := c2) pc1b sp1b f0_1b hra1b hc2
    obtain ⟨fE, rE, pcE, raE, spE, f0E, ffE, mE⟩ :=
      xyzz_madd_epil (fs := f2) (clks := cE) pc2 sp2 f0_2 hra2 hret hcE
    have hfull : XyzzRun (xyzzMaddPcs false) (xyzzMaddObs isHi false) fs clks fE :=
      xyzzRun_cast (((r1a.trans r1b).trans r2).trans rE) rfl rfl hSplit.symm
    have hMod : XyzzPtModEq (fsXyzzPt fE) res := by
      have h1 : fsXyzzPt fE = ⟨slotVal f1b 955, slotVal f2 963, slotVal f1b 971, slotVal f2 979⟩ :=
        by
        unfold fsXyzzPt
        rw [slotVal_eq_of_mem_eq mE, slotVal_eq_of_mem_eq mE, slotVal_eq_of_mem_eq mE,
          slotVal_eq_of_mem_eq mE, hX2, hZZ2]
      rw [h1]
      exact hAlg.2.2 (slotVal f2 979) qmx rqm yhhh (slotVal f2 963)
        (by rw [← hZZZ1a, ← hZZZ1b]; exact hZZZ') hQmx (by rw [← hR1b]; exact hRqm)
        (by rw [← hY1a, ← hY1b]; exact hYhhh) hY'
    exact ⟨fE, hfull, hMod.1, hMod.2.2.1, fun _ => hMod, pcE, raE, spE, f0E,
      ⟨ffE.1.trans (ff2.1.trans (ff1b.1.trans ff1a.1)),
       ffE.2.1.trans (ff2.2.1.trans (ff1b.2.1.trans ff1a.2.1)),
       ffE.2.2.trans (ff2.2.2.trans (ff1b.2.2.trans ff1a.2.2))⟩,
      mE.symm ▸ fr2.trans (fr1b.trans fr1a)⟩

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.XyzzEcdsa1Bio
