/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.XyzzEcdsa1Bio.FeMul
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.XyzzEcdsa1Bio.FieldSub2u
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.XyzzEcdsa1Bio.FieldCneg
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.XyzzEcdsa1Bio.CurveBridge
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.XyzzEcdsa1Bio.SeqCert

/-!
# XYZZ 7M+2S Point Doubling `xyzz_dbl` & Reusable Call Kit (`P256.XyzzEcdsa1Bio.PointDbl`)

Provides:
1. Shared Phase-1 stack frame predicate `XyzzPtFrame`, 8-word slot value `slotVal`,
   Montgomery XYZZ point view `fsXyzzPt`, and reusable `jal`-plus-subroutine combinators
   (`ptJalFeAdd`, `ptJalFeSub`, `ptJalFeSub2u`, `ptJalFeCnegP`, `ptJalFeMul`, `ptJalFeMulIp`,
   `ptJalFeSqr`) at `sp = 0x0eec`.
2. Single-pass `checkXyzzSeq` certificate and exact `XyzzRun` + mod-`p256` correctness contract
   `xyzz_dbl_spec` for `xyzz_dbl` (`0x0054..0x00d0`, `8,757` steps).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.XyzzEcdsa1Bio

open LeanQbe.T.Examples.FiatCrypto.P256Ecc
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.Verify1Bio

@[expose] public section

/-! ## 1. Phase-1 Stack Slot Helpers, Frame Predicate, & Modular Congruence -/

/-- Value of the 8-word little-endian field element at word index `w` in `fs.mem`. -/
noncomputable def slotVal (fs : XyzzFastState) (w : Nat) : Nat :=
  xyzzWordsVal (fsReadWords fs w 8)

/-- Phase-1 XYZZ point `(X, Y, ZZ, ZZZ)` stored at `0(sp)..127(sp)` (`sp = 0x0eec`, word `955`). -/
noncomputable def fsXyzzPt (fs : XyzzFastState) : XyzzPt :=
  ⟨slotVal fs 955, slotVal fs 963, slotVal fs 971, slotVal fs 979⟩

/-- Mod-`p256` coordinate congruence of two `XyzzPt`s. -/
def XyzzPtModEq (P Q : XyzzPt) : Prop :=
  P.X % p256 = Q.X % p256 ∧ P.Y % p256 = Q.Y % p256 ∧
  P.ZZ % p256 = Q.ZZ % p256 ∧ P.ZZZ % p256 = Q.ZZZ % p256

/-- Phase-1 memory frame: preserves `.text`/`.rodata` (`0..950`), word `951`, `j` (`1011`),
`start_cycle` (`1015`), and `B[0..7]` (`1016..1023`). -/
def XyzzPtFrame (m₁ m₀ : BitVec 10 → BitVec 32) : Prop :=
  ∀ a : BitVec 10, a.toNat < 952 ∨ a.toNat = 1011 ∨ 1015 ≤ a.toNat → m₁ a = m₀ a

theorem XyzzPtFrame.refl (m : BitVec 10 → BitVec 32) : XyzzPtFrame m m := fun _ _ => rfl

theorem XyzzPtFrame.trans {m₂ m₁ m₀ : BitVec 10 → BitVec 32}
    (h1 : XyzzPtFrame m₂ m₁) (h2 : XyzzPtFrame m₁ m₀) : XyzzPtFrame m₂ m₀ :=
  fun a ha => (h1 a ha).trans (h2 a ha)

theorem xyzzPtFrame_writeWords {m : BitVec 10 → BitVec 32} {w : Nat} {vs : List (BitVec 32)}
    (hlo : 952 ≤ w) (hhi : w + vs.length ≤ 1011) :
    XyzzPtFrame (memWriteWords m w vs) m := fun _ ha =>
  memWriteWords_out (by omega) (by rcases ha with h | h | h <;> omega)

theorem xyzzPtFrame_writeWord_ctrl {m : BitVec 10 → BitVec 32} {w : Nat} {v : BitVec 32}
    (hw : w = 1012 ∨ w = 1013 ∨ w = 1014) :
    XyzzPtFrame (fun a => if a == BitVec.ofNat 10 w then v else m a) m := by
  intro a ha
  have hne : a ≠ BitVec.ofNat 10 w := by
    intro h; have hn := congrArg BitVec.toNat h
    simp only [BitVec.toNat_ofNat] at hn
    rcases ha with h1 | h1 | h1 <;> rcases hw with rfl | rfl | rfl <;> omega
  simp [beq_false_of_ne hne]

theorem slotVal_memWriteWords_same {fs : XyzzFastState} {w : Nat} {vs : List (BitVec 32)}
    (hlen : vs.length = 8) (hfit : w + 8 ≤ 1024) :
    slotVal { fs with mem := memWriteWords fs.mem w vs } w = xyzzWordsVal vs := by
  unfold slotVal
  have h := fsReadWords_memWriteWords_same fs w vs (by omega)
  rw [hlen] at h; exact congrArg xyzzWordsVal h

theorem slotVal_memWriteWords_disj {fs : XyzzFastState} {r w : Nat} {vs : List (BitVec 32)}
    (hr : r + 8 ≤ 1024) (hw : w + vs.length ≤ 1024) (hdisj : w + vs.length ≤ r ∨ r + 8 ≤ w) :
    slotVal { fs with mem := memWriteWords fs.mem w vs } r = slotVal fs r := by
  unfold slotVal
  exact congrArg xyzzWordsVal (fsReadWords_memWriteWords_disjoint fs r 8 w vs hr hw hdisj)

theorem slotVal_congr {fs₁ fs₂ : XyzzFastState} {w : Nat}
    (h : ∀ k < 8, fs₁.mem (BitVec.ofNat 10 (w + k)) = fs₂.mem (BitVec.ofNat 10 (w + k))) :
    slotVal fs₁ w = slotVal fs₂ w :=
  congrArg xyzzWordsVal (fsReadWords_congr h)

theorem slotVal_eq_of_mem_eq {fs₁ fs₂ : XyzzFastState} {w : Nat} (hm : fs₁.mem = fs₂.mem) :
    slotVal fs₁ w = slotVal fs₂ w :=
  slotVal_congr fun _ _ => congrFun hm _

/-- Decode a Montgomery XYZZ point back to standard residue domain. -/
noncomputable def xyzzFromMont (P : XyzzPt) : XyzzPt :=
  ⟨fromMont P.X, fromMont P.Y, fromMont P.ZZ, fromMont P.ZZZ⟩

theorem xyzzPtModEq_toMont {P Q : XyzzPt} {x y : Nat}
    (h : XyzzPtModEq Q (xyzzToMont P)) :
    (xyzzFromMont Q).representsAff x y ↔ P.representsAff x y := by
  have hf : ∀ a b, a % p256 = toMont b % p256 → fromMont a % p256 = b % p256 := by
    intro a b hab
    have h1 : fromMont a = fromMont (a % p256) := by unfold fromMont; rw [Nat.mod_mul_mod]
    have h2 : fromMont (toMont b % p256) = fromMont (toMont b) := by
      unfold fromMont; rw [Nat.mod_mul_mod]
    rw [h1, hab, h2, fromMont_toMont, Nat.mod_mod]
  rcases h with ⟨hx, hy, hzz, hzzz⟩
  dsimp only [xyzzToMont] at hx hy hzz hzzz
  unfold XyzzPt.representsAff xyzzFromMont fpMul fpSqr
  dsimp only
  have h1 := hf _ _ hx; have h2 := hf _ _ hy; have h3 := hf _ _ hzz; have h4 := hf _ _ hzzz
  rw [h1, h2, h3]
  have hmul : ∀ a b c d, a % p256 = c % p256 → b % p256 = d % p256 →
      a * b % p256 = c * d % p256 := fun a b c d hac hbd => by
    rw [Nat.mul_mod a b, hac, hbd, ← Nat.mul_mod c d]
  have hsq : ∀ a b, a % p256 = b % p256 → a * a % p256 = b * b % p256 :=
    fun a b hab => hmul a a b b hab hab
  rw [hmul _ _ _ _ (Nat.mod_eq_of_lt (Nat.mod_lt _ p256_pos) |>.trans (hsq _ _ h3)) h3,
    hsq _ _ h4, hmul _ _ _ _ rfl h3, hmul _ _ _ _ rfl h4, Nat.mod_mul_mod]

/-! ## 2. Modular Field Helpers & `jal` + Callee Combinators at `sp = 0x0eec` -/

theorem toFp_montMul_congr {a a' b b' : Nat}
    (ha : a % p256 = a' % p256) (hb : b % p256 = b' % p256) :
    montMul a b = montMul a' b' := by
  unfold montMul FiatCrypto.P256.P256AddSubMath.p256MontMul
  rw [Nat.mul_mod (a * b), Nat.mul_mod a b, ha, hb, ← Nat.mul_mod a' b', ← Nat.mul_mod (a' * b')]

theorem fpSub_of_add_mod {o a b : Nat} (h : (o + b) % p256 = a % p256) :
    o % p256 = fpSub a b := by
  have h1 : toFp o + toFp b = toFp a := Fin.ext (by
    simpa [toFp, Fin.val_add] using h)
  have h2 : toFp o = toFp a - toFp b := by grobner
  rw [← toFp_sub] at h2
  have hv := congrArg Fin.val h2
  simpa [toFp] using hv.trans (Nat.mod_eq_of_lt (Nat.mod_lt _ p256_pos : fpSub a b < p256))

theorem fpSub2u_of_add_mod {o a b c : Nat} (h : (o + b + 2 * c) % p256 = a % p256) :
    o % p256 = fpSub (fpSub a b) (fpAdd c c) := by
  have h1 : toFp o + toFp b + (toFp c + toFp c) = toFp a := Fin.ext (by
    have ht : (o + b + (c + c)) % p256 = a % p256 := by rwa [← Nat.two_mul]
    simpa [toFp, Fin.val_add, Nat.add_mod, Nat.mod_mod] using ht)
  have h2 : toFp o = (toFp a - toFp b) - (toFp c + toFp c) := by grobner
  rw [← toFp_sub, ← toFp_add, ← toFp_sub] at h2
  have hv := congrArg Fin.val h2
  simpa [toFp] using hv.trans (Nat.mod_eq_of_lt (Nat.mod_lt _ p256_pos :
    fpSub (fpSub a b) (fpAdd c c) < p256))

/-- Helper: execute `jal ra, target` (`sz = 2`) followed by a subroutine run returning to `pc +
2`. -/
theorem ptJal_step {pc : Nat} {off : BitVec 32} {tgtPc : BitVec 32}
    {clk : BitVec 30} {fs : XyzzFastState}
    (hpc : fs.pc = BitVec.ofNat 32 pc)
    (hchk : checkXyzzStep pc 2 (.jal .x1 off) = true)
    (htgt : (BitVec.ofNat 32 pc + off) &&& ~~~1#32 = tgtPc)
    (hret : ValidRetPc (BitVec.ofNat 32 (pc + 2))) :
    let fs1 := { fs with pc := tgtPc, regs := fs.regs.set .x1 (BitVec.ofNat 32 (pc + 2)) }
    XyzzRun [BitVec.ofNat 32 pc]
      [{ pc := BitVec.ofNat 32 pc, memClass := .none, status := some .stepped }]
      fs [clk] fs1 := by
  have h1 := xyzzRun_step1 pc 2 (.jal .x1 off) clk fs hpc hchk (fun _ _ _ h => by cases h) trivial
  have hmask : BitVec.ofNat 32 (pc + 2) &&& ~~~1#32 = BitVec.ofNat 32 (pc + 2) :=
    bv32_and_not1_of_lsb0 hret.1
  have hEq : execXyzzOp clk (.jal .x1 off) 2 fs =
      { fs with pc := tgtPc, regs := fs.regs.set .x1 (BitVec.ofNat 32 (pc + 2)) } := by
    simp only [execXyzzOp, XyzzFastState.setR, SReg.toReg, hpc, htgt]
    congr 1; congr 1
    rw [← BitVec.ofNat_add, hmask]
  rwa [hEq] at h1

private theorem getR_set_x1 {fs : XyzzFastState} {pc' v : BitVec 32} :
    let fs1 : XyzzFastState := { fs with pc := pc', regs := fs.regs.set .x1 v }
    fs1.getR .x1 = v ∧ fs1.getR .x2 = fs.getR .x2 ∧ fs1.getR .x10 = fs.getR .x10 ∧
    fs1.getR .x11 = fs.getR .x11 ∧ fs1.getR .x12 = fs.getR .x12 ∧ fs1.getR .x13 = fs.getR .x13 := by
  rcases fs with ⟨_, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩, _, _, _, _, _, _, _⟩
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem ptJal_fe_add {pc : Nat} {off dst a b : BitVec 32} {clks : List (BitVec 30)}
    {fs : XyzzFastState}
    (hpc : fs.pc = BitVec.ofNat 32 pc) (hsp : fs.getR .x2 = 0x0eec#32)
    (hdst : fs.getR .x10 = dst) (ha : fs.getR .x11 = a) (hb : fs.getR .x12 = b)
    (hf0 : fs.f0.entries = [])
    (hdAl : dst.toNat % 4 = 0) (hdLo : 0x0ee0 ≤ dst.toNat) (hdHi : dst.toNat + 32 ≤ 0x0fcc)
    (haAl : a.toNat % 4 = 0) (haHi : a.toNat + 32 ≤ 0x1000)
    (hbAl : b.toNat % 4 = 0) (hbHi : b.toNat + 32 ≤ 0x1000)
    (hchk : checkXyzzStep pc 2 (.jal .x1 off) = true)
    (htgt : (BitVec.ofNat 32 pc + off) &&& ~~~1#32 = 0x03f8#32)
    (hret : ValidRetPc (BitVec.ofNat 32 (pc + 2)))
    (hclks : clks.length = 138) :
    ∃ (fs' : XyzzFastState) (outWs : List (BitVec 32)),
      XyzzRun (BitVec.ofNat 32 pc :: feAddPcs)
        ({ pc := BitVec.ofNat 32 pc, memClass := .none, status := some .stepped } ::
          feAddObs dst a b) fs clks fs' ∧
      outWs.length = 8 ∧
      slotVal fs' (dst.toNat / 4) % p256 =
        fpAdd (slotVal fs (a.toNat / 4)) (slotVal fs (b.toNat / 4)) ∧
      fs'.pc = BitVec.ofNat 32 (pc + 2) ∧ fs'.getR .x2 = 0x0eec#32 ∧ fs'.getR .x10 = dst ∧
      fs'.f0.entries = [] ∧ F123Eq fs' fs ∧
      fs'.mem = memWriteWords fs.mem (dst.toNat / 4) outWs ∧
      XyzzPtFrame fs'.mem fs.mem := by
  cases clks with
  | nil => simp at hclks
  | cons c0 cs =>
    have hJ := ptJal_step (clk := c0) hpc hchk htgt hret
    let fs1 := { fs with pc := 0x03f8#32, regs := fs.regs.set .x1 (BitVec.ofNat 32 (pc + 2)) }
    have hR := getR_set_x1 (fs := fs) (pc' := 0x03f8#32) (v := BitVec.ofNat 32 (pc + 2))
    obtain ⟨fs', outWs, hC, hLen, hMod, hpc', _, hr2', hr10', hf0', hf123', hm'⟩ :=
      xyzz_fe_add_spec (fs := fs1) (dst := dst) (a := a) (b := b) (ra := BitVec.ofNat 32 (pc + 2))
        (clks := cs) rfl (hR.2.2.1.trans hdst) (hR.2.2.2.1.trans ha) (hR.2.2.2.2.1.trans hb) hR.1
        hf0 hdAl (by omega) (by omega) haAl haHi hbAl hbHi hret (Nat.succ.inj hclks)
    have hSlot : slotVal fs' (dst.toNat / 4) = xyzzWordsVal outWs := by
      have h1 : fs'.mem = ({ fs with mem := memWriteWords fs.mem (dst.toNat / 4) outWs }).mem := hm'
      rw [slotVal_eq_of_mem_eq h1]
      exact slotVal_memWriteWords_same hLen (by omega)
    have hMod' : slotVal fs' (dst.toNat / 4) % p256 =
        fpAdd (slotVal fs (a.toNat / 4)) (slotVal fs (b.toNat / 4)) := by
      rw [hSlot]
      exact hMod
    have hFr : XyzzPtFrame fs'.mem fs.mem := by
      rw [hm']
      exact xyzzPtFrame_writeWords (by omega) (by rw [hLen]; omega)
    exact ⟨fs', outWs, hJ.trans hC, hLen, hMod', hpc', hr2'.trans (hR.2.1.trans hsp),
      hr10', hf0', hf123', hm', hFr⟩

theorem ptJal_fe_sub {pc : Nat} {off dst a b : BitVec 32} {clks : List (BitVec 30)}
    {fs : XyzzFastState}
    (hpc : fs.pc = BitVec.ofNat 32 pc) (hsp : fs.getR .x2 = 0x0eec#32)
    (hdst : fs.getR .x10 = dst) (ha : fs.getR .x11 = a) (hb : fs.getR .x12 = b)
    (hf0 : fs.f0.entries = [])
    (hdAl : dst.toNat % 4 = 0) (hdLo : 0x0ee0 ≤ dst.toNat) (hdHi : dst.toNat + 32 ≤ 0x0fcc)
    (haAl : a.toNat % 4 = 0) (haHi : a.toNat + 32 ≤ 0x1000)
    (hbAl : b.toNat % 4 = 0) (hbHi : b.toNat + 32 ≤ 0x1000)
    (hchk : checkXyzzStep pc 2 (.jal .x1 off) = true)
    (htgt : (BitVec.ofNat 32 pc + off) &&& ~~~1#32 = 0x0438#32)
    (hret : ValidRetPc (BitVec.ofNat 32 (pc + 2)))
    (hclks : clks.length = 161) :
    ∃ (fs' : XyzzFastState) (outWs : List (BitVec 32)),
      XyzzRun (BitVec.ofNat 32 pc :: feSubPcs)
        ({ pc := BitVec.ofNat 32 pc, memClass := .none, status := some .stepped } ::
          feSubObs dst a b) fs clks fs' ∧
      outWs.length = 8 ∧
      slotVal fs' (dst.toNat / 4) % p256 =
        fpSub (slotVal fs (a.toNat / 4)) (slotVal fs (b.toNat / 4)) ∧
      fs'.pc = BitVec.ofNat 32 (pc + 2) ∧ fs'.getR .x2 = 0x0eec#32 ∧ fs'.getR .x10 = dst ∧
      fs'.f0.entries = [] ∧ F123Eq fs' fs ∧
      fs'.mem = memWriteWords fs.mem (dst.toNat / 4) outWs ∧
      XyzzPtFrame fs'.mem fs.mem := by
  cases clks with
  | nil => simp at hclks
  | cons c0 cs =>
    have hJ := ptJal_step (clk := c0) hpc hchk htgt hret
    let fs1 := { fs with pc := 0x0438#32, regs := fs.regs.set .x1 (BitVec.ofNat 32 (pc + 2)) }
    have hR := getR_set_x1 (fs := fs) (pc' := 0x0438#32) (v := BitVec.ofNat 32 (pc + 2))
    obtain ⟨fs', outWs, hC, hLen, hMod, hpc', _, hr2', hr10', hf0', hf123', hm'⟩ :=
      xyzz_fe_sub_spec (fs := fs1) (dst := dst) (a := a) (b := b) (ra := BitVec.ofNat 32 (pc + 2))
        (clks := cs) rfl (hR.2.2.1.trans hdst) (hR.2.2.2.1.trans ha) (hR.2.2.2.2.1.trans hb) hR.1
        hf0 hdAl (by omega) (by omega) haAl haHi hbAl hbHi hret (Nat.succ.inj hclks)
    have hSlot : slotVal fs' (dst.toNat / 4) = xyzzWordsVal outWs := by
      have h1 : fs'.mem = ({ fs with mem := memWriteWords fs.mem (dst.toNat / 4) outWs }).mem := hm'
      rw [slotVal_eq_of_mem_eq h1]
      exact slotVal_memWriteWords_same hLen (by omega)
    have hMod' : slotVal fs' (dst.toNat / 4) % p256 =
        fpSub (slotVal fs (a.toNat / 4)) (slotVal fs (b.toNat / 4)) := by
      rw [hSlot]
      exact fpSub_of_add_mod hMod
    have hFr : XyzzPtFrame fs'.mem fs.mem := by
      rw [hm']
      exact xyzzPtFrame_writeWords (by omega) (by rw [hLen]; omega)
    exact ⟨fs', outWs, hJ.trans hC, hLen, hMod', hpc', hr2'.trans (hR.2.1.trans hsp),
      hr10', hf0', hf123', hm', hFr⟩

theorem ptJal_fe_mul_ip {pc : Nat} {off dst b : BitVec 32} {clks : List (BitVec 30)}
    {fs : XyzzFastState}
    (hpc : fs.pc = BitVec.ofNat 32 pc) (hsp : fs.getR .x2 = 0x0eec#32)
    (hdst : fs.getR .x10 = dst) (hb : fs.getR .x12 = b) (hf0 : fs.f0.entries = [])
    (hdAl : dst.toNat % 4 = 0) (hdLo : 0x0eec ≤ dst.toNat) (hdHi : dst.toNat + 32 ≤ 0x0fcc)
    (hbAl : b.toNat % 4 = 0) (hbLo : 0x0eec ≤ b.toNat) (hbHi : b.toNat + 32 ≤ 0x0fcc)
    (hchk : checkXyzzStep pc 2 (.jal .x1 off) = true)
    (htgt : (BitVec.ofNat 32 pc + off) &&& ~~~1#32 = 0x01d6#32)
    (hret : ValidRetPc (BitVec.ofNat 32 (pc + 2)))
    (hclks : clks.length = 817) :
    ∃ (fs' : XyzzFastState) (outWs : List (BitVec 32)),
      XyzzRun (BitVec.ofNat 32 pc :: feMulIpPcs)
        ({ pc := BitVec.ofNat 32 pc, memClass := .none, status := some .stepped } ::
          feMulIpObs 0x0eec#32 dst b) fs clks fs' ∧
      outWs.length = 8 ∧
      slotVal fs' (dst.toNat / 4) % p256 =
        montMul (slotVal fs (dst.toNat / 4)) (slotVal fs (b.toNat / 4)) ∧
      fs'.pc = BitVec.ofNat 32 (pc + 2) ∧ fs'.getR .x2 = 0x0eec#32 ∧ fs'.getR .x10 = dst ∧
      fs'.f0.entries = [] ∧ F123Eq fs' fs ∧
      fs'.mem = memWriteWords (memWriteWords fs.mem 952 [BitVec.ofNat 32 (pc + 2), dst, 0#32])
        (dst.toNat / 4) outWs ∧
      XyzzPtFrame fs'.mem fs.mem := by
  cases clks with
  | nil => simp at hclks
  | cons c0 cs =>
    have hJ := ptJal_step (clk := c0) hpc hchk htgt hret
    let fs1 := { fs with pc := 0x01d6#32, regs := fs.regs.set .x1 (BitVec.ofNat 32 (pc + 2)) }
    have hR := getR_set_x1 (fs := fs) (pc' := 0x01d6#32) (v := BitVec.ofNat 32 (pc + 2))
    obtain ⟨fs', outWs, hC, hLen, _, hMod, hpc', _, hr2', hr10', hf0', hf123', hm'⟩ :=
      xyzz_fe_mul_ip_spec (fs := fs1) (sp := 0x0eec#32) (dst := dst) (bPtr := b)
        (ra := BitVec.ofNat 32 (pc + 2)) (clks := cs) rfl
        (hR.2.1.trans hsp) (hR.2.2.1.trans hdst) (hR.2.2.2.2.1.trans hb) hR.1
        hf0 (by decide) (by decide) (by decide) hdAl (by omega) (by omega) hbAl (by omega)
        (Or.inr hdLo) (Or.inr hbLo) hret (Nat.succ.inj hclks)
    have hspW : (0x0eec#32 + 0xfffffff4#32 : BitVec 32).toNat / 4 = 952 := by decide +kernel
    rw [hspW] at hm'
    have hSlot : slotVal fs' (dst.toNat / 4) = xyzzWordsVal outWs := by
      let mTmp := memWriteWords fs.mem 952 [BitVec.ofNat 32 (pc + 2), dst, 0#32]
      have h1 : fs'.mem = ({ fs with mem := memWriteWords mTmp (dst.toNat / 4) outWs }).mem := hm'
      rw [slotVal_eq_of_mem_eq h1]
      have h2 := fsReadWords_memWriteWords_same { fs with mem := mTmp }
        (dst.toNat / 4) outWs (by rw [hLen]; omega)
      rw [hLen] at h2
      exact congrArg xyzzWordsVal h2
    have hFr : XyzzPtFrame fs'.mem fs.mem := by
      rw [hm']
      exact (xyzzPtFrame_writeWords (by omega) (by rw [hLen]; omega)).trans
        (xyzzPtFrame_writeWords (by decide) (by simp))
    exact ⟨fs', outWs, hJ.trans hC, hLen, by rw [hSlot]; exact hMod, hpc', hr2', hr10',
      hf0', hf123', hm', hFr⟩

theorem ptJal_fe_sqr {pc : Nat} {off dst a : BitVec 32} {clks : List (BitVec 30)}
    {fs : XyzzFastState}
    (hpc : fs.pc = BitVec.ofNat 32 pc) (hsp : fs.getR .x2 = 0x0eec#32)
    (hdst : fs.getR .x10 = dst) (ha : fs.getR .x11 = a) (hf0 : fs.f0.entries = [])
    (hdAl : dst.toNat % 4 = 0) (hdLo : 0x0eec ≤ dst.toNat) (hdHi : dst.toNat + 32 ≤ 0x0fcc)
    (haAl : a.toNat % 4 = 0) (haLo : 0x0eec ≤ a.toNat) (haHi : a.toNat + 32 ≤ 0x0fcc)
    (hchk : checkXyzzStep pc 2 (.jal .x1 off) = true)
    (htgt : (BitVec.ofNat 32 pc + off) &&& ~~~1#32 = 0x01d0#32)
    (hret : ValidRetPc (BitVec.ofNat 32 (pc + 2)))
    (hclks : clks.length = 818) :
    ∃ (fs' : XyzzFastState) (outWs : List (BitVec 32)),
      XyzzRun (BitVec.ofNat 32 pc :: feSqrPcs)
        ({ pc := BitVec.ofNat 32 pc, memClass := .none, status := some .stepped } ::
          feSqrObs 0x0eec#32 dst a) fs clks fs' ∧
      outWs.length = 8 ∧
      slotVal fs' (dst.toNat / 4) % p256 =
        montSqr (slotVal fs (a.toNat / 4)) ∧
      fs'.pc = BitVec.ofNat 32 (pc + 2) ∧ fs'.getR .x2 = 0x0eec#32 ∧ fs'.getR .x10 = dst ∧
      fs'.f0.entries = [] ∧ F123Eq fs' fs ∧
      fs'.mem = memWriteWords (memWriteWords fs.mem 952 [BitVec.ofNat 32 (pc + 2), dst, 0#32])
        (dst.toNat / 4) outWs ∧
      XyzzPtFrame fs'.mem fs.mem := by
  cases clks with
  | nil => simp at hclks
  | cons c0 cs =>
    have hJ := ptJal_step (clk := c0) hpc hchk htgt hret
    let fs1 := { fs with pc := 0x01d0#32, regs := fs.regs.set .x1 (BitVec.ofNat 32 (pc + 2)) }
    have hR := getR_set_x1 (fs := fs) (pc' := 0x01d0#32) (v := BitVec.ofNat 32 (pc + 2))
    have haNe : a ≠ 0#32 := fun h => by
      subst h
      simp at haLo
    obtain ⟨fs', outWs, hC, hLen, _, hMod, hpc', _, hr2', hr10', hf0', hf123', hm'⟩ :=
      xyzz_fe_sqr_spec (fs := fs1) (sp := 0x0eec#32) (dst := dst) (aPtr := a)
        (ra := BitVec.ofNat 32 (pc + 2)) (clks := cs) rfl
        (hR.2.1.trans hsp) (hR.2.2.1.trans hdst) (hR.2.2.2.1.trans ha) hR.1
        hf0 (by decide) (by decide) (by decide) hdAl (by omega) (by omega) haAl haNe (by omega)
        (Or.inr haLo) hret (Nat.succ.inj hclks)
    have hspW : (0x0eec#32 + 0xfffffff4#32 : BitVec 32).toNat / 4 = 952 := by decide +kernel
    rw [hspW] at hm'
    have hSlot : slotVal fs' (dst.toNat / 4) = xyzzWordsVal outWs := by
      let mTmp := memWriteWords fs.mem 952 [BitVec.ofNat 32 (pc + 2), dst, 0#32]
      have h1 : fs'.mem = ({ fs with mem := memWriteWords mTmp (dst.toNat / 4) outWs }).mem := hm'
      rw [slotVal_eq_of_mem_eq h1]
      have h2 := fsReadWords_memWriteWords_same { fs with mem := mTmp }
        (dst.toNat / 4) outWs (by rw [hLen]; omega)
      rw [hLen] at h2
      exact congrArg xyzzWordsVal h2
    have hFr : XyzzPtFrame fs'.mem fs.mem := by
      rw [hm']
      exact (xyzzPtFrame_writeWords (by omega) (by rw [hLen]; omega)).trans
        (xyzzPtFrame_writeWords (by decide) (by simp))
    exact ⟨fs', outWs, hJ.trans hC, hLen, by rw [hSlot]; exact hMod, hpc', hr2', hr10',
      hf0', hf123', hm', hFr⟩

theorem slotVal_mul_disj {fs fs' : XyzzFastState} {ra dst : BitVec 32} {outWs : List (BitVec 32)}
    {dw r : Nat} (hlen : outWs.length = 8)
    (hm : fs'.mem = memWriteWords (memWriteWords fs.mem 952 [ra, dst, 0#32]) dw outWs)
    (hrLo : 955 ≤ r) (hrHi : r + 8 ≤ 1024) (hdw : dw + 8 ≤ 1024)
    (hdisj : dw + 8 ≤ r ∨ r + 8 ≤ dw) :
    slotVal fs' r = slotVal fs r := by
  let mTmp := memWriteWords fs.mem 952 [ra, dst, 0#32]
  rw [slotVal_eq_of_mem_eq (fs₂ := { fs with mem := memWriteWords mTmp dw outWs }) hm]
  rw [slotVal_memWriteWords_disj (fs := { fs with mem := mTmp }) hrHi (by rw [hlen]; omega)
    (by rw [hlen]; exact hdisj)]
  exact slotVal_memWriteWords_disj hrHi (by simp) (Or.inl (by simp; omega))

/-! ## 3. Exact `xyzz_dbl` Instruction Sequence (`0x0054..0x00d0`, `8,757` steps) -/

noncomputable def xyzzDblSeq : List (Nat × XyzzFastOp) :=
  [ (2, .sw .x1 .x2 0xec#32), (2, .addi .x10 .x2 0x80#32), (2, .addi .x11 .x2 0x20#32)
  , (2, .add .x12 .x0 .x11), (2, .jal .x1 0x039c#32)
  , (2, .addi .x10 .x2 0xa0#32), (2, .addi .x11 .x2 0x80#32), (2, .jal .x1 0x016e#32)
  , (2, .addi .x10 .x2 0x80#32), (2, .addi .x12 .x2 0xa0#32), (2, .jal .x1 0x016e#32)
  , (2, .addi .x10 .x2 0x60#32), (2, .addi .x12 .x2 0x80#32), (2, .jal .x1 0x0168#32)
  , (2, .addi .x10 .x2 0x20#32), (2, .addi .x12 .x2 0x80#32), (2, .jal .x1 0x0162#32)
  , (2, .addi .x10 .x2 0x80#32), (2, .add .x11 .x0 .x2), (2, .addi .x12 .x2 0x40#32)
  , (2, .jal .x1 0x037c#32)
  , (2, .addi .x10 .x2 0xc0#32), (2, .add .x11 .x0 .x2), (2, .addi .x12 .x2 0x40#32)
  , (2, .jal .x1 0x03b4#32)
  , (2, .addi .x10 .x2 0x40#32), (2, .addi .x12 .x2 0xa0#32), (2, .jal .x1 0x014c#32)
  , (2, .addi .x10 .x2 0xa0#32), (2, .add .x12 .x0 .x2), (2, .jal .x1 0x0146#32)
  , (2, .add .x10 .x0 .x2), (2, .addi .x11 .x2 0xc0#32), (2, .add .x12 .x0 .x11)
  , (2, .jal .x1 0x0360#32)
  , (2, .addi .x10 .x2 0xc0#32), (2, .add .x11 .x0 .x10), (2, .add .x12 .x0 .x2)
  , (2, .jal .x1 0x0358#32)
  , (2, .addi .x10 .x2 0x80#32), (2, .addi .x12 .x2 0xc0#32), (2, .jal .x1 0x0130#32)
  , (2, .add .x10 .x0 .x2), (2, .addi .x11 .x2 0x80#32), (2, .jal .x1 0x0124#32)
  , (2, .add .x11 .x0 .x2), (2, .addi .x12 .x2 0xa0#32), (2, .jal .x1 0x0386#32)
  , (2, .add .x11 .x0 .x2), (2, .addi .x12 .x2 0xa0#32), (2, .jal .x1 0x0380#32)
  , (2, .addi .x10 .x2 0xa0#32), (2, .add .x11 .x0 .x10), (2, .add .x12 .x0 .x2)
  , (2, .jal .x1 0x0378#32)
  , (2, .addi .x12 .x2 0x80#32), (2, .jal .x1 0x0112#32)
  , (2, .addi .x10 .x2 0x20#32), (2, .addi .x11 .x2 0xa0#32), (2, .add .x12 .x0 .x10)
  , (2, .jal .x1 0x036c#32)
  , (2, .lw .x1 .x2 0xec#32), (2, .jalr .x0 .x1 0#32) ]

private theorem xyzzDblSeq_chk : checkXyzzSeq 0x0054 xyzzDblSeq = true := by decide +kernel

/-- Exact constant-time PC trace of `xyzz_dbl` Part 1 (`5,362` steps). -/
noncomputable def xyzzDblPcs1 : List (BitVec 32) :=
  [0x0054#32, 0x0056#32, 0x0058#32, 0x005a#32, 0x005c#32] ++ feAddPcs ++
  [0x005e#32, 0x0060#32, 0x0062#32] ++ feSqrPcs ++
  [0x0064#32, 0x0066#32, 0x0068#32] ++ feMulIpPcs ++
  [0x006a#32, 0x006c#32, 0x006e#32] ++ feMulIpPcs ++
  [0x0070#32, 0x0072#32, 0x0074#32] ++ feMulIpPcs ++
  [0x0076#32, 0x0078#32, 0x007a#32, 0x007c#32] ++ feAddPcs ++
  [0x007e#32, 0x0080#32, 0x0082#32, 0x0084#32] ++ feSubPcs ++
  [0x0086#32, 0x0088#32, 0x008a#32] ++ feMulIpPcs ++
  [0x008c#32, 0x008e#32, 0x0090#32] ++ feMulIpPcs

/-- Exact constant-time PC trace of `xyzz_dbl` Part 2 (`3,395` steps). -/
noncomputable def xyzzDblPcs2 : List (BitVec 32) :=
  [0x0092#32, 0x0094#32, 0x0096#32, 0x0098#32] ++ feAddPcs ++
  [0x009a#32, 0x009c#32, 0x009e#32, 0x00a0#32] ++ feAddPcs ++
  [0x00a2#32, 0x00a4#32, 0x00a6#32] ++ feMulIpPcs ++
  [0x00a8#32, 0x00aa#32, 0x00ac#32] ++ feSqrPcs ++
  [0x00ae#32, 0x00b0#32, 0x00b2#32] ++ feSubPcs ++
  [0x00b4#32, 0x00b6#32, 0x00b8#32] ++ feSubPcs ++
  [0x00ba#32, 0x00bc#32, 0x00be#32, 0x00c0#32] ++ feSubPcs ++
  [0x00c2#32, 0x00c4#32] ++ feMulIpPcs ++
  [0x00c6#32, 0x00c8#32, 0x00ca#32, 0x00cc#32] ++ feSubPcs ++
  [0x00ce#32, 0x00d0#32]

/-- Exact constant-time PC trace of `xyzz_dbl` (`8,757` steps). -/
noncomputable abbrev xyzzDblPcs : List (BitVec 32) := xyzzDblPcs1 ++ xyzzDblPcs2

/-- Exact constant-time observation trace of `xyzz_dbl` Part 1 (`5,362` steps). -/
noncomputable def xyzzDblObs1 : List XyzzObsStepClass :=
  let ns (pc : BitVec 32) : XyzzObsStepClass :=
    { pc := pc, memClass := .none, status := some .stepped }
  let sp : BitVec 32 := 0x0eec#32
  let pX := sp; let pY := sp + 32#32; let pZZ := sp + 64#32; let pZZZ := sp + 96#32
  let pT0 := sp + 128#32; let pT1 := sp + 160#32; let pT2 := sp + 192#32
  [ { pc := 0x0054#32, memClass := .exact true (sp + 236#32) 4, status := some .stepped }
  , ns 0x0056#32, ns 0x0058#32, ns 0x005a#32, ns 0x005c#32 ] ++ feAddObs pT0 pY pY ++
  [ ns 0x005e#32, ns 0x0060#32, ns 0x0062#32 ] ++ feSqrObs sp pT1 pT0 ++
  [ ns 0x0064#32, ns 0x0066#32, ns 0x0068#32 ] ++ feMulIpObs sp pT0 pT1 ++
  [ ns 0x006a#32, ns 0x006c#32, ns 0x006e#32 ] ++ feMulIpObs sp pZZZ pT0 ++
  [ ns 0x0070#32, ns 0x0072#32, ns 0x0074#32 ] ++ feMulIpObs sp pY pT0 ++
  [ ns 0x0076#32, ns 0x0078#32, ns 0x007a#32, ns 0x007c#32 ] ++ feAddObs pT0 pX pZZ ++
  [ ns 0x007e#32, ns 0x0080#32, ns 0x0082#32, ns 0x0084#32 ] ++ feSubObs pT2 pX pZZ ++
  [ ns 0x0086#32, ns 0x0088#32, ns 0x008a#32 ] ++ feMulIpObs sp pZZ pT1 ++
  [ ns 0x008c#32, ns 0x008e#32, ns 0x0090#32 ] ++ feMulIpObs sp pT1 pX

/-- Exact constant-time observation trace of `xyzz_dbl` Part 2 (`3,395` steps). -/
noncomputable def xyzzDblObs2 : List XyzzObsStepClass :=
  let ns (pc : BitVec 32) : XyzzObsStepClass :=
    { pc := pc, memClass := .none, status := some .stepped }
  let sp : BitVec 32 := 0x0eec#32
  let pX := sp; let pY := sp + 32#32
  let pT0 := sp + 128#32; let pT1 := sp + 160#32; let pT2 := sp + 192#32
  [ ns 0x0092#32, ns 0x0094#32, ns 0x0096#32, ns 0x0098#32 ] ++ feAddObs pX pT2 pT2 ++
  [ ns 0x009a#32, ns 0x009c#32, ns 0x009e#32, ns 0x00a0#32 ] ++ feAddObs pT2 pT2 pX ++
  [ ns 0x00a2#32, ns 0x00a4#32, ns 0x00a6#32 ] ++ feMulIpObs sp pT0 pT2 ++
  [ ns 0x00a8#32, ns 0x00aa#32, ns 0x00ac#32 ] ++ feSqrObs sp pX pT0 ++
  [ ns 0x00ae#32, ns 0x00b0#32, ns 0x00b2#32 ] ++ feSubObs pX pX pT1 ++
  [ ns 0x00b4#32, ns 0x00b6#32, ns 0x00b8#32 ] ++ feSubObs pX pX pT1 ++
  [ ns 0x00ba#32, ns 0x00bc#32, ns 0x00be#32, ns 0x00c0#32 ] ++ feSubObs pT1 pT1 pX ++
  [ ns 0x00c2#32, ns 0x00c4#32 ] ++ feMulIpObs sp pT1 pT0 ++
  [ ns 0x00c6#32, ns 0x00c8#32, ns 0x00ca#32, ns 0x00cc#32 ] ++ feSubObs pY pT1 pY ++
  [ { pc := 0x00ce#32, memClass := classifyXyzzMemAccess (some (false, sp + 236#32, 4))
      status := some .stepped }
  , ns 0x00d0#32 ]

/-- Exact constant-time observation trace of `xyzz_dbl` (`8,757` steps). -/
noncomputable abbrev xyzzDblObs : List XyzzObsStepClass := xyzzDblObs1 ++ xyzzDblObs2

private theorem xyzzDbl_alg_bridge (P : XyzzPt)
  (u v w zzz' yw xPz xMz zz' s d2 d3 m m2 x1 x' smx y1 y' : Nat)
    (hu : u % p256 = fpAdd P.Y P.Y)
    (hv : v % p256 = montSqr u)
    (hw : w % p256 = montMul u v)
    (hzzz : zzz' % p256 = montMul P.ZZZ w)
    (hyw : yw % p256 = montMul P.Y w)
    (hxPz : xPz % p256 = fpAdd P.X P.ZZ)
    (hxMz : xMz % p256 = fpSub P.X P.ZZ)
    (hzz : zz' % p256 = montMul P.ZZ v)
    (hs : s % p256 = montMul v P.X)
    (hd2 : d2 % p256 = fpAdd xMz xMz)
    (hd3 : d3 % p256 = fpAdd xMz d2)
    (hm : m % p256 = montMul xPz d3)
    (hm2 : m2 % p256 = montSqr m)
    (hx1 : x1 % p256 = fpSub m2 s)
    (hx' : x' % p256 = fpSub x1 s)
    (hsmx : smx % p256 = fpSub s x')
    (hy1 : y1 % p256 = montMul smx m)
    (hy' : y' % p256 = fpSub y1 yw) :
    XyzzPtModEq ⟨x', y', zz', zzz'⟩ (xyzzDblMont P) := by
  rcases P with ⟨X, Y, ZZ, ZZZ⟩
  dsimp only at hu hzzz hyw hxPz hxMz hzz hs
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
  have hU : toFp u = toFp Y + toFp Y := by
    rw [← toFp_add]; exact hMod _ _ hu (Nat.mod_lt _ p256_pos)
  have hV : toFp v = toFp (montSqr (fpAdd Y Y)) := by
    rw [hMod _ _ hv (Nat.mod_lt _ p256_pos), hMS, hMS, hU, toFp_add]
  have hW : toFp w = toFp (montMul (fpAdd Y Y) (montSqr (fpAdd Y Y))) := by
    rw [hMod _ _ hw (Nat.mod_lt _ p256_pos), hMM, hMM, hU, hV, toFp_add]
  have hZZZ : toFp zzz' = toFp (montMul (montMul (fpAdd Y Y) (montSqr (fpAdd Y Y))) ZZZ) := by
    rw [hMod _ _ hzzz (Nat.mod_lt _ p256_pos), hMM, hMM, hW]; grobner
  have hZZ : toFp zz' = toFp (montMul (montSqr (fpAdd Y Y)) ZZ) := by
    rw [hMod _ _ hzz (Nat.mod_lt _ p256_pos), hMM, hMM, hV]; grobner
  have hYW : toFp yw = toFp (montMul (montMul (fpAdd Y Y) (montSqr (fpAdd Y Y))) Y) := by
    rw [hMod _ _ hyw (Nat.mod_lt _ p256_pos), hMM, hMM, hW]; grobner
  have hS : toFp s = toFp (montMul X (montSqr (fpAdd Y Y))) := by
    rw [hMod _ _ hs (Nat.mod_lt _ p256_pos), hMM, hMM, hV]; grobner
  have hXPZ : toFp xPz = toFp (fpAdd X ZZ) := hMod _ _ hxPz (Nat.mod_lt _ p256_pos)
  have hXMZ : toFp xMz = toFp (fpSub X ZZ) := hMod _ _ hxMz (Nat.mod_lt _ p256_pos)
  have hD2 : toFp d2 = toFp xMz + toFp xMz := by
    rw [← toFp_add]; exact hMod _ _ hd2 (Nat.mod_lt _ p256_pos)
  have hD3 : toFp d3 = toFp xMz + (toFp xMz + toFp xMz) := by
    rw [hMod _ _ hd3 (Nat.mod_lt _ p256_pos), toFp_add, hD2]
  let m1 := montMul (fpAdd X ZZ) (fpSub X ZZ)
  let mSpec := fpAdd (fpAdd m1 m1) m1
  have hM : toFp m = toFp mSpec := by
    rw [hMod _ _ hm (Nat.mod_lt _ p256_pos), hMM, hXPZ, hD3, hXMZ]
    dsimp only [mSpec, m1]; simp only [toFp_add, hMM]; grobner
  have hM2 : toFp m2 = toFp (montSqr mSpec) := by
    rw [hMod _ _ hm2 (Nat.mod_lt _ p256_pos), hMS, hMS, hM]
  let sSpec := montMul X (montSqr (fpAdd Y Y))
  let xSpec := fpSub (montSqr mSpec) (fpAdd sSpec sSpec)
  have hX' : toFp x' = toFp xSpec := by
    rw [hMod _ _ hx' (Nat.mod_lt _ p256_pos), toFp_sub,
      hMod _ _ hx1 (Nat.mod_lt _ p256_pos), toFp_sub, hM2, hS]
    dsimp only [xSpec, sSpec]; rw [toFp_sub, toFp_add]; grobner
  have hY' : toFp y' = toFp (fpSub (montMul mSpec (fpSub sSpec xSpec))
      (montMul (montMul (fpAdd Y Y) (montSqr (fpAdd Y Y))) Y)) := by
    rw [hMod _ _ hy' (Nat.mod_lt _ p256_pos), toFp_sub,
      hMod _ _ hy1 (Nat.mod_lt _ p256_pos), hMM,
      hMod _ _ hsmx (Nat.mod_lt _ p256_pos), toFp_sub, hS, hX', hM, hYW]
    simp only [toFp_sub, hMM, sSpec]; grobner
  exact ⟨hFpEq _ _ hX', hFpEq _ _ hY', hFpEq _ _ hZZ, hFpEq _ _ hZZZ⟩

/-- General straight-line register-only setup stepper (zero memory/FIFO effects). -/
theorem ptRegSetup_run {pc endPc : Nat} {steps : List (Nat × XyzzFastOp)}
    {clks : List (BitVec 30)} {fs : XyzzFastState}
    (hpc : fs.pc = BitVec.ofNat 32 pc)
    (hchk : checkXyzzBlock pc steps = true)
    (hnone : steps.all (fun p => match p.2 with
      | .add .. | .addi .. | .sub .. | .and_ .. | .andi .. | .or_ .. | .xor_ .. | .xori ..
      | .slli .. | .srli .. | .srai .. | .lui .. => true | _ => false) = true)
    (hev : pc % 2 = 0)
    (hsz : steps.all (fun p => isStraightXyzzOp p.2 && (p.1 == 2 || p.1 == 4)) = true)
    (hend : pc + (steps.map Prod.fst).sum = endPc)
    (hclks : clks.length = steps.length) :
    let fs' := execXyzzBlock0 steps fs
    XyzzRun (blockPcs pc steps)
      ((blockPcs pc steps).map fun p => { pc := p, memClass := .none, status := some .stepped })
      fs clks fs' ∧
    fs'.pc = BitVec.ofNat 32 endPc := by
  have hrdy : ∀ (s : List (Nat × XyzzFastOp)) (st : XyzzFastState),
      s.all (fun p => match p.2 with
        | .add .. | .addi .. | .sub .. | .and_ .. | .andi .. | .or_ .. | .xor_ .. | .xori ..
        | .slli .. | .srli .. | .srai .. | .lui .. => true | _ => false) = true →
      blockReady0 s st := by
    intro s; induction s with
    | nil => intro _ _; trivial
    | cons p rest ih =>
      intro st ha; simp only [List.all_cons, Bool.and_eq_true] at ha
      rcases p with ⟨sz, op⟩
      cases op <;> first | exact ⟨trivial, ih _ ha.2⟩ | cases ha.1
  have hobs : ∀ (s : List (Nat × XyzzFastOp)) (p0 : Nat) (st : XyzzFastState),
      s.all (fun p => match p.2 with
        | .add .. | .addi .. | .sub .. | .and_ .. | .andi .. | .or_ .. | .xor_ .. | .xori ..
        | .slli .. | .srli .. | .srai .. | .lui .. => true | _ => false) = true →
      blockObs0 p0 s st =
        (blockPcs p0 s).map fun p => { pc := p, memClass := .none, status := some .stepped } := by
    intro s; induction s with
    | nil => intro _ _ _; rfl
    | cons p rest ih =>
      intro p0 st ha; simp only [List.all_cons, Bool.and_eq_true] at ha
      rcases p with ⟨sz, op⟩
      cases op <;> first
        | (simp only [blockObs0, blockObs, blockPcs, List.length_cons, List.replicate, fastOpObs,
            List.map_cons]; congr 1; exact ih (p0 + sz) _ ha.2)
        | cases ha.1
  have hclk : steps.all (fun p => isClkIndepOp p.2) = true := by
    rw [List.all_eq_true] at hnone ⊢
    intro p hp; have h1 := hnone p hp
    cases h : p.2 <;> simp [h] at h1 <;> rfl
  have hRun := xyzzRun_block_anyClks pc steps clks fs hpc hclks hclk hchk (hrdy steps fs hnone)
  rw [hobs steps pc fs hnone] at hRun
  exact ⟨hRun, (execXyzzBlock0_pc steps pc fs hpc hev hsz).trans (by rw [hend])⟩

private theorem ptRegSetup_pres {steps : List (Nat × XyzzFastOp)} {fs : XyzzFastState}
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

private theorem dbl_f123_tr {a b c : XyzzFastState} (h1 : F123Eq a b) (h2 : F123Eq b c) :
    F123Eq a c :=
  ⟨h1.1.trans h2.1, h1.2.1.trans h2.2.1, h1.2.2.trans h2.2.2⟩

private theorem dbl_sp_ec_slot :
    0x0edc ≤ (0x0eec#32 + 0xec#32 : BitVec 32).toNat ∧
    (0x0eec#32 + 0xec#32 : BitVec 32).toNat < 0x1000 ∧
    (0x0eec#32 + 0xec#32 : BitVec 32).extractLsb' 0 2 = 0#2 ∧
    (0x0eec#32 + 0xec#32 : BitVec 32).extractLsb' 2 10 = 1014#10 := by
  decide +kernel

private theorem dblStep_add {pc jalPc dw aw bw : Nat} {s : List (Nat × XyzzFastOp)}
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
    (htgt : (BitVec.ofNat 32 jalPc + off) &&& ~~~1#32 = 0x03f8#32)
    (hret : ValidRetPc (BitVec.ofNat 32 (jalPc + 2)))
    (hdw : dst.toNat / 4 = dw) (haw : a.toNat / 4 = aw) (hbw : b.toNat / 4 = bw)
    (hdAl : dst.toNat % 4 = 0) (hdLo : 0x0ee0 ≤ dst.toNat) (hdHi : dst.toNat + 32 ≤ 0x0fcc)
    (haAl : a.toNat % 4 = 0) (haHi : a.toNat + 32 ≤ 0x1000)
    (hbAl : b.toNat % 4 = 0) (hbHi : b.toNat + 32 ≤ 0x1000)
    (hclks : clks.length = s.length + 138) :
    ∃ fs' : XyzzFastState,
      XyzzRun (blockPcs pc s ++ BitVec.ofNat 32 jalPc :: feAddPcs)
        ((blockPcs pc s).map (fun p => { pc := p, memClass := .none, status := some .stepped }) ++
          { pc := BitVec.ofNat 32 jalPc, memClass := .none, status := some .stepped } ::
          feAddObs dst a b) fs clks fs' ∧
      slotVal fs' dw % p256 = fpAdd (slotVal fs aw) (slotVal fs bw) ∧
      (∀ w, 955 ≤ w → w + 8 ≤ 1011 → (dw + 8 ≤ w ∨ w + 8 ≤ dw) → slotVal fs' w = slotVal fs w) ∧
      fs'.mem 1014#10 = fs.mem 1014#10 ∧
      fs'.pc = BitVec.ofNat 32 (jalPc + 2) ∧ fs'.getR .x2 = 0x0eec#32 ∧ fs'.getR .x10 = dst ∧
      fs'.f0.entries = [] ∧ F123Eq fs' fs ∧ XyzzPtFrame fs'.mem fs.mem := by
  let cS := clks.take s.length
  let cJ := clks.drop s.length
  have ⟨rS, pcS⟩ := ptRegSetup_run (endPc := jalPc) (clks := cS) hpc hchkS hnone hev hsz hend
    (by rw [List.length_take, hclks]; omega)
  let fb := execXyzzBlock0 s fs
  have hP := ptRegSetup_pres (fs := fs) (steps := s) hnone
  obtain ⟨f', outWs, rJ, hLen, hMod, pc', sp', a10', f0', ff', hm', hFr⟩ :=
    ptJal_fe_add (fs := fb) (clks := cJ) pcS hR.1 hR.2.1 hR.2.2.1 hR.2.2.2
      ((congrArg BioFifo.entries hP.1.1).trans hf0)
      hdAl hdLo hdHi haAl haHi hbAl hbHi hchkJ htgt hret
      (by rw [List.length_drop, hclks]; omega)
  rw [hdw, haw, hbw, slotVal_eq_of_mem_eq (w := aw) hP.2, slotVal_eq_of_mem_eq (w :=
    bw) hP.2] at hMod
  rw [hdw] at hm'
  refine ⟨f', xyzzRun_cast (rS.trans rJ) rfl rfl (List.take_append_drop s.length clks),
    hMod, fun w h1 h2 hdj => ?_, ?_, pc', sp', a10', f0', dbl_f123_tr ff' hP.1.2, hP.2 ▸ hFr⟩
  · rw [slotVal_eq_of_mem_eq (fs₂ := { fb with mem := memWriteWords fb.mem dw outWs }) hm',
      slotVal_memWriteWords_disj (by omega) (by omega) (by omega), slotVal_eq_of_mem_eq hP.2]
  · rw [hm', memWriteWords_out (by omega) (by rw [hLen]; simp; omega), hP.2]

private theorem dblStep_sub {pc jalPc dw aw bw : Nat} {s : List (Nat × XyzzFastOp)}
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
      fs'.mem 1014#10 = fs.mem 1014#10 ∧
      fs'.pc = BitVec.ofNat 32 (jalPc + 2) ∧ fs'.getR .x2 = 0x0eec#32 ∧ fs'.getR .x10 = dst ∧
      fs'.f0.entries = [] ∧ F123Eq fs' fs ∧ XyzzPtFrame fs'.mem fs.mem := by
  let cS := clks.take s.length
  let cJ := clks.drop s.length
  have ⟨rS, pcS⟩ := ptRegSetup_run (endPc := jalPc) (clks := cS) hpc hchkS hnone hev hsz hend
    (by rw [List.length_take, hclks]; omega)
  let fb := execXyzzBlock0 s fs
  have hP := ptRegSetup_pres (fs := fs) (steps := s) hnone
  obtain ⟨f', outWs, rJ, hLen, hMod, pc', sp', a10', f0', ff', hm', hFr⟩ :=
    ptJal_fe_sub (fs := fb) (clks := cJ) pcS hR.1 hR.2.1 hR.2.2.1 hR.2.2.2
      ((congrArg BioFifo.entries hP.1.1).trans hf0)
      hdAl hdLo hdHi haAl haHi hbAl hbHi hchkJ htgt hret
      (by rw [List.length_drop, hclks]; omega)
  rw [hdw, haw, hbw, slotVal_eq_of_mem_eq (w := aw) hP.2, slotVal_eq_of_mem_eq (w :=
    bw) hP.2] at hMod
  rw [hdw] at hm'
  refine ⟨f', xyzzRun_cast (rS.trans rJ) rfl rfl (List.take_append_drop s.length clks),
    hMod, fun w h1 h2 hdj => ?_, ?_, pc', sp', a10', f0', dbl_f123_tr ff' hP.1.2, hP.2 ▸ hFr⟩
  · rw [slotVal_eq_of_mem_eq (fs₂ := { fb with mem := memWriteWords fb.mem dw outWs }) hm',
      slotVal_memWriteWords_disj (by omega) (by omega) (by omega), slotVal_eq_of_mem_eq hP.2]
  · rw [hm', memWriteWords_out (by omega) (by rw [hLen]; simp; omega), hP.2]

private theorem dblStep_mulIp {pc jalPc dw bw : Nat} {s : List (Nat × XyzzFastOp)}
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
      fs'.mem 1014#10 = fs.mem 1014#10 ∧
      fs'.pc = BitVec.ofNat 32 (jalPc + 2) ∧ fs'.getR .x2 = 0x0eec#32 ∧ fs'.getR .x10 = dst ∧
      fs'.f0.entries = [] ∧ F123Eq fs' fs ∧ XyzzPtFrame fs'.mem fs.mem := by
  let cS := clks.take s.length
  let cJ := clks.drop s.length
  have ⟨rS, pcS⟩ := ptRegSetup_run (endPc := jalPc) (clks := cS) hpc hchkS hnone hev hsz hend
    (by rw [List.length_take, hclks]; omega)
  let fb := execXyzzBlock0 s fs
  have hP := ptRegSetup_pres (fs := fs) (steps := s) hnone
  obtain ⟨f', outWs, rJ, hLen, hMod, pc', sp', a10', f0', ff', hm', hFr⟩ :=
    ptJal_fe_mul_ip (fs := fb) (clks := cJ) pcS hR.1 hR.2.1 hR.2.2
      ((congrArg BioFifo.entries hP.1.1).trans hf0)
      hdAl hdLo hdHi hbAl hbLo hbHi hchkJ htgt hret
      (by rw [List.length_drop, hclks]; omega)
  rw [hdw, hbw, slotVal_eq_of_mem_eq (w := dw) hP.2, slotVal_eq_of_mem_eq (w := bw) hP.2] at hMod
  rw [hdw] at hm'
  refine ⟨f', xyzzRun_cast (rS.trans rJ) rfl rfl (List.take_append_drop s.length clks),
    hMod, fun w h1 h2 hdj => ?_, ?_, pc', sp', a10', f0', dbl_f123_tr ff' hP.1.2, hP.2 ▸ hFr⟩
  · rw [slotVal_mul_disj hLen hm' h1 (by omega) (by omega) hdj, slotVal_eq_of_mem_eq hP.2]
  · rw [hm', memWriteWords_out (by omega) (by rw [hLen]; simp; omega),
      memWriteWords_out (by simp) (by simp), hP.2]

private theorem dblStep_sqr {pc jalPc dw aw : Nat} {s : List (Nat × XyzzFastOp)}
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
      fs'.mem 1014#10 = fs.mem 1014#10 ∧
      fs'.pc = BitVec.ofNat 32 (jalPc + 2) ∧ fs'.getR .x2 = 0x0eec#32 ∧ fs'.getR .x10 = dst ∧
      fs'.f0.entries = [] ∧ F123Eq fs' fs ∧ XyzzPtFrame fs'.mem fs.mem := by
  let cS := clks.take s.length
  let cJ := clks.drop s.length
  have ⟨rS, pcS⟩ := ptRegSetup_run (endPc := jalPc) (clks := cS) hpc hchkS hnone hev hsz hend
    (by rw [List.length_take, hclks]; omega)
  let fb := execXyzzBlock0 s fs
  have hP := ptRegSetup_pres (fs := fs) (steps := s) hnone
  obtain ⟨f', outWs, rJ, hLen, hMod, pc', sp', a10', f0', ff', hm', hFr⟩ :=
    ptJal_fe_sqr (fs := fb) (clks := cJ) pcS hR.1 hR.2.1 hR.2.2
      ((congrArg BioFifo.entries hP.1.1).trans hf0)
      hdAl hdLo hdHi haAl haLo haHi hchkJ htgt hret
      (by rw [List.length_drop, hclks]; omega)
  rw [hdw, haw, slotVal_eq_of_mem_eq (w := aw) hP.2] at hMod
  rw [hdw] at hm'
  refine ⟨f', xyzzRun_cast (rS.trans rJ) rfl rfl (List.take_append_drop s.length clks),
    hMod, fun w h1 h2 hdj => ?_, ?_, pc', sp', a10', f0', dbl_f123_tr ff' hP.1.2, hP.2 ▸ hFr⟩
  · rw [slotVal_mul_disj hLen hm' h1 (by omega) (by omega) hdj, slotVal_eq_of_mem_eq hP.2]
  · rw [hm', memWriteWords_out (by omega) (by rw [hLen]; simp; omega),
      memWriteWords_out (by simp) (by simp), hP.2]

private theorem xyzz_dbl_prolog_spec {fs : XyzzFastState} {ra : BitVec 32} {clks : List (BitVec 30)}
    (hpc : fs.pc = 0x0054#32) (hsp : fs.getR .x2 = 0x0eec#32) (hra : fs.getR .x1 = ra)
    (hchk : checkXyzzBlock 0x0054 (xyzzDblSeq.take 4) = true) (hclks : clks.length = 4) :
    let sp : BitVec 32 := 0x0eec#32
    let ns (pc : BitVec 32) : XyzzObsStepClass :=
      { pc := pc, memClass := .none, status := some .stepped }
    ∃ fs' : XyzzFastState,
      XyzzRun [0x0054#32, 0x0056#32, 0x0058#32, 0x005a#32]
        [ { pc := 0x0054#32, memClass := .exact true (sp + 236#32) 4, status := some .stepped }
        , ns 0x0056#32, ns 0x0058#32, ns 0x005a#32 ] fs clks fs' ∧
      fs'.pc = 0x005c#32 ∧ fs'.getR .x2 = sp ∧
      fs'.getR .x10 = sp + 128#32 ∧ fs'.getR .x11 = sp + 32#32 ∧ fs'.getR .x12 = sp + 32#32 ∧
      FifosEq fs' fs ∧ fs'.mem 1014#10 = ra ∧
      (∀ w, 955 ≤ w → w + 8 ≤ 1011 → slotVal fs' w = slotVal fs w) ∧
      XyzzPtFrame fs'.mem fs.mem := by
  intro sp ns
  have hEx := dbl_sp_ec_slot
  rcases fs with ⟨pc0, ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15⟩,
    r26, r27, m0, bf0, bf1, bf2, bf3⟩
  change pc0 = 0x0054#32 at hpc
  change r2 = sp at hsp
  change r1 = ra at hra
  subst pc0 r2 r1
  let fs0 : XyzzFastState :=
    ⟨0x0054#32, ⟨ra, sp, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15⟩,
      r26, r27, m0, bf0, bf1, bf2, bf3⟩
  have hRun := xyzzRun_block_anyClks 0x0054 (xyzzDblSeq.take 4) clks fs0 rfl
    (by simp [xyzzDblSeq, hclks]) rfl hchk
    ⟨⟨hEx.1, hEx.2.1, hEx.2.2.1⟩, trivial, trivial, trivial, trivial⟩
  let fs' := execXyzzBlock0 (xyzzDblSeq.take 4) fs0
  have hpc' : fs'.pc = 0x005c#32 :=
    execXyzzBlock0_pc (xyzzDblSeq.take 4) 0x0054 fs0 rfl (by decide) (by decide)
  have hmEq : fs'.mem = fun a => if a == 1014#10 then ra else m0 a := by
    have hraw : fs'.mem =
        fun a => if a == (0x0eec#32 + 0xec#32).extractLsb' 2 10 then ra else m0 a := rfl
    rw [hraw, hEx.2.2.2]
  have h1x2 : fs'.getR .x2 = sp := rfl
  have h1x10 : fs'.getR .x10 = sp + 128#32 := rfl
  have h1x11 : fs'.getR .x11 = sp + 32#32 := rfl
  have h1x12 : fs'.getR .x12 = sp + 32#32 := BitVec.zero_add (sp + 32#32)
  have h1ff : FifosEq fs' fs0 :=
    ⟨(rfl : fs'.f0 = bf0), (rfl : fs'.f1 = bf1), (rfl : fs'.f2 = bf2), (rfl : fs'.f3 = bf3)⟩
  refine ⟨fs', xyzzRun_cast hRun rfl rfl rfl, hpc', h1x2, h1x10, h1x11, h1x12, h1ff,
    by rw [hmEq]; simp, ?_, ?_⟩
  · intro w hwLo hwHi
    apply slotVal_congr
    intro k hk
    rw [hmEq]
    have hne : BitVec.ofNat 10 (w + k) ≠ 1014#10 := fun h => by
      have hn := congrArg BitVec.toNat h
      simp only [BitVec.toNat_ofNat] at hn
      omega
    simp [beq_false_of_ne hne]
  · rw [hmEq]
    exact xyzzPtFrame_writeWord_ctrl (Or.inr (Or.inr rfl))

private theorem xyzzDblRetPcs_ok :
    checkValidRetPcs [0x005e, 0x0064, 0x006a, 0x0070, 0x0076, 0x007e, 0x0086, 0x008c, 0x0092,
      0x009a, 0x00a2, 0x00a8, 0x00ae, 0x00b4, 0x00ba, 0x00c2, 0x00c6, 0x00ce] = true := by
  decide +kernel

private theorem xyzz_dbl_ret {pc : Nat}
    (hmem : pc ∈ [0x005e, 0x0064, 0x006a, 0x0070, 0x0076, 0x007e, 0x0086, 0x008c, 0x0092,
      0x009a, 0x00a2, 0x00a8, 0x00ae, 0x00b4, 0x00ba, 0x00c2, 0x00c6, 0x00ce]) :
    ValidRetPc (BitVec.ofNat 32 pc) :=
  validRetPc_of_check xyzzDblRetPcs_ok hmem

/-- `xyzz_dbl` Part 1 (`0x0054..0x0090`, `5,362` steps): computes `U, V, W, ZZZ', Y*W, X+ZZ,
X-ZZ, ZZ', S` on the stack frame `sp = 0x0eec`. -/
private theorem xyzz_dbl_part1 {fs : XyzzFastState} {ra : BitVec 32} {clks : List (BitVec 30)}
    (hpc : fs.pc = 0x0054#32) (hsp : fs.getR .x2 = 0x0eec#32) (hra : fs.getR .x1 = ra)
    (hf0 : fs.f0.entries = []) (hclks : clks.length = 5362) :
    let P := fsXyzzPt fs
    let sp : BitVec 32 := 0x0eec#32
    ∃ (fs' : XyzzFastState) (u v w : Nat),
      XyzzRun xyzzDblPcs1 xyzzDblObs1 fs clks fs' ∧
      u % p256 = fpAdd P.Y P.Y ∧ v % p256 = montSqr u ∧ w % p256 = montMul u v ∧
      slotVal fs' 979 % p256 = montMul P.ZZZ w ∧
      slotVal fs' 963 % p256 = montMul P.Y w ∧
      slotVal fs' 987 % p256 = fpAdd P.X P.ZZ ∧
      slotVal fs' 1003 % p256 = fpSub P.X P.ZZ ∧
      slotVal fs' 971 % p256 = montMul P.ZZ v ∧
      slotVal fs' 995 % p256 = montMul v P.X ∧
      fs'.pc = 0x0092#32 ∧ fs'.getR .x2 = sp ∧ fs'.f0.entries = [] ∧
      F123Eq fs' fs ∧ fs'.mem 1014#10 = ra ∧ XyzzPtFrame fs'.mem fs.mem := by
  intro P sp
  let pX := sp; let pY := sp + 32#32; let pZZ := sp + 64#32; let pZZZ := sp + 96#32
  let pT0 := sp + 128#32; let pT1 := sp + 160#32; let pT2 := sp + 192#32
  have h0 : checkXyzzSeq 0x0054 (xyzzDblSeq.drop 0) = true := xyzzDblSeq_chk
  have ⟨b1, r⟩ := checkXyzzSeq_split_drop (n := 4) (pc' := 0x005c) h0 rfl
  have ⟨j1, r⟩ := checkXyzzSeq_step_drop (sz := 2) (op := .jal .x1 0x039c#32) (pc' :=
    0x005e) r rfl rfl
  have ⟨b2, r⟩ := checkXyzzSeq_split_drop (n := 2) (pc' := 0x0062) r rfl
  have ⟨j2, r⟩ := checkXyzzSeq_step_drop (sz := 2) (op := .jal .x1 0x016e#32) (pc' :=
    0x0064) r rfl rfl
  have ⟨b3, r⟩ := checkXyzzSeq_split_drop (n := 2) (pc' := 0x0068) r rfl
  have ⟨j3, r⟩ := checkXyzzSeq_step_drop (sz := 2) (op := .jal .x1 0x016e#32) (pc' :=
    0x006a) r rfl rfl
  have ⟨b4, r⟩ := checkXyzzSeq_split_drop (n := 2) (pc' := 0x006e) r rfl
  have ⟨j4, r⟩ := checkXyzzSeq_step_drop (sz := 2) (op := .jal .x1 0x0168#32) (pc' :=
    0x0070) r rfl rfl
  have ⟨b5, r⟩ := checkXyzzSeq_split_drop (n := 2) (pc' := 0x0074) r rfl
  have ⟨j5, r⟩ := checkXyzzSeq_step_drop (sz := 2) (op := .jal .x1 0x0162#32) (pc' :=
    0x0076) r rfl rfl
  have ⟨b6, r⟩ := checkXyzzSeq_split_drop (n := 3) (pc' := 0x007c) r rfl
  have ⟨j6, r⟩ := checkXyzzSeq_step_drop (sz := 2) (op := .jal .x1 0x037c#32) (pc' :=
    0x007e) r rfl rfl
  have ⟨b7, r⟩ := checkXyzzSeq_split_drop (n := 3) (pc' := 0x0084) r rfl
  have ⟨j7, r⟩ := checkXyzzSeq_step_drop (sz := 2) (op := .jal .x1 0x03b4#32) (pc' :=
    0x0086) r rfl rfl
  have ⟨b8, r⟩ := checkXyzzSeq_split_drop (n := 2) (pc' := 0x008a) r rfl
  have ⟨j8, r⟩ := checkXyzzSeq_step_drop (sz := 2) (op := .jal .x1 0x014c#32) (pc' :=
    0x008c) r rfl rfl
  have ⟨b9, r⟩ := checkXyzzSeq_split_drop (n := 2) (pc' := 0x0090) r rfl
  have ⟨j9, _⟩ := checkXyzzSeq_step_drop (sz := 2) (op := .jal .x1 0x0146#32) (pc' :=
    0x0092) r rfl rfl
  let c0 := clks.take 4; let c1 := (clks.drop 4).take 138
  let c2 := (clks.drop 142).take 820; let c3 := (clks.drop 962).take 819
  let c4 := (clks.drop 1781).take 819; let c5 := (clks.drop 2600).take 819
  let c6 := (clks.drop 3419).take 141; let c7 := (clks.drop 3560).take 164
  let c8 := (clks.drop 3724).take 819; let c9 := clks.drop 4543
  have hSplit : clks = c0 ++ c1 ++ c2 ++ c3 ++ c4 ++ c5 ++ c6 ++ c7 ++ c8 ++ c9 := by
    calc clks = c0 ++ clks.drop 4 := (List.take_append_drop 4 clks).symm
      _ = _ := by
        rw [xyzz_drop_cut clks 4 138, xyzz_drop_cut clks 142 820, xyzz_drop_cut clks 962 819,
          xyzz_drop_cut clks 1781 819, xyzz_drop_cut clks 2600 819, xyzz_drop_cut clks 3419 141,
          xyzz_drop_cut clks 3560 164, xyzz_drop_cut clks 3724 819]
        simp [c1, c2, c3, c4, c5, c6, c7, c8, c9]
  -- 1. Prolog + fe_add(T0, Y, Y) -> U at 987
  obtain ⟨f0, r0, pc0, sp0, a10_0, a11_0, a12_0, ff0, ra0, sl0, fr0⟩ :=
    xyzz_dbl_prolog_spec (clks := c0) hpc hsp hra (checkXyzzBlock_of_seq b1 (by decide))
      (by simp [c0, hclks])
  obtain ⟨f1, o1, r1, l1, hU, pc1, sp1, _, f0_1, ff1, m1, fr1⟩ :=
    ptJal_fe_add (fs := f0) (clks := c1) pc0 sp0 a10_0 a11_0 a12_0
      ((congrArg BioFifo.entries ff0.1).trans hf0)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      j1 (by decide) (xyzz_dbl_ret (by simp)) (by simp [c1, hclks])
  have hU' : slotVal f1 987 % p256 = fpAdd P.Y P.Y := by
    rw [show pT0.toNat / 4 = 987 by decide, show pY.toNat / 4 = 963 by decide,
      sl0 963 (by decide) (by decide)] at hU
    exact hU
  have h1s : ∀ w, 955 ≤ w → w + 8 ≤ 987 → slotVal f1 w = slotVal fs w := fun w h1 h2 => by
    rw [show pT0.toNat / 4 = 987 by decide] at m1
    rw [slotVal_eq_of_mem_eq (fs₂ := { f0 with mem := memWriteWords f0.mem 987 o1 }) m1,
      slotVal_memWriteWords_disj (by omega) (by omega) (Or.inr (by omega)), sl0 w h1 (by omega)]
  have hra1 : f1.mem 1014#10 = ra := by
    rw [m1, show pT0.toNat / 4 = 987 by decide, memWriteWords_out (by omega) (by simp; omega)]
    exact ra0
  -- 2. fe_sqr(T1, T0) -> V at 995
  obtain ⟨f2, r2, hV, h2s, hra2, pc2, sp2, _, f0_2, ff2, fr2⟩ :=
    dblStep_sqr (fs := f1) (pc := 0x005e) (jalPc := 0x0062) (dw := 995) (aw := 987)
      (s := (xyzzDblSeq.drop 5).take 2) (off := 0x016e#32) (dst := pT1) (a := pT0) (clks := c2)
      pc1 f0_1 (checkXyzzBlock_of_seq b2 (by decide)) (by decide) (by decide) (by decide)
      (by decide) (by
        rcases f1 with ⟨_, ⟨_, r2, _, _, _, _, _, _, _, _, _, _, _, _, _⟩, _, _, _, _, _, _, _⟩
        change r2 = sp at sp1
        subst r2
        exact ⟨rfl, rfl, rfl⟩)
      j2 (by decide) (xyzz_dbl_ret (by simp)) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by simp [c2, hclks, xyzzDblSeq])
  -- 3. fe_mul_ip(T0, T1) -> W at 987
  obtain ⟨f3, r3, hW, h3s, hra3, pc3, sp3, _, f0_3, ff3, fr3⟩ :=
    dblStep_mulIp (fs := f2) (pc := 0x0064) (jalPc := 0x0068) (dw := 987) (bw := 995)
      (s := (xyzzDblSeq.drop 8).take 2) (off := 0x016e#32) (dst := pT0) (b := pT1) (clks := c3)
      pc2 f0_2 (checkXyzzBlock_of_seq b3 (by decide)) (by decide) (by decide) (by decide)
      (by decide) (by
        rcases f2 with ⟨_, ⟨_, q2, _, _, _, _, _, _, _, _, _, _, _, _, _⟩, _, _, _, _, _, _, _⟩
        change q2 = sp at sp2
        subst q2
        exact ⟨rfl, rfl, rfl⟩)
      j3 (by decide) (xyzz_dbl_ret (by simp)) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by simp [c3, hclks, xyzzDblSeq])
  rw [h2s 987 (by decide) (by decide) (Or.inr (by decide))] at hW
  -- 4. fe_mul_ip(ZZZ, T0) -> ZZZ' at 979
  obtain ⟨f4, r4, hZZZ, h4s, hra4, pc4, sp4, _, f0_4, ff4, fr4⟩ :=
    dblStep_mulIp (fs := f3) (pc := 0x006a) (jalPc := 0x006e) (dw := 979) (bw := 987)
      (s := (xyzzDblSeq.drop 11).take 2) (off := 0x0168#32) (dst := pZZZ) (b := pT0) (clks := c4)
      pc3 f0_3 (checkXyzzBlock_of_seq b4 (by decide)) (by decide) (by decide) (by decide)
      (by decide) (by
        rcases f3 with ⟨_, ⟨_, q2, _, _, _, _, _, _, _, _, _, _, _, _, _⟩, _, _, _, _, _, _, _⟩
        change q2 = sp at sp3
        subst q2
        exact ⟨rfl, rfl, rfl⟩)
      j4 (by decide) (xyzz_dbl_ret (by simp)) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by simp [c4, hclks, xyzzDblSeq])
  rw [h3s 979 (by decide) (by decide) (Or.inr (by decide)),
    h2s 979 (by decide) (by decide) (Or.inr (by decide)), h1s 979 (by decide) (by decide)] at hZZZ
  -- 5. fe_mul_ip(Y, T0) -> Y*W at 963
  obtain ⟨f5, r5, hYW, h5s, hra5, pc5, sp5, _, f0_5, ff5, fr5⟩ :=
    dblStep_mulIp (fs := f4) (pc := 0x0070) (jalPc := 0x0074) (dw := 963) (bw := 987)
      (s := (xyzzDblSeq.drop 14).take 2) (off := 0x0162#32) (dst := pY) (b := pT0) (clks := c5)
      pc4 f0_4 (checkXyzzBlock_of_seq b5 (by decide)) (by decide) (by decide) (by decide)
      (by decide) (by
        rcases f4 with ⟨_, ⟨_, q2, _, _, _, _, _, _, _, _, _, _, _, _, _⟩, _, _, _, _, _, _, _⟩
        change q2 = sp at sp4
        subst q2
        exact ⟨rfl, rfl, rfl⟩)
      j5 (by decide) (xyzz_dbl_ret (by simp)) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by simp [c5, hclks, xyzzDblSeq])
  rw [h4s 963 (by decide) (by decide) (Or.inr (by decide)),
    h3s 963 (by decide) (by decide) (Or.inr (by decide)),
    h2s 963 (by decide) (by decide) (Or.inr (by decide)),
    h1s 963 (by decide) (by decide),
    h4s 987 (by decide) (by decide) (Or.inl (by decide))] at hYW
  -- 6. fe_add(T0, X, ZZ) -> X+ZZ at 987
  obtain ⟨f6, r6, hXPZ, h6s, hra6, pc6, sp6, _, f0_6, ff6, fr6⟩ :=
    dblStep_add (fs := f5) (pc := 0x0076) (jalPc := 0x007c) (dw := 987) (aw := 955) (bw := 971)
      (s := (xyzzDblSeq.drop 17).take 3) (off := 0x037c#32) (dst := pT0) (a := pX) (b := pZZ)
      (clks := c6) pc5 f0_5 (checkXyzzBlock_of_seq b6 (by decide)) (by decide) (by decide)
      (by decide) (by decide) (by
        rcases f5 with ⟨_, ⟨_, q2, _, _, _, _, _, _, _, _, _, _, _, _, _⟩, _, _, _, _, _, _, _⟩
        change q2 = sp at sp5
        subst q2
        exact ⟨rfl, rfl, BitVec.zero_add sp, rfl⟩)
      j6 (by decide) (xyzz_dbl_ret (by simp)) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by simp [c6, hclks, xyzzDblSeq])
  have hX5 : slotVal f5 955 = P.X := by
    rw [h5s 955 (by decide) (by decide) (Or.inr (by decide)),
      h4s 955 (by decide) (by decide) (Or.inr (by decide)),
      h3s 955 (by decide) (by decide) (Or.inr (by decide)),
      h2s 955 (by decide) (by decide) (Or.inr (by decide)), h1s 955 (by decide) (by decide)]
    rfl
  have hZZ5 : slotVal f5 971 = P.ZZ := by
    rw [h5s 971 (by decide) (by decide) (Or.inl (by decide)),
      h4s 971 (by decide) (by decide) (Or.inr (by decide)),
      h3s 971 (by decide) (by decide) (Or.inr (by decide)),
      h2s 971 (by decide) (by decide) (Or.inr (by decide)), h1s 971 (by decide) (by decide)]
    rfl
  rw [hX5, hZZ5] at hXPZ
  -- 7. fe_sub(T2, X, ZZ) -> X-ZZ at 1003
  obtain ⟨f7, r7, hXMZ, h7s, hra7, pc7, sp7, _, f0_7, ff7, fr7⟩ :=
    dblStep_sub (fs := f6) (pc := 0x007e) (jalPc := 0x0084) (dw := 1003) (aw := 955) (bw := 971)
      (s := (xyzzDblSeq.drop 21).take 3) (off := 0x03b4#32) (dst := pT2) (a := pX) (b := pZZ)
      (clks := c7) pc6 f0_6 (checkXyzzBlock_of_seq b7 (by decide)) (by decide) (by decide)
      (by decide) (by decide) (by
        rcases f6 with ⟨_, ⟨_, q2, _, _, _, _, _, _, _, _, _, _, _, _, _⟩, _, _, _, _, _, _, _⟩
        change q2 = sp at sp6
        subst q2
        exact ⟨rfl, rfl, BitVec.zero_add sp, rfl⟩)
      j7 (by decide) (xyzz_dbl_ret (by simp)) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by simp [c7, hclks, xyzzDblSeq])
  rw [h6s 955 (by decide) (by decide) (Or.inr (by decide)),
    h6s 971 (by decide) (by decide) (Or.inr (by decide)), hX5, hZZ5] at hXMZ
  -- 8. fe_mul_ip(ZZ, T1) -> ZZ' at 971
  obtain ⟨f8, r8, hZZ', h8s, hra8, pc8, sp8, _, f0_8, ff8, fr8⟩ :=
    dblStep_mulIp (fs := f7) (pc := 0x0086) (jalPc := 0x008a) (dw := 971) (bw := 995)
      (s := (xyzzDblSeq.drop 25).take 2) (off := 0x014c#32) (dst := pZZ) (b := pT1) (clks := c8)
      pc7 f0_7 (checkXyzzBlock_of_seq b8 (by decide)) (by decide) (by decide) (by decide)
      (by decide) (by
        rcases f7 with ⟨_, ⟨_, q2, _, _, _, _, _, _, _, _, _, _, _, _, _⟩, _, _, _, _, _, _, _⟩
        change q2 = sp at sp7
        subst q2
        exact ⟨rfl, rfl, rfl⟩)
      j8 (by decide) (xyzz_dbl_ret (by simp)) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by simp [c8, hclks, xyzzDblSeq])
  have hV7 : slotVal f7 995 = slotVal f2 995 := by
    rw [h7s 995 (by decide) (by decide) (Or.inr (by decide)),
      h6s 995 (by decide) (by decide) (Or.inl (by decide)),
      h5s 995 (by decide) (by decide) (Or.inl (by decide)),
      h4s 995 (by decide) (by decide) (Or.inl (by decide)),
      h3s 995 (by decide) (by decide) (Or.inl (by decide))]
  rw [h7s 971 (by decide) (by decide) (Or.inr (by decide)),
    h6s 971 (by decide) (by decide) (Or.inr (by decide)), hZZ5, hV7] at hZZ'
  -- 9. fe_mul_ip(T1, X) -> S = V*X at 995
  obtain ⟨f9, r9, hS, h9s, hra9, pc9, sp9, _, f0_9, ff9, fr9⟩ :=
    dblStep_mulIp (fs := f8) (pc := 0x008c) (jalPc := 0x0090) (dw := 995) (bw := 955)
      (s := (xyzzDblSeq.drop 28).take 2) (off := 0x0146#32) (dst := pT1) (b := pX) (clks := c9)
      pc8 f0_8 (checkXyzzBlock_of_seq b9 (by decide)) (by decide) (by decide) (by decide)
      (by decide) (by
        rcases f8 with ⟨_, ⟨_, q2, _, _, _, _, _, _, _, _, _, _, _, _, _⟩, _, _, _, _, _, _, _⟩
        change q2 = sp at sp8
        subst q2
        exact ⟨rfl, rfl, BitVec.zero_add sp⟩)
      j9 (by decide) (xyzz_dbl_ret (by simp)) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by simp [c9, hclks, xyzzDblSeq])
  rw [h8s 995 (by decide) (by decide) (Or.inl (by decide)), hV7,
    h8s 955 (by decide) (by decide) (Or.inr (by decide)),
    h7s 955 (by decide) (by decide) (Or.inr (by decide)),
    h6s 955 (by decide) (by decide) (Or.inr (by decide)), hX5] at hS
  have hfull0 := ((((((((r0.trans r1).trans r2).trans r3).trans r4).trans r5).trans
    r6).trans r7).trans r8).trans r9
  have hfull : XyzzRun xyzzDblPcs1 xyzzDblObs1 fs clks f9 := xyzzRun_cast hfull0
    (by dsimp only [xyzzDblPcs1, blockPcs, xyzzDblSeq, List.drop_succ_cons, List.drop_zero,
          List.take_succ_cons, List.take_zero]
        simp only [List.append_assoc, List.cons_append, List.nil_append]
        rfl)
    (by dsimp only [xyzzDblObs1, blockPcs, xyzzDblSeq, List.drop_succ_cons, List.drop_zero,
          List.take_succ_cons, List.take_zero, List.map_cons, List.map_nil]
        simp only [List.append_assoc, List.cons_append, List.nil_append]
        rfl)
    hSplit.symm
  refine ⟨f9, slotVal f1 987, slotVal f2 995, slotVal f3 987, hfull, hU', hV, hW,
    by rw [h9s 979 (by decide) (by decide) (Or.inr (by decide)),
           h8s 979 (by decide) (by decide) (Or.inl (by decide)),
           h7s 979 (by decide) (by decide) (Or.inr (by decide)),
           h6s 979 (by decide) (by decide) (Or.inr (by decide)),
           h5s 979 (by decide) (by decide) (Or.inl (by decide))]; exact hZZZ,
    by rw [h9s 963 (by decide) (by decide) (Or.inr (by decide)),
           h8s 963 (by decide) (by decide) (Or.inr (by decide)),
           h7s 963 (by decide) (by decide) (Or.inr (by decide)),
           h6s 963 (by decide) (by decide) (Or.inr (by decide))]; exact hYW,
    by rw [h9s 987 (by decide) (by decide) (Or.inr (by decide)),
           h8s 987 (by decide) (by decide) (Or.inl (by decide)),
           h7s 987 (by decide) (by decide) (Or.inr (by decide))]; exact hXPZ,
    by rw [h9s 1003 (by decide) (by decide) (Or.inl (by decide)),
           h8s 1003 (by decide) (by decide) (Or.inl (by decide))]; exact hXMZ,
    by rw [h9s 971 (by decide) (by decide) (Or.inr (by decide))]; exact hZZ',
    hS, pc9, sp9, f0_9,
    dbl_f123_tr ff9 (dbl_f123_tr ff8 (dbl_f123_tr ff7 (dbl_f123_tr ff6 (dbl_f123_tr ff5
      (dbl_f123_tr ff4 (dbl_f123_tr ff3 (dbl_f123_tr ff2 (dbl_f123_tr ff1 ff0.2)))))))),
    hra9.trans (hra8.trans (hra7.trans (hra6.trans (hra5.trans (hra4.trans (hra3.trans
      (hra2.trans hra1))))))),
    fr9.trans (fr8.trans (fr7.trans (fr6.trans (fr5.trans (fr4.trans (fr3.trans (fr2.trans
      (fr1.trans fr0))))))))⟩

/-- `xyzz_dbl` Part 2 (`0x0092..0x00d0`, `3,395` steps): computes `M, X', Y'`, restores `ra`,
and returns. -/
private theorem xyzz_dbl_part2 {fs : XyzzFastState} {ra : BitVec 32} {clks : List (BitVec 30)}
    (hpc : fs.pc = 0x0092#32) (hsp : fs.getR .x2 = 0x0eec#32) (hf0 : fs.f0.entries = [])
    (hraMem : fs.mem 1014#10 = ra) (hret : ValidRetPc ra) (hclks : clks.length = 3395) :
    let sp : BitVec 32 := 0x0eec#32
    ∃ (fs' : XyzzFastState) (d2 d3 m m2 x1 smx y1 : Nat),
      XyzzRun xyzzDblPcs2 xyzzDblObs2 fs clks fs' ∧
      d2 % p256 = fpAdd (slotVal fs 1003) (slotVal fs 1003) ∧
      d3 % p256 = fpAdd (slotVal fs 1003) d2 ∧
      m % p256 = montMul (slotVal fs 987) d3 ∧
      m2 % p256 = montSqr m ∧
      x1 % p256 = fpSub m2 (slotVal fs 995) ∧
      slotVal fs' 955 % p256 = fpSub x1 (slotVal fs 995) ∧
      smx % p256 = fpSub (slotVal fs 995) (slotVal fs' 955) ∧
      y1 % p256 = montMul smx m ∧
      slotVal fs' 963 % p256 = fpSub y1 (slotVal fs 963) ∧
      slotVal fs' 971 = slotVal fs 971 ∧ slotVal fs' 979 = slotVal fs 979 ∧
      fs'.pc = ra ∧ fs'.getR .x1 = ra ∧ fs'.getR .x2 = sp ∧ fs'.f0.entries = [] ∧
      F123Eq fs' fs ∧ XyzzPtFrame fs'.mem fs.mem := by
  intro sp
  let pX := sp; let pY := sp + 32#32
  let pT0 := sp + 128#32; let pT1 := sp + 160#32; let pT2 := sp + 192#32
  have h0 : checkXyzzSeq 0x0054 (xyzzDblSeq.drop 0) = true := xyzzDblSeq_chk
  have ⟨_, r⟩ := checkXyzzSeq_split_drop (n := 31) (pc' := 0x0092) h0 rfl
  have ⟨b10, r⟩ := checkXyzzSeq_split_drop (n := 3) (pc' := 0x0098) r rfl
  have ⟨j10, r⟩ := checkXyzzSeq_step_drop (sz := 2) (op := .jal .x1 0x0360#32) (pc' :=
    0x009a) r rfl rfl
  have ⟨b11, r⟩ := checkXyzzSeq_split_drop (n := 3) (pc' := 0x00a0) r rfl
  have ⟨j11, r⟩ := checkXyzzSeq_step_drop (sz := 2) (op := .jal .x1 0x0358#32) (pc' :=
    0x00a2) r rfl rfl
  have ⟨b12, r⟩ := checkXyzzSeq_split_drop (n := 2) (pc' := 0x00a6) r rfl
  have ⟨j12, r⟩ := checkXyzzSeq_step_drop (sz := 2) (op := .jal .x1 0x0130#32) (pc' :=
    0x00a8) r rfl rfl
  have ⟨b13, r⟩ := checkXyzzSeq_split_drop (n := 2) (pc' := 0x00ac) r rfl
  have ⟨j13, r⟩ := checkXyzzSeq_step_drop (sz := 2) (op := .jal .x1 0x0124#32) (pc' :=
    0x00ae) r rfl rfl
  have ⟨b14, r⟩ := checkXyzzSeq_split_drop (n := 2) (pc' := 0x00b2) r rfl
  have ⟨j14, r⟩ := checkXyzzSeq_step_drop (sz := 2) (op := .jal .x1 0x0386#32) (pc' :=
    0x00b4) r rfl rfl
  have ⟨b15, r⟩ := checkXyzzSeq_split_drop (n := 2) (pc' := 0x00b8) r rfl
  have ⟨j15, r⟩ := checkXyzzSeq_step_drop (sz := 2) (op := .jal .x1 0x0380#32) (pc' :=
    0x00ba) r rfl rfl
  have ⟨b16, r⟩ := checkXyzzSeq_split_drop (n := 3) (pc' := 0x00c0) r rfl
  have ⟨j16, r⟩ := checkXyzzSeq_step_drop (sz := 2) (op := .jal .x1 0x0378#32) (pc' :=
    0x00c2) r rfl rfl
  have ⟨b17, r⟩ := checkXyzzSeq_split_drop (n := 1) (pc' := 0x00c4) r rfl
  have ⟨j17, r⟩ := checkXyzzSeq_step_drop (sz := 2) (op := .jal .x1 0x0112#32) (pc' :=
    0x00c6) r rfl rfl
  have ⟨b18, r⟩ := checkXyzzSeq_split_drop (n := 3) (pc' := 0x00cc) r rfl
  have ⟨j18, r⟩ := checkXyzzSeq_step_drop (sz := 2) (op := .jal .x1 0x036c#32) (pc' :=
    0x00ce) r rfl rfl
  have ⟨sLw, r⟩ := checkXyzzSeq_step_drop (sz := 2) (op := .lw .x1 .x2 0xec#32) (pc' :=
    0x00d0) r rfl rfl
  have ⟨sRet, _⟩ := checkXyzzSeq_step_drop (sz := 2) (op := .jalr .x0 .x1 0#32) (pc' :=
    0x00d2) r rfl rfl
  let c10 := clks.take 141; let c11 := (clks.drop 141).take 141
  let c12 := (clks.drop 282).take 819; let c13 := (clks.drop 1101).take 820
  let c14 := (clks.drop 1921).take 163; let c15 := (clks.drop 2084).take 163
  let c16 := (clks.drop 2247).take 164; let c17 := (clks.drop 2411).take 818
  let c18 := (clks.drop 3229).take 164
  let cLw := clks[3393]'(by omega); let cRet := clks[3394]'(by omega)
  have hSplit : clks = c10 ++ c11 ++ c12 ++ c13 ++ c14 ++ c15 ++ c16 ++ c17 ++ c18 ++
      [cLw] ++ [cRet] := by
    calc clks = c10 ++ clks.drop 141 := (List.take_append_drop 141 clks).symm
      _ = _ := by
        rw [xyzz_drop_cut clks 141 141, xyzz_drop_cut clks 282 819, xyzz_drop_cut clks 1101 820,
          xyzz_drop_cut clks 1921 163, xyzz_drop_cut clks 2084 163, xyzz_drop_cut clks 2247 164,
          xyzz_drop_cut clks 2411 818, xyzz_drop_cut clks 3229 164,
          xyzz_drop_split1 clks 3393 (by omega), xyzz_drop_split1 clks 3394 (by omega),
          show clks.drop (3394 + 1) = [] from List.drop_eq_nil_of_le (by omega), List.append_nil]
        simp [c11, c12, c13, c14, c15, c16, c17, c18, cLw, cRet]
  -- 10. fe_add(X, T2, T2) -> d2 at 955
  obtain ⟨f10, r10, hd2, h10s, hra10, pc10, sp10, _, f0_10, ff10, fr10⟩ :=
    dblStep_add (fs := fs) (pc := 0x0092) (jalPc := 0x0098) (dw := 955) (aw := 1003) (bw := 1003)
      (s := (xyzzDblSeq.drop 31).take 3) (off := 0x0360#32) (dst := pX) (a := pT2) (b := pT2)
      (clks := c10) hpc hf0 (checkXyzzBlock_of_seq b10 (by decide)) (by decide) (by decide)
      (by decide) (by decide) (by
        rcases fs with ⟨_, ⟨_, r2, _, _, _, _, _, _, _, _, _, _, _, _, _⟩, _, _, _, _, _, _, _⟩
        change r2 = sp at hsp
        subst r2
        exact ⟨rfl, BitVec.zero_add sp, rfl, BitVec.zero_add pT2⟩)
      j10 (by decide) (xyzz_dbl_ret (by simp)) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by simp [c10, hclks, xyzzDblSeq])
  -- 11. fe_add(T2, T2, X) -> d3 at 1003
  obtain ⟨f11, r11, hd3, h11s, hra11, pc11, sp11, _, f0_11, ff11, fr11⟩ :=
    dblStep_add (fs := f10) (pc := 0x009a) (jalPc := 0x00a0) (dw := 1003) (aw := 1003) (bw := 955)
      (s := (xyzzDblSeq.drop 35).take 3) (off := 0x0358#32) (dst := pT2) (a := pT2) (b := pX)
      (clks := c11) pc10 f0_10 (checkXyzzBlock_of_seq b11 (by decide)) (by decide) (by decide)
      (by decide) (by decide) (by
        rcases f10 with ⟨_, ⟨_, r2, _, _, _, _, _, _, _, _, _, _, _, _, _⟩, _, _, _, _, _, _, _⟩
        change r2 = sp at sp10
        subst r2
        exact ⟨rfl, rfl, BitVec.zero_add pT2, BitVec.zero_add sp⟩)
      j11 (by decide) (xyzz_dbl_ret (by simp)) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by simp [c11, hclks, xyzzDblSeq])
  rw [h10s 1003 (by decide) (by decide) (Or.inl (by decide))] at hd3
  -- 12. fe_mul_ip(T0, T2) -> M at 987
  obtain ⟨f12, r12, hm, h12s, hra12, pc12, sp12, _, f0_12, ff12, fr12⟩ :=
    dblStep_mulIp (fs := f11) (pc := 0x00a2) (jalPc := 0x00a6) (dw := 987) (bw := 1003)
      (s := (xyzzDblSeq.drop 39).take 2) (off := 0x0130#32) (dst := pT0) (b := pT2) (clks := c12)
      pc11 f0_11 (checkXyzzBlock_of_seq b12 (by decide)) (by decide) (by decide) (by decide)
      (by decide) (by
        rcases f11 with ⟨_, ⟨_, r2, _, _, _, _, _, _, _, _, _, _, _, _, _⟩, _, _, _, _, _, _, _⟩
        change r2 = sp at sp11
        subst r2
        exact ⟨rfl, rfl, rfl⟩)
      j12 (by decide) (xyzz_dbl_ret (by simp)) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by simp [c12, hclks, xyzzDblSeq])
  rw [h11s 987 (by decide) (by decide) (Or.inr (by decide)),
    h10s 987 (by decide) (by decide) (Or.inl (by decide))] at hm
  -- 13. fe_sqr(X, T0) -> M^2 at 955
  obtain ⟨f13, r13, hm2, h13s, hra13, pc13, sp13, a10_13, f0_13, ff13, fr13⟩ :=
    dblStep_sqr (fs := f12) (pc := 0x00a8) (jalPc := 0x00ac) (dw := 955) (aw := 987)
      (s := (xyzzDblSeq.drop 42).take 2) (off := 0x0124#32) (dst := pX) (a := pT0) (clks := c13)
      pc12 f0_12 (checkXyzzBlock_of_seq b13 (by decide)) (by decide) (by decide) (by decide)
      (by decide) (by
        rcases f12 with ⟨_, ⟨_, r2, _, _, _, _, _, _, _, _, _, _, _, _, _⟩, _, _, _, _, _, _, _⟩
        change r2 = sp at sp12
        subst r2
        exact ⟨rfl, BitVec.zero_add sp, rfl⟩)
      j13 (by decide) (xyzz_dbl_ret (by simp)) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by simp [c13, hclks, xyzzDblSeq])
  have hS13 : slotVal f13 995 = slotVal fs 995 := by
    rw [h13s 995 (by decide) (by decide) (Or.inl (by decide)),
      h12s 995 (by decide) (by decide) (Or.inl (by decide)),
      h11s 995 (by decide) (by decide) (Or.inr (by decide)),
      h10s 995 (by decide) (by decide) (Or.inl (by decide))]
  -- 14. fe_sub(X, X, T1) -> x1 = M^2 - S at 955
  obtain ⟨f14, r14, hx1, h14s, hra14, pc14, sp14, a10_14, f0_14, ff14, fr14⟩ :=
    dblStep_sub (fs := f13) (pc := 0x00ae) (jalPc := 0x00b2) (dw := 955) (aw := 955) (bw := 995)
      (s := (xyzzDblSeq.drop 45).take 2) (off := 0x0386#32) (dst := pX) (a := pX) (b := pT1)
      (clks := c14) pc13 f0_13 (checkXyzzBlock_of_seq b14 (by decide)) (by decide) (by decide)
      (by decide) (by decide) (by
        rcases f13 with ⟨_, ⟨_, r2, _, _, _, _, _, _, _, r10, _, _, _, _, _⟩, _, _, _, _, _, _, _⟩
        change r2 = sp at sp13
        change r10 = pX at a10_13
        subst r2 r10
        exact ⟨rfl, rfl, BitVec.zero_add sp, rfl⟩)
      j14 (by decide) (xyzz_dbl_ret (by simp)) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by simp [c14, hclks, xyzzDblSeq])
  rw [hS13] at hx1
  -- 15. fe_sub(X, X, T1) -> X' = x1 - S at 955
  obtain ⟨f15, r15, hx', h15s, hra15, pc15, sp15, _, f0_15, ff15, fr15⟩ :=
    dblStep_sub (fs := f14) (pc := 0x00b4) (jalPc := 0x00b8) (dw := 955) (aw := 955) (bw := 995)
      (s := (xyzzDblSeq.drop 48).take 2) (off := 0x0380#32) (dst := pX) (a := pX) (b := pT1)
      (clks := c15) pc14 f0_14 (checkXyzzBlock_of_seq b15 (by decide)) (by decide) (by decide)
      (by decide) (by decide) (by
        rcases f14 with ⟨_, ⟨_, r2, _, _, _, _, _, _, _, r10, _, _, _, _, _⟩, _, _, _, _, _, _, _⟩
        change r2 = sp at sp14
        change r10 = pX at a10_14
        subst r2 r10
        exact ⟨rfl, rfl, BitVec.zero_add sp, rfl⟩)
      j15 (by decide) (xyzz_dbl_ret (by simp)) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by simp [c15, hclks, xyzzDblSeq])
  rw [h14s 995 (by decide) (by decide) (Or.inl (by decide)), hS13] at hx'
  -- 16. fe_sub(T1, T1, X) -> smx = S - X' at 995
  obtain ⟨f16, r16, hsmx, h16s, hra16, pc16, sp16, a10_16, f0_16, ff16, fr16⟩ :=
    dblStep_sub (fs := f15) (pc := 0x00ba) (jalPc := 0x00c0) (dw := 995) (aw := 995) (bw := 955)
      (s := (xyzzDblSeq.drop 51).take 3) (off := 0x0378#32) (dst := pT1) (a := pT1) (b := pX)
      (clks := c16) pc15 f0_15 (checkXyzzBlock_of_seq b16 (by decide)) (by decide) (by decide)
      (by decide) (by decide) (by
        rcases f15 with ⟨_, ⟨_, r2, _, _, _, _, _, _, _, _, _, _, _, _, _⟩, _, _, _, _, _, _, _⟩
        change r2 = sp at sp15
        subst r2
        exact ⟨rfl, rfl, BitVec.zero_add pT1, BitVec.zero_add sp⟩)
      j16 (by decide) (xyzz_dbl_ret (by simp)) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by simp [c16, hclks, xyzzDblSeq])
  rw [h15s 995 (by decide) (by decide) (Or.inl (by decide)),
    h14s 995 (by decide) (by decide) (Or.inl (by decide)), hS13] at hsmx
  -- 17. fe_mul_ip(T1, T0) -> y1 = smx * M at 995
  obtain ⟨f17, r17, hy1, h17s, hra17, pc17, sp17, _, f0_17, ff17, fr17⟩ :=
    dblStep_mulIp (fs := f16) (pc := 0x00c2) (jalPc := 0x00c4) (dw := 995) (bw := 987)
      (s := (xyzzDblSeq.drop 55).take 1) (off := 0x0112#32) (dst := pT1) (b := pT0) (clks := c17)
      pc16 f0_16 (checkXyzzBlock_of_seq b17 (by decide)) (by decide) (by decide) (by decide)
      (by decide) (by
        rcases f16 with ⟨_, ⟨_, r2, _, _, _, _, _, _, _, r10, _, _, _, _, _⟩, _, _, _, _, _, _, _⟩
        change r2 = sp at sp16
        change r10 = pT1 at a10_16
        subst r2 r10
        exact ⟨rfl, rfl, rfl⟩)
      j17 (by decide) (xyzz_dbl_ret (by simp)) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by simp [c17, hclks, xyzzDblSeq])
  rw [h16s 987 (by decide) (by decide) (Or.inr (by decide)),
    h15s 987 (by decide) (by decide) (Or.inl (by decide)),
    h14s 987 (by decide) (by decide) (Or.inl (by decide)),
    h13s 987 (by decide) (by decide) (Or.inl (by decide))] at hy1
  -- 18. fe_sub(Y, T1, Y) -> Y' at 963
  obtain ⟨f18, r18, hy', h18s, hra18, pc18, sp18, _, f0_18, ff18, fr18⟩ :=
    dblStep_sub (fs := f17) (pc := 0x00c6) (jalPc := 0x00cc) (dw := 963) (aw := 995) (bw := 963)
      (s := (xyzzDblSeq.drop 57).take 3) (off := 0x036c#32) (dst := pY) (a := pT1) (b := pY)
      (clks := c18) pc17 f0_17 (checkXyzzBlock_of_seq b18 (by decide)) (by decide) (by decide)
      (by decide) (by decide) (by
        rcases f17 with ⟨_, ⟨_, r2, _, _, _, _, _, _, _, _, _, _, _, _, _⟩, _, _, _, _, _, _, _⟩
        change r2 = sp at sp17
        subst r2
        exact ⟨rfl, rfl, rfl, BitVec.zero_add pY⟩)
      j18 (by decide) (xyzz_dbl_ret (by simp)) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by simp [c18, hclks, xyzzDblSeq])
  rw [h17s 963 (by decide) (by decide) (Or.inr (by decide)),
    h16s 963 (by decide) (by decide) (Or.inr (by decide)),
    h15s 963 (by decide) (by decide) (Or.inl (by decide)),
    h14s 963 (by decide) (by decide) (Or.inl (by decide)),
    h13s 963 (by decide) (by decide) (Or.inl (by decide)),
    h12s 963 (by decide) (by decide) (Or.inr (by decide)),
    h11s 963 (by decide) (by decide) (Or.inr (by decide)),
    h10s 963 (by decide) (by decide) (Or.inl (by decide))] at hy'
  -- 19. lw ra, 236(sp); ret
  have hEx := dbl_sp_ec_slot
  have hra18' : f18.mem 1014#10 = ra :=
    hra18.trans (hra17.trans (hra16.trans (hra15.trans (hra14.trans (hra13.trans (hra12.trans
      (hra11.trans (hra10.trans hraMem))))))))
  have rLw := xyzzRun_step1 0x00ce 2 (.lw .x1 .x2 0xec#32) cLw f18 pc18 sLw
    (fun _ _ _ h => by cases h) (by dsimp only [fastOpReady]; rw [sp18]; exact ⟨hEx.2.1, hEx.2.2.1⟩)
  let f19 := execXyzzOp cLw (.lw .x1 .x2 0xec#32) 2 f18
  have h19st : f19.pc = 0x00d0#32 ∧ f19.getR .x1 = ra ∧ f19.getR .x2 = sp ∧
      f19.f0.entries = [] ∧ F123Eq f19 f18 ∧ f19.mem = f18.mem := by
    rcases f18 with ⟨pc_, ⟨_, r2, _, _, _, _, _, _, _, _, _, _, _, _, _⟩, _, _, m_, ⟨f0_, _⟩,
      bf1, bf2, bf3⟩
    change pc_ = 0x00ce#32 at pc18
    change r2 = sp at sp18
    change f0_ = [] at f0_18
    change m_ 1014#10 = ra at hra18'
    subst pc_ r2 f0_
    refine ⟨by change (0x00ce#32 + 2#32) &&& ~~~1#32 = 0x00d0#32; decide,
      by change m_ ((0x0eec#32 + 0xec#32).extractLsb' 2 10) = ra; rw [hEx.2.2.2]; exact hra18',
      rfl, rfl, ⟨rfl, rfl, rfl⟩, rfl⟩
  have rRet := xyzzRun_jr_eq (r := .x1) (tgt := ra) (clk := cRet) h19st.1 h19st.2.1 hret sRet
  have hLwObs : fastOpObs 0x00ce#32 (.lw .x1 .x2 0xec#32) f18 =
      { pc := 0x00ce#32, memClass := classifyXyzzMemAccess (some (false, sp + 236#32, 4))
        status := some .stepped } := by
    change XyzzObsStepClass.mk 0x00ce#32
      (classifyXyzzMemAccess (some (false, f18.getR .x2 + 236#32, 4))) (some .stepped) = _
    rw [sp18]
  have hfull0 := (((((((((r10.trans r11).trans r12).trans r13).trans r14).trans r15).trans
    r16).trans r17).trans r18).trans rLw).trans rRet
  have hfull : XyzzRun xyzzDblPcs2 xyzzDblObs2 fs clks { f19 with pc := ra } := xyzzRun_cast hfull0
    (by dsimp only [xyzzDblPcs2, blockPcs, xyzzDblSeq, List.drop_succ_cons, List.drop_zero,
          List.take_succ_cons, List.take_zero]
        simp only [List.append_assoc, List.cons_append, List.nil_append]
        rfl)
    (by rw [hLwObs]
        dsimp only [xyzzDblObs2, blockPcs, xyzzDblSeq, List.drop_succ_cons, List.drop_zero,
          List.take_succ_cons, List.take_zero, List.map_cons, List.map_nil]
        simp only [List.append_assoc, List.cons_append, List.nil_append]
        rfl)
    hSplit.symm
  let fEnd := { f19 with pc := ra }
  have hmEnd : fEnd.mem = f18.mem := h19st.2.2.2.2.2
  have hXEnd : slotVal fEnd 955 = slotVal f15 955 := by
    rw [slotVal_eq_of_mem_eq hmEnd, h18s 955 (by decide) (by decide) (Or.inr (by decide)),
      h17s 955 (by decide) (by decide) (Or.inr (by decide)),
      h16s 955 (by decide) (by decide) (Or.inr (by decide))]
  have hZPres : ∀ w, (w = 971 ∨ w = 979) → slotVal fEnd w = slotVal fs w := fun w hw => by
    rcases hw with rfl | rfl <;>
      rw [slotVal_eq_of_mem_eq hmEnd,
        h18s _ (by decide) (by decide) (Or.inl (by decide)),
        h17s _ (by decide) (by decide) (Or.inr (by decide)),
        h16s _ (by decide) (by decide) (Or.inr (by decide)),
        h15s _ (by decide) (by decide) (Or.inl (by decide)),
        h14s _ (by decide) (by decide) (Or.inl (by decide)),
        h13s _ (by decide) (by decide) (Or.inl (by decide)),
        h12s _ (by decide) (by decide) (Or.inr (by decide)),
        h11s _ (by decide) (by decide) (Or.inr (by decide)),
        h10s _ (by decide) (by decide) (Or.inl (by decide))]
  refine ⟨fEnd, slotVal f10 955, slotVal f11 1003, slotVal f12 987, slotVal f13 955,
    slotVal f14 955, slotVal f16 995, slotVal f17 995, hfull, hd2, hd3, hm, hm2, hx1,
    by rw [hXEnd]; exact hx', by rw [hXEnd]; exact hsmx, hy1,
    by rw [slotVal_eq_of_mem_eq hmEnd]; exact hy',
    hZPres 971 (Or.inl rfl), hZPres 979 (Or.inr rfl),
    rfl, h19st.2.1, h19st.2.2.1, h19st.2.2.2.1,
    dbl_f123_tr h19st.2.2.2.2.1 (dbl_f123_tr ff18 (dbl_f123_tr ff17 (dbl_f123_tr ff16
      (dbl_f123_tr ff15 (dbl_f123_tr ff14 (dbl_f123_tr ff13 (dbl_f123_tr ff12
        (dbl_f123_tr ff11 ff10)))))))),
    hmEnd.symm ▸ fr18.trans (fr17.trans (fr16.trans (fr15.trans (fr14.trans (fr13.trans
      (fr12.trans (fr11.trans fr10)))))))⟩

/-- **Exact `xyzz_dbl` (`0x0054..0x00d0`, `8,757` steps) Contract:**
Doubles the Montgomery XYZZ point `(X, Y, ZZ, ZZZ)` at `0..127(sp)` (`sp = 0x0eec`), yielding
`XyzzPtModEq (fsXyzzPt fs') (xyzzDblMont (fsXyzzPt fs))` while preserving `sp`, `ra`, `F123Eq`,
`f0.entries = []`, and `XyzzPtFrame`. -/
theorem xyzz_dbl_spec {fs : XyzzFastState} {ra : BitVec 32} {clks : List (BitVec 30)}
    (hpc : fs.pc = 0x0054#32) (hsp : fs.getR .x2 = 0x0eec#32) (hra : fs.getR .x1 = ra)
    (hf0 : fs.f0.entries = []) (hret : ValidRetPc ra) (hclks : clks.length = 8757) :
    ∃ fs' : XyzzFastState,
      XyzzRun xyzzDblPcs xyzzDblObs fs clks fs' ∧
      XyzzPtModEq (fsXyzzPt fs') (xyzzDblMont (fsXyzzPt fs)) ∧
      fs'.pc = ra ∧ fs'.getR .x1 = ra ∧ fs'.getR .x2 = 0x0eec#32 ∧ fs'.f0.entries = [] ∧
      F123Eq fs' fs ∧ XyzzPtFrame fs'.mem fs.mem := by
  let c1 := clks.take 5362; let c2 := clks.drop 5362
  have hSplit : clks = c1 ++ c2 := (List.take_append_drop 5362 clks).symm
  have hc1 : c1.length = 5362 := by dsimp only [c1]; rw [List.length_take, hclks]; omega
  have hc2 : c2.length = 3395 := by dsimp only [c2]; rw [List.length_drop, hclks]
  obtain ⟨f1, u, v, w, r1, hU, hV, hW, hZZZ, hYW, hXPZ, hXMZ, hZZ, hS, pc1, sp1, f0_1, ff1,
    hra1, fr1⟩ := xyzz_dbl_part1 (clks := c1) hpc hsp hra hf0 hc1
  obtain ⟨f2, d2, d3, m, m2, x1, smx, y1, r2, hd2, hd3, hm, hm2, hx1, hx', hsmx, hy1, hy',
    hzzEq, hzzzEq, pc2, ra2, sp2, f0_2, ff2, fr2⟩ :=
    xyzz_dbl_part2 (fs := f1) (clks := c2) pc1 sp1 f0_1 hra1 hret hc2
  have hfull : XyzzRun xyzzDblPcs xyzzDblObs fs clks f2 := by
    rw [hSplit]; exact r1.trans r2
  have hMod : XyzzPtModEq (fsXyzzPt f2) (xyzzDblMont (fsXyzzPt fs)) :=
    xyzzDbl_alg_bridge (fsXyzzPt fs)
      u v w (slotVal f2 979) (slotVal f1 963) (slotVal f1 987) (slotVal f1 1003)
      (slotVal f2 971) (slotVal f1 995) d2 d3 m m2 x1 (slotVal f2 955) smx y1 (slotVal f2 963)
      hU hV hW (by rw [hzzzEq]; exact hZZZ) hYW hXPZ hXMZ (by rw [hzzEq]; exact hZZ)
      hS hd2 hd3 hm hm2 hx1 hx' hsmx hy1 hy'
  exact ⟨f2, hfull, hMod, pc2, ra2, sp2, f0_2,
    ⟨ff2.1.trans ff1.1, ff2.2.1.trans ff1.2.1, ff2.2.2.trans ff1.2.2⟩, fr2.trans fr1⟩

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.P256.XyzzEcdsa1Bio
