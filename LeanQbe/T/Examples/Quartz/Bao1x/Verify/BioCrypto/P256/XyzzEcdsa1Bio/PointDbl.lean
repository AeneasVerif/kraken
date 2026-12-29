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
    obtain ⟨fs', outWs, hC, hLen, hMod, hpc', _, hr2', hr10', hf0', hf123', hm'⟩ :=
      xyzz_fe_add_spec (fs := fs1) (dst := dst) (a := a) (b := b) (ra := BitVec.ofNat 32 (pc + 2))
        (clks :=
          cs) rfl (by simpa [fs1, XyzzFastState.getR, SReg.toReg, BioRegs.get,
            BioRegs.set] using hdst)
        (by simpa [fs1, XyzzFastState.getR, SReg.toReg, BioRegs.get, BioRegs.set] using ha)
        (by simpa [fs1, XyzzFastState.getR, SReg.toReg, BioRegs.get, BioRegs.set] using hb)
        (by simp [fs1, XyzzFastState.getR, SReg.toReg, BioRegs.get, BioRegs.set])
        hf0 hdAl (by omega) (by omega) haAl haHi hbAl hbHi hret (Nat.succ.inj hclks)
    have hSlot : slotVal fs' (dst.toNat / 4) = xyzzWordsVal outWs := by
      have h1 : fs'.mem = ({ fs with mem := memWriteWords fs.mem (dst.toNat / 4) outWs }).mem := hm'
      rw [slotVal_eq_of_mem_eq h1]
      exact slotVal_memWriteWords_same hLen (by omega)
    have hMod' : slotVal fs' (dst.toNat / 4) % p256 =
        fpAdd (slotVal fs (a.toNat / 4)) (slotVal fs (b.toNat / 4)) := by
      rw [hSlot]; exact hMod
    have hFr : XyzzPtFrame fs'.mem fs.mem := by
      rw [hm']; exact xyzzPtFrame_writeWords (by omega) (by rw [hLen]; omega)
    refine ⟨fs', outWs, by simpa only [List.singleton_append] using hJ.trans hC,
      hLen, hMod', hpc',
      hr2'.trans (by simpa [fs1, XyzzFastState.getR, SReg.toReg, BioRegs.get,
        BioRegs.set] using hsp),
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
    obtain ⟨fs', outWs, hC, hLen, hMod, hpc', _, hr2', hr10', hf0', hf123', hm'⟩ :=
      xyzz_fe_sub_spec (fs := fs1) (dst := dst) (a := a) (b := b) (ra := BitVec.ofNat 32 (pc + 2))
        (clks :=
          cs) rfl (by simpa [fs1, XyzzFastState.getR, SReg.toReg, BioRegs.get,
            BioRegs.set] using hdst)
        (by simpa [fs1, XyzzFastState.getR, SReg.toReg, BioRegs.get, BioRegs.set] using ha)
        (by simpa [fs1, XyzzFastState.getR, SReg.toReg, BioRegs.get, BioRegs.set] using hb)
        (by simp [fs1, XyzzFastState.getR, SReg.toReg, BioRegs.get, BioRegs.set])
        hf0 hdAl (by omega) (by omega) haAl haHi hbAl hbHi hret (Nat.succ.inj hclks)
    have hSlot : slotVal fs' (dst.toNat / 4) = xyzzWordsVal outWs := by
      have h1 : fs'.mem = ({ fs with mem := memWriteWords fs.mem (dst.toNat / 4) outWs }).mem := hm'
      rw [slotVal_eq_of_mem_eq h1]
      exact slotVal_memWriteWords_same hLen (by omega)
    have hMod' : slotVal fs' (dst.toNat / 4) % p256 =
        fpSub (slotVal fs (a.toNat / 4)) (slotVal fs (b.toNat / 4)) := by
      rw [hSlot]; exact fpSub_of_add_mod hMod
    have hFr : XyzzPtFrame fs'.mem fs.mem := by
      rw [hm']; exact xyzzPtFrame_writeWords (by omega) (by rw [hLen]; omega)
    refine ⟨fs', outWs, by simpa only [List.singleton_append] using hJ.trans hC,
      hLen, hMod', hpc',
      hr2'.trans (by simpa [fs1, XyzzFastState.getR, SReg.toReg, BioRegs.get,
        BioRegs.set] using hsp),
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
    obtain ⟨fs', outWs, hC, hLen, _, hMod, hpc', _, hr2', hr10', hf0', hf123', hm'⟩ :=
      xyzz_fe_mul_ip_spec (fs := fs1) (sp := 0x0eec#32) (dst := dst) (bPtr := b)
        (ra := BitVec.ofNat 32 (pc + 2)) (clks := cs) rfl
        (by simpa [fs1, XyzzFastState.getR, SReg.toReg, BioRegs.get, BioRegs.set] using hsp)
        (by simpa [fs1, XyzzFastState.getR, SReg.toReg, BioRegs.get, BioRegs.set] using hdst)
        (by simpa [fs1, XyzzFastState.getR, SReg.toReg, BioRegs.get, BioRegs.set] using hb)
        (by simp [fs1, XyzzFastState.getR, SReg.toReg, BioRegs.get, BioRegs.set])
        hf0 (by decide) (by decide) (by decide) hdAl (by omega) (by omega) hbAl (by omega)
        (Or.inr (by exact hdLo)) (Or.inr (by exact hbLo)) hret (Nat.succ.inj hclks)
    have hspW : (0x0eec#32 + 0xfffffff4#32 : BitVec 32).toNat / 4 = 952 := by decide +kernel
    rw [hspW] at hm'
    have hSlot : slotVal fs' (dst.toNat / 4) = xyzzWordsVal outWs := by
      let mTmp := memWriteWords fs.mem 952 [BitVec.ofNat 32 (pc + 2), dst, 0#32]
      have h1 : fs'.mem = ({ fs with mem := memWriteWords mTmp (dst.toNat / 4) outWs }).mem := hm'
      rw [slotVal_eq_of_mem_eq h1]
      have h2 := fsReadWords_memWriteWords_same { fs with mem := mTmp }
        (dst.toNat / 4) outWs (by rw [hLen]; omega)
      rw [hLen] at h2; exact congrArg xyzzWordsVal h2
    have hFr : XyzzPtFrame fs'.mem fs.mem := by
      rw [hm']
      exact (xyzzPtFrame_writeWords (by omega) (by rw [hLen]; omega)).trans
        (xyzzPtFrame_writeWords (by decide) (by simp))
    refine ⟨fs', outWs, by simpa only [List.singleton_append] using hJ.trans hC,
      hLen, by rw [hSlot]; exact hMod, hpc', hr2', hr10', hf0', hf123', hm', hFr⟩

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
    have haNe : a ≠ 0#32 := fun h => by subst h; simp at haLo
    obtain ⟨fs', outWs, hC, hLen, _, hMod, hpc', _, hr2', hr10', hf0', hf123', hm'⟩ :=
      xyzz_fe_sqr_spec (fs := fs1) (sp := 0x0eec#32) (dst := dst) (aPtr := a)
        (ra := BitVec.ofNat 32 (pc + 2)) (clks := cs) rfl
        (by simpa [fs1, XyzzFastState.getR, SReg.toReg, BioRegs.get, BioRegs.set] using hsp)
        (by simpa [fs1, XyzzFastState.getR, SReg.toReg, BioRegs.get, BioRegs.set] using hdst)
        (by simpa [fs1, XyzzFastState.getR, SReg.toReg, BioRegs.get, BioRegs.set] using ha)
        (by simp [fs1, XyzzFastState.getR, SReg.toReg, BioRegs.get, BioRegs.set])
        hf0 (by decide) (by decide) (by decide) hdAl (by omega) (by omega) haAl haNe (by omega)
        (Or.inr (by exact haLo)) hret (Nat.succ.inj hclks)
    have hspW : (0x0eec#32 + 0xfffffff4#32 : BitVec 32).toNat / 4 = 952 := by decide +kernel
    rw [hspW] at hm'
    have hSlot : slotVal fs' (dst.toNat / 4) = xyzzWordsVal outWs := by
      let mTmp := memWriteWords fs.mem 952 [BitVec.ofNat 32 (pc + 2), dst, 0#32]
      have h1 : fs'.mem = ({ fs with mem := memWriteWords mTmp (dst.toNat / 4) outWs }).mem := hm'
      rw [slotVal_eq_of_mem_eq h1]
      have h2 := fsReadWords_memWriteWords_same { fs with mem := mTmp }
        (dst.toNat / 4) outWs (by rw [hLen]; omega)
      rw [hLen] at h2; exact congrArg xyzzWordsVal h2
    have hFr : XyzzPtFrame fs'.mem fs.mem := by
      rw [hm']
      exact (xyzzPtFrame_writeWords (by omega) (by rw [hLen]; omega)).trans
        (xyzzPtFrame_writeWords (by decide) (by simp))
    refine ⟨fs', outWs, by simpa only [List.singleton_append] using hJ.trans hC,
      hLen, by rw [hSlot]; exact hMod, hpc', hr2', hr10', hf0', hf123', hm', hFr⟩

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
  have hEx : (0x0eec#32 + 0xec#32 : BitVec 32).toNat < 0x1000 ∧
      0x0edc ≤ (0x0eec#32 + 0xec#32 : BitVec 32).toNat ∧
      (0x0eec#32 + 0xec#32 : BitVec 32).extractLsb' 0 2 = 0#2 ∧
      (0x0eec#32 + 0xec#32 : BitVec 32).extractLsb' 2 10 = 1014#10 := by decide +kernel
  have hRun := xyzzRun_block_anyClks 0x0054 (xyzzDblSeq.take 4) clks fs hpc
    (by simp [xyzzDblSeq, hclks]) rfl hchk (by
      rcases fs with ⟨pc0, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩, _, _, _, _, _, _, _⟩
      simp only [XyzzFastState.getR, SReg.toReg, BioRegs.get] at hsp
      simp only [blockReady0, blockReady, xyzzDblSeq, List.take_succ_cons, List.take_zero,
        List.length_cons, List.length_nil, List.replicate, fastOpReady,
        XyzzFastState.getR, SReg.toReg, BioRegs.get, hsp]
      exact ⟨⟨hEx.2.1, hEx.1, hEx.2.2.1⟩, trivial, trivial, trivial, trivial⟩)
  let fs' := execXyzzBlock0 (xyzzDblSeq.take 4) fs
  have hpc' : fs'.pc = 0x005c#32 :=
    execXyzzBlock0_pc (xyzzDblSeq.take 4) 0x0054 fs hpc (by decide) (by decide)
  have hObs : blockObs0 0x0054 (xyzzDblSeq.take 4) fs =
      [ { pc := 0x0054#32, memClass := .exact true (sp + 236#32) 4, status := some .stepped }
      , ns 0x0056#32, ns 0x0058#32, ns 0x005a#32 ] := by
    rcases fs with ⟨pc0, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩, _, _, _, _, _, _, _⟩
    simp only [XyzzFastState.getR, SReg.toReg, BioRegs.get] at hsp
    simp only [blockObs0, blockObs, xyzzDblSeq, List.take_succ_cons, List.take_zero,
      List.length_cons, List.length_nil, List.replicate, fastOpObs, XyzzFastState.getR,
      SReg.toReg, BioRegs.get, hsp, sp, ns]
  have hmEq : fs'.mem = fun a => if a == 1014#10 then ra else fs.mem a := by
    rcases fs with ⟨pc0, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩, _, _, _, _, _, _, _⟩
    simp only [XyzzFastState.getR, SReg.toReg, BioRegs.get] at hsp hra
    simp only [fs', execXyzzBlock0, execXyzzBlock, xyzzDblSeq, List.take_succ_cons, List.take_zero,
      List.length_cons, List.length_nil, List.replicate, execXyzzOp, XyzzFastState.getR,
      XyzzFastState.setR, XyzzFastState.writeMem, SReg.toReg, BioRegs.get, BioRegs.set, hsp, hra,
      hEx.2.2.2]
  have hst : fs'.getR .x2 = sp ∧ fs'.getR .x10 = sp + 128#32 ∧ fs'.getR .x11 = sp + 32#32 ∧
      fs'.getR .x12 = sp + 32#32 ∧ FifosEq fs' fs := by
    rcases fs with ⟨pc0, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩, _, _, _, _, _, _, _⟩
    simp only [XyzzFastState.getR, SReg.toReg, BioRegs.get] at hsp
    simp only [fs', execXyzzBlock0, execXyzzBlock, xyzzDblSeq, List.take_succ_cons, List.take_zero,
      List.length_cons, List.length_nil, List.replicate, execXyzzOp, XyzzFastState.getR,
      XyzzFastState.setR, XyzzFastState.writeMem, SReg.toReg, BioRegs.get, BioRegs.set, hsp,
      BitVec.zero_add, FifosEq, sp]
    exact ⟨trivial, trivial, trivial, trivial, ⟨trivial, trivial, trivial, trivial⟩⟩
  refine ⟨fs', xyzzRun_cast hRun (by decide) hObs rfl, hpc', hst.1, hst.2.1, hst.2.2.1,
    hst.2.2.2.1, hst.2.2.2.2, by rw [hmEq]; simp, ?_, ?_⟩
  · intro w hwLo hwHi
    apply slotVal_congr; intro k hk
    rw [hmEq]
    have hne : BitVec.ofNat 10 (w + k) ≠ 1014#10 := by
      intro h; have hn := congrArg BitVec.toNat h; simp only [BitVec.toNat_ofNat] at hn; omega
    simp [beq_false_of_ne hne]
  · rw [hmEq]; exact xyzzPtFrame_writeWord_ctrl (Or.inr (Or.inr rfl))

private theorem xyzz_dbl_seq_certs :
    checkXyzzBlock 0x0054 (xyzzDblSeq.take 4) = true ∧
    checkXyzzStep 0x005c 2 (.jal .x1 0x039c#32) = true ∧
    checkXyzzBlock 0x005e ((xyzzDblSeq.drop 5).take 2) = true ∧
    checkXyzzStep 0x0062 2 (.jal .x1 0x016e#32) = true ∧
    checkXyzzBlock 0x0064 ((xyzzDblSeq.drop 8).take 2) = true ∧
    checkXyzzStep 0x0068 2 (.jal .x1 0x016e#32) = true ∧
    checkXyzzBlock 0x006a ((xyzzDblSeq.drop 11).take 2) = true ∧
    checkXyzzStep 0x006e 2 (.jal .x1 0x0168#32) = true ∧
    checkXyzzBlock 0x0070 ((xyzzDblSeq.drop 14).take 2) = true ∧
    checkXyzzStep 0x0074 2 (.jal .x1 0x0162#32) = true ∧
    checkXyzzBlock 0x0076 ((xyzzDblSeq.drop 17).take 3) = true ∧
    checkXyzzStep 0x007c 2 (.jal .x1 0x037c#32) = true ∧
    checkXyzzBlock 0x007e ((xyzzDblSeq.drop 21).take 3) = true ∧
    checkXyzzStep 0x0084 2 (.jal .x1 0x03b4#32) = true ∧
    checkXyzzBlock 0x0086 ((xyzzDblSeq.drop 25).take 2) = true ∧
    checkXyzzStep 0x008a 2 (.jal .x1 0x014c#32) = true ∧
    checkXyzzBlock 0x008c ((xyzzDblSeq.drop 28).take 2) = true ∧
    checkXyzzStep 0x0090 2 (.jal .x1 0x0146#32) = true ∧
    checkXyzzBlock 0x0092 ((xyzzDblSeq.drop 31).take 3) = true ∧
    checkXyzzStep 0x0098 2 (.jal .x1 0x0360#32) = true ∧
    checkXyzzBlock 0x009a ((xyzzDblSeq.drop 35).take 3) = true ∧
    checkXyzzStep 0x00a0 2 (.jal .x1 0x0358#32) = true ∧
    checkXyzzBlock 0x00a2 ((xyzzDblSeq.drop 39).take 2) = true ∧
    checkXyzzStep 0x00a6 2 (.jal .x1 0x0130#32) = true ∧
    checkXyzzBlock 0x00a8 ((xyzzDblSeq.drop 42).take 2) = true ∧
    checkXyzzStep 0x00ac 2 (.jal .x1 0x0124#32) = true ∧
    checkXyzzBlock 0x00ae ((xyzzDblSeq.drop 45).take 2) = true ∧
    checkXyzzStep 0x00b2 2 (.jal .x1 0x0386#32) = true ∧
    checkXyzzBlock 0x00b4 ((xyzzDblSeq.drop 48).take 2) = true ∧
    checkXyzzStep 0x00b8 2 (.jal .x1 0x0380#32) = true ∧
    checkXyzzBlock 0x00ba ((xyzzDblSeq.drop 51).take 3) = true ∧
    checkXyzzStep 0x00c0 2 (.jal .x1 0x0378#32) = true ∧
    checkXyzzBlock 0x00c2 ((xyzzDblSeq.drop 55).take 1) = true ∧
    checkXyzzStep 0x00c4 2 (.jal .x1 0x0112#32) = true ∧
    checkXyzzBlock 0x00c6 ((xyzzDblSeq.drop 57).take 3) = true ∧
    checkXyzzStep 0x00cc 2 (.jal .x1 0x036c#32) = true ∧
    checkXyzzStep 0x00ce 2 (.lw .x1 .x2 0xec#32) = true ∧
    checkXyzzStep 0x00d0 2 (.jalr .x0 .x1 0#32) = true := by
  have h0 : checkXyzzSeq 0x0054 (xyzzDblSeq.drop 0) = true := xyzzDblSeq_chk
  have ⟨b1, r1⟩ := checkXyzzSeq_split_drop (n := 4) (pc' := 0x005c) h0 rfl
  have ⟨j1, r1⟩ := checkXyzzSeq_step_drop (sz := 2) (op := .jal .x1 0x039c#32) (pc' :=
    0x005e) r1 rfl rfl
  have ⟨b2, r2⟩ := checkXyzzSeq_split_drop (n := 2) (pc' := 0x0062) r1 rfl
  have ⟨j2, r2⟩ := checkXyzzSeq_step_drop (sz := 2) (op := .jal .x1 0x016e#32) (pc' :=
    0x0064) r2 rfl rfl
  have ⟨b3, r3⟩ := checkXyzzSeq_split_drop (n := 2) (pc' := 0x0068) r2 rfl
  have ⟨j3, r3⟩ := checkXyzzSeq_step_drop (sz := 2) (op := .jal .x1 0x016e#32) (pc' :=
    0x006a) r3 rfl rfl
  have ⟨b4, r4⟩ := checkXyzzSeq_split_drop (n := 2) (pc' := 0x006e) r3 rfl
  have ⟨j4, r4⟩ := checkXyzzSeq_step_drop (sz := 2) (op := .jal .x1 0x0168#32) (pc' :=
    0x0070) r4 rfl rfl
  have ⟨b5, r5⟩ := checkXyzzSeq_split_drop (n := 2) (pc' := 0x0074) r4 rfl
  have ⟨j5, r5⟩ := checkXyzzSeq_step_drop (sz := 2) (op := .jal .x1 0x0162#32) (pc' :=
    0x0076) r5 rfl rfl
  have ⟨b6, r6⟩ := checkXyzzSeq_split_drop (n := 3) (pc' := 0x007c) r5 rfl
  have ⟨j6, r6⟩ := checkXyzzSeq_step_drop (sz := 2) (op := .jal .x1 0x037c#32) (pc' :=
    0x007e) r6 rfl rfl
  have ⟨b7, r7⟩ := checkXyzzSeq_split_drop (n := 3) (pc' := 0x0084) r6 rfl
  have ⟨j7, r7⟩ := checkXyzzSeq_step_drop (sz := 2) (op := .jal .x1 0x03b4#32) (pc' :=
    0x0086) r7 rfl rfl
  have ⟨b8, r8⟩ := checkXyzzSeq_split_drop (n := 2) (pc' := 0x008a) r7 rfl
  have ⟨j8, r8⟩ := checkXyzzSeq_step_drop (sz := 2) (op := .jal .x1 0x014c#32) (pc' :=
    0x008c) r8 rfl rfl
  have ⟨b9, r9⟩ := checkXyzzSeq_split_drop (n := 2) (pc' := 0x0090) r8 rfl
  have ⟨j9, r9⟩ := checkXyzzSeq_step_drop (sz := 2) (op := .jal .x1 0x0146#32) (pc' :=
    0x0092) r9 rfl rfl
  have ⟨b10, r10⟩ := checkXyzzSeq_split_drop (n := 3) (pc' := 0x0098) r9 rfl
  have ⟨j10, r10⟩ := checkXyzzSeq_step_drop (sz := 2) (op := .jal .x1 0x0360#32) (pc' :=
    0x009a) r10 rfl rfl
  have ⟨b11, r11⟩ := checkXyzzSeq_split_drop (n := 3) (pc' := 0x00a0) r10 rfl
  have ⟨j11, r11⟩ := checkXyzzSeq_step_drop (sz := 2) (op := .jal .x1 0x0358#32) (pc' :=
    0x00a2) r11 rfl rfl
  have ⟨b12, r12⟩ := checkXyzzSeq_split_drop (n := 2) (pc' := 0x00a6) r11 rfl
  have ⟨j12, r12⟩ := checkXyzzSeq_step_drop (sz := 2) (op := .jal .x1 0x0130#32) (pc' :=
    0x00a8) r12 rfl rfl
  have ⟨b13, r13⟩ := checkXyzzSeq_split_drop (n := 2) (pc' := 0x00ac) r12 rfl
  have ⟨j13, r13⟩ := checkXyzzSeq_step_drop (sz := 2) (op := .jal .x1 0x0124#32) (pc' :=
    0x00ae) r13 rfl rfl
  have ⟨b14, r14⟩ := checkXyzzSeq_split_drop (n := 2) (pc' := 0x00b2) r13 rfl
  have ⟨j14, r14⟩ := checkXyzzSeq_step_drop (sz := 2) (op := .jal .x1 0x0386#32) (pc' :=
    0x00b4) r14 rfl rfl
  have ⟨b15, r15⟩ := checkXyzzSeq_split_drop (n := 2) (pc' := 0x00b8) r14 rfl
  have ⟨j15, r15⟩ := checkXyzzSeq_step_drop (sz := 2) (op := .jal .x1 0x0380#32) (pc' :=
    0x00ba) r15 rfl rfl
  have ⟨b16, r16⟩ := checkXyzzSeq_split_drop (n := 3) (pc' := 0x00c0) r15 rfl
  have ⟨j16, r16⟩ := checkXyzzSeq_step_drop (sz := 2) (op := .jal .x1 0x0378#32) (pc' :=
    0x00c2) r16 rfl rfl
  have ⟨b17, r17⟩ := checkXyzzSeq_split_drop (n := 1) (pc' := 0x00c4) r16 rfl
  have ⟨j17, r17⟩ := checkXyzzSeq_step_drop (sz := 2) (op := .jal .x1 0x0112#32) (pc' :=
    0x00c6) r17 rfl rfl
  have ⟨b18, r18⟩ := checkXyzzSeq_split_drop (n := 3) (pc' := 0x00cc) r17 rfl
  have ⟨j18, r18⟩ := checkXyzzSeq_step_drop (sz := 2) (op := .jal .x1 0x036c#32) (pc' :=
    0x00ce) r18 rfl rfl
  have ⟨sLw, r19⟩ := checkXyzzSeq_step_drop (sz := 2) (op := .lw .x1 .x2 0xec#32) (pc' :=
    0x00d0) r18 rfl rfl
  have ⟨sRet, _⟩ := checkXyzzSeq_step_drop (sz := 2) (op := .jalr .x0 .x1 0#32) (pc' :=
    0x00d2) r19 rfl rfl
  exact ⟨checkXyzzBlock_of_seq b1 (by decide), j1,
    checkXyzzBlock_of_seq b2 (by decide), j2, checkXyzzBlock_of_seq b3 (by decide), j3,
    checkXyzzBlock_of_seq b4 (by decide), j4, checkXyzzBlock_of_seq b5 (by decide), j5,
    checkXyzzBlock_of_seq b6 (by decide), j6, checkXyzzBlock_of_seq b7 (by decide), j7,
    checkXyzzBlock_of_seq b8 (by decide), j8, checkXyzzBlock_of_seq b9 (by decide), j9,
    checkXyzzBlock_of_seq b10 (by decide), j10, checkXyzzBlock_of_seq b11 (by decide), j11,
    checkXyzzBlock_of_seq b12 (by decide), j12, checkXyzzBlock_of_seq b13 (by decide), j13,
    checkXyzzBlock_of_seq b14 (by decide), j14, checkXyzzBlock_of_seq b15 (by decide), j15,
    checkXyzzBlock_of_seq b16 (by decide), j16, checkXyzzBlock_of_seq b17 (by decide), j17,
    checkXyzzBlock_of_seq b18 (by decide), j18, sLw, sRet⟩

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
  have hXIdx : pX.toNat / 4 = 955 := by decide
  have hYIdx : pY.toNat / 4 = 963 := by decide
  have hZZIdx : pZZ.toNat / 4 = 971 := by decide
  have hZZZIdx : pZZZ.toNat / 4 = 979 := by decide
  have hT0Idx : pT0.toNat / 4 = 987 := by decide
  have hT1Idx : pT1.toNat / 4 = 995 := by decide
  have hT2Idx : pT2.toNat / 4 = 1003 := by decide
  have hC := xyzz_dbl_seq_certs
  let c0 := clks.take 4; let c1 := (clks.drop 4).take 138
  let c2s := (clks.drop 142).take 2; let c2 := (clks.drop 144).take 818
  let c3s := (clks.drop 962).take 2; let c3 := (clks.drop 964).take 817
  let c4s := (clks.drop 1781).take 2; let c4 := (clks.drop 1783).take 817
  let c5s := (clks.drop 2600).take 2; let c5 := (clks.drop 2602).take 817
  let c6s := (clks.drop 3419).take 3; let c6 := (clks.drop 3422).take 138
  let c7s := (clks.drop 3560).take 3; let c7 := (clks.drop 3563).take 161
  let c8s := (clks.drop 3724).take 2; let c8 := (clks.drop 3726).take 817
  let c9s := (clks.drop 4543).take 2; let c9 := clks.drop 4545
  have hSplit : clks = c0 ++ c1 ++ c2s ++ c2 ++ c3s ++ c3 ++ c4s ++ c4 ++ c5s ++ c5 ++
      c6s ++ c6 ++ c7s ++ c7 ++ c8s ++ c8 ++ c9s ++ c9 := by
    calc clks = c0 ++ clks.drop 4 := (List.take_append_drop 4 clks).symm
      _ = c0 ++ c1 ++ clks.drop 142 := by rw [xyzz_drop_cut clks 4 138]; simp [c1]
      _ = c0 ++ c1 ++ c2s ++ clks.drop 144 := by rw [xyzz_drop_cut clks 142 2]; simp [c2s]
      _ = c0 ++ c1 ++ c2s ++ c2 ++ clks.drop 962 := by rw [xyzz_drop_cut clks 144 818]; simp [c2]
      _ = c0 ++ c1 ++ c2s ++ c2 ++ c3s ++ clks.drop 964 := by
          rw [xyzz_drop_cut clks 962 2]; simp [c3s]
      _ = c0 ++ c1 ++ c2s ++ c2 ++ c3s ++ c3 ++ clks.drop 1781 := by
          rw [xyzz_drop_cut clks 964 817]; simp [c3]
      _ = c0 ++ c1 ++ c2s ++ c2 ++ c3s ++ c3 ++ c4s ++ clks.drop 1783 := by
          rw [xyzz_drop_cut clks 1781 2]; simp [c4s]
      _ = c0 ++ c1 ++ c2s ++ c2 ++ c3s ++ c3 ++ c4s ++ c4 ++ clks.drop 2600 := by
          rw [xyzz_drop_cut clks 1783 817]; simp [c4]
      _ = c0 ++ c1 ++ c2s ++ c2 ++ c3s ++ c3 ++ c4s ++ c4 ++ c5s ++ clks.drop 2602 := by
          rw [xyzz_drop_cut clks 2600 2]; simp [c5s]
      _ = c0 ++ c1 ++ c2s ++ c2 ++ c3s ++ c3 ++ c4s ++ c4 ++ c5s ++ c5 ++ clks.drop 3419 := by
          rw [xyzz_drop_cut clks 2602 817]; simp [c5]
      _ = c0 ++ c1 ++ c2s ++ c2 ++ c3s ++ c3 ++ c4s ++ c4 ++ c5s ++ c5 ++ c6s ++ clks.drop 3422 :=
          by rw [xyzz_drop_cut clks 3419 3]; simp [c6s]
      _ = c0 ++ c1 ++ c2s ++ c2 ++ c3s ++ c3 ++ c4s ++ c4 ++ c5s ++ c5 ++ c6s ++ c6 ++
          clks.drop 3560 := by rw [xyzz_drop_cut clks 3422 138]; simp [c6]
      _ = c0 ++ c1 ++ c2s ++ c2 ++ c3s ++ c3 ++ c4s ++ c4 ++ c5s ++ c5 ++ c6s ++ c6 ++ c7s ++
          clks.drop 3563 := by rw [xyzz_drop_cut clks 3560 3]; simp [c7s]
      _ = c0 ++ c1 ++ c2s ++ c2 ++ c3s ++ c3 ++ c4s ++ c4 ++ c5s ++ c5 ++ c6s ++ c6 ++ c7s ++ c7 ++
          clks.drop 3724 := by rw [xyzz_drop_cut clks 3563 161]; simp [c7]
      _ = c0 ++ c1 ++ c2s ++ c2 ++ c3s ++ c3 ++ c4s ++ c4 ++ c5s ++ c5 ++ c6s ++ c6 ++ c7s ++ c7 ++
          c8s ++ clks.drop 3726 := by rw [xyzz_drop_cut clks 3724 2]; simp [c8s]
      _ = c0 ++ c1 ++ c2s ++ c2 ++ c3s ++ c3 ++ c4s ++ c4 ++ c5s ++ c5 ++ c6s ++ c6 ++ c7s ++ c7 ++
          c8s ++ c8 ++ clks.drop 4543 := by rw [xyzz_drop_cut clks 3726 817]; simp [c8]
      _ = _ := by rw [xyzz_drop_cut clks 4543 2]; simp [c9s, c9]
  -- Step 1: prolog + fe_add(T0, Y, Y) -> U at T0 (987)
  obtain ⟨f0, r0, pc0, sp0, a10_0, a11_0, a12_0, ff0, ra0, sl0, fr0⟩ :=
    xyzz_dbl_prolog_spec (clks := c0) hpc hsp hra hC.1 (by simp [c0, hclks])
  obtain ⟨f1, o1, r1, l1, hU, pc1, sp1, _, f0_1, ff1, m1, fr1⟩ :=
    ptJal_fe_add (fs := f0) (clks :=
      c1) pc0 sp0 a10_0 a11_0 a12_0 ((congrArg BioFifo.entries ff0.1).trans hf0)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      hC.2.1 (by decide) (xyzz_dbl_ret (by simp)) (by simp [c1, hclks])
  have hU' : slotVal f1 987 % p256 = fpAdd P.Y P.Y := by
    rw [hT0Idx, hYIdx, sl0 963 (by decide) (by decide)] at hU; exact hU
  have h1s : ∀ w, 955 ≤ w → w + 8 ≤ 987 → slotVal f1 w = slotVal fs w := fun w h1 h2 => by
    have := slotVal_memWriteWords_disj (fs := f0) (r := w) (w := 987) (vs := o1) (by omega)
      (by omega) (Or.inr (by omega))
    rw [hT0Idx] at m1
    rw [slotVal_eq_of_mem_eq (fs₂ := { f0 with mem := memWriteWords f0.mem 987 o1 }) m1,
      this, sl0 w h1 (by omega)]
  have hra1 : f1.mem 1014#10 = ra := by
    rw [m1, show pT0.toNat / 4 = 987 by decide,
      memWriteWords_out (by omega) (by simp; omega)]; exact ra0
  -- Step 2: fe_sqr(T1, T0) -> V at T1 (995)
  have ⟨r2s, pc2s⟩ := ptRegSetup_run (endPc := 0x0062) (clks :=
    c2s) pc1 hC.2.2.1 (by decide) (by decide) (by decide) (by decide) (by simp [c2s, hclks,
      xyzzDblSeq])
  let f1b := execXyzzBlock0 ((xyzzDblSeq.drop 5).take 2) f1
  have h1bP := ptRegSetup_pres (fs := f1) (steps := (xyzzDblSeq.drop 5).take 2) (by decide)
  have h1bR : f1b.getR .x2 = sp ∧ f1b.getR .x10 = pT1 ∧ f1b.getR .x11 = pT0 := by
    rcases f1 with ⟨_, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩, _, _, _, _, _, _, _⟩
    simp only [XyzzFastState.getR, SReg.toReg, BioRegs.get] at sp1
    simp only [f1b, execXyzzBlock0, execXyzzBlock, xyzzDblSeq, List.drop_succ_cons, List.drop_zero,
      List.take_succ_cons, List.take_zero, List.length_cons, List.length_nil, List.replicate,
      execXyzzOp, XyzzFastState.getR, XyzzFastState.setR, SReg.toReg, BioRegs.get, BioRegs.set,
      sp1, sp, pT1, pT0]
    exact ⟨trivial, trivial, trivial⟩
  obtain ⟨f2, o2, r2, l2, hV, pc2, sp2, _, f0_2, ff2, m2, fr2⟩ :=
    ptJal_fe_sqr (fs := f1b) (clks := c2) pc2s h1bR.1 h1bR.2.1 h1bR.2.2
      ((congrArg BioFifo.entries h1bP.1.1).trans f0_1)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      hC.2.2.2.1 (by decide) (xyzz_dbl_ret (by simp)) (by simp [c2, hclks])
  have hV' : slotVal f2 995 % p256 = montSqr (slotVal f1 987) := by
    rw [hT1Idx, hT0Idx, slotVal_eq_of_mem_eq (w := 987) h1bP.2] at hV; exact hV
  have h2s : ∀ w, 955 ≤ w → w + 8 ≤ 995 → slotVal f2 w = slotVal f1 w := fun w h1 h2 => by
    rw [show pT1.toNat / 4 = 995 by decide] at m2
    rw [slotVal_mul_disj l2 m2 h1 (by omega) (by decide) (Or.inr (by omega)),
      slotVal_eq_of_mem_eq h1bP.2]
  have hra2 : f2.mem 1014#10 = ra := by
    rw [m2, show pT1.toNat / 4 = 995 by decide, memWriteWords_out (by omega) (by simp; omega),
      memWriteWords_out (by decide) (by simp), h1bP.2]; exact hra1
  -- Step 3: fe_mul_ip(T0, T1) -> W at T0 (987)
  have ⟨r3s, pc3s⟩ := ptRegSetup_run (endPc := 0x0068) (clks :=
    c3s) pc2 hC.2.2.2.2.1 (by decide) (by decide) (by decide) (by decide) (by simp [c3s, hclks,
      xyzzDblSeq])
  let f2b := execXyzzBlock0 ((xyzzDblSeq.drop 8).take 2) f2
  have h2bP := ptRegSetup_pres (fs := f2) (steps := (xyzzDblSeq.drop 8).take 2) (by decide)
  have h2bR : f2b.getR .x2 = sp ∧ f2b.getR .x10 = pT0 ∧ f2b.getR .x12 = pT1 := by
    rcases f2 with ⟨_, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩, _, _, _, _, _, _, _⟩
    simp only [XyzzFastState.getR, SReg.toReg, BioRegs.get] at sp2
    simp only [f2b, execXyzzBlock0, execXyzzBlock, xyzzDblSeq, List.drop_succ_cons, List.drop_zero,
      List.take_succ_cons, List.take_zero, List.length_cons, List.length_nil, List.replicate,
      execXyzzOp, XyzzFastState.getR, XyzzFastState.setR, SReg.toReg, BioRegs.get, BioRegs.set,
      sp2, sp, pT1, pT0]
    exact ⟨trivial, trivial, trivial⟩
  obtain ⟨f3, o3, r3, l3, hW, pc3, sp3, _, f0_3, ff3, m3, fr3⟩ :=
    ptJal_fe_mul_ip (fs := f2b) (clks := c3) pc3s h2bR.1 h2bR.2.1 h2bR.2.2
      ((congrArg BioFifo.entries h2bP.1.1).trans f0_2)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      hC.2.2.2.2.2.1 (by decide) (xyzz_dbl_ret (by simp)) (by simp [c3, hclks])
  have hW' : slotVal f3 987 % p256 = montMul (slotVal f1 987) (slotVal f2 995) := by
    have hT0 : slotVal f2b 987 = slotVal f1 987 := by
      rw [slotVal_eq_of_mem_eq h2bP.2, h2s 987 (by decide) (by decide)]
    have hT1 : slotVal f2b 995 = slotVal f2 995 := slotVal_eq_of_mem_eq h2bP.2
    rw [hT0Idx, hT1Idx, hT0, hT1] at hW; exact hW
  have h3s : ∀ w, 955 ≤ w → w + 8 ≤ 1011 → (995 ≤ w ∨ w + 8 ≤ 987) → slotVal f3 w = slotVal f2 w :=
    fun w h1 h2 hdj => by
      rw [show pT0.toNat / 4 = 987 by decide] at m3
      rw [slotVal_mul_disj l3 m3 h1 (by omega) (by decide) hdj, slotVal_eq_of_mem_eq h2bP.2]
  have hra3 : f3.mem 1014#10 = ra := by
    rw [m3, show pT0.toNat / 4 = 987 by decide, memWriteWords_out (by omega) (by simp; omega),
      memWriteWords_out (by decide) (by simp), h2bP.2]; exact hra2
  -- Step 4: fe_mul_ip(ZZZ, T0) -> ZZZ' at 979
  have ⟨r4s, pc4s⟩ := ptRegSetup_run (endPc := 0x006e) (clks :=
    c4s) pc3 hC.2.2.2.2.2.2.1 (by decide) (by decide) (by decide) (by decide) (by simp [c4s, hclks,
      xyzzDblSeq])
  let f3b := execXyzzBlock0 ((xyzzDblSeq.drop 11).take 2) f3
  have h3bP := ptRegSetup_pres (fs := f3) (steps := (xyzzDblSeq.drop 11).take 2) (by decide)
  have h3bR : f3b.getR .x2 = sp ∧ f3b.getR .x10 = pZZZ ∧ f3b.getR .x12 = pT0 := by
    rcases f3 with ⟨_, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩, _, _, _, _, _, _, _⟩
    simp only [XyzzFastState.getR, SReg.toReg, BioRegs.get] at sp3
    simp only [f3b, execXyzzBlock0, execXyzzBlock, xyzzDblSeq, List.drop_succ_cons, List.drop_zero,
      List.take_succ_cons, List.take_zero, List.length_cons, List.length_nil, List.replicate,
      execXyzzOp, XyzzFastState.getR, XyzzFastState.setR, SReg.toReg, BioRegs.get, BioRegs.set,
      sp3, sp, pZZZ, pT0]
    exact ⟨trivial, trivial, trivial⟩
  obtain ⟨f4, o4, r4, l4, hZZZ, pc4, sp4, _, f0_4, ff4, m4, fr4⟩ :=
    ptJal_fe_mul_ip (fs := f3b) (clks := c4) pc4s h3bR.1 h3bR.2.1 h3bR.2.2
      ((congrArg BioFifo.entries h3bP.1.1).trans f0_3)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      hC.2.2.2.2.2.2.2.1 (by decide) (xyzz_dbl_ret (by simp)) (by simp [c4, hclks])
  have hZZZ' : slotVal f4 979 % p256 = montMul P.ZZZ (slotVal f3 987) := by
    have hZ3 : slotVal f3b 979 = P.ZZZ := by
      rw [slotVal_eq_of_mem_eq h3bP.2, h3s 979 (by decide) (by decide) (Or.inr (by decide)),
        h2s 979 (by decide) (by decide), h1s 979 (by decide) (by decide)]; rfl
    have hT0 : slotVal f3b 987 = slotVal f3 987 := slotVal_eq_of_mem_eq h3bP.2
    rw [hZZZIdx, hT0Idx, hZ3, hT0] at hZZZ; exact hZZZ
  have h4s : ∀ w, 955 ≤ w → w + 8 ≤ 1011 → (987 ≤ w ∨ w + 8 ≤ 979) → slotVal f4 w = slotVal f3 w :=
    fun w h1 h2 hdj => by
      rw [show pZZZ.toNat / 4 = 979 by decide] at m4
      rw [slotVal_mul_disj l4 m4 h1 (by omega) (by decide) hdj, slotVal_eq_of_mem_eq h3bP.2]
  have hra4 : f4.mem 1014#10 = ra := by
    rw [m4, show pZZZ.toNat / 4 = 979 by decide, memWriteWords_out (by omega) (by simp; omega),
      memWriteWords_out (by decide) (by simp), h3bP.2]; exact hra3
  -- Step 5: fe_mul_ip(Y, T0) -> Y*W at 963
  have ⟨r5s, pc5s⟩ := ptRegSetup_run (endPc := 0x0074) (clks :=
    c5s) pc4 hC.2.2.2.2.2.2.2.2.1 (by decide) (by decide) (by decide) (by decide) (by simp [c5s,
      hclks, xyzzDblSeq])
  let f4b := execXyzzBlock0 ((xyzzDblSeq.drop 14).take 2) f4
  have h4bP := ptRegSetup_pres (fs := f4) (steps := (xyzzDblSeq.drop 14).take 2) (by decide)
  have h4bR : f4b.getR .x2 = sp ∧ f4b.getR .x10 = pY ∧ f4b.getR .x12 = pT0 := by
    rcases f4 with ⟨_, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩, _, _, _, _, _, _, _⟩
    simp only [XyzzFastState.getR, SReg.toReg, BioRegs.get] at sp4
    simp only [f4b, execXyzzBlock0, execXyzzBlock, xyzzDblSeq, List.drop_succ_cons, List.drop_zero,
      List.take_succ_cons, List.take_zero, List.length_cons, List.length_nil, List.replicate,
      execXyzzOp, XyzzFastState.getR, XyzzFastState.setR, SReg.toReg, BioRegs.get, BioRegs.set,
      sp4, sp, pY, pT0]
    exact ⟨trivial, trivial, trivial⟩
  obtain ⟨f5, o5, r5, l5, hYW, pc5, sp5, _, f0_5, ff5, m5, fr5⟩ :=
    ptJal_fe_mul_ip (fs := f4b) (clks := c5) pc5s h4bR.1 h4bR.2.1 h4bR.2.2
      ((congrArg BioFifo.entries h4bP.1.1).trans f0_4)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      hC.2.2.2.2.2.2.2.2.2.1 (by decide) (xyzz_dbl_ret (by simp)) (by simp [c5, hclks])
  have hYW' : slotVal f5 963 % p256 = montMul P.Y (slotVal f3 987) := by
    have hY0 : slotVal f4b 963 = P.Y := by
      rw [slotVal_eq_of_mem_eq h4bP.2, h4s 963 (by decide) (by decide) (Or.inr (by decide)),
        h3s 963 (by decide) (by decide) (Or.inr (by decide)), h2s 963 (by decide) (by decide),
        h1s 963 (by decide) (by decide)]; rfl
    have hT0 : slotVal f4b 987 = slotVal f3 987 := by
      rw [slotVal_eq_of_mem_eq h4bP.2, h4s 987 (by decide) (by decide) (Or.inl (by decide))]
    rw [hYIdx, hT0Idx, hY0, hT0] at hYW; exact hYW
  have h5s : ∀ w, 955 ≤ w → w + 8 ≤ 1011 → (971 ≤ w ∨ w + 8 ≤ 963) → slotVal f5 w = slotVal f4 w :=
    fun w h1 h2 hdj => by
      rw [show pY.toNat / 4 = 963 by decide] at m5
      rw [slotVal_mul_disj l5 m5 h1 (by omega) (by decide) hdj, slotVal_eq_of_mem_eq h4bP.2]
  have hra5 : f5.mem 1014#10 = ra := by
    rw [m5, show pY.toNat / 4 = 963 by decide, memWriteWords_out (by omega) (by simp; omega),
      memWriteWords_out (by decide) (by simp), h4bP.2]; exact hra4
  -- Step 6: fe_add(T0, X, ZZ) -> X+ZZ at 987
  have ⟨r6s, pc6s⟩ := ptRegSetup_run (endPc := 0x007c) (clks :=
    c6s) pc5 hC.2.2.2.2.2.2.2.2.2.2.1 (by decide) (by decide) (by decide) (by decide) (by simp
      [c6s, hclks, xyzzDblSeq])
  let f5b := execXyzzBlock0 ((xyzzDblSeq.drop 17).take 3) f5
  have h5bP := ptRegSetup_pres (fs := f5) (steps := (xyzzDblSeq.drop 17).take 3) (by decide)
  have h5bR : f5b.getR .x2 = sp ∧ f5b.getR .x10 = pT0 ∧ f5b.getR .x11 = pX ∧ f5b.getR .x12 = pZZ :=
    by
    rcases f5 with ⟨_, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩, _, _, _, _, _, _, _⟩
    simp only [XyzzFastState.getR, SReg.toReg, BioRegs.get] at sp5
    simp only [f5b, execXyzzBlock0, execXyzzBlock, xyzzDblSeq, List.drop_succ_cons, List.drop_zero,
      List.take_succ_cons, List.take_zero, List.length_cons, List.length_nil, List.replicate,
      execXyzzOp, XyzzFastState.getR, XyzzFastState.setR, SReg.toReg, BioRegs.get, BioRegs.set,
      sp5, BitVec.zero_add, sp, pT0, pX, pZZ]
    exact ⟨trivial, trivial, trivial, trivial⟩
  obtain ⟨f6, o6, r6, l6, hXPZ, pc6, sp6, _, f0_6, ff6, m6, fr6⟩ :=
    ptJal_fe_add (fs := f5b) (clks := c6) pc6s h5bR.1 h5bR.2.1 h5bR.2.2.1 h5bR.2.2.2
      ((congrArg BioFifo.entries h5bP.1.1).trans f0_5)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      hC.2.2.2.2.2.2.2.2.2.2.2.1 (by decide) (xyzz_dbl_ret (by simp)) (by simp [c6, hclks])
  have hX5 : slotVal f5 955 = P.X := by
    rw [h5s 955 (by decide) (by decide) (Or.inr (by decide)),
      h4s 955 (by decide) (by decide) (Or.inr (by decide)),
      h3s 955 (by decide) (by decide) (Or.inr (by decide)),
      h2s 955 (by decide) (by decide), h1s 955 (by decide) (by decide)]; rfl
  have hZZ5 : slotVal f5 971 = P.ZZ := by
    rw [h5s 971 (by decide) (by decide) (Or.inl (by decide)),
      h4s 971 (by decide) (by decide) (Or.inr (by decide)),
      h3s 971 (by decide) (by decide) (Or.inr (by decide)),
      h2s 971 (by decide) (by decide), h1s 971 (by decide) (by decide)]; rfl
  have hXPZ' : slotVal f6 987 % p256 = fpAdd P.X P.ZZ := by
    have hX := (slotVal_eq_of_mem_eq (w := 955) h5bP.2).trans hX5
    have hZ := (slotVal_eq_of_mem_eq (w := 971) h5bP.2).trans hZZ5
    rw [hT0Idx, hXIdx, hZZIdx, hX, hZ] at hXPZ; exact hXPZ
  have h6s : ∀ w, 955 ≤ w → w + 8 ≤ 1011 → (995 ≤ w ∨ w + 8 ≤ 987) → slotVal f6 w = slotVal f5 w :=
    fun w h1 h2 hdj => by
      rw [show pT0.toNat / 4 = 987 by decide] at m6
      rw [slotVal_eq_of_mem_eq (fs₂ := { f5b with mem := memWriteWords f5b.mem 987 o6 }) m6,
        slotVal_memWriteWords_disj (by omega) (by omega) (by omega), slotVal_eq_of_mem_eq h5bP.2]
  have hra6 : f6.mem 1014#10 = ra := by
    rw [m6, show pT0.toNat / 4 = 987 by decide, memWriteWords_out (by omega) (by simp; omega),
      h5bP.2]; exact hra5
  -- Step 7: fe_sub(T2, X, ZZ) -> X-ZZ at 1003
  have ⟨r7s, pc7s⟩ := ptRegSetup_run (endPc := 0x0084) (clks :=
    c7s) pc6 hC.2.2.2.2.2.2.2.2.2.2.2.2.1 (by decide) (by decide) (by decide) (by decide) (by simp
      [c7s, hclks, xyzzDblSeq])
  let f6b := execXyzzBlock0 ((xyzzDblSeq.drop 21).take 3) f6
  have h6bP := ptRegSetup_pres (fs := f6) (steps := (xyzzDblSeq.drop 21).take 3) (by decide)
  have h6bR : f6b.getR .x2 = sp ∧ f6b.getR .x10 = pT2 ∧ f6b.getR .x11 = pX ∧ f6b.getR .x12 = pZZ :=
    by
    rcases f6 with ⟨_, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩, _, _, _, _, _, _, _⟩
    simp only [XyzzFastState.getR, SReg.toReg, BioRegs.get] at sp6
    simp only [f6b, execXyzzBlock0, execXyzzBlock, xyzzDblSeq, List.drop_succ_cons, List.drop_zero,
      List.take_succ_cons, List.take_zero, List.length_cons, List.length_nil, List.replicate,
      execXyzzOp, XyzzFastState.getR, XyzzFastState.setR, SReg.toReg, BioRegs.get, BioRegs.set,
      sp6, BitVec.zero_add, sp, pT2, pX, pZZ]
    exact ⟨trivial, trivial, trivial, trivial⟩
  obtain ⟨f7, o7, r7, l7, hXMZ, pc7, sp7, _, f0_7, ff7, m7, fr7⟩ :=
    ptJal_fe_sub (fs := f6b) (clks := c7) pc7s h6bR.1 h6bR.2.1 h6bR.2.2.1 h6bR.2.2.2
      ((congrArg BioFifo.entries h6bP.1.1).trans f0_6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      hC.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by decide) (xyzz_dbl_ret (by simp)) (by simp [c7, hclks])
  have hXMZ' : slotVal f7 1003 % p256 = fpSub P.X P.ZZ := by
    have hX : slotVal f6b 955 = P.X := by
      rw [slotVal_eq_of_mem_eq h6bP.2, h6s 955 (by decide) (by decide) (Or.inr (by decide)), hX5]
    have hZ : slotVal f6b 971 = P.ZZ := by
      rw [slotVal_eq_of_mem_eq h6bP.2, h6s 971 (by decide) (by decide) (Or.inr (by decide)), hZZ5]
    rw [hT2Idx, hXIdx, hZZIdx, hX, hZ] at hXMZ; exact hXMZ
  have h7s : ∀ w, 955 ≤ w → w + 8 ≤ 1003 → slotVal f7 w = slotVal f6 w := fun w h1 h2 => by
    rw [show pT2.toNat / 4 = 1003 by decide] at m7
    rw [slotVal_eq_of_mem_eq (fs₂ := { f6b with mem := memWriteWords f6b.mem 1003 o7 }) m7,
      slotVal_memWriteWords_disj (by omega) (by omega) (Or.inr (by omega)),
        slotVal_eq_of_mem_eq h6bP.2]
  have hra7 : f7.mem 1014#10 = ra := by
    rw [m7, show pT2.toNat / 4 = 1003 by decide, memWriteWords_out (by omega) (by simp; omega),
      h6bP.2]; exact hra6
  -- Step 8: fe_mul_ip(ZZ, T1) -> ZZ' at 971
  have ⟨r8s, pc8s⟩ := ptRegSetup_run (endPc := 0x008a) (clks :=
    c8s) pc7 hC.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by decide) (by decide) (by decide) (by decide)
      (by simp [c8s, hclks, xyzzDblSeq])
  let f7b := execXyzzBlock0 ((xyzzDblSeq.drop 25).take 2) f7
  have h7bP := ptRegSetup_pres (fs := f7) (steps := (xyzzDblSeq.drop 25).take 2) (by decide)
  have h7bR : f7b.getR .x2 = sp ∧ f7b.getR .x10 = pZZ ∧ f7b.getR .x12 = pT1 := by
    rcases f7 with ⟨_, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩, _, _, _, _, _, _, _⟩
    simp only [XyzzFastState.getR, SReg.toReg, BioRegs.get] at sp7
    simp only [f7b, execXyzzBlock0, execXyzzBlock, xyzzDblSeq, List.drop_succ_cons, List.drop_zero,
      List.take_succ_cons, List.take_zero, List.length_cons, List.length_nil, List.replicate,
      execXyzzOp, XyzzFastState.getR, XyzzFastState.setR, SReg.toReg, BioRegs.get, BioRegs.set,
      sp7, sp, pZZ, pT1]
    exact ⟨trivial, trivial, trivial⟩
  obtain ⟨f8, o8, r8, l8, hZZ', pc8, sp8, _, f0_8, ff8, m8, fr8⟩ :=
    ptJal_fe_mul_ip (fs := f7b) (clks := c8) pc8s h7bR.1 h7bR.2.1 h7bR.2.2
      ((congrArg BioFifo.entries h7bP.1.1).trans f0_7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      hC.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by decide) (xyzz_dbl_ret (by simp)) (by simp [c8, hclks])
  have hV7 : slotVal f7 995 = slotVal f2 995 := by
    rw [h7s 995 (by decide) (by decide), h6s 995 (by decide) (by decide) (Or.inl (by decide)),
      h5s 995 (by decide) (by decide) (Or.inl (by decide)),
        h4s 995 (by decide) (by decide) (Or.inl (by decide)),
      h3s 995 (by decide) (by decide) (Or.inl (by decide))]
  have hZZ8 : slotVal f8 971 % p256 = montMul P.ZZ (slotVal f2 995) := by
    have hZ : slotVal f7b 971 = P.ZZ := by
      rw [slotVal_eq_of_mem_eq h7bP.2, h7s 971 (by decide) (by decide),
        h6s 971 (by decide) (by decide) (Or.inr (by decide)), hZZ5]
    have hV0 : slotVal f7b 995 = slotVal f2 995 := (slotVal_eq_of_mem_eq h7bP.2).trans hV7
    rw [hZZIdx, hT1Idx, hZ, hV0] at hZZ'; exact hZZ'
  have h8s : ∀ w, 955 ≤ w → w + 8 ≤ 1011 → (979 ≤ w ∨ w + 8 ≤ 971) → slotVal f8 w = slotVal f7 w :=
    fun w h1 h2 hdj => by
      rw [show pZZ.toNat / 4 = 971 by decide] at m8
      rw [slotVal_mul_disj l8 m8 h1 (by omega) (by decide) hdj, slotVal_eq_of_mem_eq h7bP.2]
  have hra8 : f8.mem 1014#10 = ra := by
    rw [m8, show pZZ.toNat / 4 = 971 by decide, memWriteWords_out (by omega) (by simp; omega),
      memWriteWords_out (by decide) (by simp), h7bP.2]; exact hra7
  -- Step 9: fe_mul_ip(T1, X) -> S = V*X at 995
  have ⟨r9s, pc9s⟩ := ptRegSetup_run (endPc := 0x0090) (clks :=
    c9s) pc8 hC.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by decide) (by decide) (by decide) (by decide)
      (by simp [c9s, hclks, xyzzDblSeq])
  let f8b := execXyzzBlock0 ((xyzzDblSeq.drop 28).take 2) f8
  have h8bP := ptRegSetup_pres (fs := f8) (steps := (xyzzDblSeq.drop 28).take 2) (by decide)
  have h8bR : f8b.getR .x2 = sp ∧ f8b.getR .x10 = pT1 ∧ f8b.getR .x12 = pX := by
    rcases f8 with ⟨_, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩, _, _, _, _, _, _, _⟩
    simp only [XyzzFastState.getR, SReg.toReg, BioRegs.get] at sp8
    simp only [f8b, execXyzzBlock0, execXyzzBlock, xyzzDblSeq, List.drop_succ_cons, List.drop_zero,
      List.take_succ_cons, List.take_zero, List.length_cons, List.length_nil, List.replicate,
      execXyzzOp, XyzzFastState.getR, XyzzFastState.setR, SReg.toReg, BioRegs.get, BioRegs.set,
      sp8, BitVec.zero_add, sp, pT1, pX]
    exact ⟨trivial, trivial, trivial⟩
  obtain ⟨f9, o9, r9, l9, hS, pc9, sp9, _, f0_9, ff9, m9, fr9⟩ :=
    ptJal_fe_mul_ip (fs := f8b) (clks := c9) pc9s h8bR.1 h8bR.2.1 h8bR.2.2
      ((congrArg BioFifo.entries h8bP.1.1).trans f0_8)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      hC.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by decide) (xyzz_dbl_ret (by simp)) (by simp [c9,
        hclks])
  have hS' : slotVal f9 995 % p256 = montMul (slotVal f2 995) P.X := by
    have hV0 : slotVal f8b 995 = slotVal f2 995 := by
      rw [slotVal_eq_of_mem_eq h8bP.2, h8s 995 (by decide) (by decide) (Or.inl (by decide)), hV7]
    have hX0 : slotVal f8b 955 = P.X := by
      rw [slotVal_eq_of_mem_eq h8bP.2, h8s 955 (by decide) (by decide) (Or.inr (by decide)),
        h7s 955 (by decide) (by decide), h6s 955 (by decide) (by decide) (Or.inr (by decide)), hX5]
    rw [hT1Idx, hXIdx, hV0, hX0] at hS; exact hS
  have h9s : ∀ w, 955 ≤ w → w + 8 ≤ 1011 → (1003 ≤ w ∨ w + 8 ≤ 995) → slotVal f9 w = slotVal f8 w :=
    fun w h1 h2 hdj => by
      rw [show pT1.toNat / 4 = 995 by decide] at m9
      rw [slotVal_mul_disj l9 m9 h1 (by omega) (by decide) hdj, slotVal_eq_of_mem_eq h8bP.2]
  have hra9 : f9.mem 1014#10 = ra := by
    rw [m9, show pT1.toNat / 4 = 995 by decide, memWriteWords_out (by omega) (by simp; omega),
      memWriteWords_out (by decide) (by simp), h8bP.2]; exact hra8
  have hfull0 := ((((((((((((((((r0.trans r1).trans r2s).trans r2).trans r3s).trans r3).trans
    r4s).trans r4).trans r5s).trans r5).trans r6s).trans r6).trans r7s).trans r7).trans
    r8s).trans r8).trans r9s).trans r9
  have hfull : XyzzRun xyzzDblPcs1 xyzzDblObs1 fs clks f9 := xyzzRun_cast hfull0
    (by dsimp only [xyzzDblPcs1, blockPcs, xyzzDblSeq, List.drop_succ_cons, List.drop_zero,
          List.take_succ_cons, List.take_zero]
        simp only [List.append_assoc, List.cons_append, List.nil_append]; rfl)
    (by dsimp only [xyzzDblObs1, blockPcs, xyzzDblSeq, List.drop_succ_cons, List.drop_zero,
          List.take_succ_cons, List.take_zero, List.map_cons, List.map_nil]
        simp only [List.append_assoc, List.cons_append, List.nil_append]; rfl)
    hSplit.symm
  refine ⟨f9, slotVal f1 987, slotVal f2 995, slotVal f3 987, hfull, hU', hV', hW',
    by rw [h9s 979 (by decide) (by decide) (Or.inr (by decide)),
           h8s 979 (by decide) (by decide) (Or.inl (by decide)),
           h7s 979 (by decide) (by decide),
           h6s 979 (by decide) (by decide) (Or.inr (by decide)),
           h5s 979 (by decide) (by decide) (Or.inl (by decide))]; exact hZZZ',
    by rw [h9s 963 (by decide) (by decide) (Or.inr (by decide)),
           h8s 963 (by decide) (by decide) (Or.inr (by decide)),
           h7s 963 (by decide) (by decide),
           h6s 963 (by decide) (by decide) (Or.inr (by decide))]; exact hYW',
    by rw [h9s 987 (by decide) (by decide) (Or.inr (by decide)),
           h8s 987 (by decide) (by decide) (Or.inl (by decide)),
           h7s 987 (by decide) (by decide)]; exact hXPZ',
    by rw [h9s 1003 (by decide) (by decide) (Or.inl (by decide)),
           h8s 1003 (by decide) (by decide) (Or.inl (by decide))]; exact hXMZ',
    by rw [h9s 971 (by decide) (by decide) (Or.inr (by decide))]; exact hZZ8,
    hS', pc9, sp9, f0_9, ?_, hra9, ?_⟩
  · refine ⟨ff9.1.trans (h8bP.1.2.1.trans (ff8.1.trans (h7bP.1.2.1.trans (ff7.1.trans
        (h6bP.1.2.1.trans (ff6.1.trans (h5bP.1.2.1.trans (ff5.1.trans (h4bP.1.2.1.trans
          (ff4.1.trans (h3bP.1.2.1.trans (ff3.1.trans (h2bP.1.2.1.trans (ff2.1.trans
            (h1bP.1.2.1.trans (ff1.1.trans ff0.2.1)))))))))))))))),
      ff9.2.1.trans (h8bP.1.2.2.1.trans (ff8.2.1.trans (h7bP.1.2.2.1.trans (ff7.2.1.trans
        (h6bP.1.2.2.1.trans (ff6.2.1.trans (h5bP.1.2.2.1.trans (ff5.2.1.trans (h4bP.1.2.2.1.trans
          (ff4.2.1.trans (h3bP.1.2.2.1.trans (ff3.2.1.trans (h2bP.1.2.2.1.trans (ff2.2.1.trans
            (h1bP.1.2.2.1.trans (ff1.2.1.trans ff0.2.2.1)))))))))))))))),
      ff9.2.2.trans (h8bP.1.2.2.2.trans (ff8.2.2.trans (h7bP.1.2.2.2.trans (ff7.2.2.trans
        (h6bP.1.2.2.2.trans (ff6.2.2.trans (h5bP.1.2.2.2.trans (ff5.2.2.trans (h4bP.1.2.2.2.trans
          (ff4.2.2.trans (h3bP.1.2.2.2.trans (ff3.2.2.trans (h2bP.1.2.2.2.trans (ff2.2.2.trans
            (h1bP.1.2.2.2.trans (ff1.2.2.trans ff0.2.2.2))))))))))))))))⟩
  · have hfr := fr9.trans (h8bP.2 ▸ fr8.trans (h7bP.2 ▸ fr7.trans (h6bP.2 ▸ fr6.trans
      (h5bP.2 ▸ fr5.trans (h4bP.2 ▸ fr4.trans (h3bP.2 ▸ fr3.trans (h2bP.2 ▸ fr2.trans
        (h1bP.2 ▸ fr1.trans fr0))))))))
    exact hfr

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
  have hXIdx : pX.toNat / 4 = 955 := by decide
  have hYIdx : pY.toNat / 4 = 963 := by decide
  have hT0Idx : pT0.toNat / 4 = 987 := by decide
  have hT1Idx : pT1.toNat / 4 = 995 := by decide
  have hT2Idx : pT2.toNat / 4 = 1003 := by decide
  have hC := xyzz_dbl_seq_certs
  let c10s := clks.take 3; let c10 := (clks.drop 3).take 138
  let c11s := (clks.drop 141).take 3; let c11 := (clks.drop 144).take 138
  let c12s := (clks.drop 282).take 2; let c12 := (clks.drop 284).take 817
  let c13s := (clks.drop 1101).take 2; let c13 := (clks.drop 1103).take 818
  let c14s := (clks.drop 1921).take 2; let c14 := (clks.drop 1923).take 161
  let c15s := (clks.drop 2084).take 2; let c15 := (clks.drop 2086).take 161
  let c16s := (clks.drop 2247).take 3; let c16 := (clks.drop 2250).take 161
  let c17s := (clks.drop 2411).take 1; let c17 := (clks.drop 2412).take 817
  let c18s := (clks.drop 3229).take 3; let c18 := (clks.drop 3232).take 161
  let cLw := clks[3393]'(by omega); let cRet := clks[3394]'(by omega)
  have hSplit : clks = c10s ++ c10 ++ c11s ++ c11 ++ c12s ++ c12 ++ c13s ++ c13 ++
      c14s ++ c14 ++ c15s ++ c15 ++ c16s ++ c16 ++ c17s ++ c17 ++ c18s ++ c18 ++
      [cLw] ++ [cRet] := by
    calc clks = c10s ++ clks.drop 3 := (List.take_append_drop 3 clks).symm
      _ = c10s ++ c10 ++ clks.drop 141 := by rw [xyzz_drop_cut clks 3 138]; simp [c10]
      _ = c10s ++ c10 ++ c11s ++ clks.drop 144 := by rw [xyzz_drop_cut clks 141 3]; simp [c11s]
      _ = c10s ++ c10 ++ c11s ++ c11 ++ clks.drop 282 := by
          rw [xyzz_drop_cut clks 144 138]; simp [c11]
      _ = c10s ++ c10 ++ c11s ++ c11 ++ c12s ++ clks.drop 284 := by
          rw [xyzz_drop_cut clks 282 2]; simp [c12s]
      _ = c10s ++ c10 ++ c11s ++ c11 ++ c12s ++ c12 ++ clks.drop 1101 := by
          rw [xyzz_drop_cut clks 284 817]; simp [c12]
      _ = c10s ++ c10 ++ c11s ++ c11 ++ c12s ++ c12 ++ c13s ++ clks.drop 1103 := by
          rw [xyzz_drop_cut clks 1101 2]; simp [c13s]
      _ = c10s ++ c10 ++ c11s ++ c11 ++ c12s ++ c12 ++ c13s ++ c13 ++ clks.drop 1921 := by
          rw [xyzz_drop_cut clks 1103 818]; simp [c13]
      _ = c10s ++ c10 ++ c11s ++ c11 ++ c12s ++ c12 ++ c13s ++ c13 ++ c14s ++ clks.drop 1923 := by
          rw [xyzz_drop_cut clks 1921 2]; simp [c14s]
      _ = c10s ++ c10 ++ c11s ++ c11 ++ c12s ++ c12 ++ c13s ++ c13 ++ c14s ++ c14 ++
          clks.drop 2084 := by rw [xyzz_drop_cut clks 1923 161]; simp [c14]
      _ = c10s ++ c10 ++ c11s ++ c11 ++ c12s ++ c12 ++ c13s ++ c13 ++ c14s ++ c14 ++ c15s ++
          clks.drop 2086 := by rw [xyzz_drop_cut clks 2084 2]; simp [c15s]
      _ = c10s ++ c10 ++ c11s ++ c11 ++ c12s ++ c12 ++ c13s ++ c13 ++ c14s ++ c14 ++ c15s ++ c15 ++
          clks.drop 2247 := by rw [xyzz_drop_cut clks 2086 161]; simp [c15]
      _ = c10s ++ c10 ++ c11s ++ c11 ++ c12s ++ c12 ++ c13s ++ c13 ++ c14s ++ c14 ++ c15s ++ c15 ++
          c16s ++ clks.drop 2250 := by rw [xyzz_drop_cut clks 2247 3]; simp [c16s]
      _ = c10s ++ c10 ++ c11s ++ c11 ++ c12s ++ c12 ++ c13s ++ c13 ++ c14s ++ c14 ++ c15s ++ c15 ++
          c16s ++ c16 ++ clks.drop 2411 := by rw [xyzz_drop_cut clks 2250 161]; simp [c16]
      _ = c10s ++ c10 ++ c11s ++ c11 ++ c12s ++ c12 ++ c13s ++ c13 ++ c14s ++ c14 ++ c15s ++ c15 ++
          c16s ++ c16 ++ c17s ++ clks.drop 2412 := by rw [xyzz_drop_cut clks 2411 1]; simp [c17s]
      _ = c10s ++ c10 ++ c11s ++ c11 ++ c12s ++ c12 ++ c13s ++ c13 ++ c14s ++ c14 ++ c15s ++ c15 ++
          c16s ++ c16 ++ c17s ++ c17 ++ clks.drop 3229 := by
            rw [xyzz_drop_cut clks 2412 817]; simp [c17]
      _ = c10s ++ c10 ++ c11s ++ c11 ++ c12s ++ c12 ++ c13s ++ c13 ++ c14s ++ c14 ++ c15s ++ c15 ++
          c16s ++ c16 ++ c17s ++ c17 ++ c18s ++ clks.drop 3232 := by
            rw [xyzz_drop_cut clks 3229 3]; simp [c18s]
      _ = c10s ++ c10 ++ c11s ++ c11 ++ c12s ++ c12 ++ c13s ++ c13 ++ c14s ++ c14 ++ c15s ++ c15 ++
          c16s ++ c16 ++ c17s ++ c17 ++ c18s ++ c18 ++ clks.drop 3393 := by
            rw [xyzz_drop_cut clks 3232 161]; simp [c18]
      _ = c10s ++ c10 ++ c11s ++ c11 ++ c12s ++ c12 ++ c13s ++ c13 ++ c14s ++ c14 ++ c15s ++ c15 ++
          c16s ++ c16 ++ c17s ++ c17 ++ c18s ++ c18 ++ [cLw] ++ clks.drop 3394 := by
            rw [xyzz_drop_split1 clks 3393 (by omega)]; simp [cLw]
      _ = _ := by
          rw [xyzz_drop_split1 clks 3394 (by omega), List.drop_eq_nil_of_le (by omega),
            List.append_nil]
  -- Step 10: fe_add(X, T2, T2) -> d2 at 955
  have ⟨r10s, pc10s⟩ := ptRegSetup_run (endPc := 0x0098) (clks :=
    c10s) hpc hC.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by decide) (by decide) (by decide)
      (by decide) (by simp [c10s, hclks, xyzzDblSeq])
  let f9b := execXyzzBlock0 ((xyzzDblSeq.drop 31).take 3) fs
  have h9bP := ptRegSetup_pres (fs := fs) (steps := (xyzzDblSeq.drop 31).take 3) (by decide)
  have h9bR : f9b.getR .x2 = sp ∧ f9b.getR .x10 = pX ∧ f9b.getR .x11 = pT2 ∧ f9b.getR .x12 = pT2 :=
    by
    rcases fs with ⟨_, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩, _, _, _, _, _, _, _⟩
    simp only [XyzzFastState.getR, SReg.toReg, BioRegs.get] at hsp
    simp only [f9b, execXyzzBlock0, execXyzzBlock, xyzzDblSeq, List.drop_succ_cons, List.drop_zero,
      List.take_succ_cons, List.take_zero, List.length_cons, List.length_nil, List.replicate,
      execXyzzOp, XyzzFastState.getR, XyzzFastState.setR, SReg.toReg, BioRegs.get, BioRegs.set,
      hsp, BitVec.zero_add, sp, pX, pT2]
    exact ⟨trivial, trivial, trivial, trivial⟩
  obtain ⟨f10, o10, r10, l10, hd2, pc10, sp10, _, f0_10, ff10, m10, fr10⟩ :=
    ptJal_fe_add (fs := f9b) (clks := c10) pc10s h9bR.1 h9bR.2.1 h9bR.2.2.1 h9bR.2.2.2
      ((congrArg BioFifo.entries h9bP.1.1).trans hf0)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      hC.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by decide) (xyzz_dbl_ret (by simp)) (by simp
        [c10, hclks])
  have hd2' : slotVal f10 955 % p256 = fpAdd (slotVal fs 1003) (slotVal fs 1003) := by
    rw [hXIdx, hT2Idx, slotVal_eq_of_mem_eq (w := 1003) h9bP.2] at hd2; exact hd2
  have h10s : ∀ w, 963 ≤ w → w + 8 ≤ 1011 → slotVal f10 w = slotVal fs w := fun w h1 h2 => by
    rw [show pX.toNat / 4 = 955 by decide] at m10
    rw [slotVal_eq_of_mem_eq (fs₂ := { f9b with mem := memWriteWords f9b.mem 955 o10 }) m10,
      slotVal_memWriteWords_disj (by omega) (by omega) (Or.inl (by omega)),
        slotVal_eq_of_mem_eq h9bP.2]
  have hra10 : f10.mem 1014#10 = ra := by
    rw [m10, show pX.toNat / 4 = 955 by decide, memWriteWords_out (by omega) (by simp; omega),
      h9bP.2]; exact hraMem
  -- Step 11: fe_add(T2, T2, X) -> d3 at 1003
  have ⟨r11s, pc11s⟩ := ptRegSetup_run (endPc := 0x00a0) (clks :=
    c11s) pc10 hC.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by decide) (by decide) (by decide)
      (by decide) (by simp [c11s, hclks, xyzzDblSeq])
  let f10b := execXyzzBlock0 ((xyzzDblSeq.drop 35).take 3) f10
  have h10bP := ptRegSetup_pres (fs := f10) (steps := (xyzzDblSeq.drop 35).take 3) (by decide)
  have h10bR : f10b.getR .x2 = sp ∧ f10b.getR .x10 = pT2 ∧ f10b.getR .x11 = pT2 ∧
    f10b.getR .x12 = pX := by
    rcases f10 with ⟨_, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩, _, _, _, _, _, _, _⟩
    simp only [XyzzFastState.getR, SReg.toReg, BioRegs.get] at sp10
    simp only [f10b, execXyzzBlock0, execXyzzBlock, xyzzDblSeq, List.drop_succ_cons, List.drop_zero,
      List.take_succ_cons, List.take_zero, List.length_cons, List.length_nil, List.replicate,
      execXyzzOp, XyzzFastState.getR, XyzzFastState.setR, SReg.toReg, BioRegs.get, BioRegs.set,
      sp10, BitVec.zero_add, sp, pT2, pX]
    exact ⟨trivial, trivial, trivial, trivial⟩
  obtain ⟨f11, o11, r11, l11, hd3, pc11, sp11, _, f0_11, ff11, m11, fr11⟩ :=
    ptJal_fe_add (fs := f10b) (clks := c11) pc11s h10bR.1 h10bR.2.1 h10bR.2.2.1 h10bR.2.2.2
      ((congrArg BioFifo.entries h10bP.1.1).trans f0_10)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      hC.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by decide) (xyzz_dbl_ret (by simp)) (by simp
        [c11, hclks])
  have hd3' : slotVal f11 1003 % p256 = fpAdd (slotVal fs 1003) (slotVal f10 955) := by
    have hT2 : slotVal f10b 1003 = slotVal fs 1003 := by
      rw [slotVal_eq_of_mem_eq h10bP.2, h10s 1003 (by decide) (by decide)]
    have hX : slotVal f10b 955 = slotVal f10 955 := slotVal_eq_of_mem_eq h10bP.2
    rw [hT2Idx, hXIdx, hT2, hX] at hd3; exact hd3
  have h11s : ∀ w, 955 ≤ w → w + 8 ≤ 1003 → slotVal f11 w = slotVal f10 w := fun w h1 h2 => by
    rw [show pT2.toNat / 4 = 1003 by decide] at m11
    rw [slotVal_eq_of_mem_eq (fs₂ := { f10b with mem := memWriteWords f10b.mem 1003 o11 }) m11,
      slotVal_memWriteWords_disj (by omega) (by omega) (Or.inr (by omega)),
        slotVal_eq_of_mem_eq h10bP.2]
  have hra11 : f11.mem 1014#10 = ra := by
    rw [m11, show pT2.toNat / 4 = 1003 by decide, memWriteWords_out (by omega) (by simp; omega),
      h10bP.2]; exact hra10
  -- Step 12: fe_mul_ip(T0, T2) -> M at 987
  have ⟨r12s, pc12s⟩ := ptRegSetup_run (endPc := 0x00a6) (clks :=
    c12s) pc11 hC.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by decide) (by decide) (by decide)
      (by decide) (by simp [c12s, hclks, xyzzDblSeq])
  let f11b := execXyzzBlock0 ((xyzzDblSeq.drop 39).take 2) f11
  have h11bP := ptRegSetup_pres (fs := f11) (steps := (xyzzDblSeq.drop 39).take 2) (by decide)
  have h11bR : f11b.getR .x2 = sp ∧ f11b.getR .x10 = pT0 ∧ f11b.getR .x12 = pT2 := by
    rcases f11 with ⟨_, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩, _, _, _, _, _, _, _⟩
    simp only [XyzzFastState.getR, SReg.toReg, BioRegs.get] at sp11
    simp only [f11b, execXyzzBlock0, execXyzzBlock, xyzzDblSeq, List.drop_succ_cons, List.drop_zero,
      List.take_succ_cons, List.take_zero, List.length_cons, List.length_nil, List.replicate,
      execXyzzOp, XyzzFastState.getR, XyzzFastState.setR, SReg.toReg, BioRegs.get, BioRegs.set,
      sp11, sp, pT0, pT2]
    exact ⟨trivial, trivial, trivial⟩
  obtain ⟨f12, o12, r12, l12, hm, pc12, sp12, _, f0_12, ff12, m12, fr12⟩ :=
    ptJal_fe_mul_ip (fs := f11b) (clks := c12) pc12s h11bR.1 h11bR.2.1 h11bR.2.2
      ((congrArg BioFifo.entries h11bP.1.1).trans f0_11)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      hC.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by decide) (xyzz_dbl_ret (by simp))
        (by simp [c12, hclks])
  have hm' : slotVal f12 987 % p256 = montMul (slotVal fs 987) (slotVal f11 1003) := by
    have hT0 : slotVal f11b 987 = slotVal fs 987 := by
      rw [slotVal_eq_of_mem_eq h11bP.2, h11s 987 (by decide) (by decide),
        h10s 987 (by decide) (by decide)]
    have hT2 : slotVal f11b 1003 = slotVal f11 1003 := slotVal_eq_of_mem_eq h11bP.2
    rw [hT0Idx, hT2Idx, hT0, hT2] at hm; exact hm
  have h12s : ∀ w, 955 ≤ w → w + 8 ≤ 1011 → (995 ≤ w ∨ w + 8 ≤ 987) →
    slotVal f12 w = slotVal f11 w :=
    fun w h1 h2 hdj => by
      rw [show pT0.toNat / 4 = 987 by decide] at m12
      rw [slotVal_mul_disj l12 m12 h1 (by omega) (by decide) hdj, slotVal_eq_of_mem_eq h11bP.2]
  have hra12 : f12.mem 1014#10 = ra := by
    rw [m12, show pT0.toNat / 4 = 987 by decide, memWriteWords_out (by omega) (by simp; omega),
      memWriteWords_out (by decide) (by simp), h11bP.2]; exact hra11
  -- Step 13: fe_sqr(X, T0) -> M^2 at 955 (preserves a0 = pX!)
  have ⟨r13s, pc13s⟩ := ptRegSetup_run (endPc := 0x00ac) (clks :=
    c13s) pc12 hC.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by decide) (by decide)
      (by decide) (by decide) (by simp [c13s, hclks, xyzzDblSeq])
  let f12b := execXyzzBlock0 ((xyzzDblSeq.drop 42).take 2) f12
  have h12bP := ptRegSetup_pres (fs := f12) (steps := (xyzzDblSeq.drop 42).take 2) (by decide)
  have h12bR : f12b.getR .x2 = sp ∧ f12b.getR .x10 = pX ∧ f12b.getR .x11 = pT0 := by
    rcases f12 with ⟨_, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩, _, _, _, _, _, _, _⟩
    simp only [XyzzFastState.getR, SReg.toReg, BioRegs.get] at sp12
    simp only [f12b, execXyzzBlock0, execXyzzBlock, xyzzDblSeq, List.drop_succ_cons, List.drop_zero,
      List.take_succ_cons, List.take_zero, List.length_cons, List.length_nil, List.replicate,
      execXyzzOp, XyzzFastState.getR, XyzzFastState.setR, SReg.toReg, BioRegs.get, BioRegs.set,
      sp12, BitVec.zero_add, sp, pX, pT0]
    exact ⟨trivial, trivial, trivial⟩
  obtain ⟨f13, o13, r13, l13, hm2, pc13, sp13, a10_13, f0_13, ff13, m13, fr13⟩ :=
    ptJal_fe_sqr (fs := f12b) (clks := c13) pc13s h12bR.1 h12bR.2.1 h12bR.2.2
      ((congrArg BioFifo.entries h12bP.1.1).trans f0_12)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      hC.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by decide) (xyzz_dbl_ret (by simp))
        (by simp [c13, hclks])
  have hm2' : slotVal f13 955 % p256 = montSqr (slotVal f12 987) := by
    rw [hXIdx, hT0Idx, slotVal_eq_of_mem_eq (w := 987) h12bP.2] at hm2; exact hm2
  have h13s : ∀ w, 963 ≤ w → w + 8 ≤ 1011 → slotVal f13 w = slotVal f12 w := fun w h1 h2 => by
    rw [show pX.toNat / 4 = 955 by decide] at m13
    rw [slotVal_mul_disj l13 m13 (by omega) (by omega) (by decide) (Or.inl (by omega)),
      slotVal_eq_of_mem_eq h12bP.2]
  have hra13 : f13.mem 1014#10 = ra := by
    rw [m13, show pX.toNat / 4 = 955 by decide, memWriteWords_out (by omega) (by simp; omega),
      memWriteWords_out (by decide) (by simp), h12bP.2]; exact hra12
  -- Step 14: fe_sub(X, X, T1) -> x1 = M^2 - S at 955 (reuses a0 = pX!)
  have ⟨r14s, pc14s⟩ := ptRegSetup_run (endPc := 0x00b2) (clks :=
    c14s) pc13 hC.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by decide) (by decide)
      (by decide) (by decide) (by simp [c14s, hclks, xyzzDblSeq])
  let f13b := execXyzzBlock0 ((xyzzDblSeq.drop 45).take 2) f13
  have h13bP := ptRegSetup_pres (fs := f13) (steps := (xyzzDblSeq.drop 45).take 2) (by decide)
  have h13bR : f13b.getR .x2 = sp ∧ f13b.getR .x10 = pX ∧ f13b.getR .x11 = pX ∧
    f13b.getR .x12 = pT1 := by
    rcases f13 with ⟨_, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩, _, _, _, _, _, _, _⟩
    simp only [XyzzFastState.getR, SReg.toReg, BioRegs.get] at sp13 a10_13
    simp only [f13b, execXyzzBlock0, execXyzzBlock, xyzzDblSeq, List.drop_succ_cons, List.drop_zero,
      List.take_succ_cons, List.take_zero, List.length_cons, List.length_nil, List.replicate,
      execXyzzOp, XyzzFastState.getR, XyzzFastState.setR, SReg.toReg, BioRegs.get, BioRegs.set,
      sp13, a10_13, BitVec.zero_add, sp, pX, pT1]
    exact ⟨trivial, trivial, trivial, trivial⟩
  obtain ⟨f14, o14, r14, l14, hx1, pc14, sp14, a10_14, f0_14, ff14, m14, fr14⟩ :=
    ptJal_fe_sub (fs := f13b) (clks := c14) pc14s h13bR.1 h13bR.2.1 h13bR.2.2.1 h13bR.2.2.2
      ((congrArg BioFifo.entries h13bP.1.1).trans f0_13)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      hC.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by decide) (xyzz_dbl_ret
        (by simp)) (by simp [c14, hclks])
  have hS13 : slotVal f13 995 = slotVal fs 995 := by
    rw [h13s 995 (by decide) (by decide), h12s 995 (by decide) (by decide) (Or.inl (by decide)),
      h11s 995 (by decide) (by decide), h10s 995 (by decide) (by decide)]
  have hx1' : slotVal f14 955 % p256 = fpSub (slotVal f13 955) (slotVal fs 995) := by
    have hX : slotVal f13b 955 = slotVal f13 955 := slotVal_eq_of_mem_eq h13bP.2
    have hS0 : slotVal f13b 995 = slotVal fs 995 := (slotVal_eq_of_mem_eq h13bP.2).trans hS13
    rw [hXIdx, hT1Idx, hX, hS0] at hx1; exact hx1
  have h14s : ∀ w, 963 ≤ w → w + 8 ≤ 1011 → slotVal f14 w = slotVal f13 w := fun w h1 h2 => by
    rw [show pX.toNat / 4 = 955 by decide] at m14
    rw [slotVal_eq_of_mem_eq (fs₂ := { f13b with mem := memWriteWords f13b.mem 955 o14 }) m14,
      slotVal_memWriteWords_disj (by omega) (by omega) (Or.inl (by omega)),
        slotVal_eq_of_mem_eq h13bP.2]
  have hra14 : f14.mem 1014#10 = ra := by
    rw [m14, show pX.toNat / 4 = 955 by decide, memWriteWords_out (by omega) (by simp; omega),
      h13bP.2]; exact hra13
  -- Step 15: fe_sub(X, X, T1) -> X' = x1 - S at 955 (reuses a0 = pX!)
  have ⟨r15s, pc15s⟩ := ptRegSetup_run (endPc := 0x00b8) (clks :=
    c15s) pc14 hC.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by decide) (by decide)
      (by decide) (by decide) (by simp [c15s, hclks, xyzzDblSeq])
  let f14b := execXyzzBlock0 ((xyzzDblSeq.drop 48).take 2) f14
  have h14bP := ptRegSetup_pres (fs := f14) (steps := (xyzzDblSeq.drop 48).take 2) (by decide)
  have h14bR : f14b.getR .x2 = sp ∧ f14b.getR .x10 = pX ∧ f14b.getR .x11 = pX ∧
    f14b.getR .x12 = pT1 := by
    rcases f14 with ⟨_, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩, _, _, _, _, _, _, _⟩
    simp only [XyzzFastState.getR, SReg.toReg, BioRegs.get] at sp14 a10_14
    simp only [f14b, execXyzzBlock0, execXyzzBlock, xyzzDblSeq, List.drop_succ_cons, List.drop_zero,
      List.take_succ_cons, List.take_zero, List.length_cons, List.length_nil, List.replicate,
      execXyzzOp, XyzzFastState.getR, XyzzFastState.setR, SReg.toReg, BioRegs.get, BioRegs.set,
      sp14, a10_14, BitVec.zero_add, sp, pX, pT1]
    exact ⟨trivial, trivial, trivial, trivial⟩
  obtain ⟨f15, o15, r15, l15, hx', pc15, sp15, _, f0_15, ff15, m15, fr15⟩ :=
    ptJal_fe_sub (fs := f14b) (clks := c15) pc15s h14bR.1 h14bR.2.1 h14bR.2.2.1 h14bR.2.2.2
      ((congrArg BioFifo.entries h14bP.1.1).trans f0_14)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      hC.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by decide) (xyzz_dbl_ret
        (by simp)) (by simp [c15, hclks])
  have hx'' : slotVal f15 955 % p256 = fpSub (slotVal f14 955) (slotVal fs 995) := by
    have hX : slotVal f14b 955 = slotVal f14 955 := slotVal_eq_of_mem_eq h14bP.2
    have hS0 : slotVal f14b 995 = slotVal fs 995 := by
      rw [slotVal_eq_of_mem_eq h14bP.2, h14s 995 (by decide) (by decide), hS13]
    rw [hXIdx, hT1Idx, hX, hS0] at hx'; exact hx'
  have h15s : ∀ w, 963 ≤ w → w + 8 ≤ 1011 → slotVal f15 w = slotVal f14 w := fun w h1 h2 => by
    rw [show pX.toNat / 4 = 955 by decide] at m15
    rw [slotVal_eq_of_mem_eq (fs₂ := { f14b with mem := memWriteWords f14b.mem 955 o15 }) m15,
      slotVal_memWriteWords_disj (by omega) (by omega) (Or.inl (by omega)),
        slotVal_eq_of_mem_eq h14bP.2]
  have hra15 : f15.mem 1014#10 = ra := by
    rw [m15, show pX.toNat / 4 = 955 by decide, memWriteWords_out (by omega) (by simp; omega),
      h14bP.2]; exact hra14
  -- Step 16: fe_sub(T1, T1, X) -> smx = S - X' at 995 (preserves a0 = pT1!)
  have ⟨r16s, pc16s⟩ := ptRegSetup_run (endPc := 0x00c0) (clks :=
    c16s) pc15 hC.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by decide)
      (by decide) (by decide) (by decide) (by simp [c16s, hclks, xyzzDblSeq])
  let f15b := execXyzzBlock0 ((xyzzDblSeq.drop 51).take 3) f15
  have h15bP := ptRegSetup_pres (fs := f15) (steps := (xyzzDblSeq.drop 51).take 3) (by decide)
  have h15bR : f15b.getR .x2 = sp ∧ f15b.getR .x10 = pT1 ∧ f15b.getR .x11 = pT1 ∧
    f15b.getR .x12 = pX := by
    rcases f15 with ⟨_, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩, _, _, _, _, _, _, _⟩
    simp only [XyzzFastState.getR, SReg.toReg, BioRegs.get] at sp15
    simp only [f15b, execXyzzBlock0, execXyzzBlock, xyzzDblSeq, List.drop_succ_cons, List.drop_zero,
      List.take_succ_cons, List.take_zero, List.length_cons, List.length_nil, List.replicate,
      execXyzzOp, XyzzFastState.getR, XyzzFastState.setR, SReg.toReg, BioRegs.get, BioRegs.set,
      sp15, BitVec.zero_add, sp, pT1, pX]
    exact ⟨trivial, trivial, trivial, trivial⟩
  obtain ⟨f16, o16, r16, l16, hsmx, pc16, sp16, a10_16, f0_16, ff16, m16, fr16⟩ :=
    ptJal_fe_sub (fs := f15b) (clks := c16) pc16s h15bR.1 h15bR.2.1 h15bR.2.2.1 h15bR.2.2.2
      ((congrArg BioFifo.entries h15bP.1.1).trans f0_15)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      hC.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by decide) (xyzz_dbl_ret
        (by simp)) (by simp [c16, hclks])
  have hsmx' : slotVal f16 995 % p256 = fpSub (slotVal fs 995) (slotVal f15 955) := by
    have hS0 : slotVal f15b 995 = slotVal fs 995 := by
      rw [slotVal_eq_of_mem_eq h15bP.2, h15s 995 (by decide) (by decide),
        h14s 995 (by decide) (by decide), hS13]
    have hX : slotVal f15b 955 = slotVal f15 955 := slotVal_eq_of_mem_eq h15bP.2
    rw [hT1Idx, hXIdx, hS0, hX] at hsmx; exact hsmx
  have h16s : ∀ w, 955 ≤ w → w + 8 ≤ 995 → slotVal f16 w = slotVal f15 w := fun w h1 h2 => by
    rw [show pT1.toNat / 4 = 995 by decide] at m16
    rw [slotVal_eq_of_mem_eq (fs₂ := { f15b with mem := memWriteWords f15b.mem 995 o16 }) m16,
      slotVal_memWriteWords_disj (by omega) (by omega) (Or.inr (by omega)),
        slotVal_eq_of_mem_eq h15bP.2]
  have hra16 : f16.mem 1014#10 = ra := by
    rw [m16, show pT1.toNat / 4 = 995 by decide, memWriteWords_out (by omega) (by simp; omega),
      h15bP.2]; exact hra15
  -- Step 17: fe_mul_ip(T1, T0) -> y1 = smx * M at 995 (reuses a0 = pT1!)
  have ⟨r17s, pc17s⟩ := ptRegSetup_run (endPc := 0x00c4) (clks :=
    c17s) pc16 hC.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by decide)
      (by decide) (by decide) (by decide) (by simp [c17s, hclks, xyzzDblSeq])
  let f16b := execXyzzBlock0 ((xyzzDblSeq.drop 55).take 1) f16
  have h16bP := ptRegSetup_pres (fs := f16) (steps := (xyzzDblSeq.drop 55).take 1) (by decide)
  have h16bR : f16b.getR .x2 = sp ∧ f16b.getR .x10 = pT1 ∧ f16b.getR .x12 = pT0 := by
    rcases f16 with ⟨_, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩, _, _, _, _, _, _, _⟩
    simp only [XyzzFastState.getR, SReg.toReg, BioRegs.get] at sp16 a10_16
    simp only [f16b, execXyzzBlock0, execXyzzBlock, xyzzDblSeq, List.drop_succ_cons, List.drop_zero,
      List.take_succ_cons, List.take_zero, List.length_cons, List.length_nil, List.replicate,
      execXyzzOp, XyzzFastState.getR, XyzzFastState.setR, SReg.toReg, BioRegs.get, BioRegs.set,
      sp16, a10_16, sp, pT1, pT0]
    exact ⟨trivial, trivial, trivial⟩
  obtain ⟨f17, o17, r17, l17, hy1, pc17, sp17, _, f0_17, ff17, m17, fr17⟩ :=
    ptJal_fe_mul_ip (fs := f16b) (clks := c17) pc17s h16bR.1 h16bR.2.1 h16bR.2.2
      ((congrArg BioFifo.entries h16bP.1.1).trans f0_16)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      hC.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by decide)
        (xyzz_dbl_ret (by simp)) (by simp [c17, hclks])
  have hy1' : slotVal f17 995 % p256 = montMul (slotVal f16 995) (slotVal f12 987) := by
    have hT1 : slotVal f16b 995 = slotVal f16 995 := slotVal_eq_of_mem_eq h16bP.2
    have hM0 : slotVal f16b 987 = slotVal f12 987 := by
      rw [slotVal_eq_of_mem_eq h16bP.2, h16s 987 (by decide) (by decide),
        h15s 987 (by decide) (by decide), h14s 987 (by decide) (by decide),
          h13s 987 (by decide) (by decide)]
    rw [hT1Idx, hT0Idx, hT1, hM0] at hy1; exact hy1
  have h17s : ∀ w, 955 ≤ w → w + 8 ≤ 995 → slotVal f17 w = slotVal f16 w := fun w h1 h2 => by
    rw [show pT1.toNat / 4 = 995 by decide] at m17
    rw [slotVal_mul_disj l17 m17 h1 (by omega) (by decide) (Or.inr (by omega)),
      slotVal_eq_of_mem_eq h16bP.2]
  have hra17 : f17.mem 1014#10 = ra := by
    rw [m17, show pT1.toNat / 4 = 995 by decide, memWriteWords_out (by omega) (by simp; omega),
      memWriteWords_out (by decide) (by simp), h16bP.2]; exact hra16
  -- Step 18: fe_sub(Y, T1, Y) -> Y' at 963
  have ⟨r18s, pc18s⟩ := ptRegSetup_run (endPc := 0x00cc) (clks :=
    c18s) pc17 hC.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by decide)
      (by decide) (by decide) (by decide) (by simp [c18s, hclks, xyzzDblSeq])
  let f17b := execXyzzBlock0 ((xyzzDblSeq.drop 57).take 3) f17
  have h17bP := ptRegSetup_pres (fs := f17) (steps := (xyzzDblSeq.drop 57).take 3) (by decide)
  have h17bR : f17b.getR .x2 = sp ∧ f17b.getR .x10 = pY ∧ f17b.getR .x11 = pT1 ∧
    f17b.getR .x12 = pY := by
    rcases f17 with ⟨_, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩, _, _, _, _, _, _, _⟩
    simp only [XyzzFastState.getR, SReg.toReg, BioRegs.get] at sp17
    simp only [f17b, execXyzzBlock0, execXyzzBlock, xyzzDblSeq, List.drop_succ_cons, List.drop_zero,
      List.take_succ_cons, List.take_zero, List.length_cons, List.length_nil, List.replicate,
      execXyzzOp, XyzzFastState.getR, XyzzFastState.setR, SReg.toReg, BioRegs.get, BioRegs.set,
      sp17, BitVec.zero_add, sp, pY, pT1]
    exact ⟨trivial, trivial, trivial, trivial⟩
  obtain ⟨f18, o18, r18, l18, hy', pc18, sp18, _, f0_18, ff18, m18, fr18⟩ :=
    ptJal_fe_sub (fs := f17b) (clks := c18) pc18s h17bR.1 h17bR.2.1 h17bR.2.2.1 h17bR.2.2.2
      ((congrArg BioFifo.entries h17bP.1.1).trans f0_17)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      hC.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by decide)
        (xyzz_dbl_ret (by simp)) (by simp [c18, hclks])
  have hy'' : slotVal f18 963 % p256 = fpSub (slotVal f17 995) (slotVal fs 963) := by
    have hT1 : slotVal f17b 995 = slotVal f17 995 := slotVal_eq_of_mem_eq h17bP.2
    have hY0 : slotVal f17b 963 = slotVal fs 963 := by
      rw [slotVal_eq_of_mem_eq h17bP.2, h17s 963 (by decide) (by decide),
        h16s 963 (by decide) (by decide),
        h15s 963 (by decide) (by decide), h14s 963 (by decide) (by decide),
          h13s 963 (by decide) (by decide),
        h12s 963 (by decide) (by decide) (Or.inr (by decide)), h11s 963 (by decide) (by decide),
        h10s 963 (by decide) (by decide)]
    rw [hYIdx, hT1Idx, hT1, hY0] at hy'; exact hy'
  have h18s : ∀ w, 955 ≤ w → w + 8 ≤ 1011 → (971 ≤ w ∨ w + 8 ≤ 963) →
    slotVal f18 w = slotVal f17 w :=
    fun w h1 h2 hdj => by
      rw [show pY.toNat / 4 = 963 by decide] at m18
      rw [slotVal_eq_of_mem_eq (fs₂ := { f17b with mem := memWriteWords f17b.mem 963 o18 }) m18,
        slotVal_memWriteWords_disj (by omega) (by omega) (by omega), slotVal_eq_of_mem_eq h17bP.2]
  have hra18 : f18.mem 1014#10 = ra := by
    rw [m18, show pY.toNat / 4 = 963 by decide, memWriteWords_out (by omega) (by simp; omega),
      h17bP.2]; exact hra17
  -- Step 19: lw ra, 236(sp); ret
  have hEx : (0x0eec#32 + 0xec#32 : BitVec 32).toNat < 0x1000 ∧
      (0x0eec#32 + 0xec#32 : BitVec 32).extractLsb' 0 2 = 0#2 ∧
      (0x0eec#32 + 0xec#32 : BitVec 32).extractLsb' 2 10 = 1014#10 := by decide +kernel
  have rLw := xyzzRun_step1 0x00ce 2 (.lw .x1 .x2 0xec#32) cLw f18 pc18
    hC.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    (fun _ _ _ h => by cases h) (by dsimp only [fastOpReady]; rw [sp18]; exact ⟨hEx.1, hEx.2.1⟩)
  let f19 := execXyzzOp cLw (.lw .x1 .x2 0xec#32) 2 f18
  have h19st : f19.pc = 0x00d0#32 ∧ f19.getR .x1 = ra ∧ f19.getR .x2 = sp ∧
      f19.f0.entries = [] ∧ F123Eq f19 f18 ∧ f19.mem = f18.mem := by
    rcases f18 with ⟨pc_, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩, _, _, _, ⟨f0_, _⟩, _, _, _⟩
    simp only [XyzzFastState.getR, SReg.toReg, BioRegs.get] at sp18
    dsimp only at pc18 f0_18 hra18; subst pc_ f0_
    simp only [f19, execXyzzOp, XyzzFastState.getR, XyzzFastState.setR, SReg.toReg, BioRegs.get,
      BioRegs.set, sp18, hEx.2.2, hra18, F123Eq, sp]
    exact ⟨by decide, trivial, trivial, trivial, ⟨trivial, trivial, trivial⟩, trivial⟩
  have rRet := xyzzRun_jr_eq (r := .x1) (tgt := ra) (clk := cRet) h19st.1 h19st.2.1 hret
    hC.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hfull0 := ((((((((((((((((((r10s.trans r10).trans r11s).trans r11).trans r12s).trans
    r12).trans r13s).trans r13).trans r14s).trans r14).trans r15s).trans r15).trans
    r16s).trans r16).trans r17s).trans r17).trans r18s).trans r18).trans rLw).trans rRet
  have hLwObs : fastOpObs 0x00ce#32 (.lw .x1 .x2 0xec#32) f18 =
      { pc := 0x00ce#32, memClass := classifyXyzzMemAccess (some (false, sp + 236#32, 4))
        status := some .stepped } := by
    simp only [fastOpObs, sp18]; rfl
  have hfull : XyzzRun xyzzDblPcs2 xyzzDblObs2 fs clks { f19 with pc := ra } := xyzzRun_cast hfull0
    (by dsimp only [xyzzDblPcs2, blockPcs, xyzzDblSeq, List.drop_succ_cons, List.drop_zero,
          List.take_succ_cons, List.take_zero]
        simp only [List.append_assoc, List.cons_append, List.nil_append]; rfl)
    (by rw [hLwObs]
        dsimp only [xyzzDblObs2, blockPcs, xyzzDblSeq, List.drop_succ_cons, List.drop_zero,
          List.take_succ_cons, List.take_zero, List.map_cons, List.map_nil]
        simp only [List.append_assoc, List.cons_append, List.nil_append]; rfl)
    hSplit.symm
  let fEnd := { f19 with pc := ra }
  have hmEnd : fEnd.mem = f18.mem := h19st.2.2.2.2.2
  have hXEnd : slotVal fEnd 955 = slotVal f15 955 := by
    rw [slotVal_eq_of_mem_eq hmEnd, h18s 955 (by decide) (by decide) (Or.inr (by decide)),
      h17s 955 (by decide) (by decide), h16s 955 (by decide) (by decide)]
  have hZPres : ∀ w, (w = 971 ∨ w = 979) → slotVal fEnd w = slotVal fs w := fun w hw => by
    rcases hw with rfl | rfl <;>
      rw [slotVal_eq_of_mem_eq hmEnd, h18s _ (by decide) (by decide) (Or.inl (by decide)),
        h17s _ (by decide) (by decide), h16s _ (by decide) (by decide),
        h15s _ (by decide) (by decide), h14s _ (by decide) (by decide),
        h13s _ (by decide) (by decide), h12s _ (by decide) (by decide) (Or.inr (by decide)),
        h11s _ (by decide) (by decide), h10s _ (by decide) (by decide)]
  have hF123Tr : ∀ {a b c : XyzzFastState}, F123Eq a b → F123Eq b c → F123Eq a c :=
    fun h1 h2 => ⟨h1.1.trans h2.1, h1.2.1.trans h2.2.1, h1.2.2.trans h2.2.2⟩
  refine ⟨fEnd, slotVal f10 955, slotVal f11 1003, slotVal f12 987, slotVal f13 955,
    slotVal f14 955, slotVal f16 995, slotVal f17 995, hfull, hd2', hd3', hm', hm2', hx1',
    by rw [hXEnd]; exact hx'', by rw [hXEnd]; exact hsmx', hy1',
    by rw [slotVal_eq_of_mem_eq hmEnd]; exact hy'',
    hZPres 971 (Or.inl rfl), hZPres 979 (Or.inr rfl),
    rfl, h19st.2.1, h19st.2.2.1, h19st.2.2.2.1,
    hF123Tr h19st.2.2.2.2.1 (hF123Tr ff18 (hF123Tr h17bP.1.2 (hF123Tr ff17 (hF123Tr h16bP.1.2
      (hF123Tr ff16 (hF123Tr h15bP.1.2 (hF123Tr ff15 (hF123Tr h14bP.1.2 (hF123Tr ff14
        (hF123Tr h13bP.1.2 (hF123Tr ff13 (hF123Tr h12bP.1.2 (hF123Tr ff12 (hF123Tr h11bP.1.2
          (hF123Tr ff11 (hF123Tr h10bP.1.2 (hF123Tr ff10 h9bP.1.2))))))))))))))))),
    hmEnd.symm ▸ fr18.trans (h17bP.2 ▸ fr17.trans (h16bP.2 ▸ fr16.trans
      (h15bP.2 ▸ fr15.trans (h14bP.2 ▸ fr14.trans (h13bP.2 ▸ fr13.trans (h12bP.2 ▸ fr12.trans
        (h11bP.2 ▸ fr11.trans (h10bP.2 ▸ fr10.trans (h9bP.2 ▸ XyzzPtFrame.refl _)))))))))⟩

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
