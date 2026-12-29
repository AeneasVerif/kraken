/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ed25519_1Bio.ScalarSPhases

/-!
# End-to-End Assembly Verification of `ed25519_4core_scalar_s` (`Ed25519_1Bio.ScalarS`)

Zero-Kraken-TCB verification directly on the **exact linked bytes** of
`ImageDataEd25519.ed25519_4core_scalar_s` (`1,518` exact steps along fixed PC trace `scalarS_pcs`):
1. `ed25519_4core_scalar_s_bioCoreExec`: exact `(r + h * a) % edL` (`Ed25519.edScalarMulAddBytes`)
   pushed to FIFO2, 30-bit cycle count pushed to FIFO3, halt trap at `0xea0`, `.text`/`.rodata`
   & shared-frame preservation.
2. `ed25519_4core_scalar_s_uniform_pc_ct`: secret-independent fixed 1,518-step PC trace
   `scalarS_pcs` for ANY two secret tuples `(r₁, h₁, a₁)` and `(r₂, h₂, a₂)`.
3. `ed25519_4core_scalar_s_bioSystemSteps`: 4-core `BioSystemSteps` lift on any enabled core `cid`.
4. `ed25519_4core_scalar_s_qPicoRv32`: fabricated Quartz `qPicoRv32` (`runPicoCoreStream` +
   `CoreBoundaryRel`) lift for arbitrary streaming environments and live bus ready signals.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ed25519_1Bio

open LeanQbe.T.Examples.Crypto.Ed25519
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.PicoRv32
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.BioIsa
open LeanQbe.T.Examples.Quartz.Bao1x.Bio.Verify.CoreRefines
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Concurrency
  (limbs32Val words32ToBytes)

@[expose] public section

/-! ## 1. Straight-Line & Control-Flow Block Wrappers -/

private theorem execStraightBlock_strip (cid : CoreId) (blk : List FastEntry)
    (envs : List BioCoreEnv) (fs : FastState) (startOff endOff : Nat) (ops : List FastOp)
    (hstr : checkStraightBlock blk startOff endOff = true)
    (hops : stripNops (blk.map fun e => e.2.1) = ops)
    (hlen : envs.length = blk.length) (hpc : fs.pc = BitVec.ofNat 32 startOff)
    (hready : opsReady ed25519_4core_scalar_s.imageBytes ops fs) :
    fastBlockReady cid ed25519_4core_scalar_s.imageBytes blk envs fs ∧
    execFastBlock cid blk envs fs = { execOpsPure ops fs with pc := BitVec.ofNat 32 endOff } := by
  have ⟨hbr, hex⟩ := execFastBlock_eq_execOpsPure cid ed25519_4core_scalar_s.imageBytes
    blk envs fs startOff endOff hstr hlen hpc ((opsReady_stripNops ..).mp (hops ▸ hready))
  exact ⟨hbr, by rw [hex, ← execOpsPure_stripNops, hops]⟩

private theorem execFastBlock_csubCall (cid : CoreId)
    (callOff : Nat) (callImm : BitVec 32) (retOff : Nat)
    (callBlk : List FastEntry) (envs : List BioCoreEnv) (fs : FastState)
    (hcallBlk : callBlk = [(callOff, .jal .x1 callImm, 4)])
    (hretPc : (BitVec.ofNat 32 callOff + 4#32) &&& ~~~1#32 = BitVec.ofNat 32 retOff)
    (htgtPc : (BitVec.ofNat 32 callOff + callImm) &&& ~~~1#32 = BitVec.ofNat 32 0x008)
    (hretMask : (BitVec.ofNat 32 retOff + 0#32) &&& ~~~1#32 = BitVec.ofNat 32 retOff)
    (hlen : envs.length = 80) (hpc : fs.pc = BitVec.ofNat 32 callOff)
    (ha1 : fs.getR .x11 = 0x00000fd0#32) (ha2 : fs.getR .x12 = 0x00000ea4#32)
    (hL : ∀ i : Nat, i < 8 → fs.mem (a10 (937 + i)) = scalarSConstLWords.getD i 0#32) :
    let fs' := execFastBlock cid (callBlk ++ scalarSCsubBlk) envs fs
    let sin := [fs.getR .x5, fs.getR .x6, fs.getR .x7, fs.getR .x8,
                fs.getR .x9, fs.getR .x3, fs.getR .x4, fs.getR .x26]
    let sout := [fs'.getR .x5, fs'.getR .x6, fs'.getR .x7, fs'.getR .x8,
                 fs'.getR .x9, fs'.getR .x3, fs'.getR .x4, fs'.getR .x26]
    fastBlockReady cid ed25519_4core_scalar_s.imageBytes (callBlk ++ scalarSCsubBlk) envs fs ∧
    fs'.pc = BitVec.ofNat 32 retOff ∧ limbs32Val sout = csubL (limbs32Val sin) ∧
    fs'.getR .x2 = fs.getR .x2 ∧ fs'.getR .x11 = fs.getR .x11 ∧ fs'.getR .x12 = fs.getR .x12 ∧
    FifosEq fs' fs ∧ MemFrameRange 1012 1020 fs' fs := by
  have hcsubSplit : scalarSCsubBlk = scalarSCsubBlk.take 78 ++ scalarSCsubBlk.drop 78 :=
    (List.take_append_drop 78 scalarSCsubBlk).symm
  have hlen78 : (scalarSCsubBlk.take 78).length = 78 := by decide +kernel
  rcases envs with _ | ⟨e0, erest⟩
  · simp at hlen
  simp only [List.length_cons] at hlen
  have htakeLen : (erest.take 78).length = 78 := by
    simp
    omega
  have hdropLen : (erest.drop 78).length = 1 := by
    simp
    omega
  rcases hdrop : erest.drop 78 with _ | ⟨eRet, _ | _⟩ <;> simp [hdrop] at hdropLen
  rw [hcallBlk, hcsubSplit, show e0 :: erest = [e0] ++ erest from rfl,
    (List.take_append_drop 78 erest).symm, hdrop,
    fastBlockReady_append cid _ _ _ [e0] _ fs rfl,
    fastBlockReady_append cid _ _ _ (erest.take 78) [eRet] _ (by rw [htakeLen, hlen78]),
    execFastBlock_append cid _ _ [e0] _ fs rfl,
    execFastBlock_append cid _ _ (erest.take 78) [eRet] _ (by rw [htakeLen, hlen78])]
  obtain ⟨fs1, hfs1⟩ : ∃ s, s = execFastBlock cid [(callOff, .jal .x1 callImm, 4)] [e0] fs :=
    ⟨_, rfl⟩
  rw [← hfs1]
  have h1Eq : fs1 = { fs.setR .x1 (BitVec.ofNat 32 retOff) with pc := BitVec.ofNat 32 0x008 } := by
    rw [hfs1]
    dsimp only [execFastBlock, execFastOp]
    rw [hpc, hretPc, htgtPc]
  have h1k : ∀ r, r ≠ .x1 → fs1.getR r = fs.getR r := fun r hr => by
    rw [h1Eq]
    exact getR_setR_ne fs .x1 r _ hr.symm
  have h1m : fs1.mem = fs.mem := by
    rw [h1Eq]
    exact mem_setR ..
  have ⟨hrB, hvalB, hBx1, hBx2, hBx11, hBx12, hBf0, hBf1, hBf2, hBf3, hBm⟩ :=
    execOpsPure_csubLBody fs1 ((h1k .x11 (by decide)).trans ha1) ((h1k .x12 (by decide)).trans ha2)
      (fun i hi => (congrFun h1m _).trans (hL i hi))
  have ⟨h2R, h2Eq⟩ := execStraightBlock_strip cid (scalarSCsubBlk.take 78) (erest.take 78) fs1
    0x008 0x13c csubLBodyOps scalarS_straight_cert.2.2.2.2.2.2.2.2.2.2.2.2.2.1 scalarSCsub_ops_eq
    (by rw [htakeLen, hlen78]) (by rw [h1Eq]) hrB
  obtain ⟨fsB, hfsB⟩ : ∃ s, s = execOpsPure csubLBodyOps fs1 := ⟨_, rfl⟩
  rw [← hfsB] at hvalB hBx1 hBx2 hBx11 hBx12 hBf0 hBf1 hBf2 hBf3 hBm h2Eq
  rw [scalarS_ctrl_cert.2.2.2.2.2.2.2.1, h2Eq]
  have h3Eq : execFastBlock cid [(316, .jalr .x0 .x1 0#32, 4)] [eRet]
      { fsB with pc := BitVec.ofNat 32 0x13c } = { fsB with pc := BitVec.ofNat 32 retOff } := by
    dsimp only [execFastBlock, execFastOp]
    rw [show ({ fsB with pc := BitVec.ofNat 32 0x13c } : FastState).getR .x1 =
      BitVec.ofNat 32 retOff from hBx1.trans (h1Eq.symm ▸ getR_setR_same _ .x1 _ (by decide)),
      hretMask]
    cases fsB
    rfl
  rw [h3Eq]
  refine ⟨⟨⟨hpc, trivial, trivial⟩, h2R, ⟨rfl, trivial, trivial⟩⟩, rfl, ?_,
    hBx2.trans (h1k .x2 (by decide)), hBx11.trans (h1k .x11 (by decide)),
    hBx12.trans (h1k .x12 (by decide)),
    (FifosEq.trans ⟨hBf0, hBf1, hBf2, hBf3⟩ (h1Eq.symm ▸ FifosEq.of_setR _ _ _)),
    fun a ha => (hBm a ha).trans (congrFun h1m a)⟩
  simpa only [getR_with_pc, h1k .x5 (by decide), h1k .x6 (by decide), h1k .x7 (by decide),
    h1k .x8 (by decide), h1k .x9 (by decide), h1k .x3 (by decide), h1k .x4 (by decide),
    h1k .x26 (by decide)] using hvalB

private theorem hSlice_envs (n m : Nat) (l : List BioCoreEnv) (hl : l.length = n + m) :
    ∃ l1 l2, l = l1 ++ l2 ∧ l1.length = n ∧ l2.length = m :=
  ⟨l.take n, l.drop n, (List.take_append_drop n l).symm, by simp [hl], by simp [hl]⟩

private theorem getD_append_right_env (x y : List BioCoreEnv) (k : Nat) (hk : x.length ≤ k) :
    (x ++ y).getD k {} = y.getD (k - x.length) {} := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right hk]

private theorem limbs32Val_range8_split (f : BitVec 10 → BitVec 32) (base : Nat) :
    limbs32Val ((List.range 8).map fun i => f (BitVec.ofNat 10 (base + i))) =
    limbs32Val [f (BitVec.ofNat 10 base), f (BitVec.ofNat 10 (base + 1)),
                f (BitVec.ofNat 10 (base + 2)), f (BitVec.ofNat 10 (base + 3))] +
    2 ^ 128 * limbs32Val [f (BitVec.ofNat 10 (base + 4)), f (BitVec.ofNat 10 (base + 5)),
                          f (BitVec.ofNat 10 (base + 6)), f (BitVec.ofNat 10 (base + 7))] := by
  have h := limbs32Val_append
    [f (BitVec.ofNat 10 base), f (BitVec.ofNat 10 (base + 1)),
     f (BitVec.ofNat 10 (base + 2)), f (BitVec.ofNat 10 (base + 3))]
    [f (BitVec.ofNat 10 (base + 4)), f (BitVec.ofNat 10 (base + 5)),
     f (BitVec.ofNat 10 (base + 6)), f (BitVec.ofNat 10 (base + 7))]
  have hmap : ((List.range 8).map fun i => f (BitVec.ofNat 10 (base + i))) =
      [f (BitVec.ofNat 10 base), f (BitVec.ofNat 10 (base + 1)),
       f (BitVec.ofNat 10 (base + 2)), f (BitVec.ofNat 10 (base + 3)),
       f (BitVec.ofNat 10 (base + 4)), f (BitVec.ofNat 10 (base + 5)),
       f (BitVec.ofNat 10 (base + 6)), f (BitVec.ofNat 10 (base + 7))] := by
    dsimp only [List.range, List.range.loop, List.map]
    simp only [Nat.add_zero]
  rw [hmap]
  simpa only [List.cons_append, List.nil_append, List.length_cons, List.length_nil] using h

/-- Unified 2-iteration rotating-window MAC loop (`P2_STEP` when `addIn = true`, `P1_STEP` when
`addIn = false`). -/
private theorem execFastBlock_macLoop2 (cid : CoreId) (blk : List FastEntry)
    (nBody loopOff bodyEndOff nextOff : Nat) (bneImm : BitVec 32)
    (bodyOps : List FastOp) (addIn : Bool)
    (dstW srcW : Nat) (envs : List BioCoreEnv) (fs : FastState)
    (hLenBlk : (blk.take nBody).length = nBody)
    (hStr : checkStraightBlock (blk.take nBody) loopOff bodyEndOff = true)
    (hOps : stripNops ((blk.take nBody).map fun e => e.2.1) = bodyOps)
    (hTail : blk.drop nBody =
      [(bodyEndOff, .addi .x10 .x10 16#32, 4), (bodyEndOff + 4, .addi .x12 .x12 16#32, 4),
       (bodyEndOff + 8, .bne .x12 .x11 bneImm, 4)])
    (hBodySpec : ∀ (s : FastState) (dW sW : Nat),
      s.getR .x10 = BitVec.ofNat 32 (4 * dW) → s.getR .x12 = BitVec.ofNat 32 (4 * sW) →
      956 ≤ dW → dW + 4 ≤ 1024 → sW + 4 ≤ 1024 → (dW + 4 ≤ sW ∨ sW + 4 ≤ dW) →
      let s' := execOpsPure bodyOps s
      let out4 := [s'.mem (BitVec.ofNat 10 dW), s'.mem (BitVec.ofNat 10 (dW + 1)),
                   s'.mem (BitVec.ofNat 10 (dW + 2)), s'.mem (BitVec.ofNat 10 (dW + 3))]
      let in4  := [s.mem (BitVec.ofNat 10 dW), s.mem (BitVec.ofNat 10 (dW + 1)),
                   s.mem (BitVec.ofNat 10 (dW + 2)), s.mem (BitVec.ofNat 10 (dW + 3))]
      let y4   := [s.mem (BitVec.ofNat 10 sW), s.mem (BitVec.ofNat 10 (sW + 1)),
                   s.mem (BitVec.ofNat 10 (sW + 2)), s.mem (BitVec.ofNat 10 (sW + 3))]
      opsReady ed25519_4core_scalar_s.imageBytes bodyOps s ∧
      limbs32Val out4 + 2 ^ 128 * limbs32Val [s'.getR .x5, s'.getR .x6, s'.getR .x7, s'.getR .x26] =
        (if addIn then limbs32Val in4 else 0) +
        limbs32Val [s.getR .x5, s.getR .x6, s.getR .x7, s.getR .x26] +
        limbs32Val [s.getR .x8, s.getR .x9, s.getR .x3, s.getR .x4] * limbs32Val y4 ∧
      s'.getR .x2 = s.getR .x2 ∧ s'.getR .x8 = s.getR .x8 ∧ s'.getR .x9 = s.getR .x9 ∧
      s'.getR .x3 = s.getR .x3 ∧ s'.getR .x4 = s.getR .x4 ∧ s'.getR .x10 = s.getR .x10 ∧
      s'.getR .x11 = s.getR .x11 ∧ s'.getR .x12 = s.getR .x12 ∧
      s'.f0 = s.f0 ∧ s'.f1 = s.f1 ∧ s'.f2 = s.f2 ∧ s'.f3 = s.f3 ∧
      (∀ a : BitVec 10, a.toNat < dW ∨ dW + 4 ≤ a.toNat → s'.mem a = s.mem a))
    (hPcBack : (BitVec.ofNat 32 (bodyEndOff + 8) + bneImm) &&& ~~~1#32 = BitVec.ofNat 32 loopOff)
    (hPcExit : (BitVec.ofNat 32 (bodyEndOff + 8) + 4#32) &&& ~~~1#32 = BitVec.ofNat 32 nextOff)
    (hPc4 : (BitVec.ofNat 32 bodyEndOff + 4#32) &&& ~~~1#32 = BitVec.ofNat 32 (bodyEndOff + 4))
    (hPc8 : (BitVec.ofNat 32 (bodyEndOff + 4) + 4#32) &&& ~~~1#32 =
      BitVec.ofNat 32 (bodyEndOff + 8))
    (hdstLo : 956 ≤ dstW) (hdstHi : dstW + 8 ≤ 1024) (hsrcHi : srcW + 8 ≤ 1024)
    (hdisj : dstW + 8 ≤ srcW ∨ srcW + 8 ≤ dstW)
    (hlen : envs.length = 2 * (nBody + 3)) (hpc : fs.pc = BitVec.ofNat 32 loopOff)
    (ha0 : fs.getR .x10 = BitVec.ofNat 32 (4 * dstW))
    (ha2 : fs.getR .x12 = BitVec.ofNat 32 (4 * srcW))
    (ha1 : fs.getR .x11 = BitVec.ofNat 32 (4 * (srcW + 8))) :
    let fs' := execFastBlock cid (blk ++ blk) envs fs
    let out8 := (List.range 8).map fun i => fs'.mem (BitVec.ofNat 10 (dstW + i))
    let in8  := (List.range 8).map fun i => fs.mem (BitVec.ofNat 10 (dstW + i))
    let y8   := (List.range 8).map fun i => fs.mem (BitVec.ofNat 10 (srcW + i))
    fastBlockReady cid ed25519_4core_scalar_s.imageBytes (blk ++ blk) envs fs ∧
    fs'.pc = BitVec.ofNat 32 nextOff ∧
    limbs32Val out8 + 2 ^ 256 * limbs32Val [fs'.getR .x5, fs'.getR .x6, fs'.getR .x7,
      fs'.getR .x26] =
      (if addIn then limbs32Val in8 else 0) +
      limbs32Val [fs.getR .x5, fs.getR .x6, fs.getR .x7, fs.getR .x26] +
      limbs32Val [fs.getR .x8, fs.getR .x9, fs.getR .x3, fs.getR .x4] * limbs32Val y8 ∧
    fs'.getR .x2 = fs.getR .x2 ∧ fs'.getR .x10 = BitVec.ofNat 32 (4 * (dstW + 8)) ∧
    fs'.f0 = fs.f0 ∧ fs'.f1 = fs.f1 ∧ fs'.f2 = fs.f2 ∧ fs'.f3 = fs.f3 ∧
    (∀ a : BitVec 10, a.toNat < dstW ∨ dstW + 8 ≤ a.toNat → fs'.mem a = fs.mem a) := by
  have hBlkEq : blk = blk.take nBody ++ blk.drop nBody := (List.take_append_drop nBody blk).symm
  have hBlkLen : blk.length = nBody + 3 := by
    rw [hBlkEq, List.length_append, hLenBlk, hTail]
    rfl
  have hIter : ∀ (s : FastState) (es : List BioCoreEnv) (dW sW : Nat) (isLast : Bool),
      es.length = nBody + 3 → s.pc = BitVec.ofNat 32 loopOff →
      s.getR .x10 = w32 dW → s.getR .x12 = w32 sW →
      s.getR .x11 = w32 (if isLast then sW + 4 else sW + 8) →
      956 ≤ dW → dW + 4 ≤ 1024 → sW + 4 ≤ 1024 → (dW + 4 ≤ sW ∨ sW + 4 ≤ dW) →
      let s' := execFastBlock cid blk es s
      let out4 :=
        [s'.mem (a10 dW), s'.mem (a10 (dW + 1)), s'.mem (a10 (dW + 2)), s'.mem (a10 (dW + 3))]
      let in4  := [s.mem (a10 dW), s.mem (a10 (dW + 1)), s.mem (a10 (dW + 2)), s.mem (a10 (dW + 3))]
      let y4   := [s.mem (a10 sW), s.mem (a10 (sW + 1)), s.mem (a10 (sW + 2)), s.mem (a10 (sW + 3))]
      fastBlockReady cid ed25519_4core_scalar_s.imageBytes blk es s ∧
      s'.pc = BitVec.ofNat 32 (if isLast then nextOff else loopOff) ∧
      limbs32Val out4 + 2 ^ 128 * limbs32Val [s'.getR .x5, s'.getR .x6, s'.getR .x7, s'.getR .x26] =
        (if addIn then limbs32Val in4 else 0) +
        limbs32Val [s.getR .x5, s.getR .x6, s.getR .x7, s.getR .x26] +
        limbs32Val [s.getR .x8, s.getR .x9, s.getR .x3, s.getR .x4] * limbs32Val y4 ∧
      s'.getR .x2 = s.getR .x2 ∧ s'.getR .x8 = s.getR .x8 ∧ s'.getR .x9 = s.getR .x9 ∧
      s'.getR .x3 = s.getR .x3 ∧ s'.getR .x4 = s.getR .x4 ∧
      s'.getR .x10 = w32 (dW + 4) ∧ s'.getR .x12 = w32 (sW + 4) ∧ s'.getR .x11 = s.getR .x11 ∧
      FifosEq s' s ∧ MemFrameRange dW (dW + 4) s' s := by
    intro s es dW sW isLast hesL hspc ha0S ha2S ha1S hdL hdH hsH hdj
    have htL : (es.take nBody).length = nBody := by
      simp
      omega
    have hdLen : (es.drop nBody).length = 3 := by
      simp
      omega
    rcases hdl : es.drop nBody with _ | ⟨e1, _ | ⟨e2, _ | ⟨e3, _ | _⟩⟩⟩ <;> simp [hdl] at hdLen
    rw [hBlkEq, (List.take_append_drop nBody es).symm, hdl,
      fastBlockReady_append cid _ _ _ (es.take nBody) _ s (by rw [htL, hLenBlk]),
      execFastBlock_append cid _ _ (es.take nBody) _ s (by rw [htL, hLenBlk])]
    have ⟨hrB, heqB, hBx2, hBx8, hBx9, hBx3, hBx4, hBx10, hBx11, hBx12, hBf0, hBf1, hBf2, hBf3,
      hBm⟩ :=
      hBodySpec s dW sW ha0S ha2S hdL hdH hsH hdj
    have ⟨hR1, hE1⟩ := execStraightBlock_strip cid (blk.take nBody) (es.take nBody) s
      loopOff bodyEndOff bodyOps hStr hOps (by rw [htL, hLenBlk]) hspc hrB
    obtain ⟨sm, hsm⟩ : ∃ x, x = execOpsPure bodyOps s := ⟨_, rfl⟩
    rw [← hsm] at heqB hBx2 hBx8 hBx9 hBx3 hBx4 hBx10 hBx11 hBx12 hBf0 hBf1 hBf2 hBf3 hBm hE1
    rw [hTail, hE1]
    have hadd16 (w : Nat) (hw : w + 4 ≤ 1024) : w32 w + 16#32 = w32 (w + 4) := by
      apply BitVec.eq_of_toNat_eq
      simp only [w32, BitVec.toNat_add, BitVec.toNat_ofNat]
      omega
    have hneq : w32 (sW + 4) ≠ w32 (sW + 8) := fun he => by
      have := congrArg BitVec.toNat he
      simp only [w32, BitVec.toNat_ofNat] at this
      omega
    let st0 : FastState := { sm with pc := BitVec.ofNat 32 bodyEndOff }
    have hst0_eq : execFastBlock cid [(bodyEndOff, .addi .x10 .x10 16#32, 4),
        (bodyEndOff + 4, .addi .x12 .x12 16#32, 4), (bodyEndOff + 8, .bne .x12 .x11 bneImm, 4)]
        [e1, e2, e3] st0 =
        { (st0.setR .x10 (w32 (dW + 4))).setR .x12 (w32 (sW + 4)) with
          pc := BitVec.ofNat 32 (if isLast then nextOff else loopOff) } ∧
        fastBlockReady cid ed25519_4core_scalar_s.imageBytes
          [(bodyEndOff, .addi .x10 .x10 16#32, 4), (bodyEndOff + 4, .addi .x12 .x12 16#32, 4),
           (bodyEndOff + 8, .bne .x12 .x11 bneImm, 4)] [e1, e2, e3] st0 := by
      have hstep1 : execFastOp cid e1 (.addi .x10 .x10 16#32) 4 st0 =
          { st0.setR .x10 (w32 (dW + 4)) with pc := BitVec.ofNat 32 (bodyEndOff + 4) } := by
        dsimp only [execFastOp]
        rw [show st0.getR .x10 = sm.getR .x10 from rfl, hBx10, ha0S, hadd16 dW hdH, hPc4]
      obtain ⟨st1, hst1⟩ : ∃ x, x = st0.setR .x10 (w32 (dW + 4)) := ⟨_, rfl⟩
      have hstep2 : execFastOp cid e2 (.addi .x12 .x12 16#32) 4
        { st1 with pc := BitVec.ofNat 32 (bodyEndOff + 4) } =
          { st1.setR .x12 (w32 (sW + 4)) with pc := BitVec.ofNat 32 (bodyEndOff + 8) } := by
        dsimp only [execFastOp]
        rw [getR_with_pc, hst1, getR_setR_ne _ .x10 .x12 _ (by decide),
          show st0.getR .x12 = sm.getR .x12 from rfl,
          hBx12, ha2S, hadd16 sW hsH, hPc8]
        cases st1
        rfl
      obtain ⟨st2, hst2⟩ : ∃ x, x = st1.setR .x12 (w32 (sW + 4)) := ⟨_, rfl⟩
      have hstep3 : execFastOp cid e3 (.bne .x12 .x11 bneImm) 4
        { st2 with pc := BitVec.ofNat 32 (bodyEndOff + 8) } =
          { st2 with pc := BitVec.ofNat 32 (if isLast then nextOff else loopOff) } := by
        dsimp only [execFastOp]
        simp only [getR_with_pc, hst2, getR_setR_same _ .x12 _ (by decide),
          getR_setR_ne _ .x12 .x11 _ (by decide), hst1, getR_setR_ne _ .x10 .x11 _ (by decide),
          show st0.getR .x11 = sm.getR .x11 from rfl, hBx11, ha1S]
        cases isLast
        · simp only [Bool.false_eq_true, ↓reduceIte, bne_iff_ne, ne_eq, hneq, not_false_eq_true,
            hPcBack]
        · simp only [↓reduceIte, bne_self_eq_false, Bool.false_eq_true, hPcExit]
      refine ⟨by
          dsimp only [execFastBlock]
          rw [hstep1, ← hst1, hstep2, ← hst2, hstep3, hst2, hst1],
        by
          dsimp only [fastBlockReady, fastOpReady]
          rw [hstep1, ← hst1, hstep2, ← hst2]
          exact ⟨rfl, trivial, rfl, trivial, rfl, trivial, trivial⟩⟩
    dsimp only
    rw [show ({ sm with pc := BitVec.ofNat 32 bodyEndOff } : FastState) = st0 from rfl, hst0_eq.1]
    have hsmEq : ∀ r, r ≠ .x10 → r ≠ .x12 →
        ({ (st0.setR .x10 (w32 (dW + 4))).setR .x12 (w32 (sW + 4)) with
          pc := BitVec.ofNat 32 (if isLast then nextOff else loopOff) } : FastState).getR r =
            sm.getR r :=
      fun r h10 h12 => by
        rw [getR_with_pc, getR_setR_ne _ _ _ _ h12.symm, getR_setR_ne _ _ _ _ h10.symm]
        rfl
    have hmemEq : ({ (st0.setR .x10 (w32 (dW + 4))).setR .x12 (w32 (sW + 4)) with
        pc := BitVec.ofNat 32 (if isLast then nextOff else loopOff) } : FastState).mem =
          sm.mem := by
      rw [mem_with_pc, mem_setR, mem_setR]
    refine ⟨⟨hR1, hst0_eq.2⟩, rfl,
      by
        rw [hmemEq, hsmEq .x5 (by decide) (by decide), hsmEq .x6 (by decide) (by decide),
          hsmEq .x7 (by decide) (by decide), hsmEq .x26 (by decide) (by decide)]
        exact heqB,
      (hsmEq .x2 (by decide) (by decide)).trans hBx2,
        (hsmEq .x8 (by decide) (by decide)).trans hBx8,
      (hsmEq .x9 (by decide) (by decide)).trans hBx9,
        (hsmEq .x3 (by decide) (by decide)).trans hBx3,
      (hsmEq .x4 (by decide) (by decide)).trans hBx4,
      by rw [getR_with_pc, getR_setR_ne _ _ _ _ (by decide), getR_setR_same _ _ _ (by decide)],
      by rw [getR_with_pc, getR_setR_same _ _ _ (by decide)],
      (hsmEq .x11 (by decide) (by decide)).trans hBx11,
      ((FifosEq.of_with_pc ..).trans ((FifosEq.of_setR ..).trans (FifosEq.of_setR ..))).trans
        ⟨hBf0, hBf1, hBf2, hBf3⟩,
      fun a ha => by
        rw [hmemEq]
        exact hBm a ha⟩
  have ht1 : (envs.take (nBody + 3)).length = nBody + 3 := by
    simp
    omega
  have ht2 : (envs.drop (nBody + 3)).length = nBody + 3 := by
    simp
    omega
  rw [(List.take_append_drop (nBody + 3) envs).symm,
    fastBlockReady_append cid _ blk blk _ _ fs (by rw [ht1, hBlkLen]),
    execFastBlock_append cid blk blk _ _ fs (by rw [ht1, hBlkLen])]
  obtain ⟨fs1, hfs1⟩ : ∃ x, x = execFastBlock cid blk (envs.take (nBody + 3)) fs := ⟨_, rfl⟩
  rw [← hfs1]
  have ⟨hr1, h1pc, heq1, h1x2, h1x8, h1x9, h1x3, h1x4, h1x10, h1x12, h1x11, h1f, h1m⟩ :=
    hIter fs (envs.take (nBody + 3)) dstW srcW false ht1 hpc ha0 ha2 ha1 hdstLo (by omega)
      (by omega) (by omega)
  rw [← hfs1] at h1pc heq1 h1x2 h1x8 h1x9 h1x3 h1x4 h1x10 h1x12 h1x11 h1f h1m
  have ⟨hr2, h2pc, heq2, h2x2, _, _, _, _, h2x10, _, _, h2f, h2m⟩ :=
    hIter fs1 (envs.drop (nBody + 3)) (dstW + 4) (srcW + 4) true ht2 h1pc h1x10 h1x12
      (by
        rw [h1x11, ha1]
        simp [show srcW + 4 + 4 = srcW + 8 by omega])
      (by omega) (by omega) (by omega) (by omega)
  obtain ⟨fs2, hfs2⟩ : ∃ x, x = execFastBlock cid blk (envs.drop (nBody + 3)) fs1 := ⟨_, rfl⟩
  rw [← hfs2] at h2pc heq2 h2x2 h2x10 h2f h2m ⊢
  refine ⟨⟨hr1, hr2⟩, h2pc, ?_, h2x2.trans h1x2,
    by rw [h2x10, show dstW + 4 + 4 = dstW + 8 by omega],
    h2f.1.trans h1f.1, h2f.2.1.trans h1f.2.1, h2f.2.2.1.trans h1f.2.2.1, h2f.2.2.2.trans h1f.2.2.2,
    fun a ha => (h2m a (by omega)).trans (h1m a (by omega))⟩
  have h1mAt (k : Nat) (hk : k < 4) :
      fs1.mem (a10 (dstW + 4 + k)) = fs.mem (a10 (dstW + 4 + k)) ∧
      fs1.mem (a10 (srcW + 4 + k)) = fs.mem (a10 (srcW + 4 + k)) :=
    ⟨h1m _ (Or.inr (by
        simp only [a10, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : dstW + 4 + k < 1024)]
        omega)),
     h1m _ (by
         simp only [a10, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : srcW + 4 + k < 1024)]
         omega)⟩
  have h2mLo (k : Nat) (hk : k < 4) : fs2.mem (a10 (dstW + k)) = fs1.mem (a10 (dstW + k)) :=
    h2m _ (Or.inl (by
        simp only [a10, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : dstW + k < 1024)]
        omega))
  rw [limbs32Val_range8_split fs2.mem dstW, limbs32Val_range8_split fs.mem dstW,
    limbs32Val_range8_split fs.mem srcW]
  have h0 := h2mLo 0 (by decide)
  simp only [Nat.add_zero] at h0
  rw [h0, h2mLo 1 (by decide), h2mLo 2 (by decide), h2mLo 3 (by decide)]
  change limbs32Val [fs2.mem (a10 (dstW + 4)), fs2.mem (a10 (dstW + 4 + 1)),
    fs2.mem (a10 (dstW + 4 + 2)), fs2.mem (a10 (dstW + 4 + 3))] +
    2 ^ 128 * limbs32Val [fs2.getR .x5, fs2.getR .x6, fs2.getR .x7, fs2.getR .x26] = _ at heq2
  have hm10 := h1mAt 0 (by decide)
  simp only [Nat.add_zero] at hm10
  rw [h1x8, h1x9, h1x3, h1x4,
    hm10.1, (h1mAt 1 (by decide)).1, (h1mAt 2 (by decide)).1, (h1mAt 3 (by decide)).1,
    hm10.2, (h1mAt 1 (by decide)).2, (h1mAt 2 (by decide)).2, (h1mAt 3 (by decide)).2,
    show dstW + 4 + 1 = dstW + 5 by omega, show dstW + 4 + 2 = dstW + 6 by omega,
    show dstW + 4 + 3 = dstW + 7 by omega, show srcW + 4 + 1 = srcW + 5 by omega,
    show srcW + 4 + 2 = srcW + 6 by omega, show srcW + 4 + 3 = srcW + 7 by omega] at heq2
  cases addIn <;> simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add] at heq1 heq2 ⊢ <;>
    ( have := congrArg (2 ^ 128 * ·) heq2
      simp only [Nat.mul_add, ← Nat.mul_assoc,
        show 2 ^ 128 * 2 ^ 128 = 2 ^ 256 by decide] at this
      grind )

/-- Generic 2-iteration `P2_STEP` loop (`scalarSP1aLoopBlk` or `scalarSP1bLoopBlk`, 286 instrs). -/
private theorem execFastBlock_p2Loop2 (cid : CoreId) (blk : List FastEntry)
    (loopOff bodyEndOff nextOff : Nat) (bneImm : BitVec 32)
    (dstW srcW : Nat) (envs : List BioCoreEnv) (fs : FastState)
    (hLenBlk : (blk.take 140).length = 140)
    (hStr : checkStraightBlock (blk.take 140) loopOff bodyEndOff = true)
    (hOps : stripNops ((blk.take 140).map fun e => e.2.1) = p2Loop4Ops)
    (hTail : blk.drop 140 =
      [(bodyEndOff, .addi .x10 .x10 16#32, 4), (bodyEndOff + 4, .addi .x12 .x12 16#32, 4),
       (bodyEndOff + 8, .bne .x12 .x11 bneImm, 4)])
    (hPcBack : (BitVec.ofNat 32 (bodyEndOff + 8) + bneImm) &&& ~~~1#32 = BitVec.ofNat 32 loopOff)
    (hPcExit : (BitVec.ofNat 32 (bodyEndOff + 8) + 4#32) &&& ~~~1#32 = BitVec.ofNat 32 nextOff)
    (hPc4 : (BitVec.ofNat 32 bodyEndOff + 4#32) &&& ~~~1#32 = BitVec.ofNat 32 (bodyEndOff + 4))
    (hPc8 : (BitVec.ofNat 32 (bodyEndOff + 4) + 4#32) &&& ~~~1#32 =
      BitVec.ofNat 32 (bodyEndOff + 8))
    (hdstLo : 956 ≤ dstW) (hdstHi : dstW + 8 ≤ 1024) (hsrcHi : srcW + 8 ≤ 1024)
    (hdisj : dstW + 8 ≤ srcW ∨ srcW + 8 ≤ dstW)
    (hlen : envs.length = 286) (hpc : fs.pc = BitVec.ofNat 32 loopOff)
    (ha0 : fs.getR .x10 = BitVec.ofNat 32 (4 * dstW))
    (ha2 : fs.getR .x12 = BitVec.ofNat 32 (4 * srcW))
    (ha1 : fs.getR .x11 = BitVec.ofNat 32 (4 * (srcW + 8))) :
    let fs' := execFastBlock cid (blk ++ blk) envs fs
    let out8 := (List.range 8).map fun i => fs'.mem (BitVec.ofNat 10 (dstW + i))
    let in8  := (List.range 8).map fun i => fs.mem (BitVec.ofNat 10 (dstW + i))
    let y8   := (List.range 8).map fun i => fs.mem (BitVec.ofNat 10 (srcW + i))
    fastBlockReady cid ed25519_4core_scalar_s.imageBytes (blk ++ blk) envs fs ∧
    fs'.pc = BitVec.ofNat 32 nextOff ∧
    limbs32Val out8 + 2 ^ 256 * limbs32Val [fs'.getR .x5, fs'.getR .x6, fs'.getR .x7,
      fs'.getR .x26] =
      limbs32Val in8 + limbs32Val [fs.getR .x5, fs.getR .x6, fs.getR .x7, fs.getR .x26] +
      limbs32Val [fs.getR .x8, fs.getR .x9, fs.getR .x3, fs.getR .x4] * limbs32Val y8 ∧
    fs'.getR .x2 = fs.getR .x2 ∧ fs'.getR .x10 = BitVec.ofNat 32 (4 * (dstW + 8)) ∧
    fs'.f0 = fs.f0 ∧ fs'.f1 = fs.f1 ∧ fs'.f2 = fs.f2 ∧ fs'.f3 = fs.f3 ∧
    (∀ a : BitVec 10, a.toNat < dstW ∨ dstW + 8 ≤ a.toNat → fs'.mem a = fs.mem a) :=
  execFastBlock_macLoop2 cid blk 140 loopOff bodyEndOff nextOff bneImm p2Loop4Ops true dstW srcW
    envs fs hLenBlk hStr hOps hTail
    (fun s dW sW ha0' ha2' hdL hdH hsH hdj => execOpsPure_p2Loop4 s dW sW ha0' ha2' hdL hdH hsH hdj)
    hPcBack hPcExit hPc4 hPc8 hdstLo hdstHi hsrcHi hdisj hlen hpc ha0 ha2 ha1

/-- Generic 2-iteration `P1_STEP` loop (`scalarSP3LoopBlk`, 254 instrs). -/
private theorem execFastBlock_p1Loop2 (cid : CoreId) (envs : List BioCoreEnv) (fs : FastState)
    (hlen : envs.length = 254) (hpc : fs.pc = BitVec.ofNat 32 0x6fc)
    (ha0 : fs.getR .x10 = 0x00000f30#32)
    (ha2 : fs.getR .x12 = 0x00000f90#32)
    (ha1 : fs.getR .x11 = 0x00000fb0#32) :
    let fs' := execFastBlock cid (scalarSP3LoopBlk ++ scalarSP3LoopBlk) envs fs
    let out8 := (List.range 8).map fun i => fs'.mem (BitVec.ofNat 10 (972 + i))
    let y8   := (List.range 8).map fun i => fs.mem (BitVec.ofNat 10 (996 + i))
    fastBlockReady cid ed25519_4core_scalar_s.imageBytes (scalarSP3LoopBlk ++
      scalarSP3LoopBlk) envs fs ∧
    fs'.pc = BitVec.ofNat 32 0x8f8 ∧
    limbs32Val out8 + 2 ^ 256 * limbs32Val [fs'.getR .x5, fs'.getR .x6, fs'.getR .x7,
      fs'.getR .x26] =
      limbs32Val [fs.getR .x5, fs.getR .x6, fs.getR .x7, fs.getR .x26] +
      limbs32Val [fs.getR .x8, fs.getR .x9, fs.getR .x3, fs.getR .x4] * limbs32Val y8 ∧
    fs'.getR .x2 = fs.getR .x2 ∧ fs'.getR .x10 = 0x00000f50#32 ∧
    fs'.f0 = fs.f0 ∧ fs'.f1 = fs.f1 ∧ fs'.f2 = fs.f2 ∧ fs'.f3 = fs.f3 ∧
    (∀ a : BitVec 10, a.toNat < 972 ∨ 980 ≤ a.toNat → fs'.mem a = fs.mem a) := by
  have h := execFastBlock_macLoop2 cid scalarSP3LoopBlk 124 0x6fc 0x8ec 0x8f8 0xfffffe08#32
    p1Loop4Ops false 972 996 envs fs (by decide +kernel) scalarS_straight_cert.2.2.2.2.2.2.2.1
    scalarSP3Loop_ops_eq scalarS_ctrl_cert.2.2.2.2.1
    (fun s dW sW ha0' ha2' hdL hdH hsH hdj => by
      simpa only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add] using
        execOpsPure_p1Loop4 s dW sW ha0' ha2' hdL hdH hsH hdj)
    rfl rfl rfl rfl (by decide) (by decide) (by decide) (by decide) hlen hpc ha0 ha2 ha1
  simpa only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add] using h

/-! ## 2. Master Dynamic Block Theorem (`scalarSDynBlk_exec`) -/

/-- Exact lengths of all 19 sub-blocks of `scalarSDynBlk` (checked in 1 kernel pass, ~0.2s). -/
private def checkScalarSLens (t : WordTree) : Bool :=
  (decodeRangeTree t 0x000 2).length == 2 &&
  ((decodeRangeTree t 0x140 51).take 49).length == 49 &&
  ((decodeRangeTree t 0x140 51).drop 49).length == 2 &&
  (decodeRangeTree t 0x1a8 11).length == 11 &&
  (decodeRangeTree t 0x1c0 143).length == 143 &&
  (decodeRangeTree t 0x3fc 15).length == 15 &&
  (decodeRangeTree t 0x424 143).length == 143 &&
  (decodeRangeTree t 0x660 38).length == 38 &&
  (decodeRangeTree t 0x6d4 15).length == 15 &&
  (decodeRangeTree t 0x6fc 127).length == 127 &&
  (decodeRangeTree t 0x8f8 4).length == 4 &&
  (decodeRangeTree t 0x908 34).length == 34 &&
  (decodeRangeTree t 0x974 102).length == 102 &&
  (decodeRangeTree t 0xaac 195).length == 195 &&
  (decodeRangeTree t 0xdb4 50).length == 50 &&
  (decodeRangeTree t 0xe78 1).length == 1 &&
  (decodeRangeTree t 0xe7c 1).length == 1 &&
  (decodeRangeTree t 0x008 79).length == 79 &&
  ((decodeRangeTree t 0xe80 14).take 1).length == 1 &&
  ((decodeRangeTree t 0xe80 14).drop 1).length == 13

private theorem scalarS_lens_ok : checkScalarSLens scalarSTree = true := by decide +kernel

private def scalarSBlkA : List FastEntry :=
  scalarSEntryBlk ++ (scalarSInitBlk.take 49 ++ (scalarSInitBlk.drop 49 ++
  (scalarSP1aSetBlk ++ ((scalarSP1aLoopBlk ++ scalarSP1aLoopBlk) ++
  (scalarSP1bSetBlk ++ ((scalarSP1bLoopBlk ++ scalarSP1bLoopBlk) ++ scalarSP2Q1Blk))))))

private def scalarSBlkB : List FastEntry :=
  scalarSP3SetBlk ++ ((scalarSP3LoopBlk ++ scalarSP3LoopBlk) ++
  (scalarSP3StoreBlk ++ (scalarSQLoBlk ++ scalarSQHiBlk)))

private def scalarSBlkC : List FastEntry :=
  scalarSP4QLBlk ++ (scalarSP5SubBlk ++
  ((scalarSCall1Blk ++ scalarSCsubBlk) ++ ((scalarSCall2Blk ++ scalarSCsubBlk) ++
  (scalarSEpiBlk.take 1 ++ scalarSEpiBlk.drop 1))))

private theorem nat_add_mod_cancel (x z y m : Nat) (hm : 0 < m)
    (he : (x + y) % m = (z + y) % m) : x % m = z % m := by
  have h1 := Nat.mod_lt x hm
  have h2 := Nat.mod_lt z hm
  have h3 := Nat.mod_lt y hm
  rw [Nat.add_mod x y, Nat.add_mod z y] at he
  have hMod (a : Nat) (ha : a < m) : (a + y % m) % m =
    if a + y % m < m then a + y % m else a + y % m - m := by
    split
    · exact Nat.mod_eq_of_lt ‹_›
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
  rw [hMod _ h1, hMod _ h2] at he
  split at he <;> split at he <;> omega

private theorem list_range8_getD (l : List (BitVec 32)) (hl : l.length = 8) :
    ((List.range 8).map fun i => l.getD i 0#32) = l := by
  rcases l with _ |
    ⟨x0, _ | ⟨x1, _ | ⟨x2, _ | ⟨x3, _ | ⟨x4, _ | ⟨x5, _ | ⟨x6, _ | ⟨x7, _ | _⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    simp at hl
  rfl

private theorem scalarS_phase0_to_2 (cid : CoreId) (envs : List BioCoreEnv) (fs₀ : FastState)
    (r h a : List (BitVec 32)) (rTail hTail : List (BitVec 32))
    (hrL : r.length = 8) (hhL : h.length = 8) (haL : a.length = 8)
    (hBound : limbs32Val r + limbs32Val h * limbs32Val a < 2 ^ 508)
    (hlen : envs.length = 689) (hpc : fs₀.pc = 0#32)
    (hf0 : fs₀.f0.entries = r ++ rTail) (hf1 : fs₀.f1.entries = h ++ hTail)
    (hf2 : fs₀.f2.entries = a) :
    let fs7 := execFastBlock cid scalarSBlkA envs fs₀
    let T := limbs32Val r + limbs32Val h * limbs32Val a
    fastBlockReady cid ed25519_4core_scalar_s.imageBytes scalarSBlkA envs fs₀ ∧
    fs7.pc = BitVec.ofNat 32 0x6d4 ∧ fs7.getR .x2 = 0x00000ef0#32 ∧
    fs7.f0.entries = rTail ∧ fs7.f1.entries = hTail ∧ fs7.f2.entries = [] ∧ fs7.f3 = fs₀.f3 ∧
    fs7.mem (a10 1020) = (BitVec.ofNat 2 cid.val ++ (envs.getD 51 {}).clkCount) ∧
    (∀ addr : BitVec 10, addr.toNat < 956 → fs7.mem addr = fs₀.mem addr) ∧
    limbs32Val ((List.range 8).map fun i => fs7.mem (a10 (956 + i))) = T % 2 ^ 256 ∧
    limbs32Val ((List.range 8).map fun i => fs7.mem (a10 (996 + i))) = T / 2 ^ 252 := by
  have hLraw := scalarS_lens_ok
  simp only [checkScalarSLens, Bool.and_eq_true, beq_iff_eq] at hLraw
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hl0, hl1⟩, hl2⟩, hl3⟩, hl4⟩, hl5⟩, hl6⟩, hl7⟩, _⟩, _⟩,
    _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩ := hLraw
  obtain ⟨e0, r0, hr0Eq, hL0, hR0⟩ := hSlice_envs 2 687 envs hlen
  obtain ⟨e1, r1, hr1Eq, hL1, hR1⟩ := hSlice_envs 49 638 r0 hR0
  obtain ⟨e2, r2, hr2Eq, hL2, hR2⟩ := hSlice_envs 2 636 r1 hR1
  obtain ⟨e3, r3, hr3Eq, hL3, hR3⟩ := hSlice_envs 11 625 r2 hR2
  obtain ⟨e4, r4, hr4Eq, hL4, hR4⟩ := hSlice_envs 286 339 r3 hR3
  obtain ⟨e5, r5, hr5Eq, hL5, hR5⟩ := hSlice_envs 15 324 r4 hR4
  obtain ⟨e6, e7, hr6Eq, hL6, hL7⟩ := hSlice_envs 286 38 r5 hR5
  rcases he0 : e0 with _ | ⟨ev0a, _ | ⟨ev0b, _ | _⟩⟩ <;> simp [he0] at hL0
  rcases he2 : e2 with _ | ⟨evClk0, _ | ⟨evSwClk, _ | _⟩⟩ <;> simp [he2] at hL2
  have hClk0Eq : envs.getD 51 {} = evClk0 := by
    rw [hr0Eq, getD_append_right_env _ _ 51 (by simp [he0]), he0, List.length_cons,
      List.length_cons,
      List.length_nil, hr1Eq, getD_append_right_env _ _ 49 (by omega), hL1, hr2Eq, he2]
    rfl
  have hL0' : e0.length = scalarSEntryBlk.length := by
    rw [he0]
    exact hl0.symm
  have hL1' : e1.length = (scalarSInitBlk.take 49).length := hL1.trans hl1.symm
  have hL2' : e2.length = (scalarSInitBlk.drop 49).length := by
    rw [he2]
    exact hl2.symm
  have hL3' : e3.length = scalarSP1aSetBlk.length := hL3.trans hl3.symm
  have hL4' : e4.length = (scalarSP1aLoopBlk ++ scalarSP1aLoopBlk).length := by
    simp [hL4, List.length_append, scalarSP1aLoopBlk, hl4]
  have hL5' : e5.length = scalarSP1bSetBlk.length := hL5.trans hl5.symm
  have hL6' : e6.length = (scalarSP1bLoopBlk ++ scalarSP1bLoopBlk).length := by
    simp [hL6, List.length_append, scalarSP1bLoopBlk, hl6]
  have hL7' : e7.length = scalarSP2Q1Blk.length := hL7.trans hl7.symm
  dsimp only [scalarSBlkA]
  rw [hClk0Eq, hr0Eq, hr1Eq, hr2Eq, hr3Eq, hr4Eq, hr5Eq, hr6Eq,
    fastBlockReady_append cid _ _ _ _ _ fs₀ hL0', execFastBlock_append cid _ _ _ _ fs₀ hL0']
  obtain ⟨s0, hs0⟩ : ∃ x, x = execFastBlock cid scalarSEntryBlk e0 fs₀ := ⟨_, rfl⟩
  rw [← hs0]
  rw [fastBlockReady_append cid _ _ _ _ _ s0 hL1', execFastBlock_append cid _ _ _ _ s0 hL1']
  obtain ⟨s1, hs1⟩ : ∃ x, x = execFastBlock cid (scalarSInitBlk.take 49) e1 s0 := ⟨_, rfl⟩
  rw [← hs1]
  rw [fastBlockReady_append cid _ _ _ _ _ s1 hL2', execFastBlock_append cid _ _ _ _ s1 hL2']
  obtain ⟨s2, hs2⟩ : ∃ x, x = execFastBlock cid (scalarSInitBlk.drop 49) e2 s1 := ⟨_, rfl⟩
  rw [← hs2]
  rw [fastBlockReady_append cid _ _ _ _ _ s2 hL3', execFastBlock_append cid _ _ _ _ s2 hL3']
  obtain ⟨s3, hs3⟩ : ∃ x, x = execFastBlock cid scalarSP1aSetBlk e3 s2 := ⟨_, rfl⟩
  rw [← hs3]
  rw [fastBlockReady_append cid _ _ _ _ _ s3 hL4', execFastBlock_append cid _ _ _ _ s3 hL4']
  obtain ⟨s4, hs4⟩ : ∃ x, x = execFastBlock cid (scalarSP1aLoopBlk ++ scalarSP1aLoopBlk) e4 s3 :=
    ⟨_, rfl⟩
  rw [← hs4]
  rw [fastBlockReady_append cid _ _ _ _ _ s4 hL5', execFastBlock_append cid _ _ _ _ s4 hL5']
  obtain ⟨s5, hs5⟩ : ∃ x, x = execFastBlock cid scalarSP1bSetBlk e5 s4 := ⟨_, rfl⟩
  rw [← hs5]
  rw [fastBlockReady_append cid _ _ _ _ _ s5 hL6', execFastBlock_append cid _ _ _ _ s5 hL6']
  obtain ⟨s6, hs6⟩ : ∃ x, x = execFastBlock cid (scalarSP1bLoopBlk ++ scalarSP1bLoopBlk) e6 s5 :=
    ⟨_, rfl⟩
  rw [← hs6]
  have hS0 : fastBlockReady cid ed25519_4core_scalar_s.imageBytes scalarSEntryBlk e0 fs₀ ∧
      s0 = { fs₀.setR .x2 0x00001000#32 with pc := BitVec.ofNat 32 0x140 } := by
    rw [hs0, scalarS_ctrl_cert.1, he0]
    dsimp only [execFastBlock, execFastOp, fastBlockReady, fastOpReady]
    rw [hpc]
    exact ⟨⟨rfl, trivial, rfl, trivial, trivial⟩, rfl⟩
  have h0f : FifosEq s0 fs₀ := hS0.2.symm ▸ FifosEq.of_setR ..
  have h0_mem : s0.mem = fs₀.mem := hS0.2.symm ▸ mem_setR ..
  have ⟨hrInit, hInitSp, hInitF0, hInitF1, hInitF2, hInitF3, hInitR, hInitH, hInitA, hInitLo⟩ :=
    execOpsPure_initPure s0 (hS0.2.symm ▸ getR_setR_same _ .x2 _ (by decide)) r h a rTail hTail []
      hrL hhL haL (h0f.1.symm ▸ hf0) (h0f.2.1.symm ▸ hf1) (by rw [h0f.2.2.1, List.append_nil, hf2])
  have ⟨hS1R, hS1Eq⟩ := execStraightBlock_strip cid (scalarSInitBlk.take 49) e1 s0 0x140 0x1a2
    initPureOps scalarS_straight_cert.1 scalarS_ops_match_cert.1 hL1' (by rw [hS0.2]) hrInit
  obtain ⟨s1p, hs1p⟩ : ∃ x, x = execOpsPure initPureOps s0 := ⟨_, rfl⟩
  rw [← hs1p] at hInitSp hInitF0 hInitF1 hInitF2 hInitF3 hInitR hInitH hInitA hInitLo hS1Eq
  rw [← hs1] at hS1Eq
  have hS2 : fastBlockReady cid ed25519_4core_scalar_s.imageBytes (scalarSInitBlk.drop 49) e2 s1 ∧
      s2.pc = BitVec.ofNat 32 0x1a8 ∧ s2.getR .x2 = 0x00000ef0#32 ∧
      s2.f0.entries = rTail ∧ s2.f1.entries = hTail ∧ s2.f2.entries = [] ∧ s2.f3 = fs₀.f3 ∧
      s2.mem (a10 1020) = (BitVec.ofNat 2 cid.val ++ evClk0.clkCount) ∧
      (∀ addr : BitVec 10, addr ≠ a10 1020 → s2.mem addr = s1.mem addr) := by
    have hclk : execFastOp cid evClk0 (.readClk .x10) 2 s1 =
        { s1p.setR .x10 (BitVec.ofNat 2 cid.val ++ evClk0.clkCount) with
          pc := BitVec.ofNat 32 420 } := by
      rw [hS1Eq]
      dsimp only [execFastOp]
      cases s1p
      rfl
    obtain ⟨s1c, hs1c⟩ : ∃ x, x = s1p.setR .x10 (BitVec.ofNat 2 cid.val ++ evClk0.clkCount) :=
      ⟨_, rfl⟩
    have hs1c_sp : ({ s1c with pc := BitVec.ofNat 32 420 } : FastState).getR .x2 =
      0x00000ef0#32 := by
      rw [getR_with_pc, hs1c, getR_setR_ne _ .x10 .x2 _ (by decide), hInitSp]
    have hsw : execFastOp cid evSwClk (.sw .x10 .x2 256#32) 4
      { s1c with pc := BitVec.ofNat 32 420 } =
        { s1c.writeMem (a10 1020) (BitVec.ofNat 2 cid.val ++ evClk0.clkCount) with
          pc := BitVec.ofNat 32 0x1a8 } := by
      dsimp only [execFastOp]
      rw [hs1c_sp, getR_with_pc, hs1c, getR_setR_same _ .x10 _ (by decide),
        show (0x00000ef0#32 + 256#32).extractLsb' 2 10 = a10 1020 from rfl, ← hs1c]
      cases s1c
      rfl
    have hs2Eq : s2 = { s1c.writeMem (a10 1020) (BitVec.ofNat 2 cid.val ++ evClk0.clkCount) with
        pc := BitVec.ofNat 32 0x1a8 } := by
      rw [hs2, scalarS_ctrl_cert.2.1, he2]
      dsimp only [execFastBlock]
      rw [hclk, ← hs1c, hsw]
    refine ⟨by
        rw [scalarS_ctrl_cert.2.1, he2]
        dsimp only [fastBlockReady, fastOpReady]
        rw [hclk, ← hs1c, hs1c_sp]
        exact ⟨by rw [hS1Eq], trivial, rfl, by decide, trivial⟩,
      by rw [hs2Eq], by
        rw [hs2Eq, getR_with_pc, getR_writeMem, hs1c, getR_setR_ne _ .x10 .x2 _ (by decide),
          hInitSp],
      by rw [hs2Eq, f0_with_pc, f0_writeMem, hs1c, f0_setR, hInitF0],
      by rw [hs2Eq, f1_with_pc, f1_writeMem, hs1c, f1_setR, hInitF1],
      by rw [hs2Eq, f2_with_pc, f2_writeMem, hs1c, f2_setR, hInitF2],
      by rw [hs2Eq, f3_with_pc, f3_writeMem, hs1c, f3_setR, hInitF3, h0f.2.2.2],
      by
        rw [hs2Eq, mem_with_pc]
        exact mem_writeMem_same ..,
      fun addr hne => by
        rw [hs2Eq, mem_with_pc, mem_writeMem_ne _ _ _ _ hne, hs1c, mem_setR, hS1Eq]⟩
  have h2R : ∀ i < 8, s2.mem (a10 (956 + i)) = r.getD i 0#32 := fun i hi => by
    rw [hS2.2.2.2.2.2.2.2.2 _ (bv10_ne (by omega) (by decide) (by omega)), hS1Eq]
    exact hInitR i hi
  have h2H : ∀ i < 8, s2.mem (a10 (996 + i)) = h.getD i 0#32 := fun i hi => by
    rw [hS2.2.2.2.2.2.2.2.2 _ (bv10_ne (by omega) (by decide) (by omega)), hS1Eq]
    exact hInitH i hi
  have h2A : ∀ i < 8, s2.mem (a10 (1004 + i)) = a.getD i 0#32 := fun i hi => by
    rw [hS2.2.2.2.2.2.2.2.2 _ (bv10_ne (by omega) (by decide) (by omega)), hS1Eq]
    exact hInitA i hi
  have h2Lo : ∀ addr : BitVec 10, addr.toNat < 956 → s2.mem addr = fs₀.mem addr := fun addr ha => by
    rw [hS2.2.2.2.2.2.2.2.2 _ (fun he => by
        subst he
        simp [a10] at ha), hS1Eq, hInitLo addr ha, h0_mem]
  have ⟨hrP1aS, h3sp, h3x8, h3x9, h3x3, h3x4, h3x5, h3x6, h3x7, h3x26, h3x10, h3x12, h3x11,
    h3m, h3f0, h3f1, h3f2, h3f3⟩ := execOpsPure_p1aSet s2 hS2.2.2.1
  have ⟨hS3R, hS3Eq⟩ := execStraightBlock_strip cid scalarSP1aSetBlk e3 s2 0x1a8 0x1c0 p1aSetOps
    scalarS_straight_cert.2.1 scalarS_ops_match_cert.2.1 hL3' hS2.2.1 hrP1aS
  obtain ⟨s3p, hs3p⟩ : ∃ x, x = execOpsPure p1aSetOps s2 := ⟨_, rfl⟩
  rw [← hs3p] at h3sp h3x8 h3x9 h3x3 h3x4 h3x5 h3x6 h3x7 h3x26 h3x10 h3x12 h3x11 h3m h3f0 h3f1 h3f2
                 h3f3 hS3Eq
  rw [← hs3] at hS3Eq
  have hS3_R : ∀ r, s3.getR r = s3p.getR r := fun _ => hS3Eq ▸ rfl
  have hS3_m : s3.mem = s3p.mem := hS3Eq ▸ rfl
  have ⟨hS4R, h4pc, h4eq, h4sp, h4x10, h4f0, h4f1, h4f2, h4f3, h4m⟩ :=
    execFastBlock_p2Loop2 cid scalarSP1aLoopBlk 0x1c0 0x3f0 0x3fc 0xfffffdc8#32 956 1004 e4 s3
      (by simp [List.length_take, scalarSP1aLoopBlk, hl4]) scalarS_straight_cert.2.2.1
        scalarSP1aLoop_ops_eq
      scalarS_ctrl_cert.2.2.1 rfl rfl rfl rfl (by decide) (by decide) (by decide) (by decide) hL4
      (by rw [hS3Eq]) (hS3_R _ ▸ h3x10) (hS3_R _ ▸ h3x12) (hS3_R _ ▸ h3x11)
  rw [← hs4] at h4pc h4eq h4sp h4x10 h4f0 h4f1 h4f2 h4f3 h4m
  have ⟨hrP1bS, h5sp, h5x8, h5x9, h5x3, h5x4, h5x5, h5x6, h5x7, h5x26, h5x10, h5x12, h5x11,
    h5m4, h5m5, h5m6, h5m7, h5mo, h5f0, h5f1, h5f2, h5f3⟩ :=
    execOpsPure_p1bSet s4 (h4sp.trans (hS3_R _ ▸ h3sp)) h4x10
  have ⟨hS5R, hS5Eq⟩ := execStraightBlock_strip cid scalarSP1bSetBlk e5 s4 0x3fc 0x424 p1bSetOps
    scalarS_straight_cert.2.2.2.1 scalarS_ops_match_cert.2.2.1 hL5' h4pc hrP1bS
  obtain ⟨s5p, hs5p⟩ : ∃ x, x = execOpsPure p1bSetOps s4 := ⟨_, rfl⟩
  rw [← hs5p] at h5sp h5x8 h5x9 h5x3 h5x4 h5x5 h5x6 h5x7 h5x26 h5x10 h5x12 h5x11 h5m4 h5m5 h5m6
                 h5m7 h5mo h5f0 h5f1 h5f2 h5f3 hS5Eq
  rw [← hs5] at hS5Eq
  have hS5_R : ∀ r, s5.getR r = s5p.getR r := fun _ => hS5Eq ▸ rfl
  have hS5_m : s5.mem = s5p.mem := hS5Eq ▸ rfl
  have ⟨hS6R, h6pc, h6eq, h6sp, _, h6f0, h6f1, h6f2, h6f3, h6m⟩ :=
    execFastBlock_p2Loop2 cid scalarSP1bLoopBlk 0x424 0x654 0x660 0xfffffdc8#32 960 1004 e6 s5
      (by simp [List.length_take, scalarSP1bLoopBlk, hl6]) scalarS_straight_cert.2.2.2.2.1
        scalarSP1bLoop_ops_eq
      scalarS_ctrl_cert.2.2.2.1 rfl rfl rfl rfl (by decide) (by decide) (by decide) (by decide) hL6
      (by rw [hS5Eq]) (hS5_R _ ▸ h5x10) (hS5_R _ ▸ h5x12) (hS5_R _ ▸ h5x11)
  rw [← hs6] at h6pc h6eq h6sp h6f0 h6f1 h6f2 h6f3 h6m
  have hT_eq : limbs32Val ((List.range 12).map (fun i => s6.mem (a10 (956 + i))) ++
      [s6.getR .x5, s6.getR .x6, s6.getR .x7, s6.getR .x26]) =
      limbs32Val r + limbs32Val h * limbs32Val a := by
    have h4in : ((List.range 8).map fun i => s3.mem (a10 (956 + i))) = r := by
      rw [← list_range8_getD r hrL]
      exact List.map_congr_left fun i hi => by
        rw [hS3_m, h3m]
        exact h2R i (List.mem_range.mp hi)
    have h4y : ((List.range 8).map fun i => s3.mem (a10 (1004 + i))) = a := by
      rw [← list_range8_getD a haL]
      exact List.map_congr_left fun i hi => by
        rw [hS3_m, h3m]
        exact h2A i (List.mem_range.mp hi)
    have h5y : ((List.range 8).map fun i => s5.mem (a10 (1004 + i))) = a := by
      rw [← list_range8_getD a haL]
      exact List.map_congr_left fun i hi => by
        rw [List.mem_range] at hi
        rw [hS5_m, h5mo _ (Or.inr (by
            simp only [a10, BitVec.toNat_ofNat]
            omega)),
          h4m _ (Or.inr (by
              simp only [a10, BitVec.toNat_ofNat]
              omega)), hS3_m, h3m]
        exact h2A i hi
    have hHsplit : limbs32Val h =
        limbs32Val [h.getD 0 0#32, h.getD 1 0#32, h.getD 2 0#32, h.getD 3 0#32] +
        2 ^ 128 * limbs32Val [h.getD 4 0#32, h.getD 5 0#32, h.getD 6 0#32, h.getD 7 0#32] := by
      rcases h with _ |
        ⟨x0, _ | ⟨x1, _ | ⟨x2, _ | ⟨x3, _ | ⟨x4, _ | ⟨x5, _ | ⟨x6, _ | ⟨x7, _ | _⟩⟩⟩⟩⟩⟩⟩⟩ <;>
        simp at hhL
      exact limbs32Val_append [x0, x1, x2, x3] [x4, x5, x6, x7]
    have hz4 : limbs32Val [0#32, 0#32, 0#32, 0#32] = 0 := by decide
    have h3H : [s3.getR .x8, s3.getR .x9, s3.getR .x3, s3.getR .x4] =
        [h.getD 0 0#32, h.getD 1 0#32, h.getD 2 0#32, h.getD 3 0#32] := by
      simp only [hS3_R, h3x8, h3x9, h3x3, h3x4, h2H 0 (by decide), h2H 1 (by decide),
        h2H 2 (by decide), h2H 3 (by decide)]
    have h5H : [s5.getR .x8, s5.getR .x9, s5.getR .x3, s5.getR .x4] =
        [h.getD 4 0#32, h.getD 5 0#32, h.getD 6 0#32, h.getD 7 0#32] := by
      simp only [hS5_R, h5x8, h5x9, h5x3, h5x4, h4m (a10 1000) (by decide),
        h4m (a10 1001) (by decide),
        h4m (a10 1002) (by decide), h4m (a10 1003) (by decide), hS3_m, h3m,
        h2H 4 (by decide), h2H 5 (by decide), h2H 6 (by decide), h2H 7 (by decide)]
    rw [h4in, h4y,
      show [s3.getR .x5, s3.getR .x6, s3.getR .x7, s3.getR .x26] = [0#32, 0#32, 0#32, 0#32] by
        simp only [hS3_R, h3x5, h3x6, h3x7, h3x26], hz4, Nat.add_zero, h3H] at h4eq
    rw [h5y,
      show [s5.getR .x5, s5.getR .x6, s5.getR .x7, s5.getR .x26] = [0#32, 0#32, 0#32, 0#32] by
        simp only [hS5_R, h5x5, h5x6, h5x7, h5x26], hz4, Nat.add_zero, h5H] at h6eq
    have h5_03 : (List.range 4).map (fun i => s6.mem (a10 (956 + i))) =
        (List.range 4).map (fun i => s4.mem (a10 (956 + i))) :=
      List.map_congr_left fun i hi => by
        rw [List.mem_range] at hi
        rw [h6m _ (Or.inl (by
            simp only [a10, BitVec.toNat_ofNat]
            omega)),
          hS5_m, h5mo _ (Or.inl (by
              simp only [a10, BitVec.toNat_ofNat]
              omega))]
    have h5_411 : (List.range 8).map (fun i => s5.mem (a10 (960 + i))) =
        ((List.range 4).map fun i => s4.mem (a10 (960 + i))) ++
        [s4.getR .x5, s4.getR .x6, s4.getR .x7, s4.getR .x26] := by
      dsimp only [List.range, List.range.loop, List.map, Nat.reduceAdd, List.cons_append,
        List.nil_append]
      rw [hS5_m, h5mo (a10 960) (by decide), h5mo (a10 961) (by decide), h5mo (a10 962) (by decide),
        h5mo (a10 963) (by decide), h5m4, h5m5, h5m6, h5m7]
    have h4split : limbs32Val ((List.range 8).map fun i => s4.mem (a10 (956 + i))) =
        limbs32Val ((List.range 4).map fun i => s4.mem (a10 (956 + i))) +
        2 ^ 128 * limbs32Val ((List.range 4).map fun i => s4.mem (a10 (960 + i))) := by
      rw [show (List.range 8).map (fun i => s4.mem (a10 (956 + i))) =
        ((List.range 4).map fun i => s4.mem (a10 (956 + i))) ++
          ((List.range 4).map fun i => s4.mem (a10 (960 + i))) from rfl]
      simpa only [List.length_map, List.length_range] using
        limbs32Val_append ((List.range 4).map fun i => s4.mem (a10 (956 + i)))
          ((List.range 4).map fun i => s4.mem (a10 (960 + i)))
    have h6split : limbs32Val ((List.range 12).map (fun i => s6.mem (a10 (956 + i))) ++
        [s6.getR .x5, s6.getR .x6, s6.getR .x7, s6.getR .x26]) =
        limbs32Val ((List.range 4).map fun i => s6.mem (a10 (956 + i))) +
        2 ^ 128 * (limbs32Val ((List.range 8).map fun i => s6.mem (a10 (960 + i))) +
          2 ^ 256 * limbs32Val [s6.getR .x5, s6.getR .x6, s6.getR .x7, s6.getR .x26]) := by
      have h1 := limbs32Val_append ((List.range 4).map fun i => s6.mem (a10 (956 + i)))
        (((List.range 8).map fun i => s6.mem (a10 (960 + i))) ++ [s6.getR .x5, s6.getR .x6,
          s6.getR .x7, s6.getR .x26])
      have h2 := limbs32Val_append ((List.range 8).map fun i => s6.mem (a10 (960 + i)))
        [s6.getR .x5, s6.getR .x6, s6.getR .x7, s6.getR .x26]
      simp only [List.length_map, List.length_range] at h1 h2
      rw [← h2]
      exact h1
    rw [h6split, h5_03, h6eq, h5_411, limbs32Val_append, List.length_map, List.length_range]
    rw [h4split] at h4eq
    rw [hHsplit]
    have h256 : 2 ^ 128 * 2 ^ 128 = 2 ^ 256 := by decide
    grind
  have ⟨hrQ1, hQ1eq, h7sp, h7f0, h7f1, h7f2, h7f3, h7m⟩ :=
    execOpsPure_p2Q1 s6 (h6sp.trans (hS5_R _ ▸ h5sp)) (hT_eq.symm ▸ hBound)
  have ⟨hS7R, hS7Eq⟩ := execStraightBlock_strip cid scalarSP2Q1Blk e7 s6 0x660 0x6d4 p2Q1Ops
    scalarS_straight_cert.2.2.2.2.2.1 scalarS_ops_match_cert.2.2.2.1 hL7' h6pc hrQ1
  obtain ⟨s7p, hs7p⟩ : ∃ x, x = execOpsPure p2Q1Ops s6 := ⟨_, rfl⟩
  rw [← hs7p] at hQ1eq h7sp h7f0 h7f1 h7f2 h7f3 h7m hS7Eq
  rw [hS7Eq]
  refine ⟨⟨hS0.1, hS1R, hS2.1, hS3R, hS4R, hS5R, hS6R, hS7R⟩, rfl, h7sp,
    by
      rw [h7f0, h6f0, hS5Eq, h5f0, h4f0, hS3Eq, h3f0]
      exact hS2.2.2.2.1,
    by
      rw [h7f1, h6f1, hS5Eq, h5f1, h4f1, hS3Eq, h3f1]
      exact hS2.2.2.2.2.1,
    by
      rw [h7f2, h6f2, hS5Eq, h5f2, h4f2, hS3Eq, h3f2]
      exact hS2.2.2.2.2.2.1,
    by
      rw [h7f3, h6f3, hS5Eq, h5f3, h4f3, hS3Eq, h3f3]
      exact hS2.2.2.2.2.2.2.1,
    by
      rw [h7m _ (by decide), h6m _ (by decide), hS5_m, h5mo _ (by decide), h4m _ (by decide),
        hS3_m, h3m]
      exact hS2.2.2.2.2.2.2.2.1,
    fun addr ha => by
      rw [h7m addr (Or.inl (by omega)), h6m addr (Or.inl (by omega)), hS5_m,
        h5mo addr (Or.inl (by omega)), h4m addr (Or.inl (by omega)), hS3_m, h3m]
      exact h2Lo addr ha,
    ?_, by rw [hQ1eq, hT_eq]⟩
  have hEq6 : (List.range 8).map (fun i => s7p.mem (a10 (956 + i))) =
      (List.range 8).map (fun i => s6.mem (a10 (956 + i))) :=
    List.map_congr_left fun i hi => h7m _ (Or.inl (by
        rw [List.mem_range] at hi
        simp only [a10, BitVec.toNat_ofNat]
        omega))
  rw [hEq6]
  have hsp := limbs32Val_append ((List.range 8).map fun i => s6.mem (a10 (956 + i)))
    (((List.range 4).map fun i => s6.mem (a10 (964 + i))) ++ [s6.getR .x5, s6.getR .x6,
      s6.getR .x7, s6.getR .x26])
  have hlt := limbs32Val_lt ((List.range 8).map fun i => s6.mem (a10 (956 + i)))
  simp only [List.length_map, List.length_range] at hsp hlt
  rw [show limbs32Val r + limbs32Val h * limbs32Val a =
      limbs32Val ((List.range 8).map fun i => s6.mem (a10 (956 + i))) +
      2 ^ 256 * limbs32Val (((List.range 4).map fun i => s6.mem (a10 (964 + i))) ++
        [s6.getR .x5, s6.getR .x6, s6.getR .x7, s6.getR .x26]) from hT_eq.symm.trans hsp,
    Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]

private theorem scalarS_phase3 (cid : CoreId) (envs : List BioCoreEnv) (s7 : FastState) (q1 : Nat)
    (hlen : envs.length = 409) (hpc : s7.pc = BitVec.ofNat 32 0x6d4)
    (hsp : s7.getR .x2 = 0x00000ef0#32)
    (hMu : ∀ i < 8, s7.mem (BitVec.ofNat 10 (945 + i)) = scalarSConstMuWords.getD i 0#32)
    (hQ1 : limbs32Val ((List.range 8).map fun i => s7.mem (BitVec.ofNat 10 (996 + i))) = q1) :
    let s12 := execFastBlock cid scalarSBlkB envs s7
    fastBlockReady cid ed25519_4core_scalar_s.imageBytes scalarSBlkB envs s7 ∧
    s12.pc = BitVec.ofNat 32 0xaac ∧ s12.getR .x2 = 0x00000ef0#32 ∧
    s12.f0 = s7.f0 ∧ s12.f1 = s7.f1 ∧ s12.f2 = s7.f2 ∧ s12.f3 = s7.f3 ∧
    (∀ addr : BitVec 10, addr.toNat < 972 ∨ 1012 ≤ addr.toNat → s12.mem addr = s7.mem addr) ∧
    limbs32Val ((List.range 8).map fun i => s12.mem (BitVec.ofNat 10 (1004 + i))) =
      (q1 * edMu508) / 2 ^ 256 := by
  have hLraw := scalarS_lens_ok
  simp only [checkScalarSLens, Bool.and_eq_true, beq_iff_eq] at hLraw
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, hl8⟩, hl9⟩,
    hl10⟩, hl11⟩, hl12⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩ := hLraw
  obtain ⟨e8, r8, hr8Eq, hL8, hR8⟩ := hSlice_envs 15 394 envs hlen
  obtain ⟨e9, r9, hr9Eq, hL9, hR9⟩ := hSlice_envs 254 140 r8 hR8
  obtain ⟨e10, r10, hr10Eq, hL10, hR10⟩ := hSlice_envs 4 136 r9 hR9
  obtain ⟨e11, e12, hr11Eq, hL11, hL12⟩ := hSlice_envs 34 102 r10 hR10
  have hL8' : e8.length = scalarSP3SetBlk.length := hL8.trans hl8.symm
  have hL9' : e9.length = (scalarSP3LoopBlk ++ scalarSP3LoopBlk).length := by
    simp [hL9, List.length_append, scalarSP3LoopBlk, hl9]
  have hL10' : e10.length = scalarSP3StoreBlk.length := hL10.trans hl10.symm
  have hL11' : e11.length = scalarSQLoBlk.length := hL11.trans hl11.symm
  have hL12' : e12.length = scalarSQHiBlk.length := hL12.trans hl12.symm
  dsimp only [scalarSBlkB]
  rw [hr8Eq, hr9Eq, hr10Eq, hr11Eq,
    fastBlockReady_append cid _ _ _ _ _ s7 hL8', execFastBlock_append cid _ _ _ _ s7 hL8']
  obtain ⟨s8, hs8⟩ : ∃ x, x = execFastBlock cid scalarSP3SetBlk e8 s7 := ⟨_, rfl⟩
  rw [← hs8]
  rw [fastBlockReady_append cid _ _ _ _ _ s8 hL9', execFastBlock_append cid _ _ _ _ s8 hL9']
  obtain ⟨s9, hs9⟩ : ∃ x, x = execFastBlock cid (scalarSP3LoopBlk ++ scalarSP3LoopBlk) e9 s8 :=
    ⟨_, rfl⟩
  rw [← hs9]
  rw [fastBlockReady_append cid _ _ _ _ _ s9 hL10', execFastBlock_append cid _ _ _ _ s9 hL10']
  obtain ⟨s10, hs10⟩ : ∃ x, x = execFastBlock cid scalarSP3StoreBlk e10 s9 := ⟨_, rfl⟩
  rw [← hs10]
  rw [fastBlockReady_append cid _ _ _ _ _ s10 hL11', execFastBlock_append cid _ _ _ _ s10 hL11']
  obtain ⟨s11, hs11⟩ : ∃ x, x = execFastBlock cid scalarSQLoBlk e11 s10 := ⟨_, rfl⟩
  rw [← hs11]
  have ⟨hrP3S, h8sp, h8x8, h8x9, h8x3, h8x4, h8x5, h8x6, h8x7, h8x26, h8x10, h8x12, h8x11,
    h8m, h8f0, h8f1, h8f2, h8f3⟩ := execOpsPure_p3Set s7 hsp
  have ⟨hS8R, hS8Eq⟩ := execStraightBlock_strip cid scalarSP3SetBlk e8 s7 0x6d4 0x6fc p3SetOps
    scalarS_straight_cert.2.2.2.2.2.2.1 scalarS_ops_match_cert.2.2.2.2.1 hL8' hpc hrP3S
  obtain ⟨s8p, hs8p⟩ : ∃ x, x = execOpsPure p3SetOps s7 := ⟨_, rfl⟩
  rw [← hs8p] at h8sp h8x8 h8x9 h8x3 h8x4 h8x5 h8x6 h8x7 h8x26 h8x10 h8x12 h8x11 h8m h8f0 h8f1 h8f2
                 h8f3 hS8Eq
  rw [← hs8] at hS8Eq
  have hS8_R : ∀ r, s8.getR r = s8p.getR r := fun _ => hS8Eq ▸ rfl
  have hS8_m : s8.mem = s8p.mem := hS8Eq ▸ rfl
  have ⟨hS9R, h9pc, h9eq, h9sp, h9x10, h9f0, h9f1, h9f2, h9f3, h9m⟩ :=
    execFastBlock_p1Loop2 cid e9 s8 hL9 (by rw [hS8Eq]) (hS8_R _ ▸ h8x10) (hS8_R _ ▸ h8x12)
      (hS8_R _ ▸ h8x11)
  rw [← hs9] at h9pc h9eq h9sp h9x10 h9f0 h9f1 h9f2 h9f3 h9m
  have ⟨hrP3St, h10k, h10m0, h10m1, h10m2, h10m3, h10mo, h10f0, h10f1, h10f2, h10f3⟩ :=
    execOpsPure_p3Store s9 h9x10
  have ⟨hS10R, hS10Eq⟩ :=
    execStraightBlock_strip cid scalarSP3StoreBlk e10 s9 0x8f8 0x908 p3StoreOps
    scalarS_straight_cert.2.2.2.2.2.2.2.2.1 scalarS_ops_match_cert.2.2.2.2.2.1 hL10' h9pc hrP3St
  obtain ⟨s10p, hs10p⟩ : ∃ x, x = execOpsPure p3StoreOps s9 := ⟨_, rfl⟩
  rw [← hs10p] at h10k h10m0 h10m1 h10m2 h10m3 h10mo h10f0 h10f1 h10f2 h10f3 hS10Eq
  rw [← hs10] at hS10Eq
  have hS10_R : ∀ r, s10.getR r = s10p.getR r := fun _ => hS10Eq ▸ rfl
  have hS10_m : s10.mem = s10p.mem := hS10Eq ▸ rfl
  have hM_eq : limbs32Val ((List.range 12).map fun i => s10.mem (a10 (972 + i))) =
      edMu508Lo * limbs32Val ((List.range 8).map fun i => s10.mem (a10 (996 + i))) := by
    have hMuVal : limbs32Val [scalarSConstMuWords.getD 0 0#32, scalarSConstMuWords.getD 1 0#32,
        scalarSConstMuWords.getD 2 0#32, scalarSConstMuWords.getD 3 0#32] = edMu508Lo := by
      dsimp only [edMu508Lo]
      decide +kernel
    rw [show [s8.getR .x5, s8.getR .x6, s8.getR .x7, s8.getR .x26] = [0#32, 0#32, 0#32, 0#32] by
        simp only [hS8_R, h8x5, h8x6, h8x7, h8x26], show limbs32Val [0#32, 0#32, 0#32, 0#32] = 0 by
          decide,
      Nat.zero_add, show [s8.getR .x8, s8.getR .x9, s8.getR .x3, s8.getR .x4] =
        [scalarSConstMuWords.getD 0 0#32, scalarSConstMuWords.getD 1 0#32,
         scalarSConstMuWords.getD 2 0#32, scalarSConstMuWords.getD 3 0#32] by
        simp only [hS8_R, h8x8, h8x9, h8x3, h8x4, hMu 0 (by decide), hMu 1 (by decide),
          hMu 2 (by decide), hMu 3 (by decide)], hMuVal] at h9eq
    have hq10 : (List.range 8).map (fun i => s10.mem (a10 (996 + i))) =
        (List.range 8).map (fun i => s8.mem (a10 (996 + i))) :=
      List.map_congr_left fun i hi => by
        rw [List.mem_range] at hi
        rw [hS10_m, h10mo _ (Or.inr (by
            simp only [a10, BitVec.toNat_ofNat]
            omega)),
          h9m _ (Or.inr (by
              simp only [a10, BitVec.toNat_ofNat]
              omega))]
    have hlo : (List.range 8).map (fun i => s10.mem (a10 (972 + i))) =
        (List.range 8).map (fun i => s9.mem (a10 (972 + i))) :=
      List.map_congr_left fun i hi => by
        rw [List.mem_range] at hi
        rw [hS10_m, h10mo _ (Or.inl (by
            simp only [a10, BitVec.toNat_ofNat]
            omega))]
    have h := limbs32Val_append ((List.range 8).map fun i => s10.mem (a10 (972 + i)))
      [s10.mem (a10 980), s10.mem (a10 981), s10.mem (a10 982), s10.mem (a10 983)]
    simp only [List.length_map, List.length_range] at h
    rw [show (List.range 12).map (fun i => s10.mem (a10 (972 + i))) =
      ((List.range 8).map fun i => s10.mem (a10 (972 + i))) ++
        [s10.mem (a10 980), s10.mem (a10 981), s10.mem (a10 982), s10.mem (a10 983)] from rfl,
      h, hlo, show [s10.mem (a10 980), s10.mem (a10 981), s10.mem (a10 982), s10.mem (a10 983)] =
        [s9.getR .x5, s9.getR .x6, s9.getR .x7, s9.getR .x26] by
          simp only [hS10_m, h10m0, h10m1, h10m2, h10m3],
      hq10, h9eq]
  have ⟨hrQLo, hbLo, ⟨rem, hremLt, hremEq⟩, h11a4, h11sp, h11m, h11f0, h11f1, h11f2, h11f3⟩ :=
    execOpsPure_qLo s10 (by
        rw [hS10_R, h10k .x2, h9sp, hS8_R]
        exact h8sp)
  have ⟨hS11R, hS11Eq⟩ := execStraightBlock_strip cid scalarSQLoBlk e11 s10 0x908 0x974 qLoOps
    scalarS_straight_cert.2.2.2.2.2.2.2.2.2.1 scalarS_ops_match_cert.2.2.2.2.2.2.1 hL11'
      (by rw [hS10Eq]) hrQLo
  obtain ⟨s11p, hs11p⟩ : ∃ x, x = execOpsPure qLoOps s10 := ⟨_, rfl⟩
  rw [← hs11p] at hbLo hremEq h11a4 h11sp h11m h11f0 h11f1 h11f2 h11f3 hS11Eq
  rw [← hs11] at hS11Eq
  have hS11_R : ∀ r, s11.getR r = s11p.getR r := fun _ => hS11Eq ▸ rfl
  have hS11_m : s11.mem = s11p.mem := hS11Eq ▸ rfl
  have ⟨hrQHi, hQeq, h12sp, h12f0, h12f1, h12f2, h12f3, h12m⟩ :=
    execOpsPure_qHi s11 (hS11_R _ ▸ h11sp) (hS11_R _ ▸ hbLo) (by
        rw [hS11_R, hS11_m, h11m]
        exact h11a4)
      rem hremLt (by
          rw [hS11_R, hS11_m, h11m]
          exact hremEq) (by
              rw [hS11_m, h11m]
              exact hM_eq)
  have ⟨hS12R, hS12Eq⟩ := execStraightBlock_strip cid scalarSQHiBlk e12 s11 0x974 0xaac qHiOps
    scalarS_straight_cert.2.2.2.2.2.2.2.2.2.2.1 scalarS_ops_match_cert.2.2.2.2.2.2.2.1 hL12'
      (by rw [hS11Eq]) hrQHi
  obtain ⟨s12p, hs12p⟩ : ∃ x, x = execOpsPure qHiOps s11 := ⟨_, rfl⟩
  rw [← hs12p] at hQeq h12sp h12f0 h12f1 h12f2 h12f3 h12m hS12Eq
  rw [hS12Eq]
  have hq1_11 : (List.range 8).map (fun i => s11.mem (a10 (996 + i))) =
      (List.range 8).map (fun i => s7.mem (a10 (996 + i))) :=
    List.map_congr_left fun i hi => by
      rw [List.mem_range] at hi
      rw [hS11_m, h11m, hS10_m, h10mo _ (Or.inr (by
          simp only [a10, BitVec.toNat_ofNat]
          omega)),
        h9m _ (Or.inr (by
            simp only [a10, BitVec.toNat_ofNat]
            omega)), hS8_m, h8m]
  refine ⟨by with_reducible exact ⟨hS8R, hS9R, hS10R, hS11R, hS12R⟩, rfl, h12sp,
    by rw [h12f0, hS11Eq, h11f0, hS10Eq, h10f0, h9f0, hS8Eq, h8f0],
    by rw [h12f1, hS11Eq, h11f1, hS10Eq, h10f1, h9f1, hS8Eq, h8f1],
    by rw [h12f2, hS11Eq, h11f2, hS10Eq, h10f2, h9f2, hS8Eq, h8f2],
    by rw [h12f3, hS11Eq, h11f3, hS10Eq, h10f3, h9f3, hS8Eq, h8f3],
    fun addr ha => by
      rw [h12m addr (by omega), hS11_m, h11m, hS10_m, h10mo addr (by omega), h9m addr (by omega),
        hS8_m, h8m],
    by rw [hQeq, hq1_11, hQ1]⟩

private theorem scalarS_phase4_to_6 (cid : CoreId) (envs : List BioCoreEnv) (s12 : FastState)
    (T : Nat) (rTail hTail : List (BitVec 32)) (clk0 : BitVec 30)
    (hBound : T < 2 ^ 508) (hlen : envs.length = 419)
    (hpc : s12.pc = BitVec.ofNat 32 0xaac) (hsp : s12.getR .x2 = 0x00000ef0#32)
    (hf0 : s12.f0.entries = rTail) (hf1 : s12.f1.entries = hTail)
    (hf2 : s12.f2.entries = []) (hf3 : s12.f3.entries.length ≤ 8)
    (hClk0 : s12.mem (BitVec.ofNat 10 1020) = (BitVec.ofNat 2 cid.val ++ clk0))
    (hL : ∀ i < 8, s12.mem (BitVec.ofNat 10 (937 + i)) = scalarSConstLWords.getD i 0#32)
    (hTlo : limbs32Val ((List.range 8).map fun i =>
      s12.mem (BitVec.ofNat 10 (956 + i))) = T % 2 ^ 256)
    (hqVal : limbs32Val ((List.range 8).map fun i => s12.mem (BitVec.ofNat 10 (1004 + i))) =
      ((T / 2 ^ 252) * edMu508) / 2 ^ 256) :
    let fs' := execFastBlock cid scalarSBlkC envs s12
    fastBlockReady cid ed25519_4core_scalar_s.imageBytes scalarSBlkC envs s12 ∧
    fs'.pc = 0x00000ea0#32 ∧ fs'.f0.entries = rTail ∧ fs'.f1.entries = hTail ∧
    fs'.f2.entries.length = 8 ∧ limbs32Val fs'.f2.entries = T % edL ∧
    fs'.f3.entries = s12.f3.entries ++
      [(0#2 : BitVec 2) ++ ((envs.getD 405 {}).clkCount - clk0)] := by
  have hLraw := scalarS_lens_ok
  simp only [checkScalarSLens, Bool.and_eq_true, beq_iff_eq] at hLraw
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩,
    _⟩, _⟩, _⟩, hl13⟩, hl14⟩, hlc1⟩, hlc2⟩, hlcsub⟩, hl17⟩, hl18⟩ := hLraw
  obtain ⟨e13, r13, hr13Eq, hL13, hR13⟩ := hSlice_envs 195 224 envs hlen
  obtain ⟨e14, r14, hr14Eq, hL14, hR14⟩ := hSlice_envs 50 174 r13 hR13
  obtain ⟨e15, r15, hr15Eq, hL15, hR15⟩ := hSlice_envs 80 94 r14 hR14
  obtain ⟨e16, r16, hr16Eq, hL16, hR16⟩ := hSlice_envs 80 14 r15 hR15
  obtain ⟨e17, e18, hr17Eq, hL17, hL18⟩ := hSlice_envs 1 13 r16 hR16
  rcases he17 : e17 with _ | ⟨evClk1, _ | _⟩ <;> simp [he17] at hL17
  have hClk1Eq : envs.getD 405 {} = evClk1 := by
    rw [hr13Eq, getD_append_right_env _ _ _ (by omega), hL13, hr14Eq,
      getD_append_right_env _ _ _ (by omega), hL14, hr15Eq, getD_append_right_env _ _ _ (by omega),
      hL15, hr16Eq, getD_append_right_env _ _ _ (by omega), hL16, hr17Eq, he17]
    rfl
  have hL13' : e13.length = scalarSP4QLBlk.length := hL13.trans hl13.symm
  have hL14' : e14.length = scalarSP5SubBlk.length := hL14.trans hl14.symm
  have hL15' : e15.length = (scalarSCall1Blk ++ scalarSCsubBlk).length := by
    simp [hL15, List.length_append, scalarSCall1Blk, scalarSCsubBlk, hlc1, hlcsub]
  have hL16' : e16.length = (scalarSCall2Blk ++ scalarSCsubBlk).length := by
    simp [hL16, List.length_append, scalarSCall2Blk, scalarSCsubBlk, hlc2, hlcsub]
  have hL17' : [evClk1].length = (scalarSEpiBlk.take 1).length := by simp [scalarSEpiBlk, hl17]
  have hL18' : e18.length = (scalarSEpiBlk.drop 1).length := hL18.trans hl18.symm
  dsimp only [scalarSBlkC]
  rw [hClk1Eq, hr13Eq, hr14Eq, hr15Eq, hr16Eq, hr17Eq, he17,
    fastBlockReady_append cid _ _ _ _ _ s12 hL13', execFastBlock_append cid _ _ _ _ s12 hL13']
  obtain ⟨s13, hs13⟩ : ∃ x, x = execFastBlock cid scalarSP4QLBlk e13 s12 := ⟨_, rfl⟩
  rw [← hs13]
  rw [fastBlockReady_append cid _ _ _ _ _ s13 hL14', execFastBlock_append cid _ _ _ _ s13 hL14']
  obtain ⟨s14, hs14⟩ : ∃ x, x = execFastBlock cid scalarSP5SubBlk e14 s13 := ⟨_, rfl⟩
  rw [← hs14]
  rw [fastBlockReady_append cid _ _ _ _ _ s14 hL15', execFastBlock_append cid _ _ _ _ s14 hL15']
  obtain ⟨s15, hs15⟩ : ∃ x, x = execFastBlock cid (scalarSCall1Blk ++ scalarSCsubBlk) e15 s14 :=
    ⟨_, rfl⟩
  rw [← hs15]
  rw [fastBlockReady_append cid _ _ _ _ _ s15 hL16', execFastBlock_append cid _ _ _ _ s15 hL16']
  obtain ⟨s16, hs16⟩ : ∃ x, x = execFastBlock cid (scalarSCall2Blk ++ scalarSCsubBlk) e16 s15 :=
    ⟨_, rfl⟩
  rw [← hs16]
  rw [fastBlockReady_append cid _ _ _ _ _ s16 hL17', execFastBlock_append cid _ _ _ _ s16 hL17']
  obtain ⟨s17, hs17⟩ : ∃ x, x = execFastBlock cid (scalarSEpiBlk.take 1) [evClk1] s16 := ⟨_, rfl⟩
  rw [← hs17]
  have ⟨hrP4, hP4eq, h13sp, h13a2, h13f0, h13f1, h13f2, h13f3, h13m⟩ := execOpsPure_p4QL s12 hsp hL
  have ⟨hS13R, hS13Eq⟩ := execStraightBlock_strip cid scalarSP4QLBlk e13 s12 0xaac 0xdb4 p4QLOps
    scalarS_straight_cert.2.2.2.2.2.2.2.2.2.2.2.1 scalarS_ops_match_cert.2.2.2.2.2.2.2.2.1 hL13'
      hpc hrP4
  obtain ⟨s13p, hs13p⟩ : ∃ x, x = execOpsPure p4QLOps s12 := ⟨_, rfl⟩
  rw [← hs13p] at hP4eq h13sp h13a2 h13f0 h13f1 h13f2 h13f3 h13m hS13Eq
  rw [← hs13] at hS13Eq
  have hS13_R : ∀ r, s13.getR r = s13p.getR r := fun _ => hS13Eq ▸ rfl
  have hS13_m : s13.mem = s13p.mem := hS13Eq ▸ rfl
  have ⟨hrP5, ⟨bSub, hP5eq⟩, h14sp, h14a1, h14a2, h14m, h14f0, h14f1, h14f2, h14f3⟩ :=
    execOpsPure_p5Sub s13 (hS13_R _ ▸ h13sp)
  have ⟨hS14R, hS14Eq⟩ := execStraightBlock_strip cid scalarSP5SubBlk e14 s13 0xdb4 0xe78 p5SubOps
    scalarS_straight_cert.2.2.2.2.2.2.2.2.2.2.2.2.1 scalarS_ops_match_cert.2.2.2.2.2.2.2.2.2.1 hL14'
      (by rw [hS13Eq]) hrP5
  obtain ⟨s14p, hs14p⟩ : ∃ x, x = execOpsPure p5SubOps s13 := ⟨_, rfl⟩
  rw [← hs14p] at hP5eq h14sp h14a1 h14a2 h14m h14f0 h14f1 h14f2 h14f3 hS14Eq
  rw [← hs14] at hS14Eq
  have hS14_R : ∀ r, s14.getR r = s14p.getR r := fun _ => hS14Eq ▸ rfl
  have hS14_m : s14.mem = s14p.mem := hS14Eq ▸ rfl
  have h14L : ∀ i < 8, s14.mem (a10 (937 + i)) = scalarSConstLWords.getD i 0#32 := fun i hi => by
    rw [hS14_m, h14m, hS13_m, h13m _ (Or.inl (by
        simp only [a10, BitVec.toNat_ofNat]
        omega))]
    exact hL i hi
  have ⟨hS15R, h15pc, h15val, h15sp, h15a1, h15a2, h15f, h15m⟩ :=
    execFastBlock_csubCall cid 0xe78 0xfffff190#32 0xe7c scalarSCall1Blk e15 s14
      scalarS_ctrl_cert.2.2.2.2.2.1 rfl rfl rfl hL15 (by rw [hS14Eq])
      (hS14_R _ ▸ h14a1) (by
          rw [hS14_R, h14a2, hS13_R]
          exact h13a2) h14L
  rw [← hs15] at h15pc h15val h15sp h15a1 h15a2 h15f h15m
  have ⟨hS16R, h16pc, h16val, h16sp, _, _, h16f, h16m⟩ :=
    execFastBlock_csubCall cid 0xe7c 0xfffff18c#32 0xe80 scalarSCall2Blk e16 s15
      scalarS_ctrl_cert.2.2.2.2.2.2.1 rfl rfl rfl hL16 h15pc
      (h15a1.trans (hS14_R _ ▸ h14a1)) (h15a2.trans (by
          rw [hS14_R, h14a2, hS13_R]
          exact h13a2))
      (fun i hi => by
        rw [h15m _ (Or.inl (by
          simp only [a10, BitVec.toNat_ofNat]
          omega))]
        exact h14L i hi)
  rw [← hs16] at h16pc h16val h16sp h16f h16m
  have hS17 : fastBlockReady cid ed25519_4core_scalar_s.imageBytes (scalarSEpiBlk.take 1)
    [evClk1] s16 ∧
      s17 = { s16.setR .x13 (BitVec.ofNat 2 cid.val ++ evClk1.clkCount) with
        pc := BitVec.ofNat 32 0xe84 } := by
    rw [hs17, scalarS_ctrl_cert.2.2.2.2.2.2.2.2]
    dsimp only [execFastBlock, execFastOp, fastBlockReady, fastOpReady]
    rw [h16pc]
    exact ⟨⟨rfl, trivial, trivial⟩, rfl⟩
  have h16fAll : FifosEq s16 s12 :=
    (h16f.trans h15f).trans
      ((hS14Eq.symm ▸ FifosEq.trans ⟨h14f0, h14f1, h14f2,
        h14f3⟩ (hS13Eq.symm ▸ ⟨h13f0, h13f1, h13f2, h13f3⟩)))
  have h17f : FifosEq s17 s12 :=
    (hS17.2.symm ▸ (FifosEq.of_with_pc ..).trans (FifosEq.of_setR ..)).trans h16fAll
  have ⟨hrEpi, h18f0, h18f1, h18f2, h18f3, _⟩ := execOpsPure_epiPure s17
    (by
      rw [hS17.2, getR_with_pc, getR_setR_ne _ .x13 .x2 _ (by decide), h16sp, h15sp, hS14_R]
      exact h14sp)
    (by rw [h17f.2.2.1, hf2]) (by
        rw [h17f.2.2.2]
        exact hf3)
  have ⟨hS18R, hS18Eq⟩ :=
    execStraightBlock_strip cid (scalarSEpiBlk.drop 1) e18 s17 0xe84 0xea0 epiPureOps
    scalarS_straight_cert.2.2.2.2.2.2.2.2.2.2.2.2.2.2 scalarS_ops_match_cert.2.2.2.2.2.2.2.2.2.2
    hL18' (by rw [hS17.2]) hrEpi
  obtain ⟨s18p, hs18p⟩ : ∃ x, x = execOpsPure epiPureOps s17 := ⟨_, rfl⟩
  rw [← hs18p] at h18f0 h18f1 h18f2 h18f3 hS18Eq
  have hClkMem : s17.mem (a10 1020) = BitVec.ofNat 2 cid.val ++ clk0 := by
    rw [hS17.2, mem_with_pc, mem_setR, h16m _ (by decide), h15m _ (by decide), hS14_m, h14m,
      hS13_m,
      h13m _ (by decide)]
    exact hClk0
  have h17S : [s17.getR .x5, s17.getR .x6, s17.getR .x7, s17.getR .x8,
      s17.getR .x9, s17.getR .x3, s17.getR .x4, s17.getR .x26] =
      [s16.getR .x5, s16.getR .x6, s16.getR .x7, s16.getR .x8,
       s16.getR .x9, s16.getR .x3, s16.getR .x4, s16.getR .x26] := by
    have hk (r : SReg) (hr : r ≠ .x13) : s17.getR r = s16.getR r := by
      rw [hS17.2]
      exact getR_setR_ne s16 .x13 r _ hr.symm
    simp only [hk .x5 (by decide), hk .x6 (by decide), hk .x7 (by decide), hk .x8 (by decide),
      hk .x9 (by decide), hk .x3 (by decide), hk .x4 (by decide), hk .x26 (by decide)]
  let q := ((T / 2 ^ 252) * edMu508) / 2 ^ 256
  have hTlo13 : limbs32Val ((List.range 8).map fun i => s13.mem (a10 (956 + i))) = T % 2 ^ 256 := by
    rw [show (List.range 8).map (fun i => s13.mem (a10 (956 + i))) =
        (List.range 8).map (fun i => s12.mem (a10 (956 + i))) from
      List.map_congr_left fun i hi => by
        rw [List.mem_range] at hi
        rw [hS13_m]
        exact h13m _ (Or.inl (by
            simp only [a10, BitVec.toNat_ofNat]
            omega))]
    exact hTlo
  have hS14val : limbs32Val [s14.getR .x5, s14.getR .x6, s14.getR .x7, s14.getR .x8,
      s14.getR .x9, s14.getR .x3, s14.getR .x4, s14.getR .x26] = T - q * edL := by
    have hBar := barrett508_exact T hBound
    have hS14Lt : limbs32Val [s14.getR .x5, s14.getR .x6, s14.getR .x7, s14.getR .x8,
        s14.getR .x9, s14.getR .x3, s14.getR .x4, s14.getR .x26] < 2 ^ 256 := by
      simpa only [List.length_cons, List.length_nil] using
        limbs32Val_lt [s14.getR .x5, s14.getR .x6, s14.getR .x7, s14.getR .x8,
          s14.getR .x9, s14.getR .x3, s14.getR .x4, s14.getR .x26]
    have hModEq : (limbs32Val [s14.getR .x5, s14.getR .x6, s14.getR .x7, s14.getR .x8,
        s14.getR .x9, s14.getR .x3, s14.getR .x4, s14.getR .x26] + q * edL) % 2 ^ 256 =
        ((T - q * edL) + q * edL) % 2 ^ 256 := by
      have hP13 : limbs32Val
        (((List.range 7).map fun i => s13.mem (a10 (972 + i))) ++ [s13.getR .x26]) =
          (q * edL) % 2 ^ 256 := by rw [hS13_m, hS13_R, hP4eq, hqVal]
      have hEq14 : limbs32Val [s14.getR .x5, s14.getR .x6, s14.getR .x7, s14.getR .x8,
          s14.getR .x9, s14.getR .x3, s14.getR .x4, s14.getR .x26] + (q * edL) % 2 ^ 256 =
          T % 2 ^ 256 + bSub * 2 ^ 256 := by
            rw [← hP13, ← hTlo13]
            simpa only [hS14_R] using hP5eq
      rw [Nat.sub_add_cancel hBar.2.2.1, Nat.add_mod, ← Nat.mod_mod (q * edL) (2 ^ 256),
        ← Nat.add_mod, hEq14, Nat.add_mul_mod_self_right, Nat.mod_mod]
    have h1 := nat_add_mod_cancel _ _ (q * edL) (2 ^ 256) (Nat.pow_pos (by decide)) hModEq
    rwa [Nat.mod_eq_of_lt hS14Lt, Nat.mod_eq_of_lt hBar.2.2.2.2.1] at h1
  rw [hS18Eq]
  refine ⟨by with_reducible exact ⟨hS13R, hS14R, hS15R, hS16R, hS17.1, hS18R⟩, rfl,
    by rw [h18f0, h17f.1, hf0],
    by rw [h18f1, h17f.2.1, hf1],
    by
      rw [h18f2]
      rfl,
    by
      rw [h18f2, h17S, h16val, h15val, hS14val]
      exact (barrett508_exact T hBound).2.2.2.2.2,
    by rw [h18f3, hClkMem, h17f.2.2.2, hS17.2,
         show ({ s16.setR .x13 (BitVec.ofNat 2 cid.val ++ evClk1.clkCount) with
           pc := BitVec.ofNat 32 0xe84 } : FastState).getR .x13 =
           BitVec.ofNat 2 cid.val ++ evClk1.clkCount from getR_setR_same s16 .x13 _ (by decide),
         clk_delta_30bit]⟩

private theorem scalarSDynBlk_exec (cid : CoreId) (envs : List BioCoreEnv) (fs₀ : FastState)
    (r h a : List (BitVec 32)) (rTail hTail : List (BitVec 32))
    (hrL : r.length = 8) (hhL : h.length = 8) (haL : a.length = 8)
    (hBound : limbs32Val r + limbs32Val h * limbs32Val a < 2 ^ 508)
    (hlen : envs.length = 1517)
    (hpc : fs₀.pc = 0#32)
    (hf0 : fs₀.f0.entries = r ++ rTail)
    (hf1 : fs₀.f1.entries = h ++ hTail)
    (hf2 : fs₀.f2.entries = a)
    (hf3 : fs₀.f3.entries.length ≤ 8)
    (hL : ∀ i : Nat, i < 8 →
      fs₀.mem (BitVec.ofNat 10 (937 + i)) = scalarSConstLWords.getD i 0#32)
    (hMu : ∀ i : Nat, i < 8 →
      fs₀.mem (BitVec.ofNat 10 (945 + i)) = scalarSConstMuWords.getD i 0#32) :
    let fs' := execFastBlock cid scalarSDynBlk envs fs₀
    fastBlockReady cid ed25519_4core_scalar_s.imageBytes scalarSDynBlk envs fs₀ ∧
    fs'.pc = 0x00000ea0#32 ∧
    fs'.f0.entries = rTail ∧ fs'.f1.entries = hTail ∧
    fs'.f2.entries.length = 8 ∧
    limbs32Val fs'.f2.entries = (limbs32Val r + limbs32Val h * limbs32Val a) % edL ∧
    fs'.f3.entries = fs₀.f3.entries ++
      [(0#2 : BitVec 2) ++ ((envs.getD 1503 {}).clkCount - (envs.getD 51 {}).clkCount)] := by
  have hBlkEq : scalarSDynBlk = scalarSBlkA ++ (scalarSBlkB ++ scalarSBlkC) := by
    dsimp only [scalarSDynBlk, scalarSBlkA, scalarSBlkB, scalarSBlkC]
    simp only [List.append_assoc]
    rw [← List.append_assoc (scalarSInitBlk.take 49), List.take_append_drop, List.take_append_drop]
  have hLraw := scalarS_lens_ok
  simp only [checkScalarSLens, Bool.and_eq_true, beq_iff_eq] at hLraw
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hl0, hl1⟩, hl2⟩, hl3⟩, hl4⟩, hl5⟩, hl6⟩, hl7⟩, hl8⟩, hl9⟩,
    hl10⟩, hl11⟩, hl12⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩ := hLraw
  have hLenA : scalarSBlkA.length = 689 := by
    simp [scalarSBlkA, List.length_append, scalarSEntryBlk, scalarSInitBlk, scalarSP1aSetBlk,
      scalarSP1aLoopBlk, scalarSP1bSetBlk, scalarSP1bLoopBlk, scalarSP2Q1Blk,
      hl0, hl1, hl2, hl3, hl4, hl5, hl6, hl7]
  have hLenB : scalarSBlkB.length = 409 := by
    simp [scalarSBlkB, List.length_append, scalarSP3SetBlk, scalarSP3LoopBlk,
      scalarSP3StoreBlk, scalarSQLoBlk, scalarSQHiBlk, hl8, hl9, hl10, hl11, hl12]
  obtain ⟨eA, eBC, hEq1, hLA, hLBC⟩ := hSlice_envs 689 828 envs hlen
  obtain ⟨eB, eC, hEq2, hLB, hLC⟩ := hSlice_envs 409 419 eBC hLBC
  have hClk0 : envs.getD 51 {} = eA.getD 51 {} := by
    rw [hEq1]
    simp [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega : 51 < eA.length)]
  have hClk1 : envs.getD 1503 {} = eC.getD 405 {} := by
    rw [hEq1, getD_append_right_env _ _ _ (by omega), hLA, hEq2,
      getD_append_right_env _ _ _ (by omega), hLB]
  dsimp only
  rw [hClk0, hClk1, hBlkEq, hEq1, hEq2,
    fastBlockReady_append cid _ _ _ _ _ fs₀ (hLA.trans hLenA.symm),
    execFastBlock_append cid _ _ _ _ fs₀ (hLA.trans hLenA.symm)]
  obtain ⟨s7, hs7⟩ : ∃ x, x = execFastBlock cid scalarSBlkA eA fs₀ := ⟨_, rfl⟩
  rw [← hs7]
  rw [fastBlockReady_append cid _ _ _ _ _ s7 (hLB.trans hLenB.symm),
    execFastBlock_append cid _ _ _ _ s7 (hLB.trans hLenB.symm)]
  obtain ⟨s12, hs12⟩ : ∃ x, x = execFastBlock cid scalarSBlkB eB s7 := ⟨_, rfl⟩
  rw [← hs12]
  have ⟨hRA, h7pc, h7sp, h7f0, h7f1, h7f2, h7f3, h7clk, h7lo, h7Tlo, h7Q1⟩ :=
    scalarS_phase0_to_2 cid eA fs₀ r h a rTail hTail hrL hhL haL hBound hLA hpc hf0 hf1 hf2
  rw [← hs7] at h7pc h7sp h7f0 h7f1 h7f2 h7f3 h7clk h7lo h7Tlo h7Q1
  have ⟨hRB, h12pc, h12sp, h12f0, h12f1, h12f2, h12f3, h12m, h12Q⟩ :=
    scalarS_phase3 cid eB s7 ((limbs32Val r + limbs32Val h * limbs32Val a) / 2 ^ 252)
      hLB h7pc h7sp (fun i hi => (h7lo _ (by
          simp only [BitVec.toNat_ofNat]
          omega)).trans (hMu i hi)) h7Q1
  rw [← hs12] at h12pc h12sp h12f0 h12f1 h12f2 h12f3 h12m h12Q
  have h12Tlo : limbs32Val ((List.range 8).map fun i => s12.mem (a10 (956 + i))) =
      (limbs32Val r + limbs32Val h * limbs32Val a) % 2 ^ 256 := by
    rw [show (List.range 8).map (fun i => s12.mem (a10 (956 + i))) =
        (List.range 8).map (fun i => s7.mem (a10 (956 + i))) from
      List.map_congr_left fun i hi => h12m _ (Or.inl (by
          rw [List.mem_range] at hi
          simp only [a10, BitVec.toNat_ofNat]
          omega))]
    exact h7Tlo
  have ⟨hRC, hpc', hf0', hf1', hf2L', hf2V', hf3'⟩ :=
    scalarS_phase4_to_6 cid eC s12 (limbs32Val r + limbs32Val h * limbs32Val a) rTail hTail
      (eA.getD 51 {}).clkCount hBound hLC h12pc h12sp
      (by rw [h12f0, h7f0]) (by rw [h12f1, h7f1]) (by rw [h12f2, h7f2])
      (by
        rw [h12f3, h7f3]
        exact hf3) (by
            rw [h12m _ (by decide)]
            exact h7clk)
      (fun i hi => (h12m _ (Or.inl (by
          simp only [BitVec.toNat_ofNat]
          omega))).trans
        ((h7lo _ (by
            simp only [BitVec.toNat_ofNat]
            omega)).trans (hL i hi)))
      h12Tlo h12Q
  exact ⟨by with_reducible exact ⟨hRA, hRB, hRC⟩, hpc', hf0', hf1', hf2L', hf2V',
    by rw [hf3', h12f3, h7f3]⟩

/-! ## 3. Top-Level ZERO-Kraken Headlines for `ed25519_4core_scalar_s` -/

/-- **Headline 1 (`ed25519_4core_scalar_s_bioCoreExec`, ZERO Kraken types):**
For ANY core `cid`, ANY 8-word inputs `(r, h, a)` satisfying `r + h * a < 2^508` (covering ALL
Ed25519 signing inputs via `ed25519_sign_inputs_lt_pow508`), and ANY 1,518-step environment
sequence `envs`, executing the exact linked bytes of `ed25519_4core_scalar_s` on `BioIsa.stepCore`:
- executes **1,518 steps** along the secret-independent PC trace `scalarS_pcs`,
- consumes `r` from FIFO0, `h` from FIFO1, `a` from FIFO2,
- pushes exact `(r + h * a) % edL` (`Ed25519.edScalarMulAddBytes`) to FIFO2,
- pushes the 30-bit hardware cycle delta to FIFO3,
- halts cleanly in `.trapped = true` at `pc = 0xea0`,
- preserves `.text`/`.rodata` (`BioImageLoaded`) and all other cores/memory (`BioSharedFrame`). -/
theorem ed25519_4core_scalar_s_bioCoreExec
    (cid : CoreId) (c₀ : BioCoreState) (sh₀ : BioSharedState) (envs : List BioCoreEnv)
    (r h a : List (BitVec 32)) (rTail hTail : List (BitVec 32))
    (hrL : r.length = 8) (hhL : h.length = 8) (haL : a.length = 8)
    (hBound : limbs32Val r + limbs32Val h * limbs32Val a < 2 ^ 508)
    (hLen : envs.length = 1518)
    (hNotTrapped : c₀.trapped = false) (hNoPending : c₀.pendingWb = none)
    (hPc : c₀.pc = 0#32)
    (hLoad : BioImageLoaded cid sh₀ ed25519_4core_scalar_s)
    (hF0 : sh₀.fifos.e0.entries = r ++ rTail)
    (hF1 : sh₀.fifos.e1.entries = h ++ hTail)
    (hF2 : sh₀.fifos.e2.entries = a)
    (hF3 : sh₀.fifos.e3.entries.length ≤ 8) :
    ∃ c' sh',
      BioCoreExec cid scalarS_pcs c₀ sh₀ c' sh' envs ∧
      c'.trapped = true ∧
      c'.pc = 0x00000ea0#32 ∧
      sh'.fifos.e0.entries = rTail ∧
      sh'.fifos.e1.entries = hTail ∧
      sh'.fifos.e2.entries.length = 8 ∧
      limbs32Val sh'.fifos.e2.entries = (limbs32Val r + limbs32Val h * limbs32Val a) % edL ∧
      words32ToBytes sh'.fifos.e2.entries =
        edScalarMulAddBytes (words32ToBytes h) (words32ToBytes a) (words32ToBytes r) ∧
      sh'.fifos.e3.entries = sh₀.fifos.e3.entries ++
        [(0#2 : BitVec 2) ++ ((envs.getD 1503 {}).clkCount - (envs.getD 51 {}).clkCount)] ∧
      BioImageLoaded cid sh' ed25519_4core_scalar_s ∧
      BioSharedFrame cid sh₀ sh' := by
  -- Split `envs` into 1,517 stepped envs + 1 trap env
  have heSp : envs = envs.take 1517 ++ envs.drop 1517 := (List.take_append_drop 1517 envs).symm
  have htL : (envs.take 1517).length = 1517 := by simp [hLen]
  have hdL : (envs.drop 1517).length = 1 := by simp [hLen]
  rcases hd : envs.drop 1517 with _ | ⟨eTrap, _ | _⟩ <;> simp [hd] at hdL
  -- Construct initial `FastState` coupled to `(c₀, sh₀)`
  let fs₀ : FastState :=
    { pc := 0#32, regs := c₀.regs, x26 := c₀.gpioMask, x27 := c₀.eventMask,
      mem := fun a => (sh₀.imems.get cid).readWord a,
      f0 := sh₀.fifos.e0, f1 := sh₀.fifos.e1, f2 := sh₀.fifos.e2, f3 := sh₀.fifos.e3 }
  have hRel₀ : FastRel cid c₀ sh₀ fs₀ :=
    ⟨hNotTrapped, hNoPending, show (0#32 : BitVec 32).getLsbD 0 = false by decide,
      hPc, rfl, rfl, rfl, fun _ => rfl,
      by
        rcases h : sh₀.fifos with ⟨_, _, _, _⟩
        simp only [fs₀, h]⟩
  have hL : ∀ i < 8, fs₀.mem (BitVec.ofNat 10 (937 + i)) = scalarSConstLWords.getD i 0#32 := by
    intro i hi
    have hlt : 937 + i < ed25519_4core_scalar_s.imageBytes / 4 := by
      have : ed25519_4core_scalar_s.imageBytes / 4 = 953 := by decide
      omega
    have hw := hLoad (937 + i) hlt
    have hImgEq : (bioImgWords ed25519_4core_scalar_s).getD (937 + i) 0#32 =
        scalarSConstLWords.getD i 0#32 := by
      have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
    exact hw.trans hImgEq
  have hMu : ∀ i < 8, fs₀.mem (BitVec.ofNat 10 (945 + i)) = scalarSConstMuWords.getD i 0#32 := by
    intro i hi
    have hlt : 945 + i < ed25519_4core_scalar_s.imageBytes / 4 := by
      have : ed25519_4core_scalar_s.imageBytes / 4 = 953 := by decide
      omega
    have hw := hLoad (945 + i) hlt
    have hImgEq : (bioImgWords ed25519_4core_scalar_s).getD (945 + i) 0#32 =
        scalarSConstMuWords.getD i 0#32 := by
      have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
    exact hw.trans hImgEq
  have ⟨hReady, hPcEnd, hF0', hF1', hF2Len', hF2Val', hF3'⟩ :=
    scalarSDynBlk_exec cid (envs.take 1517) fs₀ r h a rTail hTail hrL hhL haL hBound htL
      rfl hF0 hF1 hF2 hF3 hL hMu
  have ⟨c₁, sh₁, hExec₁, hRel₁, hLoad₁, hFr₁⟩ :=
    bioCoreExecPure_of_fastBlock cid ed25519_4core_scalar_s scalarSDynBlk (envs.take 1517)
      c₀ sh₀ fs₀ hRel₀ hLoad scalarSDynBlk_check_ok hReady
  have hTrap := bioCoreExec_trap_of_check cid ed25519_4core_scalar_s c₁ sh₁ eTrap 0xea0
    hRel₁.notTrapped hRel₁.noPending (hRel₁.pcEq.trans hPcEnd) hLoad₁ scalarS_trap_ok
  have hClk51 : (envs.take 1517).getD 51 {} = envs.getD 51 {} := by
    simp only [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt (by decide : 51 < 1517)]
  have hClk1503 : (envs.take 1517).getD 1503 {} = envs.getD 1503 {} := by
    simp only [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt (by decide : 1503 < 1517)]
  refine ⟨{ c₁ with trapped := true }, sh₁, ?_, rfl, hRel₁.pcEq.trans hPcEnd,
    hRel₁.fifosEq.symm ▸ hF0', hRel₁.fifosEq.symm ▸ hF1',
    hRel₁.fifosEq.symm ▸ hF2Len', hRel₁.fifosEq.symm ▸ hF2Val',
    hRel₁.fifosEq.symm ▸ edScalarMulAddBytes_eq_words32ToBytes r h a _ hF2Len' hF2Val',
    by rw [hRel₁.fifosEq, hF3', hClk51, hClk1503], hLoad₁, hFr₁⟩
  rw [heSp, hd]
  exact hExec₁.transExec hTrap

/-- **Headline 2 (`ed25519_4core_scalar_s_uniform_pc_ct`, ZERO Kraken types):**
Constant-time execution: for ANY two secret tuples `(r₁, h₁, a₁)` and `(r₂, h₂, a₂)` under the
Barrett-508 bound, `ed25519_4core_scalar_s` executes the **exact same 1,518-step secret-independent
PC trace** `scalarS_pcs`. -/
theorem ed25519_4core_scalar_s_uniform_pc_ct
    (cid : CoreId) (c₁ c₂ : BioCoreState) (sh₁ sh₂ : BioSharedState) (envs : List BioCoreEnv)
    (r₁ h₁ a₁ r₂ h₂ a₂ : List (BitVec 32))
    (hr₁ : r₁.length = 8) (hh₁ : h₁.length = 8) (ha₁ : a₁.length = 8)
    (hr₂ : r₂.length = 8) (hh₂ : h₂.length = 8) (ha₂ : a₂.length = 8)
    (hb₁ : limbs32Val r₁ + limbs32Val h₁ * limbs32Val a₁ < 2 ^ 508)
    (hb₂ : limbs32Val r₂ + limbs32Val h₂ * limbs32Val a₂ < 2 ^ 508)
    (hLen : envs.length = 1518)
    (hnt₁ : c₁.trapped = false) (hnp₁ : c₁.pendingWb = none) (hpc₁ : c₁.pc = 0#32)
    (hnt₂ : c₂.trapped = false) (hnp₂ : c₂.pendingWb = none) (hpc₂ : c₂.pc = 0#32)
    (hL₁ : BioImageLoaded cid sh₁ ed25519_4core_scalar_s)
    (hL₂ : BioImageLoaded cid sh₂ ed25519_4core_scalar_s)
    (hf10 : sh₁.fifos.e0.entries = r₁) (hf11 : sh₁.fifos.e1.entries = h₁)
    (hf12 : sh₁.fifos.e2.entries = a₁) (hf13 : sh₁.fifos.e3.entries.length ≤ 8)
    (hf20 : sh₂.fifos.e0.entries = r₂) (hf21 : sh₂.fifos.e1.entries = h₂)
    (hf22 : sh₂.fifos.e2.entries = a₂) (hf23 : sh₂.fifos.e3.entries.length ≤ 8) :
    ∃ c₁' sh₁' c₂' sh₂',
      BioCoreExec cid scalarS_pcs c₁ sh₁ c₁' sh₁' envs ∧
      BioCoreExec cid scalarS_pcs c₂ sh₂ c₂' sh₂' envs ∧
      scalarS_pcs.length = 1518 := by
  have ⟨c₁', sh₁', he₁, _⟩ := ed25519_4core_scalar_s_bioCoreExec cid c₁ sh₁ envs r₁ h₁ a₁ [] []
    hr₁ hh₁ ha₁ hb₁ hLen hnt₁ hnp₁ hpc₁ hL₁ (by simpa using hf10) (by simpa using hf11) hf12 hf13
  have ⟨c₂', sh₂', he₂, _⟩ := ed25519_4core_scalar_s_bioCoreExec cid c₂ sh₂ envs r₂ h₂ a₂ [] []
    hr₂ hh₂ ha₂ hb₂ hLen hnt₂ hnp₂ hpc₂ hL₂ (by simpa using hf20) (by simpa using hf21) hf22 hf23
  exact ⟨c₁', sh₁', c₂', sh₂', he₁, he₂, scalarS_pcs_length⟩

/-- **Headline 3 (`ed25519_4core_scalar_s_bioSystemSteps`, ZERO Kraken types):**
Four-core `BioSystemSteps` lift of `ed25519_4core_scalar_s` on ANY enabled BIO core `cid`. -/
theorem ed25519_4core_scalar_s_bioSystemSteps
    (cid : CoreId) (sys₀ : BioSystem) (clks : List (BitVec 30))
    (r h a : List (BitVec 32)) (rTail hTail : List (BitVec 32))
    (hrL : r.length = 8) (hhL : h.length = 8) (haL : a.length = 8)
    (hBound : limbs32Val r + limbs32Val h * limbs32Val a < 2 ^ 508)
    (hLen : clks.length = 1518)
    (hEn : sys₀.coreEnabled.get cid = true)
    (hNotTrapped : (sys₀.cores.get cid).trapped = false)
    (hNoPending : (sys₀.cores.get cid).pendingWb = none)
    (hPc : (sys₀.cores.get cid).pc = 0#32)
    (hLoad : BioImageLoaded cid sys₀.shared ed25519_4core_scalar_s)
    (hF0 : sys₀.shared.fifos.e0.entries = r ++ rTail)
    (hF1 : sys₀.shared.fifos.e1.entries = h ++ hTail)
    (hF2 : sys₀.shared.fifos.e2.entries = a)
    (hF3 : sys₀.shared.fifos.e3.entries.length ≤ 8) :
    ∃ c' sh',
      BioSystemSteps (clks.map fun clk => .coreStep cid clk) sys₀
        { sys₀ with cores := sys₀.cores.set cid c', shared := sh' } ∧
      c'.trapped = true ∧
      c'.pc = 0x00000ea0#32 ∧
      words32ToBytes sh'.fifos.e2.entries =
        edScalarMulAddBytes (words32ToBytes h) (words32ToBytes a) (words32ToBytes r) ∧
      sh'.fifos.e3.entries = sys₀.shared.fifos.e3.entries ++
        [(0#2 : BitVec 2) ++ (clks.getD 1503 0#30 - clks.getD 51 0#30)] ∧
      BioImageLoaded cid sh' ed25519_4core_scalar_s ∧
      BioSharedFrame cid sys₀.shared sh' := by
  let envs : List BioCoreEnv := clks.map fun clk => { quantum := false, clkCount := clk }
  have hEnvsLen : envs.length = 1518 := by simp [envs, hLen]
  have ⟨c', sh', hExec, hTr, hPc', _, _, _, _, hBytes, hF3', hLoad', hFr'⟩ :=
    ed25519_4core_scalar_s_bioCoreExec cid (sys₀.cores.get cid) sys₀.shared envs r h a rTail hTail
      hrL hhL haL hBound hEnvsLen hNotTrapped hNoPending hPc hLoad hF0 hF1 hF2 hF3
  have hSys := hExec.to_bioSystemSteps sys₀ hEn rfl rfl
    (by
      intro e he
      simp [envs] at he
      rcases he with ⟨_, _, rfl⟩
      rfl)
  have hMapEq : envs.map (fun e => BioEvent.coreStep cid e.clkCount) =
      clks.map fun clk => BioEvent.coreStep cid clk := by
    simp [envs, List.map_map]
  have hClkAt : ∀ k : Nat, k < 1518 → (envs.getD k {}).clkCount = clks.getD k 0#30 := by
    intro k hk
    have hk' : k < clks.length := by omega
    simp only [envs, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_eq_getElem hk', Option.map_some, Option.getD_some]
  rw [hMapEq] at hSys
  rw [hClkAt 1503 (by decide), hClkAt 51 (by decide)] at hF3'
  exact ⟨c', sh', hSys, hTr, hPc', hBytes, hF3', hLoad', hFr'⟩

/-- **Headline 4 (`ed25519_4core_scalar_s_qPicoRv32`, ZERO Kraken types):**
Direct fabricated Quartz `qPicoRv32` (`runPicoCoreStream` + `CoreBoundaryRel`) lift of
`ed25519_4core_scalar_s` for arbitrary streaming `envs : Nat → BioCoreEnv` and live `readys`. -/
theorem ed25519_4core_scalar_s_qPicoRv32
    (cid : CoreId) (q₀ : PicoRv32State) (c₀ : BioCoreState) (sh₀ : BioSharedState)
    (envs : Nat → BioCoreEnv) (readys : Nat → Bool) (t₀ : Nat)
    (r h a : List (BitVec 32)) (rTail hTail : List (BitVec 32))
    (hrL : r.length = 8) (hhL : h.length = 8) (haL : a.length = 8)
    (hBound : limbs32Val r + limbs32Val h * limbs32Val a < 2 ^ 508)
    (hLive : BusLive readys) (hRel : CoreBoundaryRel cid q₀ c₀ sh₀)
    (hNotTrapped : c₀.trapped = false) (hNoPending : c₀.pendingWb = none)
    (hPc : c₀.pc = 0#32)
    (hLoad : BioImageLoaded cid sh₀ ed25519_4core_scalar_s)
    (hF0 : sh₀.fifos.e0.entries = r ++ rTail)
    (hF1 : sh₀.fifos.e1.entries = h ++ hTail)
    (hF2 : sh₀.fifos.e2.entries = a)
    (hF3 : sh₀.fifos.e3.entries.length ≤ 8) :
    ∃ (K : Nat) (stepEnvs : List BioCoreEnv) (q' : PicoRv32State) (c' : BioCoreState)
      (sh' : BioSharedState),
      K ≥ 1518 ∧
      stepEnvs.length = 1518 ∧
      StreamSampleAligned envs t₀ K stepEnvs ∧
      runPicoCoreStream cid q₀ sh₀ envs readys t₀ K = (q', sh') ∧
      CoreBoundaryRel cid q' c' sh' ∧
      c'.trapped = true ∧
      c'.pc = 0x00000ea0#32 ∧
      words32ToBytes sh'.fifos.e2.entries =
        edScalarMulAddBytes (words32ToBytes h) (words32ToBytes a) (words32ToBytes r) ∧
      sh'.fifos.e3.entries = sh₀.fifos.e3.entries ++
        [(0#2 : BitVec 2) ++ ((stepEnvs.getD 1503 {}).clkCount - (stepEnvs.getD 51 {}).clkCount)] ∧
      BioImageLoaded cid sh' ed25519_4core_scalar_s ∧
      BioSharedFrame cid sh₀ sh' := by
  have hFam : ∀ es : List BioCoreEnv, es.length = 1518 →
      BioCoreExec cid scalarS_pcs c₀ sh₀ (bioCoreSteps cid c₀ sh₀ es).1
        (bioCoreSteps cid c₀ sh₀ es).2 es ∧
      (bioCoreSteps cid c₀ sh₀ es).1.trapped = true := by
    intro es hes
    have ⟨c', sh', hEx, hTr, _⟩ :=
      ed25519_4core_scalar_s_bioCoreExec cid c₀ sh₀ es r h a rTail hTail
      hrL hhL haL hBound hes hNotTrapped hNoPending hPc hLoad hF0 hF1 hF2 hF3
    have hEq := hEx.to_bioCoreSteps_fn
    rw [hEq]
    exact ⟨hEx, hTr⟩
  have ⟨K, stepEnvs, q', hK, hSLen, hAlign, hRun, hRel'⟩ :=
    qPicoRv32_of_bioCoreExec_family (cid := cid) (N := 1518) (pcs := scalarS_pcs)
      (core₀ := c₀) (shared₀ := sh₀)
      (fCore := fun es => (bioCoreSteps cid c₀ sh₀ es).1)
      (fShared := fun es => (bioCoreSteps cid c₀ sh₀ es).2)
      hFam q₀ envs readys t₀ hLive hRel
  have ⟨c', sh', hEx, hTr, hPc', _, _, _, _, hBytes, hF3', hLoad', hFr'⟩ :=
    ed25519_4core_scalar_s_bioCoreExec cid c₀ sh₀ stepEnvs r h a rTail hTail
      hrL hhL haL hBound hSLen hNotTrapped hNoPending hPc hLoad hF0 hF1 hF2 hF3
  have hStepEq := hEx.to_bioCoreSteps_fn
  rw [hStepEq] at hRun hRel'
  exact ⟨K, stepEnvs, q', c', sh', hK, hSLen, hAlign, hRun, hRel', hTr, hPc', hBytes, hF3', hLoad',
    hFr'⟩

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.BioCrypto.Ed25519_1Bio
