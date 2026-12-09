/-
Copyright (c) 2026 LeanQbe contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import LeanQbe.T.FastInterp.KernelProofBase
public import LeanQbe.T.FastInterp.MemKernelLin

/-!
# Base Symbolic Trace & Validator Lemmas for `MemKernel` (`MemKernelLemmas`)
Proves soundness (`<= std3`, `0` `sorry`, `0` warnings) of generic `MemKernel`
(`memzero1/4/8`, `memset1/4/8`, `memcpy1/4/8` via `ByteArray.copySlice`) against `PackedStepRel`
and `VM.stepSafe`, plus `LimbKernelLemmas`-compatible side-table and `FrameLiveRel` wire theorems.
-/

namespace LeanQbe.T.FastInterp

open LeanQbe.T LeanQbe.T.Native
set_option autoImplicit false

/-! ## 0. Symbolic Evaluator Trace & Descriptor Proof Helpers (moved from `MemKernel`) -/
@[expose] public def StepTracePost (ns : Nat) (st st' : MemSymState) : Prop :=
  st'.slots.size = ns ∧ st'.written.size = ns ∧
  (∀ v, st.written.getD v false = true → st'.written.getD v false = true) ∧
  (st.hasLoad = true → st'.hasLoad = true) ∧
  (st.hasLoad = false → st'.hasLoad = true → st'.stored = false) ∧
  (st.stored = true → st'.stored = true ∧ st'.storeWidth? = st.storeWidth? ∧
    st'.dstIdx? = st.dstIdx? ∧ st'.dstAddr? = st.dstAddr? ∧
    st'.dstIdxSub1 = st.dstIdxSub1 ∧ st'.op? = st.op?) ∧
  (st.hasLoad = false → NoLoaded st → st'.hasLoad = false → NoLoaded st') ∧
  (∀ wL srcL, st.hasLoad = true → AllLoadedEq st wL srcL →
    AllLoadedEq st' wL srcL ∧
    (st.stored = false → st'.stored = true →
      st'.storeWidth? = some wL ∧ st'.op? = some (.memcpy srcL)))
public theorem stepMemSym_trace {sIdx : Slot} {st st' : MemSymState} {ins : Instr} {ns : Nat}
    (hsz : st.slots.size = ns ∧ st.written.size = ns)
    (hstep : stepMemSym sIdx st ins = some st') : StepTracePost ns st st' := by
  have hNonLdSet : ∀ {d : Slot} {v : MemSymVal},
      (∀ w src, v ≠ .loaded w src) → st.setSlot d v = some st' → StepTracePost ns st st' :=
    fun hnv hset => by
      obtain ⟨_, h1, h2, hhl, hst, hsw, hdi, hda, hds, hop, hgS, hgW⟩ := setSlot_props hsz hset
      refine ⟨h1, h2, fun u hu => by rw [hgW]; split <;> first | rfl | exact hu,
        fun h => hhl.trans h, fun hf ht => absurd (hhl.symm.trans ht) (by simp [hf]),
        fun h => ⟨hst.trans h, hsw, hdi, hda, hds, hop⟩,
        fun _ hnl _ u w src => by rw [hgS]; split; exact hnv w src; exact hnl u w src,
        fun wL srcL _ hall => ⟨fun u w src hget => by
          rw [hgS] at hget; split at hget; exact absurd hget (hnv w src); exact hall u w src hget,
          fun hf ht => absurd (hst.symm.trans ht) (by simp [hf])⟩⟩
  have hCopySet : ∀ {d : Slot} {a : Nat},
      st.setSlot d (st.slots.getD a .unk) = some st' → StepTracePost ns st st' :=
    fun hset => by
      obtain ⟨_, h1, h2, hhl, hst, hsw, hdi, hda, hds, hop, hgS, hgW⟩ := setSlot_props hsz hset
      refine ⟨h1, h2, fun u hu => by rw [hgW]; split <;> first | rfl | exact hu,
        fun h => hhl.trans h, fun hf ht => absurd (hhl.symm.trans ht) (by simp [hf]),
        fun h => ⟨hst.trans h, hsw, hdi, hda, hds, hop⟩,
        fun _ hnl _ u w src => by rw [hgS]; split; exact hnl _ w src; exact hnl u w src,
        fun wL srcL _ hall => ⟨fun u w src hget => by
          rw [hgS] at hget; split at hget; exact hall _ w src hget; exact hall u w src hget,
          fun hf ht => absurd (hst.symm.trans ht) (by simp [hf])⟩⟩
  have hLdSet : ∀ {d : Slot} {w : MemWidth} {addr : MemAddrSpec},
      st.stored = false → st.hasLoad = false →
      MemSymState.setSlot { st with hasLoad := true } d (.loaded w addr) = some st' →
      StepTracePost ns st st' := fun hst0 hhl0 hset => by
    obtain ⟨_, h1, h2, hhl, hst, hsw, hdi, hda, hds, hop, _, hgW⟩ :=
      setSlot_props (st := { st with hasLoad := true }) hsz hset
    refine ⟨h1, h2, fun u hu => by rw [hgW]; split <;> first | rfl | exact hu,
      fun _ => hhl, fun _ _ => hst.trans hst0, fun h => ⟨hst.trans h, hsw, hdi, hda, hds, hop⟩,
      fun _ _ hhlF => absurd hhl (by simp [hhlF]),
      fun _ _ hhlT => absurd hhlT (by simp [hhl0])⟩
  have hStore : ∀ {w : MemWidth} {dstIdx : Slot} {dstAddr : MemAddrSpec} {vSlot : Slot}
      {sub1 : Bool},
      stepMemStore st w dstIdx dstAddr vSlot sub1 = some st' → StepTracePost ns st st' :=
    fun {w dstIdx dstAddr vSlot sub1} hst => by
    obtain ⟨hst0, _, hsl, hwr, hhl, hsw, _, _, _, op, hop, hmatch⟩ := stepMemStore_props hst
    refine ⟨by rw [hsl]; exact hsz.1, by rw [hwr]; exact hsz.2,
      fun u hu => by rw [hwr]; exact hu, fun h => hhl.trans h,
      fun hf ht => absurd (hhl.symm.trans ht) (by simp [hf]),
      fun h => absurd h (by simp [hst0]),
      fun _ hnl _ u w' src' => by rw [hsl]; exact hnl u w' src',
      fun wL srcL hhlT hall => ⟨fun u w' src' hget => by
          rw [hsl] at hget; exact hall u w' src' hget,
        fun _ _ => by
          cases hv : st.slots.getD vSlot.toNat .unk with
          | init _ => simp only [hv] at hmatch; exact absurd hhlT (by simp [hmatch.1])
          | const _ => simp only [hv] at hmatch; exact absurd hhlT (by simp [hmatch.1])
          | loaded w' src' =>
            simp only [hv] at hmatch
            obtain ⟨rfl, rfl⟩ := hall vSlot.toNat w' src' hv
            rw [hsw, hop, hmatch.2.2, hmatch.2.1]; exact ⟨rfl, rfl⟩
          | _ => simp only [hv] at hmatch⟩⟩
  unfold stepMemSym at hstep
  split at hstep
  · rename_i d a; split at hstep; rotate_left; cases hstep
    rename_i hlt; exact hCopySet (d := d) (a := a.toNat) (by simpa [Array.getD, hlt] using hstep)
  · rename_i d a; split at hstep; rotate_left; cases hstep
    rename_i hlt; exact hCopySet (d := d) (a := a.toNat) (by simpa [Array.getD, hlt] using hstep)
  · exact hNonLdSet (fun _ _ h => by cases h) hstep
  · split at hstep
    · exact hNonLdSet (fun _ _ h => by cases h) hstep
    · rename_i w src hv; split at hstep; rotate_left; cases hstep
      exact hCopySet (by rw [hv]; exact hstep)
    · cases hstep
  · split at hstep; rotate_left; cases hstep
    dsimp only at hstep; split at hstep; cases hstep
    split at hstep <;> first | exact hNonLdSet (fun _ _ h => by cases h) hstep | cases hstep
  · split at hstep; rotate_left; cases hstep
    dsimp only at hstep; split at hstep; cases hstep
    split at hstep <;> first | exact hNonLdSet (fun _ _ h => by cases h) hstep | cases hstep
  · dsimp only at hstep; split at hstep
    · split at hstep
      · exact hNonLdSet (fun _ _ h => by cases h) hstep
      · exact hNonLdSet (fun _ _ h => by cases h) hstep
      · split at hstep
        · exact hNonLdSet (fun _ _ h => by cases h) hstep
        · split at hstep <;> first | exact hNonLdSet (fun _ _ h => by cases h) hstep | cases hstep
      · cases hstep
    · split at hstep; rotate_left; cases hstep
      split at hstep
      · split at hstep
        · exact hNonLdSet (fun _ _ h => by cases h) hstep
        · split at hstep <;> first | exact hNonLdSet (fun _ _ h => by cases h) hstep | cases hstep
      · cases hstep
  · split at hstep
    · split at hstep <;> first | exact hNonLdSet (fun _ _ h => by cases h) hstep | cases hstep
    · split at hstep; rotate_left; cases hstep
      split at hstep <;> first | exact hNonLdSet (fun _ _ h => by cases h) hstep | cases hstep
  · split at hstep; rotate_left; cases hstep
    split at hstep <;> first | exact hNonLdSet (fun _ _ h => by cases h) hstep | cases hstep
  all_goals
    first
    | (split at hstep; rotate_left; cases hstep
       rename_i hc; simp only [Bool.and_eq_true, Bool.not_eq_true'] at hc
       split at hstep; rotate_left; cases hstep
       split at hstep <;> first | exact hLdSet hc.1.1 hc.1.2 hstep | cases hstep)
    | (split at hstep <;> first | exact hStore hstep | cases hstep)
    | cases hstep
public theorem evalMemBody_trace {fnEntry : Nat} {slice : Array Instr} {sIdx : Slot}
    {stopOff : Nat} {stopAtExact : Bool} {fuel cur ns : Nat} {st stEnd : MemSymState}
    (hsz : st.slots.size = ns ∧ st.written.size = ns)
    (heval : evalMemBody fnEntry slice sIdx stopOff stopAtExact fuel cur st = some stEnd) :
    stEnd.slots.size = ns ∧ stEnd.written.size = ns ∧
    (∀ v, st.written.getD v false = true → stEnd.written.getD v false = true) ∧
    (st.hasLoad = true → stEnd.hasLoad = true) ∧
    (st.stored = true → stEnd.stored = true ∧ stEnd.storeWidth? = st.storeWidth? ∧
      stEnd.dstIdx? = st.dstIdx? ∧ stEnd.dstAddr? = st.dstAddr? ∧
      stEnd.dstIdxSub1 = st.dstIdxSub1 ∧ stEnd.op? = st.op?) ∧
    (∀ wL srcL, st.hasLoad = true → AllLoadedEq st wL srcL → st.stored = false →
      stEnd.stored = true → stEnd.storeWidth? = some wL ∧ stEnd.op? = some (.memcpy srcL)) := by
  induction fuel generalizing cur st with
  | zero => simp [evalMemBody] at heval
  | succ f ih =>
    unfold evalMemBody at heval; split at heval
    · simp only [Option.some.injEq] at heval; subst heval
      exact ⟨hsz.1, hsz.2, fun _ h => h, fun h => h,
        fun h => ⟨h, rfl, rfl, rfl, rfl, rfl⟩, fun _ _ _ _ hf ht => absurd ht (by simp [hf])⟩
    split at heval; cases heval
    split at heval
    · cases heval
    · split at heval; rotate_left; cases heval
      simp only [Option.some.injEq] at heval; subst heval
      exact ⟨hsz.1, hsz.2, fun _ h => h, fun h => h,
        fun h => ⟨h, rfl, rfl, rfl, rfl, rfl⟩, fun _ _ _ _ hf ht => absurd ht (by simp [hf])⟩
    · split at heval; cases heval
      rename_i st1 hst
      obtain ⟨hsz1, hsz2, hwr, hhl, _, hstM, _, hallM⟩ := stepMemSym_trace hsz hst
      obtain ⟨he1, he2, heWr, heHl, heSt, heAll⟩ := ih ⟨hsz1, hsz2⟩ heval
      refine ⟨he1, he2, fun v hv => heWr v (hwr v hv), fun h => heHl (hhl h),
        fun h => by
          obtain ⟨hs1, hsw1, hdi1, hda1, hds1, hop1⟩ := hstM h
          obtain ⟨hs2, hsw2, hdi2, hda2, hds2, hop2⟩ := heSt hs1
          exact ⟨hs2, hsw2.trans hsw1, hdi2.trans hdi1, hda2.trans hda1,
            hds2.trans hds1, hop2.trans hop1⟩,
        fun wL srcL hhl0 hall0 hst0 hstE => by
          obtain ⟨hall1, hst1⟩ := hallM wL srcL hhl0 hall0
          cases hst1b : st1.stored with
          | true =>
            obtain ⟨hsw1, hop1⟩ := hst1 hst0 hst1b
            obtain ⟨_, hsw2, _, _, _, hop2⟩ := heSt hst1b
            exact ⟨hsw2.trans hsw1, hop2.trans hop1⟩
          | false => exact heAll wL srcL (hhl hhl0) hall1 hst1b hstE⟩
public theorem usize_ofNat_eq_u64_toUSize {x : UInt64} (h : x.toUSize.toNat = x.toNat) :
    x.toUSize = USize.ofNat x.toNat := by
  apply USize.toNat.inj
  have hlt : x.toUSize.toNat < 2 ^ System.Platform.numBits := x.toUSize.toFin.isLt
  rw [h]; change x.toNat = x.toNat % 2 ^ System.Platform.numBits
  exact (Nat.mod_eq_of_lt (by omega)).symm
public theorem ofFn_init_getD (ns v : Nat) :
    (Array.ofFn (n := ns) fun s => MemSymVal.init (UInt16.ofNat s.val)).getD v .unk =
      if v < ns then .init (UInt16.ofNat v) else .unk := by
  by_cases hv : v < ns <;> simp [Array.getD, Array.size_ofFn, hv]
public theorem seqMemSetBA_congr {w : MemWidth} {val : UInt64} {s1 s2 n1 n2 : Nat}
    {m1 m2 : ByteArray} {hsz1 : m1.size < USize.size} {hsz2 : m2.size < USize.size}
    {hf1 : s1 + n1 * w.bytes ≤ m1.size} {hf2 : s2 + n2 * w.bytes ≤ m2.size}
    (hs : s1 = s2) (hn : n1 = n2) (hm : m1 = m2) :
    seqMemSetBA w val s1 n1 m1 hsz1 hf1 = seqMemSetBA w val s2 n2 m2 hsz2 hf2 := by
  subst hs; subst hn; subst hm; rfl
public theorem memAddrSpec_eq_of_beq {a b : MemAddrSpec} (h : (a == b) = true) : a = b := by
  rcases a with ⟨a1, a2, a3, a4⟩; rcases b with ⟨b1, b2, b3, b4⟩
  change ((a1 == b1) && ((a2 == b2) && ((a3 == b3) && (a4 == b4)))) = true at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h; rcases h with ⟨rfl, rfl, rfl, rfl⟩; rfl
public theorem memKernelOp_eq_of_beq {a b : MemKernelOp} (h : (a == b) = true) : a = b := by
  cases a <;> cases b <;> try cases h
  · rename_i va vb; cases va <;> cases vb <;> try cases h
    · change (_ == _) = true at h
      exact congrArg (MemKernelOp.memset ∘ MemValSrc.const) (beq_iff_eq.mp h)
    · change (_ == _) = true at h
      exact congrArg (MemKernelOp.memset ∘ MemValSrc.slot) (beq_iff_eq.mp h)
  · exact congrArg MemKernelOp.memcpy (memAddrSpec_eq_of_beq h)
public theorem memKernelDesc_eq_of_beq {a b : MemKernelDesc} (h : (a == b) = true) : a = b := by
  rcases a with ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14⟩
  rcases b with ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14⟩
  change ((a1 == b1) && ((a2 == b2) && ((a3 == b3) && ((a4 == b4) && ((a5 == b5) &&
    ((a6 == b6) && ((a7 == b7) && ((a8 == b8) && ((a9 == b9) && ((a10 == b10) &&
    ((a11 == b11) && ((a12 == b12) && ((a13 == b13) && (a14 == b14)))))))))))))) = true at h
  simp only [Bool.and_eq_true] at h
  rcases h with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩
  rw [memWidth_eq_of_beq h1, memKernelOp_eq_of_beq h2, memAddrSpec_eq_of_beq h3, beq_iff_eq.mp h4,
    beq_iff_eq.mp h5, memLim_eq_of_beq h6, beq_iff_eq.mp h7, beq_iff_eq.mp h8, beq_iff_eq.mp h9,
    beq_iff_eq.mp h10, beq_iff_eq.mp h11, beq_iff_eq.mp h12, beq_iff_eq.mp h13, beq_iff_eq.mp h14]
public structure ValidMemDesc (ns : Nat) (liveIn : Array (Array Bool))
    (hdr bodyOff exitOff : Nat) (sIdx : Slot) (lim : MemLim) (inclusive isRotated : Bool)
    (hCmp? : Option Slot) (st : MemSymState) (desc : MemKernelDesc) : Prop where
  nsPos : 0 < ns
  nsLe : ns ≤ 65536
  stored : st.stored = true
  swEq : st.storeWidth? = some desc.width
  diEq : st.dstIdx? = some (desc.sDstIdx?.getD sIdx)
  daEq : st.dstAddr? = some desc.dst
  sub1Eq : st.dstIdxSub1 = desc.dstIdxSub1
  opEq : st.op? = some desc.op
  sIdxEq : desc.sIdx = sIdx
  limEq : desc.lim = lim
  inclEq : desc.inclusive = inclusive
  rotEq : desc.isRotated = isRotated
  hdrEq : desc.headerOff = hdr
  bodyEq : desc.bodyOff = bodyOff
  exitEq : desc.exitOff = exitOff
  sIdxLt : sIdx.toNat < ns
  sIdxNext : st.slots.getD sIdx.toNat .unk = .nextIdx sIdx desc.idx32
  dstIdxProp : desc.sDstIdx? = none ∨ ∃ sO, desc.sDstIdx? = some sO ∧ sO ≠ sIdx ∧
    sO.toNat < ns ∧ st.slots.getD sO.toNat .unk = .nextIdx sO desc.idx32
  hCmpOk : ∀ hc, hCmp? = some hc → hc.toNat < ns ∧ hc ≠ sIdx ∧
    (∀ sO, desc.sDstIdx? = some sO → hc ≠ sO) ∧ (∀ sL, lim = .slot sL → hc ≠ sL)
  fixUnrot : isRotated = false → desc.constFixup? = none
  fixOk : ∀ sC cVal, desc.constFixup? = some (sC, cVal) → sC.toNat < ns ∧ sC ≠ sIdx ∧
    (∀ sO, desc.sDstIdx? = some sO → sC ≠ sO) ∧ st.written.getD sC.toNat false = true ∧
    st.slots.getD sC.toNat .unk = .const cVal ∧ (liveIn.getD hdr #[]).getD sC.toNat false = false
  hdrLiveSz : (liveIn.getD hdr #[]).size = ns
  exitLiveSz : (liveIn.getD exitOff #[]).size = ns
  wrSz : st.written.size = ns
  slSz : st.slots.size = ns
  limInv : memLimInvariant lim st.written ns = true
  dstInv : memAddrInvariant desc.dst st.written ns = true
  opInv : memOpInvariant desc.op st.written ns = true
  wrLiveOk : ∀ v, v < ns → st.written.getD v false = false ∨ v = sIdx.toNat ∨
    (∃ sO, desc.sDstIdx? = some sO ∧ v = sO.toNat) ∨
    (∃ sC cVal, desc.constFixup? = some (sC, cVal) ∧ v = sC.toNat) ∨
    ((liveIn.getD hdr #[]).getD v false = false ∧ (liveIn.getD exitOff #[]).getD v false = false)
public theorem ValidMemDesc.lim_lt {ns hdr bo eo} {liveIn} {sIdx lim incl rot hc st desc}
    (hv : ValidMemDesc ns liveIn hdr bo eo sIdx lim incl rot hc st desc) :
    ∀ sL, lim = .slot sL → sL.toNat < ns := fun sL hL => by
  have h := hv.limInv; rw [hL] at h
  unfold memLimInvariant at h; simp only [Bool.and_eq_true, decide_eq_true_eq] at h; exact h.1
public theorem ValidMemDesc.dstIdx_ne {ns hdr bo eo} {liveIn} {sIdx lim incl rot hc st desc}
    (hv : ValidMemDesc ns liveIn hdr bo eo sIdx lim incl rot hc st desc) :
    ∀ sO, desc.sDstIdx? = some sO → sO ≠ desc.sIdx := fun sO hO => by
  rcases hv.dstIdxProp with hN | ⟨_, hS, hne, _, _⟩
  · rw [hN] at hO; cases hO
  · rw [hS] at hO; cases Option.some.inj hO; exact hv.sIdxEq.symm ▸ hne
private theorem beq_nextIdx_eq {v : MemSymVal} {s : Slot} {b : Bool}
    (h : (v == .nextIdx s b) = true) : v = .nextIdx s b := by
  cases v with
  | nextIdx s' b' => change (s' == s && b' == b) = true at h
                     simp only [Bool.and_eq_true, beq_iff_eq] at h; rw [h.1, h.2]
  | _ => cases h
private theorem beq_const_eq {v : MemSymVal} {c : UInt64} (h : (v == .const c) = true) :
    v = .const c := by
  cases v with | const c' => change (c' == c) = true at h; rw [beq_iff_eq.mp h] | _ => cases h
private theorem memAllBelow_mp {n : Nat} {p : Nat → Bool} (h : allBelow n p = true) :
    ∀ i, i < n → p i = true := by
  induction n with
  | zero => intro _ hi; cases hi
  | succ k ih =>
    simp only [allBelow, Bool.and_eq_true] at h
    intro i hi; by_cases he : i = k; · subst he; exact h.2
    exact ih h.1 i (by omega)
public theorem validateMemState_props {fn : FnInfo} {liveIn : Array (Array Bool)}
    {hdr bodyOff exitOff : Nat} {sIdx : Slot} {lim : MemLim} {inclusive isRotated : Bool}
    {hCmp? : Option Slot} {st : MemSymState} {desc : MemKernelDesc}
    (hv : validateMemState fn liveIn hdr bodyOff exitOff sIdx lim inclusive isRotated hCmp? st =
      some desc) :
    ValidMemDesc fn.numSlots.toNat liveIn hdr bodyOff exitOff sIdx lim inclusive isRotated
      hCmp? st desc := by
  unfold validateMemState at hv; dsimp only at hv
  by_cases hpre : (fn.numSlots.toNat == 0 || 65536 < fn.numSlots.toNat || !st.stored) = true
  · simp [hpre] at hv
  simp only [Bool.eq_false_iff.mpr hpre, Bool.false_eq_true, ↓reduceIte] at hv
  simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, Bool.not_eq_true', not_or] at hpre
  have hstT : st.stored = true := by cases h : st.stored <;> simp_all
  cases hsw : st.storeWidth? with | none => simp [hsw] at hv | some w =>
  cases hdi : st.dstIdx? with | none => simp [hsw, hdi] at hv | some dstIdx =>
  cases hda : st.dstAddr? with | none => simp [hsw, hdi, hda] at hv | some dstAddr =>
  cases hop : st.op? with | none => simp [hsw, hdi, hda, hop] at hv | some op =>
  simp only [hsw, hdi, hda, hop] at hv
  cases hnx : st.slots.getD sIdx.toNat .unk with
  | nextIdx si b32 =>
    simp only [hnx] at hv; by_cases hsi : (si == sIdx) = true; rotate_left; simp [hsi] at hv
    simp only [hsi, ↓reduceIte] at hv; have rflSi : si = sIdx := beq_iff_eq.mp hsi; subst si
    split at hv; cases hv
    rename_i sDstIdx? hsd
    have hdstProp : sDstIdx?.getD sIdx = dstIdx ∧ (sDstIdx? = none ∨ ∃ sO, sDstIdx? = some sO ∧
        sO ≠ sIdx ∧ sO.toNat < fn.numSlots.toNat ∧ st.slots.getD sO.toNat .unk = .nextIdx sO b32)
        := by
      by_cases heqI : (dstIdx == sIdx) = true
      · simp only [heqI, ↓reduceIte, Option.some.injEq] at hsd; subst hsd
        exact ⟨(beq_iff_eq.mp heqI).symm, Or.inl rfl⟩
      simp only [Bool.eq_false_iff.mpr heqI, Bool.false_eq_true, ↓reduceIte] at hsd
      cases op with | memset _ => cases hsd | memcpy _ =>
      by_cases hcO : (st.slots.getD dstIdx.toNat .unk == .nextIdx dstIdx b32 &&
          dstIdx.toNat < fn.numSlots.toNat) = true
      · simp only [hcO, ↓reduceIte, Option.some.injEq] at hsd; subst hsd
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hcO
        exact ⟨rfl, Or.inr ⟨dstIdx, rfl, fun h => heqI (beq_iff_eq.mpr h), hcO.2,
          beq_nextIdx_eq hcO.1⟩⟩
      · simp only [Bool.eq_false_iff.mpr hcO, Bool.false_eq_true, ↓reduceIte] at hsd; cases hsd
    obtain ⟨hcond, rfl⟩ := ite_some_eq_some hv
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hcond
    rcases hcond with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hILt, hCmpB⟩, hFixB⟩, hHL⟩, hEL⟩, hWr⟩, hSl⟩,
      hLimI⟩, hDstI⟩, hOpI⟩, hAll⟩
    refine ⟨Nat.pos_of_ne_zero hpre.1.1, Nat.le_of_not_lt hpre.1.2, hstT, hsw,
      by dsimp only; rw [hdstProp.1]; exact hdi, hda, rfl, hop, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      hILt, hnx, hdstProp.2, ?_, fun hf => by simp [hf], ?_, hHL, hEL, hWr, hSl,
      hLimI, hDstI, hOpI, ?_⟩
    · intro hc hEq; subst hEq
      simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq] at hCmpB
      exact ⟨hCmpB.1.1.2, hCmpB.1.1.1,
        fun sO hO => by dsimp only at hO; rw [hO] at hCmpB; exact bne_iff_ne.mp hCmpB.1.2,
        fun sL hL => by rw [hL] at hCmpB; exact bne_iff_ne.mp hCmpB.2⟩
    · intro sC cVal hEq; dsimp only at hEq; rw [hEq] at hFixB
      simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, Bool.not_eq_true'] at hFixB
      exact ⟨hFixB.1.1.1.1.1, hFixB.1.1.1.1.2,
        fun sO hO => by dsimp only at hO; rw [hO] at hFixB; exact bne_iff_ne.mp hFixB.1.1.1.2,
        hFixB.1.1.2, beq_const_eq hFixB.1.2, hFixB.2⟩
    · intro v hvL; have hP := memAllBelow_mp hAll v hvL
      simp only [Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq, Bool.and_eq_true] at hP
      rcases hP with (((h1 | h2) | h3) | h4) | h5
      · exact Or.inl h1
      · exact Or.inr (Or.inl h2)
      · right; right; left; cases hsd2 : sDstIdx? with
        | none => simp [hsd2] at h3
        | some sO => rw [hsd2] at h3; exact ⟨sO, rfl, beq_iff_eq.mp h3⟩
      · right; right; right; left
        cases hcf : (if isRotated = true then findConstFixup fn.numSlots.toNat st
            (liveIn.getD hdr #[]) (liveIn.getD exitOff #[]) sIdx sDstIdx? else none) with
        | none => rw [hcf] at h4; cases h4
        | some p => rw [hcf] at h4; exact ⟨p.1, p.2, rfl, beq_iff_eq.mp h4⟩
      · exact Or.inr (Or.inr (Or.inr (Or.inr h5)))
  | _ => simp [hnx] at hv

/-! ## 1. Straight-Line Symbolic Body Soundness -/
private def evalAddrSlotD (w : MemWidth) (addr : MemAddrSpec) (hi0 : ByteArray)
    (idxVal : UInt64) : UInt64 :=
  evalMemAddr w addr (getSlotD hi0 addr.sBase)
    (match addr.sOff? with | none => 0 | some sO => getSlotD hi0 sO) idxVal
private def evalOpValSlotD (w : MemWidth) (op : MemKernelOp) (sIdx : Slot)
    (hi0 mem0 : ByteArray) (hmem0 : mem0.size < USize.size) : UInt64 :=
  match op with
  | .memset (.const c) => c
  | .memset (.slot sV) => getSlotD hi0 sV
  | .memcpy src =>
    let a := (evalAddrSlotD w src hi0 (getSlotD hi0 sIdx)).toUSize
    if h : a.toNat + w.bytes ≤ mem0.size then loadWidthBA w mem0 a h hmem0 else 0
private def MemSymValSem (ns : Nat) (sIdx : Slot) (hi0 mem0 : ByteArray)
    (hmem0 : mem0.size < USize.size) : MemSymVal → UInt64 → Prop
  | .unk, _ => True
  | .init s, v => s.toNat < ns ∧ v = getSlotD hi0 s
  | .const c, v => v = c
  | .sub1Idx idx, v => idx.toNat < ns ∧ v = getSlotD hi0 idx - 1
  | .offIdx idx sOff? off32, v =>
    idx.toNat < ns ∧ match sOff? with
      | none => v = getSlotD hi0 idx
      | some sO => sO.toNat < ns ∧
        v = if off32 then (getSlotD hi0 sO + getSlotD hi0 idx) &&& 0xffffffff
            else getSlotD hi0 sO + getSlotD hi0 idx
  | .byteOff w idx sOff? off32 sub1, v =>
    idx.toNat < ns ∧ match sOff? with
      | none => v = (memSub1 sub1 (getSlotD hi0 idx)) <<< w.shift.toUInt64
      | some sO => sO.toNat < ns ∧
        v = (if off32 then (getSlotD hi0 sO + memSub1 sub1 (getSlotD hi0 idx)) &&& 0xffffffff
             else getSlotD hi0 sO + memSub1 sub1 (getSlotD hi0 idx)) <<< w.shift.toUInt64
  | .ptrAddr w idx addr sub1, v =>
    idx.toNat < ns ∧ addr.sBase.toNat < ns ∧ (∀ sO, addr.sOff? = some sO → sO.toNat < ns) ∧
      v = evalAddrSlotD w addr hi0 (memSub1 sub1 (getSlotD hi0 idx))
  | .loaded w src, v =>
    let a := (evalAddrSlotD w src hi0 (getSlotD hi0 sIdx)).toUSize
    ∃ h : a.toNat + w.bytes ≤ mem0.size, v = loadWidthBA w mem0 a h hmem0
  | .nextIdx idx idx32, v => idx.toNat < ns ∧ v = stepMemIdx idx32 (getSlotD hi0 idx)
private structure MemSymInv (ns : Nat) (sIdx : Slot) (hi0 mem0 : ByteArray)
    (hmem0 : mem0.size < USize.size) (st : MemSymState) (hi mem : ByteArray) : Prop where
  slotsSz : st.slots.size = ns
  wrSz : st.written.size = ns
  hiSz : hi.size = hi0.size
  memSz : mem.size = mem0.size
  noLd : st.hasLoad = false → NoLoaded st
  unwr : ∀ s : Slot, s.toNat < ns → st.written.getD s.toNat false = false →
    getSlotD hi s = getSlotD hi0 s
  sem : ∀ s : Slot, s.toNat < ns →
    MemSymValSem ns sIdx hi0 mem0 hmem0 (st.slots.getD s.toNat .unk) (getSlotD hi s)
  memInv :
    (st.stored = false → mem = mem0) ∧
    (st.stored = true → ∃ w dstIdx dstAddr op,
      st.storeWidth? = some w ∧ st.dstIdx? = some dstIdx ∧
      st.dstAddr? = some dstAddr ∧ st.op? = some op ∧
      let a := (evalAddrSlotD w dstAddr hi0 (memSub1 st.dstIdxSub1 (getSlotD hi0 dstIdx))).toUSize
      ∃ hfit : a.toNat + w.bytes ≤ mem0.size,
        mem = storeWidthBA w mem0 a (evalOpValSlotD w op sIdx hi0 mem0 hmem0) hfit hmem0)
private theorem initMemSymState_inv {ns : Nat} {sIdx : Slot} {hCmp? : Option Slot}
    {hi0 hi mem0 : ByteArray} (hnsLe : ns ≤ 65536) (hhiSz : hi.size = hi0.size)
    (hmem0 : mem0.size < USize.size)
    (hagree : ∀ s : Slot, s.toNat < ns → hCmp? ≠ some s → getSlotD hi s = getSlotD hi0 s) :
    MemSymInv ns sIdx hi0 mem0 hmem0 (initMemSymState ns hCmp?) hi mem0 := by
  have hbase : ∀ (s : Slot), s.toNat < ns → UInt16.ofNat s.toNat = s := fun s hs =>
    UInt16.toNat.inj (by rw [UInt16.toNat_ofNat', Nat.mod_eq_of_lt (by omega)])
  have hofSz : (Array.ofFn (n := ns) fun s => MemSymVal.init (UInt16.ofNat s.val)).size = ns :=
    Array.size_ofFn
  have hrepSz : (Array.replicate ns false).size = ns := Array.size_replicate
  have hnoLd0 : ∀ v w src,
      (Array.ofFn (n := ns) fun s => MemSymVal.init (UInt16.ofNat s.val)).getD v .unk ≠
        .loaded w src := fun _ _ _ hg => by rw [ofFn_init_getD] at hg; split at hg <;> cases hg
  have hplain : (∀ s : Slot, s.toNat < ns → getSlotD hi s = getSlotD hi0 s) →
      MemSymInv ns sIdx hi0 mem0 hmem0 (initMemSymState ns none) hi mem0 := fun hag =>
    ⟨hofSz, hrepSz, hhiSz, rfl, fun _ => hnoLd0, fun s hs _ => hag s hs, fun s hs => by
      unfold initMemSymState; dsimp only; rw [ofFn_init_getD]
      simp only [hs, ↓reduceIte, hbase s hs]; exact ⟨hs, hag s hs⟩,
      ⟨fun _ => rfl, fun h => by cases h⟩⟩
  cases hCmp? with
  | none => exact hplain fun s hs => hagree s hs (by simp)
  | some hcp =>
    unfold initMemSymState; by_cases hlt : hcp.toNat < ns
    · simp only [hlt, ↓reduceIte]
      refine ⟨by simp [Array.set!, Array.setIfInBounds, Array.size_set, hofSz, hlt],
        by simp [Array.set!, Array.setIfInBounds, Array.size_set, hrepSz, hlt], hhiSz, rfl,
        fun _ v w src hg => ?_, fun s hs hunwr => ?_, fun s hs => ?_,
        ⟨fun _ => rfl, fun h => by cases h⟩⟩
      · rw [array_getD_setBang _ _ _ _ _ (by omega)] at hg; split at hg; cases hg
        exact hnoLd0 v w src hg
      · rw [array_getD_setBang _ _ _ _ _ (by omega)] at hunwr
        have hne : s ≠ hcp := fun h => by subst h; simp at hunwr
        exact hagree s hs (fun h => hne (Option.some.inj h).symm)
      · rw [array_getD_setBang _ _ _ _ _ (by omega)]
        by_cases heq : s.toNat = hcp.toNat; · simp [heq, MemSymValSem]
        simp only [heq, ↓reduceIte]; rw [ofFn_init_getD]; simp only [hs, ↓reduceIte, hbase s hs]
        exact ⟨hs, hagree s hs (fun h => heq (congrArg UInt16.toNat (Option.some.inj h)).symm)⟩
    · simp only [hlt, ↓reduceIte]
      exact hplain fun s hs => hagree s hs (fun h => hlt (by cases h; exact hs))
private theorem resolveMemPtr?_sem {ns : Nat} {sIdx : Slot} {hi0 mem0 : ByteArray}
    {hmem0 : mem0.size < USize.size} {w : MemWidth} {sv : MemSymVal} {v : UInt64}
    {idx : Slot} {addr : MemAddrSpec} {sub1 : Bool}
    (hres : resolveMemPtr? w sv = some (idx, addr, sub1))
    (hsem : MemSymValSem ns sIdx hi0 mem0 hmem0 sv v) :
    idx.toNat < ns ∧ addr.sBase.toNat < ns ∧ (∀ sO, addr.sOff? = some sO → sO.toNat < ns) ∧
    v = evalAddrSlotD w addr hi0 (memSub1 sub1 (getSlotD hi0 idx)) := by
  unfold resolveMemPtr? at hres; split at hres
  · rename_i w' _ _ _; by_cases hw : (w' == w) = true; rotate_left; simp [hw] at hres
    simp only [hw, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hres
    obtain ⟨rfl, rfl, rfl⟩ := hres; cases memWidth_eq_of_beq hw; exact hsem
  · simp only [Option.some.injEq, Prod.mk.injEq] at hres; obtain ⟨rfl, rfl, rfl⟩ := hres
    rcases hsem with ⟨hidx, hb, hv⟩
    refine ⟨hidx, hb, (fun _ h => by cases h), ?_⟩
    unfold evalAddrSlotD evalMemAddr; dsimp only [memSub1]
    rw [hv, show MemWidth.w1.shift.toUInt64 = 0 from rfl, u64_shl0]
    exact UInt64.toNat.inj (by simp [UInt64.toNat_add])
  · cases hres
private theorem resolveIndexedAddr?_sem {ns : Nat} {sIdx : Slot} {hi0 hi mem0 : ByteArray}
    {hmem0 : mem0.size < USize.size} {st : MemSymState} {b i : Slot} {disp : UInt64}
    {idx : Slot} {addr : MemAddrSpec}
    (hinv : MemSymInv ns sIdx hi0 mem0 hmem0 st hi mem0)
    (hres : resolveIndexedAddr? st b i disp = some (idx, addr)) :
    b.toNat < ns ∧ i.toNat < ns ∧ idx.toNat < ns ∧ addr.sBase.toNat < ns ∧
    (∀ sO, addr.sOff? = some sO → sO.toNat < ns) ∧
    getSlotD hi b + getSlotD hi i + disp = evalAddrSlotD .w1 addr hi0 (getSlotD hi0 idx) ∧
    getSlotD hi b + (getSlotD hi i <<< 2) + disp =
      evalAddrSlotD .w4 addr hi0 (getSlotD hi0 idx) := by
  unfold resolveIndexedAddr? at hres
  cases hb : st.slots.getD b.toNat .unk <;> simp only [hb] at hres
  case init base =>
    have hbLt : b.toNat < ns := hinv.slotsSz ▸ getD_ne_unk_lt (by rw [hb]; intro h; cases h)
    have hsemB := hinv.sem b hbLt; rw [hb] at hsemB
    cases hi' : st.slots.getD i.toNat .unk <;> simp only [hi'] at hres
    case init idx' =>
      simp only [Option.some.injEq, Prod.mk.injEq] at hres; obtain ⟨rfl, rfl⟩ := hres
      have hiLt : i.toNat < ns := hinv.slotsSz ▸ getD_ne_unk_lt (by rw [hi']; intro h; cases h)
      have hsemI := hinv.sem i hiLt; rw [hi'] at hsemI
      refine ⟨hbLt, hiLt, hsemI.1, hsemB.1, (fun _ h => by cases h), ?_, ?_⟩ <;>
        (unfold evalAddrSlotD evalMemAddr; dsimp only; rw [hsemB.2, hsemI.2]
         first | rw [show MemWidth.w1.shift.toUInt64 = 0 from rfl, u64_shl0] | rfl)
    case offIdx idx' sOff? off32 =>
      simp only [Option.some.injEq, Prod.mk.injEq] at hres; obtain ⟨rfl, rfl⟩ := hres
      have hiLt : i.toNat < ns := hinv.slotsSz ▸ getD_ne_unk_lt (by rw [hi']; intro h; cases h)
      have hsemI := hinv.sem i hiLt; rw [hi'] at hsemI
      cases sOff? with
      | none =>
        refine ⟨hbLt, hiLt, hsemI.1, hsemB.1, (fun _ h => by cases h), ?_, ?_⟩ <;>
          (unfold evalAddrSlotD evalMemAddr; dsimp only; rw [hsemB.2, hsemI.2]
           first | rw [show MemWidth.w1.shift.toUInt64 = 0 from rfl, u64_shl0] | rfl)
      | some sO =>
        refine ⟨hbLt, hiLt, hsemI.1, hsemB.1, (fun _ h => by cases h; exact hsemI.2.1), ?_, ?_⟩ <;>
          (unfold evalAddrSlotD evalMemAddr; dsimp only; rw [hsemB.2, hsemI.2.2]
           first | rw [show MemWidth.w1.shift.toUInt64 = 0 from rfl, u64_shl0] | rfl)
    all_goals cases hres
  all_goals cases hres
section SymExec
variable {P : Prog} {ns : Nat} {sIdx : Slot} {hi0 hi mem0 mem : ByteArray}
  {st st' : MemSymState} {pc : USize}
private theorem memSymInv_setSlot {hmem0 : mem0.size < USize.size} {d : Slot} {sv : MemSymVal}
    {v : UInt64} (hns : ns * 8 ≤ hi0.size) (hhi0 : hi0.size < USize.size)
    (hinv : MemSymInv ns sIdx hi0 mem0 hmem0 st hi mem) (hset : st.setSlot d sv = some st')
    (hnl : st'.hasLoad = false → ∀ w src, sv ≠ .loaded w src)
    (hsemV : MemSymValSem ns sIdx hi0 mem0 hmem0 sv v) :
    let hd : Frame.SlotOk hi d := slotOk_of_lt (hinv.hiSz.symm ▸ hns)
      (setSlot_props ⟨hinv.slotsSz, hinv.wrSz⟩ hset).1
    MemSymInv ns sIdx hi0 mem0 hmem0 st' (Frame.set hi d v hd (hinv.hiSz.symm ▸ hhi0)) mem := by
  obtain ⟨hdLt, hs1, hs2, hhl, hst, hsw, hdi, hda, hds, hop, hgS, hgW⟩ :=
    setSlot_props ⟨hinv.slotsSz, hinv.wrSz⟩ hset
  have hhi : hi.size < USize.size := hinv.hiSz.symm ▸ hhi0
  have hd : Frame.SlotOk hi d := slotOk_of_lt (hinv.hiSz.symm ▸ hns) hdLt
  refine ⟨hs1, hs2, (Frame.set_size ..).trans hinv.hiSz, hinv.memSz,
    fun hhlF u w src hget => ?_, fun s hs hunwr => ?_, fun s hs => ?_,
    ⟨fun hf => hinv.memInv.1 (hst.symm.trans hf),
      fun ht => by rw [hsw, hdi, hda, hds, hop]; exact hinv.memInv.2 (hst.symm.trans ht)⟩⟩
  · rw [hgS] at hget; split at hget
    · exact hnl hhlF w src hget
    · exact hinv.noLd (hhl.symm.trans hhlF) u w src hget
  · rw [hgW] at hunwr; have hne : s ≠ d := fun heq => by subst heq; simp at hunwr
    simp only [show s.toNat ≠ d.toNat from fun h => hne (UInt16.toNat.inj h), ↓reduceIte] at hunwr
    rw [getSlotD_set hd hhi]; simp only [hne, ↓reduceIte]; exact hinv.unwr s hs hunwr
  · rw [hgS, getSlotD_set hd hhi]; by_cases heq : s = d
    · subst heq; simp only [↓reduceIte]; exact hsemV
    · simp only [heq, show s.toNat ≠ d.toNat from fun h => heq (UInt16.toNat.inj h), ↓reduceIte]
      exact hinv.sem s hs
private theorem memSymInv_reg_step {d : Slot} {sv : MemSymVal} {v : UInt64} {ins : Instr}
    (hns : ns * 8 ≤ hi0.size) (hhi0 : hi0.size < USize.size) (hmem0 : mem0.size < USize.size)
    (hpc : pc.toNat < P.code.size) (hcode : P.code[pc.toNat]'hpc = ins)
    (hcr : isCallOrRet ins = false) (hinv : MemSymInv ns sIdx hi0 mem0 hmem0 st hi mem)
    (hset : st.setSlot d sv = some st')
    (hnl : st'.hasLoad = false → ∀ w src, sv ≠ .loaded w src)
    (hsemV : MemSymValSem ns sIdx hi0 mem0 hmem0 sv v)
    (hins : VM.InstrSafe P ⟨pc, hi, mem, [], 0⟩ ins)
    (haux : ∀ (hd : Frame.SlotOk hi d) (hmem : mem.size < USize.size) (hhi : hi.size < USize.size),
      vmStep0 P pc hi mem hmem hhi ins hins =
        .next (pc + 1) (Frame.set hi d v hd hhi) mem ⟨[], [], 0, 0⟩) :
    ∃ hi' mem', LocalSteps P pc hi mem (pc + 1) hi' mem' ∧
      MemSymInv ns sIdx hi0 mem0 hmem0 st' hi' mem' := by
  have hd := slotOk_of_lt (hinv.hiSz.symm ▸ hns) (setSlot_props ⟨hinv.slotsSz, hinv.wrSz⟩ hset).1
  exact ⟨Frame.set hi d v hd (hinv.hiSz.symm ▸ hhi0), mem,
    .one hpc (hinv.memSz.symm ▸ hmem0) (hinv.hiSz.symm ▸ hhi0) hcode hcr hins
      (haux hd (hinv.memSz.symm ▸ hmem0) (hinv.hiSz.symm ▸ hhi0)),
    memSymInv_setSlot hns hhi0 hinv hset hnl hsemV⟩
private theorem exec_scale_step {d a : Slot} {w : MemWidth} {ins : Instr}
    (hns : ns * 8 ≤ hi0.size) (hhi0 : hi0.size < USize.size) (hmem0 : mem0.size < USize.size)
    (hpc : pc.toNat < P.code.size) (hcode : P.code[pc.toNat]'hpc = ins)
    (hcr : isCallOrRet ins = false) (hinv : MemSymInv ns sIdx hi0 mem0 hmem0 st hi mem)
    (hmk : ∀ (hd : Frame.SlotOk hi d) (_ : Frame.SlotOk hi a) (hmem : mem.size < USize.size)
        (hhi : hi.size < USize.size),
      ∃ hins : VM.InstrSafe P ⟨pc, hi, mem, [], 0⟩ ins,
        vmStep0 P pc hi mem hmem hhi ins hins =
          .next (pc + 1) (Frame.set hi d (getSlotD hi a <<< w.shift.toUInt64) hd hhi)
            mem ⟨[], [], 0, 0⟩)
    (hinner : (match st.slots.getD a.toNat .unk with
      | .init idx => st.setSlot d (.byteOff w idx none false false)
      | .sub1Idx idx => st.setSlot d (.byteOff w idx none false true)
      | .offIdx idx sOff? off32 => st.setSlot d (.byteOff w idx sOff? off32 false)
      | _ => none) = some st') :
    ∃ hi' mem', LocalSteps P pc hi mem (pc + 1) hi' mem' ∧
      MemSymInv ns sIdx hi0 mem0 hmem0 st' hi' mem' := by
  have hnsHi : ns * 8 ≤ hi.size := hinv.hiSz.symm ▸ hns
  let Goal := ∃ hi' mem', LocalSteps P pc hi mem (pc + 1) hi' mem' ∧
    MemSymInv ns sIdx hi0 mem0 hmem0 st' hi' mem'
  have go : ∀ {sv}, st.slots.getD a.toNat .unk ≠ .unk → st.setSlot d sv = some st' →
      MemSymValSem ns sIdx hi0 mem0 hmem0 sv (getSlotD hi a <<< w.shift.toUInt64) →
      (st'.hasLoad = false → ∀ w' src', sv ≠ .loaded w' src') → Goal := fun hne hset hsem hnl => by
    obtain ⟨hins, haux⟩ := hmk (slotOk_of_lt hnsHi (setSlot_props ⟨hinv.slotsSz, hinv.wrSz⟩ hset).1)
      (slotOk_of_lt hnsHi (hinv.slotsSz ▸ getD_ne_unk_lt hne))
      (hinv.memSz.symm ▸ hmem0) (hinv.hiSz.symm ▸ hhi0)
    exact memSymInv_reg_step hns hhi0 hmem0 hpc hcode hcr hinv hset hnl hsem hins
      (fun _ _ _ => haux)
  cases hv : st.slots.getD a.toNat .unk with
  | init _ =>
    simp only [hv] at hinner
    have hA := hinv.sem a (hinv.slotsSz ▸ getD_ne_unk_lt (by rw [hv]; intro h; cases h))
    rw [hv] at hA
    exact go (by rw [hv]; intro h; cases h) hinner ⟨hA.1, by rw [hA.2]; rfl⟩
      (fun _ _ _ h => by cases h)
  | sub1Idx _ =>
    simp only [hv] at hinner
    have hA := hinv.sem a (hinv.slotsSz ▸ getD_ne_unk_lt (by rw [hv]; intro h; cases h))
    rw [hv] at hA
    exact go (by rw [hv]; intro h; cases h) hinner ⟨hA.1, by rw [hA.2]; rfl⟩
      (fun _ _ _ h => by cases h)
  | offIdx _ sOff? _ =>
    simp only [hv] at hinner
    have hA := hinv.sem a (hinv.slotsSz ▸ getD_ne_unk_lt (by rw [hv]; intro h; cases h))
    rw [hv] at hA
    exact go (by rw [hv]; intro h; cases h) hinner
      (by cases sOff? with
        | none => exact ⟨hA.1, by rw [hA.2]; rfl⟩
        | some _ => exact ⟨hA.1, hA.2.1, by rw [hA.2.2]; rfl⟩)
      (fun _ _ _ h => by cases h)
  | _ => simp [hv] at hinner
private theorem exec_addM_step {d a b : Slot} {mask : UInt64}
    (hns : ns * 8 ≤ hi0.size) (hhi0 : hi0.size < USize.size) (hmem0 : mem0.size < USize.size)
    (hpc : pc.toNat < P.code.size) (hcode : P.code[pc.toNat]'hpc = .addM d a b mask)
    (hinv : MemSymInv ns sIdx hi0 mem0 hmem0 st hi mem)
    (hstep : stepMemSym sIdx st (.addM d a b mask) = some st') :
    ∃ hi' mem', LocalSteps P pc hi mem (pc + 1) hi' mem' ∧
      MemSymInv ns sIdx hi0 mem0 hmem0 st' hi' mem' := by
  have hnsHi : ns * 8 ≤ hi.size := hinv.hiSz.symm ▸ hns
  let Goal := ∃ hi' mem', LocalSteps P pc hi mem (pc + 1) hi' mem' ∧
    MemSymInv ns sIdx hi0 mem0 hmem0 st' hi' mem'
  have goAdd : ∀ {sv}, a.toNat < ns → b.toNat < ns → st.setSlot d sv = some st' →
      (st'.hasLoad = false → ∀ w' src', sv ≠ .loaded w' src') →
      MemSymValSem ns sIdx hi0 mem0 hmem0 sv ((getSlotD hi a + getSlotD hi b) &&& mask) → Goal :=
    fun haLt hbLt hset hnl hsem =>
      memSymInv_reg_step hns hhi0 hmem0 hpc hcode rfl hinv hset hnl hsem
        ⟨slotOk_of_lt hnsHi (setSlot_props ⟨hinv.slotsSz, hinv.wrSz⟩ hset).1,
         slotOk_of_lt hnsHi haLt, slotOk_of_lt hnsHi hbLt⟩
        (fun _ _ hhi' => by
          dsimp only [vmStep0, VM.stepSafeAux]
          rw [← getSlotD_eq (slotOk_of_lt hnsHi haLt) hhi',
            ← getSlotD_eq (slotOk_of_lt hnsHi hbLt) hhi'])
  have haddBO : ∀ (s1 s2 base : Slot) (w : MemWidth) (idx : Slot) (sOff? : Option Slot)
      (off32 sub1 : Bool), mask = 0xffffffffffffffff → st.slots.getD s1.toNat .unk = .init base →
      st.slots.getD s2.toNat .unk = .byteOff w idx sOff? off32 sub1 →
      (s1 = a ∧ s2 = b ∨ s1 = b ∧ s2 = a) →
      st.setSlot d (.ptrAddr w idx { sBase := base, sOff? := sOff?, off32 := off32, disp := 0 }
          sub1) =
        some st' → Goal := fun s1 s2 base w idx sOff? off32 sub1 hmEq h1 h2 hor hset => by
    have h1L : s1.toNat < ns := hinv.slotsSz ▸ getD_ne_unk_lt (by rw [h1]; intro h; cases h)
    have h2L : s2.toNat < ns := hinv.slotsSz ▸ getD_ne_unk_lt (by rw [h2]; intro h; cases h)
    have hS1 := hinv.sem s1 h1L; rw [h1] at hS1; have hS2 := hinv.sem s2 h2L; rw [h2] at hS2
    have hab : a.toNat < ns ∧ b.toNat < ns ∧
        getSlotD hi a + getSlotD hi b = getSlotD hi s1 + getSlotD hi s2 := by
      rcases hor with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨h1L, h2L, rfl⟩
      · exact ⟨h2L, h1L, UInt64.add_comm ..⟩
    refine goAdd hab.1 hab.2.1 hset (fun _ _ _ h => by cases h) ?_
    rw [hmEq, u64_and_all1]; cases sOff? with
    | none => exact ⟨hS2.1, hS1.1, (fun _ h => by cases h), by
        unfold evalAddrSlotD evalMemAddr; rw [hab.2.2, hS1.2, hS2.2]; simp⟩
    | some _ => exact ⟨hS2.1, hS1.1, (fun _ h => by cases h; exact hS2.2.1), by
        unfold evalAddrSlotD evalMemAddr; rw [hab.2.2, hS1.2, hS2.2.2]; simp⟩
  have haddII : ∀ (sA sB : Slot) (off32 : Bool),
      mask = (if off32 then 0xffffffff else 0xffffffffffffffff) →
      st.slots.getD a.toNat .unk = .init sA → st.slots.getD b.toNat .unk = .init sB →
      (if sB == sIdx && sA != sIdx then st.setSlot d (.offIdx sIdx (some sA) off32)
       else if sA == sIdx && sB != sIdx then st.setSlot d (.offIdx sIdx (some sB) off32)
       else none) = some st' → Goal := fun sA sB off32 hmEq hva hvb hst => by
    have haLt : a.toNat < ns := hinv.slotsSz ▸ getD_ne_unk_lt (by rw [hva]; intro h; cases h)
    have hbLt : b.toNat < ns := hinv.slotsSz ▸ getD_ne_unk_lt (by rw [hvb]; intro h; cases h)
    have hA := hinv.sem a haLt; rw [hva] at hA; have hB := hinv.sem b hbLt; rw [hvb] at hB
    by_cases hc1 : (sB == sIdx && sA != sIdx) = true
    · simp only [hc1, ↓reduceIte] at hst; cases beq_iff_eq.mp (Bool.and_eq_true .. |>.mp hc1).1
      exact goAdd haLt hbLt hst (fun _ _ _ h => by cases h)
        ⟨hB.1, hA.1, by rw [hA.2, hB.2, hmEq]; cases off32 <;> simp [u64_and_all1]⟩
    by_cases hc2 : (sA == sIdx && sB != sIdx) = true; rotate_left; simp [hc1, hc2] at hst
    simp only [hc1, hc2, Bool.false_eq_true, ↓reduceIte] at hst
    cases beq_iff_eq.mp (Bool.and_eq_true .. |>.mp hc2).1
    exact goAdd haLt hbLt hst (fun _ _ _ h => by cases h)
      ⟨hA.1, hB.1, by
        rw [hA.2, hB.2, UInt64.add_comm, hmEq]; cases off32 <;> simp [u64_and_all1]⟩
  unfold stepMemSym at hstep; dsimp only at hstep
  by_cases hm64 : (mask == 0xffffffffffffffff) = true
  · simp only [hm64, ↓reduceIte] at hstep; have hmEq := beq_iff_eq.mp hm64
    cases hva : st.slots.getD a.toNat .unk <;> cases hvb : st.slots.getD b.toNat .unk <;>
      simp only [hva, hvb] at hstep
    case init.byteOff base w idx sOff? off32 sub1 =>
      exact haddBO a b base w idx sOff? off32 sub1 hmEq hva hvb (Or.inl ⟨rfl, rfl⟩) hstep
    case byteOff.init w idx sOff? off32 sub1 base =>
      exact haddBO b a base w idx sOff? off32 sub1 hmEq hvb hva (Or.inr ⟨rfl, rfl⟩) hstep
    case init.init sA sB => exact haddII sA sB false hmEq hva hvb hstep
    all_goals cases hstep
  by_cases hm32 : (mask == 0xffffffff) = true; rotate_left; simp [hm64, hm32] at hstep
  simp only [hm64, hm32, Bool.false_eq_true, ↓reduceIte] at hstep
  cases hva : st.slots.getD a.toNat .unk <;> cases hvb : st.slots.getD b.toNat .unk <;>
    simp only [hva, hvb] at hstep
  case init.init sA sB => exact haddII sA sB true (beq_iff_eq.mp hm32) hva hvb hstep
  all_goals cases hstep
private theorem exec_addI_step {d a : Slot} {imm mask : UInt64}
    (hns : ns * 8 ≤ hi0.size) (hhi0 : hi0.size < USize.size) (hmem0 : mem0.size < USize.size)
    (hpc : pc.toNat < P.code.size) (hcode : P.code[pc.toNat]'hpc = .addI d a imm mask)
    (hinv : MemSymInv ns sIdx hi0 mem0 hmem0 st hi mem)
    (hstep : stepMemSym sIdx st (.addI d a imm mask) = some st') :
    ∃ hi' mem', LocalSteps P pc hi mem (pc + 1) hi' mem' ∧
      MemSymInv ns sIdx hi0 mem0 hmem0 st' hi' mem' := by
  have hnsHi : ns * 8 ≤ hi.size := hinv.hiSz.symm ▸ hns
  unfold stepMemSym at hstep; dsimp only at hstep
  by_cases hinc : (imm == 1 && (mask == 0xffffffffffffffff || mask == 0xffffffff)) = true
  · simp only [hinc, ↓reduceIte] at hstep
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hinc; obtain ⟨rfl, hm⟩ := hinc
    cases hva : st.slots.getD a.toNat .unk with
    | init idx =>
      simp only [hva] at hstep
      have haLt : a.toNat < ns := hinv.slotsSz ▸ getD_ne_unk_lt (by rw [hva]; intro h; cases h)
      have hA := hinv.sem a haLt; rw [hva] at hA
      have hstepEq : (getSlotD hi0 idx + 1) &&& mask =
          stepMemIdx (mask == 0xffffffff) (getSlotD hi0 idx) := by
        rcases hm with rfl | rfl; · unfold stepMemIdx; rw [u64_and_all1]; rfl
        rfl
      refine memSymInv_reg_step (v := (getSlotD hi0 idx + 1) &&& mask) hns hhi0 hmem0 hpc hcode rfl
        hinv hstep (fun _ _ _ h => by cases h) ⟨hA.1, hstepEq⟩
        ⟨slotOk_of_lt hnsHi (setSlot_props ⟨hinv.slotsSz, hinv.wrSz⟩ hstep).1,
         slotOk_of_lt hnsHi haLt⟩ (fun _ _ hhi' => by
          dsimp only [vmStep0, VM.stepSafeAux]
          rw [← getSlotD_eq (slotOk_of_lt hnsHi haLt) hhi', hA.2])
    | _ => simp [hva] at hstep
  simp only [Bool.eq_false_iff.mpr hinc, Bool.false_eq_true, ↓reduceIte] at hstep
  by_cases hm64 : (mask == 0xffffffffffffffff) = true; rotate_left; simp [hm64] at hstep
  simp only [hm64, ↓reduceIte] at hstep; have hmEq := beq_iff_eq.mp hm64
  cases hva : st.slots.getD a.toNat .unk with
  | ptrAddr w idx addr sub1 =>
    simp only [hva] at hstep
    have haLt : a.toNat < ns := hinv.slotsSz ▸ getD_ne_unk_lt (by rw [hva]; intro h; cases h)
    have hA := hinv.sem a haLt; rw [hva] at hA
    refine memSymInv_reg_step (v := getSlotD hi a + imm) hns hhi0 hmem0 hpc hcode rfl hinv hstep
      (fun _ _ _ h => by cases h)
      ⟨hA.1, hA.2.1, hA.2.2.1, by
        rw [hA.2.2.2]; unfold evalAddrSlotD evalMemAddr; simp [UInt64.add_assoc]⟩
      ⟨slotOk_of_lt hnsHi (setSlot_props ⟨hinv.slotsSz, hinv.wrSz⟩ hstep).1,
       slotOk_of_lt hnsHi haLt⟩ (fun _ _ hhi' => by
        dsimp only [vmStep0, VM.stepSafeAux]
        rw [← getSlotD_eq (slotOk_of_lt hnsHi haLt) hhi', hmEq, u64_and_all1])
  | _ => simp [hva] at hstep
private theorem exec_subI_step {d a : Slot} {imm mask : UInt64}
    (hns : ns * 8 ≤ hi0.size) (hhi0 : hi0.size < USize.size) (hmem0 : mem0.size < USize.size)
    (hpc : pc.toNat < P.code.size) (hcode : P.code[pc.toNat]'hpc = .subI d a imm mask)
    (hinv : MemSymInv ns sIdx hi0 mem0 hmem0 st hi mem)
    (hstep : stepMemSym sIdx st (.subI d a imm mask) = some st') :
    ∃ hi' mem', LocalSteps P pc hi mem (pc + 1) hi' mem' ∧
      MemSymInv ns sIdx hi0 mem0 hmem0 st' hi' mem' := by
  have hnsHi : ns * 8 ≤ hi.size := hinv.hiSz.symm ▸ hns
  unfold stepMemSym at hstep; dsimp only at hstep
  by_cases hc : (imm == 1 && mask == 0xffffffffffffffff) = true; rotate_left; simp [hc] at hstep
  simp only [hc, ↓reduceIte] at hstep
  simp only [Bool.and_eq_true, beq_iff_eq] at hc; obtain ⟨rfl, rfl⟩ := hc
  cases hva : st.slots.getD a.toNat .unk with
  | init idx =>
    simp only [hva] at hstep
    have haLt : a.toNat < ns := hinv.slotsSz ▸ getD_ne_unk_lt (by rw [hva]; intro h; cases h)
    have hA := hinv.sem a haLt; rw [hva] at hA
    refine memSymInv_reg_step (v := getSlotD hi0 idx - 1) hns hhi0 hmem0 hpc hcode rfl hinv hstep
      (fun _ _ _ h => by cases h) ⟨hA.1, rfl⟩
      ⟨slotOk_of_lt hnsHi (setSlot_props ⟨hinv.slotsSz, hinv.wrSz⟩ hstep).1,
       slotOk_of_lt hnsHi haLt⟩ (fun _ _ hhi' => by
        dsimp only [vmStep0, VM.stepSafeAux]
        rw [← getSlotD_eq (slotOk_of_lt hnsHi haLt) hhi', hA.2, u64_and_all1])
  | _ => simp [hva] at hstep
private theorem exec_ld_step {d : Slot} {w : MemWidth} {mask : UInt64} {ins : Instr}
    {res? : Option (Slot × MemAddrSpec × Bool)} {f : MemAddrSpec → MemAddrSpec}
    (hns : ns * 8 ≤ hi0.size) (hhi0 : hi0.size < USize.size) (hmem0 : mem0.size < USize.size)
    (hpc : pc.toNat < P.code.size) (hcode : P.code[pc.toNat]'hpc = ins)
    (hcr : isCallOrRet ins = false) (hinv : MemSymInv ns sIdx hi0 mem0 hmem0 st hi mem)
    (hres : (if !st.stored && !st.hasLoad && mask == w.loadMask then
        match res? with
        | some (idx, addr, false) =>
          if idx == sIdx then MemSymState.setSlot { st with hasLoad := true } d (.loaded w (f addr))
          else none
        | _ => none else none) = some st')
    (hldFit : ∀ wL srcL, st.hasLoad = false → st'.hasLoad = true → AllLoadedEq st' wL srcL →
      (evalAddrSlotD wL srcL hi0 (getSlotD hi0 sIdx)).toUSize.toNat + wL.bytes ≤ mem0.size)
    (hvm : ∀ addr, st.stored = false → res? = some (sIdx, addr, false) →
      ∀ (hd : Frame.SlotOk hi d) (hmem : mem.size < USize.size) (hhi : hi.size < USize.size)
        (hfit : (evalAddrSlotD w (f addr) hi0 (getSlotD hi0 sIdx)).toUSize.toNat +
          w.bytes ≤ mem.size),
      ∃ hins : VM.InstrSafe P ⟨pc, hi, mem, [], 0⟩ ins,
        vmStep0 P pc hi mem hmem hhi ins hins = .next (pc + 1)
          (Frame.set hi d (loadWidthBA w mem
            (evalAddrSlotD w (f addr) hi0 (getSlotD hi0 sIdx)).toUSize hfit hmem &&& mask) hd hhi)
          mem ⟨[], [], 0, 0⟩) :
    ∃ hi' mem', LocalSteps P pc hi mem (pc + 1) hi' mem' ∧
      MemSymInv ns sIdx hi0 mem0 hmem0 st' hi' mem' := by
  by_cases hc : (!st.stored && !st.hasLoad && mask == w.loadMask) = true
  rotate_left; simp [hc] at hres
  simp only [hc, ↓reduceIte] at hres
  simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hc
  obtain ⟨⟨hst0, hhl0⟩, hmask⟩ := hc
  cases hr : res? with
  | none => rw [hr] at hres; cases hres
  | some p =>
    rcases p with ⟨idx, addr, sub1⟩; simp only [hr] at hres
    cases sub1 with
    | true => cases hres
    | false =>
      by_cases hiq : (idx == sIdx) = true; rotate_left; simp [hiq] at hres
      simp only [hiq, ↓reduceIte] at hres; cases beq_iff_eq.mp hiq
      obtain ⟨hdLt, _, _, hhl1, _, _, _, _, _, _, hgS, _⟩ :=
        setSlot_props (st := { st with hasLoad := true }) ⟨hinv.slotsSz, hinv.wrSz⟩ hres
      have hfit0 := hldFit w (f addr) hhl0 hhl1 (fun u w' src' hg => by
        rw [hgS] at hg; split at hg
        · cases hg; exact ⟨rfl, rfl⟩
        · exact absurd hg (hinv.noLd hhl0 u w' src'))
      have hmEq : mem = mem0 := hinv.memInv.1 hst0
      have hhi : hi.size < USize.size := hinv.hiSz.symm ▸ hhi0
      have hmem : mem.size < USize.size := hinv.memSz.symm ▸ hmem0
      have hd : Frame.SlotOk hi d := slotOk_of_lt (hinv.hiSz.symm ▸ hns) hdLt
      obtain ⟨hins, hstep⟩ := hvm addr hst0 hr hd hmem hhi (hmEq ▸ hfit0)
      have hinv1 : MemSymInv ns sIdx hi0 mem0 hmem0 { st with hasLoad := true } hi mem :=
        ⟨hinv.slotsSz, hinv.wrSz, hinv.hiSz, hinv.memSz, (fun hf => by cases hf),
         hinv.unwr, hinv.sem, hinv.memInv⟩
      have hval : loadWidthBA w mem _ (hmEq ▸ hfit0) hmem &&& mask =
          loadWidthBA w mem0 _ hfit0 hmem0 := by rw [hmask, loadWidthBA_mask]; subst hmEq; rfl
      exact ⟨Frame.set hi d _ hd hhi, mem, .one hpc hmem hhi hcode hcr hins hstep,
        memSymInv_setSlot hns hhi0 hinv1 hres (fun hf => absurd hhl1 (by simp [hf]))
          ⟨hfit0, hval⟩⟩
private theorem exec_ld_idx_step {d : Slot} {w : MemWidth} {mask : UInt64} {ins : Instr}
    {res? : Option (Slot × MemAddrSpec)}
    (hns : ns * 8 ≤ hi0.size) (hhi0 : hi0.size < USize.size) (hmem0 : mem0.size < USize.size)
    (hpc : pc.toNat < P.code.size) (hcode : P.code[pc.toNat]'hpc = ins)
    (hcr : isCallOrRet ins = false) (hinv : MemSymInv ns sIdx hi0 mem0 hmem0 st hi mem)
    (hres : (if !st.stored && !st.hasLoad && mask == w.loadMask then
        match res? with
        | some (idx, addr) =>
          if idx == sIdx then MemSymState.setSlot { st with hasLoad := true } d (.loaded w addr)
          else none
        | none => none else none) = some st')
    (hldFit : ∀ wL srcL, st.hasLoad = false → st'.hasLoad = true → AllLoadedEq st' wL srcL →
      (evalAddrSlotD wL srcL hi0 (getSlotD hi0 sIdx)).toUSize.toNat + wL.bytes ≤ mem0.size)
    (hvm : ∀ addr, st.stored = false → res? = some (sIdx, addr) →
      ∀ (hd : Frame.SlotOk hi d) (hmem : mem.size < USize.size) (hhi : hi.size < USize.size)
        (hfit : (evalAddrSlotD w addr hi0 (getSlotD hi0 sIdx)).toUSize.toNat +
          w.bytes ≤ mem.size),
      ∃ hins : VM.InstrSafe P ⟨pc, hi, mem, [], 0⟩ ins,
        vmStep0 P pc hi mem hmem hhi ins hins = .next (pc + 1)
          (Frame.set hi d (loadWidthBA w mem
            (evalAddrSlotD w addr hi0 (getSlotD hi0 sIdx)).toUSize hfit hmem &&& mask) hd hhi)
          mem ⟨[], [], 0, 0⟩) :
    ∃ hi' mem', LocalSteps P pc hi mem (pc + 1) hi' mem' ∧
      MemSymInv ns sIdx hi0 mem0 hmem0 st' hi' mem' :=
  exec_ld_step (res? := res?.map fun p => (p.1, p.2, false)) (f := id)
    hns hhi0 hmem0 hpc hcode hcr hinv (by cases res? <;> exact hres) hldFit
    (fun addr hst0 hr => by
      cases h : res? with
      | none => simp [h] at hr
      | some p =>
        simp [h] at hr; rcases p with ⟨i, a⟩; obtain ⟨rfl, rfl⟩ := hr; exact hvm a hst0 h)
private theorem exec_st_step {v : Slot} {w : MemWidth} {ins : Instr}
    {res? : Option (Slot × MemAddrSpec × Bool)} {f : MemAddrSpec → MemAddrSpec}
    (hhi0 : hi0.size < USize.size) (hmem0 : mem0.size < USize.size)
    (hpc : pc.toNat < P.code.size) (hcode : P.code[pc.toNat]'hpc = ins)
    (hcr : isCallOrRet ins = false) (hinv : MemSymInv ns sIdx hi0 mem0 hmem0 st hi mem)
    (hres : (match res? with
      | some (idx, addr, sub1) => stepMemStore st w idx (f addr) v sub1 | none => none) = some st')
    (hstFit : ∀ wS dstIdx dstAddr sub1 op, st.stored = false → st'.stored = true →
      st'.storeWidth? = some wS → st'.dstIdx? = some dstIdx →
      st'.dstAddr? = some dstAddr → st'.dstIdxSub1 = sub1 → st'.op? = some op →
      (evalAddrSlotD wS dstAddr hi0 (memSub1 sub1 (getSlotD hi0 dstIdx))).toUSize.toNat +
        wS.bytes ≤ mem0.size)
    (hvm : ∀ idx addr sub1, st.stored = false → res? = some (idx, addr, sub1) → v.toNat < ns →
      ∀ (hmem : mem.size < USize.size) (hhi : hi.size < USize.size)
        (hfit : (evalAddrSlotD w (f addr) hi0 (memSub1 sub1 (getSlotD hi0 idx))).toUSize.toNat +
          w.bytes ≤ mem.size),
      ∃ hins : VM.InstrSafe P ⟨pc, hi, mem, [], 0⟩ ins,
        vmStep0 P pc hi mem hmem hhi ins hins = .next (pc + 1) hi
          (storeWidthBA w mem
            (evalAddrSlotD w (f addr) hi0 (memSub1 sub1 (getSlotD hi0 idx))).toUSize
            (getSlotD hi v) hfit hmem) ⟨[], [], 0, 0⟩) :
    ∃ hi' mem', LocalSteps P pc hi mem (pc + 1) hi' mem' ∧
      MemSymInv ns sIdx hi0 mem0 hmem0 st' hi' mem' := by
  cases hr : res? with
  | none => rw [hr] at hres; cases hres
  | some p =>
    rcases p with ⟨idx, addr, sub1⟩; simp only [hr] at hres
    obtain ⟨hst0, hst1, hsl, hwr, hhl, hsw, hdi, hda, hds, op, hop, hmatch⟩ :=
      stepMemStore_props hres
    have hmEq : mem = mem0 := hinv.memInv.1 hst0
    have hhi : hi.size < USize.size := hinv.hiSz.symm ▸ hhi0
    have hmem : mem.size < USize.size := hinv.memSz.symm ▸ hmem0
    have hvLt : v.toNat < ns :=
      hinv.slotsSz ▸ getD_ne_unk_lt (fun hu => by rw [hu] at hmatch; exact hmatch)
    have hfit0 := hstFit w idx (f addr) sub1 op hst0 hst1 hsw hdi hda hds hop
    have hvEq : getSlotD hi v = evalOpValSlotD w op sIdx hi0 mem0 hmem0 := by
      have hsemV := hinv.sem v hvLt
      cases hv : st.slots.getD v.toNat .unk with
      | init _ => rw [hv] at hmatch hsemV; rw [hmatch.2]; exact hsemV.2
      | const _ => rw [hv] at hmatch hsemV; rw [hmatch.2]; exact hsemV
      | loaded _ _ =>
        rw [hv] at hmatch hsemV; obtain ⟨_, rfl, rfl⟩ := hmatch; obtain ⟨hfitS, hvS⟩ := hsemV
        unfold evalOpValSlotD; simp only [hfitS, ↓reduceDIte]; exact hvS
      | _ => rw [hv] at hmatch; exact False.elim hmatch
    obtain ⟨hins, hstep⟩ := hvm idx addr sub1 hst0 hr hvLt hmem hhi (hmEq ▸ hfit0)
    have hmemEq' : storeWidthBA w mem _ (getSlotD hi v) (hmEq ▸ hfit0) hmem =
        storeWidthBA w mem0 _ (evalOpValSlotD w op sIdx hi0 mem0 hmem0) hfit0 hmem0 := by
      subst hmEq; rw [hvEq]
    exact ⟨hi, _, .one hpc hmem hhi hcode hcr hins hstep,
      hsl ▸ hinv.slotsSz, hwr ▸ hinv.wrSz, hinv.hiSz, (storeWidthBA_size ..).trans hinv.memSz,
      fun hf u w' src' => hsl ▸ hinv.noLd (hhl.symm.trans hf) u w' src',
      fun s hs hunwr => hinv.unwr s hs (hwr ▸ hunwr), fun s hs => hsl ▸ hinv.sem s hs,
      ⟨fun hf => absurd hst1 (by simp [hf]),
       fun _ => ⟨w, idx, f addr, op, hsw, hdi, hda, hop, hds ▸ hfit0,
         by cases hds; exact hmemEq'⟩⟩⟩
private theorem exec_st_idx_step {v : Slot} {w : MemWidth} {ins : Instr}
    {res? : Option (Slot × MemAddrSpec)}
    (hhi0 : hi0.size < USize.size) (hmem0 : mem0.size < USize.size)
    (hpc : pc.toNat < P.code.size) (hcode : P.code[pc.toNat]'hpc = ins)
    (hcr : isCallOrRet ins = false) (hinv : MemSymInv ns sIdx hi0 mem0 hmem0 st hi mem)
    (hres : (match res? with
      | some (idx, addr) => stepMemStore st w idx addr v false | none => none) = some st')
    (hstFit : ∀ wS dstIdx dstAddr sub1 op, st.stored = false → st'.stored = true →
      st'.storeWidth? = some wS → st'.dstIdx? = some dstIdx →
      st'.dstAddr? = some dstAddr → st'.dstIdxSub1 = sub1 → st'.op? = some op →
      (evalAddrSlotD wS dstAddr hi0 (memSub1 sub1 (getSlotD hi0 dstIdx))).toUSize.toNat +
        wS.bytes ≤ mem0.size)
    (hvm : ∀ idx addr, st.stored = false → res? = some (idx, addr) → v.toNat < ns →
      ∀ (hmem : mem.size < USize.size) (hhi : hi.size < USize.size)
        (hfit : (evalAddrSlotD w addr hi0 (getSlotD hi0 idx)).toUSize.toNat +
          w.bytes ≤ mem.size),
      ∃ hins : VM.InstrSafe P ⟨pc, hi, mem, [], 0⟩ ins,
        vmStep0 P pc hi mem hmem hhi ins hins = .next (pc + 1) hi
          (storeWidthBA w mem (evalAddrSlotD w addr hi0 (getSlotD hi0 idx)).toUSize
            (getSlotD hi v) hfit hmem) ⟨[], [], 0, 0⟩) :
    ∃ hi' mem', LocalSteps P pc hi mem (pc + 1) hi' mem' ∧
      MemSymInv ns sIdx hi0 mem0 hmem0 st' hi' mem' :=
  exec_st_step (res? := res?.map fun p => (p.1, p.2, false)) (f := id)
    hhi0 hmem0 hpc hcode hcr hinv (by cases res? <;> exact hres) hstFit
    (fun idx addr sub1 hst0 hr => by
      cases h : res? with
      | none => simp [h] at hr
      | some p =>
        simp [h] at hr; rcases p with ⟨i, a⟩; obtain ⟨rfl, rfl, rfl⟩ := hr
        exact hvm i a hst0 h)
private theorem stepMemSym_exec {ins : Instr}
    (hns : ns * 8 ≤ hi0.size) (hhi0 : hi0.size < USize.size) (hmem0 : mem0.size < USize.size)
    (hpc : pc.toNat < P.code.size) (hcode : P.code[pc.toNat]'hpc = ins)
    (hinv : MemSymInv ns sIdx hi0 mem0 hmem0 st hi mem)
    (hstep : stepMemSym sIdx st ins = some st')
    (hldFit : ∀ w src, st.hasLoad = false → st'.hasLoad = true → AllLoadedEq st' w src →
      (evalAddrSlotD w src hi0 (getSlotD hi0 sIdx)).toUSize.toNat + w.bytes ≤ mem0.size)
    (hstFit : ∀ w dstIdx dstAddr sub1 op, st.stored = false → st'.stored = true →
      st'.storeWidth? = some w → st'.dstIdx? = some dstIdx →
      st'.dstAddr? = some dstAddr → st'.dstIdxSub1 = sub1 → st'.op? = some op →
      (evalAddrSlotD w dstAddr hi0 (memSub1 sub1 (getSlotD hi0 dstIdx))).toUSize.toNat +
        w.bytes ≤ mem0.size) :
    ∃ hi' mem', LocalSteps P pc hi mem (pc + 1) hi' mem' ∧
      MemSymInv ns sIdx hi0 mem0 hmem0 st' hi' mem' := by
  have hnsHi : ns * 8 ≤ hi.size := hinv.hiSz.symm ▸ hns
  have ptrEq : ∀ {w : MemWidth} {idx : Slot} {addr : MemAddrSpec} {sub1 : Bool} (a : Slot)
      (hhi : hi.size < USize.size),
      resolveMemPtr? w (st.slots.getD a.toNat .unk) = some (idx, addr, sub1) →
      ∃ ha : Frame.SlotOk hi a, (Frame.get hi a ha hhi).toUSize =
        (evalAddrSlotD w addr hi0 (memSub1 sub1 (getSlotD hi0 idx))).toUSize := fun a hhi hr => by
    have haLt : a.toNat < ns :=
      hinv.slotsSz ▸ getD_ne_unk_lt (fun hu => by rw [hu] at hr; cases hr)
    exact ⟨slotOk_of_lt hnsHi haLt, by
      rw [← getSlotD_eq (slotOk_of_lt hnsHi haLt) hhi,
        (resolveMemPtr?_sem hr (hinv.sem a haLt)).2.2.2]⟩
  have dispEq : ∀ {idx : Slot} {addr : MemAddrSpec} {sub1 : Bool} (b : Slot) (disp : UInt64)
      (hhi : hi.size < USize.size),
      resolveMemPtr? .w8 (st.slots.getD b.toNat .unk) = some (idx, addr, sub1) →
      ∃ hb : Frame.SlotOk hi b, (Frame.get hi b hb hhi + disp).toUSize =
        (evalAddrSlotD .w8 { addr with disp := addr.disp + disp } hi0
          (memSub1 sub1 (getSlotD hi0 idx))).toUSize := fun b disp hhi hr => by
    have ⟨hb, he⟩ := ptrEq b hhi hr
    have hbLt : b.toNat < ns :=
      hinv.slotsSz ▸ getD_ne_unk_lt (fun hu => by rw [hu] at hr; cases hr)
    exact ⟨hb, by
      rw [← getSlotD_eq hb hhi, (resolveMemPtr?_sem hr (hinv.sem b hbLt)).2.2.2]
      congr 1; unfold evalAddrSlotD evalMemAddr; simp [UInt64.add_assoc]⟩
  have idxEq : ∀ {idx : Slot} {addr : MemAddrSpec} (b i : Slot) (disp : UInt64)
      (hhi : hi.size < USize.size),
      st.stored = false → resolveIndexedAddr? st b i disp = some (idx, addr) →
      ∃ (hb : Frame.SlotOk hi b) (hi_ : Frame.SlotOk hi i),
        (Frame.get hi b hb hhi + Frame.get hi i hi_ hhi + disp).toUSize =
          (evalAddrSlotD .w1 addr hi0 (getSlotD hi0 idx)).toUSize ∧
        (Frame.get hi b hb hhi + (Frame.get hi i hi_ hhi <<< 2) + disp).toUSize =
          (evalAddrSlotD .w4 addr hi0 (getSlotD hi0 idx)).toUSize := fun b i disp hhi hst0 hr => by
    have hix := resolveIndexedAddr?_sem (hinv.memInv.1 hst0 ▸ hinv) hr
    exact ⟨slotOk_of_lt hnsHi hix.1, slotOk_of_lt hnsHi hix.2.1,
      by rw [← getSlotD_eq (slotOk_of_lt hnsHi hix.1) hhi,
        ← getSlotD_eq (slotOk_of_lt hnsHi hix.2.1) hhi, hix.2.2.2.2.2.1],
      by rw [← getSlotD_eq (slotOk_of_lt hnsHi hix.1) hhi,
        ← getSlotD_eq (slotOk_of_lt hnsHi hix.2.1) hhi, hix.2.2.2.2.2.2]⟩
  have hcopy : ∀ (d a : Slot), isCallOrRet ins = false →
      (∀ (hd : Frame.SlotOk hi d) (ha : Frame.SlotOk hi a),
        ∃ hins : VM.InstrSafe P ⟨pc, hi, mem, [], 0⟩ ins, ∀ hmem' hhi',
          vmStep0 P pc hi mem hmem' hhi' ins hins =
            .next (pc + 1) (Frame.set hi d (getSlotD hi a) hd hhi') mem ⟨[], [], 0, 0⟩) →
      (if a.toNat < st.slots.size then st.setSlot d (st.slots.getD a.toNat .unk) else none) =
        some st' →
      ∃ hi' mem', LocalSteps P pc hi mem (pc + 1) hi' mem' ∧
        MemSymInv ns sIdx hi0 mem0 hmem0 st' hi' mem' := by
    intro d a hnc hvm hst; split at hst; rotate_left; cases hst
    rename_i ha; have haLt : a.toNat < ns := hinv.slotsSz ▸ ha
    have ⟨hdLt, _, _, hhlEq, _⟩ := setSlot_props ⟨hinv.slotsSz, hinv.wrSz⟩ hst
    have ⟨hok, hvmEq⟩ := hvm (slotOk_of_lt hnsHi hdLt) (slotOk_of_lt hnsHi haLt)
    exact memSymInv_reg_step hns hhi0 hmem0 hpc hcode hnc hinv hst
      (fun hf w src => by
        simpa [Array.getD, ha] using hinv.noLd (hhlEq.symm.trans hf) a.toNat w src)
      (by simpa [Array.getD, ha] using hinv.sem a haLt) hok (fun _ hmem' hhi' => hvmEq hmem' hhi')
  have doScale : ∀ {d a : Slot} {w : MemWidth} {v1 : UInt64},
      (∀ (hd : Frame.SlotOk hi d) (ha : Frame.SlotOk hi a) (hmem : mem.size < USize.size)
          (hhi : hi.size < USize.size),
        ∃ hins : VM.InstrSafe P ⟨pc, hi, mem, [], 0⟩ ins,
          vmStep0 P pc hi mem hmem hhi ins hins =
            .next (pc + 1) (Frame.set hi d v1 hd hhi) mem ⟨[], [], 0, 0⟩) →
      v1 = getSlotD hi a <<< w.shift.toUInt64 → isCallOrRet ins = false →
      (match st.slots.getD a.toNat .unk with
        | .init idx => st.setSlot d (.byteOff w idx none false false)
        | .sub1Idx idx => st.setSlot d (.byteOff w idx none false true)
        | .offIdx idx sOff? off32 => st.setSlot d (.byteOff w idx sOff? off32 false)
        | _ => none) = some st' →
      ∃ hi' mem', LocalSteps P pc hi mem (pc + 1) hi' mem' ∧
        MemSymInv ns sIdx hi0 mem0 hmem0 st' hi' mem' := fun hmk hv1 hnc hinner =>
    exec_scale_step hns hhi0 hmem0 hpc hcode hnc hinv
      (fun hd ha hm hh => hv1 ▸ hmk hd ha hm hh) hinner
  unfold stepMemSym at hstep; split at hstep
  · rename_i d a; exact hcopy d a rfl (fun hd ha =>
      ⟨⟨hd, ha⟩, fun _ hhi' => by dsimp only [vmStep0, VM.stepSafeAux]; rw [getSlotD_eq ha hhi']⟩)
      hstep
  · rename_i d a; exact hcopy d a rfl (fun hd ha =>
      ⟨⟨hd, ha⟩, fun _ hhi' => by dsimp only [vmStep0, VM.stepSafeAux]; rw [getSlotD_eq ha hhi']⟩)
      hstep
  · rename_i d imm
    exact memSymInv_reg_step hns hhi0 hmem0 hpc hcode rfl hinv hstep (fun _ _ _ h => by cases h)
      rfl (slotOk_of_lt hnsHi (setSlot_props ⟨hinv.slotsSz, hinv.wrSz⟩ hstep).1) (fun _ _ _ => rfl)
  · rename_i d a mask; cases hv : st.slots.getD a.toNat .unk with
    | const _ =>
      simp only [hv] at hstep
      have haLt : a.toNat < ns := hinv.slotsSz ▸ getD_ne_unk_lt (by rw [hv]; intro h; cases h)
      have hA := hinv.sem a haLt; rw [hv] at hA
      exact memSymInv_reg_step hns hhi0 hmem0 hpc hcode rfl hinv hstep (fun _ _ _ h => by cases h)
        rfl ⟨slotOk_of_lt hnsHi (setSlot_props ⟨hinv.slotsSz, hinv.wrSz⟩ hstep).1,
          slotOk_of_lt hnsHi haLt⟩ (fun _ _ hhi' => by
          dsimp only [vmStep0, VM.stepSafeAux]
          rw [← getSlotD_eq (slotOk_of_lt hnsHi haLt) hhi', hA])
    | loaded w src =>
      simp only [hv] at hstep
      by_cases hm : (mask == w.loadMask) = true; rotate_left; simp [hm] at hstep
      simp only [hm, ↓reduceIte] at hstep
      have haLt : a.toNat < ns := hinv.slotsSz ▸ getD_ne_unk_lt (by rw [hv]; intro h; cases h)
      have hA := hinv.sem a haLt; rw [hv] at hA
      have ⟨hdLt, _, _, hhlEq, _⟩ := setSlot_props ⟨hinv.slotsSz, hinv.wrSz⟩ hstep
      exact memSymInv_reg_step hns hhi0 hmem0 hpc hcode rfl hinv hstep
        (fun hf _ _ h => by cases h; exact hinv.noLd (hhlEq.symm.trans hf) a.toNat w src hv) hA
        ⟨slotOk_of_lt hnsHi hdLt, slotOk_of_lt hnsHi haLt⟩ (fun _ _ hhi' => by
          dsimp only [vmStep0, VM.stepSafeAux]
          rw [← getSlotD_eq (slotOk_of_lt hnsHi haLt) hhi', hA.2, beq_iff_eq.mp hm,
            loadWidthBA_mask])
    | _ => simp [hv] at hstep
  · rename_i d a amt mask
    by_cases hm : (mask == 0xffffffffffffffff) = true; rotate_left; simp [hm] at hstep
    simp only [hm, ↓reduceIte] at hstep; have hmEq := beq_iff_eq.mp hm
    have hmk : ∀ hd ha hm' hhi', ∃ hins : VM.InstrSafe P ⟨pc, hi, mem, [], 0⟩ (.shlI d a amt mask),
        vmStep0 P pc hi mem hm' hhi' (.shlI d a amt mask) hins =
          .next (pc + 1) (Frame.set hi d (getSlotD hi a <<< amt.toUInt64) hd hhi')
            mem ⟨[], [], 0, 0⟩ :=
      fun hd ha _ hhi' => ⟨⟨hd, ha⟩, by
        dsimp only [vmStep0, VM.stepSafeAux]; rw [← getSlotD_eq ha hhi', hmEq, u64_and_all1]⟩
    by_cases h2 : (amt == 2) = true
    · simp only [h2, ↓reduceIte] at hstep
      exact doScale (w := .w4) hmk (by rw [beq_iff_eq.mp h2]; rfl) rfl hstep
    by_cases h3 : (amt == 3) = true; rotate_left; simp [h2, h3] at hstep
    simp only [h2, h3, Bool.false_eq_true, ↓reduceIte] at hstep
    exact doScale (w := .w8) hmk (by rw [beq_iff_eq.mp h3]; rfl) rfl hstep
  · rename_i d a imm mask
    by_cases hm : (mask == 0xffffffffffffffff) = true; rotate_left; simp [hm] at hstep
    simp only [hm, ↓reduceIte] at hstep; have hmEq := beq_iff_eq.mp hm
    have hmk : ∀ hd ha hm' hhi', ∃ hins : VM.InstrSafe P ⟨pc, hi, mem, [], 0⟩ (.mulI d a imm mask),
        vmStep0 P pc hi mem hm' hhi' (.mulI d a imm mask) hins =
          .next (pc + 1) (Frame.set hi d (getSlotD hi a * imm) hd hhi') mem ⟨[], [], 0, 0⟩ :=
      fun hd ha _ hhi' => ⟨⟨hd, ha⟩, by
        dsimp only [vmStep0, VM.stepSafeAux]; rw [← getSlotD_eq ha hhi', hmEq, u64_and_all1]⟩
    by_cases h4 : (imm == 4) = true
    · simp only [h4, ↓reduceIte] at hstep
      exact doScale (w := .w4) hmk (by rw [beq_iff_eq.mp h4, u64_mul4_eq_shl2]; rfl) rfl hstep
    by_cases h8 : (imm == 8) = true; rotate_left; simp [h4, h8] at hstep
    simp only [h4, h8, Bool.false_eq_true, ↓reduceIte] at hstep
    exact doScale (w := .w8) hmk (by rw [beq_iff_eq.mp h8, u64_mul8_eq_shl3]; rfl) rfl hstep
  · exact exec_addM_step hns hhi0 hmem0 hpc hcode hinv hstep
  · exact exec_addI_step hns hhi0 hmem0 hpc hcode hinv hstep
  · exact exec_subI_step hns hhi0 hmem0 hpc hcode hinv hstep
  · rename_i d a mask; exact exec_ld_step (w := .w1) (f := id) hns hhi0 hmem0 hpc hcode rfl hinv
      hstep hldFit (fun _ _ hr hd hmem' hhi' hfit =>
        let ⟨ha, he⟩ := ptrEq a hhi' hr; ldPtr_vm hd ha hmem' hhi' he hfit)
  · rename_i d a mask; exact exec_ld_step (w := .w4) (f := id) hns hhi0 hmem0 hpc hcode rfl hinv
      hstep hldFit (fun _ _ hr hd hmem' hhi' hfit =>
        let ⟨ha, he⟩ := ptrEq a hhi' hr; ldPtr_vm hd ha hmem' hhi' he hfit)
  · rename_i d a mask; exact exec_ld_step (w := .w8) (f := id) hns hhi0 hmem0 hpc hcode rfl hinv
      hstep hldFit (fun _ _ hr hd hmem' hhi' hfit =>
        let ⟨ha, he⟩ := ptrEq a hhi' hr; ldPtr_vm hd ha hmem' hhi' he hfit)
  · rename_i d b i disp mask
    exact exec_ld_idx_step (w := .w1) hns hhi0 hmem0 hpc hcode rfl hinv hstep hldFit
      (fun _ hst0 hr hd _ hhi' hfit => by
        obtain ⟨hb, hi_, haEq, _⟩ := idxEq b i disp hhi' hst0 hr
        simp only [MemWidth.bytes] at hfit
        exact ⟨⟨hd, hb, hi_, fun _ _ _ => by dsimp only; rw [haEq]; omega⟩, by
          dsimp [vmStep0, VM.stepSafeAux, loadWidthBA]; rw [ld1_congr haEq _ (by omega)]⟩)
  · rename_i d b i disp mask
    exact exec_ld_idx_step (w := .w4) hns hhi0 hmem0 hpc hcode rfl hinv hstep hldFit
      (fun _ hst0 hr hd hmem' hhi' hfit => by
        obtain ⟨hb, hi_, _, haEq⟩ := idxEq b i disp hhi' hst0 hr
        simp only [MemWidth.bytes] at hfit
        exact ⟨⟨hd, hb, hi_, fun _ _ _ => by dsimp only; rw [haEq]; omega⟩, by
          dsimp [vmStep0, VM.stepSafeAux, loadWidthBA]
          rw [ld4_congr haEq _ (by omega) hmem']⟩)
  · rename_i d b disp mask
    exact exec_ld_step (w := .w8) (f := fun a => { a with disp := a.disp + disp })
      hns hhi0 hmem0 hpc hcode rfl hinv hstep hldFit (fun _ _ hr hd hmem' hhi' hfit => by
        obtain ⟨hb, haEq⟩ := dispEq b disp hhi' hr
        simp only [memSub1, Bool.false_eq_true, ↓reduceIte] at haEq
        simp only [MemWidth.bytes] at hfit
        exact ⟨⟨hd, hb, fun _ _ => by dsimp only; rw [haEq]; omega⟩, by
          dsimp [vmStep0, VM.stepSafeAux, loadWidthBA]; rw [ld8_congr haEq _ (by omega) hmem']⟩)
  · rename_i v a; exact exec_st_step (w := .w1) (f := id) hhi0 hmem0 hpc hcode rfl hinv hstep
      hstFit (fun _ _ _ _ hr hvL hmem' hhi' hfit =>
        let ⟨ha, he⟩ := ptrEq a hhi' hr; stPtr_vm (slotOk_of_lt hnsHi hvL) ha hmem' hhi' he hfit)
  · rename_i v a; exact exec_st_step (w := .w4) (f := id) hhi0 hmem0 hpc hcode rfl hinv hstep
      hstFit (fun _ _ _ _ hr hvL hmem' hhi' hfit =>
        let ⟨ha, he⟩ := ptrEq a hhi' hr; stPtr_vm (slotOk_of_lt hnsHi hvL) ha hmem' hhi' he hfit)
  · rename_i v a; exact exec_st_step (w := .w8) (f := id) hhi0 hmem0 hpc hcode rfl hinv hstep
      hstFit (fun _ _ _ _ hr hvL hmem' hhi' hfit =>
        let ⟨ha, he⟩ := ptrEq a hhi' hr; stPtr_vm (slotOk_of_lt hnsHi hvL) ha hmem' hhi' he hfit)
  · rename_i v b i disp
    exact exec_st_idx_step (w := .w1) hhi0 hmem0 hpc hcode rfl hinv hstep hstFit
      (fun _ _ hst0 hr hvL _ hhi' hfit => by
        obtain ⟨hb, hi_, haEq, _⟩ := idxEq b i disp hhi' hst0 hr
        simp only [MemWidth.bytes] at hfit
        exact ⟨⟨slotOk_of_lt hnsHi hvL, hb, hi_, fun _ _ _ => by dsimp only; rw [haEq]; omega⟩, by
          dsimp [vmStep0, VM.stepSafeAux, storeWidthBA]
          rw [getSlotD_eq (slotOk_of_lt hnsHi hvL) hhi']; congr 1
          exact st1_congr _ haEq _ (by omega)⟩)
  · rename_i v b i disp
    exact exec_st_idx_step (w := .w4) hhi0 hmem0 hpc hcode rfl hinv hstep hstFit
      (fun _ _ hst0 hr hvL hmem' hhi' hfit => by
        obtain ⟨hb, hi_, _, haEq⟩ := idxEq b i disp hhi' hst0 hr
        simp only [MemWidth.bytes] at hfit
        exact ⟨⟨slotOk_of_lt hnsHi hvL, hb, hi_, fun _ _ _ => by dsimp only; rw [haEq]; omega⟩, by
          dsimp only [vmStep0, VM.stepSafeAux, storeWidthBA]
          simp only [Bool.false_eq_true, ↓reduceDIte]
          rw [getSlotD_eq (slotOk_of_lt hnsHi hvL) hhi']; congr 1
          exact st4_congr _ haEq _ (by omega) hmem'⟩)
  · rename_i v b disp
    exact exec_st_step (w := .w8) (f := fun a => { a with disp := a.disp + disp })
      hhi0 hmem0 hpc hcode rfl hinv hstep hstFit (fun _ _ _ _ hr hvL hmem' hhi' hfit => by
        obtain ⟨hb, haEq⟩ := dispEq b disp hhi' hr; simp only [MemWidth.bytes] at hfit
        exact ⟨⟨slotOk_of_lt hnsHi hvL, hb, fun _ _ => by dsimp only; rw [haEq]; omega⟩, by
          dsimp only [vmStep0, VM.stepSafeAux, storeWidthBA]
          simp only [Bool.false_eq_true, ↓reduceDIte]
          rw [getSlotD_eq (slotOk_of_lt hnsHi hvL) hhi']; congr 1
          exact st8_congr _ haEq _ (by omega) hmem'⟩)
  · cases hstep

end SymExec
private theorem evalMemBody_exec {P : Prog} {fn : FnInfo} {slice : Array Instr}
    {ns stopOff fuel cur : Nat} {sIdx : Slot} {stopAtExact : Bool}
    {wEnd : MemWidth} {dstIdxEnd : Slot} {dstAddrEnd : MemAddrSpec} {sub1End : Bool}
    {opEnd : MemKernelOp} {hi0 hi mem0 mem : ByteArray} {st stEnd : MemSymState}
    (hwf : Prog.wf P = true) (hstopLt : stopOff < slice.size)
    (hcode : ∀ k, k < slice.size → fn.entry.toNat + k < P.code.size ∧
      P.code[fn.entry.toNat + k]? = slice[k]?)
    (hns : ns * 8 ≤ hi0.size) (hhi0 : hi0.size < USize.size) (hmem0 : mem0.size < USize.size)
    (hinv : MemSymInv ns sIdx hi0 mem0 hmem0 st hi mem)
    (heval : evalMemBody fn.entry.toNat slice sIdx stopOff stopAtExact fuel cur st = some stEnd)
    (hstoredE : stEnd.stored = true) (hswE : stEnd.storeWidth? = some wEnd)
    (hdiE : stEnd.dstIdx? = some dstIdxEnd) (hdaE : stEnd.dstAddr? = some dstAddrEnd)
    (hdsE : stEnd.dstIdxSub1 = sub1End) (hopE : stEnd.op? = some opEnd)
    (hdstFit : (evalAddrSlotD wEnd dstAddrEnd hi0
        (memSub1 sub1End (getSlotD hi0 dstIdxEnd))).toUSize.toNat + wEnd.bytes ≤ mem0.size)
    (hsrcFit : ∀ src, opEnd = .memcpy src →
      (evalAddrSlotD wEnd src hi0 (getSlotD hi0 sIdx)).toUSize.toNat + wEnd.bytes ≤ mem0.size) :
    ∀ (pc : USize), pc.toNat = fn.entry.toNat + cur →
      ∃ (pcEnd : USize) (hiEnd memEnd : ByteArray), pcEnd.toNat = fn.entry.toNat + stopOff ∧
        ((pcEnd = pc ∧ hiEnd = hi ∧ memEnd = mem ∧ stEnd = st) ∨
          LocalSteps P pc hi mem pcEnd hiEnd memEnd) ∧
        MemSymInv ns sIdx hi0 mem0 hmem0 stEnd hiEnd memEnd := by
  induction fuel generalizing cur st hi mem with
  | zero => simp [evalMemBody] at heval
  | succ f ih =>
    intro pc hpcEq; unfold evalMemBody at heval; split at heval
    · rename_i hstop; simp only [Option.some.injEq] at heval; subst heval
      simp only [Bool.and_eq_true, beq_iff_eq] at hstop
      exact ⟨pc, hi, mem, by rw [hpcEq, hstop.2], Or.inl ⟨rfl, rfl, rfl, rfl⟩, hinv⟩
    split at heval; cases heval
    split at heval
    · cases heval
    · rename_i tgtPc hget; obtain ⟨hpcLt, hcodeAt⟩ := code_at_pc hcode hpcEq hget
      split at heval; rotate_left; cases heval
      rename_i hj; simp only [Option.some.injEq] at heval; subst heval
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hj
      exact ⟨tgtPc.toUSize, hi, mem, by rw [UInt32.toNat_toUSize]; omega,
        Or.inr (.one hpcLt (hinv.memSz.symm ▸ hmem0) (hinv.hiSz.symm ▸ hhi0) hcodeAt rfl trivial
          rfl), hinv⟩
    · rename_i ins _ hget; obtain ⟨hpcLt, hcodeAt⟩ := code_at_pc hcode hpcEq hget
      cases hst : stepMemSym sIdx st ins with
      | none => simp [hst] at heval
      | some st1 =>
        simp only [hst] at heval
        obtain ⟨hsz1, hsz2, _, _, hldNoSt, _, _, _⟩ :=
          stepMemSym_trace ⟨hinv.slotsSz, hinv.wrSz⟩ hst
        obtain ⟨_, _, _, _, heSt, heAll⟩ := evalMemBody_trace ⟨hsz1, hsz2⟩ heval
        obtain ⟨hi1, mem1, hstep1, hinv1⟩ := stepMemSym_exec hns hhi0 hmem0 hpcLt hcodeAt hinv hst
          (fun wL srcL hhl0 hhl1 hall1 => by
            obtain ⟨hsw1, hop1⟩ := heAll wL srcL hhl1 hall1 (hldNoSt hhl0 hhl1) hstoredE
            rw [hswE] at hsw1; rw [hopE] at hop1
            cases Option.some.inj hsw1; exact hsrcFit srcL (Option.some.inj hop1))
          (fun _ _ _ _ _ _ hst1T hsw1 hdi1 hda1 hds1 hop1 => by
            obtain ⟨_, hsw2, hdi2, hda2, hds2, hop2⟩ := heSt hst1T
            rw [hswE, hsw1] at hsw2; rw [hdiE, hdi1] at hdi2; rw [hdaE, hda1] at hda2
            rw [hdsE, hds1] at hds2; rw [hopE, hop1] at hop2
            cases Option.some.inj hsw2; cases Option.some.inj hdi2; cases Option.some.inj hda2
            cases hds2; exact hdstFit)
        have hlt1 : pc.toNat + 1 < P.code.size := by
          cases f with | zero => simp [evalMemBody] at heval | succ _ =>
          unfold evalMemBody at heval
          split at heval
          · rename_i h1; simp only [Bool.and_eq_true, beq_iff_eq] at h1
            have := (hcode stopOff hstopLt).1; omega
          split at heval; cases heval
          cases hg : slice[cur + 1]? with
          | none => simp [hg] at heval
          | some _ =>
            have := (hcode (cur + 1)
              (Nat.lt_of_not_ge fun hge => by simp [Array.getElem?_eq_none hge] at hg)).1; omega
        obtain ⟨pcE, hiE, memE, hpcEEq, hsteps2, hinvE⟩ :=
          ih hinv1 heval (pc + 1) (by rw [pc_add1_toNat hwf hlt1, hpcEq]; omega)
        refine ⟨pcE, hiE, memE, hpcEEq, Or.inr ?_, hinvE⟩
        rcases hsteps2 with ⟨rfl, rfl, rfl, _⟩ | hloc2; · exact hstep1
        exact .trans hstep1 hloc2

/-! ## 2. Rotated-Latch `MemSymInv` Adapter -/
section HeaderLatch
variable {P : Prog} {fn : FnInfo} {slice : Array Instr} {ns : Nat} {hi mem : ByteArray} {pc : USize}
private theorem memSymInv_setSlot_unk {sIdx hCmp : Slot} {hi0 hi' mem0 : ByteArray}
    {hmem0 : mem0.size < USize.size} {st st' : MemSymState}
    (hinv : MemSymInv ns sIdx hi0 mem0 hmem0 st hi mem) (hset : st.setSlot hCmp .unk = some st')
    (hhiSz : hi'.size = hi.size)
    (hag : ∀ s : Slot, s.toNat < ns → some hCmp ≠ some s → getSlotD hi' s = getSlotD hi s) :
    MemSymInv ns sIdx hi0 mem0 hmem0 st' hi' mem := by
  obtain ⟨_, hs1, hs2, hhl, hst, hsw, hdi, hda, hds, hop, hgS, hgW⟩ :=
    setSlot_props ⟨hinv.slotsSz, hinv.wrSz⟩ hset
  refine ⟨hs1, hs2, hhiSz.trans hinv.hiSz, hinv.memSz, fun hf u w src hg => ?_,
    fun s hs hunwr => ?_, fun s hs => ?_,
    ⟨fun hf => hinv.memInv.1 (hst.symm.trans hf),
      fun ht => by rw [hsw, hdi, hda, hds, hop]; exact hinv.memInv.2 (hst.symm.trans ht)⟩⟩
  · rw [hgS] at hg; split at hg
    · cases hg
    · exact hinv.noLd (hhl.symm.trans hf) u w src hg
  · rw [hgW] at hunwr; have hne : s ≠ hCmp := fun h => by subst h; simp at hunwr
    simp only [show s.toNat ≠ hCmp.toNat from fun h => hne (UInt16.toNat.inj h), ↓reduceIte]
      at hunwr
    rw [hag s hs (fun h => hne (Option.some.inj h).symm)]; exact hinv.unwr s hs hunwr
  · rw [hgS]; by_cases heq : s.toNat = hCmp.toNat
    · simp [heq, MemSymValSem]
    · simp only [heq, ↓reduceIte]
      rw [hag s hs (fun h => heq (congrArg UInt16.toNat (Option.some.inj h)).symm)]
      exact hinv.sem s hs
private theorem matchMemRotLatch?_exec {hdr latch : Nat} {linfo : MemRotLatchInfo}
    {hi0 mem0 : ByteArray} {stBody stEnd : MemSymState} (hwf : Prog.wf P = true)
    (hcode : ∀ k, k < slice.size → fn.entry.toNat + k < P.code.size ∧
      P.code[fn.entry.toNat + k]? = slice[k]?)
    (hns : ns * 8 ≤ hi0.size) (hhi0 : hi0.size < USize.size) (hmem0 : mem0.size < USize.size)
    (hm : matchMemRotLatch? fn.entry.toNat slice hdr latch = some linfo)
    (hsym : stepMemRotLatchSym linfo stBody = some stEnd)
    (hinv : MemSymInv ns linfo.sIdx hi0 mem0 hmem0 stBody hi mem)
    (hsIdx : linfo.sIdx.toNat < ns) (hlimLt : ∀ sL, linfo.lim = .slot sL → sL.toNat < ns)
    (hcmpLt : ∀ hc, linfo.hCmp? = some hc → hc.toNat < ns)
    (hpc : pc.toNat = fn.entry.toNat + linfo.latchOff) :
    linfo.latchOff < slice.size ∧ linfo.exitOff < slice.size ∧ hdr ≤ linfo.latchOff ∧
      ∃ pc' hi', pc'.toNat = fn.entry.toNat +
        (if loopCond linfo.inclusive (getSlotD hi' linfo.sIdx) (evalLimSlotD linfo.lim hi')
         then hdr else linfo.exitOff) ∧
        LocalSteps P pc hi mem pc' hi' mem ∧ MemSymInv ns linfo.sIdx hi0 mem0 hmem0 stEnd hi' mem
      := by
  have hhi : hi.size < USize.size := hinv.hiSz.symm ▸ hhi0
  have hmem : mem.size < USize.size := hinv.memSz.symm ▸ hmem0
  have hnsHi : ns * 8 ≤ hi.size := hinv.hiSz.symm ▸ hns
  obtain ⟨hlLt, heLt, hleH, pc', hi', hpc', hsteps, hhi'Sz, hinc, hnone, hcmp⟩ :=
    matchMemRotLatch?_exec_raw hwf hcode hnsHi hhi hmem hm hsIdx hlimLt hcmpLt hpc
  refine ⟨hlLt, heLt, hleH, pc', hi', hpc', hsteps, ?_⟩
  cases hincF : linfo.isIncJlt
  · cases hhc : linfo.hCmp?
    · rw [hnone hincF hhc]
      unfold stepMemRotLatchSym at hsym
      simp only [hincF, hhc, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hsym
      exact hsym ▸ hinv
    · unfold stepMemRotLatchSym at hsym
      simp only [hincF, hhc, Bool.false_eq_true, ↓reduceIte] at hsym
      exact memSymInv_setSlot_unk hinv hsym hhi'Sz (hcmp hincF _ hhc)
  · obtain ⟨_, hhi'Eq⟩ := hinc hincF
    rw [hhi'Eq]
    unfold stepMemRotLatchSym at hsym; simp only [hincF, ↓reduceIte] at hsym
    split at hsym; rotate_left; cases hsym
    rename_i hinit
    have hinitEq : stBody.slots.getD linfo.sIdx.toNat .unk = .init linfo.sIdx := by
      cases hv : stBody.slots.getD linfo.sIdx.toNat .unk with
      | init _ => rw [hv] at hinit; exact congrArg MemSymVal.init (beq_iff_eq.mp hinit)
      | _ => rw [hv] at hinit; cases hinit
    have hA := hinv.sem linfo.sIdx hsIdx; rw [hinitEq] at hA
    exact memSymInv_setSlot hns hhi0 hinv hsym (fun _ _ _ h => by cases h)
      (v := getSlotD hi linfo.sIdx + 1) ⟨hsIdx, by unfold stepMemIdx; simp [hA.2]⟩

end HeaderLatch

/-! ## 6. Validator Unpacking & Multi-Iteration Loop Induction -/
private theorem inv_slots_agree_addr {ns : Nat} {w : MemWidth} {addr : MemAddrSpec}
    {wr : Array Bool} {hiA hiB : ByteArray} (hinv : memAddrInvariant addr wr ns = true)
    (hag : ∀ s : Slot, s.toNat < ns → wr.getD s.toNat false = false →
      getSlotD hiA s = getSlotD hiB s)
    (idxVal : UInt64) : evalAddrSlotD w addr hiA idxVal = evalAddrSlotD w addr hiB idxVal := by
  unfold memAddrInvariant at hinv
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hinv
  unfold evalAddrSlotD; rw [hag addr.sBase hinv.1.1 hinv.1.2]
  cases ho : addr.sOff? with
  | none => rfl
  | some sO =>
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
private def evalValSrcD (v : MemValSrc) (hi : ByteArray) : UInt64 :=
  match v with | .const c => c | .slot sV => getSlotD hi sV
private structure IterPost (ns : Nat) (liveIn : Array (Array Bool)) (hdr exitOff k : Nat)
    (sIdx : Slot) (stEnd : MemSymState) (desc : MemKernelDesc)
    (hiStart hi0 hi1 mem0 mem1 : ByteArray)
    (i0 dstIdx0 dstStart srcStart : UInt64) (hmem0 : mem0.size < USize.size) : Prop where
  hiSz : hi1.size = hi0.size
  memSz : mem1.size = mem0.size
  i1 : getSlotD hi1 sIdx = i0 + UInt64.ofNat (k + 1)
  d1 : ∀ sO, desc.sDstIdx? = some sO → getSlotD hi1 sO = dstIdx0 + UInt64.ofNat (k + 1)
  f1 : ∀ sC cVal, desc.constFixup? = some (sC, cVal) → getSlotD hi1 sC = cVal
  unwr : ∀ s : Slot, s.toNat < ns → stEnd.written.getD s.toNat false = false →
    getSlotD hi1 s = getSlotD hiStart s
  live : ∀ s : Slot, s.toNat < ns → ((liveIn.getD hdr #[]).getD s.toNat false = true ∨
    (liveIn.getD exitOff #[]).getD s.toNat false = true) → s ≠ sIdx →
    (∀ sO, desc.sDstIdx? = some sO → s ≠ sO) →
    (∀ sC cVal, desc.constFixup? = some (sC, cVal) → s ≠ sC) → getSlotD hi1 s = getSlotD hiStart s
  setEq : ∀ valSrc, desc.op = .memset valSrc →
    ∃ hf : (USize.ofNat (dstStart.toNat + k * desc.width.bytes)).toNat +
        desc.width.bytes ≤ mem0.size,
      mem1 = storeWidthBA desc.width mem0 (USize.ofNat (dstStart.toNat + k * desc.width.bytes))
        (evalValSrcD valSrc hiStart) hf hmem0
  cpyEq : ∀ src, desc.op = .memcpy src →
    ∃ (hfD : (USize.ofNat (dstStart.toNat + k * desc.width.bytes)).toNat +
          desc.width.bytes ≤ mem0.size)
      (hfS : (USize.ofNat (srcStart.toNat + k * desc.width.bytes)).toNat +
          desc.width.bytes ≤ mem0.size),
      mem1 = storeWidthBA desc.width mem0 (USize.ofNat (dstStart.toNat + k * desc.width.bytes))
        (loadWidthBA desc.width mem0 (USize.ofNat (srcStart.toNat + k * desc.width.bytes))
          hfS hmem0) hfD hmem0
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
    (hsElem : ∀ src, desc.op = .memcpy src →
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
  obtain ⟨w, dstIdx, dstAddr, op, hsw, hdi, hda, hop, hfitM, hmemEq⟩ := hinvStep.memInv.2 hv.stored
  rw [hv.swEq] at hsw; rw [hv.diEq] at hdi; rw [hv.daEq] at hda; rw [hv.opEq] at hop
  cases Option.some.inj hsw; cases Option.some.inj hdi
  cases Option.some.inj hda; cases Option.some.inj hop
  have hsub1 := hv.sub1Eq; revert hfitM hmemEq; rw [hsub1]; intro hfitM hmemEq
  obtain ⟨hdUsz, hdUszNat⟩ :=
    addrUsz (sub1 := desc.dstIdxSub1) hv.dstInv hdidx0 hdElem.1 hdElem.2.1 hdElem.2.2.1
  refine ⟨hinvStep.hiSz, hinvStep.memSz, ?_, ?_, ?_,
    fun s hs hu => (hinvStep.unwr s hs hu).trans (hinv0 s hs hu), ?_, ?_, ?_⟩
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
    · rcases hlv with h1 | h2 <;> simp_all
  · intro valSrc hOp; refine ⟨by rw [hdUszNat]; exact hdElem.2.2.2, ?_⟩
    have hvEq : evalOpValSlotD desc.width desc.op sIdx hi0 mem0 hmem0 =
        evalValSrcD valSrc hiStart := by
      have hInvV := hv.opInv; rw [hOp] at hInvV ⊢; cases valSrc with
      | const _ => rfl
      | slot sV =>
        unfold memOpInvariant at hInvV
        simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hInvV
        exact hinv0 sV hInvV.1 hInvV.2
    rw [hmemEq, hvEq]; generalize hfitM = hf1; revert hf1; rw [hdUsz]; intro _; rfl
  · intro src hOp; have hsE := hsElem src hOp
    obtain ⟨hsUsz, hsUszNat⟩ :=
      addrUsz (sub1 := false) (by have h := hv.opInv; rw [hOp] at h; exact h)
        hidx0 hsE.1 hsE.2.1 hsE.2.2.1
    simp only [memSub1, Bool.false_eq_true, ↓reduceIte] at hsUsz
    refine ⟨by rw [hdUszNat]; exact hdElem.2.2.2, by rw [hsUszNat]; exact hsE.2.2.2, ?_⟩
    have hvEq : evalOpValSlotD desc.width desc.op sIdx hi0 mem0 hmem0 =
        loadWidthBA desc.width mem0 (USize.ofNat (srcStart.toNat + k * desc.width.bytes))
          (by rw [hsUszNat]; exact hsE.2.2.2) hmem0 := by
      rw [hOp]; unfold evalOpValSlotD; dsimp only
      have hfitS' : (evalAddrSlotD desc.width src hi0 (getSlotD hi0 sIdx)).toUSize.toNat +
          desc.width.bytes ≤ mem0.size := by rw [hsUsz, hsUszNat]; exact hsE.2.2.2
      simp only [hfitS', ↓reduceDIte]; generalize hfitS' = hfS; revert hfS; rw [hsUsz]; intro _; rfl
    rw [hmemEq, hvEq]; generalize hfitM = hf1; revert hf1; rw [hdUsz]; intro _; rfl
private structure LoopData (P : Prog) (fn : FnInfo) (slice : Array Instr)
    (desc : MemKernelDesc) (hiStart memStart : ByteArray)
    (i0 dstIdx0 dstStart srcStart nU64 : UInt64) : Prop where
  wf : Prog.wf P = true
  code : ∀ k, k < slice.size → fn.entry.toNat + k < P.code.size ∧
    P.code[fn.entry.toNat + k]? = slice[k]?
  ns : fn.numSlots.toNat * 8 ≤ hiStart.size
  hiS : hiStart.size < USize.size
  memS : memStart.size < USize.size
  dst0Eq : desc.sDstIdx? = none → dstIdx0 = i0
  stepI : ∀ k, k < nU64.toNat →
    stepMemIdx desc.idx32 (i0 + UInt64.ofNat k) = i0 + UInt64.ofNat (k + 1)
  stepD : ∀ sO, desc.sDstIdx? = some sO → ∀ k, k < nU64.toNat →
    stepMemIdx desc.idx32 (dstIdx0 + UInt64.ofNat k) = dstIdx0 + UInt64.ofNat (k + 1)
  dElem : ∀ k, k < nU64.toNat →
    evalAddrSlotD desc.width desc.dst hiStart
        (memSub1 desc.dstIdxSub1 (dstIdx0 + UInt64.ofNat k)) =
      dstStart + UInt64.ofNat (k * desc.width.bytes) ∧
    (dstStart + UInt64.ofNat (k * desc.width.bytes)).toNat = dstStart.toNat + k * desc.width.bytes ∧
    (dstStart + UInt64.ofNat (k * desc.width.bytes)).toUSize.toNat =
      dstStart.toNat + k * desc.width.bytes ∧
    dstStart.toNat + k * desc.width.bytes + desc.width.bytes ≤ memStart.size
  sElem : ∀ src, desc.op = .memcpy src → ∀ k, k < nU64.toNat →
    evalAddrSlotD desc.width src hiStart (i0 + UInt64.ofNat k) =
      srcStart + UInt64.ofNat (k * desc.width.bytes) ∧
    (srcStart + UInt64.ofNat (k * desc.width.bytes)).toNat = srcStart.toNat + k * desc.width.bytes ∧
    (srcStart + UInt64.ofNat (k * desc.width.bytes)).toUSize.toNat =
      srcStart.toNat + k * desc.width.bytes ∧
    srcStart.toNat + k * desc.width.bytes + desc.width.bytes ≤ memStart.size
  fitD : dstStart.toNat + nU64.toNat * desc.width.bytes ≤ memStart.size
  fitS : ∀ src, desc.op = .memcpy src →
    srcStart.toNat + nU64.toNat * desc.width.bytes ≤ memStart.size
private structure LoopPost (P : Prog) (fn : FnInfo) (liveIn : Array (Array Bool))
    (desc : MemKernelDesc) (hiStart memStart : ByteArray)
    (i0 dstIdx0 dstStart srcStart nU64 : UInt64) (hmemS : memStart.size < USize.size)
    (fitD : dstStart.toNat + nU64.toNat * desc.width.bytes ≤ memStart.size)
    (fitS : ∀ src, desc.op = .memcpy src →
      srcStart.toNat + nU64.toNat * desc.width.bytes ≤ memStart.size)
    (k rem : Nat) (hk : k + rem = nU64.toNat) (pc : USize) (hi mem : ByteArray)
    (hmemSz : mem.size = memStart.size) : Prop where
  res : ∃ (pcEnd : USize) (hiEnd memEnd : ByteArray),
    pcEnd.toNat = fn.entry.toNat + desc.exitOff ∧ LocalSteps P pc hi mem pcEnd hiEnd memEnd ∧
    hiEnd.size = hiStart.size ∧ memEnd.size = memStart.size ∧
    getSlotD hiEnd desc.sIdx = i0 + UInt64.ofNat nU64.toNat ∧
    (∀ sO, desc.sDstIdx? = some sO → getSlotD hiEnd sO = dstIdx0 + UInt64.ofNat nU64.toNat) ∧
    (∀ sC cVal, desc.constFixup? = some (sC, cVal) → getSlotD hiEnd sC = cVal) ∧
    (∀ s : Slot, s.toNat < fn.numSlots.toNat →
      (liveIn.getD desc.exitOff #[]).getD s.toNat false = true → s ≠ desc.sIdx →
      (∀ sO, desc.sDstIdx? = some sO → s ≠ sO) →
      (∀ sC cVal, desc.constFixup? = some (sC, cVal) → s ≠ sC) →
      getSlotD hiEnd s = getSlotD hiStart s) ∧
    (∀ valSrc, desc.op = .memset valSrc →
      memEnd = seqMemSetBA desc.width (evalValSrcD valSrc hiStart)
        (dstStart.toNat + k * desc.width.bytes) rem mem (hmemSz.symm ▸ hmemS)
        (by rw [hmemSz]; have h := Nat.add_mul k rem desc.width.bytes; rw [hk] at h; omega)) ∧
    (∀ src (hOp : desc.op = .memcpy src),
      memEnd = seqMemCpyBA desc.width (dstStart.toNat + k * desc.width.bytes)
        (srcStart.toNat + k * desc.width.bytes) rem mem (hmemSz.symm ▸ hmemS)
        (by rw [hmemSz]; have h := Nat.add_mul k rem desc.width.bytes; rw [hk] at h; omega)
        (by rw [hmemSz]; have := fitS src hOp; have h := Nat.add_mul k rem desc.width.bytes
            rw [hk] at h; omega))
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
    (∀ src, desc.op = .memcpy src →
      (evalAddrSlotD desc.width src hi (getSlotD hi sIdx)).toUSize.toNat +
        desc.width.bytes ≤ mem.size) := by
  have hdE := ld.dElem k hkLt
  refine ⟨by rw [← hv.sIdxEq, hdidx, inv_slots_agree_addr (w := desc.width) hv.dstInv hinv0,
      hdE.1, hdE.2.2.1, hmemSz]; exact hdE.2.2.2,
    fun src hOp => by
      have hsE := ld.sElem src hOp k hkLt; have hI := hv.opInv; rw [hOp] at hI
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
    unfold initMemSymState; rw [hC]; simp only [hcLt, ↓reduceIte]
    simpa using array_getD_setBang (Array.replicate fn.numSlots.toNat false)
      hc.toNat hc.toNat true false (by simp [Array.size_replicate]; exact hcLt)
  have hinitSz : (initMemSymState fn.numSlots.toNat hinfo.hCmp?).slots.size = fn.numSlots.toNat ∧
      (initMemSymState fn.numSlots.toNat hinfo.hCmp?).written.size = fn.numSlots.toNat := by
    unfold initMemSymState; rw [hC]; simp [hcLt, Array.size_ofFn, Array.size_replicate]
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
      i0 dstIdx0 dstStart srcStart (hmemSz.symm ▸ ld.memS))
    (hpR : LoopPost P fn liveIn desc hiStart memStart i0 dstIdx0 dstStart srcStart nU64
      ld.memS ld.fitD ld.fitS (k + 1) r (by omega) pcN hiN memN hmemN) :
    LoopPost P fn liveIn desc hiStart memStart i0 dstIdx0 dstStart srcStart nU64
      ld.memS ld.fitD ld.fitS k (r + 1) hk pc hi mem hmemSz := by
  obtain ⟨pcE, hiE, memE, hpcE, hstepsR, hhiE, hmemE, hIE, hDE, hFE, hLE, hSetE, hCpyE⟩ := hpR.res
  refine ⟨⟨pcE, hiE, memE, hpcE, .trans hsteps1 hstepsR, hhiE, hmemE, hIE, hDE, hFE, hLE,
    fun valSrc hOp => ?_, fun src hOp => ?_⟩⟩
  · obtain ⟨_, hm1⟩ := ip.setEq valSrc hOp
    rw [hSetE valSrc hOp]; conv => rhs; unfold seqMemSetBA
    exact seqMemSetBA_congr (by rw [Nat.succ_mul]; omega) rfl hm1
  · obtain ⟨_, _, hm1⟩ := ip.cpyEq src hOp
    rw [hCpyE src hOp]; conv => rhs; unfold seqMemCpyBA
    exact seqMemCpyBA_congr (by rw [Nat.succ_mul]; omega) (by rw [Nat.succ_mul]; omega) rfl hm1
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
        ld.memS ld.fitD ld.fitS k rem hk pc hi mem hmemSz := by
  intro rem; induction rem with
  | zero =>
    intro k hk pc hi mem hpc hhiSz hmemSz hidx hdidx hinv0 hlive0
    have hkEq : k = nU64.toNat := by omega
    subst hkEq
    obtain ⟨_, _, _, pc', hi', hpc', hsteps, hhi'Sz, hag⟩ := matchMemHeaders?_exec ld.wf ld.code
      (hhiSz.symm ▸ ld.ns) (hhiSz.symm ▸ ld.hiS) (hmemSz.symm ▸ ld.memS) hmemL
      hv.sIdxLt hv.lim_lt (fun hc hC => (hv.hCmpOk hc hC).1) hpc
    rw [show loopCond hinfo.inclusive (getSlotD hi hinfo.sIdx) (evalLimSlotD hinfo.lim hi) =
        false from by rw [← hv.sIdxEq, hidx, inv_slots_agree_lim hv.limInv hinv0]; exact hcondF]
      at hpc'
    simp only [Bool.false_eq_true, ↓reduceIte, ← hv.exitEq] at hpc'
    refine ⟨⟨pc', hi', mem, hpc', hsteps, hhi'Sz.trans hhiSz, hmemSz,
      (hag desc.sIdx (hv.sIdxEq.symm ▸ hv.sIdxLt)
        (fun h => (hv.hCmpOk _ h).2.1 hv.sIdxEq)).trans hidx,
      fun sO hO => ?_, (fun _ _ hF => by rw [hv.fixUnrot rfl] at hF; cases hF),
      fun s hs hlv hneI hneO _ =>
        (hag s hs (fun h => by rw [hcmp_dead_unrot heval hv h] at hlv; cases hlv)).trans
          (hlive0 s hs hlv hneI hneO),
      fun _ _ => rfl, fun _ _ => rfl⟩⟩
    rcases hv.dstIdxProp with hN | ⟨_, hS, _, hL, _⟩
    · rw [hN] at hO; cases hO
    · rw [hS] at hO; cases Option.some.inj hO
      rw [hag sO hL (fun h => (hv.hCmpOk sO h).2.2.1 sO hS rfl)]; simpa [hS] using hdidx
  | succ r ih =>
    intro k hk pc hi mem hpc hhiSz hmemSz hidx hdidx hinv0 hlive0
    have hkLt : k < nU64.toNat := by omega
    have hmem0 : mem.size < USize.size := hmemSz.symm ▸ ld.memS
    obtain ⟨hhdrLt, _, _, pcB, hiB, hpcB, hstepH, hhiBSz, hagH⟩ := matchMemHeaders?_exec ld.wf
      ld.code (hhiSz.symm ▸ ld.ns) (hhiSz.symm ▸ ld.hiS) hmem0 hmemL hv.sIdxLt hv.lim_lt
      (fun hc hC => (hv.hCmpOk hc hC).1) hpc
    rw [show loopCond hinfo.inclusive (getSlotD hi hinfo.sIdx) (evalLimSlotD hinfo.lim hi) =
        true from by
          rw [← hv.sIdxEq, hidx, inv_slots_agree_lim hv.limInv hinv0]; exact hcondT k hkLt] at hpcB
    simp only [↓reduceIte] at hpcB
    obtain ⟨hdstFit, hsrcFit⟩ := loop_iter_fits ld hv hkLt hmemSz hidx hdidx hinv0
    obtain ⟨pcNext, hiNext, memNext, hpcNext, hstepsB, hinvEnd⟩ :=
      evalMemBody_exec ld.wf hhdrLt ld.code (hhiSz.symm ▸ ld.ns) (hhiSz.symm ▸ ld.hiS) hmem0
        (initMemSymState_inv hv.nsLe hhiBSz hmem0 hagH) heval hv.stored hv.swEq hv.diEq hv.daEq
        hv.sub1Eq hv.opEq hdstFit hsrcFit pcB hpcB
    have hsteps1 : LocalSteps P pc hi mem pcNext hiNext memNext := by
      rcases hstepsB with ⟨rfl, rfl, rfl, _⟩ | hloc; · exact hstepH
      exact .trans hstepH hloc
    have hdE := ld.dElem k hkLt
    have ip := iter_post_step (hmem0 := hmem0) hv hinv0 (hv.sIdxEq ▸ hidx) (hv.sIdxEq ▸ hdidx)
      (ld.stepI k hkLt) (fun sO hO => ld.stepD sO hO k hkLt) hinvEnd
      ⟨hdE.1, hdE.2.1, hdE.2.2.1, hmemSz.symm ▸ hdE.2.2.2⟩
      (fun src hOp => let hsE := ld.sElem src hOp k hkLt
        ⟨hsE.1, hsE.2.1, hsE.2.2.1, hmemSz.symm ▸ hsE.2.2.2⟩)
    have hI1' : getSlotD hiNext desc.sIdx = i0 + UInt64.ofNat (k + 1) := hv.sIdxEq.symm ▸ ip.i1
    have hdidx1 : getSlotD hiNext (desc.sDstIdx?.getD desc.sIdx) =
        dstIdx0 + UInt64.ofNat (k + 1) := by
      cases hsd : desc.sDstIdx? with
      | none => rw [ld.dst0Eq hsd]; simpa [hsd] using hI1'
      | some sO => simpa [hsd] using ip.d1 sO hsd
    exact loopPost_succ ld hsteps1 ip (ih (k + 1) (by omega) pcNext hiNext memNext hpcNext
      (ip.hiSz.trans hhiSz) (ip.memSz.trans hmemSz) hI1' hdidx1 ip.unwr (fun s hs hlv hneI hneO =>
        ip.live s hs (Or.inr (hv.exitEq ▸ hlv)) (hv.sIdxEq ▸ hneI) hneO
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
        ld.memS ld.fitD ld.fitS k (rem + 1) hk pc hi mem hmemSz := by
  let BodySt := stBody.stored = true ∧ stBody.storeWidth? = some desc.width ∧
      stBody.dstIdx? = some (desc.sDstIdx?.getD linfo.sIdx) ∧ stBody.dstAddr? = some desc.dst ∧
      stBody.dstIdxSub1 = desc.dstIdxSub1 ∧ stBody.op? = some desc.op
  have hbodySt : BodySt := by
    have hszB := evalMemBody_trace (ns := fn.numSlots.toNat) (by simp [initMemSymState]) heval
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
          hi hiNext mem memNext i0 dstIdx0 dstStart srcStart (hmemSz.symm ▸ ld.memS) := by
    intro k hkLt pc hi mem hpc hhiSz hmemSz hidx hdidx hinv0
    have hmem0 : mem.size < USize.size := hmemSz.symm ▸ ld.memS
    obtain ⟨hdstFit, hsrcFit⟩ := loop_iter_fits ld hv hkLt hmemSz hidx hdidx hinv0
    obtain ⟨pcL, hiL, memL, hpcL, hstepsB, hinvB⟩ :=
      evalMemBody_exec ld.wf hlatchLt ld.code (hhiSz.symm ▸ ld.ns) (hhiSz.symm ▸ ld.hiS) hmem0
        (initMemSymState_inv hv.nsLe rfl hmem0 (fun _ _ _ => rfl)) heval hbodySt.1 hbodySt.2.1
        hbodySt.2.2.1 hbodySt.2.2.2.1 hbodySt.2.2.2.2.1 hbodySt.2.2.2.2.2 hdstFit hsrcFit pc hpc
    obtain ⟨_, _, _, pcNext, hiNext, hpcNext, hstepL, hinvEnd⟩ :=
      matchMemRotLatch?_exec ld.wf ld.code (hhiSz.symm ▸ ld.ns) (hhiSz.symm ▸ ld.hiS) hmem0
        hm hsym hinvB hv.sIdxLt hv.lim_lt (fun hc hC => (hv.hCmpOk hc hC).1) hpcL
    have hdE := ld.dElem k hkLt
    have ip := iter_post_step (hmem0 := hmem0) hv hinv0 (hv.sIdxEq ▸ hidx) (hv.sIdxEq ▸ hdidx)
      (ld.stepI k hkLt) (fun sO hO => ld.stepD sO hO k hkLt) hinvEnd
      ⟨hdE.1, hdE.2.1, hdE.2.2.1, hmemSz.symm ▸ hdE.2.2.2⟩
      (fun src hOp => let hsE := ld.sElem src hOp k hkLt
        ⟨hsE.1, hsE.2.1, hsE.2.2.1, hmemSz.symm ▸ hsE.2.2.2⟩)
    rw [ip.i1, inv_slots_agree_lim hv.limInv ip.unwr] at hpcNext
    refine ⟨pcNext, hiNext, memL, hpcNext, ?_, ip⟩
    rcases hstepsB with ⟨rfl, rfl, rfl, _⟩ | hloc
    · exact hstepL
    · exact .trans hloc hstepL
  intro rem; induction rem with
  | zero =>
    intro k hk pc hi mem hpc hhiSz hmemSz hidx hdidx hinv0
    have hk1 : k + 1 = nU64.toNat := by omega
    obtain ⟨pcE, hiE, memE, hpcE, hsteps1, ip⟩ :=
      hstepOne k (by omega) pc hi mem hpc hhiSz hmemSz hidx hdidx hinv0
    rw [hk1, hcondF] at hpcE; simp only [Bool.false_eq_true, ↓reduceIte, ← hv.exitEq] at hpcE
    exact ⟨⟨pcE, hiE, memE, hpcE, hsteps1, ip.hiSz.trans hhiSz, ip.memSz.trans hmemSz,
      hk1 ▸ hv.sIdxEq.symm ▸ ip.i1, fun sO hO => hk1 ▸ ip.d1 sO hO, ip.f1,
      fun s hs hlv hneI hneO hneC =>
        ip.live s hs (Or.inr (hv.exitEq ▸ hlv)) (hv.sIdxEq ▸ hneI) hneO hneC,
      fun valSrc hOp => (ip.setEq valSrc hOp).2, fun src hOp => (ip.cpyEq src hOp).2.2⟩⟩
  | succ r ih =>
    intro k hk pc hi mem hpc hhiSz hmemSz hidx hdidx hinv0
    obtain ⟨pcN, hiN, memN, hpcN, hsteps1, ip⟩ :=
      hstepOne k (by omega) pc hi mem hpc hhiSz hmemSz hidx hdidx hinv0
    rw [hcondT k (by omega)] at hpcN; simp only [↓reduceIte] at hpcN
    have hI1' : getSlotD hiN desc.sIdx = i0 + UInt64.ofNat (k + 1) := hv.sIdxEq.symm ▸ ip.i1
    have hdidx1 : getSlotD hiN (desc.sDstIdx?.getD desc.sIdx) =
        dstIdx0 + UInt64.ofNat (k + 1) := by
      cases hsd : desc.sDstIdx? with
      | none => rw [ld.dst0Eq hsd]; simpa [hsd] using hI1'
      | some sO => simpa [hsd] using ip.d1 sO hsd
    exact loopPost_succ ld hsteps1 ip (ih (k + 1) (by omega) pcN hiN memN hpcN
      (ip.hiSz.trans hhiSz) (ip.memSz.trans hmemSz) hI1' hdidx1 ip.unwr)

end LoopInd

/-! ## 7. Public Soundness, Side-Table & `FrameLiveRel` Refinement Theorems -/
private theorem tryMemHeaders_sound {fn : FnInfo} {slice : Array Instr}
    {liveIn : Array (Array Bool)} {hdr : Nat} {cands : List MemHeaderInfo}
    {desc : MemKernelDesc} (ht : tryMemHeaders fn slice liveIn hdr cands = some desc) :
    ∃ hinfo stEnd, hinfo ∈ cands ∧
      evalMemBody fn.entry.toNat slice hinfo.sIdx hdr false slice.size hinfo.bodyOff
        (initMemSymState fn.numSlots.toNat hinfo.hCmp?) = some stEnd ∧
      ValidMemDesc fn.numSlots.toNat liveIn hdr hinfo.bodyOff hinfo.exitOff hinfo.sIdx
        hinfo.lim hinfo.inclusive false hinfo.hCmp? stEnd desc := by
  induction cands with
  | nil => simp [tryMemHeaders] at ht
  | cons hinfo rest ih =>
    unfold tryMemHeaders at ht
    cases he : evalMemBody fn.entry.toNat slice hinfo.sIdx hdr false slice.size hinfo.bodyOff
        (initMemSymState fn.numSlots.toNat hinfo.hCmp?) with
    | none =>
      simp only [he] at ht; obtain ⟨h', st', hm', he', hv'⟩ := ih ht
      exact ⟨h', st', List.mem_cons_of_mem _ hm', he', hv'⟩
    | some st =>
      simp only [he] at ht
      cases hv : validateMemState fn liveIn hdr hinfo.bodyOff hinfo.exitOff hinfo.sIdx
          hinfo.lim hinfo.inclusive false hinfo.hCmp? st with
      | some d =>
        simp only [hv, Option.some.injEq] at ht; subst ht
        exact ⟨hinfo, st, List.mem_cons_self, he, validateMemState_props hv⟩
      | none =>
        simp only [hv] at ht; obtain ⟨h', st', hm', he', hv'⟩ := ih ht
        exact ⟨h', st', List.mem_cons_of_mem _ hm', he', hv'⟩
private theorem checkMemKernelAt_cases {fns : Array FnInfo} {fn : FnInfo} {slice : Array Instr}
    {liveIn : Array (Array Bool)} {hdr : Nat} {desc : MemKernelDesc}
    (hchk : checkMemKernelAt fns fn slice liveIn hdr = some desc) :
    (∃ hinfo stEnd, hinfo ∈ matchMemHeaders? fn.entry.toNat slice hdr ∧
      evalMemBody fn.entry.toNat slice hinfo.sIdx hdr false slice.size hinfo.bodyOff
        (initMemSymState fn.numSlots.toNat hinfo.hCmp?) = some stEnd ∧
      ValidMemDesc fn.numSlots.toNat liveIn hdr hinfo.bodyOff hinfo.exitOff hinfo.sIdx
        hinfo.lim hinfo.inclusive false hinfo.hCmp? stEnd desc) ∨
    (∃ latch linfo stBody stEnd, matchMemRotLatch? fn.entry.toNat slice hdr latch = some linfo ∧
      evalMemBody fn.entry.toNat slice linfo.sIdx linfo.latchOff true slice.size hdr
        (initMemSymState fn.numSlots.toNat none) = some stBody ∧
      stepMemRotLatchSym linfo stBody = some stEnd ∧
      ValidMemDesc fn.numSlots.toNat liveIn hdr hdr linfo.exitOff linfo.sIdx
        linfo.lim linfo.inclusive true linfo.hCmp? stEnd desc) := by
  unfold checkMemKernelAt at hchk
  by_cases hpre : (fn.numSlots.toNat == 0 || 65536 < fn.numSlots.toNat ||
      liveIn.size != slice.size) = true
  · simp [hpre] at hchk
  simp only [Bool.eq_false_iff.mpr hpre, Bool.false_eq_true, ↓reduceIte] at hchk
  cases ht : tryMemHeaders fn slice liveIn hdr (matchMemHeaders? fn.entry.toNat slice hdr) with
  | some d =>
    simp only [ht, Option.some.injEq] at hchk; subst hchk; exact Or.inl (tryMemHeaders_sound ht)
  | none =>
    simp only [ht] at hchk
    cases hf : findMemRotLatchAux fn.entry.toNat slice hdr (slice.size - hdr) hdr with
    | none => simp [hf] at hchk
    | some linfo =>
      simp only [hf] at hchk
      cases he : evalMemBody fn.entry.toNat slice linfo.sIdx linfo.latchOff true slice.size hdr
          (initMemSymState fn.numSlots.toNat none) with
      | none => simp [he] at hchk
      | some stBody =>
        simp only [he] at hchk
        cases hs : stepMemRotLatchSym linfo stBody with
        | none => simp [hs] at hchk
        | some stEnd =>
          simp only [hs] at hchk; obtain ⟨latch, hm⟩ := findMemRotLatchAux_sound hf
          exact Or.inr ⟨latch, linfo, stBody, stEnd, hm, he, hs, validateMemState_props hchk⟩
private theorem withMemSlotHi_ok {hi mem hi' mem' : ByteArray} {hhi : hi.size < USize.size}
    {s : Slot} {k : UInt64 → Frame.SlotOk hi s → KernelLinOut Unit}
    (h : withMemSlotHi hi hhi s (fun _ => KernelLinOut.fallback hi mem) k = .ok () hi' mem') :
    ∃ hs : Frame.SlotOk hi s, k (getSlotD hi s) hs = .ok () hi' mem' := by
  unfold withMemSlotHi at h; split at h; rotate_left; cases h
  rename_i hm; dsimp only at h
  have hs : Frame.SlotOk hi s := (memSlotByteOkU_iff hhi).mp hm
  refine ⟨hs, ?_⟩; rwa [getSlotD_eq hs hhi]
private def evalOptSlotD (s? : Option Slot) (hi : ByteArray) : UInt64 :=
  match s? with | none => 0 | some s => getSlotD hi s
private theorem withMemOptSlotHi_ok {hi mem hi' mem' : ByteArray} {hhi : hi.size < USize.size}
    {s? : Option Slot} {k : UInt64 → KernelLinOut Unit}
    (h : withMemOptSlotHi hi hhi s? (fun _ => KernelLinOut.fallback hi mem) k = .ok () hi' mem') :
    k (evalOptSlotD s? hi) = .ok () hi' mem' := by
  cases s? with
  | none => exact h
  | some s =>
    unfold withMemOptSlotHi at h; dsimp only at h
    obtain ⟨_, h'⟩ := withMemSlotHi_ok h; exact h'
private theorem withLimHi_ok {hi mem hi' mem' : ByteArray} {hhi : hi.size < USize.size}
    (lim : MemLim) (k : UInt64 → KernelLinOut Unit)
    (h : (match lim with
      | .imm v => k v
      | .slot sL => withMemSlotHi hi hhi sL (fun _ => KernelLinOut.fallback hi mem)
          fun v _ => k v) = .ok () hi' mem') :
    k (evalLimSlotD lim hi) = .ok () hi' mem' := by
  cases lim with
  | imm v => exact h
  | slot sL => obtain ⟨_, h'⟩ := withMemSlotHi_ok h; exact h'
private def applyKernelSlots (desc : MemKernelDesc) (iEnd dstIdx0 nU64 : UInt64)
    (get : Slot → UInt64) (s : Slot) : UInt64 :=
  if s = desc.sIdx then iEnd
  else if desc.sDstIdx? = some s then dstIdx0 + nU64
  else match desc.constFixup? with
    | some (sC, cVal) => if s = sC then cVal else get s
    | none => get s
private theorem applyKernelSlots_eq {desc : MemKernelDesc} {iEnd dstIdx0 nU64 : UInt64}
    {g0 g1 g2 g3 : Slot → UInt64}
    (h1 : ∀ s, g1 s = if s = desc.sIdx then iEnd else g0 s)
    (h2 : ∀ s, g2 s = match desc.sDstIdx? with
      | none => g1 s | some sO => if s = sO then dstIdx0 + nU64 else g1 s)
    (h3 : ∀ s, g3 s = match desc.constFixup? with
      | none => g2 s | some (sC, cVal) => if s = sC then cVal else g2 s)
    (hno : ∀ sO, desc.sDstIdx? = some sO → sO ≠ desc.sIdx)
    (hcf : ∀ sC cVal, desc.constFixup? = some (sC, cVal) →
      sC ≠ desc.sIdx ∧ ∀ sO, desc.sDstIdx? = some sO → sC ≠ sO)
    (s : Slot) : g3 s = applyKernelSlots desc iEnd dstIdx0 nU64 g0 s := by
  have h2' : g2 s = if s = desc.sIdx then iEnd
      else if desc.sDstIdx? = some s then dstIdx0 + nU64 else g0 s := by
    rw [h2]; cases hsd : desc.sDstIdx? with
    | none => rw [h1]; by_cases ha : s = desc.sIdx <;> simp [ha]
    | some sO =>
      rw [h1]; by_cases ha : s = desc.sIdx
      · subst ha; simp [Ne.symm (hno sO hsd)]
      · by_cases hb : s = sO
        · subst hb; simp [ha]
        · simp [ha, hb, Ne.symm hb]
  rw [h3]; unfold applyKernelSlots
  cases hfx : desc.constFixup? with
  | none => exact h2'
  | some p =>
    rcases p with ⟨sC, cVal⟩; obtain ⟨hneCI, hneCO⟩ := hcf sC cVal hfx; rw [h2']
    by_cases ha : s = desc.sIdx
    · subst ha; simp [Ne.symm hneCI]
    · by_cases hb : desc.sDstIdx? = some s
      · simp [ha, hb, show s ≠ sC from fun h => hneCO s hb h.symm]
      · simp only [ha, hb, ↓reduceIte]
private theorem execMemKernelCore_unpack {desc : MemKernelDesc}
    {hi mem hi' mem' : ByteArray} {hhi : hi.size < USize.size} (hmem : mem.size < USize.size)
    (hsIdx : Frame.SlotOk hi desc.sIdx) (nU64 iEnd : UInt64) (hn0 : nU64 ≠ 0)
    (htc : computeTripCount? (getSlotD hi desc.sIdx) (evalLimSlotD desc.lim hi)
      desc.inclusive desc.idx32 desc.isRotated = some (nU64, iEnd))
    (dstIdx0 : UInt64) (hasDstUpd : Bool) (sO : Slot)
    (hsO : hasDstUpd = true → Frame.SlotOk hi sO)
    (hfix : memConstFixupOkU desc.constFixup? hi.usize = true) (oEnd : UInt64)
    (hdst0 : dstIdx0 = getSlotD hi (desc.sDstIdx?.getD desc.sIdx))
    (hdstNone : desc.sDstIdx? = none → dstIdx0 = getSlotD hi desc.sIdx ∧ hasDstUpd = false)
    (hdstSome : ∀ sO', desc.sDstIdx? = some sO' → hasDstUpd = true ∧ sO = sO' ∧
      oEnd = dstIdx0 + nU64 ∧ checkDstIdxWrap dstIdx0 nU64 desc.idx32 = true)
    (hrun : execMemKernelCore desc hi mem hhi hmem (getSlotD hi desc.sIdx)
        (getSlotD hi desc.dst.sBase) (evalOptSlotD desc.dst.sOff? hi) dstIdx0
        hasDstUpd sO hsIdx hsO hfix nU64 iEnd oEnd = .ok () hi' mem') :
    ∃ (hmem' : mem.size < USize.size) (nU64' iEnd' : UInt64),
      hi'.size = hi.size ∧ mem'.size = mem.size ∧
      computeTripCount? (getSlotD hi desc.sIdx) (evalLimSlotD desc.lim hi)
        desc.inclusive desc.idx32 desc.isRotated = some (nU64', iEnd') ∧
      ((nU64' = 0 ∧ hi' = hi ∧ mem' = mem) ∨
       (nU64' ≠ 0 ∧ ∃ dstIdx0' dstStart srcStart,
         dstIdx0' = getSlotD hi (desc.sDstIdx?.getD desc.sIdx) ∧
         (desc.sDstIdx? = none → dstIdx0' = getSlotD hi desc.sIdx) ∧
         (∀ sO, desc.sDstIdx? = some sO → checkDstIdxWrap dstIdx0' nU64' desc.idx32 = true) ∧
         (desc.dstIdxSub1 = true → dstIdx0' ≠ 0) ∧
         checkAddrRangeU64 mem.size.toUInt64 desc.width (memSub1 desc.dstIdxSub1 dstIdx0') nU64'
           (getSlotD hi desc.dst.sBase) (evalOptSlotD desc.dst.sOff? hi) desc.dst.disp
           desc.dst.sOff?.isSome desc.dst.off32 = some dstStart ∧
         (∀ valSrc, desc.op = .memset valSrc →
           ∃ hfitD, mem' = runMemSet desc.width (evalValSrcD valSrc hi)
             dstStart nU64'.toNat mem hmem' hfitD) ∧
         (∀ src, desc.op = .memcpy src →
           checkAddrRangeU64 mem.size.toUInt64 desc.width (getSlotD hi desc.sIdx) nU64'
             (getSlotD hi src.sBase) (evalOptSlotD src.sOff? hi)
             src.disp src.sOff?.isSome src.off32 = some srcStart ∧
           mem' = runMemCpy desc.width dstStart srcStart nU64'.toNat mem) ∧
         (∀ s : Slot, (∀ sO, desc.sDstIdx? = some sO → sO ≠ desc.sIdx) →
           (∀ sC cVal, desc.constFixup? = some (sC, cVal) → sC ≠ desc.sIdx ∧
             (∀ sO, desc.sDstIdx? = some sO → sC ≠ sO)) →
           getSlotD hi' s = applyKernelSlots desc iEnd' dstIdx0' nU64' (getSlotD hi) s))) := by
  unfold execMemKernelCore at hrun; dsimp only at hrun
  by_cases hsub : (desc.dstIdxSub1 && dstIdx0 == 0) = true
  · simp [hsub] at hrun
  have hsubNz : desc.dstIdxSub1 = true → dstIdx0 ≠ 0 := fun h1 h2 =>
    hsub (by simp [h1, h2])
  simp only [Bool.eq_false_iff.mpr hsub, Bool.false_eq_true, ↓reduceIte] at hrun
  obtain ⟨dstStart, hdarRaw, hrun⟩ := withAddrRangeU64_ok hrun
  have hdar' : checkAddrRangeU64 mem.size.toUInt64 desc.width (memSub1 desc.dstIdxSub1 dstIdx0) nU64
      (getSlotD hi desc.dst.sBase) (evalOptSlotD desc.dst.sOff? hi)
      desc.dst.disp desc.dst.sOff?.isSome desc.dst.off32 = some dstStart := by
    rw [← mem_usize_toUInt64 hmem]; exact hdarRaw
  have hfitD : dstStart.toNat + nU64.toNat * desc.width.bytes ≤ mem.size :=
    checkAddrRangeU64_fit hmem hdar'
  let hi1 := Frame.set hi desc.sIdx iEnd hsIdx hhi
  have hhi1Sz : hi1.size = hi.size := Frame.set_size ..
  let hi2 := if hd : hasDstUpd = true then
    Frame.set hi1 sO oEnd (by unfold Frame.SlotOk; rw [hhi1Sz]; exact hsO hd) (hhi1Sz ▸ hhi)
    else hi1
  have hhi2P : hi2.size = hi.size ∧ ∀ s, getSlotD hi2 s = match desc.sDstIdx? with
      | none => getSlotD hi1 s
      | some sO' => if s = sO' then dstIdx0 + nU64 else getSlotD hi1 s := by
    cases hsd : desc.sDstIdx? with
    | none =>
      have hhd : hasDstUpd = false := (hdstNone hsd).2
      have hhi2Eq : hi2 = hi1 := by dsimp only [hi2]; simp [hhd]
      rw [hhi2Eq]; exact ⟨hhi1Sz, fun _ => rfl⟩
    | some sO' =>
      obtain ⟨hhd, hsEq, hoEq, _⟩ := hdstSome sO' hsd
      have hhi2Eq : hi2 = Frame.set hi1 sO' (dstIdx0 + nU64)
          (by unfold Frame.SlotOk; rw [hhi1Sz]; exact hsEq ▸ hsO hhd) (hhi1Sz ▸ hhi) := by
        dsimp only [hi2]; subst hsEq; subst hoEq; simp [hhd]
      rw [hhi2Eq]
      exact ⟨(Frame.set_size ..).trans hhi1Sz,
        fun s => getSlotD_set _ (by rw [hhi1Sz]; exact hhi)⟩
  have hFinish : ∀ mOut, (match hcf : desc.constFixup? with
        | none => KernelLinOut.ok () hi2 mOut
        | some (sC, cVal) =>
          have hhi2 : hi2.size < USize.size := hhi2P.1 ▸ hhi
          have hsC0 : sC.toNat * 8 + 7 < hi.size :=
            (memSlotByteOkU_iff hhi).mp (by simpa [memConstFixupOkU, hcf] using hfix)
          have hsC : Frame.SlotOk hi2 sC := by unfold Frame.SlotOk; rw [hhi2P.1]; exact hsC0
          KernelLinOut.ok () (Frame.set hi2 sC cVal hsC hhi2) mOut) = .ok () hi' mem' →
      mOut = mem' ∧ hi'.size = hi.size ∧ ∀ s, getSlotD hi' s = match desc.constFixup? with
      | none => getSlotD hi2 s | some (sC, cVal) => if s = sC then cVal else getSlotD hi2 s := by
    intro mOut hm
    split at hm
    · rename_i hcf
      simp only [KernelLinOut.ok.injEq, true_and] at hm
      exact ⟨hm.2, hm.1 ▸ hhi2P.1, fun _ => by simp only [hcf]; exact hm.1 ▸ rfl⟩
    · rename_i sC cVal hcf
      simp only [KernelLinOut.ok.injEq, true_and] at hm
      have hhi2 : hi2.size < USize.size := hhi2P.1 ▸ hhi
      have hsC0 : sC.toNat * 8 + 7 < hi.size :=
        (memSlotByteOkU_iff hhi).mp (by simpa [memConstFixupOkU, hcf] using hfix)
      have hsC : Frame.SlotOk hi2 sC := by unfold Frame.SlotOk; rw [hhi2P.1]; exact hsC0
      exact ⟨hm.2, hm.1 ▸ (Frame.set_size ..).trans hhi2P.1,
        fun s => by simp only [hcf]; exact hm.1 ▸ getSlotD_set hsC hhi2⟩
  have mkSlots : hi'.size = hi.size → (∀ s, getSlotD hi' s = match desc.constFixup? with
        | none => getSlotD hi2 s | some (sC, cVal) => if s = sC then cVal else getSlotD hi2 s) →
      ∀ s, (∀ sO', desc.sDstIdx? = some sO' → sO' ≠ desc.sIdx) →
        (∀ sC cVal, desc.constFixup? = some (sC, cVal) → sC ≠ desc.sIdx ∧
          ∀ sO', desc.sDstIdx? = some sO' → sC ≠ sO') →
        getSlotD hi' s = applyKernelSlots desc iEnd dstIdx0 nU64 (getSlotD hi) s :=
    fun _ hhi'Get s hno hcf =>
      applyKernelSlots_eq (fun _ => getSlotD_set hsIdx hhi) hhi2P.2 hhi'Get hno hcf s
  cases hop : desc.op with
  | memset valSrc =>
    rw [hop] at hrun; dsimp only at hrun
    have hmS : ∃ mOut, mOut = runMemSet desc.width (evalValSrcD valSrc hi)
          dstStart nU64.toNat mem hmem hfitD ∧
        (match hcf : desc.constFixup? with
          | none => KernelLinOut.ok () hi2 mOut
          | some (sC, cVal) =>
            have hhi2 : hi2.size < USize.size := hhi2P.1 ▸ hhi
            have hsC0 : sC.toNat * 8 + 7 < hi.size :=
              (memSlotByteOkU_iff hhi).mp (by simpa [memConstFixupOkU, hcf] using hfix)
            have hsC : Frame.SlotOk hi2 sC := by unfold Frame.SlotOk; rw [hhi2P.1]; exact hsC0
            KernelLinOut.ok () (Frame.set hi2 sC cVal hsC hhi2) mOut) = .ok () hi' mem' := by
      cases valSrc with
      | const c => refine ⟨_, by rw [runMemSetU_eq_seq, ← runMemSet_eq_seq]; rfl, hrun⟩
      | slot sV =>
        obtain ⟨_, hrun'⟩ := withMemSlotHi_ok hrun
        refine ⟨_, by rw [runMemSetU_eq_seq, ← runMemSet_eq_seq]; rfl, hrun'⟩
    rcases hmS with ⟨mOut, hmEqU, hfRun⟩
    obtain ⟨hmEq, hhi'Sz, hhi'Get⟩ := hFinish mOut hfRun; subst hmEq
    exact ⟨hmem, nU64, iEnd, hhi'Sz,
      by rw [hmEqU, runMemSet_eq_seq, seqMemSetBA_size], htc,
      Or.inr ⟨hn0, dstIdx0, dstStart, 0, hdst0,
        fun h => (hdstNone h).1, fun sO' h => (hdstSome sO' h).2.2.2, hsubNz, hdar',
        (fun _ h => by cases h; exact ⟨hfitD, hmEqU⟩),
        (fun _ h => by cases h), mkSlots hhi'Sz hhi'Get⟩⟩
  | memcpy src =>
    rw [hop] at hrun; dsimp only at hrun
    obtain ⟨_, hrun⟩ := withMemSlotHi_ok hrun
    have hrun := withMemOptSlotHi_ok hrun
    obtain ⟨srcStart, hsarRaw, hrun⟩ := withAddrRangeU64_ok hrun
    have hsar' : checkAddrRangeU64 mem.size.toUInt64 desc.width (getSlotD hi desc.sIdx) nU64
        (getSlotD hi src.sBase) (evalOptSlotD src.sOff? hi)
        src.disp src.sOff?.isSome src.off32 = some srcStart := by
      rw [← mem_usize_toUInt64 hmem]; exact hsarRaw
    obtain ⟨hmEq, hhi'Sz, hhi'Get⟩ := hFinish _ hrun
    have hfitS : srcStart.toNat + nU64.toNat * desc.width.bytes ≤ mem.size :=
      checkAddrRangeU64_fit hmem hsar'
    have hmEqU : mem' = runMemCpy desc.width dstStart srcStart nU64.toNat mem := by
      rw [← hmEq]
      exact runMemCpyU_eq desc.width dstStart srcStart nU64 mem hmem hfitD hfitS
    have hmSz : mem'.size = mem.size := by
      rw [hmEqU, runMemCpy_eq_seq_any desc.width dstStart srcStart nU64.toNat mem hmem hfitD hfitS,
        seqMemCpyBA_size]
    exact ⟨hmem, nU64, iEnd, hhi'Sz, hmSz, htc,
      Or.inr ⟨hn0, dstIdx0, dstStart, srcStart, hdst0,
        fun h => (hdstNone h).1, fun sO' h => (hdstSome sO' h).2.2.2, hsubNz, hdar',
        (fun _ h => by cases h), (fun _ h => by cases h; exact ⟨hsar', hmEqU⟩),
        mkSlots hhi'Sz hhi'Get⟩⟩
private theorem execMemKernelHi_unpack {desc : MemKernelDesc}
    {hi mem hi' mem' : ByteArray} {hhi : hi.size < USize.size}
    (hrun : execMemKernelHi desc hi mem hhi = .ok () hi' mem') :
    ∃ (hmem : mem.size < USize.size) (nU64 iEnd : UInt64),
      hi'.size = hi.size ∧ mem'.size = mem.size ∧
      computeTripCount? (getSlotD hi desc.sIdx) (evalLimSlotD desc.lim hi)
        desc.inclusive desc.idx32 desc.isRotated = some (nU64, iEnd) ∧
      ((nU64 = 0 ∧ hi' = hi ∧ mem' = mem) ∨
       (nU64 ≠ 0 ∧ ∃ dstIdx0 dstStart srcStart,
         dstIdx0 = getSlotD hi (desc.sDstIdx?.getD desc.sIdx) ∧
         (desc.sDstIdx? = none → dstIdx0 = getSlotD hi desc.sIdx) ∧
         (∀ sO, desc.sDstIdx? = some sO → checkDstIdxWrap dstIdx0 nU64 desc.idx32 = true) ∧
         (desc.dstIdxSub1 = true → dstIdx0 ≠ 0) ∧
         checkAddrRangeU64 mem.size.toUInt64 desc.width (memSub1 desc.dstIdxSub1 dstIdx0) nU64
           (getSlotD hi desc.dst.sBase) (evalOptSlotD desc.dst.sOff? hi) desc.dst.disp
           desc.dst.sOff?.isSome desc.dst.off32 = some dstStart ∧
         (∀ valSrc, desc.op = .memset valSrc →
           ∃ hfitD, mem' = runMemSet desc.width (evalValSrcD valSrc hi)
             dstStart nU64.toNat mem hmem hfitD) ∧
         (∀ src, desc.op = .memcpy src →
           checkAddrRangeU64 mem.size.toUInt64 desc.width (getSlotD hi desc.sIdx) nU64
             (getSlotD hi src.sBase) (evalOptSlotD src.sOff? hi)
             src.disp src.sOff?.isSome src.off32 = some srcStart ∧
           mem' = runMemCpy desc.width dstStart srcStart nU64.toNat mem) ∧
         (∀ s : Slot, (∀ sO, desc.sDstIdx? = some sO → sO ≠ desc.sIdx) →
           (∀ sC cVal, desc.constFixup? = some (sC, cVal) → sC ≠ desc.sIdx ∧
             (∀ sO, desc.sDstIdx? = some sO → sC ≠ sO)) →
           getSlotD hi' s = applyKernelSlots desc iEnd dstIdx0 nU64 (getSlotD hi) s))) := by
  unfold execMemKernelHi at hrun
  by_cases hmem : mem.size < USize.size; rotate_left; simp [hmem] at hrun
  simp only [hmem, ↓reduceDIte] at hrun
  obtain ⟨hsIdx, hrun⟩ := withMemSlotHi_ok hrun
  split at hrun; rotate_left; cases hrun
  rename_i hfix
  have hrun := withLimHi_ok desc.lim _ hrun
  obtain ⟨_, hrun⟩ := withMemSlotHi_ok hrun
  have hrun := withMemOptSlotHi_ok hrun
  rw [withTripCount_eq] at hrun
  obtain ⟨nU64, iEnd, htc⟩ : ∃ nU64 iEnd, computeTripCount? (getSlotD hi desc.sIdx)
      (evalLimSlotD desc.lim hi) desc.inclusive desc.idx32 desc.isRotated = some (nU64, iEnd) := by
    cases h : computeTripCount? (getSlotD hi desc.sIdx) (evalLimSlotD desc.lim hi)
        desc.inclusive desc.idx32 desc.isRotated with
    | none => simp [h] at hrun
    | some p => exact ⟨p.1, p.2, rfl⟩
  rw [htc] at hrun; dsimp only at hrun
  by_cases hn0 : (nU64 == 0) = true
  · simp only [hn0, ↓reduceIte, KernelLinOut.ok.injEq, true_and] at hrun
    exact ⟨hmem, nU64, iEnd, hrun.1 ▸ rfl, hrun.2 ▸ rfl, htc,
      Or.inl ⟨beq_iff_eq.mp hn0, hrun.1.symm, hrun.2.symm⟩⟩
  simp only [Bool.eq_false_iff.mpr hn0, Bool.false_eq_true, ↓reduceIte] at hrun
  have hn0' : nU64 ≠ 0 := fun h => hn0 (beq_iff_eq.mpr h)
  have hDstUnpack : desc.sDstIdx? = none ∨ ∃ sO', desc.sDstIdx? = some sO' := by
    cases desc.sDstIdx? with | none => exact Or.inl rfl | some s => exact Or.inr ⟨s, rfl⟩
  rcases hDstUnpack with hsd | ⟨sO', hsd⟩
  · rw [hsd] at hrun; dsimp only at hrun
    exact execMemKernelCore_unpack hmem hsIdx nU64 iEnd hn0' htc (getSlotD hi desc.sIdx) false
      0 (fun h => Bool.noConfusion h) hfix 0 (by simp [hsd]) (fun _ => ⟨rfl, rfl⟩)
      (fun _ h => by cases (hsd.symm.trans h)) hrun
  · rw [hsd] at hrun; dsimp only at hrun
    obtain ⟨hso, hrun⟩ := withMemSlotHi_ok hrun
    by_cases hw : checkDstIdxWrap (getSlotD hi sO') nU64 desc.idx32 = true
    · simp only [hw, ↓reduceIte] at hrun
      exact execMemKernelCore_unpack hmem hsIdx nU64 iEnd hn0' htc (getSlotD hi sO') true sO'
        (fun _ => hso) hfix (getSlotD hi sO' + nU64) (by simp [hsd])
        (fun h => by cases (hsd.symm.trans h))
        (fun _ h => by cases Option.some.inj (hsd.symm.trans h); exact ⟨rfl, rfl, rfl, hw⟩) hrun
    · simp [hw] at hrun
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
  obtain ⟨hmem, nU64, iEnd, hhi'Sz, hmem'Sz, htc, hcases⟩ := execMemKernelHi_unpack hrun
  obtain ⟨_, _, hiEndEq, hstepI0, hUnrotTC, hRotTC⟩ := computeTripCount?_props htc
  have hofNatEq : UInt64.ofNat nU64.toNat = nU64 := UInt64.ofNat_toNat
  have mkAgree : ∀ (hiEnd : ByteArray), hiEnd.size = hi.size →
      (liveIn.getD desc.exitOff #[]).size = fn.numSlots.toNat →
      (∀ s : Slot, s.toNat < fn.numSlots.toNat →
        (liveIn.getD desc.exitOff #[]).getD s.toNat false = true →
        getSlotD hiEnd s = getSlotD hi' s) →
      FrameLiveAgree fn.numSlots (liveIn.getD desc.exitOff #[]) hiEnd hi' :=
    fun hiEnd hESz hRowSz hag =>
      ⟨hRowSz, hESz.symm ▸ hns, hESz.symm ▸ hhi, hhi'Sz.symm ▸ hns, hhi'Sz.symm ▸ hhi,
        fun s hs hlv ha hb hza hzb => by
          rw [← getSlotD_eq ha hza, ← getSlotD_eq hb hzb]; exact (hag s hs hlv).symm⟩
  have finishNonZero : ∀ {dstIdx0 dstStart srcStart : UInt64} {mCount : Nat}
      (ld : LoopData P fn slice desc hi mem (getSlotD hi desc.sIdx) dstIdx0 dstStart srcStart nU64)
      (hmEqN : mCount = nU64.toNat) (hk0 : 0 + mCount = nU64.toNat)
      (lp : LoopPost P fn liveIn desc hi mem (getSlotD hi desc.sIdx) dstIdx0 dstStart srcStart
        nU64 ld.memS ld.fitD ld.fitS 0 mCount hk0 pc hi mem rfl)
      (hRowSz : (liveIn.getD desc.exitOff #[]).size = fn.numSlots.toNat)
      (hSetM : ∀ valSrc, desc.op = .memset valSrc →
        ∃ hfitD', mem' = runMemSet desc.width (evalValSrcD valSrc hi)
          dstStart nU64.toNat mem hmem hfitD')
      (hCpyM : ∀ src, desc.op = .memcpy src →
        checkAddrRangeU64 mem.size.toUInt64 desc.width (getSlotD hi desc.sIdx) nU64
          (getSlotD hi src.sBase) (evalOptSlotD src.sOff? hi)
          src.disp src.sOff?.isSome src.off32 = some srcStart ∧
        mem' = runMemCpy desc.width dstStart srcStart nU64.toNat mem)
      (hSlot : ∀ s : Slot,
        getSlotD hi' s = applyKernelSlots desc iEnd dstIdx0 nU64 (getSlotD hi) s),
      ∃ pcEnd hiEnd, pcEnd.toNat = fn.entry.toNat + desc.exitOff ∧
        LocalSteps P pc hi mem pcEnd hiEnd mem' ∧
        FrameLiveAgree fn.numSlots (liveIn.getD desc.exitOff #[]) hiEnd hi' ∧
        hiEnd.size = hi.size ∧ hi'.size = hi.size ∧ mem'.size = mem.size := by
    intro dstIdx0 dstStart srcStart mCount ld hmEqN hk0 lp hRowSz hSetM hCpyM hSlot
    obtain ⟨pcEnd, hiEnd, memEnd, hpcEnd, hsteps, hESz, _, hIE, hDE, hFE, hLE, hSetE, hCpyE⟩ :=
      lp.res
    have hmemEq : memEnd = mem' := by
      cases hOp : desc.op with
      | memset valSrc =>
        obtain ⟨_, hmR⟩ := hSetM valSrc hOp; rw [hSetE valSrc hOp, hmR, runMemSet_eq_seq]
        exact seqMemSetBA_congr (by simp) hmEqN rfl
      | memcpy src =>
        obtain ⟨_, hmR⟩ := hCpyM src hOp
        rw [hCpyE src hOp, hmR, runMemCpy_eq_seq_any desc.width dstStart srcStart nU64.toNat mem
          hmem ld.fitD (ld.fitS src hOp)]
        exact seqMemCpyBA_congr (by simp) (by simp) hmEqN rfl
    subst hmemEq
    refine ⟨pcEnd, hiEnd, hpcEnd, hsteps, mkAgree hiEnd hESz hRowSz fun s hs hlv => ?_,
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
  have mkLD : ∀ {dstIdx0 dstStart srcStart : UInt64},
      (desc.sDstIdx? = none → dstIdx0 = getSlotD hi desc.sIdx) →
      (∀ sO, desc.sDstIdx? = some sO → checkDstIdxWrap dstIdx0 nU64 desc.idx32 = true) →
      (desc.dstIdxSub1 = true → dstIdx0 ≠ 0) →
      checkAddrRangeU64 mem.size.toUInt64 desc.width (memSub1 desc.dstIdxSub1 dstIdx0) nU64
        (getSlotD hi desc.dst.sBase) (evalOptSlotD desc.dst.sOff? hi) desc.dst.disp
        desc.dst.sOff?.isSome desc.dst.off32 = some dstStart →
      (∀ src, desc.op = .memcpy src →
        checkAddrRangeU64 mem.size.toUInt64 desc.width (getSlotD hi desc.sIdx) nU64
          (getSlotD hi src.sBase) (evalOptSlotD src.sOff? hi)
          src.disp src.sOff?.isSome src.off32 = some srcStart ∧
        mem' = runMemCpy desc.width dstStart srcStart nU64.toNat mem) →
      LoopData P fn slice desc hi mem (getSlotD hi desc.sIdx) dstIdx0 dstStart srcStart nU64 :=
    fun {dstIdx0 _ _} hdi0N hwrap hsubNz hdar hCpyM =>
      let hstepD := fun sO hO k hk => (checkDstIdxWrap_elem (hwrap sO hO)).2.2 k hk
      ⟨hwf, hcode, hns, hhi, hmem, hdi0N, fun k hk => (hstepI0 k hk).2,
       fun sO hO k hk => (hstepD sO hO k hk).2,
       fun k hk => by
         have haddK : (dstIdx0 + UInt64.ofNat k).toNat = dstIdx0.toNat + k := by
           cases hsd : desc.sDstIdx? with
           | none => rw [hdi0N hsd]; exact (hstepI0 k hk).1
           | some sO => exact (hstepD sO hsd k hk).1
         obtain ⟨hsubEq, hsubAdd⟩ := memSub1_add_ofNat hsubNz haddK
         rw [hsubEq]; exact checkAddrRangeU64_elem hmem hdar hk hsubAdd,
       fun src hOp k hk => checkAddrRangeU64_elem hmem (hCpyM src hOp).1 hk (hstepI0 k hk).1,
       checkAddrRangeU64_fit hmem hdar, fun src hOp => checkAddrRangeU64_fit hmem (hCpyM src hOp).1⟩
  rcases checkMemKernelAt_cases hchk with
    ⟨hinfo, stEnd, hmemL, heval, hv⟩ | ⟨latch, linfo, stBody, stEnd, hm, heval, hsym, hv⟩
  · rcases hcases with
      ⟨hn0, hhiEq, hmemEq⟩ |
      ⟨hnNe, dstIdx0, dstStart, srcStart, hdi0, hdi0N, hwrap, hsubNz, hdar, hSetM, hCpyM, hhi'Slot⟩
    · subst hi'; subst mem'
      obtain ⟨hcond0, _⟩ := (hUnrotTC hv.rotEq).1 hn0
      obtain ⟨_, _, _, pcEnd, hiEnd, hpcEnd, hsteps, hESz, hagH⟩ := matchMemHeaders?_exec hwf hcode
        hns hhi hmem hmemL hv.sIdxLt hv.lim_lt (fun hc hC => (hv.hCmpOk hc hC).1) hpc
      rw [show loopCond hinfo.inclusive (getSlotD hi hinfo.sIdx) (evalLimSlotD hinfo.lim hi) =
          false from by rw [← hv.sIdxEq, ← hv.limEq, ← hv.inclEq]; exact hcond0] at hpcEnd
      simp only [Bool.false_eq_true, ↓reduceIte, ← hv.exitEq] at hpcEnd
      exact ⟨pcEnd, hiEnd, hpcEnd, hsteps, mkAgree hiEnd hESz (hv.exitEq ▸ hv.exitLiveSz)
        (fun s hs hlv => hagH s hs (fun h => by rw [hcmp_dead_unrot heval hv h] at hlv; cases hlv)),
        hESz, rfl, rfl⟩
    · obtain ⟨hcondT0, hcondF0⟩ := (hUnrotTC hv.rotEq).2 hnNe
      have ld := mkLD hdi0N hwrap hsubNz hdar hCpyM
      exact finishNonZero ld rfl (Nat.zero_add _)
        (memKernel_unrot_loop ld hmemL heval hv (by rw [← hv.inclEq, ← hv.limEq]; exact hcondT0)
          (by rw [← hv.inclEq, ← hv.limEq, hofNatEq, ← hiEndEq]; exact hcondF0)
          nU64.toNat 0 (Nat.zero_add _) pc hi mem (hv.hdrEq ▸ hpc) rfl rfl (by simp)
          (by simp [hdi0]) (fun _ _ _ => rfl) (fun _ _ _ _ _ => rfl))
        (hv.exitEq ▸ hv.exitLiveSz) hSetM hCpyM
        (fun s => hhi'Slot s hv.dstIdx_ne (fun _ _ hF => by rw [hv.fixUnrot rfl] at hF; cases hF))
  · obtain ⟨hnPos, hcondT0, hcondF0⟩ := hRotTC hv.rotEq
    rcases hcases with
      ⟨rfl, _, _⟩ |
      ⟨_, dstIdx0, dstStart, srcStart, hdi0, hdi0N, hwrap, hsubNz, hdar, hSetM, hCpyM, hhi'Slot⟩
    · simp at hnPos
    · have ld := mkLD hdi0N hwrap hsubNz hdar hCpyM
      obtain ⟨rem0, hrem0⟩ : ∃ rem0, nU64.toNat = rem0 + 1 := ⟨nU64.toNat - 1, by omega⟩
      exact finishNonZero ld hrem0.symm (by omega)
        (memKernel_rot_loop ld hm heval hsym hv (by rw [← hv.inclEq, ← hv.limEq]; exact hcondT0)
          (by rw [← hv.inclEq, ← hv.limEq, hofNatEq, ← hiEndEq]; exact hcondF0)
          rem0 0 (by omega) pc hi mem (hv.hdrEq ▸ hpc) rfl rfl (by simp) (by simp [hdi0])
          (fun _ _ _ => rfl))
        (hv.exitEq ▸ hv.exitLiveSz) hSetM hCpyM
        (fun s => hhi'Slot s hv.dstIdx_ne
          (fun sC cVal hF => let h := hv.fixOk sC cVal hF; ⟨hv.sIdxEq.symm ▸ h.2.1, h.2.2.1⟩))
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
    (hpc : s.pc.toNat = fn.entry.toNat + desc.headerOff)
    (hns : fn.numSlots.toNat * 8 ≤ s.hi.size)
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
      let slice := extractSlice P.code fn
      let liveIn := computeLiveHints P.fns fn slice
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
  cases n with | zero => omega | succ k => exact PackedStepRel.of_iter Inv hiter k c0 h0
/-- Slot-bounds predicate for `MemKernelDesc` (matching `LimbDescSlotsInBounds`). -/
@[expose] public def MemDescSlotsInBounds (ns : Nat) (d : MemKernelDesc) : Prop :=
  d.sIdx.toNat < ns ∧ (∀ sO, d.sDstIdx? = some sO → sO.toNat < ns) ∧
  (∀ sL, d.lim = .slot sL → sL.toNat < ns) ∧ d.dst.sBase.toNat < ns ∧
  (∀ sO, d.dst.sOff? = some sO → sO.toNat < ns) ∧
  (∀ sV, d.op = .memset (.slot sV) → sV.toNat < ns) ∧
  (∀ src, d.op = .memcpy src →
    src.sBase.toNat < ns ∧ ∀ sO, src.sOff? = some sO → sO.toNat < ns) ∧
  (∀ sC cVal, d.constFixup? = some (sC, cVal) → sC.toNat < ns)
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
  rcases hbounds with ⟨hIdx, hDstI, hLimB, hDB, hDO, hValB, hSrcB, hFixB⟩
  simp only [memDescSlotsLive, memAddrSlotsLive, Bool.and_eq_true] at hlive
  rcases hlive with ⟨⟨⟨⟨hlIdx, hlDstI⟩, hlLim⟩, ⟨hlDB, hlDO⟩⟩, hlOp⟩
  have hslotEq : ∀ (s : Slot), s.toNat < ns.toNat → hdrRow.getD s.toNat false = true →
      getSlotD hi s = AVM.frameGet af s := fun _ hs hlv => frameLiveRel_getSlotD_eq hrel hs hlv
  have hdbEq := (hslotEq desc.dst.sBase hDB hlDB).symm
  obtain ⟨hmem, nU64, iEnd, hhi'Sz, _, htc, hcases⟩ := execMemKernelHi_unpack hrun
  have hi0Eq := (hslotEq desc.sIdx hIdx hlIdx).symm
  have htcF : ∀ limV, limV = evalLimSlotD desc.lim hi →
      computeTripCount? (AVM.frameGet af desc.sIdx) limV
        desc.inclusive desc.idx32 desc.isRotated = some (nU64, iEnd) :=
    fun _ h => by rw [hi0Eq, h]; exact htc
  unfold execMemKernelFrame; simp only [hmem, ↓reduceDIte]
  rw [htcF _ (by
    cases hl : desc.lim with
    | imm _ => rfl
    | slot sL => rw [hl] at hlLim; exact (hslotEq sL (hLimB sL hl) hlLim).symm)]
  dsimp only
  rcases hcases with
    ⟨rfl, rfl, rfl⟩ |
    ⟨hnNe, dstIdx0, dstStart, srcStart, hdi0, hdi0N, hwrap, hsubNz, hdar, hSetM, hCpyM, hhi'Slot⟩
  · have hcfNone : desc.constFixup? = none := by
      cases hr : desc.isRotated with
      | false => exact hdisj.2.1 hr
      | true => have := ((computeTripCount?_props htc).2.2.2.2.2 hr).1; simp at this
    refine ⟨af, by simp, rfl, hrel.1, hexitSz, hrel.2.2.1, hrel.2.2.2.1, fun s hs hlv hok hsz => ?_⟩
    by_cases h1 : s = desc.sIdx; · subst h1; exact hrel.get hs hlIdx hok hsz
    by_cases h2 : desc.sDstIdx? = some s; · rw [h2] at hlDstI; exact hrel.get hs hlDstI hok hsz
    exact hrel.get hs (hprop s.toNat hs hlv (fun h => h1 (UInt16.toNat.inj h))
      (fun sO hO h => h2 (UInt16.toNat.inj h ▸ hO))
      (fun _ _ hF => by rw [hcfNone] at hF; cases hF)) hok hsz
  · let f1 := AVM.frameSet af desc.sIdx iEnd
    let f2 := match desc.sDstIdx? with
      | none => f1 | some sO => AVM.frameSet f1 sO (dstIdx0 + nU64)
    let f3 := match desc.constFixup? with
      | none => f2 | some (sC, cVal) => AVM.frameSet f2 sC cVal
    have hlen1 : f1.length = ns.toNat := by simp [f1, AVM.frameSet, hrel.1]
    have hlen2 : f2.length = ns.toNat := by
      cases hsd : desc.sDstIdx? <;> simp [f2, hsd, AVM.frameSet, hlen1]
    have hlen3 : f3.length = ns.toNat := by
      cases hcf : desc.constFixup? <;> simp [f3, hcf, AVM.frameSet, hlen2]
    refine ⟨f3, ?_, hhi'Sz, hlen3, hexitSz, hhi'Sz.symm ▸ hrel.2.2.1, hhi'Sz.symm ▸ hhi,
      fun s hs hlv hok hsz => ?_⟩
    · simp only [beq_false_of_ne hnNe, Bool.false_eq_true, ↓reduceIte]
      have hsubF : (desc.dstIdxSub1 && dstIdx0 == 0) = false := by
        cases h1 : desc.dstIdxSub1 with
        | false => rfl
        | true => simp [beq_false_of_ne (hsubNz h1)]
      have hdstEq : ∀ dO, dO = evalOptSlotD desc.dst.sOff? hi →
          checkAddrRangeU64 mem.size.toUInt64 desc.width (memSub1 desc.dstIdxSub1 dstIdx0) nU64
            (AVM.frameGet af desc.dst.sBase) dO desc.dst.disp desc.dst.sOff?.isSome
            desc.dst.off32 = some dstStart := fun _ h => by rw [hdbEq, h]; exact hdar
      cases hsd : desc.sDstIdx? <;> dsimp only
      all_goals
        first
        | rw [hi0Eq.trans (hdi0N hsd).symm]
        | (rename_i sO; rw [hsd] at hlDstI
           have hoEq : AVM.frameGet af sO = dstIdx0 := by
             rw [hdi0, hsd]; exact (hslotEq sO (hDstI sO hsd) hlDstI).symm
           simp only [hoEq, hwrap sO hsd, ↓reduceIte])
        simp only [hsubF, Bool.false_eq_true, ↓reduceIte]
        split
        · rename_i hnone
          rw [hdstEq _ (by cases ho : desc.dst.sOff? with
            | none => rfl | some sO => rw [ho] at hlDO; exact (hslotEq sO (hDO sO ho) hlDO).symm)]
            at hnone
          cases hnone
        · rename_i dstStart' hsome
          rw [hdstEq _ (by cases ho : desc.dst.sOff? with
            | none => rfl | some sO => rw [ho] at hlDO; exact (hslotEq sO (hDO sO ho) hlDO).symm)]
            at hsome
          cases Option.some.inj hsome
          cases hOp : desc.op with
          | memset valSrc =>
            obtain ⟨_, hmR⟩ := hSetM valSrc hOp
            cases valSrc with
            | const _ =>
              dsimp only [evalValSrcD] at hmR; dsimp only; rw [hmR]
              cases hcf : desc.constFixup? <;> simp [f3, f2, f1, hsd, hcf]
            | slot sV =>
              rw [hOp] at hlOp; dsimp only [evalValSrcD] at hmR; dsimp only
              rw [(hslotEq sV (hValB sV hOp) hlOp).symm, hmR]
              cases hcf : desc.constFixup? <;> simp [f3, f2, f1, hsd, hcf]
          | memcpy src =>
            obtain ⟨hsar, hmR⟩ := hCpyM src hOp
            rw [hOp] at hlOp; simp only [Bool.and_eq_true] at hlOp
            obtain ⟨hlSB, hlSO⟩ := hlOp; obtain ⟨hSB, hSO⟩ := hSrcB src hOp; dsimp only
            cases ho : src.sOff?
            all_goals
              rw [ho] at hsar; dsimp only [evalOptSlotD, Option.isSome] at hsar ⊢
              first | rw [hdi0N hsd] | rw [hi0Eq]
              try (rename_i sO; rw [ho] at hlSO; rw [(hslotEq sO (hSO sO ho) hlSO).symm])
              rw [(hslotEq src.sBase hSB hlSB).symm, hsar]; simp only [hmR]
              cases hcf : desc.constFixup? <;> simp [f3, f2, f1, hsd, hcf]
    · rw [← getSlotD_eq hok hsz, hhi'Slot s hdisj.1 hdisj.2.2,
        applyKernelSlots_eq (desc := desc) (iEnd := iEnd) (dstIdx0 := dstIdx0) (nU64 := nU64)
          (g0 := AVM.frameGet af) (g1 := AVM.frameGet f1) (g2 := AVM.frameGet f2)
          (g3 := AVM.frameGet f3)
          (fun _ => frameGet_frameSet hrel.1 hIdx)
          (fun _ => by cases hsd : desc.sDstIdx? with
            | none => simp [f2, hsd]
            | some sO => simp [f2, hsd, frameGet_frameSet hlen1 (hDstI sO hsd)])
          (fun _ => by cases hcf : desc.constFixup? with
            | none => simp [f3, hcf]
            | some p =>
              rcases p with ⟨sC, cVal⟩; simp [f3, hcf, frameGet_frameSet hlen2 (hFixB sC cVal hcf)])
          hdisj.1 hdisj.2.2 s]
      unfold applyKernelSlots
      by_cases h1 : s = desc.sIdx; simp [h1]
      by_cases h2 : desc.sDstIdx? = some s; simp [h1, h2]
      simp only [h1, h2, ↓reduceIte]
      cases hcf : desc.constFixup? with
      | none =>
        exact hslotEq s hs (hprop s.toNat hs hlv (fun h => h1 (UInt16.toNat.inj h))
          (fun sO hO h => h2 (UInt16.toNat.inj h ▸ hO)) (fun _ _ h => by rw [hcf] at h; cases h))
      | some p =>
        rcases p with ⟨sC, cVal⟩; by_cases h3 : s = sC; simp [h3]
        simp only [h3, ↓reduceIte]
        exact hslotEq s hs (hprop s.toNat hs hlv (fun h => h1 (UInt16.toNat.inj h))
          (fun sO hO h => h2 (UInt16.toNat.inj h ▸ hO))
          (fun _ _ hEq => by
            rw [hcf] at hEq; cases Option.some.inj hEq; exact fun h => h3 (UInt16.toNat.inj h)))

end LeanQbe.T.FastInterp
