/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.FastInterp.Pack64VMStep
public import LeanQbe.T.FastInterp.VMLemmas
import LeanQbe.T.Native.InterpArenaBytes
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.OpsLemmas

/-!
# Generic `AVM`-to-`PackStepSpec` Bridge for Macro-Op Kernels (`Pack64KernelBridge`)

Shared proof helpers hoisted out of the retired `Pack64LimbLemmas` module for
`Pack64StdKernelLemmas` (`LimbAddKernel`, `ScanKernel`) and `Pack64Float64Lemmas`:
1. Two-slot `FrameLiveRel` update (`frameLiveRel_set2`).
2. Total-domain `MemTotal` predicate and `AVM.memLoad` / `AVM.memStore` totality lemmas.
3. Frame materialization and concrete-to-abstract `AVM.run` lifting (`packStepSpec_of_avm_liveRel`).
4. Entry-uniqueness & array indexing helpers (`checkFnEntryUnique_eq`, `array_uget_congr_arr`).
-/

set_option autoImplicit false

namespace LeanQbe.T.FastInterp

open Std Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.Native

/-! ## 1. Frame Liveness Update Helper -/

public theorem frameLiveRel_set2 {ns : UInt16} {row row' : Array Bool} {af : List UInt64}
    {hi : ByteArray} (hrel : FrameLiveRel ns row af hi) (hrow' : row'.size = ns.toNat)
    {s0 s1 : Slot} (hs0 : s0.toNat < ns.toNat) (hs1 : s1.toNat < ns.toNat) (v0 v1 : UInt64)
    (hok0 : Frame.SlotOk hi s0) (hok1 : Frame.SlotOk hi s1) (hsz : hi.size < USize.size)
    (hstep : ∀ u, u < ns.toNat → row'.getD u false = true →
      u ≠ s0.toNat → u ≠ s1.toNat → row.getD u false = true) :
    let hi1 := Frame.set hi s0 v0 hok0 hsz
    have hsz1 : hi1.size = hi.size := Frame.set_size hi s0 v0 hok0 hsz
    have hok1' : Frame.SlotOk hi1 s1 := by unfold Frame.SlotOk; rw [hsz1]; exact hok1
    FrameLiveRel ns row'
      (AVM.frameSet (AVM.frameSet af s0 v0) s1 v1)
      (Frame.set hi1 s1 v1 hok1' (hsz1 ▸ hsz)) := by
  let midRow : Array Bool := Array.ofFn (n := ns.toNat) fun v =>
    row.getD v.val false || decide (v.val = s0.toNat)
  have hmid_sz : midRow.size = ns.toNat := by simp [midRow]
  have hmid_get : ∀ v, v < ns.toNat →
      midRow.getD v false = (row.getD v false || decide (v = s0.toNat)) := by
    intro v hv
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by rw [hmid_sz]; exact hv)]
    simp [midRow]
  have hrel1 : FrameLiveRel ns midRow (AVM.frameSet af s0 v0) (Frame.set hi s0 v0 hok0 hsz) :=
    hrel.set hmid_sz hs0 v0 hok0 hsz fun u hu hm hne => by
      rw [hmid_get u hu] at hm; simpa [hne] using hm
  exact hrel1.set hrow' hs1 v1 _ _ fun u hu hr' hne1 => by
    rw [hmid_get u hu]
    by_cases h0 : u = s0.toNat
    · simp [h0]
    · simp [hstep u hu hr' h0 hne1]

/-! ## 2. Total-Domain `MemTotal` Lifting -/

/-- Memory `m : Mem 64` is total on all byte addresses `[0, sz)`. -/
@[expose] public def MemTotal (sz : Nat) (m : Mem 64) : Prop :=
  ∀ p : BitVec 64, p.toNat < sz → (m.get? p).isSome

private theorem memRefines_at0 (mem : ByteArray) (hsz : mem.size < USize.size) :
    MemRefines mem (mem.data.toList.At 0#64) := by
  have husz : USize.size ≤ 2 ^ 64 := USize.size_le
  have hlen : mem.data.toList.length = mem.size := Array.length_toList
  intro p b hget
  have hmem : p ∈ mem.data.toList.At 0#64 := by
    rw [ExtHashMap.get?_eq_getElem?] at hget
    exact (ExtHashMap.mem_iff_isSome_getElem?.mpr (by simp [hget]))
  obtain ⟨j, hj, rfl⟩ := (mem_At_iff mem.data.toList 0#64 p).mp hmem
  rw [get?_At_idx mem.data.toList 0#64 j (by omega) (by omega), List.getElem?_eq_getElem hj,
    Option.some.injEq] at hget
  have hp : (0#64 + BitVec.ofNat 64 j).toNat = j := by
    simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : j < 2 ^ 64)]
  refine ⟨by rw [hp]; omega, ?_⟩
  have heq : mem[(0#64 + BitVec.ofNat 64 j).toNat]'(by rw [hp]; omega) =
      mem.data.toList[j]'hj := by
    simp only [hp]; rfl
  exact heq.trans hget

private theorem memTotal_at0 (mem : ByteArray) (hsz : mem.size < USize.size) :
    MemTotal mem.size (mem.data.toList.At 0#64) := by
  have husz : USize.size ≤ 2 ^ 64 := USize.size_le
  have hlen : mem.data.toList.length = mem.size := Array.length_toList
  intro p hp
  have hpEq : p = 0#64 + BitVec.ofNat 64 p.toNat := by
    apply BitVec.eq_of_toNat_eq
    simp
  rw [hpEq, get?_At_idx mem.data.toList 0#64 p.toNat (by omega) (by omega),
    List.getElem?_eq_getElem (by omega)]
  rfl

private theorem memTotal_storeBytes {sz : Nat} {m : Mem 64} (htot : MemTotal sz m)
    (p : BitVec 64) (bs : List UInt8) :
    MemTotal sz (m.storeBytes p bs) := by
  intro q hq
  rw [mem_storeBytes_def, ExtHashMap.get?_eq_getElem?, ExtHashMap.union_eq,
    ExtHashMap.getElem?_union]
  have hmq := htot q hq
  rw [ExtHashMap.get?_eq_getElem?] at hmq
  cases h1 : (bs.At p)[q]? with
  | some _ => rfl
  | none => simpa [h1] using hmq

private theorem memTotal_storeInt {sz : Nat} {m : Mem 64} (htot : MemTotal sz m)
    (p : BitVec 64) (k : Nat) (v : Int) :
    MemTotal sz (m.storeInt p k v) := by
  rw [mem_storeInt_def]
  exact memTotal_storeBytes htot p (Int.toBytes k v)

private theorem mem_eq_of_refines_total {sz : Nat} {m : Mem 64} {m1 m2 : ByteArray}
    (hsz : sz < USize.size) (htot : MemTotal sz m)
    (hr1 : MemRefines m1 m) (hr2 : MemRefines m2 m)
    (hs1 : m1.size = sz) (hs2 : m2.size = sz) : m1 = m2 := by
  have husz : USize.size ≤ 2 ^ 64 := USize.size_le
  apply ByteArray.ext_getElem (hs1.trans hs2.symm)
  intro j hj1 hj2
  have hjsz : j < sz := hs1 ▸ hj1
  let p : BitVec 64 := BitVec.ofNat 64 j
  have hpNat : p.toNat = j := by
    simp [p, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : j < 2 ^ 64)]
  have hsome := htot p (hpNat ▸ hjsz)
  cases hm : m.get? p with
  | none => rw [hm] at hsome; cases hsome
  | some b =>
    obtain ⟨_, hb1⟩ := hr1 p b hm
    obtain ⟨_, hb2⟩ := hr2 p b hm
    have h1 : m1[j]'hj1 = b := by simpa [hpNat] using hb1
    have h2 : m2[j]'hj2 = b := by simpa [hpNat] using hb2
    exact h1.trans h2.symm

private theorem mapM_id_isSome {α : Type} :
    ∀ {xs : List (Option α)}, (∀ x ∈ xs, x.isSome) → (xs.mapM id).isSome
  | [], _ => rfl
  | x :: xs, hall => by
    have hx := hall x (List.Mem.head _)
    cases x with
    | none => cases hx
    | some v =>
      have hrest := mapM_id_isSome (fun y hy => hall y (List.Mem.tail _ hy))
      simp only [List.mapM_cons, id, Option.bind_eq_bind, Option.pure_def, Option.bind_some]
      cases hm : xs.mapM id with
      | none => rw [hm] at hrest; cases hrest
      | some ys => rfl

private theorem loadBytes_isSome_of_memTotal {sz : Nat} {m : Mem 64}
    (hsz : sz < USize.size) (htot : MemTotal sz m) {addr : UInt64} {k : Nat}
    (hfit : addr.toNat + k ≤ sz) :
    (m.loadBytes addr.toBitVec k).isSome := by
  have husz : USize.size ≤ 2 ^ 64 := USize.size_le
  rw [mem_loadBytes_def]
  apply mapM_id_isSome
  intro x hx
  rw [List.mem_map] at hx
  obtain ⟨i, hi, rfl⟩ := hx
  rw [List.mem_range] at hi
  apply htot
  have hadd : (addr.toBitVec + BitVec.ofNat 64 i).toNat = addr.toNat + i := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, UInt64.toNat_toBitVec,
      Nat.mod_eq_of_lt (by omega : i < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]
  omega

private theorem loadInt_isSome_of_memTotal {sz : Nat} {m : Mem 64}
    (hsz : sz < USize.size) (htot : MemTotal sz m) {addr : UInt64} {k : Nat}
    (hfit : addr.toNat + k ≤ sz) :
    (m.loadInt addr.toBitVec k).isSome := by
  rw [mem_loadInt_def]
  have hb := loadBytes_isSome_of_memTotal hsz htot hfit
  cases hl : m.loadBytes addr.toBitVec k with
  | none => rw [hl] at hb; cases hb
  | some bs => rfl

public theorem memLoad_false_isSome_of_memTotal {sz : Nat} {m : Mem 64}
    (hsz : sz < USize.size) (htot : MemTotal sz m) {addr mask : UInt64} {k : Nat}
    (hfit : addr.toNat + k ≤ sz) :
    (AVM.memLoad m k false addr mask).isSome := by
  unfold AVM.memLoad
  have hl := loadInt_isSome_of_memTotal hsz htot hfit
  cases hi : m.loadInt addr.toBitVec k with
  | none => rw [hi] at hl; cases hl
  | some v => rfl

public theorem memStore_isSome_of_memTotal {sz : Nat} {m : Mem 64}
    (hsz : sz < USize.size) (htot : MemTotal sz m) {addr val : UInt64} {k : Nat}
    (hfit : addr.toNat + k ≤ sz) :
    ∃ m', AVM.memStore m k addr val = some m' ∧ MemTotal sz m' := by
  unfold AVM.memStore
  have hl := loadInt_isSome_of_memTotal hsz htot hfit
  cases hi : m.loadInt addr.toBitVec k with
  | none => rw [hi] at hl; cases hl
  | some v =>
    exact ⟨m.storeInt addr.toBitVec k val.toNat, rfl,
      memTotal_storeInt htot addr.toBitVec k val.toNat⟩

/-! ## 3. Frame Materialization (`frameOfHi` / `hiOfFrame`) & 64-Bit `AVM` Lifting -/

private def frameOfHi (ns : UInt16) (hi : ByteArray)
    (hge : ns.toNat * 8 ≤ hi.size) (hhi : hi.size < USize.size) : List UInt64 :=
  List.ofFn fun (i : Fin ns.toNat) =>
    Frame.get hi (UInt16.ofNat i.val)
      (by
        unfold Frame.SlotOk
        have h16 : i.val < 65536 := by have := ns.toNat_lt; omega
        rw [UInt16.toNat_ofNat', Nat.mod_eq_of_lt h16]; omega) hhi

private theorem frameOfHi_rel (ns : UInt16) (hi : ByteArray)
    (hge : ns.toNat * 8 ≤ hi.size) (hhi : hi.size < USize.size) :
    FrameRel ns (frameOfHi ns hi hge hhi) hi := by
  refine ⟨by simp [frameOfHi], hge, hhi, fun s hs hslot hsz => ?_⟩
  unfold AVM.frameGet frameOfHi
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [hs])]
  simp only [Option.getD_some, List.getElem_ofFn]
  congr 1
  exact UInt16.toNat.inj (by rw [UInt16.toNat_ofNat', Nat.mod_eq_of_lt s.toNat_lt])

private def hiOfFrameLoop (f : List UInt64) (ns : Nat) (hns : ns < 65536)
    (k : Nat) (hk : k ≤ ns) (hi : ByteArray) (hsz : hi.size = ns * 8) (hhi : hi.size < USize.size)
    (hinv : ∀ (s : Slot), s.toNat < k →
      ∀ (hs : Frame.SlotOk hi s) (hsz : hi.size < USize.size),
        Frame.get hi s hs hsz = f.getD s.toNat 0) :
    { out : ByteArray // out.size = ns * 8 ∧
      ∀ (s : Slot), s.toNat < ns →
        ∀ (hs : Frame.SlotOk out s) (hsz : out.size < USize.size),
          Frame.get out s hs hsz = f.getD s.toNat 0 } :=
  if hlt : k < ns then
    let sK : Slot := UInt16.ofNat k
    have hsK_nat : sK.toNat = k := by
      rw [UInt16.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
    have hokK : Frame.SlotOk hi sK := by unfold Frame.SlotOk; rw [hsK_nat, hsz]; omega
    let hi1 := Frame.set hi sK (f.getD k 0) hokK hhi
    have hsz1 : hi1.size = ns * 8 := (Frame.set_size ..).trans hsz
    have hhi1 : hi1.size < USize.size := by rw [hsz1, ← hsz]; exact hhi
    hiOfFrameLoop f ns hns (k + 1) (by omega) hi1 hsz1 hhi1 fun s hs hok hlt1 => by
      by_cases heq : s = sK
      · subst heq
        rw [Frame.get_set_same, hsK_nat]
      · have hok0 : Frame.SlotOk hi s := by
          unfold Frame.SlotOk at hok ⊢; rw [hsz1, ← hsz] at hok; exact hok
        rw [Frame.get_set_other hi sK s _ (Ne.symm heq) hokK hok0 hhi]
        have hne : s.toNat ≠ k := fun h => heq (UInt16.toNat.inj (h.trans hsK_nat.symm))
        exact hinv s (by omega) hok0 hhi
  else
    ⟨hi, hsz, fun s hs hok hlt1 => hinv s (by omega) hok hlt1⟩
termination_by ns - k

private theorem hiOfFrame_exists (ns : UInt16) (f : List UInt64) (hlen : f.length = ns.toNat) :
    ∃ hi : ByteArray, FrameRel ns f hi := by
  have hns : ns.toNat < 65536 := ns.toNat_lt
  let hi0 := Frame.initRegs ns
  have hsz0 : hi0.size = ns.toNat * 8 := Frame.initRegs_size ns
  have hhi0 : hi0.size < USize.size := by
    have h32 : 2 ^ 32 ≤ USize.size := USize.le_size
    omega
  let res := hiOfFrameLoop f ns.toNat hns 0 (Nat.zero_le _) hi0 hsz0 hhi0 (fun _ hs => nomatch hs)
  refine ⟨res.1, hlen, by rw [res.2.1]; exact Nat.le_refl _,
    by rw [res.2.1]; have := USize.le_size; omega, fun s hs hok hlt => res.2.2 s hs hok hlt⟩

private theorem stackOfLive_exists {P : Prog} :
    ∀ {rc : UInt16} {stkA stkB : List VM.SavedFrame},
      LiveStackRel P rc stkA stkB →
      ∃ astk : List AVM.SavedFrame, StackRel P rc.toNat astk stkA
  | _, [], [], .nil _ => ⟨[], trivial⟩
  | _, sa :: ra, sb :: rb,
      .cons idx hidx k hk1 _ hpc_eq _ _ hfn_rc hrb_le hag _ hrest => by
    obtain ⟨arest, hstkRest⟩ := stackOfLive_exists hrest
    let af := frameOfHi P.fns[idx].numSlots sa.hi hag.2.1 hag.hiA_lt
    have hfr := frameOfHi_rel P.fns[idx].numSlots sa.hi hag.2.1 hag.hiA_lt
    refine ⟨⟨sa.pc.toNat, af, sa.retCount.toNat, sa.retBase⟩ :: arest,
      rfl, rfl, rfl, P.fns[idx], Array.getElem_mem_toList hidx, hfr,
      by dsimp only; omega, by dsimp only; omega, by rw [hfn_rc], hrb_le, ?_⟩
    simpa [hfn_rc] using hstkRest

private theorem u64_toUSize_toNat_eq_of_64 (h64 : System.Platform.numBits = 64) (x : UInt64) :
    x.toUSize.toNat = x.toNat := by
  rw [UInt64.toNat_toUSize]
  exact Nat.mod_eq_of_lt (by simpa [USize.size, h64] using x.toNat_lt)

private theorem ld1_eq_loadBytes1 {mem : ByteArray} {m : Mem 64} {addr : UInt64}
    (h64 : System.Platform.numBits = 64) (hsz : mem.size < USize.size)
    (href : MemRefines mem m) (htot : MemTotal mem.size m)
    (hfit : addr.toUSize.toNat < mem.size) :
    ∃ b : UInt8, m.loadInt addr.toBitVec 1 = some (b.toNat : Int) ∧
      (b.toNat : Nat) = (ld1 mem addr.toUSize hfit).toNat := by
  have hfitN : addr.toNat + 1 ≤ mem.size := by
    rw [u64_toUSize_toNat_eq_of_64 h64] at hfit; omega
  have hlb := loadBytes_isSome_of_memTotal hsz htot hfitN
  cases hbs : m.loadBytes addr.toBitVec 1 with
  | none => rw [hbs] at hlb; cases hlb
  | some bs =>
    have hld1 := ld1_of_loadBytes href hsz hbs
    have ⟨_, hslice⟩ := memRefines_loadBytes href hsz (by decide) hbs
    have hlen : bs.length = 1 := by rw [← hslice]; simp [baSlice]
    cases bs with
    | nil => cases hlen
    | cons b0 rest =>
      cases rest with
      | cons _ _ => cases hlen
      | nil =>
        refine ⟨b0, ?_, ?_⟩
        · rw [mem_loadInt_def, hbs]; simp [Int.ofBytes]
        · have heq := congrArg UInt64.toNat (hld1 hfit)
          simpa [Nat.ofBytes, UInt64.toNat_ofNat',
            Nat.mod_eq_of_lt (by have := b0.toNat_lt; omega : b0.toNat < 2 ^ 64)] using heq.symm

private theorem avm_step_not_trap_of_safeStep {P : Prog} {a : AVM.State} {c : VM.State}
    (h64 : System.Platform.numBits = 64) (hwf : Prog.wf P = true)
    (hrel : StateRel P a c) (htot : MemTotal c.mem.size a.mem) (hs : VM.SafeStep P c) :
    AVM.step P a ≠ .trap ∧
      (∀ a', AVM.step P a = .next a' → MemTotal c.mem.size a'.mem) ∧
      (∀ rs m', AVM.step P a = .done rs m' → MemTotal c.mem.size m') := by
  obtain ⟨_, hapc, hmemSz, href, _, ⟨fn, hfn, hfr, hle, hlt, _⟩, _⟩ := hrel
  have ⟨_, _, _, _, hwfr⟩ := prog_wf_fn_props hwf hfn
  obtain ⟨ins, hget, hinsWf⟩ := wfRange_getElem fn.entry.toNat fn.codeLen.toNat a.pc hwfr hle hlt
  have hcodeEq : P.code[c.pc.toNat]'hs.hpc = ins := by
    have h1 := Array.getElem?_eq_getElem hs.hpc
    rw [hapc] at hget
    rw [hget] at h1
    exact Option.some.inj h1.symm
  have hins : VM.InstrSafe P c ins := hcodeEq ▸ hs.hins
  unfold AVM.step
  rw [hapc] at hget
  rw [hapc, hget]
  have hslot_eq : ∀ (s : Slot) (hsOk : Frame.SlotOk c.hi s),
      s.toNat < fn.numSlots.toNat → AVM.frameGet a.frame s = Frame.get c.hi s hsOk hs.hhi :=
    fun s hsOk hltS => (hfr.get hltS hsOk hs.hhi).symm
  cases ins with
  | trap => cases hins
  | call fnIdx argBase retBase =>
    dsimp only [Instr.sem, AVM.dstep]
    rw [Array.getElem?_eq_getElem hins.1]
    exact ⟨(fun h => by cases h), (fun _ h => by cases h; exact htot), (fun _ _ h => by cases h)⟩
  | callTable tblIdx idxSlot argBase retBase arity retCount =>
    simp only [Instr.wf, Bool.and_eq_true, decide_eq_true_eq] at hinsWf
    dsimp only [Instr.sem, AVM.dstep]
    rw [hslot_eq idxSlot hins.1 hinsWf.1.1]
    have hv := hins.2.2 hs.hhi hins.1 hins.2.1
    have hfs := hv.2.2 hv.2.1
    have hcal := hfs.2 hfs.1
    simp only [hv.1, Array.getElem?_eq_getElem hins.2.1,
      Array.getElem?_eq_getElem hv.2.1, Array.getElem?_eq_getElem hfs.1,
      hcal.1, hcal.2.1, beq_self_eq_true, Bool.and_self, ↓reduceIte]
    exact ⟨(fun h => by cases h), (fun _ h => by cases h; exact htot), (fun _ _ h => by cases h)⟩
  | callInd ptrSlot argBase retBase arity retCount =>
    simp only [Instr.wf, Bool.and_eq_true, decide_eq_true_eq] at hinsWf
    dsimp only [Instr.sem, AVM.dstep]
    rw [hslot_eq ptrSlot hins.1 hinsWf.1.1]
    have hv := hins.2 hs.hhi hins.1
    have hcal := hv.2.2 hv.2.1
    simp only [hv.1, Array.getElem?_eq_getElem hv.2.1,
      hcal.1, hcal.2.1, beq_self_eq_true, Bool.and_self, ↓reduceIte]
    exact ⟨(fun h => by cases h), (fun _ h => by cases h; exact htot), (fun _ _ h => by cases h)⟩
  | ret resBase =>
    dsimp only [Instr.sem, AVM.dstep]
    cases a.stk with
    | nil =>
      exact ⟨(fun h => by cases h), (fun _ h => by cases h), (fun _ _ h => by cases h; exact htot)⟩
    | cons _ _ =>
      exact ⟨(fun h => by cases h), (fun _ h => by cases h; exact htot), (fun _ _ h => by cases h)⟩
  | udiv d x y =>
    simp only [Instr.wf, Bool.and_eq_true, decide_eq_true_eq] at hinsWf
    dsimp only [Instr.sem, AVM.dstep]
    have hy : AVM.frameGet a.frame y ≠ 0 := by
      rw [hslot_eq y hins.2.2.1 hinsWf.2]; exact hins.2.2.2 hs.hhi hins.2.2.1
    have hyF : (AVM.frameGet a.frame y == 0) = false := beq_false_of_ne hy
    simp only [hyF, Bool.false_eq_true, ↓reduceIte]
    exact ⟨(fun h => by cases h), (fun _ h => by cases h; exact htot), (fun _ _ h => by cases h)⟩
  | urem d x y =>
    simp only [Instr.wf, Bool.and_eq_true, decide_eq_true_eq] at hinsWf
    dsimp only [Instr.sem, AVM.dstep]
    have hy : AVM.frameGet a.frame y ≠ 0 := by
      rw [hslot_eq y hins.2.2.1 hinsWf.2]; exact hins.2.2.2 hs.hhi hins.2.2.1
    have hyF : (AVM.frameGet a.frame y == 0) = false := beq_false_of_ne hy
    simp only [hyF, Bool.false_eq_true, ↓reduceIte]
    exact ⟨(fun h => by cases h), (fun _ h => by cases h; exact htot), (fun _ _ h => by cases h)⟩
  | sdiv d x y sh m =>
    simp only [Instr.wf, Bool.and_eq_true, decide_eq_true_eq] at hinsWf
    dsimp only [Instr.sem, AVM.dstep]
    have hok := hins.2.2.2 hs.hhi hins.2.1 hins.2.2.1
    rw [← hslot_eq x hins.2.1 hinsWf.1.1.2, ← hslot_eq y hins.2.2.1 hinsWf.1.2] at hok
    cases he : evalSdiv sh m (AVM.frameGet a.frame x) (AVM.frameGet a.frame y) with
    | none => rw [he] at hok; cases hok
    | some _ =>
      exact ⟨(fun h => by cases h), (fun _ h => by cases h; exact htot), (fun _ _ h => by cases h)⟩
  | srem d x y sh m =>
    simp only [Instr.wf, Bool.and_eq_true, decide_eq_true_eq] at hinsWf
    dsimp only [Instr.sem, AVM.dstep]
    have hok := hins.2.2.2 hs.hhi hins.2.1 hins.2.2.1
    rw [← hslot_eq x hins.2.1 hinsWf.1.1.2, ← hslot_eq y hins.2.2.1 hinsWf.1.2] at hok
    cases he : evalSrem sh m (AVM.frameGet a.frame x) (AVM.frameGet a.frame y) with
    | none => rw [he] at hok; cases hok
    | some _ =>
      exact ⟨(fun h => by cases h), (fun _ h => by cases h; exact htot), (fun _ _ h => by cases h)⟩
  | ldBool d x =>
    simp only [Instr.wf, Bool.and_eq_true, decide_eq_true_eq] at hinsWf
    dsimp only [Instr.sem, AVM.dstep]
    obtain ⟨hfit, hle1⟩ := hins.2.2 hs.hhi hins.2.1
    have hx := hslot_eq x hins.2.1 hinsWf.2
    obtain ⟨b, hli, hbeq⟩ := ld1_eq_loadBytes1 h64 hmemSz href htot hfit
    rw [hx]; unfold AVM.memLoad; rw [hli]
    have hb1 : b.toNat ≤ 1 := by
      have : (ld1 c.mem (Frame.get c.hi x hins.2.1 hs.hhi).toUSize hfit).toNat ≤ 1 := hle1
      omega
    have hcond : ((b.toNat : Int) == 0 || (b.toNat : Int) == 1) = true := by
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hb1 with h0 | h1
      · simp [h0]
      · simp [h1]
    simp only [Option.bind_some, ↓reduceIte, hcond]
    exact ⟨(fun h => by cases h), (fun _ h => by cases h; exact htot), (fun _ _ h => by cases h)⟩
  | ld1 d x m =>
    simp only [Instr.wf, Bool.and_eq_true, decide_eq_true_eq] at hinsWf
    dsimp only [Instr.sem, AVM.dstep]
    have hfit := hins.2.2 hs.hhi hins.2.1
    rw [u64_toUSize_toNat_eq_of_64 h64] at hfit
    rw [hslot_eq x hins.2.1 hinsWf.2]
    have hml := memLoad_false_isSome_of_memTotal hmemSz htot
      (addr := Frame.get c.hi x hins.2.1 hs.hhi) (mask := m) (k := 1) (by omega)
    cases h : AVM.memLoad a.mem 1 false (Frame.get c.hi x hins.2.1 hs.hhi) m with
    | none => rw [h] at hml; cases hml
    | some _ =>
      exact ⟨(fun h => by cases h), (fun _ he => by cases he; exact htot),
        (fun _ _ he => by cases he)⟩
  | ld2 d x m =>
    simp only [Instr.wf, Bool.and_eq_true, decide_eq_true_eq] at hinsWf
    dsimp only [Instr.sem, AVM.dstep]
    have hfit := hins.2.2 hs.hhi hins.2.1
    rw [u64_toUSize_toNat_eq_of_64 h64] at hfit
    rw [hslot_eq x hins.2.1 hinsWf.2]
    have hml := memLoad_false_isSome_of_memTotal hmemSz htot
      (addr := Frame.get c.hi x hins.2.1 hs.hhi) (mask := m) (k := 2) (by omega)
    cases h : AVM.memLoad a.mem 2 false (Frame.get c.hi x hins.2.1 hs.hhi) m with
    | none => rw [h] at hml; cases hml
    | some _ =>
      exact ⟨(fun h => by cases h), (fun _ he => by cases he; exact htot),
        (fun _ _ he => by cases he)⟩
  | ld4 d x m =>
    simp only [Instr.wf, Bool.and_eq_true, decide_eq_true_eq] at hinsWf
    dsimp only [Instr.sem, AVM.dstep]
    have hfit := hins.2.2 hs.hhi hins.2.1
    rw [u64_toUSize_toNat_eq_of_64 h64] at hfit
    rw [hslot_eq x hins.2.1 hinsWf.2]
    have hml := memLoad_false_isSome_of_memTotal hmemSz htot
      (addr := Frame.get c.hi x hins.2.1 hs.hhi) (mask := m) (k := 4) (by omega)
    cases h : AVM.memLoad a.mem 4 false (Frame.get c.hi x hins.2.1 hs.hhi) m with
    | none => rw [h] at hml; cases hml
    | some _ =>
      exact ⟨(fun h => by cases h), (fun _ he => by cases he; exact htot),
        (fun _ _ he => by cases he)⟩
  | ld8 d x m =>
    simp only [Instr.wf, Bool.and_eq_true, decide_eq_true_eq] at hinsWf
    dsimp only [Instr.sem, AVM.dstep]
    have hfit := hins.2.2 hs.hhi hins.2.1
    rw [u64_toUSize_toNat_eq_of_64 h64] at hfit
    rw [hslot_eq x hins.2.1 hinsWf.2]
    have hml := memLoad_false_isSome_of_memTotal hmemSz htot
      (addr := Frame.get c.hi x hins.2.1 hs.hhi) (mask := m) (k := 8) (by omega)
    cases h : AVM.memLoad a.mem 8 false (Frame.get c.hi x hins.2.1 hs.hhi) m with
    | none => rw [h] at hml; cases hml
    | some _ =>
      exact ⟨(fun h => by cases h), (fun _ he => by cases he; exact htot),
        (fun _ _ he => by cases he)⟩
  | st1 v x =>
    simp only [Instr.wf, Bool.and_eq_true, decide_eq_true_eq] at hinsWf
    dsimp only [Instr.sem, AVM.dstep]
    have hfit := hins.2.2 hs.hhi hins.2.1
    rw [u64_toUSize_toNat_eq_of_64 h64] at hfit
    rw [hslot_eq x hins.2.1 hinsWf.2]
    obtain ⟨m', hst, htot'⟩ := memStore_isSome_of_memTotal hmemSz htot
      (addr := Frame.get c.hi x hins.2.1 hs.hhi) (val := AVM.frameGet a.frame v) (k := 1) (by omega)
    rw [hst]
    exact ⟨(fun h => by cases h), (fun _ he => by cases he; exact htot'),
      (fun _ _ he => by cases he)⟩
  | st2 v x =>
    simp only [Instr.wf, Bool.and_eq_true, decide_eq_true_eq] at hinsWf
    dsimp only [Instr.sem, AVM.dstep]
    have hfit := hins.2.2 hs.hhi hins.2.1
    rw [u64_toUSize_toNat_eq_of_64 h64] at hfit
    rw [hslot_eq x hins.2.1 hinsWf.2]
    obtain ⟨m', hst, htot'⟩ := memStore_isSome_of_memTotal hmemSz htot
      (addr := Frame.get c.hi x hins.2.1 hs.hhi) (val := AVM.frameGet a.frame v) (k := 2) (by omega)
    rw [hst]
    exact ⟨(fun h => by cases h), (fun _ he => by cases he; exact htot'),
      (fun _ _ he => by cases he)⟩
  | st4 v x =>
    simp only [Instr.wf, Bool.and_eq_true, decide_eq_true_eq] at hinsWf
    dsimp only [Instr.sem, AVM.dstep]
    have hfit := hins.2.2 hs.hhi hins.2.1
    rw [u64_toUSize_toNat_eq_of_64 h64] at hfit
    rw [hslot_eq x hins.2.1 hinsWf.2]
    obtain ⟨m', hst, htot'⟩ := memStore_isSome_of_memTotal hmemSz htot
      (addr := Frame.get c.hi x hins.2.1 hs.hhi) (val := AVM.frameGet a.frame v) (k := 4) (by omega)
    rw [hst]
    exact ⟨(fun h => by cases h), (fun _ he => by cases he; exact htot'),
      (fun _ _ he => by cases he)⟩
  | st8 v x =>
    simp only [Instr.wf, Bool.and_eq_true, decide_eq_true_eq] at hinsWf
    dsimp only [Instr.sem, AVM.dstep]
    have hfit := hins.2.2 hs.hhi hins.2.1
    rw [u64_toUSize_toNat_eq_of_64 h64] at hfit
    rw [hslot_eq x hins.2.1 hinsWf.2]
    obtain ⟨m', hst, htot'⟩ := memStore_isSome_of_memTotal hmemSz htot
      (addr := Frame.get c.hi x hins.2.1 hs.hhi) (val := AVM.frameGet a.frame v) (k := 8) (by omega)
    rw [hst]
    exact ⟨(fun h => by cases h), (fun _ he => by cases he; exact htot'),
      (fun _ _ he => by cases he)⟩
  | ld1x d b i disp m =>
    simp only [Instr.wf, Bool.and_eq_true, decide_eq_true_eq] at hinsWf
    dsimp only [Instr.sem, AVM.dstep]
    have hfit := hins.2.2.2 hs.hhi hins.2.1 hins.2.2.1
    rw [u64_toUSize_toNat_eq_of_64 h64] at hfit
    rw [hslot_eq b hins.2.1 hinsWf.1.2, hslot_eq i hins.2.2.1 hinsWf.2]
    have hsh0 : Frame.get c.hi i hins.2.2.1 hs.hhi <<< 0 = Frame.get c.hi i hins.2.2.1 hs.hhi := by
      simp
    rw [hsh0]
    have hml := memLoad_false_isSome_of_memTotal hmemSz htot
      (addr := Frame.get c.hi b hins.2.1 hs.hhi + Frame.get c.hi i hins.2.2.1 hs.hhi + disp)
      (mask := m) (k := 1) (by omega)
    cases h : AVM.memLoad a.mem 1 false _ m with
    | none => rw [h] at hml; cases hml
    | some _ =>
      exact ⟨(fun h => by cases h), (fun _ he => by cases he; exact htot),
        (fun _ _ he => by cases he)⟩
  | ld4x d b i disp m =>
    simp only [Instr.wf, Bool.and_eq_true, decide_eq_true_eq] at hinsWf
    dsimp only [Instr.sem, AVM.dstep]
    have hfit := hins.2.2.2 hs.hhi hins.2.1 hins.2.2.1
    rw [u64_toUSize_toNat_eq_of_64 h64] at hfit
    rw [hslot_eq b hins.2.1 hinsWf.1.2, hslot_eq i hins.2.2.1 hinsWf.2]
    have hml := memLoad_false_isSome_of_memTotal hmemSz htot
      (addr := Frame.get c.hi b hins.2.1 hs.hhi + (Frame.get c.hi i hins.2.2.1 hs.hhi <<< 2) + disp)
      (mask := m) (k := 4) (by omega)
    cases h : AVM.memLoad a.mem 4 false _ m with
    | none => rw [h] at hml; cases hml
    | some _ =>
      exact ⟨(fun h => by cases h), (fun _ he => by cases he; exact htot),
        (fun _ _ he => by cases he)⟩
  | st1x v b i disp =>
    simp only [Instr.wf, Bool.and_eq_true, decide_eq_true_eq] at hinsWf
    dsimp only [Instr.sem, AVM.dstep]
    have hfit := hins.2.2.2 hs.hhi hins.2.1 hins.2.2.1
    rw [u64_toUSize_toNat_eq_of_64 h64] at hfit
    rw [hslot_eq b hins.2.1 hinsWf.1.2, hslot_eq i hins.2.2.1 hinsWf.2]
    have hsh0 : Frame.get c.hi i hins.2.2.1 hs.hhi <<< 0 = Frame.get c.hi i hins.2.2.1 hs.hhi := by
      simp
    rw [hsh0]
    obtain ⟨m', hst, htot'⟩ := memStore_isSome_of_memTotal hmemSz htot
      (addr := Frame.get c.hi b hins.2.1 hs.hhi + Frame.get c.hi i hins.2.2.1 hs.hhi + disp)
      (val := AVM.frameGet a.frame v) (k := 1) (by omega)
    rw [hst]
    exact ⟨(fun h => by cases h), (fun _ he => by cases he; exact htot'),
      (fun _ _ he => by cases he)⟩
  | st4x v b i disp =>
    simp only [Instr.wf, Bool.and_eq_true, decide_eq_true_eq] at hinsWf
    dsimp only [Instr.sem, AVM.dstep]
    have hfit := hins.2.2.2 hs.hhi hins.2.1 hins.2.2.1
    rw [u64_toUSize_toNat_eq_of_64 h64] at hfit
    rw [hslot_eq b hins.2.1 hinsWf.1.2, hslot_eq i hins.2.2.1 hinsWf.2]
    obtain ⟨m', hst, htot'⟩ := memStore_isSome_of_memTotal hmemSz htot
      (addr := Frame.get c.hi b hins.2.1 hs.hhi + (Frame.get c.hi i hins.2.2.1 hs.hhi <<< 2) + disp)
      (val := AVM.frameGet a.frame v) (k := 4) (by omega)
    rw [hst]
    exact ⟨(fun h => by cases h), (fun _ he => by cases he; exact htot'),
      (fun _ _ he => by cases he)⟩
  | ld8d d b disp m =>
    simp only [Instr.wf, Bool.and_eq_true, decide_eq_true_eq] at hinsWf
    dsimp only [Instr.sem, AVM.dstep]
    have hfit := hins.2.2 hs.hhi hins.2.1
    rw [u64_toUSize_toNat_eq_of_64 h64] at hfit
    rw [hslot_eq b hins.2.1 hinsWf.2]
    have hml := memLoad_false_isSome_of_memTotal hmemSz htot
      (addr := Frame.get c.hi b hins.2.1 hs.hhi + disp) (mask := m) (k := 8) (by omega)
    cases h : AVM.memLoad a.mem 8 false _ m with
    | none => rw [h] at hml; cases hml
    | some _ =>
      exact ⟨(fun h => by cases h), (fun _ he => by cases he; exact htot),
        (fun _ _ he => by cases he)⟩
  | st8d v b disp =>
    simp only [Instr.wf, Bool.and_eq_true, decide_eq_true_eq] at hinsWf
    dsimp only [Instr.sem, AVM.dstep]
    have hfit := hins.2.2 hs.hhi hins.2.1
    rw [u64_toUSize_toNat_eq_of_64 h64] at hfit
    rw [hslot_eq b hins.2.1 hinsWf.2]
    obtain ⟨m', hst, htot'⟩ := memStore_isSome_of_memTotal hmemSz htot
      (addr := Frame.get c.hi b hins.2.1 hs.hhi + disp)
      (val := AVM.frameGet a.frame v) (k := 8) (by omega)
    rw [hst]
    exact ⟨(fun h => by cases h), (fun _ he => by cases he; exact htot'),
      (fun _ _ he => by cases he)⟩
  | ld8x d b i disp m =>
    simp only [Instr.wf, Bool.and_eq_true, decide_eq_true_eq] at hinsWf
    dsimp only [Instr.sem, AVM.dstep]
    have hfit := hins.2.2.2 hs.hhi hins.2.1 hins.2.2.1
    rw [u64_toUSize_toNat_eq_of_64 h64] at hfit
    rw [hslot_eq b hins.2.1 hinsWf.1.2, hslot_eq i hins.2.2.1 hinsWf.2]
    have hml := memLoad_false_isSome_of_memTotal hmemSz htot
      (addr := Frame.get c.hi b hins.2.1 hs.hhi + (Frame.get c.hi i hins.2.2.1 hs.hhi <<< 3) + disp)
      (mask := m) (k := 8) (by omega)
    cases h : AVM.memLoad a.mem 8 false _ m with
    | none => rw [h] at hml; cases hml
    | some _ =>
      exact ⟨(fun h => by cases h), (fun _ he => by cases he; exact htot),
        (fun _ _ he => by cases he)⟩
  | st8x v b i disp =>
    simp only [Instr.wf, Bool.and_eq_true, decide_eq_true_eq] at hinsWf
    dsimp only [Instr.sem, AVM.dstep]
    have hfit := hins.2.2.2 hs.hhi hins.2.1 hins.2.2.1
    rw [u64_toUSize_toNat_eq_of_64 h64] at hfit
    rw [hslot_eq b hins.2.1 hinsWf.1.2, hslot_eq i hins.2.2.1 hinsWf.2]
    obtain ⟨m', hst, htot'⟩ := memStore_isSome_of_memTotal hmemSz htot
      (addr := Frame.get c.hi b hins.2.1 hs.hhi + (Frame.get c.hi i hins.2.2.1 hs.hhi <<< 3) + disp)
      (val := AVM.frameGet a.frame v) (k := 8) (by omega)
    rw [hst]
    exact ⟨(fun h => by cases h), (fun _ he => by cases he; exact htot'),
      (fun _ _ he => by cases he)⟩
  | ld4d d b disp m =>
    simp only [Instr.wf, Bool.and_eq_true, decide_eq_true_eq] at hinsWf
    dsimp only [Instr.sem, AVM.dstep]
    have hfit := hins.2.2 hs.hhi hins.2.1
    rw [u64_toUSize_toNat_eq_of_64 h64] at hfit
    rw [hslot_eq b hins.2.1 hinsWf.2]
    have hml := memLoad_false_isSome_of_memTotal hmemSz htot
      (addr := Frame.get c.hi b hins.2.1 hs.hhi + disp) (mask := m) (k := 4) (by omega)
    cases h : AVM.memLoad a.mem 4 false _ m with
    | none => rw [h] at hml; cases hml
    | some _ =>
      exact ⟨(fun h => by cases h), (fun _ he => by cases he; exact htot),
        (fun _ _ he => by cases he)⟩
  | st4d v b disp =>
    simp only [Instr.wf, Bool.and_eq_true, decide_eq_true_eq] at hinsWf
    dsimp only [Instr.sem, AVM.dstep]
    have hfit := hins.2.2 hs.hhi hins.2.1
    rw [u64_toUSize_toNat_eq_of_64 h64] at hfit
    rw [hslot_eq b hins.2.1 hinsWf.2]
    obtain ⟨m', hst, htot'⟩ := memStore_isSome_of_memTotal hmemSz htot
      (addr := Frame.get c.hi b hins.2.1 hs.hhi + disp)
      (val := AVM.frameGet a.frame v) (k := 4) (by omega)
    rw [hst]
    exact ⟨(fun h => by cases h), (fun _ he => by cases he; exact htot'),
      (fun _ _ he => by cases he)⟩
  | ld1d d b disp m =>
    simp only [Instr.wf, Bool.and_eq_true, decide_eq_true_eq] at hinsWf
    dsimp only [Instr.sem, AVM.dstep]
    have hfit := hins.2.2 hs.hhi hins.2.1
    rw [u64_toUSize_toNat_eq_of_64 h64] at hfit
    rw [hslot_eq b hins.2.1 hinsWf.2]
    have hml := memLoad_false_isSome_of_memTotal hmemSz htot
      (addr := Frame.get c.hi b hins.2.1 hs.hhi + disp) (mask := m) (k := 1) (by omega)
    cases h : AVM.memLoad a.mem 1 false _ m with
    | none => rw [h] at hml; cases hml
    | some _ =>
      exact ⟨(fun h => by cases h), (fun _ he => by cases he; exact htot),
        (fun _ _ he => by cases he)⟩
  | st1d v b disp =>
    simp only [Instr.wf, Bool.and_eq_true, decide_eq_true_eq] at hinsWf
    dsimp only [Instr.sem, AVM.dstep]
    have hfit := hins.2.2 hs.hhi hins.2.1
    rw [u64_toUSize_toNat_eq_of_64 h64] at hfit
    rw [hslot_eq b hins.2.1 hinsWf.2]
    obtain ⟨m', hst, htot'⟩ := memStore_isSome_of_memTotal hmemSz htot
      (addr := Frame.get c.hi b hins.2.1 hs.hhi + disp)
      (val := AVM.frameGet a.frame v) (k := 1) (by omega)
    rw [hst]
    exact ⟨(fun h => by cases h), (fun _ he => by cases he; exact htot'),
      (fun _ _ he => by cases he)⟩
  | jvge b i tgt | jvgt b i tgt =>
    simp only [Instr.wf, Bool.and_eq_true, decide_eq_true_eq] at hinsWf
    dsimp only [Instr.sem, AVM.dstep]
    have hfit := hins.2.2 hs.hhi hins.1 hins.2.1
    rw [u64_toUSize_toNat_eq_of_64 h64] at hfit
    rw [hslot_eq b hins.1 hinsWf.1.1, hslot_eq i hins.2.1 hinsWf.1.2]
    have hml := memLoad_false_isSome_of_memTotal hmemSz htot
      (addr := Frame.get c.hi b hins.1 hs.hhi + Frame.get c.hi i hins.2.1 hs.hhi)
      (mask := 0xff) (k := 1) (by omega)
    cases h : AVM.memLoad a.mem 1 false _ 0xff with
    | none => rw [h] at hml; cases hml
    | some _ =>
      exact ⟨(fun h => by cases h), (fun _ he => by cases he; exact htot),
        (fun _ _ he => by cases he)⟩
  | _ =>
    dsimp only [Instr.sem, AVM.dstep]
    exact ⟨(fun h => by cases h), (fun _ he => by cases he; exact htot),
      (fun _ _ he => by cases he)⟩

private theorem runSafeSlow_of_done {P : Prog} {s : VM.State} (hsh : VM.SafeHalts P s)
    {rs : List UInt64} {mem' : ByteArray}
    (hd : VM.stepSafe P s hsh.safeStep = .done rs mem') :
    VM.runSafeSlow P s.pc s.hi s.mem s.stk s.retCount hsh = (rs, mem') := by
  rcases s with ⟨pc, hi, mem0, stk, rc⟩
  conv => lhs; rw [VM.runSafeSlow]
  dsimp only
  split
  · next rs1 mem1 heq =>
    have e : VM.StepOut.done rs1 mem1 = .done rs mem' := heq.symm.trans hd
    cases e; rfl
  · next pc1 hi1 mem1 stk1 rc1 heq =>
    have e : VM.StepOut.next ⟨pc1, hi1, mem1, stk1, rc1⟩ = .done rs mem' := heq.symm.trans hd
    cases e

private theorem avm_run_of_safeHaltsIn {P : Prog} (h64 : System.Platform.numBits = 64)
    (hwf : Prog.wf P = true) :
    ∀ {n : Nat} {a : AVM.State} {c : VM.State} (hn : VM.SafeHaltsIn P n c),
      StateRel P a c → MemTotal c.mem.size a.mem →
      ∃ mFinal,
        let res := VM.runSafeSlow P c.pc c.hi c.mem c.stk c.retCount ⟨n, hn⟩
        AVM.run P (n + 1) a = .done res.1 mFinal ∧
        MemRefines res.2 mFinal ∧
        MemTotal c.mem.size mFinal ∧
        res.2.size = c.mem.size
  | 0, a, c, .zero hs hdone, hrel, htot => by
    obtain ⟨hnt, _, htotDone⟩ := avm_step_not_trap_of_safeStep h64 hwf hrel htot hs
    obtain ⟨hs', hmatch⟩ := stepSafe_sim hwf hrel hnt
    obtain ⟨rs, mem', hd⟩ := hdone
    have hd' : VM.stepSafe P c hs' = .done rs mem' := hd
    have hmsz : mem'.size = c.mem.size := by
      have h := VM.stepSafe_mem_size P c hs; rw [hd] at h; exact h
    rw [hd'] at hmatch
    cases hA : AVM.step P a with
    | trap => exact absurd hA hnt
    | next _ => rw [hA] at hmatch; exact False.elim hmatch
    | done rsA mA =>
      rw [hA] at hmatch
      have hrun := runSafeSlow_of_done ⟨0, .zero hs ⟨rs, mem', hd⟩⟩ hd
      refine ⟨mA, ?_, ?_, htotDone rsA mA hA, ?_⟩
      · rw [hrun, AVM.run, hA, hmatch.1]
      · rw [hrun]; exact hmatch.2
      · rw [hrun]; exact hmsz
  | n + 1, a, c, .succ hs hnext, hrel, htot => by
    obtain ⟨hnt, htotNext, htotDone⟩ := avm_step_not_trap_of_safeStep h64 hwf hrel htot hs
    obtain ⟨hs', hmatch⟩ := stepSafe_sim hwf hrel hnt
    cases hA : AVM.step P a with
    | trap => exact absurd hA hnt
    | done rsA mA =>
      rw [hA] at hmatch
      cases hC : VM.stepSafe P c hs' with
      | next _ => rw [hC] at hmatch; exact False.elim hmatch
      | done rs' mem' =>
        rw [hC] at hmatch
        have hmsz : mem'.size = c.mem.size := by
          have h := VM.stepSafe_mem_size P c hs'; rw [hC] at h; exact h
        have hrun := runSafeSlow_of_done ⟨n + 1, .succ hs hnext⟩ hC
        refine ⟨mA, ?_, ?_, htotDone rsA mA hA, ?_⟩
        · rw [hrun, AVM.run, hA, hmatch.1]
        · rw [hrun]; exact hmatch.2
        · rw [hrun]; exact hmsz
    | next a' =>
      rw [hA] at hmatch
      cases hC : VM.stepSafe P c hs' with
      | done _ _ => rw [hC] at hmatch; exact False.elim hmatch
      | next c' =>
        rw [hC] at hmatch
        have hmsz1 : c'.mem.size = c.mem.size := by
          have h := VM.stepSafe_mem_size P c hs'; rw [hC] at h; exact h
        have htot' : MemTotal c'.mem.size a'.mem := hmsz1 ▸ htotNext a' hA
        have hn' := hnext c' hC
        obtain ⟨mFinal, hrunA, hrefF, htotF, hszF⟩ :=
          avm_run_of_safeHaltsIn h64 hwf hn' hmatch htot'
        have hrunEq := runSafeSlow_next_eq ⟨n + 1, .succ hs hnext⟩ ⟨n, hn'⟩ hC
        refine ⟨mFinal, ?_, ?_, hmsz1 ▸ htotF, ?_⟩
        · rw [← hrunEq, AVM.run, hA]; exact hrunA
        · rw [← hrunEq]; exact hrefF
        · rw [← hrunEq]; exact hszF.trans hmsz1

private theorem vm_refines_halts_exact {P : Prog} (hwf : Prog.wf P = true) :
    ∀ {n : Nat} {a : AVM.State} {c : VM.State} {rs : List UInt64} {m' : Mem 64},
      StateRel P a c → AVM.run P (n + 1) a = .done rs m' →
      ∃ (m : Nat) (hm : VM.SafeHaltsIn P m c),
        m ≤ n ∧
        let res := VM.runSafeSlow P c.pc c.hi c.mem c.stk c.retCount ⟨m, hm⟩
        res.1 = rs ∧ MemRefines res.2 m' ∧ res.2.size = c.mem.size
  | 0, a, c, rs, m', hrel, hrun => by
    unfold AVM.run at hrun
    cases hstep : AVM.step P a with
    | trap => simp [hstep] at hrun
    | next a' => simp [hstep, AVM.run] at hrun
    | done rsA mA =>
      rw [hstep] at hrun; cases hrun
      obtain ⟨hs, hmatch⟩ := stepSafe_sim hwf hrel (by simp [hstep])
      rw [hstep] at hmatch
      cases hvm : VM.stepSafe P c hs with
      | next _ => simp [hvm] at hmatch
      | done rs' mem' =>
        simp only [hvm] at hmatch
        have hmsz : mem'.size = c.mem.size := by
          have h := VM.stepSafe_mem_size P c hs; rw [hvm] at h; exact h
        have h0 : VM.SafeHaltsIn P 0 c := .zero hs ⟨rs', mem', hvm⟩
        have hslow := runSafeSlow_of_done ⟨0, h0⟩ hvm
        refine ⟨0, h0, Nat.le_refl 0, ?_⟩
        dsimp only; rw [hslow]; exact ⟨hmatch.1, hmatch.2, hmsz⟩
  | n + 1, a, c, rs, m', hrel, hrun => by
    unfold AVM.run at hrun
    cases hstep : AVM.step P a with
    | trap => simp [hstep] at hrun
    | done rsA mA =>
      rw [hstep] at hrun; cases hrun
      obtain ⟨hs, hmatch⟩ := stepSafe_sim hwf hrel (by simp [hstep])
      rw [hstep] at hmatch
      cases hvm : VM.stepSafe P c hs with
      | next _ => simp [hvm] at hmatch
      | done rs' mem' =>
        simp only [hvm] at hmatch
        have hmsz : mem'.size = c.mem.size := by
          have h := VM.stepSafe_mem_size P c hs; rw [hvm] at h; exact h
        have h0 : VM.SafeHaltsIn P 0 c := .zero hs ⟨rs', mem', hvm⟩
        have hslow := runSafeSlow_of_done ⟨0, h0⟩ hvm
        refine ⟨0, h0, Nat.zero_le _, ?_⟩
        dsimp only; rw [hslow]; exact ⟨hmatch.1, hmatch.2, hmsz⟩
    | next a' =>
      rw [hstep] at hrun
      obtain ⟨hs, hmatch⟩ := stepSafe_sim hwf hrel (by simp [hstep])
      rw [hstep] at hmatch
      cases hvm : VM.stepSafe P c hs with
      | done _ _ => simp [hvm] at hmatch
      | next c' =>
        simp only [hvm] at hmatch
        have hmsz1 : c'.mem.size = c.mem.size := by
          have h := VM.stepSafe_mem_size P c hs; rw [hvm] at h; exact h
        obtain ⟨m, hm, hle, hres⟩ := vm_refines_halts_exact hwf hmatch hrun
        have hm1 : VM.SafeHaltsIn P (m + 1) c := .succ hs fun s' hs' => by
          have e : s' = c' := by cases hs'.symm.trans hvm; rfl
          subst e; exact hm
        have hslow := runSafeSlow_next_eq ⟨m + 1, hm1⟩ ⟨m, hm⟩ hvm
        refine ⟨m + 1, hm1, Nat.succ_le_succ hle, ?_⟩
        dsimp only at hres ⊢
        rw [← hslow]
        exact ⟨hres.1, hres.2.1, hres.2.2.trans hmsz1⟩

private theorem avm_run_done_mono {P : Prog} :
    ∀ {k n : Nat} {a : AVM.State} {rs : List UInt64} {m : Mem 64},
      k ≤ n → AVM.run P k a = .done rs m → AVM.run P n a = .done rs m
  | 0, _, _, _, _, _, h => by cases h
  | k + 1, n, a, rs, m, hle, h => by
    cases n with
    | zero => omega
    | succ n' =>
      unfold AVM.run at h ⊢
      cases hs : AVM.step P a with
      | trap => rw [hs] at h; cases h
      | done _ _ => rw [hs] at h; exact h
      | next a' => rw [hs] at h; exact avm_run_done_mono (by omega) h

/-! ## 4. Entry-Uniqueness, Array Indexing & `packStepSpec_of_avm_liveRel` -/

private theorem rangeAll_get {base cnt : Nat} {p : Nat → Bool}
    (h : rangeAll base cnt p = true) {j : Nat} (hge : base ≤ j) (hlt : j < base + cnt) :
    p j = true := by
  induction cnt generalizing base with
  | zero => omega
  | succ k ih =>
    simp only [rangeAll, Bool.and_eq_true] at h
    by_cases heq : j = base
    · subst heq; exact h.1
    · exact ih h.2 (by omega) (by omega)

public theorem checkFnEntryUnique_eq {P : Prog} {fnIdx idx pc : Nat}
    (huniq : checkFnEntryUnique P fnIdx pc = true) (hidx : idx < P.fns.size)
    (hge : P.fns[idx].entry.toNat ≤ pc)
    (hlt : pc < P.fns[idx].entry.toNat + P.fns[idx].codeLen.toNat) :
    idx = fnIdx := by
  have hj := rangeAll_get huniq (Nat.zero_le idx) (by omega)
  by_cases heq : idx = fnIdx
  · exact heq
  · have hne : (idx == fnIdx) = false := beq_false_of_ne heq
    rw [hne, Array.getElem?_eq_getElem hidx] at hj
    simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_eq_true', Bool.and_eq_false_iff,
      decide_eq_false_iff_not] at hj
    omega

public theorem array_uget_congr_arr {α : Type} {a b : Array α} (h : a = b)
    (i : USize) (j : Nat) (hij : i.toNat = j) (hi : i.toNat < a.size) (hj : j < b.size) :
    a.uget i hi = b[j]'hj := by
  subst h; subst hij; rfl

public theorem frameLiveAgree_of_frameRel_liveRel {ns : UInt16} {row : Array Bool}
    {af : List UInt64} {hiA hiB : ByteArray}
    (hfr : FrameRel ns af hiA) (hlr : FrameLiveRel ns row af hiB) :
    FrameLiveAgree ns row hiA hiB :=
  ⟨hlr.2.1, hfr.2.1, hfr.2.2.1, hlr.2.2.1, hlr.2.2.2.1,
    fun _ hs hlive hA hB hszA hszB =>
      (hlr.get hs hlive hB hszB).trans (hfr.get hs hA hszA).symm⟩

/-- Generic AVM-to-`PackStepSpec` lifting combinator for dirty-frame 64-bit macro-op kernels
(`LimbAddKernel`, `ScanKernel`, etc.), reusing `avm_run_of_safeHaltsIn` and
`vm_refines_halts_exact`. -/
public theorem packStepSpec_of_avm_liveRel {P : Prog} {pp : PackedProg}
    (hchk : checkPacked P pp = true) {pcByte : USize} {hi mem hi' mem' : ByteArray}
    {bank : CallBank} (hp : PackHaltsByte P pcByte hi mem bank)
    (h64 : System.Platform.numBits = 64)
    (hwf : P.wf = true) {fnIdx headerOff exitOff : Nat} (hfn : fnIdx < P.fns.size)
    (hpcHdr : (pcByte >>> 3).toNat = P.fns[fnIdx].entry.toNat + headerOff)
    (hexitLtFn : exitOff < P.fns[fnIdx].codeLen.toNat)
    (hexitLtCode : P.fns[fnIdx].entry.toNat + exitOff < P.code.size)
    (huniqHdr : checkFnEntryUnique P fnIdx (pcByte >>> 3).toNat = true)
    (hmemSz' : mem'.size = mem.size)
    (hstep : ∀ (a0 : AVM.State),
      a0.pc = P.fns[fnIdx].entry.toNat + headerOff →
      FrameLiveRel P.fns[fnIdx].numSlots (fnLiveRow P fnIdx headerOff) a0.frame hi →
      MemRefines mem a0.mem →
      MemTotal mem.size a0.mem →
      ∃ k a', 0 < k ∧ (∀ r, AVM.run P (k + r) a0 = AVM.run P r a') ∧
        a'.pc = P.fns[fnIdx].entry.toNat + exitOff ∧
        a'.stk = a0.stk ∧ a'.retCount = a0.retCount ∧
        MemRefines mem' a'.mem ∧
        FrameLiveRel P.fns[fnIdx].numSlots (fnLiveRow P fnIdx exitOff) a'.frame hi') :
    PackStepSpec P pcByte hi mem bank
      (.next ((UInt32.ofNat (P.fns[fnIdx].entry.toNat + exitOff)).toUSize <<< 3)
        hi' mem' bank) := by
  have hm := (checkPacked_sound hchk).1
  have hs := packHaltsByte_bankSafe hm hp
  intro pc n s hpcEq hn hsr
  have hpcSame : pc = pcByte >>> 3 := by
    rw [hpcEq, pack_pcByte_shr3 hm (packHaltsAt_bankHalts ⟨s, hn, hsr⟩).bankSafe.hpc]
  subst hpcSame
  obtain ⟨hspRel, hg, hlive⟩ := hsr
  rcases hlive with ⟨hpcS, hmemS, hrcS, hbankOk, hstkLive, idx, hidx, hgeI, hltI, hfnRc, hag⟩
  dsimp only at hpcS hmemS hrcS hbankOk hstkLive hag
  have hidxEq : idx = fnIdx :=
    checkFnEntryUnique_eq huniqHdr hidx (by rw [hpcS]; exact hgeI) (by rw [hpcS]; exact hltI)
  subst idx
  have hpcNat : s.pc.toNat = P.fns[fnIdx].entry.toNat + headerOff := by
    rw [← hpcS]; exact hpcHdr
  have hoffHdr : s.pc.toNat - P.fns[fnIdx].entry.toNat = headerOff := by omega
  rw [hoffHdr] at hag
  obtain ⟨astk, hstkRel⟩ := stackOfLive_exists hstkLive
  let a0 : AVM.State :=
    { pc := s.pc.toNat
      frame := frameOfHi P.fns[fnIdx].numSlots s.hi hag.2.1 hag.hiA_lt
      retCount := s.retCount.toNat
      mem := s.mem.data.toList.At 0#64
      stk := astk }
  have hfr0 : FrameRel P.fns[fnIdx].numSlots a0.frame s.hi :=
    frameOfHi_rel P.fns[fnIdx].numSlots s.hi hag.2.1 hag.hiA_lt
  have href0 : MemRefines s.mem a0.mem := memRefines_at0 s.mem (hmemS ▸ hs.hmem)
  have htot0 : MemTotal s.mem.size a0.mem := memTotal_at0 s.mem (hmemS ▸ hs.hmem)
  have hsr0 : StateRel P a0 s :=
    ⟨hg.2.1, rfl, hmemS ▸ hs.hmem, href0, rfl,
      ⟨P.fns[fnIdx], Array.getElem_mem_toList hfn, hfr0, hgeI, hltI,
        by dsimp only [a0]; rw [hfnRc]⟩, hstkRel⟩
  have hflr0 : FrameLiveRel P.fns[fnIdx].numSlots (fnLiveRow P fnIdx headerOff) a0.frame hi :=
    FrameLiveRel.of_frameRel_agree hfr0 hag
  obtain ⟨mFinal, hrunA0, hrefFinal, htotFinal, hszFinal⟩ :=
    avm_run_of_safeHaltsIn h64 hwf hn hsr0 htot0
  obtain ⟨k, a', hkPos, hrunK, hpcA', hstkA', hrcA', hrefA', hflrA'⟩ :=
    hstep a0 hpcNat hflr0 (by rw [hmemS]; exact href0) (by rw [hmemS]; exact htot0)
  have hkLe : k ≤ n := by
    rcases Nat.lt_or_ge n k with hgt | hle
    · exfalso
      have hdoneK := avm_run_done_mono (by omega : n + 1 ≤ k) hrunA0
      have h0 := hrunK 0
      rw [Nat.add_zero] at h0
      rw [h0] at hdoneK
      cases hdoneK
    · exact hle
  let mRem := n - k
  have hmRemLt : mRem < n := by omega
  have hrunA' : AVM.run P (mRem + 1) a' =
      .done (VM.runSafeSlow P s.pc s.hi s.mem s.stk s.retCount ⟨n, hn⟩).1 mFinal := by
    have hkm : k + (mRem + 1) = n + 1 := by omega
    rw [← hrunK (mRem + 1), hkm]
    exact hrunA0
  let pcExit : USize := (UInt32.ofNat (P.fns[fnIdx].entry.toNat + exitOff)).toUSize
  have hpcExitToNat : pcExit.toNat = P.fns[fnIdx].entry.toNat + exitOff := by
    have hcodeLt := hg.code_lt
    dsimp only [pcExit]
    rw [UInt32.toNat_toUSize, UInt32.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  obtain ⟨hiS', hfrS'⟩ := hiOfFrame_exists P.fns[fnIdx].numSlots a'.frame hflrA'.1
  let s' : VM.State := ⟨pcExit, hiS', mem', s.stk, s.retCount⟩
  have hmemSzS : mem'.size = s.mem.size := hmemSz'.trans (congrArg ByteArray.size hmemS)
  have hsrS' : StateRel P a' s' :=
    ⟨hg.2.1, hpcA'.trans hpcExitToNat.symm, by rw [hmemSzS]; exact hmemS ▸ hs.hmem,
      hrefA', hrcA',
      ⟨P.fns[fnIdx], Array.getElem_mem_toList hfn, hfrS', by omega,
        by rw [hpcA']; exact Nat.add_lt_add_left hexitLtFn _,
        by rw [hrcA']; dsimp only [a0]; rw [hfnRc]⟩,
      by rw [hstkA', hrcA']; exact hstkRel⟩
  obtain ⟨m, hm', hmLe, hres1, hresRef, hresSz⟩ := vm_refines_halts_exact hwf hsrS' hrunA'
  have hres2 : (VM.runSafeSlow P s'.pc s'.hi s'.mem s'.stk s'.retCount ⟨m, hm'⟩).2 =
      (VM.runSafeSlow P s.pc s.hi s.mem s.stk s.retCount ⟨n, hn⟩).2 :=
    mem_eq_of_refines_total (hmemS ▸ hs.hmem) htotFinal hresRef hrefFinal
      (hresSz.trans hmemSzS) hszFinal
  have hslowEq : VM.runSafeSlow P s'.pc s'.hi s'.mem s'.stk s'.retCount ⟨m, hm'⟩ =
      VM.runSafeSlow P s.pc s.hi s.mem s.stk s.retCount ⟨n, hn⟩ :=
    Prod.ext hres1 hres2
  have hliveS' : LiveStateRel P s' ⟨pcExit, hi', mem', bank⟩ :=
    ⟨rfl, rfl, hrcS, hbankOk, hstkLive, fnIdx, hfn,
      by dsimp only [s']; omega,
      by dsimp only [s']; rw [hpcExitToNat]; exact Nat.add_lt_add_left hexitLtFn _,
      hfnRc,
      by
        dsimp only [s']
        have hoffEx : pcExit.toNat - P.fns[fnIdx].entry.toNat = exitOff := by omega
        rw [hoffEx]
        exact frameLiveAgree_of_frameRel_liveRel hfrS' hflrA'⟩
  have hspS' : BankSpRel P ⟨pcExit, hi', mem', bank⟩ :=
    hspRel.of_same_fn hfn (by rw [hpcS]; exact hgeI) (by rw [hpcS]; exact hltI)
      (by omega) (by rw [hpcExitToNat]; exact Nat.add_lt_add_left hexitLtFn _)
  have hpackS' : PackStateRel P s' ⟨pcExit, hi', mem', bank⟩ := ⟨hspS', hg, hliveS'⟩
  exact ⟨pcExit, m, s', hm', pack_pc_shl3_u pcExit, by omega, hpackS', hmemSz', hslowEq⟩

end LeanQbe.T.FastInterp
