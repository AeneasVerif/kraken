/-
Copyright (c) 2026 LeanQbe contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.FastInterp.LimbAddKernel
public import LeanQbe.T.FastInterp.MemLemmas
public import LeanQbe.T.FastInterp.FrameLemmas
public import LeanQbe.T.FastInterp.FuseLiveLemmas
public import LeanQbe.T.FastInterp.AVMFrameLemmas

import LeanQbe.T.Native.InterpArenaBytes
import LeanQbe.T.OpsLemmas
import LeanQbe.T.Logic.MemLemmas

/-!
# Soundness & Refinement Proofs for `LimbAddKernel` (`LeanQbe.T.FastInterp.LimbAddKernelLemmas`)

Establishes (`<= std3`, `0` sorry, `0` warnings):
1. `limbAddStep_eq_evalAddc`: exact agreement with `Descr.evalAddc 64 0xffffffffffffffff`.
2. `limbAddNCore_refines_mem64` & `runLimbAddRaw_refines_execAVM`: zero-bounds-check pure-Lean
   `ByteArray` `mpn_add_n` kernel refines `execLimbAddAVM` under `MemRefines`.
3. `execLimbAddFrame_refines_AVM` & `execLimbAddHi_refines_frame`: abstract and flat-`ByteArray`
   frame executors agree with `execLimbAddAVM` (ready for `Pack64VM` wiring).
4. `checkLimbAddAt_sound`: exact multi-iteration equivalence between recognized bytecode
   (`AVM.run P`, both 17-op conditional-src and 11-op unconditional-src `mpn_add_n`) and
   `execLimbAddAVM`, matching traps, memory, `stk`, `retCount`, exit PC, and `FrameAgree`
   on all live exit slots.
5. `limbAdd_concrete_equiv`: end-to-end concrete `execLimbAddFrame` ↔ `AVM.run` theorem.
-/

namespace LeanQbe.T.FastInterp

open LeanQbe.T
open LeanQbe.T.Native
set_option autoImplicit false

/-! ## 1. Arithmetic & Concrete `ByteArray` ↔ `Mem 64` Refinement -/

public theorem limbAddStep_eq_evalAddc (a b c : UInt64) :
    limbAddStep a b c = evalAddc 64 0xffffffffffffffff a b c := by
  unfold limbAddStep evalAddc
  simp

private theorem memLoad8_eq_loadBytes {m : Mem 64} {addr v : UInt64}
    (h : AVM.memLoad m 8 false addr 0xffffffffffffffff = some v) :
    ∃ bs : List UInt8, m.loadBytes addr.toBitVec 8 = some bs ∧
      v = UInt64.ofNat (Nat.ofBytes bs) := by
  unfold AVM.memLoad at h
  simp only [Bool.false_eq_true, ↓reduceIte, Option.bind_eq_some_iff, Option.some.injEq] at h
  obtain ⟨z, hz, rfl⟩ := h
  rw [mem_loadInt_def, Option.map_eq_some_iff] at hz
  obtain ⟨bs, hbs, rfl⟩ := hz
  refine ⟨bs, hbs, ?_⟩
  rw [u64_and_allOnes_eq, int_ofBytes_eq_nat_ofBytes, Int.toNat_natCast]

private theorem int_toBytes_natCast_add (n k : Nat) :
    Int.toBytes n (k : Int) = Nat.toBytes n k := by
  induction n generalizing k with
  | zero => rfl
  | succ n ih =>
    simp only [Int.toBytes, Nat.toBytes, Int.take, Nat.take]
    have hmod : ((k : Int) % (2 : Int) ^ 8).toNat = k % 2 ^ 8 := by
      rw [show (2 : Int) ^ 8 = ((2 ^ 8 : Nat) : Int) by decide, ← Int.natCast_emod]; rfl
    have hdiv : (k : Int) / 256 = ((k / 256 : Nat) : Int) := rfl
    rw [hmod, hdiv, ih (k / 256)]

private theorem st8_refines_memStore_add {mem : ByteArray} {m m' : Mem 64} {addr val : UInt64}
    (href : MemRefines mem m) (hsz : mem.size < USize.size)
    (hst : AVM.memStore m 8 addr val = some m')
    (h : addr.toUSize.toNat + 7 < mem.size) :
    (st8 mem addr.toUSize val h hsz).size = mem.size ∧
      MemRefines (st8 mem addr.toUSize val h hsz) m' := by
  unfold AVM.memStore at hst
  cases hli : m.loadInt addr.toBitVec 8 with
  | none => simp [hli] at hst
  | some z =>
    simp only [hli, Option.some.injEq] at hst
    subst hst
    rw [mem_loadInt_def, Option.map_eq_some_iff] at hli
    obtain ⟨oldBs, hload, -⟩ := hli
    have hfit := (memRefines_loadBytes href hsz (by decide) hload).1
    have hoff : addr.toUSize.toNat = addr.toBitVec.toNat := by
      have ha : addr.toNat = addr.toBitVec.toNat := rfl
      have haLt : addr.toNat < USize.size := by omega
      rw [UInt64.toNat_toUSize, Nat.mod_eq_of_lt haLt]; exact ha
    let mem' := writeBytesNatIn mem addr.toBitVec.toNat 8 val.toNat
    have hmem'_sz : mem'.size = mem.size := writeBytesNatIn_size ..
    have hmem'_list : mem'.data.toList =
        mem.data.toList.take addr.toBitVec.toNat ++ Nat.toBytes 8 val.toNat ++
        mem.data.toList.drop (addr.toBitVec.toNat + 8) :=
      writeBytesNatIn_data_toList mem addr.toBitVec.toNat 8 val.toNat hfit
    have hst_eq : st8 mem addr.toUSize val h hsz = mem' := by
      rw [st8_eq_spec]; unfold st8Spec stKSpec; rw [hoff]
    have hm'_eq : m.storeInt addr.toBitVec 8 (val.toNat : Int) =
        m.storeBytes addr.toBitVec (Nat.toBytes 8 val.toNat) := by
      rw [mem_storeInt_def, int_toBytes_natCast_add]
    rw [hst_eq, hm'_eq]
    exact ⟨hmem'_sz, memRefines_storeBytes href hsz (by decide) hload
      (Nat.toBytes_length 8 val.toNat) hmem'_sz hmem'_list⟩

private theorem readLimbAddFast1_eq_mem64 {mem : ByteArray} {m : Mem 64}
    (len? : Option UInt64) (base i : UInt64) (hsz : mem.size < USize.size)
    (hok : limbAddSrc1OkU64 len?.isSome mem.size.toUInt64 i base (len?.getD 0) = true)
    {av : UInt64} (href : MemRefines mem m)
    (hread : readLimbAddMem64 m base len? i = some av) :
    readLimbAddFast1 len?.isSome i base (len?.getD 0) mem hsz hok = av := by
  cases len? with
  | none =>
    simp only [Option.isSome_none, Option.getD_none, readLimbAddMem64] at hok hread ⊢
    obtain ⟨bs, hload, rfl⟩ := memLoad8_eq_loadBytes hread
    have hadr : UInt64.ofBitVec (limbAddAddr base i).toBitVec = limbAddAddr base i := rfl
    dsimp only [readLimbAddFast1]
    exact ld8_of_loadBytes href hsz hload (by simpa [hadr] using limbAddAddr8OkU64_lt hsz hok)
  | some len =>
    simp only [Option.isSome_some, Option.getD_some, readLimbAddMem64] at hok hread ⊢
    dsimp only [readLimbAddFast1]
    by_cases hc : i < len
    · simp only [hc, ↓reduceIte, ↓reduceDIte] at hread ⊢
      obtain ⟨bs, hload, rfl⟩ := memLoad8_eq_loadBytes hread
      have hadr : UInt64.ofBitVec (limbAddAddr base i).toBitVec = limbAddAddr base i := rfl
      have hok' : limbAddAddr8OkU64 mem.size.toUInt64 (limbAddAddr base i) = true := by
        have hnc : (!(i < len)) = false := by simp [hc]
        simpa [limbAddSrc1OkU64, hnc] using hok
      exact ld8_of_loadBytes href hsz hload (by simpa [hadr] using limbAddAddr8OkU64_lt hsz hok')
    · simp only [hc, ↓reduceIte, ↓reduceDIte, Option.some.injEq] at hread ⊢
      exact hread

private theorem readLimbAddFast_eq_mem64 {mem : ByteArray} {m : Mem 64}
    (len? : Option UInt64) (base i lim : UInt64) (hsz : mem.size < USize.size) (hlt : i < lim)
    (hsafe : limbAddSrcSafe len?.isSome i lim base (len?.getD 0) mem.size)
    {av : UInt64} (href : MemRefines mem m)
    (hread : readLimbAddMem64 m base len? i = some av) :
    readLimbAddFast len?.isSome i lim base (len?.getD 0) mem hsz hlt hsafe = av := by
  cases len? with
  | none =>
    simp only [Option.isSome_none, Option.getD_none, readLimbAddMem64] at hsafe hread ⊢
    obtain ⟨bs, hload, rfl⟩ := memLoad8_eq_loadBytes hread
    have hadr : UInt64.ofBitVec (limbAddAddr base i).toBitVec = limbAddAddr base i := rfl
    dsimp only [readLimbAddFast]
    exact ld8_of_loadBytes href hsz hload
      (by
        simpa [hadr] using limbAddRangeSafe_addr_ok (by simpa [limbAddSrcSafe] using hsafe) hsz hlt)
  | some len =>
    simp only [Option.isSome_some, Option.getD_some, readLimbAddMem64] at hsafe hread ⊢
    dsimp only [readLimbAddFast]
    by_cases hc : i < len
    · simp only [hc, ↓reduceIte, ↓reduceDIte] at hread ⊢
      obtain ⟨bs, hload, rfl⟩ := memLoad8_eq_loadBytes hread
      have hadr : UInt64.ofBitVec (limbAddAddr base i).toBitVec = limbAddAddr base i := rfl
      have hltHi : i < (if len < lim then len else lim) := by split <;> assumption
      exact ld8_of_loadBytes href hsz hload
        (by
          simpa [hadr] using
            limbAddRangeSafe_addr_ok (by simpa [limbAddSrcSafe] using hsafe) hsz hltHi)
    · simp only [hc, ↓reduceIte, ↓reduceDIte, Option.some.injEq] at hread ⊢
      exact hread

public theorem limbAddNCore_refines_mem64 {desc : LimbAddDesc} {f : List UInt64} {lim : UInt64} :
    ∀ (n : Nat) (i c : UInt64) (m m' : Mem 64) (c' : UInt64) (mem : ByteArray)
      (hsafe : LimbAddLoopSafe desc.sAlen?.isSome desc.sBlen?.isSome i lim
        (AVM.frameGet f desc.sAbase) ((desc.sAlen?.map (AVM.frameGet f)).getD 0)
        (AVM.frameGet f desc.sBbase) ((desc.sBlen?.map (AVM.frameGet f)).getD 0)
        (AVM.frameGet f desc.sObase) mem.size),
      lim.toNat - i.toNat = n →
      MemRefines mem m →
      limbAddLoopMem64 desc f lim n i c m = some (c', m') →
      let res := limbAddNCore desc.sAlen?.isSome desc.sBlen?.isSome i lim c
        (AVM.frameGet f desc.sAbase) ((desc.sAlen?.map (AVM.frameGet f)).getD 0)
        (AVM.frameGet f desc.sBbase) ((desc.sBlen?.map (AVM.frameGet f)).getD 0)
        (AVM.frameGet f desc.sObase) mem hsafe
      res.1 = c' ∧ res.2.size = mem.size ∧ MemRefines res.2 m' := by
  intro n
  induction n with
  | zero =>
    intro i c m m' c' mem hsafe hdiff href hloop
    have hnot : ¬ (i < lim) := by
      intro hlt; have : i.toNat < lim.toNat := hlt; omega
    simp only [limbAddLoopMem64, Option.some.injEq, Prod.mk.injEq] at hloop
    obtain ⟨rfl, rfl⟩ := hloop
    unfold limbAddNCore; simp [hnot, href]
  | succ k ih =>
    intro i c m m' c' mem hsafe hdiff href hloop
    have hlt : i < lim := by
      have : i.toNat < lim.toNat := by omega
      exact this
    simp only [limbAddLoopMem64, hlt, ↓reduceIte] at hloop
    cases hst : stepLimbAddMem64 desc f i c m with
    | none => simp [hst] at hloop
    | some p =>
      obtain ⟨cout, m1⟩ := p
      simp only [hst] at hloop
      unfold stepLimbAddMem64 at hst
      cases hrA : readLimbAddMem64 m (AVM.frameGet f desc.sAbase)
          (desc.sAlen?.map (AVM.frameGet f)) i with
      | none => simp [hrA] at hst
      | some av =>
        simp only [hrA] at hst
        cases hrB : readLimbAddMem64 m (AVM.frameGet f desc.sBbase)
            (desc.sBlen?.map (AVM.frameGet f)) i with
        | none => simp [hrB] at hst
        | some bv =>
          simp only [hrB] at hst
          cases hms : AVM.memStore m 8 (limbAddAddr (AVM.frameGet f desc.sObase) i)
              (limbAddStep av bv c).1 with
          | none => simp [hms] at hst
          | some mStore =>
            simp only [hms, Option.some.injEq, Prod.mk.injEq] at hst
            obtain ⟨rfl, rfl⟩ := hst
            have hAis : (desc.sAlen?.map (AVM.frameGet f)).isSome = desc.sAlen?.isSome := by
              cases desc.sAlen? <;> rfl
            have hBis : (desc.sBlen?.map (AVM.frameGet f)).isSome = desc.sBlen?.isSome := by
              cases desc.sBlen? <;> rfl
            have hAvEq : readLimbAddFast desc.sAlen?.isSome i lim (AVM.frameGet f desc.sAbase)
                ((desc.sAlen?.map (AVM.frameGet f)).getD 0) mem hsafe.1 hlt
                (hsafe.2 hlt).1 = av := by
              have h := readLimbAddFast_eq_mem64 (desc.sAlen?.map (AVM.frameGet f))
                (AVM.frameGet f desc.sAbase) i lim hsafe.1 hlt
                (by simpa [hAis] using (hsafe.2 hlt).1) href hrA
              simpa [hAis] using h
            have hBvEq : readLimbAddFast desc.sBlen?.isSome i lim (AVM.frameGet f desc.sBbase)
                ((desc.sBlen?.map (AVM.frameGet f)).getD 0) mem hsafe.1 hlt
                (hsafe.2 hlt).2.1 = bv := by
              have h := readLimbAddFast_eq_mem64 (desc.sBlen?.map (AVM.frameGet f))
                (AVM.frameGet f desc.sBbase) i lim hsafe.1 hlt
                (by simpa [hBis] using (hsafe.2 hlt).2.1) href hrB
              simpa [hBis] using h
            have hOut : (limbAddAddr (AVM.frameGet f desc.sObase) i).toUSize.toNat + 7 < mem.size :=
              limbAddRangeSafe_addr_ok (hsafe.2 hlt).2.2 hsafe.1 hlt
            obtain ⟨hsz1, href1⟩ := st8_refines_memStore_add href hsafe.1 hms hOut
            have hno : i.toNat + 1 < 2 ^ 64 := by
              have := lim.toNat_lt; have : i.toNat < lim.toNat := hlt; omega
            have hstep : (i + 1).toNat = i.toNat + 1 := by
              rw [UInt64.toNat_add]; exact Nat.mod_eq_of_lt hno
            have hsafe1 : LimbAddLoopSafe desc.sAlen?.isSome desc.sBlen?.isSome (i + 1) lim
                (AVM.frameGet f desc.sAbase) ((desc.sAlen?.map (AVM.frameGet f)).getD 0)
                (AVM.frameGet f desc.sBbase) ((desc.sBlen?.map (AVM.frameGet f)).getD 0)
                (AVM.frameGet f desc.sObase)
                (st8 mem (limbAddAddr (AVM.frameGet f desc.sObase) i).toUSize
                  (limbAddStep av bv c).1 hOut hsafe.1).size := by
              rw [hsz1]; exact limbAddLoopSafe_step hsafe hlt
            obtain ⟨h1, h2, h3⟩ := ih (i + 1) (limbAddStep av bv c).2 mStore m' c'
              (st8 mem (limbAddAddr (AVM.frameGet f desc.sObase) i).toUSize
                (limbAddStep av bv c).1 hOut hsafe.1)
              hsafe1 (by omega) href1 hloop
            dsimp only
            rw [limbAddNCore]
            simp only [hlt, ↓reduceDIte, hAvEq, hBvEq]
            exact ⟨h1, h2.trans hsz1, h3⟩

private theorem runLimbAddTail_eq_core (condA condB : Bool)
    (i lim c pA na pB nb pOut : UInt64) (mem : ByteArray)
    (hchk : checkLimbAddTailBounds condA condB i lim pA na pB nb pOut mem = true)
    (hlt : i < lim)
    (hsafe : LimbAddLoopSafe condA condB i lim pA na pB nb pOut mem.size) :
    runLimbAddTail condA condB i lim c pA na pB nb pOut mem =
      let res := limbAddNCore condA condB i lim c pA na pB nb pOut mem hsafe
      some (lim, res.1, res.2) := by
  unfold runLimbAddTail runLimbAddTailOk
  simp only [hchk, ↓reduceDIte, hlt]
  cases condA <;> cases condB <;> rfl

public theorem runLimbAddRaw_refines_execAVM {desc : LimbAddDesc} {fnEntry : Nat}
    {s sExec : AVM.State} {mem : ByteArray}
    (href : MemRefines mem s.mem)
    (hexec : execLimbAddAVM desc fnEntry s = some sExec)
    (hchk : checkLimbAddBounds desc.sAlen?.isSome desc.sBlen?.isSome
      (AVM.frameGet s.frame desc.sIdx) (AVM.frameGet s.frame desc.sLim)
      (AVM.frameGet s.frame desc.sAbase) ((desc.sAlen?.map (AVM.frameGet s.frame)).getD 0)
      (AVM.frameGet s.frame desc.sBbase) ((desc.sBlen?.map (AVM.frameGet s.frame)).getD 0)
      (AVM.frameGet s.frame desc.sObase) mem = true) :
    ∃ i' c' mem',
      runLimbAddRaw desc.sAlen?.isSome desc.sBlen?.isSome
        (AVM.frameGet s.frame desc.sIdx) (AVM.frameGet s.frame desc.sLim)
        (AVM.frameGet s.frame desc.sCarry)
        (AVM.frameGet s.frame desc.sAbase) ((desc.sAlen?.map (AVM.frameGet s.frame)).getD 0)
        (AVM.frameGet s.frame desc.sBbase) ((desc.sBlen?.map (AVM.frameGet s.frame)).getD 0)
        (AVM.frameGet s.frame desc.sObase) mem = some (i', c', mem') ∧
      sExec = { s with
        pc := fnEntry + desc.exitOff
        frame := AVM.frameSet (AVM.frameSet s.frame desc.sIdx i') desc.sCarry c'
        mem := sExec.mem } ∧
      mem'.size = mem.size ∧ MemRefines mem' sExec.mem := by
  unfold execLimbAddAVM at hexec
  cases hst : stepLimbAddMem64 desc s.frame (AVM.frameGet s.frame desc.sIdx)
      (AVM.frameGet s.frame desc.sCarry) s.mem with
  | none => simp [hst] at hexec
  | some p1 =>
    obtain ⟨c1, m1⟩ := p1
    simp only [hst] at hexec
    unfold stepLimbAddMem64 at hst
    cases hrA : readLimbAddMem64 s.mem (AVM.frameGet s.frame desc.sAbase)
        (desc.sAlen?.map (AVM.frameGet s.frame)) (AVM.frameGet s.frame desc.sIdx) with
    | none => simp [hrA] at hst
    | some av =>
      simp only [hrA] at hst
      cases hrB : readLimbAddMem64 s.mem (AVM.frameGet s.frame desc.sBbase)
          (desc.sBlen?.map (AVM.frameGet s.frame)) (AVM.frameGet s.frame desc.sIdx) with
      | none => simp [hrB] at hst
      | some bv =>
        simp only [hrB] at hst
        cases hms : AVM.memStore s.mem 8
            (limbAddAddr (AVM.frameGet s.frame desc.sObase) (AVM.frameGet s.frame desc.sIdx))
            (limbAddStep av bv (AVM.frameGet s.frame desc.sCarry)).1 with
        | none => simp [hms] at hst
        | some mStore =>
          simp only [hms, Option.some.injEq, Prod.mk.injEq] at hst
          obtain ⟨rfl, rfl⟩ := hst
          have hsz : mem.size < USize.size := by
            by_cases h : mem.size < USize.size
            · exact h
            · simp [checkLimbAddBounds, h] at hchk
          have hparts : limbAddSrc1OkU64 desc.sAlen?.isSome mem.size.toUInt64
                (AVM.frameGet s.frame desc.sIdx) (AVM.frameGet s.frame desc.sAbase)
                ((desc.sAlen?.map (AVM.frameGet s.frame)).getD 0) = true ∧
              limbAddSrc1OkU64 desc.sBlen?.isSome mem.size.toUInt64
                (AVM.frameGet s.frame desc.sIdx) (AVM.frameGet s.frame desc.sBbase)
                ((desc.sBlen?.map (AVM.frameGet s.frame)).getD 0) = true ∧
              limbAddAddr8OkU64 mem.size.toUInt64
                (limbAddAddr (AVM.frameGet s.frame desc.sObase)
                  (AVM.frameGet s.frame desc.sIdx)) = true ∧
              checkLimbAddTailBounds desc.sAlen?.isSome desc.sBlen?.isSome
                (AVM.frameGet s.frame desc.sIdx + 1) (AVM.frameGet s.frame desc.sLim)
                (AVM.frameGet s.frame desc.sAbase) ((desc.sAlen?.map (AVM.frameGet s.frame)).getD 0)
                (AVM.frameGet s.frame desc.sBbase) ((desc.sBlen?.map (AVM.frameGet s.frame)).getD 0)
                (AVM.frameGet s.frame desc.sObase) mem = true := by
            simpa [checkLimbAddBounds, hsz, Bool.and_eq_true, and_assoc] using hchk
          have hAis : (desc.sAlen?.map (AVM.frameGet s.frame)).isSome = desc.sAlen?.isSome := by
            cases desc.sAlen? <;> rfl
          have hBis : (desc.sBlen?.map (AVM.frameGet s.frame)).isSome = desc.sBlen?.isSome := by
            cases desc.sBlen? <;> rfl
          have hAvEq : readLimbAddFast1 desc.sAlen?.isSome (AVM.frameGet s.frame desc.sIdx)
              (AVM.frameGet s.frame desc.sAbase) ((desc.sAlen?.map (AVM.frameGet s.frame)).getD 0)
              mem hsz hparts.1 = av := by
            have h := readLimbAddFast1_eq_mem64 (desc.sAlen?.map (AVM.frameGet s.frame))
              (AVM.frameGet s.frame desc.sAbase) (AVM.frameGet s.frame desc.sIdx) hsz
              (by simpa [hAis] using hparts.1) href hrA
            simpa [hAis] using h
          have hBvEq : readLimbAddFast1 desc.sBlen?.isSome (AVM.frameGet s.frame desc.sIdx)
              (AVM.frameGet s.frame desc.sBbase) ((desc.sBlen?.map (AVM.frameGet s.frame)).getD 0)
              mem hsz hparts.2.1 = bv := by
            have h := readLimbAddFast1_eq_mem64 (desc.sBlen?.map (AVM.frameGet s.frame))
              (AVM.frameGet s.frame desc.sBbase) (AVM.frameGet s.frame desc.sIdx) hsz
              (by simpa [hBis] using hparts.2.1) href hrB
            simpa [hBis] using h
          have hOut : (limbAddAddr (AVM.frameGet s.frame desc.sObase)
              (AVM.frameGet s.frame desc.sIdx)).toUSize.toNat + 7 < mem.size :=
            limbAddAddr8OkU64_lt hsz hparts.2.2.1
          obtain ⟨hsz1, href1⟩ := st8_refines_memStore_add href hsz hms hOut
          let mem1 := st8 mem (limbAddAddr (AVM.frameGet s.frame desc.sObase)
            (AVM.frameGet s.frame desc.sIdx)).toUSize
            (limbAddStep av bv (AVM.frameGet s.frame desc.sCarry)).1 hOut hsz
          have htailChk : checkLimbAddTailBounds desc.sAlen?.isSome desc.sBlen?.isSome
              (AVM.frameGet s.frame desc.sIdx + 1) (AVM.frameGet s.frame desc.sLim)
              (AVM.frameGet s.frame desc.sAbase) ((desc.sAlen?.map (AVM.frameGet s.frame)).getD 0)
              (AVM.frameGet s.frame desc.sBbase) ((desc.sBlen?.map (AVM.frameGet s.frame)).getD 0)
              (AVM.frameGet s.frame desc.sObase) mem1 = true := by
            unfold checkLimbAddTailBounds; rw [hsz1]; exact hparts.2.2.2
          have hrawEq : runLimbAddRaw desc.sAlen?.isSome desc.sBlen?.isSome
              (AVM.frameGet s.frame desc.sIdx) (AVM.frameGet s.frame desc.sLim)
              (AVM.frameGet s.frame desc.sCarry)
              (AVM.frameGet s.frame desc.sAbase) ((desc.sAlen?.map (AVM.frameGet s.frame)).getD 0)
              (AVM.frameGet s.frame desc.sBbase) ((desc.sBlen?.map (AVM.frameGet s.frame)).getD 0)
              (AVM.frameGet s.frame desc.sObase) mem =
            runLimbAddTail desc.sAlen?.isSome desc.sBlen?.isSome
              (AVM.frameGet s.frame desc.sIdx + 1) (AVM.frameGet s.frame desc.sLim)
              (limbAddStep av bv (AVM.frameGet s.frame desc.sCarry)).2
              (AVM.frameGet s.frame desc.sAbase) ((desc.sAlen?.map (AVM.frameGet s.frame)).getD 0)
              (AVM.frameGet s.frame desc.sBbase) ((desc.sBlen?.map (AVM.frameGet s.frame)).getD 0)
              (AVM.frameGet s.frame desc.sObase) mem1 := by
            unfold runLimbAddRaw runLimbAddRawOk runLimbAddTail
            simp only [hchk, ↓reduceDIte, hAvEq, hBvEq, mem1, htailChk]
          rw [hrawEq]
          by_cases hlt : AVM.frameGet s.frame desc.sIdx + 1 < AVM.frameGet s.frame desc.sLim
          · simp only [hlt, ↓reduceIte] at hexec
            cases hloop : limbAddLoopMem64 desc s.frame (AVM.frameGet s.frame desc.sLim)
                ((AVM.frameGet s.frame desc.sLim).toNat -
                  (AVM.frameGet s.frame desc.sIdx + 1).toNat)
                (AVM.frameGet s.frame desc.sIdx + 1)
                (limbAddStep av bv (AVM.frameGet s.frame desc.sCarry)).2 mStore with
            | none => rw [hloop] at hexec; cases hexec
            | some p2 =>
              obtain ⟨c', m'⟩ := p2
              simp only [hloop, Option.some.injEq] at hexec; subst hexec
              have hsafeTail : LimbAddLoopSafe desc.sAlen?.isSome desc.sBlen?.isSome
                  (AVM.frameGet s.frame desc.sIdx + 1) (AVM.frameGet s.frame desc.sLim)
                  (AVM.frameGet s.frame desc.sAbase)
                  ((desc.sAlen?.map (AVM.frameGet s.frame)).getD 0)
                  (AVM.frameGet s.frame desc.sBbase)
                  ((desc.sBlen?.map (AVM.frameGet s.frame)).getD 0)
                  (AVM.frameGet s.frame desc.sObase) mem1.size := by
                have hszM1 : mem1.size < USize.size := by rw [hsz1]; exact hsz
                refine ⟨hszM1, fun _ => ?_⟩
                have hltD :
                    decide (AVM.frameGet s.frame desc.sIdx + 1 <
                      AVM.frameGet s.frame desc.sLim) = true :=
                  decide_eq_true hlt
                have htail := htailChk
                simp only [checkLimbAddTailBounds, hszM1, ↓reduceDIte, hltD, Bool.not_true,
                  Bool.false_or, Bool.and_eq_true] at htail
                rcases htail with ⟨⟨hA, hB⟩, hO⟩
                have rangeOf : ∀ {lo hi base : UInt64},
                    limbAddRangeOkU64 mem1.size.toUInt64 lo hi base = true →
                    limbAddRangeSafe lo hi base mem1.size := by
                  intro lo hi base hok hlt2
                  have hlt2D : decide (lo < hi) = true := decide_eq_true hlt2
                  unfold limbAddRangeOkU64 at hok
                  simp only [hlt2D, Bool.not_true, Bool.false_or, Bool.and_eq_true,
                    decide_eq_true_eq] at hok
                  rcases hok with ⟨hb, hhi⟩
                  have hszNat : mem1.size.toUInt64.toNat = mem1.size := by
                    have := USize.size_le
                    rw [Nat.toUInt64, UInt64.toNat_ofNat']; exact Nat.mod_eq_of_lt (by omega)
                  have hbNat : base.toNat ≤ mem1.size.toUInt64.toNat := hb
                  have hsub : (mem1.size.toUInt64 - base).toNat = mem1.size - base.toNat := by
                    rw [UInt64.toNat_sub_of_le _ _ hb, hszNat]
                  have hshr : ((mem1.size.toUInt64 - base) >>> 3).toNat =
                      (mem1.size - base.toNat) / 8 := by
                    have hm : UInt64.toNat 3 % 64 = 3 := by decide
                    rw [UInt64.toNat_shiftRight, hm, hsub]; simp [Nat.shiftRight_eq_div_pow]
                  have hhiNat : hi.toNat ≤ ((mem1.size.toUInt64 - base) >>> 3).toNat := hhi
                  omega
                have srcOf : ∀ {isCond : Bool} {base len : UInt64},
                    limbAddSrcOkU64 isCond mem1.size.toUInt64 (AVM.frameGet s.frame desc.sIdx + 1)
                      (AVM.frameGet s.frame desc.sLim) base len = true →
                    limbAddSrcSafe isCond (AVM.frameGet s.frame desc.sIdx + 1)
                      (AVM.frameGet s.frame desc.sLim) base len mem1.size := by
                  intro isCond base len hs
                  cases isCond <;> simpa [limbAddSrcSafe, limbAddSrcOkU64] using rangeOf (by
                    simpa [limbAddSrcOkU64] using hs)
                exact ⟨srcOf hA, srcOf hB, rangeOf hO⟩
              rw [runLimbAddTail_eq_core _ _ _ _ _ _ _ _ _ _ mem1 htailChk hlt hsafeTail]
              obtain ⟨hcEq, hsz2, href2⟩ :=
                limbAddNCore_refines_mem64 _ _ _ _ _ _ mem1 hsafeTail rfl href1 hloop
              refine ⟨AVM.frameGet s.frame desc.sLim, c',
                (limbAddNCore desc.sAlen?.isSome desc.sBlen?.isSome
                  (AVM.frameGet s.frame desc.sIdx + 1) (AVM.frameGet s.frame desc.sLim)
                  (limbAddStep av bv (AVM.frameGet s.frame desc.sCarry)).2
                  (AVM.frameGet s.frame desc.sAbase)
                  ((desc.sAlen?.map (AVM.frameGet s.frame)).getD 0)
                  (AVM.frameGet s.frame desc.sBbase)
                  ((desc.sBlen?.map (AVM.frameGet s.frame)).getD 0)
                  (AVM.frameGet s.frame desc.sObase) mem1 hsafeTail).2,
                ?_, rfl, hsz2.trans hsz1, href2⟩
              dsimp only; rw [hcEq]
          · simp only [hlt, ↓reduceIte, Option.some.injEq] at hexec; subst hexec
            unfold runLimbAddTail runLimbAddTailOk
            simp only [htailChk, ↓reduceDIte, hlt, ↓reduceDIte]
            exact ⟨AVM.frameGet s.frame desc.sIdx + 1,
              (limbAddStep av bv (AVM.frameGet s.frame desc.sCarry)).2, mem1,
              rfl, rfl, hsz1, href1⟩

public theorem execLimbAddFrame_refines_AVM {desc : LimbAddDesc} {fnEntry : Nat}
    {s sExec : AVM.State} {mem : ByteArray}
    (href : MemRefines mem s.mem)
    (hexec : execLimbAddAVM desc fnEntry s = some sExec)
    (hchk : checkLimbAddBounds desc.sAlen?.isSome desc.sBlen?.isSome
      (AVM.frameGet s.frame desc.sIdx) (AVM.frameGet s.frame desc.sLim)
      (AVM.frameGet s.frame desc.sAbase) ((desc.sAlen?.map (AVM.frameGet s.frame)).getD 0)
      (AVM.frameGet s.frame desc.sBbase) ((desc.sBlen?.map (AVM.frameGet s.frame)).getD 0)
      (AVM.frameGet s.frame desc.sObase) mem = true) :
    ∃ mem',
      execLimbAddFrame desc s.frame mem = some (sExec.frame, mem') ∧
      mem'.size = mem.size ∧ MemRefines mem' sExec.mem := by
  obtain ⟨i', c', mem', hraw, hsEq, hsz, href'⟩ :=
    runLimbAddRaw_refines_execAVM href hexec hchk
  refine ⟨mem', ?_, hsz, href'⟩
  unfold execLimbAddFrame
  cases hA : desc.sAlen? <;> cases hB : desc.sBlen? <;>
    simp only [hA, hB, Option.isSome_none, Option.isSome_some, Option.map_none, Option.map_some,
      Option.getD_none, Option.getD_some] at hraw ⊢ <;>
    rw [hraw, hsEq]

public theorem execLimbAddHi_refines_frame {desc : LimbAddDesc} {ns : Nat}
    {hi mem : ByteArray} {f : List UInt64}
    (hhi : hi.size < USize.size) (hsz : ns * 8 ≤ hi.size) (hlen : f.length = ns)
    (hget : ∀ s : Slot, s.toNat < ns → ∀ h : Frame.SlotOk hi s,
      Frame.get hi s h hhi = AVM.frameGet f s)
    (hIdx : desc.sIdx.toNat < ns) (hLim : desc.sLim.toNat < ns)
    (hCarry : desc.sCarry.toNat < ns) (hA : desc.sAbase.toNat < ns)
    (hB : desc.sBbase.toNat < ns) (hO : desc.sObase.toNat < ns)
    (hAlen : ∀ s, desc.sAlen? = some s → s.toNat < ns)
    (hBlen : ∀ s, desc.sBlen? = some s → s.toNat < ns)
    {f' : List UInt64} {mem' : ByteArray}
    (hfr : execLimbAddFrame desc f mem = some (f', mem')) :
    ∃ hi', execLimbAddHi desc hi mem hhi = .ok () hi' mem' ∧
      hi'.size = hi.size ∧
      ∀ s : Slot, s.toNat < ns → ∀ (h' : Frame.SlotOk hi' s) (hhi' : hi'.size < USize.size),
        Frame.get hi' s h' hhi' = AVM.frameGet f' s := by
  have hsIdx : desc.sIdx.toNat * 8 + 7 < hi.size := by omega
  have hsLim : desc.sLim.toNat * 8 + 7 < hi.size := by omega
  have hsCarry : desc.sCarry.toNat * 8 + 7 < hi.size := by omega
  have hsA : desc.sAbase.toNat * 8 + 7 < hi.size := by omega
  have hsB : desc.sBbase.toNat * 8 + 7 < hi.size := by omega
  have hsO : desc.sObase.toNat * 8 + 7 < hi.size := by omega
  have hfinish : ∀ (i' c' : UInt64),
      let hi1 := Frame.set hi desc.sIdx i' hsIdx hhi
      have hsz1 : hi1.size = hi.size := Frame.set_size hi desc.sIdx i' hsIdx hhi
      have hsCarry1 : Frame.SlotOk hi1 desc.sCarry := by
        unfold Frame.SlotOk; rw [hsz1]; exact hsCarry
      let hi2 := Frame.set hi1 desc.sCarry c' hsCarry1 (hsz1 ▸ hhi)
      hi2.size = hi.size ∧
      ∀ s : Slot, s.toNat < ns → ∀ (h' : Frame.SlotOk hi2 s) (hhi' : hi2.size < USize.size),
        Frame.get hi2 s h' hhi' =
          AVM.frameGet (AVM.frameSet (AVM.frameSet f desc.sIdx i') desc.sCarry c') s := by
    intro i' c'
    let hi1 := Frame.set hi desc.sIdx i' hsIdx hhi
    have hsz1 : hi1.size = hi.size := Frame.set_size hi desc.sIdx i' hsIdx hhi
    have hsCarry1 : Frame.SlotOk hi1 desc.sCarry := by
      unfold Frame.SlotOk; rw [hsz1]; exact hsCarry
    let hi2 := Frame.set hi1 desc.sCarry c' hsCarry1 (hsz1 ▸ hhi)
    have hsz2 : hi2.size = hi.size :=
      (Frame.set_size hi1 desc.sCarry c' hsCarry1 (hsz1 ▸ hhi)).trans hsz1
    refine ⟨hsz2, fun s hsLt h' hhi' => ?_⟩
    by_cases hC : s = desc.sCarry
    · subst hC
      rw [Frame.get_set_same, frameGet_frameSet_self _ (by simp [AVM.frameSet, hlen, hCarry])]
    · have hs1 : Frame.SlotOk hi1 s := by unfold Frame.SlotOk; rw [hsz1]; omega
      have hs0 : Frame.SlotOk hi s := by unfold Frame.SlotOk; omega
      rw [Frame.get_set_other hi1 desc.sCarry s c' (fun heq => hC heq.symm)
            hsCarry1 hs1 (hsz1 ▸ hhi),
        frameGet_set_ne _ hC]
      by_cases hI : s = desc.sIdx
      · subst hI
        rw [Frame.get_set_same hi desc.sIdx i' hsIdx hhi,
          frameGet_frameSet_self _ (by rw [hlen]; exact hIdx)]
      · rw [Frame.get_set_other hi desc.sIdx s i' (fun heq => hI heq.symm) hsIdx hs0 hhi,
          frameGet_set_ne _ hI]
        exact hget s hsLt hs0
  have hrawHi : ∀ (condA condB : Bool) (na nb : UInt64) {i' c' memOut},
      runLimbAddRaw condA condB (AVM.frameGet f desc.sIdx) (AVM.frameGet f desc.sLim)
          (AVM.frameGet f desc.sCarry) (AVM.frameGet f desc.sAbase) na
          (AVM.frameGet f desc.sBbase) nb (AVM.frameGet f desc.sObase) mem =
          some (i', c', memOut) →
      ∃ hchk : checkLimbAddBounds condA condB (AVM.frameGet f desc.sIdx)
          (AVM.frameGet f desc.sLim) (AVM.frameGet f desc.sAbase) na
          (AVM.frameGet f desc.sBbase) nb (AVM.frameGet f desc.sObase) mem = true,
        runLimbAddRawOk condA condB (AVM.frameGet f desc.sIdx) (AVM.frameGet f desc.sLim)
          (AVM.frameGet f desc.sCarry) (AVM.frameGet f desc.sAbase) na
          (AVM.frameGet f desc.sBbase) nb (AVM.frameGet f desc.sObase) mem hchk =
          (i', c', memOut) := by
    intro condA condB na nb i' c' memOut hraw
    unfold runLimbAddRaw at hraw; split at hraw; rotate_left; cases hraw
    exact ⟨‹_›, Option.some.inj hraw⟩
  unfold execLimbAddFrame at hfr
  unfold execLimbAddHi limbReadCondSlot
  simp only [hsIdx, hsLim, hsCarry, hsA, hsB, hsO, ↓reduceDIte,
    hget _ hIdx hsIdx, hget _ hLim hsLim, hget _ hCarry hsCarry,
    hget _ hA hsA, hget _ hB hsB, hget _ hO hsO]
  cases hA : desc.sAlen? <;> cases hB : desc.sBlen? <;>
    simp only [hA, hB] at hfr ⊢
  · cases hraw : runLimbAddRaw false false (AVM.frameGet f desc.sIdx) (AVM.frameGet f desc.sLim)
        (AVM.frameGet f desc.sCarry) (AVM.frameGet f desc.sAbase) 0
        (AVM.frameGet f desc.sBbase) 0 (AVM.frameGet f desc.sObase) mem with
    | none => rw [hraw] at hfr; cases hfr
    | some p =>
      obtain ⟨i', c', memOut⟩ := p
      rw [hraw] at hfr; simp only [Option.some.injEq, Prod.mk.injEq] at hfr
      obtain ⟨rfl, rfl⟩ := hfr; obtain ⟨hchk, hok⟩ := hrawHi _ _ _ _ hraw
      simp only [hchk, ↓reduceDIte, hok]
      exact ⟨_, rfl, hfinish i' c'⟩
  · rename_i sb
    have hsbLt : sb.toNat < ns := hBlen sb hB
    have hsb : sb.toNat * 8 + 7 < hi.size := by omega
    simp only [hsb, ↓reduceDIte, hget sb hsbLt hsb]
    cases hraw : runLimbAddRaw false true (AVM.frameGet f desc.sIdx) (AVM.frameGet f desc.sLim)
        (AVM.frameGet f desc.sCarry) (AVM.frameGet f desc.sAbase) 0
        (AVM.frameGet f desc.sBbase) (AVM.frameGet f sb) (AVM.frameGet f desc.sObase) mem with
    | none => rw [hraw] at hfr; cases hfr
    | some p =>
      obtain ⟨i', c', memOut⟩ := p
      rw [hraw] at hfr; simp only [Option.some.injEq, Prod.mk.injEq] at hfr
      obtain ⟨rfl, rfl⟩ := hfr; obtain ⟨hchk, hok⟩ := hrawHi _ _ _ _ hraw
      simp only [hchk, ↓reduceDIte, hok]
      exact ⟨_, rfl, hfinish i' c'⟩
  · rename_i sa
    have hsaLt : sa.toNat < ns := hAlen sa hA
    have hsa : sa.toNat * 8 + 7 < hi.size := by omega
    simp only [hsa, ↓reduceDIte, hget sa hsaLt hsa]
    cases hraw : runLimbAddRaw true false (AVM.frameGet f desc.sIdx) (AVM.frameGet f desc.sLim)
        (AVM.frameGet f desc.sCarry) (AVM.frameGet f desc.sAbase) (AVM.frameGet f sa)
        (AVM.frameGet f desc.sBbase) 0 (AVM.frameGet f desc.sObase) mem with
    | none => rw [hraw] at hfr; cases hfr
    | some p =>
      obtain ⟨i', c', memOut⟩ := p
      rw [hraw] at hfr; simp only [Option.some.injEq, Prod.mk.injEq] at hfr
      obtain ⟨rfl, rfl⟩ := hfr; obtain ⟨hchk, hok⟩ := hrawHi _ _ _ _ hraw
      simp only [hchk, ↓reduceDIte, hok]
      exact ⟨_, rfl, hfinish i' c'⟩
  · rename_i sa sb
    have hsaLt : sa.toNat < ns := hAlen sa hA
    have hsa : sa.toNat * 8 + 7 < hi.size := by omega
    have hsbLt : sb.toNat < ns := hBlen sb hB
    have hsb : sb.toNat * 8 + 7 < hi.size := by omega
    simp only [hsa, hsb, ↓reduceDIte, hget sa hsaLt hsa, hget sb hsbLt hsb]
    cases hraw : runLimbAddRaw true true (AVM.frameGet f desc.sIdx) (AVM.frameGet f desc.sLim)
        (AVM.frameGet f desc.sCarry) (AVM.frameGet f desc.sAbase) (AVM.frameGet f sa)
        (AVM.frameGet f desc.sBbase) (AVM.frameGet f sb) (AVM.frameGet f desc.sObase) mem with
    | none => rw [hraw] at hfr; cases hfr
    | some p =>
      obtain ⟨i', c', memOut⟩ := p
      rw [hraw] at hfr; simp only [Option.some.injEq, Prod.mk.injEq] at hfr
      obtain ⟨rfl, rfl⟩ := hfr; obtain ⟨hchk, hok⟩ := hrawHi _ _ _ _ hraw
      simp only [hchk, ↓reduceDIte, hok]
      exact ⟨_, rfl, hfinish i' c'⟩

/-! ## 2. Bytecode Execution Soundness (`checkLimbAddAt_sound`) -/

private theorem matchBaseAdd?_spec {a b off base : Slot}
    (h : matchBaseAdd? a b off = some base) :
    (a = off ∧ b = base ∧ base ≠ off) ∨ (b = off ∧ a = base ∧ base ≠ off) := by
  unfold matchBaseAdd? at h
  by_cases h1 : a == off && b != off
  · simp only [h1, ↓reduceIte, Option.some.injEq] at h
    simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at h1
    exact Or.inl ⟨h1.1, h, h ▸ h1.2⟩
  · simp only [h1, Bool.false_eq_true, ↓reduceIte] at h
    by_cases h2 : b == off && a != off
    · simp only [h2, ↓reduceIte, Option.some.injEq] at h
      simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at h2
      exact Or.inr ⟨h2.1, h, h ▸ h2.2⟩
    · simp [h2] at h

private theorem addM_base_off (base off : UInt64) :
    (base + off) &&& 0xffffffffffffffff = base + off ∧
    (off + base) &&& 0xffffffffffffffff = base + off := by
  refine ⟨u64_and_allOnes_eq _, ?_⟩
  rw [u64_and_allOnes_eq, UInt64.add_comm]

private theorem addc_comm_args (va vb c : UInt64) :
    evalAddc 64 0xffffffffffffffff vb va c = limbAddStep va vb c := by
  rw [← limbAddStep_eq_evalAddc]
  unfold limbAddStep
  have hcomm : vb + va = va + vb := UInt64.add_comm vb va
  have hlt : (va + vb < vb) = (va + vb < va) := by
    simp only [UInt64.lt_iff_toNat_lt, UInt64.toNat_add]
    have ha := va.toNat_lt; have hb := vb.toNat_lt
    by_cases hov : va.toNat + vb.toNat < 2 ^ 64
    · rw [Nat.mod_eq_of_lt hov]; simp; omega
    · have hm : (va.toNat + vb.toNat) % 2 ^ 64 = va.toNat + vb.toNat - 2 ^ 64 := by
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      rw [hm]; simp; omega
  simp [hcomm, hlt]

private theorem step_limb_read {P : Prog} {fn : FnInfo} {slice : Array Instr}
    {st : Nat} {t1 t1' va sIdx sBase : Slot} {a b : Slot} {s : AVM.State} {ns : Nat}
    (hcode : ∀ k, k < slice.size → P.code[fn.entry.toNat + k]? = slice[k]?)
    (hbd : st + 2 < slice.size)
    (h0 : slice[st]? = some (.shlI t1 sIdx 3 0xffffffffffffffff))
    (h1 : slice[st + 1]? = some (.addM t1' a b 0xffffffffffffffff))
    (h2 : slice[st + 2]? = some (.ld8 va t1' 0xffffffffffffffff))
    (hm : matchBaseAdd? a b t1 = some sBase)
    (hlen : s.frame.length = ns) (ht1Lt : t1.toNat < ns) (ht1'Lt : t1'.toNat < ns)
    (_hvaLt : va.toNat < ns) (ht1NeBase : t1 ≠ sBase)
    (hpc : s.pc = fn.entry.toNat + st) :
    match AVM.memLoad s.mem 8 false
        (limbAddAddr (AVM.frameGet s.frame sBase) (AVM.frameGet s.frame sIdx))
        0xffffffffffffffff with
    | none => ∃ k, ∀ r, AVM.run P (k + 1 + r) s = .trap
    | some v =>
      let f1 := AVM.frameSet s.frame t1 (AVM.frameGet s.frame sIdx <<< 3)
      let f2 := AVM.frameSet f1 t1'
        (limbAddAddr (AVM.frameGet s.frame sBase) (AVM.frameGet s.frame sIdx))
      let f3 := AVM.frameSet f2 va v
      let s3 : AVM.State := { s with pc := fn.entry.toNat + (st + 3), frame := f3 }
      ∀ r, AVM.run P (3 + r) s = AVM.run P r s3 := by
  let offV := AVM.frameGet s.frame sIdx <<< 3
  let addrV := limbAddAddr (AVM.frameGet s.frame sBase) (AVM.frameGet s.frame sIdx)
  let f1 := AVM.frameSet s.frame t1 offV
  let s1 : AVM.State := { s with pc := fn.entry.toNat + (st + 1), frame := f1 }
  have hs1 : AVM.step P s = .next s1 := by
    unfold AVM.step; rw [hpc, hcode st (by omega), h0]
    dsimp only [Instr.sem, AVM.dstep]
    simp [u64_and_allOnes_eq, offV, f1, s1, hpc, Nat.add_assoc]
  let f2 := AVM.frameSet f1 t1' addrV
  let s2 : AVM.State := { s1 with pc := fn.entry.toNat + (st + 2), frame := f2 }
  have haddVal : (AVM.frameGet f1 a + AVM.frameGet f1 b) &&& 0xffffffffffffffff = addrV := by
    rcases matchBaseAdd?_spec hm with ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩
    · rw [frameGet_frameSet_self _ (by rw [hlen]; exact ht1Lt),
        frameGet_set_ne _ ht1NeBase.symm, (addM_base_off _ _).2]; rfl
    · rw [frameGet_frameSet_self _ (by rw [hlen]; exact ht1Lt),
        frameGet_set_ne _ ht1NeBase.symm, (addM_base_off _ _).1]; rfl
  have hs2 : AVM.step P s1 = .next s2 := by
    unfold AVM.step; dsimp only [s1]; rw [hcode (st + 1) (by omega), h1]
    dsimp only [Instr.sem, AVM.dstep]
    rw [haddVal, show fn.entry.toNat + (st + 1) + 1 = fn.entry.toNat + (st + 2) by omega]
  have haddrGet : AVM.frameGet f2 t1' = addrV :=
    frameGet_frameSet_self _ (by simp [f1, AVM.frameSet, hlen, ht1'Lt])
  cases hld : AVM.memLoad s.mem 8 false addrV 0xffffffffffffffff with
  | none =>
    refine ⟨2, fun r => ?_⟩
    rw [show 2 + 1 + r = 1 + (1 + (1 + r)) by omega,
      Nat.add_comm 1 (1 + (1 + r))]
    dsimp only [AVM.run]; rw [hs1, Nat.add_comm 1 (1 + r)]; dsimp only [AVM.run]; rw [hs2]
    rw [Nat.add_comm 1 r]; dsimp only [AVM.run]
    have htrap : AVM.step P s2 = .trap := by
      unfold AVM.step; dsimp only [s2, s1]; rw [hcode (st + 2) hbd, h2]
      dsimp only [Instr.sem, AVM.dstep]; rw [haddrGet, hld]
    rw [htrap]
  | some v =>
    intro r
    have hs3 : AVM.step P s2 = .next
        { s with pc := fn.entry.toNat + (st + 3), frame := AVM.frameSet f2 va v } := by
      unfold AVM.step; dsimp only [s2, s1]; rw [hcode (st + 2) hbd, h2]
      dsimp only [Instr.sem, AVM.dstep]
      rw [haddrGet, hld, show fn.entry.toNat + (st + 2) + 1 = fn.entry.toNat + (st + 3) by omega]
    rw [show 3 + r = 1 + (1 + (1 + r)) by omega, Nat.add_comm 1 (1 + (1 + r))]
    dsimp only [AVM.run]; rw [hs1, Nat.add_comm 1 (1 + r)]; dsimp only [AVM.run]; rw [hs2]
    rw [Nat.add_comm 1 r]; dsimp only [AVM.run]; rw [hs3]

private theorem step_cond_read {P : Prog} {fn : FnInfo} {slice : Array Instr}
    {st : Nat} {t1 t1' va sIdx sBase sLen : Slot} {a b : Slot}
    {pc3 pc6 : UInt32} {s : AVM.State} {ns : Nat}
    (hcode : ∀ k, k < slice.size → P.code[fn.entry.toNat + k]? = slice[k]?)
    (hbd : st + 5 < slice.size)
    (h0 : slice[st]? = some (.jult sIdx sLen pc3))
    (h1 : slice[st + 1]? = some (.movI va 0))
    (h2 : slice[st + 2]? = some (.jmp pc6))
    (h3 : slice[st + 3]? = some (.shlI t1 sIdx 3 0xffffffffffffffff))
    (h4 : slice[st + 4]? = some (.addM t1' a b 0xffffffffffffffff))
    (h5 : slice[st + 5]? = some (.ld8 va t1' 0xffffffffffffffff))
    (hpc3 : pc3.toNat = fn.entry.toNat + (st + 3))
    (hpc6 : pc6.toNat = fn.entry.toNat + (st + 6))
    (hm : matchBaseAdd? a b t1 = some sBase)
    (hlen : s.frame.length = ns) (ht1Lt : t1.toNat < ns) (ht1'Lt : t1'.toNat < ns)
    (hvaLt : va.toNat < ns) (ht1NeBase : t1 ≠ sBase)
    (hpc : s.pc = fn.entry.toNat + st) :
    match readLimbAddMem64 s.mem (AVM.frameGet s.frame sBase)
        (some (AVM.frameGet s.frame sLen)) (AVM.frameGet s.frame sIdx) with
    | none => ∃ k, ∀ r, AVM.run P (k + 1 + r) s = .trap
    | some v =>
      ∃ k f', 0 < k ∧
        (∀ r, AVM.run P (k + r) s =
          AVM.run P r { s with pc := fn.entry.toNat + (st + 6), frame := f' }) ∧
        f'.length = ns ∧
        AVM.frameGet f' va = v ∧
        ∀ u, u ≠ t1.toNat → u ≠ t1'.toNat → u ≠ va.toNat → f'.getD u 0 = s.frame.getD u 0 := by
  unfold readLimbAddMem64
  by_cases hlt : AVM.frameGet s.frame sIdx < AVM.frameGet s.frame sLen
  · simp only [hlt, ↓reduceIte]
    let s3 : AVM.State := { s with pc := fn.entry.toNat + (st + 3) }
    have hs0 : AVM.step P s = .next s3 := by
      unfold AVM.step; rw [hpc, hcode st (by omega), h0]
      dsimp only [Instr.sem, AVM.dstep]; simp [hlt, hpc3, s3]
    have hread := step_limb_read (st := st + 3) hcode (by omega) h3 h4 h5 hm hlen ht1Lt ht1'Lt
      hvaLt ht1NeBase rfl (s := s3)
    dsimp only [s3] at hread
    cases hld : AVM.memLoad s.mem 8 false
        (limbAddAddr (AVM.frameGet s.frame sBase) (AVM.frameGet s.frame sIdx))
        0xffffffffffffffff with
    | none =>
      simp only [hld] at hread
      obtain ⟨kt, hkt⟩ := hread
      refine ⟨1 + kt, fun r => ?_⟩
      rw [show 1 + kt + 1 + r = 1 + (kt + 1 + r) by omega, Nat.add_comm 1 (kt + 1 + r)]
      dsimp only [AVM.run]; rw [hs0]; exact hkt r
    | some v =>
      simp only [hld] at hread
      let f1 := AVM.frameSet s.frame t1 (AVM.frameGet s.frame sIdx <<< 3)
      let f2 := AVM.frameSet f1 t1'
        (limbAddAddr (AVM.frameGet s.frame sBase) (AVM.frameGet s.frame sIdx))
      let f3 := AVM.frameSet f2 va v
      refine ⟨4, f3, by omega, fun r => ?_, by simp [f3, f2, f1, AVM.frameSet, hlen],
        frameGet_frameSet_self _ (by simp [f2, f1, AVM.frameSet, hlen, hvaLt]),
        fun u h1u h2u h3u => by
          simp only [f3, f2, f1]
          rw [frameSet_getD_ne _ _ _ h3u, frameSet_getD_ne _ _ _ h2u, frameSet_getD_ne _ _ _ h1u]⟩
      rw [show 4 + r = 1 + (3 + r) by omega, Nat.add_comm 1 (3 + r)]
      dsimp only [AVM.run]; rw [hs0]
      simpa [s3, show st + 3 + 3 = st + 6 by omega] using hread r
  · simp only [hlt, ↓reduceIte]
    let s1 : AVM.State := { s with pc := fn.entry.toNat + (st + 1) }
    have hs0 : AVM.step P s = .next s1 := by
      unfold AVM.step; rw [hpc, hcode st (by omega), h0]
      dsimp only [Instr.sem, AVM.dstep]; simp [hlt, s1, hpc, Nat.add_assoc]
    let f2 := AVM.frameSet s.frame va 0
    let s2 : AVM.State := { s with pc := fn.entry.toNat + (st + 2), frame := f2 }
    have hs1 : AVM.step P s1 = .next s2 := by
      unfold AVM.step; dsimp only [s1]; rw [hcode (st + 1) (by omega), h1]
      dsimp only [Instr.sem, AVM.dstep]
      simp [f2, s2, show fn.entry.toNat + (st + 1) + 1 = fn.entry.toNat + (st + 2) by omega]
    let s3 : AVM.State := { s with pc := fn.entry.toNat + (st + 6), frame := f2 }
    have hs2 : AVM.step P s2 = .next s3 := by
      unfold AVM.step; dsimp only [s2]; rw [hcode (st + 2) (by omega), h2]
      dsimp only [Instr.sem, AVM.dstep]; simp [hpc6, s3]
    refine ⟨3, f2, by omega, fun r => ?_, by simp [f2, AVM.frameSet, hlen],
      frameGet_frameSet_self _ (by rw [hlen]; exact hvaLt),
      fun u _ _ h3u => frameSet_getD_ne s.frame va 0 h3u⟩
    rw [show 3 + r = 1 + (1 + (1 + r)) by omega, Nat.add_comm 1 (1 + (1 + r))]
    dsimp only [AVM.run]; rw [hs0, Nat.add_comm 1 (1 + r)]; dsimp only [AVM.run]; rw [hs1]
    rw [Nat.add_comm 1 r]; dsimp only [AVM.run]; rw [hs2]

private theorem step_addc_store_inc {P : Prog} {fn : FnInfo} {slice : Array Instr}
    {st : Nat} {sSum sCarry argA argB t3 t3' sIdx sLim sObase : Slot} {a14 b14 : Slot}
    {backPc : UInt32} {va bv : UInt64} {s : AVM.State} {ns : Nat}
    (hcode : ∀ k, k < slice.size → P.code[fn.entry.toNat + k]? = slice[k]?)
    (hbd : st + 4 < slice.size)
    (h0 : slice[st]? = some (.addc sSum sCarry argA argB sCarry 64 0xffffffffffffffff))
    (h1 : slice[st + 1]? = some (.shlI t3 sIdx 3 0xffffffffffffffff))
    (h2 : slice[st + 2]? = some (.addM t3' a14 b14 0xffffffffffffffff))
    (h3 : slice[st + 3]? = some (.st8 sSum t3'))
    (h4 : slice[st + 4]? = some (.incjlt sIdx sLim backPc))
    (hm : matchBaseAdd? a14 b14 t3 = some sObase)
    (hargs : (AVM.frameGet s.frame argA = va ∧ AVM.frameGet s.frame argB = bv) ∨
      (AVM.frameGet s.frame argA = bv ∧ AVM.frameGet s.frame argB = va))
    (hlen : s.frame.length = ns)
    (hSumLt : sSum.toNat < ns) (hCarryLt : sCarry.toNat < ns) (ht3Lt : t3.toNat < ns)
    (ht3'Lt : t3'.toNat < ns) (hIdxLt : sIdx.toNat < ns)
    (hSumNeCarry : sSum ≠ sCarry) (hSumNeIdx : sSum ≠ sIdx) (hCarryNeIdx : sCarry ≠ sIdx)
    (hSumNeO : sSum ≠ sObase) (hCarryNeO : sCarry ≠ sObase)
    (hSumNeLim : sSum ≠ sLim) (hCarryNeLim : sCarry ≠ sLim)
    (ht3NeO : t3 ≠ sObase) (ht3NeSum : t3 ≠ sSum) (ht3'NeSum : t3' ≠ sSum)
    (ht3NeIdx : t3 ≠ sIdx) (ht3'NeIdx : t3' ≠ sIdx)
    (ht3NeLim : t3 ≠ sLim) (ht3'NeLim : t3' ≠ sLim)
    (ht3NeCarry : t3 ≠ sCarry) (ht3'NeCarry : t3' ≠ sCarry)
    (hIdxNeLim : sIdx ≠ sLim)
    (hpc : s.pc = fn.entry.toNat + st) :
    match AVM.memStore s.mem 8
        (limbAddAddr (AVM.frameGet s.frame sObase) (AVM.frameGet s.frame sIdx))
        (limbAddStep va bv (AVM.frameGet s.frame sCarry)).1 with
    | none => ∃ k, ∀ r, AVM.run P (k + 1 + r) s = .trap
    | some m1 =>
      ∃ f',
        (∀ r, AVM.run P (5 + r) s = AVM.run P r
          { s with
            pc := if AVM.frameGet s.frame sIdx + 1 < AVM.frameGet s.frame sLim
                  then backPc.toNat else fn.entry.toNat + (st + 5)
            frame := f', mem := m1 }) ∧
        f'.length = ns ∧
        AVM.frameGet f' sIdx = AVM.frameGet s.frame sIdx + 1 ∧
        AVM.frameGet f' sCarry = (limbAddStep va bv (AVM.frameGet s.frame sCarry)).2 ∧
        ∀ u, u ≠ sSum.toNat → u ≠ sCarry.toNat → u ≠ t3.toNat → u ≠ t3'.toNat →
          u ≠ sIdx.toNat → f'.getD u 0 = s.frame.getD u 0 := by
  have hev : evalAddc 64 0xffffffffffffffff (AVM.frameGet s.frame argA)
      (AVM.frameGet s.frame argB) (AVM.frameGet s.frame sCarry) =
      limbAddStep va bv (AVM.frameGet s.frame sCarry) := by
    rcases hargs with ⟨hA, hB⟩ | ⟨hA, hB⟩
    · rw [hA, hB, ← limbAddStep_eq_evalAddc]
    · rw [hA, hB, addc_comm_args]
  let sumV := (limbAddStep va bv (AVM.frameGet s.frame sCarry)).1
  let coutV := (limbAddStep va bv (AVM.frameGet s.frame sCarry)).2
  let f1 := AVM.frameSet (AVM.frameSet s.frame sSum sumV) sCarry coutV
  let s1 : AVM.State := { s with pc := fn.entry.toNat + (st + 1), frame := f1 }
  have hs0 : AVM.step P s = .next s1 := by
    unfold AVM.step; rw [hpc, hcode st (by omega), h0]
    dsimp only [Instr.sem, AVM.dstep]; rw [hev]
    simp [sumV, coutV, f1, s1, hpc, Nat.add_assoc]
  have hf1Idx : AVM.frameGet f1 sIdx = AVM.frameGet s.frame sIdx := by
    rw [frameGet_set_ne _ hCarryNeIdx.symm, frameGet_set_ne _ hSumNeIdx.symm]
  have hf1O : AVM.frameGet f1 sObase = AVM.frameGet s.frame sObase := by
    rw [frameGet_set_ne _ hCarryNeO.symm, frameGet_set_ne _ hSumNeO.symm]
  have hf1Sum : AVM.frameGet f1 sSum = sumV := by
    rw [frameGet_set_ne _ hSumNeCarry, frameGet_frameSet_self _ (by rw [hlen]; exact hSumLt)]
  let f2 := AVM.frameSet f1 t3 (AVM.frameGet s.frame sIdx <<< 3)
  let s2 : AVM.State := { s1 with pc := fn.entry.toNat + (st + 2), frame := f2 }
  have hs1 : AVM.step P s1 = .next s2 := by
    unfold AVM.step; dsimp only [s1]; rw [hcode (st + 1) (by omega), h1]
    dsimp only [Instr.sem, AVM.dstep]
    rw [hf1Idx, u64_and_allOnes_eq,
      show fn.entry.toNat + (st + 1) + 1 = fn.entry.toNat + (st + 2) by omega]
    rfl
  let addrV := limbAddAddr (AVM.frameGet s.frame sObase) (AVM.frameGet s.frame sIdx)
  let f3 := AVM.frameSet f2 t3' addrV
  let s3 : AVM.State := { s2 with pc := fn.entry.toNat + (st + 3), frame := f3 }
  have haddVal : (AVM.frameGet f2 a14 + AVM.frameGet f2 b14) &&& 0xffffffffffffffff = addrV := by
    rcases matchBaseAdd?_spec hm with ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩
    · rw [frameGet_frameSet_self _ (by simp [f1, AVM.frameSet, hlen, ht3Lt]),
        frameGet_set_ne _ ht3NeO.symm, hf1O, (addM_base_off _ _).2]; rfl
    · rw [frameGet_frameSet_self _ (by simp [f1, AVM.frameSet, hlen, ht3Lt]),
        frameGet_set_ne _ ht3NeO.symm, hf1O, (addM_base_off _ _).1]; rfl
  have hs2 : AVM.step P s2 = .next s3 := by
    unfold AVM.step; dsimp only [s2, s1]; rw [hcode (st + 2) (by omega), h2]
    dsimp only [Instr.sem, AVM.dstep]
    rw [haddVal, show fn.entry.toNat + (st + 2) + 1 = fn.entry.toNat + (st + 3) by omega]
  have hf3Addr : AVM.frameGet f3 t3' = addrV :=
    frameGet_frameSet_self _ (by simp [f2, f1, AVM.frameSet, hlen, ht3'Lt])
  have hf3Sum : AVM.frameGet f3 sSum = sumV := by
    rw [frameGet_set_ne _ ht3'NeSum.symm, frameGet_set_ne _ ht3NeSum.symm, hf1Sum]
  cases hms : AVM.memStore s.mem 8 addrV sumV with
  | none =>
    refine ⟨3, fun r => ?_⟩
    rw [show 3 + 1 + r = 1 + (1 + (1 + (1 + r))) by omega,
      Nat.add_comm 1 (1 + (1 + (1 + r)))]
    dsimp only [AVM.run]; rw [hs0, Nat.add_comm 1 (1 + (1 + r))]
    dsimp only [AVM.run]; rw [hs1, Nat.add_comm 1 (1 + r)]
    dsimp only [AVM.run]; rw [hs2, Nat.add_comm 1 r]; dsimp only [AVM.run]
    have htrap : AVM.step P s3 = .trap := by
      unfold AVM.step; dsimp only [s3, s2, s1]; rw [hcode (st + 3) (by omega), h3]
      dsimp only [Instr.sem, AVM.dstep]; rw [hf3Sum, hf3Addr, hms]
    rw [htrap]
  | some m1 =>
    let s4 : AVM.State := { s with pc := fn.entry.toNat + (st + 4), frame := f3, mem := m1 }
    have hs3 : AVM.step P s3 = .next s4 := by
      unfold AVM.step; dsimp only [s3, s2, s1]; rw [hcode (st + 3) (by omega), h3]
      dsimp only [Instr.sem, AVM.dstep]
      rw [hf3Sum, hf3Addr, hms,
        show fn.entry.toNat + (st + 3) + 1 = fn.entry.toNat + (st + 4) by omega]
    have hf3Idx : AVM.frameGet f3 sIdx = AVM.frameGet s.frame sIdx := by
      rw [frameGet_set_ne _ ht3'NeIdx.symm, frameGet_set_ne _ ht3NeIdx.symm, hf1Idx]
    have hf3Lim : AVM.frameGet f3 sLim = AVM.frameGet s.frame sLim := by
      rw [frameGet_set_ne _ ht3'NeLim.symm, frameGet_set_ne _ ht3NeLim.symm,
        frameGet_set_ne _ hCarryNeLim.symm, frameGet_set_ne _ hSumNeLim.symm]
    let f4 := AVM.frameSet f3 sIdx (AVM.frameGet s.frame sIdx + 1)
    let s5 : AVM.State :=
      { s with
        pc := if AVM.frameGet s.frame sIdx + 1 < AVM.frameGet s.frame sLim
              then backPc.toNat else fn.entry.toNat + (st + 5)
        frame := f4, mem := m1 }
    have hs4 : AVM.step P s4 = .next s5 := by
      unfold AVM.step; dsimp only [s4]; rw [hcode (st + 4) hbd, h4]
      dsimp only [Instr.sem, AVM.dstep]
      rw [hf3Idx, frameGet_set_ne _ hIdxNeLim.symm, hf3Lim]
      by_cases hlt : AVM.frameGet s.frame sIdx + 1 < AVM.frameGet s.frame sLim
      · simp [hlt, f4, s5]
      · simp [hlt, f4, s5, show fn.entry.toNat + (st + 4) + 1 = fn.entry.toNat + (st + 5) by omega]
    refine ⟨f4, fun r => ?_, by simp [f4, f3, f2, f1, AVM.frameSet, hlen],
      frameGet_frameSet_self _ (by simp [f3, f2, f1, AVM.frameSet, hlen, hIdxLt]), ?_, ?_⟩
    · rw [show 5 + r = 1 + (1 + (1 + (1 + (1 + r)))) by omega,
        Nat.add_comm 1 (1 + (1 + (1 + (1 + r))))]
      dsimp only [AVM.run]; rw [hs0, Nat.add_comm 1 (1 + (1 + (1 + r)))]
      dsimp only [AVM.run]; rw [hs1, Nat.add_comm 1 (1 + (1 + r))]
      dsimp only [AVM.run]; rw [hs2, Nat.add_comm 1 (1 + r)]
      dsimp only [AVM.run]; rw [hs3, Nat.add_comm 1 r]
      dsimp only [AVM.run]; rw [hs4]
    · rw [frameGet_set_ne _ hCarryNeIdx, frameGet_set_ne _ ht3'NeCarry.symm,
        frameGet_set_ne _ ht3NeCarry.symm,
        frameGet_frameSet_self _ (by simp [AVM.frameSet, hlen, hCarryLt])]
    · intro u hu1 hu2 hu3 hu4 hu5
      simp only [f4, f3, f2, f1]
      rw [frameSet_getD_ne _ _ _ hu5, frameSet_getD_ne _ _ _ hu4, frameSet_getD_ne _ _ _ hu3,
        frameSet_getD_ne _ _ _ hu2, frameSet_getD_ne _ _ _ hu1]

/-- Shared single-iteration contract satisfied by both `checkLimbAddCondAt` and
`checkLimbAddUncondAt`. -/
private structure LimbAddIterContract (P : Prog) (fn : FnInfo) (liveIn : Array (Array Bool))
    (desc : LimbAddDesc) : Prop where
  sIdxNeCarry : desc.sIdx ≠ desc.sCarry
  sIdxLt : desc.sIdx.toNat < fn.numSlots.toNat
  sCarryLt : desc.sCarry.toNat < fn.numSlots.toNat
  exitLiveSz : (liveIn.getD desc.exitOff #[]).size = fn.numSlots.toNat
  iter : ∀ s : AVM.State,
    s.pc = fn.entry.toNat + desc.headerOff →
    s.frame.length = fn.numSlots.toNat →
    match stepLimbAddMem64 desc s.frame (AVM.frameGet s.frame desc.sIdx)
        (AVM.frameGet s.frame desc.sCarry) s.mem with
    | none => ∃ k, ∀ r, AVM.run P (k + 1 + r) s = .trap
    | some (c1, m1) =>
      ∃ k s1, 0 < k ∧ (∀ r, AVM.run P (k + r) s = AVM.run P r s1) ∧
        s1.pc = fn.entry.toNat +
          (if AVM.frameGet s.frame desc.sIdx + 1 < AVM.frameGet s.frame desc.sLim
           then desc.headerOff else desc.exitOff) ∧
        s1.mem = m1 ∧ s1.stk = s.stk ∧ s1.retCount = s.retCount ∧
        s1.frame.length = fn.numSlots.toNat ∧
        AVM.frameGet s1.frame desc.sIdx = AVM.frameGet s.frame desc.sIdx + 1 ∧
        AVM.frameGet s1.frame desc.sCarry = c1 ∧
        AVM.frameGet s1.frame desc.sLim = AVM.frameGet s.frame desc.sLim ∧
        AVM.frameGet s1.frame desc.sAbase = AVM.frameGet s.frame desc.sAbase ∧
        (∀ sl, desc.sAlen? = some sl → AVM.frameGet s1.frame sl = AVM.frameGet s.frame sl) ∧
        AVM.frameGet s1.frame desc.sBbase = AVM.frameGet s.frame desc.sBbase ∧
        (∀ sl, desc.sBlen? = some sl → AVM.frameGet s1.frame sl = AVM.frameGet s.frame sl) ∧
        AVM.frameGet s1.frame desc.sObase = AVM.frameGet s.frame desc.sObase ∧
        (∀ v, v < fn.numSlots.toNat → v ≠ desc.sIdx.toNat → v ≠ desc.sCarry.toNat →
          (liveIn.getD desc.exitOff #[]).getD v false = true →
          s1.frame.getD v 0 = s.frame.getD v 0)

private theorem checkLimbAddCondAt_contract {P : Prog} {fn : FnInfo} {slice : Array Instr}
    {liveIn : Array (Array Bool)} {st : Nat} {desc : LimbAddDesc}
    (hcode : ∀ k, k < slice.size → P.code[fn.entry.toNat + k]? = slice[k]?)
    (hchk : checkLimbAddCondAt fn slice liveIn st = some desc) :
    LimbAddIterContract P fn liveIn desc := by
  unfold checkLimbAddCondAt at hchk
  dsimp only at hchk
  by_cases hpre : (fn.numSlots.toNat == 0 || 65536 < fn.numSlots.toNat ||
      liveIn.size != slice.size || st + 17 ≥ slice.size) = true
  · simp [hpre] at hchk
  · have hpreF : (fn.numSlots.toNat == 0 || 65536 < fn.numSlots.toNat ||
        liveIn.size != slice.size || st + 17 ≥ slice.size) = false :=
      Bool.eq_false_iff.mpr hpre
    simp only [hpreF, Bool.false_eq_true, ↓reduceIte] at hchk
    by_cases hliveSz : ((liveIn.getD (st + 17) #[]).size != fn.numSlots.toNat) = true
    · rw [hliveSz] at hchk; simp at hchk
    · have hliveSzF : ((liveIn.getD (st + 17) #[]).size != fn.numSlots.toNat) = false :=
        Bool.eq_false_iff.mpr hliveSz
      rw [hliveSzF] at hchk; simp only [Bool.false_eq_true, ↓reduceIte] at hchk
      have hst17 : st + 17 < slice.size := by
        simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, not_or] at hpre; omega
      have hExitSz : (liveIn.getD (st + 17) #[]).size = fn.numSlots.toNat := by
        simpa [bne_iff_ne] using hliveSz
      split at hchk <;> try cases hchk
      rename_i idx0 alen pc3 va0 pc6 t1 idx3 t1' a4 b4 va5 t1'5 idx6 blen pc9 vb0 pc12
        t2 idx9 t2' a10 b10 vb11 t2'11 sSum sCarry argA argB cIn t3 idx13 t3' a14 b14
        sum15 t3'15 sIdx sLim backPc
        h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16
      split at hchk <;> try cases hchk
      rename_i sAbase sBbase sObase hmA hmB hmO
      split at hchk
      · rename_i hcond
        simp only [Option.some.injEq] at hchk; subst hchk
        simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, bne_iff_ne,
          decide_eq_true_eq, List.all_cons, List.all_nil, Bool.and_true, slotNotIn,
          Bool.not_eq_true'] at hcond
        rcases hcond with ⟨⟨⟨⟨⟨hPcs, hIdxs⟩, hRegs⟩, hBds⟩, hDisj⟩, hDead⟩
        rcases hPcs with ⟨⟨⟨⟨hpc3, hpc6⟩, hpc9⟩, hpc12⟩, hbackPc⟩
        rcases hIdxs with ⟨⟨⟨⟨heqI0, heqI3⟩, heqI6⟩, heqI9⟩, heqI13⟩
        subst idx0; subst idx3; subst idx6; subst idx9; subst idx13
        rcases hRegs with ⟨⟨⟨⟨⟨⟨⟨heqVa, heqVb⟩, heqT1'⟩, heqT2'⟩, heqT3'⟩, heqSum⟩, heqCin⟩, hArg⟩
        subst va5; subst vb11; subst t1'5; subst t2'11; subst t3'15; subst sum15; subst cIn
        rcases hBds with ⟨⟨⟨hIdxLt, hCarryLt⟩,
          hLimLt, hAbLt, hAlLt, hBbLt, hBlLt, hObLt⟩,
          ht1Lt, ht1'Lt, hvaLt, ht2Lt, ht2'Lt, hvbLt, hSumLt, ht3Lt, ht3'Lt⟩
        rcases hDisj with ⟨⟨⟨⟨⟨⟨⟨⟨hIC,
          hILim, hIAb, hIAl, hIBb, hIBl, hIOb⟩,
          hCLim, hCAb, hCAl, hCBb, hCBl, hCOb⟩,
          ⟨⟨ht1I, ht1C⟩, ht1Lim, ht1Ab, ht1Al, ht1Bb, ht1Bl, ht1Ob⟩,
          ⟨⟨ht1'I, ht1'C⟩, ht1'Lim, ht1'Ab, ht1'Al, ht1'Bb, ht1'Bl, ht1'Ob⟩,
          ⟨⟨hvaI, hvaC⟩, hvaLim, hvaAb, hvaAl, hvaBb, hvaBl, hvaOb⟩,
          ⟨⟨ht2I, ht2C⟩, ht2Lim, ht2Ab, ht2Al, ht2Bb, ht2Bl, ht2Ob⟩,
          ⟨⟨ht2'I, ht2'C⟩, ht2'Lim, ht2'Ab, ht2'Al, ht2'Bb, ht2'Bl, ht2'Ob⟩,
          ⟨⟨hvbI, hvbC⟩, hvbLim, hvbAb, hvbAl, hvbBb, hvbBl, hvbOb⟩,
          ⟨⟨hSumI, hSumC⟩, hSumLim, hSumAb, hSumAl, hSumBb, hSumBl, hSumOb⟩,
          ⟨⟨ht3I, ht3C⟩, ht3Lim, ht3Ab, ht3Al, ht3Bb, ht3Bl, ht3Ob⟩,
          ⟨⟨ht3'I, ht3'C⟩, ht3'Lim, ht3'Ab, ht3'Al, ht3'Bb, ht3'Bl, ht3'Ob⟩⟩,
          ht2Va⟩, ht2'Va⟩, hvbVa⟩, ht3Sum⟩, ht3'Sum⟩
        rcases hDead with ⟨ht1D, ht1'D, hvaD, ht2D, ht2'D, hvbD, hSumD, ht3D, ht3'D⟩
        refine ⟨hIC, hIdxLt, hCarryLt, hExitSz, fun s hpc hlen => ?_⟩
        unfold stepLimbAddMem64
        dsimp only [Option.map_some]
        have hrA := step_cond_read (st := st) hcode (by omega) h0 h1 h2 h3 h4 h5 hpc3 hpc6 hmA
          hlen ht1Lt ht1'Lt hvaLt ht1Ab.symm hpc
        cases hA : readLimbAddMem64 s.mem (AVM.frameGet s.frame sAbase)
            (some (AVM.frameGet s.frame alen)) (AVM.frameGet s.frame sIdx) with
        | none =>
          simp only [hA] at hrA ⊢; exact hrA
        | some av =>
          simp only [hA] at hrA ⊢
          obtain ⟨kA, fA, hkAPos, hrunA, hlenA, hvaGet, hpresA⟩ := hrA
          let sA : AVM.State := { s with pc := fn.entry.toNat + (st + 6), frame := fA }
          have hIdxA : AVM.frameGet fA sIdx = AVM.frameGet s.frame sIdx :=
            hpresA _ (slot_toNat_ne_of_ne ht1I.symm) (slot_toNat_ne_of_ne ht1'I.symm)
              (slot_toNat_ne_of_ne hvaI.symm)
          have hBbaseA : AVM.frameGet fA sBbase = AVM.frameGet s.frame sBbase :=
            hpresA _ (slot_toNat_ne_of_ne ht1Bb) (slot_toNat_ne_of_ne ht1'Bb)
              (slot_toNat_ne_of_ne hvaBb)
          have hBlenA : AVM.frameGet fA blen = AVM.frameGet s.frame blen :=
            hpresA _ (slot_toNat_ne_of_ne ht1Bl) (slot_toNat_ne_of_ne ht1'Bl)
              (slot_toNat_ne_of_ne hvaBl)
          have hrB := step_cond_read (st := st + 6) hcode (by omega) h6 h7 h8 h9 h10 h11
            (by omega) (by omega) hmB hlenA ht2Lt ht2'Lt hvbLt ht2Bb.symm rfl (s := sA)
          rw [show sA.mem = s.mem from rfl, hBbaseA, hBlenA, hIdxA] at hrB
          cases hB : readLimbAddMem64 s.mem (AVM.frameGet s.frame sBbase)
              (some (AVM.frameGet s.frame blen)) (AVM.frameGet s.frame sIdx) with
          | none =>
            simp only [hB] at hrB ⊢
            obtain ⟨kt, hkt⟩ := hrB
            refine ⟨kA + kt, fun r => ?_⟩
            rw [show kA + kt + 1 + r = kA + (kt + 1 + r) by omega, hrunA]
            exact hkt r
          | some bv =>
            simp only [hB] at hrB ⊢
            obtain ⟨kB, fB, hkBPos, hrunB, hlenB, hvbGet, hpresB⟩ := hrB
            let sB : AVM.State := { s with pc := fn.entry.toNat + (st + 12), frame := fB }
            have hpresAB : ∀ u, u ≠ t1.toNat → u ≠ t1'.toNat → u ≠ va0.toNat →
                u ≠ t2.toNat → u ≠ t2'.toNat → u ≠ vb0.toNat →
                fB.getD u 0 = s.frame.getD u 0 := fun u h1u h2u h3u h4u h5u h6u =>
              (hpresB u h4u h5u h6u).trans (hpresA u h1u h2u h3u)
            have hIdxB : AVM.frameGet fB sIdx = AVM.frameGet s.frame sIdx :=
              hpresAB _ (slot_toNat_ne_of_ne ht1I.symm) (slot_toNat_ne_of_ne ht1'I.symm)
                (slot_toNat_ne_of_ne hvaI.symm) (slot_toNat_ne_of_ne ht2I.symm)
                (slot_toNat_ne_of_ne ht2'I.symm) (slot_toNat_ne_of_ne hvbI.symm)
            have hCarryB : AVM.frameGet fB sCarry = AVM.frameGet s.frame sCarry :=
              hpresAB _ (slot_toNat_ne_of_ne ht1C.symm) (slot_toNat_ne_of_ne ht1'C.symm)
                (slot_toNat_ne_of_ne hvaC.symm) (slot_toNat_ne_of_ne ht2C.symm)
                (slot_toNat_ne_of_ne ht2'C.symm) (slot_toNat_ne_of_ne hvbC.symm)
            have hObaseB : AVM.frameGet fB sObase = AVM.frameGet s.frame sObase :=
              hpresAB _ (slot_toNat_ne_of_ne ht1Ob) (slot_toNat_ne_of_ne ht1'Ob)
                (slot_toNat_ne_of_ne hvaOb) (slot_toNat_ne_of_ne ht2Ob)
                (slot_toNat_ne_of_ne ht2'Ob) (slot_toNat_ne_of_ne hvbOb)
            have hLimB : AVM.frameGet fB sLim = AVM.frameGet s.frame sLim :=
              hpresAB _ (slot_toNat_ne_of_ne ht1Lim) (slot_toNat_ne_of_ne ht1'Lim)
                (slot_toNat_ne_of_ne hvaLim) (slot_toNat_ne_of_ne ht2Lim)
                (slot_toNat_ne_of_ne ht2'Lim) (slot_toNat_ne_of_ne hvbLim)
            have hvaB : AVM.frameGet fB va0 = av :=
              (hpresB _ (slot_toNat_ne_of_ne ht2Va.symm) (slot_toNat_ne_of_ne ht2'Va.symm)
                (slot_toNat_ne_of_ne hvbVa.symm)).trans hvaGet
            have hargsB : (AVM.frameGet fB argA = av ∧ AVM.frameGet fB argB = bv) ∨
                (AVM.frameGet fB argA = bv ∧ AVM.frameGet fB argB = av) := by
              rcases hArg with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact Or.inl ⟨hvaB, hvbGet⟩
              · exact Or.inr ⟨hvbGet, hvaB⟩
            have hTail := step_addc_store_inc (st := st + 12) (va := av) (bv := bv)
              hcode (by omega) h12 h13 h14 h15 h16 hmO hargsB hlenB
              hSumLt hCarryLt ht3Lt ht3'Lt hIdxLt
              hSumC hSumI hIC.symm hSumOb.symm hCOb.symm hSumLim.symm hCLim.symm
              ht3Ob.symm ht3Sum ht3'Sum ht3I ht3'I ht3Lim.symm ht3'Lim.symm ht3C ht3'C hILim.symm
              rfl (s := sB)
            rw [show sB.mem = s.mem from rfl, hCarryB, hObaseB, hIdxB, hLimB] at hTail
            cases hms : AVM.memStore s.mem 8
                (limbAddAddr (AVM.frameGet s.frame sObase) (AVM.frameGet s.frame sIdx))
                (limbAddStep av bv (AVM.frameGet s.frame sCarry)).1 with
            | none =>
              simp only [hms] at hTail ⊢
              obtain ⟨kt, hkt⟩ := hTail
              refine ⟨kA + kB + kt, fun r => ?_⟩
              rw [show kA + kB + kt + 1 + r = kA + (kB + (kt + 1 + r)) by omega, hrunA]
              have hrunB' := hrunB (kt + 1 + r)
              simpa [sA, sB, show st + 6 + 6 = st + 12 by omega] using hrunB'.trans (hkt r)
            | some m1 =>
              simp only [hms] at hTail ⊢
              obtain ⟨fF, hrunF, hlenF, hIdxF, hCarryF, hpresF⟩ := hTail
              let sF : AVM.State :=
                { s with
                  pc := fn.entry.toNat +
                    (if AVM.frameGet s.frame sIdx + 1 < AVM.frameGet s.frame sLim
                     then st else st + 17)
                  frame := fF, mem := m1 }
              have hpcF : (if AVM.frameGet s.frame sIdx + 1 < AVM.frameGet s.frame sLim
                  then backPc.toNat else fn.entry.toNat + (st + 12 + 5)) = sF.pc := by
                dsimp only [sF]; split <;> omega
              have hpresAll : ∀ u, u ≠ t1.toNat → u ≠ t1'.toNat → u ≠ va0.toNat →
                  u ≠ t2.toNat → u ≠ t2'.toNat → u ≠ vb0.toNat →
                  u ≠ sSum.toNat → u ≠ sCarry.toNat → u ≠ t3.toNat → u ≠ t3'.toNat →
                  u ≠ sIdx.toNat → fF.getD u 0 = s.frame.getD u 0 :=
                fun u h1u h2u h3u h4u h5u h6u h7u h8u h9u h10u h11u =>
                  (hpresF u h7u h8u h9u h10u h11u).trans (hpresAB u h1u h2u h3u h4u h5u h6u)
              refine ⟨kA + kB + 5, sF, by omega, fun r => ?_, rfl, rfl, rfl, rfl, hlenF,
                hIdxF, hCarryF, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
              · rw [show kA + kB + 5 + r = kA + (kB + (5 + r)) by omega, hrunA]
                have hrunB' := hrunB (5 + r)
                have hrunF' := hrunF r
                rw [hpcF] at hrunF'
                simpa [sA, sB, show st + 6 + 6 = st + 12 by omega] using hrunB'.trans hrunF'
              · exact hpresAll _ (slot_toNat_ne_of_ne ht1Lim) (slot_toNat_ne_of_ne ht1'Lim)
                  (slot_toNat_ne_of_ne hvaLim) (slot_toNat_ne_of_ne ht2Lim)
                  (slot_toNat_ne_of_ne ht2'Lim) (slot_toNat_ne_of_ne hvbLim)
                  (slot_toNat_ne_of_ne hSumLim) (slot_toNat_ne_of_ne hCLim)
                  (slot_toNat_ne_of_ne ht3Lim) (slot_toNat_ne_of_ne ht3'Lim)
                  (slot_toNat_ne_of_ne hILim)
              · exact hpresAll _ (slot_toNat_ne_of_ne ht1Ab) (slot_toNat_ne_of_ne ht1'Ab)
                  (slot_toNat_ne_of_ne hvaAb) (slot_toNat_ne_of_ne ht2Ab)
                  (slot_toNat_ne_of_ne ht2'Ab) (slot_toNat_ne_of_ne hvbAb)
                  (slot_toNat_ne_of_ne hSumAb) (slot_toNat_ne_of_ne hCAb)
                  (slot_toNat_ne_of_ne ht3Ab) (slot_toNat_ne_of_ne ht3'Ab)
                  (slot_toNat_ne_of_ne hIAb)
              · rintro sl ⟨rfl⟩
                exact hpresAll _ (slot_toNat_ne_of_ne ht1Al) (slot_toNat_ne_of_ne ht1'Al)
                  (slot_toNat_ne_of_ne hvaAl) (slot_toNat_ne_of_ne ht2Al)
                  (slot_toNat_ne_of_ne ht2'Al) (slot_toNat_ne_of_ne hvbAl)
                  (slot_toNat_ne_of_ne hSumAl) (slot_toNat_ne_of_ne hCAl)
                  (slot_toNat_ne_of_ne ht3Al) (slot_toNat_ne_of_ne ht3'Al)
                  (slot_toNat_ne_of_ne hIAl)
              · exact hpresAll _ (slot_toNat_ne_of_ne ht1Bb) (slot_toNat_ne_of_ne ht1'Bb)
                  (slot_toNat_ne_of_ne hvaBb) (slot_toNat_ne_of_ne ht2Bb)
                  (slot_toNat_ne_of_ne ht2'Bb) (slot_toNat_ne_of_ne hvbBb)
                  (slot_toNat_ne_of_ne hSumBb) (slot_toNat_ne_of_ne hCBb)
                  (slot_toNat_ne_of_ne ht3Bb) (slot_toNat_ne_of_ne ht3'Bb)
                  (slot_toNat_ne_of_ne hIBb)
              · rintro sl ⟨rfl⟩
                exact hpresAll _ (slot_toNat_ne_of_ne ht1Bl) (slot_toNat_ne_of_ne ht1'Bl)
                  (slot_toNat_ne_of_ne hvaBl) (slot_toNat_ne_of_ne ht2Bl)
                  (slot_toNat_ne_of_ne ht2'Bl) (slot_toNat_ne_of_ne hvbBl)
                  (slot_toNat_ne_of_ne hSumBl) (slot_toNat_ne_of_ne hCBl)
                  (slot_toNat_ne_of_ne ht3Bl) (slot_toNat_ne_of_ne ht3'Bl)
                  (slot_toNat_ne_of_ne hIBl)
              · exact hpresAll _ (slot_toNat_ne_of_ne ht1Ob) (slot_toNat_ne_of_ne ht1'Ob)
                  (slot_toNat_ne_of_ne hvaOb) (slot_toNat_ne_of_ne ht2Ob)
                  (slot_toNat_ne_of_ne ht2'Ob) (slot_toNat_ne_of_ne hvbOb)
                  (slot_toNat_ne_of_ne hSumOb) (slot_toNat_ne_of_ne hCOb)
                  (slot_toNat_ne_of_ne ht3Ob) (slot_toNat_ne_of_ne ht3'Ob)
                  (slot_toNat_ne_of_ne hIOb)
              · intro v _ hvI hvC hvLive
                have neOfDead : ∀ t : Slot, (liveIn.getD (st + 17) #[]).getD t.toNat false = false →
                    v ≠ t.toNat := fun t hd heq => by rw [heq, hd] at hvLive; cases hvLive
                exact hpresAll v (neOfDead t1 ht1D) (neOfDead t1' ht1'D) (neOfDead va0 hvaD)
                  (neOfDead t2 ht2D) (neOfDead t2' ht2'D) (neOfDead vb0 hvbD)
                  (neOfDead sSum hSumD) hvC (neOfDead t3 ht3D) (neOfDead t3' ht3'D) hvI
      · cases hchk

private theorem checkLimbAddUncondAt_contract {P : Prog} {fn : FnInfo} {slice : Array Instr}
    {liveIn : Array (Array Bool)} {st : Nat} {desc : LimbAddDesc}
    (hcode : ∀ k, k < slice.size → P.code[fn.entry.toNat + k]? = slice[k]?)
    (hchk : checkLimbAddUncondAt fn slice liveIn st = some desc) :
    LimbAddIterContract P fn liveIn desc := by
  unfold checkLimbAddUncondAt at hchk
  dsimp only at hchk
  by_cases hpre : (fn.numSlots.toNat == 0 || 65536 < fn.numSlots.toNat ||
      liveIn.size != slice.size || st + 11 ≥ slice.size) = true
  · simp [hpre] at hchk
  · have hpreF : (fn.numSlots.toNat == 0 || 65536 < fn.numSlots.toNat ||
        liveIn.size != slice.size || st + 11 ≥ slice.size) = false :=
      Bool.eq_false_iff.mpr hpre
    simp only [hpreF, Bool.false_eq_true, ↓reduceIte] at hchk
    by_cases hliveSz : ((liveIn.getD (st + 11) #[]).size != fn.numSlots.toNat) = true
    · rw [hliveSz] at hchk; simp at hchk
    · have hliveSzF : ((liveIn.getD (st + 11) #[]).size != fn.numSlots.toNat) = false :=
        Bool.eq_false_iff.mpr hliveSz
      rw [hliveSzF] at hchk; simp only [Bool.false_eq_true, ↓reduceIte] at hchk
      have hst11 : st + 11 < slice.size := by
        simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, not_or] at hpre; omega
      have hExitSz : (liveIn.getD (st + 11) #[]).size = fn.numSlots.toNat := by
        simpa [bne_iff_ne] using hliveSz
      split at hchk <;> try cases hchk
      rename_i t1 idx0 t1' a1 b1 va t1'2 t2 idx3 t2' a4 b4 vb t2'5
        sSum sCarry argA argB cIn t3 idx7 t3' a8 b8 sum9 t3'9 sIdx sLim backPc
        h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
      split at hchk <;> try cases hchk
      rename_i sAbase sBbase sObase hmA hmB hmO
      split at hchk
      · rename_i hcond
        simp only [Option.some.injEq] at hchk; subst hchk
        simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, bne_iff_ne,
          decide_eq_true_eq, List.all_cons, List.all_nil, Bool.and_true, slotNotIn,
          Bool.not_eq_true'] at hcond
        rcases hcond with ⟨⟨⟨⟨⟨hbackPc, hIdxs⟩, hRegs⟩, hBds⟩, hDisj⟩, hDead⟩
        rcases hIdxs with ⟨⟨heqI0, heqI3⟩, heqI7⟩
        subst idx0; subst idx3; subst idx7
        rcases hRegs with ⟨⟨⟨⟨⟨heqT1', heqT2'⟩, heqT3'⟩, heqSum⟩, heqCin⟩, hArg⟩
        subst t1'2; subst t2'5; subst t3'9; subst sum9; subst cIn
        rcases hBds with ⟨⟨⟨hIdxLt, hCarryLt⟩, hLimLt, hAbLt, hBbLt, hObLt⟩,
          ht1Lt, ht1'Lt, hvaLt, ht2Lt, ht2'Lt, hvbLt, hSumLt, ht3Lt, ht3'Lt⟩
        rcases hDisj with ⟨⟨⟨⟨⟨⟨⟨⟨hIC,
          hILim, hIAb, hIBb, hIOb⟩,
          hCLim, hCAb, hCBb, hCOb⟩,
          ⟨⟨ht1I, ht1C⟩, ht1Lim, ht1Ab, ht1Bb, ht1Ob⟩,
          ⟨⟨ht1'I, ht1'C⟩, ht1'Lim, ht1'Ab, ht1'Bb, ht1'Ob⟩,
          ⟨⟨hvaI, hvaC⟩, hvaLim, hvaAb, hvaBb, hvaOb⟩,
          ⟨⟨ht2I, ht2C⟩, ht2Lim, ht2Ab, ht2Bb, ht2Ob⟩,
          ⟨⟨ht2'I, ht2'C⟩, ht2'Lim, ht2'Ab, ht2'Bb, ht2'Ob⟩,
          ⟨⟨hvbI, hvbC⟩, hvbLim, hvbAb, hvbBb, hvbOb⟩,
          ⟨⟨hSumI, hSumC⟩, hSumLim, hSumAb, hSumBb, hSumOb⟩,
          ⟨⟨ht3I, ht3C⟩, ht3Lim, ht3Ab, ht3Bb, ht3Ob⟩,
          ⟨⟨ht3'I, ht3'C⟩, ht3'Lim, ht3'Ab, ht3'Bb, ht3'Ob⟩⟩,
          ht2Va⟩, ht2'Va⟩, hvbVa⟩, ht3Sum⟩, ht3'Sum⟩
        rcases hDead with ⟨ht1D, ht1'D, hvaD, ht2D, ht2'D, hvbD, hSumD, ht3D, ht3'D⟩
        refine ⟨hIC, hIdxLt, hCarryLt, hExitSz, fun s hpc hlen => ?_⟩
        unfold stepLimbAddMem64 readLimbAddMem64
        dsimp only [Option.map_none]
        have hrA := step_limb_read (st := st) hcode (by omega) h0 h1 h2 hmA hlen ht1Lt ht1'Lt
          hvaLt ht1Ab.symm hpc
        cases hA : AVM.memLoad s.mem 8 false
            (limbAddAddr (AVM.frameGet s.frame sAbase) (AVM.frameGet s.frame sIdx))
            0xffffffffffffffff with
        | none => simp only [hA] at hrA ⊢; exact hrA
        | some av =>
          simp only [hA] at hrA ⊢
          let fA := AVM.frameSet
            (AVM.frameSet (AVM.frameSet s.frame t1 (AVM.frameGet s.frame sIdx <<< 3))
              t1' (limbAddAddr (AVM.frameGet s.frame sAbase) (AVM.frameGet s.frame sIdx))) va av
          let sA : AVM.State := { s with pc := fn.entry.toNat + (st + 3), frame := fA }
          have hlenA : fA.length = fn.numSlots.toNat := by simp [fA, AVM.frameSet, hlen]
          have hpresA : ∀ u, u ≠ t1.toNat → u ≠ t1'.toNat → u ≠ va.toNat →
              fA.getD u 0 = s.frame.getD u 0 := fun u h1u h2u h3u => by
            simp only [fA]
            rw [frameSet_getD_ne _ _ _ h3u, frameSet_getD_ne _ _ _ h2u, frameSet_getD_ne _ _ _ h1u]
          have hvaGet : AVM.frameGet fA va = av :=
            frameGet_frameSet_self _ (by simp [AVM.frameSet, hlen, hvaLt])
          have hIdxA : AVM.frameGet fA sIdx = AVM.frameGet s.frame sIdx :=
            hpresA _ (slot_toNat_ne_of_ne ht1I.symm) (slot_toNat_ne_of_ne ht1'I.symm)
              (slot_toNat_ne_of_ne hvaI.symm)
          have hBbaseA : AVM.frameGet fA sBbase = AVM.frameGet s.frame sBbase :=
            hpresA _ (slot_toNat_ne_of_ne ht1Bb) (slot_toNat_ne_of_ne ht1'Bb)
              (slot_toNat_ne_of_ne hvaBb)
          have hrB := step_limb_read (st := st + 3) hcode (by omega) h3 h4 h5 hmB hlenA ht2Lt
            ht2'Lt hvbLt ht2Bb.symm rfl (s := sA)
          rw [show sA.mem = s.mem from rfl, hBbaseA, hIdxA] at hrB
          cases hB : AVM.memLoad s.mem 8 false
              (limbAddAddr (AVM.frameGet s.frame sBbase) (AVM.frameGet s.frame sIdx))
              0xffffffffffffffff with
          | none =>
            simp only [hB] at hrB ⊢
            obtain ⟨kt, hkt⟩ := hrB
            refine ⟨3 + kt, fun r => ?_⟩
            rw [show 3 + kt + 1 + r = 3 + (kt + 1 + r) by omega, hrA]
            exact hkt r
          | some bv =>
            simp only [hB] at hrB ⊢
            let fB := AVM.frameSet
              (AVM.frameSet (AVM.frameSet fA t2 (AVM.frameGet s.frame sIdx <<< 3))
                t2' (limbAddAddr (AVM.frameGet s.frame sBbase) (AVM.frameGet s.frame sIdx))) vb bv
            let sB : AVM.State := { s with pc := fn.entry.toNat + (st + 6), frame := fB }
            have hlenB : fB.length = fn.numSlots.toNat := by simp [fB, AVM.frameSet, hlenA]
            have hpresB : ∀ u, u ≠ t2.toNat → u ≠ t2'.toNat → u ≠ vb.toNat →
                fB.getD u 0 = fA.getD u 0 := fun u h1u h2u h3u => by
              simp only [fB]
              rw [frameSet_getD_ne _ _ _ h3u, frameSet_getD_ne _ _ _ h2u,
                frameSet_getD_ne _ _ _ h1u]
            have hpresAB : ∀ u, u ≠ t1.toNat → u ≠ t1'.toNat → u ≠ va.toNat →
                u ≠ t2.toNat → u ≠ t2'.toNat → u ≠ vb.toNat →
                fB.getD u 0 = s.frame.getD u 0 := fun u h1u h2u h3u h4u h5u h6u =>
              (hpresB u h4u h5u h6u).trans (hpresA u h1u h2u h3u)
            have hvbGet : AVM.frameGet fB vb = bv :=
              frameGet_frameSet_self _ (by simp [AVM.frameSet, hlenA, hvbLt])
            have hvaB : AVM.frameGet fB va = av :=
              (hpresB _ (slot_toNat_ne_of_ne ht2Va.symm) (slot_toNat_ne_of_ne ht2'Va.symm)
                (slot_toNat_ne_of_ne hvbVa.symm)).trans hvaGet
            have hIdxB : AVM.frameGet fB sIdx = AVM.frameGet s.frame sIdx :=
              hpresAB _ (slot_toNat_ne_of_ne ht1I.symm) (slot_toNat_ne_of_ne ht1'I.symm)
                (slot_toNat_ne_of_ne hvaI.symm) (slot_toNat_ne_of_ne ht2I.symm)
                (slot_toNat_ne_of_ne ht2'I.symm) (slot_toNat_ne_of_ne hvbI.symm)
            have hCarryB : AVM.frameGet fB sCarry = AVM.frameGet s.frame sCarry :=
              hpresAB _ (slot_toNat_ne_of_ne ht1C.symm) (slot_toNat_ne_of_ne ht1'C.symm)
                (slot_toNat_ne_of_ne hvaC.symm) (slot_toNat_ne_of_ne ht2C.symm)
                (slot_toNat_ne_of_ne ht2'C.symm) (slot_toNat_ne_of_ne hvbC.symm)
            have hObaseB : AVM.frameGet fB sObase = AVM.frameGet s.frame sObase :=
              hpresAB _ (slot_toNat_ne_of_ne ht1Ob) (slot_toNat_ne_of_ne ht1'Ob)
                (slot_toNat_ne_of_ne hvaOb) (slot_toNat_ne_of_ne ht2Ob)
                (slot_toNat_ne_of_ne ht2'Ob) (slot_toNat_ne_of_ne hvbOb)
            have hLimB : AVM.frameGet fB sLim = AVM.frameGet s.frame sLim :=
              hpresAB _ (slot_toNat_ne_of_ne ht1Lim) (slot_toNat_ne_of_ne ht1'Lim)
                (slot_toNat_ne_of_ne hvaLim) (slot_toNat_ne_of_ne ht2Lim)
                (slot_toNat_ne_of_ne ht2'Lim) (slot_toNat_ne_of_ne hvbLim)
            have hargsB : (AVM.frameGet fB argA = av ∧ AVM.frameGet fB argB = bv) ∨
                (AVM.frameGet fB argA = bv ∧ AVM.frameGet fB argB = av) := by
              rcases hArg with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact Or.inl ⟨hvaB, hvbGet⟩
              · exact Or.inr ⟨hvbGet, hvaB⟩
            have hTail := step_addc_store_inc (st := st + 6) (va := av) (bv := bv)
              hcode (by omega) h6 h7 h8 h9 h10 hmO hargsB hlenB
              hSumLt hCarryLt ht3Lt ht3'Lt hIdxLt
              hSumC hSumI hIC.symm hSumOb.symm hCOb.symm hSumLim.symm hCLim.symm
              ht3Ob.symm ht3Sum ht3'Sum ht3I ht3'I ht3Lim.symm ht3'Lim.symm ht3C ht3'C hILim.symm
              rfl (s := sB)
            rw [show sB.mem = s.mem from rfl, hCarryB, hObaseB, hIdxB, hLimB] at hTail
            cases hms : AVM.memStore s.mem 8
                (limbAddAddr (AVM.frameGet s.frame sObase) (AVM.frameGet s.frame sIdx))
                (limbAddStep av bv (AVM.frameGet s.frame sCarry)).1 with
            | none =>
              simp only [hms] at hTail ⊢
              obtain ⟨kt, hkt⟩ := hTail
              refine ⟨6 + kt, fun r => ?_⟩
              rw [show 6 + kt + 1 + r = 3 + (3 + (kt + 1 + r)) by omega, hrA]
              have hrB' := hrB (kt + 1 + r)
              simpa [sA, sB, fB, hIdxA, hBbaseA, show st + 3 + 3 = st + 6 by omega] using
                hrB'.trans (hkt r)
            | some m1 =>
              simp only [hms] at hTail ⊢
              obtain ⟨fF, hrunF, hlenF, hIdxF, hCarryF, hpresF⟩ := hTail
              let sF : AVM.State :=
                { s with
                  pc := fn.entry.toNat +
                    (if AVM.frameGet s.frame sIdx + 1 < AVM.frameGet s.frame sLim
                     then st else st + 11)
                  frame := fF, mem := m1 }
              have hpcF : (if AVM.frameGet s.frame sIdx + 1 < AVM.frameGet s.frame sLim
                  then backPc.toNat else fn.entry.toNat + (st + 6 + 5)) = sF.pc := by
                dsimp only [sF]; split <;> omega
              have hpresAll : ∀ u, u ≠ t1.toNat → u ≠ t1'.toNat → u ≠ va.toNat →
                  u ≠ t2.toNat → u ≠ t2'.toNat → u ≠ vb.toNat →
                  u ≠ sSum.toNat → u ≠ sCarry.toNat → u ≠ t3.toNat → u ≠ t3'.toNat →
                  u ≠ sIdx.toNat → fF.getD u 0 = s.frame.getD u 0 :=
                fun u h1u h2u h3u h4u h5u h6u h7u h8u h9u h10u h11u =>
                  (hpresF u h7u h8u h9u h10u h11u).trans (hpresAB u h1u h2u h3u h4u h5u h6u)
              refine ⟨11, sF, by omega, fun r => ?_, rfl, rfl, rfl, rfl, hlenF,
                hIdxF, hCarryF, ?_, ?_, (fun _ h => by cases h), ?_,
                (fun _ h => by cases h), ?_, ?_⟩
              · rw [show 11 + r = 3 + (3 + (5 + r)) by omega, hrA]
                have hrB' := hrB (5 + r)
                have hrunF' := hrunF r
                rw [hpcF] at hrunF'
                simpa [sA, sB, fB, hIdxA, hBbaseA, show st + 3 + 3 = st + 6 by omega] using
                  hrB'.trans hrunF'
              · exact hpresAll _ (slot_toNat_ne_of_ne ht1Lim) (slot_toNat_ne_of_ne ht1'Lim)
                  (slot_toNat_ne_of_ne hvaLim) (slot_toNat_ne_of_ne ht2Lim)
                  (slot_toNat_ne_of_ne ht2'Lim) (slot_toNat_ne_of_ne hvbLim)
                  (slot_toNat_ne_of_ne hSumLim) (slot_toNat_ne_of_ne hCLim)
                  (slot_toNat_ne_of_ne ht3Lim) (slot_toNat_ne_of_ne ht3'Lim)
                  (slot_toNat_ne_of_ne hILim)
              · exact hpresAll _ (slot_toNat_ne_of_ne ht1Ab) (slot_toNat_ne_of_ne ht1'Ab)
                  (slot_toNat_ne_of_ne hvaAb) (slot_toNat_ne_of_ne ht2Ab)
                  (slot_toNat_ne_of_ne ht2'Ab) (slot_toNat_ne_of_ne hvbAb)
                  (slot_toNat_ne_of_ne hSumAb) (slot_toNat_ne_of_ne hCAb)
                  (slot_toNat_ne_of_ne ht3Ab) (slot_toNat_ne_of_ne ht3'Ab)
                  (slot_toNat_ne_of_ne hIAb)
              · exact hpresAll _ (slot_toNat_ne_of_ne ht1Bb) (slot_toNat_ne_of_ne ht1'Bb)
                  (slot_toNat_ne_of_ne hvaBb) (slot_toNat_ne_of_ne ht2Bb)
                  (slot_toNat_ne_of_ne ht2'Bb) (slot_toNat_ne_of_ne hvbBb)
                  (slot_toNat_ne_of_ne hSumBb) (slot_toNat_ne_of_ne hCBb)
                  (slot_toNat_ne_of_ne ht3Bb) (slot_toNat_ne_of_ne ht3'Bb)
                  (slot_toNat_ne_of_ne hIBb)
              · exact hpresAll _ (slot_toNat_ne_of_ne ht1Ob) (slot_toNat_ne_of_ne ht1'Ob)
                  (slot_toNat_ne_of_ne hvaOb) (slot_toNat_ne_of_ne ht2Ob)
                  (slot_toNat_ne_of_ne ht2'Ob) (slot_toNat_ne_of_ne hvbOb)
                  (slot_toNat_ne_of_ne hSumOb) (slot_toNat_ne_of_ne hCOb)
                  (slot_toNat_ne_of_ne ht3Ob) (slot_toNat_ne_of_ne ht3'Ob)
                  (slot_toNat_ne_of_ne hIOb)
              · intro v _ hvI hvC hvLive
                have neOfDead : ∀ t : Slot, (liveIn.getD (st + 11) #[]).getD t.toNat false = false →
                    v ≠ t.toNat := fun t hd heq => by rw [heq, hd] at hvLive; cases hvLive
                exact hpresAll v (neOfDead t1 ht1D) (neOfDead t1' ht1'D) (neOfDead va hvaD)
                  (neOfDead t2 ht2D) (neOfDead t2' ht2'D) (neOfDead vb hvbD)
                  (neOfDead sSum hSumD) hvC (neOfDead t3 ht3D) (neOfDead t3' ht3'D) hvI
      · cases hchk

private theorem stepLimbAddMem64_frame_congr {desc : LimbAddDesc} {f1 f2 : List UInt64}
    (hA : AVM.frameGet f1 desc.sAbase = AVM.frameGet f2 desc.sAbase)
    (hAl : ∀ sl, desc.sAlen? = some sl → AVM.frameGet f1 sl = AVM.frameGet f2 sl)
    (hB : AVM.frameGet f1 desc.sBbase = AVM.frameGet f2 desc.sBbase)
    (hBl : ∀ sl, desc.sBlen? = some sl → AVM.frameGet f1 sl = AVM.frameGet f2 sl)
    (hO : AVM.frameGet f1 desc.sObase = AVM.frameGet f2 desc.sObase) :
    ∀ i c m, stepLimbAddMem64 desc f1 i c m = stepLimbAddMem64 desc f2 i c m := by
  intro i c m
  have hAlEq : desc.sAlen?.map (AVM.frameGet f1) = desc.sAlen?.map (AVM.frameGet f2) := by
    cases h : desc.sAlen? with
    | none => rfl
    | some sl => simp [hAl sl h]
  have hBlEq : desc.sBlen?.map (AVM.frameGet f1) = desc.sBlen?.map (AVM.frameGet f2) := by
    cases h : desc.sBlen? with
    | none => rfl
    | some sl => simp [hBl sl h]
  unfold stepLimbAddMem64
  rw [hA, hAlEq, hB, hBlEq, hO]

private theorem limbAddLoopMem64_frame_congr {desc : LimbAddDesc} {f1 f2 : List UInt64}
    {lim : UInt64}
    (hA : AVM.frameGet f1 desc.sAbase = AVM.frameGet f2 desc.sAbase)
    (hAl : ∀ sl, desc.sAlen? = some sl → AVM.frameGet f1 sl = AVM.frameGet f2 sl)
    (hB : AVM.frameGet f1 desc.sBbase = AVM.frameGet f2 desc.sBbase)
    (hBl : ∀ sl, desc.sBlen? = some sl → AVM.frameGet f1 sl = AVM.frameGet f2 sl)
    (hO : AVM.frameGet f1 desc.sObase = AVM.frameGet f2 desc.sObase) :
    ∀ n i c m,
      limbAddLoopMem64 desc f1 lim n i c m = limbAddLoopMem64 desc f2 lim n i c m := by
  intro n
  induction n with
  | zero => intro i c m; rfl
  | succ k ih =>
    intro i c m
    unfold limbAddLoopMem64
    by_cases hlt : i < lim
    · simp only [hlt, ↓reduceIte, stepLimbAddMem64_frame_congr hA hAl hB hBl hO]
      cases stepLimbAddMem64 desc f2 i c m with
      | none => rfl
      | some p => exact ih (i + 1) p.1 p.2
    · simp [hlt]

private theorem limbAdd_tail_equiv {P : Prog} {fn : FnInfo} {liveIn : Array (Array Bool)}
    {desc : LimbAddDesc} (hc : LimbAddIterContract P fn liveIn desc) :
    ∀ n s,
      s.pc = fn.entry.toNat + desc.headerOff →
      s.frame.length = fn.numSlots.toNat →
      AVM.frameGet s.frame desc.sIdx < AVM.frameGet s.frame desc.sLim →
      (AVM.frameGet s.frame desc.sLim).toNat - (AVM.frameGet s.frame desc.sIdx).toNat = n →
      match limbAddLoopMem64 desc s.frame (AVM.frameGet s.frame desc.sLim) n
          (AVM.frameGet s.frame desc.sIdx) (AVM.frameGet s.frame desc.sCarry) s.mem with
      | none => ∃ k, ∀ r, AVM.run P (k + 1 + r) s = .trap
      | some (c', m') =>
        ∃ k s', 0 < k ∧ (∀ r, AVM.run P (k + r) s = AVM.run P r s') ∧
          s'.pc = fn.entry.toNat + desc.exitOff ∧ s'.mem = m' ∧
          s'.stk = s.stk ∧ s'.retCount = s.retCount ∧
          FrameAgree fn.numSlots.toNat (liveIn.getD desc.exitOff #[])
            (AVM.frameSet (AVM.frameSet s.frame desc.sIdx (AVM.frameGet s.frame desc.sLim))
              desc.sCarry c') s'.frame := by
  intro n
  induction n with
  | zero =>
    intro s _ _ hlt hdiff
    have : (AVM.frameGet s.frame desc.sIdx).toNat < (AVM.frameGet s.frame desc.sLim).toNat := hlt
    omega
  | succ m ih =>
    intro s hpc hlen hlt hdiff
    have h1 := hc.iter s hpc hlen
    unfold limbAddLoopMem64
    simp only [hlt, ↓reduceIte]
    cases hst : stepLimbAddMem64 desc s.frame (AVM.frameGet s.frame desc.sIdx)
        (AVM.frameGet s.frame desc.sCarry) s.mem with
    | none => simp only [hst] at h1 ⊢; exact h1
    | some p =>
      obtain ⟨c1, m1⟩ := p
      simp only [hst] at h1 ⊢
      obtain ⟨k1, s1, hk1Pos, hrun1, hpc1, hmem1, hstk1, hrc1, hlen1,
        hIdx1, hCarry1, hLim1, hA1, hAl1, hB1, hBl1, hO1, hLive1⟩ := h1
      have hno : (AVM.frameGet s.frame desc.sIdx).toNat + 1 < 2 ^ 64 := by
        have := (AVM.frameGet s.frame desc.sLim).toNat_lt
        have : (AVM.frameGet s.frame desc.sIdx).toNat <
          (AVM.frameGet s.frame desc.sLim).toNat := hlt
        omega
      have hinc : (AVM.frameGet s.frame desc.sIdx + 1).toNat =
          (AVM.frameGet s.frame desc.sIdx).toNat + 1 := by
        rw [UInt64.toNat_add]; exact Nat.mod_eq_of_lt hno
      cases m with
      | zero =>
        have hnot : ¬ (AVM.frameGet s.frame desc.sIdx + 1 < AVM.frameGet s.frame desc.sLim) := by
          intro h; have : (AVM.frameGet s.frame desc.sIdx + 1).toNat <
            (AVM.frameGet s.frame desc.sLim).toNat := h; omega
        have heqLim : AVM.frameGet s.frame desc.sIdx + 1 = AVM.frameGet s.frame desc.sLim :=
          UInt64.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq
            (show (AVM.frameGet s.frame desc.sIdx + 1).toNat =
              (AVM.frameGet s.frame desc.sLim).toNat by
              have : (AVM.frameGet s.frame desc.sIdx).toNat <
                (AVM.frameGet s.frame desc.sLim).toNat := hlt
              omega))
        simp only [hnot, ↓reduceIte] at hpc1
        simp only [limbAddLoopMem64]
        refine ⟨k1, s1, hk1Pos, hrun1, hpc1, hmem1, hstk1, hrc1,
          by simp [AVM.frameSet, hlen], hlen1, hc.exitLiveSz, fun v hvLt hvLive => ?_⟩
        by_cases hvC : v = desc.sCarry.toNat
        · rw [list_getD_eq_frameGet _ desc.sCarry hvC, list_getD_eq_frameGet _ desc.sCarry hvC,
            frameGet_frameSet_self _ (by simp [AVM.frameSet, hlen, hc.sCarryLt]), hCarry1]
        · by_cases hvI : v = desc.sIdx.toNat
          · rw [list_getD_eq_frameGet _ desc.sIdx hvI, list_getD_eq_frameGet _ desc.sIdx hvI,
              frameGet_set_ne _ hc.sIdxNeCarry,
              frameGet_frameSet_self _ (by rw [hlen]; exact hc.sIdxLt), hIdx1, heqLim]
          · rw [frameSet_getD_ne _ _ _ hvC, frameSet_getD_ne _ _ _ hvI]
            exact (hLive1 v hvLt hvI hvC hvLive).symm
      | succ m' =>
        have hlt1 : AVM.frameGet s.frame desc.sIdx + 1 < AVM.frameGet s.frame desc.sLim := by
          show (AVM.frameGet s.frame desc.sIdx + 1).toNat <
            (AVM.frameGet s.frame desc.sLim).toNat; omega
        simp only [hlt1, ↓reduceIte] at hpc1
        have hcongr := limbAddLoopMem64_frame_congr (lim := AVM.frameGet s.frame desc.sLim)
          hA1 hAl1 hB1 hBl1 hO1 (m' + 1) (AVM.frameGet s.frame desc.sIdx + 1) c1 m1
        rw [← hcongr, ← hLim1, ← hIdx1, ← hCarry1, ← hmem1]
        have hih := ih s1 hpc1 hlen1 (by rw [hIdx1, hLim1]; exact hlt1)
          (by rw [hLim1, hIdx1, hinc]; omega)
        cases hloop : limbAddLoopMem64 desc s1.frame (AVM.frameGet s1.frame desc.sLim) (m' + 1)
            (AVM.frameGet s1.frame desc.sIdx) (AVM.frameGet s1.frame desc.sCarry) s1.mem with
        | none =>
          simp only [hloop] at hih ⊢
          obtain ⟨k2, hk2⟩ := hih
          refine ⟨k1 + k2, fun r => ?_⟩
          rw [show k1 + k2 + 1 + r = k1 + (k2 + 1 + r) by omega, hrun1]
          exact hk2 r
        | some p2 =>
          obtain ⟨c', m'⟩ := p2
          simp only [hloop] at hih ⊢
          obtain ⟨k2, s', hk2Pos, hrun2, hpc2, hmem2, hstk2, hrc2, hag2⟩ := hih
          refine ⟨k1 + k2, s', by omega, fun r => ?_, hpc2, hmem2,
            hstk2.trans hstk1, hrc2.trans hrc1,
            by simp [AVM.frameSet, hlen], hag2.2.1, hc.exitLiveSz, fun v hvLt hvLive => ?_⟩
          · rw [show k1 + k2 + r = k1 + (k2 + r) by omega, hrun1, hrun2]
          · have h2v := hag2.2.2.2 v hvLt hvLive
            by_cases hvC : v = desc.sCarry.toNat
            · rw [← h2v, list_getD_eq_frameGet _ desc.sCarry hvC,
                list_getD_eq_frameGet _ desc.sCarry hvC,
                frameGet_frameSet_self _ (by simp [AVM.frameSet, hlen, hc.sCarryLt]),
                frameGet_frameSet_self _ (by simp [AVM.frameSet, hlen1, hc.sCarryLt])]
            · by_cases hvI : v = desc.sIdx.toNat
              · rw [← h2v, list_getD_eq_frameGet _ desc.sIdx hvI,
                  list_getD_eq_frameGet _ desc.sIdx hvI,
                  frameGet_set_ne _ hc.sIdxNeCarry, frameGet_set_ne _ hc.sIdxNeCarry,
                  frameGet_frameSet_self _ (by rw [hlen]; exact hc.sIdxLt),
                  frameGet_frameSet_self _ (by rw [hlen1]; exact hc.sIdxLt), hLim1]
              · rw [← h2v, frameSet_getD_ne _ _ _ hvC, frameSet_getD_ne _ _ _ hvI,
                  frameSet_getD_ne _ _ _ hvC, frameSet_getD_ne _ _ _ hvI]
                exact (hLive1 v hvLt hvI hvC hvLive).symm

private theorem limbAdd_contract_sound {P : Prog} {fn : FnInfo} {liveIn : Array (Array Bool)}
    {desc : LimbAddDesc} {s : AVM.State}
    (hc : LimbAddIterContract P fn liveIn desc)
    (hpc : s.pc = fn.entry.toNat + desc.headerOff)
    (hlen : s.frame.length = fn.numSlots.toNat) :
    (execLimbAddAVM desc fn.entry.toNat s = none →
      ∃ k, ∀ r, AVM.run P (k + 1 + r) s = .trap) ∧
    (∀ sExec, execLimbAddAVM desc fn.entry.toNat s = some sExec →
      ∃ k s', 0 < k ∧ (∀ r, AVM.run P (k + r) s = AVM.run P r s') ∧
        s'.pc = sExec.pc ∧ s'.mem = sExec.mem ∧
        s'.stk = sExec.stk ∧ s'.retCount = sExec.retCount ∧
        FrameAgree fn.numSlots.toNat (liveIn.getD desc.exitOff #[]) sExec.frame s'.frame) := by
  have h1 := hc.iter s hpc hlen
  unfold execLimbAddAVM
  cases hst : stepLimbAddMem64 desc s.frame (AVM.frameGet s.frame desc.sIdx)
      (AVM.frameGet s.frame desc.sCarry) s.mem with
  | none =>
    simp only [hst] at h1 ⊢
    exact ⟨fun _ => h1, fun _ h => by cases h⟩
  | some p1 =>
    obtain ⟨c1, m1⟩ := p1
    simp only [hst] at h1 ⊢
    obtain ⟨k1, s1, hk1Pos, hrun1, hpc1, hmem1, hstk1, hrc1, hlen1,
      hIdx1, hCarry1, hLim1, hA1, hAl1, hB1, hBl1, hO1, hLive1⟩ := h1
    by_cases hlt1 : AVM.frameGet s.frame desc.sIdx + 1 < AVM.frameGet s.frame desc.sLim
    · simp only [hlt1, ↓reduceIte] at hpc1 ⊢
      have hcongr := limbAddLoopMem64_frame_congr (lim := AVM.frameGet s.frame desc.sLim)
        hA1 hAl1 hB1 hBl1 hO1
        ((AVM.frameGet s.frame desc.sLim).toNat - (AVM.frameGet s.frame desc.sIdx + 1).toNat)
        (AVM.frameGet s.frame desc.sIdx + 1) c1 m1
      rw [← hcongr, ← hLim1, ← hIdx1, ← hCarry1, ← hmem1]
      have htail := limbAdd_tail_equiv hc
        ((AVM.frameGet s1.frame desc.sLim).toNat - (AVM.frameGet s1.frame desc.sIdx).toNat)
        s1 hpc1 hlen1 (by rw [hIdx1, hLim1]; exact hlt1) rfl
      cases hloop : limbAddLoopMem64 desc s1.frame (AVM.frameGet s1.frame desc.sLim)
          ((AVM.frameGet s1.frame desc.sLim).toNat - (AVM.frameGet s1.frame desc.sIdx).toNat)
          (AVM.frameGet s1.frame desc.sIdx) (AVM.frameGet s1.frame desc.sCarry) s1.mem with
      | none =>
        simp only [hloop] at htail ⊢
        refine ⟨fun _ => ?_, fun _ h => by cases h⟩
        obtain ⟨k2, hk2⟩ := htail
        refine ⟨k1 + k2, fun r => ?_⟩
        rw [show k1 + k2 + 1 + r = k1 + (k2 + 1 + r) by omega, hrun1]
        exact hk2 r
      | some p2 =>
        obtain ⟨c', m'⟩ := p2
        simp only [hloop, Option.some.injEq] at htail ⊢
        refine ⟨(fun h => by cases h), fun sExec hsEq => ?_⟩
        subst hsEq
        obtain ⟨k2, s', hk2Pos, hrun2, hpc2, hmem2, hstk2, hrc2, hag2⟩ := htail
        refine ⟨k1 + k2, s', by omega, fun r => ?_, hpc2, hmem2,
          hstk2.trans hstk1, hrc2.trans hrc1,
          by simp [AVM.frameSet, hlen], hag2.2.1, hc.exitLiveSz, fun v hvLt hvLive => ?_⟩
        · rw [show k1 + k2 + r = k1 + (k2 + r) by omega, hrun1, hrun2]
        · have h2v := hag2.2.2.2 v hvLt hvLive
          by_cases hvC : v = desc.sCarry.toNat
          · rw [← h2v, list_getD_eq_frameGet _ desc.sCarry hvC,
              list_getD_eq_frameGet _ desc.sCarry hvC,
              frameGet_frameSet_self _ (by simp [AVM.frameSet, hlen, hc.sCarryLt]),
              frameGet_frameSet_self _ (by simp [AVM.frameSet, hlen1, hc.sCarryLt])]
          · by_cases hvI : v = desc.sIdx.toNat
            · rw [← h2v, list_getD_eq_frameGet _ desc.sIdx hvI,
                list_getD_eq_frameGet _ desc.sIdx hvI,
                frameGet_set_ne _ hc.sIdxNeCarry, frameGet_set_ne _ hc.sIdxNeCarry,
                frameGet_frameSet_self _ (by rw [hlen]; exact hc.sIdxLt),
                frameGet_frameSet_self _ (by rw [hlen1]; exact hc.sIdxLt), hLim1]
            · rw [← h2v, frameSet_getD_ne _ _ _ hvC, frameSet_getD_ne _ _ _ hvI,
                frameSet_getD_ne _ _ _ hvC, frameSet_getD_ne _ _ _ hvI]
              exact (hLive1 v hvLt hvI hvC hvLive).symm
    · simp only [hlt1, ↓reduceIte, Option.some.injEq] at hpc1 ⊢
      refine ⟨(fun h => by cases h), fun sExec hsEq => ?_⟩
      subst hsEq
      refine ⟨k1, s1, hk1Pos, hrun1, hpc1, hmem1, hstk1, hrc1,
        by simp [AVM.frameSet, hlen], hlen1, hc.exitLiveSz, fun v hvLt hvLive => ?_⟩
      by_cases hvC : v = desc.sCarry.toNat
      · rw [list_getD_eq_frameGet _ desc.sCarry hvC, list_getD_eq_frameGet _ desc.sCarry hvC,
          frameGet_frameSet_self _ (by simp [AVM.frameSet, hlen, hc.sCarryLt]), hCarry1]
      · by_cases hvI : v = desc.sIdx.toNat
        · rw [list_getD_eq_frameGet _ desc.sIdx hvI, list_getD_eq_frameGet _ desc.sIdx hvI,
            frameGet_set_ne _ hc.sIdxNeCarry,
            frameGet_frameSet_self _ (by rw [hlen]; exact hc.sIdxLt), hIdx1]
        · rw [frameSet_getD_ne _ _ _ hvC, frameSet_getD_ne _ _ _ hvI]
          exact (hLive1 v hvLt hvI hvC hvLive).symm

private theorem prog_code_eq_extractSlice {P : Prog} {fn : FnInfo}
    (hwf : Prog.wf P = true) (hfn : fn ∈ P.fns.toList) :
    ∀ k, k < (extractSlice P.code fn).size →
      P.code[fn.entry.toNat + k]? = (extractSlice P.code fn)[k]? := by
  have hfnOk : fn.entry.toNat + fn.codeLen.toNat ≤ P.code.size := by
    unfold Prog.wf at hwf
    simp only [Bool.and_eq_true, Array.all_eq_true] at hwf
    obtain ⟨idx, hidx, rfl⟩ := Array.mem_iff_getElem.mp (Array.mem_toList_iff.mp hfn)
    have h := hwf.2 idx hidx
    simp only [decide_eq_true_eq] at h
    exact h.1.1.2
  intro k hk
  have hk' : k < fn.codeLen.toNat := by simpa [extractSlice_size] using hk
  rw [Array.getElem?_eq_getElem hk, extractSlice_get hk',
    Array.getElem?_eq_getElem (by omega : fn.entry.toNat + k < P.code.size)]
  simp [Array.getD, show fn.entry.toNat + k < P.code.size by omega]

/-- End-to-end bytecode soundness for `checkLimbAddAt`: exact multi-iteration equivalence
between `AVM.run P` from `fn.entry + desc.headerOff` and `execLimbAddAVM` (`<= std3`). -/
public theorem checkLimbAddAt_sound {P : Prog} {fn : FnInfo} {slice : Array Instr}
    {liveIn : Array (Array Bool)} {st : Nat} {desc : LimbAddDesc} {s : AVM.State}
    (hwf : Prog.wf P = true) (hfn : fn ∈ P.fns.toList)
    (hslice : slice = extractSlice P.code fn)
    (hchk : checkLimbAddAt fn slice liveIn st = some desc)
    (hpc : s.pc = fn.entry.toNat + desc.headerOff)
    (hlen : s.frame.length = fn.numSlots.toNat) :
    (execLimbAddAVM desc fn.entry.toNat s = none →
      ∃ k, ∀ r, AVM.run P (k + 1 + r) s = .trap) ∧
    (∀ sExec, execLimbAddAVM desc fn.entry.toNat s = some sExec →
      ∃ k s', 0 < k ∧ (∀ r, AVM.run P (k + r) s = AVM.run P r s') ∧
        s'.pc = sExec.pc ∧ s'.mem = sExec.mem ∧
        s'.stk = sExec.stk ∧ s'.retCount = sExec.retCount ∧
        FrameAgree fn.numSlots.toNat (liveIn.getD desc.exitOff #[]) sExec.frame s'.frame) := by
  have hcode : ∀ k, k < slice.size → P.code[fn.entry.toNat + k]? = slice[k]? :=
    hslice ▸ prog_code_eq_extractSlice hwf hfn
  unfold checkLimbAddAt at hchk
  cases h1 : checkLimbAddCondAt fn slice liveIn st with
  | some d =>
    simp only [h1, Option.some.injEq] at hchk; subst hchk
    exact limbAdd_contract_sound (checkLimbAddCondAt_contract hcode h1) hpc hlen
  | none =>
    simp only [h1] at hchk
    exact limbAdd_contract_sound (checkLimbAddUncondAt_contract hcode hchk) hpc hlen

/-- End-to-end concrete `ByteArray` refinement combining `checkLimbAddAt_sound` and
`execLimbAddFrame_refines_AVM` (`<= std3`). -/
public theorem limbAdd_concrete_equiv {P : Prog} {fn : FnInfo} {slice : Array Instr}
    {liveIn : Array (Array Bool)} {st : Nat} {desc : LimbAddDesc}
    {s sExec : AVM.State} {mem : ByteArray}
    (hwf : Prog.wf P = true) (hfn : fn ∈ P.fns.toList)
    (hslice : slice = extractSlice P.code fn)
    (hchk : checkLimbAddAt fn slice liveIn st = some desc)
    (hpc : s.pc = fn.entry.toNat + desc.headerOff)
    (hlen : s.frame.length = fn.numSlots.toNat)
    (href : MemRefines mem s.mem)
    (hexec : execLimbAddAVM desc fn.entry.toNat s = some sExec)
    (hbds : checkLimbAddBounds desc.sAlen?.isSome desc.sBlen?.isSome
      (AVM.frameGet s.frame desc.sIdx) (AVM.frameGet s.frame desc.sLim)
      (AVM.frameGet s.frame desc.sAbase) ((desc.sAlen?.map (AVM.frameGet s.frame)).getD 0)
      (AVM.frameGet s.frame desc.sBbase) ((desc.sBlen?.map (AVM.frameGet s.frame)).getD 0)
      (AVM.frameGet s.frame desc.sObase) mem = true) :
    ∃ k s' mem', 0 < k ∧
      (∀ r, AVM.run P (k + r) s = AVM.run P r s') ∧
      execLimbAddFrame desc s.frame mem = some (sExec.frame, mem') ∧
      s'.pc = fn.entry.toNat + desc.exitOff ∧
      s'.stk = s.stk ∧ s'.retCount = s.retCount ∧
      mem'.size = mem.size ∧ MemRefines mem' s'.mem ∧
      FrameAgree fn.numSlots.toNat (liveIn.getD desc.exitOff #[]) sExec.frame s'.frame := by
  obtain ⟨k, s', hkPos, hrun, hpc', hmem', hstk', hrc', hag⟩ :=
    (checkLimbAddAt_sound hwf hfn hslice hchk hpc hlen).2 sExec hexec
  obtain ⟨mem', hfr, hsz, href'⟩ := execLimbAddFrame_refines_AVM href hexec hbds
  have hpcStk : sExec.pc = fn.entry.toNat + desc.exitOff ∧
      sExec.stk = s.stk ∧ sExec.retCount = s.retCount := by
    unfold execLimbAddAVM at hexec
    dsimp only at hexec
    cases hst : stepLimbAddMem64 desc s.frame (AVM.frameGet s.frame desc.sIdx)
        (AVM.frameGet s.frame desc.sCarry) s.mem with
    | none => simp [hst] at hexec
    | some p =>
      obtain ⟨c1, m1⟩ := p
      simp only [hst] at hexec
      by_cases hlt : AVM.frameGet s.frame desc.sIdx + 1 < AVM.frameGet s.frame desc.sLim
      · simp only [hlt, ↓reduceIte] at hexec
        cases hloop : limbAddLoopMem64 desc s.frame (AVM.frameGet s.frame desc.sLim)
            ((AVM.frameGet s.frame desc.sLim).toNat - (AVM.frameGet s.frame desc.sIdx + 1).toNat)
            (AVM.frameGet s.frame desc.sIdx + 1) c1 m1 with
        | none => rw [hloop] at hexec; cases hexec
        | some p2 =>
          simp only [hloop, Option.some.injEq] at hexec; subst hexec; exact ⟨rfl, rfl, rfl⟩
      · simp only [hlt, ↓reduceIte, Option.some.injEq] at hexec; subst hexec; exact ⟨rfl, rfl, rfl⟩
  exact ⟨k, s', mem', hkPos, hrun, hfr, hpc'.trans hpcStk.1,
    hstk'.trans hpcStk.2.1, hrc'.trans hpcStk.2.2, hsz, hmem'.symm ▸ href', hag⟩

end LeanQbe.T.FastInterp
