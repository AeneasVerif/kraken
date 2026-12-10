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
   (`AVM.run P`, covering 17-op conditional-src, 11-op unconditional-src, and 18-op
   4×-unrolled `ld8x`/`st8x` `mpn_add_n`) and `execLimbAddAVM`, matching traps, memory, `stk`,
   `retCount`, exit PC, and `FrameAgree` on all live exit slots.
5. `limbAdd_concrete_equiv`: end-to-end concrete `execLimbAddFrame` ↔ `AVM.run` theorem.
-/

namespace LeanQbe.T.FastInterp

open LeanQbe.T
open LeanQbe.T.Native
set_option autoImplicit false

/-! ## 1. Arithmetic & Concrete `ByteArray` ↔ `Mem 64` Refinement -/

public theorem limbAddStep_eq_evalAddc (a b c : UInt64) :
    limbAddStep a b c = evalAddc 64 0xffffffffffffffff a b c := by
  unfold limbAddStep evalAddc; simp

private theorem memLoad8_eq_loadBytes {m : Mem 64} {addr v : UInt64}
    (h : AVM.memLoad m 8 false addr 0xffffffffffffffff = some v) :
    ∃ bs : List UInt8, m.loadBytes addr.toBitVec 8 = some bs ∧
      v = UInt64.ofNat (Nat.ofBytes bs) := by
  unfold AVM.memLoad at h
  simp only [Bool.false_eq_true, ↓reduceIte, Option.bind_eq_some_iff, Option.some.injEq] at h
  obtain ⟨z, hz, rfl⟩ := h; rw [mem_loadInt_def, Option.map_eq_some_iff] at hz
  obtain ⟨bs, hbs, rfl⟩ := hz; refine ⟨bs, hbs, ?_⟩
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
    simp only [hli, Option.some.injEq] at hst; subst hst
    rw [mem_loadInt_def, Option.map_eq_some_iff] at hli; obtain ⟨oldBs, hload, -⟩ := hli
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
          have hparts : limbAddSrc1ModeOkU64 desc.sAlen?.isSome desc.sBlen?.isSome
                mem.size.toUInt64 (AVM.frameGet s.frame desc.sIdx) (AVM.frameGet s.frame desc.sLim)
                (AVM.frameGet s.frame desc.sAbase)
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
          have hsrc1A : limbAddSrc1OkU64 desc.sAlen?.isSome mem.size.toUInt64
              (AVM.frameGet s.frame desc.sIdx) (AVM.frameGet s.frame desc.sAbase)
              ((desc.sAlen?.map (AVM.frameGet s.frame)).getD 0) = true :=
            limbAddSrc1ModeOkU64_to_src1 hparts.1
          have hAis : (desc.sAlen?.map (AVM.frameGet s.frame)).isSome = desc.sAlen?.isSome := by
            cases desc.sAlen? <;> rfl
          have hBis : (desc.sBlen?.map (AVM.frameGet s.frame)).isSome = desc.sBlen?.isSome := by
            cases desc.sBlen? <;> rfl
          have hAvEq : readLimbAddFast1 desc.sAlen?.isSome (AVM.frameGet s.frame desc.sIdx)
              (AVM.frameGet s.frame desc.sAbase) ((desc.sAlen?.map (AVM.frameGet s.frame)).getD 0)
              mem hsz hsrc1A = av := by
            have h := readLimbAddFast1_eq_mem64 (desc.sAlen?.map (AVM.frameGet s.frame))
              (AVM.frameGet s.frame desc.sAbase) (AVM.frameGet s.frame desc.sIdx) hsz
              (by simpa [hAis] using hsrc1A) href hrA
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

private theorem la_none_elim {α : Type} {P : Prop} {d : α} (h : (none : Option α) = some d) : P :=
  nomatch h
private theorem la_ite_none {c : Bool} {α : Type} {e : Option α} {d : α}
    (h : (if c then none else e) = some d) : c = false ∧ e = some d := by
  cases c with | true => cases h | false => exact ⟨rfl, h⟩
private theorem la_opt_bind {α β : Type} {o : Option α} {f : α → Option β} {d : β}
    (h : (match o with | some v => f v | _ => none) = some d) : ∃ v, o = some v ∧ f v = some d := by
  cases o with | none => cases h | some v => exact ⟨v, rfl, h⟩
private theorem la_ite_some {c : Bool} {α : Type} {x y : α}
    (h : (if c then some x else none) = some y) : c = true ∧ x = y := by
  cases c with | false => cases h | true => exact ⟨rfl, Option.some.inj h⟩
local macro "la_p0 " o:ident h:ident : tactic =>
  `(tactic| (rcases $o:ident with _ | ins_tmp; · exact la_none_elim $h:ident
             cases ins_tmp <;> try exact la_none_elim $h:ident))
private theorem la_dn {α : Type} {Q : Prop} [Decidable Q] {t : Q → Option α}
    (h : ∀ (hq : Q), t hq = none) : dite Q t (fun _ => none) = none :=
  if hq : Q then (dite_eq_left hq).trans (h hq) else dite_eq_right hq
private theorem la_peel_g {α β : Type} {f : Option Instr → Option α} {x : Option Instr} {d : α}
    {R : Prop} (p : Instr → Option β) (hn : f none = none)
    (hd : ∀ ins, p ins = none → f (some ins) = none)
    (k : ∀ ins v, x = some ins → p ins = some v → f (some ins) = some d → R) :
    ∀ o, x = o → f o = some d → R := by
  rintro (_ | ins) rfl h; · rw [hn] at h; cases h
  cases hp : p ins with
  | none => rw [hd ins hp] at h; cases h | some v => exact k ins v rfl hp h
private theorem la_eq1 {α β : Type} {a b : α} [BEq α] [LawfulBEq α] {x y : β}
    (h : (if a == b then some x else none) = some y) : a = b ∧ x = y :=
  let ⟨hc, hq⟩ := la_ite_some h; ⟨beq_iff_eq.mp hc, hq⟩
private theorem la_eq2 {α β γ : Type} {a b : α} [BEq α] [LawfulBEq α]
    {c d : γ} [BEq γ] [LawfulBEq γ] {x y : β}
    (h : (if (a == b && c == d) then some x else none) = some y) : (a = b ∧ c = d) ∧ x = y :=
  let ⟨hc, hq⟩ := la_ite_some h; let ⟨h1, h2⟩ := Bool.and_eq_true .. |>.mp hc
  ⟨⟨beq_iff_eq.mp h1, beq_iff_eq.mp h2⟩, hq⟩
private abbrev laJult (i : Instr) := asJultU4? (some i)
private theorem laJult_eq {i a b t} : laJult i = some (a, b, t) → i = .jult a b t := by
  induction i <;> intro h <;> try exact la_none_elim h
  obtain ⟨⟩ := Option.some.inj h; rfl
private abbrev laMovI0 : Instr → Option Slot
  | .movI d m => if m == 0 then some d else none | _ => none
private theorem laMovI0_eq {i d} : laMovI0 i = some d → i = .movI d 0 := by
  induction i <;> intro h <;> try exact la_none_elim h
  obtain ⟨rfl, rfl⟩ := la_eq1 h; rfl
private abbrev laJmp : Instr → Option UInt32 | .jmp t => some t | _ => none
private theorem laJmp_eq {i t} : laJmp i = some t → i = .jmp t := by
  induction i <;> intro h <;> try exact la_none_elim h
  obtain ⟨⟩ := Option.some.inj h; rfl
private abbrev laShlI3 : Instr → Option (Slot × Slot)
  | .shlI d a s m => if s == 3 && m == 0xffffffffffffffff then some (d, a) else none | _ => none
private theorem laShlI3_eq {i d a} : laShlI3 i = some (d, a) →
    i = .shlI d a 3 0xffffffffffffffff := by
  induction i <;> intro h <;> try exact la_none_elim h
  obtain ⟨⟨rfl, rfl⟩, ⟨⟩⟩ := la_eq2 h; rfl
private abbrev laAddM64 : Instr → Option (Slot × Slot × Slot)
  | .addM d a b m => if m == 0xffffffffffffffff then some (d, a, b) else none | _ => none
private theorem laAddM64_eq {i d a b} : laAddM64 i = some (d, a, b) →
    i = .addM d a b 0xffffffffffffffff := by
  induction i <;> intro h <;> try exact la_none_elim h
  obtain ⟨rfl, ⟨⟩⟩ := la_eq1 h; rfl
private abbrev laLd8_64 : Instr → Option (Slot × Slot)
  | .ld8 d a m => if m == 0xffffffffffffffff then some (d, a) else none | _ => none
private theorem laLd8_64_eq {i d a} : laLd8_64 i = some (d, a) →
    i = .ld8 d a 0xffffffffffffffff := by
  induction i <;> intro h <;> try exact la_none_elim h
  obtain ⟨rfl, ⟨⟩⟩ := la_eq1 h; rfl
private abbrev laAddc64 (i : Instr) := asAddc64U4? (some i)
private theorem laAddc64_eq {i d0 d1 a b c} : laAddc64 i = some (d0, d1, a, b, c) →
    i = .addc d0 d1 a b c 64 0xffffffffffffffff := by
  induction i <;> intro h <;> try exact la_none_elim h
  obtain ⟨⟨rfl, rfl⟩, ⟨⟩⟩ := la_eq2 h; rfl
private abbrev laSt8 : Instr → Option (Slot × Slot) | .st8 v a => some (v, a) | _ => none
private theorem laSt8_eq {i v a} : laSt8 i = some (v, a) → i = .st8 v a := by
  induction i <;> intro h <;> try exact la_none_elim h
  obtain ⟨⟩ := Option.some.inj h; rfl
private abbrev laIncjlt : Instr → Option (Slot × Slot × UInt32)
  | .incjlt a b t => some (a, b, t) | _ => none
private theorem laIncjlt_eq {i a b t} : laIncjlt i = some (a, b, t) → i = .incjlt a b t := by
  induction i <;> intro h <;> try exact la_none_elim h
  obtain ⟨⟩ := Option.some.inj h; rfl
local macro "la_pg " e:term " , " p:ident " , " peq:ident " => "
    v:rintroPat " , " h:ident : tactic =>
  `(tactic| ((try dsimp only); generalize h_g : $e = o_g; revert o_g h_g
             refine la_peel_g $p (Eq.refl none)
               (by intro ins; induction ins <;> intro hp <;>
                   first | exact Eq.refl none |
                     (repeat' (first | exact la_none_elim hp.symm |
                                 (apply la_dn; intro h_eq; subst h_eq)))) ?_
             rintro ins_g $v $h:ident hp_g; have he_g := $peq hp_g; subst he_g; clear hp_g))

set_option smartUnfolding false in
private theorem checkLimbAddCondAt_contract {P : Prog} {fn : FnInfo} {slice : Array Instr}
    {liveIn : Array (Array Bool)} {st : Nat} {desc : LimbAddDesc}
    (hcode : ∀ k, k < slice.size → P.code[fn.entry.toNat + k]? = slice[k]?)
    (hchk : checkLimbAddCondAt fn slice liveIn st = some desc) :
    LimbAddIterContract P fn liveIn desc := by
  unfold checkLimbAddCondAt at hchk; obtain ⟨hpreF, hchk⟩ := la_ite_none hchk
  obtain ⟨hliveSzF, hchk⟩ := la_ite_none hchk
  have hst17 : st + 17 < slice.size := by
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not] at hpreF; omega
  have hExitSz : (liveIn.getD (st + 17) #[]).size = fn.numSlots.toNat := by
    simpa [bne_eq_false_iff_eq] using hliveSzF
  revert hchk; la_pg slice[st]?, laJult, laJult_eq => ⟨idx0, alen, pc3⟩, h0
  la_pg slice[st + 1]?, laMovI0, laMovI0_eq => va0, h1
  la_pg slice[st + 2]?, laJmp, laJmp_eq => pc6, h2
  la_pg slice[st + 3]?, laShlI3, laShlI3_eq => ⟨t1, idx3⟩, h3
  la_pg slice[st + 4]?, laAddM64, laAddM64_eq => ⟨t1', a4, b4⟩, h4
  la_pg slice[st + 5]?, laLd8_64, laLd8_64_eq => ⟨va5, t1'5⟩, h5
  la_pg slice[st + 6]?, laJult, laJult_eq => ⟨idx6, blen, pc9⟩, h6
  la_pg slice[st + 7]?, laMovI0, laMovI0_eq => vb0, h7
  la_pg slice[st + 8]?, laJmp, laJmp_eq => pc12, h8
  la_pg slice[st + 9]?, laShlI3, laShlI3_eq => ⟨t2, idx9⟩, h9
  la_pg slice[st + 10]?, laAddM64, laAddM64_eq => ⟨t2', a10, b10⟩, h10
  la_pg slice[st + 11]?, laLd8_64, laLd8_64_eq => ⟨vb11, t2'11⟩, h11
  la_pg slice[st + 12]?, laAddc64, laAddc64_eq => ⟨sSum, sCarry, argA, argB, cIn⟩, h12
  la_pg slice[st + 13]?, laShlI3, laShlI3_eq => ⟨t3, idx13⟩, h13
  la_pg slice[st + 14]?, laAddM64, laAddM64_eq => ⟨t3', a14, b14⟩, h14
  la_pg slice[st + 15]?, laSt8, laSt8_eq => ⟨sum15, t3'15⟩, h15
  la_pg slice[st + 16]?, laIncjlt, laIncjlt_eq => ⟨sIdx, sLim, backPc⟩, h16; intro hchk
  obtain ⟨sAbase, hmA, hchk⟩ := la_opt_bind hchk; obtain ⟨sBbase, hmB, hchk⟩ := la_opt_bind hchk
  obtain ⟨sObase, hmO, hchk⟩ := la_opt_bind hchk
  obtain ⟨hcond, hchkEq⟩ := la_ite_some hchk; rw [← hchkEq]; focus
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

set_option smartUnfolding false in
private theorem checkLimbAddUncondAt_contract {P : Prog} {fn : FnInfo} {slice : Array Instr}
    {liveIn : Array (Array Bool)} {st : Nat} {desc : LimbAddDesc}
    (hcode : ∀ k, k < slice.size → P.code[fn.entry.toNat + k]? = slice[k]?)
    (hchk : checkLimbAddUncondAt fn slice liveIn st = some desc) :
    LimbAddIterContract P fn liveIn desc := by
  unfold checkLimbAddUncondAt at hchk; obtain ⟨hpreF, hchk⟩ := la_ite_none hchk
  obtain ⟨hliveSzF, hchk⟩ := la_ite_none hchk
  have hst11 : st + 11 < slice.size := by
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not] at hpreF; omega
  have hExitSz : (liveIn.getD (st + 11) #[]).size = fn.numSlots.toNat := by
    simpa [bne_eq_false_iff_eq] using hliveSzF
  revert hchk; la_pg slice[st]?, laShlI3, laShlI3_eq => ⟨t1, idx0⟩, h0
  la_pg slice[st + 1]?, laAddM64, laAddM64_eq => ⟨t1', a1, b1⟩, h1
  la_pg slice[st + 2]?, laLd8_64, laLd8_64_eq => ⟨va, t1'2⟩, h2
  la_pg slice[st + 3]?, laShlI3, laShlI3_eq => ⟨t2, idx3⟩, h3
  la_pg slice[st + 4]?, laAddM64, laAddM64_eq => ⟨t2', a4, b4⟩, h4
  la_pg slice[st + 5]?, laLd8_64, laLd8_64_eq => ⟨vb, t2'5⟩, h5
  la_pg slice[st + 6]?, laAddc64, laAddc64_eq => ⟨sSum, sCarry, argA, argB, cIn⟩, h6
  la_pg slice[st + 7]?, laShlI3, laShlI3_eq => ⟨t3, idx7⟩, h7
  la_pg slice[st + 8]?, laAddM64, laAddM64_eq => ⟨t3', a8, b8⟩, h8
  la_pg slice[st + 9]?, laSt8, laSt8_eq => ⟨sum9, t3'9⟩, h9
  la_pg slice[st + 10]?, laIncjlt, laIncjlt_eq => ⟨sIdx, sLim, backPc⟩, h10; intro hchk
  obtain ⟨sAbase, hmA, hchk⟩ := la_opt_bind hchk; obtain ⟨sBbase, hmB, hchk⟩ := la_opt_bind hchk
  obtain ⟨sObase, hmO, hchk⟩ := la_opt_bind hchk
  obtain ⟨hcond, hchkEq⟩ := la_ite_some hchk; rw [← hchkEq]; focus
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

private theorem asLd8xU4?_spec {o : Option Instr} {d b i : Slot} {disp : UInt64}
    (h : asLd8xU4? o = some (d, b, i, disp)) : o = some (.ld8x d b i disp 0xffffffffffffffff) := by
  unfold asLd8xU4? at h; la_p0 o h; obtain ⟨hm, heq⟩ := la_ite_some h
  rw [beq_iff_eq.mp hm]; simp only [Prod.mk.injEq] at heq; rcases heq with ⟨rfl, rfl, rfl, rfl⟩; rfl
private theorem asSt8xU4?_spec {o : Option Instr} {v b i : Slot} {disp : UInt64}
    (h : asSt8xU4? o = some (v, b, i, disp)) : o = some (.st8x v b i disp) := by
  unfold asSt8xU4? at h; la_p0 o h
  have heq := Option.some.inj h; simp only [Prod.mk.injEq] at heq
  rcases heq with ⟨rfl, rfl, rfl, rfl⟩; rfl
private theorem asAddc64U4?_spec {o : Option Instr} {d0 d1 a b c : Slot}
    (h : asAddc64U4? o = some (d0, d1, a, b, c)) :
    o = some (.addc d0 d1 a b c 64 0xffffffffffffffff) := by
  unfold asAddc64U4? at h; la_p0 o h; obtain ⟨hnm, heq⟩ := la_ite_some h
  simp only [Bool.and_eq_true, beq_iff_eq, Prod.mk.injEq] at hnm heq
  rcases hnm with ⟨rfl, rfl⟩; rcases heq with ⟨rfl, rfl, rfl, rfl, rfl⟩; rfl
private theorem asAddI4U4?_spec {o : Option Instr} {d a : Slot}
    (h : asAddI4U4? o = some (d, a)) : o = some (.addI d a 4 0xffffffffffffffff) := by
  unfold asAddI4U4? at h; la_p0 o h; obtain ⟨him, heq⟩ := la_ite_some h
  simp only [Bool.and_eq_true, beq_iff_eq, Prod.mk.injEq] at him heq
  rcases him with ⟨rfl, rfl⟩; rcases heq with ⟨rfl, rfl⟩; rfl
private theorem asJultU4?_spec {o : Option Instr} {a b : Slot} {tgt : UInt32}
    (h : asJultU4? o = some (a, b, tgt)) : o = some (.jult a b tgt) := by
  unfold asJultU4? at h; la_p0 o h
  have heq := Option.some.inj h; simp only [Prod.mk.injEq] at heq
  rcases heq with ⟨rfl, rfl, rfl⟩; rfl

private theorem u64_ld8x_addr_eq (base idx : UInt64) (m : Nat)
    (hno : idx.toNat + m < 2 ^ 64) :
    base + (idx <<< 3) + UInt64.ofNat (8 * m) = limbAddAddr base (idx + UInt64.ofNat m) := by
  have hmLt : m < 2 ^ 64 := by omega
  have hsh : ∀ x : UInt64, (x <<< 3).toNat = (x.toNat * 8) % 2 ^ 64 := by
    intro x
    have hm3 : UInt64.toNat 3 % 64 = 3 := rfl
    rw [UInt64.toNat_shiftLeft, hm3, Nat.shiftLeft_eq]
  have hidxM : (idx + UInt64.ofNat m).toNat = idx.toNat + m := by
    rw [UInt64.toNat_add, UInt64.toNat_ofNat', Nat.mod_eq_of_lt hmLt, Nat.mod_eq_of_lt hno]
  apply UInt64.eq_of_toBitVec_eq
  apply BitVec.eq_of_toNat_eq
  change (base + (idx <<< 3) + UInt64.ofNat (8 * m)).toNat =
    (base + ((idx + UInt64.ofNat m) <<< 3)).toNat
  rw [UInt64.toNat_add, UInt64.toNat_add, UInt64.toNat_add, UInt64.toNat_ofNat',
    hsh, hsh, hidxM]
  have hrhs : (base.toNat + ((idx.toNat + m) * 8) % 2 ^ 64) % 2 ^ 64 =
      (base.toNat + (idx.toNat * 8 + 8 * m)) % 2 ^ 64 := by
    rw [Nat.add_mod base.toNat (((idx.toNat + m) * 8) % 2 ^ 64), Nat.mod_mod,
      ← Nat.add_mod, Nat.add_mul, Nat.mul_comm m 8]
  have hlhs : ((base.toNat + (idx.toNat * 8) % 2 ^ 64) % 2 ^ 64 + (8 * m) % 2 ^ 64) % 2 ^ 64 =
      (base.toNat + (idx.toNat * 8 + 8 * m)) % 2 ^ 64 := by
    have h1 : (base.toNat + (idx.toNat * 8) % 2 ^ 64) % 2 ^ 64 =
        (base.toNat + idx.toNat * 8) % 2 ^ 64 := by
      rw [Nat.add_mod base.toNat ((idx.toNat * 8) % 2 ^ 64), Nat.mod_mod, ← Nat.add_mod]
    rw [h1, Nat.add_mod ((base.toNat + idx.toNat * 8) % 2 ^ 64) ((8 * m) % 2 ^ 64),
      Nat.mod_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]
  exact hlhs.trans hrhs.symm

private structure U4InvAgree (desc : LimbAddDesc) (f f0 : List UInt64) : Prop where
  idx : AVM.frameGet f desc.sIdx = AVM.frameGet f0 desc.sIdx
  lim : AVM.frameGet f desc.sLim = AVM.frameGet f0 desc.sLim
  aBase : AVM.frameGet f desc.sAbase = AVM.frameGet f0 desc.sAbase
  bBase : AVM.frameGet f desc.sBbase = AVM.frameGet f0 desc.sBbase
  oBase : AVM.frameGet f desc.sObase = AVM.frameGet f0 desc.sObase

private theorem u4InvAgree_refl (desc : LimbAddDesc) (f : List UInt64) :
    U4InvAgree desc f f := ⟨rfl, rfl, rfl, rfl, rfl⟩

private theorem step_u4_one_limb {P : Prog} {fn : FnInfo} {slice : Array Instr}
    {exitLive : Array Bool} {desc : LimbAddDesc} {cIn : Slot} {off m : Nat}
    {step : LimbAddU4Step} {s : AVM.State} {f0 : List UInt64} {c : UInt64} {ns : Nat}
    (hcode : ∀ k, k < slice.size → P.code[fn.entry.toNat + k]? = slice[k]?)
    (hbd : off + 3 < slice.size)
    (hm : matchLimbAddU4Step? slice ns exitLive desc.sIdx desc.sLim desc.sAbase desc.sBbase
      desc.sObase desc.sCarry cIn off (UInt64.ofNat (8 * m)) = some step)
    (hAlen : desc.sAlen? = some desc.sLim) (hBlen : desc.sBlen? = none)
    (hlen : s.frame.length = ns)
    (hCarry : AVM.frameGet s.frame cIn = c)
    (hInv : U4InvAgree desc s.frame f0)
    (hno : (AVM.frameGet f0 desc.sIdx).toNat + m < 2 ^ 64)
    (hmLt : AVM.frameGet f0 desc.sIdx + UInt64.ofNat m < AVM.frameGet f0 desc.sLim)
    (hpc : s.pc = fn.entry.toNat + off) :
    match stepLimbAddMem64 desc f0 (AVM.frameGet f0 desc.sIdx + UInt64.ofNat m) c s.mem with
    | none => ∃ k, ∀ r, AVM.run P (k + 1 + r) s = .trap
    | some (cout, m') =>
      ∃ f',
        (∀ r, AVM.run P (4 + r) s =
          AVM.run P r { s with pc := fn.entry.toNat + (off + 4), frame := f', mem := m' }) ∧
        f'.length = ns ∧
        AVM.frameGet f' step.cOut = cout ∧
        U4InvAgree desc f' f0 ∧
        ∀ v, v < ns → v ≠ desc.sCarry.toNat → exitLive.getD v false = true →
          f'.getD v 0 = s.frame.getD v 0 := by
  unfold matchLimbAddU4Step? at hm
  rcases hmA : asLd8xU4? slice[off]? with _ | qA; · rw [hmA] at hm; cases hm
  rcases qA with ⟨va, aBase, idxA, dispA⟩; rw [hmA] at hm; dsimp only at hm
  rcases hmB : asLd8xU4? slice[off + 1]? with _ | qB; · rw [hmB] at hm; cases hm
  rcases qB with ⟨vb, bBase, idxB, dispB⟩; rw [hmB] at hm; dsimp only at hm
  rcases hmC : asAddc64U4? slice[off + 2]? with _ | qC; · rw [hmC] at hm; cases hm
  rcases qC with ⟨sSum, cOut, argA, argB, cInOp⟩; rw [hmC] at hm; dsimp only at hm
  rcases hmO : asSt8xU4? slice[off + 3]? with _ | qO; · rw [hmO] at hm; cases hm
  rcases qO with ⟨sumSt, oBase, idxO, dispO⟩; rw [hmO] at hm; dsimp only at hm
  split at hm; rotate_left; cases hm
  rename_i hcond
  simp only [Option.some.injEq] at hm; subst hm
  have h0 := asLd8xU4?_spec hmA; have h1 := asLd8xU4?_spec hmB
  have h2 := asAddc64U4?_spec hmC; have h3 := asSt8xU4?_spec hmO
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, bne_iff_ne, decide_eq_true_eq,
    List.all_cons, List.all_nil, Bool.and_true, slotNotIn, Bool.not_eq_true'] at hcond
  rcases hcond with ⟨⟨⟨hOps, hBds⟩, hDisj⟩, hDead⟩
  rcases hOps with
    ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨heA, heB⟩, heO⟩, hiA⟩, hiB⟩, hiO⟩, hdA⟩, hdB⟩, hdO⟩, hCin⟩, hSt⟩, hArg⟩
  subst aBase; subst bBase; subst oBase; subst idxA; subst idxB; subst idxO
  subst dispA; subst dispB; subst dispO; subst cInOp; subst sumSt
  rcases hBds with ⟨hvaLt, hvbLt, hSumLt, hcOutLt⟩
  rcases hDisj with ⟨⟨⟨⟨⟨⟨hvaI, hvaL, hvaA, hvaB, hvaO⟩, ⟨hvbI, hvbL, hvbA, hvbB, hvbO⟩,
      ⟨hSumI, hSumL, hSumA, hSumB, hSumO⟩, ⟨hcOutI, hcOutL, hcOutA, hcOutB, hcOutO⟩⟩,
    hvaCin⟩, hvbVa⟩, hvbCin⟩, hSumCout⟩
  rcases hDead with ⟨hvaD, hvbD, hSumD, hcOutD⟩
  let idxV := AVM.frameGet f0 desc.sIdx
  let aBaseV := AVM.frameGet f0 desc.sAbase; let bBaseV := AVM.frameGet f0 desc.sBbase
  let oBaseV := AVM.frameGet f0 desc.sObase; let idxM := idxV + UInt64.ofNat m
  unfold stepLimbAddMem64 readLimbAddMem64
  simp only [hAlen, hBlen, Option.map_some, Option.map_none, hmLt, ↓reduceIte]
  have hadrA := u64_ld8x_addr_eq aBaseV idxV m hno
  have hadrB := u64_ld8x_addr_eq bBaseV idxV m hno
  have hadrO := u64_ld8x_addr_eq oBaseV idxV m hno
  rcases hldA : AVM.memLoad s.mem 8 false (limbAddAddr aBaseV idxM) 0xffffffffffffffff with _ | av
  · refine ⟨0, fun r => ?_⟩
    rw [show 0 + 1 + r = 1 + r by omega, Nat.add_comm 1 r]; dsimp only [AVM.run]
    have htrap : AVM.step P s = .trap := by
      unfold AVM.step; rw [hpc, hcode off (by omega), h0]
      dsimp only [Instr.sem, AVM.dstep]; rw [hInv.aBase, hInv.idx, hadrA, hldA]
    rw [htrap]
  let f1 := AVM.frameSet s.frame va av
  let s1 : AVM.State := { s with pc := fn.entry.toNat + (off + 1), frame := f1 }
  have hs0 : AVM.step P s = .next s1 := by
    unfold AVM.step; rw [hpc, hcode off (by omega), h0]; dsimp only [Instr.sem, AVM.dstep]
    rw [hInv.aBase, hInv.idx, hadrA, hldA]; simp [f1, s1, hpc, Nat.add_assoc]
  have hf1B : AVM.frameGet f1 desc.sBbase = bBaseV := by
    rw [frameGet_set_ne _ hvaB]; exact hInv.bBase
  have hf1I : AVM.frameGet f1 desc.sIdx = idxV := by
    rw [frameGet_set_ne _ hvaI]; exact hInv.idx
  rcases hldB : AVM.memLoad s.mem 8 false (limbAddAddr bBaseV idxM) 0xffffffffffffffff with _ | bv
  · refine ⟨1, fun r => ?_⟩
    rw [show 1 + 1 + r = 1 + (1 + r) by omega, Nat.add_comm 1 (1 + r)]
    dsimp only [AVM.run]; rw [hs0, Nat.add_comm 1 r]; dsimp only [AVM.run]
    have htrap : AVM.step P s1 = .trap := by
      unfold AVM.step; dsimp only [s1]; rw [hcode (off + 1) (by omega), h1]
      dsimp only [Instr.sem, AVM.dstep]; rw [hf1B, hf1I, hadrB, hldB]
    rw [htrap]
  let f2 := AVM.frameSet f1 vb bv
  let s2 : AVM.State := { s with pc := fn.entry.toNat + (off + 2), frame := f2 }
  have hs1 : AVM.step P s1 = .next s2 := by
    unfold AVM.step; dsimp only [s1]; rw [hcode (off + 1) (by omega), h1]
    dsimp only [Instr.sem, AVM.dstep]; rw [hf1B, hf1I, hadrB, hldB,
      show fn.entry.toNat + (off + 1) + 1 = fn.entry.toNat + (off + 2) by omega]
  have hf2Va : AVM.frameGet f2 va = av := by
    rw [frameGet_set_ne _ hvbVa.symm, frameGet_frameSet_self _ (by rw [hlen]; exact hvaLt)]
  have hf2Vb : AVM.frameGet f2 vb = bv :=
    frameGet_frameSet_self _ (by simp [f1, AVM.frameSet, hlen, hvbLt])
  have hf2Cin : AVM.frameGet f2 cIn = c := by
    rw [frameGet_set_ne _ hvbCin.symm, frameGet_set_ne _ hvaCin.symm]; exact hCarry
  have hev : evalAddc 64 0xffffffffffffffff (AVM.frameGet f2 argA)
      (AVM.frameGet f2 argB) (AVM.frameGet f2 cIn) = limbAddStep av bv c := by
    rw [hf2Cin]; rcases hArg with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [hf2Va, hf2Vb, ← limbAddStep_eq_evalAddc]
    · rw [hf2Vb, hf2Va, addc_comm_args]
  let sumV := (limbAddStep av bv c).1; let coutV := (limbAddStep av bv c).2
  let f3 := AVM.frameSet (AVM.frameSet f2 sSum sumV) cOut coutV
  let s3 : AVM.State := { s with pc := fn.entry.toNat + (off + 3), frame := f3 }
  have hs2 : AVM.step P s2 = .next s3 := by
    unfold AVM.step; dsimp only [s2]; rw [hcode (off + 2) (by omega), h2]
    dsimp only [Instr.sem, AVM.dstep]; rw [hev]
    simp [sumV, coutV, f3, s3,
      show fn.entry.toNat + (off + 2) + 1 = fn.entry.toNat + (off + 3) by omega]
  have hpresF3 : ∀ u, u ≠ va.toNat → u ≠ vb.toNat → u ≠ sSum.toNat → u ≠ cOut.toNat →
      f3.getD u 0 = s.frame.getD u 0 := fun u h1u h2u h3u h4u => by
    simp only [f3, f2, f1]; rw [frameSet_getD_ne _ _ _ h4u, frameSet_getD_ne _ _ _ h3u,
      frameSet_getD_ne _ _ _ h2u, frameSet_getD_ne _ _ _ h1u]
  have hf3Inv : U4InvAgree desc f3 f0 :=
    ⟨(hpresF3 _ (slot_toNat_ne_of_ne hvaI) (slot_toNat_ne_of_ne hvbI)
        (slot_toNat_ne_of_ne hSumI) (slot_toNat_ne_of_ne hcOutI)).trans hInv.idx,
     (hpresF3 _ (slot_toNat_ne_of_ne hvaL) (slot_toNat_ne_of_ne hvbL)
        (slot_toNat_ne_of_ne hSumL) (slot_toNat_ne_of_ne hcOutL)).trans hInv.lim,
     (hpresF3 _ (slot_toNat_ne_of_ne hvaA) (slot_toNat_ne_of_ne hvbA)
        (slot_toNat_ne_of_ne hSumA) (slot_toNat_ne_of_ne hcOutA)).trans hInv.aBase,
     (hpresF3 _ (slot_toNat_ne_of_ne hvaB) (slot_toNat_ne_of_ne hvbB)
        (slot_toNat_ne_of_ne hSumB) (slot_toNat_ne_of_ne hcOutB)).trans hInv.bBase,
     (hpresF3 _ (slot_toNat_ne_of_ne hvaO) (slot_toNat_ne_of_ne hvbO)
        (slot_toNat_ne_of_ne hSumO) (slot_toNat_ne_of_ne hcOutO)).trans hInv.oBase⟩
  have hf3Sum : AVM.frameGet f3 sSum = sumV := by
    rw [frameGet_set_ne _ hSumCout,
      frameGet_frameSet_self _ (by simp [f2, f1, AVM.frameSet, hlen, hSumLt])]
  cases hms : AVM.memStore s.mem 8 (limbAddAddr oBaseV idxM) sumV with
  | none =>
    have hms' : AVM.memStore s.mem 8 (limbAddAddr oBaseV idxM) sumV = none := hms
    dsimp only [oBaseV, idxM, idxV, sumV] at hms; simp only [hms]
    refine ⟨3, fun r => ?_⟩
    rw [show 3 + 1 + r = 1 + (1 + (1 + (1 + r))) by omega, Nat.add_comm 1 (1 + (1 + (1 + r)))]
    dsimp only [AVM.run]; rw [hs0, Nat.add_comm 1 (1 + (1 + r))]
    dsimp only [AVM.run]; rw [hs1, Nat.add_comm 1 (1 + r)]
    dsimp only [AVM.run]; rw [hs2, Nat.add_comm 1 r]; dsimp only [AVM.run]
    have htrap : AVM.step P s3 = .trap := by
      unfold AVM.step; dsimp only [s3]; rw [hcode (off + 3) hbd, h3]
      dsimp only [Instr.sem, AVM.dstep]; rw [hf3Sum, hf3Inv.oBase, hf3Inv.idx, hadrO, hms']
    rw [htrap]
  | some m' =>
    have hms' : AVM.memStore s.mem 8 (limbAddAddr oBaseV idxM) sumV = some m' := hms
    dsimp only [oBaseV, idxM, idxV, sumV] at hms; simp only [hms]
    let s4 : AVM.State := { s with pc := fn.entry.toNat + (off + 4), frame := f3, mem := m' }
    have hs3 : AVM.step P s3 = .next s4 := by
      unfold AVM.step; dsimp only [s3]; rw [hcode (off + 3) hbd, h3]
      dsimp only [Instr.sem, AVM.dstep]
      rw [hf3Sum, hf3Inv.oBase, hf3Inv.idx, hadrO, hms',
        show fn.entry.toNat + (off + 3) + 1 = fn.entry.toNat + (off + 4) by omega]
    refine ⟨f3, fun r => ?_, by simp [f3, f2, f1, AVM.frameSet, hlen],
      frameGet_frameSet_self _ (by simp [f2, f1, AVM.frameSet, hlen, hcOutLt]),
      hf3Inv, fun v _ hvC hvLive => ?_⟩
    · rw [show 4 + r = 1 + (1 + (1 + (1 + r))) by omega, Nat.add_comm 1 (1 + (1 + (1 + r)))]
      dsimp only [AVM.run]; rw [hs0, Nat.add_comm 1 (1 + (1 + r))]
      dsimp only [AVM.run]; rw [hs1, Nat.add_comm 1 (1 + r)]
      dsimp only [AVM.run]; rw [hs2, Nat.add_comm 1 r]; dsimp only [AVM.run]; rw [hs3]
    · have neOf : ∀ t : Slot, t = desc.sCarry ∨ exitLive.getD t.toNat false = false →
          v ≠ t.toNat := fun t ht heq => by
        rcases ht with rfl | hd; · exact hvC heq
        · rw [heq, hd] at hvLive; cases hvLive
      exact hpresF3 v (neOf va hvaD) (neOf vb hvbD) (neOf sSum hSumD) (neOf cOut hcOutD)

private theorem u4_loop_mem64_step4 {desc : LimbAddDesc} {f : List UInt64} {lim i c : UInt64}
    {m : Mem 64} {n : Nat} (h4 : i.toNat + 4 ≤ lim.toNat) :
    limbAddLoopMem64 desc f lim (4 + n) i c m =
      match stepLimbAddMem64 desc f (i + UInt64.ofNat 0) c m with
      | none => none
      | some (c1, m1) =>
        match stepLimbAddMem64 desc f (i + UInt64.ofNat 1) c1 m1 with
        | none => none
        | some (c2, m2) =>
          match stepLimbAddMem64 desc f (i + UInt64.ofNat 2) c2 m2 with
          | none => none
          | some (c3, m3) =>
            match stepLimbAddMem64 desc f (i + UInt64.ofNat 3) c3 m3 with
            | none => none
            | some (c4, m4) => limbAddLoopMem64 desc f lim n (i + 4) c4 m4 := by
  have hlim64 := lim.toNat_lt
  have hadd : ∀ k : Nat, k ≤ 4 → (i + UInt64.ofNat k).toNat = i.toNat + k := fun k hk => by
    rw [UInt64.toNat_add, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)]
  have hadd1 : (i + 1).toNat = i.toNat + 1 := hadd 1 (by omega)
  have haddK : ∀ k : Nat, k ≤ 3 → i + UInt64.ofNat k + 1 = i + UInt64.ofNat (k + 1) :=
    fun k hk => UInt64.eq_of_toBitVec_eq <| BitVec.eq_of_toNat_eq <| by
      change (i + UInt64.ofNat k + 1).toNat = (i + UInt64.ofNat (k + 1)).toNat
      rw [hadd (k + 1) (by omega), UInt64.toNat_add, hadd k (by omega),
        show (1 : UInt64).toNat = 1 from rfl, Nat.mod_eq_of_lt (by omega)]
      omega
  have hltK : ∀ k : Nat, k ≤ 3 → i + UInt64.ofNat k < lim := fun k hk =>
    show (i + UInt64.ofNat k).toNat < lim.toNat by rw [hadd k (by omega)]; omega
  have he2 : i + 1 + 1 = i + UInt64.ofNat 2 := haddK 1 (by omega)
  have he3 : i + 1 + 1 + 1 = i + UInt64.ofNat 3 := by rw [he2]; exact haddK 2 (by omega)
  have he4 : i + 1 + 1 + 1 + 1 = i + 4 := by rw [he3]; exact haddK 3 (by omega)
  rw [Nat.add_comm 4 n]; dsimp only [limbAddLoopMem64]
  rw [he4, he3, he2, show i + 1 = i + UInt64.ofNat 1 from rfl,
    show UInt64.ofNat 0 = 0 from rfl, UInt64.add_zero]
  have hlt0 : i < lim := show i.toNat < lim.toNat by omega
  simp only [hlt0, hltK 1 (by omega), hltK 2 (by omega), hltK 3 (by omega), ↓reduceIte]
  rcases stepLimbAddMem64 desc f i c m with _ | ⟨c1, m1⟩; · rfl
  dsimp only; rcases stepLimbAddMem64 desc f (i + UInt64.ofNat 1) c1 m1 with _ | ⟨c2, m2⟩; · rfl
  dsimp only; rcases stepLimbAddMem64 desc f (i + UInt64.ofNat 2) c2 m2 with _ | ⟨c3, m3⟩; · rfl
  dsimp only; rcases stepLimbAddMem64 desc f (i + UInt64.ofNat 3) c3 m3 with _ | ⟨c4, m4⟩ <;> rfl

private theorem u4_loop_mem64_split4 {desc : LimbAddDesc} {f : List UInt64} {lim i c : UInt64}
    {m : Mem 64} {n : Nat} (h4 : i.toNat + 4 ≤ lim.toNat) :
    limbAddLoopMem64 desc f lim (4 + n) i c m =
      match limbAddLoopMem64 desc f lim 4 i c m with
      | none => none
      | some (c4, m4) => limbAddLoopMem64 desc f lim n (i + 4) c4 m4 := by
  rw [u4_loop_mem64_step4 (n := n) h4, show (4 : Nat) = 4 + 0 from rfl,
    u4_loop_mem64_step4 (n := 0) h4]
  rcases stepLimbAddMem64 desc f (i + UInt64.ofNat 0) c m with _ | ⟨c1, m1⟩; · rfl
  dsimp only; rcases stepLimbAddMem64 desc f (i + UInt64.ofNat 1) c1 m1 with _ | ⟨c2, m2⟩; · rfl
  dsimp only; rcases stepLimbAddMem64 desc f (i + UInt64.ofNat 2) c2 m2 with _ | ⟨c3, m3⟩; · rfl
  dsimp only; rcases stepLimbAddMem64 desc f (i + UInt64.ofNat 3) c3 m3 with _ | ⟨c4, m4⟩; · rfl
  simp only [limbAddLoopMem64]

private structure LimbAddU4IterContract (P : Prog) (fn : FnInfo) (liveIn : Array (Array Bool))
    (desc : LimbAddDesc) : Prop where
  sIdxNeCarry : desc.sIdx ≠ desc.sCarry
  sIdxLt : desc.sIdx.toNat < fn.numSlots.toNat
  sCarryLt : desc.sCarry.toNat < fn.numSlots.toNat
  exitLiveSz : (liveIn.getD desc.exitOff #[]).size = fn.numSlots.toNat
  sAlenEq : desc.sAlen? = some desc.sLim
  sBlenEq : desc.sBlen? = none
  iter4 : ∀ (s : AVM.State),
    s.pc = fn.entry.toNat + desc.headerOff →
    s.frame.length = fn.numSlots.toNat →
    (AVM.frameGet s.frame desc.sIdx).toNat + 4 ≤ (AVM.frameGet s.frame desc.sLim).toNat →
    match limbAddLoopMem64 desc s.frame (AVM.frameGet s.frame desc.sLim) 4
        (AVM.frameGet s.frame desc.sIdx) (AVM.frameGet s.frame desc.sCarry) s.mem with
    | none => ∃ k, ∀ r, AVM.run P (k + 1 + r) s = .trap
    | some (c4, m4) =>
      ∃ s1,
        (∀ r, AVM.run P (18 + r) s = AVM.run P r s1) ∧
        s1.pc = fn.entry.toNat +
          (if AVM.frameGet s.frame desc.sIdx + 4 < AVM.frameGet s.frame desc.sLim
           then desc.headerOff else desc.exitOff) ∧
        s1.mem = m4 ∧ s1.stk = s.stk ∧ s1.retCount = s.retCount ∧
        s1.frame.length = fn.numSlots.toNat ∧
        AVM.frameGet s1.frame desc.sIdx = AVM.frameGet s.frame desc.sIdx + 4 ∧
        AVM.frameGet s1.frame desc.sCarry = c4 ∧
        AVM.frameGet s1.frame desc.sLim = AVM.frameGet s.frame desc.sLim ∧
        AVM.frameGet s1.frame desc.sAbase = AVM.frameGet s.frame desc.sAbase ∧
        AVM.frameGet s1.frame desc.sBbase = AVM.frameGet s.frame desc.sBbase ∧
        AVM.frameGet s1.frame desc.sObase = AVM.frameGet s.frame desc.sObase ∧
        (∀ v, v < fn.numSlots.toNat → v ≠ desc.sIdx.toNat → v ≠ desc.sCarry.toNat →
          (liveIn.getD desc.exitOff #[]).getD v false = true →
          s1.frame.getD v 0 = s.frame.getD v 0)

private theorem checkLimbAddUnroll4At_contract {P : Prog} {fn : FnInfo} {slice : Array Instr}
    {liveIn : Array (Array Bool)} {st : Nat} {desc : LimbAddDesc}
    (hcode : ∀ k, k < slice.size → P.code[fn.entry.toNat + k]? = slice[k]?)
    (hchk : checkLimbAddUnroll4At fn slice liveIn st = some desc) :
    LimbAddU4IterContract P fn liveIn desc := by
  unfold checkLimbAddUnroll4At at hchk; dsimp only at hchk
  by_cases hpre : (fn.numSlots.toNat == 0 || 65536 < fn.numSlots.toNat ||
      liveIn.size != slice.size || st + 18 ≥ slice.size) = true
  · simp [hpre] at hchk
  have hpreF := Bool.eq_false_iff.mpr hpre
  simp only [hpreF, Bool.false_eq_true, ↓reduceIte] at hchk
  by_cases hliveSz : ((liveIn.getD (st + 18) #[]).size != fn.numSlots.toNat) = true
  · rw [hliveSz] at hchk; simp at hchk
  have hliveSzF := Bool.eq_false_iff.mpr hliveSz
  rw [hliveSzF] at hchk; simp only [Bool.false_eq_true, ↓reduceIte] at hchk
  have hst18 : st + 18 < slice.size := by
    simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, not_or] at hpre; omega
  have hExitSz : (liveIn.getD (st + 18) #[]).size = fn.numSlots.toNat := by
    simpa [bne_iff_ne] using hliveSz
  rcases hh0 : asLd8xU4? slice[st]? with _ | p0; · rw [hh0] at hchk; cases hchk
  rcases p0 with ⟨_, sAbase, sIdx, _⟩; rw [hh0] at hchk; dsimp only at hchk
  rcases hh1 : asLd8xU4? slice[st + 1]? with _ | p1; · rw [hh1] at hchk; cases hchk
  rcases p1 with ⟨_, sBbase, _, _⟩; rw [hh1] at hchk; dsimp only at hchk
  rcases hh2 : asAddc64U4? slice[st + 2]? with _ | p2; · rw [hh2] at hchk; cases hchk
  rcases p2 with ⟨_, _, _, _, sCarry⟩; rw [hh2] at hchk; dsimp only at hchk
  rcases hh3 : asSt8xU4? slice[st + 3]? with _ | p3; · rw [hh3] at hchk; cases hchk
  rcases p3 with ⟨_, sObase, _, _⟩; rw [hh3] at hchk; dsimp only at hchk
  rcases hh16 : asAddI4U4? slice[st + 16]? with _ | p16; · rw [hh16] at hchk; cases hchk
  rcases p16 with ⟨idxAddDst, idxAddSrc⟩; rw [hh16] at hchk; dsimp only at hchk
  rcases hh17 : asJultU4? slice[st + 17]? with _ | p17; · rw [hh17] at hchk; cases hchk
  rcases p17 with ⟨idxCmp, sLim, backPc⟩; rw [hh17] at hchk; dsimp only at hchk
  have h16 := asAddI4U4?_spec hh16; have h17 := asJultU4?_spec hh17
  split at hchk; · cases hchk
  rename_i hhdrNeg
  have hhdr : (idxAddDst == sIdx && idxAddSrc == sIdx && idxCmp == sIdx &&
      backPc.toNat == fn.entry.toNat + st && sIdx != sCarry &&
      slotNotIn sIdx [sLim, sAbase, sBbase, sObase] &&
      slotNotIn sCarry [sIdx, sLim, sAbase, sBbase, sObase] &&
      decide (sCarry.toNat < fn.numSlots.toNat) &&
      [sIdx, sLim, sAbase, sBbase, sObase].all (·.toNat < fn.numSlots.toNat)) = true := by
    simpa [Bool.not_eq_true'] using hhdrNeg
  simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, decide_eq_true_eq,
    List.all_cons, List.all_nil, Bool.and_true, slotNotIn] at hhdr
  rcases hhdr with ⟨⟨⟨⟨⟨⟨⟨⟨hd1, hd2⟩, hd3⟩, hbackPc⟩, hIC⟩,
    hILim, hIAb, hIBb, hIOb⟩, _, _, _, _, _⟩, hCarryLt⟩, hIdxLt, _, _, _, _⟩
  subst idxAddDst; subst idxAddSrc; subst idxCmp
  let exRow := liveIn.getD (st + 18) #[]
  rcases hm0 : matchLimbAddU4Step? slice fn.numSlots.toNat exRow
      sIdx sLim sAbase sBbase sObase sCarry sCarry st 0 with _ | l0
  · rw [hm0] at hchk; cases hchk
  rw [hm0] at hchk; dsimp only at hchk
  rcases hm1 : matchLimbAddU4Step? slice fn.numSlots.toNat exRow
      sIdx sLim sAbase sBbase sObase sCarry l0.cOut (st + 4) 8 with _ | l1
  · rw [hm1] at hchk; cases hchk
  rw [hm1] at hchk; dsimp only at hchk
  rcases hm2 : matchLimbAddU4Step? slice fn.numSlots.toNat exRow
      sIdx sLim sAbase sBbase sObase sCarry l1.cOut (st + 8) 16 with _ | l2
  · rw [hm2] at hchk; cases hchk
  rw [hm2] at hchk; dsimp only at hchk
  rcases hm3 : matchLimbAddU4Step? slice fn.numSlots.toNat exRow
      sIdx sLim sAbase sBbase sObase sCarry l2.cOut (st + 12) 24 with _ | l3
  · rw [hm3] at hchk; cases hchk
  rw [hm3] at hchk; dsimp only at hchk
  split at hchk; rotate_left; cases hchk
  rename_i hc3Eq; simp only [beq_iff_eq] at hc3Eq
  simp only [Option.some.injEq] at hchk; rw [← hchk]
  let d : LimbAddDesc :=
    { sIdx := sIdx, sLim := sLim, sAbase := sAbase, sAlen? := some sLim,
      sBbase := sBbase, sBlen? := none, sObase := sObase, sCarry := sCarry,
      headerOff := st, exitOff := st + 18 }
  change LimbAddU4IterContract P fn liveIn d
  refine ⟨hIC, hIdxLt, hCarryLt, hExitSz, rfl, rfl, fun s hpc hlen h4 => ?_⟩
  dsimp only [d] at hpc h4 ⊢
  have hlim64 := (AVM.frameGet s.frame sLim).toNat_lt
  have haddK : ∀ k : Nat, k ≤ 4 →
      (AVM.frameGet s.frame sIdx + UInt64.ofNat k).toNat =
        (AVM.frameGet s.frame sIdx).toNat + k := fun k hk => by
    rw [UInt64.toNat_add, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)]
  have hmLt : ∀ k : Nat, k ≤ 3 →
      AVM.frameGet s.frame sIdx + UInt64.ofNat k < AVM.frameGet s.frame sLim := fun k hk =>
    show (AVM.frameGet s.frame sIdx + UInt64.ofNat k).toNat <
      (AVM.frameGet s.frame sLim).toNat by rw [haddK k (by omega)]; omega
  have hnoK : ∀ m : Nat, m ≤ 3 → (AVM.frameGet s.frame d.sIdx).toNat + m < 2 ^ 64 :=
    fun m hm => by dsimp only [d]; omega
  have hdIdx : d.sIdx = sIdx := rfl
  rw [show (4 : Nat) = 4 + 0 from rfl, u4_loop_mem64_step4 (desc := d) (n := 0) h4]
  have hst0 := step_u4_one_limb (desc := d) (m := 0) (f0 := s.frame)
    hcode (by omega) hm0 rfl rfl hlen rfl (u4InvAgree_refl d _)
    (hnoK 0 (by omega)) (hmLt 0 (by omega)) hpc
  rw [hdIdx] at hst0
  rcases hS0 : stepLimbAddMem64 d s.frame (AVM.frameGet s.frame sIdx + UInt64.ofNat 0)
      (AVM.frameGet s.frame sCarry) s.mem with _ | q1
  · simp only [hS0] at hst0 ⊢; exact hst0
  rcases q1 with ⟨c1, m1⟩; simp only [hS0] at hst0 ⊢
  obtain ⟨f1, hrun1, hlen1, hc1, hinv1, hpres1⟩ := hst0
  let sA : AVM.State := { s with pc := fn.entry.toNat + (st + 4), frame := f1, mem := m1 }
  have hst1 := step_u4_one_limb (desc := d) (m := 1) (f0 := s.frame)
    (s := sA) hcode (by omega) hm1 rfl rfl hlen1 hc1 hinv1
    (hnoK 1 (by omega)) (hmLt 1 (by omega)) rfl
  dsimp only [sA] at hst1; rw [hdIdx] at hst1
  rcases hS1 : stepLimbAddMem64 d s.frame
      (AVM.frameGet s.frame sIdx + UInt64.ofNat 1) c1 m1 with _ | q2
  · simp only [hS1] at hst1 ⊢; obtain ⟨kt, hkt⟩ := hst1
    refine ⟨4 + kt, fun r => ?_⟩
    rw [show 4 + kt + 1 + r = 4 + (kt + 1 + r) by omega, hrun1]; exact hkt r
  rcases q2 with ⟨c2, m2⟩; simp only [hS1] at hst1 ⊢
  obtain ⟨f2, hrun2, hlen2, hc2, hinv2, hpres2⟩ := hst1
  let sB : AVM.State := { s with pc := fn.entry.toNat + (st + 8), frame := f2, mem := m2 }
  have hst2 := step_u4_one_limb (desc := d) (m := 2) (f0 := s.frame)
    (s := sB) hcode (by omega) hm2 rfl rfl hlen2 hc2 hinv2
    (hnoK 2 (by omega)) (hmLt 2 (by omega)) rfl
  dsimp only [sB] at hst2; rw [hdIdx] at hst2
  rcases hS2 : stepLimbAddMem64 d s.frame
      (AVM.frameGet s.frame sIdx + UInt64.ofNat 2) c2 m2 with _ | q3
  · simp only [hS2] at hst2 ⊢; obtain ⟨kt, hkt⟩ := hst2
    refine ⟨8 + kt, fun r => ?_⟩
    rw [show 8 + kt + 1 + r = 4 + (4 + (kt + 1 + r)) by omega, hrun1]
    simpa [sA, show st + 4 + 4 = st + 8 by omega] using (hrun2 (kt + 1 + r)).trans (hkt r)
  rcases q3 with ⟨c3, m3⟩; simp only [hS2] at hst2 ⊢
  obtain ⟨f3, hrun3, hlen3, hc3, hinv3, hpres3⟩ := hst2
  let sC : AVM.State := { s with pc := fn.entry.toNat + (st + 12), frame := f3, mem := m3 }
  have hst3 := step_u4_one_limb (desc := d) (m := 3) (f0 := s.frame)
    (s := sC) hcode (by omega) hm3 rfl rfl hlen3 hc3 hinv3
    (hnoK 3 (by omega)) (hmLt 3 (by omega)) rfl
  dsimp only [sC] at hst3; rw [hdIdx] at hst3
  rcases hS3 : stepLimbAddMem64 d s.frame
      (AVM.frameGet s.frame sIdx + UInt64.ofNat 3) c3 m3 with _ | q4
  · simp only [hS3] at hst3 ⊢; obtain ⟨kt, hkt⟩ := hst3
    refine ⟨12 + kt, fun r => ?_⟩
    rw [show 12 + kt + 1 + r = 4 + (4 + (4 + (kt + 1 + r))) by omega, hrun1]
    simpa [sA, sB, show st + 4 + 4 = st + 8 by omega, show st + 8 + 4 = st + 12 by omega] using
      (hrun2 (4 + (kt + 1 + r))).trans ((hrun3 (kt + 1 + r)).trans (hkt r))
  rcases q4 with ⟨c4, m4⟩; simp only [hS3, limbAddLoopMem64] at hst3 ⊢
  obtain ⟨f4, hrun4, hlen4, hc4, hinv4, hpres4⟩ := hst3
  rw [hc3Eq] at hc4
  let sD : AVM.State := { s with pc := fn.entry.toNat + (st + 16), frame := f4, mem := m4 }
  let f5 := AVM.frameSet f4 sIdx (AVM.frameGet s.frame sIdx + 4)
  let sE : AVM.State := { s with pc := fn.entry.toNat + (st + 17), frame := f5, mem := m4 }
  have hsD : AVM.step P sD = .next sE := by
    unfold AVM.step; dsimp only [sD]; rw [hcode (st + 16) (by omega), h16]
    dsimp only [Instr.sem, AVM.dstep]
    rw [hinv4.idx, u64_and_allOnes_eq,
      show fn.entry.toNat + (st + 16) + 1 = fn.entry.toNat + (st + 17) by omega]
  let sF : AVM.State :=
    { s with
      pc := fn.entry.toNat +
        (if AVM.frameGet s.frame sIdx + 4 < AVM.frameGet s.frame sLim then st else st + 18)
      frame := f5, mem := m4 }
  have hf5Idx : AVM.frameGet f5 sIdx = AVM.frameGet s.frame sIdx + 4 :=
    frameGet_frameSet_self _ (by rw [hlen4]; exact hIdxLt)
  have hf5Lim : AVM.frameGet f5 sLim = AVM.frameGet s.frame sLim := by
    rw [frameGet_set_ne _ hILim]; exact hinv4.lim
  have hsE : AVM.step P sE = .next sF := by
    unfold AVM.step; dsimp only [sE]; rw [hcode (st + 17) (by omega), h17]
    dsimp only [Instr.sem, AVM.dstep]; rw [hf5Idx, hf5Lim]
    by_cases hlt4 : AVM.frameGet s.frame sIdx + 4 < AVM.frameGet s.frame sLim
    · simp [hlt4, sF, hbackPc]
    · simp [hlt4, sF, show fn.entry.toNat + (st + 17) + 1 = fn.entry.toNat + (st + 18) by omega]
  have hrunAll : ∀ r, AVM.run P (18 + r) s = AVM.run P r sF := fun r => by
    rw [show 18 + r = 4 + (4 + (4 + (4 + (1 + (1 + r))))) by omega, hrun1]
    have hrTail : AVM.run P (1 + (1 + r)) sD = AVM.run P r sF := by
      rw [Nat.add_comm 1 (1 + r)]; dsimp only [AVM.run]
      rw [hsD, Nat.add_comm 1 r]; dsimp only [AVM.run]; rw [hsE]
    simpa [sA, sB, sC, sD, show st + 4 + 4 = st + 8 by omega,
      show st + 8 + 4 = st + 12 by omega, show st + 12 + 4 = st + 16 by omega] using
      (hrun2 (4 + (4 + (1 + (1 + r))))).trans
        ((hrun3 (4 + (1 + (1 + r)))).trans ((hrun4 (1 + (1 + r))).trans hrTail))
  refine ⟨sF, hrunAll, rfl, rfl, rfl, rfl,
    by simp [sF, f5, AVM.frameSet, hlen4], hf5Idx,
    by dsimp only [sF]; rw [frameGet_set_ne _ hIC.symm]; exact hc4, hf5Lim,
    by dsimp only [sF]; rw [frameGet_set_ne _ hIAb]; exact hinv4.aBase,
    by dsimp only [sF]; rw [frameGet_set_ne _ hIBb]; exact hinv4.bBase,
    by dsimp only [sF]; rw [frameGet_set_ne _ hIOb]; exact hinv4.oBase,
    fun v hvLt hvI hvC hvLive => ?_⟩
  dsimp only [sF]; rw [frameSet_getD_ne _ _ _ hvI]
  exact (hpres4 v hvLt hvC hvLive).trans ((hpres3 v hvLt hvC hvLive).trans
    ((hpres2 v hvLt hvC hvLive).trans (hpres1 v hvLt hvC hvLive)))

private theorem u4_blocks_equiv {P : Prog} {fn : FnInfo} {liveIn : Array (Array Bool)}
    {desc : LimbAddDesc} (hc : LimbAddU4IterContract P fn liveIn desc) :
    ∀ q s, s.pc = fn.entry.toNat + desc.headerOff → s.frame.length = fn.numSlots.toNat →
      (AVM.frameGet s.frame desc.sIdx).toNat < (AVM.frameGet s.frame desc.sLim).toNat →
      (AVM.frameGet s.frame desc.sLim).toNat -
        (AVM.frameGet s.frame desc.sIdx).toNat = 4 * (q + 1) →
      match limbAddLoopMem64 desc s.frame (AVM.frameGet s.frame desc.sLim) (4 * (q + 1))
          (AVM.frameGet s.frame desc.sIdx) (AVM.frameGet s.frame desc.sCarry) s.mem with
      | none => ∃ k, ∀ r, AVM.run P (k + 1 + r) s = .trap
      | some (c', m') =>
        ∃ k s', 0 < k ∧ (∀ r, AVM.run P (k + r) s = AVM.run P r s') ∧
          s'.pc = fn.entry.toNat + desc.exitOff ∧
          s'.mem = m' ∧ s'.stk = s.stk ∧ s'.retCount = s.retCount ∧
          FrameAgree fn.numSlots.toNat (liveIn.getD desc.exitOff #[])
            (AVM.frameSet (AVM.frameSet s.frame desc.sIdx (AVM.frameGet s.frame desc.sLim))
              desc.sCarry c') s'.frame := by
  intro q; induction q with
  | zero =>
    intro s hpc hlen hlt hdiff
    have h4 : (AVM.frameGet s.frame desc.sIdx).toNat + 4 ≤
        (AVM.frameGet s.frame desc.sLim).toNat := by omega
    have hlim64 := (AVM.frameGet s.frame desc.sLim).toNat_lt
    have hinc4 : (AVM.frameGet s.frame desc.sIdx + 4).toNat =
        (AVM.frameGet s.frame desc.sIdx).toNat + 4 := by
      rw [UInt64.toNat_add, show (4 : UInt64).toNat = 4 from rfl, Nat.mod_eq_of_lt (by omega)]
    have h1 := hc.iter4 s hpc hlen h4; rw [show 4 * (0 + 1) = 4 from rfl]
    rcases hloop : limbAddLoopMem64 desc s.frame (AVM.frameGet s.frame desc.sLim) 4
        (AVM.frameGet s.frame desc.sIdx) (AVM.frameGet s.frame desc.sCarry) s.mem with _ | p4
    · simp only [hloop] at h1 ⊢; exact h1
    rcases p4 with ⟨c4, m4⟩; simp only [hloop] at h1 ⊢
    obtain ⟨s1, hrun1, hpc1, hmem1, hstk1, hrc1, hlen1, hIdx1, hCarry1, _, _, _, _, hLive1⟩ := h1
    have hnot : ¬ (AVM.frameGet s.frame desc.sIdx + 4 < AVM.frameGet s.frame desc.sLim) := by
      intro h
      have : (AVM.frameGet s.frame desc.sIdx + 4).toNat <
        (AVM.frameGet s.frame desc.sLim).toNat := h
      omega
    have heqLim : AVM.frameGet s.frame desc.sIdx + 4 = AVM.frameGet s.frame desc.sLim :=
      UInt64.eq_of_toBitVec_eq <| BitVec.eq_of_toNat_eq <|
        show (AVM.frameGet s.frame desc.sIdx + 4).toNat =
          (AVM.frameGet s.frame desc.sLim).toNat by omega
    simp only [hnot, ↓reduceIte] at hpc1
    refine ⟨18, s1, by omega, hrun1, hpc1, hmem1, hstk1, hrc1,
      by simp [AVM.frameSet, hlen], hlen1, hc.exitLiveSz, fun v hvLt hvLive => ?_⟩
    by_cases hvC : v = desc.sCarry.toNat
    · rw [list_getD_eq_frameGet _ desc.sCarry hvC, list_getD_eq_frameGet _ desc.sCarry hvC,
        frameGet_frameSet_self _ (by simp [AVM.frameSet, hlen, hc.sCarryLt]), hCarry1]
    by_cases hvI : v = desc.sIdx.toNat
    · rw [list_getD_eq_frameGet _ desc.sIdx hvI, list_getD_eq_frameGet _ desc.sIdx hvI,
        frameGet_set_ne _ hc.sIdxNeCarry,
        frameGet_frameSet_self _ (by rw [hlen]; exact hc.sIdxLt), hIdx1, heqLim]
    rw [frameSet_getD_ne _ _ _ hvC, frameSet_getD_ne _ _ _ hvI]
    exact (hLive1 v hvLt hvI hvC hvLive).symm
  | succ q' ih =>
    intro s hpc hlen hlt hdiff
    have h4 : (AVM.frameGet s.frame desc.sIdx).toNat + 4 ≤
        (AVM.frameGet s.frame desc.sLim).toNat := by omega
    have hlim64 := (AVM.frameGet s.frame desc.sLim).toNat_lt
    have hinc4 : (AVM.frameGet s.frame desc.sIdx + 4).toNat =
        (AVM.frameGet s.frame desc.sIdx).toNat + 4 := by
      rw [UInt64.toNat_add, show (4 : UInt64).toNat = 4 from rfl, Nat.mod_eq_of_lt (by omega)]
    rw [show 4 * (q' + 1 + 1) = 4 + 4 * (q' + 1) by omega,
      u4_loop_mem64_split4 (n := 4 * (q' + 1)) h4]
    have h1 := hc.iter4 s hpc hlen h4
    rcases hloop1 : limbAddLoopMem64 desc s.frame (AVM.frameGet s.frame desc.sLim) 4
        (AVM.frameGet s.frame desc.sIdx) (AVM.frameGet s.frame desc.sCarry) s.mem with _ | p4
    · simp only [hloop1] at h1 ⊢; exact h1
    rcases p4 with ⟨c4, m4⟩; simp only [hloop1] at h1 ⊢
    obtain ⟨s1, hrun1, hpc1, hmem1, hstk1, hrc1, hlen1,
      hIdx1, hCarry1, hLim1, hA1, hB1, hO1, hLive1⟩ := h1
    have hlt4 : AVM.frameGet s.frame desc.sIdx + 4 < AVM.frameGet s.frame desc.sLim :=
      show (AVM.frameGet s.frame desc.sIdx + 4).toNat <
        (AVM.frameGet s.frame desc.sLim).toNat by omega
    simp only [hlt4, ↓reduceIte] at hpc1
    have hAl1 : ∀ sl, desc.sAlen? = some sl →
        AVM.frameGet s1.frame sl = AVM.frameGet s.frame sl :=
      fun sl hsl => by rw [hc.sAlenEq] at hsl; cases hsl; exact hLim1
    have hBl1 : ∀ sl, desc.sBlen? = some sl →
        AVM.frameGet s1.frame sl = AVM.frameGet s.frame sl :=
      fun sl hsl => by rw [hc.sBlenEq] at hsl; cases hsl
    have hcongr := limbAddLoopMem64_frame_congr (lim := AVM.frameGet s.frame desc.sLim)
      hA1 hAl1 hB1 hBl1 hO1 (4 * (q' + 1)) (AVM.frameGet s.frame desc.sIdx + 4) c4 m4
    rw [← hcongr, ← hLim1, ← hIdx1, ← hCarry1, ← hmem1]
    have hih := ih s1 hpc1 hlen1
      (by rw [hIdx1, hLim1]; exact hlt4) (by rw [hLim1, hIdx1, hinc4]; omega)
    rcases hloop2 : limbAddLoopMem64 desc s1.frame (AVM.frameGet s1.frame desc.sLim) (4 * (q' + 1))
        (AVM.frameGet s1.frame desc.sIdx) (AVM.frameGet s1.frame desc.sCarry) s1.mem with _ | pEnd
    · simp only [hloop2] at hih ⊢; obtain ⟨k2, hk2⟩ := hih
      refine ⟨18 + k2, fun r => ?_⟩
      rw [show 18 + k2 + 1 + r = 18 + (k2 + 1 + r) by omega, hrun1]; exact hk2 r
    rcases pEnd with ⟨c', m'⟩; simp only [hloop2] at hih ⊢
    obtain ⟨k2, s', _, hrun2, hpc2, hmem2, hstk2, hrc2, hag2⟩ := hih
    refine ⟨18 + k2, s', by omega, fun r => ?_, hpc2, hmem2, hstk2.trans hstk1, hrc2.trans hrc1,
      by simp [AVM.frameSet, hlen], hag2.2.1, hc.exitLiveSz, fun v hvLt hvLive => ?_⟩
    · rw [show 18 + k2 + r = 18 + (k2 + r) by omega, hrun1, hrun2]
    · have h2v := hag2.2.2.2 v hvLt hvLive
      by_cases hvC : v = desc.sCarry.toNat
      · rw [← h2v, list_getD_eq_frameGet _ desc.sCarry hvC,
          list_getD_eq_frameGet _ desc.sCarry hvC,
          frameGet_frameSet_self _ (by simp [AVM.frameSet, hlen, hc.sCarryLt]),
          frameGet_frameSet_self _ (by simp [AVM.frameSet, hlen1, hc.sCarryLt])]
      by_cases hvI : v = desc.sIdx.toNat
      · rw [← h2v, list_getD_eq_frameGet _ desc.sIdx hvI,
          list_getD_eq_frameGet _ desc.sIdx hvI,
          frameGet_set_ne _ hc.sIdxNeCarry, frameGet_set_ne _ hc.sIdxNeCarry,
          frameGet_frameSet_self _ (by rw [hlen]; exact hc.sIdxLt),
          frameGet_frameSet_self _ (by rw [hlen1]; exact hc.sIdxLt), hLim1]
      rw [← h2v, frameSet_getD_ne _ _ _ hvC, frameSet_getD_ne _ _ _ hvI,
        frameSet_getD_ne _ _ _ hvC, frameSet_getD_ne _ _ _ hvI]
      exact (hLive1 v hvLt hvI hvC hvLive).symm

private theorem limbAddU4_contract_sound {P : Prog} {fn : FnInfo} {liveIn : Array (Array Bool)}
    {desc : LimbAddDesc} {s : AVM.State}
    (hc : LimbAddU4IterContract P fn liveIn desc)
    (hpc : s.pc = fn.entry.toNat + desc.headerOff)
    (hlen : s.frame.length = fn.numSlots.toNat)
    (halign : limbAddUnroll4AlignOk desc.sAlen?.isSome desc.sBlen?.isSome
      (AVM.frameGet s.frame desc.sIdx) (AVM.frameGet s.frame desc.sLim) = true) :
    (execLimbAddAVM desc fn.entry.toNat s = none →
      ∃ k, ∀ r, AVM.run P (k + 1 + r) s = .trap) ∧
    (∀ sExec, execLimbAddAVM desc fn.entry.toNat s = some sExec →
      ∃ k s', 0 < k ∧ (∀ r, AVM.run P (k + r) s = AVM.run P r s') ∧
        s'.pc = sExec.pc ∧ s'.mem = sExec.mem ∧
        s'.stk = sExec.stk ∧ s'.retCount = sExec.retCount ∧
        FrameAgree fn.numSlots.toNat (liveIn.getD desc.exitOff #[]) sExec.frame s'.frame) := by
  rw [hc.sAlenEq, hc.sBlenEq] at halign
  simp only [limbAddUnroll4AlignOk, Option.isSome_some, Option.isSome_none, Bool.not_true,
    Bool.false_or, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at halign
  obtain ⟨hlt, hand⟩ := halign
  have hltN : (AVM.frameGet s.frame desc.sIdx).toNat <
      (AVM.frameGet s.frame desc.sLim).toNat := hlt
  have hlim64 := (AVM.frameGet s.frame desc.sLim).toNat_lt
  have hcnt64 : (AVM.frameGet s.frame desc.sLim - AVM.frameGet s.frame desc.sIdx).toNat =
      (AVM.frameGet s.frame desc.sLim).toNat - (AVM.frameGet s.frame desc.sIdx).toNat :=
    UInt64.toNat_sub_of_le _ _ (UInt64.le_of_lt hlt)
  have hmod4 : ((AVM.frameGet s.frame desc.sLim).toNat -
      (AVM.frameGet s.frame desc.sIdx).toNat) % 4 = 0 := by
    have h0 := congrArg UInt64.toNat hand
    rw [UInt64.toNat_and, hcnt64] at h0
    change ((AVM.frameGet s.frame desc.sLim).toNat -
      (AVM.frameGet s.frame desc.sIdx).toNat) &&& (2 ^ 2 - 1) = 0 at h0
    rwa [Nat.and_two_pow_sub_one_eq_mod] at h0
  let q := ((AVM.frameGet s.frame desc.sLim).toNat -
    (AVM.frameGet s.frame desc.sIdx).toNat) / 4 - 1
  have hdiff4 : (AVM.frameGet s.frame desc.sLim).toNat -
      (AVM.frameGet s.frame desc.sIdx).toNat = 4 * (q + 1) := by omega
  have hi1Nat : (AVM.frameGet s.frame desc.sIdx + 1).toNat =
      (AVM.frameGet s.frame desc.sIdx).toNat + 1 := by
    rw [UInt64.toNat_add, show (1 : UInt64).toNat = 1 from rfl, Nat.mod_eq_of_lt (by omega)]
  have hlt1 : AVM.frameGet s.frame desc.sIdx + 1 < AVM.frameGet s.frame desc.sLim :=
    show (AVM.frameGet s.frame desc.sIdx + 1).toNat <
      (AVM.frameGet s.frame desc.sLim).toNat by omega
  have hremEq : (AVM.frameGet s.frame desc.sLim).toNat -
      (AVM.frameGet s.frame desc.sIdx + 1).toNat = 4 * q + 3 := by omega
  have hblk := u4_blocks_equiv hc q s hpc hlen hltN hdiff4
  have hloopEq : limbAddLoopMem64 desc s.frame (AVM.frameGet s.frame desc.sLim) (4 * (q + 1))
      (AVM.frameGet s.frame desc.sIdx) (AVM.frameGet s.frame desc.sCarry) s.mem =
      match stepLimbAddMem64 desc s.frame (AVM.frameGet s.frame desc.sIdx)
          (AVM.frameGet s.frame desc.sCarry) s.mem with
      | none => none
      | some (c1, m1) =>
        limbAddLoopMem64 desc s.frame (AVM.frameGet s.frame desc.sLim)
          ((AVM.frameGet s.frame desc.sLim).toNat -
            (AVM.frameGet s.frame desc.sIdx + 1).toNat)
          (AVM.frameGet s.frame desc.sIdx + 1) c1 m1 := by
    rw [hremEq, show 4 * (q + 1) = (4 * q + 3) + 1 by omega]
    unfold limbAddLoopMem64; rw [ite_eq_left hlt]
    cases stepLimbAddMem64 desc s.frame (AVM.frameGet s.frame desc.sIdx)
        (AVM.frameGet s.frame desc.sCarry) s.mem with
    | none => rfl
    | some p => obtain ⟨c1, m1⟩ := p; rfl
  rw [hloopEq] at hblk
  unfold execLimbAddAVM; dsimp only
  cases hst : stepLimbAddMem64 desc s.frame (AVM.frameGet s.frame desc.sIdx)
      (AVM.frameGet s.frame desc.sCarry) s.mem with
  | none =>
    simp only [hst] at hblk ⊢; exact ⟨fun _ => hblk, fun _ h => by cases h⟩
  | some p1 =>
    obtain ⟨c1, m1⟩ := p1; simp only [hst, hlt1, ↓reduceIte] at hblk ⊢
    cases hloop : limbAddLoopMem64 desc s.frame (AVM.frameGet s.frame desc.sLim)
        ((AVM.frameGet s.frame desc.sLim).toNat - (AVM.frameGet s.frame desc.sIdx + 1).toNat)
        (AVM.frameGet s.frame desc.sIdx + 1) c1 m1 with
    | none =>
      simp only [hloop] at hblk ⊢; exact ⟨fun _ => hblk, fun _ h => by cases h⟩
    | some p2 =>
      obtain ⟨c', m'⟩ := p2; simp only [hloop, Option.some.injEq] at hblk ⊢
      refine ⟨(fun h => by cases h), fun sExec hsEq => ?_⟩; subst hsEq; exact hblk

/-- End-to-end bytecode soundness for `checkLimbAddAt`: exact multi-iteration equivalence
between `AVM.run P` from `fn.entry + desc.headerOff` and `execLimbAddAVM` (`<= std3`). -/
public theorem checkLimbAddAt_sound {P : Prog} {fn : FnInfo} {slice : Array Instr}
    {liveIn : Array (Array Bool)} {st : Nat} {desc : LimbAddDesc} {s : AVM.State}
    (hwf : Prog.wf P = true) (hfn : fn ∈ P.fns.toList)
    (hslice : slice = extractSlice P.code fn)
    (hchk : checkLimbAddAt fn slice liveIn st = some desc)
    (hpc : s.pc = fn.entry.toNat + desc.headerOff)
    (hlen : s.frame.length = fn.numSlots.toNat)
    (halign : limbAddUnroll4AlignOk desc.sAlen?.isSome desc.sBlen?.isSome
      (AVM.frameGet s.frame desc.sIdx) (AVM.frameGet s.frame desc.sLim) = true := by decide) :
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
    cases h2 : checkLimbAddUncondAt fn slice liveIn st with
    | some d =>
      simp only [h2, Option.some.injEq] at hchk; subst hchk
      exact limbAdd_contract_sound (checkLimbAddUncondAt_contract hcode h2) hpc hlen
    | none =>
      simp only [h2] at hchk
      exact limbAddU4_contract_sound (checkLimbAddUnroll4At_contract hcode hchk) hpc hlen halign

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
  have halign : limbAddUnroll4AlignOk desc.sAlen?.isSome desc.sBlen?.isSome
      (AVM.frameGet s.frame desc.sIdx) (AVM.frameGet s.frame desc.sLim) = true := by
    by_cases hsz : mem.size < USize.size
    · simp only [checkLimbAddBounds, hsz, ↓reduceDIte, Bool.and_eq_true] at hbds
      exact limbAddSrc1ModeOkU64_to_align hbds.1.1.1
    · simp [checkLimbAddBounds, hsz] at hbds
  obtain ⟨k, s', hkPos, hrun, hpc', hmem', hstk', hrc', hag⟩ :=
    (checkLimbAddAt_sound hwf hfn hslice hchk hpc hlen halign).2 sExec hexec
  obtain ⟨mem', hfr, hsz, href'⟩ := execLimbAddFrame_refines_AVM href hexec hbds
  have hpcStk : sExec.pc = fn.entry.toNat + desc.exitOff ∧
      sExec.stk = s.stk ∧ sExec.retCount = s.retCount := by
    unfold execLimbAddAVM at hexec; dsimp only at hexec
    cases hst : stepLimbAddMem64 desc s.frame (AVM.frameGet s.frame desc.sIdx)
        (AVM.frameGet s.frame desc.sCarry) s.mem with
    | none => simp [hst] at hexec
    | some p =>
      obtain ⟨c1, m1⟩ := p; simp only [hst] at hexec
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
