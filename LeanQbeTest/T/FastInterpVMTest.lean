/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.FastInterp.Instr
import LeanQbe.T.FastInterp.Descr
import LeanQbe.T.FastInterp.Compile
import LeanQbe.T.FastInterp.Mem
import LeanQbe.T.FastInterp.Frame
import LeanQbe.T.FastInterp.VM
import LeanQbe.T.FastInterp.MemLemmas
import LeanQbe.T.FastInterp.LayoutLemmas
import LeanQbe.T.FastInterp.FrameLemmas
import LeanQbe.T.FastInterp.VMLemmas
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Examples.Native.Collatz
import LeanQbe.T.Examples.LitmusProgs
import LeanQbe.T.Examples.BignumProg

meta import LeanQbe.T.FastInterp.Instr
meta import LeanQbe.T.FastInterp.Descr
meta import LeanQbe.T.FastInterp.Compile
meta import LeanQbe.T.FastInterp.Mem
meta import LeanQbe.T.FastInterp.Frame
meta import LeanQbe.T.FastInterp.VM
meta import LeanQbe.T.FastInterp.MemLemmas
meta import LeanQbe.T.FastInterp.LayoutLemmas
meta import LeanQbe.T.FastInterp.FrameLemmas
meta import LeanQbe.T.FastInterp.VMLemmas
meta import LeanQbe.T.Logic.MemLemmas
meta import LeanQbe.T.Examples.Native.Collatz
meta import LeanQbe.T.Examples.LitmusProgs
meta import LeanQbe.T.Examples.BignumProg

/-!
# End-to-End Safe Concrete VM Execution Tests (`LeanQbeTest.T.FastInterpVMTest`)

Exercises fuel-free, zero-bounds-check `VM.runSafe` with constructive `VM.SafeHalts`
certificates produced by `vm_refines` + `stateRel_of_init` from verified `AVM.run` traces across:
1. `Collatz` (`collatzMod`)
2. `Litmus` corpus (`ifelse`, `sumto`, `evenodd`, `nested`, `swap`, `spill10`, `callinc`,
   `sumcall`, `tracer`)
3. `Bignum.mul4x4` (`mul4x4Fn`)
4. Nested `.group`s (`nestedGroupMod`)
5. Two-function `.call` / `.ret` (`twoFnMod` with multi-arg & multi-result helper)
6. Parallel-move swap (`jumpTestMod` / `swap_pair`)
7. Memory loads/stores across widths `1/2/4/8` and `.bool` (`memMod`)
-/

set_option autoImplicit false

namespace LeanQbeTest.T.FastInterpVMTest

open Std Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FastInterp
open LeanQbe.T.Native
open LeanQbe.T.Examples
open LeanQbe.T.Examples.Native

/-! ## 1. Constructive `SafeHalts`, `MemRefines`, & Concrete Byte-List `AVM` Harness -/

private theorem memRefines_empty (mem : ByteArray) : MemRefines mem (∅ : Mem 64) :=
  fun _ _ h => by simp [Std.ExtHashMap.get?_eq_getElem?] at h

private theorem initMem_empty_lt : (0 : Nat) < USize.size :=
  Nat.lt_of_lt_of_le (by decide) USize.le_size

private theorem initMemRaw_lt_usize (bs : ByteArray) (outlen : Nat)
    (h : bs.size + outlen < 2 ^ 32) :
    (initMemRaw bs ByteArray.empty outlen).size < USize.size := by
  rw [initMemRaw_size]
  have h0 : ByteArray.empty.size = 0 := rfl
  have h32 : 2 ^ 32 ≤ USize.size := USize.le_size
  omega

private theorem initMemRaw_refines_bs (bs : ByteArray) (outlen : Nat)
    (h : bs.size + outlen < 2 ^ 32) :
    MemRefines (initMemRaw bs ByteArray.empty outlen)
      ((bs.data.toList ++ List.replicate outlen 0).At 0#64) := by
  have h32 : 2 ^ 32 ≤ USize.size := USize.le_size
  have hfit : bs.size + ByteArray.empty.size + outlen < USize.size := by
    have h0 : ByteArray.empty.size = 0 := rfl
    omega
  have hr := initMemRaw_refines bs ByteArray.empty outlen hfit
  simpa [p1] using hr

private theorem sep_split_At0 (bs : List UInt8) (a : BitVec 64) (n : Nat)
    (hfit : a.toNat + n ≤ bs.length) (hbs : bs.length ≤ 2 ^ 64) :
    (Eq (((bs.drop a.toNat).take n).At a) ⋆
      (Eq ((bs.take a.toNat).At 0#64) ⋆
        Eq ((bs.drop (a.toNat + n)).At (a + BitVec.ofNat 64 n)))) (bs.At 0#64) := by
  let bs1 := bs.take a.toNat
  let rest := bs.drop a.toNat
  let bs2 := rest.take n
  let bs3 := rest.drop n
  have h1len : bs1.length = a.toNat := List.length_take_of_le (by omega)
  have h2len : bs2.length = n := List.length_take_of_le (by simp [rest]; omega)
  have ha : 0#64 + BitVec.ofNat 64 bs1.length = a := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.zero_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), h1len]
  have hs1 : bs = bs1 ++ rest := (List.take_append_drop a.toNat bs).symm
  have hs2 : rest = bs2 ++ bs3 := (List.take_append_drop n rest).symm
  have hsep1 := Mem.At_append_sep bs1 rest 0#64 (by simp [bs1, rest]; omega)
  have hsep2 := Mem.At_append_sep bs2 bs3 a (by simp [bs2, bs3, rest]; omega)
  rw [ha] at hsep1
  rw [hs2, hsep2, h2len] at hsep1
  have hr : (bs.At 0#64) = (bs.At 0#64) := rfl
  conv at hr => lhs; rw [hs1, hs2]
  change Eq ((bs1 ++ (bs2 ++ bs3)).At 0#64) (bs.At 0#64) at hr
  rw [hsep1] at hr
  have hd3 : bs3 = bs.drop (a.toNat + n) := by simp [bs3, rest, List.drop_drop, Nat.add_comm]
  rw [← hd3]
  exact sep_cast hr (by dsimp only [bs1, bs2, rest]; ac_rfl)

private theorem loadInt_At0 (bs : List UInt8) (a : BitVec 64) (n : Nat)
    (hfit : a.toNat + n ≤ bs.length) (hbs : bs.length ≤ 2 ^ 64) :
    Mem.loadInt (bs.At 0#64) a n = some (Int.ofBytes ((bs.drop a.toNat).take n)) :=
  Mem.loadInt_sep _ a n _ _ (sep_split_At0 bs a n hfit hbs)
    (List.length_take_of_le (by simp; omega)) (by omega)

private theorem storeInt_At0 (bs : List UInt8) (a : BitVec 64) (n : Nat) (v : Int)
    (hfit : a.toNat + n ≤ bs.length) (hbs : bs.length ≤ 2 ^ 64) :
    Mem.storeInt (bs.At 0#64) a n v =
      (bs.take a.toNat ++ Int.toBytes n v ++ bs.drop (a.toNat + n)).At 0#64 := by
  have hm0 := sep_split_At0 bs a n hfit hbs
  have h2len : ((bs.drop a.toNat).take n).length = n := List.length_take_of_le (by simp; omega)
  have hst := Mem.storeInt_sep a n _ _ (bs.At 0#64) ⟨hm0, h2len⟩ v
  let bs1 := bs.take a.toNat
  let bs2' := Int.toBytes n v
  let bs3 := bs.drop (a.toNat + n)
  have h1len : bs1.length = a.toNat := List.length_take_of_le (by omega)
  have ha : 0#64 + BitVec.ofNat 64 bs1.length = a := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.zero_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), h1len]
  have hnewlen : bs2'.length = n := Int.toBytes_length n v
  have hfit1 : bs1.length + (bs2' ++ bs3).length ≤ 2 ^ 64 := by
    simp [bs1, bs3, hnewlen]; omega
  have hfit2 : bs2'.length + bs3.length ≤ 2 ^ 64 := by simp [bs3, hnewlen]; omega
  have hsep1' := Mem.At_append_sep bs1 (bs2' ++ bs3) 0#64 hfit1
  have hsep2' := Mem.At_append_sep bs2' bs3 a hfit2
  have hm1 : Eq ((bs1 ++ bs2' ++ bs3).At 0#64) (Mem.storeInt (bs.At 0#64) a n v) := by
    rw [List.append_assoc, hsep1', ha, hsep2', hnewlen]
    exact sep_cast hst (by simp [bs1, bs2', bs3]; ac_rfl)
  exact hm1.symm

private def memLoadBs (bs : List UInt8) (bytes : Nat) (isBool : Bool) (addr mask : UInt64) :
    Option UInt64 :=
  if addr.toNat + bytes ≤ bs.length && bs.length ≤ 2 ^ 64 then
    let i := Int.ofBytes ((bs.drop addr.toNat).take bytes)
    if isBool then (if i == 0 || i == 1 then some (if i == 1 then 1 else 0) else none)
    else some (UInt64.ofNat i.toNat &&& mask)
  else none

private def memStoreBs (bs : List UInt8) (bytes : Nat) (addr val : UInt64) :
    Option (List UInt8) :=
  if addr.toNat + bytes ≤ bs.length && bs.length ≤ 2 ^ 64 then
    some (bs.take addr.toNat ++ Int.toBytes bytes val.toNat ++ bs.drop (addr.toNat + bytes))
  else none

private theorem memLoadBs_eq {bs : List UInt8} {bytes : Nat} {isBool : Bool} {addr mask v : UInt64}
    (h : memLoadBs bs bytes isBool addr mask = some v) :
    AVM.memLoad (bs.At 0#64) bytes isBool addr mask = some v := by
  unfold memLoadBs at h
  split at h
  · next hok =>
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
    have hload := loadInt_At0 bs addr.toBitVec bytes hok.1 hok.2
    simpa [AVM.memLoad, hload] using h
  · cases h

private theorem memStoreBs_eq {bs bs' : List UInt8} {bytes : Nat} {addr val : UInt64}
    (h : memStoreBs bs bytes addr val = some bs') :
    AVM.memStore (bs.At 0#64) bytes addr val = some (bs'.At 0#64) := by
  unfold memStoreBs at h
  split at h
  · next hok =>
    simp only [Bool.and_eq_true, decide_eq_true_eq, Option.some.injEq] at hok h
    subst h
    have hload := loadInt_At0 bs addr.toBitVec bytes hok.1 hok.2
    have hstore := storeInt_At0 bs addr.toBitVec bytes val.toNat hok.1 hok.2
    simp [AVM.memStore, hload, hstore]
  · cases h

private structure StateBs where
  pc : Nat
  frame : List UInt64
  retCount : Nat
  bs : List UInt8
  stk : List AVM.SavedFrame

private def StateBs.toAVM (s : StateBs) : AVM.State :=
  ⟨s.pc, s.frame, s.retCount, s.bs.At 0#64, s.stk⟩

private inductive StepBs where
  | next (s : StateBs)
  | done (res : List UInt64) (bs : List UInt8)
  | trap

private def dstepBs (P : Prog) (d : Descr) (s : StateBs) : StepBs :=
  match d with
  | .const dst v => .next { s with pc := s.pc + 1, frame := AVM.frameSet s.frame dst v }
  | .un f dst a =>
    .next { s with pc := s.pc + 1, frame := AVM.frameSet s.frame dst (f (AVM.frameGet s.frame a)) }
  | .bin f dst a b =>
    let av := AVM.frameGet s.frame a
    let bv := AVM.frameGet s.frame b
    .next { s with pc := s.pc + 1, frame := AVM.frameSet s.frame dst (f av bv) }
  | .binI f dst a imm =>
    let av := AVM.frameGet s.frame a
    .next { s with pc := s.pc + 1, frame := AVM.frameSet s.frame dst (f av imm) }
  | .binTrap f dst a b =>
    match f (AVM.frameGet s.frame a) (AVM.frameGet s.frame b) with
    | none => .trap
    | some v => .next { s with pc := s.pc + 1, frame := AVM.frameSet s.frame dst v }
  | .tern f dst a b c =>
    let av := AVM.frameGet s.frame a
    let bv := AVM.frameGet s.frame b
    let cv := AVM.frameGet s.frame c
    .next { s with pc := s.pc + 1, frame := AVM.frameSet s.frame dst (f av bv cv) }
  | .bin2 f d0 d1 a b =>
    let (r0, r1) := f (AVM.frameGet s.frame a) (AVM.frameGet s.frame b)
    .next { s with
      pc := s.pc + 1
      frame := AVM.frameSet (AVM.frameSet s.frame d0 r0) d1 r1 }
  | .tern2 f d0 d1 a b c =>
    let (r0, r1) :=
      f (AVM.frameGet s.frame a) (AVM.frameGet s.frame b) (AVM.frameGet s.frame c)
    .next { s with
      pc := s.pc + 1
      frame := AVM.frameSet (AVM.frameSet s.frame d0 r0) d1 r1 }
  | .ld bytes isBool dst a mask =>
    match memLoadBs s.bs bytes isBool (AVM.frameGet s.frame a) mask with
    | none => .trap
    | some v => .next { s with pc := s.pc + 1, frame := AVM.frameSet s.frame dst v }
  | .st bytes v a =>
    match memStoreBs s.bs bytes (AVM.frameGet s.frame a) (AVM.frameGet s.frame v) with
    | none => .trap
    | some bs' => .next { s with pc := s.pc + 1, bs := bs' }
  | .br none tgt => .next { s with pc := tgt.toNat }
  | .br (some c) tgt =>
    .next { s with pc := if AVM.frameGet s.frame c != 0 then tgt.toNat else s.pc + 1 }
  | .call fnIdx argBase retBase =>
    match P.fns[fnIdx.toNat]? with
    | none => .trap
    | some callee =>
      let args := AVM.readSlice s.frame argBase.toNat callee.arity.toNat
      let saved : AVM.SavedFrame := ⟨s.pc + 1, s.frame, s.retCount, retBase⟩
      .next ⟨callee.entry.toNat, AVM.initFrame callee.numSlots.toNat args,
        callee.retCount.toNat, s.bs, saved :: s.stk⟩
  | .ret resBase =>
    let res := AVM.readSlice s.frame resBase.toNat s.retCount
    match s.stk with
    | [] => .done res s.bs
    | saved :: rest =>
      .next ⟨saved.pc, AVM.writeSlice saved.frame saved.retBase.toNat res,
        saved.retCount, s.bs, rest⟩
  | .trap => .trap
  | .ldx bytes scale dst b i disp mask =>
    let addr := AVM.frameGet s.frame b + (AVM.frameGet s.frame i <<< scale) + disp
    match memLoadBs s.bs bytes false addr mask with
    | none => .trap
    | some v => .next { s with pc := s.pc + 1, frame := AVM.frameSet s.frame dst v }
  | .stx bytes scale v b i disp =>
    let addr := AVM.frameGet s.frame b + (AVM.frameGet s.frame i <<< scale) + disp
    match memStoreBs s.bs bytes addr (AVM.frameGet s.frame v) with
    | none => .trap
    | some bs' => .next { s with pc := s.pc + 1, bs := bs' }
  | .ldd bytes dst b disp mask =>
    match memLoadBs s.bs bytes false (AVM.frameGet s.frame b + disp) mask with
    | none => .trap
    | some v => .next { s with pc := s.pc + 1, frame := AVM.frameSet s.frame dst v }
  | .std bytes v b disp =>
    match memStoreBs s.bs bytes (AVM.frameGet s.frame b + disp) (AVM.frameGet s.frame v) with
    | none => .trap
    | some bs' => .next { s with pc := s.pc + 1, bs := bs' }
  | .brc p a b tgt =>
    let pc' := if p (AVM.frameGet s.frame a) (AVM.frameGet s.frame b) then tgt.toNat else s.pc + 1
    .next { s with pc := pc' }
  | .brcI p a imm tgt =>
    let pc' := if p (AVM.frameGet s.frame a) imm then tgt.toNat else s.pc + 1
    .next { s with pc := pc' }
  | .brv p b i tgt =>
    let addr := AVM.frameGet s.frame b + AVM.frameGet s.frame i
    match memLoadBs s.bs 1 false addr 0xff with
    | none => .trap
    | some v => .next { s with pc := if p v then tgt.toNat else s.pc + 1 }
  | .incbr i lim tgt =>
    let vi := AVM.frameGet s.frame i + 1
    let f' := AVM.frameSet s.frame i vi
    let pc' := if vi < AVM.frameGet f' lim then tgt.toNat else s.pc + 1
    .next { s with pc := pc', frame := f' }

private def runBs (P : Prog) : Nat → StateBs → Bool
  | 0, _ => false
  | n + 1, s =>
    match P.code[s.pc]? with
    | none => false
    | some ins =>
      match dstepBs P ins.sem s with
      | .trap => false
      | .done _ _ => true
      | .next s' => runBs P n s'

private def stateBeqEmpty (a b : StateBs) : Bool :=
  a.pc == b.pc && a.frame == b.frame && a.retCount == b.retCount &&
    a.bs == b.bs && a.stk.isEmpty && b.stk.isEmpty

private theorem state_eq_of_beqEmpty {a b : StateBs} (h : stateBeqEmpty a b = true) :
    a = b := by
  cases a; cases b
  simp only [stateBeqEmpty, Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff] at h
  rcases h with ⟨⟨⟨⟨⟨hpc, hf⟩, hrc⟩, hbs⟩, hstk1⟩, hstk2⟩
  subst hpc hf hrc hbs hstk1 hstk2
  rfl

private def runBsCheck (P : Prog) : Nat → StateBs → StateBs → Bool
  | 0, s, target => stateBeqEmpty s target
  | n + 1, s, target =>
    match P.code[s.pc]? with
    | none => false
    | some ins =>
      match dstepBs P ins.sem s with
      | .next s' => runBsCheck P n s' target
      | _ => false

private theorem runBs_of_check (P : Prog) : ∀ (a b : Nat) (s mid : StateBs),
    runBsCheck P a s mid = true → runBs P b mid = true → runBs P (a + b) s = true
  | 0, b, s, mid, hc, hb => by
    rw [state_eq_of_beqEmpty hc]; simpa using hb
  | a + 1, b, s, mid, hc, hb => by
    simp only [runBsCheck] at hc
    split at hc
    · cases hc
    · next ins hget =>
      split at hc
      · next s' hn =>
        rw [Nat.succ_add, runBs]
        simp only [hget, hn]
        exact runBs_of_check P a b s' mid hc hb
      · cases hc

private theorem dstepBs_next {P : Prog} {d : Descr} {s s' : StateBs}
    (h : dstepBs P d s = .next s') :
    AVM.dstep P d s.toAVM = .next s'.toAVM := by
  cases d <;> simp only [dstepBs, AVM.dstep, StateBs.toAVM] at h ⊢
  · cases h; rfl
  · cases h; rfl
  · cases h; rfl
  · cases h; rfl
  · split at h <;> cases h; simp_all
  · cases h; rfl
  · cases h; rfl
  · cases h; rfl
  · split at h
    · cases h
    · next v hv => cases h; simp [memLoadBs_eq hv]
  · split at h
    · cases h
    · next bs' hbs' => cases h; simp [memStoreBs_eq hbs']
  · next c _ => cases c <;> cases h <;> rfl
  · split at h
    · cases h
    · next callee hc => cases h; simp [hc]
  · cases hstk : s.stk <;> simp only [hstk] at h
    · cases h
    · cases h; rfl
  · cases h
  · split at h
    · cases h
    · next v hv => cases h; simp [memLoadBs_eq hv]
  · split at h
    · cases h
    · next bs' hbs' => cases h; simp [memStoreBs_eq hbs']
  · split at h
    · cases h
    · next v hv => cases h; simp [memLoadBs_eq hv]
  · split at h
    · cases h
    · next bs' hbs' => cases h; simp [memStoreBs_eq hbs']
  · cases h; rfl
  · cases h; rfl
  · split at h
    · cases h
    · next v hv => cases h; simp [memLoadBs_eq hv]
  · cases h; rfl

private theorem dstepBs_done {P : Prog} {d : Descr} {s : StateBs}
    {rs : List UInt64} {bs : List UInt8} (h : dstepBs P d s = .done rs bs) :
    AVM.dstep P d s.toAVM = .done rs (bs.At 0#64) := by
  cases d <;> simp only [dstepBs, AVM.dstep, StateBs.toAVM] at h ⊢
  all_goals try (cases h; done)
  · split at h <;> cases h
  · split at h <;> cases h
  · split at h <;> cases h
  · next c _ => cases c <;> cases h
  · split at h <;> cases h
  · cases hstk : s.stk <;> simp only [hstk] at h
    · rcases h with ⟨rfl, rfl⟩; simp
    · cases h
  · split at h <;> cases h
  · split at h <;> cases h
  · split at h <;> cases h
  · split at h <;> cases h
  · split at h <;> cases h

private theorem runBs_sound (P : Prog) : ∀ (n : Nat) (s : StateBs),
    runBs P n s = true →
    (match AVM.run P n s.toAVM with | .done _ _ => true | _ => false) = true
  | 0, _, h => by simp [runBs] at h
  | n + 1, s, h => by
    simp only [runBs] at h
    split at h
    · cases h
    · next ins hc =>
      split at h
      · cases h
      · next rs bs' hd =>
        have hpc : P.code[s.toAVM.pc]? = some ins := hc
        rw [AVM.run, AVM.step, hpc]; dsimp only; rw [dstepBs_done hd]
      · next s' hn =>
        have hpc : P.code[s.toAVM.pc]? = some ins := hc
        rw [AVM.run, AVM.step, hpc]; dsimp only; rw [dstepBs_next hn]
        exact runBs_sound P n s' h

private theorem halts_of_avm_done (P : Prog) (entry : String) (idx : Nat) (fn : FnInfo)
    (args : List UInt64) (m : Mem 64) (mem : ByteArray) (fuel : Nat)
    (hwf : P.wf = true) (hclosed : P.closed = true)
    (hfind : P.findFn entry = some idx) (hfn : P.fns[idx]? = some fn)
    (hargs : args.length ≤ fn.arity.toNat)
    (hmem : mem.size < USize.size) (href : MemRefines mem m)
    (hdone : (match AVM.run P fuel (AVM.init P entry args m) with
      | .done _ _ => true | _ => false) = true) :
    VM.SafeHalts P (initVMState fn args mem) := by
  cases hrun : AVM.run P fuel (AVM.init P entry args m) with
  | done _ _ =>
    exact (vm_refines hwf (stateRel_of_init hwf hclosed hfind hfn hargs hmem href) hrun).elim
      fun hs _ => hs
  | trap => simp [hrun] at hdone
  | outOfFuel => simp [hrun] at hdone

private theorem halts_of_runBs (P : Prog) (entry : String) (idx : Nat) (fn : FnInfo)
    (args : List UInt64) (bs : List UInt8) (mem : ByteArray) (fuel : Nat)
    (hwf : P.wf = true) (hclosed : P.closed = true)
    (hfind : P.findFn entry = some idx) (hfn : P.fns[idx]? = some fn)
    (hargs : args.length ≤ fn.arity.toNat)
    (hmem : mem.size < USize.size) (href : MemRefines mem (bs.At 0#64))
    (hdone : runBs P fuel
      ⟨fn.entry.toNat, AVM.initFrame fn.numSlots.toNat args, fn.retCount.toNat, bs, []⟩ =
      true) :
    VM.SafeHalts P (initVMState fn args mem) := by
  refine halts_of_avm_done P entry idx fn args (bs.At 0#64) mem fuel hwf hclosed hfind hfn
    hargs hmem href ?_
  rw [AVM.init, hfind]
  dsimp only
  rw [hfn]
  exact runBs_sound P fuel _ hdone

private def runSafeWith (P : Prog) (fn : FnInfo) (args : List UInt64) (mem : ByteArray)
    (hs : VM.SafeHalts P (initVMState fn args mem)) : List UInt64 × ByteArray :=
  let s := initVMState fn args mem
  VM.runSafe P s.pc s.lo s.hi s.mem s.stk s.retCount hs

private def progOf (M : Module) : Prog :=
  match compile M with
  | .ok P => P
  | .error _ => default

private def entryFnAt (P : Prog) (idx : Nat) : FnInfo :=
  P.fns[idx]?.getD default

/-! ## 2. Local Corpus Modules (Nested Group, Two-Fn Call/Ret, Swap, Mem 1/2/4/8+Bool) -/

private def nestedGroupFn : Fn := ⟨"nested_lbls", [i64, i64], [i64], fun _ _ (n, acc, ()) =>
  .group (sig := [[i64, i64], [i64]])
    (fun (outerLoop, doneLbl, ()) =>
      .cons (fun (i, a, ()) =>
        .let_ (op2 (.eq i64) (.var i) (.imm 0)) fun (isZero, ()) =>
        .jnz (.var isZero)
          (.jump doneLbl (.var a, ()))
          (.group (sig := [[i64, i64], [i64, i64]])
            (fun (innerA, innerB, ()) =>
              .cons (fun (j, s, ()) =>
                .let_ (op2 (.eq i64) (.var j) (.imm 0)) fun (jz, ()) =>
                .jnz (.var jz)
                  (.let_ (op2 (.sub i64) (.var i) (.imm 1)) fun (i', ()) =>
                   .jump outerLoop (.var i', .var s, ()))
                  (.let_ (op2 (.add i64) (.var s) (.var j)) fun (s', ()) =>
                   .let_ (op2 (.sub i64) (.var j) (.imm 1)) fun (j', ()) =>
                   .jump innerB (.var j', .var s', ())))
              (.cons (fun (j, s, ()) =>
                .let_ (op2 (.add i64) (.var s) (.imm 10)) fun (s', ()) =>
                .jump innerA (.var j, .var s', ()))
              .nil))
            (fun (innerA, _, ()) => .jump innerA (.var i, .var a, ()))))
      (.cons (fun (res, ()) => .ret (.var res, ())) .nil))
    (fun (outerLoop, _, ()) => .jump outerLoop (.var n, .var acc, ()))⟩

private def nestedGroupMod : Module := ⟨[nestedGroupFn], [], []⟩

private def helperMultiFn : Fn :=
  ⟨"helper_multi", [i8, .bool, i32], [i64, .bool], fun _ _ (x, b, y, ()) =>
    .let_ (op1 (.zext 8 64) (.var x)) fun (x64, ()) =>
    .let_ (op1 (.sext 32 64) (.var y)) fun (y64, ()) =>
    .let_ (op2 (.add i64) (.var x64) (.var y64)) fun (s, ()) =>
    .let_ (op2 (.ugt i64) (.var s) (.imm 10)) fun (gt, ()) =>
    .let_ (op2 (.xor .bool) (.var gt) (.var b)) fun (flag, ()) =>
    .ret (.var s, .var flag, ())⟩

private def callerTwoFn : Fn :=
  ⟨"caller_two", [i8, .bool, i32], [i64], fun _ _ (x, b, y, ()) =>
    .call "helper_multi" (as := [i8, .bool, i32]) (bs := [i64, .bool])
      (.var x, .var b, .var y, ()) fun (sum, flag, ()) =>
    .let_ (op1 (.ofBool 64) (.var flag)) fun (f64, ()) =>
    .let_ (op2 (.add i64) (.var sum) (.var f64)) fun (out, ()) =>
    .ret (.var out, ())⟩

private def twoFnMod : Module := ⟨[helperMultiFn, callerTwoFn], [], []⟩

private def swapPairFn : Fn := ⟨"swap_pair", [i64, i64, i64], [i64], fun _ _ (n, a, b, ()) =>
  .group (sig := [[i64, i64, i64]])
    (fun (lp, ()) =>
      .cons (fun (k, x, y, ()) =>
        .let_ (op2 (.eq i64) (.var k) (.imm 0)) fun (done, ()) =>
        .jnz (.var done)
          (.let_ (op2 (.mul i64) (.var x) (.imm 100)) fun (t, ()) =>
           .let_ (op2 (.add i64) (.var t) (.var y)) fun (res, ()) =>
           .ret (.var res, ()))
          (.let_ (op2 (.sub i64) (.var k) (.imm 1)) fun (k', ()) =>
           .jump lp (.var k', .var y, .var x, ())))
      .nil)
    (fun (lp, ()) => .jump lp (.var n, .var a, .var b, ()))⟩

private def jumpTestMod : Module := ⟨[swapPairFn], [], []⟩

private def memWidthsFn : Fn :=
  ⟨"mem_widths", [i64, i8, i16, i32, i64, .bool], [i64],
    fun _ _ (p, v1, v2, v4, v8, vb, ()) =>
      .store (.var v1) (.var p) <|
      .let_ (op2 (.add i64) (.var p) (.imm 1)) fun (p1, ()) =>
      .store (.var v2) (.var p1) <|
      .let_ (op2 (.add i64) (.var p) (.imm 3)) fun (p2, ()) =>
      .store (.var v4) (.var p2) <|
      .let_ (op2 (.add i64) (.var p) (.imm 7)) fun (p3, ()) =>
      .store (.var v8) (.var p3) <|
      .let_ (op2 (.add i64) (.var p) (.imm 15)) fun (p4, ()) =>
      .store (.var vb) (.var p4) <|
      .load i8 (.var p) fun r1 =>
      .load i16 (.var p1) fun r2 =>
      .load i32 (.var p2) fun r4 =>
      .load i64 (.var p3) fun r8 =>
      .load .bool (.var p4) fun rb =>
      .let_ (op1 (.zext 8 64) (.var r1)) fun (z1, ()) =>
      .let_ (op1 (.zext 16 64) (.var r2)) fun (z2, ()) =>
      .let_ (op1 (.zext 32 64) (.var r4)) fun (z4, ()) =>
      .let_ (op1 (.ofBool 64) (.var rb)) fun (zb, ()) =>
      .let_ (op2 (.add i64) (.var z1) (.var z2)) fun (a1, ()) =>
      .let_ (op2 (.add i64) (.var z4) (.var r8)) fun (a2, ()) =>
      .let_ (op2 (.add i64) (.var a1) (.var a2)) fun (a3, ()) =>
      .let_ (op2 (.add i64) (.var a3) (.var zb)) fun (res, ()) =>
      .ret (.var res, ())⟩

private def loadBoolFn : Fn :=
  ⟨"load_bool", [i64], [.bool], fun _ _ (p, ()) =>
    .load .bool (.var p) fun b => .ret (.var b, ())⟩

private def memMod : Module := ⟨[memWidthsFn, loadBoolFn], [], []⟩

/-! ## 3. Constructive Halting Certificates & `#guard` `VM.runSafe` Execution -/

private theorem prog_wf_tac {P : Prog} (h : P.wf = true) : P.wf = true := h

private def collatzP : Prog := progOf Collatz.collatzMod
private def collatzFn : FnInfo := entryFnAt collatzP 0
private theorem collatz_find : collatzP.findFn "collatz_check" = some 0 := by
  rw [Prog.findFn, Array.findIdx?, Array.findIdx?.loop]; decide
private theorem collatz_6_halts :
    VM.SafeHalts collatzP (initVMState collatzFn [6, 50] ByteArray.empty) :=
  halts_of_avm_done collatzP "collatz_check" 0 collatzFn [6, 50] ∅ ByteArray.empty 200
    (by simp only [Prog.wf, Bool.and_eq_true, Array.all_eq_true']; decide)
    (by simp only [Prog.closed, Array.all_eq_true']; decide)
    collatz_find (by decide) (by decide) initMem_empty_lt (memRefines_empty _)
    (by rw [AVM.init, collatz_find]; decide)
#guard (runSafeWith collatzP collatzFn [6, 50] ByteArray.empty collatz_6_halts).1 == [1]

private def ifelseP : Prog := progOf Litmus.ifelseModule
private def ifelseFn : FnInfo := entryFnAt ifelseP 0
private theorem ifelse_find : ifelseP.findFn "ifelse" = some 0 := by
  rw [Prog.findFn, Array.findIdx?, Array.findIdx?.loop]; decide
private theorem ifelse_halts :
    VM.SafeHalts ifelseP (initVMState ifelseFn [5, 9] ByteArray.empty) :=
  halts_of_avm_done ifelseP "ifelse" 0 ifelseFn [5, 9] ∅ ByteArray.empty 50
    (by simp only [Prog.wf, Bool.and_eq_true, Array.all_eq_true']; decide)
    (by simp only [Prog.closed, Array.all_eq_true']; decide)
    ifelse_find (by decide) (by decide) initMem_empty_lt (memRefines_empty _)
    (by rw [AVM.init, ifelse_find]; decide)
#guard (runSafeWith ifelseP ifelseFn [5, 9] ByteArray.empty ifelse_halts).1 == [14]

private def sumtoP : Prog := progOf Litmus.sumtoModule
private def sumtoFn : FnInfo := entryFnAt sumtoP 0
private theorem sumto_find : sumtoP.findFn "sumto" = some 0 := by
  rw [Prog.findFn, Array.findIdx?, Array.findIdx?.loop]; decide
private theorem sumto_halts :
    VM.SafeHalts sumtoP (initVMState sumtoFn [10] ByteArray.empty) :=
  halts_of_avm_done sumtoP "sumto" 0 sumtoFn [10] ∅ ByteArray.empty 200
    (by simp only [Prog.wf, Bool.and_eq_true, Array.all_eq_true']; decide)
    (by simp only [Prog.closed, Array.all_eq_true']; decide)
    sumto_find (by decide) (by decide) initMem_empty_lt (memRefines_empty _)
    (by rw [AVM.init, sumto_find]; decide)
#guard (runSafeWith sumtoP sumtoFn [10] ByteArray.empty sumto_halts).1 == [55]

private def evenoddP : Prog := progOf Litmus.evenoddModule
private def evenoddFn : FnInfo := entryFnAt evenoddP 0
private theorem evenodd_find : evenoddP.findFn "evenodd" = some 0 := by
  rw [Prog.findFn, Array.findIdx?, Array.findIdx?.loop]; decide
private theorem evenodd_halts :
    VM.SafeHalts evenoddP (initVMState evenoddFn [7] ByteArray.empty) :=
  halts_of_avm_done evenoddP "evenodd" 0 evenoddFn [7] ∅ ByteArray.empty 200
    (by simp only [Prog.wf, Bool.and_eq_true, Array.all_eq_true']; decide)
    (by simp only [Prog.closed, Array.all_eq_true']; decide)
    evenodd_find (by decide) (by decide) initMem_empty_lt (memRefines_empty _)
    (by rw [AVM.init, evenodd_find]; decide)
#guard (runSafeWith evenoddP evenoddFn [7] ByteArray.empty evenodd_halts).1 == [0]

private def nestedP : Prog := progOf Litmus.nestedModule
private def nestedFn : FnInfo := entryFnAt nestedP 0
private theorem nested_find : nestedP.findFn "nested" = some 0 := by
  rw [Prog.findFn, Array.findIdx?, Array.findIdx?.loop]; decide
private theorem nested_halts :
    VM.SafeHalts nestedP (initVMState nestedFn [3, 4, 10] ByteArray.empty) :=
  halts_of_avm_done nestedP "nested" 0 nestedFn [3, 4, 10] ∅ ByteArray.empty 200
    (by simp only [Prog.wf, Bool.and_eq_true, Array.all_eq_true']; decide)
    (by simp only [Prog.closed, Array.all_eq_true']; decide)
    nested_find (by decide) (by decide) initMem_empty_lt (memRefines_empty _)
    (by rw [AVM.init, nested_find]; decide)
#guard (runSafeWith nestedP nestedFn [3, 4, 10] ByteArray.empty nested_halts).1 == [144]

private def swapP : Prog := progOf Litmus.swapModule
private def swapFn : FnInfo := entryFnAt swapP 0
private theorem swap_find : swapP.findFn "swap" = some 0 := by
  rw [Prog.findFn, Array.findIdx?, Array.findIdx?.loop]; decide
private theorem swap_halts :
    VM.SafeHalts swapP (initVMState swapFn [5, 11, 22] ByteArray.empty) :=
  halts_of_avm_done swapP "swap" 0 swapFn [5, 11, 22] ∅ ByteArray.empty 200
    (by simp only [Prog.wf, Bool.and_eq_true, Array.all_eq_true']; decide)
    (by simp only [Prog.closed, Array.all_eq_true']; decide)
    swap_find (by decide) (by decide) initMem_empty_lt (memRefines_empty _)
    (by rw [AVM.init, swap_find]; decide)
#guard (runSafeWith swapP swapFn [5, 11, 22] ByteArray.empty swap_halts).1 == [22]

private def spill10P : Prog := progOf Litmus.spill10Module
private def spill10Fn : FnInfo := entryFnAt spill10P 0
private theorem spill10_find : spill10P.findFn "spill10" = some 0 := by
  rw [Prog.findFn, Array.findIdx?, Array.findIdx?.loop]; decide
private theorem spill10_halts :
    VM.SafeHalts spill10P (initVMState spill10Fn [17, 99] ByteArray.empty) :=
  halts_of_avm_done spill10P "spill10" 0 spill10Fn [17, 99] ∅ ByteArray.empty 200
    (by simp only [Prog.wf, Bool.and_eq_true, Array.all_eq_true']; decide)
    (by simp only [Prog.closed, Array.all_eq_true']; decide)
    spill10_find (by decide) (by decide) initMem_empty_lt (memRefines_empty _)
    (by rw [AVM.init, spill10_find]; decide)
#guard (runSafeWith spill10P spill10Fn [17, 99] ByteArray.empty spill10_halts).1 == [98]

private def callincP : Prog := progOf Litmus.callincModule
private def callincFn : FnInfo := entryFnAt callincP 1
private theorem callinc_find : callincP.findFn "callinc" = some 1 := by
  rw [Prog.findFn, Array.findIdx?, Array.findIdx?.loop, Array.findIdx?.loop]; decide
private theorem callinc_halts :
    VM.SafeHalts callincP (initVMState callincFn [41, 100] ByteArray.empty) :=
  halts_of_avm_done callincP "callinc" 1 callincFn [41, 100] ∅ ByteArray.empty 200
    (by simp only [Prog.wf, Bool.and_eq_true, Array.all_eq_true']; decide)
    (by simp only [Prog.closed, Array.all_eq_true']; decide)
    callinc_find (by decide) (by decide) initMem_empty_lt (memRefines_empty _)
    (by rw [AVM.init, callinc_find]; decide)
#guard (runSafeWith callincP callincFn [41, 100] ByteArray.empty callinc_halts).1 == [142]

private def sumcallP : Prog := progOf Litmus.sumcallModule
private def sumcallFn : FnInfo := entryFnAt sumcallP 1
private theorem sumcall_find : sumcallP.findFn "sumcall" = some 1 := by
  rw [Prog.findFn, Array.findIdx?, Array.findIdx?.loop, Array.findIdx?.loop]; decide
private theorem sumcall_halts :
    VM.SafeHalts sumcallP (initVMState sumcallFn [5, 1000] ByteArray.empty) :=
  halts_of_avm_done sumcallP "sumcall" 1 sumcallFn [5, 1000] ∅ ByteArray.empty 300
    (by simp only [Prog.wf, Bool.and_eq_true, Array.all_eq_true']; decide)
    (by simp only [Prog.closed, Array.all_eq_true']; decide)
    sumcall_find (by decide) (by decide) initMem_empty_lt (memRefines_empty _)
    (by rw [AVM.init, sumcall_find]; decide)
#guard (runSafeWith sumcallP sumcallFn [5, 1000] ByteArray.empty sumcall_halts).1 == [1020]

private def tracerP : Prog := progOf Litmus.tracerModule
private def tracerFn : FnInfo := entryFnAt tracerP 0
private def tracerMem : ByteArray := initMemRaw ByteArray.empty ByteArray.empty 8
private theorem tracer_find : tracerP.findFn "tracer" = some 0 := by
  rw [Prog.findFn, Array.findIdx?, Array.findIdx?.loop]; decide
private theorem tracer_halts :
    VM.SafeHalts tracerP (initVMState tracerFn [13, 29, 0] tracerMem) :=
  halts_of_runBs tracerP "tracer" 0 tracerFn [13, 29, 0] (List.replicate 8 0) tracerMem 20
    (by simp only [Prog.wf, Bool.and_eq_true, Array.all_eq_true']; decide)
    (by simp only [Prog.closed, Array.all_eq_true']; decide)
    tracer_find (by decide) (by decide) (initMemRaw_lt_usize _ 8 (by decide))
    (by simpa [tracerMem] using initMemRaw_refines_bs ByteArray.empty 8 (by decide)) (by decide)
#guard
  let res := runSafeWith tracerP tracerFn [13, 29, 0] tracerMem tracer_halts
  res.1 == [42] && ld8Spec res.2 0 == 42

private def nestedGroupP : Prog := progOf nestedGroupMod
private def nestedGroupFnInfo : FnInfo := entryFnAt nestedGroupP 0
private theorem nestedGroup_find : nestedGroupP.findFn "nested_lbls" = some 0 := by
  rw [Prog.findFn, Array.findIdx?, Array.findIdx?.loop]; decide
private theorem nestedGroup_halts :
    VM.SafeHalts nestedGroupP (initVMState nestedGroupFnInfo [3, 5] ByteArray.empty) :=
  halts_of_avm_done nestedGroupP "nested_lbls" 0 nestedGroupFnInfo [3, 5] ∅ ByteArray.empty 400
    (by simp only [Prog.wf, Bool.and_eq_true, Array.all_eq_true']; decide)
    (by simp only [Prog.closed, Array.all_eq_true']; decide)
    nestedGroup_find (by decide) (by decide) initMem_empty_lt (memRefines_empty _)
    (by rw [AVM.init, nestedGroup_find]; decide)
#guard
  (runSafeWith nestedGroupP nestedGroupFnInfo [3, 5] ByteArray.empty nestedGroup_halts).1 == [75]

private def twoFnP : Prog := progOf twoFnMod
private def twoFnInfo : FnInfo := entryFnAt twoFnP 1
private theorem twoFn_find : twoFnP.findFn "caller_two" = some 1 := by
  rw [Prog.findFn, Array.findIdx?, Array.findIdx?.loop, Array.findIdx?.loop]; decide
private theorem twoFn_halts :
    VM.SafeHalts twoFnP (initVMState twoFnInfo [20, 1, 0xffffffff] ByteArray.empty) :=
  halts_of_avm_done twoFnP "caller_two" 1 twoFnInfo [20, 1, 0xffffffff] ∅ ByteArray.empty 100
    (by simp only [Prog.wf, Bool.and_eq_true, Array.all_eq_true']; decide)
    (by simp only [Prog.closed, Array.all_eq_true']; decide)
    twoFn_find (by decide) (by decide) initMem_empty_lt (memRefines_empty _)
    (by rw [AVM.init, twoFn_find]; decide)
#guard (runSafeWith twoFnP twoFnInfo [20, 1, 0xffffffff] ByteArray.empty twoFn_halts).1 == [19]

private def swapPairP : Prog := progOf jumpTestMod
private def swapPairFnInfo : FnInfo := entryFnAt swapPairP 0
private theorem swapPair_find : swapPairP.findFn "swap_pair" = some 0 := by
  rw [Prog.findFn, Array.findIdx?, Array.findIdx?.loop]; decide
private theorem swapPair_halts :
    VM.SafeHalts swapPairP (initVMState swapPairFnInfo [1, 3, 7] ByteArray.empty) :=
  halts_of_avm_done swapPairP "swap_pair" 0 swapPairFnInfo [1, 3, 7] ∅ ByteArray.empty 100
    (by simp only [Prog.wf, Bool.and_eq_true, Array.all_eq_true']; decide)
    (by simp only [Prog.closed, Array.all_eq_true']; decide)
    swapPair_find (by decide) (by decide) initMem_empty_lt (memRefines_empty _)
    (by rw [AVM.init, swapPair_find]; decide)
#guard (runSafeWith swapPairP swapPairFnInfo [1, 3, 7] ByteArray.empty swapPair_halts).1 == [703]

private def memP : Prog := progOf memMod
private def memWidthsInfo : FnInfo := entryFnAt memP 0
private def memInit : ByteArray := initMemRaw ByteArray.empty ByteArray.empty 16
private def memExpected : UInt64 := 0xab + 0x1234 + 0x89abcdef + 0x0102030405060708 + 1
private theorem memWidths_find : memP.findFn "mem_widths" = some 0 := by
  rw [Prog.findFn, Array.findIdx?, Array.findIdx?.loop]; decide
private theorem memWidths_halts :
    VM.SafeHalts memP
      (initVMState memWidthsInfo [0, 0xab, 0x1234, 0x89abcdef, 0x0102030405060708, 1] memInit) :=
  halts_of_runBs memP "mem_widths" 0 memWidthsInfo
    [0, 0xab, 0x1234, 0x89abcdef, 0x0102030405060708, 1] (List.replicate 16 0) memInit 50
    (by simp only [Prog.wf, Bool.and_eq_true, Array.all_eq_true']; decide)
    (by simp only [Prog.closed, Array.all_eq_true']; decide)
    memWidths_find (by decide) (by decide) (initMemRaw_lt_usize _ 16 (by decide))
    (by simpa [memInit] using initMemRaw_refines_bs ByteArray.empty 16 (by decide)) (by decide)
#guard
  let res := runSafeWith memP memWidthsInfo
    [0, 0xab, 0x1234, 0x89abcdef, 0x0102030405060708, 1] memInit memWidths_halts
  res.1 == [memExpected] && ld8Spec res.2 7 == 0x0102030405060708

private def loadBoolInfo : FnInfo := entryFnAt memP 1
private def boolOneBs : ByteArray := ByteArray.mk #[1]
private def boolOneMem : ByteArray := initMemRaw boolOneBs ByteArray.empty 0
private theorem loadBool_find : memP.findFn "load_bool" = some 1 := by
  rw [Prog.findFn, Array.findIdx?, Array.findIdx?.loop, Array.findIdx?.loop]; decide
private theorem loadBool_halts :
    VM.SafeHalts memP (initVMState loadBoolInfo [0] boolOneMem) :=
  halts_of_runBs memP "load_bool" 1 loadBoolInfo [0] [1] boolOneMem 20
    (by simp only [Prog.wf, Bool.and_eq_true, Array.all_eq_true']; decide)
    (by simp only [Prog.closed, Array.all_eq_true']; decide)
    loadBool_find (by decide) (by decide) (initMemRaw_lt_usize _ 0 (by decide))
    (by simpa [boolOneMem, boolOneBs] using initMemRaw_refines_bs boolOneBs 0 (by decide))
    (by decide)
#guard (runSafeWith memP loadBoolInfo [0] boolOneMem loadBool_halts).1 == [1]

/-! ## 4. `Bignum.mul4x4` End-to-End Execution -/

private def mul4Code : List Instr :=
  emit 0 ⟨3, [], [("mul4x4", 0, [i64, i64, i64], [])]⟩ (reifyFunc Bignum.mul4x4Fn.body)

private def mul4P : Prog := {
  code := mul4Code.toArray
  fns := #[⟨0, 91, 3, 0, 118⟩]
  fnNames := #["mul4x4"]
}

private def mul4x4Info : FnInfo := ⟨0, 91, 3, 0, 118⟩
private def bignumList : List UInt8 :=
  List.replicate 32 0 ++ [0x39, 0x30, 0, 0, 0, 0, 0, 0] ++ List.replicate 24 0 ++
    [0x32, 0x09, 0x01, 0, 0, 0, 0, 0] ++ List.replicate 24 0
private def bignumInBs : ByteArray := ByteArray.mk bignumList.toArray
private def bignumMem : ByteArray := initMemRaw bignumInBs ByteArray.empty 0

#guard match compile ⟨[Bignum.mul4x4Fn], [], []⟩ with | .ok P => P == mul4P | .error _ => false

private theorem mul4_find : mul4P.findFn "mul4x4" = some 0 := by
  rw [Prog.findFn, Array.findIdx?, Array.findIdx?.loop]; decide

private def mul4MidFrame : List UInt64 :=
  [0, 32, 64, 12345, 40, 0, 48, 0, 56, 0, 67890, 72, 0, 80, 0, 88, 0, 838102050] ++
    List.replicate 100 0

private def mul4Mid : StateBs := ⟨45, mul4MidFrame, 0, bignumList, []⟩

private theorem mul4x4_run_ok :
    runBs mul4P 92 ⟨0, AVM.initFrame 118 [0, 32, 64], 0, bignumList, []⟩ = true := by
  exact runBs_of_check mul4P 45 47 _ mul4Mid (by decide) (by decide)

private theorem mul4x4_halts :
    VM.SafeHalts mul4P (initVMState mul4x4Info [0, 32, 64] bignumMem) :=
  halts_of_runBs mul4P "mul4x4" 0 mul4x4Info [0, 32, 64] bignumList bignumMem 92
    (by simp only [Prog.wf, Bool.and_eq_true, Array.all_eq_true']; decide)
    (by simp only [Prog.closed, Array.all_eq_true']; decide)
    mul4_find (by decide) (by decide) (initMemRaw_lt_usize _ 0 (by decide))
    (by simpa [bignumMem, bignumInBs] using initMemRaw_refines_bs bignumInBs 0 (by decide))
    mul4x4_run_ok

#guard
  let res := runSafeWith mul4P mul4x4Info [0, 32, 64] bignumMem mul4x4_halts
  res.1 == [] && ld8Spec res.2 0 == 12345 * 67890 && ld8Spec res.2 8 == 0 &&
    ld8Spec res.2 16 == 0 && ld8Spec res.2 24 == 0

#guard
  [0, 1, 16, 17, 62, 256, 257, 300].all fun n : UInt16 =>
    let ba := Frame.initRegs n
    ba.size == n.toNat * 8 && ba == zeroBytes (n.toNat * 8)

/-! ## 5. Axiom Cleanliness Check (`<= std3`) -/

#print axioms LeanQbe.T.FastInterp.vm_refines
#print axioms LeanQbe.T.FastInterp.stepSafe_eq_dstep
#print axioms LeanQbe.T.FastInterp.stepSafe_sim
#print axioms LeanQbe.T.FastInterp.Frame.initRegs_eq_zeroBytes
#print axioms LeanQbe.T.FastInterp.Frame.get_set_same
#print axioms LeanQbe.T.FastInterp.Frame.get_set_other
#print axioms LeanQbe.T.FastInterp.VM.runSafeLoop
#print axioms LeanQbe.T.FastInterp.stateRel_of_init
#print axioms collatz_6_halts

end LeanQbeTest.T.FastInterpVMTest
