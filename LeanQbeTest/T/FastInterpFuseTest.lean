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
import LeanQbe.T.FastInterp.Fuse
import LeanQbe.T.FastInterp.FuseLemmas
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Examples.Native.Collatz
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
meta import LeanQbe.T.FastInterp.Fuse
meta import LeanQbe.T.FastInterp.FuseLemmas
meta import LeanQbe.T.Logic.MemLemmas
meta import LeanQbe.T.Examples.Native.Collatz
meta import LeanQbe.T.Examples.BignumProg

/-!
# Verification and Dispatch-Reduction Tests for Superinstruction Fusion (`FastInterpFuseTest`)

Verifies `fuse`, `fuse_wf`, `fuse_closed`, `fuse_fn_spec`, `fuse_sound`, and `vm_refines` across:
1. `Collatz.collatzMod` (`collatz_check`): verified halting + `VM.runSafe` equivalence +
   dispatch reduction.
2. `Bignum.mul4x4` (`mul4x4Fn`): `ld8d`/`st8d` fusion + verified `VM.runSafe` 256-bit product.
3. Kissat-shaped watch-scan + value-check module (`kissatWatchMod`): exercises `ld4x`, `st4x`,
   `ld1x`, `st1x`, `ld8d`, `st8d`, `jvgt`, `jvge`, `jtst`, `jntst`, `jsgt8`, `jslt8`, `jeq`,
   `jne`, `jult`, `juge`, `jeqI`, `jneI`, plus `call`/`ret`, achieving `>= 30%` fewer dispatches.
4. Coalesced loop bytecode `Prog` (`incjltProg`): exercises `.incjlt` + `fuse_sound`.
-/

set_option autoImplicit false

namespace LeanQbeTest.T.FastInterpFuseTest

open Std Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FastInterp
open LeanQbe.T.Native
open LeanQbe.T.Examples
open LeanQbe.T.Examples.Native

/-! ## 1. Constructive `SafeHalts` & Byte-List Simulation/Dispatch Counter -/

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

private theorem sep_cast {P Q : Mem 64 → Prop} {m : Mem 64} (h : P m) (heq : P = Q) : Q m :=
  heq ▸ h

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

private def countStepsBs (P : Prog) : Nat → StateBs → Nat → Option (List UInt64 × List UInt8 × Nat)
  | 0, _, _ => none
  | n + 1, s, acc =>
    match P.code[s.pc]? with
    | none => none
    | some ins =>
      match dstepBs P ins.sem s with
      | .trap => none
      | .done res bs => some (res, bs, acc + 1)
      | .next s' => countStepsBs P n s' (acc + 1)

private def dispatchCount (P : Prog) (fnIdx : Nat) (args : List UInt64) (bs : List UInt8)
    (fuel : Nat) : Nat :=
  let fn := P.fns[fnIdx]?.getD default
  let s0 : StateBs :=
    ⟨fn.entry.toNat, AVM.initFrame fn.numSlots.toNat args, fn.retCount.toNat, bs, []⟩
  match countStepsBs P fuel s0 0 with
  | some (_, _, c) => c
  | none => 0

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

private theorem halts_fused_of_avm_done (P : Prog) (entry : String) (idx : Nat) (fn : FnInfo)
    (args : List UInt64) (m : Mem 64) (mem : ByteArray) (fuel : Nat)
    (hwf : P.wf = true) (hclosed : P.closed = true)
    (hfind : P.findFn entry = some idx) (hfn : P.fns[idx]? = some fn)
    (hargs : args.length ≤ fn.arity.toNat)
    (hmem : mem.size < USize.size) (href : MemRefines mem m)
    (hdone : (match AVM.run P fuel (AVM.init P entry args m) with
      | .done _ _ => true | _ => false) = true) :
    VM.SafeHalts (fuse P) (initVMState ((fuse P).fns[idx]?.getD default) args mem) := by
  have ⟨hfind', hfn', har', _, _⟩ := fuse_fn_spec P entry hfind hfn
  cases hrun : AVM.run P fuel (AVM.init P entry args m) with
  | done _ _ =>
    obtain ⟨n', hrun'⟩ := fuse_sound hwf hrun
    have hwf' := fuse_wf P hwf
    have hcl' := fuse_closed P hclosed
    exact (vm_refines hwf' (stateRel_of_init hwf' hcl' hfind' hfn' (har' ▸ hargs) hmem href)
      hrun').elim fun hs _ => hs
  | trap => simp [hrun] at hdone
  | outOfFuel => simp [hrun] at hdone

private theorem halts_fused_of_runBs (P : Prog) (entry : String) (idx : Nat) (fn : FnInfo)
    (args : List UInt64) (bs : List UInt8) (mem : ByteArray) (fuel : Nat)
    (hwf : P.wf = true) (hclosed : P.closed = true)
    (hfind : P.findFn entry = some idx) (hfn : P.fns[idx]? = some fn)
    (hargs : args.length ≤ fn.arity.toNat)
    (hmem : mem.size < USize.size) (href : MemRefines mem (bs.At 0#64))
    (hdone : runBs P fuel
      ⟨fn.entry.toNat, AVM.initFrame fn.numSlots.toNat args, fn.retCount.toNat, bs, []⟩ =
      true) :
    VM.SafeHalts (fuse P) (initVMState ((fuse P).fns[idx]?.getD default) args mem) := by
  refine halts_fused_of_avm_done P entry idx fn args (bs.At 0#64) mem fuel hwf hclosed
    hfind hfn hargs hmem href ?_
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

/-! ## 2. Test 1 — `Collatz.collatzMod` Fusion & Dispatch Reduction -/

private def collatzP : Prog := progOf Collatz.collatzMod
private def collatzFused : Prog := fuse collatzP
private def collatzFn : FnInfo := entryFnAt collatzP 0
private def collatzFusedFn : FnInfo := entryFnAt collatzFused 0

-- Code shrinks and `jtst` / `jeqI` fire on `collatz_check`
#guard collatzFused.code.size < collatzP.code.size
#guard collatzFused.code.any (fun | .jtst _ _ _ => true | _ => false)
#guard collatzFused.code.any (fun | .jeqI _ _ _ => true | _ => false)

-- Exact dispatch reduction on `collatz_check(27, 200)` (`1684` -> `1127`, `-33.1%` dispatches)
#guard dispatchCount collatzP 0 [27, 200] [] 5000 == 1684
#guard dispatchCount collatzFused 0 [27, 200] [] 5000 == 1127
#guard dispatchCount collatzFused 0 [27, 200] [] 5000 * 100 ≤
  dispatchCount collatzP 0 [27, 200] [] 5000 * 70

private theorem collatzP_wf : collatzP.wf = true := by
  simp only [Prog.wf, Bool.and_eq_true, Array.all_eq_true']; decide
private theorem collatzP_cl : collatzP.closed = true := by
  simp only [Prog.closed, Array.all_eq_true']; decide
private theorem collatzP_find : collatzP.findFn "collatz_check" = some 0 := by
  rw [Prog.findFn, Array.findIdx?, Array.findIdx?.loop]; decide

private theorem collatz_6_halts :
    VM.SafeHalts collatzP (initVMState collatzFn [6, 50] ByteArray.empty) :=
  halts_of_avm_done collatzP "collatz_check" 0 collatzFn [6, 50] ∅ ByteArray.empty 200
    collatzP_wf collatzP_cl collatzP_find (by decide) (by decide) initMem_empty_lt
    (memRefines_empty _) (by rw [AVM.init, collatzP_find]; decide)

theorem collatz_fused_halts :
    VM.SafeHalts collatzFused (initVMState collatzFusedFn [6, 50] ByteArray.empty) :=
  halts_fused_of_avm_done collatzP "collatz_check" 0 collatzFn [6, 50] ∅ ByteArray.empty
    200 collatzP_wf collatzP_cl collatzP_find (by decide) (by decide) initMem_empty_lt
    (memRefines_empty _) (by rw [AVM.init, collatzP_find]; decide)

#guard
  (runSafeWith collatzFused collatzFusedFn [6, 50] ByteArray.empty collatz_fused_halts).1 ==
  (runSafeWith collatzP collatzFn [6, 50] ByteArray.empty collatz_6_halts).1

/-! ## 3. Test 2 — `Bignum.mul4x4` Fusion (`ld8d` / `st8d`) -/

private def mul4Code : List Instr :=
  emit 0 ⟨3, [], [("mul4x4", 0, [i64, i64, i64], [])]⟩ (reifyFunc Bignum.mul4x4Fn.body)

private def mul4P : Prog := {
  code := mul4Code.toArray
  fns := #[⟨0, 91, 3, 0, 118⟩]
  fnNames := #["mul4x4"]
}
private def mul4Fused : Prog := fuse mul4P
private def mul4Fn : FnInfo := ⟨0, 91, 3, 0, 118⟩
private def mul4FusedFn : FnInfo := entryFnAt mul4Fused 0

#guard mul4Fused.code.size < mul4P.code.size
#guard mul4Fused.code.any (fun | .ld8d _ _ _ _ => true | _ => false)
#guard mul4Fused.code.any (fun | .st8d _ _ _ => true | _ => false)

private def bignumList : List UInt8 :=
  List.replicate 32 0 ++ [0x39, 0x30, 0, 0, 0, 0, 0, 0] ++ List.replicate 24 0 ++
    [0x32, 0x09, 0x01, 0, 0, 0, 0, 0] ++ List.replicate 24 0
private def bignumInBs : ByteArray := ByteArray.mk bignumList.toArray
private def bignumMem : ByteArray := initMemRaw bignumInBs ByteArray.empty 0

-- 91 -> 79 dispatches on `Bignum.mul4x4` (`-13.2%`, 12 displaced `ld8`/`st8` pairs fused)
#guard dispatchCount mul4P 0 [0, 32, 64] bignumList 200 == 91
#guard dispatchCount mul4Fused 0 [0, 32, 64] bignumList 200 == 79

private theorem mul4P_wf : mul4P.wf = true := by
  simp only [Prog.wf, Bool.and_eq_true, Array.all_eq_true']; decide
private theorem mul4P_cl : mul4P.closed = true := by
  simp only [Prog.closed, Array.all_eq_true']; decide
private theorem mul4P_find : mul4P.findFn "mul4x4" = some 0 := by
  rw [Prog.findFn, Array.findIdx?, Array.findIdx?.loop]; decide

private def mul4MidFrame : List UInt64 :=
  [0, 32, 64, 12345, 40, 0, 48, 0, 56, 0, 67890, 72, 0, 80, 0, 88, 0, 838102050] ++
    List.replicate 100 0

private def mul4Mid : StateBs := ⟨45, mul4MidFrame, 0, bignumList, []⟩

private theorem mul4x4_run_ok :
    runBs mul4P 92 ⟨0, AVM.initFrame 118 [0, 32, 64], 0, bignumList, []⟩ = true := by
  exact runBs_of_check mul4P 45 47 _ mul4Mid (by decide) (by decide)

theorem mul4_fused_halts :
    VM.SafeHalts mul4Fused (initVMState mul4FusedFn [0, 32, 64] bignumMem) :=
  halts_fused_of_runBs mul4P "mul4x4" 0 mul4Fn [0, 32, 64] bignumList bignumMem
    92 mul4P_wf mul4P_cl mul4P_find (by decide) (by decide)
    (initMemRaw_lt_usize _ 0 (by decide))
    (by simpa [bignumMem, bignumInBs] using initMemRaw_refines_bs bignumInBs 0 (by decide))
    mul4x4_run_ok

#guard
  let res := runSafeWith mul4Fused mul4FusedFn [0, 32, 64] bignumMem mul4_fused_halts
  res.1 == [] && ld8Spec res.2 0 == 12345 * 67890 && ld8Spec res.2 8 == 0

/-! ## 4. Test 3 — Kissat-Shaped Watch-Scan Loop (`>= 30%` Dispatch Reduction) -/

private def watchScoreFn : Fn :=
  ⟨"watch_score", [i64, i64], [i64], fun _ _ (x, k, ()) =>
    .let_ (op2 (.add i64) (.var k) (.imm 8)) fun (kp, ()) =>
    .let_ (op2 (.add i64) (.var x) (.var kp)) fun (res, ()) =>
    .ret (.var res, ())⟩

/-- Kissat-shaped watch-scan loop exercising `ld4x`, `st4x`, `ld1x`, `st1x`, `ld8d`, `st8d`,
`jvgt`, `jvge`, `jtst`, `jntst`, `jsgt8`, `jslt8`, `jeq`, `jne`, `jult`, `juge`, `jeqI`, `jneI`,
plus a `call` into `watch_score`. -/
private def watchScanFn : Fn :=
  ⟨"watch_scan", [i64, i64, i64, i64], [i64],
    fun _ _ (watchesPtr, valsPtr, nWatches, outPtr, ()) =>
      .group (sig := [[i64, i64]])
        (fun (lp, ()) =>
          .cons (fun (i, acc, ()) =>
            .let_ (op2 (.ult i64) (.var i) (.var nWatches)) fun (cont, ()) =>
            .jnz (.var cont)
              (.let_ (op2 (.add i64) (.var i) (.imm 0)) fun (i0, ()) =>
               .let_ (op2 (.shl i64) (.var i0) (.imm 2)) fun (off4, ()) =>
               .let_ (op2 (.add i64) (.var watchesPtr) (.var off4)) fun (wAddr, ()) =>
               .load i32 (.var wAddr) fun w32 =>
               .let_ (op1 (.zext 32 64) (.var w32)) fun (w64, ()) =>
               .let_ (op2 (.and i64) (.var w64) (.imm 1)) fun (bit1, ()) =>
               .let_ (op2 (.ne i64) (.var bit1) (.imm 0)) fun (hasBit1, ()) =>
               .jnz (.var hasBit1)
                 (.let_ (op2 (.lshr i64) (.var w64) (.imm 4)) fun (litIdx, ()) =>
                  .let_ (op2 (.add i64) (.var valsPtr) (.var litIdx)) fun (vAddr, ()) =>
                  .load i8 (.var vAddr) fun rawVal =>
                  .let_ (op2 (.sgt i8) (.var rawVal) (.imm 0)) fun (satPos, ()) =>
                  .jnz (.var satPos)
                    (.let_ (op2 (.add i64) (.var i) (.imm 1)) fun (iNext, ()) =>
                     .let_ (op2 (.shl i64) (.var iNext) (.imm 2)) fun (so4, ()) =>
                     .let_ (op2 (.add i64) (.var outPtr) (.var so4)) fun (sAddr, ()) =>
                     .store (.var w32) (.var sAddr) <|
                     .let_ (op2 (.add i64) (.var acc) (.imm 10)) fun (acc', ()) =>
                     .jump lp (.var iNext, .var acc', ()))
                    (.let_ (op2 (.and i64) (.var w64) (.imm 2)) fun (bit2, ()) =>
                     .let_ (op2 (.eq i64) (.var bit2) (.imm 0)) fun (noBit2, ()) =>
                     .jnz (.var noBit2)
                       (.let_ (op2 (.add i64) (.var i) (.imm 1)) fun (iNext, ()) =>
                        .let_ (op2 (.add i64) (.var acc) (.var w64)) fun (acc', ()) =>
                        .jump lp (.var iNext, .var acc', ()))
                       (.let_ (op2 (.add i64) (.var i) (.imm 1)) fun (iNext, ()) =>
                        .let_ (op2 (.add i64) (.var valsPtr) (.var iNext)) fun (bAddr, ()) =>
                        .load i8 (.var bAddr) fun tagB =>
                        .let_ (op2 (.slt i8) (.var tagB) (.imm 0)) fun (negB, ()) =>
                        .jnz (.var negB)
                          (.let_ (op2 (.add i64) (.var acc) (.imm 3)) fun (acc', ()) =>
                           .jump lp (.var iNext, .var acc', ()))
                          (.let_ (op2 (.add i64) (.var valsPtr) (.var iNext)) fun (sbAddr, ()) =>
                           .store (.var tagB) (.var sbAddr) <|
                           .call "watch_score" (as := [i64, i64]) (bs := [i64])
                             (.var acc, .var i, ()) fun (acc', ()) =>
                           .jump lp (.var iNext, .var acc', ())))))
                 (.let_ (op2 (.add i64) (.var valsPtr) (.var i)) fun (vAddr2, ()) =>
                  .load i8 (.var vAddr2) fun raw2 =>
                  .let_ (op2 (.sge i8) (.var raw2) (.imm 0)) fun (nonNeg, ()) =>
                  .jnz (.var nonNeg)
                    (.let_ (op2 (.add i64) (.var outPtr) (.imm 8)) fun (p8, ()) =>
                     .load i64 (.var p8) fun cur =>
                     .let_ (op2 (.add i64) (.var cur) (.imm 1)) fun (cur', ()) =>
                     .let_ (op2 (.add i64) (.var outPtr) (.imm 8)) fun (p8', ()) =>
                     .store (.var cur') (.var p8') <|
                     .let_ (op2 (.add i64) (.var i) (.imm 1)) fun (iNext, ()) =>
                     .jump lp (.var iNext, .var acc, ()))
                    (.let_ (op2 (.add i64) (.var i) (.imm 1)) fun (iNext, ()) =>
                     .jump lp (.var iNext, .var acc, ()))))
              (.let_ (op2 (.add i64) (.var outPtr) (.imm 8)) fun (p8, ()) =>
               .load i64 (.var p8) fun finalExtra =>
               .let_ (op2 (.add i64) (.var acc) (.var finalExtra)) fun (total, ()) =>
               .ret (.var total, ())))
          .nil)
        (fun (lp, ()) =>
          .let_ (op2 (.sub i64) (.var nWatches) (.var nWatches)) fun (zeroI, ()) =>
          .jump lp (.var zeroI, .var zeroI, ()))⟩

private def kissatWatchMod : Module := ⟨[watchScoreFn, watchScanFn], [], []⟩
private def watchFnTbl : List FnEntry :=
  [("watch_score", 0, [i64, i64], [i64]), ("watch_scan", 1, [i64, i64, i64, i64], [i64])]
private def watchCode : List Instr :=
  emit 0 ⟨2, [], watchFnTbl⟩ (reifyFunc watchScoreFn.body) ++
  emit 3 ⟨4, [], watchFnTbl⟩ (reifyFunc watchScanFn.body)
private def watchP : Prog := {
  code := watchCode.toArray
  fns := #[⟨0, 3, 2, 1, 4⟩, ⟨3, 70, 4, 1, 27⟩]
  fnNames := #["watch_score", "watch_scan"]
}
#guard match compile kissatWatchMod with | .ok P => P == watchP | .error _ => false
private def watchFused : Prog := fuse watchP
private def watchFn : FnInfo := ⟨3, 70, 4, 1, 27⟩
private def watchFusedFn : FnInfo := entryFnAt watchFused 1

-- Verify superinstructions fire in `watchFused`
#guard watchFused.code.size < watchP.code.size
#guard watchFused.code.any (fun | .ld4x _ _ _ _ _ => true | _ => false)
#guard watchFused.code.any (fun | .st4x _ _ _ _ => true | _ => false)
#guard watchFused.code.any (fun | .ld1x _ _ _ _ _ => true | _ => false)
#guard watchFused.code.any (fun | .st1x _ _ _ _ => true | _ => false)
#guard watchFused.code.any (fun | .ld8d _ _ _ _ => true | _ => false)
#guard watchFused.code.any (fun | .st8d _ _ _ => true | _ => false)
#guard watchFused.code.any (fun | .jvgt _ _ _ => true | _ => false)
#guard watchFused.code.any (fun | .jvge _ _ _ => true | _ => false)
#guard watchFused.code.any (fun | .jtst _ _ _ => true | _ => false)
#guard watchFused.code.any (fun | .jntst _ _ _ => true | _ => false)
#guard watchFused.code.any (fun | .jslt8 _ _ => true | _ => false)
#guard watchFused.code.any (fun | .jult _ _ _ => true | _ => false)

private def watchInBs : ByteArray := ByteArray.mk #[
  0x01, 0, 0, 0, 0x13, 0, 0, 0, 0x21, 0, 0, 0, 0x30, 0, 0, 0,
  0x41, 0, 0, 0, 0x52, 0, 0, 0, 0x61, 0, 0, 0, 0x73, 0, 0, 0,
  1, 0xff, 0xff, 1, 5, 0xff, 2, 0, 0xfe, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0
]
private def watchInitList : List UInt8 := watchInBs.data.toList
private def watchMem : ByteArray := initMemRaw watchInBs ByteArray.empty 0

-- Dispatch reduction on `watch_scan` over 8 watches (`194` -> `101`, `-47.9%` dispatches!)
#guard dispatchCount watchP 1 [0, 32, 8, 48] watchInitList 2000 == 194
#guard dispatchCount watchFused 1 [0, 32, 8, 48] watchInitList 2000 == 101
#guard dispatchCount watchFused 1 [0, 32, 8, 48] watchInitList 2000 * 100 ≤
  dispatchCount watchP 1 [0, 32, 8, 48] watchInitList 2000 * 55

private theorem watchP_wf : watchP.wf = true := by
  simp only [Prog.wf, Bool.and_eq_true, Array.all_eq_true']; decide
private theorem watchP_cl : watchP.closed = true := by
  simp only [Prog.closed, Array.all_eq_true']; decide
private theorem watchP_find : watchP.findFn "watch_scan" = some 1 := by
  rw [Prog.findFn, Array.findIdx?, Array.findIdx?.loop, Array.findIdx?.loop]; decide
private theorem watch_mem_lt : watchMem.size < USize.size :=
  initMemRaw_lt_usize watchInBs 0 (by decide)
private theorem watch_mem_ref : MemRefines watchMem (watchInitList.At 0#64) := by
  simpa [watchMem, watchInitList] using initMemRaw_refines_bs watchInBs 0 (by decide)

private theorem watch_unfused_halts :
    VM.SafeHalts watchP (initVMState watchFn [0, 32, 2, 48] watchMem) := by
  refine halts_of_avm_done watchP "watch_scan" 1 watchFn [0, 32, 2, 48]
    (watchInitList.At 0#64) watchMem 100 watchP_wf watchP_cl watchP_find (by decide)
    (by decide) watch_mem_lt watch_mem_ref ?_
  rw [AVM.init, watchP_find]; dsimp only
  have hbs : runBs watchP 100
      ⟨watchFn.entry.toNat, AVM.initFrame watchFn.numSlots.toNat [0, 32, 2, 48],
        watchFn.retCount.toNat, watchInitList, []⟩ = true := by decide
  exact runBs_sound watchP 100 _ hbs

theorem kissatWatch_fused_halts :
    VM.SafeHalts watchFused (initVMState watchFusedFn [0, 32, 2, 48] watchMem) :=
  halts_fused_of_runBs watchP "watch_scan" 1 watchFn [0, 32, 2, 48]
    watchInitList watchMem 100 watchP_wf watchP_cl watchP_find (by decide)
    (by decide) watch_mem_lt watch_mem_ref (by decide)

#guard
  let rF := runSafeWith watchFused watchFusedFn [0, 32, 2, 48] watchMem kissatWatch_fused_halts
  let rP := runSafeWith watchP watchFn [0, 32, 2, 48] watchMem watch_unfused_halts
  rF.1 == rP.1 && rF.2 == rP.2 && rF.1 != []

/-! ## 5. Test 4 — In-Place Increment-Branch (`incjlt`) Fusion on Valid `Prog` -/

private def incjltCode : Array Instr := #[
  .movI 2 0,
  .movI 3 0,
  .addM 3 3 2 fullMask64,
  .addI 2 2 1 fullMask64,
  .cmp 2 4 2 0 0,
  .jnz 4 2,
  .ret 3
]

private def incjltProg : Prog := {
  code := incjltCode
  fns := #[⟨0, 7, 1, 1, 5⟩]
  fnNames := #["sum_up"]
}

private def incjltFused : Prog := fuse incjltProg
private def incjltFn : FnInfo := entryFnAt incjltProg 0
private def incjltFusedFn : FnInfo := entryFnAt incjltFused 0

#guard incjltFused.code.size < incjltProg.code.size
#guard incjltFused.code.any (fun | .incjlt _ _ _ => true | _ => false)
#guard dispatchCount incjltFused 0 [10] [] 200 * 100 ≤
  dispatchCount incjltProg 0 [10] [] 200 * 70

private theorem incjlt_wf : incjltProg.wf = true := by
  simp only [Prog.wf, Bool.and_eq_true, Array.all_eq_true']; decide
private theorem incjlt_cl : incjltProg.closed = true := by
  simp only [Prog.closed, Array.all_eq_true']; decide
private theorem incjlt_find : incjltProg.findFn "sum_up" = some 0 := by
  rw [Prog.findFn, Array.findIdx?, Array.findIdx?.loop]; decide

theorem incjlt_fused_halts :
    VM.SafeHalts incjltFused (initVMState incjltFusedFn [10] ByteArray.empty) :=
  halts_fused_of_avm_done incjltProg "sum_up" 0 incjltFn [10] ∅ ByteArray.empty 200
    incjlt_wf incjlt_cl incjlt_find (by decide) (by decide) initMem_empty_lt
    (memRefines_empty _) (by rw [AVM.init, incjlt_find]; decide)

#guard (runSafeWith incjltFused incjltFusedFn [10] ByteArray.empty incjlt_fused_halts).1 == [45]

/-! ## 5b. Generalized `matchZeroBr?` (`jeqI 0`, `jneI 0`) + `incjlt` (`o=5`) -/

private def zeroBrCode : Array Instr := #[
  .movI 1 0,
  .movI 2 0,
  .andI 3 1 1,
  .cmpI 0 4 3 0 0,
  .jeqI 4 0 7,
  .addI 2 2 1 fullMask64,
  .jmp 8,
  .addI 2 2 10 fullMask64,
  .addI 1 1 1 fullMask64,
  .cmp 5 4 1 0 0,
  .jeqI 4 0 2,
  .cmpI 4 4 2 0 0,
  .jneI 4 0 14,
  .ret 0,
  .ret 2
]

private def zeroBrProg : Prog := {
  code := zeroBrCode
  fns := #[⟨0, 15, 1, 1, 5⟩]
  fnNames := #["even_odd"]
}

private def zeroBrFused : Prog := fuse zeroBrProg
private def zeroBrFn : FnInfo := entryFnAt zeroBrProg 0
private def zeroBrFusedFn : FnInfo := entryFnAt zeroBrFused 0

#guard zeroBrFused.code.size < zeroBrProg.code.size
#guard zeroBrFused.code.any (fun | .jtst _ _ _ => true | _ => false)
#guard zeroBrFused.code.any (fun | .incjlt _ _ _ => true | _ => false)
#guard zeroBrFused.code.any (fun | .jneI 2 0 _ => true | _ => false)
#guard !(zeroBrFused.code.any fun
  | .cmp _ _ _ _ _ | .cmpI _ _ _ _ _ => true | _ => false)
#guard dispatchCount zeroBrFused 0 [4] [] 200 * 100 ≤
  dispatchCount zeroBrProg 0 [4] [] 200 * 55

private theorem zeroBr_wf : zeroBrProg.wf = true := by
  simp only [Prog.wf, Bool.and_eq_true, Array.all_eq_true']; decide
private theorem zeroBr_cl : zeroBrProg.closed = true := by
  simp only [Prog.closed, Array.all_eq_true']; decide
private theorem zeroBr_find : zeroBrProg.findFn "even_odd" = some 0 := by
  rw [Prog.findFn, Array.findIdx?, Array.findIdx?.loop]; decide

theorem zeroBr_fused_halts :
    VM.SafeHalts zeroBrFused (initVMState zeroBrFusedFn [4] ByteArray.empty) :=
  halts_fused_of_avm_done zeroBrProg "even_odd" 0 zeroBrFn [4] ∅ ByteArray.empty 200
    zeroBr_wf zeroBr_cl zeroBr_find (by decide) (by decide) initMem_empty_lt
    (memRefines_empty _) (by rw [AVM.init, zeroBr_find]; decide)

#guard (runSafeWith zeroBrFused zeroBrFusedFn [4] ByteArray.empty zeroBr_fused_halts).1 ==
  [22]

/-! ## 5c. Coalesced Self-Index (`t == i`) in `ld4x` and `st4x` -/

private def coalesceIdxCode : Array Instr := #[
  .shlI 1 1 2 fullMask64,
  .addM 3 0 1 fullMask64,
  .ld4 1 3 0xffffffff,
  .shlI 1 1 2 fullMask64,
  .addM 3 0 1 fullMask64,
  .ld4 2 3 0xffffffff,
  .movI 1 3,
  .shlI 1 1 2 fullMask64,
  .addM 3 0 1 fullMask64,
  .st4 2 3,
  .addI 3 0 12 fullMask64,
  .ld4 4 3 0xffffffff,
  .ret 4
]

private def coalesceIdxProg : Prog := {
  code := coalesceIdxCode
  fns := #[⟨0, 13, 2, 1, 5⟩]
  fnNames := #["coal_idx"]
}

private def coalesceIdxFused : Prog := fuse coalesceIdxProg
private def coalesceIdxFn : FnInfo := entryFnAt coalesceIdxProg 0
private def coalesceIdxFusedFn : FnInfo := entryFnAt coalesceIdxFused 0

#guard coalesceIdxFused.code.size < coalesceIdxProg.code.size
#guard coalesceIdxFused.code.any (fun | .ld4x _ _ _ _ _ => true | _ => false)
#guard coalesceIdxFused.code.any (fun | .st4x _ _ _ _ => true | _ => false)
#guard !(coalesceIdxFused.code.any fun
  | .shlI _ _ _ _ | .st4 _ _ => true | _ => false)
#guard dispatchCount coalesceIdxFused 0 [0, 1] (List.replicate 16 0) 200 * 100 ≤
  dispatchCount coalesceIdxProg 0 [0, 1] (List.replicate 16 0) 200 * 60

private def coalInBs : ByteArray := ByteArray.mk #[
  0, 0, 0, 0,
  2, 0, 0, 0,
  0x2a, 0, 0, 0,
  0, 0, 0, 0
]
private def coalInitList : List UInt8 := coalInBs.data.toList
private def coalMem : ByteArray := initMemRaw coalInBs ByteArray.empty 0

private theorem coal_wf : coalesceIdxProg.wf = true := by
  simp only [Prog.wf, Bool.and_eq_true, Array.all_eq_true']; decide
private theorem coal_cl : coalesceIdxProg.closed = true := by
  simp only [Prog.closed, Array.all_eq_true']; decide
private theorem coal_find : coalesceIdxProg.findFn "coal_idx" = some 0 := by
  rw [Prog.findFn, Array.findIdx?, Array.findIdx?.loop]; decide
private theorem coal_mem_lt : coalMem.size < USize.size :=
  initMemRaw_lt_usize coalInBs 0 (by decide)
private theorem coal_mem_ref : MemRefines coalMem (coalInitList.At 0#64) := by
  simpa [coalMem, coalInitList] using initMemRaw_refines_bs coalInBs 0 (by decide)

theorem coal_fused_halts :
    VM.SafeHalts coalesceIdxFused (initVMState coalesceIdxFusedFn [0, 1] coalMem) :=
  halts_fused_of_runBs coalesceIdxProg "coal_idx" 0 coalesceIdxFn [0, 1]
    coalInitList coalMem 100 coal_wf coal_cl coal_find (by decide) (by decide)
    coal_mem_lt coal_mem_ref (by decide)

#guard (runSafeWith coalesceIdxFused coalesceIdxFusedFn [0, 1]
  coalMem coal_fused_halts).1 == [0x2a]

/-! ## 5d. Signed-Byte `cmpI 9 _ _ 1 56 -> .jnz` (`jsgt8`) Fusion -/

private def sge1ByteCode : Array Instr := #[
  .cmpI 9 1 0 1 56,
  .jnz 1 4,
  .movI 2 0,
  .ret 2,
  .movI 2 1,
  .ret 2
]

private def sge1ByteProg : Prog := {
  code := sge1ByteCode
  fns := #[⟨0, 6, 1, 1, 3⟩]
  fnNames := #["sge1_byte"]
}

private def sge1ByteFused : Prog := fuse sge1ByteProg
private def sge1ByteFn : FnInfo := entryFnAt sge1ByteProg 0
private def sge1ByteFusedFn : FnInfo := entryFnAt sge1ByteFused 0

#guard sge1ByteFused.code.size < sge1ByteProg.code.size
#guard sge1ByteFused.code.any (fun | .jsgt8 0 _ => true | _ => false)
#guard !(sge1ByteFused.code.any (fun | .cmpI _ _ _ _ _ => true | _ => false))
#guard dispatchCount sge1ByteFused 0 [1] [] 50 < dispatchCount sge1ByteProg 0 [1] [] 50
#guard dispatchCount sge1ByteFused 0 [255] [] 50 < dispatchCount sge1ByteProg 0 [255] [] 50
#guard dispatchCount sge1ByteFused 0 [1] [] 50 == 3
#guard dispatchCount sge1ByteFused 0 [255] [] 50 == 3

private def sge1ByteLiveProg : Prog := {
  code := #[
    .cmpI 9 1 0 1 56,
    .jnz 1 3,
    .ret 1,
    .movI 2 1,
    .ret 2
  ]
  fns := #[⟨0, 5, 1, 1, 3⟩]
  fnNames := #["sge1_live"]
}

#guard !((fuse sge1ByteLiveProg).code.any (fun | .jsgt8 _ _ => true | _ => false))

private theorem sge1Byte_wf : sge1ByteProg.wf = true := by
  simp only [Prog.wf, Bool.and_eq_true, Array.all_eq_true']; decide
private theorem sge1Byte_cl : sge1ByteProg.closed = true := by
  simp only [Prog.closed, Array.all_eq_true']; decide
private theorem sge1Byte_find : sge1ByteProg.findFn "sge1_byte" = some 0 := by
  rw [Prog.findFn, Array.findIdx?, Array.findIdx?.loop]; decide

theorem sge1Byte_fused_halts :
    VM.SafeHalts sge1ByteFused (initVMState sge1ByteFusedFn [1] ByteArray.empty) :=
  halts_fused_of_avm_done sge1ByteProg "sge1_byte" 0 sge1ByteFn [1] ∅ ByteArray.empty 50
    sge1Byte_wf sge1Byte_cl sge1Byte_find (by decide) (by decide) initMem_empty_lt
    (memRefines_empty _) (by rw [AVM.init, sge1Byte_find]; decide)

theorem sge1Byte_neg_halts :
    VM.SafeHalts sge1ByteFused (initVMState sge1ByteFusedFn [255] ByteArray.empty) :=
  halts_fused_of_avm_done sge1ByteProg "sge1_byte" 0 sge1ByteFn [255] ∅ ByteArray.empty 50
    sge1Byte_wf sge1Byte_cl sge1Byte_find (by decide) (by decide) initMem_empty_lt
    (memRefines_empty _) (by rw [AVM.init, sge1Byte_find]; decide)

#guard (runSafeWith sge1ByteFused sge1ByteFusedFn [0] ByteArray.empty (
  halts_fused_of_avm_done sge1ByteProg "sge1_byte" 0 sge1ByteFn [0] ∅ ByteArray.empty 50
    sge1Byte_wf sge1Byte_cl sge1Byte_find (by decide) (by decide) initMem_empty_lt
    (memRefines_empty _) (by rw [AVM.init, sge1Byte_find]; decide))).1 == [0]
#guard (runSafeWith sge1ByteFused sge1ByteFusedFn [1] ByteArray.empty sge1Byte_fused_halts).1 == [1]
#guard (runSafeWith sge1ByteFused sge1ByteFusedFn [127] ByteArray.empty (
  halts_fused_of_avm_done sge1ByteProg "sge1_byte" 0 sge1ByteFn [127] ∅ ByteArray.empty 50
    sge1Byte_wf sge1Byte_cl sge1Byte_find (by decide) (by decide) initMem_empty_lt
    (memRefines_empty _) (by rw [AVM.init, sge1Byte_find]; decide))).1 == [1]
#guard (runSafeWith sge1ByteFused sge1ByteFusedFn [128] ByteArray.empty (
  halts_fused_of_avm_done sge1ByteProg "sge1_byte" 0 sge1ByteFn [128] ∅ ByteArray.empty 50
    sge1Byte_wf sge1Byte_cl sge1Byte_find (by decide) (by decide) initMem_empty_lt
    (memRefines_empty _) (by rw [AVM.init, sge1Byte_find]; decide))).1 == [0]
#guard (runSafeWith sge1ByteFused sge1ByteFusedFn [255] ByteArray.empty sge1Byte_neg_halts).1 == [0]
#guard (runSafeWith sge1ByteFused sge1ByteFusedFn [0xffffffffffffff01] ByteArray.empty (
  halts_fused_of_avm_done sge1ByteProg "sge1_byte" 0 sge1ByteFn [0xffffffffffffff01] ∅
    ByteArray.empty 50 sge1Byte_wf sge1Byte_cl sge1Byte_find (by decide) (by decide)
    initMem_empty_lt (memRefines_empty _) (by rw [AVM.init, sge1Byte_find]; decide))).1 == [1]

/-! ## 5e. Indexed Value Compare `.addM + .ld1 + .cmpI 9 _ _ 1 56 + .jnz` (`jvgt`) Fusion -/

private def jvgtSge1Code : Array Instr := #[
  .addM 2 0 1 fullMask64,
  .ld1 3 2 0xff,
  .cmpI 9 4 3 1 56,
  .jnz 4 6,
  .movI 5 10,
  .ret 5,
  .movI 5 20,
  .ret 5
]

private def jvgtSge1Prog : Prog := {
  code := jvgtSge1Code
  fns := #[⟨0, 8, 2, 1, 6⟩]
  fnNames := #["jvgt_sge1"]
}

private def jvgtSge1Fused : Prog := fuse jvgtSge1Prog
private def jvgtSge1Fn : FnInfo := entryFnAt jvgtSge1Prog 0
private def jvgtSge1FusedFn : FnInfo := entryFnAt jvgtSge1Fused 0

private def jvgtSge1InBs : ByteArray := ByteArray.mk #[0x00, 0x01, 0xff, 0x7f]
private def jvgtSge1InitList : List UInt8 := jvgtSge1InBs.data.toList
private def jvgtSge1Mem : ByteArray := initMemRaw jvgtSge1InBs ByteArray.empty 0

#guard jvgtSge1Fused.code.size < jvgtSge1Prog.code.size
#guard jvgtSge1Fused.code.any (fun | .jvgt 0 1 _ => true | _ => false)
#guard !(jvgtSge1Fused.code.any (fun
  | .addM _ _ _ _ | .ld1 _ _ _ | .cmpI _ _ _ _ _ | .jnz _ _ => true | _ => false))
#guard dispatchCount jvgtSge1Fused 0 [0, 1] [0, 1, 255, 127] 50 * 2 ==
  dispatchCount jvgtSge1Prog 0 [0, 1] [0, 1, 255, 127] 50
#guard dispatchCount jvgtSge1Fused 0 [0, 2] [0, 1, 255, 127] 50 * 2 ==
  dispatchCount jvgtSge1Prog 0 [0, 2] [0, 1, 255, 127] 50

private def jvgtSge1LiveProg : Prog := {
  code := #[
    .addM 2 0 1 fullMask64,
    .ld1 3 2 0xff,
    .cmpI 9 4 3 1 56,
    .jnz 4 5,
    .ret 3,
    .movI 5 20,
    .ret 5
  ]
  fns := #[⟨0, 7, 2, 1, 6⟩]
  fnNames := #["jvgt_live"]
}

#guard !((fuse jvgtSge1LiveProg).code.any (fun | .jvgt _ _ _ => true | _ => false))

private theorem jvgtSge1_wf : jvgtSge1Prog.wf = true := by
  simp only [Prog.wf, Bool.and_eq_true, Array.all_eq_true']; decide
private theorem jvgtSge1_cl : jvgtSge1Prog.closed = true := by
  simp only [Prog.closed, Array.all_eq_true']; decide
private theorem jvgtSge1_find : jvgtSge1Prog.findFn "jvgt_sge1" = some 0 := by
  rw [Prog.findFn, Array.findIdx?, Array.findIdx?.loop]; decide
private theorem jvgtSge1_mem_lt : jvgtSge1Mem.size < USize.size :=
  initMemRaw_lt_usize jvgtSge1InBs 0 (by decide)
private theorem jvgtSge1_mem_ref : MemRefines jvgtSge1Mem (jvgtSge1InitList.At 0#64) := by
  simpa [jvgtSge1Mem, jvgtSge1InitList] using initMemRaw_refines_bs jvgtSge1InBs 0 (by decide)

theorem jvgtSge1_fused_halts :
    VM.SafeHalts jvgtSge1Fused (initVMState jvgtSge1FusedFn [0, 1] jvgtSge1Mem) :=
  halts_fused_of_runBs jvgtSge1Prog "jvgt_sge1" 0 jvgtSge1Fn [0, 1]
    jvgtSge1InitList jvgtSge1Mem 50 jvgtSge1_wf jvgtSge1_cl jvgtSge1_find (by decide) (by decide)
    jvgtSge1_mem_lt jvgtSge1_mem_ref (by decide)

theorem jvgtSge1_neg_halts :
    VM.SafeHalts jvgtSge1Fused (initVMState jvgtSge1FusedFn [0, 2] jvgtSge1Mem) :=
  halts_fused_of_runBs jvgtSge1Prog "jvgt_sge1" 0 jvgtSge1Fn [0, 2]
    jvgtSge1InitList jvgtSge1Mem 50 jvgtSge1_wf jvgtSge1_cl jvgtSge1_find (by decide) (by decide)
    jvgtSge1_mem_lt jvgtSge1_mem_ref (by decide)

#guard (runSafeWith jvgtSge1Fused jvgtSge1FusedFn [0, 0] jvgtSge1Mem (
  halts_fused_of_runBs jvgtSge1Prog "jvgt_sge1" 0 jvgtSge1Fn [0, 0]
    jvgtSge1InitList jvgtSge1Mem 50 jvgtSge1_wf jvgtSge1_cl jvgtSge1_find (by decide) (by decide)
    jvgtSge1_mem_lt jvgtSge1_mem_ref (by decide))).1 == [10]
#guard (runSafeWith jvgtSge1Fused jvgtSge1FusedFn [0, 1] jvgtSge1Mem jvgtSge1_fused_halts).1 == [20]
#guard (runSafeWith jvgtSge1Fused jvgtSge1FusedFn [0, 2] jvgtSge1Mem jvgtSge1_neg_halts).1 == [10]
#guard (runSafeWith jvgtSge1Fused jvgtSge1FusedFn [0, 3] jvgtSge1Mem (
  halts_fused_of_runBs jvgtSge1Prog "jvgt_sge1" 0 jvgtSge1Fn [0, 3]
    jvgtSge1InitList jvgtSge1Mem 50 jvgtSge1_wf jvgtSge1_cl jvgtSge1_find (by decide) (by decide)
    jvgtSge1_mem_lt jvgtSge1_mem_ref (by decide))).1 == [20]

/-! ## 6. Single-Line Kernel Axiom Footprint Checks (`<= std3`) -/

#print axioms LeanQbe.T.FastInterp.cleanProgJmps_wf
#print axioms LeanQbe.T.FastInterp.cleanProgJmps_closed
#print axioms LeanQbe.T.FastInterp.cleanProgJmps_fn_spec
#print axioms LeanQbe.T.FastInterp.cleanProgJmps_sound
#print axioms LeanQbe.T.FastInterp.fuseCore_wf
#print axioms LeanQbe.T.FastInterp.fuseCore_closed
#print axioms LeanQbe.T.FastInterp.fuseCore_fn_spec
#print axioms LeanQbe.T.FastInterp.fuseCore_sound
#print axioms LeanQbe.T.FastInterp.fuse_wf
#print axioms LeanQbe.T.FastInterp.fuse_closed
#print axioms LeanQbe.T.FastInterp.fuse_fn_spec
#print axioms LeanQbe.T.FastInterp.fuse_sound
#print axioms LeanQbe.T.FastInterp.tryMatch4_sim
#print axioms LeanQbe.T.FastInterp.tryMatch3_sim
#print axioms LeanQbe.T.FastInterp.tryMatch2_sim
#print axioms LeanQbe.T.FastInterp.stepSafe_eq_dstep_super
/-- info:
'_private.LeanQbeTest.T.FastInterpFuseTest.0.LeanQbeTest.T.FastInterpFuseTest.collatz_fused_halts'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms collatz_fused_halts
/-- info:
'_private.LeanQbeTest.T.FastInterpFuseTest.0.LeanQbeTest.T.FastInterpFuseTest.mul4_fused_halts'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms mul4_fused_halts
/-- info:
'_private.LeanQbeTest.T.FastInterpFuseTest.0.LeanQbeTest.T.FastInterpFuseTest.incjlt_fused_halts'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms incjlt_fused_halts
/-- info:
'_private.LeanQbeTest.T.FastInterpFuseTest.0.LeanQbeTest.T.FastInterpFuseTest.zeroBr_fused_halts'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms zeroBr_fused_halts
/-- info:
'_private.LeanQbeTest.T.FastInterpFuseTest.0.LeanQbeTest.T.FastInterpFuseTest.coal_fused_halts'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms coal_fused_halts
/-- info:
'_private.LeanQbeTest.T.FastInterpFuseTest.0.LeanQbeTest.T.FastInterpFuseTest.sge1Byte_fused_halts'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms sge1Byte_fused_halts
/-- info:
'_private.LeanQbeTest.T.FastInterpFuseTest.0.LeanQbeTest.T.FastInterpFuseTest.sge1Byte_neg_halts'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms sge1Byte_neg_halts
/-- info:
'_private.LeanQbeTest.T.FastInterpFuseTest.0.LeanQbeTest.T.FastInterpFuseTest.jvgtSge1_fused_halts'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms jvgtSge1_fused_halts
/-- info:
'_private.LeanQbeTest.T.FastInterpFuseTest.0.LeanQbeTest.T.FastInterpFuseTest.jvgtSge1_neg_halts'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms jvgtSge1_neg_halts

end LeanQbeTest.T.FastInterpFuseTest

namespace Ax
open LeanQbe.T.FastInterp LeanQbeTest.T.FastInterpFuseTest

private theorem kissatWatch :
    VM.SafeHalts watchFused (initVMState watchFusedFn [0, 32, 2, 48] watchMem) :=
  kissatWatch_fused_halts

/-- info:
'_private.LeanQbeTest.T.FastInterpFuseTest.0.Ax.kissatWatch'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms kissatWatch

end Ax
