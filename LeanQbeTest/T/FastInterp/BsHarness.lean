/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.FastInterp.Instr
public import LeanQbe.T.FastInterp.Descr
public import LeanQbe.T.FastInterp.Compile
public import LeanQbe.T.FastInterp.Mem
public import LeanQbe.T.FastInterp.Frame
public import LeanQbe.T.FastInterp.VM
public import LeanQbe.T.FastInterp.MemLemmas
public import LeanQbe.T.FastInterp.Fuse
public import LeanQbe.T.FastInterp.VMLemmas
public import LeanQbe.T.FastInterp.ProgClosed
import LeanQbe.T.FastInterp.LayoutLemmas
import LeanQbe.T.FastInterp.FrameLemmas
import LeanQbe.T.FastInterp.FuseLemmas
import LeanQbe.T.Logic.MemLemmas
meta import LeanQbeTest.T.Common.AxiomAudit
import LeanQbe.T.Native.Std3Guard

/-!
# Shared Byte-List `AVM` Simulation & `SafeHalts` Test Harness (`FastInterp.BsHarness`)

Deduplicated constructive `SafeHalts`, `MemRefines`, `StateBs`/`dstepBs`/`runBs`, and
`halts_of_avm_done` / `halts_fused_of_*` helpers shared across `FastInterp.Fuse.*` and
`FastInterp.VM.*` leaf test shards.
-/

set_option autoImplicit false

namespace LeanQbeTest.T.FastInterp.BsHarness

open Std Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FastInterp
open LeanQbe.T.Native

public theorem memRefines_empty (mem : ByteArray) : MemRefines mem (∅ : Mem 64) :=
  fun _ _ h => by simp [Std.ExtHashMap.get?_eq_getElem?] at h

public theorem initMem_empty_lt : (0 : Nat) < USize.size :=
  Nat.lt_of_lt_of_le (by decide) USize.le_size

public theorem initMemRaw_lt_usize (bs : ByteArray) (outlen : Nat)
    (h : bs.size + outlen < 2 ^ 32) :
    (initMemRaw bs ByteArray.empty outlen).size < USize.size := by
  rw [initMemRaw_size]
  have h0 : ByteArray.empty.size = 0 := rfl
  have h32 : 2 ^ 32 ≤ USize.size := USize.le_size
  omega

public theorem initMemRaw_refines_bs (bs : ByteArray) (outlen : Nat)
    (h : bs.size + outlen < 2 ^ 32) :
    MemRefines (initMemRaw bs ByteArray.empty outlen)
      ((bs.data.toList ++ List.replicate outlen 0).At 0#64) := by
  have h32 : 2 ^ 32 ≤ USize.size := USize.le_size
  have hfit : bs.size + ByteArray.empty.size + outlen < USize.size := by
    have h0 : ByteArray.empty.size = 0 := rfl
    omega
  have hr := initMemRaw_refines bs ByteArray.empty outlen hfit
  simpa [p1] using hr

private theorem sep_cast_local {P Q : Mem 64 → Prop} {m : Mem 64} (h : P m) (heq : P = Q) :
    Q m :=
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
  exact sep_cast_local hr (by dsimp only [bs1, bs2, rest]; ac_rfl)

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
    exact sep_cast_local hst (by simp [bs1, bs2', bs3]; ac_rfl)
  exact hm1.symm

@[expose] public def memLoadBs (bs : List UInt8) (bytes : Nat) (isBool : Bool)
    (addr mask : UInt64) : Option UInt64 :=
  if addr.toNat + bytes ≤ bs.length && bs.length ≤ 2 ^ 64 then
    let i := Int.ofBytes ((bs.drop addr.toNat).take bytes)
    if isBool then (if i == 0 || i == 1 then some (if i == 1 then 1 else 0) else none)
    else some (UInt64.ofNat i.toNat &&& mask)
  else none

@[expose] public def memStoreBs (bs : List UInt8) (bytes : Nat) (addr val : UInt64) :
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

public structure StateBs where
  pc : Nat
  frame : List UInt64
  retCount : Nat
  bs : List UInt8
  stk : List AVM.SavedFrame

@[expose] public def StateBs.toAVM (s : StateBs) : AVM.State :=
  ⟨s.pc, s.frame, s.retCount, s.bs.At 0#64, s.stk⟩

public inductive StepBs where
  | next (s : StateBs)
  | done (res : List UInt64) (bs : List UInt8)
  | trap

@[expose] public def dstepBs (P : Prog) (d : Descr) (s : StateBs) : StepBs :=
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
  | .callTable tblIdx idxSlot argBase retBase arity retCount =>
    let vidx := AVM.frameGet s.frame idxSlot
    if vidx.toNat < 2 ^ 32 then
      match P.callTables[tblIdx.toNat]? with
      | none => .trap
      | some tbl =>
        match tbl[vidx.toNat]? with
        | none => .trap
        | some fnIdx =>
          match P.fns[fnIdx.toNat]? with
          | none => .trap
          | some callee =>
            if callee.arity == arity && callee.retCount == retCount then
              let args := AVM.readSlice s.frame argBase.toNat callee.arity.toNat
              let saved : AVM.SavedFrame := ⟨s.pc + 1, s.frame, s.retCount, retBase⟩
              .next ⟨callee.entry.toNat, AVM.initFrame callee.numSlots.toNat args,
                callee.retCount.toNat, s.bs, saved :: s.stk⟩
            else .trap
    else .trap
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
  | .stackAddr dst off =>
    .next { s with
      pc := s.pc + 1
      frame := AVM.frameSet s.frame dst (P.evalSp s.pc (s.stk.map (·.pc)) + off.toUInt64) }

@[expose] public def countStepsBs (P : Prog) :
    Nat → StateBs → Nat → Option (List UInt64 × List UInt8 × Nat)
  | 0, _, _ => none
  | n + 1, s, acc =>
    match P.code[s.pc]? with
    | none => none
    | some ins =>
      match dstepBs P ins.sem s with
      | .trap => none
      | .done res bs => some (res, bs, acc + 1)
      | .next s' => countStepsBs P n s' (acc + 1)

@[expose] public def dispatchCount (P : Prog) (fnIdx : Nat) (args : List UInt64)
    (bs : List UInt8) (fuel : Nat) : Nat :=
  let fn := P.fns[fnIdx]?.getD default
  let s0 : StateBs :=
    ⟨fn.entry.toNat, AVM.initFrame fn.numSlots.toNat args, fn.retCount.toNat, bs, []⟩
  match countStepsBs P fuel s0 0 with
  | some (_, _, c) => c
  | none => 0

@[expose] public def runBs (P : Prog) : Nat → StateBs → Bool
  | 0, _ => false
  | n + 1, s =>
    match P.code[s.pc]? with
    | none => false
    | some ins =>
      match dstepBs P ins.sem s with
      | .trap => false
      | .done _ _ => true
      | .next s' => runBs P n s'

@[expose] public def stateBeqEmpty (a b : StateBs) : Bool :=
  a.pc == b.pc && a.frame == b.frame && a.retCount == b.retCount &&
    a.bs == b.bs && a.stk.isEmpty && b.stk.isEmpty

private theorem state_eq_of_beqEmpty {a b : StateBs} (h : stateBeqEmpty a b = true) :
    a = b := by
  cases a; cases b
  simp only [stateBeqEmpty, Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff] at h
  rcases h with ⟨⟨⟨⟨⟨hpc, hf⟩, hrc⟩, hbs⟩, hstk1⟩, hstk2⟩
  subst hpc hf hrc hbs hstk1 hstk2
  rfl

@[expose] public def runBsCheck (P : Prog) : Nat → StateBs → StateBs → Bool
  | 0, s, target => stateBeqEmpty s target
  | n + 1, s, target =>
    match P.code[s.pc]? with
    | none => false
    | some ins =>
      match dstepBs P ins.sem s with
      | .next s' => runBsCheck P n s' target
      | _ => false

public theorem runBs_of_check (P : Prog) : ∀ (a b : Nat) (s mid : StateBs),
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
  cases d <;> dsimp only [dstepBs, AVM.dstep, StateBs.toAVM] at h ⊢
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
  · split at h
    · next hv32 =>
      simp only [hv32, ↓reduceIte]
      split at h
      · cases h
      · next tbl htbl =>
        simp only [htbl]
        split at h
        · cases h
        · next fnIdx hfn =>
          simp only [hfn]
          split at h
          · cases h
          · next callee hc =>
            simp only [hc]
            split at h
            · next hsig => cases h; simp [hsig]
            · cases h
    · cases h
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
  · cases h; rfl

private theorem dstepBs_done {P : Prog} {d : Descr} {s : StateBs}
    {rs : List UInt64} {bs : List UInt8} (h : dstepBs P d s = .done rs bs) :
    AVM.dstep P d s.toAVM = .done rs (bs.At 0#64) := by
  cases d <;> dsimp only [dstepBs, AVM.dstep, StateBs.toAVM] at h ⊢
  all_goals try (cases h; done)
  · split at h <;> cases h
  · split at h <;> cases h
  · split at h <;> cases h
  · next c _ => cases c <;> cases h
  · split at h <;> cases h
  · split at h
    · split at h; · cases h
      split at h; · cases h
      split at h; · cases h
      split at h <;> cases h
    · cases h
  · cases hstk : s.stk <;> simp only [hstk] at h
    · rcases h with ⟨rfl, rfl⟩; simp
    · cases h
  · split at h <;> cases h
  · split at h <;> cases h
  · split at h <;> cases h
  · split at h <;> cases h
  · split at h <;> cases h

public theorem runBs_sound (P : Prog) : ∀ (n : Nat) (s : StateBs),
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

public theorem halts_of_avm_done (P : Prog) (entry : String) (idx : Nat) (fn : FnInfo)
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

public theorem halts_of_runBs (P : Prog) (entry : String) (idx : Nat) (fn : FnInfo)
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

public theorem halts_fused_of_avm_done (P : Prog) (entry : String) (idx : Nat) (fn : FnInfo)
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

public theorem halts_fused_of_runBs (P : Prog) (entry : String) (idx : Nat) (fn : FnInfo)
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

@[expose] public def runSafeWith (P : Prog) (fn : FnInfo) (args : List UInt64) (mem : ByteArray)
    (hs : VM.SafeHalts P (initVMState fn args mem)) : List UInt64 × ByteArray :=
  let s := initVMState fn args mem
  VM.runSafe P s.pc s.lo s.hi s.mem s.stk s.retCount hs

@[expose] public def progOf (M : Module) : Prog :=
  match compile M with
  | .ok P => P
  | .error _ => default

@[expose] public def entryFnAt (P : Prog) (idx : Nat) : FnInfo :=
  P.fns[idx]?.getD default


#assert_std3 initMem_empty_lt
#assert_std3 sep_cast_local
#eval LeanQbeTest.T.Common.AxiomAudit.checkAllowedAxioms [
  ``sep_split_At0, ``loadInt_At0, ``storeInt_At0, ``memLoadBs_eq, ``memStoreBs_eq,
  ``state_eq_of_beqEmpty, ``dstepBs_next, ``dstepBs_done, ``halts_of_avm_done,
  ``memRefines_empty, ``initMemRaw_lt_usize, ``initMemRaw_refines_bs, ``runBs_of_check,
  ``runBs_sound, ``halts_of_runBs, ``halts_fused_of_avm_done, ``halts_fused_of_runBs]

end LeanQbeTest.T.FastInterp.BsHarness
