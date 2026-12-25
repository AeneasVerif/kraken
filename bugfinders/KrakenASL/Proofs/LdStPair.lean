module

public import KrakenASL.Proofs.LdrStrIdx
public import KrakenASL.Proofs.MemPair
public import KrakenASL.Proofs.LdUr
public import KrakenASL.Proofs.AddSubExt
import all Kraken.Mem

/-! # LDP, STP and LDPSW: the spec's step, and Kraken's agreement

A pair access makes one access of both registers (`Proofs/MemPair.lean`); Kraken makes two, the
lower address first. Every class reads the base (checking SP's alignment when it is SP), adds the
scaled offset unless post-indexed, accesses memory, and writes the base back when pre- or
post-indexed. Where a writeback base (not SP) is also a transfer register, or a load pair's two
destinations are the same register, the spec leaves the outcome to the implementation
(`Instr.unpredictable`, excluded); everywhere else the spec's choice points are not reached. -/

@[expose] public section

open Kraken.AArch64

namespace KrakenASL.Proofs.LdStPair

open KrakenASL KrakenASL.Spec KrakenASL.Asl KrakenASL.Proofs KrakenASL.Proofs.LdrStr
  KrakenASL.Proofs.LdrStrIdx

theorem fld (opc : BitVec 2) (idx : BitVec 3) (l : BitVec 1) (imm7 : BitVec 7) (rt2 rn rt : BitVec 5) :
    ((ldStPairWord opc idx l imm7 rt2 rn rt : BitVec 32) >>> 30).setWidth 2 = opc ∧
    ((ldStPairWord opc idx l imm7 rt2 rn rt : BitVec 32) >>> 26).setWidth 1 = 0 ∧
    ((ldStPairWord opc idx l imm7 rt2 rn rt : BitVec 32) >>> 22).setWidth 1 = l ∧
    ((ldStPairWord opc idx l imm7 rt2 rn rt : BitVec 32) >>> 15).setWidth 7 = imm7 ∧
    ((ldStPairWord opc idx l imm7 rt2 rn rt : BitVec 32) >>> 10).setWidth 5 = rt2 ∧
    ((ldStPairWord opc idx l imm7 rt2 rn rt : BitVec 32) >>> 5).setWidth 5 = rn ∧
    ((ldStPairWord opc idx l imm7 rt2 rn rt : BitVec 32) >>> 0).setWidth 5 = rt := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ext i hi <;>
    simp only [ldStPairWord, BitVec.getElem_setWidth, BitVec.getLsbD_ushiftRight,
      BitVec.getLsbD_append] <;>
    rcases i with _|_|_|_|_|_|_|i <;> first | omega | simp

/-! ## The spec's side -/

/-- log2 of a register's bytes: the scale of a pair's offset. -/
def pairScale : RegWidth → Nat
  | .W32 => 2
  | .W64 => 3

/-- A load pair's writes of the two halves of `d` (`k` bytes each) to `t` and `t2`, then `k'`. -/
def ldpWrite (k t t2 : Nat) (a : AccessDescriptor) (d : Bits) (k' : Spec.M Unit) : Spec.M Unit := do
  if (← BigEndian a.acctype) then
    let d2 ← d.slice 0 ((8 * k : Nat) : Int)
    let d1 ← d.slice ((8 * k : Nat) : Int) ((8 * k : Nat) : Int)
    «X-3» ((8 * k : Nat) : Int) d1 (t : Int)
    «X-3» ((8 * k : Nat) : Int) d2 (t2 : Int)
    k'
  else
    let d1 ← d.slice 0 ((8 * k : Nat) : Int)
    let d2 ← d.slice ((8 * k : Nat) : Int) ((8 * k : Nat) : Int)
    «X-3» ((8 * k : Nat) : Int) d1 (t : Int)
    «X-3» ((8 * k : Nat) : Int) d2 (t2 : Int)
    k'

/-- LDP's access at `addr`, then `k'`. -/
def ldpBody (k t t2 : Nat) (a : AccessDescriptor) (addr : Bits) (k' : Spec.M Unit) : Spec.M Unit :=
  Spec.Mem ((8 * (2 * k) : Nat) : Int) addr a >>= fun d => ldpWrite k t t2 a d k'

/-- LDPSW's access at `addr`, then `k'`. -/
def ldpswBody (t t2 : Nat) (a : AccessDescriptor) (addr : Bits) (k' : Spec.M Unit) : Spec.M Unit :=
  Spec.Mem ((8 * (2 * 4) : Nat) : Int) addr a >>= fun d => do
    if (← BigEndian a.acctype) then
      let d2 ← d.slice 0 32
      let d1 ← d.slice 32 32
      let v1 ← «SignExtend-1» 64 32 d1
      «X-3» 64 v1 (t : Int)
      let v2 ← «SignExtend-1» 64 32 d2
      «X-3» 64 v2 (t2 : Int)
      k'
    else
      let d1 ← d.slice 0 32
      let d2 ← d.slice 32 32
      let v1 ← «SignExtend-1» 64 32 d1
      «X-3» 64 v1 (t : Int)
      let v2 ← «SignExtend-1» 64 32 d2
      «X-3» 64 v2 (t2 : Int)
      k'

/-- STP's access at `addr`, then `k'`. -/
def stpBody (k t t2 : Nat) (a : AccessDescriptor) (addr : Bits) (k' : Spec.M Unit) : Spec.M Unit := do
  let d1 ← X ((8 * k : Nat) : Int) (t : Int)
  let d2 ← X ((8 * k : Nat) : Int) (t2 : Int)
  let be ← BigEndian a.acctype
  «Mem-1» ((8 * (2 * k) : Nat) : Int) (if be = true then d1.concat d2 else d2.concat d1) addr a
  k'

/-- The rest of a pair access once the base `b` is read: the address, the access, the writeback. -/
def pairRest (ix : Option Index) (n : Nat) (off : BitVec 64) (a : AccessDescriptor)
    (body : Bits → Spec.M Unit → Spec.M Unit) (b : Bits) : Spec.M Unit :=
  match ix with
  | none => «AddressAdd-1» b ⟨64, off⟩ a >>= fun addr => body addr (pure ())
  | some .Pre => «AddressAdd-1» b ⟨64, off⟩ a >>= fun addr => body addr (wbk n addr)
  | some .Post => body b («AddressAdd-1» b ⟨64, off⟩ a >>= wbk n)

/-- Whether the access is tag-checked: always when written back, else unless the base is SP. -/
def pairTc (ix : Option Index) (n : Nat) : Bool :=
  match ix with
  | none => (n : Int) != 31
  | some _ => true

/-- A class's run: the access descriptor, then the base, then `pairRest`. -/
def pairRun (memop : MemOp) (ix : Option Index) (n t t2 : Nat) (off : BitVec 64)
    (body : AccessDescriptor → Bits → Spec.M Unit → Spec.M Unit) (σ : St) :
    Outcome (Exn × St) (Unit × St) :=
  ((«CreateAccDescGPR-2» memop false false (pairTc ix n) true (t : Int) (t2 : Int)).run σ).bind fun q =>
    (withBase n (pairRest ix n off q.1 (body q.1))).run q.2

/-- The `idx` field of an index mode. -/
def idxField : Option Index → BitVec 3
  | none => 2
  | some .Pre => 3
  | some .Post => 1

def ldpCls : Option Index → Cls
  | none => .instr_ldp_gen_iclass_signed_offset
  | some .Pre => .instr_ldp_gen_iclass_pre_index
  | some .Post => .instr_ldp_gen_iclass_post_index

def stpCls : Option Index → Cls
  | none => .instr_stp_gen_iclass_signed_offset
  | some .Pre => .instr_stp_gen_iclass_pre_index
  | some .Post => .instr_stp_gen_iclass_post_index

def ldpswCls : Option Index → Cls
  | none => .instr_ldpsw_iclass_signed_offset
  | some .Pre => .instr_ldpsw_iclass_pre_index
  | some .Post => .instr_ldpsw_iclass_post_index

/-- The writeback base (not SP) is neither transfer register, when written back. -/
def PairNoOverlap (ix : Option Index) (n t t2 : Nat) : Prop :=
  ix = none ∨ (NoOverlap n t ∧ NoOverlap n t2)

theorem wbo_false (n t t2 : Nat) (h : NoOverlap n t ∧ NoOverlap n t2) :
    ((((t : Int) == (n : Int)) || ((t2 : Int) == (n : Int))) && ((n : Int) != 31)) = false := by
  rcases h with ⟨h1 | h1, h2 | h2⟩ <;> simp [h1] <;> omega

theorem ldp_none_eq (σ : St) (h : Inv σ) (w : RegWidth) (imm7 : BitVec 7) (rn rt rt2 : BitVec 5) (htt : rt.toNat ≠ rt2.toNat) :
    (Cls.run .instr_ldp_gen_iclass_signed_offset ⟨32, ldStPairWord (pairOpc w) 2 1 imm7 rt2 rn rt⟩).run σ =
      pairRun .MemOp_LOAD none rn.toNat rt.toNat rt2.toNat (imm7.signExtend 64 <<< pairScale w) (ldpBody (w : MemWidth).bytes rt.toNat rt2.toNat) σ := by
  obtain ⟨f1, f2, f3, f4, f5, f6, f7⟩ := fld (pairOpc w) 2 1 imm7 rt2 rn rt
  have hel := h.el0
  simp only [Cls.run]
  delta instr_ldp_gen_iclass_signed_offset
  simp only [Int.reduceSub, Int.reduceAdd]
  rw [slice_word _ _ _ (by decide), slice_word _ _ _ (by decide), slice_word _ _ _ (by decide),
    slice_word _ _ _ (by decide), slice_word _ _ _ (by decide), slice_word _ _ _ (by decide),
    slice_word _ _ _ (by decide)]
  simp only [Int.reduceToNat, f1, f2, f3, f4, f5, f6, f7, pure_bind, LdUr.hu]
  have hc2 : ((rt.toNat : Int) == (rt2.toNat : Int)) = false := by simp; omega

  have hse : ∀ s, («SignExtend-1» 64 7 ⟨7, imm7⟩ : Spec.M Bits).run s = .ok (⟨64, imm7.signExtend 64⟩, s) :=
    fun s => ShiftBits.SE_gen s 64 7 (by decide) (by decide) imm7
  have hl3 : ∀ s (x : BitVec 64), (LSL 64 ⟨64, x⟩ 3 : Spec.M Bits).run s = .ok (⟨64, x <<< 3⟩, s) :=
    fun s x => ShiftBits.LSL_run s 64 3 x (by decide)
  have hl2 : ∀ s (x : BitVec 64), (LSL 64 ⟨64, x⟩ 2 : Spec.M Bits).run s = .ok (⟨64, x <<< 2⟩, s) :=
    fun s x => ShiftBits.LSL_run s 64 2 x (by decide)
  have hs3 : ∀ s, (shl 8 3 : Spec.M Int).run s = .ok (64, s) := fun s => rfl
  have hs2 : ∀ s, (shl 8 2 : Spec.M Int).run s = .ok (32, s) := fun s => rfl
  have hz32 : ∀ s, (Asl.Int.slice 0 0 32 : Spec.M Bits).run s = .ok (⟨32, 0⟩, s) := fun s => slice0_run s 32
  have hz64 : ∀ s, (Asl.Int.slice 0 0 64 : Spec.M Bits).run s = .ok (⟨64, 0⟩, s) := fun s => slice0_run s 64
  simp only [hc2, Bool.false_and, Bool.false_or, Bool.false_eq_true, ite_false]
  cases w <;>
  · simp only [pairOpc, show ((⟨2, 2⟩ : Bits).slice 1 1 : Spec.M Bits) = pure ⟨1, 1⟩ from rfl,
      show ((⟨2, 0⟩ : Bits).slice 1 1 : Spec.M Bits) = pure ⟨1, 0⟩ from rfl,
      show ((⟨1, 1⟩ : Bits).UInt) = 1 from rfl, show ((⟨1, 0⟩ : Bits).UInt) = 0 from rfl,
      pure_bind, Int.reduceAdd]
    simp only [bind_run, hse, hs2, hs3, Outcome.ok_bind', hl2, hl3]
    simp only [hz32, hz64, Outcome.ok_bind', getThe_run, hel,
      show (!(Bits.eq ⟨2, 0⟩ (Bits.lit 2 0))) = false from rfl, Bool.not_false, ite_true]
    unfold pairRun
    congr 1; funext q
    delta pairRest wbk
    simp only [LdUr.hbeq, decide_eq_true_eq, withBase, ldpBody, ldpWrite, pairScale, MemWidth.bytes]
    split <;> rename_i hh <;> (try simp only [hh, ↓reduceIte, if_true, if_false]) <;> rfl

theorem stp_none_eq (σ : St) (h : Inv σ) (w : RegWidth) (imm7 : BitVec 7) (rn rt rt2 : BitVec 5) :
    (Cls.run .instr_stp_gen_iclass_signed_offset ⟨32, ldStPairWord (pairOpc w) 2 0 imm7 rt2 rn rt⟩).run σ =
      pairRun .MemOp_STORE none rn.toNat rt.toNat rt2.toNat (imm7.signExtend 64 <<< pairScale w) (stpBody (w : MemWidth).bytes rt.toNat rt2.toNat) σ := by
  obtain ⟨f1, f2, f3, f4, f5, f6, f7⟩ := fld (pairOpc w) 2 0 imm7 rt2 rn rt
  have hel := h.el0
  simp only [Cls.run]
  delta instr_stp_gen_iclass_signed_offset
  simp only [Int.reduceSub, Int.reduceAdd]
  rw [slice_word _ _ _ (by decide), slice_word _ _ _ (by decide), slice_word _ _ _ (by decide),
    slice_word _ _ _ (by decide), slice_word _ _ _ (by decide), slice_word _ _ _ (by decide),
    slice_word _ _ _ (by decide)]
  simp only [Int.reduceToNat, f1, f2, f3, f4, f5, f6, f7, pure_bind, LdUr.hu]


  have hse : ∀ s, («SignExtend-1» 64 7 ⟨7, imm7⟩ : Spec.M Bits).run s = .ok (⟨64, imm7.signExtend 64⟩, s) :=
    fun s => ShiftBits.SE_gen s 64 7 (by decide) (by decide) imm7
  have hl3 : ∀ s (x : BitVec 64), (LSL 64 ⟨64, x⟩ 3 : Spec.M Bits).run s = .ok (⟨64, x <<< 3⟩, s) :=
    fun s x => ShiftBits.LSL_run s 64 3 x (by decide)
  have hl2 : ∀ s (x : BitVec 64), (LSL 64 ⟨64, x⟩ 2 : Spec.M Bits).run s = .ok (⟨64, x <<< 2⟩, s) :=
    fun s x => ShiftBits.LSL_run s 64 2 x (by decide)
  have hs3 : ∀ s, (shl 8 3 : Spec.M Int).run s = .ok (64, s) := fun s => rfl
  have hs2 : ∀ s, (shl 8 2 : Spec.M Int).run s = .ok (32, s) := fun s => rfl
  have hz32 : ∀ s, (Asl.Int.slice 0 0 32 : Spec.M Bits).run s = .ok (⟨32, 0⟩, s) := fun s => slice0_run s 32
  have hz64 : ∀ s, (Asl.Int.slice 0 0 64 : Spec.M Bits).run s = .ok (⟨64, 0⟩, s) := fun s => slice0_run s 64
  simp only [Bool.false_and, Bool.false_or, Bool.true_and, Bool.false_eq_true, ite_false]
  cases w <;>
  · simp only [pairOpc, show ((⟨2, 2⟩ : Bits).slice 1 1 : Spec.M Bits) = pure ⟨1, 1⟩ from rfl,
      show ((⟨2, 0⟩ : Bits).slice 1 1 : Spec.M Bits) = pure ⟨1, 0⟩ from rfl,
      show ((⟨1, 1⟩ : Bits).UInt) = 1 from rfl, show ((⟨1, 0⟩ : Bits).UInt) = 0 from rfl,
      pure_bind, Int.reduceAdd]
    simp only [bind_run, hse, hs2, hs3, Outcome.ok_bind', hl2, hl3]
    simp only [hz32, hz64, Outcome.ok_bind', getThe_run, hel,
      show (!(Bits.eq ⟨2, 0⟩ (Bits.lit 2 0))) = false from rfl, Bool.not_false, ite_true]
    unfold pairRun
    congr 1; funext q
    delta pairRest wbk
    simp only [LdUr.hbeq, decide_eq_true_eq, withBase, stpBody, pairScale, MemWidth.bytes]
    split <;> rename_i hh <;> (try simp only [hh, ↓reduceIte, if_true, if_false]) <;> rfl

theorem ldpsw_none_eq (σ : St) (h : Inv σ) (imm7 : BitVec 7) (rn rt rt2 : BitVec 5) (htt : rt.toNat ≠ rt2.toNat) :
    (Cls.run .instr_ldpsw_iclass_signed_offset ⟨32, ldStPairWord 1 2 1 imm7 rt2 rn rt⟩).run σ =
      pairRun .MemOp_LOAD none rn.toNat rt.toNat rt2.toNat (imm7.signExtend 64 <<< 2) (ldpswBody rt.toNat rt2.toNat) σ := by
  obtain ⟨f1, f2, f3, f4, f5, f6, f7⟩ := fld 1 2 1 imm7 rt2 rn rt
  have hel := h.el0
  simp only [Cls.run]
  delta instr_ldpsw_iclass_signed_offset
  simp only [Int.reduceSub, Int.reduceAdd]
  rw [slice_word _ _ _ (by decide), slice_word _ _ _ (by decide), slice_word _ _ _ (by decide),
    slice_word _ _ _ (by decide), slice_word _ _ _ (by decide), slice_word _ _ _ (by decide),
    slice_word _ _ _ (by decide)]
  simp only [Int.reduceToNat, f1, f2, f3, f4, f5, f6, f7, pure_bind, LdUr.hu]
  have hc2 : ((rt.toNat : Int) == (rt2.toNat : Int)) = false := by simp; omega

  have hse : ∀ s, («SignExtend-1» 64 7 ⟨7, imm7⟩ : Spec.M Bits).run s = .ok (⟨64, imm7.signExtend 64⟩, s) :=
    fun s => ShiftBits.SE_gen s 64 7 (by decide) (by decide) imm7
  have hl3 : ∀ s (x : BitVec 64), (LSL 64 ⟨64, x⟩ 3 : Spec.M Bits).run s = .ok (⟨64, x <<< 3⟩, s) :=
    fun s x => ShiftBits.LSL_run s 64 3 x (by decide)
  have hl2 : ∀ s (x : BitVec 64), (LSL 64 ⟨64, x⟩ 2 : Spec.M Bits).run s = .ok (⟨64, x <<< 2⟩, s) :=
    fun s x => ShiftBits.LSL_run s 64 2 x (by decide)
  have hs3 : ∀ s, (shl 8 3 : Spec.M Int).run s = .ok (64, s) := fun s => rfl
  have hs2 : ∀ s, (shl 8 2 : Spec.M Int).run s = .ok (32, s) := fun s => rfl
  have hz32 : ∀ s, (Asl.Int.slice 0 0 32 : Spec.M Bits).run s = .ok (⟨32, 0⟩, s) := fun s => slice0_run s 32
  have hz64 : ∀ s, (Asl.Int.slice 0 0 64 : Spec.M Bits).run s = .ok (⟨64, 0⟩, s) := fun s => slice0_run s 64
  simp only [hc2, Bool.false_and, Bool.false_or, Bool.false_eq_true, ite_false]
  
  · simp only [show ((⟨2, 1⟩ : Bits).slice 1 1 : Spec.M Bits) = pure ⟨1, 0⟩ from rfl,
      show ((⟨1, 0⟩ : Bits).UInt) = 0 from rfl,
      pure_bind, Int.reduceAdd]
    simp only [bind_run, hse, Outcome.ok_bind', hl2]
    simp only [Outcome.ok_bind', getThe_run, hel,
      show (!(Bits.eq ⟨2, 0⟩ (Bits.lit 2 0))) = false from rfl, Bool.not_false, ite_true]
    unfold pairRun
    congr 1; funext q
    delta pairRest wbk
    simp only [LdUr.hbeq, decide_eq_true_eq, withBase, ldpswBody]
    split <;> rename_i hh <;> (try simp only [hh, ↓reduceIte, if_true, if_false]) <;> rfl

theorem ldp_pre_eq (σ : St) (h : Inv σ) (w : RegWidth) (imm7 : BitVec 7) (rn rt rt2 : BitVec 5) (htt : rt.toNat ≠ rt2.toNat) (hno : NoOverlap rn.toNat rt.toNat ∧ NoOverlap rn.toNat rt2.toNat) :
    (Cls.run .instr_ldp_gen_iclass_pre_index ⟨32, ldStPairWord (pairOpc w) 3 1 imm7 rt2 rn rt⟩).run σ =
      pairRun .MemOp_LOAD (some .Pre) rn.toNat rt.toNat rt2.toNat (imm7.signExtend 64 <<< pairScale w) (ldpBody (w : MemWidth).bytes rt.toNat rt2.toNat) σ := by
  obtain ⟨f1, f2, f3, f4, f5, f6, f7⟩ := fld (pairOpc w) 3 1 imm7 rt2 rn rt
  have hel := h.el0
  simp only [Cls.run]
  delta instr_ldp_gen_iclass_pre_index
  simp only [Int.reduceSub, Int.reduceAdd]
  rw [slice_word _ _ _ (by decide), slice_word _ _ _ (by decide), slice_word _ _ _ (by decide),
    slice_word _ _ _ (by decide), slice_word _ _ _ (by decide), slice_word _ _ _ (by decide),
    slice_word _ _ _ (by decide)]
  simp only [Int.reduceToNat, f1, f2, f3, f4, f5, f6, f7, pure_bind, LdUr.hu]
  have hc2 : ((rt.toNat : Int) == (rt2.toNat : Int)) = false := by simp; omega
  have hc1 := wbo_false rn.toNat rt.toNat rt2.toNat hno
  have hse : ∀ s, («SignExtend-1» 64 7 ⟨7, imm7⟩ : Spec.M Bits).run s = .ok (⟨64, imm7.signExtend 64⟩, s) :=
    fun s => ShiftBits.SE_gen s 64 7 (by decide) (by decide) imm7
  have hl3 : ∀ s (x : BitVec 64), (LSL 64 ⟨64, x⟩ 3 : Spec.M Bits).run s = .ok (⟨64, x <<< 3⟩, s) :=
    fun s x => ShiftBits.LSL_run s 64 3 x (by decide)
  have hl2 : ∀ s (x : BitVec 64), (LSL 64 ⟨64, x⟩ 2 : Spec.M Bits).run s = .ok (⟨64, x <<< 2⟩, s) :=
    fun s x => ShiftBits.LSL_run s 64 2 x (by decide)
  have hs3 : ∀ s, (shl 8 3 : Spec.M Int).run s = .ok (64, s) := fun s => rfl
  have hs2 : ∀ s, (shl 8 2 : Spec.M Int).run s = .ok (32, s) := fun s => rfl
  have hz32 : ∀ s, (Asl.Int.slice 0 0 32 : Spec.M Bits).run s = .ok (⟨32, 0⟩, s) := fun s => slice0_run s 32
  have hz64 : ∀ s, (Asl.Int.slice 0 0 64 : Spec.M Bits).run s = .ok (⟨64, 0⟩, s) := fun s => slice0_run s 64
  simp only [hc2, hc1, Bool.true_and, Bool.false_eq_true, ite_false]
  cases w <;>
  · simp only [pairOpc, show ((⟨2, 2⟩ : Bits).slice 1 1 : Spec.M Bits) = pure ⟨1, 1⟩ from rfl,
      show ((⟨2, 0⟩ : Bits).slice 1 1 : Spec.M Bits) = pure ⟨1, 0⟩ from rfl,
      show ((⟨1, 1⟩ : Bits).UInt) = 1 from rfl, show ((⟨1, 0⟩ : Bits).UInt) = 0 from rfl,
      pure_bind, Int.reduceAdd]
    simp only [bind_run, hse, hs2, hs3, Outcome.ok_bind', hl2, hl3]
    simp only [hz32, hz64, Outcome.ok_bind', getThe_run, hel,
      show (!(Bits.eq ⟨2, 0⟩ (Bits.lit 2 0))) = false from rfl, Bool.not_false, ite_true]
    unfold pairRun
    congr 1; funext q
    delta pairRest wbk
    simp only [LdUr.hbeq, decide_eq_true_eq, withBase, ldpBody, ldpWrite, pairScale, MemWidth.bytes]
    split <;> rename_i hh <;> (try simp only [hh, ↓reduceIte, if_true, if_false]) <;> rfl

theorem stp_pre_eq (σ : St) (h : Inv σ) (w : RegWidth) (imm7 : BitVec 7) (rn rt rt2 : BitVec 5) (hno : NoOverlap rn.toNat rt.toNat ∧ NoOverlap rn.toNat rt2.toNat) :
    (Cls.run .instr_stp_gen_iclass_pre_index ⟨32, ldStPairWord (pairOpc w) 3 0 imm7 rt2 rn rt⟩).run σ =
      pairRun .MemOp_STORE (some .Pre) rn.toNat rt.toNat rt2.toNat (imm7.signExtend 64 <<< pairScale w) (stpBody (w : MemWidth).bytes rt.toNat rt2.toNat) σ := by
  obtain ⟨f1, f2, f3, f4, f5, f6, f7⟩ := fld (pairOpc w) 3 0 imm7 rt2 rn rt
  have hel := h.el0
  simp only [Cls.run]
  delta instr_stp_gen_iclass_pre_index
  simp only [Int.reduceSub, Int.reduceAdd]
  rw [slice_word _ _ _ (by decide), slice_word _ _ _ (by decide), slice_word _ _ _ (by decide),
    slice_word _ _ _ (by decide), slice_word _ _ _ (by decide), slice_word _ _ _ (by decide),
    slice_word _ _ _ (by decide)]
  simp only [Int.reduceToNat, f1, f2, f3, f4, f5, f6, f7, pure_bind, LdUr.hu]

  have hc1 := wbo_false rn.toNat rt.toNat rt2.toNat hno
  have hse : ∀ s, («SignExtend-1» 64 7 ⟨7, imm7⟩ : Spec.M Bits).run s = .ok (⟨64, imm7.signExtend 64⟩, s) :=
    fun s => ShiftBits.SE_gen s 64 7 (by decide) (by decide) imm7
  have hl3 : ∀ s (x : BitVec 64), (LSL 64 ⟨64, x⟩ 3 : Spec.M Bits).run s = .ok (⟨64, x <<< 3⟩, s) :=
    fun s x => ShiftBits.LSL_run s 64 3 x (by decide)
  have hl2 : ∀ s (x : BitVec 64), (LSL 64 ⟨64, x⟩ 2 : Spec.M Bits).run s = .ok (⟨64, x <<< 2⟩, s) :=
    fun s x => ShiftBits.LSL_run s 64 2 x (by decide)
  have hs3 : ∀ s, (shl 8 3 : Spec.M Int).run s = .ok (64, s) := fun s => rfl
  have hs2 : ∀ s, (shl 8 2 : Spec.M Int).run s = .ok (32, s) := fun s => rfl
  have hz32 : ∀ s, (Asl.Int.slice 0 0 32 : Spec.M Bits).run s = .ok (⟨32, 0⟩, s) := fun s => slice0_run s 32
  have hz64 : ∀ s, (Asl.Int.slice 0 0 64 : Spec.M Bits).run s = .ok (⟨64, 0⟩, s) := fun s => slice0_run s 64
  simp only [hc1, Bool.false_and, Bool.true_and, Bool.false_eq_true, ite_false]
  cases w <;>
  · simp only [pairOpc, show ((⟨2, 2⟩ : Bits).slice 1 1 : Spec.M Bits) = pure ⟨1, 1⟩ from rfl,
      show ((⟨2, 0⟩ : Bits).slice 1 1 : Spec.M Bits) = pure ⟨1, 0⟩ from rfl,
      show ((⟨1, 1⟩ : Bits).UInt) = 1 from rfl, show ((⟨1, 0⟩ : Bits).UInt) = 0 from rfl,
      pure_bind, Int.reduceAdd]
    simp only [bind_run, hse, hs2, hs3, Outcome.ok_bind', hl2, hl3]
    simp only [hz32, hz64, Outcome.ok_bind', getThe_run, hel,
      show (!(Bits.eq ⟨2, 0⟩ (Bits.lit 2 0))) = false from rfl, Bool.not_false, ite_true]
    unfold pairRun
    congr 1; funext q
    delta pairRest wbk
    simp only [LdUr.hbeq, decide_eq_true_eq, withBase, stpBody, pairScale, MemWidth.bytes]
    split <;> rename_i hh <;> (try simp only [hh, ↓reduceIte, if_true, if_false]) <;> rfl

theorem ldpsw_pre_eq (σ : St) (h : Inv σ) (imm7 : BitVec 7) (rn rt rt2 : BitVec 5) (htt : rt.toNat ≠ rt2.toNat) (hno : NoOverlap rn.toNat rt.toNat ∧ NoOverlap rn.toNat rt2.toNat) :
    (Cls.run .instr_ldpsw_iclass_pre_index ⟨32, ldStPairWord 1 3 1 imm7 rt2 rn rt⟩).run σ =
      pairRun .MemOp_LOAD (some .Pre) rn.toNat rt.toNat rt2.toNat (imm7.signExtend 64 <<< 2) (ldpswBody rt.toNat rt2.toNat) σ := by
  obtain ⟨f1, f2, f3, f4, f5, f6, f7⟩ := fld 1 3 1 imm7 rt2 rn rt
  have hel := h.el0
  simp only [Cls.run]
  delta instr_ldpsw_iclass_pre_index
  simp only [Int.reduceSub, Int.reduceAdd]
  rw [slice_word _ _ _ (by decide), slice_word _ _ _ (by decide), slice_word _ _ _ (by decide),
    slice_word _ _ _ (by decide), slice_word _ _ _ (by decide), slice_word _ _ _ (by decide),
    slice_word _ _ _ (by decide)]
  simp only [Int.reduceToNat, f1, f2, f3, f4, f5, f6, f7, pure_bind, LdUr.hu]
  have hc2 : ((rt.toNat : Int) == (rt2.toNat : Int)) = false := by simp; omega
  have hc1 := wbo_false rn.toNat rt.toNat rt2.toNat hno
  have hse : ∀ s, («SignExtend-1» 64 7 ⟨7, imm7⟩ : Spec.M Bits).run s = .ok (⟨64, imm7.signExtend 64⟩, s) :=
    fun s => ShiftBits.SE_gen s 64 7 (by decide) (by decide) imm7
  have hl3 : ∀ s (x : BitVec 64), (LSL 64 ⟨64, x⟩ 3 : Spec.M Bits).run s = .ok (⟨64, x <<< 3⟩, s) :=
    fun s x => ShiftBits.LSL_run s 64 3 x (by decide)
  have hl2 : ∀ s (x : BitVec 64), (LSL 64 ⟨64, x⟩ 2 : Spec.M Bits).run s = .ok (⟨64, x <<< 2⟩, s) :=
    fun s x => ShiftBits.LSL_run s 64 2 x (by decide)
  have hs3 : ∀ s, (shl 8 3 : Spec.M Int).run s = .ok (64, s) := fun s => rfl
  have hs2 : ∀ s, (shl 8 2 : Spec.M Int).run s = .ok (32, s) := fun s => rfl
  have hz32 : ∀ s, (Asl.Int.slice 0 0 32 : Spec.M Bits).run s = .ok (⟨32, 0⟩, s) := fun s => slice0_run s 32
  have hz64 : ∀ s, (Asl.Int.slice 0 0 64 : Spec.M Bits).run s = .ok (⟨64, 0⟩, s) := fun s => slice0_run s 64
  simp only [hc2, hc1, Bool.true_and, Bool.false_eq_true, ite_false]
  
  · simp only [show ((⟨2, 1⟩ : Bits).slice 1 1 : Spec.M Bits) = pure ⟨1, 0⟩ from rfl,
      show ((⟨1, 0⟩ : Bits).UInt) = 0 from rfl,
      pure_bind, Int.reduceAdd]
    simp only [bind_run, hse, Outcome.ok_bind', hl2]
    simp only [Outcome.ok_bind', getThe_run, hel,
      show (!(Bits.eq ⟨2, 0⟩ (Bits.lit 2 0))) = false from rfl, Bool.not_false, ite_true]
    unfold pairRun
    congr 1; funext q
    delta pairRest wbk
    simp only [LdUr.hbeq, decide_eq_true_eq, withBase, ldpswBody]
    split <;> rename_i hh <;> (try simp only [hh, ↓reduceIte, if_true, if_false]) <;> rfl

theorem ldp_post_eq (σ : St) (h : Inv σ) (w : RegWidth) (imm7 : BitVec 7) (rn rt rt2 : BitVec 5) (htt : rt.toNat ≠ rt2.toNat) (hno : NoOverlap rn.toNat rt.toNat ∧ NoOverlap rn.toNat rt2.toNat) :
    (Cls.run .instr_ldp_gen_iclass_post_index ⟨32, ldStPairWord (pairOpc w) 1 1 imm7 rt2 rn rt⟩).run σ =
      pairRun .MemOp_LOAD (some .Post) rn.toNat rt.toNat rt2.toNat (imm7.signExtend 64 <<< pairScale w) (ldpBody (w : MemWidth).bytes rt.toNat rt2.toNat) σ := by
  obtain ⟨f1, f2, f3, f4, f5, f6, f7⟩ := fld (pairOpc w) 1 1 imm7 rt2 rn rt
  have hel := h.el0
  simp only [Cls.run]
  delta instr_ldp_gen_iclass_post_index
  simp only [Int.reduceSub, Int.reduceAdd]
  rw [slice_word _ _ _ (by decide), slice_word _ _ _ (by decide), slice_word _ _ _ (by decide),
    slice_word _ _ _ (by decide), slice_word _ _ _ (by decide), slice_word _ _ _ (by decide),
    slice_word _ _ _ (by decide)]
  simp only [Int.reduceToNat, f1, f2, f3, f4, f5, f6, f7, pure_bind, LdUr.hu]
  have hc2 : ((rt.toNat : Int) == (rt2.toNat : Int)) = false := by simp; omega
  have hc1 := wbo_false rn.toNat rt.toNat rt2.toNat hno
  have hse : ∀ s, («SignExtend-1» 64 7 ⟨7, imm7⟩ : Spec.M Bits).run s = .ok (⟨64, imm7.signExtend 64⟩, s) :=
    fun s => ShiftBits.SE_gen s 64 7 (by decide) (by decide) imm7
  have hl3 : ∀ s (x : BitVec 64), (LSL 64 ⟨64, x⟩ 3 : Spec.M Bits).run s = .ok (⟨64, x <<< 3⟩, s) :=
    fun s x => ShiftBits.LSL_run s 64 3 x (by decide)
  have hl2 : ∀ s (x : BitVec 64), (LSL 64 ⟨64, x⟩ 2 : Spec.M Bits).run s = .ok (⟨64, x <<< 2⟩, s) :=
    fun s x => ShiftBits.LSL_run s 64 2 x (by decide)
  have hs3 : ∀ s, (shl 8 3 : Spec.M Int).run s = .ok (64, s) := fun s => rfl
  have hs2 : ∀ s, (shl 8 2 : Spec.M Int).run s = .ok (32, s) := fun s => rfl
  have hz32 : ∀ s, (Asl.Int.slice 0 0 32 : Spec.M Bits).run s = .ok (⟨32, 0⟩, s) := fun s => slice0_run s 32
  have hz64 : ∀ s, (Asl.Int.slice 0 0 64 : Spec.M Bits).run s = .ok (⟨64, 0⟩, s) := fun s => slice0_run s 64
  simp only [hc2, hc1, Bool.true_and, Bool.false_eq_true, ite_false]
  cases w <;>
  · simp only [pairOpc, show ((⟨2, 2⟩ : Bits).slice 1 1 : Spec.M Bits) = pure ⟨1, 1⟩ from rfl,
      show ((⟨2, 0⟩ : Bits).slice 1 1 : Spec.M Bits) = pure ⟨1, 0⟩ from rfl,
      show ((⟨1, 1⟩ : Bits).UInt) = 1 from rfl, show ((⟨1, 0⟩ : Bits).UInt) = 0 from rfl,
      pure_bind, Int.reduceAdd]
    simp only [bind_run, hse, hs2, hs3, Outcome.ok_bind', hl2, hl3]
    simp only [hz32, hz64, Outcome.ok_bind', getThe_run, hel,
      show (!(Bits.eq ⟨2, 0⟩ (Bits.lit 2 0))) = false from rfl, ite_true]
    unfold pairRun
    congr 1; funext q
    delta pairRest wbk
    simp only [LdUr.hbeq, decide_eq_true_eq, withBase, ldpBody, ldpWrite, pairScale, MemWidth.bytes]
    split <;> rename_i hh <;> (try simp only [hh, ↓reduceIte, if_true, if_false]) <;> rfl

theorem stp_post_eq (σ : St) (h : Inv σ) (w : RegWidth) (imm7 : BitVec 7) (rn rt rt2 : BitVec 5) (hno : NoOverlap rn.toNat rt.toNat ∧ NoOverlap rn.toNat rt2.toNat) :
    (Cls.run .instr_stp_gen_iclass_post_index ⟨32, ldStPairWord (pairOpc w) 1 0 imm7 rt2 rn rt⟩).run σ =
      pairRun .MemOp_STORE (some .Post) rn.toNat rt.toNat rt2.toNat (imm7.signExtend 64 <<< pairScale w) (stpBody (w : MemWidth).bytes rt.toNat rt2.toNat) σ := by
  obtain ⟨f1, f2, f3, f4, f5, f6, f7⟩ := fld (pairOpc w) 1 0 imm7 rt2 rn rt
  have hel := h.el0
  simp only [Cls.run]
  delta instr_stp_gen_iclass_post_index
  simp only [Int.reduceSub, Int.reduceAdd]
  rw [slice_word _ _ _ (by decide), slice_word _ _ _ (by decide), slice_word _ _ _ (by decide),
    slice_word _ _ _ (by decide), slice_word _ _ _ (by decide), slice_word _ _ _ (by decide),
    slice_word _ _ _ (by decide)]
  simp only [Int.reduceToNat, f1, f2, f3, f4, f5, f6, f7, pure_bind, LdUr.hu]

  have hc1 := wbo_false rn.toNat rt.toNat rt2.toNat hno
  have hse : ∀ s, («SignExtend-1» 64 7 ⟨7, imm7⟩ : Spec.M Bits).run s = .ok (⟨64, imm7.signExtend 64⟩, s) :=
    fun s => ShiftBits.SE_gen s 64 7 (by decide) (by decide) imm7
  have hl3 : ∀ s (x : BitVec 64), (LSL 64 ⟨64, x⟩ 3 : Spec.M Bits).run s = .ok (⟨64, x <<< 3⟩, s) :=
    fun s x => ShiftBits.LSL_run s 64 3 x (by decide)
  have hl2 : ∀ s (x : BitVec 64), (LSL 64 ⟨64, x⟩ 2 : Spec.M Bits).run s = .ok (⟨64, x <<< 2⟩, s) :=
    fun s x => ShiftBits.LSL_run s 64 2 x (by decide)
  have hs3 : ∀ s, (shl 8 3 : Spec.M Int).run s = .ok (64, s) := fun s => rfl
  have hs2 : ∀ s, (shl 8 2 : Spec.M Int).run s = .ok (32, s) := fun s => rfl
  have hz32 : ∀ s, (Asl.Int.slice 0 0 32 : Spec.M Bits).run s = .ok (⟨32, 0⟩, s) := fun s => slice0_run s 32
  have hz64 : ∀ s, (Asl.Int.slice 0 0 64 : Spec.M Bits).run s = .ok (⟨64, 0⟩, s) := fun s => slice0_run s 64
  simp only [hc1, Bool.false_and, Bool.true_and, Bool.false_eq_true, ite_false]
  cases w <;>
  · simp only [pairOpc, show ((⟨2, 2⟩ : Bits).slice 1 1 : Spec.M Bits) = pure ⟨1, 1⟩ from rfl,
      show ((⟨2, 0⟩ : Bits).slice 1 1 : Spec.M Bits) = pure ⟨1, 0⟩ from rfl,
      show ((⟨1, 1⟩ : Bits).UInt) = 1 from rfl, show ((⟨1, 0⟩ : Bits).UInt) = 0 from rfl,
      pure_bind, Int.reduceAdd]
    simp only [bind_run, hse, hs2, hs3, Outcome.ok_bind', hl2, hl3]
    simp only [hz32, hz64, Outcome.ok_bind', getThe_run, hel,
      show (!(Bits.eq ⟨2, 0⟩ (Bits.lit 2 0))) = false from rfl, ite_true]
    unfold pairRun
    congr 1; funext q
    delta pairRest wbk
    simp only [LdUr.hbeq, decide_eq_true_eq, withBase, stpBody, pairScale, MemWidth.bytes]
    split <;> rename_i hh <;> (try simp only [hh, ↓reduceIte, if_true, if_false]) <;> rfl

theorem ldpsw_post_eq (σ : St) (h : Inv σ) (imm7 : BitVec 7) (rn rt rt2 : BitVec 5) (htt : rt.toNat ≠ rt2.toNat) (hno : NoOverlap rn.toNat rt.toNat ∧ NoOverlap rn.toNat rt2.toNat) :
    (Cls.run .instr_ldpsw_iclass_post_index ⟨32, ldStPairWord 1 1 1 imm7 rt2 rn rt⟩).run σ =
      pairRun .MemOp_LOAD (some .Post) rn.toNat rt.toNat rt2.toNat (imm7.signExtend 64 <<< 2) (ldpswBody rt.toNat rt2.toNat) σ := by
  obtain ⟨f1, f2, f3, f4, f5, f6, f7⟩ := fld 1 1 1 imm7 rt2 rn rt
  have hel := h.el0
  simp only [Cls.run]
  delta instr_ldpsw_iclass_post_index
  simp only [Int.reduceSub, Int.reduceAdd]
  rw [slice_word _ _ _ (by decide), slice_word _ _ _ (by decide), slice_word _ _ _ (by decide),
    slice_word _ _ _ (by decide), slice_word _ _ _ (by decide), slice_word _ _ _ (by decide),
    slice_word _ _ _ (by decide)]
  simp only [Int.reduceToNat, f1, f2, f3, f4, f5, f6, f7, pure_bind, LdUr.hu]
  have hc2 : ((rt.toNat : Int) == (rt2.toNat : Int)) = false := by simp; omega
  have hc1 := wbo_false rn.toNat rt.toNat rt2.toNat hno
  have hse : ∀ s, («SignExtend-1» 64 7 ⟨7, imm7⟩ : Spec.M Bits).run s = .ok (⟨64, imm7.signExtend 64⟩, s) :=
    fun s => ShiftBits.SE_gen s 64 7 (by decide) (by decide) imm7
  have hl3 : ∀ s (x : BitVec 64), (LSL 64 ⟨64, x⟩ 3 : Spec.M Bits).run s = .ok (⟨64, x <<< 3⟩, s) :=
    fun s x => ShiftBits.LSL_run s 64 3 x (by decide)
  have hl2 : ∀ s (x : BitVec 64), (LSL 64 ⟨64, x⟩ 2 : Spec.M Bits).run s = .ok (⟨64, x <<< 2⟩, s) :=
    fun s x => ShiftBits.LSL_run s 64 2 x (by decide)
  have hs3 : ∀ s, (shl 8 3 : Spec.M Int).run s = .ok (64, s) := fun s => rfl
  have hs2 : ∀ s, (shl 8 2 : Spec.M Int).run s = .ok (32, s) := fun s => rfl
  have hz32 : ∀ s, (Asl.Int.slice 0 0 32 : Spec.M Bits).run s = .ok (⟨32, 0⟩, s) := fun s => slice0_run s 32
  have hz64 : ∀ s, (Asl.Int.slice 0 0 64 : Spec.M Bits).run s = .ok (⟨64, 0⟩, s) := fun s => slice0_run s 64
  simp only [hc2, hc1, Bool.true_and, Bool.false_eq_true, ite_false]
  
  · simp only [show ((⟨2, 1⟩ : Bits).slice 1 1 : Spec.M Bits) = pure ⟨1, 0⟩ from rfl,
      show ((⟨1, 0⟩ : Bits).UInt) = 0 from rfl,
      pure_bind, Int.reduceAdd]
    simp only [bind_run, hse, Outcome.ok_bind', hl2]
    simp only [Outcome.ok_bind', getThe_run, hel,
      show (!(Bits.eq ⟨2, 0⟩ (Bits.lit 2 0))) = false from rfl, ite_true]
    unfold pairRun
    congr 1; funext q
    delta pairRest wbk
    simp only [LdUr.hbeq, decide_eq_true_eq, withBase, ldpswBody]
    split <;> rename_i hh <;> (try simp only [hh, ↓reduceIte, if_true, if_false]) <;> rfl


/-! ## Running the rest -/

/-- The address of the access: the base when post-indexed, base plus offset otherwise. -/
def pairAddr (ix : Option Index) (b off : BitVec 64) : BitVec 64 :=
  match ix with
  | some .Post => b
  | _ => b + off

/-- The state after the writeback, if any. -/
def wbOpt (ix : Option Index) (σ : St) (n : Nat) (v : BitVec 64) : St :=
  match ix with
  | none => σ
  | some _ => wbSt σ n v

theorem Xn_run (σ : St) (N : Nat) (hN : N = 32 ∨ N = 64) (t : BitVec 5) (v : BitVec N) :
    («X-3» (N : Int) ⟨N, v⟩ (t.toNat : Int)).run σ = .ok ((), MovWide.wr σ t.toNat (v.setWidth 64)) := by
  by_cases h : t.toNat = 31
  · have h1 : ((t.toNat : Nat) : Int) = 31 := by omega
    rw [h1]
    rcases hN with rfl | rfl <;> simp [«X-3», MovWide.wr, h, Asl.assert]
  · have := t.isLt
    rw [Xw_run σ t.toNat (by omega) (N : Int) (by omega) ⟨N, v⟩ rfl]
    simp only [MovWide.wr, h, ite_false]
    rfl

theorem two_lt (a b P : Nat) (ha : a < P) (hb : b < P) : a + b * P < P * P := by
  have : b * P + P ≤ P * P := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hb
  omega

theorem pow_lt2 (k : Nat) (x y : BitVec (8 * k)) : (x ++ y).toNat < 2 ^ (8 * (2 * k)) := by
  rw [show 2 ^ (8 * (2 * k)) = 2 ^ (8 * k + 8 * k) by congr 1; omega]
  exact (x ++ y).isLt

theorem lo_eq (k : Nat) (b1 b2 : List UInt8) (hb1 : b1.length = k) (hb2 : b2.length = k) :
    BitVec.ofNat (8 * k) (BitVec.ofNat (8 * (2 * k)) (Nat.ofBytes (b1 ++ b2))).toNat =
      BitVec.ofNat (8 * k) (Nat.ofBytes b1) := by
  apply BitVec.eq_of_toNat_eq
  have l1 := Nat.ofBytes_lt b1
  have l2 := Nat.ofBytes_lt b2
  rw [hb1, pow256] at l1
  rw [hb2, pow256] at l2
  have hp : 2 ^ (8 * (2 * k)) = 2 ^ (8 * k) * 2 ^ (8 * k) := by rw [← Nat.pow_add]; congr 1; omega
  simp only [BitVec.toNat_ofNat, Nat.ofBytes_append, hb1, pow256]
  have hlt : Nat.ofBytes b1 + Nat.ofBytes b2 * 2 ^ (8 * k) < 2 ^ (8 * (2 * k)) := by
    rw [hp]; exact two_lt _ _ _ l1 l2
  rw [Nat.mod_eq_of_lt hlt, Nat.add_mul_mod_self_right]

theorem hi_eq (k : Nat) (b1 b2 : List UInt8) (hb1 : b1.length = k) (hb2 : b2.length = k) :
    BitVec.ofNat (8 * k) ((BitVec.ofNat (8 * (2 * k)) (Nat.ofBytes (b1 ++ b2))).toNat / 256 ^ k) =
      BitVec.ofNat (8 * k) (Nat.ofBytes b2) := by
  apply BitVec.eq_of_toNat_eq
  have l1 := Nat.ofBytes_lt b1
  have l2 := Nat.ofBytes_lt b2
  rw [hb1, pow256] at l1
  rw [hb2, pow256] at l2
  have hp : 2 ^ (8 * (2 * k)) = 2 ^ (8 * k) * 2 ^ (8 * k) := by rw [← Nat.pow_add]; congr 1; omega
  have hpos : 0 < 2 ^ (8 * k) := Nat.two_pow_pos _
  simp only [BitVec.toNat_ofNat, Nat.ofBytes_append, hb1, pow256]
  have hlt : Nat.ofBytes b1 + Nat.ofBytes b2 * 2 ^ (8 * k) < 2 ^ (8 * (2 * k)) := by
    rw [hp]; exact two_lt _ _ _ l1 l2
  rw [Nat.mod_eq_of_lt hlt, Nat.add_mul_div_right _ _ hpos,
    Nat.div_eq_of_lt l1, Nat.zero_add, Nat.mod_eq_of_lt l2]

theorem ldpBody_run (σ : St) (h : Inv σ) (k : Nat) (hk : k = 4 ∨ k = 8) (t t2 : BitVec 5)
    (a : AccessDescriptor) (ha : GprAcc a) (hp : a.ispair = true) (hh : a.highestaddressfirst = false)
    (A : BitVec 64) (b1 b2 : List UInt8) (h1 : σ.mem.loadBytes A k = some b1)
    (h2 : σ.mem.loadBytes (A + BitVec.ofNat 64 k) k = some b2) (hlow : MemLow σ.mem)
    (k' : Spec.M Unit) :
    (ldpBody k t.toNat t2.toNat a ⟨64, A⟩ k').run σ =
      k'.run (MovWide.wr (MovWide.wr σ t.toNat ((BitVec.ofNat (8 * k) (Nat.ofBytes b1)).setWidth 64))
        t2.toNat ((BitVec.ofNat (8 * k) (Nat.ofBytes b2)).setWidth 64)) := by
  have hl := loadBytes_append σ.mem A k b1 b2 h1 h2
  rw [show k + k = 2 * k by omega] at hl
  have hb1 := (loadBytes_spec h1).1
  have hb2 := (loadBytes_spec h2).1
  have hN : 8 * k = 32 ∨ 8 * k = 64 := by omega
  unfold ldpBody ldpWrite
  simp only [bind_run, mem_read_pair σ h k hk A a ha hp hh _ hl hlow, Outcome.ok_bind', ha.acctype,
    bigEndian_run σ h, Bool.false_eq_true, ite_false, slice_lo_run, slice_hi_run, lo_eq k b1 b2 hb1 hb2,
    hi_eq k b1 b2 hb1 hb2, Xn_run _ (8 * k) hN]

theorem ldpswBody_run (σ : St) (h : Inv σ) (t t2 : BitVec 5)
    (a : AccessDescriptor) (ha : GprAcc a) (hp : a.ispair = true) (hh : a.highestaddressfirst = false)
    (A : BitVec 64) (b1 b2 : List UInt8) (h1 : σ.mem.loadBytes A 4 = some b1)
    (h2 : σ.mem.loadBytes (A + BitVec.ofNat 64 4) 4 = some b2) (hlow : MemLow σ.mem)
    (k' : Spec.M Unit) :
    (ldpswBody t.toNat t2.toNat a ⟨64, A⟩ k').run σ =
      k'.run (MovWide.wr (MovWide.wr σ t.toNat ((BitVec.ofNat 32 (Nat.ofBytes b1)).signExtend 64))
        t2.toNat ((BitVec.ofNat 32 (Nat.ofBytes b2)).signExtend 64)) := by
  have hl := loadBytes_append σ.mem A 4 b1 b2 h1 h2
  have hb1 := (loadBytes_spec h1).1
  have hb2 := (loadBytes_spec h2).1
  have hlo : ∀ s, (Bits.slice ⟨64, BitVec.ofNat 64 (Nat.ofBytes (b1 ++ b2))⟩ 0 32 : Spec.M Bits).run s =
      .ok (⟨32, BitVec.ofNat 32 (Nat.ofBytes b1)⟩, s) := fun s => by
    have := slice_lo_run (ε := Exn) s 4 (BitVec.ofNat _ (Nat.ofBytes (b1 ++ b2)))
    rw [lo_eq 4 b1 b2 hb1 hb2] at this
    exact this
  have hhi : ∀ s, (Bits.slice ⟨64, BitVec.ofNat 64 (Nat.ofBytes (b1 ++ b2))⟩ 32 32 : Spec.M Bits).run s =
      .ok (⟨32, BitVec.ofNat 32 (Nat.ofBytes b2)⟩, s) := fun s => by
    have := slice_hi_run (ε := Exn) s 4 (BitVec.ofNat _ (Nat.ofBytes (b1 ++ b2)))
    rw [hi_eq 4 b1 b2 hb1 hb2] at this
    exact this
  have hse : ∀ s (x : BitVec 32), («SignExtend-1» 64 32 ⟨32, x⟩ : Spec.M Bits).run s =
      .ok (⟨64, x.signExtend 64⟩, s) := fun s x => ShiftBits.SE_gen s 64 32 (by decide) (by decide) x
  have hx : ∀ s (v : BitVec 64) (r : BitVec 5), («X-3» 64 ⟨64, v⟩ (r.toNat : Int)).run s =
      .ok ((), MovWide.wr s r.toNat v) := fun s v r => by
    have := Xn_run s 64 (by decide) r v
    rw [BitVec.setWidth_eq] at this
    exact this
  unfold ldpswBody
  simp only [bind_run, mem_read_pair σ h 4 (by decide) A a ha hp hh _ hl hlow, Outcome.ok_bind', ha.acctype,
    bigEndian_run σ h, Bool.false_eq_true, ite_false]
  simp only [hlo, hhi, Outcome.ok_bind', hse, hx]

theorem ldpBody_bad (σ : St) (h : Inv σ) (k : Nat) (hk : k = 4 ∨ k = 8) (t t2 : Nat)
    (a : AccessDescriptor) (ha : GprAcc a) (hp : a.ispair = true) (hh : a.highestaddressfirst = false)
    (A : BitVec 64) (hm : Asl.Mem.mapped σ.mem A (2 * k) = false) (hlow : MemLow σ.mem)
    (k' : Spec.M Unit) :
    ((ldpBody k t t2 a ⟨64, A⟩ k').run σ).Bad := by
  unfold ldpBody
  rw [bind_run]
  exact Outcome.Bad_bind_left _ _ (mem_read_pair_bad σ h k hk A a ha hp hh hm hlow)

theorem ldpswBody_bad (σ : St) (h : Inv σ) (t t2 : Nat)
    (a : AccessDescriptor) (ha : GprAcc a) (hp : a.ispair = true) (hh : a.highestaddressfirst = false)
    (A : BitVec 64) (hm : Asl.Mem.mapped σ.mem A (2 * 4) = false) (hlow : MemLow σ.mem)
    (k' : Spec.M Unit) :
    ((ldpswBody t t2 a ⟨64, A⟩ k').run σ).Bad := by
  unfold ldpswBody
  rw [bind_run]
  exact Outcome.Bad_bind_left _ _ (mem_read_pair_bad σ h 4 (by decide) A a ha hp hh hm hlow)

/-- The value STP stores: `Rt2` above `Rt`. -/
def stpVal (σ : St) (k t t2 : Nat) : Nat := (xval σ t2 (8 * k) ++ xval σ t (8 * k)).toNat

theorem concat_eq (k : Nat) (x y : BitVec (8 * k)) :
    (⟨8 * k, x⟩ : Bits).concat ⟨8 * k, y⟩ = ⟨8 * (2 * k), BitVec.ofNat _ (x ++ y).toNat⟩ := by
  show (⟨8 * k + 8 * k, x ++ y⟩ : Bits) = _
  apply bits_mk_eq (by omega)
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (pow_lt2 k x y)]

theorem stpBody_run (σ : St) (h : Inv σ) (k : Nat) (hk : k = 4 ∨ k = 8) (t t2 : BitVec 5)
    (a : AccessDescriptor) (ha : GprAcc a) (hp : a.ispair = true) (hh : a.highestaddressfirst = false)
    (A : BitVec 64) (ht : t.toNat < 31 → (σ._R t.toNat).w = 64) (ht2 : t2.toNat < 31 → (σ._R t2.toNat).w = 64)
    (hm : Asl.Mem.mapped σ.mem A (2 * k) = true) (hlow : MemLow σ.mem) (k' : Spec.M Unit) :
    (stpBody k t.toNat t2.toNat a ⟨64, A⟩ k').run σ =
      k'.run (stored σ A (Nat.toBytes (2 * k) (stpVal σ k t.toNat t2.toNat))) := by
  have hx1 := X_zr_run σ t ((8 * k : Nat) : Int) (by omega) ht
  have hx2 := X_zr_run σ t2 ((8 * k : Nat) : Int) (by omega) ht2
  simp only [Int.toNat_natCast] at hx1 hx2
  have hw := mem_write_pair σ h k hk A a ha hp hh
    (BitVec.ofNat _ (xval σ t2.toNat (8 * k) ++ xval σ t.toNat (8 * k)).toNat) hm hlow
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (pow_lt2 k _ _)] at hw
  unfold stpBody
  simp only [bind_run, hx1, hx2, Outcome.ok_bind', ha.acctype, bigEndian_run σ h, Bool.false_eq_true,
    ite_false, concat_eq, hw, stpVal]

theorem stpBody_bad (σ : St) (h : Inv σ) (k : Nat) (hk : k = 4 ∨ k = 8) (t t2 : BitVec 5)
    (a : AccessDescriptor) (ha : GprAcc a) (hp : a.ispair = true) (hh : a.highestaddressfirst = false)
    (A : BitVec 64) (ht : t.toNat < 31 → (σ._R t.toNat).w = 64) (ht2 : t2.toNat < 31 → (σ._R t2.toNat).w = 64)
    (hm : Asl.Mem.mapped σ.mem A (2 * k) = false) (hlow : MemLow σ.mem) (k' : Spec.M Unit) :
    ((stpBody k t.toNat t2.toNat a ⟨64, A⟩ k').run σ).Bad := by
  have hx1 := X_zr_run σ t ((8 * k : Nat) : Int) (by omega) ht
  have hx2 := X_zr_run σ t2 ((8 * k : Nat) : Int) (by omega) ht2
  simp only [Int.toNat_natCast] at hx1 hx2
  unfold stpBody
  simp only [bind_run, hx1, hx2, Outcome.ok_bind', ha.acctype, bigEndian_run σ h, Bool.false_eq_true,
    ite_false, concat_eq]
  exact Outcome.Bad_bind_left _ _ (mem_write_pair_bad σ h k hk A a ha hp hh _ hm hlow)

theorem pairRest_run (σ σ' : St) (h : Inv σ) (h' : Inv σ') (ix : Option Index) (n : Nat) (hn : n < 32)
    (off : BitVec 64) (a : AccessDescriptor) (hel : a.el = Bits.lit 2 0)
    (body : Bits → Spec.M Unit → Spec.M Unit) (b : BitVec 64)
    (hb : ∀ k' : Spec.M Unit, (body ⟨64, pairAddr ix b off⟩ k').run σ = k'.run σ') :
    (pairRest ix n off a body ⟨64, b⟩).run σ = .ok ((), wbOpt ix σ' n (b + off)) := by
  cases ix with
  | none =>
    simp only [pairAddr] at hb
    unfold pairRest
    rw [bind_run, addressAdd_run σ h _ _ a rfl hel, Outcome.ok_bind']
    simp only [BitVec.setWidth_eq]
    rw [hb]; rfl
  | some i =>
    cases i with
    | Pre =>
      simp only [pairAddr] at hb
      unfold pairRest
      rw [bind_run, addressAdd_run σ h _ _ a rfl hel, Outcome.ok_bind']
      simp only [BitVec.setWidth_eq]
      rw [hb, wbk_run _ h'.el0 n hn]; rfl
    | Post =>
      simp only [pairAddr] at hb
      unfold pairRest
      rw [hb, bind_run, addressAdd_run σ' h' _ _ a rfl hel, Outcome.ok_bind']
      simp only [BitVec.setWidth_eq]
      exact wbk_run _ h'.el0 n hn _

theorem pairRest_bad (σ : St) (h : Inv σ) (ix : Option Index) (n : Nat)
    (off : BitVec 64) (a : AccessDescriptor) (hel : a.el = Bits.lit 2 0)
    (body : Bits → Spec.M Unit → Spec.M Unit) (b : BitVec 64)
    (hb : ∀ k' : Spec.M Unit, ((body ⟨64, pairAddr ix b off⟩ k').run σ).Bad) :
    ((pairRest ix n off a body ⟨64, b⟩).run σ).Bad := by
  cases ix with
  | none =>
    simp only [pairAddr] at hb
    unfold pairRest
    rw [bind_run, addressAdd_run σ h _ _ a rfl hel, Outcome.ok_bind']
    simp only [BitVec.setWidth_eq]
    exact hb _
  | some i =>
    cases i with
    | Pre =>
      simp only [pairAddr] at hb
      unfold pairRest
      rw [bind_run, addressAdd_run σ h _ _ a rfl hel, Outcome.ok_bind']
      simp only [BitVec.setWidth_eq]
      exact hb _
    | Post =>
      simp only [pairAddr] at hb
      exact hb _

/-! ## The classes' runs -/

theorem pair_all (σ : St) (h : Inv σ) (memop : MemOp) (ix : Option Index) (base : RegOrSp .W64)
    (t t2 : Nat) (off : BitVec 64) (body : AccessDescriptor → Bits → Spec.M Unit → Spec.M Unit)
    (hsp : σ._SP_EL0.w = 64) (hR : ∀ r : XReg, (σ._R r.num).w = 64)
    (hal : (regField base).toNat = 31 → (baseVal σ 31).toNat % 16 = 0 ∨ ¬ StackAlignChecked σ)
    (σ' : St) (h' : Inv σ')
    (hb : ∀ a, GprAcc a → a.ispair = true → a.highestaddressfirst = false → ∀ k' : Spec.M Unit,
      (body a ⟨64, pairAddr ix (baseVal σ (regField base).toNat) off⟩ k').run σ = k'.run σ') :
    (pairRun memop ix (regField base).toNat t t2 off body σ).All
      (fun q => q.2 = wbOpt ix σ' (regField base).toNat (baseVal σ (regField base).toNat + off))
      (fun _ => False) := by
  unfold pairRun
  rw [Outcome.All_bind]
  refine createAcc2_all σ h _ _ _ _ _ _ (fun a ha hp hh => ?_)
  dsimp only
  unfold withBase
  rw [base_run' σ h base hsp hR hal, pairRest_run σ σ' h h' ix _ (regField base).isLt off a ha.el _ _
    (hb a ha hp hh)]
  exact rfl

theorem pair_bad (σ : St) (h : Inv σ) (memop : MemOp) (ix : Option Index) (base : RegOrSp .W64)
    (t t2 : Nat) (off : BitVec 64) (body : AccessDescriptor → Bits → Spec.M Unit → Spec.M Unit)
    (hsp : σ._SP_EL0.w = 64) (hR : ∀ r : XReg, (σ._R r.num).w = 64)
    (hal : (regField base).toNat = 31 → (baseVal σ 31).toNat % 16 = 0)
    (hb : ∀ a, GprAcc a → a.ispair = true → a.highestaddressfirst = false → ∀ k' : Spec.M Unit,
      ((body a ⟨64, pairAddr ix (baseVal σ (regField base).toNat) off⟩ k').run σ).Bad) :
    (pairRun memop ix (regField base).toNat t t2 off body σ).Bad := by
  unfold pairRun
  apply Outcome.Bad_bind_right
  apply createAcc2_ex _ h
  intro a ha hp hh
  unfold withBase
  rw [base_run σ h base hsp hR hal]
  exact pairRest_bad σ h ix _ off a ha.el _ _ (hb a ha hp hh)

theorem pair_sp_bad (σ : St) (h : Inv σ) (memop : MemOp) (ix : Option Index) (t t2 : Nat)
    (off : BitVec 64) (body : AccessDescriptor → Bits → Spec.M Unit → Spec.M Unit)
    (sp : BitVec 64) (hsp : σ._SP_EL0 = ⟨64, sp⟩) (hc : StackAlignChecked σ) (ha : sp.toNat % 16 ≠ 0) :
    (pairRun memop ix 31 t t2 off body σ).Bad := by
  unfold pairRun
  apply Outcome.Bad_bind_right
  apply createAcc2_ex _ h
  intro a _ _ _
  exact base_sp_bad σ h sp hsp hc ha _


/-! ## Kraken's side -/

theorem load_all (s : MachineData) (addr : BitVec 64) (mw : MemWidth) (ret : mw.type → MachineData → Effects)
    (post : MachineState → Prop) :
    (s.load addr mw ret).All post ↔
      ∃ bs, Mem.loadBytes s.dmem addr mw.bytes = some bs ∧
        (ret (BitVec.ofNat mw.bits (Nat.ofBytes bs)) s).All post := by
  simp only [MachineData.load_eq]
  rw [Kraken.Effects.All_require_read_access]
  split
  · rename_i i heq
    simp only [_root_.Mem.loadInt] at heq
    obtain ⟨bs, hbs, rfl⟩ := Option.map_eq_some_iff.mp heq
    constructor
    · intro hp; exact ⟨bs, hbs, by simpa [Int.ofBytes_eq] using hp⟩
    · rintro ⟨bs', hbs', hp⟩
      rw [hbs] at hbs'; cases hbs'
      simpa [Int.ofBytes_eq] using hp
  · rename_i heq
    simp only [_root_.Mem.loadInt] at heq
    simp only [Kraken.Effects.All, false_iff, not_exists, not_and]
    intro bs hbs; simp [hbs] at heq

theorem store_all (s : MachineData) (addr : BitVec 64) (mw : MemWidth) (v : mw.type)
    (next : MachineData → Effects) (post : MachineState → Prop) :
    (s.store addr v next).All post ↔
      (∃ bs, Mem.loadBytes s.dmem addr mw.bytes = some bs) ∧
        (next { s with dmem := Mem.storeInt s.dmem addr mw.bytes v.toInt }).All post := by
  simp only [MachineData.store_eq]
  rw [Kraken.Effects.All_require_write_access]
  split
  · rename_i i heq
    simp only [_root_.Mem.loadInt, Option.map_eq_some_iff] at heq
    obtain ⟨bs, hbs, -⟩ := heq
    exact ⟨fun hp => ⟨⟨bs, hbs⟩, hp⟩, fun h => h.2⟩
  · rename_i heq
    simp only [_root_.Mem.loadInt, Option.map_eq_none_iff] at heq
    simp [heq, Kraken.Effects.All]

/-- Kraken's registers once the address is computed: the base written back when indexed. -/
def kregs [Kraken.Labels] (ix : Option Index) (s : MachineData) (base : RegOrSp .W64) (c : ConstExpr)
    (p : Std.Rco Int64) : Reg64s :=
  match ix with
  | none => s.regs
  | some _ => s.regs.setRegOrSp base (knew s base c p)

/-- Kraken's access address: the base when post-indexed, base plus offset otherwise. -/
def kaddrP [Kraken.Labels] (s : MachineData) (base : RegOrSp .W64) (c : ConstExpr) (p : Std.Rco Int64)
    (ix : Option Index) : BitVec 64 :=
  match ix with
  | some .Post => s.regs.getRegOrSp base
  | _ => knew s base c p

theorem kraken_ldp [Kraken.Labels] (w : RegWidth) (d1 d2 : RegOrZr w) (base : RegOrSp .W64) (c : ConstExpr)
    (ix : Option Index) (s : MachineData) (p : Std.Rco Int64) (post : MachineState → Prop) :
    (KrakenASL.Kraken.run ⟨w, .LDP d1 d2 ⟨base, .imm ⟨c, ix⟩⟩⟩ s p).All post ↔
      StackFine s base ∧ ∃ b1 b2, Mem.loadBytes s.dmem (kaddrP s base c p ix) w.bytes = some b1 ∧
        Mem.loadBytes s.dmem (kaddrP s base c p ix + BitVec.ofNat 64 w.bytes) w.bytes = some b2 ∧
        post ⟨{ s with
          regs := ((kregs ix s base c p).setRegOrZr d1 (BitVec.ofNat w.bits (Nat.ofBytes b1))).setRegOrZr
            d2 (BitVec.ofNat w.bits (Nat.ofBytes b2)) }, p.upper⟩ := by
  obtain ⟨b, _⟩ := base
  cases b with
  | SP =>
    rcases ix with _ | _ | _ <;>
    · simp only [KrakenASL.Kraken.run, Instr.interp, Operation.interp,
        AddrExpr.checkSPAlignment, AddrExpr.eval,
        MachineData.setRegOrZr, StackFine, RegOrSp.base, exec_all, kaddrP, kregs, knew, BitVec.signed,
        BitVec.ofInt_toInt, RegWidth.bytesv, MemWidth.bytesv]
      rw [show (RegOrSp.SP : RegOrSp .W64) = RegOrSp.low .SP .W64 from rfl, getSP, sp_bne]
      by_cases ha : s.regs.SP.toBitVec.toNat % 16 = 0
      · simp only [ha, decide_true, Bool.not_true, Bool.false_eq_true, ite_false, true_implies, true_and]
        cases w <;>
        · rw [load_all]
          simp only [load_all, Kraken.Effects.All]
          exact ⟨fun ⟨b1, h1, b2, h2, hp⟩ => ⟨b1, b2, h1, h2, hp⟩,
            fun ⟨b1, b2, h1, h2, hp⟩ => ⟨b1, h1, b2, h2, hp⟩⟩
      · simp only [UInt64.toNat_toBitVec] at ha
        simp [ha, Kraken.Effects.All]
  | reg x =>
    rcases ix with _ | _ | _ <;>
    · simp only [KrakenASL.Kraken.run, Instr.interp, Operation.interp,
        AddrExpr.checkSPAlignment, AddrExpr.eval,
        MachineData.setRegOrZr, StackFine, RegOrSp.base, exec_all, kaddrP, kregs, knew, BitVec.signed,
        BitVec.ofInt_toInt, RegWidth.bytesv, MemWidth.bytesv, reduceCtorEq, false_implies, true_and]
      cases w <;>
      · rw [load_all]
        simp only [load_all, Kraken.Effects.All]
        exact ⟨fun ⟨b1, h1, b2, h2, hp⟩ => ⟨b1, b2, h1, h2, hp⟩,
          fun ⟨b1, b2, h1, h2, hp⟩ => ⟨b1, h1, b2, h2, hp⟩⟩

theorem kraken_ldpsw [Kraken.Labels] (d1 d2 : RegOrZr .W64) (base : RegOrSp .W64) (c : ConstExpr)
    (ix : Option Index) (s : MachineData) (p : Std.Rco Int64) (post : MachineState → Prop) :
    (KrakenASL.Kraken.run ⟨.W64, .LDPSW d1 d2 ⟨base, .imm ⟨c, ix⟩⟩⟩ s p).All post ↔
      StackFine s base ∧ ∃ b1 b2, Mem.loadBytes s.dmem (kaddrP s base c p ix) 4 = some b1 ∧
        Mem.loadBytes s.dmem (kaddrP s base c p ix + BitVec.ofNat 64 4) 4 = some b2 ∧
        post ⟨{ s with
          regs := ((kregs ix s base c p).setRegOrZr d1
              ((BitVec.ofNat 32 (Nat.ofBytes b1)).signExtend 64)).setRegOrZr
            d2 ((BitVec.ofNat 32 (Nat.ofBytes b2)).signExtend 64) }, p.upper⟩ := by
  obtain ⟨b, _⟩ := base
  cases b with
  | SP =>
    rcases ix with _ | _ | _ <;>
    · simp only [KrakenASL.Kraken.run, Instr.interp, Operation.interp,
        AddrExpr.checkSPAlignment, AddrExpr.eval,
        MachineData.setRegOrZr, StackFine, RegOrSp.base, exec_all, kaddrP, kregs, knew, BitVec.signed,
        BitVec.ofInt_toInt, MemWidth.bytesv]
      rw [show (RegOrSp.SP : RegOrSp .W64) = RegOrSp.low .SP .W64 from rfl, getSP, sp_bne]
      by_cases ha : s.regs.SP.toBitVec.toNat % 16 = 0
      · simp only [ha, decide_true, Bool.not_true, Bool.false_eq_true, ite_false, true_implies, true_and]
        rw [load_all]
        simp only [load_all, Kraken.Effects.All]
        exact ⟨fun ⟨b1, h1, b2, h2, hp⟩ => ⟨b1, b2, h1, h2, hp⟩,
          fun ⟨b1, b2, h1, h2, hp⟩ => ⟨b1, h1, b2, h2, hp⟩⟩
      · simp only [UInt64.toNat_toBitVec] at ha
        simp [ha, Kraken.Effects.All]
  | reg x =>
    rcases ix with _ | _ | _ <;>
    · simp only [KrakenASL.Kraken.run, Instr.interp, Operation.interp,
        AddrExpr.checkSPAlignment, AddrExpr.eval,
        MachineData.setRegOrZr, StackFine, RegOrSp.base, exec_all, kaddrP, kregs, knew, BitVec.signed,
        BitVec.ofInt_toInt, MemWidth.bytesv, reduceCtorEq, false_implies, true_and]
      rw [load_all]
      simp only [load_all, Kraken.Effects.All]
      exact ⟨fun ⟨b1, h1, b2, h2, hp⟩ => ⟨b1, b2, h1, h2, hp⟩,
        fun ⟨b1, b2, h1, h2, hp⟩ => ⟨b1, h1, b2, h2, hp⟩⟩

theorem kraken_stp [Kraken.Labels] (w : RegWidth) (s1 s2 : RegOrZr w) (base : RegOrSp .W64) (c : ConstExpr)
    (ix : Option Index) (s : MachineData) (p : Std.Rco Int64) (post : MachineState → Prop) :
    (KrakenASL.Kraken.run ⟨w, .STP s1 s2 ⟨base, .imm ⟨c, ix⟩⟩⟩ s p).All post ↔
      StackFine s base ∧ (∃ b1, Mem.loadBytes s.dmem (kaddrP s base c p ix) w.bytes = some b1) ∧
        (∃ b2, Mem.loadBytes (Mem.storeInt s.dmem (kaddrP s base c p ix) w.bytes (s.regs.getRegOrZr s1).toInt)
          (kaddrP s base c p ix + BitVec.ofNat 64 w.bytes) w.bytes = some b2) ∧
        post ⟨{ s with
          regs := kregs ix s base c p
          dmem := Mem.storeInt (Mem.storeInt s.dmem (kaddrP s base c p ix) w.bytes (s.regs.getRegOrZr s1).toInt)
            (kaddrP s base c p ix + BitVec.ofNat 64 w.bytes) w.bytes (s.regs.getRegOrZr s2).toInt }, p.upper⟩ := by
  obtain ⟨b, _⟩ := base
  cases b with
  | SP =>
    rcases ix with _ | _ | _ <;>
    · simp only [KrakenASL.Kraken.run, Instr.interp, Operation.interp,
        AddrExpr.checkSPAlignment, AddrExpr.eval,
        StackFine, RegOrSp.base, exec_all, kaddrP, kregs, knew, BitVec.signed,
        BitVec.ofInt_toInt, RegWidth.bytesv, MemWidth.bytesv]
      rw [show (RegOrSp.SP : RegOrSp .W64) = RegOrSp.low .SP .W64 from rfl, getSP, sp_bne]
      by_cases ha : s.regs.SP.toBitVec.toNat % 16 = 0
      · simp only [ha, decide_true, Bool.not_true, Bool.false_eq_true, ite_false, true_implies, true_and]
        cases w <;>
        · rw [store_all]
          simp only [store_all, Kraken.Effects.All]
      · simp only [UInt64.toNat_toBitVec] at ha
        simp [ha, Kraken.Effects.All]
  | reg x =>
    rcases ix with _ | _ | _ <;>
    · simp only [KrakenASL.Kraken.run, Instr.interp, Operation.interp,
        AddrExpr.checkSPAlignment, AddrExpr.eval,
        StackFine, RegOrSp.base, exec_all, kaddrP, kregs, knew, BitVec.signed,
        BitVec.ofInt_toInt, RegWidth.bytesv, MemWidth.bytesv, reduceCtorEq, false_implies, true_and]
      cases w <;>
      · rw [store_all]
        simp only [store_all, Kraken.Effects.All]

/-! ## Relating the states -/

theorem sext7 (q : Int) (h1 : -64 ≤ q) (h2 : q < 64) :
    (BitVec.ofInt 7 q).signExtend 64 = BitVec.ofInt 64 q := by
  apply BitVec.eq_of_toInt_eq
  rw [BitVec.toInt_signExtend_of_le (by decide), BitVec.toInt_ofInt, BitVec.toInt_ofInt]
  simp only [Int.bmod, Nat.reducePow]
  split <;> split <;> omega

theorem pairOff_eq (k b : Nat) (hkb : (k = 2 ∧ b = 4) ∨ (k = 3 ∧ b = 8)) (off : Int64)
    (hf : pairFits b off = true) :
    (BitVec.ofInt 7 (off.toInt / (b : Int))).signExtend 64 <<< k = BitVec.ofInt 64 off.toInt := by
  simp only [pairFits, decide_eq_true_eq] at hf
  rcases hkb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
  · rw [sext7 _ (by omega) (by omega), ← AddSubExt.ofInt_mul_pow]
    congr 1
    simp only [Int.reducePow]
    omega

theorem pairOff_w (w : RegWidth) (off : Int64) (hf : pairFits (w : MemWidth).bytes off = true) :
    (BitVec.ofInt 7 (off.toInt / ((w : MemWidth).bytes : Int))).signExtend 64 <<< pairScale w =
      BitVec.ofInt 64 off.toInt := by
  cases w
  · exact pairOff_eq 2 4 (.inl ⟨rfl, rfl⟩) off hf
  · exact pairOff_eq 3 8 (.inr ⟨rfl, rfl⟩) off hf

theorem knewP [Kraken.Labels] (s : MachineData) (pc : Int64) (σ : St) (hrel : Rel ⟨s, pc⟩ σ)
    (base : RegOrSp .W64) (c : ConstExpr) (p : Std.Rco Int64) :
    baseVal σ (regField base).toNat + BitVec.ofInt 64 (c.interp! p).toInt = knew s base c p := by
  rw [baseVal_eq s pc σ hrel, knew, BitVec.ofInt_add, BitVec.signed, BitVec.ofInt_toInt]

theorem pairAddr_eq [Kraken.Labels] (s : MachineData) (pc : Int64) (σ : St) (hrel : Rel ⟨s, pc⟩ σ)
    (base : RegOrSp .W64) (c : ConstExpr) (p : Std.Rco Int64) (ix : Option Index) :
    pairAddr ix (baseVal σ (regField base).toNat) (BitVec.ofInt 64 (c.interp! p).toInt) =
      kaddrP s base c p ix := by
  cases ix with
  | none => exact knewP s pc σ hrel base c p
  | some i =>
    cases i with
    | Pre => exact knewP s pc σ hrel base c p
    | Post => exact baseVal_eq s pc σ hrel base

theorem rel_kregs [Kraken.Labels] (s : MachineData) (pc : Int64) (σ : St) (hrel : Rel ⟨s, pc⟩ σ)
    (base : RegOrSp .W64) (c : ConstExpr) (p : Std.Rco Int64) (ix : Option Index) :
    Rel ⟨{ s with regs := kregs ix s base c p }, pc⟩ (wbOpt ix σ (regField base).toNat (knew s base c p)) := by
  cases ix with
  | none => exact hrel
  | some _ => exact rel_wb s pc σ hrel base _

theorem rel_wr {w} (s : MachineData) (pc : Int64) (σ : St) (hrel : Rel ⟨s, pc⟩ σ) (d : RegOrZr w)
    (v : BitVec w.bits) :
    Rel ⟨{ s with regs := s.regs.setRegOrZr d v }, pc⟩ (MovWide.wr σ (zrField d).toNat (v.setWidth 64)) := by
  have h := MovWide.rel_post s pc (pc + 4) σ hrel d v (by rw [Int64.toBitVec_add]; rfl)
  exact ⟨h.gpr, h.sp, h.n, h.z, h.c, h.v, by unfold MovWide.wr; split <;> exact hrel.pc, h.mem, h.memLow⟩

theorem rel_ld2 {w} (s : MachineData) (pc pc' : Int64) (σ : St) (hrel : Rel ⟨s, pc⟩ σ) (d1 d2 : RegOrZr w)
    (v1 v2 : BitVec w.bits) (hpc : pc'.toBitVec = pc.toBitVec + 4) :
    Rel ⟨{ s with regs := (s.regs.setRegOrZr d1 v1).setRegOrZr d2 v2 }, pc'⟩
      (MovWide.movPost (MovWide.wr σ (zrField d1).toNat (v1.setWidth 64)) (zrField d2).toNat (v2.setWidth 64)) :=
  MovWide.rel_post _ pc pc' _ (rel_wr s pc σ hrel d1 v1) d2 v2 hpc

theorem wr_inv (σ : St) (h : Inv σ) (t : Nat) (v : BitVec 64) :
    Inv (MovWide.wr σ t v) ∧ (MovWide.wr σ t v).fixed = σ.fixed ∧ (MovWide.wr σ t v).frame = σ.frame := by
  unfold MovWide.wr; split <;> exact ⟨h.of_fixed rfl, rfl, rfl⟩

theorem wbOpt_inv (ix : Option Index) (σ : St) (h : Inv σ) (n : Nat) (v : BitVec 64) :
    Inv (wbOpt ix σ n v) ∧ (wbOpt ix σ n v).fixed = σ.fixed ∧ (wbOpt ix σ n v).frame = σ.frame := by
  cases ix with
  | none => exact ⟨h, rfl, rfl⟩
  | some _ => exact wb_inv σ h n v

theorem kb_wr (σ : St) (t : Nat) (v : BitVec 64) : (MovWide.wr σ t v).krakenBranched = σ.krakenBranched := by
  unfold MovWide.wr AddImm.St.setX'; split <;> rfl

theorem kb_wbOpt (ix : Option Index) (σ : St) (n : Nat) (v : BitVec 64) :
    (wbOpt ix σ n v).krakenBranched = σ.krakenBranched := by
  cases ix with
  | none => rfl
  | some _ =>
    show (wbSt σ n v).krakenBranched = _
    unfold wbSt AddImm.St.setX'; split <;> rfl

theorem fin_ld (ix : Option Index) (n t t2 : Nat) (hno : PairNoOverlap ix n t t2) (σ : St)
    (v1 v2 nb : BitVec 64) :
    { wbOpt ix (MovWide.wr (MovWide.wr { σ with krakenBranched := false } t v1) t2 v2) n nb with
      «_PC» := (wbOpt ix (MovWide.wr (MovWide.wr { σ with krakenBranched := false } t v1) t2 v2) n nb)._PC.add
        (Bits.lit 64 4) } =
      MovWide.movPost (MovWide.wr (wbOpt ix σ n nb) t v1) t2 v2 := by
  cases ix with
  | none =>
    unfold wbOpt MovWide.movPost MovWide.wr AddImm.St.setX'
    by_cases h2 : t = 31 <;> by_cases h3 : t2 = 31 <;> simp only [h2, h3, ↓reduceIte]
  | some _ =>
    rcases hno with h | ⟨h1, h2⟩
    · cases h
    simp only [wbOpt]
    rw [wb_wr_comm _ _ _ h2, wb_wr_comm _ _ _ h1]
    unfold MovWide.movPost MovWide.wr wbSt AddImm.St.setX'
    by_cases h4 : n = 31 <;> by_cases h5 : t = 31 <;> by_cases h6 : t2 = 31 <;>
      simp only [h4, h5, h6, ↓reduceIte]

/-- The spec state facts the Undefined-instruction run of a pair needs. -/
structure PairUndefSt (σ : St) : Prop extends UndefSt σ where
  ldp : σ.oracle_ConstrainUnpredictable .Unpredictable_LDPOVERLAP = .Constraint_UNDEF

/-! ## Memory: Kraken's two accesses and the spec's one -/

theorem kmem_iff (m : Asl.Mem) (A : BitVec 64) (k : Nat) (hk : k ≤ 8) (bs : List UInt8) (hb : bs.length = k) :
    ((∃ b1, m.loadBytes A k = some b1) ∧ (∃ b2, (m.storeBytes A bs).loadBytes (A + BitVec.ofNat 64 k) k = some b2)) ↔
      Asl.Mem.mapped m A (2 * k) = true := by
  constructor
  · rintro ⟨⟨b1, h1⟩, ⟨b2, h2⟩⟩
    have hm2 : Asl.Mem.mapped m (A + BitVec.ofNat 64 k) k = true := by
      cases h : Asl.Mem.mapped m (A + BitVec.ofNat 64 k) k
      · have := mapped_store_lo m A k hk bs hb h
        rw [mapped_of_loadBytes h2] at this
        cases this
      · rfl
    obtain ⟨b2', h2'⟩ := loadBytes_of_mapped hm2
    rw [show 2 * k = k + k by omega]
    exact mapped_of_loadBytes (loadBytes_append m A k b1 b2' h1 h2')
  · intro hm
    rw [show 2 * k = k + k by omega] at hm
    obtain ⟨h1, h2⟩ := mapped_split m A k k hm
    exact ⟨loadBytes_of_mapped h1, loadBytes_of_mapped (mapped_storeBytes m A bs _ k (by omega) h2)⟩

theorem stp_mem (m : Asl.Mem) (A : BitVec 64) (k : Nat) (hk : k ≤ 8) (n1 n2 : Nat) (h1 : n1 < 2 ^ (8 * k)) :
    (m.storeBytes A (Nat.toBytes k n1)).storeBytes (A + BitVec.ofNat 64 k) (Nat.toBytes k n2) =
      m.storeBytes A (Nat.toBytes (2 * k) (n2 * 2 ^ (8 * k) + n1)) := by
  have hpos : 0 < 2 ^ (8 * k) := Nat.two_pow_pos _
  rw [Nat.add_comm, show 2 * k = k + k by omega, toBytes_add,
    storeBytes_append _ _ _ _ (by simp only [Nat.toBytes_length]; omega), Nat.toBytes_length, pow256,
    ← toBytes_mod k (n1 + _), pow256, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt h1,
    Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt h1, Nat.zero_add]

theorem xval_bits {w : RegWidth} (σ : St) (t : Nat) :
    (xval σ t w.bits).toNat = (xval σ t (8 * w.bytes)).toNat := by cases w <;> rfl

theorem rel_stp {w : RegWidth} (s : MachineData) (pc pc' : Int64) (σ : St) (hrel : Rel ⟨s, pc⟩ σ)
    (s1 s2 : RegOrZr w) (A : BitVec 64) (hpc : pc'.toBitVec = pc.toBitVec + 4)
    (hm : Asl.Mem.mapped s.dmem A (2 * w.bytes) = true) :
    Rel ⟨{ s with dmem := (Mem.storeInt (Mem.storeInt s.dmem A w.bytes (s.regs.getRegOrZr s1).toInt)
        (A + BitVec.ofNat 64 w.bytes) w.bytes (s.regs.getRegOrZr s2).toInt) }, pc'⟩
      (strPost σ A (Nat.toBytes (2 * w.bytes) (stpVal σ w.bytes (zrField s1).toNat (zrField s2).toNat))) := by
  obtain ⟨hm1, hm2⟩ := mapped_split s.dmem A w.bytes w.bytes (by rw [← Nat.two_mul]; exact hm)
  refine ⟨hrel.gpr, hrel.sp, hrel.n, hrel.z, hrel.c, hrel.v, ?_, ?_,
    memLow_storeInt (memLow_storeInt hrel.memLow _ _ _ hm1) _ _ _ ?_⟩
  rotate_left 2
  · rw [storeInt_eq_storeBytes]
    exact mapped_storeBytes _ _ _ _ _ (by rw [Int.toBytes_length]; cases w <;> decide) hm2
  · simp only [strPost, stored, Asl.Bits.add, Asl.Bits.lit, Asl.Bits.like, hpc]; rw [hrel.pc]; rfl
  · simp only [strPost, stored]
    rw [storeInt_eq, storeInt_eq, ← Branch.xval_w s pc σ hrel s1, ← Branch.xval_w s pc σ hrel s2, hrel.mem]
    unfold stpVal
    rw [BitVec.toNat_append_eq_mul_add, xval_bits, xval_bits]
    exact (stp_mem _ _ _ (by cases w <;> decide) _ _ (BitVec.isLt _)).symm

theorem kraken_stp' [Kraken.Labels] (w : RegWidth) (s1 s2 : RegOrZr w) (base : RegOrSp .W64) (c : ConstExpr)
    (ix : Option Index) (s : MachineData) (p : Std.Rco Int64) (post : MachineState → Prop) :
    (KrakenASL.Kraken.run ⟨w, .STP s1 s2 ⟨base, .imm ⟨c, ix⟩⟩⟩ s p).All post ↔
      StackFine s base ∧ Asl.Mem.mapped s.dmem (kaddrP s base c p ix) (2 * w.bytes) = true ∧
        post ⟨{ s with
          regs := kregs ix s base c p
          dmem := Mem.storeInt (Mem.storeInt s.dmem (kaddrP s base c p ix) w.bytes (s.regs.getRegOrZr s1).toInt)
            (kaddrP s base c p ix + BitVec.ofNat 64 w.bytes) w.bytes (s.regs.getRegOrZr s2).toInt }, p.upper⟩ := by
  have h := kmem_iff s.dmem (kaddrP s base c p ix) w.bytes (by cases w <;> decide)
    (Nat.toBytes w.bytes (s.regs.getRegOrZr s1).toNat) (Nat.toBytes_length _ _)
  rw [← storeInt_eq] at h
  rw [kraken_stp]
  constructor
  · rintro ⟨a, b, c', d⟩; exact ⟨a, h.mp ⟨b, c'⟩, d⟩
  · rintro ⟨a, b, d⟩; exact ⟨a, (h.mpr b).1, (h.mpr b).2, d⟩

/-! ## Agreement -/

theorem ld_core [Kraken.Labels] (i : Instr) {w : RegWidth} (k : Nat) (val : List UInt8 → BitVec w.bits)
    (d1 d2 : RegOrZr w) (base : RegOrSp .W64) (c : ConstExpr) (ix : Option Index) (p : Std.Rco Int64)
    (cls : Cls) (word : BitVec 32) (body : AccessDescriptor → Bits → Spec.M Unit → Spec.M Unit)
    (hne : PairNoOverlap ix (regField base).toNat (zrField d1).toNat (zrField d2).toNat)
    (hmatch : cls.encodings.any (·.matches word) = true)
    (heq : ∀ σ, Inv σ → (Cls.run cls ⟨32, word⟩).run σ =
      pairRun .MemOp_LOAD ix (regField base).toNat (zrField d1).toNat (zrField d2).toNat
        (BitVec.ofInt 64 (c.interp! p).toInt) body σ)
    (hbody : ∀ σ, Inv σ → ∀ a, GprAcc a → a.ispair = true → a.highestaddressfirst = false →
      ∀ (A : BitVec 64) b1 b2, σ.mem.loadBytes A k = some b1 →
        σ.mem.loadBytes (A + BitVec.ofNat 64 k) k = some b2 → MemLow σ.mem → ∀ k' : Spec.M Unit,
        (body a ⟨64, A⟩ k').run σ = k'.run (MovWide.wr (MovWide.wr σ (zrField d1).toNat ((val b1).setWidth 64))
          (zrField d2).toNat ((val b2).setWidth 64)))
    (hbad : ∀ σ, Inv σ → ∀ a, GprAcc a → a.ispair = true → a.highestaddressfirst = false →
      ∀ (A : BitVec 64), Asl.Mem.mapped σ.mem A (2 * k) = false → MemLow σ.mem → ∀ k' : Spec.M Unit,
        ((body a ⟨64, A⟩ k').run σ).Bad)
    (hkr : ∀ s post, (KrakenASL.Kraken.run i s p).All post ↔
      StackFine s base ∧ ∃ b1 b2, Mem.loadBytes s.dmem (kaddrP s base c p ix) k = some b1 ∧
        Mem.loadBytes s.dmem (kaddrP s base c p ix + BitVec.ofNat 64 k) k = some b2 ∧
        post ⟨{ s with regs := ((kregs ix s base c p).setRegOrZr d1 (val b1)).setRegOrZr d2 (val b2) }, p.upper⟩)
    (hsp : base.base = .SP → i.spBase = true) :
    SoundForAnyPC i ⟨cls, word⟩ p ∧ CompleteForAnyPC i ⟨cls, word⟩ p := by
  have setup : ∀ s σ, Setting s p σ →
      Inv { σ with krakenBranched := false } ∧ Rel ⟨s, p.lower⟩ { σ with krakenBranched := false } ∧
      ({ σ with krakenBranched := false } : St)._SP_EL0.w = 64 ∧
      (∀ r : XReg, (({ σ with krakenBranched := false } : St)._R r.num).w = 64) ∧
      pairAddr ix (baseVal { σ with krakenBranched := false } (regField base).toNat)
        (BitVec.ofInt 64 (c.interp! p).toInt) = kaddrP s base c p ix ∧
      baseVal { σ with krakenBranched := false } (regField base).toNat + BitVec.ofInt 64 (c.interp! p).toInt =
        knew s base c p := by
    intro s σ hs
    have hrel0 := Branch.rel_kb s _ σ hs.rel
    exact ⟨hs.inv.of_fixed rfl, hrel0, by rw [hrel0.sp]; rfl, fun r => by rw [hrel0.gpr r]; rfl,
      pairAddr_eq s _ _ hrel0 base c p ix, knewP s _ _ hrel0 base c p⟩
  have hpost : ∀ s σ b1 b2, Setting s p σ →
      Inv (MovWide.movPost (MovWide.wr (wbOpt ix σ (regField base).toNat (knew s base c p)) (zrField d1).toNat
        ((val b1).setWidth 64)) (zrField d2).toNat ((val b2).setWidth 64)) ∧
      (MovWide.movPost (MovWide.wr (wbOpt ix σ (regField base).toNat (knew s base c p)) (zrField d1).toNat
        ((val b1).setWidth 64)) (zrField d2).toNat ((val b2).setWidth 64)).fixed = σ.fixed ∧
      (MovWide.movPost (MovWide.wr (wbOpt ix σ (regField base).toNat (knew s base c p)) (zrField d1).toNat
        ((val b1).setWidth 64)) (zrField d2).toNat ((val b2).setWidth 64)).frame = σ.frame ∧
      Rel ⟨{ s with regs := ((kregs ix s base c p).setRegOrZr d1 (val b1)).setRegOrZr d2 (val b2) }, p.upper⟩
        (MovWide.movPost (MovWide.wr (wbOpt ix σ (regField base).toNat (knew s base c p)) (zrField d1).toNat
          ((val b1).setWidth 64)) (zrField d2).toNat ((val b2).setWidth 64)) := by
    intro s σ b1 b2 hs
    have h1 := wbOpt_inv ix σ hs.inv (regField base).toNat (knew s base c p)
    have h2 := wr_inv _ h1.1 (zrField d1).toNat ((val b1).setWidth 64)
    have h3 := MovWide.inv_post _ (zrField d2).toNat ((val b2).setWidth 64) h2.1
    exact ⟨h3.1, h3.2.1.trans (h2.2.1.trans h1.2.1), h3.2.2.trans (h2.2.2.trans h1.2.2), rel_ld2 _ p.lower p.upper _
      (rel_kregs s p.lower σ hs.rel base c p ix) d1 d2 _ _ (by rw [hs.len]; simp)⟩
  have hcls : ∀ s σ b1 b2, Setting s p σ → StackFine s base →
      Mem.loadBytes s.dmem (kaddrP s base c p ix) k = some b1 →
      Mem.loadBytes s.dmem (kaddrP s base c p ix + BitVec.ofNat 64 k) k = some b2 →
      (Arm.run ⟨cls, word⟩ σ).All
        (fun q => q.2 = MovWide.movPost (MovWide.wr (wbOpt ix σ (regField base).toNat (knew s base c p))
          (zrField d1).toNat ((val b1).setWidth 64)) (zrField d2).toNat ((val b2).setWidth 64))
        (fun _ => False) := by
    intro s σ b1 b2 hs hst h1 h2
    obtain ⟨hi0, hrel0, hsp0, hR0, hA, hnb⟩ := setup s σ hs
    have h1' : ({ σ with krakenBranched := false } : St).mem.loadBytes
        (pairAddr ix (baseVal { σ with krakenBranched := false } (regField base).toNat)
          (BitVec.ofInt 64 (c.interp! p).toInt)) k = some b1 := by
      rw [hA, hrel0.mem]; exact h1
    have h2' : ({ σ with krakenBranched := false } : St).mem.loadBytes
        (pairAddr ix (baseVal { σ with krakenBranched := false } (regField base).toNat)
          (BitVec.ofInt 64 (c.interp! p).toInt) + BitVec.ofNat 64 k) k = some b2 := by
      rw [hA, hrel0.mem]; exact h2
    have hi' := (wr_inv _ (wr_inv _ hi0 (zrField d1).toNat ((val b1).setWidth 64)).1
      (zrField d2).toNat ((val b2).setWidth 64)).1
    have hall := pair_all _ hi0 .MemOp_LOAD ix base (zrField d1).toNat (zrField d2).toNat _ body hsp0 hR0
      (fun h => .inl (hal_of s _ _ hrel0 base hst h)) _ hi'
      (fun a ha hp hh k' => hbody _ hi0 a ha hp hh _ b1 b2 h1' h2' hrel0.memLowσ k')
    rw [← heq _ hi0] at hall
    exact arm_all ⟨cls, word⟩ σ _ _ hmatch (by rw [kb_wbOpt, kb_wr, kb_wr])
      (by rw [hnb]; exact fin_ld ix _ _ _ hne σ _ _ _) hall
  refine ⟨fun s σ post hs hk => ?_, fun s σ post hs harm => ?_⟩
  · rw [hkr] at hk
    obtain ⟨hst, b1, b2, h1, h2, hpk⟩ := hk
    refine Outcome.All_mono _ (fun q hq => ?_) (fun _ h => h) (hcls s σ b1 b2 hs hst h1 h2)
    obtain ⟨_, σ'⟩ := q
    simp only at hq
    subst hq
    obtain ⟨h1, h2, h2', h3⟩ := hpost s σ b1 b2 hs
    exact ⟨h1, h2, h2', _, h3, hpk⟩
  · rw [hkr]
    obtain ⟨hi0, hrel0, hsp0, hR0, hA, hnb⟩ := setup s σ hs.toSetting
    have hst : StackFine s base := by
      refine stackFine_of s σ base (fun hb => hs.pre (hsp hb))
        (fun hc hb ha => ?_)
      obtain ⟨r, _⟩ := base
      cases hb
      exact Outcome.not_All_of_Bad _ (arm_bad _ σ hmatch (by
        rw [heq _ hi0]
        exact pair_sp_bad _ hi0 _ _ _ _ _ _ _ (by rw [hrel0.sp]; rfl)
          (StackAlignChecked.krakenBranched false hc) ha)) harm
    have hal := hal_of s _ _ hrel0 base hst
    have hmap : Asl.Mem.mapped ({ σ with krakenBranched := false } : St).mem
        (pairAddr ix (baseVal { σ with krakenBranched := false } (regField base).toNat)
          (BitVec.ofInt 64 (c.interp! p).toInt)) (2 * k) = true := by
      cases hmap : Asl.Mem.mapped ({ σ with krakenBranched := false } : St).mem
          (pairAddr ix (baseVal { σ with krakenBranched := false } (regField base).toNat)
            (BitVec.ofInt 64 (c.interp! p).toInt)) (2 * k)
      · exact absurd harm fun harm => Outcome.not_All_of_Bad _ (arm_bad _ σ hmatch (by
          rw [heq _ hi0]
          exact pair_bad _ hi0 .MemOp_LOAD ix base (zrField d1).toNat (zrField d2).toNat _ body hsp0 hR0 hal
            (fun a ha hp hh k' => hbad _ hi0 a ha hp hh _ hmap hrel0.memLowσ k'))) harm
      · rfl
    rw [hA, hrel0.mem, show 2 * k = k + k by omega] at hmap
    obtain ⟨bs, hbs⟩ := loadBytes_of_mapped hmap
    obtain ⟨b1, b2, -, -, -, h1, h2⟩ := loadBytes_split _ _ _ _ hbs
    refine ⟨hst, b1, b2, h1, h2, ?_⟩
    obtain ⟨q, hq, hq'⟩ := Outcome.exists_of_All_All _ (hcls s σ b1 b2 hs.toSetting hst h1 h2) harm
    obtain ⟨_, σ'⟩ := q
    simp only at hq'
    subst hq'
    exact hq _ (hpost s σ b1 b2 hs.toSetting).2.2.2

theorem st_core [Kraken.Labels] (i : Instr) {w : RegWidth} (k : Nat) (hk : k = 4 ∨ k = 8)
    (s1 s2 : RegOrZr w) (base : RegOrSp .W64) (c : ConstExpr) (ix : Option Index) (p : Std.Rco Int64)
    (cls : Cls) (word : BitVec 32) (kmem : MachineData → Asl.Mem)
    (hmatch : cls.encodings.any (·.matches word) = true)
    (heq : ∀ σ, Inv σ → (Cls.run cls ⟨32, word⟩).run σ =
      pairRun .MemOp_STORE ix (regField base).toNat (zrField s1).toNat (zrField s2).toNat
        (BitVec.ofInt 64 (c.interp! p).toInt) (stpBody k (zrField s1).toNat (zrField s2).toNat) σ)
    (hrelm : ∀ s σ, Setting s p σ → Asl.Mem.mapped s.dmem (kaddrP s base c p ix) (2 * k) = true →
      Rel ⟨{ s with dmem := kmem s }, p.upper⟩
      (strPost σ (kaddrP s base c p ix) (Nat.toBytes (2 * k) (stpVal σ k (zrField s1).toNat (zrField s2).toNat))))
    (hkr : ∀ s post, (KrakenASL.Kraken.run i s p).All post ↔
      StackFine s base ∧ Asl.Mem.mapped s.dmem (kaddrP s base c p ix) (2 * k) = true ∧
        post ⟨{ s with regs := kregs ix s base c p, dmem := kmem s }, p.upper⟩)
    (hsp : base.base = .SP → i.spBase = true) :
    SoundForAnyPC i ⟨cls, word⟩ p ∧ CompleteForAnyPC i ⟨cls, word⟩ p := by
  have setup : ∀ s σ, Setting s p σ →
      Inv { σ with krakenBranched := false } ∧ Rel ⟨s, p.lower⟩ { σ with krakenBranched := false } ∧
      ({ σ with krakenBranched := false } : St)._SP_EL0.w = 64 ∧
      (∀ r : XReg, (({ σ with krakenBranched := false } : St)._R r.num).w = 64) ∧
      pairAddr ix (baseVal { σ with krakenBranched := false } (regField base).toNat)
        (BitVec.ofInt 64 (c.interp! p).toInt) = kaddrP s base c p ix ∧
      baseVal { σ with krakenBranched := false } (regField base).toNat + BitVec.ofInt 64 (c.interp! p).toInt =
        knew s base c p := by
    intro s σ hs
    have hrel0 := Branch.rel_kb s _ σ hs.rel
    exact ⟨hs.inv.of_fixed rfl, hrel0, by rw [hrel0.sp]; rfl, fun r => by rw [hrel0.gpr r]; rfl,
      pairAddr_eq s _ _ hrel0 base c p ix, knewP s _ _ hrel0 base c p⟩
  have hpost : ∀ s σ, Setting s p σ → Asl.Mem.mapped s.dmem (kaddrP s base c p ix) (2 * k) = true →
      Inv (wbOpt ix (strPost σ (kaddrP s base c p ix) (Nat.toBytes (2 * k)
        (stpVal σ k (zrField s1).toNat (zrField s2).toNat))) (regField base).toNat (knew s base c p)) ∧
      (wbOpt ix (strPost σ (kaddrP s base c p ix) (Nat.toBytes (2 * k)
        (stpVal σ k (zrField s1).toNat (zrField s2).toNat))) (regField base).toNat (knew s base c p)).fixed =
        σ.fixed ∧
      (wbOpt ix (strPost σ (kaddrP s base c p ix) (Nat.toBytes (2 * k)
        (stpVal σ k (zrField s1).toNat (zrField s2).toNat))) (regField base).toNat (knew s base c p)).frame =
        σ.frame ∧
      Rel ⟨{ s with regs := kregs ix s base c p, dmem := kmem s }, p.upper⟩
        (wbOpt ix (strPost σ (kaddrP s base c p ix) (Nat.toBytes (2 * k)
          (stpVal σ k (zrField s1).toNat (zrField s2).toNat))) (regField base).toNat (knew s base c p)) := by
    intro s σ hs hmk
    have h0 : Inv (strPost σ (kaddrP s base c p ix) (Nat.toBytes (2 * k)
        (stpVal σ k (zrField s1).toNat (zrField s2).toNat))) := hs.inv.of_fixed rfl
    have h1 := wbOpt_inv ix _ h0 (regField base).toNat (knew s base c p)
    exact ⟨h1.1, h1.2.1, h1.2.2.trans (strPost_frame ..), rel_kregs { s with dmem := kmem s } p.upper _ (hrelm s σ hs hmk) base c p ix⟩
  have hcls : ∀ s σ, Setting s p σ → StackFine s base →
      Asl.Mem.mapped s.dmem (kaddrP s base c p ix) (2 * k) = true →
      (Arm.run ⟨cls, word⟩ σ).All
        (fun q => q.2 = wbOpt ix (strPost σ (kaddrP s base c p ix) (Nat.toBytes (2 * k)
          (stpVal σ k (zrField s1).toNat (zrField s2).toNat))) (regField base).toNat (knew s base c p))
        (fun _ => False) := by
    intro s σ hs hst hmap
    obtain ⟨hi0, hrel0, hsp0, hR0, hA, hnb⟩ := setup s σ hs
    have hm : Asl.Mem.mapped ({ σ with krakenBranched := false } : St).mem
        (pairAddr ix (baseVal { σ with krakenBranched := false } (regField base).toNat)
          (BitVec.ofInt 64 (c.interp! p).toInt)) (2 * k) = true := by
      rw [hA, hrel0.mem]; exact hmap
    have hall := pair_all _ hi0 .MemOp_STORE ix base (zrField s1).toNat (zrField s2).toNat _
      (stpBody k (zrField s1).toNat (zrField s2).toNat) hsp0 hR0 (fun h => .inl (hal_of s _ _ hrel0 base hst h))
      (stored { σ with krakenBranched := false } (pairAddr ix (baseVal { σ with krakenBranched := false }
        (regField base).toNat) (BitVec.ofInt 64 (c.interp! p).toInt))
        (Nat.toBytes (2 * k) (stpVal { σ with krakenBranched := false } k (zrField s1).toNat (zrField s2).toNat)))
      (hi0.of_fixed rfl) (fun a ha hp hh k' => stpBody_run _ hi0 k hk (zrField s1) (zrField s2) a ha hp hh _
        (Branch.zr_R _ hR0 s1) (Branch.zr_R _ hR0 s2) hm hrel0.memLowσ k')
    rw [← heq _ hi0, hA, hnb] at hall
    refine arm_all ⟨cls, word⟩ σ _ _ hmatch ?_ ?_ hall
    · rw [kb_wbOpt]; rfl
    · cases ix with
      | none => rfl
      | some j => simp only [wbOpt]; unfold wbSt strPost AddImm.St.setX'; split <;> rfl
  refine ⟨fun s σ post hs hk => ?_, fun s σ post hs harm => ?_⟩
  · rw [hkr] at hk
    obtain ⟨hst, hmap, hpk⟩ := hk
    refine Outcome.All_mono _ (fun q hq => ?_) (fun _ h => h) (hcls s σ hs hst hmap)
    obtain ⟨_, σ'⟩ := q
    simp only at hq
    subst hq
    obtain ⟨h1, h2, h2', h3⟩ := hpost s σ hs hmap
    exact ⟨h1, h2, h2', _, h3, hpk⟩
  · rw [hkr]
    obtain ⟨hi0, hrel0, hsp0, hR0, hA, hnb⟩ := setup s σ hs.toSetting
    have hst : StackFine s base := by
      refine stackFine_of s σ base (fun hb => hs.pre (hsp hb))
        (fun hc hb ha => ?_)
      obtain ⟨r, _⟩ := base
      cases hb
      exact Outcome.not_All_of_Bad _ (arm_bad _ σ hmatch (by
        rw [heq _ hi0]
        exact pair_sp_bad _ hi0 _ _ _ _ _ _ _ (by rw [hrel0.sp]; rfl)
          (StackAlignChecked.krakenBranched false hc) ha)) harm
    have hal := hal_of s _ _ hrel0 base hst
    have hmap : Asl.Mem.mapped ({ σ with krakenBranched := false } : St).mem
        (pairAddr ix (baseVal { σ with krakenBranched := false } (regField base).toNat)
          (BitVec.ofInt 64 (c.interp! p).toInt)) (2 * k) = true := by
      cases hmap : Asl.Mem.mapped ({ σ with krakenBranched := false } : St).mem
          (pairAddr ix (baseVal { σ with krakenBranched := false } (regField base).toNat)
            (BitVec.ofInt 64 (c.interp! p).toInt)) (2 * k)
      · exact absurd harm fun harm => Outcome.not_All_of_Bad _ (arm_bad _ σ hmatch (by
          rw [heq _ hi0]
          exact pair_bad _ hi0 .MemOp_STORE ix base (zrField s1).toNat (zrField s2).toNat _ _ hsp0 hR0 hal
            (fun a ha hp hh k' => stpBody_bad _ hi0 k hk (zrField s1) (zrField s2) a ha hp hh _
              (Branch.zr_R _ hR0 s1) (Branch.zr_R _ hR0 s2) hmap hrel0.memLowσ k'))) harm
      · rfl
    rw [hA, hrel0.mem] at hmap
    refine ⟨hst, hmap, ?_⟩
    obtain ⟨q, hq, hq'⟩ := Outcome.exists_of_All_All _ (hcls s σ hs.toSetting hst hmap) harm
    obtain ⟨_, σ'⟩ := q
    simp only at hq'
    subst hq'
    exact hq _ (hpost s σ hs.toSetting hmap).2.2.2

/-! ## Unchecked stack alignment (for `completePre_needed`) -/

theorem ld_core_needed [Kraken.Labels] (i : Instr) {w : RegWidth} (k : Nat) (val : List UInt8 → BitVec w.bits)
    (d1 d2 : RegOrZr w) (base : RegOrSp .W64) (c : ConstExpr) (ix : Option Index) (p : Std.Rco Int64)
    (cls : Cls) (word : BitVec 32) (body : AccessDescriptor → Bits → Spec.M Unit → Spec.M Unit)
    (_hne : PairNoOverlap ix (regField base).toNat (zrField d1).toNat (zrField d2).toNat)
    (hmatch : cls.encodings.any (·.matches word) = true)
    (heq : ∀ σ, Inv σ → (Cls.run cls ⟨32, word⟩).run σ =
      pairRun .MemOp_LOAD ix (regField base).toNat (zrField d1).toNat (zrField d2).toNat
        (BitVec.ofInt 64 (c.interp! p).toInt) body σ)
    (hbody : ∀ σ, Inv σ → ∀ a, GprAcc a → a.ispair = true → a.highestaddressfirst = false →
      ∀ (A : BitVec 64) b1 b2, σ.mem.loadBytes A k = some b1 →
        σ.mem.loadBytes (A + BitVec.ofNat 64 k) k = some b2 → MemLow σ.mem → ∀ k' : Spec.M Unit,
        (body a ⟨64, A⟩ k').run σ = k'.run (MovWide.wr (MovWide.wr σ (zrField d1).toNat ((val b1).setWidth 64))
          (zrField d2).toNat ((val b2).setWidth 64)))
    (_hbad : ∀ σ, Inv σ → ∀ a, GprAcc a → a.ispair = true → a.highestaddressfirst = false →
      ∀ (A : BitVec 64), Asl.Mem.mapped σ.mem A (2 * k) = false → MemLow σ.mem → ∀ k' : Spec.M Unit,
        ((body a ⟨64, A⟩ k').run σ).Bad)
    (hkr : ∀ s post, (KrakenASL.Kraken.run i s p).All post ↔
      StackFine s base ∧ ∃ b1 b2, Mem.loadBytes s.dmem (kaddrP s base c p ix) k = some b1 ∧
        Mem.loadBytes s.dmem (kaddrP s base c p ix + BitVec.ofNat 64 k) k = some b2 ∧
        post ⟨{ s with regs := ((kregs ix s base c p).setRegOrZr d1 (val b1)).setRegOrZr d2 (val b2) }, p.upper⟩)
    (hb : base.base = .SP) :
    SpNeeded i ⟨cls, word⟩ p (fun s => kaddrP s base c p ix) (2 * k) := by
  refine ⟨fun s σ hs hn hmap => ?_, fun s ha hk => ha (((hkr s _).mp hk).1 hb)⟩
  have hrel0 := Branch.rel_kb s _ σ hs.rel
  have hi0 : Inv { σ with krakenBranched := false } := hs.inv.of_fixed rfl
  have hA := pairAddr_eq s _ _ hrel0 base c p ix
  rw [show 2 * k = k + k by omega] at hmap
  obtain ⟨bs, hbs⟩ := loadBytes_of_mapped hmap
  obtain ⟨b1, b2, -, -, -, h1, h2⟩ := loadBytes_split _ _ _ _ hbs
  have h1' : ({ σ with krakenBranched := false } : St).mem.loadBytes
      (pairAddr ix (baseVal { σ with krakenBranched := false } (regField base).toNat)
        (BitVec.ofInt 64 (c.interp! p).toInt)) k = some b1 := by
    rw [hA, hrel0.mem]; exact h1
  have h2' : ({ σ with krakenBranched := false } : St).mem.loadBytes
      (pairAddr ix (baseVal { σ with krakenBranched := false } (regField base).toNat)
        (BitVec.ofInt 64 (c.interp! p).toInt) + BitVec.ofNat 64 k) k = some b2 := by
    rw [hA, hrel0.mem]; exact h2
  have hi' := (wr_inv _ (wr_inv _ hi0 (zrField d1).toNat ((val b1).setWidth 64)).1
    (zrField d2).toNat ((val b2).setWidth 64)).1
  have hall := pair_all _ hi0 .MemOp_LOAD ix base (zrField d1).toNat (zrField d2).toNat _ body
    (by rw [hrel0.sp]; rfl) (fun r => by rw [hrel0.gpr r]; rfl) (fun _ => .inr (not_checked_kb hn)) _ hi'
    (fun a ha hp hh k' => hbody _ hi0 a ha hp hh _ b1 b2 h1' h2' hrel0.memLowσ k')
  rw [← heq _ hi0] at hall
  exact Outcome.All_mono _ (fun _ _ => trivial) (fun _ h => h)
    (arm_all ⟨cls, word⟩ σ _ _ hmatch (by rw [kb_wbOpt, kb_wr, kb_wr]) rfl hall)

theorem st_core_needed [Kraken.Labels] (i : Instr) {w : RegWidth} (k : Nat) (hk : k = 4 ∨ k = 8)
    (s1 s2 : RegOrZr w) (base : RegOrSp .W64) (c : ConstExpr) (ix : Option Index) (p : Std.Rco Int64)
    (cls : Cls) (word : BitVec 32) (kmem : MachineData → Asl.Mem)
    (hmatch : cls.encodings.any (·.matches word) = true)
    (heq : ∀ σ, Inv σ → (Cls.run cls ⟨32, word⟩).run σ =
      pairRun .MemOp_STORE ix (regField base).toNat (zrField s1).toNat (zrField s2).toNat
        (BitVec.ofInt 64 (c.interp! p).toInt) (stpBody k (zrField s1).toNat (zrField s2).toNat) σ)
    (_hrelm : ∀ s σ, Setting s p σ → Asl.Mem.mapped s.dmem (kaddrP s base c p ix) (2 * k) = true →
      Rel ⟨{ s with dmem := kmem s }, p.upper⟩
      (strPost σ (kaddrP s base c p ix) (Nat.toBytes (2 * k) (stpVal σ k (zrField s1).toNat (zrField s2).toNat))))
    (hkr : ∀ s post, (KrakenASL.Kraken.run i s p).All post ↔
      StackFine s base ∧ Asl.Mem.mapped s.dmem (kaddrP s base c p ix) (2 * k) = true ∧
        post ⟨{ s with regs := kregs ix s base c p, dmem := kmem s }, p.upper⟩)
    (hb : base.base = .SP) :
    SpNeeded i ⟨cls, word⟩ p (fun s => kaddrP s base c p ix) (2 * k) := by
  refine ⟨fun s σ hs hn hmap => ?_, fun s ha hk => ha (((hkr s _).mp hk).1 hb)⟩
  have hrel0 := Branch.rel_kb s _ σ hs.rel
  have hi0 : Inv { σ with krakenBranched := false } := hs.inv.of_fixed rfl
  have hR0 : ∀ r : XReg, (({ σ with krakenBranched := false } : St)._R r.num).w = 64 :=
    fun r => by rw [hrel0.gpr r]; rfl
  have hm : Asl.Mem.mapped ({ σ with krakenBranched := false } : St).mem
      (pairAddr ix (baseVal { σ with krakenBranched := false } (regField base).toNat)
        (BitVec.ofInt 64 (c.interp! p).toInt)) (2 * k) = true := by
    rw [pairAddr_eq s _ _ hrel0 base c p ix, hrel0.mem]; exact hmap
  have hall := pair_all _ hi0 .MemOp_STORE ix base (zrField s1).toNat (zrField s2).toNat _
    (stpBody k (zrField s1).toNat (zrField s2).toNat) (by rw [hrel0.sp]; rfl) hR0
    (fun _ => .inr (not_checked_kb hn))
    (stored { σ with krakenBranched := false } (pairAddr ix (baseVal { σ with krakenBranched := false }
      (regField base).toNat) (BitVec.ofInt 64 (c.interp! p).toInt))
      (Nat.toBytes (2 * k) (stpVal { σ with krakenBranched := false } k (zrField s1).toNat (zrField s2).toNat)))
    (hi0.of_fixed rfl) (fun a ha hp hh k' => stpBody_run _ hi0 k hk (zrField s1) (zrField s2) a ha hp hh _
      (Branch.zr_R _ hR0 s1) (Branch.zr_R _ hR0 s2) hm hrel0.memLowσ k')
  rw [← heq _ hi0] at hall
  exact Outcome.All_mono _ (fun _ _ => trivial) (fun _ h => h)
    (arm_all ⟨cls, word⟩ σ _ _ hmatch (by rw [kb_wbOpt]; rfl) rfl hall)

/-! ## The classes, by index mode -/

theorem matches_ldp (w : RegWidth) (ix : Option Index) (imm7 : BitVec 7) (rt2 rn rt : BitVec 5) :
    (ldpCls ix).encodings.any (·.matches (ldStPairWord (pairOpc w) (idxField ix) 1 imm7 rt2 rn rt)) = true := by
  rcases ix with _ | (_ | _) <;> cases w <;>
  · simp only [ldpCls, idxField, pairOpc, Cls.encodings, List.any_cons, List.any_nil, Encoding.matches, List.all_nil, Bool.and_true,
      ldStPair_fixed]
    decide

theorem matches_stp (w : RegWidth) (ix : Option Index) (imm7 : BitVec 7) (rt2 rn rt : BitVec 5) :
    (stpCls ix).encodings.any (·.matches (ldStPairWord (pairOpc w) (idxField ix) 0 imm7 rt2 rn rt)) = true := by
  rcases ix with _ | (_ | _) <;> cases w <;>
  · simp only [stpCls, idxField, pairOpc, Cls.encodings, List.any_cons, List.any_nil, Encoding.matches, List.all_nil, Bool.and_true,
      ldStPair_fixed]
    decide

theorem matches_ldpsw (ix : Option Index) (imm7 : BitVec 7) (rt2 rn rt : BitVec 5) :
    (ldpswCls ix).encodings.any (·.matches (ldStPairWord 1 (idxField ix) 1 imm7 rt2 rn rt)) = true := by
  rcases ix with _ | (_ | _) <;>
  · simp only [ldpswCls, idxField, Cls.encodings, List.any_cons, List.any_nil, Encoding.matches, List.all_nil, Bool.and_true,
      ldStPair_fixed]
    decide

theorem ldp_eq (σ : St) (h : Inv σ) (w : RegWidth) (ix : Option Index) (imm7 : BitVec 7) (rn rt rt2 : BitVec 5)
    (htt : rt.toNat ≠ rt2.toNat) (hno : PairNoOverlap ix rn.toNat rt.toNat rt2.toNat) :
    (Cls.run (ldpCls ix) ⟨32, ldStPairWord (pairOpc w) (idxField ix) 1 imm7 rt2 rn rt⟩).run σ =
      pairRun .MemOp_LOAD ix rn.toNat rt.toNat rt2.toNat (imm7.signExtend 64 <<< pairScale w)
        (ldpBody (w : MemWidth).bytes rt.toNat rt2.toNat) σ := by
  rcases ix with _ | (_ | _)
  · exact ldp_none_eq σ h w imm7 rn rt rt2 htt
  · exact ldp_pre_eq σ h w imm7 rn rt rt2 htt (hno.resolve_left (by simp))
  · exact ldp_post_eq σ h w imm7 rn rt rt2 htt (hno.resolve_left (by simp))

theorem stp_eq (σ : St) (h : Inv σ) (w : RegWidth) (ix : Option Index) (imm7 : BitVec 7) (rn rt rt2 : BitVec 5)
    (hno : PairNoOverlap ix rn.toNat rt.toNat rt2.toNat) :
    (Cls.run (stpCls ix) ⟨32, ldStPairWord (pairOpc w) (idxField ix) 0 imm7 rt2 rn rt⟩).run σ =
      pairRun .MemOp_STORE ix rn.toNat rt.toNat rt2.toNat (imm7.signExtend 64 <<< pairScale w)
        (stpBody (w : MemWidth).bytes rt.toNat rt2.toNat) σ := by
  rcases ix with _ | (_ | _)
  · exact stp_none_eq σ h w imm7 rn rt rt2
  · exact stp_pre_eq σ h w imm7 rn rt rt2 (hno.resolve_left (by simp))
  · exact stp_post_eq σ h w imm7 rn rt rt2 (hno.resolve_left (by simp))

theorem ldpsw_eq (σ : St) (h : Inv σ) (ix : Option Index) (imm7 : BitVec 7) (rn rt rt2 : BitVec 5)
    (htt : rt.toNat ≠ rt2.toNat) (hno : PairNoOverlap ix rn.toNat rt.toNat rt2.toNat) :
    (Cls.run (ldpswCls ix) ⟨32, ldStPairWord 1 (idxField ix) 1 imm7 rt2 rn rt⟩).run σ =
      pairRun .MemOp_LOAD ix rn.toNat rt.toNat rt2.toNat (imm7.signExtend 64 <<< 2)
        (ldpswBody rt.toNat rt2.toNat) σ := by
  rcases ix with _ | (_ | _)
  · exact ldpsw_none_eq σ h imm7 rn rt rt2 htt
  · exact ldpsw_pre_eq σ h imm7 rn rt rt2 htt (hno.resolve_left (by simp))
  · exact ldpsw_post_eq σ h imm7 rn rt rt2 htt (hno.resolve_left (by simp))

/-! ## Registers -/

theorem zr_ne {w} (r1 r2 : RegOrZr w) (h : sameZr r1 r2 = false) : (zrField r1).toNat ≠ (zrField r2).toNat := by
  rw [MovWide.zrField_toNat, MovWide.zrField_toNat]
  unfold sameZr at h
  cases h1 : r1.base with
  | XZR =>
    cases h2 : r2.base with
    | XZR => simp only [h1, h2] at h; exact absurd h (by decide)
    | reg y => have := XReg.num_lt y; simp only; omega
  | reg x =>
    cases h2 : r2.base with
    | XZR => have := XReg.num_lt x; simp only; omega
    | reg y =>
      simp only
      intro e
      have := XReg.num_inj.mp e
      subst this
      simp only [h1, h2] at h
      revert h; cases x <;> decide

theorem zr_eq {w} (r1 r2 : RegOrZr w) (h : sameZr r1 r2 = true) : (zrField r1).toNat = (zrField r2).toNat := by
  rw [MovWide.zrField_toNat, MovWide.zrField_toNat]
  unfold sameZr at h
  cases h1 : r1.base with
  | XZR =>
    cases h2 : r2.base with
    | XZR => rfl
    | reg y => simp only [h1, h2] at h; exact absurd h (by cases y <;> decide)
  | reg x =>
    cases h2 : r2.base with
    | XZR => simp only [h1, h2] at h; exact absurd h (by cases x <;> decide)
    | reg y =>
      simp only [h1, h2] at h
      revert h; cases x <;> cases y <;> decide

theorem cond_of {w} (b : RegOrSp .W64) (r1 r2 : RegOrZr w) (h : (sameReg b r1 || sameReg b r2) = true) :
    (((((zrField r1).toNat : Int) == ((regField b).toNat : Int)) ||
      (((zrField r2).toNat : Int) == ((regField b).toNat : Int))) && (((regField b).toNat : Int) != 31)) = true := by
  simp only [Bool.or_eq_true] at h
  rcases h with h | h
  · obtain ⟨e1, e2⟩ := overlap_of _ _ h
    simp [← e1] <;> omega
  · obtain ⟨e1, e2⟩ := overlap_of _ _ h
    simp [← e1] <;> omega

theorem pno_of {w} (ix : Option Index) (b : RegOrSp .W64) (r1 r2 : RegOrZr w)
    (h : ix = none ∨ (sameReg b r1 = false ∧ sameReg b r2 = false)) :
    PairNoOverlap ix (regField b).toNat (zrField r1).toNat (zrField r2).toNat :=
  h.imp id fun ⟨h1, h2⟩ => ⟨noOverlap_of _ _ h1, noOverlap_of _ _ h2⟩


/-! ## The excluded overlaps: an allowed choice makes the spec raise Undefined Instruction -/

theorem ldp_none_undef (σ : St) (hσ : PairUndefSt σ) (w : RegWidth) (imm7 : BitVec 7) (rn rt rt2 : BitVec 5) (htt : (rt.toNat : Int) = rt2.toNat) :
    ((Cls.run .instr_ldp_gen_iclass_signed_offset ⟨32, ldStPairWord (pairOpc w) 2 1 imm7 rt2 rn rt⟩).run σ).All
      (fun _ => False) (fun x => IsUndefined x.1) := by
  obtain ⟨f1, f2, f3, f4, f5, f6, f7⟩ := fld (pairOpc w) 2 1 imm7 rt2 rn rt
  simp only [Cls.run]
  delta instr_ldp_gen_iclass_signed_offset
  simp only [Int.reduceSub, Int.reduceAdd]
  rw [slice_word _ _ _ (by decide), slice_word _ _ _ (by decide), slice_word _ _ _ (by decide),
    slice_word _ _ _ (by decide), slice_word _ _ _ (by decide), slice_word _ _ _ (by decide),
    slice_word _ _ _ (by decide)]
  simp only [Int.reduceToNat, f1, f2, f3, f4, f5, f6, f7, pure_bind, LdUr.hu]
  have hse : ∀ s, («SignExtend-1» 64 7 ⟨7, imm7⟩ : Spec.M Bits).run s = .ok (⟨64, imm7.signExtend 64⟩, s) :=
    fun s => ShiftBits.SE_gen s 64 7 (by decide) (by decide) imm7
  have hl3 : ∀ s (x : BitVec 64), (LSL 64 ⟨64, x⟩ 3 : Spec.M Bits).run s = .ok (⟨64, x <<< 3⟩, s) :=
    fun s x => ShiftBits.LSL_run s 64 3 x (by decide)
  have hl2 : ∀ s (x : BitVec 64), (LSL 64 ⟨64, x⟩ 2 : Spec.M Bits).run s = .ok (⟨64, x <<< 2⟩, s) :=
    fun s x => ShiftBits.LSL_run s 64 2 x (by decide)
  have hs3 : ∀ s, (shl 8 3 : Spec.M Int).run s = .ok (64, s) := fun s => rfl
  have hs2 : ∀ s, (shl 8 2 : Spec.M Int).run s = .ok (32, s) := fun s => rfl
  have hu' := endOfDecode_undef σ hσ.feat hσ.el hσ.nrw hσ.pc
  have hte : ((rt.toNat : Int) == (rt2.toNat : Int)) = true := by simp [htt]
  simp only [Bool.false_and, Bool.false_eq_true, ite_false, hte, ite_true]
  cases w <;>
  · simp only [pairOpc, show ((⟨2, 2⟩ : Bits).slice 1 1 : Spec.M Bits) = pure ⟨1, 1⟩ from rfl,
        show ((⟨2, 0⟩ : Bits).slice 1 1 : Spec.M Bits) = pure ⟨1, 0⟩ from rfl,
        show ((⟨1, 1⟩ : Bits).UInt) = 1 from rfl, show ((⟨1, 0⟩ : Bits).UInt) = 0 from rfl,
        pure_bind, Int.reduceAdd]
    simp (config := { decide := true }) only [bind_run, hse, hs2, hs3, Outcome.ok_bind', hl2, hl3,
      getThe_run, ConstrainUnpredictable, pure_run, hσ.ldp, Asl.assert, Bool.false_or, ite_true, ite_false]
    exact (Outcome.All_bind' _ _ _ _).mpr (Outcome.All_mono _ (fun _ h => h.elim) (fun _ h => h) hu')

theorem ldp_pre_undef (σ : St) (hσ : PairUndefSt σ) (w : RegWidth) (imm7 : BitVec 7) (rn rt rt2 : BitVec 5) 
    (hc : ((((rt.toNat : Int) == (rn.toNat : Int)) || ((rt2.toNat : Int) == (rn.toNat : Int))) &&
      ((rn.toNat : Int) != 31)) = true ∨
      (rt.toNat : Int) = rt2.toNat) :
    ((Cls.run .instr_ldp_gen_iclass_pre_index ⟨32, ldStPairWord (pairOpc w) 3 1 imm7 rt2 rn rt⟩).run σ).All
      (fun _ => False) (fun x => IsUndefined x.1) := by
  obtain ⟨f1, f2, f3, f4, f5, f6, f7⟩ := fld (pairOpc w) 3 1 imm7 rt2 rn rt
  simp only [Cls.run]
  delta instr_ldp_gen_iclass_pre_index
  simp only [Int.reduceSub, Int.reduceAdd]
  rw [slice_word _ _ _ (by decide), slice_word _ _ _ (by decide), slice_word _ _ _ (by decide),
    slice_word _ _ _ (by decide), slice_word _ _ _ (by decide), slice_word _ _ _ (by decide),
    slice_word _ _ _ (by decide)]
  simp only [Int.reduceToNat, f1, f2, f3, f4, f5, f6, f7, pure_bind, LdUr.hu]
  have hse : ∀ s, («SignExtend-1» 64 7 ⟨7, imm7⟩ : Spec.M Bits).run s = .ok (⟨64, imm7.signExtend 64⟩, s) :=
    fun s => ShiftBits.SE_gen s 64 7 (by decide) (by decide) imm7
  have hl3 : ∀ s (x : BitVec 64), (LSL 64 ⟨64, x⟩ 3 : Spec.M Bits).run s = .ok (⟨64, x <<< 3⟩, s) :=
    fun s x => ShiftBits.LSL_run s 64 3 x (by decide)
  have hl2 : ∀ s (x : BitVec 64), (LSL 64 ⟨64, x⟩ 2 : Spec.M Bits).run s = .ok (⟨64, x <<< 2⟩, s) :=
    fun s x => ShiftBits.LSL_run s 64 2 x (by decide)
  have hs3 : ∀ s, (shl 8 3 : Spec.M Int).run s = .ok (64, s) := fun s => rfl
  have hs2 : ∀ s, (shl 8 2 : Spec.M Int).run s = .ok (32, s) := fun s => rfl
  have hu' := endOfDecode_undef σ hσ.feat hσ.el hσ.nrw hσ.pc
  simp only [Bool.true_and]
  by_cases hw : ((((rt.toNat : Int) == (rn.toNat : Int)) || ((rt2.toNat : Int) == (rn.toNat : Int))) &&
      ((rn.toNat : Int) != 31)) = true
  · simp only [hw, ite_true]
    cases w <;>
    · simp only [pairOpc, show ((⟨2, 2⟩ : Bits).slice 1 1 : Spec.M Bits) = pure ⟨1, 1⟩ from rfl,
          show ((⟨2, 0⟩ : Bits).slice 1 1 : Spec.M Bits) = pure ⟨1, 0⟩ from rfl,
          show ((⟨1, 1⟩ : Bits).UInt) = 1 from rfl, show ((⟨1, 0⟩ : Bits).UInt) = 0 from rfl,
          pure_bind, Int.reduceAdd]
      simp (config := { decide := true }) only [bind_run, hse, hs2, hs3, Outcome.ok_bind', hl2, hl3,
        getThe_run, ConstrainUnpredictable, pure_run, hσ.ld, Asl.assert, Bool.true_or,
        ite_true, ite_false]
      exact (Outcome.All_bind' _ _ _ _).mpr (Outcome.All_mono _ (fun _ h => h.elim) (fun _ h => h) hu')
  · have htt : (rt.toNat : Int) = rt2.toNat := by simp only [hw] at hc; simpa using hc
    have hte : ((rt.toNat : Int) == (rt2.toNat : Int)) = true := by simp [htt]
    simp only [Bool.not_eq_true] at hw
    simp only [hw, Bool.false_eq_true, ite_false, hte, ite_true]
    cases w <;>
    · simp only [pairOpc, show ((⟨2, 2⟩ : Bits).slice 1 1 : Spec.M Bits) = pure ⟨1, 1⟩ from rfl,
          show ((⟨2, 0⟩ : Bits).slice 1 1 : Spec.M Bits) = pure ⟨1, 0⟩ from rfl,
          show ((⟨1, 1⟩ : Bits).UInt) = 1 from rfl, show ((⟨1, 0⟩ : Bits).UInt) = 0 from rfl,
          pure_bind, Int.reduceAdd]
      simp (config := { decide := true }) only [bind_run, hse, hs2, hs3, Outcome.ok_bind', hl2, hl3,
        getThe_run, ConstrainUnpredictable, pure_run, hσ.ldp, Asl.assert, Bool.true_or,
        ite_true, ite_false]
      exact (Outcome.All_bind' _ _ _ _).mpr (Outcome.All_mono _ (fun _ h => h.elim) (fun _ h => h) hu')

theorem ldp_post_undef (σ : St) (hσ : PairUndefSt σ) (w : RegWidth) (imm7 : BitVec 7) (rn rt rt2 : BitVec 5) 
    (hc : ((((rt.toNat : Int) == (rn.toNat : Int)) || ((rt2.toNat : Int) == (rn.toNat : Int))) &&
      ((rn.toNat : Int) != 31)) = true ∨
      (rt.toNat : Int) = rt2.toNat) :
    ((Cls.run .instr_ldp_gen_iclass_post_index ⟨32, ldStPairWord (pairOpc w) 1 1 imm7 rt2 rn rt⟩).run σ).All
      (fun _ => False) (fun x => IsUndefined x.1) := by
  obtain ⟨f1, f2, f3, f4, f5, f6, f7⟩ := fld (pairOpc w) 1 1 imm7 rt2 rn rt
  simp only [Cls.run]
  delta instr_ldp_gen_iclass_post_index
  simp only [Int.reduceSub, Int.reduceAdd]
  rw [slice_word _ _ _ (by decide), slice_word _ _ _ (by decide), slice_word _ _ _ (by decide),
    slice_word _ _ _ (by decide), slice_word _ _ _ (by decide), slice_word _ _ _ (by decide),
    slice_word _ _ _ (by decide)]
  simp only [Int.reduceToNat, f1, f2, f3, f4, f5, f6, f7, pure_bind, LdUr.hu]
  have hse : ∀ s, («SignExtend-1» 64 7 ⟨7, imm7⟩ : Spec.M Bits).run s = .ok (⟨64, imm7.signExtend 64⟩, s) :=
    fun s => ShiftBits.SE_gen s 64 7 (by decide) (by decide) imm7
  have hl3 : ∀ s (x : BitVec 64), (LSL 64 ⟨64, x⟩ 3 : Spec.M Bits).run s = .ok (⟨64, x <<< 3⟩, s) :=
    fun s x => ShiftBits.LSL_run s 64 3 x (by decide)
  have hl2 : ∀ s (x : BitVec 64), (LSL 64 ⟨64, x⟩ 2 : Spec.M Bits).run s = .ok (⟨64, x <<< 2⟩, s) :=
    fun s x => ShiftBits.LSL_run s 64 2 x (by decide)
  have hs3 : ∀ s, (shl 8 3 : Spec.M Int).run s = .ok (64, s) := fun s => rfl
  have hs2 : ∀ s, (shl 8 2 : Spec.M Int).run s = .ok (32, s) := fun s => rfl
  have hu' := endOfDecode_undef σ hσ.feat hσ.el hσ.nrw hσ.pc
  simp only [Bool.true_and]
  by_cases hw : ((((rt.toNat : Int) == (rn.toNat : Int)) || ((rt2.toNat : Int) == (rn.toNat : Int))) &&
      ((rn.toNat : Int) != 31)) = true
  · simp only [hw, ite_true]
    cases w <;>
    · simp only [pairOpc, show ((⟨2, 2⟩ : Bits).slice 1 1 : Spec.M Bits) = pure ⟨1, 1⟩ from rfl,
          show ((⟨2, 0⟩ : Bits).slice 1 1 : Spec.M Bits) = pure ⟨1, 0⟩ from rfl,
          show ((⟨1, 1⟩ : Bits).UInt) = 1 from rfl, show ((⟨1, 0⟩ : Bits).UInt) = 0 from rfl,
          pure_bind, Int.reduceAdd]
      simp (config := { decide := true }) only [bind_run, hse, hs2, hs3, Outcome.ok_bind', hl2, hl3,
        getThe_run, ConstrainUnpredictable, pure_run, hσ.ld, Asl.assert, Bool.true_or,
        ite_true, ite_false]
      exact (Outcome.All_bind' _ _ _ _).mpr (Outcome.All_mono _ (fun _ h => h.elim) (fun _ h => h) hu')
  · have htt : (rt.toNat : Int) = rt2.toNat := by simp only [hw] at hc; simpa using hc
    have hte : ((rt.toNat : Int) == (rt2.toNat : Int)) = true := by simp [htt]
    simp only [Bool.not_eq_true] at hw
    simp only [hw, Bool.false_eq_true, ite_false, hte, ite_true]
    cases w <;>
    · simp only [pairOpc, show ((⟨2, 2⟩ : Bits).slice 1 1 : Spec.M Bits) = pure ⟨1, 1⟩ from rfl,
          show ((⟨2, 0⟩ : Bits).slice 1 1 : Spec.M Bits) = pure ⟨1, 0⟩ from rfl,
          show ((⟨1, 1⟩ : Bits).UInt) = 1 from rfl, show ((⟨1, 0⟩ : Bits).UInt) = 0 from rfl,
          pure_bind, Int.reduceAdd]
      simp (config := { decide := true }) only [bind_run, hse, hs2, hs3, Outcome.ok_bind', hl2, hl3,
        getThe_run, ConstrainUnpredictable, pure_run, hσ.ldp, Asl.assert, Bool.true_or,
        ite_true, ite_false]
      exact (Outcome.All_bind' _ _ _ _).mpr (Outcome.All_mono _ (fun _ h => h.elim) (fun _ h => h) hu')

theorem ldpsw_none_undef (σ : St) (hσ : PairUndefSt σ) (imm7 : BitVec 7) (rn rt rt2 : BitVec 5) (htt : (rt.toNat : Int) = rt2.toNat) :
    ((Cls.run .instr_ldpsw_iclass_signed_offset ⟨32, ldStPairWord 1 2 1 imm7 rt2 rn rt⟩).run σ).All
      (fun _ => False) (fun x => IsUndefined x.1) := by
  obtain ⟨f1, f2, f3, f4, f5, f6, f7⟩ := fld 1 2 1 imm7 rt2 rn rt
  simp only [Cls.run]
  delta instr_ldpsw_iclass_signed_offset
  simp only [Int.reduceSub, Int.reduceAdd]
  rw [slice_word _ _ _ (by decide), slice_word _ _ _ (by decide), slice_word _ _ _ (by decide),
    slice_word _ _ _ (by decide), slice_word _ _ _ (by decide), slice_word _ _ _ (by decide),
    slice_word _ _ _ (by decide)]
  simp only [Int.reduceToNat, f1, f2, f3, f4, f5, f6, f7, pure_bind, LdUr.hu]
  have hse : ∀ s, («SignExtend-1» 64 7 ⟨7, imm7⟩ : Spec.M Bits).run s = .ok (⟨64, imm7.signExtend 64⟩, s) :=
    fun s => ShiftBits.SE_gen s 64 7 (by decide) (by decide) imm7
  have hl3 : ∀ s (x : BitVec 64), (LSL 64 ⟨64, x⟩ 3 : Spec.M Bits).run s = .ok (⟨64, x <<< 3⟩, s) :=
    fun s x => ShiftBits.LSL_run s 64 3 x (by decide)
  have hl2 : ∀ s (x : BitVec 64), (LSL 64 ⟨64, x⟩ 2 : Spec.M Bits).run s = .ok (⟨64, x <<< 2⟩, s) :=
    fun s x => ShiftBits.LSL_run s 64 2 x (by decide)
  have hs3 : ∀ s, (shl 8 3 : Spec.M Int).run s = .ok (64, s) := fun s => rfl
  have hs2 : ∀ s, (shl 8 2 : Spec.M Int).run s = .ok (32, s) := fun s => rfl
  have hu' := endOfDecode_undef σ hσ.feat hσ.el hσ.nrw hσ.pc
  have hte : ((rt.toNat : Int) == (rt2.toNat : Int)) = true := by simp [htt]
  simp only [Bool.false_and, Bool.false_eq_true, ite_false, hte, ite_true]
  simp only [show ((⟨2, 1⟩ : Bits).slice 1 1 : Spec.M Bits) = pure ⟨1, 0⟩ from rfl,
      show ((⟨1, 0⟩ : Bits).UInt) = 0 from rfl,
      pure_bind, Int.reduceAdd]
  simp (config := { decide := true }) only [bind_run, hse, Outcome.ok_bind', hl2, getThe_run, ConstrainUnpredictable, pure_run, hσ.ldp, Asl.assert, Bool.false_or, ite_true, ite_false]
  exact (Outcome.All_bind' _ _ _ _).mpr (Outcome.All_mono _ (fun _ h => h.elim) (fun _ h => h) hu')

theorem ldpsw_pre_undef (σ : St) (hσ : PairUndefSt σ) (imm7 : BitVec 7) (rn rt rt2 : BitVec 5) 
    (hc : ((((rt.toNat : Int) == (rn.toNat : Int)) || ((rt2.toNat : Int) == (rn.toNat : Int))) &&
      ((rn.toNat : Int) != 31)) = true ∨
      (rt.toNat : Int) = rt2.toNat) :
    ((Cls.run .instr_ldpsw_iclass_pre_index ⟨32, ldStPairWord 1 3 1 imm7 rt2 rn rt⟩).run σ).All
      (fun _ => False) (fun x => IsUndefined x.1) := by
  obtain ⟨f1, f2, f3, f4, f5, f6, f7⟩ := fld 1 3 1 imm7 rt2 rn rt
  simp only [Cls.run]
  delta instr_ldpsw_iclass_pre_index
  simp only [Int.reduceSub, Int.reduceAdd]
  rw [slice_word _ _ _ (by decide), slice_word _ _ _ (by decide), slice_word _ _ _ (by decide),
    slice_word _ _ _ (by decide), slice_word _ _ _ (by decide), slice_word _ _ _ (by decide),
    slice_word _ _ _ (by decide)]
  simp only [Int.reduceToNat, f1, f2, f3, f4, f5, f6, f7, pure_bind, LdUr.hu]
  have hse : ∀ s, («SignExtend-1» 64 7 ⟨7, imm7⟩ : Spec.M Bits).run s = .ok (⟨64, imm7.signExtend 64⟩, s) :=
    fun s => ShiftBits.SE_gen s 64 7 (by decide) (by decide) imm7
  have hl3 : ∀ s (x : BitVec 64), (LSL 64 ⟨64, x⟩ 3 : Spec.M Bits).run s = .ok (⟨64, x <<< 3⟩, s) :=
    fun s x => ShiftBits.LSL_run s 64 3 x (by decide)
  have hl2 : ∀ s (x : BitVec 64), (LSL 64 ⟨64, x⟩ 2 : Spec.M Bits).run s = .ok (⟨64, x <<< 2⟩, s) :=
    fun s x => ShiftBits.LSL_run s 64 2 x (by decide)
  have hs3 : ∀ s, (shl 8 3 : Spec.M Int).run s = .ok (64, s) := fun s => rfl
  have hs2 : ∀ s, (shl 8 2 : Spec.M Int).run s = .ok (32, s) := fun s => rfl
  have hu' := endOfDecode_undef σ hσ.feat hσ.el hσ.nrw hσ.pc
  simp only [Bool.true_and]
  by_cases hw : ((((rt.toNat : Int) == (rn.toNat : Int)) || ((rt2.toNat : Int) == (rn.toNat : Int))) &&
      ((rn.toNat : Int) != 31)) = true
  · simp only [hw, ite_true]
    simp only [show ((⟨2, 1⟩ : Bits).slice 1 1 : Spec.M Bits) = pure ⟨1, 0⟩ from rfl,
        show ((⟨1, 0⟩ : Bits).UInt) = 0 from rfl,
        pure_bind, Int.reduceAdd]
    simp (config := { decide := true }) only [bind_run, hse, Outcome.ok_bind', hl2, getThe_run, ConstrainUnpredictable, pure_run, hσ.ld, Asl.assert, Bool.true_or,
      ite_true, ite_false]
    exact (Outcome.All_bind' _ _ _ _).mpr (Outcome.All_mono _ (fun _ h => h.elim) (fun _ h => h) hu')
  · have htt : (rt.toNat : Int) = rt2.toNat := by simp only [hw] at hc; simpa using hc
    have hte : ((rt.toNat : Int) == (rt2.toNat : Int)) = true := by simp [htt]
    simp only [Bool.not_eq_true] at hw
    simp only [hw, Bool.false_eq_true, ite_false, hte, ite_true]
    simp only [show ((⟨2, 1⟩ : Bits).slice 1 1 : Spec.M Bits) = pure ⟨1, 0⟩ from rfl,
        show ((⟨1, 0⟩ : Bits).UInt) = 0 from rfl,
        pure_bind, Int.reduceAdd]
    simp (config := { decide := true }) only [bind_run, hse, Outcome.ok_bind', hl2, getThe_run, ConstrainUnpredictable, pure_run, hσ.ldp, Asl.assert, Bool.true_or,
      ite_true, ite_false]
    exact (Outcome.All_bind' _ _ _ _).mpr (Outcome.All_mono _ (fun _ h => h.elim) (fun _ h => h) hu')

theorem ldpsw_post_undef (σ : St) (hσ : PairUndefSt σ) (imm7 : BitVec 7) (rn rt rt2 : BitVec 5) 
    (hc : ((((rt.toNat : Int) == (rn.toNat : Int)) || ((rt2.toNat : Int) == (rn.toNat : Int))) &&
      ((rn.toNat : Int) != 31)) = true ∨
      (rt.toNat : Int) = rt2.toNat) :
    ((Cls.run .instr_ldpsw_iclass_post_index ⟨32, ldStPairWord 1 1 1 imm7 rt2 rn rt⟩).run σ).All
      (fun _ => False) (fun x => IsUndefined x.1) := by
  obtain ⟨f1, f2, f3, f4, f5, f6, f7⟩ := fld 1 1 1 imm7 rt2 rn rt
  simp only [Cls.run]
  delta instr_ldpsw_iclass_post_index
  simp only [Int.reduceSub, Int.reduceAdd]
  rw [slice_word _ _ _ (by decide), slice_word _ _ _ (by decide), slice_word _ _ _ (by decide),
    slice_word _ _ _ (by decide), slice_word _ _ _ (by decide), slice_word _ _ _ (by decide),
    slice_word _ _ _ (by decide)]
  simp only [Int.reduceToNat, f1, f2, f3, f4, f5, f6, f7, pure_bind, LdUr.hu]
  have hse : ∀ s, («SignExtend-1» 64 7 ⟨7, imm7⟩ : Spec.M Bits).run s = .ok (⟨64, imm7.signExtend 64⟩, s) :=
    fun s => ShiftBits.SE_gen s 64 7 (by decide) (by decide) imm7
  have hl3 : ∀ s (x : BitVec 64), (LSL 64 ⟨64, x⟩ 3 : Spec.M Bits).run s = .ok (⟨64, x <<< 3⟩, s) :=
    fun s x => ShiftBits.LSL_run s 64 3 x (by decide)
  have hl2 : ∀ s (x : BitVec 64), (LSL 64 ⟨64, x⟩ 2 : Spec.M Bits).run s = .ok (⟨64, x <<< 2⟩, s) :=
    fun s x => ShiftBits.LSL_run s 64 2 x (by decide)
  have hs3 : ∀ s, (shl 8 3 : Spec.M Int).run s = .ok (64, s) := fun s => rfl
  have hs2 : ∀ s, (shl 8 2 : Spec.M Int).run s = .ok (32, s) := fun s => rfl
  have hu' := endOfDecode_undef σ hσ.feat hσ.el hσ.nrw hσ.pc
  simp only [Bool.true_and]
  by_cases hw : ((((rt.toNat : Int) == (rn.toNat : Int)) || ((rt2.toNat : Int) == (rn.toNat : Int))) &&
      ((rn.toNat : Int) != 31)) = true
  · simp only [hw, ite_true]
    simp only [show ((⟨2, 1⟩ : Bits).slice 1 1 : Spec.M Bits) = pure ⟨1, 0⟩ from rfl,
        show ((⟨1, 0⟩ : Bits).UInt) = 0 from rfl,
        pure_bind, Int.reduceAdd]
    simp (config := { decide := true }) only [bind_run, hse, Outcome.ok_bind', hl2, getThe_run, ConstrainUnpredictable, pure_run, hσ.ld, Asl.assert, Bool.true_or,
      ite_true, ite_false]
    exact (Outcome.All_bind' _ _ _ _).mpr (Outcome.All_mono _ (fun _ h => h.elim) (fun _ h => h) hu')
  · have htt : (rt.toNat : Int) = rt2.toNat := by simp only [hw] at hc; simpa using hc
    have hte : ((rt.toNat : Int) == (rt2.toNat : Int)) = true := by simp [htt]
    simp only [Bool.not_eq_true] at hw
    simp only [hw, Bool.false_eq_true, ite_false, hte, ite_true]
    simp only [show ((⟨2, 1⟩ : Bits).slice 1 1 : Spec.M Bits) = pure ⟨1, 0⟩ from rfl,
        show ((⟨1, 0⟩ : Bits).UInt) = 0 from rfl,
        pure_bind, Int.reduceAdd]
    simp (config := { decide := true }) only [bind_run, hse, Outcome.ok_bind', hl2, getThe_run, ConstrainUnpredictable, pure_run, hσ.ldp, Asl.assert, Bool.true_or,
      ite_true, ite_false]
    exact (Outcome.All_bind' _ _ _ _).mpr (Outcome.All_mono _ (fun _ h => h.elim) (fun _ h => h) hu')

theorem stp_pre_undef (σ : St) (hσ : PairUndefSt σ) (w : RegWidth) (imm7 : BitVec 7) (rn rt rt2 : BitVec 5) 
    (hc : ((((rt.toNat : Int) == (rn.toNat : Int)) || ((rt2.toNat : Int) == (rn.toNat : Int))) &&
      ((rn.toNat : Int) != 31)) = true) :
    ((Cls.run .instr_stp_gen_iclass_pre_index ⟨32, ldStPairWord (pairOpc w) 3 0 imm7 rt2 rn rt⟩).run σ).All
      (fun _ => False) (fun x => IsUndefined x.1) := by
  obtain ⟨f1, f2, f3, f4, f5, f6, f7⟩ := fld (pairOpc w) 3 0 imm7 rt2 rn rt
  simp only [Cls.run]
  delta instr_stp_gen_iclass_pre_index
  simp only [Int.reduceSub, Int.reduceAdd]
  rw [slice_word _ _ _ (by decide), slice_word _ _ _ (by decide), slice_word _ _ _ (by decide),
    slice_word _ _ _ (by decide), slice_word _ _ _ (by decide), slice_word _ _ _ (by decide),
    slice_word _ _ _ (by decide)]
  simp only [Int.reduceToNat, f1, f2, f3, f4, f5, f6, f7, pure_bind, LdUr.hu]
  have hse : ∀ s, («SignExtend-1» 64 7 ⟨7, imm7⟩ : Spec.M Bits).run s = .ok (⟨64, imm7.signExtend 64⟩, s) :=
    fun s => ShiftBits.SE_gen s 64 7 (by decide) (by decide) imm7
  have hl3 : ∀ s (x : BitVec 64), (LSL 64 ⟨64, x⟩ 3 : Spec.M Bits).run s = .ok (⟨64, x <<< 3⟩, s) :=
    fun s x => ShiftBits.LSL_run s 64 3 x (by decide)
  have hl2 : ∀ s (x : BitVec 64), (LSL 64 ⟨64, x⟩ 2 : Spec.M Bits).run s = .ok (⟨64, x <<< 2⟩, s) :=
    fun s x => ShiftBits.LSL_run s 64 2 x (by decide)
  have hs3 : ∀ s, (shl 8 3 : Spec.M Int).run s = .ok (64, s) := fun s => rfl
  have hs2 : ∀ s, (shl 8 2 : Spec.M Int).run s = .ok (32, s) := fun s => rfl
  have hu' := endOfDecode_undef σ hσ.feat hσ.el hσ.nrw hσ.pc
  simp only [Bool.true_and, hc, ite_true]
  cases w <;>
  · simp only [pairOpc, show ((⟨2, 2⟩ : Bits).slice 1 1 : Spec.M Bits) = pure ⟨1, 1⟩ from rfl,
        show ((⟨2, 0⟩ : Bits).slice 1 1 : Spec.M Bits) = pure ⟨1, 0⟩ from rfl,
        show ((⟨1, 1⟩ : Bits).UInt) = 1 from rfl, show ((⟨1, 0⟩ : Bits).UInt) = 0 from rfl,
        pure_bind, Int.reduceAdd]
    simp (config := { decide := true }) only [bind_run, hse, hs2, hs3, Outcome.ok_bind', hl2, hl3,
      getThe_run, ConstrainUnpredictable, pure_run, hσ.st, Asl.assert, Bool.true_or,
      ite_true, ite_false]
    exact (Outcome.All_bind' _ _ _ _).mpr (Outcome.All_mono _ (fun _ h => h.elim) (fun _ h => h) hu')

theorem stp_post_undef (σ : St) (hσ : PairUndefSt σ) (w : RegWidth) (imm7 : BitVec 7) (rn rt rt2 : BitVec 5) 
    (hc : ((((rt.toNat : Int) == (rn.toNat : Int)) || ((rt2.toNat : Int) == (rn.toNat : Int))) &&
      ((rn.toNat : Int) != 31)) = true) :
    ((Cls.run .instr_stp_gen_iclass_post_index ⟨32, ldStPairWord (pairOpc w) 1 0 imm7 rt2 rn rt⟩).run σ).All
      (fun _ => False) (fun x => IsUndefined x.1) := by
  obtain ⟨f1, f2, f3, f4, f5, f6, f7⟩ := fld (pairOpc w) 1 0 imm7 rt2 rn rt
  simp only [Cls.run]
  delta instr_stp_gen_iclass_post_index
  simp only [Int.reduceSub, Int.reduceAdd]
  rw [slice_word _ _ _ (by decide), slice_word _ _ _ (by decide), slice_word _ _ _ (by decide),
    slice_word _ _ _ (by decide), slice_word _ _ _ (by decide), slice_word _ _ _ (by decide),
    slice_word _ _ _ (by decide)]
  simp only [Int.reduceToNat, f1, f2, f3, f4, f5, f6, f7, pure_bind, LdUr.hu]
  have hse : ∀ s, («SignExtend-1» 64 7 ⟨7, imm7⟩ : Spec.M Bits).run s = .ok (⟨64, imm7.signExtend 64⟩, s) :=
    fun s => ShiftBits.SE_gen s 64 7 (by decide) (by decide) imm7
  have hl3 : ∀ s (x : BitVec 64), (LSL 64 ⟨64, x⟩ 3 : Spec.M Bits).run s = .ok (⟨64, x <<< 3⟩, s) :=
    fun s x => ShiftBits.LSL_run s 64 3 x (by decide)
  have hl2 : ∀ s (x : BitVec 64), (LSL 64 ⟨64, x⟩ 2 : Spec.M Bits).run s = .ok (⟨64, x <<< 2⟩, s) :=
    fun s x => ShiftBits.LSL_run s 64 2 x (by decide)
  have hs3 : ∀ s, (shl 8 3 : Spec.M Int).run s = .ok (64, s) := fun s => rfl
  have hs2 : ∀ s, (shl 8 2 : Spec.M Int).run s = .ok (32, s) := fun s => rfl
  have hu' := endOfDecode_undef σ hσ.feat hσ.el hσ.nrw hσ.pc
  simp only [Bool.true_and, hc, ite_true]
  cases w <;>
  · simp only [pairOpc, show ((⟨2, 2⟩ : Bits).slice 1 1 : Spec.M Bits) = pure ⟨1, 1⟩ from rfl,
        show ((⟨2, 0⟩ : Bits).slice 1 1 : Spec.M Bits) = pure ⟨1, 0⟩ from rfl,
        show ((⟨1, 1⟩ : Bits).UInt) = 1 from rfl, show ((⟨1, 0⟩ : Bits).UInt) = 0 from rfl,
        pure_bind, Int.reduceAdd]
    simp (config := { decide := true }) only [bind_run, hse, hs2, hs3, Outcome.ok_bind', hl2, hl3,
      getThe_run, ConstrainUnpredictable, pure_run, hσ.st, Asl.assert, Bool.true_or,
      ite_true, ite_false]
    exact (Outcome.All_bind' _ _ _ _).mpr (Outcome.All_mono _ (fun _ h => h.elim) (fun _ h => h) hu')


theorem encode_ldp (w : RegWidth) (d1 d2 : RegOrZr w) (base : RegOrSp .W64) (c : ConstExpr)
    (ix : Option Index) (val : ConstExpr → Int64) :
    encode ⟨w, .LDP d1 d2 ⟨base, .imm ⟨c, ix⟩⟩⟩ val =
      ldStPairEnc (w : MemWidth).bytes (ldpCls ix) (pairOpc w) (idxField ix) 1 (zrField d1) (zrField d2) base
        (val c) := by
  rcases ix with _ | (_ | _) <;> rfl

theorem encode_stp (w : RegWidth) (s1 s2 : RegOrZr w) (base : RegOrSp .W64) (c : ConstExpr)
    (ix : Option Index) (val : ConstExpr → Int64) :
    encode ⟨w, .STP s1 s2 ⟨base, .imm ⟨c, ix⟩⟩⟩ val =
      ldStPairEnc (w : MemWidth).bytes (stpCls ix) (pairOpc w) (idxField ix) 0 (zrField s1) (zrField s2) base
        (val c) := by
  rcases ix with _ | (_ | _) <;> rfl

theorem encode_ldpsw (d1 d2 : RegOrZr .W64) (base : RegOrSp .W64) (c : ConstExpr)
    (ix : Option Index) (val : ConstExpr → Int64) :
    encode ⟨.W64, .LDPSW d1 d2 ⟨base, .imm ⟨c, ix⟩⟩⟩ val =
      ldStPairEnc 4 (ldpswCls ix) 1 (idxField ix) 1 (zrField d1) (zrField d2) base (val c) := by
  rcases ix with _ | (_ | _) <;> rfl

theorem pair_mem {b : Nat} {cls : Cls} {opc : BitVec 2} {idx : BitVec 3} {l : BitVec 1} {rt rt2 : BitVec 5}
    {base : RegOrSp .W64} {off : Int64} {e : Enc} (he : e ∈ ldStPairEnc b cls opc idx l rt rt2 base off) :
    pairFits b off = true ∧
      e = ⟨cls, ldStPairWord opc idx l (BitVec.ofInt 7 (off.toInt / (b : Int))) rt2 (regField base) rt⟩ := by
  unfold ldStPairEnc at he
  split at he
  · rename_i h; simp only [List.mem_singleton] at he; exact ⟨h, he⟩
  · simp at he

theorem sw64 (x : BitVec RegWidth.W64.bits) : x.setWidth 64 = x := BitVec.setWidth_eq x

theorem ldp_matches [Kraken.Labels] (w : RegWidth) (d1 d2 : RegOrZr w) (base : RegOrSp .W64) (c : ConstExpr)
    (ix : Option Index) (p : Std.Rco Int64) (e : Enc) (htt : sameZr d1 d2 = false)
    (hno : ix = none ∨ (sameReg base d1 = false ∧ sameReg base d2 = false))
    (he : e ∈ encode ⟨w, .LDP d1 d2 ⟨base, .imm ⟨c, ix⟩⟩⟩ (·.interp! p)) :
    SoundForAnyPC ⟨w, .LDP d1 d2 ⟨base, .imm ⟨c, ix⟩⟩⟩ e p ∧ CompleteForAnyPC ⟨w, .LDP d1 d2 ⟨base, .imm ⟨c, ix⟩⟩⟩ e p := by
  rw [encode_ldp] at he
  obtain ⟨hf, rfl⟩ := pair_mem he
  have hoff := pairOff_w w _ hf
  refine ld_core _ (w : MemWidth).bytes (fun b => BitVec.ofNat w.bits (Nat.ofBytes b)) d1 d2 base c ix p _ _
    (ldpBody (w : MemWidth).bytes (zrField d1).toNat (zrField d2).toNat) (pno_of ix base d1 d2 hno)
    (matches_ldp w ix _ _ _ _) (fun σ hσ => ?_) ?_ ?_ (fun s post => kraken_ldp w d1 d2 base c ix s p post)
    (fun hb => by simp [Instr.spBase, Instr.spBase.isSP, hb])
  · rw [ldp_eq σ hσ w ix _ _ _ _ (zr_ne d1 d2 htt) (pno_of ix base d1 d2 hno), hoff]
  · intro σ hσ a ha hp hh A b1 b2 h1 h2 hlow k'
    cases w
    · exact ldpBody_run σ hσ 4 (by decide) (zrField d1) (zrField d2) a ha hp hh A b1 b2 h1 h2 hlow k'
    · exact ldpBody_run σ hσ 8 (by decide) (zrField d1) (zrField d2) a ha hp hh A b1 b2 h1 h2 hlow k'
  · intro σ hσ a ha hp hh A hm hlow k'
    exact ldpBody_bad σ hσ _ (by cases w <;> decide) _ _ a ha hp hh A hm hlow k'

theorem ldp_needed [Kraken.Labels] (w : RegWidth) (d1 d2 : RegOrZr w) (base : RegOrSp .W64) (c : ConstExpr)
    (ix : Option Index) (p : Std.Rco Int64) (e : Enc) (hb : base.base = .SP) (htt : sameZr d1 d2 = false)
    (hno : ix = none ∨ (sameReg base d1 = false ∧ sameReg base d2 = false))
    (he : e ∈ encode ⟨w, .LDP d1 d2 ⟨base, .imm ⟨c, ix⟩⟩⟩ (·.interp! p)) :
    SpNeeded ⟨w, .LDP d1 d2 ⟨base, .imm ⟨c, ix⟩⟩⟩ e p
      (fun s => kaddrP s base c p ix) (2 * (w : MemWidth).bytes) := by
  rw [encode_ldp] at he
  obtain ⟨hf, rfl⟩ := pair_mem he
  have hoff := pairOff_w w _ hf
  refine ld_core_needed _ (w : MemWidth).bytes (fun b => BitVec.ofNat w.bits (Nat.ofBytes b)) d1 d2 base c ix p _ _
    (ldpBody (w : MemWidth).bytes (zrField d1).toNat (zrField d2).toNat) (pno_of ix base d1 d2 hno)
    (matches_ldp w ix _ _ _ _) (fun σ hσ => ?_) ?_ ?_ (fun s post => kraken_ldp w d1 d2 base c ix s p post)
    hb
  · rw [ldp_eq σ hσ w ix _ _ _ _ (zr_ne d1 d2 htt) (pno_of ix base d1 d2 hno), hoff]
  · intro σ hσ a ha hp hh A b1 b2 h1 h2 hlow k'
    cases w
    · exact ldpBody_run σ hσ 4 (by decide) (zrField d1) (zrField d2) a ha hp hh A b1 b2 h1 h2 hlow k'
    · exact ldpBody_run σ hσ 8 (by decide) (zrField d1) (zrField d2) a ha hp hh A b1 b2 h1 h2 hlow k'
  · intro σ hσ a ha hp hh A hm hlow k'
    exact ldpBody_bad σ hσ _ (by cases w <;> decide) _ _ a ha hp hh A hm hlow k'

theorem ldpsw_matches [Kraken.Labels] (d1 d2 : RegOrZr .W64) (base : RegOrSp .W64) (c : ConstExpr)
    (ix : Option Index) (p : Std.Rco Int64) (e : Enc) (htt : sameZr d1 d2 = false)
    (hno : ix = none ∨ (sameReg base d1 = false ∧ sameReg base d2 = false))
    (he : e ∈ encode ⟨.W64, .LDPSW d1 d2 ⟨base, .imm ⟨c, ix⟩⟩⟩ (·.interp! p)) :
    SoundForAnyPC ⟨.W64, .LDPSW d1 d2 ⟨base, .imm ⟨c, ix⟩⟩⟩ e p ∧
      CompleteForAnyPC ⟨.W64, .LDPSW d1 d2 ⟨base, .imm ⟨c, ix⟩⟩⟩ e p := by
  rw [encode_ldpsw] at he
  obtain ⟨hf, rfl⟩ := pair_mem he
  have hoff := pairOff_eq 2 4 (.inl ⟨rfl, rfl⟩) _ hf
  refine ld_core _ 4 (fun b => ((BitVec.ofNat 32 (Nat.ofBytes b)).signExtend 64 : BitVec 64)) d1 d2 base c ix p
    _ _ (ldpswBody (zrField d1).toNat (zrField d2).toNat) (pno_of ix base d1 d2 hno)
    (matches_ldpsw ix _ _ _ _) (fun σ hσ => ?_) ?_ ?_ (fun s post => kraken_ldpsw d1 d2 base c ix s p post)
    (fun hb => by simp [Instr.spBase, Instr.spBase.isSP, hb])
  · rw [ldpsw_eq σ hσ ix _ _ _ _ (zr_ne d1 d2 htt) (pno_of ix base d1 d2 hno), hoff]
  · intro σ hσ a ha hp hh A b1 b2 h1 h2 hlow k'
    rw [ldpswBody_run σ hσ (zrField d1) (zrField d2) a ha hp hh A b1 b2 h1 h2 hlow k', sw64, sw64]
  · intro σ hσ a ha hp hh A hm hlow k'
    exact ldpswBody_bad σ hσ _ _ a ha hp hh A hm hlow k'

theorem ldpsw_needed [Kraken.Labels] (d1 d2 : RegOrZr .W64) (base : RegOrSp .W64) (c : ConstExpr)
    (ix : Option Index) (p : Std.Rco Int64) (e : Enc) (hb : base.base = .SP) (htt : sameZr d1 d2 = false)
    (hno : ix = none ∨ (sameReg base d1 = false ∧ sameReg base d2 = false))
    (he : e ∈ encode ⟨.W64, .LDPSW d1 d2 ⟨base, .imm ⟨c, ix⟩⟩⟩ (·.interp! p)) :
    SpNeeded ⟨.W64, .LDPSW d1 d2 ⟨base, .imm ⟨c, ix⟩⟩⟩ e p
      (fun s => kaddrP s base c p ix) (2 * 4) := by
  rw [encode_ldpsw] at he
  obtain ⟨hf, rfl⟩ := pair_mem he
  have hoff := pairOff_eq 2 4 (.inl ⟨rfl, rfl⟩) _ hf
  refine ld_core_needed _ 4 (fun b => ((BitVec.ofNat 32 (Nat.ofBytes b)).signExtend 64 : BitVec 64)) d1 d2 base c ix p
    _ _ (ldpswBody (zrField d1).toNat (zrField d2).toNat) (pno_of ix base d1 d2 hno)
    (matches_ldpsw ix _ _ _ _) (fun σ hσ => ?_) ?_ ?_ (fun s post => kraken_ldpsw d1 d2 base c ix s p post)
    hb
  · rw [ldpsw_eq σ hσ ix _ _ _ _ (zr_ne d1 d2 htt) (pno_of ix base d1 d2 hno), hoff]
  · intro σ hσ a ha hp hh A b1 b2 h1 h2 hlow k'
    rw [ldpswBody_run σ hσ (zrField d1) (zrField d2) a ha hp hh A b1 b2 h1 h2 hlow k', sw64, sw64]
  · intro σ hσ a ha hp hh A hm hlow k'
    exact ldpswBody_bad σ hσ _ _ a ha hp hh A hm hlow k'

theorem stp_matches [Kraken.Labels] (w : RegWidth) (s1 s2 : RegOrZr w) (base : RegOrSp .W64) (c : ConstExpr)
    (ix : Option Index) (p : Std.Rco Int64) (e : Enc)
    (hno : ix = none ∨ (sameReg base s1 = false ∧ sameReg base s2 = false))
    (he : e ∈ encode ⟨w, .STP s1 s2 ⟨base, .imm ⟨c, ix⟩⟩⟩ (·.interp! p)) :
    SoundForAnyPC ⟨w, .STP s1 s2 ⟨base, .imm ⟨c, ix⟩⟩⟩ e p ∧ CompleteForAnyPC ⟨w, .STP s1 s2 ⟨base, .imm ⟨c, ix⟩⟩⟩ e p := by
  rw [encode_stp] at he
  obtain ⟨hf, rfl⟩ := pair_mem he
  have hoff := pairOff_w w _ hf
  refine st_core _ (w : MemWidth).bytes (by cases w <;> decide) s1 s2 base c ix p _ _
    (fun s => Mem.storeInt (Mem.storeInt s.dmem (kaddrP s base c p ix) w.bytes (s.regs.getRegOrZr s1).toInt)
      (kaddrP s base c p ix + BitVec.ofNat 64 w.bytes) w.bytes (s.regs.getRegOrZr s2).toInt)
    (matches_stp w ix _ _ _ _) (fun σ hσ => ?_)
    (fun s σ hs hm => rel_stp s p.lower p.upper σ hs.rel s1 s2 _ (by rw [hs.len]; simp) hm)
    (fun s post => kraken_stp' w s1 s2 base c ix s p post)
    (fun hb => by simp [Instr.spBase, Instr.spBase.isSP, hb])
  rw [stp_eq σ hσ w ix _ _ _ _ (pno_of ix base s1 s2 hno), hoff]

theorem stp_needed [Kraken.Labels] (w : RegWidth) (s1 s2 : RegOrZr w) (base : RegOrSp .W64) (c : ConstExpr)
    (ix : Option Index) (p : Std.Rco Int64) (e : Enc) (hb : base.base = .SP)
    (hno : ix = none ∨ (sameReg base s1 = false ∧ sameReg base s2 = false))
    (he : e ∈ encode ⟨w, .STP s1 s2 ⟨base, .imm ⟨c, ix⟩⟩⟩ (·.interp! p)) :
    SpNeeded ⟨w, .STP s1 s2 ⟨base, .imm ⟨c, ix⟩⟩⟩ e p
      (fun s => kaddrP s base c p ix) (2 * (w : MemWidth).bytes) := by
  rw [encode_stp] at he
  obtain ⟨hf, rfl⟩ := pair_mem he
  have hoff := pairOff_w w _ hf
  refine st_core_needed _ (w : MemWidth).bytes (by cases w <;> decide) s1 s2 base c ix p _ _
    (fun s => Mem.storeInt (Mem.storeInt s.dmem (kaddrP s base c p ix) w.bytes (s.regs.getRegOrZr s1).toInt)
      (kaddrP s base c p ix + BitVec.ofNat 64 w.bytes) w.bytes (s.regs.getRegOrZr s2).toInt)
    (matches_stp w ix _ _ _ _) (fun σ hσ => ?_)
    (fun s σ hs hm => rel_stp s p.lower p.upper σ hs.rel s1 s2 _ (by rw [hs.len]; simp) hm)
    (fun s post => kraken_stp' w s1 s2 base c ix s p post)
    hb
  rw [stp_eq σ hσ w ix _ _ _ _ (pno_of ix base s1 s2 hno), hoff]


theorem undefSt_kb (σ : St) (hσ : PairUndefSt σ) : PairUndefSt { σ with krakenBranched := false } :=
  ⟨⟨hσ.feat, hσ.el, hσ.nrw, hσ.pc, hσ.ld, hσ.st⟩, hσ.ldp⟩

theorem ldp_undef [Kraken.Labels] (w : RegWidth) (d1 d2 : RegOrZr w) (base : RegOrSp .W64) (c : ConstExpr)
    (ix : Option Index) (p : Std.Rco Int64) (e : Enc)
    (hu : Instr.unpredictable ⟨w, .LDP d1 d2 ⟨base, .imm ⟨c, ix⟩⟩⟩ = true)
    (he : e ∈ encode ⟨w, .LDP d1 d2 ⟨base, .imm ⟨c, ix⟩⟩⟩ (·.interp! p)) (σ : St) (hσ : PairUndefSt σ) :
    (Arm.run e σ).All (fun _ => False) (fun x => IsUndefined x.1) := by
  rw [encode_ldp] at he
  obtain ⟨-, rfl⟩ := pair_mem he
  refine arm_exc _ σ (matches_ldp w ix _ _ _ _) _ ?_
  rcases ix with _ | (_ | _)
  · have hz : sameZr d1 d2 = true := by simpa [Instr.unpredictable, AddrExpr.wback] using hu
    exact ldp_none_undef _ (undefSt_kb σ hσ) w _ _ _ _ (by rw [zr_eq d1 d2 hz])
  · have hz : (sameReg base d1 || sameReg base d2) = true ∨ sameZr d1 d2 = true := by
      simpa [Instr.unpredictable, AddrExpr.wback] using hu
    exact ldp_pre_undef _ (undefSt_kb σ hσ) w _ _ _ _
      (hz.imp (cond_of base d1 d2) (fun hz => by rw [zr_eq d1 d2 hz]))
  · have hz : (sameReg base d1 || sameReg base d2) = true ∨ sameZr d1 d2 = true := by
      simpa [Instr.unpredictable, AddrExpr.wback] using hu
    exact ldp_post_undef _ (undefSt_kb σ hσ) w _ _ _ _
      (hz.imp (cond_of base d1 d2) (fun hz => by rw [zr_eq d1 d2 hz]))

theorem ldpsw_undef [Kraken.Labels] (d1 d2 : RegOrZr .W64) (base : RegOrSp .W64) (c : ConstExpr)
    (ix : Option Index) (p : Std.Rco Int64) (e : Enc)
    (hu : Instr.unpredictable ⟨.W64, .LDPSW d1 d2 ⟨base, .imm ⟨c, ix⟩⟩⟩ = true)
    (he : e ∈ encode ⟨.W64, .LDPSW d1 d2 ⟨base, .imm ⟨c, ix⟩⟩⟩ (·.interp! p)) (σ : St) (hσ : PairUndefSt σ) :
    (Arm.run e σ).All (fun _ => False) (fun x => IsUndefined x.1) := by
  rw [encode_ldpsw] at he
  obtain ⟨-, rfl⟩ := pair_mem he
  refine arm_exc _ σ (matches_ldpsw ix _ _ _ _) _ ?_
  rcases ix with _ | (_ | _)
  · have hz : sameZr d1 d2 = true := by simpa [Instr.unpredictable, AddrExpr.wback] using hu
    exact ldpsw_none_undef _ (undefSt_kb σ hσ) _ _ _ _ (by rw [zr_eq d1 d2 hz])
  · have hz : (sameReg base d1 || sameReg base d2) = true ∨ sameZr d1 d2 = true := by
      simpa [Instr.unpredictable, AddrExpr.wback] using hu
    exact ldpsw_pre_undef _ (undefSt_kb σ hσ) _ _ _ _
      (hz.imp (cond_of base d1 d2) (fun hz => by rw [zr_eq d1 d2 hz]))
  · have hz : (sameReg base d1 || sameReg base d2) = true ∨ sameZr d1 d2 = true := by
      simpa [Instr.unpredictable, AddrExpr.wback] using hu
    exact ldpsw_post_undef _ (undefSt_kb σ hσ) _ _ _ _
      (hz.imp (cond_of base d1 d2) (fun hz => by rw [zr_eq d1 d2 hz]))

theorem stp_undef [Kraken.Labels] (w : RegWidth) (s1 s2 : RegOrZr w) (base : RegOrSp .W64) (c : ConstExpr)
    (ix : Option Index) (p : Std.Rco Int64) (e : Enc)
    (hu : Instr.unpredictable ⟨w, .STP s1 s2 ⟨base, .imm ⟨c, ix⟩⟩⟩ = true)
    (he : e ∈ encode ⟨w, .STP s1 s2 ⟨base, .imm ⟨c, ix⟩⟩⟩ (·.interp! p)) (σ : St) (hσ : PairUndefSt σ) :
    (Arm.run e σ).All (fun _ => False) (fun x => IsUndefined x.1) := by
  rw [encode_stp] at he
  obtain ⟨-, rfl⟩ := pair_mem he
  refine arm_exc _ σ (matches_stp w ix _ _ _ _) _ ?_
  rcases ix with _ | (_ | _)
  · simp [Instr.unpredictable, AddrExpr.wback] at hu
  · have hz : (sameReg base s1 || sameReg base s2) = true := by
      simpa [Instr.unpredictable, AddrExpr.wback] using hu
    exact stp_pre_undef _ (undefSt_kb σ hσ) w _ _ _ _ (cond_of base s1 s2 hz)
  · have hz : (sameReg base s1 || sameReg base s2) = true := by
      simpa [Instr.unpredictable, AddrExpr.wback] using hu
    exact stp_post_undef _ (undefSt_kb σ hσ) w _ _ _ _ (cond_of base s1 s2 hz)

/-- Sixteen zero bytes at `a`, in an otherwise empty memory. -/
def freshMem16 (a : BitVec 64) : Asl.Mem := _root_.Mem.storeBytes (∅ : Asl.Mem) a (List.replicate 16 0)

theorem freshMem16_mapped (a : BitVec 64) (n : Nat) (hn : n ≤ 16) : Asl.Mem.mapped (freshMem16 a) a n = true := by
  simp only [Asl.Mem.mapped, List.all_eq_true, List.mem_range, freshMem16]
  intro i hi
  rw [get?_storeBytes _ _ _ _ (by simp)]
  have hi16 : i < 16 := by omega
  have : (a + BitVec.ofNat 64 i - a).toNat = i := by
    rw [show a + BitVec.ofNat 64 i - a = BitVec.ofNat 64 i by bv_omega, BitVec.toNat_ofNat]; omega
  simp [this, hi16]

/-- The witness's register value for a pair access (`witV`). -/
def pairV [Kraken.Labels] (c : ConstExpr) (p : Std.Rco Int64) (ix : Option Index) : BitVec 64 :=
  witV (c.interp! p).toInt (ix == some .Post)

theorem kaddrP_low [Kraken.Labels] (base : RegOrSp .W64) (c : ConstExpr) (p : Std.Rco Int64)
    (ix : Option Index) :
    (kaddrP ({ regs := witRegs (pairV c p ix) } : MachineData) base c p ix).toNat + 16 ≤ 2 ^ 55 := by
  have h := witAddr_low (c.interp! p).toInt 0 (by decide)
  simp only [BitVec.add_zero] at h
  rcases ix with _ | _ | _
  · simp only [kaddrP, knew, pairV, witRegs_get, BitVec.signed]
    rw [show ((none : Option Index) == some .Post) = false from rfl, witV_add]; exact h
  · simp only [kaddrP, knew, pairV, witRegs_get, BitVec.signed]
    rw [show ((some Index.Pre : Option Index) == some .Post) = false from rfl, witV_add]; exact h
  · simp only [kaddrP, pairV, witRegs_get,
      show ((some Index.Post : Option Index) == some .Post) = true from rfl, witV, ite_true]
    decide

/-- Kraken's state for the justification: every register `pairV`, so that the access address is
low and SP is 16-byte aligned, and sixteen bytes mapped there. -/
def pairSt [Kraken.Labels] (base : RegOrSp .W64) (c : ConstExpr) (p : Std.Rco Int64)
    (ix : Option Index) : MachineData :=
  { regs := witRegs (pairV c p ix),
    dmem := freshMem16 (kaddrP ({ regs := witRegs (pairV c p ix) } : MachineData) base c p ix) }

theorem pairSt_low [Kraken.Labels] (base : RegOrSp .W64) (c : ConstExpr) (p : Std.Rco Int64)
    (ix : Option Index) : MemLow (pairSt base c p ix).dmem :=
  memLow_fresh _ 16 (by decide) (kaddrP_low base c p ix)

theorem ldp_completes [Kraken.Labels] (w : RegWidth) (d1 d2 : RegOrZr w) (base : RegOrSp .W64)
    (c : ConstExpr) (ix : Option Index) (p : Std.Rco Int64) :
    (KrakenASL.Kraken.run ⟨w, .LDP d1 d2 ⟨base, .imm ⟨c, ix⟩⟩⟩
      (pairSt base c p ix) p).All (fun st => st.pc = p.upper) := by
  rw [kraken_ldp]
  obtain ⟨h1, h2⟩ := mapped_split _ _ w.bytes w.bytes
    (freshMem16_mapped (kaddrP (pairSt base c p ix) base c p ix) _ (by cases w <;> decide))
  obtain ⟨b1, hb1⟩ := loadBytes_of_mapped h1
  obtain ⟨b2, hb2⟩ := loadBytes_of_mapped h2
  exact ⟨fun _ => witV_sp _ _, b1, b2, hb1, hb2, rfl⟩

theorem ldpsw_completes [Kraken.Labels] (d1 d2 : RegOrZr .W64) (base : RegOrSp .W64)
    (c : ConstExpr) (ix : Option Index) (p : Std.Rco Int64) :
    (KrakenASL.Kraken.run ⟨.W64, .LDPSW d1 d2 ⟨base, .imm ⟨c, ix⟩⟩⟩
      (pairSt base c p ix) p).All (fun st => st.pc = p.upper) := by
  rw [kraken_ldpsw]
  obtain ⟨h1, h2⟩ := mapped_split _ _ 4 4 (freshMem16_mapped (kaddrP (pairSt base c p ix) base c p ix) _ (by decide))
  obtain ⟨b1, hb1⟩ := loadBytes_of_mapped h1
  obtain ⟨b2, hb2⟩ := loadBytes_of_mapped h2
  exact ⟨fun _ => witV_sp _ _, b1, b2, hb1, hb2, rfl⟩

theorem stp_completes [Kraken.Labels] (w : RegWidth) (s1 s2 : RegOrZr w) (base : RegOrSp .W64)
    (c : ConstExpr) (ix : Option Index) (p : Std.Rco Int64) :
    (KrakenASL.Kraken.run ⟨w, .STP s1 s2 ⟨base, .imm ⟨c, ix⟩⟩⟩
      (pairSt base c p ix) p).All (fun st => st.pc = p.upper) := by
  rw [kraken_stp']
  exact ⟨fun _ => witV_sp _ _, freshMem16_mapped (kaddrP (pairSt base c p ix) base c p ix) _ (by cases w <;> decide), rfl⟩

/-! ## For the headline -/

theorem ldp_matchesASL (w : RegWidth) (d1 d2 : RegOrZr w) (a : AddrExpr)
    (hs : Instr.inScope ⟨w, .LDP d1 d2 a⟩ = true) (hx : Instr.excluded ⟨w, .LDP d1 d2 a⟩ = false) :
    MatchesASLAnyPC ⟨w, .LDP d1 d2 a⟩ := by
  rcases a with ⟨base, ⟨c, ix⟩ | r⟩
  · have key : sameZr d1 d2 = false ∧ (ix = none ∨ (sameReg base d1 = false ∧ sameReg base d2 = false)) := by
      rcases ix with _ | (_ | _) <;> simp_all [Instr.excluded, Instr.unpredictable, AddrExpr.wback]
    exact ⟨fun _ p e he => (ldp_matches w d1 d2 base c ix p e key.1 key.2 he).1,
      fun _ _ p e he => (ldp_matches w d1 d2 base c ix p e key.1 key.2 he).2⟩
  · exact absurd hs (by simp [Instr.inScope, Instr.inScopeRegN, Instr.inScopePrfm, Instr.inScopePair, Instr.inScopeBarrier])

theorem ldpsw_matchesASL (d1 d2 : RegOrZr .W64) (a : AddrExpr)
    (hs : Instr.inScope ⟨.W64, .LDPSW d1 d2 a⟩ = true) (hx : Instr.excluded ⟨.W64, .LDPSW d1 d2 a⟩ = false) :
    MatchesASLAnyPC ⟨.W64, .LDPSW d1 d2 a⟩ := by
  rcases a with ⟨base, ⟨c, ix⟩ | r⟩
  · have key : sameZr d1 d2 = false ∧ (ix = none ∨ (sameReg base d1 = false ∧ sameReg base d2 = false)) := by
      rcases ix with _ | (_ | _) <;> simp_all [Instr.excluded, Instr.unpredictable, AddrExpr.wback]
    exact ⟨fun _ p e he => (ldpsw_matches d1 d2 base c ix p e key.1 key.2 he).1,
      fun _ _ p e he => (ldpsw_matches d1 d2 base c ix p e key.1 key.2 he).2⟩
  · exact absurd hs (by simp [Instr.inScope, Instr.inScopeRegN, Instr.inScopePrfm, Instr.inScopePair, Instr.inScopeBarrier])

theorem stp_matchesASL (w : RegWidth) (s1 s2 : RegOrZr w) (a : AddrExpr)
    (hs : Instr.inScope ⟨w, .STP s1 s2 a⟩ = true) (hx : Instr.excluded ⟨w, .STP s1 s2 a⟩ = false) :
    MatchesASLAnyPC ⟨w, .STP s1 s2 a⟩ := by
  rcases a with ⟨base, ⟨c, ix⟩ | r⟩
  · have key : ix = none ∨ (sameReg base s1 = false ∧ sameReg base s2 = false) := by
      rcases ix with _ | (_ | _) <;> simp_all [Instr.excluded, Instr.unpredictable, AddrExpr.wback]
    exact ⟨fun _ p e he => (stp_matches w s1 s2 base c ix p e key he).1,
      fun _ _ p e he => (stp_matches w s1 s2 base c ix p e key he).2⟩
  · exact absurd hs (by simp [Instr.inScope, Instr.inScopeRegN, Instr.inScopePrfm, Instr.inScopePair, Instr.inScopeBarrier])

theorem ldp_encode_iff (w : RegWidth) (d1 d2 : RegOrZr w) (a : AddrExpr) (val : ConstExpr → Int64) :
    encode ⟨w, .LDP d1 d2 a⟩ val ≠ [] ↔
      (Instr.inScope ⟨w, .LDP d1 d2 a⟩ && Instr.isEncodable ⟨w, .LDP d1 d2 a⟩ val) = true := by
  rcases a with ⟨base, ⟨c, ix⟩ | r⟩
  · rw [encode_ldp]
    rcases ix with _ | (_ | _) <;> simp only [Instr.inScope, Instr.inScopeRegN, Instr.inScopePrfm, Instr.inScopePair,
        Instr.isEncodable, Instr.isEncodableRegN, Instr.isEncodablePrfm, Instr.isEncodablePair,
        ldStPairEnc, Bool.true_and] <;>
      split <;> simp_all
  · exact iff_of_false (fun h => h rfl) (fun h => Bool.false_ne_true h)

theorem ldpsw_encode_iff (d1 d2 : RegOrZr .W64) (a : AddrExpr) (val : ConstExpr → Int64) :
    encode ⟨.W64, .LDPSW d1 d2 a⟩ val ≠ [] ↔
      (Instr.inScope ⟨.W64, .LDPSW d1 d2 a⟩ && Instr.isEncodable ⟨.W64, .LDPSW d1 d2 a⟩ val) = true := by
  rcases a with ⟨base, ⟨c, ix⟩ | r⟩
  · rw [encode_ldpsw]
    rcases ix with _ | (_ | _) <;> simp only [Instr.inScope, Instr.inScopeRegN, Instr.inScopePrfm, Instr.inScopePair,
        Instr.isEncodable, Instr.isEncodableRegN, Instr.isEncodablePrfm, Instr.isEncodablePair,
        ldStPairEnc, Bool.true_and] <;>
      split <;> simp_all
  · exact iff_of_false (fun h => h rfl) (fun h => Bool.false_ne_true h)

theorem stp_encode_iff (w : RegWidth) (s1 s2 : RegOrZr w) (a : AddrExpr) (val : ConstExpr → Int64) :
    encode ⟨w, .STP s1 s2 a⟩ val ≠ [] ↔
      (Instr.inScope ⟨w, .STP s1 s2 a⟩ && Instr.isEncodable ⟨w, .STP s1 s2 a⟩ val) = true := by
  rcases a with ⟨base, ⟨c, ix⟩ | r⟩
  · rw [encode_stp]
    rcases ix with _ | (_ | _) <;> simp only [Instr.inScope, Instr.inScopeRegN, Instr.inScopePrfm, Instr.inScopePair,
        Instr.isEncodable, Instr.isEncodableRegN, Instr.isEncodablePrfm, Instr.isEncodablePair,
        ldStPairEnc, Bool.true_and] <;>
      split <;> simp_all
  · exact iff_of_false (fun h => h rfl) (fun h => Bool.false_ne_true h)

end KrakenASL.Proofs.LdStPair
