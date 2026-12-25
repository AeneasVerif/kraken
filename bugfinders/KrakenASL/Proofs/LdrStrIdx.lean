module

public import KrakenASL.Proofs.LdrStr
public import KrakenASL.Proofs.BranchEval
import all Kraken.Mem

/-! # LDR and STR (immediate, pre- and post-indexed): the spec's step, and Kraken's agreement

The base register is written back. Where the base (not SP) is also the transfer register the spec
leaves the outcome to the implementation (`Instr.unpredictable`, excluded); everywhere else the
spec's choice point is not reached. -/

@[expose] public section

open Kraken.AArch64

namespace KrakenASL.Proofs.LdrStrIdx

open KrakenASL KrakenASL.Spec KrakenASL.Asl KrakenASL.Proofs KrakenASL.Proofs.LdrStr

theorem fld (size opc : BitVec 2) (imm9 : BitVec 9) (pre : BitVec 1) (rn rt : BitVec 5) :
    ((ldStIdxWord size opc imm9 pre rn rt : BitVec 32) >>> 30).setWidth 2 = size ∧
    ((ldStIdxWord size opc imm9 pre rn rt : BitVec 32) >>> 26).setWidth 1 = 0 ∧
    ((ldStIdxWord size opc imm9 pre rn rt : BitVec 32) >>> 22).setWidth 2 = opc ∧
    ((ldStIdxWord size opc imm9 pre rn rt : BitVec 32) >>> 12).setWidth 9 = imm9 ∧
    ((ldStIdxWord size opc imm9 pre rn rt : BitVec 32) >>> 5).setWidth 5 = rn ∧
    ((ldStIdxWord size opc imm9 pre rn rt : BitVec 32) >>> 0).setWidth 5 = rt := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ext i hi <;>
    simp only [ldStIdxWord, BitVec.getElem_setWidth, BitVec.getLsbD_ushiftRight,
      BitVec.getLsbD_append] <;>
    rcases i with _|_|_|_|_|_|_|_|_|i <;> first | omega | simp

theorem SE9 (s : St) (x : BitVec 9) :
    («SignExtend-1» 64 9 ⟨9, x⟩).run s = .ok (⟨64, x.signExtend 64⟩, s) := by
  simp [«SignExtend-1», «Replicate-1», «Ones-1», «Zeros-1», Asl.assert, Asl.Int.slice,
    Bits.concat, Bits.eq, Bits.lit, Bits.not]
  cases hm : x.msb <;> simp [Functor.map]
  all_goals
    simp only [msb_shift x (by omega), hm, ite_true, ite_false, Bool.false_eq_true, Outcome.bind,
      Function.comp, Outcome.ok.injEq, Prod.mk.injEq, and_true, Bits.mk.injEq, true_and]
    apply heq_of_eq
    ext i hi
    simp only [BitVec.getElem_append, BitVec.getElem_signExtend]
    split <;> try simp_all [BitVec.msb_eq_getLsbD_last]
    all_goals simp only [show (36028797018963967#55) = BitVec.allOnes 55 by decide,
      BitVec.getElem_allOnes]

/-- The spec's writeback of the base register `n` (SP when 31). -/
def wbk (n : Nat) (x : Bits) : Spec.M Unit :=
  if (n : Int) = 31 then «SP-1» 64 x else «X-3» 64 x (n : Int)

/-- The rest of LDR (pre- or post-indexed) once the base is read. -/
def ldrIdxRest (w : RegWidth) (pre : Bool) (imm9 : BitVec 9) (n t : Nat) (a : AccessDescriptor)
    (b : Bits) : Spec.M Unit :=
  match pre with
  | true =>
    «AddressAdd-1» b ⟨64, imm9.signExtend 64⟩ a >>= fun addr =>
    Spec.Mem (w.bits : Int) addr a >>= fun d =>
    «ZeroExtend-1» (w.bits : Int) (w.bits : Int) d >>= fun v =>
    «X-3» (w.bits : Int) v (t : Int) >>= fun _ => wbk n addr
  | false =>
    Spec.Mem (w.bits : Int) b a >>= fun d =>
    «ZeroExtend-1» (w.bits : Int) (w.bits : Int) d >>= fun v =>
    «X-3» (w.bits : Int) v (t : Int) >>= fun _ =>
    «AddressAdd-1» b ⟨64, imm9.signExtend 64⟩ a >>= wbk n

/-- The rest of STR (pre- or post-indexed) once the base is read. -/
def strIdxRest (w : RegWidth) (pre : Bool) (imm9 : BitVec 9) (n t : Nat) (a : AccessDescriptor)
    (b : Bits) : Spec.M Unit :=
  match pre with
  | true =>
    «AddressAdd-1» b ⟨64, imm9.signExtend 64⟩ a >>= fun addr =>
    (Asl.Int.slice 0 0 (w.bits : Int) : Spec.M Bits) >>= fun _ =>
    X (w.bits : Int) (t : Int) >>= fun d =>
    «Mem-1» (w.bits : Int) d addr a >>= fun _ => wbk n addr
  | false =>
    (Asl.Int.slice 0 0 (w.bits : Int) : Spec.M Bits) >>= fun _ =>
    X (w.bits : Int) (t : Int) >>= fun d =>
    «Mem-1» (w.bits : Int) d b a >>= fun _ =>
    «AddressAdd-1» b ⟨64, imm9.signExtend 64⟩ a >>= wbk n

/-- Reading the base, then `k`. -/
def withBase (n : Nat) (k : Bits → Spec.M Unit) : Spec.M Unit :=
  if (n : Int) = 31 then CheckSPAlignment >>= fun _ => SP 64 >>= k
  else X 64 (n : Int) >>= k

/-- The transfer register is not the base, or the base is SP: the spec's choice point is not
reached. -/
def NoOverlap (n t : Nat) : Prop := n = 31 ∨ n ≠ t

theorem cu_false (n t : Nat) (h : NoOverlap n t) :
    (((n : Int) == (t : Int)) && ((n : Int) != 31)) = false := by
  rcases h with h1 | h1 <;> simp [h1]
  omega

theorem ldrPre_eq (σ : St) (h : Inv σ) (w : RegWidth) (imm9 : BitVec 9) (base : RegOrSp .W64)
    (r : RegOrZr w) (hne : NoOverlap (regField base).toNat (zrField r).toNat) :
    (Cls.run .instr_ldr_imm_gen_iclass_pre_index
      ⟨32, ldStIdxWord (w : MemWidth).sizeField 1 imm9 1 (regField base) (zrField r)⟩).run σ =
    ((«CreateAccDescGPR-1» MemOp.MemOp_LOAD false false true ((zrField r).toNat : Int)).run σ).bind
      fun q => (withBase (regField base).toNat
        (ldrIdxRest w true imm9 (regField base).toNat (zrField r).toNat q.1)).run q.2 := by
  obtain ⟨f1, f2, f3, f4, f5, f6⟩ := fld (w : MemWidth).sizeField 1 imm9 1 (regField base) (zrField r)
  have hel := h.el0
  simp only [Cls.run]
  unfold instr_ldr_imm_gen_iclass_pre_index
  simp only [Int.reduceSub, Int.reduceAdd]
  rw [slice_word _ _ _ (by decide), slice_word _ _ _ (by decide), slice_word _ _ _ (by decide),
    slice_word _ _ _ (by decide), slice_word _ _ _ (by decide), slice_word _ _ _ (by decide)]
  simp only [Int.reduceToNat, f1, f2, f3, f4, f5, f6, pure_bind]
  have hu : ∀ x : BitVec 5, ({ w := 5, v := x } : Bits).UInt = (x.toNat : Int) := fun _ => rfl
  have hcu := cu_false _ _ hne
  simp only [Bool.false_eq_true, ite_false, Bool.not_false, ite_true, hu,
    Bool.true_and, Bool.true_or, hcu]
  have hbeq : (((regField base).toNat : Int) == 31) = decide (((regField base).toNat : Int) = 31) := rfl
  cases w <;>
  · simp only [MemWidth.sizeField, show ((⟨2, 2⟩ : Bits).UInt) = 2 from rfl,
      show ((⟨2, 3⟩ : Bits).UInt) = 3 from rfl, show (shl 8 2 : M Int) = pure 32 by rfl,
      show (shl 8 3 : M Int) = pure 64 by rfl, pure_bind, beq_self_eq_true, ite_true,
      show ((32 : Int) == 64) = false by rfl, Bool.false_eq_true, ite_false]
    simp only [bind_run, SE9, Outcome.ok_bind', getThe_run, hel,
      show (!(Bits.eq ⟨2, 0⟩ (Bits.lit 2 0))) = false from rfl]
    congr 1; funext q
    simp only [hbeq, decide_eq_true_eq, withBase]
    delta ldrIdxRest wbk
    split <;> rfl

theorem ldrPost_eq (σ : St) (h : Inv σ) (w : RegWidth) (imm9 : BitVec 9) (base : RegOrSp .W64)
    (r : RegOrZr w) (hne : NoOverlap (regField base).toNat (zrField r).toNat) :
    (Cls.run .instr_ldr_imm_gen_iclass_post_index
      ⟨32, ldStIdxWord (w : MemWidth).sizeField 1 imm9 0 (regField base) (zrField r)⟩).run σ =
    ((«CreateAccDescGPR-1» MemOp.MemOp_LOAD false false true ((zrField r).toNat : Int)).run σ).bind
      fun q => (withBase (regField base).toNat
        (ldrIdxRest w false imm9 (regField base).toNat (zrField r).toNat q.1)).run q.2 := by
  obtain ⟨f1, f2, f3, f4, f5, f6⟩ := fld (w : MemWidth).sizeField 1 imm9 0 (regField base) (zrField r)
  have hel := h.el0
  simp only [Cls.run]
  unfold instr_ldr_imm_gen_iclass_post_index
  simp only [Int.reduceSub, Int.reduceAdd]
  rw [slice_word _ _ _ (by decide), slice_word _ _ _ (by decide), slice_word _ _ _ (by decide),
    slice_word _ _ _ (by decide), slice_word _ _ _ (by decide), slice_word _ _ _ (by decide)]
  simp only [Int.reduceToNat, f1, f2, f3, f4, f5, f6, pure_bind]
  have hu : ∀ x : BitVec 5, ({ w := 5, v := x } : Bits).UInt = (x.toNat : Int) := fun _ => rfl
  have hcu := cu_false _ _ hne
  simp only [Bool.false_eq_true, ite_false, ite_true, hu,
    Bool.true_and, Bool.true_or, hcu, Bool.not_true]
  have hbeq : (((regField base).toNat : Int) == 31) = decide (((regField base).toNat : Int) = 31) := rfl
  cases w <;>
  · simp only [MemWidth.sizeField, show ((⟨2, 2⟩ : Bits).UInt) = 2 from rfl,
      show ((⟨2, 3⟩ : Bits).UInt) = 3 from rfl, show (shl 8 2 : M Int) = pure 32 by rfl,
      show (shl 8 3 : M Int) = pure 64 by rfl, pure_bind, beq_self_eq_true, ite_true,
      show ((32 : Int) == 64) = false by rfl, Bool.false_eq_true, ite_false]
    simp only [bind_run, SE9, Outcome.ok_bind', getThe_run, hel,
      show (!(Bits.eq ⟨2, 0⟩ (Bits.lit 2 0))) = false from rfl]
    congr 1; funext q
    simp only [hbeq, decide_eq_true_eq, withBase]
    delta ldrIdxRest wbk
    split <;> rfl

theorem strPre_eq (σ : St) (h : Inv σ) (w : RegWidth) (imm9 : BitVec 9) (base : RegOrSp .W64)
    (r : RegOrZr w) (hne : NoOverlap (regField base).toNat (zrField r).toNat) :
    (Cls.run .instr_str_imm_gen_iclass_pre_index
      ⟨32, ldStIdxWord (w : MemWidth).sizeField 0 imm9 1 (regField base) (zrField r)⟩).run σ =
    ((«CreateAccDescGPR-1» MemOp.MemOp_STORE false false true ((zrField r).toNat : Int)).run σ).bind
      fun q => (withBase (regField base).toNat
        (strIdxRest w true imm9 (regField base).toNat (zrField r).toNat q.1)).run q.2 := by
  obtain ⟨f1, f2, f3, f4, f5, f6⟩ := fld (w : MemWidth).sizeField 0 imm9 1 (regField base) (zrField r)
  have hel := h.el0
  simp only [Cls.run]
  unfold instr_str_imm_gen_iclass_pre_index
  simp only [Int.reduceSub, Int.reduceAdd]
  rw [slice_word _ _ _ (by decide), slice_word _ _ _ (by decide), slice_word _ _ _ (by decide),
    slice_word _ _ _ (by decide), slice_word _ _ _ (by decide), slice_word _ _ _ (by decide)]
  simp only [Int.reduceToNat, f1, f2, f3, f4, f5, f6, pure_bind]
  have hu : ∀ x : BitVec 5, ({ w := 5, v := x } : Bits).UInt = (x.toNat : Int) := fun _ => rfl
  have hcu := cu_false _ _ hne
  simp only [Bool.false_eq_true, ite_false, Bool.not_false, ite_true, hu,
    Bool.true_and, Bool.true_or, hcu]
  have hbeq : (((regField base).toNat : Int) == 31) = decide (((regField base).toNat : Int) = 31) := rfl
  cases w <;>
  · simp only [MemWidth.sizeField, show ((⟨2, 2⟩ : Bits).UInt) = 2 from rfl,
      show ((⟨2, 3⟩ : Bits).UInt) = 3 from rfl, show (shl 8 2 : M Int) = pure 32 by rfl,
      show (shl 8 3 : M Int) = pure 64 by rfl, pure_bind]
    simp only [bind_run, SE9, Outcome.ok_bind', getThe_run, hel,
      show (!(Bits.eq ⟨2, 0⟩ (Bits.lit 2 0))) = false from rfl]
    congr 1; funext q
    simp only [hbeq, decide_eq_true_eq, withBase]
    delta strIdxRest wbk
    split <;> rfl

theorem strPost_eq (σ : St) (h : Inv σ) (w : RegWidth) (imm9 : BitVec 9) (base : RegOrSp .W64)
    (r : RegOrZr w) (hne : NoOverlap (regField base).toNat (zrField r).toNat) :
    (Cls.run .instr_str_imm_gen_iclass_post_index
      ⟨32, ldStIdxWord (w : MemWidth).sizeField 0 imm9 0 (regField base) (zrField r)⟩).run σ =
    ((«CreateAccDescGPR-1» MemOp.MemOp_STORE false false true ((zrField r).toNat : Int)).run σ).bind
      fun q => (withBase (regField base).toNat
        (strIdxRest w false imm9 (regField base).toNat (zrField r).toNat q.1)).run q.2 := by
  obtain ⟨f1, f2, f3, f4, f5, f6⟩ := fld (w : MemWidth).sizeField 0 imm9 0 (regField base) (zrField r)
  have hel := h.el0
  simp only [Cls.run]
  unfold instr_str_imm_gen_iclass_post_index
  simp only [Int.reduceSub, Int.reduceAdd]
  rw [slice_word _ _ _ (by decide), slice_word _ _ _ (by decide), slice_word _ _ _ (by decide),
    slice_word _ _ _ (by decide), slice_word _ _ _ (by decide), slice_word _ _ _ (by decide)]
  simp only [Int.reduceToNat, f1, f2, f3, f4, f5, f6, pure_bind]
  have hu : ∀ x : BitVec 5, ({ w := 5, v := x } : Bits).UInt = (x.toNat : Int) := fun _ => rfl
  have hcu := cu_false _ _ hne
  simp only [Bool.false_eq_true, ite_false, ite_true, hu,
    Bool.true_and, Bool.true_or, hcu, Bool.not_true]
  have hbeq : (((regField base).toNat : Int) == 31) = decide (((regField base).toNat : Int) = 31) := rfl
  cases w <;>
  · simp only [MemWidth.sizeField, show ((⟨2, 2⟩ : Bits).UInt) = 2 from rfl,
      show ((⟨2, 3⟩ : Bits).UInt) = 3 from rfl, show (shl 8 2 : M Int) = pure 32 by rfl,
      show (shl 8 3 : M Int) = pure 64 by rfl, pure_bind]
    simp only [bind_run, SE9, Outcome.ok_bind', getThe_run, hel,
      show (!(Bits.eq ⟨2, 0⟩ (Bits.lit 2 0))) = false from rfl]
    congr 1; funext q
    simp only [hbeq, decide_eq_true_eq, withBase]
    delta strIdxRest wbk
    split <;> rfl

/-! ## Running the rest -/

/-- The state after writing `v` back to base register `n` (SP when 31). -/
def wbSt (σ : St) (n : Nat) (v : BitVec 64) : St :=
  if n = 31 then { σ with «_SP_EL0» := ⟨64, v⟩ } else AddImm.St.setX' σ n v

theorem wbk_run (σ : St) (hel : σ.PSTATE.EL = ⟨2, 0⟩) (n : Nat) (hn : n < 32) (v : BitVec 64) :
    (wbk n ⟨64, v⟩).run σ = .ok ((), wbSt σ n v) := by
  unfold wbk wbSt
  by_cases h : n = 31
  · subst h
    rw [ite_eq_left (show ((31 : Nat) : Int) = 31 from rfl), SPw_run σ _ hel rfl]
    simp
  · rw [ite_eq_right (by omega), Xw_run σ n (by omega) 64 (by decide) ⟨64, v⟩ rfl]
    simp [h, AddImm.St.setX']

theorem wr_inv (σ : St) (h : Inv σ) (t : Nat) (v : BitVec 64) : Inv (MovWide.wr σ t v) :=
  h.of_fixed (by unfold MovWide.wr; split <;> rfl)

/-- The address of the access: the written-back value when pre-indexed, the base when post-indexed. -/
def accAddr (pre : Bool) (b : BitVec 64) (imm9 : BitVec 9) : BitVec 64 :=
  if pre then b + imm9.signExtend 64 else b

theorem ldrIdx_run (σ : St) (h : Inv σ) (w : RegWidth) (pre : Bool) (imm9 : BitVec 9) (n : Nat)
    (hn : n < 32) (dst : RegOrZr w) (a : AccessDescriptor) (ha : GprAcc a) (hp : a.ispair = false)
    (b : BitVec 64) (bs : List UInt8) (hl : σ.mem.loadBytes (accAddr pre b imm9) w.bytes = some bs)
    (hlow : MemLow σ.mem) :
    (ldrIdxRest w pre imm9 n (zrField dst).toNat a ⟨64, b⟩).run σ =
      .ok ((), wbSt (MovWide.wr σ (zrField dst).toNat ((BitVec.ofNat w.bits (Nat.ofBytes bs)).setWidth 64))
        n (b + imm9.signExtend 64)) := by
  have h' := wr_inv σ h (zrField dst).toNat ((BitVec.ofNat w.bits (Nat.ofBytes bs)).setWidth 64)
  cases pre
  · simp only [accAddr, Bool.false_eq_true, ite_false] at hl
    unfold ldrIdxRest
    rw [bind_run, mem_read' σ h w b a ha hp bs hl hlow, Outcome.ok_bind']
    dsimp only
    rw [bind_run, ZE_same, Outcome.ok_bind']
    dsimp only
    rw [bind_run, MovWide.Xw_zr_run, Outcome.ok_bind']
    dsimp only
    rw [bind_run, addressAdd_run _ h' ⟨64, b⟩ _ a rfl ha.el, Outcome.ok_bind']
    simp only [BitVec.setWidth_eq]
    exact wbk_run _ h'.el0 n hn _
  · simp only [accAddr, ite_true] at hl
    unfold ldrIdxRest
    rw [bind_run, addressAdd_run _ h ⟨64, b⟩ _ a rfl ha.el, Outcome.ok_bind']
    simp only [BitVec.setWidth_eq]
    rw [bind_run, mem_read' σ h w _ a ha hp bs hl hlow, Outcome.ok_bind']
    dsimp only
    rw [bind_run, ZE_same, Outcome.ok_bind']
    dsimp only
    rw [bind_run, MovWide.Xw_zr_run, Outcome.ok_bind']
    exact wbk_run _ h'.el0 n hn _

theorem ldrIdxRest_bad (σ : St) (h : Inv σ) (w : RegWidth) (pre : Bool) (imm9 : BitVec 9) (n t : Nat)
    (a : AccessDescriptor) (ha : GprAcc a) (hp : a.ispair = false) (b : BitVec 64)
    (hm : Asl.Mem.mapped σ.mem (accAddr pre b imm9) w.bytes = false) :
    ((ldrIdxRest w pre imm9 n t a ⟨64, b⟩).run σ).Bad := by
  cases pre
  · simp only [accAddr, Bool.false_eq_true, ite_false] at hm
    unfold ldrIdxRest
    rw [bind_run]
    apply Outcome.Bad_bind_left
    cases w
    · exact mem_read_bad σ h 4 (by decide) _ a ha hp hm
    · exact mem_read_bad σ h 8 (by decide) _ a ha hp hm
  · simp only [accAddr, ite_true] at hm
    unfold ldrIdxRest
    rw [bind_run, addressAdd_run σ h ⟨64, b⟩ _ a rfl ha.el, Outcome.ok_bind', bind_run]
    apply Outcome.Bad_bind_left
    simp only [BitVec.setWidth_eq]
    cases w
    · exact mem_read_bad σ h 4 (by decide) _ a ha hp hm
    · exact mem_read_bad σ h 8 (by decide) _ a ha hp hm

theorem slice0_run (σ : St) (n : Nat) : (Asl.Int.slice 0 0 (n : Int) : Spec.M Bits).run σ = .ok (⟨n, 0⟩, σ) := by
  simp only [Asl.Int.slice]; rw [ite_eq_left (by omega)]
  show Outcome.ok _ = _; congr 3 <;> simp

theorem strIdx_run (σ : St) (h : Inv σ) (w : RegWidth) (pre : Bool) (imm9 : BitVec 9) (n : Nat)
    (hn : n < 32) (src : RegOrZr w) (a : AccessDescriptor) (ha : GprAcc a) (hp : a.ispair = false)
    (b : BitVec 64) (hR : ∀ r : XReg, (σ._R r.num).w = 64)
    (hm : Asl.Mem.mapped σ.mem (accAddr pre b imm9) w.bytes = true) (hlow : MemLow σ.mem) :
    (strIdxRest w pre imm9 n (zrField src).toNat a ⟨64, b⟩).run σ =
      .ok ((), wbSt (stored σ (accAddr pre b imm9)
        (Nat.toBytes w.bytes (xval σ (zrField src).toNat w.bits).toNat)) n (b + imm9.signExtend 64)) := by
  have hx := X_zr_run σ (zrField src) (w.bits : Int) (by cases w <;> decide) (Branch.zr_R σ hR src)
  simp only [Int.toNat_natCast] at hx
  have hmw := fun a ha hp => mem_write' σ h w _ a ha hp (xval σ (zrField src).toNat w.bits) hm hlow
  have h' : Inv (stored σ (accAddr pre b imm9)
      (Nat.toBytes w.bytes (xval σ (zrField src).toNat w.bits).toNat)) := h.of_fixed rfl
  cases pre
  · unfold strIdxRest
    rw [bind_run, slice0_run, Outcome.ok_bind']
    dsimp only
    rw [bind_run, hx, Outcome.ok_bind']
    dsimp only
    rw [bind_run, show b = accAddr false b imm9 from rfl, hmw a ha hp, Outcome.ok_bind']
    dsimp only
    rw [bind_run, addressAdd_run _ h' ⟨64, _⟩ _ a rfl ha.el, Outcome.ok_bind']
    simp only [BitVec.setWidth_eq]
    exact wbk_run _ h'.el0 n hn _
  · unfold strIdxRest
    rw [bind_run, addressAdd_run _ h ⟨64, b⟩ _ a rfl ha.el, Outcome.ok_bind']
    simp only [BitVec.setWidth_eq]
    rw [bind_run, slice0_run, Outcome.ok_bind']
    dsimp only
    rw [bind_run, hx, Outcome.ok_bind']
    dsimp only
    rw [bind_run, show b + imm9.signExtend 64 = accAddr true b imm9 from rfl, hmw a ha hp, Outcome.ok_bind']
    exact wbk_run _ h'.el0 n hn _

theorem strIdxRest_bad (σ : St) (h : Inv σ) (w : RegWidth) (pre : Bool) (imm9 : BitVec 9) (n : Nat)
    (src : RegOrZr w) (a : AccessDescriptor) (ha : GprAcc a) (hp : a.ispair = false) (b : BitVec 64)
    (hR : ∀ r : XReg, (σ._R r.num).w = 64)
    (hm : Asl.Mem.mapped σ.mem (accAddr pre b imm9) w.bytes = false) :
    ((strIdxRest w pre imm9 n (zrField src).toNat a ⟨64, b⟩).run σ).Bad := by
  have hx := X_zr_run σ (zrField src) (w.bits : Int) (by cases w <;> decide) (Branch.zr_R σ hR src)
  simp only [Int.toNat_natCast] at hx
  cases pre
  · simp only [accAddr, Bool.false_eq_true, ite_false] at hm
    unfold strIdxRest
    rw [bind_run, slice0_run, Outcome.ok_bind', bind_run, hx, Outcome.ok_bind', bind_run]
    apply Outcome.Bad_bind_left
    cases w
    · exact mem_write_bad σ h 4 (by decide) _ a ha hp _ hm
    · exact mem_write_bad σ h 8 (by decide) _ a ha hp _ hm
  · simp only [accAddr, ite_true] at hm
    unfold strIdxRest
    rw [bind_run, addressAdd_run σ h ⟨64, b⟩ _ a rfl ha.el, Outcome.ok_bind', bind_run, slice0_run,
      Outcome.ok_bind', bind_run, hx, Outcome.ok_bind', bind_run]
    apply Outcome.Bad_bind_left
    simp only [BitVec.setWidth_eq]
    cases w
    · exact mem_write_bad σ h 4 (by decide) _ a ha hp _ hm
    · exact mem_write_bad σ h 8 (by decide) _ a ha hp _ hm

/-! ## Kraken's side -/

/-- The written-back base value Kraken computes. -/
def knew [Kraken.Labels] (s : MachineData) (base : RegOrSp .W64) (c : ConstExpr) (p : Std.Rco Int64) :
    BitVec 64 :=
  BitVec.ofInt 64 ((s.regs.getRegOrSp base).signed + (c.interp! p).toInt)

/-- Kraken's access address: the new base when pre-indexed, the old one when post-indexed. -/
def kaddrIdx [Kraken.Labels] (s : MachineData) (base : RegOrSp .W64) (c : ConstExpr) (p : Std.Rco Int64)
    (ix : Index) : BitVec 64 :=
  match ix with
  | .Pre => knew s base c p
  | .Post => s.regs.getRegOrSp base

theorem kraken_ldr_idx [Kraken.Labels] (w : RegWidth) (dst : RegOrZr w) (base : RegOrSp .W64) (c : ConstExpr)
    (ix : Index) (s : MachineData) (p : Std.Rco Int64) (post : MachineState → Prop) :
    (KrakenASL.Kraken.run ⟨w, .LDR dst (.addr ⟨base, .imm ⟨c, some ix⟩⟩)⟩ s p).All post ↔
      StackFine s base ∧ ∃ bs, Mem.loadBytes s.dmem (kaddrIdx s base c p ix) w.bytes = some bs ∧
        post ⟨{ s with regs := (Reg64s.setRegOrZr (s.regs.setRegOrSp base (knew s base c p)) dst
          (BitVec.ofNat w.bits (Nat.ofBytes bs))) }, p.upper⟩ := by
  obtain ⟨b, _⟩ := base
  cases b with
  | SP =>
    cases ix <;>
    · simp only [KrakenASL.Kraken.run, Instr.interp, Operation.interp, AddrOrLit.interpLoad,
        AddrExpr.interpLoad, AddrExpr.checkSPAlignment, AddrExpr.eval, MachineData.load_eq,
        MachineData.setRegOrZr, StackFine, RegOrSp.base, exec_all, kaddrIdx, knew, BitVec.signed, BitVec.ofInt_toInt]
      rw [show (RegOrSp.SP : RegOrSp .W64) = RegOrSp.low .SP .W64 from rfl, getSP, sp_bne]
      by_cases ha : s.regs.SP.toBitVec.toNat % 16 = 0
      · simp only [ha, decide_true, Bool.not_true, Bool.false_eq_true, ite_false, true_implies, true_and]
        rw [Kraken.Effects.All_require_read_access]
        split
        · rename_i i heq
          simp only [_root_.Mem.loadInt] at heq
          obtain ⟨bs, hbs, rfl⟩ := Option.map_eq_some_iff.mp heq
          simp only [Kraken.Effects.All]
          constructor
          · intro hp; exact ⟨bs, hbs, by simpa [Int.ofBytes_eq] using hp⟩
          · rintro ⟨bs', hbs', hp⟩
            rw [hbs] at hbs'; cases hbs'
            simpa [Int.ofBytes_eq] using hp
        · rename_i heq
          simp only [_root_.Mem.loadInt] at heq
          simp only [Kraken.Effects.All, false_iff, not_exists, not_and]
          intro bs hbs; simp [hbs] at heq
      · simp only [UInt64.toNat_toBitVec] at ha
        simp [ha, Kraken.Effects.All]
  | reg x =>
    cases ix <;>
    · simp only [KrakenASL.Kraken.run, Instr.interp, Operation.interp, AddrOrLit.interpLoad,
        AddrExpr.interpLoad, AddrExpr.checkSPAlignment, AddrExpr.eval, MachineData.load_eq,
        MachineData.setRegOrZr, StackFine, RegOrSp.base, exec_all, kaddrIdx, knew, BitVec.signed, BitVec.ofInt_toInt, reduceCtorEq,
        false_implies, true_and]
      rw [Kraken.Effects.All_require_read_access]
      split
      · rename_i i heq
        simp only [_root_.Mem.loadInt] at heq
        obtain ⟨bs, hbs, rfl⟩ := Option.map_eq_some_iff.mp heq
        simp only [Kraken.Effects.All]
        constructor
        · intro hp; exact ⟨bs, hbs, by simpa [Int.ofBytes_eq] using hp⟩
        · rintro ⟨bs', hbs', hp⟩
          rw [hbs] at hbs'; cases hbs'
          simpa [Int.ofBytes_eq] using hp
      · rename_i heq
        simp only [_root_.Mem.loadInt] at heq
        simp only [Kraken.Effects.All, false_iff, not_exists, not_and]
        intro bs hbs; simp [hbs] at heq

theorem kraken_str_idx [Kraken.Labels] (w : RegWidth) (src : RegOrZr w) (base : RegOrSp .W64) (c : ConstExpr)
    (ix : Index) (s : MachineData) (p : Std.Rco Int64) (post : MachineState → Prop) :
    (KrakenASL.Kraken.run ⟨w, .STR src ⟨base, .imm ⟨c, some ix⟩⟩⟩ s p).All post ↔
      StackFine s base ∧ (∃ bs, Mem.loadBytes s.dmem (kaddrIdx s base c p ix) w.bytes = some bs) ∧
        post ⟨{ s with regs := (s.regs.setRegOrSp base (knew s base c p)), dmem := (Mem.storeInt s.dmem
          (kaddrIdx s base c p ix) w.bytes (s.regs.getRegOrZr src).toInt) },
          p.upper⟩ := by
  obtain ⟨b, _⟩ := base
  cases b with
  | SP =>
    cases ix <;>
    · simp only [KrakenASL.Kraken.run, Instr.interp, Operation.interp,
        AddrExpr.interpStore, AddrExpr.checkSPAlignment, AddrExpr.eval, MachineData.store_eq,
        StackFine, RegOrSp.base, exec_all, kaddrIdx, knew, BitVec.signed, BitVec.ofInt_toInt]
      rw [show (RegOrSp.SP : RegOrSp .W64) = RegOrSp.low .SP .W64 from rfl, getSP, sp_bne]
      by_cases ha : s.regs.SP.toBitVec.toNat % 16 = 0
      · simp only [ha, decide_true, Bool.not_true, Bool.false_eq_true, ite_false, true_implies, true_and]
        rw [Kraken.Effects.All_require_write_access]
        split
        · rename_i i heq
          simp only [_root_.Mem.loadInt, Option.map_eq_some_iff] at heq
          obtain ⟨bs, hbs, -⟩ := heq
          simp only [Kraken.Effects.All]
          exact ⟨fun hp => ⟨⟨bs, hbs⟩, hp⟩, fun h => h.2⟩
        · rename_i heq
          simp only [_root_.Mem.loadInt, Option.map_eq_none_iff] at heq
          simp [heq, Kraken.Effects.All]
      · simp only [UInt64.toNat_toBitVec] at ha
        simp [ha, Kraken.Effects.All]
  | reg x =>
    cases ix <;>
    · simp only [KrakenASL.Kraken.run, Instr.interp, Operation.interp,
        AddrExpr.interpStore, AddrExpr.checkSPAlignment, AddrExpr.eval, MachineData.store_eq,
        StackFine, RegOrSp.base, exec_all, kaddrIdx, knew, BitVec.signed, BitVec.ofInt_toInt,
        reduceCtorEq, false_implies, true_and]
      rw [Kraken.Effects.All_require_write_access]
      split
      · rename_i i heq
        simp only [_root_.Mem.loadInt, Option.map_eq_some_iff] at heq
        obtain ⟨bs, hbs, -⟩ := heq
        simp only [Kraken.Effects.All]
        exact ⟨fun hp => ⟨⟨bs, hbs⟩, hp⟩, fun h => h.2⟩
      · rename_i heq
        simp only [_root_.Mem.loadInt, Option.map_eq_none_iff] at heq
        simp [heq, Kraken.Effects.All]

/-! ## Relating the states -/

theorem sext_eq (off : Int64) (hf : simm9Fits off = true) :
    (BitVec.ofInt 9 off.toInt).signExtend 64 = BitVec.ofInt 64 off.toInt := by
  simp only [simm9Fits, decide_eq_true_eq] at hf
  apply BitVec.eq_of_toInt_eq
  rw [BitVec.toInt_signExtend_of_le (by omega), BitVec.toInt_ofInt, BitVec.toInt_ofInt]
  simp only [Int.bmod]
  split <;> split <;> omega

theorem knew_eq [Kraken.Labels] (s : MachineData) (pc : Int64) (σ : St) (hrel : Rel ⟨s, pc⟩ σ)
    (base : RegOrSp .W64) (c : ConstExpr) (p : Std.Rco Int64) (hf : simm9Fits (c.interp! p) = true) :
    baseVal σ (regField base).toNat + (BitVec.ofInt 9 (c.interp! p).toInt).signExtend 64 =
      knew s base c p := by
  rw [baseVal_eq s pc σ hrel, sext_eq _ hf, knew, BitVec.ofInt_add, BitVec.signed, BitVec.ofInt_toInt]

/-- Whether an index mode is pre-indexed. -/
def isPre : Index → Bool
  | .Pre => true
  | .Post => false

theorem accAddr_eq [Kraken.Labels] (s : MachineData) (pc : Int64) (σ : St) (hrel : Rel ⟨s, pc⟩ σ)
    (base : RegOrSp .W64) (c : ConstExpr) (p : Std.Rco Int64) (hf : simm9Fits (c.interp! p) = true)
    (ix : Index) :
    accAddr (isPre ix) (baseVal σ (regField base).toNat) (BitVec.ofInt 9 (c.interp! p).toInt) =
      kaddrIdx s base c p ix := by
  cases ix
  · simp only [accAddr, isPre, ite_true, kaddrIdx]; exact knew_eq s pc σ hrel base c p hf
  · simp only [accAddr, isPre, Bool.false_eq_true, ite_false, kaddrIdx]; exact baseVal_eq s pc σ hrel base

theorem rel_wb (s : MachineData) (pc : Int64) (σ : St) (hrel : Rel ⟨s, pc⟩ σ) (base : RegOrSp .W64)
    (v : BitVec 64) :
    Rel ⟨{ s with regs := s.regs.setRegOrSp base v }, pc⟩ (wbSt σ (regField base).toNat v) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hrel.memLow⟩
  · intro r
    simp only [wbSt, setRegOrSp_getXReg]
    by_cases h31 : (regField base).toNat = 31
    · have hb := (regField_eq_31_iff base).mp h31
      simp only [h31, ite_true, hb, reduceCtorEq, ite_false]
      exact hrel.gpr r
    · simp only [h31, ite_false, AddImm.St.setX']
      by_cases hd : base.base = .reg r
      · simp [hd, regField_eq_num base r hd, bits64]
      · have : ((r.num : Nat) : Int) ≠ ((regField base).toNat : Int) := by
          intro h
          cases hb : base.base with
          | reg y =>
            have := regField_eq_num base y hb
            apply hd; rw [hb]; congr; exact XReg.num_inj.mp (by omega)
          | SP => exact h31 ((regField_eq_31_iff _).mpr hb)
        simp [hd, this, hrel.gpr r]
  · simp only [wbSt, setRegOrSp_SP]
    by_cases h31 : (regField base).toNat = 31
    · have hb := (regField_eq_31_iff base).mp h31
      simp [h31, hb, bits64]
    · have hb : base.base ≠ .SP := fun h => h31 ((regField_eq_31_iff base).mpr h)
      simp [h31, hb, AddImm.St.setX', hrel.sp]
  · simp only [wbSt]; split <;> exact hrel.n
  · simp only [wbSt]; split <;> exact hrel.z
  · simp only [wbSt]; split <;> exact hrel.c
  · simp only [wbSt]; split <;> exact hrel.v
  · simp only [wbSt]; split <;> exact hrel.pc
  · simp only [wbSt]; split <;> exact hrel.mem

theorem wb_wr_comm (σ : St) (n t : Nat) (h : NoOverlap n t) (nb v : BitVec 64) :
    wbSt (MovWide.wr σ t v) n nb = MovWide.wr (wbSt σ n nb) t v := by
  unfold wbSt MovWide.wr AddImm.St.setX'
  by_cases hn : n = 31 <;> by_cases ht : t = 31 <;> simp only [hn, ht, ite_true, ite_false]
  have hnt : n ≠ t := by rcases h with h | h <;> omega
  congr 1
  funext j
  by_cases h1 : j = n <;> by_cases h2 : j = t <;> simp [h1, h2] <;> omega

theorem wb_inv (σ : St) (h : Inv σ) (n : Nat) (v : BitVec 64) :
    Inv (wbSt σ n v) ∧ (wbSt σ n v).fixed = σ.fixed ∧ (wbSt σ n v).frame = σ.frame := by
  unfold wbSt; split <;> exact ⟨h.of_fixed rfl, rfl, rfl⟩

/-! ## The classes' runs -/

theorem ldr_idx_cls (σ : St) (h : Inv σ) (w : RegWidth) (pre : Bool) (imm9 : BitVec 9)
    (base : RegOrSp .W64) (dst : RegOrZr w) (cls : Cls) (word : Bits)
    (heq : (Cls.run cls word).run σ =
      ((«CreateAccDescGPR-1» MemOp.MemOp_LOAD false false true ((zrField dst).toNat : Int)).run σ).bind
        fun q => (withBase (regField base).toNat
          (ldrIdxRest w pre imm9 (regField base).toNat (zrField dst).toNat q.1)).run q.2)
    (hsp : σ._SP_EL0.w = 64) (hR : ∀ r : XReg, (σ._R r.num).w = 64)
    (hal : (regField base).toNat = 31 → (baseVal σ 31).toNat % 16 = 0 ∨ ¬ StackAlignChecked σ)
    (bs : List UInt8)
    (hl : σ.mem.loadBytes (accAddr pre (baseVal σ (regField base).toNat) imm9) w.bytes = some bs)
    (hlow : MemLow σ.mem) :
    ((Cls.run cls word).run σ).All
      (fun q => q.2 = wbSt (MovWide.wr σ (zrField dst).toNat ((BitVec.ofNat w.bits (Nat.ofBytes bs)).setWidth 64))
        (regField base).toNat (baseVal σ (regField base).toNat + imm9.signExtend 64)) (fun _ => False) := by
  rw [heq]
  refine (Outcome.All_bind' _ _ _ _).mpr ?_
  refine createAcc1_all σ h _ _ _ _ _ (fun a ha hp => ?_)
  unfold withBase
  rw [base_run' _ h base hsp hR hal,
    ldrIdx_run σ h w pre imm9 _ (by exact (regField base).isLt) dst a ha hp _ bs hl hlow]
  exact rfl

theorem ldr_idx_bad (σ : St) (h : Inv σ) (w : RegWidth) (pre : Bool) (imm9 : BitVec 9)
    (base : RegOrSp .W64) (dst : RegOrZr w) (cls : Cls) (word : Bits)
    (heq : (Cls.run cls word).run σ =
      ((«CreateAccDescGPR-1» MemOp.MemOp_LOAD false false true ((zrField dst).toNat : Int)).run σ).bind
        fun q => (withBase (regField base).toNat
          (ldrIdxRest w pre imm9 (regField base).toNat (zrField dst).toNat q.1)).run q.2)
    (hsp : σ._SP_EL0.w = 64) (hR : ∀ r : XReg, (σ._R r.num).w = 64)
    (hal : (regField base).toNat = 31 → (baseVal σ 31).toNat % 16 = 0)
    (hm : Asl.Mem.mapped σ.mem (accAddr pre (baseVal σ (regField base).toNat) imm9) w.bytes = false) :
    ((Cls.run cls word).run σ).Bad := by
  rw [heq]
  apply Outcome.Bad_bind_right
  apply createAcc1_ex _ h
  intro a ha hp
  unfold withBase
  rw [base_run _ h base hsp hR hal]
  exact ldrIdxRest_bad _ h w pre imm9 _ _ a ha hp _ hm

theorem idx_sp_bad (σ : St) (h : Inv σ) (memop : MemOp) (t : Int) (cls : Cls) (word : Bits)
    (k : AccessDescriptor → Bits → Spec.M Unit)
    (heq : (Cls.run cls word).run σ =
      ((«CreateAccDescGPR-1» memop false false true t).run σ).bind
        fun q => (if ((31 : Nat) : Int) = 31 then CheckSPAlignment >>= fun _ => SP 64 >>= k q.1
          else X 64 ((31 : Nat) : Int) >>= k q.1).run q.2)
    (sp : BitVec 64) (hsp : σ._SP_EL0 = ⟨64, sp⟩) (hc : StackAlignChecked σ) (ha : sp.toNat % 16 ≠ 0) :
    ((Cls.run cls word).run σ).Bad := by
  rw [heq]
  apply Outcome.Bad_bind_right
  apply createAcc1_ex _ h
  intro a _ _
  exact base_sp_bad _ h _ hsp hc ha _

theorem str_idx_cls (σ : St) (h : Inv σ) (w : RegWidth) (pre : Bool) (imm9 : BitVec 9)
    (base : RegOrSp .W64) (src : RegOrZr w) (cls : Cls) (word : Bits)
    (heq : (Cls.run cls word).run σ =
      ((«CreateAccDescGPR-1» MemOp.MemOp_STORE false false true ((zrField src).toNat : Int)).run σ).bind
        fun q => (withBase (regField base).toNat
          (strIdxRest w pre imm9 (regField base).toNat (zrField src).toNat q.1)).run q.2)
    (hsp : σ._SP_EL0.w = 64) (hR : ∀ r : XReg, (σ._R r.num).w = 64)
    (hal : (regField base).toNat = 31 → (baseVal σ 31).toNat % 16 = 0 ∨ ¬ StackAlignChecked σ)
    (hm : Asl.Mem.mapped σ.mem (accAddr pre (baseVal σ (regField base).toNat) imm9) w.bytes = true)
    (hlow : MemLow σ.mem) :
    ((Cls.run cls word).run σ).All
      (fun q => q.2 = wbSt (stored σ (accAddr pre (baseVal σ (regField base).toNat) imm9)
        (Nat.toBytes w.bytes (xval σ (zrField src).toNat w.bits).toNat))
        (regField base).toNat (baseVal σ (regField base).toNat + imm9.signExtend 64)) (fun _ => False) := by
  rw [heq]
  refine (Outcome.All_bind' _ _ _ _).mpr ?_
  refine createAcc1_all σ h _ _ _ _ _ (fun a ha hp => ?_)
  unfold withBase
  rw [base_run' _ h base hsp hR hal,
    strIdx_run σ h w pre imm9 _ (by exact (regField base).isLt) src a ha hp _ hR hm hlow]
  exact rfl

theorem str_idx_bad (σ : St) (h : Inv σ) (w : RegWidth) (pre : Bool) (imm9 : BitVec 9)
    (base : RegOrSp .W64) (src : RegOrZr w) (cls : Cls) (word : Bits)
    (heq : (Cls.run cls word).run σ =
      ((«CreateAccDescGPR-1» MemOp.MemOp_STORE false false true ((zrField src).toNat : Int)).run σ).bind
        fun q => (withBase (regField base).toNat
          (strIdxRest w pre imm9 (regField base).toNat (zrField src).toNat q.1)).run q.2)
    (hsp : σ._SP_EL0.w = 64) (hR : ∀ r : XReg, (σ._R r.num).w = 64)
    (hal : (regField base).toNat = 31 → (baseVal σ 31).toNat % 16 = 0)
    (hm : Asl.Mem.mapped σ.mem (accAddr pre (baseVal σ (regField base).toNat) imm9) w.bytes = false) :
    ((Cls.run cls word).run σ).Bad := by
  rw [heq]
  apply Outcome.Bad_bind_right
  apply createAcc1_ex _ h
  intro a ha hp
  unfold withBase
  rw [base_run _ h base hsp hR hal]
  exact strIdxRest_bad _ h w pre imm9 _ src a ha hp _ hR hm

/-! ## Agreement -/

theorem matches_idx (w : RegWidth) (opc : BitVec 2) (imm9 : BitVec 9) (pre : BitVec 1) (rn rt : BitVec 5)
    (cls : Cls)
    (hc : cls = .instr_ldr_imm_gen_iclass_pre_index ∧ opc = 1 ∧ pre = 1 ∨
      cls = .instr_ldr_imm_gen_iclass_post_index ∧ opc = 1 ∧ pre = 0 ∨
      cls = .instr_str_imm_gen_iclass_pre_index ∧ opc = 0 ∧ pre = 1 ∨
      cls = .instr_str_imm_gen_iclass_post_index ∧ opc = 0 ∧ pre = 0) :
    cls.encodings.any (·.matches (ldStIdxWord (w : MemWidth).sizeField opc imm9 pre rn rt)) = true := by
  rcases hc with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> cases w <;>
    simp only [Cls.encodings, List.any_cons, List.any_nil, Encoding.matches, List.all_nil, Bool.and_true, Bool.or_false, Bool.or_eq_true,
      beq_iff_eq, MemWidth.sizeField] <;>
    first
    | (left; ext i hi; simp only [ldStIdxWord, BitVec.getElem_and, BitVec.getElem_append]
       rcases i with _|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|i <;> first | omega | simp
       done)
    | (right; ext i hi; simp only [ldStIdxWord, BitVec.getElem_and, BitVec.getElem_append]
       rcases i with _|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|i <;> first | omega | simp
       done)

theorem ldr_idx_core [Kraken.Labels] (w : RegWidth) (dst : RegOrZr w) (base : RegOrSp .W64) (c : ConstExpr)
    (ix : Index) (p : Std.Rco Int64) (cls : Cls) (word : BitVec 32)
    (hne : NoOverlap (regField base).toNat (zrField dst).toNat) (hf : simm9Fits (c.interp! p) = true)
    (hmatch : cls.encodings.any (·.matches word) = true)
    (heq : ∀ σ, Inv σ → (Cls.run cls ⟨32, word⟩).run σ =
      ((«CreateAccDescGPR-1» MemOp.MemOp_LOAD false false true ((zrField dst).toNat : Int)).run σ).bind
        fun q => (withBase (regField base).toNat
          (ldrIdxRest w (isPre ix) (BitVec.ofInt 9 (c.interp! p).toInt) (regField base).toNat (zrField dst).toNat q.1)).run q.2) :
    SoundForAnyPC ⟨w, .LDR dst (.addr ⟨base, .imm ⟨c, some ix⟩⟩)⟩ ⟨cls, word⟩ p ∧
      CompleteForAnyPC ⟨w, .LDR dst (.addr ⟨base, .imm ⟨c, some ix⟩⟩)⟩ ⟨cls, word⟩ p := by
  have setup : ∀ s σ, Setting s p σ →
      Inv { σ with krakenBranched := false } ∧ Rel ⟨s, p.lower⟩ { σ with krakenBranched := false } ∧
      ({ σ with krakenBranched := false } : St)._SP_EL0.w = 64 ∧
      (∀ r : XReg, (({ σ with krakenBranched := false } : St)._R r.num).w = 64) ∧
      accAddr (isPre ix) (baseVal { σ with krakenBranched := false } (regField base).toNat) (BitVec.ofInt 9 (c.interp! p).toInt) =
        kaddrIdx s base c p ix ∧
      baseVal { σ with krakenBranched := false } (regField base).toNat + (BitVec.ofInt 9 (c.interp! p).toInt).signExtend 64 =
        knew s base c p := by
    intro s σ hs
    have hrel0 := Branch.rel_kb s _ σ hs.rel
    exact ⟨hs.inv.of_fixed rfl, hrel0, by rw [hrel0.sp]; rfl, fun r => by rw [hrel0.gpr r]; rfl,
      accAddr_eq s _ _ hrel0 base c p hf ix, knew_eq s _ _ hrel0 base c p hf⟩
  have hfin : ∀ s (σ : St) (bs : List UInt8),
      baseVal { σ with krakenBranched := false } (regField base).toNat + (BitVec.ofInt 9 (c.interp! p).toInt).signExtend 64 =
        knew s base c p →
      { wbSt (MovWide.wr { σ with krakenBranched := false } (zrField dst).toNat
          ((BitVec.ofNat w.bits (Nat.ofBytes bs)).setWidth 64)) (regField base).toNat
          (baseVal { σ with krakenBranched := false } (regField base).toNat + (BitVec.ofInt 9 (c.interp! p).toInt).signExtend 64) with
        «_PC» := (wbSt (MovWide.wr { σ with krakenBranched := false } (zrField dst).toNat
          ((BitVec.ofNat w.bits (Nat.ofBytes bs)).setWidth 64)) (regField base).toNat
          (baseVal { σ with krakenBranched := false } (regField base).toNat +
            (BitVec.ofInt 9 (c.interp! p).toInt).signExtend 64))._PC.add (Bits.lit 64 4) } =
        MovWide.movPost (wbSt σ (regField base).toNat (knew s base c p)) (zrField dst).toNat
          ((BitVec.ofNat w.bits (Nat.ofBytes bs)).setWidth 64) := by
    intro s σ bs hnb
    rw [hnb, wb_wr_comm _ _ _ hne]
    unfold MovWide.movPost MovWide.wr wbSt AddImm.St.setX'
    split <;> split <;> rfl
  have hkb : ∀ (σ : St) (v nb : BitVec 64),
      (wbSt (MovWide.wr { σ with krakenBranched := false } (zrField dst).toNat v)
        (regField base).toNat nb).krakenBranched = false := by
    intro σ v nb
    unfold wbSt MovWide.wr AddImm.St.setX'
    split <;> split <;> rfl
  have hpost : ∀ s σ (bs : List UInt8), Setting s p σ →
      Inv (MovWide.movPost (wbSt σ (regField base).toNat (knew s base c p)) (zrField dst).toNat
          ((BitVec.ofNat w.bits (Nat.ofBytes bs)).setWidth 64)) ∧
      (MovWide.movPost (wbSt σ (regField base).toNat (knew s base c p)) (zrField dst).toNat
          ((BitVec.ofNat w.bits (Nat.ofBytes bs)).setWidth 64)).fixed = σ.fixed ∧
      (MovWide.movPost (wbSt σ (regField base).toNat (knew s base c p)) (zrField dst).toNat
          ((BitVec.ofNat w.bits (Nat.ofBytes bs)).setWidth 64)).frame = σ.frame ∧
      Rel ⟨{ s with regs := (Reg64s.setRegOrZr (s.regs.setRegOrSp base (knew s base c p)) dst
          (BitVec.ofNat w.bits (Nat.ofBytes bs))) }, p.upper⟩
        (MovWide.movPost (wbSt σ (regField base).toNat (knew s base c p)) (zrField dst).toNat
          ((BitVec.ofNat w.bits (Nat.ofBytes bs)).setWidth 64)) := by
    intro s σ bs hs
    have hw := wb_inv σ hs.inv (regField base).toNat (knew s base c p)
    have hm := MovWide.inv_post _ (zrField dst).toNat ((BitVec.ofNat w.bits (Nat.ofBytes bs)).setWidth 64) hw.1
    exact ⟨hm.1, hm.2.1.trans hw.2.1, hm.2.2.trans hw.2.2, MovWide.rel_post _ p.lower p.upper _
      (rel_wb s p.lower σ hs.rel base (knew s base c p)) dst _ (by rw [hs.len]; simp)⟩
  refine ⟨fun s σ post hs hk => ?_, fun s σ post hs harm => ?_⟩
  · rw [kraken_ldr_idx] at hk
    obtain ⟨hst, bs, hbs, hpk⟩ := hk
    obtain ⟨hi0, hrel0, hsp0, hR0, hacc, hnb⟩ := setup s σ hs
    have hl : ({ σ with krakenBranched := false } : St).mem.loadBytes
        (accAddr (isPre ix) (baseVal { σ with krakenBranched := false } (regField base).toNat) (BitVec.ofInt 9 (c.interp! p).toInt))
        w.bytes = some bs := by
      rw [hacc, hrel0.mem]; exact hbs
    have harm := arm_all ⟨cls, word⟩ σ _ _ hmatch (hkb σ _ _) (hfin s σ bs hnb)
      (ldr_idx_cls _ hi0 w (isPre ix) _ base dst cls _ (heq _ hi0) hsp0 hR0
        (fun h => .inl (hal_of s _ _ hrel0 base hst h)) bs hl hrel0.memLowσ)
    refine Outcome.All_mono _ (fun q hq => ?_) (fun _ h => h) harm
    obtain ⟨_, σ'⟩ := q
    simp only at hq
    subst hq
    obtain ⟨h1, h2, h2', h3⟩ := hpost s σ bs hs
    exact ⟨h1, h2, h2', _, h3, hpk⟩
  · rw [kraken_ldr_idx]
    obtain ⟨hi0, hrel0, hsp0, hR0, hacc, hnb⟩ := setup s σ hs.toSetting
    have hst : StackFine s base := by
      refine stackFine_of s σ base (fun hb => hs.pre (by simp [Instr.spBase, Instr.spBase.isSP, hb]))
        (fun hc hb ha => ?_)
      obtain ⟨r, _⟩ := base
      cases hb
      exact Outcome.not_All_of_Bad _ (arm_bad _ σ hmatch (idx_sp_bad _ hi0 _ _ cls _ _ (heq _ hi0) _
        (by rw [hrel0.sp]; rfl) (StackAlignChecked.krakenBranched false hc) ha)) harm
    have hal := hal_of s _ _ hrel0 base hst
    obtain ⟨bs, hbs⟩ : ∃ bs, Mem.loadBytes s.dmem (kaddrIdx s base c p ix) w.bytes = some bs := by
      cases hmap : Asl.Mem.mapped ({ σ with krakenBranched := false } : St).mem
          (accAddr (isPre ix) (baseVal { σ with krakenBranched := false } (regField base).toNat) (BitVec.ofInt 9 (c.interp! p).toInt))
          w.bytes
      · exact absurd harm fun harm => Outcome.not_All_of_Bad _ (arm_bad _ σ hmatch
          (ldr_idx_bad _ hi0 w _ _ base dst cls _ (heq _ hi0) hsp0 hR0 hal hmap)) harm
      · obtain ⟨bs, hb⟩ := loadBytes_of_mapped hmap
        rw [hacc, hrel0.mem] at hb
        exact ⟨bs, hb⟩
    refine ⟨hst, bs, hbs, ?_⟩
    have hl : ({ σ with krakenBranched := false } : St).mem.loadBytes
        (accAddr (isPre ix) (baseVal { σ with krakenBranched := false } (regField base).toNat) (BitVec.ofInt 9 (c.interp! p).toInt))
        w.bytes = some bs := by
      rw [hacc, hrel0.mem]; exact hbs
    have hall := arm_all ⟨cls, word⟩ σ _ _ hmatch (hkb σ _ _) (hfin s σ bs hnb)
      (ldr_idx_cls _ hi0 w (isPre ix) _ base dst cls _ (heq _ hi0) hsp0 hR0 (fun h => .inl (hal h)) bs hl
        hrel0.memLowσ)
    obtain ⟨q, hq, hq'⟩ := Outcome.exists_of_All_All _ hall harm
    obtain ⟨_, σ'⟩ := q
    simp only at hq'
    subst hq'
    exact hq _ (hpost s σ bs hs.toSetting).2.2.2

theorem str_idx_core [Kraken.Labels] (w : RegWidth) (src : RegOrZr w) (base : RegOrSp .W64) (c : ConstExpr)
    (ix : Index) (p : Std.Rco Int64) (cls : Cls) (word : BitVec 32) (hf : simm9Fits (c.interp! p) = true)
    (hmatch : cls.encodings.any (·.matches word) = true)
    (heq : ∀ σ, Inv σ → (Cls.run cls ⟨32, word⟩).run σ =
      ((«CreateAccDescGPR-1» MemOp.MemOp_STORE false false true ((zrField src).toNat : Int)).run σ).bind
        fun q => (withBase (regField base).toNat
          (strIdxRest w (isPre ix) (BitVec.ofInt 9 (c.interp! p).toInt) (regField base).toNat (zrField src).toNat q.1)).run q.2) :
    SoundForAnyPC ⟨w, .STR src ⟨base, .imm ⟨c, some ix⟩⟩⟩ ⟨cls, word⟩ p ∧
      CompleteForAnyPC ⟨w, .STR src ⟨base, .imm ⟨c, some ix⟩⟩⟩ ⟨cls, word⟩ p := by
  have setup : ∀ s σ, Setting s p σ →
      Inv { σ with krakenBranched := false } ∧ Rel ⟨s, p.lower⟩ { σ with krakenBranched := false } ∧
      ({ σ with krakenBranched := false } : St)._SP_EL0.w = 64 ∧
      (∀ r : XReg, (({ σ with krakenBranched := false } : St)._R r.num).w = 64) ∧
      accAddr (isPre ix) (baseVal { σ with krakenBranched := false } (regField base).toNat) (BitVec.ofInt 9 (c.interp! p).toInt) =
        kaddrIdx s base c p ix ∧
      baseVal { σ with krakenBranched := false } (regField base).toNat + (BitVec.ofInt 9 (c.interp! p).toInt).signExtend 64 =
        knew s base c p := by
    intro s σ hs
    have hrel0 := Branch.rel_kb s _ σ hs.rel
    exact ⟨hs.inv.of_fixed rfl, hrel0, by rw [hrel0.sp]; rfl, fun r => by rw [hrel0.gpr r]; rfl,
      accAddr_eq s _ _ hrel0 base c p hf ix, knew_eq s _ _ hrel0 base c p hf⟩
  have hcls : ∀ s σ, Setting s p σ → StackFine s base →
      Asl.Mem.mapped s.dmem (kaddrIdx s base c p ix) w.bytes = true →
      (Arm.run ⟨cls, word⟩ σ).All
        (fun q => q.2 = wbSt (strPost σ (kaddrIdx s base c p ix) (Nat.toBytes w.bytes (xval σ (zrField src).toNat w.bits).toNat))
          (regField base).toNat (knew s base c p)) (fun _ => False) := by
    intro s σ hs hst hmap
    obtain ⟨hi0, hrel0, hsp0, hR0, hacc, hnb⟩ := setup s σ hs
    have hm : Asl.Mem.mapped ({ σ with krakenBranched := false } : St).mem
        (accAddr (isPre ix) (baseVal { σ with krakenBranched := false } (regField base).toNat) (BitVec.ofInt 9 (c.interp! p).toInt))
        w.bytes = true := by
      rw [hacc, hrel0.mem]; exact hmap
    have h1 := str_idx_cls _ hi0 w (isPre ix) _ base src cls _ (heq _ hi0) hsp0 hR0
      (fun h => .inl (hal_of s _ _ hrel0 base hst h)) hm hrel0.memLowσ
    rw [hacc, hnb] at h1
    refine arm_all ⟨cls, word⟩ σ _ _ hmatch ?_ ?_ h1
    · unfold wbSt AddImm.St.setX'; split <;> rfl
    · unfold wbSt strPost AddImm.St.setX'; split <;> rfl
  have hpost : ∀ s σ, Setting s p σ →
      Asl.Mem.mapped s.dmem (kaddrIdx s base c p ix) w.bytes = true →
      Inv (wbSt (strPost σ (kaddrIdx s base c p ix) (Nat.toBytes w.bytes (xval σ (zrField src).toNat w.bits).toNat)) (regField base).toNat (knew s base c p)) ∧
      (wbSt (strPost σ (kaddrIdx s base c p ix) (Nat.toBytes w.bytes (xval σ (zrField src).toNat w.bits).toNat)) (regField base).toNat (knew s base c p)).fixed =
        σ.fixed ∧
      (wbSt (strPost σ (kaddrIdx s base c p ix) (Nat.toBytes w.bytes (xval σ (zrField src).toNat w.bits).toNat)) (regField base).toNat (knew s base c p)).frame =
        σ.frame ∧
      Rel ⟨{ s with regs := (s.regs.setRegOrSp base (knew s base c p)), dmem := (Mem.storeInt s.dmem
          (kaddrIdx s base c p ix) w.bytes (s.regs.getRegOrZr src).toInt) }, p.upper⟩
        (wbSt (strPost σ (kaddrIdx s base c p ix) (Nat.toBytes w.bytes (xval σ (zrField src).toNat w.bits).toNat)) (regField base).toNat (knew s base c p)) := by
    intro s σ hs hmk
    have hw := wb_inv (strPost σ (kaddrIdx s base c p ix) (Nat.toBytes w.bytes (xval σ (zrField src).toNat w.bits).toNat)) (hs.inv.of_fixed rfl)
      (regField base).toNat (knew s base c p)
    exact ⟨hw.1, hw.2.1, hw.2.2.trans (strPost_frame ..), rel_wb _ p.upper _
      (rel_str s p.lower p.upper σ hs.rel src _ (by rw [hs.len]; simp) hmk) base (knew s base c p)⟩
  refine ⟨fun s σ post hs hk => ?_, fun s σ post hs harm => ?_⟩
  · rw [kraken_str_idx] at hk
    obtain ⟨hst, ⟨bs, hbs⟩, hpk⟩ := hk
    refine Outcome.All_mono _ (fun q hq => ?_) (fun _ h => h)
      (hcls s σ hs hst (mapped_of_loadBytes hbs))
    obtain ⟨_, σ'⟩ := q
    simp only at hq
    subst hq
    obtain ⟨h1, h2, h2', h3⟩ := hpost s σ hs (mapped_of_loadBytes hbs)
    exact ⟨h1, h2, h2', _, h3, hpk⟩
  · rw [kraken_str_idx]
    obtain ⟨hi0, hrel0, hsp0, hR0, hacc, hnb⟩ := setup s σ hs.toSetting
    have hst : StackFine s base := by
      refine stackFine_of s σ base (fun hb => hs.pre (by simp [Instr.spBase, Instr.spBase.isSP, hb]))
        (fun hc hb ha => ?_)
      obtain ⟨r, _⟩ := base
      cases hb
      exact Outcome.not_All_of_Bad _ (arm_bad _ σ hmatch (idx_sp_bad _ hi0 _ _ cls _ _ (heq _ hi0) _
        (by rw [hrel0.sp]; rfl) (StackAlignChecked.krakenBranched false hc) ha)) harm
    have hal := hal_of s _ _ hrel0 base hst
    have hmap : Asl.Mem.mapped s.dmem (kaddrIdx s base c p ix) w.bytes = true := by
      cases hmap : Asl.Mem.mapped ({ σ with krakenBranched := false } : St).mem
          (accAddr (isPre ix) (baseVal { σ with krakenBranched := false } (regField base).toNat) (BitVec.ofInt 9 (c.interp! p).toInt))
          w.bytes
      · exact absurd harm fun harm => Outcome.not_All_of_Bad _ (arm_bad _ σ hmatch
          (str_idx_bad _ hi0 w _ _ base src cls _ (heq _ hi0) hsp0 hR0 hal hmap)) harm
      · rw [hacc, hrel0.mem] at hmap
        exact hmap
    obtain ⟨bs, hbs⟩ := loadBytes_of_mapped hmap
    refine ⟨hst, ⟨bs, hbs⟩, ?_⟩
    obtain ⟨q, hq, hq'⟩ := Outcome.exists_of_All_All _ (hcls s σ hs.toSetting hst hmap) harm
    obtain ⟨_, σ'⟩ := q
    simp only at hq'
    subst hq'
    exact hq _ (hpost s σ hs.toSetting hmap).2.2.2

theorem noOverlap_of {w} (b : RegOrSp .W64) (r : RegOrZr w) (h : sameReg b r = false) :
    NoOverlap (regField b).toNat (zrField r).toNat := by
  unfold NoOverlap
  rw [regField_toNat, MovWide.zrField_toNat]
  unfold sameReg at h
  cases hb : b.base with
  | SP => exact Or.inl rfl
  | reg x =>
    right
    cases hr : r.base with
    | XZR => have := XReg.num_lt x; simp only; omega
    | reg y =>
      simp only [hb, hr] at h
      simp only
      intro e
      have := XReg.num_inj.mp e
      subst this
      revert h; cases x <;> decide

theorem ldr_idx_matches [Kraken.Labels] (w : RegWidth) (dst : RegOrZr w) (base : RegOrSp .W64) (c : ConstExpr)
    (ix : Index) (p : Std.Rco Int64) (e : Enc) (hne : sameReg base dst = false)
    (he : e ∈ encode ⟨w, .LDR dst (.addr ⟨base, .imm ⟨c, some ix⟩⟩)⟩ (·.interp! p)) :
    SoundForAnyPC ⟨w, .LDR dst (.addr ⟨base, .imm ⟨c, some ix⟩⟩)⟩ e p ∧
      CompleteForAnyPC ⟨w, .LDR dst (.addr ⟨base, .imm ⟨c, some ix⟩⟩)⟩ e p := by
  have hno := noOverlap_of _ _ hne
  have hf : simm9Fits (c.interp! p) = true := by
    cases hf : simm9Fits (c.interp! p) with
    | false => cases ix <;> simp [encode, ldStIdxEnc, hf] at he
    | true => rfl
  cases ix <;> simp only [encode, ldStIdxEnc, hf, ite_true, List.mem_singleton] at he <;> subst he
  · exact ldr_idx_core w dst base c .Pre p _ _ hno hf (matches_idx w 1 _ 1 _ _ _ (.inl ⟨rfl, rfl, rfl⟩))
      (fun σ hσ => ldrPre_eq σ hσ w _ base dst hno)
  · exact ldr_idx_core w dst base c .Post p _ _ hno hf
      (matches_idx w 1 _ 0 _ _ _ (.inr (.inl ⟨rfl, rfl, rfl⟩)))
      (fun σ hσ => ldrPost_eq σ hσ w _ base dst hno)

theorem str_idx_matches [Kraken.Labels] (w : RegWidth) (src : RegOrZr w) (base : RegOrSp .W64) (c : ConstExpr)
    (ix : Index) (p : Std.Rco Int64) (e : Enc) (hne : sameReg base src = false)
    (he : e ∈ encode ⟨w, .STR src ⟨base, .imm ⟨c, some ix⟩⟩⟩ (·.interp! p)) :
    SoundForAnyPC ⟨w, .STR src ⟨base, .imm ⟨c, some ix⟩⟩⟩ e p ∧
      CompleteForAnyPC ⟨w, .STR src ⟨base, .imm ⟨c, some ix⟩⟩⟩ e p := by
  have hno := noOverlap_of _ _ hne
  have hf : simm9Fits (c.interp! p) = true := by
    cases hf : simm9Fits (c.interp! p) with
    | false => cases ix <;> simp [encode, ldStIdxEnc, hf] at he
    | true => rfl
  cases ix <;> simp only [encode, ldStIdxEnc, hf, ite_true, List.mem_singleton] at he <;> subst he
  · exact str_idx_core w src base c .Pre p _ _ hf
      (matches_idx w 0 _ 1 _ _ _ (.inr (.inr (.inl ⟨rfl, rfl, rfl⟩))))
      (fun σ hσ => strPre_eq σ hσ w _ base src hno)
  · exact str_idx_core w src base c .Post p _ _ hf
      (matches_idx w 0 _ 0 _ _ _ (.inr (.inr (.inr ⟨rfl, rfl, rfl⟩))))
      (fun σ hσ => strPost_eq σ hσ w _ base src hno)

/-! ## Unchecked stack alignment (for `completePre_needed`) -/

theorem ldr_idx_unchecked_core [Kraken.Labels] (w : RegWidth) (dst : RegOrZr w) (base : RegOrSp .W64)
    (c : ConstExpr) (ix : Index) (p : Std.Rco Int64) (cls : Cls) (word : BitVec 32)
    (hf : simm9Fits (c.interp! p) = true) (hmatch : cls.encodings.any (·.matches word) = true)
    (heq : ∀ σ, Inv σ → (Cls.run cls ⟨32, word⟩).run σ =
      ((«CreateAccDescGPR-1» MemOp.MemOp_LOAD false false true ((zrField dst).toNat : Int)).run σ).bind
        fun q => (withBase (regField base).toNat
          (ldrIdxRest w (isPre ix) (BitVec.ofInt 9 (c.interp! p).toInt) (regField base).toNat (zrField dst).toNat q.1)).run q.2)
    (s : MachineData) (σ : St) (hs : Setting s p σ) (hn : ¬ StackAlignChecked σ) (bs : List UInt8)
    (hbs : Mem.loadBytes s.dmem (kaddrIdx s base c p ix) w.bytes = some bs) :
    (Arm.run ⟨cls, word⟩ σ).All (fun _ => True) (fun _ => False) := by
  have hrel0 := Branch.rel_kb s _ σ hs.rel
  have hi0 : Inv { σ with krakenBranched := false } := hs.inv.of_fixed rfl
  have hl : ({ σ with krakenBranched := false } : St).mem.loadBytes
      (accAddr (isPre ix) (baseVal { σ with krakenBranched := false } (regField base).toNat)
        (BitVec.ofInt 9 (c.interp! p).toInt)) w.bytes = some bs := by
    rw [accAddr_eq s _ _ hrel0 base c p hf ix, hrel0.mem]; exact hbs
  exact Outcome.All_mono _ (fun _ _ => trivial) (fun _ h => h)
    (arm_all ⟨cls, word⟩ σ _ _ hmatch (by unfold wbSt MovWide.wr AddImm.St.setX'; split <;> split <;> rfl) rfl
      (ldr_idx_cls _ hi0 w (isPre ix) _ base dst cls _ (heq _ hi0) (by rw [hrel0.sp]; rfl)
        (fun r => by rw [hrel0.gpr r]; rfl) (fun _ => .inr (not_checked_kb hn)) bs hl hrel0.memLowσ))

theorem str_idx_unchecked_core [Kraken.Labels] (w : RegWidth) (src : RegOrZr w) (base : RegOrSp .W64)
    (c : ConstExpr) (ix : Index) (p : Std.Rco Int64) (cls : Cls) (word : BitVec 32)
    (hf : simm9Fits (c.interp! p) = true) (hmatch : cls.encodings.any (·.matches word) = true)
    (heq : ∀ σ, Inv σ → (Cls.run cls ⟨32, word⟩).run σ =
      ((«CreateAccDescGPR-1» MemOp.MemOp_STORE false false true ((zrField src).toNat : Int)).run σ).bind
        fun q => (withBase (regField base).toNat
          (strIdxRest w (isPre ix) (BitVec.ofInt 9 (c.interp! p).toInt) (regField base).toNat (zrField src).toNat q.1)).run q.2)
    (s : MachineData) (σ : St) (hs : Setting s p σ) (hn : ¬ StackAlignChecked σ)
    (hmap : Asl.Mem.mapped s.dmem (kaddrIdx s base c p ix) w.bytes = true) :
    (Arm.run ⟨cls, word⟩ σ).All (fun _ => True) (fun _ => False) := by
  have hrel0 := Branch.rel_kb s _ σ hs.rel
  have hi0 : Inv { σ with krakenBranched := false } := hs.inv.of_fixed rfl
  have hm : Asl.Mem.mapped ({ σ with krakenBranched := false } : St).mem
      (accAddr (isPre ix) (baseVal { σ with krakenBranched := false } (regField base).toNat)
        (BitVec.ofInt 9 (c.interp! p).toInt)) w.bytes = true := by
    rw [accAddr_eq s _ _ hrel0 base c p hf ix, hrel0.mem]; exact hmap
  exact Outcome.All_mono _ (fun _ _ => trivial) (fun _ h => h)
    (arm_all ⟨cls, word⟩ σ _ _ hmatch (by unfold wbSt AddImm.St.setX'; split <;> rfl) rfl
      (str_idx_cls _ hi0 w (isPre ix) _ base src cls _ (heq _ hi0) (by rw [hrel0.sp]; rfl)
        (fun r => by rw [hrel0.gpr r]; rfl) (fun _ => .inr (not_checked_kb hn)) hm hrel0.memLowσ))

/-- Where the OS does not check stack alignment, LDR (pre- or post-indexed) has no fault where its
access is mapped, whatever SP is. -/
theorem ldr_idx_unchecked [Kraken.Labels] (w : RegWidth) (dst : RegOrZr w) (base : RegOrSp .W64)
    (c : ConstExpr) (ix : Index) (p : Std.Rco Int64) (e : Enc) (hne : sameReg base dst = false)
    (he : e ∈ encode ⟨w, .LDR dst (.addr ⟨base, .imm ⟨c, some ix⟩⟩)⟩ (·.interp! p))
    (s : MachineData) (σ : St) (hs : Setting s p σ) (hn : ¬ StackAlignChecked σ) (bs : List UInt8)
    (hbs : Mem.loadBytes s.dmem (kaddrIdx s base c p ix) w.bytes = some bs) :
    (Arm.run e σ).All (fun _ => True) (fun _ => False) := by
  have hno := noOverlap_of _ _ hne
  have hf : simm9Fits (c.interp! p) = true := by
    cases hf : simm9Fits (c.interp! p) with
    | false => cases ix <;> simp [encode, ldStIdxEnc, hf] at he
    | true => rfl
  cases ix <;> simp only [encode, ldStIdxEnc, hf, ite_true, List.mem_singleton] at he <;> subst he
  · exact ldr_idx_unchecked_core w dst base c .Pre p _ _ hf (matches_idx w 1 _ 1 _ _ _ (.inl ⟨rfl, rfl, rfl⟩))
      (fun σ hσ => ldrPre_eq σ hσ w _ base dst hno) s σ hs hn bs hbs
  · exact ldr_idx_unchecked_core w dst base c .Post p _ _ hf
      (matches_idx w 1 _ 0 _ _ _ (.inr (.inl ⟨rfl, rfl, rfl⟩)))
      (fun σ hσ => ldrPost_eq σ hσ w _ base dst hno) s σ hs hn bs hbs

/-- Where the OS does not check stack alignment, STR (pre- or post-indexed) has no fault where its
access is mapped, whatever SP is. -/
theorem str_idx_unchecked [Kraken.Labels] (w : RegWidth) (src : RegOrZr w) (base : RegOrSp .W64)
    (c : ConstExpr) (ix : Index) (p : Std.Rco Int64) (e : Enc) (hne : sameReg base src = false)
    (he : e ∈ encode ⟨w, .STR src ⟨base, .imm ⟨c, some ix⟩⟩⟩ (·.interp! p))
    (s : MachineData) (σ : St) (hs : Setting s p σ) (hn : ¬ StackAlignChecked σ)
    (hmap : Asl.Mem.mapped s.dmem (kaddrIdx s base c p ix) w.bytes = true) :
    (Arm.run e σ).All (fun _ => True) (fun _ => False) := by
  have hno := noOverlap_of _ _ hne
  have hf : simm9Fits (c.interp! p) = true := by
    cases hf : simm9Fits (c.interp! p) with
    | false => cases ix <;> simp [encode, ldStIdxEnc, hf] at he
    | true => rfl
  cases ix <;> simp only [encode, ldStIdxEnc, hf, ite_true, List.mem_singleton] at he <;> subst he
  · exact str_idx_unchecked_core w src base c .Pre p _ _ hf
      (matches_idx w 0 _ 1 _ _ _ (.inr (.inr (.inl ⟨rfl, rfl, rfl⟩))))
      (fun σ hσ => strPre_eq σ hσ w _ base src hno) s σ hs hn hmap
  · exact str_idx_unchecked_core w src base c .Post p _ _ hf
      (matches_idx w 0 _ 0 _ _ _ (.inr (.inr (.inr ⟨rfl, rfl, rfl⟩))))
      (fun σ hσ => strPost_eq σ hσ w _ base src hno) s σ hs hn hmap

theorem kraken_ldr_idx_sp_bad [Kraken.Labels] (w : RegWidth) (dst : RegOrZr w) (base : RegOrSp .W64)
    (c : ConstExpr) (ix : Index) (s : MachineData) (p : Std.Rco Int64) (hb : base.base = .SP)
    (ha : s.regs.SP.toBitVec.toNat % 16 ≠ 0) :
    ¬ (KrakenASL.Kraken.run ⟨w, .LDR dst (.addr ⟨base, .imm ⟨c, some ix⟩⟩)⟩ s p).All (fun _ => True) := by
  rw [kraken_ldr_idx]
  exact fun ⟨hst, _⟩ => ha (hst hb)

theorem kraken_str_idx_sp_bad [Kraken.Labels] (w : RegWidth) (src : RegOrZr w) (base : RegOrSp .W64)
    (c : ConstExpr) (ix : Index) (s : MachineData) (p : Std.Rco Int64) (hb : base.base = .SP)
    (ha : s.regs.SP.toBitVec.toNat % 16 ≠ 0) :
    ¬ (KrakenASL.Kraken.run ⟨w, .STR src ⟨base, .imm ⟨c, some ix⟩⟩⟩ s p).All (fun _ => True) := by
  rw [kraken_str_idx]
  exact fun ⟨hst, _⟩ => ha (hst hb)

theorem ldr_idx_needed [Kraken.Labels] (w : RegWidth) (dst : RegOrZr w) (base : RegOrSp .W64)
    (c : ConstExpr) (ix : Index) (p : Std.Rco Int64) (e : Enc) (hb : base.base = .SP)
    (hne : sameReg base dst = false)
    (he : e ∈ encode ⟨w, .LDR dst (.addr ⟨base, .imm ⟨c, some ix⟩⟩)⟩ (·.interp! p)) :
    SpNeeded ⟨w, .LDR dst (.addr ⟨base, .imm ⟨c, some ix⟩⟩)⟩ e p (fun s => kaddrIdx s base c p ix)
      w.bytes := by
  refine ⟨fun s σ hs hn hmap => ?_, fun s ha => kraken_ldr_idx_sp_bad w dst base c ix s p hb ha⟩
  obtain ⟨bs, hbs⟩ := loadBytes_of_mapped hmap
  exact ldr_idx_unchecked w dst base c ix p e hne he s σ hs hn bs hbs

theorem str_idx_needed [Kraken.Labels] (w : RegWidth) (src : RegOrZr w) (base : RegOrSp .W64)
    (c : ConstExpr) (ix : Index) (p : Std.Rco Int64) (e : Enc) (hb : base.base = .SP)
    (hne : sameReg base src = false)
    (he : e ∈ encode ⟨w, .STR src ⟨base, .imm ⟨c, some ix⟩⟩⟩ (·.interp! p)) :
    SpNeeded ⟨w, .STR src ⟨base, .imm ⟨c, some ix⟩⟩⟩ e p (fun s => kaddrIdx s base c p ix) w.bytes :=
  ⟨fun s σ hs hn hmap => str_idx_unchecked w src base c ix p e hne he s σ hs hn hmap,
    fun s ha => kraken_str_idx_sp_bad w src base c ix s p hb ha⟩

/-! ## The excluded overlap: an allowed choice makes the spec raise Undefined Instruction -/

/-- The features of the witness (`Proofs/Headline.lean`): AArch64 at EL0 and EL1 only. -/
def witnessFeat : Feature → Bool := fun f => match f with
  | .FEAT_AA64 | .FEAT_AA64EL0 | .FEAT_AA64EL1 => true
  | _ => false

theorem endOfDecode_undef (σ : St) (hf : σ.oracle_IsFeatureImplemented = witnessFeat)
    (hel : σ.PSTATE.EL = ⟨2, 0⟩) (hn : σ.PSTATE.nRW = ⟨1, 0⟩) (hpc : σ._PC.w = 64) :
    ((EndOfDecode .Decode_UNDEF).run σ).All (fun _ => False) (fun x => IsUndefined x.1) := by
  have hv : σ.PSTATE.EL.v.toNat = 0 := by rw [hel]; rfl
  have hnv : σ.PSTATE.nRW.v.toNat = 0 := by rw [hn]; rfl
  simp [EndOfDecode, IsFeatureImplemented, hf, witnessFeat, Undefined, UsingAArch32, HaveAArch32,
    HaveAArch64, AArch64_Undefined, EL2Enabled, EL2Enabled_with, HaveEL, ExceptionSyndrome, AArch64_TakeException, ThisInstrAddr, Asl.assert,
    Asl.Bits.eq, Asl.Bits.lit, hel, hv, hnv, hpc]
  simp [«Zeros-1», Asl.arbBits, Asl.arbEnum, Outcome.All, IsUndefined, Spec.throwExn]
  simp only [Asl.Int.slice]
  simp [StateT.run_pure]
  intro x y
  split <;> exact ⟨_, rfl, rfl⟩

theorem ldrPre_undef (σ : St) (hf : σ.oracle_IsFeatureImplemented = witnessFeat)
    (hel : σ.PSTATE.EL = ⟨2, 0⟩) (hn : σ.PSTATE.nRW = ⟨1, 0⟩) (hpc : σ._PC.w = 64)
    (hcu : σ.oracle_ConstrainUnpredictable .Unpredictable_WBOVERLAPLD = .Constraint_UNDEF)
    (w : RegWidth) (imm9 : BitVec 9) (base : RegOrSp .W64) (r : RegOrZr w)
    (hov : (regField base).toNat = (zrField r).toNat) (h31 : (regField base).toNat ≠ 31) :
    ((Cls.run .instr_ldr_imm_gen_iclass_pre_index
      ⟨32, ldStIdxWord (w : MemWidth).sizeField 1 imm9 1 (regField base) (zrField r)⟩).run σ).All
        (fun _ => False) (fun x => IsUndefined x.1) := by
  obtain ⟨f1, f2, f3, f4, f5, f6⟩ := fld (w : MemWidth).sizeField 1 imm9 1 (regField base) (zrField r)
  simp only [Cls.run]
  unfold instr_ldr_imm_gen_iclass_pre_index
  simp only [Int.reduceSub, Int.reduceAdd]
  rw [slice_word _ _ _ (by decide), slice_word _ _ _ (by decide), slice_word _ _ _ (by decide),
    slice_word _ _ _ (by decide), slice_word _ _ _ (by decide), slice_word _ _ _ (by decide)]
  simp only [Int.reduceToNat, f1, f2, f3, f4, f5, f6, pure_bind]
  have hu : ∀ x : BitVec 5, ({ w := 5, v := x } : Bits).UInt = (x.toNat : Int) := fun _ => rfl
  have hc : ((((regField base).toNat : Int) == ((zrField r).toNat : Int)) &&
      (((regField base).toNat : Int) != 31)) = true := by
    simp [hov]; omega
  simp only [Bool.true_and, hu, hc, ite_true]
  have hu' := endOfDecode_undef σ hf hel hn hpc
  cases w <;>
  · simp only [MemWidth.sizeField, show ((⟨2, 2⟩ : Bits).UInt) = 2 from rfl,
      show ((⟨2, 3⟩ : Bits).UInt) = 3 from rfl, show (shl 8 2 : M Int) = pure 32 by rfl,
      show (shl 8 3 : M Int) = pure 64 by rfl, pure_bind]
    simp (config := { decide := true }) only [bind_run, SE9, Outcome.ok_bind', getThe_run,
      ConstrainUnpredictable, pure_run, hcu, Asl.assert, Bool.true_or, ite_true, ite_false]
    exact (Outcome.All_bind' _ _ _ _).mpr (Outcome.All_mono _ (fun _ h => h.elim) (fun _ h => h) hu')

theorem ldrPost_undef (σ : St) (hf : σ.oracle_IsFeatureImplemented = witnessFeat)
    (hel : σ.PSTATE.EL = ⟨2, 0⟩) (hn : σ.PSTATE.nRW = ⟨1, 0⟩) (hpc : σ._PC.w = 64)
    (hcu : σ.oracle_ConstrainUnpredictable .Unpredictable_WBOVERLAPLD = .Constraint_UNDEF)
    (w : RegWidth) (imm9 : BitVec 9) (base : RegOrSp .W64) (r : RegOrZr w)
    (hov : (regField base).toNat = (zrField r).toNat) (h31 : (regField base).toNat ≠ 31) :
    ((Cls.run .instr_ldr_imm_gen_iclass_post_index
      ⟨32, ldStIdxWord (w : MemWidth).sizeField 1 imm9 0 (regField base) (zrField r)⟩).run σ).All
        (fun _ => False) (fun x => IsUndefined x.1) := by
  obtain ⟨f1, f2, f3, f4, f5, f6⟩ := fld (w : MemWidth).sizeField 1 imm9 0 (regField base) (zrField r)
  simp only [Cls.run]
  unfold instr_ldr_imm_gen_iclass_post_index
  simp only [Int.reduceSub, Int.reduceAdd]
  rw [slice_word _ _ _ (by decide), slice_word _ _ _ (by decide), slice_word _ _ _ (by decide),
    slice_word _ _ _ (by decide), slice_word _ _ _ (by decide), slice_word _ _ _ (by decide)]
  simp only [Int.reduceToNat, f1, f2, f3, f4, f5, f6, pure_bind]
  have hu : ∀ x : BitVec 5, ({ w := 5, v := x } : Bits).UInt = (x.toNat : Int) := fun _ => rfl
  have hc : ((((regField base).toNat : Int) == ((zrField r).toNat : Int)) &&
      (((regField base).toNat : Int) != 31)) = true := by
    simp [hov]; omega
  simp only [Bool.true_and, hu, hc, ite_true]
  have hu' := endOfDecode_undef σ hf hel hn hpc
  cases w <;>
  · simp only [MemWidth.sizeField, show ((⟨2, 2⟩ : Bits).UInt) = 2 from rfl,
      show ((⟨2, 3⟩ : Bits).UInt) = 3 from rfl, show (shl 8 2 : M Int) = pure 32 by rfl,
      show (shl 8 3 : M Int) = pure 64 by rfl, pure_bind]
    simp (config := { decide := true }) only [bind_run, SE9, Outcome.ok_bind', getThe_run,
      ConstrainUnpredictable, pure_run, hcu, Asl.assert, Bool.true_or, ite_true, ite_false]
    exact (Outcome.All_bind' _ _ _ _).mpr (Outcome.All_mono _ (fun _ h => h.elim) (fun _ h => h) hu')

theorem strPre_undef (σ : St) (hf : σ.oracle_IsFeatureImplemented = witnessFeat)
    (hel : σ.PSTATE.EL = ⟨2, 0⟩) (hn : σ.PSTATE.nRW = ⟨1, 0⟩) (hpc : σ._PC.w = 64)
    (hcu : σ.oracle_ConstrainUnpredictable .Unpredictable_WBOVERLAPST = .Constraint_UNDEF)
    (w : RegWidth) (imm9 : BitVec 9) (base : RegOrSp .W64) (r : RegOrZr w)
    (hov : (regField base).toNat = (zrField r).toNat) (h31 : (regField base).toNat ≠ 31) :
    ((Cls.run .instr_str_imm_gen_iclass_pre_index
      ⟨32, ldStIdxWord (w : MemWidth).sizeField 0 imm9 1 (regField base) (zrField r)⟩).run σ).All
        (fun _ => False) (fun x => IsUndefined x.1) := by
  obtain ⟨f1, f2, f3, f4, f5, f6⟩ := fld (w : MemWidth).sizeField 0 imm9 1 (regField base) (zrField r)
  simp only [Cls.run]
  unfold instr_str_imm_gen_iclass_pre_index
  simp only [Int.reduceSub, Int.reduceAdd]
  rw [slice_word _ _ _ (by decide), slice_word _ _ _ (by decide), slice_word _ _ _ (by decide),
    slice_word _ _ _ (by decide), slice_word _ _ _ (by decide), slice_word _ _ _ (by decide)]
  simp only [Int.reduceToNat, f1, f2, f3, f4, f5, f6, pure_bind]
  have hu : ∀ x : BitVec 5, ({ w := 5, v := x } : Bits).UInt = (x.toNat : Int) := fun _ => rfl
  have hc : ((((regField base).toNat : Int) == ((zrField r).toNat : Int)) &&
      (((regField base).toNat : Int) != 31)) = true := by
    simp [hov]; omega
  simp only [Bool.true_and, hu, hc, ite_true]
  have hu' := endOfDecode_undef σ hf hel hn hpc
  cases w <;>
  · simp only [MemWidth.sizeField, show ((⟨2, 2⟩ : Bits).UInt) = 2 from rfl,
      show ((⟨2, 3⟩ : Bits).UInt) = 3 from rfl, show (shl 8 2 : M Int) = pure 32 by rfl,
      show (shl 8 3 : M Int) = pure 64 by rfl, pure_bind]
    simp (config := { decide := true }) only [bind_run, SE9, Outcome.ok_bind', getThe_run,
      ConstrainUnpredictable, pure_run, hcu, Asl.assert, Bool.true_or, ite_true, ite_false]
    exact (Outcome.All_bind' _ _ _ _).mpr (Outcome.All_mono _ (fun _ h => h.elim) (fun _ h => h) hu')

theorem strPost_undef (σ : St) (hf : σ.oracle_IsFeatureImplemented = witnessFeat)
    (hel : σ.PSTATE.EL = ⟨2, 0⟩) (hn : σ.PSTATE.nRW = ⟨1, 0⟩) (hpc : σ._PC.w = 64)
    (hcu : σ.oracle_ConstrainUnpredictable .Unpredictable_WBOVERLAPST = .Constraint_UNDEF)
    (w : RegWidth) (imm9 : BitVec 9) (base : RegOrSp .W64) (r : RegOrZr w)
    (hov : (regField base).toNat = (zrField r).toNat) (h31 : (regField base).toNat ≠ 31) :
    ((Cls.run .instr_str_imm_gen_iclass_post_index
      ⟨32, ldStIdxWord (w : MemWidth).sizeField 0 imm9 0 (regField base) (zrField r)⟩).run σ).All
        (fun _ => False) (fun x => IsUndefined x.1) := by
  obtain ⟨f1, f2, f3, f4, f5, f6⟩ := fld (w : MemWidth).sizeField 0 imm9 0 (regField base) (zrField r)
  simp only [Cls.run]
  unfold instr_str_imm_gen_iclass_post_index
  simp only [Int.reduceSub, Int.reduceAdd]
  rw [slice_word _ _ _ (by decide), slice_word _ _ _ (by decide), slice_word _ _ _ (by decide),
    slice_word _ _ _ (by decide), slice_word _ _ _ (by decide), slice_word _ _ _ (by decide)]
  simp only [Int.reduceToNat, f1, f2, f3, f4, f5, f6, pure_bind]
  have hu : ∀ x : BitVec 5, ({ w := 5, v := x } : Bits).UInt = (x.toNat : Int) := fun _ => rfl
  have hc : ((((regField base).toNat : Int) == ((zrField r).toNat : Int)) &&
      (((regField base).toNat : Int) != 31)) = true := by
    simp [hov]; omega
  simp only [Bool.true_and, hu, hc, ite_true]
  have hu' := endOfDecode_undef σ hf hel hn hpc
  cases w <;>
  · simp only [MemWidth.sizeField, show ((⟨2, 2⟩ : Bits).UInt) = 2 from rfl,
      show ((⟨2, 3⟩ : Bits).UInt) = 3 from rfl, show (shl 8 2 : M Int) = pure 32 by rfl,
      show (shl 8 3 : M Int) = pure 64 by rfl, pure_bind]
    simp (config := { decide := true }) only [bind_run, SE9, Outcome.ok_bind', getThe_run,
      ConstrainUnpredictable, pure_run, hcu, Asl.assert, Bool.true_or, ite_true, ite_false]
    exact (Outcome.All_bind' _ _ _ _).mpr (Outcome.All_mono _ (fun _ h => h.elim) (fun _ h => h) hu')

/-- An Undefined Instruction exception is not an end of the instruction with reason `Retired`. -/
theorem undefined_not_retired (x : Exn × St) (h : IsUndefined x.1) : x.1.retired = false := by
  obtain ⟨k, hk, -⟩ := h
  rw [hk]
  rfl

/-- A class that ends every behaviour in an exception satisfying `Q` (none an end of the
instruction with reason `Retired`) makes the step do so. -/
theorem arm_exc (e : Enc) (σ : St) (hm : e.cls.encodings.any (·.matches e.word) = true)
    (Q : Exn × St → Prop)
    (h : ((e.cls.run ⟨32, e.word⟩).run { σ with krakenBranched := false }).All (fun _ => False) Q)
    (hQ : ∀ x, Q x → x.1.retired = false := by exact undefined_not_retired) :
    (Arm.run e σ).All (fun _ => False) Q := by
  rw [arm_run_noEoi e σ (Outcome.NoRetired_of_All _ _ _ h hQ)]
  simp only [stepNoEoi, hm, bind_run, ite_run, getThe_run, pure_run, Outcome.ok_bind', modifyThe_run]
  exact (Outcome.All_bind' _ _ _ _).mpr (Outcome.All_mono _ (fun _ h => h.elim) (fun _ h => h) h)

theorem overlap_of {w} (b : RegOrSp .W64) (r : RegOrZr w) (h : sameReg b r = true) :
    (regField b).toNat = (zrField r).toNat ∧ (regField b).toNat ≠ 31 := by
  rw [regField_toNat, MovWide.zrField_toNat]
  unfold sameReg at h
  cases hb : b.base with
  | SP => simp [hb] at h
  | reg x =>
    cases hr : r.base with
    | XZR => simp [hb, hr] at h
    | reg y =>
      simp only [hb, hr] at h
      have hxy : x.num = y.num := by revert h; cases x <;> cases y <;> decide
      have := XReg.num_lt x
      simp only
      omega

/-- The spec state facts the Undefined-instruction run needs. -/
structure UndefSt (σ : St) : Prop where
  feat : σ.oracle_IsFeatureImplemented = witnessFeat
  el : σ.PSTATE.EL = ⟨2, 0⟩
  nrw : σ.PSTATE.nRW = ⟨1, 0⟩
  pc : σ._PC.w = 64
  ld : σ.oracle_ConstrainUnpredictable .Unpredictable_WBOVERLAPLD = .Constraint_UNDEF
  st : σ.oracle_ConstrainUnpredictable .Unpredictable_WBOVERLAPST = .Constraint_UNDEF

theorem ldr_idx_undef [Kraken.Labels] (w : RegWidth) (dst : RegOrZr w) (base : RegOrSp .W64) (c : ConstExpr)
    (ix : Index) (p : Std.Rco Int64) (e : Enc) (hov : sameReg base dst = true)
    (he : e ∈ encode ⟨w, .LDR dst (.addr ⟨base, .imm ⟨c, some ix⟩⟩)⟩ (·.interp! p)) (σ : St)
    (hσ : UndefSt σ) : (Arm.run e σ).All (fun _ => False) (fun x => IsUndefined x.1) := by
  obtain ⟨h1, h2⟩ := overlap_of _ _ hov
  have hf : simm9Fits (c.interp! p) = true := by
    cases hf : simm9Fits (c.interp! p) with
    | false => cases ix <;> simp [encode, ldStIdxEnc, hf] at he
    | true => rfl
  cases ix <;> simp only [encode, ldStIdxEnc, hf, ite_true, List.mem_singleton] at he <;> subst he
  · exact arm_exc _ σ (matches_idx w 1 _ 1 _ _ _ (.inl ⟨rfl, rfl, rfl⟩)) _
      (ldrPre_undef { σ with krakenBranched := false } hσ.feat hσ.el hσ.nrw hσ.pc hσ.ld w _ base dst h1 h2)
  · exact arm_exc _ σ (matches_idx w 1 _ 0 _ _ _ (.inr (.inl ⟨rfl, rfl, rfl⟩))) _
      (ldrPost_undef { σ with krakenBranched := false } hσ.feat hσ.el hσ.nrw hσ.pc hσ.ld w _ base dst h1 h2)

theorem str_idx_undef [Kraken.Labels] (w : RegWidth) (src : RegOrZr w) (base : RegOrSp .W64) (c : ConstExpr)
    (ix : Index) (p : Std.Rco Int64) (e : Enc) (hov : sameReg base src = true)
    (he : e ∈ encode ⟨w, .STR src ⟨base, .imm ⟨c, some ix⟩⟩⟩ (·.interp! p)) (σ : St)
    (hσ : UndefSt σ) : (Arm.run e σ).All (fun _ => False) (fun x => IsUndefined x.1) := by
  obtain ⟨h1, h2⟩ := overlap_of _ _ hov
  have hf : simm9Fits (c.interp! p) = true := by
    cases hf : simm9Fits (c.interp! p) with
    | false => cases ix <;> simp [encode, ldStIdxEnc, hf] at he
    | true => rfl
  cases ix <;> simp only [encode, ldStIdxEnc, hf, ite_true, List.mem_singleton] at he <;> subst he
  · exact arm_exc _ σ (matches_idx w 0 _ 1 _ _ _ (.inr (.inr (.inl ⟨rfl, rfl, rfl⟩)))) _
      (strPre_undef { σ with krakenBranched := false } hσ.feat hσ.el hσ.nrw hσ.pc hσ.st w _ base src h1 h2)
  · exact arm_exc _ σ (matches_idx w 0 _ 0 _ _ _ (.inr (.inr (.inr ⟨rfl, rfl, rfl⟩)))) _
      (strPost_undef { σ with krakenBranched := false } hσ.feat hσ.el hσ.nrw hσ.pc hσ.st w _ base src h1 h2)

/-- Eight zero bytes at `a`, in an otherwise empty memory. -/
def freshMem (a : BitVec 64) : Asl.Mem := _root_.Mem.storeBytes (∅ : Asl.Mem) a (List.replicate 8 0)

theorem freshMem_load (a : BitVec 64) (n : Nat) (hn : n ≤ 8) :
    ∃ bs, (freshMem a).loadBytes a n = some bs := by
  apply loadBytes_of_mapped
  simp only [Asl.Mem.mapped, List.all_eq_true, List.mem_range, freshMem]
  intro i hi
  rw [get?_storeBytes _ _ _ _ (by simp)]
  have hi8 : i < 8 := by omega
  have : (a + BitVec.ofNat 64 i - a).toNat = i := by
    rw [show a + BitVec.ofNat 64 i - a = BitVec.ofNat 64 i by bv_omega, BitVec.toNat_ofNat]; omega
  simp [this, hi8]

/-- Kraken's state for the justification: registers zero, and eight bytes mapped at `a`. -/
def freshSt (a : BitVec 64) : MachineData := { dmem := freshMem a }

/-- The witness's register value for an indexed access (`witV`). -/
def idxV [Kraken.Labels] (c : ConstExpr) (p : Std.Rco Int64) (ix : Index) : BitVec 64 :=
  witV (c.interp! p).toInt (ix == .Post)

/-- The witness's access address is low: `2^20` plus less than 16. -/
theorem kaddrIdx_low [Kraken.Labels] (base : RegOrSp .W64) (c : ConstExpr) (p : Std.Rco Int64)
    (ix : Index) :
    (kaddrIdx ({ regs := witRegs (idxV c p ix) } : MachineData) base c p ix).toNat + 16 ≤ 2 ^ 55 := by
  cases ix
  · have h := witAddr_low (c.interp! p).toInt 0 (by decide)
    simp only [BitVec.add_zero] at h
    simp only [kaddrIdx, knew, idxV, witRegs_get, BitVec.signed]
    rw [show (Index.Pre == Index.Post) = false from rfl, witV_add]; exact h
  · simp only [kaddrIdx, idxV, witRegs_get, show (Index.Post == Index.Post) = true from rfl, witV,
      ite_true]
    decide

/-- Kraken's state for the justification: every register `idxV`, so that the access address is
low, and eight bytes mapped there. -/
def idxSt [Kraken.Labels] (base : RegOrSp .W64) (c : ConstExpr) (p : Std.Rco Int64) (ix : Index) :
    MachineData :=
  { regs := witRegs (idxV c p ix),
    dmem := freshMem (kaddrIdx ({ regs := witRegs (idxV c p ix) } : MachineData) base c p ix) }

theorem idxSt_low [Kraken.Labels] (base : RegOrSp .W64) (c : ConstExpr) (p : Std.Rco Int64)
    (ix : Index) : MemLow (idxSt base c p ix).dmem :=
  memLow_fresh _ 8 (by decide) (kaddrIdx_low base c p ix)

theorem ldr_idx_completes [Kraken.Labels] (w : RegWidth) (dst : RegOrZr w) (base : RegOrSp .W64)
    (c : ConstExpr) (ix : Index) (p : Std.Rco Int64) (hb : base.base ≠ .SP) :
    (KrakenASL.Kraken.run ⟨w, .LDR dst (.addr ⟨base, .imm ⟨c, some ix⟩⟩)⟩
      (idxSt base c p ix) p).All (fun st => st.pc = p.upper) := by
  rw [kraken_ldr_idx]
  obtain ⟨bs, hbs⟩ := freshMem_load (kaddrIdx (idxSt base c p ix) base c p ix) w.bytes
    (by cases w <;> decide)
  exact ⟨fun h => absurd h hb, bs, hbs, rfl⟩

theorem str_idx_completes [Kraken.Labels] (w : RegWidth) (src : RegOrZr w) (base : RegOrSp .W64)
    (c : ConstExpr) (ix : Index) (p : Std.Rco Int64) (hb : base.base ≠ .SP) :
    (KrakenASL.Kraken.run ⟨w, .STR src ⟨base, .imm ⟨c, some ix⟩⟩⟩
      (idxSt base c p ix) p).All (fun st => st.pc = p.upper) := by
  rw [kraken_str_idx]
  obtain ⟨bs, hbs⟩ := freshMem_load (kaddrIdx (idxSt base c p ix) base c p ix) w.bytes
    (by cases w <;> decide)
  exact ⟨fun h => absurd h hb, ⟨bs, hbs⟩, rfl⟩

theorem base_not_sp {w} (b : RegOrSp .W64) (r : RegOrZr w) (h : sameReg b r = true) : b.base ≠ .SP := by
  intro hb; unfold sameReg at h; simp [hb] at h

/-! ## For the headline -/

theorem ldr_matchesASL (w : RegWidth) (dst : RegOrZr w) (a : AddrOrLit)
    (hs : Instr.inScope ⟨w, .LDR dst a⟩ = true) (hx : Instr.excluded ⟨w, .LDR dst a⟩ = false)
    (hreg : ∀ base er, a = .addr ⟨base, .reg er⟩ → MatchesASLAnyPC ⟨w, .LDR dst a⟩)
    (hlit : ∀ l, a = .lit (.addr l) → MatchesASLAnyPC ⟨w, .LDR dst a⟩) :
    MatchesASLAnyPC ⟨w, .LDR dst a⟩ := by
  rcases a with ⟨base, ⟨c, _ | ix⟩ | r⟩ | (⟨l⟩ | e)
  · exact ⟨fun _ p e he => (ldr_matches w dst base c p e he).1,
      fun _ _ p e he => (ldr_matches w dst base c p e he).2⟩
  · have hne : sameReg base dst = false := by
      simpa [Instr.excluded, Instr.unpredictable, AddrExpr.wback] using hx
    exact ⟨fun _ p e he => (ldr_idx_matches w dst base c ix p e hne he).1,
      fun _ _ p e he => (ldr_idx_matches w dst base c ix p e hne he).2⟩
  · exact hreg _ _ rfl
  all_goals first | exact hlit _ rfl | exact absurd hs Bool.false_ne_true

theorem str_matchesASL (w : RegWidth) (src : RegOrZr w) (a : AddrExpr)
    (hs : Instr.inScope ⟨w, .STR src a⟩ = true) (hx : Instr.excluded ⟨w, .STR src a⟩ = false)
    (hreg : ∀ base er, a = ⟨base, .reg er⟩ → MatchesASLAnyPC ⟨w, .STR src a⟩) :
    MatchesASLAnyPC ⟨w, .STR src a⟩ := by
  rcases a with ⟨base, ⟨c, _ | ix⟩ | r⟩
  · exact ⟨fun _ p e he => (str_matches w src base c p e he).1,
      fun _ _ p e he => (str_matches w src base c p e he).2⟩
  · have hne : sameReg base src = false := by
      simpa [Instr.excluded, Instr.unpredictable, AddrExpr.wback] using hx
    exact ⟨fun _ p e he => (str_idx_matches w src base c ix p e hne he).1,
      fun _ _ p e he => (str_idx_matches w src base c ix p e hne he).2⟩
  · exact hreg _ _ rfl
  all_goals exact absurd hs Bool.false_ne_true

end KrakenASL.Proofs.LdrStrIdx
