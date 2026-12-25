module

public import KrakenASL.Proofs.AddImm
public import KrakenASL.Proofs.Branch

/-! # Move wide (`MOVZ`, `MOVN`, `MOVK`): the spec's step in closed form, and Kraken's agreement -/

@[expose] public section

open Kraken.AArch64

namespace KrakenASL.Proofs.MovWide

open KrakenASL KrakenASL.Spec KrakenASL.Asl KrakenASL.Proofs

theorem fld (sf : BitVec 1) (opc hw : BitVec 2) (imm16 : BitVec 16) (rd : BitVec 5) :
    ((movWideWord sf opc hw imm16 rd : BitVec 32) >>> 31).setWidth 1 = sf ∧
    ((movWideWord sf opc hw imm16 rd : BitVec 32) >>> 29).setWidth 2 = opc ∧
    ((movWideWord sf opc hw imm16 rd : BitVec 32) >>> 21).setWidth 2 = hw ∧
    ((movWideWord sf opc hw imm16 rd : BitVec 32) >>> 5).setWidth 16 = imm16 ∧
    ((movWideWord sf opc hw imm16 rd : BitVec 32) >>> 0).setWidth 5 = rd := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> ext i hi <;>
    simp only [movWideWord, BitVec.getElem_setWidth, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_append] <;>
    rcases i with _|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|i <;> first | omega | simp

/-- The class of an `opc`: `MOVN` 0, `MOVZ` 2, `MOVK` 3. -/
def MovCls (cls : Cls) (opc : BitVec 2) : Prop :=
  cls = .instr_movz ∧ opc = 2 ∨ cls = .instr_movn ∧ opc = 0 ∨ cls = .instr_movk ∧ opc = 3

theorem matches_mov {w : RegWidth} (sh : MovShift w) (opc : BitVec 2) (imm16 : BitVec 16) (rd : BitVec 5)
    (cls : Cls) (hc : MovCls cls opc) :
    cls.encodings.any (·.matches (movWideWord (sfBit w) opc sh.hw imm16 rd)) = true := by
  rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> cases w <;> cases sh <;>
    simp only [Cls.encodings, List.any_cons, List.any_nil, Encoding.matches, List.all_nil, Bool.and_true, Bool.or_false, Bool.or_eq_true,
      beq_iff_eq, sfBit, MovShift.hw] <;>
    first
    | (left; ext i hi; simp only [movWideWord, BitVec.getElem_and, BitVec.getElem_append]
       rcases i with _|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|i <;> first | omega | simp
       done)
    | (right; ext i hi; simp only [movWideWord, BitVec.getElem_and, BitVec.getElem_append]
       rcases i with _|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|i <;> first | omega | simp
       done)

/-- The result of a move wide, at the operand width: Kraken's formulas, with the 16-bit immediate
field `imm16` and the destination's old value `old`. -/
def movRes {w : RegWidth} (opc : BitVec 2) (sh : MovShift w) (imm16 : BitVec 16) (old : BitVec w.bits) :
    BitVec w.bits :=
  let v := imm16.setWidth w.bits <<< sh.toNat
  if opc = 0 then ~~~v
  else if opc = 3 then (old &&& ~~~(0xFFFF#w.bits <<< sh.toNat)) ||| v
  else v

/-- The state after writing `v` to register-or-zero field `n` (31 discards it). -/
def wr (σ : St) (n : Nat) (v : BitVec 64) : St :=
  if n = 31 then σ else AddImm.St.setX' σ n v

theorem Xw_zr_run {w : RegWidth} (σ : St) (r : RegOrZr w) (v : BitVec w.bits) :
    («X-3» (w.bits : Int) ⟨w.bits, v⟩ ((zrField r).toNat : Int)).run σ =
      .ok ((), wr σ (zrField r).toNat (v.setWidth 64)) := by
  by_cases h : (zrField r).toNat = 31
  · have h1 : (((zrField r).toNat : Nat) : Int) = 31 := by omega
    rw [h1]
    cases w <;> simp [«X-3», wr, h, Asl.assert]
  · have := (zrField r).isLt
    rw [Xw_run σ (zrField r).toNat (by omega) w.bits (by cases w <;> decide) ⟨w.bits, v⟩ rfl]
    simp only [wr, h, ite_false]
    rfl

theorem setSlice_run {w : RegWidth} (sh : MovShift w) (x : BitVec w.bits) (imm16 : BitVec 16) :
    (Bits.setSlice ⟨w.bits, x⟩ (sh.toNat : Int) 16 ⟨16, imm16⟩ : M Bits) =
      pure ⟨w.bits, (x &&& ~~~(0xFFFF#w.bits <<< sh.toNat)) ||| (imm16.setWidth w.bits <<< sh.toNat)⟩ := by
  have hc : (0 ≤ (sh.toNat : Int) ∧ (0 : Int) ≤ 16 ∧ (sh.toNat : Int) + 16 ≤ ((⟨w.bits, x⟩ : Bits).w : Int)) := by
    cases w <;> cases sh <;> (simp [RegWidth.bits, MemWidth.bits]; try omega)
  have hs : ((sh.toNat : Int)).toNat = sh.toNat := Int.toNat_natCast _
  have hm : (BitVec.allOnes 16).setWidth w.bits = 0xFFFF#w.bits := by cases w <;> decide
  simp only [Bits.setSlice]
  rw [ite_eq_left hc]
  simp only [Int.reduceToNat, hs, hm, BitVec.setWidth_eq]

/-- The decode check (a 32-bit form with `hw` 2 or 3 is undefined) passes for every Kraken shift. -/
theorem undef_check {w : RegWidth} (sh : MovShift w) (k : M Unit) :
    (if (⟨1, sfBit w⟩ : Bits).eq (Bits.lit 1 0) = true then do
        let d ← ((⟨2, sh.hw⟩ : Bits).slice 1 1 : M Bits)
        if d.eq (Bits.lit 1 1) = true then do EndOfDecode DecodeType.Decode_UNDEF; k else k
      else if false = true then do EndOfDecode DecodeType.Decode_UNDEF; k else k) = k := by
  cases w <;> cases sh <;> rfl

theorem mov_cls (σ : St) (s : MachineData) (pc : Int64) (hrel : Rel ⟨s, pc⟩ σ) {w : RegWidth}
    (sh : MovShift w) (imm16 : BitVec 16) (r : RegOrZr w) (opc : BitVec 2) (cls : Cls) (hc : MovCls cls opc) :
    (cls.run ⟨32, movWideWord (sfBit w) opc sh.hw imm16 (zrField r)⟩).run σ =
      .ok ((), wr σ (zrField r).toNat ((movRes opc sh imm16 (s.regs.getRegOrZr r)).setWidth 64)) := by
  obtain ⟨f1, f2, f3, f4, f5⟩ := fld (sfBit w) opc sh.hw imm16 (zrField r)
  have hu : ({ w := 5, v := zrField r } : Bits).UInt = ((zrField r).toNat : Int) := rfl
  have hds : (shl 32 ({ w := 1, v := sfBit w } : Bits).UInt : M Int) = pure (w.bits : Int) := by
    cases w <;> rfl
  have hpos : (shl ({ w := 2, v := sh.hw } : Bits).UInt 4 : M Int) = pure (sh.toNat : Int) := by
    cases w <;> cases sh <;> rfl
  have hz : («Zeros-1» (w.bits : Int) : M Bits) = pure ⟨w.bits, 0⟩ := by cases w <;> rfl
  have hn : ∀ v : BitVec w.bits, Bits.not ⟨w.bits, v⟩ = ⟨w.bits, ~~~v⟩ := fun _ => rfl
  rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · simp only [Cls.run]; unfold instr_movz
    simp only [Int.reduceSub, Int.reduceAdd]
    simp (disch := decide) only [slice_word]
    simp only [Int.reduceToNat, f1, f2, f3, f4, f5, pure_bind, hu, hds, hpos, hz]
    rw [undef_check]
    simp only [bind_run, setSlice_run, pure_run, Outcome.ok_bind', Xw_zr_run]
    congr 4
    cases w <;> cases sh <;> simp [movRes]
  · simp only [Cls.run]; unfold instr_movn
    simp only [Int.reduceSub, Int.reduceAdd]
    simp (disch := decide) only [slice_word]
    simp only [Int.reduceToNat, f1, f2, f3, f4, f5, pure_bind, hu, hds, hpos, hz]
    rw [undef_check]
    simp only [bind_run, setSlice_run, pure_run, Outcome.ok_bind', hn, Xw_zr_run]
    congr 4
    cases w <;> cases sh <;> simp [movRes]
  · simp only [Cls.run]; unfold instr_movk
    simp only [Int.reduceSub, Int.reduceAdd]
    simp (disch := decide) only [slice_word]
    simp only [Int.reduceToNat, f1, f2, f3, f4, f5, pure_bind, hu, hds, hpos]
    rw [undef_check]
    simp only [bind_run, Branch.X_w_run σ s pc hrel r, Outcome.ok_bind', setSlice_run, pure_run, Xw_zr_run]
    rfl

/-! ## Kraken's side -/

theorem setRegOrZr_getXReg {w} (regs : Reg64s) (dst : RegOrZr w) (v : BitVec w.bits) (r : XReg) :
    (regs.setRegOrZr dst v).getXReg r =
      if dst.base = .reg r then UInt64.ofBitVec (v.setWidth 64) else regs.getXReg r := by
  obtain ⟨d, w⟩ := dst
  cases w <;> cases d <;> simp [Reg64s.setRegOrZr, Reg64s.setRegOrZr64, RegOrZr.base, getXReg_setXReg]
  all_goals first | (split <;> split <;> subst_vars <;> first | rfl | (exfalso; simp_all)) | skip

theorem setRegOrZr_SP {w} (regs : Reg64s) (dst : RegOrZr w) (v : BitVec w.bits) :
    (regs.setRegOrZr dst v).SP = regs.SP := by
  obtain ⟨d, w⟩ := dst
  cases w <;> cases d <;> simp [Reg64s.setRegOrZr, Reg64s.setRegOrZr64]
  all_goals rename_i x; cases x <;> rfl

theorem zrField_toNat {w} (r : RegOrZr w) :
    (zrField r).toNat = match r.base with | .reg x => x.num | .XZR => 31 := by
  obtain ⟨r, _⟩ := r
  cases r with
  | reg x => simp [zrField, RegOrZr.base]; have := XReg.num_lt x; omega
  | XZR => rfl

/-- Kraken's 16-bit immediate is the encoded field, for an immediate that fits. -/
theorem val16_eq {w : RegWidth} (v : Int64) :
    BitVec.ofInt w.bits v.toInt &&& 0xFFFF#w.bits = (BitVec.ofInt 16 v.toInt).setWidth w.bits := by
  apply BitVec.eq_of_toNat_eq
  cases w <;>
  · simp only [RegWidth.bits, MemWidth.bits, BitVec.toNat_and, BitVec.toNat_setWidth, BitVec.toNat_ofInt]
    rw [show (0xFFFF#_ : BitVec _).toNat = 2 ^ 16 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
    omega

/-- Kraken's result of a move wide. -/
def krakenRes {w : RegWidth} (opc : BitVec 2) (sh : MovShift w) (v : Int64) (old : BitVec w.bits) :
    BitVec w.bits :=
  let val16 := (BitVec.ofInt w.bits v.toInt) &&& 0xFFFF#w.bits
  if opc = 0 then ~~~(val16 <<< sh.toNat)
  else if opc = 3 then (old &&& ~~~(0xFFFF#w.bits <<< sh.toNat)) ||| (val16 <<< sh.toNat)
  else val16 <<< sh.toNat

theorem krakenRes_eq {w : RegWidth} (opc : BitVec 2) (sh : MovShift w) (v : Int64) (old : BitVec w.bits) :
    krakenRes opc sh v old = movRes opc sh (BitVec.ofInt 16 v.toInt) old := by
  simp only [krakenRes, movRes, val16_eq]

theorem kraken_mov [Kraken.Labels] {w : RegWidth} (dst : RegOrZr w) (c : ConstExpr) (sh : MovShift w)
    (opc : BitVec 2) (op : Operation w)
    (hop : opc = 2 ∧ op = .MOVZ dst c sh ∨ opc = 0 ∧ op = .MOVN dst c sh ∨ opc = 3 ∧ op = .MOVK dst c sh)
    (s : MachineData) (p : Std.Rco Int64) (post : MachineState → Prop) :
    (KrakenASL.Kraken.run ⟨w, op⟩ s p).All post ↔
      post ⟨{ s with regs := (s.regs.setRegOrZr dst
        (movRes opc sh (BitVec.ofInt 16 (c.interp! p).toInt) (s.regs.getRegOrZr dst))) }, p.upper⟩ := by
  rw [← krakenRes_eq]
  rcases hop with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    simp [KrakenASL.Kraken.run, Instr.interp, Operation.interp, MachineData.setRegOrZr, Kraken.Effects.All,
      krakenRes]

/-- The state after a move wide writes `v` to field `n` and the PC advances. -/
def movPost (σ : St) (n : Nat) (v : BitVec 64) : St :=
  let σ1 := wr σ n v
  { σ1 with «_PC» := σ.«_PC».add (Bits.lit 64 4), krakenBranched := false }

theorem arm_mov (σ : St) (s : MachineData) (pc : Int64) (hrel : Rel ⟨s, pc⟩ σ) {w : RegWidth}
    (sh : MovShift w) (imm16 : BitVec 16) (r : RegOrZr w) (opc : BitVec 2) (cls : Cls) (hc : MovCls cls opc) :
    Arm.run ⟨cls, movWideWord (sfBit w) opc sh.hw imm16 (zrField r)⟩ σ =
      .ok ((), movPost σ (zrField r).toNat ((movRes opc sh imm16 (s.regs.getRegOrZr r)).setWidth 64)) := by
  rw [arm_run_of _ σ _ (matches_mov sh opc imm16 _ cls hc)
    (mov_cls { σ with krakenBranched := false } s pc (Branch.rel_kb s pc σ hrel) sh imm16 r opc cls hc)]
  generalize (movRes opc sh imm16 (s.regs.getRegOrZr r)).setWidth 64 = v
  unfold movPost wr
  split <;> rfl

theorem rel_post {w} (s : MachineData) (pc pc' : Int64) (σ : St) (hrel : Rel ⟨s, pc⟩ σ) (dst : RegOrZr w)
    (v : BitVec w.bits) (hpc : pc'.toBitVec = pc.toBitVec + 4) :
    Rel ⟨{ s with regs := s.regs.setRegOrZr dst v }, pc'⟩ (movPost σ (zrField dst).toNat (v.setWidth 64)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hrel.memLow⟩
  · intro r
    simp only [movPost, setRegOrZr_getXReg]
    have hr := XReg.num_lt r
    obtain ⟨d, w⟩ := dst
    cases d with
    | XZR =>
      simp only [zrField_toNat, RegOrZr.base, wr, ite_true, reduceCtorEq, ite_false]
      exact hrel.gpr r
    | reg x =>
      have hx := XReg.num_lt x
      simp only [zrField_toNat, RegOrZr.base, wr, show x.num ≠ 31 by omega, ite_false, AddImm.St.setX']
      by_cases h : x = r
      · subst h; simp [bits64]
      · have : ((r.num : Nat) : Int) ≠ ((x.num : Nat) : Int) := by
          intro e; exact h (XReg.num_inj.mp (by omega)).symm
        simp [h, this, hrel.gpr r]
  · simp only [movPost, setRegOrZr_SP]; unfold wr; split <;> exact hrel.sp
  · simp only [movPost]; unfold wr; split <;> exact hrel.n
  · simp only [movPost]; unfold wr; split <;> exact hrel.z
  · simp only [movPost]; unfold wr; split <;> exact hrel.c
  · simp only [movPost]; unfold wr; split <;> exact hrel.v
  · simp only [movPost, Asl.Bits.add, Asl.Bits.lit, Asl.Bits.like, hpc]; rw [hrel.pc]; rfl
  · simp only [movPost]; unfold wr; split <;> exact hrel.mem

theorem inv_post (σ : St) (n : Nat) (v : BitVec 64) (h : Inv σ) :
    Inv (movPost σ n v) ∧ (movPost σ n v).fixed = σ.fixed ∧ (movPost σ n v).frame = σ.frame := by
  unfold movPost wr
  split <;> exact ⟨h.of_fixed rfl, rfl, rfl⟩

theorem mov_matches_of [Kraken.Labels] {w : RegWidth} (dst : RegOrZr w) (c : ConstExpr) (sh : MovShift w)
    (opc : BitVec 2) (cls : Cls) (hc : MovCls cls opc) (op : Operation w)
    (hop : opc = 2 ∧ op = .MOVZ dst c sh ∨ opc = 0 ∧ op = .MOVN dst c sh ∨ opc = 3 ∧ op = .MOVK dst c sh)
    (p : Std.Rco Int64) :
    SoundForAnyPC ⟨w, op⟩ ⟨cls, movWideWord (sfBit w) opc sh.hw (BitVec.ofInt 16 (c.interp! p).toInt) (zrField dst)⟩ p ∧
    CompleteForAnyPC ⟨w, op⟩ ⟨cls, movWideWord (sfBit w) opc sh.hw (BitVec.ofInt 16 (c.interp! p).toInt) (zrField dst)⟩ p := by
  constructor
  · intro s σ post hs hk
    rw [kraken_mov dst c sh opc op hop] at hk
    rw [arm_mov σ s p.lower hs.rel sh _ dst opc cls hc]
    obtain ⟨hi, hf, hfr⟩ := inv_post σ _ _ hs.inv
    exact ⟨hi, hf, hfr, _, rel_post s p.lower p.upper σ hs.rel dst _ (by rw [hs.len]; simp), hk⟩
  · intro s σ post hs harm
    rw [arm_mov σ s p.lower hs.rel sh _ dst opc cls hc] at harm
    rw [kraken_mov dst c sh opc op hop]
    exact harm _ (rel_post s p.lower p.upper σ hs.rel dst _ (by rw [hs.len]; simp))

theorem movz_matches {w : RegWidth} (dst : RegOrZr w) (c : ConstExpr) (sh : MovShift w) :
    MatchesASLAnyPC ⟨w, .MOVZ dst c sh⟩ := by
  refine ⟨fun _ p e he => ?_, fun _ _ p e he => ?_⟩ <;>
  · simp only [encode] at he
    split at he
    · obtain rfl := List.mem_singleton.mp he
      first
      | exact (mov_matches_of dst c sh 2 _ (.inl ⟨rfl, rfl⟩) _ (.inl ⟨rfl, rfl⟩) p).1
      | exact (mov_matches_of dst c sh 2 _ (.inl ⟨rfl, rfl⟩) _ (.inl ⟨rfl, rfl⟩) p).2
    · simp at he

theorem movn_matches {w : RegWidth} (dst : RegOrZr w) (c : ConstExpr) (sh : MovShift w) :
    MatchesASLAnyPC ⟨w, .MOVN dst c sh⟩ := by
  refine ⟨fun _ p e he => ?_, fun _ _ p e he => ?_⟩ <;>
  · simp only [encode] at he
    split at he
    · obtain rfl := List.mem_singleton.mp he
      first
      | exact (mov_matches_of dst c sh 0 _ (.inr (.inl ⟨rfl, rfl⟩)) _ (.inr (.inl ⟨rfl, rfl⟩)) p).1
      | exact (mov_matches_of dst c sh 0 _ (.inr (.inl ⟨rfl, rfl⟩)) _ (.inr (.inl ⟨rfl, rfl⟩)) p).2
    · simp at he

theorem movk_matches {w : RegWidth} (dst : RegOrZr w) (c : ConstExpr) (sh : MovShift w) :
    MatchesASLAnyPC ⟨w, .MOVK dst c sh⟩ := by
  refine ⟨fun _ p e he => ?_, fun _ _ p e he => ?_⟩ <;>
  · simp only [encode] at he
    split at he
    · obtain rfl := List.mem_singleton.mp he
      first
      | exact (mov_matches_of dst c sh 3 _ (.inr (.inr ⟨rfl, rfl⟩)) _ (.inr (.inr ⟨rfl, rfl⟩)) p).1
      | exact (mov_matches_of dst c sh 3 _ (.inr (.inr ⟨rfl, rfl⟩)) _ (.inr (.inr ⟨rfl, rfl⟩)) p).2
    · simp at he

end KrakenASL.Proofs.MovWide
