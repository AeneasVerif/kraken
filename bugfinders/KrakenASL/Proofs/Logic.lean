module

public import KrakenASL.Proofs.AddImm
public import KrakenASL.Proofs.Branch
public import KrakenASL.Proofs.Bitmask

/-! # Logical (immediate): the spec's step in closed form, and Kraken's agreement with it

`AND`, `ORR`, `EOR` (writing a register or `SP`) and `ANDS` (writing a register or `XZR`, and the
flags), each with a register-or-`XZR` source and a logical immediate. The immediate's value is the
one `bitmaskImm` gives the encoder's fields, which is the spec's (`Bitmask.dbm_run`) and Kraken's
constant at the operand width (`fields_spec`). -/

@[expose] public section

open Kraken.AArch64

namespace KrakenASL.Proofs.Logic

open KrakenASL KrakenASL.Spec KrakenASL.Asl KrakenASL.Proofs KrakenASL.Proofs.Branch KrakenASL.Proofs.Bitmask

theorem fld (sf : BitVec 1) (opc : BitVec 2) (n : BitVec 1) (immr imms : BitVec 6) (rn rd : BitVec 5) :
    ((logImmWord sf opc n immr imms rn rd : BitVec 32) >>> 31).setWidth 1 = sf ∧
    ((logImmWord sf opc n immr imms rn rd : BitVec 32) >>> 29).setWidth 2 = opc ∧
    ((logImmWord sf opc n immr imms rn rd : BitVec 32) >>> 22).setWidth 1 = n ∧
    ((logImmWord sf opc n immr imms rn rd : BitVec 32) >>> 16).setWidth 6 = immr ∧
    ((logImmWord sf opc n immr imms rn rd : BitVec 32) >>> 10).setWidth 6 = imms ∧
    ((logImmWord sf opc n immr imms rn rd : BitVec 32) >>> 5).setWidth 5 = rn ∧
    ((logImmWord sf opc n immr imms rn rd : BitVec 32) >>> 0).setWidth 5 = rd := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ext i hi <;>
    simp only [logImmWord, BitVec.getElem_setWidth, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_append] <;>
    rcases i with _|_|_|_|_|_|i <;> first | omega | simp

/-- At 32 bits, a logical immediate has `N` clear (a 64-bit element does not fit). -/
theorem n_of_32 (n : BitVec 1) (immr imms : BitVec 6) (m : BitVec 32) (h : bitmaskImm 32 n immr imms = some m) :
    n = 0 := by
  have hn : n = 0 ∨ n = 1 := by rcases n with ⟨_|_|_⟩ <;> simp_all <;> omega
  rcases hn with rfl | rfl
  · rfl
  · exfalso
    simp only [bitmaskImm] at h
    split at h
    · rename_i hc
      have h6 : ∀ x : BitVec 6, 6 ≤ Nat.log2 (((1 : BitVec 1) ++ ~~~x).toNat) := by decide
      have := Nat.pow_le_pow_right (show 0 < 2 by decide) (h6 imms)
      omega
    · simp at h

/-- The word's class: `AND`, `ORR`, `EOR` or `ANDS` with its opcode. -/
def LogCls (cls : Cls) (opc : BitVec 2) : Prop :=
  cls = .instr_and_log_imm ∧ opc = 0 ∨ cls = .instr_orr_log_imm ∧ opc = 1 ∨
    cls = .instr_eor_log_imm ∧ opc = 2 ∨ cls = .instr_ands_log_imm ∧ opc = 3

theorem matches_log (sf : BitVec 1) (opc : BitVec 2) (n : BitVec 1) (immr imms : BitVec 6) (rn rd : BitVec 5)
    (cls : Cls) (hc : LogCls cls opc) (hn : sf = 1 ∨ n = 0) :
    cls.encodings.any (·.matches (logImmWord sf opc n immr imms rn rd)) = true := by
  have hsf : sf = 0 ∨ sf = 1 := by rcases sf with ⟨_|_|_⟩ <;> simp_all <;> omega
  rcases hsf with rfl | rfl
  · obtain rfl : n = 0 := by simpa using hn
    rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    · simp only [Cls.encodings, List.any_cons, List.any_nil, Encoding.matches, List.all_nil, Bool.and_true, Bool.or_false, Bool.or_eq_true,
        beq_iff_eq]
      left; ext i hi
      simp only [logImmWord, BitVec.getElem_and, BitVec.getElem_append]
      rcases i with _|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|i <;> first | omega | simp
  · rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    · simp only [Cls.encodings, List.any_cons, List.any_nil, Encoding.matches, List.all_nil, Bool.and_true, Bool.or_false, Bool.or_eq_true,
        beq_iff_eq]
      right; ext i hi
      simp only [logImmWord, BitVec.getElem_and, BitVec.getElem_append]
      rcases i with _|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|i <;> first | omega | simp

/-- The spec's write of `v` to register field `rd` of `AND`, `ORR`, `EOR`: `SP` when 31. -/
def wpost (σ : St) (rd : Nat) (v : BitVec 64) : St :=
  if rd = 31 then { σ with «_SP_EL0» := ⟨64, v⟩ } else AddImm.St.setX' σ rd v

/-- `AND`, `ORR`, `EOR` with the operation each computes. -/
def LogOp {w : RegWidth} (cls : Cls) (opc : BitVec 2) (f : BitVec w.bits → BitVec w.bits → BitVec w.bits) : Prop :=
  cls = .instr_and_log_imm ∧ opc = 0 ∧ f = (· &&& ·) ∨ cls = .instr_orr_log_imm ∧ opc = 1 ∧ f = (· ||| ·) ∨
    cls = .instr_eor_log_imm ∧ opc = 2 ∧ f = (· ^^^ ·)

theorem LogOp.cls {w : RegWidth} {cls : Cls} {opc : BitVec 2} {f : BitVec w.bits → BitVec w.bits → BitVec w.bits}
    (h : LogOp cls opc f) : LogCls cls opc := by
  rcases h with ⟨h1, h2, -⟩ | ⟨h1, h2, -⟩ | ⟨h1, h2, -⟩
  · exact .inl ⟨h1, h2⟩
  · exact .inr (.inl ⟨h1, h2⟩)
  · exact .inr (.inr (.inl ⟨h1, h2⟩))

theorem sf_n {w : RegWidth} (n : BitVec 1) (immr imms : BitVec 6) (m : BitVec w.bits)
    (hm : bitmaskImm w.bits n immr imms = some m) : sfBit w = 1 ∨ n = 0 := by
  cases w
  · exact .inr (n_of_32 n immr imms m hm)
  · exact .inl rfl

theorem undef_false {w : RegWidth} (n : BitVec 1) (immr imms : BitVec 6) (m : BitVec w.bits)
    (hm : bitmaskImm w.bits n immr imms = some m) :
    ((⟨1, sfBit w⟩ : Bits).eq (Bits.lit 1 0) && !((⟨1, n⟩ : Bits).eq (Bits.lit 1 0))) = false := by
  rcases sf_n n immr imms m hm with h | rfl
  · rw [h]; rfl
  · cases (⟨1, sfBit w⟩ : Bits).eq (Bits.lit 1 0) <;> rfl

theorem log_cls (σ : St) (s : MachineData) (pc : Int64) (hrel : Rel ⟨s, pc⟩ σ) (hel : σ.PSTATE.EL = ⟨2, 0⟩)
    {w : RegWidth} (src : RegOrZr w) (rd : BitVec 5) (n : BitVec 1) (immr imms : BitVec 6) (m : BitVec w.bits)
    (hm : bitmaskImm w.bits n immr imms = some m) (cls : Cls) (opc : BitVec 2)
    (f : BitVec w.bits → BitVec w.bits → BitVec w.bits) (hc : LogOp cls opc f) :
    (cls.run ⟨32, logImmWord (sfBit w) opc n immr imms (zrField src) rd⟩).run σ =
      .ok ((), wpost σ rd.toNat ((f (s.regs.getRegOrZr src) m).setWidth 64)) := by
  obtain ⟨f1, f2, f3, f4, f5, f6, f7⟩ := fld (sfBit w) opc n immr imms (zrField src) rd
  have hds : ((32 : Int) * 2 ^ (sfBit w).toNat) = (w.bits : Int) ∧ (w.bits = 32 ∨ w.bits = 64) := by
    cases w <;> decide
  have hund := undef_false n immr imms m hm
  obtain ⟨t, hdbm⟩ := dbm_run σ w.bits hds.2 n immr imms m hm
  have hu : ({ w := 5, v := zrField src } : Bits).UInt = ((zrField src).toNat : Int) := rfl
  have hd : ({ w := 5, v := rd } : Bits).UInt = (rd.toNat : Int) := rfl
  have hs : (shl 32 ({ w := 1, v := sfBit w } : Bits).UInt : M Int) = pure (w.bits : Int) := by
    simp [shl, Bits.UInt, hds.1]
  have hsl : (Asl.Int.slice 0 0 (w.bits : Int) : M Bits) = pure ⟨w.bits, 0⟩ := by cases w <;> rfl
  rcases hc with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
  · simp only [Cls.run, instr_and_log_imm, instr_orr_log_imm, instr_eor_log_imm, bind_run]
    simp only [Int.reduceSub, Int.reduceAdd]
    simp (disch := decide) only [slice_word]
    simp only [Int.reduceToNat, f1, f2, f3, f4, f5, f6, f7, pure_run, Outcome.ok_bind']
    simp only [hund, Bool.false_eq_true, ite_false, pure_run, Outcome.ok_bind', hu, hd, hs, hsl, bind_run]
    rw [hdbm]
    simp only [Outcome.ok_bind', Bool.false_eq_true, ite_false, bind_run]
    rw [X_w_run σ s pc hrel src]
    simp only [Outcome.ok_bind', Bits.and, Bits.or, Bits.xor, Bits.like, BitVec.setWidth_eq]
    have hd31 : ((rd.toNat : Int) == 31) = decide (rd.toNat = 31) := by
      rw [Bool.eq_iff_iff]; simp only [beq_iff_eq, decide_eq_true_eq]; omega
    rw [hd31]
    by_cases h31 : rd.toNat = 31
    · simp only [h31, decide_true, ite_true, bind_run]
      rw [ZE_64 σ w.bits _ rfl (by omega)]
      simp only [Outcome.ok_bind']
      rw [SPw_run σ _ hel rfl]
      simp [wpost]
    · simp only [h31, decide_false, Bool.false_eq_true, ite_false]
      rw [Xw_run σ rd.toNat (by omega) w.bits (by omega) _ rfl]
      simp [wpost, h31, AddImm.St.setX']

theorem log_arm (σ : St) (s : MachineData) (pc : Int64) (h : Inv σ) (hrel : Rel ⟨s, pc⟩ σ)
    {w : RegWidth} (src : RegOrZr w) (rd : BitVec 5) (n : BitVec 1) (immr imms : BitVec 6) (m : BitVec w.bits)
    (hm : bitmaskImm w.bits n immr imms = some m) (cls : Cls) (opc : BitVec 2)
    (f : BitVec w.bits → BitVec w.bits → BitVec w.bits) (hc : LogOp cls opc f) :
    Arm.run ⟨cls, logImmWord (sfBit w) opc n immr imms (zrField src) rd⟩ σ =
      .ok ((), AddImm.addPost σ rd.toNat ((f (s.regs.getRegOrZr src) m).setWidth 64)) := by
  have h0 : Inv { σ with krakenBranched := false } := h.of_fixed rfl
  rw [arm_run_of ⟨cls, logImmWord (sfBit w) opc n immr imms (zrField src) rd⟩ σ _ (matches_log _ _ _ _ _ _ _ _ hc.cls (sf_n n immr imms m hm))
    (log_cls _ s pc (rel_kb s pc σ hrel) h0.el0 src rd n immr imms m hm cls opc f hc)]
  unfold wpost AddImm.addPost
  split <;> rfl

/-! ## Kraken's side -/

/-- Kraken's `AND`, `ORR`, `EOR` (immediate), with the operation each computes. -/
def KOp {w : RegWidth} (o : Operation w) (dst : RegOrSp w) (src : RegOrZr w) (c : ConstExpr) (cls : Cls)
    (opc : BitVec 2) (f : BitVec w.bits → BitVec w.bits → BitVec w.bits) : Prop :=
  o = .AND_i dst src c ∧ LogOp cls opc f ∧ cls = .instr_and_log_imm ∨
    o = .ORR_i dst src c ∧ LogOp cls opc f ∧ cls = .instr_orr_log_imm ∨
    o = .EOR_i dst src c ∧ LogOp cls opc f ∧ cls = .instr_eor_log_imm

theorem kraken_log [Kraken.Labels] {w : RegWidth} (o : Operation w) (dst : RegOrSp w) (src : RegOrZr w)
    (c : ConstExpr) (cls : Cls) (opc : BitVec 2) (f : BitVec w.bits → BitVec w.bits → BitVec w.bits)
    (hk : KOp o dst src c cls opc f) (s : MachineData) (p : Std.Rco Int64) (post : MachineState → Prop) :
    (KrakenASL.Kraken.run ⟨w, o⟩ s p).All post ↔
      post ⟨{ s with regs := (s.regs.setRegOrSp dst
        (f (s.regs.getRegOrZr src) (BitVec.ofInt w.bits (c.interp! p).toInt))) }, p.upper⟩ := by
  rcases hk with ⟨rfl, hc, rfl⟩ | ⟨rfl, hc, rfl⟩ | ⟨rfl, hc, rfl⟩ <;>
    rcases hc with ⟨h1, -, rfl⟩ | ⟨h1, -, rfl⟩ | ⟨h1, -, rfl⟩ <;> try (exact absurd h1 (by decide))
  all_goals simp [KrakenASL.Kraken.run, Instr.interp, Operation.interp, MachineData.setRegOrSp,
    Kraken.Effects.All]

/-- The encoder's fields stand for Kraken's constant at the operand width. -/
theorem fields_spec (w : RegWidth) (c : Int64) (n : BitVec 1) (immr imms : BitVec 6)
    (h : logImmFields w c = some (n, immr, imms)) :
    bitmaskImm w.bits n immr imms = some (BitVec.ofInt w.bits c.toInt) := by
  unfold logImmFields at h
  split at h
  · have := List.find?_some h
    simpa using this
  · simp at h

theorem encode_log {w : RegWidth} {cls : Cls} {opc : BitVec 2} {rd rn : BitVec 5} {c : Int64} {e : Enc}
    (he : e ∈ logImmEnc w cls opc rd rn c) :
    ∃ n immr imms, bitmaskImm w.bits n immr imms = some (BitVec.ofInt w.bits c.toInt) ∧
      e = ⟨cls, logImmWord (sfBit w) opc n immr imms rn rd⟩ := by
  unfold logImmEnc at he
  split at he
  · rename_i n immr imms hf
    exact ⟨n, immr, imms, fields_spec w c n immr imms hf, List.mem_singleton.mp he⟩
  · simp at he

theorem log_matches_of [Kraken.Labels] {w : RegWidth} (o : Operation w) (dst : RegOrSp w) (src : RegOrZr w)
    (c : ConstExpr) (cls : Cls) (opc : BitVec 2) (f : BitVec w.bits → BitVec w.bits → BitVec w.bits)
    (hk : KOp o dst src c cls opc f) (p : Std.Rco Int64) (e : Enc)
    (he : e ∈ logImmEnc w cls opc (regField dst) (zrField src) (c.interp! p)) :
    SoundForAnyPC ⟨w, o⟩ e p ∧ CompleteForAnyPC ⟨w, o⟩ e p := by
  have hc : LogOp cls opc f := by rcases hk with ⟨-, h, -⟩ | ⟨-, h, -⟩ | ⟨-, h, -⟩ <;> exact h
  obtain ⟨n, immr, imms, hm, rfl⟩ := encode_log he
  have hpc : ∀ (p : Std.Rco Int64), p.upper = p.lower + 4 → p.upper.toBitVec = p.lower.toBitVec + 4 := by
    intro p h; rw [h]; simp
  constructor
  · intro s σ post hs hkr
    rw [kraken_log o dst src c cls opc f hk] at hkr
    rw [log_arm σ s p.lower hs.inv hs.rel src _ n immr imms _ hm cls opc f hc]
    obtain ⟨hi, hf, hfr⟩ := AddImm.inv_post σ _ _ hs.inv
    exact ⟨hi, hf, hfr, _, AddImm.rel_post s p.lower p.upper σ hs.rel dst _ (hpc p hs.len), hkr⟩
  · intro s σ post hs harm
    rw [log_arm σ s p.lower hs.inv hs.rel src _ n immr imms _ hm cls opc f hc] at harm
    rw [kraken_log o dst src c cls opc f hk]
    exact harm _ (AddImm.rel_post s p.lower p.upper σ hs.rel dst _ (hpc p hs.len))

/-! ## `ANDS` (immediate) -/

/-- The spec's write of `ANDS`: `v` to register field `rd` (nothing when 31, `XZR`), and the flags
`N`, `Z` (`C` and `V` clear). -/
def andsPost (σ : St) (rd : Nat) (v : BitVec 64) (nf zf : Bool) : St :=
  let σ' := if rd = 31 then σ else AddImm.St.setX' σ rd v
  { σ' with PSTATE := { σ'.PSTATE with N := bit nf, Z := bit zf, C := bit false, V := bit false } }

theorem Xw31_run (s : St) (w : Int) (hw : w = 32 ∨ w = 64) (v : Bits) : («X-3» w v 31).run s = .ok ((), s) := by
  rcases hw with rfl | rfl <;> simp [«X-3», Asl.assert]

theorem msb_slice {k : Nat} (x : BitVec k) (_hk : 0 < k) :
    (x >>> (k - 1)).setWidth 1 = if x.msb then 1#1 else 0#1 := by
  ext i hi
  obtain rfl : i = 0 := by omega
  rw [BitVec.msb_eq_getLsbD_last]
  cases h : x.getLsbD (k - 1) <;> simp [h]

theorem slice_msb (k : Nat) (hk : 0 < k) (x : BitVec k) :
    (Bits.slice (⟨k, x⟩ : Bits) ((k : Int) - 1) 1 : M Bits) = pure ⟨1, if x.msb then 1#1 else 0#1⟩ := by
  have hc : (0 ≤ (k : Int) - 1 ∧ (0 : Int) ≤ 1 ∧ (k : Int) - 1 + 1 ≤ (k : Int)) := by omega
  simp only [Bits.slice, hc, and_self, ite_true]
  rw [show ((k : Int) - 1).toNat = k - 1 by omega, show (1 : Int).toNat = 1 from rfl, msb_slice x hk]

/-- The four flag bits the spec builds from `N` and `Z`, sliced back out. -/
theorem flags_run (σ : St) (a b : BitVec 1) :
    (do
      let s ← getThe St
      let n ← Bits.slice (((⟨1, a⟩ : Bits).concat ⟨1, b⟩).concat (Bits.lit 2 0)) 3 1
      let z ← Bits.slice (((⟨1, a⟩ : Bits).concat ⟨1, b⟩).concat (Bits.lit 2 0)) 2 1
      let c ← Bits.slice (((⟨1, a⟩ : Bits).concat ⟨1, b⟩).concat (Bits.lit 2 0)) 1 1
      let v ← Bits.slice (((⟨1, a⟩ : Bits).concat ⟨1, b⟩).concat (Bits.lit 2 0)) 0 1
      modifyThe St (fun s' => { s' with PSTATE := { s.PSTATE with N := n, Z := z, C := c, V := v } }) : M Unit).run σ =
      .ok ((), { σ with PSTATE := { σ.PSTATE with N := ⟨1, a⟩, Z := ⟨1, b⟩, C := ⟨1, 0⟩, V := ⟨1, 0⟩ } }) := by
  have h1 : ∀ x : BitVec 1, x = 0 ∨ x = 1 := by decide
  rcases h1 a with rfl | rfl <;> rcases h1 b with rfl | rfl <;> rfl

theorem ands_cls (σ : St) (s : MachineData) (pc : Int64) (hrel : Rel ⟨s, pc⟩ σ)
    {w : RegWidth} (src : RegOrZr w) (rd : BitVec 5) (n : BitVec 1) (immr imms : BitVec 6) (m : BitVec w.bits)
    (hm : bitmaskImm w.bits n immr imms = some m) :
    (Cls.run .instr_ands_log_imm ⟨32, logImmWord (sfBit w) 3 n immr imms (zrField src) rd⟩).run σ =
      .ok ((), andsPost σ rd.toNat ((s.regs.getRegOrZr src &&& m).setWidth 64)
        (s.regs.getRegOrZr src &&& m).msb ((s.regs.getRegOrZr src &&& m) == 0)) := by
  obtain ⟨f1, f2, f3, f4, f5, f6, f7⟩ := fld (sfBit w) 3 n immr imms (zrField src) rd
  have hds : ((32 : Int) * 2 ^ (sfBit w).toNat) = (w.bits : Int) ∧ (w.bits = 32 ∨ w.bits = 64) := by
    cases w <;> decide
  have hund := undef_false n immr imms m hm
  obtain ⟨t, hdbm⟩ := dbm_run σ w.bits hds.2 n immr imms m hm
  have hu : ({ w := 5, v := zrField src } : Bits).UInt = ((zrField src).toNat : Int) := rfl
  have hd : ({ w := 5, v := rd } : Bits).UInt = (rd.toNat : Int) := rfl
  have hs : (shl 32 ({ w := 1, v := sfBit w } : Bits).UInt : M Int) = pure (w.bits : Int) := by
    simp [shl, Bits.UInt, hds.1]
  have hsl : (Asl.Int.slice 0 0 (w.bits : Int) : M Bits) = pure ⟨w.bits, 0⟩ := by cases w <;> rfl
  simp only [Cls.run, instr_ands_log_imm, bind_run]
  simp only [Int.reduceSub, Int.reduceAdd]
  simp (disch := decide) only [slice_word]
  simp only [Int.reduceToNat, f1, f2, f3, f4, f5, f6, f7, pure_run, Outcome.ok_bind']
  simp only [hund, Bool.false_eq_true, ite_false, pure_run, Outcome.ok_bind', hu, hd, hs, hsl, bind_run]
  rw [hdbm]
  simp only [Outcome.ok_bind', Bool.false_eq_true, ite_false, bind_run]
  rw [X_w_run σ s pc hrel src]
  simp only [Outcome.ok_bind', Bits.and, Bits.like, BitVec.setWidth_eq]
  generalize s.regs.getRegOrZr src &&& m = r
  have hw0 : 0 < w.bits := by cases w <;> decide
  have hz : ∀ σ', (IsZeroBit (w.bits : Int) ⟨w.bits, r⟩).run σ' =
      .ok (⟨1, if r == 0 then 1#1 else 0#1⟩, σ') := by
    intro σ'
    simp only [IsZeroBit, bind_run, isZero_run, Outcome.ok_bind', pure_run]
    cases r == 0 <;> rfl
  by_cases h31 : rd.toNat = 31
  · rw [show ((rd.toNat : Int)) = 31 by omega, Xw31_run σ _ (by omega)]
    simp only [Outcome.ok_bind', slice_msb w.bits hw0 r, pure_run, hz]
    have hf := flags_run σ (if r.msb then 1#1 else 0#1) (if r == 0 then 1#1 else 0#1)
    simp only [bind_run] at hf
    rw [hf]
    simp only [andsPost, h31, ite_true, bit]
    generalize r.msb = a; generalize (r == 0) = b
    cases a <;> cases b <;> rfl
  · rw [Xw_run σ rd.toNat (by omega) w.bits (by omega) _ rfl]
    simp only [Outcome.ok_bind', slice_msb w.bits hw0 r, pure_run, hz]
    have hf := flags_run { σ with «_R» := fun j => if j = rd.toNat then ⟨64, r.setWidth 64⟩ else σ._R j }
      (if r.msb then 1#1 else 0#1) (if r == 0 then 1#1 else 0#1)
    simp only [bind_run] at hf
    rw [hf]
    simp only [andsPost, h31, ite_false, bit, AddImm.St.setX']
    generalize r.msb = a; generalize (r == 0) = b
    cases a <;> cases b <;> rfl

/-- The state after `ANDS` and the PC's advance. -/
def andsArm (σ : St) (rd : Nat) (v : BitVec 64) (nf zf : Bool) : St :=
  { andsPost σ rd v nf zf with «_PC» := σ.«_PC».add (Bits.lit 64 4), krakenBranched := false }

theorem ands_arm (σ : St) (s : MachineData) (pc : Int64) (hrel : Rel ⟨s, pc⟩ σ)
    {w : RegWidth} (src : RegOrZr w) (rd : BitVec 5) (n : BitVec 1) (immr imms : BitVec 6) (m : BitVec w.bits)
    (hm : bitmaskImm w.bits n immr imms = some m) :
    Arm.run ⟨.instr_ands_log_imm, logImmWord (sfBit w) 3 n immr imms (zrField src) rd⟩ σ =
      .ok ((), andsArm σ rd.toNat ((s.regs.getRegOrZr src &&& m).setWidth 64)
        (s.regs.getRegOrZr src &&& m).msb ((s.regs.getRegOrZr src &&& m) == 0)) := by
  rw [arm_run_of ⟨.instr_ands_log_imm, logImmWord (sfBit w) 3 n immr imms (zrField src) rd⟩ σ _
    (matches_log _ _ _ _ _ _ _ _ (.inr (.inr (.inr ⟨rfl, rfl⟩))) (sf_n n immr imms m hm))
    (ands_cls _ s pc (rel_kb s pc σ hrel) src rd n immr imms m hm)]
  by_cases h : rd.toNat = 31 <;>
    simp only [andsArm, andsPost, h, ite_true, ite_false, AddImm.St.setX', Bool.false_eq_true] <;> rfl

theorem setRegOrZr_getXReg {w} (regs : Reg64s) (dst : RegOrZr w) (v : BitVec w.bits) (r : XReg) :
    (regs.setRegOrZr dst v).getXReg r =
      if dst.base = .reg r then UInt64.ofBitVec (v.setWidth 64) else regs.getXReg r := by
  obtain ⟨d, w⟩ := dst
  cases w <;> cases d <;> simp [Reg64s.setRegOrZr, Reg64s.setRegOrZr64, RegOrZr.base, getXReg_setXReg]
  all_goals first | (cases r <;> rfl) | (split <;> split <;> subst_vars <;> first | rfl | (exfalso; simp_all))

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

theorem rel_ands {w} (s : MachineData) (pc pc' : Int64) (σ : St) (hrel : Rel ⟨s, pc⟩ σ) (dst : RegOrZr w)
    (v : BitVec w.bits) (hpc : pc'.toBitVec = pc.toBitVec + 4) :
    Rel ⟨{ s with status := (StatusFlags.from_result v ⟨false, false⟩), regs := s.regs.setRegOrZr dst v }, pc'⟩
      (andsArm σ (zrField dst).toNat (v.setWidth 64) v.msb (v == 0)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hrel.memLow⟩
  · intro r
    simp only [andsArm, andsPost, setRegOrZr_getXReg]
    obtain ⟨d, _⟩ := dst
    cases d with
    | XZR =>
      have h31 : (zrField (RegOrZr.low .XZR w)).toNat = 31 := rfl
      simp only [h31, ite_true, RegOrZr.base, reduceCtorEq, ite_false]
      exact hrel.gpr r
    | reg x =>
      have hx : (zrField (RegOrZr.low (.reg x) w)).toNat = x.num := by
        rw [zrField_toNat]; rfl
      have := XReg.num_lt x
      simp only [hx, show x.num ≠ 31 by omega, ite_false, AddImm.St.setX', RegOrZr.base]
      by_cases hd : x = r
      · subst hd; simp [bits64]
      · have : ((r.num : Nat) : Int) ≠ ((x.num : Nat) : Int) := by
          intro h; exact hd (XReg.num_inj.mp (by omega)).symm
        simp [hd, this, hrel.gpr r]
  · simp only [andsArm, andsPost, setRegOrZr_SP]; split <;> simp [AddImm.St.setX', hrel.sp]
  · simp only [andsArm, andsPost]; rfl
  · simp only [andsArm, andsPost]; rfl
  · simp only [andsArm, andsPost]; rfl
  · simp only [andsArm, andsPost]; rfl
  · simp only [andsArm, andsPost, Asl.Bits.add, Asl.Bits.lit, Asl.Bits.like, hpc]
    rw [hrel.pc]; rfl
  · simp only [andsArm, andsPost]; split <;> exact hrel.mem

theorem kraken_ands [Kraken.Labels] {w : RegWidth} (dst src : RegOrZr w) (c : ConstExpr)
    (s : MachineData) (p : Std.Rco Int64) (post : MachineState → Prop) :
    (KrakenASL.Kraken.run ⟨w, .ANDS_i dst src c⟩ s p).All post ↔
      post ⟨{ s with status := (StatusFlags.from_result (s.regs.getRegOrZr src &&&
          BitVec.ofInt w.bits (c.interp! p).toInt) ⟨false, false⟩), regs := (s.regs.setRegOrZr dst
          (s.regs.getRegOrZr src &&& BitVec.ofInt w.bits (c.interp! p).toInt)) }, p.upper⟩ := by
  simp [KrakenASL.Kraken.run, Instr.interp, Operation.interp, MachineData.setRegOrZr, Kraken.Effects.All]

theorem ands_matches_of [Kraken.Labels] {w : RegWidth} (dst src : RegOrZr w) (c : ConstExpr) (p : Std.Rco Int64)
    (e : Enc) (he : e ∈ encode ⟨w, .ANDS_i dst src c⟩ (·.interp! p)) :
    SoundForAnyPC ⟨w, .ANDS_i dst src c⟩ e p ∧ CompleteForAnyPC ⟨w, .ANDS_i dst src c⟩ e p := by
  obtain ⟨n, immr, imms, hm, rfl⟩ := encode_log he
  have hpc : ∀ (p : Std.Rco Int64), p.upper = p.lower + 4 → p.upper.toBitVec = p.lower.toBitVec + 4 := by
    intro p h; rw [h]; simp
  constructor
  · intro s σ post hs hkr
    rw [kraken_ands] at hkr
    rw [ands_arm σ s p.lower hs.rel src _ n immr imms _ hm]
    exact ⟨hs.inv.of_fixed (by unfold andsArm andsPost; split <;> rfl),
      by unfold andsArm andsPost; split <;> rfl, by unfold andsArm andsPost; split <;> rfl, _,
      rel_ands s p.lower p.upper σ hs.rel dst _ (hpc p hs.len), hkr⟩
  · intro s σ post hs harm
    rw [ands_arm σ s p.lower hs.rel src _ n immr imms _ hm] at harm
    rw [kraken_ands]
    exact harm _ (rel_ands s p.lower p.upper σ hs.rel dst _ (hpc p hs.len))

/-! ## The theorems -/

theorem and_imm_matches {w} (dst : RegOrSp w) (src : RegOrZr w) (c : ConstExpr) : MatchesASLAnyPC ⟨w, .AND_i dst src c⟩ :=
  ⟨fun _ p e he => (log_matches_of _ dst src c .instr_and_log_imm 0 (· &&& ·)
      (.inl ⟨rfl, .inl ⟨rfl, rfl, rfl⟩, rfl⟩) p e he).1,
    fun _ _ p e he => (log_matches_of _ dst src c .instr_and_log_imm 0 (· &&& ·)
      (.inl ⟨rfl, .inl ⟨rfl, rfl, rfl⟩, rfl⟩) p e he).2⟩

theorem orr_imm_matches {w} (dst : RegOrSp w) (src : RegOrZr w) (c : ConstExpr) : MatchesASLAnyPC ⟨w, .ORR_i dst src c⟩ :=
  ⟨fun _ p e he => (log_matches_of _ dst src c .instr_orr_log_imm 1 (· ||| ·)
      (.inr (.inl ⟨rfl, .inr (.inl ⟨rfl, rfl, rfl⟩), rfl⟩)) p e he).1,
    fun _ _ p e he => (log_matches_of _ dst src c .instr_orr_log_imm 1 (· ||| ·)
      (.inr (.inl ⟨rfl, .inr (.inl ⟨rfl, rfl, rfl⟩), rfl⟩)) p e he).2⟩

theorem eor_imm_matches {w} (dst : RegOrSp w) (src : RegOrZr w) (c : ConstExpr) : MatchesASLAnyPC ⟨w, .EOR_i dst src c⟩ :=
  ⟨fun _ p e he => (log_matches_of _ dst src c .instr_eor_log_imm 2 (· ^^^ ·)
      (.inr (.inr ⟨rfl, .inr (.inr ⟨rfl, rfl, rfl⟩), rfl⟩)) p e he).1,
    fun _ _ p e he => (log_matches_of _ dst src c .instr_eor_log_imm 2 (· ^^^ ·)
      (.inr (.inr ⟨rfl, .inr (.inr ⟨rfl, rfl, rfl⟩), rfl⟩)) p e he).2⟩

theorem ands_imm_matches {w} (dst src : RegOrZr w) (c : ConstExpr) : MatchesASLAnyPC ⟨w, .ANDS_i dst src c⟩ :=
  ⟨fun _ p e he => (ands_matches_of dst src c p e he).1, fun _ _ p e he => (ands_matches_of dst src c p e he).2⟩

end KrakenASL.Proofs.Logic
