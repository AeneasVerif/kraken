module

public import KrakenSDM.Proofs.Jcc
public import KrakenSDM.Proofs.AddrExpr

/-!
# `nop`

Soundness and completeness of Kraken's `nop n` against the interim spec `interim/NOP.xml` (Intel
has not published NOP yet: https://github.com/intel/SDM/issues/11), for every length the encoder
emits: one instruction of 1 to 11 bytes (`nopRows`), `90`, `66 90`, or `0F 1F /0` with a memory
operand that is never accessed (after `66`, `66 2E` or `66 66 2E` for 9 to 11 bytes). Both sides only move on to the end of the instruction: the spec's
`NOP_90` form sets `Next_IP` to it, and its `NOP_MEMv_0F1F` form computes it with
`Effective_Address` (`nopMem_step`, one case per operand shape in `nopShapes`).
-/

@[expose] public section

namespace KrakenSDM.Spec

/-- The state after a step that only moves on to `v`. -/
def nopPost (σ : St) (v : BitVec 64) : St := { resetStep σ with nextIp := v, rip := v }

/-- The spec's `NOP_90` without `REX.B` (and without `F2`/`F3`, which the encoder never emits): it
only sets `Next_IP` to the end of the instruction. -/
theorem nop90_run (e : Enc) (pc : BitVec 64) (σ : St) (hf : e.form = .NOP_90) (hB : e.fields.rexB = 0)
    (hrep : e.fields.rep = none) :
    Sdm.runAt e pc σ = .ok ((), nopPost σ (pc + BitVec.ofNat 64 e.ipOffset)) := by
  have hc : Logic.not (Logic.and (Logic.and (IsaEq.eq (e.decode pc σ.ds).context.rep_prefix 0)
      (IsaEq.eq (e.decode pc σ.ds).context.rex_b3 (Isa.bv 1 0)))
      (IsaEq.eq (e.decode pc σ.ds).context.rex_b4 (Isa.bv 1 0))) = false := by
    simp only [Enc.decode, Enc.context, Fields.repByte, hB, hrep]; rfl
  simp only [Sdm.runAt, step, hf, FormName.run_NOP_90, Form.NOP_90, hc, Bool.false_eq_true, ite_false, run_bind,
    run_Branch_Taken_write, run_modify, Outcome.bind, cond_LockPrefix_run]
  rfl

/-- The spec's `NOP_MEMv_0F1F`: it computes where the instruction ends with `Effective_Address`, and
only sets `Next_IP` there. -/
theorem nopMem_run (e : Enc) (pc : BitVec 64) (σ : St) (hf : e.form = .NOP_MEMv_0F1F) (md rm : Nat)
    (hm : e.fields.modrm = some (md, 0, rm)) (hrep : e.fields.rep = none) (ea nip : BitVec 64) (seg : Segment) (r u : Bool)
    (hea : (Effective_Address 64 (e.context σ.ds) (Isa.bv 2 md) (Isa.bv 3 rm) 1
      ⟨64, pc + BitVec.ofNat 64 e.ipOffset⟩).run (resetStep σ) =
        .ok ((⟨64, ea⟩, seg, ⟨64, nip⟩, r, u), resetStep σ)) :
    Sdm.runAt e pc σ = .ok ((), nopPost σ nip) := by
  have hmod : (e.decode pc σ.ds).mod = Isa.bv 2 md := by simp [Enc.decode, hm]
  have hrm : (e.decode pc σ.ds).rm = Isa.bv 3 rm := by simp [Enc.decode, hm]
  have has : (e.decode pc σ.ds).address_size = 64 := rfl
  have hctx : (e.decode pc σ.ds).context = e.context σ.ds := rfl
  have hip : (e.decode pc σ.ds).ip = ⟨64, pc + BitVec.ofNat 64 e.ipOffset⟩ := rfl
  have hc : Logic.not (IsaEq.eq (e.context σ.ds).rep_prefix 0) = false := by
    simp only [Enc.context, Fields.repByte, hrep]; rfl
  simp only [Sdm.runAt, step, hf, FormName.run_NOP_MEMv_0F1F, Form.NOP_MEMv_0F1F, hmod, hrm, has, hctx, hip, hc,
    Bool.false_eq_true, ite_false, run_bind,
    run_Branch_Taken_write, run_modify, Outcome.bind]
  rw [show ({ σ with branchTaken := false, defaultErrorCode := 0 } : St) = resetStep σ from rfl, hea]
  simp only [Outcome.bind, cond_LockPrefix_run]
  rfl

/-- A zero 8-bit displacement. -/
theorem dispAt8_zero (σ : St) (ip : BitVec 64) (hf : (Mem_Fetch ⟨64, ip⟩ 8).run σ = .ok (⟨8, 0#8⟩, σ)) :
    DispAt σ 1 1 ip 0 1 := Or.inr (Or.inl ⟨rfl, rfl, 0#8, hf, rfl⟩)

/-- A zero 32-bit displacement. -/
theorem dispAt32_zero (σ : St) (ip : BitVec 64) (hf : (Mem_Fetch ⟨64, ip⟩ 32).run σ = .ok (⟨32, 0#32⟩, σ)) :
    DispAt σ 1 2 ip 0 4 := Or.inr (Or.inr ⟨rfl, rfl, 0#32, hf, rfl⟩)

/-- `size` bits of zeros at offset `k` of a placed encoding. -/
theorem fetch_zeros (e : Enc) (p : Std.Rco Int64) (σ : St) (h : Inv σ) (hp : Placed e p σ)
    (hrip : σ.rip = p.lower.toBitVec) (k : Nat) (size : Nat) (hs : size = 8 ∨ size = 32)
    (hk : k + size / 8 ≤ e.bytes.length) (h15 : k + size / 8 ≤ 15)
    (hz : (e.bytes.drop k).take (size / 8) = List.replicate (size / 8) 0) :
    (Mem_Fetch ⟨64, p.lower.toBitVec + BitVec.ofNat 64 k⟩ (size : Int)).run σ = .ok (⟨size, 0#size⟩, σ) := by
  have h8 : ((size : Int) / 8).toNat = size / 8 := by omega
  have hf := fetch_placed e p σ h hp hrip k size (by rw [h8]; exact hk) (by rw [h8]; exact h15)
  rw [hf, h8, hz]
  rcases hs with rfl | rfl <;> rfl

/-- The memory operand of a multi-byte NOP (`nopRows`): `mod`, `r/m` and SIB/displacement bytes. -/
def nopShapes : List (Nat × Nat × List UInt8) :=
  [(0, 0, []), (1, 0, [0]), (1, 4, [0, 0]), (2, 0, [0, 0, 0, 0]), (2, 4, [0, 0, 0, 0, 0])]

/-- The spec's step for a `0F 1F /0` NOP whose memory operand is one of `nopShapes`, placed at `p`:
it moves on to `p.upper`. -/
theorem nopMem_step (e : Enc) (p : Std.Rco Int64) (s : MachineData) (σ : St) (hinv : Inv σ)
    (hrel : Rel ⟨s, p.lower⟩ σ) (hp : Placed e p σ) (hf : e.form = .NOP_MEMv_0F1F) (md rm : Nat)
    (hm : e.fields.modrm = some (md, 0, rm)) (hB : e.fields.rexB = 0) (hX : e.fields.rexX = 0) (hrep : e.fields.rep = none)
    (tail : List UInt8) (hdrop : e.bytes.drop e.ipOffset = tail) (hlen : e.bytes.length = e.ipOffset + tail.length)
    (h15 : e.bytes.length ≤ 15) (hshape : (md, rm, tail) ∈ nopShapes) :
    Sdm.runAt e p.lower.toBitVec σ = .ok ((), nopPost σ p.upper.toBitVec) := by
  have hσ := Inv_resetStep σ hinv
  have hp' : Placed e p (resetStep σ) := ⟨hp.1, hp.2, hp.3⟩
  have hrip : (resetStep σ).rip = p.lower.toBitVec := hrel.pc
  have hb3 : (e.context σ.ds).rex_b3 = Isa.bv 1 (Reg64.rax.num / 8) := by simp [Enc.context, hB]; rfl
  have hx3 : (e.context σ.ds).rex_x3 = Isa.bv 1 (ixNum (some Reg64.rax) / 8) := by simp [Enc.context, hX]; rfl
  have hup : p.upper.toBitVec = p.lower.toBitVec + BitVec.ofNat 64 e.ipOffset + BitVec.ofNat 64 tail.length := by
    rw [hp.len, hlen, ofs_add]
  have hz : ∀ j m, (e.bytes.drop (e.ipOffset + j)).take m = (tail.drop j).take m := by
    intro j m; rw [← List.drop_drop, hdrop]
  simp only [nopShapes, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hshape
  rcases hshape with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
    simp only [List.length_cons, List.length_nil] at hlen hup
  · have hE := Effective_Address_rm_run _ hσ (e.context σ.ds) .rax rfl hb3 (by decide) (N := 1) 0
      (p.lower.toBitVec + BitVec.ofNat 64 e.ipOffset) 0 0 (Or.inl ⟨rfl, rfl, rfl⟩ : DispAt _ 1 0 _ 0 0) (by decide)
    rw [nopMem_run e _ σ hf 0 0 hm hrep _ _ _ _ _ hE, hup]
  · have hd := fetch_zeros e p _ hσ hp' hrip (e.ipOffset + 0) 8 (.inl rfl) (by omega) (by omega) (hz 0 1)
    have hE := Effective_Address_rm_run _ hσ (e.context σ.ds) .rax rfl hb3 (by decide) 1
      (p.lower.toBitVec + BitVec.ofNat 64 e.ipOffset) 0 1 (dispAt8_zero _ _ hd) (by decide)
    rw [nopMem_run e _ σ hf 1 0 hm hrep _ _ _ _ _ hE, hup]
  · have hsib := fetch_zeros e p _ hσ hp' hrip (e.ipOffset + 0) 8 (.inl rfl) (by omega) (by omega) (hz 0 1)
    have hd := fetch_zeros e p _ hσ hp' hrip (e.ipOffset + 1) 8 (.inl rfl) (by omega) (by omega) (hz 1 1)
    rw [← ofs_add] at hd
    have hR := Read_SIB_run _ hσ (e.context σ.ds) .rax (some .rax) 0 (by decide) rfl hb3 rfl hx3 (by decide) 1
      (p.lower.toBitVec + BitVec.ofNat 64 e.ipOffset) 0 1 (dispAt8_zero _ _ hd) (by decide) hsib
    have hE := Effective_Address_sib_run _ _ 1 (by decide) _ _ _ _ _ _ _ hR
    rw [nopMem_run e _ σ hf 1 4 hm hrep _ _ _ _ _ hE, hup]
  · have hd := fetch_zeros e p _ hσ hp' hrip (e.ipOffset + 0) 32 (.inr rfl) (by omega) (by omega) (hz 0 4)
    have hE := Effective_Address_rm_run _ hσ (e.context σ.ds) .rax rfl hb3 (by decide) 2
      (p.lower.toBitVec + BitVec.ofNat 64 e.ipOffset) 0 4 (dispAt32_zero _ _ hd) (by decide)
    rw [nopMem_run e _ σ hf 2 0 hm hrep _ _ _ _ _ hE, hup]
  · have hsib := fetch_zeros e p _ hσ hp' hrip (e.ipOffset + 0) 8 (.inl rfl) (by omega) (by omega) (hz 0 1)
    have hd := fetch_zeros e p _ hσ hp' hrip (e.ipOffset + 1) 32 (.inr rfl) (by omega) (by omega) (hz 1 4)
    rw [← ofs_add] at hd
    have hR := Read_SIB_run _ hσ (e.context σ.ds) .rax (some .rax) 0 (by decide) rfl hb3 rfl hx3 (by decide) 2
      (p.lower.toBitVec + BitVec.ofNat 64 e.ipOffset) 0 4 (dispAt32_zero _ _ hd) (by decide) hsib
    have hE := Effective_Address_sib_run _ _ 2 (by decide) _ _ _ _ _ _ _ hR
    rw [nopMem_run e _ σ hf 2 4 hm hrep _ _ _ _ _ hE, hup]

/-- The spec's step for every encoding of `nop n`: it moves on to the end of the instruction. -/
theorem nop_step [Labels] (w : Width) (n : Nat) (p : Std.Rco Int64) (choice : Nat) (e : Enc)
    (he : encode (.regular .W64 w (.nop n)) choice (·.interp! p) = some e) (s : MachineData) (σ : St)
    (hs : Setting e s p σ) : Sdm.runAt e p.lower.toBitVec σ = .ok ((), nopPost σ p.upper.toBitVec) := by
  obtain ⟨hinv, hrel, hp⟩ := hs
  have hlen := hp.len
  obtain ⟨r, hr, wide, hm⟩ := mem_encodings (mem_of_encode he)
  simp only [instr_eqns, nopRows] at hr
  split at hr <;> simp only [List.mem_singleton, List.not_mem_nil] at hr <;> subst hr <;>
    simp [Row.encode, row0, formRow, FormName.opcodeBytes, FormName.digits, FormEncoding.sizeFor,
      form_encoding, escOf, Place.apply, Fields.finish, Fields.rex?, Fields.pre, SegPrefix.byte, Row.withPre,
      List.foldlM] at hm <;> subst hm
  · rw [nop90_run _ _ _ rfl rfl rfl, hlen]; rfl
  · rw [nop90_run _ _ _ rfl rfl rfl, hlen]; rfl
  all_goals exact nopMem_step _ p s σ hinv hrel hp rfl _ _ rfl rfl rfl rfl _ rfl rfl (by decide) (by decide)

/-- Kraken's `nop n` matches Intel's spec (the interim `NOP.xml`), for every length: one
instruction of 1 to 11 bytes; other lengths are not one instruction and have no encoding. -/
theorem nop_matches (w : Width) (n : Nat) : MatchesSDM (.regular .W64 w (.nop n)) :=
  matches_of_step _ fun p choice e he s σ hs => by
    have hrun := nop_step w n p choice e he s σ hs
    obtain ⟨hinv, hrel, _⟩ := hs
    have hok := jccNext_ok σ s p hinv hrel
    exact ⟨false, fun _ => nopPost σ p.upper.toBitVec, fun _ => ⟨s, p.upper⟩,
      by rw [hrun]; exact Outcome.picks_ok false fun _ => ((), nopPost σ p.upper.toBitVec),
      fun _ => ⟨hok.1, rfl, hok.2⟩, fun _ => Iff.rfl⟩

/-- `nop n`'s one encoding is `n` bytes, wherever it is. -/
theorem nop_placeable (w : Width) (n : Nat) : Placeable (.regular .W64 w (.nop n)) :=
  placeable_of_noMem _ (nopRows n) (fun _ => rfl) fun r hr => by
    rcases n with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | n <;>
      simp only [nopRows, List.mem_singleton, List.not_mem_nil] at hr <;> subst hr <;>
      (try simp only [row0, Row.withPre]) <;> exact formRow_noMem _ _ _ _ rfl

end KrakenSDM.Spec
