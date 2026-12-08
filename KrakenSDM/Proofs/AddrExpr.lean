module

public import KrakenSDM.Proofs.Add
public import KrakenSDM.Proofs.Value

/-!
# Memory operands (layer L2)

One lemma for every memory operand in scope (`AddrExpr.inScope`), at 64-bit address size: a base
register with or without an index (with a SIB byte when there is an index or the base is `rsp` or
`r12`), no base (a SIB byte with base `101` and a 32-bit displacement, `ea_nobase`), or `rip`, with
any displacement whose value fits in 32 bits, labels included. `ea_mem`: for
the bytes `memFields` gives, the spec's `Effective_Address` (and `Handle_RIP_Relative_Address`)
computes `memAddr`. `interp_addr`: Kraken's `AddrExpr.interp` computes the same `memAddr`. Every
memory form's proof goes through these two. For EVEX forms, whose 8-bit displacement is scaled by
the form's `disp8n` (`memFieldsN`), `ea_memN` and `ea_mem_atN` give the same with `EAIsN`; `ea_mem`
and `ea_mem_at` are their unscaled case (`memFieldsN_one`).
-/

@[expose] public section

namespace KrakenSDM.Spec

def DispAt (σ : St) (N : Int) (md : Nat) (ip disp : BitVec 64) (n : Nat) : Prop :=
  (md = 0 ∧ disp = 0 ∧ n = 0) ∨
  (md = 1 ∧ n = 1 ∧ ∃ x : BitVec 8, (Mem_Fetch ⟨64, ip⟩ 8).run σ = .ok (⟨8, x⟩, σ) ∧
    disp = x.signExtend 64 * BitVec.ofInt 64 N) ∨
  (md = 2 ∧ n = 4 ∧ ∃ x : BitVec 32, (Mem_Fetch ⟨64, ip⟩ 32).run σ = .ok (⟨32, x⟩, σ) ∧ disp = x.signExtend 64)

/-- The value of the index register `ix` (none: `rsp`'s slot, no index). -/
def ixVal (σ : St) : Option Reg64 → BitVec 64 | some r => σ.gpr r.fin | none => 0
def ixNum : Option Reg64 → Nat | some r => r.num | none => 4


theorem idx_eq_bv (r : Reg64) (k : Nat) (hk : k < 32) : idx r = Isa.bv 5 k ↔ r.num = k := by
  rw [idx_eq]; show Isa.bv 5 r.num = _ ↔ _
  exact bv_eq_iff 5 _ _ (by have := Reg64.num_lt r; omega) hk

theorem matchMask_idx (r : Reg64) : Isa.matchMask (idx r) "xx101" = decide (r.num % 8 = 5) := by
  cases r <;> rfl

theorem pow_scale (sc : Nat) (hsc : sc < 4) : Isa.pow 2 (Isa.Unsigned (Isa.bv 2 sc)) = 2 ^ sc := by
  simp only [Isa.bv, Isa.Unsigned_mk, Isa.pow, checked_eq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show sc < 2 ^ 2 by omega)]
  simp

theorem Read_SIB_run (σ : St) (h : Inv σ) (ctx : Instruction_Context) (b : Reg64) (ix : Option Reg64)
    (sc : Nat) (hsc : sc < 4)
    (hb4 : ctx.rex_b4 = Isa.bv 1 0) (hb3 : ctx.rex_b3 = Isa.bv 1 (b.num / 8))
    (hx4 : ctx.rex_x4 = Isa.bv 1 0) (hx3 : ctx.rex_x3 = Isa.bv 1 (ixNum ix / 8))
    (hix : ix ≠ some .rsp) {N : Int} (md : Nat) (ip disp : BitVec 64) (n : Nat) (hd : DispAt σ N md (ip + 1#64) disp n)
    (h5 : md = 0 → b.num % 8 ≠ 5)
    (hfetch : (Mem_Fetch ⟨64, ip⟩ 8).run σ = .ok (⟨8, (modrmByte sc (ixNum ix % 8) (b.num % 8)).toBitVec⟩, σ)) :
    (Read_SIB ctx (Isa.bv 2 md) N ⟨64, ip⟩).run σ =
      .ok ((Get_Effective_Segment ctx (if b.num = 4 ∨ b.num = 5 then σ.ss else σ.ds), ⟨64, σ.gpr b.fin + disp⟩,
        ⟨64, ixVal σ ix⟩, 2 ^ sc, ⟨64, ip + BitVec.ofNat 64 (1 + n)⟩, decide (b = .rsp)), σ) := by
  have hi8 : ixNum ix % 8 < 8 := Nat.mod_lt _ (by decide)
  have hb8 : b.num % 8 < 8 := Nat.mod_lt _ (by decide)
  obtain ⟨s6, s3, s0⟩ := modrm_slices sc (ixNum ix % 8) (b.num % 8) hsc hi8 hb8
  have hR := Read_GPR_run σ h.longMode.2 h.cs64
  have hb5 : b.num = 4 ∨ b.num = 5 ↔ (b.num = 4 ∨ b.num = 5) := Iff.rfl
  simp only [Read_SIB, run_bind, hfetch, Outcome.bind, s6, s3, s0, hb4, hb3, hx4, hx3, idx_bits, hR, slice_full64,
    IsaEq.eq_bits, idx_eq_bv b 4 (by decide), idx_eq_bv b 5 (by decide), matchMask_idx, pow_scale sc hsc]
  have hip : ∀ k : Nat, (⟨64, ip⟩ : Bits) + (k : Int) = ⟨64, ip + BitVec.ofNat 64 k⟩ := bits64_add ip
  have hip1 : ∀ k : Nat, (⟨64, ip⟩ : Bits) + (1 : Int) + ((k : Nat) : Int) = ⟨64, ip + BitVec.ofNat 64 (1 + k)⟩ := by
    intro k; rw [bits_add_add, show (1 : Int) + (k : Int) = ((1 + k : Nat) : Int) by omega, hip]
  have hix' : ∀ r : Reg64, ix = some r → r.num ≠ 4 := by
    intro r hr h4; subst hr; cases r <;> simp_all [Reg64.num]
  have hmd3 : ∀ k, k < 3 → (Isa.bv 2 k = Isa.bv 2 3 ↔ False) := by
    intro k hk; rw [bv_eq_iff 2 _ _ (by have : (2:Nat)^2 = 4 := rfl; omega) (by decide)]; simp; omega
  unfold DispAt at hd
  have hn4 : (Isa.bv 1 0 ++ Isa.bv 1 (4 / 8) ++ Isa.bv 3 (4 % 8) = Isa.bv 5 4) = True := by
    simp only [eq_iff_iff, iff_true]; decide
  have hixr : ∀ r : Reg64, ix = some r → (r.num = 4) = False := fun r hr => eq_false (hix' r hr)
  have e1 : (⟨64, ip⟩ : Bits) + (1 : Int) = ⟨64, ip + 1#64⟩ := rfl
  have e2 : (⟨64, ip⟩ : Bits) + (2 : Int) = ⟨64, ip + 2#64⟩ := rfl
  have e5 : (⟨64, ip + 1#64⟩ : Bits) + (4 : Int) = ⟨64, ip + 5#64⟩ := by
    show (⟨64, ip + 1#64 + BitVec.ofInt 64 4⟩ : Bits) = _; rw [BitVec.add_assoc]; rfl
  have hz : Isa.Zero 64 = ⟨64, 0#64⟩ := rfl
  have hrsp : decide (b.num = 4) = decide (b = .rsp) := by cases b <;> rfl
  have hm1 : ∀ a v : BitVec 64, (⟨64, a⟩ : Bits) + (⟨64, v⟩ : Bits) * (1 : Int) = ⟨64, a + v⟩ := by
    intro a v; show (⟨64, a + (v * BitVec.ofInt 64 1).setWidth 64⟩ : Bits) = _; simp
  have hse : ∀ {k} (x : BitVec k), Isa.Sign_Extend ⟨k, x⟩ 64 = ⟨64, x.signExtend 64⟩ := fun _ => rfl
  have hmN : ∀ a v : BitVec 64, (⟨64, a⟩ : Bits) + (⟨64, v⟩ : Bits) * N = ⟨64, a + v * BitVec.ofInt 64 N⟩ := by
    intro a v; show (⟨64, a + (v * BitVec.ofInt 64 N).setWidth 64⟩ : Bits) = _; simp
  rcases hd with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, x, hf, rfl⟩ | ⟨rfl, rfl, x, hf, rfl⟩ <;>
  rcases ix with _ | r <;>
  (try rw [e1] at hf) <;>
  simp only [ixNum, ixVal, idx_bits, Logic.or, Isa.assert, hmd3 0 (by decide), hmd3 1 (by decide), hmd3 2 (by decide),
    bv_eq_iff 2 1 0 (by decide) (by decide), bv_eq_iff 2 2 0 (by decide) (by decide), bv_eq_iff 2 2 1 (by decide) (by decide),
    hn4, idx_eq_bv _ 4 (by decide)] <;>
  simp [SS, DS, h5, hmN] <;>
  (try simp only [hixr _ rfl]) <;>
  by_cases hbb : b.num = 4 ∨ b.num = 5 <;>
  simp [*]

/-- The spec's `Read_SIB` for a SIB byte with base field `101` (and REX.B clear) at `mod = 00`: no
base, and a 32-bit displacement after the SIB byte, in `DS`. -/
theorem Read_SIB_nobase_run (σ : St) (h : Inv σ) (ctx : Instruction_Context) (ix : Option Reg64)
    (sc : Nat) (hsc : sc < 4)
    (hb4 : ctx.rex_b4 = Isa.bv 1 0) (hb3 : ctx.rex_b3 = Isa.bv 1 (Reg64.rbp.num / 8))
    (hx4 : ctx.rex_x4 = Isa.bv 1 0) (hx3 : ctx.rex_x3 = Isa.bv 1 (ixNum ix / 8))
    (hix : ix ≠ some .rsp) {N : Int} (ip : BitVec 64) (x : BitVec 32)
    (hfetch : (Mem_Fetch ⟨64, ip⟩ 8).run σ = .ok (⟨8, (modrmByte sc (ixNum ix % 8) 5).toBitVec⟩, σ))
    (hd : (Mem_Fetch ⟨64, ip + 1#64⟩ 32).run σ = .ok (⟨32, x⟩, σ)) :
    (Read_SIB ctx (Isa.bv 2 0) N ⟨64, ip⟩).run σ =
      .ok ((Get_Effective_Segment ctx σ.ds, ⟨64, x.signExtend 64⟩, ⟨64, ixVal σ ix⟩, 2 ^ sc,
        ⟨64, ip + 5#64⟩, false), σ) := by
  have hix' : ∀ r : Reg64, ix = some r → (r.num = 4) = False := by
    intro r hr; subst hr; apply eq_false; intro h4; cases r <;> first | exact hix rfl | simp [Reg64.num] at h4
  have hi8 : ixNum ix % 8 < 8 := Nat.mod_lt _ (by decide)
  obtain ⟨s6, s3, s0⟩ := modrm_slices sc (ixNum ix % 8) 5 hsc hi8 (by decide)
  have s0' : Sliceable.slice (⟨8, (modrmByte sc (ixNum ix % 8) 5).toBitVec⟩ : Bits) 0 3 = Isa.bv 3 (Reg64.rbp.num % 8) := s0
  have hR := Read_GPR_run σ h.longMode.2 h.cs64
  simp only [Read_SIB, run_bind, hfetch, Outcome.bind, s6, s3, s0', hb4, hb3, hx4, hx3, idx_bits, hR, slice_full64,
    IsaEq.eq_bits, idx_eq_bv Reg64.rbp 4 (by decide), idx_eq_bv Reg64.rbp 5 (by decide), matchMask_idx,
    pow_scale sc hsc]
  have e1 : (⟨64, ip⟩ : Bits) + (1 : Int) = ⟨64, ip + 1#64⟩ := rfl
  have e5 : (⟨64, ip⟩ : Bits) + (5 : Int) = ⟨64, ip + 5#64⟩ := rfl
  have hz : Isa.Zero 64 = ⟨64, 0#64⟩ := rfl
  have hse : ∀ {k} (x : BitVec k), Isa.Sign_Extend ⟨k, x⟩ 64 = ⟨64, x.signExtend 64⟩ := fun _ => rfl
  have hn4 : (Isa.bv 1 0 ++ Isa.bv 1 (4 / 8) ++ Isa.bv 3 (4 % 8) = Isa.bv 5 4) = True := by
    simp only [eq_iff_iff, iff_true]; decide
  have hr5 : Reg64.rbp.num = 5 := rfl
  rcases ix with _ | r <;>
  simp only [ixNum, ixVal, idx_bits, Isa.assert, hn4, idx_eq_bv _ 4 (by decide), e1, e5, hz, hse, hr5,
    bv_eq_iff 2 0 3 (by decide) (by decide)] <;>
  (try simp only [hix' _ rfl]) <;>
  simp [SS, DS, hd, hR, Logic.or, liftM, Outcome.bind]

theorem Effective_Address_sib_runA (σ : St) (ctx : Instruction_Context) (aw : Width) (haw : AddrW aw)
    (md : Nat) (hmd : md < 3) (ip : BitVec 64)
    (seg : Segment) (base index nip : BitVec 64) (scale : Int) (u : Bool) {N : Int}
    (hsib : (Read_SIB ctx (Isa.bv 2 md) N ⟨64, ip⟩).run σ =
      .ok ((seg, ⟨64, base⟩, ⟨64, index⟩, scale, ⟨64, nip⟩, u), σ)) :
    (Effective_Address aw.bits ctx (Isa.bv 2 md) (Isa.bv 3 4) N ⟨64, ip⟩).run σ =
      .ok ((⟨64, base + index * BitVec.ofInt 64 scale⟩, Get_Effective_Segment ctx seg, ⟨64, nip⟩, false, u), σ) := by
  have h3 : (Isa.bv 2 md = Isa.bv 2 3) ↔ False := by
    rw [bv_eq_iff 2 _ _ (by have : (2:Nat)^2 = 4 := rfl; omega) (by decide)]; simp; omega
  have hm : (⟨64, index⟩ : Bits) * scale = ⟨64, index * BitVec.ofInt 64 scale⟩ := rfl
  have ha : (⟨64, base⟩ : Bits) + (⟨64, index * BitVec.ofInt 64 scale⟩ : Bits) =
      ⟨64, base + index * BitVec.ofInt 64 scale⟩ := by
    show (⟨64, base + (index * BitVec.ofInt 64 scale).setWidth 64⟩ : Bits) = _; simp
  simp only [Effective_Address, haw.not16, Bool.false_eq_true, ite_false, IsaEq.eq_bits, h3, decide_false,
    Bool.not_false, Isa.assert, ite_true, decide_true, run_bind]
  simp [liftM, hsib, hm, ha, Outcome.bind]

theorem Effective_Address_sib_run (σ : St) (ctx : Instruction_Context) (md : Nat) (hmd : md < 3) (ip : BitVec 64)
    (seg : Segment) (base index nip : BitVec 64) (scale : Int) (u : Bool) {N : Int}
    (hsib : (Read_SIB ctx (Isa.bv 2 md) N ⟨64, ip⟩).run σ =
      .ok ((seg, ⟨64, base⟩, ⟨64, index⟩, scale, ⟨64, nip⟩, u), σ)) :
    (Effective_Address 64 ctx (Isa.bv 2 md) (Isa.bv 3 4) N ⟨64, ip⟩).run σ =
      .ok ((⟨64, base + index * BitVec.ofInt 64 scale⟩, Get_Effective_Segment ctx seg, ⟨64, nip⟩, false, u), σ) :=
  Effective_Address_sib_runA σ ctx .W64 (Or.inr rfl) md hmd ip seg base index nip scale u hsib

theorem Effective_Address_rip_runA (σ : St) (ctx : Instruction_Context) (aw : Width) (haw : AddrW aw)
    (hm : ctx.is_mode64 = true)
    (ip : BitVec 64) (x : BitVec 32) (hf : (Mem_Fetch ⟨64, ip⟩ 32).run σ = .ok (⟨32, x⟩, σ)) (N : Int) :
    (Effective_Address aw.bits ctx (Isa.bv 2 0) (Isa.bv 3 5) N ⟨64, ip⟩).run σ =
      .ok ((⟨64, x.signExtend 64⟩, Get_Effective_Segment ctx σ.ds, ⟨64, ip + 4#64⟩, true, false), σ) := by
  simp only [Effective_Address, haw.not16, Bool.false_eq_true, ite_false, IsaEq.eq_bits, Isa.assert, Logic.and_bool,
    bv_eq_iff 2 0 3 (by decide) (by decide), bv_eq_iff 3 5 4 (by decide) (by decide), decide_true,
    ite_true, Bool.and_self, run_bind, hm]
  simp [DS, liftM, hf, Outcome.bind]
  exact ⟨rfl, rfl⟩

theorem Effective_Address_rip_run (σ : St) (ctx : Instruction_Context) (hm : ctx.is_mode64 = true)
    (ip : BitVec 64) (x : BitVec 32) (hf : (Mem_Fetch ⟨64, ip⟩ 32).run σ = .ok (⟨32, x⟩, σ)) (N : Int) :
    (Effective_Address 64 ctx (Isa.bv 2 0) (Isa.bv 3 5) N ⟨64, ip⟩).run σ =
      .ok ((⟨64, x.signExtend 64⟩, Get_Effective_Segment ctx σ.ds, ⟨64, ip + 4#64⟩, true, false), σ) :=
  Effective_Address_rip_runA σ ctx .W64 (Or.inr rfl) hm ip x hf N


/-- The address of memory operand `m` with displacement `d`, register values `g`, and the
instruction ending at `upper`: what Kraken's `AddrExpr.interp` computes at 64-bit address size
(`kraken_memAddr`). -/
def memAddr (g : Reg64 → BitVec 64) (upper : BitVec 64) (m : AddrExpr) (d : Int64) : BitVec 64 :=
  (match m.base with | some (.reg r) => g r | some .rip => upper | none => 0) +
  (match m.idx with | some ⟨r, c⟩ => g r * BitVec.ofNat 64 c.bytes | none => 0) + d.toBitVec

/-- `memAddr` at address size `aw`: truncated to `aw` bits and zero-extended. -/
def memAddrA (aw : Width) (g : Reg64 → BitVec 64) (upper : BitVec 64) (m : AddrExpr) (d : Int64) : BitVec 64 :=
  (memAddr g upper m d).setWidth aw.bits |>.setWidth 64

@[simp] theorem memAddrA_W64 (g : Reg64 → BitVec 64) (upper : BitVec 64) (m : AddrExpr) (d : Int64) :
    memAddrA .W64 g upper m d = memAddr g upper m d := by
  simp [memAddrA, Width.bits]

theorem ofs_add (a : BitVec 64) (k n : Nat) :
    a + BitVec.ofNat 64 k + BitVec.ofNat 64 n = a + BitVec.ofNat 64 (k + n) := by
  rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]

theorem dispFieldsN_one (nb : Nat) (wide : Bool) (d : Int) : dispFieldsN nb wide 1 d = dispFields nb wide d := by
  simp [dispFieldsN, dispFields]

theorem memFieldsN_one (val : Val) (wide : Bool) (m : AddrExpr) : memFieldsN val wide 1 m = memFields val wide m := by
  simp only [memFieldsN, memFields, dispFieldsN_one]

/-- An 8-bit displacement `d / n` stored as a byte, sign-extended and scaled by `n`, is `d`. -/
theorem disp8N_eq (d : Int64) (n : Nat) (hm : d.toInt % n = 0) (hf : fitsSigned 8 (d.toInt / n) = true) :
    (BitVec.ofNat 8 ((d.toInt / n % 2 ^ 8).toNat % 2 ^ 8)).signExtend 64 * BitVec.ofInt 64 (n : Int) = d.toBitVec := by
  have hq : -128 ≤ d.toInt / n ∧ d.toInt / n < 128 := by simpa [fitsSigned] using hf
  have hq' : (Int64.ofInt (d.toInt / n)).toInt = d.toInt / n := by
    rw [Int64.toInt_ofInt]; apply Int.bmod_eq_of_le <;> simp [Int64.size] <;> omega
  have hs := sext 8 (by decide) (by decide) (Int64.ofInt (d.toInt / n)) (by rw [hq']; exact hf)
  rw [hq'] at hs
  rw [hs]
  have hd : d.toInt / n * n = d.toInt := Int.ediv_mul_cancel_of_emod_eq_zero hm
  have ho : (Int64.ofInt (d.toInt / n)).toBitVec = BitVec.ofInt 64 (d.toInt / n) := by
    rw [← BitVec.ofInt_toInt (x := (Int64.ofInt _).toBitVec), Int64.toInt_toBitVec, hq']
  rw [ho, ← BitVec.ofInt_mul, hd, ← Int64.toInt_toBitVec, BitVec.ofInt_toInt]

/-- The displacement bytes `dispFieldsN` gives (scaled by `n` when 8 bits), at offset `pre` of a placed encoding: what the spec
reads for that `mod`. -/
theorem dispAt_fieldsN (σ : St) (h : Inv σ) (e : Enc) (p : Std.Rco Int64) (hp : Placed e p σ)
    (hrip : σ.rip = p.lower.toBitVec) (nb : Nat) (wide : Bool) (n : Nat) (d : Int64) (hfit : fitsSigned 32 d.toInt)
    (pre rest : List UInt8) (hbytes : e.bytes = pre ++ (dispFieldsN nb wide n d.toInt).2 ++ rest)
    (h15 : e.bytes.length ≤ 15) :
    DispAt σ n (dispFieldsN nb wide n d.toInt).1 (p.lower.toBitVec + BitVec.ofNat 64 pre.length) d.toBitVec
      (dispFieldsN nb wide n d.toInt).2.length ∧ ((dispFieldsN nb wide n d.toInt).1 = 0 → nb % 8 ≠ 5) := by
  unfold dispFieldsN at hbytes ⊢
  by_cases h0 : wide = false ∧ d.toInt = 0 ∧ nb % 8 ≠ 5
  · simp only [h0, ne_eq, not_false_eq_true, and_self, ite_true, List.length_nil]
    refine ⟨Or.inl ⟨rfl, ?_, rfl⟩, fun _ => trivial⟩
    apply BitVec.eq_of_toInt_eq; simpa using h0.2.1
  simp only [h0, ite_false] at hbytes ⊢
  by_cases h8 : wide = false ∧ d.toInt % n = 0 ∧ fitsSigned 8 (d.toInt / n) = true
  · simp only [h8, and_self, ite_true] at hbytes ⊢
    have hlen : (leBytes 1 (d.toInt / n % 256).toNat).length = 1 := by simp [leBytes]
    have hf := fetch_placed e p σ h hp hrip pre.length 8 (by rw [hbytes]; simp [hlen])
      (by rw [hbytes] at h15; simp [hlen] at h15 ⊢; omega)
    have htake : (e.bytes.drop pre.length).take ((8 : Int) / 8).toNat = leBytes 1 (d.toInt / n % 256).toNat := by
      rw [hbytes, List.append_assoc, List.drop_left]; simp [leBytes]
    rw [htake, foldr_leBytes1] at hf
    refine ⟨Or.inr (Or.inl ⟨rfl, hlen, _, hf, ?_⟩), by simp⟩
    have hs := disp8N_eq d n h8.2.1 h8.2.2
    simp only [show ((2 : Int) ^ 8) = 256 from rfl, show (2 : Nat) ^ 8 = 256 from rfl] at hs
    exact hs.symm
  · simp only [h8, ite_false] at hbytes ⊢
    have hlen : (leBytes 4 (d.toInt % 4294967296).toNat).length = 4 := by simp [leBytes]
    have hf := fetch_placed e p σ h hp hrip pre.length 32 (by rw [hbytes]; simp [hlen])
      (by rw [hbytes] at h15; simp [hlen] at h15 ⊢; omega)
    have htake : (e.bytes.drop pre.length).take ((32 : Int) / 8).toNat =
        leBytes 4 (d.toInt % 4294967296).toNat := by
      rw [hbytes, List.append_assoc, List.drop_left]
      show List.take 4 (leBytes 4 (d.toInt % 4294967296).toNat ++ rest) = _
      exact List.take_left' hlen
    rw [htake, foldr_leBytes4] at hf
    have hs := sext 32 (by decide) (by decide) d hfit
    simp only [show ((2 : Int) ^ 32) = 4294967296 from rfl] at hs
    exact ⟨Or.inr (Or.inr ⟨rfl, hlen, _, hf, hs.symm⟩), by simp⟩

/-- `dispAt_fieldsN` for an unscaled displacement (`dispFields`). -/
theorem dispAt_fields (σ : St) (h : Inv σ) (e : Enc) (p : Std.Rco Int64) (hp : Placed e p σ)
    (hrip : σ.rip = p.lower.toBitVec) (nb : Nat) (wide : Bool) (d : Int64) (hfit : fitsSigned 32 d.toInt)
    (pre rest : List UInt8) (hbytes : e.bytes = pre ++ (dispFields nb wide d.toInt).2 ++ rest)
    (h15 : e.bytes.length ≤ 15) :
    DispAt σ 1 (dispFields nb wide d.toInt).1 (p.lower.toBitVec + BitVec.ofNat 64 pre.length) d.toBitVec
      (dispFields nb wide d.toInt).2.length ∧ ((dispFields nb wide d.toInt).1 = 0 → nb % 8 ≠ 5) := by
  rw [← dispFieldsN_one] at hbytes ⊢
  exact dispAt_fieldsN σ h e p hp hrip nb wide 1 d hfit pre rest hbytes h15

/-- The segment of a memory operand in an instruction without a segment prefix, `DS` or `SS`
possibly already made null, is `NullData`. -/
theorem seg_null (σ : St) (h : Inv σ) (c : Instruction_Context) (hc : c.seg_prefix_present = false)
    (hm : c.is_mode64 = true) (p : Prop) [Decidable p] : NullData (Get_Effective_Segment c (if p then σ.ss else σ.ds)) :=
  nullData_eff c hc hm _ (by split; exact h.dataSegs.2.1; exact h.dataSegs.1)

theorem seg_null2 (σ : St) (h : Inv σ) (c : Instruction_Context) (hc : c.seg_prefix_present = false)
    (hm : c.is_mode64 = true) (p : Prop) [Decidable p] :
    NullData (Get_Effective_Segment c (Get_Effective_Segment c (if p then σ.ss else σ.ds))) :=
  nullData_eff c hc hm _ (seg_null σ h c hc hm p).2

/-- `x` truncated to `aw.bits` bits and zero-extended: an address at address size `aw`, as the spec's
`Handle_RIP_Relative_Address` and Kraken's access (`addr.zeroExtend`) compute it. At 64 bits, `x`. -/
def trA (aw : Width) (x : BitVec 64) : BitVec 64 := (x.setWidth aw.bits).setWidth 64

@[simp] theorem trA_W64 (x : BitVec 64) : trA .W64 x = x := by simp [trA, Width.bits]

theorem hripA (aw : Width) (haw : AddrW aw) (r : Bool) (a x : BitVec 64) :
    Handle_RIP_Relative_Address aw.bits r ⟨64, a⟩ ⟨64, x⟩ = ⟨64, trA aw (if r then a + x else a)⟩ := by
  have ha : (⟨64, a⟩ : Bits) + (⟨64, x⟩ : Bits) = ⟨64, a + x⟩ := by
    show (⟨64, a + x.setWidth 64⟩ : Bits) = _; simp
  rcases haw with rfl | rfl <;> cases r <;>
    simp only [Handle_RIP_Relative_Address, Id.run, ha, Bool.false_eq_true, ite_true, ite_false] <;>
    simp [Sliceable.slice_mk, Isa.Zero_Extend, trA, Width.bits] <;> rfl

theorem trA_sxA_add (aw : Width) (haw : AddrW aw) (g d : BitVec 64) : trA aw (sxA aw g + d) = trA aw (g + d) := by
  simp only [trA, sxA, BitVec.setWidth_add _ _ haw.le]
  congr 2
  ext i hi
  simp only [BitVec.getElem_setWidth, BitVec.getLsbD_signExtend, BitVec.getLsbD_setWidth]
  have : i < 64 := by have := haw.le; omega
  simp [this, hi]

/-- What the effective-address lemmas need of an instruction context: REX.B and REX.X as `b` and
`x`, no segment override, 64-bit mode. `Enc.context` and `Enc.contextA` have it. -/
structure MemCtx (ctx : Instruction_Context) (b x : Nat) : Prop where
  b4 : ctx.rex_b4 = Isa.bv 1 0
  b3 : ctx.rex_b3 = Isa.bv 1 b
  x4 : ctx.rex_x4 = Isa.bv 1 0
  x3 : ctx.rex_x3 = Isa.bv 1 x
  seg : ctx.seg_prefix_present = false
  m64 : ctx.is_mode64 = true

theorem MemCtx.ofEnc (e : Enc) (ds : Segment) : MemCtx (e.context ds) e.fields.rexB e.fields.rexX :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem MemCtx.ofEncA (e : Enc) (ds : Segment) : MemCtx (e.contextA ds) e.fields.rexB e.fields.rexX :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem hrip_none (a x : BitVec 64) : Handle_RIP_Relative_Address 64 false ⟨64, a⟩ ⟨64, x⟩ = ⟨64, a⟩ := by
  simp [Handle_RIP_Relative_Address, Isa.Zero_Extend]

/-- The spec computes address `addr` for a memory operand whose ModRM byte ends at `ip`: the
effective address, in a null `DS` or `SS` (`NullData`), ending at `nip`, and with the `rip`
adjustment for an instruction ending at `upper`; `u` is whether the base register is `rsp`
(`base_uses_rsp`, which `pop m` uses). -/
def EAIsN (σ : St) (N : Int) (ctx : Instruction_Context) (md rm : Nat) (ip nip upper addr : BitVec 64) (u : Bool) :
    Prop :=
  ∃ (ea : BitVec 64) (seg : Segment) (r : Bool),
    (Effective_Address 64 ctx (Isa.bv 2 md) (Isa.bv 3 rm) N ⟨64, ip⟩).run σ = .ok ((⟨64, ea⟩, seg, ⟨64, nip⟩, r, u), σ) ∧
    NullData seg ∧
    Handle_RIP_Relative_Address 64 r ⟨64, ea⟩ ⟨64, upper⟩ = ⟨64, addr⟩

/-- `EAIsN` at address size `aw` (`AddrW`): the effective address is computed at `aw` bits, and
the address is truncated to them and zero-extended (`Handle_RIP_Relative_Address`). -/
def EAIsNA (σ : St) (N : Int) (aw : Width) (ctx : Instruction_Context) (md rm : Nat) (ip nip upper addr : BitVec 64)
    (u : Bool) : Prop :=
  ∃ (ea : BitVec 64) (seg : Segment) (r : Bool),
    (Effective_Address aw.bits ctx (Isa.bv 2 md) (Isa.bv 3 rm) N ⟨64, ip⟩).run σ =
      .ok ((⟨64, ea⟩, seg, ⟨64, nip⟩, r, u), σ) ∧
    NullData seg ∧
    Handle_RIP_Relative_Address aw.bits r ⟨64, ea⟩ ⟨64, upper⟩ = ⟨64, addr⟩

theorem EAIsNA_W64 {σ : St} {N : Int} {ctx : Instruction_Context} {md rm : Nat} {ip nip upper addr : BitVec 64}
    {u : Bool} : EAIsNA σ N .W64 ctx md rm ip nip upper addr u ↔ EAIsN σ N ctx md rm ip nip upper addr u :=
  Iff.rfl

/-- `EAIsN` for a legacy or VEX form, whose 8-bit displacement is not scaled. -/
abbrev EAIs (σ : St) (ctx : Instruction_Context) (md rm : Nat) (ip nip upper addr : BitVec 64) (u : Bool) : Prop :=
  EAIsN σ 1 ctx md rm ip nip upper addr u

theorem ea_sib (σ : St) (h : Inv σ) (e : Enc) (p : Std.Rco Int64) (hp : Placed e p σ)
    (hrip : σ.rip = p.lower.toBitVec) (ctx : Instruction_Context) (aw : Width) (haw : AddrW aw)
    (bb : Reg64) (ix : Option Reg64) (sc : Nat) (hsc : sc < 4)
    (hix : ix ≠ some .rsp) (wide : Bool) (n : Nat) (d : Int64) (hfit : fitsSigned 32 d.toInt)
    (hc : MemCtx ctx (bb.num / 8) (ixNum ix / 8)) (pre rest : List UInt8)
    (hbytes : e.bytes = pre ++ ([modrmByte sc (ixNum ix % 8) (bb.num % 8)] ++ (dispFieldsN bb.num wide n d.toInt).2) ++ rest)
    (h15 : e.bytes.length ≤ 15) (upper : BitVec 64) :
    EAIsNA σ n aw ctx (dispFieldsN bb.num wide n d.toInt).1 4 (p.lower.toBitVec + BitVec.ofNat 64 pre.length)
      (p.lower.toBitVec + BitVec.ofNat 64
        (pre.length + ([modrmByte sc (ixNum ix % 8) (bb.num % 8)] ++ (dispFieldsN bb.num wide n d.toInt).2).length))
      upper (trA aw (σ.gpr bb.fin + ixVal σ ix * BitVec.ofNat 64 (2 ^ sc) + d.toBitVec)) (decide (bb = .rsp)) := by
  have hmd : (dispFieldsN bb.num wide n d.toInt).1 < 3 := by
    unfold dispFieldsN; split
    · decide
    · split <;> simp
  obtain ⟨hdisp, h5⟩ := dispAt_fieldsN σ h e p hp hrip bb.num wide n d hfit (pre ++ [modrmByte sc (ixNum ix % 8) (bb.num % 8)])
    rest (by rw [hbytes]; simp only [List.append_assoc, List.cons_append]) h15
  have hk : pre.length < e.bytes.length := by rw [hbytes]; simp
  have hf := fetch_byte e p σ h hp hrip pre.length hk (by omega)
  have hsib : e.bytes[pre.length] = modrmByte sc (ixNum ix % 8) (bb.num % 8) := by simp [hbytes]
  rw [hsib, bits64_add] at hf
  have hip1 : p.lower.toBitVec + BitVec.ofNat 64 (pre ++ [modrmByte sc (ixNum ix % 8) (bb.num % 8)]).length =
      p.lower.toBitVec + BitVec.ofNat 64 pre.length + 1#64 := by
    rw [ofs_add]; simp
  rw [hip1] at hdisp
  have hR := Read_SIB_run σ h ctx bb ix sc hsc hc.b4 hc.b3 hc.x4 hc.x3 hix _ _ _ _ hdisp h5 hf
  have hE := Effective_Address_sib_runA σ ctx aw haw _ hmd _ _ _ _ _ _ _ hR
  have hn : p.lower.toBitVec + BitVec.ofNat 64 pre.length +
      BitVec.ofNat 64 (1 + (dispFieldsN bb.num wide n d.toInt).2.length) = p.lower.toBitVec + BitVec.ofNat 64
        (pre.length + ([modrmByte sc (ixNum ix % 8) (bb.num % 8)] ++ (dispFieldsN bb.num wide n d.toInt).2).length) := by
    rw [ofs_add]; simp [Nat.add_comm]
  rw [hn] at hE
  refine ⟨_, _, false, hE, ?_, ?_⟩
  · exact seg_null2 σ h _ hc.seg hc.m64 _
  · rw [hripA aw haw]
    have h2 : BitVec.ofInt 64 ((2 : Int) ^ sc) = BitVec.ofNat 64 (2 ^ sc) := by
      rw [← BitVec.ofInt_natCast]; simp
    simp only [Bool.false_eq_true, ite_false]
    rw [h2, BitVec.add_assoc, BitVec.add_assoc, BitVec.add_comm d.toBitVec]
theorem Effective_Address_rm_runA (σ : St) (h : Inv σ) (ctx : Instruction_Context) (b : Reg64)
    (aw : Width) (haw : AddrW aw)
    (hb4 : ctx.rex_b4 = Isa.bv 1 0) (hb3 : ctx.rex_b3 = Isa.bv 1 (b.num / 8))
    (hrm : b.num % 8 ≠ 4) {N : Int} (md : Nat) (ip disp : BitVec 64) (n : Nat) (hd : DispAt σ N md ip disp n)
    (h5 : md = 0 → b.num % 8 ≠ 5) :
    (Effective_Address aw.bits ctx (Isa.bv 2 md) (Isa.bv 3 (b.num % 8)) N ⟨64, ip⟩).run σ =
      .ok ((⟨64, sxA aw (σ.gpr b.fin) + disp⟩, Get_Effective_Segment ctx (if b.num = 5 then σ.ss else σ.ds),
        ⟨64, ip + BitVec.ofNat 64 n⟩, false, false), σ) := by
  rcases hd with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, x, hf, rfl⟩ | ⟨rfl, rfl, x, hf, rfl⟩
  · simpa using Effective_Address_base_runA σ h ctx b aw haw hb4 hb3 hrm (h5 rfl) N ip
  · simpa using Effective_Address_disp8_runA σ h ctx b aw haw hb4 hb3 hrm N ip x hf
  · simpa using Effective_Address_disp32_runA σ h ctx b aw haw hb4 hb3 hrm N ip x hf

theorem Effective_Address_rm_run (σ : St) (h : Inv σ) (ctx : Instruction_Context) (b : Reg64)
    (hb4 : ctx.rex_b4 = Isa.bv 1 0) (hb3 : ctx.rex_b3 = Isa.bv 1 (b.num / 8))
    (hrm : b.num % 8 ≠ 4) {N : Int} (md : Nat) (ip disp : BitVec 64) (n : Nat) (hd : DispAt σ N md ip disp n)
    (h5 : md = 0 → b.num % 8 ≠ 5) :
    (Effective_Address 64 ctx (Isa.bv 2 md) (Isa.bv 3 (b.num % 8)) N ⟨64, ip⟩).run σ =
      .ok ((⟨64, σ.gpr b.fin + disp⟩, Get_Effective_Segment ctx (if b.num = 5 then σ.ss else σ.ds),
        ⟨64, ip + BitVec.ofNat 64 n⟩, false, false), σ) := by
  simpa using Effective_Address_rm_runA σ h ctx b .W64 (Or.inr rfl) hb4 hb3 hrm md ip disp n hd h5

theorem ea_base (σ : St) (h : Inv σ) (e : Enc) (p : Std.Rco Int64) (hp : Placed e p σ)
    (hrip : σ.rip = p.lower.toBitVec) (ctx : Instruction_Context) (aw : Width) (haw : AddrW aw)
    (bb : Reg64) (hb : bb.num % 8 ≠ 4) (wide : Bool) (n : Nat) (d : Int64)
    (hfit : fitsSigned 32 d.toInt) {x : Nat} (hc : MemCtx ctx (bb.num / 8) x) (pre rest : List UInt8)
    (hbytes : e.bytes = pre ++ (dispFieldsN bb.num wide n d.toInt).2 ++ rest) (h15 : e.bytes.length ≤ 15)
    (upper : BitVec 64) :
    EAIsNA σ n aw ctx (dispFieldsN bb.num wide n d.toInt).1 (bb.num % 8)
      (p.lower.toBitVec + BitVec.ofNat 64 pre.length)
      (p.lower.toBitVec + BitVec.ofNat 64 (pre.length + (dispFieldsN bb.num wide n d.toInt).2.length))
      upper (trA aw (σ.gpr bb.fin + d.toBitVec)) false := by
  obtain ⟨hdisp, h5⟩ := dispAt_fieldsN σ h e p hp hrip bb.num wide n d hfit pre rest hbytes h15
  have hE := Effective_Address_rm_runA σ h ctx bb aw haw hc.b4 hc.b3 hb _ _ _ _ hdisp h5
  rw [ofs_add] at hE
  refine ⟨_, _, false, hE, seg_null σ h _ hc.seg hc.m64 _, ?_⟩
  rw [hripA aw haw]
  simp only [Bool.false_eq_true, ite_false, trA_sxA_add aw haw]

theorem ea_rip (σ : St) (h : Inv σ) (e : Enc) (p : Std.Rco Int64) (hp : Placed e p σ)
    (hrip : σ.rip = p.lower.toBitVec) (ctx : Instruction_Context) (aw : Width) (haw : AddrW aw)
    {b x : Nat} (hc : MemCtx ctx b x) (d : Int64) (hfit : fitsSigned 32 d.toInt) (pre rest : List UInt8)
    (hbytes : e.bytes = pre ++ leBytes 4 (d.toInt % 2 ^ 32).toNat ++ rest) (h15 : e.bytes.length ≤ 15)
    (upper : BitVec 64) (n : Nat) :
    EAIsNA σ n aw ctx 0 5 (p.lower.toBitVec + BitVec.ofNat 64 pre.length)
      (p.lower.toBitVec + BitVec.ofNat 64 (pre.length + (leBytes 4 (d.toInt % 2 ^ 32).toNat).length))
      upper (trA aw (upper + d.toBitVec)) false := by
  have hlen : (leBytes 4 (d.toInt % 2 ^ 32).toNat).length = 4 := by simp [leBytes]
  have hf := fetch_placed e p σ h hp hrip pre.length 32
    (by rw [hbytes]; simp only [List.length_append, hlen]; omega)
    (by rw [hbytes] at h15; simp only [List.length_append, hlen] at h15; omega)
  have htake : (e.bytes.drop pre.length).take ((32 : Int) / 8).toNat = leBytes 4 (d.toInt % 2 ^ 32).toNat := by
    rw [hbytes, List.append_assoc, List.drop_left]
    show List.take 4 (leBytes 4 (d.toInt % 2 ^ 32).toNat ++ rest) = _
    exact List.take_left' hlen
  rw [htake, foldr_leBytes4] at hf
  have hE := Effective_Address_rip_runA σ ctx aw haw hc.m64 _
    (BitVec.ofNat 32 ((d.toInt % 2 ^ 32).toNat % 2 ^ 32)) hf n
  have hs := sext 32 (by decide) (by decide) d hfit
  rw [hs] at hE
  rw [hlen, ← ofs_add]
  refine ⟨_, _, true, hE, nullData_eff _ hc.seg hc.m64 _ h.dataSegs.1, ?_⟩
  rw [hripA aw haw]
  simp only [ite_true, BitVec.add_comm d.toBitVec]

/-- A memory operand without a base: SIB byte with base `101` at `mod = 00`, then a 32-bit
displacement. The address is the index (if any) times its scale plus the displacement. -/
theorem ea_nobase (σ : St) (h : Inv σ) (e : Enc) (p : Std.Rco Int64) (hp : Placed e p σ)
    (hrip : σ.rip = p.lower.toBitVec) (ctx : Instruction_Context) (aw : Width) (haw : AddrW aw)
    (ix : Option Reg64) (sc : Nat) (hsc : sc < 4)
    (hix : ix ≠ some .rsp) (n : Nat) (d : Int64) (hfit : fitsSigned 32 d.toInt)
    (hc : MemCtx ctx 0 (ixNum ix / 8)) (pre rest : List UInt8)
    (hbytes : e.bytes = pre ++ ([modrmByte sc (ixNum ix % 8) 5] ++ leBytes 4 (d.toInt % 2 ^ 32).toNat) ++ rest)
    (h15 : e.bytes.length ≤ 15) (upper : BitVec 64) :
    EAIsNA σ n aw ctx 0 4 (p.lower.toBitVec + BitVec.ofNat 64 pre.length)
      (p.lower.toBitVec + BitVec.ofNat 64
        (pre.length + ([modrmByte sc (ixNum ix % 8) 5] ++ leBytes 4 (d.toInt % 2 ^ 32).toNat).length))
      upper (trA aw (ixVal σ ix * BitVec.ofNat 64 (2 ^ sc) + d.toBitVec)) false := by
  have hlen : (leBytes 4 (d.toInt % 2 ^ 32).toNat).length = 4 := by simp [leBytes]
  have hbytes' : e.bytes = (pre ++ [modrmByte sc (ixNum ix % 8) 5]) ++ leBytes 4 (d.toInt % 2 ^ 32).toNat ++ rest := by
    rw [hbytes]; simp only [List.append_assoc, List.cons_append]
  have hf32 := fetch_placed e p σ h hp hrip (pre ++ [modrmByte sc (ixNum ix % 8) 5]).length 32
    (by rw [hbytes']; simp only [List.length_append, List.length_singleton, hlen]; omega)
    (by rw [hbytes'] at h15; simp only [List.length_append, List.length_singleton, hlen] at h15 ⊢; omega)
  have htake : (e.bytes.drop (pre ++ [modrmByte sc (ixNum ix % 8) 5]).length).take ((32 : Int) / 8).toNat =
      leBytes 4 (d.toInt % 2 ^ 32).toNat := by
    rw [hbytes', List.append_assoc, List.drop_left]
    show List.take 4 (leBytes 4 (d.toInt % 2 ^ 32).toNat ++ rest) = _
    exact List.take_left' hlen
  rw [htake, foldr_leBytes4] at hf32
  have hip1 : p.lower.toBitVec + BitVec.ofNat 64 (pre ++ [modrmByte sc (ixNum ix % 8) 5]).length =
      p.lower.toBitVec + BitVec.ofNat 64 pre.length + 1#64 := by
    rw [ofs_add]; simp
  rw [hip1] at hf32
  have hf32' : (Mem_Fetch ⟨64, p.lower.toBitVec + BitVec.ofNat 64 pre.length + 1#64⟩ 32).run σ =
      .ok (⟨32, BitVec.ofNat 32 ((d.toInt % 2 ^ 32).toNat % 2 ^ 32)⟩, σ) := hf32
  have hk : pre.length < e.bytes.length := by rw [hbytes]; simp
  have hf := fetch_byte e p σ h hp hrip pre.length hk (by omega)
  have hsib : e.bytes[pre.length] = modrmByte sc (ixNum ix % 8) 5 := by simp [hbytes]
  rw [hsib, bits64_add] at hf
  have hR := Read_SIB_nobase_run σ h ctx ix sc hsc hc.b4 hc.b3 hc.x4 hc.x3 hix (N := n) _ _ hf hf32'
  have hE := Effective_Address_sib_runA σ ctx aw haw 0 (by decide) _ _ _ _ _ _ _ hR
  have hs := sext 32 (by decide) (by decide) d hfit
  rw [hs] at hE
  have hn : p.lower.toBitVec + BitVec.ofNat 64 pre.length + 5#64 = p.lower.toBitVec + BitVec.ofNat 64
      (pre.length + ([modrmByte sc (ixNum ix % 8) 5] ++ leBytes 4 (d.toInt % 2 ^ 32).toNat).length) := by
    rw [ofs_add]; congr 2 <;> simp [hlen]
  rw [hn] at hE
  refine ⟨_, _, false, hE, ?_, ?_⟩
  · exact nullData_eff _ hc.seg hc.m64 _ (nullData_eff _ hc.seg hc.m64 _ h.dataSegs.1).2
  · rw [hripA aw haw]
    have h2 : BitVec.ofInt 64 ((2 : Int) ^ sc) = BitVec.ofNat 64 (2 ^ sc) := by
      rw [← BitVec.ofInt_natCast]; simp
    simp only [Bool.false_eq_true, ite_false]
    rw [h2, BitVec.add_comm d.toBitVec]

/-- Whether memory operand `m`'s base register is `rsp`. -/
def usesRsp (m : AddrExpr) : Bool := decide (m.base = some (.reg .rsp))

/-- `ea_memN` for any context `ctx` with the REX bits `b` and `x` (`MemCtx`), at address size `aw`. -/
theorem ea_memNG (σ : St) (h : Inv σ) (e : Enc) (p : Std.Rco Int64) (hp : Placed e p σ)
    (hrip : σ.rip = p.lower.toBitVec) (val : Val) (wide : Bool) (n : Nat) (m : AddrExpr) (d : Int64)
    (hd : val m.disp = some d) (md rm b x : Nat) (tail : List UInt8)
    (hm : memFieldsN val wide n m = some (md, rm, b, x, tail)) (ctx : Instruction_Context) (aw : Width)
    (haw : AddrW aw) (hc : MemCtx ctx b x)
    (pre rest : List UInt8) (hbytes : e.bytes = pre ++ tail ++ rest) (h15 : e.bytes.length ≤ 15) :
    EAIsNA σ n aw ctx md rm (p.lower.toBitVec + BitVec.ofNat 64 pre.length)
      (p.lower.toBitVec + BitVec.ofNat 64 (pre.length + tail.length)) p.upper.toBitVec
      (memAddrA aw (fun r => σ.gpr r.fin) p.upper.toBitVec m d) (usesRsp m) := by
  obtain ⟨base, ix, disp⟩ := m
  simp only at hd
  simp only [memFieldsN, hd, Option.bind_eq_bind, Option.bind_some] at hm
  cases hfit : fitsSigned 32 d.toInt with
  | false => simp [hfit, guard, failure] at hm
  | true =>
  simp only [hfit, guard, ite_true, Option.pure_def, Option.bind_some] at hm
  rcases base with _ | bb | _
  · rcases ix with _ | ⟨i, sc⟩
    · simp only [noBaseFields, Option.some.injEq, Prod.mk.injEq] at hm
      obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hm
      have hsib : UInt8.ofNat 0x25 = modrmByte 0 (ixNum none % 8) 5 := rfl
      rw [hsib] at hbytes ⊢
      have := ea_nobase σ h e p hp hrip ctx aw haw none 0 (by decide) (by simp) n d hfit hc pre rest hbytes h15
        p.upper.toBitVec
      simpa [memAddrA, trA, memAddr, ixVal, usesRsp] using this
    · simp only [noBaseFields] at hm
      split at hm
      · cases hm
      · rename_i hi
        simp only [Option.some.injEq, Prod.mk.injEq] at hm
        obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hm
        have hsc : scaleBits sc < 4 := by cases sc <;> decide
        have hsib : UInt8.ofNat (64 * scaleBits sc + 8 * (i.num % 8) + 5) =
            modrmByte (scaleBits sc) (ixNum (some i) % 8) 5 := rfl
        rw [hsib] at hbytes ⊢
        have := ea_nobase σ h e p hp hrip ctx aw haw (some i) (scaleBits sc) hsc
          (by rintro ⟨⟩; exact hi (by decide)) n d hfit hc pre rest hbytes h15 p.upper.toBitVec
        have h2 : 2 ^ scaleBits sc = sc.bytes := by cases sc <;> rfl
        simpa [memAddrA, trA, memAddr, ixVal, h2, usesRsp] using this
  · rcases ix with _ | ⟨i, sc⟩
    · by_cases h4 : bb.num % 8 = 4
      · simp only [h4, ite_true, Option.some.injEq, Prod.mk.injEq] at hm
        obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hm
        have hsib : UInt8.ofNat (32 + 4) = modrmByte 0 (ixNum none % 8) (bb.num % 8) := by
          simp [modrmByte, ixNum, h4]
        rw [hsib] at hbytes ⊢
        have := ea_sib σ h e p hp hrip ctx aw haw bb none 0 (by decide) (by simp) wide n d hfit hc pre rest hbytes h15
          p.upper.toBitVec
        simpa [memAddrA, trA, memAddr, ixVal, usesRsp] using this
      · simp only [h4, ite_false, Option.some.injEq, Prod.mk.injEq] at hm
        obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hm
        have hr : bb ≠ .rsp := by rintro rfl; exact h4 rfl
        simpa [memAddrA, trA, memAddr, usesRsp, hr] using ea_base σ h e p hp hrip ctx aw haw bb h4 wide n d hfit hc pre rest hbytes h15 p.upper.toBitVec
    · by_cases hi : (i != Reg64.rsp) = true
      · simp only [hi, ite_true, Option.bind_some, Option.some.injEq, Prod.mk.injEq] at hm
        obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hm
        have hsc : scaleBits sc < 4 := by cases sc <;> decide
        have hsib : UInt8.ofNat (64 * scaleBits sc + 8 * (i.num % 8) + bb.num % 8) =
            modrmByte (scaleBits sc) (ixNum (some i) % 8) (bb.num % 8) := rfl
        rw [hsib] at hbytes ⊢
        have := ea_sib σ h e p hp hrip ctx aw haw bb (some i) (scaleBits sc) hsc (by rintro ⟨⟩; exact absurd hi (by decide)) wide n d hfit hc pre rest
          hbytes h15 p.upper.toBitVec
        have h2 : 2 ^ scaleBits sc = sc.bytes := by cases sc <;> rfl
        simpa [memAddrA, trA, memAddr, ixVal, h2, usesRsp] using this
      · simp [hi, failure] at hm
  · rcases ix with _ | _
    · simp only [Option.some.injEq, Prod.mk.injEq] at hm
      obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hm
      simpa [memAddrA, trA, memAddr, usesRsp] using ea_rip σ h e p hp hrip ctx aw haw hc d hfit pre rest hbytes h15 p.upper.toBitVec n
    · simp at hm

theorem ea_memN (σ : St) (h : Inv σ) (e : Enc) (p : Std.Rco Int64) (hp : Placed e p σ)
    (hrip : σ.rip = p.lower.toBitVec) (val : Val) (wide : Bool) (n : Nat) (m : AddrExpr) (d : Int64)
    (hd : val m.disp = some d) (md rm b x : Nat) (tail : List UInt8)
    (hm : memFieldsN val wide n m = some (md, rm, b, x, tail)) (hB : e.fields.rexB = b) (hX : e.fields.rexX = x)
    (pre rest : List UInt8) (hbytes : e.bytes = pre ++ tail ++ rest) (h15 : e.bytes.length ≤ 15) :
    EAIsN σ n (e.decode p.lower.toBitVec σ.ds).context md rm (p.lower.toBitVec + BitVec.ofNat 64 pre.length)
      (p.lower.toBitVec + BitVec.ofNat 64 (pre.length + tail.length)) p.upper.toBitVec
      (memAddr (fun r => σ.gpr r.fin) p.upper.toBitVec m d) (usesRsp m) := by
  subst hB hX
  have := ea_memNG σ h e p hp hrip val wide n m d hd md rm _ _ tail hm _ .W64 (Or.inr rfl)
    (MemCtx.ofEnc e σ.ds) pre rest hbytes h15
  rw [memAddrA_W64] at this
  exact this

theorem ea_mem (σ : St) (h : Inv σ) (e : Enc) (p : Std.Rco Int64) (hp : Placed e p σ)
    (hrip : σ.rip = p.lower.toBitVec) (val : Val) (wide : Bool) (m : AddrExpr) (d : Int64)
    (hd : val m.disp = some d) (md rm b x : Nat) (tail : List UInt8)
    (hm : memFields val wide m = some (md, rm, b, x, tail)) (hB : e.fields.rexB = b) (hX : e.fields.rexX = x)
    (pre rest : List UInt8) (hbytes : e.bytes = pre ++ tail ++ rest) (h15 : e.bytes.length ≤ 15) :
    EAIs σ (e.decode p.lower.toBitVec σ.ds).context md rm (p.lower.toBitVec + BitVec.ofNat 64 pre.length)
      (p.lower.toBitVec + BitVec.ofNat 64 (pre.length + tail.length)) p.upper.toBitVec
      (memAddr (fun r => σ.gpr r.fin) p.upper.toBitVec m d) (usesRsp m) := by
  rw [← memFieldsN_one] at hm
  exact ea_memN σ h e p hp hrip val wide 1 m d hd md rm b x tail hm hB hX pre rest hbytes h15

/-- `ea_memN` at the start of a step (`resetStep`), from Kraken's state `s₀`: the displacement has a
value `d`, and the spec's effective address is Kraken's `memAddr`. -/
theorem ea_mem_atN (σ : St) (h : Inv σ) (e : Enc) (p : Std.Rco Int64) (hp : Placed e p σ) {s₀ : MachineData}
    (hrel : Rel ⟨s₀, p.lower⟩ σ) (val : Val) (wide : Bool) (n : Nat) (m : AddrExpr) (md rm b x : Nat) (tail : List UInt8)
    (hm : memFieldsN val wide n m = some (md, rm, b, x, tail)) (hB : e.fields.rexB = b) (hX : e.fields.rexX = x)
    (pre rest : List UInt8) (hbytes : e.bytes = pre ++ tail ++ rest) (h15 : e.bytes.length ≤ 15) :
    ∃ d, val m.disp = some d ∧
      EAIsN (resetStep σ) n (e.decode p.lower.toBitVec σ.ds).context md rm (p.lower.toBitVec + BitVec.ofNat 64 pre.length)
        (p.lower.toBitVec + BitVec.ofNat 64 (pre.length + tail.length)) p.upper.toBitVec
        (memAddr s₀.regs.get64 p.upper.toBitVec m d) (usesRsp m) := by
  obtain ⟨d, hd⟩ : ∃ d, val m.disp = some d := by
    obtain ⟨base, idx, disp⟩ := m
    simp only [memFieldsN] at hm
    cases hv : val disp
    · simp [hv] at hm
    · exact ⟨_, rfl⟩
  refine ⟨d, hd, ?_⟩
  have hg : (fun r : Reg64 => (resetStep σ).gpr r.fin) = s₀.regs.get64 := funext hrel.gpr
  have := ea_memN (resetStep σ) (Inv_resetStep σ h) e p ⟨hp.1, hp.2, hp.3⟩ hrel.pc val wide n m d hd md rm b x tail hm hB hX
    pre rest hbytes h15
  rwa [hg] at this

/-- `ea_mem` at the start of a step (`resetStep`), from Kraken's state `s₀`: the displacement has a
value `d`, and the spec's effective address is Kraken's `memAddr`. -/
theorem ea_mem_at (σ : St) (h : Inv σ) (e : Enc) (p : Std.Rco Int64) (hp : Placed e p σ) {s₀ : MachineData}
    (hrel : Rel ⟨s₀, p.lower⟩ σ) (val : Val) (wide : Bool) (m : AddrExpr) (md rm b x : Nat) (tail : List UInt8)
    (hm : memFields val wide m = some (md, rm, b, x, tail)) (hB : e.fields.rexB = b) (hX : e.fields.rexX = x)
    (pre rest : List UInt8) (hbytes : e.bytes = pre ++ tail ++ rest) (h15 : e.bytes.length ≤ 15) :
    ∃ d, val m.disp = some d ∧
      EAIs (resetStep σ) (e.decode p.lower.toBitVec σ.ds).context md rm (p.lower.toBitVec + BitVec.ofNat 64 pre.length)
        (p.lower.toBitVec + BitVec.ofNat 64 (pre.length + tail.length)) p.upper.toBitVec
        (memAddr s₀.regs.get64 p.upper.toBitVec m d) (usesRsp m) := by
  rw [← memFieldsN_one] at hm
  exact ea_mem_atN σ h e p hp hrel val wide 1 m md rm b x tail hm hB hX pre rest hbytes h15

/-- Kraken's address for memory operand `m` is `memAddr`, where its displacement has a value. -/
theorem interp_addr [Labels] {m : AddrExpr} {regs : Reg64s} {p : Std.Rco Int64} {d : Int64}
    (hd : m.disp.value p = some d) :
    @AddrExpr.interp _ ⟨.W64⟩ m regs p = memAddr regs.get64 p.upper.toBitVec m d := by
  have hs : ∀ x : BitVec 64, (@BitVec.toAddressSize ⟨.W64⟩ x).signed = x.toInt := fun x => by
    simp [BitVec.toAddressSize, BitVec.take, BitVec.signed, Width.bits]
  simp only [AddrExpr.interp, interp!_of_value hd]
  simp only [hs, Width.bits, memAddr, BitVec.ofInt_add]
  congr 1
  · congr 1
    · rcases m.base with _ | _ | _ <;> simp [BitVec.ofInt_toInt]
    · rcases m.idx with _ | ⟨r, c⟩ <;> simp [BitVec.ofInt_mul]
  · exact BitVec.ofInt_toInt (x := d.toBitVec)

/-- `BitVec.ofInt n` of a 64-bit value's signed reading is its truncation to `n` bits. -/
theorem ofInt_toInt_setWidth (n : Nat) (hn : n ≤ 64) (x : BitVec 64) : BitVec.ofInt n x.toInt = x.setWidth n := by
  apply BitVec.eq_of_toInt_eq
  rw [BitVec.toInt_ofInt, BitVec.toInt_setWidth, BitVec.toInt_eq_toNat_bmod]
  apply Int.bmod_bmod_of_dvd
  exact_mod_cast Nat.pow_dvd_pow 2 hn

/-- `interp_addr` at address size `aw`: Kraken's address is `memAddr` truncated to `aw` bits. -/
theorem interp_addrA [Labels] {aw : Width} {m : AddrExpr} {regs : Reg64s} {p : Std.Rco Int64} {d : Int64}
    (hd : m.disp.value p = some d) :
    @AddrExpr.interp _ ⟨aw⟩ m regs p = (memAddr regs.get64 p.upper.toBitVec m d).setWidth aw.bits := by
  have hle : aw.bits ≤ 64 := by cases aw <;> decide
  have hs : ∀ x : BitVec 64, BitVec.ofInt aw.bits (@BitVec.toAddressSize ⟨aw⟩ x).signed = x.setWidth aw.bits := fun x => by
    simp only [BitVec.toAddressSize, BitVec.take, BitVec.signed, BitVec.ofInt_toInt]
    ext i hi; simp
  simp only [AddrExpr.interp, interp!_of_value hd]
  simp only [memAddr, BitVec.ofInt_add, BitVec.setWidth_add _ _ hle]
  congr 1
  · congr 1
    · rcases m.base with _ | _ | _
      · simp
      · simp only [hs]
      · simp only; rw [← Int64.toInt_toBitVec, ofInt_toInt_setWidth _ hle]
    · rcases m.idx with _ | ⟨r, c⟩
      · simp
      · simp only [BitVec.ofInt_mul, hs, BitVec.setWidth_mul _ _ hle]
        congr 1
        apply BitVec.eq_of_toNat_eq
        have hc : c.bytes < 2 ^ 64 := by cases c <;> decide
        simp only [BitVec.toNat_ofInt, BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hc]
        cases c <;> cases aw <;> rfl
  · rw [← Int64.toInt_toBitVec, ofInt_toInt_setWidth _ hle]

/-- Kraken's access zero-extends the truncated address (`interp_addrA`): that is `memAddrA`. -/
theorem zeroExtend_memAddr (aw : Width) (g : Reg64 → BitVec 64) (upper : BitVec 64) (m : AddrExpr) (d : Int64) :
    ((memAddr g upper m d).setWidth aw.bits).zeroExtend 64 = memAddrA aw g upper m d := rfl

/-- `ea_memNG` at the start of a step (`resetStep`), from Kraken's state `s₀`, for any context `ctx`
with REX.B and REX.X as `b` and `x` (`MemCtx`), at address size `aw`. -/
theorem ea_mem_atNG (σ : St) (h : Inv σ) (e : Enc) (p : Std.Rco Int64) (hp : Placed e p σ) {s₀ : MachineData}
    (hrel : Rel ⟨s₀, p.lower⟩ σ) (val : Val) (wide : Bool) (n : Nat) (m : AddrExpr) (md rm b x : Nat)
    (tail : List UInt8) (hm : memFieldsN val wide n m = some (md, rm, b, x, tail)) (ctx : Instruction_Context)
    (hc : MemCtx ctx b x) (aw : Width) (haw : AddrW aw)
    (pre rest : List UInt8) (hbytes : e.bytes = pre ++ tail ++ rest) (h15 : e.bytes.length ≤ 15) :
    ∃ d, val m.disp = some d ∧
      EAIsNA (resetStep σ) n aw ctx md rm (p.lower.toBitVec + BitVec.ofNat 64 pre.length)
        (p.lower.toBitVec + BitVec.ofNat 64 (pre.length + tail.length)) p.upper.toBitVec
        (memAddrA aw s₀.regs.get64 p.upper.toBitVec m d) (usesRsp m) := by
  obtain ⟨d, hd⟩ : ∃ d, val m.disp = some d := by
    obtain ⟨base, idx, disp⟩ := m
    simp only [memFieldsN] at hm
    cases hv : val disp
    · simp [hv] at hm
    · exact ⟨_, rfl⟩
  refine ⟨d, hd, ?_⟩
  have hg : (fun r : Reg64 => (resetStep σ).gpr r.fin) = s₀.regs.get64 := funext hrel.gpr
  have := ea_memNG (resetStep σ) (Inv_resetStep σ h) e p ⟨hp.1, hp.2, hp.3⟩ hrel.pc val wide n m d hd md rm _ _
    tail hm ctx aw haw hc pre rest hbytes h15
  rwa [hg] at this

/-- `ea_mem_atNG` for the context of any legacy encoding (`Enc.decodeA`). -/
theorem ea_mem_atNA (σ : St) (h : Inv σ) (e : Enc) (p : Std.Rco Int64) (hp : Placed e p σ) {s₀ : MachineData}
    (hrel : Rel ⟨s₀, p.lower⟩ σ) (val : Val) (wide : Bool) (n : Nat) (m : AddrExpr) (md rm b x : Nat)
    (tail : List UInt8) (hm : memFieldsN val wide n m = some (md, rm, b, x, tail)) (hB : e.fields.rexB = b)
    (hX : e.fields.rexX = x) (aw : Width) (haw : AddrW aw)
    (pre rest : List UInt8) (hbytes : e.bytes = pre ++ tail ++ rest) (h15 : e.bytes.length ≤ 15) :
    ∃ d, val m.disp = some d ∧
      EAIsNA (resetStep σ) n aw (e.decodeA p.lower.toBitVec σ.ds).context md rm
        (p.lower.toBitVec + BitVec.ofNat 64 pre.length)
        (p.lower.toBitVec + BitVec.ofNat 64 (pre.length + tail.length)) p.upper.toBitVec
        (memAddrA aw s₀.regs.get64 p.upper.toBitVec m d) (usesRsp m) := by
  subst hB hX
  exact ea_mem_atNG σ h e p hp hrel val wide n m md rm _ _ tail hm _ (MemCtx.ofEncA e σ.ds) aw haw pre rest hbytes
    h15

end KrakenSDM.Spec
