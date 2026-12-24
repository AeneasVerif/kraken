module

public import KrakenSDM.Proofs.EvexMov
public import KrakenSDM.Proofs.MaskedMemN

open Kraken.X64

/-!
# AVX-512 `vpternlogd` and `vpternlogq` (EVEX)

Kraken's `vpternlog n dst, src2, src3, imm8` at doubleword lanes (`vpternlogd`) and quadword lanes
(`vpternlogq`) against the spec's EVEX forms (`EVEX.128/256/512.66.0F3A.W0 25 /r ib` and `EVEX.W1`),
at every vector length and for all 32 vector registers:
`src3` a register or any memory operand in scope (compressed displacement, `disp8*N`), and any
constant that fits a byte as the immediate. Kraken never masks: the forms run with `k0`, for which
the spec's masked loop (`Instr_PTERNLOG_m`) computes every lane (`Instr_PTERNLOG_m_ones`), and the
masked memory read behaves like Kraken's single read of the whole vector (`Proofs/MaskedMemN.lean`).
Bit `j` of the result is bit `4·dst_j + 2·src2_j + src3_j` of the immediate on both sides
(`getLsbD_ternaryLogic`, `pternlog_bit`); both clear the destination above the vector length. The
function is bitwise, so the lane width matters only to the mask and to broadcast, which Kraken does
not use: one proof covers both lane widths (`TernLane`), which differ in `EVEX.W` (`ternW`) and in
the spec's element size.
-/

@[expose] public section

namespace KrakenSDM.Spec

theorem ternary_pick : ∀ k, k < 8 → ∀ A B C : Bool,
    ((if k / 4 % 2 == 1 then A else !A) && (if k / 2 % 2 == 1 then B else !B) && (if k % 2 == 1 then C else !C)) =
      decide (4 * A.toNat + 2 * B.toNat + C.toNat = k) := by
  decide

theorem or_step (x n : Nat) (f : Nat → Bool) :
    ((decide (x < n) && f x) || (f n && decide (x = n))) = (decide (x < n + 1) && f x) := by
  by_cases h : x = n
  · subst h; simp
  · by_cases h' : x < n
    · simp [h, h', show x < n + 1 by omega]
    · simp [h, h', show ¬ x < n + 1 by omega]

theorem ternary_fold {w : Nat} (a b c : BitVec w) (imm : BitVec 8) (j : Nat) (hj : j < w) :
    ∀ n, n ≤ 8 → ((List.range n).foldl (fun acc k =>
      if imm.getLsbD k then
        acc ||| ((if k / 4 % 2 == 1 then a else ~~~a) &&& (if k / 2 % 2 == 1 then b else ~~~b) &&&
          (if k % 2 == 1 then c else ~~~c))
      else acc) 0#w).getLsbD j =
      (decide (4 * (a.getLsbD j).toNat + 2 * (b.getLsbD j).toNat + (c.getLsbD j).toNat < n) &&
        imm.getLsbD (4 * (a.getLsbD j).toNat + 2 * (b.getLsbD j).toNat + (c.getLsbD j).toNat))
  | 0, _ => by simp
  | n + 1, hn => by
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    have ih := ternary_fold a b c imm j hj n (by omega)
    have hp : ((if n / 4 % 2 == 1 then a else ~~~a) &&& (if n / 2 % 2 == 1 then b else ~~~b) &&&
        (if n % 2 == 1 then c else ~~~c)).getLsbD j =
        decide (4 * (a.getLsbD j).toNat + 2 * (b.getLsbD j).toNat + (c.getLsbD j).toNat = n) := by
      rw [← ternary_pick n (by omega)]
      simp only [BitVec.getLsbD_and, apply_ite (fun v : BitVec w => v.getLsbD j), BitVec.getLsbD_not, hj,
        decide_true, Bool.true_and]
    rw [← or_step _ n imm.getLsbD, ← ih]
    split
    · rename_i hi
      rw [BitVec.getLsbD_or, hp, hi, Bool.true_and]
    · rename_i hi
      simp only [Bool.not_eq_true] at hi
      rw [hi, Bool.false_and, Bool.or_false]

/-- Bit `j` of Kraken's `ternaryLogic` is the immediate's bit at the index the three sources' bits form. -/
theorem getLsbD_ternaryLogic {w : Nat} (a b c : BitVec w) (imm : BitVec 8) (j : Nat) (hj : j < w) :
    (BitVec.ternaryLogic a b c imm).getLsbD j =
      imm.getLsbD (4 * (a.getLsbD j).toNat + 2 * (b.getLsbD j).toNat + (c.getLsbD j).toNat) := by
  rw [BitVec.ternaryLogic]
  refine (ternary_fold a b c imm j hj 8 (Nat.le_refl 8)).trans ?_
  cases a.getLsbD j <;> cases b.getLsbD j <;> cases c.getLsbD j <;> rfl


theorem shift_bit {N : Nat} (v : BitVec N) (i : Nat) : (v >>> i).setWidth 1 = BitVec.ofBool (v.getLsbD i) := by
  apply BitVec.eq_of_getLsbD_eq; intro t ht
  obtain rfl : t = 0 := by omega
  simp

theorem unsigned3 (A B C : Bool) :
    ((BitVec.ofBool A ++ BitVec.ofBool B) ++ BitVec.ofBool C).toNat = 4 * A.toNat + 2 * B.toNat + C.toNat := by
  cases A <;> cases B <;> cases C <;> rfl

/-- Bit `j` of element `q` of the spec's `vpternlog` loop over `e`-bit elements. -/
theorem pternlog_bit {N : Nat} (e : Nat) (x y z : BitVec N) (imm : BitVec 8) (q j : Nat) (hj : j < e) :
    (Sliceable.slice (⟨8, imm⟩ : Bits) (Isa.Unsigned
      (Sliceable.slice (Sliceable.slice (⟨N, x⟩ : Bits) ((q : Int) * (e : Int)) (e : Int)) (j : Int) 1 ++
        Sliceable.slice (Sliceable.slice (⟨N, y⟩ : Bits) ((q : Int) * (e : Int)) (e : Int)) (j : Int) 1 ++
        Sliceable.slice (Sliceable.slice (⟨N, z⟩ : Bits) ((q : Int) * (e : Int)) (e : Int)) (j : Int) 1)) 1).v.getLsbD 0 =
      imm.getLsbD (4 * (x.getLsbD (e * q + j)).toNat + 2 * (y.getLsbD (e * q + j)).toNat +
        (z.getLsbD (e * q + j)).toNat) := by
  have h1 : ((q : Int) * (e : Int)).toNat = e * q := by
    rw [← Int.natCast_mul, Int.toNat_natCast, Nat.mul_comm]
  have h2 : (j : Int).toNat = j := by omega
  have h3 : (e : Int).toNat = e := Int.toNat_natCast e
  have hs : ∀ v : BitVec N, (((v >>> (e * q)).setWidth e) >>> j).setWidth 1 = BitVec.ofBool (v.getLsbD (e * q + j)) := by
    intro v; rw [shift_bit]; congr 1; simp [hj, Nat.add_comm]
  simp only [Sliceable.slice_mk, h1, h2, h3, Int.toNat_one, Bits.append_mk, Isa.Unsigned_mk]
  erw [hs x, hs y, hs z, unsigned3, Int.toNat_natCast]
  simp

/-- The spec's loop over the `e` bits of an element. -/
theorem bitFold (e : Nat) (f : Int → Bits) :
    ∃ v : BitVec e, (List.range e).foldl (fun s (i : Nat) => Isa.setSlice s ((0 : Int) + i) 1 (f ((0 : Int) + i)))
        (⟨e, 0#e⟩ : Bits) = ⟨e, v⟩ ∧ ∀ b, b < e → v.getLsbD b = (f (b : Int)).v.getLsbD 0 := by
  obtain ⟨v, hv, hb⟩ := getLsbD_sliceFold e 1 (by decide) 1 rfl f e
  simp only [Int.mul_one] at hv
  refine ⟨v, hv, fun b hb32 => ?_⟩
  rw [hb, Nat.div_one, Nat.mod_one]
  simp [hb32]

theorem M_pure_bind {α β : Type} (v : α) (f : α → M β) : ((pure v : M α) >>= f) = f v := rfl

theorem Instr_PTERNLOG_m_ones (σ : St) (e : Nat) (he : 0 < e) (k : Nat) (hk : k ≤ 64) (x y z : BitVec (k * e))
    (imm : BitVec 8) (c : Instruction_Context) (md : Bits) :
    (Instr_PTERNLOG_m (e : Int) ((k * e : Nat) : Int) ⟨k * e, x⟩ (Isa.All_Ones 64) ⟨k * e, y⟩ ⟨k * e, z⟩ ⟨8, imm⟩ c
      md).run σ = .ok (⟨k * e, BitVec.ternaryLogic x y z imm⟩, σ) := by
  have hd : Isa.div ((k * e : Nat) : Int) (e : Int) = .ok (k : Int) := by
    simp only [Isa.div]; rw [if_pos (by omega)]; congr 1
    rw [Int.natCast_mul, Int.mul_ediv_cancel _ (by omega)]
  have hr : Isa.intRange 0 ((k : Int) - 1) = (List.range k).map (fun i : Nat => (0 : Int) + (i : Int)) :=
    intRange_nat k
  have hre : Isa.intRange 0 ((e : Int) - 1) = (List.range e).map (fun i : Nat => (0 : Int) + (i : Int)) :=
    intRange_nat e
  have hz : Isa.Zero ((k * e : Nat) : Int) = ⟨k * e, 0#(k * e)⟩ := by
    simp only [Isa.Zero, Int.toNat_natCast]; rfl
  have hze : Isa.Zero (e : Int) = ⟨e, 0#e⟩ := by
    simp only [Isa.Zero, Int.toNat_natCast]; rfl
  have hm : ∀ i ∈ List.range k, IsaEq.eq (Sliceable.slice (Isa.All_Ones 64) ((0 : Int) + (i : Int)) 1)
      (Isa.bv 1 1) = true := fun i hi => by
    simp only [List.mem_range] at hi
    rw [show (0 : Int) + (i : Int) = ((i : Nat) : Int) by omega, show ((1 : Int)) = ((1 : Nat) : Int) from rfl,
      slice_allOnes i 1 (by omega)]
    decide
  simp only [Instr_PTERNLOG_m, run_bind, hd, run_lift_ok, Outcome.bind, hr, hz, hre, hze, forIn_pure_yield_M,
    M_pure_bind]
  simp only [forIn_ite_yield_M (fun i : Nat => (0 : Int) + (i : Int))
    (fun i => IsaEq.eq (Sliceable.slice (Isa.All_Ones 64) i 1) (Isa.bv 1 1)) _ _ _ _ hm, run_pure, Outcome.bind]
  obtain ⟨v, hv, hb⟩ := getLsbD_sliceFold (k * e) e he (e : Int) rfl (fun i =>
    (List.range e).foldl (fun s (i_1 : Nat) => Isa.setSlice s ((0 : Int) + i_1) 1
      (Sliceable.slice (⟨8, imm⟩ : Bits) (Isa.Unsigned
        (Sliceable.slice (Sliceable.slice (⟨k * e, x⟩ : Bits) (i * (e : Int)) (e : Int)) ((0 : Int) + i_1) 1 ++
          Sliceable.slice (Sliceable.slice (⟨k * e, y⟩ : Bits) (i * (e : Int)) (e : Int)) ((0 : Int) + i_1) 1 ++
          Sliceable.slice (Sliceable.slice (⟨k * e, z⟩ : Bits) (i * (e : Int)) (e : Int)) ((0 : Int) + i_1) 1)) 1))
      (⟨e, 0#e⟩ : Bits)) k
  rw [hv]
  congr 3
  apply BitVec.eq_of_getLsbD_eq
  intro b hbk
  rw [hb, getLsbD_ternaryLogic x y z imm b hbk]
  simp only [hbk, decide_true, Bool.true_and, show b < e * k by rw [Nat.mul_comm]; exact hbk]
  obtain ⟨u, hu, hub⟩ := bitFold e (fun j => Sliceable.slice (⟨8, imm⟩ : Bits) (Isa.Unsigned
    (Sliceable.slice (Sliceable.slice (⟨k * e, x⟩ : Bits) (((b / e : Nat) : Int) * (e : Int)) (e : Int)) j 1 ++
      Sliceable.slice (Sliceable.slice (⟨k * e, y⟩ : Bits) (((b / e : Nat) : Int) * (e : Int)) (e : Int)) j 1 ++
      Sliceable.slice (Sliceable.slice (⟨k * e, z⟩ : Bits) (((b / e : Nat) : Int) * (e : Int)) (e : Int)) j 1)) 1)
  rw [hu, BitVec.getLsbD_setWidth, hub (b % e) (Nat.mod_lt _ he), pternlog_bit e x y z imm _ _
    (Nat.mod_lt _ he), Nat.div_add_mod]
  simp [Nat.mod_lt b he]

/-- The lane widths `vpternlog` has an encoding at: doublewords (`vpternlogd`) and quadwords
(`vpternlogq`). -/
abbrev TernLane (n : Width) : Prop := n = .W32 ∨ n = .W64

/-- `EVEX.W` of `vpternlog` at lane width `n`: `W1` for quadwords, else `W0`. -/
def ternW : Width → Bool
  | .W64 => true
  | _ => false

theorem Instr_PTERNLOG_m_aw (n : Width) (hn : TernLane n) (aw : AvxWidth) (σ : St) (x y z : BitVec aw.bits)
    (imm : BitVec 8) (c : Instruction_Context) (md : Bits) :
    (Instr_PTERNLOG_m (n.bits : Int) (aw.bits : Int) ⟨aw.bits, x⟩ (Isa.All_Ones 64) ⟨aw.bits, y⟩ ⟨aw.bits, z⟩ ⟨8, imm⟩
      c md).run σ = .ok (⟨aw.bits, BitVec.ternaryLogic x y z imm⟩, σ) := by
  rcases hn with rfl | rfl <;> cases aw
  · exact Instr_PTERNLOG_m_ones σ 32 (by decide) 4 (by decide) x y z imm c md
  · exact Instr_PTERNLOG_m_ones σ 32 (by decide) 8 (by decide) x y z imm c md
  · exact Instr_PTERNLOG_m_ones σ 32 (by decide) 16 (by decide) x y z imm c md
  · exact Instr_PTERNLOG_m_ones σ 64 (by decide) 2 (by decide) x y z imm c md
  · exact Instr_PTERNLOG_m_ones σ 64 (by decide) 4 (by decide) x y z imm c md
  · exact Instr_PTERNLOG_m_ones σ 64 (by decide) 8 (by decide) x y z imm c md

/-- The register index of `EVEX.vvvv` with `EVEX.V'`, for register number `n`. -/
theorem vidx8 : ∀ a, a < 2 → ∀ b, b < 16 →
    Isa.Unsigned (Isa.bv 1 ((16 * a + b) / 16) ++ Isa.bv 4 ((16 * a + b) % 16)) = ((16 * a + b : Nat) : Int) := by
  decide

theorem vidx_unsigned (n : Nat) (h : n < 32) : Isa.Unsigned (Isa.bv 1 (n / 16) ++ Isa.bv 4 (n % 16)) = (n : Int) := by
  have := vidx8 (n / 16) (by omega) (n % 16) (by omega)
  rwa [Nat.div_add_mod] at this

/-- The spec's `EVEX.W` check of `vpternlog` at lane width `n` (`#UD`): `vpternlogq` checks for `W0`,
`vpternlogd` for `W1`. -/
def ternCondW : Width → Instruction_Context → M Bool
  | .W64 => cond_VEX_W_0
  | _ => cond_VEX_W_1

theorem ternCondW_run (n : Width) (hn : TernLane n) (σ : St) (c : Instruction_Context)
    (hw : c.rex_w = Isa.bv 1 (ternW n).toNat) : (ternCondW n c).run σ = .ok (false, σ) := by
  rcases hn with rfl | rfl
  · exact cond_VEX_W_1_run σ c hw
  · simp only [ternCondW, cond_VEX_W_0, run_pure]; rw [hw]; rfl

/-- The register-to-register `vpternlog` forms at lane width `n`. -/
def ternRR (n : Width) (aw : AvxWidth) (dst src2 src3 : Bits) (d : Decode) : M Unit := do
  let src1 := (← rdW aw dst)
  let k := (← Read_Mask d.context.evex_aaa)
  let s2 := (← rdW aw src2)
  let s3 := (← rdW aw src3)
  let imm8 := (← Mem_Fetch d.ip (8 : Int))
  if (Logic.not (Logic.and (IsaEq.eq d.context.vex_pp (Isa.bv 2 0x1)) (IsaEq.eq d.context.evex_b (Isa.bv 1 0x0)))) then
    Report_Invalid_Opcode
  else
    pure ()
  if (← cond_LockPrefix d.context) then Isa.raise 6
  if (← cond_ModeRealOrVirtual d.context) then Isa.raise 6
  if (← ternCondW n d.context) then Isa.raise 6
  if (← cond_CR4_OSXSAVE_0 d.context) then Isa.raise 6
  if (← cond_XCR0_AVX_0 d.context) then Isa.raise 6
  if (← cond_CR0_TS_1 d.context) then Isa.raise 7
  Next_IP_write (d.ip + (1 : Int))
  let result := (← Instr_PTERNLOG_m (n.bits : Int) (aw.bits : Int) src1 k s2 s3 imm8 d.context d.mod)
  wrW aw dst result (Logic.or d.context.vex_prefix_present d.context.evex_prefix_present)

theorem form_VPTERNLOGD_XMM_XMM (d : Decode) : Form.VPTERNLOGD_XMMu32_MASKmskw_XMMu32_XMMu32_IMM8_AVX512_MASK d =
    ternRR .W32 .W128 ((d.context.rex_r4 ++ d.context.rex_r3) ++ d.reg) (d.context.evex_v4 ++ d.context.vvvv)
      (Calculate_RM d.mod d.rm d.context) d := rfl
theorem form_VPTERNLOGD_YMM_YMM (d : Decode) : Form.VPTERNLOGD_YMMu32_MASKmskw_YMMu32_YMMu32_IMM8_AVX512_MASK d =
    ternRR .W32 .W256 ((d.context.rex_r4 ++ d.context.rex_r3) ++ d.reg) (d.context.evex_v4 ++ d.context.vvvv)
      (Calculate_RM d.mod d.rm d.context) d := rfl
theorem form_VPTERNLOGD_ZMM_ZMM (d : Decode) : Form.VPTERNLOGD_ZMMu32_MASKmskw_ZMMu32_ZMMu32_IMM8_AVX512_MASK d =
    ternRR .W32 .W512 ((d.context.rex_r4 ++ d.context.rex_r3) ++ d.reg) (d.context.evex_v4 ++ d.context.vvvv)
      (Calculate_RM d.mod d.rm d.context) d := rfl
theorem form_VPTERNLOGQ_XMM_XMM (d : Decode) : Form.VPTERNLOGQ_XMMu64_MASKmskw_XMMu64_XMMu64_IMM8_AVX512_MASK d =
    ternRR .W64 .W128 ((d.context.rex_r4 ++ d.context.rex_r3) ++ d.reg) (d.context.evex_v4 ++ d.context.vvvv)
      (Calculate_RM d.mod d.rm d.context) d := rfl
theorem form_VPTERNLOGQ_YMM_YMM (d : Decode) : Form.VPTERNLOGQ_YMMu64_MASKmskw_YMMu64_YMMu64_IMM8_AVX512_MASK d =
    ternRR .W64 .W256 ((d.context.rex_r4 ++ d.context.rex_r3) ++ d.reg) (d.context.evex_v4 ++ d.context.vvvv)
      (Calculate_RM d.mod d.rm d.context) d := rfl
theorem form_VPTERNLOGQ_ZMM_ZMM (d : Decode) : Form.VPTERNLOGQ_ZMMu64_MASKmskw_ZMMu64_ZMMu64_IMM8_AVX512_MASK d =
    ternRR .W64 .W512 ((d.context.rex_r4 ++ d.context.rex_r3) ++ d.reg) (d.context.evex_v4 ++ d.context.vvvv)
      (Calculate_RM d.mod d.rm d.context) d := rfl

theorem tern_check (c : Instruction_Context) (hpp : c.vex_pp = Isa.bv 2 1) (hb : c.evex_b = Isa.bv 1 0) :
    (Logic.not (Logic.and (IsaEq.eq c.vex_pp (Isa.bv 2 0x1)) (IsaEq.eq c.evex_b (Isa.bv 1 0x0)))) = false := by
  rw [hpp, hb]; decide

/-- The spec's register-to-register `vpternlog`. -/
theorem ternRR_run (n : Width) (hn : TernLane n) (aw : AvxWidth) (d a b : RegMm) (σ : St) (h : Inv σ) (hv : VexOn σ) (dc : Decode)
    (dst src2 src3 : Bits) (hd : Isa.Unsigned dst = (d.num : Int)) (ha : Isa.Unsigned src2 = (a.num : Int))
    (hb3 : Isa.Unsigned src3 = (b.num : Int)) (hpp : dc.context.vex_pp = Isa.bv 2 1)
    (hb : dc.context.evex_b = Isa.bv 1 0) (haaa : dc.context.evex_aaa = Isa.bv 3 0)
    (hl : dc.context.lock_prefix_present = false) (hw : dc.context.rex_w = Isa.bv 1 (ternW n).toNat)
    (he : dc.context.evex_prefix_present = true) (ip : BitVec 64) (hip : dc.ip = ⟨64, ip⟩) (x : BitVec 8)
    (hfetch : (Mem_Fetch ⟨64, ip⟩ 8).run (resetStep σ) = .ok (⟨8, x⟩, resetStep σ)) :
    (step (ternRR n aw dst src2 src3 dc)).run σ =
      .ok ((), vexPost d ((BitVec.ternaryLogic ((σ.zmm d.fin).setWidth aw.bits) ((σ.zmm a.fin).setWidth aw.bits)
        ((σ.zmm b.fin).setWidth aw.bits) x).setWidth 512) σ (ip + 1#64)) := by
  have hτ := Inv_resetStep σ h
  have hvτ : VexOn (resetStep σ) := hv
  obtain ⟨-, -, c3⟩ := sse_conds _ hτ dc.context
  obtain ⟨m1, m2, m3⟩ := vex_conds _ hτ hvτ dc.context
  have hip1 : (⟨64, ip⟩ : Bits) + (1 : Int) = ⟨64, ip + 1#64⟩ := rfl
  simp only [step, ternRR, hip, hip1]
  simp only [run_bind, run_Branch_Taken_write, run_modify, Outcome.bind]
  rw [show ({ σ with branchTaken := false, defaultErrorCode := 0 } : St) = resetStep σ from rfl]
  simp only [rdW_run aw _ hτ d dst hd, rdW_run aw _ hτ a src2 ha, rdW_run aw _ hτ b src3 hb3, Outcome.bind, haaa,
    Read_Mask_zero, hfetch, tern_check _ hpp hb]
  simp only [Outcome.bind, run_bind, cond_LockPrefix_run, hl, m1, m2, m3, c3, ternCondW_run n hn _ _ hw,
    Bool.false_eq_true, ite_false, run_Next_IP_write, he, Logic.or_bool, Bool.or_true]
  rw [Instr_PTERNLOG_m_aw n hn]
  simp only [Outcome.bind]
  rw [show ({ resetStep σ with nextIp := ip + 1#64 } : St) = popStart σ (ip + 1#64) from rfl,
    wrW_run aw _ (popStart_inv σ _ h) hv d dst hd]
  simp only [Outcome.bind, run_Branch_Taken]
  rfl

/-- What `vpternlog`'s forms need of their encoding strings to be encoded by `evexRow` with
operands in `ModRM.reg` and `ModRM.r/m` and decoded by `decodeForm_run_evex`: `EvexMovForm`, with
`EVEX.W` equal to `w`. -/
structure TernForm (f : FormName) (mem w : Bool) : Prop where
  ok : f.encoding.evexOk = true
  digits : f.digits = []
  modrm : f.encoding.modrm = some none
  memory : f.encoding.memory = mem
  w : (f.encoding.vex.getD { L := none, W := none, z := none }).W.getD false = w
  pp : ppOf f.encoding.mandatoryPrefix = 1

theorem ternFormRR_ok (n : Width) (hn : TernLane n) (aw : AvxWidth) : TernForm (ternFormRR n aw) false (ternW n) := by
  rcases hn with rfl | rfl <;> cases aw <;> exact ⟨by decide, rfl, rfl, rfl, rfl, rfl⟩

theorem ternFormRR_run (n : Width) (hn : TernLane n) (aw : AvxWidth) (dc : Decode) : FormName.run (ternFormRR n aw) dc =
    ternRR n aw ((dc.context.rex_r4 ++ dc.context.rex_r3) ++ dc.reg) (dc.context.evex_v4 ++ dc.context.vvvv)
      (Calculate_RM dc.mod dc.rm dc.context) dc := by
  rcases hn with rfl | rfl <;> cases aw
  · exact (congrFun FormName.run_VPTERNLOGD_XMMu32_MASKmskw_XMMu32_XMMu32_IMM8_AVX512_MASK dc).trans
      (form_VPTERNLOGD_XMM_XMM dc)
  · exact (congrFun FormName.run_VPTERNLOGD_YMMu32_MASKmskw_YMMu32_YMMu32_IMM8_AVX512_MASK dc).trans
      (form_VPTERNLOGD_YMM_YMM dc)
  · exact (congrFun FormName.run_VPTERNLOGD_ZMMu32_MASKmskw_ZMMu32_ZMMu32_IMM8_AVX512_MASK dc).trans
      (form_VPTERNLOGD_ZMM_ZMM dc)
  · exact (congrFun FormName.run_VPTERNLOGQ_XMMu64_MASKmskw_XMMu64_XMMu64_IMM8_AVX512_MASK dc).trans
      (form_VPTERNLOGQ_XMM_XMM dc)
  · exact (congrFun FormName.run_VPTERNLOGQ_YMMu64_MASKmskw_YMMu64_YMMu64_IMM8_AVX512_MASK dc).trans
      (form_VPTERNLOGQ_YMM_YMM dc)
  · exact (congrFun FormName.run_VPTERNLOGQ_ZMMu64_MASKmskw_ZMMu64_ZMMu64_IMM8_AVX512_MASK dc).trans
      (form_VPTERNLOGQ_ZMM_ZMM dc)

theorem imm8Place_some (val : Val) (c : ConstExpr) (i : Place) (h : imm8Place val c = some i) :
    ∃ v, val c = v ∧ i = .imm (leBytes 1 (v.toInt % 256).toNat) := by
  simp only [imm8Place] at h
  generalize hv : val c = v
  simp only [hv] at h
  split at h
  · cases h; exact ⟨v, rfl, rfl⟩
  · cases h

/-- What `encode` gives for `vpternlog` on registers: `src2` in `EVEX.vvvv`, the immediate byte last. -/
theorem encode_tern_rr (n : Width) (hn : TernLane n) (aw : AvxWidth) (d a b : AvxReg aw) (c : ConstExpr) (choice : Nat)
    (val : Val) (e : Enc) (he : encode (.avx .W64 aw (.vpternlog n (.avx d) (.avx a) (.avx b) c)) choice val = some e) :
    ∃ v, val c = v ∧ e.form = ternFormRR n aw ∧ EvexLayout e ∧ e.evexF.vvvv = a.base.num ∧
      e.fields.rexW = ternW n ∧ e.fields.rexX = 0 ∧ e.fields.modrm = some (3, d.base.num % 8, b.base.num % 8) ∧
      e.fields.rexR = d.base.num / 8 ∧ e.fields.rexB = b.base.num / 8 ∧
      e.bytes.drop e.ipOffset = leBytes 1 (v.toInt % 256).toNat ∧ e.bytes.length ≤ 15 ∧
      e.ipOffset ≤ e.bytes.length ∧ e.evexF.pp = 1 := by
  obtain ⟨r, hr, wide, hm⟩ := mem_encodings (mem_of_encode he)
  have hrows : rows (.avx .W64 aw (.vpternlog n (.avx d) (.avx a) (.avx b) c)) val =
      vpternlogRows val n aw (.avx d) (.avx a) (.avx b) c := by rcases hn with rfl | rfl <;> rfl
  rw [hrows] at hr
  simp only [vpternlogRows] at hr
  cases hi : imm8Place val c with
  | none => simp [hi] at hr
  | some i =>
  obtain ⟨v, hv, rfl⟩ := imm8Place_some val c i hi
  simp only [hi, List.mem_singleton] at hr
  subst hr
  have hf := ternFormRR_ok n hn aw
  have hd := RegMm.num_lt32 d.base
  have ha := RegMm.num_lt32 a.base
  have hb := RegMm.num_lt32 b.base
  change (evexRow (ternFormRR n aw) a.base.num _).encode val wide = some e at hm
  have hl := evexRow_layout _ _ _ _ _ e false hm hf.ok ha (by simp [Place.okE, hd, hb]) rfl
    (by simp [hf.digits, hf.modrm, Place.shape, Covers]) (fun _ => by simp [Place.kind, hf.memory])
  simp only [Row.encode, evexRow, hf.digits, List.nil_append, List.foldlM, Place.apply, Option.getD_none,
    Fields.finish, Fields.rex?, hf.w] at hm
  simp at hm
  subst hm
  refine ⟨v, hv, rfl, hl, rfl, rfl, rfl, rfl, rfl, rfl, by simp, ?_, by simp, hf.pp⟩
  simp [Fields.evexBytes, leBytes]

/-- Kraken's `vpternlog` on registers, at any lane width. -/
theorem interp_tern_rr [Labels] (n : Width) {aw : AvxWidth} (d a b : AvxReg aw) (c : ConstExpr) (st : MachineData)
    (p : Std.Rco Int64) {v : Int64} (hv : c.interp! p = v) (post : MachineState → Prop) :
    (Kraken.run (.avx .W64 aw (.vpternlog n (.avx d) (.avx a) (.avx b) c)) st p).All post ↔
      post ⟨st.setAvxReg d (BitVec.ternaryLogic (st.zmms.get d) (st.zmms.get a)
        (st.zmms.get b) (v.toBitVec.take 8)), p.upper⟩ := by
  rw [← hv]; exact Iff.rfl

theorem zmms_get (aw : AvxWidth) (r : AvxReg aw) (z : RegZmms) : (z.get512 r.base).setWidth aw.bits = z.get r := by
  rw [RegZmms.get]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.take, BitVec.getLsbD_setWidth, BitVec.getLsbD_extractLsb', Nat.zero_add]

/-- Kraken's `vpternlog` on registers matches Intel's spec, at doubleword and quadword lanes, for all
32 registers at every vector length and any constant that fits a byte: bit `j` of the result is bit
`4·a_j + 2·b_j + c_j` of the immediate, and both clear the destination above the vector length. -/
theorem tern_rr_matches (n : Width) (hn : TernLane n) (aw : AvxWidth) (d a b : AvxReg aw) (c : ConstExpr) :
    MatchesSDM (.avx .W64 aw (.vpternlog n (.avx d) (.avx a) (.avx b) c)) := by
  refine matches_of_stepEvex _ _ (vex_feature _ (by rcases hn with rfl | rfl <;> rfl))
    (fun p choice e he => by obtain ⟨-, -, -, hl, -⟩ := encode_tern_rr n hn aw d a b c choice _ e he; exact hl)
    fun p choice e he s₀ σ ⟨hinv, hrel, hplaced⟩ hv => ⟨?_⟩
  obtain ⟨v, hval, hf, -, hvv, hW, hX, hrm, hR, hB, hdrop, h15, hle, hpp⟩ := encode_tern_rr n hn aw d a b c choice _ e he
  have hd := RegMm.num_lt32 d.base
  have ha := RegMm.num_lt32 a.base
  have hb := RegMm.num_lt32 b.base
  have hp' : Placed e p (resetStep σ) := ⟨hplaced.1, hplaced.2, hplaced.3⟩
  obtain ⟨hfe, hup⟩ := fetch_imm e p _ (Inv_resetStep σ hinv) hp' hrel.pc _ 1 8 hdrop (by simp [leBytes]) rfl h15 hle
  generalize hdc : e.decodeE e.evexF p.lower.toBitVec σ.ds σ.cpuidApxF = dc
  have hstep := ternRR_run n hn aw d.base a.base b.base σ hinv hv dc
    ((dc.context.rex_r4 ++ dc.context.rex_r3) ++ dc.reg) (dc.context.evex_v4 ++ dc.context.vvvv)
    (Calculate_RM dc.mod dc.rm dc.context) (by subst hdc; simp only [Enc.decodeE, Enc.decode, ctxE, hrm, hR, Option.getD_some, reg_eidx, eidx_unsigned])
    (by subst hdc; simp only [Enc.decodeE, ctxE, hvv]; exact vidx_unsigned _ ha)
    (by subst hdc; simp only [Enc.decodeE, Enc.decode, hrm, Option.getD_some]
        rw [Calculate_RM_evex _ _ hb (by simp only [ctxE, hB]) (by simp only [ctxE, hX, hB, Nat.zero_add,
          Nat.div_div_eq_div_mul]) rfl, eidx_unsigned])
    (by subst hdc; simp only [Enc.decodeE, ctxE, hpp]) (by subst hdc; rfl) (by subst hdc; rfl) (by subst hdc; rfl)
    (by subst hdc; simp only [Enc.decodeE, ctxE, hW]) (by subst hdc; rfl) _ (by subst hdc; rfl) _ hfe
  rw [imm8_take, ← hup, hrel.zmm, hrel.zmm, hrel.zmm, zmms_get, zmms_get, zmms_get] at hstep
  generalize hw : BitVec.ternaryLogic (s₀.zmms.get d) (s₀.zmms.get a) (s₀.zmms.get b) (v.toBitVec.take 8) = w at hstep
  obtain ⟨hV, hk⟩ := zmms_set aw d w s₀.zmms
  have hr := vex_rel d w s₀ σ p.upper _ hinv hrel _ hV hk
  have hrun : Sdm.runAtE e p.lower.toBitVec σ = .ok ((), vexPost d.base (w.setWidth 512) σ p.upper.toBitVec) := by
    simp only [Sdm.runAtE, hf, ternFormRR_run n hn, hdc]; exact hstep
  refine ⟨false, fun _ => _, fun _ => _, ?_, fun _ => ⟨hr.1, rfl, hr.2⟩, fun post => ?_⟩
  · rw [hrun]; exact Outcome.picks_ok false fun _ => ((), vexPost d.base (w.setWidth 512) σ p.upper.toBitVec)
  · rw [interp_tern_rr n (hv := hval), hw] <;> exact Iff.rfl

/-- The memory `vpternlog` forms at lane width `n` (the third source from memory). -/
def ternMem (n : Width) (aw : AvxWidth) (dst src2 : Bits) (d : Decode) : M Unit := do
  let disp8n := (← if (IsaEq.eq d.context.evex_b (Isa.bv 1 0x1)) then (do pure (← Isa.div (n.bits : Int) (8 : Int))) else (do pure (aw.bytes : Int)))
  let (ea_offset, segment, next_ip0, is_rip_relative, _) := (← Effective_Address d.address_size d.context d.mod d.rm disp8n d.ip)
  let src1 := (← rdW aw dst)
  let k := (← Read_Mask d.context.evex_aaa)
  let s2 := (← rdW aw src2)
  let imm8 := (← Mem_Fetch next_ip0 (8 : Int))
  let effective_address := (Handle_RIP_Relative_Address d.address_size is_rip_relative ea_offset (next_ip0 + (1 : Int)))
  if (Logic.not (IsaEq.eq d.context.vex_pp (Isa.bv 2 0x1))) then
    Report_Invalid_Opcode
  else
    pure ()
  if (← cond_LockPrefix d.context) then Isa.raise 6
  if (← cond_ModeRealOrVirtual d.context) then Isa.raise 6
  if (← ternCondW n d.context) then Isa.raise 6
  if (← cond_CR4_OSXSAVE_0 d.context) then Isa.raise 6
  if (← cond_XCR0_AVX_0 d.context) then Isa.raise 6
  if (← cond_CR0_TS_1 d.context) then Isa.raise 7
  let s3 := (← Masked_Vector_Mem_Read (aw.bits : Int) (n.bits : Int) (IsaEq.eq d.context.evex_b (Isa.bv 1 0x1)) k segment effective_address (fault_suppression := true))
  Next_IP_write (next_ip0 + (1 : Int))
  let result := (← Instr_PTERNLOG_m (n.bits : Int) (aw.bits : Int) src1 k s2 s3 imm8 d.context d.mod)
  wrW aw dst result (Logic.or d.context.vex_prefix_present d.context.evex_prefix_present)

theorem form_VPTERNLOGD_XMM_MEM (d : Decode) : Form.VPTERNLOGD_XMMu32_MASKmskw_XMMu32_MEMu32_IMM8_AVX512_MASK d =
    ternMem .W32 .W128 ((d.context.rex_r4 ++ d.context.rex_r3) ++ d.reg) (d.context.evex_v4 ++ d.context.vvvv) d := rfl
theorem form_VPTERNLOGD_YMM_MEM (d : Decode) : Form.VPTERNLOGD_YMMu32_MASKmskw_YMMu32_MEMu32_IMM8_AVX512_MASK d =
    ternMem .W32 .W256 ((d.context.rex_r4 ++ d.context.rex_r3) ++ d.reg) (d.context.evex_v4 ++ d.context.vvvv) d := rfl
theorem form_VPTERNLOGD_ZMM_MEM (d : Decode) : Form.VPTERNLOGD_ZMMu32_MASKmskw_ZMMu32_MEMu32_IMM8_AVX512_MASK d =
    ternMem .W32 .W512 ((d.context.rex_r4 ++ d.context.rex_r3) ++ d.reg) (d.context.evex_v4 ++ d.context.vvvv) d := rfl
theorem form_VPTERNLOGQ_XMM_MEM (d : Decode) : Form.VPTERNLOGQ_XMMu64_MASKmskw_XMMu64_MEMu64_IMM8_AVX512_MASK d =
    ternMem .W64 .W128 ((d.context.rex_r4 ++ d.context.rex_r3) ++ d.reg) (d.context.evex_v4 ++ d.context.vvvv) d := rfl
theorem form_VPTERNLOGQ_YMM_MEM (d : Decode) : Form.VPTERNLOGQ_YMMu64_MASKmskw_YMMu64_MEMu64_IMM8_AVX512_MASK d =
    ternMem .W64 .W256 ((d.context.rex_r4 ++ d.context.rex_r3) ++ d.reg) (d.context.evex_v4 ++ d.context.vvvv) d := rfl
theorem form_VPTERNLOGQ_ZMM_MEM (d : Decode) : Form.VPTERNLOGQ_ZMMu64_MASKmskw_ZMMu64_MEMu64_IMM8_AVX512_MASK d =
    ternMem .W64 .W512 ((d.context.rex_r4 ++ d.context.rex_r3) ++ d.reg) (d.context.evex_v4 ++ d.context.vvvv) d := rfl

/-- What `vpternlog` with a memory source does after the read of `v`. -/
def ternMemTail (n : Width) (aw : AvxWidth) (dst a b imm : Bits) (dc : Decode) (nip : BitVec 64) (v : Bits) : M Unit := do
  Next_IP_write ⟨64, nip⟩
  let r ← Instr_PTERNLOG_m (n.bits : Int) (aw.bits : Int) a (Isa.All_Ones 64) b v imm dc.context dc.mod
  wrW aw dst r true
  unless (← Branch_Taken) do RIP_write (← Next_IP)

/-- The spec's `vpternlog` with a memory source, up to the memory read. -/
theorem ternMem_step (n : Width) (hn : TernLane n) (aw : AvxWidth) (d a : RegMm) (σ : St) (h : Inv σ) (hv : VexOn σ) (dc : Decode)
    (dst src2 : Bits) (hd : Isa.Unsigned dst = (d.num : Int)) (ha : Isa.Unsigned src2 = (a.num : Int)) (md rm : Nat)
    (hmod : dc.mod = Isa.bv 2 md) (hrm : dc.rm = Isa.bv 3 rm) {ad : Width}
    (has : dc.address_size = ad.bits)
    (hpp : dc.context.vex_pp = Isa.bv 2 1) (hb : dc.context.evex_b = Isa.bv 1 0)
    (haaa : dc.context.evex_aaa = Isa.bv 3 0) (hl : dc.context.lock_prefix_present = false)
    (hw : dc.context.rex_w = Isa.bv 1 (ternW n).toNat) (he : dc.context.evex_prefix_present = true)
    (ip addr nip upper : BitVec 64) (hip : dc.ip = ⟨64, ip⟩) {u : Bool}
    (hEA : EAIsNA (resetStep σ) (aw.bytes : Int) ad dc.context md rm ip nip upper addr u) (hup : nip + 1#64 = upper)
    (x : BitVec 8) (hfetch : (Mem_Fetch ⟨64, nip⟩ 8).run (resetStep σ) = .ok (⟨8, x⟩, resetStep σ)) :
    ∃ seg : Segment, NullData seg ∧
      (step (ternMem n aw dst src2 dc)).run σ =
        ((Masked_Vector_Mem_Read (aw.bits : Int) (n.bits : Int) false (Isa.All_Ones 64) seg ⟨64, addr⟩ true).run
          (resetStep σ)).bind fun r => (ternMemTail n aw dst ⟨aw.bits, (σ.zmm d.fin).setWidth aw.bits⟩
            ⟨aw.bits, (σ.zmm a.fin).setWidth aw.bits⟩ ⟨8, x⟩ dc upper r.1).run r.2 := by
  obtain ⟨ea, seg, rr, hE, hseg, hH⟩ := hEA
  refine ⟨seg, hseg, ?_⟩
  have hτ := Inv_resetStep σ h
  have hvτ : VexOn (resetStep σ) := hv
  obtain ⟨-, -, c3⟩ := sse_conds _ hτ dc.context
  obtain ⟨m1, m2, m3⟩ := vex_conds _ hτ hvτ dc.context
  have hb1 : IsaEq.eq dc.context.evex_b (Isa.bv 1 1) = false := by rw [hb]; decide
  have hp1 : Logic.not (IsaEq.eq dc.context.vex_pp (Isa.bv 2 1)) = false := by rw [hpp]; decide
  have hip1 : (⟨64, nip⟩ : Bits) + (1 : Int) = ⟨64, upper⟩ := by rw [← hup]; rfl
  simp only [step, ternMem, has, hmod, hrm, hip, hb1]
  simp only [run_bind, run_Branch_Taken_write, run_modify, Outcome.bind, Bool.false_eq_true, ite_false, run_pure]
  rw [show ({ σ with branchTaken := false, defaultErrorCode := 0 } : St) = resetStep σ from rfl, hE]
  simp only [Outcome.bind, hip1, hH, rdW_run aw _ hτ d dst hd, rdW_run aw _ hτ a src2 ha, haaa, Read_Mask_zero, hfetch,
    hp1]
  simp only [Outcome.bind, run_bind, cond_LockPrefix_run, hl, m1, m2, m3, c3, ternCondW_run n hn _ _ hw,
    Bool.false_eq_true, ite_false, he, Logic.or_bool, Bool.or_true, Outcome.bind_assoc, ternMemTail]
  rfl

theorem ternMemTail_run (n : Width) (hn : TernLane n) (aw : AvxWidth) (d : RegMm) (σ : St) (h : Inv σ) (hv : VexOn σ) (dst : Bits)
    (hd : Isa.Unsigned dst = (d.num : Int)) (dc : Decode) (nip : BitVec 64) (x y v : BitVec aw.bits) (imm : BitVec 8) :
    (ternMemTail n aw dst ⟨aw.bits, x⟩ ⟨aw.bits, y⟩ ⟨8, imm⟩ dc nip ⟨aw.bits, v⟩).run (resetStep σ) =
      .ok ((), vexPost d ((BitVec.ternaryLogic x y v imm).setWidth 512) σ nip) := by
  simp only [ternMemTail, run_bind, Outcome.bind, run_Next_IP_write, Instr_PTERNLOG_m_aw n hn]
  rw [show ({ resetStep σ with nextIp := nip } : St) = popStart σ nip from rfl,
    wrW_run aw _ (popStart_inv σ _ h) hv d dst hd]
  simp only [Outcome.bind, run_Branch_Taken]
  rfl

theorem ternFormM_ok (n : Width) (hn : TernLane n) (aw : AvxWidth) :
    TernForm (ternFormM n aw) true (ternW n) ∧ (ternFormM n aw).encoding.disp8n = aw.bytes := by
  rcases hn with rfl | rfl <;> cases aw <;> exact ⟨⟨by decide, rfl, rfl, rfl, rfl, rfl⟩, rfl⟩

theorem ternFormM_run (n : Width) (hn : TernLane n) (aw : AvxWidth) (dc : Decode) : FormName.run (ternFormM n aw) dc =
    ternMem n aw ((dc.context.rex_r4 ++ dc.context.rex_r3) ++ dc.reg) (dc.context.evex_v4 ++ dc.context.vvvv) dc := by
  rcases hn with rfl | rfl <;> cases aw
  · exact (congrFun FormName.run_VPTERNLOGD_XMMu32_MASKmskw_XMMu32_MEMu32_IMM8_AVX512_MASK dc).trans
      (form_VPTERNLOGD_XMM_MEM dc)
  · exact (congrFun FormName.run_VPTERNLOGD_YMMu32_MASKmskw_YMMu32_MEMu32_IMM8_AVX512_MASK dc).trans
      (form_VPTERNLOGD_YMM_MEM dc)
  · exact (congrFun FormName.run_VPTERNLOGD_ZMMu32_MASKmskw_ZMMu32_MEMu32_IMM8_AVX512_MASK dc).trans
      (form_VPTERNLOGD_ZMM_MEM dc)
  · exact (congrFun FormName.run_VPTERNLOGQ_XMMu64_MASKmskw_XMMu64_MEMu64_IMM8_AVX512_MASK dc).trans
      (form_VPTERNLOGQ_XMM_MEM dc)
  · exact (congrFun FormName.run_VPTERNLOGQ_YMMu64_MASKmskw_YMMu64_MEMu64_IMM8_AVX512_MASK dc).trans
      (form_VPTERNLOGQ_YMM_MEM dc)
  · exact (congrFun FormName.run_VPTERNLOGQ_ZMMu64_MASKmskw_ZMMu64_MEMu64_IMM8_AVX512_MASK dc).trans
      (form_VPTERNLOGQ_ZMM_MEM dc)

/-- What `encode` gives for `vpternlog` with a memory source. -/
theorem encode_tern_memA {ad : Width} (had : AddrW ad) (n : Width) (hn : TernLane n) (aw : AvxWidth) (d a : AvxReg aw)
    (m : AddrExpr) (c : ConstExpr) (choice : Nat) (val : Val)
    (e : Enc) (he : encode (.avx ad aw (.vpternlog n (.avx d) (.avx a) (.mem m) c)) choice val = some e) :
    ∃ v, val c = v ∧ e.form = ternFormM n aw ∧ EvexLayoutA e ∧ e.fields.asz = (ad == .W32) ∧ e.evexF.vvvv = a.base.num ∧
      e.evexF.pp = 1 ∧ e.fields.rexW = ternW n ∧
    ∃ wide md rm b x tail, memFieldsN val wide aw.bytes m = some (md, rm, b, x, tail) ∧
      e.fields.modrm = some (md, d.base.num % 8, rm) ∧ e.fields.rexR = d.base.num / 8 ∧ e.fields.rexB = b ∧
      e.fields.rexX = x ∧ b ≤ 1 ∧ ∃ pre : List UInt8, pre.length = e.ipOffset ∧
        e.bytes = pre ++ tail ++ leBytes 1 (v.toInt % 256).toNat ∧ e.bytes.length ≤ 15 := by
  obtain ⟨r, hr, wide, hm⟩ := mem_encodings (mem_of_encode he)
  replace hr : r ∈ (vpternlogRows val n aw (.avx d) (.avx a) (.mem m) c).map (·.withAsz (ad == .W32)) := by
    rcases had with rfl | rfl
    · have h32 : rows (.avx .W32 aw (.vpternlog n (.avx d) (.avx a) (.mem m) c)) val =
          rows32 (some m) (vpternlogRows val n aw (.avx d) (.avx a) (.mem m) c) := by rcases hn with rfl | rfl <;> rfl
      rw [h32] at hr; unfold rows32 at hr
      split at hr
      · exact hr
      · cases hr
    · have h64 : (vpternlogRows val n aw (.avx d) (.avx a) (.mem m) c).map (·.withAsz false) =
          vpternlogRows val n aw (.avx d) (.avx a) (.mem m) c := by
        simp only [vpternlogRows]; split <;> rfl
      have hrows : rows (.avx .W64 aw (.vpternlog n (.avx d) (.avx a) (.mem m) c)) val =
          vpternlogRows val n aw (.avx d) (.avx a) (.mem m) c := by rcases hn with rfl | rfl <;> rfl
      rw [hrows] at hr
      show r ∈ List.map (fun x : Row => x.withAsz false) _; rw [h64]; exact hr
  generalize (ad == .W32) = asz at hr ⊢
  simp only [vpternlogRows] at hr
  cases hi : imm8Place val c with
  | none => simp [hi] at hr
  | some i =>
  obtain ⟨v, hv, rfl⟩ := imm8Place_some val c i hi
  simp only [hi, List.map_cons, List.map_nil, List.mem_singleton] at hr
  subst hr
  obtain ⟨hf, hn8⟩ := ternFormM_ok n hn aw
  have hd := RegMm.num_lt32 d.base
  have ha := RegMm.num_lt32 a.base
  change ((evexRow (ternFormM n aw) a.base.num [.reg d.base.num false false, .evexMem (ternFormM n aw) m,
    .imm (leBytes 1 (v.toInt % 256).toNat)]).withAsz asz).encode val wide = some e at hm
  obtain ⟨hl, hasz⟩ := evexRow_layoutA _ _ _ _ _ asz e true hm hf.ok ha (by simp [Place.okE, Place.evexMem, hd]) rfl
    (by simp [hf.digits, hf.modrm, Place.shape, Place.evexMem, Covers])
    (fun _ => by simp [Place.kind, Place.evexMem, hf.memory])
  simp only [Row.encode, Row.withAsz, evexRow, hf.digits, List.nil_append, Place.evexMem, hn8] at hm
  cases hmf : memFieldsN val wide aw.bytes m with
  | none => simp [List.foldlM, Place.apply, hmf] at hm
  | some t =>
    obtain ⟨md, rm, b, x, tail⟩ := t
    obtain ⟨mod', t', hmf', -, ht⟩ := memFieldsN_some val wide _ m md rm b x tail hmf
    obtain ⟨-, -, hb, -⟩ := memFields_bounds val wide m mod' rm b x t' hmf'
    simp only [List.foldlM, Place.apply, hmf, bind, Option.bind, pure, Option.getD_some, Option.getD_none,
      Fields.finish, Fields.rex?, hf.w] at hm
    simp only [Bool.false_eq_true, Bool.or_false, Bool.and_false, ite_false] at hm
    cases hm
    refine ⟨v, hv, rfl, hl, hasz, rfl, hf.pp, rfl, wide, md, rm, b, x, tail, hmf, rfl, rfl, rfl, rfl, hb, _,
      rfl, by simp, ?_⟩
    unfold Fields.aszBytes
    split <;> simp [Fields.evexBytes, leBytes] <;> omega

/-- Kraken's `vpternlog` with a memory source, at any lane width: the load must succeed. -/
theorem interp_tern_mem [Labels] (ad n : Width) {aw : AvxWidth} (d a : AvxReg aw) (m : AddrExpr) (c : ConstExpr) (st : MachineData)
    (p : Std.Rco Int64) (dp : Int64) (hd : m.disp.interp! p = dp) {v : Int64} (hv : c.interp! p = v) (post : MachineState → Prop) :
    (Kraken.run (.avx ad aw (.vpternlog n (.avx d) (.avx a) (.mem m) c)) st p).All post ↔
      ∃ i, Mem.loadInt st.dmem (memAddrA ad st.regs.get64 p.upper.toBitVec m dp) aw.bytes = some i ∧
        post ⟨st.setAvxReg d (BitVec.ternaryLogic (st.zmms.get d) (st.zmms.get a)
          (BitVec.ofInt aw.bits i) (v.toBitVec.take 8)), p.upper⟩ := by
  rw [← hv]
  simp only [Kraken.run, Instr.interp, AvxOperation.interp, AvxRegOrMem.interp, MachineData.setAvx, Kraken.Effects.All]
  simp only [interp_addrA hd, zeroExtend_memAddr, MachineData.loadAvx_eq, Bool.false_and,
    Bool.false_eq_true, ite_false]
  rw [Kraken.Effects.All_require_read_access]
  cases Mem.loadInt st.dmem (memAddrA ad st.regs.get64 p.upper.toBitVec m dp) aw.bytes with
  | none => simp [Kraken.Effects.All]
  | some i => simp only [Option.some.injEq, exists_eq_left']; exact Iff.rfl

/-- Kraken's `vpternlog` with a memory source matches Intel's spec, at doubleword and quadword lanes,
for all 32 registers, every vector length, every memory operand in scope and any constant that fits
a byte: both fault when the vector is not mapped, with no alignment check; otherwise both compute
the bitwise function the immediate encodes. -/
theorem tern_mem_matchesA {ad : Width} (had : AddrW ad) (n : Width) (hn : TernLane n) (aw : AvxWidth) (d a : AvxReg aw)
    (m : AddrExpr) (c : ConstExpr) : MatchesSDM (.avx ad aw (.vpternlog n (.avx d) (.avx a) (.mem m) c)) := by
  refine matches_of_faultEvexA _ _ (vex_feature _ (by rcases hn with rfl | rfl <;> rfl))
    (fun p choice e he => by obtain ⟨-, -, -, hl, -⟩ := encode_tern_memA had n hn aw d a m c choice _ e he; exact hl)
    fun p choice e he s₀ σ ⟨hinv, hrel, hplaced⟩ hv => ⟨?_⟩
  obtain ⟨v, hval, hform, -, hasz, hvv, hpp, hW, wide, md, rm, b, x, tail, hm, hrm, hR, hB, hX, hb1, pre, hpre, hbytes, h15⟩ :=
    encode_tern_memA had n hn aw d a m c choice _ e he
  have hd32 := RegMm.num_lt32 d.base
  have ha32 := RegMm.num_lt32 a.base
  obtain ⟨dp, hdp, hEA⟩ := ea_mem_atNG σ hinv e p hplaced hrel _ wide _ m md rm b x tail hm _
    (by rw [← hB, ← hX]; exact MemCtx.ofEncEA e e.evexF p.lower.toBitVec σ.ds σ.cpuidApxF (hB ▸ hb1)) ad had pre _
    hbytes h15
  rw [hpre] at hEA
  have hp' : Placed e p (resetStep σ) := ⟨hplaced.1, hplaced.2, hplaced.3⟩
  obtain ⟨hfe, hup⟩ := fetch_tail e p _ (Inv_resetStep σ hinv) hp' hrel.pc (pre ++ tail) _ 1 8 hbytes
    (by simp [leBytes]) rfl h15
  rw [List.length_append, hpre] at hfe hup
  generalize hdc : e.decodeEA e.evexF p.lower.toBitVec σ.ds σ.cpuidApxF = dc at hEA
  obtain ⟨seg, hseg, hstep⟩ := ternMem_step n hn aw d.base a.base σ hinv hv dc
    ((dc.context.rex_r4 ++ dc.context.rex_r3) ++ dc.reg) (dc.context.evex_v4 ++ dc.context.vvvv)
    (by subst hdc; simp only [Enc.decodeEA, Enc.decode, ctxEA, ctxE, hrm, hR, Option.getD_some, reg_eidx, eidx_unsigned])
    (by subst hdc; simp only [Enc.decodeEA, ctxEA, ctxE, hvv]; exact vidx_unsigned _ ha32) md rm
    (by subst hdc; simp only [Enc.decodeEA, Enc.decode, hrm, Option.getD_some])
    (by subst hdc; simp only [Enc.decodeEA, Enc.decode, hrm, Option.getD_some])
    (by subst hdc; exact Enc.addressSize_eq e had hasz)
    (by subst hdc; simp only [Enc.decodeEA, ctxEA, ctxE, hpp]) (by subst hdc; rfl) (by subst hdc; rfl) (by subst hdc; rfl)
    (by subst hdc; simp only [Enc.decodeEA, ctxEA, ctxE, hW]) (by subst hdc; rfl) _ _ _ _ (by subst hdc; rfl) hEA
    hup.symm _ hfe
  rw [imm8_take, hrel.zmm, hrel.zmm, zmms_get, zmms_get] at hstep
  generalize hA : memAddrA ad s₀.regs.get64 p.upper.toBitVec m dp = A at hstep
  have hrun : Sdm.runAtEA e p.lower.toBitVec σ =
      (step (FormName.run e.form (e.decodeEA e.evexF p.lower.toBitVec σ.ds σ.cpuidApxF))).run σ := rfl
  rw [hform, ternFormM_run n hn, hdc, hstep] at hrun
  have hK := interp_tern_mem ad n d a m c s₀ p dp hdp hval
  rw [hA] at hK
  cases hl : Mem.loadInt s₀.dmem A aw.bytes with
  | none =>
    refine ⟨False, false, fun _ => σ, fun _ => ⟨s₀, p.upper⟩, fun post => ?_, fun _ P => ?_, fun h => h.elim⟩
    · rw [hK]; simp [hl]
    · rw [hrun]
      have := Masked_Vector_Mem_ReadN_fault_rel aw (n.bits : Int) (by rcases hn with rfl | rfl <;> decide)
        ⟨s₀, p.lower⟩ _ (Inv_resetStep σ hinv) (Rel_resetStep _ σ hrel) seg hseg A hl
      rw [Outcome.All_bind]
      exact this _
  | some i =>
    generalize hw : BitVec.ternaryLogic (s₀.zmms.get d) (s₀.zmms.get a) (BitVec.ofInt aw.bits i)
      (v.toBitVec.take 8) = w
    obtain ⟨hV, hk⟩ := zmms_set aw d w s₀.zmms
    have hr := vex_rel d w s₀ σ p.upper _ hinv hrel _ hV hk
    refine ⟨True, false, fun _ => vexPost d.base (w.setWidth 512) σ p.upper.toBitVec,
      fun _ => ⟨s₀.setAvxReg d w, p.upper⟩, fun post => ?_, fun hQ => absurd trivial hQ,
      fun _ => ⟨fun P => ?_, fun _ => ⟨hr.1, rfl, hr.2⟩⟩⟩
    · rw [hK]
      simp only [hl, Option.some.injEq, exists_eq_left', Pick.all, Bool.false_eq_true, ite_false, true_and]
      rw [hw]
    · rw [hrun]
      have hm' : ((Masked_Vector_Mem_Read (aw.bits : Int) (n.bits : Int) false (Isa.All_Ones 64) seg ⟨64, A⟩ true).run
          (resetStep σ)).Det (⟨aw.bits, BitVec.ofInt aw.bits i⟩, resetStep σ) :=
        Masked_Vector_Mem_ReadN_det_rel aw (n.bits : Int) (by rcases hn with rfl | rfl <;> decide) ⟨s₀, p.lower⟩ _
          (Inv_resetStep σ hinv) (Rel_resetStep _ _ hrel) seg hseg A i hl
      have ht := ternMemTail_run n hn aw d.base σ hinv hv ((dc.context.rex_r4 ++ dc.context.rex_r3) ++ dc.reg)
        (by subst hdc; simp only [Enc.decodeEA, Enc.decode, ctxEA, ctxE, hrm, hR, Option.getD_some, reg_eidx, eidx_unsigned])
        dc p.upper.toBitVec (s₀.zmms.get d) (s₀.zmms.get a) (BitVec.ofInt aw.bits i) (v.toBitVec.take 8)
      rw [hw] at ht
      exact (hm'.bind_det (Outcome.det_of_eq ht)).all P

theorem tern_mem_matches (n : Width) (hn : TernLane n) (aw : AvxWidth) (d a : AvxReg aw) (m : AddrExpr)
    (c : ConstExpr) : MatchesSDM (.avx .W64 aw (.vpternlog n (.avx d) (.avx a) (.mem m) c)) :=
  tern_mem_matchesA (.inr rfl) n hn aw d a m c


/-- Whenever an EVEX instruction with an 8-bit immediate is encodable, its row encodes and is like
the one for the immediate 0 (`placeable_of_row`). -/
theorem evexImm_row (i : Instr) (c : ConstExpr) (F : FormName) (n : Nat) (ps : List Place)
    (hrows : ∀ val, rows i val = match imm8Place val c with
      | some q => [evexRow F n (ps ++ [q])] | none => []) (val : Val) (hp : (i.inScope && i.isEncodable val) = true) :
    ∃ r ∈ rows i val, r.Like (evexRow F n (ps ++ [.imm (leBytes 1 0)])) ∧ (r.encode val false).isSome := by
    obtain ⟨r, hr, hs⟩ := exists_row i val hp
    refine ⟨r, hr, ?_, hs⟩
    rw [hrows] at hr
    cases h : imm8Place val c with
    | none => rw [h] at hr; exact absurd hr List.not_mem_nil
    | some q =>
      rw [h, List.mem_singleton] at hr
      subst hr
      obtain ⟨v, -, rfl⟩ := imm8Place_some _ _ _ h
      exact ⟨rfl, rfl, rfl, Places.Like.append_left (Places.Like.append_left
        (.cons (.inr ⟨_, _, rfl, rfl, by simp [leBytes]⟩) .nil) _) _⟩

theorem evexImm_placeable (i : Instr) (c : ConstExpr) (F : FormName) (n : Nat) (ps : List Place)
    (hrows : ∀ val, rows i val = match imm8Place val c with
      | some q => [evexRow F n (ps ++ [q])] | none => []) : Placeable i :=
  placeable_of_row i _ (evexImm_row i c F n ps hrows)

theorem tern_rr_placeable (n : Width) (hn : TernLane n) (aw : AvxWidth) (d a b : AvxReg aw) (c : ConstExpr) :
    Placeable (.avx .W64 aw (.vpternlog n (.avx d) (.avx a) (.avx b) c)) :=
  evexImm_placeable _ c (ternFormRR n aw) a.base.num [.reg d.base.num false false, .rmReg b.base.num false false]
    fun _ => by rcases hn with rfl | rfl <;> rfl

theorem tern_mem_placeable (n : Width) (hn : TernLane n) (aw : AvxWidth) (d a : AvxReg aw) (m : AddrExpr) (c : ConstExpr) :
    Placeable (.avx .W64 aw (.vpternlog n (.avx d) (.avx a) (.mem m) c)) :=
  evexImm_placeable _ c (ternFormM n aw) a.base.num [.reg d.base.num false false, .evexMem (ternFormM n aw) m]
    fun _ => by rcases hn with rfl | rfl <;> rfl

end KrakenSDM.Spec
