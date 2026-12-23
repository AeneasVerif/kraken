module

public import KrakenSDM.Proofs.Pop
public import KrakenSDM.Proofs.Lanes
import all Kraken.Mem

open Kraken.X64

/-!
# Vector registers and 16-byte memory operands

Shared by the legacy SSE proofs.

- The spec's `XMM` registers are the low 128 bits of `ZMM` (`Read_XMM_run`); a legacy SSE write
  replaces those bits and keeps the rest (`Write_XMM_run`), as Kraken's `setAvxLegacyReg` does
  (`xmm_rel`).
- Forms name a vector register by `REX` and ModRM bits (`xidx`, `Calculate_RM_reg`).
- A 16-byte operand an SSE form requires aligned (`Explicitly_Aligned`): at an aligned address
  it is an ordinary access (`Logical_Mem_Read_aligned`, `Logical_Mem_Write_aligned`); otherwise
  it faults with #GP (`Logical_Mem_Read_misaligned`, `Logical_Mem_Write_misaligned`), as Kraken's
  `checkAlign` does (`gp_unaligned`).
- A 16-byte store the form requires aligned: `Logical_Mem_Write_det16`, `Logical_Mem_Write_fault16`,
  `store16_rel`.
- The SSE enable checks never fault under `Inv` (`sse_conds`).
- A 16-byte operand an SSE form leaves unaligned (`Explicitly_Unaligned`) is an ordinary access
  (`Logical_Mem_Read_unaligned`, `Logical_Mem_Write_unaligned`): it faults only where Kraken's load
  fails (`Logical_Mem_Read_det16u`, `Logical_Mem_Read_fault16u`, `Logical_Mem_Write_det16u`,
  `Logical_Mem_Write_fault16u`).
-/

@[expose] public section

namespace KrakenSDM.Spec

theorem Is_Aligned_run (σ : St) (a : BitVec 64) (n : Nat) (hn : 0 < n) :
    (Is_Aligned ⟨64, a⟩ (n : Int)).run σ = .ok (decide (a.toNat % n = 0), σ) := by
  have hc : (0 : Int) ≤ (a.toNat : Int) ∧ (0 : Int) < (n : Int) := ⟨by omega, by omega⟩
  simp [Is_Aligned, Isa.mod, hc, hn, Outcome.bind]
  omega

/-- An explicitly aligned access at an aligned address translates as a normal one. -/
theorem Translate_Logical_To_Linear_aligned (σ : St) (h : Inv σ) (lg : Address_Translation) (seg : Segment)
    (hseg : NullData seg) (a : BitVec 64) (n : Nat) (hn : 0 < n)
    (hlg : lg.segment = seg ∧ lg.offset = ⟨64, a⟩ ∧ lg.num_bytes = (n : Int)) (hal : a.toNat % n = 0) :
    (Translate_Logical_To_Linear lg .Explicitly_Aligned).run σ =
      (Translate_Logical_To_Linear lg .Normal_Alignment).run σ := by
  obtain ⟨hs, ho, hnb⟩ := hlg
  have hcl := Compute_Linear_Address_run σ h seg hseg ⟨64, a⟩
  have hac := Is_Alignment_Checking_Enabled_run σ h
  have hia := Is_Aligned_run σ a n hn
  have hcs : (Is_64Bit_Code_Segment σ.cs).run σ = .ok (true, σ) := In64 σ h.longMode.2 h.cs64
  unfold Translate_Logical_To_Linear
  simp only [run_bind, CS, run_get, run_pure, Outcome.bind, hs, ho, hcl, IsaEq.eq_decide, reduceCtorEq,
    decide_false, Bool.false_eq_true, ite_false, decide_true, ite_true, hac, Logic.and_bool, Bool.false_and,
    Address_Translation.set_linear_address, Address_Translation.set_is_implicit_supervisor_mode_access,
    hnb, Logic.not_bool, hia, hal, Bool.not_true, hcs]

/-- An explicitly aligned access at a misaligned address faults (#GP). -/
theorem Translate_Logical_To_Linear_misaligned (σ : St) (h : Inv σ) (lg : Address_Translation) (seg : Segment)
    (hseg : NullData seg) (a : BitVec 64) (n : Nat) (hn : 0 < n)
    (hlg : lg.segment = seg ∧ lg.offset = ⟨64, a⟩ ∧ lg.num_bytes = (n : Int)) (hal : a.toNat % n ≠ 0) :
    (Translate_Logical_To_Linear lg .Explicitly_Aligned).run σ = .exc 13 := by
  obtain ⟨hs, ho, hnb⟩ := hlg
  have hcl := Compute_Linear_Address_run σ h seg hseg ⟨64, a⟩
  have hia := Is_Aligned_run σ a n hn
  unfold Translate_Logical_To_Linear
  simp only [run_bind, CS, run_get, run_pure, Outcome.bind, hs, ho, hcl, IsaEq.eq_decide, ite_true,
    Address_Translation.set_linear_address, Address_Translation.set_is_implicit_supervisor_mode_access,
    hnb, Logic.not_bool, hia, hal, decide_false, Bool.not_false, decide_true]
  simp [Report_General_Protection_Exception]
  rfl

theorem Outcome.bind_congr_ok {α β} {x : Outcome α} {Q : α → Prop} {f g : α → Outcome β} (hx : x.Ok Q)
    (hfg : ∀ a, Q a → f a = g a) : x.bind f = x.bind g := by
  induction x with
  | ok a => exact hfg a hx
  | exc v => rfl
  | fail m => rfl
  | choose w k ih => simp only [Outcome.bind]; congr 1; funext v; exact ih v (hx v)

/-- An explicitly aligned read at an aligned address is a normal one. -/
theorem Logical_Mem_Read_aligned (σ : St) (h : Inv σ) (seg : Segment) (hseg : NullData seg) (a : BitVec 64)
    (n : Nat) (hn : 0 < n) (acc : Memory_Access_Type) (hal : a.toNat % n = 0) :
    (Logical_Mem_Read seg ⟨64, a⟩ ((n : Int) * 8) acc .Explicitly_Aligned).run σ =
      (Logical_Mem_Read seg ⟨64, a⟩ ((n : Int) * 8) acc).run σ := by
  unfold Logical_Mem_Read
  simp only [run_bind]
  refine Outcome.bind_congr_ok (ok_assert σ _ _) fun r hr => ?_
  rw [hr]
  refine Outcome.bind_congr_ok (ok_assert σ _ _) fun r hr => ?_
  rw [hr, Check_Read_Permission_run σ h, Outcome.bind_ok, Outcome.bind_ok]
  split
  all_goals
    try simp only [run_bind, Check_Write_Permission_run σ h, Outcome.bind_ok]
    refine Outcome.bind_congr_ok (Outcome.All.ok (Create_Logical_Address_all σ seg ⟨64, a⟩ n hn))
      fun p ⟨hp, hs, ho, hnb, _⟩ => ?_
    rw [hp, Translate_Logical_To_Linear_aligned σ h p.1 seg hseg a n hn ⟨hs, ho, hnb⟩ hal]

/-- An explicitly aligned read at a misaligned address faults. -/
theorem Logical_Mem_Read_misaligned (σ : St) (h : Inv σ) (seg : Segment) (hseg : NullData seg) (a : BitVec 64)
    (n : Nat) (hn : 0 < n) (acc : Memory_Access_Type) (hal : a.toNat % n ≠ 0) (P : Bits × St → Prop) :
    ¬ ((Logical_Mem_Read seg ⟨64, a⟩ ((n : Int) * 8) acc .Explicitly_Aligned).run σ).All P := by
  unfold Logical_Mem_Read
  simp only [run_bind]
  refine (ok_assert σ _ _).not_all_bind fun r hr => ?_
  rw [hr]
  refine (ok_assert σ _ _).not_all_bind fun r hr => ?_
  rw [hr, Check_Read_Permission_run σ h, Outcome.bind_ok]
  split
  all_goals
    try simp only [run_bind, Check_Write_Permission_run σ h, Outcome.bind_ok]
    refine (Outcome.All.ok (Create_Logical_Address_all σ seg ⟨64, a⟩ n hn)).not_all_bind
      fun p ⟨hp, hs, ho, hnb, _⟩ => ?_
    rw [hp, Translate_Logical_To_Linear_misaligned σ h p.1 seg hseg a n hn ⟨hs, ho, hnb⟩ hal]
    exact id

/-- An explicitly aligned write at an aligned address is a normal one. -/
theorem Logical_Mem_Write_aligned (σ : St) (h : Inv σ) (seg : Segment) (hseg : NullData seg) (a : BitVec 64)
    (n : Nat) (hn : 0 < n) (hal : a.toNat % n = 0) (v : BitVec (8 * n)) :
    (Logical_Mem_Write seg ⟨64, a⟩ ⟨8 * n, v⟩ .Explicitly_Aligned).run σ =
      (Logical_Mem_Write seg ⟨64, a⟩ ⟨8 * n, v⟩).run σ := by
  unfold Logical_Mem_Write
  simp only [run_bind, Check_Write_Permission_run σ h, Outcome.bind_ok]
  rw [show ((8 * n : Nat) : Int) = (n : Int) * 8 by omega]
  refine Outcome.bind_congr_ok (Outcome.All.ok (Create_Logical_Address_all σ seg ⟨64, a⟩ n hn))
    fun p ⟨hp, hs, ho, hnb, _⟩ => ?_
  rw [hp, Translate_Logical_To_Linear_aligned σ h p.1 seg hseg a n hn ⟨hs, ho, hnb⟩ hal]

/-- An explicitly aligned write at a misaligned address faults. -/
theorem Logical_Mem_Write_misaligned (σ : St) (h : Inv σ) (seg : Segment) (hseg : NullData seg) (a : BitVec 64)
    (n : Nat) (hn : 0 < n) (hal : a.toNat % n ≠ 0) (v : BitVec (8 * n)) (P : Unit × St → Prop) :
    ¬ ((Logical_Mem_Write seg ⟨64, a⟩ ⟨8 * n, v⟩ .Explicitly_Aligned).run σ).All P := by
  unfold Logical_Mem_Write
  simp only [run_bind, Check_Write_Permission_run σ h, Outcome.bind_ok]
  rw [show ((8 * n : Nat) : Int) = (n : Int) * 8 by omega]
  refine (Outcome.All.ok (Create_Logical_Address_all σ seg ⟨64, a⟩ n hn)).not_all_bind
    fun p ⟨hp, hs, ho, hnb, _⟩ => ?_
  rw [hp, Translate_Logical_To_Linear_misaligned σ h p.1 seg hseg a n hn ⟨hs, ho, hnb⟩ hal]
  exact id

/-- `Logical_Mem_Read_det` at any size the spec's read accepts (`hsz`), such as 16 bytes. -/
theorem Logical_Mem_Read_det_sz (σ : St) (h : Inv σ) (seg : Segment) (hseg : NullData seg) (a : BitVec 64) (n : Nat)
    (hn0 : 0 < n)
    (hsz : (IsaEq.eq ((n : Int) * 8) 8 || IsaEq.eq ((n : Int) * 8) 16 || IsaEq.eq ((n : Int) * 8) 32 ||
      IsaEq.eq ((n : Int) * 8) 64 || IsaEq.eq ((n : Int) * 8) 80 || IsaEq.eq ((n : Int) * 8) 112 ||
      IsaEq.eq ((n : Int) * 8) 128 || IsaEq.eq ((n : Int) * 8) 224 || IsaEq.eq ((n : Int) * 8) 256 ||
      IsaEq.eq ((n : Int) * 8) 384 || IsaEq.eq ((n : Int) * 8) 512 || IsaEq.eq ((n : Int) * 8) 1024) = true) (acc : Memory_Access_Type)
    (hacc : (acc == .Memory_Read || acc == .Memory_Read_Modify_Write) = true) (i : Int)
    (hload : Mem.loadInt σ.mem a n = some i) (hl : Low a) (hl' : Low (a + BitVec.ofNat 64 (n - 1))) :
    ((Logical_Mem_Read seg ⟨64, a⟩ ((n : Int) * 8) acc).run σ).Det (⟨8 * n, BitVec.ofInt (8 * n) i⟩, σ) := by
  have hacc' : (IsaEq.eq acc .Memory_Read || IsaEq.eq acc .Memory_Read_Modify_Write) = true := by
    simpa [IsaEq.eq_decide] using hacc
  have hdiv : ∀ τ : St, ((liftM (Isa.div ((n : Int) * 8) 8) : M Int).run τ) = .ok ((n : Int), τ) := by
    intro τ
    simp only [Isa.div, show (0 ≤ (n : Int) * 8 ∧ (0 : Int) < 8) from ⟨by omega, by decide⟩,
      show (n : Int) * 8 / 8 = n by omega]; rfl
  have tail : ((Create_Logical_Address seg ⟨64, a⟩ ((n : Int) * 8)).run σ).All fun p =>
      ((Translate_Logical_To_Linear p.1 .Normal_Alignment).run p.2).All fun q =>
        q.2 = σ ∧ q.1.linear_address = ⟨64, a⟩ ∧ q.1.num_bytes = (n : Int) :=
    (Create_Logical_Address_all σ seg ⟨64, a⟩ n hn0).imp fun p ⟨hp, hs, ho, hnb, hcpl⟩ => by
      rw [hp]; exact Translate_Logical_To_Linear_low σ h p.1 seg hseg a n hn0 ⟨hs, ho, hnb, hcpl⟩ hl hl'
  unfold Logical_Mem_Read
  simp only [run_bind, Isa.assert, hsz, hacc', ite_true, Outcome.pure_eq, run_lift_ok, Outcome.bind_ok,
    Check_Read_Permission_run σ h]
  split
  all_goals
    try simp only [run_bind, Check_Write_Permission_run σ h, Outcome.bind_ok]
    refine tail.bind_of fun p hp => (Outcome.All_bind _ _ _).mpr (hp.imp fun q ⟨hq, hla, hnb⟩ => ?_)
    rw [hq] at *
    simp only [hdiv, Outcome.bind_ok, breakpoint_read_run σ h, Translate_Linear_To_Physical_run σ q.1 acc a n hla hnb i hload,
      Bool.false_eq_true, ite_false, run_bind]
    rw [Physical_Mem_Read_run σ _ a n rfl i hload]
    rfl

/-- A 16-byte read the form requires aligned, at an aligned address where Kraken's load succeeds. -/
theorem Logical_Mem_Read_det16 (st : MachineState) (σ : St) (h : Inv σ) (hr : Rel st σ) (seg : Segment)
    (hseg : NullData seg) (a : BitVec 64) (hal : a.toNat % 16 = 0) (i : Int)
    (hload : Mem.loadInt st.data.dmem a 16 = some i) :
    ((Logical_Mem_Read seg ⟨64, a⟩ 128 .Memory_Read .Explicitly_Aligned).run σ).Det (⟨128, BitVec.ofInt 128 i⟩, σ) := by
  obtain ⟨hl0, hln⟩ := low_of_load _ hr.memLow a 16 (by decide) i hload
  rw [← hr.mem] at hload
  rw [show (128 : Int) = ((16 : Nat) : Int) * 8 from rfl, Logical_Mem_Read_aligned σ h seg hseg a 16 (by decide) _ hal]
  exact Logical_Mem_Read_det_sz σ h seg hseg a 16 (by decide) (by decide) .Memory_Read (by decide) i hload hl0 hln

/-- A 16-byte read the form requires aligned faults unless the address is aligned and Kraken's
load succeeds. -/
theorem Logical_Mem_Read_fault16 (st : MachineState) (σ : St) (h : Inv σ) (hr : Rel st σ) (seg : Segment)
    (hseg : NullData seg) (a : BitVec 64) (P : Bits × St → Prop)
    (hQ : ¬ (a.toNat % 16 = 0 ∧ ∃ i, Mem.loadInt st.data.dmem a 16 = some i)) :
    ¬ ((Logical_Mem_Read seg ⟨64, a⟩ 128 .Memory_Read .Explicitly_Aligned).run σ).All P := by
  rw [show (128 : Int) = ((16 : Nat) : Int) * 8 from rfl]
  by_cases hal : a.toNat % 16 = 0
  · rw [Logical_Mem_Read_aligned σ h seg hseg a 16 (by decide) _ hal]
    cases hl : Mem.loadInt st.data.dmem a 16 with
    | some i => exact absurd ⟨hal, i, hl⟩ hQ
    | none => exact Logical_Mem_Read_fault σ h seg hseg a 16 (by decide) _ (hr.mem ▸ hl) P
  · exact Logical_Mem_Read_misaligned σ h seg hseg a 16 (by decide) _ hal P

/-- The register index a form builds from REX and ModRM bits, for vector register number `n`. -/
def xidx (n : Nat) : Bits := (Isa.bv 1 0 ++ Isa.bv 1 (n / 8)) ++ Isa.bv 3 (n % 8)

theorem xidx_eq (n : Nat) (h : n < 16) : xidx n = ⟨5, BitVec.ofNat 5 n⟩ := by
  revert n; decide

theorem RegMm.fin_val (r : RegMm) : (r.fin : Nat) = r.num := rfl

theorem regIndex_fin (r : RegMm) : regIndex (r.num : Int) = .ok r.fin := by
  have h : r.num < 32 := by cases r <;> decide
  simp only [regIndex]
  simp [show (0 : Int) ≤ r.num ∧ (r.num : Int) < 32 from ⟨by omega, by omega⟩]
  rfl


/-- The spec's read of `XMM r` is the low 128 bits of `ZMM r`. -/
theorem Read_XMM_run (σ : St) (h : Inv σ) (r : RegMm) (hr : r.num < 16) :
    (Read_XMM (xidx r.num) 128).run σ = .ok (⟨128, (σ.zmm r.fin).setWidth 128⟩, σ) := by
  have h64 := In64 σ h.longMode.2 h.cs64
  have hu : Isa.Unsigned (xidx r.num) = (r.num : Int) := by
    rw [xidx_eq _ hr]; simp; omega
  simp only [Read_XMM, XMM, ZMM, run_bind, h64, Outcome.bind, ite_true, run_pure, hu, regIndex_fin, run_lift_ok,
    run_get, Sliceable.slice_mk]
  simp

theorem extractLsb'_extractLsb'' {w} (x : BitVec w) (a b c n : Nat) (h : a + c ≤ n) :
    (x.extractLsb' b n).extractLsb' a c = x.extractLsb' (b + a) c := by
  ext i hi
  simp [BitVec.getElem_extractLsb', BitVec.getLsbD_extractLsb']
  have : a + i < n := by omega
  simp [this, Nat.add_assoc]

/-- Kraken's packed operation on four dwords, lane by lane. -/
theorem packedBinOp_128_32 (op : BitVec 32 → BitVec 32 → BitVec 32) (x y : BitVec 128) :
    BitVec.lanesBinOp 32 op x y =
      BitVec.setWidth 128 ((BitVec.setWidth 96 ((BitVec.setWidth 64 ((op (x.extractLsb' 96 32) (y.extractLsb' 96 32)).append
        (op (x.extractLsb' 64 32) (y.extractLsb' 64 32)))).append (op (x.extractLsb' 32 32) (y.extractLsb' 32 32)))).append
        (op (x.extractLsb' 0 32) (y.extractLsb' 0 32))) := by
  simp only [BitVec.lanesBinOp, BitVec.ofLaneFn, BitVec.lane, Nat.reduceDiv, List.range_succ, List.range_zero,
    List.nil_append, List.cons_append, List.foldl_cons, List.foldl_nil, Nat.reduceMul]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hap : ∀ {m n} (u : BitVec m) (v : BitVec n), u.append v = u ++ v := fun _ _ => rfl
  simp only [hap, BitVec.getLsbD_append, BitVec.getLsbD_setWidth, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft,
    BitVec.getLsbD_zero]
  obtain ⟨k, j, hj, rfl⟩ : ∃ k j, j < 32 ∧ i = 32 * k + j := ⟨i / 32, i % 32, Nat.mod_lt _ (by omega), by omega⟩
  obtain _|_|_|_|k := k
  all_goals try omega
  all_goals simp (disch := omega) [Nat.sub_lt_iff_lt_add]
  all_goals simp [hj, show j < 128 by omega, show j < 96 by omega, show 32 + j < 128 by omega,
    show ¬ 32 + j < 32 by omega, show 32 + j < 64 by omega, show 64 + j < 96 by omega,
    show ¬ 64 + j < 64 by omega, show 64 + j < 128 by omega, show ¬ 64 + j < 32 by omega,
    show ¬ 96 + j < 96 by omega, show 96 + j < 128 by omega, show ¬ 96 + j < 64 by omega,
    show ¬ 96 + j < 32 by omega, show 64 + j - 32 - 32 = j by omega, show 96 + j - 32 - 32 - 32 = j by omega]
  all_goals omega

/-- The low 128 bits of a 512-bit register replaced, as the spec's `XMM` write leaves it. -/
theorem setSlice_xmm (x : BitVec 512) (v : BitVec 128) :
    (x &&& ~~~((BitVec.allOnes 128).setWidth 512 <<< 0)) ||| ((v.setWidth 128).setWidth 512 <<< 0) =
      x.replaceLow v := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hap : ∀ {m n} (u : BitVec m) (w : BitVec n), u.append w = u ++ w := fun _ _ => rfl
  simp only [BitVec.replaceLow, BitVec.drop, hap, BitVec.getLsbD_setWidth, BitVec.getLsbD_append,
    BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_allOnes,
    BitVec.getLsbD_extractLsb']
  by_cases h1 : i < 128 <;> simp (disch := omega) [h1, hi] <;> omega

/-- The spec's legacy-SSE write of `v` to XMM register `r` (`zero_upper` false): the low 128 bits of
`ZMM r` replaced, the rest kept. -/
theorem Write_XMM_run (σ : St) (h : Inv σ) (r : RegMm) (hr : r.num < 16) (v : BitVec 128) :
    (Write_XMM (xidx r.num) ⟨128, v⟩ false).run σ =
      .ok ((), { σ with zmm := update σ.zmm r.fin ((σ.zmm r.fin).replaceLow v) }) := by
  have h64 := In64 σ h.longMode.2 h.cs64
  have hu : Isa.Unsigned (xidx r.num) = (r.num : Int) := by
    rw [xidx_eq _ hr]; simp; omega
  simp only [Write_XMM, XMM_write, ZMM, ZMM_write, Isa.assert, run_bind, Outcome.bind, Isa.Zero_Extend, run_pure,
    run_get, run_modify]
  simp only [show decide (((128 : Nat) : Int) ≤ (128 : Int)) = true from rfl, ite_true, Outcome.pure_eq,
    run_lift_ok, Outcome.bind, h64, hu, regIndex_fin, Isa.setSlice_mk, Bits.as_mk]
  simp only [Bool.false_eq_true, ite_false, run_pure, Outcome.ok.injEq, Prod.mk.injEq, true_and]
  rw [← setSlice_xmm]
  rfl

theorem sse_conds (σ : St) (h : Inv σ) (c : Instruction_Context) :
    (cond_CR4_OSFXSR_0 c).run σ = .ok (false, σ) ∧ (cond_CR0_EM_1 c).run σ = .ok (false, σ) ∧
      (cond_CR0_TS_1 c).run σ = .ok (false, σ) := by
  obtain ⟨h9, h2, h3⟩ := h.sse
  have e9 : CR4_Type.OSFXSR ⟨64, σ.cr4⟩ = Isa.bv 1 1 := by
    simp only [CR4_Type.OSFXSR, show ((9 : Int)) = ((9 : Nat) : Int) from rfl, bit_eq_one]; exact h9
  have e2 : CR0_Type.EM ⟨64, σ.cr0⟩ = Isa.bv 1 0 := by
    simp only [CR0_Type.EM, show ((2 : Int)) = ((2 : Nat) : Int) from rfl, bit_eq_zero]; simpa using h2
  have e3 : CR0_Type.TS ⟨64, σ.cr0⟩ = Isa.bv 1 0 := by
    simp only [CR0_Type.TS, show ((3 : Int)) = ((3 : Nat) : Int) from rfl, bit_eq_zero]; simpa using h3
  refine ⟨?_, ?_, ?_⟩ <;>
    simp only [cond_CR4_OSFXSR_0, cond_CR0_EM_1, cond_CR0_TS_1, run_bind, CR4, CR0, run_get, run_pure,
      Outcome.bind, e9, e2, e3] <;> rfl

theorem RegZmms.get512_set512 (z : RegZmms) (d r : RegMm) (v : BitVec 512) :
    (z.set512 d v).get512 r = if r = d then v else z.get512 r := by
  cases d <;> cases r <;> rfl

/-- Distinct vector registers have distinct spec slots. -/
theorem RegMm.fin_inj (r d : RegMm) : r.fin = d.fin ↔ r = d := by
  cases r <;> cases d <;> decide

theorem RegZmms.get_xmm (z : RegZmms) (r : RegMm) : z.get (.xmm r) = (z.get512 r).setWidth 128 := by
  simp [RegZmms.get, AvxReg.base, BitVec.take, extractLsb'_zero]

/-- The state after a legacy SSE instruction writes `v` to `XMM d`, ending at `nip`. -/
def xmmPost (d : RegMm) (v : BitVec 128) (σ : St) (nip : BitVec 64) : St :=
  { σ with
    zmm := update σ.zmm d.fin ((σ.zmm d.fin).replaceLow v)
    rip := nip, nextIp := nip, branchTaken := false, defaultErrorCode := 0 }

theorem xmm_rel (d : RegMm) (v : BitVec 128) (s : MachineData) (σ : St) (pc pc' : Int64) (hinv : Inv σ)
    (hrel : Rel ⟨s, pc'⟩ σ) :
    Inv (xmmPost d v σ pc.toBitVec) ∧ Rel ⟨s.setAvxLegacyReg (.xmm d) v, pc⟩ (xmmPost d v σ pc.toBitVec) := by
  refine ⟨hinv.congr rfl rfl, { hrel with zmm := fun q => ?_, pc := rfl }⟩
  simp only [xmmPost, MachineData.setAvxLegacyReg, RegZmms.setLegacy, RegZmms.get512_set512, update,
    RegMm.fin_inj, hrel.zmm]

/-- The register a register-form ModRM `rm` field names, with `REX.B`. -/
theorem Calculate_RM_reg (c : Instruction_Context) (n : Nat) (hn : n < 16) (hb : c.rex_b3 = Isa.bv 1 (n / 8))
    (hb4 : c.rex_b4 = Isa.bv 1 0) (he : c.evex_prefix_present = false) :
    Calculate_RM (Isa.bv 2 3) (Isa.bv 3 (n % 8)) c = xidx n := by
  simp only [Calculate_RM, hb, hb4, he, Id.run, Logic.and_bool, Bool.and_false, Bool.false_eq_true, ite_false]
  clear hb; revert n; decide

/-- Kraken's state after a 16-byte store of `v` at `A`. -/
def storeK (A : BitVec 64) (v : BitVec 128) (s : MachineData) (pc : Int64) : MachineState :=
  ⟨{ s with dmem := Mem.storeInt s.dmem A 16 v.toInt }, pc⟩

/-- A 16-byte store the form requires aligned, at an aligned address where Kraken's load succeeds. -/
theorem Logical_Mem_Write_det16 (st : MachineState) (σ : St) (h : Inv σ) (hr : Rel st σ) (seg : Segment)
    (hseg : NullData seg) (a : BitVec 64) (hal : a.toNat % 16 = 0) (j : Int)
    (hload : Mem.loadInt st.data.dmem a 16 = some j) (v : BitVec 128) :
    ((Logical_Mem_Write seg ⟨64, a⟩ ⟨128, v⟩ .Explicitly_Aligned).run σ).Det
      ((), { σ with mem := σ.mem.storeBytes a (wbytes 16 v) }) := by
  obtain ⟨hl0, hln⟩ := low_of_load _ hr.memLow a 16 (by decide) j hload
  rw [← hr.mem] at hload
  rw [show (⟨128, v⟩ : Bits) = ⟨8 * 16, v⟩ from rfl, Logical_Mem_Write_aligned σ h seg hseg a 16 (by decide) hal v]
  exact Logical_Mem_Write_det σ h seg hseg a 16 (by decide) j hload hl0 hln v

/-- A 16-byte store the form requires aligned faults unless the address is aligned and mapped. -/
theorem Logical_Mem_Write_fault16 (st : MachineState) (σ : St) (h : Inv σ) (hr : Rel st σ) (seg : Segment)
    (hseg : NullData seg) (a : BitVec 64) (v : BitVec 128) (P : Unit × St → Prop)
    (hQ : ¬ (a.toNat % 16 = 0 ∧ ∃ j, Mem.loadInt st.data.dmem a 16 = some j)) :
    ¬ ((Logical_Mem_Write seg ⟨64, a⟩ ⟨128, v⟩ .Explicitly_Aligned).run σ).All P := by
  rw [show (⟨128, v⟩ : Bits) = ⟨8 * 16, v⟩ from rfl]
  by_cases hal : a.toNat % 16 = 0
  · rw [Logical_Mem_Write_aligned σ h seg hseg a 16 (by decide) hal v]
    cases hl : Mem.loadInt st.data.dmem a 16 with
    | some j => exact absurd ⟨hal, j, hl⟩ hQ
    | none => exact Logical_Mem_Write_fault σ h seg hseg a 16 (by decide) (hr.mem ▸ hl) v P
  · exact Logical_Mem_Write_misaligned σ h seg hseg a 16 (by decide) hal v P

/-- What a step does after its form, when the form has not branched. -/
def stepTail : M Unit := do unless (← Branch_Taken) do RIP_write (← Next_IP)

/-- The state after a legacy SSE instruction stores `v` at `A`, ending at `nip`. -/
def store16Post (A : BitVec 64) (v : BitVec 128) (σ : St) (nip : BitVec 64) : St :=
  { σ with
    mem := σ.mem.storeBytes A (wbytes 16 v)
    rip := nip, nextIp := nip, branchTaken := false, defaultErrorCode := 0 }

theorem store16_rel (A : BitVec 64) (v : BitVec 128) (s : MachineData) (σ : St) (pc pc' : Int64) (hinv : Inv σ)
    (hrel : Rel ⟨s, pc'⟩ σ) (j : Int) (hload : Mem.loadInt s.dmem A 16 = some j) :
    Inv (store16Post A v σ pc.toBitVec) ∧ Rel (storeK A v s pc) (store16Post A v σ pc.toBitVec) := by
  refine ⟨hinv.congr rfl rfl, { hrel with pc := rfl, mem := ?_, memLow := ?_ }⟩
  · simp only [store16Post, storeK, Mem.storeInt, hrel.mem]; exact congrArg _ (wbytes_eq 16 v)
  · simp only [storeK, Mem.storeInt]
    exact low_storeBytes s.dmem hrel.memLow A 16 j hload _ (Int.toBytes_length _ _)

/-- An explicitly unaligned access translates as a normal one: under `Inv` alignment checking is
off, so neither checks alignment. -/
theorem Translate_Logical_To_Linear_unaligned (σ : St) (h : Inv σ) (lg : Address_Translation) (seg : Segment)
    (hseg : NullData seg) (a : BitVec 64) (hlg : lg.segment = seg ∧ lg.offset = ⟨64, a⟩) :
    (Translate_Logical_To_Linear lg .Explicitly_Unaligned).run σ =
      (Translate_Logical_To_Linear lg .Normal_Alignment).run σ := by
  obtain ⟨hs, ho⟩ := hlg
  have hcl := Compute_Linear_Address_run σ h seg hseg ⟨64, a⟩
  have hac := Is_Alignment_Checking_Enabled_run σ h
  have hcs : (Is_64Bit_Code_Segment σ.cs).run σ = .ok (true, σ) := In64 σ h.longMode.2 h.cs64
  unfold Translate_Logical_To_Linear
  simp only [run_bind, CS, run_get, run_pure, Outcome.bind, hs, ho, hcl, IsaEq.eq_decide, reduceCtorEq,
    decide_false, Bool.false_eq_true, ite_false, decide_true, ite_true, hac, Logic.and_bool, Bool.false_and,
    Address_Translation.set_linear_address, Address_Translation.set_is_implicit_supervisor_mode_access, hcs]

/-- An explicitly unaligned read is a normal one. -/
theorem Logical_Mem_Read_unaligned (σ : St) (h : Inv σ) (seg : Segment) (hseg : NullData seg) (a : BitVec 64)
    (n : Nat) (hn : 0 < n) (acc : Memory_Access_Type) :
    (Logical_Mem_Read seg ⟨64, a⟩ ((n : Int) * 8) acc .Explicitly_Unaligned).run σ =
      (Logical_Mem_Read seg ⟨64, a⟩ ((n : Int) * 8) acc).run σ := by
  unfold Logical_Mem_Read
  simp only [run_bind]
  refine Outcome.bind_congr_ok (ok_assert σ _ _) fun r hr => ?_
  rw [hr]
  refine Outcome.bind_congr_ok (ok_assert σ _ _) fun r hr => ?_
  rw [hr, Check_Read_Permission_run σ h, Outcome.bind_ok, Outcome.bind_ok]
  split
  all_goals
    try simp only [run_bind, Check_Write_Permission_run σ h, Outcome.bind_ok]
    refine Outcome.bind_congr_ok (Outcome.All.ok (Create_Logical_Address_all σ seg ⟨64, a⟩ n hn))
      fun p ⟨hp, hs, ho, hnb, _⟩ => ?_
    rw [hp, Translate_Logical_To_Linear_unaligned σ h p.1 seg hseg a ⟨hs, ho⟩]

/-- An explicitly unaligned write is a normal one. -/
theorem Logical_Mem_Write_unaligned (σ : St) (h : Inv σ) (seg : Segment) (hseg : NullData seg) (a : BitVec 64)
    (n : Nat) (hn : 0 < n) (v : BitVec (8 * n)) :
    (Logical_Mem_Write seg ⟨64, a⟩ ⟨8 * n, v⟩ .Explicitly_Unaligned).run σ =
      (Logical_Mem_Write seg ⟨64, a⟩ ⟨8 * n, v⟩).run σ := by
  unfold Logical_Mem_Write
  simp only [run_bind, Check_Write_Permission_run σ h, Outcome.bind_ok]
  rw [show ((8 * n : Nat) : Int) = (n : Int) * 8 by omega]
  refine Outcome.bind_congr_ok (Outcome.All.ok (Create_Logical_Address_all σ seg ⟨64, a⟩ n hn))
    fun p ⟨hp, hs, ho, hnb, _⟩ => ?_
  rw [hp, Translate_Logical_To_Linear_unaligned σ h p.1 seg hseg a ⟨hs, ho⟩]

/-- A 16-byte unaligned read where Kraken's load succeeds. -/
theorem Logical_Mem_Read_det16u (st : MachineState) (σ : St) (h : Inv σ) (hr : Rel st σ) (seg : Segment)
    (hseg : NullData seg) (a : BitVec 64) (i : Int) (hload : Mem.loadInt st.data.dmem a 16 = some i) :
    ((Logical_Mem_Read seg ⟨64, a⟩ 128 .Memory_Read .Explicitly_Unaligned).run σ).Det
      (⟨128, BitVec.ofInt 128 i⟩, σ) := by
  obtain ⟨hl0, hln⟩ := low_of_load _ hr.memLow a 16 (by decide) i hload
  rw [← hr.mem] at hload
  rw [show (128 : Int) = ((16 : Nat) : Int) * 8 from rfl, Logical_Mem_Read_unaligned σ h seg hseg a 16 (by decide) _]
  exact Logical_Mem_Read_det_sz σ h seg hseg a 16 (by decide) (by decide) .Memory_Read (by decide) i hload hl0 hln

/-- A 16-byte unaligned read faults where Kraken's load fails. -/
theorem Logical_Mem_Read_fault16u (st : MachineState) (σ : St) (h : Inv σ) (hr : Rel st σ) (seg : Segment)
    (hseg : NullData seg) (a : BitVec 64) (P : Bits × St → Prop)
    (hQ : ¬ ∃ i, Mem.loadInt st.data.dmem a 16 = some i) :
    ¬ ((Logical_Mem_Read seg ⟨64, a⟩ 128 .Memory_Read .Explicitly_Unaligned).run σ).All P := by
  rw [show (128 : Int) = ((16 : Nat) : Int) * 8 from rfl, Logical_Mem_Read_unaligned σ h seg hseg a 16 (by decide) _]
  cases hl : Mem.loadInt st.data.dmem a 16 with
  | some i => exact absurd ⟨i, hl⟩ hQ
  | none => exact Logical_Mem_Read_fault σ h seg hseg a 16 (by decide) _ (hr.mem ▸ hl) P

/-- A 16-byte unaligned store to a mapped address. -/
theorem Logical_Mem_Write_det16u (st : MachineState) (σ : St) (h : Inv σ) (hr : Rel st σ) (seg : Segment)
    (hseg : NullData seg) (a : BitVec 64) (j : Int)
    (hload : Mem.loadInt st.data.dmem a 16 = some j) (v : BitVec 128) :
    ((Logical_Mem_Write seg ⟨64, a⟩ ⟨128, v⟩ .Explicitly_Unaligned).run σ).Det
      ((), { σ with mem := σ.mem.storeBytes a (wbytes 16 v) }) := by
  obtain ⟨hl0, hln⟩ := low_of_load _ hr.memLow a 16 (by decide) j hload
  rw [← hr.mem] at hload
  rw [show (⟨128, v⟩ : Bits) = ⟨8 * 16, v⟩ from rfl, Logical_Mem_Write_unaligned σ h seg hseg a 16 (by decide) v]
  exact Logical_Mem_Write_det σ h seg hseg a 16 (by decide) j hload hl0 hln v

/-- A 16-byte unaligned store faults unless the address is mapped. -/
theorem Logical_Mem_Write_fault16u (st : MachineState) (σ : St) (h : Inv σ) (hr : Rel st σ) (seg : Segment)
    (hseg : NullData seg) (a : BitVec 64) (v : BitVec 128) (P : Unit × St → Prop)
    (hQ : ¬ ∃ j, Mem.loadInt st.data.dmem a 16 = some j) :
    ¬ ((Logical_Mem_Write seg ⟨64, a⟩ ⟨128, v⟩ .Explicitly_Unaligned).run σ).All P := by
  rw [show (⟨128, v⟩ : Bits) = ⟨8 * 16, v⟩ from rfl, Logical_Mem_Write_unaligned σ h seg hseg a 16 (by decide) v]
  cases hl : Mem.loadInt st.data.dmem a 16 with
  | some j => exact absurd ⟨j, hl⟩ hQ
  | none => exact Logical_Mem_Write_fault σ h seg hseg a 16 (by decide) (hr.mem ▸ hl) v P

/-- An encoding's `F2`/`F3` prefix is its form's mandatory one, if any. -/
theorem encode_rep {i : Instr} {choice : Nat} {val : Val} {e : Enc} (he : encode i choice val = some e)
    (hl : i.legacy = true := by addr64_tac) :
    e.fields.rep = RepPrefix.ofMandatory e.form.encoding.mandatoryPrefix := by
  obtain ⟨r, hr, wide, hm⟩ := mem_encodings (mem_of_encode he)
  have hok := rows_ok i val hl r hr
  simp only [Row.encode] at hm
  cases hf : r.places.foldlM (Place.apply val wide) r.base with
  | none => simp [hf] at hm
  | some f =>
    simp only [hf] at hm
    obtain ⟨-, -, hform, hfld, -⟩ := finish_layout f r.form r.operandSize e hm
    obtain ⟨-, -, hpr, -⟩ := foldlM_pre val wide r.places r.base f hf
    rw [hfld, hform, hpr, (show r.base.rep = _ from hok.1.rep)]; rfl

/-! ## At a 32-bit address size

A legacy SSE instruction at a 32-bit address size has its rows at 64 bits with a `67` (`rows32`),
when its memory operand is in scope there, and no rows otherwise. -/

/-- A row of the legacy SSE instruction `op` at address size `aw` (`AddrW`), given that its rows at
32 bits are those at 64 with a `67` (`rows32`): a row at 64 bits, with a `67` exactly at 32. -/
theorem avx_rowsA {aw : Width} (haw : AddrW aw) {v : AvxWidth} (op : AvxOperation v) (hv : op.vex = false)
    (m : Option AddrExpr) (val : Val) (h32 : rows (.avx .W32 v op) val = rows32 m (rows (.avx .W64 v op) val))
    (r : Row) (hr : r ∈ rows (.avx aw v op) val) :
    ∃ r₀ ∈ rows (.avx .W64 v op) val, r = r₀.withAsz (aw == .W32) := by
  rcases haw with rfl | rfl
  · rw [h32] at hr; unfold rows32 at hr
    split at hr
    · obtain ⟨r₀, h₀, rfl⟩ := List.mem_map.mp hr
      exact ⟨r₀, h₀, rfl⟩
    · cases hr
  · exact ⟨r, hr, (Row.withAsz_false_of_ok (rows_ok64_avx v op val hv r hr)).symm⟩

/-- What `encode` gives at address size `aw` (`AddrW`) for a legacy SSE instruction whose rows at 32
bits are those at 64 with a `67` (`rows32`), and whose only row at 64 bits, for `r` among
`xmm0`..`xmm15`, is form `f` with register `r` in `ModRM.reg` and the memory operand in `ModRM.r/m`:
a `67` exactly at 32 bits, and no operand-size prefix if `f` has no mandatory prefix. -/
theorem encode_sse_memA {aw : Width} (haw : AddrW aw) {v : AvxWidth} (op : AvxOperation v) (hv : op.vex = false)
    (mm : Option AddrExpr) (h32 : ∀ val, rows (.avx .W32 v op) val = rows32 mm (rows (.avx .W64 v op) val))
    (f : FormName) (r : RegMm) (m : AddrExpr) (choice : Nat) (val : Val) (e : Enc)
    (hrows : ∀ val, rows (.avx .W64 v op) val = if r.num < 16 then [row0 f [.reg r.num false false, .rmMem m]] else [])
    (hdig : f.digits = []) (he : encode (.avx aw v op) choice val = some e) :
    r.num < 16 ∧ e.form = f ∧ e.fields.asz = (aw == .W32) ∧
    (f.encoding.mandatoryPrefix = none → e.fields.osz = false) ∧
    ∃ wide md rm b x tail, memFields val wide m = some (md, rm, b, x, tail) ∧
      e.fields.modrm = some (md, r.num % 8, rm) ∧ e.fields.rexR = r.num / 8 ∧ e.fields.rexB = b ∧
      e.fields.rexX = x ∧ ∃ pre : List UInt8, pre.length = e.ipOffset ∧ e.bytes = pre ++ tail ++ [] ∧
      e.bytes.length ≤ 15 := by
  obtain ⟨r₁, hr₁, wide, hm⟩ := mem_encodings (mem_of_encode he)
  obtain ⟨r₀, hr₀, rfl⟩ := avx_rowsA haw op hv mm val (h32 val) r₁ hr₁
  generalize (aw == .W32) = a at hm ⊢
  rw [hrows] at hr₀
  by_cases hd : r.num < 16 <;>
    simp only [hd, ite_true, ite_false, List.mem_cons, List.not_mem_nil, or_false] at hr₀
  subst hr₀
  obtain ⟨hform, -, -, md, rm, b, x, tail, hmf, hfl, pre, hpre, hb, h15⟩ :=
    encode_mem_rowA val wide _ _ _ _ a rfl (FormName.opcodeBytes_length _) (.reg r.num false false) trivial m []
      (pre_len_le _ _) (Or.inl ⟨by simp [Row.withAsz, row0, formRow, hdig], rfl⟩) e hm
  exact ⟨hd, hform, by simp [hfl], fun hnp => by simp [hfl, hnp, row0, formRow], wide, md, rm, b, x, tail, hmf,
    by simp [hfl, Place.regBits], by simp [hfl, Place.regBits], by simp [hfl], by simp [hfl], pre, hpre, hb, h15⟩

/-- A legacy SSE instruction at a 32-bit address size whose rows are those at 64 bits with a `67`
(`rows32`, for memory operand `m`) has `MatchesSDM` and `Placeable` if it does when `m` is a memory
operand in scope there (`AddrExpr.inScope32`): otherwise it has no rows. -/
theorem avx32_of_mem {v : AvxWidth} (op : AvxOperation v) (m : Option AddrExpr)
    (h32 : ∀ val, rows (.avx .W32 v op) val = rows32 m (rows (.avx .W64 v op) val))
    (hm : ∀ a, m = some a → a.inScope32 = true → MatchesSDM (.avx .W32 v op) ∧ Placeable (.avx .W32 v op)) :
    MatchesSDM (.avx .W32 v op) ∧ Placeable (.avx .W32 v op) := by
  cases h : memInScope32 m
  · exact matches_of_no_rows _ fun val => by rw [h32]; unfold rows32; rw [h]; rfl
  · rcases m with _ | a
    · cases h
    · exact hm a rfl h

/-- An SSE instruction at a 32-bit address size with no rows at 64 bits has none. -/
theorem avx32_no_rows {v : AvxWidth} (op : AvxOperation v) (m : Option AddrExpr)
    (h32 : ∀ val, rows (.avx .W32 v op) val = rows32 m (rows (.avx .W64 v op) val))
    (h64 : ∀ val, rows (.avx .W64 v op) val = []) :
    MatchesSDM (.avx .W32 v op) ∧ Placeable (.avx .W32 v op) :=
  matches_of_no_rows _ fun val => by
    rw [h32, h64]; unfold rows32; split <;> rfl

/-- `Placeable` at a 32-bit address size, for a memory operand `m` in scope there, from the one row
at 64 bits. -/
theorem placeable32_of_one_row {v : AvxWidth} (op : AvxOperation v) (m : AddrExpr) (hm : m.inScope32 = true)
    (r₀ : Row) (h32 : ∀ val, rows (.avx .W32 v op) val = rows32 (some m) (rows (.avx .W64 v op) val))
    (h64 : ∀ val, rows (.avx .W64 v op) val = [r₀]) : Placeable (.avx .W32 v op) :=
  placeable_of_rows32_one _ (some m) r₀ (fun val => by rw [h32, h64]) hm

/-- A legacy SSE instruction at a 32-bit address size, with a memory operand `m` in scope there,
whose rows at 64 bits are one row `r₀` when `c` holds and none otherwise: `MatchesSDM` and
`Placeable` from `MatchesSDM` when `c` holds. -/
theorem sse32_of_row {v : AvxWidth} (op : AvxOperation v) (m : AddrExpr) (hm : m.inScope32 = true)
    (h32 : ∀ val, rows (.avx .W32 v op) val = rows32 (some m) (rows (.avx .W64 v op) val))
    (c : Prop) [Decidable c] (r₀ : Row) (h64 : ∀ val, rows (.avx .W64 v op) val = if c then [r₀] else [])
    (hmatch : c → MatchesSDM (.avx .W32 v op)) :
    MatchesSDM (.avx .W32 v op) ∧ Placeable (.avx .W32 v op) := by
  by_cases hc : c
  · exact ⟨hmatch hc, placeable32_of_one_row op m hm r₀ h32 fun val => by rw [h64, if_pos hc]⟩
  · exact avx32_no_rows op _ h32 fun val => by rw [h64, if_neg hc]

/-- Every shape of a two-operand legacy SSE instruction `k` at a 32-bit address size, whose rows
there are those at 64 bits with a `67` (`rows32`, for the memory operand `avxMem?`) and which has no
rows above 128 bits: from its proofs for a load and a store with a memory operand in scope at 32
bits (`AddrExpr.inScope32`). Every other shape has no rows. -/
theorem sse32_proved (k : ∀ {v : AvxWidth}, AvxDst v → AvxRegOrMem v → AvxOperation v)
    (h32 : ∀ {v} (dst : AvxDst v) (src : AvxRegOrMem v) val,
      rows (.avx .W32 v (k dst src)) val = rows32 (avxMem? dst src) (rows (.avx .W64 v (k dst src)) val))
    (hwide : ∀ {v} (dst : AvxDst v) (src : AvxRegOrMem v) val, v ≠ .W128 → rows (.avx .W64 v (k dst src)) val = [])
    (hload : ∀ d m, m.inScope32 = true →
      MatchesSDM (.avx .W32 .W128 (k (.avx (.xmm d)) (.mem m))) ∧ Placeable (.avx .W32 .W128 (k (.avx (.xmm d)) (.mem m))))
    (hstore : ∀ m s, m.inScope32 = true →
      MatchesSDM (.avx .W32 .W128 (k (.mem m) (.avx (.xmm s)))) ∧ Placeable (.avx .W32 .W128 (k (.mem m) (.avx (.xmm s)))))
    {v : AvxWidth} (dst : AvxDst v) (src : AvxRegOrMem v) :
    MatchesSDM (.avx .W32 v (k dst src)) ∧ Placeable (.avx .W32 v (k dst src)) := by
  refine avx32_of_mem _ (avxMem? dst src) (h32 dst src) fun a ha hs => ?_
  rcases dst with (d | d | d) | m <;> rcases src with (s | s | s) | m' <;> cases ha
  all_goals first
    | exact hload _ _ hs
    | exact hstore _ _ hs
    | exact avx32_no_rows _ _ (h32 _ _) fun val => hwide _ _ val (by decide)

end KrakenSDM.Spec
