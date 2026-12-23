module

public import KrakenASL.Proofs.CondSel

/-! # Shifts by a register, and bit and byte manipulation

`LSLV`, `LSRV`, `ASRV`, `RORV` (the register forms of `LSL`, `LSR`, `ASR`, `ROR`) and `CLZ`, `CLS`,
`RBIT`, `REV16`, `REV32`, `REV`. Each writes a function of its register operands to `Rd` (or to
nothing, for `XZR`), so they share one agreement proof (`dp_matches_of`) with the post-states of
`Proofs/CondSel.lean`, and differ in the spec's closed form (`*_cls`).

The spec computes the bit counts and the reversals with loops: `HighestSetBit` (for `CLZ` and `CLS`)
is a descending loop with an early return, closed by `forIn_find_run`; `RBIT` and `Reverse` (for the
`REV` family) assign one slice per iteration, closed by `forIn_bits_run`, and the resulting folds of
slice assignments are read bit by bit with `foldl_setV`. -/

@[expose] public section

open Kraken.AArch64

namespace KrakenASL.Proofs.ShiftBits

open KrakenASL KrakenASL.Spec KrakenASL.Asl KrakenASL.Proofs KrakenASL.Proofs.Branch KrakenASL.Proofs.CondSel

/-! ## Agreement from a closed form -/

/-- Soundness and completeness of an instruction that writes `f s` to `d`, from the spec's closed
form. -/
theorem dp_matches_of [Kraken.Labels] {w : RegWidth} (d : RegOrZr w) (cls : Cls) (wd : BitVec 32)
    (hm : cls.encodings.any (·.matches wd) = true) (f : MachineData → BitVec w.bits)
    (hcls : ∀ σ s pc, Rel ⟨s, pc⟩ σ →
      (cls.run ⟨32, wd⟩).run σ = .ok ((), wrPost σ (zrField d).toNat ((f s).setWidth 64)))
    (o : Operation w) (p : Std.Rco Int64)
    (hk : ∀ s (post : MachineState → Prop), (KrakenASL.Kraken.run ⟨w, o⟩ s p).All post ↔
      post ⟨{ s with regs := s.regs.setRegOrZr d (f s) }, p.upper⟩) :
    SoundForAnyPC ⟨w, o⟩ ⟨cls, wd⟩ p ∧ CompleteForAnyPC ⟨w, o⟩ ⟨cls, wd⟩ p := by
  have harm : ∀ s pc σ, Rel ⟨s, pc⟩ σ →
      Arm.run ⟨cls, wd⟩ σ = .ok ((), csPost σ (zrField d).toNat ((f s).setWidth 64)) := by
    intro s pc σ hrel
    rw [arm_run_of _ σ _ hm (hcls _ s pc (rel_kb s pc σ hrel))]
    rw [ite_eq_right_of_eq_false _ _ (by rw [wrPost_kb]; exact eq_false Bool.false_ne_true)]
    rfl
  refine ⟨fun s σ post hs hkr => ?_, fun s σ post hs ha => ?_⟩
  · rw [hk] at hkr
    rw [harm s _ σ hs.rel]
    exact ⟨hs.inv.of_fixed (csPost_fixed ..), csPost_fixed .., _,
      rel_post s _ _ σ hs.rel d _ (lr_eq p hs.len).symm, hkr⟩
  · rw [harm s _ σ hs.rel] at ha
    rw [hk]
    exact ha _ (rel_post s _ _ σ hs.rel d _ (lr_eq p hs.len).symm)

/-! ## The spec's shifts -/

section

attribute [local simp] Asl.assert Bits.slice «ZeroExtend-1» «Zeros-1» Asl.Int.slice Bits.concat Bits.lit Bits.eq
  Asl.checkInt

theorem LSL_run (σ : St) (N sh : Nat) (x : BitVec N) (h : sh < N) :
    (LSL N ⟨N, x⟩ sh).run σ = .ok (⟨N, x <<< sh⟩, σ) := by
  have h1 : ((sh : Int) < N) := by omega
  simp [LSL, h1, show (sh : Int) ≤ N - 1 by omega, show (0:Int) ≤ -sh + N by omega,
    show -(sh:Int) + N ≤ N by omega, -Outcome.ok.injEq]
  refine congrArg (fun b => Outcome.ok (b, σ)) (Bits.ext' ?_ ?_)
  · simp; omega
  · simp only [BitVec.toNat_append, BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_shiftLeft]
    have e : (-1 * (sh:Int) + N).toNat = N - sh := by omega
    rw [e]
    simp only [Nat.shiftLeft_eq, Nat.zero_mod, Nat.or_zero]
    rw [show 2 ^ N = 2 ^ (N - sh) * 2 ^ sh by rw [← Nat.pow_add]; congr 1; omega, Nat.mul_mod_mul_right]

theorem LSR_run (σ : St) (N sh : Nat) (x : BitVec N) (h : sh < N) :
    (LSR N ⟨N, x⟩ sh).run σ = .ok (⟨N, x >>> sh⟩, σ) := by
  have h1 : ((sh : Int) < N) := by omega
  simp [LSR, h1, show (sh : Int) ≤ N - 1 by omega, show (0:Int) ≤ -sh + N by omega,
    show -(sh:Int) + N ≤ N by omega, show (sh:Int) + (-sh + N) ≤ N by omega,
    show (0:Int) ≤ N - (-sh + N) by omega, -Outcome.ok.injEq]
  refine congrArg (fun b => Outcome.ok (b, σ)) (Bits.ext' ?_ ?_)
  · simp; omega
  · simp only [BitVec.toNat_append, BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_ushiftRight]
    have e : (-1 * (sh:Int) + N).toNat = N - sh := by omega
    rw [e]
    simp only [Nat.zero_mod, Nat.zero_shiftLeft, Nat.zero_or]
    apply Nat.mod_eq_of_lt
    rw [Nat.shiftRight_eq_div_pow, Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← Nat.pow_add,
      show N - sh + sh = N by omega]
    exact x.isLt

theorem Bits.ext_bits {a b : Nat} {v : BitVec a} {y : BitVec b} (h : a = b)
    (hv : ∀ i (hi : i < b), v[i]'(h ▸ hi) = y[i]) : (⟨a, v⟩ : Bits) = ⟨b, y⟩ := by
  subst h; congr; ext i hi; exact hv i hi

theorem SE_gen (σ : St) (N k : Nat) (hk : 1 ≤ k) (hkN : k ≤ N) (x : BitVec k) :
    («SignExtend-1» N k ⟨k, x⟩).run σ = .ok (⟨N, x.signExtend N⟩, σ) := by
  simp [«SignExtend-1», «Replicate-1», «Ones-1», show (k:Int) ≤ N by omega, show (1:Int) ≤ k by omega,
    show (0:Int) ≤ N - k by omega, Bits.not, -Outcome.ok.injEq]
  have hms := msb_shift x (by omega)
  by_cases hb : x.toNat >>> (k - 1) % 2 = 1 <;> simp only [hb, ite_true, ite_false, Outcome.map_ok] <;>
    simp only [hb, eq_iff_iff, true_iff, false_iff, Bool.not_eq_true] at hms
  all_goals
    refine congrArg (fun b => Outcome.ok (b, σ)) (Bits.ext_bits (by omega) fun i hi => ?_)
    simp only [BitVec.getElem_append, BitVec.getElem_signExtend, BitVec.getElem_allOnes, BitVec.getElem_zero]
    split <;> simp_all [BitVec.msb_eq_getLsbD_last]

theorem ASR_run (σ : St) (N sh : Nat) (x : BitVec N) (h : sh < N) :
    (ASR N ⟨N, x⟩ sh).run σ = .ok (⟨N, x.sshiftRight sh⟩, σ) := by
  have h1 : ((sh : Int) < N) := by omega
  have e : (-1 * (sh:Int) + N) = ((N - sh : Nat) : Int) := by omega
  have hm : (if (sh:Int) < N - 1 then (sh:Int) else N - 1) = sh := by split <;> omega
  have e2 : -(sh:Int) + N = ((N - sh : Nat) : Int) := by omega
  have e3 : (-1 * (sh:Int) + N).toNat = N - sh := by omega
  simp [ASR, «Min-1», hm, show (sh : Int) ≥ 0 by omega, show (sh : Int) ≤ N - 1 by omega,
    show (sh:Int) + (-sh + N) ≤ N by omega, show (0:Int) ≤ -sh + N by omega, e2, e3]
  rw [ite_eq_left (by omega)]
  simp only [Asl.Outcome.ok_bind, Outcome.ok_bind']
  generalize hk : (-1 * (sh:Int) + N).toNat = k
  obtain rfl : k = N - sh := by omega
  rw [SE_gen σ N (N - sh) (by omega) (by omega)]
  refine congrArg (fun b => Outcome.ok (b, σ)) (Bits.ext_bits rfl fun i hi => ?_)
  simp only [BitVec.getElem_signExtend, BitVec.getElem_sshiftRight]
  by_cases hi' : i < N - sh
  · simp [hi', show sh + i < N by omega, Nat.add_comm]
  · simp only [hi', show ¬ sh + i < N by omega, dite_false]
    simp [BitVec.msb_eq_getLsbD_last, show sh + (N - sh - 1) = N - 1 by omega]
    omega

theorem ROR_run (σ : St) (N sh : Nat) (x : BitVec N) (h : sh < N) :
    (ROR N ⟨N, x⟩ sh).run σ = .ok (⟨N, x.rotateRight sh⟩, σ) := by
  have hN : (N : Int) ≠ 0 := by omega
  have hm : (sh : Int).emod N = sh := Int.emod_eq_of_lt (by omega) (by omega)
  simp [ROR, Asl.mod, show N ≠ 0 by omega, show 0 < N by omega, hm,
    show (sh : Int) ≤ N - 1 by omega, show (0:Int) ≤ -sh + N by omega,
    show (sh:Int) ≤ N by omega, show (sh:Int) + (-sh + N) ≤ N by omega, -Outcome.ok.injEq]
  generalize hk : (-1 * (sh:Int) + N).toNat = k
  obtain rfl : k = N - sh := by omega
  refine congrArg (fun b => Outcome.ok (b, σ)) (Bits.ext_bits (by omega) fun i hi => ?_)
  simp only [BitVec.getElem_append, BitVec.getElem_rotateRight, BitVec.getElem_setWidth,
    Nat.mod_eq_of_lt h]
  split
  · simp [BitVec.getLsbD_ushiftRight, Nat.add_comm, BitVec.getLsbD_eq_getElem (show sh + i < N by omega)]
  · rw [BitVec.getLsbD_eq_getElem]

theorem fld2 (sf : BitVec 1) (rm : BitVec 5) (opc : BitVec 6) (rn rd : BitVec 5) :
    ((dp2Word sf rm opc rn rd : BitVec 32) >>> 31).setWidth 1 = sf ∧
    ((dp2Word sf rm opc rn rd : BitVec 32) >>> 29).setWidth 1 = 0 ∧
    ((dp2Word sf rm opc rn rd : BitVec 32) >>> 16).setWidth 5 = rm ∧
    ((dp2Word sf rm opc rn rd : BitVec 32) >>> 10).setWidth 2 = opc.setWidth 2 ∧
    ((dp2Word sf rm opc rn rd : BitVec 32) >>> 5).setWidth 5 = rn ∧
    ((dp2Word sf rm opc rn rd : BitVec 32) >>> 0).setWidth 5 = rd := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ext i hi <;>
    simp only [dp2Word, BitVec.getElem_setWidth, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_append,
      BitVec.getLsbD_setWidth] <;>
    rcases i with _|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|i <;> first | omega | simp

/-- Which shift class is which: its opcode (`0010` and the shift type) and the shift it applies. -/
def IsSh {n : Nat} (cls : Cls) (opc : BitVec 6) (f : BitVec n → Nat → BitVec n) : Prop :=
  cls = .instr_lslv ∧ opc = 8 ∧ f = (fun x s => x <<< s) ∨
  cls = .instr_lsrv ∧ opc = 9 ∧ f = (fun x s => x.ushiftRight s) ∨
  cls = .instr_asrv ∧ opc = 10 ∧ f = (fun x s => x.sshiftRight s) ∨
  cls = .instr_rorv ∧ opc = 11 ∧ f = (fun x s => x.rotateRight s)

theorem sh_cls (σ : St) (s : MachineData) (pc : Int64) (hrel : Rel ⟨s, pc⟩ σ) {w : RegWidth}
    (d n m : RegOrZr w) (opc : BitVec 6) (cls : Cls) (f : BitVec w.bits → Nat → BitVec w.bits)
    (hc : IsSh cls opc f) :
    (cls.run ⟨32, dp2Word (sfBit w) (zrField m) opc (zrField n) (zrField d)⟩).run σ =
      .ok ((), wrPost σ (zrField d).toNat
        ((f (s.regs.getRegOrZr n) ((s.regs.getRegOrZr m).toNat % w.bits)).setWidth 64)) := by
  obtain ⟨f1, f2, f3, f4, f5, f6⟩ := fld2 (sfBit w) (zrField m) opc (zrField n) (zrField d)
  have hds : ((32 : Int) * 2 ^ (sfBit w).toNat) = (w.bits : Int) := by cases w <;> decide
  have hs : (shl 32 ({ w := 1, v := sfBit w } : Bits).UInt : M Int) = pure (w.bits : Int) := by
    simp [shl, Bits.UInt, hds]
  have hud : ({ w := 5, v := zrField d } : Bits).UInt = ((zrField d).toNat : Int) := rfl
  have hun : ({ w := 5, v := zrField n } : Bits).UInt = ((zrField n).toNat : Int) := rfl
  have hum : ({ w := 5, v := zrField m } : Bits).UInt = ((zrField m).toNat : Int) := rfl
  have hpos : 0 < w.bits := by cases w <;> decide
  have hmod : (Asl.mod (Bits.UInt ⟨w.bits, s.regs.getRegOrZr m⟩) (w.bits : Int) : M Int) =
      pure (((s.regs.getRegOrZr m).toNat % w.bits : Nat) : Int) := by
    simp only [Asl.mod, Bits.UInt, show (0 : Int) < w.bits by omega, if_true]; rfl
  have hlt := Nat.mod_lt (s.regs.getRegOrZr m).toNat hpos
  rcases hc with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
  · simp only [Cls.run, instr_lslv, instr_lsrv, instr_asrv, instr_rorv, bind_run]
    simp only [Int.reduceSub, Int.reduceAdd]
    simp (disch := decide) only [slice_word]
    simp only [Int.reduceToNat, f1, f2, f3, f4, f5, f6, pure_run, Outcome.ok_bind']
    rw [hud, hun, hum, hs]
    simp only [pure_run, Outcome.ok_bind', DecodeShift, Bits.eq, Bits.lit]
    simp (config := { decide := true }) only [ite_true, ite_false, pure_run, Outcome.ok_bind']
    simp only [bind_run, X_w_run σ s pc hrel, Outcome.ok_bind', hmod, pure_run, ShiftReg]
    simp (config := { decide := true }) only [ite_true, ite_false, bind_run, pure_run, Outcome.ok_bind',
      LSL_run _ _ _ _ hlt, LSR_run _ _ _ _ hlt, ASR_run _ _ _ _ hlt, ROR_run _ _ _ _ hlt]
    exact Xw_zr_run σ d _

end

/-! ## Loops -/

theorem forIn_yield_run {α β : Type} (l : List α) (init : β) (body : α → β → M (ForInStep β))
    (g : β → α → β) (σ : St) (h : ∀ a ∈ l, ∀ b, (body a b).run σ = .ok (.yield (g b a), σ)) :
    (forIn l init body).run σ = .ok (l.foldl g init, σ) := by
  induction l generalizing init with
  | nil => rfl
  | cons a l ih =>
    simp only [List.forIn_cons, bind_run, h a (by simp), Outcome.ok_bind', List.foldl_cons]
    exact ih _ (fun a' ha' b => h a' (by simp [ha']) b)

theorem forIn_find_run {α γ : Type} (l : List α) (body : α → Option γ × Unit → M (ForInStep (Option γ × Unit)))
    (p : α → Bool) (f : α → γ) (σ : St)
    (h : ∀ a ∈ l, (body a (none, ())).run σ = .ok (if p a then .done (some (f a), ()) else .yield (none, ()), σ)) :
    (forIn l (none, ()) body).run σ = .ok (((l.find? p).map f, ()), σ) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.forIn_cons, bind_run, h a (by simp), Outcome.ok_bind', List.find?_cons]
    cases p a
    · exact ih (fun a' ha' => h a' (by simp [ha']))
    · rfl

/-- `[n, n - 1, ..., 0]`. -/
def dn (n : Nat) : List Nat := (List.range (n + 1)).map (n - ·)

theorem dn_succ (n : Nat) : dn (n + 1) = (n + 1) :: dn n := by
  unfold dn
  rw [List.range_succ_eq_map, List.map_cons, List.map_map, Nat.sub_zero]
  congr 1
  apply List.map_congr_left; intro k _; simp only [Function.comp]; omega

theorem mem_dn {n i : Nat} (h : i ∈ dn n) : i ≤ n := by
  simp only [dn, List.mem_map, List.mem_range] at h; omega

/-- The spec's descending loop over `[N - 1, ..., 0]`, as a list of integers. -/
theorem desc_list (N : Nat) (hN : 0 < N) :
    List.map (fun k => (N : Int) - 1 - Int.ofNat k) (List.range ((N : Int) - 1 - 0 + 1).toNat) =
      (dn (N - 1)).map (fun i : Nat => (i : Int)) := by
  rw [show ((N : Int) - 1 - 0 + 1).toNat = N - 1 + 1 by omega, dn, List.map_map]
  apply List.map_congr_left; intro k hk
  simp only [List.mem_range] at hk
  simp only [Function.comp, Int.ofNat_eq_natCast]; omega

theorem bit1_eq {N : Nat} (x : BitVec N) (k : Nat) :
    ((BitVec.setWidth 1 (x >>> k)).toNat == 1) = x.getLsbD k := by
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.pow_one, BitVec.getLsbD, Nat.testBit,
    Nat.one_and_eq_mod_two]
  rcases Nat.mod_two_eq_zero_or_one (x.toNat >>> k) with h | h <;> simp [h]

theorem hsb_run (σ : St) (N : Nat) (hN : 0 < N) (x : BitVec N) :
    (HighestSetBit N ⟨N, x⟩).run σ =
      .ok ((match (dn (N - 1)).find? (x.getLsbD ·) with | some i => (i : Int) | none => -1), σ) := by
  unfold HighestSetBit
  rw [desc_list N hN]
  simp only [bind_run]
  rw [forIn_find_run _ _ (fun i : Int => x.getLsbD i.toNat) (fun i => i) σ]
  · have hc : ((fun i : Int => x.getLsbD i.toNat) ∘ fun i : Nat => (i : Int)) = (fun i => x.getLsbD i) := by
      funext i; simp
    simp only [Outcome.ok_bind', List.find?_map, hc]
    cases hf : List.find? (fun i => x.getLsbD i) (dn (N - 1)) <;>
      simp [Asl.checkInt, show (-1 : Int) ≤ N - 1 by omega]
  · intro a ha
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp ha
    have hk' := mem_dn hk
    simp [Bits.slice, Bits.eq, Bits.lit, Asl.checkInt, show (k : Int) + 1 ≤ N by omega,
      show (k : Int) ≤ N - 1 by omega]
    have hb : (x.toNat >>> k % 2 = 1) = (x.getLsbD k = true) := by
      rw [BitVec.getLsbD, Nat.testBit, Nat.one_and_eq_mod_two]
      rcases Nat.mod_two_eq_zero_or_one (x.toNat >>> k) with h | h <;> simp [h]
    by_cases h : x.getLsbD k = true <;> simp [hb, h]

theorem clzAuxRec_eq {w : Nat} (x : BitVec w) (n : Nat) :
    x.clzAuxRec n = match (dn n).find? (x.getLsbD ·) with
      | some i => BitVec.ofNat w (w - 1 - i) | none => BitVec.ofNat w w := by
  induction n with
  | zero =>
    simp only [BitVec.clzAuxRec, show dn 0 = [0] from rfl, List.find?_cons, List.find?_nil]
    cases x.getLsbD 0 <;> rfl
  | succ n ih =>
    rw [BitVec.clzAuxRec, dn_succ, List.find?_cons, ih]
    cases x.getLsbD (n + 1) <;> rfl

/-- The spec's leading-zero count, `N - 1 - HighestSetBit(x)`, is Kraken's `clz`. -/
theorem clz_of_hsb {N : Nat} (hN : 0 < N) (x : BitVec N) :
    BitVec.ofInt N ((N : Int) - 1 - (match (dn (N - 1)).find? (x.getLsbD ·) with
      | some i => (i : Int) | none => -1)) = x.clz := by
  rw [BitVec.clz_eq_clzAuxRec, clzAuxRec_eq]
  cases hf : (dn (N - 1)).find? (x.getLsbD ·) with
  | none =>
    simp only [show (N : Int) - 1 - -1 = ((N : Nat) : Int) by omega, BitVec.ofInt_natCast]
  | some i =>
    have hi := mem_dn (List.mem_of_find?_eq_some hf)
    simp only [show (N : Int) - 1 - i = ((N - 1 - i : Nat) : Int) by omega, BitVec.ofInt_natCast]

theorem find?_congr {α : Type} {p q : α → Bool} : ∀ {l : List α}, (∀ a ∈ l, p a = q a) → l.find? p = l.find? q
  | [], _ => rfl
  | a :: l, h => by
    rw [List.find?_cons, List.find?_cons, h a (by simp), find?_congr (fun b hb => h b (by simp [hb]))]

/-- Where `q` is clear above bit `n`, the highest bit where `q` differs from the bit above it is
`q`'s highest set bit. -/
theorem xor_find (q : Nat → Bool) (n : Nat) (h : q (n + 1) = false) :
    (dn n).find? (fun j => q (j + 1) ^^ q j) = (dn n).find? q := by
  induction n with
  | zero =>
    simp only [show dn 0 = [0] from rfl, List.find?_cons, List.find?_nil, h, Bool.false_xor]
  | succ n ih =>
    rw [dn_succ, List.find?_cons, List.find?_cons, h, Bool.false_xor]
    cases hq : q (n + 1)
    · simp only [ih hq]
    · rfl

theorem ofNat_succ_sub_one (m k : Nat) : BitVec.ofNat m (k + 1) - 1#m = BitVec.ofNat m k := by
  rw [← BitVec.ofNat_add_ofNat, BitVec.add_sub_cancel]

/-- The spec's leading-sign-bit count is Kraken's. -/
theorem cls_of_hsb (n : Nat) (x : BitVec (n + 2)) :
    BitVec.ofInt (n + 2) ((n : Int) -
      (match (dn n).find? (((x >>> 1).setWidth (n + 1) ^^^ x.setWidth (n + 1)).getLsbD ·) with
        | some i => (i : Int) | none => -1)) =
      (if x.msb then (~~~x).clz else x.clz) - 1#(n + 2) := by
  generalize hq : (if x.msb then ~~~x else x) = q
  have hc : (if x.msb then (~~~x).clz else x.clz) = q.clz := by rw [← hq]; split <;> rfl
  have htop : q.getLsbD (n + 1) = false := by
    rw [← hq]; split <;> rename_i hm <;> simp_all [BitVec.msb_eq_getLsbD_last]
  have hy : (dn n).find? (((x >>> 1).setWidth (n + 1) ^^^ x.setWidth (n + 1)).getLsbD ·) =
      (dn n).find? (q.getLsbD ·) := by
    rw [← xor_find (q.getLsbD ·) n htop]
    apply find?_congr
    intro j hj
    have hj := mem_dn hj
    rw [← hq]
    simp only [BitVec.getLsbD_xor, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight,
      show j < n + 1 by omega, decide_true, Bool.true_and]
    split
    · simp only [BitVec.getLsbD_not, show j < n + 2 by omega, show j + 1 < n + 2 by omega, decide_true,
        Bool.true_and, Nat.add_comm 1 j]
      cases x.getLsbD (j + 1) <;> cases x.getLsbD j <;> rfl
    · rw [Nat.add_comm 1 j]
  rw [hy, hc, BitVec.clz_eq_clzAuxRec, clzAuxRec_eq, show n + 2 - 1 = n + 1 by omega, dn_succ,
    List.find?_cons, htop]
  cases hf : (dn n).find? (q.getLsbD ·) with
  | none =>
    simp only [show (n : Int) - -1 = ((n + 1 : Nat) : Int) by omega, BitVec.ofInt_natCast]
    rw [show n + 2 = (n + 1) + 1 from rfl, ofNat_succ_sub_one]
  | some i =>
    have hi := mem_dn (List.mem_of_find?_eq_some hf)
    simp only [show (n : Int) - i = ((n - i : Nat) : Int) by omega, BitVec.ofInt_natCast]
    rw [show n + 1 - i = (n - i) + 1 by omega, ofNat_succ_sub_one]

/-- `r` with bits `lo` to `lo + M - 1` replaced by `y`, as the spec's slice assignment computes it. -/
def setV {N M : Nat} (r : BitVec N) (lo : Nat) (y : BitVec M) : BitVec N :=
  (r &&& ~~~((BitVec.allOnes M).setWidth N <<< lo)) ||| (y.setWidth N <<< lo)

theorem getLsbD_setV {N M : Nat} (r : BitVec N) (lo : Nat) (y : BitVec M) (j : Nat) (hj : j < N) :
    (setV r lo y).getLsbD j = if lo ≤ j ∧ j < lo + M then y.getLsbD (j - lo) else r.getLsbD j := by
  simp only [setV, BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_shiftLeft,
    BitVec.getLsbD_setWidth, BitVec.getLsbD_allOnes, hj, decide_true, Bool.true_and]
  by_cases h1 : lo ≤ j
  · by_cases h2 : j < lo + M
    · simp [h1, h2, show ¬ j < lo by omega, show j - lo < N by omega, show j - lo < M by omega]
    · simp [h1, h2, show ¬ j < lo by omega, show ¬ j - lo < M by omega,
        BitVec.getLsbD_of_ge y (j - lo) (by omega)]
  · simp [h1, show j < lo by omega]

theorem win_iff (c b T M : Nat) (hb : b < M) : (T * M ≤ c * M + b ∧ c * M + b < T * M + M) ↔ c = T := by
  constructor
  · rintro ⟨h1, h2⟩
    rcases Nat.lt_trichotomy c T with h | h | h
    · have := Nat.mul_le_mul_right M (show c + 1 ≤ T by omega)
      rw [Nat.add_mul, Nat.one_mul] at this; omega
    · exact h
    · have := Nat.mul_le_mul_right M (show T + 1 ≤ c by omega)
      rw [Nat.add_mul, Nat.one_mul] at this; omega
  · rintro rfl; omega

/-- Writing chunk `s` at chunk position `t s`, for `s` in `range k`, where `t` is a permutation of
`range K` with inverse `u`. -/
theorem foldl_setV {N M K : Nat} (t u : Nat → Nat) (ch : Nat → BitVec M) (init : BitVec N)
    (htu : ∀ s < K, u (t s) = s) (hut : ∀ c < K, u c < K ∧ t (u c) = c) (k : Nat) (hk : k ≤ K)
    (c b : Nat) (hc : c < K) (hb : b < M) (hj : c * M + b < N) :
    (List.foldl (fun r s => setV r (t s * M) (ch s)) init (List.range k)).getLsbD (c * M + b) =
      if u c < k then (ch (u c)).getLsbD b else init.getLsbD (c * M + b) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, getLsbD_setV _ _ _ _ hj,
      ih (by omega)]
    simp only [win_iff c b (t k) M hb]
    by_cases h : c = t k
    · subst h
      rw [htu k (by omega)]
      simp only [Nat.lt_add_one, if_true, true_and]
      congr 1; omega
    · have : u c ≠ k := fun h' => h (by rw [← h']; exact ((hut c hc).2).symm)
      simp only [h, if_false]
      by_cases h2 : u c < k
      · simp [h2, show u c < k + 1 by omega]
      · simp [h2, show ¬ u c < k + 1 by omega]

theorem forIn_bits_run {α : Type} (N : Nat) (l : List α) (v0 : BitVec N) (body : α → Bits → M (ForInStep Bits))
    (G : BitVec N → α → BitVec N) (σ : St)
    (h : ∀ a ∈ l, ∀ v : BitVec N, (body a ⟨N, v⟩).run σ = .ok (.yield ⟨N, G v a⟩, σ)) :
    (forIn l (⟨N, v0⟩ : Bits) body).run σ = .ok (⟨N, l.foldl G v0⟩, σ) := by
  induction l generalizing v0 with
  | nil => rfl
  | cons a l ih =>
    simp only [List.forIn_cons, bind_run, h a (by simp), Outcome.ok_bind', List.foldl_cons]
    exact ih _ (fun a' ha' v => h a' (by simp [ha']) v)

/-- The spec's ascending loop over `[0, ..., n - 1]`, as a list of integers. -/
theorem asc_list (n : Int) (hn : 0 ≤ n) :
    List.map (fun k => (0 : Int) + Int.ofNat k) (List.range (n - 1 - 0 + 1).toNat) =
      (List.range n.toNat).map (fun i : Nat => (i : Int)) := by
  rw [show (n - 1 - 0 + 1) = n by omega]
  apply List.map_congr_left; intro k _; simp

theorem setSlice_eq (N : Nat) (v : BitVec N) (lo' : Int) (lo : Nat) (hlo : lo' = lo) (m' : Int) (m : Nat)
    (hm : m' = m) (y : BitVec m) (h : lo + m ≤ N) :
    (Bits.setSlice ⟨N, v⟩ lo' m' ⟨m, y⟩ : M Bits) = pure ⟨N, setV v lo y⟩ := by
  subst hlo hm
  simp only [Bits.setSlice, setV, Int.toNat_natCast, BitVec.setWidth_eq]
  rw [if_pos (by omega)]

theorem rbit_loop (σ : St) (N : Nat) (x v0 : BitVec N) :
    (forIn (List.map (fun k => (0 : Int) + Int.ofNat k) (List.range ((N : Int) - 1 - 0 + 1).toNat))
        (⟨N, v0⟩ : Bits) fun i r => do
          let t1 ← Bits.slice (⟨N, x⟩ : Bits) i 1
          let t3 ← Bits.setSlice r ((N : Int) - 1 - i) 1 t1
          pure (ForInStep.yield t3) : M Bits).run σ = .ok (⟨N, x.reverse⟩, σ) := by
  rw [asc_list _ (by omega), Int.toNat_natCast]
  rw [forIn_bits_run N _ v0 _ (fun v i => setV v (N - 1 - i.toNat) ((x >>> i.toNat).setWidth 1)) σ]
  · simp only [Outcome.ok.injEq, Prod.mk.injEq, Bits.mk.injEq, heq_eq_eq, true_and, and_true]
    rw [List.foldl_map]
    simp only [Int.toNat_natCast]
    ext j hj
    have := foldl_setV (M := 1) (K := N) (fun s => N - 1 - s) (fun s => N - 1 - s)
      (fun s => (x >>> s).setWidth 1) v0 (fun s hs => by omega) (fun c hc => ⟨by omega, by omega⟩)
      N (Nat.le_refl _) j 0 hj (by omega) (by omega)
    simp only [Nat.mul_one, Nat.add_zero] at this
    rw [← BitVec.getLsbD_eq_getElem, this, ← BitVec.getLsbD_eq_getElem hj, BitVec.getLsbD_reverse]
    simp [BitVec.getMsbD, hj, show N - 1 - j < N by omega]
  · intro a ha v
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp ha
    simp only [List.mem_range] at hk
    simp only [bind_run, Bits.slice, Int.toNat_natCast]
    rw [if_pos (by omega)]
    simp only [pure_run, Outcome.ok_bind', Int.reduceToNat]
    rw [setSlice_eq N v ((N : Int) - 1 - k) (N - 1 - k) (by omega) 1 1 rfl _ (by omega)]
    rfl

/-- The bytes of `y`, `sw` of them, in reverse order. -/
def revB (sw : Nat) {N : Nat} (y : BitVec N) : BitVec N :=
  (List.range sw).foldl (fun v s => setV v ((sw - 1 - s) * 8) ((y >>> (s * 8)).setWidth 8)) 0

theorem reverse_run (σ : St) (N sw : Nat) (hN : N = sw * 8) (hsw : 0 < sw) (y : BitVec N) :
    (Reverse N ⟨N, y⟩ 8).run σ = .ok (⟨N, revB sw y⟩, σ) := by
  have hm : (N : Int).emod 8 = 0 := show (N : Int) % 8 = 0 by omega
  have hd : (N : Int).ediv 8 = sw := show (N : Int) / 8 = sw by omega
  simp only [Reverse, bind_run, Asl.mod, Asl.assert, Asl.checkInt, Asl.div, Asl.Int.slice, hm, hd,
    show (0 : Int) < 8 by decide, show (1 : Int) ≤ 8 by decide, show (8 : Int) ≤ N by omega,
    show (N : Int) % 8 = 0 by omega, show (0 : Int) ≤ N by omega]
  simp [-Outcome.ok.injEq]
  rw [hd, if_pos (show (N : Int) % 8 = 0 by omega)]
  simp only [Outcome.ok_bind', Int.toNat_natCast]
  rw [forIn_bits_run N _ (0#N) _ (fun v s => setV v ((sw - 1 - s) * 8) ((y >>> (s * 8)).setWidth 8)) σ]
  · rfl
  · intro k hk v
    simp only [List.mem_range] at hk
    rw [if_pos (by omega)]
    simp only [pure_bind]
    rw [setSlice_eq N v (((sw : Int) - 1 - k) * 8) ((sw - 1 - k) * 8) (by push_cast; omega) 8 8 rfl _ (by
      have := Nat.mul_le_mul_right 8 (show sw - 1 - k + 1 ≤ sw by omega)
      rw [Nat.add_mul] at this; omega)]
    simp only [map_pure, pure_run, bind_run, Outcome.ok_bind']
    rfl

theorem foldl_setV' {N M K : Nat} (t u : Nat → Nat) (ch : Nat → BitVec M) (init : BitVec N)
    (htu : ∀ s < K, u (t s) = s) (hut : ∀ c < K, u c < K ∧ t (u c) = c) (k : Nat) (hk : k ≤ K)
    (j : Nat) (hM : 0 < M) (hjK : j / M < K) (hj : j < N) :
    (List.foldl (fun r s => setV r (t s * M) (ch s)) init (List.range k)).getLsbD j =
      if u (j / M) < k then (ch (u (j / M))).getLsbD (j % M) else init.getLsbD j := by
  have e : j = j / M * M + j % M := (Nat.div_add_mod' j M).symm
  have := foldl_setV t u ch init htu hut k hk (j / M) (j % M) hjK (Nat.mod_lt _ hM) (by omega)
  rw [← e] at this
  exact this

/-- `K` containers of `C` bits each, each with its bytes reversed. -/
def revC (C K : Nat) {N : Nat} (x : BitVec N) : BitVec N :=
  (List.range K).foldl (fun v c => setV v (c * C) (revB (C / 8) ((x >>> (c * C)).setWidth C)))
    (BitVec.ofInt N 0)

theorem getLsbD_revB (sw : Nat) {N : Nat} (hN : N = sw * 8) (y : BitVec N) (j : Nat) (hj : j < N) :
    (revB sw y).getLsbD j = y.getLsbD ((sw - 1 - j / 8) * 8 + j % 8) := by
  unfold revB
  rw [foldl_setV' (K := sw) (fun s => sw - 1 - s) (fun s => sw - 1 - s) _ _ (fun s hs => by omega)
    (fun c hc => ⟨by omega, by omega⟩) sw (Nat.le_refl _) j (by decide) (by omega) hj]
  rw [if_pos (by omega)]
  simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, Nat.mod_lt _ (show 0 < 8 by decide),
    decide_true, Bool.true_and, Nat.add_comm]

theorem getLsbD_revC (C K sw : Nat) {N : Nat} (hC : C = sw * 8) (hN : N = K * C) (hsw : 0 < sw)
    (x : BitVec N) (j : Nat) (hj : j < N) :
    (revC C K x).getLsbD j = x.getLsbD (j / C * C + (sw - 1 - j % C / 8) * 8 + j % C % 8) := by
  have hCp : 0 < C := by omega
  have hjK : j / C < K := by rw [Nat.div_lt_iff_lt_mul hCp]; omega
  unfold revC
  rw [foldl_setV' (K := K) (fun s => s) (fun s => s) _ _ (fun s hs => rfl) (fun c hc => ⟨hc, rfl⟩) K
    (Nat.le_refl _) j hCp hjK hj, if_pos hjK, getLsbD_revB (C / 8) (by omega) _ _ (Nat.mod_lt _ hCp)]
  have hrw : C / 8 = sw := by omega
  rw [hrw]
  have hb : (sw - 1 - j % C / 8) * 8 + j % C % 8 < C := by
    have : j % C < C := Nat.mod_lt _ hCp
    have : j % C / 8 < sw := by rw [Nat.div_lt_iff_lt_mul (by decide)]; omega
    omega
  simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, hb, decide_true, Bool.true_and]
  congr 1; omega

theorem rev64_eq (v : BitVec 64) : revC 64 1 v =
    (let step1 := ((v &&& 0x00FF00FF00FF00FF#64) <<< 8) ||| ((v &&& 0xFF00FF00FF00FF00#64) >>> 8)
     let step2 := ((step1 &&& 0x0000FFFF0000FFFF#64) <<< 16) ||| ((step1 &&& 0xFFFF0000FFFF0000#64) >>> 16)
     ((step2 &&& 0x00000000FFFFFFFF#64) <<< 32) ||| ((step2 &&& 0xFFFFFFFF00000000#64) >>> 32)) := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  rw [getLsbD_revC 64 1 8 rfl rfl (by decide) v j hj]
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight]
  rcases j with _|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|j <;>
    first | omega | simp

/-! ## Instruction words -/

theorem fld1 (sf : BitVec 1) (opc : BitVec 6) (rn rd : BitVec 5) :
    ((dp1Word sf opc rn rd : BitVec 32) >>> 31).setWidth 1 = sf ∧
    ((dp1Word sf opc rn rd : BitVec 32) >>> 29).setWidth 1 = 0 ∧
    ((dp1Word sf opc rn rd : BitVec 32) >>> 16).setWidth 5 = 0 ∧
    ((dp1Word sf opc rn rd : BitVec 32) >>> 10).setWidth 1 = opc.setWidth 1 ∧
    ((dp1Word sf opc rn rd : BitVec 32) >>> 10).setWidth 6 = opc ∧
    ((dp1Word sf opc rn rd : BitVec 32) >>> 10).setWidth 2 = opc.setWidth 2 ∧
    ((dp1Word sf opc rn rd : BitVec 32) >>> 5).setWidth 5 = rn ∧
    ((dp1Word sf opc rn rd : BitVec 32) >>> 0).setWidth 5 = rd := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ext i hi <;>
    simp only [dp1Word, BitVec.getElem_setWidth, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_append,
      BitVec.getLsbD_setWidth] <;>
    rcases i with _|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|i <;> first | omega | simp

theorem dp1_mask (sf : BitVec 1) (opc : BitVec 6) (rn rd : BitVec 5) :
    dp1Word sf opc rn rd &&& 0xfffffc00#32 = dp1Word sf opc 0 0 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [dp1Word, BitVec.getLsbD_and, BitVec.getLsbD_append]
  rcases i with _|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|i <;> first | omega | simp

theorem dp2_mask (sf : BitVec 1) (rm : BitVec 5) (opc : BitVec 6) (rn rd : BitVec 5) :
    dp2Word sf rm opc rn rd &&& 0xffe0fc00#32 = dp2Word sf 0 opc 0 0 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [dp2Word, BitVec.getLsbD_and, BitVec.getLsbD_append]
  rcases i with _|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|i <;> first | omega | simp

theorem matches_sh {n : Nat} {w : RegWidth} (opc : BitVec 6) (rm rn rd : BitVec 5) (cls : Cls)
    (f : BitVec n → Nat → BitVec n) (hc : IsSh cls opc f) :
    cls.encodings.any (·.matches (dp2Word (sfBit w) rm opc rn rd)) = true := by
  rcases hc with ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩ <;>
  · simp only [Cls.encodings, List.any_cons, List.any_nil, Encoding.matches, List.all_nil, Bool.and_true, dp2_mask]
    cases w <;> decide

theorem islice_run (z : Int) (n : Nat) :
    (Asl.Int.slice z 0 (n : Int) : M Bits) = pure ⟨n, BitVec.ofInt n z⟩ := by
  simp only [Asl.Int.slice]
  rw [if_pos (by omega)]
  simp only [Int.toNat_zero, Int.shiftRight_zero]
  rfl

/-! ## Shifts by a register -/

theorem sh_matches_of [Kraken.Labels] {w : RegWidth} (d n m : RegOrZr w) (opc : BitVec 6) (cls : Cls)
    (f : BitVec w.bits → Nat → BitVec w.bits) (hc : IsSh cls opc f) (o : Operation w) (p : Std.Rco Int64)
    (hk : ∀ s (post : MachineState → Prop), (KrakenASL.Kraken.run ⟨w, o⟩ s p).All post ↔
      post ⟨{ s with regs := (s.regs.setRegOrZr d
        (f (s.regs.getRegOrZr n) ((s.regs.getRegOrZr m).toNat % w.bits))) }, p.upper⟩) :
    SoundForAnyPC ⟨w, o⟩ ⟨cls, dp2Word (sfBit w) (zrField m) opc (zrField n) (zrField d)⟩ p ∧
    CompleteForAnyPC ⟨w, o⟩ ⟨cls, dp2Word (sfBit w) (zrField m) opc (zrField n) (zrField d)⟩ p :=
  dp_matches_of d cls _ (matches_sh opc _ _ _ cls f hc)
    (fun s => f (s.regs.getRegOrZr n) ((s.regs.getRegOrZr m).toNat % w.bits))
    (fun σ s pc hrel => sh_cls σ s pc hrel d n m opc cls f hc) o p hk

theorem lslv_matches {w} (d n m : RegOrZr w) : MatchesASLAnyPC ⟨w, .LSLV d n m⟩ :=
  matches_of _ fun p e he => by
    simp only [encode, List.mem_singleton] at he; subst he
    exact sh_matches_of d n m 8 .instr_lslv (fun x s => x <<< s) (.inl ⟨rfl, rfl, rfl⟩) _ p
      (fun _ _ => Iff.rfl)

theorem lsrv_matches {w} (d n m : RegOrZr w) : MatchesASLAnyPC ⟨w, .LSRV d n m⟩ :=
  matches_of _ fun p e he => by
    simp only [encode, List.mem_singleton] at he; subst he
    exact sh_matches_of d n m 9 .instr_lsrv (fun x s => x.ushiftRight s) (.inr (.inl ⟨rfl, rfl, rfl⟩)) _ p
      (fun _ _ => Iff.rfl)

theorem asrv_matches {w} (d n m : RegOrZr w) : MatchesASLAnyPC ⟨w, .ASRV d n m⟩ :=
  matches_of _ fun p e he => by
    simp only [encode, List.mem_singleton] at he; subst he
    exact sh_matches_of d n m 10 .instr_asrv (fun x s => x.sshiftRight s) (.inr (.inr (.inl ⟨rfl, rfl, rfl⟩))) _ p
      (fun _ _ => Iff.rfl)

theorem rorv_matches {w} (d n m : RegOrZr w) : MatchesASLAnyPC ⟨w, .RORV d n m⟩ :=
  matches_of _ fun p e he => by
    simp only [encode, List.mem_singleton] at he; subst he
    exact sh_matches_of d n m 11 .instr_rorv (fun x s => x.rotateRight s) (.inr (.inr (.inr ⟨rfl, rfl, rfl⟩))) _ p
      (fun _ _ => Iff.rfl)

/-! ## One-source instructions -/

theorem matches_dp1 {cls : Cls} {sf : BitVec 1} {opc : BitVec 6} (rn rd : BitVec 5)
    (hmask : ∀ e ∈ cls.encodings, e.mask = 0xfffffc00#32 ∧ e.excl = [])
    (h : cls.encodings.any (·.matches (dp1Word sf opc 0 0)) = true) :
    cls.encodings.any (·.matches (dp1Word sf opc rn rd)) = true := by
  simp only [List.any_eq_true] at h ⊢
  obtain ⟨e, he, hm⟩ := h
  refine ⟨e, he, ?_⟩
  simp only [Encoding.matches, (hmask e he).1, (hmask e he).2, List.all_nil, Bool.and_true,
    dp1_mask] at hm ⊢
  exact hm

/-- The prefix the one-source classes share: the fields, `datasize` and the read of `Rn`. -/
theorem sfw (w : RegWidth) : (shl 32 ({ w := 1, v := sfBit w } : Bits).UInt : M Int) = pure (w.bits : Int) := by
  have hds : ((32 : Int) * 2 ^ (sfBit w).toNat) = (w.bits : Int) := by cases w <;> decide
  simp [shl, Bits.UInt, hds]

theorem clz_cls (σ : St) (s : MachineData) (pc : Int64) (hrel : Rel ⟨s, pc⟩ σ) {w : RegWidth}
    (d n : RegOrZr w) :
    (Cls.instr_clz_int.run ⟨32, dp1Word (sfBit w) 4 (zrField n) (zrField d)⟩).run σ =
      .ok ((), wrPost σ (zrField d).toNat ((s.regs.getRegOrZr n).clz.setWidth 64)) := by
  obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8⟩ := fld1 (sfBit w) 4 (zrField n) (zrField d)
  have hud : ({ w := 5, v := zrField d } : Bits).UInt = ((zrField d).toNat : Int) := rfl
  have hun : ({ w := 5, v := zrField n } : Bits).UInt = ((zrField n).toNat : Int) := rfl
  have hpos : 0 < w.bits := by cases w <;> decide
  simp only [Cls.run, instr_clz_int, bind_run]
  simp only [Int.reduceSub, Int.reduceAdd]
  simp (disch := decide) only [slice_word]
  simp only [Int.reduceToNat, f1, f2, f3, f4, f5, f6, f7, f8, pure_run, Outcome.ok_bind']
  rw [hud, hun, sfw]
  simp only [pure_run, Outcome.ok_bind', bind_run, X_w_run σ s pc hrel, CountLeadingZeroBits,
    hsb_run _ _ hpos, islice_run, clz_of_hsb hpos]
  exact Xw_zr_run σ d _

theorem cls_run (σ : St) (N : Nat) (hN : 2 ≤ N) (x : BitVec N) :
    (CountLeadingSignBits N ⟨N, x⟩).run σ =
      .ok (((N - 2 : Nat) : Int) - (match (dn (N - 2)).find?
        ((((x >>> 1).setWidth (N - 1) ^^^ x.setWidth (N - 1)) : BitVec (N - 1)).getLsbD ·) with
          | some i => (i : Int) | none => -1), σ) := by
  simp only [CountLeadingSignBits, CountLeadingZeroBits, bind_run, Bits.slice]
  rw [if_pos (by omega), if_pos (by omega)]
  simp only [pure_run, Outcome.ok_bind', Bits.xor, Bits.like]
  generalize hk : ((N : Int) - 1).toNat = k
  obtain rfl : k = N - 1 := by omega
  rw [show (N : Int) - 1 = ((N - 1 : Nat) : Int) by omega, hsb_run σ (N - 1) (by omega)]
  simp only [pure_run, Outcome.ok_bind', Int.reduceToNat, BitVec.ushiftRight_zero, BitVec.setWidth_eq,
    show N - 1 - 1 = N - 2 by omega]
  congr 2
  omega

theorem cls_of_hsb' (N : Nat) (hN : 2 ≤ N) (x : BitVec N) :
    BitVec.ofInt N (((N - 2 : Nat) : Int) - (match (dn (N - 2)).find?
        ((((x >>> 1).setWidth (N - 1) ^^^ x.setWidth (N - 1)) : BitVec (N - 1)).getLsbD ·) with
          | some i => (i : Int) | none => -1)) =
      (if x.msb then (~~~x).clz else x.clz) - 1#N := by
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 2 := ⟨N - 2, by omega⟩
  exact cls_of_hsb n x

theorem cls_cls (σ : St) (s : MachineData) (pc : Int64) (hrel : Rel ⟨s, pc⟩ σ) {w : RegWidth}
    (d n : RegOrZr w) :
    (Cls.instr_cls_int.run ⟨32, dp1Word (sfBit w) 5 (zrField n) (zrField d)⟩).run σ =
      .ok ((), wrPost σ (zrField d).toNat
        (((if (s.regs.getRegOrZr n).msb then (~~~(s.regs.getRegOrZr n)).clz else (s.regs.getRegOrZr n).clz) -
          1#w.bits).setWidth 64)) := by
  obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8⟩ := fld1 (sfBit w) 5 (zrField n) (zrField d)
  have hud : ({ w := 5, v := zrField d } : Bits).UInt = ((zrField d).toNat : Int) := rfl
  have hun : ({ w := 5, v := zrField n } : Bits).UInt = ((zrField n).toNat : Int) := rfl
  have h2 : 2 ≤ w.bits := by cases w <;> decide
  simp only [Cls.run, instr_cls_int, bind_run]
  simp only [Int.reduceSub, Int.reduceAdd]
  simp (disch := decide) only [slice_word]
  simp only [Int.reduceToNat, f1, f2, f3, f4, f5, f6, f7, f8, pure_run, Outcome.ok_bind']
  rw [hud, hun, sfw]
  simp only [pure_run, Outcome.ok_bind', bind_run, X_w_run σ s pc hrel, cls_run _ _ h2, islice_run,
    cls_of_hsb' _ h2]
  exact Xw_zr_run σ d _

theorem rbit_cls (σ : St) (s : MachineData) (pc : Int64) (hrel : Rel ⟨s, pc⟩ σ) {w : RegWidth}
    (d n : RegOrZr w) :
    (Cls.instr_rbit_int.run ⟨32, dp1Word (sfBit w) 0 (zrField n) (zrField d)⟩).run σ =
      .ok ((), wrPost σ (zrField d).toNat ((s.regs.getRegOrZr n).reverse.setWidth 64)) := by
  obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8⟩ := fld1 (sfBit w) 0 (zrField n) (zrField d)
  have hud : ({ w := 5, v := zrField d } : Bits).UInt = ((zrField d).toNat : Int) := rfl
  have hun : ({ w := 5, v := zrField n } : Bits).UInt = ((zrField n).toNat : Int) := rfl
  simp only [Cls.run, instr_rbit_int, bind_run]
  simp only [Int.reduceSub, Int.reduceAdd]
  simp (disch := decide) only [slice_word]
  simp only [Int.reduceToNat, f1, f2, f3, f4, f5, f6, f7, f8, pure_run, Outcome.ok_bind']
  rw [hud, hun, sfw]
  simp only [pure_run, Outcome.ok_bind', bind_run, X_w_run σ s pc hrel, islice_run]
  rw [rbit_loop]
  simp only [Outcome.ok_bind']
  exact Xw_zr_run σ d _

/-! ## Byte reversals -/

theorem getElem_run (σ : St) (C' N' c' : Int) (C N K c : Nat) (hC' : C' = C) (hN' : N' = N) (hc' : c' = c)
    (hN : N = K * C) (hC : 0 < C) (hc : c < K) (x : BitVec N) :
    (Spec.GetElem C' N' ⟨N, x⟩ c').run σ = .ok (⟨C, (x >>> (c * C)).setWidth C⟩, σ) := by
  subst hC' hN' hc'
  have hle : c * C + C ≤ N := by
    have := Nat.mul_le_mul_right C (show c + 1 ≤ K by omega); rw [Nat.add_mul, Nat.one_mul] at this; omega
  have hdiv : (N : Int) % C = 0 := by rw [hN]; push_cast; exact Int.mul_emod_left _ _
  have hed : (N : Int).ediv C = K := by
    show (N : Int) / C = K
    rw [hN]; push_cast; exact Int.mul_ediv_cancel _ (by omega)
  simp only [Spec.GetElem, bind_run, Asl.div, Asl.assert, hdiv, show (0 : Int) < C by omega,
    and_self, if_true, pure_run, Outcome.ok_bind']
  rw [if_pos (by simp only [Bool.and_eq_true, decide_eq_true_eq]; rw [hed]; omega)]
  simp only [Outcome.ok_bind', pure_run, Bits.slice]
  rw [if_pos (by push_cast; omega)]
  simp only [pure_run, Int.toNat_natCast]
  rw [show ((c : Int) * C).toNat = c * C by push_cast; omega]

theorem setElem_run (σ : St) (C' N' c' : Int) (C N K c : Nat) (hC' : C' = C) (hN' : N' = N) (hc' : c' = c)
    (hN : N = K * C) (hC : 0 < C) (hc : c < K) (v : BitVec N) (y : BitVec C) :
    (SetElem N' C' ⟨N, v⟩ c' ⟨C, y⟩).run σ = .ok (⟨N, setV v (c * C) y⟩, σ) := by
  subst hC' hN' hc'
  have hle : c * C + C ≤ N := by
    have := Nat.mul_le_mul_right C (show c + 1 ≤ K by omega); rw [Nat.add_mul, Nat.one_mul] at this; omega
  have hdiv : (N : Int) % C = 0 := by rw [hN]; push_cast; exact Int.mul_emod_left _ _
  have hed : (N : Int).ediv C = K := by
    show (N : Int) / C = K
    rw [hN]; push_cast; exact Int.mul_ediv_cancel _ (by omega)
  simp only [SetElem, bind_run, Asl.div, Asl.assert, hdiv, show (0 : Int) < C by omega,
    and_self, if_true, pure_run, Outcome.ok_bind']
  rw [if_pos (by simp only [Bool.and_eq_true, decide_eq_true_eq]; rw [hed]; omega)]
  simp only [pure_run, Outcome.ok_bind']
  rw [setSlice_eq N v _ (c * C) (by push_cast; rfl) _ C rfl y hle]
  rfl

theorem rev_loop (σ : St) (C' N' K' : Int) (C N K sw : Nat) (hC' : C' = C) (hN' : N' = N) (hK' : K' = K)
    (hN : N = K * C) (hC : C = sw * 8) (hsw : 0 < sw) (x : BitVec N) :
    (forIn (List.map (fun k => (0 : Int) + Int.ofNat k) (List.range (K' - 1 - 0 + 1).toNat))
        (⟨N, BitVec.ofInt N 0⟩ : Bits) fun c r => do
          let e ← Spec.GetElem C' N' ⟨N, x⟩ c
          let rv ← Reverse C' e 8
          let t ← SetElem N' C' r c rv
          pure (ForInStep.yield t) : M Bits).run σ = .ok (⟨N, revC C K x⟩, σ) := by
  subst hK'
  rw [asc_list _ (by omega), Int.toNat_natCast]
  rw [forIn_bits_run N _ _ _ (fun v c => setV v (c.toNat * C) (revB sw ((x >>> (c.toNat * C)).setWidth C))) σ]
  · simp only [revC, List.foldl_map, Int.toNat_natCast, show C / 8 = sw by omega]
  · intro a ha v
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp ha
    simp only [List.mem_range] at hk
    simp only [bind_run]
    rw [getElem_run σ C' N' k C N K k hC' hN' rfl hN (by omega) hk]
    simp only [Outcome.ok_bind']
    rw [hC', reverse_run σ C sw hC hsw]
    simp only [Outcome.ok_bind']
    rw [← hC', setElem_run σ C' N' k C N K k hC' hN' rfl hN (by omega) hk]
    simp only [Outcome.ok_bind', pure_run, Int.toNat_natCast]

/-- What the `REV` classes share after decoding: `C`-bit containers, each with its bytes reversed. -/
theorem rev_tail (σ : St) (s : MachineData) (pc : Int64) (hrel : Rel ⟨s, pc⟩ σ) {w : RegWidth}
    (d n : RegOrZr w) (sf : BitVec 1) (o2 : BitVec 2) (C K sw : Nat) (hsf : sf = sfBit w)
    (hC8 : 8 * 2 ^ o2.toNat = C) (hN : w.bits = K * C) (hC : C = sw * 8) (hsw : 0 < sw) :
    (do
      let ds ← shl 32 ({ w := 1, v := sf } : Bits).UInt
      let cs ← shl 8 ({ w := 2, v := o2 } : Bits).UInt
      let op ← X ds ({ w := 5, v := zrField n } : Bits).UInt
      let r0 ← Asl.Int.slice 0 0 ds
      let k ← Asl.div ds cs
      let r ← forIn (List.map (fun k => (0 : Int) + Int.ofNat k) (List.range (k - 1 - 0 + 1).toNat)) r0
        fun c r => do
          let e ← Spec.GetElem cs ds op c
          let rv ← Reverse cs e 8
          let t ← SetElem ds cs r c rv
          pure (ForInStep.yield t)
      «X-3» ds r ({ w := 5, v := zrField d } : Bits).UInt : M Unit).run σ =
      .ok ((), wrPost σ (zrField d).toNat ((revC C K (s.regs.getRegOrZr n)).setWidth 64)) := by
  subst hsf
  have hcs : (shl 8 ({ w := 2, v := o2 } : Bits).UInt : M Int) = pure (C : Int) := by
    simp only [shl, Bits.UInt, show (0 : Int) ≤ (o2.toNat : Int) by omega, if_true, Int.toNat_natCast]
    rw [← hC8]; push_cast; rfl
  have hdiv : (Asl.div (w.bits : Int) (C : Int) : M Int) = pure (K : Int) := by
    have h1 : (w.bits : Int) % C = 0 := by rw [hN]; push_cast; exact Int.mul_emod_left _ _
    simp only [Asl.div, h1, show (0 : Int) < C by omega, and_self, if_true]
    congr 1
    show (w.bits : Int) / C = K
    rw [hN]; push_cast; exact Int.mul_ediv_cancel _ (by omega)
  have hud : ({ w := 5, v := zrField d } : Bits).UInt = ((zrField d).toNat : Int) := rfl
  have hun : ({ w := 5, v := zrField n } : Bits).UInt = ((zrField n).toNat : Int) := rfl
  simp only [bind_run, sfw, pure_run, Outcome.ok_bind', hcs, hud, hun, X_w_run σ s pc hrel, islice_run, hdiv]
  rw [rev_loop σ _ _ _ C w.bits K sw rfl rfl rfl hN hC hsw]
  simp only [Outcome.ok_bind']
  exact Xw_zr_run σ d _

theorem rev16_cls (σ : St) (s : MachineData) (pc : Int64) (hrel : Rel ⟨s, pc⟩ σ) {w : RegWidth}
    (d n : RegOrZr w) :
    (Cls.instr_rev16_int.run ⟨32, dp1Word (sfBit w) 1 (zrField n) (zrField d)⟩).run σ =
      .ok ((), wrPost σ (zrField d).toNat ((revC 16 (w.bits / 16) (s.regs.getRegOrZr n)).setWidth 64)) := by
  obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8⟩ := fld1 (sfBit w) 1 (zrField n) (zrField d)
  simp only [Cls.run, instr_rev16_int, bind_run]
  simp only [Int.reduceSub, Int.reduceAdd]
  simp (disch := decide) only [slice_word]
  simp only [Int.reduceToNat, f1, f2, f3, f4, f5, f6, f7, f8, pure_run, Outcome.ok_bind']
  cases w <;>
  · simp (config := { decide := true }) only [Bits.eq, Bits.lit, sfBit, ite_false, Bool.false_eq_true]
    exact rev_tail σ s pc hrel d n _ _ 16 _ 2 rfl (by decide) (by decide) rfl (by decide)

theorem rev32_cls (σ : St) (s : MachineData) (pc : Int64) (hrel : Rel ⟨s, pc⟩ σ) (d n : RegOrZr .W64) :
    (Cls.instr_rev32_int.run ⟨32, dp1Word 1 2 (zrField n) (zrField d)⟩).run σ =
      .ok ((), wrPost σ (zrField d).toNat ((revC 32 2 (s.regs.getRegOrZr n)).setWidth 64)) := by
  obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8⟩ := fld1 1 2 (zrField n) (zrField d)
  simp only [Cls.run, instr_rev32_int, bind_run]
  simp only [Int.reduceSub, Int.reduceAdd]
  simp (disch := decide) only [slice_word]
  simp only [Int.reduceToNat, f1, f2, f3, f4, f5, f6, f7, f8, pure_run, Outcome.ok_bind']
  simp (config := { decide := true }) only [Bits.eq, Bits.lit, ite_false, Bool.false_eq_true]
  exact rev_tail σ s pc hrel d n _ _ 32 2 4 rfl (by decide) (by decide) rfl (by decide)

theorem rev_cls (σ : St) (s : MachineData) (pc : Int64) (hrel : Rel ⟨s, pc⟩ σ) {w : RegWidth}
    (d n : RegOrZr w) :
    (Cls.instr_rev.run ⟨32, dp1Word (sfBit w) (revOpc w) (zrField n) (zrField d)⟩).run σ =
      .ok ((), wrPost σ (zrField d).toNat ((revC w.bits 1 (s.regs.getRegOrZr n)).setWidth 64)) := by
  obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8⟩ := fld1 (sfBit w) (revOpc w) (zrField n) (zrField d)
  simp only [Cls.run, instr_rev, bind_run]
  simp only [Int.reduceSub, Int.reduceAdd]
  simp (disch := decide) only [slice_word]
  simp only [Int.reduceToNat, f1, f2, f3, f4, f5, f6, f7, f8, pure_run, Outcome.ok_bind']
  cases w
  · simp (config := { decide := true }) only [Bits.eq, Bits.lit, sfBit, revOpc, ite_false, Bool.false_eq_true]
    exact rev_tail σ s pc hrel d n _ _ 32 1 4 rfl (by decide) (by decide) rfl (by decide)
  · simp (config := { decide := true }) only [Bits.eq, Bits.lit, sfBit, revOpc, ite_false, Bool.false_eq_true]
    exact rev_tail σ s pc hrel d n _ _ 64 1 8 rfl (by decide) (by decide) rfl (by decide)

/-! ## Kraken's byte reversals

Kraken reverses bytes with masks and shifts; bit by bit, that is the spec's container-by-container
reversal (`getLsbD_revC`). -/

theorem rev_w32_eq (v : BitVec 32) : revC 32 1 v =
    (let step1 := ((v &&& 0x00FF00FF#32) <<< 8) ||| ((v &&& 0xFF00FF00#32) >>> 8)
     ((step1 &&& 0x0000FFFF#32) <<< 16) ||| ((step1 &&& 0xFFFF0000#32) >>> 16)) := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  rw [getLsbD_revC 32 1 4 rfl rfl (by decide) v j hj]
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight]
  rcases j with _|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|j <;> first | omega | simp

theorem rev16_w32_eq (v : BitVec 32) : revC 16 2 v =
    ((v &&& 0x00FF00FF00FF00FF#32) <<< 8) ||| ((v &&& 0xFF00FF00FF00FF00#32) >>> 8) := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  rw [getLsbD_revC 16 2 2 rfl rfl (by decide) v j hj]
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight]
  rcases j with _|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|j <;> first | omega | simp

theorem rev16_w64_eq (v : BitVec 64) : revC 16 4 v =
    ((v &&& 0x00FF00FF00FF00FF#64) <<< 8) ||| ((v &&& 0xFF00FF00FF00FF00#64) >>> 8) := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  rw [getLsbD_revC 16 4 2 rfl rfl (by decide) v j hj]
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight]
  rcases j with _|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|j <;> first | omega | simp

theorem rev32_eq (v : BitVec 64) : revC 32 2 v =
    (let step1 := ((v &&& 0x00FF00FF00FF00FF#64) <<< 8) ||| ((v &&& 0xFF00FF00FF00FF00#64) >>> 8)
     ((step1 &&& 0x0000FFFF0000FFFF#64) <<< 16) ||| ((step1 &&& 0xFFFF0000FFFF0000#64) >>> 16)) := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  rw [getLsbD_revC 32 2 4 rfl rfl (by decide) v j hj]
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight]
  rcases j with _|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|j <;> first | omega | simp

/-! ## The headline cases -/

theorem clz_matches {w} (d n : RegOrZr w) : MatchesASLAnyPC ⟨w, .CLZ d n⟩ :=
  matches_of _ fun p e he => by
    simp only [encode, List.mem_singleton] at he; subst he
    exact dp_matches_of d _ _ (matches_dp1 _ _ (by decide) (by cases w <;> decide))
      (fun s => (s.regs.getRegOrZr n).clz) (fun σ s pc hrel => clz_cls σ s pc hrel d n) _ p
      (fun _ _ => Iff.rfl)

theorem cls_matches {w} (d n : RegOrZr w) : MatchesASLAnyPC ⟨w, .CLS d n⟩ :=
  matches_of _ fun p e he => by
    simp only [encode, List.mem_singleton] at he; subst he
    exact dp_matches_of d _ _ (matches_dp1 _ _ (by decide) (by cases w <;> decide))
      (fun s => (if (s.regs.getRegOrZr n).msb then (~~~(s.regs.getRegOrZr n)).clz
        else (s.regs.getRegOrZr n).clz) - 1#w.bits) (fun σ s pc hrel => cls_cls σ s pc hrel d n) _ p
      (fun _ _ => Iff.rfl)

theorem rbit_matches {w} (d n : RegOrZr w) : MatchesASLAnyPC ⟨w, .RBIT d n⟩ :=
  matches_of _ fun p e he => by
    simp only [encode, List.mem_singleton] at he; subst he
    exact dp_matches_of d _ _ (matches_dp1 _ _ (by decide) (by cases w <;> decide))
      (fun s => (s.regs.getRegOrZr n).reverse) (fun σ s pc hrel => rbit_cls σ s pc hrel d n) _ p
      (fun _ _ => Iff.rfl)

theorem rev16_matches {w} (d n : RegOrZr w) : MatchesASLAnyPC ⟨w, .REV16 d n⟩ :=
  matches_of _ fun p e he => by
    simp only [encode, List.mem_singleton] at he; subst he
    refine dp_matches_of d _ _ (matches_dp1 _ _ (by decide) (by cases w <;> decide))
      (fun s => revC 16 (w.bits / 16) (s.regs.getRegOrZr n)) (fun σ s pc hrel => rev16_cls σ s pc hrel d n) _ p
      (fun s post => ?_)
    cases w
    · rw [show RegWidth.W32.bits / 16 = 2 from rfl, rev16_w32_eq]; exact Iff.rfl
    · rw [show RegWidth.W64.bits / 16 = 4 from rfl, rev16_w64_eq]; exact Iff.rfl

theorem rev32_matches (d n : RegOrZr .W64) : MatchesASLAnyPC ⟨.W64, .REV32 d n⟩ :=
  matches_of _ fun p e he => by
    simp only [encode, List.mem_singleton] at he; subst he
    refine dp_matches_of d _ _ (matches_dp1 _ _ (by decide) (by decide))
      (fun s => revC 32 2 (s.regs.getRegOrZr n)) (fun σ s pc hrel => rev32_cls σ s pc hrel d n) _ p
      (fun s post => ?_)
    rw [rev32_eq]; exact Iff.rfl

theorem rev_matches {w} (d n : RegOrZr w) : MatchesASLAnyPC ⟨w, .REV d n⟩ :=
  matches_of _ fun p e he => by
    simp only [encode, List.mem_singleton] at he; subst he
    refine dp_matches_of d _ _ (matches_dp1 _ _ (by decide) (by cases w <;> decide))
      (fun s => revC w.bits 1 (s.regs.getRegOrZr n)) (fun σ s pc hrel => rev_cls σ s pc hrel d n) _ p
      (fun s post => ?_)
    cases w
    · erw [rev_w32_eq]; exact Iff.rfl
    · erw [rev64_eq]; exact Iff.rfl

end KrakenASL.Proofs.ShiftBits
