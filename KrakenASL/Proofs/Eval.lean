module

public import KrakenASL.Proofs.Asl
public import KrakenASL.Proofs.Wp
public import KrakenASL.Proofs.Step
public import KrakenASL.Statement

/-! # Evaluating the spec

Closed forms of the spec's helpers that instruction proofs meet: general-purpose register and
SP reads and writes at EL0, `ZeroExtend`, `AddWithCarry`, and slices of the instruction word.
Each is stated as `(f args).run s = .ok (result, s')` with side conditions a `rfl`/`decide`/`omega`
discharger closes, so an instruction proof is a `simp (disch := ...) only [...]` over these,
followed by bitvector arithmetic. -/

@[expose] public section

open Kraken.AArch64

namespace KrakenASL.Proofs

open KrakenASL KrakenASL.Spec KrakenASL.Asl

theorem Bits.ext' {x y : Bits} (hw : x.w = y.w) (hv : x.v.toNat = y.v.toNat) : x = y := by
  obtain ⟨xw, xv⟩ := x; obtain ⟨yw, yv⟩ := y
  simp only at hw hv; subst hw
  simp only [Bits.mk.injEq, heq_eq_eq, true_and]; exact BitVec.eq_of_toNat_eq hv

section

attribute [local simp] Asl.assert Arr.get Arr.set Bits.slice «ZeroExtend-1» «Zeros-1» Asl.Int.slice Bits.concat Bits.lit Bits.eq

theorem X_run (s : St) (n : Nat) (hn : n < 31) (w : Int) (hw : w = 32 ∨ w = 64) (hr : (s._R n).w = 64) :
    (X w n).run s = .ok (⟨w.toNat, (s._R n).v.setWidth w.toNat⟩, s) := by
  have h1 : (n : Int) ≤ 31 := by omega
  have h2 : (n : Int) ≠ 31 := by omega
  have h3 : (n : Int) < 31 := by omega
  rcases hw with rfl | rfl <;> simp [X, h1, h2, h3, hr]

theorem Xw_run (s : St) (n : Nat) (hn : n < 31) (w : Int) (hw : w = 32 ∨ w = 64) (v : Bits) (hv : v.w = w) :
    («X-3» w v n).run s = .ok ((), { s with «_R» := fun j => if j = n then ⟨64, (v.v.setWidth 64)⟩ else s._R j }) := by
  have h1 : (n : Int) ≤ 31 := by omega
  have h2 : (n : Int) ≠ 31 := by omega
  have h3 : (n : Int) < 31 := by omega
  obtain ⟨vw, vv⟩ := v
  simp only at hv
  rcases hw with rfl | rfl
  · obtain rfl : vw = 32 := by omega
    simp [«X-3», h1, h2, h3]; funext j; split <;> try rfl
    apply Bits.ext' <;> simp
    have := vv.isLt; omega
  · obtain rfl : vw = 64 := by omega
    simp [«X-3», h1, h2, h3]; funext j; split <;> try rfl
    apply Bits.ext' <;> simp

theorem SP_run (s : St) (w : Int) (hw : w = 32 ∨ w = 64) (hel : s.PSTATE.EL = ⟨2, 0⟩)
    (hsp : s._SP_EL0.w = 64) :
    (SP w).run s = .ok (⟨w.toNat, s._SP_EL0.v.setWidth w.toNat⟩, s) := by
  have h0 : w ≤ 64 := by omega
  have h0' : 0 ≤ w := by omega
  have h1 : w = 64 ∨ w = 32 := by omega
  have he : s.PSTATE.EL.v.toNat = 0 := by rw [hel]; rfl
  unfold SP
  simp [SP_EL0, hel, hsp, h0, h1, h0', he]

theorem SPw_run (s : St) (v : Bits) (hel : s.PSTATE.EL = ⟨2, 0⟩) (hv : v.w = 64) :
    («SP-1» 64 v).run s = .ok ((), { s with «_SP_EL0» := ⟨64, v.v.setWidth 64⟩ }) := by
  obtain ⟨vw, vv⟩ := v
  simp only at hv; subst hv
  unfold «SP-1»
  have he : s.PSTATE.EL.v.toNat = 0 := by rw [hel]; rfl
  simp [«SP_EL0-1», hel, he]
  exact BitVec.eq_of_toNat_eq (by simp [BitVec.toNat_append])

theorem AWC_run (s : St) (n : Nat) (hn : 0 < n) (x y : Bits) (hx : x.w = n) (hy : y.w = n) :
    ∃ f, (AddWithCarry n x y (Bits.lit 1 0)).run s =
      .ok ((⟨n, BitVec.ofNat n (x.v.toNat + y.v.toNat)⟩, f), s) := by
  obtain ⟨xw, xv⟩ := x; obtain ⟨yw, yv⟩ := y
  simp only at hx hy; subst hx hy
  unfold AddWithCarry
  have h1 : (1 : Int) ≤ yw := by omega
  simp [IsZero, Bits.SInt, Bits.UInt, hn, h1, StateT.map]
  rw [show ((xv.toNat : Int) + yv.toNat) = ((xv.toNat + yv.toNat : Nat) : Int) by push_cast; rfl, BitVec.ofInt_natCast]
end

def awcFlags (n : Int) (x y : Bits) (s : St) : Bits :=
  match (AddWithCarry n x y (Bits.lit 1 0)).run s with
  | .ok ((_, f), _) => f
  | _ => default

theorem AWC_run' (s : St) (n : Int) (x y : Bits) (hn : 0 < n) (hx : x.w = n.toNat) (hy : y.w = n.toNat) :
    (AddWithCarry n x y (Bits.lit 1 0)).run s =
      .ok ((⟨n.toNat, BitVec.ofNat n.toNat (x.v.toNat + y.v.toNat)⟩, awcFlags n x y s), s) := by
  obtain ⟨f, hf⟩ := AWC_run s n.toNat (by omega) x y hx hy
  rw [Int.toNat_of_nonneg (by omega)] at hf
  rw [hf]; simp only [awcFlags, hf]

theorem ZE_run (s : St) (N M : Int) (x : Bits) (h : x.w = M) (hM : 0 ≤ M) (hNM : M ≤ N) :
    ∃ v : BitVec N.toNat, («ZeroExtend-1» N M x).run s = .ok (⟨N.toNat, v⟩, s) ∧ v.toNat = x.v.toNat := by
  obtain ⟨xw, xv⟩ := x
  simp only at h; subst h
  obtain ⟨k, rfl⟩ : ∃ k : Nat, N = xw + k := ⟨(N - xw).toNat, by omega⟩
  have e1 : ((xw : Int) + k - xw).toNat = k := by omega
  have e2 : ((xw : Int) + k).toNat = k + xw := by omega
  simp [«ZeroExtend-1», «Zeros-1», Asl.assert, Asl.Int.slice, Bits.concat, show (xw : Int) ≤ xw + k by omega,
    show (0 : Int) ≤ xw + k - xw by omega]
  have e3 : (↑xw + ↑k - ↑xw : Int).toNat + xw = (↑xw + ↑k : Int).toNat := by omega
  refine ⟨BitVec.cast e3 (0#(↑xw + ↑k - ↑xw : Int).toNat ++ xv), ⟨by omega, ?_⟩, ?_⟩
  · generalize (↑xw + ↑k - ↑xw : Int).toNat = a at e3 ⊢
    generalize (↑xw + ↑k : Int).toNat = b at e3 ⊢
    subst e3; rfl
  · simp [BitVec.toNat_append]

theorem slice_word (x : BitVec 32) (lo n : Int) (h : (0 ≤ lo ∧ 0 ≤ n ∧ lo + n ≤ 32) = True) :
    (Bits.slice (⟨32, x⟩ : Bits) lo n : M Bits) = pure ⟨n.toNat, (x >>> lo.toNat).setWidth n.toNat⟩ := by
  simp only [Bits.slice]
  rw [if_pos (by simpa using h)]

theorem ZE_run' (s : St) (N M : Int) (x : Bits) (h : x.w = M) (hM : 0 ≤ M) (hNM : M ≤ N) :
    («ZeroExtend-1» N M x).run s = .ok (⟨N.toNat, BitVec.ofNat N.toNat x.v.toNat⟩, s) := by
  obtain ⟨v, hv, hv'⟩ := ZE_run s N M x h hM hNM
  rw [hv]; congr
  apply BitVec.eq_of_toNat_eq
  rw [hv', BitVec.toNat_ofNat, Nat.mod_eq_of_lt]
  have := x.v.isLt
  have : 2 ^ x.w ≤ 2 ^ N.toNat := Nat.pow_le_pow_right (by decide) (by omega)
  omega

theorem ZE_imm (s : St) (N : Int) (hN : N = 32 ∨ N = 64) (a : BitVec 12) (imm : BitVec 12) :
    («ZeroExtend-1» N 24 ((⟨12, a⟩ : Bits).concat ⟨12, imm⟩)).run s =
      .ok (⟨N.toNat, BitVec.ofNat N.toNat (a ++ imm).toNat⟩, s) :=
  ZE_run' s N 24 _ rfl (by decide) (by omega)

theorem ZE_64 (s : St) (M : Int) (x : Bits) (h : x.w = M) (hM : M = 32 ∨ M = 64) :
    («ZeroExtend-1» 64 M x).run s = .ok (⟨64, BitVec.ofNat 64 x.v.toNat⟩, s) :=
  ZE_run' s 64 M x h (by omega) (by omega)

/-- `Inv` is about the configuration only: a state with the configuration of one satisfying it,
satisfies it. -/
theorem _root_.KrakenASL.Inv.of_fixed {σ σ' : St} (h : Inv σ) (hf : σ'.fixed = σ.fixed) : Inv σ' := by
  have hf' := hf
  simp only [St.fixed, Prod.mk.injEq] at hf'
  obtain ⟨hel, hnrw, hil, hss, hfeat, -, -, -, -, -, ⟨-, -, -, hidi, hcu⟩⟩ := hf'
  exact ⟨hel ▸ h.el0, hnrw ▸ h.aarch64, hfeat ▸ h.aa64, hil ▸ h.legal, hss ▸ h.noStep,
    fun σ'' h'' => h.addrTop σ'' (h''.trans hf), fun σ'' h'' => h.noGcs σ'' (h''.trans hf),
    fun σ'' h'' => h.noAlignCheck σ'' (h''.trans hf), fun σ'' h'' => h.littleEndian σ'' (h''.trans hf),
    fun σ'' h'' => h.noPointerCheck σ'' (h''.trans hf), fun σ'' h'' => h.noTagCheck σ'' (h''.trans hf),
    fun σ'' h'' => h.noSpe σ'' (h''.trans hf), fun σ'' h'' => h.noBrbe σ'' (h''.trans hf),
    by unfold ScaGranuleOK; rw [hidi]; exact h.scaGranule,
    by unfold Devpage2OK; rw [hcu]; exact h.devpage2,
    by unfold HcxEl2; rw [hfeat]; exact h.hcxEl2⟩

/-! ## Soundness and completeness whatever the next PC

The branches are the only instructions for which the theorems need the next PC to be a user-space
address (`Low`): every other instruction keeps Kraken's PC in step with the spec's wherever it
continues. Their proofs show the statements with the condition dropped, `SoundForAnyPC` and
`CompleteForAnyPC`, which imply `SoundFor` and `CompleteFor` (`SoundForAnyPC.sound`,
`CompleteForAnyPC.complete`). -/

theorem _root_.Kraken.Effects.All.imp {post post' : MachineState → Prop} (x : Effects) (h : x.All post)
    (hp : ∀ st, post st → post' st) : x.All post' := by
  induction x with
  | done => exact hp _ h
  | undefined cont ih => exact fun v => ih v (h v)
  | require_read_access _ cont ih => exact ih () h
  | require_write_access _ cont ih => exact ih () h
  | require_exec_access _ cont ih => exact ih () h
  | _ => exact h

/-- `SoundFor` without the condition that Kraken's next PC is `Low`. -/
def SoundForAnyPC [Labels] (i : Instr) (e : Enc) (p : Std.Rco Int64) : Prop :=
  ∀ s σ (post : MachineState → Prop), Setting s p σ → (Kraken.run i s p).All post →
    (Arm.run e σ).All (fun (_, σ') => Inv σ' ∧ σ'.fixed = σ.fixed ∧ ∃ st', Rel st' σ' ∧ post st')
      (fun _ => False)

/-- `CompleteFor` without the condition that Kraken's next PC is `Low`. -/
def CompleteForAnyPC [Labels] (i : Instr) (e : Enc) (p : Std.Rco Int64) : Prop :=
  ∀ s σ (post : MachineState → Prop), CompleteSetting s p σ →
    (Arm.run e σ).All (fun (_, σ') => ∀ st', Rel st' σ' → post st') (fun _ => False) →
      (Kraken.run i s p).All post

/-- `MatchesASL` with `SoundForAnyPC` and `CompleteForAnyPC`. -/
def MatchesASLAnyPC (i : Instr) : Prop :=
  (∀ (_ : Labels) (p : Std.Rco Int64) e, e ∈ encode i (·.interp! p) → SoundForAnyPC i e p) ∧
    (¬ Imprecise i → ∀ (_ : Labels) (p : Std.Rco Int64) e, e ∈ encode i (·.interp! p) →
      CompleteForAnyPC i e p)

theorem SoundForAnyPC.sound [Labels] {i : Instr} {e : Enc} {p : Std.Rco Int64}
    (h : SoundForAnyPC i e p) : SoundFor i e p := fun s σ post hs hk =>
  Outcome.All_mono _ (fun _ ⟨hi, hf, st', hr, _, hp⟩ => ⟨hi, hf, st', hr, hp⟩) (fun _ h => h)
    (h s σ _ hs hk)

theorem CompleteForAnyPC.complete [Labels] {i : Instr} {e : Enc} {p : Std.Rco Int64}
    (h : CompleteForAnyPC i e p) : CompleteFor i e p := fun s σ post hs ha =>
  h s σ (fun st => Low st.pc.toBitVec → post st) hs
    (Outcome.All_mono _ (fun _ hp st' hr _ => hp st' hr) (fun _ h => h) ha)

theorem MatchesASLAnyPC.toMatchesASL {i : Instr} (h : MatchesASLAnyPC i) : MatchesASL i :=
  ⟨fun _ p e he => (h.1 _ p e he).sound, fun hi _ p e he => (h.2 hi _ p e he).complete⟩

end KrakenASL.Proofs
