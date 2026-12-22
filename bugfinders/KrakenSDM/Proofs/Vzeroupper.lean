module

public import KrakenSDM.Proofs.Vpaddd
import all Kraken.Mem

open Kraken.X64

/-!
# `vzeroupper`

Soundness and completeness of Kraken's `vzeroupper` (`VEX.128.0F.WIG 77`), against the interim spec
`interim/VZEROUPPER.xml` (no form at the pin, intel/SDM#11). The spec's loop over registers
0 to 15 in 64-bit mode (`Instr_VZEROUPPER_run`, `zeroUpN`) and Kraken's fold `RegZmms.zeroUpper` both
clear bits 128 and up of registers 0 to 15 and keep registers 16 to 31 (`foldl_update_range`,
`get512_foldl_set512`). Kraken records the instruction at every vector width; all are the same.
-/

@[expose] public section

namespace KrakenSDM.Spec


open Classical in
/-- A fold that rewrites register `r` from its old value, for each `r` of a list without repeats,
changes exactly the registers in the list. -/
theorem get512_foldl_set512 (f : BitVec 512 → BitVec 512) :
    ∀ (l : List RegMm) (s : RegZmms) (q : RegMm), l.Nodup →
      (l.foldl (fun s r => s.set512 r (f (s.get512 r))) s).get512 q = if q ∈ l then f (s.get512 q) else s.get512 q
  | [], s, q, _ => by simp
  | a :: l, s, q, hnd => by
    obtain ⟨ha, hl⟩ := List.nodup_cons.mp hnd
    rw [List.foldl_cons, get512_foldl_set512 f l _ q hl]
    by_cases hq : q = a
    · subst hq; simp [ha, RegZmms.get512_set512]
    · by_cases hql : q ∈ l <;> simp [hq, hql, RegZmms.get512_set512]

/-- The same for the spec's register file, indexed by `Fin 32`. -/
theorem foldl_update_range (g : BitVec 512 → BitVec 512) :
    ∀ (n : Nat) (z : Fin 32 → BitVec 512) (j : Fin 32), n ≤ 32 →
      ((List.range n).foldl (fun z (i : Nat) => update z (Fin.ofNat 32 i) (g (z (Fin.ofNat 32 i)))) z) j =
        if j.val < n then g (z j) else z j
  | 0, z, j, _ => by simp
  | n + 1, z, j, hn => by
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    by_cases hj : j.val = n
    · have : Fin.ofNat 32 n = j := by ext; simp [Fin.ofNat, hj]; omega
      rw [this, update_self, foldl_update_range g n z j (by omega)]
      simp [hj]
    · have : j ≠ Fin.ofNat 32 n := by intro h; apply hj; rw [h]; simp [Fin.ofNat]; omega
      rw [show update _ (Fin.ofNat 32 n) _ j = _ from ite_eq_right_iff.mpr (fun h => absurd h this), foldl_update_range g n z j (by omega)]
      by_cases hl : j.val < n
      · simp [hl, show j.val < n + 1 by omega]
      · simp [hl, show ¬ j.val < n + 1 by omega]

/-- `VZEROUPPER`'s value for one register: bits 128 and up cleared. -/
def zeroUp (x : BitVec 512) : BitVec 512 := (x.setWidth 128).setWidth 512

theorem setSlice_zeroUp (x : BitVec 512) :
    Isa.setSlice (⟨512, x⟩ : Bits) 128 384 (Isa.Zero 384) = ⟨512, zeroUp x⟩ := by
  simp only [Isa.setSlice_mk, Isa.Zero]
  congr 1
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [zeroUp, BitVec.getLsbD_setWidth, BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not,
    BitVec.getLsbD_shiftLeft, BitVec.getLsbD_allOnes]
  by_cases h1 : i < 128 <;> simp (disch := omega) [h1, hi] <;> omega

/-- The spec's registers after `VZEROUPPER`'s loop over the first `n` of them. -/
def zeroUpN (n : Nat) (z : Fin 32 → BitVec 512) : Fin 32 → BitVec 512 :=
  (List.range n).foldl (fun z (i : Nat) => update z (Fin.ofNat 32 i) (zeroUp (z (Fin.ofNat 32 i)))) z

theorem regIndex_nat (a : Nat) (ha : a < 32) : regIndex ((0 : Int) + (a : Int)) = .ok (Fin.ofNat 32 a) := by
  unfold regIndex
  split
  · congr 1; apply Fin.ext; simp [Fin.ofNat]; omega
  · omega

theorem forIn_zeroUp : ∀ (l : List Nat) (_ : ∀ i ∈ l, i < 32) (τ : St),
    (forIn (m := M) (l.map (fun i : Nat => (0 : Int) + (i : Int))) PUnit.unit (fun i _ => do
        let x ← ZMM i
        ZMM_write i (Isa.setSlice x 128 384 (Isa.Zero 384))
        pure (ForInStep.yield PUnit.unit))).run τ =
      .ok (PUnit.unit, { τ with zmm := l.foldl (fun z (i : Nat) => update z (Fin.ofNat 32 i) (zeroUp (z (Fin.ofNat 32 i)))) τ.zmm })
  | [], _, τ => rfl
  | a :: l, hl, τ => by
    rw [List.map_cons, List.forIn_cons]
    have ha := regIndex_nat a (hl a (List.mem_cons_self ..))
    have hZ : (ZMM ((0 : Int) + (a : Int))).run τ = .ok (⟨512, τ.zmm (Fin.ofNat 32 a)⟩, τ) := by
      simp only [ZMM, ha, run_bind, run_lift_ok, Outcome.bind, run_get, run_pure]
    have hW : ∀ v, (ZMM_write ((0 : Int) + (a : Int)) ⟨512, v⟩).run τ =
        .ok ((), { τ with zmm := update τ.zmm (Fin.ofNat 32 a) v }) := fun v => by
      simp only [ZMM_write, ha, run_bind, run_lift_ok, Outcome.bind, Bits.as_mk, run_modify]
    simp only [run_bind, hZ, Outcome.bind, setSlice_zeroUp, hW, run_pure]
    rw [forIn_zeroUp l (fun i hi => hl i (List.mem_cons_of_mem _ hi))]
    rfl

theorem Instr_VZEROUPPER_run (τ : St) (h : In_64Bit_Mode.run τ = .ok (true, τ)) :
    Instr_VZEROUPPER.run τ = .ok ((), { τ with zmm := zeroUpN 16 τ.zmm }) := by
  have hr : Isa.intRange 0 15 = (List.range 16).map (fun i : Nat => (0 : Int) + (i : Int)) := by
    simp only [Isa.intRange]; rfl
  simp only [Instr_VZEROUPPER, run_bind, h, Outcome.bind, ite_true, hr]
  rw [forIn_zeroUp _ (fun i hi => by simp at hi; omega)]
  rfl

/-- The state after `vzeroupper`, ending at `nip`. -/
def vzuPost (σ : St) (nip : BitVec 64) : St :=
  { σ with zmm := zeroUpN 16 σ.zmm, rip := nip, nextIp := nip, branchTaken := false, defaultErrorCode := 0 }

theorem zeroUp_take (x : BitVec 512) : zeroUp x = (x.take 128).zeroExtend 512 := by
  simp only [zeroUp, BitVec.take]; ext i hi; simp

open Classical in
theorem mem_zeroUpper_list (q : RegMm) :
    q ∈ [RegMm.mm0, .mm1, .mm2, .mm3, .mm4, .mm5, .mm6, .mm7, .mm8, .mm9, .mm10, .mm11, .mm12, .mm13, .mm14,
      .mm15] ↔ q.num < 16 := by
  cases q <;> simp (config := {decide := true})

theorem zeroUpper_get512 (z : RegZmms) (q : RegMm) :
    z.zeroUpper.get512 q = if q.num < 16 then zeroUp (z.get512 q) else z.get512 q := by
  classical
  rw [RegZmms.zeroUpper, get512_foldl_set512 (fun x => (x.take 128).zeroExtend 512) _ z q (by decide)]
  by_cases hq : q.num < 16
  · simp only [(mem_zeroUpper_list q).mpr hq, hq, ite_true, zeroUp_take]
  · simp only [show q ∉ _ from fun h => hq ((mem_zeroUpper_list q).mp h), hq, ite_false]

/-- `Inv` does not read the vector registers. -/
theorem Inv_zmm (σ : St) (h : Inv σ) (Z : Fin 32 → BitVec 512) (nip : BitVec 64) :
    Inv { σ with zmm := Z, rip := nip, nextIp := nip, branchTaken := false, defaultErrorCode := 0 } :=
  h.congr rfl rfl

/-- A step that sets every vector register, and nothing else visible. -/
theorem zmms_rel (s : MachineData) (σ : St) (pc pc' : Int64) (hrel : Rel ⟨s, pc'⟩ σ) (Z' : RegZmms)
    (Z : Fin 32 → BitVec 512) (hZ : ∀ q : RegMm, Z q.fin = Z'.get512 q) :
    Rel ⟨{ s with zmms := Z' }, pc⟩
      { σ with zmm := Z, rip := pc.toBitVec, nextIp := pc.toBitVec, branchTaken := false, defaultErrorCode := 0 } :=
  { hrel with zmm := hZ, pc := rfl }

theorem vzu_rel (s : MachineData) (σ : St) (pc pc' : Int64) (hinv : Inv σ) (hrel : Rel ⟨s, pc'⟩ σ) :
    Inv (vzuPost σ pc.toBitVec) ∧ Rel ⟨{ s with zmms := s.zmms.zeroUpper }, pc⟩ (vzuPost σ pc.toBitVec) := by
  refine ⟨Inv_zmm σ hinv _ _, zmms_rel s σ pc pc' hrel _ _ fun q => ?_⟩
  simp only [zeroUpN]
  rw [foldl_update_range zeroUp 16 σ.zmm q.fin (by decide), zeroUpper_get512, hrel.zmm, RegMm.fin_val]

theorem encode_vzeroupper (aw : AvxWidth) (choice : Nat) (val : Val) (e : Enc)
    (he : encode (.avx .W64 aw .vzeroupper) choice val = some e) :
    e.form = .VZEROUPPER ∧ VexLayout e ∧ e.vexF.vvvv = 0 ∧ e.bytes.length = e.ipOffset := by
  obtain ⟨row, hr, wide, hm⟩ := mem_encodings (mem_of_encode he)
  rw [show rows (.avx .W64 aw .vzeroupper) val = [vexRow .VZEROUPPER 0 []] by cases aw <;> rfl,
    List.mem_singleton] at hr
  subst hr
  have hl := vexRow_layout _ _ _ _ _ e hm rfl (by decide) (by simp) rfl
    (by simp [FormName.digits, form_encoding, Covers]) (fun h => by simp [form_encoding] at h)
  simp [Row.encode, vexRow, FormName.digits, form_encoding, Fields.finish, Fields.rex?] at hm
  subst hm
  exact ⟨rfl, hl, rfl, rfl⟩

theorem vzeroupper_run (σ : St) (h : Inv σ) (hv : VexOn σ) (dc : Decode) (hc : dc.context.vvvv = Isa.bv 4 0)
    (hl : dc.context.lock_prefix_present = false) (nip : BitVec 64) (hip : dc.ip = ⟨64, nip⟩) :
    (step (Form.VZEROUPPER dc)).run σ = .ok ((), vzuPost σ nip) := by
  have hτ := Inv_resetStep σ h
  have hvτ : VexOn (resetStep σ) := hv
  obtain ⟨-, -, c3⟩ := sse_conds _ hτ dc.context
  obtain ⟨m1, m2, m3⟩ := vex_conds _ hτ hvτ dc.context
  have hp := popStart_inv σ nip h
  simp only [step, Form.VZEROUPPER, hip, run_bind, run_Branch_Taken_write, run_modify, Outcome.bind]
  rw [show ({ σ with branchTaken := false, defaultErrorCode := 0 } : St) = resetStep σ from rfl]
  simp only [hc, vvvv_ok, Outcome.bind, run_bind, cond_LockPrefix_run, hl, m1, m2, m3, c3, Bool.false_eq_true,
    ite_false, run_Next_IP_write]
  rw [show ({ resetStep σ with nextIp := nip } : St) = popStart σ nip from rfl,
    Instr_VZEROUPPER_run _ (In64 _ hp.longMode.2 hp.cs64)]
  simp only [Outcome.bind, run_Branch_Taken]
  rfl

theorem interp_vzeroupper [Labels] (aw : AvxWidth) (st : MachineData) (p : Std.Rco Int64)
    (post : MachineState → Prop) :
    (Kraken.run (.avx .W64 aw .vzeroupper) st p).All post ↔ post ⟨{ st with zmms := st.zmms.zeroUpper }, p.upper⟩ :=
  Iff.rfl

/-- Kraken's `vzeroupper` matches Intel's spec (the interim `VZEROUPPER` form): both clear bits 128 and
up of registers 0 to 15 and keep registers 16 to 31. -/
theorem vzeroupper_matches (aw : AvxWidth) : MatchesSDM (.avx .W64 aw .vzeroupper) := by
  refine matches_of_stepVex _ _ (vex_feature _ rfl)
    (fun p choice e he => (encode_vzeroupper aw choice _ e he).2.1)
    fun p choice e he s₀ σ ⟨hinv, hrel, hplaced⟩ hv => ⟨?_⟩
  obtain ⟨hf, -, hvv, hlen⟩ := encode_vzeroupper aw choice _ e he
  have hu : p.lower.toBitVec + BitVec.ofNat 64 e.ipOffset = p.upper.toBitVec := by rw [hplaced.len, hlen]
  have hr := vzu_rel s₀ σ p.upper _ hinv hrel
  have hrun : Sdm.runAtV e p.lower.toBitVec σ = .ok ((), vzuPost σ p.upper.toBitVec) := by
    simp only [Sdm.runAtV, hf, FormName.run_VZEROUPPER]
    exact vzeroupper_run σ hinv hv _ (by simp only [Enc.decodeV, ctxV, hvv]) rfl _ (by rw [← hu]; rfl)
  refine ⟨false, fun _ => _, fun _ => _, ?_, fun _ => ⟨hr.1, rfl, hr.2⟩, fun post => interp_vzeroupper aw s₀ p post⟩
  rw [hrun]
  exact Outcome.picks_ok false fun _ => ((), vzuPost σ p.upper.toBitVec)

theorem vzeroupper_placeable (aw : AvxWidth) : Placeable (.avx .W64 aw .vzeroupper) :=
  placeable_of_one_row _ (vexRow .VZEROUPPER 0 []) fun _ => by cases aw <;> rfl

end KrakenSDM.Spec
