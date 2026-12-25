module

public import KrakenASL.Proofs.LdUr
public import KrakenASL.Proofs.LdrStrIdx
import all Kraken.Mem

/-! # Byte, halfword and sign-extending loads and stores (immediate offset)

`LDRB`, `STRB`, `LDRH`, `STRH`, `LDRSB`, `LDRSH` (both widths) and `LDRSW`, each with an unsigned
scaled offset, pre-index or post-index. Every class has the same shape: make the access descriptor,
read the base (checking SP's alignment when it is SP), add the offset (before the access, or after
it when post-indexed), a load tail (`LdUr.ldTail`) or a store tail (`LdUr.stTail`), and with
writeback the base written back (`LdrStrIdx.wbk`). The generic theorems `nld_matches` and
`nst_matches` prove soundness and completeness from that shape; each class supplies its run
(`*_eq`, the writeback forms where the base, not SP, is not the transfer register) and Kraken's
step (`kraken_*`). Where the base is the transfer register the spec leaves the outcome to the
implementation (`Instr.unpredictable`, excluded): `*_undef` shows that an allowed choice raises
Undefined Instruction, and `*_completes` that Kraken completes. -/

@[expose] public section

open Kraken.AArch64

namespace KrakenASL.Proofs.LdrNarrow

open KrakenASL KrakenASL.Spec KrakenASL.Asl KrakenASL.Proofs KrakenASL.Proofs.LdrStr
open KrakenASL.Proofs.LdrStrIdx KrakenASL.Proofs.LdUr

/-! ## The spec's side -/

/-- The access address: the base plus the offset, except post-indexed (the base). -/
def nAcc : Option Index → BitVec 64 → BitVec 64 → BitVec 64
  | some .Post, b, _ => b
  | _, b, off => b + off

/-- The spec's state after the access `σ`, with the base `n` written back (`nb`) when indexed. -/
def nFin : Option Index → St → Nat → BitVec 64 → St
  | none, σ, _, _ => σ
  | some _, σ, n, nb => wbSt σ n nb

/-- An access once the base `b` is read: the offset added, the `tail` at the address, and the
writeback when indexed. -/
def nBody (n : Nat) (off : BitVec 64) (a : AccessDescriptor) (tail : Bits → Spec.M Unit) :
    Option Index → Bits → Spec.M Unit
  | none => fun b => «AddressAdd-1» b ⟨64, off⟩ a >>= tail
  | some .Pre => fun b =>
    «AddressAdd-1» b ⟨64, off⟩ a >>= fun addr => tail addr >>= fun _ => wbk n addr
  | some .Post => fun b => tail b >>= fun _ => «AddressAdd-1» b ⟨64, off⟩ a >>= fun nb => wbk n nb

/-- A class's run: the access descriptor, then the base read and `nBody`. -/
def nRun (memop : MemOp) (tc : Bool) (n t : Nat) (ix : Option Index) (off : BitVec 64)
    (tail : AccessDescriptor → Bits → Spec.M Unit) (σ : St) : Outcome (Exn × St) (Unit × St) :=
  ((«CreateAccDescGPR-1» memop false false tc (t : Int)).run σ).bind fun q =>
    (withBase n (nBody n off q.1 (tail q.1) ix)).run q.2

theorem ldTail_run (σ : St) (h : Inv σ) (kb : Nat) (hk : kb = 1 ∨ kb = 2 ∨ kb = 4 ∨ kb = 8)
    {w : RegWidth} (dst : RegOrZr w) (ext : Int → Int → Bits → Spec.M Bits) (a : AccessDescriptor)
    (ha : GprAcc a) (hp : a.ispair = false) (addr : BitVec 64) (bs : List UInt8) (v : BitVec w.bits)
    (hl : σ.mem.loadBytes addr kb = some bs) (hlow : MemLow σ.mem)
    (he : (ext (w.bits : Int) ((8 * kb : Nat) : Int)
      ⟨8 * kb, BitVec.ofNat (8 * kb) (Nat.ofBytes bs)⟩).run σ = .ok (⟨w.bits, v⟩, σ)) :
    (ldTail ((8 * kb : Nat) : Int) (w.bits : Int) ext (zrField dst).toNat a ⟨64, addr⟩).run σ =
      .ok ((), MovWide.wr σ (zrField dst).toNat (v.setWidth 64)) := by
  unfold ldTail
  rw [bind_run, mem_read σ h kb hk addr a ha hp bs hl hlow, Outcome.ok_bind']
  dsimp only
  rw [bind_run, he, Outcome.ok_bind']
  exact MovWide.Xw_zr_run σ dst v

theorem ldTail_bad (σ : St) (h : Inv σ) (kb : Nat) (hk : kb = 1 ∨ kb = 2 ∨ kb = 4 ∨ kb = 8)
    (rs : Int) (ext : Int → Int → Bits → Spec.M Bits) (t : Nat) (a : AccessDescriptor)
    (ha : GprAcc a) (hp : a.ispair = false) (addr : BitVec 64)
    (hm : Asl.Mem.mapped σ.mem addr kb = false) :
    ((ldTail ((8 * kb : Nat) : Int) rs ext t a ⟨64, addr⟩).run σ).Bad := by
  unfold ldTail
  rw [bind_run]
  exact Outcome.Bad_bind_left _ _ (mem_read_bad σ h kb hk addr a ha hp hm)

theorem stTail_run (σ : St) (h : Inv σ) (kb : Nat) (hk : kb = 1 ∨ kb = 2 ∨ kb = 4 ∨ kb = 8)
    {w : RegWidth} (src : RegOrZr w) (a : AccessDescriptor) (ha : GprAcc a) (hp : a.ispair = false)
    (addr : BitVec 64) (hR : ∀ r : XReg, (σ._R r.num).w = 64)
    (hm : Asl.Mem.mapped σ.mem addr kb = true) (hlow : MemLow σ.mem) :
    (stTail ((8 * kb : Nat) : Int) (zrField src).toNat a ⟨64, addr⟩).run σ =
      .ok ((), stored σ addr (Nat.toBytes kb (xval σ (zrField src).toNat (8 * kb)).toNat)) := by
  unfold stTail
  have hx := X_zr_run' σ (zrField src) ((8 * kb : Nat) : Int) (by omega) (Branch.zr_R σ hR src)
  simp only [Int.toNat_natCast] at hx
  rw [bind_run, hx, Outcome.ok_bind']
  exact mem_write σ h kb hk _ a ha hp _ hm hlow

theorem stTail_bad (σ : St) (h : Inv σ) (kb : Nat) (hk : kb = 1 ∨ kb = 2 ∨ kb = 4 ∨ kb = 8)
    {w : RegWidth} (src : RegOrZr w) (a : AccessDescriptor) (ha : GprAcc a) (hp : a.ispair = false)
    (addr : BitVec 64) (hR : ∀ r : XReg, (σ._R r.num).w = 64)
    (hm : Asl.Mem.mapped σ.mem addr kb = false) :
    ((stTail ((8 * kb : Nat) : Int) (zrField src).toNat a ⟨64, addr⟩).run σ).Bad := by
  unfold stTail
  have hx := X_zr_run' σ (zrField src) ((8 * kb : Nat) : Int) (by omega) (Branch.zr_R σ hR src)
  simp only [Int.toNat_natCast] at hx
  rw [bind_run, hx, Outcome.ok_bind']
  exact mem_write_bad σ h kb hk _ a ha hp _ hm

theorem nld_all (σ : St) (h : Inv σ) (base : RegOrSp .W64) (hsp : σ._SP_EL0.w = 64)
    (hR : ∀ r : XReg, (σ._R r.num).w = 64)
    (hal : (regField base).toNat = 31 → (baseVal σ 31).toNat % 16 = 0 ∨ ¬ StackAlignChecked σ)
    (ix : Option Index)
    (tc : Bool) (off : BitVec 64) (kb : Nat) (hk : kb = 1 ∨ kb = 2 ∨ kb = 4 ∨ kb = 8)
    {w : RegWidth} (dst : RegOrZr w) (ext : Int → Int → Bits → Spec.M Bits) (bs : List UInt8)
    (v : BitVec w.bits)
    (hl : σ.mem.loadBytes (nAcc ix (baseVal σ (regField base).toNat) off) kb = some bs)
    (hlow : MemLow σ.mem)
    (he : ∀ σ', (ext (w.bits : Int) ((8 * kb : Nat) : Int)
      ⟨8 * kb, BitVec.ofNat (8 * kb) (Nat.ofBytes bs)⟩).run σ' = .ok (⟨w.bits, v⟩, σ')) :
    (nRun .MemOp_LOAD tc (regField base).toNat (zrField dst).toNat ix off
      (fun a => ldTail ((8 * kb : Nat) : Int) (w.bits : Int) ext (zrField dst).toNat a) σ).All
      (fun p => p.2 = nFin ix (MovWide.wr σ (zrField dst).toNat (v.setWidth 64)) (regField base).toNat
        (baseVal σ (regField base).toNat + off)) (fun _ => False) := by
  unfold nRun
  rw [Outcome.All_bind]
  refine createAcc1_all σ h _ _ _ _ _ (fun a ha hp => ?_)
  dsimp only
  unfold withBase
  rw [base_run' σ h base hsp hR hal]
  have h' := wr_inv σ h (zrField dst).toNat (v.setWidth 64)
  have hn : (regField base).toNat < 32 := (regField base).isLt
  cases ix with
  | none =>
    simp only [nAcc] at hl
    simp only [nBody, nFin]
    rw [bind_run, addressAdd_run σ h ⟨64, _⟩ ⟨64, off⟩ a rfl ha.el, Outcome.ok_bind']
    simp only [BitVec.setWidth_eq]
    rw [ldTail_run σ h kb hk dst ext a ha hp _ bs v hl hlow (he σ)]
    exact rfl
  | some ix =>
    cases ix with
    | Pre =>
      simp only [nAcc] at hl
      simp only [nBody, nFin]
      rw [bind_run, addressAdd_run σ h ⟨64, _⟩ ⟨64, off⟩ a rfl ha.el, Outcome.ok_bind']
      simp only [BitVec.setWidth_eq]
      rw [bind_run, ldTail_run σ h kb hk dst ext a ha hp _ bs v hl hlow (he σ), Outcome.ok_bind']
      dsimp only
      rw [wbk_run _ h'.el0 _ hn]
      exact rfl
    | Post =>
      simp only [nAcc] at hl
      simp only [nBody, nFin]
      rw [bind_run, ldTail_run σ h kb hk dst ext a ha hp _ bs v hl hlow (he σ), Outcome.ok_bind']
      dsimp only
      rw [bind_run, addressAdd_run _ h' ⟨64, _⟩ ⟨64, off⟩ a rfl ha.el, Outcome.ok_bind']
      simp only [BitVec.setWidth_eq]
      rw [wbk_run _ h'.el0 _ hn]
      exact rfl

theorem nld_bad (σ : St) (h : Inv σ) (base : RegOrSp .W64) (hsp : σ._SP_EL0.w = 64)
    (hR : ∀ r : XReg, (σ._R r.num).w = 64)
    (hal : (regField base).toNat = 31 → (baseVal σ 31).toNat % 16 = 0) (ix : Option Index)
    (tc : Bool) (off : BitVec 64) (kb : Nat) (hk : kb = 1 ∨ kb = 2 ∨ kb = 4 ∨ kb = 8) (rs : Int)
    (ext : Int → Int → Bits → Spec.M Bits) (t : Nat)
    (hm : Asl.Mem.mapped σ.mem (nAcc ix (baseVal σ (regField base).toNat) off) kb = false) :
    (nRun .MemOp_LOAD tc (regField base).toNat t ix off
      (fun a => ldTail ((8 * kb : Nat) : Int) rs ext t a) σ).Bad := by
  unfold nRun
  apply Outcome.Bad_bind_right
  apply createAcc1_ex _ h
  intro a ha hp
  dsimp only
  unfold withBase
  rw [base_run σ h base hsp hR hal]
  cases ix with
  | none =>
    simp only [nAcc] at hm
    simp only [nBody]
    rw [bind_run, addressAdd_run σ h ⟨64, _⟩ ⟨64, off⟩ a rfl ha.el, Outcome.ok_bind']
    simp only [BitVec.setWidth_eq]
    exact ldTail_bad σ h kb hk rs ext t a ha hp _ hm
  | some ix =>
    cases ix with
    | Pre =>
      simp only [nAcc] at hm
      simp only [nBody]
      rw [bind_run, addressAdd_run σ h ⟨64, _⟩ ⟨64, off⟩ a rfl ha.el, Outcome.ok_bind']
      simp only [BitVec.setWidth_eq]
      rw [bind_run]
      exact Outcome.Bad_bind_left _ _ (ldTail_bad σ h kb hk rs ext t a ha hp _ hm)
    | Post =>
      simp only [nAcc] at hm
      simp only [nBody]
      rw [bind_run]
      exact Outcome.Bad_bind_left _ _ (ldTail_bad σ h kb hk rs ext t a ha hp _ hm)

theorem nst_all (σ : St) (h : Inv σ) (base : RegOrSp .W64) (hsp : σ._SP_EL0.w = 64)
    (hR : ∀ r : XReg, (σ._R r.num).w = 64)
    (hal : (regField base).toNat = 31 → (baseVal σ 31).toNat % 16 = 0 ∨ ¬ StackAlignChecked σ)
    (ix : Option Index)
    (tc : Bool) (off : BitVec 64) (kb : Nat) (hk : kb = 1 ∨ kb = 2 ∨ kb = 4 ∨ kb = 8)
    {w : RegWidth} (src : RegOrZr w)
    (hm : Asl.Mem.mapped σ.mem (nAcc ix (baseVal σ (regField base).toNat) off) kb = true)
    (hlow : MemLow σ.mem) :
    (nRun .MemOp_STORE tc (regField base).toNat (zrField src).toNat ix off
      (fun a => stTail ((8 * kb : Nat) : Int) (zrField src).toNat a) σ).All
      (fun p => p.2 = nFin ix (stored σ (nAcc ix (baseVal σ (regField base).toNat) off)
        (Nat.toBytes kb (xval σ (zrField src).toNat (8 * kb)).toNat)) (regField base).toNat
        (baseVal σ (regField base).toNat + off)) (fun _ => False) := by
  unfold nRun
  rw [Outcome.All_bind]
  refine createAcc1_all σ h _ _ _ _ _ (fun a ha hp => ?_)
  dsimp only
  unfold withBase
  rw [base_run' σ h base hsp hR hal]
  have hn : (regField base).toNat < 32 := (regField base).isLt
  cases ix with
  | none =>
    simp only [nAcc] at hm
    simp only [nBody, nFin, nAcc]
    rw [bind_run, addressAdd_run σ h ⟨64, _⟩ ⟨64, off⟩ a rfl ha.el, Outcome.ok_bind']
    simp only [BitVec.setWidth_eq]
    rw [stTail_run σ h kb hk src a ha hp _ hR hm hlow]
    exact rfl
  | some ix =>
    cases ix with
    | Pre =>
      simp only [nAcc] at hm
      simp only [nBody, nFin, nAcc]
      rw [bind_run, addressAdd_run σ h ⟨64, _⟩ ⟨64, off⟩ a rfl ha.el, Outcome.ok_bind']
      simp only [BitVec.setWidth_eq]
      rw [bind_run, stTail_run σ h kb hk src a ha hp _ hR hm hlow, Outcome.ok_bind']
      dsimp only
      rw [wbk_run _ (h.of_fixed rfl : Inv (stored σ _ _)).el0 _ hn]
      exact rfl
    | Post =>
      simp only [nAcc] at hm
      simp only [nBody, nFin, nAcc]
      have h' : Inv (stored σ (baseVal σ (regField base).toNat)
          (Nat.toBytes kb (xval σ (zrField src).toNat (8 * kb)).toNat)) := h.of_fixed rfl
      rw [bind_run, stTail_run σ h kb hk src a ha hp _ hR hm hlow, Outcome.ok_bind']
      dsimp only
      rw [bind_run, addressAdd_run _ h' ⟨64, _⟩ ⟨64, off⟩ a rfl ha.el, Outcome.ok_bind']
      simp only [BitVec.setWidth_eq]
      rw [wbk_run _ h'.el0 _ hn]
      exact rfl

theorem nst_bad (σ : St) (h : Inv σ) (base : RegOrSp .W64) (hsp : σ._SP_EL0.w = 64)
    (hR : ∀ r : XReg, (σ._R r.num).w = 64)
    (hal : (regField base).toNat = 31 → (baseVal σ 31).toNat % 16 = 0) (ix : Option Index)
    (tc : Bool) (off : BitVec 64) (kb : Nat) (hk : kb = 1 ∨ kb = 2 ∨ kb = 4 ∨ kb = 8)
    {w : RegWidth} (src : RegOrZr w)
    (hm : Asl.Mem.mapped σ.mem (nAcc ix (baseVal σ (regField base).toNat) off) kb = false) :
    (nRun .MemOp_STORE tc (regField base).toNat (zrField src).toNat ix off
      (fun a => stTail ((8 * kb : Nat) : Int) (zrField src).toNat a) σ).Bad := by
  unfold nRun
  apply Outcome.Bad_bind_right
  apply createAcc1_ex _ h
  intro a ha hp
  dsimp only
  unfold withBase
  rw [base_run σ h base hsp hR hal]
  cases ix with
  | none =>
    simp only [nAcc] at hm
    simp only [nBody]
    rw [bind_run, addressAdd_run σ h ⟨64, _⟩ ⟨64, off⟩ a rfl ha.el, Outcome.ok_bind']
    simp only [BitVec.setWidth_eq]
    exact stTail_bad σ h kb hk src a ha hp _ hR hm
  | some ix =>
    cases ix with
    | Pre =>
      simp only [nAcc] at hm
      simp only [nBody]
      rw [bind_run, addressAdd_run σ h ⟨64, _⟩ ⟨64, off⟩ a rfl ha.el, Outcome.ok_bind']
      simp only [BitVec.setWidth_eq]
      rw [bind_run]
      exact Outcome.Bad_bind_left _ _ (stTail_bad σ h kb hk src a ha hp _ hR hm)
    | Post =>
      simp only [nAcc] at hm
      simp only [nBody]
      rw [bind_run]
      exact Outcome.Bad_bind_left _ _ (stTail_bad σ h kb hk src a ha hp _ hR hm)

theorem nsp_bad (σ : St) (h : Inv σ) (memop : MemOp) (tc : Bool) (t : Nat) (ix : Option Index)
    (off : BitVec 64) (tail : AccessDescriptor → Bits → Spec.M Unit) (sp : BitVec 64)
    (hsp : σ._SP_EL0 = ⟨64, sp⟩) (hc : StackAlignChecked σ) (ha : sp.toNat % 16 ≠ 0) :
    (nRun memop tc 31 t ix off tail σ).Bad := by
  unfold nRun
  apply Outcome.Bad_bind_right
  apply createAcc1_ex _ h
  intro a _ _
  unfold withBase
  exact base_sp_bad σ h sp hsp hc ha _

/-! ## Kraken's side -/

/-- Kraken's state after the address is computed: the base written back when indexed. -/
def kS [Kraken.Labels] (s : MachineData) (base : RegOrSp .W64) (c : ConstExpr) (p : Std.Rco Int64) :
    Option Index → MachineData
  | none => s
  | some _ => { s with regs := s.regs.setRegOrSp base (knew s base c p) }

/-- Kraken's access address: the base plus the offset, except post-indexed (the base). -/
def kA [Kraken.Labels] (s : MachineData) (base : RegOrSp .W64) (c : ConstExpr) (p : Std.Rco Int64) :
    Option Index → BitVec 64
  | some .Post => s.regs.getRegOrSp base
  | _ => knew s base c p

theorem kraken_aload [Kraken.Labels] (mw : MemWidth) (base : RegOrSp .W64) (c : ConstExpr)
    (ix : Option Index) (s : MachineData) (p : Std.Rco Int64) (ret : mw.type → MachineData → Effects)
    (post : MachineState → Prop) :
    (AddrExpr.interpLoad (w := mw) ⟨base, .imm ⟨c, ix⟩⟩ s p ret).All post ↔
      StackFine s base ∧ ∃ bs, Mem.loadBytes s.dmem (kA s base c p ix) mw.bytes = some bs ∧
        (ret (BitVec.ofNat mw.bits (Nat.ofBytes bs)) (kS s base c p ix)).All post := by
  obtain ⟨b, _⟩ := base
  cases b with
  | SP =>
    cases ix with
    | none =>
      simp only [AddrExpr.interpLoad, AddrExpr.checkSPAlignment, AddrExpr.eval, MachineData.load_eq,
        StackFine, RegOrSp.base, kA, kS, knew, BitVec.signed]
      rw [show (RegOrSp.SP : RegOrSp .W64) = RegOrSp.low .SP .W64 from rfl, getSP, sp_bne]
      by_cases ha : s.regs.SP.toBitVec.toNat % 16 = 0
      · simp only [ha, decide_true, Bool.not_true, Bool.false_eq_true, ite_false, true_implies, true_and]
        rw [Kraken.Effects.All_require_read_access]
        split
        · rename_i i heq
          simp only [_root_.Mem.loadInt] at heq
          obtain ⟨bs, hbs, rfl⟩ := Option.map_eq_some_iff.mp heq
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
    | some ix =>
      cases ix <;>
      · simp only [AddrExpr.interpLoad, AddrExpr.checkSPAlignment, AddrExpr.eval, MachineData.load_eq,
          StackFine, RegOrSp.base, kA, kS, knew, BitVec.signed, BitVec.ofInt_toInt]
        rw [show (RegOrSp.SP : RegOrSp .W64) = RegOrSp.low .SP .W64 from rfl, getSP, sp_bne]
        by_cases ha : s.regs.SP.toBitVec.toNat % 16 = 0
        · simp only [ha, decide_true, Bool.not_true, Bool.false_eq_true, ite_false, true_implies, true_and]
          rw [Kraken.Effects.All_require_read_access]
          split
          · rename_i i heq
            simp only [_root_.Mem.loadInt] at heq
            obtain ⟨bs, hbs, rfl⟩ := Option.map_eq_some_iff.mp heq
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
    cases ix with
    | none =>
      simp only [AddrExpr.interpLoad, AddrExpr.checkSPAlignment, AddrExpr.eval, MachineData.load_eq,
        StackFine, RegOrSp.base, kA, kS, knew, BitVec.signed, reduceCtorEq,
        false_implies, true_and]
      rw [Kraken.Effects.All_require_read_access]
      split
      · rename_i i heq
        simp only [_root_.Mem.loadInt] at heq
        obtain ⟨bs, hbs, rfl⟩ := Option.map_eq_some_iff.mp heq
        constructor
        · intro hp; exact ⟨bs, hbs, by simpa [Int.ofBytes_eq] using hp⟩
        · rintro ⟨bs', hbs', hp⟩
          rw [hbs] at hbs'; cases hbs'
          simpa [Int.ofBytes_eq] using hp
      · rename_i heq
        simp only [_root_.Mem.loadInt] at heq
        simp only [Kraken.Effects.All, false_iff, not_exists, not_and]
        intro bs hbs; simp [hbs] at heq
    | some ix =>
      cases ix <;>
      · simp only [AddrExpr.interpLoad, AddrExpr.checkSPAlignment, AddrExpr.eval, MachineData.load_eq,
          StackFine, RegOrSp.base, kA, kS, knew, BitVec.signed, BitVec.ofInt_toInt, reduceCtorEq,
          false_implies, true_and]
        rw [Kraken.Effects.All_require_read_access]
        split
        · rename_i i heq
          simp only [_root_.Mem.loadInt] at heq
          obtain ⟨bs, hbs, rfl⟩ := Option.map_eq_some_iff.mp heq
          constructor
          · intro hp; exact ⟨bs, hbs, by simpa [Int.ofBytes_eq] using hp⟩
          · rintro ⟨bs', hbs', hp⟩
            rw [hbs] at hbs'; cases hbs'
            simpa [Int.ofBytes_eq] using hp
        · rename_i heq
          simp only [_root_.Mem.loadInt] at heq
          simp only [Kraken.Effects.All, false_iff, not_exists, not_and]
          intro bs hbs; simp [hbs] at heq

theorem kraken_astore [Kraken.Labels] (mw : MemWidth) (base : RegOrSp .W64) (c : ConstExpr)
    (ix : Option Index) (s : MachineData) (p : Std.Rco Int64) (v : mw.type)
    (next : MachineData → Effects) (post : MachineState → Prop) :
    (AddrExpr.interpStore (w := mw) ⟨base, .imm ⟨c, ix⟩⟩ s p v next).All post ↔
      StackFine s base ∧ (∃ bs, Mem.loadBytes s.dmem (kA s base c p ix) mw.bytes = some bs) ∧
        (next { kS s base c p ix with
          dmem := Mem.storeInt s.dmem (kA s base c p ix) mw.bytes v.toInt }).All post := by
  obtain ⟨b, _⟩ := base
  cases b with
  | SP =>
    cases ix with
    | none =>
      simp only [AddrExpr.interpStore, AddrExpr.checkSPAlignment, AddrExpr.eval, MachineData.store_eq,
        StackFine, RegOrSp.base, kA, kS, knew, BitVec.signed]
      rw [show (RegOrSp.SP : RegOrSp .W64) = RegOrSp.low .SP .W64 from rfl, getSP, sp_bne]
      by_cases ha : s.regs.SP.toBitVec.toNat % 16 = 0
      · simp only [ha, decide_true, Bool.not_true, Bool.false_eq_true, ite_false, true_implies, true_and]
        rw [Kraken.Effects.All_require_write_access]
        split
        · rename_i i heq
          simp only [_root_.Mem.loadInt, Option.map_eq_some_iff] at heq
          obtain ⟨bs, hbs, -⟩ := heq
          exact ⟨fun hp => ⟨⟨bs, hbs⟩, hp⟩, fun h => h.2⟩
        · rename_i heq
          simp only [_root_.Mem.loadInt, Option.map_eq_none_iff] at heq
          simp [heq, Kraken.Effects.All]
      · simp only [UInt64.toNat_toBitVec] at ha
        simp [ha, Kraken.Effects.All]
    | some ix =>
      cases ix <;>
      · simp only [AddrExpr.interpStore, AddrExpr.checkSPAlignment, AddrExpr.eval, MachineData.store_eq,
          StackFine, RegOrSp.base, kA, kS, knew, BitVec.signed, BitVec.ofInt_toInt]
        rw [show (RegOrSp.SP : RegOrSp .W64) = RegOrSp.low .SP .W64 from rfl, getSP, sp_bne]
        by_cases ha : s.regs.SP.toBitVec.toNat % 16 = 0
        · simp only [ha, decide_true, Bool.not_true, Bool.false_eq_true, ite_false, true_implies, true_and]
          rw [Kraken.Effects.All_require_write_access]
          split
          · rename_i i heq
            simp only [_root_.Mem.loadInt, Option.map_eq_some_iff] at heq
            obtain ⟨bs, hbs, -⟩ := heq
            exact ⟨fun hp => ⟨⟨bs, hbs⟩, hp⟩, fun h => h.2⟩
          · rename_i heq
            simp only [_root_.Mem.loadInt, Option.map_eq_none_iff] at heq
            simp [heq, Kraken.Effects.All]
        · simp only [UInt64.toNat_toBitVec] at ha
          simp [ha, Kraken.Effects.All]
  | reg x =>
    cases ix with
    | none =>
      simp only [AddrExpr.interpStore, AddrExpr.checkSPAlignment, AddrExpr.eval, MachineData.store_eq,
        StackFine, RegOrSp.base, kA, kS, knew, BitVec.signed, reduceCtorEq,
        false_implies, true_and]
      rw [Kraken.Effects.All_require_write_access]
      split
      · rename_i i heq
        simp only [_root_.Mem.loadInt, Option.map_eq_some_iff] at heq
        obtain ⟨bs, hbs, -⟩ := heq
        exact ⟨fun hp => ⟨⟨bs, hbs⟩, hp⟩, fun h => h.2⟩
      · rename_i heq
        simp only [_root_.Mem.loadInt, Option.map_eq_none_iff] at heq
        simp [heq, Kraken.Effects.All]
    | some ix =>
      cases ix <;>
      · simp only [AddrExpr.interpStore, AddrExpr.checkSPAlignment, AddrExpr.eval, MachineData.store_eq,
          StackFine, RegOrSp.base, kA, kS, knew, BitVec.signed, BitVec.ofInt_toInt, reduceCtorEq,
          false_implies, true_and]
        rw [Kraken.Effects.All_require_write_access]
        split
        · rename_i i heq
          simp only [_root_.Mem.loadInt, Option.map_eq_some_iff] at heq
          obtain ⟨bs, hbs, -⟩ := heq
          exact ⟨fun hp => ⟨⟨bs, hbs⟩, hp⟩, fun h => h.2⟩
        · rename_i heq
          simp only [_root_.Mem.loadInt, Option.map_eq_none_iff] at heq
          simp [heq, Kraken.Effects.All]

/-! ## Agreement, for any class of the shape -/

theorem uoff_eq (mw : MemWidth) (off : Int64) (hf : uoffFits mw.bytes off = true) :
    BitVec.ofNat 64 ((BitVec.ofInt 12 (off.toInt / (mw.bytes : Int))).toNat * mw.bytes) =
      BitVec.ofInt 64 off.toInt := by
  simp only [uoffFits, decide_eq_true_eq] at hf
  obtain ⟨h0, hm, hl⟩ := hf
  have e1 : (BitVec.ofInt 12 (off.toInt / (mw.bytes : Int))).toNat =
      (off.toInt / (mw.bytes : Int)).toNat := by
    rw [BitVec.toNat_ofInt]
    cases mw <;> simp only [MemWidth.bytes] at hm hl ⊢ <;> omega
  have e2 : off.toInt = (((off.toInt / (mw.bytes : Int)).toNat * mw.bytes : Nat) : Int) := by
    cases mw <;> simp only [MemWidth.bytes] at hm hl ⊢ <;> omega
  rw [e1, e2, BitVec.ofInt_natCast, ← e2]

theorem uoff_mem {mw : MemWidth} {cls : Cls} {opc : BitVec 2} {rt : BitVec 5} {base : RegOrSp .W64}
    {off : Int64} {e : Enc} (he : e ∈ ldStUoffEnc mw cls opc rt base off) :
    uoffFits mw.bytes off = true ∧
      e = ⟨cls, ldStUoffWord mw.sizeField opc (BitVec.ofInt 12 (off.toInt / mw.bytes)) (regField base) rt⟩ := by
  unfold ldStUoffEnc at he
  split at he
  · exact ⟨‹_›, List.mem_singleton.mp he⟩
  · simp at he

theorem idx_mem {mw : MemWidth} {cls : Cls} {opc : BitVec 2} {rt : BitVec 5} {base : RegOrSp .W64}
    {pre : BitVec 1} {off : Int64} {e : Enc} (he : e ∈ ldStIdxEnc mw cls opc rt base pre off) :
    simm9Fits off = true ∧
      e = ⟨cls, ldStIdxWord mw.sizeField opc (BitVec.ofInt 9 off.toInt) pre (regField base) rt⟩ := by
  unfold ldStIdxEnc at he
  split at he
  · exact ⟨‹_›, List.mem_singleton.mp he⟩
  · simp at he

theorem immEnc_ne_nil (mw : MemWidth) (clsU clsPre clsPost : Cls) (opc : BitVec 2) (rt : BitVec 5)
    (base : RegOrSp .W64) (ix : Option Index) (off : Int64) :
    ldStImmEnc mw clsU clsPre clsPost opc rt base ix off ≠ [] ↔ ldStImmFits mw ix off = true := by
  cases ix with
  | none => simp only [ldStImmEnc, ldStImmFits, ldStUoffEnc]; split <;> simp_all
  | some ix => cases ix <;> (simp only [ldStImmEnc, ldStImmFits, ldStIdxEnc]; split <;> simp_all)

theorem nAcc_eq [Kraken.Labels] (s : MachineData) (pc : Int64) (σ : St) (hrel : Rel ⟨s, pc⟩ σ)
    (base : RegOrSp .W64) (c : ConstExpr) (p : Std.Rco Int64) (off : BitVec 64)
    (hoff : off = BitVec.ofInt 64 (c.interp! p).toInt) (ix : Option Index) :
    nAcc ix (baseVal σ (regField base).toNat) off = kA s base c p ix := by
  cases ix with
  | none => exact addr_eq' s pc σ hrel base c p off hoff
  | some ix =>
    cases ix with
    | Pre => exact addr_eq' s pc σ hrel base c p off hoff
    | Post => exact baseVal_eq s pc σ hrel base

theorem nld_matches [Kraken.Labels] {w : RegWidth} (i : Instr) (dst : RegOrZr w) (base : RegOrSp .W64)
    (c : ConstExpr) (ix : Option Index) (p : Std.Rco Int64) (cls : Cls) (word : BitVec 32)
    (off : BitVec 64) (tc : Bool) (kb : Nat) (hk : kb = 1 ∨ kb = 2 ∨ kb = 4 ∨ kb = 8)
    (ext : Int → Int → Bits → Spec.M Bits) (F : List UInt8 → BitVec w.bits)
    (hne : ix ≠ none → NoOverlap (regField base).toNat (zrField dst).toNat)
    (hmatch : cls.encodings.any (·.matches word) = true)
    (hcls : ∀ σ, Inv σ → (Cls.run cls ⟨32, word⟩).run σ =
      nRun .MemOp_LOAD tc (regField base).toNat (zrField dst).toNat ix off
        (fun a => ldTail ((8 * kb : Nat) : Int) (w.bits : Int) ext (zrField dst).toNat a) σ)
    (hext : ∀ σ bs, (ext (w.bits : Int) ((8 * kb : Nat) : Int)
      ⟨8 * kb, BitVec.ofNat (8 * kb) (Nat.ofBytes bs)⟩).run σ = .ok (⟨w.bits, F bs⟩, σ))
    (hoff : off = BitVec.ofInt 64 (c.interp! p).toInt)
    (hK : ∀ s post, (KrakenASL.Kraken.run i s p).All post ↔
      StackFine s base ∧ ∃ bs, Mem.loadBytes s.dmem (kA s base c p ix) kb = some bs ∧
        post ⟨{ kS s base c p ix with regs := (kS s base c p ix).regs.setRegOrZr dst (F bs) },
          p.upper⟩)
    (hsp : base.base = .SP → i.spBase = true) :
    SoundForAnyPC i ⟨cls, word⟩ p ∧ CompleteForAnyPC i ⟨cls, word⟩ p := by
  have setup : ∀ s σ, Setting s p σ →
      Inv { σ with krakenBranched := false } ∧ Rel ⟨s, p.lower⟩ { σ with krakenBranched := false } ∧
      ({ σ with krakenBranched := false } : St)._SP_EL0.w = 64 ∧
      (∀ r : XReg, (({ σ with krakenBranched := false } : St)._R r.num).w = 64) ∧
      nAcc ix (baseVal { σ with krakenBranched := false } (regField base).toNat) off =
        kA s base c p ix ∧
      baseVal { σ with krakenBranched := false } (regField base).toNat + off = knew s base c p := by
    intro s σ hs
    have hrel0 := Branch.rel_kb s _ σ hs.rel
    exact ⟨hs.inv.of_fixed rfl, hrel0, by rw [hrel0.sp]; rfl, fun r => by rw [hrel0.gpr r]; rfl,
      nAcc_eq s _ _ hrel0 base c p off hoff ix, addr_eq' s _ _ hrel0 base c p off hoff⟩
  have hfin : ∀ s (σ : St) (v : BitVec 64),
      { nFin ix (MovWide.wr { σ with krakenBranched := false } (zrField dst).toNat v)
          (regField base).toNat (knew s base c p) with
        «_PC» := (nFin ix (MovWide.wr { σ with krakenBranched := false } (zrField dst).toNat v)
          (regField base).toNat (knew s base c p))._PC.add (Bits.lit 64 4) } =
        MovWide.movPost (nFin ix σ (regField base).toNat (knew s base c p)) (zrField dst).toNat v := by
    intro s σ v
    cases ix with
    | none =>
      simp only [nFin]
      unfold MovWide.movPost MovWide.wr
      split <;> rfl
    | some ix =>
      simp only [nFin]
      rw [wb_wr_comm _ _ _ (hne (Option.some_ne_none _))]
      unfold MovWide.movPost MovWide.wr wbSt AddImm.St.setX'
      split <;> split <;> rfl
  have hkb : ∀ (σ : St) (v nb : BitVec 64),
      (nFin ix (MovWide.wr { σ with krakenBranched := false } (zrField dst).toNat v)
        (regField base).toNat nb).krakenBranched = false := by
    intro σ v nb
    cases ix with
    | none => simp only [nFin]; unfold MovWide.wr; split <;> rfl
    | some ix => simp only [nFin]; unfold wbSt MovWide.wr AddImm.St.setX'; split <;> split <;> rfl
  have hpost : ∀ s σ (bs : List UInt8), Setting s p σ →
      Inv (MovWide.movPost (nFin ix σ (regField base).toNat (knew s base c p)) (zrField dst).toNat
          ((F bs).setWidth 64)) ∧
      (MovWide.movPost (nFin ix σ (regField base).toNat (knew s base c p)) (zrField dst).toNat
          ((F bs).setWidth 64)).fixed = σ.fixed ∧
      (MovWide.movPost (nFin ix σ (regField base).toNat (knew s base c p)) (zrField dst).toNat
          ((F bs).setWidth 64)).frame = σ.frame ∧
      Rel ⟨{ kS s base c p ix with regs := (kS s base c p ix).regs.setRegOrZr dst (F bs) }, p.upper⟩
        (MovWide.movPost (nFin ix σ (regField base).toNat (knew s base c p)) (zrField dst).toNat
          ((F bs).setWidth 64)) := by
    intro s σ bs hs
    cases ix with
    | none =>
      obtain ⟨hi, hf, hfr⟩ := MovWide.inv_post σ (zrField dst).toNat ((F bs).setWidth 64) hs.inv
      exact ⟨hi, hf, hfr, MovWide.rel_post s p.lower p.upper σ hs.rel dst _ (by rw [hs.len]; simp)⟩
    | some ix =>
      have hw := wb_inv σ hs.inv (regField base).toNat (knew s base c p)
      have hm := MovWide.inv_post _ (zrField dst).toNat ((F bs).setWidth 64) hw.1
      exact ⟨hm.1, hm.2.1.trans hw.2.1, hm.2.2.trans hw.2.2, MovWide.rel_post _ p.lower p.upper _
        (rel_wb s p.lower σ hs.rel base (knew s base c p)) dst _ (by rw [hs.len]; simp)⟩
  have hrun : ∀ s σ (bs : List UInt8), Setting s p σ → StackFine s base →
      Mem.loadBytes s.dmem (kA s base c p ix) kb = some bs →
      (Arm.run ⟨cls, word⟩ σ).All
        (fun q => q.2 = MovWide.movPost (nFin ix σ (regField base).toNat (knew s base c p))
          (zrField dst).toNat ((F bs).setWidth 64)) (fun _ => False) := by
    intro s σ bs hs hst hbs
    obtain ⟨hi0, hrel0, hsp0, hR0, hacc, hadd⟩ := setup s σ hs
    have hl : ({ σ with krakenBranched := false } : St).mem.loadBytes
        (nAcc ix (baseVal { σ with krakenBranched := false } (regField base).toNat) off) kb = some bs := by
      rw [hacc, hrel0.mem]; exact hbs
    have h1 := nld_all _ hi0 base hsp0 hR0 (fun h => .inl (hal_of s _ _ hrel0 base hst h)) ix tc off kb hk dst
      ext bs
      (F bs) hl hrel0.memLowσ (fun σ' => hext σ' bs)
    rw [← hcls _ hi0, hadd] at h1
    exact arm_all ⟨cls, word⟩ σ _ _ hmatch (hkb σ _ _) (hfin s σ _) h1
  refine ⟨fun s σ post hs hk => ?_, fun s σ post hs harm => ?_⟩
  · rw [hK] at hk
    obtain ⟨hst, bs, hbs, hpk⟩ := hk
    refine Outcome.All_mono _ (fun q hq => ?_) (fun _ h => h) (hrun s σ bs hs hst hbs)
    obtain ⟨_, σ'⟩ := q
    simp only at hq
    subst hq
    obtain ⟨h1, h2, h2', h3⟩ := hpost s σ bs hs
    exact ⟨h1, h2, h2', _, h3, hpk⟩
  · rw [hK]
    obtain ⟨hi0, hrel0, hsp0, hR0, hacc, hadd⟩ := setup s σ hs.toSetting
    have hst : StackFine s base := by
      refine stackFine_of s σ base (fun hb => hs.pre (hsp hb))
        (fun hc hb ha => ?_)
      obtain ⟨r, _⟩ := base
      cases hb
      apply Outcome.not_All_of_Bad _ (arm_bad _ σ hmatch ?_) harm
      rw [hcls _ hi0]
      exact nsp_bad _ hi0 _ _ _ _ _ _ _ (by rw [hrel0.sp]; rfl)
        (StackAlignChecked.krakenBranched false hc) ha
    have hal := hal_of s _ _ hrel0 base hst
    obtain ⟨bs, hbs⟩ : ∃ bs, Mem.loadBytes s.dmem (kA s base c p ix) kb = some bs := by
      cases hmap : Asl.Mem.mapped ({ σ with krakenBranched := false } : St).mem
          (nAcc ix (baseVal { σ with krakenBranched := false } (regField base).toNat) off) kb
      · exfalso
        apply Outcome.not_All_of_Bad _ (arm_bad _ σ hmatch ?_) harm
        rw [hcls _ hi0]
        exact nld_bad _ hi0 base hsp0 hR0 hal ix tc off kb hk _ ext _ hmap
      · obtain ⟨bs, hb⟩ := loadBytes_of_mapped hmap
        rw [hacc, hrel0.mem] at hb
        exact ⟨bs, hb⟩
    refine ⟨hst, bs, hbs, ?_⟩
    obtain ⟨q, hq, hq'⟩ := Outcome.exists_of_All_All _ (hrun s σ bs hs.toSetting hst hbs) harm
    obtain ⟨_, σ'⟩ := q
    simp only at hq'
    subst hq'
    exact hq _ (hpost s σ bs hs.toSetting).2.2.2

/-- The spec's state after a store, and its relation to Kraken's. -/
theorem nst_post [Kraken.Labels] {w : RegWidth} (src : RegOrZr w) (base : RegOrSp .W64) (c : ConstExpr)
    (ix : Option Index) (p : Std.Rco Int64) (kb : Nat) (V : MachineData → BitVec (8 * kb))
    (hV : ∀ s pc σ, Rel ⟨s, pc⟩ σ → xval σ (zrField src).toNat (8 * kb) = V s)
    (s : MachineData) (σ : St) (hs : Setting s p σ)
    (hmap : Asl.Mem.mapped s.dmem (kA s base c p ix) kb = true) :
    Inv (nFin ix (strPost σ (kA s base c p ix)
      (Nat.toBytes kb (xval σ (zrField src).toNat (8 * kb)).toNat)) (regField base).toNat
      (knew s base c p)) ∧
    (nFin ix (strPost σ (kA s base c p ix)
      (Nat.toBytes kb (xval σ (zrField src).toNat (8 * kb)).toNat)) (regField base).toNat
      (knew s base c p)).fixed = σ.fixed ∧
    (nFin ix (strPost σ (kA s base c p ix)
      (Nat.toBytes kb (xval σ (zrField src).toNat (8 * kb)).toNat)) (regField base).toNat
      (knew s base c p)).frame = σ.frame ∧
    Rel ⟨{ kS s base c p ix with
        dmem := Mem.storeInt s.dmem (kA s base c p ix) kb (V s).toInt }, p.upper⟩
      (nFin ix (strPost σ (kA s base c p ix)
        (Nat.toBytes kb (xval σ (zrField src).toNat (8 * kb)).toNat)) (regField base).toNat
        (knew s base c p)) := by
  generalize kA s base c p ix = A at hmap
  have hr := rel_st s p.lower p.upper σ hs.rel (zrField src).toNat kb A (V s)
    (hV s _ σ hs.rel) (by rw [hs.len]; simp) hmap
  have hfx : (strPost σ A (Nat.toBytes kb (xval σ (zrField src).toNat (8 * kb)).toNat)).fixed =
      σ.fixed := rfl
  have hi : Inv (strPost σ A (Nat.toBytes kb (xval σ (zrField src).toNat (8 * kb)).toNat)) :=
    hs.inv.of_fixed hfx
  have hfr := strPost_frame σ A (Nat.toBytes kb (xval σ (zrField src).toNat (8 * kb)).toNat)
  cases ix with
  | none => exact ⟨hi, hfx, hfr, hr⟩
  | some ix =>
    have hw := wb_inv _ hi (regField base).toNat (knew s base c p)
    exact ⟨hw.1, hw.2.1.trans hfx, hw.2.2.trans hfr, rel_wb _ p.upper _ hr base (knew s base c p)⟩

/-- A store's run from a state related to Kraken's, when Kraken's access is fine. -/
theorem nst_run [Kraken.Labels] {w : RegWidth} (src : RegOrZr w) (base : RegOrSp .W64)
    (c : ConstExpr) (ix : Option Index) (p : Std.Rco Int64) (cls : Cls) (word : BitVec 32)
    (off : BitVec 64) (tc : Bool) (kb : Nat) (hk : kb = 1 ∨ kb = 2 ∨ kb = 4 ∨ kb = 8)
    (hmatch : cls.encodings.any (·.matches word) = true)
    (hcls : ∀ σ, Inv σ → (Cls.run cls ⟨32, word⟩).run σ =
      nRun .MemOp_STORE tc (regField base).toNat (zrField src).toNat ix off
        (fun a => stTail ((8 * kb : Nat) : Int) (zrField src).toNat a) σ)
    (hoff : off = BitVec.ofInt 64 (c.interp! p).toInt)
    (s : MachineData) (σ : St) (hs : Setting s p σ) (hst : StackFine s base)
    (hmap : Asl.Mem.mapped s.dmem (kA s base c p ix) kb = true) :
    (Arm.run ⟨cls, word⟩ σ).All
      (fun q => q.2 = nFin ix (strPost σ (kA s base c p ix)
        (Nat.toBytes kb (xval σ (zrField src).toNat (8 * kb)).toNat)) (regField base).toNat
        (knew s base c p)) (fun _ => False) := by
  have hrel0 := Branch.rel_kb s _ σ hs.rel
  have hi0 : Inv { σ with krakenBranched := false } := hs.inv.of_fixed rfl
  have hacc := nAcc_eq s _ _ hrel0 base c p off hoff ix
  have hadd := addr_eq' s _ _ hrel0 base c p off hoff
  have hm : Asl.Mem.mapped ({ σ with krakenBranched := false } : St).mem
      (nAcc ix (baseVal { σ with krakenBranched := false } (regField base).toNat) off) kb = true := by
    rw [hacc, hrel0.mem]; exact hmap
  have h1 := nst_all _ hi0 base (by rw [hrel0.sp]; rfl) (fun r => by rw [hrel0.gpr r]; rfl)
    (fun h => .inl (hal_of s _ _ hrel0 base hst h)) ix tc off kb hk src hm hrel0.memLowσ
  rw [← hcls _ hi0, hacc, hadd] at h1
  refine arm_all ⟨cls, word⟩ σ _ _ hmatch ?_ ?_ h1
  · cases ix with
    | none => rfl
    | some ix => simp only [nFin]; unfold wbSt AddImm.St.setX'; split <;> rfl
  · cases ix with
    | none => rfl
    | some ix => simp only [nFin]; unfold wbSt strPost AddImm.St.setX'; split <;> rfl

theorem nst_matches [Kraken.Labels] {w : RegWidth} (i : Instr) (src : RegOrZr w) (base : RegOrSp .W64)
    (c : ConstExpr) (ix : Option Index) (p : Std.Rco Int64) (cls : Cls) (word : BitVec 32)
    (off : BitVec 64) (tc : Bool) (kb : Nat) (hk : kb = 1 ∨ kb = 2 ∨ kb = 4 ∨ kb = 8)
    (V : MachineData → BitVec (8 * kb))
    (hmatch : cls.encodings.any (·.matches word) = true)
    (hcls : ∀ σ, Inv σ → (Cls.run cls ⟨32, word⟩).run σ =
      nRun .MemOp_STORE tc (regField base).toNat (zrField src).toNat ix off
        (fun a => stTail ((8 * kb : Nat) : Int) (zrField src).toNat a) σ)
    (hV : ∀ s pc σ, Rel ⟨s, pc⟩ σ → xval σ (zrField src).toNat (8 * kb) = V s)
    (hoff : off = BitVec.ofInt 64 (c.interp! p).toInt)
    (hK : ∀ s post, (KrakenASL.Kraken.run i s p).All post ↔
      StackFine s base ∧ (∃ bs, Mem.loadBytes s.dmem (kA s base c p ix) kb = some bs) ∧
        post ⟨{ kS s base c p ix with
          dmem := Mem.storeInt s.dmem (kA s base c p ix) kb (V s).toInt }, p.upper⟩)
    (hsp : base.base = .SP → i.spBase = true) :
    SoundForAnyPC i ⟨cls, word⟩ p ∧ CompleteForAnyPC i ⟨cls, word⟩ p := by
  refine ⟨fun s σ post hs hk => ?_, fun s σ post hs harm => ?_⟩
  · rw [hK] at hk
    obtain ⟨hst, ⟨bs, hbs⟩, hpk⟩ := hk
    refine Outcome.All_mono _ (fun q hq => ?_) (fun _ h => h)
      (nst_run src base c ix p cls word off tc kb hk hmatch hcls hoff s σ hs hst (mapped_of_loadBytes hbs))
    obtain ⟨_, σ'⟩ := q
    simp only at hq
    subst hq
    obtain ⟨h1, h2, h2', h3⟩ := nst_post src base c ix p kb V hV s σ hs (mapped_of_loadBytes hbs)
    exact ⟨h1, h2, h2', _, h3, hpk⟩
  · rw [hK]
    have hrel0 := Branch.rel_kb s _ σ hs.rel
    have hi0 : Inv { σ with krakenBranched := false } := hs.inv.of_fixed rfl
    have hsp0 : ({ σ with krakenBranched := false } : St)._SP_EL0.w = 64 := by rw [hrel0.sp]; rfl
    have hR0 : ∀ r : XReg, (({ σ with krakenBranched := false } : St)._R r.num).w = 64 :=
      fun r => by rw [hrel0.gpr r]; rfl
    have hacc := nAcc_eq s _ _ hrel0 base c p off hoff ix
    have hst : StackFine s base := by
      refine stackFine_of s σ base (fun hb => hs.pre (hsp hb))
        (fun hc hb ha => ?_)
      obtain ⟨r, _⟩ := base
      cases hb
      apply Outcome.not_All_of_Bad _ (arm_bad _ σ hmatch ?_) harm
      rw [hcls _ hi0]
      exact nsp_bad _ hi0 _ _ _ _ _ _ _ (by rw [hrel0.sp]; rfl)
        (StackAlignChecked.krakenBranched false hc) ha
    have hal := hal_of s _ _ hrel0 base hst
    have hmap : Asl.Mem.mapped s.dmem (kA s base c p ix) kb = true := by
      cases hmap : Asl.Mem.mapped ({ σ with krakenBranched := false } : St).mem
          (nAcc ix (baseVal { σ with krakenBranched := false } (regField base).toNat) off) kb
      · exfalso
        apply Outcome.not_All_of_Bad _ (arm_bad _ σ hmatch ?_) harm
        rw [hcls _ hi0]
        exact nst_bad _ hi0 base hsp0 hR0 hal ix tc off kb hk src hmap
      · rw [hacc, hrel0.mem] at hmap
        exact hmap
    obtain ⟨bs, hbs⟩ := loadBytes_of_mapped hmap
    refine ⟨hst, ⟨bs, hbs⟩, ?_⟩
    obtain ⟨q, hq, hq'⟩ := Outcome.exists_of_All_All _
      (nst_run src base c ix p cls word off tc kb hk hmatch hcls hoff s σ hs.toSetting hst hmap) harm
    obtain ⟨_, σ'⟩ := q
    simp only at hq'
    subst hq'
    exact hq _ (nst_post src base c ix p kb V hV s σ hs.toSetting hmap).2.2.2

/-! ## Unchecked stack alignment (for `completePre_needed`) -/

theorem nld_needed [Kraken.Labels] {w : RegWidth} (i : Instr) (dst : RegOrZr w) (base : RegOrSp .W64)
    (c : ConstExpr) (ix : Option Index) (p : Std.Rco Int64) (cls : Cls) (word : BitVec 32)
    (off : BitVec 64) (tc : Bool) (kb : Nat) (hk : kb = 1 ∨ kb = 2 ∨ kb = 4 ∨ kb = 8)
    (ext : Int → Int → Bits → Spec.M Bits) (F : List UInt8 → BitVec w.bits)
    (_hne : ix ≠ none → NoOverlap (regField base).toNat (zrField dst).toNat)
    (hmatch : cls.encodings.any (·.matches word) = true)
    (hcls : ∀ σ, Inv σ → (Cls.run cls ⟨32, word⟩).run σ =
      nRun .MemOp_LOAD tc (regField base).toNat (zrField dst).toNat ix off
        (fun a => ldTail ((8 * kb : Nat) : Int) (w.bits : Int) ext (zrField dst).toNat a) σ)
    (hext : ∀ σ bs, (ext (w.bits : Int) ((8 * kb : Nat) : Int)
      ⟨8 * kb, BitVec.ofNat (8 * kb) (Nat.ofBytes bs)⟩).run σ = .ok (⟨w.bits, F bs⟩, σ))
    (hoff : off = BitVec.ofInt 64 (c.interp! p).toInt)
    (hK : ∀ s post, (KrakenASL.Kraken.run i s p).All post ↔
      StackFine s base ∧ ∃ bs, Mem.loadBytes s.dmem (kA s base c p ix) kb = some bs ∧
        post ⟨{ kS s base c p ix with regs := (kS s base c p ix).regs.setRegOrZr dst (F bs) },
          p.upper⟩)
    (hb : base.base = .SP) :
    SpNeeded i ⟨cls, word⟩ p (fun s => kA s base c p ix) kb := by
  refine ⟨fun s σ hs hn hmap => ?_, fun s ha hk => ha (((hK s _).mp hk).1 hb)⟩
  have hrel0 := Branch.rel_kb s _ σ hs.rel
  have hi0 : Inv { σ with krakenBranched := false } := hs.inv.of_fixed rfl
  obtain ⟨bs, hbs⟩ := loadBytes_of_mapped hmap
  have hl : ({ σ with krakenBranched := false } : St).mem.loadBytes
      (nAcc ix (baseVal { σ with krakenBranched := false } (regField base).toNat) off) kb = some bs := by
    rw [nAcc_eq s _ _ hrel0 base c p off hoff ix, hrel0.mem]; exact hbs
  have h1 := nld_all _ hi0 base (by rw [hrel0.sp]; rfl) (fun r => by rw [hrel0.gpr r]; rfl)
    (fun _ => .inr (not_checked_kb hn)) ix tc off kb hk dst ext bs (F bs) hl hrel0.memLowσ
    (fun σ' => hext σ' bs)
  rw [← hcls _ hi0] at h1
  refine Outcome.All_mono _ (fun _ _ => trivial) (fun _ h => h) (arm_all ⟨cls, word⟩ σ _ _ hmatch ?_ rfl h1)
  cases ix with
  | none => simp only [nFin]; unfold MovWide.wr; split <;> rfl
  | some ix => simp only [nFin]; unfold wbSt MovWide.wr AddImm.St.setX'; split <;> split <;> rfl

theorem nst_needed [Kraken.Labels] {w : RegWidth} (i : Instr) (src : RegOrZr w) (base : RegOrSp .W64)
    (c : ConstExpr) (ix : Option Index) (p : Std.Rco Int64) (cls : Cls) (word : BitVec 32)
    (off : BitVec 64) (tc : Bool) (kb : Nat) (hk : kb = 1 ∨ kb = 2 ∨ kb = 4 ∨ kb = 8)
    (V : MachineData → BitVec (8 * kb))
    (hmatch : cls.encodings.any (·.matches word) = true)
    (hcls : ∀ σ, Inv σ → (Cls.run cls ⟨32, word⟩).run σ =
      nRun .MemOp_STORE tc (regField base).toNat (zrField src).toNat ix off
        (fun a => stTail ((8 * kb : Nat) : Int) (zrField src).toNat a) σ)
    (_hV : ∀ s pc σ, Rel ⟨s, pc⟩ σ → xval σ (zrField src).toNat (8 * kb) = V s)
    (hoff : off = BitVec.ofInt 64 (c.interp! p).toInt)
    (hK : ∀ s post, (KrakenASL.Kraken.run i s p).All post ↔
      StackFine s base ∧ (∃ bs, Mem.loadBytes s.dmem (kA s base c p ix) kb = some bs) ∧
        post ⟨{ kS s base c p ix with
          dmem := Mem.storeInt s.dmem (kA s base c p ix) kb (V s).toInt }, p.upper⟩)
    (hb : base.base = .SP) :
    SpNeeded i ⟨cls, word⟩ p (fun s => kA s base c p ix) kb := by
  refine ⟨fun s σ hs hn hmap => ?_, fun s ha hk => ha (((hK s _).mp hk).1 hb)⟩
  have hrel0 := Branch.rel_kb s _ σ hs.rel
  have hi0 : Inv { σ with krakenBranched := false } := hs.inv.of_fixed rfl
  have hm : Asl.Mem.mapped ({ σ with krakenBranched := false } : St).mem
      (nAcc ix (baseVal { σ with krakenBranched := false } (regField base).toNat) off) kb = true := by
    rw [nAcc_eq s _ _ hrel0 base c p off hoff ix, hrel0.mem]; exact hmap
  have h1 := nst_all _ hi0 base (by rw [hrel0.sp]; rfl) (fun r => by rw [hrel0.gpr r]; rfl)
    (fun _ => .inr (not_checked_kb hn)) ix tc off kb hk src hm hrel0.memLowσ
  rw [← hcls _ hi0] at h1
  refine Outcome.All_mono _ (fun _ _ => trivial) (fun _ h => h) (arm_all ⟨cls, word⟩ σ _ _ hmatch ?_ rfl h1)
  cases ix with
  | none => rfl
  | some ix => simp only [nFin]; unfold wbSt AddImm.St.setX'; split <;> rfl

/-! ## Each class's run -/

theorem ldrb_u_eq (σ : St) (h : Inv σ) (imm12 : BitVec 12) (rn rt : BitVec 5) :
    (Cls.run .instr_ldrb_imm_iclass_unsigned_offset ⟨32, ldStUoffWord 0 1 imm12 rn rt⟩).run σ =
      nRun .MemOp_LOAD ((rn.toNat : Int) != 31) rn.toNat rt.toNat none (BitVec.ofNat 64 (imm12.toNat * 1))
        (fun a => ldTail 8 32 «ZeroExtend-1» rt.toNat a) σ := by
  obtain ⟨f1, f2, f3, f4, f5, f6⟩ := LdrStr.fld 0 1 imm12 rn rt
  have hel := h.el0
  simp only [Cls.run]
  unfold instr_ldrb_imm_iclass_unsigned_offset
  simp only [Int.reduceSub, Int.reduceAdd]
  rw [slice_word _ _ _ (by decide), slice_word _ _ _ (by decide), slice_word _ _ _ (by decide), slice_word _ _ _ (by decide), slice_word _ _ _ (by decide), slice_word _ _ _ (by decide)]
  simp only [Int.reduceToNat, f1, f2, f3, f4, f5, f6, pure_bind, LdUr.hu]
  simp only [Bool.false_and, Bool.false_or, Bool.false_eq_true, ite_false, Bool.not_false, ite_true]
  simp only [bind_run, ZE_run' σ 64 12 ⟨12, imm12⟩ rfl (by decide) (by decide), Int.reduceToNat,
    lsl_run σ imm12 0 (by decide), Outcome.ok_bind', getThe_run, hel,
    show (!(Bits.eq ⟨2, 0⟩ (Bits.lit 2 0))) = false from rfl, Nat.reducePow]
  unfold nRun
  congr 1; funext q
  simp only [LdUr.hbeq, decide_eq_true_eq, withBase, nBody, bind_pure_unit]
  all_goals (try delta wbk)
  all_goals (split <;> rfl)

theorem ldrb_pre_eq (σ : St) (h : Inv σ) (imm9 : BitVec 9) (rn rt : BitVec 5) (hne : NoOverlap rn.toNat rt.toNat) :
    (Cls.run .instr_ldrb_imm_iclass_pre_index ⟨32, ldStIdxWord 0 1 imm9 1 rn rt⟩).run σ =
      nRun .MemOp_LOAD true rn.toNat rt.toNat (some .Pre) (imm9.signExtend 64)
        (fun a => ldTail 8 32 «ZeroExtend-1» rt.toNat a) σ := by
  obtain ⟨f1, f2, f3, f4, f5, f6⟩ := LdrStrIdx.fld 0 1 imm9 1 rn rt
  have hel := h.el0
  simp only [Cls.run]
  unfold instr_ldrb_imm_iclass_pre_index
  simp only [Int.reduceSub, Int.reduceAdd]
  rw [slice_word _ _ _ (by decide), slice_word _ _ _ (by decide), slice_word _ _ _ (by decide), slice_word _ _ _ (by decide), slice_word _ _ _ (by decide), slice_word _ _ _ (by decide)]
  simp only [Int.reduceToNat, f1, f2, f3, f4, f5, f6, pure_bind, LdUr.hu]
  have hcu := cu_false _ _ hne
  simp only [Bool.false_eq_true, ite_false, Bool.not_false, ite_true,
    Bool.true_and, Bool.true_or, hcu]
  simp only [bind_run, LdUr.se9, Outcome.ok_bind', getThe_run, hel,
    show (!(Bits.eq ⟨2, 0⟩ (Bits.lit 2 0))) = false from rfl]
  unfold nRun
  congr 1; funext q
  simp only [LdUr.hbeq, decide_eq_true_eq, withBase, nBody, ldTail, wbk, bind_assoc]
  all_goals (try delta wbk)
  all_goals (split <;> rfl)

theorem ldrb_post_eq (σ : St) (h : Inv σ) (imm9 : BitVec 9) (rn rt : BitVec 5) (hne : NoOverlap rn.toNat rt.toNat) :
    (Cls.run .instr_ldrb_imm_iclass_post_index ⟨32, ldStIdxWord 0 1 imm9 0 rn rt⟩).run σ =
      nRun .MemOp_LOAD true rn.toNat rt.toNat (some .Post) (imm9.signExtend 64)
        (fun a => ldTail 8 32 «ZeroExtend-1» rt.toNat a) σ := by
  obtain ⟨f1, f2, f3, f4, f5, f6⟩ := LdrStrIdx.fld 0 1 imm9 0 rn rt
  have hel := h.el0
  simp only [Cls.run]
  unfold instr_ldrb_imm_iclass_post_index
  simp only [Int.reduceSub, Int.reduceAdd]
  rw [slice_word _ _ _ (by decide), slice_word _ _ _ (by decide), slice_word _ _ _ (by decide), slice_word _ _ _ (by decide), slice_word _ _ _ (by decide), slice_word _ _ _ (by decide)]
  simp only [Int.reduceToNat, f1, f2, f3, f4, f5, f6, pure_bind, LdUr.hu]
  have hcu := cu_false _ _ hne
  simp only [Bool.false_eq_true, ite_false, ite_true,
    Bool.true_and, Bool.true_or, Bool.not_true, hcu]
  simp only [bind_run, LdUr.se9, Outcome.ok_bind', getThe_run, hel,
    show (!(Bits.eq ⟨2, 0⟩ (Bits.lit 2 0))) = false from rfl]
  unfold nRun
  congr 1; funext q
  simp only [LdUr.hbeq, decide_eq_true_eq, withBase, nBody, ldTail, wbk, bind_assoc]
  all_goals (try delta wbk)
  all_goals (split <;> rfl)

theorem strb_u_eq (σ : St) (h : Inv σ) (imm12 : BitVec 12) (rn rt : BitVec 5) :
    (Cls.run .instr_strb_imm_iclass_unsigned_offset ⟨32, ldStUoffWord 0 0 imm12 rn rt⟩).run σ =
      nRun .MemOp_STORE ((rn.toNat : Int) != 31) rn.toNat rt.toNat none (BitVec.ofNat 64 (imm12.toNat * 1))
        (fun a => stTail 8 rt.toNat a) σ := by
  obtain ⟨f1, f2, f3, f4, f5, f6⟩ := LdrStr.fld 0 0 imm12 rn rt
  have hel := h.el0
  simp only [Cls.run]
  unfold instr_strb_imm_iclass_unsigned_offset
  simp only [Int.reduceSub, Int.reduceAdd]
  rw [slice_word _ _ _ (by decide), slice_word _ _ _ (by decide), slice_word _ _ _ (by decide), slice_word _ _ _ (by decide), slice_word _ _ _ (by decide), slice_word _ _ _ (by decide)]
  simp only [Int.reduceToNat, f1, f2, f3, f4, f5, f6, pure_bind, LdUr.hu]
  simp only [Bool.false_and, Bool.false_or, Bool.false_eq_true, ite_false, Bool.not_false, ite_true]
  simp only [bind_run, ZE_run' σ 64 12 ⟨12, imm12⟩ rfl (by decide) (by decide), Int.reduceToNat,
    lsl_run σ imm12 0 (by decide), Outcome.ok_bind', getThe_run, hel,
    show (!(Bits.eq ⟨2, 0⟩ (Bits.lit 2 0))) = false from rfl, Nat.reducePow]
  unfold nRun
  congr 1; funext q
  simp only [LdUr.hbeq, decide_eq_true_eq, withBase, nBody, bind_pure_unit]
  all_goals (try delta wbk)
  all_goals (split <;> rfl)

theorem strb_pre_eq (σ : St) (h : Inv σ) (imm9 : BitVec 9) (rn rt : BitVec 5) (hne : NoOverlap rn.toNat rt.toNat) :
    (Cls.run .instr_strb_imm_iclass_pre_index ⟨32, ldStIdxWord 0 0 imm9 1 rn rt⟩).run σ =
      nRun .MemOp_STORE true rn.toNat rt.toNat (some .Pre) (imm9.signExtend 64)
        (fun a => stTail 8 rt.toNat a) σ := by
  obtain ⟨f1, f2, f3, f4, f5, f6⟩ := LdrStrIdx.fld 0 0 imm9 1 rn rt
  have hel := h.el0
  simp only [Cls.run]
  unfold instr_strb_imm_iclass_pre_index
  simp only [Int.reduceSub, Int.reduceAdd]
  rw [slice_word _ _ _ (by decide), slice_word _ _ _ (by decide), slice_word _ _ _ (by decide), slice_word _ _ _ (by decide), slice_word _ _ _ (by decide), slice_word _ _ _ (by decide)]
  simp only [Int.reduceToNat, f1, f2, f3, f4, f5, f6, pure_bind, LdUr.hu]
  have hcu := cu_false _ _ hne
  simp only [Bool.false_eq_true, ite_false, Bool.not_false, ite_true,
    Bool.true_and, Bool.true_or, hcu]
  simp only [bind_run, LdUr.se9, Outcome.ok_bind', getThe_run, hel,
    show (!(Bits.eq ⟨2, 0⟩ (Bits.lit 2 0))) = false from rfl]
  unfold nRun
  congr 1; funext q
  simp only [LdUr.hbeq, decide_eq_true_eq, withBase, nBody, stTail, wbk, bind_assoc]
  all_goals (try delta wbk)
  all_goals (split <;> rfl)

theorem strb_post_eq (σ : St) (h : Inv σ) (imm9 : BitVec 9) (rn rt : BitVec 5) (hne : NoOverlap rn.toNat rt.toNat) :
    (Cls.run .instr_strb_imm_iclass_post_index ⟨32, ldStIdxWord 0 0 imm9 0 rn rt⟩).run σ =
      nRun .MemOp_STORE true rn.toNat rt.toNat (some .Post) (imm9.signExtend 64)
        (fun a => stTail 8 rt.toNat a) σ := by
  obtain ⟨f1, f2, f3, f4, f5, f6⟩ := LdrStrIdx.fld 0 0 imm9 0 rn rt
  have hel := h.el0
  simp only [Cls.run]
  unfold instr_strb_imm_iclass_post_index
  simp only [Int.reduceSub, Int.reduceAdd]
  rw [slice_word _ _ _ (by decide), slice_word _ _ _ (by decide), slice_word _ _ _ (by decide), slice_word _ _ _ (by decide), slice_word _ _ _ (by decide), slice_word _ _ _ (by decide)]
  simp only [Int.reduceToNat, f1, f2, f3, f4, f5, f6, pure_bind, LdUr.hu]
  have hcu := cu_false _ _ hne
  simp only [Bool.false_eq_true, ite_false, ite_true,
    Bool.true_and, Bool.true_or, Bool.not_true, hcu]
  simp only [bind_run, LdUr.se9, Outcome.ok_bind', getThe_run, hel,
    show (!(Bits.eq ⟨2, 0⟩ (Bits.lit 2 0))) = false from rfl]
  unfold nRun
  congr 1; funext q
  simp only [LdUr.hbeq, decide_eq_true_eq, withBase, nBody, stTail, wbk, bind_assoc]
  all_goals (try delta wbk)
  all_goals (split <;> rfl)

theorem ldrh_u_eq (σ : St) (h : Inv σ) (imm12 : BitVec 12) (rn rt : BitVec 5) :
    (Cls.run .instr_ldrh_imm_iclass_unsigned_offset ⟨32, ldStUoffWord 1 1 imm12 rn rt⟩).run σ =
      nRun .MemOp_LOAD ((rn.toNat : Int) != 31) rn.toNat rt.toNat none (BitVec.ofNat 64 (imm12.toNat * 2))
        (fun a => ldTail 16 32 «ZeroExtend-1» rt.toNat a) σ := by
  obtain ⟨f1, f2, f3, f4, f5, f6⟩ := LdrStr.fld 1 1 imm12 rn rt
  have hel := h.el0
  simp only [Cls.run]
  unfold instr_ldrh_imm_iclass_unsigned_offset
  simp only [Int.reduceSub, Int.reduceAdd]
  rw [slice_word _ _ _ (by decide), slice_word _ _ _ (by decide), slice_word _ _ _ (by decide), slice_word _ _ _ (by decide), slice_word _ _ _ (by decide), slice_word _ _ _ (by decide)]
  simp only [Int.reduceToNat, f1, f2, f3, f4, f5, f6, pure_bind, LdUr.hu]
  simp only [Bool.false_and, Bool.false_or, Bool.false_eq_true, ite_false, Bool.not_false, ite_true]
  simp only [bind_run, ZE_run' σ 64 12 ⟨12, imm12⟩ rfl (by decide) (by decide), Int.reduceToNat,
    lsl_run σ imm12 1 (by decide), Outcome.ok_bind', getThe_run, hel,
    show (!(Bits.eq ⟨2, 0⟩ (Bits.lit 2 0))) = false from rfl, Nat.reducePow]
  unfold nRun
  congr 1; funext q
  simp only [LdUr.hbeq, decide_eq_true_eq, withBase, nBody, bind_pure_unit]
  all_goals (try delta wbk)
  all_goals (split <;> rfl)

theorem ldrh_pre_eq (σ : St) (h : Inv σ) (imm9 : BitVec 9) (rn rt : BitVec 5) (hne : NoOverlap rn.toNat rt.toNat) :
    (Cls.run .instr_ldrh_imm_iclass_pre_index ⟨32, ldStIdxWord 1 1 imm9 1 rn rt⟩).run σ =
      nRun .MemOp_LOAD true rn.toNat rt.toNat (some .Pre) (imm9.signExtend 64)
        (fun a => ldTail 16 32 «ZeroExtend-1» rt.toNat a) σ := by
  obtain ⟨f1, f2, f3, f4, f5, f6⟩ := LdrStrIdx.fld 1 1 imm9 1 rn rt
  have hel := h.el0
  simp only [Cls.run]
  unfold instr_ldrh_imm_iclass_pre_index
  simp only [Int.reduceSub, Int.reduceAdd]
  rw [slice_word _ _ _ (by decide), slice_word _ _ _ (by decide), slice_word _ _ _ (by decide), slice_word _ _ _ (by decide), slice_word _ _ _ (by decide), slice_word _ _ _ (by decide)]
  simp only [Int.reduceToNat, f1, f2, f3, f4, f5, f6, pure_bind, LdUr.hu]
  have hcu := cu_false _ _ hne
  simp only [Bool.false_eq_true, ite_false, Bool.not_false, ite_true,
    Bool.true_and, Bool.true_or, hcu]
  simp only [bind_run, LdUr.se9, Outcome.ok_bind', getThe_run, hel,
    show (!(Bits.eq ⟨2, 0⟩ (Bits.lit 2 0))) = false from rfl]
  unfold nRun
  congr 1; funext q
  simp only [LdUr.hbeq, decide_eq_true_eq, withBase, nBody, ldTail, wbk, bind_assoc]
  all_goals (try delta wbk)
  all_goals (split <;> rfl)

theorem ldrh_post_eq (σ : St) (h : Inv σ) (imm9 : BitVec 9) (rn rt : BitVec 5) (hne : NoOverlap rn.toNat rt.toNat) :
    (Cls.run .instr_ldrh_imm_iclass_post_index ⟨32, ldStIdxWord 1 1 imm9 0 rn rt⟩).run σ =
      nRun .MemOp_LOAD true rn.toNat rt.toNat (some .Post) (imm9.signExtend 64)
        (fun a => ldTail 16 32 «ZeroExtend-1» rt.toNat a) σ := by
  obtain ⟨f1, f2, f3, f4, f5, f6⟩ := LdrStrIdx.fld 1 1 imm9 0 rn rt
  have hel := h.el0
  simp only [Cls.run]
  unfold instr_ldrh_imm_iclass_post_index
  simp only [Int.reduceSub, Int.reduceAdd]
  rw [slice_word _ _ _ (by decide), slice_word _ _ _ (by decide), slice_word _ _ _ (by decide), slice_word _ _ _ (by decide), slice_word _ _ _ (by decide), slice_word _ _ _ (by decide)]
  simp only [Int.reduceToNat, f1, f2, f3, f4, f5, f6, pure_bind, LdUr.hu]
  have hcu := cu_false _ _ hne
  simp only [Bool.false_eq_true, ite_false, ite_true,
    Bool.true_and, Bool.true_or, Bool.not_true, hcu]
  simp only [bind_run, LdUr.se9, Outcome.ok_bind', getThe_run, hel,
    show (!(Bits.eq ⟨2, 0⟩ (Bits.lit 2 0))) = false from rfl]
  unfold nRun
  congr 1; funext q
  simp only [LdUr.hbeq, decide_eq_true_eq, withBase, nBody, ldTail, wbk, bind_assoc]
  all_goals (try delta wbk)
  all_goals (split <;> rfl)

theorem strh_u_eq (σ : St) (h : Inv σ) (imm12 : BitVec 12) (rn rt : BitVec 5) :
    (Cls.run .instr_strh_imm_iclass_unsigned_offset ⟨32, ldStUoffWord 1 0 imm12 rn rt⟩).run σ =
      nRun .MemOp_STORE ((rn.toNat : Int) != 31) rn.toNat rt.toNat none (BitVec.ofNat 64 (imm12.toNat * 2))
        (fun a => stTail 16 rt.toNat a) σ := by
  obtain ⟨f1, f2, f3, f4, f5, f6⟩ := LdrStr.fld 1 0 imm12 rn rt
  have hel := h.el0
  simp only [Cls.run]
  unfold instr_strh_imm_iclass_unsigned_offset
  simp only [Int.reduceSub, Int.reduceAdd]
  rw [slice_word _ _ _ (by decide), slice_word _ _ _ (by decide), slice_word _ _ _ (by decide), slice_word _ _ _ (by decide), slice_word _ _ _ (by decide), slice_word _ _ _ (by decide)]
  simp only [Int.reduceToNat, f1, f2, f3, f4, f5, f6, pure_bind, LdUr.hu]
  simp only [Bool.false_and, Bool.false_or, Bool.false_eq_true, ite_false, Bool.not_false, ite_true]
  simp only [bind_run, ZE_run' σ 64 12 ⟨12, imm12⟩ rfl (by decide) (by decide), Int.reduceToNat,
    lsl_run σ imm12 1 (by decide), Outcome.ok_bind', getThe_run, hel,
    show (!(Bits.eq ⟨2, 0⟩ (Bits.lit 2 0))) = false from rfl, Nat.reducePow]
  unfold nRun
  congr 1; funext q
  simp only [LdUr.hbeq, decide_eq_true_eq, withBase, nBody, bind_pure_unit]
  all_goals (try delta wbk)
  all_goals (split <;> rfl)

theorem strh_pre_eq (σ : St) (h : Inv σ) (imm9 : BitVec 9) (rn rt : BitVec 5) (hne : NoOverlap rn.toNat rt.toNat) :
    (Cls.run .instr_strh_imm_iclass_pre_index ⟨32, ldStIdxWord 1 0 imm9 1 rn rt⟩).run σ =
      nRun .MemOp_STORE true rn.toNat rt.toNat (some .Pre) (imm9.signExtend 64)
        (fun a => stTail 16 rt.toNat a) σ := by
  obtain ⟨f1, f2, f3, f4, f5, f6⟩ := LdrStrIdx.fld 1 0 imm9 1 rn rt
  have hel := h.el0
  simp only [Cls.run]
  unfold instr_strh_imm_iclass_pre_index
  simp only [Int.reduceSub, Int.reduceAdd]
  rw [slice_word _ _ _ (by decide), slice_word _ _ _ (by decide), slice_word _ _ _ (by decide), slice_word _ _ _ (by decide), slice_word _ _ _ (by decide), slice_word _ _ _ (by decide)]
  simp only [Int.reduceToNat, f1, f2, f3, f4, f5, f6, pure_bind, LdUr.hu]
  have hcu := cu_false _ _ hne
  simp only [Bool.false_eq_true, ite_false, Bool.not_false, ite_true,
    Bool.true_and, Bool.true_or, hcu]
  simp only [bind_run, LdUr.se9, Outcome.ok_bind', getThe_run, hel,
    show (!(Bits.eq ⟨2, 0⟩ (Bits.lit 2 0))) = false from rfl]
  unfold nRun
  congr 1; funext q
  simp only [LdUr.hbeq, decide_eq_true_eq, withBase, nBody, stTail, wbk, bind_assoc]
  all_goals (try delta wbk)
  all_goals (split <;> rfl)

theorem strh_post_eq (σ : St) (h : Inv σ) (imm9 : BitVec 9) (rn rt : BitVec 5) (hne : NoOverlap rn.toNat rt.toNat) :
    (Cls.run .instr_strh_imm_iclass_post_index ⟨32, ldStIdxWord 1 0 imm9 0 rn rt⟩).run σ =
      nRun .MemOp_STORE true rn.toNat rt.toNat (some .Post) (imm9.signExtend 64)
        (fun a => stTail 16 rt.toNat a) σ := by
  obtain ⟨f1, f2, f3, f4, f5, f6⟩ := LdrStrIdx.fld 1 0 imm9 0 rn rt
  have hel := h.el0
  simp only [Cls.run]
  unfold instr_strh_imm_iclass_post_index
  simp only [Int.reduceSub, Int.reduceAdd]
  rw [slice_word _ _ _ (by decide), slice_word _ _ _ (by decide), slice_word _ _ _ (by decide), slice_word _ _ _ (by decide), slice_word _ _ _ (by decide), slice_word _ _ _ (by decide)]
  simp only [Int.reduceToNat, f1, f2, f3, f4, f5, f6, pure_bind, LdUr.hu]
  have hcu := cu_false _ _ hne
  simp only [Bool.false_eq_true, ite_false, ite_true,
    Bool.true_and, Bool.true_or, Bool.not_true, hcu]
  simp only [bind_run, LdUr.se9, Outcome.ok_bind', getThe_run, hel,
    show (!(Bits.eq ⟨2, 0⟩ (Bits.lit 2 0))) = false from rfl]
  unfold nRun
  congr 1; funext q
  simp only [LdUr.hbeq, decide_eq_true_eq, withBase, nBody, stTail, wbk, bind_assoc]
  all_goals (try delta wbk)
  all_goals (split <;> rfl)

theorem ldrsb_u_eq (σ : St) (h : Inv σ) (w : RegWidth) (imm12 : BitVec 12) (rn rt : BitVec 5) :
    (Cls.run .instr_ldrsb_imm_iclass_unsigned_offset ⟨32, ldStUoffWord 0 (sxOpc w) imm12 rn rt⟩).run σ =
      nRun .MemOp_LOAD ((rn.toNat : Int) != 31) rn.toNat rt.toNat none (BitVec.ofNat 64 (imm12.toNat * 1))
        (fun a => ldTail 8 (w.bits : Int) «SignExtend-1» rt.toNat a) σ := by
  obtain ⟨f1, f2, f3, f4, f5, f6⟩ := LdrStr.fld 0 (sxOpc w) imm12 rn rt
  have hel := h.el0
  simp only [Cls.run]
  unfold instr_ldrsb_imm_iclass_unsigned_offset
  simp only [Int.reduceSub, Int.reduceAdd]
  rw [slice_word _ _ _ (by decide), slice_word _ _ _ (by decide), slice_word _ _ _ (by decide), slice_word _ _ _ (by decide), slice_word _ _ _ (by decide), slice_word _ _ _ (by decide)]
  simp only [Int.reduceToNat, f1, f2, f3, f4, f5, f6, pure_bind, LdUr.hu, LdUr.slice_opc]
  simp only [Bool.false_and, Bool.false_or, Bool.false_eq_true, ite_false, Bool.not_false, ite_true]
  cases w <;>
  · simp only [sxOpc, show ((⟨1, (2 : BitVec 2).setWidth 1⟩ : Bits).UInt) = 0 from rfl,
      show ((⟨1, (3 : BitVec 2).setWidth 1⟩ : Bits).UInt) = 1 from rfl,
      show (shr 64 0 : M Int) = pure 64 by rfl, show (shr 64 1 : M Int) = pure 32 by rfl, pure_bind]
    simp only [bind_run, ZE_run' σ 64 12 ⟨12, imm12⟩ rfl (by decide) (by decide), Int.reduceToNat,
      lsl_run σ imm12 0 (by decide), Outcome.ok_bind', getThe_run, hel,
      show (!(Bits.eq ⟨2, 0⟩ (Bits.lit 2 0))) = false from rfl, Nat.reducePow]
    unfold nRun
    congr 1; funext q
    simp only [LdUr.hbeq, decide_eq_true_eq, withBase, nBody, bind_pure_unit]
    all_goals (try delta wbk)
    all_goals (split <;> rfl)

theorem ldrsb_pre_eq (σ : St) (h : Inv σ) (w : RegWidth) (imm9 : BitVec 9) (rn rt : BitVec 5) (hne : NoOverlap rn.toNat rt.toNat) :
    (Cls.run .instr_ldrsb_imm_iclass_pre_index ⟨32, ldStIdxWord 0 (sxOpc w) imm9 1 rn rt⟩).run σ =
      nRun .MemOp_LOAD true rn.toNat rt.toNat (some .Pre) (imm9.signExtend 64)
        (fun a => ldTail 8 (w.bits : Int) «SignExtend-1» rt.toNat a) σ := by
  obtain ⟨f1, f2, f3, f4, f5, f6⟩ := LdrStrIdx.fld 0 (sxOpc w) imm9 1 rn rt
  have hel := h.el0
  simp only [Cls.run]
  unfold instr_ldrsb_imm_iclass_pre_index
  simp only [Int.reduceSub, Int.reduceAdd]
  rw [slice_word _ _ _ (by decide), slice_word _ _ _ (by decide), slice_word _ _ _ (by decide), slice_word _ _ _ (by decide), slice_word _ _ _ (by decide), slice_word _ _ _ (by decide)]
  simp only [Int.reduceToNat, f1, f2, f3, f4, f5, f6, pure_bind, LdUr.hu, LdUr.slice_opc]
  have hcu := cu_false _ _ hne
  simp only [Bool.false_eq_true, ite_false, Bool.not_false, ite_true,
    Bool.true_and, Bool.true_or, hcu]
  cases w <;>
  · simp only [sxOpc, show ((⟨1, (2 : BitVec 2).setWidth 1⟩ : Bits).UInt) = 0 from rfl,
      show ((⟨1, (3 : BitVec 2).setWidth 1⟩ : Bits).UInt) = 1 from rfl,
      show (shr 64 0 : M Int) = pure 64 by rfl, show (shr 64 1 : M Int) = pure 32 by rfl, pure_bind]
    simp only [bind_run, LdUr.se9, Outcome.ok_bind', getThe_run, hel,
      show (!(Bits.eq ⟨2, 0⟩ (Bits.lit 2 0))) = false from rfl]
    unfold nRun
    congr 1; funext q
    simp only [LdUr.hbeq, decide_eq_true_eq, withBase, nBody, ldTail, wbk, bind_assoc]
    all_goals (try delta wbk)
    all_goals (split <;> rfl)

theorem ldrsb_post_eq (σ : St) (h : Inv σ) (w : RegWidth) (imm9 : BitVec 9) (rn rt : BitVec 5) (hne : NoOverlap rn.toNat rt.toNat) :
    (Cls.run .instr_ldrsb_imm_iclass_post_index ⟨32, ldStIdxWord 0 (sxOpc w) imm9 0 rn rt⟩).run σ =
      nRun .MemOp_LOAD true rn.toNat rt.toNat (some .Post) (imm9.signExtend 64)
        (fun a => ldTail 8 (w.bits : Int) «SignExtend-1» rt.toNat a) σ := by
  obtain ⟨f1, f2, f3, f4, f5, f6⟩ := LdrStrIdx.fld 0 (sxOpc w) imm9 0 rn rt
  have hel := h.el0
  simp only [Cls.run]
  unfold instr_ldrsb_imm_iclass_post_index
  simp only [Int.reduceSub, Int.reduceAdd]
  rw [slice_word _ _ _ (by decide), slice_word _ _ _ (by decide), slice_word _ _ _ (by decide), slice_word _ _ _ (by decide), slice_word _ _ _ (by decide), slice_word _ _ _ (by decide)]
  simp only [Int.reduceToNat, f1, f2, f3, f4, f5, f6, pure_bind, LdUr.hu, LdUr.slice_opc]
  have hcu := cu_false _ _ hne
  simp only [Bool.false_eq_true, ite_false, ite_true,
    Bool.true_and, Bool.true_or, Bool.not_true, hcu]
  cases w <;>
  · simp only [sxOpc, show ((⟨1, (2 : BitVec 2).setWidth 1⟩ : Bits).UInt) = 0 from rfl,
      show ((⟨1, (3 : BitVec 2).setWidth 1⟩ : Bits).UInt) = 1 from rfl,
      show (shr 64 0 : M Int) = pure 64 by rfl, show (shr 64 1 : M Int) = pure 32 by rfl, pure_bind]
    simp only [bind_run, LdUr.se9, Outcome.ok_bind', getThe_run, hel,
      show (!(Bits.eq ⟨2, 0⟩ (Bits.lit 2 0))) = false from rfl]
    unfold nRun
    congr 1; funext q
    simp only [LdUr.hbeq, decide_eq_true_eq, withBase, nBody, ldTail, wbk, bind_assoc]
    all_goals (try delta wbk)
    all_goals (split <;> rfl)

theorem ldrsh_u_eq (σ : St) (h : Inv σ) (w : RegWidth) (imm12 : BitVec 12) (rn rt : BitVec 5) :
    (Cls.run .instr_ldrsh_imm_iclass_unsigned_offset ⟨32, ldStUoffWord 1 (sxOpc w) imm12 rn rt⟩).run σ =
      nRun .MemOp_LOAD ((rn.toNat : Int) != 31) rn.toNat rt.toNat none (BitVec.ofNat 64 (imm12.toNat * 2))
        (fun a => ldTail 16 (w.bits : Int) «SignExtend-1» rt.toNat a) σ := by
  obtain ⟨f1, f2, f3, f4, f5, f6⟩ := LdrStr.fld 1 (sxOpc w) imm12 rn rt
  have hel := h.el0
  simp only [Cls.run]
  unfold instr_ldrsh_imm_iclass_unsigned_offset
  simp only [Int.reduceSub, Int.reduceAdd]
  rw [slice_word _ _ _ (by decide), slice_word _ _ _ (by decide), slice_word _ _ _ (by decide), slice_word _ _ _ (by decide), slice_word _ _ _ (by decide), slice_word _ _ _ (by decide)]
  simp only [Int.reduceToNat, f1, f2, f3, f4, f5, f6, pure_bind, LdUr.hu, LdUr.slice_opc]
  simp only [Bool.false_and, Bool.false_or, Bool.false_eq_true, ite_false, Bool.not_false, ite_true]
  cases w <;>
  · simp only [sxOpc, show ((⟨1, (2 : BitVec 2).setWidth 1⟩ : Bits).UInt) = 0 from rfl,
      show ((⟨1, (3 : BitVec 2).setWidth 1⟩ : Bits).UInt) = 1 from rfl,
      show (shr 64 0 : M Int) = pure 64 by rfl, show (shr 64 1 : M Int) = pure 32 by rfl, pure_bind]
    simp only [bind_run, ZE_run' σ 64 12 ⟨12, imm12⟩ rfl (by decide) (by decide), Int.reduceToNat,
      lsl_run σ imm12 1 (by decide), Outcome.ok_bind', getThe_run, hel,
      show (!(Bits.eq ⟨2, 0⟩ (Bits.lit 2 0))) = false from rfl, Nat.reducePow]
    unfold nRun
    congr 1; funext q
    simp only [LdUr.hbeq, decide_eq_true_eq, withBase, nBody, bind_pure_unit]
    all_goals (try delta wbk)
    all_goals (split <;> rfl)

theorem ldrsh_pre_eq (σ : St) (h : Inv σ) (w : RegWidth) (imm9 : BitVec 9) (rn rt : BitVec 5) (hne : NoOverlap rn.toNat rt.toNat) :
    (Cls.run .instr_ldrsh_imm_iclass_pre_index ⟨32, ldStIdxWord 1 (sxOpc w) imm9 1 rn rt⟩).run σ =
      nRun .MemOp_LOAD true rn.toNat rt.toNat (some .Pre) (imm9.signExtend 64)
        (fun a => ldTail 16 (w.bits : Int) «SignExtend-1» rt.toNat a) σ := by
  obtain ⟨f1, f2, f3, f4, f5, f6⟩ := LdrStrIdx.fld 1 (sxOpc w) imm9 1 rn rt
  have hel := h.el0
  simp only [Cls.run]
  unfold instr_ldrsh_imm_iclass_pre_index
  simp only [Int.reduceSub, Int.reduceAdd]
  rw [slice_word _ _ _ (by decide), slice_word _ _ _ (by decide), slice_word _ _ _ (by decide), slice_word _ _ _ (by decide), slice_word _ _ _ (by decide), slice_word _ _ _ (by decide)]
  simp only [Int.reduceToNat, f1, f2, f3, f4, f5, f6, pure_bind, LdUr.hu, LdUr.slice_opc]
  have hcu := cu_false _ _ hne
  simp only [Bool.false_eq_true, ite_false, Bool.not_false, ite_true,
    Bool.true_and, Bool.true_or, hcu]
  cases w <;>
  · simp only [sxOpc, show ((⟨1, (2 : BitVec 2).setWidth 1⟩ : Bits).UInt) = 0 from rfl,
      show ((⟨1, (3 : BitVec 2).setWidth 1⟩ : Bits).UInt) = 1 from rfl,
      show (shr 64 0 : M Int) = pure 64 by rfl, show (shr 64 1 : M Int) = pure 32 by rfl, pure_bind]
    simp only [bind_run, LdUr.se9, Outcome.ok_bind', getThe_run, hel,
      show (!(Bits.eq ⟨2, 0⟩ (Bits.lit 2 0))) = false from rfl]
    unfold nRun
    congr 1; funext q
    simp only [LdUr.hbeq, decide_eq_true_eq, withBase, nBody, ldTail, wbk, bind_assoc]
    all_goals (try delta wbk)
    all_goals (split <;> rfl)

theorem ldrsh_post_eq (σ : St) (h : Inv σ) (w : RegWidth) (imm9 : BitVec 9) (rn rt : BitVec 5) (hne : NoOverlap rn.toNat rt.toNat) :
    (Cls.run .instr_ldrsh_imm_iclass_post_index ⟨32, ldStIdxWord 1 (sxOpc w) imm9 0 rn rt⟩).run σ =
      nRun .MemOp_LOAD true rn.toNat rt.toNat (some .Post) (imm9.signExtend 64)
        (fun a => ldTail 16 (w.bits : Int) «SignExtend-1» rt.toNat a) σ := by
  obtain ⟨f1, f2, f3, f4, f5, f6⟩ := LdrStrIdx.fld 1 (sxOpc w) imm9 0 rn rt
  have hel := h.el0
  simp only [Cls.run]
  unfold instr_ldrsh_imm_iclass_post_index
  simp only [Int.reduceSub, Int.reduceAdd]
  rw [slice_word _ _ _ (by decide), slice_word _ _ _ (by decide), slice_word _ _ _ (by decide), slice_word _ _ _ (by decide), slice_word _ _ _ (by decide), slice_word _ _ _ (by decide)]
  simp only [Int.reduceToNat, f1, f2, f3, f4, f5, f6, pure_bind, LdUr.hu, LdUr.slice_opc]
  have hcu := cu_false _ _ hne
  simp only [Bool.false_eq_true, ite_false, ite_true,
    Bool.true_and, Bool.true_or, Bool.not_true, hcu]
  cases w <;>
  · simp only [sxOpc, show ((⟨1, (2 : BitVec 2).setWidth 1⟩ : Bits).UInt) = 0 from rfl,
      show ((⟨1, (3 : BitVec 2).setWidth 1⟩ : Bits).UInt) = 1 from rfl,
      show (shr 64 0 : M Int) = pure 64 by rfl, show (shr 64 1 : M Int) = pure 32 by rfl, pure_bind]
    simp only [bind_run, LdUr.se9, Outcome.ok_bind', getThe_run, hel,
      show (!(Bits.eq ⟨2, 0⟩ (Bits.lit 2 0))) = false from rfl]
    unfold nRun
    congr 1; funext q
    simp only [LdUr.hbeq, decide_eq_true_eq, withBase, nBody, ldTail, wbk, bind_assoc]
    all_goals (try delta wbk)
    all_goals (split <;> rfl)

theorem ldrsw_u_eq (σ : St) (h : Inv σ) (imm12 : BitVec 12) (rn rt : BitVec 5) :
    (Cls.run .instr_ldrsw_imm_iclass_unsigned_offset ⟨32, ldStUoffWord 2 2 imm12 rn rt⟩).run σ =
      nRun .MemOp_LOAD ((rn.toNat : Int) != 31) rn.toNat rt.toNat none (BitVec.ofNat 64 (imm12.toNat * 4))
        (fun a => ldTail 32 64 «SignExtend-1» rt.toNat a) σ := by
  obtain ⟨f1, f2, f3, f4, f5, f6⟩ := LdrStr.fld 2 2 imm12 rn rt
  have hel := h.el0
  simp only [Cls.run]
  unfold instr_ldrsw_imm_iclass_unsigned_offset
  simp only [Int.reduceSub, Int.reduceAdd]
  rw [slice_word _ _ _ (by decide), slice_word _ _ _ (by decide), slice_word _ _ _ (by decide), slice_word _ _ _ (by decide), slice_word _ _ _ (by decide), slice_word _ _ _ (by decide)]
  simp only [Int.reduceToNat, f1, f2, f3, f4, f5, f6, pure_bind, LdUr.hu]
  simp only [Bool.false_and, Bool.false_or, Bool.false_eq_true, ite_false, Bool.not_false, ite_true]
  simp only [bind_run, ZE_run' σ 64 12 ⟨12, imm12⟩ rfl (by decide) (by decide), Int.reduceToNat,
    lsl_run σ imm12 2 (by decide), Outcome.ok_bind', getThe_run, hel,
    show (!(Bits.eq ⟨2, 0⟩ (Bits.lit 2 0))) = false from rfl, Nat.reducePow]
  unfold nRun
  congr 1; funext q
  simp only [LdUr.hbeq, decide_eq_true_eq, withBase, nBody, bind_pure_unit]
  all_goals (try delta wbk)
  all_goals (split <;> rfl)

theorem ldrsw_pre_eq (σ : St) (h : Inv σ) (imm9 : BitVec 9) (rn rt : BitVec 5) (hne : NoOverlap rn.toNat rt.toNat) :
    (Cls.run .instr_ldrsw_imm_iclass_pre_index ⟨32, ldStIdxWord 2 2 imm9 1 rn rt⟩).run σ =
      nRun .MemOp_LOAD true rn.toNat rt.toNat (some .Pre) (imm9.signExtend 64)
        (fun a => ldTail 32 64 «SignExtend-1» rt.toNat a) σ := by
  obtain ⟨f1, f2, f3, f4, f5, f6⟩ := LdrStrIdx.fld 2 2 imm9 1 rn rt
  have hel := h.el0
  simp only [Cls.run]
  unfold instr_ldrsw_imm_iclass_pre_index
  simp only [Int.reduceSub, Int.reduceAdd]
  rw [slice_word _ _ _ (by decide), slice_word _ _ _ (by decide), slice_word _ _ _ (by decide), slice_word _ _ _ (by decide), slice_word _ _ _ (by decide), slice_word _ _ _ (by decide)]
  simp only [Int.reduceToNat, f1, f2, f3, f4, f5, f6, pure_bind, LdUr.hu]
  have hcu := cu_false _ _ hne
  simp only [Bool.false_eq_true, ite_false, Bool.not_false, ite_true,
    Bool.true_and, Bool.true_or, hcu]
  simp only [bind_run, LdUr.se9, Outcome.ok_bind', getThe_run, hel,
    show (!(Bits.eq ⟨2, 0⟩ (Bits.lit 2 0))) = false from rfl]
  unfold nRun
  congr 1; funext q
  simp only [LdUr.hbeq, decide_eq_true_eq, withBase, nBody, ldTail, wbk, bind_assoc]
  all_goals (try delta wbk)
  all_goals (split <;> rfl)

theorem ldrsw_post_eq (σ : St) (h : Inv σ) (imm9 : BitVec 9) (rn rt : BitVec 5) (hne : NoOverlap rn.toNat rt.toNat) :
    (Cls.run .instr_ldrsw_imm_iclass_post_index ⟨32, ldStIdxWord 2 2 imm9 0 rn rt⟩).run σ =
      nRun .MemOp_LOAD true rn.toNat rt.toNat (some .Post) (imm9.signExtend 64)
        (fun a => ldTail 32 64 «SignExtend-1» rt.toNat a) σ := by
  obtain ⟨f1, f2, f3, f4, f5, f6⟩ := LdrStrIdx.fld 2 2 imm9 0 rn rt
  have hel := h.el0
  simp only [Cls.run]
  unfold instr_ldrsw_imm_iclass_post_index
  simp only [Int.reduceSub, Int.reduceAdd]
  rw [slice_word _ _ _ (by decide), slice_word _ _ _ (by decide), slice_word _ _ _ (by decide), slice_word _ _ _ (by decide), slice_word _ _ _ (by decide), slice_word _ _ _ (by decide)]
  simp only [Int.reduceToNat, f1, f2, f3, f4, f5, f6, pure_bind, LdUr.hu]
  have hcu := cu_false _ _ hne
  simp only [Bool.false_eq_true, ite_false, ite_true,
    Bool.true_and, Bool.true_or, Bool.not_true, hcu]
  simp only [bind_run, LdUr.se9, Outcome.ok_bind', getThe_run, hel,
    show (!(Bits.eq ⟨2, 0⟩ (Bits.lit 2 0))) = false from rfl]
  unfold nRun
  congr 1; funext q
  simp only [LdUr.hbeq, decide_eq_true_eq, withBase, nBody, ldTail, wbk, bind_assoc]
  all_goals (try delta wbk)
  all_goals (split <;> rfl)

/-! ## The excluded overlap: an allowed choice makes the spec raise Undefined Instruction -/

theorem ldrb_pre_undef (σ : St) (hf : σ.oracle_IsFeatureImplemented = witnessFeat)
    (hel : σ.PSTATE.EL = ⟨2, 0⟩) (hn : σ.PSTATE.nRW = ⟨1, 0⟩) (hpc : σ._PC.w = 64)
    (hcu : σ.oracle_ConstrainUnpredictable .Unpredictable_WBOVERLAPLD = .Constraint_UNDEF)
    (imm9 : BitVec 9) (rn rt : BitVec 5) (hov : rn.toNat = rt.toNat) (h31 : rn.toNat ≠ 31) :
    ((Cls.run .instr_ldrb_imm_iclass_pre_index ⟨32, ldStIdxWord 0 1 imm9 1 rn rt⟩).run σ).All
        (fun _ => False) (fun x => IsUndefined x.1) := by
  obtain ⟨f1, f2, f3, f4, f5, f6⟩ := LdrStrIdx.fld 0 1 imm9 1 rn rt
  simp only [Cls.run]
  unfold instr_ldrb_imm_iclass_pre_index
  simp only [Int.reduceSub, Int.reduceAdd]
  rw [slice_word _ _ _ (by decide), slice_word _ _ _ (by decide), slice_word _ _ _ (by decide), slice_word _ _ _ (by decide), slice_word _ _ _ (by decide), slice_word _ _ _ (by decide)]
  simp only [Int.reduceToNat, f1, f2, f3, f4, f5, f6, pure_bind, LdUr.hu]
  have hc : (((rn.toNat : Int) == (rt.toNat : Int)) && ((rn.toNat : Int) != 31)) = true := by
    simp [hov]; omega
  simp only [Bool.true_and, hc, ite_true]
  have hu' := endOfDecode_undef σ hf hel hn hpc
  simp (config := { decide := true }) only [bind_run, LdrStrIdx.SE9, Outcome.ok_bind', getThe_run,
    ConstrainUnpredictable, pure_run, hcu, Asl.assert, Bool.true_or, ite_true, ite_false]
  exact (Outcome.All_bind' _ _ _ _).mpr (Outcome.All_mono _ (fun _ h => h.elim) (fun _ h => h) hu')

theorem ldrb_post_undef (σ : St) (hf : σ.oracle_IsFeatureImplemented = witnessFeat)
    (hel : σ.PSTATE.EL = ⟨2, 0⟩) (hn : σ.PSTATE.nRW = ⟨1, 0⟩) (hpc : σ._PC.w = 64)
    (hcu : σ.oracle_ConstrainUnpredictable .Unpredictable_WBOVERLAPLD = .Constraint_UNDEF)
    (imm9 : BitVec 9) (rn rt : BitVec 5) (hov : rn.toNat = rt.toNat) (h31 : rn.toNat ≠ 31) :
    ((Cls.run .instr_ldrb_imm_iclass_post_index ⟨32, ldStIdxWord 0 1 imm9 0 rn rt⟩).run σ).All
        (fun _ => False) (fun x => IsUndefined x.1) := by
  obtain ⟨f1, f2, f3, f4, f5, f6⟩ := LdrStrIdx.fld 0 1 imm9 0 rn rt
  simp only [Cls.run]
  unfold instr_ldrb_imm_iclass_post_index
  simp only [Int.reduceSub, Int.reduceAdd]
  rw [slice_word _ _ _ (by decide), slice_word _ _ _ (by decide), slice_word _ _ _ (by decide), slice_word _ _ _ (by decide), slice_word _ _ _ (by decide), slice_word _ _ _ (by decide)]
  simp only [Int.reduceToNat, f1, f2, f3, f4, f5, f6, pure_bind, LdUr.hu]
  have hc : (((rn.toNat : Int) == (rt.toNat : Int)) && ((rn.toNat : Int) != 31)) = true := by
    simp [hov]; omega
  simp only [Bool.true_and, hc, ite_true]
  have hu' := endOfDecode_undef σ hf hel hn hpc
  simp (config := { decide := true }) only [bind_run, LdrStrIdx.SE9, Outcome.ok_bind', getThe_run,
    ConstrainUnpredictable, pure_run, hcu, Asl.assert, Bool.true_or, ite_true, ite_false]
  exact (Outcome.All_bind' _ _ _ _).mpr (Outcome.All_mono _ (fun _ h => h.elim) (fun _ h => h) hu')

theorem strb_pre_undef (σ : St) (hf : σ.oracle_IsFeatureImplemented = witnessFeat)
    (hel : σ.PSTATE.EL = ⟨2, 0⟩) (hn : σ.PSTATE.nRW = ⟨1, 0⟩) (hpc : σ._PC.w = 64)
    (hcu : σ.oracle_ConstrainUnpredictable .Unpredictable_WBOVERLAPST = .Constraint_UNDEF)
    (imm9 : BitVec 9) (rn rt : BitVec 5) (hov : rn.toNat = rt.toNat) (h31 : rn.toNat ≠ 31) :
    ((Cls.run .instr_strb_imm_iclass_pre_index ⟨32, ldStIdxWord 0 0 imm9 1 rn rt⟩).run σ).All
        (fun _ => False) (fun x => IsUndefined x.1) := by
  obtain ⟨f1, f2, f3, f4, f5, f6⟩ := LdrStrIdx.fld 0 0 imm9 1 rn rt
  simp only [Cls.run]
  unfold instr_strb_imm_iclass_pre_index
  simp only [Int.reduceSub, Int.reduceAdd]
  rw [slice_word _ _ _ (by decide), slice_word _ _ _ (by decide), slice_word _ _ _ (by decide), slice_word _ _ _ (by decide), slice_word _ _ _ (by decide), slice_word _ _ _ (by decide)]
  simp only [Int.reduceToNat, f1, f2, f3, f4, f5, f6, pure_bind, LdUr.hu]
  have hc : (((rn.toNat : Int) == (rt.toNat : Int)) && ((rn.toNat : Int) != 31)) = true := by
    simp [hov]; omega
  simp only [Bool.true_and, hc, ite_true]
  have hu' := endOfDecode_undef σ hf hel hn hpc
  simp (config := { decide := true }) only [bind_run, LdrStrIdx.SE9, Outcome.ok_bind', getThe_run,
    ConstrainUnpredictable, pure_run, hcu, Asl.assert, Bool.true_or, ite_true, ite_false]
  exact (Outcome.All_bind' _ _ _ _).mpr (Outcome.All_mono _ (fun _ h => h.elim) (fun _ h => h) hu')

theorem strb_post_undef (σ : St) (hf : σ.oracle_IsFeatureImplemented = witnessFeat)
    (hel : σ.PSTATE.EL = ⟨2, 0⟩) (hn : σ.PSTATE.nRW = ⟨1, 0⟩) (hpc : σ._PC.w = 64)
    (hcu : σ.oracle_ConstrainUnpredictable .Unpredictable_WBOVERLAPST = .Constraint_UNDEF)
    (imm9 : BitVec 9) (rn rt : BitVec 5) (hov : rn.toNat = rt.toNat) (h31 : rn.toNat ≠ 31) :
    ((Cls.run .instr_strb_imm_iclass_post_index ⟨32, ldStIdxWord 0 0 imm9 0 rn rt⟩).run σ).All
        (fun _ => False) (fun x => IsUndefined x.1) := by
  obtain ⟨f1, f2, f3, f4, f5, f6⟩ := LdrStrIdx.fld 0 0 imm9 0 rn rt
  simp only [Cls.run]
  unfold instr_strb_imm_iclass_post_index
  simp only [Int.reduceSub, Int.reduceAdd]
  rw [slice_word _ _ _ (by decide), slice_word _ _ _ (by decide), slice_word _ _ _ (by decide), slice_word _ _ _ (by decide), slice_word _ _ _ (by decide), slice_word _ _ _ (by decide)]
  simp only [Int.reduceToNat, f1, f2, f3, f4, f5, f6, pure_bind, LdUr.hu]
  have hc : (((rn.toNat : Int) == (rt.toNat : Int)) && ((rn.toNat : Int) != 31)) = true := by
    simp [hov]; omega
  simp only [Bool.true_and, hc, ite_true]
  have hu' := endOfDecode_undef σ hf hel hn hpc
  simp (config := { decide := true }) only [bind_run, LdrStrIdx.SE9, Outcome.ok_bind', getThe_run,
    ConstrainUnpredictable, pure_run, hcu, Asl.assert, Bool.true_or, ite_true, ite_false]
  exact (Outcome.All_bind' _ _ _ _).mpr (Outcome.All_mono _ (fun _ h => h.elim) (fun _ h => h) hu')

theorem ldrh_pre_undef (σ : St) (hf : σ.oracle_IsFeatureImplemented = witnessFeat)
    (hel : σ.PSTATE.EL = ⟨2, 0⟩) (hn : σ.PSTATE.nRW = ⟨1, 0⟩) (hpc : σ._PC.w = 64)
    (hcu : σ.oracle_ConstrainUnpredictable .Unpredictable_WBOVERLAPLD = .Constraint_UNDEF)
    (imm9 : BitVec 9) (rn rt : BitVec 5) (hov : rn.toNat = rt.toNat) (h31 : rn.toNat ≠ 31) :
    ((Cls.run .instr_ldrh_imm_iclass_pre_index ⟨32, ldStIdxWord 1 1 imm9 1 rn rt⟩).run σ).All
        (fun _ => False) (fun x => IsUndefined x.1) := by
  obtain ⟨f1, f2, f3, f4, f5, f6⟩ := LdrStrIdx.fld 1 1 imm9 1 rn rt
  simp only [Cls.run]
  unfold instr_ldrh_imm_iclass_pre_index
  simp only [Int.reduceSub, Int.reduceAdd]
  rw [slice_word _ _ _ (by decide), slice_word _ _ _ (by decide), slice_word _ _ _ (by decide), slice_word _ _ _ (by decide), slice_word _ _ _ (by decide), slice_word _ _ _ (by decide)]
  simp only [Int.reduceToNat, f1, f2, f3, f4, f5, f6, pure_bind, LdUr.hu]
  have hc : (((rn.toNat : Int) == (rt.toNat : Int)) && ((rn.toNat : Int) != 31)) = true := by
    simp [hov]; omega
  simp only [Bool.true_and, hc, ite_true]
  have hu' := endOfDecode_undef σ hf hel hn hpc
  simp (config := { decide := true }) only [bind_run, LdrStrIdx.SE9, Outcome.ok_bind', getThe_run,
    ConstrainUnpredictable, pure_run, hcu, Asl.assert, Bool.true_or, ite_true, ite_false]
  exact (Outcome.All_bind' _ _ _ _).mpr (Outcome.All_mono _ (fun _ h => h.elim) (fun _ h => h) hu')

theorem ldrh_post_undef (σ : St) (hf : σ.oracle_IsFeatureImplemented = witnessFeat)
    (hel : σ.PSTATE.EL = ⟨2, 0⟩) (hn : σ.PSTATE.nRW = ⟨1, 0⟩) (hpc : σ._PC.w = 64)
    (hcu : σ.oracle_ConstrainUnpredictable .Unpredictable_WBOVERLAPLD = .Constraint_UNDEF)
    (imm9 : BitVec 9) (rn rt : BitVec 5) (hov : rn.toNat = rt.toNat) (h31 : rn.toNat ≠ 31) :
    ((Cls.run .instr_ldrh_imm_iclass_post_index ⟨32, ldStIdxWord 1 1 imm9 0 rn rt⟩).run σ).All
        (fun _ => False) (fun x => IsUndefined x.1) := by
  obtain ⟨f1, f2, f3, f4, f5, f6⟩ := LdrStrIdx.fld 1 1 imm9 0 rn rt
  simp only [Cls.run]
  unfold instr_ldrh_imm_iclass_post_index
  simp only [Int.reduceSub, Int.reduceAdd]
  rw [slice_word _ _ _ (by decide), slice_word _ _ _ (by decide), slice_word _ _ _ (by decide), slice_word _ _ _ (by decide), slice_word _ _ _ (by decide), slice_word _ _ _ (by decide)]
  simp only [Int.reduceToNat, f1, f2, f3, f4, f5, f6, pure_bind, LdUr.hu]
  have hc : (((rn.toNat : Int) == (rt.toNat : Int)) && ((rn.toNat : Int) != 31)) = true := by
    simp [hov]; omega
  simp only [Bool.true_and, hc, ite_true]
  have hu' := endOfDecode_undef σ hf hel hn hpc
  simp (config := { decide := true }) only [bind_run, LdrStrIdx.SE9, Outcome.ok_bind', getThe_run,
    ConstrainUnpredictable, pure_run, hcu, Asl.assert, Bool.true_or, ite_true, ite_false]
  exact (Outcome.All_bind' _ _ _ _).mpr (Outcome.All_mono _ (fun _ h => h.elim) (fun _ h => h) hu')

theorem strh_pre_undef (σ : St) (hf : σ.oracle_IsFeatureImplemented = witnessFeat)
    (hel : σ.PSTATE.EL = ⟨2, 0⟩) (hn : σ.PSTATE.nRW = ⟨1, 0⟩) (hpc : σ._PC.w = 64)
    (hcu : σ.oracle_ConstrainUnpredictable .Unpredictable_WBOVERLAPST = .Constraint_UNDEF)
    (imm9 : BitVec 9) (rn rt : BitVec 5) (hov : rn.toNat = rt.toNat) (h31 : rn.toNat ≠ 31) :
    ((Cls.run .instr_strh_imm_iclass_pre_index ⟨32, ldStIdxWord 1 0 imm9 1 rn rt⟩).run σ).All
        (fun _ => False) (fun x => IsUndefined x.1) := by
  obtain ⟨f1, f2, f3, f4, f5, f6⟩ := LdrStrIdx.fld 1 0 imm9 1 rn rt
  simp only [Cls.run]
  unfold instr_strh_imm_iclass_pre_index
  simp only [Int.reduceSub, Int.reduceAdd]
  rw [slice_word _ _ _ (by decide), slice_word _ _ _ (by decide), slice_word _ _ _ (by decide), slice_word _ _ _ (by decide), slice_word _ _ _ (by decide), slice_word _ _ _ (by decide)]
  simp only [Int.reduceToNat, f1, f2, f3, f4, f5, f6, pure_bind, LdUr.hu]
  have hc : (((rn.toNat : Int) == (rt.toNat : Int)) && ((rn.toNat : Int) != 31)) = true := by
    simp [hov]; omega
  simp only [Bool.true_and, hc, ite_true]
  have hu' := endOfDecode_undef σ hf hel hn hpc
  simp (config := { decide := true }) only [bind_run, LdrStrIdx.SE9, Outcome.ok_bind', getThe_run,
    ConstrainUnpredictable, pure_run, hcu, Asl.assert, Bool.true_or, ite_true, ite_false]
  exact (Outcome.All_bind' _ _ _ _).mpr (Outcome.All_mono _ (fun _ h => h.elim) (fun _ h => h) hu')

theorem strh_post_undef (σ : St) (hf : σ.oracle_IsFeatureImplemented = witnessFeat)
    (hel : σ.PSTATE.EL = ⟨2, 0⟩) (hn : σ.PSTATE.nRW = ⟨1, 0⟩) (hpc : σ._PC.w = 64)
    (hcu : σ.oracle_ConstrainUnpredictable .Unpredictable_WBOVERLAPST = .Constraint_UNDEF)
    (imm9 : BitVec 9) (rn rt : BitVec 5) (hov : rn.toNat = rt.toNat) (h31 : rn.toNat ≠ 31) :
    ((Cls.run .instr_strh_imm_iclass_post_index ⟨32, ldStIdxWord 1 0 imm9 0 rn rt⟩).run σ).All
        (fun _ => False) (fun x => IsUndefined x.1) := by
  obtain ⟨f1, f2, f3, f4, f5, f6⟩ := LdrStrIdx.fld 1 0 imm9 0 rn rt
  simp only [Cls.run]
  unfold instr_strh_imm_iclass_post_index
  simp only [Int.reduceSub, Int.reduceAdd]
  rw [slice_word _ _ _ (by decide), slice_word _ _ _ (by decide), slice_word _ _ _ (by decide), slice_word _ _ _ (by decide), slice_word _ _ _ (by decide), slice_word _ _ _ (by decide)]
  simp only [Int.reduceToNat, f1, f2, f3, f4, f5, f6, pure_bind, LdUr.hu]
  have hc : (((rn.toNat : Int) == (rt.toNat : Int)) && ((rn.toNat : Int) != 31)) = true := by
    simp [hov]; omega
  simp only [Bool.true_and, hc, ite_true]
  have hu' := endOfDecode_undef σ hf hel hn hpc
  simp (config := { decide := true }) only [bind_run, LdrStrIdx.SE9, Outcome.ok_bind', getThe_run,
    ConstrainUnpredictable, pure_run, hcu, Asl.assert, Bool.true_or, ite_true, ite_false]
  exact (Outcome.All_bind' _ _ _ _).mpr (Outcome.All_mono _ (fun _ h => h.elim) (fun _ h => h) hu')

theorem ldrsb_pre_undef (σ : St) (hf : σ.oracle_IsFeatureImplemented = witnessFeat)
    (hel : σ.PSTATE.EL = ⟨2, 0⟩) (hn : σ.PSTATE.nRW = ⟨1, 0⟩) (hpc : σ._PC.w = 64)
    (hcu : σ.oracle_ConstrainUnpredictable .Unpredictable_WBOVERLAPLD = .Constraint_UNDEF)
    (w : RegWidth) (imm9 : BitVec 9) (rn rt : BitVec 5) (hov : rn.toNat = rt.toNat) (h31 : rn.toNat ≠ 31) :
    ((Cls.run .instr_ldrsb_imm_iclass_pre_index ⟨32, ldStIdxWord 0 (sxOpc w) imm9 1 rn rt⟩).run σ).All
        (fun _ => False) (fun x => IsUndefined x.1) := by
  obtain ⟨f1, f2, f3, f4, f5, f6⟩ := LdrStrIdx.fld 0 (sxOpc w) imm9 1 rn rt
  simp only [Cls.run]
  unfold instr_ldrsb_imm_iclass_pre_index
  simp only [Int.reduceSub, Int.reduceAdd]
  rw [slice_word _ _ _ (by decide), slice_word _ _ _ (by decide), slice_word _ _ _ (by decide), slice_word _ _ _ (by decide), slice_word _ _ _ (by decide), slice_word _ _ _ (by decide)]
  simp only [Int.reduceToNat, f1, f2, f3, f4, f5, f6, pure_bind, LdUr.hu, LdUr.slice_opc]
  have hc : (((rn.toNat : Int) == (rt.toNat : Int)) && ((rn.toNat : Int) != 31)) = true := by
    simp [hov]; omega
  simp only [Bool.true_and, hc, ite_true]
  have hu' := endOfDecode_undef σ hf hel hn hpc
  cases w <;>
  · simp only [sxOpc, show ((⟨1, (2 : BitVec 2).setWidth 1⟩ : Bits).UInt) = 0 from rfl,
      show ((⟨1, (3 : BitVec 2).setWidth 1⟩ : Bits).UInt) = 1 from rfl,
      show (shr 64 0 : M Int) = pure 64 by rfl, show (shr 64 1 : M Int) = pure 32 by rfl, pure_bind]
    simp (config := { decide := true }) only [bind_run, LdrStrIdx.SE9, Outcome.ok_bind', getThe_run,
      ConstrainUnpredictable, pure_run, hcu, Asl.assert, Bool.true_or, ite_true, ite_false]
    exact (Outcome.All_bind' _ _ _ _).mpr (Outcome.All_mono _ (fun _ h => h.elim) (fun _ h => h) hu')

theorem ldrsb_post_undef (σ : St) (hf : σ.oracle_IsFeatureImplemented = witnessFeat)
    (hel : σ.PSTATE.EL = ⟨2, 0⟩) (hn : σ.PSTATE.nRW = ⟨1, 0⟩) (hpc : σ._PC.w = 64)
    (hcu : σ.oracle_ConstrainUnpredictable .Unpredictable_WBOVERLAPLD = .Constraint_UNDEF)
    (w : RegWidth) (imm9 : BitVec 9) (rn rt : BitVec 5) (hov : rn.toNat = rt.toNat) (h31 : rn.toNat ≠ 31) :
    ((Cls.run .instr_ldrsb_imm_iclass_post_index ⟨32, ldStIdxWord 0 (sxOpc w) imm9 0 rn rt⟩).run σ).All
        (fun _ => False) (fun x => IsUndefined x.1) := by
  obtain ⟨f1, f2, f3, f4, f5, f6⟩ := LdrStrIdx.fld 0 (sxOpc w) imm9 0 rn rt
  simp only [Cls.run]
  unfold instr_ldrsb_imm_iclass_post_index
  simp only [Int.reduceSub, Int.reduceAdd]
  rw [slice_word _ _ _ (by decide), slice_word _ _ _ (by decide), slice_word _ _ _ (by decide), slice_word _ _ _ (by decide), slice_word _ _ _ (by decide), slice_word _ _ _ (by decide)]
  simp only [Int.reduceToNat, f1, f2, f3, f4, f5, f6, pure_bind, LdUr.hu, LdUr.slice_opc]
  have hc : (((rn.toNat : Int) == (rt.toNat : Int)) && ((rn.toNat : Int) != 31)) = true := by
    simp [hov]; omega
  simp only [Bool.true_and, hc, ite_true]
  have hu' := endOfDecode_undef σ hf hel hn hpc
  cases w <;>
  · simp only [sxOpc, show ((⟨1, (2 : BitVec 2).setWidth 1⟩ : Bits).UInt) = 0 from rfl,
      show ((⟨1, (3 : BitVec 2).setWidth 1⟩ : Bits).UInt) = 1 from rfl,
      show (shr 64 0 : M Int) = pure 64 by rfl, show (shr 64 1 : M Int) = pure 32 by rfl, pure_bind]
    simp (config := { decide := true }) only [bind_run, LdrStrIdx.SE9, Outcome.ok_bind', getThe_run,
      ConstrainUnpredictable, pure_run, hcu, Asl.assert, Bool.true_or, ite_true, ite_false]
    exact (Outcome.All_bind' _ _ _ _).mpr (Outcome.All_mono _ (fun _ h => h.elim) (fun _ h => h) hu')

theorem ldrsh_pre_undef (σ : St) (hf : σ.oracle_IsFeatureImplemented = witnessFeat)
    (hel : σ.PSTATE.EL = ⟨2, 0⟩) (hn : σ.PSTATE.nRW = ⟨1, 0⟩) (hpc : σ._PC.w = 64)
    (hcu : σ.oracle_ConstrainUnpredictable .Unpredictable_WBOVERLAPLD = .Constraint_UNDEF)
    (w : RegWidth) (imm9 : BitVec 9) (rn rt : BitVec 5) (hov : rn.toNat = rt.toNat) (h31 : rn.toNat ≠ 31) :
    ((Cls.run .instr_ldrsh_imm_iclass_pre_index ⟨32, ldStIdxWord 1 (sxOpc w) imm9 1 rn rt⟩).run σ).All
        (fun _ => False) (fun x => IsUndefined x.1) := by
  obtain ⟨f1, f2, f3, f4, f5, f6⟩ := LdrStrIdx.fld 1 (sxOpc w) imm9 1 rn rt
  simp only [Cls.run]
  unfold instr_ldrsh_imm_iclass_pre_index
  simp only [Int.reduceSub, Int.reduceAdd]
  rw [slice_word _ _ _ (by decide), slice_word _ _ _ (by decide), slice_word _ _ _ (by decide), slice_word _ _ _ (by decide), slice_word _ _ _ (by decide), slice_word _ _ _ (by decide)]
  simp only [Int.reduceToNat, f1, f2, f3, f4, f5, f6, pure_bind, LdUr.hu, LdUr.slice_opc]
  have hc : (((rn.toNat : Int) == (rt.toNat : Int)) && ((rn.toNat : Int) != 31)) = true := by
    simp [hov]; omega
  simp only [Bool.true_and, hc, ite_true]
  have hu' := endOfDecode_undef σ hf hel hn hpc
  cases w <;>
  · simp only [sxOpc, show ((⟨1, (2 : BitVec 2).setWidth 1⟩ : Bits).UInt) = 0 from rfl,
      show ((⟨1, (3 : BitVec 2).setWidth 1⟩ : Bits).UInt) = 1 from rfl,
      show (shr 64 0 : M Int) = pure 64 by rfl, show (shr 64 1 : M Int) = pure 32 by rfl, pure_bind]
    simp (config := { decide := true }) only [bind_run, LdrStrIdx.SE9, Outcome.ok_bind', getThe_run,
      ConstrainUnpredictable, pure_run, hcu, Asl.assert, Bool.true_or, ite_true, ite_false]
    exact (Outcome.All_bind' _ _ _ _).mpr (Outcome.All_mono _ (fun _ h => h.elim) (fun _ h => h) hu')

theorem ldrsh_post_undef (σ : St) (hf : σ.oracle_IsFeatureImplemented = witnessFeat)
    (hel : σ.PSTATE.EL = ⟨2, 0⟩) (hn : σ.PSTATE.nRW = ⟨1, 0⟩) (hpc : σ._PC.w = 64)
    (hcu : σ.oracle_ConstrainUnpredictable .Unpredictable_WBOVERLAPLD = .Constraint_UNDEF)
    (w : RegWidth) (imm9 : BitVec 9) (rn rt : BitVec 5) (hov : rn.toNat = rt.toNat) (h31 : rn.toNat ≠ 31) :
    ((Cls.run .instr_ldrsh_imm_iclass_post_index ⟨32, ldStIdxWord 1 (sxOpc w) imm9 0 rn rt⟩).run σ).All
        (fun _ => False) (fun x => IsUndefined x.1) := by
  obtain ⟨f1, f2, f3, f4, f5, f6⟩ := LdrStrIdx.fld 1 (sxOpc w) imm9 0 rn rt
  simp only [Cls.run]
  unfold instr_ldrsh_imm_iclass_post_index
  simp only [Int.reduceSub, Int.reduceAdd]
  rw [slice_word _ _ _ (by decide), slice_word _ _ _ (by decide), slice_word _ _ _ (by decide), slice_word _ _ _ (by decide), slice_word _ _ _ (by decide), slice_word _ _ _ (by decide)]
  simp only [Int.reduceToNat, f1, f2, f3, f4, f5, f6, pure_bind, LdUr.hu, LdUr.slice_opc]
  have hc : (((rn.toNat : Int) == (rt.toNat : Int)) && ((rn.toNat : Int) != 31)) = true := by
    simp [hov]; omega
  simp only [Bool.true_and, hc, ite_true]
  have hu' := endOfDecode_undef σ hf hel hn hpc
  cases w <;>
  · simp only [sxOpc, show ((⟨1, (2 : BitVec 2).setWidth 1⟩ : Bits).UInt) = 0 from rfl,
      show ((⟨1, (3 : BitVec 2).setWidth 1⟩ : Bits).UInt) = 1 from rfl,
      show (shr 64 0 : M Int) = pure 64 by rfl, show (shr 64 1 : M Int) = pure 32 by rfl, pure_bind]
    simp (config := { decide := true }) only [bind_run, LdrStrIdx.SE9, Outcome.ok_bind', getThe_run,
      ConstrainUnpredictable, pure_run, hcu, Asl.assert, Bool.true_or, ite_true, ite_false]
    exact (Outcome.All_bind' _ _ _ _).mpr (Outcome.All_mono _ (fun _ h => h.elim) (fun _ h => h) hu')

theorem ldrsw_pre_undef (σ : St) (hf : σ.oracle_IsFeatureImplemented = witnessFeat)
    (hel : σ.PSTATE.EL = ⟨2, 0⟩) (hn : σ.PSTATE.nRW = ⟨1, 0⟩) (hpc : σ._PC.w = 64)
    (hcu : σ.oracle_ConstrainUnpredictable .Unpredictable_WBOVERLAPLD = .Constraint_UNDEF)
    (imm9 : BitVec 9) (rn rt : BitVec 5) (hov : rn.toNat = rt.toNat) (h31 : rn.toNat ≠ 31) :
    ((Cls.run .instr_ldrsw_imm_iclass_pre_index ⟨32, ldStIdxWord 2 2 imm9 1 rn rt⟩).run σ).All
        (fun _ => False) (fun x => IsUndefined x.1) := by
  obtain ⟨f1, f2, f3, f4, f5, f6⟩ := LdrStrIdx.fld 2 2 imm9 1 rn rt
  simp only [Cls.run]
  unfold instr_ldrsw_imm_iclass_pre_index
  simp only [Int.reduceSub, Int.reduceAdd]
  rw [slice_word _ _ _ (by decide), slice_word _ _ _ (by decide), slice_word _ _ _ (by decide), slice_word _ _ _ (by decide), slice_word _ _ _ (by decide), slice_word _ _ _ (by decide)]
  simp only [Int.reduceToNat, f1, f2, f3, f4, f5, f6, pure_bind, LdUr.hu]
  have hc : (((rn.toNat : Int) == (rt.toNat : Int)) && ((rn.toNat : Int) != 31)) = true := by
    simp [hov]; omega
  simp only [Bool.true_and, hc, ite_true]
  have hu' := endOfDecode_undef σ hf hel hn hpc
  simp (config := { decide := true }) only [bind_run, LdrStrIdx.SE9, Outcome.ok_bind', getThe_run,
    ConstrainUnpredictable, pure_run, hcu, Asl.assert, Bool.true_or, ite_true, ite_false]
  exact (Outcome.All_bind' _ _ _ _).mpr (Outcome.All_mono _ (fun _ h => h.elim) (fun _ h => h) hu')

theorem ldrsw_post_undef (σ : St) (hf : σ.oracle_IsFeatureImplemented = witnessFeat)
    (hel : σ.PSTATE.EL = ⟨2, 0⟩) (hn : σ.PSTATE.nRW = ⟨1, 0⟩) (hpc : σ._PC.w = 64)
    (hcu : σ.oracle_ConstrainUnpredictable .Unpredictable_WBOVERLAPLD = .Constraint_UNDEF)
    (imm9 : BitVec 9) (rn rt : BitVec 5) (hov : rn.toNat = rt.toNat) (h31 : rn.toNat ≠ 31) :
    ((Cls.run .instr_ldrsw_imm_iclass_post_index ⟨32, ldStIdxWord 2 2 imm9 0 rn rt⟩).run σ).All
        (fun _ => False) (fun x => IsUndefined x.1) := by
  obtain ⟨f1, f2, f3, f4, f5, f6⟩ := LdrStrIdx.fld 2 2 imm9 0 rn rt
  simp only [Cls.run]
  unfold instr_ldrsw_imm_iclass_post_index
  simp only [Int.reduceSub, Int.reduceAdd]
  rw [slice_word _ _ _ (by decide), slice_word _ _ _ (by decide), slice_word _ _ _ (by decide), slice_word _ _ _ (by decide), slice_word _ _ _ (by decide), slice_word _ _ _ (by decide)]
  simp only [Int.reduceToNat, f1, f2, f3, f4, f5, f6, pure_bind, LdUr.hu]
  have hc : (((rn.toNat : Int) == (rt.toNat : Int)) && ((rn.toNat : Int) != 31)) = true := by
    simp [hov]; omega
  simp only [Bool.true_and, hc, ite_true]
  have hu' := endOfDecode_undef σ hf hel hn hpc
  simp (config := { decide := true }) only [bind_run, LdrStrIdx.SE9, Outcome.ok_bind', getThe_run,
    ConstrainUnpredictable, pure_run, hcu, Asl.assert, Bool.true_or, ite_true, ite_false]
  exact (Outcome.All_bind' _ _ _ _).mpr (Outcome.All_mono _ (fun _ h => h.elim) (fun _ h => h) hu')

/-! ## Each operation -/

theorem kraken_ldrb [Kraken.Labels] (dst : RegOrZr .W32) (base : RegOrSp .W64) (c : ConstExpr)
    (ix : Option Index) (p : Std.Rco Int64) (s : MachineData) (post : MachineState → Prop) :
    (KrakenASL.Kraken.run ⟨.W32, .LDRB dst ⟨base, .imm ⟨c, ix⟩⟩⟩ s p).All post ↔
      StackFine s base ∧ ∃ bs, Mem.loadBytes s.dmem (kA s base c p ix) 1 = some bs ∧
        post ⟨{ kS s base c p ix with
          regs := (kS s base c p ix).regs.setRegOrZr dst ((BitVec.ofNat 8 (Nat.ofBytes bs)).zeroExtend 32) }, p.upper⟩ := by
  simp only [KrakenASL.Kraken.run, Instr.interp, Operation.interp, exec_all]
  rw [kraken_aload]
  exact Iff.rfl

theorem ldrb_matches [Kraken.Labels] (dst : RegOrZr .W32) (base : RegOrSp .W64) (c : ConstExpr)
    (ix : Option Index) (p : Std.Rco Int64) (e : Enc) (hne : ix ≠ none → sameReg base dst = false)
    (he : e ∈ encode ⟨.W32, .LDRB dst ⟨base, .imm ⟨c, ix⟩⟩⟩ (·.interp! p)) :
    SoundForAnyPC ⟨.W32, .LDRB dst ⟨base, .imm ⟨c, ix⟩⟩⟩ e p ∧ CompleteForAnyPC ⟨.W32, .LDRB dst ⟨base, .imm ⟨c, ix⟩⟩⟩ e p := by
  simp only [encode] at he
  cases ix with
  | none =>
    simp only [ldStImmEnc] at he
    obtain ⟨hf, rfl⟩ := uoff_mem he
    exact nld_matches _ dst base c (none) p _ _ _ _ 1 (by decide) _ _ (fun h => absurd rfl h)
        (by simp only [Cls.encodings, List.any_cons, List.any_nil, Encoding.matches, List.all_nil, Bool.and_true, ldStUoff_fixed']; decide)
        (fun σ h => ldrb_u_eq σ h _ _ _) (fun σ bs => ZE_ext σ 8 32 (by decide) _)
        (uoff_eq .W8 _ hf) (kraken_ldrb dst base c (none) p)
        (fun hb => by simp [Instr.spBase, Instr.spBase.isSP, hb])
  | some ix =>
    have hno := noOverlap_of _ _ (hne (Option.some_ne_none _))
    cases ix with
    | Pre =>
      simp only [ldStImmEnc] at he
      obtain ⟨hf, rfl⟩ := idx_mem he
      exact nld_matches _ dst base c (some .Pre) p _ _ _ _ 1 (by decide) _ _ (fun _ => hno)
          (by simp only [Cls.encodings, List.any_cons, List.any_nil, Encoding.matches, List.all_nil, Bool.and_true, ldStIdx_fixed']; decide)
          (fun σ h => ldrb_pre_eq σ h _ _ _ hno) (fun σ bs => ZE_ext σ 8 32 (by decide) _)
          (sext_eq _ hf) (kraken_ldrb dst base c (some .Pre) p)
          (fun hb => by simp [Instr.spBase, Instr.spBase.isSP, hb])
    | Post =>
      simp only [ldStImmEnc] at he
      obtain ⟨hf, rfl⟩ := idx_mem he
      exact nld_matches _ dst base c (some .Post) p _ _ _ _ 1 (by decide) _ _ (fun _ => hno)
          (by simp only [Cls.encodings, List.any_cons, List.any_nil, Encoding.matches, List.all_nil, Bool.and_true, ldStIdx_fixed']; decide)
          (fun σ h => ldrb_post_eq σ h _ _ _ hno) (fun σ bs => ZE_ext σ 8 32 (by decide) _)
          (sext_eq _ hf) (kraken_ldrb dst base c (some .Post) p)
          (fun hb => by simp [Instr.spBase, Instr.spBase.isSP, hb])

theorem ldrb_needed [Kraken.Labels] (dst : RegOrZr .W32) (base : RegOrSp .W64) (c : ConstExpr)
    (ix : Option Index) (p : Std.Rco Int64) (e : Enc) (hb : base.base = .SP) (hne : ix ≠ none → sameReg base dst = false)
    (he : e ∈ encode ⟨.W32, .LDRB dst ⟨base, .imm ⟨c, ix⟩⟩⟩ (·.interp! p)) :
    SpNeeded ⟨.W32, .LDRB dst ⟨base, .imm ⟨c, ix⟩⟩⟩ e p
      (fun s => kA s base c p ix) 1 := by
  simp only [encode] at he
  cases ix with
  | none =>
    simp only [ldStImmEnc] at he
    obtain ⟨hf, rfl⟩ := uoff_mem he
    exact nld_needed _ dst base c (none) p _ _ _ _ 1 (by decide) _ _ (fun h => absurd rfl h)
        (by simp only [Cls.encodings, List.any_cons, List.any_nil, Encoding.matches, List.all_nil, Bool.and_true, ldStUoff_fixed']; decide)
        (fun σ h => ldrb_u_eq σ h _ _ _) (fun σ bs => ZE_ext σ 8 32 (by decide) _)
        (uoff_eq .W8 _ hf) (kraken_ldrb dst base c (none) p)
        hb
  | some ix =>
    have hno := noOverlap_of _ _ (hne (Option.some_ne_none _))
    cases ix with
    | Pre =>
      simp only [ldStImmEnc] at he
      obtain ⟨hf, rfl⟩ := idx_mem he
      exact nld_needed _ dst base c (some .Pre) p _ _ _ _ 1 (by decide) _ _ (fun _ => hno)
          (by simp only [Cls.encodings, List.any_cons, List.any_nil, Encoding.matches, List.all_nil, Bool.and_true, ldStIdx_fixed']; decide)
          (fun σ h => ldrb_pre_eq σ h _ _ _ hno) (fun σ bs => ZE_ext σ 8 32 (by decide) _)
          (sext_eq _ hf) (kraken_ldrb dst base c (some .Pre) p)
          hb
    | Post =>
      simp only [ldStImmEnc] at he
      obtain ⟨hf, rfl⟩ := idx_mem he
      exact nld_needed _ dst base c (some .Post) p _ _ _ _ 1 (by decide) _ _ (fun _ => hno)
          (by simp only [Cls.encodings, List.any_cons, List.any_nil, Encoding.matches, List.all_nil, Bool.and_true, ldStIdx_fixed']; decide)
          (fun σ h => ldrb_post_eq σ h _ _ _ hno) (fun σ bs => ZE_ext σ 8 32 (by decide) _)
          (sext_eq _ hf) (kraken_ldrb dst base c (some .Post) p)
          hb

/-- Kraken's state for the justification (`LdrStrIdx.idxSt`): every register `idxV`, and eight
bytes mapped at the access address, which is low. -/
def narrowSt [Kraken.Labels] (base : RegOrSp .W64) (c : ConstExpr) (p : Std.Rco Int64) (ix : Index) :
    MachineData :=
  { regs := witRegs (idxV c p ix),
    dmem := freshMem (kA ({ regs := witRegs (idxV c p ix) } : MachineData) base c p (some ix)) }

theorem narrowSt_low [Kraken.Labels] (base : RegOrSp .W64) (c : ConstExpr) (p : Std.Rco Int64)
    (ix : Index) : MemLow (narrowSt base c p ix).dmem :=
  memLow_fresh _ 8 (by decide) (by cases ix <;> first | exact kaddrIdx_low base c p .Pre | exact kaddrIdx_low base c p .Post)

theorem ldrb_completes [Kraken.Labels] (dst : RegOrZr .W32) (base : RegOrSp .W64) (c : ConstExpr)
    (ix : Index) (p : Std.Rco Int64) (hb : base.base ≠ .SP) :
    (KrakenASL.Kraken.run ⟨.W32, .LDRB dst ⟨base, .imm ⟨c, some ix⟩⟩⟩ (narrowSt base c p ix) p).All
      (fun st => st.pc = p.upper) := by
  rw [kraken_ldrb]
  obtain ⟨bs, hbs⟩ := freshMem_load (kA (narrowSt base c p ix) base c p (some ix)) 1 (by decide)
  exact ⟨fun h => absurd h hb, bs, hbs, rfl⟩

theorem ldrb_undef [Kraken.Labels] (dst : RegOrZr .W32) (base : RegOrSp .W64) (c : ConstExpr)
    (ix : Index) (p : Std.Rco Int64) (e : Enc) (hov : sameReg base dst = true)
    (he : e ∈ encode ⟨.W32, .LDRB dst ⟨base, .imm ⟨c, some ix⟩⟩⟩ (·.interp! p)) (σ : St) (hσ : UndefSt σ) :
    (Arm.run e σ).All (fun _ => False) (fun x => IsUndefined x.1) := by
  obtain ⟨h1, h2⟩ := overlap_of _ _ hov
  simp only [encode] at he
  cases ix with
  | Pre =>
    simp only [ldStImmEnc] at he
    obtain ⟨_, rfl⟩ := idx_mem he
    exact arm_exc _ σ (by simp only [Cls.encodings, List.any_cons, List.any_nil, Encoding.matches, List.all_nil, Bool.and_true, ldStIdx_fixed']; decide) _
      (ldrb_pre_undef { σ with krakenBranched := false } hσ.feat hσ.el hσ.nrw hσ.pc hσ.ld _ _ _ h1 h2)
  | Post =>
    simp only [ldStImmEnc] at he
    obtain ⟨_, rfl⟩ := idx_mem he
    exact arm_exc _ σ (by simp only [Cls.encodings, List.any_cons, List.any_nil, Encoding.matches, List.all_nil, Bool.and_true, ldStIdx_fixed']; decide) _
      (ldrb_post_undef { σ with krakenBranched := false } hσ.feat hσ.el hσ.nrw hσ.pc hσ.ld _ _ _ h1 h2)

theorem ldrb_encode_iff (dst : RegOrZr .W32) (a : AddrExpr) (val : ConstExpr → Int64) :
    encode ⟨.W32, .LDRB dst a⟩ val ≠ [] ↔ (Instr.inScope ⟨.W32, .LDRB dst a⟩ && Instr.isEncodable ⟨.W32, .LDRB dst a⟩ val) = true := by
  rcases a with ⟨base, ⟨c, ix⟩ | r⟩
  · simp only [encode, Instr.inScope, Instr.isEncodable, Bool.true_and]
    exact immEnc_ne_nil ..
  all_goals first
    | exact iff_of_false (fun h => h rfl) (fun h => Bool.false_ne_true h)
    | (simp only [encode, encodeRegN, Instr.inScope, Instr.inScopeRegN, Instr.isEncodable,
        Instr.isEncodableRegN, ldStRegNEnc, Bool.true_and]
       split <;> simp_all)

theorem ldrb_matchesASL (dst : RegOrZr .W32) (a : AddrExpr) (hs : Instr.inScope ⟨.W32, .LDRB dst a⟩ = true)
    (hx : Instr.excluded ⟨.W32, .LDRB dst a⟩ = false)
    (hreg : ∀ base er, a = ⟨base, .reg er⟩ → MatchesASLAnyPC ⟨.W32, .LDRB dst a⟩) : MatchesASLAnyPC ⟨.W32, .LDRB dst a⟩ := by
  rcases a with ⟨base, ⟨c, ix⟩ | r⟩
  · have hne : ix ≠ none → sameReg base dst = false := by
      intro hix
      cases ix with
      | none => exact absurd rfl hix
      | some ix => simpa [Instr.excluded, Instr.unpredictable, AddrExpr.wback] using hx
    exact ⟨fun _ p e he => (ldrb_matches dst base c ix p e hne he).1,
      fun _ _ p e he => (ldrb_matches dst base c ix p e hne he).2⟩
  all_goals first | exact hreg _ _ rfl | exact absurd hs Bool.false_ne_true

theorem kraken_strb [Kraken.Labels] (src : RegOrZr .W32) (base : RegOrSp .W64) (c : ConstExpr)
    (ix : Option Index) (p : Std.Rco Int64) (s : MachineData) (post : MachineState → Prop) :
    (KrakenASL.Kraken.run ⟨.W32, .STRB src ⟨base, .imm ⟨c, ix⟩⟩⟩ s p).All post ↔
      StackFine s base ∧ (∃ bs, Mem.loadBytes s.dmem (kA s base c p ix) 1 = some bs) ∧
        post ⟨{ kS s base c p ix with
          dmem := Mem.storeInt s.dmem (kA s base c p ix) 1 ((s.regs.getRegOrZr src).take 8).toInt },
          p.upper⟩ := by
  simp only [KrakenASL.Kraken.run, Instr.interp, Operation.interp, exec_all]
  rw [kraken_astore]
  exact Iff.rfl

theorem strb_matches [Kraken.Labels] (src : RegOrZr .W32) (base : RegOrSp .W64) (c : ConstExpr)
    (ix : Option Index) (p : Std.Rco Int64) (e : Enc) (hne : ix ≠ none → sameReg base src = false)
    (he : e ∈ encode ⟨.W32, .STRB src ⟨base, .imm ⟨c, ix⟩⟩⟩ (·.interp! p)) :
    SoundForAnyPC ⟨.W32, .STRB src ⟨base, .imm ⟨c, ix⟩⟩⟩ e p ∧ CompleteForAnyPC ⟨.W32, .STRB src ⟨base, .imm ⟨c, ix⟩⟩⟩ e p := by
  simp only [encode] at he
  cases ix with
  | none =>
    simp only [ldStImmEnc] at he
    obtain ⟨hf, rfl⟩ := uoff_mem he
    exact nst_matches _ src base c (none) p _ _ _ _ 1 (by decide) (fun s => (s.regs.getRegOrZr src).take 8)
        (by simp only [Cls.encodings, List.any_cons, List.any_nil, Encoding.matches, List.all_nil, Bool.and_true, ldStUoff_fixed']; decide)
        (fun σ h => strb_u_eq σ h _ _ _) (fun s pc σ hrel => xval_take s pc σ hrel src 8 (by decide))
        (uoff_eq .W8 _ hf) (kraken_strb src base c (none) p)
        (fun hb => by simp [Instr.spBase, Instr.spBase.isSP, hb])
  | some ix =>
    have hno := noOverlap_of _ _ (hne (Option.some_ne_none _))
    cases ix with
    | Pre =>
      simp only [ldStImmEnc] at he
      obtain ⟨hf, rfl⟩ := idx_mem he
      exact nst_matches _ src base c (some .Pre) p _ _ _ _ 1 (by decide) (fun s => (s.regs.getRegOrZr src).take 8)
          (by simp only [Cls.encodings, List.any_cons, List.any_nil, Encoding.matches, List.all_nil, Bool.and_true, ldStIdx_fixed']; decide)
          (fun σ h => strb_pre_eq σ h _ _ _ hno) (fun s pc σ hrel => xval_take s pc σ hrel src 8 (by decide))
          (sext_eq _ hf) (kraken_strb src base c (some .Pre) p)
          (fun hb => by simp [Instr.spBase, Instr.spBase.isSP, hb])
    | Post =>
      simp only [ldStImmEnc] at he
      obtain ⟨hf, rfl⟩ := idx_mem he
      exact nst_matches _ src base c (some .Post) p _ _ _ _ 1 (by decide) (fun s => (s.regs.getRegOrZr src).take 8)
          (by simp only [Cls.encodings, List.any_cons, List.any_nil, Encoding.matches, List.all_nil, Bool.and_true, ldStIdx_fixed']; decide)
          (fun σ h => strb_post_eq σ h _ _ _ hno) (fun s pc σ hrel => xval_take s pc σ hrel src 8 (by decide))
          (sext_eq _ hf) (kraken_strb src base c (some .Post) p)
          (fun hb => by simp [Instr.spBase, Instr.spBase.isSP, hb])

theorem strb_needed [Kraken.Labels] (src : RegOrZr .W32) (base : RegOrSp .W64) (c : ConstExpr)
    (ix : Option Index) (p : Std.Rco Int64) (e : Enc) (hb : base.base = .SP) (hne : ix ≠ none → sameReg base src = false)
    (he : e ∈ encode ⟨.W32, .STRB src ⟨base, .imm ⟨c, ix⟩⟩⟩ (·.interp! p)) :
    SpNeeded ⟨.W32, .STRB src ⟨base, .imm ⟨c, ix⟩⟩⟩ e p
      (fun s => kA s base c p ix) 1 := by
  simp only [encode] at he
  cases ix with
  | none =>
    simp only [ldStImmEnc] at he
    obtain ⟨hf, rfl⟩ := uoff_mem he
    exact nst_needed _ src base c (none) p _ _ _ _ 1 (by decide) (fun s => (s.regs.getRegOrZr src).take 8)
        (by simp only [Cls.encodings, List.any_cons, List.any_nil, Encoding.matches, List.all_nil, Bool.and_true, ldStUoff_fixed']; decide)
        (fun σ h => strb_u_eq σ h _ _ _) (fun s pc σ hrel => xval_take s pc σ hrel src 8 (by decide))
        (uoff_eq .W8 _ hf) (kraken_strb src base c (none) p)
        hb
  | some ix =>
    have hno := noOverlap_of _ _ (hne (Option.some_ne_none _))
    cases ix with
    | Pre =>
      simp only [ldStImmEnc] at he
      obtain ⟨hf, rfl⟩ := idx_mem he
      exact nst_needed _ src base c (some .Pre) p _ _ _ _ 1 (by decide) (fun s => (s.regs.getRegOrZr src).take 8)
          (by simp only [Cls.encodings, List.any_cons, List.any_nil, Encoding.matches, List.all_nil, Bool.and_true, ldStIdx_fixed']; decide)
          (fun σ h => strb_pre_eq σ h _ _ _ hno) (fun s pc σ hrel => xval_take s pc σ hrel src 8 (by decide))
          (sext_eq _ hf) (kraken_strb src base c (some .Pre) p)
          hb
    | Post =>
      simp only [ldStImmEnc] at he
      obtain ⟨hf, rfl⟩ := idx_mem he
      exact nst_needed _ src base c (some .Post) p _ _ _ _ 1 (by decide) (fun s => (s.regs.getRegOrZr src).take 8)
          (by simp only [Cls.encodings, List.any_cons, List.any_nil, Encoding.matches, List.all_nil, Bool.and_true, ldStIdx_fixed']; decide)
          (fun σ h => strb_post_eq σ h _ _ _ hno) (fun s pc σ hrel => xval_take s pc σ hrel src 8 (by decide))
          (sext_eq _ hf) (kraken_strb src base c (some .Post) p)
          hb

theorem strb_completes [Kraken.Labels] (src : RegOrZr .W32) (base : RegOrSp .W64) (c : ConstExpr)
    (ix : Index) (p : Std.Rco Int64) (hb : base.base ≠ .SP) :
    (KrakenASL.Kraken.run ⟨.W32, .STRB src ⟨base, .imm ⟨c, some ix⟩⟩⟩ (narrowSt base c p ix) p).All
      (fun st => st.pc = p.upper) := by
  rw [kraken_strb]
  obtain ⟨bs, hbs⟩ := freshMem_load (kA (narrowSt base c p ix) base c p (some ix)) 1 (by decide)
  exact ⟨fun h => absurd h hb, ⟨bs, hbs⟩, rfl⟩

theorem strb_undef [Kraken.Labels] (src : RegOrZr .W32) (base : RegOrSp .W64) (c : ConstExpr)
    (ix : Index) (p : Std.Rco Int64) (e : Enc) (hov : sameReg base src = true)
    (he : e ∈ encode ⟨.W32, .STRB src ⟨base, .imm ⟨c, some ix⟩⟩⟩ (·.interp! p)) (σ : St) (hσ : UndefSt σ) :
    (Arm.run e σ).All (fun _ => False) (fun x => IsUndefined x.1) := by
  obtain ⟨h1, h2⟩ := overlap_of _ _ hov
  simp only [encode] at he
  cases ix with
  | Pre =>
    simp only [ldStImmEnc] at he
    obtain ⟨_, rfl⟩ := idx_mem he
    exact arm_exc _ σ (by simp only [Cls.encodings, List.any_cons, List.any_nil, Encoding.matches, List.all_nil, Bool.and_true, ldStIdx_fixed']; decide) _
      (strb_pre_undef { σ with krakenBranched := false } hσ.feat hσ.el hσ.nrw hσ.pc hσ.st _ _ _ h1 h2)
  | Post =>
    simp only [ldStImmEnc] at he
    obtain ⟨_, rfl⟩ := idx_mem he
    exact arm_exc _ σ (by simp only [Cls.encodings, List.any_cons, List.any_nil, Encoding.matches, List.all_nil, Bool.and_true, ldStIdx_fixed']; decide) _
      (strb_post_undef { σ with krakenBranched := false } hσ.feat hσ.el hσ.nrw hσ.pc hσ.st _ _ _ h1 h2)

theorem strb_encode_iff (src : RegOrZr .W32) (a : AddrExpr) (val : ConstExpr → Int64) :
    encode ⟨.W32, .STRB src a⟩ val ≠ [] ↔ (Instr.inScope ⟨.W32, .STRB src a⟩ && Instr.isEncodable ⟨.W32, .STRB src a⟩ val) = true := by
  rcases a with ⟨base, ⟨c, ix⟩ | r⟩
  · simp only [encode, Instr.inScope, Instr.isEncodable, Bool.true_and]
    exact immEnc_ne_nil ..
  all_goals first
    | exact iff_of_false (fun h => h rfl) (fun h => Bool.false_ne_true h)
    | (simp only [encode, encodeRegN, Instr.inScope, Instr.inScopeRegN, Instr.isEncodable,
        Instr.isEncodableRegN, ldStRegNEnc, Bool.true_and]
       split <;> simp_all)

theorem strb_matchesASL (src : RegOrZr .W32) (a : AddrExpr) (hs : Instr.inScope ⟨.W32, .STRB src a⟩ = true)
    (hx : Instr.excluded ⟨.W32, .STRB src a⟩ = false)
    (hreg : ∀ base er, a = ⟨base, .reg er⟩ → MatchesASLAnyPC ⟨.W32, .STRB src a⟩) : MatchesASLAnyPC ⟨.W32, .STRB src a⟩ := by
  rcases a with ⟨base, ⟨c, ix⟩ | r⟩
  · have hne : ix ≠ none → sameReg base src = false := by
      intro hix
      cases ix with
      | none => exact absurd rfl hix
      | some ix => simpa [Instr.excluded, Instr.unpredictable, AddrExpr.wback] using hx
    exact ⟨fun _ p e he => (strb_matches src base c ix p e hne he).1,
      fun _ _ p e he => (strb_matches src base c ix p e hne he).2⟩
  all_goals first | exact hreg _ _ rfl | exact absurd hs Bool.false_ne_true

theorem kraken_ldrh [Kraken.Labels] (dst : RegOrZr .W32) (base : RegOrSp .W64) (c : ConstExpr)
    (ix : Option Index) (p : Std.Rco Int64) (s : MachineData) (post : MachineState → Prop) :
    (KrakenASL.Kraken.run ⟨.W32, .LDRH dst ⟨base, .imm ⟨c, ix⟩⟩⟩ s p).All post ↔
      StackFine s base ∧ ∃ bs, Mem.loadBytes s.dmem (kA s base c p ix) 2 = some bs ∧
        post ⟨{ kS s base c p ix with
          regs := (kS s base c p ix).regs.setRegOrZr dst ((BitVec.ofNat 16 (Nat.ofBytes bs)).zeroExtend 32) }, p.upper⟩ := by
  simp only [KrakenASL.Kraken.run, Instr.interp, Operation.interp, exec_all]
  rw [kraken_aload]
  exact Iff.rfl

theorem ldrh_matches [Kraken.Labels] (dst : RegOrZr .W32) (base : RegOrSp .W64) (c : ConstExpr)
    (ix : Option Index) (p : Std.Rco Int64) (e : Enc) (hne : ix ≠ none → sameReg base dst = false)
    (he : e ∈ encode ⟨.W32, .LDRH dst ⟨base, .imm ⟨c, ix⟩⟩⟩ (·.interp! p)) :
    SoundForAnyPC ⟨.W32, .LDRH dst ⟨base, .imm ⟨c, ix⟩⟩⟩ e p ∧ CompleteForAnyPC ⟨.W32, .LDRH dst ⟨base, .imm ⟨c, ix⟩⟩⟩ e p := by
  simp only [encode] at he
  cases ix with
  | none =>
    simp only [ldStImmEnc] at he
    obtain ⟨hf, rfl⟩ := uoff_mem he
    exact nld_matches _ dst base c (none) p _ _ _ _ 2 (by decide) _ _ (fun h => absurd rfl h)
        (by simp only [Cls.encodings, List.any_cons, List.any_nil, Encoding.matches, List.all_nil, Bool.and_true, ldStUoff_fixed']; decide)
        (fun σ h => ldrh_u_eq σ h _ _ _) (fun σ bs => ZE_ext σ 16 32 (by decide) _)
        (uoff_eq .W16 _ hf) (kraken_ldrh dst base c (none) p)
        (fun hb => by simp [Instr.spBase, Instr.spBase.isSP, hb])
  | some ix =>
    have hno := noOverlap_of _ _ (hne (Option.some_ne_none _))
    cases ix with
    | Pre =>
      simp only [ldStImmEnc] at he
      obtain ⟨hf, rfl⟩ := idx_mem he
      exact nld_matches _ dst base c (some .Pre) p _ _ _ _ 2 (by decide) _ _ (fun _ => hno)
          (by simp only [Cls.encodings, List.any_cons, List.any_nil, Encoding.matches, List.all_nil, Bool.and_true, ldStIdx_fixed']; decide)
          (fun σ h => ldrh_pre_eq σ h _ _ _ hno) (fun σ bs => ZE_ext σ 16 32 (by decide) _)
          (sext_eq _ hf) (kraken_ldrh dst base c (some .Pre) p)
          (fun hb => by simp [Instr.spBase, Instr.spBase.isSP, hb])
    | Post =>
      simp only [ldStImmEnc] at he
      obtain ⟨hf, rfl⟩ := idx_mem he
      exact nld_matches _ dst base c (some .Post) p _ _ _ _ 2 (by decide) _ _ (fun _ => hno)
          (by simp only [Cls.encodings, List.any_cons, List.any_nil, Encoding.matches, List.all_nil, Bool.and_true, ldStIdx_fixed']; decide)
          (fun σ h => ldrh_post_eq σ h _ _ _ hno) (fun σ bs => ZE_ext σ 16 32 (by decide) _)
          (sext_eq _ hf) (kraken_ldrh dst base c (some .Post) p)
          (fun hb => by simp [Instr.spBase, Instr.spBase.isSP, hb])

theorem ldrh_needed [Kraken.Labels] (dst : RegOrZr .W32) (base : RegOrSp .W64) (c : ConstExpr)
    (ix : Option Index) (p : Std.Rco Int64) (e : Enc) (hb : base.base = .SP) (hne : ix ≠ none → sameReg base dst = false)
    (he : e ∈ encode ⟨.W32, .LDRH dst ⟨base, .imm ⟨c, ix⟩⟩⟩ (·.interp! p)) :
    SpNeeded ⟨.W32, .LDRH dst ⟨base, .imm ⟨c, ix⟩⟩⟩ e p
      (fun s => kA s base c p ix) 2 := by
  simp only [encode] at he
  cases ix with
  | none =>
    simp only [ldStImmEnc] at he
    obtain ⟨hf, rfl⟩ := uoff_mem he
    exact nld_needed _ dst base c (none) p _ _ _ _ 2 (by decide) _ _ (fun h => absurd rfl h)
        (by simp only [Cls.encodings, List.any_cons, List.any_nil, Encoding.matches, List.all_nil, Bool.and_true, ldStUoff_fixed']; decide)
        (fun σ h => ldrh_u_eq σ h _ _ _) (fun σ bs => ZE_ext σ 16 32 (by decide) _)
        (uoff_eq .W16 _ hf) (kraken_ldrh dst base c (none) p)
        hb
  | some ix =>
    have hno := noOverlap_of _ _ (hne (Option.some_ne_none _))
    cases ix with
    | Pre =>
      simp only [ldStImmEnc] at he
      obtain ⟨hf, rfl⟩ := idx_mem he
      exact nld_needed _ dst base c (some .Pre) p _ _ _ _ 2 (by decide) _ _ (fun _ => hno)
          (by simp only [Cls.encodings, List.any_cons, List.any_nil, Encoding.matches, List.all_nil, Bool.and_true, ldStIdx_fixed']; decide)
          (fun σ h => ldrh_pre_eq σ h _ _ _ hno) (fun σ bs => ZE_ext σ 16 32 (by decide) _)
          (sext_eq _ hf) (kraken_ldrh dst base c (some .Pre) p)
          hb
    | Post =>
      simp only [ldStImmEnc] at he
      obtain ⟨hf, rfl⟩ := idx_mem he
      exact nld_needed _ dst base c (some .Post) p _ _ _ _ 2 (by decide) _ _ (fun _ => hno)
          (by simp only [Cls.encodings, List.any_cons, List.any_nil, Encoding.matches, List.all_nil, Bool.and_true, ldStIdx_fixed']; decide)
          (fun σ h => ldrh_post_eq σ h _ _ _ hno) (fun σ bs => ZE_ext σ 16 32 (by decide) _)
          (sext_eq _ hf) (kraken_ldrh dst base c (some .Post) p)
          hb

theorem ldrh_completes [Kraken.Labels] (dst : RegOrZr .W32) (base : RegOrSp .W64) (c : ConstExpr)
    (ix : Index) (p : Std.Rco Int64) (hb : base.base ≠ .SP) :
    (KrakenASL.Kraken.run ⟨.W32, .LDRH dst ⟨base, .imm ⟨c, some ix⟩⟩⟩ (narrowSt base c p ix) p).All
      (fun st => st.pc = p.upper) := by
  rw [kraken_ldrh]
  obtain ⟨bs, hbs⟩ := freshMem_load (kA (narrowSt base c p ix) base c p (some ix)) 2 (by decide)
  exact ⟨fun h => absurd h hb, bs, hbs, rfl⟩

theorem ldrh_undef [Kraken.Labels] (dst : RegOrZr .W32) (base : RegOrSp .W64) (c : ConstExpr)
    (ix : Index) (p : Std.Rco Int64) (e : Enc) (hov : sameReg base dst = true)
    (he : e ∈ encode ⟨.W32, .LDRH dst ⟨base, .imm ⟨c, some ix⟩⟩⟩ (·.interp! p)) (σ : St) (hσ : UndefSt σ) :
    (Arm.run e σ).All (fun _ => False) (fun x => IsUndefined x.1) := by
  obtain ⟨h1, h2⟩ := overlap_of _ _ hov
  simp only [encode] at he
  cases ix with
  | Pre =>
    simp only [ldStImmEnc] at he
    obtain ⟨_, rfl⟩ := idx_mem he
    exact arm_exc _ σ (by simp only [Cls.encodings, List.any_cons, List.any_nil, Encoding.matches, List.all_nil, Bool.and_true, ldStIdx_fixed']; decide) _
      (ldrh_pre_undef { σ with krakenBranched := false } hσ.feat hσ.el hσ.nrw hσ.pc hσ.ld _ _ _ h1 h2)
  | Post =>
    simp only [ldStImmEnc] at he
    obtain ⟨_, rfl⟩ := idx_mem he
    exact arm_exc _ σ (by simp only [Cls.encodings, List.any_cons, List.any_nil, Encoding.matches, List.all_nil, Bool.and_true, ldStIdx_fixed']; decide) _
      (ldrh_post_undef { σ with krakenBranched := false } hσ.feat hσ.el hσ.nrw hσ.pc hσ.ld _ _ _ h1 h2)

theorem ldrh_encode_iff (dst : RegOrZr .W32) (a : AddrExpr) (val : ConstExpr → Int64) :
    encode ⟨.W32, .LDRH dst a⟩ val ≠ [] ↔ (Instr.inScope ⟨.W32, .LDRH dst a⟩ && Instr.isEncodable ⟨.W32, .LDRH dst a⟩ val) = true := by
  rcases a with ⟨base, ⟨c, ix⟩ | r⟩
  · simp only [encode, Instr.inScope, Instr.isEncodable, Bool.true_and]
    exact immEnc_ne_nil ..
  all_goals first
    | exact iff_of_false (fun h => h rfl) (fun h => Bool.false_ne_true h)
    | (simp only [encode, encodeRegN, Instr.inScope, Instr.inScopeRegN, Instr.isEncodable,
        Instr.isEncodableRegN, ldStRegNEnc, Bool.true_and]
       split <;> simp_all)

theorem ldrh_matchesASL (dst : RegOrZr .W32) (a : AddrExpr) (hs : Instr.inScope ⟨.W32, .LDRH dst a⟩ = true)
    (hx : Instr.excluded ⟨.W32, .LDRH dst a⟩ = false)
    (hreg : ∀ base er, a = ⟨base, .reg er⟩ → MatchesASLAnyPC ⟨.W32, .LDRH dst a⟩) : MatchesASLAnyPC ⟨.W32, .LDRH dst a⟩ := by
  rcases a with ⟨base, ⟨c, ix⟩ | r⟩
  · have hne : ix ≠ none → sameReg base dst = false := by
      intro hix
      cases ix with
      | none => exact absurd rfl hix
      | some ix => simpa [Instr.excluded, Instr.unpredictable, AddrExpr.wback] using hx
    exact ⟨fun _ p e he => (ldrh_matches dst base c ix p e hne he).1,
      fun _ _ p e he => (ldrh_matches dst base c ix p e hne he).2⟩
  all_goals first | exact hreg _ _ rfl | exact absurd hs Bool.false_ne_true

theorem kraken_strh [Kraken.Labels] (src : RegOrZr .W32) (base : RegOrSp .W64) (c : ConstExpr)
    (ix : Option Index) (p : Std.Rco Int64) (s : MachineData) (post : MachineState → Prop) :
    (KrakenASL.Kraken.run ⟨.W32, .STRH src ⟨base, .imm ⟨c, ix⟩⟩⟩ s p).All post ↔
      StackFine s base ∧ (∃ bs, Mem.loadBytes s.dmem (kA s base c p ix) 2 = some bs) ∧
        post ⟨{ kS s base c p ix with
          dmem := Mem.storeInt s.dmem (kA s base c p ix) 2 ((s.regs.getRegOrZr src).take 16).toInt },
          p.upper⟩ := by
  simp only [KrakenASL.Kraken.run, Instr.interp, Operation.interp, exec_all]
  rw [kraken_astore]
  exact Iff.rfl

theorem strh_matches [Kraken.Labels] (src : RegOrZr .W32) (base : RegOrSp .W64) (c : ConstExpr)
    (ix : Option Index) (p : Std.Rco Int64) (e : Enc) (hne : ix ≠ none → sameReg base src = false)
    (he : e ∈ encode ⟨.W32, .STRH src ⟨base, .imm ⟨c, ix⟩⟩⟩ (·.interp! p)) :
    SoundForAnyPC ⟨.W32, .STRH src ⟨base, .imm ⟨c, ix⟩⟩⟩ e p ∧ CompleteForAnyPC ⟨.W32, .STRH src ⟨base, .imm ⟨c, ix⟩⟩⟩ e p := by
  simp only [encode] at he
  cases ix with
  | none =>
    simp only [ldStImmEnc] at he
    obtain ⟨hf, rfl⟩ := uoff_mem he
    exact nst_matches _ src base c (none) p _ _ _ _ 2 (by decide) (fun s => (s.regs.getRegOrZr src).take 16)
        (by simp only [Cls.encodings, List.any_cons, List.any_nil, Encoding.matches, List.all_nil, Bool.and_true, ldStUoff_fixed']; decide)
        (fun σ h => strh_u_eq σ h _ _ _) (fun s pc σ hrel => xval_take s pc σ hrel src 16 (by decide))
        (uoff_eq .W16 _ hf) (kraken_strh src base c (none) p)
        (fun hb => by simp [Instr.spBase, Instr.spBase.isSP, hb])
  | some ix =>
    have hno := noOverlap_of _ _ (hne (Option.some_ne_none _))
    cases ix with
    | Pre =>
      simp only [ldStImmEnc] at he
      obtain ⟨hf, rfl⟩ := idx_mem he
      exact nst_matches _ src base c (some .Pre) p _ _ _ _ 2 (by decide) (fun s => (s.regs.getRegOrZr src).take 16)
          (by simp only [Cls.encodings, List.any_cons, List.any_nil, Encoding.matches, List.all_nil, Bool.and_true, ldStIdx_fixed']; decide)
          (fun σ h => strh_pre_eq σ h _ _ _ hno) (fun s pc σ hrel => xval_take s pc σ hrel src 16 (by decide))
          (sext_eq _ hf) (kraken_strh src base c (some .Pre) p)
          (fun hb => by simp [Instr.spBase, Instr.spBase.isSP, hb])
    | Post =>
      simp only [ldStImmEnc] at he
      obtain ⟨hf, rfl⟩ := idx_mem he
      exact nst_matches _ src base c (some .Post) p _ _ _ _ 2 (by decide) (fun s => (s.regs.getRegOrZr src).take 16)
          (by simp only [Cls.encodings, List.any_cons, List.any_nil, Encoding.matches, List.all_nil, Bool.and_true, ldStIdx_fixed']; decide)
          (fun σ h => strh_post_eq σ h _ _ _ hno) (fun s pc σ hrel => xval_take s pc σ hrel src 16 (by decide))
          (sext_eq _ hf) (kraken_strh src base c (some .Post) p)
          (fun hb => by simp [Instr.spBase, Instr.spBase.isSP, hb])

theorem strh_needed [Kraken.Labels] (src : RegOrZr .W32) (base : RegOrSp .W64) (c : ConstExpr)
    (ix : Option Index) (p : Std.Rco Int64) (e : Enc) (hb : base.base = .SP) (hne : ix ≠ none → sameReg base src = false)
    (he : e ∈ encode ⟨.W32, .STRH src ⟨base, .imm ⟨c, ix⟩⟩⟩ (·.interp! p)) :
    SpNeeded ⟨.W32, .STRH src ⟨base, .imm ⟨c, ix⟩⟩⟩ e p
      (fun s => kA s base c p ix) 2 := by
  simp only [encode] at he
  cases ix with
  | none =>
    simp only [ldStImmEnc] at he
    obtain ⟨hf, rfl⟩ := uoff_mem he
    exact nst_needed _ src base c (none) p _ _ _ _ 2 (by decide) (fun s => (s.regs.getRegOrZr src).take 16)
        (by simp only [Cls.encodings, List.any_cons, List.any_nil, Encoding.matches, List.all_nil, Bool.and_true, ldStUoff_fixed']; decide)
        (fun σ h => strh_u_eq σ h _ _ _) (fun s pc σ hrel => xval_take s pc σ hrel src 16 (by decide))
        (uoff_eq .W16 _ hf) (kraken_strh src base c (none) p)
        hb
  | some ix =>
    have hno := noOverlap_of _ _ (hne (Option.some_ne_none _))
    cases ix with
    | Pre =>
      simp only [ldStImmEnc] at he
      obtain ⟨hf, rfl⟩ := idx_mem he
      exact nst_needed _ src base c (some .Pre) p _ _ _ _ 2 (by decide) (fun s => (s.regs.getRegOrZr src).take 16)
          (by simp only [Cls.encodings, List.any_cons, List.any_nil, Encoding.matches, List.all_nil, Bool.and_true, ldStIdx_fixed']; decide)
          (fun σ h => strh_pre_eq σ h _ _ _ hno) (fun s pc σ hrel => xval_take s pc σ hrel src 16 (by decide))
          (sext_eq _ hf) (kraken_strh src base c (some .Pre) p)
          hb
    | Post =>
      simp only [ldStImmEnc] at he
      obtain ⟨hf, rfl⟩ := idx_mem he
      exact nst_needed _ src base c (some .Post) p _ _ _ _ 2 (by decide) (fun s => (s.regs.getRegOrZr src).take 16)
          (by simp only [Cls.encodings, List.any_cons, List.any_nil, Encoding.matches, List.all_nil, Bool.and_true, ldStIdx_fixed']; decide)
          (fun σ h => strh_post_eq σ h _ _ _ hno) (fun s pc σ hrel => xval_take s pc σ hrel src 16 (by decide))
          (sext_eq _ hf) (kraken_strh src base c (some .Post) p)
          hb

theorem strh_completes [Kraken.Labels] (src : RegOrZr .W32) (base : RegOrSp .W64) (c : ConstExpr)
    (ix : Index) (p : Std.Rco Int64) (hb : base.base ≠ .SP) :
    (KrakenASL.Kraken.run ⟨.W32, .STRH src ⟨base, .imm ⟨c, some ix⟩⟩⟩ (narrowSt base c p ix) p).All
      (fun st => st.pc = p.upper) := by
  rw [kraken_strh]
  obtain ⟨bs, hbs⟩ := freshMem_load (kA (narrowSt base c p ix) base c p (some ix)) 2 (by decide)
  exact ⟨fun h => absurd h hb, ⟨bs, hbs⟩, rfl⟩

theorem strh_undef [Kraken.Labels] (src : RegOrZr .W32) (base : RegOrSp .W64) (c : ConstExpr)
    (ix : Index) (p : Std.Rco Int64) (e : Enc) (hov : sameReg base src = true)
    (he : e ∈ encode ⟨.W32, .STRH src ⟨base, .imm ⟨c, some ix⟩⟩⟩ (·.interp! p)) (σ : St) (hσ : UndefSt σ) :
    (Arm.run e σ).All (fun _ => False) (fun x => IsUndefined x.1) := by
  obtain ⟨h1, h2⟩ := overlap_of _ _ hov
  simp only [encode] at he
  cases ix with
  | Pre =>
    simp only [ldStImmEnc] at he
    obtain ⟨_, rfl⟩ := idx_mem he
    exact arm_exc _ σ (by simp only [Cls.encodings, List.any_cons, List.any_nil, Encoding.matches, List.all_nil, Bool.and_true, ldStIdx_fixed']; decide) _
      (strh_pre_undef { σ with krakenBranched := false } hσ.feat hσ.el hσ.nrw hσ.pc hσ.st _ _ _ h1 h2)
  | Post =>
    simp only [ldStImmEnc] at he
    obtain ⟨_, rfl⟩ := idx_mem he
    exact arm_exc _ σ (by simp only [Cls.encodings, List.any_cons, List.any_nil, Encoding.matches, List.all_nil, Bool.and_true, ldStIdx_fixed']; decide) _
      (strh_post_undef { σ with krakenBranched := false } hσ.feat hσ.el hσ.nrw hσ.pc hσ.st _ _ _ h1 h2)

theorem strh_encode_iff (src : RegOrZr .W32) (a : AddrExpr) (val : ConstExpr → Int64) :
    encode ⟨.W32, .STRH src a⟩ val ≠ [] ↔ (Instr.inScope ⟨.W32, .STRH src a⟩ && Instr.isEncodable ⟨.W32, .STRH src a⟩ val) = true := by
  rcases a with ⟨base, ⟨c, ix⟩ | r⟩
  · simp only [encode, Instr.inScope, Instr.isEncodable, Bool.true_and]
    exact immEnc_ne_nil ..
  all_goals first
    | exact iff_of_false (fun h => h rfl) (fun h => Bool.false_ne_true h)
    | (simp only [encode, encodeRegN, Instr.inScope, Instr.inScopeRegN, Instr.isEncodable,
        Instr.isEncodableRegN, ldStRegNEnc, Bool.true_and]
       split <;> simp_all)

theorem strh_matchesASL (src : RegOrZr .W32) (a : AddrExpr) (hs : Instr.inScope ⟨.W32, .STRH src a⟩ = true)
    (hx : Instr.excluded ⟨.W32, .STRH src a⟩ = false)
    (hreg : ∀ base er, a = ⟨base, .reg er⟩ → MatchesASLAnyPC ⟨.W32, .STRH src a⟩) : MatchesASLAnyPC ⟨.W32, .STRH src a⟩ := by
  rcases a with ⟨base, ⟨c, ix⟩ | r⟩
  · have hne : ix ≠ none → sameReg base src = false := by
      intro hix
      cases ix with
      | none => exact absurd rfl hix
      | some ix => simpa [Instr.excluded, Instr.unpredictable, AddrExpr.wback] using hx
    exact ⟨fun _ p e he => (strh_matches src base c ix p e hne he).1,
      fun _ _ p e he => (strh_matches src base c ix p e hne he).2⟩
  all_goals first | exact hreg _ _ rfl | exact absurd hs Bool.false_ne_true

theorem kraken_ldrsb [Kraken.Labels] {w : RegWidth} (dst : RegOrZr w) (base : RegOrSp .W64) (c : ConstExpr)
    (ix : Option Index) (p : Std.Rco Int64) (s : MachineData) (post : MachineState → Prop) :
    (KrakenASL.Kraken.run ⟨w, .LDRSB dst ⟨base, .imm ⟨c, ix⟩⟩⟩ s p).All post ↔
      StackFine s base ∧ ∃ bs, Mem.loadBytes s.dmem (kA s base c p ix) 1 = some bs ∧
        post ⟨{ kS s base c p ix with
          regs := (kS s base c p ix).regs.setRegOrZr dst ((BitVec.ofNat 8 (Nat.ofBytes bs)).signExtend w.bits) }, p.upper⟩ := by
  simp only [KrakenASL.Kraken.run, Instr.interp, Operation.interp, exec_all]
  rw [kraken_aload]
  exact Iff.rfl

theorem ldrsb_matches [Kraken.Labels] {w : RegWidth} (dst : RegOrZr w) (base : RegOrSp .W64) (c : ConstExpr)
    (ix : Option Index) (p : Std.Rco Int64) (e : Enc) (hne : ix ≠ none → sameReg base dst = false)
    (he : e ∈ encode ⟨w, .LDRSB dst ⟨base, .imm ⟨c, ix⟩⟩⟩ (·.interp! p)) :
    SoundForAnyPC ⟨w, .LDRSB dst ⟨base, .imm ⟨c, ix⟩⟩⟩ e p ∧ CompleteForAnyPC ⟨w, .LDRSB dst ⟨base, .imm ⟨c, ix⟩⟩⟩ e p := by
  simp only [encode] at he
  cases ix with
  | none =>
    simp only [ldStImmEnc] at he
    obtain ⟨hf, rfl⟩ := uoff_mem he
    exact nld_matches _ dst base c (none) p _ _ _ _ 1 (by decide) _ _ (fun h => absurd rfl h)
        (by cases w <;> (simp only [Cls.encodings, List.any_cons, List.any_nil, Encoding.matches, List.all_nil, Bool.and_true, ldStUoff_fixed', sxOpc]; decide))
        (fun σ h => ldrsb_u_eq σ h w _ _ _) (fun σ bs => ShiftBits.SE_gen σ w.bits 8 (by decide) (by cases w <;> decide) _)
        (uoff_eq .W8 _ hf) (kraken_ldrsb dst base c (none) p)
        (fun hb => by simp [Instr.spBase, Instr.spBase.isSP, hb])
  | some ix =>
    have hno := noOverlap_of _ _ (hne (Option.some_ne_none _))
    cases ix with
    | Pre =>
      simp only [ldStImmEnc] at he
      obtain ⟨hf, rfl⟩ := idx_mem he
      exact nld_matches _ dst base c (some .Pre) p _ _ _ _ 1 (by decide) _ _ (fun _ => hno)
          (by cases w <;> (simp only [Cls.encodings, List.any_cons, List.any_nil, Encoding.matches, List.all_nil, Bool.and_true, ldStIdx_fixed', sxOpc]; decide))
          (fun σ h => ldrsb_pre_eq σ h w _ _ _ hno) (fun σ bs => ShiftBits.SE_gen σ w.bits 8 (by decide) (by cases w <;> decide) _)
          (sext_eq _ hf) (kraken_ldrsb dst base c (some .Pre) p)
          (fun hb => by simp [Instr.spBase, Instr.spBase.isSP, hb])
    | Post =>
      simp only [ldStImmEnc] at he
      obtain ⟨hf, rfl⟩ := idx_mem he
      exact nld_matches _ dst base c (some .Post) p _ _ _ _ 1 (by decide) _ _ (fun _ => hno)
          (by cases w <;> (simp only [Cls.encodings, List.any_cons, List.any_nil, Encoding.matches, List.all_nil, Bool.and_true, ldStIdx_fixed', sxOpc]; decide))
          (fun σ h => ldrsb_post_eq σ h w _ _ _ hno) (fun σ bs => ShiftBits.SE_gen σ w.bits 8 (by decide) (by cases w <;> decide) _)
          (sext_eq _ hf) (kraken_ldrsb dst base c (some .Post) p)
          (fun hb => by simp [Instr.spBase, Instr.spBase.isSP, hb])

theorem ldrsb_needed [Kraken.Labels] {w : RegWidth} (dst : RegOrZr w) (base : RegOrSp .W64) (c : ConstExpr)
    (ix : Option Index) (p : Std.Rco Int64) (e : Enc) (hb : base.base = .SP) (hne : ix ≠ none → sameReg base dst = false)
    (he : e ∈ encode ⟨w, .LDRSB dst ⟨base, .imm ⟨c, ix⟩⟩⟩ (·.interp! p)) :
    SpNeeded ⟨w, .LDRSB dst ⟨base, .imm ⟨c, ix⟩⟩⟩ e p
      (fun s => kA s base c p ix) 1 := by
  simp only [encode] at he
  cases ix with
  | none =>
    simp only [ldStImmEnc] at he
    obtain ⟨hf, rfl⟩ := uoff_mem he
    exact nld_needed _ dst base c (none) p _ _ _ _ 1 (by decide) _ _ (fun h => absurd rfl h)
        (by cases w <;> (simp only [Cls.encodings, List.any_cons, List.any_nil, Encoding.matches, List.all_nil, Bool.and_true, ldStUoff_fixed', sxOpc]; decide))
        (fun σ h => ldrsb_u_eq σ h w _ _ _) (fun σ bs => ShiftBits.SE_gen σ w.bits 8 (by decide) (by cases w <;> decide) _)
        (uoff_eq .W8 _ hf) (kraken_ldrsb dst base c (none) p)
        hb
  | some ix =>
    have hno := noOverlap_of _ _ (hne (Option.some_ne_none _))
    cases ix with
    | Pre =>
      simp only [ldStImmEnc] at he
      obtain ⟨hf, rfl⟩ := idx_mem he
      exact nld_needed _ dst base c (some .Pre) p _ _ _ _ 1 (by decide) _ _ (fun _ => hno)
          (by cases w <;> (simp only [Cls.encodings, List.any_cons, List.any_nil, Encoding.matches, List.all_nil, Bool.and_true, ldStIdx_fixed', sxOpc]; decide))
          (fun σ h => ldrsb_pre_eq σ h w _ _ _ hno) (fun σ bs => ShiftBits.SE_gen σ w.bits 8 (by decide) (by cases w <;> decide) _)
          (sext_eq _ hf) (kraken_ldrsb dst base c (some .Pre) p)
          hb
    | Post =>
      simp only [ldStImmEnc] at he
      obtain ⟨hf, rfl⟩ := idx_mem he
      exact nld_needed _ dst base c (some .Post) p _ _ _ _ 1 (by decide) _ _ (fun _ => hno)
          (by cases w <;> (simp only [Cls.encodings, List.any_cons, List.any_nil, Encoding.matches, List.all_nil, Bool.and_true, ldStIdx_fixed', sxOpc]; decide))
          (fun σ h => ldrsb_post_eq σ h w _ _ _ hno) (fun σ bs => ShiftBits.SE_gen σ w.bits 8 (by decide) (by cases w <;> decide) _)
          (sext_eq _ hf) (kraken_ldrsb dst base c (some .Post) p)
          hb

theorem ldrsb_completes [Kraken.Labels] {w : RegWidth} (dst : RegOrZr w) (base : RegOrSp .W64) (c : ConstExpr)
    (ix : Index) (p : Std.Rco Int64) (hb : base.base ≠ .SP) :
    (KrakenASL.Kraken.run ⟨w, .LDRSB dst ⟨base, .imm ⟨c, some ix⟩⟩⟩ (narrowSt base c p ix) p).All
      (fun st => st.pc = p.upper) := by
  rw [kraken_ldrsb]
  obtain ⟨bs, hbs⟩ := freshMem_load (kA (narrowSt base c p ix) base c p (some ix)) 1 (by decide)
  exact ⟨fun h => absurd h hb, bs, hbs, rfl⟩

theorem ldrsb_undef [Kraken.Labels] {w : RegWidth} (dst : RegOrZr w) (base : RegOrSp .W64) (c : ConstExpr)
    (ix : Index) (p : Std.Rco Int64) (e : Enc) (hov : sameReg base dst = true)
    (he : e ∈ encode ⟨w, .LDRSB dst ⟨base, .imm ⟨c, some ix⟩⟩⟩ (·.interp! p)) (σ : St) (hσ : UndefSt σ) :
    (Arm.run e σ).All (fun _ => False) (fun x => IsUndefined x.1) := by
  obtain ⟨h1, h2⟩ := overlap_of _ _ hov
  simp only [encode] at he
  cases ix with
  | Pre =>
    simp only [ldStImmEnc] at he
    obtain ⟨_, rfl⟩ := idx_mem he
    exact arm_exc _ σ (by cases w <;> (simp only [Cls.encodings, List.any_cons, List.any_nil, Encoding.matches, List.all_nil, Bool.and_true, ldStIdx_fixed', sxOpc]; decide)) _
      (ldrsb_pre_undef { σ with krakenBranched := false } hσ.feat hσ.el hσ.nrw hσ.pc hσ.ld w _ _ _ h1 h2)
  | Post =>
    simp only [ldStImmEnc] at he
    obtain ⟨_, rfl⟩ := idx_mem he
    exact arm_exc _ σ (by cases w <;> (simp only [Cls.encodings, List.any_cons, List.any_nil, Encoding.matches, List.all_nil, Bool.and_true, ldStIdx_fixed', sxOpc]; decide)) _
      (ldrsb_post_undef { σ with krakenBranched := false } hσ.feat hσ.el hσ.nrw hσ.pc hσ.ld w _ _ _ h1 h2)

theorem ldrsb_encode_iff {w : RegWidth} (dst : RegOrZr w) (a : AddrExpr) (val : ConstExpr → Int64) :
    encode ⟨w, .LDRSB dst a⟩ val ≠ [] ↔ (Instr.inScope ⟨w, .LDRSB dst a⟩ && Instr.isEncodable ⟨w, .LDRSB dst a⟩ val) = true := by
  rcases a with ⟨base, ⟨c, ix⟩ | r⟩
  · simp only [encode, Instr.inScope, Instr.isEncodable, Bool.true_and]
    exact immEnc_ne_nil ..
  all_goals first
    | exact iff_of_false (fun h => h rfl) (fun h => Bool.false_ne_true h)
    | (simp only [encode, encodeRegN, Instr.inScope, Instr.inScopeRegN, Instr.isEncodable,
        Instr.isEncodableRegN, ldStRegNEnc, Bool.true_and]
       split <;> simp_all)

theorem ldrsb_matchesASL {w : RegWidth} (dst : RegOrZr w) (a : AddrExpr) (hs : Instr.inScope ⟨w, .LDRSB dst a⟩ = true)
    (hx : Instr.excluded ⟨w, .LDRSB dst a⟩ = false)
    (hreg : ∀ base er, a = ⟨base, .reg er⟩ → MatchesASLAnyPC ⟨w, .LDRSB dst a⟩) : MatchesASLAnyPC ⟨w, .LDRSB dst a⟩ := by
  rcases a with ⟨base, ⟨c, ix⟩ | r⟩
  · have hne : ix ≠ none → sameReg base dst = false := by
      intro hix
      cases ix with
      | none => exact absurd rfl hix
      | some ix => simpa [Instr.excluded, Instr.unpredictable, AddrExpr.wback] using hx
    exact ⟨fun _ p e he => (ldrsb_matches dst base c ix p e hne he).1,
      fun _ _ p e he => (ldrsb_matches dst base c ix p e hne he).2⟩
  all_goals first | exact hreg _ _ rfl | exact absurd hs Bool.false_ne_true

theorem kraken_ldrsh [Kraken.Labels] {w : RegWidth} (dst : RegOrZr w) (base : RegOrSp .W64) (c : ConstExpr)
    (ix : Option Index) (p : Std.Rco Int64) (s : MachineData) (post : MachineState → Prop) :
    (KrakenASL.Kraken.run ⟨w, .LDRSH dst ⟨base, .imm ⟨c, ix⟩⟩⟩ s p).All post ↔
      StackFine s base ∧ ∃ bs, Mem.loadBytes s.dmem (kA s base c p ix) 2 = some bs ∧
        post ⟨{ kS s base c p ix with
          regs := (kS s base c p ix).regs.setRegOrZr dst ((BitVec.ofNat 16 (Nat.ofBytes bs)).signExtend w.bits) }, p.upper⟩ := by
  simp only [KrakenASL.Kraken.run, Instr.interp, Operation.interp, exec_all]
  rw [kraken_aload]
  exact Iff.rfl

theorem ldrsh_matches [Kraken.Labels] {w : RegWidth} (dst : RegOrZr w) (base : RegOrSp .W64) (c : ConstExpr)
    (ix : Option Index) (p : Std.Rco Int64) (e : Enc) (hne : ix ≠ none → sameReg base dst = false)
    (he : e ∈ encode ⟨w, .LDRSH dst ⟨base, .imm ⟨c, ix⟩⟩⟩ (·.interp! p)) :
    SoundForAnyPC ⟨w, .LDRSH dst ⟨base, .imm ⟨c, ix⟩⟩⟩ e p ∧ CompleteForAnyPC ⟨w, .LDRSH dst ⟨base, .imm ⟨c, ix⟩⟩⟩ e p := by
  simp only [encode] at he
  cases ix with
  | none =>
    simp only [ldStImmEnc] at he
    obtain ⟨hf, rfl⟩ := uoff_mem he
    exact nld_matches _ dst base c (none) p _ _ _ _ 2 (by decide) _ _ (fun h => absurd rfl h)
        (by cases w <;> (simp only [Cls.encodings, List.any_cons, List.any_nil, Encoding.matches, List.all_nil, Bool.and_true, ldStUoff_fixed', sxOpc]; decide))
        (fun σ h => ldrsh_u_eq σ h w _ _ _) (fun σ bs => ShiftBits.SE_gen σ w.bits 16 (by decide) (by cases w <;> decide) _)
        (uoff_eq .W16 _ hf) (kraken_ldrsh dst base c (none) p)
        (fun hb => by simp [Instr.spBase, Instr.spBase.isSP, hb])
  | some ix =>
    have hno := noOverlap_of _ _ (hne (Option.some_ne_none _))
    cases ix with
    | Pre =>
      simp only [ldStImmEnc] at he
      obtain ⟨hf, rfl⟩ := idx_mem he
      exact nld_matches _ dst base c (some .Pre) p _ _ _ _ 2 (by decide) _ _ (fun _ => hno)
          (by cases w <;> (simp only [Cls.encodings, List.any_cons, List.any_nil, Encoding.matches, List.all_nil, Bool.and_true, ldStIdx_fixed', sxOpc]; decide))
          (fun σ h => ldrsh_pre_eq σ h w _ _ _ hno) (fun σ bs => ShiftBits.SE_gen σ w.bits 16 (by decide) (by cases w <;> decide) _)
          (sext_eq _ hf) (kraken_ldrsh dst base c (some .Pre) p)
          (fun hb => by simp [Instr.spBase, Instr.spBase.isSP, hb])
    | Post =>
      simp only [ldStImmEnc] at he
      obtain ⟨hf, rfl⟩ := idx_mem he
      exact nld_matches _ dst base c (some .Post) p _ _ _ _ 2 (by decide) _ _ (fun _ => hno)
          (by cases w <;> (simp only [Cls.encodings, List.any_cons, List.any_nil, Encoding.matches, List.all_nil, Bool.and_true, ldStIdx_fixed', sxOpc]; decide))
          (fun σ h => ldrsh_post_eq σ h w _ _ _ hno) (fun σ bs => ShiftBits.SE_gen σ w.bits 16 (by decide) (by cases w <;> decide) _)
          (sext_eq _ hf) (kraken_ldrsh dst base c (some .Post) p)
          (fun hb => by simp [Instr.spBase, Instr.spBase.isSP, hb])

theorem ldrsh_needed [Kraken.Labels] {w : RegWidth} (dst : RegOrZr w) (base : RegOrSp .W64) (c : ConstExpr)
    (ix : Option Index) (p : Std.Rco Int64) (e : Enc) (hb : base.base = .SP) (hne : ix ≠ none → sameReg base dst = false)
    (he : e ∈ encode ⟨w, .LDRSH dst ⟨base, .imm ⟨c, ix⟩⟩⟩ (·.interp! p)) :
    SpNeeded ⟨w, .LDRSH dst ⟨base, .imm ⟨c, ix⟩⟩⟩ e p
      (fun s => kA s base c p ix) 2 := by
  simp only [encode] at he
  cases ix with
  | none =>
    simp only [ldStImmEnc] at he
    obtain ⟨hf, rfl⟩ := uoff_mem he
    exact nld_needed _ dst base c (none) p _ _ _ _ 2 (by decide) _ _ (fun h => absurd rfl h)
        (by cases w <;> (simp only [Cls.encodings, List.any_cons, List.any_nil, Encoding.matches, List.all_nil, Bool.and_true, ldStUoff_fixed', sxOpc]; decide))
        (fun σ h => ldrsh_u_eq σ h w _ _ _) (fun σ bs => ShiftBits.SE_gen σ w.bits 16 (by decide) (by cases w <;> decide) _)
        (uoff_eq .W16 _ hf) (kraken_ldrsh dst base c (none) p)
        hb
  | some ix =>
    have hno := noOverlap_of _ _ (hne (Option.some_ne_none _))
    cases ix with
    | Pre =>
      simp only [ldStImmEnc] at he
      obtain ⟨hf, rfl⟩ := idx_mem he
      exact nld_needed _ dst base c (some .Pre) p _ _ _ _ 2 (by decide) _ _ (fun _ => hno)
          (by cases w <;> (simp only [Cls.encodings, List.any_cons, List.any_nil, Encoding.matches, List.all_nil, Bool.and_true, ldStIdx_fixed', sxOpc]; decide))
          (fun σ h => ldrsh_pre_eq σ h w _ _ _ hno) (fun σ bs => ShiftBits.SE_gen σ w.bits 16 (by decide) (by cases w <;> decide) _)
          (sext_eq _ hf) (kraken_ldrsh dst base c (some .Pre) p)
          hb
    | Post =>
      simp only [ldStImmEnc] at he
      obtain ⟨hf, rfl⟩ := idx_mem he
      exact nld_needed _ dst base c (some .Post) p _ _ _ _ 2 (by decide) _ _ (fun _ => hno)
          (by cases w <;> (simp only [Cls.encodings, List.any_cons, List.any_nil, Encoding.matches, List.all_nil, Bool.and_true, ldStIdx_fixed', sxOpc]; decide))
          (fun σ h => ldrsh_post_eq σ h w _ _ _ hno) (fun σ bs => ShiftBits.SE_gen σ w.bits 16 (by decide) (by cases w <;> decide) _)
          (sext_eq _ hf) (kraken_ldrsh dst base c (some .Post) p)
          hb

theorem ldrsh_completes [Kraken.Labels] {w : RegWidth} (dst : RegOrZr w) (base : RegOrSp .W64) (c : ConstExpr)
    (ix : Index) (p : Std.Rco Int64) (hb : base.base ≠ .SP) :
    (KrakenASL.Kraken.run ⟨w, .LDRSH dst ⟨base, .imm ⟨c, some ix⟩⟩⟩ (narrowSt base c p ix) p).All
      (fun st => st.pc = p.upper) := by
  rw [kraken_ldrsh]
  obtain ⟨bs, hbs⟩ := freshMem_load (kA (narrowSt base c p ix) base c p (some ix)) 2 (by decide)
  exact ⟨fun h => absurd h hb, bs, hbs, rfl⟩

theorem ldrsh_undef [Kraken.Labels] {w : RegWidth} (dst : RegOrZr w) (base : RegOrSp .W64) (c : ConstExpr)
    (ix : Index) (p : Std.Rco Int64) (e : Enc) (hov : sameReg base dst = true)
    (he : e ∈ encode ⟨w, .LDRSH dst ⟨base, .imm ⟨c, some ix⟩⟩⟩ (·.interp! p)) (σ : St) (hσ : UndefSt σ) :
    (Arm.run e σ).All (fun _ => False) (fun x => IsUndefined x.1) := by
  obtain ⟨h1, h2⟩ := overlap_of _ _ hov
  simp only [encode] at he
  cases ix with
  | Pre =>
    simp only [ldStImmEnc] at he
    obtain ⟨_, rfl⟩ := idx_mem he
    exact arm_exc _ σ (by cases w <;> (simp only [Cls.encodings, List.any_cons, List.any_nil, Encoding.matches, List.all_nil, Bool.and_true, ldStIdx_fixed', sxOpc]; decide)) _
      (ldrsh_pre_undef { σ with krakenBranched := false } hσ.feat hσ.el hσ.nrw hσ.pc hσ.ld w _ _ _ h1 h2)
  | Post =>
    simp only [ldStImmEnc] at he
    obtain ⟨_, rfl⟩ := idx_mem he
    exact arm_exc _ σ (by cases w <;> (simp only [Cls.encodings, List.any_cons, List.any_nil, Encoding.matches, List.all_nil, Bool.and_true, ldStIdx_fixed', sxOpc]; decide)) _
      (ldrsh_post_undef { σ with krakenBranched := false } hσ.feat hσ.el hσ.nrw hσ.pc hσ.ld w _ _ _ h1 h2)

theorem ldrsh_encode_iff {w : RegWidth} (dst : RegOrZr w) (a : AddrExpr) (val : ConstExpr → Int64) :
    encode ⟨w, .LDRSH dst a⟩ val ≠ [] ↔ (Instr.inScope ⟨w, .LDRSH dst a⟩ && Instr.isEncodable ⟨w, .LDRSH dst a⟩ val) = true := by
  rcases a with ⟨base, ⟨c, ix⟩ | r⟩
  · simp only [encode, Instr.inScope, Instr.isEncodable, Bool.true_and]
    exact immEnc_ne_nil ..
  all_goals first
    | exact iff_of_false (fun h => h rfl) (fun h => Bool.false_ne_true h)
    | (simp only [encode, encodeRegN, Instr.inScope, Instr.inScopeRegN, Instr.isEncodable,
        Instr.isEncodableRegN, ldStRegNEnc, Bool.true_and]
       split <;> simp_all)

theorem ldrsh_matchesASL {w : RegWidth} (dst : RegOrZr w) (a : AddrExpr) (hs : Instr.inScope ⟨w, .LDRSH dst a⟩ = true)
    (hx : Instr.excluded ⟨w, .LDRSH dst a⟩ = false)
    (hreg : ∀ base er, a = ⟨base, .reg er⟩ → MatchesASLAnyPC ⟨w, .LDRSH dst a⟩) : MatchesASLAnyPC ⟨w, .LDRSH dst a⟩ := by
  rcases a with ⟨base, ⟨c, ix⟩ | r⟩
  · have hne : ix ≠ none → sameReg base dst = false := by
      intro hix
      cases ix with
      | none => exact absurd rfl hix
      | some ix => simpa [Instr.excluded, Instr.unpredictable, AddrExpr.wback] using hx
    exact ⟨fun _ p e he => (ldrsh_matches dst base c ix p e hne he).1,
      fun _ _ p e he => (ldrsh_matches dst base c ix p e hne he).2⟩
  all_goals first | exact hreg _ _ rfl | exact absurd hs Bool.false_ne_true

theorem kraken_ldrsw [Kraken.Labels] (dst : RegOrZr .W64) (base : RegOrSp .W64) (c : ConstExpr)
    (ix : Option Index) (p : Std.Rco Int64) (s : MachineData) (post : MachineState → Prop) :
    (KrakenASL.Kraken.run ⟨.W64, .LDRSW dst (.addr ⟨base, .imm ⟨c, ix⟩⟩)⟩ s p).All post ↔
      StackFine s base ∧ ∃ bs, Mem.loadBytes s.dmem (kA s base c p ix) 4 = some bs ∧
        post ⟨{ kS s base c p ix with
          regs := (kS s base c p ix).regs.setRegOrZr dst ((BitVec.ofNat 32 (Nat.ofBytes bs)).signExtend 64) }, p.upper⟩ := by
  simp only [KrakenASL.Kraken.run, Instr.interp, Operation.interp, exec_all, AddrOrLit.interpLoad]
  rw [kraken_aload]
  exact Iff.rfl

theorem ldrsw_matches [Kraken.Labels] (dst : RegOrZr .W64) (base : RegOrSp .W64) (c : ConstExpr)
    (ix : Option Index) (p : Std.Rco Int64) (e : Enc) (hne : ix ≠ none → sameReg base dst = false)
    (he : e ∈ encode ⟨.W64, .LDRSW dst (.addr ⟨base, .imm ⟨c, ix⟩⟩)⟩ (·.interp! p)) :
    SoundForAnyPC ⟨.W64, .LDRSW dst (.addr ⟨base, .imm ⟨c, ix⟩⟩)⟩ e p ∧ CompleteForAnyPC ⟨.W64, .LDRSW dst (.addr ⟨base, .imm ⟨c, ix⟩⟩)⟩ e p := by
  simp only [encode] at he
  cases ix with
  | none =>
    simp only [ldStImmEnc] at he
    obtain ⟨hf, rfl⟩ := uoff_mem he
    exact nld_matches _ dst base c (none) p _ _ _ _ 4 (by decide) _ _ (fun h => absurd rfl h)
        (by simp only [Cls.encodings, List.any_cons, List.any_nil, Encoding.matches, List.all_nil, Bool.and_true, ldStUoff_fixed']; decide)
        (fun σ h => ldrsw_u_eq σ h _ _ _) (fun σ bs => ShiftBits.SE_gen σ 64 32 (by decide) (by decide) _)
        (uoff_eq .W32 _ hf) (kraken_ldrsw dst base c (none) p)
        (fun hb => by simp [Instr.spBase, Instr.spBase.isSP, hb])
  | some ix =>
    have hno := noOverlap_of _ _ (hne (Option.some_ne_none _))
    cases ix with
    | Pre =>
      simp only [ldStImmEnc] at he
      obtain ⟨hf, rfl⟩ := idx_mem he
      exact nld_matches _ dst base c (some .Pre) p _ _ _ _ 4 (by decide) _ _ (fun _ => hno)
          (by simp only [Cls.encodings, List.any_cons, List.any_nil, Encoding.matches, List.all_nil, Bool.and_true, ldStIdx_fixed']; decide)
          (fun σ h => ldrsw_pre_eq σ h _ _ _ hno) (fun σ bs => ShiftBits.SE_gen σ 64 32 (by decide) (by decide) _)
          (sext_eq _ hf) (kraken_ldrsw dst base c (some .Pre) p)
          (fun hb => by simp [Instr.spBase, Instr.spBase.isSP, hb])
    | Post =>
      simp only [ldStImmEnc] at he
      obtain ⟨hf, rfl⟩ := idx_mem he
      exact nld_matches _ dst base c (some .Post) p _ _ _ _ 4 (by decide) _ _ (fun _ => hno)
          (by simp only [Cls.encodings, List.any_cons, List.any_nil, Encoding.matches, List.all_nil, Bool.and_true, ldStIdx_fixed']; decide)
          (fun σ h => ldrsw_post_eq σ h _ _ _ hno) (fun σ bs => ShiftBits.SE_gen σ 64 32 (by decide) (by decide) _)
          (sext_eq _ hf) (kraken_ldrsw dst base c (some .Post) p)
          (fun hb => by simp [Instr.spBase, Instr.spBase.isSP, hb])

theorem ldrsw_needed [Kraken.Labels] (dst : RegOrZr .W64) (base : RegOrSp .W64) (c : ConstExpr)
    (ix : Option Index) (p : Std.Rco Int64) (e : Enc) (hb : base.base = .SP) (hne : ix ≠ none → sameReg base dst = false)
    (he : e ∈ encode ⟨.W64, .LDRSW dst (.addr ⟨base, .imm ⟨c, ix⟩⟩)⟩ (·.interp! p)) :
    SpNeeded ⟨.W64, .LDRSW dst (.addr ⟨base, .imm ⟨c, ix⟩⟩)⟩ e p
      (fun s => kA s base c p ix) 4 := by
  simp only [encode] at he
  cases ix with
  | none =>
    simp only [ldStImmEnc] at he
    obtain ⟨hf, rfl⟩ := uoff_mem he
    exact nld_needed _ dst base c (none) p _ _ _ _ 4 (by decide) _ _ (fun h => absurd rfl h)
        (by simp only [Cls.encodings, List.any_cons, List.any_nil, Encoding.matches, List.all_nil, Bool.and_true, ldStUoff_fixed']; decide)
        (fun σ h => ldrsw_u_eq σ h _ _ _) (fun σ bs => ShiftBits.SE_gen σ 64 32 (by decide) (by decide) _)
        (uoff_eq .W32 _ hf) (kraken_ldrsw dst base c (none) p)
        hb
  | some ix =>
    have hno := noOverlap_of _ _ (hne (Option.some_ne_none _))
    cases ix with
    | Pre =>
      simp only [ldStImmEnc] at he
      obtain ⟨hf, rfl⟩ := idx_mem he
      exact nld_needed _ dst base c (some .Pre) p _ _ _ _ 4 (by decide) _ _ (fun _ => hno)
          (by simp only [Cls.encodings, List.any_cons, List.any_nil, Encoding.matches, List.all_nil, Bool.and_true, ldStIdx_fixed']; decide)
          (fun σ h => ldrsw_pre_eq σ h _ _ _ hno) (fun σ bs => ShiftBits.SE_gen σ 64 32 (by decide) (by decide) _)
          (sext_eq _ hf) (kraken_ldrsw dst base c (some .Pre) p)
          hb
    | Post =>
      simp only [ldStImmEnc] at he
      obtain ⟨hf, rfl⟩ := idx_mem he
      exact nld_needed _ dst base c (some .Post) p _ _ _ _ 4 (by decide) _ _ (fun _ => hno)
          (by simp only [Cls.encodings, List.any_cons, List.any_nil, Encoding.matches, List.all_nil, Bool.and_true, ldStIdx_fixed']; decide)
          (fun σ h => ldrsw_post_eq σ h _ _ _ hno) (fun σ bs => ShiftBits.SE_gen σ 64 32 (by decide) (by decide) _)
          (sext_eq _ hf) (kraken_ldrsw dst base c (some .Post) p)
          hb

theorem ldrsw_completes [Kraken.Labels] (dst : RegOrZr .W64) (base : RegOrSp .W64) (c : ConstExpr)
    (ix : Index) (p : Std.Rco Int64) (hb : base.base ≠ .SP) :
    (KrakenASL.Kraken.run ⟨.W64, .LDRSW dst (.addr ⟨base, .imm ⟨c, some ix⟩⟩)⟩ (narrowSt base c p ix) p).All
      (fun st => st.pc = p.upper) := by
  rw [kraken_ldrsw]
  obtain ⟨bs, hbs⟩ := freshMem_load (kA (narrowSt base c p ix) base c p (some ix)) 4 (by decide)
  exact ⟨fun h => absurd h hb, bs, hbs, rfl⟩

theorem ldrsw_undef [Kraken.Labels] (dst : RegOrZr .W64) (base : RegOrSp .W64) (c : ConstExpr)
    (ix : Index) (p : Std.Rco Int64) (e : Enc) (hov : sameReg base dst = true)
    (he : e ∈ encode ⟨.W64, .LDRSW dst (.addr ⟨base, .imm ⟨c, some ix⟩⟩)⟩ (·.interp! p)) (σ : St) (hσ : UndefSt σ) :
    (Arm.run e σ).All (fun _ => False) (fun x => IsUndefined x.1) := by
  obtain ⟨h1, h2⟩ := overlap_of _ _ hov
  simp only [encode] at he
  cases ix with
  | Pre =>
    simp only [ldStImmEnc] at he
    obtain ⟨_, rfl⟩ := idx_mem he
    exact arm_exc _ σ (by simp only [Cls.encodings, List.any_cons, List.any_nil, Encoding.matches, List.all_nil, Bool.and_true, ldStIdx_fixed']; decide) _
      (ldrsw_pre_undef { σ with krakenBranched := false } hσ.feat hσ.el hσ.nrw hσ.pc hσ.ld _ _ _ h1 h2)
  | Post =>
    simp only [ldStImmEnc] at he
    obtain ⟨_, rfl⟩ := idx_mem he
    exact arm_exc _ σ (by simp only [Cls.encodings, List.any_cons, List.any_nil, Encoding.matches, List.all_nil, Bool.and_true, ldStIdx_fixed']; decide) _
      (ldrsw_post_undef { σ with krakenBranched := false } hσ.feat hσ.el hσ.nrw hσ.pc hσ.ld _ _ _ h1 h2)

theorem ldrsw_encode_iff (dst : RegOrZr .W64) (a : AddrOrLit) (val : ConstExpr → Int64) :
    encode ⟨.W64, .LDRSW dst a⟩ val ≠ [] ↔ (Instr.inScope ⟨.W64, .LDRSW dst a⟩ && Instr.isEncodable ⟨.W64, .LDRSW dst a⟩ val) = true := by
  rcases a with ⟨base, ⟨c, ix⟩ | r⟩ | (⟨l⟩ | e)
  · simp only [encode, Instr.inScope, Instr.isEncodable, Bool.true_and]
    exact immEnc_ne_nil ..
  all_goals first
    | exact iff_of_false (fun h => h rfl) (fun h => Bool.false_ne_true h)
    | (simp only [encode, Instr.inScope, Instr.isEncodable, litEnc, Bool.true_and]
       split <;> simp_all)
    | (simp only [encode, encodeRegN, Instr.inScope, Instr.inScopeRegN, Instr.isEncodable,
        Instr.isEncodableRegN, ldStRegNEnc, Bool.true_and]
       split <;> simp_all)

theorem ldrsw_matchesASL (dst : RegOrZr .W64) (a : AddrOrLit) (hs : Instr.inScope ⟨.W64, .LDRSW dst a⟩ = true)
    (hx : Instr.excluded ⟨.W64, .LDRSW dst a⟩ = false)
    (hlit : ∀ l, a = .lit (.addr l) → MatchesASLAnyPC ⟨.W64, .LDRSW dst a⟩)
    (hreg : ∀ base er, a = .addr ⟨base, .reg er⟩ → MatchesASLAnyPC ⟨.W64, .LDRSW dst a⟩) : MatchesASLAnyPC ⟨.W64, .LDRSW dst a⟩ := by
  rcases a with ⟨base, ⟨c, ix⟩ | r⟩ | (⟨l⟩ | e)
  · have hne : ix ≠ none → sameReg base dst = false := by
      intro hix
      cases ix with
      | none => exact absurd rfl hix
      | some ix => simpa [Instr.excluded, Instr.unpredictable, AddrExpr.wback] using hx
    exact ⟨fun _ p e he => (ldrsw_matches dst base c ix p e hne he).1,
      fun _ _ p e he => (ldrsw_matches dst base c ix p e hne he).2⟩
  all_goals first | exact hlit _ rfl | exact hreg _ _ rfl | exact absurd hs Bool.false_ne_true

end KrakenASL.Proofs.LdrNarrow
