module

public import KrakenASL.Proofs.LdrNarrow
public import KrakenASL.Proofs.Adr
import all Kraken.Mem

/-! # Loads (literal): the spec's step, and Kraken's agreement

`LDR` (both widths) and `LDRSW` from a label (`Literal.addr`). The spec makes the access
descriptor, adds the sign-extended word offset to the PC, and loads (`LdUr.ldTail`); Kraken loads
from the label's address (`Literal.interpLoad`). The encoder's offset is the label minus the
instruction's address (`branchOffset`), so the two addresses agree (`lit_off`). The generic theorem
`lit_matches` proves soundness and completeness from that shape; each operation supplies its class's
run (`*_lit_eq`) and Kraken's step (`kraken_*_lit`). A literal-pool operand (`Literal.pool`) is not
in scope. -/

@[expose] public section

open Kraken.AArch64

namespace KrakenASL.Proofs.LdrLit

open KrakenASL KrakenASL.Spec KrakenASL.Asl KrakenASL.Proofs KrakenASL.Proofs.LdrStr
open KrakenASL.Proofs.LdUr KrakenASL.Proofs.LdrNarrow

theorem fld (opc : BitVec 2) (imm19 : BitVec 19) (rt : BitVec 5) :
    ((litWord opc imm19 rt : BitVec 32) >>> 30).setWidth 2 = opc ∧
    ((litWord opc imm19 rt : BitVec 32) >>> 26).setWidth 1 = 0 ∧
    ((litWord opc imm19 rt : BitVec 32) >>> 5).setWidth 19 = imm19 ∧
    ((litWord opc imm19 rt : BitVec 32) >>> 0).setWidth 5 = rt := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ext i hi <;>
    simp only [litWord, BitVec.getElem_setWidth, BitVec.getLsbD_ushiftRight,
      BitVec.getLsbD_append] <;>
    rcases i with _|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|_|i <;>
    first | omega | simp

/-! ## The spec's side -/

/-- A literal load's run: the access descriptor, then `tail` at the PC plus the offset. -/
def litRun (t : Nat) (off : BitVec 64) (tail : AccessDescriptor → Bits → Spec.M Unit) (σ : St) :
    Outcome (Exn × St) (Unit × St) :=
  ((«CreateAccDescGPR-1» .MemOp_LOAD false false false (t : Int)).run σ).bind fun q =>
    (tail q.1 (σ._PC.add ⟨64, off⟩)).run q.2

theorem slice_lo (opc : BitVec 2) :
    (Bits.slice (⟨2, opc⟩ : Bits) 0 1 : M Bits) = pure ⟨1, opc.setWidth 1⟩ := by
  simp only [Bits.slice]
  rw [ite_eq_left (by decide)]
  rfl

theorem concat21 (imm19 : BitVec 19) :
    ({ w := 19, v := imm19 } : Bits).concat (Bits.lit 2 0) = ⟨21, imm19 ++ 0#2⟩ := rfl

theorem ldr_lit_eq (σ : St) (h : Inv σ) (w : RegWidth) (imm19 : BitVec 19) (rt : BitVec 5) :
    (Cls.run .instr_ldr_lit_gen ⟨32, litWord (litOpc w) imm19 rt⟩).run σ =
      litRun rt.toNat ((imm19 ++ 0#2).signExtend 64)
        (fun a => ldTail (w.bits : Int) (w.bits : Int) (fun _ _ d => pure d) rt.toNat a) σ := by
  obtain ⟨f1, f2, f3, f4⟩ := fld (litOpc w) imm19 rt
  have hel := h.el0
  simp only [Cls.run]
  unfold instr_ldr_lit_gen
  simp only [Int.reduceSub, Int.reduceAdd]
  rw [slice_word _ _ _ (by decide), slice_word _ _ _ (by decide), slice_word _ _ _ (by decide),
    slice_word _ _ _ (by decide)]
  simp only [Int.reduceToNat, f1, f2, f3, f4, pure_bind, hu, slice_lo, concat21]
  cases w <;>
  · simp only [show (shl 4 (Bits.UInt ⟨1, (litOpc .W32).setWidth 1⟩) : M Int) = pure 4 by rfl,
      show (shl 4 (Bits.UInt ⟨1, (litOpc .W64).setWidth 1⟩) : M Int) = pure 8 by rfl,
      pure_bind, Int.reduceMul]
    simp only [bind_run, SE21, Outcome.ok_bind', pc64_run, getThe_run, hel,
      show (!(Bits.eq ⟨2, 0⟩ (Bits.lit 2 0))) = false from rfl]
    unfold litRun
    congr 1

theorem ldrsw_lit_eq (σ : St) (h : Inv σ) (imm19 : BitVec 19) (rt : BitVec 5) :
    (Cls.run .instr_ldrsw_lit ⟨32, litWord 2 imm19 rt⟩).run σ =
      litRun rt.toNat ((imm19 ++ 0#2).signExtend 64)
        (fun a => ldTail 32 64 «SignExtend-1» rt.toNat a) σ := by
  obtain ⟨f1, f2, f3, f4⟩ := fld 2 imm19 rt
  have hel := h.el0
  simp only [Cls.run]
  unfold instr_ldrsw_lit
  simp only [Int.reduceSub, Int.reduceAdd]
  rw [slice_word _ _ _ (by decide), slice_word _ _ _ (by decide), slice_word _ _ _ (by decide),
    slice_word _ _ _ (by decide)]
  simp only [Int.reduceToNat, f1, f2, f3, f4, pure_bind, hu, concat21]
  simp only [bind_run, SE21, Outcome.ok_bind', pc64_run, getThe_run, hel,
    show (!(Bits.eq ⟨2, 0⟩ (Bits.lit 2 0))) = false from rfl]
  unfold litRun
  congr 1

theorem lit_all (σ : St) (h : Inv σ) (kb : Nat) (hk : kb = 1 ∨ kb = 2 ∨ kb = 4 ∨ kb = 8)
    {w : RegWidth} (dst : RegOrZr w) (ext : Int → Int → Bits → Spec.M Bits) (off : BitVec 64)
    (bs : List UInt8) (v : BitVec w.bits) (hpc : σ._PC.w = 64)
    (hl : σ.mem.loadBytes (σ._PC.v.setWidth 64 + off) kb = some bs) (hlow : MemLow σ.mem)
    (he : (ext (w.bits : Int) ((8 * kb : Nat) : Int)
      ⟨8 * kb, BitVec.ofNat (8 * kb) (Nat.ofBytes bs)⟩).run σ = .ok (⟨w.bits, v⟩, σ)) :
    (litRun (zrField dst).toNat off
      (fun a => ldTail ((8 * kb : Nat) : Int) (w.bits : Int) ext (zrField dst).toNat a) σ).All
      (fun q => q.2 = MovWide.wr σ (zrField dst).toNat (v.setWidth 64)) (fun _ => False) := by
  unfold litRun
  rw [Outcome.All_bind]
  refine createAcc1_all σ h _ _ _ _ _ (fun a ha hp => ?_)
  dsimp only
  rw [Adr.add_v _ hpc, ldTail_run σ h kb hk dst ext a ha hp _ bs v hl hlow he]
  exact rfl

theorem lit_bad (σ : St) (h : Inv σ) (kb : Nat) (hk : kb = 1 ∨ kb = 2 ∨ kb = 4 ∨ kb = 8)
    (rs : Int) (ext : Int → Int → Bits → Spec.M Bits) (t : Nat) (off : BitVec 64)
    (hpc : σ._PC.w = 64) (hm : Asl.Mem.mapped σ.mem (σ._PC.v.setWidth 64 + off) kb = false) :
    (litRun t off (fun a => ldTail ((8 * kb : Nat) : Int) rs ext t a) σ).Bad := by
  unfold litRun
  apply Outcome.Bad_bind_right
  apply createAcc1_ex _ h
  intro a ha hp
  dsimp only
  rw [Adr.add_v _ hpc]
  exact ldTail_bad σ h kb hk rs ext t a ha hp _ hm

/-! ## Kraken's side -/

theorem kraken_lit_load [Kraken.Labels] (mw : MemWidth) (l : Label) (s : MachineData)
    (p : Std.Rco Int64) (ret : mw.type → MachineData → Effects) (post : MachineState → Prop) :
    (Literal.interpLoad (w := mw) (.addr ⟨l⟩) s p ret).All post ↔
      ∃ bs, Mem.loadBytes s.dmem (Kraken.label! l).toBitVec mw.bytes = some bs ∧
        (ret (BitVec.ofNat mw.bits (Nat.ofBytes bs)) s).All post := by
  simp only [Literal.interpLoad, MachineData.load_eq, Adr.ofInt_toInt64]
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

theorem kraken_ldr_lit [Kraken.Labels] (w : RegWidth) (dst : RegOrZr w) (l : Label)
    (p : Std.Rco Int64) (s : MachineData) (post : MachineState → Prop) :
    (KrakenASL.Kraken.run ⟨w, .LDR dst (.lit (.addr ⟨l⟩))⟩ s p).All post ↔
      ∃ bs, Mem.loadBytes s.dmem (Kraken.label! l).toBitVec w.bytes = some bs ∧
        post ⟨{ s with regs := s.regs.setRegOrZr dst (BitVec.ofNat w.bits (Nat.ofBytes bs)) },
          p.upper⟩ := by
  simp only [KrakenASL.Kraken.run, Instr.interp, Operation.interp, exec_all, AddrOrLit.interpLoad]
  rw [kraken_lit_load]
  exact Iff.rfl

theorem kraken_ldrsw_lit [Kraken.Labels] (dst : RegOrZr .W64) (l : Label) (p : Std.Rco Int64)
    (s : MachineData) (post : MachineState → Prop) :
    (KrakenASL.Kraken.run ⟨.W64, .LDRSW dst (.lit (.addr ⟨l⟩))⟩ s p).All post ↔
      ∃ bs, Mem.loadBytes s.dmem (Kraken.label! l).toBitVec 4 = some bs ∧
        post ⟨{ s with
          regs := s.regs.setRegOrZr dst ((BitVec.ofNat 32 (Nat.ofBytes bs)).signExtend 64) },
          p.upper⟩ := by
  simp only [KrakenASL.Kraken.run, Instr.interp, Operation.interp, exec_all, AddrOrLit.interpLoad]
  rw [kraken_lit_load]
  exact Iff.rfl

/-! ## Agreement, for any class of the shape -/

/-- The encoded offset added to the instruction's address is the label's. -/
theorem lit_off [Kraken.Labels] (l : Label) (p : Std.Rco Int64)
    (hf : offsetFits 19 (branchOffset (·.interp! p) (.label l)) = true) :
    p.upper = p.lower + 4 → p.lower.toBitVec +
      (offsetField 19 (branchOffset (·.interp! p) (.label l)) ++ 0#2).signExtend 64 =
        (Kraken.label! l).toBitVec := by
  intro hlen
  rw [off_field 19 (by decide) (by decide) _ hf, ← Int64.toBitVec_add, ← target_eq _ p hlen]
  rfl

theorem lit_matches [Kraken.Labels] {w : RegWidth} (i : Instr) (dst : RegOrZr w) (l : Label)
    (p : Std.Rco Int64) (cls : Cls) (word : BitVec 32) (off : BitVec 64) (kb : Nat)
    (hk : kb = 1 ∨ kb = 2 ∨ kb = 4 ∨ kb = 8) (ext : Int → Int → Bits → Spec.M Bits)
    (F : List UInt8 → BitVec w.bits)
    (hmatch : cls.encodings.any (·.matches word) = true)
    (hcls : ∀ σ, Inv σ → (Cls.run cls ⟨32, word⟩).run σ =
      litRun (zrField dst).toNat off
        (fun a => ldTail ((8 * kb : Nat) : Int) (w.bits : Int) ext (zrField dst).toNat a) σ)
    (hext : ∀ σ bs, (ext (w.bits : Int) ((8 * kb : Nat) : Int)
      ⟨8 * kb, BitVec.ofNat (8 * kb) (Nat.ofBytes bs)⟩).run σ = .ok (⟨w.bits, F bs⟩, σ))
    (hoff : p.upper = p.lower + 4 → p.lower.toBitVec + off = (Kraken.label! l).toBitVec)
    (hK : ∀ s post, (KrakenASL.Kraken.run i s p).All post ↔
      ∃ bs, Mem.loadBytes s.dmem (Kraken.label! l).toBitVec kb = some bs ∧
        post ⟨{ s with regs := s.regs.setRegOrZr dst (F bs) }, p.upper⟩) :
    SoundForAnyPC i ⟨cls, word⟩ p ∧ CompleteForAnyPC i ⟨cls, word⟩ p := by
  have setup : ∀ s σ, Setting s p σ →
      Inv { σ with krakenBranched := false } ∧ Rel ⟨s, p.lower⟩ { σ with krakenBranched := false } ∧
      ({ σ with krakenBranched := false } : St)._PC.w = 64 ∧
      ({ σ with krakenBranched := false } : St)._PC.v.setWidth 64 + off =
        (Kraken.label! l).toBitVec := by
    intro s σ hs
    have hrel0 := Branch.rel_kb s _ σ hs.rel
    obtain ⟨hpcv, hpcw⟩ := pc_v s _ _ hrel0
    exact ⟨hs.inv.of_fixed rfl, hrel0, hpcw, by rw [hpcv]; exact hoff hs.len⟩
  have hfin : ∀ (σ : St) (v : BitVec 64),
      { MovWide.wr { σ with krakenBranched := false } (zrField dst).toNat v with
        «_PC» := (MovWide.wr { σ with krakenBranched := false } (zrField dst).toNat v)._PC.add
          (Bits.lit 64 4) } = MovWide.movPost σ (zrField dst).toNat v := by
    intro σ v
    unfold MovWide.movPost MovWide.wr
    split <;> rfl
  have hkb : ∀ (σ : St) (v : BitVec 64),
      (MovWide.wr { σ with krakenBranched := false } (zrField dst).toNat v).krakenBranched = false := by
    intro σ v
    unfold MovWide.wr
    split <;> rfl
  have hrun : ∀ s σ (bs : List UInt8), Setting s p σ →
      Mem.loadBytes s.dmem (Kraken.label! l).toBitVec kb = some bs →
      (Arm.run ⟨cls, word⟩ σ).All
        (fun q => q.2 = MovWide.movPost σ (zrField dst).toNat ((F bs).setWidth 64)) (fun _ => False) := by
    intro s σ bs hs hbs
    obtain ⟨hi0, hrel0, hpc0, hadd⟩ := setup s σ hs
    have hl : ({ σ with krakenBranched := false } : St).mem.loadBytes
        (({ σ with krakenBranched := false } : St)._PC.v.setWidth 64 + off) kb = some bs := by
      rw [hadd, hrel0.mem]; exact hbs
    have h1 := lit_all _ hi0 kb hk dst ext off bs (F bs) hpc0 hl hrel0.memLowσ (hext _ bs)
    rw [← hcls _ hi0] at h1
    exact arm_all ⟨cls, word⟩ σ _ _ hmatch (hkb σ _) (hfin σ _) h1
  refine ⟨fun s σ post hs hk => ?_, fun s σ post hs harm => ?_⟩
  · rw [hK] at hk
    obtain ⟨bs, hbs, hpost⟩ := hk
    refine Outcome.All_mono _ (fun q hq => ?_) (fun _ h => h) (hrun s σ bs hs hbs)
    obtain ⟨_, σ'⟩ := q
    simp only at hq
    subst hq
    obtain ⟨hi, hf, hfr⟩ := MovWide.inv_post σ _ _ hs.inv
    exact ⟨hi, hf, hfr, _, MovWide.rel_post s p.lower p.upper σ hs.rel dst _ (by rw [hs.len]; simp), hpost⟩
  · rw [hK]
    obtain ⟨hi0, hrel0, hpc0, hadd⟩ := setup s σ hs.toSetting
    obtain ⟨bs, hbs⟩ : ∃ bs, Mem.loadBytes s.dmem (Kraken.label! l).toBitVec kb = some bs := by
      cases hmap : Asl.Mem.mapped ({ σ with krakenBranched := false } : St).mem
          (({ σ with krakenBranched := false } : St)._PC.v.setWidth 64 + off) kb
      · exfalso
        apply Outcome.not_All_of_Bad _ (arm_bad _ σ hmatch ?_) harm
        rw [hcls _ hi0]
        exact lit_bad _ hi0 kb hk _ ext _ _ hpc0 hmap
      · obtain ⟨bs, hb⟩ := loadBytes_of_mapped hmap
        rw [hadd, hrel0.mem] at hb
        exact ⟨bs, hb⟩
    refine ⟨bs, hbs, ?_⟩
    obtain ⟨q, hq, hq'⟩ := Outcome.exists_of_All_All _ (hrun s σ bs hs.toSetting hbs) harm
    obtain ⟨_, σ'⟩ := q
    simp only at hq'
    subst hq'
    exact hq _ (MovWide.rel_post s p.lower p.upper σ hs.rel dst _ (by rw [hs.len]; simp))

/-! ## Each operation -/

theorem lit_mem {cls : Cls} {opc : BitVec 2} {rt : BitVec 5} {val : ConstExpr → Int64} {l : Label}
    {e : Enc} (he : e ∈ litEnc cls opc rt val l) :
    offsetFits 19 (branchOffset val (.label l)) = true ∧
      e = ⟨cls, litWord opc (offsetField 19 (branchOffset val (.label l))) rt⟩ := by
  unfold litEnc at he
  split at he
  · exact ⟨‹_›, List.mem_singleton.mp he⟩
  · simp at he

theorem ldr_lit_matches [Kraken.Labels] (w : RegWidth) (dst : RegOrZr w) (l : Label)
    (p : Std.Rco Int64) (e : Enc) (he : e ∈ encode ⟨w, .LDR dst (.lit (.addr ⟨l⟩))⟩ (·.interp! p)) :
    SoundForAnyPC ⟨w, .LDR dst (.lit (.addr ⟨l⟩))⟩ e p ∧ CompleteForAnyPC ⟨w, .LDR dst (.lit (.addr ⟨l⟩))⟩ e p := by
  simp only [encode] at he
  obtain ⟨hf, rfl⟩ := lit_mem he
  cases w
  · exact lit_matches _ dst l p _ _ _ 4 (by decide) _ (fun bs => BitVec.ofNat 32 (Nat.ofBytes bs))
      (by simp only [Cls.encodings, List.any_cons, List.any_nil, Encoding.matches, List.all_nil, Bool.and_true, lit_fixed]; decide)
      (fun σ h => ldr_lit_eq σ h .W32 _ _) (fun σ bs => rfl) (lit_off l p hf)
      (kraken_ldr_lit .W32 dst l p)
  · exact lit_matches _ dst l p _ _ _ 8 (by decide) _ (fun bs => BitVec.ofNat 64 (Nat.ofBytes bs))
      (by simp only [Cls.encodings, List.any_cons, List.any_nil, Encoding.matches, List.all_nil, Bool.and_true, lit_fixed]; decide)
      (fun σ h => ldr_lit_eq σ h .W64 _ _) (fun σ bs => rfl) (lit_off l p hf)
      (kraken_ldr_lit .W64 dst l p)

theorem ldrsw_lit_matches [Kraken.Labels] (dst : RegOrZr .W64) (l : Label) (p : Std.Rco Int64)
    (e : Enc) (he : e ∈ encode ⟨.W64, .LDRSW dst (.lit (.addr ⟨l⟩))⟩ (·.interp! p)) :
    SoundForAnyPC ⟨.W64, .LDRSW dst (.lit (.addr ⟨l⟩))⟩ e p ∧
      CompleteForAnyPC ⟨.W64, .LDRSW dst (.lit (.addr ⟨l⟩))⟩ e p := by
  simp only [encode] at he
  obtain ⟨hf, rfl⟩ := lit_mem he
  exact lit_matches _ dst l p _ _ _ 4 (by decide) _
    (fun bs => (BitVec.ofNat 32 (Nat.ofBytes bs)).signExtend 64)
    (by simp only [Cls.encodings, List.any_cons, List.any_nil, Encoding.matches, List.all_nil, Bool.and_true, lit_fixed]; decide)
    (fun σ h => ldrsw_lit_eq σ h _ _) (fun σ bs => ShiftBits.SE_gen σ 64 32 (by decide) (by decide) _)
    (lit_off l p hf) (kraken_ldrsw_lit dst l p)

theorem ldr_lit_matchesASL (w : RegWidth) (dst : RegOrZr w) (l : LitAddrExpr) :
    MatchesASLAnyPC ⟨w, .LDR dst (.lit (.addr l))⟩ :=
  ⟨fun _ p e he => (ldr_lit_matches w dst l.label p e he).1,
    fun _ _ p e he => (ldr_lit_matches w dst l.label p e he).2⟩

theorem ldrsw_lit_matchesASL (dst : RegOrZr .W64) (l : LitAddrExpr) :
    MatchesASLAnyPC ⟨.W64, .LDRSW dst (.lit (.addr l))⟩ :=
  ⟨fun _ p e he => (ldrsw_lit_matches dst l.label p e he).1,
    fun _ _ p e he => (ldrsw_lit_matches dst l.label p e he).2⟩

end KrakenASL.Proofs.LdrLit
