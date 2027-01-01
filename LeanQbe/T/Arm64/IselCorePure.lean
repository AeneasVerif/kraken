/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Arm64.IselPure
public import LeanQbe.T.Arm64.IselLemmas1
import LeanQbe.T.IselStepAttr

/-!
# AArch64 Core Emitter Purity Lemmas (`Arm64.IselCorePure`)

Purity (`isPureInstr` / `isPureUnscaledAddr`) and non-pair-memory (`isPairMemDir = false`)
proofs for the `A2-CORE` emitters:
1. Unscaled offset loads/stores (`armUnscaledAddr?`, `armLoadDirI`, `armStoreDirI`,
   `armLoadSextDirI`).
2. Large-immediate `CCMP`/`CCMN` (`armCcmpImmIns?`).
3. Staged 3-chunk 64-bit constant materialization (`armMovImm3Chunk?`, `armMovImm3I`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Arm64

open Kraken.AArch64

public section

open LeanQbe.T

theorem armMovImm3Chunk?_isPure {d : XReg} {c : BitVec 64} {is : List Instr}
    (h : armMovImm3Chunk? d c = some is) :
    is.length ≤ 3 ∧ ∀ i ∈ is, isPureInstr i = true := by
  delta armMovImm3Chunk? at h
  split at h
  · cases h
    refine ⟨by simp, fun i hi => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl <;> rfl
  · split at h
    · cases h
      refine ⟨by simp, fun i hi => ?_⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl | rfl <;> rfl
    · cases h

theorem armMovImm3I_isPure (d : XReg) (c : BitVec 64) :
    (armMovImm3I d c).length ≤ 3 ∧ ∀ i ∈ armMovImm3I d c, isPureInstr i = true := by
  delta armMovImm3I
  repeat' (first
    | (refine ⟨by simp, fun i hi => ?_⟩
       simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
       rcases hi with rfl | rfl | rfl <;> rfl)
    | split)

theorem armMovImm3I_noPair (d : XReg) (c : BitVec 64) :
    ∀ i ∈ armMovImm3I d c, isPairMemDir (.instr i) = false := by
  delta armMovImm3I
  repeat' (first
    | (intro i hi
       simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
       rcases hi with rfl | rfl | rfl <;> rfl)
    | split)

/-! ## Staged 3-Chunk 64-Bit Constant Materialization Semantics (`armMovImm3_wp`) -/

theorem armMovImm3_wp [Host] (d : XReg) (c : BitVec 64) (s : MachineData) :
    _root_.Program.wp (emitClean (armMovImm3I d c))
      (fun s' => s' = wr s d c) (fun _ _ => False) s := by
  delta armMovImm3I
  split
  · rename_i hc0; have hcz := beq_iff_eq.mp hc0; subst hcz
    simp only [emitClean_cons, emitClean_nil, armMovzI]
    isel_step; · decide
    simp
  · split
    · rename_i hcm1; have hcm := beq_iff_eq.mp hcm1; subst hcm
      simp only [emitClean_cons, emitClean_nil, armMovnI]
      isel_step; · decide
      simp
    · split
      · rename_i k sh h1; obtain ⟨hk, heq⟩ := armMovz1_eq h1
        simp only [emitClean_cons, emitClean_nil, armMovzI]
        isel_step; · exact hk
        simp [heq]
      · split
        · rename_i k sh h1; obtain ⟨hk, heq⟩ := armMovz1_eq h1
          simp only [emitClean_cons, emitClean_nil, armMovnI]
          isel_step; · exact hk
          rw [heq, BitVec.not_not]
        · split
          · simp only [emitClean_cons, emitClean_nil]
            isel_steps; rfl
          · split
            · rename_i k1 sh1 k2 sh2 h2; obtain ⟨hk1, hk2, heq⟩ := armMovz2_eq h2
              simp only [emitClean_cons, emitClean_nil, armMovzI, armMovkI]
              repeat (isel_step; try assumption)
              simp only [Reg64s.getXReg_setXReg_same, UInt64.toBitVec_ofBitVec, wr_wr_same, heq]
            · rename_i k1 sh1 k2 sh2 k3 sh3 h3; obtain ⟨hk1, hk2, hk3, heq⟩ := armMovz3_eq h3
              simp only [emitClean_cons, emitClean_nil, armMovzI, armMovkI]
              repeat (isel_step; try assumption)
              simp only [Reg64s.getXReg_setXReg_same, UInt64.toBitVec_ofBitVec, wr_wr_same, heq]
            · split
              · rename_i k1 sh1 k2 sh2 h2; obtain ⟨hk1, hk2, heq⟩ := armMovz2_eq h2
                have hk2' : k2 ^^^ 0xFFFF < 65536 := by
                  rw [← Nat.mod_eq_of_lt hk2]
                  exact Nat.xor_lt_two_pow (n := 16) (Nat.mod_lt k2 (by decide)) (by decide)
                simp only [emitClean_cons, emitClean_nil, armMovnI, armMovkI]
                repeat (isel_step; try assumption)
                simp only [Reg64s.getXReg_setXReg_same, UInt64.toBitVec_ofBitVec, wr_wr_same]
                rw [movk_not_step _ hk2, heq, BitVec.not_not]
              · rename_i k1 sh1 k2 sh2 k3 sh3 h3; obtain ⟨hk1, hk2, hk3, heq⟩ := armMovz3_eq h3
                have hk2' : k2 ^^^ 0xFFFF < 65536 := by
                  rw [← Nat.mod_eq_of_lt hk2]
                  exact Nat.xor_lt_two_pow (n := 16) (Nat.mod_lt k2 (by decide)) (by decide)
                have hk3' : k3 ^^^ 0xFFFF < 65536 := by
                  rw [← Nat.mod_eq_of_lt hk3]
                  exact Nat.xor_lt_two_pow (n := 16) (Nat.mod_lt k3 (by decide)) (by decide)
                simp only [emitClean_cons, emitClean_nil, armMovnI, armMovkI]
                repeat (isel_step; try assumption)
                simp only [Reg64s.getXReg_setXReg_same, UInt64.toBitVec_ofBitVec, wr_wr_same]
                rw [movk_not_step _ hk2, movk_not_step _ hk3, heq, BitVec.not_not]
              · simp only [emitClean_cons, emitClean_nil, armIselLdrPoolBvI]
                exact armLdrPoolBv_wp d c s

/-! ## Scratch-Aware Load/Store & `testOp` `NoLab` Theorems -/

theorem armLoadScr_noLab {scr : List (Reg × BitVec 64)} {t : Ty} {rd : Reg} {a : AddrArg Reg}
    {c : List Directive} {clob : FlagMask} {scrOut : List (Reg × BitVec 64)}
    (hc : armLoadScr scr t rd a = some (c, clob, scrOut)) (l : Sym) :
    Kraken.Directive.label l ∉ c := by nolab_auto

theorem armLoadZextIdxScr_noLab {scr : List (Reg × BitVec 64)} {t : Ty} {rd base idx : Reg}
    {sc : AddrScale} {disp : Int64} {c : List Directive} {clob : FlagMask}
    {scrOut : List (Reg × BitVec 64)} (hc : armLoadZextIdxScr scr t rd base idx sc disp =
      some (c, clob, scrOut)) (l : Sym) :
    Kraken.Directive.label l ∉ c := by nolab_auto

theorem armStoreScr_noLab {scr : List (Reg × BitVec 64)} {t : Ty}
    {pa : PArg Reg Empty ArmCond t} {a : AddrArg Reg} {c : List Directive} {clob : FlagMask}
    {scrOut : List (Reg × BitVec 64)} (hc : armStoreScr scr t pa a = some (c, clob, scrOut))
    (l : Sym) : Kraken.Directive.label l ∉ c := by nolab_auto

theorem armStoreZextIdxScr_noLab {scr : List (Reg × BitVec 64)} {t : Ty}
    {pa : PArg Reg Empty ArmCond t} {base idx : Reg} {sc : AddrScale} {disp : Int64}
    {c : List Directive} {clob : FlagMask} {scrOut : List (Reg × BitVec 64)}
    (hc : armStoreZextIdxScr scr t pa base idx sc disp = some (c, clob, scrOut)) (l : Sym) :
    Kraken.Directive.label l ∉ c := by nolab_auto

theorem armLoadAddrScr_noLab {scr sa} {t : Ty} {rd : Reg} {a : AddrArg Reg} {c clob scrOut saOut}
    (hc : armLoadAddrScr scr sa t rd a = some (c, clob, scrOut, saOut)) (l : Sym) :
    Kraken.Directive.label l ∉ c := by nolab_auto

theorem armLoadZextIdxAddrScr_noLab {scr sa} {t : Ty} {rd base idx : Reg} {sc : AddrScale}
    {disp : Int64} {c clob scrOut saOut}
    (hc : armLoadZextIdxAddrScr scr sa t rd base idx sc disp = some (c, clob, scrOut, saOut))
    (l : Sym) : Kraken.Directive.label l ∉ c := by nolab_auto

theorem armStoreAddrScr_noLab {scr sa} {t : Ty} {pa : PArg Reg Empty ArmCond t} {a : AddrArg Reg}
    {c clob scrOut saOut} (hc : armStoreAddrScr scr sa t pa a = some (c, clob, scrOut, saOut))
    (l : Sym) : Kraken.Directive.label l ∉ c := by nolab_auto

theorem armStoreZextIdxAddrScr_noLab {scr sa} {t : Ty} {pa : PArg Reg Empty ArmCond t}
    {base idx : Reg} {sc : AddrScale} {disp : Int64} {c clob scrOut saOut}
    (hc : armStoreZextIdxAddrScr scr sa t pa base idx sc disp = some (c, clob, scrOut, saOut))
    (l : Sym) : Kraken.Directive.label l ∉ c := by nolab_auto

theorem armLoadSextAddrScr_noLab {scr sa} {m n : Nat} {rd : Reg} {a : AddrArg Reg}
    {c clob scrOut saOut}
    (hc : armLoadSextAddrScr scr sa m n rd a = some (c, clob, scrOut, saOut)) (l : Sym) :
    Kraken.Directive.label l ∉ c := by nolab_auto

theorem armLoadSextZextIdxAddrScr_noLab {scr sa} {m n : Nat} {rd base idx : Reg} {sc : AddrScale}
    {disp : Int64} {c clob scrOut saOut}
    (hc : armLoadSextZextIdxAddrScr scr sa m n rd base idx sc disp = some (c, clob, scrOut, saOut))
    (l : Sym) : Kraken.Directive.label l ∉ c := by nolab_auto

theorem armTestOp_noLab {w : Nat} {neg : Bool}
    {pa pb : PArg Reg Empty ArmCond (.bits w)} {pd : PDst Reg Empty ArmCond .bool}
    {c : List Directive} {clob : FlagMask}
    (hc : armGpr.testOp w neg pa pb pd = some (c, clob)) (l : Sym) :
    Kraken.Directive.label l ∉ c := by nolab_auto

/-! ## Atomic Pure-Instruction, Address, Load/Store & Core `PureIns`/`PureB`/`NonPair` Lemmas -/

theorem armImm12?_pure {n : Nat} {c : BitVec n} {ei : ExtOrImmReg}
    (h : armImm12? c = some ei) : isPureExtOrImm ei = true := by
  dsimp only [armImm12?] at h
  by_cases h1 : Nat.blt c.toNat 4096 = true
  · simp only [h1, ↓reduceIte, Option.some.injEq] at h; subst h; rfl
  · simp only [h1, Bool.false_eq_true, ↓reduceIte] at h
    by_cases h2 : (Nat.blt c.toNat 16777216 && (c.toNat % 4096 == 0)) = true
    · simp only [h2, ↓reduceIte, Option.some.injEq] at h; subst h; rfl
    · simp only [h2, Bool.false_eq_true, ↓reduceIte] at h; cases h

theorem armAddSubImmI?_pure {n : Nat} {isSub : Bool} {w : RegWidth} {d rx : XReg}
    {c : BitVec n} {ins : Instr} (h : armAddSubImmI? isSub w d rx c = some ins) :
    isPureInstr ins = true := by
  dsimp only [armAddSubImmI?] at h
  cases h1 : armImm12? c with
  | some ei =>
    simp only [h1, Option.some.injEq] at h; subst h
    have := armImm12?_pure h1; cases isSub <;> exact this
  | none =>
    simp only [h1] at h
    cases h2 : armImm12? (-c) with
    | none => simp [h2] at h
    | some ei =>
      simp only [h2, Option.some.injEq] at h; subst h
      have := armImm12?_pure h2; cases isSub <;> exact this

theorem armAddSubImmFlagsI?_pure {n : Nat} {isSub : Bool} {w : RegWidth} {d rx : XReg}
    {c : BitVec n} {ins : Instr} (h : armAddSubImmFlagsI? isSub w d rx c = some ins) :
    isPureInstr ins = true := by
  dsimp only [armAddSubImmFlagsI?] at h
  cases h1 : armImm12? c with
  | some ei =>
    simp only [h1, Option.some.injEq] at h; subst h
    have := armImm12?_pure h1; cases isSub <;> exact this
  | none =>
    simp only [h1] at h
    cases h2 : armImm12? (-c) with
    | none => simp [h2] at h
    | some ei =>
      simp only [h2, Option.some.injEq] at h; subst h
      have := armImm12?_pure h2; cases isSub <;> exact this

theorem armCmpImmIns?_pure {m : Nat} {w : RegWidth} {rx : XReg} {imm : BitVec m}
    {is : List Instr} (h : armCmpImmIns? w rx imm = some is) : PureIns 1 is := by
  dsimp only [armCmpImmIns?] at h
  cases h1 : armImm12? imm with
  | some ei =>
    simp only [h1, Option.some.injEq] at h; subst h; exact PureIns.single (armImm12?_pure h1)
  | none =>
    simp only [h1] at h
    by_cases h0 : (imm == 0#m) = true
    · simp only [h0, ↓reduceIte] at h; cases h
    · simp only [h0, Bool.false_eq_true, ↓reduceIte] at h
      cases h2 : armImm12? (-imm) with
      | none => simp [h2] at h
      | some ei =>
        simp only [h2, Option.some.injEq] at h; subst h
        exact PureIns.single (armImm12?_pure h2)

theorem armMovImmI_pure (d : XReg) (c : BitVec 64) : PureIns 4 (armMovImmI d c) := by
  dsimp only [armMovImmI]
  repeat' (first
    | exact (PureIns.single rfl).mono (by omega)
    | exact (PureIns.two rfl rfl).mono (by omega)
    | exact PureIns.cons rfl (PureIns.cons rfl (PureIns.two rfl rfl))
    | (rename_i h; obtain ⟨_, _, _, _, rfl, _⟩ := armMovImmOrrMovk1_spec h
       exact (PureIns.two rfl rfl).mono (by omega))
    | (rename_i h; have h3 := armMovImm3Chunk?_isPure h; exact ⟨by omega, h3.2⟩)
    | (rename_i h; obtain ⟨_, _, _, _, _, _, _, rfl, _⟩ := armMovImmOrrMovk2_spec h
       exact (PureIns.cons rfl (PureIns.two rfl rfl)).mono (by omega))
    | split)

theorem armMovImmScr_pure (scr : List (Reg × BitVec 64)) (tmp : XReg) (c64 : BitVec 64) :
    PureIns 4 (armMovImmScr scr tmp c64).1 := by
  dsimp only [armMovImmScr]
  split
  · exact PureIns.nil
  · exact armMovImmI_pure tmp c64

theorem armArgInScr_pure {scr : List (Reg × BitVec 64)} {tmp : XReg} {n : Nat}
    {pa : PArg Reg Empty ArmCond (.bits n)} {is : List Instr} {x : XReg}
    {scr' : List (Reg × BitVec 64)} (h : armArgInScr scr tmp pa = some (is, x, scr')) :
    PureIns 4 is := by
  cases pa with
  | vec v => exact v.elim
  | gpr r => cases r with | SP => cases h | reg _ => cases h; exact PureIns.nil
  | imm c => cases h; exact armMovImmScr_pure scr tmp (c.setWidth 64)

theorem armArgInScr_pure_fst {scr : List (Reg × BitVec 64)} {tmp : XReg} {n : Nat}
    {pa : PArg Reg Empty ArmCond (.bits n)} {p : List Instr × XReg × List (Reg × BitVec 64)}
    (h : armArgInScr scr tmp pa = some p) : PureIns 4 p.1 := by
  rcases p with ⟨_, _, _⟩; exact armArgInScr_pure h

theorem armArgInIns_pure {n : Nat} {tmp : XReg}
    {pa : PArg Reg Empty ArmCond (.bits n)} {is : List Instr} {x : XReg}
    (h : armArgInIns tmp pa = some (is, x)) : PureIns 4 is := by
  rcases Option.map_eq_some_iff.mp h with ⟨⟨_, _, _⟩, h1, h2⟩
  cases h2; exact armArgInScr_pure h1

theorem armArgInIns_pure_fst {n : Nat} {tmp : XReg}
    {pa : PArg Reg Empty ArmCond (.bits n)} {p : List Instr × XReg}
    (h : armArgInIns tmp pa = some p) : PureIns 4 p.1 := by
  rcases p with ⟨_, _⟩; exact armArgInIns_pure h

theorem armBoolArgInIns_pure {tmp : XReg} {pa : PArg Reg Empty ArmCond .bool}
    {is : List Instr} {x : XReg} (h : armBoolArgInIns tmp pa = some (is, x)) : PureIns 4 is := by
  cases pa with
  | vec v => exact v.elim
  | gpr r => cases r with | SP => cases h | reg _ => cases h; exact PureIns.nil
  | imm b => cases h; exact armMovImmI_pure tmp (BitVec.ofNat 64 b.toNat)
  | flag _ => cases h; exact (PureIns.single rfl).mono (by omega)

theorem armBoolArgInIns_pure_fst {tmp : XReg} {pa : PArg Reg Empty ArmCond .bool}
    {p : List Instr × XReg} (h : armBoolArgInIns tmp pa = some p) : PureIns 4 p.1 := by
  rcases p with ⟨_, _⟩; exact armBoolArgInIns_pure h

theorem armCset64I_pure (d : XReg) (c : ArmCond) :
    isPureInstr (armCset64I d c) = true := rfl

theorem armExt32I_pure (signed : Bool) (w : Nat) (d s : XReg) :
    isPureInstr (armExt32I signed w d s) = true := by
  dsimp only [armExt32I]
  repeat (first | rfl | (split <;> try (cases signed <;> rfl)))

theorem armBinDirI_pure (k : ArmBinK) (w : RegWidth) (d ra rb : XReg) :
    isPureInstr (armBinDirI k w d ra rb) = true := by
  cases k <;> rfl

theorem armLogicImmDirI_pure {k : ArmBinK} {w : RegWidth} {d ra : XReg} {imm : Int64}
    {ins : Instr} (h : armLogicImmDirI k w d ra imm = some ins) : isPureInstr ins = true := by
  cases k with
  | and | or | xor => cases h; rfl
  | add | sub | mul => cases h

theorem armCcmpImm5?_pure {m : Nat} {w : RegWidth} {rx : XReg} {cb : BitVec m}
    {nzcv : Nat} {cond : ArmCond} {ins : Instr}
    (h : armCcmpImm5? w rx cb nzcv cond = some ins) : isPureInstr ins = true := by
  dsimp only [armCcmpImm5?] at h
  split at h
  · cases h; rfl
  · split at h <;> cases h; rfl

theorem armCcmpImmIns?_isPure {n : Nat} {w : RegWidth} {rx : XReg} {imm : BitVec n}
    {nzcv : Nat} {ccExec : ArmCond} {is : List Instr}
    (h : armCcmpImmIns? w rx imm nzcv ccExec = some is) :
    is.length ≤ 5 ∧ ∀ i ∈ is, isPureInstr i = true := by
  dsimp only [armCcmpImmIns?] at h
  cases h5 : armCcmpImm5? w rx imm nzcv ccExec with
  | some ins =>
    simp only [h5, Option.some.injEq] at h; subst h
    refine ⟨by simp, fun i hi => ?_⟩
    simp only [List.mem_singleton] at hi; subst hi
    exact armCcmpImm5?_pure h5
  | none =>
    simp only [h5] at h
    split at h
    · cases h
    · cases h
      have hm := armMovImmI_pure .X17 (imm.setWidth 64)
      refine ⟨by simp [List.length_append]; have := hm.1; omega, fun i hi => ?_⟩
      simp only [List.mem_append, List.mem_singleton] at hi
      rcases hi with hi | rfl
      · exact hm.2 i hi
      · rfl

theorem armUnscaledAddr?_pure {scale : Nat} {addr : AddrExpr} {u : UnscaledAddrExpr}
    (h : armUnscaledAddr? scale addr = some u) : isPureUnscaledAddr u = true := by
  delta armUnscaledAddr? at h
  rcases addr with ⟨base, off⟩
  cases off with
  | reg _ => cases h
  | imm im =>
    rcases im with ⟨imm, idx⟩
    cases imm with
    | int64 v =>
      cases idx with
      | none =>
        dsimp only at h
        split at h
        · cases h; rfl
        · cases h
      | some _ => cases h
    | _ => cases h

theorem armLoadDirI_isPure {t : Ty} {d : XReg} {addr : AddrExpr} {ins : Instr}
    (ha : isPureAddrExpr addr = true) (h : armLoadDirI t d addr = some ins) :
    isPureInstr ins = true := by
  dsimp only [armLoadDirI] at h
  split at h
  · cases hu : armUnscaledAddr? 1 addr <;> rw [hu] at h <;> cases h
    · exact ha
    · exact armUnscaledAddr?_pure hu
  · cases hu : armUnscaledAddr? 1 addr <;> rw [hu] at h <;> cases h
    · exact ha
    · exact armUnscaledAddr?_pure hu
  · cases hu : armUnscaledAddr? 2 addr <;> rw [hu] at h <;> cases h
    · exact ha
    · exact armUnscaledAddr?_pure hu
  · cases hu : armUnscaledAddr? 4 addr <;> rw [hu] at h <;> cases h
    · dsimp only [isPureInstr, isPureOp, isPureAddrOrLit]; exact ha
    · exact armUnscaledAddr?_pure hu
  · cases hu : armUnscaledAddr? 8 addr <;> rw [hu] at h <;> cases h
    · dsimp only [isPureInstr, isPureOp, isPureAddrOrLit]; exact ha
    · exact armUnscaledAddr?_pure hu
  · cases h

theorem armStoreDirI_isPure {t : Ty} {s : XRegOrXzr} {addr : AddrExpr} {ins : Instr}
    (ha : isPureAddrExpr addr = true) (h : armStoreDirI t s addr = some ins) :
    isPureInstr ins = true := by
  dsimp only [armStoreDirI] at h
  split at h
  · cases hu : armUnscaledAddr? 1 addr <;> rw [hu] at h <;> cases h
    · exact ha
    · exact armUnscaledAddr?_pure hu
  · cases hu : armUnscaledAddr? 1 addr <;> rw [hu] at h <;> cases h
    · exact ha
    · exact armUnscaledAddr?_pure hu
  · cases hu : armUnscaledAddr? 2 addr <;> rw [hu] at h <;> cases h
    · exact ha
    · exact armUnscaledAddr?_pure hu
  · cases hu : armUnscaledAddr? 4 addr <;> rw [hu] at h <;> cases h
    · exact ha
    · exact armUnscaledAddr?_pure hu
  · cases hu : armUnscaledAddr? 8 addr <;> rw [hu] at h <;> cases h
    · exact ha
    · exact armUnscaledAddr?_pure hu
  · cases h

theorem armLoadSextDirI_isPure {m : Nat} {d : XReg} {addr : AddrExpr} {ins : Instr}
    (ha : isPureAddrExpr addr = true) (h : armLoadSextDirI m d addr = some ins) :
    isPureInstr ins = true := by
  delta armLoadSextDirI at h
  split at h
  · cases hu : armUnscaledAddr? 1 addr <;> rw [hu] at h <;> cases h
    · exact ha
    · exact armUnscaledAddr?_pure hu
  · cases hu : armUnscaledAddr? 2 addr <;> rw [hu] at h <;> cases h
    · exact ha
    · exact armUnscaledAddr?_pure hu
  · cases hu : armUnscaledAddr? 4 addr <;> rw [hu] at h <;> cases h
    · dsimp only [isPureInstr, isPureOp, isPureAddrOrLit]; exact ha
    · exact armUnscaledAddr?_pure hu
  · cases h

theorem armLoadDirI_pure {t : Ty} {d : XReg} {addr : AddrExpr} {ins : Instr}
    (ha : isPureAddrExpr addr = true) (h : armLoadDirI t d addr = some ins) :
    isPureInstr ins = true :=
  armLoadDirI_isPure ha h

theorem armStoreDirI_pure {t : Ty} {s : XRegOrXzr} {addr : AddrExpr} {ins : Instr}
    (ha : isPureAddrExpr addr = true) (h : armStoreDirI t s addr = some ins) :
    isPureInstr ins = true :=
  armStoreDirI_isPure ha h

theorem armLoadSextDirI_pure {m : Nat} {d : XReg} {addr : AddrExpr} {ins : Instr}
    (ha : isPureAddrExpr addr = true) (h : armLoadSextDirI m d addr = some ins) :
    isPureInstr ins = true :=
  armLoadSextDirI_isPure ha h

private theorem armSetupIdxDispAddrScr_pure (scr : List (Reg × BitVec 64))
    (sa : Option (ScrAddr Reg)) (zextIdx : Bool) (scale : Nat) (rb ri : XReg)
    (sc : AddrScale) (disp : Int64) :
    let r := armSetupIdxDispAddrScr scr sa zextIdx scale rb ri sc disp
    PureIns 1 r.1 ∧ isPureAddrExpr r.2.1 = true := by
  delta armSetupIdxDispAddrScr
  dsimp +zetaHave only
  split
  · exact ⟨PureIns.nil, rfl⟩
  · split
    · exact ⟨PureIns.nil, rfl⟩
    · split
      · split
        · exact ⟨PureIns.nil, rfl⟩
        · refine ⟨PureIns.single ?_, rfl⟩; cases zextIdx <;> rfl
      · split
        · split
          · exact ⟨PureIns.nil, rfl⟩
          · exact ⟨PureIns.single (armAddSubImmI?_pure ‹_›), rfl⟩
        · exact ⟨PureIns.nil, rfl⟩

theorem armSetupAddrScr2_pure (scr : List (Reg × BitVec 64)) (sa : Option (ScrAddr Reg))
    (scale : Nat) (a : AddrArg Reg) :
    let r := armSetupAddrScr2 scr sa scale a
    PureIns 5 r.1 ∧ isPureAddrExpr r.2.1 = true := by
  cases a with
  | imm addr => exact ⟨(armMovImmScr_pure scr .X16 addr).mono (by omega), rfl⟩
  | baseDisp r disp =>
    cases r with
    | reg rb =>
      dsimp only [armSetupAddrScr2]
      split
      · exact ⟨PureIns.nil, rfl⟩
      · split
        · exact ⟨PureIns.nil, rfl⟩
        · cases hanc : armPageAnchor? scale disp with
          | none =>
            dsimp only
            exact ⟨(armMovImmScr_pure scr .X16 disp.toBitVec).mono (by decide), rfl⟩
          | some p =>
            rcases p with ⟨hi, lo⟩
            dsimp only
            cases hadd : armAddSubImmI? false .W64 .X16 rb hi with
            | none =>
              dsimp only
              exact ⟨(armMovImmScr_pure scr .X16 disp.toBitVec).mono (by decide), rfl⟩
            | some addIns =>
              dsimp only
              by_cases hsaEq : (sa == some (ScrAddr.baseDisp (.reg rb) hi)) = true
              · simp only [hsaEq, ↓reduceIte]; exact ⟨PureIns.nil, rfl⟩
              · simp only [hsaEq, Bool.false_eq_true, ↓reduceIte]
                exact ⟨(PureIns.single (armAddSubImmI?_pure hadd)).mono (by decide), rfl⟩
    | SP =>
      dsimp only [armSetupAddrScr2]
      refine ⟨?_, rfl⟩
      split
      · exact (PureIns.single rfl).mono (by omega)
      · split
        · exact (PureIns.single rfl).mono (by omega)
        · exact ((armMovImmI_pure .X16 disp.toBitVec).append (PureIns.single rfl)).mono (by omega)
  | baseIdxDisp r1 r2 sc disp =>
    cases r1 with
    | SP => exact ⟨PureIns.nil, rfl⟩
    | reg rb =>
      cases r2 with
      | SP => exact ⟨PureIns.nil, rfl⟩
      | reg ri =>
        have h := armSetupIdxDispAddrScr_pure scr sa false scale rb ri sc disp
        exact ⟨h.1.mono (by omega), h.2⟩

theorem armSetupAddrZextScr2_pure {scr : List (Reg × BitVec 64)}
    {sa : Option (ScrAddr Reg)} {scale : Nat} {base idx : Reg} {sc : AddrScale} {disp : Int64}
    {setup : List Instr} {addr : AddrExpr} {scr' : List (Reg × BitVec 64)}
    {sa' : Option (ScrAddr Reg)}
    (h : armSetupAddrZextScr2 scr sa scale base idx sc disp = some (setup, addr, scr', sa')) :
    PureIns 1 setup ∧ isPureAddrExpr addr = true := by
  cases base with
  | SP => cases idx <;> cases h
  | reg rb =>
    cases idx with
    | SP => cases h
    | reg ri =>
      dsimp only [armSetupAddrZextScr2] at h
      by_cases hv : armAddrIdxValid scale sc disp = true
      · simp only [hv, ↓reduceIte, Option.some.injEq] at h
        have hr := armSetupIdxDispAddrScr_pure scr sa true scale rb ri sc disp
        have h1 : (armSetupIdxDispAddrScr scr sa true scale rb ri sc disp).1 = setup :=
          congrArg Prod.fst h
        have h2 : (armSetupIdxDispAddrScr scr sa true scale rb ri sc disp).2.1 = addr :=
          congrArg (fun x => x.2.1) h
        rw [← h1, ← h2]; exact hr
      · simp only [hv, Bool.false_eq_true, ↓reduceIte] at h; cases h

theorem armWidth_pure (f : RegWidth → Instr)
    (hf : ∀ w, isPureInstr (f w) = true) (n : Nat) :
    isPureInstr (f (armWidthOf n)) = true := hf (armWidthOf n)

private theorem armBinDirFlagsI_pure (k : ArmBinK) (w : RegWidth) (d ra rb : XReg) :
    isPureInstr (armBinDirFlagsI k w d ra rb) = true := by
  cases k <;> cases w <;> rfl

private theorem armLogicImmFlagsDirI_pure {k w d ra imm ins}
    (h : armLogicImmFlagsDirI k w d ra imm = some ins) : isPureInstr ins = true := by
  cases k <;> dsimp only [armLogicImmFlagsDirI] at h
  all_goals cases h
  cases w <;> rfl

theorem armArgInZrIns_pure {n : Nat} {tmp : XReg} {w : RegWidth}
    {pa : PArg Reg Empty ArmCond (.bits n)} {is : List Instr} {x : RegOrZr w}
    (h : armArgInZrIns tmp w pa = some (is, x)) : PureIns 4 is := by
  cases pa with
  | vec v => exact v.elim
  | gpr r => cases r with | SP => cases h | reg _ => cases h; exact PureIns.nil
  | imm c =>
    dsimp only [armArgInZrIns] at h; split at h
    · cases h; exact PureIns.nil
    · cases h; exact armMovImmI_pure tmp (c.setWidth 64)

theorem armArgInZrIns_pure_fst {n : Nat} {tmp : XReg} {w : RegWidth}
    {pa : PArg Reg Empty ArmCond (.bits n)} {p : List Instr × RegOrZr w}
    (h : armArgInZrIns tmp w pa = some p) : PureIns 4 p.1 := by
  rcases p with ⟨_, _⟩; exact armArgInZrIns_pure h

theorem armExtCmpInstrI_pure (rw : RegWidth) (baseR extR : XReg) (e : ArmExtType)
    (amt : ExtendAmount) : isPureInstr (armExtCmpInstrI rw baseR extR e amt) = true := rfl

fc_recipe! pureInstrArmWidthR := "generalize armWidthOf _ = rw; cases rw <;> rfl"
end

meta section
open Lean Elab Tactic

private def tryCoreApplyAssump (thms : List Name) : TacticM Bool := do
  let g :: tail ← getGoals | return false
  for nm in thms do
    let s ← saveState
    try
      for sg in ← g.apply (mkConst nm) do unless ← sg.isAssigned do sg.assumption
      setGoals tail; return true
    catch _ => restoreState s
  return false

private def pureInsRawOf (thms : List Name) : Tactic := fun _ => do
  unless ← tryCoreApplyAssump thms do failure

private def pureInstrCoreLemmas : List Name := [
  ``armCset64I_pure, ``armExt32I_pure, ``armBinDirI_pure, ``armBinDirFlagsI_pure,
  ``armExtCmpInstrI_pure, ``armLogicImmFlagsDirI_pure, ``armAddSubImmI?_pure,
  ``armAddSubImmFlagsI?_pure, ``armLogicImmDirI_pure, ``armLoadDirI_pure,
  ``armStoreDirI_pure, ``armLoadSextDirI_pure, ``armCcmpImm5?_pure]

@[tactic pureInstrTac] public def evalPureInstrCore : Tactic := fun _ => do
  let g :: tail ← getGoals | throwNoGoalsToBeSolved
  let s ← saveState
  try g.refl; setGoals tail; return catch _ => restoreState s
  try g.assumption; setGoals tail; return catch _ => restoreState s
  if ← tryCoreApplyAssump pureInstrCoreLemmas then return
  LeanQbe.T.FC.Ext.evalTacFrecipeImpl (mkIdent `LeanQbe.T.Arm64.pureInstrArmWidthR) #[]

@[tactic pureInsRawTac] public def evalPureInsRawCore1 : Tactic := pureInsRawOf [
  ``armMovImmI_pure, ``armMovImmScr_pure, ``armArgInIns_pure, ``armArgInIns_pure_fst,
  ``armArgInZrIns_pure, ``armArgInZrIns_pure_fst, ``armArgInScr_pure, ``armArgInScr_pure_fst,
  ``armBoolArgInIns_pure, ``armBoolArgInIns_pure_fst, ``armCmpImmIns?_pure]
end

public section

private theorem armStoreValInScr_pure {scr : List (Reg × BitVec 64)} {t : Ty}
    {pa : PArg Reg Empty ArmCond t} {is : List Instr} {rx : XRegOrXzr}
    {scr' : List (Reg × BitVec 64)} (h : armStoreValInScr scr t pa = some (is, rx, scr')) :
    PureIns 4 is := by
  cases t <;> try exact absurd h (by simp)
  all_goals cases pa <;> try (apply empty_elim_pure; assumption)
  all_goals try cases ‹Reg›
  all_goals try cases ‹Bool›
  all_goals dsimp only [armStoreValInScr] at h <;> pure_ins h

theorem armClearFlags_pureB : PureB armClearFlags :=
  (PureIns.single rfl).emitClean

theorem armMov_pureB (rd rs : Reg) : PureB (armMov rd rs) := by
  refine PureIns.emitClean (n := 1) ?_
  cases rd <;> cases rs <;> dsimp only [armMovIns] <;> pure_ins

theorem armMovi_pureB (rd : Reg) (c : BitVec 64) : PureB (armMovi rd c) := by
  refine PureIns.emitClean (n := 5) ?_; cases rd <;> dsimp only [armMoviIns] <;> pure_ins

theorem armSetcc_pureB (rd : Reg) (c : ArmCond) : PureB (armSetcc rd c) := by
  refine PureIns.emitClean (n := 2) ?_; cases rd <;> dsimp only [armSetccIns] <;> pure_ins

private theorem armLoadSextTailIns_pure {k m : Nat} {rd : Reg} {setup : List Instr}
    {addr : AddrExpr} {ci : List Instr} {cl : FlagMask} (ha : isPureAddrExpr addr = true)
    (hs : PureIns k setup)
    (h : armLoadSextTailIns m rd setup addr = some (ci, cl)) : PureIns (k + 2) ci := by
  cases rd <;> dsimp only [armLoadSextTailIns] at h <;> pure_ins h

private theorem armLoadTailIns_pure {k : Nat} {t : Ty} {rd : Reg} {setup : List Instr}
    {addr : AddrExpr} {ci : List Instr} {cl : FlagMask} (ha : isPureAddrExpr addr = true)
    (hs : PureIns k setup) (h : armLoadTailIns t rd setup addr = some (ci, cl)) :
    PureIns (k + 2) ci := by
  cases rd <;> dsimp only [armLoadTailIns] at h <;> pure_ins h

private theorem armLoadSextAddrScrIns_pure {scr : List (Reg × BitVec 64)}
    {sa : Option (ScrAddr Reg)} {m n : Nat} {rd : Reg} {a : AddrArg Reg}
    {ci : List Instr} {cl : FlagMask}
    {s' : List (Reg × BitVec 64)} {sa' : Option (ScrAddr Reg)}
    (h : armLoadSextAddrScrIns scr sa m n rd a = some (ci, cl, s', sa')) : PureIns 7 ci := by
  dsimp only [armLoadSextAddrScrIns] at h
  split at h; · cases h
  rcases Option.bind_eq_some_iff.mp h with ⟨scale, _, h⟩
  split at h; · cases h
  rcases Option.bind_eq_some_iff.mp h with ⟨⟨_, _⟩, htail, hsome⟩
  cases hsome
  have hsa := armSetupAddrScr2_pure scr sa scale a
  exact armLoadSextTailIns_pure hsa.2 hsa.1 htail

theorem armLoadSextAddrScr_pureB {scr sa m n rd a c cl s' sa'}
    (h : armLoadSextAddrScr scr sa m n rd a = some (c, cl, s', sa')) : PureB c :=
  PureB.of_map4 h fun _ _ _ _ => armLoadSextAddrScrIns_pure

theorem armLoadSext_pureB {m n rd a c cl}
    (h : armLoadSext m n rd a = some (c, cl)) : PureB c :=
  PureB.of_emitCleanPair h fun _ _ hm => by
    rcases Option.map_eq_some_iff.mp hm with ⟨⟨_, _, _, _⟩, h1, h2⟩
    cases h2; exact armLoadSextAddrScrIns_pure h1

private theorem armLoadSextZextIdxAddrScrIns_pure {scr : List (Reg × BitVec 64)}
    {sa : Option (ScrAddr Reg)} {m n : Nat} {rd base idx : Reg} {sc : AddrScale} {disp : Int64}
    {ci : List Instr} {cl : FlagMask} {s' : List (Reg × BitVec 64)} {sa' : Option (ScrAddr Reg)}
    (h : armLoadSextZextIdxAddrScrIns scr sa m n rd base idx sc disp = some (ci, cl, s', sa')) :
    PureIns 3 ci := by
  dsimp only [armLoadSextZextIdxAddrScrIns] at h
  split at h; · cases h
  rcases Option.bind_eq_some_iff.mp h with ⟨_, _, h⟩
  rcases Option.bind_eq_some_iff.mp h with ⟨⟨_, _, _, _⟩, hset, h⟩
  rcases Option.bind_eq_some_iff.mp h with ⟨⟨_, _⟩, htail, hsome⟩
  cases hsome
  have hsa := armSetupAddrZextScr2_pure hset
  exact armLoadSextTailIns_pure hsa.2 hsa.1 htail

theorem armLoadSextZextIdxAddrScr_pureB {scr sa m n rd base idx sc disp c cl s' sa'}
    (h : armLoadSextZextIdxAddrScr scr sa m n rd base idx sc disp = some (c, cl, s', sa')) :
    PureB c :=
  PureB.of_map4 h fun _ _ _ _ => armLoadSextZextIdxAddrScrIns_pure

theorem armLoadSextZextIdx_pureB {m n rd base idx sc disp c cl}
    (h : armLoadSextZextIdx m n rd base idx sc disp = some (c, cl)) : PureB c :=
  PureB.of_emitCleanPair h fun _ _ hm => by
    rcases Option.map_eq_some_iff.mp hm with ⟨⟨_, _, _, _⟩, h1, h2⟩
    cases h2; exact armLoadSextZextIdxAddrScrIns_pure h1

private theorem armLoadAddrScrIns_pure {scr sa t rd a ci cl s' sa'}
    (h : armLoadAddrScrIns scr sa t rd a = some (ci, cl, s', sa')) : PureIns 7 ci := by
  dsimp only [armLoadAddrScrIns] at h
  rcases Option.bind_eq_some_iff.mp h with ⟨scale, _, h⟩
  split at h; · cases h
  rcases Option.bind_eq_some_iff.mp h with ⟨⟨_, _⟩, htail, hsome⟩
  cases hsome
  have hsa := armSetupAddrScr2_pure scr sa scale a
  exact armLoadTailIns_pure hsa.2 hsa.1 htail

theorem armLoadAddrScr_pureB {scr sa t rd a c cl s' sa'}
    (h : armLoadAddrScr scr sa t rd a = some (c, cl, s', sa')) : PureB c :=
  PureB.of_map4 h fun _ _ _ _ => armLoadAddrScrIns_pure

theorem armLoadScr_pureB {scr t rd a c cl s'}
    (h : armLoadScr scr t rd a = some (c, cl, s')) : PureB c :=
  PureB.of_map3 h fun _ _ _ hm => by
    rcases Option.map_eq_some_iff.mp hm with ⟨⟨_, _, _, _⟩, h1, h2⟩
    cases h2; exact armLoadAddrScrIns_pure h1

theorem armLoad_pureB {t rd a c cl} (h : armLoad t rd a = some (c, cl)) : PureB c :=
  PureB.of_emitCleanPair h fun _ _ hm => by
    rcases Option.map_eq_some_iff.mp hm with ⟨⟨_, _, _, _⟩, h1, h2⟩
    cases h2; exact armLoadAddrScrIns_pure h1

private theorem armLoadZextIdxAddrScrIns_pure {scr sa t rd base idx sc disp ci cl s' sa'}
    (h : armLoadZextIdxAddrScrIns scr sa t rd base idx sc disp = some (ci, cl, s', sa')) :
    PureIns 3 ci := by
  dsimp only [armLoadZextIdxAddrScrIns] at h
  rcases Option.bind_eq_some_iff.mp h with ⟨_, _, h⟩
  rcases Option.bind_eq_some_iff.mp h with ⟨⟨_, _, _, _⟩, hset, h⟩
  rcases Option.bind_eq_some_iff.mp h with ⟨⟨_, _⟩, htail, hsome⟩
  cases hsome
  have hsa := armSetupAddrZextScr2_pure hset
  exact armLoadTailIns_pure hsa.2 hsa.1 htail

theorem armLoadZextIdxAddrScr_pureB {scr sa t rd base idx sc disp c cl s' sa'}
    (h : armLoadZextIdxAddrScr scr sa t rd base idx sc disp = some (c, cl, s', sa')) :
    PureB c :=
  PureB.of_map4 h fun _ _ _ _ => armLoadZextIdxAddrScrIns_pure

theorem armLoadZextIdxScr_pureB {scr t rd base idx sc disp c cl s'}
    (h : armLoadZextIdxScr scr t rd base idx sc disp = some (c, cl, s')) : PureB c :=
  PureB.of_map3 h fun _ _ _ hm => by
    rcases Option.map_eq_some_iff.mp hm with ⟨⟨_, _, _, _⟩, h1, h2⟩
    cases h2; exact armLoadZextIdxAddrScrIns_pure h1

theorem armLoadZextIdx_pureB {t rd base idx sc disp c cl}
    (h : armLoadZextIdx t rd base idx sc disp = some (c, cl)) : PureB c :=
  PureB.of_emitCleanPair h fun _ _ hm => by
    rcases Option.map_eq_some_iff.mp hm with ⟨⟨_, _, _, _⟩, h1, h2⟩
    cases h2; exact armLoadZextIdxAddrScrIns_pure h1

private theorem armStoreAddrScrIns_pure {scr sa t pa a ci cl s' sa'}
    (h : armStoreAddrScrIns scr sa t pa a = some (ci, cl, s', sa')) : PureIns 10 ci := by
  dsimp only [armStoreAddrScrIns] at h
  rcases Option.bind_eq_some_iff.mp h with ⟨scale, _, h⟩
  split at h; · cases h
  rcases Option.bind_eq_some_iff.mp h with ⟨⟨_, _, scr1⟩, hval, h⟩
  rcases Option.bind_eq_some_iff.mp h with ⟨_, hd, hsome⟩
  have hv := armStoreValInScr_pure hval
  have ⟨ha1, ha2⟩ := armSetupAddrScr2_pure scr1 sa scale a
  pure_ins hsome

theorem armStoreAddrScr_pureB {scr sa t pa a c cl s' sa'}
    (h : armStoreAddrScr scr sa t pa a = some (c, cl, s', sa')) : PureB c :=
  PureB.of_map4 h fun _ _ _ _ => armStoreAddrScrIns_pure

theorem armStoreScr_pureB {scr t pa a c cl s'}
    (h : armStoreScr scr t pa a = some (c, cl, s')) : PureB c :=
  PureB.of_map3 h fun _ _ _ hm => by
    rcases Option.map_eq_some_iff.mp hm with ⟨⟨_, _, _, _⟩, h1, h2⟩
    cases h2; exact armStoreAddrScrIns_pure h1

theorem armStore_pureB {t pa a c cl} (h : armStore t pa a = some (c, cl)) : PureB c :=
  PureB.of_emitCleanPair h fun _ _ hm => by
    rcases Option.map_eq_some_iff.mp hm with ⟨⟨_, _, _, _⟩, h1, h2⟩
    cases h2; exact armStoreAddrScrIns_pure h1

private theorem armStoreZextIdxAddrScrIns_pure {scr sa t pa base idx sc disp ci cl s' sa'}
    (h : armStoreZextIdxAddrScrIns scr sa t pa base idx sc disp = some (ci, cl, s', sa')) :
    PureIns 6 ci := by
  dsimp only [armStoreZextIdxAddrScrIns] at h
  rcases Option.bind_eq_some_iff.mp h with ⟨_, _, h⟩
  rcases Option.bind_eq_some_iff.mp h with ⟨⟨_, _, _, _⟩, hset, h⟩
  rcases Option.bind_eq_some_iff.mp h with ⟨⟨_, _, _⟩, hval, h⟩
  rcases Option.bind_eq_some_iff.mp h with ⟨_, hd, hsome⟩
  have ⟨ha1, ha2⟩ := armSetupAddrZextScr2_pure hset
  have hv := armStoreValInScr_pure hval
  pure_ins hsome

theorem armStoreZextIdxAddrScr_pureB {scr sa t pa base idx sc disp c cl s' sa'}
    (h : armStoreZextIdxAddrScr scr sa t pa base idx sc disp = some (c, cl, s', sa')) :
    PureB c :=
  PureB.of_map4 h fun _ _ _ _ => armStoreZextIdxAddrScrIns_pure

theorem armStoreZextIdxScr_pureB {scr t pa base idx sc disp c cl s'}
    (h : armStoreZextIdxScr scr t pa base idx sc disp = some (c, cl, s')) : PureB c :=
  PureB.of_map3 h fun _ _ _ hm => by
    rcases Option.map_eq_some_iff.mp hm with ⟨⟨_, _, _, _⟩, h1, h2⟩
    cases h2; exact armStoreZextIdxAddrScrIns_pure h1

theorem armStoreZextIdx_pureB {t pa base idx sc disp c cl}
    (h : armStoreZextIdx t pa base idx sc disp = some (c, cl)) : PureB c :=
  PureB.of_emitCleanPair h fun _ _ hm => by
    rcases Option.map_eq_some_iff.mp hm with ⟨⟨_, _, _, _⟩, h1, h2⟩
    cases h2; exact armStoreZextIdxAddrScrIns_pure h1

theorem armMovImmI_noPair (d : XReg) (c : BitVec 64) :
    ∀ i ∈ armMovImmI d c, isPairMemDir (.instr i) = false := by
  dsimp only [armMovImmI]
  repeat' (first
    | (intro i hi; simp only [armMovImm4I, List.mem_cons, List.not_mem_nil, or_false] at hi
       rcases hi with rfl | rfl | rfl | rfl <;> rfl)
    | (rename_i h; obtain ⟨_, _, _, _, rfl, _⟩ := armMovImmOrrMovk1_spec h
       intro i hi; simp at hi; rcases hi with rfl | rfl <;> rfl)
    | (rename_i h
       delta armMovImm3Chunk? at h
       split at h
       · cases h; intro i hi; simp at hi; rcases hi with rfl | rfl | rfl <;> rfl
       · split at h
         · cases h; intro i hi; simp at hi; rcases hi with rfl | rfl | rfl <;> rfl
         · cases h)
    | (rename_i h; obtain ⟨_, _, _, _, _, _, _, rfl, _⟩ := armMovImmOrrMovk2_spec h
       intro i hi; simp at hi; rcases hi with rfl | rfl | rfl <;> rfl)
    | split)

theorem armArgInIns_noPair {n : Nat} {tmp : XReg}
    {pa : PArg Reg Empty ArmCond (.bits n)} {is : List Instr} {x : XReg}
    (h : armArgInIns tmp pa = some (is, x)) : ∀ i ∈ is, isPairMemDir (.instr i) = false := by
  delta armArgInIns at h
  cases pa with
  | vec v => exact v.elim
  | gpr r =>
    cases r with
    | SP => delta armArgInScr at h; cases h
    | reg _ => delta armArgInScr at h; cases h; intro _ hi; simp at hi
  | imm c =>
    delta armArgInScr armMovImmScr at h; dsimp only at h
    cases h
    exact armMovImmI_noPair tmp (c.setWidth 64)

theorem armJmp_nonpair (l : Sym) : NonPair (armJmp l) :=
  NonPair.of_emitClean (by simp [armJmpIns])
    (fun i hi => by simp [armJmpIns] at hi; subst hi; rfl) rfl

theorem armJcc_nonpair (c : ArmCond) (l : Sym) : NonPair (armJcc c l) :=
  NonPair.of_emitClean (by simp [armJccIns])
    (fun i hi => by simp [armJccIns] at hi; subst hi; rfl) rfl

private theorem armMulRegImmScrIns_pure (scr : List (Reg × BitVec 64)) {n : Nat}
    (w : RegWidth) (d r : XReg) (imm : BitVec n) :
    PureIns 5 (armMulRegImmScrIns scr w d r imm).1 := by
  dsimp only [armMulRegImmScrIns]; pure_ins

@[local tactic pureInsRawTac] private meta def evalPureInsRawMul : Lean.Elab.Tactic.Tactic :=
  pureInsRawOf [``armMulRegImmScrIns_pure]

private theorem armBinOpScr_logicImm_pure {scr : List (Reg × BitVec 64)} {k : ArmBinK}
    {n : Nat} {tmp rx : XReg} {imm : BitVec n} {d : XReg}
    {ci : List Instr} {cl : FlagMask} {scr' : List (Reg × BitVec 64)}
    (h : (let w := armWidthOf n; let c64 := imm.setWidth 64;
      if imm == 0#n then
        match k with
        | .and => some (armMovImmI d 0#64, maskNone, scr)
        | _ => some ([armIselInsI (.ORR_s (zr d w) (xzr w) (sh rx))], maskNone, scr)
      else if imm == ~~~0#n then
        match k with
        | .and => some ([armIselInsI (.ORR_s (zr d w) (xzr w) (sh rx))], maskNone, scr)
        | .or => some (armMovImmI d c64, maskNone, scr)
        | _ => some ([armIselInsI (.ORN_s (zr d w) (xzr w) (sh rx))], maskNone, scr)
      else if armIsValidLogicalImm w c64 then
        do let dir ← armLogicImmDirI k w d rx (Int64.ofBitVec c64); some ([dir], maskNone, scr)
      else if (n == 8 || n == 16) && armIsValidLogicalImm .W32 (imm.signExtend 64) then
        do let dir ← armLogicImmDirI k .W32 d rx (Int64.ofBitVec (imm.signExtend 64))
           some ([dir], maskNone, scr)
      else if (n == 8 || n == 16) &&
          armIsValidLogicalImm .W32 (BitVec.ofNat 64 (armRepeatElement imm.toNat 32 n)) then
        do let dir ← armLogicImmDirI k .W32 d rx
             (Int64.ofBitVec (BitVec.ofNat 64 (armRepeatElement imm.toNat 32 n)))
           some ([dir], maskNone, scr)
      else
        do let (c', r', scr'') ← armArgInScr scr tmp (.imm imm)
           some (c' ++ [if tmp == .X17 then armBinDirI k w d rx r' else armBinDirI k w d r' rx],
             maskNone, scr'')) = some (ci, cl, scr')) : PureIns 9 ci := by
  dsimp only at h
  split at h
  · cases k <;> cases h <;> first
      | exact (armMovImmI_pure _ _).mono (by decide)
      | exact (PureIns.single (by generalize armWidthOf n = w; cases w <;> rfl)).mono (by decide)
  · split at h
    · cases k <;> cases h <;> first
        | exact (armMovImmI_pure _ _).mono (by decide)
        | exact (PureIns.single (by generalize armWidthOf n = w; cases w <;> rfl)).mono (by decide)
    · split at h
      · rcases Option.bind_eq_some_iff.mp h with ⟨dir, hd, hs⟩; cases hs
        exact (PureIns.single (armLogicImmDirI_pure hd)).mono (by decide)
      · split at h
        · rcases Option.bind_eq_some_iff.mp h with ⟨dir, hd, hs⟩; cases hs
          exact (PureIns.single (armLogicImmDirI_pure hd)).mono (by decide)
        · split at h
          · rcases Option.bind_eq_some_iff.mp h with ⟨dir, hd, hs⟩; cases hs
            exact (PureIns.single (armLogicImmDirI_pure hd)).mono (by decide)
          · rcases Option.bind_eq_some_iff.mp h with ⟨⟨c', r', scr''⟩, ha, hs⟩; cases hs
            have hp : isPureInstr (if tmp == .X17 then armBinDirI k (armWidthOf n) d rx r'
                else armBinDirI k (armWidthOf n) d r' rx) = true := by
              split <;> exact armBinDirI_pure _ _ _ _ _
            exact ((armArgInScr_pure ha).append (PureIns.single hp)).mono (by decide)

theorem armBinOpScrIns_pure {scr : List (Reg × BitVec 64)} {k : ArmBinK} {n : Nat}
    {pa pb : PArg Reg Empty ArmCond (.bits n)} {d : XReg}
    {ci : List Instr} {cl : FlagMask} {scr' : List (Reg × BitVec 64)}
    (h : armBinOpScrIns scr k n pa pb d = some (ci, cl, scr')) : PureIns 9 ci := by
  delta armBinOpScrIns at h; dsimp +zetaHave only at h
  split at h; · cases h
  cases k with
  | and | or | xor =>
    cases pa with
    | vec v => exact v.elim
    | gpr r1 => cases r1 with
      | SP =>
        cases pb with
        | vec v => exact v.elim
        | _ => dsimp only at h; delta armArgInScr at h; dsimp only at h; cases h
      | reg ra => cases pb with
        | vec v => exact v.elim
        | imm cb => exact armBinOpScr_logicImm_pure (tmp := .X17) h
        | gpr r2 => cases r2 with
          | SP => dsimp only at h; delta armArgInScr at h; dsimp only at h; cases h
          | reg rb => dsimp only at h; pure_ins h
    | imm ca => cases pb with
      | vec v => exact v.elim
      | gpr r2 => cases r2 with
        | SP => dsimp only at h; delta armArgInScr at h; dsimp only at h; cases h
        | reg rb => exact armBinOpScr_logicImm_pure (tmp := .X16) h
      | imm cb => dsimp only at h; pure_ins h
  | add | sub | mul =>
    cases pa <;> cases pb <;> try (apply empty_elim_pure; assumption)
    all_goals try cases ‹Reg›
    all_goals try cases ‹Reg›
    all_goals pure_ins h

private theorem armBoolAndOrIns_pure {isOr pa pb d ci cl}
    (h : armBoolAndOrIns isOr pa pb d = some (ci, cl)) : PureIns 9 ci := by
  cases pa <;> cases pb <;> try (apply empty_elim_pure; assumption)
  all_goals try cases ‹Reg›
  all_goals try cases ‹Reg›
  all_goals
    delta armBoolAndOrIns at h; (try dsimp only at h)
    first | pure_ins h | (cases isOr <;> pure_ins h)

private theorem armBoolXorIns_pure {pa pb d ci cl}
    (h : armBoolXorIns pa pb d = some (ci, cl)) : PureIns 9 ci := by
  cases pa <;> cases pb <;> try (apply empty_elim_pure; assumption)
  all_goals try cases ‹Reg›
  all_goals try cases ‹Reg›
  all_goals try cases ‹Bool›
  all_goals (delta armBoolXorIns at h; try dsimp only at h; pure_ins h)

theorem armBoolOpIns_pure {sig} {code : OpCode sig [Ty.bool]} {pas d ci cl}
    (h : armBoolOpIns code pas d = some (ci, cl)) : PureIns 9 ci := by
  cases code with
  | copy _ | not _ =>
    rcases pas with ⟨pa, ⟨⟩⟩
    cases pa with
    | vec v => exact v.elim
    | gpr r =>
      cases r with
      | SP => cases h
      | reg _ => cases h; exact (PureIns.single rfl).mono (by decide)
    | imm _ => cases h; exact (armMovImmI_pure _ _).mono (by decide)
    | flag _ => cases h; exact (PureIns.single rfl).mono (by decide)
  | and _ => rcases pas with ⟨pa, pb, ⟨⟩⟩; exact armBoolAndOrIns_pure h
  | or _ => rcases pas with ⟨pa, pb, ⟨⟩⟩; exact armBoolAndOrIns_pure h
  | xor _ => rcases pas with ⟨pa, pb, ⟨⟩⟩; exact armBoolXorIns_pure h
  | _ => cases h

theorem armCopyBitsIns_pure {n pa d ci cl}
    (h : armCopyBitsIns n pa d = some (ci, cl)) : PureIns 4 ci := by
  dsimp only [armCopyBitsIns] at h
  cases pa <;> try cases ‹Reg›
  all_goals pure_ins h

theorem armZextOpIns_pure {m n pa d ci cl}
    (h : armZextOpIns m n pa d = some (ci, cl)) : PureIns 4 ci := by
  dsimp only [armZextOpIns] at h; split at h; · cases h
  cases pa <;> try cases ‹Reg›
  all_goals pure_ins h

theorem armSextOpIns_pure {m n pa d ci cl}
    (h : armSextOpIns m n pa d = some (ci, cl)) : PureIns 4 ci := by
  dsimp only [armSextOpIns] at h; split at h; · cases h
  cases pa <;> try cases ‹Reg›
  all_goals pure_ins h

theorem armTruncOpIns_pure {m n pa d ci cl}
    (h : armTruncOpIns m n pa d = some (ci, cl)) : PureIns 4 ci := by
  dsimp only [armTruncOpIns] at h; split at h; · cases h
  cases pa <;> try cases ‹Reg›
  all_goals pure_ins h

theorem armOfBoolOpIns_pure {n pa d ci cl}
    (h : armOfBoolOpIns n pa d = some (ci, cl)) : PureIns 4 ci := by
  dsimp only [armOfBoolOpIns] at h; split at h; · cases h
  cases pa <;> try cases ‹Reg›
  all_goals pure_ins h

private theorem armBinOpFlagsScrCore_pure {scr k n pa pb d ci cl scr'}
    (h : armBinOpFlagsScrCore scr k n pa pb d = some (ci, cl, scr')) : PureIns 9 ci := by
  dsimp only [armBinOpFlagsScrCore] at h
  cases k <;> cases pa <;> cases pb <;> try (apply empty_elim_pure; assumption)
  all_goals try cases ‹Reg›
  all_goals try cases ‹Reg›
  all_goals pure_ins h

theorem armBinOpFlagsScrIns_pure {scr k n pa pb d vh ci cl scr'}
    (h : armBinOpFlagsScrIns scr k n pa pb d vh = some (ci, cl, scr')) : PureIns 9 ci := by
  dsimp only [armBinOpFlagsScrIns] at h
  cases k <;> dsimp only at h <;> split at h
  all_goals first | exact armBinOpScrIns_pure h | exact armBinOpFlagsScrCore_pure h

theorem armBinOpFlagsIns_pure {k n pa pb d vh ci cl}
    (h : armBinOpFlagsIns k n pa pb d vh = some (ci, cl)) : PureIns 9 ci := by
  rcases Option.map_eq_some_iff.mp h with ⟨⟨_, _, _⟩, h1, h2⟩
  cases h2; exact armBinOpFlagsScrIns_pure h1

theorem armBinOpIns_pure {k n pa pb d ci cl}
    (h : armBinOpIns k n pa pb d = some (ci, cl)) : PureIns 9 ci := by
  rcases Option.map_eq_some_iff.mp h with ⟨⟨_, _, _⟩, h1, h2⟩
  cases h2; exact armBinOpScrIns_pure h1

theorem armShiftOpIns_pure {k n pa pb d ci cl}
    (h : armShiftOpIns k n pa pb d = some (ci, cl)) : PureIns 11 ci := by
  delta armShiftOpIns at h; split at h; · cases h
  cases k <;> dsimp only at h <;> split at h
  all_goals cases pa <;> cases pb <;> try (apply empty_elim_pure; assumption)
  all_goals try cases ‹Reg›
  all_goals pure_ins h

theorem armRotOpIns_pure {isLeft n pa pb d ci cl}
    (h : armRotOpIns isLeft n pa pb d = some (ci, cl)) : PureIns 13 ci := by
  dsimp only [armRotOpIns] at h; split at h; · cases h
  cases isLeft <;> split at h
  all_goals cases pa <;> cases pb <;> try (apply empty_elim_pure; assumption)
  all_goals try cases ‹Reg›
  all_goals try cases ‹Reg›
  all_goals pure_ins h

theorem armZeroCmpIns?_pure {o n rx dst ci cl}
    (h : armZeroCmpIns? o n rx dst = some (ci, cl)) : PureIns 2 ci := by
  dsimp only [armZeroCmpIns?] at h
  cases o <;> cases dst <;> try (apply empty_elim_pure; assumption)
  all_goals try cases ‹Reg›
  all_goals pure_ins h

@[tactic pureInsRawTac] public meta def evalPureInsRawCore2 : Lean.Elab.Tactic.Tactic :=
  pureInsRawOf [``armZeroCmpIns?_pure, ``armCopyBitsIns_pure]
end

end LeanQbe.T.Arm64
