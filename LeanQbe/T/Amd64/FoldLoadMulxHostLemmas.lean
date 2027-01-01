/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Amd64.FoldLoadMulx
public import LeanQbe.T.Amd64.Targ
public import LeanQbe.T.Amd64.BlockLayoutLemmas
public import LeanQbe.T.Amd64.FoldLoadMulxSnippetsVecLemmas
import LeanQbe.T.BlockLayoutTarget
import LeanQbe.T.CodeLayout
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.PeelTactics

/-!
# SysV x86-64 `foldLoadMulxDirs` Soundness (`Amd64/FoldLoadMulxHostLemmas`)

Proves end-to-end simulation soundness for `foldLoadMulxDirs` composed after `x64LayoutDirs`:
1. Chunk decomposition and label preservation (`foldLoadMulxDirs_filterMap_label`,
   `label_mem_foldLoadMulxDirs_iff`, `foldLoadMulxDirs_labelsUnique`).
2. 2→1 semantic equivalence (`foldLoadMulxStep_effects_iff`) for `mov{l,q} mem, %r; mulx %r, lo, hi`
   vs `mulx mem, lo, hi` under `r ≠ .rdx`, `r ∈ {lo, hi}`, `w ∈ {W32, W64}`, `x64AddrPure a`.
3. `FoldHost` / `foldMach` bisimulation against `x64Mach`, lifting `x64Target` to `foldTarget`.
4. Composed `x64_lowerFn_layout_fold_{tables,tables_ro,gen,}_correct` theorems via
   `BlockLayout.layoutDirs_lowerFn_*_correct`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Amd64

open Std LeanQbe.T LeanQbe.T.BlockLayout Kraken.X64
open Kraken (Labels require_access AddressBound)

/-! ## 1. Chunk Decomposition & Label Preservation -/

/-- Extract the label name if a directive is `.label l`. -/
@[expose] public def foldLabelOf? : Directive → Option String
  | .label l => some l
  | _ => none

/-- A single chunk emitted by `foldLoadMulxDirs`: either a passthrough directive or a folded
`(mov mem, r; mulx r, lo, hi) ↦ mulx mem, lo, hi` pair. -/
public inductive FoldChunk where
  | single (d : Directive)
  | folded (d1 d2 dp : Directive) (h : foldLoadMulxStep? d1 d2 = some dp)

@[expose] public def FoldChunk.orig : FoldChunk → List Directive
  | .single d => [d]
  | .folded d1 d2 _ _ => [d1, d2]

@[expose] public def FoldChunk.out : FoldChunk → List Directive
  | .single d => [d]
  | .folded _ _ dp _ => [dp]

@[expose] public def foldChunksAux (acc : Array FoldChunk) : List Directive → List FoldChunk
  | [] => acc.toList
  | [d] => (acc.push (.single d)).toList
  | d1 :: d2 :: rest =>
    match h : foldLoadMulxStep? d1 d2 with
    | some dp => foldChunksAux (acc.push (.folded d1 d2 dp h)) rest
    | none => foldChunksAux (acc.push (.single d1)) (d2 :: rest)

@[expose] public def foldChunks (ds : List Directive) : List FoldChunk :=
  foldChunksAux #[] ds

private theorem foldChunksAux_orig (acc : Array FoldChunk) (ds : List Directive) :
    (foldChunksAux acc ds).flatMap FoldChunk.orig =
      acc.toList.flatMap FoldChunk.orig ++ ds := by
  induction acc, ds using foldChunksAux.induct with
  | case1 acc => simp [foldChunksAux]
  | case2 acc d => simp [foldChunksAux, FoldChunk.orig]
  | case3 acc d1 d2 rest dp h ih =>
    rw [foldChunksAux]; split
    · rename_i dp' h'; rw [h] at h'; cases h'; rw [ih]; simp [FoldChunk.orig, List.append_assoc]
    · rename_i h'; rw [h] at h'; cases h'
  | case4 acc d1 d2 rest h ih =>
    rw [foldChunksAux]; split
    · rename_i dp' h'; rw [h] at h'; cases h'
    · rw [ih]; simp [FoldChunk.orig, List.append_assoc]

private theorem foldChunksAux_out (acc : Array FoldChunk) (ds : List Directive) :
    (foldChunksAux acc ds).flatMap FoldChunk.out =
      foldLoadMulxDirsAux (acc.toList.flatMap FoldChunk.out).toArray ds := by
  induction acc, ds using foldChunksAux.induct with
  | case1 acc => simp [foldChunksAux, foldLoadMulxDirsAux]
  | case2 acc d =>
    simp [foldChunksAux, foldLoadMulxDirsAux, FoldChunk.out]
  | case3 acc d1 d2 rest dp h ih =>
    rw [foldChunksAux, foldLoadMulxDirsAux]; simp only [h]
    split
    · rename_i dp' h'; rw [h] at h'; cases h'; rw [ih]; simp [FoldChunk.out]
    · rename_i h'; rw [h] at h'; cases h'
  | case4 acc d1 d2 rest h ih =>
    rw [foldChunksAux, foldLoadMulxDirsAux]; simp only [h]
    split
    · rename_i dp' h'; rw [h] at h'; cases h'
    · rw [ih]; simp [FoldChunk.out]

public theorem foldChunks_orig (ds : List Directive) :
    (foldChunks ds).flatMap FoldChunk.orig = ds := by
  simpa [foldChunks] using foldChunksAux_orig #[] ds

public theorem foldChunks_out (ds : List Directive) :
    (foldChunks ds).flatMap FoldChunk.out = foldLoadMulxDirs ds := by
  simpa [foldChunks, foldLoadMulxDirs] using foldChunksAux_out #[] ds

/-- Structural inversion of `foldLoadMulxStep? d1 d2 = some dp`. -/
private theorem foldLoadMulxStep_spec {d1 d2 dp : Directive}
    (h : foldLoadMulxStep? d1 d2 = some dp) :
    ∃ (w : Width) (r rhi rlo : Reg64) (a : AddrExpr),
      (w = .W32 ∨ w = .W64) ∧ r ≠ .rdx ∧ (r = rlo ∨ r = rhi) ∧ x64AddrPure a = true ∧
      d1 = .instr (.regular .W64 w (.mov (.reg (.low r w)) (.regOrMem (.mem a)))) ∧
      d2 = .instr (.regular .W64 w (.mulx (.low rhi w) (.low rlo w) (.reg (.low r w)))) ∧
      dp = .instr (.regular .W64 w (.mulx (.low rhi w) (.low rlo w) (.mem a))) := by
  cases d1 with
  | instr i1 =>
    cases i1 with
    | regular a1 w1 op1 =>
      cases a1 <;> try (dsimp only [foldLoadMulxStep?] at h; cases h)
      cases op1 with
      | mov dst1 src1 =>
        cases dst1 with
        | reg r1 =>
          cases r1 with
          | low r _ =>
            cases src1 with
            | regOrMem rm1 =>
              cases rm1 with
              | mem a =>
                cases d2 with
                | instr i2 =>
                  cases i2 with
                  | regular a2 w2 op2 =>
                    cases a2 <;> try (dsimp only [foldLoadMulxStep?] at h; cases h)
                    cases op2 with
                    | mulx rhi2 rlo2 src2 =>
                      cases rhi2 with
                      | low rhi _ =>
                        cases rlo2 with
                        | low rlo _ =>
                          cases src2 with
                          | reg rs2 =>
                            cases rs2 with
                            | low rs _ =>
                              dsimp only [foldLoadMulxStep?] at h
                              split at h
                              · rename_i hc
                                obtain ⟨rfl, hw, rfl, hne, hmem, hp⟩ := hc
                                injection h with hdp
                                exact ⟨w1, r, rhi, rlo, a, hw, hne, hmem, hp, rfl, rfl, hdp.symm⟩
                              · cases h
                            | _ => dsimp only [foldLoadMulxStep?] at h; cases h
                          | mem _ => dsimp only [foldLoadMulxStep?] at h; cases h
                        | _ => dsimp only [foldLoadMulxStep?] at h; cases h
                      | _ => dsimp only [foldLoadMulxStep?] at h; cases h
                    | _ => dsimp only [foldLoadMulxStep?] at h; cases h
                  | avx _ _ _ => dsimp only [foldLoadMulxStep?] at h; cases h
                | _ => dsimp only [foldLoadMulxStep?] at h; cases h
              | reg _ => dsimp only [foldLoadMulxStep?] at h; cases h
            | imm _ => dsimp only [foldLoadMulxStep?] at h; cases h
          | _ => dsimp only [foldLoadMulxStep?] at h; cases h
        | mem _ => dsimp only [foldLoadMulxStep?] at h; cases h
      | _ => dsimp only [foldLoadMulxStep?] at h; cases h
    | avx _ _ _ => dsimp only [foldLoadMulxStep?] at h; cases h
  | _ => dsimp only [foldLoadMulxStep?] at h; cases h

private theorem foldChunks_filterMap_label (cs : List FoldChunk) :
    (cs.flatMap FoldChunk.out).filterMap foldLabelOf? =
      (cs.flatMap FoldChunk.orig).filterMap foldLabelOf? := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    simp only [List.flatMap_cons, List.filterMap_append]
    cases c with
    | single d =>
      cases d <;> dsimp only [FoldChunk.out, FoldChunk.orig, List.filterMap_cons,
        List.filterMap_nil, foldLabelOf?] <;> simp [ih]
    | folded d1 d2 dp h =>
      obtain ⟨_, _, _, _, _, _, _, _, _, rfl, rfl, rfl⟩ := foldLoadMulxStep_spec h
      simp only [FoldChunk.out, FoldChunk.orig, List.filterMap_cons, List.filterMap_nil,
        foldLabelOf?, List.nil_append, ih]

public theorem foldLoadMulxDirs_filterMap_label (ds : List Directive) :
    (foldLoadMulxDirs ds).filterMap foldLabelOf? = ds.filterMap foldLabelOf? := by
  rw [← foldChunks_out ds, foldChunks_filterMap_label, foldChunks_orig ds]

public theorem label_mem_foldLoadMulxDirs_iff (ds : List Directive) (l : String) :
    Kraken.Directive.label l ∈ foldLoadMulxDirs ds ↔ Kraken.Directive.label l ∈ ds := by
  have hmem (xs : List Directive) :
      Kraken.Directive.label l ∈ xs ↔ l ∈ xs.filterMap foldLabelOf? := by
    rw [List.mem_filterMap]
    constructor
    · intro hl; exact ⟨.label l, hl, rfl⟩
    · rintro ⟨d, hd, hdl⟩; cases d <;> cases hdl; exact hd
  rw [hmem, hmem, foldLoadMulxDirs_filterMap_label ds]

private theorem filterMap_foldLabel_pos {xs : List Directive} {l : String} :
    0 < (xs.filterMap foldLabelOf?).count l ↔
      ∃ k : Nat, xs[k]? = some (Kraken.Directive.label l) := by
  rw [List.count_pos_iff, List.mem_filterMap]
  constructor
  · rintro ⟨d, hd, hdl⟩
    cases d with
    | label s =>
      dsimp only [foldLabelOf?] at hdl; simp only [Option.some.injEq] at hdl; subst hdl
      exact List.getElem?_of_mem hd
    | _ => cases hdl
  · rintro ⟨k, hk⟩; exact ⟨.label l, List.mem_of_getElem? hk, rfl⟩

public theorem filterMap_foldLabel_ge2 {xs : List Directive} {i j : Nat} {l : String}
    (hi : xs[i]? = some (Kraken.Directive.label l))
    (hj : xs[j]? = some (Kraken.Directive.label l)) (hne : i ≠ j) :
    2 ≤ (xs.filterMap foldLabelOf?).count l := by
  induction xs generalizing i j with
  | nil => simp at hi
  | cons d ds ih =>
    cases i with
    | zero =>
      cases j with
      | zero => exact absurd rfl hne
      | succ j' =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hi; rcases hi with rfl
        have hpos := filterMap_foldLabel_pos.mpr ⟨j', hj⟩
        dsimp only [List.filterMap_cons, foldLabelOf?]
        simp only [List.count_cons, beq_self_eq_true, ↓reduceIte]; omega
    | succ i' =>
      cases j with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hj; rcases hj with rfl
        have hpos := filterMap_foldLabel_pos.mpr ⟨i', hi⟩
        dsimp only [List.filterMap_cons, foldLabelOf?]
        simp only [List.count_cons, beq_self_eq_true, ↓reduceIte]; omega
      | succ j' =>
        simp only [List.getElem?_cons_succ] at hi hj
        have := ih hi hj (fun h => hne (congrArg Nat.succ h))
        cases d with
        | label _ =>
          dsimp only [List.filterMap_cons, foldLabelOf?]; simp only [List.count_cons]; omega
        | _ => dsimp only [List.filterMap_cons, foldLabelOf?]; omega

public theorem filterMap_foldLabel_le1 {xs : List Directive} {l : String}
    (hu : ∀ i j : Nat, xs[i]? = some (Kraken.Directive.label l) →
      xs[j]? = some (Kraken.Directive.label l) → i = j) :
    (xs.filterMap foldLabelOf?).count l ≤ 1 := by
  induction xs with
  | nil => simp
  | cons d ds ih =>
    cases d with
    | label s =>
      by_cases hs : s = l
      · subst hs
        by_cases hnz : (ds.filterMap foldLabelOf?).count s = 0
        · dsimp only [List.filterMap_cons, foldLabelOf?]; simp [hnz]
        · rcases filterMap_foldLabel_pos.mp (Nat.pos_of_ne_zero hnz) with ⟨k, hk⟩
          exact absurd (hu 0 (k + 1) rfl hk) (Nat.zero_ne_add_one k)
      · have ih' := ih fun i j hi hj => Nat.succ.inj (hu (i + 1) (j + 1) hi hj)
        dsimp only [List.filterMap_cons, foldLabelOf?]
        simp [List.count_cons, beq_false_of_ne hs, ih']
    | _ =>
      dsimp only [List.filterMap_cons, foldLabelOf?]
      exact ih fun i j hi hj => Nat.succ.inj (hu (i + 1) (j + 1) hi hj)

public theorem foldLoadMulxDirs_labelsUnique (ds : List Directive)
    (hu : ∀ (i j : Nat) (l : String), ds[i]? = some (Kraken.Directive.label l) →
      ds[j]? = some (Kraken.Directive.label l) → i = j) :
    ∀ (i j : Nat) (l : String), (foldLoadMulxDirs ds)[i]? = some (Kraken.Directive.label l) →
      (foldLoadMulxDirs ds)[j]? = some (Kraken.Directive.label l) → i = j := by
  intro i j l hi hj
  by_cases hne : i = j
  · exact hne
  · have hge := filterMap_foldLabel_ge2 hi hj hne
    have hle := filterMap_foldLabel_le1 (l := l) fun i' j' hi' hj' => hu i' j' l hi' hj'
    rw [foldLoadMulxDirs_filterMap_label ds] at hge
    omega

public theorem foldLoadMulxDirs_ne_nil_of_ne_nil {ds : List Directive} (hne : ds ≠ []) :
    foldLoadMulxDirs ds ≠ [] := by
  cases ds with
  | nil => exact absurd rfl hne
  | cons d rest =>
    have haux : ∀ (acc : Array Directive) (xs : List Directive),
        0 < acc.size → foldLoadMulxDirsAux acc xs ≠ [] := by
      intro acc xs hpos
      induction acc, xs using foldLoadMulxDirsAux.induct with
      | case1 acc =>
        intro h; rw [foldLoadMulxDirsAux] at h
        have hlen := congrArg List.length h
        simp only [Array.length_toList, List.length_nil] at hlen; omega
      | case2 acc x =>
        intro h; rw [foldLoadMulxDirsAux] at h
        have hlen := congrArg List.length h; simp at hlen
      | case3 acc d1 d2 tl dp h ih =>
        rw [foldLoadMulxDirsAux]; simp only [h]; exact ih (by simp)
      | case4 acc d1 d2 tl h ih =>
        rw [foldLoadMulxDirsAux]; simp only [h]; exact ih (by simp)
    cases rest with
    | nil => simp [foldLoadMulxDirs, foldLoadMulxDirsAux]
    | cons d2 tl =>
      unfold foldLoadMulxDirs foldLoadMulxDirsAux
      split <;> exact haux _ _ (by simp)

/-! ## 2. 2→1 `mov; mulx` Semantic Equivalence & Pure-Directive Congruence -/

private theorem load_congr (s : MachineData) (addr : BitVec 64) (w : Width)
    {r1 r2 : w.type → MachineData → Effects} {P1 P2 : MachineState → Prop}
    (hr : ∀ v s', (r1 v s').All P1 ↔ (r2 v s').All P2) :
    (s.load addr w r1).All P1 ↔ (s.load addr w r2).All P2 := by
  dsimp only [MachineData.load, MachineData.loadBytes, Kraken.Effects.loadBytes]
  rw [Kraken.Effects.All_require_read_access, Kraken.Effects.All_require_read_access]
  cases Mem.loadBytes s.dmem addr w.bytes <;> simp [Kraken.Effects.All, hr]

private theorem bv32_zeroExtend64_take32 (v : BitVec 32) :
    ((v.zeroExtend 64).drop 0).take 32 = v := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp [BitVec.take, BitVec.drop, hi, show i < 64 by omega]

private theorem bv64_drop0_take64 (v : BitVec 64) : ((v.drop 0).take 64) = v := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp [BitVec.take, BitVec.drop, hi]

private theorem reg64s_set_triple_overwrite (regs : Reg64s) (r rlo rhi : Reg64)
    (hmem : r = rlo ∨ r = rhi) (v0 vlo vhi : BitVec 64) :
    ((regs.set64 r v0).set64 rlo vlo).set64 rhi vhi = (regs.set64 rlo vlo).set64 rhi vhi := by
  rcases hmem with rfl | rfl
  · rw [Reg64s.set64_set64_same]
  · by_cases hEq : rlo = r
    · subst hEq; simp only [Reg64s.set64_set64_same]
    · rw [Reg64s.set64_set64_comm _ _ _ _ _ (Ne.symm hEq), Reg64s.set64_set64_same]

/-- **Core 2→1 soundness theorem:** `mov{l,q} a, %r; mulx %r, lo, hi` and `mulx a, lo, hi` produce
identical `Effects.All` outcomes under any two `Labels` and PC spans. -/
public theorem foldLoadMulxStep_effects_iff {L1 L2 : Labels} {d1 d2 dp : Directive}
    (h : foldLoadMulxStep? d1 d2 = some dp) (s : MachineData) (p1 p2 p' : Std.Rco Int64)
    (next1 next2 : MachineData → Effects) (jmp1 jmp2 jmp' : Int64 → MachineData → Effects)
    (P1 P2 : MachineState → Prop)
    (hnext : ∀ s', (next1 s').All P1 ↔ (next2 s').All P2) :
    (@Directive.interp L1 d1 s p1
      (fun s₁ => @Directive.interp L1 d2 s₁ p2 next1 jmp2) jmp1).All P1 ↔
      (@Directive.interp L2 dp s p' next2 jmp').All P2 := by
  obtain ⟨w, r, rhi, rlo, a, hw, hne, hmem, ha, rfl, rfl, rfl⟩ := foldLoadMulxStep_spec h
  letI : AddressSize := .mk .W64
  dsimp only [Directive.interp, Instr.interp, Operation.interp, Operand.interp, RegOrMem.interp,
    MachineData.set, MachineData.setReg, Kraken.Effects.All]
  rw [@x64AddrPure_interp_eq L1 L2 _ a ha s.regs p1 p']
  refine load_congr s (@AddrExpr.interp L2 _ a s.regs p') w fun val s' => ?_
  dsimp only [Kraken.Effects.All]
  rcases hw with rfl | rfl
  · dsimp only [Reg64s.set, Reg64s.get, Reg.base, Reg.offset, Width.bits]
    rw [Reg64s.get64_set64_same, Reg64s.get64_set64_of_ne _ _ _ _ hne,
      bv32_zeroExtend64_take32, reg64s_set_triple_overwrite _ r rlo rhi hmem]
    exact hnext _
  · dsimp only [Reg64s.set, Reg64s.get, Reg.base, Reg.offset, Width.bits]
    rw [Reg64s.get64_set64_same, Reg64s.get64_set64_of_ne _ _ _ _ hne,
      bv64_drop0_take64, reg64s_set_triple_overwrite _ r rlo rhi hmem]
    exact hnext _

/-- Pure straightline x86-64/AVX directives interpret identically under any `Labels` and PC span. -/
private theorem x64DirPure_all_iff {L1 L2 : Labels} {d : Directive} (hp : x64DirPure d = true)
    (s : MachineData) (p1 p2 : Std.Rco Int64)
    (next1 next2 : MachineData → Effects) (jmp1 jmp2 : Int64 → MachineData → Effects)
    (P1 P2 : MachineState → Prop)
    (hnext : ∀ s', (next1 s').All P1 ↔ (next2 s').All P2) :
    (@Directive.interp L1 d s p1 next1 jmp1).All P1 ↔
      (@Directive.interp L2 d s p2 next2 jmp2).All P2 := by
  cases d with
  | label _ | byteArray _ | word _ _ | align _ _ | nop _ | nops _ => nomatch hp
  | instr ins =>
    cases ins with
    | regular addr_sz _ _ =>
      letI : AddressSize := .mk addr_sz
      constructor <;> intro h
      · exact x64OpStraightPure_zip hp s p1 p1 p2 h h fun s' ha _ => (hnext s').mp ha
      · exact x64OpStraightPure_zip hp s p2 p2 p1 h h fun s' ha _ => (hnext s').mpr ha
    | avx addr_sz _ _ =>
      letI : AddressSize := .mk addr_sz
      constructor <;> intro h
      · exact x64AvxOpPure_zip hp s p1 p1 p2 h h fun s' ha _ => (hnext s').mp ha
      · exact x64AvxOpPure_zip hp s p2 p2 p1 h h fun s' ha _ => (hnext s').mpr ha

private theorem foldLoadMulxStep_pure {d1 d2 dp : Directive}
    (h : foldLoadMulxStep? d1 d2 = some dp) :
    x64DirPure d1 = true ∧ x64DirPure d2 = true ∧ x64DirPure dp = true := by
  obtain ⟨_, _, _, _, a, _, _, _, ha, rfl, rfl, rfl⟩ := foldLoadMulxStep_spec h
  exact ⟨by simpa [x64DirPure, x64OpStraightPure, x64RmPure, x64OpdPure] using ha,
    rfl, by simpa [x64DirPure, x64OpStraightPure, x64RmPure] using ha⟩

/-- True iff `d` can participate as `d1` or `d2` of a `foldLoadMulxStep?` match. -/
private theorem foldLoadMulxStep_cand {d1 d2 dp : Directive}
    (h : foldLoadMulxStep? d1 d2 = some dp) :
    isFoldCand d1 = true ∧ isFoldCand d2 = true := by
  obtain ⟨w, _, _, _, _, hw, _, _, _, rfl, rfl, _⟩ := foldLoadMulxStep_spec h
  rcases hw with rfl | rfl <;> exact ⟨rfl, rfl⟩

/-! ## 3. `FoldAddr`, `FoldHost`, `foldMach`, and Bidirectional Bisimulation -/

/-- Virtual address for the folded-code simulation machine: either a real address in `base` or
the unique virtual mid-point between `d1` and `d2` inside a `.folded` chunk. -/
public inductive FoldAddr
  | real (a : Int64)
  | mid (cIdx pIdx : Nat)
  deriving DecidableEq

public structure FoldState where
  data : MachineData
  pc : FoldAddr

public structure FoldHost where
  base : x64Mach.Host
  origCode : List Directive
  k0 : Nat
  hk0 : k0 + (foldLoadMulxDirs origCode).length ≤ (x64Mach.prog base).length
  hInfix : (foldLoadMulxDirs origCode).IsInfixAt (x64Mach.prog base) k0

@[expose] public def foldOrigProg (hf : FoldHost) : List Directive :=
  (x64Mach.prog hf.base).take hf.k0 ++ hf.origCode ++
    (x64Mach.prog hf.base).drop (hf.k0 + (foldLoadMulxDirs hf.origCode).length)

public theorem origCode_infix_foldOrigProg (hf : FoldHost) :
    hf.origCode.IsInfixAt (foldOrigProg hf) hf.k0 := by
  rw [List.IsInfixAt, foldOrigProg, List.append_assoc,
    List.drop_left' (List.length_take_of_le (Nat.le_trans (Nat.le_add_right _ _) hf.hk0))]
  exact ⟨_, rfl⟩

@[expose] public def foldChunkOutPos (cs : List FoldChunk) (cIdx : Nat) : Nat :=
  ((cs.take cIdx).flatMap FoldChunk.out).length

private theorem foldChunkOutPos_succ (c : FoldChunk) (rest : List FoldChunk) (c' : Nat) :
    foldChunkOutPos (c :: rest) (c' + 1) = c.out.length + foldChunkOutPos rest c' := by
  dsimp only [foldChunkOutPos]
  rw [List.take_succ_cons, List.flatMap_cons, List.length_append]

private theorem foldChunkOutPos_getElem_folded {cs : List FoldChunk} {cIdx : Nat}
    {d1 d2 dp : Directive} {hf : foldLoadMulxStep? d1 d2 = some dp}
    (hc : cs[cIdx]? = some (.folded d1 d2 dp hf)) :
    (cs.flatMap FoldChunk.out)[foldChunkOutPos cs cIdx]? = some dp := by
  induction cs generalizing cIdx with
  | nil => simp at hc
  | cons c rest ih =>
    cases cIdx with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hc; subst hc
      simp [foldChunkOutPos, FoldChunk.out]
    | succ c' =>
      simp only [List.getElem?_cons_succ] at hc
      rw [foldChunkOutPos_succ, List.flatMap_cons,
        List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
      exact ih hc

public inductive FoldChunkPos
  | atBase (pIdx : Nat)
  | inFold (cIdx pIdx : Nat)
  deriving DecidableEq

private def FoldChunkPos.shift (dc dp : Nat) : FoldChunkPos → FoldChunkPos
  | .atBase p => .atBase (p + dp)
  | .inFold c p => .inFold (c + dc) (p + dp)

@[expose] public def FoldChunkPos.basePos : FoldChunkPos → Nat
  | .atBase p => p
  | .inFold _ p => p

@[expose] public def mapFoldPos : List FoldChunk → Nat → Nat → Nat → FoldChunkPos
  | [], _, pIdx, off => .atBase (pIdx + off)
  | .single _ :: rest, cIdx, pIdx, off =>
    if off = 0 then .atBase pIdx else mapFoldPos rest (cIdx + 1) (pIdx + 1) (off - 1)
  | .folded _ _ _ _ :: rest, cIdx, pIdx, off =>
    if off = 0 then .atBase pIdx
    else if off = 1 then .inFold cIdx pIdx
    else mapFoldPos rest (cIdx + 1) (pIdx + 1) (off - 2)

private theorem mapFoldPos_shift (cs : List FoldChunk) (cIdx dc pIdx dp off : Nat) :
    mapFoldPos cs (cIdx + dc) (pIdx + dp) off = (mapFoldPos cs cIdx pIdx off).shift dc dp := by
  induction cs generalizing cIdx pIdx off with
  | nil => simp [mapFoldPos, FoldChunkPos.shift, Nat.add_right_comm]
  | cons c rest ih =>
    cases c with
    | single _ =>
      dsimp only [mapFoldPos]; split
      · rfl
      · rw [Nat.add_right_comm cIdx dc 1, Nat.add_right_comm pIdx dp 1]
        exact ih (cIdx + 1) (pIdx + 1) (off - 1)
    | folded _ _ _ _ =>
      dsimp only [mapFoldPos]; split
      · rfl
      · split
        · rfl
        · rw [Nat.add_right_comm cIdx dc 1, Nat.add_right_comm pIdx dp 1]
          exact ih (cIdx + 1) (pIdx + 1) (off - 2)

private theorem mapFoldPos_zero (cs : List FoldChunk) (cIdx pIdx : Nat) :
    mapFoldPos cs cIdx pIdx 0 = .atBase pIdx := by
  cases cs with
  | nil => simp [mapFoldPos]
  | cons c _ => cases c <;> simp [mapFoldPos]

private theorem mapFoldPos_ge_len (cs : List FoldChunk) (cIdx pIdx off : Nat)
    (hge : (cs.flatMap FoldChunk.orig).length ≤ off) :
    mapFoldPos cs cIdx pIdx off =
      .atBase (pIdx + (cs.flatMap FoldChunk.out).length +
        (off - (cs.flatMap FoldChunk.orig).length)) := by
  induction cs generalizing cIdx pIdx off with
  | nil => simp [mapFoldPos]
  | cons c rest ih =>
    simp only [List.flatMap_cons, List.length_append] at hge ⊢
    cases c with
    | single _ =>
      dsimp only [FoldChunk.orig, FoldChunk.out, List.length_singleton] at hge ⊢
      have hne0 : off ≠ 0 := by omega
      simp only [mapFoldPos, hne0, ↓reduceIte]
      rw [ih (cIdx + 1) (pIdx + 1) (off - 1) (by omega)]
      congr 1; omega
    | folded _ _ _ _ =>
      dsimp only [FoldChunk.orig, FoldChunk.out, List.length_cons, List.length_nil] at hge ⊢
      have hne0 : off ≠ 0 := by omega
      have hne1 : off ≠ 1 := by omega
      simp only [mapFoldPos, hne0, hne1, ↓reduceIte]
      rw [ih (cIdx + 1) (pIdx + 1) (off - 2) (by omega)]
      congr 1; omega

private theorem mapFoldPos_atBase_spec (cs : List FoldChunk) (off pIdx : Nat)
    (hlt : off < (cs.flatMap FoldChunk.orig).length)
    (hm : mapFoldPos cs 0 0 off = .atBase pIdx) :
    pIdx < (cs.flatMap FoldChunk.out).length ∧
      ((∃ d, (cs.flatMap FoldChunk.orig)[off]? = some d ∧
          (cs.flatMap FoldChunk.out)[pIdx]? = some d ∧
          mapFoldPos cs 0 0 (off + 1) = .atBase (pIdx + 1)) ∨
       (∃ cIdx d1 d2 dp h,
          cs[cIdx]? = some (.folded d1 d2 dp h) ∧
          pIdx = foldChunkOutPos cs cIdx ∧
          (cs.flatMap FoldChunk.orig)[off]? = some d1 ∧
          (cs.flatMap FoldChunk.out)[pIdx]? = some dp ∧
          mapFoldPos cs 0 0 (off + 1) = .inFold cIdx pIdx)) := by
  induction cs generalizing off pIdx with
  | nil => simp at hlt
  | cons c rest ih =>
    simp only [List.flatMap_cons, List.length_append] at hlt ⊢
    cases c with
    | single d =>
      dsimp only [FoldChunk.orig, FoldChunk.out, List.length_singleton] at hlt ⊢
      by_cases h0 : off = 0
      · subst h0
        simp only [mapFoldPos, ↓reduceIte, FoldChunkPos.atBase.injEq] at hm; subst hm
        refine ⟨by omega, Or.inl ⟨d, rfl, rfl, ?_⟩⟩
        rw [mapFoldPos]; simp only [Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false, ↓reduceIte]
        rw [show (0 + 1 - 1) = 0 by omega, mapFoldPos_zero]
      · simp only [mapFoldPos, h0, ↓reduceIte] at hm
        rw [show (1 : Nat) = 0 + 1 from rfl, mapFoldPos_shift] at hm
        cases hmr : mapFoldPos rest 0 0 (off - 1) with
        | inFold _ _ => rw [hmr] at hm; cases hm
        | atBase p' =>
          rw [hmr, FoldChunkPos.shift, FoldChunkPos.atBase.injEq] at hm; subst hm
          obtain ⟨hp', hdisj⟩ := ih (off - 1) p' (by omega) hmr
          refine ⟨by omega, ?_⟩
          have hgetO : (d :: rest.flatMap FoldChunk.orig)[off]? =
              (rest.flatMap FoldChunk.orig)[off - 1]? := by
            cases off with | zero => exact absurd rfl h0 | succ k => rfl
          have hgetP : (d :: rest.flatMap FoldChunk.out)[p' + 1]? =
              (rest.flatMap FoldChunk.out)[p']? := rfl
          have hnext : mapFoldPos (.single d :: rest) 0 0 (off + 1) =
              (mapFoldPos rest 0 0 (off - 1 + 1)).shift 1 1 := by
            dsimp only [mapFoldPos]
            simp only [Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false, ↓reduceIte]
            rw [show off + 1 - 1 = off - 1 + 1 by omega]
            simpa using mapFoldPos_shift rest 0 1 0 1 (off - 1 + 1)
          rcases hdisj with ⟨d', ho, hp, hn⟩ | ⟨cIdx, d1, d2, dp, h, hc, hppos, ho, hp, hn⟩
          · refine Or.inl ⟨d', by simpa [hgetO] using ho, by simpa [hgetP] using hp, ?_⟩
            rw [hnext, hn]; rfl
          · refine Or.inr ⟨cIdx + 1, d1, d2, dp, h, by simpa using hc, ?_,
              by simpa [hgetO] using ho, by simpa [hgetP] using hp, ?_⟩
            · rw [foldChunkOutPos_succ]; simp [FoldChunk.out]; omega
            · rw [hnext, hn]; rfl
    | folded d1 d2 dp h =>
      dsimp only [FoldChunk.orig, FoldChunk.out, List.length_cons, List.length_nil] at hlt ⊢
      by_cases h0 : off = 0
      · subst h0
        simp only [mapFoldPos, ↓reduceIte, FoldChunkPos.atBase.injEq] at hm; subst hm
        refine ⟨by omega, Or.inr ⟨0, d1, d2, dp, h, rfl, rfl, rfl, rfl, ?_⟩⟩
        simp [mapFoldPos]
      · by_cases h1 : off = 1
        · subst h1; simp [mapFoldPos] at hm
        · simp only [mapFoldPos, h0, h1, ↓reduceIte] at hm
          rw [show (1 : Nat) = 0 + 1 from rfl, mapFoldPos_shift] at hm
          cases hmr : mapFoldPos rest 0 0 (off - 2) with
          | inFold _ _ => rw [hmr] at hm; cases hm
          | atBase p' =>
            rw [hmr, FoldChunkPos.shift, FoldChunkPos.atBase.injEq] at hm; subst hm
            obtain ⟨hp', hdisj⟩ := ih (off - 2) p' (by omega) hmr
            refine ⟨by omega, ?_⟩
            have hgetO : (d1 :: d2 :: rest.flatMap FoldChunk.orig)[off]? =
                (rest.flatMap FoldChunk.orig)[off - 2]? := by
              cases off with
              | zero => exact absurd rfl h0
              | succ k => cases k with | zero => exact absurd rfl h1 | succ m => rfl
            have hgetP : (dp :: rest.flatMap FoldChunk.out)[p' + 1]? =
                (rest.flatMap FoldChunk.out)[p']? := rfl
            have hnext : mapFoldPos (.folded d1 d2 dp h :: rest) 0 0 (off + 1) =
                (mapFoldPos rest 0 0 (off - 2 + 1)).shift 1 1 := by
              dsimp only [mapFoldPos]
              have hne1 : off + 1 ≠ 1 := by omega
              simp only [Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false, hne1, ↓reduceIte]
              rw [show off + 1 - 2 = off - 2 + 1 by omega]
              simpa using mapFoldPos_shift rest 0 1 0 1 (off - 2 + 1)
            rcases hdisj with ⟨d', ho, hp, hn⟩ | ⟨cIdx, d1', d2', dp', h', hc, hppos, ho, hp, hn⟩
            · refine Or.inl ⟨d', by simpa [hgetO] using ho, by simpa [hgetP] using hp, ?_⟩
              rw [hnext, hn]; rfl
            · refine Or.inr ⟨cIdx + 1, d1', d2', dp', h', by simpa using hc, ?_,
                by simpa [hgetO] using ho, by simpa [hgetP] using hp, ?_⟩
              · rw [foldChunkOutPos_succ]; simp [FoldChunk.out]; omega
              · rw [hnext, hn]; rfl

private theorem mapFoldPos_inFold_spec (cs : List FoldChunk) (off cIdx pIdx : Nat)
    (hm : mapFoldPos cs 0 0 off = .inFold cIdx pIdx) :
    ∃ d1 d2 dp h,
      cs[cIdx]? = some (.folded d1 d2 dp h) ∧
      pIdx = foldChunkOutPos cs cIdx ∧
      pIdx < (cs.flatMap FoldChunk.out).length ∧
      (cs.flatMap FoldChunk.orig)[off]? = some d2 ∧
      mapFoldPos cs 0 0 (off + 1) = .atBase (pIdx + 1) := by
  induction cs generalizing off cIdx pIdx with
  | nil => simp [mapFoldPos] at hm
  | cons c rest ih =>
    cases c with
    | single d =>
      by_cases h0 : off = 0
      · subst h0; simp [mapFoldPos] at hm
      · simp only [mapFoldPos, h0, ↓reduceIte] at hm
        rw [show (1 : Nat) = 0 + 1 from rfl, mapFoldPos_shift] at hm
        cases hmr : mapFoldPos rest 0 0 (off - 1) with
        | atBase _ => rw [hmr] at hm; cases hm
        | inFold c' p' =>
          rw [hmr, FoldChunkPos.shift, FoldChunkPos.inFold.injEq] at hm
          rcases hm with ⟨rfl, rfl⟩
          obtain ⟨d1, d2, dp, h, hc, hppos, hplt, ho, hn⟩ := ih (off - 1) c' p' hmr
          have hgetO : (d :: rest.flatMap FoldChunk.orig)[off]? =
              (rest.flatMap FoldChunk.orig)[off - 1]? := by
            cases off with | zero => exact absurd rfl h0 | succ k => rfl
          refine ⟨d1, d2, dp, h, by simpa using hc, ?_, ?_, ?_, ?_⟩
          · rw [foldChunkOutPos_succ]; simp only [FoldChunk.out, List.length_singleton]; omega
          · simp only [List.flatMap_cons, FoldChunk.out, List.length_append, List.length_singleton]
            omega
          · simpa [List.flatMap_cons, FoldChunk.orig, hgetO] using ho
          · dsimp only [mapFoldPos]
            simp only [Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false, ↓reduceIte]
            rw [show off + 1 - 1 = off - 1 + 1 by omega, show (1 : Nat) = 0 + 1 from rfl,
              mapFoldPos_shift, hn]; rfl
    | folded d1 d2 dp h =>
      by_cases h0 : off = 0
      · subst h0; simp [mapFoldPos] at hm
      · by_cases h1 : off = 1
        · subst h1
          simp only [mapFoldPos, ↓reduceIte] at hm
          rcases hm with ⟨rfl, rfl⟩
          refine ⟨d1, d2, dp, h, rfl, rfl, by simp [FoldChunk.out], rfl, ?_⟩
          dsimp only [mapFoldPos]
          simp only [show (1 + 1 : Nat) ≠ 0 by decide, show (1 + 1 : Nat) ≠ 1 by decide,
            ↓reduceIte, show 1 + 1 - 2 = 0 by decide]
          exact mapFoldPos_zero rest 1 1
        · simp only [mapFoldPos, h0, h1, ↓reduceIte] at hm
          rw [show (1 : Nat) = 0 + 1 from rfl, mapFoldPos_shift] at hm
          cases hmr : mapFoldPos rest 0 0 (off - 2) with
          | atBase _ => rw [hmr] at hm; cases hm
          | inFold c' p' =>
            rw [hmr, FoldChunkPos.shift, FoldChunkPos.inFold.injEq] at hm
            rcases hm with ⟨rfl, rfl⟩
            obtain ⟨d1', d2', dp', h', hc, hppos, hplt, ho, hn⟩ := ih (off - 2) c' p' hmr
            have hgetO : (d1 :: d2 :: rest.flatMap FoldChunk.orig)[off]? =
                (rest.flatMap FoldChunk.orig)[off - 2]? := by
              cases off with
              | zero => exact absurd rfl h0
              | succ k => cases k with | zero => exact absurd rfl h1 | succ m => rfl
            refine ⟨d1', d2', dp', h', by simpa using hc, ?_, ?_, ?_, ?_⟩
            · rw [foldChunkOutPos_succ]; simp only [FoldChunk.out, List.length_singleton]; omega
            · simp only [List.flatMap_cons, FoldChunk.out, List.length_append,
              List.length_singleton]
              omega
            · simpa [List.flatMap_cons, FoldChunk.orig, hgetO] using ho
            · dsimp only [mapFoldPos]
              have hne1 : off + 1 ≠ 1 := by omega
              simp only [Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false, hne1, ↓reduceIte]
              rw [show off + 1 - 2 = off - 2 + 1 by omega, show (1 : Nat) = 0 + 1 from rfl,
                mapFoldPos_shift, hn]; rfl

private theorem mapFoldPos_basePos_mono (cs : List FoldChunk) {cIdx pIdx off1 off2 : Nat}
    (hle : off1 ≤ off2) :
    (mapFoldPos cs cIdx pIdx off1).basePos ≤ (mapFoldPos cs cIdx pIdx off2).basePos := by
  have hge : ∀ (cs' : List FoldChunk) (c p o : Nat), p ≤ (mapFoldPos cs' c p o).basePos := by
    intro cs'
    induction cs' with
    | nil => intros; simp [mapFoldPos, FoldChunkPos.basePos]
    | cons x tl ih' =>
      intro c p o
      cases x with
      | single _ =>
        dsimp only [mapFoldPos]; split
        · exact Nat.le_refl _
        · exact Nat.le_trans (Nat.le_succ _) (ih' _ _ _)
      | folded _ _ _ _ =>
        dsimp only [mapFoldPos]; split
        · exact Nat.le_refl _
        · split
          · exact Nat.le_refl _
          · exact Nat.le_trans (Nat.le_succ _) (ih' _ _ _)
  induction cs generalizing cIdx pIdx off1 off2 with
  | nil => simp [mapFoldPos, FoldChunkPos.basePos]; omega
  | cons c rest ih =>
    cases c with
    | single _ =>
      dsimp only [mapFoldPos]
      by_cases h1 : off1 = 0
      · subst h1; simp only [↓reduceIte, FoldChunkPos.basePos]
        by_cases h2 : off2 = 0
        · simp [h2]
        · simp only [h2, ↓reduceIte]
          exact Nat.le_trans (Nat.le_succ _) (hge _ _ _ _)
      · have h2 : off2 ≠ 0 := by omega
        simp only [h1, h2, ↓reduceIte]
        exact ih (by omega)
    | folded _ _ _ _ =>
      dsimp only [mapFoldPos]
      by_cases h1 : off1 = 0
      · subst h1; simp only [↓reduceIte, FoldChunkPos.basePos]
        by_cases h2 : off2 = 0
        · simp [h2]
        · by_cases h2' : off2 = 1
          · simp [h2']
          · simp only [h2, h2', ↓reduceIte]
            exact Nat.le_trans (Nat.le_succ _) (hge _ _ _ _)
      · by_cases h1' : off1 = 1
        · subst h1'; have h2 : off2 ≠ 0 := by omega
          simp only [show (1 : Nat) ≠ 0 by decide, ↓reduceIte, h2, FoldChunkPos.basePos]
          by_cases h2' : off2 = 1
          · simp [h2']
          · simp only [h2', ↓reduceIte]
            exact Nat.le_trans (Nat.le_succ _) (hge _ _ _ _)
        · have h2 : off2 ≠ 0 := by omega
          have h2' : off2 ≠ 1 := by omega
          simp only [h1, h1', h2, h2', ↓reduceIte]
          exact ih (by omega)

public theorem mapFoldPos_label_preimage (cs : List FoldChunk) {pIdx : Nat} {l : Sym}
    (hp : (cs.flatMap FoldChunk.out)[pIdx]? = some (.label l)) :
    ∃ off < (cs.flatMap FoldChunk.orig).length,
      mapFoldPos cs 0 0 off = .atBase pIdx ∧
      (cs.flatMap FoldChunk.orig)[off]? = some (.label l) := by
  induction cs generalizing pIdx with
  | nil => simp at hp
  | cons c rest ih =>
    simp only [List.flatMap_cons] at hp ⊢
    cases c with
    | single d =>
      dsimp only [FoldChunk.out, FoldChunk.orig] at hp ⊢
      cases pIdx with
      | zero =>
        simp only [List.cons_append, List.nil_append, List.getElem?_cons_zero,
          Option.some.injEq] at hp; subst hp
        exact ⟨0, by simp, rfl, rfl⟩
      | succ p' =>
        simp only [List.cons_append, List.nil_append, List.getElem?_cons_succ] at hp
        obtain ⟨off, hlt, hm, ho⟩ := ih hp
        refine ⟨off + 1, by simp only [List.cons_append, List.nil_append, List.length_cons]; omega,
          ?_, by simpa using ho⟩
        dsimp only [mapFoldPos]
        simp only [Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false, ↓reduceIte,
          show off + 1 - 1 = off by omega]
        rw [show (1 : Nat) = 0 + 1 from rfl, mapFoldPos_shift, hm]; rfl
    | folded d1 d2 dp h =>
      dsimp only [FoldChunk.out, FoldChunk.orig] at hp ⊢
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, rfl⟩ := foldLoadMulxStep_spec h
      cases pIdx with
      | zero => simp at hp
      | succ p' =>
        simp only [List.cons_append, List.nil_append, List.getElem?_cons_succ] at hp
        obtain ⟨off, hlt, hm, ho⟩ := ih hp
        refine ⟨off + 2, by simp only [List.cons_append, List.nil_append, List.length_cons]; omega,
          ?_, by simpa using ho⟩
        dsimp only [mapFoldPos]
        simp only [show off + 2 ≠ 0 by omega, show off + 2 ≠ 1 by omega, ↓reduceIte,
          show off + 2 - 2 = off by omega]
        rw [show (1 : Nat) = 0 + 1 from rfl, mapFoldPos_shift, hm]; rfl

@[expose] public def foldAddrOf (hf : FoldHost) (idx : Nat) : FoldAddr :=
  if idx < hf.k0 then
    .real (x64Mach.addrOf hf.base idx)
  else
    match mapFoldPos (foldChunks hf.origCode) 0 0 (idx - hf.k0) with
    | .atBase pIdx => .real (x64Mach.addrOf hf.base (hf.k0 + pIdx))
    | .inFold cIdx pIdx => .mid cIdx pIdx

@[expose] public def baseIdxOf (hf : FoldHost) (idx : Nat) : Nat :=
  if idx < hf.k0 then idx
  else hf.k0 + (mapFoldPos (foldChunks hf.origCode) 0 0 (idx - hf.k0)).basePos

@[expose] public def foldStep (hf : FoldHost) : FoldState → (FoldState → Prop) → Prop
  | ⟨d, .real a⟩, post =>
    letI := hf.base
    step1 Host.exe ⟨d, a⟩ (fun ms => post ⟨ms.data, .real ms.pc⟩) ∨
    ∃ cIdx, a = Host.addrOf (hf.k0 + foldChunkOutPos (foldChunks hf.origCode) cIdx) ∧
      match (foldChunks hf.origCode)[cIdx]? with
      | some (.folded d1 _ _ _) =>
        let pIdx := foldChunkOutPos (foldChunks hf.origCode) cIdx
        (d1.interp d ⟨Host.addrOf (hf.k0 + pIdx), Host.addrOf (hf.k0 + pIdx + 1)⟩
          (fun s' => .done ⟨s', Host.addrOf (hf.k0 + pIdx + 1)⟩)
          (fun a' s' => .done ⟨s', a'⟩)).All
            (fun ms => post ⟨ms.data, .mid cIdx pIdx⟩)
      | _ => False
  | ⟨d, .mid cIdx pIdx⟩, post =>
    letI := hf.base
    match (foldChunks hf.origCode)[cIdx]? with
    | some (.folded _ d2 _ _) =>
      (d2.interp d ⟨Host.addrOf (hf.k0 + pIdx), Host.addrOf (hf.k0 + pIdx + 1)⟩
        (fun s' => .done ⟨s', Host.addrOf (hf.k0 + pIdx + 1)⟩)
        (fun a' s' => .done ⟨s', a'⟩)).All
          (fun ms => post ⟨ms.data, .real (Host.addrOf (hf.k0 + pIdx + 1))⟩)
    | _ => False

public theorem foldMach_ofBits_addrBits {a : FoldAddr}
    (hv : FoldAddr.casesOn (motive := fun _ => Prop) a (fun _ => True) (fun _ _ => False)) :
    FoldAddr.real (Int64.ofBitVec
      (FoldAddr.casesOn (motive := fun _ => BitVec 64) a
        (fun a' => a'.toBitVec) (fun _ _ => 0#64))) = a := by
  cases a with
  | real a' => exact congrArg FoldAddr.real (Int64.ofBitVec_toBitVec a')
  | mid _ _ => exact False.elim hv

@[reducible, expose] public def foldMach : Machine Reg64 RegMm CondCode Directive where
  MData := MachineData
  Addr := FoldAddr
  State := FoldState
  Host := FoldHost
  getGpr := x64Mach.getGpr
  getVec := x64Mach.getVec
  evalCond := x64Mach.evalCond
  mem := x64Mach.mem
  mkState s a := ⟨s, a⟩
  pc st := st.pc
  data st := st.data
  pc_mk _ _ := rfl
  data_mk _ _ := rfl
  mk_eta _ := rfl
  prog := foldOrigProg
  addrOf := foldAddrOf
  labelAddr hf l := .real (x64Mach.labelAddr hf.base l)
  addrBits a := FoldAddr.casesOn (motive := fun _ => BitVec 64) a
    (fun a' => a'.toBitVec) (fun _ _ => 0#64)
  ofBits bv := .real (Int64.ofBitVec bv)
  addrValid a := FoldAddr.casesOn (motive := fun _ => Prop) a
    (fun _ => True) (fun _ _ => False)
  addrBits_ofBits := @Int64.toBitVec_ofBitVec
  ofBits_addrBits := @foldMach_ofBits_addrBits
  addrValid_ofBits _ := trivial
  addrValid_labelAddr _ _ := trivial
  step := foldStep

@[expose] public def FoldPost (P : MachineState → Prop) : FoldState → Prop
  | ⟨d, .real a⟩ => P ⟨d, a⟩
  | ⟨_, .mid _ _⟩ => False

private def FoldSimInv (hf : FoldHost) (P : MachineState → Prop) : FoldState → Prop
  | ⟨d, .real a⟩ => Eventually (x64Mach.step hf.base) P ⟨d, a⟩
  | ⟨d, .mid cIdx pIdx⟩ =>
    letI := hf.base
    match (foldChunks hf.origCode)[cIdx]? with
    | some (.folded _ d2 _ _) =>
      (d2.interp d ⟨Host.addrOf (hf.k0 + pIdx), Host.addrOf (hf.k0 + pIdx + 1)⟩
        (fun s' => .done ⟨s', Host.addrOf (hf.k0 + pIdx + 1)⟩)
        (fun a' s' => .done ⟨s', a'⟩)).All
          (fun ms => Eventually (x64Mach.step hf.base) P ms)
    | _ => False

private theorem effects_all_mono {eff : Effects} {P Q : MachineState → Prop}
    (h : eff.All P) (hm : ∀ st, P st → Q st) : eff.All Q := by
  induction eff with
  | done a => exact hm a h
  | unimplemented _ | gp_unaligned _ _ | divide_error | unaligned_sp _
  | nonmem_load _ _ _ _ | nonmem_store _ _ _ _ | nonmem_rmw _ _ _ _ _ => exact h
  | undefined _ ih => exact fun v => ih v (h v)
  | require_read_access _ _ ih | require_write_access _ _ ih
  | require_exec_access _ _ ih => exact ih () h

private theorem foldChunks_out_prog (hf : FoldHost) {pIdx : Nat} {d : Directive}
    (ho : ((foldChunks hf.origCode).flatMap FoldChunk.out)[pIdx]? = some d) :
    hf.base.prog[hf.k0 + pIdx]? = some d := by
  rw [foldChunks_out] at ho
  have hltp : pIdx < (foldLoadMulxDirs hf.origCode).length := (List.getElem?_eq_some_iff.mp ho).1
  have hin := List.isInfixAt_iff_getElem?.mp hf.hInfix pIdx hltp
  rw [List.getElem?_eq_getElem hltp, Option.some.injEq] at ho
  rw [hin, ho]

public theorem eventually_fold_of_x64 (hf : FoldHost) {P : MachineState → Prop}
    {st : MachineState} (h : Eventually (x64Mach.step hf.base) P st) :
    Eventually (foldMach.step hf) (FoldPost P) ⟨st.data, .real st.pc⟩ := by
  induction h with
  | done st' hp' => exact Eventually.done _ hp'
  | step st' _ hs _ ih =>
    exact Eventually.step _ _ (Or.inl (effects_all_mono hs fun ms hms => ih ms hms))
      (fun _ h => h)

public theorem x64_of_eventually_fold (hf : FoldHost) {P : MachineState → Prop}
    {s : MachineData} {a : Int64}
    (h : Eventually (foldMach.step hf) (FoldPost P) ⟨s, .real a⟩) :
    Eventually (x64Mach.step hf.base) P ⟨s, a⟩ := by
  suffices ∀ st, Eventually (foldMach.step hf) (FoldPost P) st → FoldSimInv hf P st from
    this ⟨s, .real a⟩ h
  intro st hev
  induction hev with
  | done st' hp' =>
    rcases st' with ⟨d, pc⟩
    cases pc with
    | real a' => exact Eventually.done _ hp'
    | mid _ _ => exact False.elim hp'
  | step st' mid_p hs _ ih =>
    letI := hf.base
    rcases st' with ⟨d, pc⟩
    cases pc with
    | mid cIdx pIdx =>
      dsimp only [foldMach, foldStep] at hs
      dsimp only [FoldSimInv]
      cases hch : (foldChunks hf.origCode)[cIdx]? with
      | none => rw [hch] at hs; exact False.elim hs
      | some ch =>
        cases ch with
        | single _ => rw [hch] at hs; exact False.elim hs
        | folded d1 d2 dp hfold =>
          rw [hch] at hs; dsimp only at hs ⊢
          have h2p := (foldLoadMulxStep_pure hfold).2.1
          have hms :=
            (@x64DirPure_all_iff (inferInstance : Labels) (inferInstance : Labels) d2 h2p d
            ⟨Host.addrOf (hf.k0 + pIdx), Host.addrOf (hf.k0 + pIdx + 1)⟩
            ⟨Host.addrOf (hf.k0 + pIdx), Host.addrOf (hf.k0 + pIdx + 1)⟩
            (fun s' => .done ⟨s', Host.addrOf (hf.k0 + pIdx + 1)⟩)
            (fun s' => .done ⟨s', Host.addrOf (hf.k0 + pIdx + 1)⟩)
            (fun a'' s' => .done ⟨s', a''⟩) (fun a'' s' => .done ⟨s', a''⟩)
            (fun ms => mid_p ⟨ms.data, .real (Host.addrOf (hf.k0 + pIdx + 1))⟩)
            (fun ms => ms.pc = Host.addrOf (hf.k0 + pIdx + 1) ∧
              mid_p ⟨ms.data, .real (Host.addrOf (hf.k0 + pIdx + 1))⟩)
            (fun _ => by simp only [Kraken.Effects.All]; exact ⟨fun h => ⟨trivial, h⟩,
              (·.2)⟩)).mp hs
          exact effects_all_mono hms fun ms hpair => by
            rcases ms with ⟨s', pc'⟩; cases hpair.1
            exact ih ⟨s', .real (Host.addrOf (hf.k0 + pIdx + 1))⟩ hpair.2
    | real a' =>
      dsimp only [foldMach, foldStep] at hs
      dsimp only [FoldSimInv]
      rcases hs with hx64 | ⟨cIdx, ha, hch⟩
      · exact Eventually.step _ _ (effects_all_mono hx64 fun ms hms => ih ⟨ms.data,
        .real ms.pc⟩ hms)
          (fun _ h => h)
      · cases hc : (foldChunks hf.origCode)[cIdx]? with
        | none => rw [hc] at hch; exact False.elim hch
        | some ch =>
          cases ch with
          | single _ => rw [hc] at hch; exact False.elim hch
          | folded d1 d2 dp hfold =>
            rw [hc] at hch; dsimp only at hch
            let pIdx := foldChunkOutPos (foldChunks hf.origCode) cIdx
            have hchain : (d1.interp d
                ⟨Host.addrOf (hf.k0 + pIdx), Host.addrOf (hf.k0 + pIdx + 1)⟩
                (fun s₁ => d2.interp s₁
                  ⟨Host.addrOf (hf.k0 + pIdx), Host.addrOf (hf.k0 + pIdx + 1)⟩
                  (fun s' => .done ⟨s', Host.addrOf (hf.k0 + pIdx + 1)⟩)
                  (fun a'' s' => .done ⟨s', a''⟩))
                (fun a'' s' => .done ⟨s', a''⟩)).All
                  (fun ms => Eventually (x64Mach.step hf.base) P ms) := by
              have h1p := (foldLoadMulxStep_pure hfold).1
              have h1 := effects_all_mono hch fun ms hms => by
                have hm := ih ⟨ms.data, .mid cIdx pIdx⟩ hms
                dsimp only [FoldSimInv] at hm; rw [hc] at hm; exact hm
              exact (x64DirPure_all_iff h1p d
                ⟨Host.addrOf (hf.k0 + pIdx), Host.addrOf (hf.k0 + pIdx + 1)⟩
                ⟨Host.addrOf (hf.k0 + pIdx), Host.addrOf (hf.k0 + pIdx + 1)⟩
                (fun s₁ => .done ⟨s₁, Host.addrOf (hf.k0 + pIdx + 1)⟩)
                (fun s₁ => d2.interp s₁
                  ⟨Host.addrOf (hf.k0 + pIdx), Host.addrOf (hf.k0 + pIdx + 1)⟩
                  (fun s' => .done ⟨s', Host.addrOf (hf.k0 + pIdx + 1)⟩)
                  (fun a'' s' => .done ⟨s', a''⟩))
                (fun a'' s' => .done ⟨s', a''⟩) (fun a'' s' => .done ⟨s', a''⟩)
                (fun ms => (d2.interp ms.data
                  ⟨Host.addrOf (hf.k0 + pIdx), Host.addrOf (hf.k0 + pIdx + 1)⟩
                  (fun s' => .done ⟨s', Host.addrOf (hf.k0 + pIdx + 1)⟩)
                  (fun a'' s' => .done ⟨s', a''⟩)).All
                    (fun ms' => Eventually (x64Mach.step hf.base) P ms'))
                (fun ms => Eventually (x64Mach.step hf.base) P ms)
                (fun _ => Iff.rfl)).mp h1
            have hdp := (@foldLoadMulxStep_effects_iff (inferInstance : Labels)
              (inferInstance : Labels) d1 d2 dp hfold d
              ⟨Host.addrOf (hf.k0 + pIdx), Host.addrOf (hf.k0 + pIdx + 1)⟩
              ⟨Host.addrOf (hf.k0 + pIdx), Host.addrOf (hf.k0 + pIdx + 1)⟩
              ⟨Host.addrOf (hf.k0 + pIdx), Host.addrOf (hf.k0 + pIdx + 1)⟩
              (fun s' => .done ⟨s', Host.addrOf (hf.k0 + pIdx + 1)⟩)
              (fun s' => .done ⟨s', Host.addrOf (hf.k0 + pIdx + 1)⟩)
              (fun a'' s' => .done ⟨s', a''⟩) (fun a'' s' => .done ⟨s', a''⟩)
              (fun a'' s' => .done ⟨s', a''⟩)
              (fun ms => Eventually (x64Mach.step hf.base) P ms)
              (fun ms => Eventually (x64Mach.step hf.base) P ms)
              (fun _ => Iff.rfl)).mp hchain
            have hprog : hf.base.prog[hf.k0 + pIdx]? = some dp :=
              foldChunks_out_prog hf (foldChunkOutPos_getElem_folded hc)
            obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hdp_eq⟩ := foldLoadMulxStep_spec hfold
            have hpos : 0 < Host.layout.size (hf.k0 + pIdx) := by
              delta Kraken.Layout.size; rw [hprog, hdp_eq]; exact Host.layout.instrSize_pos _
            have hst : step1 Host.exe ⟨d, a'⟩ (fun ms => Eventually (x64Mach.step hf.base) P ms) :=
              by
              rw [ha]; exact (Host.step1_iff_interp hprog hpos).mpr hdp
            exact Eventually.step _ _ hst fun _ h => h

/-! ## 4. Positional Mapping, Pure Stepping, & Non-Fold Lifting -/

public theorem foldOrigProg_get_lt {hf : FoldHost} {idx : Nat} (hlt : idx < hf.k0) :
    (foldOrigProg hf)[idx]? = hf.base.prog[idx]? := by
  have hk0le : hf.k0 ≤ hf.base.prog.length := Nat.le_trans (Nat.le_add_right _ _) hf.hk0
  have htake : ((x64Mach.prog hf.base).take hf.k0).length = hf.k0 := List.length_take_of_le hk0le
  rw [foldOrigProg, List.append_assoc, List.getElem?_append_left (by omega),
    List.getElem?_take_of_lt hlt]

public theorem foldOrigProg_get_mid {hf : FoldHost} {idx : Nat}
    (hge : hf.k0 ≤ idx) (hlt : idx - hf.k0 < hf.origCode.length) :
    (foldOrigProg hf)[idx]? = hf.origCode[idx - hf.k0]? := by
  have hk0le : hf.k0 ≤ hf.base.prog.length := Nat.le_trans (Nat.le_add_right _ _) hf.hk0
  have htake : ((x64Mach.prog hf.base).take hf.k0).length = hf.k0 := List.length_take_of_le hk0le
  rw [foldOrigProg, List.append_assoc, List.getElem?_append_right (by omega), htake,
    List.getElem?_append_left hlt]

public theorem foldOrigProg_get_gt {hf : FoldHost} {idx : Nat}
    (hge : hf.k0 + hf.origCode.length ≤ idx) :
    (foldOrigProg hf)[idx]? =
      hf.base.prog[hf.k0 + (foldLoadMulxDirs hf.origCode).length +
        (idx - (hf.k0 + hf.origCode.length))]? := by
  have hk0le : hf.k0 ≤ hf.base.prog.length := Nat.le_trans (Nat.le_add_right _ _) hf.hk0
  have htake : ((x64Mach.prog hf.base).take hf.k0).length = hf.k0 := List.length_take_of_le hk0le
  rw [foldOrigProg, List.getElem?_append_right (by rw [List.length_append, htake]; omega),
    List.length_append, htake, List.getElem?_drop]

public theorem foldAddrOf_gt {hf : FoldHost} {idx : Nat}
    (hge : hf.k0 + hf.origCode.length ≤ idx) :
    foldAddrOf hf idx = .real (x64Mach.addrOf hf.base
      (hf.k0 + (foldLoadMulxDirs hf.origCode).length + (idx - (hf.k0 + hf.origCode.length)))) ∧
    baseIdxOf hf idx =
      hf.k0 + (foldLoadMulxDirs hf.origCode).length + (idx - (hf.k0 + hf.origCode.length)) := by
  have hnotlt : ¬(idx < hf.k0) := by omega
  have hge_orig : ((foldChunks hf.origCode).flatMap FoldChunk.orig).length ≤ idx - hf.k0 := by
    rw [foldChunks_orig]; omega
  have hm := mapFoldPos_ge_len (foldChunks hf.origCode) 0 0 (idx - hf.k0) hge_orig
  rw [foldChunks_orig, foldChunks_out, Nat.zero_add] at hm
  have hidx : hf.k0 + ((foldLoadMulxDirs hf.origCode).length + (idx - hf.k0 - hf.origCode.length)) =
      hf.k0 + (foldLoadMulxDirs hf.origCode).length + (idx - (hf.k0 + hf.origCode.length)) := by
    omega
  constructor
  · simp only [foldAddrOf, hnotlt, ↓reduceIte, hm, hidx]
  · simp only [baseIdxOf, hnotlt, ↓reduceIte, hm, FoldChunkPos.basePos, hidx]

public theorem foldOrigProg_single_step {hf : FoldHost} {k : Nat} {d : Directive}
    (hk : (foldOrigProg hf)[k]? = some d) (hnc : isFoldCand d = false) :
    hf.base.prog[baseIdxOf hf k]? = some d ∧
    baseIdxOf hf (k + 1) = baseIdxOf hf k + 1 ∧
    foldAddrOf hf k = .real (x64Mach.addrOf hf.base (baseIdxOf hf k)) ∧
    foldAddrOf hf (k + 1) = .real (x64Mach.addrOf hf.base (baseIdxOf hf k + 1)) := by
  by_cases hlt0 : k < hf.k0
  · have hget : hf.base.prog[k]? = some d := by rwa [foldOrigProg_get_lt hlt0] at hk
    have hb0 : baseIdxOf hf k = k := by simp [baseIdxOf, hlt0]
    have ha0 : foldAddrOf hf k = .real (x64Mach.addrOf hf.base k) := by simp [foldAddrOf, hlt0]
    by_cases hlt1 : k + 1 < hf.k0
    · refine ⟨by rwa [hb0], by simp [baseIdxOf, hlt0, hlt1], by rwa [hb0], ?_⟩
      simp [foldAddrOf, hlt1, hb0]
    · have heq : k + 1 = hf.k0 := by omega
      have hb1 : baseIdxOf hf (k + 1) = hf.k0 := by
        simp [baseIdxOf, heq, mapFoldPos_zero, FoldChunkPos.basePos]
      have ha1 : foldAddrOf hf (k + 1) = .real (x64Mach.addrOf hf.base hf.k0) := by
        simp [foldAddrOf, heq, mapFoldPos_zero]
      exact ⟨by rwa [hb0], by omega, by rwa [hb0], by rw [ha1, hb0, heq]⟩
  · by_cases hmid : k < hf.k0 + hf.origCode.length
    · have hoff : k - hf.k0 < ((foldChunks hf.origCode).flatMap FoldChunk.orig).length := by
        rw [foldChunks_orig]; omega
      have hgetM : ((foldChunks hf.origCode).flatMap FoldChunk.orig)[k - hf.k0]? = some d := by
        rw [foldChunks_orig, ← foldOrigProg_get_mid (by omega) (by omega)]; exact hk
      cases hm : mapFoldPos (foldChunks hf.origCode) 0 0 (k - hf.k0) with
      | inFold cIdx pIdx =>
        obtain ⟨d1, d2, dp, hfold, _, _, _, ho, _⟩ :=
          mapFoldPos_inFold_spec (foldChunks hf.origCode) (k - hf.k0) cIdx pIdx hm
        rw [hgetM] at ho; cases ho
        have := (foldLoadMulxStep_cand hfold).2; rw [hnc] at this; cases this
      | atBase pIdx =>
        obtain ⟨_, hdisj⟩ :=
          mapFoldPos_atBase_spec (foldChunks hf.origCode) (k - hf.k0) pIdx hoff hm
        rcases hdisj with ⟨d', ho, hp, hn⟩ | ⟨_, d1, d2, dp, hfold, _, _, ho, _, _⟩
        · rw [hgetM] at ho; cases ho
          have hprog := foldChunks_out_prog hf hp
          have hnotlt1 : ¬(k + 1 < hf.k0) := by omega
          have hsub : k + 1 - hf.k0 = k - hf.k0 + 1 := by omega
          have hb0 : baseIdxOf hf k = hf.k0 + pIdx := by
            simp [baseIdxOf, hlt0, hm, FoldChunkPos.basePos]
          have hb1 : baseIdxOf hf (k + 1) = hf.k0 + (pIdx + 1) := by
            simp [baseIdxOf, hnotlt1, hsub, hn, FoldChunkPos.basePos]
          have ha0 : foldAddrOf hf k = .real (x64Mach.addrOf hf.base (hf.k0 + pIdx)) := by
            simp [foldAddrOf, hlt0, hm]
          have ha1 : foldAddrOf hf (k + 1) = .real (x64Mach.addrOf hf.base (hf.k0 + (pIdx + 1))) :=
            by
            simp [foldAddrOf, hnotlt1, hsub, hn]
          exact ⟨by rwa [hb0], by omega, by rwa [hb0], by rw [ha1, hb0, Nat.add_assoc]⟩
        · rw [hgetM] at ho; cases ho
          have := (foldLoadMulxStep_cand hfold).1; rw [hnc] at this; cases this
    · have hge : hf.k0 + hf.origCode.length ≤ k := by omega
      obtain ⟨ha0, hb0⟩ := foldAddrOf_gt (hf := hf) hge
      obtain ⟨ha1, hb1⟩ := foldAddrOf_gt (hf := hf) (idx := k + 1) (Nat.le_succ_of_le hge)
      have hget : hf.base.prog[baseIdxOf hf k]? = some d := by
        rw [hb0, ← foldOrigProg_get_gt hge]; exact hk
      have hstep : baseIdxOf hf (k + 1) = baseIdxOf hf k + 1 := by
        rw [hb0, hb1]
        have hsub : k + 1 - (hf.k0 + hf.origCode.length) =
            (k - (hf.k0 + hf.origCode.length)) + 1 := by omega
        omega
      exact ⟨hget, hstep, by rw [ha0, hb0], by rw [ha1, ← hb1, hstep]⟩

public theorem origProg_pure_step {hf : FoldHost} {k : Nat} {d : Directive}
    (hk : (foldOrigProg hf)[k]? = some d) (hp : x64DirPure d = true)
    (L : Labels) (a b : Int64) (s : MachineData) (post : FoldState → Prop)
    (h : (@Directive.interp L d s ⟨a, b⟩ (fun s' => .done ⟨s', b⟩)
      (fun a' s' => .done ⟨s', a'⟩)).All (fun ms => post ⟨ms.data, foldAddrOf hf (k + 1)⟩)) :
    foldMach.step hf ⟨s, foldAddrOf hf k⟩ post := by
  letI := hf.base
  have hdisj :
      (∃ bIdx, hf.base.prog[bIdx]? = some d ∧
        foldAddrOf hf k = .real (Host.addrOf bIdx) ∧
        foldAddrOf hf (k + 1) = .real (Host.addrOf (bIdx + 1))) ∨
      (∃ cIdx pIdx d2 dp hfold,
        (foldChunks hf.origCode)[cIdx]? = some (.folded d d2 dp hfold) ∧
        pIdx = foldChunkOutPos (foldChunks hf.origCode) cIdx ∧
        foldAddrOf hf k = .real (Host.addrOf (hf.k0 + pIdx)) ∧
        foldAddrOf hf (k + 1) = .mid cIdx pIdx) ∨
      (∃ cIdx pIdx d1 dp hfold,
        (foldChunks hf.origCode)[cIdx]? = some (.folded d1 d dp hfold) ∧
        foldAddrOf hf k = .mid cIdx pIdx ∧
        foldAddrOf hf (k + 1) = .real (Host.addrOf (hf.k0 + pIdx + 1))) := by
    by_cases hlt0 : k < hf.k0
    · left
      have hget : hf.base.prog[k]? = some d := by rwa [foldOrigProg_get_lt hlt0] at hk
      refine ⟨k, hget, by simp [foldAddrOf, hlt0], ?_⟩
      by_cases hlt1 : k + 1 < hf.k0
      · simp [foldAddrOf, hlt1]
      · have heq : k + 1 = hf.k0 := by omega
        simp [foldAddrOf, heq, mapFoldPos_zero]
    · by_cases hmid : k < hf.k0 + hf.origCode.length
      · have hoff : k - hf.k0 < ((foldChunks hf.origCode).flatMap FoldChunk.orig).length := by
          rw [foldChunks_orig]; omega
        have hgetM : ((foldChunks hf.origCode).flatMap FoldChunk.orig)[k - hf.k0]? = some d := by
          rw [foldChunks_orig, ← foldOrigProg_get_mid (by omega) (by omega)]; exact hk
        have hnotlt1 : ¬(k + 1 < hf.k0) := by omega
        have hsub : k + 1 - hf.k0 = k - hf.k0 + 1 := by omega
        cases hm : mapFoldPos (foldChunks hf.origCode) 0 0 (k - hf.k0) with
        | atBase pIdx =>
          obtain ⟨_, hcase⟩ :=
            mapFoldPos_atBase_spec (foldChunks hf.origCode) (k - hf.k0) pIdx hoff hm
          rcases hcase with ⟨d', ho, hpo, hn⟩ | ⟨cIdx, d1, d2, dp, hfold, hc, hppos, ho, _, hn⟩
          · left; rw [hgetM] at ho; cases ho
            refine ⟨hf.k0 + pIdx, foldChunks_out_prog hf hpo, by simp [foldAddrOf, hlt0, hm], ?_⟩
            simp [foldAddrOf, hnotlt1, hsub, hn, Nat.add_assoc]
          · right; left; rw [hgetM] at ho; cases ho
            exact ⟨cIdx, pIdx, d2, dp, hfold, hc, hppos, by simp [foldAddrOf, hlt0, hm],
              by simp [foldAddrOf, hnotlt1, hsub, hn]⟩
        | inFold cIdx pIdx =>
          right; right
          obtain ⟨d1, d2, dp, hfold, hc, _, _, ho, hn⟩ :=
            mapFoldPos_inFold_spec (foldChunks hf.origCode) (k - hf.k0) cIdx pIdx hm
          rw [hgetM] at ho; cases ho
          exact ⟨cIdx, pIdx, d1, dp, hfold, hc, by simp [foldAddrOf, hlt0, hm],
            by simp [foldAddrOf, hnotlt1, hsub, hn, Nat.add_assoc]⟩
      · left
        have hge : hf.k0 + hf.origCode.length ≤ k := by omega
        obtain ⟨ha0, hb0⟩ := foldAddrOf_gt (hf := hf) hge
        obtain ⟨ha1, hb1⟩ := foldAddrOf_gt (hf := hf) (idx := k + 1) (Nat.le_succ_of_le hge)
        refine ⟨baseIdxOf hf k, by rw [hb0, ← foldOrigProg_get_gt hge]; exact hk,
          by rw [ha0, hb0], ?_⟩
        have hstep : baseIdxOf hf (k + 1) = baseIdxOf hf k + 1 := by
          rw [hb0, hb1]
          have hsub : k + 1 - (hf.k0 + hf.origCode.length) =
              (k - (hf.k0 + hf.origCode.length)) + 1 := by omega
          omega
        rw [ha1, ← hb1, hstep]
  rcases hdisj with ⟨bIdx, hprog, ha0, ha1⟩ |
      ⟨cIdx, pIdx, d2, dp, hfold, hc, hppos, ha0, ha1⟩ |
      ⟨cIdx, pIdx, d1, dp, hfold, hc, ha0, ha1⟩
  · rw [ha0]; left
    have hpos : 0 < Host.layout.size bIdx := by
      cases d with
      | label _ | byteArray _ | word _ _ | align _ _ | nop _ | nops _ => nomatch hp
      | instr _ => delta Kraken.Layout.size; rw [hprog]; exact Host.layout.instrSize_pos _
    rw [Host.step1_iff_interp hprog hpos]
    exact (x64DirPure_all_iff hp s ⟨a, b⟩ ⟨Host.addrOf bIdx, Host.addrOf (bIdx + 1)⟩
      _ _ _ _ _ _ fun s' => by simp [Kraken.Effects.All, ha1]).mp h
  · rw [ha0]; right
    refine ⟨cIdx, by rw [← hppos], ?_⟩
    rw [hc]; dsimp only
    rw [← hppos]
    exact (x64DirPure_all_iff hp s ⟨a, b⟩
      ⟨Host.addrOf (hf.k0 + pIdx), Host.addrOf (hf.k0 + pIdx + 1)⟩
      _ _ _ _ _ _ fun s' => by simp [Kraken.Effects.All, ha1]).mp h
  · rw [ha0]; dsimp only [foldMach, foldStep]; rw [hc]; dsimp only
    exact (x64DirPure_all_iff hp s ⟨a, b⟩
      ⟨Host.addrOf (hf.k0 + pIdx), Host.addrOf (hf.k0 + pIdx + 1)⟩
      _ _ _ _ _ _ fun s' => by simp [Kraken.Effects.All, ha1]).mp h

private theorem nonfold_infix_map {hf : FoldHost} {k : Nat} {c : List Directive}
    (hc : c.IsInfixAt (foldOrigProg hf) k) (hne : c ≠ [])
    (hnc : ∀ d ∈ c, isFoldCand d = false) :
    c.IsInfixAt (x64Mach.prog hf.base) (baseIdxOf hf k) ∧
      foldAddrOf hf k = .real (x64Mach.addrOf hf.base (baseIdxOf hf k)) ∧
      foldAddrOf hf (k + c.length) = .real (x64Mach.addrOf hf.base (baseIdxOf hf k + c.length)) :=
        by
  have hwalk : ∀ m ≤ c.length,
      baseIdxOf hf (k + m) = baseIdxOf hf k + m ∧
      foldAddrOf hf (k + m) = .real (x64Mach.addrOf hf.base (baseIdxOf hf k + m)) ∧
      (∀ hm : m < c.length, hf.base.prog[baseIdxOf hf k + m]? = some c[m]) := by
    intro m hm
    induction m with
    | zero =>
      have hpos : 0 < c.length := List.length_pos_iff.mpr hne
      have h0 : (foldOrigProg hf)[k]? = some c[0] := by
        simpa [List.getElem?_eq_getElem hpos] using List.isInfixAt_iff_getElem?.mp hc 0 hpos
      obtain ⟨hp0, _, ha0, _⟩ := foldOrigProg_single_step h0 (hnc c[0] (List.getElem_mem hpos))
      exact ⟨rfl, ha0, fun _ => hp0⟩
    | succ m' ih =>
      obtain ⟨hb', _, _⟩ := ih (Nat.le_of_lt hm)
      have hm' : m' < c.length := hm
      have hgetM : (foldOrigProg hf)[k + m']? = some c[m'] := by
        simpa [List.getElem?_eq_getElem hm'] using List.isInfixAt_iff_getElem?.mp hc m' hm'
      obtain ⟨_, hstep, _, ha1⟩ := foldOrigProg_single_step hgetM (hnc c[m'] (List.getElem_mem hm'))
      have hb1 : baseIdxOf hf (k + (m' + 1)) = baseIdxOf hf k + (m' + 1) := by
        rw [← Nat.add_assoc, hstep, hb', Nat.add_assoc]
      have ha1' : foldAddrOf hf (k + (m' + 1)) =
          .real (x64Mach.addrOf hf.base (baseIdxOf hf k + (m' + 1))) := by
        rw [← Nat.add_assoc, ha1, hb', Nat.add_assoc]
      refine ⟨hb1, ha1', fun hlt1 => ?_⟩
      have hgetS : (foldOrigProg hf)[k + (m' + 1)]? = some c[m' + 1] := by
        simpa [List.getElem?_eq_getElem hlt1] using List.isInfixAt_iff_getElem?.mp hc (m' + 1) hlt1
      obtain ⟨hps, _, _, _⟩ :=
        foldOrigProg_single_step hgetS (hnc c[m' + 1] (List.getElem_mem hlt1))
      rwa [hb1] at hps
  obtain ⟨_, ha0, _⟩ := hwalk 0 (Nat.zero_le _)
  obtain ⟨_, hac, _⟩ := hwalk c.length (Nat.le_refl _)
  refine ⟨List.isInfixAt_iff_getElem?.mpr fun i hi => (hwalk i (Nat.le_of_lt hi)).2.2 hi, ha0, hac⟩

public theorem baseIdxOf_lt_origCode_bound (hf : FoldHost) {k : Nat}
    (hk : k < hf.k0 + hf.origCode.length) :
    baseIdxOf hf k < hf.k0 + (foldLoadMulxDirs hf.origCode).length := by
  by_cases hlt0 : k < hf.k0
  · simp [baseIdxOf, hlt0]; omega
  · have hoff : k - hf.k0 < ((foldChunks hf.origCode).flatMap FoldChunk.orig).length := by
      rw [foldChunks_orig]; omega
    have hlenOut : ((foldChunks hf.origCode).flatMap FoldChunk.out).length =
        (foldLoadMulxDirs hf.origCode).length := by rw [foldChunks_out]
    simp only [baseIdxOf, hlt0, ↓reduceIte]
    cases hm : mapFoldPos (foldChunks hf.origCode) 0 0 (k - hf.k0) with
    | atBase pIdx =>
      have hp := (mapFoldPos_atBase_spec _ _ _ hoff hm).1
      rw [hlenOut] at hp; dsimp only [FoldChunkPos.basePos]; omega
    | inFold cIdx pIdx =>
      obtain ⟨_, _, _, _, _, _, hp, _, _⟩ := mapFoldPos_inFold_spec _ _ _ _ hm
      rw [hlenOut] at hp; dsimp only [FoldChunkPos.basePos]; omega

public theorem foldOrigProg_labelAddr_eq {hf : FoldHost} {k : Nat} {l : Sym}
    (hk : (foldOrigProg hf)[k]? = some (.label l))
    (hprior : ∀ j < k, (foldOrigProg hf)[j]? ≠ some (.label l)) :
    foldMach.labelAddr hf l = foldMach.addrOf hf k := by
  obtain ⟨hbase, _, ha, _⟩ := foldOrigProg_single_step hk rfl
  have hf_base : ∀ j' < baseIdxOf hf k, hf.base.prog[j']? ≠ some (.label l) := by
    intro j' hj' heq
    by_cases hj0 : j' < hf.k0
    · have hklt : j' < k := by
        by_cases hlt0 : k < hf.k0
        · simp [baseIdxOf, hlt0] at hj'; exact hj'
        · omega
      exact hprior j' hklt (by rw [foldOrigProg_get_lt hj0]; exact heq)
    · by_cases hjp : j' < hf.k0 + (foldLoadMulxDirs hf.origCode).length
      · have hnotk0 : ¬(k < hf.k0) := fun h => by
          simp [baseIdxOf, h] at hj'; omega
        let pIdx := j' - hf.k0
        have hp_lt : pIdx < (foldLoadMulxDirs hf.origCode).length := by omega
        have hget_p : ((foldChunks hf.origCode).flatMap FoldChunk.out)[pIdx]? = some (.label l) :=
          by
          rw [foldChunks_out]
          have := List.isInfixAt_iff_getElem?.mp hf.hInfix pIdx hp_lt
          rw [show hf.k0 + pIdx = j' by omega, heq] at this
          simpa [List.getElem?_eq_getElem hp_lt] using this.symm
        obtain ⟨off, hoff_lt, hmap_off, hoff_get⟩ := mapFoldPos_label_preimage _ hget_p
        have hoff_lt_o : off < hf.origCode.length := by
          rw [← foldChunks_orig hf.origCode]; exact hoff_lt
        have hmono : ¬(k - hf.k0 ≤ off) := fun hle_ko => by
          have hm := mapFoldPos_basePos_mono (foldChunks hf.origCode) (cIdx := 0) (pIdx := 0) hle_ko
          rw [hmap_off] at hm
          simp only [baseIdxOf, hnotk0, ↓reduceIte] at hj'
          change (mapFoldPos (foldChunks hf.origCode) 0 0 (k - hf.k0)).basePos ≤ pIdx at hm
          omega
        have ho : (foldOrigProg hf)[hf.k0 + off]? = some (.label l) := by
          rw [foldOrigProg_get_mid (Nat.le_add_right _ _) (by omega), Nat.add_sub_cancel_left]
          rw [← foldChunks_orig hf.origCode]; exact hoff_get
        exact hprior (hf.k0 + off) (by omega) ho
      · have hkge : hf.k0 + hf.origCode.length ≤ k := Nat.le_of_not_lt fun hlt =>
          Nat.not_lt_of_ge (Nat.le_of_not_lt hjp) (Nat.lt_trans hj'
            (baseIdxOf_lt_origCode_bound hf hlt))
        obtain ⟨_, hbm⟩ := foldAddrOf_gt hkge
        let m' := j' - (hf.k0 + (foldLoadMulxDirs hf.origCode).length)
        have hm'_lt : m' < k - (hf.k0 + hf.origCode.length) := by rw [hbm] at hj'; omega
        have ho : (foldOrigProg hf)[hf.k0 + hf.origCode.length + m']? = some (.label l) := by
          rw [foldOrigProg_get_gt (Nat.le_add_right _ _), Nat.add_sub_cancel_left,
            show hf.k0 + (foldLoadMulxDirs hf.origCode).length + m' = j' by omega, heq]
        exact hprior _ (by omega) ho
  letI := hf.base
  dsimp only [foldMach, x64Mach, hostLabel]
  rw [Host.label!_eq_addrOf hbase hf_base, ha]

public theorem foldOrigProg_label_spec {hf : FoldHost} {k : Nat} {l : Sym}
    {s : MachineData} {post : FoldState → Prop}
    (hk : (foldOrigProg hf)[k]? = some (.label l))
    (hrun : foldMach.Run hf (k + 1) s post) :
    foldMach.Run hf k s post := by
  obtain ⟨hbase, hstep, ha0, ha1⟩ := foldOrigProg_single_step hk rfl
  letI := hf.base
  have had : Host.addrOf (baseIdxOf hf k + 1) = Host.addrOf (baseIdxOf hf k) := by
    rw [Host.addrOf_succ hbase]; simp [Kraken.Layout.size, hbase]
  dsimp only [Machine.Run, foldMach] at hrun ⊢
  rw [ha1] at hrun
  dsimp only [x64Mach] at hrun
  rw [had] at hrun
  rwa [ha0]

/-! ## 5. `unitHost` and Local `FallsTo` / Non-Fold Lifting -/

@[instance_reducible] private def x64UnitLayout : LayoutSpec where
  start := 0
  instrSize _ := 1
  instrSize_pos _ := Nat.zero_lt_one

private theorem x64UnitLayout_sizeBefore_aux (n : Nat) (l : List Directive)
    (hl : ∀ d ∈ l, x64DirPure d = true) (k : Nat) (hk : k ≤ l.length) :
    ((l.mapIdx fun idx d =>
      ({ directive := d, size := x64UnitLayout.size d (n + idx) } :
        Kraken.Sized Directive)).take k |>.map (·.size)).sum = k := by
  induction l generalizing n k with
  | nil => simp [Nat.le_zero.mp hk]
  | cons d rest ih =>
    cases k with
    | zero => simp
    | succ k' =>
      have hd := hl d List.mem_cons_self
      cases d with
      | label _ | byteArray _ | word _ _ | align _ _ | nop _ | nops _ => nomatch hd
      | instr _ =>
        have hih := ih (n + 1) (fun x hx => hl x (List.mem_cons_of_mem _ hx)) k'
          (Nat.le_of_succ_le_succ hk)
        simp only [List.mapIdx_cons, List.take_succ_cons, List.map_cons, List.sum_cons]
        dsimp only [Kraken.LayoutSpec.size]
        have hshift :
            (rest.mapIdx fun idx d =>
              ({ directive := d, size := x64UnitLayout.size d (n + 1 + idx) } :
                Kraken.Sized Directive)) =
            (rest.mapIdx fun idx d =>
              ({ directive := d, size := x64UnitLayout.size d (n + (idx + 1)) } :
                Kraken.Sized Directive)) := by
          congr 1; funext idx d; rw [show n + 1 + idx = n + (idx + 1) by omega]
        change 1 + ((rest.mapIdx fun idx d =>
          ({ directive := d, size := x64UnitLayout.size d (n + (idx + 1)) } :
            Kraken.Sized Directive)).take k' |>.map (·.size)).sum = k' + 1
        rw [← hshift, hih]; omega

private theorem x64UnitLayout_sizeBefore_le (c : List Directive)
    (hc : ∀ d ∈ c, x64DirPure d = true) (k : Nat) (hk : k ≤ c.length) :
    (x64UnitLayout.apply c).sizeBefore k = k := by
  simpa [Kraken.Executable.sizeBefore, Kraken.LayoutSpec.apply_eq] using
    x64UnitLayout_sizeBefore_aux 0 c hc k hk

@[instance_reducible] private def x64UnitHost (c : List Directive)
    (hc : ∀ d ∈ c, x64DirPure d = true) (hlen : c.length < 2 ^ 64) : Host :=
  Host.ofLayout c x64UnitLayout
    ((x64UnitLayout_sizeBefore_le c hc c.length (Nat.le_refl _)).symm ▸ hlen)

private theorem x64UnitHost_addrOf_inj {c : List Directive} (hc : ∀ d ∈ c, x64DirPure d = true)
    (hlen : c.length < 2 ^ 64) {i j : Nat} (hi : i ≤ c.length) (hj : j ≤ c.length)
    (heq : @Host.addrOf (x64UnitHost c hc hlen) i = @Host.addrOf (x64UnitHost c hc hlen) j) :
    i = j := by
  letI := x64UnitHost c hc hlen
  have hsb := Host.sizeBefore_eq_of_addrOf_eq heq
  change (x64UnitLayout.apply c).sizeBefore i = (x64UnitLayout.apply c).sizeBefore j at hsb
  rw [x64UnitLayout_sizeBefore_le c hc i hi, x64UnitLayout_sizeBefore_le c hc j hj] at hsb
  exact hsb

private theorem x64UnitHost_step1_end {c : List Directive} (hc : ∀ d ∈ c, x64DirPure d = true)
    (hlen : c.length < 2 ^ 64) {s : MachineData} {P : MachineState → Prop} :
    (letI := x64UnitHost c hc hlen; step1 Host.exe ⟨s, Host.addrOf c.length⟩ P) ↔
      P ⟨s, @Host.addrOf (x64UnitHost c hc hlen) c.length⟩ := by
  letI : Host := x64UnitHost c hc hlen
  have hdw : Host.exe.withAddresses.dropWhile (·.addr ≠ Host.addrOf c.length) = [] := by
    have hdrop : ∀ {α : Type} (p : α → Bool) (xs : List α),
        (∀ x ∈ xs, p x = true) → xs.dropWhile p = [] := by
      intro _ p xs hall
      induction xs with
      | nil => rfl
      | cons x tl ih =>
        simp [hall x List.mem_cons_self, ih fun y hy => hall y (List.mem_cons_of_mem _ hy)]
    refine hdrop _ _ fun x hx => ?_
    obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp hx
    rw [Kraken.Executable.getElem?_withAddresses_eq, Host.exe_getElem?] at hk
    have hprog : Host.prog[k]? = c[k]? := rfl
    rw [hprog] at hk
    cases hck : c[k]? with
    | none => simp [hck] at hk
    | some dk =>
      simp only [hck, Option.map_some, Option.some.injEq] at hk; subst hk
      have hlt : k < c.length := (List.getElem?_eq_some_iff.mp hck).1
      rw [decide_eq_true_iff]
      exact fun heq => Nat.ne_of_lt hlt
        (x64UnitHost_addrOf_inj hc hlen (Nat.le_of_lt hlt) (Nat.le_refl _) heq)
  have hd : Host.exe.directivesAtAddress (Host.addrOf c.length) = [] := by
    rw [Kraken.Executable.directivesAtAddress, hdw]; rfl
  change step1 Host.exe ⟨s, Host.addrOf c.length⟩ P ↔ _
  dsimp only [step1, Kraken.X64.Executable.step]
  rw [hd]; rfl

private theorem fold_lift_pure_fallsTo {hf : FoldHost} {k : Nat} {c : List Directive}
    {gClob : List Reg64} {vClob : List RegMm} {fClob : FlagMask}
    {s : MachineData} {Q : MachineData → Prop} {post : FoldState → Prop}
    (hpure : ∀ d ∈ c, x64DirPure d = true) (hlen : c.length < 2 ^ 64)
    (hx64 : ∀ {h : Host} {k' : Nat} {post' : MachineState → Prop},
      x64Mach.FallsTo x64CondReads h k' c gClob vClob fClob s Q post') :
    foldMach.FallsTo x64CondReads hf k c gClob vClob fClob s Q post := by
  intro hc hcont
  letI : Host := x64UnitHost c hpure hlen
  let post' : MachineState → Prop := fun st =>
    st.pc = Host.addrOf c.length ∧ Q st.data ∧
      x64Mach.Frame x64CondReads s st.data gClob vClob fClob
  have hrun : Eventually (step1 Host.exe) post' ⟨s, Host.addrOf 0⟩ :=
    hx64 (h := x64UnitHost c hpure hlen) (k' := 0) (post' := post')
      ⟨[], by show c ++ [] = c.drop 0; simp⟩
      fun s' hq hfr => Eventually.done _ ⟨by simp, hq, hfr⟩
  suffices H : ∀ st, Eventually (step1 Host.exe) post' st →
      ∀ i ≤ c.length, st.pc = Host.addrOf i →
        Eventually (foldMach.step hf) post ⟨st.data, foldAddrOf hf (k + i)⟩ by
    simpa [Machine.Run, foldMach] using H ⟨s, Host.addrOf 0⟩ hrun 0 (Nat.zero_le _) rfl
  intro st hev
  induction hev with
  | done st' hp' =>
    intro i hi hpc
    have heq := x64UnitHost_addrOf_inj hpure hlen hi (Nat.le_refl _) (hpc.symm.trans hp'.1)
    subst heq; exact hcont st'.data hp'.2.1 hp'.2.2
  | step st' mid_p hs _ ih =>
    intro i hi hpc
    rcases Nat.eq_or_lt_of_le hi with rfl | hlt
    · have hst : st' = ⟨st'.data, Host.addrOf c.length⟩ := by cases st'; simpa using hpc
      rw [hst, x64UnitHost_step1_end hpure hlen] at hs
      exact ih ⟨st'.data, Host.addrOf c.length⟩ hs c.length (Nat.le_refl _) rfl
    · have hget_c : c[i]? = some c[i] := List.getElem?_eq_getElem hlt
      have hd_pure := hpure c[i] (List.getElem_mem hlt)
      have hpos : 0 < Host.layout.size i := by
        rw [Kraken.LayoutSpec.toLayout_size x64UnitLayout hget_c]
        cases hc_eq : c[i] with
        | label _ | byteArray _ | word _ _ | align _ _ | nop _ | nops _ =>
          rw [hc_eq] at hd_pure; nomatch hd_pure
        | instr _ => exact Nat.zero_lt_one
      have hst : st' = ⟨st'.data, Host.addrOf i⟩ := by cases st'; simpa using hpc
      rw [hst, Host.step1_iff_interp (show Host.prog[i]? = some c[i] from hget_c) hpos] at hs
      have hget_orig : (foldOrigProg hf)[k + i]? = some c[i] := by
        simpa [hget_c] using List.isInfixAt_iff_getElem?.mp hc i hlt
      have hshift :
          (c[i].interp st'.data ⟨Host.addrOf i, Host.addrOf (i + 1)⟩
            (fun s' => .done ⟨s', Host.addrOf (i + 1)⟩) (fun a' s' => .done ⟨s', a'⟩)).All
            (fun ms => Eventually (foldMach.step hf) post ⟨ms.data, foldAddrOf hf (k + i + 1)⟩) :=
              by
        have h1 := (@x64DirPure_all_iff (inferInstance : Labels) (inferInstance : Labels) _
          hd_pure st'.data
          ⟨Host.addrOf i, Host.addrOf (i + 1)⟩ ⟨Host.addrOf i, Host.addrOf (i + 1)⟩
          (fun s' => .done ⟨s', Host.addrOf (i + 1)⟩)
          (fun s' => .done ⟨s', Host.addrOf (i + 1)⟩)
          (fun a' s' => .done ⟨s', a'⟩) (fun a' s' => .done ⟨s', a'⟩)
          mid_p (fun ms => mid_p ⟨ms.data, Host.addrOf (i + 1)⟩)
          (fun _ => Iff.rfl)).mp hs
        exact effects_all_mono h1 fun ms hm => by
          simpa [Nat.add_assoc] using ih ⟨ms.data, Host.addrOf (i + 1)⟩ hm (i + 1) hlt rfl
      exact Eventually.step _ _
        (origProg_pure_step hget_orig hd_pure (inferInstance : Labels)
          (Host.addrOf i) (Host.addrOf (i + 1)) st'.data _ hshift)
        (fun _ h => h)

public theorem fold_lift_nonfold_run {hf : FoldHost} {k : Nat} {c : List Directive}
    {s : MachineData} {post : FoldState → Prop}
    (hc : c.IsInfixAt (foldOrigProg hf) k) (hne : c ≠ []) (hnc : ∀ d ∈ c, isFoldCand d = false)
    (hx64 : ∀ {post' : MachineState → Prop},
      (∀ st, post' st ↔ Eventually (foldMach.step hf) post ⟨st.data, .real st.pc⟩) →
      c.IsInfixAt (x64Mach.prog hf.base) (baseIdxOf hf k) →
      foldAddrOf hf k = .real (x64Mach.addrOf hf.base (baseIdxOf hf k)) →
      foldAddrOf hf (k + c.length) =
        .real (x64Mach.addrOf hf.base (baseIdxOf hf k + c.length)) →
      x64Mach.Run hf.base (baseIdxOf hf k) s post') :
    foldMach.Run hf k s post := by
  obtain ⟨hc', hstart, hend⟩ := nonfold_infix_map hc hne hnc
  let post' : MachineState → Prop := fun st =>
    Eventually (foldMach.step hf) post ⟨st.data, .real st.pc⟩
  have hr := eventually_fold_of_x64 hf (hx64 (fun _ => Iff.rfl) hc' hstart hend)
  dsimp only [Machine.Run, foldMach] at hr ⊢
  rw [hstart]
  refine eventually_bind hr fun st hst => ?_
  rcases st with ⟨sd, pc⟩
  cases pc with
  | real a => exact hst
  | mid _ _ => exact False.elim hst

public theorem fold_lift_nonfold_fallsTo {hf : FoldHost} {k : Nat} {c : List Directive}
    {gClob : List Reg64} {vClob : List RegMm} {fClob : FlagMask}
    {s : MachineData} {Q : MachineData → Prop} {post : FoldState → Prop}
    (hnc : ∀ d ∈ c, isFoldCand d = false)
    (hx64 : ∀ {h : Host} {k' : Nat} {post' : MachineState → Prop},
      x64Mach.FallsTo x64CondReads h k' c gClob vClob fClob s Q post') :
    foldMach.FallsTo x64CondReads hf k c gClob vClob fClob s Q post := by
  intro hc hcont
  cases c with
  | nil =>
    exact fold_lift_pure_fallsTo (fun _ hm => (List.not_mem_nil hm).elim) (by decide) hx64 hc hcont
  | cons d rest =>
    refine fold_lift_nonfold_run hc (List.cons_ne_nil d rest) hnc fun hiff hc' _ hend => ?_
    refine hx64 hc' fun s' hq hfr => Eventually.done _ ((hiff _).mpr ?_)
    dsimp only [Machine.Run, foldMach] at hcont ⊢
    rw [← hend]; exact hcont s' hq hfr

public theorem fold_labelAddr_inv {hf : FoldHost} {j : Nat} {l : Sym}
    (hlab : foldMach.labelAddr hf l = foldMach.addrOf hf j) :
    ∃ j', x64Mach.labelAddr hf.base l = x64Mach.addrOf hf.base j' ∧
      foldMach.addrOf hf j = .real (x64Mach.addrOf hf.base j') := by
  dsimp only [foldMach, foldAddrOf] at hlab ⊢
  by_cases hj : j < hf.k0
  · simp only [hj, ↓reduceIte, FoldAddr.real.injEq] at hlab ⊢; exact ⟨j, hlab, rfl⟩
  · simp only [hj, ↓reduceIte] at hlab ⊢
    cases hm : mapFoldPos (foldChunks hf.origCode) 0 0 (j - hf.k0) with
    | atBase pIdx =>
      rw [hm] at hlab; simp only [FoldAddr.real.injEq] at hlab
      exact ⟨hf.k0 + pIdx, hlab, rfl⟩
    | inFold _ _ => rw [hm] at hlab; cases hlab

public theorem fold_lift_nonfold_branch {vClob : List RegMm} {hf : FoldHost} {k j : Nat}
    {l : Sym} {c : List Directive} {fClob : FlagMask} (vb : Bool)
    {s : MachineData} {post : FoldState → Prop}
    (hc : c.IsInfixAt (foldOrigProg hf) k) (hne : c ≠ [])
    (hnc : ∀ d ∈ c, isFoldCand d = false)
    (hlab : foldMach.labelAddr hf l = foldMach.addrOf hf j)
    (hcont : ∀ s', foldMach.Frame x64Gpr.condReads s s' x64Scratch vClob fClob →
      foldMach.mem s' = foldMach.mem s →
      (vb = true → foldMach.Run hf j s' post) ∧
      (vb = false → foldMach.Run hf (k + c.length) s' post))
    (hx64 : ∀ {j'} {post' : MachineState → Prop},
      c.IsInfixAt (x64Mach.prog hf.base) (baseIdxOf hf k) →
      x64Mach.labelAddr hf.base l = x64Mach.addrOf hf.base j' →
      (∀ s', x64Mach.Frame x64Gpr.condReads s s' x64Scratch vClob fClob →
        x64Mach.mem s' = x64Mach.mem s →
        (vb = true → x64Mach.Run hf.base j' s' post') ∧
        (vb = false → x64Mach.Run hf.base (baseIdxOf hf k + c.length) s' post')) →
      x64Mach.Run hf.base (baseIdxOf hf k) s post') :
    foldMach.Run hf k s post := by
  obtain ⟨j', hlab', hj'⟩ := fold_labelAddr_inv hlab
  refine fold_lift_nonfold_run hc hne hnc fun hiff hc' _ hend => hx64 hc' hlab' fun s' hfr hm => ?_
  obtain ⟨ht, hf'⟩ := hcont s' hfr hm
  refine ⟨fun he => Eventually.done _ ((hiff _).mpr ?_),
    fun he => Eventually.done _ ((hiff _).mpr ?_)⟩
  · dsimp only [foldMach] at hj' ⊢; rw [← hj']; exact ht he
  · dsimp only [foldMach] at hend ⊢; rw [← hend]; exact hf' he

public theorem fold_lift_ok_fallsTo {hf : FoldHost} {k : Nat} {is : List Instr}
    {gClob : List Reg64} {vClob : List RegMm} {fClob : FlagMask}
    {s : MachineData} {Q : MachineData → Prop} {post : FoldState → Prop}
    (hok : FoldOkI is)
    (hx64 : ∀ {h : Host} {k' : Nat} {post' : MachineState → Prop},
      x64Mach.FallsTo x64CondReads h k' (emitClean is) gClob vClob fClob s Q post') :
    foldMach.FallsTo x64CondReads hf k (emitClean is) gClob vClob fClob s Q post := by
  rcases hok with hnf | hp
  · exact fold_lift_nonfold_fallsTo (noFold_emitClean hnf) hx64
  · obtain ⟨hlen, hpd⟩ := pure_emitClean hp
    exact fold_lift_pure_fallsTo hpd hlen hx64

public theorem fold_lift_ok_pair_fallsTo {hf : FoldHost} {k : Nat} {c : List Directive}
    {cl : FlagMask} {o : Option (List Instr × FlagMask)}
    {gClob : List Reg64} {vClob : List RegMm} {fClob : FlagMask}
    {s : MachineData} {Q : MachineData → Prop} {post : FoldState → Prop}
    (heq : emitCleanPair o = some (c, cl))
    (hok : ∀ is cl', o = some (is, cl') → FoldOkI is)
    (hx64 : ∀ {h : Host} {k' : Nat} {post' : MachineState → Prop},
      x64Mach.FallsTo x64CondReads h k' c gClob vClob fClob s Q post') :
    foldMach.FallsTo x64CondReads hf k c gClob vClob fClob s Q post := by
  cases ho : o with
  | none => rw [ho] at heq; cases heq
  | some p =>
    rcases p with ⟨is, cl'⟩
    rw [ho] at heq; dsimp only [emitCleanPair, Option.map] at heq
    injection heq with heq; injection heq with hc _; subst hc
    exact fold_lift_ok_fallsTo (hok is cl' ho) hx64

end LeanQbe.T.Amd64
