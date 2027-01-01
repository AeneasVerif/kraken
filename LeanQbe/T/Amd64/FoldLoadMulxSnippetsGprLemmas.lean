/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Amd64.FoldLoadMulx
public import LeanQbe.T.Amd64.Targ
public import LeanQbe.T.Amd64.FoldLoadMulxSnippetsVecLemmas
import LeanQbe.T.Logic.PeelTactics

/-!
# SysV x86-64 `foldLoadMulxDirs` GPR Snippet Classification (`Amd64/FoldLoadMulxSnippetsGprLemmas`)

Classifies every `x64Gpr` emitter snippet (`x64Load`, `x64Store`, `x64Op`, `x64OpScr`,
`x64OpAddrScr`, and memory/compare/test/RMW/LEA helpers) as `NoFoldI` or `PureI` (`FoldOkI`),
discharging the GPR emitter-side proof obligations for `LeanQbe.T.Amd64.FoldLoadMulxLemmas`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Amd64

open Std LeanQbe.T Kraken.X64

/-! ### 6c. `x64Gpr` `NoFoldI` / `PureI` / `FoldOkI` -/

private theorem withWidth_elim_local {F : Nat → Type} {α : Type} {n : Nat} {x : F n}
    {k : (w : Width) → F w.bits → Option α} {res : α} {P : Prop}
    (h : withWidth n x k = some res)
    (hk : ∀ (w : Width) (hn : n = w.bits), k w (hn ▸ x) = some res → P) : P := by
  dsimp only [withWidth] at h
  split at h <;> first | exact hk _ rfl h | cases h

private theorem withWideWidth_elim_local {F : Nat → Type} {α : Type} {n : Nat} {x : F n}
    {k : (w : Width) → F w.bits → Option α} {res : α} {P : Prop}
    (h : withWideWidth n x k = some res)
    (hk : ∀ (w : Width) (hn : n = w.bits), k w (hn ▸ x) = some res → P) : P := by
  dsimp only [withWideWidth] at h
  split at h <;> first | exact hk _ rfl h | cases h

private theorem addrToExprIns_props (a : AddrArg Reg64) :
    NoFoldI (addrToExprIns a).1 ∧
    (addrToExprIns a).1.length ≤ 2 ∧
    (∀ i ∈ (addrToExprIns a).1, x64InstrPure i = true) ∧
    x64AddrPure (addrToExprIns a).2.1 = true := by
  cases a with
  | imm _ =>
    refine ⟨noFoldI_cons (isFoldCandI_moviI _ _) noFoldI_nil, by simp [addrToExprIns],
      fun i hi => ?_, rfl⟩
    simp only [addrToExprIns, List.mem_singleton] at hi; subst hi; exact x64InstrPure_moviI _ _
  | baseDisp rb disp =>
    dsimp only [addrToExprIns]
    cases h0 : (disp == 0)
    · simp only [Bool.false_eq_true, ↓reduceIte]
      cases hf : fitsImm32 disp.toBitVec
      · simp only [Bool.false_eq_true, ↓reduceIte]
        refine ⟨noFoldI_cons (isFoldCandI_moviI _ _) (noFoldI_cons rfl noFoldI_nil), by simp,
          fun i hi => ?_, rfl⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
        rcases hi with rfl | rfl
        · exact x64InstrPure_moviI _ _
        · rfl
      · simp only [↓reduceIte]
        exact ⟨noFoldI_nil, by simp, fun _ h => (List.not_mem_nil h).elim, rfl⟩
    · simp only [↓reduceIte]
      exact ⟨noFoldI_nil, by simp, fun _ h => (List.not_mem_nil h).elim, rfl⟩
  | baseIdxDisp rb ri sc disp =>
    dsimp only [addrToExprIns]
    cases hf : fitsImm32 disp.toBitVec
    · simp only [Bool.false_eq_true, ↓reduceIte]
      refine ⟨noFoldI_cons (isFoldCandI_moviI _ _) (noFoldI_cons rfl noFoldI_nil), by simp,
        fun i hi => ?_, rfl⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl
      · exact x64InstrPure_moviI _ _
      · rfl
    · simp only [↓reduceIte]
      exact ⟨noFoldI_nil, by simp, fun _ h => (List.not_mem_nil h).elim, rfl⟩

public theorem x64LoadIns_pure {t : Ty} {rd : Reg64} {a : AddrArg Reg64}
    {is : List Instr} {cl : FlagMask} (h : x64LoadIns t rd a = some (is, cl)) : PureI is := by
  have ⟨_, hlen, hp, hap⟩ := addrToExprIns_props a
  dsimp only [x64LoadIns] at h; split at h
  · cases h
  · split at h <;> cases h <;>
      refine ⟨by simp only [List.length_append, List.length_singleton]; omega, fun i hi => ?_⟩ <;>
      (rcases List.mem_append.mp hi with hi' | hi'
       · exact hp i hi'
       · simp only [List.mem_singleton] at hi'; subst hi'
         simpa [x64InstrPure, x64DirPure, x64OpStraightPure, x64RmPure, x64OpdPure] using hap)

public theorem x64LoadSextIns_nofold {m n : Nat} {rd : Reg64} {a : AddrArg Reg64}
    {is : List Instr} {cl : FlagMask} (h : x64LoadSextIns m n rd a = some (is, cl)) : NoFoldI is :=
      by
  dsimp only [x64LoadSextIns] at h; split at h
  · cases h
  · split at h <;> cases h <;>
      exact noFoldI_append (addrToExprIns_props a).1 (noFoldI_cons rfl noFoldI_nil)

public theorem x64StoreIns_nofold {t : Ty} {pa : PArg Reg64 RegMm CondCode t} {a : AddrArg Reg64}
    {is : List Instr} {cl : FlagMask} (h : x64StoreIns t pa a = some (is, cl)) : NoFoldI is := by
  cases t with
  | float _ | pair _ _ => dsimp only [x64StoreIns] at h; cases h
  | bool =>
    dsimp only [x64StoreIns] at h; split at h
    · cases h
    · cases pa <;> dsimp only at h <;> try (cases h; done)
      · cases h; exact noFoldI_append (addrToExprIns_props a).1 (noFoldI_cons rfl noFoldI_nil)
      · cases h; exact noFoldI_cons rfl (noFoldI_append (addrToExprIns_props a).1
        (noFoldI_cons rfl noFoldI_nil))
      · cases h; exact noFoldI_append (addrToExprIns_props a).1 (noFoldI_cons rfl noFoldI_nil)
  | bits n =>
    dsimp only [x64StoreIns] at h; split at h
    · cases h
    · refine withWidth_elim_local h fun w _ hw => ?_
      cases hpa : (‹n = w.bits› ▸ pa) <;> rw [hpa] at hw <;> dsimp only at hw <;>
        try (cases hw; done)
      · cases hw
        exact noFoldI_append (addrToExprIns_props a).1
          (noFoldI_cons (isFoldCandI_mem_mov _ _ _) noFoldI_nil)
      · split at hw <;> cases hw
        · exact noFoldI_append (addrToExprIns_props a).1
            (noFoldI_cons (isFoldCandI_mem_mov _ _ _) noFoldI_nil)
        · exact noFoldI_append (addrToExprIns_props a).1
            (noFoldI_cons (isFoldCandI_moviI _ _)
              (noFoldI_cons (isFoldCandI_mem_mov _ _ _) noFoldI_nil))

private theorem x64MovImmScr_nofold (scr : List (Reg64 × BitVec 64)) (c : BitVec 64) :
    NoFoldI (x64MovImmScr scr c).1 := by
  dsimp only [x64MovImmScr]; split
  · exact noFoldI_nil
  · exact noFoldI_cons (isFoldCandI_moviI _ _) noFoldI_nil

public theorem x64StoreScr_nofold {scr : List (Reg64 × BitVec 64)} {t : Ty}
    {pa : PArg Reg64 RegMm CondCode t} {a : AddrArg Reg64}
    {c : List Directive} {cl : FlagMask} {s' : List (Reg64 × BitVec 64)}
    (h : x64StoreScr scr t pa a = some (c, cl, s')) :
    ∀ d ∈ c, isFoldCand d = false := by
  dsimp only [x64StoreScr] at h; split at h
  · cases h
  · split at h
    · cases h
      exact noFold_emitClean (noFoldI_cons rfl
        (noFoldI_append (addrToExprIns_props a).1 (noFoldI_cons rfl noFoldI_nil)))
    · split at h
      · cases h
        exact noFold_emitClean (noFoldI_append (addrToExprIns_props a).1
          (noFoldI_cons rfl noFoldI_nil))
      · cases h
        refine noFold_emitClean (noFoldI_append (noFoldI_append (addrToExprIns_props a).1 ?_)
          (noFoldI_cons rfl noFoldI_nil))
        split
        · exact x64MovImmScr_nofold _ _
        · split
          · exact noFoldI_nil
          · exact noFoldI_cons (isFoldCandI_moviI _ _) noFoldI_nil
    · cases hst : x64StoreIns t pa a with
      | none => rw [hst] at h; cases h
      | some p =>
        rw [hst] at h; dsimp only [Option.map] at h; cases h
        exact noFold_emitClean (x64StoreIns_nofold hst)

public theorem isFoldCandI_setccOnly (rd : Reg64) (cc : CondCode) :
    NoFoldI (setccOnlyIns rd cc) :=
  noFoldI_cons rfl noFoldI_nil

private theorem isFoldCandI_setccMove (rd : Reg64) (cc : CondCode) :
    NoFoldI (setccMoveIns rd cc) :=
  noFoldI_cons rfl (noFoldI_cons rfl noFoldI_nil)

private theorem isFoldCandI_argToBitsI {w : Width} {rd : Reg64}
    {pa : PArg Reg64 RegMm CondCode (.bits w.bits)} {ins : Instr}
    (h : argToBitsI w rd pa = some ins) : isFoldCandI ins = false := by
  cases pa <;> dsimp only [argToBitsI] at h <;> cases h
  · exact isFoldCandI_movWI _ _ _
  · exact isFoldCandI_moviI _ _

private theorem isFoldCandI_boolArgTo8I {rd : Reg64} {pa : PArg Reg64 RegMm CondCode .bool}
    {ins : Instr} (h : boolArgTo8I rd pa = some ins) : isFoldCandI ins = false := by
  cases pa <;> dsimp only [boolArgTo8I] at h <;> cases h
  · rfl
  · rfl
  · exact isFoldCandI_moviI _ _

private theorem testDirectIns_nofold {w : Width}
    {pa pb : PArg Reg64 RegMm CondCode (.bits w.bits)} {is : List Instr}
    (h : testDirectIns w pa pb = some is) : NoFoldI is := by
  cases pa <;> cases pb <;> dsimp only [testDirectIns] at h <;> try (cases h; done)
  · cases h; exact noFoldI_cons (by cases w <;> rfl) noFoldI_nil
  · cases h; split
    · exact noFoldI_cons rfl noFoldI_nil
    · split
      · exact noFoldI_cons (by cases w <;> rfl) noFoldI_nil
      · split
        · exact noFoldI_cons rfl noFoldI_nil
        · exact noFoldI_cons rfl (noFoldI_cons (by cases w <;> rfl) noFoldI_nil)
  · cases h; split
    · exact noFoldI_cons rfl noFoldI_nil
    · split
      · exact noFoldI_cons (by cases w <;> rfl) noFoldI_nil
      · split
        · exact noFoldI_cons rfl noFoldI_nil
        · exact noFoldI_cons rfl (noFoldI_cons (by cases w <;> rfl) noFoldI_nil)
  · cases h
    exact noFoldI_cons (isFoldCandI_moviI _ _)
      (noFoldI_cons (isFoldCandI_moviI _ _) (noFoldI_cons (by cases w <;> rfl) noFoldI_nil))

public theorem x64TestOpIns_nofold {n : Nat} {neg : Bool}
    {pa pb : PArg Reg64 RegMm CondCode (.bits n)} {pd : PDst Reg64 RegMm CondCode .bool}
    {is : List Instr} {cl : FlagMask} (h : x64TestOpIns n neg pa pb pd = some (is, cl)) :
    NoFoldI is := by
  refine withWidth_elim_local h fun w _ hw => ?_
  cases pd with
  | vec _ => cases hw
  | flag cc =>
    cases neg <;> dsimp only at hw <;> peel_det hw <;> cases hw <;>
      exact testDirectIns_nofold (by assumption)
  | gpr rd =>
    dsimp only at hw
    cases hpa : (‹n = w.bits› ▸ (pa, pb)).1 <;> rw [hpa] at hw <;> dsimp only at hw <;>
      try (cases hw; done)
    · peel_det hw <;> cases hw <;>
        exact noFoldI_append (testDirectIns_nofold (by assumption)) (isFoldCandI_setccOnly _ _)
    · cases hpb : (‹n = w.bits› ▸ (pa, pb)).2 <;> rw [hpb] at hw <;> dsimp only at hw <;>
        try (cases hw; done)
      · peel_det hw <;> cases hw <;>
          exact noFoldI_append (testDirectIns_nofold (by assumption)) (isFoldCandI_setccOnly _ _)
      · cases hw; exact noFoldI_cons (isFoldCandI_moviI _ _) noFoldI_nil

private theorem cmpMemCoreIns_nofold {w : Width} {addr : AddrExpr} {swapped : Bool}
    {pb : PArg Reg64 RegMm CondCode (.bits w.bits)} {is : List Instr}
    (h : cmpMemCoreIns w addr swapped pb = some is) : NoFoldI is := by
  cases pb <;> dsimp only [cmpMemCoreIns] at h <;> try (cases h; done)
  · split at h <;> cases h <;> exact noFoldI_cons (by cases w <;> rfl) noFoldI_nil
  · split at h
    · cases h; exact noFoldI_cons (isFoldCandI_moviI _ _) (noFoldI_cons
      (by cases w <;> rfl) noFoldI_nil)
    · split at h <;> cases h
      · exact noFoldI_cons (by cases w <;> rfl) noFoldI_nil
      · exact noFoldI_cons (isFoldCandI_moviI _ _) (noFoldI_cons (by cases w <;> rfl) noFoldI_nil)

public theorem x64CmpMemIns_nofold {co : CmpOp} {n : Nat} {a : AddrArg Reg64}
    {pb : PArg Reg64 RegMm CondCode (.bits n)} {pd : PDst Reg64 RegMm CondCode .bool}
    {is : List Instr} {cl : FlagMask} (h : x64CmpMemIns co n a pb pd = some (is, cl)) :
    NoFoldI is := by
  dsimp only [x64CmpMemIns] at h; split at h
  · cases h
  · refine withWidth_elim_local h fun w _ hw => ?_
    cases pd with
    | vec _ => cases hw
    | flag cc =>
      dsimp only at hw; split at hw
      · peel_det hw; cases hw
        exact noFoldI_append (addrToExprIns_props a).1 (cmpMemCoreIns_nofold (by assumption))
      · split at hw
        · peel_det hw; cases hw
          exact noFoldI_append (addrToExprIns_props a).1 (cmpMemCoreIns_nofold (by assumption))
        · cases hw
    | gpr rd =>
      dsimp only at hw; peel_det hw; cases hw
      exact noFoldI_append (noFoldI_append (addrToExprIns_props a).1
        (cmpMemCoreIns_nofold (by assumption))) (isFoldCandI_setccOnly _ _)

private theorem option_orElse_nofold {α : Type} {o1 o2 : Option α} {x : α} {P : α → Prop}
    (h : (o1 <|> o2) = some x) (h1 : ∀ y, o1 = some y → P y) (h2 : ∀ y, o2 = some y → P y) : P x :=
      by
  cases ho1 : o1 with
  | none =>
    rw [ho1] at h; exact h2 x h
  | some y =>
    rw [ho1] at h; cases h; exact h1 x ho1

public theorem x64TestMemIns_nofold {n : Nat} {neg : Bool} {a : AddrArg Reg64}
    {pb : PArg Reg64 RegMm CondCode (.bits n)} {pd : PDst Reg64 RegMm CondCode .bool}
    {is : List Instr} {cl : FlagMask} (h : x64TestMemIns n neg a pb pd = some (is, cl)) :
    NoFoldI is := by
  dsimp only [x64TestMemIns] at h; split at h
  · cases h
  · refine withWidth_elim_local h fun w _ hw => ?_
    generalize hpb_eq : (‹n = w.bits› ▸ pb) = pb' at hw
    have hnar : ∀ ins,
        (match pb' with
         | .imm cy =>
           (singleNonZeroByte? w (cy.setWidth 64)).bind fun (k, b8) =>
             (addAddrByteOff? a k).bind fun a' =>
               if x64AddrValid a' then
                 some ((addrToExprIns a').1 ++
                   [x64InsI .W8 (.test (.mem (addrToExprIns a').2.1) (immBitsOp .W8 b8))])
               else none
         | _ => none) = some ins → NoFoldI ins := by
      intro ins hn
      cases pb' <;> dsimp only at hn <;> try (cases hn; done)
      rw [Option.bind_eq_some_iff] at hn; obtain ⟨⟨k, b8⟩, _, hn⟩ := hn
      rw [Option.bind_eq_some_iff] at hn; obtain ⟨a', _, hn⟩ := hn
      split at hn <;> cases hn
      exact noFoldI_append (addrToExprIns_props a').1 (noFoldI_cons rfl noFoldI_nil)
    have hcor : ∀ ins,
        (match pb' with
         | .gpr ry => some [x64InsI w (.test (.mem (addrToExprIns a).2.1) (.reg (regW w ry)))]
         | .imm cy =>
           if w != Width.W64 || fitsImm32 (cy.setWidth 64) then
             some [x64InsI w (.test (.mem (addrToExprIns a).2.1) (immBitsOp w cy))]
           else if fitsUImm32 (cy.setWidth 64) then
             some [x64InsI .W32 (.test (.mem (addrToExprIns a).2.1) (immBitsOp .W32
               (cy.setWidth 32)))]
           else some [moviI .r11 (cy.setWidth 64),
             x64InsI w (.test (.mem (addrToExprIns a).2.1) (.reg (regW w .r11)))]
         | .vec _ => none) = some ins → NoFoldI ins := by
      intro ins hc
      cases pb' <;> dsimp only at hc <;> try (cases hc; done)
      · cases hc; exact noFoldI_cons (by cases w <;> rfl) noFoldI_nil
      · split at hc
        · cases hc; exact noFoldI_cons (by cases w <;> rfl) noFoldI_nil
        · split at hc <;> cases hc
          · exact noFoldI_cons rfl noFoldI_nil
          · exact noFoldI_cons rfl (noFoldI_cons (by cases w <;> rfl) noFoldI_nil)
    have hem : ∀ ins,
        ((match pb' with
          | .imm cy =>
            (singleNonZeroByte? w (cy.setWidth 64)).bind fun (k, b8) =>
              (addAddrByteOff? a k).bind fun a' =>
                if x64AddrValid a' then
                  some ((addrToExprIns a').1 ++
                    [x64InsI .W8 (.test (.mem (addrToExprIns a').2.1) (immBitsOp .W8 b8))])
                else none
          | _ => none) <|>
         (match pb' with
          | .gpr ry => some [x64InsI w (.test (.mem (addrToExprIns a).2.1) (.reg (regW w ry)))]
          | .imm cy =>
            if w != Width.W64 || fitsImm32 (cy.setWidth 64) then
              some [x64InsI w (.test (.mem (addrToExprIns a).2.1) (immBitsOp w cy))]
            else if fitsUImm32 (cy.setWidth 64) then
              some [x64InsI .W32 (.test (.mem (addrToExprIns a).2.1) (immBitsOp .W32
                (cy.setWidth 32)))]
            else some [moviI .r11 (cy.setWidth 64),
              x64InsI w (.test (.mem (addrToExprIns a).2.1) (.reg (regW w .r11)))]
          | .vec _ => none).map ((addrToExprIns a).1 ++ ·)) = some ins → NoFoldI ins :=
      fun ins he => option_orElse_nofold he hnar fun ins' hm => by
        rw [Option.map_eq_some_iff] at hm; obtain ⟨c, hc, rfl⟩ := hm
        exact noFoldI_append (addrToExprIns_props a).1 (hcor c hc)
    cases pd with
    | vec _ => cases hw
    | gpr rd =>
      dsimp only [bind] at hw
      rw [Option.bind_eq_some_iff] at hw; obtain ⟨ins, hins, hw⟩ := hw; cases hw
      exact noFoldI_append (hem ins hins) (isFoldCandI_setccOnly _ _)
    | flag cc =>
      cases neg <;> simp only [↓reduceIte, Bool.false_eq_true, bind] at hw
      · split at hw
        · rw [Option.bind_eq_some_iff] at hw; obtain ⟨is0, hins, hw⟩ := hw; cases hw
          exact hem is hins
        · cases hw
      · split at hw
        · rw [Option.bind_eq_some_iff] at hw; obtain ⟨is0, hins, hw⟩ := hw; cases hw
          exact hem is hins
        · cases hw

public theorem x64TestMemZextIdxIns_nofold {n : Nat} {neg : Bool} {rb ri : Reg64}
    {sc : AddrScale} {disp : Int64} {pb : PArg Reg64 RegMm CondCode (.bits n)}
    {pd : PDst Reg64 RegMm CondCode .bool} {is : List Instr} {cl : FlagMask}
    (h : x64TestMemZextIdxIns n neg rb ri sc disp pb pd = some (is, cl)) : NoFoldI is := by
  dsimp only [x64TestMemZextIdxIns] at h; peel_det h; cases h
  exact noFoldI_cons rfl (x64TestMemIns_nofold (by assumption))

public theorem x64AluMemIns_nofold {n : Nat} {code : OpCode [.bits n, .bits n] [.bits n]}
    {memRhs : Bool} {a : AddrArg Reg64} {pb : PArg Reg64 RegMm CondCode (.bits n)} {rd : Reg64}
    {is : List Instr} {cl : FlagMask} (h : x64AluMemIns n code memRhs a pb rd = some (is, cl)) :
    NoFoldI is := by
  dsimp only [x64AluMemIns] at h; split at h
  · cases h
  · cases hk : x64AluMemKind? code with
    | none => rw [hk] at h; cases h
    | some k =>
      rw [hk] at h; dsimp only at h
      split at h
      · cases h
      · refine withWidth_elim_local h fun w _ hw => ?_
        cases hpb : (‹n = w.bits› ▸ pb) <;> rw [hpb] at hw <;> dsimp only at hw <;>
          try (cases hw; done)
        · split at hw
          · cases hw
            exact noFoldI_append (addrToExprIns_props a).1
              (noFoldI_cons (isFoldCandI_aluBinI _ _ _ _) noFoldI_nil)
          · split at hw
            · cases hw
            · cases hw
              exact noFoldI_append (noFoldI_append (noFoldI_cons
                (isFoldCandI_movWI _ _ _) noFoldI_nil)
                (addrToExprIns_props a).1) (noFoldI_cons (isFoldCandI_aluBinI _ _ _ _) noFoldI_nil)
        · split at hw
          · cases hw
          · cases hw
            exact noFoldI_append (noFoldI_append (noFoldI_cons (isFoldCandI_moviI _ _) noFoldI_nil)
              (addrToExprIns_props a).1) (noFoldI_cons (isFoldCandI_aluBinI _ _ _ _) noFoldI_nil)

public theorem x64JnzMemIns_nofold {a : AddrArg Reg64} {inv : Bool} {l : Sym}
    {is : List Instr} {cl : FlagMask} (h : x64JnzMemIns a inv l = some (is, cl)) :
    is ≠ [] ∧ NoFoldI is := by
  dsimp only [x64JnzMemIns] at h; split at h
  · cases h
  · cases h
    exact ⟨by simp, noFoldI_append (addrToExprIns_props a).1
      (noFoldI_cons rfl (noFoldI_cons rfl noFoldI_nil))⟩

public theorem x64RmwMemIns_nofold {n : Nat} {code : OpCode [.bits n, .bits n] [.bits n]}
    {a : AddrArg Reg64} {pb : PArg Reg64 RegMm CondCode (.bits n)}
    {is : List Instr} {cl : FlagMask} (h : x64RmwMemIns n code a pb = some (is, cl)) : NoFoldI is :=
      by
  dsimp only [x64RmwMemIns] at h; split at h
  · cases h
  · cases hk : x64RmwKind? code with
    | none => rw [hk] at h; cases h
    | some k =>
      rw [hk] at h; dsimp only at h
      refine withWidth_elim_local h fun w _ hw => ?_
      cases hpb : (‹n = w.bits› ▸ pb) <;> rw [hpb] at hw <;> dsimp only at hw <;>
        try (cases hw; done)
      · cases hw
        exact noFoldI_append (addrToExprIns_props a).1
          (noFoldI_cons (isFoldCandI_rmwMemI _ _ _ _) noFoldI_nil)
      · split at hw
        · cases hw
          exact noFoldI_append (addrToExprIns_props a).1
            (noFoldI_cons (by cases w <;> rfl) noFoldI_nil)
        · split at hw
          · cases hw
            exact noFoldI_append (addrToExprIns_props a).1
              (noFoldI_cons (by cases w <;> rfl) noFoldI_nil)
          · split at hw <;> cases hw
            · exact noFoldI_append (addrToExprIns_props a).1
                (noFoldI_cons (isFoldCandI_rmwMemI _ _ _ _) noFoldI_nil)
            · exact noFoldI_append (addrToExprIns_props a).1
                (noFoldI_cons (isFoldCandI_moviI _ _)
                  (noFoldI_cons (isFoldCandI_rmwMemI _ _ _ _) noFoldI_nil))

public theorem x64LeaArithIns_nofold {w : Nat} {base? : Option Reg64} {idx : Reg64}
    {sc : AddrScale} {disp : Int64} {rd : Reg64} {is : List Instr} {cl : FlagMask}
    (h : x64LeaArithIns w base? idx sc disp rd = some (is, cl)) : NoFoldI is := by
  dsimp only [x64LeaArithIns] at h
  split at h
  · cases h
  · cases base? <;> split at h <;>
    repeat' (first | split at h | cases h | exact noFoldI_cons rfl noFoldI_nil)

public theorem x64TestJccIns_nofold {neg : Bool} {n : Nat} {r : Reg64} {mask : BitVec n} {l : Sym}
    {is : List Instr} {cl : FlagMask} (h : x64TestJccIns neg n r mask l = some (is, cl)) :
    is ≠ [] ∧ NoFoldI is := by
  dsimp only [x64TestJccIns] at h
  cases hs : signTestWidth? n mask with
  | none => rw [hs] at h; cases h
  | some w =>
    rw [hs] at h; cases h
    exact ⟨by simp, noFoldI_cons (by cases w <;> rfl) (noFoldI_cons rfl noFoldI_nil)⟩

public theorem x64MoviDeadFlags_nofold (rd : Reg64) (c : BitVec 64) :
    ∀ d ∈ (x64MoviDeadFlags rd c).1, isFoldCand d = false := by
  dsimp only [x64MoviDeadFlags]; split
  · exact noFold_emitClean (noFoldI_cons rfl noFoldI_nil)
  · exact noFold_emitClean (noFoldI_cons (isFoldCandI_moviI _ _) noFoldI_nil)

private theorem cmpMemCoreScrIns_nofold {scr : List (Reg64 × BitVec 64)} {preEmpty : Bool}
    {w : Width} {addr : AddrExpr} {swapped : Bool} {pb : PArg Reg64 RegMm CondCode (.bits w.bits)}
    {is : List Instr} {s' : List (Reg64 × BitVec 64)}
    (h : cmpMemCoreScrIns scr preEmpty w addr swapped pb = some (is, s')) : NoFoldI is := by
  cases pb <;> dsimp only [cmpMemCoreScrIns] at h <;> try (cases h; done)
  · split at h <;> cases h <;> exact noFoldI_cons (by cases w <;> rfl) noFoldI_nil
  · split at h
    · cases h
      refine noFoldI_append ?_ (noFoldI_cons (by cases w <;> rfl) noFoldI_nil)
      split
      · exact x64MovImmScr_nofold _ _
      · split
        · exact noFoldI_nil
        · exact noFoldI_cons (isFoldCandI_moviI _ _) noFoldI_nil
    · split at h <;> cases h
      · exact noFoldI_cons (by cases w <;> rfl) noFoldI_nil
      · refine noFoldI_append ?_ (noFoldI_cons (by cases w <;> rfl) noFoldI_nil)
        split
        · exact x64MovImmScr_nofold _ _
        · split
          · exact noFoldI_nil
          · exact noFoldI_cons (isFoldCandI_moviI _ _) noFoldI_nil

public theorem x64CmpMemAddrScr_nofold {scr : List (Reg64 × BitVec 64)} {sa : Option
  (ScrAddr Reg64)}
    {co : CmpOp} {n : Nat} {a : AddrArg Reg64} {pb : PArg Reg64 RegMm CondCode (.bits n)}
    {pd : PDst Reg64 RegMm CondCode .bool} {c : List Directive} {cl : FlagMask}
    {s' : List (Reg64 × BitVec 64)} {sa' : Option (ScrAddr Reg64)}
    (h : x64CmpMemAddrScr scr sa co n a pb pd = some (c, cl, s', sa')) :
    ∀ d ∈ c, isFoldCand d = false := by
  dsimp only [x64CmpMemAddrScr] at h; split at h
  · cases h
  · rw [Option.map_eq_some_iff] at h
    obtain ⟨⟨ci, cl', s''⟩, h1, h2⟩ := h
    injection h2 with h2; subst h2
    refine noFold_emitClean (withWidth_elim_local h1 fun w _ hw => ?_)
    cases pd with
    | vec _ => cases hw
    | flag cc =>
      dsimp only [bind] at hw; split at hw
      · rw [Option.bind_eq_some_iff] at hw; obtain ⟨⟨core, scr1⟩, hcore, hw⟩ := hw; cases hw
        exact noFoldI_append (addrToExprIns_props a).1 (cmpMemCoreScrIns_nofold hcore)
      · split at hw
        · rw [Option.bind_eq_some_iff] at hw; obtain ⟨⟨core, scr1⟩, hcore, hw⟩ := hw; cases hw
          exact noFoldI_append (addrToExprIns_props a).1 (cmpMemCoreScrIns_nofold hcore)
        · cases hw
    | gpr rd =>
      dsimp only [bind] at hw
      rw [Option.bind_eq_some_iff] at hw; obtain ⟨⟨core, scr1⟩, hcore, hw⟩ := hw; cases hw
      exact noFoldI_append (noFoldI_append (addrToExprIns_props a).1
        (cmpMemCoreScrIns_nofold hcore)) (isFoldCandI_setccOnly _ _)

private theorem testDirectScrIns_nofold {scr : List (Reg64 × BitVec 64)} {w : Width}
    {pa pb : PArg Reg64 RegMm CondCode (.bits w.bits)} {is : List Instr}
    {s' : List (Reg64 × BitVec 64)} (h : testDirectScrIns scr w pa pb = some (is, s')) :
    NoFoldI is := by
  cases pa <;> cases pb <;> dsimp only [testDirectScrIns] at h <;> try (cases h; done)
  · cases h; exact noFoldI_cons (by cases w <;> rfl) noFoldI_nil
  · injection h with h; rw [Prod.mk.injEq] at h; rw [← h.1]; split
    · exact noFoldI_cons rfl noFoldI_nil
    · split
      · exact noFoldI_cons (by cases w <;> rfl) noFoldI_nil
      · split
        · exact noFoldI_cons rfl noFoldI_nil
        · exact noFoldI_append (x64MovImmScr_nofold _ _) (noFoldI_cons
          (by cases w <;> rfl) noFoldI_nil)
  · injection h with h; rw [Prod.mk.injEq] at h; rw [← h.1]; split
    · exact noFoldI_cons rfl noFoldI_nil
    · split
      · exact noFoldI_cons (by cases w <;> rfl) noFoldI_nil
      · split
        · exact noFoldI_cons rfl noFoldI_nil
        · exact noFoldI_append (x64MovImmScr_nofold _ _) (noFoldI_cons
          (by cases w <;> rfl) noFoldI_nil)
  · cases h
    exact noFoldI_append (noFoldI_append (x64MovImmScr_nofold _ _) (x64MovImmScr_nofold _ _))
      (noFoldI_cons (by cases w <;> rfl) noFoldI_nil)

public theorem x64TestOpScrIns_nofold {scr : List (Reg64 × BitVec 64)} {n : Nat} {neg : Bool}
    {pa pb : PArg Reg64 RegMm CondCode (.bits n)} {pd : PDst Reg64 RegMm CondCode .bool}
    {is : List Instr} {cl : FlagMask} {s' : List (Reg64 × BitVec 64)}
    (h : x64TestOpScrIns scr n neg pa pb pd = some (is, cl, s')) : NoFoldI is := by
  refine withWidth_elim_local h fun w _ hw => ?_
  cases pd with
  | vec _ => cases hw
  | flag cc =>
    cases neg <;> dsimp only at hw <;> peel_det hw <;> cases hw <;>
      exact testDirectScrIns_nofold (by assumption)
  | gpr rd =>
    dsimp only at hw
    cases hpa : (‹n = w.bits› ▸ (pa, pb)).1 <;> rw [hpa] at hw <;> dsimp only at hw <;>
      try (cases hw; done)
    · peel_det hw <;> cases hw <;>
        exact noFoldI_append (testDirectScrIns_nofold (by assumption)) (isFoldCandI_setccOnly _ _)
    · cases hpb : (‹n = w.bits› ▸ (pa, pb)).2 <;> rw [hpb] at hw <;> dsimp only at hw <;>
        try (cases hw; done)
      · peel_det hw <;> cases hw <;>
          exact noFoldI_append (testDirectScrIns_nofold (by assumption)) (isFoldCandI_setccOnly _ _)
      · cases hw; exact noFoldI_cons (isFoldCandI_moviI _ _) noFoldI_nil

public theorem x64TestMemScrIns_nofold {scr : List (Reg64 × BitVec 64)} {n : Nat} {neg : Bool}
    {a : AddrArg Reg64} {pb : PArg Reg64 RegMm CondCode (.bits n)}
    {pd : PDst Reg64 RegMm CondCode .bool} {is : List Instr} {cl : FlagMask}
    {s' : List (Reg64 × BitVec 64)}
    (h : x64TestMemScrIns scr n neg a pb pd = some (is, cl, s')) : NoFoldI is := by
  dsimp only [x64TestMemScrIns] at h; split at h
  · cases h
  · refine withWidth_elim_local h fun w _ hw => ?_
    generalize hpb_eq : (‹n = w.bits› ▸ pb) = pb' at hw
    let pre := (addrToExprIns a).1
    let addr := (addrToExprIns a).2.1
    let scr0 := if pre.isEmpty then scr else x64ScrKill [.r10] scr
    have hnar : ∀ p,
        (match pb' with
         | .imm cy =>
           (singleNonZeroByte? w (cy.setWidth 64)).bind fun (k, b8) =>
             (addAddrByteOff? a k).bind fun a' =>
               if x64AddrValid a' then
                 let pre' := (addrToExprIns a').1
                 let addr' := (addrToExprIns a').2.1
                 let scr' := if pre'.isEmpty then scr else x64ScrKill [.r10] scr
                 some (pre' ++ [x64InsI .W8 (.test (.mem addr') (immBitsOp .W8 b8))], scr')
               else none
         | _ => none) = some p → NoFoldI p.1 := by
      intro p hn
      cases pb' <;> dsimp only at hn <;> try (cases hn; done)
      rw [Option.bind_eq_some_iff] at hn; obtain ⟨⟨k, b8⟩, _, hn⟩ := hn
      rw [Option.bind_eq_some_iff] at hn; obtain ⟨a', _, hn⟩ := hn
      split at hn <;> cases hn
      exact noFoldI_append (addrToExprIns_props a').1 (noFoldI_cons rfl noFoldI_nil)
    have hcor : ∀ p,
        (match pb' with
         | .gpr ry => some ([x64InsI w (.test (.mem addr) (.reg (regW w ry)))], scr0)
         | .imm cy =>
           if w != Width.W64 || fitsImm32 (cy.setWidth 64) then
             some ([x64InsI w (.test (.mem addr) (immBitsOp w cy))], scr0)
           else if fitsUImm32 (cy.setWidth 64) then
             some ([x64InsI .W32 (.test (.mem addr) (immBitsOp .W32 (cy.setWidth 32)))], scr0)
           else
             let c64 := cy.setWidth 64
             let (mv, rx, scr1) :=
               if pre.isEmpty then x64MovImmScr scr0 c64
               else if scr0.any (fun p => p.1 == Reg64.r11 && p.2 == c64) then ([], .r11, scr0)
               else ([moviI .r11 c64], .r11, x64ScrPut .r11 c64 scr0)
             some (mv ++ [x64InsI w (.test (.mem addr) (.reg (regW w rx)))], scr1)
         | .vec _ => none) = some p → NoFoldI p.1 := by
      intro p hc
      cases pb' <;> dsimp only at hc <;> try (cases hc; done)
      · cases hc; exact noFoldI_cons (by cases w <;> rfl) noFoldI_nil
      · split at hc
        · cases hc; exact noFoldI_cons (by cases w <;> rfl) noFoldI_nil
        · split at hc
          · cases hc; exact noFoldI_cons rfl noFoldI_nil
          · cases hc
            refine noFoldI_append ?_ (noFoldI_cons (by cases w <;> rfl) noFoldI_nil)
            split
            · exact x64MovImmScr_nofold _ _
            · split
              · exact noFoldI_nil
              · exact noFoldI_cons rfl noFoldI_nil
    have hem : ∀ p,
        ((match pb' with
          | .imm cy =>
            (singleNonZeroByte? w (cy.setWidth 64)).bind fun (k, b8) =>
              (addAddrByteOff? a k).bind fun a' =>
                if x64AddrValid a' then
                  let pre' := (addrToExprIns a').1
                  let addr' := (addrToExprIns a').2.1
                  let scr' := if pre'.isEmpty then scr else x64ScrKill [.r10] scr
                  some (pre' ++ [x64InsI .W8 (.test (.mem addr') (immBitsOp .W8 b8))], scr')
                else none
          | _ => none) <|>
         (match pb' with
          | .gpr ry => some ([x64InsI w (.test (.mem addr) (.reg (regW w ry)))], scr0)
          | .imm cy =>
            if w != Width.W64 || fitsImm32 (cy.setWidth 64) then
              some ([x64InsI w (.test (.mem addr) (immBitsOp w cy))], scr0)
            else if fitsUImm32 (cy.setWidth 64) then
              some ([x64InsI .W32 (.test (.mem addr) (immBitsOp .W32 (cy.setWidth 32)))], scr0)
            else
              let c64 := cy.setWidth 64
              let (mv, rx, scr1) :=
                if pre.isEmpty then x64MovImmScr scr0 c64
                else if scr0.any (fun p => p.1 == Reg64.r11 && p.2 == c64) then ([], .r11, scr0)
                else ([moviI .r11 c64], .r11, x64ScrPut .r11 c64 scr0)
              some (mv ++ [x64InsI w (.test (.mem addr) (.reg (regW w rx)))], scr1)
          | .vec _ => none).map fun (c, s') => (pre ++ c, s')) = some p → NoFoldI p.1 :=
      fun p he => option_orElse_nofold (P := fun q => NoFoldI q.1) he hnar fun p' hm => by
        rw [Option.map_eq_some_iff] at hm; obtain ⟨⟨c, s1⟩, hc, rfl⟩ := hm
        exact noFoldI_append (addrToExprIns_props a).1 (hcor (c, s1) hc)
    cases pd with
    | vec _ => cases hw
    | gpr rd =>
      dsimp only [bind] at hw
      rw [Option.bind_eq_some_iff] at hw; obtain ⟨⟨is0, s1⟩, hins, hw⟩ := hw; cases hw
      exact noFoldI_append (hem (is0, s1) hins) (isFoldCandI_setccOnly _ _)
    | flag cc =>
      cases neg <;> simp only [↓reduceIte, Bool.false_eq_true, bind] at hw
      · split at hw
        · rw [Option.bind_eq_some_iff] at hw; obtain ⟨⟨is0, s1⟩, hins, hw⟩ := hw; cases hw
          exact hem (is0, s1) hins
        · cases hw
      · split at hw
        · rw [Option.bind_eq_some_iff] at hw; obtain ⟨⟨is0, s1⟩, hins, hw⟩ := hw; cases hw
          exact hem (is0, s1) hins
        · cases hw

/-! ### 6d. `x64OpIns` / `x64OpScr` / `x64OpAddrScr` `FoldOkI` -/

private theorem opCopyBitsIns_nofold {w : Width} {pa : PArg Reg64 RegMm CondCode (.bits w.bits)}
    {rd : Reg64} {is : List Instr} {cl : FlagMask} (h : opCopyBitsIns w pa rd = some (is, cl)) :
    NoFoldI is := by
  cases pa <;> dsimp only [opCopyBitsIns] at h <;> try (cases h; done)
  · split at h <;> cases h
    · exact noFoldI_nil
    · exact noFoldI_cons (isFoldCandI_movWI _ _ _) noFoldI_nil
  · cases h; exact noFoldI_cons (isFoldCandI_moviI _ _) noFoldI_nil

private theorem opCopyBoolIns_nofold {pa : PArg Reg64 RegMm CondCode .bool}
    {pd : PDst Reg64 RegMm CondCode .bool} {is : List Instr} {cl : FlagMask}
    (h : opCopyBoolIns pa pd = some (is, cl)) : NoFoldI is := by
  cases pd with
  | vec _ | flag _ => cases h
  | gpr rd =>
    cases pa <;> dsimp only [opCopyBoolIns] at h <;> try (cases h; done)
    · split at h <;> cases h
      · exact noFoldI_nil
      · exact noFoldI_cons rfl noFoldI_nil
    · cases h; exact isFoldCandI_setccOnly _ _
    · cases h; exact noFoldI_cons (isFoldCandI_moviI _ _) noFoldI_nil

private theorem boolBinSelfIns_nofold {insFn : Dst .W8 → Operand .W8 → Operation .W8}
    {rd : Reg64} {pb : PArg Reg64 RegMm CondCode .bool} {is : List Instr} {cl : FlagMask}
    (h : boolBinSelfIns insFn rd pb = some (is, cl)) : NoFoldI is := by
  cases pb <;> dsimp only [boolBinSelfIns, bind] at h <;> try (cases h; done)
  · cases h; exact noFoldI_cons rfl noFoldI_nil
  · rw [Option.bind_eq_some_iff] at h; obtain ⟨d2, h2, h⟩ := h; cases h
    exact noFoldI_cons (isFoldCandI_boolArgTo8I h2) (noFoldI_cons rfl noFoldI_nil)
  · rw [Option.bind_eq_some_iff] at h; obtain ⟨d2, h2, h⟩ := h; cases h
    exact noFoldI_cons (isFoldCandI_boolArgTo8I h2) (noFoldI_cons rfl noFoldI_nil)

private theorem boolBinDstIns_nofold {insFn : Dst .W8 → Operand .W8 → Operation .W8}
    {rd : Reg64} {pa pb : PArg Reg64 RegMm CondCode .bool} {is : List Instr} {cl : FlagMask}
    (h : boolBinDstIns insFn rd pa pb = some (is, cl)) : NoFoldI is := by
  dsimp only [boolBinDstIns, bind] at h
  rw [Option.bind_eq_some_iff] at h; obtain ⟨d1, h1, h⟩ := h
  cases pb <;> dsimp only at h <;> try (cases h; done)
  · cases h; exact noFoldI_cons (isFoldCandI_boolArgTo8I h1) (noFoldI_cons rfl noFoldI_nil)
  · rw [Option.bind_eq_some_iff] at h; obtain ⟨d2, h2, h⟩ := h; cases h
    exact noFoldI_cons (isFoldCandI_boolArgTo8I h1)
      (noFoldI_cons (isFoldCandI_boolArgTo8I h2) (noFoldI_cons rfl noFoldI_nil))
  · rw [Option.bind_eq_some_iff] at h; obtain ⟨d2, h2, h⟩ := h; cases h
    exact noFoldI_cons (isFoldCandI_boolArgTo8I h1)
      (noFoldI_cons (isFoldCandI_boolArgTo8I h2) (noFoldI_cons rfl noFoldI_nil))

private theorem opBoolBinIns_nofold {op : Bool → Bool → Bool}
    {insFn : Dst .W8 → Operand .W8 → Operation .W8}
    {pa pb : PArg Reg64 RegMm CondCode .bool} {pd : PDst Reg64 RegMm CondCode .bool}
    {is : List Instr} {cl : FlagMask} (h : opBoolBinIns op insFn pa pb pd = some (is, cl)) :
    NoFoldI is := by
  cases pd with
  | vec _ | flag _ => cases h
  | gpr rd =>
    cases pa <;> cases pb <;> dsimp only [opBoolBinIns] at h <;>
      repeat' (first | split at h | exact boolBinSelfIns_nofold h | exact boolBinDstIns_nofold h |
        (cases h; exact noFoldI_cons (isFoldCandI_moviI _ _) noFoldI_nil))

private theorem opBoolNotIns_nofold {pa : PArg Reg64 RegMm CondCode .bool}
    {pd : PDst Reg64 RegMm CondCode .bool} {is : List Instr} {cl : FlagMask}
    (h : opBoolNotIns pa pd = some (is, cl)) : NoFoldI is := by
  cases pd with
  | vec _ => cases h
  | flag cc =>
    cases pa <;> dsimp only [opBoolNotIns] at h <;> try (cases h; done)
    · split at h <;> cases h; exact noFoldI_nil
  | gpr rd =>
    cases pa <;> dsimp only [opBoolNotIns] at h <;> try (cases h; done)
    · split at h <;> cases h
      · exact noFoldI_cons rfl noFoldI_nil
      · exact noFoldI_cons rfl (noFoldI_cons rfl noFoldI_nil)
    · cases h; exact isFoldCandI_setccOnly _ _
    · cases h; exact noFoldI_cons (isFoldCandI_moviI _ _) noFoldI_nil

private theorem opNegIns_nofold {w : Width} {pa : PArg Reg64 RegMm CondCode (.bits w.bits)}
    {rd : Reg64} {is : List Instr} {cl : FlagMask} (h : opNegIns w pa rd = some (is, cl)) :
    NoFoldI is := by
  cases pa <;> dsimp only [opNegIns] at h <;> try (cases h; done)
  · cases h
    refine noFoldI_append ?_ (noFoldI_cons (by cases w <;> rfl) noFoldI_nil)
    split
    · exact noFoldI_nil
    · exact noFoldI_cons (isFoldCandI_movWI _ _ _) noFoldI_nil
  · cases h; exact noFoldI_cons (isFoldCandI_moviI _ _) noFoldI_nil

private theorem opNotIns_nofold {w : Width} {pa : PArg Reg64 RegMm CondCode (.bits w.bits)}
    {rd : Reg64} {is : List Instr} {cl : FlagMask} (h : opNotIns w pa rd = some (is, cl)) :
    NoFoldI is := by
  cases pa <;> dsimp only [opNotIns] at h <;> try (cases h; done)
  · cases h
    refine noFoldI_append ?_ (noFoldI_cons (by cases w <;> rfl) noFoldI_nil)
    split
    · exact noFoldI_nil
    · exact noFoldI_cons (isFoldCandI_movWI _ _ _) noFoldI_nil
  · cases h; exact noFoldI_cons (isFoldCandI_moviI _ _) noFoldI_nil

private theorem opBinLeaImm?_nofold {w : Width} {k : AluBinKind} {ra : Reg64} {cb : BitVec w.bits}
    {rd : Reg64} {is : List Instr} {cl : FlagMask}
    (h : opBinLeaImm? w k ra cb rd = some (is, cl)) : NoFoldI is := by
  cases k <;> cases w <;> dsimp only [opBinLeaImm?] at h <;>
    repeat' (first | split at h | cases h | exact noFoldI_cons rfl noFoldI_nil)

private theorem opBinLeaReg?_nofold {w : Width} {k : AluBinKind} {ra rb rd : Reg64}
    {is : List Instr} {cl : FlagMask} (h : opBinLeaReg? w k ra rb rd = some (is, cl)) :
    NoFoldI is := by
  dsimp only [opBinLeaReg?] at h; split at h
  · split at h
    · cases h; exact noFoldI_cons (by cases w <;> rfl) noFoldI_nil
    · split at h <;> cases h; exact noFoldI_cons (by cases w <;> rfl) noFoldI_nil
  · cases h

private theorem opBinLeaMul?_nofold {w : Width} {k : AluBinKind} {ra : Reg64} {cb : BitVec w.bits}
    {rd : Reg64} {is : List Instr} {cl : FlagMask}
    (h : opBinLeaMul? w k ra cb rd = some (is, cl)) : NoFoldI is := by
  dsimp only [opBinLeaMul?] at h; split at h
  · repeat' (first | split at h | cases h)
    all_goals
      simp only [noFoldI_cons_iff, noFoldI_nil_iff, and_true]
      first | (cases w <;> rfl) | exact ⟨by cases w <;> rfl, by cases w <;> rfl⟩
  · cases h

private theorem opBinAndMask?_nofold {w : Width} {k : AluBinKind} {ra : Reg64} {cb : BitVec w.bits}
    {rd : Reg64} {is : List Instr} {cl : FlagMask}
    (h : opBinAndMask? w k ra cb rd = some (is, cl)) : NoFoldI is := by
  dsimp only [opBinAndMask?] at h; split at h
  · split at h
    · cases h; exact noFoldI_cons rfl noFoldI_nil
    · split at h
      · cases h; exact noFoldI_cons rfl noFoldI_nil
      · split at h <;> cases h; exact noFoldI_cons (isFoldCandI_movlI _ _) noFoldI_nil
  · cases h

private theorem option_getD_nofold {α : Type} {o : Option α} {d : α} {P : α → Prop}
    (ho : ∀ x, o = some x → P x) (hd : P d) : P (o.getD d) := by
  cases h : o with
  | none => exact hd
  | some x => exact ho x h

private theorem opBinIns_nofold {w : Width} {k : AluBinKind}
    {pa pb : PArg Reg64 RegMm CondCode (.bits w.bits)} {rd : Reg64} {vh : VariantHint}
    {is : List Instr} {cl : FlagMask} (h : opBinIns w k pa pb rd vh = some (is, cl)) :
    NoFoldI is := by
  have hpre_nf : ∀ r : Reg64, NoFoldI (if r == rd then [] else [movWI w rd r]) := fun r => by
    split
    · exact noFoldI_nil
    · exact noFoldI_cons (isFoldCandI_movWI _ _ _) noFoldI_nil
  have hri : ∀ ra cb, NoFoldI (Option.getD
      (opBinLeaImm? w k ra cb rd <|> opBinLeaMul? w k ra cb rd <|> opBinAndMask? w k ra cb rd)
      (let pre := if ra == rd then [] else [movWI w rd ra]
       if w != Width.W64 || fitsImm32 (cb.setWidth 64) then
         (pre ++ [aluBinI w k rd (immBitsOp w cb)], maskAll)
       else ([moviI .r10 (cb.setWidth 64)] ++ pre ++ [aluBinI w k rd (.reg (regW w .r10))],
         maskAll))).1 := by
    intro ra cb
    refine option_getD_nofold (P := fun q : List Instr × FlagMask => NoFoldI q.1) (fun p hp =>
      option_orElse_nofold (P := fun q : List Instr × FlagMask => NoFoldI q.1) hp
        (fun q hq => opBinLeaImm?_nofold hq)
        (fun q hq => option_orElse_nofold (P := fun q : List Instr × FlagMask => NoFoldI q.1) hq
          (fun r hr => opBinLeaMul?_nofold hr)
          (fun r hr => opBinAndMask?_nofold hr))) ?_
    cases hc : (w != Width.W64 || fitsImm32 (cb.setWidth 64))
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact noFoldI_append (noFoldI_append (noFoldI_cons (isFoldCandI_moviI _ _) noFoldI_nil)
        (hpre_nf ra))
        (noFoldI_cons (isFoldCandI_aluBinI _ _ _ _) noFoldI_nil)
    · simp only [↓reduceIte]
      exact noFoldI_append (hpre_nf ra) (noFoldI_cons (isFoldCandI_aluBinI _ _ _ _) noFoldI_nil)
  dsimp only [opBinIns] at h
  have hcore :
      (let regImm (ra : Reg64) (cb : BitVec w.bits) : List Instr × FlagMask :=
         let pre := if ra == rd then [] else [movWI w rd ra]
         if w != Width.W64 || fitsImm32 (cb.setWidth 64) then
           (pre ++ [aluBinI w k rd (immBitsOp w cb)], maskAll)
         else ([moviI .r10 (cb.setWidth 64)] ++ pre ++ [aluBinI w k rd (.reg (regW w .r10))],
           maskAll)
       PArg.casesOn (motive := fun t _ => (Val t → Option (List Instr × FlagMask)) →
           Option (List Instr × FlagMask)) pa
        (fun ra _ => PArg.casesOn (motive := fun t _ => (Val t → Option (List Instr × FlagMask)) →
            Option (List Instr × FlagMask)) pb
          (fun rb _ =>
            if ra == rd then some ([aluBinI w k rd (.reg (regW w rb))], maskAll)
            else if k.isComm && rb == rd then some ([aluBinI w k rd (.reg (regW w ra))], maskAll)
            else if k == .sub && rb == rd then
              some ([x64InsI w (.neg (.reg (regW w rd))),
                     aluBinI w .add rd (.reg (regW w ra))], maskAll)
            else Option.casesOn (opBinLeaReg? w k ra rb rd)
              (if rb != rd then some ([movWI w rd ra, aluBinI w k rd (.reg (regW w rb))], maskAll)
               else some ([movWI w .r11 ra, aluBinI w k .r11 (.reg (regW w rb)),
                      movWI w rd .r11], maskAll)) some)
          (fun _ _ => none) (fun _ _ => none) (fun cb kk => kk cb) fun cb =>
            some ((opBinLeaImm? w k ra cb rd <|> opBinLeaMul? w k ra cb rd <|>
              opBinAndMask? w k ra cb rd).getD (regImm ra cb)))
        (fun _ _ => none) (fun _ _ => none) (fun ca kk => kk ca) fun ca =>
          PArg.casesOn (motive := fun t _ => (Val t → Option (List Instr × FlagMask)) →
              Option (List Instr × FlagMask)) pb
            (fun rb _ =>
              if k == .sub && ca == 0 then
                let pre := if rb == rd then [] else [movWI w rd rb]
                some (pre ++ [x64InsI w (.neg (.reg (regW w rd)))], maskAll)
              else if k == .sub && ca == ~~~0#w.bits then
                let pre := if rb == rd then [] else [movWI w rd rb]
                some (pre ++ [x64InsI w (.not (.reg (regW w rd)))], maskNone)
              else if k.isComm then
                some ((opBinLeaImm? w k rb ca rd <|> opBinLeaMul? w k rb ca rd <|>
                  opBinAndMask? w k rb ca rd).getD (regImm rb ca))
              else if rb != rd then
                some ([moviI rd (ca.setWidth 64), aluBinI w .sub rd (.reg (regW w rb))], maskAll)
              else
                some ([moviI .r11 (ca.setWidth 64), aluBinI w .sub .r11 (.reg (regW w rb)),
                       movWI w rd .r11], maskAll))
            (fun _ _ => none) (fun _ _ => none) (fun cb kk => kk cb)
            fun cb => some ([moviI rd ((k.eval ca cb).setWidth 64)], maskNone)) = some (is, cl) →
      NoFoldI is := by
    intro hc
    cases pa <;> cases pb <;> dsimp only at hc <;> try (cases hc; done)
    · split at hc
      · cases hc; exact noFoldI_cons (isFoldCandI_aluBinI _ _ _ _) noFoldI_nil
      · split at hc
        · cases hc; exact noFoldI_cons (isFoldCandI_aluBinI _ _ _ _) noFoldI_nil
        · split at hc
          · cases hc
            exact noFoldI_cons (by cases w <;> rfl) (noFoldI_cons
              (isFoldCandI_aluBinI _ _ _ _) noFoldI_nil)
          · cases hlea : opBinLeaReg? w k _ _ rd with
            | some p => rw [hlea] at hc; cases hc; exact opBinLeaReg?_nofold hlea
            | none =>
              rw [hlea] at hc; split at hc <;> cases hc
              · exact noFoldI_cons (isFoldCandI_movWI _ _ _)
                  (noFoldI_cons (isFoldCandI_aluBinI _ _ _ _) noFoldI_nil)
              · exact noFoldI_cons (isFoldCandI_movWI _ _ _)
                  (noFoldI_cons (isFoldCandI_aluBinI _ _ _ _)
                    (noFoldI_cons (isFoldCandI_movWI _ _ _) noFoldI_nil))
    · injection hc with hc; rw [Prod.mk.injEq] at hc; rw [← hc.1]; exact hri _ _
    · split at hc
      · cases hc; exact noFoldI_append (hpre_nf _) (noFoldI_cons (by cases w <;> rfl) noFoldI_nil)
      · split at hc
        · cases hc; exact noFoldI_append (hpre_nf _) (noFoldI_cons (by cases w <;> rfl) noFoldI_nil)
        · split at hc
          · injection hc with hc; rw [Prod.mk.injEq] at hc; rw [← hc.1]; exact hri _ _
          · split at hc <;> cases hc
            · exact noFoldI_cons (isFoldCandI_moviI _ _)
                (noFoldI_cons (isFoldCandI_aluBinI _ _ _ _) noFoldI_nil)
            · exact noFoldI_cons (isFoldCandI_moviI _ _)
                (noFoldI_cons (isFoldCandI_aluBinI _ _ _ _)
                  (noFoldI_cons (isFoldCandI_movWI _ _ _) noFoldI_nil))
    · cases hc; exact noFoldI_cons (isFoldCandI_moviI _ _) noFoldI_nil
  cases vh with
  | disp off =>
    dsimp only at h
    cases hw : ((w == Width.W32 || w == Width.W64) && fitsImm32 off.toBitVec)
    · simp only [hw, Bool.false_eq_true, ↓reduceIte] at h; exact hcore h
    · simp only [hw, ↓reduceIte] at h
      cases k <;> cases pa <;> cases pb <;> dsimp only at h <;> try exact hcore h
      · by_cases heq : (off.toBitVec.setWidth w.bits == ‹Val (Ty.bits w.bits)›) = true
        · simp only [heq,
          ↓reduceIte] at h; cases h; exact noFoldI_cons (by cases w <;> rfl) noFoldI_nil
        · simp only [heq] at h; exact hcore h
      · by_cases heq : (off.toBitVec.setWidth w.bits == ‹Val (Ty.bits w.bits)›) = true
        · simp only [heq,
          ↓reduceIte] at h; cases h; exact noFoldI_cons (by cases w <;> rfl) noFoldI_nil
        · simp only [heq] at h; exact hcore h
      · by_cases heq : ((-off.toBitVec).setWidth w.bits == ‹Val (Ty.bits w.bits)›) = true
        · simp only [heq,
          ↓reduceIte] at h; cases h; exact noFoldI_cons (by cases w <;> rfl) noFoldI_nil
        · simp only [heq] at h; exact hcore h
  | decInc =>
    dsimp only at h
    cases k <;> cases pa <;> cases pb <;> dsimp only at h <;> try exact hcore h
    · by_cases h1 : (‹Val (Ty.bits w.bits)› == 1#w.bits) = true
      · simp only [h1, ↓reduceIte] at h; cases h
        exact noFoldI_append (hpre_nf _) (noFoldI_cons (by cases w <;> rfl) noFoldI_nil)
      · simp only [h1] at h
        by_cases h2 : (‹Val (Ty.bits w.bits)› == -1#w.bits) = true
        · simp only [h2, ↓reduceIte] at h; cases h
          exact noFoldI_append (hpre_nf _) (noFoldI_cons (by cases w <;> rfl) noFoldI_nil)
        · simp only [h2] at h; exact hcore h
    · by_cases h1 : (‹Val (Ty.bits w.bits)› == 1#w.bits) = true
      · simp only [h1, ↓reduceIte] at h; cases h
        exact noFoldI_append (hpre_nf _) (noFoldI_cons (by cases w <;> rfl) noFoldI_nil)
      · simp only [h1] at h; exact hcore h
    · by_cases h1 : (‹Val (Ty.bits w.bits)› == 1#w.bits) = true
      · simp only [h1, ↓reduceIte] at h; cases h
        exact noFoldI_append (hpre_nf _) (noFoldI_cons (by cases w <;> rfl) noFoldI_nil)
      · simp only [h1] at h
        by_cases h2 : (‹Val (Ty.bits w.bits)› == -1#w.bits) = true
        · simp only [h2, ↓reduceIte] at h; cases h
          exact noFoldI_append (hpre_nf _) (noFoldI_cons (by cases w <;> rfl) noFoldI_nil)
        · simp only [h2] at h; exact hcore h
  | _ => exact hcore h

private theorem shiftMaskRcxIns_nofold (w : Width) : NoFoldI (shiftMaskRcxIns w) := by
  cases w <;> first | exact noFoldI_nil | exact noFoldI_cons rfl noFoldI_nil

private theorem opShiftIns_nofold {w : Width} {sk : ShiftKind}
    {pa pb : PArg Reg64 RegMm CondCode (.bits w.bits)} {rd : Reg64}
    {is : List Instr} {cl : FlagMask} (h : opShiftIns w sk pa pb rd = some (is, cl)) :
    NoFoldI is := by
  have hsh : ∀ (r : Reg64) (sc : ShiftCountExpr),
      isFoldCandI (x64InsI w (sk.toOp (.reg (regW w r)) sc)) = false := by
    intro r sc; cases sk <;> cases w <;> rfl
  cases pb <;> dsimp only [opShiftIns] at h <;> try (cases h; done)
  · split at h
    · cases hbmi : sk.toBmi2Op? (w := w) with
      | none => rw [hbmi] at h; cases h
      | some bmiOp =>
        rw [hbmi] at h
        have hbm : ∀ d s1 s2, isFoldCandI (x64InsI w (bmiOp d s1 s2)) = false := by
          intro d s1 s2; cases sk <;> dsimp only [ShiftKind.toBmi2Op?] at hbmi <;> cases hbmi <;>
            cases w <;> rfl
        cases pa <;> dsimp only at h <;> try (cases h; done)
        · cases h; exact noFoldI_cons (hbm _ _ _) noFoldI_nil
        · cases h; exact noFoldI_cons (isFoldCandI_moviI _ _) (noFoldI_cons (hbm _ _ _) noFoldI_nil)
    · dsimp only [bind] at h
      rw [Option.bind_eq_some_iff] at h; obtain ⟨d1, hd1, h⟩ := h; cases h
      refine noFoldI_append (noFoldI_append (noFoldI_append
        (noFoldI_cons (isFoldCandI_argToBitsI hd1) (noFoldI_cons rfl noFoldI_nil)) ?_)
        (shiftMaskRcxIns_nofold w))
        (noFoldI_cons (hsh _ _) (noFoldI_cons rfl (noFoldI_cons
          (isFoldCandI_movWI _ _ _) noFoldI_nil)))
      split
      · exact noFoldI_nil
      · exact noFoldI_cons (isFoldCandI_movWI _ _ _) noFoldI_nil
  · rename_i cb
    split at h
    · exact opCopyBitsIns_nofold h
    · split at h
      · cases pa <;> dsimp only at h <;> try (cases h; done)
        · cases h; exact noFoldI_cons (by cases w <;> rfl) noFoldI_nil
        · cases h; exact noFoldI_cons (isFoldCandI_moviI _ _) noFoldI_nil
      · have hfb : ∀ (a : PArg Reg64 RegMm CondCode (.bits w.bits)) (is0 : List Instr)
        (cl0 : FlagMask),
            (do
              let setup ← match a with
                | .gpr ra => some (if ra == rd then [] else [movWI w rd ra])
                | .imm ca => some [moviI rd (ca.setWidth 64)]
                | .vec _ => none
              some (setup ++ [x64InsI w (sk.toOp (.reg (regW w rd))
                (.imm8 (.int64 (Int64.ofNat (cb.toNat % w.bits)))))],
                if sk.isRot then maskCF ||| maskOF else maskAll)) = some (is0, cl0) → NoFoldI is0 :=
                  by
          intro a is0 cl0 hf
          cases a <;> dsimp only [bind, Option.bind] at hf <;> cases hf
          · refine noFoldI_append ?_ (noFoldI_cons (hsh _ _) noFoldI_nil)
            split
            · exact noFoldI_nil
            · exact noFoldI_cons (isFoldCandI_movWI _ _ _) noFoldI_nil
          · exact noFoldI_cons (isFoldCandI_moviI _ _) (noFoldI_cons (hsh _ _) noFoldI_nil)
        split at h
        · cases pa with
          | gpr ra =>
            dsimp only at h
            cases hsc : AddrScale.ofShift? (cb.toNat % w.bits) with
            | none => rw [hsc] at h; exact hfb (.gpr ra) _ _ h
            | some sc =>
              rw [hsc] at h
              by_cases hne : (ra != rd && ra != Reg64.rsp) = true
              · simp only [hne, ↓reduceIte] at h; cases h
                exact noFoldI_cons (by cases w <;> rfl) noFoldI_nil
              · simp only [hne] at h; exact hfb (.gpr ra) _ _ h
          | vec v => exact hfb (.vec v) _ _ h
          | imm ca => exact hfb (.imm ca) _ _ h
        · exact hfb pa _ _ h

private theorem opBitcntIns_nofold {w : Width} {bk : BitcntKind}
    {pa : PArg Reg64 RegMm CondCode (.bits w.bits)} {rd : Reg64}
    {is : List Instr} {cl : FlagMask} (h : opBitcntIns w bk pa rd = some (is, cl)) :
    NoFoldI is := by
  cases pa <;> dsimp only [opBitcntIns] at h <;> try (cases h; done)
  · cases bk <;> cases w <;> dsimp only at h <;>
      repeat' (first | split at h | cases h)
    all_goals
      simp only [noFoldI_cons_iff, noFoldI_nil_iff, isFoldCandI_movI, isFoldCandI_movlI, and_true]
      repeat' (first | exact trivial | exact rfl | refine ⟨?_, ?_⟩)
  · cases h; exact noFoldI_cons (isFoldCandI_moviI _ _) noFoldI_nil

private theorem opDivIns_nofold {w : Width} {isSigned isRem : Bool}
    {pa pb : PArg Reg64 RegMm CondCode (.bits w.bits)} {rd : Reg64}
    {is : List Instr} {cl : FlagMask} (h : opDivIns w isSigned isRem pa pb rd = some (is, cl)) :
    NoFoldI is := by
  dsimp only [opDivIns] at h; split at h
  · cases h
  · have hext : ∀ (t : Reg64) (p : PArg Reg64 RegMm CondCode (.bits w.bits)) (ins0 : Instr),
        (PArg.casesOn (motive := fun t _ => (Val t → Option Instr) → Option Instr) p
          (fun r _ => some (Width.casesOn w
            (x64InsI .W32 (if isSigned then .movsx (.reg (d t)) (.reg (b8 r))
                           else .movzx (.reg (d t)) (.reg (b8 r))))
            (x64InsI .W32 (if isSigned then .movsx (.reg (d t)) (.reg (h16 r))
                           else .movzx (.reg (d t)) (.reg (h16 r))))
            (movlI t r) (movI t r)))
          (fun _ _ => none) (fun _ _ => none) (fun c kk => kk c)
          fun c =>
            some (moviI t (if isSigned then c.signExtend 64 else c.setWidth 64))) = some ins0 →
        isFoldCandI ins0 = false := by
      intro t p ins0 hd
      cases p <;> dsimp only at hd <;> try (cases hd; done)
      · cases hd; cases w <;> cases isSigned <;> rfl
      · cases hd; exact isFoldCandI_moviI _ _
    have hcore : NoFoldI (Width.casesOn w
        (if isSigned then [movlI .rdx .rax, x64InsI .W32 (.sar (.reg (d .rdx)) (.imm8 (.int64 31))),
           x64InsI .W32 (.idiv (.reg (d .r11)))]
         else [x64InsI .W32 (.xor (.reg (d .rdx)) (.reg (d .rdx))),
           x64InsI .W32 (.div (.reg (d .r11)))])
        (if isSigned then [movlI .rdx .rax, x64InsI .W32 (.sar (.reg (d .rdx)) (.imm8 (.int64 31))),
           x64InsI .W32 (.idiv (.reg (d .r11)))]
         else [x64InsI .W32 (.xor (.reg (d .rdx)) (.reg (d .rdx))),
           x64InsI .W32 (.div (.reg (d .r11)))])
        (if isSigned then [movlI .rdx .rax, x64InsI .W32 (.sar (.reg (d .rdx)) (.imm8 (.int64 31))),
           x64InsI .W32 (.idiv (.reg (d .r11)))]
         else [x64InsI .W32 (.xor (.reg (d .rdx)) (.reg (d .rdx))),
           x64InsI .W32 (.div (.reg (d .r11)))])
        (if isSigned then [movI .rdx .rax, x64InsI .W64 (.sar (.reg (q .rdx)) (.imm8 (.int64 63))),
           x64InsI .W64 (.idiv (.reg (q .r11)))]
         else [x64InsI .W32 (.xor (.reg (d .rdx)) (.reg (d .rdx))),
           x64InsI .W64 (.div (.reg (q .r11)))])) := by
      cases w <;> cases isSigned <;>
        first
        | exact noFoldI_cons rfl (noFoldI_cons rfl (noFoldI_cons rfl noFoldI_nil))
        | exact noFoldI_cons rfl (noFoldI_cons rfl noFoldI_nil)
    have hmv : ∀ dst src : Reg64,
        NoFoldI (if dst == src then [] else [if w == .W64 then movI dst src else movlI dst src]) :=
          by
      intro dst src; split
      · exact noFoldI_nil
      · exact noFoldI_cons (by cases w <;> rfl) noFoldI_nil
    dsimp only [bind, Option.bind] at h
    cases pa <;> cases pb <;> dsimp only at h <;> try (cases h; done)
    all_goals
      cases h
      split
      · simp only [noFoldI_append_iff, noFoldI_cons_iff, noFoldI_nil_iff, hcore,
          hmv, isFoldCandI_movI, isFoldCandI_moviI, and_true]
        repeat' (first
          | exact trivial | exact rfl | refine ⟨?_, ?_⟩
          | (cases w <;> cases isSigned <;> rfl))
      · split
        · simp only [noFoldI_append_iff, noFoldI_cons_iff, noFoldI_nil_iff, hcore,
            hmv, isFoldCandI_movI, isFoldCandI_moviI, and_true]
          repeat' (first
            | exact trivial | exact rfl | refine ⟨?_, ?_⟩
            | (cases w <;> cases isSigned <;> rfl))
        · simp only [noFoldI_append_iff, noFoldI_cons_iff, noFoldI_nil_iff, hcore,
            isFoldCandI_movI, isFoldCandI_moviI, and_true]
          repeat' (first | exact trivial | exact rfl | refine ⟨?_, ?_⟩ |
            (cases w <;> cases isSigned <;> rfl) | (cases w <;> rfl))

private theorem cmpRegImmIns_nofold (w : Width) (rx : Reg64) (cy : BitVec w.bits) :
    NoFoldI (cmpRegImmIns w rx cy) := by
  dsimp only [cmpRegImmIns]; split
  · exact noFoldI_cons (by cases w <;> rfl) noFoldI_nil
  · split
    · exact noFoldI_cons (by cases w <;> rfl) noFoldI_nil
    · exact noFoldI_cons (isFoldCandI_moviI _ _) (noFoldI_cons (by cases w <;> rfl) noFoldI_nil)

private theorem cmpDirectIns_nofold {w : Width} {pa pb : PArg Reg64 RegMm CondCode (.bits w.bits)}
    {is : List Instr} (h : cmpDirectIns w pa pb = some is) : NoFoldI is := by
  cases pa <;> cases pb <;> dsimp only [cmpDirectIns] at h <;> try (cases h; done)
  · cases h; exact noFoldI_cons (by cases w <;> rfl) noFoldI_nil
  · cases h; exact cmpRegImmIns_nofold _ _ _
  · cases h; exact noFoldI_cons (isFoldCandI_moviI _ _) (noFoldI_cons
    (by cases w <;> rfl) noFoldI_nil)
  · cases h
    exact noFoldI_cons (isFoldCandI_moviI _ _)
      (noFoldI_cons (isFoldCandI_moviI _ _) (noFoldI_cons (by cases w <;> rfl) noFoldI_nil))

private theorem opCmpIns_nofold {w : Width} {co : CmpOp}
    {pa pb : PArg Reg64 RegMm CondCode (.bits w.bits)} {pd : PDst Reg64 RegMm CondCode .bool}
    {is : List Instr} {cl : FlagMask} (h : opCmpIns w co pa pb pd = some (is, cl)) :
    NoFoldI is := by
  cases pd with
  | vec _ => cases h
  | flag cc =>
    have hfb : ∀ a b, (if cc == condOf co then cmpDirectIns w a b >>= fun c => some (c, maskAll)
        else if cc == condOf co.swap then cmpDirectIns w b a >>= fun c => some (c, maskAll)
        else none) = some (is, cl) → NoFoldI is := by
      intro a b hf; dsimp only [bind] at hf
      split at hf
      · rw [Option.bind_eq_some_iff] at hf; obtain ⟨c, hc, hf⟩ :=
        hf; cases hf; exact cmpDirectIns_nofold hc
      · split at hf
        · rw [Option.bind_eq_some_iff] at hf; obtain ⟨c, hc, hf⟩ :=
          hf; cases hf; exact cmpDirectIns_nofold hc
        · cases hf
    cases pa <;> cases pb <;> dsimp only [opCmpIns] at h <;> try (exact hfb _ _ h)
    · split at h
      · cases h; exact cmpRegImmIns_nofold _ _ _
      · split at h
        · cases h; exact noFoldI_cons (isFoldCandI_moviI _ _) (noFoldI_cons
          (by cases w <;> rfl) noFoldI_nil)
        · split at h <;> cases h
          exact noFoldI_cons (isFoldCandI_moviI _ _) (noFoldI_cons (by cases w <;> rfl) noFoldI_nil)
  | gpr rd =>
    have hfb : ∀ a b, (cmpDirectIns w a b >>= fun c => some (c ++ setccOnlyIns rd (condOf co),
      maskAll)) =
        some (is, cl) → NoFoldI is := by
      intro a b hf; dsimp only [bind] at hf
      rw [Option.bind_eq_some_iff] at hf; obtain ⟨c, hc, hf⟩ := hf; cases hf
      exact noFoldI_append (cmpDirectIns_nofold hc) (isFoldCandI_setccOnly _ _)
    cases pa <;> cases pb <;> dsimp only [opCmpIns] at h <;> try (exact hfb _ _ h)
    · split at h <;> cases h
      · exact noFoldI_append (cmpRegImmIns_nofold _ _ _) (isFoldCandI_setccOnly _ _)
      · exact noFoldI_append (noFoldI_cons (isFoldCandI_moviI _ _)
          (noFoldI_cons (by cases w <;> rfl) noFoldI_nil)) (isFoldCandI_setccOnly _ _)
    · cases h; exact noFoldI_cons (isFoldCandI_moviI _ _) noFoldI_nil

private theorem selectFlagMaskIns_nofold {w : Width} {cc : CondCode} {ca cb : BitVec w.bits}
    {rd : Reg64} {is : List Instr} {cl : FlagMask}
    (h : selectFlagMaskIns w cc ca cb rd = some (is, cl)) : NoFoldI is := by
  let cw : Width := if w == .W64 then .W64 else .W32
  have hem : ∀ cc0 orOne,
      (let orIns : List Instr :=
         if orOne then [x64InsI cw (.or (.reg (regW cw rd)) (immBitsOp cw 1#cw.bits))] else []
       let orIns8 : List Instr :=
         if orOne then [x64InsI .W8 (.or (.reg (b8 rd)) (immBitsOp .W8 1#8))] else []
       if cc0 == .c then
         some ([x64InsI cw (.sbb (.reg (regW cw rd)) (.reg (regW cw rd)))] ++ orIns, maskAll)
       else if w == .W8 then
         some ([x64InsI .W8 (.setcc cc0 (.reg (b8 rd))),
                x64InsI .W8 (.neg (.reg (b8 rd)))] ++ orIns8, maskAll)
       else if !orOne then
         some ([x64InsI .W8 (.setcc cc0 (.reg (b8 rd))),
                x64InsI .W32 (.movzx (.reg (d rd)) (.reg (b8 rd))),
                x64InsI cw (.neg (.reg (regW cw rd)))], maskAll)
       else none) = some (is, cl) → NoFoldI is := by
    intro cc0 orOne hm
    cases orOne <;> dsimp only [↓reduceIte, Bool.false_eq_true] at hm
    · by_cases hcc : (cc0 == CondCode.c) = true
      · simp only [hcc, ↓reduceIte] at hm; cases hm
        exact noFoldI_append (noFoldI_cons (by cases w <;> rfl) noFoldI_nil) noFoldI_nil
      · simp only [hcc] at hm
        by_cases hw8 : (w == Width.W8) = true
        · simp only [hw8, ↓reduceIte] at hm; cases hm
          exact noFoldI_append (noFoldI_cons rfl (noFoldI_cons rfl noFoldI_nil)) noFoldI_nil
        · simp only [hw8] at hm; cases hm
          exact noFoldI_cons rfl (noFoldI_cons rfl (noFoldI_cons (by cases w <;> rfl) noFoldI_nil))
    · by_cases hcc : (cc0 == CondCode.c) = true
      · simp only [hcc, ↓reduceIte] at hm; cases hm
        exact noFoldI_append (noFoldI_cons (by cases w <;> rfl) noFoldI_nil)
          (noFoldI_cons (by cases w <;> rfl) noFoldI_nil)
      · simp only [hcc] at hm
        by_cases hw8 : (w == Width.W8) = true
        · simp only [hw8, ↓reduceIte] at hm; cases hm
          exact noFoldI_append (noFoldI_cons rfl (noFoldI_cons rfl noFoldI_nil))
            (noFoldI_cons rfl noFoldI_nil)
        · simp only [hw8] at hm; cases hm
  dsimp only [selectFlagMaskIns] at h
  split at h
  · exact hem _ _ h
  · split at h
    · exact hem _ _ h
    · split at h
      · exact hem _ _ h
      · split at h
        · exact hem _ _ h
        · cases h

private theorem selectGprMaskIns_nofold {w : Width} {rc : Reg64} {ca cb : BitVec w.bits}
    {rd : Reg64} {is : List Instr} {cl : FlagMask}
    (h : selectGprMaskIns w rc ca cb rd = some (is, cl)) : NoFoldI is := by
  let cw : Width := if w == .W64 then .W64 else .W32
  let ew : Width := if w == .W8 then .W8 else cw
  have hprep : NoFoldI (if w == .W8 then (if rc == rd then [] else [movWI .W8 rd rc])
      else [x64InsI .W32 (.movzx (.reg (d rd)) (.reg (b8 rc)))]) := by
    cases w
    · change NoFoldI (if rc == rd then [] else [movWI .W8 rd rc])
      split
      · exact noFoldI_nil
      · exact noFoldI_cons rfl noFoldI_nil
    · exact noFoldI_cons rfl noFoldI_nil
    · exact noFoldI_cons rfl noFoldI_nil
    · exact noFoldI_cons rfl noFoldI_nil
  dsimp only [selectGprMaskIns] at h
  split at h
  · cases h; exact noFoldI_cons (isFoldCandI_moviI _ _) noFoldI_nil
  · split at h
    · cases h; exact noFoldI_cons rfl noFoldI_nil
    · split at h
      · cases h; exact noFoldI_cons rfl (noFoldI_cons rfl noFoldI_nil)
      · split at h
        · cases h; exact noFoldI_append hprep (noFoldI_cons (by cases w <;> rfl) noFoldI_nil)
        · split at h
          · cases h; exact noFoldI_append hprep (noFoldI_cons (by cases w <;> rfl) noFoldI_nil)
          · split at h
            · cases h; exact noFoldI_append hprep
                (noFoldI_cons (by cases w <;> rfl) (noFoldI_cons (by cases w <;> rfl) noFoldI_nil))
            · split at h <;> cases h
              exact noFoldI_append hprep
                (noFoldI_cons (by cases w <;> rfl) (noFoldI_cons (by cases w <;> rfl) noFoldI_nil))

private theorem selectFlagSeqIns_nofold {w : Width} {cc : CondCode}
    {pa pb : PArg Reg64 RegMm CondCode (.bits w.bits)} {rd : Reg64}
    {is : List Instr} {cl : FlagMask} (h : selectFlagSeqIns w cc pa pb rd = some (is, cl)) :
    NoFoldI is := by
  have hcm : ∀ (cc0 : CondCode) (d s : Reg64),
      isFoldCandI (x64InsI (if w == .W64 then .W64 else .W32)
        (.cmovcc cc0 (regW (if w == .W64 then .W64 else .W32) d)
          (.reg (regW (if w == .W64 then .W64 else .W32) s)))) = false := by
    intro cc0 d s; cases w <;> rfl
  cases pa <;> cases pb <;> dsimp only [selectFlagSeqIns] at h <;> try (cases h; done)
  · split at h
    · cases h; split
      · exact noFoldI_nil
      · exact noFoldI_cons (isFoldCandI_movWI _ _ _) noFoldI_nil
    · split at h
      · cases h; exact noFoldI_cons (hcm _ _ _) noFoldI_nil
      · split at h <;> cases h
        · exact noFoldI_cons (hcm _ _ _) noFoldI_nil
        · exact noFoldI_cons (isFoldCandI_movWI _ _ _) (noFoldI_cons (hcm _ _ _) noFoldI_nil)
  · split at h <;> cases h
    · exact noFoldI_cons (isFoldCandI_moviI _ _) (noFoldI_cons (hcm _ _ _) noFoldI_nil)
    · exact noFoldI_cons (isFoldCandI_moviI _ _) (noFoldI_cons (hcm _ _ _) noFoldI_nil)
  · split at h <;> cases h
    · exact noFoldI_cons (isFoldCandI_moviI _ _) (noFoldI_cons (hcm _ _ _) noFoldI_nil)
    · exact noFoldI_cons (isFoldCandI_moviI _ _) (noFoldI_cons (hcm _ _ _) noFoldI_nil)
  · split at h
    · cases h; exact noFoldI_cons (isFoldCandI_moviI _ _) noFoldI_nil
    · split at h
      · cases h; exact isFoldCandI_setccMove _ _
      · split at h
        · cases h; exact isFoldCandI_setccMove _ _
        · cases h1 : selectFlagMaskIns w cc _ _ rd with
          | some p => rw [h1] at h; cases h; exact selectFlagMaskIns_nofold h1
          | none =>
            rw [h1] at h; cases h
            exact noFoldI_cons (isFoldCandI_moviI _ _)
              (noFoldI_cons (isFoldCandI_moviI _ _) (noFoldI_cons (hcm _ _ _) noFoldI_nil))

private theorem opSelectIns_nofold {w : Width} {pc : PArg Reg64 RegMm CondCode .bool}
    {pa pb : PArg Reg64 RegMm CondCode (.bits w.bits)} {rd : Reg64}
    {is : List Instr} {cl : FlagMask} (h : opSelectIns w pc pa pb rd = some (is, cl)) :
    NoFoldI is := by
  cases pc <;> dsimp only [opSelectIns] at h <;> try (cases h; done)
  · rename_i rc
    have hfb : ((selectFlagSeqIns w .nz pa pb rd).map fun p =>
        (x64InsI .W8 (.test (.reg (b8 rc)) (.reg (b8 rc))) :: p.1, maskAll)) = some (is, cl) →
        NoFoldI is := by
      intro hf; rw [Option.map_eq_some_iff] at hf; obtain ⟨p, hp, hf⟩ := hf; cases hf
      exact noFoldI_cons rfl (selectFlagSeqIns_nofold hp)
    cases pa <;> cases pb <;> dsimp only at h <;> try (exact hfb h)
    cases h1 : selectGprMaskIns w rc _ _ rd with
    | some p => rw [h1] at h; cases h; exact selectGprMaskIns_nofold h1
    | none => rw [h1] at h; exact hfb h
  · exact selectFlagSeqIns_nofold h
  · exact opCopyBitsIns_nofold h

private theorem opOfBoolIns_nofold {pa : PArg Reg64 RegMm CondCode .bool} {rd : Reg64}
    {is : List Instr} {cl : FlagMask} (h : opOfBoolIns pa rd = some (is, cl)) : NoFoldI is := by
  cases pa <;> dsimp only [opOfBoolIns] at h <;> try (cases h; done)
  · cases h; exact noFoldI_cons rfl noFoldI_nil
  · cases h; exact isFoldCandI_setccMove _ _
  · cases h; exact noFoldI_cons (isFoldCandI_moviI _ _) noFoldI_nil

private theorem opZextIns_nofold {m n : Nat} {pa : PArg Reg64 RegMm CondCode (.bits m)}
    {rd : Reg64} {is : List Instr} {cl : FlagMask} (h : opZextIns m n pa rd = some (is, cl)) :
    NoFoldI is := by
  dsimp only [opZextIns] at h; split at h
  · cases h
  · cases pa <;> dsimp only at h <;> try (cases h; done)
    · split at h <;> cases h <;> first
        | exact noFoldI_cons rfl noFoldI_nil
        | exact noFoldI_cons (isFoldCandI_movlI _ _) noFoldI_nil
    · cases h; exact noFoldI_cons (isFoldCandI_moviI _ _) noFoldI_nil

private theorem opSextIns_nofold {m n : Nat} {pa : PArg Reg64 RegMm CondCode (.bits m)}
    {rd : Reg64} {is : List Instr} {cl : FlagMask} (h : opSextIns m n pa rd = some (is, cl)) :
    NoFoldI is := by
  dsimp only [opSextIns] at h; split at h
  · cases h
  · cases pa <;> dsimp only at h <;> try (cases h; done)
    · split at h <;> cases h <;> exact noFoldI_cons rfl noFoldI_nil
    · cases h; exact noFoldI_cons (isFoldCandI_moviI _ _) noFoldI_nil

private theorem opTruncIns_nofold {m n : Nat} {pa : PArg Reg64 RegMm CondCode (.bits m)}
    {rd : Reg64} {is : List Instr} {cl : FlagMask} (h : opTruncIns m n pa rd = some (is, cl)) :
    NoFoldI is := by
  have hres : ∀ w, (PArg.casesOn (motive := fun t _ => (Val t → Option (List Instr × FlagMask)) →
      Option (List Instr × FlagMask)) pa
      (fun r _ => if r == rd then some ([], maskNone) else some ([movWI w rd r], maskNone))
      (fun _ _ => none) (fun _ _ => none) (fun c kk => kk c)
      fun c => some ([moviI rd ((c.setWidth n).setWidth 64)], maskNone)) = some (is, cl) →
      NoFoldI is := by
    intro w hr; cases pa <;> dsimp only at hr <;> try (cases hr; done)
    · split at hr <;> cases hr
      · exact noFoldI_nil
      · exact noFoldI_cons (isFoldCandI_movWI _ _ _) noFoldI_nil
    · cases hr; exact noFoldI_cons (isFoldCandI_moviI _ _) noFoldI_nil
  dsimp only [opTruncIns] at h; split at h
  · cases h
  · split at h
    · exact hres .W8 h
    · exact hres .W16 h
    · exact hres .W32 h
    · cases h

private theorem opBswapIns_nofold {n : Nat} {pa : PArg Reg64 RegMm CondCode (.bits n)}
    {rd : Reg64} {is : List Instr} {cl : FlagMask} (h : opBswapIns n pa rd = some (is, cl)) :
    NoFoldI is := by
  dsimp only [opBswapIns] at h
  split at h <;> cases h
  · exact noFoldI_cons (isFoldCandI_moviI _ _) noFoldI_nil
  · refine noFoldI_append ?_ (noFoldI_cons rfl noFoldI_nil)
    split
    · exact noFoldI_nil
    · exact noFoldI_cons rfl noFoldI_nil
  · exact noFoldI_cons (isFoldCandI_moviI _ _) noFoldI_nil
  · refine noFoldI_append ?_ (noFoldI_cons rfl noFoldI_nil)
    split
    · exact noFoldI_nil
    · exact noFoldI_cons (isFoldCandI_movlI _ _) noFoldI_nil
  · exact noFoldI_cons (isFoldCandI_moviI _ _) noFoldI_nil
  · refine noFoldI_append ?_ (noFoldI_cons rfl noFoldI_nil)
    split
    · exact noFoldI_nil
    · exact noFoldI_cons (isFoldCandI_movI _ _) noFoldI_nil

private theorem carryCoreIns_nofold {w : Width} {isComm : Bool}
    {mkReg : Reg64 → Reg64 → Instr} {mkImm : Reg64 → BitVec w.bits → Instr} {supportsImm : Bool}
    (hr : ∀ d s, isFoldCandI (mkReg d s) = false) (hi : ∀ d c, isFoldCandI (mkImm d c) = false)
    {pa pb : PArg Reg64 RegMm CondCode (.bits w.bits)} {rd : Reg64} {is : List Instr}
    (h : carryCoreIns w isComm mkReg mkImm supportsImm pa pb rd = some is) : NoFoldI is := by
  have hri : ∀ ra cb, NoFoldI (let pre := if ra == rd then [] else [movWI w rd ra]
      if supportsImm && (w != .W64 || fitsImm32 (cb.setWidth 64)) then pre ++ [mkImm rd cb]
      else [moviI .r10 (cb.setWidth 64)] ++ pre ++ [mkReg rd .r10]) := by
    intro ra cb
    have hpre : NoFoldI (if ra == rd then [] else [movWI w rd ra]) := by
      split
      · exact noFoldI_nil
      · exact noFoldI_cons (isFoldCandI_movWI _ _ _) noFoldI_nil
    by_cases hc : (supportsImm && (w != Width.W64 || fitsImm32 (cb.setWidth 64))) = true
    · simp only [hc, ↓reduceIte]
      exact noFoldI_append hpre (noFoldI_cons (hi _ _) noFoldI_nil)
    · simp only [hc]
      exact noFoldI_append (noFoldI_append (noFoldI_cons (isFoldCandI_moviI _ _) noFoldI_nil) hpre)
        (noFoldI_cons (hr _ _) noFoldI_nil)
  cases pa <;> cases pb <;> dsimp only [carryCoreIns] at h <;> try (cases h; done)
  · split at h
    · cases h; exact noFoldI_cons (hr _ _) noFoldI_nil
    · split at h
      · cases h; exact noFoldI_cons (hr _ _) noFoldI_nil
      · split at h <;> cases h
        · exact noFoldI_cons (isFoldCandI_movWI _ _ _) (noFoldI_cons (hr _ _) noFoldI_nil)
        · exact noFoldI_cons (isFoldCandI_movWI _ _ _)
            (noFoldI_cons (hr _ _) (noFoldI_cons (isFoldCandI_movWI _ _ _) noFoldI_nil))
  · cases h; exact hri _ _
  · split at h <;> cases h
    · exact hri _ _
    · exact noFoldI_cons (isFoldCandI_moviI _ _)
        (noFoldI_cons (hr _ _) (noFoldI_cons (isFoldCandI_movWI _ _ _) noFoldI_nil))
  · cases h; exact noFoldI_cons (isFoldCandI_moviI _ _) (hri _ _)

private theorem mapAdcSbbI_nofold (isSbb : Bool) (i : Instr) (h : isFoldCandI i = false) :
    isFoldCandI (mapAdcSbbI isSbb i) = false := by
  cases i with
  | avx _ _ _ => rfl
  | regular aw w op =>
    cases op with
    | adc _ _ => dsimp only [mapAdcSbbI]; cases isSbb <;> cases aw <;> cases w <;> rfl
    | sbb _ _ => dsimp only [mapAdcSbbI]; cases isSbb <;> cases aw <;> cases w <;> rfl
    | _ => exact h

private theorem if_eq_some_elim {α : Type _} {c : Bool} {a b : Option α} {x : α}
    (h : (if c = true then a else b) = some x) : a = some x ∨ b = some x := by
  cases c
  · exact Or.inr h
  · exact Or.inl h

private theorem bind_tail_nofold {pre core : List Instr} {dc : PDst Reg64 RegMm CondCode .bool}
    {flagCc : CondCode} {fm : FlagMask} {is : List Instr} {cl : FlagMask}
    (hpre : NoFoldI pre) (hcore : NoFoldI core)
    (h : ((match dc with
      | .flag cc => if cc == flagCc then some [] else none
      | .gpr rc => some (setccMoveIns rc flagCc)
      | .vec _ => none).bind fun tail => some (pre ++ core ++ tail, fm)) = some (is, cl)) :
    NoFoldI is := by
  rw [Option.bind_eq_some_iff] at h; obtain ⟨tail, htail, h⟩ := h
  have his := (Prod.mk.inj (Option.some.inj h)).1
  have ht : NoFoldI tail := by
    cases dc with
    | vec _ => cases htail
    | gpr rc => cases htail; exact isFoldCandI_setccMove _ _
    | flag cc =>
      dsimp only at htail; split at htail
      · cases htail; exact noFoldI_nil
      · cases htail
  rw [← his]; exact noFoldI_append (noFoldI_append hpre hcore) ht

private theorem addcFallback_nofold {w : Width}
    {pa pb : PArg Reg64 RegMm CondCode (.bits w.bits)}
    {pc : PArg Reg64 RegMm CondCode .bool} {rd : Reg64}
    {dc : PDst Reg64 RegMm CondCode .bool} {is : List Instr} {cl : FlagMask}
    (h0 : (let coutSeq (flagCc : CondCode) : Option (List Instr) :=
        match dc with
        | .flag cc => if cc == flagCc then some [] else none
        | .gpr rc  => some (setccMoveIns rc flagCc)
        | .vec _   => none
      do
        let setupCf ← match pc with
          | .flag .c   => some []
          | .flag cc   =>
            some [x64InsI .W8 (.setcc cc (.reg (b8 .r10))), x64InsI .W8 (.neg (.reg (b8 .r10)))]
          | .gpr rc    =>
            some [x64InsI .W8 (.mov (.reg (b8 .r10)) (.reg (b8 rc))),
                  x64InsI .W8 (.neg (.reg (b8 .r10)))]
          | .imm false => some []
          | .imm true  => some [moviI .r10 1, x64InsI .W8 (.neg (.reg (b8 .r10)))]
          | .vec _     => none
        let core ← carryCoreIns w true
          (fun dst src => x64InsI w (.adc (.reg (regW w dst)) (.reg (regW w src))))
          (fun dst imm => x64InsI w (.adc (.reg (regW w dst)) (immBitsOp w imm))) true pa pb rd
        let core' := match pc with | .imm false => core.map adcToAddI | _ => core
        let tail ← coutSeq .c
        some (setupCf ++ core' ++ tail, maskAll)) = some (is, cl)) : NoFoldI is := by
  have hstep : ∀ {setup : List Instr}, NoFoldI setup →
      (carryCoreIns w true
        (fun dst src => x64InsI w (.adc (.reg (regW w dst)) (.reg (regW w src))))
        (fun dst imm => x64InsI w (.adc (.reg (regW w dst)) (immBitsOp w imm))) true pa pb rd).bind
        (fun core =>
          let core' := match pc with | .imm false => core.map adcToAddI | _ => core
          (match dc with
            | .flag cc => if cc == CondCode.c then some [] else none
            | .gpr rc => some (setccMoveIns rc .c)
            | .vec _ => none).bind fun tail => some (setup ++ core' ++ tail, maskAll)) =
        some (is, cl) → NoFoldI is := by
    intro setup hs hb
    rw [Option.bind_eq_some_iff] at hb; obtain ⟨core, hcore, hb⟩ := hb
    have hc : NoFoldI core := carryCoreIns_nofold (fun _ _ => by cases w <;> rfl)
      (fun _ _ => by cases w <;> rfl) hcore
    refine bind_tail_nofold hs ?_ hb
    cases pc <;> try exact hc
    rename_i b; cases b
    · intro i hi; obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hi
      exact mapAdcSbbI_nofold false x (hc x hx)
    · exact hc
  cases pc with
  | vec _ => cases h0
  | gpr rc =>
    dsimp only [bind, Option.bind] at h0
    exact hstep (noFoldI_cons rfl (noFoldI_cons rfl noFoldI_nil)) h0
  | imm b =>
    cases b <;> dsimp only [bind, Option.bind] at h0
    · exact hstep noFoldI_nil h0
    · exact hstep (noFoldI_cons (isFoldCandI_moviI _ _) (noFoldI_cons rfl noFoldI_nil)) h0
  | flag cc =>
    cases cc <;> dsimp only [bind, Option.bind] at h0 <;> first
      | exact hstep noFoldI_nil h0
      | exact hstep (noFoldI_cons rfl (noFoldI_cons rfl noFoldI_nil)) h0

private theorem addcAdxBody_nofold {w : Width}
    {pa pb : PArg Reg64 RegMm CondCode (.bits w.bits)} {rd : Reg64}
    {dc : PDst Reg64 RegMm CondCode .bool} {flagCc : CondCode} {fm : FlagMask}
    {mkReg : Reg64 → Reg64 → Instr} {mkImm : Reg64 → BitVec w.bits → Instr}
    (hreg : ∀ d s, isFoldCandI (mkReg d s) = false)
    (himm : ∀ d c, isFoldCandI (mkImm d c) = false)
    {is : List Instr} {cl : FlagMask}
    (hm : (let coutSeq (fc : CondCode) : Option (List Instr) :=
        match dc with
        | .flag cc => if cc == fc then some [] else none
        | .gpr rc  => some (setccMoveIns rc fc)
        | .vec _   => none
      do
        let core ← carryCoreIns w true mkReg mkImm false pa pb rd
        let tail ← coutSeq flagCc
        some (core ++ tail, fm)) = some (is, cl)) : NoFoldI is := by
  dsimp only [bind] at hm
  rw [Option.bind_eq_some_iff] at hm; obtain ⟨core, hcore, hm⟩ := hm
  rw [Option.bind_eq_some_iff] at hm; obtain ⟨tail, htail, hm⟩ := hm
  have his := (Prod.mk.inj (Option.some.inj hm)).1
  have hc := carryCoreIns_nofold hreg himm hcore
  have ht : NoFoldI tail := by
    cases dc with
    | vec _ => cases htail
    | gpr rc => cases htail; exact isFoldCandI_setccMove _ _
    | flag cc =>
      dsimp only at htail; split at htail
      · cases htail; exact noFoldI_nil
      · cases htail
  rw [← his]; exact noFoldI_append hc ht

private theorem opAddcIns_nofold {w : Width} {pa pb : PArg Reg64 RegMm CondCode (.bits w.bits)}
    {pc : PArg Reg64 RegMm CondCode .bool} {dsum : PDst Reg64 RegMm CondCode (.bits w.bits)}
    {dc : PDst Reg64 RegMm CondCode .bool} {vh : VariantHint} {is : List Instr} {cl : FlagMask}
    (h : opAddcIns w pa pb pc dsum dc vh = some (is, cl)) : NoFoldI is := by
  cases dsum with
  | vec _ => cases h
  | gpr rd =>
    dsimp only [opAddcIns] at h
    rcases if_eq_some_elim h with h | h
    · cases h
    · cases vh with
      | adcx =>
        cases pc with
        | gpr r =>
          exact addcFallback_nofold (w := w) (pa := pa) (pb := pb) (pc := .gpr r) (rd := rd)
            (dc := dc) h
        | imm b =>
          exact addcFallback_nofold (w := w) (pa := pa) (pb := pb) (pc := .imm b) (rd := rd)
            (dc := dc) h
        | vec v =>
          exact addcFallback_nofold (w := w) (pa := pa) (pb := pb) (pc := .vec v) (rd := rd)
            (dc := dc) h
        | flag cc =>
          cases cc with
          | c =>
            exact addcAdxBody_nofold (fun _ _ => by cases w <;> rfl)
              (fun _ _ => by cases w <;> rfl) h
          | _ =>
            dsimp only [bind] at h; rw [Option.bind_eq_some_iff] at h; obtain ⟨_, hs, h⟩ := h
            cases hs; rw [Option.bind_eq_some_iff] at h; obtain ⟨core, hcore, h⟩ := h
            exact bind_tail_nofold (noFoldI_cons rfl (noFoldI_cons rfl noFoldI_nil))
              (carryCoreIns_nofold (fun _ _ => by cases w <;> rfl)
                (fun _ _ => by cases w <;> rfl) hcore) h
      | adox =>
        cases pc with
        | gpr r =>
          exact addcFallback_nofold (w := w) (pa := pa) (pb := pb) (pc := .gpr r) (rd := rd)
            (dc := dc) h
        | imm b =>
          exact addcFallback_nofold (w := w) (pa := pa) (pb := pb) (pc := .imm b) (rd := rd)
            (dc := dc) h
        | vec v =>
          exact addcFallback_nofold (w := w) (pa := pa) (pb := pb) (pc := .vec v) (rd := rd)
            (dc := dc) h
        | flag cc =>
          cases cc with
          | o =>
            exact addcAdxBody_nofold (fun _ _ => by cases w <;> rfl)
              (fun _ _ => by cases w <;> rfl) h
          | c =>
            dsimp only [bind] at h; rw [Option.bind_eq_some_iff] at h; obtain ⟨_, hs, h⟩ := h
            cases hs; rw [Option.bind_eq_some_iff] at h; obtain ⟨core, hcore, h⟩ := h
            exact bind_tail_nofold noFoldI_nil
              (carryCoreIns_nofold (fun _ _ => by cases w <;> rfl)
                (fun _ _ => by cases w <;> rfl) hcore) h
          | _ =>
            dsimp only [bind] at h; rw [Option.bind_eq_some_iff] at h; obtain ⟨_, hs, h⟩ := h
            cases hs; rw [Option.bind_eq_some_iff] at h; obtain ⟨core, hcore, h⟩ := h
            exact bind_tail_nofold (noFoldI_cons rfl (noFoldI_cons rfl noFoldI_nil))
              (carryCoreIns_nofold (fun _ _ => by cases w <;> rfl)
                (fun _ _ => by cases w <;> rfl) hcore) h
      | _ =>
        exact addcFallback_nofold (w := w) (pa := pa) (pb := pb) (pc := pc) (rd := rd)
          (dc := dc) h

private theorem subbBody_nofold {w : Width}
    {pa pb : PArg Reg64 RegMm CondCode (.bits w.bits)}
    {pc : PArg Reg64 RegMm CondCode .bool} {rd : Reg64}
    {db : PDst Reg64 RegMm CondCode .bool} {is : List Instr} {cl : FlagMask}
    (h0 : (do
      let setupCf ← match pc with
        | .flag .c   => some []
        | .flag cc   =>
          some [x64InsI .W8 (.setcc cc (.reg (b8 .r10))), x64InsI .W8 (.neg (.reg (b8 .r10)))]
        | .gpr rc    =>
          some [x64InsI .W8 (.mov (.reg (b8 .r10)) (.reg (b8 rc))),
                x64InsI .W8 (.neg (.reg (b8 .r10)))]
        | .imm false => some []
        | .imm true  => some [moviI .r10 1, x64InsI .W8 (.neg (.reg (b8 .r10)))]
        | .vec _     => none
      let core ← carryCoreIns w false
        (fun dst src => x64InsI w (.sbb (.reg (regW w dst)) (.reg (regW w src))))
        (fun dst imm => x64InsI w (.sbb (.reg (regW w dst)) (immBitsOp w imm))) true pa pb rd
      let core' := match pc with | .imm false => core.map sbbToSubI | _ => core
      let tail ← match db with
        | .flag .c => some []
        | .flag _  => none
        | .gpr rb  => some (setccMoveIns rb .c)
        | .vec _   => none
      some (setupCf ++ core' ++ tail, maskAll)) = some (is, cl)) : NoFoldI is := by
  have hstep : ∀ {setup : List Instr}, NoFoldI setup →
      (do
        let core ← carryCoreIns w false
          (fun dst src => x64InsI w (.sbb (.reg (regW w dst)) (.reg (regW w src))))
          (fun dst imm => x64InsI w (.sbb (.reg (regW w dst)) (immBitsOp w imm))) true pa pb rd
        let core' := match pc with | .imm false => core.map sbbToSubI | _ => core
        let tail ← match db with
          | .flag .c => some []
          | .flag _  => none
          | .gpr rb  => some (setccMoveIns rb .c)
          | .vec _   => none
        some (setup ++ core' ++ tail, maskAll)) = some (is, cl) → NoFoldI is := by
    intro setup hs hb
    dsimp only [bind] at hb
    rw [Option.bind_eq_some_iff] at hb; obtain ⟨core, hcore, hb⟩ := hb
    have hc : NoFoldI core := carryCoreIns_nofold (fun _ _ => by cases w <;> rfl)
      (fun _ _ => by cases w <;> rfl) hcore
    cases db with
    | vec _ => cases hb
    | gpr rb =>
      dsimp only [Option.bind] at hb
      have his := (Prod.mk.inj (Option.some.inj hb)).1
      rw [← his]; refine noFoldI_append (noFoldI_append hs ?_) (isFoldCandI_setccMove _ _)
      cases pc <;> try exact hc
      rename_i b; cases b
      · intro i hi; obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hi
        exact mapAdcSbbI_nofold true x (hc x hx)
      · exact hc
    | flag cc =>
      cases cc <;> try (cases hb; done)
      dsimp only [Option.bind] at hb
      have his := (Prod.mk.inj (Option.some.inj hb)).1
      rw [← his]; refine noFoldI_append (noFoldI_append hs ?_) noFoldI_nil
      cases pc <;> try exact hc
      rename_i b; cases b
      · intro i hi; obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hi
        exact mapAdcSbbI_nofold true x (hc x hx)
      · exact hc
  cases pc with
  | vec _ => cases h0
  | gpr rc =>
    dsimp only [bind, Option.bind] at h0
    exact hstep (noFoldI_cons rfl (noFoldI_cons rfl noFoldI_nil)) h0
  | imm b =>
    cases b <;> dsimp only [bind, Option.bind] at h0
    · exact hstep noFoldI_nil h0
    · exact hstep (noFoldI_cons (isFoldCandI_moviI _ _) (noFoldI_cons rfl noFoldI_nil)) h0
  | flag cc =>
    cases cc <;> dsimp only [bind, Option.bind] at h0 <;> first
      | exact hstep noFoldI_nil h0
      | exact hstep (noFoldI_cons rfl (noFoldI_cons rfl noFoldI_nil)) h0

private theorem opSubbIns_nofold {w : Width} {pa pb : PArg Reg64 RegMm CondCode (.bits w.bits)}
    {pc : PArg Reg64 RegMm CondCode .bool} {ddiff : PDst Reg64 RegMm CondCode (.bits w.bits)}
    {db : PDst Reg64 RegMm CondCode .bool} {is : List Instr} {cl : FlagMask}
    (h : opSubbIns w pa pb pc ddiff db = some (is, cl)) : NoFoldI is := by
  cases ddiff with
  | vec _ => cases h
  | gpr rd =>
    dsimp only [opSubbIns] at h
    rcases if_eq_some_elim h with h | h
    · cases h
    · exact subbBody_nofold (w := w) (pa := pa) (pb := pb) (pc := pc) (rd := rd) (db := db) h

private theorem opMulwFastIns_pure {w : Width} {pa pb : PArg Reg64 RegMm CondCode (.bits w.bits)}
    {rlo rhi : Reg64} {is : List Instr} {cl : FlagMask}
    (h : opMulwFastIns w pa pb rlo rhi = some (is, cl)) : PureI is := by
  have hsave : (if rlo == .rdx || rhi == .rdx then [] else [movI .r10 .rdx]).length ≤ 1 ∧
      ∀ i ∈ (if rlo == .rdx || rhi == .rdx then [] else [movI .r10 .rdx]), x64InstrPure i = true :=
        by
    split
    · exact ⟨by simp, fun _ hm => (List.not_mem_nil hm).elim⟩
    · exact ⟨by simp, fun i hm => by simp only [List.mem_singleton] at hm; subst hm; rfl⟩
  have hrest : (if rlo == .rdx || rhi == .rdx then [] else [movI .rdx .r10]).length ≤ 1 ∧
      ∀ i ∈ (if rlo == .rdx || rhi == .rdx then [] else [movI .rdx .r10]), x64InstrPure i = true :=
        by
    split
    · exact ⟨by simp, fun _ hm => (List.not_mem_nil hm).elim⟩
    · exact ⟨by simp, fun i hm => by simp only [List.mem_singleton] at hm; subst hm; rfl⟩
  cases pa <;> cases pb <;> dsimp only [opMulwFastIns] at h <;> try (cases h; done)
  · split at h
    · cases h
      refine ⟨by simp, fun i hm => ?_⟩
      simp only [List.mem_singleton] at hm; subst hm; exact x64InstrPure_mulx _ _ _ _
    · split at h
      · cases h
        refine ⟨by simp, fun i hm => ?_⟩
        simp only [List.mem_singleton] at hm; subst hm; exact x64InstrPure_mulx _ _ _ _
      · cases h
        refine ⟨by simp only [List.length_append, List.length_cons, List.length_nil]; omega,
          fun i hm => ?_⟩
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with (h1 | rfl | rfl) | h2
        · exact hsave.2 i h1
        · exact x64InstrPure_movWI _ _ _
        · exact x64InstrPure_mulx _ _ _ _
        · exact hrest.2 i h2
  · split at h <;> cases h
    · refine ⟨by simp, fun i hm => ?_⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl
      · exact x64InstrPure_moviI _ _
      · exact x64InstrPure_mulx _ _ _ _
    · refine ⟨by simp only [List.length_append, List.length_cons, List.length_nil]; omega,
      fun i hm => ?_⟩
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with (h1 | rfl | rfl) | h2
      · exact hsave.2 i h1
      · exact x64InstrPure_moviI _ _
      · exact x64InstrPure_mulx _ _ _ _
      · exact hrest.2 i h2
  · split at h <;> cases h
    · refine ⟨by simp, fun i hm => ?_⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl
      · exact x64InstrPure_moviI _ _
      · exact x64InstrPure_mulx _ _ _ _
    · refine ⟨by simp only [List.length_append, List.length_cons, List.length_nil]; omega,
      fun i hm => ?_⟩
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with (h1 | rfl | rfl) | h2
      · exact hsave.2 i h1
      · exact x64InstrPure_moviI _ _
      · exact x64InstrPure_mulx _ _ _ _
      · exact hrest.2 i h2
  · cases h
    refine ⟨by simp, fun i hm => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl <;> exact x64InstrPure_moviI _ _

private theorem opMulwIns_ok {w : Width} {isSigned : Bool}
    {pa pb : PArg Reg64 RegMm CondCode (.bits w.bits)}
    {dlo dhi : PDst Reg64 RegMm CondCode (.bits w.bits)} {vh : VariantHint}
    {is : List Instr} {cl : FlagMask} (h : opMulwIns w isSigned pa pb dlo dhi vh = some (is, cl)) :
    FoldOkI is := by
  cases dlo <;> cases dhi <;> dsimp only [opMulwIns] at h <;> try (cases h; done)
  split at h
  · cases h
  · split at h
    · exact Or.inr (opMulwFastIns_pure h)
    · left
      dsimp only [bind] at h
      rw [Option.bind_eq_some_iff] at h; obtain ⟨da, hda, h⟩ := h
      rw [Option.bind_eq_some_iff] at h; obtain ⟨db, hdb, h⟩ := h; cases h
      have hda' := isFoldCandI_argToBitsI hda
      have hdb' := isFoldCandI_argToBitsI hdb
      have hmul : isFoldCandI (x64InsI w (if isSigned = true then .imul1 (.reg (regW w .r11))
          else .mul (.reg (regW w .r11)))) = false := by cases isSigned <;> cases w <;> rfl
      split
      · simp only [noFoldI_cons_iff, noFoldI_nil_iff, hda', hdb', hmul, isFoldCandI_movI, and_true]
      · split
        · simp only [noFoldI_cons_iff, noFoldI_nil_iff, hda', hdb', hmul, isFoldCandI_movI,
          and_true]
        · split
          · simp only [noFoldI_cons_iff, noFoldI_nil_iff, hda', hdb', hmul, isFoldCandI_movI,
            and_true]
          · split
            · simp only [noFoldI_cons_iff, noFoldI_nil_iff, hda', hdb', hmul, isFoldCandI_movI,
              and_true]
            · split
              · simp only [noFoldI_cons_iff, noFoldI_nil_iff, hda', hdb', hmul, isFoldCandI_movI,
                and_true]
              · split
                · simp only [noFoldI_cons_iff, noFoldI_nil_iff, hda', hdb', hmul, isFoldCandI_movI,
                  and_true]
                · simp only [noFoldI_cons_iff, noFoldI_nil_iff, hda', hdb', hmul, isFoldCandI_movI,
                  and_true]

private theorem funnelImmSeq_nofold {w : Width} {isRight : Bool}
    {dstArg srcArg : PArg Reg64 RegMm CondCode (.bits w.bits)} {dDst dSrc : Instr}
    (hd : isFoldCandI dDst = false) (hs : isFoldCandI dSrc = false)
    {cnt : ShiftCountExpr} {rd : Reg64} :
    NoFoldI (funnelImmSeq w isRight dstArg srcArg dDst dSrc cnt rd) := by
  have hsh : ∀ d s, isFoldCandI (x64InsI w (if isRight then .shrd (.reg (regW w d)) (regW w s) cnt
      else .shld (.reg (regW w d)) (regW w s) cnt)) = false := by
    intro d s; cases isRight <;> cases w <;> rfl
  have hfb : NoFoldI [dDst, dSrc,
    x64InsI w (if isRight then .shrd (.reg (regW w .r11)) (regW w .r10) cnt
      else .shld (.reg (regW w .r11)) (regW w .r10) cnt), movWI w rd .r11] :=
    noFoldI_cons hd (noFoldI_cons hs (noFoldI_cons (hsh _ _) (noFoldI_cons
      (isFoldCandI_movWI _ _ _) noFoldI_nil)))
  cases dstArg <;> cases srcArg <;> dsimp only [funnelImmSeq]
  all_goals try exact hfb
  · split
    · exact noFoldI_cons (hsh _ _) noFoldI_nil
    · split
      · exact noFoldI_cons (isFoldCandI_movWI _ _ _) (noFoldI_cons (hsh _ _) noFoldI_nil)
      · exact noFoldI_cons (isFoldCandI_movWI _ _ _)
          (noFoldI_cons (hsh _ _) (noFoldI_cons (isFoldCandI_movWI _ _ _) noFoldI_nil))
  · refine noFoldI_append ?_ (noFoldI_cons (isFoldCandI_moviI _ _) (noFoldI_cons
    (hsh _ _) noFoldI_nil))
    split
    · exact noFoldI_nil
    · exact noFoldI_cons (isFoldCandI_movWI _ _ _) noFoldI_nil
  · split
    · exact noFoldI_cons (isFoldCandI_moviI _ _) (noFoldI_cons (hsh _ _) noFoldI_nil)
    · exact noFoldI_cons (isFoldCandI_moviI _ _)
        (noFoldI_cons (hsh _ _) (noFoldI_cons (isFoldCandI_movWI _ _ _) noFoldI_nil))

private theorem opFunnelIns_nofold {w : Width} {isRight : Bool}
    {pa pb pc : PArg Reg64 RegMm CondCode (.bits w.bits)} {rd : Reg64}
    {is : List Instr} {cl : FlagMask} (h : opFunnelIns w isRight pa pb pc rd = some (is, cl)) :
    NoFoldI is := by
  have hsh : ∀ cnt, isFoldCandI (x64InsI w (if isRight then .shrd (.reg (regW w .r11))
    (regW w .r10) cnt
      else .shld (.reg (regW w .r11)) (regW w .r10) cnt)) = false := by
    intro cnt; cases isRight <;> cases w <;> rfl
  cases pc <;> dsimp only [opFunnelIns] at h <;> try (cases h; done)
  · dsimp only [bind] at h
    rw [Option.bind_eq_some_iff] at h; obtain ⟨dDst, hd, h⟩ := h
    rw [Option.bind_eq_some_iff] at h; obtain ⟨dSrc, hs, h⟩ := h
    have hd' := isFoldCandI_argToBitsI hd
    have hs' := isFoldCandI_argToBitsI hs
    split at h
    · cases h
      refine noFoldI_append (noFoldI_append (noFoldI_cons hd' (noFoldI_cons hs' noFoldI_nil)) ?_)
        (noFoldI_cons (hsh _) (noFoldI_cons (isFoldCandI_movWI _ _ _) noFoldI_nil))
      split
      · exact noFoldI_nil
      · exact noFoldI_cons rfl noFoldI_nil
    · split at h
      · cases h
        exact noFoldI_cons hd' (noFoldI_cons hs' (noFoldI_cons rfl (noFoldI_cons rfl
          (noFoldI_cons rfl (noFoldI_cons (hsh _) (noFoldI_cons rfl
            (noFoldI_cons (isFoldCandI_movWI _ _ _) noFoldI_nil)))))))
      · cases h
        refine noFoldI_append (noFoldI_append (noFoldI_cons hd' (noFoldI_cons hs'
          (noFoldI_cons rfl noFoldI_nil))) ?_)
          (noFoldI_cons (hsh _) (noFoldI_cons rfl (noFoldI_cons
            (isFoldCandI_movWI _ _ _) noFoldI_nil)))
        split
        · exact noFoldI_nil
        · exact noFoldI_cons rfl noFoldI_nil
  · split at h
    · exact opCopyBitsIns_nofold h
    · dsimp only [bind] at h
      rw [Option.bind_eq_some_iff] at h; obtain ⟨dDst, hd, h⟩ := h
      rw [Option.bind_eq_some_iff] at h; obtain ⟨dSrc, hs, h⟩ := h; cases h
      exact funnelImmSeq_nofold (isFoldCandI_argToBitsI hd) (isFoldCandI_argToBitsI hs)

public theorem x64OpIns_ok {sig rs : List Ty} {code : OpCode sig rs}
    {pas : Tup (PArg Reg64 RegMm CondCode) sig} {dsts : Tup (PDst Reg64 RegMm CondCode) rs}
    {vh : VariantHint} {is : List Instr} {cl : FlagMask}
    (h : x64OpIns code pas dsts vh = some (is, cl)) : FoldOkI is := by
  cases code <;> dsimp only [x64OpIns] at h <;> try (cases h; done)
  case copy t | declassify t =>
    cases t <;> try (cases h; done)
    · exact Or.inl (opCopyBoolIns_nofold h)
    · rcases dsts with ⟨pd, ⟨⟩⟩; cases pd <;> try (cases h; done)
      exact Or.inl (withWidth_elim_local h fun _ _ hw => opCopyBitsIns_nofold hw)
  case add t | sub t | mul t =>
    cases t <;> try (cases h; done)
    rcases dsts with ⟨pd, ⟨⟩⟩; cases pd <;> try (cases h; done)
    exact Or.inl (withWidth_elim_local h fun _ _ hw => opBinIns_nofold hw)
  case neg t =>
    cases t <;> try (cases h; done)
    rcases dsts with ⟨pd, ⟨⟩⟩; cases pd <;> try (cases h; done)
    exact Or.inl (withWidth_elim_local h fun _ _ hw => opNegIns_nofold hw)
  case and t | or t | xor t =>
    cases t <;> try (cases h; done)
    · exact Or.inl (opBoolBinIns_nofold h)
    · rcases dsts with ⟨pd, ⟨⟩⟩; cases pd <;> try (cases h; done)
      exact Or.inl (withWidth_elim_local h fun _ _ hw => opBinIns_nofold hw)
  case not t =>
    cases t <;> try (cases h; done)
    · exact Or.inl (opBoolNotIns_nofold h)
    · rcases dsts with ⟨pd, ⟨⟩⟩; cases pd <;> try (cases h; done)
      exact Or.inl (withWidth_elim_local h fun _ _ hw => opNotIns_nofold hw)
  case shl t | lshr t | ashr t | rotl t | rotr t =>
    cases t <;> try (cases h; done)
    rcases dsts with ⟨pd, ⟨⟩⟩; cases pd <;> try (cases h; done)
    exact Or.inl (withWidth_elim_local h fun _ _ hw => opShiftIns_nofold hw)
  case fshl | fshr =>
    rcases dsts with ⟨pd, ⟨⟩⟩; cases pd <;> try (cases h; done)
    exact Or.inl (withWideWidth_elim_local h fun _ _ hw => opFunnelIns_nofold hw)
  case bswap t =>
    cases t <;> try (cases h; done)
    rcases dsts with ⟨pd, ⟨⟩⟩; cases pd <;> try (cases h; done)
    exact Or.inl (opBswapIns_nofold h)
  case clz | cls | ctz | popcnt =>
    rcases dsts with ⟨pd, ⟨⟩⟩; cases pd <;> try (cases h; done)
    exact Or.inl (withWidth_elim_local h fun _ _ hw => opBitcntIns_nofold hw)
  case cmp co t m hm =>
    cases t <;> try (cases h; done)
    exact Or.inl (withWidth_elim_local h fun _ _ hw => opCmpIns_nofold hw)
  case select t =>
    cases t <;> try (cases h; done)
    rcases dsts with ⟨pd, ⟨⟩⟩; cases pd <;> try (cases h; done)
    exact Or.inl (withWidth_elim_local h fun _ _ hw => opSelectIns_nofold hw)
  case zext =>
    rcases dsts with ⟨pd, ⟨⟩⟩; cases pd <;> try (cases h; done)
    exact Or.inl (opZextIns_nofold h)
  case sext =>
    rcases dsts with ⟨pd, ⟨⟩⟩; cases pd <;> try (cases h; done)
    exact Or.inl (opSextIns_nofold h)
  case trunc =>
    rcases dsts with ⟨pd, ⟨⟩⟩; cases pd <;> try (cases h; done)
    exact Or.inl (opTruncIns_nofold h)
  case ofBool =>
    rcases dsts with ⟨pd, ⟨⟩⟩; cases pd <;> try (cases h; done)
    split at h
    · exact Or.inl (opOfBoolIns_nofold h)
    · cases h
  case addc =>
    exact Or.inl (withWideWidth_elim_local h fun _ _ hw => opAddcIns_nofold hw)
  case subb =>
    exact Or.inl (withWideWidth_elim_local h fun _ _ hw => opSubbIns_nofold hw)
  case umulw | smulw =>
    exact withWideWidth_elim_local h fun _ _ hw => opMulwIns_ok hw
  case udiv | sdiv | urem | srem =>
    rcases dsts with ⟨pd, ⟨⟩⟩; cases pd <;> try (cases h; done)
    exact Or.inl (withWidth_elim_local h fun _ _ hw => opDivIns_nofold hw)
  case bitcast t u _ =>
    cases t <;> cases u <;> try (cases h; done)
    rcases dsts with ⟨pd, ⟨⟩⟩; cases pd <;> try (cases h; done)
    dsimp only at h; split at h
    · exact Or.inl (withWidth_elim_local h fun _ _ hw => opCopyBitsIns_nofold hw)
    · cases h
  case prefetch =>
    rcases pas with ⟨pa, ⟨⟩⟩
    cases pa <;> dsimp only at h <;> try (cases h; done)
    · cases h; exact Or.inl (noFoldI_cons rfl noFoldI_nil)
    · cases h; exact Or.inl (noFoldI_cons (isFoldCandI_moviI _ _) (noFoldI_cons rfl noFoldI_nil))

private theorem opBinScrIns_nofold {scr : List (Reg64 × BitVec 64)} {w : Width} {k : AluBinKind}
    {pa pb : PArg Reg64 RegMm CondCode (.bits w.bits)} {rd : Reg64} {vh : VariantHint}
    {is : List Instr} {cl : FlagMask} {s' : List (Reg64 × BitVec 64)}
    (h : opBinScrIns scr w k pa pb rd vh = some (is, cl, s')) : NoFoldI is := by
  have hfb : ∀ {f : List Instr × FlagMask → List Instr × FlagMask × List (Reg64 × BitVec 64)},
      (∀ p, (f p).1 = p.1) →
      ((opBinIns w k pa pb rd vh).map f) = some (is, cl, s') → NoFoldI is := by
    intro f hf hmap; rw [Option.map_eq_some_iff] at hmap; obtain ⟨p, hp, hmap⟩ := hmap
    have heq := (Prod.mk.inj hmap).1; rw [← heq, hf]; exact opBinIns_nofold hp
  dsimp only [opBinScrIns] at h
  rcases if_eq_some_elim h with h | h
  · exact hfb (fun _ => rfl) h
  · cases pa <;> cases pb <;> dsimp only at h <;> try exact hfb (fun _ => rfl) h
    · cases h1 :
      (opBinLeaImm? w k _ _ rd <|> opBinLeaMul? w k _ _ rd <|> opBinAndMask? w k _ _ rd) with
      | some _ => rw [h1] at h; dsimp only at h; exact hfb (fun _ => rfl) h
      | none =>
        rw [h1] at h; dsimp only at h
        rcases if_eq_some_elim h with h | h
        · exact hfb (fun _ => rfl) h
        · cases h
          refine noFoldI_append (noFoldI_append (x64MovImmScr_nofold _ _) ?_)
            (noFoldI_cons (isFoldCandI_aluBinI _ _ _ _) noFoldI_nil)
          split
          · exact noFoldI_nil
          · exact noFoldI_cons (isFoldCandI_movWI _ _ _) noFoldI_nil
    · rcases if_eq_some_elim h with h | h
      · cases h1 :
        (opBinLeaImm? w k _ _ rd <|> opBinLeaMul? w k _ _ rd <|> opBinAndMask? w k _ _ rd) with
        | some _ => rw [h1] at h; dsimp only at h; exact hfb (fun _ => rfl) h
        | none =>
          rw [h1] at h; dsimp only at h
          rcases if_eq_some_elim h with h | h
          · exact hfb (fun _ => rfl) h
          · cases h
            refine noFoldI_append (noFoldI_append (x64MovImmScr_nofold _ _) ?_)
              (noFoldI_cons (isFoldCandI_aluBinI _ _ _ _) noFoldI_nil)
            split
            · exact noFoldI_nil
            · exact noFoldI_cons (isFoldCandI_movWI _ _ _) noFoldI_nil
      · exact hfb (fun _ => rfl) h

private theorem cmpDirectGprScrIns_nofold {scr : List (Reg64 × BitVec 64)} {w : Width}
    {rx : Reg64} {pb : PArg Reg64 RegMm CondCode (.bits w.bits)} {is : List Instr}
    {s' : List (Reg64 × BitVec 64)} (h : cmpDirectGprScrIns scr w rx pb = some (is, s')) :
    NoFoldI is := by
  cases pb <;> dsimp only [cmpDirectGprScrIns] at h <;> try (cases h; done)
  · cases h; exact noFoldI_cons (by cases w <;> rfl) noFoldI_nil
  · split at h
    · cases h; exact noFoldI_cons (by cases w <;> rfl) noFoldI_nil
    · split at h <;> cases h
      · exact noFoldI_cons (by cases w <;> rfl) noFoldI_nil
      · exact noFoldI_append (x64MovImmScr_nofold _ _) (noFoldI_cons
        (by cases w <;> rfl) noFoldI_nil)

private theorem cmpDirectImmScrIns_nofold {scr : List (Reg64 × BitVec 64)} {w : Width}
    {cx : BitVec w.bits} {pb : PArg Reg64 RegMm CondCode (.bits w.bits)} {is : List Instr}
    {s' : List (Reg64 × BitVec 64)} (h : cmpDirectImmScrIns scr w cx pb = some (is, s')) :
    NoFoldI is := by
  cases pb <;> dsimp only [cmpDirectImmScrIns] at h <;> try (cases h; done)
  · cases h
    exact noFoldI_append (x64MovImmScr_nofold _ _) (noFoldI_cons (by cases w <;> rfl) noFoldI_nil)
  · cases h
    exact noFoldI_append (noFoldI_append (x64MovImmScr_nofold _ _) (x64MovImmScr_nofold _ _))
      (noFoldI_cons (by cases w <;> rfl) noFoldI_nil)

private theorem cmpDirectScrIns_nofold {scr : List (Reg64 × BitVec 64)} {w : Width}
    {pa pb : PArg Reg64 RegMm CondCode (.bits w.bits)} {is : List Instr}
    {s' : List (Reg64 × BitVec 64)} (h : cmpDirectScrIns scr w pa pb = some (is, s')) :
    NoFoldI is := by
  cases pa <;> dsimp only [cmpDirectScrIns] at h <;> try (cases h; done)
  · exact cmpDirectGprScrIns_nofold h
  · exact cmpDirectImmScrIns_nofold h

private theorem opCmpScrIns_nofold {scr : List (Reg64 × BitVec 64)} {w : Width} {co : CmpOp}
    {pa pb : PArg Reg64 RegMm CondCode (.bits w.bits)} {pd : PDst Reg64 RegMm CondCode .bool}
    {is : List Instr} {cl : FlagMask} {s' : List (Reg64 × BitVec 64)}
    (h : opCmpScrIns scr w co pa pb pd = some (is, cl, s')) : NoFoldI is := by
  cases pd with
  | vec _ => cases h
  | gpr rd =>
    have hvd : ((cmpDirectScrIns scr w pa pb).bind fun p =>
        some (p.1 ++ setccOnlyIns rd (condOf co), maskAll, p.2)) = some (is, cl, s') →
        NoFoldI is := by
      intro hv; rw [Option.bind_eq_some_iff] at hv; obtain ⟨p, hp, hv⟩ := hv; cases hv
      exact noFoldI_append (cmpDirectScrIns_nofold hp) (isFoldCandI_setccOnly _ _)
    cases pa <;> cases pb <;> dsimp only [opCmpScrIns] at h <;> try exact hvd h
    · split at h <;> cases h
      · exact noFoldI_append (cmpRegImmIns_nofold _ _ _) (isFoldCandI_setccOnly _ _)
      · exact noFoldI_append (noFoldI_append (x64MovImmScr_nofold _ _)
          (noFoldI_cons (by cases w <;> rfl) noFoldI_nil)) (isFoldCandI_setccOnly _ _)
    · cases h; exact noFoldI_cons (isFoldCandI_moviI _ _) noFoldI_nil
  | flag cc =>
    have hvd : (if cc == condOf co then (cmpDirectScrIns scr w pa pb).bind fun p => some (p.1,
      maskAll, p.2)
        else if cc == condOf co.swap then (cmpDirectScrIns scr w pb pa).bind fun p =>
          some (p.1, maskAll, p.2)
        else none) = some (is, cl, s') → NoFoldI is := by
      intro hv; split at hv
      · rw [Option.bind_eq_some_iff] at hv; obtain ⟨p, hp, hv⟩ :=
        hv; cases hv; exact cmpDirectScrIns_nofold hp
      · split at hv
        · rw [Option.bind_eq_some_iff] at hv; obtain ⟨p, hp, hv⟩ :=
          hv; cases hv; exact cmpDirectScrIns_nofold hp
        · cases hv
    cases pa <;> cases pb <;> dsimp only [opCmpScrIns] at h <;> try exact hvd h
    · split at h
      · cases h; exact cmpRegImmIns_nofold _ _ _
      · split at h
        · cases h; exact noFoldI_append (x64MovImmScr_nofold _ _) (noFoldI_cons
          (by cases w <;> rfl) noFoldI_nil)
        · split at h <;> cases h
          exact noFoldI_append (x64MovImmScr_nofold _ _) (noFoldI_cons
            (by cases w <;> rfl) noFoldI_nil)

private theorem selectFlagSeqScrIns_nofold {scr : List (Reg64 × BitVec 64)} {w : Width}
    {cc : CondCode} {pa pb : PArg Reg64 RegMm CondCode (.bits w.bits)} {rd : Reg64}
    {is : List Instr} {cl : FlagMask} {s' : List (Reg64 × BitVec 64)}
    (h : selectFlagSeqScrIns scr w cc pa pb rd = some (is, cl, s')) : NoFoldI is := by
  have hcm : ∀ (cc0 : CondCode) (s : Reg64),
      isFoldCandI (x64InsI (if w == .W64 then .W64 else .W32)
        (.cmovcc cc0 (regW (if w == .W64 then .W64 else .W32) rd)
          (.reg (regW (if w == .W64 then .W64 else .W32) s)))) = false := by
    intro cc0 s; cases w <;> rfl
  cases pa <;> cases pb <;> dsimp only [selectFlagSeqScrIns] at h <;> try (cases h; done)
  · rw [Option.map_eq_some_iff] at h; obtain ⟨p, hp, h⟩ :=
    h; cases h; exact selectFlagSeqIns_nofold hp
  · split at h <;> cases h
    · exact noFoldI_append (x64MovImmScr_nofold _ _) (noFoldI_cons (hcm _ _) noFoldI_nil)
    · exact noFoldI_cons (isFoldCandI_moviI _ _) (noFoldI_cons (hcm _ _) noFoldI_nil)
  · split at h <;> cases h
    · exact noFoldI_append (x64MovImmScr_nofold _ _) (noFoldI_cons (hcm _ _) noFoldI_nil)
    · exact noFoldI_cons (isFoldCandI_moviI _ _) (noFoldI_cons (hcm _ _) noFoldI_nil)
  · split at h
    · cases h; exact noFoldI_cons (isFoldCandI_moviI _ _) noFoldI_nil
    · split at h
      · cases h; exact isFoldCandI_setccMove _ _
      · split at h
        · cases h; exact isFoldCandI_setccMove _ _
        · cases h1 : selectFlagMaskIns w cc _ _ rd with
          | some p => rw [h1] at h; cases h; exact selectFlagMaskIns_nofold h1
          | none =>
            rw [h1] at h; cases h
            exact noFoldI_append (noFoldI_append (noFoldI_cons (isFoldCandI_moviI _ _) noFoldI_nil)
              (x64MovImmScr_nofold _ _)) (noFoldI_cons (hcm _ _) noFoldI_nil)

private theorem opShiftScrIns_nofold {scr : List (Reg64 × BitVec 64)} {w : Width} {sk : ShiftKind}
    {pa pb : PArg Reg64 RegMm CondCode (.bits w.bits)} {rd : Reg64}
    {is : List Instr} {cl : FlagMask} {s' : List (Reg64 × BitVec 64)}
    (h : opShiftScrIns scr w sk pa pb rd = some (is, cl, s')) : NoFoldI is := by
  have hfb : ∀ {f : List Instr × FlagMask → List Instr × FlagMask × List (Reg64 × BitVec 64)},
      (∀ p, (f p).1 = p.1) →
      ((opShiftIns w sk pa pb rd).map f) = some (is, cl, s') → NoFoldI is := by
    intro f hf hmap; rw [Option.map_eq_some_iff] at hmap; obtain ⟨p, hp, hmap⟩ := hmap
    have heq := (Prod.mk.inj hmap).1; rw [← heq, hf]; exact opShiftIns_nofold hp
  dsimp only [opShiftScrIns] at h
  rcases if_eq_some_elim h with h | h
  · cases hbmi : sk.toBmi2Op? (w := w) with
    | none => rw [hbmi] at h; dsimp only at h; exact hfb (fun _ => rfl) h
    | some bmiOp =>
      rw [hbmi] at h
      cases pa <;> cases pb <;> dsimp only at h <;> try exact hfb (fun _ => rfl) h
      cases h
      have hbm : ∀ d s1 s2, isFoldCandI (x64InsI w (bmiOp d s1 s2)) = false := by
        intro d s1 s2; cases sk <;> dsimp only [ShiftKind.toBmi2Op?] at hbmi <;> cases hbmi <;>
          cases w <;> rfl
      exact noFoldI_append (x64MovImmScr_nofold _ _) (noFoldI_cons (hbm _ _ _) noFoldI_nil)
  · exact hfb (fun _ => rfl) h

public theorem x64OpScr_ok {scr : List (Reg64 × BitVec 64)} {sig rs : List Ty}
    {code : OpCode sig rs} {pas : Tup (PArg Reg64 RegMm CondCode) sig}
    {dsts : Tup (PDst Reg64 RegMm CondCode) rs} {vh : VariantHint}
    {c : List Directive} {cl : FlagMask} {s' : List (Reg64 × BitVec 64)}
    (h : x64OpScr scr code pas dsts vh = some (c, cl, s')) :
    ∃ is : List Instr, c = emitClean is ∧ FoldOkI is := by
  have hfb : ∀ {f : List Directive × FlagMask →
    List Directive × FlagMask × List (Reg64 × BitVec 64)},
      (∀ p, (f p).1 = p.1) →
      ((x64Op code pas dsts vh).map f) = some (c, cl, s') →
      ∃ is : List Instr, c = emitClean is ∧ FoldOkI is := by
    intro f hf hmap; rw [Option.map_eq_some_iff] at hmap; obtain ⟨⟨c0, cl0⟩, hop, hmap⟩ := hmap
    have heq := (Prod.mk.inj hmap).1; rw [← heq, hf]
    dsimp only [x64Op, emitCleanPair] at hop
    rw [Option.map_eq_some_iff] at hop; obtain ⟨⟨is0, cl1⟩, his, hop⟩ := hop; cases hop
    exact ⟨is0, rfl, x64OpIns_ok his⟩
  have hfrom : ∀ {o : Option (List Instr × FlagMask × List (Reg64 × BitVec 64))},
      (o.map fun (ci, cl0, s0) => (emitClean ci, cl0, s0)) = some (c, cl, s') →
      (∀ is0 cl0 s0, o = some (is0, cl0, s0) → NoFoldI is0) →
      ∃ is : List Instr, c = emitClean is ∧ FoldOkI is := by
    intro o ho hnf
    rw [Option.map_eq_some_iff] at ho; obtain ⟨⟨is0, cl0, s0⟩, his, ho⟩ := ho
    cases ho; exact ⟨is0, rfl, Or.inl (hnf is0 cl s' his)⟩
  cases code <;> dsimp only [x64OpScr] at h <;> try exact hfb (fun _ => rfl) h
  case add t | sub t | mul t | and t | or t | xor t =>
    cases t <;> try (dsimp only at h; exact hfb (fun _ => rfl) h)
    rcases pas with ⟨pa, pb, ⟨⟩⟩; rcases dsts with ⟨pd, ⟨⟩⟩
    cases pd <;> try (dsimp only at h; exact hfb (fun _ => rfl) h)
    exact hfrom h fun _ _ _ hw => by
      dsimp only [withWidth] at hw; split at hw <;> first | exact opBinScrIns_nofold hw | cases hw
  case cmp co t m hm =>
    cases t <;> try (dsimp only at h; exact hfb (fun _ => rfl) h)
    rcases pas with ⟨pa, pb, ⟨⟩⟩; rcases dsts with ⟨pd, ⟨⟩⟩
    exact hfrom h fun _ _ _ hw => by
      dsimp only [withWidth] at hw; split at hw <;> first | exact opCmpScrIns_nofold hw | cases hw
  case select t =>
    cases t <;> try (dsimp only at h; exact hfb (fun _ => rfl) h)
    rcases pas with ⟨pc, pa, pb, ⟨⟩⟩; rcases dsts with ⟨pd, ⟨⟩⟩
    cases pd <;> try (dsimp only at h; exact hfb (fun _ => rfl) h)
    rename_i rd
    refine hfrom h fun _ _ _ hw => ?_
    refine withWidth_elim_local (F := fun k => PArg Reg64 RegMm CondCode (.bits k) ×
      PArg Reg64 RegMm CondCode (.bits k)) hw fun w hn hw' => ?_
    generalize hpair : (hn ▸ (pa, pb)) = pq at hw'
    rcases pq with ⟨p, q⟩
    cases pc <;> dsimp only at hw' <;> try (cases hw'; done)
    · rename_i rc
      have hsel : ∀ {p0 q0 : PArg Reg64 RegMm CondCode (.bits w.bits)} {is0 cl0 s0},
          ((selectFlagSeqScrIns scr w .nz p0 q0 rd).map fun p =>
            (x64InsI .W8 (.test (.reg (b8 rc)) (.reg (b8 rc))) :: p.1, maskAll, p.2.2)) =
            some (is0, cl0, s0) → NoFoldI is0 := by
        intro p0 q0 is0 cl0 s0 hs
        rw [Option.map_eq_some_iff] at hs; obtain ⟨r, hr, hs⟩ := hs; cases hs
        exact noFoldI_cons rfl (selectFlagSeqScrIns_nofold hr)
      cases p <;> cases q <;> dsimp only at hw' <;> try exact hsel hw'
      rename_i ca cb
      cases hfast : selectGprMaskIns w rc ca cb rd with
      | some res =>
        rw [hfast] at hw'; cases hw'
        exact selectGprMaskIns_nofold hfast
      | none =>
        rw [hfast] at hw'; dsimp only [Option.map] at hw'
        exact hsel hw'
    · exact selectFlagSeqScrIns_nofold hw'
    · rw [Option.map_eq_some_iff] at hw'; obtain ⟨r, hr, hw'⟩ := hw'; cases hw'
      exact opCopyBitsIns_nofold hr
  case shl t | lshr t | ashr t =>
    cases t <;> try (dsimp only at h; exact hfb (fun _ => rfl) h)
    rcases pas with ⟨pa, pb, ⟨⟩⟩; rcases dsts with ⟨pd, ⟨⟩⟩
    cases pd <;> try (dsimp only at h; exact hfb (fun _ => rfl) h)
    exact hfrom h fun _ _ _ hw => by
      dsimp only [withWidth] at hw; split at hw <;> first | exact opShiftScrIns_nofold hw | cases hw

end LeanQbe.T.Amd64
