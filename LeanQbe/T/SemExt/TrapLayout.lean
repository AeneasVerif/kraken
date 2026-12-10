module

public import LeanQbe.T.CodeLayout

/-!
# Generic Same-Address Sentinel Trap Layout (`sem-ext` `Host.trapAt` Core)

Constructs a layout-preserving sentinel program `trapProgAtAddr` over any generic
`Kraken.LayoutSpec Instr Const` without modifying `Kraken/*`:

* Replaces every positive-size directive sitting at `targetAddr` with an equal-sized `.word sz c0`
  data directive (which traps to `.unimplemented` when fetched as an instruction).
* Preserves `sizeBefore k` and `addrOf k` identically at **every** program index `k : Nat`.
* Preserves label resolution (`findSome?` over `.label lab`) identically at **every** label `lab`.
* Preserves `directivesAtAddress pc` identically at **every** address `pc ≠ targetAddr`, ensuring
  `Executable.step` is unchanged everywhere before reaching `targetAddr` (avoiding the naive
  `c ++ [.word 1 0]` address/label shift hazard).
-/

set_option autoImplicit false

@[expose] public section

namespace LeanQbe.T.SemExt

section
variable {Instr Const : Type}

/-- Replace every positive-size directive at `targetAddr` with an equal-sized `.word sz zeroConst`
sentinel directive, preserving all byte offsets and label definitions. -/
def trapProgAtAddr {l : Kraken.LayoutSpec Instr Const} (zeroConst : Const)
    (prog : Kraken.Program Instr Const) (targetAddr : Int64) : Kraken.Program Instr Const :=
  let e := l.apply prog
  prog.mapIdx fun idx d =>
    let sz := l.size d idx
    if e.addrOf idx == targetAddr && decide (0 < sz) then .word sz zeroConst else d

theorem trapProgAtAddr_length {l : Kraken.LayoutSpec Instr Const} (zeroConst : Const)
    (prog : Kraken.Program Instr Const) (targetAddr : Int64) :
    (trapProgAtAddr (l := l) zeroConst prog targetAddr).length = prog.length := by
  simp [trapProgAtAddr]

theorem trapProgAtAddr_getElem? {l : Kraken.LayoutSpec Instr Const} (zeroConst : Const)
    (prog : Kraken.Program Instr Const) (targetAddr : Int64) (idx : Nat) :
    (trapProgAtAddr (l := l) zeroConst prog targetAddr)[idx]? =
      prog[idx]?.map fun d =>
        let sz := l.size d idx
        if (l.apply prog).addrOf idx == targetAddr && decide (0 < sz) then
          .word sz zeroConst
        else d := by
  simp [trapProgAtAddr, List.getElem?_mapIdx]

theorem trapProgAtAddr_size_eq {l : Kraken.LayoutSpec Instr Const} (zeroConst : Const)
    (prog : Kraken.Program Instr Const) (targetAddr : Int64) (idx : Nat)
    (d : Kraken.Directive Instr Const) :
    l.size
      (if (l.apply prog).addrOf idx == targetAddr && decide (0 < l.size d idx) then
        .word (l.size d idx) zeroConst
       else d) idx = l.size d idx := by
  split
  · rfl
  · rfl

theorem trapProgAtAddr_map_size {l : Kraken.LayoutSpec Instr Const} (zeroConst : Const)
    (prog : Kraken.Program Instr Const) (targetAddr : Int64) :
    (l.apply (trapProgAtAddr (l := l) zeroConst prog targetAddr)).program.map (·.size) =
      (l.apply prog).program.map (·.size) := by
  apply List.ext_getElem?
  intro i
  simp only [List.getElem?_map, Kraken.LayoutSpec.apply_getElem?,
    trapProgAtAddr_getElem?, Option.map_map]
  cases prog[i]? with
  | none => rfl
  | some d =>
    simp only [Option.map_some, Function.comp_apply]
    exact congrArg some (trapProgAtAddr_size_eq (l := l) zeroConst prog targetAddr i d)

theorem trapProgAtAddr_sizeBefore {l : Kraken.LayoutSpec Instr Const} (zeroConst : Const)
    (prog : Kraken.Program Instr Const) (targetAddr : Int64) (k : Nat) :
    (l.apply (trapProgAtAddr (l := l) zeroConst prog targetAddr)).sizeBefore k =
      (l.apply prog).sizeBefore k := by
  simp only [Kraken.Executable.sizeBefore, List.map_take,
    trapProgAtAddr_map_size (l := l) zeroConst prog targetAddr]

theorem trapProgAtAddr_addrOf {l : Kraken.LayoutSpec Instr Const} (zeroConst : Const)
    (prog : Kraken.Program Instr Const) (targetAddr : Int64) (k : Nat) :
    (l.apply (trapProgAtAddr (l := l) zeroConst prog targetAddr)).addrOf k =
      (l.apply prog).addrOf k := by
  have hs := trapProgAtAddr_sizeBefore (l := l) zeroConst prog targetAddr k
  dsimp only [Kraken.Executable.addrOf]
  rw [hs]
  rfl

private theorem findSome?_eq_of_map_eq {α β : Type} (f : α → Option β) :
    ∀ {xs ys : List α}, xs.map f = ys.map f → xs.findSome? f = ys.findSome? f
  | [], [], _ => rfl
  | _ :: _, [], h => nomatch h
  | [], _ :: _, h => nomatch h
  | x :: xs, y :: ys, h => by
    simp only [List.map_cons, List.cons.injEq] at h
    simp only [List.findSome?_cons, h.1]
    cases f y with
    | some _ => rfl
    | none => exact findSome?_eq_of_map_eq f h.2

private theorem apply_program_getElem? {l : Kraken.LayoutSpec Instr Const}
    (p : Kraken.Program Instr Const) (i : Nat) :
    (l.apply p).program[i]? = p[i]?.map (fun d => { directive := d, size := l.size d i }) :=
  Kraken.LayoutSpec.apply_getElem? l p i

theorem trapProgAtAddr_findLabel
    {l : Kraken.LayoutSpec Instr Const} (zeroConst : Const)
    (prog : Kraken.Program Instr Const) (targetAddr : Int64) (lab : Kraken.Label) :
    ((l.apply (trapProgAtAddr (l := l) zeroConst prog targetAddr)).withAddresses.findSome?
      fun {directive, addr, ..} => if directive.isLabel lab then some addr else none) =
    ((l.apply prog).withAddresses.findSome?
      fun {directive, addr, ..} => if directive.isLabel lab then some addr else none) := by
  apply findSome?_eq_of_map_eq
  apply List.ext_getElem?
  intro i
  simp only [List.getElem?_map, Kraken.Executable.getElem?_withAddresses_eq,
    apply_program_getElem?, trapProgAtAddr_getElem?, Option.map_map]
  cases hd : prog[i]? with
  | none => rfl
  | some d =>
    simp only [Option.map_some, Function.comp_apply,
      trapProgAtAddr_addrOf (l := l) zeroConst prog targetAddr i]
    by_cases hlab : d = .label lab
    · subst hlab
      have hsz : l.size (.label lab : Kraken.Directive Instr Const) i = 0 := rfl
      simp [hsz, Kraken.Directive.isLabel_iff]
    · have his : d.isLabel lab = false := by
        cases h : d.isLabel lab
        · rfl
        · exact absurd (Kraken.Directive.isLabel_iff.mp h) hlab
      simp only [his, Bool.false_eq_true, ↓reduceIte]
      split
      · simp [Kraken.Directive.isLabel]
      · simp [his]

private inductive AddrMatchExcept (a : Int64) {D : Type} :
    List (Kraken.Addressable D) → List (Kraken.Addressable D) → Prop
  | nil : AddrMatchExcept a [] []
  | cons {x y : Kraken.Addressable D} {xs ys} :
      x.addr = y.addr → (y.addr = a → x = y) →
      AddrMatchExcept a xs ys → AddrMatchExcept a (x :: xs) (y :: ys)

private theorem dropWhile_addrMatchExcept {a : Int64} {D : Type} :
    ∀ {xs ys : List (Kraken.Addressable D)}, AddrMatchExcept a xs ys →
      AddrMatchExcept a (xs.dropWhile (·.addr ≠ a)) (ys.dropWhile (·.addr ≠ a))
  | [], [], .nil => .nil
  | x :: xs, y :: ys, .cons haddr heq hrest => by
    by_cases hy : y.addr = a
    · have hx : x.addr = a := haddr.trans hy
      simp [hx, hy]
      exact .cons haddr heq hrest
    · have hx : x.addr ≠ a := fun h => hy (haddr.symm.trans h)
      simp [hx, hy]
      exact dropWhile_addrMatchExcept hrest

private theorem takeWhile_toSized_of_addrMatchExcept {a : Int64} {D : Type} :
    ∀ {xs ys : List (Kraken.Addressable D)}, AddrMatchExcept a xs ys →
      ((xs.takeWhile (·.addr = a)).map (·.toSized)) =
        ((ys.takeWhile (·.addr = a)).map (·.toSized))
  | [], [], .nil => rfl
  | x :: xs, y :: ys, .cons haddr heq hrest => by
    by_cases hy : y.addr = a
    · have hxy : x = y := heq hy
      subst hxy
      simp [hy, takeWhile_toSized_of_addrMatchExcept hrest]
    · have hx : x.addr ≠ a := fun h => hy (haddr.symm.trans h)
      simp [hx, hy]

private theorem addrMatchExcept_of_getElem? {a : Int64} {D : Type} :
    ∀ (xs ys : List (Kraken.Addressable D)),
      xs.length = ys.length →
      (∀ (i : Nat) (x y : Kraken.Addressable D),
        xs[i]? = some x → ys[i]? = some y → x.addr = y.addr ∧ (y.addr = a → x = y)) →
      AddrMatchExcept a xs ys
  | [], [], _, _ => .nil
  | _ :: _, [], h, _ => nomatch h
  | [], _ :: _, h, _ => nomatch h
  | x :: xs, y :: ys, hlen, h =>
    let ⟨ha, heq⟩ := h 0 x y rfl rfl
    .cons ha heq (addrMatchExcept_of_getElem? xs ys (Nat.succ.inj hlen)
      fun i x' y' hx hy => h (i + 1) x' y' hx hy)

private theorem withAddresses_length (e : Kraken.Executable Instr Const) :
    e.withAddresses.length = e.program.length := by
  have h := congrArg List.length (Kraken.Executable.withAddresses_map_snd e.program e.startAddr)
  simpa using h

theorem trapProgAtAddr_directivesAtAddress_ne {l : Kraken.LayoutSpec Instr Const}
    (zeroConst : Const)
    (prog : Kraken.Program Instr Const) (targetAddr a : Int64) (hne : a ≠ targetAddr) :
    (l.apply (trapProgAtAddr (l := l) zeroConst prog targetAddr)).directivesAtAddress a =
      (l.apply prog).directivesAtAddress a := by
  dsimp only [Kraken.Executable.directivesAtAddress]
  apply takeWhile_toSized_of_addrMatchExcept
  apply dropWhile_addrMatchExcept
  apply addrMatchExcept_of_getElem?
  · rw [withAddresses_length, withAddresses_length]
    simp [Kraken.LayoutSpec.apply_eq, trapProgAtAddr_length]
  · intro i x y hx hy
    rw [Kraken.Executable.getElem?_withAddresses_eq] at hx hy
    simp only [Kraken.LayoutSpec.apply_getElem?, trapProgAtAddr_getElem?,
      Option.map_map] at hx hy
    cases hd : prog[i]? with
    | none => rw [hd] at hy; cases hy
    | some d =>
      rw [hd] at hx hy
      simp only [Option.map_some, Function.comp_apply, Option.some.injEq] at hx hy
      subst hx; subst hy
      have haddr : (l.apply (trapProgAtAddr (l := l) zeroConst prog targetAddr)).addrOf i =
          (l.apply prog).addrOf i := trapProgAtAddr_addrOf (l := l) zeroConst prog targetAddr i
      refine ⟨haddr, fun hya => ?_⟩
      have hne_i : ((l.apply prog).addrOf i == targetAddr) = false :=
        beq_eq_false_iff_ne.mpr (fun he => hne (hya.symm.trans he))
      simp [hne_i, haddr]

end

end LeanQbe.T.SemExt
