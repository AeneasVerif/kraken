module

public import RegexC0.Specs
import RegexC0.Lemmas
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Logic.C0Step
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper

/-!
# `RegexC0.Proofs.Deriv.Inv`: the zipper and the loop state of `rx_deriv`

The abstract walk (`DCf`), its transport along `Grows`, the steps `ret_step` / `expand_step`,
the stack predicates `FsMem` / `VsMem`, the loop state `LoopSt`, and the per-tag derivative
and cache lemmas. See `RegexC0.Proofs.Deriv` for the overview.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace RegexC0

open Std LeanQbe.T LeanQbe.T.FC LeanQbe.T.Frontend.C0 RegexSpec
open scoped LeanQbe.T.FC

namespace Deriv

/-! ## Word helpers -/

public section

theorem wd_set_ne (tb : List (BitVec 64)) (k j : Nat) (v : BitVec 64) (h : j ≠ k) :
    wd (tb.set k v) j = wd tb j := by
  simp only [wd, List.getD_eq_getElem?_getD, List.getElem?_set]; simp [Ne.symm h]

theorem wd_set_eq (tb : List (BitVec 64)) (k : Nat) (v : BitVec 64) (hk : k < tb.length) :
    wd (tb.set k v) k = v.toNat := by
  simp [wd, List.getD_eq_getElem?_getD, hk]

end

/-! ## The abstract walk

`rx_deriv` is a post-order walk. Its frame stack and value stack are described by a zipper:
contexts `DCtx` (top first), each a phase-1 frame `x` with `kids ws x = done ++ c :: rest`, the
values of `done` already on the value stack, `c` in progress (above), `rest` still pending (as
phase-0 frames just above `x`, in reverse); and a focus `DFoc`: a phase-0 frame `pend y`, or a
phase-1 frame `ready x vals` whose children are all done. `DCf.done v` is the final state.
The measure `w` decreases at every iteration (a pending node `y` costs `4 ^ y`). -/

@[expose] public section

/-- The children of node `x`, in the order `rx_deriv` visits them. -/
def kids (ws : List (BitVec 64)) (x : Nat) : List Nat :=
  if wd ws (4 * x) = 3 then
    (if wd ws (4 * wd ws (4 * x + 1) + 3) = 1 then [wd ws (4 * x + 1), wd ws (4 * x + 2)]
     else [wd ws (4 * x + 1)])
  else if wd ws (4 * x) = 4 ∨ wd ws (4 * x) = 5 then [wd ws (4 * x + 1), wd ws (4 * x + 2)]
  else if wd ws (4 * x) = 6 ∨ wd ws (4 * x) = 7 then [wd ws (4 * x + 1)]
  else []

/-- `v` is a correct derivative of node `c` (when `oom` is clear). -/
def Cor (hs : RxCtx) (ws : List (BitVec 64)) (p c v : Nat) : Prop :=
  c < nOf hs ∧ v < nOf hs ∧ (oomOf hs = 0 → (den ws v).Equiv ((den ws c).deriv p))

/-- Pointwise `Cor` of two lists. -/
def AllCor (hs : RxCtx) (ws : List (BitVec 64)) (p : Nat) : List Nat → List Nat → Prop
  | [], [] => True
  | c :: cs, v :: vs => Cor hs ws p c v ∧ AllCor hs ws p cs vs
  | _, _ => False

end

public section

theorem AllCor.append {hs : RxCtx} {ws : List (BitVec 64)} {p : Nat} :
    ∀ {a b : List Nat}, AllCor hs ws p a b → ∀ {c v : Nat}, Cor hs ws p c v →
      AllCor hs ws p (a ++ [c]) (b ++ [v])
  | [], [], _, _, _, h => ⟨h, trivial⟩
  | _ :: _, _ :: _, ⟨h1, h2⟩, _, _, h => ⟨h1, AllCor.append h2 h⟩

theorem ite_t {α : Type} {c : Prop} [Decidable c] {a b : α} (h : c) :
    (if c then a else b) = a := by simp [h]

theorem ite_f {α : Type} {c : Prop} [Decidable c] {a b : α} (h : ¬ c) :
    (if c then a else b) = b := by simp [h]

end

@[expose] public section

structure DCtx where
  x : Nat
  done : List Nat
  vals : List Nat
  c : Nat
  rest : List Nat

inductive DFoc where
  | pend (y : Nat)
  | ready (x : Nat) (vals : List Nat)

inductive DCf where
  | done (v : Nat)
  | run (Ks : List DCtx) (f : DFoc)

def DCtx.fr (K : DCtx) : List (Nat × Nat) := (K.x, 1) :: K.rest.reverse.map (fun r => (r, 0))
def DCtx.w (K : DCtx) : Nat := 1 + (K.rest.map (4 ^ ·)).sum

def ctxsFr : List DCtx → List (Nat × Nat)
  | [] => []
  | K :: Ks => ctxsFr Ks ++ K.fr
def ctxsVl : List DCtx → List Nat
  | [] => []
  | K :: Ks => ctxsVl Ks ++ K.vals
def ctxsW : List DCtx → Nat
  | [] => 0
  | K :: Ks => ctxsW Ks + K.w

def DFoc.node : DFoc → Nat
  | .pend y => y
  | .ready x _ => x
def DFoc.fr : DFoc → List (Nat × Nat)
  | .pend y => [(y, 0)]
  | .ready x _ => [(x, 1)]
def DFoc.vl : DFoc → List Nat
  | .pend _ => []
  | .ready _ vs => vs
def DFoc.w : DFoc → Nat
  | .pend y => 4 ^ y
  | .ready _ _ => 1

def DCf.fr : DCf → List (Nat × Nat)
  | .done _ => []
  | .run Ks f => ctxsFr Ks ++ f.fr
def DCf.vl : DCf → List Nat
  | .done v => [v]
  | .run Ks f => ctxsVl Ks ++ f.vl
def DCf.w : DCf → Nat
  | .done _ => 0
  | .run Ks f => ctxsW Ks + f.w

/-- The contexts link the focus node `z` down to the root `s`. -/
def Chain (s : Nat) : Nat → List DCtx → Prop
  | z, [] => z = s
  | z, K :: Ks => K.c = z ∧ Chain s K.x Ks

def CtxOk (hs : RxCtx) (ws : List (BitVec 64)) (p : Nat) (K : DCtx) : Prop :=
  K.x < nOf hs ∧ kids ws K.x = K.done ++ K.c :: K.rest ∧ AllCor hs ws p K.done K.vals

def FocOk (hs : RxCtx) (ws : List (BitVec 64)) (p : Nat) : DFoc → Prop
  | .pend y => y < nOf hs
  | .ready x vs => x < nOf hs ∧ kids ws x ≠ [] ∧ AllCor hs ws p (kids ws x) vs

def DCf.Ok (hs : RxCtx) (ws : List (BitVec 64)) (p s : Nat) : DCf → Prop
  | .done v => Cor hs ws p s v
  | .run Ks f => Chain s f.node Ks ∧ (∀ K ∈ Ks, CtxOk hs ws p K) ∧ FocOk hs ws p f

end

public section

/-! ## Children -/

theorem kids_shape {ws : List (BitVec 64)} {y : Nat} (h : NodeOk ws y) :
    kids ws y = [] ∨ (∃ a, kids ws y = [a] ∧ a < y) ∨
      (∃ a b, kids ws y = [a, b] ∧ a < y ∧ b < y) := by
  have hb := h.bin
  have hu := h.un
  unfold kids
  by_cases h3 : wd ws (4 * y) = 3
  · have := hb (Or.inl h3)
    rw [ite_t h3]; split
    · exact Or.inr (Or.inr ⟨_, _, rfl, this.1, this.2⟩)
    · exact Or.inr (Or.inl ⟨_, rfl, this.1⟩)
  rw [ite_f h3]
  by_cases h45 : wd ws (4 * y) = 4 ∨ wd ws (4 * y) = 5
  · have := hb (Or.inr h45)
    rw [ite_t h45]; exact Or.inr (Or.inr ⟨_, _, rfl, this.1, this.2⟩)
  rw [ite_f h45]
  by_cases h67 : wd ws (4 * y) = 6 ∨ wd ws (4 * y) = 7
  · rw [ite_t h67]; exact Or.inr (Or.inl ⟨_, rfl, hu h67⟩)
  rw [ite_f h67]; exact Or.inl rfl

theorem kids_lt {ws : List (BitVec 64)} {y c : Nat} (h : NodeOk ws y) (hc : c ∈ kids ws y) :
    c < y := by
  rcases kids_shape h with h0 | ⟨a, ha, hay⟩ | ⟨a, b, hab, hay, hby⟩
  · rw [h0] at hc; cases hc
  · rw [ha] at hc; simp at hc; omega
  · rw [hab] at hc; simp at hc; omega

theorem kids_grow {hs hs' : RxCtx} {ws ws' : List (BitVec 64)} {cap : Nat}
    (hg : Grows hs ws hs' ws')
    (ha : ArenaOk ws (nOf hs) cap) {x : Nat} (hx : x < nOf hs) : kids ws' x = kids ws x := by
  have e : ∀ j, j < 4 * nOf hs → wd ws' j = wd ws j := fun j hj => by
    simp only [wd]; rw [hg.ext j hj]
  have hb := (ha.nodes x hx).bin
  unfold kids
  rw [e (4 * x) (by omega), e (4 * x + 1) (by omega), e (4 * x + 2) (by omega)]
  by_cases h3 : wd ws (4 * x) = 3
  · have := hb (Or.inl h3)
    rw [ite_t h3, ite_t h3, e _ (by omega)]
  · rw [ite_f h3, ite_f h3]

/-! ## Transport along `Grows` -/

theorem Cor.grow {hs hs' : RxCtx} {ws ws' : List (BitVec 64)} {p c v : Nat}
    (hg : Grows hs ws hs' ws')
    (h : Cor hs ws p c v) : Cor hs' ws' p c v := by
  obtain ⟨hc, hv, he⟩ := h
  refine ⟨by have := hg.n_le; omega, by have := hg.n_le; omega, fun ho => ?_⟩
  rw [hg.den hc, hg.den hv]
  exact he (Decidable.byContradiction fun hne => hg.oom hne ho)

theorem AllCor.grow {hs hs' : RxCtx} {ws ws' : List (BitVec 64)} {p : Nat}
    (hg : Grows hs ws hs' ws') :
    ∀ {l1 l2 : List Nat}, AllCor hs ws p l1 l2 → AllCor hs' ws' p l1 l2
  | [], [], _ => trivial
  | _ :: _, _ :: _, ⟨h1, h2⟩ => ⟨h1.grow hg, AllCor.grow hg h2⟩

theorem DCf.Ok.grow {hs hs' : RxCtx} {ws ws' : List (BitVec 64)} {cap p s : Nat} {c : DCf}
    (hg : Grows hs ws hs' ws') (ha : ArenaOk ws (nOf hs) cap) (h : c.Ok hs ws p s) :
    c.Ok hs' ws' p s := by
  have hn := hg.n_le
  cases c with
  | done v => exact Cor.grow hg h
  | run Ks f =>
    obtain ⟨hch, hK, hf⟩ := h
    refine ⟨hch, fun K hKm => ?_, ?_⟩
    · obtain ⟨hx, hk, hfa⟩ := hK K hKm
      exact ⟨by omega, by rw [kids_grow hg ha hx]; exact hk, AllCor.grow hg hfa⟩
    · cases f with
      | pend y => exact Nat.lt_of_lt_of_le hf hn
      | ready x vs =>
        obtain ⟨hx, hne, hfa⟩ := hf
        exact ⟨by omega, by rw [kids_grow hg ha hx]; exact hne, by
          rw [kids_grow hg ha hx]; exact AllCor.grow hg hfa⟩

/-! ## Steps -/

/-- A value `v` for the focus node `y` is returned to the contexts. -/
theorem ret_step {hs : RxCtx} {ws : List (BitVec 64)} {cap p s y v W : Nat} {Ks : List DCtx}
    (ha : ArenaOk ws (nOf hs) cap) (hch : Chain s y Ks) (hK : ∀ K ∈ Ks, CtxOk hs ws p K)
    (hv : Cor hs ws p y v) (hW : 1 ≤ W) :
    ∃ c : DCf, c.Ok hs ws p s ∧ c.fr = ctxsFr Ks ∧ c.vl = ctxsVl Ks ++ [v] ∧
      c.w < ctxsW Ks + W := by
  cases Ks with
  | nil =>
    simp only [Chain] at hch; subst hch
    exact ⟨.done v, hv, rfl, rfl, by simp [DCf.w, ctxsW]; omega⟩
  | cons K Ks =>
    obtain ⟨hc, hch⟩ := hch
    obtain ⟨hx, hk, hfa⟩ := hK K (List.mem_cons_self ..)
    have hK' : ∀ K' ∈ Ks, CtxOk hs ws p K' := fun K' h => hK K' (List.mem_cons_of_mem _ h)
    have hfa' : AllCor hs ws p (K.done ++ [y]) (K.vals ++ [v]) :=
      hfa.append hv
    cases hr : K.rest with
    | nil =>
      refine ⟨.run Ks (.ready K.x (K.vals ++ [v])), ⟨hch, hK', hx, ?_, ?_⟩, ?_, ?_, ?_⟩
      · rw [hk]; simp
      · rw [hk, hr, hc]; exact hfa'
      · simp [DCf.fr, ctxsFr, DFoc.fr, DCtx.fr, hr]
      · simp [DCf.vl, ctxsVl, DFoc.vl]
      · simp [DCf.w, ctxsW, DFoc.w, DCtx.w, hr]; omega
    | cons r rest =>
      have hrn : r < nOf hs := by
        have := kids_lt (ha.nodes _ hx) (c := r) (by rw [hk, hr]; simp)
        omega
      refine ⟨.run (⟨K.x, K.done ++ [y], K.vals ++ [v], r, rest⟩ :: Ks) (.pend r),
        ⟨⟨rfl, hch⟩, ?_, hrn⟩, ?_, ?_, ?_⟩
      · intro K' hK'm
        rcases List.mem_cons.mp hK'm with rfl | h
        · exact ⟨hx, by rw [hk, hr, hc]; simp, hfa'⟩
        · exact hK' K' h
      · simp [DCf.fr, ctxsFr, DFoc.fr, DCtx.fr, hr]
      · simp [DCf.vl, ctxsVl, DFoc.vl]
      · simp [DCf.w, ctxsW, DFoc.w, DCtx.w, hr]; omega

theorem pow4_lt {y a b : Nat} (ha : a < y) (hb : b < y) : 1 + 4 ^ a + 4 ^ b < 4 ^ y := by
  have h1 : 4 ^ a ≤ 4 ^ (y - 1) := Nat.pow_le_pow_right (by omega) (by omega)
  have h2 : 4 ^ b ≤ 4 ^ (y - 1) := Nat.pow_le_pow_right (by omega) (by omega)
  have h3 : 4 ^ y = 4 * 4 ^ (y - 1) := by
    rw [← Nat.pow_succ']; congr 1; omega
  have h4 : 1 ≤ 4 ^ (y - 1) := Nat.one_le_pow _ _ (by omega)
  omega

/-- A pending internal node is expanded: phase 1, children pushed. -/
theorem expand_step {hs : RxCtx} {ws : List (BitVec 64)} {cap p s y c : Nat} {Ks : List DCtx}
    {rest : List Nat} (ha : ArenaOk ws (nOf hs) cap) (h : (DCf.run Ks (.pend y)).Ok hs ws p s)
    (hk : kids ws y = c :: rest) :
    (DCf.run (⟨y, [], [], c, rest⟩ :: Ks) (.pend c)).Ok hs ws p s ∧
      (DCf.run (⟨y, [], [], c, rest⟩ :: Ks) (.pend c)).fr =
        ctxsFr Ks ++ (y, 1) :: rest.reverse.map (fun r => (r, 0)) ++ [(c, 0)] ∧
      (DCf.run (⟨y, [], [], c, rest⟩ :: Ks) (.pend c)).vl = ctxsVl Ks ∧
      (DCf.run (⟨y, [], [], c, rest⟩ :: Ks) (.pend c)).w < (DCf.run Ks (.pend y)).w := by
  obtain ⟨hch, hK, hy⟩ := h
  have hok := ha.nodes y hy
  have hc : c < y := kids_lt hok (by rw [hk]; simp)
  refine ⟨⟨⟨rfl, hch⟩, fun K hKm => ?_,
      by have hy0 : y < nOf hs := hy; exact Nat.lt_trans hc hy0⟩, ?_, ?_, ?_⟩
  · rcases List.mem_cons.mp hKm with rfl | h
    · exact ⟨hy, by rw [hk]; rfl, trivial⟩
    · exact hK K h
  · simp [DCf.fr, ctxsFr, DFoc.fr, DCtx.fr]
  · simp [DCf.vl, ctxsVl, DFoc.vl]
  · simp only [DCf.w, ctxsW, DFoc.w, DCtx.w]
    rcases kids_shape hok with h0 | ⟨a, ha', hay⟩ | ⟨a, b, hab, hay, hby⟩
    · rw [h0] at hk; cases hk
    · rw [ha'] at hk; simp at hk; obtain ⟨rfl, rfl⟩ := hk
      have := pow4_lt hay hay
      simp only [List.map_nil, List.sum_nil]; generalize 4 ^ a = A at *; omega
    · rw [hab] at hk; simp at hk; obtain ⟨rfl, rfl⟩ := hk
      have := pow4_lt hay hby
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
      generalize 4 ^ a = A at *; generalize 4 ^ b = B at *; omega

theorem kids_length_le (ws : List (BitVec 64)) (x : Nat) : (kids ws x).length ≤ 2 := by
  unfold kids; split <;> (try split) <;> (try split) <;> simp

theorem kids_ne_tag {ws : List (BitVec 64)} {x : Nat} (h : kids ws x ≠ []) :
    3 ≤ wd ws (4 * x) ∧ wd ws (4 * x) ≤ 7 := by
  unfold kids at h
  split at h
  · omega
  split at h
  · omega
  split at h
  · omega
  exact absurd rfl h

/-! ## The stacks in memory -/

end

@[expose] public section

def FsMem (fss : List (BitVec 64)) (fr : List (Nat × Nat)) : Prop :=
  ∀ i, i < fr.length → wd fss (2 * i) = (fr.getD i (0, 0)).1 ∧
    wd fss (2 * i + 1) = (fr.getD i (0, 0)).2

def VsMem (vss : List (BitVec 64)) (vl : List Nat) : Prop :=
  ∀ i, i < vl.length → wd vss i = vl.getD i 0

/-- The loop state, apart from the heap. -/
def LoopSt (hs : RxCtx) (ws tbs dcs fss vss : List (BitVec 64)) (p s : Nat)
    (hs' : RxCtx) (ws' hts' tbs' dcs' fss' vss' : List (BitVec 64)) (c : DCf)
        (fsp vsp : Nat) : Prop :=
  Inv hs' ws' hts' ∧ Grows hs ws hs' ws' ∧ tbs'.length = tbs.length ∧ dcs'.length = dcs.length ∧
  fss'.length = fss.length ∧ vss'.length = vss.length ∧ CacheOk ws' (nOf hs') dcs' ∧
  c.Ok hs' ws' p s ∧ c.fr.length = fsp ∧ c.vl.length = vsp ∧ fsp ≤ kcapOf hs ∧ vsp ≤ kcapOf hs ∧
  FsMem fss' c.fr ∧ VsMem vss' c.vl

end

public section

theorem getD_append_len {α : Type} (F : List α) (e d : α) : (F ++ [e]).getD F.length d = e := by
  simp [List.getD_eq_getElem?_getD]

theorem getD_append_lt {α : Type} (F G : List α) (d : α) (i : Nat) (h : i < F.length) :
    (F ++ G).getD i d = F.getD i d := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left h]

theorem FsMem.left {fss : List (BitVec 64)} {F G : List (Nat × Nat)} (h : FsMem fss (F ++ G)) :
    FsMem fss F := fun i hi => by
  have := h i (by simp; omega)
  rwa [getD_append_lt _ _ _ _ hi] at this

theorem FsMem.top {fss : List (BitVec 64)} {F : List (Nat × Nat)} {e : Nat × Nat}
    (h : FsMem fss (F ++ [e])) : wd fss (2 * F.length) = e.1 ∧ wd fss (2 * F.length + 1) = e.2 := by
  have := h F.length (by simp)
  rwa [getD_append_len] at this

theorem FsMem.push {fss : List (BitVec 64)} {F : List (Nat × Nat)} (h : FsMem fss F)
    (hl : 2 * F.length + 1 < fss.length) (a b : BitVec 64) :
    FsMem ((fss.set (2 * F.length) a).set (2 * F.length + 1) b) (F ++ [(a.toNat, b.toNat)]) := by
  intro i hi
  simp only [List.length_append, List.length_cons, List.length_nil] at hi
  by_cases hiF : i < F.length
  · rw [getD_append_lt _ _ _ _ hiF, wd_set_ne _ _ _ _ (by omega), wd_set_ne _ _ _ _ (by omega),
      wd_set_ne _ _ _ _ (by omega), wd_set_ne _ _ _ _ (by omega)]
    exact h i hiF
  · have hi' : i = F.length := by omega
    subst hi'
    rw [getD_append_len, wd_set_ne _ _ _ _ (by omega), wd_set_eq _ _ _
        (by first | omega | (simp; omega)),
      wd_set_eq _ _ _ (by first | omega | (simp; omega))]
    exact ⟨rfl, rfl⟩

theorem FsMem.phase {fss : List (BitVec 64)} {F : List (Nat × Nat)} {y : Nat}
    (h : FsMem fss (F ++ [(y, 0)])) (hl : 2 * F.length + 1 < fss.length) :
    FsMem (fss.set (2 * F.length + 1) 1#64) (F ++ [(y, 1)]) := by
  intro i hi
  simp only [List.length_append, List.length_cons, List.length_nil] at hi
  by_cases hiF : i < F.length
  · rw [getD_append_lt _ _ _ _ hiF, wd_set_ne _ _ _ _ (by omega), wd_set_ne _ _ _ _ (by omega)]
    have := h i (by simp; omega)
    rwa [getD_append_lt _ _ _ _ hiF] at this
  · have hi' : i = F.length := by omega
    subst hi'
    rw [getD_append_len, wd_set_ne _ _ _ _ (by omega), wd_set_eq _ _ _ hl]
    exact ⟨(h.top).1, rfl⟩

theorem VsMem.left {vss : List (BitVec 64)} {V W : List Nat} (h : VsMem vss (V ++ W)) :
    VsMem vss V := fun i hi => by
  have := h i (by simp; omega)
  rwa [getD_append_lt _ _ _ _ hi] at this

theorem VsMem.push {vss : List (BitVec 64)} {V : List Nat} (h : VsMem vss V)
    (hl : V.length < vss.length) (v : BitVec 64) : VsMem (vss.set V.length v) (V ++ [v.toNat]) := by
  intro i hi
  simp only [List.length_append, List.length_cons, List.length_nil] at hi
  by_cases hiV : i < V.length
  · rw [getD_append_lt _ _ _ _ hiV, wd_set_ne _ _ _ _ (by omega)]; exact h i hiV
  · have hi' : i = V.length := by omega
    subst hi'
    rw [getD_append_len, wd_set_eq _ _ _ hl]

theorem VsMem.get {vss : List (BitVec 64)} {V W : List Nat} {v : Nat}
    (h : VsMem vss (V ++ v :: W)) :
    wd vss V.length = v := by
  have := h V.length (by simp)
  rw [this]; simp [List.getD_eq_getElem?_getD]

theorem getElem_getD0 (l : List (BitVec 64)) (i : Nat) (h : i < l.length) :
    l[i] = l.getD i 0#64 := by
  simp [List.getD_eq_getElem?_getD, h]

theorem toNat_getElem (l : List (BitVec 64)) (i : Nat) (h : i < l.length) :
    l[i].toNat = wd l i := by
  simp [wd, List.getD_eq_getElem?_getD, h]

theorem idx_top (j : BitVec 64) (h : 1 ≤ j.toNat) (h2 : j.toNat < 2 ^ 40) :
    (2#64 * (j - 1#64) * 8#64).toNat / 8 = 2 * (j.toNat - 1) := by
  bv_omega

theorem idx_top1 (j : BitVec 64) (h : 1 ≤ j.toNat) (h2 : j.toNat < 2 ^ 40) :
    ((2#64 * (j - 1#64) + 1#64) * 8#64).toNat / 8 = 2 * (j.toNat - 1) + 1 := by
  bv_omega

/-! ## Header updates -/

end

@[expose] public section

/-- The context after setting the `oom` flag. -/
abbrev withOom (cx : RxCtx) : RxCtx := { cx with h := { cx.h with oom := 1#64 } }

/-- The context after updating the fuel word. -/
abbrev withFuel (cx : RxCtx) (v : BitVec 64) : RxCtx := { cx with h := { cx.h with fuel := v } }

end

public section

theorem set_oom {hs : RxCtx} {ws hts : List (BitVec 64)} (hinv : Inv hs ws hts) :
    Inv (withOom hs) ws hts ∧ Grows hs ws (withOom hs) ws ∧ nOf (withOom hs) = nOf hs ∧
      oomOf (withOom hs) ≠ 0 :=
  ⟨⟨hinv.arena, hinv.htlen, hinv.hmask_lt, hinv.cmask_lt, hinv.tcap_lt, hinv.kcap_lt⟩,
    ⟨Nat.le_refl _, fun _ _ => rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      fun _ => by simp [oomOf]⟩, rfl, by simp [oomOf]⟩

theorem set_fuel {hs : RxCtx} {ws hts : List (BitVec 64)} (hinv : Inv hs ws hts) (v : BitVec 64) :
    Inv (withFuel hs v) ws hts ∧ Grows hs ws (withFuel hs v) ws ∧ nOf (withFuel hs v) = nOf hs ∧
      oomOf (withFuel hs v) = oomOf hs :=
  ⟨⟨hinv.arena, hinv.htlen, hinv.hmask_lt, hinv.cmask_lt, hinv.tcap_lt, hinv.kcap_lt⟩,
    ⟨Nat.le_refl _, fun _ _ => rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      id⟩, rfl, rfl⟩

theorem slot_guards {L c : Nat} (z : BitVec 64) (hz : z.toNat ≤ c) (hc : c < 2 ^ 40)
    (hL : L = 3 * (c + 1)) :
    (3#64 * z * 8#64).toNat / 8 < L ∧ ((3#64 * z + 1#64) * 8#64).toNat / 8 < L ∧
      ((3#64 * z + 2#64) * 8#64).toNat / 8 < L := by
  subst hL; refine ⟨?_, ?_, ?_⟩ <;> bv_omega

theorem idx4_0 (x : BitVec 64) (h : x.toNat < 2 ^ 40) : (4#64 * x * 8#64).toNat / 8 = 4 *
    x.toNat := by
  bv_omega
theorem idx4_1 (x : BitVec 64) (h : x.toNat < 2 ^ 40) :
    ((4#64 * x + 1#64) * 8#64).toNat / 8 = 4 * x.toNat + 1 := by
  bv_omega
theorem idx4_2 (x : BitVec 64) (h : x.toNat < 2 ^ 40) :
    ((4#64 * x + 2#64) * 8#64).toNat / 8 = 4 * x.toNat + 2 := by
  bv_omega
theorem idx4_3 (x : BitVec 64) (h : x.toNat < 2 ^ 40) :
    ((4#64 * x + 3#64) * 8#64).toNat / 8 = 4 * x.toNat + 3 := by
  bv_omega

theorem FsMem.expand2 {fss : List (BitVec 64)} {F : List (Nat × Nat)} {y : Nat} (a b : BitVec 64)
    {i0 i1 i2 i3 i4 : Nat} (h : FsMem fss (F ++ [(y, 0)])) (hl : 2 * F.length + 5 < fss.length)
    (e0 : i0 = 2 * F.length + 1) (e1 : i1 = 2 * F.length + 2) (e2 : i2 = 2 * F.length + 3)
    (e3 : i3 = 2 * F.length + 4) (e4 : i4 = 2 * F.length + 5) :
    FsMem (((((fss.set i0 1#64).set i1 b).set i2 0#64).set i3 a).set i4 0#64)
      (F ++ (y, 1) :: [b.toNat].reverse.map (fun r => (r, 0)) ++ [(a.toNat, 0)]) := by
  subst e0 e1 e2 e3 e4
  have h1 := h.phase (by omega)
  have h2 := h1.push (by simp; omega) b 0#64
  simp only [List.length_append, List.length_cons, List.length_nil] at h2
  have h3 := h2.push (by simp; omega) a 0#64
  simp only [List.length_append, List.length_cons, List.length_nil] at h3
  have e : 2 * (F.length + (0 + 1) + (0 + 1)) = 2 * F.length + 4 := by omega
  have e' : 2 * (F.length + (0 + 1)) = 2 * F.length + 2 := by omega
  rw [e, e'] at h3
  simpa using h3

theorem FsMem.expand1 {fss : List (BitVec 64)} {F : List (Nat × Nat)} {y : Nat} (a : BitVec 64)
    {i0 i1 i2 : Nat} (h : FsMem fss (F ++ [(y, 0)])) (hl : 2 * F.length + 3 < fss.length)
    (e0 : i0 = 2 * F.length + 1) (e1 : i1 = 2 * F.length + 2) (e2 : i2 = 2 * F.length + 3) :
    FsMem (((fss.set i0 1#64).set i1 a).set i2 0#64)
      (F ++ (y, 1) :: ([] : List Nat).reverse.map (fun r => (r, 0)) ++ [(a.toNat, 0)]) := by
  subst e0 e1 e2
  have h1 := h.phase (by omega)
  have h2 := h1.push (by simp; omega) a 0#64
  simp only [List.length_append, List.length_cons, List.length_nil] at h2
  have e' : 2 * (F.length + (0 + 1)) = 2 * F.length + 2 := by omega
  rw [e'] at h2
  simpa using h2

/-! ## The derivative rules, per tag -/

theorem oom_back {hs hs' : RxCtx} {ws ws' : List (BitVec 64)} (g : Grows hs ws hs' ws')
    (h : oomOf hs' = 0) :
    oomOf hs = 0 :=
  Decidable.byContradiction fun hne => g.oom hne h

theorem den_x {ws : List (BitVec 64)} {n cap x : Nat} (ha : ArenaOk ws n cap) (hx : x < n) :
    den ws x = nodeRE (wd ws (4 * x)) (wd ws (4 * x + 1)) (wd ws (4 * x + 2)) (den ws) :=
  den_of_record ws x (ha.nodes x hx)

theorem nul_iff {ws : List (BitVec 64)} {n cap a : Nat} (ha : ArenaOk ws n cap) (han : a < n) :
    wd ws (4 * a + 3) = 1 ↔ (den ws a).nullable = true := by
  have := (ha.nodes a han).nul
  cases h : (den ws a).nullable <;> simp_all

theorem cor_cat_nul {hs1 hs2 hs3 : RxCtx} {ws1 ws2 ws3 : List (BitVec 64)}
    {cap p x a b va vb k1 k2 : Nat}
    (ha1 : ArenaOk ws1 (nOf hs1) cap) (hx : x < nOf hs1) (ht : wd ws1 (4 * x) = 3)
    (ha : wd ws1 (4 * x + 1) = a) (hb : wd ws1 (4 * x + 2) = b) (hn : wd ws1 (4 * a + 3) = 1)
    (hca : Cor hs1 ws1 p a va) (hcb : Cor hs1 ws1 p b vb)
    (g12 : Grows hs1 ws1 hs2 ws2) (g23 : Grows hs2 ws2 hs3 ws3) (hk2 : k2 < nOf hs3)
    (h1 : oomOf hs2 = 0 → (den ws2 k1).Equiv (.cat (den ws1 va) (den ws1 b)))
    (h2 : oomOf hs3 = 0 → (den ws3 k2).Equiv (nodeRE 4 k1 vb (den ws2))) :
    Cor hs3 ws3 p x k2 := by
  have hn12 := g12.n_le; have hn23 := g23.n_le
  refine ⟨by omega, hk2, fun ho3 => ?_⟩
  have ho2 := oom_back g23 ho3
  have ho1 := oom_back g12 ho2
  rw [(g12.trans g23).den hx, den_x ha1 hx, ht, ha, hb, nodeRE_cat, RE.deriv,
    ite_t ((nul_iff ha1 hca.1).mp hn)]
  refine (h2 ho3).trans ?_
  rw [nodeRE_alt, g12.den hcb.2.1]
  exact RE.Equiv.alt ((h1 ho2).trans (RE.Equiv.cat (hca.2.2 ho1) (RE.Equiv.refl _))) (hcb.2.2 ho1)

theorem cor_cat {hs1 hs2 : RxCtx} {ws1 ws2 : List (BitVec 64)} {cap p x a b va k1 : Nat}
    (ha1 : ArenaOk ws1 (nOf hs1) cap) (hx : x < nOf hs1) (ht : wd ws1 (4 * x) = 3)
    (ha : wd ws1 (4 * x + 1) = a) (hb : wd ws1 (4 * x + 2) = b) (hn : ¬ wd ws1 (4 * a + 3) = 1)
    (hca : Cor hs1 ws1 p a va) (g12 : Grows hs1 ws1 hs2 ws2) (hk1 : k1 < nOf hs2)
    (h1 : oomOf hs2 = 0 → (den ws2 k1).Equiv (.cat (den ws1 va) (den ws1 b))) :
    Cor hs2 ws2 p x k1 := by
  have hn12 := g12.n_le
  refine ⟨by omega, hk1, fun ho2 => ?_⟩
  have ho1 := oom_back g12 ho2
  have hnf : (den ws1 a).nullable = false := by
    cases h : (den ws1 a).nullable
    · rfl
    · exact absurd ((nul_iff ha1 hca.1).mpr h) hn
  rw [g12.den hx, den_x ha1 hx, ht, ha, hb, nodeRE_cat, RE.deriv, hnf]
  exact (h1 ho2).trans (RE.Equiv.cat (hca.2.2 ho1) (RE.Equiv.refl _))

theorem cor_alt {hs1 hs2 : RxCtx} {ws1 ws2 : List (BitVec 64)} {cap p x a b va vb k1 : Nat}
    (ha1 : ArenaOk ws1 (nOf hs1) cap) (hx : x < nOf hs1) (ht : wd ws1 (4 * x) = 4)
    (ha : wd ws1 (4 * x + 1) = a) (hb : wd ws1 (4 * x + 2) = b)
    (hca : Cor hs1 ws1 p a va) (hcb : Cor hs1 ws1 p b vb) (g12 : Grows hs1 ws1 hs2 ws2)
    (hk1 : k1 < nOf hs2) (h1 : oomOf hs2 = 0 → (den ws2 k1).Equiv (nodeRE 4 va vb (den ws1))) :
    Cor hs2 ws2 p x k1 := by
  have hn12 := g12.n_le
  refine ⟨by omega, hk1, fun ho2 => ?_⟩
  have ho1 := oom_back g12 ho2
  rw [g12.den hx, den_x ha1 hx, ht, ha, hb, nodeRE_alt, RE.deriv]
  exact (h1 ho2).trans (RE.Equiv.alt (hca.2.2 ho1) (hcb.2.2 ho1))

theorem cor_inter {hs1 hs2 : RxCtx} {ws1 ws2 : List (BitVec 64)} {cap p x a b va vb k1 : Nat}
    (ha1 : ArenaOk ws1 (nOf hs1) cap) (hx : x < nOf hs1) (ht : wd ws1 (4 * x) = 5)
    (ha : wd ws1 (4 * x + 1) = a) (hb : wd ws1 (4 * x + 2) = b)
    (hca : Cor hs1 ws1 p a va) (hcb : Cor hs1 ws1 p b vb) (g12 : Grows hs1 ws1 hs2 ws2)
    (hk1 : k1 < nOf hs2) (h1 : oomOf hs2 = 0 → (den ws2 k1).Equiv
        (.inter (den ws1 va) (den ws1 vb))) :
    Cor hs2 ws2 p x k1 := by
  have hn12 := g12.n_le
  refine ⟨by omega, hk1, fun ho2 => ?_⟩
  have ho1 := oom_back g12 ho2
  rw [g12.den hx, den_x ha1 hx, ht, ha, hb, nodeRE_inter, RE.deriv]
  exact (h1 ho2).trans (RE.Equiv.inter (hca.2.2 ho1) (hcb.2.2 ho1))

theorem cor_compl {hs1 hs2 : RxCtx} {ws1 ws2 : List (BitVec 64)} {cap p x a va k1 : Nat}
    (ha1 : ArenaOk ws1 (nOf hs1) cap) (hx : x < nOf hs1) (ht : wd ws1 (4 * x) = 6)
    (ha : wd ws1 (4 * x + 1) = a) (hca : Cor hs1 ws1 p a va) (g12 : Grows hs1 ws1 hs2 ws2)
    (hk1 : k1 < nOf hs2) (h1 : oomOf hs2 = 0 → (den ws2 k1).Equiv (.compl (den ws1 va))) :
    Cor hs2 ws2 p x k1 := by
  have hn12 := g12.n_le
  refine ⟨by omega, hk1, fun ho2 => ?_⟩
  have ho1 := oom_back g12 ho2
  rw [g12.den hx, den_x ha1 hx, ht, ha, nodeRE_compl, RE.deriv]
  exact (h1 ho2).trans (RE.Equiv.compl (hca.2.2 ho1))

theorem cor_star {hs1 hs2 : RxCtx} {ws1 ws2 : List (BitVec 64)} {cap p x a va k1 : Nat}
    (ha1 : ArenaOk ws1 (nOf hs1) cap) (hx : x < nOf hs1) (ht : wd ws1 (4 * x) = 7)
    (ha : wd ws1 (4 * x + 1) = a) (hca : Cor hs1 ws1 p a va) (g12 : Grows hs1 ws1 hs2 ws2)
    (hk1 : k1 < nOf hs2) (h1 : oomOf hs2 = 0 → (den ws2 k1).Equiv (.cat (den ws1 va) (den ws1 x))) :
    Cor hs2 ws2 p x k1 := by
  have hn12 := g12.n_le
  refine ⟨by omega, hk1, fun ho2 => ?_⟩
  have ho1 := oom_back g12 ho2
  rw [g12.den hx]
  refine (h1 ho2).trans ?_
  conv => rhs; rw [den_x ha1 hx, ht, ha, nodeRE_star, RE.deriv]
  rw [den_x ha1 hx, ht, ha, nodeRE_star]
  exact RE.Equiv.cat (hca.2.2 ho1) (RE.Equiv.refl _)

theorem cor_leaf {hs : RxCtx} {ws : List (BitVec 64)} {cap p x d : Nat}
    (ha1 : ArenaOk ws (nOf hs) cap)
    (hx : x < nOf hs) (ht : wd ws (4 * x) ≤ 2)
    (hd : d = if wd ws (4 * x) = 2 ∧ wd ws (4 * x + 1) ≤ p ∧ p ≤ wd ws (4 * x + 2) then 1 else 0) :
    Cor hs ws p x d := by
  have hn2 := ha1.two_le
  refine ⟨hx, by split at hd <;> omega, fun _ => ?_⟩
  rw [den_x ha1 hx]
  have h0 := den_zero ha1
  have h1 := den_one ha1
  rcases (by omega : wd ws (4 * x) = 0 ∨ wd ws (4 * x) = 1 ∨ wd ws (4 * x) = 2) with e | e | e
  · rw [hd, e]; simp only [show ¬ (0 = 2) from by decide, false_and, ↓reduceIte, h0]
    exact RE.Equiv.refl _
  · rw [hd, e]; simp only [show ¬ (1 = 2) from by decide, false_and, ↓reduceIte, h0]
    exact RE.Equiv.refl _
  · rw [hd, e, nodeRE_range, RE.deriv]
    by_cases hr : wd ws (4 * x + 1) ≤ p ∧ p ≤ wd ws (4 * x + 2)
    · simp only [hr, and_self, ↓reduceIte, h1]; exact RE.Equiv.refl _
    · simp only [hr, and_false, ↓reduceIte, h0]; exact RE.Equiv.refl _

/-! ## The cache -/

theorem cache_hit {ws dcs : List (BitVec 64)} {n j x p : Nat} (hc : CacheOk ws n dcs)
    (hj : 3 * j + 2 < dcs.length) (hk : wd dcs (3 * j) = x + 1) (hp : wd dcs (3 * j + 1) = p)
    {hs : RxCtx} (hn : nOf hs = n) : Cor hs ws p x (wd dcs (3 * j + 2)) := by
  obtain ⟨h1, h2, h3⟩ := hc j hj (by omega)
  rw [hk, hp, Nat.add_sub_cancel] at *
  exact ⟨by omega, by omega, fun _ => h3⟩

theorem cache_write {hs : RxCtx} {ws dcs : List (BitVec 64)} {j x : Nat} {p d kx : BitVec 64}
    (hc : CacheOk ws (nOf hs) dcs) (hj : 3 * j + 2 < dcs.length) (hkx : kx.toNat = x + 1)
    (ho : oomOf hs = 0) (hd : Cor hs ws p.toNat x d.toNat) :
    CacheOk ws (nOf hs) (((dcs.set (3 * j) kx).set (3 * j + 1) p).set (3 * j + 2) d) := by
  intro i hi hne
  simp only [List.length_set] at hi
  by_cases hij : i = j
  · subst hij
    have w0 : wd (((dcs.set (3 * i) kx).set (3 * i + 1) p).set (3 * i + 2) d) (3 * i) = x + 1 := by
      rw [wd_set_ne _ _ _ _ (by omega), wd_set_ne _ _ _ _ (by omega), wd_set_eq _ _ _
          (by omega), hkx]
    have w1 : wd (((dcs.set (3 * i) kx).set (3 * i + 1) p).set (3 * i + 2) d) (3 * i + 1) =
        p.toNat := by
      rw [wd_set_ne _ _ _ _ (by omega), wd_set_eq _ _ _ (by simp; omega)]
    have w2 : wd (((dcs.set (3 * i) kx).set (3 * i + 1) p).set (3 * i + 2) d) (3 * i + 2) =
        d.toNat := by
      rw [wd_set_eq _ _ _ (by simp; omega)]
    rw [w0, w1, w2, Nat.add_sub_cancel]
    exact ⟨hd.1, hd.2.1, hd.2.2 ho⟩
  · have e : ∀ k, k < 3 → wd (((dcs.set (3 * j) kx).set (3 * j + 1) p).set (3 * j + 2)
        d) (3 * i + k)
        = wd dcs (3 * i + k) := fun k hk => by
      rw [wd_set_ne _ _ _ _ (by omega), wd_set_ne _ _ _ _ (by omega), wd_set_ne _ _ _ _ (by omega)]
    have e0 := e 0 (by omega); have e1 := e 1 (by omega); have e2 := e 2 (by omega)
    simp only [Nat.add_zero] at e0
    rw [e0] at hne ⊢; rw [e1, e2]
    exact hc i hi hne


theorem oom_of_h {cx : RxCtx} (h : cx.h.oom = 0) : oomOf cx = 0 := by
  simp [oomOf, h]

/-! ## Re-establishing the loop state -/

theorem wd_idx (l : List (BitVec 64)) (i j : Nat) (hij : i = j) : wd l i = wd l j := by rw [hij]

/-- After a value `v` for the focus node `y` has been pushed. -/
theorem ret_inv {hs : RxCtx} {ws tbs dcs fss vss : List (BitVec 64)} {p s : Nat}
    {hs2 : RxCtx} {ws2 hts2 tbs2 dcs2 fss2 vss2 : List (BitVec 64)} {Ks : List DCtx}
        {y W F V1 : Nat}
    (v : BitVec 64) (vss3 : List (BitVec 64))
    (hi : Inv hs2 ws2 hts2) (hg : Grows hs ws hs2 ws2) (h1 : tbs2.length = tbs.length)
    (h2 : dcs2.length = dcs.length) (h3 : fss2.length = fss.length) (h4 : vss2.length = vss.length)
    (hc : CacheOk ws2 (nOf hs2) dcs2) (hch : Chain s y Ks) (hK : ∀ K ∈ Ks, CtxOk hs2 ws2 p K)
    (hv : Cor hs2 ws2 p y v.toNat) (hfk : (ctxsFr Ks).length ≤ kcapOf hs)
    (hvk : (ctxsVl Ks).length + 1 ≤ kcapOf hs) (hvl : vss.length = kcapOf hs)
    (hfm : FsMem fss2 (ctxsFr Ks)) (hvm : VsMem vss2 (ctxsVl Ks)) (hW : 1 ≤ W)
    (hF : (ctxsFr Ks).length = F) (hV1 : (ctxsVl Ks).length + 1 = V1)
    (hvs3 : vss3 = vss2.set (ctxsVl Ks).length v) :
    ∃ c : DCf, LoopSt hs ws tbs dcs fss vss p s hs2 ws2 hts2 tbs2 dcs2 fss2 vss3 c F V1 ∧
      c.w < ctxsW Ks + W := by
  subst hF hV1 hvs3
  obtain ⟨c, hok, hfr, hvl', hw⟩ := ret_step hi.arena hch hK hv hW
  refine ⟨c, ⟨hi, hg, h1, h2, h3, by simp [h4], hc, hok, by rw [hfr], by rw [hvl']; simp, hfk, hvk,
    by rw [hfr]; exact hfm, by rw [hvl']; exact hvm.push (by omega) v⟩, hw⟩

end

end Deriv

end RegexC0
