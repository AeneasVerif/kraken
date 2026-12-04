module

public import RegexSpec.Basic
public import RegexC0.Ctx

/-!
# `RegexC0.Model`: what the C0 arena means

The C0 code keeps regex terms in an arena of `u64` words: node `i` is the four words
`4i .. 4i+3` = `tag, a, b, nullable`. This file gives the words a meaning, independent of any
C0 code:

* `den ws i : RE`: the term of node `i`. Children are read only if they are smaller than `i`,
  so `den` is total and depends only on the words of nodes `≤ i` (`den_congr`).
* `NodeOk ws i`: node `i` is well formed (tag `≤ 7`, children below `i`, the nullable word is
  `nullable (den ws i)`), and `ArenaOk ws n cap`: nodes `0 .. n-1` are, node 0 is `∅` and
  node 1 is `ε`.
* `nodeRE t a b d`: the term a record `(t, a, b)` denotes when the children denote `d a`, `d b`.
* `inRE xs k`: the regex of record `k` of the C0 input, records of three words `tag, a, b`.
* `Grows cx ws cx' ws'`: how a call may change the context `cx : RxCtx` and the arena `ws`:
  nodes are only appended, the configuration and the buffer pointers do not change, the `oom`
  flag is never cleared.
-/

set_option autoImplicit false

namespace RegexC0

open RegexSpec

@[expose] public section

/-- Word `j` of a word list, as a natural number (`0` past the end). -/
def wd (ws : List (BitVec 64)) (j : Nat) : Nat := (ws.getD j 0#64).toNat

/-- The term a record `(t, a, b)` denotes, given the terms `d` of the nodes it refers to.
For a range, `a` and `b` are the bounds; for `compl` and `star`, `b` is ignored. -/
def nodeRE (t a b : Nat) (d : Nat → RE) : RE :=
  match t with
  | 0 => .empty
  | 1 => .eps
  | 2 => .range a b
  | 3 => .cat (d a) (d b)
  | 4 => .alt (d a) (d b)
  | 5 => .inter (d a) (d b)
  | 6 => .compl (d a)
  | 7 => .star (d a)
  | _ => .empty

/-- The term of node `i` of the arena `ws` (four words per node). -/
def den (ws : List (BitVec 64)) (i : Nat) : RE :=
  nodeRE (wd ws (4 * i)) (wd ws (4 * i + 1)) (wd ws (4 * i + 2))
    fun j => if j < i then den ws j else .empty
termination_by i
decreasing_by assumption

/-- The regex of record `k` of the C0 input (three words per record). -/
def inRE (xs : List (BitVec 64)) (k : Nat) : RE :=
  nodeRE (wd xs (3 * k)) (wd xs (3 * k + 1)) (wd xs (3 * k + 2))
    fun j => if j < k then inRE xs j else .empty
termination_by k
decreasing_by assumption

/-- Node `i` is well formed. -/
structure NodeOk (ws : List (BitVec 64)) (i : Nat) : Prop where
  tag_le : wd ws (4 * i) ≤ 7
  bin : (wd ws (4 * i) = 3 ∨ wd ws (4 * i) = 4 ∨ wd ws (4 * i) = 5) →
    wd ws (4 * i + 1) < i ∧ wd ws (4 * i + 2) < i
  un : (wd ws (4 * i) = 6 ∨ wd ws (4 * i) = 7) → wd ws (4 * i + 1) < i
  nul : wd ws (4 * i + 3) = if (den ws i).nullable then 1 else 0

/-- The arena holds `n` well-formed nodes, out of room for `cap`. -/
structure ArenaOk (ws : List (BitVec 64)) (n cap : Nat) : Prop where
  len : ws.length = 4 * cap
  two_le : 2 ≤ n
  le_cap : n ≤ cap
  cap_lt : cap < 2 ^ 40
  tag0 : wd ws 0 = 0
  tag1 : wd ws 4 = 1
  nodes : ∀ i, i < n → NodeOk ws i

/-! ## The context -/

/-- Context fields as natural numbers. -/
def nOf (cx : RxCtx) : Nat := cx.h.n.toNat
def oomOf (cx : RxCtx) : Nat := cx.h.oom.toNat
def capOf (cx : RxCtx) : Nat := cx.h.cap.toNat
def hmaskOf (cx : RxCtx) : Nat := cx.h.hmask.toNat
def cmaskOf (cx : RxCtx) : Nat := cx.h.cmask.toNat
def tcapOf (cx : RxCtx) : Nat := cx.h.tcap.toNat
def kcapOf (cx : RxCtx) : Nat := cx.h.kcap.toNat

/-- The invariant of the context `cx`, the arena `ws` and the hash-consing table `hts`. The table
needs no invariant on its contents: the C0 code checks every hit against the arena. -/
structure Inv (cx : RxCtx) (ws hts : List (BitVec 64)) : Prop where
  arena : ArenaOk ws (nOf cx) (capOf cx)
  htlen : hts.length = hmaskOf cx + 1
  hmask_lt : hmaskOf cx < 2 ^ 40
  cmask_lt : cmaskOf cx < 2 ^ 40
  tcap_lt : tcapOf cx < 2 ^ 40
  kcap_lt : kcapOf cx < 2 ^ 40

/-- How a call may change the context and the arena. -/
structure Grows (cx : RxCtx) (ws : List (BitVec 64)) (cx' : RxCtx) (ws' : List (BitVec 64)) :
    Prop where
  n_le : nOf cx ≤ nOf cx'
  ext : ∀ j, j < 4 * nOf cx → ws'.getD j 0#64 = ws.getD j 0#64
  len : ws'.length = ws.length
  cap : cx'.h.cap = cx.h.cap
  hmask : cx'.h.hmask = cx.h.hmask
  cmask : cx'.h.cmask = cx.h.cmask
  tcap : cx'.h.tcap = cx.h.tcap
  kcap : cx'.h.kcap = cx.h.kcap
  ar : cx'.ar = cx.ar
  ht : cx'.ht = cx.ht
  tb : cx'.tb = cx.tb
  dc : cx'.dc = cx.dc
  fs : cx'.fs = cx.fs
  vs : cx'.vs = cx.vs
  oom : oomOf cx ≠ 0 → oomOf cx' ≠ 0

/-- The derivative cache: 3-word entries `(node + 1, p, value)`; every used entry names a node of
the arena and holds a correct derivative of it. -/
def CacheOk (ws : List (BitVec 64)) (n : Nat) (dcs : List (BitVec 64)) : Prop :=
  ∀ j, 3 * j + 2 < dcs.length → wd dcs (3 * j) ≠ 0 →
    wd dcs (3 * j) - 1 < n ∧ wd dcs (3 * j + 2) < n ∧
      (den ws (wd dcs (3 * j + 2))).Equiv ((den ws (wd dcs (3 * j) - 1)).deriv (wd dcs (3 * j + 1)))

end

/-! ## `den` -/

public theorem den_eq (ws : List (BitVec 64)) (i : Nat) :
    den ws i = nodeRE (wd ws (4 * i)) (wd ws (4 * i + 1)) (wd ws (4 * i + 2))
      (fun j => if j < i then den ws j else .empty) := by
  rw [den]

public theorem inRE_eq (xs : List (BitVec 64)) (k : Nat) :
    inRE xs k = nodeRE (wd xs (3 * k)) (wd xs (3 * k + 1)) (wd xs (3 * k + 2))
      (fun j => if j < k then inRE xs j else .empty) := by
  rw [inRE]

private theorem nodeRE_congr (t a b : Nat) (d d' : Nat → RE) (ha : d a = d' a) (hb : d b = d' b) :
    nodeRE t a b d = nodeRE t a b d' := by
  unfold nodeRE; split <;> simp [ha, hb]

/-- `den ws i` depends only on the words of nodes `0 .. i`. -/
public theorem den_congr (ws ws' : List (BitVec 64)) (i : Nat)
    (h : ∀ j, j < 4 * i + 4 → ws'.getD j 0#64 = ws.getD j 0#64) : den ws' i = den ws i := by
  induction i using Nat.strongRecOn with
  | _ i ih =>
    rw [den_eq ws' i, den_eq ws i]
    have hw : ∀ k, k < 3 → wd ws' (4 * i + k) = wd ws (4 * i + k) := fun k hk => by
      simp only [wd]; rw [h _ (by omega)]
    have h0 := hw 0 (by omega)
    have h1 := hw 1 (by omega)
    have h2 := hw 2 (by omega)
    simp only [Nat.add_zero] at h0
    rw [h0, h1, h2]
    apply nodeRE_congr <;>
    · split
      · rename_i hj; exact ih _ hj fun k hk => h k (by omega)
      · rfl

/-- The node a record denotes, once the record is in the arena with children below it. -/
public theorem den_of_record (ws : List (BitVec 64)) (i : Nat) (hok : NodeOk ws i) :
    den ws i = nodeRE (wd ws (4 * i)) (wd ws (4 * i + 1)) (wd ws (4 * i + 2)) (den ws) := by
  rw [den_eq]
  have ht := hok.tag_le
  unfold nodeRE
  split <;> (try rfl)
  all_goals first
    | (have := hok.bin (by omega); simp [this.1, this.2])
    | (have := hok.un (by omega); simp [this])

/-! ## `Grows` -/

public theorem Grows.refl (cx : RxCtx) (ws : List (BitVec 64)) : Grows cx ws cx ws :=
  ⟨Nat.le_refl _, fun _ _ => rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, id⟩

public theorem Grows.trans {cx cx' cx'' : RxCtx} {ws ws' ws'' : List (BitVec 64)}
    (h1 : Grows cx ws cx' ws') (h2 : Grows cx' ws' cx'' ws'') : Grows cx ws cx'' ws'' :=
  ⟨Nat.le_trans h1.n_le h2.n_le,
    fun j hj => (h2.ext j (by have := h1.n_le; omega)).trans (h1.ext j hj),
    h2.len.trans h1.len, h2.cap.trans h1.cap, h2.hmask.trans h1.hmask, h2.cmask.trans h1.cmask,
    h2.tcap.trans h1.tcap, h2.kcap.trans h1.kcap, h2.ar.trans h1.ar, h2.ht.trans h1.ht,
    h2.tb.trans h1.tb, h2.dc.trans h1.dc, h2.fs.trans h1.fs, h2.vs.trans h1.vs,
    fun h => h2.oom (h1.oom h)⟩

/-- Old nodes keep their terms. -/
public theorem Grows.den {cx cx' : RxCtx} {ws ws' : List (BitVec 64)} (h : Grows cx ws cx' ws')
    {i : Nat} (hi : i < nOf cx) : RegexC0.den ws' i = RegexC0.den ws i :=
  den_congr ws ws' i fun j hj => h.ext j (by omega)

public theorem Grows.capOf {cx cx' : RxCtx} {ws ws' : List (BitVec 64)}
    (h : Grows cx ws cx' ws') : capOf cx' = capOf cx := by simp only [RegexC0.capOf, h.cap]

public theorem Grows.hmaskOf {cx cx' : RxCtx} {ws ws' : List (BitVec 64)}
    (h : Grows cx ws cx' ws') : hmaskOf cx' = hmaskOf cx := by simp only [RegexC0.hmaskOf, h.hmask]

public theorem Grows.cmaskOf {cx cx' : RxCtx} {ws ws' : List (BitVec 64)}
    (h : Grows cx ws cx' ws') : cmaskOf cx' = cmaskOf cx := by simp only [RegexC0.cmaskOf, h.cmask]

public theorem Grows.tcapOf {cx cx' : RxCtx} {ws ws' : List (BitVec 64)}
    (h : Grows cx ws cx' ws') : tcapOf cx' = tcapOf cx := by simp only [RegexC0.tcapOf, h.tcap]

public theorem Grows.kcapOf {cx cx' : RxCtx} {ws ws' : List (BitVec 64)}
    (h : Grows cx ws cx' ws') : kcapOf cx' = kcapOf cx := by simp only [RegexC0.kcapOf, h.kcap]

/-- The cache stays correct as the arena grows. -/
public theorem CacheOk.grow {cx cx' : RxCtx} {ws ws' dcs : List (BitVec 64)}
    (h : Grows cx ws cx' ws') (hc : CacheOk ws (nOf cx) dcs) : CacheOk ws' (nOf cx') dcs := by
  intro j hj hk
  obtain ⟨hkey, hv, heq⟩ := hc j hj hk
  refine ⟨Nat.lt_of_lt_of_le hkey h.n_le, Nat.lt_of_lt_of_le hv h.n_le, ?_⟩
  rw [h.den hv, h.den hkey]
  exact heq

end RegexC0
