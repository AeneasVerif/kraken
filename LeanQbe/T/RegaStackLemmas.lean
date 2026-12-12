/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.RegaStack
public import LeanQbe.T.RegaLabClean
import LeanQbe.T.RegaLemmas1
import LeanQbe.T.RegaLemmas2
import LeanQbe.T.RegaLemmas4
import LeanQbe.T.RegaLemmas4Base
import LeanQbe.T.RegaLemmasRemat
import LeanQbe.T.Logic.MemLemmas

/-!
# Soundness & Label-Cleanliness of Stack-Argument Lowering (`LeanQbe.T.RegaStackLemmas`)

Verifies `LeanQbe.T.Rega.lowerFnStack` against `Target.FnSpecRoStack` (SLRO + owned-clobbered
native stack arguments) and proves structural label cleanliness / uniqueness:
* `stackArgsMem_to_exists_array64`, `stackArgsMem_iff_exists_array64`.
* `lowerFnStack_labOk`, `lowerFnStack_labelsUnique`, `lowerFnStack_label_mem`,
  `lowerFnStack_head_label`.
* `lowerFnStack_tables_ro_correct`, `lowerFnStack_tables_ro_correct_noStack`.
-/

set_option autoImplicit false

namespace LeanQbe.T
namespace Rega

open Std Std.ExtHashMap

local macro "peelO " h:ident " : " e:term " => " x:ident " at " t:ident : tactic =>
  `(tactic| (
    rcases $h:ident : $e with _ | $x:ident
    · rw [$h:ident] at $t:ident; cases $t:ident
    rw [$h:ident] at $t:ident; try dsimp only at $t:ident))
local macro "peelO2 " h:ident " : " e:term " => " a:ident b:ident " at " t:ident : tactic =>
  `(tactic| (
    rcases $h:ident : $e with _ | ⟨$a:ident, $b:ident⟩
    · rw [$h:ident] at $t:ident; cases $t:ident
    rw [$h:ident] at $t:ident; try dsimp only at $t:ident))
local macro "peelO4 " h:ident " : " e:term " => " a:ident b:ident c:ident d:ident
    " at " t:ident : tactic =>
  `(tactic| (
    rcases $h:ident : $e with _ | ⟨$a:ident, $b:ident, $c:ident, $d:ident⟩
    · rw [$h:ident] at $t:ident; cases $t:ident
    rw [$h:ident] at $t:ident; try dsimp only at $t:ident))
local macro "peelF " h:ident " at " t:ident : tactic =>
  `(tactic| (
    split at $t:ident; · cases $t:ident
    rename_i $h:ident
    simp only [Bool.not_eq_true', Bool.not_eq_false] at $h:ident))

/-! ## 1. `StackArgsMem` ↔ `∃ ws, StackWordsHold ∧ array64` -/

private theorem bv64_add_8_succ (base : BitVec 64) (si : Nat) :
    base + BitVec.ofNat 64 (8 * si) + 8 = base + BitVec.ofNat 64 (8 * (si + 1)) := by
  rw [BitVec.add_assoc, show (8 : BitVec 64) = BitVec.ofNat 64 8 from rfl,
    ← BitVec.ofNat_add, Nat.mul_succ]

/-- Extract a contiguous 64-bit word array satisfying `StackWordsHold` from `StackArgsMem`. -/
public theorem stackArgsMem_to_exists_array64 (I : Isa) (base : BitVec 64) :
    ∀ {ts : List Ty} {gs : List I.Reg} {vs : List I.VReg} {si : Nat}
      {locs : Tup (AbiLoc I.Reg I.VReg) ts} {args : Tup Val ts} {M : Mem 64},
      I.assignSigStack ts gs vs si = some locs → StackArgsMem base locs args M →
      ∃ ws : List (BitVec 64),
        StackWordsHold si ws locs args ∧ array64 (base + BitVec.ofNat 64 (8 * si)) ws M
  | [], _, _, _, (), (), _, _, hmem => ⟨[], rfl, hmem⟩
  | .bool :: ts, _ :: _, _, _, (_, _), (_, args), _, h, hmem => by
    obtain ⟨_, h', he⟩ := Option.map_eq_some_iff.mp h; obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
    exact stackArgsMem_to_exists_array64 I base (ts := ts) (args := args) h' hmem
  | .bool :: ts, [], _, _, (_, _), (_, args), _, h, hmem => by
    obtain ⟨_, h', he⟩ := Option.map_eq_some_iff.mp h; obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
    obtain ⟨m1, m2, hu, hd, ⟨w, hgw, hcell⟩, hrest⟩ := sep_iff.mp hmem
    obtain ⟨ws', hws', harr⟩ := stackArgsMem_to_exists_array64 I base (ts := ts) h' hrest
    exact ⟨w :: ws', ⟨rfl, hgw, hws'⟩, by
      rw [array64_cons, bv64_add_8_succ]; exact sep_iff.mpr ⟨m1, m2, hu, hd, hcell, harr⟩⟩
  | .bits _ :: ts, _ :: _, _, _, (_, _), (_, args), _, h, hmem
  | .float _ :: ts, _, _ :: _, _, (_, _), (_, args), _, h, hmem
  | .pair _ _ :: ts, _, _ :: _, _, (_, _), (_, args), _, h, hmem => by
    simp only [Isa.assignSigStack] at h; split at h
    · obtain ⟨_, h', he⟩ := Option.map_eq_some_iff.mp h; obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
      exact stackArgsMem_to_exists_array64 I base (ts := ts) (args := args) h' hmem
    · cases h
  | .bits _ :: ts, [], _, _, (_, _), (_, args), _, h, hmem => by
    simp only [Isa.assignSigStack] at h; split at h
    · obtain ⟨_, h', he⟩ := Option.map_eq_some_iff.mp h; obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
      obtain ⟨m1, m2, hu, hd, ⟨w, hgw, hcell⟩, hrest⟩ := sep_iff.mp hmem
      obtain ⟨ws', hws', harr⟩ := stackArgsMem_to_exists_array64 I base (ts := ts) h' hrest
      exact ⟨w :: ws', ⟨rfl, hgw, hws'⟩, by
        rw [array64_cons, bv64_add_8_succ]; exact sep_iff.mpr ⟨m1, m2, hu, hd, hcell, harr⟩⟩
    · cases h
  | .float _ :: _, _, [], _, _, _, _, h, _ | .pair _ _ :: _, _, [], _, _, _, _, h, _ => by
    simp [Isa.assignSigStack] at h

/-- Full equivalence between `StackArgsMem` and an existential `array64` satisfying
`StackWordsHold`. -/
public theorem stackArgsMem_iff_exists_array64 (I : Isa) (base : BitVec 64)
    {ts : List Ty} {gs : List I.Reg} {vs : List I.VReg} {si : Nat}
    {locs : Tup (AbiLoc I.Reg I.VReg) ts} {args : Tup Val ts} {M : Mem 64}
    (hal : I.assignSigStack ts gs vs si = some locs) :
    StackArgsMem base locs args M ↔
      ∃ ws : List (BitVec 64),
        StackWordsHold si ws locs args ∧ array64 (base + BitVec.ofNat 64 (8 * si)) ws M :=
  ⟨stackArgsMem_to_exists_array64 I base hal,
   fun ⟨_, hw, ha⟩ => stackArgsMem_of_array64 I base hal hw ha⟩

/-! ## 2. Frame-Bridging (`effExtStack`) & Separation-Logic Helpers -/

private def effExtStack (I : Isa) (h : I.Hints) (E : Ext) (tables : List CallTable)
    (k_in : Nat) : Ext :=
  { callees := [], exits := E.exits, hasStackAlloc := !(isZeroLeafStack I h E tables k_in) }
private theorem isZeroLeaf_effExtStack (I : Isa) (h : I.Hints) (E : Ext)
    (tables : List CallTable) (k_in : Nat) :
    isZeroLeaf I h.toLocalHints (effExtStack I h E tables k_in) [] =
      isZeroLeafStack I h E tables k_in := by
  cases hz : isZeroLeafStack I h E tables k_in with
  | false => simp [isZeroLeaf, effExtStack, hz]
  | true =>
    have hz' := hz; simp only [isZeroLeafStack, isZeroLeaf, Bool.and_eq_true] at hz'
    simp [isZeroLeaf, effExtStack, hz, Hints.toLocalHints_totalSlots, hz'.1.1.1.1.1.1.1,
      hz'.1.1.1.1.1.1.2]
private theorem effFrame_effExtStack (I : Isa) (h : I.Hints) (E : Ext) (tables : List CallTable)
    (k_in : Nat) :
    effFrame I h.toLocalHints (effExtStack I h E tables k_in) [] =
      effFrameStack I h E tables k_in := by
  simp only [effFrame, effFrameStack, isZeroLeaf_effExtStack, Hints.toLocalHints_totalSlots]
private theorem fnPrologueSave_effExtStack (I : Isa) (h : I.Hints) (E : Ext)
    (tables : List CallTable) (k_in : Nat) :
    fnPrologueSave I h.toLocalHints (effExtStack I h E tables k_in) [] =
      fnPrologueSaveStack I h E tables k_in := by
  simp only [fnPrologueSave, fnPrologueSaveStack, isZeroLeaf_effExtStack,
    Hints.toLocalHints_frameLocalSlots, Hints.toLocalHints_totalSlots]; rfl
private theorem fnRestoreEpilogue_effExtStack (I : Isa) (h : I.Hints) (E : Ext)
    (tables : List CallTable) (k_in : Nat) :
    fnRestoreEpilogue I h.toLocalHints (effExtStack I h E tables k_in) [] =
      fnRestoreEpilogueStack I h E tables k_in := by
  simp only [fnRestoreEpilogue, fnRestoreEpilogueStack, isZeroLeaf_effExtStack,
    Hints.toLocalHints_frameLocalSlots, Hints.toLocalHints_totalSlots]; rfl

private structure StackHyps (T : Target) (host : T.mach.Host) (hints : T.toIsa.Hints) (E : Ext)
    (Γ : Env) (s₀ : T.mach.MData) (n nX k_in : Nat) (bound : Sym → Nat) (tables : List CallTable)
    (ro : RoState) : Prop where
  frameStackOk : FrameStackOk T
  unique : T.LabelsUnique host
  spE : T.frameSpec.spEntry (T.mach.getGpr s₀ T.frame.sp)
  frame_le : effFrameStack T.toIsa hints E tables k_in ≤ n
  stack_bound : n + T.frame.raBytes + 8 * k_in ≤ 2 ^ 64
  saved_cs : ∀ r ∈ hints.saved, r ∈ T.frame.calleeSaved
  saved_nodup : hints.saved.Nodup
  callees : ∀ g as bs, (g, as, bs) ∈ E.callees →
    T.FnSpecRoStack host ro g (Γ g as bs) (bound g) nX ∧
      effFrameStack T.toIsa hints E tables k_in + T.frame.raBytes + bound g ≤ n
  exits : ∀ g, g ∈ E.exits → T.Defined host g ∧ nX ≤ n
  tablesOk : T.TablesOk host tables
  roAddrOk : T.RoAddrOk host ro

private theorem StackHyps.toBase {T : Target} {host : T.mach.Host} {hints : T.toIsa.Hints}
    {E : Ext} {Γ : Env} {s₀ : T.mach.MData} {n nX k_in : Nat} {bound : Sym → Nat}
    {tables : List CallTable} {ro : RoState}
    (hy : StackHyps T host hints E Γ s₀ n nX k_in bound tables ro) :
    Hyps T host hints.toLocalHints (effExtStack T.toIsa hints E tables k_in)
      Γ s₀ n nX bound [] ro where
  unique := hy.unique; spE := hy.spE
  frame_le := by rw [effFrame_effExtStack]; exact hy.frame_le
  frame_bound := by rw [effFrame_effExtStack]; have := hy.frame_le; have := hy.stack_bound; omega
  stack_bound := by have := hy.stack_bound; omega
  saved_cs := hy.saved_cs; saved_nodup := hy.saved_nodup
  callees := fun _ _ _ h => nomatch h; exits := hy.exits
  tablesOk := T.TablesOk_nil host; roAddrOk := hy.roAddrOk

private theorem region_array64_s : ∀ (k : Nat) {a : BitVec 64} {f : Mem 64},
    8 * k ≤ 2 ^ 64 → region a (8 * k) f → ∃ xs : List (BitVec 64), xs.length = k ∧ array64 a xs f
  | 0, _, _, _, h => ⟨[], rfl, by rw [Nat.mul_zero, region_zero] at h; exact h⟩
  | k + 1, a, f, hk, h => by
    have hcell : ∀ {a0 : BitVec 64} {g : Mem 64}, region a0 8 g → ∃ v, cell64 a0 v g := by
      rintro a0 _ ⟨bs, hl, rfl⟩
      refine ⟨BitVec.ofInt 64 (Int.ofBytes bs), ?_⟩; show (Int.toBytes 8 _).At a0 = _
      rw [← Int.toBytes_emod, show ((BitVec.ofInt 64 (Int.ofBytes bs)).toInt).take (8 * 8) =
        (Int.ofBytes bs).take (8 * 8) by grind, Int.toBytes_emod, ← hl, Int.toBytes_ofBytes_all bs]
    rw [Nat.mul_succ, Nat.add_comm, region_split (by omega)] at h
    have h' := sep_mono_r (Q' := fun g => ∃ xs : List (BitVec 64), xs.length = k ∧
        array64 (a + BitVec.ofNat 64 8) xs g) (fun _ => region_array64_s k (by omega))
      (sep_mono (P' := fun g => ∃ v, cell64 a v g) (fun _ => hcell) h)
    obtain ⟨v, h'⟩ := sep_ex_l.mp h'; obtain ⟨xs, h'⟩ := sep_ex_r.mp h'
    obtain ⟨hl, h'⟩ := sep_pure_r.mp h'
    exact ⟨v :: xs, by simp [hl], by rw [array64_cons]; exact h'⟩
private theorem array64_split_at (a : BitVec 64) (xs : List (BitVec 64)) {j : Nat}
    (hj : j < xs.length) :
    array64 a xs = (cell64 (a + BitVec.ofNat 64 (8 * j)) xs[j] ⋆
      (array64 a (xs.take j) ⋆ array64 (a + BitVec.ofNat 64 (8 * (j + 1))) (xs.drop (j + 1)))) := by
  have h1 := array64_splice_eq a (xs.take j) [xs[j]] (xs.drop (j + 1))
  rwa [List.append_assoc, List.singleton_append, ← List.drop_eq_getElem_cons hj,
    List.take_append_drop, List.length_take_of_le (Nat.le_of_lt hj), List.length_singleton,
    array64_single] at h1
private theorem region_array64_sep_s {k : Nat} {a : BitVec 64} {G : Mem 64 → Prop} {M : Mem 64}
    (hk : 8 * k ≤ 2 ^ 64) (h : (region a (8 * k) ⋆ G) M) :
    ∃ xs : List (BitVec 64), xs.length = k ∧ (array64 a xs ⋆ G) M := by
  obtain ⟨xs, h'⟩ := sep_ex_l.mp (sep_mono (fun _ => region_array64_s k hk) h)
  rw [sep_pure_l] at h'; exact ⟨xs, h'⟩
private theorem exitStack_split {T : Target} {sp : BitVec 64} {n k : Nat}
    (hn : n + T.frame.raBytes + 8 * k ≤ 2 ^ 64) :
    T.ExitStack sp n k =
      (T.Exit sp n ⋆ region (sp + BitVec.ofNat 64 T.frame.raBytes) (8 * k)) := by
  unfold Target.ExitStack Target.Exit
  rw [region_split hn, BitVec.ofNat_add, ← BitVec.add_assoc, BitVec.sub_add_cancel]

/-! ## 3. Label-Cleanliness & Label-Uniqueness for `lowerFnStack` -/

section Labels
variable {I : Isa}

local macro "peelPreL " hp:ident ip:ident st:ident " => " mc:ident st1:ident
    " at " hl:ident : tactic =>
  `(tactic| (
    unfold lowerExprStack at $hl:ident; dsimp only at $hl:ident
    peelO2 $hp:ident : stepPre I _ $ip:ident $st:ident => $mc:ident $st1:ident at $hl:ident))

private theorem ite_err_ok_s {α ε : Type} {b : Bool} {e : ε} {x : Except ε α} {y : α}
    (h : (if b then .error e else x) = .ok y) : x = .ok y := by cases b; exact h; cases h
private theorem loadInStackArgsGo_clean (hcl : LabelClean I) (h : I.Hints) (tmp : I.Reg) :
    ∀ (j count : Nat), NoLab I (loadInStackArgsGo I h tmp j count)
  | _, 0 => NoLab.nil
  | j, count + 1 => ((hcl.slotLd _ _).append (hcl.slotSt _ _)).append
      (loadInStackArgsGo_clean hcl h tmp (j + 1) count)
private theorem canonAbiCodeStack_clean (hcl : LabelClean I) :
    ∀ {ts : List Ty} (locs : Tup (AbiLoc I.Reg I.VReg) ts) (sk : List Bool),
      NoLab I (canonAbiCodeStack I locs sk)
  | [], (), _ => NoLab.nil
  | _ :: _, (.gpr _, ls), sk => by
    dsimp only [canonAbiCodeStack]
    refine NoLab.append ?_ (canonAbiCodeStack_clean hcl ls sk.tail)
    cases sk.headD false <;> first | exact hcl.canonAbi _ _ | exact NoLab.nil
  | _ :: _, (.vec _, ls), sk | _ :: _, (.stack _, ls), sk =>
    canonAbiCodeStack_clean hcl ls sk.tail
private theorem preCallVzero_clean_s (hcl : LabelClean I) (doVz : Bool) :
    NoLab I (I.frame.preCallVzero doVz) := by
  unfold FrameIsa.preCallVzero; cases doVz with
  | false => exact NoLab.nil
  | true => cases h : I.frame.preCallVzero? with
    | none => exact NoLab.nil | some vz => exact hcl.preCallVzero vz h
private theorem fnPrologueSaveStack_clean (hcl : LabelClean I) (h : I.Hints) (E : Ext)
    (tables : List CallTable) (k_in : Nat) : NoLab I (fnPrologueSaveStack I h E tables k_in) := by
  rw [← fnPrologueSave_effExtStack]
  exact fnPrologueSave_clean hcl h.toLocalHints (effExtStack I h E tables k_in) []

private theorem fuseJnzChoice_clean_s {h : I.Hints} {fn : Sym} {nl ipT ipE : Nat}
    {rs : List Ty} {st1 : SymState I} {t e : Expr VNat LNat rs} {ft : Option Nat}
    {emit : Bool → Sym → Option (List I.Directive × FlagMask)} {fwd : Trie Nat}
    (hem : ∀ inv l c cl, emit inv l = some (c, cl) → NoLab I c)
    {inv : Bool} {tgt : Option Nat} {br : List I.Directive} {stBr : SymState I}
    (hf : fuseJnzChoice I h fn nl ipT ipE st1 t e ft emit fwd = some (inv, tgt, br, stBr)) :
    NoLab I br := by
  have hArm : ∀ {inv0 ip0} {arm0 : Expr VNat LNat rs} {j b s},
      threadFusedArm I h fn ip0 st1 (emit inv0) arm0 fwd = some (j, b, s) → NoLab I b := by
    intro _ _ _ _ _ _ ha; unfold threadFusedArm at ha; split at ha
    · obtain ⟨⟨_, _⟩, h1, h2⟩ := Option.bind_eq_some_iff.mp ha; dsimp only at h2
      split at h2
      · simp only [Option.some.injEq, Prod.mk.injEq] at h2; rw [← h2.2.1]; exact hem _ _ _ _ h1
      · cases h2
    · cases ha
  dsimp only [fuseJnzChoice] at hf; obtain ⟨⟨_, _⟩, heNl, hm⟩ := Option.map_eq_some_iff.mp hf
  cases hfwd : threadFusedArm I h fn ipT st1 (emit false) t fwd <;>
    cases hinv : threadFusedArm I h fn ipE st1 (emit true) e fwd <;> rw [hfwd, hinv] at hm
  · cases hm; exact hem _ _ _ _ heNl
  · cases hm; exact hArm hinv
  · cases hm; exact hArm hfwd
  · dsimp only at hm; split at hm <;> (cases hm; first | exact hArm hinv | exact hArm hfwd)

private theorem jnzSetup_clean_s (hcl : LabelClean I) {h : I.Hints} {fn : Sym} {nl ipT ipE : Nat}
    {rs : List Ty} {st1 : SymState I} {t e : Expr VNat LNat rs} {ft : Option Nat} {cond : JnzCond I}
    {fwd : Trie Nat} {inv : Bool} {tgt : Option Nat} {br : List I.Directive} {stBr : SymState I}
    (hj : jnzSetup I h fn nl ipT ipE st1 t e ft cond fwd = some (inv, tgt, br, stBr)) :
    NoLab I br := by
  cases cond with
  | flag _ => cases hj; exact hcl.jcc _ _
  | gpr _ =>
    dsimp only [jnzSetup] at hj
    cases hfn : I.gpr.jnzGprInv? <;> rw [hfn] at hj
    · cases hj; exact hcl.jnzGpr _ _
    · exact fuseJnzChoice_clean_s (fun _ _ _ _ he => by
        rw [← (Prod.mk.inj (Option.some.inj he)).1]; exact hcl.jnzGprInv _ _ _ _ hfn) hj
  | slot _ =>
    dsimp only [jnzSetup] at hj; obtain ⟨⟨_, _⟩, hjbr, hc⟩ := Option.bind_eq_some_iff.mp hj
    dsimp only at hc; split at hc
    · simp only [Option.some.injEq, Prod.mk.injEq] at hc
      rw [← hc.2.2.1]; exact hcl.jnzMem _ _ _ _ _ hjbr
    · cases hc
  | cmpZero _ _ _ =>
    dsimp only [jnzSetup] at hj
    exact fuseJnzChoice_clean_s (fun _ _ _ _ he => hcl.cmpZeroJcc _ _ _ _ _ _ he) hj
  | cmpZeroMem _ _ _ _ _ =>
    dsimp only [jnzSetup] at hj; rcases orElse_eq_some hj with hj1 | hj2
    · exact fuseJnzChoice_clean_s (fun _ _ _ _ he =>
        let ⟨_, hf, he'⟩ := Option.bind_eq_some_iff.mp he
        hcl.cmpZeroMemJcc _ _ _ _ _ _ _ hf he') hj1
    · obtain ⟨⟨_, _⟩, hcm, he⟩ := Option.map_eq_some_iff.mp hj2; cases he
      exact (hcl.cmpMem _ _ _ _ _ _ _ hcm).append (hcl.jcc _ _)
  | cmpZeroMemZext _ _ _ _ _ _ _ _ =>
    dsimp only [jnzSetup] at hj; rcases orElse_eq_some hj with hj1 | hj2
    · exact fuseJnzChoice_clean_s (fun _ _ _ _ he =>
        let ⟨_, hf, he'⟩ := Option.bind_eq_some_iff.mp he
        hcl.cmpZeroMemZextIdxJcc _ _ _ _ _ _ _ _ _ _ hf he') hj1
    · obtain ⟨⟨_, _⟩, hcm, he⟩ := Option.map_eq_some_iff.mp hj2; cases he
      exact (hcl.cmpMemZextIdx _ _ _ _ _ _ _ _ _ _ hcm).append (hcl.jcc _ _)
  | cmpZeroFlag _ _ _ _ _ =>
    dsimp only [jnzSetup] at hj; obtain ⟨⟨_, _⟩, hop, he⟩ := Option.map_eq_some_iff.mp hj; cases he
    exact (hcl.op _ _ _ _ _ _ hop).append (hcl.jcc _ _)
  | testImm _ _ _ _ =>
    dsimp only [jnzSetup] at hj
    exact fuseJnzChoice_clean_s (fun _ _ _ _ he => hcl.testJcc _ _ _ _ _ _ _ he) hj

private theorem lowerTailStack_ok {I : Isa} {h : I.Hints} {E : Ext} {st : SymState I}
    {mc tail : List I.Directive} {ts : List Ty} {args : Tup (Arg VNat) ts}
    {locs : Tup (AbiReg I.Reg I.VReg) ts} {nv nl ip : Nat} {tables : List CallTable}
    {usesYmm : Bool} {k_in : Nat} {r : List I.Directive × Nat × Nat × Nat}
    (hl : lowerTailStack I h E st mc tail args locs nv nl ip tables usesYmm k_in = .ok r) :
    lowerTail I h.toLocalHints (effExtStack I h E tables k_in) st mc tail args locs nv nl ip
      [] usesYmm = .ok r := by
  unfold lowerTailStack at hl; dsimp only at hl
  peelO hat : abiTargets I args locs => tgts at hl
  peelO2 hsh : shuffle I h.toLocalHints.nslots h.toLocalHints.saved st tgts
    (h.toLocalHints.deadFlags.getD ip false) => sc st' at hl
  unfold lowerTail; rw [hat]; dsimp only; rw [hsh, fnRestoreEpilogue_effExtStack]; exact hl

mutual
private theorem lowerExprStack_labels_aux {h : I.Hints} {E : Ext} {tables : List CallTable}
    {usesYmm : Bool} {k_in : Nat} {fn : Sym} {rs : List Ty} :
    ∀ (e : Expr VNat LNat rs) {nv nl ip : Nat} {st : SymState I} {ft : Option Nat}
      {fwd : Trie Nat} {fwdTgts : Trie Bool} {spCur : Nat} {c : List I.Directive}
      {nv' nl' ip' : Nat},
    lowerExprStack I h E fn e nv nl ip st ft fwd fwdTgts tables usesYmm spCur k_in =
      .ok (c, nv', nl', ip') →
    nv ≤ nv' ∧ nl ≤ nl' ∧ (LabelClean I → LabOk I (lrange fn nl nl') c)
  | .let_ (ts := ts) op k, nv, _, ip, st, _, _, _, _, _, _, _, _, he => by
    peelPreL hpre ip st => mc st1 at he
    peelO2 hop : lowerOp I h.toLocalHints nv ip st1 op _ (h.toLocalHints.mulHiIps.getD ip false) =>
      c1 st2 at he
    obtain ⟨_, hr, rfl⟩ := prepend_ok he; obtain ⟨h1, h2, h3⟩ := lowerExprStack_labels_aux _ hr
    exact ⟨by omega, h2, fun hcl =>
      (h3 hcl).pre ((stepPre_clean hcl hpre).append (lowerOp_clean hcl hop))⟩
  | .roAddr sym k, nv, _, ip, st, _, _, _, _, _, _, _, _, he => by
    peelPreL hpre ip st => mc st1 at he
    peelO2 hro : lowerRoAddr I h.toLocalHints nv st1 sym => c1 st2 at he
    obtain ⟨_, hr, rfl⟩ := prepend_ok he; obtain ⟨h1, h2, h3⟩ := lowerExprStack_labels_aux (k nv) hr
    exact ⟨by omega, h2, fun hcl =>
      (h3 hcl).pre ((stepPre_clean hcl hpre).append (lowerRoAddr_clean hcl hro))⟩
  | .fnAddr _ _, _, _, _, _, _, _, _, _, _, _, _, _, he
  | .callInd _ _ _, _, _, _, _, _, _, _, _, _, _, _, _, he => by simp [lowerExprStack] at he
  | .load t a k, nv, _, ip, st, _, _, _, _, _, _, _, _, he => by
    peelPreL hpre ip st => mc st1 at he
    peelO2 hld : lowerLoad I h.toLocalHints nv ip st1 t a
      (loadSextNext I h.toLocalHints nv ip st1 t a (k nv)) => c1 st2 at he
    obtain ⟨_, hr, rfl⟩ := prepend_ok he; obtain ⟨h1, h2, h3⟩ := lowerExprStack_labels_aux (k nv) hr
    exact ⟨by omega, h2, fun hcl =>
      (h3 hcl).pre ((stepPre_clean hcl hpre).append (lowerLoad_clean hcl hld))⟩
  | .store (t := t) v a k, _, _, ip, st, _, _, _, _, _, _, _, _, he => by
    peelPreL hpre ip st => mc st1 at he
    peelO2 hst : lowerStore I st1 (h.toLocalHints.variant.getD ip .default) t v a => c1 st2 at he
    obtain ⟨_, hr, rfl⟩ := prepend_ok he; obtain ⟨h1, h2, h3⟩ := lowerExprStack_labels_aux k hr
    exact ⟨h1, h2, fun hcl =>
      (h3 hcl).pre ((stepPre_clean hcl hpre).append (lowerStore_clean hcl hst))⟩
  | .call (as := as) (bs := bs) _ args k _, nv, _, ip, st, _, _, _, _, _, _, _, _, he => by
    peelPreL hpre ip st => mc st1 at he; replace he := ite_err_ok_s he
    peelO ha : I.assignArgsStack as => aL at he; peelO hr0 : I.assignRets bs => rL at he
    peelO hat : abiTargetsStack I args aL => tgts at he
    peelO2 hsh : shuffle I h.toLocalHints.nslots h.toLocalHints.saved st1 tgts
      (h.toLocalHints.deadFlags.getD ip false) => sc st2 at he
    peelO hb : bindAbiParams I rL nv (afterCallStateStack I h.saved (I.stackArgCount as) st2) =>
      st4 at he
    obtain ⟨_, hr, rfl⟩ := prepend_ok he; obtain ⟨h1, h2, h3⟩ := lowerExprStack_labels_aux _ hr
    exact ⟨by omega, h2, fun hcl => (h3 hcl).pre (((((stepPre_clean hcl hpre).append
      (shuffle_clean hcl hsh)).append (canonAbiCodeStack_clean hcl _ _)).append
      (preCallVzero_clean_s hcl _)).append (hcl.call _))⟩
  | .callTable (as := as) (bs := bs) tbl idx args k, nv, _, ip, st, _, _, _, _, _, _, _, _, he => by
    peelPreL hpre ip st => mc st1 at he
    peelO hidxR : I.frame.callIdxReg? => idxReg at he; replace he := ite_err_ok_s he
    peelO ha : I.assignArgsStack as => aL at he; peelO hr0 : I.assignRets bs => rL at he
    peelO htsa : toSymArg I i32 idx => iSa at he
    peelO hat : abiTargetsStack I args aL => tgts at he
    peelO2 hsh : shuffle I h.toLocalHints.nslots h.toLocalHints.saved st1
      ((iSa, .gpr idxReg) :: tgts) (h.toLocalHints.deadFlags.getD ip false) => sc st2 at he
    peelO hb : bindAbiParams I rL nv (afterCallStateStack I h.saved (I.stackArgCount as) st2) =>
      st4 at he
    obtain ⟨_, hr, rfl⟩ := prepend_ok he; obtain ⟨h1, h2, h3⟩ := lowerExprStack_labels_aux _ hr
    refine ⟨by omega, h2, fun hcl => (h3 hcl).pre ((((((stepPre_clean hcl hpre).append
      (shuffle_clean hcl hsh)).append (canonAbiCodeStack_clean hcl _ _)).append ?_).append
      (preCallVzero_clean_s hcl _)).append (hcl.callTable idxReg tbl.name hidxR))⟩
    cases abiHeld I st2.regs st2.zeroExt32 i32 idxReg iSa <;>
      first | exact hcl.canonAbi i32 idxReg | exact NoLab.nil
  | .stackalloc size align (ts := ts) body k, nv, nl, ip, st, _, _, _, spCur, _, _, _, _, he => by
    peelPreL hpre ip st => mc st1 at he
    peelO hsp : I.frame.spOff? => spOffFn at he; replace he := ite_err_ok_s (ite_err_ok_s he)
    peelO hdst : h.toLocalHints.dest.find? nv => loc at he
    cases loc with | vec _ | flag _ | slot _ _ => cases he | gpr rd =>
    dsimp only at he; replace he := ite_err_ok_s he
    peelO hen : h.toLocalHints.entry.find? nl => en at he; replace he := ite_err_ok_s he
    peelO4 hb : lowerExprStack I h E fn (body nv nl) (nv + 1) (nl + 1) (ip + 1) _ (some nl)
      .empty .empty tables usesYmm (stackAlignUp spCur align + size) k_in => cb nv1 nl1 ip1 at he
    peelO hbb : buildEntryBaseZ I h.toLocalHints.nslots st1.vecWidths en.live en.liveZ
      { regs := [], slots := .empty, defs := st1.defs, vecWidths := st1.vecWidths } => baseSt at he
    peelO hbp : bindBlockParamsZ I h.toLocalHints.nslots ts en.ploc en.plocZ nv1 baseSt =>
      initSt at he
    obtain ⟨_, hr, rfl⟩ := prepend_ok he
    obtain ⟨a1, a2, a3⟩ := lowerExprStack_labels_aux (body nv nl) hb
    obtain ⟨b1, b2, b3⟩ := lowerExprStack_labels_aux _ hr
    exact ⟨by omega, by omega, fun hcl =>
      ((((a3 hcl).pre ((stepPre_clean hcl hpre).append (hcl.spOff spOffFn rd _ hsp))).append
        ((LabOk.single hcl _).mono fun _ hl => ⟨nl, Nat.le_refl _, Nat.lt_succ_self _, hl⟩)
        (fun _ ha hb' => lrange_disj ha hb' (Or.inr (Nat.le_refl _)))
        (fun _ h' => h'.elim (fun ha => lrange_mono ha (Nat.le_succ nl) (Nat.le_refl _))
          (fun hb' => lrange_mono hb' (Nat.le_refl _) a2))).append (b3 hcl)
        (fun _ ha hb' => lrange_disj ha hb' (Or.inl (Nat.le_refl _)))
        (fun _ h' => h'.elim (fun ha => lrange_mono ha (Nat.le_refl _) b2)
          (fun hb' => lrange_mono hb' (by omega) (Nat.le_refl _))))⟩
  | .jnz (.imm b) t e, _, _, ip, st, _, _, _, _, _, _, _, _, he => by
    peelPreL hpre ip st => mc st1 at he
    obtain ⟨_, hr, rfl⟩ := prepend_ok he; cases b <;> dsimp only [ite, dite] at hr <;> (
      obtain ⟨h1, h2, h3⟩ := lowerExprStack_labels_aux _ hr
      exact ⟨h1, h2, fun hcl => (h3 hcl).pre (stepPre_clean hcl hpre)⟩)
  | .jnz (.var cx) t e, nv, nl, ip, st, ft, fwd, fwdTgts, spCur, _, _, _, _, he => by
    peelPreL hpre ip st => mc st1 at he
    peelO hcd : findJnzCond I h.toLocalHints.nslots st1 cx => cond at he
    peelO4 hs : jnzSetup I h.toLocalHints fn nl (jnzIpT nv nl ip t e) (ip + 1) st1 t e ft cond
      fwd => inv tgt br stBr at he
    peelO4 he₁ : lowerExprStack I h E fn e nv (nl + 1) (ip + 1) stBr _ fwd fwdTgts tables usesYmm
      spCur k_in => ce nv1 nl1 ip1 at he
    peelO4 he₂ : lowerExprStack I h E fn t nv1 nl1 ip1 stBr _ fwd fwdTgts tables usesYmm spCur
      k_in => ct nv2 nl2 ip2 at he
    obtain ⟨_, hr, rfl⟩ := prepend_ok he
    obtain ⟨a1, a2, a3⟩ := lowerExprStack_labels_aux e he₁
    obtain ⟨b1, b2, b3⟩ := lowerExprStack_labels_aux t he₂
    cases inv <;> (
      obtain ⟨rfl, rfl, hc⟩ := finishJnz_ok hr
      exact ⟨by omega, by omega, fun hcl => (LabOk.jnz hcl (jnzSetup_clean_s hcl hs)
        ⟨Nat.lt_succ_self _, a2, b2⟩ (a3 hcl) (b3 hcl)
        (by rcases hc with h | h <;> simp [h])).pre (stepPre_clean hcl hpre)⟩)
  | .jump j args, _, _, ip, st, ft, fwd, _, _, _, _, _, _, he => by
    peelPreL hpre ip st => mc st1 at he
    peelO hen : h.toLocalHints.entry.find? j => en at he
    peelO hjt : jumpTargets I args en.ploc => argTgts at he; replace he := ite_err_ok_s he
    peelO2 hsh : shuffle I h.toLocalHints.nslots h.toLocalHints.saved st1 (en.live ++ argTgts)
      (h.toLocalHints.deadFlags.getD ip false) => sc st2 at he
    replace he := ite_err_ok_s he; cases he
    refine ⟨Nat.le_refl _, Nat.le_refl _, fun hcl =>
      LabOk.clean (((stepPre_clean hcl hpre).append (shuffle_clean hcl hsh)).append ?_)⟩
    cases ft == some (tgtLab fwd j) <;> first | exact hcl.jmp _ | exact NoLab.nil
  | .ret _, _, _, ip, st, _, _, _, _, _, _, _, _, he => by
    peelPreL hpre ip st => mc st1 at he; peelO har : I.assignRets rs => rL at he
    obtain ⟨rfl, rfl, h3⟩ := lowerTail_spec (lowerTailStack_ok he)
    exact ⟨Nat.le_refl _, Nat.le_refl _,
      fun hcl => LabOk.clean (h3 hcl (stepPre_clean hcl hpre) hcl.ret)⟩
  | .exit (as := as) _ _, _, _, ip, st, _, _, _, _, _, _, _, _, he => by
    peelPreL hpre ip st => mc st1 at he; peelO haa : I.assignArgs as => aL at he
    obtain ⟨rfl, rfl, h3⟩ := lowerTail_spec (lowerTailStack_ok (ite_err_ok_s he))
    exact ⟨Nat.le_refl _, Nat.le_refl _,
      fun hcl => LabOk.clean (h3 hcl (stepPre_clean hcl hpre) (hcl.exitJmp _))⟩
  | .hlt, _, _, _, _, _, _, _, _, _, _, _, _, he => by
    unfold lowerExprStack at he; cases he
    exact ⟨Nat.le_refl _, Nat.le_refl _, fun _ => LabOk.clean NoLab.nil⟩
  | .group (sig := sig) bodies k, nv, nl, ip, st, _, _, _, spCur, _, _, _, _, he => by
    unfold lowerExprStack at he; dsimp only at he
    peelO4 he₁ : lowerExprStack I h E fn (k (Tup.levels sig nl)) nv (nl + sig.length) ip st _ _ _
      tables usesYmm spCur k_in => ck nv1 nl1 ip1 at he
    obtain ⟨_, hr, rfl⟩ := prepend_ok he
    obtain ⟨a1, a2, a3⟩ := lowerExprStack_labels_aux _ he₁
    obtain ⟨b1, b2, b3⟩ := lowerBlocksStack_labels_aux _ hr
    exact ⟨by omega, by omega, fun hcl => (a3 hcl).append (b3 hcl a2)
      (fun _ h1 h2 => h2.elim (fun h2 => lrange_disj h1 h2 (Or.inr (Nat.le_refl _)))
        (fun h2 => lrange_disj h1 h2 (Or.inl (Nat.le_refl _))))
      (fun _ h => by rcases h with h | h | h <;> exact lrange_mono h (by omega) (by omega))⟩
termination_by structural e _ _ _ _ _ _ _ _ _ _ _ _ _ => e

private theorem lowerBlocksStack_labels_aux {h : I.Hints} {E : Ext} {tables : List CallTable}
    {usesYmm : Bool} {k_in : Nat} {fn : Sym} {rs : List Ty} :
    ∀ {sig : List (List Ty)} (bs : Blocks VNat LNat rs sig) {lid nv nl ip : Nat}
      {defs : Trie DefFact} {vw : Trie SlotWidth} {ft : Option Nat} {fwd : Trie Nat}
      {fwdTgts : Trie Bool} {spCur : Nat} {c : List I.Directive} {nv' nl' ip' : Nat},
    lowerBlocksStack I h E fn bs lid nv nl ip defs vw ft fwd fwdTgts tables usesYmm spCur k_in =
      .ok (c, nv', nl', ip') →
    nv ≤ nv' ∧ nl ≤ nl' ∧ (LabelClean I → lid + sig.length ≤ nl →
      LabOk I (fun l => lrange fn lid (lid + sig.length) l ∨ lrange fn nl nl' l) c)
  | _, .nil, _, _, _, _, _, _, _, _, _, _, _, _, _, _, he => by
    unfold lowerBlocksStack at he; cases he
    exact ⟨Nat.le_refl _, Nat.le_refl _, fun _ _ => LabOk.clean NoLab.nil⟩
  | _, .cons (ts := ts) (sig := sig) b bs, lid, nv, nl, ip, defs, vw, ft, fwd, fwdTgts, spCur,
      _, _, _, _, he => by
    unfold lowerBlocksStack at he; dsimp only at he
    have hlen : lid + (ts :: sig).length = (lid + 1) + sig.length := by simp; omega
    cases hfw : fwd.find? lid with
    | some _ =>
      rw [hfw] at he; dsimp only at he
      peelO hbt : blockTrampoline? I h.toLocalHints defs vw lid nv ip b => j' at he
      obtain ⟨b1, b2, b3⟩ := lowerBlocksStack_labels_aux bs (ite_err_ok_s he)
      refine ⟨by omega, b2, fun hcl hlid => ?_⟩; rw [hlen] at hlid ⊢
      exact (b3 hcl hlid).mono fun _ hl =>
        hl.imp (fun h => lrange_mono h (Nat.le_succ lid) (Nat.le_refl _)) id
    | none =>
      rw [hfw] at he; dsimp only at he
      peelO hen : h.toLocalHints.entry.find? lid => en at he; replace he := ite_err_ok_s he
      peelO hbb : buildEntryBaseZ I h.toLocalHints.nslots vw en.live en.liveZ
        { regs := [], slots := .empty, defs := defs, vecWidths := vw } => baseSt at he
      peelO hbp : bindBlockParamsZ I h.toLocalHints.nslots ts en.ploc en.plocZ nv baseSt =>
        initSt at he
      peelO4 he₁ : lowerExprStack I h E fn (b (Tup.levels ts nv)) (nv + ts.length) nl ip initSt
        (firstNonFwd fwd bs (lid + 1) ft) fwd fwdTgts tables usesYmm spCur k_in =>
        cb nv1 nl1 ip1 at he
      obtain ⟨_, hr, rfl⟩ := prepend_ok he
      obtain ⟨a1, a2, a3⟩ := lowerExprStack_labels_aux _ he₁
      obtain ⟨b1, b2, b3⟩ := lowerBlocksStack_labels_aux bs hr
      refine ⟨by omega, by omega, fun hcl hlid => ?_⟩; rw [hlen] at hlid ⊢
      refine ((LabOk.single hcl _).mono (S' := lrange fn lid (lid + 1))
        fun _ hl => ⟨lid, Nat.le_refl _, Nat.lt_succ_self _, hl⟩).append
        ((a3 hcl).append (b3 hcl (Nat.le_trans hlid a2))
          (fun _ h1 h2 => h2.elim (fun h2 => lrange_disj h1 h2 (Or.inr hlid))
            (fun h2 => lrange_disj h1 h2 (Or.inl (Nat.le_refl _)))) (fun _ h => h))
        (fun _ h1 h2 => by
          rcases h2 with h2 | h2 | h2 <;> exact lrange_disj h1 h2 (Or.inl (by omega)))
        (fun _ h => by rcases h with h | h | h | h
                       · exact Or.inl (lrange_mono h (Nat.le_refl _) (by omega))
                       · exact Or.inr (lrange_mono h (Nat.le_refl _) b2)
                       · exact Or.inl (lrange_mono h (Nat.le_succ lid) (Nat.le_refl _))
                       · exact Or.inr (lrange_mono h a2 (Nat.le_refl _)))
termination_by structural _ bs _ _ _ _ _ _ _ _ _ _ _ _ _ _ => bs
end
private theorem lowerExprStack_nv_le {h : I.Hints} {E : Ext} {tables : List CallTable}
    {usesYmm : Bool} {k_in : Nat} {fn : Sym} {rs : List Ty} {e : Expr VNat LNat rs}
    {nv nl ip : Nat} {st : SymState I} {ft : Option Nat} {fwd : Trie Nat} {fwdTgts : Trie Bool}
    {spCur : Nat} {c : List I.Directive} {nv' nl' ip' : Nat}
    (he : lowerExprStack I h E fn e nv nl ip st ft fwd fwdTgts tables usesYmm spCur k_in =
      .ok (c, nv', nl', ip')) : nv ≤ nv' ∧ nl ≤ nl' :=
  have hl := lowerExprStack_labels_aux e he; ⟨hl.1, hl.2.1⟩

/-- Structural `LabOk` invariant for `lowerFnStack`: all labels are pairwise distinct and equal to
`f.name` or `lname f.name j`. -/
public theorem lowerFnStack_labOk {hints : I.Hints} {E : Ext} {tables : List CallTable} {f : Fn}
    {code : List I.Directive} (hcl : LabelClean I)
    (hf : lowerFnStack I hints E f tables = .ok code) :
    LabOk I (fun l => l = f.name ∨ ∃ j, l = lname f.name j) code := by
  dsimp only [lowerFnStack] at hf; replace hf := ite_err_ok_s hf
  peelO haa : I.assignArgsStack f.as => argL at hf; peelO har : I.assignRets f.rs => retL at hf
  split at hf; · cases hf
  rename_i unpackCode huc
  peelO hb : bindAbiParamsStack I hints.outSlots hints.nslots argL 0
    { regs := [], slots := .empty, defs := .empty, vecWidths := .empty } => st0 at hf
  peelO4 hle : lowerExprStack I hints E f.name (f.body VNat LNat (Tup.levels f.as 0))
    f.as.length 0 0 st0 none .empty .empty tables (fnUsesYmm hints.toLocalHints f) 0
    (I.stackArgCount f.as) => c nv' nl' ip' at hf
  cases hf
  exact (LabOk.single hcl f.name).append
    (((lowerExprStack_labels_aux _ hle).2.2 hcl).pre
      ((fnPrologueSaveStack_clean hcl hints E tables (I.stackArgCount f.as)).append (by
        split at huc
        · cases huc; exact NoLab.nil
        · replace huc := ite_err_ok_s huc; peelO htmp : I.frame.callIdxReg? => tmp at huc
          cases huc; exact loadInStackArgsGo_clean hcl hints tmp 0 _)))
    (fun _ h1 ⟨_, _, _, e⟩ => lname_ne (e ▸ h1))
    (fun _ h => h.imp id fun ⟨j, _, _, e⟩ => ⟨j, e⟩)

/-- Labels of a function lowered by `lowerFnStack` are pairwise distinct. -/
public theorem lowerFnStack_labelsUnique {hints : I.Hints} {E : Ext} {tables : List CallTable}
    {f : Fn} {code : List I.Directive} (hcl : LabelClean I)
    (h : lowerFnStack I hints E f tables = .ok code) :
    ∀ (i j : Nat) l, code[i]? = some (I.frame.label l) →
      code[j]? = some (I.frame.label l) → i = j := (lowerFnStack_labOk hcl h).1

/-- Every label emitted by `lowerFnStack` is either `f.name` or `lname f.name j`. -/
public theorem lowerFnStack_label_mem {hints : I.Hints} {E : Ext} {tables : List CallTable}
    {f : Fn} {code : List I.Directive} (hcl : LabelClean I)
    (h : lowerFnStack I hints E f tables = .ok code)
    {l : Sym} (hm : I.frame.label l ∈ code) :
    l = f.name ∨ ∃ j, l = lname f.name j := (lowerFnStack_labOk hcl h).2 l hm

/-- Every successfully lowered `lowerFnStack` code list begins with `I.frame.label f.name`. -/
public theorem lowerFnStack_head_label {hints : I.Hints} {E : Ext} {tables : List CallTable}
    {f : Fn} {code : List I.Directive} (h : lowerFnStack I hints E f tables = .ok code) :
    code.head? = some (I.frame.label f.name) := by
  dsimp only [lowerFnStack] at h; replace h := ite_err_ok_s h
  peelO haa : I.assignArgsStack f.as => argL at h; peelO har : I.assignRets f.rs => retL at h
  split at h; · cases h
  peelO hb : bindAbiParamsStack I hints.outSlots hints.nslots argL 0
    { regs := [], slots := .empty, defs := .empty, vecWidths := .empty } => st0 at h
  split at h <;> (try cases h); rfl

end Labels

/-! ## 4. Function Entry & Incoming Stack-Argument Unpacking -/

section EntryStack
variable {T : Target} {host : T.mach.Host} {post : T.mach.State → Prop}
  {hints : T.toIsa.Hints} {E : Ext} {tables : List CallTable} {ro : RoState} {Γ : Env}
  {s₀ : T.mach.MData} {ra : T.mach.Addr} {n nX k_in : Nat} {Rf : Mem 64 → Prop}
  {bound : Sym → Nat}

local notation "hL" => hints.toLocalHints

private theorem assignSigStack_gpr {I : Isa} {t : Ty} {ts : List Ty} {gs : List I.Reg}
    {vs : List I.VReg} {si : Nat} {r : I.Reg} {ls : Tup (AbiLoc I.Reg I.VReg) ts}
    (h : I.assignSigStack (t :: ts) gs vs si = some (.gpr r, ls)) :
    ∃ gs', gs = r :: gs' ∧ I.assignSigStack ts gs' vs si = some ls ∧
      (t = .bool ∨ ∃ n ∈ I.frame.bitWidths, t = .bits n) := by
  cases t with
  | bool => cases gs with
    | nil => obtain ⟨_, _, he⟩ := Option.map_eq_some_iff.mp h; cases he
    | cons _ _ =>
      obtain ⟨_, hl, he⟩ := Option.map_eq_some_iff.mp h; cases he; exact ⟨_, rfl, hl, .inl rfl⟩
  | bits n => cases gs with
    | nil => dsimp only [Isa.assignSigStack] at h; split at h <;>
        first | cases h | (obtain ⟨_, _, he⟩ := Option.map_eq_some_iff.mp h; cases he)
    | cons _ _ =>
      dsimp only [Isa.assignSigStack] at h; split at h
      · rename_i hb; obtain ⟨_, hl, he⟩ := Option.map_eq_some_iff.mp h; cases he
        exact ⟨_, rfl, hl, .inr ⟨_, List.contains_iff_mem.mp hb, rfl⟩⟩
      · cases h
  | float _ | pair _ _ => cases vs <;> (dsimp only [Isa.assignSigStack] at h; try split at h) <;>
      first | cases h | (obtain ⟨_, _, hc⟩ := Option.map_eq_some_iff.mp h; cases hc)
private theorem assignSigStack_vec {I : Isa} {t : Ty} {ts : List Ty} {gs : List I.Reg}
    {vs : List I.VReg} {si : Nat} {v : I.VReg} {ls : Tup (AbiLoc I.Reg I.VReg) ts}
    (h : I.assignSigStack (t :: ts) gs vs si = some (.vec v, ls)) :
    ∃ vs', vs = v :: vs' ∧ I.assignSigStack ts gs vs' si = some ls ∧
      I.vec.isAbiVec t = true ∧ ((∃ f, t = .float f) ∨ (∃ a b, t = .pair a b)) := by
  cases t with
  | bool => cases gs <;> (obtain ⟨_, _, hc⟩ := Option.map_eq_some_iff.mp h; cases hc)
  | bits _ => cases gs <;> (dsimp only [Isa.assignSigStack] at h; split at h) <;>
      first | cases h | (obtain ⟨_, _, hc⟩ := Option.map_eq_some_iff.mp h; cases hc)
  | float f | pair a b => cases vs with | nil => cases h | cons _ _ =>
    dsimp only [Isa.assignSigStack] at h; split at h
    · rename_i hv; obtain ⟨_, hl, he⟩ := Option.map_eq_some_iff.mp h; cases he
      first | exact ⟨_, rfl, hl, hv, .inl ⟨f, rfl⟩⟩ | exact ⟨_, rfl, hl, hv, .inr ⟨a, b, rfl⟩⟩
    · cases h
private theorem assignSigStack_stack {I : Isa} {t : Ty} {ts : List Ty} {gs : List I.Reg}
    {vs : List I.VReg} {si j : Nat} {ls : Tup (AbiLoc I.Reg I.VReg) ts}
    (h : I.assignSigStack (t :: ts) gs vs si = some (.stack j, ls)) :
    gs = [] ∧ j = si ∧ I.assignSigStack ts [] vs (si + 1) = some ls ∧ ¬IsVecBankTy t := by
  cases t with
  | bool => cases gs with
    | nil => obtain ⟨_, hl, he⟩ := Option.map_eq_some_iff.mp h; cases he; exact ⟨rfl, rfl, hl, id⟩
    | cons _ _ => obtain ⟨_, _, hc⟩ := Option.map_eq_some_iff.mp h; cases hc
  | bits _ => cases gs with
    | nil =>
      dsimp only [Isa.assignSigStack] at h; split at h
      · obtain ⟨_, hl, he⟩ := Option.map_eq_some_iff.mp h; cases he; exact ⟨rfl, rfl, hl, id⟩
      · cases h
    | cons _ _ => dsimp only [Isa.assignSigStack] at h; split at h <;>
        first | cases h | (obtain ⟨_, _, hc⟩ := Option.map_eq_some_iff.mp h; cases hc)
  | float _ | pair _ _ => cases vs <;> (dsimp only [Isa.assignSigStack] at h; try split at h) <;>
      first | cases h | (obtain ⟨_, _, hc⟩ := Option.map_eq_some_iff.mp h; cases hc)
private def filterRegArgs {R V : Type} :
    {ts : List Ty} → Tup (AbiLoc R V) ts → Tup Val ts →
    (ts' : List Ty) × Tup (AbiReg R V) ts' × Tup Val ts'
  | [], (), () => ⟨[], (), ()⟩
  | t :: _, (.gpr r, ls), (v, vs) =>
    let ⟨ts', ls', vs'⟩ := filterRegArgs ls vs; ⟨t :: ts', (.gpr r, ls'), (v, vs')⟩
  | t :: _, (.vec r, ls), (v, vs) =>
    let ⟨ts', ls', vs'⟩ := filterRegArgs ls vs; ⟨t :: ts', (.vec r, ls'), (v, vs')⟩
  | _ :: _, (.stack _, ls), (_, vs) => filterRegArgs ls vs
private theorem filterRegArgs_toLoc {s : T.mach.MData} :
    ∀ {ts : List Ty} {locs : Tup (AbiLoc T.Reg T.VReg) ts} {xs : Tup Val ts},
    TRel (T.mach.AbiHolds s) (filterRegArgs locs xs).2.1 (filterRegArgs locs xs).2.2 →
    TRel (T.mach.AbiLocRegHolds s) locs xs
  | [], (), (), _ => .nil
  | _ :: _, (.gpr _, _), (_, _), .cons h1 h2 => .cons h1 (filterRegArgs_toLoc h2)
  | _ :: _, (.vec _, _), (_, _), .cons h1 h2 => .cons h1 (filterRegArgs_toLoc h2)
  | _ :: _, (.stack _, _), (_, _), h => .cons trivial (filterRegArgs_toLoc h)
private theorem filterRegArgs_ok {outSlots nslots : Nat} :
    ∀ {ts : List Ty} {gs : List T.Reg} {vs : List T.VReg} {si nv : Nat}
      {locs : Tup (AbiLoc T.Reg T.VReg) ts} {xs : Tup Val ts} {st st' : SymState T.toIsa},
    T.toIsa.assignSigStack ts gs vs si = some locs →
    TRel (T.mach.AbiLocRegHolds s₀) locs xs →
    bindAbiParamsStack T.toIsa outSlots nslots locs nv st = some st' →
    let ⟨ts', locs', xs'⟩ := filterRegArgs locs xs
    T.toIsa.assignSig ts' gs vs = some locs' ∧ TRel (T.mach.AbiHolds s₀) locs' xs' ∧
    ∀ nv0 st0, ∃ st1, bindAbiParams T.toIsa locs' nv0 st0 = some st1 ∧
      (∀ p ∈ st0.regs, p ∈ st1.regs) ∧
      ∀ s1 σ1 G nv1, (∀ p ∈ Tup.zip xs' (Tup.levels ts' nv0), p ∈ G) →
        Agree T G nv1 st1 s1 σ1 → TRel (T.mach.AbiHolds s1) locs' xs'
  | [], _, _, _, _, (), (), _, _, _, _, _ =>
    ⟨rfl, .nil, fun _ st0 => ⟨st0, rfl, fun _ h => h, fun _ _ _ _ _ _ => .nil⟩⟩
  | t :: ts, _, _, _, _, (.gpr r, ls), (x, xs), _, _, hal, .cons hr0 hr', hb => by
    obtain ⟨gs', rfl, hal', hty⟩ := assignSigStack_gpr hal
    dsimp only [bindAbiParamsStack] at hb; by_cases hg : isGprTy T.toIsa t = true
    · simp only [hg, ↓reduceIte] at hb
      obtain ⟨ih1, ih2, ih3⟩ := filterRegArgs_ok (ts := ts) hal' hr' hb
      dsimp only [filterRegArgs]; refine ⟨?_, .cons hr0 ih2, fun nv0 st0 => ?_⟩
      · rcases hty with rfl | ⟨w, hw, rfl⟩ <;> simp [Isa.assignSig, *]
      · obtain ⟨st1, hb1, hsub, hextr⟩ := ih3 (nv0 + 1) _
        refine ⟨st1, by simp only [bindAbiParams, hg, ↓reduceIte]; exact hb1,
          fun p hp => hsub p (List.mem_cons_of_mem _ hp), fun s1 σ1 G nv1 hG hA =>
            .cons ((hA.regs (.var nv0, .gprZ r) (hsub _ List.mem_cons_self)).2 t x
              (hG _ List.mem_cons_self))
              (hextr s1 σ1 G nv1 (fun p hp => hG p (List.mem_cons_of_mem _ hp)) hA)⟩
    · simp only [hg, Bool.false_eq_true, ↓reduceIte] at hb; cases hb
  | t :: ts, _, _, _, _, (.vec v, ls), (x, xs), _, _, hal, .cons hr0 hr', hb => by
    obtain ⟨vs', rfl, hal', hv, hft⟩ := assignSigStack_vec hal
    dsimp only [bindAbiParamsStack] at hb; obtain ⟨w, hw, hb'⟩ := Option.bind_eq_some_iff.mp hb
    obtain ⟨ih1, ih2, ih3⟩ := filterRegArgs_ok (ts := ts) hal' hr' hb'
    dsimp only [filterRegArgs]; refine ⟨?_, .cons hr0 ih2, fun nv0 st0 => ?_⟩
    · rcases hft with ⟨f, rfl⟩ | ⟨a, b, rfl⟩ <;> simp [Isa.assignSig, hv, ih1]
    · obtain ⟨st1, hb1, hsub, hextr⟩ := ih3 (nv0 + 1) _
      refine ⟨st1, by simp only [bindAbiParams, hw, Option.bind_some]; exact hb1,
        fun p hp => hsub p (List.mem_cons_of_mem _ hp), fun s1 σ1 G nv1 hG hA =>
          .cons (hA.regs (.var nv0, .vec v) (hsub _ List.mem_cons_self) t x
            (hG _ List.mem_cons_self)).2
            (hextr s1 σ1 G nv1 (fun p hp => hG p (List.mem_cons_of_mem _ hp)) hA)⟩
  | _ :: ts, _, _, _, _, (.stack _, ls), (_, xs), _, _, hal, .cons _ hr', hb => by
    obtain ⟨rfl, rfl, hal', _⟩ := assignSigStack_stack hal
    dsimp only [bindAbiParamsStack] at hb; split at hb
    · exact filterRegArgs_ok (ts := ts) hal' hr' hb
    · cases hb
private theorem loadInStackArgsGo_ok {tmp : T.Reg} {σ_in : List (BitVec 64)} {m : Mem 64}
    {RfRest : Mem 64 → Prop} (hfs : FrameStackOk T) (htmp : T.frame.callIdxReg? = some tmp)
    (hspOk : T.frameSpec.spOk (base T hL s₀)) :
    ∀ (count j k : Nat) (s : T.mach.MData) (σ : List (BitVec 64)),
    j + count ≤ hints.nslots → j + count = σ_in.length →
    Inv T hL s₀ ra n
      (array64 (T.mach.getGpr s₀ T.frame.sp + BitVec.ofNat 64 T.frame.raBytes) σ_in ⋆ RfRest)
      m s σ false →
    (∀ j' < j, σ[hints.outSlots + j']? = σ_in[j']?) →
    (loadInStackArgsGo T.toIsa hints tmp j count).IsInfixAt (T.mach.prog host) k →
    (∀ s' σ', Inv T hL s₀ ra n
        (array64 (T.mach.getGpr s₀ T.frame.sp + BitVec.ofNat 64 T.frame.raBytes) σ_in ⋆ RfRest)
        m s' σ' false →
      (∀ j' < j + count, σ'[hints.outSlots + j']? = σ_in[j']?) →
      T.mach.KeepsGpr s s' (tmp :: T.frame.scratch) →
      (∀ v, T.mach.getVec s' v = T.mach.getVec s v) →
      T.mach.Run host (k + (loadInStackArgsGo T.toIsa hints tmp j count).length) s' post) →
    T.mach.Run host k s post
  | 0, _, _, s, σ, _, _, hI, hprev, _, kont => by
    have hk := kont s σ hI (by simpa [Nat.add_zero] using hprev) (fun _ _ => rfl) (fun _ => rfl)
    rw [loadInStackArgsGo, List.length_nil, Nat.add_zero] at hk; exact hk
  | count + 1, j, k, s, σ, hbd, hlen, hI, hprev, hc, kont => by
    let b := base T hL s₀; let spIn := T.mach.getGpr s₀ T.frame.sp + BitVec.ofNat 64 T.frame.raBytes
    have hdisj := T.frameSpec.callIdxReg_disj htmp
    have htmpScr := hdisj.2.2.1; have htmpCs := hdisj.2.2.2.1; have htmpSp := hdisj.2.2.2.2.2
    obtain ⟨hσ, hsp, hcs, hmem, hsub, hnd, -⟩ := hI
    have hsp' : T.mach.getGpr s T.frame.sp = b := hsp; have hj_in : j < σ_in.length := by omega
    have hmem' : T.mach.mem s =⋆
        Eq m ⋆ (array64 b σ ⋆ Fr T hL s₀ ra n (array64 spIn σ_in ⋆ RfRest)) := hmem
    have haddr : b + BitVec.ofNat 64 (8 * T.toIsa.inArgSlot hints j) =
        spIn + BitVec.ofNat 64 (8 * j) := by
      simp only [b, spIn, base, frame, Isa.inArgSlot, Hints.toLocalHints_totalSlots]
      rw [Nat.mul_add, Nat.mul_div_cancel' (hfs hints.totalSlots), BitVec.ofNat_add,
        BitVec.ofNat_add, ← BitVec.add_assoc, ← BitVec.add_assoc, BitVec.sub_add_cancel]
    obtain ⟨hc12, hc3⟩ := (show ((T.frame.slotLd tmp (T.toIsa.inArgSlot hints j) ++
        T.frame.slotSt (hints.outSlots + j) tmp) ++
        loadInStackArgsGo T.toIsa hints tmp (j + 1) count).IsInfixAt _ k from hc).append
    obtain ⟨hc1, hc2⟩ := hc12.append
    refine T.frameSpec.slotLd_spec htmpScr (hsp' ▸ hspOk) (by
        have h1 := hmem'; unfold Fr at h1; rw [array64_split_at _ σ_in hj_in] at h1
        rw [hsp', haddr]; exact sep_cast h1 (by dsimp only [spIn, b]; ac_rfl) :
      T.mach.mem s =⋆ cell64 (T.mach.getGpr s T.frame.sp +
          BitVec.ofNat 64 (8 * T.toIsa.inArgSlot hints j)) σ_in[j] ⋆
        (Eq m ⋆ array64 b σ ⋆ csSaved T hL s₀ ra ⋆
          region (T.mach.getGpr s₀ T.frame.sp - BitVec.ofNat 64 n) (n - frame T hL) ⋆
          (array64 spIn (σ_in.take j) ⋆
            array64 (spIn + BitVec.ofNat 64 (8 * (j + 1))) (σ_in.drop (j + 1))) ⋆ RfRest))
      hc1 fun s1 ⟨hr1, hm1⟩ hfr1 => ?_
    have hsp1 : T.mach.getGpr s1 T.frame.sp = b := by
      rw [hfr1.1 _ (by simp [htmpSp.symm, T.frameSpec.sp_disj.1]), hsp']
    have hσlen : σ.length = hints.nslots + hints.outSlots := hσ
    have hidx : hints.outSlots + j < σ.length := by omega
    let Gst := array64 b (σ.take (hints.outSlots + j)) ⋆
      array64 (b + BitVec.ofNat 64 (8 * (hints.outSlots + j + 1)))
        (σ.drop (hints.outSlots + j + 1)) ⋆ Eq m ⋆ Fr T hL s₀ ra n (array64 spIn σ_in ⋆ RfRest)
    refine T.frameSpec.slotSt_spec htmpScr (hsp1 ▸ hspOk) (by
        rw [hm1, hsp1]; have h1 := hmem'; rw [array64_split_at _ σ hidx] at h1
        exact sep_mono (fun _ => cell64_region) (sep_cast h1 (by dsimp only [Gst]; ac_rfl) :
          (cell64 (b + BitVec.ofNat 64 (8 * (hints.outSlots + j))) σ[hints.outSlots + j] ⋆ Gst) _) :
      T.mach.mem s1 =⋆
        region (T.mach.getGpr s1 T.frame.sp + BitVec.ofNat 64 (8 * (hints.outSlots + j))) 8 ⋆ Gst)
      hc2 fun s2 hm2 hfr2 => ?_
    let σ1 := splice σ (hints.outSlots + j) 1 [σ_in[j]]
    have hI2 : Inv T hL s₀ ra n (array64 spIn σ_in ⋆ RfRest) m s2 σ1 false := by
      refine ⟨(length_splice (Nat.succ_le_of_lt hidx) rfl).trans hσ,
        by show T.mach.getGpr s2 T.frame.sp = b; rw [hfr2.1 _ T.frameSpec.sp_disj.1, hsp1],
        fun r hr hns => by
          rw [hfr2.1 r (cs_not_scratch hr),
            hfr1.1 r (by simp [show r ≠ tmp from fun e => htmpCs (e ▸ hr), cs_not_scratch hr])]
          exact hcs r hr hns, ?_, hsub, hnd, fun h => by cases h⟩
      change T.mach.mem s2 =⋆ Eq m ⋆ (array64 b σ1 ⋆ Fr T hL s₀ ra n _)
      have h1 := array64_splice_eq b (σ.take (hints.outSlots + j)) [σ_in[j]]
        (σ.drop (hints.outSlots + j + 1))
      rw [List.length_take_of_le (Nat.le_of_lt hidx), List.length_singleton, array64_single] at h1
      rw [hsp1] at hm2; rw [show array64 b σ1 = _ from h1, ← hr1]
      exact sep_cast hm2 (by dsimp only [Gst]; ac_rfl)
    refine loadInStackArgsGo_ok hfs htmp hspOk count (j + 1) _ s2 σ1 (by omega) (by omega) hI2
      (fun j' hj' => by
        have hw1 : ([σ_in[j]] : List (BitVec 64)).length = 1 := rfl
        by_cases he : j' = j
        · subst he
          have hg := getElem?_splice (σ := σ) (i := hints.outSlots + j') (k := 1) (ws := [σ_in[j']])
            (by omega) hw1 (hints.outSlots + j')
          simp only [Nat.lt_irrefl, ↓reduceIte, Nat.lt_succ_self, Nat.sub_self,
            List.getElem?_cons_zero] at hg
          rw [hg, List.getElem?_eq_getElem hj_in]
        · rw [getElem?_splice_disj (by omega) hw1 (Or.inl (by omega))]; exact hprev j' (by omega))
      (by simpa [List.length_append, Nat.add_assoc] using hc3) fun s' σ' hI' hprev' hk' hv' => ?_
    have hk := kont s' σ' hI' (by simpa [Nat.add_assoc, Nat.add_comm 1] using hprev')
      (fun r hr => by
        simp only [List.mem_cons, not_or] at hr
        rw [hk' r (by simp [hr.1, hr.2]), hfr2.1 r hr.2, hfr1.1 r (by simp [hr.1, hr.2])])
      (fun v => (hv' v).trans ((hfr2.2.1 v List.not_mem_nil).trans (hfr1.2.1 v List.not_mem_nil)))
    rwa [show k + (loadInStackArgsGo T.toIsa hints tmp j (count + 1)).length =
      k + (T.frame.slotLd tmp (T.toIsa.inArgSlot hints j)).length +
        (T.frame.slotSt (hints.outSlots + j) tmp).length +
        (loadInStackArgsGo T.toIsa hints tmp (j + 1) count).length by
      simp [loadInStackArgsGo, List.length_append]; omega] at hk
private theorem bindAbiParamsStack_memDefs {I : Isa} {outSlots nslots : Nat} :
    ∀ (ts : List Ty) (locs : Tup (AbiLoc I.Reg I.VReg) ts) (nv : Nat) (st st' : SymState I),
    bindAbiParamsStack I outSlots nslots locs nv st = some st' → st'.memDefs = st.memDefs
  | [], (), _, _, _, hb => by cases hb; rfl
  | _ :: ts, (.gpr _, ls), nv, _, st', hb | _ :: ts, (.stack _, ls), nv, _, st', hb => by
    dsimp only [bindAbiParamsStack] at hb; split at hb
    · have h := bindAbiParamsStack_memDefs ts ls (nv + 1) _ st' hb; exact h
    · cases hb
  | _ :: ts, (.vec _, ls), nv, _, st', hb => by
    dsimp only [bindAbiParamsStack] at hb; obtain ⟨_, _, hb'⟩ := Option.bind_eq_some_iff.mp hb
    have h := bindAbiParamsStack_memDefs ts ls (nv + 1) _ st' hb'; exact h
private theorem bindAbiParamsStack_aux {outSlots nslots : Nat} {s : T.mach.MData}
    {σ : List (BitVec 64)} :
    ∀ (ts : List Ty) (xs : Tup Val ts) (locs : Tup (AbiLoc T.Reg T.VReg) ts)
      (si : Nat) (ws : List (BitVec 64)) (G : VCtx) (nv : Nat) (st st' : SymState T.toIsa),
    st.subZext = .empty →
    bindAbiParamsStack T.toIsa outSlots nslots locs nv st = some st' →
    TRel (T.mach.AbiLocRegHolds s) locs xs →
    StackWordsHold si ws locs xs →
    (∀ d w, ws[d]? = some w → σ[outSlots + (si + d)]? = some w) →
    Agree T G nv st s σ →
    Agree T (Tup.zip xs (Tup.levels ts nv) ++ G) (nv + ts.length) st' s σ
  | [], (), (), _, _, _, _, _, _, _, hb, _, _, _, hA => by
    dsimp only [bindAbiParamsStack] at hb; cases hb; exact hA
  | t :: ts, (x, xs), (loc, locs), si, ws, G, nv, st, st', hsz, hb, .cons hr0 hr', hsw, hσw,
      hA => by
    have fin : ∀ si' ws' (st1 : SymState T.toIsa),
        bindAbiParamsStack T.toIsa outSlots nslots locs (nv + 1) st1 = some st' →
        st1.subZext = .empty → StackWordsHold si' ws' locs xs →
        (∀ d w, ws'[d]? = some w → σ[outSlots + (si' + d)]? = some w) →
        Agree T (⟨t, x, nv⟩ :: G) (nv + 1) st1 s σ →
        Agree T (Tup.zip (x, xs) (Tup.levels (t :: ts) nv) ++ G) (nv + (t :: ts).length) st' s σ :=
      fun si' ws' st1 hb1 hsz1 hsw1 hσw1 hA1 =>
        (bindAbiParamsStack_aux ts xs locs si' ws' (⟨t, x, nv⟩ :: G) (nv + 1) st1 st'
          hsz1 hb1 hr' hsw1 hσw1 hA1).congrG (fun _ => List.perm_middle.mem_iff) (by simp; omega)
    have hnsz : ∀ y m c1, st.subZext.find? y = some (m, c1) → SymArg.var nv ≠ .var y :=
      fun _ _ _ h => by rw [hsz] at h; cases h
    cases loc with
    | gpr r =>
      dsimp only [bindAbiParamsStack] at hb; split at hb
      · rename_i hg
        have hreg : RegLocOk T.mach (⟨t, x, nv⟩ :: G) s (.var nv) (.gprZ r) :=
          ⟨fun _ _ hm => mem_head_cases hA.ctx_lt hm (fun t v => GprHolds (T.mach.getGpr s r) t v)
             hr0.toGprHolds,
           fun _ _ hm => mem_head_cases hA.ctx_lt hm
             (fun t v => AbiGprHolds (T.mach.getGpr s r) t v) hr0⟩
        refine fin si ws _ hb hsz hsw hσw ((hA.bindSame x (not_vecBank_of_isGprTy hg)).pushRegZ
          (rl := .gprZ r) hreg (scope_nv nv) _ (fun q hq => by
            split at hq
            · rename_i ht32; have ht32' := tyEq_iff.mp ht32
              rcases List.mem_cons.mp hq with rfl | hq'
              · subst ht32'; rw [hr0.2, setWidth_32_64_val]
              · exact hA.zeroExt32_ok q (List.mem_filter.mp hq').1
            · exact hA.zeroExt32_ok q hq) hnsz)
      · cases hb
    | vec v =>
      dsimp only [bindAbiParamsStack] at hb; obtain ⟨w, hw, hb'⟩ := Option.bind_eq_some_iff.mp hb
      exact fin si ws _ hb' hsz hsw hσw ((hA.bindIns x hw).pushReg (rl := .vec v)
        (fun _ _ hm => mem_head_cases hA.ctx_lt hm
          (fun t0 v0 => t0.size ≤ SlotWidth.w512.bits ∧ VecHolds (T.mach.getVec s v) t0 v0)
          ⟨hr0.1, hr0⟩) (scope_nv nv) hnsz)
    | stack j =>
      dsimp only [bindAbiParamsStack] at hb; split at hb
      · rename_i hc; have hg : isGprTy T.toIsa t = true := (Bool.and_eq_true _ _ |>.mp hc).1
        cases ws with
        | nil => exact False.elim hsw
        | cons w ws' =>
          obtain ⟨rfl, hgw, hsw'⟩ := hsw; have hA1 := hA.bindSame x (not_vecBank_of_isGprTy hg)
          exact fin (j + 1) ws' _ hb hsz hsw'
            (fun d w' hd => by
              have h1 := hσw (d + 1) w' hd; rwa [show j + (d + 1) = j + 1 + d by omega] at h1)
            (hA1.setSlots (SlotsOk.insert (fun i se hi => ⟨hA1.slots i se hi, hA1.slots_lt i se hi⟩)
              (i := outSlots + j) (E := .gpr [.var nv])
              ⟨⟨w, by simpa only [Nat.add_zero] using hσw 0 w rfl, fun sa hsa => by
                  rw [List.mem_singleton] at hsa; subst hsa
                  exact fun _ _ hm => mem_head_cases hA.ctx_lt hm (fun t v => GprHolds w t v) hgw⟩,
                fun sa hsa => by
                  dsimp only [SlotEntry.sas] at hsa; rw [List.mem_singleton] at hsa; subst hsa
                  exact scope_nv nv⟩) fun _ _ _ h => by rw [hsz] at h; cases h)
      · cases hb
private theorem fn_entry_stack_ok {as : List Ty}
    (hy : StackHyps T host hints E Γ s₀ n nX (T.toIsa.stackArgCount as) bound tables ro)
    {args : Tup Val as} {m : Mem 64} {R : Mem 64 → Prop} {argLocs : Tup (AbiLoc T.Reg T.VReg) as}
    (hargs : T.ArgsInStack args s₀ argLocs) (hra : T.frameSpec.raReg s₀ ra)
    (hmem : T.mach.mem s₀ =⋆ Eq m ⋆ T.EntryStack (T.mach.getGpr s₀ T.frame.sp) ra n argLocs args ⋆
      (Eq ro.mem ⋆ R)) {unpackCode : List T.Directive}
    (huc : (T.toIsa.stackArgCount as = 0 ∧ unpackCode = []) ∨
      (T.toIsa.stackArgCount as ≠ 0 ∧ T.toIsa.stackArgCount as ≤ hints.nslots ∧ ∃ tmp,
        T.frame.callIdxReg? = some tmp ∧
          unpackCode = loadInStackArgs T.toIsa hints tmp (T.toIsa.stackArgCount as)))
    {st0 : SymState T.toIsa} (hb : bindAbiParamsStack T.toIsa hints.outSlots hints.nslots argLocs 0
      { regs := [], slots := .empty, defs := .empty, vecWidths := .empty } = some st0) {k : Nat}
    (hc : (fnPrologueSaveStack T.toIsa hints E tables (T.toIsa.stackArgCount as) ++
        unpackCode).IsInfixAt (T.mach.prog host) k)
    (kont : ∀ s' σ, Agree T (Tup.zip args (Tup.levels as 0)) as.length st0 s' σ →
      Inv T hL s₀ ra n (RfTop T hL s₀ (isZeroLeafStack T.toIsa hints E tables
          (T.toIsa.stackArgCount as))
        (Eq ro.mem ⋆ (region (T.mach.getGpr s₀ T.frame.sp + BitVec.ofNat 64 T.frame.raBytes)
          (8 * T.toIsa.stackArgCount as) ⋆ R)))
        m s' σ (isZeroLeafStack T.toIsa hints E tables (T.toIsa.stackArgCount as)) →
      T.mach.Run host (k + (fnPrologueSaveStack T.toIsa hints E tables
        (T.toIsa.stackArgCount as) ++ unpackCode).length) s' post) :
    T.mach.Run host k s₀ post := by
  obtain ⟨hal, htr⟩ := hargs
  let spIn := T.mach.getGpr s₀ T.frame.sp + BitVec.ofNat 64 T.frame.raBytes
  obtain ⟨m_s, m_r, hu, hd, hsm, hmr⟩ := sep_iff.mp (by
    unfold Target.EntryStack at hmem; exact sep_cast hmem (by ac_rfl) :
    (StackArgsMem _ argLocs args ⋆ (Eq m ⋆ T.Entry _ ra n ⋆ (Eq ro.mem ⋆ R))) _)
  obtain ⟨σ_in, hsw, harr⟩ := stackArgsMem_to_exists_array64 T.toIsa _ hal hsm
  have hσ_in_len : σ_in.length = T.toIsa.stackArgCount as :=
    (StackWordsHold_length hsw).trans (abiLocStackCount_assignSigStack T.toIsa hal)
  obtain ⟨hc1, hc2⟩ := hc.append; have hfr := filterRegArgs_ok (s₀ := s₀) hal htr hb
  rcases hfg : filterRegArgs argLocs args with ⟨ts', locs', xs'⟩
  rw [hfg] at hfr; obtain ⟨hal', htr', hb'⟩ := hfr; obtain ⟨st1, hb1, _, hextr⟩ := hb' 0 _
  rw [← fnPrologueSave_effExtStack] at hc1 hc2 kont
  refine fn_entry_ok hy.toBase ⟨locs', hal', htr'⟩ hra (by
      rw [Nat.mul_zero, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at harr
      exact sep_cast (sep_iff.mpr ⟨m_s, m_r, hu, hd, harr, hmr⟩) (by dsimp only [spIn]; ac_rfl) :
    T.mach.mem s₀ =⋆ Eq m ⋆ T.Entry (T.mach.getGpr s₀ T.frame.sp) ra n ⋆
      (array64 spIn σ_in ⋆ (Eq ro.mem ⋆ R))) hal' hb1 hc1 fun s1 σ1 hA1 hI1 => ?_
  rw [isZeroLeaf_effExtStack] at hI1; have htr1 := hextr s1 σ1 _ _ (fun _ h => h) hA1
  have hA0 : ∀ s σ, Agree T [] 0
      { regs := [], slots := .empty, defs := .empty, vecWidths := .empty } s σ := fun _ _ => by
    constructor <;> intros <;> first | exact scrOk_nil _ _ _ | trivial | simp_all [SubZextOk]
  rcases huc with ⟨hkz, rfl⟩ | ⟨hkz, hble, tmp, htmp, rfl⟩
  · have hσnil : σ_in = [] := List.eq_nil_of_length_eq_zero (hσ_in_len.trans hkz)
    have hA := bindAbiParamsStack_aux as args argLocs 0 σ_in [] 0 _ st0 rfl hb
      (filterRegArgs_toLoc (by rw [hfg]; exact htr1)) hsw
      (fun _ _ hd => by subst hσnil; cases hd) (hA0 s1 σ1)
    rw [List.append_nil, Nat.zero_add] at hA
    rw [show (array64 spIn σ_in ⋆ (Eq ro.mem ⋆ R)) =
        (Eq ro.mem ⋆ (region spIn (8 * T.toIsa.stackArgCount as) ⋆ R)) by
      rw [hσnil, hkz, Nat.mul_zero, array64_nil, region_zero, emp_sep, emp_sep]] at hI1
    simpa only [List.length_append, List.length_nil, Nat.add_zero] using kont s1 σ1 hA hI1
  · have hzl : isZeroLeafStack T.toIsa hints E tables (T.toIsa.stackArgCount as) = false := by
      cases h : isZeroLeafStack T.toIsa hints E tables (T.toIsa.stackArgCount as) with
      | false => rfl | true => simp [isZeroLeafStack, Nat.beq_eq] at h; exact absurd h.2 hkz
    rw [hzl] at hI1
    refine loadInStackArgsGo_ok hy.frameStackOk htmp (by
        simpa [base, frame, Hints.toLocalHints_totalSlots] using
          T.frameSpec.spOk_frame _ hints.totalSlots hy.spE)
      (T.toIsa.stackArgCount as) 0 _ s1 σ1 (by omega) (by omega)
      (hI1.reframe (Rf' := array64 spIn σ_in ⋆ (slabRegion T hL s₀ ⋆ (Eq ro.mem ⋆ R)))
        fun _ hM => by simp only [RfTop, Bool.false_eq_true, ↓reduceIte] at hM
                       exact sep_cast hM (by dsimp only [spIn]; ac_rfl))
      (fun _ h => by omega) hc2 fun s2 σ2 hI2 hσ2 hk2 hv2 => ?_
    have hdisj := T.frameSpec.callIdxReg_disj htmp
    have hA := bindAbiParamsStack_aux as args argLocs 0 σ_in [] 0 _ st0 rfl hb
      (filterRegArgs_toLoc (by rw [hfg]; exact trel_keep abiHolds_keep (fun r hr =>
        let hrA := abiGprs_sub hal' r hr
        hk2 r (by simp [show r ≠ tmp from fun e => hdisj.2.1 (e ▸ hrA),
          IsAbi.not_scratch (.inl hrA)])) hv2 htr1)) hsw
      (fun d w hd => by
        have := (List.getElem?_eq_some_iff.mp hd).1
        simpa [Nat.zero_add, hd] using hσ2 d (by omega)) (hA0 s2 σ2)
    rw [List.append_nil, Nat.zero_add] at hA
    have h8k : 8 * σ_in.length ≤ 2 ^ 64 := by have := hy.stack_bound; omega
    have := kont s2 σ2 hA (by
      rw [hzl]; refine hI2.reframe fun _ hM => ?_; simp only [RfTop, Bool.false_eq_true, ↓reduceIte]
      exact sep_cast (sep_mono (fun _ ha => hσ_in_len ▸ array64_toRegion _ σ_in _ h8k ha)
        (sep_cast hM (by dsimp only [spIn]; ac_rfl) : (array64 spIn σ_in ⋆
          (Eq m ⋆ slabRegion T hL s₀ ⋆ (Eq ro.mem ⋆ R))) _)) (by dsimp only [spIn]; ac_rfl))
    rwa [List.length_append, ← Nat.add_assoc] at this

end EntryStack

/-! ## 5. Outgoing Stack-Argument Calls (`callStack_ok`, `callTableStack_ok`) -/

section CallsStack
variable {T : Target} {host : T.mach.Host} {post : T.mach.State → Prop}
  {hints : T.toIsa.Hints} {E : Ext} {tables : List CallTable} {ro : RoState} {Γ : Env}
  {s₀ : T.mach.MData} {ra : T.mach.Addr} {n nX k_in : Nat} {Rf : Mem 64 → Prop}
  {bound : Sym → Nat} {rs : List Ty} {Q : Post rs} {X : XPost}

local notation "hL" => hints.toLocalHints
local notation "zlS" => isZeroLeafStack T.toIsa hints E tables k_in

private def filterRegCall {R V : Type} :
    {ts : List Ty} → Tup (AbiLoc R V) ts → Tup (Arg Val) ts → Tup (Arg VNat) ts →
    (ts' : List Ty) × Tup (AbiReg R V) ts' × Tup (Arg Val) ts' × Tup (Arg VNat) ts'
  | [], (), (), () => ⟨[], (), (), ()⟩
  | t :: _, (.gpr r, ls), (a₁, as₁), (a₂, as₂) =>
    let ⟨ts', ls', as₁', as₂'⟩ := filterRegCall ls as₁ as₂
    ⟨t :: ts', (.gpr r, ls'), (a₁, as₁'), (a₂, as₂')⟩
  | t :: _, (.vec r, ls), (a₁, as₁), (a₂, as₂) =>
    let ⟨ts', ls', as₁', as₂'⟩ := filterRegCall ls as₁ as₂
    ⟨t :: ts', (.vec r, ls'), (a₁, as₁'), (a₂, as₂')⟩
  | _ :: _, (.stack _, ls), (_, as₁), (_, as₂) => filterRegCall ls as₁ as₂
private theorem filterRegCall_ok {G : VCtx} :
    ∀ {ts : List Ty} {gs : List T.Reg} {vs : List T.VReg} {si : Nat}
      {locs : Tup (AbiLoc T.Reg T.VReg) ts} {args₁ : Tup (Arg Val) ts} {args₂ : Tup (Arg VNat) ts}
      {tgts : List (SymArg × T.toIsa.Loc)},
    T.toIsa.assignSigStack ts gs vs si = some locs → TRel (ArgRel G) args₁ args₂ →
    abiTargetsStack T.toIsa args₂ locs = some tgts →
    let ⟨ts', locs', args₁', args₂'⟩ := filterRegCall locs args₁ args₂
    T.toIsa.assignSig ts' gs vs = some locs' ∧ TRel (ArgRel G) args₁' args₂' ∧
    (∃ tgts', abiTargets T.toIsa args₂' locs' = some tgts' ∧ ∀ p ∈ tgts', p ∈ tgts) ∧
    (∀ R Z, canonAbiCodeStack T.toIsa locs (abiSkipsStack T.toIsa R Z args₂ locs) =
      canonAbiCode T.toIsa locs' (abiSkips T.toIsa R Z args₂' locs')) ∧
    (∀ s, TRel (T.mach.AbiHolds s) locs' (vals args₁') →
      TRel (T.mach.AbiLocRegHolds s) locs (vals args₁)) ∧
    (abiVecs128Ok ts = true → abiVecs128Ok ts' = true)
  | [], _, _, _, (), (), (), _, _, _, htg => by
    cases htg; exact ⟨rfl, .nil, ⟨[], rfl, fun _ h => h⟩, fun _ _ => rfl, fun _ _ => .nil, id⟩
  | t :: ts, _, _, _, (l, ls), (_, _), (a, _), _, ha, .cons h1 h2, htg => by
    dsimp only [abiTargetsStack] at htg
    peelO hsa : toSymArg T.toIsa t a => sa at htg
    peelO hr : abiTargetsStack T.toIsa _ ls => rest at htg; cases htg
    cases l with
    | gpr r =>
      obtain ⟨_, rfl, ha', hty⟩ := assignSigStack_gpr ha
      obtain ⟨ih1, ih2, ⟨tgts', htg', hsub⟩, ihc, iha, ihv⟩ := filterRegCall_ok (ts := ts) ha' h2 hr
      dsimp only [filterRegCall]
      refine ⟨by rcases hty with rfl | ⟨w, hw, rfl⟩ <;> simp [Isa.assignSig, *], .cons h1 ih2,
        ⟨(sa, .gpr r) :: tgts', by simp [abiTargets, hsa, htg'],
          fun p hp => List.mem_cons.mpr ((List.mem_cons.mp hp).imp id (hsub p))⟩,
        fun R Z => by simp [canonAbiCodeStack, canonAbiCode, abiSkipsStack, abiSkips, hsa, ihc R Z],
        fun s (.cons x1 x2) => .cons x1 (iha s x2),
        fun hv => by simp only [abiVecs128Ok, List.all_cons, Bool.and_eq_true] at hv ⊢
                     exact ⟨hv.1, ihv hv.2⟩⟩
    | vec v =>
      obtain ⟨_, rfl, ha', hv, hft⟩ := assignSigStack_vec ha
      obtain ⟨ih1, ih2, ⟨tgts', htg', hsub⟩, ihc, iha, ihv⟩ := filterRegCall_ok (ts := ts) ha' h2 hr
      dsimp only [filterRegCall]
      refine ⟨by rcases hft with ⟨f, rfl⟩ | ⟨a, b, rfl⟩ <;> simp [Isa.assignSig, hv, ih1],
        .cons h1 ih2,
        ⟨(sa, .vec v) :: tgts', by simp [abiTargets, hsa, htg'],
          fun p hp => List.mem_cons.mpr ((List.mem_cons.mp hp).imp id (hsub p))⟩,
        fun R Z => by simp [canonAbiCodeStack, canonAbiCode, abiSkipsStack, abiSkips, ihc R Z],
        fun s (.cons x1 x2) => .cons x1 (iha s x2),
        fun hv => by simp only [abiVecs128Ok, List.all_cons, Bool.and_eq_true] at hv ⊢
                     exact ⟨hv.1, ihv hv.2⟩⟩
    | stack _ =>
      obtain ⟨rfl, rfl, ha', _⟩ := assignSigStack_stack ha
      obtain ⟨ih1, ih2, ⟨tgts', htg', hsub⟩, ihc, iha, ihv⟩ := filterRegCall_ok (ts := ts) ha' h2 hr
      dsimp only [filterRegCall]
      refine ⟨ih1, ih2, ⟨tgts', htg', fun p hp => List.mem_cons_of_mem _ (hsub p hp)⟩,
        fun R Z => by simp [canonAbiCodeStack, abiSkipsStack, ihc R Z],
        fun s h => .cons trivial (iha s h),
        fun hv => ihv ((by simpa [abiVecs128Ok] using hv : _ ∧ _).2)⟩
private theorem stackWordsHold_of_targets {G : VCtx} {s : T.mach.MData} {σ : List (BitVec 64)} :
    ∀ {ts : List Ty} {gs : List T.Reg} {vs : List T.VReg} {si : Nat}
      {args₁ : Tup (Arg Val) ts} {args : Tup (Arg VNat) ts}
      {locs : Tup (AbiLoc T.Reg T.VReg) ts} {tgts : List (SymArg × T.toIsa.Loc)},
    T.toIsa.assignSigStack ts gs vs si = some locs →
    TRel (ArgRel G) args₁ args → abiTargetsStack T.toIsa args locs = some tgts →
    (∀ p ∈ tgts, LocOk T.mach G s σ p.1 p.2) → si + abiLocStackCount locs ≤ σ.length →
    StackWordsHold si ((σ.drop si).take (abiLocStackCount locs)) locs (vals args₁)
  | [], _, _, _, (), (), (), _, _, _, _, _, _ => by simp [StackWordsHold, abiLocStackCount]
  | t :: ts, _, _, si, (_, _), (a, as), (l, ls), _, ha, .cons h1 h2, htg, hok, hle => by
    dsimp only [abiTargetsStack] at htg
    peelO hsa : toSymArg T.toIsa t a => sa at htg
    peelO hr : abiTargetsStack T.toIsa as ls => rest at htg; cases htg
    have hok' := fun p hp => hok p (List.mem_cons_of_mem _ hp)
    cases l with
    | gpr _ =>
      obtain ⟨_, rfl, ha', _⟩ := assignSigStack_gpr ha
      exact stackWordsHold_of_targets (ts := ts) ha' h2 hr hok' hle
    | vec _ =>
      obtain ⟨_, rfl, ha', _, _⟩ := assignSigStack_vec ha
      exact stackWordsHold_of_targets (ts := ts) ha' h2 hr hok' hle
    | stack j =>
      obtain ⟨rfl, hj, ha', hnv⟩ := assignSigStack_stack ha; subst j
      have hsi : si < σ.length := by simp [abiLocStackCount] at hle; omega
      rcases locVal_of_locOk h1 hsa (hok _ List.mem_cons_self) with ⟨_, hvty⟩ | ⟨_, _, hσx, hgx⟩
      · exact absurd hvty hnv
      · rw [List.getElem?_eq_getElem hsi] at hσx; cases hσx
        rw [abiLocStackCount, List.drop_eq_getElem_cons hsi, List.take_succ_cons]
        exact ⟨rfl, hgx, stackWordsHold_of_targets (ts := ts) ha' h2 hr hok' (by
          simp [abiLocStackCount] at hle; omega)⟩
private theorem vzero_abi_ok_s {usesYmm : Bool} {ts ts' : List Ty}
    {locs : Tup (AbiReg T.Reg T.VReg) ts'} {xs : Tup Val ts'} {k : Nat} {s : T.mach.MData}
    (hv128 : abiVecs128Ok ts = true → abiVecs128Ok ts' = true)
    (hc : (T.frame.preCallVzero (usesYmm && abiVecs128Ok ts)).IsInfixAt (T.mach.prog host) k)
    (hab : TRel (T.mach.AbiHolds s) locs xs)
    (kont : ∀ s', TRel (T.mach.AbiHolds s') locs xs →
      (∀ r, T.mach.getGpr s' r = T.mach.getGpr s r) → T.mach.mem s' = T.mach.mem s →
      T.mach.Run host (k + (T.frame.preCallVzero (usesYmm && abiVecs128Ok ts)).length) s' post) :
    T.mach.Run host k s post := by
  have hkeep : ∀ {s' : T.mach.MData} {ts0 : List Ty} {ls0 : Tup (AbiReg T.Reg T.VReg) ts0}
      {xs0 : Tup Val ts0}, (∀ r, T.mach.getGpr s' r = T.mach.getGpr s r) →
      (∀ vr, (T.mach.getVec s' vr).setWidth 128 = (T.mach.getVec s vr).setWidth 128) →
      abiVecs128Ok ts0 = true → TRel (T.mach.AbiHolds s) ls0 xs0 →
      TRel (T.mach.AbiHolds s') ls0 xs0 := by
    intro s' ts0 ls0 xs0 hkg hlow h128 h; induction h with
    | nil => exact .nil
    | @cons t _ l _ _ _ h1 _ ih =>
      simp only [abiVecs128Ok, List.all_cons, Bool.and_eq_true, Nat.ble_eq] at h128
      refine .cons ?_ (ih h128.2)
      cases l with
      | gpr r => dsimp only [Machine.AbiHolds] at h1 ⊢; rwa [hkg r]
      | vec vr =>
        have hsw : ∀ bv : BitVec 512, bv.setWidth t.size = (bv.setWidth 128).setWidth t.size :=
          fun bv => BitVec.eq_of_getLsbD_eq fun i hi => by simp [hi, show (i : Nat) < 128 by omega]
        exact ⟨h1.1, by rw [hsw (T.mach.getVec s' vr), hlow vr, ← hsw (T.mach.getVec s vr), h1.2]⟩
  dsimp only [FrameIsa.preCallVzero] at hc kont
  cases hdo : usesYmm && abiVecs128Ok ts with
  | false =>
    simpa only [hdo, Bool.false_eq_true, ↓reduceIte, List.length_nil, Nat.add_zero] using
      kont s hab (fun _ => rfl) rfl
  | true =>
    have h128 : abiVecs128Ok ts' = true := hv128 ((Bool.and_eq_true _ _).mp hdo).2
    cases hvz : T.frame.preCallVzero? with
    | none =>
      simpa only [hdo, hvz, ↓reduceIte, Option.getD_none, List.length_nil, Nat.add_zero] using
        kont s hab (fun _ => rfl) rfl
    | some vz =>
      simp only [hdo, hvz, ↓reduceIte, Option.getD_some] at hc kont
      obtain ⟨_, hft⟩ := T.frameSpec.spec.preCallVzero_spec hvz
      exact hft hc fun s' ⟨hlow, hmem⟩ hfr =>
        kont s' (hkeep (fun r => hfr.1 r List.not_mem_nil) hlow h128 hab)
          (fun r => hfr.1 r List.not_mem_nil) hmem
private theorem afterCallStateStack_memDefs (I : Isa) (saved : List I.Reg) (k_out : Nat)
    (st : SymState I) : (afterCallStateStack I saved k_out st).memDefs = .empty := by
  dsimp only [afterCallStateStack]; split <;> rfl
private theorem callStack_post_ok {RfInv : Mem 64 → Prop}
    (hy : StackHyps T host hints E Γ s₀ n nX k_in bound tables ro) {G : VCtx} {nv : Nat} {f : Sym}
    {as bs : List Ty} {args₁ : Tup (Arg Val) as} {argLocs : Tup (AbiLoc T.Reg T.VReg) as}
    (hal : T.toIsa.assignArgsStack as = some argLocs) {retLocs : Tup (AbiReg T.Reg T.VReg) bs}
    (hrl : T.toIsa.assignRets bs = some retLocs) (hkOut : T.toIsa.stackArgCount as ≤ hints.outSlots)
    {st st' : SymState T.toIsa} (hb : bindAbiParams T.toIsa retLocs nv
      (afterCallStateStack T.toIsa hints.saved (T.toIsa.stackArgCount as) st) = some st')
    {kRet : Nat} {s s1 s2 : T.mach.MData} {σ : List (BitVec 64)} {m : Mem 64} (hzl : zlS = false)
    (hf : T.FnSpecRoStack host ro f (Γ f as bs) (bound f) nX)
    (hbd : frame T hL + T.frame.raBytes + bound f ≤ n) (hA : Agree T G nv st s σ)
    (hcs1 : ∀ r ∈ T.frame.calleeSaved, T.mach.getGpr s1 r = T.mach.getGpr s r)
    (hI1 : Inv T hL s₀ ra n (Eq ro.mem ⋆ RfInv) m s1 σ false)
    (hsp2 : T.mach.getGpr s2 T.frame.sp = base T hL s₀ - BitVec.ofNat 64 T.frame.raBytes)
    (hcs2 : ∀ r ∈ T.frame.calleeSaved, T.mach.getGpr s2 r = T.mach.getGpr s1 r)
    (hab2 : TRel (T.mach.AbiLocRegHolds s2) argLocs (vals args₁))
    (hsw2 : StackWordsHold 0 (σ.take (T.toIsa.stackArgCount as)) argLocs (vals args₁))
    (hra2 : T.frameSpec.raReg s2 (T.mach.addrOf host kRet))
    (hm2 : T.mach.mem s2 =⋆ T.frameSpec.RetAddr (T.mach.getGpr s2 T.frame.sp)
        (T.mach.addrOf host kRet) ⋆ (Eq m ⋆ region (base T hL s₀ - BitVec.ofNat 64 T.frame.raBytes -
          BitVec.ofNat 64 (bound f)) (bound f) ⋆ ((array64 (base T hL s₀) σ ⋆ csSaved T hL s₀ ra ⋆
          region (T.mach.getGpr s₀ T.frame.sp - BitVec.ofNat 64 n)
            (n - frame T hL - (bound f + T.frame.raBytes))) ⋆ (Eq ro.mem ⋆ RfInv))))
    {P : Post bs} {X' : XPost} (hspec : Γ f as bs (vals args₁) m P X')
    (hX : ∀ g cs xs m', X' g cs xs m' → ∃ m_fn, X g cs xs m_fn ∧
      ∀ M, (Eq m' ⋆ RfInv) M → (Eq m_fn ⋆ (slabRegion T hL s₀ ⋆ Rf)) M)
    (kont : ∀ (rets : Tup Val bs) (m' : Mem 64) s' σ', P rets m' →
      Agree T (Tup.zip rets (Tup.levels bs nv) ++ G) (nv + bs.length) st' s' σ' →
      Inv T hL s₀ ra n (Eq ro.mem ⋆ RfInv) m' s' σ' zlS →
      T.mach.Run host kRet s' (FnPost T host s₀ ra n nX (Eq ro.mem ⋆ Rf) Q X)) :
    Eventually (T.mach.step host) (FnPost T host s₀ ra n nX (Eq ro.mem ⋆ Rf) Q X)
      (T.mach.mkState s2 (T.mach.labelAddr host f)) := by
  obtain ⟨hσ, _, hcsI, _, hsub, hnd, -⟩ := hI1; have hn := hy.stack_bound
  have hσlen : σ.length = hints.nslots + hints.outSlots := hσ
  have h8k : 8 * T.toIsa.stackArgCount as ≤ frame T hL := by
    have : 8 * hints.toLocalHints.totalSlots ≤ frame T hL := T.frameSpec.slots_le_frameSize _
    have := hints_nslots_le_totalSlots hL
    have : hints.toLocalHints.nslots = hints.nslots + hints.outSlots := rfl; omega
  have hsp2Add : T.mach.getGpr s2 T.frame.sp + BitVec.ofNat 64 T.frame.raBytes = base T hL s₀ := by
    rw [hsp2, BitVec.sub_add_cancel]
  have hσArr := array64_append (base T hL s₀)
    (σ.take (T.toIsa.stackArgCount as)) (σ.drop (T.toIsa.stackArgCount as))
  rw [List.take_append_drop, List.length_take_of_le (by omega)] at hσArr
  let TailFr : Mem 64 → Prop :=
    array64 (base T hL s₀ + BitVec.ofNat 64 (8 * T.toIsa.stackArgCount as))
      (σ.drop (T.toIsa.stackArgCount as)) ⋆ csSaved T hL s₀ ra ⋆
    region (T.mach.getGpr s₀ T.frame.sp - BitVec.ofNat 64 n)
      (n - frame T hL - (bound f + T.frame.raBytes))
  refine eventually_trans _ _ _ _ (hf (vals args₁) m P X' hspec argLocs s2 _ (TailFr ⋆ RfInv)
    ⟨hal, hab2⟩ hra2 (by rw [hsp2]; simpa [base, frame, Hints.toLocalHints_totalSlots] using
          T.frameSpec.spEntry_call _ hints.totalSlots hy.spE)
    (by rw [hσArr] at hm2; unfold Target.EntryStack
        exact sep_cast (sep_mono (P' := StackArgsMem (T.mach.getGpr s2 T.frame.sp +
            BitVec.ofNat 64 T.frame.raBytes) argLocs (vals args₁))
          (fun _ ha => stackArgsMem_of_array64 T.toIsa _ hal hsw2 (by
            rwa [Nat.mul_zero, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, hsp2Add]))
          (by unfold Target.Entry; dsimp only [TailFr]; rw [hsp2]; rw [hsp2] at hm2
              exact sep_cast hm2 (by ac_rfl) :
            (array64 (base T hL s₀) (σ.take (T.toIsa.stackArgCount as)) ⋆
              (Eq m ⋆ T.Entry (T.mach.getGpr s2 T.frame.sp) (T.mach.addrOf host kRet) (bound f) ⋆
                (Eq ro.mem ⋆ (TailFr ⋆ RfInv)))) _)) (by ac_rfl))) ?_
  rintro st0 (⟨hpc, rets, m', hP, ⟨locs', hl', hrets⟩, ⟨hres, hspr⟩, hmx⟩ |
    ⟨sym', cs, xs, m', hX', hdef, hpc, has, hspE', ra', n', F, hnX, hb', hra', hmx⟩)
  · rw [hrl, Option.some.injEq] at hl'; subst hl'
    have hkeep : ∀ r ∈ T.frame.calleeSaved,
        T.mach.getGpr (T.mach.data st0) r = T.mach.getGpr s1 r :=
      fun r hr => (hres r hr).trans (hcs2 r hr)
    have hcsK : ∀ r ∈ hints.saved, T.mach.getGpr (T.mach.data st0) r = T.mach.getGpr s r :=
      fun r hr => (hkeep r (hsub r hr)).trans (hcs1 r (hsub r hr))
    rw [exitStack_split (by omega), hsp2Add] at hmx
    obtain ⟨σ_clob, hclob_len, hmx2⟩ := region_array64_sep_s (by omega)
      (sep_cast hmx (by ac_rfl) : (region (base T hL s₀) (8 * T.toIsa.stackArgCount as) ⋆ (Eq m' ⋆
        T.Exit (T.mach.getGpr s2 T.frame.sp) (bound f) ⋆ (Eq ro.mem ⋆ (TailFr ⋆ RfInv)))) _)
    let σ' := splice σ 0 (T.toIsa.stackArgCount as) σ_clob
    have hA_base : Agree T G nv (afterCallState T.toIsa hints.saved st) (T.mach.data st0) σ :=
      { hA with
        regs := fun ⟨sa, rl⟩ hp => by
          obtain ⟨hp, hs⟩ := List.mem_filter.mp hp; have h := hA.regs (sa, rl) hp
          cases rl with
          | gpr r => show GprSym G _ sa; rw [hcsK r (by simpa using hs)]; exact h
          | gprZ r => exact ⟨by show GprSym G _ sa; rw [hcsK r (by simpa using hs)]; exact h.1,
                             by show SymZ G _ sa; rw [hcsK r (by simpa using hs)]; exact h.2⟩
          | vec _ | flag _ => simp at hs
        regs_lt := fun p hp => hA.regs_lt p (List.mem_filter.mp hp).1
        zeroExt32_ok := fun r hr => by
          obtain ⟨h1, h2⟩ := List.mem_filter.mp hr
          rw [hcsK r (by simpa [List.contains_iff_mem] using h2)]; exact hA.zeroExt32_ok r h1
        flags_ok := trivial, flags_lt := trivial
        scrConsts_ok := scrOk_nil _ _ _, scrAddr_ok := trivial
        subZext_ok := fun y mw c1 hsf => by
          obtain ⟨hy', hm', hnd', vx, hG', hR', hSg', hSz'⟩ := hA.subZext_ok y mw c1 hsf
          refine ⟨hy', hm', hnd', vx, hG', fun ⟨sa, rl⟩ hp heq => ?_, hSg', hSz'⟩
          obtain ⟨hp0, hs⟩ := List.mem_filter.mp hp; dsimp only at heq; subst heq
          cases rl with
          | gpr r' => exact ⟨fun r hr => by
              (rcases hr with h | h <;> cases h); rw [hcsK r' (by simpa using hs)]
              exact (hR' _ hp0 rfl).1 r' (.inl rfl), fun _ hc => by cases hc⟩
          | gprZ r' => exact ⟨fun r hr => by
              (rcases hr with h | h <;> cases h); rw [hcsK r' (by simpa using hs)]
              exact (hR' _ hp0 rfl).1 r' (.inr rfl), fun _ hc => by cases hc⟩
          | vec _ | flag _ => simp at hs }
    have hA' : Agree T G nv (afterCallStateStack T.toIsa hints.saved (T.toIsa.stackArgCount as) st)
        (T.mach.data st0) σ' := by
      dsimp only [afterCallStateStack]; by_cases hkz : T.toIsa.stackArgCount as = 0
      · have hnil := List.eq_nil_of_length_eq_zero (hclob_len.trans hkz)
        simp only [hkz, beq_self_eq_true, ↓reduceIte, show σ' = σ by simp [σ', splice, hkz, hnil]]
        exact hA_base
      · simp only [beq_false_of_ne hkz, Bool.false_eq_true, ↓reduceIte]
        exact { hA_base with
          slots := fun j se hj => let ⟨h1, hd⟩ := clearSlotRange_find hj
            SlotOk.splice (by omega) hclob_len hd (hA_base.slots j se h1)
          slots_lt := fun j se hj => hA_base.slots_lt j se (clearSlotRange_sub hj)
          subZext_ok := fun _ _ _ h => by cases h }
    have hI' : Inv T hL s₀ ra n (Eq ro.mem ⋆ RfInv) m' (T.mach.data st0) σ' false := by
      refine ⟨(length_splice (by omega) hclob_len).trans hσ,
        by show T.mach.getGpr (T.mach.data st0) T.frame.sp = base T hL s₀
           rw [hspr, hsp2, BitVec.sub_add_cancel],
        fun r hr hns => (hkeep r hr).trans (hcsI r hr hns), ?_, hsub, hnd, fun h => by cases h⟩
      change T.mach.mem (T.mach.data st0) =⋆ Eq m' ⋆
        (array64 (base T hL s₀) σ' ⋆ Fr T hL s₀ ra n (Eq ro.mem ⋆ RfInv))
      unfold Fr; rw [callee_split hbd (by omega)]
      have hσ'Eq := array64_append (base T hL s₀) σ_clob (σ.drop (T.toIsa.stackArgCount as))
      rw [hclob_len] at hσ'Eq
      rw [show σ' = σ_clob ++ σ.drop (T.toIsa.stackArgCount as) by simp [σ', splice], hσ'Eq]
      unfold Target.Exit at hmx2; rw [region_split (by omega), BitVec.sub_add_cancel] at hmx2
      dsimp only [TailFr] at hmx2; rw [hsp2] at hmx2; exact sep_cast hmx2 (by ac_rfl)
    have := kont rets m' _ σ' hP (bindAbiParams_ok hb hrets hA') (by rw [hzl]; exact hI')
    rw [← T.mach.mk_eta st0, hpc]; exact this
  · obtain ⟨m_fn, hXfn, hmap⟩ := hX sym' cs xs m' hX'
    have hmx2 := sep_mono hmap (sep_cast hmx (by ac_rfl) : ((Eq m' ⋆ RfInv) ⋆
      (T.Entry (T.mach.getGpr (T.mach.data st0) T.frame.sp) ra' n' ⋆ (F ⋆ (Eq ro.mem ⋆ TailFr)))) _)
    exact .done _ (Or.inr ⟨sym', cs, xs, m_fn, hXfn, hdef, hpc, has, hspE', ra', n',
      F ⋆ (TailFr ⋆ slabRegion T hL s₀), hnX, hb', hra', sep_cast hmx2 (by ac_rfl)⟩)
private theorem callStack_prep_mem {RfInv : Mem 64 → Prop} {s1 : T.mach.MData}
    {σ : List (BitVec 64)} {m : Mem 64} {b : Nat}
    (hI1 : Inv T hL s₀ ra n (Eq ro.mem ⋆ RfInv) m s1 σ false)
    (hbd' : frame T hL + T.frame.raBytes + b ≤ n) (hn : n ≤ 2 ^ 64) :
    T.mach.mem s1 =⋆ region (T.mach.getGpr s1 T.frame.sp - BitVec.ofNat 64 T.frame.raBytes)
        T.frame.raBytes ⋆ (Eq m ⋆ region (base T hL s₀ - BitVec.ofNat 64 T.frame.raBytes -
          BitVec.ofNat 64 b) b ⋆ ((array64 (base T hL s₀) σ ⋆ csSaved T hL s₀ ra ⋆
          region (T.mach.getGpr s₀ T.frame.sp - BitVec.ofNat 64 n)
            (n - frame T hL - (b + T.frame.raBytes))) ⋆ (Eq ro.mem ⋆ RfInv))) := by
  have hmem1' : T.mach.mem s1 =⋆ Eq m ⋆
      (array64 (base T hL s₀) σ ⋆ Fr T hL s₀ ra n (Eq ro.mem ⋆ RfInv)) := hI1.2.2.2.1
  unfold Fr at hmem1'; rw [callee_split hbd' hn] at hmem1'
  rw [hI1.2.1]; exact sep_cast hmem1' (by ac_rfl)
private theorem calleeAllowed_mem {f : Sym} {as bs : List Ty}
    (h : calleeAllowed E f as bs = true) : (f, as, bs) ∈ E.callees := by
  simp only [calleeAllowed, List.any_eq_true, Bool.and_eq_true, beq_iff_eq, listTyEq_iff] at h
  obtain ⟨⟨_, _, _⟩, hm, ⟨rfl, rfl⟩, rfl⟩ := h; exact hm
private theorem callStack_canon_ok {RfInv : Mem 64 → Prop} {G : VCtx} {nv k : Nat} {as : List Ty}
    {args₁ : Tup (Arg Val) as} {args : Tup (Arg VNat) as} {locs : Tup (AbiReg T.Reg T.VReg) as}
    {tgts : List (SymArg × T.toIsa.Loc)} {st : SymState T.toIsa} {s : T.mach.MData}
    {σ : List (BitVec 64)} {m : Mem 64} (hal : T.toIsa.assignArgs as = some locs)
    (hrel : TRel (ArgRel G) args₁ args) (htg : abiTargets T.toIsa args locs = some tgts)
    (hok : ∀ p ∈ tgts, LocOk T.mach G s σ p.1 p.2) (hA : Agree T G nv st s σ)
    (hI : Inv T hL s₀ ra n (Eq ro.mem ⋆ RfInv) m s σ false)
    (hc1 : (canonAbiCode T.toIsa locs (abiSkips T.toIsa st.regs st.zeroExt32 args locs)).IsInfixAt
      (T.mach.prog host) k)
    (kont : ∀ s1, TRel (T.mach.AbiHolds s1) locs (vals args₁) →
      T.mach.KeepsGpr s s1 (T.frame.argRegs ++ T.frame.scratch) →
      (∀ r ∈ T.frame.calleeSaved, T.mach.getGpr s1 r = T.mach.getGpr s r) →
      Inv T hL s₀ ra n (Eq ro.mem ⋆ RfInv) m s1 σ false →
      T.mach.Run host (k + (canonAbiCode T.toIsa locs
        (abiSkips T.toIsa st.regs st.zeroExt32 args locs)).length) s1 post) :
    T.mach.Run host k s post :=
  canon_ok hal T.frameSpec.argRegs_nodup (fun _ hr => IsAbi.not_scratch (.inl hr))
    (pre_of_targets hrel htg hok) (skipOk_of_abiSkips hA hrel) hc1 fun s1 hab1 hk1 _ hm1 =>
      kont s1 hab1 hk1
        (fun r hr => hk1 r (by simp only [List.mem_append, not_or]
                               exact ⟨fun h => IsAbi.not_cs (.inl h) hr, cs_not_scratch hr⟩))
        (Inv.keep hI hm1 fun r hr => let ⟨h1, h2⟩ := isMoveGpr_abi hr
          hk1 r (by simp only [List.mem_append, not_or]; exact ⟨fun h => h1 (.inl h), h2⟩))

end CallsStack

/-! ## 6. `Wf.induct` Soundness of `lowerExprStack` & `lowerBlocksStack` -/

section Soundness
variable {T : Target} {host : T.mach.Host} {hints : T.toIsa.Hints} {E : Ext}
  {tables : List CallTable} {ro : RoState} {usesYmm : Bool} {Γ : Env} {fn : Sym}
  {s₀ : T.mach.MData} {ra : T.mach.Addr} {n nX k_in : Nat} {Rf : Mem 64 → Prop}
  {bound : Sym → Nat} {rs : List Ty} {Q : Post rs} {X : XPost}

local notation "hL" => hints.toLocalHints
local notation "ES" => effExtStack T.toIsa hints E tables k_in
local notation "zlS" => isZeroLeafStack T.toIsa hints E tables k_in

local macro "peelPre " hp:ident ip:ident st:ident " => " mc:ident st1:ident
    " at " hl:ident : tactic =>
  `(tactic| (
    unfold lowerExprStack at $hl:ident; dsimp only at $hl:ident
    peelO2 $hp:ident : stepPre T.toIsa hints.toLocalHints $ip:ident $st:ident =>
      $mc:ident $st1:ident at $hl:ident))

private def MotiveStack (T : Target) (host : T.mach.Host) (hints : T.toIsa.Hints) (E : Ext)
    (tables : List CallTable) (ro : RoState) (Γ : Env) (fn : Sym) (s₀ : T.mach.MData)
    (ra : T.mach.Addr) (n nX k_in : Nat) (Rf : Mem 64 → Prop) {rs : List Ty} (Q : Post rs)
    (X : XPost) (G : VCtx) (D : Ctx Cont LNat) (e₁ : Expr Val Cont rs) (e₂ : Expr VNat LNat rs)
    (usesYmm : Bool := false) : Prop :=
  let h' := hints.toLocalHints
  let E' := effExtStack T.toIsa hints E tables k_in
  let zl := isZeroLeafStack T.toIsa hints E tables k_in
  ∀ (nv nl ip : Nat) (st : SymState T.toIsa) (ft : Option Nat) (fwd : Trie Nat)
    (fwdTgts : Trie Bool) (spCur : Nat) (Rest : Mem 64 → Prop) (Q_cur : Post rs) (X_cur : XPost)
    (c : List T.Directive) (nv' nl' ip' k : Nat) (s : T.mach.MData) (σ : List (BitVec 64))
    (m : Mem 64),
  lowerExprStack T.toIsa hints E fn e₂ nv nl ip st ft fwd fwdTgts tables usesYmm spCur k_in =
    .ok (c, nv', nl', ip') →
  c.IsInfixAt (T.mach.prog host) k → FT T host fn ft (k + c.length) →
  FwdBound nl fwd fwdTgts → DScope nl D →
  SlabRec T h' E' [] s₀ Rf Q X spCur Rest Q_cur X_cur →
  DOk T host h' E' [] fn s₀ ra n nX (Eq ro.mem ⋆ Rf)
    (Eq ro.mem ⋆ RfAt T h' s₀ zl spCur Rest) Q X fwd G D →
  Agree T G nv st s σ → MemDefsOk G (roLoadMem ro.mem m) nv st.memDefs →
  Inv T h' s₀ ra n (Eq ro.mem ⋆ RfAt T h' s₀ zl spCur Rest) m s σ zl →
  wpRo ro Γ Q_cur X_cur e₁ m →
  T.mach.Run host k s (FnPost T host s₀ ra n nX (Eq ro.mem ⋆ Rf) Q X)

local notation "MS" => fun G D e₁ e₂ =>
  MotiveStack T host hints E tables ro Γ fn s₀ ra n nX k_in Rf Q X G D e₁ e₂ usesYmm

private theorem lowerBlocksStack_labelPos {I : Isa} {h : I.Hints} {E : Ext}
    {tables : List CallTable} {usesYmm : Bool} {k_in : Nat} {fn : Sym} {prog : List I.Directive} :
    ∀ {sig : List (List Ty)} (bs : Blocks VNat LNat rs sig) {lid nv nl ip : Nat}
      {defs : Trie DefFact} {vw : Trie SlotWidth} {ft : Option Nat} {fwd : Trie Nat}
      {fwdTgts : Trie Bool} {spCur : Nat} {cb : List I.Directive} {nv' nl' ip' kb : Nat},
    lowerBlocksStack I h E fn bs lid nv nl ip defs vw ft fwd fwdTgts tables usesYmm spCur k_in =
      .ok (cb, nv', nl', ip') → cb.IsInfixAt prog kb →
    (∀ i, i < sig.length → fwd.find? (lid + i) = none →
      ∃ k : Nat, prog[k]? = some (I.frame.label (lname fn (lid + i)))) ∧
    ((∀ j, ft = some j → prog[kb + cb.length]? = some (I.frame.label (lname fn j))) →
      ∀ j, firstNonFwd fwd bs lid ft = some j → prog[kb]? = some (I.frame.label (lname fn j)))
  | _, .nil, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hl, _ => by
    simp only [lowerBlocksStack, Except.ok.injEq, Prod.mk.injEq] at hl; obtain ⟨rfl, -⟩ := hl
    exact ⟨fun _ hi _ => by simp at hi, fun hft j hj => by simpa [firstNonFwd] using hft j hj⟩
  | _ :: _, .cons b bs, lid, nv, nl, ip, defs, vw, ft, fwd, fwdTgts, spCur, cb, nv', nl', ip', kb,
      hl, hc => by
    unfold lowerBlocksStack at hl; dsimp only at hl
    cases hfw : fwd.find? lid with
    | some _ =>
      rw [hfw] at hl; dsimp only at hl
      peelO hbt : blockTrampoline? I h.toLocalHints defs vw lid nv ip b => j' at hl
      have ih := lowerBlocksStack_labelPos bs (ite_err_ok_s hl) hc
      refine ⟨fun i hi hni => ?_, fun hft j hj => by
        simp only [firstNonFwd, hfw, Option.isSome_some, ↓reduceIte] at hj; exact ih.2 hft j hj⟩
      cases i with
      | zero => simp [hfw] at hni
      | succ i =>
        obtain ⟨k, hk⟩ := ih.1 i (by simp at hi; omega)
          (by simpa [Nat.add_assoc, Nat.add_comm 1] using hni)
        exact ⟨k, by simpa [Nat.add_assoc, Nat.add_comm 1] using hk⟩
    | none =>
      rw [hfw] at hl; dsimp only at hl
      peelO hen : h.toLocalHints.entry.find? lid => en at hl; replace hl := ite_err_ok_s hl
      peelO hbb : buildEntryBaseZ I h.toLocalHints.nslots vw en.live en.liveZ
        { regs := [], slots := .empty, defs := defs, vecWidths := vw } => baseSt at hl
      peelO hbp : bindBlockParamsZ I h.toLocalHints.nslots _ en.ploc en.plocZ nv baseSt =>
        initSt at hl
      peelO4 hlb : lowerExprStack I h E fn (b (Tup.levels _ nv)) _ nl ip initSt _ fwd fwdTgts
        tables usesYmm spCur k_in => cbb nv1 nl1 ip1 at hl
      obtain ⟨cr, hr, rfl⟩ := prepend_ok hl
      have hhead := (List.IsInfixAt.cons (List.IsInfixAt.append hc).1).1
      have ih := lowerBlocksStack_labelPos bs hr (List.IsInfixAt.append hc).2
      refine ⟨fun i hi hni => ?_, fun _ j hj => by
        simp only [firstNonFwd, hfw, Option.isSome_none, Bool.false_eq_true, ↓reduceIte,
          Option.some.injEq] at hj; subst hj; exact hhead⟩
      cases i with
      | zero => exact ⟨kb, by simpa using hhead⟩
      | succ i =>
        obtain ⟨k, hk⟩ := ih.1 i (by simp at hi; omega)
          (by simpa [Nat.add_assoc, Nat.add_comm 1] using hni)
        exact ⟨k, by simpa [Nat.add_assoc, Nat.add_comm 1] using hk⟩

private def defaultValTup_s : (ts : List Ty) → Tup Val ts
  | [] => () | _ :: ts => (default, defaultValTup_s ts)
private def RawJumpOk_s (D : Ctx Cont LNat) (lo hi : Nat) (raw : Trie Nat) : Prop :=
  ∀ x y, raw.find? x = some y → lo ≤ x ∧ x < hi ∧ ∃ ts', ∃ (J' : Cont ts'), ⟨ts', J', y⟩ ∈ D
private theorem wf_jump_right_s {G : VCtx} {D : Ctx Cont LNat}
    {e₁ : Expr Val Cont rs} {ts : List Ty} {j₂ : Nat} {args₂ : Tup (Arg VNat) ts}
    (h : Wf G D e₁ (.jump j₂ args₂)) :
    ∃ (J₁ : Cont ts) (args₁ : Tup (Arg Val) ts),
      e₁ = .jump J₁ args₁ ∧ ⟨ts, J₁, j₂⟩ ∈ D ∧ TRel (ArgRel G) args₁ args₂ := by
  cases h with | jump hj hargs => exact ⟨_, _, rfl, hj, hargs⟩
private theorem blockTrampoline_spec {I : Isa} {h : I.Hints} {defs : Trie DefFact}
    {vw : Trie SlotWidth} {lid nv ip : Nat} {ts : List Ty} {b : Tup VNat ts → Expr VNat LNat rs}
    {j' : Nat} (hbt : blockTrampoline? I h defs vw lid nv ip b = some j') :
    ∃ (ts' : List Ty), ∃ en baseSt initSt, ∃ (args' : Tup (Arg VNat) ts'), ∃ st1 en' argTgts st2,
      h.entry.find? lid = some en ∧ entryScopeOk nv en = true ∧
      buildEntryBaseZ I h.nslots vw en.live en.liveZ
        { regs := [], slots := .empty, defs := defs, vecWidths := vw } = some baseSt ∧
      bindBlockParamsZ I h.nslots ts en.ploc en.plocZ nv baseSt = some initSt ∧
      b (Tup.levels ts nv) = .jump j' args' ∧ stepPre I h ip initSt = some ([], st1) ∧
      h.entry.find? j' = some en' ∧ jumpTargets I args' en'.ploc = some argTgts ∧
      shuffle I h.nslots h.saved st1 (en'.live ++ argTgts) = some ([], st2) ∧
      entryZOk I st2 en' argTgts = true := by
  unfold blockTrampoline? at hbt; peelO hen : h.entry.find? lid => en at hbt; peelF hsc at hbt
  peelO hbe : buildEntryBaseZ I h.nslots vw en.live en.liveZ
    { regs := [], slots := .empty, defs := defs, vecWidths := vw } => baseSt at hbt
  peelO hbp : bindBlockParamsZ I h.nslots ts en.ploc en.plocZ nv baseSt => initSt at hbt
  cases heqb : b (Tup.levels ts nv) with
  | jump j'' args' =>
    rw [heqb] at hbt; peelO2 hpre : stepPre I h ip initSt => mc st1 at hbt
    cases mc with | cons _ _ => cases hbt | nil =>
    peelO hen' : h.entry.find? j'' => en' at hbt
    peelO hjt : jumpTargets I args' en'.ploc => argTgts at hbt
    split at hbt; · cases hbt
    peelO2 hsh : shuffle I h.nslots h.saved st1 (en'.live ++ argTgts) => sc st2 at hbt
    cases sc with | cons _ _ => cases hbt | nil =>
    by_cases hez : entryZOk I st2 en' argTgts = true
    · simp only [hez, ↓reduceIte, Option.some.injEq] at hbt; subst hbt
      exact ⟨_, en, baseSt, initSt, args', st1, en', argTgts, st2,
        rfl, hsc, hbe, hbp, rfl, hpre, hen', hjt, hsh, hez⟩
    · simp [hez] at hbt
  | _ => rw [heqb] at hbt; cases hbt
private def RawInv (D : Ctx Cont LNat) (lo hi : Nat) (fwd : Trie Nat) (fwdTgts : Trie Bool)
    (raw : Trie Nat) (lids : List Nat) : Prop :=
  RawJumpOk_s D lo hi raw ∧
  (∀ x ∈ lids, lo ≤ x ∧ x < hi ∧ (raw.find? x).isSome = true ∧
    (fwd.find? x).isNone = true ∧ fwdTgts.find? x ≠ some true) ∧
  (∀ x, (raw.find? x).isSome = true → x ∈ lids) ∧ lids.Nodup
private theorem collectRawFwds_aux_s {G : VCtx} {D : Ctx Cont LNat}
    {defs : Trie DefFact} {vw : Trie SlotWidth} {fwd : Trie Nat} {fwdTgts : Trie Bool} :
    ∀ {sig : List (List Ty)} {bs₁ : Blocks Val Cont rs sig} {bs₂ : Blocks VNat LNat rs sig}
      (_hbs : WfB G D bs₁ bs₂) (lo lid nv nl ip : Nat) (_hle : lo ≤ lid)
      (raw0 : Trie Nat) (lids0 : List Nat), RawInv D lo lid fwd fwdTgts raw0 lids0 →
    let res := collectRawFwds T.toIsa hL defs vw fwd fwdTgts bs₂ lid nv nl ip raw0 lids0
    RawInv D lo (lid + sig.length) fwd fwdTgts res.1 res.2
  | _, .nil, .nil, _, _, _, _, _, _, _, _, _, h => by
    simpa only [collectRawFwds, List.length_nil, Nat.add_zero] using h
  | ts0 :: sig, .cons b₁ bs₁, .cons b₂ bs₂, .cons hb0 hbs', lo, lid, nv, nl, ip, hle,
      raw0, lids0, ⟨hR0, hL0, hM0, hNd⟩ => by
    dsimp only [collectRawFwds]
    have hnotin : lid ∉ lids0 := fun hm => absurd (hL0 lid hm).2.1 (Nat.lt_irrefl _)
    let p1 : Trie Nat × List Nat :=
      if (fwd.find? lid).isNone && !(fwdTgts.getD lid false) then
        match blockTrampoline? T.toIsa hL defs vw lid nv ip b₂ with
        | some j' => (raw0.insert lid j', lid :: lids0) | none => (raw0, lids0)
      else (raw0, lids0)
    have hkeep : RawInv D lo (lid + 1) fwd fwdTgts raw0 lids0 :=
      ⟨fun x y hx => have ⟨h1, h2, h3⟩ := hR0 x y hx; ⟨h1, by omega, h3⟩,
       fun x hx => have ⟨h1, h2, h3⟩ := hL0 x hx; ⟨h1, by omega, h3⟩, hM0, hNd⟩
    have hR1 : RawInv D lo (lid + 1) fwd fwdTgts p1.1 p1.2 := by
      dsimp only [p1]; split
      · rename_i hgd; simp only [Bool.and_eq_true, Bool.not_eq_true'] at hgd
        have hft : fwdTgts.find? lid ≠ some true := fun h => by simp [Trie.getD, h] at hgd
        cases hbt : blockTrampoline? T.toIsa hL defs vw lid nv ip b₂ with
        | none => exact hkeep
        | some j' =>
          refine ⟨fun x y hx => ?_, fun x hx => ?_, fun x hx => ?_,
            List.nodup_cons.mpr ⟨hnotin, hNd⟩⟩
          · by_cases hxl : x = lid
            · subst hxl; rw [Trie.find?_insert_self] at hx; cases hx
              obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, heqb, _, _, _, _, _⟩ :=
                blockTrampoline_spec hbt
              have hwf := hb0 (defaultValTup_s ts0) (Tup.levels ts0 nv); rw [heqb] at hwf
              obtain ⟨J', _, _, hj, _⟩ := wf_jump_right_s hwf
              exact ⟨hle, Nat.lt_succ_self _, _, J', hj⟩
            · rw [Trie.find?_insert_ne _ _ hxl] at hx; exact hkeep.1 x y hx
          · exact (List.mem_cons.mp hx).elim
              (fun h => by subst h; exact ⟨hle, Nat.lt_succ_self _,
                by simp [Trie.find?_insert_self], hgd.1, hft⟩)
              (fun hx' => let ⟨h1, h2, h3, h4, h5⟩ := hL0 x hx'
                ⟨h1, by omega, by simpa [Trie.find?_insert_ne _ _ (Nat.ne_of_lt h2)] using h3,
                  h4, h5⟩)
          · by_cases hxl : x = lid
            · subst hxl; exact List.mem_cons_self
            · rw [Trie.find?_insert_ne _ _ hxl] at hx; exact List.mem_cons_of_mem _ (hM0 x hx)
      · exact hkeep
    rcases exprIpCount (b₂ (Tup.levels ts0 nv)) (nv + ts0.length) nl with ⟨nv1, nl1, d⟩
    have ih := collectRawFwds_aux_s (defs := defs) (vw := vw) (fwd := fwd) (fwdTgts := fwdTgts)
      hbs' lo (lid + 1) nv1 nl1 (ip + d) (by omega) p1.1 p1.2 hR1
    rwa [show lid + 1 + sig.length = lid + (ts0 :: sig).length by simp; omega] at ih

private def FoldInv (lo hi : Nat) (raw fwd f : Trie Nat) (ft : Trie Bool) : Prop :=
  FwdBound hi f ft ∧ (∀ x < lo, f.find? x = fwd.find? x) ∧
  (∀ x, lo ≤ x → (f.find? x).isSome = true → x < hi ∧ (raw.find? x).isSome = true) ∧
  (∀ x y, lo ≤ x → f.find? x = some y →
    ∃ fuel, resolveTrampoline raw fwd fuel x = some y ∧ raw.find? y = none ∧
      fwd.find? y = none ∧ y ≠ x)

private theorem foldGroupFwds_inv_s {lo hi : Nat} {raw fwd : Trie Nat} {fwdTgts : Trie Bool}
    (hFb0 : FwdBound lo fwd fwdTgts) :
    ∀ (xs : List Nat) (f : Trie Nat) (ft : Trie Bool), FoldInv lo hi raw fwd f ft →
    (∀ x ∈ xs, lo ≤ x ∧ x < hi ∧ (raw.find? x).isSome = true ∧
      f.find? x = none ∧ ft.find? x ≠ some true) → xs.Nodup →
    let res := xs.foldl (fun (p : Trie Nat × Trie Bool) lid =>
      match resolveTrampoline raw fwd (hi - lo + 1) lid with
      | some m => if (raw.find? m).isNone && (fwd.find? m).isNone && m != lid then
          (p.1.insert lid m, p.2.insert m true) else p
      | none => p) (f, ft)
    FoldInv lo hi raw fwd res.1 res.2
  | [], _, _, h, _, _ => h
  | lid :: xs, f, ft, ⟨hFb, hEq, hRaw, hRes⟩, hXs, hNd => by
    have ⟨hlo, hhi, hrawL, _, hftL⟩ := hXs lid List.mem_cons_self
    have hNd' := List.nodup_cons.mp hNd; dsimp only [List.foldl]
    have hskip := fun () => foldGroupFwds_inv_s hFb0 xs f ft ⟨hFb, hEq, hRaw, hRes⟩
      (fun x hx => hXs x (List.mem_cons_of_mem _ hx)) hNd'.2
    cases hres : resolveTrampoline raw fwd (hi - lo + 1) lid with
    | none => exact hskip ()
    | some m =>
      dsimp only; by_cases hgd : ((raw.find? m).isNone && (fwd.find? m).isNone && m != lid) = true
      · simp only [hgd, ↓reduceIte]
        simp only [Bool.and_eq_true, Option.isNone_iff_eq_none, bne_iff_ne] at hgd
        obtain ⟨⟨hrm, hfm⟩, hml⟩ := hgd
        have hf_m : f.find? m = none := by
          cases hcm : f.find? m with | none => rfl | some _ =>
          by_cases hmlo : m < lo
          · rw [hEq m hmlo, hfm] at hcm; cases hcm
          · have := (hRaw m (by omega) (by simp [hcm])).2; rw [hrm] at this; cases this
        refine foldGroupFwds_inv_s hFb0 xs _ _ ⟨⟨fun x y hx => ?_, fun x hx => ?_⟩,
          fun x hx => by rw [Trie.find?_insert_ne _ _ (by omega), hEq x hx],
          fun x hx hsm => by by_cases hxl : x = lid
                             · subst hxl; exact ⟨hhi, hrawL⟩
                             · rw [Trie.find?_insert_ne _ _ hxl] at hsm; exact hRaw x hx hsm,
          fun x y hx hxy => by by_cases hxl : x = lid
                               · subst hxl; rw [Trie.find?_insert_self] at hxy; cases hxy
                                 exact ⟨hi - lo + 1, hres, hrm, hfm, hml⟩
                               · rw [Trie.find?_insert_ne _ _ hxl] at hxy; exact hRes x y hx hxy⟩
          (fun x hx => by
            have ⟨h1, h2, h3, h4, h5⟩ := hXs x (List.mem_cons_of_mem _ hx)
            have hxl : x ≠ lid := fun he => hNd'.1 (he ▸ hx)
            have hxm : x ≠ m := fun he => by subst he; rw [hrm] at h3; cases h3
            exact ⟨h1, h2, h3, by rw [Trie.find?_insert_ne _ _ hxl]; exact h4,
              by rw [Trie.find?_insert_ne _ _ hxm]; exact h5⟩) hNd'.2
        · by_cases hxl : x = lid
          · subst hxl; rw [Trie.find?_insert_self] at hx; cases hx
            exact ⟨hhi, by rw [Trie.find?_insert_ne _ _ hml]; exact hf_m, Trie.find?_insert_self ..⟩
          · rw [Trie.find?_insert_ne _ _ hxl] at hx; have ⟨hxhi, hfy, hfty⟩ := hFb.1 x y hx
            have hyl : y ≠ lid := fun he => hftL (he ▸ hfty)
            refine ⟨hxhi, by rw [Trie.find?_insert_ne _ _ hyl]; exact hfy, ?_⟩
            by_cases hym : y = m
            · subst hym; exact Trie.find?_insert_self ..
            · rw [Trie.find?_insert_ne _ _ hym]; exact hfty
        · by_cases hxm : x = m
          · subst hxm; rw [Trie.find?_insert_ne _ _ hml]; exact hf_m
          · rw [Trie.find?_insert_ne _ _ hxm] at hx
            have hxl : x ≠ lid := fun he => hftL (he ▸ hx)
            rw [Trie.find?_insert_ne _ _ hxl]; exact hFb.2 x hx
      · simp only [Bool.eq_false_iff.mpr hgd, Bool.false_eq_true, ↓reduceIte]; exact hskip ()
private theorem resolveTrampoline_step_mem_s {RfMem : Mem 64 → Prop} {G : VCtx}
    {D D' : Ctx Cont LNat} {raw fwd fwd' : Trie Nat} {lo hi : Nat} (hRaw : RawJumpOk_s D' lo hi raw)
    (hMem : ∀ ts' (J' : Cont ts') y, ⟨ts', J', y⟩ ∈ D' → y < lo →
      ∃ ts'', ∃ (J'' : Cont ts''), ⟨ts'', J'', y⟩ ∈ D)
    (hSc' : DScope hi D')
    (hD : DOk T host hL ES [] fn s₀ ra n nX (Eq ro.mem ⋆ Rf) RfMem Q X fwd G D)
    (hnl : ∀ i, i < hi - lo → fwd'.find? (lo + i) = none →
      ∃ k : Nat, (T.mach.prog host)[k]? = some (T.frame.label (lname fn (lo + i))))
    (hNoNew : ∀ x, lo ≤ x → raw.find? x = none → fwd'.find? x = none)
    (hNoFwd : ∀ x, lo ≤ x → fwd.find? x = none) :
    ∀ (fuel cur m : Nat), (∃ ts', ∃ (J' : Cont ts'), ⟨ts', J', cur⟩ ∈ D') →
      resolveTrampoline raw fwd fuel cur = some m →
      ∃ k : Nat, (T.mach.prog host)[k]? = some (T.frame.label (lname fn m))
  | 0, _, _, _, hres => by simp [resolveTrampoline] at hres
  | fuel + 1, cur, m, hcur, hres => by
    simp only [resolveTrampoline] at hres
    cases hrc : raw.find? cur with
    | some nxt =>
      rw [hrc] at hres; obtain ⟨_, _, ts', J', hnxt⟩ := hRaw cur nxt hrc
      exact resolveTrampoline_step_mem_s hRaw hMem hSc' hD hnl hNoNew hNoFwd fuel nxt m
        ⟨ts', J', hnxt⟩ hres
    | none =>
      rw [hrc] at hres; simp only [Option.some.injEq] at hres; obtain ⟨ts', J', hcd⟩ := hcur
      by_cases hclo : cur < lo
      · obtain ⟨ts'', J'', hcD⟩ := hMem ts' J' cur hcd hclo; have hk := (hD ts'' J'' cur hcD).1
        rwa [show tgtLab fwd cur = m by simpa [tgtLab] using hres] at hk
      · have hmc : cur = m := by simpa [Trie.getD, hNoFwd cur (by omega)] using hres
        subst hmc; have := hSc' ts' J' cur hcd
        obtain ⟨k, hk⟩ := hnl (cur - lo) (by omega)
          (by simpa [show lo + (cur - lo) = cur by omega] using hNoNew cur (by omega) hrc)
        exact ⟨k, by simpa [show lo + (cur - lo) = cur by omega] using hk⟩
private theorem lowerBlocksStack_closed
    (hy : StackHyps T host hints E Γ s₀ n nX k_in bound tables ro)
    {G : VCtx} {D' : Ctx Cont LNat} {fwd : Trie Nat} {fwdTgts : Trie Bool}
    {spCur : Nat} {Rest : Mem 64 → Prop} {Q_cur : Post rs} {X_cur : XPost}
    (hRec : SlabRec T hL ES [] s₀ Rf Q X spCur Rest Q_cur X_cur)
    (hD' : DOk T host hL ES [] fn s₀ ra n nX (Eq ro.mem ⋆ Rf)
      (Eq ro.mem ⋆ RfAt T hL s₀ zlS spCur Rest) Q X fwd G D')
    {nvg : Nat} {stg : SymState T.toIsa} {sg : T.mach.MData} {σg : List (BitVec 64)}
    (hAg : Agree T G nvg stg sg σg) :
    ∀ {sig : List (List Ty)} {bs₁ : Blocks Val Cont rs sig} {bs₂ : Blocks VNat LNat rs sig},
    WfB G D' bs₁ bs₂ →
    (∀ {ts} (i : Member ts sig) (xs₁ : Tup Val ts) (xs₂ : Tup VNat ts),
      MS (Tup.zip xs₁ xs₂ ++ G) D' (bs₁.get i xs₁) (bs₂.get i xs₂)) →
    ∀ (lid nv nl ip : Nat) (ft : Option Nat) (cb : List T.Directive) (nv' nl' ip' kb : Nat),
    nvg ≤ nv → FwdBound nl fwd fwdTgts → DScope nl D' →
    lowerBlocksStack T.toIsa hints E fn bs₂ lid nv nl ip stg.defs stg.vecWidths ft fwd fwdTgts
      tables usesYmm spCur k_in = .ok (cb, nv', nl', ip') →
    cb.IsInfixAt (T.mach.prog host) kb → FT T host fn ft (kb + cb.length) →
    ClosedRo ro Γ Q_cur X_cur bs₁
      (makeLabJs T host hL ES [] fn s₀ ra n nX (Eq ro.mem ⋆ Rf)
        (Eq ro.mem ⋆ RfAt T hL s₀ zlS spCur Rest) Q X fwd G sig lid)
  | [], .nil, .nil, .nil, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => trivial
  | ts :: _, .cons b₁ bs₁, .cons b₂ bs₂, .cons hb0 hbs', ihb, lid, nv, nl, ip, ft, cb,
      nv', nl', ip', kb, hle, hFb, hSc, hpb, hcode, hft => by
    unfold lowerBlocksStack at hpb; dsimp only at hpb
    cases hfw : fwd.find? lid with
    | some fwdTgt =>
      rw [hfw] at hpb; dsimp only at hpb
      peelO hbt : blockTrampoline? T.toIsa hL stg.defs stg.vecWidths lid nv ip b₂ => j' at hpb
      peelF hgd at hpb; simp only [Bool.and_eq_true, Nat.beq_eq] at hgd
      simp only [ClosedRo, makeLabJs]
      refine ⟨fun xs₁ m' hwpb => ?_, lowerBlocksStack_closed hy hRec hD' hAg hbs'
        (fun i => ihb (.there i)) (lid + 1) (nv + ts.length) nl (ip + 1) ft cb nv' nl' ip' kb
        (by omega) hFb hSc hpb hcode hft⟩
      obtain ⟨_, en, baseSt, initSt, args', st1, en', argTgts, st2,
        hen, hsc, hbe, hbp, heqb, hpre, hen', hjt, hsh, hez⟩ := blockTrampoline_spec hbt
      have hwf := hb0 xs₁ (Tup.levels ts nv); rw [heqb] at hwf
      obtain ⟨J₁, args₁, he1, hj1, hargs1⟩ := wf_jump_right_s hwf; rw [he1] at hwpb
      obtain ⟨⟨kj', hlabj'⟩, G'', hG'', rfl⟩ := hD' _ J₁ j' hj1
      refine ⟨kj', en, by
        rw [show tgtLab fwd lid = fwdTgt by simp [tgtLab, Trie.getD, hfw], ← hgd.1]; exact hlabj',
        hen, fun s σ hlive hparams hliveZ hparamsZ hI => ?_⟩
      have hA0 := buildEntryBaseZ_ok hbe hlive hliveZ
        (by simpa [entryScopeOk, List.all_eq_true] using hsc) hI.1 (hAg.base hle s σ)
      refine stepPre_ok hy.spE hpre List.nil_prefix
        (bindBlockParamsZ_ok hbp hparams hparamsZ hI.1 hA0) hI fun s1 σ1 hA2 hI2 =>
          shuffle_ok hy.spE hsh List.nil_prefix hA2 hI2 fun s2 σ2 hok hA3 hI3 => ?_
      simp only [List.length_nil, Nat.add_zero] at *
      obtain ⟨hlZ, hpZ⟩ := entryZOk_ok hA3 hargs1 hjt hez
      exact enter_labJ hy.toBase (fun p hp => List.mem_append_right _ (hG'' p hp))
        hargs1 hen' hjt hok hlZ hpZ hI3 hlabj' hwpb
    | none =>
      rw [hfw] at hpb; dsimp only at hpb
      peelO hen : hints.toLocalHints.entry.find? lid => en at hpb; peelF hsc at hpb
      peelO hbe : buildEntryBaseZ T.toIsa hints.toLocalHints.nslots stg.vecWidths en.live en.liveZ
        { regs := [], slots := .empty, defs := stg.defs, vecWidths := stg.vecWidths } =>
        baseSt at hpb
      peelO hbp : bindBlockParamsZ T.toIsa hints.toLocalHints.nslots ts en.ploc en.plocZ nv
        baseSt => initSt at hpb
      peelO4 hlb : lowerExprStack T.toIsa hints E fn (b₂ (Tup.levels ts nv)) (nv + ts.length) nl ip
        initSt (firstNonFwd fwd bs₂ (lid + 1) ft) fwd fwdTgts tables usesYmm spCur k_in =>
        cbb nv1 nl1 ip1 at hpb
      obtain ⟨cr, hpr, rfl⟩ := prepend_ok hpb; obtain ⟨hhead, hrest⟩ := List.IsInfixAt.append hcode
      obtain ⟨hlab, hcbb⟩ := List.IsInfixAt.cons hhead
      obtain ⟨hnv1, hnl1⟩ := lowerExprStack_nv_le hlb; simp only [ClosedRo, makeLabJs]
      refine ⟨fun xs₁ m' hwpb => ⟨kb, en, by simpa [tgtLab, Trie.getD, hfw] using hlab, hen,
        fun s σ hlive hparams hliveZ hparamsZ hI => T.frameSpec.label_spec hlab ?_⟩,
        lowerBlocksStack_closed hy hRec hD' hAg hbs' (fun i => ihb (.there i)) (lid + 1) nv1 nl1 ip1
          ft cr nv' nl' ip' (kb + (T.frame.label (lname fn lid) :: cbb).length)
          (by omega) (hFb.mono hnl1) (hSc.mono hnl1) hpr hrest
          (FT_congr (by simp [List.length_append, List.length_cons]; omega) hft)⟩
      have hA0 := buildEntryBaseZ_ok hbe hlive hliveZ
        (by simpa [entryScopeOk, List.all_eq_true] using hsc) hI.1 (hAg.base hle s σ)
      have hmd : initSt.memDefs = .empty :=
        (bindBlockParamsZ_memDefs hbp).trans (buildEntryBaseZ_memDefs hbe)
      have hlabsR := lowerBlocksStack_labelPos (prog := T.mach.prog host) bs₂ hpr hrest
      rw [isZeroLeaf_effExtStack] at hI
      refine ihb .here xs₁ (Tup.levels ts nv) (nv + ts.length) nl ip initSt _ fwd fwdTgts spCur
        Rest Q_cur X_cur cbb nv1 nl1 ip1 (kb + 1) s σ m' hlb hcbb (fun j hj => ?_) hFb hSc hRec
        (hD'.weaken fun _ hp => List.mem_append_right _ hp)
        (bindBlockParamsZ_ok hbp hparams hparamsZ hI.1 hA0) (hmd ▸ MemDefsOk.empty _ _ _) hI hwpb
      have h1 := hlabsR.2 (fun j' hj' => by
        have := hft j' hj'
        rwa [show kb + (T.frame.label (lname fn lid) :: cbb).length + cr.length =
          kb + (T.frame.label (lname fn lid) :: cbb ++ cr).length by simp; omega]) j hj
      rw [show kb + 1 + cbb.length = kb + (T.frame.label (lname fn lid) :: cbb).length by
        simp; omega]; exact h1
private theorem lowerExprStack_group_ok
    (hy : StackHyps T host hints E Γ s₀ n nX k_in bound tables ro) {G : VCtx}
    {D : Ctx Cont LNat} {sig : List (List Ty)}
    {b₁ : Tup Cont sig → Blocks Val Cont rs sig} {b₂ : Tup LNat sig → Blocks VNat LNat rs sig}
    {k₁ : Tup Cont sig → Expr Val Cont rs} {k₂ : Tup LNat sig → Expr VNat LNat rs}
    (hb : ∀ ls₁ ls₂, WfB G (Tup.zip ls₁ ls₂ ++ D) (b₁ ls₁) (b₂ ls₂))
    (ihb : ∀ ls₁ ls₂ {ts} (i : Member ts sig) xs₁ xs₂,
      MS (Tup.zip xs₁ xs₂ ++ G) (Tup.zip ls₁ ls₂ ++ D) ((b₁ ls₁).get i xs₁) ((b₂ ls₂).get i xs₂))
    (ihk : ∀ ls₁ ls₂, MS G (Tup.zip ls₁ ls₂ ++ D) (k₁ ls₁) (k₂ ls₂)) :
    MS G D (.group (sig := sig) b₁ k₁) (.group b₂ k₂) := by
  intro nv nl ip st ft fwd fwdTgts spCur Rest Q_cur X_cur c nv' nl' ip' k s σ m hl hc hft hFb hSc
    hRec hD hA hM hI hwp
  unfold lowerExprStack at hl; dsimp only at hl
  let RfCur := Eq ro.mem ⋆ RfAt T hL s₀ zlS spCur Rest
  let fwdRes := findGroupFwds T.toIsa hL st (b₂ (Tup.levels sig nl)) (k₂ (Tup.levels sig nl))
    nv nl ip fwd fwdTgts
  let fwd' := fwdRes.1; let tgts' := fwdRes.2
  peelO4 hlk : lowerExprStack T.toIsa hints E fn (k₂ (Tup.levels sig nl)) nv (nl + sig.length)
    ip st (firstNonFwd fwd' (b₂ (Tup.levels sig nl)) nl ft) fwd' tgts' tables usesYmm spCur k_in =>
    ck nv1 nl1 ip1 at hl
  obtain ⟨cb, hpb, rfl⟩ := prepend_ok hl; obtain ⟨hck, hcb⟩ := List.IsInfixAt.append hc
  have hnl1 : nl + sig.length ≤ nl1 := (lowerExprStack_nv_le hlk).2
  have hlabs := lowerBlocksStack_labelPos (prog := T.mach.prog host) (b₂ (Tup.levels sig nl))
    hpb hcb
  let D_pre := Tup.zip (makeLabJs T host hL ES [] fn s₀ ra n nX (Eq ro.mem ⋆ Rf) RfCur Q X fwd' G
    sig nl) (Tup.levels sig nl) ++ D
  have hSc' : DScope (nl + sig.length) D_pre := DScope_makeLabJs (RfMem := RfCur) sig nl hSc
  let hcnt := exprIpCount (k₂ (Tup.levels sig nl)) nv (nl + sig.length)
  have hRawLids := collectRawFwds_aux_s (T := T) (hints := hints) (defs := st.defs)
    (vw := st.vecWidths) (fwd := fwd) (fwdTgts := fwdTgts)
    (hb (makeLabJs T host hL ES [] fn s₀ ra n nX (Eq ro.mem ⋆ Rf) RfCur Q X fwd' G sig nl)
      (Tup.levels sig nl)) nl nl hcnt.1 hcnt.2.1 (ip + hcnt.2.2) (Nat.le_refl _) .empty []
    ⟨fun _ _ h => (by simp at h), fun _ h => (by cases h), fun _ h => (by simp at h),
      List.nodup_nil⟩
  let rawLids := collectRawFwds T.toIsa hL st.defs st.vecWidths fwd fwdTgts
    (b₂ (Tup.levels sig nl)) nl hcnt.1 hcnt.2.1 (ip + hcnt.2.2) .empty []
  have hNoFwd' : ∀ x, nl ≤ x → fwd.find? x = none := fun x hx => by
    cases h : fwd.find? x with
    | none => rfl | some _ => exact absurd (hFb.1 x _ h).1 (Nat.not_lt.mpr hx)
  have hFold := foldGroupFwds_inv_s (raw := rawLids.1) hFb rawLids.2 fwd fwdTgts
    ⟨hFb.mono (Nat.le_add_right _ _), fun _ _ => rfl,
     fun x hx hsm => (by rw [hNoFwd' x hx] at hsm; cases hsm),
     fun x y hx hxy => absurd (hFb.1 x y hxy).1 (Nat.not_lt.mpr hx)⟩
    (fun x hx => let ⟨h1, h2, h3, _, h5⟩ := hRawLids.2.1 x hx
      ⟨h1, by simpa [Nat.add_sub_cancel_left] using h2, h3, hNoFwd' x h1, h5⟩) hRawLids.2.2.2
  have hFold' : FoldInv nl (nl + sig.length) rawLids.1 fwd fwd' tgts' := by
    rwa [Nat.add_sub_cancel_left] at hFold
  obtain ⟨hFb', hEq', hRaw', hRes'⟩ := hFold'
  have hNoNew : ∀ x, nl ≤ x → rawLids.1.find? x = none → fwd'.find? x = none := fun x hx hrx => by
    cases hfx : fwd'.find? x with | none => rfl | some _ =>
    have hsm := (hRaw' x hx (by rw [hfx]; rfl)).2; rw [hrx] at hsm; cases hsm
  have hMem_pre : ∀ ts' (J' : Cont ts') y, ⟨ts', J', y⟩ ∈ D_pre → y < nl →
      ∃ ts'', ∃ (J'' : Cont ts''), ⟨ts'', J'', y⟩ ∈ D := fun ts' J' y hy' hylo =>
    (List.mem_append.mp hy').elim (fun h1 => absurd (by
        have hge : ∀ (sig0 : List (List Ty)) (nl0 : Nat), ⟨ts', J', y⟩ ∈ Tup.zip
            (makeLabJs T host hL ES [] fn s₀ ra n nX (Eq ro.mem ⋆ Rf) RfCur Q X fwd' G sig0 nl0)
            (Tup.levels sig0 nl0) → nl0 ≤ y := by
          intro sig0; induction sig0 with
          | nil => intro _ h0; simp [Tup.zip] at h0
          | cons _ _ ih =>
            intro nl0 h0; simp only [makeLabJs, Tup.levels, Tup.zip, List.mem_cons] at h0
            exact h0.elim (fun h => by cases h; exact Nat.le_refl _)
              (fun h => Nat.le_trans (Nat.le_succ _) (ih _ h))
        exact hge sig nl h1) (Nat.not_le.mpr hylo)) (fun h2 => ⟨ts', J', h2⟩)
  have hLabSig : ∀ i, i < sig.length → ∃ k : Nat,
      (T.mach.prog host)[k]? = some (T.frame.label (lname fn (tgtLab fwd' (nl + i)))) := by
    intro i hi; cases hfx : fwd'.find? (nl + i) with
    | none => simpa [tgtLab, Trie.getD, hfx] using hlabs.1 i hi hfx
    | some m0 =>
      obtain ⟨fuel, hres, -, -, hne⟩ := hRes' (nl + i) m0 (Nat.le_add_right _ _) hfx
      cases fuel with | zero => simp [resolveTrampoline] at hres | succ fuel' =>
      simp only [resolveTrampoline] at hres; cases hrc : rawLids.1.find? (nl + i) with
      | none =>
        rw [hrc] at hres; exact absurd (show nl + i = m0 by
          simpa [Trie.getD, hNoFwd' (nl + i) (Nat.le_add_right _ _)] using hres).symm hne
      | some nxt =>
        rw [hrc] at hres; obtain ⟨_, _, ts', J', hnxt⟩ := hRawLids.1 (nl + i) nxt hrc
        simpa [tgtLab, Trie.getD, hfx] using resolveTrampoline_step_mem_s (T := T) (host := host)
          (hints := hints) (E := E) (tables := tables) (k_in := k_in) (fn := fn) (s₀ := s₀)
          (ra := ra) (n := n) (nX := nX) (Rf := Rf) (RfMem := RfCur) (Q := Q) (X := X) (G := G)
          hRawLids.1 hMem_pre hSc' hD (fun j hj hfj => hlabs.1 j (by omega) hfj)
          hNoNew hNoFwd' fuel' nxt m0 ⟨ts', J', hnxt⟩ hres
  have hD' : DOk T host hL ES [] fn s₀ ra n nX (Eq ro.mem ⋆ Rf) RfCur Q X fwd' G D_pre :=
    makeLabJs_dok sig nl hLabSig (DOk_fwd_mono hSc hEq' hD)
  simp only [wpRo] at hwp
  exact ihk _ (Tup.levels sig nl) nv (nl + sig.length) ip st _ fwd' tgts' spCur Rest Q_cur X_cur
    ck nv1 nl1 ip1 k s σ m hlk hck (fun j hj => hlabs.2 (fun j' hj' => by
      simpa [List.length_append, Nat.add_assoc] using hft j' hj') j hj)
    hFb' hSc' hRec hD' hA hM hI (hwp _ (lowerBlocksStack_closed hy hRec hD' hA
      (hb _ (Tup.levels sig nl)) (fun i => ihb _ (Tup.levels sig nl) i) nl nv1 nl1 ip1 ft cb nv'
      nl' ip' (k + ck.length) (lowerExprStack_nv_le hlk).1 (hFb'.mono hnl1) (hSc'.mono hnl1)
      hpb hcb (FT_congr (by simp [List.length_append, Nat.add_assoc]) hft)))
private theorem lowerExprStack_stackalloc_ok
    (hy : StackHyps T host hints E Γ s₀ n nX k_in bound tables ro)
    {G : VCtx} {D : Ctx Cont LNat} {size align : Nat} {ts : List Ty}
    {b₁ : Val i64 → Cont ts → Expr Val Cont rs} {b₂ : VNat i64 → LNat ts → Expr VNat LNat rs}
    {k₁ : Tup Val ts → Expr Val Cont rs} {k₂ : Tup VNat ts → Expr VNat LNat rs}
    (ihb : ∀ p x d₁ d₂, MS (⟨i64, p, x⟩ :: G) [⟨ts, d₁, d₂⟩] (b₁ p d₁) (b₂ x d₂))
    (ihk : ∀ xs₁ xs₂, MS (Tup.zip xs₁ xs₂ ++ G) D (k₁ xs₁) (k₂ xs₂)) :
    MS G D (.stackalloc size align (ts := ts) b₁ k₁) (.stackalloc size align b₂ k₂) := by
  intro nv nl ip st ft fwd fwdTgts spCur Rest Q_cur X_cur c nv' nl' ip' k s σ m hl hc hft hFb hSc
    hRec hD hA _hM hI hwp
  peelPre hp ip st => mc st1 at hl
  peelO hspOff : T.frame.spOff? => spOffFn at hl
  peelF hokG at hl; simp only [Bool.and_eq_true] at hokG
  have hzl : zlS = false := by simp [isZeroLeafStack, isZeroLeaf, hokG.1.1]
  have hsaOk := checkStackAllocOk_iff.mp hokG.1.2
  peelF hbd at hl; simp only [Nat.ble_eq] at hbd
  peelO hdst : hints.toLocalHints.dest.find? nv => loc at hl
  cases loc with | vec _ | flag _ | slot _ _ => cases hl | gpr rd =>
  dsimp only at hl; peelF hrd at hl; simp only [Bool.and_eq_true, bne_iff_ne] at hrd
  have hrdNscr' : rd ∉ T.frame.scratch := fun h => by
    rw [List.contains_iff_mem.mpr h] at hrd; cases hrd.1.2
  peelO hen : hints.toLocalHints.entry.find? nl => en at hl; peelF hsc at hl
  let stBody : SymState T.toIsa :=
    { st1 with
      regs := (.var nv, .gpr rd) ::
        killRegs T.toIsa (rd :: T.frame.scratch) [] FlagMask.none st1.regs
      memDefs := .empty, zeroExt32 := killZeroExt (rd :: T.frame.scratch) st1.zeroExt32
      flags := none, scrConsts := [], scrAddr := none }
  let relOff := stackAlignUp spCur align; let spNext := relOff + size
  peelO4 hlb : lowerExprStack T.toIsa hints E fn (b₂ nv nl) (nv + 1) (nl + 1) (ip + 1)
    stBody (some nl) .empty .empty tables usesYmm spNext k_in => cb nv1 nl1 ip1 at hl
  peelO hbe : buildEntryBaseZ T.toIsa hints.toLocalHints.nslots st1.vecWidths en.live en.liveZ
    { regs := [], slots := .empty, defs := st1.defs, vecWidths := st1.vecWidths } => baseSt at hl
  peelO hbp : bindBlockParamsZ T.toIsa hints.toLocalHints.nslots ts en.ploc en.plocZ nv1 baseSt =>
    initSt at hl
  obtain ⟨ck, hlk, rfl⟩ := prepend_ok hl
  let ptrOff := if hints.toLocalHints.allocBytes == 0 then 0
    else 8 * hints.toLocalHints.slabBaseSlot + relOff
  obtain ⟨hcPre, hck⟩ := List.IsInfixAt.append hc
  obtain ⟨hc123, hcLab⟩ := List.IsInfixAt.append hcPre
  obtain ⟨hc12, hcb⟩ := List.IsInfixAt.append hc123
  obtain ⟨hmc, hspC⟩ := List.IsInfixAt.append hc12
  have hlabExit : (T.mach.prog host)[k + (mc ++ spOffFn rd ptrOff ++ cb).length]? =
      some (T.frame.label (lname fn nl)) := (List.IsInfixAt.cons hcLab).1
  obtain ⟨hnv1, hnl1⟩ := lowerExprStack_nv_le hlb
  refine stepPre_ok hy.spE hp hmc hA hI fun s1 σ1 hA1 hI1 =>
    T.frameSpec.spOff_spec hspOff hrdNscr' hrd.2 hspC fun s2 ⟨hrd2, hm2⟩ hfr2 => ?_
  have hsp1 : T.mach.getGpr s1 T.frame.sp = base T hL s₀ := by
    simpa [hzl, baseZ, frameZ, base] using hI1.2.1
  let p : BitVec 64 := base T hL s₀ + BitVec.ofNat 64 ptrOff
  have hpEq : T.mach.getGpr s2 rd = p := by rw [hrd2, hsp1]
  have haligned : aligned p align := aligned_add_of_dvd16
    (T.frameSpec.spFrame_aligned (by simp [hspOff]) _ _ hy.spE) hsaOk.2.1 (by
      dsimp only [ptrOff]; by_cases hab : hints.toLocalHints.allocBytes = 0
      · simp [hab]
      · simp only [beq_iff_eq, hab, ↓reduceIte]
        have hev := hints_slabBaseSlot_even_of_pos (Nat.pos_of_ne_zero hab)
        rcases hsaOk.2.1 with ⟨q, hq⟩
        have h1 : (8 * hints.toLocalHints.slabBaseSlot) % align = 0 := by
          have := Nat.mod_mul_right_mod (8 * hints.toLocalHints.slabBaseSlot) align q
          rw [← hq, show (8 * hints.toLocalHints.slabBaseSlot) % 16 = 0 by omega] at this
          exact this.symm
        rw [Nat.add_mod, h1, stackAlignUp_mod spCur align hsaOk.1]; simp)
  let pad : Mem 64 → Prop := if hints.toLocalHints.allocBytes = 0 then emp
    else region (slabBase T hL s₀ + BitVec.ofNat 64 spCur) (relOff - spCur)
  have habLe : hints.toLocalHints.allocBytes ≤ 2 ^ 64 := by
    have h1 := hy.frame_le; have := hy.stack_bound
    simp only [effFrameStack, hzl, Bool.false_eq_true, ↓reduceIte] at h1
    have : frame T hL = T.frame.frameSize hints.totalSlots := by
      simp [frame, Hints.toLocalHints_totalSlots]
    have := hints_allocBytes_le_8_slabSlots hL
    have : 8 * hints.toLocalHints.totalSlots ≤ frame T hL := T.frameSpec.slots_le_frameSize _
    have := hints_slabBaseSlot_le_frameLocalSlots hL
    have : hints.toLocalHints.slabSlots ≤ hints.toLocalHints.frameLocalSlots := Nat.le_add_left _ _
    have : hints.toLocalHints.frameLocalSlots ≤ hints.toLocalHints.totalSlots :=
      Nat.le_add_right _ _
    omega
  have hcarve : FreeSlab T hL s₀ spCur = (pad ⋆ (region p size ⋆ FreeSlab T hL s₀ spNext)) := by
    by_cases hab : hints.toLocalHints.allocBytes = 0
    · have := stackAlignUp_ge spCur align
      simp only [pad, hab, ↓reduceIte, show spNext = 0 by omega, show size = 0 by omega,
        show spCur = 0 by omega, FreeSlab, region_zero, emp_sep, Nat.sub_zero]
    · simp only [pad, hab, ↓reduceIte]
      rw [show p = slabBase T hL s₀ + BitVec.ofNat 64 relOff by simp only [p, ptrOff, beq_iff_eq,
        hab, ↓reduceIte, slabBase, BitVec.ofNat_add, BitVec.add_assoc]]
      exact freeSlab_carve (stackAlignUp_ge spCur align) hbd habLe
  have hI2 : Inv T hL s₀ ra n (Eq ro.mem ⋆ RfAt T hL s₀ false spCur Rest) m s2 σ1 false :=
    (by simpa [hzl] using hI1 : Inv T hL s₀ ra n (Eq ro.mem ⋆ RfAt T hL s₀ false spCur Rest)
      m s1 σ1 false).keep hm2 fun r hr => hfr2.1 r fun hm => by
        rcases List.mem_cons.mp hm with rfl | hscr
        · rw [isMoveGpr_of_alloc hrd.1.1] at hr; cases hr
        · rw [isMoveGpr_scratch hscr] at hr; cases hr
  let tailSA : Mem 64 → Prop := array64 (baseZ T hL s₀ false) σ1 ⋆
    FrZ T hL s₀ ra n (Eq ro.mem ⋆ RfAt T hL s₀ false spNext (pad ⋆ Rest)) false
  obtain ⟨bs, hbs_bytes⟩ := sep_ex_l.mp (by
    have hm := hI2.2.2.2.1; simp only [RfAt, Bool.false_eq_true, ↓reduceIte, hcarve] at hm
    unfold FrZ at hm
    exact sep_cast hm (by dsimp only [tailSA, FrZ, RfAt]
                          simp only [Bool.false_eq_true, ↓reduceIte]; ac_rfl) :
    (region p size ⋆ (Eq m ⋆ tailSA)) (T.mach.mem s2))
  obtain ⟨hbs, hbytes⟩ := sep_pure_l.mp hbs_bytes
  rw [show (fun m => m = bs.At p) = bytes p bs from funext fun _ => propext eq_comm] at hbytes
  have hdisjRo : (bs.At p).inter ro.mem = ∅ := by
    have hsepRo : ((bytes p bs ⋆ Eq ro.mem) ⋆ (Eq m ⋆ array64 (baseZ T hL s₀ false) σ1 ⋆
        (if false then T.frameSpec.RetAddr (T.mach.getGpr s₀ T.frame.sp) ra
         else csSaved T hL s₀ ra) ⋆
        region (T.mach.getGpr s₀ T.frame.sp - BitVec.ofNat 64 n) (n - frameZ T hL false) ⋆
        RfAt T hL s₀ false spNext (pad ⋆ Rest))) (T.mach.mem s2) := by
      dsimp only [tailSA, FrZ] at hbytes; exact sep_cast hbytes (by ac_rfl)
    obtain ⟨_, _, _, _, hpair, _⟩ := sep_iff.mp hsepRo
    obtain ⟨_, _, _, hd, rfl, rfl⟩ := sep_iff.mp hpair; exact hd
  obtain ⟨m_all, hm_all, hmem_all⟩ :=
    sep_extract_eq2 (sep_cast hbytes (by ac_rfl) : ((Eq m ⋆ bytes p bs) ⋆ tailSA) _)
  have hExt : Agree T (⟨i64, p, nv⟩ :: G) (nv + 1)
      { st1 with regs := killRegs T.toIsa (rd :: T.frame.scratch) [] FlagMask.none st1.regs
                 zeroExt32 := killZeroExt (rd :: T.frame.scratch) st1.zeroExt32
                 flags := killFlags T.toIsa FlagMask.none st1.flags
                 scrConsts := [], scrAddr := none }
      s2 σ1 := (hA1.kill hfr2).extend (Nat.le_succ _)
    (fun q hq => (List.mem_cons.mp hq).elim (fun h => .inr (by cases h; exact Nat.le_refl _)) .inl)
    (fun q hq => (List.mem_cons.mp hq).elim (fun h => by cases h; exact Nat.lt_succ_self _)
      (fun h => Nat.lt_succ_of_lt (hA1.ctx_lt q h)))
    (fun _ h => List.mem_cons_of_mem _ h) (ctx_uniq_cons hA1.ctx_lt hA1.ctx_uniq)
    (vw' := st1.vecWidths) (fun _ _ => rfl)
    (fun x _ hx hge => absurd (hA1.vw_lt x _ hx) (Nat.not_lt.mpr hge))
    (fun q hq hge => (List.mem_cons.mp hq).elim (fun h => by cases h; intro _ hc; exact hc)
      (fun h => absurd (hA1.ctx_lt q h) (Nat.not_lt.mpr hge)))
  have hrecomb : ∀ m' m_out M, (Eq m' ⋆ region p size) m_out →
      (Eq m_out ⋆ RfAt T hL s₀ zlS spNext (pad ⋆ Rest)) M →
      (Eq m' ⋆ RfAt T hL s₀ zlS spCur Rest) M := fun m' m_out M hsp hM => by
    rw [hzl] at hM ⊢; simp only [RfAt, Bool.false_eq_true, ↓reduceIte, hcarve] at hM ⊢
    exact sep_cast (sep_eq_subst hsp hM) (by ac_rfl)
  let done : Cont ts := LabJ T host hL ES [] fn s₀ ra n nX (Eq ro.mem ⋆ Rf)
    (Eq ro.mem ⋆ RfAt T hL s₀ zlS spNext (pad ⋆ Rest)) Q X G nl nl
  simp only [wpRo] at hwp
  exact run_congr (by simp only [Nat.add_assoc, ptrOff, relOff])
    (ihb p nv done nl (nv + 1) (nl + 1) (ip + 1) stBody (some nl) .empty .empty spNext (pad ⋆ Rest)
      (fun r m_out => ∃ m', (Eq m' ⋆ region p size) m_out ∧ Q_cur r m')
      (fun g cs xs m_out => (X_cur g cs xs ⋆ region p size) m_out) cb nv1 nl1 ip1
      (k + mc.length + (spOffFn rd ptrOff).length) s2 σ1 m_all hlb
      (by simpa [List.length_append, Nat.add_assoc, ptrOff, relOff] using hcb)
      (fun j hj => by cases hj; simpa [List.length_append, Nat.add_assoc] using hlabExit)
      ⟨fun _ _ h => by simp [Trie.find?] at h, fun _ h => by simp [Trie.find?] at h⟩
      (fun _ _ _ hm => by cases List.mem_singleton.mp hm; exact Nat.lt_succ_self _)
      { reclaimQ := fun r m_out ⟨m', hsp, hQ⟩ =>
          let ⟨m_fn, hQfn, hmap⟩ := hRec.reclaimQ r m' hQ
          ⟨m_fn, hQfn, fun M hM => hmap M (by
            rw [isZeroLeaf_effExtStack] at hM ⊢; exact hrecomb m' m_out M hsp hM)⟩
        reclaimX := fun g cs xs m_out hX =>
          let ⟨m', hX', hsp⟩ := sep_extract_eq2 hX
          let ⟨m_fn, hXfn, hmap⟩ := hRec.reclaimX g cs xs m' hX'
          ⟨m_fn, hXfn, fun M hM => hmap M (by
            rw [isZeroLeaf_effExtStack] at hM ⊢; exact hrecomb m' m_out M hsp hM)⟩ }
      (fun _ _ _ hm => by cases List.mem_singleton.mp hm
                          exact ⟨⟨_, by simpa [tgtLab, Trie.getD] using hlabExit⟩, G,
                            fun _ hq => List.mem_cons_of_mem _ hq, rfl⟩)
      { hExt with
        regs := fun q hq => (List.mem_cons.mp hq).elim (fun h => by
          subst h; intro t v hm; exact (List.mem_cons.mp hm).elim
            (fun h => by cases h; rw [hpEq]; exact ⟨Nat.le_refl _, BitVec.setWidth_eq _⟩)
            (fun h => absurd (hA1.ctx_lt _ h) (Nat.lt_irrefl _))) (hExt.regs q)
        regs_lt := fun q hq =>
          (List.mem_cons.mp hq).elim (fun h => by subst h; simp [symArgScopeOk]) (hExt.regs_lt q)
        flags_ok := trivial, flags_lt := trivial
        subZext_ok := fun y mw c1 hsf => by
          obtain ⟨hy', hmw, hnd', vx, hG', hR', hSg', hSz'⟩ := hExt.subZext_ok y mw c1 hsf
          refine ⟨hy', hmw, hnd', vx, hG', fun q hq heq => (List.mem_cons.mp hq).elim (fun h => by
            subst h; simp only [SymArg.var.injEq] at heq
            have := (hA1.subZext_ok y mw c1 hsf).1; omega)
            (fun hq' => hR' q hq' heq), hSg', hSz'⟩ }
      (MemDefsOk.empty _ _ _)
      (by rw [hzl]; exact ⟨hI2.1, hI2.2.1, hI2.2.2.1, hmem_all, hI2.2.2.2.2⟩)
      (hwp.2 p bs haligned hbs hdisjRo m_all hm_all done fun res m_out ⟨m', hsp, hwpK⟩ =>
        ⟨k + (mc ++ spOffFn rd ptrOff ++ cb).length, en, hlabExit, hen,
          fun sE σE hlive hparams hliveZ hparamsZ hIE => T.frameSpec.label_spec hlabExit (by
            have hA0 := buildEntryBaseZ_ok hbe hlive hliveZ (fun q hq => symArgScopeOk_mono
              (nv' := nv1) (by omega) ((by simpa [entryScopeOk, List.all_eq_true] using hsc :
                ∀ q ∈ en.live, symArgScopeOk nv q.1 = true) q hq)) hIE.1 (hA1.base (by omega) sE σE)
            have hmdK : initSt.memDefs = .empty :=
              (bindBlockParamsZ_memDefs hbp).trans (buildEntryBaseZ_memDefs hbe)
            rw [isZeroLeaf_effExtStack] at hIE
            have hkPos : k + (mc ++ spOffFn rd ptrOff ++ cb).length + 1 =
                k + (mc ++ spOffFn rd ptrOff ++ cb ++ [T.frame.label (lname fn nl)]).length := by
              simp [List.length_append]; omega
            exact run_congr hkPos.symm (ihk res (Tup.levels ts nv1) (nv1 + ts.length) nl1 ip1 initSt
              ft fwd fwdTgts spCur Rest Q_cur X_cur ck nv' nl' ip' _ sE σE m' hlk hck
              (FT_congr (by simp [List.length_append, ptrOff, relOff]; omega) hft)
              (hFb.mono (by omega)) (hSc.mono (by omega)) hRec
              (hD.weaken fun _ hq => List.mem_append_right _ hq)
              (bindBlockParamsZ_ok hbp hparams hparamsZ hIE.1 hA0) (hmdK ▸ MemDefsOk.empty _ _ _)
              (hIE.reframe (reframe_ro fun M hM => hrecomb m' m_out M hsp hM)) hwpK))⟩))
private theorem lowerExprStack_call_ok
    (hy : StackHyps T host hints E Γ s₀ n nX k_in bound tables ro)
    {G : VCtx} {D : Ctx Cont LNat} {f : Sym} {as bs : List Ty} {ihint : InlineHint}
    {args₁ : Tup (Arg Val) as} {args₂ : Tup (Arg VNat) as}
    {k₁ : Tup Val bs → Expr Val Cont rs} {k₂ : Tup VNat bs → Expr VNat LNat rs}
    (hargs : TRel (ArgRel G) args₁ args₂)
    (ih : ∀ xs₁ xs₂, MS (Tup.zip xs₁ xs₂ ++ G) D (k₁ xs₁) (k₂ xs₂)) :
    MS G D (.call f args₁ k₁ ihint) (.call f args₂ k₂ ihint) := by
  intro nv nl ip st ft fwd fwdTgts spCur Rest Q_cur X_cur c nv' nl' ip' k s σ m hl hc hft hFb hSc
    hRec hD hA _hM hI hwp
  peelPre hp ip st => mc st1 at hl
  peelF hgd at hl; simp only [Bool.and_eq_true, Nat.ble_eq] at hgd; obtain ⟨hcal, hkOut⟩ := hgd
  peelO hal : T.toIsa.assignArgsStack as => argLocs at hl
  peelO hrl : T.toIsa.assignRets bs => retLocs at hl
  peelO htg : abiTargetsStack T.toIsa args₂ argLocs => tgts at hl
  peelO2 hsh : shuffle T.toIsa hints.toLocalHints.nslots hints.toLocalHints.saved st1 tgts
    (hints.toLocalHints.deadFlags.getD ip false) => sc st2 at hl
  peelO hb : bindAbiParams T.toIsa retLocs nv
    (afterCallStateStack T.toIsa hints.saved (T.toIsa.stackArgCount as) st2) => st4 at hl
  obtain ⟨ck, hlk, rfl⟩ := prepend_ok hl; obtain ⟨hc1, hck⟩ := hc.append
  simp only [List.append_assoc] at hc1
  obtain ⟨hmc, hc2⟩ := hc1.append; obtain ⟨hsc, hcc⟩ := hc2.append
  simp only [wpRo] at hwp; obtain ⟨P, X', hspec, hk, hX⟩ := hwp
  have hmemE := calleeAllowed_mem hcal
  have hzl : zlS = false := by
    cases hcE : E.callees with
    | nil => simp [hcE] at hmemE | cons _ _ => simp [isZeroLeafStack, isZeroLeaf, hcE]
  obtain ⟨hf, hbd⟩ := hy.callees f as bs hmemE
  simp only [effFrameStack, hzl, Bool.false_eq_true, ↓reduceIte] at hbd
  have hbd' : frame T hL + T.frame.raBytes + bound f ≤ n := by
    simpa [frame, Hints.toLocalHints_totalSlots] using hbd
  have hmd4 : st4.memDefs = .empty :=
    (bindAbiParams_memDefs hb).trans (afterCallStateStack_memDefs ..)
  have hfc0 := filterRegCall_ok hal hargs htg
  rcases hfc : filterRegCall argLocs args₁ args₂ with ⟨as', locs', args₁', args₂'⟩
  rw [hfc] at hfc0; obtain ⟨hal', hargs', ⟨tgts', htg', hsub⟩, hcanEq, habIff, hv128⟩ := hfc0
  refine stepPre_ok hy.spE hp hmc hA hI fun s1 σ1 hA1 hI1 =>
    shuffle_ok hy.spE hsh hsc hA1 hI1 fun s2 σ2 hok hA2 hI2 => ?_
  rw [hzl] at hI2
  have hsw : StackWordsHold 0 (σ2.take (T.toIsa.stackArgCount as)) argLocs (vals args₁) := by
    have hcnt : abiLocStackCount argLocs = T.toIsa.stackArgCount as :=
      abiLocStackCount_assignSigStack T.toIsa hal
    have hσlen : σ2.length = hints.nslots + hints.outSlots := hI2.1
    simpa [hcnt] using stackWordsHold_of_targets hal hargs htg hok (by rw [hcnt]; omega)
  obtain ⟨hc1v, hcCall⟩ := (show (_ ++ _ ++ T.frame.call f).IsInfixAt _ _ by
    simpa only [List.append_assoc] using hcc).append
  obtain ⟨hcCan, hcVz⟩ := hc1v.append; simp only [List.length_append, ← Nat.add_assoc] at hcCall
  rw [hcanEq st2.regs st2.zeroExt32] at hcCan hcVz hcCall
  refine callStack_canon_ok hal' hargs' htg' (fun p hp => hok p (hsub p hp)) hA2 hI2 hcCan
    fun s10 hab0 _ hcs10 hI10 => vzero_abi_ok_s hv128 hcVz hab0 fun s3 hab hkg1 hm1' => ?_
  have hI3 := hI10.keep hm1' fun r _ => hkg1 r
  refine T.frameSpec.call_spec hcCall
    (callStack_prep_mem hI3 hbd' (by have := hy.stack_bound; omega)) fun s4 hsp4 hfr4 hra4 hm4 => ?_
  have hsp3' : T.mach.getGpr s3 T.frame.sp = base T hL s₀ := hI3.2.1; rw [hsp3'] at hsp4
  exact callStack_post_ok hy hal hrl hkOut hb hzl hf hbd' hA2
    (fun r hr => (hkg1 r).trans (hcs10 r hr)) hI3 hsp4
    (fun r hr => hfr4.1 r (by simp [cs_ne_sp hr, cs_not_ra hr, cs_not_scratch hr]))
    (habIff s4 (trel_keep abiHolds_keep (fun r hr =>
      let ha : IsAbi T r := .inl (abiGprs_sub hal' r hr)
      hfr4.1 r (by simp [ha.ne_sp, ha.not_ra, ha.not_scratch]))
      (fun v => hfr4.2.1 v List.not_mem_nil) hab))
    hsw hra4 hm4 hspec
    (fun g cs xs m' hX' => by
      simpa [RfTop, isZeroLeaf_effExtStack, hzl] using hRec.reclaimX g cs xs m' (hX g cs xs m' hX'))
    fun rets m' s5 σ5 hP hA5 hI5 => run_congr (by rw [hcanEq]; simp; omega)
      (ih rets (Tup.levels bs nv) (nv + bs.length) nl (ip + 1) st4 ft fwd fwdTgts spCur Rest
        Q_cur X_cur ck nv' nl' ip' _ s5 σ5 m' hlk hck (FT_congr (by simp; omega) hft) hFb hSc
        hRec (hD.weaken fun _ hp => List.mem_append_right _ hp) hA5
        (hmd4 ▸ MemDefsOk.empty _ _ _) (by simpa only [hzl] using hI5) (hk rets m' hP))
private theorem lowerExprStack_callTable_ok
    (hy : StackHyps T host hints E Γ s₀ n nX k_in bound tables ro)
    {G : VCtx} {D : Ctx Cont LNat} {tbl : CallTable} {as bs : List Ty}
    {idx₁ : Arg Val i32} {idx₂ : Arg VNat i32} {args₁ : Tup (Arg Val) as}
    {args₂ : Tup (Arg VNat) as} {k₁ : Tup Val bs → Expr Val Cont rs}
    {k₂ : Tup VNat bs → Expr VNat LNat rs} (hidx : ArgRel G i32 idx₁ idx₂)
    (hargs : TRel (ArgRel G) args₁ args₂)
    (ih : ∀ xs₁ xs₂, MS (Tup.zip xs₁ xs₂ ++ G) D (k₁ xs₁) (k₂ xs₂)) :
    MS G D (.callTable tbl idx₁ args₁ k₁) (.callTable tbl idx₂ args₂ k₂) := by
  intro nv nl ip st ft fwd fwdTgts spCur Rest Q_cur X_cur c nv' nl' ip' k s σ m hl hc hft hFb hSc
    hRec hD hA _hM hI hwp
  peelPre hp ip st => mc st1 at hl; peelO hir : T.frame.callIdxReg? => idxReg at hl
  peelF htbl at hl; simp only [Bool.and_eq_true, Nat.ble_eq] at htbl
  obtain ⟨⟨⟨hi32, hmemTB⟩, hallCal⟩, hkOut⟩ := htbl
  have hmemT : tbl ∈ tables :=
    let ⟨_, ht', heq⟩ := List.any_eq_true.mp hmemTB; CallTable.beq_iff_eq.mp heq ▸ ht'
  peelO hal : T.toIsa.assignArgsStack as => argLocs at hl
  peelO hrl : T.toIsa.assignRets bs => retLocs at hl
  peelO hsa : toSymArg T.toIsa i32 idx₂ => idxSa at hl
  peelO htg : abiTargetsStack T.toIsa args₂ argLocs => tgts at hl
  peelO2 hsh : shuffle T.toIsa hints.toLocalHints.nslots hints.toLocalHints.saved st1
    ((idxSa, .gpr idxReg) :: tgts) (hints.toLocalHints.deadFlags.getD ip false) => sc st2 at hl
  peelO hb : bindAbiParams T.toIsa retLocs nv
    (afterCallStateStack T.toIsa hints.saved (T.toIsa.stackArgCount as) st2) => st4 at hl
  obtain ⟨ck, hlk, rfl⟩ := prepend_ok hl; obtain ⟨hc1, hck⟩ := hc.append
  simp only [List.append_assoc] at hc1
  obtain ⟨hmc, hc2⟩ := hc1.append; obtain ⟨hsc, hcc⟩ := hc2.append
  simp only [wpRo] at hwp; obtain ⟨f, hget, P, X', hspec, hk, hX⟩ := hwp
  have hcal := List.all_eq_true.mp hallCal f (List.mem_of_getElem? hget)
  have hzl : zlS = false := by
    cases ht : tables with
    | nil => simp [ht] at hmemT | cons _ _ => simp [isZeroLeafStack, isZeroLeaf]
  obtain ⟨hf, hbd⟩ := hy.callees f as bs (calleeAllowed_mem hcal)
  simp only [effFrameStack, hzl, Bool.false_eq_true, ↓reduceIte] at hbd
  have hbd' : frame T hL + T.frame.raBytes + bound f ≤ n := by
    simpa [frame, Hints.toLocalHints_totalSlots] using hbd
  obtain ⟨hidx_alloc, hidx_narg, hidx_nscr, hidx_ncs, _, _⟩ := T.frameSpec.callIdxReg_disj hir
  have hmd4 : st4.memDefs = .empty :=
    (bindAbiParams_memDefs hb).trans (afterCallStateStack_memDefs ..)
  have hfc0 := filterRegCall_ok hal hargs htg
  rcases hfc : filterRegCall argLocs args₁ args₂ with ⟨as', locs', args₁', args₂'⟩
  rw [hfc] at hfc0; obtain ⟨hal', hargs', ⟨tgts', htg', hsub⟩, hcanEq, habIff, hv128⟩ := hfc0
  refine stepPre_ok hy.spE hp hmc hA hI fun s1 σ1 hA1 hI1 =>
    shuffle_ok hy.spE hsh hsc hA1 hI1 fun s2 σ2 hok hA2 hI2 => ?_
  rw [hzl] at hI2
  have hsw : StackWordsHold 0 (σ2.take (T.toIsa.stackArgCount as)) argLocs (vals args₁) := by
    have hcnt : abiLocStackCount argLocs = T.toIsa.stackArgCount as :=
      abiLocStackCount_assignSigStack T.toIsa hal
    have hσlen : σ2.length = hints.nslots + hints.outSlots := hI2.1
    simpa [hcnt] using stackWordsHold_of_targets hal hargs htg
      (fun p hp => hok p (List.mem_cons_of_mem _ hp)) (by rw [hcnt]; omega)
  let canonArgs := canonAbiCode T.toIsa locs' (abiSkips T.toIsa st2.regs st2.zeroExt32 args₂' locs')
  let idxCanon := if abiHeld T.toIsa st2.regs st2.zeroExt32 i32 idxReg idxSa then []
    else (T.frame.canonAbi i32 idxReg).1
  let vzCode := T.frame.preCallVzero (usesYmm && abiVecs128Ok as)
  obtain ⟨hc12v, hcTbl⟩ := (show (canonArgs ++ idxCanon ++ vzCode ++
    T.frame.callTable tbl.name idxReg).IsInfixAt _ _ by
      dsimp only [canonArgs, idxCanon, vzCode]; rw [← hcanEq]
      simpa only [List.append_assoc] using hcc).append
  obtain ⟨hc12, hcVz⟩ := hc12v.append; obtain ⟨hcCan, hcIdx⟩ := hc12.append
  have stepCall : ∀ s10, TRel (T.mach.AbiHolds s10) locs' (vals args₁') →
      AbiGprHolds (T.mach.getGpr s10 idxReg) i32 idx₁.val →
      (∀ r ∈ T.frame.calleeSaved, T.mach.getGpr s10 r = T.mach.getGpr s2 r) →
      Inv T hL s₀ ra n (Eq ro.mem ⋆ RfAt T hL s₀ false spCur Rest) m s10 σ2 false →
      T.mach.Run host (k + mc.length + sc.length + (canonArgs ++ idxCanon).length) s10
        (FnPost T host s₀ ra n nX (Eq ro.mem ⋆ Rf) Q X) := fun s10 hab10 hidx10 hcs10 hI10 =>
    vzero_abi_ok_s hv128 (by simpa only [canonArgs, idxCanon] using hcVz) hab10
      fun s3 hab1 hkg1 hm1'' => by
      have hI3 := hI10.keep hm1'' fun r _ => hkg1 r
      refine T.frameSpec.callTable_spec hir (by
          simpa only [canonArgs, idxCanon, vzCode, List.length_append, ← Nat.add_assoc] using hcTbl)
        (by rw [hkg1 idxReg]; exact hidx10)
        (callStack_prep_mem hI3 hbd' (by have := hy.stack_bound; omega))
        fun s4 hsp4 hfr4 hra4 hm4 => ?_
      have hsp3' : T.mach.getGpr s3 T.frame.sp = base T hL s₀ := hI3.2.1; rw [hsp3'] at hsp4
      refine eventually_trans _ _ _ _ (hy.tablesOk tbl hmemT idx₁.val.toNat f hget s4)
        fun stT ⟨hpcT, hfrT, hmemT'⟩ => ?_
      have hrun := callStack_post_ok hy hal hrl hkOut hb hzl hf hbd' hA2
        (fun r hr => (hkg1 r).trans (hcs10 r hr)) hI3 (by rw [hfrT.1 _ T.frameSpec.sp_disj.1, hsp4])
        (fun r hr => by rw [hfrT.1 r (cs_not_scratch hr),
          hfr4.1 r (by simp [cs_ne_sp hr, cs_not_ra hr, cs_not_scratch hr])])
        (habIff _ (trel_keep abiHolds_keep (fun r hr => by
          have ha : IsAbi T r := .inl (abiGprs_sub hal' r hr)
          rw [hfrT.1 r ha.not_scratch, hfr4.1 r (by simp [ha.ne_sp, ha.not_ra, ha.not_scratch])])
          (fun v => (hfrT.2.1 v List.not_mem_nil).trans (hfr4.2.1 v List.not_mem_nil)) hab1))
        hsw (T.frameSpec.raReg_of_raRegs _ _ _
          (fun r hr => hfrT.1 r (T.frameSpec.ra_disj r hr).2.1) hra4)
        (by rw [hmemT', hfrT.1 _ T.frameSpec.sp_disj.1]; exact hm4) hspec
        (fun g cs xs m' hX' => by
          simpa [RfTop, isZeroLeaf_effExtStack, hzl] using
            hRec.reclaimX g cs xs m' (hX g cs xs m' hX'))
        fun rets m' s5 σ5 hP hA5 hI5 => run_congr (by
            dsimp only [canonArgs, idxCanon]; rw [← hcanEq]; simp only [List.length_append]; omega)
          (ih rets (Tup.levels bs nv) (nv + bs.length) nl (ip + 1) st4 ft fwd fwdTgts spCur Rest
            Q_cur X_cur ck nv' nl' ip' _ s5 σ5 m' hlk hck (FT_congr (by simp; omega) hft) hFb hSc
            hRec (hD.weaken fun _ hp => List.mem_append_right _ hp) hA5
            (hmd4 ▸ MemDefsOk.empty _ _ _) (by simpa only [hzl] using hI5) (hk rets m' hP))
      rw [← T.mach.mk_eta stT, hpcT]; exact hrun
  refine callStack_canon_ok hal' hargs' htg'
    (fun p hp => hok p (List.mem_cons_of_mem _ (hsub p hp))) hA2 hI2 hcCan
    fun s3 hab3 hk3 hcs3 hI3 => ?_
  have hidxKeep : T.mach.getGpr s3 idxReg = T.mach.getGpr s2 idxReg :=
    hk3 idxReg (by simp [hidx_narg, hidx_nscr])
  by_cases hskip : abiHeld T.toIsa st2.regs st2.zeroExt32 i32 idxReg idxSa = true
  · simpa only [canonArgs, idxCanon, hskip, ↓reduceIte, List.append_nil] using
      stepCall s3 hab3 (by rw [hidxKeep]; exact abiHeld_ok hA2 hidx hsa hskip) hcs3 hI3
  · refine T.frameSpec.canonAbi_spec
      (.inr ⟨32, by simpa [Isa.isLegalTy, i32] using hi32, rfl⟩) hidx_nscr
      (by rw [hidxKeep]; exact locVal_of_locOk hidx hsa (hok _ List.mem_cons_self))
      (by simpa only [canonArgs, idxCanon, hskip, Bool.false_eq_true, ↓reduceIte] using hcIdx)
      fun s3' hq3 hfr3 => ?_
    have hrun := stepCall s3'
      (trel_keep abiHolds_keep (fun r hr =>
        let hrA := abiGprs_sub hal' r hr
        hfr3.1 r (by simp [show r ≠ idxReg from fun e => hidx_narg (e ▸ hrA),
          IsAbi.not_scratch (.inl hrA)])) (fun v => hfr3.2.1 v List.not_mem_nil) hab3)
      hq3.1 (fun r hr => by rw [hfr3.1 r (by
        simp [show r ≠ idxReg from fun e => hidx_ncs (e ▸ hr), cs_not_scratch hr]), hcs3 r hr])
      (Inv.keep hI3 hq3.2 fun r hr => hfr3.1 r (by
        simp only [List.mem_cons, not_or]
        exact ⟨fun he => (by subst he; rw [show isMoveGpr T.toIsa hints.toLocalHints.saved r = true
            by simp [isMoveGpr, isAllocGpr, hidx_alloc]] at hr; cases hr),
          fun hsc => (by rw [isMoveGpr_scratch hsc] at hr; cases hr)⟩))
    simpa only [canonArgs, idxCanon, hskip, Bool.false_eq_true, ↓reduceIte,
      List.length_append, Nat.add_assoc] using hrun
private theorem lowerExprStack_jnz_ok
    (hy : StackHyps T host hints E Γ s₀ n nX k_in bound tables ro)
    {G : VCtx} {D : Ctx Cont LNat} {c₁ : Arg Val .bool} {c₂ : Arg VNat .bool}
    {t₁ e₁ : Expr Val Cont rs} {t₂ e₂ : Expr VNat LNat rs}
    (hcr : ArgRel G .bool c₁ c₂) (ht : Wf G D t₁ t₂) (he : Wf G D e₁ e₂)
    (iht : MS G D t₁ t₂) (ihe : MS G D e₁ e₂) :
    MS G D (.jnz c₁ t₁ e₁) (.jnz c₂ t₂ e₂) := by
  intro nv nl ip st ft fwd fwdTgts spCur Rest Q_cur X_cur c nv' nl' ip' k s σ m hl hc hft hFb hSc
    hRec hD hA hM hI hwp
  cases hcr with
  | imm b =>
    peelPre hp ip st => mc st1 at hl
    obtain ⟨cb, hlb, rfl⟩ := prepend_ok hl; obtain ⟨hmc, hcb⟩ := List.IsInfixAt.append hc
    simp only [wpRo, Arg.val] at hwp
    have hM1 : MemDefsOk G (roLoadMem ro.mem m) nv st1.memDefs := stepPre_memDefs hp ▸ hM
    refine stepPre_ok hy.spE hp hmc hA hI fun s1 σ1 hA1 hI1 => ?_
    have hft' : FT T host fn ft (k + mc.length + cb.length) :=
      FT_congr (by simp [List.length_append]; omega) hft
    cases b <;> dsimp only [ite, dite] at hlb
    · exact ihe nv nl (ip + 1) st1 ft fwd fwdTgts spCur Rest Q_cur X_cur cb nv' nl' ip' _ s1 σ1 m
        hlb hcb hft' hFb hSc hRec hD hA1 hM1 hI1 (hwp.2 rfl)
    · exact iht nv nl (ip + 1) st1 ft fwd fwdTgts spCur Rest Q_cur X_cur cb nv' nl' ip' _ s1 σ1 m
        hlb hcb hft' hFb hSc hRec hD hA1 hM1 hI1 (hwp.1 rfl)
  | @var cv cx hmem =>
    peelPre hp ip st => mc st1 at hl
    peelO hfc : findJnzCond T.toIsa hints.toLocalHints.nslots st1 cx => cond at hl
    peelO4 hs : jnzSetup T.toIsa hL fn nl (jnzIpT nv nl ip t₂ e₂) (ip + 1)
      st1 t₂ e₂ ft cond fwd => inv tgt br stBr at hl
    peelO4 hle : lowerExprStack T.toIsa hints E fn e₂ nv (nl + 1) (ip + 1) stBr _ fwd fwdTgts
      tables usesYmm spCur k_in => ce nv1 nl1 ip1 at hl
    peelO4 hlt : lowerExprStack T.toIsa hints E fn t₂ nv1 nl1 ip1 stBr _ fwd fwdTgts tables
      usesYmm spCur k_in => ct nv2 nl2 ip2 at hl
    obtain ⟨cf, hfin, rfl⟩ := prepend_ok hl; obtain ⟨hmc, hcf⟩ := List.IsInfixAt.append hc
    simp only [wpRo, Arg.val] at hwp; obtain ⟨hnv1, hnl1⟩ := lowerExprStack_nv_le hle
    have hFb1 := hFb.mono (Nat.le_succ _); have hSc1 := hSc.mono (Nat.le_succ _)
    have hFb2 := hFb.mono (by omega : nl ≤ nl1); have hSc2 := hSc.mono (by omega : nl ≤ nl1)
    have hM1 : MemDefsOk G (roLoadMem ro.mem m) nv st1.memDefs := stepPre_memDefs hp ▸ hM
    have hMBr : MemDefsOk G (roLoadMem ro.mem m) nv stBr.memDefs :=
      ((jnzSetup_memDefs hs).trans (stepPre_memDefs hp)) ▸ hM
    have hMBr1 := hMBr.grow hnv1 (fun _ h => Or.inl h) (fun _ h => h)
    refine stepPre_ok hy.spE hp hmc hA hI fun s1 σ1 hA1 hI1 => ?_
    obtain ⟨hdisj, hI1'⟩ := inv_ro_iff.mp hI1
    let runE ftE kE s' hA' hI' hleE hceE hftE hwpE :=
      ihe nv (nl + 1) (ip + 1) stBr ftE fwd fwdTgts spCur Rest Q_cur X_cur ce nv1 nl1 ip1 kE s' σ1 m
        hleE hceE hftE hFb1 hSc1 hRec hD hA' hMBr (inv_ro_iff.mpr ⟨hdisj, hI'⟩) hwpE
    let runT ftT kT s' hA' hI' hltT hctT hftT hwpT :=
      iht nv1 nl1 ip1 stBr ftT fwd fwdTgts spCur Rest Q_cur X_cur ct nv2 nl2 ip2 kT s' σ1 m
        hltT hctT hftT hFb2 hSc2 hRec hD (Agree.mono_nv hA' hnv1) hMBr1
        (inv_ro_iff.mpr ⟨hdisj, hI'⟩) hwpT
    cases tgt with
    | none => cases inv with
      | false =>
        simp only [Bool.false_eq_true, ite_false] at hle hlt hfin
        obtain ⟨hcfe, rfl, rfl, rfl⟩ := finishJnzBranch_none hfin; rw [hcfe] at hcf hft
        obtain ⟨hbr, h2⟩ := List.IsInfixAt.append hcf; obtain ⟨hce, h3⟩ := List.IsInfixAt.append h2
        obtain ⟨hlab, hct⟩ := List.IsInfixAt.cons h3
        exact branch_ok hy.toBase hmem hA1 hI1' hM1 hfc hbr hlab hs fun s' hA' hI' =>
          ⟨fun htk => T.frameSpec.label_spec hlab (runT ft _ s' hA' hI' hlt hct
            (FT_congr (by simp; omega) hft) (hwp.1 (by simpa using htk))),
           fun hnt => runE none _ s' hA' hI' hle hce (FT_none _) (hwp.2 (by simpa using hnt))⟩
      | true =>
        simp only [ite_true] at hle hlt hfin
        obtain ⟨hcfe, rfl, rfl, rfl⟩ := finishJnzBranch_none hfin; rw [hcfe] at hcf hft
        obtain ⟨hbr, h2⟩ := List.IsInfixAt.append hcf; obtain ⟨hct, h3⟩ := List.IsInfixAt.append h2
        obtain ⟨hlab, hce⟩ := List.IsInfixAt.cons h3
        exact branch_ok hy.toBase hmem hA1 hI1' hM1 hfc hbr hlab hs fun s' hA' hI' =>
          ⟨fun htk => T.frameSpec.label_spec hlab (runE ft _ s' hA' hI' hle hce
            (FT_congr (by simp; omega) hft) (hwp.2 (by simpa using htk))),
           fun hnt => runT none _ s' hA' hI' hlt hct (FT_none _) (hwp.1 (by simpa using hnt))⟩
    | some j =>
      have hth := jnzSetup_thread hs
      cases inv with
      | false =>
        simp only [Bool.false_eq_true, ite_false] at hle hlt hfin
        obtain ⟨rfl, rfl, rfl, rfl⟩ := finishJnzBranch_some hfin
        obtain ⟨hbr, hce⟩ := List.IsInfixAt.append hcf
        obtain ⟨_, hlab, hrun⟩ := thread_ok (Ψ := fun _ _ _ _ _ _ _ => False) (Q_cur := Q_cur)
          (X_cur := X_cur) hy.toBase ht hD (hth.1 rfl)
        exact branch_ok hy.toBase hmem hA1 hI1' hM1 hfc hbr hlab hs fun s' hA' hI' =>
          ⟨fun htk => hrun (wpRo_to_wpRoInd _ _ (hwp.1 (by simpa using htk))) nv s' σ1 hA'
            (by rw [isZeroLeaf_effExtStack]; exact inv_ro_iff.mpr ⟨hdisj, hI'⟩),
           fun hnt => runE ft _ s' hA' hI' hle hce (FT_congr (by simp [Nat.add_assoc]) hft)
            (hwp.2 (by simpa using hnt))⟩
      | true =>
        simp only [ite_true] at hle hlt hfin
        obtain ⟨rfl, rfl, rfl, rfl⟩ := finishJnzBranch_some hfin
        obtain ⟨hbr, hct⟩ := List.IsInfixAt.append hcf
        obtain ⟨_, hlab, hrun⟩ := thread_ok (Ψ := fun _ _ _ _ _ _ _ => False) (Q_cur := Q_cur)
          (X_cur := X_cur) hy.toBase he hD (hth.2 rfl)
        exact branch_ok hy.toBase hmem hA1 hI1' hM1 hfc hbr hlab hs fun s' hA' hI' =>
          ⟨fun htk => hrun (wpRo_to_wpRoInd _ _ (hwp.2 (by simpa using htk))) nv s' σ1 hA'
            (by rw [isZeroLeaf_effExtStack]; exact inv_ro_iff.mpr ⟨hdisj, hI'⟩),
           fun hnt => runT ft _ s' hA' hI' hlt hct (FT_congr (by simp [Nat.add_assoc]) hft)
            (hwp.1 (by simpa using hnt))⟩
private theorem lowerExprStack_correct
    (hy : StackHyps T host hints E Γ s₀ n nX k_in bound tables ro)
    {G : VCtx} {D : Ctx Cont LNat} {e₁ : Expr Val Cont rs} {e₂ : Expr VNat LNat rs}
    (hwf : Wf G D e₁ e₂) : MS G D e₁ e₂ := by
  refine Wf.induct (motive := fun G D e₁ e₂ _ => MS G D e₁ e₂)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hwf
  · intro G D ts op₁ op₂ k₁ k₂ hop _ ih nv nl ip st ft fwd fwdTgts spCur Rest Q_cur X_cur c nv' nl'
      ip' k s σ m hl hc hft hFb hSc hRec hD hA hM hI hwp
    peelPre hp ip st => mc st1 at hl
    peelO2 hlop : lowerOp T.toIsa hL nv ip st1 op₂ _ (hints.toLocalHints.mulHiIps.getD ip false) =>
      co st2 at hl
    obtain ⟨ck, hlk, rfl⟩ := prepend_ok hl; obtain ⟨hc1, hck⟩ := hc.append
    obtain ⟨hmc, hco⟩ := hc1.append; simp only [wpRo] at hwp
    refine stepPre_ok hy.spE hp hmc hA hI fun s1 σ1 hA1 hI1 => ?_
    obtain ⟨hdisj, hI1'⟩ := inv_ro_iff.mp hI1
    exact lowerOp_ok hy.spE hy.toBase.saved_cs hop hlop hco hA1 (stepPre_memDefs hp ▸ hM) hI1' hwp
      fun rvs s2 hP hA2 hM2 hI2 => run_congr (by simp [Nat.add_assoc])
        (ih rvs (Tup.levels ts nv) (nv + ts.length) nl (ip + 1) st2 ft fwd fwdTgts spCur Rest Q_cur
          X_cur ck nv' nl' ip' _ s2 σ1 m hlk hck (FT_congr (by simp [Nat.add_assoc]) hft) hFb hSc
          hRec (hD.weaken fun _ hp => List.mem_append_right _ hp) hA2 hM2
          (inv_ro_iff.mpr ⟨hdisj, hI2⟩) hP)
  · intro G D sym k₁ k₂ _ ih nv nl ip st ft fwd fwdTgts spCur Rest Q_cur X_cur c nv' nl' ip' k s σ m
      hl hc hft hFb hSc hRec hD hA hM hI hwp
    peelPre hp ip st => mc st1 at hl; peelO2 hlr : lowerRoAddr T.toIsa hL nv st1 sym => co st2 at hl
    obtain ⟨ck, hlk, rfl⟩ := prepend_ok hl; obtain ⟨hc1, hck⟩ := hc.append
    obtain ⟨hmc, hco⟩ := hc1.append; simp only [wpRo] at hwp; obtain ⟨p, hpAddr, hwk⟩ := hwp
    refine stepPre_ok hy.spE hp hmc hA hI fun s1 σ1 hA1 hI1 => ?_
    obtain ⟨hdisj, hI1'⟩ := inv_ro_iff.mp hI1
    exact lowerRoAddr_ok hy.toBase.saved_cs (hy.roAddrOk sym p hpAddr) hlr hco hA1
      (stepPre_memDefs hp ▸ hM) hI1' fun s2 hA2 hM2 hI2 => run_congr (by simp [Nat.add_assoc])
        (ih p nv (nv + 1) nl (ip + 1) st2 ft fwd fwdTgts spCur Rest Q_cur X_cur ck nv' nl' ip' _
          s2 σ1 m hlk hck (FT_congr (by simp [Nat.add_assoc]) hft) hFb hSc hRec
          (hD.weaken fun _ hp => List.mem_cons_of_mem _ hp) hA2 hM2 (inv_ro_iff.mpr ⟨hdisj, hI2⟩)
          hwk)
  · intro _ _ _ _ _ _ _; unfold MotiveStack; intros; rename_i hwp; exact hwp.elim
  · intro G D t a₁ a₂ k₁ k₂ ha _ ih nv nl ip st ft fwd fwdTgts spCur Rest Q_cur X_cur c nv' nl' ip'
      k s σ m hl hc hft hFb hSc hRec hD hA hM hI hwp
    peelPre hp ip st => mc st1 at hl
    peelO2 hll : lowerLoad T.toIsa hL nv ip st1 t a₂
      (loadSextNext T.toIsa hL nv ip st1 t a₂ (k₂ nv)) => co st2 at hl
    obtain ⟨ck, hlk, rfl⟩ := prepend_ok hl; obtain ⟨hc1, hck⟩ := hc.append
    obtain ⟨hmc, hco⟩ := hc1.append; simp only [wpRo] at hwp; obtain ⟨v, hv, hwk⟩ := hwp
    refine stepPre_ok hy.spE hp hmc hA hI fun s1 σ1 hA1 hI1 => ?_
    obtain ⟨hdisj, hI1'⟩ := inv_ro_iff.mp hI1
    exact lowerLoad_ok hy.spE hy.toBase.saved_cs ha hll hco hA1 (stepPre_memDefs hp ▸ hM) hI1' hv
      fun s2 hA2 hM2 hI2 => run_congr (by simp [Nat.add_assoc]) (ih v nv (nv + 1) nl (ip + 1) st2 ft
        fwd fwdTgts spCur Rest Q_cur X_cur ck nv' nl' ip' _ s2 σ1 m hlk hck
        (FT_congr (by simp [Nat.add_assoc]) hft) hFb hSc hRec
        (hD.weaken fun _ hp => List.mem_cons_of_mem _ hp) hA2 hM2 (inv_ro_iff.mpr ⟨hdisj, hI2⟩) hwk)
  · intro G D t v₁ v₂ a₁ a₂ k₁ k₂ hv ha _ ih nv nl ip st ft fwd fwdTgts spCur Rest Q_cur X_cur c
      nv' nl' ip' k s σ m hl hc hft hFb hSc hRec hD hA hM hI hwp
    peelPre hp ip st => mc st1 at hl
    peelO2 hls : lowerStore T.toIsa st1 (hints.toLocalHints.variant.getD ip .default) t v₂ a₂ =>
      co st2 at hl
    obtain ⟨ck, hlk, rfl⟩ := prepend_ok hl; obtain ⟨hc1, hck⟩ := hc.append
    obtain ⟨hmc, hco⟩ := hc1.append; simp only [wpRo] at hwp
    refine stepPre_ok hy.spE hp hmc hA hI fun s1 σ1 hA1 hI1 => ?_
    obtain ⟨hdisj, hI1'⟩ := inv_ro_iff.mp hI1; have hdisjM := Std.ExtHashMap.disjoint_symm hdisj
    have hdisj' : ro.mem.inter (storeMem m t a₁.val v₁.val) = ∅ :=
      Std.ExtHashMap.disjoint_symm (storeMem_inter_eq_empty_of_disjoint hdisjM hwp.1)
    have hsmEq : storeMem (roLoadMem ro.mem m) t a₁.val v₁.val =
        roLoadMem ro.mem (storeMem m t a₁.val v₁.val) := by
      rw [roLoadMem_comm_of_disjoint hdisjM, ← storeMem_union_of_disjoint hdisjM hwp.1,
        roLoadMem_comm_of_disjoint (Std.ExtHashMap.disjoint_symm hdisj')]
    refine lowerStore_ok hy.spE hv ha hls hco hA1 (stepPre_memDefs hp ▸ hM) hI1'
      (by rw [roLoadMem_comm_of_disjoint hdisjM]; exact storeOk_union_of_disjoint hdisjM hwp.1)
      fun s2 hA2 hM2 hI2 => ?_
    rw [hsmEq] at hM2 hI2
    exact run_congr (by simp [Nat.add_assoc]) (ih nv nl (ip + 1) st2 ft fwd fwdTgts spCur Rest Q_cur
      X_cur ck nv' nl' ip' _ s2 σ1 _ hlk hck (FT_congr (by simp [Nat.add_assoc]) hft) hFb hSc hRec
      hD hA2 hM2 (inv_ro_iff.mpr ⟨hdisj', hI2⟩) hwp.2)
  · intro _ _ _ _ _ _ _ _ _ _ hargs _ ih; exact lowerExprStack_call_ok hy hargs ih
  · intro _ _ _ _ _ _ _ _ _ _ _ hidx hargs _ ih; exact lowerExprStack_callTable_ok hy hidx hargs ih
  · intro _ _ _ _ _ _ _ _ _ _ _ _ _ _; unfold MotiveStack; intros; rename_i hwp; exact hwp.elim
  · intro _ _ _ _ _ _ _ _ _ _ _ ihb ihk; exact lowerExprStack_stackalloc_ok hy ihb ihk
  · intro _ _ _ _ _ _ _ _ hcr ht he iht ihe; exact lowerExprStack_jnz_ok hy hcr ht he iht ihe
  · intro G D ts j₁ j₂ args₁ args₂ hj hargs nv nl ip st ft fwd fwdTgts spCur Rest Q_cur X_cur c nv'
      nl' ip' k s σ m hl hc hft _ _ _ hD hA _hM hI hwp
    peelPre hp ip st => mc st1 at hl; peelO hen : hints.toLocalHints.entry.find? j₂ => en at hl
    peelO hjt : jumpTargets T.toIsa args₂ en.ploc => argTgts at hl; peelF hlocs at hl
    peelO2 hsh : shuffle T.toIsa hints.toLocalHints.nslots hints.toLocalHints.saved st1
      (en.live ++ argTgts) (hints.toLocalHints.deadFlags.getD ip false) => sc st2 at hl
    peelF hez at hl; cases hl; obtain ⟨⟨kℓ, hlabℓ⟩, G', hGs, rfl⟩ := hD ts j₁ j₂ hj
    simp only [wpRo] at hwp; simp only [List.append_assoc] at hc hft
    obtain ⟨hmc, hc2⟩ := hc.append; obtain ⟨hsc, hc3⟩ := hc2.append
    simp only [List.all_eq_true] at hlocs
    refine stepPre_ok hy.spE hp hmc hA hI fun s1 σ1 hA1 hI1 =>
      shuffle_ok hy.spE hsh hsc hA1 hI1 fun s2 σ2 hok hA2 hI2 => ?_
    obtain ⟨hlZ, hpZ⟩ := entryZOk_ok hA2 hargs hjt hez
    by_cases hfj : (ft == some (tgtLab fwd j₂)) = true
    · simp only [hfj, ite_true, List.append_nil] at hft hc3
      exact enter_labJ hy.toBase hGs hargs hen hjt hok hlZ hpZ
        (by rw [isZeroLeaf_effExtStack]; exact hI2)
        (by simpa [Nat.add_assoc] using hft (tgtLab fwd j₂) (by simpa using hfj)) hwp
    · simp only [hfj, Bool.false_eq_true, ite_false] at hc3
      exact T.gprSpec.jmp_spec hc3 (labelAddr_of_unique hy.unique hlabℓ) fun s3 hfr hm =>
        enter_labJ hy.toBase hGs hargs hen hjt
          (fun p hp => LocOk.frame hfr (hok p hp) (jumpLocOk_spec (hlocs p hp)).1
            (fun _ _ => List.not_mem_nil) (fun _ _ => FlagMask.disjoint_none _))
          (LiveZOk.frame hfr (fun _ => Or.inr trivial)
            (fun p hp r hr => (jumpLocOk_spec (hlocs p (List.mem_append_left _ hp))).1 r hr) hlZ)
          (paramsZOk_frame_jump hfr hjt
            (fun p hp r hr => (jumpLocOk_spec (hlocs p (List.mem_append_right _ hp))).1 r hr) hpZ)
          (by rw [isZeroLeaf_effExtStack]; exact hI2.keep hm (keep_of_frame_scratch hfr)) hlabℓ hwp
  · intro G D vs₁ vs₂ hvs nv nl ip st ft fwd fwdTgts spCur Rest Q_cur X_cur c nv' nl' ip' k s σ m
      hl hc _ _ _ hRec _ hA _hM hI hwp
    peelPre hp ip st => mc st1 at hl; peelO hrl : T.toIsa.assignRets rs => retLocs at hl
    replace hl := lowerTailStack_ok hl; dsimp only [lowerTail] at hl
    peelO htg : abiTargets T.toIsa vs₂ retLocs => tgts at hl
    peelO2 hsh : shuffle T.toIsa hints.toLocalHints.nslots hints.toLocalHints.saved st1 tgts
      (hints.toLocalHints.deadFlags.getD ip false) => sc st2 at hl
    cases hl; simp only [List.append_assoc] at hc
    obtain ⟨hmc, hc2⟩ := hc.append; obtain ⟨hsc, hc3⟩ := hc2.append
    simp only [wpRo] at hwp; obtain ⟨m_fn, hQfn, hmap⟩ := hRec.reclaimQ _ m hwp
    refine stepPre_ok hy.spE hp hmc hA hI fun s1 σ1 hA1 hI1 =>
      shuffle_ok hy.spE hsh hsc hA1 hI1 fun s2 σ2 hok hA2 hI2 =>
        ret_ok hy.toBase hvs hrl htg (by simpa only [List.append_assoc] using hc3) hok hA2
          (by rw [← rfTop_ro_comm]; rw [← isZeroLeaf_effExtStack] at hI2
              exact hI2.reframe (reframe_ro hmap)) hQfn
  · intro G D f as args₁ args₂ hargs nv nl ip st ft fwd fwdTgts spCur Rest Q_cur X_cur c nv' nl'
      ip' k s σ m hl hc _ _ _ hRec _ hA _hM hI hwp
    peelPre hp ip st => mc st1 at hl
    peelO hal : T.toIsa.assignArgs as => argLocs at hl; peelF hex at hl
    replace hl := lowerTailStack_ok hl; dsimp only [lowerTail] at hl
    peelO htg : abiTargets T.toIsa args₂ argLocs => tgts at hl
    peelO2 hsh : shuffle T.toIsa hints.toLocalHints.nslots hints.toLocalHints.saved st1 tgts
      (hints.toLocalHints.deadFlags.getD ip false) => sc st2 at hl
    cases hl; simp only [List.append_assoc] at hc
    obtain ⟨hmc, hc2⟩ := hc.append; obtain ⟨hsc, hc3⟩ := hc2.append
    simp only [wpRo] at hwp; obtain ⟨m_fn, hXfn, hmap⟩ := hRec.reclaimX f as _ m hwp
    refine stepPre_ok hy.spE hp hmc hA hI fun s1 σ1 hA1 hI1 =>
      shuffle_ok hy.spE hsh hsc hA1 hI1 fun s2 σ2 hok hA2 hI2 =>
        exit_ok hy.toBase hargs hex hal htg (by simpa only [List.append_assoc] using hc3) hok hA2
          (by rw [← rfTop_ro_comm]; rw [← isZeroLeaf_effExtStack] at hI2
              exact hI2.reframe (reframe_ro hmap)) hXfn
  · intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hwp
    exact absurd hwp (by simp [wpRo])
  · intro _ _ _ _ _ _ _ hb _ ihb ihk; exact lowerExprStack_group_ok hy hb ihb ihk

end Soundness

/-! ## 7. Main Function-Level Soundness Theorems -/

/-- **Main theorem (with stack arguments, call tables & SLRO `.rodata`):** a successfully lowered
well-formed function satisfies `Target.FnSpecRoStack`. -/
public theorem lowerFnStack_tables_ro_correct (T : Target) (host : T.mach.Host)
    (hints : T.toIsa.Hints) (E : Ext) (tables : List CallTable) (ro : RoState)
    (f : Fn) (Γ : Env) (n nX : Nat) (bound : Sym → Nat)
    {code : List T.Directive} {k₀ : Nat} (hfs : FrameStackOk T)
    (hwf : f.Wf) (hl : lowerFnStack T.toIsa hints E f tables = .ok code)
    (hc : code.IsInfixAt (T.mach.prog host) k₀) (hu : T.LabelsUnique host)
    (hfr : effFrameStack T.toIsa hints E tables (T.toIsa.stackArgCount f.as) ≤ n)
    (hn : n + T.frame.raBytes + 8 * T.toIsa.stackArgCount f.as ≤ 2 ^ 64)
    (hcal : ∀ g as bs, (g, as, bs) ∈ E.callees →
      T.FnSpecRoStack host ro g (Γ g as bs) (bound g) nX ∧
        effFrameStack T.toIsa hints E tables (T.toIsa.stackArgCount f.as) +
          T.frame.raBytes + bound g ≤ n)
    (hex : ∀ g, g ∈ E.exits → T.Defined host g ∧ nX ≤ n)
    (htables : T.TablesOk host tables) (hro : T.RoAddrOk host ro) :
    T.FnSpecRoStack host ro f.name (Func.specRo ro Γ f.body) n nX := by
  unfold lowerFnStack at hl; dsimp only at hl; peelF hsv at hl
  simp only [Bool.and_eq_true, List.all_eq_true] at hsv
  peelO hal : T.toIsa.assignArgsStack f.as => argLocs at hl
  peelO hrl : T.toIsa.assignRets f.rs => retLocs at hl; split at hl; · cases hl
  rename_i unpackCode huc
  peelO hb : bindAbiParamsStack T.toIsa hints.outSlots hints.nslots argLocs 0
    { regs := [], slots := .empty, defs := .empty, vecWidths := .empty } => st0 at hl
  peelO4 hle : lowerExprStack T.toIsa hints E f.name (f.body VNat LNat (Tup.levels f.as 0))
    f.as.length 0 0 st0 none .empty .empty tables (fnUsesYmm hints.toLocalHints f) 0
    (T.toIsa.stackArgCount f.as) => c nv' nl' ip' at hl
  cases hl; intro args m Q X hspec locs s ra R hargs hra hspE hmem
  have : locs = argLocs := Option.some.inj (hargs.1.symm.trans hal); subst locs
  have hy : StackHyps T host hints E Γ s n nX (T.toIsa.stackArgCount f.as) bound tables ro :=
    { frameStackOk := hfs, unique := hu, spE := hspE, frame_le := hfr, stack_bound := hn,
      saved_cs := fun r hr => by simpa using hsv.2 r hr, saved_nodup := listNodup_nodup hsv.1,
      callees := hcal, exits := hex, tablesOk := htables, roAddrOk := hro }
  have hmd0 : st0.memDefs = .empty := bindAbiParamsStack_memDefs f.as argLocs 0 _ st0 hb
  obtain ⟨hlab, hrest⟩ := List.IsInfixAt.cons hc; rw [labelAddr_of_unique hu hlab]
  refine eventually_trans _ (FnPost T host s ra n nX (Eq ro.mem ⋆
    (region (T.mach.getGpr s T.frame.sp + BitVec.ofNat 64 T.frame.raBytes)
      (8 * T.toIsa.stackArgCount f.as) ⋆ R)) Q X) _ _ ?_ fun _ hp => .done _ (by
    rcases hp with ⟨hpc, rets, m', hQ, hrets, hrest', hmem'⟩ |
      ⟨sym', cs, xs, m', hX, hdef, hpc, hargs', hsp, ra', n', F, hnX, hb', hra', hmem'⟩
    · exact Or.inl ⟨hpc, rets, m', hQ, hrets, hrest', by
        rw [exitStack_split hn]; exact sep_cast hmem' (by ac_rfl)⟩
    · exact Or.inr ⟨sym', cs, xs, m', hX, hdef, hpc, hargs', hsp, ra', n',
        F ⋆ region (T.mach.getGpr s T.frame.sp + BitVec.ofNat 64 T.frame.raBytes)
          (8 * T.toIsa.stackArgCount f.as), hnX, hb', hra', sep_cast hmem' (by ac_rfl)⟩)
  refine T.frameSpec.label_spec hlab ?_; obtain ⟨hpro, hbody⟩ := List.IsInfixAt.append hrest
  refine fn_entry_stack_ok hy hargs hra hmem (by
    split at huc
    · rename_i h0; cases huc; exact Or.inl ⟨beq_iff_eq.mp h0, rfl⟩
    · rename_i h0; peelF hble at huc; peelO htmp : T.frame.callIdxReg? => tmp at huc; cases huc
      exact Or.inr ⟨fun h => h0 (beq_iff_eq.mpr h), Nat.ble_eq.mp hble, tmp, rfl, rfl⟩)
    hb hpro fun s' σ hA hI => ?_
  let RfIn : Mem 64 → Prop := region (T.mach.getGpr s T.frame.sp + BitVec.ofNat 64 T.frame.raBytes)
    (8 * T.toIsa.stackArgCount f.as) ⋆ R
  let Rest0 : Mem 64 → Prop := if isZeroLeafStack T.toIsa hints E tables
    (T.toIsa.stackArgCount f.as) then RfIn else SlabPad T hints.toLocalHints s ⋆ RfIn
  have hRfEq : RfAt T hints.toLocalHints s
      (isZeroLeafStack T.toIsa hints E tables (T.toIsa.stackArgCount f.as)) 0 Rest0 =
      RfTop T hints.toLocalHints s
        (isZeroLeafStack T.toIsa hints E tables (T.toIsa.stackArgCount f.as)) RfIn := by
    cases hzl : isZeroLeafStack T.toIsa hints E tables (T.toIsa.stackArgCount f.as) with
    | true => simp [Rest0, RfAt, RfTop, hzl]
    | false =>
      have : 8 * hints.toLocalHints.totalSlots ≤ frame T hints.toLocalHints :=
        T.frameSpec.slots_le_frameSize _
      have hFn : frame T hints.toLocalHints ≤ n := by
        have := hy.frame_le; simp only [effFrameStack, hzl, Bool.false_eq_true, ↓reduceIte] at this
        simpa [frame, Hints.toLocalHints_totalSlots] using this
      have : hints.toLocalHints.frameLocalSlots ≤ hints.toLocalHints.totalSlots :=
        Nat.le_add_right _ _
      simp only [Rest0, RfAt, RfTop, hzl, Bool.false_eq_true, ↓reduceIte,
        slabRegion_eq_freeSlab_pad (T := T) (hints := hints.toLocalHints) (s₀ := s) (by omega)]
      ac_rfl
  exact lowerExprStack_correct (usesYmm := fnUsesYmm hints.toLocalHints f) (fn := f.name) (Q := Q)
    (X := X) (Rf := RfIn) (ra := ra) hy (hwf Val VNat Cont LNat args (Tup.levels f.as 0))
    f.as.length 0 0 st0 none .empty .empty 0 Rest0 Q X c nv' nl' ip' _ s' σ m hle hbody (FT_none _)
    ⟨fun _ _ h => by simp [Trie.find?] at h, fun _ h => by simp [Trie.find?] at h⟩
    (fun _ _ _ h => nomatch h)
    { reclaimQ := fun _ m_out hQ => ⟨m_out, hQ, fun _ hM => by
        rw [isZeroLeaf_effExtStack] at hM ⊢; exact hRfEq ▸ hM⟩
      reclaimX := fun _ _ _ m_out hX => ⟨m_out, hX, fun _ hM => by
        rw [isZeroLeaf_effExtStack] at hM ⊢; exact hRfEq ▸ hM⟩ }
    (fun _ _ _ h => nomatch h) hA (hmd0 ▸ MemDefsOk.empty _ _ _)
    (by rwa [hRfEq, rfTop_ro_comm]) hspec

/-- Corollary at `stackArgCount f.as = 0`: `lowerFnStack` satisfies legacy `Target.FnSpecRo`. -/
public theorem lowerFnStack_tables_ro_correct_noStack (T : Target) (host : T.mach.Host)
    (hints : T.toIsa.Hints) (E : Ext) (tables : List CallTable) (ro : RoState) (f : Fn) (Γ : Env)
    (n nX : Nat) (bound : Sym → Nat) {code : List T.Directive} {k₀ : Nat} (hfs : FrameStackOk T)
    (hk : T.toIsa.stackArgCount f.as = 0) (hwf : f.Wf)
    (hl : lowerFnStack T.toIsa hints E f tables = .ok code)
    (hc : code.IsInfixAt (T.mach.prog host) k₀) (hu : T.LabelsUnique host)
    (hfr : effFrameStack T.toIsa hints E tables 0 ≤ n) (hn : n + T.frame.raBytes ≤ 2 ^ 64)
    (hcal : ∀ g as bs, (g, as, bs) ∈ E.callees →
      T.FnSpecRoStack host ro g (Γ g as bs) (bound g) nX ∧
        effFrameStack T.toIsa hints E tables 0 + T.frame.raBytes + bound g ≤ n)
    (hex : ∀ g, g ∈ E.exits → T.Defined host g ∧ nX ≤ n)
    (htables : T.TablesOk host tables) (hro : T.RoAddrOk host ro) :
    T.FnSpecRo host ro f.name (Func.specRo ro Γ f.body) n nX :=
  (Target.FnSpecRoStack.iff_fnSpecRo T hk).mp
    (lowerFnStack_tables_ro_correct T host hints E tables ro f Γ n nX bound hfs hwf hl hc hu
      (by rwa [hk]) (by rw [hk]; omega) (by simpa [hk] using hcal) hex htables hro)
end Rega
end LeanQbe.T
