module

public import WordLoopQbe
public import WordLoopCollatz
public import LeanQbe.T.Native.Portable
import LeanQbe.T.WPLemmas
import LeanQbe.T.FlatLemmas

/-!
# The Collatz module as a verified `LeanQbe.T` module

`Module.toT` translates the WordLoop module, and `Module.toT_ok` carries its WP proof over,
giving `ModuleOk` and the `QbeCallSpec` that native execution requires.
-/

@[expose] public section

namespace WordLoop.Collatz
open LeanQbe.T (Ty Val Tup Sym i64 Cont Post XPost Env Fn Func ModuleOk)
open LeanQbe.T.Native

local notation "W" => type.word

/-- Function names, by position. -/
def collatzNames : List Sym := ["is_even", "collatz_check"]

/-- The specs of the module's functions, by position. -/
def collatzSpecs : List AnySpec := [⟨[W], W, isEvenSpec⟩, ⟨[W, W], W, checkSpec⟩]

/-- The translated module. -/
def collatzModT : LeanQbe.T.Module :=
  Module.toT collatzNames fun var label => collatzMod var label TFn

theorem collatzModT_wf : ∀ fn ∈ collatzModT.fns, fn.Wf := by
  intro fn h
  rcases List.mem_cons.mp h with rfl | h
  · t_wf_reify
  rcases List.mem_cons.mp h with rfl | h
  · t_wf_reify
  · cases h

/-- The translated module is verified against the contracts `envOf collatzNames collatzSpecs`,
and its export `collatz_check` meets `checkSpec`. -/
theorem collatzModT_ok :
    ModuleOk (envOf collatzNames collatzSpecs) collatzModT ∧
      FnOk (envOf collatzNames collatzSpecs) [W, W] W checkSpec "collatz_check" := by
  obtain ⟨hok, exps, hexps, hrel⟩ := Module.toT_ok collatzNames collatzSpecs collatzMod
    (specs := (checkSpec, ()))
    ⟨isEvenSpec, rfl, fun (x, ()) Q h => isEven_wp x Q h,
     checkSpec, rfl, fun (n, fuel, ()) Q h => check_wp n fuel Q h,
     .cons (fun _ _ h => h) .nil⟩
    (fun RF => by unfold collatzMod isEvenBody checkBody; sim_auto)
    collatzModT_wf (by t_kernel_rfl) (by decide) (by decide)
  cases hexps
  cases hrel with | cons h _ => exact ⟨hok, h⟩

/-! ## The native procedure -/

def collatzUnitT : QbeUnit := ⟨collatzModT, envOf collatzNames collatzSpecs, collatzModT_ok.1⟩

def collatzAbi (n fuel : UInt64) : NativeAbi := NativeAbi.ofArgs #[.imm n, .imm fuel]

def collatzPost (n fuel : UInt64) : NativePost :=
  fun _ obs => obs.rc = 1#64 → collatzReachesOne fuel.toNat n.toNat

/-- The contract native execution requires of `collatz_check`, from the WordLoop WP proof. -/
theorem collatz_callSpec (n fuel : UInt64) :
    QbeCallSpec collatzUnitT "collatz_check" (collatzAbi n fuel)
      (nativeArenaDom (collatzAbi n fuel)) (collatzPost n fuel) := by
  obtain ⟨body, hmem⟩ :
      ∃ body, (⟨"collatz_check", [i64, i64], [i64], body⟩ : Fn) ∈ collatzModT.fns :=
    ⟨_, List.mem_cons_of_mem _ List.mem_cons_self⟩
  obtain ⟨pre, post, hsplit⟩ := List.mem_iff_append.mp hmem
  refine ⟨body, hmem, rfl, fun _ h => h, ?_⟩
  intro _ _ _ _ _ _ _ _ m _
  have h := (collatzModT_ok.1.fnsOk pre _ post hsplit).2.2 _ m _ (fun _ _ _ _ => False)
    (collatzModT_ok.2 (n.toBitVec, fuel.toBitVec, ())
      (fun rc => rc = 1 → collatzReachesOne fuel.toNat n.toNat) m (fun _ h => h))
  exact LeanQbe.T.wp_mono (fun _ _ h => ⟨#[], ArenaReadsOuts.empty, h.1⟩) (fun _ _ _ _ h => h) _ m h

/-- The verified native procedure: the same term serves every architecture. -/
def collatzProc (n fuel : UInt64) : NativeProc :=
  ⟨collatzUnitT, "collatz_check", collatzAbi n fuel, nativeArenaDom (collatzAbi n fuel),
    collatzPost n fuel, collatz_callSpec n fuel⟩

/--
info: 'WordLoop.Collatz.collatz_callSpec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms collatz_callSpec

end WordLoop.Collatz
