module

public import WordLoopQbe
public import LeanQbe.T.Native.Portable
public import LeanQbe.T.Frontend.C0.RodataModule
import LeanQbe.T.WPLemmas
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard

/-!
# Verified `WordLoop` Module with Chained `letconst` Constants (`WordLoopQbeConst`)

Exercises `Module.letconst` translation (`Module.toT`), `Module.WpWith.letconst'`, `Module.toT_ok`,
`Module.toT_ok_of_wp`, `Module.constVals` -> `RodataModule.RoDataImage`, and `QbeCallSpec`
(`<= std3`, `0` sorry):
1. Chained top-level `letconst` bindings across all 6 `WordLoop.Op` constructors (`.const`, `.shl`,
   `.add`, `.lshr`, `.ceq`, `.cult`), an overshift `letconst` (`shift >= 64`), and interleaved
   `letconst` bindings between `letfn` declarations.
2. Two functions (`is_tls13_gcm`, `classify_tls13`) reading the module-level constants and calling
   one another.
-/

set_option autoImplicit false

@[expose] public section

namespace WordLoop.ConstDemo

open LeanQbe.T (Ty Val Tup Sym i64 Cont Post XPost Env Fn Func ModuleOk)
open LeanQbe.T.Native
open LeanQbe.T.Frontend.C0 (RoConst RoDataImage)

local notation "W" => type.word

section prog
variable (var : type → Type) (label : List type → Type) (fn : List type → type → Type)

/-- Helper body returning `1` iff `id == c128` or `id == c256`, else `0`. -/
def isGcmBody (c128 c256 one zero : var W) (id : var W) : Body var label fn W :=
  .letin [W, W] (id, c128, ()) .ceq fun m128 =>
  .ifnz m128 (.ret one) <|
  .letin [W, W] (id, c256, ()) .ceq fun m256 =>
  .ifnz m256 (.ret one) (.ret zero)

/-- Exported body classifying TLS 1.3 cipher suite IDs using module-level `letconst` constants:
returns `16` for `0x1301`, `32` for `0x1302` or `0x1303`, and `0` otherwise. -/
def classifyBody (c128 cCha key16 key32 zero : var W) (isGcm : fn [W] W) (id : var W) :
    Body var label fn W :=
  .call isGcm (id, ()) fun gcmFlag =>
  .ifnz gcmFlag
    (.letin [W, W] (id, c128, ()) .ceq fun is128 =>
     .ifnz is128 (.ret key16) (.ret key32))
    (.letin [W, W] (id, cCha, ()) .ceq fun isCha =>
     .ifnz isCha (.ret key32) (.ret zero))

end prog

/-- `WordLoop` module with chained `letconst` bindings across all 6 `Op`s, overshift-safe
`letconst`, and interleaved `letconst`s between `letfn` definitions. -/
def tlsConstMod (var : type → Type) (label : List type → Type) (fn : List type → type → Type) :
    Module var label fn [([W], W)] :=
  .letconst [] () (.const 0x13) fun hiByte =>
  .letconst [] () (.const 8) fun sh8 =>
  .letconst [W, W] (hiByte, sh8, ()) .shl fun prefix1300 =>
  .letconst [] () (.const 1) fun one =>
  .letconst [] () (.const 2) fun two =>
  .letconst [W, W] (prefix1300, one, ()) .add fun c128 =>
  .letconst [W, W] (prefix1300, two, ()) .add fun c256 =>
  .letconst [W, W] (c128, c256, ()) .ceq fun zero =>
  .letconst [W, W] (c128, c256, ()) .cult fun flagLt =>
  .letconst [] () (.const 64) fun sh64 =>
  .letconst [W, W] (one, sh64, ()) .shl fun _overshiftIgnored =>
  .letfn [W] (fun (id, ()) => isGcmBody var label fn c128 c256 flagLt zero id) fun isGcm =>
  .letconst [W, W] (c256, one, ()) .add fun cCha =>
  .letconst [] () (.const 64) fun raw64 =>
  .letconst [W, W] (raw64, two, ()) .lshr fun key16 =>
  .letconst [W, W] (key16, key16, ()) .add fun key32 =>
  .letfn [W] (fun (id, ()) =>
    classifyBody var label fn c128 cCha key16 key32 zero isGcm id) fun classify =>
  .export_ (classify, ())

/-- Pure reference function for `is_tls13_gcm`. -/
def isGcmRef (id : BitVec 64) : BitVec 64 :=
  if id = 0x1301#64 then 1#64 else if id = 0x1302#64 then 1#64 else 0#64

/-- Pure reference function for `classify_tls13`. -/
def classifyRef (id : BitVec 64) : BitVec 64 :=
  if id = 0x1301#64 then 16#64
  else if id = 0x1302#64 then 32#64
  else if id = 0x1303#64 then 32#64
  else 0#64

def isGcmSpec : FnWp [W] W := fun (id, ()) Q => Q (isGcmRef id)
def classifySpec : FnWp [W] W := fun (id, ()) Q => Q (classifyRef id)

def tlsConstNames : List Sym := ["is_tls13_gcm", "classify_tls13"]
def tlsConstSpecs : List AnySpec := [⟨[W], W, isGcmSpec⟩, ⟨[W], W, classifySpec⟩]

def tlsConstModT : LeanQbe.T.Module :=
  Module.toT tlsConstNames fun var label => tlsConstMod var label TFn

def tlsConstSyms : List Sym :=
  [ "c_hi", "c_sh8", "c_pfx", "c_one", "c_two", "c_1301", "c_1302", "c_zero"
  , "c_lt", "c_sh64", "c_over", "c_1303", "c_64", "c_k16", "c_k32" ]

/-- Pack the evaluated `letconst` values of `tlsConstMod` into a `RodataModule.RoDataImage`. -/
def tlsConstRoImage : RoDataImage :=
  let cvals := Module.constVals tlsConstNames 0 (tlsConstMod (TVar Val) (TLabel Cont) TFn)
  RoDataImage.pack (cvals.zipIdx.map fun (v, i) =>
    RoConst.word64 (tlsConstSyms.getD i "") v)

def tlsConstAbi (id : UInt64) : NativeAbi := NativeAbi.ofArgs #[.imm id]

def tlsConstPost (id : UInt64) : NativePost :=
  fun _ obs => obs.rc = classifyRef id.toBitVec

end WordLoop.ConstDemo

end

public section

namespace WordLoop.ConstDemo

open LeanQbe.T (Ty Val Tup Sym i64 Cont Post XPost Env Fn Func ModuleOk)
open LeanQbe.T.Native
open LeanQbe.T.Native.Std3Guard
open LeanQbe.T.Frontend.C0 (RoConst RoDataImage)

local notation "W" => type.word

theorem isGcm_wp (id : BitVec 64) (Q : BitVec 64 → Prop) (hQ : Q (isGcmRef id)) :
    Body.Wp (isGcmBody type.Interp Pre FnWp 0x1301#64 0x1302#64 1#64 0#64 id) Q := by
  unfold isGcmBody isGcmRef at *
  wp_let
  refine .ifnz (fun h1 => ?_) (fun h1 => ?_)
  · rw [flag_ne_zero] at h1
    subst h1
    exact .ret (by simpa using hQ)
  · rw [flag_eq_zero] at h1
    wp_let
    refine .ifnz (fun h2 => ?_) (fun h2 => ?_)
    · rw [flag_ne_zero] at h2
      subst h2
      exact .ret (by simpa [h1] using hQ)
    · rw [flag_eq_zero] at h2
      exact .ret (by simpa [h1, h2] using hQ)

theorem classify_wp {isGcm : FnWp [W] W}
    (hGcm : ∀ args Q, isGcmSpec args Q → isGcm args Q)
    (id : BitVec 64) (Q : BitVec 64 → Prop) (hQ : Q (classifyRef id)) :
    Body.Wp
      (classifyBody type.Interp Pre FnWp 0x1301#64 0x1303#64 16#64 32#64 0#64 isGcm id) Q := by
  unfold classifyBody
  refine .call (Q' := fun r => r = isGcmRef id) (hGcm (id, ()) _ rfl) fun r hr => ?_
  subst hr
  refine .ifnz (fun hg => ?_) (fun hg => ?_)
  · wp_let
    refine .ifnz (fun h1 => ?_) (fun h1 => ?_)
    · rw [flag_ne_zero] at h1
      subst h1
      exact .ret (by simpa [classifyRef] using hQ)
    · rw [flag_eq_zero] at h1
      have h2 : id = 0x1302#64 := by
        unfold isGcmRef at hg
        split at hg
        · next h => exact absurd h h1
        · split at hg
          · next h => exact h
          · exact absurd rfl hg
      subst h2
      exact .ret (by simpa [classifyRef] using hQ)
  · wp_let
    have hnot1 : id ≠ 0x1301#64 := fun h => by subst h; simp [isGcmRef] at hg
    have hnot2 : id ≠ 0x1302#64 := fun h => by subst h; simp [isGcmRef] at hg
    refine .ifnz (fun h3 => ?_) (fun h3 => ?_)
    · rw [flag_ne_zero] at h3
      subst h3
      exact .ret (by simpa [classifyRef] using hQ)
    · rw [flag_eq_zero] at h3
      exact .ret (by simpa [classifyRef, hnot1, hnot2, h3] using hQ)

theorem tlsConstMod_wp :
    Module.Wp (tlsConstMod type.Interp Pre FnWp) (classifySpec, ()) := by
  unfold tlsConstMod
  refine ⟨_, rfl, fun _ h1 => ?_⟩; subst h1
  refine ⟨_, rfl, fun _ h2 => ?_⟩; subst h2
  refine ⟨fun x => x = 0x1300#64, fun r hr => hr (by decide), fun _ h3 => ?_⟩; subst h3
  refine ⟨_, rfl, fun _ h4 => ?_⟩; subst h4
  refine ⟨_, rfl, fun _ h5 => ?_⟩; subst h5
  refine ⟨_, rfl, fun _ h6 => ?_⟩; subst h6
  refine ⟨_, rfl, fun _ h7 => ?_⟩; subst h7
  refine ⟨fun x => x = 0#64, by dsimp only [Op.Wp]; decide, fun _ h8 => ?_⟩; subst h8
  refine ⟨fun x => x = 1#64, by dsimp only [Op.Wp]; decide, fun _ h9 => ?_⟩; subst h9
  refine ⟨_, rfl, fun _ h10 => ?_⟩; subst h10
  refine ⟨fun _ => True, fun _ _ => trivial, fun _ _ => ?_⟩
  refine ⟨isGcmSpec, fun (id, ()) Q hQ => isGcm_wp id Q hQ, ?_⟩
  refine ⟨_, rfl, fun _ h11 => ?_⟩; subst h11
  refine ⟨_, rfl, fun _ h12 => ?_⟩; subst h12
  refine ⟨fun x => x = 16#64, fun r hr => hr (by decide), fun _ h13 => ?_⟩; subst h13
  refine ⟨_, rfl, fun _ h14 => ?_⟩; subst h14
  refine ⟨classifySpec,
    fun (id, ()) Q hQ => classify_wp (fun _ _ h => h) id Q hQ,
    .cons (fun _ _ h => h) .nil⟩

theorem tlsConstMod_exists_wpWith :
    ∃ Fs, Module.WpWith Fs (tlsConstMod type.Interp Pre FnWp) (classifySpec, ()) :=
  Module.toT_ok_of_wp tlsConstNames tlsConstMod tlsConstMod_wp
    (fun RF => by unfold tlsConstMod isGcmBody classifyBody; sim_auto)

theorem tlsConstMod_wpWith :
    Module.WpWith tlsConstSpecs (tlsConstMod type.Interp Pre FnWp) (classifySpec, ()) := by
  unfold tlsConstMod tlsConstSpecs
  refine ⟨fun _ => True, trivial, ?_⟩
  refine ⟨fun _ => True, trivial, ?_⟩
  refine ⟨fun _ => True, fun _ _ => trivial, ?_⟩
  refine ⟨fun _ => True, trivial, ?_⟩
  refine ⟨fun _ => True, trivial, ?_⟩
  refine ⟨fun _ => True, trivial, ?_⟩
  refine ⟨fun _ => True, trivial, ?_⟩
  refine ⟨fun _ => True, trivial, ?_⟩
  refine ⟨fun _ => True, trivial, ?_⟩
  refine ⟨fun _ => True, trivial, ?_⟩
  refine ⟨fun _ => True, fun _ _ => trivial, ?_⟩
  refine ⟨isGcmSpec, rfl, fun (id, ()) Q hQ => ?_, ?_⟩
  · have hc1 : Op.evalT [W, W] .add
        (Op.evalT [W, W] .shl (0x13, 8, ()), 1, ()) = 0x1301#64 := by decide
    have hc2 : Op.evalT [W, W] .add
        (Op.evalT [W, W] .shl (0x13, 8, ()), 2, ()) = 0x1302#64 := by decide
    have hz : Op.evalT [W, W] .ceq
        (Op.evalT [W, W] .add (Op.evalT [W, W] .shl (0x13, 8, ()), 1, ()),
         Op.evalT [W, W] .add (Op.evalT [W, W] .shl (0x13, 8, ()), 2, ()), ()) = 0#64 := by
      decide
    have hlt : Op.evalT [W, W] .cult
        (Op.evalT [W, W] .add (Op.evalT [W, W] .shl (0x13, 8, ()), 1, ()),
         Op.evalT [W, W] .add (Op.evalT [W, W] .shl (0x13, 8, ()), 2, ()), ()) = 1#64 := by
      decide
    dsimp only [Op.evalT] at hc1 hc2 hz hlt ⊢
    rw [hlt, hz, hc1, hc2]
    exact isGcm_wp id Q hQ
  · refine ⟨fun _ => True, trivial, ?_⟩
    refine ⟨fun _ => True, trivial, ?_⟩
    refine ⟨fun _ => True, fun _ _ => trivial, ?_⟩
    refine ⟨fun _ => True, trivial, ?_⟩
    refine ⟨classifySpec, rfl, fun (id, ()) Q hQ => ?_, .cons (fun _ _ h => h) .nil⟩
    have hc1 : Op.evalT [W, W] .add
        (Op.evalT [W, W] .shl (0x13, 8, ()), 1, ()) = 0x1301#64 := by decide
    have hc3 : Op.evalT [W, W] .add
        (Op.evalT [W, W] .add (Op.evalT [W, W] .shl (0x13, 8, ()), 2, ()), 1, ()) =
          0x1303#64 := by decide
    have hk16 : Op.evalT [W, W] .lshr (64, 2, ()) = 16#64 := by decide
    have hk32 : Op.evalT [W, W] .add
        (Op.evalT [W, W] .lshr (64, 2, ()), Op.evalT [W, W] .lshr (64, 2, ()), ()) =
          32#64 := by decide
    have hz : Op.evalT [W, W] .ceq
        (Op.evalT [W, W] .add (Op.evalT [W, W] .shl (0x13, 8, ()), 1, ()),
         Op.evalT [W, W] .add (Op.evalT [W, W] .shl (0x13, 8, ()), 2, ()), ()) = 0#64 := by
      decide
    dsimp only [Op.evalT] at hc1 hc3 hk16 hk32 hz ⊢
    rw [hz, hk32, hk16, hc3, hc1]
    exact classify_wp (fun _ _ h => h) id Q hQ

theorem tlsConstModT_wf : ∀ fn ∈ tlsConstModT.fns, fn.Wf := by
  intro fn h
  rcases List.mem_cons.mp h with rfl | h
  · t_wf_reify
  rcases List.mem_cons.mp h with rfl | h
  · t_wf_reify
  · cases h

theorem tlsConstModT_ok :
    ModuleOk (envOf tlsConstNames tlsConstSpecs) tlsConstModT ∧
      FnOk (envOf tlsConstNames tlsConstSpecs) [W] W classifySpec "classify_tls13" := by
  obtain ⟨hok, exps, hexps, hrel⟩ := Module.toT_ok tlsConstNames tlsConstSpecs tlsConstMod
    (specs := (classifySpec, ()))
    tlsConstMod_wpWith
    (fun RF => by unfold tlsConstMod isGcmBody classifyBody; sim_auto)
    tlsConstModT_wf (by t_kernel_rfl) (by decide) (by decide)
  cases hexps
  cases hrel with | cons h _ => exact ⟨hok, h⟩

end WordLoop.ConstDemo

end

@[expose] public section

namespace WordLoop.ConstDemo

open LeanQbe.T (i64 Fn)
open LeanQbe.T.Native

def tlsConstUnitT : QbeUnit :=
  ⟨tlsConstModT, envOf tlsConstNames tlsConstSpecs, tlsConstModT_ok.1⟩

end WordLoop.ConstDemo

end

public section

namespace WordLoop.ConstDemo

open LeanQbe.T (i64 Fn)
open LeanQbe.T.Native
open LeanQbe.T.Native.Std3Guard

theorem tlsConst_callSpec (id : UInt64) :
    QbeCallSpec tlsConstUnitT "classify_tls13" (tlsConstAbi id)
      (nativeArenaDom (tlsConstAbi id)) (tlsConstPost id) := by
  obtain ⟨body, hmem⟩ :
      ∃ body, (⟨"classify_tls13", [i64], [i64], body⟩ : Fn) ∈ tlsConstModT.fns :=
    ⟨_, List.mem_cons_of_mem _ List.mem_cons_self⟩
  obtain ⟨pre, post, hsplit⟩ := List.mem_iff_append.mp hmem
  refine ⟨body, hmem, rfl, fun _ h => h, ?_⟩
  intro _ _ _ _ _ _ _ _ m _
  have h := (tlsConstModT_ok.1.fnsOk pre _ post hsplit).2.2 _ m _ (fun _ _ _ _ => False)
    (tlsConstModT_ok.2 (id.toBitVec, ())
      (fun rc => rc = classifyRef id.toBitVec) m rfl)
  exact LeanQbe.T.wp_mono (fun _ _ h => ⟨#[], ArenaReadsOuts.empty, h.1⟩)
    (fun _ _ _ _ h => h) _ m h

theorem tlsConstRoImage_offsets :
    tlsConstRoImage.entries.length = 15 ∧
      tlsConstRoImage.offsetOf "c_hi" = some 0 ∧
      tlsConstRoImage.offsetOf "c_1301" = some 40 ∧
      tlsConstRoImage.offsetOf "c_k32" = some 112 ∧
      tlsConstRoImage.byteList.length = 120 := by
  rw [tlsConstRoImage, LeanQbe.T.Frontend.C0.RoDataImage.pack_byteList_length]
  decide

#assert_std3 tlsConstMod_wp
#assert_std3 tlsConstMod_exists_wpWith
#assert_std3 tlsConstMod_wpWith
#assert_std3 tlsConstModT_wf
#assert_std3 tlsConstModT_ok
#assert_std3 tlsConst_callSpec
#assert_std3 tlsConstRoImage_offsets

end WordLoop.ConstDemo

end
