/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsBase
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2LoopAlignDriverRoDisj
public import LeanQbe.T.Examples.LeanKernel.SingleFile.NativeBinWp
public import LeanQbe.T.MainLinkScc
import LeanQbe.T.FlatLemmas
import LeanQbe.T.RodataLemmas
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# V2 Grand Fusion — Universal Postcondition Conjunction for SCC Certificates & Native Bins
(`SingleFile/UnivV2GrandFusionAll`)

100% architecture-free (`0` ISA imports `#eval` guard, `set_option autoImplicit false`,
`XPost := False`, `<= std3`, `100%` direct `#assert_std3`, `0` `sorry`, `0` `unsafe`,
`0` `maxHeartbeats`, **ZERO new public/open `structure`/`inductive`/`class`/`abbrev .*Hyp`**):

1. **3-Environment Universal Postcondition Intersection (`gf_func_wp_all_3env`):**
   generalizes `v2Obs_func_wpRoInd_all` to three environments `(Γ₀, Γ₁, Γ₂)` on `Func.wp`,
   enabling direct Knaster-Tarski induction over `Env.semScc` and `BudgetEnv.semScc`.
2. **SCC & Linked-Certificate `v2ObsEnvAll` Preservation (`gf_env_semScc_all`,
   `gf_budgetEnv_semScc_all`, `gf_chunkTables_all`, `gf_semChunksTables_all`,
   `gf_linkedCertSccTables_sem_all`):**
   eliminates `hSemA` / `hA0` completely on real compiled `LinkedCertSccTables`!
3. **Singleton Native-Bin `v2ObsCodeSpecMono` & `v2ObsCodeSpecAll`
   (`gf_nativeBinsCodeSpec_mono`, `gf_nativeBinsCodeSpec_all`):**
   eliminates `hΨA` for `lkSfNativeBinsCodeSpec ro [bin]` unconditionally!
4. **SCC & Linked-Certificate RO-Disjointness Lifting (`gf_env_semScc_roDisj_lift`,
   `gf_budgetEnv_semScc_roDisj_lift`, `gf_chunkTables_roDisj_lift`,
   `gf_semChunksTables_roDisj_lift`):**
   zero-`stackalloc` RO-disjointness (`m.inter roMem = ∅`) preservation across `Env.semScc`,
   `BudgetEnv.semScc`, `ChunkTables.sem`, and `semChunksTables`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2GrandFusionAll

open _root_.Std _root_.Std.ExtHashMap
open LeanQbe.T LeanQbe.T.Rep LeanQbe.T.LinkRec LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec
open LeanQbe.T.Examples.LeanKernel.SingleFile.NativeBinCb
open LeanQbe.T.Examples.LeanKernel.SingleFile.NativeBinWpCore
open LeanQbe.T.Examples.LeanKernel.SingleFile.NativeBinWp
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2LoopAlignDriverRoDisj
open scoped LeanQbe.T.FC

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivV2GrandFusionAll leaked arch imports: {arch.toList}"

/-! ## 1. Three-Environment Universal Postcondition Intersection for `Func.wp` -/

private def gfLabelEnvLe (ls₁ ls₂ : List ((ts : List Ty) × Cont ts)) : Prop :=
  ∀ ts idx j₁, lookupL ls₁ ts idx = some j₁ →
    ∃ j₂, lookupL ls₂ ts idx = some j₂ ∧ ∀ xs m, j₁ xs m → j₂ xs m

private def gfTupContLe : {sig : List (List Ty)} → Tup Cont sig → Tup Cont sig → Prop
  | [], (), () => True
  | _ :: _, (j₁, Js₁), (j₂, Js₂) => (∀ xs m, j₁ xs m → j₂ xs m) ∧ gfTupContLe Js₁ Js₂

private theorem gfLabelEnvLe_cons {ts0 : List Ty} {j₁ j₂ : Cont ts0}
    {ls₁ ls₂ : List ((ts : List Ty) × Cont ts)}
    (hj : ∀ xs m, j₁ xs m → j₂ xs m) (hls : gfLabelEnvLe ls₁ ls₂) :
    gfLabelEnvLe (⟨ts0, j₁⟩ :: ls₁) (⟨ts0, j₂⟩ :: ls₂) := by
  intro ts j k hk; cases j with
  | zero =>
    dsimp only [lookupL, listGet?, castListTy] at hk ⊢
    split at hk
    · subst_vars; injection hk with h; subst h; exact ⟨j₂, rfl, hj⟩
    · cases hk
  | succ j' => exact hls ts j' k hk

private theorem gfLabelEnvLe_pushTup :
    ∀ {sig : List (List Ty)} {Js₁ Js₂ : Tup Cont sig}
      {ls₁ ls₂ : List ((ts : List Ty) × Cont ts)},
      gfTupContLe Js₁ Js₂ → gfLabelEnvLe ls₁ ls₂ →
      gfLabelEnvLe (pushTup Js₁ ls₁) (pushTup Js₂ ls₂)
  | [], (), (), _, _, _, hls => hls
  | _ :: _, (_, _), (_, _), _, _, ⟨h1, h2⟩, hls => by
    dsimp only [pushTup]
    exact gfLabelEnvLe_pushTup h2 (gfLabelEnvLe_cons h1 hls)

private theorem gfTupContLe_refl : ∀ {sig : List (List Ty)} (Js : Tup Cont sig), gfTupContLe Js Js
  | [], () => trivial
  | _ :: _, (_, Js) => ⟨fun _ _ h => h, gfTupContLe_refl Js⟩

private theorem gfDenote_wp_mono_ls {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} :
    ∀ (tf : TFlat rs) (vs : List ((t : Ty) × Val t))
      {ls₁ ls₂ : List ((ts : List Ty) × Cont ts)},
      gfLabelEnvLe ls₁ ls₂ → ∀ m,
      wp Γ Q X (denote Val Cont tf vs ls₁) m →
      wp Γ Q X (denote Val Cont tf vs ls₂) m
  | .let_ op k => by
    intro vs ls₁ ls₂ hls m h
    dsimp only [denote] at h ⊢
    cases hda : denoteArgs vs op.args with
    | none => rw [hda] at h; exact False.elim h
    | some args' =>
      rw [hda] at h; dsimp only at h ⊢
      exact Op.wp_mono (fun r hr => gfDenote_wp_mono_ls k (pushTup r vs) hls m hr) h
  | .roAddr _ _ | .fnAddr _ _ | .hlt => fun _ _ _ _ _ h => h
  | .callInd fn _ args _ => by
    intro vs _ _ _ m h; dsimp only [denote] at h
    cases hdf : denoteArg vs fn with
    | none => rw [hdf] at h; exact False.elim h
    | some _ =>
      rw [hdf] at h
      cases hda : denoteArgs vs args with
      | none => rw [hda] at h; exact False.elim h
      | some _ => rw [hda] at h; exact False.elim h
  | .load _ a k => by
    intro vs ls₁ ls₂ hls m h; dsimp only [denote] at h ⊢
    cases hda : denoteArg vs a with
    | none => rw [hda] at h; exact False.elim h
    | some a' =>
      rw [hda] at h; rcases h with ⟨v, hv, hk⟩
      exact ⟨v, hv, gfDenote_wp_mono_ls k (⟨_, v⟩ :: vs) hls m hk⟩
  | .store v a k => by
    intro vs ls₁ ls₂ hls m h; dsimp only [denote] at h ⊢
    cases hdv : denoteArg vs v with
    | none => rw [hdv] at h; exact False.elim h
    | some v' =>
      cases hda : denoteArg vs a with
      | none => rw [hdv, hda] at h; exact False.elim h
      | some a' =>
        rw [hdv, hda] at h
        exact ⟨h.1, gfDenote_wp_mono_ls k vs hls _ h.2⟩
  | .call _ _ args k _ => by
    intro vs ls₁ ls₂ hls m h; dsimp only [denote] at h ⊢
    cases hda : denoteArgs vs args with
    | none => rw [hda] at h; exact False.elim h
    | some args' =>
      rw [hda] at h; rcases h with ⟨P, E, hc, hP, hE⟩
      exact ⟨P, E, hc, fun r m' hr => gfDenote_wp_mono_ls k (pushTup r vs) hls m' (hP r m' hr),
        hE⟩
  | .callTable _ _ idx args k => by
    intro vs ls₁ ls₂ hls m h; dsimp only [denote] at h ⊢
    cases hdi : denoteArg vs idx with
    | none => rw [hdi] at h; exact False.elim h
    | some idx' =>
      cases hda : denoteArgs vs args with
      | none => rw [hdi, hda] at h; exact False.elim h
      | some args' =>
        rw [hdi, hda] at h; rcases h with ⟨f, hf, P, E, hc, hP, hE⟩
        exact ⟨f, hf, P, E, hc,
          fun r m' hr => gfDenote_wp_mono_ls k (pushTup r vs) hls m' (hP r m' hr), hE⟩
  | .stackalloc size _ _ body k => by
    intro vs ls₁ ls₂ hls m ⟨hok, h⟩
    refine ⟨hok, fun p bs hal hlen m_all hm done hdone =>
      h p bs hal hlen m_all hm done fun res m_out ⟨m', hm', hk⟩ =>
        hdone res m_out ⟨m', hm', gfDenote_wp_mono_ls k (pushTup res vs) hls m' hk⟩⟩
  | .jnz c t e => by
    intro vs ls₁ ls₂ hls m h; dsimp only [denote] at h ⊢
    cases hdc : denoteArg vs c with
    | none => rw [hdc] at h; exact False.elim h
    | some c' =>
      rw [hdc] at h
      exact ⟨fun hc => gfDenote_wp_mono_ls t vs hls m (h.1 hc),
        fun hc => gfDenote_wp_mono_ls e vs hls m (h.2 hc)⟩
  | .jump (ts := ts) j args => by
    intro vs ls₁ ls₂ hls m h; dsimp only [denote] at h ⊢
    cases hl1 : lookupL ls₁ ts j with
    | none => rw [hl1] at h; exact False.elim h
    | some j1 =>
      cases hda : denoteArgs vs args with
      | none => rw [hl1, hda] at h; exact False.elim h
      | some args' =>
        rw [hl1, hda] at h
        obtain ⟨j2, hl2, himp⟩ := hls ts j j1 hl1
        rw [hl2]; exact himp _ m h
  | .ret _ | .exit _ _ => fun _ _ _ _ _ h => h
  | .group bodies k => by
    intro vs ls₁ ls₂ hls m h Js hcl
    have hcl1 : Closed Γ Q X (denoteB Val Cont bodies vs (pushTup Js ls₁)) Js := by
      have hWalk : ∀ {s : List (List Ty)} (tb : TBlocks rs s),
          (∀ (b : TFlat rs), sizeOf b < sizeOf tb →
            ∀ (vs' : List ((t : Ty) × Val t)) (m' : Mem 64),
              wp Γ Q X (denote Val Cont b vs' (pushTup Js ls₁)) m' →
              wp Γ Q X (denote Val Cont b vs' (pushTup Js ls₂)) m') →
          ∀ (Js' : Tup Cont s),
          Closed Γ Q X (denoteB Val Cont tb vs (pushTup Js ls₂)) Js' →
          Closed Γ Q X (denoteB Val Cont tb vs (pushTup Js ls₁)) Js' := by
        let rec go : ∀ {s : List (List Ty)} (tb : TBlocks rs s),
            (∀ (b : TFlat rs), sizeOf b < sizeOf tb →
              ∀ (vs' : List ((t : Ty) × Val t)) (m' : Mem 64),
                wp Γ Q X (denote Val Cont b vs' (pushTup Js ls₁)) m' →
                wp Γ Q X (denote Val Cont b vs' (pushTup Js ls₂)) m') →
            ∀ (Js' : Tup Cont s),
            Closed Γ Q X (denoteB Val Cont tb vs (pushTup Js ls₂)) Js' →
            Closed Γ Q X (denoteB Val Cont tb vs (pushTup Js ls₁)) Js'
          | [], .nil, _, (), _ => trivial
          | ts0 :: _, .cons b bs, hRec, (_, JsTail), hc => by
            have hltB : sizeOf b < sizeOf (TBlocks.cons (ts := ts0) b bs) := by
              simp only [TBlocks.cons.sizeOf_spec]; omega
            have hltBs : sizeOf bs < sizeOf (TBlocks.cons (ts := ts0) b bs) := by
              simp only [TBlocks.cons.sizeOf_spec]; omega
            exact ⟨fun xs m' hb => hc.1 xs m' (hRec b hltB (pushTup xs vs) m' hb),
              go bs (fun b' hb' => hRec b' (Nat.lt_trans hb' hltBs)) JsTail hc.2⟩
        exact @go
      have hPush : gfLabelEnvLe (pushTup Js ls₁) (pushTup Js ls₂) :=
        gfLabelEnvLe_pushTup (gfTupContLe_refl Js) hls
      exact hWalk bodies (fun b _ vs' m' hb => gfDenote_wp_mono_ls b vs' hPush m' hb) Js hcl
    have hPush : gfLabelEnvLe (pushTup Js ls₁) (pushTup Js ls₂) :=
      gfLabelEnvLe_pushTup (gfTupContLe_refl Js) hls
    exact gfDenote_wp_mono_ls k vs hPush m (h Js hcl1)
termination_by tf => sizeOf tf
decreasing_by
  all_goals simp_wf; omega

private def gfTupContLfp : {sig : List (List Ty)} → (Tup Cont sig → Prop) → Tup Cont sig
  | [], _ => ()
  | _ :: _, P =>
    (fun xs m => ∀ Js, P Js → Js.1 xs m,
     gfTupContLfp (fun Js' => ∃ j, P (j, Js')))

private theorem gfTupContLfp_le :
    ∀ {sig : List (List Ty)} (P : Tup Cont sig → Prop) (Js : Tup Cont sig),
      P Js → gfTupContLe (gfTupContLfp P) Js
  | [], _, (), _ => trivial
  | _ :: _, P, (j, JsTail), hP =>
    ⟨fun _xs _m h => h (j, JsTail) hP,
     gfTupContLfp_le (fun Js' => ∃ j', P (j', Js')) JsTail ⟨j, hP⟩⟩

private theorem gfClosed_lfp_le_step {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {sig : List (List Ty)} (bodies : TBlocks rs sig) (vs : List ((t : Ty) × Val t))
    (ls : List ((ts : List Ty) × Cont ts)) :
    let P := fun Js => Closed Γ Q X (denoteB Val Cont bodies vs (pushTup Js ls)) Js
    Closed Γ Q X (denoteB Val Cont bodies vs (pushTup (gfTupContLfp P) ls)) (gfTupContLfp P) := by
  intro P
  let rec hWalk : ∀ {s : List (List Ty)} (tb : TBlocks rs s) (Q' : Tup Cont s → Prop),
      (∀ Js, Q' Js → Closed Γ Q X (denoteB Val Cont tb vs (pushTup (gfTupContLfp P) ls)) Js) →
      Closed Γ Q X (denoteB Val Cont tb vs (pushTup (gfTupContLfp P) ls)) (gfTupContLfp Q')
    | [], .nil, _, _ => trivial
    | _ :: _, .cons b bs, Q', hQ' =>
      ⟨fun _xs _m hb Js hJs => (hQ' Js hJs).1 _xs _m hb,
       hWalk bs (fun Js' => ∃ j, Q' (j, Js')) (fun Js' ⟨j, hJs⟩ => (hQ' (j, Js') hJs).2)⟩
  refine hWalk bodies P fun Js hJs => ?_
  have hLe := gfTupContLfp_le P Js hJs
  have hPush : gfLabelEnvLe (pushTup (gfTupContLfp P) ls) (pushTup Js ls) :=
    gfLabelEnvLe_pushTup hLe (fun _ _ j hj => ⟨j, hj, fun _ _ h => h⟩)
  let rec hMonoB : ∀ {s : List (List Ty)} (tb : TBlocks rs s) (Js' : Tup Cont s),
      Closed Γ Q X (denoteB Val Cont tb vs (pushTup Js ls)) Js' →
      Closed Γ Q X (denoteB Val Cont tb vs (pushTup (gfTupContLfp P) ls)) Js'
    | [], .nil, (), _ => trivial
    | _ :: _, .cons b bs, (_, JsTail), hc =>
      ⟨fun xs m hb => hc.1 xs m (gfDenote_wp_mono_ls b (pushTup xs vs) hPush m hb),
       hMonoB bs JsTail hc.2⟩
  exact hMonoB bodies Js hJs

private def gfTupContStep (Γ : Env) {rs : List Ty} (Q : Post rs) (X : XPost) :
    {sig : List (List Ty)} → TBlocks rs sig → List ((t : Ty) × Val t) →
    List ((ts : List Ty) × Cont ts) → Tup Cont sig
  | [], .nil, _, _ => ()
  | _ :: _, .cons b bs, vs, ls =>
    (fun xs m => wp Γ Q X (denote Val Cont b (pushTup xs vs) ls) m,
     gfTupContStep Γ Q X bs vs ls)

private theorem gfTupContStep_le_of_closed {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} :
    ∀ {sig : List (List Ty)} (tb : TBlocks rs sig) (vs : List ((t : Ty) × Val t))
      (ls : List ((ts : List Ty) × Cont ts)) (Js : Tup Cont sig),
      Closed Γ Q X (denoteB Val Cont tb vs ls) Js →
      gfTupContLe (gfTupContStep Γ Q X tb vs ls) Js
  | [], .nil, _, _, (), _ => trivial
  | _ :: _, .cons _ bs, vs, ls, (_, JsTail), hc =>
    ⟨hc.1, gfTupContStep_le_of_closed bs vs ls JsTail hc.2⟩

private theorem gfTupContStep_closed {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} :
    ∀ {sig : List (List Ty)} (tb : TBlocks rs sig) (vs : List ((t : Ty) × Val t))
      {ls₁ ls₂ : List ((ts : List Ty) × Cont ts)},
      gfLabelEnvLe ls₁ ls₂ →
      Closed Γ Q X (denoteB Val Cont tb vs ls₁) (gfTupContStep Γ Q X tb vs ls₂)
  | [], .nil, _, _, _, _ => trivial
  | _ :: _, .cons b bs, vs, _, _, hls =>
    ⟨fun xs m hb => gfDenote_wp_mono_ls b (pushTup xs vs) hls m hb,
     gfTupContStep_closed bs vs hls⟩

private def gfLabelEnvAll {ι : Type}
    (ls₀ : List ((ts : List Ty) × Cont ts)) (lsF : ι → List ((ts : List Ty) × Cont ts))
    (lsO : List ((ts : List Ty) × Cont ts)) : Prop :=
  ∀ ts idx j₀, lookupL ls₀ ts idx = some j₀ →
    (∀ i, ∃ jf, lookupL (lsF i) ts idx = some jf) →
    ∃ jo, lookupL lsO ts idx = some jo ∧
      ∀ xs m, j₀ xs m → (∀ i jf, lookupL (lsF i) ts idx = some jf → jf xs m) → jo xs m

private def gfTupContAll {ι : Type} :
    {sig : List (List Ty)} → Tup Cont sig → (ι → Tup Cont sig) → Tup Cont sig → Prop
  | [], (), _, () => True
  | _ :: _, (j₀, Js₀), JsF, (jo, JsO) =>
    (∀ xs m, j₀ xs m → (∀ i, (JsF i).1 xs m) → jo xs m) ∧
    gfTupContAll Js₀ (fun i => (JsF i).2) JsO

private theorem gfLabelEnvAll_cons {ι : Type} {ts : List Ty}
    {j₀ : Cont ts} {jF : ι → Cont ts} {jo : Cont ts}
    {ls₀ : List ((ts' : List Ty) × Cont ts')}
    {lsF : ι → List ((ts' : List Ty) × Cont ts')}
    {lsO : List ((ts' : List Ty) × Cont ts')}
    (hj : ∀ xs m, j₀ xs m → (∀ i, jF i xs m) → jo xs m)
    (hls : gfLabelEnvAll ls₀ lsF lsO) :
    gfLabelEnvAll (⟨ts, j₀⟩ :: ls₀) (fun i => ⟨ts, jF i⟩ :: lsF i) (⟨ts, jo⟩ :: lsO) := by
  intro ts' idx j hlu hExF
  cases idx with
  | zero =>
    dsimp only [lookupL, listGet?, castListTy] at hlu ⊢
    split at hlu
    · subst_vars; injection hlu with h; subst h
      refine ⟨jo, rfl, fun xs m h0 hF => hj xs m h0 fun i => hF i (jF i) rfl⟩
    · cases hlu
  | succ idx' =>
    dsimp only [lookupL] at hlu hExF ⊢
    exact hls ts' idx' j hlu hExF

private theorem gfLabelEnvAll_pushTup {ι : Type} {sig : List (List Ty)}
    {Js₀ : Tup Cont sig} {JsF : ι → Tup Cont sig} {JsO : Tup Cont sig}
    {ls₀ : List ((ts : List Ty) × Cont ts)} {lsF : ι → List ((ts : List Ty) × Cont ts)}
    {lsO : List ((ts : List Ty) × Cont ts)}
    (hJ : gfTupContAll Js₀ JsF JsO) (hL : gfLabelEnvAll ls₀ lsF lsO) :
    gfLabelEnvAll (pushTup Js₀ ls₀) (fun i => pushTup (JsF i) (lsF i)) (pushTup JsO lsO) := by
  induction sig generalizing ls₀ lsF lsO with
  | nil => exact hL
  | cons _ _ ih =>
    rcases Js₀ with ⟨j₀, Js₀'⟩; rcases JsO with ⟨jo, JsO'⟩
    exact ih hJ.2 (gfLabelEnvAll_cons hJ.1 hL)

private def gfTupContGood {ι : Type} :
    {sig : List (List Ty)} → (ι → Tup Cont sig) → Tup Cont sig → Tup Cont sig
  | [], _, () => ()
  | _ :: _, JsF, (jo, JsO) =>
    (fun xs m => (∀ i, (JsF i).1 xs m) → jo xs m,
     gfTupContGood (fun i => (JsF i).2) JsO)

private theorem gfTupContGood_all {ι : Type} :
    ∀ {sig : List (List Ty)} (JsF : ι → Tup Cont sig) (JsO : Tup Cont sig),
      gfTupContAll (gfTupContGood JsF JsO) JsF JsO
  | [], _, () => trivial
  | _ :: _, JsF, (_, JsO) =>
    ⟨fun _ _ h0 hF => h0 hF, gfTupContGood_all (fun i => (JsF i).2) JsO⟩

private theorem gfFloatResultWp_all {ι : Type} (f : Fmt)
    (res : Float.Model.UnpackedFloat) {Ps : ι → BitVec f.width → Prop}
    (h : ∀ i, floatResultWp f res (Ps i)) :
    floatResultWp f res (fun r => ∀ i, Ps i r) := by
  dsimp only [floatResultWp] at h ⊢
  cases hnan : res.isNaN
  · intro i; have hi := h i; rw [hnan] at hi; exact hi
  · intro r hr i; have hi := h i; rw [hnan] at hi; exact hi r hr

private theorem gfLiftFloatRel1_all {ι : Type}
    (op : Float.Model.Format → Float.Model.UnpackedFloat → Float.Model.UnpackedFloat) :
    ∀ (t : Ty) (a : Val t) (Ps : ι → Val t → Prop),
      (∀ i, liftFloatRel1 op t a (Ps i)) → liftFloatRel1 op t a (fun r => ∀ i, Ps i r) := by
  intro t; induction t with
  | bool => intro a Ps h i; exact h i
  | bits _ => intro a Ps h i; exact h i
  | float f => intro a Ps h; exact gfFloatResultWp_all f _ h
  | pair s u ihs ihu =>
    intro a Ps h
    have h1 := ihs a.1 (fun i x => liftFloatRel1 op u a.2 (fun y => Ps i (x, y))) h
    exact liftFloatRel1_mono op s a.1 _ _
      (fun x hx => ihu a.2 (fun i y => Ps i (x, y)) hx) h1

private theorem gfLiftFloatRel2_all {ι : Type}
    (op : Float.Model.Format → Float.Model.UnpackedFloat →
      Float.Model.UnpackedFloat → Float.Model.UnpackedFloat) :
    ∀ (t : Ty) (a b : Val t) (Ps : ι → Val t → Prop),
      (∀ i, liftFloatRel2 op t a b (Ps i)) → liftFloatRel2 op t a b (fun r => ∀ i, Ps i r) := by
  intro t; induction t with
  | bool => intro a b Ps h i; exact h i
  | bits _ => intro a b Ps h i; exact h i
  | float f => intro a b Ps h; exact gfFloatResultWp_all f _ h
  | pair s u ihs ihu =>
    intro a b Ps h
    have h1 := ihs a.1 b.1 (fun i x => liftFloatRel2 op u a.2 b.2 (fun y => Ps i (x, y))) h
    exact liftFloatRel2_mono op s a.1 b.1 _ _
      (fun x hx => ihu a.2 b.2 (fun i y => Ps i (x, y)) hx) h1

private theorem gfLiftFloatRel3_all {ι : Type}
    (op : Float.Model.Format → Float.Model.UnpackedFloat → Float.Model.UnpackedFloat →
      Float.Model.UnpackedFloat → Float.Model.UnpackedFloat) :
    ∀ (t : Ty) (a b c : Val t) (Ps : ι → Val t → Prop),
      (∀ i, liftFloatRel3 op t a b c (Ps i)) → liftFloatRel3 op t a b c (fun r => ∀ i, Ps i r) := by
  intro t; induction t with
  | bool => intro a b c Ps h i; exact h i
  | bits _ => intro a b c Ps h i; exact h i
  | float f => intro a b c Ps h; exact gfFloatResultWp_all f _ h
  | pair s u ihs ihu =>
    intro a b c Ps h
    have h1 := ihs a.1 b.1 c.1
      (fun i x => liftFloatRel3 op u a.2 b.2 c.2 (fun y => Ps i (x, y))) h
    exact liftFloatRel3_mono op s a.1 b.1 c.1 _ _
      (fun x hx => ihu a.2 b.2 c.2 (fun i y => Ps i (x, y)) hx) h1

private theorem gfConvertFloat_all {ι : Type} (src dst : Fmt) (b : BitVec src.width)
    {Ps : ι → BitVec dst.width → Prop} (h : ∀ i, convertFloat src dst b (Ps i)) :
    convertFloat src dst b (fun r => ∀ i, Ps i r) := by
  dsimp only [convertFloat] at h ⊢
  cases hu : unpackFloat src b with
  | notANumber => intro r hr i; have hi := h i; rw [hu] at hi; exact hi r hr
  | finite _ _ _ _ => intro i; have hi := h i; rw [hu] at hi; exact hi
  | zero _ => intro i; have hi := h i; rw [hu] at hi; exact hi
  | infinity _ => intro i; have hi := h i; rw [hu] at hi; exact hi

private theorem gfConvertFloatTree_all {ι : Type} :
    ∀ (s d : Ty) (a : Val s) (Ps : ι → Val d → Prop),
      (∀ i, convertFloatTree s d a (Ps i)) → convertFloatTree s d a (fun r => ∀ i, Ps i r) := by
  intro s; induction s with
  | bool => intro d a Ps h; cases d <;> (intro i; exact h i)
  | bits _ => intro d a Ps h; cases d <;> (intro i; exact h i)
  | float sf =>
    intro d a Ps h; cases d with
    | float df => exact gfConvertFloat_all sf df a h
    | bool | bits _ | pair _ _ => intro i; exact h i
  | pair s₁ s₂ ih1 ih2 =>
    intro d a Ps h; cases d with
    | pair d₁ d₂ =>
      have h1 := ih1 d₁ a.1 (fun i x => convertFloatTree s₂ d₂ a.2 (fun y => Ps i (x, y))) h
      exact convertFloatTree_mono s₁ d₁ a.1
        (fun x hx => ih2 d₂ a.2 (fun i y => Ps i (x, y)) hx) h1
    | bool | bits _ | float _ => intro i; exact h i

private theorem gfOpCode_wp_all {ι : Type} [Nonempty ι] {as bs : List Ty} (c : OpCode as bs)
    (xs : Tup Val as) (Ps : ι → Tup Val bs → Prop)
    (hAll : ∀ i, OpCode.wp c xs (Ps i)) :
    OpCode.wp c xs (fun r => ∀ i, Ps i r) := by
  obtain ⟨i0⟩ := ‹Nonempty ι›
  cases c with
  | copy _ | declassify _ | neg _ | not _ | bswap _ | clz _ | cls _ | rbit _ | ctz _ | popcnt _
    | zext _ _ | sext _ _ | trunc _ _ | ofBool _ | unpair _ _ | bitcast _ _ _
    | shufd _ _ | vmovemask _ | splat _ _ | extractLane _ _ _
    | fneg _ | fabs _ | uitofp _ _ | sitofp _ _ | prefetch _ =>
    rcases xs with ⟨a, ⟨⟩⟩; intro i; exact hAll i
  | fsqrt t =>
    rcases xs with ⟨a, ⟨⟩⟩; exact gfLiftFloatRel1_all _ t a _ hAll
  | fptoui f n =>
    rcases xs with ⟨a, ⟨⟩⟩; dsimp only [OpCode.wp] at hAll ⊢
    cases htr : truncToInt (unpackFloat f a) with
    | none => intro v i; have hi := hAll i; rw [htr] at hi; exact hi v
    | some z =>
      by_cases hr : 0 ≤ z ∧ z < (2 ^ n : Int)
      · simp only [hr]; intro i; have hi := hAll i; simp only [htr, hr] at hi; exact hi
      · simp only [hr, ↓reduceIte]; intro v i; have hi := hAll i
        simp only [htr, hr, ↓reduceIte] at hi; exact hi v
  | fptosi f n =>
    rcases xs with ⟨a, ⟨⟩⟩; dsimp only [OpCode.wp] at hAll ⊢
    by_cases hn : n = 0
    · simp only [hn, ↓reduceIte]; intro v i; have hi := hAll i
      simp only [hn, ↓reduceIte] at hi; exact hi v
    · simp only [hn, ↓reduceIte]
      cases htr : truncToInt (unpackFloat f a) with
      | none => intro v i; have hi := hAll i; simp only [hn, htr, ↓reduceIte] at hi; exact hi v
      | some z =>
        by_cases hr : -(2 ^ (n - 1) : Int) ≤ z ∧ z < (2 ^ (n - 1) : Int)
        · simp only [hr]; intro i; have hi := hAll i
          simp only [hn, htr, hr, ↓reduceIte] at hi; exact hi
        · simp only [hr, ↓reduceIte]; intro v i; have hi := hAll i
          simp only [hn, htr, hr, ↓reduceIte] at hi; exact hi v
  | fcvt f g =>
    rcases xs with ⟨a, ⟨⟩⟩; exact gfConvertFloat_all f g a hAll
  | vfcvt s d =>
    rcases xs with ⟨a, ⟨⟩⟩; exact gfConvertFloatTree_all s d a _ hAll
  | add _ | sub _ | mul _ | and _ | or _ | xor _ | shl _ | lshr _ | ashr _ | rotl _ | rotr _
    | umulw _ | smulw _ | udiv0 _ | sdiv0 _ | urem0 _ | srem0 _
    | mkpair _ _ | shufb _ | alignr _ _ | blendw _ _ | sha256msg1 | sha256msg2
    | pcmpMask _ _ | insertLane _ _ _ | perm128 _ _ | permd _ _ =>
    rcases xs with ⟨a, b, ⟨⟩⟩; intro i; exact hAll i
  | cmp _ _ _ hc | fcmp _ _ _ hc =>
    subst hc; rcases xs with ⟨a, b, ⟨⟩⟩; intro i; exact hAll i
  | udiv _ | sdiv _ | urem _ | srem _ =>
    rcases xs with ⟨a, b, ⟨⟩⟩; exact ⟨(hAll i0).1, fun i => (hAll i).2⟩
  | fadd t | fsub t | fmul t | fdiv t =>
    rcases xs with ⟨a, b, ⟨⟩⟩; exact gfLiftFloatRel2_all _ t a b _ hAll
  | ternlog _ _ | fshl _ | fshr _ | select _ | addc _ | subb _ | sha256rnds2 =>
    rcases xs with ⟨a, b, c, ⟨⟩⟩; intro i; exact hAll i
  | blend _ _ hc =>
    subst hc; rcases xs with ⟨a, b, c, ⟨⟩⟩; intro i; exact hAll i
  | ffma t =>
    rcases xs with ⟨a, b, c, ⟨⟩⟩; exact gfLiftFloatRel3_all _ t a b c _ hAll

private theorem gfRegion_comp_unique {p : BitVec 64} {sz : Nat} {m₁ m₂ m_out : Mem 64}
    (h1 : (Eq m₁ ⋆ region p sz) m_out) (h2 : (Eq m₂ ⋆ region p sz) m_out) : m₁ = m₂ := by
  obtain ⟨a1, r1, hu1, hd1, ha1, hr1⟩ := sep_iff.mp h1; subst ha1
  obtain ⟨a2, r2, hu2, hd2, ha2, hr2⟩ := sep_iff.mp h2; subst ha2
  have hDom : ∀ k, k ∈ r1 ↔ k ∈ r2 := fun k => by
    rw [UnivAddDeclIndWpBase.region_mem_iff hr1 k, UnivAddDeclIndWpBase.region_mem_iff hr2 k]
  apply ExtHashMap.ext_getElem?; intro k
  have hu : (m₁.union r1)[k]? = (m₂.union r2)[k]? := by rw [hu1, hu2]
  rw [ExtHashMap.union_eq, ExtHashMap.union_eq,
    ExtHashMap.getElem?_union, ExtHashMap.getElem?_union] at hu
  by_cases hkr1 : k ∈ r1
  · have hkr2 : k ∈ r2 := (hDom k).mp hkr1
    have h1n : k ∉ m₁ := fun h => by
      have hi : k ∈ m₁.inter r1 := by
        rw [ExtHashMap.inter_eq, ExtHashMap.mem_inter_iff]; exact ⟨h, hkr1⟩
      rw [hd1] at hi; exact ExtHashMap.not_mem_empty hi
    have h2n : k ∉ m₂ := fun h => by
      have hi : k ∈ m₂.inter r2 := by
        rw [ExtHashMap.inter_eq, ExtHashMap.mem_inter_iff]; exact ⟨h, hkr2⟩
      rw [hd2] at hi; exact ExtHashMap.not_mem_empty hi
    rw [ExtHashMap.getElem?_eq_none h1n, ExtHashMap.getElem?_eq_none h2n]
  · have hkr2 : k ∉ r2 := fun h => hkr1 ((hDom k).mpr h)
    rw [ExtHashMap.getElem?_eq_none hkr1, ExtHashMap.getElem?_eq_none hkr2] at hu
    simpa [Option.or_none] using hu

private theorem gfDenote_wp_all_3env {ι : Type} [Nonempty ι] (Γ₀ Γ₁ Γ₂ : Env)
    (hCall : ∀ {f : Sym} {as bs : List Ty} {xs : Tup Val as} {m : Mem 64}
        {P₀ : Post bs} {Ps : ι → Post bs} {E₀ : XPost} {Es : ι → XPost} {X : XPost},
      Γ₀ f as bs xs m P₀ E₀ →
      (∀ g cs ys m', E₀ g cs ys m' → X g cs ys m') →
      (∀ i, Γ₁ f as bs xs m (Ps i) (Es i)) →
      (∀ i g cs ys m', Es i g cs ys m' → X g cs ys m') →
      Γ₂ f as bs xs m (fun r m' => P₀ r m' ∧ ∀ i, Ps i r m') X)
    {rs : List Ty} :
    ∀ (tf : TFlat rs) (vs : List ((t : Ty) × Val t))
      (ls₀ : List ((ts : List Ty) × Cont ts)) (lsF : ι → List ((ts : List Ty) × Cont ts))
      (lsO : List ((ts : List Ty) × Cont ts))
      (Q₀ : Post rs) (Qs : ι → Post rs) (X : XPost),
      gfLabelEnvAll ls₀ lsF lsO → ∀ m,
      wp Γ₀ Q₀ X (denote Val Cont tf vs ls₀) m →
      (∀ i, wp Γ₁ (Qs i) X (denote Val Cont tf vs (lsF i)) m) →
      wp Γ₂ (fun r m' => Q₀ r m' ∧ ∀ i, Qs i r m') X (denote Val Cont tf vs lsO) m
  | .let_ op k => by
    intro vs ls₀ lsF lsO Q₀ Qs X hls m h0 hF
    dsimp only [denote] at h0 hF ⊢
    cases hda : denoteArgs vs op.args with
    | none => rw [hda] at h0; exact False.elim h0
    | some args' =>
      rw [hda] at h0; dsimp only at h0 ⊢
      have hBoth : ∀ s : Option ι,
          Op.wp ⟨op.code, args'⟩ (fun r =>
            match s with
            | none => wp Γ₀ Q₀ X (denote Val Cont k (pushTup r vs) ls₀) m
            | some i => wp Γ₁ (Qs i) X (denote Val Cont k (pushTup r vs) (lsF i)) m) :=
        fun s => match s with
          | none => h0
          | some i => by have hi := hF i; rw [hda] at hi; exact hi
      have hAll := gfOpCode_wp_all op.code (vals args') _ hBoth
      exact Op.wp_mono (fun r hr =>
        gfDenote_wp_all_3env Γ₀ Γ₁ Γ₂ hCall k (pushTup r vs) ls₀ lsF lsO Q₀ Qs X hls m
          (hr none) (fun i => hr (some i))) hAll
  | .roAddr _ _ | .fnAddr _ _ | .hlt => fun _ _ _ _ _ _ _ _ _ h0 _ => False.elim h0
  | .callInd fn _ args _ => by
    intro vs _ _ _ _ _ _ _ _ h0 _; dsimp only [denote] at h0
    cases hdf : denoteArg vs fn with
    | none => rw [hdf] at h0; exact False.elim h0
    | some _ =>
      rw [hdf] at h0
      cases hda : denoteArgs vs args with
      | none => rw [hda] at h0; exact False.elim h0
      | some _ => rw [hda] at h0; exact False.elim h0
  | .load t a k => by
    intro vs ls₀ lsF lsO Q₀ Qs X hls m h0 hF
    dsimp only [denote] at h0 hF ⊢
    cases hda : denoteArg vs a with
    | none => rw [hda] at h0; exact False.elim h0
    | some a' =>
      rw [hda] at h0; rcases h0 with ⟨v0, hv0, hk0⟩
      refine ⟨v0, hv0, gfDenote_wp_all_3env Γ₀ Γ₁ Γ₂ hCall k (⟨t, v0⟩ :: vs) ls₀ lsF lsO Q₀ Qs X
        hls m hk0 fun i => ?_⟩
      have hi := hF i; rw [hda] at hi; rcases hi with ⟨vi, hvi, hki⟩
      rw [hv0] at hvi; injection hvi with heq; subst heq; exact hki
  | .store v a k => by
    intro vs ls₀ lsF lsO Q₀ Qs X hls m h0 hF
    dsimp only [denote] at h0 hF ⊢
    cases hdv : denoteArg vs v with
    | none => rw [hdv] at h0; exact False.elim h0
    | some v' =>
      cases hda : denoteArg vs a with
      | none => rw [hdv, hda] at h0; exact False.elim h0
      | some a' =>
        rw [hdv, hda] at h0
        exact ⟨h0.1, gfDenote_wp_all_3env Γ₀ Γ₁ Γ₂ hCall k vs ls₀ lsF lsO Q₀ Qs X hls _ h0.2
          fun i => by have hi := hF i; rw [hdv, hda] at hi; exact hi.2⟩
  | .call f (as := as) bs args k _ => by
    intro vs ls₀ lsF lsO Q₀ Qs X hls m h0 hF
    dsimp only [denote] at h0 hF ⊢
    cases hda : denoteArgs vs args with
    | none => rw [hda] at h0; exact False.elim h0
    | some args' =>
      rw [hda] at h0; rcases h0 with ⟨P0, E0, hc0, hP0, hE0⟩
      have hExF : ∀ i, ∃ Pi Ei, Γ₁ f as bs (vals args') m Pi Ei ∧
          (∀ r m', Pi r m' → wp Γ₁ (Qs i) X (denote Val Cont k (pushTup r vs) (lsF i)) m') ∧
          (∀ g cs ys m', Ei g cs ys m' → X g cs ys m') := fun i => by
        have hi := hF i; rw [hda] at hi; exact hi
      let Ps : ι → Post bs := fun i => (hExF i).choose
      let Es : ι → XPost := fun i => (hExF i).choose_spec.choose
      have hComb := hCall hc0 hE0 (fun i => (hExF i).choose_spec.choose_spec.1)
        (fun i => (hExF i).choose_spec.choose_spec.2.2)
      refine ⟨fun r m' => P0 r m' ∧ ∀ i, Ps i r m', X, hComb,
        fun r m' ⟨hp0, hps⟩ =>
          gfDenote_wp_all_3env Γ₀ Γ₁ Γ₂ hCall k (pushTup r vs) ls₀ lsF lsO Q₀ Qs X hls m'
            (hP0 r m' hp0)
            (fun i => (hExF i).choose_spec.choose_spec.2.1 r m' (hps i)),
        fun _ _ _ _ hx => hx⟩
  | .callTable tbl (as := as) bs idx args k => by
    intro vs ls₀ lsF lsO Q₀ Qs X hls m h0 hF
    dsimp only [denote] at h0 hF ⊢
    cases hdi : denoteArg vs idx with
    | none => rw [hdi] at h0; exact False.elim h0
    | some idx' =>
      cases hda : denoteArgs vs args with
      | none => rw [hdi, hda] at h0; exact False.elim h0
      | some args' =>
        rw [hdi, hda] at h0; rcases h0 with ⟨f, hf, P0, E0, hc0, hP0, hE0⟩
        have hExF : ∀ i, ∃ Pi Ei, Γ₁ f as bs (vals args') m Pi Ei ∧
            (∀ r m', Pi r m' → wp Γ₁ (Qs i) X (denote Val Cont k (pushTup r vs) (lsF i)) m') ∧
            (∀ g cs ys m', Ei g cs ys m' → X g cs ys m') := fun i => by
          have hi := hF i; rw [hdi, hda] at hi
          rcases hi with ⟨fi, hfi, Pi, Ei, hci, hPi, hEi⟩
          rw [hf] at hfi; injection hfi with heq; subst heq
          exact ⟨Pi, Ei, hci, hPi, hEi⟩
        let Ps : ι → Post bs := fun i => (hExF i).choose
        let Es : ι → XPost := fun i => (hExF i).choose_spec.choose
        have hComb := hCall hc0 hE0 (fun i => (hExF i).choose_spec.choose_spec.1)
          (fun i => (hExF i).choose_spec.choose_spec.2.2)
        refine ⟨f, hf, fun r m' => P0 r m' ∧ ∀ i, Ps i r m', X, hComb,
          fun r m' ⟨hp0, hps⟩ =>
            gfDenote_wp_all_3env Γ₀ Γ₁ Γ₂ hCall k (pushTup r vs) ls₀ lsF lsO Q₀ Qs X hls m'
              (hP0 r m' hp0)
              (fun i => (hExF i).choose_spec.choose_spec.2.1 r m' (hps i)),
          fun _ _ _ _ hx => hx⟩
  | .stackalloc size align ts body k => by
    intro vs ls₀ lsF lsO Q₀ Qs X hls m ⟨hok, h0⟩ hF
    refine ⟨hok, fun p bs hal hlen m_all hm done hdone => ?_⟩
    let d0 : Cont ts := fun res m_out =>
      ∃ m', (Eq m' ⋆ region p size) m_out ∧
        wp Γ₀ Q₀ X (denote Val Cont k (pushTup res vs) ls₀) m'
    let dF : ι → Cont ts := fun i res m_out =>
      ∃ m', (Eq m' ⋆ region p size) m_out ∧
        wp Γ₁ (Qs i) X (denote Val Cont k (pushTup res vs) (lsF i)) m'
    have hDall : ∀ res m_out, d0 res m_out → (∀ i, dF i res m_out) → done res m_out := by
      intro res m_out ⟨m0, hm0, hk0⟩ hFi
      refine hdone res m_out ⟨m0, hm0,
        gfDenote_wp_all_3env Γ₀ Γ₁ Γ₂ hCall k (pushTup res vs) ls₀ lsF lsO Q₀ Qs X
          hls m0 hk0 fun i => ?_⟩
      obtain ⟨mi, hmi, hki⟩ := hFi i
      exact (gfRegion_comp_unique hmi hm0) ▸ hki
    have hb0 := h0 p bs hal hlen m_all hm d0 (fun _ _ h => h)
    have hbF : ∀ i, wp Γ₁
        (fun r m_out => ∃ m', (Eq m' ⋆ region p size) m_out ∧ Qs i r m')
        (fun g cs xs m_out => (X g cs xs ⋆ region p size) m_out)
        (denote Val Cont body (⟨i64, p⟩ :: vs) [⟨ts, dF i⟩]) m_all :=
      fun i => (hF i).2 p bs hal hlen m_all hm (dF i) (fun _ _ h => h)
    have hRes := gfDenote_wp_all_3env Γ₀ Γ₁ Γ₂ hCall body (⟨i64, p⟩ :: vs)
      [⟨ts, d0⟩] (fun i => [⟨ts, dF i⟩]) [⟨ts, done⟩]
      (fun r m_out => ∃ m', (Eq m' ⋆ region p size) m_out ∧ Q₀ r m')
      (fun i r m_out => ∃ m', (Eq m' ⋆ region p size) m_out ∧ Qs i r m')
      (fun g cs xs m_out => (X g cs xs ⋆ region p size) m_out)
      (gfLabelEnvAll_cons hDall (fun _ _ _ h => nomatch h)) m_all hb0 hbF
    refine wp_mono ?_ (fun _ _ _ _ hx => hx) _ m_all hRes
    rintro r m_out ⟨⟨m0, hm0, hq0⟩, hqF⟩
    refine ⟨m0, hm0, hq0, fun i => ?_⟩
    obtain ⟨mi, hmi, hqi⟩ := hqF i
    exact (gfRegion_comp_unique hmi hm0) ▸ hqi
  | .jnz c t e => by
    intro vs ls₀ lsF lsO Q₀ Qs X hls m h0 hF
    dsimp only [denote] at h0 hF ⊢
    cases hdc : denoteArg vs c with
    | none => rw [hdc] at h0; exact False.elim h0
    | some c' =>
      rw [hdc] at h0
      exact ⟨fun hc => gfDenote_wp_all_3env Γ₀ Γ₁ Γ₂ hCall t vs ls₀ lsF lsO Q₀ Qs X hls m (h0.1 hc)
          (fun i => by have hi := hF i; rw [hdc] at hi; exact hi.1 hc),
        fun hc => gfDenote_wp_all_3env Γ₀ Γ₁ Γ₂ hCall e vs ls₀ lsF lsO Q₀ Qs X hls m (h0.2 hc)
          (fun i => by have hi := hF i; rw [hdc] at hi; exact hi.2 hc)⟩
  | .jump (ts := ts) j args => by
    intro vs ls₀ lsF lsO Q₀ Qs X hls m h0 hF
    dsimp only [denote] at h0 hF ⊢
    cases hl0 : lookupL ls₀ ts j with
    | none => rw [hl0] at h0; exact False.elim h0
    | some j0 =>
      cases hda : denoteArgs vs args with
      | none => rw [hl0, hda] at h0; exact False.elim h0
      | some args' =>
        rw [hl0, hda] at h0
        have hExF : ∀ i, ∃ jf, lookupL (lsF i) ts j = some jf := fun i => by
          have hi := hF i; rw [hda] at hi
          cases hli : lookupL (lsF i) ts j with
          | none => rw [hli] at hi; exact False.elim hi
          | some jf => exact ⟨jf, rfl⟩
        obtain ⟨jo, hlo, hjo⟩ := hls ts j j0 hl0 hExF
        rw [hlo]
        refine hjo _ m h0 fun i jf hli => ?_
        have hi := hF i; rw [hli, hda] at hi; exact hi
  | .ret vs' => by
    intro vs ls₀ lsF lsO Q₀ Qs X _ m h0 hF
    dsimp only [denote] at h0 hF ⊢
    cases hda : denoteArgs vs vs' with
    | none => rw [hda] at h0; exact False.elim h0
    | some vs'' =>
      rw [hda] at h0
      exact ⟨h0, fun i => by have hi := hF i; rw [hda] at hi; exact hi⟩
  | .exit _ args => by
    intro vs ls₀ lsF lsO Q₀ Qs X _ m h0 _
    dsimp only [denote] at h0 ⊢
    cases hda : denoteArgs vs args with
    | none => rw [hda] at h0; exact False.elim h0
    | some args' => rw [hda] at h0; exact h0
  | .group bodies k => by
    intro vs ls₀ lsF lsO Q₀ Qs X hls m h0 hF Js hc
    let P_i : ι → Tup Cont _ → Prop := fun i Js' =>
      Closed Γ₁ (Qs i) X (denoteB Val Cont bodies vs (pushTup Js' (lsF i))) Js'
    let JsF : ι → Tup Cont _ := fun i => gfTupContLfp (P_i i)
    have hClosedF : ∀ i, P_i i (JsF i) := fun i =>
      gfClosed_lfp_le_step bodies vs (lsF i)
    have hUnfoldF : ∀ i, gfTupContLe (JsF i)
        (gfTupContStep Γ₁ (Qs i) X bodies vs (pushTup (JsF i) (lsF i))) := fun i => by
      have hStepLe := gfTupContStep_le_of_closed bodies vs (pushTup (JsF i) (lsF i)) (JsF i)
        (hClosedF i)
      have hStepClosed : P_i i
          (gfTupContStep Γ₁ (Qs i) X bodies vs (pushTup (JsF i) (lsF i))) :=
        gfTupContStep_closed bodies vs
          (gfLabelEnvLe_pushTup hStepLe (fun _ _ j hj => ⟨j, hj, fun _ _ h => h⟩))
      exact gfTupContLfp_le (P_i i) _ hStepClosed
    let JsGood := gfTupContGood JsF Js
    have hlsAll := gfLabelEnvAll_pushTup (gfTupContGood_all JsF Js) hls
    have hClosedGood : Closed Γ₀ Q₀ X
        (denoteB Val Cont bodies vs (pushTup JsGood ls₀)) JsGood := by
      have hWalk : ∀ {s : List (List Ty)} (tb : TBlocks rs s),
          (∀ (b : TFlat rs), sizeOf b < sizeOf tb →
            ∀ (vs' : List ((t : Ty) × Val t)) (m' : Mem 64),
              wp Γ₀ Q₀ X (denote Val Cont b vs' (pushTup JsGood ls₀)) m' →
              (∀ i, wp Γ₁ (Qs i) X (denote Val Cont b vs' (pushTup (JsF i) (lsF i))) m') →
              wp Γ₂ (fun r m'' => Q₀ r m'' ∧ ∀ i, Qs i r m'') X
                (denote Val Cont b vs' (pushTup Js lsO)) m') →
          ∀ (JF : ι → Tup Cont s) (JO : Tup Cont s),
          (∀ i, gfTupContLe (JF i)
            (gfTupContStep Γ₁ (Qs i) X tb vs (pushTup (JsF i) (lsF i)))) →
          Closed Γ₂ (fun r m' => Q₀ r m' ∧ ∀ i, Qs i r m') X
            (denoteB Val Cont tb vs (pushTup Js lsO)) JO →
          Closed Γ₀ Q₀ X (denoteB Val Cont tb vs (pushTup JsGood ls₀))
            (gfTupContGood JF JO) := by
        let rec go : ∀ {s : List (List Ty)} (tb : TBlocks rs s),
            (∀ (b : TFlat rs), sizeOf b < sizeOf tb →
              ∀ (vs' : List ((t : Ty) × Val t)) (m' : Mem 64),
                wp Γ₀ Q₀ X (denote Val Cont b vs' (pushTup JsGood ls₀)) m' →
                (∀ i, wp Γ₁ (Qs i) X (denote Val Cont b vs' (pushTup (JsF i) (lsF i))) m') →
                wp Γ₂ (fun r m'' => Q₀ r m'' ∧ ∀ i, Qs i r m'') X
                  (denote Val Cont b vs' (pushTup Js lsO)) m') →
            ∀ (JF : ι → Tup Cont s) (JO : Tup Cont s),
            (∀ i, gfTupContLe (JF i)
              (gfTupContStep Γ₁ (Qs i) X tb vs (pushTup (JsF i) (lsF i)))) →
            Closed Γ₂ (fun r m' => Q₀ r m' ∧ ∀ i, Qs i r m') X
              (denoteB Val Cont tb vs (pushTup Js lsO)) JO →
            Closed Γ₀ Q₀ X (denoteB Val Cont tb vs (pushTup JsGood ls₀))
              (gfTupContGood JF JO)
          | [], .nil, _, _, _, _, _ => trivial
          | ts0 :: _, .cons b bs, hRec, JF, JO, hUnf, hc => by
            have hltB : sizeOf b < sizeOf (TBlocks.cons (ts := ts0) b bs) := by
              simp only [TBlocks.cons.sizeOf_spec]; omega
            have hltBs : sizeOf bs < sizeOf (TBlocks.cons (ts := ts0) b bs) := by
              simp only [TBlocks.cons.sizeOf_spec]; omega
            exact ⟨fun xs m hb0 hJF =>
              hc.1 xs m (hRec b hltB (pushTup xs vs) m hb0 fun i => (hUnf i).1 xs m (hJF i)),
              go bs (fun b' hb' => hRec b' (Nat.lt_trans hb' hltBs))
                (fun i => (JF i).2) JO.2 (fun i => (hUnf i).2) hc.2⟩
        exact @go
      exact hWalk bodies (fun b _ vs' m' hb0 hbF =>
        gfDenote_wp_all_3env Γ₀ Γ₁ Γ₂ hCall b vs'
          (pushTup JsGood ls₀) (fun i => pushTup (JsF i) (lsF i)) (pushTup Js lsO)
          Q₀ Qs X hlsAll m' hb0 hbF) JsF Js hUnfoldF hc
    exact gfDenote_wp_all_3env Γ₀ Γ₁ Γ₂ hCall k vs
      (pushTup JsGood ls₀) (fun i => pushTup (JsF i) (lsF i)) (pushTup Js lsO)
      Q₀ Qs X hlsAll m (h0 JsGood hClosedGood) (fun i => hF i (JsF i) (hClosedF i))
termination_by tf => sizeOf tf
decreasing_by
  all_goals simp_wf; omega

public section

/-- 3-environment universal postcondition intersection for any well-formed `Func.wp`. -/
theorem gf_func_wp_all_3env {ι : Type} [Nonempty ι] {Γ₀ Γ₁ Γ₂ : Env}
    {as rs : List Ty} {f : Func as rs} (hwf : f.Wf)
    (hCall : ∀ {g : Sym} {a b : List Ty} {xs : Tup Val a} {m : Mem 64}
        {P₀ : Post b} {Ps : ι → Post b} {E₀ : XPost} {Es : ι → XPost} {X : XPost},
      Γ₀ g a b xs m P₀ E₀ →
      (∀ h cs ys m', E₀ h cs ys m' → X h cs ys m') →
      (∀ i, Γ₁ g a b xs m (Ps i) (Es i)) →
      (∀ i h cs ys m', Es i h cs ys m' → X h cs ys m') →
      Γ₂ g a b xs m (fun r m' => P₀ r m' ∧ ∀ i, Ps i r m') X)
    {xs : Tup Val as} {m : Mem 64} {Q₀ : Post rs} {Qs : ι → Post rs} {X : XPost}
    (h0 : Func.wp Γ₀ f xs m Q₀ X) (hAll : ∀ i, Func.wp Γ₁ f xs m (Qs i) X) :
    Func.wp Γ₂ f xs m (fun r m' => Q₀ r m' ∧ ∀ i, Qs i r m') X := by
  have hRen0 : wp Γ₀ Q₀ X (denote Val Cont (reifyFunc f) (pushTup xs []) []) m :=
    (Func.wp_iff_wpRo_empty Γ₀ (Func.renorm f) xs m Q₀ X).mpr
      ((Func.renorm_wpRo_iff hwf xs m Q₀ X).mpr ((Func.wp_iff_wpRo_empty Γ₀ f xs m Q₀ X).mp h0))
  have hRenF : ∀ i, wp Γ₁ (Qs i) X (denote Val Cont (reifyFunc f) (pushTup xs []) []) m :=
    fun i =>
      (Func.wp_iff_wpRo_empty Γ₁ (Func.renorm f) xs m (Qs i) X).mpr
        ((Func.renorm_wpRo_iff hwf xs m (Qs i) X).mpr
          ((Func.wp_iff_wpRo_empty Γ₁ f xs m (Qs i) X).mp (hAll i)))
  have hComb := gfDenote_wp_all_3env Γ₀ Γ₁ Γ₂ hCall (reifyFunc f) (pushTup xs [])
    [] (fun _ => []) [] Q₀ Qs X (fun _ _ _ h => nomatch h) m hRen0 hRenF
  exact (Func.wp_iff_wpRo_empty Γ₂ f xs m _ X).mpr
    ((Func.renorm_wpRo_iff hwf xs m _ X).mp
      ((Func.wp_iff_wpRo_empty Γ₂ (Func.renorm f) xs m _ X).mp hComb))

/-! ## 2. `v2ObsEnvAll` for `Env.semScc`, `BudgetEnv.semScc`, & `LinkedCertSccTables` -/

private theorem gf_fn_eq_of_nodup {fs : List Fn} (hnd : (fs.map Fn.name).Nodup)
    {a b : Fn} (ha : a ∈ fs) (hb : b ∈ fs) (hnm : a.name = b.name) : a = b := by
  induction fs with
  | nil => cases ha
  | cons _ _ ih =>
    rw [List.map_cons, List.nodup_cons] at hnd
    rcases List.mem_cons.mp ha with rfl | ha' <;> rcases List.mem_cons.mp hb with rfl | hb'
    · rfl
    · exact absurd (hnm ▸ List.mem_map_of_mem hb') hnd.1
    · exact absurd (hnm.symm ▸ List.mem_map_of_mem ha') hnd.1
    · exact ih hnd.2 ha' hb'

private theorem gf_bfn_eq_of_nodup {fs : List BudgetFn}
    (hnd : ((fs.map BudgetFn.toFn).map Fn.name).Nodup)
    {a b : BudgetFn} (ha : a ∈ fs) (hb : b ∈ fs) (hnm : a.toFn.name = b.toFn.name) : a = b := by
  induction fs with
  | nil => cases ha
  | cons _ _ ih =>
    rw [List.map_cons, List.map_cons, List.nodup_cons] at hnd
    rcases List.mem_cons.mp ha with rfl | ha' <;> rcases List.mem_cons.mp hb with rfl | hb'
    · rfl
    · exact absurd (hnm ▸ List.mem_map_of_mem (List.mem_map_of_mem hb')) hnd.1
    · exact absurd (hnm.symm ▸ List.mem_map_of_mem (List.mem_map_of_mem ha')) hnd.1
    · exact ih hnd.2 ha' hb'

private theorem gf_env_semScc_postMono {M : Module} {Γext : Env} :
    v2ObsEnvPostMono (Env.semScc M Γext) := by
  let S := Env.semScc M Γext
  let H : Env := fun f as bs xs m Q₁ X =>
    ∀ Q₂, (∀ r m', Q₁ r m' → Q₂ r m') → S f as bs xs m Q₂ X
  have hPre : Env.le (Env.sccOp M Γext H) H := by
    intro f as bs xs m Q₁ X ⟨hsig, fn, hmem, hnm, ha, hr, hwp⟩ Q₂ himp
    subst hr
    refine Env.lfp_pre (sccOp_mono M Γext) f as fn.rs xs m Q₂ X
      ⟨hsig, fn, hmem, hnm, ha, rfl, ?_⟩
    refine wp_mono himp (fun _ _ _ _ hx => hx) _ m (wp_env_mono ?_ _ m hwp)
    rintro g a b x mx P E (⟨hf, hh⟩ | ⟨he, hge⟩)
    · exact Or.inl ⟨hf, hh P (fun _ _ hp => hp)⟩
    · exact Or.inr ⟨he, hge⟩
  intro f as bs xs m Q₁ Q₂ X himp hS
  exact Env.lfp_le hPre f as bs xs m Q₁ X hS Q₂ himp

private theorem gf_env_semScc_xMono {M : Module} {Γext : Env} :
    v2ObsEnvXMono (Env.semScc M Γext) := by
  let S := Env.semScc M Γext
  let H : Env := fun f as bs xs m Q X₁ =>
    ∀ X₂, (∀ g cs ys m', X₁ g cs ys m' → X₂ g cs ys m') → S f as bs xs m Q X₂
  have hPre : Env.le (Env.sccOp M Γext H) H := by
    intro f as bs xs m Q X₁ ⟨hsig, fn, hmem, hnm, ha, hr, hwp⟩ X₂ himp
    subst hr
    refine Env.lfp_pre (sccOp_mono M Γext) f as fn.rs xs m Q X₂
      ⟨hsig, fn, hmem, hnm, ha, rfl, ?_⟩
    refine wp_mono (fun _ _ hq => hq) himp _ m (wp_env_mono ?_ _ m hwp)
    rintro g a b x mx P E (⟨hf, hh⟩ | ⟨he, hge⟩)
    · exact Or.inl ⟨hf, hh E (fun _ _ _ _ hx => hx)⟩
    · exact Or.inr ⟨he, hge⟩
  intro f as bs xs m Q X₁ X₂ himp hS
  exact Env.lfp_le hPre f as bs xs m Q X₁ hS X₂ himp

private theorem gf_budgetEnv_semScc_postMono {M : BudgetModule} {Γext : Env} (sb : Nat) :
    v2ObsEnvPostMono (BudgetEnv.semScc M Γext sb) := by
  let S := BudgetEnv.semScc M Γext
  let H : BudgetEnv := fun s f as bs xs m Q₁ X =>
    ∀ Q₂, (∀ r m', Q₁ r m' → Q₂ r m') → S s f as bs xs m Q₂ X
  have hPre : BudgetEnv.le (BudgetEnv.sccOp M Γext H) H := by
    intro s f as bs xs m Q₁ X ⟨bfn, hmem, hnm, ha, hr, hmax, hmin, hwp⟩ Q₂ himp
    subst hr
    refine BudgetEnv.lfp_closed (BudgetEnv.sccOp_mono M Γext) s f as bfn.toFn.rs xs m Q₂ X
      ⟨bfn, hmem, hnm, ha, rfl, hmax, hmin, ?_⟩
    refine wp_mono himp (fun _ _ _ _ hx => hx) _ m (wp_env_mono ?_ _ m hwp)
    rintro g a b x mx P E (⟨hf, hh⟩ | ⟨he, hge⟩)
    · exact Or.inl ⟨hf, hh P (fun _ _ hp => hp)⟩
    · exact Or.inr ⟨he, hge⟩
  intro f as bs xs m Q₁ Q₂ X himp hS
  exact BudgetEnv.lfp_le hPre sb f as bs xs m Q₁ X hS Q₂ himp

private theorem gf_budgetEnv_semScc_xMono {M : BudgetModule} {Γext : Env} (sb : Nat) :
    v2ObsEnvXMono (BudgetEnv.semScc M Γext sb) := by
  let S := BudgetEnv.semScc M Γext
  let H : BudgetEnv := fun s f as bs xs m Q X₁ =>
    ∀ X₂, (∀ g cs ys m', X₁ g cs ys m' → X₂ g cs ys m') → S s f as bs xs m Q X₂
  have hPre : BudgetEnv.le (BudgetEnv.sccOp M Γext H) H := by
    intro s f as bs xs m Q X₁ ⟨bfn, hmem, hnm, ha, hr, hmax, hmin, hwp⟩ X₂ himp
    subst hr
    refine BudgetEnv.lfp_closed (BudgetEnv.sccOp_mono M Γext) s f as bfn.toFn.rs xs m Q X₂
      ⟨bfn, hmem, hnm, ha, rfl, hmax, hmin, ?_⟩
    refine wp_mono (fun _ _ hq => hq) himp _ m (wp_env_mono ?_ _ m hwp)
    rintro g a b x mx P E (⟨hf, hh⟩ | ⟨he, hge⟩)
    · exact Or.inl ⟨hf, hh E (fun _ _ _ _ hx => hx)⟩
    · exact Or.inr ⟨he, hge⟩
  intro f as bs xs m Q X₁ X₂ himp hS
  exact BudgetEnv.lfp_le hPre sb f as bs xs m Q X₁ hS X₂ himp

/-- `Env.semScc M Γext` preserves `v2ObsEnvAll` whenever `M.fns` are well-formed, have unique
names, and are disjoint from `M.externs`. -/
theorem gf_env_semScc_all {M : Module} {Γext : Env}
    (hwf : ∀ f ∈ M.fns, f.Wf) (hnd : (M.fns.map Fn.name).Nodup)
    (hdisj : ∀ s, s ∈ M.fns.map Fn.sig → s ∉ M.externs.map Extern.sig)
    (hM : v2ObsEnvPostMono Γext) (hX : v2ObsEnvXMono Γext) (hA : v2ObsEnvAll Γext) :
    v2ObsEnvAll (Env.semScc M Γext) := by
  let S := Env.semScc M Γext
  have hSX : v2ObsEnvXMono S := gf_env_semScc_xMono (M := M) (Γext := Γext)
  let H : Env := fun f as bs xs m Q₀ X₀ =>
    ∀ {ι : Type} [Nonempty ι] (Qs : ι → Post bs) (X : XPost),
      (∀ g cs ys m', X₀ g cs ys m' → X g cs ys m') →
      (∀ i, S f as bs xs m (Qs i) X) → S f as bs xs m (fun r m' => Q₀ r m' ∧ ∀ i, Qs i r m') X
  have hPre : Env.le (Env.sccOp M Γext H) H := by
    intro f as bs xs m Q₀ X₀ ⟨hsig, fn, hmem, hnm, ha, hr, hwp⟩ ι hne Qs X hX0 hAll
    haveI : Nonempty ι := hne
    subst ha; subst hr
    have hwpX : Func.wp (Env.sccStep M H Γext) fn.body xs m Q₀ X :=
      wp_mono (fun _ _ h => h) hX0 _ m hwp
    have hUnf : ∀ i, Func.wp (Env.sccStep M S Γext) fn.body xs m (Qs i) X := fun i => by
      obtain ⟨_, fn', hmem', hnm', ha', hr', hwp'⟩ :=
        Env.lfp_post (sccOp_mono M Γext) f fn.as fn.rs xs m (Qs i) X (hAll i)
      have hEq := gf_fn_eq_of_nodup hnd hmem' hmem (hnm'.trans hnm.symm)
      subst hEq; exact hwp'
    refine Env.lfp_pre (sccOp_mono M Γext) f fn.as fn.rs xs m _ X
      ⟨hsig, fn, hmem, hnm, rfl, rfl, gf_func_wp_all_3env (hwf fn hmem) ?_ hwpX hUnf⟩
    intro g a b x mx P₀ Ps E₀ Es X' hc0 hE0 hcF hEF
    rcases hc0 with ⟨hf0, hh0⟩ | ⟨he0, hge0⟩
    · refine Or.inl ⟨hf0, hh0 Ps X' hE0 fun i => ?_⟩
      rcases hcF i with ⟨_, hsF⟩ | ⟨heF, _⟩
      · exact hSX g a b x mx (Ps i) (Es i) X' (hEF i) hsF
      · exact False.elim (hdisj _ hf0 heF)
    · have hge0' : Γext g a b x mx P₀ X' := hX g a b x mx P₀ E₀ X' hE0 hge0
      have hgeAll : ∀ s : Option ι,
          Γext g a b x mx (fun r m' => match s with | none => P₀ r m' | some i => Ps i r m') X' :=
        fun s => match s with
          | none => hge0'
          | some i => by
              rcases hcF i with ⟨hfF, _⟩ | ⟨_, hgeF⟩
              · exact False.elim (hdisj _ hfF he0)
              · exact hX g a b x mx (Ps i) (Es i) X' (hEF i) hgeF
      exact Or.inr ⟨he0, hM g a b x mx _ _ X' (fun r m' h => ⟨h none, fun i => h (some i)⟩)
        (hA hgeAll)⟩
  intro ι hne f as bs xs m Qs X hAll
  haveI : Nonempty ι := hne
  obtain ⟨i0⟩ := hne
  exact gf_env_semScc_postMono f as bs xs m _ _ X (fun _ _ h => h.2)
    (Env.lfp_le hPre f as bs xs m (Qs i0) X (hAll i0) Qs X (fun _ _ _ _ hx => hx) hAll)

/-- `BudgetEnv.semScc M Γext sb` preserves `v2ObsEnvAll` whenever `M.fns` are well-formed, have
unique names, and are disjoint from `M.extSigs`. -/
theorem gf_budgetEnv_semScc_all {M : BudgetModule} {Γext : Env}
    (hwf : ∀ bf ∈ M.fns, bf.toFn.Wf) (hnd : ((M.fns.map BudgetFn.toFn).map Fn.name).Nodup)
    (hdisj : ∀ s, s ∈ M.fnSigs → s ∉ M.extSigs)
    (hM : v2ObsEnvPostMono Γext) (hX : v2ObsEnvXMono Γext) (hA : v2ObsEnvAll Γext) (sb : Nat) :
    v2ObsEnvAll (BudgetEnv.semScc M Γext sb) := by
  let S := BudgetEnv.semScc M Γext
  have hSX : ∀ s, v2ObsEnvXMono (S s) := gf_budgetEnv_semScc_xMono (M := M) (Γext := Γext)
  let H : BudgetEnv := fun s f as bs xs m Q₀ X₀ =>
    ∀ {ι : Type} [Nonempty ι] (Qs : ι → Post bs) (X : XPost),
      (∀ g cs ys m', X₀ g cs ys m' → X g cs ys m') →
      (∀ i, S s f as bs xs m (Qs i) X) → S s f as bs xs m (fun r m' => Q₀ r m' ∧ ∀ i, Qs i r m') X
  have hPre : BudgetEnv.le (BudgetEnv.sccOp M Γext H) H := by
    intro s f as bs xs m Q₀ X₀ ⟨bfn, hmem, hnm, ha, hr, hmax, hmin, hwp⟩ ι hne Qs X hX0 hAll
    haveI : Nonempty ι := hne
    subst ha; subst hr
    have hwpX : Func.wp (BudgetEnv.callSlot M bfn (BudgetEnv.const Γext) H s)
        bfn.toFn.body xs m Q₀ X := wp_mono (fun _ _ h => h) hX0 _ m hwp
    have hUnf : ∀ i, Func.wp (BudgetEnv.callSlot M bfn (BudgetEnv.const Γext) S s)
        bfn.toFn.body xs m (Qs i) X := fun i => by
      obtain ⟨bfn', hmem', hnm', ha', hr', _, _, hwp'⟩ :=
        BudgetEnv.lfp_post (BudgetEnv.sccOp_mono M Γext) s f bfn.toFn.as bfn.toFn.rs xs m (Qs i) X
          (hAll i)
      have hEq := gf_bfn_eq_of_nodup hnd hmem' hmem (hnm'.trans hnm.symm)
      subst hEq; exact hwp'
    refine BudgetEnv.lfp_closed (BudgetEnv.sccOp_mono M Γext) s f bfn.toFn.as bfn.toFn.rs xs m _ X
      ⟨bfn, hmem, hnm, rfl, rfl, hmax, hmin, gf_func_wp_all_3env (hwf bfn hmem) ?_ hwpX hUnf⟩
    intro g a b x mx P₀ Ps E₀ Es X' hc0 hE0 hcF hEF
    rcases hc0 with ⟨hf0, hh0⟩ | ⟨he0, hge0⟩
    · refine Or.inl ⟨hf0, hh0 Ps X' hE0 fun i => ?_⟩
      rcases hcF i with ⟨_, hsF⟩ | ⟨heF, _⟩
      · exact hSX (s - bfn.maxFrame) g a b x mx (Ps i) (Es i) X' (hEF i) hsF
      · exact False.elim (hdisj _ hf0 heF)
    · have hge0' : Γext g a b x mx P₀ X' := hX g a b x mx P₀ E₀ X' hE0 hge0
      have hgeAll : ∀ o : Option ι,
          Γext g a b x mx (fun r m' => match o with | none => P₀ r m' | some i => Ps i r m') X' :=
        fun o => match o with
          | none => hge0'
          | some i => by
              rcases hcF i with ⟨hfF, _⟩ | ⟨_, hgeF⟩
              · exact False.elim (hdisj _ hfF he0)
              · exact hX g a b x mx (Ps i) (Es i) X' (hEF i) hgeF
      exact Or.inr ⟨he0, hM g a b x mx _ _ X' (fun r m' h => ⟨h none, fun i => h (some i)⟩)
        (hA hgeAll)⟩
  intro ι hne f as bs xs m Qs X hAll
  haveI : Nonempty ι := hne
  obtain ⟨i0⟩ := hne
  exact gf_budgetEnv_semScc_postMono sb f as bs xs m _ _ X (fun _ _ h => h.2)
    (BudgetEnv.lfp_le hPre sb f as bs xs m (Qs i0) X (hAll i0) Qs X (fun _ _ _ _ hx => hx) hAll)

/-- `ChunkTables.sem` preserves `v2ObsEnvPostMono ∧ v2ObsEnvXMono ∧ v2ObsEnvAll`. -/
theorem gf_chunkTables_all {T : Target} {lt : LegalTarget} {tables : List CallTable}
    {exits : List Sym} {nX : Nat} (extSigs : List SigEntry)
    (c : ChunkTables T lt tables exits nX) {Γ₀ : Env}
    (hwf : ∀ f ∈ c.fns, f.Wf) (hnd : (c.fns.map Fn.name).Nodup)
    (hdisj : ∀ s, s ∈ c.fns.map Fn.sig → s ∉ extSigs)
    (hM : v2ObsEnvPostMono Γ₀) (hX : v2ObsEnvXMono Γ₀) (hA : v2ObsEnvAll Γ₀) :
    v2ObsEnvPostMono (c.sem extSigs Γ₀) ∧ v2ObsEnvXMono (c.sem extSigs Γ₀) ∧
    v2ObsEnvAll (c.sem extSigs Γ₀) := by
  have hArm : ∀ {Γ₁ : Env} {ns : List SigEntry},
      (∀ s, s ∈ ns → s ∉ extSigs) →
      v2ObsEnvPostMono Γ₁ → v2ObsEnvXMono Γ₁ → v2ObsEnvAll Γ₁ →
      let E : Env := fun f as bs xs m Q X =>
        ((f, as, bs) ∈ ns ∧ Γ₁ f as bs xs m Q X) ∨
        ((f, as, bs) ∈ (externsOfSigs extSigs).map Extern.sig ∧ Γ₀ f as bs xs m Q X)
      v2ObsEnvPostMono E ∧ v2ObsEnvXMono E ∧ v2ObsEnvAll E := by
    intro Γ₁ ns hd hM1 hX1 hA1
    have hExtEq : (externsOfSigs extSigs).map Extern.sig = extSigs := externsOfSigs_map_sig extSigs
    refine ⟨?_, ?_, ?_⟩
    · intro f a b x m Q₁ Q₂ X hi h
      rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨h1, hM1 f a b x m Q₁ Q₂ X hi h2⟩
      · exact Or.inr ⟨h1, hM f a b x m Q₁ Q₂ X hi h2⟩
    · intro f a b x m Q X₁ X₂ hi h
      rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨h1, hX1 f a b x m Q X₁ X₂ hi h2⟩
      · exact Or.inr ⟨h1, hX f a b x m Q X₁ X₂ hi h2⟩
    · intro ι hne f a b x m Qs X hAll
      haveI : Nonempty ι := hne
      obtain ⟨i0⟩ := hne
      rcases hAll i0 with ⟨h1, _⟩ | ⟨h1, _⟩
      · refine Or.inl ⟨h1, hA1 fun i => ?_⟩
        rcases hAll i with ⟨_, h2⟩ | ⟨he, _⟩
        · exact h2
        · exact False.elim (hd _ h1 (hExtEq ▸ he))
      · refine Or.inr ⟨h1, hA fun i => ?_⟩
        rcases hAll i with ⟨hf, _⟩ | ⟨_, h2⟩
        · exact False.elim (hd _ hf (hExtEq ▸ h1))
        · exact h2
  have hRec : ∀ (bfs : List BudgetFn) (maxB : Nat) (exportBounds : List (Sym × Nat)),
      (∀ f ∈ bfs.map BudgetFn.toFn, f.Wf) →
      ((bfs.map BudgetFn.toFn).map Fn.name).Nodup →
      (∀ s, s ∈ (bfs.map BudgetFn.toFn).map Fn.sig → s ∉ extSigs) →
      let BM : BudgetModule := { fns := bfs, externs := externsOfSigs extSigs, exits := exits }
      let E : Env := BudgetEnv.sccStep BM (fun f as bs xs m Q X =>
        BudgetEnv.semScc BM Γ₀ (budgetBound exportBounds maxB f) f as bs xs m Q X) Γ₀
      v2ObsEnvPostMono E ∧ v2ObsEnvXMono E ∧ v2ObsEnvAll E := by
    intro bfs maxB exportBounds hwfB hndB hdisjB
    let BM : BudgetModule := { fns := bfs, externs := externsOfSigs extSigs, exits := exits }
    have hwfB' : ∀ bf ∈ BM.fns, bf.toFn.Wf := fun bf hbf => hwfB bf.toFn (List.mem_map_of_mem hbf)
    have hFnEq : BM.fnSigs = (bfs.map BudgetFn.toFn).map Fn.sig := by
      dsimp only [BM, BudgetModule.fnSigs]; rw [List.map_map]; rfl
    have hExtEq : BM.extSigs = extSigs := externsOfSigs_map_sig extSigs
    have hDisjBM : ∀ s, s ∈ BM.fnSigs → s ∉ BM.extSigs := fun s hs =>
      hExtEq ▸ hdisjB s (hFnEq ▸ hs)
    exact hArm (ns := BM.fnSigs) (fun s hs => hdisjB s (hFnEq ▸ hs))
      (fun f a b x m Q₁ Q₂ X hi h =>
        gf_budgetEnv_semScc_postMono (M := BM) (budgetBound exportBounds maxB f) f a b x m Q₁ Q₂ X
          hi h)
      (fun f a b x m Q X₁ X₂ hi h =>
        gf_budgetEnv_semScc_xMono (M := BM) (budgetBound exportBounds maxB f) f a b x m Q X₁ X₂
          hi h)
      (fun {_} _ f a b x m Qs X hAll =>
        gf_budgetEnv_semScc_all (M := BM) hwfB' hndB hDisjBM hM hX hA
          (budgetBound exportBounds maxB f) hAll)
  cases c with
  | legacy lc _ =>
    cases lc with
    | acyc cc =>
      have hdisj' : ∀ s, s ∈ cc.fs.map Fn.sig → s ∉ (externsOfSigs extSigs).map Extern.sig := by
        rw [externsOfSigs_map_sig]; exact hdisj
      exact hArm hdisj gf_env_semScc_postMono gf_env_semScc_xMono
        (gf_env_semScc_all hwf hnd hdisj' hM hX hA)
    | recBudgetSCC _ bfs _ maxB exportBounds _ =>
      exact hRec bfs maxB exportBounds hwf hnd hdisj
  | acyc cc =>
    have hdisj' : ∀ s, s ∈ cc.fs.map Fn.sig → s ∉ (externsOfSigs extSigs).map Extern.sig := by
      rw [externsOfSigs_map_sig]; exact hdisj
    exact hArm hdisj gf_env_semScc_postMono gf_env_semScc_xMono
      (gf_env_semScc_all hwf hnd hdisj' hM hX hA)
  | recBudgetSCC _ bfs _ maxB exportBounds _ =>
    exact hRec bfs maxB exportBounds hwf hnd hdisj

/-- `semChunksTables` preserves `v2ObsEnvPostMono ∧ v2ObsEnvXMono ∧ v2ObsEnvAll`. -/
theorem gf_semChunksTables_all {T : Target} {lt : LegalTarget} {tables : List CallTable}
    {exits : List Sym} {nX : Nat} :
    ∀ (cs : List (ChunkTables T lt tables exits nX)) (extSigs : List SigEntry) {Γ₀ : Env},
      (∀ f ∈ sccChunksFnsTables cs, f.Wf) →
      ((sccChunksFnsTables cs).map Fn.name).Nodup →
      (∀ f ∈ sccChunksFnsTables cs, f.sig ∉ extSigs) →
      v2ObsEnvPostMono Γ₀ → v2ObsEnvXMono Γ₀ → v2ObsEnvAll Γ₀ →
      v2ObsEnvPostMono (semChunksTables extSigs Γ₀ cs) ∧
      v2ObsEnvXMono (semChunksTables extSigs Γ₀ cs) ∧
      v2ObsEnvAll (semChunksTables extSigs Γ₀ cs)
  | [], _, _, _, _, _, hM, hX, hA => ⟨hM, hX, hA⟩
  | c :: cs, extSigs, _, hwf, hnd, hdisj, hM, hX, hA => by
    have hndSp : (c.fns.map Fn.name ++ (sccChunksFnsTables cs).map Fn.name).Nodup := by
      simpa [sccChunksFnsTables, List.map_append] using hnd
    rw [List.nodup_append] at hndSp
    have hDisjC : ∀ s, s ∈ c.fns.map Fn.sig → s ∉ extSigs := fun s hs => by
      obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hs
      exact hdisj f (List.mem_append_left _ hf)
    have ⟨hMc, hXc, hAc⟩ := gf_chunkTables_all extSigs c
      (fun f hf => hwf f (List.mem_append_left _ hf)) hndSp.1 hDisjC hM hX hA
    refine gf_semChunksTables_all cs (c.fns.map Fn.sig ++ extSigs)
      (fun f hf => hwf f (List.mem_append_right _ hf)) hndSp.2.1 (fun f hf hm => ?_) hMc hXc hAc
    rcases List.mem_append.mp hm with hInC | hInE
    · obtain ⟨g, hg, heq⟩ := List.mem_map.mp hInC
      exact hndSp.2.2 g.name (List.mem_map_of_mem hg) f.name (List.mem_map_of_mem hf)
        (congrArg Prod.fst heq)
    · exact hdisj f (List.mem_append_right _ hf) hInE

/-- `LinkedCertSccTables.sem` preserves `v2ObsEnvPostMono ∧ v2ObsEnvXMono ∧ v2ObsEnvAll`. -/
theorem gf_linkedCertSccTables_sem_all {T : Target} {L : TargetLayout T} {lt : LegalTarget}
    {hcl : Rega.LabelClean T.toIsa} {mod : Module} {tables : List CallTable}
    {ext₀ : List (SigEntry × Nat)} {exits : List Sym} {nX maxBound : Nat}
    {extSigs : List SigEntry}
    (cert : LinkedCertSccTables T L lt hcl mod tables ext₀ exits nX maxBound extSigs) {Γ₀ : Env}
    (hwf : ∀ f ∈ mod.fns, f.Wf) (hnd : (mod.fns.map Fn.name).Nodup)
    (hdisj : ∀ f ∈ mod.fns, f.sig ∉ extSigs)
    (hM : v2ObsEnvPostMono Γ₀) (hX : v2ObsEnvXMono Γ₀) (hA : v2ObsEnvAll Γ₀) :
    v2ObsEnvPostMono (cert.sem Γ₀) ∧ v2ObsEnvXMono (cert.sem Γ₀) ∧ v2ObsEnvAll (cert.sem Γ₀) := by
  have hwf' : ∀ f ∈ sccChunksFnsTables cert.chunks, f.Wf := fun f hf =>
    hwf f (cert.fns_eq ▸ hf)
  have hnd' : ((sccChunksFnsTables cert.chunks).map Fn.name).Nodup := by
    rw [← cert.fns_eq]; exact hnd
  have hdisj' : ∀ f ∈ sccChunksFnsTables cert.chunks, f.sig ∉ extSigs :=
    fun f hf => hdisj f (cert.fns_eq ▸ hf)
  exact gf_semChunksTables_all cert.chunks extSigs hwf' hnd' hdisj' hM hX hA

/-! ## 3. Singleton `lkSfNativeBinsCodeSpec` `v2ObsCodeSpecMono` & `v2ObsCodeSpecAll` -/

/-- `lkSfNativeBinsCodeSpec ro bins` satisfies `v2ObsCodeSpecMono`. -/
theorem gf_nativeBinsCodeSpec_mono (ro : RoState) (bins : List VerifiedNativeBin) :
    v2ObsCodeSpecMono (lkSfNativeBinsCodeSpec ro bins) := by
  intro p as bs xs m Q₁ Q₂ _ _ ⟨bin, hmem, ha, hb, hca, hsp⟩ hQ _
  subst ha; subst hb
  rcases hsp with ⟨b0, b1, wc, hwp, R, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, hm, hk⟩
  exact ⟨bin, hmem, rfl, rfl, hca, b0, b1, wc, hwp, R, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10,
    hm, fun m' hm' => hQ _ _ (hk m' hm')⟩

private theorem gf_bytes_unique_of_sep {a : BitVec 64} {bs₁ bs₂ : List UInt8}
    {R₁ R₂ : Mem 64 → Prop} {m : Mem 64}
    (hlen : bs₁.length = bs₂.length) (hfit : bs₁.length ≤ 2 ^ 64)
    (h1 : (bytes a bs₁ ⋆ R₁) m) (h2 : (bytes a bs₂ ⋆ R₂) m) : bs₁ = bs₂ := by
  have hld1 : m.loadBytes a bs₁.length = some bs₁ := loadBytes_sep_At hfit h1
  have hld2 : m.loadBytes a bs₁.length = some bs₂ := by
    rw [hlen]; exact loadBytes_sep_At (hlen ▸ hfit) h2
  rw [hld1] at hld2; exact Option.some.inj hld2

private theorem gf_byteArray_eq_of_data_toList {b₁ b₂ : ByteArray}
    (h : b₁.data.toList = b₂.data.toList) : b₁ = b₂ := by
  cases b₁ with | mk d1 => cases b₂ with | mk d2 =>
  congr 1; exact Array.ext' h

/-- Singleton `lkSfNativeBinsCodeSpec ro [bin]` unconditionally satisfies `v2ObsCodeSpecAll`! -/
theorem gf_nativeBinsCodeSpec_all (ro : RoState) (bin : VerifiedNativeBin) :
    v2ObsCodeSpecAll (lkSfNativeBinsCodeSpec ro [bin]) := by
  intro ι hne p as bs xs m Qs X hAll
  haveI : Nonempty ι := hne
  obtain ⟨i0⟩ := hne
  obtain ⟨bin0, hmem0, ha, hb, hca0, hsp0⟩ := hAll i0
  subst ha; subst hb
  simp only [List.mem_singleton] at hmem0; subst hmem0
  rcases xs with ⟨p0, l0, p1, l1, p2, l2, ⟨⟩⟩
  rcases hsp0 with ⟨b0, b1, wc, hwp, R0, hl0, hl1, hl2, hp0, hp1, hp2, hal2, hsum, hwc, hnw, hm0,
    hk0⟩
  obtain ⟨m0, mRest0, hu0, hd0, hmB0, hmR0⟩ := sep_iff.mp (by fperm hm0 :
    ((bytes p0 b0.data.toList ⋆ bytes p1 b1.data.toList ⋆
      bytes p2 (zeroByteArray wc).data.toList) ⋆ R0) m)
  have hm0Eq : (bytes p0 b0.data.toList ⋆ bytes p1 b1.data.toList ⋆
      bytes p2 (zeroByteArray wc).data.toList ⋆ Eq mRest0) m := by
    have t := sep_iff.mpr ⟨m0, mRest0, hu0, hd0, hmB0, rfl⟩; fperm t
  refine ⟨bin0, List.mem_singleton.mpr rfl, rfl, rfl, hca0, b0, b1, wc, hwp, Eq mRest0,
    hl0, hl1, hl2, hp0, hp1, hp2, hal2, hsum, hwc, hnw, hm0Eq, fun m' hm' i => ?_⟩
  obtain ⟨bini, hmemi, _, _, _, b0i, b1i, wci, hwpi, Ri, hl0i, hl1i, hl2i, _, _, _, _, hsumi, _,
    _, hmi, hki⟩ := hAll i
  simp only [List.mem_singleton] at hmemi; subst hmemi
  have hqbeLt : qbe3MaxBytes < 2 ^ 64 := by unfold qbe3MaxBytes; decide
  have hSz0 : b0.size = b0i.size := by
    have h := congrArg BitVec.toNat (hl0.symm.trans hl0i)
    simpa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : b0.size < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : b0i.size < 2 ^ 64)] using h
  have hSz1 : b1.size = b1i.size := by
    have h := congrArg BitVec.toNat (hl1.symm.trans hl1i)
    simpa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : b1.size < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : b1i.size < 2 ^ 64)] using h
  have hWcEq : wc = wci := by
    have h := congrArg BitVec.toNat (hl2.symm.trans hl2i)
    simpa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : wc < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : wci < 2 ^ 64)] using h
  have hB0Len : b0.data.toList.length = b0.size := Array.length_toList
  have hB0iLen : b0i.data.toList.length = b0i.size := Array.length_toList
  have hB1Len : b1.data.toList.length = b1.size := Array.length_toList
  have hB1iLen : b1i.data.toList.length = b1i.size := Array.length_toList
  have hB0Eq : b0 = b0i := gf_byteArray_eq_of_data_toList (gf_bytes_unique_of_sep
    (by rw [hB0Len, hB0iLen]; exact hSz0) (by omega)
    (by fperm hm0 : (bytes p0 b0.data.toList ⋆ _) m)
    (by fperm hmi : (bytes p0 b0i.data.toList ⋆ _) m))
  have hB1Eq : b1 = b1i := gf_byteArray_eq_of_data_toList (gf_bytes_unique_of_sep
    (by rw [hB1Len, hB1iLen]; exact hSz1) (by omega)
    (by fperm hm0 : (bytes p1 b1.data.toList ⋆ _) m)
    (by fperm hmi : (bytes p1 b1i.data.toList ⋆ _) m))
  subst hB0Eq; subst hB1Eq; subst hWcEq
  obtain ⟨mi, mResti, hui, hdi, hmBi, hmRi⟩ := sep_iff.mp (by fperm hmi :
    ((bytes p0 b0.data.toList ⋆ bytes p1 b1.data.toList ⋆
      bytes p2 (zeroByteArray wc).data.toList) ⋆ Ri) m)
  have hEqB : m0 = mi := by
    have hUniq : ∀ {a : BitVec 64} {l : List UInt8} {mA mB : Mem 64},
        bytes a l mA → bytes a l mB → mA = mB := fun hA hB => hA.symm.trans hB
    obtain ⟨m0ab, m0c, hu0a, _, h0ab, h0c⟩ := sep_iff.mp hmB0
    obtain ⟨m0a, m0b, hu0b, _, h0a, h0b⟩ := sep_iff.mp h0ab
    obtain ⟨miab, mic, huia, _, hiab, hic⟩ := sep_iff.mp hmBi
    obtain ⟨mia, mib, huib, _, hia, hib⟩ := sep_iff.mp hiab
    rw [← hu0a, ← huia, ← hu0b, ← huib,
      hUniq h0a hia, hUniq h0b hib, hUniq h0c hic]
  have hEqR : mRest0 = mResti := by
    subst hEqB
    apply ExtHashMap.ext_getElem?; intro k
    have hu : (m0.union mRest0)[k]? = (m0.union mResti)[k]? := by rw [hu0, hui]
    rw [ExtHashMap.union_eq, ExtHashMap.union_eq,
      ExtHashMap.getElem?_union, ExtHashMap.getElem?_union] at hu
    by_cases hk : k ∈ m0
    · have h1n : k ∉ mRest0 := fun h => by
        have hi : k ∈ m0.inter mRest0 := by
          rw [ExtHashMap.inter_eq, ExtHashMap.mem_inter_iff]; exact ⟨hk, h⟩
        rw [hd0] at hi; exact ExtHashMap.not_mem_empty hi
      have h2n : k ∉ mResti := fun h => by
        have hi : k ∈ m0.inter mResti := by
          rw [ExtHashMap.inter_eq, ExtHashMap.mem_inter_iff]; exact ⟨hk, h⟩
        rw [hdi] at hi; exact ExtHashMap.not_mem_empty hi
      rw [ExtHashMap.getElem?_eq_none h1n, ExtHashMap.getElem?_eq_none h2n]
    · rw [ExtHashMap.getElem?_eq_none hk] at hu; simpa using hu
  exact hki m' (sep_mono_r (fun _ he => by rw [← he, hEqR]; exact hmRi) hm')

/-! ## 4. Zero-`stackalloc` SCC & Chunk-Table RO-Disjointness Lifting -/

theorem gf_env_semScc_roDisj_lift {roMem : Mem 64} {M : Module} {Γ₁ Γ₂ : Env}
    (hwf : ∀ f ∈ M.fns, f.Wf ∧ v2DrvFnNoStackalloc f = true)
    (hΓ : ∀ g a b xs m P E, m.inter roMem = ∅ → Γ₁ g a b xs m P E →
      Γ₂ g a b xs m (fun r m' => m'.inter roMem = ∅ ∧ P r m') E) :
    ∀ g a b xs m P E, m.inter roMem = ∅ → Env.semScc M Γ₁ g a b xs m P E →
      Env.semScc M Γ₂ g a b xs m (fun r m' => m'.inter roMem = ∅ ∧ P r m') E := by
  let S₂ := Env.semScc M Γ₂
  let H : Env := fun g a b xs m P E =>
    m.inter roMem = ∅ → S₂ g a b xs m (fun r m' => m'.inter roMem = ∅ ∧ P r m') E
  have hpre : Env.le (Env.sccOp M Γ₁ H) H := by
    intro g a b xs m P E ⟨hsig, fn, hmem, hnm, ha, hr, hwp⟩ hd; subst hr
    have ⟨hfWf, hfNo⟩ := hwf fn hmem
    have hstep : ∀ g0 a0 b0 xs0 m0 P0 E0, m0.inter roMem = ∅ →
        Env.sccStep M H Γ₁ g0 a0 b0 xs0 m0 P0 E0 →
        Env.sccStep M S₂ Γ₂ g0 a0 b0 xs0 m0 (fun r m' => m'.inter roMem = ∅ ∧ P0 r m') E0 := by
      intro g0 a0 b0 xs0 m0 P0 E0 hd0 h0
      rcases h0 with ⟨hf, hh⟩ | hExt
      · exact Or.inl ⟨hf, hh hd0⟩
      · exact Or.inr ⟨hExt.1, hΓ g0 a0 b0 xs0 m0 P0 E0 hd0 hExt.2⟩
    exact Env.lfp_pre (sccOp_mono M Γ₂) g a fn.rs xs m _ E
      ⟨hsig, fn, hmem, hnm, ha, rfl, v2Drv_wp_noStackalloc_roDisj_lift hfWf hfNo hstep hd hwp⟩
  intro g a b xs m P E hd hS; exact Env.lfp_le hpre g a b xs m P E hS hd

theorem gf_budgetEnv_semScc_roDisj_lift {roMem : Mem 64} {BM : BudgetModule} {Γ₁ Γ₂ : Env}
    (hwf : ∀ bf ∈ BM.fns, bf.toFn.Wf ∧ v2DrvFnNoStackalloc bf.toFn = true)
    (hΓ : ∀ g a b xs m P E, m.inter roMem = ∅ → Γ₁ g a b xs m P E →
      Γ₂ g a b xs m (fun r m' => m'.inter roMem = ∅ ∧ P r m') E) :
    ∀ sb g a b xs m P E, m.inter roMem = ∅ → BudgetEnv.semScc BM Γ₁ sb g a b xs m P E →
      BudgetEnv.semScc BM Γ₂ sb g a b xs m (fun r m' => m'.inter roMem = ∅ ∧ P r m') E := by
  let S₂ := BudgetEnv.semScc BM Γ₂
  let H : BudgetEnv := fun sb g a b xs m P E =>
    m.inter roMem = ∅ → S₂ sb g a b xs m (fun r m' => m'.inter roMem = ∅ ∧ P r m') E
  have hpre : BudgetEnv.le (BudgetEnv.sccOp BM Γ₁ H) H := by
    intro sb g a b xs m P E ⟨bfn, hmem, hnm, ha, hr, hmax, hmin, hwp⟩ hd; subst hr
    have ⟨hfWf, hfNo⟩ := hwf bfn hmem
    have hstep : ∀ g0 a0 b0 xs0 m0 P0 E0, m0.inter roMem = ∅ →
        BudgetEnv.callSlot BM bfn (BudgetEnv.const Γ₁) H sb g0 a0 b0 xs0 m0 P0 E0 →
        BudgetEnv.callSlot BM bfn (BudgetEnv.const Γ₂) S₂ sb g0 a0 b0 xs0 m0
          (fun r m' => m'.inter roMem = ∅ ∧ P0 r m') E0 := by
      intro g0 a0 b0 xs0 m0 P0 E0 hd0 h0
      unfold BudgetEnv.callSlot BudgetEnv.sccStep BudgetEnv.const at h0 ⊢
      rcases h0 with ⟨h1, h2⟩ | ⟨h3, h4⟩
      · exact Or.inl ⟨h1, h2 hd0⟩
      · exact Or.inr ⟨h3, hΓ g0 a0 b0 xs0 m0 P0 E0 hd0 h4⟩
    exact BudgetEnv.lfp_closed (BudgetEnv.sccOp_mono BM Γ₂) sb g a bfn.toFn.rs xs m _ E
      ⟨bfn, hmem, hnm, ha, rfl, hmax, hmin,
       v2Drv_wp_noStackalloc_roDisj_lift hfWf hfNo hstep hd hwp⟩
  intro sb g a b xs m P E hd hS; exact BudgetEnv.lfp_le hpre sb g a b xs m P E hS hd

theorem gf_chunkTables_roDisj_lift {roMem : Mem 64} {T : Target} {lt : LegalTarget}
    {tables : List CallTable} {exits : List Sym} {nX : Nat} (extSigs : List SigEntry)
    (c : ChunkTables T lt tables exits nX) {Γ₁ Γ₂ : Env}
    (hwf : ∀ f ∈ c.fns, f.Wf ∧ v2DrvFnNoStackalloc f = true)
    (hΓ : ∀ g a b xs m P E, m.inter roMem = ∅ → Γ₁ g a b xs m P E →
      Γ₂ g a b xs m (fun r m' => m'.inter roMem = ∅ ∧ P r m') E) :
    ∀ g a b xs m P E, m.inter roMem = ∅ → c.sem extSigs Γ₁ g a b xs m P E →
      c.sem extSigs Γ₂ g a b xs m (fun r m' => m'.inter roMem = ∅ ∧ P r m') E := by
  have hAcyc : ∀ {M : Module}, (∀ f ∈ M.fns, f.Wf ∧ v2DrvFnNoStackalloc f = true) →
      ∀ g a b xs m P E, m.inter roMem = ∅ →
        ((g, a, b) ∈ M.fns.map Fn.sig ∧ Env.semScc M Γ₁ g a b xs m P E) ∨
        ((g, a, b) ∈ (externsOfSigs extSigs).map Extern.sig ∧ Γ₁ g a b xs m P E) →
        ((g, a, b) ∈ M.fns.map Fn.sig ∧
          Env.semScc M Γ₂ g a b xs m (fun r m' => m'.inter roMem = ∅ ∧ P r m') E) ∨
        ((g, a, b) ∈ (externsOfSigs extSigs).map Extern.sig ∧
          Γ₂ g a b xs m (fun r m' => m'.inter roMem = ∅ ∧ P r m') E) := by
    intro M hw g a b xs m P E hd h
    rcases h with ⟨hf, h1⟩ | ⟨he, h2⟩
    · exact Or.inl ⟨hf, gf_env_semScc_roDisj_lift hw hΓ g a b xs m P E hd h1⟩
    · exact Or.inr ⟨he, hΓ g a b xs m P E hd h2⟩
  have hRec : ∀ {BM : BudgetModule},
      (∀ bf ∈ BM.fns, bf.toFn.Wf ∧ v2DrvFnNoStackalloc bf.toFn = true) →
      ∀ {eb maxB} g a b xs m P E, m.inter roMem = ∅ →
        ((g, a, b) ∈ BM.fnSigs ∧ BudgetEnv.semScc BM Γ₁ (budgetBound eb maxB g) g a b xs m P E) ∨
        ((g, a, b) ∈ BM.extSigs ∧ Γ₁ g a b xs m P E) →
        ((g, a, b) ∈ BM.fnSigs ∧ BudgetEnv.semScc BM Γ₂ (budgetBound eb maxB g) g a b xs m
          (fun r m' => m'.inter roMem = ∅ ∧ P r m') E) ∨
        ((g, a, b) ∈ BM.extSigs ∧ Γ₂ g a b xs m (fun r m' => m'.inter roMem = ∅ ∧ P r m') E) := by
    intro BM hw eb maxB g a b xs m P E hd h
    rcases h with ⟨hf, h1⟩ | ⟨he, h2⟩
    · exact Or.inl ⟨hf, gf_budgetEnv_semScc_roDisj_lift hw hΓ _ g a b xs m P E hd h1⟩
    · exact Or.inr ⟨he, hΓ g a b xs m P E hd h2⟩
  cases c with
  | legacy lc _ => cases lc with
    | acyc _ => exact hAcyc hwf
    | recBudgetSCC _ _ _ _ _ _ => exact hRec (fun bf hbf => hwf bf.toFn (List.mem_map_of_mem hbf))
  | acyc _ => exact hAcyc hwf
  | recBudgetSCC _ _ _ _ _ _ => exact hRec (fun bf hbf => hwf bf.toFn (List.mem_map_of_mem hbf))

theorem gf_semChunksTables_roDisj_lift {roMem : Mem 64} {T : Target} {lt : LegalTarget}
    {tables : List CallTable} {exits : List Sym} {nX : Nat} :
    ∀ (cs : List (ChunkTables T lt tables exits nX)) (extSigs : List SigEntry) {Γ₁ Γ₂ : Env},
      (∀ f ∈ sccChunksFnsTables cs, f.Wf ∧ v2DrvFnNoStackalloc f = true) →
      (∀ g a b xs m P E, m.inter roMem = ∅ → Γ₁ g a b xs m P E →
        Γ₂ g a b xs m (fun r m' => m'.inter roMem = ∅ ∧ P r m') E) →
      ∀ g a b xs m P E, m.inter roMem = ∅ → semChunksTables extSigs Γ₁ cs g a b xs m P E →
        semChunksTables extSigs Γ₂ cs g a b xs m (fun r m' => m'.inter roMem = ∅ ∧ P r m') E
  | [], _, _, _, _, hΓ => hΓ
  | c :: cs, extSigs, _, _, hwf, hΓ =>
    gf_semChunksTables_roDisj_lift cs (c.fns.map Fn.sig ++ extSigs)
      (fun f hf => hwf f (List.mem_append_right _ hf))
      (gf_chunkTables_roDisj_lift extSigs c (fun f hf => hwf f (List.mem_append_left _ hf)) hΓ)

end

#assert_std3 gf_func_wp_all_3env
#assert_std3 gf_env_semScc_all
#assert_std3 gf_budgetEnv_semScc_all
#assert_std3 gf_chunkTables_all
#assert_std3 gf_semChunksTables_all
#assert_std3 gf_linkedCertSccTables_sem_all
#assert_std3 gf_nativeBinsCodeSpec_mono
#assert_std3 gf_nativeBinsCodeSpec_all
#assert_std3 gf_env_semScc_roDisj_lift
#assert_std3 gf_budgetEnv_semScc_roDisj_lift
#assert_std3 gf_chunkTables_roDisj_lift
#assert_std3 gf_semChunksTables_roDisj_lift

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2GrandFusionAll
