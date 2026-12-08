module

public import LeanQbe.T.LeanLCNF.Passes.ResetReuse.Insert
public import LeanQbe.T.LeanLCNF.Passes.ResetReuse.Expand
public import LeanQbe.T.LeanLCNF.Passes.ResetReuse.InsertSound
public import LeanQbe.T.LeanLCNF.Passes.ResetReuse.InsertWf
public import LeanQbe.T.LeanLCNF.Passes.ResetReuse.ExpandPureWf
public import LeanQbe.T.LeanLCNF.Passes.ResetReuse.ExpandPureSound
public import LeanQbe.T.LeanLCNF.Passes.ResetReuse.ExpandSound
public import LeanQbe.T.LeanLCNF.Passes.ResetReuse.LowerFbipSound

/-!
# Soundness of `insertResetReuse` + `expandResetReuse` (`Passes.ResetReuse.Sound`)

Top-level public soundness hub for the Lean 4 LCNF `ResetReuse` / `FBIP` compiler pass pair:

1. **`insertResetReuse` Soundness (`InsertSound`, `InsertWf`)**:
   - `insertResetReuse_pwp_sound` (Tier-P weakest-precondition preservation);
   - `insertResetReuse_pModuleOk`, `insertResetReuse_pModuleOkIdx`;
   - `insertResetReuse_peval_sound`, `insertResetReuse_peval_eq` (0-`sorry` `PEval` execution
     equivalence);
   - `insertResetReuse_noOrphanReuse`, `fbipCode_noResetReuse`, `fbipMod_noResetReuse`.

2. **`expandResetReuse` Tier-P & Tier-H Soundness (`ExpandPureWf`, `ExpandPureSound`,
   `ExpandSound`)**:
   - `expandResetReuse_pwp_sound`, `expandResetReuse_pModuleOk`, `expandResetReuse_pModuleOkIdx`;
   - `expandResetReuse_hwpFbip_sound`, `expandResetReuse_hwp_sound` (Tier-H Perceus heap/RC
     preservation across both exclusive in-place reuse and shared fallback allocation);
   - `expandResetReuse_hModuleOk`, `expandResetReuse_hModuleOkIdx`.

3. **End-to-End Lowering to `LeanLCNF.LExprSem` (`LowerFbipSound`)**:
   - `lowerCode_fbip_sound` (lowering all Phase-1 + FBIP `.isShared`, `.oset`, `.uset`, `.sset`,
     `.setTag`, `.del` constructs directly to `LExpr.wp`);
   - `expandResetReuse_lowerCode_sound`, `expandResetReuse_decl_lowerCode_sound`,
     `expandResetReuse_decl_lowerCode_sound_idx`.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.LeanLCNF.Passes.ResetReuse

open LeanQbe.T
open LeanQbe.T.Frontend.C0
open LeanQbe.T.LeanLCNF
open LeanQbe.T.LeanLCNF.Sem
open Std.ExtHashMap

/-- Top-level alias for Tier-P value soundness of `insertResetReuse`. -/
theorem insertResetReuse_sound {ar : PArity} {Δ : PEnv} {J : PJEnv} {ρ : PValEnv}
    {Q : PPost} {X : PXPost} {c : LcCode} (h : PWp ar Δ J ρ Q X c) :
    PWp ar Δ J ρ Q X (insertResetReuse c) :=
  insertResetReuse_pwp_sound h

/-- Top-level alias for Tier-H heap/RC soundness of `expandResetReuse`. -/
theorem expandResetReuse_sound {Δ : HEnv} {rt : BitVec 64} {retTy : LcTy}
    {J : HJEnv} {ρ : HValEnv} {Q : HPost} {X : HXPost} {c : LcCode} {σ : HState}
    (hwf : ResetContWf c = true) (h : HWpFbip Δ rt retTy J ρ Q X c σ) :
    HWp Δ rt retTy J ρ Q X (expandResetReuse c) σ :=
  expandResetReuse_hwp_sound hwf h

/-- **End-to-End Module-Declaration `expandResetReuseMod` → `LExpr.wp` Soundness**: any
declaration `d ∈ m.decls` of an `HModuleOkFbip` module expanded via `expandResetReuseDecl` and
lowered via `lowerCode (firstOrderLEnv (expandResetReuseMod m))` satisfies `LExpr.wp`. -/
theorem expandResetReuse_decl_lowerCode_sound {m : LcModule} {Δ : HEnv} {Γ : Env}
    {d : LcDecl} {rt : BitVec 64} {R : Mem 64 → Prop} {c : LCtx} {n n' : Nat} {e : LExpr}
    {as : List Word} {QH : HPost} {XH : HXPost} {QT : Post [c.retTy.toTTy]} {XT : XPost}
    {ρL : Frontend.C0.VEnv} {JL : JEnv} {σ : HState} {mem : Mem 64}
    (hwf : ∀ d0 ∈ m.decls, ResetContWf d0.body = true)
    (hmOk : HModuleOkFbip Δ m)
    (hfrag : (expandResetReuseMod m).inFbipFragment = true)
    (hΓ : HCallEnvOk (expandResetReuseMod m) Δ Γ)
    (hret : HEnv.RetTyped (expandResetReuseMod m) Δ)
    (hd : d ∈ m.decls) (hcRet : c.retTy = d.retTy)
    (hc : (expandResetReuseDecl d).body.inFbip (expandResetReuseMod m).decls
      (c.jps.map fun p => (p.1, p.2.2)) = true)
    (hrun : (lowerCode (firstOrderLEnv (expandResetReuseMod m)) c
      (expandResetReuseDecl d).body).run n = .ok (e, n'))
    (hsim : HSimInv Δ rt R c n QH XH QT XT
      HJEnv.empty (HValEnv.empty.bindAll d.params as) ρL JL)
    (hloop : ∀ lbl, c.loop? = some lbl →
      ∃ d0, (expandResetReuseMod m).decls.find? (·.name == c.fn) = some d0 ∧
        c.params = d0.params.map (·.ty))
    (hinv : HInv rt σ) (hpm : paramsMatch d.params as)
    (hspec : Δ d.name as σ QH XH)
    (hm : (HState.mem rt σ ⋆ R) mem) :
    LExpr.wp Γ QT XT e ρL JL mem := by
  have hd' : expandResetReuseDecl d ∈ (expandResetReuseMod m).decls :=
    List.mem_map.mpr ⟨d, hd, rfl⟩
  have hhwp := expandResetReuse_hModuleOkFbip hwf hmOk (expandResetReuseDecl d) hd'
    rt as σ QH XH hinv hpm hspec
  have hhwpC : HWpFbip Δ rt c.retTy HJEnv.empty
      (HValEnv.empty.bindAll d.params as) QH XH (expandResetReuseDecl d).body σ :=
    hcRet ▸ hhwp
  exact lowerCode_fbip_sound hfrag hΓ hret hc hrun hsim hloop hinv hm hhwpC

/-- **End-to-End Indexed Module-Declaration `expandResetReuseMod` → `LExpr.wp` Soundness**
(for recursive / self-tail FBIP modules such as `List.map`, `Tree.insert`, `List.reverse`). -/
theorem expandResetReuse_decl_lowerCode_sound_idx {m : LcModule} {Δ : Nat → HEnv} {Γ : Env}
    {k : Nat} {d : LcDecl} {rt : BitVec 64} {R : Mem 64 → Prop} {c : LCtx} {n n' : Nat} {e : LExpr}
    {as : List Word} {QH : HPost} {XH : HXPost} {QT : Post [c.retTy.toTTy]} {XT : XPost}
    {ρL : Frontend.C0.VEnv} {JL : JEnv} {σ : HState} {mem : Mem 64}
    (hwf : ∀ d0 ∈ m.decls, ResetContWf d0.body = true)
    (hmOk : HModuleOkIdxFbip Δ m)
    (hfrag : (expandResetReuseMod m).inFbipFragment = true)
    (hΓ : HCallEnvOk (expandResetReuseMod m)
      (match k with | 0 => HEnv.bot | k' + 1 => Δ k') Γ)
    (hret : HEnv.RetTyped (expandResetReuseMod m)
      (match k with | 0 => HEnv.bot | k' + 1 => Δ k'))
    (hd : d ∈ m.decls) (hcRet : c.retTy = d.retTy)
    (hc : (expandResetReuseDecl d).body.inFbip (expandResetReuseMod m).decls
      (c.jps.map fun p => (p.1, p.2.2)) = true)
    (hrun : (lowerCode (firstOrderLEnv (expandResetReuseMod m)) c
      (expandResetReuseDecl d).body).run n = .ok (e, n'))
    (hsim : HSimInv (match k with | 0 => HEnv.bot | k' + 1 => Δ k')
      rt R c n QH XH QT XT HJEnv.empty (HValEnv.empty.bindAll d.params as) ρL JL)
    (hloop : ∀ lbl, c.loop? = some lbl →
      ∃ d0, (expandResetReuseMod m).decls.find? (·.name == c.fn) = some d0 ∧
        c.params = d0.params.map (·.ty))
    (hinv : HInv rt σ) (hpm : paramsMatch d.params as)
    (hspec : Δ k d.name as σ QH XH)
    (hm : (HState.mem rt σ ⋆ R) mem) :
    LExpr.wp Γ QT XT e ρL JL mem := by
  have hd' : expandResetReuseDecl d ∈ (expandResetReuseMod m).decls :=
    List.mem_map.mpr ⟨d, hd, rfl⟩
  have hhwp := (expandResetReuse_hModuleOkIdxFbip hwf hmOk).2 k (expandResetReuseDecl d) hd'
    rt as σ QH XH hinv hpm hspec
  dsimp only [expandResetReuseDecl] at hhwp
  rw [← hcRet] at hhwp
  cases k <;> exact lowerCode_fbip_sound hfrag hΓ hret hc hrun hsim hloop hinv hm hhwp

end LeanQbe.T.LeanLCNF.Passes.ResetReuse

end
