module

public import LeanQbe.T.Main
import LeanQbe.T.MainLemmas
import LeanQbe.T.OptLemmas
import LeanQbe.T.CanonLemmas
import LeanQbe.T.CopyLemmas
import LeanQbe.T.GvnLemmas
import LeanQbe.T.DceParamLemmas
import LeanQbe.T.DivConstLemmas
import LeanQbe.T.IfOptLemmas
import LeanQbe.T.LicmLemmas
import LeanQbe.T.LegalLemmas
import LeanQbe.T.RegaLemmas

/-!
# Soundness of Configurable Mid-End `PassCfg` (`Fn.midWithPassCfg`, `compileFnWithPassCfg`)

Proves:
* Definitional specializations: `Fn.midWithPassCfg_full_eq`, `Fn.midWithPassCfg_zeroPass_eq`, and
  `Fn.midWithPassCfg_legalOnly_eq`.
* Well-formedness and WP preservation of `Func.earlyCtSafe`, `Func.lateCtSafe`,
  `Fn.earlyWithPassCfg`, and `Fn.midWithPassCfg` (`fn_midWithPassCfg_wf`,
  `fn_midWithPassCfg_ctSafe_spec`, `fn_midWithPassCfg_legalOnly_spec`).
* End-to-end backend soundness for zero-pass (`compileFnWithPassCfg_zeroPass_correct`) and
  `PassCfg.ctSafe` (`compileFnWithPassCfg_ctSafe_correct_iso`).
-/

set_option autoImplicit false

public section

namespace LeanQbe.T

theorem Fn.midWithPassCfg_full_eq (lt : LegalTarget) (f : Fn) :
    Fn.midWithPassCfg .full lt f = f.mid lt := rfl

theorem Fn.midWithPassCfg_zeroPass_eq (lt : LegalTarget) (f : Fn) :
    Fn.midWithPassCfg .zeroPass lt f = f := rfl

theorem Fn.midWithPassCfg_legalOnly_eq (lt : LegalTarget) (f : Fn) :
    Fn.midWithPassCfg .legalOnly lt f = f.legal lt := rfl

theorem Func.earlyCtSafe_wf {enableIfOpt : Bool} {as rs : List Ty} {f : Func as rs}
    (hf : f.Wf) : (Func.earlyCtSafe enableIfOpt f).Wf := by
  have _ := hf
  dsimp only [Func.earlyCtSafe]
  exact Func.renorm_wf _

theorem Func.earlyCtSafe_spec {enableIfOpt : Bool} {as rs : List Ty} {f : Func as rs}
    (hf : f.Wf) {Γ : Env} {xs : Tup Val as} {m : Mem 64} {Q : Post rs} {X : XPost}
    (hs : Func.spec Γ f xs m Q X) :
    Func.spec Γ (Func.earlyCtSafe enableIfOpt f) xs m Q X := by
  dsimp only [Func.earlyCtSafe]
  have h1w : (Func.canon f).Wf := Func.canon_wf hf
  have h1s := Func.canon_spec hf hs
  have h2w : (Func.copy (Func.canon f)).Wf := Func.copy_wf h1w
  have h2s := Func.copy_spec h1w h1s
  have h3w : (Func.gvn (Func.copy (Func.canon f))).Wf := Func.gvn_wf h2w
  have h3s := Func.gvn_spec h2w h2s
  have h4w : (Func.dceP (Func.gvn (Func.copy (Func.canon f)))).Wf := Func.dceP_wf h3w
  have h4s := Func.dceP_spec h3w h3s
  cases enableIfOpt
  · exact Func.renorm_spec h4w h4s
  · exact Func.renorm_spec (Func.ifOptBits_wf h4w) (Func.ifOptBits_spec h4w h4s)

theorem Func.lateCtSafe_wf {enableIfOpt enableLicm : Bool} {as rs : List Ty} {f : Func as rs}
    (hf : f.Wf) : (Func.lateCtSafe enableIfOpt enableLicm f).Wf := by
  have _ := hf
  dsimp only [Func.lateCtSafe]
  exact Func.renorm_wf _

theorem Func.lateCtSafe_spec {enableIfOpt enableLicm : Bool} {as rs : List Ty} {f : Func as rs}
    (hf : f.Wf) {Γ : Env} {xs : Tup Val as} {m : Mem 64} {Q : Post rs} {X : XPost}
    (hs : Func.spec Γ f xs m Q X) :
    Func.spec Γ (Func.lateCtSafe enableIfOpt enableLicm f) xs m Q X := by
  dsimp only [Func.lateCtSafe]
  have h1w : (Func.canon f).Wf := Func.canon_wf hf
  have h1s := Func.canon_spec hf hs
  have h2w : (Func.divConst (Func.canon f)).Wf := Func.divConst_wf h1w
  have h2s := Func.divConst_spec h1w h1s
  have h3w : (Func.copy (Func.divConst (Func.canon f))).Wf := Func.copy_wf h2w
  have h3s := Func.copy_spec h2w h2s
  have h4w : (Func.gvn (Func.copy (Func.divConst (Func.canon f)))).Wf := Func.gvn_wf h3w
  have h4s := Func.gvn_spec h3w h3s
  let f2 := if enableIfOpt then Func.ifOptBits (Func.gvn (Func.copy (Func.divConst (Func.canon f))))
            else Func.gvn (Func.copy (Func.divConst (Func.canon f)))
  have h5w : f2.Wf := by
    dsimp only [f2]; cases enableIfOpt
    · exact h4w
    · exact Func.ifOptBits_wf h4w
  have h5s : Func.spec Γ f2 xs m Q X := by
    dsimp only [f2]; cases enableIfOpt
    · exact h4s
    · exact Func.ifOptBits_spec h4w h4s
  have h6w : (Func.simplifyGroupFast f2).Wf := Func.simplifyGroupFast_wf f2
  have h6s := Func.simplifyGroupFast_spec h5w h5s
  let f2l := if enableLicm then Func.licm (Func.simplifyGroupFast f2)
             else Func.simplifyGroupFast f2
  have h7w : f2l.Wf := by
    dsimp only [f2l]; cases enableLicm
    · exact h6w
    · exact Func.licm_wf h6w
  have h7s : Func.spec Γ f2l xs m Q X := by
    dsimp only [f2l]; cases enableLicm
    · exact h6s
    · exact Func.licm_spec h6w h6s
  have h8w : (Func.dceP f2l).Wf := Func.dceP_wf h7w
  have h8s := Func.dceP_spec h7w h7s
  exact Func.renorm_spec h8w h8s

theorem fn_earlyWithPassCfg_wf (cfg : PassCfg) {f : Fn} (hwf : f.Wf) :
    (f.earlyWithPassCfg cfg).Wf := by
  unfold Fn.earlyWithPassCfg
  split
  · exact hwf
  · split
    · exact Func.earlyOpt_wf hwf
    · exact Func.earlyCtSafe_wf hwf

theorem fn_midWithPassCfg_wf (cfg : PassCfg) (lt : LegalTarget) {f : Fn} (hwf : f.Wf) :
    (Fn.midWithPassCfg cfg lt f).Wf := by
  dsimp only [Fn.midWithPassCfg]
  have hef : (f.earlyWithPassCfg cfg).Wf := fn_earlyWithPassCfg_wf cfg hwf
  split
  · split
    · exact hwf
    · exact Func.lateCtSafe_wf hef
  · split
    · exact fn_mid_wf hwf
    · split
      · exact Func.legal_wf lt hef
      · split
        · dsimp only [Fn.midFromEarly, Fn.Wf]
          rw [Fn.midStage_eq]
          exact Func.renorm_wf _
        · exact Func.lateCtSafe_wf (Func.legal_wf lt hef)

/-- End-to-end WP refinement across `PassCfg.ctSafe` (`earlyCtSafe → Legal lt → lateCtSafe`). -/
theorem fn_midWithPassCfg_ctSafe_spec {lt : LegalTarget} {f : Fn} (hwf : f.Wf)
    (hsupp : (f.earlyWithPassCfg .ctSafe).body.supportsSource lt = true) (Γ : Env)
    {xs : Tup Val f.as} {xs' : Tup Val (lt.legalSig f.as)} (hxs : encodeTup lt f.as xs = xs')
    {m : Mem 64} {P : Post f.rs} {E : XPost}
    {Q' : Post (lt.legalSig f.rs)} {X' : XPost}
    (hQ : ∀ r m₁, legalPost lt P r m₁ → Q' r m₁)
    (hX : ∀ g cs ys m₁, legalXPost lt E g cs ys m₁ → X' g cs ys m₁)
    (hs : Func.spec Γ f.body xs m P E) :
    Func.spec (legalEnv lt Γ) (Fn.midWithPassCfg .ctSafe lt f).body xs' m Q' X' := by
  subst hxs
  have hwf₁ : (Func.earlyCtSafe true f.body).Wf := Func.earlyCtSafe_wf hwf
  have hopt : Func.spec Γ (Func.earlyCtSafe true f.body) xs m P E :=
    Func.earlyCtSafe_spec hwf hs
  have hsupp' : (Func.earlyCtSafe true f.body).supportsSource lt = true := hsupp
  have hleg := Func.legal_spec lt (Func.earlyCtSafe true f.body) hwf₁ hsupp' Γ xs m P E hopt
  have hmono := Func.spec_mono (legalEnv lt Γ) (Func.legal lt (Func.earlyCtSafe true f.body))
    (encodeTup lt f.as xs) m (legalPost lt P) Q' (legalXPost lt E) X' hQ hX hleg
  dsimp only [Fn.midWithPassCfg, PassCfg.ctSafe, Fn.earlyWithPassCfg, Fn.legal]
  exact Func.lateCtSafe_spec (Func.legal_wf lt hwf₁) hmono

/-- End-to-end WP refinement across `PassCfg.legalOnly`. -/
theorem fn_midWithPassCfg_legalOnly_spec {lt : LegalTarget} {f : Fn} (hwf : f.Wf)
    (hsupp : f.body.supportsSource lt = true) (Γ : Env)
    {xs : Tup Val f.as} {xs' : Tup Val (lt.legalSig f.as)} (hxs : encodeTup lt f.as xs = xs')
    {m : Mem 64} {P : Post f.rs} {E : XPost}
    {Q' : Post (lt.legalSig f.rs)} {X' : XPost}
    (hQ : ∀ r m₁, legalPost lt P r m₁ → Q' r m₁)
    (hX : ∀ g cs ys m₁, legalXPost lt E g cs ys m₁ → X' g cs ys m₁)
    (hs : Func.spec Γ f.body xs m P E) :
    Func.spec (legalEnv lt Γ) (Fn.midWithPassCfg .legalOnly lt f).body xs' m Q' X' := by
  subst hxs
  exact Func.spec_mono (legalEnv lt Γ) (Func.legal lt f.body) (encodeTup lt f.as xs) m
    (legalPost lt P) Q' (legalXPost lt E) X' hQ hX
    (Func.legal_spec lt f.body hwf hsupp Γ xs m P E hs)

/-- Zero-pass backend compilation soundness (`PassCfg.zeroPass`): lowers `f` directly through
`Rega.lowerFn` + `postPair` with zero mid-end passes. -/
theorem compileFnWithPassCfg_zeroPass_correct (T : Target) [PostPairOk T] (host : T.mach.Host)
    (lt : LegalTarget) (hints : T.toIsa.Hints) (E : Rega.Ext) (f : Fn) (Γ : Env)
    (n nX : Nat) (bound : Sym → Nat) {code : List T.Directive} {k₀ : Nat}
    (hwf : f.Wf)
    (hl : Rega.lowerFn T.toIsa hints E (Fn.midWithPassCfg .zeroPass lt f) = .ok code)
    (hc : (T.toIsa.postPair code).IsInfixAt (T.mach.prog host) k₀) (hu : T.LabelsUnique host)
    (hfr : Rega.effFrame T.toIsa hints E ≤ n) (hn : n + T.frame.raBytes ≤ 2 ^ 64)
    (hcal : ∀ g as bs, (g, as, bs) ∈ E.callees →
      T.FnSpec host g (Γ g as bs) (bound g) nX ∧
      Rega.effFrame T.toIsa hints E + T.frame.raBytes + bound g ≤ n)
    (hex : ∀ g, g ∈ E.exits → T.Defined host g ∧ nX ≤ n) :
    T.FnSpec host f.name (f.body.wp Γ) n nX :=
  PostPairOk.lowerFn_correct host hints E f Γ n nX bound hwf hl hc hu hfr hn hcal hex

/-- `PassCfg.ctSafe` single-function backend compilation soundness (`S2` DOIT pipeline). -/
theorem compileFnWithPassCfg_ctSafe_correct_iso (T : Target) [PostPairOk T] (host : T.mach.Host)
    (lt : LegalTarget) (hints : T.toIsa.Hints) (E : Rega.Ext) (f : Fn) (Γ_src : Env)
    (n nX : Nat) (bound : Sym → Nat) {code : List T.Directive} {k₀ : Nat}
    (hwf : f.Wf) (hsupp : (f.earlyWithPassCfg .ctSafe).body.supportsSource lt = true)
    (hl : Rega.lowerFn T.toIsa hints E (Fn.midWithPassCfg .ctSafe lt f) = .ok code)
    (hc : (T.toIsa.postPair code).IsInfixAt (T.mach.prog host) k₀) (hu : T.LabelsUnique host)
    (hfr : Rega.effFrame T.toIsa hints E ≤ n) (hn : n + T.frame.raBytes ≤ 2 ^ 64)
    (hiso : ∀ as bs xs m P E', Γ_src f.name as bs xs m P E' → as = f.as ∧ bs = f.rs)
    (hsound : ∀ xs m P E', Γ_src f.name f.as f.rs xs m P E' → Func.spec Γ_src f.body xs m P E')
    (hcal : ∀ g as bs, (g, as, bs) ∈ E.callees →
      T.FnSpec host g (legalEnv lt Γ_src g as bs) (bound g) nX ∧
      Rega.effFrame T.toIsa hints E + T.frame.raBytes + bound g ≤ n)
    (hex : ∀ g, g ∈ E.exits → T.Defined host g ∧ nX ≤ n) :
    T.FnSpec host f.name
      (legalEnv lt Γ_src f.name (lt.legalSig f.as) (lt.legalSig f.rs)) n nX := by
  have hfn := PostPairOk.lowerFn_correct host hints E (Fn.midWithPassCfg .ctSafe lt f)
    (legalEnv lt Γ_src) n nX bound (fn_midWithPassCfg_wf .ctSafe lt hwf) hl hc hu hfr hn hcal hex
  intro xs' m Q' X' h
  refine hfn xs' m Q' X' ?_
  rcases h with ⟨as, bs, has, hbs, xs, P, Ep, hxs, hQ, hX, hΓ⟩
  obtain ⟨rfl, rfl⟩ := hiso as bs xs m P Ep hΓ
  have hxs' : encodeTup lt f.as xs = xs' := by simpa only [cast_eq] using hxs
  have hQ' : ∀ r m₁, legalPost lt P r m₁ → Q' r m₁ := by
    intro r m₁ hp; have := hQ r m₁ hp; rwa [cast_eq] at this
  exact fn_midWithPassCfg_ctSafe_spec hwf hsupp Γ_src hxs' hQ' hX (hsound xs m P Ep hΓ)

end LeanQbe.T
