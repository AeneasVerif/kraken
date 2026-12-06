module

public import LeanQbe.T.LeanLCNF.LcnfC0Full
public import LeanQbe.T.LeanLCNF.C0Extern
public import LeanQbe.T.LeanLCNF.Runtime.Proofs.Full
public import LeanQbe.T.LeanLCNF.Runtime.Proofs.Ffi
public import LeanQbe.T.MainCertProof
public import LeanQbe.T.MainCertScc
public import LeanQbe.T.AbiLemmas

/-!
# Target-Generic Linking Kit for Verified Lean `LCNF` Programs (`LcnfC0LinkKit`)

Architecture-free (`0` `Amd64`/`Arm64`/`Kraken.X64`/`Kraken.AArch64` imports) compositional
linking harness connecting any Lean `LCNF` program lowered via `lcnf_of_lean!` +
`splice_lcnf_tflat!` with the unified 80-function pure-C0 runtime (`rtC0CoreMod`):

1. **Module & signature helpers**: `lcnfProgMod`, `linkLcnfWithRtC0_fns_eq`,
   `linkLcnfWithRtC0_fns_wf`, `linkLcnfWithRtC0_legalSigAll`, and
   `lcnfProgMod_disjoint_rt_of_nodup`.
2. **`ModuleOk` composition**: `linkRtC0Env progEnv` combining `rtC0CoreEnv` (for all runtime
   callees) with `progEnv` (for user declarations), `rtC0Core_fn_wp_linkEnv` transferring
   `rtC0CoreMod_fn_sound` along `callsOk`, and `linkLcnfWithRtC0_moduleOk`.
3. **Target-generic certificate & `FnSpec` bridge**: `linkRtC0Cert` wrapping
   `LinkedCert.append`, `linkRtC0Cert_fnSpec`, `linkRtC0Cert_fnSpec_of_spec`, and
   `linkRtC0Cert_rt_fnSpec` for any `T : Target`.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.LeanLCNF

open LeanQbe.T
open LeanQbe.T.LeanLCNF.Runtime.Spec
open LeanQbe.T.LeanLCNF.Runtime.Spec.Lib
open LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum (rtR1Env)
open LeanQbe.T.LeanLCNF.Runtime.Proofs.Containers (rtR2Env)
open LeanQbe.T.LeanLCNF.Runtime.Proofs.Strings (rtR2bEnv)
open LeanQbe.T.LeanLCNF.Runtime.Proofs.Full

/-! ## 1. Linked Module Shape, Well-Formedness, & Signature Legality -/

/-- Canonical list of all `80` runtime symbol names provided by `rtC0CoreMod`. -/
@[expose] def rtCoreFnNames : List Sym :=
  rtC0CoreMod.fns.map Fn.name

/-- Standalone user `Module` wrapping `tfs : List Frontend.C0.TFlatFn` with `rtExitSyms`. -/
@[expose] def lcnfProgMod (progTfs : List Frontend.C0.TFlatFn) : Module :=
  { fns := Frontend.C0.tflatFnsToFns progTfs, externs := [], exits := rtExitSyms }

theorem linkLcnfWithRtC0_fns_eq (progTfs : List Frontend.C0.TFlatFn) :
    (linkLcnfWithRtC0 progTfs false).fns =
      rtC0CoreMod.fns ++ (lcnfProgMod progTfs).fns :=
  rfl

theorem linkLcnfWithRtC0_externs_eq (progTfs : List Frontend.C0.TFlatFn) :
    (linkLcnfWithRtC0 progTfs false).externs = [] :=
  rfl

theorem linkLcnfWithRtC0_exits_eq (progTfs : List Frontend.C0.TFlatFn) :
    (linkLcnfWithRtC0 progTfs false).exits = rtExitSyms :=
  rfl

theorem tflatFn_toFn_mem_progMod {progTfs : List Frontend.C0.TFlatFn} {tf : Frontend.C0.TFlatFn}
    (htf : tf ∈ progTfs) : tf.toFn ∈ (lcnfProgMod progTfs).fns :=
  List.mem_map_of_mem htf

theorem tflatFn_toFn_mem_linked {progTfs : List Frontend.C0.TFlatFn} {tf : Frontend.C0.TFlatFn}
    (htf : tf ∈ progTfs) : tf.toFn ∈ (linkLcnfWithRtC0 progTfs false).fns := by
  rw [linkLcnfWithRtC0_fns_eq]
  exact List.mem_append_right _ (tflatFn_toFn_mem_progMod htf)

theorem lcnfProgMod_fns_wf (progTfs : List Frontend.C0.TFlatFn) :
    ∀ f ∈ (lcnfProgMod progTfs).fns, f.Wf := by
  intro f hf
  obtain ⟨tf, _, rfl⟩ := List.mem_map.mp hf
  exact tf.toFn_wf

theorem linkLcnfWithRtC0_fns_wf (progTfs : List Frontend.C0.TFlatFn) :
    ∀ f ∈ (linkLcnfWithRtC0 progTfs false).fns, f.Wf := by
  intro f hf
  rw [linkLcnfWithRtC0_fns_eq, List.mem_append] at hf
  rcases hf with hrt | hprog
  · exact rtC0CoreMod_fns_wf f hrt
  · exact lcnfProgMod_fns_wf progTfs f hprog

theorem linkLcnfWithRtC0_legalSigAll (lt : LegalTarget) (progTfs : List Frontend.C0.TFlatFn)
    (hRt : checkLegalSigAll lt rtC0CoreMod.fns = true)
    (hProg : checkLegalSigAll lt (lcnfProgMod progTfs).fns = true) :
    LegalSigAll lt (linkLcnfWithRtC0 progTfs false).fns := by
  rw [linkLcnfWithRtC0_fns_eq]
  exact legalSigAll_append hRt (legalSigAll_of_check hProg)

theorem linkLcnfWithRtC0_nodup_of_checkAcyclic {progTfs : List Frontend.C0.TFlatFn}
    (hacyc : (linkLcnfWithRtC0 progTfs false).checkAcyclic = true) :
    (linkLcnfWithRtC0 progTfs false).namesNodup :=
  Module.namesNodup_of_checkNamesNodup ((Bool.and_eq_true _ _).mp hacyc).1

theorem lcnfProgMod_disjoint_rt_of_nodup {progTfs : List Frontend.C0.TFlatFn}
    (hnd : (linkLcnfWithRtC0 progTfs false).namesNodup) :
    ∀ f ∈ (lcnfProgMod progTfs).fns, f.name ∉ rtCoreFnNames := by
  intro f hf hmem
  have hnd' : ((rtC0CoreMod.fns ++ (lcnfProgMod progTfs).fns).map Fn.name).Nodup := by
    simpa [Module.namesNodup, Module.names, linkLcnfWithRtC0_fns_eq,
      linkLcnfWithRtC0_externs_eq] using hnd
  rw [List.map_append] at hnd'
  exact (List.nodup_append.mp hnd').2.2 f.name hmem f.name (List.mem_map_of_mem hf) rfl

/-! ## 2. Environment Composition (`linkRtC0Env`) & `ModuleOk` -/

/-- Partitioned combined specification environment: `rtC0CoreEnv` on all `rtC0CoreMod` symbols,
and `progEnv` on all remaining (user-program) symbols. -/
@[expose] def linkRtC0Env (progEnv : Env) : Env :=
  fun nm as rs xs m Q X =>
    if nm ∈ rtCoreFnNames then rtC0CoreEnv nm as rs xs m Q X
    else progEnv nm as rs xs m Q X

theorem linkRtC0Env_rt (progEnv : Env) {nm : Sym} (hmem : nm ∈ rtCoreFnNames)
    {as rs : List Ty} {xs : Tup Val as} {m : Mem 64} {Q : Post rs} {X : XPost} :
    linkRtC0Env progEnv nm as rs xs m Q X ↔ rtC0CoreEnv nm as rs xs m Q X := by
  simp only [linkRtC0Env, ite_eq_left hmem]

theorem linkRtC0Env_prog (progEnv : Env) {nm : Sym} (hmem : nm ∉ rtCoreFnNames)
    {as rs : List Ty} {xs : Tup Val as} {m : Mem 64} {Q : Post rs} {X : XPost} :
    linkRtC0Env progEnv nm as rs xs m Q X ↔ progEnv nm as rs xs m Q X := by
  simp only [linkRtC0Env, ite_eq_right hmem]

theorem linkRtC0Env_eq_or {progEnv : Env}
    (hRtOnly : ∀ nm as rs xs m Q X, rtC0CoreEnv nm as rs xs m Q X → nm ∈ rtCoreFnNames)
    (hProgOnly : ∀ nm as rs xs m Q X, progEnv nm as rs xs m Q X → nm ∉ rtCoreFnNames)
    {nm : Sym} {as rs : List Ty} {xs : Tup Val as} {m : Mem 64} {Q : Post rs} {X : XPost} :
    linkRtC0Env progEnv nm as rs xs m Q X ↔
      (rtC0CoreEnv nm as rs xs m Q X ∨ progEnv nm as rs xs m Q X) := by
  by_cases hmem : nm ∈ rtCoreFnNames
  · simp only [linkRtC0Env_rt progEnv hmem]
    exact ⟨Or.inl, fun h => h.elim id (fun hp => False.elim (hProgOnly _ _ _ _ _ _ _ hp hmem))⟩
  · simp only [linkRtC0Env_prog progEnv hmem]
    exact ⟨Or.inr, fun h => h.elim (fun hr => False.elim (hmem (hRtOnly _ _ _ _ _ _ _ hr))) id⟩

private theorem env_ofTable_le_of_sat :
    ∀ {tbl : List SpecEntry} {Γ' : Env}, Γ'.Sat tbl →
      ∀ f as bs xs m Q X, Env.ofTable tbl f as bs xs m Q X → Γ' f as bs xs m Q X
  | [], _, _, _, _, _, _, _, _, _, h => False.elim h
  | e :: es, Γ', hSat, f, as, bs, xs, m, Q, X, h => by
    rcases h with ⟨⟨rfl, rfl, rfl⟩, he⟩ | ⟨_, hrest⟩
    · exact hSat e List.mem_cons_self xs m Q X he
    · exact env_ofTable_le_of_sat (fun e' he' => hSat e' (.tail _ he'))
        f as bs xs m Q X hrest

theorem env_ofTable_sub {tbl : List SpecEntry} {Γ' : Env}
    (h : ∀ e ∈ tbl, ∀ xs m Q X, e.eff xs m Q X → Γ' e.name e.as e.rs xs m Q X) :
    ∀ f as bs xs m Q X, Env.ofTable tbl f as bs xs m Q X → Γ' f as bs xs m Q X :=
  env_ofTable_le_of_sat h

private theorem rtC0CoreEnv_sat_r1_externs :
    rtC0CoreEnv.Sat Runtime.Spec.BigNum.externSpecs := by
  intro e he
  simp only [Runtime.Spec.BigNum.externSpecs, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl
  · exact fun _ _ _ _ hs => rtC0CoreEnv_lcnf_alloc (lcnfAllocSpec_to_rem hs)
  · exact fun _ _ _ _ hs => rtC0CoreEnv_lcnf_dec_ref_cold hs

private theorem rtC0CoreEnv_sat_r2_externs :
    rtC0CoreEnv.Sat Runtime.Spec.Containers.externSpecs := by
  intro e he
  simp only [Runtime.Spec.Containers.externSpecs, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl
  · exact fun _ _ _ _ hs => rtC0CoreEnv_lcnf_alloc_rem hs
  · exact fun _ _ _ _ hs => rtC0CoreEnv_lcnf_free_obj hs
  · exact fun _ _ _ _ hs => rtC0CoreEnv_lcnf_dec_ref_cold hs
  · exact fun _ _ _ _ hs => rtC0CoreEnv_lcnf_mark_persistent hs

private theorem rtC0CoreEnv_sat_r2b_externs :
    rtC0CoreEnv.Sat Runtime.Spec.Strings.externSpecs := by
  intro e he
  simp only [Runtime.Spec.Strings.externSpecs, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact fun _ _ _ _ hs => rtC0CoreEnv_lcnf_alloc_rem hs
  · exact fun _ _ _ _ hs => rtC0CoreEnv_lcnf_free_obj hs
  · exact fun _ _ _ _ hs => rtC0CoreEnv_lcnf_dec_ref_cold hs
  · exact fun _ _ _ _ hs => rtC0CoreEnv_lcnf_mark_persistent hs
  · exact Runtime.Spec.Containers.has_r2_inc_obj rtC0CoreEnv_sat_containers
  · exact Runtime.Spec.Containers.has_r2_dec_obj rtC0CoreEnv_sat_containers
  · exact Runtime.Spec.Containers.has_r2_mem_copy_bytes rtC0CoreEnv_sat_containers
  · exact Runtime.Spec.Containers.has_r2_cmp_byte_slices rtC0CoreEnv_sat_containers
  · exact Runtime.Spec.Containers.has_r2_alloc_sarray rtC0CoreEnv_sat_containers
  · exact Runtime.Spec.Containers.has_r2_alloc_array rtC0CoreEnv_sat_containers

/-- Every R1 contract in `rtR1Env` implies its corresponding contract in `rtC0CoreEnv`. -/
theorem rtR1Env_le_rtC0CoreEnv :
    ∀ f as bs xs m Q X, rtR1Env f as bs xs m Q X → rtC0CoreEnv f as bs xs m Q X :=
  env_ofTable_le_of_sat
    (Env.Sat.append rtC0CoreEnv_sat_bignum rtC0CoreEnv_sat_r1_externs :
      rtC0CoreEnv.Sat Runtime.Spec.BigNum.allSpecs)

/-- Every R2 contract in `rtR2Env` implies its corresponding contract in `rtC0CoreEnv`. -/
theorem rtR2Env_le_rtC0CoreEnv :
    ∀ f as bs xs m Q X, rtR2Env f as bs xs m Q X → rtC0CoreEnv f as bs xs m Q X :=
  env_ofTable_le_of_sat
    (Env.Sat.append rtC0CoreEnv_sat_containers rtC0CoreEnv_sat_r2_externs :
      rtC0CoreEnv.Sat Runtime.Spec.Containers.allSpecs)

/-- Every R2b contract in `rtR2bEnv` implies its corresponding contract in `rtC0CoreEnv`. -/
theorem rtR2bEnv_le_rtC0CoreEnv :
    ∀ f as bs xs m Q X, rtR2bEnv f as bs xs m Q X → rtC0CoreEnv f as bs xs m Q X :=
  env_ofTable_le_of_sat
    (Env.Sat.append rtC0CoreEnv_sat_strings rtC0CoreEnv_sat_r2b_externs :
      rtC0CoreEnv.Sat Runtime.Spec.Strings.allSpecs)

theorem linkRtC0Env_of_rt {progEnv : Env} {nm : Sym}
    (hmem : nm ∈ rtCoreFnNames := by decide)
    {as rs : List Ty} {xs : Tup Val as} {m : Mem 64} {Q : Post rs} {X : XPost}
    (h : rtC0CoreEnv nm as rs xs m Q X) :
    linkRtC0Env progEnv nm as rs xs m Q X :=
  (linkRtC0Env_rt progEnv hmem).mpr h

theorem linkRtC0Env_of_r1 {progEnv : Env} {nm : Sym}
    (hmem : nm ∈ rtCoreFnNames := by decide)
    {as rs : List Ty} {xs : Tup Val as} {m : Mem 64} {Q : Post rs} {X : XPost}
    (h : rtR1Env nm as rs xs m Q X) :
    linkRtC0Env progEnv nm as rs xs m Q X :=
  linkRtC0Env_of_rt hmem (rtR1Env_le_rtC0CoreEnv _ _ _ _ _ _ _ h)

theorem linkRtC0Env_of_r2 {progEnv : Env} {nm : Sym}
    (hmem : nm ∈ rtCoreFnNames := by decide)
    {as rs : List Ty} {xs : Tup Val as} {m : Mem 64} {Q : Post rs} {X : XPost}
    (h : rtR2Env nm as rs xs m Q X) :
    linkRtC0Env progEnv nm as rs xs m Q X :=
  linkRtC0Env_of_rt hmem (rtR2Env_le_rtC0CoreEnv _ _ _ _ _ _ _ h)

theorem linkRtC0Env_of_r2b {progEnv : Env} {nm : Sym}
    (hmem : nm ∈ rtCoreFnNames := by decide)
    {as rs : List Ty} {xs : Tup Val as} {m : Mem 64} {Q : Post rs} {X : XPost}
    (h : rtR2bEnv nm as rs xs m Q X) :
    linkRtC0Env progEnv nm as rs xs m Q X :=
  linkRtC0Env_of_rt hmem (rtR2bEnv_le_rtC0CoreEnv _ _ _ _ _ _ _ h)

/-- Any runtime function `fn ∈ rtC0CoreMod.fns` satisfies `Func.wp` against `linkRtC0Env progEnv`
via `wp_env_agree_of_callsOk`, since `rtC0CoreMod` is acyclic and `0`-extern closed. -/
theorem rtC0Core_fn_wp_linkEnv (progEnv : Env) {fn : Fn} (hfn : fn ∈ rtC0CoreMod.fns)
    {xs : Tup Val fn.as} {m : Mem 64} {Q : Post fn.rs} {X : XPost}
    (hpre : linkRtC0Env progEnv fn.name fn.as fn.rs xs m Q X) :
    Func.wp (linkRtC0Env progEnv) fn.body xs m Q X := by
  have hmemName : fn.name ∈ rtCoreFnNames := List.mem_map_of_mem hfn
  have hpreRt : rtC0CoreEnv fn.name fn.as fn.rs xs m Q X :=
    (linkRtC0Env_rt progEnv hmemName).mp hpre
  have hwpRt := rtC0CoreMod_fn_sound hfn hpreRt
  obtain ⟨pre, post, hsplit⟩ := List.mem_iff_append.mp hfn
  have hfnOk := rtC0CoreMod_moduleOk.fnsOk pre fn post hsplit
  refine wp_env_agree_of_callsOk
    (hfnOk.1 Val (fun _ => Unit) Cont (fun _ => Unit) xs (Tup.units fn.as))
    hfnOk.2.1 (fun g as bs hg => ?_) m hwpRt
  simp only [rtC0CoreMod, List.map_nil, List.append_nil] at hg
  obtain ⟨gf, hgf, hsig⟩ := List.mem_map.mp hg
  have hgName : g ∈ rtCoreFnNames := by
    have hgf' : gf ∈ rtC0CoreMod.fns := hsplit ▸ List.mem_append_left _ hgf
    have hnm : gf.name = g := congrArg Prod.fst hsig
    exact hnm ▸ List.mem_map_of_mem hgf'
  intro xs' m' P E hcall
  exact (linkRtC0Env_rt progEnv hgName).mpr hcall

/-- Whole-module `Func.wp` soundness across all functions in `linkLcnfWithRtC0 progTfs false`. -/
theorem linkLcnfWithRtC0_wp_all {progTfs : List Frontend.C0.TFlatFn} (progEnv : Env)
    (hacyc : (linkLcnfWithRtC0 progTfs false).checkAcyclic = true)
    (hprogWp : ∀ fn ∈ (lcnfProgMod progTfs).fns,
      ∀ xs m Q X, progEnv fn.name fn.as fn.rs xs m Q X →
        Func.wp (linkRtC0Env progEnv) fn.body xs m Q X) :
    ∀ fn ∈ (linkLcnfWithRtC0 progTfs false).fns,
      ∀ xs m Q X, linkRtC0Env progEnv fn.name fn.as fn.rs xs m Q X →
        Func.wp (linkRtC0Env progEnv) fn.body xs m Q X := by
  have hnd := linkLcnfWithRtC0_nodup_of_checkAcyclic hacyc
  have hdisj := lcnfProgMod_disjoint_rt_of_nodup hnd
  intro fn hfn xs m Q X hpre
  rw [linkLcnfWithRtC0_fns_eq, List.mem_append] at hfn
  rcases hfn with hrt | hprog
  · exact rtC0Core_fn_wp_linkEnv progEnv hrt hpre
  · have hnot := hdisj fn hprog
    exact hprogWp fn hprog xs m Q X ((linkRtC0Env_prog progEnv hnot).mp hpre)

/-- Compositional `ModuleOk` for `linkLcnfWithRtC0 progTfs false` under `linkRtC0Env progEnv`. -/
theorem linkLcnfWithRtC0_moduleOk {progTfs : List Frontend.C0.TFlatFn} (progEnv : Env)
    (hacyc : (linkLcnfWithRtC0 progTfs false).checkAcyclic = true)
    (hprogWp : ∀ fn ∈ (lcnfProgMod progTfs).fns,
      ∀ xs m Q X, progEnv fn.name fn.as fn.rs xs m Q X →
        Func.wp (linkRtC0Env progEnv) fn.body xs m Q X) :
    ModuleOk (linkRtC0Env progEnv) (linkLcnfWithRtC0 progTfs false) :=
  Module.moduleOk_of_checkAcyclic hacyc (linkLcnfWithRtC0_fns_wf progTfs)
    (linkLcnfWithRtC0_wp_all progEnv hacyc hprogWp)

/-! ## 3. Target-Generic `LinkedCert.append` & `Target.FnSpec` Bridge -/

/-- Append a compiled user `LinkedCert` onto any pre-verified `rtC0CoreMod` certificate over any
target `T : Target`. -/
@[expose] noncomputable def linkRtC0Cert
    {T : Target} {L : TargetLayout T} {lt : LegalTarget} {hcl : Rega.LabelClean T.toIsa}
    {progTfs : List Frontend.C0.TFlatFn} {rtExt : List (SigEntry × Nat)} {maxB₁ maxB₂ : Nat}
    (rtCert : LinkedCert T L lt hcl rtC0CoreMod [] rtExitSyms 64 maxB₁)
    (progCert : LinkedCert T L lt hcl (lcnfProgMod progTfs) rtExt rtExitSyms 64 maxB₂)
    (hchk : checkLinkList L [] (rtCert.chunks ++ progCert.chunks) = true) :
    LinkedCert T L lt hcl (linkLcnfWithRtC0 progTfs false) [] rtExitSyms 64
      (Nat.max maxB₁ maxB₂) :=
  rtCert.append progCert rfl hchk

/-- Source-signature `T.Defined` + `T.FnSpec` for any user function `f ∈ (lcnfProgMod progTfs).fns`
on a linked `linkLcnfWithRtC0 progTfs false` certificate. -/
theorem linkRtC0Cert_fnSpec
    {T : Target} [PostPairOk T] {L : TargetLayout T} {lt : LegalTarget}
    {hcl : Rega.LabelClean T.toIsa}
    {progTfs : List Frontend.C0.TFlatFn} {maxB : Nat}
    (cert : LinkedCert T L lt hcl (linkLcnfWithRtC0 progTfs false) [] rtExitSyms 64 maxB)
    (progEnv : Env)
    (hacyc : (linkLcnfWithRtC0 progTfs false).checkAcyclic = true)
    (hleg : LegalSigAll lt (linkLcnfWithRtC0 progTfs false).fns)
    (hprogWp : ∀ fn ∈ (lcnfProgMod progTfs).fns,
      ∀ xs m Q X, progEnv fn.name fn.as fn.rs xs m Q X →
        Func.wp (linkRtC0Env progEnv) fn.body xs m Q X)
    {f : Fn} (hf : f ∈ (lcnfProgMod progTfs).fns)
    (hnoex : ∀ (args : Tup Val f.as) (m : Mem 64) (Q : Post f.rs) (X X' : XPost),
      progEnv f.name f.as f.rs args m Q X → progEnv f.name f.as f.rs args m Q X') :
    T.Defined cert.host f.name ∧
      T.FnSpec cert.host f.name (progEnv f.name f.as f.rs) (cert.bound f.name) 64 := by
  have hnd := linkLcnfWithRtC0_nodup_of_checkAcyclic hacyc
  have hnot := lcnfProgMod_disjoint_rt_of_nodup hnd f hf
  have hfLink : f ∈ (linkLcnfWithRtC0 progTfs false).fns := by
    rw [linkLcnfWithRtC0_fns_eq]
    exact List.mem_append_right _ hf
  have hres := cert.fnSpec_host_of_legalSigAll (linkRtC0Env progEnv) hacyc
    (linkLcnfWithRtC0_fns_wf progTfs) hleg (linkLcnfWithRtC0_wp_all progEnv hacyc hprogWp) hfLink
    (fun args m Q X X' h =>
      (linkRtC0Env_prog progEnv hnot).mpr
        (hnoex args m Q X X' ((linkRtC0Env_prog progEnv hnot).mp h)))
  refine ⟨hres.1, Target.FnSpec.of_spec T hres.2 fun args m Q X h => ?_⟩
  exact (linkRtC0Env_prog progEnv hnot).mpr h

/-- Specialization of `linkRtC0Cert_fnSpec` unwrapping `progEnv` into an explicit contract
`spec : Spec f.as f.rs`. -/
theorem linkRtC0Cert_fnSpec_of_spec
    {T : Target} [PostPairOk T] {L : TargetLayout T} {lt : LegalTarget}
    {hcl : Rega.LabelClean T.toIsa}
    {progTfs : List Frontend.C0.TFlatFn} {maxB : Nat}
    (cert : LinkedCert T L lt hcl (linkLcnfWithRtC0 progTfs false) [] rtExitSyms 64 maxB)
    (progEnv : Env)
    (hacyc : (linkLcnfWithRtC0 progTfs false).checkAcyclic = true)
    (hleg : LegalSigAll lt (linkLcnfWithRtC0 progTfs false).fns)
    (hprogWp : ∀ fn ∈ (lcnfProgMod progTfs).fns,
      ∀ xs m Q X, progEnv fn.name fn.as fn.rs xs m Q X →
        Func.wp (linkRtC0Env progEnv) fn.body xs m Q X)
    {f : Fn} (hf : f ∈ (lcnfProgMod progTfs).fns)
    (hnoex : ∀ (args : Tup Val f.as) (m : Mem 64) (Q : Post f.rs) (X X' : XPost),
      progEnv f.name f.as f.rs args m Q X → progEnv f.name f.as f.rs args m Q X')
    {spec : Spec f.as f.rs}
    (hspec : ∀ args m Q X, spec args m Q X → progEnv f.name f.as f.rs args m Q X) :
    T.Defined cert.host f.name ∧
      T.FnSpec cert.host f.name spec (cert.bound f.name) 64 := by
  have ⟨hdef, hfn⟩ := linkRtC0Cert_fnSpec cert progEnv hacyc hleg hprogWp hf hnoex
  exact ⟨hdef, Target.FnSpec.of_spec T hfn hspec⟩

/-- Source-signature `T.Defined` + `T.FnSpec` for any runtime function `fn ∈ rtC0CoreMod.fns`
on a linked `linkLcnfWithRtC0 progTfs false` certificate. -/
theorem linkRtC0Cert_rt_fnSpec
    {T : Target} [PostPairOk T] {L : TargetLayout T} {lt : LegalTarget}
    {hcl : Rega.LabelClean T.toIsa}
    {progTfs : List Frontend.C0.TFlatFn} {maxB : Nat}
    (cert : LinkedCert T L lt hcl (linkLcnfWithRtC0 progTfs false) [] rtExitSyms 64 maxB)
    (progEnv : Env)
    (hacyc : (linkLcnfWithRtC0 progTfs false).checkAcyclic = true)
    (hleg : LegalSigAll lt (linkLcnfWithRtC0 progTfs false).fns)
    (hprogWp : ∀ fn ∈ (lcnfProgMod progTfs).fns,
      ∀ xs m Q X, progEnv fn.name fn.as fn.rs xs m Q X →
        Func.wp (linkRtC0Env progEnv) fn.body xs m Q X)
    {fn : Fn} (hfn : fn ∈ rtC0CoreMod.fns)
    (hnoex : ∀ (args : Tup Val fn.as) (m : Mem 64) (Q : Post fn.rs) (X X' : XPost),
      rtC0CoreEnv fn.name fn.as fn.rs args m Q X →
        rtC0CoreEnv fn.name fn.as fn.rs args m Q X') :
    T.Defined cert.host fn.name ∧
      T.FnSpec cert.host fn.name (rtC0CoreEnv fn.name fn.as fn.rs) (cert.bound fn.name) 64 := by
  have hmem : fn.name ∈ rtCoreFnNames := List.mem_map_of_mem hfn
  have hfLink : fn ∈ (linkLcnfWithRtC0 progTfs false).fns := by
    rw [linkLcnfWithRtC0_fns_eq]
    exact List.mem_append_left _ hfn
  have hres := cert.fnSpec_host_of_legalSigAll (linkRtC0Env progEnv) hacyc
    (linkLcnfWithRtC0_fns_wf progTfs) hleg (linkLcnfWithRtC0_wp_all progEnv hacyc hprogWp) hfLink
    (fun args m Q X X' h =>
      (linkRtC0Env_rt progEnv hmem).mpr
        (hnoex args m Q X X' ((linkRtC0Env_rt progEnv hmem).mp h)))
  refine ⟨hres.1, Target.FnSpec.of_spec T hres.2 fun args m Q X h => ?_⟩
  exact (linkRtC0Env_rt progEnv hmem).mpr h

/-! ## 4. C0 FFI (`ffiMod`), C0 Kernel Composition, and `LinkedCertScc` Helpers (`F3`) -/

/-- Symbol list covering all `95` functions of `rtC0WithFfiMod` (`80` core + `15` FFI). -/
@[expose] def rtWithFfiFnNames : List Sym :=
  rtC0WithFfiMod.fns.map Fn.name

/-- Closed linked IR module combining `rtC0WithFfiMod` (`95` fns) and `progTfs`. -/
@[expose] def linkLcnfWithRtFfi (progTfs : List Frontend.C0.TFlatFn)
    (withFloats : Bool := false) : Module :=
  { fns := rtC0WithFfiMod.fns ++ Frontend.C0.tflatFnsToFns progTfs
    externs := if withFloats then rtC0FloatExterns else []
    exits := rtExitSyms }

/-- Closed linked IR module placing a verified C0 kernel module (`c0Fns`) BEFORE `rtC0WithFfiMod`
(`95` fns) and `progTfs` (`c0Fns ++ rtC0WithFfiMod.fns ++ progFns`). Placing zero-exit C0 kernels
first allows lifting them via `weakenNoExit` and reusing `rtC0WithFfiCert` with zero
recompilation. -/
@[expose] def linkLcnfWithC0RtFfi (c0Fns : List Fn) (progTfs : List Frontend.C0.TFlatFn)
    (withFloats : Bool := false) : Module :=
  { fns := c0Fns ++ rtC0WithFfiMod.fns ++ Frontend.C0.tflatFnsToFns progTfs
    externs := if withFloats then rtC0FloatExterns else []
    exits := rtExitSyms }

theorem linkLcnfWithRtFfi_fns_eq (progTfs : List Frontend.C0.TFlatFn) (withFloats : Bool) :
    (linkLcnfWithRtFfi progTfs withFloats).fns =
      rtC0WithFfiMod.fns ++ (lcnfProgMod progTfs).fns := rfl

theorem linkLcnfWithC0RtFfi_fns_eq (c0Fns : List Fn) (progTfs : List Frontend.C0.TFlatFn)
    (withFloats : Bool) :
    (linkLcnfWithC0RtFfi c0Fns progTfs withFloats).fns =
      c0Fns ++ rtC0WithFfiMod.fns ++ (lcnfProgMod progTfs).fns := rfl

theorem linkLcnfWithRtFfi_externs_eq (progTfs : List Frontend.C0.TFlatFn) :
    (linkLcnfWithRtFfi progTfs false).externs = [] := rfl

theorem linkLcnfWithC0RtFfi_externs_eq (c0Fns : List Fn) (progTfs : List Frontend.C0.TFlatFn) :
    (linkLcnfWithC0RtFfi c0Fns progTfs false).externs = [] := rfl

theorem linkLcnfWithRtFfi_exits_eq (progTfs : List Frontend.C0.TFlatFn) (withFloats : Bool) :
    (linkLcnfWithRtFfi progTfs withFloats).exits = rtExitSyms := rfl

theorem linkLcnfWithC0RtFfi_exits_eq (c0Fns : List Fn) (progTfs : List Frontend.C0.TFlatFn)
    (withFloats : Bool) :
    (linkLcnfWithC0RtFfi c0Fns progTfs withFloats).exits = rtExitSyms := rfl

private theorem mem_of_allFns {P : Fn → Prop} :
    ∀ {fs : List Fn}, AllFns P fs → ∀ {f : Fn}, f ∈ fs → P f
  | [], _, _, h => nomatch h
  | _ :: _, h, _, hm => by
    rcases List.mem_cons.mp hm with rfl | hm'
    · exact h.1
    · exact mem_of_allFns h.2 hm'

theorem linkLcnfWithRtFfi_fns_wf (progTfs : List Frontend.C0.TFlatFn) (withFloats : Bool := false) :
    ∀ f ∈ (linkLcnfWithRtFfi progTfs withFloats).fns, f.Wf := by
  intro f hf
  rw [linkLcnfWithRtFfi_fns_eq, List.mem_append] at hf
  rcases hf with hrt | hprog
  · exact mem_of_allFns rtC0WithFfiMod_allFns_wf hrt
  · exact lcnfProgMod_fns_wf progTfs f hprog

theorem linkLcnfWithC0RtFfi_fns_wf {c0Fns : List Fn} (hc0Wf : ∀ f ∈ c0Fns, f.Wf)
    (progTfs : List Frontend.C0.TFlatFn) (withFloats : Bool := false) :
    ∀ f ∈ (linkLcnfWithC0RtFfi c0Fns progTfs withFloats).fns, f.Wf := by
  intro f hf
  rw [linkLcnfWithC0RtFfi_fns_eq, List.mem_append, List.mem_append] at hf
  rcases hf with (hc0 | hrt) | hprog
  · exact hc0Wf f hc0
  · exact mem_of_allFns rtC0WithFfiMod_allFns_wf hrt
  · exact lcnfProgMod_fns_wf progTfs f hprog

theorem linkLcnfWithRtFfi_legalSigAll (lt : LegalTarget) (progTfs : List Frontend.C0.TFlatFn)
    (hcheck : checkLegalSigAll lt (linkLcnfWithRtFfi progTfs false).fns = true) :
    LegalSigAll lt (linkLcnfWithRtFfi progTfs false).fns :=
  legalSigAll_of_check hcheck

theorem linkLcnfWithC0RtFfi_legalSigAll (lt : LegalTarget) (c0Fns : List Fn)
    (progTfs : List Frontend.C0.TFlatFn)
    (hcheck : checkLegalSigAll lt (linkLcnfWithC0RtFfi c0Fns progTfs false).fns = true) :
    LegalSigAll lt (linkLcnfWithC0RtFfi c0Fns progTfs false).fns :=
  legalSigAll_of_check hcheck

theorem linkLcnfWithRtFfi_nodup_of_checkAcyclic {progTfs : List Frontend.C0.TFlatFn}
    (hacyc : (linkLcnfWithRtFfi progTfs false).checkAcyclic = true) :
    (linkLcnfWithRtFfi progTfs false).namesNodup := by
  simp only [Module.checkAcyclic, Bool.and_eq_true] at hacyc
  exact Module.namesNodup_of_checkNamesNodup hacyc.1

theorem lcnfProgMod_disjoint_rtFfi_of_nodup {progTfs : List Frontend.C0.TFlatFn}
    (hnd : (linkLcnfWithRtFfi progTfs false).namesNodup) :
    ∀ fn ∈ (lcnfProgMod progTfs).fns, fn.name ∉ rtWithFfiFnNames := by
  intro fn hfn hmem
  have hndFns :
      (rtC0WithFfiMod.fns.map Fn.name ++ (lcnfProgMod progTfs).fns.map Fn.name).Nodup := by
    simpa [Module.namesNodup, Module.names, List.map_append,
      linkLcnfWithRtFfi_fns_eq, linkLcnfWithRtFfi_externs_eq] using hnd
  exact (List.nodup_append.mp hndFns).2.2 fn.name hmem fn.name (List.mem_map_of_mem hfn) rfl

/-- Environment combining `rtC0WithFfiEnv` (`95` fns) and `progEnv`. -/
@[expose] def linkRtWithFfiEnv (progEnv : Env) : Env :=
  fun nm as rs xs m Q X =>
    if nm ∈ rtWithFfiFnNames then rtC0WithFfiEnv nm as rs xs m Q X
    else progEnv nm as rs xs m Q X

/-- Three-tier environment combining `c0Env` (for `c0Names`), `rtC0WithFfiEnv` (`95` fns), and
`progEnv`. -/
@[expose] def linkC0RtWithFfiEnv (c0Names : List Sym) (c0Env progEnv : Env) : Env :=
  fun nm as rs xs m Q X =>
    if nm ∈ c0Names then c0Env nm as rs xs m Q X
    else if nm ∈ rtWithFfiFnNames then rtC0WithFfiEnv nm as rs xs m Q X
    else progEnv nm as rs xs m Q X

theorem linkRtWithFfiEnv_rt (progEnv : Env) {nm : Sym} (hmem : nm ∈ rtWithFfiFnNames)
    {as rs : List Ty} {xs : Tup Val as} {m : Mem 64} {Q : Post rs} {X : XPost} :
    linkRtWithFfiEnv progEnv nm as rs xs m Q X ↔ rtC0WithFfiEnv nm as rs xs m Q X := by
  simp [linkRtWithFfiEnv, hmem]

theorem linkRtWithFfiEnv_prog (progEnv : Env) {nm : Sym} (hmem : nm ∉ rtWithFfiFnNames)
    {as rs : List Ty} {xs : Tup Val as} {m : Mem 64} {Q : Post rs} {X : XPost} :
    linkRtWithFfiEnv progEnv nm as rs xs m Q X ↔ progEnv nm as rs xs m Q X := by
  simp [linkRtWithFfiEnv, hmem]

theorem linkC0RtWithFfiEnv_c0 {c0Names : List Sym} (c0Env progEnv : Env) {nm : Sym}
    (hmem : nm ∈ c0Names) {as rs : List Ty} {xs : Tup Val as} {m : Mem 64}
    {Q : Post rs} {X : XPost} :
    linkC0RtWithFfiEnv c0Names c0Env progEnv nm as rs xs m Q X ↔
      c0Env nm as rs xs m Q X := by
  simp [linkC0RtWithFfiEnv, hmem]

theorem linkC0RtWithFfiEnv_rt {c0Names : List Sym} (c0Env progEnv : Env) {nm : Sym}
    (hnotc0 : nm ∉ c0Names) (hmem : nm ∈ rtWithFfiFnNames)
    {as rs : List Ty} {xs : Tup Val as} {m : Mem 64} {Q : Post rs} {X : XPost} :
    linkC0RtWithFfiEnv c0Names c0Env progEnv nm as rs xs m Q X ↔
      rtC0WithFfiEnv nm as rs xs m Q X := by
  simp [linkC0RtWithFfiEnv, hnotc0, hmem]

theorem linkC0RtWithFfiEnv_prog {c0Names : List Sym} (c0Env progEnv : Env) {nm : Sym}
    (hnotc0 : nm ∉ c0Names) (hnotrt : nm ∉ rtWithFfiFnNames)
    {as rs : List Ty} {xs : Tup Val as} {m : Mem 64} {Q : Post rs} {X : XPost} :
    linkC0RtWithFfiEnv c0Names c0Env progEnv nm as rs xs m Q X ↔
      progEnv nm as rs xs m Q X := by
  simp [linkC0RtWithFfiEnv, hnotc0, hnotrt]

theorem rtC0CoreMod_ofModule_le_rtC0WithFfiEnv :
    Env.le (Env.ofModule rtC0CoreMod rtC0CoreEnv) rtC0WithFfiEnv :=
  fun _ _ _ _ _ _ _ h => Or.inl h

theorem ffiMod_ofModule_le_rtC0WithFfiEnv :
    Env.le (Env.ofModule Runtime.Proofs.Ffi.ffiPureMod Runtime.Proofs.Ffi.ffiEnv)
      rtC0WithFfiEnv :=
  fun _ _ _ _ _ _ _ h => Or.inr h

theorem rtC0WithFfi_fn_wp_linkEnv (progEnv : Env) {fn : Fn} (hfn : fn ∈ rtC0WithFfiMod.fns)
    {xs : Tup Val fn.as} {m : Mem 64} {Q : Post fn.rs} {X : XPost}
    (hpre : linkRtWithFfiEnv progEnv fn.name fn.as fn.rs xs m Q X) :
    Func.wp (linkRtWithFfiEnv progEnv) fn.body xs m Q X := by
  have hmemName : fn.name ∈ rtWithFfiFnNames := List.mem_map_of_mem hfn
  have hpreRt : rtC0WithFfiEnv fn.name fn.as fn.rs xs m Q X :=
    (linkRtWithFfiEnv_rt progEnv hmemName).mp hpre
  have hwpRt := rtC0WithFfiMod_fn_sound hfn hpreRt
  obtain ⟨pre, post, hsplit⟩ := List.mem_iff_append.mp hfn
  have hfnOk := rtC0WithFfiMod_moduleOk.fnsOk pre fn post hsplit
  refine wp_env_agree_of_callsOk
    (hfnOk.1 Val (fun _ => Unit) Cont (fun _ => Unit) xs (Tup.units fn.as))
    hfnOk.2.1 (fun g as bs hg => ?_) m hwpRt
  have hg' : (g, as, bs) ∈ pre.map Fn.sig := by
    simpa [rtC0WithFfiMod] using hg
  obtain ⟨gf, hgf, hsig⟩ := List.mem_map.mp hg'
  have hgName : g ∈ rtWithFfiFnNames := by
    have hgf' : gf ∈ rtC0WithFfiMod.fns := hsplit ▸ List.mem_append_left _ hgf
    have hnm : gf.name = g := congrArg Prod.fst hsig
    exact hnm ▸ List.mem_map_of_mem hgf'
  intro xs' m' P E hcall
  exact (linkRtWithFfiEnv_rt progEnv hgName).mpr hcall

theorem linkLcnfWithRtFfi_wp_all {progTfs : List Frontend.C0.TFlatFn} (progEnv : Env)
    (hacyc : (linkLcnfWithRtFfi progTfs false).checkAcyclic = true)
    (hprogWp : ∀ fn ∈ (lcnfProgMod progTfs).fns,
      ∀ xs m Q X, progEnv fn.name fn.as fn.rs xs m Q X →
        Func.wp (linkRtWithFfiEnv progEnv) fn.body xs m Q X) :
    ∀ fn ∈ (linkLcnfWithRtFfi progTfs false).fns,
      ∀ xs m Q X, linkRtWithFfiEnv progEnv fn.name fn.as fn.rs xs m Q X →
        Func.wp (linkRtWithFfiEnv progEnv) fn.body xs m Q X := by
  have hnd := linkLcnfWithRtFfi_nodup_of_checkAcyclic hacyc
  have hdisj := lcnfProgMod_disjoint_rtFfi_of_nodup hnd
  intro fn hfn xs m Q X hpre
  rw [linkLcnfWithRtFfi_fns_eq, List.mem_append] at hfn
  rcases hfn with hrt | hprog
  · exact rtC0WithFfi_fn_wp_linkEnv progEnv hrt hpre
  · exact hprogWp fn hprog xs m Q X ((linkRtWithFfiEnv_prog progEnv (hdisj fn hprog)).mp hpre)

/-- Compositional `ModuleOk` for `linkLcnfWithRtFfi progTfs false` under
`linkRtWithFfiEnv progEnv`. -/
theorem linkLcnfWithRtFfi_moduleOk {progTfs : List Frontend.C0.TFlatFn} (progEnv : Env)
    (hacyc : (linkLcnfWithRtFfi progTfs false).checkAcyclic = true)
    (hprogWp : ∀ fn ∈ (lcnfProgMod progTfs).fns,
      ∀ xs m Q X, progEnv fn.name fn.as fn.rs xs m Q X →
        Func.wp (linkRtWithFfiEnv progEnv) fn.body xs m Q X) :
    ModuleOk (linkRtWithFfiEnv progEnv) (linkLcnfWithRtFfi progTfs false) :=
  Module.moduleOk_of_checkAcyclic hacyc (linkLcnfWithRtFfi_fns_wf progTfs)
    (linkLcnfWithRtFfi_wp_all progEnv hacyc hprogWp)

/-- Compositional `ModuleOk` for a three-tier `c0Mod ++ rtC0WithFfiMod ++ lcnfProgMod progTfs`
module under `linkC0RtWithFfiEnv (c0Mod.fns.map Fn.name) c0Env progEnv`. -/
theorem linkLcnfWithC0RtFfi_moduleOk {c0Mod : Module} {c0Env progEnv : Env}
    {progTfs : List Frontend.C0.TFlatFn}
    (hc0Ok : ModuleOk c0Env c0Mod) (hc0Ext : c0Mod.externs = [])
    (hacyc : (linkLcnfWithC0RtFfi c0Mod.fns progTfs false).checkAcyclic = true)
    (hprogWp : ∀ fn ∈ (lcnfProgMod progTfs).fns,
      ∀ xs m Q X, progEnv fn.name fn.as fn.rs xs m Q X →
        Func.wp (linkC0RtWithFfiEnv (c0Mod.fns.map Fn.name) c0Env progEnv) fn.body xs m Q X) :
    ModuleOk (linkC0RtWithFfiEnv (c0Mod.fns.map Fn.name) c0Env progEnv)
      (linkLcnfWithC0RtFfi c0Mod.fns progTfs false) := by
  have hacycParts := hacyc
  simp only [Module.checkAcyclic, Bool.and_eq_true] at hacycParts
  have hndAll : (linkLcnfWithC0RtFfi c0Mod.fns progTfs false).namesNodup :=
    Module.namesNodup_of_checkNamesNodup hacycParts.1
  have hndFns :
      (c0Mod.fns.map Fn.name ++
        (rtWithFfiFnNames ++ (lcnfProgMod progTfs).fns.map Fn.name)).Nodup := by
    simpa [Module.namesNodup, Module.names, linkLcnfWithC0RtFfi_fns_eq,
      linkLcnfWithC0RtFfi_externs_eq, rtWithFfiFnNames, List.map_append, List.append_assoc]
      using hndAll
  have hc0Disj := List.nodup_append.mp hndFns
  have hrtDisj := List.nodup_append.mp hc0Disj.2.1
  have hwp : ∀ fn ∈ (linkLcnfWithC0RtFfi c0Mod.fns progTfs false).fns,
      ∀ xs m Q X,
        linkC0RtWithFfiEnv (c0Mod.fns.map Fn.name) c0Env progEnv fn.name fn.as fn.rs xs m Q X →
        Func.wp (linkC0RtWithFfiEnv (c0Mod.fns.map Fn.name) c0Env progEnv) fn.body xs m Q X := by
    intro fn hfn xs m Q X hpre
    rw [linkLcnfWithC0RtFfi_fns_eq, List.mem_append, List.mem_append] at hfn
    rcases hfn with (hc0 | hrt) | hprog
    · have hmem : fn.name ∈ c0Mod.fns.map Fn.name := List.mem_map_of_mem hc0
      have hpreC0 := (linkC0RtWithFfiEnv_c0 c0Env progEnv hmem).mp hpre
      obtain ⟨pre, post, hsplit⟩ := List.mem_iff_append.mp hc0
      have hfnOk := hc0Ok.fnsOk pre fn post hsplit
      have hwpC0 := hfnOk.2.2 xs m Q X hpreC0
      refine wp_env_agree_of_callsOk
        (hfnOk.1 Val (fun _ => Unit) Cont (fun _ => Unit) xs (Tup.units fn.as))
        hfnOk.2.1 (fun g as bs hg => ?_) m hwpC0
      rw [hc0Ext] at hg
      simp only [List.map_nil, List.append_nil, List.mem_map] at hg
      obtain ⟨gf, hgf, hsig⟩ := hg
      have hgMem : g ∈ c0Mod.fns.map Fn.name := by
        have hgf' : gf ∈ c0Mod.fns := hsplit ▸ List.mem_append_left _ hgf
        have hnm : gf.name = g := congrArg Prod.fst hsig
        exact hnm ▸ List.mem_map_of_mem hgf'
      intro xs' m' P E hcall
      exact (linkC0RtWithFfiEnv_c0 c0Env progEnv hgMem).mpr hcall
    · have hmem : fn.name ∈ rtWithFfiFnNames := List.mem_map_of_mem hrt
      have hnotC0 : fn.name ∉ c0Mod.fns.map Fn.name := fun hm =>
        hc0Disj.2.2 fn.name hm fn.name (List.mem_append_left _ hmem) rfl
      have hpreRt := (linkC0RtWithFfiEnv_rt c0Env progEnv hnotC0 hmem).mp hpre
      have hwpRt := rtC0WithFfiMod_fn_sound hrt hpreRt
      obtain ⟨pre, post, hsplit⟩ := List.mem_iff_append.mp hrt
      have hfnOk := rtC0WithFfiMod_moduleOk.fnsOk pre fn post hsplit
      refine wp_env_agree_of_callsOk
        (hfnOk.1 Val (fun _ => Unit) Cont (fun _ => Unit) xs (Tup.units fn.as))
        hfnOk.2.1 (fun g as bs hg => ?_) m hwpRt
      have hg' : (g, as, bs) ∈ pre.map Fn.sig := by simpa [rtC0WithFfiMod] using hg
      obtain ⟨gf, hgf, hsig⟩ := List.mem_map.mp hg'
      have hgRt : g ∈ rtWithFfiFnNames := by
        have hnm : gf.name = g := congrArg Prod.fst hsig
        exact hnm ▸ List.mem_map_of_mem (hsplit ▸ List.mem_append_left _ hgf)
      have hgNotC0 : g ∉ c0Mod.fns.map Fn.name := fun hm =>
        hc0Disj.2.2 g hm g (List.mem_append_left _ hgRt) rfl
      intro xs' m' P E hcall
      exact (linkC0RtWithFfiEnv_rt c0Env progEnv hgNotC0 hgRt).mpr hcall
    · have hnotC0 : fn.name ∉ c0Mod.fns.map Fn.name := fun hm =>
        hc0Disj.2.2 fn.name hm fn.name (List.mem_append_right _ (List.mem_map_of_mem hprog)) rfl
      have hnotRt : fn.name ∉ rtWithFfiFnNames := fun hm =>
        hrtDisj.2.2 fn.name hm fn.name (List.mem_map_of_mem hprog) rfl
      exact hprogWp fn hprog xs m Q X
        ((linkC0RtWithFfiEnv_prog c0Env progEnv hnotC0 hnotRt).mp hpre)
  exact Module.moduleOk_of_checkAcyclic hacyc
    (linkLcnfWithC0RtFfi_fns_wf (fun f hf => by
      obtain ⟨pre, post, hsplit⟩ := List.mem_iff_append.mp hf
      exact (hc0Ok.fnsOk pre f post hsplit).1) progTfs)
    hwp

/-- Compose a pre-verified `rtC0CoreMod` `LinkedCert` with a pre-verified `ffiMod`
`LinkedCert`, producing the `95`-function `rtC0WithFfiMod` certificate with zero recompilation. -/
@[expose] noncomputable def linkRtAndFfiCert
    {T : Target} {L : TargetLayout T} {lt : LegalTarget} {hcl : Rega.LabelClean T.toIsa}
    {ffiExt : List (SigEntry × Nat)} {maxB₁ maxB₂ : Nat}
    (rtCert : LinkedCert T L lt hcl rtC0CoreMod [] rtExitSyms 64 maxB₁)
    (ffiCert : LinkedCert T L lt hcl ffiMod ffiExt rtExitSyms 64 maxB₂)
    (hchk : checkLinkList L [] (rtCert.chunks ++ ffiCert.chunks) = true) :
    LinkedCert T L lt hcl rtC0WithFfiMod [] rtExitSyms 64 (Nat.max maxB₁ maxB₂) :=
  rtCert.append ffiCert rfl hchk

/-- Append a compiled user `LinkedCert` onto `rtC0WithFfiCert` (`95` fns). -/
@[expose] noncomputable def linkRtWithFfiCert
    {T : Target} {L : TargetLayout T} {lt : LegalTarget} {hcl : Rega.LabelClean T.toIsa}
    {progTfs : List Frontend.C0.TFlatFn} {ffiExt : List (SigEntry × Nat)} {maxB₁ maxB₂ : Nat}
    (rtFfiCert : LinkedCert T L lt hcl rtC0WithFfiMod [] rtExitSyms 64 maxB₁)
    (progCert : LinkedCert T L lt hcl (lcnfProgMod progTfs) ffiExt rtExitSyms 64 maxB₂)
    (hchk : checkLinkList L [] (rtFfiCert.chunks ++ progCert.chunks) = true) :
    LinkedCert T L lt hcl (linkLcnfWithRtFfi progTfs false) [] rtExitSyms 64
      (Nat.max maxB₁ maxB₂) :=
  rtFfiCert.append progCert rfl hchk

/-- Compose a `LinkedCertScc` (`rtC0WithFfiMod`, `95` fns) with a recursive/acyclic user
`LinkedCertScc` (`lcnfProgMod progTfs`, `.recBudgetSCC` or `.acyc`) for `L6`–`L8` apps. -/
@[expose] noncomputable def linkRtWithFfiSccCert
    {T : Target} {L : TargetLayout T} {lt : LegalTarget} {hcl : Rega.LabelClean T.toIsa}
    {progTfs : List Frontend.C0.TFlatFn} {ext₂ : List (SigEntry × Nat)}
    {maxB₁ maxB₂ : Nat} {extSigs₂ : List SigEntry}
    (rtFfiCert : LinkedCertScc T L lt hcl rtC0WithFfiMod [] rtExitSyms 64 maxB₁ [])
    (progCert : LinkedCertScc T L lt hcl (lcnfProgMod progTfs) ext₂ rtExitSyms 64 maxB₂ extSigs₂)
    (hchk : checkLinkSccList L [] (rtFfiCert.chunks ++ progCert.chunks) = true)
    (hcalls : checkChunksCalls rtExitSyms [] (rtFfiCert.chunks ++ progCert.chunks) = true) :
    LinkedCertScc T L lt hcl (linkLcnfWithRtFfi progTfs false) [] rtExitSyms 64
      (Nat.max maxB₁ maxB₂) [] :=
  rtFfiCert.append progCert rfl hchk hcalls

/-- Three-tier `LinkedCert` composition placing a zero-exit `c0Cert` (lifted FIRST via
`LinkedCert.weakenNoExit` BEFORE `rtFfiCert`) ahead of `rtC0WithFfiMod` (`95` fns) and an acyclic
Lean `progCert`. -/
@[expose] noncomputable def linkC0RtWithFfiCert
    {T : Target} {L : TargetLayout T} {lt : LegalTarget} {hcl : Rega.LabelClean T.toIsa}
    {c0Mod : Module} {progTfs : List Frontend.C0.TFlatFn} {ffiExt : List (SigEntry × Nat)}
    {maxB₀ maxB₁ maxB₂ : Nat}
    (c0Cert : LinkedCert T L lt hcl c0Mod [] [] 0 maxB₀)
    (hweaken : checkWeakenExitsChunks L rtExitSyms c0Cert.chunks = true)
    (hchk0 : checkLinkList L []
      (weakenChunksNoExit L hcl rtExitSyms 64 c0Cert.chunks hweaken) = true)
    (rtFfiCert : LinkedCert T L lt hcl rtC0WithFfiMod [] rtExitSyms 64 maxB₁)
    (progCert : LinkedCert T L lt hcl (lcnfProgMod progTfs) ffiExt rtExitSyms 64 maxB₂)
    (hchk : checkLinkList L []
      ((c0Cert.weakenNoExit rtExitSyms 64 hweaken hchk0).chunks ++
        (rtFfiCert.chunks ++ progCert.chunks)) = true) :
    LinkedCert T L lt hcl (linkLcnfWithC0RtFfi c0Mod.fns progTfs false) [] rtExitSyms 64
      (Nat.max maxB₀ (Nat.max maxB₁ maxB₂)) :=
  let c0Lifted := c0Cert.weakenNoExit rtExitSyms 64 hweaken hchk0
  { chunks := c0Lifted.chunks ++ (rtFfiCert.chunks ++ progCert.chunks)
    linkCheck := hchk
    fns_eq := by
      rw [linkLcnfWithC0RtFfi_fns_eq, List.append_assoc, c0Lifted.fns_eq, rtFfiCert.fns_eq,
        progCert.fns_eq, chunksFns_append, chunksFns_append]
    supportsAll := fun f hf => by
      rw [linkLcnfWithC0RtFfi_fns_eq, List.mem_append, List.mem_append] at hf
      rcases hf with (h1 | h2) | h3
      · exact c0Lifted.supportsAll f h1
      · exact rtFfiCert.supportsAll f h2
      · exact progCert.supportsAll f h3
    maxBound_le := by
      rw [chunksMaxBound_append, chunksMaxBound_append]
      exact Nat.max_le.mpr
        ⟨Nat.le_trans c0Lifted.maxBound_le (Nat.le_max_left _ _),
         Nat.le_trans (Nat.max_le.mpr
           ⟨Nat.le_trans rtFfiCert.maxBound_le (Nat.le_max_left _ _),
            Nat.le_trans progCert.maxBound_le (Nat.le_max_right _ _)⟩)
           (Nat.le_max_right _ _)⟩ }

/-- Three-tier `LinkedCertScc` linking helper placing a zero-exit `c0Cert` (lifted FIRST via
`LinkedCertScc.weakenNoExit` BEFORE `rtC0WithFfiCert`) ahead of `rtC0WithFfiMod` (`95` fns) and a
recursive/acyclic Lean `progCert` with zero recompilation of `c0Mod`, `rtC0CoreMod`, or `ffiMod`. -/
@[expose] noncomputable def linkC0RtWithFfiSccCert
    {T : Target} {L : TargetLayout T} {lt : LegalTarget} {hcl : Rega.LabelClean T.toIsa}
    {c0Mod : Module} {progTfs : List Frontend.C0.TFlatFn} {ext₂ : List (SigEntry × Nat)}
    {maxB₀ maxB₁ maxB₂ : Nat} {extSigs₂ : List SigEntry}
    (c0Cert : LinkedCertScc T L lt hcl c0Mod [] [] 0 maxB₀ [])
    (hweaken : checkWeakenSccChunks L rtExitSyms c0Cert.chunks = true)
    (hchk0 : checkLinkSccList L []
      (weakenSccChunksNoExit L hcl rtExitSyms 64 c0Cert.chunks hweaken) = true)
    (rtFfiCert : LinkedCertScc T L lt hcl rtC0WithFfiMod [] rtExitSyms 64 maxB₁ [])
    (progCert : LinkedCertScc T L lt hcl (lcnfProgMod progTfs) ext₂ rtExitSyms 64 maxB₂ extSigs₂)
    (hchk : checkLinkSccList L []
      ((c0Cert.weakenNoExit rtExitSyms 64 hweaken hchk0).chunks ++
        (rtFfiCert.chunks ++ progCert.chunks)) = true)
    (hcalls : checkChunksCalls rtExitSyms []
      ((c0Cert.weakenNoExit rtExitSyms 64 hweaken hchk0).chunks ++
        (rtFfiCert.chunks ++ progCert.chunks)) = true) :
    LinkedCertScc T L lt hcl (linkLcnfWithC0RtFfi c0Mod.fns progTfs false) [] rtExitSyms 64
      (Nat.max maxB₀ (Nat.max maxB₁ maxB₂)) [] :=
  let c0Lifted := c0Cert.weakenNoExit rtExitSyms 64 hweaken hchk0
  { chunks := c0Lifted.chunks ++ (rtFfiCert.chunks ++ progCert.chunks)
    linkCheck := hchk
    callsCheck := hcalls
    fns_eq := by
      rw [linkLcnfWithC0RtFfi_fns_eq, List.append_assoc, c0Lifted.fns_eq, rtFfiCert.fns_eq,
        progCert.fns_eq, sccChunksFns_append, sccChunksFns_append]
    supportsAll := fun f hf => by
      rw [linkLcnfWithC0RtFfi_fns_eq, List.mem_append, List.mem_append] at hf
      rcases hf with (h1 | h2) | h3
      · exact c0Lifted.supportsAll f h1
      · exact rtFfiCert.supportsAll f h2
      · exact progCert.supportsAll f h3
    maxBound_le := by
      rw [sccChunksMaxBound_append, sccChunksMaxBound_append]
      exact Nat.max_le.mpr
        ⟨Nat.le_trans c0Lifted.maxBound_le (Nat.le_max_left _ _),
         Nat.le_trans (Nat.max_le.mpr
           ⟨Nat.le_trans rtFfiCert.maxBound_le (Nat.le_max_left _ _),
            Nat.le_trans progCert.maxBound_le (Nat.le_max_right _ _)⟩)
           (Nat.le_max_right _ _)⟩ }

/-- Source-signature `T.Defined` + `T.FnSpec` for any user function `f ∈ (lcnfProgMod progTfs).fns`
on a linked `linkLcnfWithRtFfi progTfs false` certificate. -/
theorem linkRtWithFfiCert_fnSpec
    {T : Target} [PostPairOk T] {L : TargetLayout T} {lt : LegalTarget}
    {hcl : Rega.LabelClean T.toIsa}
    {progTfs : List Frontend.C0.TFlatFn} {maxB : Nat}
    (cert : LinkedCert T L lt hcl (linkLcnfWithRtFfi progTfs false) [] rtExitSyms 64 maxB)
    (progEnv : Env)
    (hacyc : (linkLcnfWithRtFfi progTfs false).checkAcyclic = true)
    (hleg : LegalSigAll lt (linkLcnfWithRtFfi progTfs false).fns)
    (hprogWp : ∀ fn ∈ (lcnfProgMod progTfs).fns,
      ∀ xs m Q X, progEnv fn.name fn.as fn.rs xs m Q X →
        Func.wp (linkRtWithFfiEnv progEnv) fn.body xs m Q X)
    {f : Fn} (hf : f ∈ (lcnfProgMod progTfs).fns)
    (hnoex : ∀ (args : Tup Val f.as) (m : Mem 64) (Q : Post f.rs) (X X' : XPost),
      progEnv f.name f.as f.rs args m Q X → progEnv f.name f.as f.rs args m Q X') :
    T.Defined cert.host f.name ∧
      T.FnSpec cert.host f.name (progEnv f.name f.as f.rs) (cert.bound f.name) 64 := by
  have hnd := linkLcnfWithRtFfi_nodup_of_checkAcyclic hacyc
  have hnot := lcnfProgMod_disjoint_rtFfi_of_nodup hnd f hf
  have hfLink : f ∈ (linkLcnfWithRtFfi progTfs false).fns := by
    rw [linkLcnfWithRtFfi_fns_eq]
    exact List.mem_append_right _ hf
  have hres := cert.fnSpec_host_of_legalSigAll (linkRtWithFfiEnv progEnv) hacyc
    (linkLcnfWithRtFfi_fns_wf progTfs) hleg (linkLcnfWithRtFfi_wp_all progEnv hacyc hprogWp)
    hfLink (fun args m Q X X' h =>
      (linkRtWithFfiEnv_prog progEnv hnot).mpr
        (hnoex args m Q X X' ((linkRtWithFfiEnv_prog progEnv hnot).mp h)))
  refine ⟨hres.1, Target.FnSpec.of_spec T hres.2 fun args m Q X h => ?_⟩
  exact (linkRtWithFfiEnv_prog progEnv hnot).mpr h

/-- Source-signature `T.Defined` + `T.FnSpec` for a user function on a three-tier
`linkLcnfWithC0RtFfi c0Mod.fns progTfs false` certificate. -/
theorem linkC0RtWithFfiCert_fnSpec
    {T : Target} [PostPairOk T] {L : TargetLayout T} {lt : LegalTarget}
    {hcl : Rega.LabelClean T.toIsa}
    {c0Mod : Module} {c0Env progEnv : Env}
    {progTfs : List Frontend.C0.TFlatFn} {maxB : Nat}
    (cert : LinkedCert T L lt hcl (linkLcnfWithC0RtFfi c0Mod.fns progTfs false)
      [] rtExitSyms 64 maxB)
    (hc0Ok : ModuleOk c0Env c0Mod) (hc0Ext : c0Mod.externs = [])
    (hacyc : (linkLcnfWithC0RtFfi c0Mod.fns progTfs false).checkAcyclic = true)
    (hleg : LegalSigAll lt (linkLcnfWithC0RtFfi c0Mod.fns progTfs false).fns)
    (hprogWp : ∀ fn ∈ (lcnfProgMod progTfs).fns,
      ∀ xs m Q X, progEnv fn.name fn.as fn.rs xs m Q X →
        Func.wp (linkC0RtWithFfiEnv (c0Mod.fns.map Fn.name) c0Env progEnv) fn.body xs m Q X)
    {f : Fn} (hf : f ∈ (lcnfProgMod progTfs).fns)
    (hnoex : ∀ (args : Tup Val f.as) (m : Mem 64) (Q : Post f.rs) (X X' : XPost),
      progEnv f.name f.as f.rs args m Q X → progEnv f.name f.as f.rs args m Q X') :
    T.Defined cert.host f.name ∧
      T.FnSpec cert.host f.name (progEnv f.name f.as f.rs) (cert.bound f.name) 64 := by
  have hacycP := hacyc
  simp only [Module.checkAcyclic, Bool.and_eq_true] at hacycP
  have hndAll : (linkLcnfWithC0RtFfi c0Mod.fns progTfs false).namesNodup :=
    Module.namesNodup_of_checkNamesNodup hacycP.1
  have hndFns :
      (c0Mod.fns.map Fn.name ++
        (rtWithFfiFnNames ++ (lcnfProgMod progTfs).fns.map Fn.name)).Nodup := by
    simpa [Module.namesNodup, Module.names, linkLcnfWithC0RtFfi_fns_eq,
      linkLcnfWithC0RtFfi_externs_eq, rtWithFfiFnNames, List.map_append, List.append_assoc]
      using hndAll
  have hc0Disj := List.nodup_append.mp hndFns
  have hrtDisj := List.nodup_append.mp hc0Disj.2.1
  have hnotC0 : f.name ∉ c0Mod.fns.map Fn.name := fun hm =>
    hc0Disj.2.2 f.name hm f.name (List.mem_append_right _ (List.mem_map_of_mem hf)) rfl
  have hnotRt : f.name ∉ rtWithFfiFnNames := fun hm =>
    hrtDisj.2.2 f.name hm f.name (List.mem_map_of_mem hf) rfl
  have hfLink : f ∈ (linkLcnfWithC0RtFfi c0Mod.fns progTfs false).fns := by
    rw [linkLcnfWithC0RtFfi_fns_eq]
    exact List.mem_append_right _ hf
  have hc0Wf : ∀ g ∈ c0Mod.fns, g.Wf := fun g hg => by
    obtain ⟨pre, post, hsplit⟩ := List.mem_iff_append.mp hg
    exact (hc0Ok.fnsOk pre g post hsplit).1
  have hmodOk := linkLcnfWithC0RtFfi_moduleOk hc0Ok hc0Ext hacyc hprogWp
  have hwpAll : ∀ g ∈ (linkLcnfWithC0RtFfi c0Mod.fns progTfs false).fns,
      ∀ xs m Q X, linkC0RtWithFfiEnv (c0Mod.fns.map Fn.name) c0Env progEnv
          g.name g.as g.rs xs m Q X →
        Func.wp (linkC0RtWithFfiEnv (c0Mod.fns.map Fn.name) c0Env progEnv) g.body xs m Q X := by
    intro g hg xs m Q X hpre
    obtain ⟨pre, post, hsplit⟩ := List.mem_iff_append.mp hg
    exact (hmodOk.fnsOk pre g post hsplit).2.2 xs m Q X hpre
  have hres := cert.fnSpec_host_of_legalSigAll
    (linkC0RtWithFfiEnv (c0Mod.fns.map Fn.name) c0Env progEnv) hacyc
    (linkLcnfWithC0RtFfi_fns_wf hc0Wf progTfs) hleg hwpAll hfLink
    (fun args m Q X X' h =>
      (linkC0RtWithFfiEnv_prog c0Env progEnv hnotC0 hnotRt).mpr
        (hnoex args m Q X X' ((linkC0RtWithFfiEnv_prog c0Env progEnv hnotC0 hnotRt).mp h)))
  refine ⟨hres.1, Target.FnSpec.of_spec T hres.2 fun args m Q X h => ?_⟩
  exact (linkC0RtWithFfiEnv_prog c0Env progEnv hnotC0 hnotRt).mpr h

/-- Arbitrary-host `T.Defined` + `T.FnSpec` helper for a `LinkedCertScc` composed from
`rtC0WithFfiMod` (`95` fns) and user/C0 chunks (`c0Chunks ++ rtFfiChunks ++ progChunks`), projecting
any user spec `spec ≤ cert.sem` cleanly via `LinkedCertScc.fnSpec_host_src_of_le`. -/
theorem linkFfiSccCert_fnSpec_src_of_le
    {T : Target} [PostPairOk T] {L : TargetLayout T} {lt : LegalTarget}
    {hcl : Rega.LabelClean T.toIsa} {mod : Module} {exits : List Sym} {nX maxB : Nat}
    (cert : LinkedCertScc T L lt hcl mod [] exits nX maxB [])
    (hwf : ∀ f ∈ mod.fns, f.Wf) {f : Fn} (hf : f ∈ mod.fns)
    (spec : Spec f.as f.rs) (has : lt.legalSig f.as = f.as) (hrs : lt.legalSig f.rs = f.rs)
    (hnoex : ∀ args m Q X X', spec args m Q X → spec args m Q X')
    (hle : ∀ args m Q X, spec args m Q X →
      cert.sem (fun _ _ _ _ _ _ _ => False) f.name f.as f.rs args m Q X) :
    T.Defined cert.host f.name ∧ T.FnSpec cert.host f.name spec (cert.bound f.name) nX :=
  cert.fnSpec_host_src_of_le hwf hf spec has hrs hnoex hle

end LeanQbe.T.LeanLCNF
