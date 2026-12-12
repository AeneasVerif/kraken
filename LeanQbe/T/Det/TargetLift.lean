/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Det.FlatInterpDet
public import LeanQbe.T.MainCertProof
public import LeanQbe.T.MainCertSeg
public import LeanQbe.T.MainCertScc
import LeanQbe.T.AbiLemmas
import LeanQbe.T.FlatDirectLemmas
import LeanQbe.T.LinkLfp
import LeanQbe.T.MainLemmas

/-!
# Target-Level Lifting of Operational Determinism (x86-64 and AArch64)

Lifts `Module.det` and `runEnv` to both x86-64 and AArch64 machine code with zero assembly proofs
and zero edits to existing certificates:
- `runEnv_le_semScc`: `runEnv M ≤ Env.semScc M Γext` for any `namesNodup`, `Wf`, `opsDet` module.
- `runEnv_le_semChunks_acyc`: `runEnv mod ≤ semChunks [] ⊥ cs` for any list of `Chunk.acyc` chunks.
- `Target.FnSpec.det_eventually`: generic `Eventually` extraction for deterministic `F(args, m)`.
- `LinkedCert.fnSpec_orRun` / `LinkedCert.det_eventually`: arbitrary-`Host` machine determinism
  for `LinkedCert` (and `*_inlinePlan` for `mod.inlinePlan plan`, e.g. 421-fn Kissat).
- `LinkedCertScc.fnSpec_runEnv` / `LinkedCertScc.det_eventually`: `fnSpec_host_src_of_le`
  machine determinism for acyclic `LinkedCertScc` certificates (e.g. Wasm guests).
- `compile_sound_det`: direct `compile_sound` determinism lift.
-/

set_option autoImplicit false

@[expose] public section

namespace LeanQbe.T

open Std.ExtHashMap
open LeanQbe.T.LinkScc

/-! ## `runEnv` Embedding into `Env.semScc` and `semChunks` -/

private theorem mem_fns_of_mem_sigs {M : Module} (hext : M.externs = [])
    {f : Sym} {as bs : List Ty} (hsig : (f, as, bs) ∈ M.sigs) :
    ∃ fn ∈ M.fns, fn.sig = (f, as, bs) := by
  simp only [Module.sigs, hext, List.map_nil, List.append_nil, List.mem_map] at hsig
  exact hsig

/-- Fuel-bounded `runEnvLt M bound` embeds into `Env.semScc M Γext` for any `namesNodup`, `Wf`,
`opsDet` module (even cyclic). -/
theorem runEnvLt_le_semScc {M : Module} (_hnd : M.namesNodup)
    (hwf : ∀ fn ∈ M.fns, fn.Wf) (hdet : M.opsDet = true) (Γext : Env) :
    ∀ bound : Nat, Env.le (runEnvLt M bound) (Env.semScc M Γext) := by
  intro bound
  induction bound using nat_strong_induction with
  | h bound ih =>
    intro f as bs xs m Q X ⟨fnBody, fuel, res, hlt, hlook, hrun, hne, hok⟩
    obtain ⟨fn, hfn, rfl, ha, hr, hbody⟩ := lookupFn_some hlook
    subst ha; subst hr; subst hbody
    have hΓ : ∀ g cs ds ys m' P E,
        runEnvLt M fuel g cs ds ys m' P E →
        Env.sccStep M (Env.semScc M Γext) Γext g cs ds ys m' P E := by
      intro g cs ds ys m' P E hlt'
      rcases hlt' with ⟨gBody, fg, rg, hfg, hglook, hgrun, hgne, hgok⟩
      obtain ⟨gn, hgn, rfl, ha', hr', _⟩ := lookupFn_some hglook
      subst ha'; subst hr'
      exact Or.inl ⟨List.mem_map_of_mem hgn,
        ih fuel hlt gn.name gn.as gn.rs ys m' P E
          ⟨gBody, fg, rg, hfg, hglook, hgrun, hgne, hgok⟩⟩
    have hwp_renorm : Func.wp (Env.sccStep M (Env.semScc M Γext) Γext)
        (Func.renorm fn.body) xs m Q X :=
      interpFlat_complete_bound fuel hΓ Q X [] [] (pushTup xs []) (reifyFunc fn.body) m res
        (Module.opsDet_mem hdet hfn) .nil hrun hne hok
    rw [Func.renorm_eq_self (hwf fn hfn)] at hwp_renorm
    exact Env.lfp_pre (sccOp_mono M Γext) fn.name fn.as fn.rs xs m Q X
      ⟨List.mem_map_of_mem hfn, fn, hfn, rfl, rfl, rfl, hwp_renorm⟩

/-- `runEnv M` embeds into `Env.semScc M Γext` for any `namesNodup`, `Wf`, `opsDet` module. -/
theorem runEnv_le_semScc {M : Module} (hnd : M.namesNodup)
    (hwf : ∀ fn ∈ M.fns, fn.Wf) (hdet : M.opsDet = true) (Γext : Env) :
    Env.le (runEnv M) (Env.semScc M Γext) := by
  intro f as bs xs m Q X ⟨fnBody, fuel, res, hlook, hrun, hne, hok⟩
  exact runEnvLt_le_semScc hnd hwf hdet Γext (fuel + 1) f as bs xs m Q X
    ⟨fnBody, fuel, res, Nat.lt_succ_self fuel, hlook, hrun, hne, hok⟩

mutual
private theorem expr_callsOk_mono {allowed allowed' : List SigEntry} {exits : List Sym}
    (hsub : ∀ x ∈ allowed, x ∈ allowed') {rs : List Ty} :
    (e : Expr (fun _ => Unit) (fun _ => Unit) rs) →
    e.callsOk allowed exits → e.callsOk allowed' exits
  | .let_ _ k, h => expr_callsOk_mono hsub (k (Tup.units _)) h
  | .roAddr _ k, h => expr_callsOk_mono hsub (k ()) h
  | .fnAddr _ k, h => expr_callsOk_mono hsub (k ()) h
  | .load _ _ k, h => expr_callsOk_mono hsub (k ()) h
  | .store _ _ k, h => expr_callsOk_mono hsub k h
  | .call _ (bs := bs) _ k _, h => ⟨hsub _ h.1, expr_callsOk_mono hsub (k (Tup.units bs)) h.2⟩
  | .callTable _ (bs := bs) _ _ k, h =>
      ⟨fun f hf => hsub _ (h.1 f hf), expr_callsOk_mono hsub (k (Tup.units bs)) h.2⟩
  | .callInd _ (bs := bs) _ k, h => expr_callsOk_mono hsub (k (Tup.units bs)) h
  | .stackalloc _ _ (ts := ts) body k, h =>
      ⟨expr_callsOk_mono hsub (body () ()) h.1, expr_callsOk_mono hsub (k (Tup.units ts)) h.2⟩
  | .jnz _ t e, h => ⟨expr_callsOk_mono hsub t h.1, expr_callsOk_mono hsub e h.2⟩
  | .jump _ _, _ | .ret _, _ | .hlt, _ => trivial
  | .exit _ _, h => h
  | .group (sig := sig) bodies k, h =>
      ⟨blocks_callsOk_mono hsub (bodies (Tup.units sig)) h.1,
       expr_callsOk_mono hsub (k (Tup.units sig)) h.2⟩

private theorem blocks_callsOk_mono {allowed allowed' : List SigEntry} {exits : List Sym}
    {rs : List Ty} (hsub : ∀ x ∈ allowed, x ∈ allowed') :
    {sig : List (List Ty)} → (bs : Blocks (fun _ => Unit) (fun _ => Unit) rs sig) →
    bs.callsOk allowed exits → bs.callsOk allowed' exits
  | _, .nil, _ => trivial
  | _, .cons b bs', h =>
      ⟨expr_callsOk_mono hsub (b (Tup.units _)) h.1, blocks_callsOk_mono hsub bs' h.2⟩
end

private theorem runEnvLt_chunk_step {T : Target} {lt : LegalTarget} {exits : List Sym} {nX : Nat}
    {mod : Module} (hnd : mod.namesNodup) (hwf : ∀ f ∈ mod.fns, f.Wf) (hdet : mod.opsDet = true)
    (cc : CompiledChunk T lt exits nX) (seenFns : List Fn) (extSigs : List SigEntry) (Γ₀ : Env)
    (hperm : ∀ s, s ∈ extSigs ↔ s ∈ seenFns.map Fn.sig)
    (hseen_mem : ∀ f ∈ seenFns, f ∈ mod.fns)
    (hcc_mem : ∀ f ∈ cc.fs, f ∈ mod.fns)
    (hdisj : ∀ f ∈ cc.fs, f.name ∉ seenFns.map Fn.name)
    (hcalls : (Chunk.acyc cc).callsOk extSigs = true)
    (hΓ₀ : ∀ fn ∈ seenFns, ∀ xs m Q X,
      runEnv mod fn.name fn.as fn.rs xs m Q X → Γ₀ fn.name fn.as fn.rs xs m Q X) :
    ∀ bound : Nat, ∀ fn ∈ seenFns ++ cc.fs, ∀ xs m Q X,
      runEnvLt mod bound fn.name fn.as fn.rs xs m Q X →
      (Chunk.acyc cc).sem extSigs Γ₀ fn.name fn.as fn.rs xs m Q X := by
  let M_c : Module := { fns := cc.fs, externs := externsOfSigs extSigs, exits := exits }
  have hcheck : M_c.checkAcyclic = true := hcalls
  simp only [Module.checkAcyclic, Bool.and_eq_true] at hcheck
  intro bound
  induction bound using nat_strong_induction with
  | h bound ih =>
    intro fn hfn xs m Q X ⟨fnBody, fuel, res, hlt, hlook, hrun, hne, hok⟩
    rcases List.mem_append.mp hfn with hseen | hcc
    · have hnot : fn.name ∉ (Chunk.acyc cc).fns.map Fn.name := fun hm => by
        obtain ⟨g, hg, hgn⟩ := List.mem_map.mp hm
        exact hdisj g hg (hgn ▸ List.mem_map_of_mem hseen)
      have hmem_ext : fn.sig ∈ extSigs := (hperm fn.sig).mpr (List.mem_map_of_mem hseen)
      refine (Chunk.acyc cc).sem_intro_ext hmem_ext ?_
      exact hΓ₀ fn hseen xs m Q X ⟨fnBody, fuel, res, hlook, hrun, hne, hok⟩
    · have hfn_mod := hcc_mem fn hcc
      have hlook_fn := lookupFn_of_mem hnd hfn_mod
      rw [hlook_fn] at hlook
      cases hlook
      let allowed := cc.fs.map Fn.sig ++ extSigs
      let Γ_big : Env := fun g cs ds ys m' P E =>
        if (g, cs, ds) ∈ allowed then
          (Chunk.acyc cc).sem extSigs Γ₀ g cs ds ys m' P E
        else True
      have hΓ_big : ∀ g cs ds ys m' P E,
          runEnvLt mod fuel g cs ds ys m' P E → Γ_big g cs ds ys m' P E := by
        intro g cs ds ys m' P E hlt'
        dsimp only [Γ_big]
        split
        · next hmem_al =>
          rcases hlt' with ⟨gBody, fg, rg, hfg, hglook, hgrun, hgne, hgok⟩
          obtain ⟨gn, hgn, rfl, ha', hr', _⟩ := lookupFn_some hglook
          subst ha'; subst hr'
          rcases List.mem_append.mp hmem_al with hcc_s | hext_s
          · obtain ⟨gn', hgn', heq⟩ := List.mem_map.mp hcc_s
            have hgn_eq : gn' = gn := fn_eq_of_mem_fns (List.nodup_append.mp hnd).1
              (hcc_mem gn' hgn') hgn (congrArg Prod.fst heq)
            exact ih fuel hlt gn (List.mem_append_right _ (hgn_eq ▸ hgn')) ys m' P E
              ⟨gBody, fg, rg, hfg, hglook, hgrun, hgne, hgok⟩
          · obtain ⟨gn', hgn', heq⟩ := List.mem_map.mp ((hperm _).mp hext_s)
            have hgn_eq : gn' = gn := fn_eq_of_mem_fns (List.nodup_append.mp hnd).1
              (hseen_mem gn' hgn') hgn (congrArg Prod.fst heq)
            exact ih fuel hlt gn (List.mem_append_left _ (hgn_eq ▸ hgn')) ys m' P E
              ⟨gBody, fg, rg, hfg, hglook, hgrun, hgne, hgok⟩
        · trivial
      have hwp_big : Func.wp Γ_big (Func.renorm fn.body) xs m Q X :=
        interpFlat_complete_bound fuel hΓ_big Q X [] [] (pushTup xs []) (reifyFunc fn.body) m res
          (Module.opsDet_mem hdet hfn_mod) .nil hrun hne hok
      rw [Func.renorm_eq_self (hwf fn hfn_mod)] at hwp_big
      obtain ⟨pre, post, hsplit⟩ := List.mem_iff_append.mp hcc
      have hcalls_fn : fn.callsOk ((pre.map Fn.sig) ++ M_c.externs.map Extern.sig) exits :=
        Module.checkFnsCallsOk_ok exits (M_c.externs.map Extern.sig) [] cc.fs pre fn post
          (by simpa [M_c] using hcheck.2) hsplit
      have hcalls_al : fn.callsOk allowed exits := by
        refine expr_callsOk_mono (fun x hx => ?_) _ hcalls_fn
        rcases List.mem_append.mp hx with hp | he
        · refine List.mem_append_left _ (List.mem_map.mpr ?_)
          obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hp
          exact ⟨g, hsplit ▸ List.mem_append_left _ hg, rfl⟩
        · simp only [M_c, externsOfSigs_map_sig] at he
          exact List.mem_append_right _ he
      have hwp_step : Func.wp (Env.sccStep M_c (Env.semScc M_c Γ₀) Γ₀) fn.body xs m Q X := by
        refine wp_env_agree_of_callsOk
          ((hwf fn hfn_mod) Val (fun _ => Unit) Cont (fun _ => Unit) xs (Tup.units fn.as))
          hcalls_al (fun g cs ds hmem ys m' P E hg => ?_) m hwp_big
        dsimp only [Γ_big] at hg
        split at hg
        · dsimp only [Chunk.sem] at hg
          exact hg
        · next hnot => exact absurd hmem hnot
      dsimp only [Chunk.sem]
      exact Or.inl ⟨List.mem_map_of_mem hcc,
        Env.lfp_pre (sccOp_mono M_c Γ₀) fn.name fn.as fn.rs xs m Q X
          ⟨List.mem_map_of_mem hcc, fn, hcc, rfl, rfl, rfl, hwp_step⟩⟩

private theorem runEnv_le_semChunks_aux {T : Target} {lt : LegalTarget} {exits : List Sym}
    {nX : Nat} {mod : Module} (hnd : mod.namesNodup) (hwf : ∀ f ∈ mod.fns, f.Wf)
    (hdet : mod.opsDet = true) :
    ∀ (cs : List (Chunk T lt exits nX)) (seenFns : List Fn) (extSigs : List SigEntry) (Γ₀ : Env),
      (∀ s, s ∈ extSigs ↔ s ∈ seenFns.map Fn.sig) →
      mod.fns = seenFns ++ sccChunksFns cs →
      (∀ c ∈ cs, ∃ cc, c = Chunk.acyc cc) →
      checkChunksCalls exits extSigs cs = true →
      (∀ fn ∈ seenFns, ∀ xs m Q X,
        runEnv mod fn.name fn.as fn.rs xs m Q X → Γ₀ fn.name fn.as fn.rs xs m Q X) →
      ∀ fn ∈ mod.fns, ∀ xs m Q X,
        runEnv mod fn.name fn.as fn.rs xs m Q X →
        semChunks extSigs Γ₀ cs fn.name fn.as fn.rs xs m Q X
  | [], seenFns, _, Γ₀, _, hmod, _, _, hΓ₀, fn, hfn, xs, m, Q, X, hrun => by
    simp only [sccChunksFns, List.append_nil] at hmod
    rw [hmod] at hfn
    exact hΓ₀ fn hfn xs m Q X hrun
  | c :: cs', seenFns, extSigs, Γ₀, hperm, hmod, hacyc, hcalls, hΓ₀, fn, hfn,
      xs, m, Q, X, hrun => by
    obtain ⟨cc, rfl⟩ := hacyc c List.mem_cons_self
    dsimp only [checkChunksCalls] at hcalls
    simp only [Bool.and_eq_true] at hcalls
    have hnd_fns : (mod.fns.map Fn.name).Nodup := (List.nodup_append.mp hnd).1
    have hseen_mem : ∀ g ∈ seenFns, g ∈ mod.fns := fun g hg =>
      hmod ▸ List.mem_append_left _ hg
    have hcc_mem : ∀ g ∈ cc.fs, g ∈ mod.fns := fun g hg =>
      hmod ▸ List.mem_append_right _ (List.mem_append_left _ hg)
    have hdisj : ∀ g ∈ cc.fs, g.name ∉ seenFns.map Fn.name := fun g hg hm => by
      have hnd_sa : ((seenFns ++ cc.fs).map Fn.name).Nodup := by
        rw [hmod, sccChunksFns, ← List.append_assoc, List.map_append] at hnd_fns
        exact (List.nodup_append.mp hnd_fns).1
      rw [List.map_append] at hnd_sa
      exact (List.nodup_append.mp hnd_sa).2.2 g.name hm g.name (List.mem_map_of_mem hg) rfl
    have hstep : ∀ g ∈ seenFns ++ cc.fs, ∀ ys m' Q' X',
        runEnv mod g.name g.as g.rs ys m' Q' X' →
        (Chunk.acyc cc).sem extSigs Γ₀ g.name g.as g.rs ys m' Q' X' := by
      intro g hg ys m' Q' X' ⟨gBody, fuel, res, glook, grun, gne, gok⟩
      exact runEnvLt_chunk_step hnd hwf hdet cc seenFns extSigs Γ₀ hperm hseen_mem hcc_mem hdisj
        hcalls.1 hΓ₀ (fuel + 1) g hg ys m' Q' X'
        ⟨gBody, fuel, res, Nat.lt_succ_self fuel, glook, grun, gne, gok⟩
    have hperm' : ∀ s, s ∈ (Chunk.acyc cc).fns.map Fn.sig ++ extSigs ↔
        s ∈ (seenFns ++ cc.fs).map Fn.sig := fun s => by
      simp only [Chunk.fns, List.map_append, List.mem_append, hperm s, or_comm]
    have hmod' : mod.fns = (seenFns ++ cc.fs) ++ sccChunksFns cs' := by
      rw [hmod, sccChunksFns, List.append_assoc]; rfl
    exact runEnv_le_semChunks_aux hnd hwf hdet cs' (seenFns ++ cc.fs)
      ((Chunk.acyc cc).fns.map Fn.sig ++ extSigs) ((Chunk.acyc cc).sem extSigs Γ₀)
      hperm' hmod' (fun d hd => hacyc d (List.mem_cons_of_mem _ hd)) hcalls.2 hstep
      fn hfn xs m Q X hrun

/-- `runEnv mod` embeds into `semChunks [] ⊥ cs` for any `LinkedCertScc` composed solely of
`Chunk.acyc` chunks over a `namesNodup`, `Wf`, `opsDet` module. -/
theorem runEnv_le_semChunks_acyc {T : Target} {lt : LegalTarget} {exits : List Sym} {nX : Nat}
    {mod : Module} (hnd : mod.namesNodup) (hwf : ∀ f ∈ mod.fns, f.Wf)
    (hdet : mod.opsDet = true)
    (cs : List (Chunk T lt exits nX)) (hfns : mod.fns = sccChunksFns cs)
    (hacyc : ∀ c ∈ cs, ∃ cc, c = Chunk.acyc cc)
    (hcalls : checkChunksCalls exits [] cs = true) :
    Env.le (runEnv mod) (semChunks [] (fun _ _ _ _ _ _ _ => False) cs) := by
  intro f as bs xs m Q X hrun
  rcases hrun with ⟨fnBody, fuel, res, hlook, hrun, hne, hok⟩
  obtain ⟨fn, hfn, rfl, ha, hr, _⟩ := lookupFn_some hlook
  subst ha; subst hr
  exact runEnv_le_semChunks_aux hnd hwf hdet cs [] [] (fun _ _ _ _ _ _ _ => False)
    (fun _ => Iff.rfl) hfns hacyc hcalls (fun _ h => nomatch h) fn hfn xs m Q X
    ⟨fnBody, fuel, res, hlook, hrun, hne, hok⟩

/-! ## Generic `Target.FnSpec` Deterministic `Eventually` Lifting -/

/-- Lift a deterministic `FnSpec` to an `Eventually` theorem pinned to explicit function `F`. -/
theorem Target.FnSpec.det_eventually {T : Target} {h : T.mach.Host} {fn : Fn}
    {spec : Spec fn.as fn.rs} {n nX : Nat}
    (hfspec : T.FnSpec h fn.name spec n nX)
    (F : Tup Val fn.as → Mem 64 → Tup Val fn.rs × Mem 64)
    {spec₀ : Spec fn.as fn.rs}
    (hspec_det : ∀ args m Q,
      spec₀ args m Q (fun _ _ _ _ => False) →
      spec args m (fun r m' => Q r m' ∧ r = (F args m).1 ∧ m' = (F args m).2)
        (fun _ _ _ _ => False)) :
    ∀ (args : Tup Val fn.as) (m : Mem 64) (Q : Post fn.rs),
      spec₀ args m Q (fun _ _ _ _ => False) →
      ∀ (s : T.mach.MData) (ra : T.mach.Addr) (R : Mem 64 → Prop),
        T.ArgsIn args s → T.frameSpec.raReg s ra →
        T.frameSpec.spEntry (T.mach.getGpr s T.frame.sp) →
        (T.mach.mem s =⋆ Eq m ⋆ T.Entry (T.mach.getGpr s T.frame.sp) ra n ⋆ R) →
        Eventually (T.mach.step h)
          (fun st =>
            T.mach.pc st = ra ∧
            Q (F args m).1 (F args m).2 ∧
            T.RetsIn (F args m).1 (T.mach.data st) ∧
            T.Restored s (T.mach.data st) ∧
            (T.mach.mem (T.mach.data st) =⋆
              Eq (F args m).2 ⋆ T.Exit (T.mach.getGpr s T.frame.sp) n ⋆ R))
          (T.mach.mkState s (T.mach.labelAddr h fn.name)) := by
  intro args m Q h0 s ra R ha hra hsp hmem
  refine eventually_weaken _ _ _ _ ?_
    (hfspec args m _ _ (hspec_det args m Q h0) s ra R ha hra hsp hmem)
  intro st hst
  rcases hst with ⟨hpc, rets, m', ⟨hQ, hr, hm'⟩, hrets, hrest, hmem'⟩ | ⟨_, _, _, _, hfalse, _⟩
  · subst hr; subst hm'
    exact ⟨hpc, hQ, hrets, hrest, hmem'⟩
  · exact False.elim hfalse

/-! ## `LinkedCert` Machine-Level Determinism Lifts (x86-64 and AArch64) -/

/-- Arbitrary-`Host` `Defined` + `FnSpec` for `(Γ.orRun mod)` on a `LinkedCert`. -/
theorem LinkedCert.fnSpec_orRun {T : Target} [PostPairOk T] {L : TargetLayout T}
    {lt : LegalTarget} {hcl : Rega.LabelClean T.toIsa} {mod : Module}
    {nX maxBound : Nat} (cert : LinkedCert T L lt hcl mod [] [] nX maxBound)
    (h : T.mach.Host) (Γ : Env) (k₀ : Nat)
    (hc : cert.code.IsInfixAt (T.mach.prog h) k₀) (hu : T.LabelsUnique h)
    (hM : ModuleOk Γ mod) (hex : mod.exits = []) (hdet : mod.opsDet = true)
    (hleg : LegalSigAll lt mod.fns) {f : Fn} (hf : f ∈ mod.fns)
    (hnoex : ∀ args m Q X X',
      Γ f.name f.as f.rs args m Q X → Γ f.name f.as f.rs args m Q X') :
    T.Defined h f.name ∧
      T.FnSpec h f.name ((Γ.orRun mod) f.name f.as f.rs) (cert.bound f.name) nX := by
  have ⟨hacyc, hwf, hwp⟩ := moduleOk_parts (hM.orRun hdet)
  exact cert.fnSpec_noExit_of_legalSigAll h (Γ.orRun mod) k₀ hc hu
    hacyc hwf hleg hwp hf (orRun_noExit hM hex hf hnoex)

/-- End-to-end arbitrary-`Host` machine-level operational determinism for any `LinkedCert`
over an `opsDet` module (`∃ F` outside `∀ h k₀ hc hu args m Q s ra R`, `0` assembly proofs). -/
theorem LinkedCert.det_eventually {T : Target} [PostPairOk T] {L : TargetLayout T}
    {lt : LegalTarget} {hcl : Rega.LabelClean T.toIsa} {mod : Module}
    {nX maxBound : Nat} (cert : LinkedCert T L lt hcl mod [] [] nX maxBound)
    {Γ : Env} (hM : ModuleOk Γ mod) (hext : mod.externs = []) (hex : mod.exits = [])
    (hdet : mod.opsDet = true) (hleg : LegalSigAll lt mod.fns) {f : Fn} (hf : f ∈ mod.fns)
    (hnoex : ∀ args m Q X X',
      Γ f.name f.as f.rs args m Q X → Γ f.name f.as f.rs args m Q X') :
    ∃ F : Tup Val f.as → Mem 64 → Tup Val f.rs × Mem 64,
      ∀ (h : T.mach.Host) (k₀ : Nat),
        cert.code.IsInfixAt (T.mach.prog h) k₀ → T.LabelsUnique h →
        ∀ (args : Tup Val f.as) (m : Mem 64) (Q : Post f.rs),
          Γ f.name f.as f.rs args m Q (fun _ _ _ _ => False) →
          ∀ (s : T.mach.MData) (ra : T.mach.Addr) (R : Mem 64 → Prop),
            T.ArgsIn args s → T.frameSpec.raReg s ra →
            T.frameSpec.spEntry (T.mach.getGpr s T.frame.sp) →
            (T.mach.mem s =⋆ Eq m ⋆ T.Entry (T.mach.getGpr s T.frame.sp) ra
              (cert.bound f.name) ⋆ R) →
            Eventually (T.mach.step h)
              (fun st =>
                T.mach.pc st = ra ∧
                Q (F args m).1 (F args m).2 ∧
                T.RetsIn (F args m).1 (T.mach.data st) ∧
                T.Restored s (T.mach.data st) ∧
                (T.mach.mem (T.mach.data st) =⋆
                  Eq (F args m).2 ⋆ T.Exit (T.mach.getGpr s T.frame.sp)
                    (cert.bound f.name) ⋆ R))
              (T.mach.mkState s (T.mach.labelAddr h f.name)) := by
  refine ⟨detOutcome mod f, fun h k₀ hc hu => ?_⟩
  have hfnSpec := (cert.fnSpec_orRun h Γ k₀ hc hu hM hex hdet hleg hf hnoex).2
  refine Target.FnSpec.det_eventually hfnSpec (detOutcome mod f) fun args m Q hQ => ?_
  haveI : ModuleNoStackAlloc mod := ModuleNoStackAlloc.of_opsDet hdet
  obtain ⟨hq, fuel, hrun⟩ := detOutcome_spec hM hext hf hQ
  refine Or.inr ⟨f.body, fuel, .ok (detOutcome mod f args m).1 (detOutcome mod f args m).2,
    lookupFn_of_mem hM.nodup hf, hrun, ?_, ⟨hq, rfl, rfl⟩⟩
  intro h; cases h

/-- Arbitrary-`Host` `Defined` + `FnSpec` for `(Γ.orRun mod)` on an inline-plan `LinkedCert`. -/
theorem LinkedCert.fnSpec_orRun_inlinePlan {T : Target} [PostPairOk T] {L : TargetLayout T}
    {lt : LegalTarget} {hcl : Rega.LabelClean T.toIsa} {mod : Module} {plan : InlPlan}
    {nX maxBound : Nat} (cert : LinkedCert T L lt hcl (mod.inlinePlan plan) [] [] nX maxBound)
    (h : T.mach.Host) (Γ : Env) (k₀ : Nat)
    (hc : cert.code.IsInfixAt (T.mach.prog h) k₀) (hu : T.LabelsUnique h)
    (hM : ModuleOk Γ mod) (hex : mod.exits = []) (hdet : mod.opsDet = true)
    (hleg : LegalSigAll lt mod.fns) {f : Fn} (hf : f ∈ mod.fns)
    (hnoex : InlNoExit Γ f) :
    T.Defined h f.name ∧
      T.FnSpec h f.name ((Γ.orRun mod) f.name f.as f.rs) (cert.bound f.name) nX :=
  cert.fnSpec_noExit_of_legalSigAll_inlinePlan h (Γ.orRun mod) k₀ hc hu
    (hM.orRun hdet) hleg hf (orRun_noExit hM hex hf hnoex)

/-- End-to-end arbitrary-`Host` machine-level operational determinism for an inline-plan
`LinkedCert` (such as 421-fn Kissat `fullCert`) on both x86-64 and AArch64. -/
theorem LinkedCert.det_eventually_inlinePlan {T : Target} [PostPairOk T] {L : TargetLayout T}
    {lt : LegalTarget} {hcl : Rega.LabelClean T.toIsa} {mod : Module} {plan : InlPlan}
    {nX maxBound : Nat} (cert : LinkedCert T L lt hcl (mod.inlinePlan plan) [] [] nX maxBound)
    {Γ : Env} (hM : ModuleOk Γ mod) (hext : mod.externs = []) (hex : mod.exits = [])
    (hdet : mod.opsDet = true) (hleg : LegalSigAll lt mod.fns) {f : Fn} (hf : f ∈ mod.fns)
    (hnoex : InlNoExit Γ f) :
    ∃ F : Tup Val f.as → Mem 64 → Tup Val f.rs × Mem 64,
      ∀ (h : T.mach.Host) (k₀ : Nat),
        cert.code.IsInfixAt (T.mach.prog h) k₀ → T.LabelsUnique h →
        ∀ (args : Tup Val f.as) (m : Mem 64) (Q : Post f.rs),
          Γ f.name f.as f.rs args m Q (fun _ _ _ _ => False) →
          ∀ (s : T.mach.MData) (ra : T.mach.Addr) (R : Mem 64 → Prop),
            T.ArgsIn args s → T.frameSpec.raReg s ra →
            T.frameSpec.spEntry (T.mach.getGpr s T.frame.sp) →
            (T.mach.mem s =⋆ Eq m ⋆ T.Entry (T.mach.getGpr s T.frame.sp) ra
              (cert.bound f.name) ⋆ R) →
            Eventually (T.mach.step h)
              (fun st =>
                T.mach.pc st = ra ∧
                Q (F args m).1 (F args m).2 ∧
                T.RetsIn (F args m).1 (T.mach.data st) ∧
                T.Restored s (T.mach.data st) ∧
                (T.mach.mem (T.mach.data st) =⋆
                  Eq (F args m).2 ⋆ T.Exit (T.mach.getGpr s T.frame.sp)
                    (cert.bound f.name) ⋆ R))
              (T.mach.mkState s (T.mach.labelAddr h f.name)) := by
  refine ⟨detOutcome mod f, fun h k₀ hc hu => ?_⟩
  have hfnSpec := (cert.fnSpec_orRun_inlinePlan h Γ k₀ hc hu hM hex hdet hleg hf hnoex).2
  refine Target.FnSpec.det_eventually hfnSpec (detOutcome mod f) fun args m Q hQ => ?_
  haveI : ModuleNoStackAlloc mod := ModuleNoStackAlloc.of_opsDet hdet
  obtain ⟨hq, fuel, hrun⟩ := detOutcome_spec hM hext hf hQ
  refine Or.inr ⟨f.body, fuel, .ok (detOutcome mod f args m).1 (detOutcome mod f args m).2,
    lookupFn_of_mem hM.nodup hf, hrun, ?_, ⟨hq, rfl, rfl⟩⟩
  intro h; cases h

/-! ## `LinkedCertScc` Machine-Level Determinism Lifts -/

/-- Lift `runEnv mod` directly to `cert.host` via `LinkedCertScc.fnSpec_host_src_of_le`
for any acyclic `LinkedCertScc` over a `namesNodup`, `Wf`, `opsDet` module (`exits = []`). -/
theorem LinkedCertScc.fnSpec_runEnv {T : Target} [PostPairOk T] {L : TargetLayout T}
    {lt : LegalTarget} {hcl : Rega.LabelClean T.toIsa} {mod : Module}
    {exits : List Sym} {nX maxBound : Nat}
    (cert : LinkedCertScc T L lt hcl mod [] exits nX maxBound [])
    (hnd : mod.namesNodup) (hwf : ∀ f ∈ mod.fns, f.Wf)
    (hdet : mod.opsDet = true)
    (hno : ∀ fn ∈ mod.fns, (reifyFunc fn.body).noExit = true)
    (hacyc : ∀ c ∈ cert.chunks, ∃ cc, c = Chunk.acyc cc)
    {f : Fn} (hf : f ∈ mod.fns)
    (has : lt.legalSig f.as = f.as) (hrs : lt.legalSig f.rs = f.rs) :
    T.Defined cert.host f.name ∧
      T.FnSpec cert.host f.name (runEnv mod f.name f.as f.rs) (cert.bound f.name) nX :=
  cert.fnSpec_host_src_of_le hwf hf (runEnv mod f.name f.as f.rs) has hrs
    (runEnv_noExit hno hf hnd)
    fun args m Q X hr =>
      runEnv_le_semChunks_acyc hnd hwf hdet cert.chunks cert.fns_eq hacyc cert.callsCheck
        f.name f.as f.rs args m Q X hr

/-- End-to-end machine-level operational determinism on `cert.host` for any acyclic
`LinkedCertScc` paired with `ModuleOk Γ mod`. -/
theorem LinkedCertScc.det_eventually {T : Target} [PostPairOk T] {L : TargetLayout T}
    {lt : LegalTarget} {hcl : Rega.LabelClean T.toIsa} {mod : Module}
    {nX maxBound : Nat}
    (cert : LinkedCertScc T L lt hcl mod [] [] nX maxBound [])
    {Γ : Env} (hM : ModuleOk Γ mod) (hext : mod.externs = []) (hex : mod.exits = [])
    (hdet : mod.opsDet = true)
    (hacyc : ∀ c ∈ cert.chunks, ∃ cc, c = Chunk.acyc cc)
    {f : Fn} (hf : f ∈ mod.fns)
    (has : lt.legalSig f.as = f.as) (hrs : lt.legalSig f.rs = f.rs) :
    ∃ F : Tup Val f.as → Mem 64 → Tup Val f.rs × Mem 64,
      ∀ (args : Tup Val f.as) (m : Mem 64) (Q : Post f.rs),
        Γ f.name f.as f.rs args m Q (fun _ _ _ _ => False) →
        ∀ (s : T.mach.MData) (ra : T.mach.Addr) (R : Mem 64 → Prop),
          T.ArgsIn args s → T.frameSpec.raReg s ra →
          T.frameSpec.spEntry (T.mach.getGpr s T.frame.sp) →
          (T.mach.mem s =⋆ Eq m ⋆ T.Entry (T.mach.getGpr s T.frame.sp) ra
            (cert.bound f.name) ⋆ R) →
          Eventually (T.mach.step cert.host)
            (fun st =>
              T.mach.pc st = ra ∧
              Q (F args m).1 (F args m).2 ∧
              T.RetsIn (F args m).1 (T.mach.data st) ∧
              T.Restored s (T.mach.data st) ∧
              (T.mach.mem (T.mach.data st) =⋆
                Eq (F args m).2 ⋆ T.Exit (T.mach.getGpr s T.frame.sp)
                  (cert.bound f.name) ⋆ R))
            (T.mach.mkState s (T.mach.labelAddr cert.host f.name)) := by
  refine ⟨detOutcome mod f, ?_⟩
  have hfnSpec := (cert.fnSpec_runEnv hM.nodup (fun g hg => hM.wf_mem hg) hdet
    (hM.fns_noExit hex) hacyc hf has hrs).2
  refine Target.FnSpec.det_eventually hfnSpec (detOutcome mod f) fun args m Q hQ => ?_
  haveI : ModuleNoStackAlloc mod := ModuleNoStackAlloc.of_opsDet hdet
  obtain ⟨hq, fuel, hrun⟩ := detOutcome_spec hM hext hf hQ
  refine ⟨f.body, fuel, .ok (detOutcome mod f args m).1 (detOutcome mod f args m).2,
    lookupFn_of_mem hM.nodup hf, hrun, ?_, ⟨hq, rfl, rfl⟩⟩
  intro h; cases h

/-! ## Direct `compile_sound` Operational Determinism Lift -/

/-- Direct `compile_sound` operational determinism lift: for any `compileModule` result on an
`opsDet` closed `ModuleOk` module with legal signatures and `exits = []`, every entry `(nm, b)`
in `bounds` has an explicit deterministic outcome `F` on `host` (`0` assembly proofs). -/
theorem compile_sound_det (T : Target) [PostPairOk T] (host : T.mach.Host) (lt : LegalTarget)
    (M : Module) (Γ : Env) (nX : Nat)
    (hints : List T.toIsa.Hints) (code : List T.Directive) (bounds : List (Sym × Nat)) (k₀ : Nat)
    (hcm : compileModule T.toIsa lt T.frame.raBytes [] [] nX M.fns hints = .ok (code, bounds))
    (hc : code.IsInfixAt (T.mach.prog host) k₀) (hu : T.LabelsUnique host)
    (hM : ModuleOk Γ M) (hext : M.externs = []) (hex : M.exits = [])
    (hdet : M.opsDet = true) (hleg : LegalSigAll lt M.fns)
    (hsupp : ∀ f ∈ M.fns, (f.earlyOpt).body.supportsSource lt = true)
    (hnoex : ∀ f ∈ M.fns, ∀ args m Q X X',
      Γ f.name f.as f.rs args m Q X → Γ f.name f.as f.rs args m Q X') :
    ∀ p ∈ bounds, ∃ f ∈ M.fns, p.1 = f.name ∧ T.Defined host p.1 ∧
      ∃ F : Tup Val f.as → Mem 64 → Tup Val f.rs × Mem 64,
        ∀ (args : Tup Val f.as) (m : Mem 64) (Q : Post f.rs),
          Γ f.name f.as f.rs args m Q (fun _ _ _ _ => False) →
          ∀ (s : T.mach.MData) (ra : T.mach.Addr) (R : Mem 64 → Prop),
            T.ArgsIn args s → T.frameSpec.raReg s ra →
            T.frameSpec.spEntry (T.mach.getGpr s T.frame.sp) →
            (T.mach.mem s =⋆ Eq m ⋆ T.Entry (T.mach.getGpr s T.frame.sp) ra p.2 ⋆ R) →
            Eventually (T.mach.step host)
              (fun st =>
                T.mach.pc st = ra ∧
                Q (F args m).1 (F args m).2 ∧
                T.RetsIn (F args m).1 (T.mach.data st) ∧
                T.Restored s (T.mach.data st) ∧
                (T.mach.mem (T.mach.data st) =⋆
                  Eq (F args m).2 ⋆ T.Exit (T.mach.getGpr s T.frame.sp) p.2 ⋆ R))
              (T.mach.mkState s (T.mach.labelAddr host p.1)) := by
  have ⟨hacyc, hwf, hwp⟩ := moduleOk_parts (hM.orRun hdet)
  have hcs := compile_sound T host lt M (Γ.orRun M) [] [] nX hints code bounds k₀
    hcm hc hu hacyc hwf hsupp hwp (fun _ h => nomatch h)
    ⟨(fun _ h => nomatch h), (fun _ h => nomatch h)⟩ (fun _ h => nomatch h)
  intro p hp
  obtain ⟨f, hf, hpf, hdef, hspec⟩ := hcs p hp
  have ⟨has, hrs⟩ := hleg f hf
  have hmem : (f.name, f.as, f.rs) ∈ M.sigs :=
    List.mem_append_left _ (List.mem_map_of_mem hf)
  rw [← hpf] at hmem
  have hnoex' : ∀ args m Q X X',
      (Γ.orRun M) p.1 f.as f.rs args m Q X → (Γ.orRun M) p.1 f.as f.rs args m Q X' := by
    rw [hpf]
    exact orRun_noExit hM hex hf (hnoex f hf)
  have hspec_src : T.FnSpec host f.name ((Γ.orRun M) f.name f.as f.rs) p.2 nX := by
    have h0 := fnSpec_of_legalEnv_legalSig_eq_noExit has hrs hmem hnoex' hspec
    rwa [hpf] at h0
  refine ⟨f, hf, hpf, hdef, detOutcome M f, ?_⟩
  rw [hpf]
  refine Target.FnSpec.det_eventually hspec_src (detOutcome M f) fun args m Q hQ => ?_
  haveI : ModuleNoStackAlloc M := ModuleNoStackAlloc.of_opsDet hdet
  obtain ⟨hq, fuel, hrun⟩ := detOutcome_spec hM hext hf hQ
  refine Or.inr ⟨f.body, fuel, .ok (detOutcome M f args m).1 (detOutcome M f args m).2,
    lookupFn_of_mem hM.nodup hf, hrun, ?_, ⟨hq, rfl, rfl⟩⟩
  intro h; cases h

end LeanQbe.T
