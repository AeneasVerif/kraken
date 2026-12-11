module

public import LeanQbe.T.Native.Portable
public import LeanQbe.T.MainCertScc
public import LeanQbe.T.InlinePlan
import LeanQbe.T.MainCertSeg
import LeanQbe.T.WPLemmas
import LeanQbe.T.MainLemmas
import LeanQbe.T.LinkRecLemmas
import LeanQbe.T.AbiLemmas

/-!
# Compiler Certificate → Native Entry Contract (`LeanQbe.T.Native.CertBridge`)

Arch-free bridge (generic in `T : Target` and `lt : LegalTarget`, zero ISA imports, `<= std3`)
from the verified compiler's certificates to the machine-level contract of one native entry
point of a `QbeUnit`. Every architecture's `Native.realize` is built on it.

- `QbeUnit.nativeSpec U fn l`: the QBE-level contract of entry `fn` with one `i64` parameter per
  native argument in `l`: some body of that name and signature in `U.mod` runs to a return and
  never exits.
- `QbeCallSpec.nativeSpec`: a `QbeCallSpec` instantiates `U.nativeSpec` on every arena the loader
  can lay out, in the shape the per-arch `*_hostSpec_of_fnSpec` theorems consume.
- `LinkedCertScc.sem_of_moduleOk`: for a certificate whose chunks are all acyclic, every contract
  of a sound environment (`ModuleOk Γ mod`) is a contract of the certificate's canonical
  semantics `cert.sem`.
- `fnSpec_native_of_linkedCert` / `fnSpec_native_of_linkedCertScc`: on any host that contains the
  certificate's code, the compiled entry satisfies `U.nativeSpec` as a machine-level `FnSpec`.
  No per-procedure, per-architecture obligation remains.
-/

set_option autoImplicit false

namespace LeanQbe.T.Native

open Std Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.LinkRec

/-! ## 1. Legalization Fixes All-`i64` Native Signatures -/

/-- Legalization leaves the all-`i64` parameter signature of a native entry point unchanged. -/
public theorem nativeSig_legalSig {lt : LegalTarget} (h64 : lt.legalSig [i64] = [i64]) :
    ∀ l : List NativeArg, lt.legalSig (nativeSig l) = nativeSig l
  | [] => rfl
  | _ :: l => by
    have ht : lt.legalTys i64 = [i64] := (legalSig_eq_cons_iff h64).1
    change lt.legalTys i64 ++ lt.legalSig (nativeSig l) = i64 :: nativeSig l
    rw [ht, nativeSig_legalSig h64 l]
    rfl

/-! ## 2. QBE-Level Contract of a Native Entry Point -/

/-- QBE-level contract of native entry `fn` of `U` with one `i64` parameter per argument in `l`:
`U.mod` defines `fn` with that signature and one `i64` result, and its body, run in `U.env` on
the given arguments and memory, returns with `Q` and never takes an abnormal exit. -/
@[expose] public def QbeUnit.nativeSpec (U : QbeUnit) (fn : Sym) (l : List NativeArg) :
    Spec (nativeSig l) [i64] :=
  fun xs m Q _ => ∃ body : Func (nativeSig l) [i64],
    (⟨fn, nativeSig l, [i64], body⟩ : Fn) ∈ U.mod.fns ∧
    Func.wp U.env body xs m Q (fun _ _ _ _ => False)

/-- A `QbeCallSpec` instantiates `U.nativeSpec` on every arena laid out for an admitted input,
with the postcondition in the shape of the per-arch `*_hostSpec_of_fnSpec` theorems. -/
public theorem QbeCallSpec.nativeSpec {U : QbeUnit} {fn : Sym} {abi : NativeAbi}
    {dom : NativeDom} {post : NativePost} (h : QbeCallSpec U fn abi dom post)
    {ins : NativeInputs} (hdom : dom ins = true)
    {inBufs scrBufs : List (BitVec 64 × List UInt8)}
    (hin : ArenaMatchesInputs inBufs ins) (hscr : ArenaMatchesScratch scrBufs abi.scratch)
    (hnwi : ArenaNoWrap inBufs) (hnws : ArenaNoWrap scrBufs)
    {m : Mem 64} (hm : (arenaMem inBufs ⋆ arenaMem scrBufs) m) (X : XPost) :
    U.nativeSpec fn abi.args.toList (nativeArgs inBufs scrBufs abi.args.toList) m
      (fun rets m' => ∃ rc outs, rets = (rc, ()) ∧
        ArenaReadsOuts m' scrBufs abi.outs outs ∧ post ins ⟨rc, outs⟩) X := by
  obtain ⟨body, hmem, _, _, hwp⟩ := h
  exact ⟨body, hmem, wp_mono (fun (rets : Tup Val [i64]) _ ⟨outs, houts, hq⟩ =>
      ⟨rets.1, outs, rfl, houts, hq⟩)
    (fun _ _ _ _ hx => hx) _ m (hwp ins hdom inBufs scrBufs hin hscr hnwi hnws m hm)⟩

/-- Every function of a verified unit is well-formed. -/
public theorem QbeUnit.fn_wf (U : QbeUnit) {f : Fn} (hf : f ∈ U.mod.fns) : f.Wf := by
  obtain ⟨pre, post, hsplit⟩ := List.mem_iff_append.mp hf
  exact (U.modOk.fnsOk pre f post hsplit).1

/-- `U.bodyEnv` is closed under the bodies of `U.mod`. -/
public theorem QbeUnit.bodyEnv_wp (U : QbeUnit) {f : Fn} (hf : f ∈ U.mod.fns)
    (xs : Tup Val f.as) (m : Mem 64) (Q : Post f.rs) (X : XPost)
    (h : U.bodyEnv f.name f.as f.rs xs m Q X) : Func.wp U.bodyEnv f.body xs m Q X := by
  obtain ⟨pre, post, hsplit⟩ := List.mem_iff_append.mp hf
  exact (U.bodyEnv_ok.fnsOk pre f post hsplit).2.2 xs m Q X h

/-- `U.nativeSpec` is a contract of `U.bodyEnv` for every exit postcondition. -/
public theorem QbeUnit.bodyEnv_of_nativeSpec {U : QbeUnit} {fn : Sym} {l : List NativeArg}
    {xs : Tup Val (nativeSig l)} {m : Mem 64} {Q : Post [i64]} {X : XPost}
    (h : U.nativeSpec fn l xs m Q X) (X' : XPost) :
    ∃ body : Func (nativeSig l) [i64], (⟨fn, nativeSig l, [i64], body⟩ : Fn) ∈ U.mod.fns ∧
      U.bodyEnv fn (nativeSig l) [i64] xs m Q X' := by
  obtain ⟨body, hmem, hwp⟩ := h
  exact ⟨body, hmem, Or.inr ⟨body, hmem,
    wp_mono (fun _ _ hq => hq) (fun _ _ _ _ hx => hx.elim) _ m hwp⟩⟩

/-! ## 3. `ModuleOk` Contracts Are `semChunks` Contracts (Acyclic Chunks) -/

private theorem list_split_getElem {α : Type _} :
    ∀ (xs : List α) {i : Nat} (hi : i < xs.length),
      xs = xs.take i ++ xs[i] :: xs.drop (i + 1)
  | _ :: _, 0, _ => rfl
  | x :: rest, i + 1, hi => by
    simp only [List.take_succ_cons, List.getElem_cons_succ, List.drop_succ_cons, List.cons_append]
    exact congrArg (x :: ·) (list_split_getElem rest (Nat.lt_of_succ_lt_succ hi))

/-- One acyclic chunk: every contract of a sound environment `Γ` for a function of the chunk is
a contract of the chunk's least-fixed-point semantics over `Γprev`, provided `Γprev` covers `Γ`
on the chunk's external signatures. -/
private theorem acycFns_le_semScc {Γ : Env} {M : Module} (hM : ModuleOk Γ M)
    (fs : List Fn) (exits : List Sym) (extSigs : List SigEntry) (Γprev : Env)
    (hacyc : ({ fns := fs, externs := externsOfSigs extSigs, exits := exits } :
      Module).checkAcyclic = true)
    (hsub : ∀ f ∈ fs, f ∈ M.fns)
    (hext : ∀ g as bs, (g, as, bs) ∈ extSigs →
      ∀ xs m Q X, Γ g as bs xs m Q X → Γprev g as bs xs m Q X) :
    ∀ (i : Nat) (hi : i < fs.length) (xs : Tup Val (fs[i]).as) (m : Mem 64)
      (Q : Post (fs[i]).rs) (X : XPost),
      Γ (fs[i]).name (fs[i]).as (fs[i]).rs xs m Q X →
      Env.semScc { fns := fs, externs := externsOfSigs extSigs, exits := exits } Γprev
        (fs[i]).name (fs[i]).as (fs[i]).rs xs m Q X := by
  have hcalls_all : Module.checkFnsCallsOk exits extSigs [] fs = true := by
    have h2 := ((Bool.and_eq_true _ _).mp hacyc).2
    simpa [externsOfSigs_map_sig] using h2
  intro i
  induction i using Nat.strongRecOn with
  | ind i ih =>
    intro hi xs m Q X hΓ
    have hmem_c : fs[i] ∈ fs := List.getElem_mem hi
    obtain ⟨pre, post, hsplit⟩ := List.mem_iff_append.mp (hsub _ hmem_c)
    obtain ⟨hwf, _, hwp⟩ := hM.fnsOk pre _ post hsplit
    have hcalls_M : (fs[i]).callsOk ((fs.take i).map Fn.sig ++ extSigs) exits := by
      simpa using Module.checkFnsCallsOk_ok exits extSigs [] fs (fs.take i) fs[i]
        (fs.drop (i + 1)) hcalls_all (list_split_getElem fs hi)
    refine Env.lfp_pre (sccOp_mono _ Γprev) _ _ _ xs m Q X
      ⟨List.mem_map_of_mem hmem_c, fs[i], hmem_c, rfl, rfl, rfl, ?_⟩
    refine wp_env_agree_of_callsOk
      (hwf Val (fun _ => Unit) Cont (fun _ => Unit) xs (Tup.units _))
      hcalls_M (fun g as bs hg xs' m' P E hcall => ?_) m (hwp xs m Q X hΓ)
    rcases List.mem_append.mp hg with hpre | hext'
    · obtain ⟨gf, hgf, hsig⟩ := List.mem_map.mp hpre
      obtain ⟨j, hj, hgj⟩ := List.mem_iff_getElem.mp hgf
      have hj_lt_i : j < i := Nat.lt_of_lt_of_le hj (List.length_take_le i fs)
      have hj_len : j < fs.length := Nat.lt_trans hj_lt_i hi
      rw [List.getElem_take] at hgj
      subst hgj
      rcases Prod.mk.inj hsig with ⟨rfl, hsig'⟩
      rcases Prod.mk.inj hsig' with ⟨rfl, rfl⟩
      exact Or.inl ⟨List.mem_map_of_mem (List.getElem_mem hj_len),
        ih j hj_lt_i hj_len xs' m' P E hcall⟩
    · exact Or.inr ⟨by rw [externsOfSigs_map_sig]; exact hext',
        hext g as bs hext' xs' m' P E hcall⟩

/-- A list of acyclic chunks: every contract of a sound environment `Γ` at a signature of the
chunks or of `extSigs` is a contract of `semChunks extSigs Γprev chunks`, provided `Γprev`
covers `Γ` on `extSigs`. -/
public theorem semChunks_of_moduleOk {T : Target} {lt : LegalTarget} {exits : List Sym}
    {nX : Nat} {Γ : Env} {M : Module} (hM : ModuleOk Γ M) :
    ∀ (chunks : List (Chunk T lt exits nX)) (extSigs : List SigEntry) (Γprev : Env),
      (∀ c ∈ chunks, ∃ cc, c = Chunk.acyc cc) →
      checkChunksCalls exits extSigs chunks = true →
      (∀ g ∈ sccChunksFns chunks, g ∈ M.fns) →
      (∀ g as bs, (g, as, bs) ∈ extSigs →
        ∀ xs m Q X, Γ g as bs xs m Q X → Γprev g as bs xs m Q X) →
      ∀ g as bs, (g, as, bs) ∈ (sccChunksFns chunks).map Fn.sig ++ extSigs →
        ∀ xs m Q X, Γ g as bs xs m Q X → semChunks extSigs Γprev chunks g as bs xs m Q X
  | [], extSigs, Γprev, _, _, _, hext, g, as, bs, hsig, xs, m, Q, X, h => by
    simp only [sccChunksFns, List.map_nil, List.nil_append] at hsig
    exact hext g as bs hsig xs m Q X h
  | c :: cs, extSigs, Γprev, hall, hcalls, hsub, hext, g, as, bs, hsig, xs, m, Q, X, h => by
    obtain ⟨cc, rfl⟩ := hall c List.mem_cons_self
    simp only [checkChunksCalls, Bool.and_eq_true] at hcalls
    have hc_acyc : ({ fns := cc.fs, externs := externsOfSigs extSigs, exits := exits } :
        Module).checkAcyclic = true :=
      hcalls.1
    have hstep : ∀ g as bs, (g, as, bs) ∈ cc.fs.map Fn.sig ++ extSigs →
        ∀ xs m Q X, Γ g as bs xs m Q X →
          (Chunk.acyc cc).sem extSigs Γprev g as bs xs m Q X := by
      intro g as bs hg xs m Q X hΓ
      rcases List.mem_append.mp hg with hc | he
      · obtain ⟨gf, hgf, hgsig⟩ := List.mem_map.mp hc
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hgf
        rcases Prod.mk.inj hgsig with ⟨rfl, hgsig'⟩
        rcases Prod.mk.inj hgsig' with ⟨rfl, rfl⟩
        exact Or.inl ⟨List.mem_map_of_mem (List.getElem_mem hi),
          acycFns_le_semScc hM cc.fs exits extSigs Γprev hc_acyc
            (fun f hf => hsub f (List.mem_append_left _ hf)) hext i hi xs m Q X hΓ⟩
      · exact (Chunk.acyc cc).sem_intro_ext he (hext g as bs he xs m Q X hΓ)
    have hsig' : (g, as, bs) ∈ (sccChunksFns cs).map Fn.sig ++ (cc.fs.map Fn.sig ++ extSigs) := by
      simp only [sccChunksFns, List.map_append, List.mem_append] at hsig ⊢
      rcases hsig with (hc | hcs) | he
      · exact Or.inr (Or.inl hc)
      · exact Or.inl hcs
      · exact Or.inr (Or.inr he)
    exact semChunks_of_moduleOk hM cs (cc.fs.map Fn.sig ++ extSigs)
      ((Chunk.acyc cc).sem extSigs Γprev) (fun c hc => hall c (List.mem_cons_of_mem _ hc))
      hcalls.2 (fun g hg => hsub g (List.mem_append_right _ hg)) hstep g as bs hsig' xs m Q X h

/-- Every chunk of the certificate is acyclic (no `.recBudgetSCC` chunk). -/
@[expose] public def _root_.LeanQbe.T.LinkedCertScc.AllAcyc {T : Target} {L : TargetLayout T}
    {lt : LegalTarget} {hcl : Rega.LabelClean T.toIsa} {mod : Module}
    {ext₀ : List (SigEntry × Nat)} {exits : List Sym} {nX maxBound : Nat}
    {extSigs : List SigEntry}
    (cert : LinkedCertScc T L lt hcl mod ext₀ exits nX maxBound extSigs) : Prop :=
  ∀ c ∈ cert.chunks, ∃ cc, c = Chunk.acyc cc

/-- A certificate lifted from an acyclic `LinkedCert` has only acyclic chunks. -/
public theorem _root_.LeanQbe.T.LinkedCertScc.allAcyc_ofLinkedCert {T : Target}
    {L : TargetLayout T} {lt : LegalTarget} {hcl : Rega.LabelClean T.toIsa} {mod : Module}
    {ext₀ : List (SigEntry × Nat)} {exits : List Sym} {nX maxBound : Nat}
    (cert : LinkedCert T L lt hcl mod ext₀ exits nX maxBound)
    (hdisj : !(ext₀.any (fun p => (mod.fns.map Fn.name).any (fun nm => nm == p.1.1))) = true)
    (hcalls : checkChunksCalls exits (mod.externs.map Extern.sig)
      (cert.chunks.map Chunk.acyc) = true) :
    (LinkedCertScc.ofLinkedCert cert hdisj hcalls).AllAcyc := by
  intro c hc
  obtain ⟨cc, _, rfl⟩ := List.mem_map.mp hc
  exact ⟨cc, rfl⟩

/-- **Generic certificate bridge.** For a certificate with only acyclic chunks, every contract
of a sound environment `Γ` (`ModuleOk Γ mod`) for a function of `mod` is a contract of the
certificate's canonical semantics `cert.sem Γ₀`, provided `Γ₀` covers `Γ` on `extSigs`. -/
public theorem _root_.LeanQbe.T.LinkedCertScc.sem_of_moduleOk {T : Target}
    {L : TargetLayout T} {lt : LegalTarget} {hcl : Rega.LabelClean T.toIsa} {mod : Module}
    {ext₀ : List (SigEntry × Nat)} {exits : List Sym} {nX maxBound : Nat}
    {extSigs : List SigEntry}
    (cert : LinkedCertScc T L lt hcl mod ext₀ exits nX maxBound extSigs)
    {Γ : Env} (hM : ModuleOk Γ mod) (hacyc : cert.AllAcyc) (Γ₀ : Env)
    (hext : ∀ g as bs, (g, as, bs) ∈ extSigs →
      ∀ xs m Q X, Γ g as bs xs m Q X → Γ₀ g as bs xs m Q X)
    {f : Fn} (hf : f ∈ mod.fns) {xs : Tup Val f.as} {m : Mem 64} {Q : Post f.rs} {X : XPost}
    (h : Γ f.name f.as f.rs xs m Q X) : cert.sem Γ₀ f.name f.as f.rs xs m Q X :=
  semChunks_of_moduleOk hM cert.chunks extSigs Γ₀ hacyc cert.callsCheck
    (fun _ hg => cert.fns_eq ▸ hg) hext f.name f.as f.rs
    (List.mem_append_left _ (List.mem_map_of_mem (cert.fns_eq ▸ hf))) xs m Q X h

/-! ## 4. Machine-Level `FnSpec` of a Native Entry Point -/

private theorem mem_chunk_of_mem_sccChunksFns {T : Target} {lt : LegalTarget}
    {exits : List Sym} {nX : Nat} {f : Fn} :
    ∀ {chunks : List (Chunk T lt exits nX)},
      f ∈ sccChunksFns chunks → ∃ c ∈ chunks, f ∈ c.fns
  | [], h => by simp [sccChunksFns] at h
  | c₀ :: cs, h => by
    dsimp only [sccChunksFns] at h
    rcases List.mem_append.mp h with h0 | hcs
    · exact ⟨c₀, List.mem_cons_self, h0⟩
    · obtain ⟨c', hc', hfc'⟩ := mem_chunk_of_mem_sccChunksFns hcs
      exact ⟨c', List.mem_cons_of_mem _ hc', hfc'⟩

/-- **Acyclic `LinkedCert`.** On any host `h` containing `cert.code`, the compiled native entry
`fn` of `U` satisfies `U.nativeSpec fn l` as a machine-level `FnSpec` within stack bound
`cert.bound fn`. -/
public theorem fnSpec_native_of_linkedCert {T : Target} [PostPairOk T] {L : TargetLayout T}
    {lt : LegalTarget} {hcl : Rega.LabelClean T.toIsa} (U : QbeUnit) {nX maxBound : Nat}
    (cert : LinkedCert T L lt hcl U.mod [] [] nX maxBound)
    (hacyc : U.mod.checkAcyclic = true) (h64 : lt.legalSig [i64] = [i64])
    (h : T.mach.Host) (hc : cert.code.IsInfixAt (T.mach.prog h) 0) (hu : T.LabelsUnique h)
    {fn : Sym} {l : List NativeArg} {body : Func (nativeSig l) [i64]}
    (hmem : (⟨fn, nativeSig l, [i64], body⟩ : Fn) ∈ U.mod.fns) :
    T.FnSpec h fn (U.nativeSpec fn l) (cert.bound fn) nX := by
  have hfn := (cert.fnSpec h U.bodyEnv 0 hc hu hacyc (fun f hf => U.fn_wf hf)
    (fun f hf => U.bodyEnv_wp hf) (fun _ hx => nomatch hx)
    ⟨(fun _ hx => nomatch hx), (fun _ hx => nomatch hx)⟩ (fun _ hx => nomatch hx) hmem).2
  have hsig : (fn, nativeSig l, [i64]) ∈ U.mod.sigs :=
    List.mem_append_left _ (List.mem_map_of_mem (f := Fn.sig) hmem)
  refine Target.FnSpec.of_spec T
    (fnSpec_of_legalEnv_legalSig_eq (nativeSig_legalSig h64 l) h64 hsig hfn) ?_
  intro xs m Q X hs
  obtain ⟨_, _, hΓ⟩ := QbeUnit.bodyEnv_of_nativeSpec hs
    (fun g cs ys m' => X g (lt.legalSig cs) (encodeTup lt cs ys) m')
  exact hΓ

/-- **Plan-inlined acyclic `LinkedCert`.** On any host `h` containing `cert.code`, the compiled
native entry `fn` of `U` under `U.mod.inlinePlan plan` satisfies `U.nativeSpec fn l` as a
machine-level `FnSpec` within stack bound `cert.bound fn`. -/
public theorem fnSpec_native_of_linkedCert_inlinePlan {T : Target} [PostPairOk T]
    {L : TargetLayout T} {lt : LegalTarget} {hcl : Rega.LabelClean T.toIsa}
    (U : QbeUnit) (plan : InlPlan) {nX maxBound : Nat}
    (cert : LinkedCert T L lt hcl (U.mod.inlinePlan plan) [] [] nX maxBound)
    (h64 : lt.legalSig [i64] = [i64])
    (h : T.mach.Host) (hc : cert.code.IsInfixAt (T.mach.prog h) 0) (hu : T.LabelsUnique h)
    {fn : Sym} {l : List NativeArg} {body : Func (nativeSig l) [i64]}
    (hmem : (⟨fn, nativeSig l, [i64], body⟩ : Fn) ∈ U.mod.fns) :
    T.FnSpec h fn (U.nativeSpec fn l) (cert.bound fn) nX := by
  have hfn := (cert.compiled.fnSpec_inlinePlan U.mod plan cert.fns_eq h U.bodyEnv 0 hc hu
    (moduleOk_parts U.modOk).1 (fun f hf => U.fn_wf hf) cert.supportsAll
    (fun f hf => U.bodyEnv_wp hf) (fun _ hx => nomatch hx)
    ⟨(fun _ hx => nomatch hx), (fun _ hx => nomatch hx)⟩
    (fun _ hx => nomatch hx) hmem).2
  have hsig : (fn, nativeSig l, [i64]) ∈ U.mod.sigs :=
    List.mem_append_left _ (List.mem_map_of_mem (f := Fn.sig) hmem)
  refine Target.FnSpec.of_spec T
    (fnSpec_of_legalEnv_legalSig_eq (nativeSig_legalSig h64 l) h64 hsig hfn) ?_
  intro xs m Q X hs
  obtain ⟨_, _, hΓ⟩ := QbeUnit.bodyEnv_of_nativeSpec hs
    (fun g cs ys m' => X g (lt.legalSig cs) (encodeTup lt cs ys) m')
  exact hΓ

/-- **All-acyclic `LinkedCertScc`.** On any host `h` containing `cert.code`, the compiled native
entry `fn` of `U` satisfies `U.nativeSpec fn l` as a machine-level `FnSpec` within stack bound
`cert.bound fn`. Uses the generic bridge `LinkedCertScc.sem_of_moduleOk`. -/
public theorem fnSpec_native_of_linkedCertScc {T : Target} [PostPairOk T] {L : TargetLayout T}
    {lt : LegalTarget} {hcl : Rega.LabelClean T.toIsa} (U : QbeUnit) {nX maxBound : Nat}
    (cert : LinkedCertScc T L lt hcl U.mod [] [] nX maxBound [])
    (hacyc : cert.AllAcyc) (h64 : lt.legalSig [i64] = [i64])
    (h : T.mach.Host) (hc : cert.code.IsInfixAt (T.mach.prog h) 0) (hu : T.LabelsUnique h)
    {fn : Sym} {l : List NativeArg} {body : Func (nativeSig l) [i64]}
    (hmem : (⟨fn, nativeSig l, [i64], body⟩ : Fn) ∈ U.mod.fns) :
    T.FnSpec h fn (U.nativeSpec fn l) (cert.bound fn) nX := by
  have hp := checkLinkSccList_parts cert.linkCheck
  have hnd :
      ((sccChunksFns cert.chunks).map Fn.name ++ ([] : List SigEntry).map Prod.fst).Nodup := by
    simpa using (List.nodup_append.mp hp.2.2.2.2.1).1
  obtain ⟨c, hcin, hfcin⟩ := mem_chunk_of_mem_sccChunksFns (cert.fns_eq ▸ hmem)
  have hfn := (linkChunks_fnSpec h [] [] (fun _ _ _ _ _ _ _ => False)
    cert.chunks 0 hc hu hp.1 cert.callsCheck hnd
    (fun g hg => U.fn_wf (cert.fns_eq ▸ hg)) (fun g hg => cert.supportsAll g (cert.fns_eq ▸ hg))
    (fun _ hx => nomatch hx) (fun _ hx => nomatch hx) hp.2.1
    (fun _ hx => nomatch hx) c hcin _ hfcin).2
  rw [← cert.bound_eq_chunk hcin (List.mem_map_of_mem hfcin)] at hfn
  refine Target.FnSpec.of_spec T
    (fnSpec_of_legalEnv_onlyFn (f := ⟨fn, nativeSig l, [i64], body⟩)
      (nativeSig_legalSig h64 l) h64 hfn) ?_
  intro xs m Q X hs
  obtain ⟨body', hmem', hΓ⟩ := QbeUnit.bodyEnv_of_nativeSpec hs
    (fun g cs ys m' => X g (lt.legalSig cs) (encodeTup lt cs ys) m')
  exact cert.sem_of_moduleOk U.bodyEnv_ok hacyc _ (fun _ _ _ hx => nomatch hx) hmem' hΓ

end LeanQbe.T.Native
