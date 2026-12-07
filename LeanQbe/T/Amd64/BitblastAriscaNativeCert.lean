/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.MainCertSeg
public import LeanQbe.T.Native.Machine
public import LeanQbe.T.Amd64.BenchAbi
public import LeanQbe.T.Examples.Arisca.Build.GuestWm
public import LeanQbe.T.Examples.Arisca.Build.GuestFlat
public import LeanQbe.T.Examples.Bitblast.Proofs.AriscaNative
public import LeanQbe.T.Examples.Native.AriscaWasmShipped
public import LeanQbe.T.Wasm.HostGuestLink
public import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.GuestO0Kit
public import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.GuestAll
public import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.CertH0
public import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.CertH1
public import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.CertH2
public import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.CertH3
import LeanQbe.T.FlatLemmas
import LeanQbe.T.WPLemmas
import LeanQbe.T.MainLemmas
import LeanQbe.T.AbiLemmas

/-!
# Closed x86-64 `425`-Fn Certificate for `shippedAriscaWasmUnit` (`BitblastAriscaNativeCert`)

Assembles the closed, strictly scalar (`0` AVX/`movups`) SysV x86-64 machine-code certificates for
`shippedAriscaWasmUnit` (`310` C++20 Wasm guest fns + `115` bitblast/ARiSCA/wrapper host fns =
`425` fns, `0` externs, `0` exits, `<= std3`, `0` Arm64 imports, `0` live-hint imports):
- `GuestAll.guestX64Code` (`310` fns, `bound "arisca_wasm_solve_aig" = 6288 ≤ 30720`).
- `baHostPreCert` (`24` host fns `ariscaModule.fns[0..23]`), `CertH0Mp.f_mp` (`ar_merge_products`,
  `OptConfig.o0` scalar-only, `bound = 336`), and `baHostPostCert` (`90` host fns `25..114`,
  `maxBound = 32768`).
- `shippedAriscaX64Code`: full `425`-fn SysV x86-64 program (`100%` encodable by `Amd64.AsmV2`).
- `shippedAriscaX64_bv_arisca_native_fnSpec` & `shippedAriscaX64_unit_fnSpec`.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Amd64.BitblastAriscaNativeCert

open Std Std.ExtHashMap Kraken
open LeanQbe.T LeanQbe.T.Wasm LeanQbe.T.Wasm.HostGuestLink
open LeanQbe.T.Native LeanQbe.T.BenchmarkCertKit LeanQbe.T.Amd64
open LeanQbe.T.Amd64.Examples.NativeAriscaWasm
open LeanQbe.T.Amd64.Examples.NativeAriscaWasm.GuestO0Core
open LeanQbe.T.Amd64.Examples.NativeAriscaWasm.GuestO0Kit
open LeanQbe.T.Examples.Arisca.Src.Module
open LeanQbe.T.Examples.Arisca.WasmFull
open LeanQbe.T.Examples.Arisca.Build.GuestWm
open LeanQbe.T.Examples.Arisca.Build.GuestFlat
open LeanQbe.T.Examples.Bitblast.Src.Split
open LeanQbe.T.Examples.Bitblast.Src.ArtSolver
open LeanQbe.T.Examples.Bitblast.Spec.ArtSolver
open LeanQbe.T.Examples.Bitblast.Proofs.AriscaNative
open LeanQbe.T.Examples.Native.AriscaWasmShipped

/-! ## 1. Split `24 + 1 + 90 = 115`-Fn Scalar Host Certs & Combined `425`-Fn Code -/

@[expose] def baHostPreMod : Module where
  fns := ariscaModule.fns.take 24
  externs := []
  exits := []

@[expose] noncomputable def baHostPreSegs :
    List (SegChunks x64Target x64LegalTarget [] 0 32768) :=
  [CertH0.segPre]

theorem baHostPre_fns_eq :
    baHostPreMod.fns = SegChunks.allFns baHostPreSegs := by
  dsimp only [baHostPreMod, baHostPreSegs, SegChunks.allFns]
  rw [List.append_nil, ← CertH0.fns_pre_eq]

theorem baHostPre_link :
    checkLinkList x64Layout [] (SegChunks.allChunks baHostPreSegs) = true := by
  t_kernel_rfl

/-- `24`-fn SysV x86-64 `LinkedCert` for `ariscaModule.fns[0..23]`. -/
@[expose] noncomputable def baHostPreCert :
    LinkedCert x64Target x64Layout x64LegalTarget x64LabelClean
      baHostPreMod [] [] 0 32768 :=
  LinkedCert.ofSegs baHostPreSegs baHostPre_fns_eq baHostPre_link

@[expose] def baHostPreExt : List (SigEntry × Nat) :=
  [(("ar_gallop", [i64, i64, i32, i32, i64], [i32]), 80),
   (("ar_sort_combine", [i64], [i32]), 144),
   (("ar_compact", [i64], []), 40),
   (("ar_munion", [i64, i64, i32, i64], [i64]), 96),
   (("ar_mvanish", [i64, i64], [.bool]), 48),
   (("ar_msig", [i64], [i64]), 48),
   (("ar_sigbit", [i32], [i64]), 0),
   (("ar_mhas_from", [i64, i32, i32], [.bool]), 0),
   (("ar_mcmp", [i64, i64], [i32]), 0),
   (("ar_parse_art_header_and_tables", [i64, i64, i64], [.bool]), 112),
   (("ar_parse_aig", [i64, i64, i64], [.bool]), 104),
   (("ar_pvarint", [i64, i64, i64], [.bool, i64, i32]), 8),
   (("ar_pch", [i64, i64, i64, .bits 8], [.bool, i64]), 0),
   (("ar_pnum", [i64, i64, i64], [.bool, i64, i32]), 0),
   (("ar_cpow2", [i64, i32], [i64, i64]), 0),
   (("ar_cfrom_small", [i64, i64], [i64, i64]), 0),
   (("ar_cneg", [i64, i64, i64], [i64, i64]), 0),
   (("ar_csub", [i64, i64, i64, i64, i64], [i64, i64]), 0),
   (("ar_cadd", [i64, i64, i64, i64, i64], [i64, i64]), 0),
   (("ar_cmul", [i64, i64, i64, i64, i64], [i64, i64]), 48),
   (("u64_mul128", [i64, i64], [i64, i64]), 0),
   (("ar_aalloc", [i64, i64], [i64]), 0),
   (("ar_next_word", [i64], [.bool, i32]), 16),
   (("ar_rd32", [i64], [i32]), 0)]

@[expose] def baHostPostExt : List (SigEntry × Nat) :=
  (("ar_merge_products", [i64, i32], []), 336) ::
    baHostPreExt ++ [(wasmGuestExtern.sig, 30720)]

@[expose] def baHostPostMod : Module where
  fns := ariscaModule.fns.drop 25 ++ fullHostFns ++ bbCoreFns ++
    bvAriscaModule.fns ++ artSolverNativeFns
  externs := (ariscaModule.fns.take 25).map (fun f => ⟨f.name, f.as, f.rs⟩) ++ [wasmGuestExtern]
  exits := []

@[expose] noncomputable def baHostPostSegs :
    List (SegChunks x64Target x64LegalTarget [] 0 32768) :=
  [CertH0.segPost, CertH1.seg, CertH2.seg, CertH3.seg]

theorem baHostPost_fns_eq :
    baHostPostMod.fns = SegChunks.allFns baHostPostSegs := by
  dsimp only [baHostPostMod, baHostPostSegs, SegChunks.allFns]
  rw [List.append_nil, ← CertH0.fns_post_eq, ← CertH1.fns_eq, ← CertH2.fns_eq, ← CertH3.fns_eq]
  simp only [List.append_assoc]

theorem baHostPost_link :
    checkLinkList x64Layout baHostPostExt (SegChunks.allChunks baHostPostSegs) = true := by
  t_kernel_rfl

/-- `90`-fn SysV x86-64 `LinkedCert` for `baNativeHostMod.fns[25..114]` (`maxBound := 32768`). -/
@[expose] noncomputable def baHostPostCert :
    LinkedCert x64Target x64Layout x64LegalTarget x64LabelClean
      baHostPostMod baHostPostExt [] 0 32768 :=
  LinkedCert.ofSegs baHostPostSegs baHostPost_fns_eq baHostPost_link

/-- Stack bound guarantee for `"bv_solve_bytes_arisca_native"` (`≤ 32768 B`). -/
theorem baNativeHost_bound_le :
    baHostPostCert.bound "bv_solve_bytes_arisca_native" ≤ 32768 :=
  baHostPostCert.bound_le_max "bv_solve_bytes_arisca_native"

/-- Combined `425`-function SysV x86-64 machine program (`310` guest + `24` pre-host +
`1` scalar `ar_merge_products` + `90` post-host). -/
@[expose] noncomputable def shippedAriscaX64Code : _root_.Program :=
  GuestAll.guestX64Code ++ (baHostPreCert.code ++ (CertH0Mp.f_mp.code ++ baHostPostCert.code))

/-! ## 2. Closed `FnSpec` Composition (`bvSolveBytesAriscaNativeSpec` & `shippedAriscaWasmUnit`) -/

private theorem wvalTy_toTy_eq_i32 {t : WValTy} (h : t.toTy = i32) : t = .i32 := by
  cases t <;> simp [WValTy.toTy] at h ⊢

private theorem wvalTy_results_eq_i32 {rs : List WValTy} (h : rs.map WValTy.toTy = [i32]) :
    rs = [.i32] := by
  cases rs with
  | nil => simp at h
  | cons r rest =>
    cases rest with
    | nil =>
      simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at h
      rw [wvalTy_toTy_eq_i32 h]
    | cons _ _ => simp at h

private theorem wasm_tup2_cast {as bs : List Ty} (h : i64 :: i64 :: as = i64 :: i64 :: bs)
    (v0 v1 : BitVec 64) (xs : Tup Val as) :
    ((h ▸ (v0, v1, xs) : Tup Val (i64 :: i64 :: bs)).1 = v0) ∧
    ((h ▸ (v0, v1, xs) : Tup Val (i64 :: i64 :: bs)).2.1 = v1) := by
  have heq : as = bs := (List.cons.inj (List.cons.inj h).2).2
  subst heq
  exact ⟨rfl, rfl⟩

private theorem wasmPost_cast_back {m' : Mem 64} {Q : Post [i32, i64, i32]}
    {vmCtx memBase memLen memCap fuel : BitVec 64} {R : Mem 64 → Prop}
    {rs : List WValTy} (hrs : rs = [.i32]) (hb : [i32, i64, i32] = wasmRetSig rs)
    (hpost : ∀ ys mem', WasmPost true vmCtx memBase memLen memCap fuel rs R ys mem' →
      (hb ▸ Q) ys mem') :
    ∀ ys, WasmPost true vmCtx memBase memLen memCap fuel [.i32] R ys m' → Q ys m' := by
  subst hrs
  intro ys hwp
  have h1 := hpost ys m' hwp
  simpa using h1

private theorem wasmSandboxEnvAny_to_i32x3 {xs : Tup Val [i64, i64, i32, i32, i32]}
    {m : Mem 64} {Q : Post [i32, i64, i32]} {X : XPost}
    (h : WasmSandboxEnvAny guestWm "arisca_wasm_solve_aig" [i64, i64, i32, i32, i32]
      [i32, i64, i32] xs m Q X) :
    wasmI32x3GuestSpec xs m Q X := by
  rcases h with ⟨i, fn, _, ha, hb, _, _, memBase, memLen, memCap, R, hinv, hpost⟩
  rcases xs with ⟨vmCtx, fuel, a2, a3, a4, u⟩
  cases u
  have hcast := wasm_tup2_cast ha vmCtx fuel (a2, a3, a4, ())
  have hres : ((guestWm.types[fn.typeIdx]?).getD {}).results = [.i32] := by
    have h1 : [i32, i64, i32] = i32 :: i64 ::
        (((guestWm.types[fn.typeIdx]?).getD {}).results.map WValTy.toTy) := hb
    have h2 : (((guestWm.types[fn.typeIdx]?).getD {}).results.map WValTy.toTy) = [i32] :=
      (List.cons.inj (List.cons.inj h1).2).2.symm
    exact wvalTy_results_eq_i32 h2
  rw [guestWm_mem_isSome, hcast.1] at hinv
  refine ⟨memBase, memLen, memCap, R, hinv, fun ys mem' hwp => ?_⟩
  rw [guestWm_mem_isSome, hcast.1, hcast.2] at hpost
  exact wasmPost_cast_back hres hb hpost ys hwp

private theorem baNativeHostMod_fns_decomp :
    baNativeHostMod.fns =
      ariscaModule.fns.take 24 ++ [CertH0Mp.f_mp.flat.toFn] ++ baHostPostMod.fns := by
  have h25 : ariscaModule.fns = ariscaModule.fns.take 25 ++ ariscaModule.fns.drop 25 :=
    (List.take_append_drop 25 ariscaModule.fns).symm
  have h24 : ariscaModule.fns.take 25 = ariscaModule.fns.take 24 ++ [CertH0Mp.f_mp.flat.toFn] := by
    rw [List.take_add_one, CertH0.mp_fn_eq]; rfl
  change ((ariscaModule.fns ++ fullHostFns) ++ bbCoreFns ++ bvAriscaModule.fns) ++
      artSolverNativeFns = _
  conv => lhs; rw [h25, h24]
  dsimp only [baHostPostMod]
  simp only [List.append_assoc]

private theorem baHostPre_mem_native {f : Fn} (hf : f ∈ baHostPreMod.fns) :
    f ∈ baNativeHostMod.fns := by
  rw [baNativeHostMod_fns_decomp]
  exact List.mem_append_left _ (List.mem_append_left _ hf)

private theorem mp_mem_native : CertH0Mp.f_mp.flat.toFn ∈ baNativeHostMod.fns := by
  rw [baNativeHostMod_fns_decomp]
  exact List.mem_append_left _ (List.mem_append_right _ List.mem_cons_self)

private theorem baHostPost_mem_native {f : Fn} (hf : f ∈ baHostPostMod.fns) :
    f ∈ baNativeHostMod.fns := by
  rw [baNativeHostMod_fns_decomp]
  exact List.mem_append_right _ hf

private theorem bvSolve_mem_post : bvSolveBytesAriscaNativeFn ∈ baHostPostMod.fns := by
  dsimp only [baHostPostMod]
  exact List.mem_append_right _ List.mem_cons_self

private theorem baHostPreMod_checkAcyclic : baHostPreMod.checkAcyclic = true := by
  t_kernel_rfl

private theorem baHostPostMod_checkAcyclic : baHostPostMod.checkAcyclic = true := by
  t_kernel_rfl

private theorem baHostPreMod_wf : ∀ f ∈ baHostPreMod.fns, f.Wf :=
  fun _ hf => baNativeHostMod_wf _ (baHostPre_mem_native hf)

private theorem baHostPostMod_wf : ∀ f ∈ baHostPostMod.fns, f.Wf :=
  fun _ hf => baNativeHostMod_wf _ (baHostPost_mem_native hf)

private theorem baHostPost_sigs_iff (s : SigEntry) :
    s ∈ baHostPostMod.sigs ↔ s ∈ baNativeHostMod.sigs := by
  have h25 : ariscaModule.fns = ariscaModule.fns.take 25 ++ ariscaModule.fns.drop 25 :=
    (List.take_append_drop 25 ariscaModule.fns).symm
  have hfns : baNativeHostMod.fns = ariscaModule.fns.take 25 ++ baHostPostMod.fns := by
    change ((ariscaModule.fns ++ fullHostFns) ++ bbCoreFns ++ bvAriscaModule.fns) ++
        artSolverNativeFns = _
    conv => lhs; rw [h25]
    dsimp only [baHostPostMod]
    simp only [List.append_assoc]
  have hext : baHostPostMod.externs.map Extern.sig =
      (ariscaModule.fns.take 25).map Fn.sig ++ baNativeHostMod.externs.map Extern.sig := by
    dsimp only [baHostPostMod, baNativeHostMod]
    rw [List.map_append, List.map_map]; rfl
  rw [Module.sigs, Module.sigs, hfns, hext, List.map_append]
  simp only [List.mem_append]
  constructor
  · rintro (h | h | h)
    · exact Or.inl (Or.inr h)
    · exact Or.inl (Or.inl h)
    · exact Or.inr h
  · rintro ((h | h) | h)
    · exact Or.inr (Or.inl h)
    · exact Or.inl h
    · exact Or.inr (Or.inr h)

private theorem baNativeHostMod_sigs_nodup : (baNativeHostMod.sigs.map Prod.fst).Nodup := by
  have h := baNativeHostMod_ok.nodup
  simp only [Module.sigs, List.map_append, List.map_map] at h ⊢
  exact h

private theorem baHostPostMod_sigs_nodup : (baHostPostMod.sigs.map Prod.fst).Nodup := by
  have h : (baHostPostMod.sigs.map Prod.fst) =
      (baHostPostMod.fns.map Fn.name) ++ (baHostPostMod.externs.map Extern.name) := by
    simp only [Module.sigs, List.map_append, List.map_map]; rfl
  rw [h]
  have hac := baHostPostMod_checkAcyclic
  simp only [Module.checkAcyclic, Bool.and_eq_true] at hac
  exact baHostPostMod.namesNodup_of_checkNamesNodup hac.1

private theorem sig_unique_of_nodup {ss : List SigEntry} (hnd : (ss.map Prod.fst).Nodup)
    {nm : Sym} {a1 b1 a2 b2 : List Ty}
    (h1 : (nm, a1, b1) ∈ ss) (h2 : (nm, a2, b2) ∈ ss) : a1 = a2 ∧ b1 = b2 := by
  induction ss with
  | nil => cases h1
  | cons hd tl ih =>
    rw [List.map_cons, List.nodup_cons] at hnd
    rcases List.mem_cons.mp h1 with rfl | h1' <;>
      rcases List.mem_cons.mp h2 with h2eq | h2'
    · cases h2eq; exact ⟨rfl, rfl⟩
    · exact False.elim (hnd.1 (List.mem_map.mpr ⟨(nm, a2, b2), h2', rfl⟩))
    · subst h2eq; exact False.elim (hnd.1 (List.mem_map.mpr ⟨(nm, a1, b1), h1', rfl⟩))
    · exact ih hnd.2 h1' h2'

private theorem env_ofModule_post_iff (Γ : Env) (g : Sym) (as bs : List Ty)
    (xs : Tup Val as) (m : Mem 64) (Q : Post bs) (X : XPost) :
    Env.ofModule baHostPostMod Γ g as bs xs m Q X ↔
      Env.ofModule baNativeHostMod Γ g as bs xs m Q X := by
  simp only [Env.ofModule, Env.restrict, baHostPost_sigs_iff]

private theorem eq_of_nodup_fst {l : List (SigEntry × Nat)}
    (hnd : (l.map (fun p => p.1.1)).Nodup) {p q : SigEntry × Nat}
    (hp : p ∈ l) (hq : q ∈ l) (hnm : p.1.1 = q.1.1) : p = q := by
  induction l with
  | nil => cases hp
  | cons hd tl ih =>
    rw [List.map_cons, List.nodup_cons] at hnd
    rcases List.mem_cons.mp hp with rfl | hp' <;>
      rcases List.mem_cons.mp hq with rfl | hq'
    · rfl
    · exact False.elim (hnd.1 (hnm ▸ List.mem_map_of_mem hq'))
    · exact False.elim (hnd.1 (hnm.symm ▸ List.mem_map_of_mem hp'))
    · exact ih hnd.2 hp' hq'

private theorem baHostPostExt_unique :
    (∀ p ∈ baHostPostExt, ∀ q ∈ baHostPostExt, p.1.1 = q.1.1 → p.2 = q.2) ∧
    (∀ p ∈ baHostPostExt, p.1.1 ∉ baHostPostMod.fns.map Fn.name) := by
  have hnd : (baHostPostExt.map (fun p => p.1.1)).Nodup := by decide
  have hdisj : baHostPostExt.all (fun p => !(baHostPostMod.fns.map Fn.name).elem p.1.1) = true := by
    t_kernel_rfl
  refine ⟨fun p hp q hq hnm => congrArg Prod.snd (eq_of_nodup_fst hnd hp hq hnm), ?_⟩
  intro p hp hmem
  have h1 := List.all_eq_true.mp hdisj p hp
  have he : (baHostPostMod.fns.map Fn.name).elem p.1.1 = true := List.elem_iff.mpr hmem
  rw [he] at h1; simp at h1

private theorem pre_ext_check :
    baHostPreExt.all (fun p =>
      match baHostPreMod.fns.find? (fun f => f.name == p.1.1) with
      | some f => SigEntry.beq f.sig p.1 && (baHostPreCert.bound f.name == p.2)
      | none => false) = true := by
  t_kernel_rfl

private theorem mp_ext_check :
    CertH0Mp.f_mp.extIn.all (fun p =>
      match baHostPreMod.fns.find? (fun f => f.name == p.1.1) with
      | some f => SigEntry.beq f.sig p.1 && (baHostPreCert.bound f.name == p.2)
      | none => false) = true := by
  t_kernel_rfl

private theorem find_pre_spec {l : List (SigEntry × Nat)}
    (hchk : l.all (fun p =>
      match baHostPreMod.fns.find? (fun f => f.name == p.1.1) with
      | some f => SigEntry.beq f.sig p.1 && (baHostPreCert.bound f.name == p.2)
      | none => false) = true)
    {p : SigEntry × Nat} (hp : p ∈ l) :
    ∃ f ∈ baHostPreMod.fns, f.sig = p.1 ∧ baHostPreCert.bound f.name = p.2 := by
  have h1 := List.all_eq_true.mp hchk p hp
  cases hf : baHostPreMod.fns.find? (fun f => f.name == p.1.1) with
  | none => rw [hf] at h1; simp at h1
  | some f =>
    rw [hf] at h1
    simp only [Bool.and_eq_true, beq_iff_eq] at h1
    exact ⟨f, List.mem_of_find?_eq_some hf, SigEntry.beq_iff_eq.mp h1.1, h1.2⟩

private theorem legalEnv_mono {Γ₁ Γ₂ : Env} (hle : Env.le Γ₁ Γ₂)
    (g : Sym) (as bs : List Ty) (xs : Tup Val as) (m : Mem 64) (Q : Post bs) (X : XPost)
    (h : legalEnv x64LegalTarget Γ₁ g as bs xs m Q X) :
    legalEnv x64LegalTarget Γ₂ g as bs xs m Q X := by
  rcases h with ⟨as₀, bs₀, ha, hb, xs₀, P₀, E₀, hxs, hQ, hX, hΓ⟩
  exact ⟨as₀, bs₀, ha, hb, xs₀, P₀, E₀, hxs, hQ, hX, hle g as₀ bs₀ xs₀ m P₀ E₀ hΓ⟩

private theorem host_pre_fnSpec_in_post (h : _root_.Host) (Γ : Env) (k_pre : Nat)
    (hc_pre : baHostPreCert.code.IsInfixAt h.prog k_pre) (hu : x64Target.LabelsUnique h)
    (hwpAll : ∀ f ∈ baNativeHostMod.fns, ∀ xs m Q X,
      Γ f.name f.as f.rs xs m Q X → Func.wp Γ f.body xs m Q X)
    {f : Fn} (hf : f ∈ baHostPreMod.fns) :
    x64Target.FnSpec h f.name
      (legalEnv x64LegalTarget (Env.ofModule baHostPostMod Γ) f.name
        (x64LegalTarget.legalSig f.as) (x64LegalTarget.legalSig f.rs))
      (baHostPreCert.bound f.name) 0 := by
  have hsp := (baHostPreCert.fnSpec h Γ k_pre hc_pre hu baHostPreMod_checkAcyclic baHostPreMod_wf
    (fun g hg => hwpAll g (baHostPre_mem_native hg))
    (fun _ hx => nomatch hx) ⟨(fun _ hx => nomatch hx), (fun _ hx => nomatch hx)⟩
    (fun _ hx => nomatch hx) hf).2
  refine Target.FnSpec.of_spec x64Target hsp ?_
  intro xs m Q X hleg
  rcases hleg with ⟨as₀, bs₀, ha, hb, xs₀, P₀, E₀, hxs, hQ, hX, hpost⟩
  have hnat : (f.name, as₀, bs₀) ∈ baNativeHostMod.sigs := (baHostPost_sigs_iff _).mp hpost.1
  have hfSig : (f.name, f.as, f.rs) ∈ baNativeHostMod.sigs :=
    List.mem_append_left _ (List.mem_map_of_mem (baHostPre_mem_native hf))
  obtain ⟨rfl, rfl⟩ := sig_unique_of_nodup baNativeHostMod_sigs_nodup hnat hfSig
  have hpreSig : (f.name, f.as, f.rs) ∈ baHostPreMod.sigs :=
    List.mem_append_left _ (List.mem_map_of_mem hf)
  exact ⟨f.as, f.rs, ha, hb, xs₀, P₀, E₀, hxs, hQ, hX, ⟨hpreSig, hpost.2⟩⟩

private theorem baNativeHost_guest_not_mem :
    "arisca_wasm_solve_aig" ∉ baNativeHostMod.fns.map Fn.name := by
  decide

private theorem baHostPost_guest_not_mem :
    "arisca_wasm_solve_aig" ∉ baHostPostMod.fns.map Fn.name := by
  decide

private theorem mp_sig_eq :
    CertH0Mp.f_mp.sig = ("ar_merge_products", [i64, i32], []) ∧
    CertH0Mp.f_mp.bnd = 336 := by
  constructor <;> t_kernel_rfl

private theorem host_mp_fnSpec_in_post (h : _root_.Host) (Γ : Env) (k_pre k_mp : Nat)
    (hc_pre : baHostPreCert.code.IsInfixAt h.prog k_pre)
    (hc_mp : CertH0Mp.f_mp.code.IsInfixAt h.prog k_mp)
    (hu : x64Target.LabelsUnique h)
    (hwpAll : ∀ f ∈ baNativeHostMod.fns, ∀ xs m Q X,
      Γ f.name f.as f.rs xs m Q X → Func.wp Γ f.body xs m Q X) :
    x64Target.FnSpec h "ar_merge_products"
      (legalEnv x64LegalTarget (Env.ofModule baHostPostMod Γ) "ar_merge_products" [i64, i32] [])
      336 0 := by
  have hwfMp : CertH0Mp.f_mp.flat.toFn.Wf := baNativeHostMod_wf _ mp_mem_native
  have hsigMp : CertH0Mp.f_mp.flat.toFn.sig ∈ baHostPostMod.sigs :=
    (baHostPost_sigs_iff _).mpr (List.mem_append_left _ (List.mem_map_of_mem mp_mem_native))
  have hiso : ∀ as bs xs m P E',
      Env.ofModule baHostPostMod Γ CertH0Mp.f_mp.flat.toFn.name as bs xs m P E' →
      as = CertH0Mp.f_mp.flat.toFn.as ∧ bs = CertH0Mp.f_mp.flat.toFn.rs := by
    intro as bs _ _ _ _ ⟨hs, _⟩
    exact sig_unique_of_nodup baHostPostMod_sigs_nodup hs hsigMp
  have hsound : ∀ xs m P E',
      Env.ofModule baHostPostMod Γ CertH0Mp.f_mp.flat.toFn.name
        CertH0Mp.f_mp.flat.toFn.as CertH0Mp.f_mp.flat.toFn.rs xs m P E' →
      Func.wp (Env.ofModule baHostPostMod Γ) CertH0Mp.f_mp.flat.toFn.body xs m P E' := by
    intro xs m P E' ⟨_, hΓ⟩
    have hwp0 := hwpAll _ mp_mem_native xs m P E' hΓ
    obtain ⟨pre, post, hsplit⟩ := List.mem_iff_append.mp mp_mem_native
    have hcalls := (baNativeHostMod_ok.fnsOk pre _ post hsplit).2.1
    refine wp_env_agree_of_callsOk
      (hwfMp Val (fun _ => Unit) Cont (fun _ => Unit) xs (Tup.units _))
      hcalls (fun g as bs hmem ys m' Q' X' hg => ⟨(baHostPost_sigs_iff _).mpr ?_, hg⟩) m hwp0
    rcases List.mem_append.mp hmem with hpre | hext
    · exact List.mem_append_left _
        (by rw [hsplit, List.map_append]; exact List.mem_append_left _ hpre)
    · exact List.mem_append_right _ hext
  have hextMp : ∀ p ∈ CertH0Mp.f_mp.extIn,
      x64Target.FnSpec h p.1.1
        (legalEnv x64LegalTarget (Env.ofModule baHostPostMod Γ) p.1.1 p.1.2.1 p.1.2.2) p.2 0 := by
    intro p hp
    obtain ⟨f, hf, hfsig, hfbnd⟩ := find_pre_spec mp_ext_check hp
    have hall : baHostPreMod.fns.all (fun fn =>
        x64LegalTarget.legalSig fn.as == fn.as &&
          x64LegalTarget.legalSig fn.rs == fn.rs) = true := by
      t_kernel_rfl
    have hleg := (Bool.and_eq_true _ _).mp (List.all_eq_true.mp hall f hf)
    have hsp := host_pre_fnSpec_in_post h Γ k_pre hc_pre hu hwpAll hf
    rw [beq_iff_eq.mp hleg.1, beq_iff_eq.mp hleg.2] at hsp
    have hp1 : p.1 = (f.name, f.as, f.rs) := hfsig.symm
    rcases p with ⟨⟨nm, as, rs⟩, bnd⟩
    simp only [Prod.mk.injEq] at hp1
    obtain ⟨rfl, rfl, rfl⟩ := hp1
    dsimp only at hfbnd
    rw [← hfbnd]
    exact hsp
  have hspMp := fnSpec_of_guestFnCert CertH0Mp.f_mp (Env.ofModule baHostPostMod Γ)
    h k_mp hc_mp hu hwfMp hiso hsound hextMp
  obtain ⟨hsigE, hbndE⟩ := mp_sig_eq
  rw [hsigE, hbndE] at hspMp
  exact hspMp

private theorem ext_fnSpec_of_guest (h : _root_.Host) (Γ : Env)
    (hguest : x64Target.FnSpec h "arisca_wasm_solve_aig" wasmI32x3GuestSpec 30720 0)
    (hrow : ∀ xs m Q X,
      Γ "arisca_wasm_solve_aig" [i64, i64, i32, i32, i32] [i32, i64, i32] xs m Q X →
      wasmI32x3GuestSpec xs m Q X) :
    x64Target.FnSpec h "arisca_wasm_solve_aig"
      (legalEnv x64LegalTarget (Env.ofModule baHostPostMod Γ)
        "arisca_wasm_solve_aig" [i64, i64, i32, i32, i32] [i32, i64, i32]) 30720 0 := by
  refine Target.FnSpec.of_spec x64Target hguest ?_
  rintro args m Q X ⟨as₀, bs₀, has₀, hbs₀, xs₀, P₀, E₀, hxs₀, hQ₀, _, ⟨hsig, hΓ⟩⟩
  have hsigNat : ("arisca_wasm_solve_aig", as₀, bs₀) ∈ baNativeHostMod.sigs :=
    (baHostPost_sigs_iff _).mp hsig
  have hsigGuest : ("arisca_wasm_solve_aig", [i64, i64, i32, i32, i32], [i32, i64, i32]) ∈
      baNativeHostMod.sigs :=
    List.mem_append_right _ List.mem_cons_self
  obtain ⟨rfl, rfl⟩ := sig_unique_of_nodup baNativeHostMod_sigs_nodup hsigNat hsigGuest
  have hasL : x64LegalTarget.legalSig [i64, i64, i32, i32, i32] = [i64, i64, i32, i32, i32] := rfl
  have hbsL : x64LegalTarget.legalSig [i32, i64, i32] = [i32, i64, i32] := rfl
  have hc_in := encodeTup_eq_cast_of_legalSig_eq hasL xs₀
  rw [hc_in, cast_cast, cast_eq] at hxs₀
  subst hxs₀
  rcases hrow xs₀ m P₀ E₀ hΓ with ⟨memBase, memLen, memCap, R, hinv, hpost⟩
  refine ⟨memBase, memLen, memCap, R, hinv, fun ys m' hwp => ?_⟩
  have hq := hQ₀ (cast (congrArg (Tup Val) hbsL.symm) ys) m' ⟨ys, ?_, hpost ys m' hwp⟩
  · simpa only [cast_cast, cast_eq] using hq
  · exact encodeTup_eq_cast_of_legalSig_eq hbsL ys

private theorem bvSolve_sig_mem_post :
    ("bv_solve_bytes_arisca_native", [i64, i64, i64, i64, i64, i64], [i64]) ∈
      baHostPostMod.sigs := by
  rw [Module.sigs]
  have hs : ("bv_solve_bytes_arisca_native", [i64, i64, i64, i64, i64, i64], [i64]) =
      bvSolveBytesAriscaNativeFn.sig := rfl
  rw [hs]
  exact List.mem_append_left _ (List.mem_map_of_mem bvSolve_mem_post)

private theorem host_post_bv_fnSpec (h : _root_.Host) (Γ : Env)
    (hc : shippedAriscaX64Code.IsInfixAt h.prog 0) (hu : x64Target.LabelsUnique h)
    (hwpAll : ∀ f ∈ baNativeHostMod.fns, ∀ xs m Q X,
      Γ f.name f.as f.rs xs m Q X → Func.wp Γ f.body xs m Q X)
    (hrow : ∀ xs m Q X,
      Γ "arisca_wasm_solve_aig" [i64, i64, i32, i32, i32] [i32, i64, i32] xs m Q X →
      wasmI32x3GuestSpec xs m Q X) :
    x64Target.Defined h "bv_solve_bytes_arisca_native" ∧
      x64Target.FnSpec h "bv_solve_bytes_arisca_native"
        (fun xs m Q X =>
          Γ "bv_solve_bytes_arisca_native" [i64, i64, i64, i64, i64, i64] [i64] xs m Q
            (fun g cs ys m' =>
              X g (x64LegalTarget.legalSig cs) (encodeTup x64LegalTarget cs ys) m'))
        (baHostPostCert.bound "bv_solve_bytes_arisca_native") 0 := by
  have hsp1 := List.IsInfixAt.append hc
  have hsp2 := List.IsInfixAt.append hsp1.2
  have hsp3 := List.IsInfixAt.append hsp2.2
  have hc_g : GuestAll.guestX64Code.IsInfixAt h.prog 0 := hsp1.1
  have hc_pre := hsp2.1
  have hc_mp := hsp3.1
  have hc_post := hsp3.2
  have hguest := GuestAll.guestX64_wasm_fnSpec h 0 hc_g hu
  have hmp := host_mp_fnSpec_in_post h Γ _ _ hc_pre hc_mp hu hwpAll
  have hguestPost := ext_fnSpec_of_guest h Γ hguest hrow
  have hextPost : ∀ p ∈ baHostPostExt,
      x64Target.FnSpec h p.1.1
        (legalEnv x64LegalTarget (Env.ofModule baHostPostMod Γ) p.1.1 p.1.2.1 p.1.2.2) p.2 0 := by
    intro p hp
    dsimp only [baHostPostExt] at hp
    rcases List.mem_cons.mp hp with rfl | hp1
    · exact hmp
    · rcases List.mem_append.mp hp1 with hpre | hgw
      · obtain ⟨f, hf, hfsig, hfbnd⟩ := find_pre_spec pre_ext_check hpre
        have hall : baHostPreMod.fns.all (fun fn =>
            x64LegalTarget.legalSig fn.as == fn.as &&
              x64LegalTarget.legalSig fn.rs == fn.rs) = true := by
          t_kernel_rfl
        have hleg := Bool.and_eq_true _ _ |>.mp (List.all_eq_true.mp hall f hf)
        have hsp := host_pre_fnSpec_in_post h Γ _ hc_pre hu hwpAll hf
        rw [beq_iff_eq.mp hleg.1, beq_iff_eq.mp hleg.2] at hsp
        rcases p with ⟨⟨nm, as, rs⟩, bnd⟩
        have hp1' : (nm, as, rs) = (f.name, f.as, f.rs) := hfsig.symm
        simp only [Prod.mk.injEq] at hp1'
        obtain ⟨rfl, rfl, rfl⟩ := hp1'
        dsimp only at hfbnd
        rw [← hfbnd]
        exact hsp
      · simp only [List.mem_singleton] at hgw
        subst hgw
        exact hguestPost
  have ⟨hDef, hBv⟩ := baHostPostCert.fnSpec h Γ _ hc_post hu baHostPostMod_checkAcyclic
    baHostPostMod_wf (fun f hf => hwpAll f (baHostPost_mem_native hf))
    hextPost baHostPostExt_unique (fun _ hx => nomatch hx) bvSolve_mem_post
  rw [bvSolveBytesAriscaNativeFn_name] at hDef hBv
  rw [bvSolveBytesAriscaNativeFn_as, bvSolveBytesAriscaNativeFn_rs] at hBv
  have h64 : x64LegalTarget.legalSig [i64] = [i64] := rfl
  have h64_6 : x64LegalTarget.legalSig [i64, i64, i64, i64, i64, i64] =
      [i64, i64, i64, i64, i64, i64] := rfl
  exact ⟨hDef, fnSpec_of_legalEnv_legalSig_eq h64_6 h64 bvSolve_sig_mem_post hBv⟩

private def hostBodyEnv : Env :=
  fun g as bs xs m Q X =>
    shippedAriscaWasmUnit.env g as bs xs m Q X ∨
    ∃ body : Func as bs, (⟨g, as, bs, body⟩ : Fn) ∈ baNativeHostMod.fns ∧
      Func.wp shippedAriscaWasmUnit.env body xs m Q X

private theorem guestOrig_native_not_mem :
    "bv_solve_bytes_arisca_native" ∉ guestTopoOrigMod.fns.map Fn.name := by
  intro hmem
  have hdisj := guestTopoOrigMod_disj_host "bv_solve_bytes_arisca_native"
    (List.mem_map.mpr ⟨bvSolveBytesAriscaNativeFn, bvSolveBytesAriscaNativeFn_mem,
      bvSolveBytesAriscaNativeFn_name⟩)
  exact hdisj (by simpa [Module.names, guestTopoOrigMod] using hmem)

private theorem hostBodyEnv_guest_to_i32x3 {xs : Tup Val [i64, i64, i32, i32, i32]}
    {m : Mem 64} {Q : Post [i32, i64, i32]} {X : XPost}
    (h : hostBodyEnv "arisca_wasm_solve_aig" [i64, i64, i32, i32, i32] [i32, i64, i32] xs m Q X) :
    wasmI32x3GuestSpec xs m Q X := by
  rcases h with hU | ⟨body, hmem, _⟩
  · rcases hU with ⟨_, hWasm⟩ | ⟨hsig, _⟩
    · exact wasmSandboxEnvAny_to_i32x3 hWasm
    · obtain ⟨f, hf, hfsig⟩ := List.mem_map.mp hsig
      have hnm : f.name = "arisca_wasm_solve_aig" := congrArg Prod.fst hfsig
      exact False.elim (baNativeHost_guest_not_mem (hnm ▸ List.mem_map_of_mem hf))
  · exact False.elim (baNativeHost_guest_not_mem
      (List.mem_map.mpr ⟨⟨"arisca_wasm_solve_aig", _, _, body⟩, hmem, rfl⟩))

private theorem hostBodyEnv_wpAll :
    ∀ f ∈ baNativeHostMod.fns, ∀ xs m Q X,
      hostBodyEnv f.name f.as f.rs xs m Q X → Func.wp hostBodyEnv f.body xs m Q X := by
  intro f hf xs m Q X hsp
  have hle : ∀ g as bs ys m' P E,
      shippedAriscaWasmUnit.env g as bs ys m' P E → hostBodyEnv g as bs ys m' P E :=
    fun _ _ _ _ _ _ _ h => Or.inl h
  rcases hsp with hU | ⟨body, hmem, hwp⟩
  · have hfU : f ∈ shippedAriscaWasmUnit.mod.fns := List.mem_append_right _ hf
    obtain ⟨pre, post, hsplit⟩ := List.mem_iff_append.mp hfU
    exact wp_env_mono hle _ m
      ((shippedAriscaWasmUnit.modOk.fnsOk pre f post hsplit).2.2 xs m Q X hU)
  · have hnd : (baNativeHostMod.fns.map Fn.name).Nodup :=
      (List.nodup_append.mp baNativeHostMod_ok.nodup).1
    have heq := fn_eq_of_mem_nodup hnd hmem hf rfl
    rcases f with ⟨nm, as, rs, bd⟩
    simp only [Fn.mk.injEq, true_and, heq_eq_eq] at heq
    rw [← heq]
    exact wp_env_mono hle _ m hwp

private theorem env_ofTable_not_mem {tbl : List SpecEntry} {f : Sym}
    (hf : f ∉ tbl.map SpecEntry.name) {as bs xs m Q X} :
    Env.ofTable tbl f as bs xs m Q X → False := by
  induction tbl with
  | nil => exact False.elim
  | cons _ _ ih =>
    simp only [List.map_cons, List.mem_cons, not_or] at hf
    intro h
    rcases h with ⟨h', _⟩ | ⟨_, hrest⟩
    · exact absurd h'.1.symm hf.1
    · exact ih hf.2 hrest

private theorem env_ofTable_inv {tbl : List SpecEntry} {e : SpecEntry}
    (he : e ∈ tbl) (hnd : (tbl.map SpecEntry.name).Nodup)
    {as bs : List Ty} {xs : Tup Val as} {m : Mem 64} {Q : Post bs} {X : XPost}
    (h : Env.ofTable tbl e.name as bs xs m Q X) :
    ∃ (ha : e.as = as) (hb : e.rs = bs), e.cast ha hb xs m Q X := by
  induction tbl with
  | nil => nomatch he
  | cons _ _ ih =>
    rw [List.map_cons, List.nodup_cons] at hnd
    rcases List.mem_cons.mp he with rfl | hmem
    · rcases h with ⟨⟨_, ha, hb⟩, hc⟩ | ⟨_, hrest⟩
      · exact ⟨ha, hb, hc⟩
      · exact False.elim (env_ofTable_not_mem hnd.1 hrest)
    · rcases h with ⟨⟨hn, _, _⟩, _⟩ | ⟨_, hrest⟩
      · exact absurd (hn ▸ List.mem_map_of_mem hmem) hnd.1
      · exact ih hmem hnd.2 hrest

/-- Closed SysV x86-64 `Defined` + `FnSpec` for `"bv_solve_bytes_arisca_native"` against
`bvSolveBytesAriscaNativeSpec` on any host containing `shippedAriscaX64Code`. -/
theorem shippedAriscaX64_bv_arisca_native_fnSpec [hh : _root_.Host]
    (hc : shippedAriscaX64Code.IsInfixAt _root_.Host.prog 0)
    (hu : x64Target.LabelsUnique hh) :
    x64Target.Defined hh "bv_solve_bytes_arisca_native" ∧
      x64Target.FnSpec hh "bv_solve_bytes_arisca_native" bvSolveBytesAriscaNativeSpec
        (baHostPostCert.bound "bv_solve_bytes_arisca_native") 0 := by
  have hrow : ∀ xs m Q X,
      baNativeEnv "arisca_wasm_solve_aig" [i64, i64, i32, i32, i32] [i32, i64, i32] xs m Q X →
        wasmI32x3GuestSpec xs m Q X := by
    intro xs m Q X h
    have hinv : ∃ (ha : [i64, i64, i32, i32, i32] = [i64, i64, i32, i32, i32])
        (hb : [i32, i64, i32] = [i32, i64, i32]),
        (fullSpecTable[47]'(by decide)).cast ha hb xs m Q X := by
      have h1 : Env.ofTable baNativeSpecTable (fullSpecTable[47]'(by decide)).name
          [i64, i64, i32, i32, i32] [i32, i64, i32] xs m Q X := h
      exact ⟨rfl, rfl, by
        have hmem := List.mem_of_getElem? (i := 115) (l := baNativeSpecTable) rfl
        have := env_ofTable_inv hmem baNativeSpecTable_nodup h1
        rcases this with ⟨ha, hb, hc'⟩
        have ha' : ha = rfl := Subsingleton.elim _ _
        have hb' : hb = rfl := Subsingleton.elim _ _
        subst ha'; subst hb'
        exact hc'⟩
    rcases hinv with ⟨_, _, hcast⟩
    exact hcast
  have hwpAll : ∀ f ∈ baNativeHostMod.fns, ∀ xs m Q X,
      baNativeEnv f.name f.as f.rs xs m Q X → Func.wp baNativeEnv f.body xs m Q X := by
    intro f hf xs m Q X hsp'
    obtain ⟨pre, post, hsplit⟩ := List.mem_iff_append.mp hf
    exact (baNativeHostMod_ok.fnsOk pre f post hsplit).2.2 xs m Q X hsp'
  obtain ⟨hDef, hsrc⟩ := host_post_bv_fnSpec hh baNativeEnv hc hu hwpAll hrow
  refine ⟨hDef, Target.FnSpec.of_spec x64Target hsrc ?_⟩
  intro xs m Q X hspec
  exact baNativeEnv_noExit _ _ _ _ _ _ _ _
    (baNativeEnv_row_at 114 bvSolveBytesAriscaNativeEntry rfl (fun _ _ _ _ h => h)
      xs m Q X hspec)

/-- Closed SysV x86-64 `FnSpec` for `shippedAriscaWasmUnit.nativeSpec` on any host containing
`shippedAriscaX64Code` — bridges directly into `Amd64.Native.spec_of_nativeFnSpec` and
host-free `Realization byteSem shippedAriscaWasmUnit`. -/
theorem shippedAriscaX64_unit_fnSpec (h : _root_.Host)
    (hc : shippedAriscaX64Code.IsInfixAt h.prog 0) (hu : x64Target.LabelsUnique h)
    (l : List NativeArg) :
    x64Target.FnSpec h "bv_solve_bytes_arisca_native"
      (shippedAriscaWasmUnit.nativeSpec "bv_solve_bytes_arisca_native" l)
      (baHostPostCert.bound "bv_solve_bytes_arisca_native") 0 := by
  by_cases hSig : nativeSig l = [i64, i64, i64, i64, i64, i64]
  · have hsrc := (host_post_bv_fnSpec h hostBodyEnv hc hu hostBodyEnv_wpAll
      (fun _ _ _ _ h' => hostBodyEnv_guest_to_i32x3 h')).2
    have hsrc' : x64Target.FnSpec h "bv_solve_bytes_arisca_native"
        (fun xs m Q X => hostBodyEnv "bv_solve_bytes_arisca_native" (nativeSig l) [i64] xs m Q
          (fun g cs ys m' => X g (x64LegalTarget.legalSig cs)
            (encodeTup x64LegalTarget cs ys) m'))
        (baHostPostCert.bound "bv_solve_bytes_arisca_native") 0 := by
      rw [hSig]
      exact hsrc
    refine Target.FnSpec.of_spec x64Target hsrc' ?_
    intro xs m Q X ⟨body, hmemU, hwp⟩
    have hmemHost : (⟨"bv_solve_bytes_arisca_native", nativeSig l, [i64], body⟩ : Fn) ∈
        baNativeHostMod.fns := by
      rcases List.mem_append.mp hmemU with hG | hH
      · exact False.elim (guestOrig_native_not_mem
          (List.mem_map.mpr ⟨⟨"bv_solve_bytes_arisca_native", nativeSig l, [i64], body⟩, hG, rfl⟩))
      · exact hH
    exact Or.inr ⟨body, hmemHost,
      wp_mono (fun _ _ hq => hq) (fun _ _ _ _ hx => False.elim hx) _ m hwp⟩
  · intro xs m Q X ⟨body, hmemU, _⟩
    have hnd : (shippedAriscaWasmUnit.mod.fns.map Fn.name).Nodup :=
      (List.nodup_append.mp shippedAriscaWasmUnit.modOk.nodup).1
    have hmemNat : bvSolveBytesAriscaNativeFn ∈ shippedAriscaWasmUnit.mod.fns :=
      List.mem_append_right _ bvSolveBytesAriscaNativeFn_mem
    have heq := fn_eq_of_mem_nodup hnd hmemU hmemNat rfl
    have has : nativeSig l = [i64, i64, i64, i64, i64, i64] :=
      (congrArg Fn.as heq).trans bvSolveBytesAriscaNativeFn_as
    exact False.elim (hSig has)

end LeanQbe.T.Amd64.BitblastAriscaNativeCert
