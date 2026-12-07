module

public import LeanQbe.T.Wasm.SafetySeq
public import LeanQbe.T.Wasm.SafetyAcyclic

/-!
# Module-Level Soundness (`ModuleSccOk`, `Env.semScc`, `ModuleOk`) (`LeanQbe.T.Wasm.SafetyModule`)

Derives universal module-level safety and host-memory preservation (`lowerModule_state_*`,
`lowerModule_moduleSccOk`, `lowerModule_semScc`, `lowerModule_moduleOk`,
`wasm_preserves_host_mem`, and `strict = true` acyclic `lowerModule_*_acyclic_moduleSccOk_strict`).
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Wasm

open LeanQbe.T LeanQbe.T.LinkScc

/-- Helper: when `m.funcs.map WFunc.name` is `Nodup`, any two functions with the same name are
identical. -/
private theorem func_eq_of_namesNodup {fs : List WFunc} (hnd : (fs.map WFunc.name).Nodup)
    {f₁ f₂ : WFunc} (h1 : f₁ ∈ fs) (h2 : f₂ ∈ fs) (heq : f₁.name = f₂.name) : f₁ = f₂ := by
  induction fs with
  | nil => cases h1
  | cons _ _ ih =>
    simp only [List.map_cons, List.nodup_cons, List.mem_map, not_exists, not_and] at hnd
    rcases List.mem_cons.mp h1 with rfl | h1' <;> rcases List.mem_cons.mp h2 with rfl | h2'
    · rfl
    · exact absurd heq.symm (hnd.1 f₂ h2')
    · exact absurd heq (hnd.1 f₁ h1')
    · exact ih hnd.2 h1' h2'

private theorem wasmSandboxStateEnv_callee (m : WModule) (callee : WFunc) (hmem : callee ∈ m.funcs)
    (ft : WFuncTy) (hft : m.types[callee.typeIdx]? = some ft)
    {vmCtx memBase curLen memCap auxBase f' : BitVec 64}
    {args : Tup Val (ft.params.map WValTy.toTy)} {mem' : Mem 64} {R : Mem 64 → Prop}
    (hm' : WasmStateMemInv m.memory.isSome (decide (0 < m.auxBytes)) vmCtx memBase curLen memCap
      auxBase m.auxBytes R mem') :
    WasmSandboxStateEnv m f'.toNat callee.name (wasmAbiParams ft) (wasmAbiResults ft)
      (vmCtx, f', args) mem'
      (WasmStatePost m.memory.isSome (decide (0 < m.auxBytes)) vmCtx memBase curLen memCap auxBase
        f' m.auxBytes ft.results R)
      (fun _ _ _ _ => False) := by
  have hftEq : ft = (m.types[callee.typeIdx]?).getD {} := by simp [hft]
  subst hftEq
  exact ⟨callee, hmem, rfl, rfl, rfl, Nat.le_refl _, memBase, curLen, memCap, auxBase, R, hm',
    fun _ _ h => h⟩

private theorem wasmSandboxEnv_callee (m : WModule) (callee : WFunc) (hmem : callee ∈ m.funcs)
    (ft : WFuncTy) (hft : m.types[callee.typeIdx]? = some ft)
    {vmCtx memBase curLen memCap f' : BitVec 64} {args : Tup Val (ft.params.map WValTy.toTy)}
    {mem' : Mem 64} {R : Mem 64 → Prop}
    (hm' : WasmMemInv m.memory.isSome vmCtx memBase curLen memCap R mem') :
    WasmSandboxEnv m f'.toNat callee.name (wasmAbiParams ft) (wasmAbiResults ft)
      (vmCtx, f', args) mem' (WasmPost m.memory.isSome vmCtx memBase curLen memCap f' ft.results R)
      (fun _ _ _ _ => False) := by
  have hftEq : ft = (m.types[callee.typeIdx]?).getD {} := by simp [hft]
  subst hftEq; exact ⟨callee, hmem, rfl, rfl, rfl, Nat.le_refl _, memBase, curLen, memCap, R, hm',
    fun _ _ h => h⟩

private theorem wasmSandboxStateEnv_wp {m : WModule} (hnd : (m.funcs.map WFunc.name).Nodup)
    (hauxLe : m.auxBytes ≤ 2 ^ 32) {Γ : Env} {i : Nat} {f : WFunc} (hf : f ∈ m.funcs)
    {xs : Tup Val (wasmAbiParams ((m.types[f.typeIdx]?).getD {}))} {mem : Mem 64}
    {Q : Post (wasmAbiResults ((m.types[f.typeIdx]?).getD {}))} {X : XPost}
    (hspec : WasmSandboxStateEnv m i f.name (wasmAbiParams ((m.types[f.typeIdx]?).getD {}))
      (wasmAbiResults ((m.types[f.typeIdx]?).getD {})) xs mem Q X)
    (hcal : ∀ memBase curLen memCap auxBase R, xs.2.1.toNat ≤ i →
      WasmStateMemInv m.memory.isSome (decide (0 < m.auxBytes)) xs.1 memBase curLen memCap auxBase
        m.auxBytes R mem →
      WasmCalleeEnvOk Γ m.funcs m.types m.memory.isSome xs.1 memBase memCap xs.2.1
        (wasmStateFrame (decide (0 < m.auxBytes)) xs.1 auxBase m.auxBytes R)) :
    Func.wp Γ (lowerFn m f).body xs mem Q X := by
  rcases hspec with ⟨f', hf', ha, hb, heq, hfuel, memBase, curLen, memCap, auxBase, R, hm, hpost⟩
  cases func_eq_of_namesNodup hnd hf hf' heq
  have hba : ha = rfl := Subsingleton.elim _ _; have hbb : hb = rfl := Subsingleton.elim _ _
  subst hba; subst hbb; dsimp only at hfuel hm hpost
  exact wp_mono hpost (fun _ _ _ _ h => h) _ mem
    (lowerFuncBody_state_wp m f _ hauxLe hm (hcal memBase curLen memCap auxBase R hfuel hm)
      (X := X))

private theorem wasmSandboxEnv_wp {m : WModule} (hnd : (m.funcs.map WFunc.name).Nodup)
    (haux : m.auxBytes = 0) {Γ : Env} {i : Nat} {f : WFunc} (hf : f ∈ m.funcs)
    {xs : Tup Val (wasmAbiParams ((m.types[f.typeIdx]?).getD {}))} {mem : Mem 64}
    {Q : Post (wasmAbiResults ((m.types[f.typeIdx]?).getD {}))} {X : XPost}
    (hspec : WasmSandboxEnv m i f.name (wasmAbiParams ((m.types[f.typeIdx]?).getD {}))
      (wasmAbiResults ((m.types[f.typeIdx]?).getD {})) xs mem Q X)
    (hcal : ∀ memBase curLen memCap R, xs.2.1.toNat ≤ i →
      WasmMemInv m.memory.isSome xs.1 memBase curLen memCap R mem →
      WasmCalleeEnvOk Γ m.funcs m.types m.memory.isSome xs.1 memBase memCap xs.2.1 R) :
    Func.wp Γ (lowerFn m f).body xs mem Q X := by
  rcases hspec with ⟨f', hf', ha, hb, heq, hfuel, memBase, curLen, memCap, R, hm, hpost⟩
  cases func_eq_of_namesNodup hnd hf hf' heq
  have hba : ha = rfl := Subsingleton.elim _ _; have hbb : hb = rfl := Subsingleton.elim _ _
  subst hba; subst hbb; dsimp only at hfuel hm hpost
  exact wp_mono hpost (fun _ _ _ _ h => h) _ mem
    (lowerFuncBody_wp m f _ haux hm (hcal memBase curLen memCap R hfuel hm) (X := X))

/-- Universal state-general `ModuleSccOk` theorem under depth-decoupled `wasmLexRecIdx`: works
for ALL validated Wasm modules (both `auxBytes = 0` and isolated auxiliary buffer `auxBytes > 0`).
-/
theorem lowerModule_state_moduleSccOk {m : WModule} (hv : validateModule m = true) (Γext : Env) :
    ModuleSccOk wasmLexRecIdx (WasmSandboxStateLexEnv m) Γext false (lowerModule m) := by
  have hnd := lowerModule_namesNodup hv
  have hauxLe := (validateModule_elim hv).2.2.2.2.1
  have hfnd : (m.funcs.map WFunc.name).Nodup := by
    simpa [Module.namesNodup, Module.names, lowerModule, Function.comp_def, lowerFn] using hnd
  refine ⟨hnd, fun fn hfn => ?_⟩; obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hfn
  refine ⟨lowerFuncBody_wf m f _, lowerFn_callsOk m f, fun i xs mem Q X hspec =>
    wasmSandboxStateEnv_wp hfnd hauxLe hf hspec
      fun _ _ _ _ _ hfuel _ _ callee ft hc hft _ f' _ m' hlt hm' => ?_⟩
  have hcmem := List.mem_of_getElem? hc
  have hsig :
      (callee.name, wasmAbiParams ft, wasmAbiResults ft) ∈ (lowerModule m).fns.map Fn.sig := by
    have hm2 : (lowerFn m callee).sig ∈ (lowerModule m).fns.map Fn.sig :=
      List.mem_map.mpr ⟨_, List.mem_map.mpr ⟨_, hcmem, rfl⟩, rfl⟩
    simp only [Fn.sig, lowerFn, hft, Option.getD_some] at hm2; exact hm2
  exact Or.inl ⟨hsig, (i.1, f'.toNat), Prod.Lex.right _ (Nat.lt_of_lt_of_le hlt hfuel), Or.inl rfl,
    wasmSandboxStateEnv_callee m callee hcmem ft hft hm'⟩

/-- Universal state-general `Env.semScc` soundness theorem. -/
theorem lowerModule_state_semScc {m : WModule} (hv : validateModule m = true) (Γext : Env) :
    ∀ i, Env.le (Env.restrict (WasmSandboxStateEnv m i) ((lowerModule m).fns.map Fn.sig))
      (Env.semScc (lowerModule m) Γext) :=
  fun i => moduleSccOk_le_semScc (lowerModule_state_moduleSccOk hv Γext) (0, i)

/-- Universal state-general acyclic `ModuleOk` theorem. -/
theorem lowerModule_state_moduleOk {m : WModule} (hv : validateModule m = true)
    (hacyc : (lowerModule m).checkAcyclic = true) :
    ModuleOk (WasmSandboxStateEnvAny m) (lowerModule m) := by
  have hfnd := (validateModule_elim hv).1
  have hauxLe := (validateModule_elim hv).2.2.2.2.1
  refine Module.moduleOk_of_checkAcyclic hacyc (lowerModule_wf m) fun fn hfn xs mem Q X hspec => ?_
  obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hfn; rcases hspec with ⟨i, hi⟩
  exact wasmSandboxStateEnv_wp hfnd hauxLe hf hi
    fun _ _ _ _ _ _ _ _ callee ft hc hft _ f' _ m' _ hm' =>
      ⟨f'.toNat, wasmSandboxStateEnv_callee m callee (List.mem_of_getElem? hc) ft hft hm'⟩

/-- Universal `wasm_preserves_host_mem_state`: preserves arbitrary host frame `R` (outside
`vmCtx`, linear memory `[memBase, memBase + memCap)`, and isolated auxiliary buffer
`[auxBase, auxBase + auxBytes)` when `0 < m.auxBytes`) for EVERY validated Wasm module. -/
theorem wasm_preserves_host_mem_state {m : WModule} (hv : validateModule m = true)
    (Γext : Env) {f : WFunc} (hf : f ∈ m.funcs)
    (vmCtx memBase memLen memCap auxBase fuel : BitVec 64)
    (args : Tup Val (((m.types[f.typeIdx]?).getD {}).params.map WValTy.toTy))
    {R : Mem 64 → Prop} {mem : Mem 64}
    (hmem : WasmStateMemInv m.memory.isSome (decide (0 < m.auxBytes)) vmCtx memBase memLen memCap
      auxBase m.auxBytes R mem)
    (Q : Post (wasmAbiResults ((m.types[f.typeIdx]?).getD {}))) (X : XPost)
    (hpost : ∀ ys mem', WasmStatePost m.memory.isSome (decide (0 < m.auxBytes)) vmCtx memBase memLen
      memCap auxBase fuel m.auxBytes ((m.types[f.typeIdx]?).getD {}).results R ys mem' →
      Q ys mem') :
    Env.semScc (lowerModule m) Γext f.name
      (wasmAbiParams ((m.types[f.typeIdx]?).getD {}))
      (wasmAbiResults ((m.types[f.typeIdx]?).getD {})) (vmCtx, fuel, args) mem Q X :=
  lowerModule_state_semScc hv Γext fuel.toNat _ _ _ _ _ _ _
    ⟨List.mem_map.mpr ⟨lowerFn m f, List.mem_map.mpr ⟨f, hf, rfl⟩, rfl⟩,
     ⟨f, hf, rfl, rfl, rfl, Nat.le_refl _, memBase, memLen, memCap, auxBase, R, hmem, hpost⟩⟩

/-- Universal `ModuleSccOk` theorem (`auxBytes = 0`): EVERY validated Wasm module with
`m.auxBytes = 0` satisfies `ModuleSccOk` under depth-decoupled `wasmLexRecIdx` and
`WasmSandboxLexEnv m`. -/
theorem lowerModule_moduleSccOk {m : WModule} (hv : validateModule m = true)
    (haux : m.auxBytes = 0) (Γext : Env) :
    ModuleSccOk wasmLexRecIdx (WasmSandboxLexEnv m) Γext false (lowerModule m) := by
  have hnd := lowerModule_namesNodup hv
  have hfnd : (m.funcs.map WFunc.name).Nodup := by
    simpa [Module.namesNodup, Module.names, lowerModule, Function.comp_def, lowerFn] using hnd
  refine ⟨hnd, fun fn hfn => ?_⟩; obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hfn
  refine ⟨lowerFuncBody_wf m f _, lowerFn_callsOk m f, fun i xs mem Q X hspec =>
    wasmSandboxEnv_wp hfnd haux hf hspec
      fun _ _ _ _ hfuel _ _ callee ft hc hft _ f' _ m' hlt hm' => ?_⟩
  have hcmem := List.mem_of_getElem? hc
  have hsig :
      (callee.name, wasmAbiParams ft, wasmAbiResults ft) ∈ (lowerModule m).fns.map Fn.sig := by
    have hm2 : (lowerFn m callee).sig ∈ (lowerModule m).fns.map Fn.sig :=
      List.mem_map.mpr ⟨_, List.mem_map.mpr ⟨_, hcmem, rfl⟩, rfl⟩
    simp only [Fn.sig, lowerFn, hft, Option.getD_some] at hm2; exact hm2
  exact Or.inl ⟨hsig, (i.1, f'.toNat), Prod.Lex.right _ (Nat.lt_of_lt_of_le hlt hfuel), Or.inl rfl,
    wasmSandboxEnv_callee m callee hcmem ft hft hm'⟩

/-- Universal `Env.semScc` soundness theorem (`auxBytes = 0`): ANY validated Wasm module `m`
with `m.auxBytes = 0` embeds `WasmSandboxEnv m` into `Env.semScc (lowerModule m) Γext`. -/
theorem lowerModule_semScc {m : WModule} (hv : validateModule m = true)
    (haux : m.auxBytes = 0) (Γext : Env) :
    ∀ i, Env.le (Env.restrict (WasmSandboxEnv m i) ((lowerModule m).fns.map Fn.sig))
      (Env.semScc (lowerModule m) Γext) :=
  fun i => moduleSccOk_le_semScc (lowerModule_moduleSccOk hv haux Γext) (0, i)

/-- Acyclic `ModuleOk` theorem (`auxBytes = 0`). -/
theorem lowerModule_moduleOk {m : WModule} (hv : validateModule m = true)
    (haux : m.auxBytes = 0) (hacyc : (lowerModule m).checkAcyclic = true) :
    ModuleOk (WasmSandboxEnvAny m) (lowerModule m) := by
  have hfnd := (validateModule_elim hv).1
  refine Module.moduleOk_of_checkAcyclic hacyc (lowerModule_wf m) fun fn hfn xs mem Q X hspec => ?_
  obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hfn; rcases hspec with ⟨i, hi⟩
  exact wasmSandboxEnv_wp hfnd haux hf hi fun _ _ _ _ _ _ _ callee ft hc hft _ f' _ m' _ hm' =>
    ⟨f'.toNat, wasmSandboxEnv_callee m callee (List.mem_of_getElem? hc) ft hft hm'⟩

/-- Primary user-facing theorem (`auxBytes = 0`): ANY validated Wasm module with `m.auxBytes = 0`
preserves arbitrary host memory `R` outside the 24-byte `vmCtx` + backing guest region. -/
theorem wasm_preserves_host_mem {m : WModule} (hv : validateModule m = true)
    (haux : m.auxBytes = 0) (Γext : Env) {f : WFunc} (hf : f ∈ m.funcs)
    (vmCtx memBase memLen memCap fuel : BitVec 64)
    (args : Tup Val (((m.types[f.typeIdx]?).getD {}).params.map WValTy.toTy))
    {R : Mem 64 → Prop} {mem : Mem 64}
    (hmem : WasmMemInv m.memory.isSome vmCtx memBase memLen memCap R mem)
    (Q : Post (wasmAbiResults ((m.types[f.typeIdx]?).getD {}))) (X : XPost)
    (hpost : ∀ ys mem', WasmPost m.memory.isSome vmCtx memBase memLen memCap fuel
      ((m.types[f.typeIdx]?).getD {}).results R ys mem' → Q ys mem') :
    Env.semScc (lowerModule m) Γext f.name
      (wasmAbiParams ((m.types[f.typeIdx]?).getD {}))
      (wasmAbiResults ((m.types[f.typeIdx]?).getD {})) (vmCtx, fuel, args) mem Q X :=
  lowerModule_semScc hv haux Γext fuel.toNat _ _ _ _ _ _ _
    ⟨List.mem_map.mpr ⟨lowerFn m f, List.mem_map.mpr ⟨f, hf, rfl⟩, rfl⟩,
     ⟨f, hf, rfl, rfl, rfl, Nat.le_refl _, memBase, memLen, memCap, R, hmem, hpost⟩⟩

/-- Positional index of function `nm` in `fs` (0-based; `0` if absent). -/
@[expose] def wasmFnIdxAux (nm : Sym) : List WFunc → Nat
  | [] => 0
  | f :: rest => if f.name == nm then 0 else 1 + wasmFnIdxAux nm rest

/-- Positional index of function `nm` in `m.funcs` (0-based; `0` if absent). -/
@[expose] def wasmFnIdx (m : WModule) (nm : Sym) : Nat :=
  wasmFnIdxAux nm m.funcs

private theorem wasmFnIdxAux_getElem? :
    ∀ (fs : List WFunc) (_hnd : (fs.map WFunc.name).Nodup) {k : Nat} {f : WFunc},
      fs[k]? = some f → wasmFnIdxAux f.name fs = k
  | [], _, _, _, hk => by cases hk
  | g :: _, _, 0, f, hk => by
    cases hk; simp [wasmFnIdxAux]
  | g :: gs, hnd, k + 1, f, hk => by
    simp only [List.map_cons, List.nodup_cons, List.mem_map, not_exists, not_and] at hnd
    have hne : (g.name == f.name) = false :=
      beq_false_of_ne fun heq => hnd.1 f (List.mem_of_getElem? hk) heq.symm
    simp only [wasmFnIdxAux, hne, Bool.false_eq_true, ↓reduceIte,
      wasmFnIdxAux_getElem? gs hnd.2 hk]
    omega

/-- Depth-decoupled `strict = true` `ModuleSccOk` theorem for callee-first acyclic modules
(`wasmAcyclic m = true`): stacks `idx.depth (k, fuel) = k` are bounded by `#funcs` rather than
execution `fuel` (`Prod.snd`). Works for arbitrary `m.auxBytes ≤ 2^32`. -/
theorem lowerModule_state_acyclic_moduleSccOk_strict {m : WModule}
    (hv : validateModule m = true) (hacyc : wasmAcyclic m = true) (Γext : Env) :
    ModuleSccOk wasmLexRecIdx (WasmStateDepthLexEnv (wasmFnIdx m) m) Γext true
      (lowerModule m) := by
  have hnd := lowerModule_namesNodup hv
  have hauxLe := (validateModule_elim hv).2.2.2.2.1
  have hfnd : (m.funcs.map WFunc.name).Nodup := by
    simpa [Module.namesNodup, Module.names, lowerModule, Function.comp_def, lowerFn] using hnd
  refine ⟨hnd, fun fn hfn => ?_⟩; obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hfn
  refine ⟨lowerFuncBody_wf m f _, lowerFn_callsOk m f, fun i xs mem Q X hspec => ?_⟩
  rcases hspec with ⟨hrank, f', hf', ha, hb, heq, hfuel, memBase, curLen, memCap, auxBase, R,
    hm, hpost⟩
  cases func_eq_of_namesNodup hfnd hf hf' heq
  have hba : ha = rfl := Subsingleton.elim _ _; have hbb : hb = rfl := Subsingleton.elim _ _
  subst hba; subst hbb; dsimp only at hrank hfuel hm hpost
  obtain ⟨k, hkf⟩ := List.mem_iff_getElem?.mp hf
  have hidx : wasmFnIdx m f.name = k := wasmFnIdxAux_getElem? m.funcs hfnd hkf
  have hkRank : k ≤ i.1 := hidx ▸ hrank
  have hbnd : wasmSeqCallsBelow k f.body = true := by
    simpa using wasmAcyclicAux_drop m.funcs 0 hacyc k f hkf
  have hbodyTake :
      lowerFuncBody m f ((m.types[f.typeIdx]?).getD {}) =
        lowerFuncBody { m with funcs := m.funcs.take k } f ((m.types[f.typeIdx]?).getD {}) :=
    (lowerFuncBody_take_eq m k f ((m.types[f.typeIdx]?).getD {}) hbnd).symm
  dsimp only [lowerFn]; rw [hbodyTake]
  refine wp_mono hpost (fun _ _ _ _ h => h) _ mem
    (lowerFuncBody_state_wp { m with funcs := m.funcs.take k } f _ hauxLe hm
      (fun j callee ft hj hft curLen' f' args' m' hlt hm' => ?_) (X := X))
  by_cases hjlt : j < k
  · have hmGet : m.funcs[j]? = some callee := by
      simpa [List.getElem?_take_of_lt hjlt] using hj
    have hcmem := List.mem_of_getElem? hmGet
    have hcmIdx : wasmFnIdx m callee.name = j := wasmFnIdxAux_getElem? m.funcs hfnd hmGet
    have hsig :
        (callee.name, wasmAbiParams ft, wasmAbiResults ft) ∈ (lowerModule m).fns.map Fn.sig := by
      have hm2 : (lowerFn m callee).sig ∈ (lowerModule m).fns.map Fn.sig :=
        List.mem_map.mpr ⟨_, List.mem_map.mpr ⟨_, hcmem, rfl⟩, rfl⟩
      simp only [Fn.sig, lowerFn, hft, Option.getD_some] at hm2; exact hm2
    have hdepLt : j < i.1 := Nat.lt_of_lt_of_le hjlt hkRank
    exact Or.inl ⟨hsig, (j, f'.toNat), Prod.Lex.left _ _ hdepLt,
      Or.inr (hcmIdx.symm ▸ hdepLt), hcmIdx ▸ Nat.le_refl _,
      wasmSandboxStateEnv_callee m callee hcmem ft hft hm'⟩
  · have hj' := hj; dsimp only at hj'
    rw [List.getElem?_take] at hj'; simp [hjlt] at hj'

/-- Depth-decoupled `strict = true` `ModuleSccOk` theorem (`auxBytes = 0`) for callee-first acyclic
modules (`wasmAcyclic m = true`), plugging directly into `LinkLfp.link_scc_static_of_scc`. -/
theorem lowerModule_acyclic_moduleSccOk_strict {m : WModule} (hv : validateModule m = true)
    (haux : m.auxBytes = 0) (hacyc : wasmAcyclic m = true) (Γext : Env) :
    ModuleSccOk wasmLexRecIdx (WasmDepthLexEnv (wasmFnIdx m) m) Γext true
      (lowerModule m) := by
  have hst := lowerModule_state_acyclic_moduleSccOk_strict hv hacyc Γext
  have hfnd : (m.funcs.map WFunc.name).Nodup := by
    simpa [Module.namesNodup, Module.names, lowerModule, Function.comp_def, lowerFn] using
      hst.nodup
  have hdec : decide (0 < m.auxBytes) = false := by simp [haux]
  refine ⟨hst.nodup, fun fn hfn => ?_⟩
  have hfnOk := hst.fnsOk fn hfn
  obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hfn
  dsimp only [lowerFn] at hfnOk ⊢
  refine ⟨hfnOk.1, hfnOk.2.1, fun i xs mem Q X ⟨hrk, f', hf', ha, hb, heq, hfl, mb, ml, mc, R,
      hm, hpost⟩ => ?_⟩
  cases func_eq_of_namesNodup hfnd hf hf' heq
  have hba : ha = rfl := Subsingleton.elim _ _; have hbb : hb = rfl := Subsingleton.elim _ _
  subst hba; subst hbb; dsimp only at hfl hm hpost
  have hm' : WasmStateMemInv m.memory.isSome (decide (0 < m.auxBytes)) xs.1 mb ml mc 0#64
      m.auxBytes R mem := by simpa [hdec, WasmStateMemInv, wasmStateFrame] using hm
  have hpost' : ∀ ys mem', WasmStatePost m.memory.isSome (decide (0 < m.auxBytes)) xs.1 mb ml mc
      0#64 xs.2.1 m.auxBytes ((m.types[f.typeIdx]?).getD {}).results R ys mem' →
      Q ys mem' := by simpa [hdec, WasmStatePost, wasmStateFrame] using hpost
  have hwp := hfnOk.2.2 i xs mem Q X
    ⟨hrk, f, hf, rfl, rfl, rfl, hfl, mb, ml, mc, 0#64, R, hm', hpost'⟩
  refine wp_env_mono (fun g as bs xs' m' Q' X' hg => ?_) _ mem hwp
  rcases hg with ⟨hsig, i', hlt, hdep, hri', f2, hf2, ha2, hb2, heq2, hfl2, mb2, ml2, mc2, ab2,
      R2, hm2, hpost2⟩ | hgext
  · have hm2' : WasmMemInv m.memory.isSome (ha2 ▸ xs').1 mb2 ml2 mc2
        (wasmStateFrame (decide (0 < m.auxBytes)) (ha2 ▸ xs').1 ab2 m.auxBytes R2) m' := hm2
    exact Or.inl ⟨hsig, i', hlt, hdep, hri', f2, hf2, ha2, hb2, heq2, hfl2, mb2, ml2, mc2,
      wasmStateFrame (decide (0 < m.auxBytes)) (ha2 ▸ xs').1 ab2 m.auxBytes R2, hm2', hpost2⟩
  · exact Or.inr hgext

end LeanQbe.T.Wasm
