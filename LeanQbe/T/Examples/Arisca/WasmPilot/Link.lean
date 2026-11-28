/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Arisca.WasmPilot.Proof
public import LeanQbe.T.Examples.Arisca.WasmPilot.Module
public import LeanQbe.T.Wasm.Decode
public import LeanQbe.T.MainCertProof
public import LeanQbe.T.MainLinkScc

/-!
# Target-Generic Direct `T.FnSpec` Linking for Wasm-Sandboxed ARiSCA (`Arisca.WasmPilot.Link`)

Arch-neutral (`0` `Amd64`/`Arm64`/`Kraken.X64`/`Kraken.AArch64` imports, `<= std3`, `0` `sorry`)
direct `T.FnSpec` linking theorems composing:
1. ANY binary `.wasm` guest accepted by `LeanQbe.T.Wasm.decodeAndLowerWasm` (exporting
   `"arisca_wasm_solve_aig" : [.i32, .i32, .i32] → [.i32]`), and
2. `hostAriscaMod` (`47` fns: `ariscaModule ++ pilotFns`),

directly at the `LeanQbe.T.Target.FnSpec` level via `LinkedCert.fnSpec` and
`MainLinkScc.linkChunks_fnSpec` (parameterized by compiler-output hypotheses — no heavy kernel
reduction of `compileModuleFlat`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Arisca.WasmPilot

open Std Std.ExtHashMap
open LeanQbe.T LeanQbe.T.Wasm
open LeanQbe.T.Examples.Arisca.Src.Module
open LeanQbe.T.Examples.Arisca.Proof

public section

/-! ## 1. Target-Generic `LegalSigAll` & Wasm Guest Spec Bridge -/

private def isPilotBasicTy : Ty → Bool
  | .bool => true
  | .bits 8 => true
  | .bits 32 => true
  | .bits 64 => true
  | _ => false

private theorem hostAriscaMod_basicTys :
    hostAriscaMod.fns.all (fun f => f.as.all isPilotBasicTy && f.rs.all isPilotBasicTy) = true := by
  decide

private theorem legalSig_eq_of_all_basic {lt : LegalTarget}
    (h8 : lt.legalTys i8 = [i8]) (h32 : lt.legalTys i32 = [i32]) (h64 : lt.legalTys i64 = [i64]) :
    ∀ ts : List Ty, ts.all isPilotBasicTy = true → lt.legalSig ts = ts
  | [], _ => rfl
  | t :: ts, h => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    rcases h with ⟨ht, hts⟩
    have ih := legalSig_eq_of_all_basic h8 h32 h64 ts hts
    cases t with
    | bool =>
      dsimp only [LegalTarget.legalSig, LegalTarget.legalTys]
      rw [ih]; rfl
    | bits n =>
      have hn : n = 8 ∨ n = 32 ∨ n = 64 := by
        dsimp only [isPilotBasicTy] at ht
        split at ht <;> simp_all
      rcases hn with rfl | rfl | rfl
      · dsimp only [LegalTarget.legalSig]; rw [h8, ih]; rfl
      · dsimp only [LegalTarget.legalSig]; rw [h32, ih]; rfl
      · dsimp only [LegalTarget.legalSig]; rw [h64, ih]; rfl
    | float _ => simp [isPilotBasicTy] at ht
    | pair _ _ => simp [isPilotBasicTy] at ht

/-- Every function in `hostAriscaMod.fns` (`47` fns) has its signature fixed by `lt.legalSig` on
any target whose `legalTys` preserves `[i8, i32, i64]` (`x64LegalTarget`, `armLegalTarget`). -/
theorem hostAriscaMod_legalSigAll {lt : LegalTarget}
    (h8 : lt.legalTys i8 = [i8]) (h32 : lt.legalTys i32 = [i32])
    (h64 : lt.legalTys i64 = [i64]) :
    LegalSigAll lt hostAriscaMod.fns := by
  intro f hf
  have hall := (List.all_eq_true.mp hostAriscaMod_basicTys) f hf
  simp only [Bool.and_eq_true] at hall
  exact ⟨legalSig_eq_of_all_basic h8 h32 h64 f.as hall.1,
    legalSig_eq_of_all_basic h8 h32 h64 f.rs hall.2⟩

/-- Extract `validateModule` and lowered module equality from `decodeAndLowerWasm`. -/
theorem decodeAndLowerWasm_ok_parts {bs : ByteArray} {wm : WModule} {qm : Module}
    (h : decodeAndLowerWasm bs = .ok (wm, qm)) :
    validateModule wm = true ∧ qm = lowerModule wm := by
  simp only [decodeAndLowerWasm] at h
  cases hdec : decodeWasmBytes bs with
  | error e => simp [hdec] at h
  | ok m =>
    simp only [hdec] at h
    cases hval : validateModule m with
    | false => simp [hval] at h
    | true =>
      simp only [hval, ↓reduceIte, Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨hval, rfl⟩

private theorem wasm_tup2_ndrec {as bs : List Ty} (h : i64 :: i64 :: as = i64 :: i64 :: bs)
    (v0 v1 : BitVec 64) (xs : Tup Val as) :
    ((@Eq.ndrec (List Ty) (i64 :: i64 :: as) (Tup Val) (v0, v1, xs)
      (i64 :: i64 :: bs) h).1 = v0) ∧
    ((@Eq.ndrec (List Ty) (i64 :: i64 :: as) (Tup Val) (v0, v1, xs)
      (i64 :: i64 :: bs) h).2.1 = v1) := by
  have heq : as = bs := (List.cons.inj (List.cons.inj h).2).2
  subst heq
  exact ⟨rfl, rfl⟩

private theorem wasm_post_cast {m' : Mem 64} {Q : Post [i32, i64, i32]}
    {vmCtx memBase memLen memCap fuel : BitVec 64} {R : Mem 64 → Prop}
    {ft : WFuncTy} (hft : ft = ⟨[.i32, .i32, .i32], [.i32]⟩)
    (hb : [i32, i64, i32] = wasmAbiResults ft)
    (hpost : ∀ ys mem',
      WasmPost true vmCtx memBase memLen memCap fuel [.i32] R ys mem' → Q ys mem') :
    ∀ ys, WasmPost true vmCtx memBase memLen memCap fuel ft.results R ys m' → (hb ▸ Q) ys m' := by
  subst hft
  intro ys hwp
  exact hpost ys m' hwp

private theorem wasmSolveAigSpec_to_sandbox {wm : WModule} {wf : WFunc}
    (hwf : wf ∈ wm.funcs) (hname : wf.name = "arisca_wasm_solve_aig")
    (hmem : wm.memory.isSome = true)
    (hft : ((wm.types[wf.typeIdx]?).getD {}) = ⟨[.i32, .i32, .i32], [.i32]⟩)
    {xs : Tup Val [i64, i64, i32, i32, i32]} {m : Mem 64} {Q : Post [i32, i64, i32]}
    (hsp : wasmSolveAigSpec xs m Q (fun _ _ _ _ => False)) :
    WasmSandboxEnvAny wm "arisca_wasm_solve_aig" [i64, i64, i32, i32, i32] [i32, i64, i32]
      xs m Q (fun _ _ _ _ => False) := by
  rcases xs with ⟨vmCtx, fuel, aigOff, artOff, maxArt, u⟩
  cases u
  rcases hsp with ⟨memBase, memLen, memCap, R, hinv, hpost⟩
  have hasEq : wasmAbiParams ((wm.types[wf.typeIdx]?).getD {}) = [i64, i64, i32, i32, i32] := by
    dsimp only [wasmAbiParams]; rw [hft]; rfl
  have hrsEq : wasmAbiResults ((wm.types[wf.typeIdx]?).getD {}) = [i32, i64, i32] := by
    dsimp only [wasmAbiResults]; rw [hft]; rfl
  have hcast := wasm_tup2_ndrec (as := [i32, i32, i32])
    (bs := ((wm.types[wf.typeIdx]?).getD {}).params.map WValTy.toTy)
    hasEq.symm vmCtx fuel (aigOff, artOff, maxArt, ())
  refine ⟨fuel.toNat, wf, hwf, hasEq.symm, hrsEq.symm, hname.symm,
    le_of_eq (congrArg BitVec.toNat hcast.2), memBase, memLen, memCap, R, ?_, ?_⟩
  · rw [hcast.1, hmem]; exact hinv
  · intro ys m' hwp
    rw [hcast.1, hcast.2, hmem] at hwp
    exact wasm_post_cast hft hrsEq.symm hpost ys hwp

private theorem hostAriscaMod_len : hostAriscaMod.fns.length = 47 := by rfl

private theorem hostAriscaMod_aigFn_mem :
    let f := hostAriscaMod.fns[45]'(by rw [hostAriscaMod_len]; decide)
    f ∈ hostAriscaMod.fns ∧ f.name = "arisca_solve_and_check_aig" ∧
      f.as = [i64, i64, i64, i64, i64] ∧ f.rs = [i64] :=
  ⟨List.getElem_mem _, rfl, rfl, rfl⟩

private theorem hostAriscaMod_bytesFn_mem :
    let f := hostAriscaMod.fns[46]'(by rw [hostAriscaMod_len]; decide)
    f ∈ hostAriscaMod.fns ∧ f.name = "arisca_solve_and_check_bytes" ∧
      f.as = [i64, i64, i64, i64, i64, i64] ∧ f.rs = [i64] :=
  ⟨List.getElem_mem _, rfl, rfl, rfl⟩

private theorem wasmSolveAig_fnSpec_to_legalEnv {T : Target} {lt : LegalTarget} {h : T.mach.Host}
    {guestBound : Nat}
    (h8 : lt.legalTys i8 = [i8]) (h32 : lt.legalTys i32 = [i32])
    (h64 : lt.legalTys i64 = [i64])
    (hguest : T.FnSpec h "arisca_wasm_solve_aig" wasmSolveAigSpec guestBound 0) :
    ∀ p ∈ [(wasmGuestExtern.sig, guestBound)],
      T.FnSpec h p.1.1
        (legalEnv lt (Env.ofModule hostAriscaMod pilotEnv) p.1.1 p.1.2.1 p.1.2.2) p.2 0 := by
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  subst hp
  dsimp only [wasmGuestExtern, Extern.sig]
  refine Target.FnSpec.of_spec T hguest ?_
  rintro args m Q X ⟨as₀, bs₀, has₀, hbs₀, xs₀, P₀, E₀, hxs₀, hQ₀, _, ⟨_, hpil⟩⟩
  have hnot : "arisca_wasm_solve_aig" ∉ ariscaSpecTable.map SpecEntry.name := by decide
  have htail := env_ofTable_append_of_not_mem_left hnot hpil
  rcases htail with ⟨⟨h1, _⟩, _⟩ | ⟨_, htail2⟩
  · exact absurd h1 (by decide)
  · rcases htail2 with ⟨⟨h2, _⟩, _⟩ | ⟨_, htail3⟩
    · exact absurd h2 (by decide)
    · rcases htail3 with ⟨⟨_, ha_eq, hb_eq⟩, hspec⟩ | ⟨_, hfalse⟩
      · dsimp only at ha_eq hb_eq
        subst ha_eq; subst hb_eq
        have hasL : lt.legalSig [i64, i64, i32, i32, i32] = [i64, i64, i32, i32, i32] :=
          legalSig_eq_of_all_basic h8 h32 h64 _ (by decide)
        have hbsL : lt.legalSig [i32, i64, i32] = [i32, i64, i32] :=
          legalSig_eq_of_all_basic h8 h32 h64 _ (by decide)
        have hc_in := encodeTup_eq_cast_of_legalSig_eq hasL xs₀
        rw [hc_in, cast_cast, cast_eq] at hxs₀
        subst hxs₀
        rcases hspec with ⟨memBase, memLen, memCap, R, hinv, hpost⟩
        refine ⟨memBase, memLen, memCap, R, hinv, fun ys m' hwp => ?_⟩
        have hq := hQ₀ (cast (congrArg (Tup Val) hbsL.symm) ys) m' ⟨ys, ?_, hpost ys m' hwp⟩
        · simpa only [cast_cast, cast_eq] using hq
        · have hc_out := encodeTup_eq_cast_of_legalSig_eq hbsL ys
          rw [hc_out]
      · exact False.elim hfalse

private theorem pilotEnv_entry_aig_fnSpec {T : Target} {lt : LegalTarget} {h : T.mach.Host}
    {bound : Nat}
    (h8 : lt.legalTys i8 = [i8]) (h32 : lt.legalTys i32 = [i32])
    (h64 : lt.legalTys i64 = [i64])
    (hf : T.FnSpec h "arisca_solve_and_check_aig"
      (legalEnv lt (Env.ofModule hostAriscaMod pilotEnv) "arisca_solve_and_check_aig"
        (lt.legalSig [i64, i64, i64, i64, i64]) (lt.legalSig [i64])) bound 0) :
    T.FnSpec h "arisca_solve_and_check_aig" ariscaSolveAndCheckAigSpec bound 0 := by
  have hasL : lt.legalSig [i64, i64, i64, i64, i64] = [i64, i64, i64, i64, i64] :=
    legalSig_eq_of_all_basic h8 h32 h64 _ (by decide)
  have hbsL : lt.legalSig [i64] = [i64] := legalSig_eq_of_all_basic h8 h32 h64 _ (by decide)
  have hmem : ("arisca_solve_and_check_aig", [i64, i64, i64, i64, i64], [i64]) ∈
      hostAriscaMod.sigs := by
    rw [Module.sigs]
    have h45 := hostAriscaMod_aigFn_mem
    have hsig : ("arisca_solve_and_check_aig", [i64, i64, i64, i64, i64], [i64]) =
        (hostAriscaMod.fns[45]'(by rw [hostAriscaMod_len]; decide)).sig := by
      simp [Fn.sig, h45.2.1, h45.2.2.1, h45.2.2.2]
    rw [hsig]
    exact List.mem_append_left _ (List.mem_map_of_mem h45.1)
  have hsrc := fnSpec_of_legalEnv_legalSig_eq_noExit hasL hbsL hmem
    (fun args m Q X X' hp => pilotEnv_noExit _ _ _ args m Q X X' hp) hf
  exact Target.FnSpec.of_spec T hsrc (pilotEnv_row_at 45 _)

private theorem pilotEnv_entry_bytes_fnSpec {T : Target} {lt : LegalTarget} {h : T.mach.Host}
    {bound : Nat}
    (h8 : lt.legalTys i8 = [i8]) (h32 : lt.legalTys i32 = [i32])
    (h64 : lt.legalTys i64 = [i64])
    (hf : T.FnSpec h "arisca_solve_and_check_bytes"
      (legalEnv lt (Env.ofModule hostAriscaMod pilotEnv) "arisca_solve_and_check_bytes"
        (lt.legalSig [i64, i64, i64, i64, i64, i64]) (lt.legalSig [i64])) bound 0) :
    T.FnSpec h "arisca_solve_and_check_bytes" ariscaSolveAndCheckBytesSpec bound 0 := by
  have hasL : lt.legalSig [i64, i64, i64, i64, i64, i64] = [i64, i64, i64, i64, i64, i64] :=
    legalSig_eq_of_all_basic h8 h32 h64 _ (by decide)
  have hbsL : lt.legalSig [i64] = [i64] := legalSig_eq_of_all_basic h8 h32 h64 _ (by decide)
  have hmem : ("arisca_solve_and_check_bytes", [i64, i64, i64, i64, i64, i64], [i64]) ∈
      hostAriscaMod.sigs := by
    rw [Module.sigs]
    have h46 := hostAriscaMod_bytesFn_mem
    have hsig : ("arisca_solve_and_check_bytes", [i64, i64, i64, i64, i64, i64], [i64]) =
        (hostAriscaMod.fns[46]'(by rw [hostAriscaMod_len]; decide)).sig := by
      simp [Fn.sig, h46.2.1, h46.2.2.1, h46.2.2.2]
    rw [hsig]
    exact List.mem_append_left _ (List.mem_map_of_mem h46.1)
  have hsrc := fnSpec_of_legalEnv_legalSig_eq_noExit hasL hbsL hmem
    (fun args m Q X X' hp => pilotEnv_noExit _ _ _ args m Q X X' hp) hf
  exact Target.FnSpec.of_spec T hsrc (pilotEnv_row_at 46 _)

private theorem hostAriscaMod_wpAll :
    ∀ f ∈ hostAriscaMod.fns, ∀ xs m Q X,
      pilotEnv f.name f.as f.rs xs m Q X → Func.wp pilotEnv f.body xs m Q X := by
  intro f hf xs m Q X hsp
  obtain ⟨pre, post, hsplit⟩ := List.append_of_mem hf
  exact (hostAriscaMod_ok.fnsOk pre f post hsplit).2.2 xs m Q X hsp

/-! ## 2. Target-Generic Linked Single-Call Soundness Theorems (`<= std3`) -/

/-- **Target-generic `T.FnSpec` composition theorem (acyclic `LinkedCert` form):**
Composes ANY `decodeAndLowerWasm`-accepted acyclic Wasm guest certificate `guestCert` and ANY
`hostAriscaMod` certificate `hostCert` sharing a machine-code host `h` (`IsInfixAt`+`LabelsUnique`),
producing verified single-call `T.FnSpec` contracts for both `"arisca_solve_and_check_aig"` and
`"arisca_solve_and_check_bytes"` (`<= std3`, `0` `sorry`, arch-neutral). -/
theorem linked_pilot_fnSpec
    {T : Target} {L : TargetLayout T} {lt : LegalTarget} {hcl : Rega.LabelClean T.toIsa}
    {maxBG maxBH : Nat}
    {bs : ByteArray} {wm : WModule} {qm : Module}
    (hdec : decodeAndLowerWasm bs = .ok (wm, qm))
    (hacycG : qm.checkAcyclic = true)
    {wf : WFunc} (hwf : wf ∈ wm.funcs) (hname : wf.name = "arisca_wasm_solve_aig")
    (hmem : wm.memory.isSome = true)
    (hft : ((wm.types[wf.typeIdx]?).getD {}) = ⟨[.i32, .i32, .i32], [.i32]⟩)
    (guestCert : LinkedCert T L lt hcl qm [] [] 0 maxBG)
    (hostCert : LinkedCert T L lt hcl hostAriscaMod
      [(wasmGuestExtern.sig, guestCert.bound "arisca_wasm_solve_aig")] [] 0 maxBH)
    (h : T.mach.Host) (k_g k_h : Nat)
    (hc_g : guestCert.code.IsInfixAt (T.mach.prog h) k_g)
    (hc_h : hostCert.code.IsInfixAt (T.mach.prog h) k_h)
    (hu : T.LabelsUnique h)
    (h8 : lt.legalTys i8 = [i8]) (h32 : lt.legalTys i32 = [i32])
    (h64 : lt.legalTys i64 = [i64]) :
    (T.Defined h "arisca_solve_and_check_aig" ∧
      T.FnSpec h "arisca_solve_and_check_aig" ariscaSolveAndCheckAigSpec
        (hostCert.bound "arisca_solve_and_check_aig") 0) ∧
    (T.Defined h "arisca_solve_and_check_bytes" ∧
      T.FnSpec h "arisca_solve_and_check_bytes" ariscaSolveAndCheckBytesSpec
        (hostCert.bound "arisca_solve_and_check_bytes") 0) := by
  obtain ⟨hval, rfl⟩ := decodeAndLowerWasm_ok_parts hdec
  have hlegG : LegalSigAll lt (lowerModule wm).fns := fun f hf =>
    lowerModule_legalSig wm h32 h64 f hf
  have hokG : ModuleOk (WasmSandboxEnvAny wm) (lowerModule wm) :=
    lowerModule_moduleOk hval hacycG
  have hwpG : ∀ f ∈ (lowerModule wm).fns, ∀ xs m Q X,
      WasmSandboxEnvAny wm f.name f.as f.rs xs m Q X →
      Func.wp (WasmSandboxEnvAny wm) f.body xs m Q X := by
    intro f hf xs m Q X hsp
    obtain ⟨pre, post, hsplit⟩ := List.append_of_mem hf
    exact (hokG.fnsOk pre f post hsplit).2.2 xs m Q X hsp
  have hfnG : T.Defined h wf.name ∧ T.FnSpec h wf.name
      (WasmSandboxEnvAny wm wf.name (lowerFn wm wf).as (lowerFn wm wf).rs)
      (guestCert.bound wf.name) 0 :=
    guestCert.fnSpec_noExit_of_legalSigAll h (WasmSandboxEnvAny wm) k_g hc_g hu
      hacycG (lowerModule_wf wm) hlegG hwpG (List.mem_map.mpr ⟨wf, hwf, rfl⟩)
      (fun _ _ _ _ _ x => x)
  have hguest : T.FnSpec h "arisca_wasm_solve_aig" wasmSolveAigSpec
      (guestCert.bound "arisca_wasm_solve_aig") 0 := by
    have hftEq : (lowerFn wm wf).as = [i64, i64, i32, i32, i32] ∧
        (lowerFn wm wf).rs = [i32, i64, i32] := by
      dsimp only [lowerFn, wasmAbiParams, wasmAbiResults]; rw [hft]; exact ⟨rfl, rfl⟩
    rw [hname, hftEq.1, hftEq.2] at hfnG
    exact Target.FnSpec.of_spec T hfnG.2 fun xs m Q X hsp => by
      rcases hsp with ⟨memBase, memLen, memCap, R, hinv, hpost⟩
      exact wasmSolveAigSpec_to_sandbox hwf hname hmem hft ⟨memBase, memLen, memCap, R, hinv, hpost⟩
  have hextU :
      (∀ p ∈ [(wasmGuestExtern.sig, guestCert.bound "arisca_wasm_solve_aig")],
        ∀ q ∈ [(wasmGuestExtern.sig, guestCert.bound "arisca_wasm_solve_aig")],
          p.1.1 = q.1.1 → p.2 = q.2) ∧
      (∀ p ∈ [(wasmGuestExtern.sig, guestCert.bound "arisca_wasm_solve_aig")],
        p.1.1 ∉ hostAriscaMod.fns.map Fn.name) := by
    refine ⟨?_, ?_⟩
    · intro p hp q hq _; simp at hp hq; subst hp; subst hq; rfl
    · intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      subst hp; dsimp only [wasmGuestExtern, Extern.sig]; decide
  have hextH := wasmSolveAig_fnSpec_to_legalEnv h8 h32 h64 hguest
  have h45 := hostAriscaMod_aigFn_mem
  have h46 := hostAriscaMod_bytesFn_mem
  have hAig := hostCert.fnSpec h pilotEnv k_h hc_h hu hostAriscaMod_checkAcyclic hostAriscaMod_wf
    hostAriscaMod_wpAll hextH hextU (fun _ hx => nomatch hx) h45.1
  have hBytes := hostCert.fnSpec h pilotEnv k_h hc_h hu hostAriscaMod_checkAcyclic hostAriscaMod_wf
    hostAriscaMod_wpAll hextH hextU (fun _ hx => nomatch hx) h46.1
  rw [h45.2.1, h45.2.2.1, h45.2.2.2] at hAig
  rw [h46.2.1, h46.2.2.1, h46.2.2.2] at hBytes
  exact ⟨⟨hAig.1, pilotEnv_entry_aig_fnSpec h8 h32 h64 hAig.2⟩,
    ⟨hBytes.1, pilotEnv_entry_bytes_fnSpec h8 h32 h64 hBytes.2⟩⟩

private theorem wasm_preserves_host_mem_sig {wm : WModule} (hv : validateModule wm = true)
    {wf : WFunc} (hwf : wf ∈ wm.funcs) (hname : wf.name = "arisca_wasm_solve_aig")
    (hmem : wm.memory.isSome = true)
    (hft : ((wm.types[wf.typeIdx]?).getD {}) = ⟨[.i32, .i32, .i32], [.i32]⟩)
    (Γext : LeanQbe.T.Env) (vmCtx memBase memLen memCap fuel : BitVec 64)
    (aigOff artOff maxArt : BitVec 32) {R : Mem 64 → Prop} {mem : Mem 64}
    (hmemInv : WasmMemInv true vmCtx memBase memLen memCap R mem)
    (Q : Post [i32, i64, i32]) (X : XPost)
    (hpost : ∀ ys mem',
      WasmPost true vmCtx memBase memLen memCap fuel [.i32] R ys mem' → Q ys mem') :
    LeanQbe.T.Env.semScc (lowerModule wm) Γext "arisca_wasm_solve_aig"
      [i64, i64, i32, i32, i32] [i32, i64, i32]
      (vmCtx, fuel, aigOff, artOff, maxArt, ()) mem Q X := by
  have h := wasm_preserves_host_mem hv Γext hwf vmCtx memBase memLen memCap fuel
  rw [hft, hname, hmem] at h
  exact h (aigOff, artOff, maxArt, ()) hmemInv Q X hpost

private theorem semScc_cast_sig {M : Module} {Γ : LeanQbe.T.Env} {nm : Sym}
    {as as' bs bs' : List Ty} (ha : as' = as) (hb : bs' = bs)
    {xs : Tup Val as'} {m : Mem 64} {Q : Post bs'} {X : XPost}
    (h : LeanQbe.T.Env.semScc M Γ nm as' bs' xs m Q X) :
    LeanQbe.T.Env.semScc M Γ nm as bs (ha ▸ xs) m (hb ▸ Q) X := by
  subst ha; subst hb; exact h

/-- **Target-generic general `MainLinkScc.linkChunks_fnSpec` composition theorem:**
Composes ANY `CompiledChunk` for a `decodeAndLowerWasm`-accepted Wasm guest (`cG`) via
`MainLinkScc.linkChunks_fnSpec` (`Env.semScc` + `wasm_preserves_host_mem`) into `hostCert.fnSpec`
on any shared host `h`, yielding `T.FnSpec h "arisca_solve_and_check_bytes"`. -/
theorem linked_scc_pilot_fnSpec
    {T : Target} {L : TargetLayout T} {lt : LegalTarget} {hcl : Rega.LabelClean T.toIsa}
    {maxBH guestBound : Nat}
    {bs : ByteArray} {wm : WModule} {qm : Module}
    (hdec : decodeAndLowerWasm bs = .ok (wm, qm))
    {wf : WFunc} (hwf : wf ∈ wm.funcs) (hname : wf.name = "arisca_wasm_solve_aig")
    (hmem : wm.memory.isSome = true)
    (hft : ((wm.types[wf.typeIdx]?).getD {}) = ⟨[.i32, .i32, .i32], [.i32]⟩)
    (cG : CompiledChunk T lt [] 0)
    (hcG_fns : cG.fs = qm.fns)
    (hcG_ext : cG.extCallees = [])
    (hguestBound : cG.compiled.bound "arisca_wasm_solve_aig" = guestBound)
    (hacycG : qm.checkAcyclic = true)
    (hostCert : LinkedCert T L lt hcl hostAriscaMod
      [(wasmGuestExtern.sig, guestBound)] [] 0 maxBH)
    (h : T.mach.Host) (k_g k_h : Nat)
    (hc_g : cG.compiled.code.IsInfixAt (T.mach.prog h) k_g)
    (hc_h : hostCert.code.IsInfixAt (T.mach.prog h) k_h)
    (hu : T.LabelsUnique h)
    (h8 : lt.legalTys i8 = [i8]) (h32 : lt.legalTys i32 = [i32])
    (h64 : lt.legalTys i64 = [i64]) :
    T.Defined h "arisca_solve_and_check_bytes" ∧
      T.FnSpec h "arisca_solve_and_check_bytes" ariscaSolveAndCheckBytesSpec
        (hostCert.bound "arisca_solve_and_check_bytes") 0 := by
  let gChunk : Chunk T lt [] 0 := .acyc cG
  obtain ⟨hval, hqm⟩ := decodeAndLowerWasm_ok_parts hdec
  have hc_chk : (sccChunksCode [gChunk]).IsInfixAt (T.mach.prog h) k_g := by
    simpa only [sccChunksCode, Chunk.code, gChunk, List.append_nil] using hc_g
  have hnd : ((sccChunksFns [gChunk]).map Fn.name ++ ([] : List SigEntry).map Prod.fst).Nodup := by
    simp only [sccChunksFns, Chunk.fns, gChunk, hcG_fns, hqm, List.append_nil, List.map_nil]
    have hndW := lowerModule_namesNodup hval
    dsimp only [Module.namesNodup, Module.names, lowerModule] at hndW
    exact (List.nodup_append.mp hndW).1
  have hwfQ : ∀ f ∈ sccChunksFns [gChunk], f.Wf := by
    intro f hf
    simp only [sccChunksFns, Chunk.fns, gChunk, List.append_nil, hcG_fns, hqm] at hf
    exact lowerModule_wf wm f hf
  have hsuppQ : ∀ f ∈ sccChunksFns [gChunk], (f.earlyOpt).body.supportsSource lt = true := by
    intro f hf
    simp only [sccChunksFns, Chunk.fns, gChunk, List.append_nil] at hf
    exact cG.compiled.supportsSource f hf
  have hchkExt : checkSccChunksExt ([] : List (SigEntry × Nat)) [gChunk] = true := by
    dsimp only [checkSccChunksExt, Chunk.extCallees, gChunk]
    rw [hcG_ext]
    decide
  have hcallsQ : checkChunksCalls ([] : List Sym) [] [gChunk] = true := by
    dsimp only [checkChunksCalls, Chunk.callsOk, gChunk]
    have hmod_eq : ({ fns := cG.fs, externs := externsOfSigs [], exits := [] } : Module) = qm := by
      rw [hcG_fns, hqm]; rfl
    rw [hmod_eq, hacycG]; rfl
  have hres := linkChunks_fnSpec h [] [] (fun _ _ _ _ _ _ _ => False) [gChunk] k_g hc_chk hu
    hchkExt hcallsQ hnd hwfQ hsuppQ (fun _ hx => nomatch hx) (fun _ hx => nomatch hx)
    (fun _ hx => nomatch hx) (fun _ hx => nomatch hx)
    gChunk List.mem_cons_self (lowerFn wm wf)
    (by simp only [Chunk.fns, gChunk, hcG_fns, hqm, lowerModule]
        exact List.mem_map.mpr ⟨wf, hwf, rfl⟩)
  have hftEq : (lowerFn wm wf).as = [i64, i64, i32, i32, i32] ∧
      (lowerFn wm wf).rs = [i32, i64, i32] := by
    dsimp only [lowerFn, wasmAbiParams, wasmAbiResults]; rw [hft]; exact ⟨rfl, rfl⟩
  have hasL : lt.legalSig [i64, i64, i32, i32, i32] = [i64, i64, i32, i32, i32] :=
    legalSig_eq_of_all_basic h8 h32 h64 _ (by decide)
  have hbsL : lt.legalSig [i32, i64, i32] = [i32, i64, i32] :=
    legalSig_eq_of_all_basic h8 h32 h64 _ (by decide)
  have hguest : T.FnSpec h "arisca_wasm_solve_aig" wasmSolveAigSpec guestBound 0 := by
    have hspG := hres.2
    rw [show gChunk.bound (lowerFn wm wf).name = guestBound by
      simpa only [gChunk, Chunk.bound, lowerFn, hname] using hguestBound] at hspG
    have hnmG : (lowerFn wm wf).name = "arisca_wasm_solve_aig" := hname
    rw [hnmG, hftEq.1, hftEq.2, hasL, hbsL] at hspG
    refine Target.FnSpec.of_spec T hspG ?_
    rintro ⟨vmCtx, fuel, aigOff, artOff, maxArt, u⟩ m Q X
      ⟨memBase, memLen, memCap, R, hinv, hpost⟩
    cases u
    have hsem := wasm_preserves_host_mem_sig hval hwf hname hmem hft
      (fun _ _ _ _ _ _ _ => False) vmCtx memBase memLen memCap fuel aigOff artOff maxArt hinv
      Q (fun _ _ _ _ => False) hpost
    refine ⟨[i64, i64, i32, i32, i32], [i32, i64, i32], hasL, hbsL,
      (vmCtx, fuel, aigOff, artOff, maxArt, ()), Q,
      (fun _ _ _ _ => False), ?_, ?_, ?_, ?_⟩
    · have hc := encodeTup_eq_cast_of_legalSig_eq hasL (vmCtx, fuel, aigOff, artOff, maxArt, ())
      rw [hc, cast_cast, cast_eq]
    · rintro ys m' ⟨xs', hxs', hq⟩
      have hc := encodeTup_eq_cast_of_legalSig_eq hbsL xs'
      rw [hc] at hxs'
      subst hxs'
      simpa only [cast_cast, cast_eq] using hq
    · rintro _ _ _ _ ⟨_, _, _, _, hx⟩
      exact False.elim hx
    · dsimp only [semChunks, Chunk.sem, LinkRec.Env.onlyFn, LeanQbe.T.Env.sccStep, gChunk]
      have hmemS : ((lowerFn wm wf).name, (lowerFn wm wf).as, (lowerFn wm wf).rs) ∈
          ({ fns := cG.fs, externs := externsOfSigs [], exits := [] } : Module).sigs := by
        dsimp only [Module.sigs]
        rw [hcG_fns, hqm, lowerModule]
        exact List.mem_append_left _ (List.mem_map.mpr ⟨lowerFn wm wf,
          List.mem_map.mpr ⟨wf, hwf, rfl⟩, rfl⟩)
      have hmodEq : ({ fns := cG.fs, externs := externsOfSigs [], exits := [] } : Module) =
          lowerModule wm := by
        simp only [hcG_fns, hqm, externsOfSigs, List.map_nil, lowerModule]
      refine ⟨by dsimp only [lowerFn]; exact hname.symm, hftEq.1.symm, hftEq.2.symm,
        Or.inl ⟨?_, ?_⟩⟩
      · rw [hcG_fns, hqm]; exact List.mem_map.mpr ⟨lowerFn wm wf,
          List.mem_map.mpr ⟨wf, hwf, rfl⟩, rfl⟩
      · rw [hmodEq]
        exact semScc_cast_sig hftEq.1.symm hftEq.2.symm
          (by dsimp only [lowerFn]; rw [hname]; exact hsem)
  have hextU :
      (∀ p ∈ [(wasmGuestExtern.sig, guestBound)],
        ∀ q ∈ [(wasmGuestExtern.sig, guestBound)], p.1.1 = q.1.1 → p.2 = q.2) ∧
      (∀ p ∈ [(wasmGuestExtern.sig, guestBound)], p.1.1 ∉ hostAriscaMod.fns.map Fn.name) := by
    refine ⟨?_, ?_⟩
    · intro p hp q hq _; simp at hp hq; subst hp; subst hq; rfl
    · intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      subst hp; dsimp only [wasmGuestExtern, Extern.sig]; decide
  have hextH := wasmSolveAig_fnSpec_to_legalEnv h8 h32 h64 hguest
  have h46 := hostAriscaMod_bytesFn_mem
  have hBytes := hostCert.fnSpec h pilotEnv k_h hc_h hu hostAriscaMod_checkAcyclic hostAriscaMod_wf
    hostAriscaMod_wpAll hextH hextU (fun _ hx => nomatch hx) h46.1
  rw [h46.2.1, h46.2.2.1, h46.2.2.2] at hBytes
  exact ⟨hBytes.1, pilotEnv_entry_bytes_fnSpec h8 h32 h64 hBytes.2⟩

/-- Closed machine-level single-call soundness corollary: invoking `"arisca_solve_and_check_bytes"`
on `h` preserves host `(bytes aigPtr aigBytes ⋆ region workPtr workLen.toNat ⋆ R)` regardless of
Wasm outcome (`0`/`1`/`2`), and `ret = 20#64 → ariscaCircuitProp 2#32 g`! -/
theorem linked_pilot_bytes_unsat_sound
    {T : Target} {L : TargetLayout T} {lt : LegalTarget} {hcl : Rega.LabelClean T.toIsa}
    {maxBG maxBH : Nat}
    {bs : ByteArray} {wm : WModule} {qm : Module}
    (hdec : decodeAndLowerWasm bs = .ok (wm, qm))
    (hacycG : qm.checkAcyclic = true)
    {wf : WFunc} (hwf : wf ∈ wm.funcs) (hname : wf.name = "arisca_wasm_solve_aig")
    (hmem : wm.memory.isSome = true)
    (hft : ((wm.types[wf.typeIdx]?).getD {}) = ⟨[.i32, .i32, .i32], [.i32]⟩)
    (guestCert : LinkedCert T L lt hcl qm [] [] 0 maxBG)
    (hostCert : LinkedCert T L lt hcl hostAriscaMod
      [(wasmGuestExtern.sig, guestCert.bound "arisca_wasm_solve_aig")] [] 0 maxBH)
    (h : T.mach.Host) (k_g k_h : Nat)
    (hc_g : guestCert.code.IsInfixAt (T.mach.prog h) k_g)
    (hc_h : hostCert.code.IsInfixAt (T.mach.prog h) k_h)
    (hu : T.LabelsUnique h)
    (h8 : lt.legalTys i8 = [i8]) (h32 : lt.legalTys i32 = [i32])
    (h64 : lt.legalTys i64 = [i64])
    (aigPtr aigLen vmCtx fuel workPtr workLen : BitVec 64)
    (aigBytes : List UInt8) (memBase memLen memCap : BitVec 64) (R : Mem 64 → Prop) {m : Mem 64}
    (haigLen : aigLen.toNat = aigBytes.length)
    (hmemPre : WasmMemInv true vmCtx memBase memLen memCap
      (bytes aigPtr aigBytes ⋆ region workPtr workLen.toNat ⋆ R) m)
    (s : T.mach.MData) (ra : T.mach.Addr) (Rext : Mem 64 → Prop)
    (hargs : T.ArgsIn (as := [i64, i64, i64, i64, i64, i64])
      (aigPtr, aigLen, vmCtx, fuel, workPtr, workLen, ()) s)
    (hra : T.frameSpec.raReg s ra)
    (hspE : T.frameSpec.spEntry (T.mach.getGpr s T.frame.sp))
    (hmemS : (T.mach.mem s =⋆ Eq m ⋆
      T.Entry (T.mach.getGpr s T.frame.sp) ra
        (hostCert.bound "arisca_solve_and_check_bytes") ⋆ Rext)) :
    Eventually (T.mach.step h)
      (fun st =>
        T.mach.pc st = ra ∧
        ∃ (ret : BitVec 64) (m' : Mem 64),
          (ret = 20#64 → ∃ g, parseAig (toNatBytes aigBytes) = some g ∧ ariscaCircuitProp 2#32 g) ∧
          (∃ memLen', memLen.toNat ≤ memLen'.toNat ∧
            WasmMemInv true vmCtx memBase memLen' memCap
              (bytes aigPtr aigBytes ⋆ region workPtr workLen.toNat ⋆ R) m') ∧
          T.RetsIn (bs := [i64]) (ret, ()) (T.mach.data st) ∧
          T.Restored s (T.mach.data st) ∧
          (T.mach.mem (T.mach.data st) =⋆
            Eq m' ⋆ T.Exit (T.mach.getGpr s T.frame.sp)
              (hostCert.bound "arisca_solve_and_check_bytes") ⋆ Rext))
      (T.mach.mkState s (T.mach.labelAddr h "arisca_solve_and_check_bytes")) := by
  have hBytes := (linked_pilot_fnSpec hdec hacycG hwf hname hmem hft guestCert hostCert
    h k_g k_h hc_g hc_h hu h8 h32 h64).2.2
  let Q : Post [i64] := fun ⟨ret, ()⟩ m' =>
    (ret = 20#64 → ∃ g, parseAig (toNatBytes aigBytes) = some g ∧ ariscaCircuitProp 2#32 g) ∧
    (∃ memLen', memLen.toNat ≤ memLen'.toNat ∧
      WasmMemInv true vmCtx memBase memLen' memCap
        (bytes aigPtr aigBytes ⋆ region workPtr workLen.toNat ⋆ R) m')
  have hspec : ariscaSolveAndCheckBytesSpec
      (aigPtr, aigLen, vmCtx, fuel, workPtr, workLen, ()) m Q (fun _ _ _ _ => False) :=
    ⟨aigBytes, memBase, memLen, memCap, R, haigLen, hmemPre, fun ret m' h20 hmem' => ⟨h20, hmem'⟩⟩
  refine eventually_weaken _ _ _ _ ?_ (hBytes _ _ _ _ hspec s ra Rext hargs hra hspE hmemS)
  rintro st (⟨hpc, ⟨ret, _⟩, m', hQ, hrets, hrest, hm'⟩ | ⟨_, _, _, _, hx, _⟩)
  · exact ⟨hpc, ret, m', hQ.1, hQ.2, hrets, hrest, hm'⟩
  · exact False.elim hx

end

end LeanQbe.T.Examples.Arisca.WasmPilot
