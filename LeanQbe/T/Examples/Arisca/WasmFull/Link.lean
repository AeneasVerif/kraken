/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Arisca.WasmFull.Proof
public import LeanQbe.T.Examples.Arisca.WasmFull.Module
public import LeanQbe.T.Wasm.Pipeline
public import LeanQbe.T.MainCertProof
public import LeanQbe.T.MainLinkScc
public import LeanQbe.T.MainCertScc
import LeanQbe.T.FlatLemmas

/-!
# Target-Generic Direct `T.FnSpec` Linking for Full Track-1B ARiSCA (`Arisca.WasmFull.Link`)

Arch-neutral (`0` `Amd64`/`Arm64`/`Kraken.X64`/`Kraken.AArch64` imports, `<= std3`, `0` `sorry`)
direct `T.FnSpec` linking theorems composing:
1. ANY binary `.wasm` guest accepted by `LeanQbe.T.Wasm.decodeNormalizeAndLowerWasm` (exporting
   `"arisca_wasm_solve_aig" : [.i32, .i32, .i32] → [.i32]`), compiled as an acyclic `LinkedCert`,
   a multi-chunk `.acyc` `List (Chunk T lt [] 0)`, or a `LinkedCertScc` in any topological order
   of `(lowerModule wm).fns`, and
2. `hostAriscaFullMod` (`47` fns: `ariscaModule ++ fullHostFns`),

directly at the `LeanQbe.T.Target.FnSpec` level via `LinkedCert.fnSpec`,
`MainLinkScc.linkChunks_fnSpec`, and `Target.FnSpec.mono_stack`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Arisca.WasmFull

open Std Std.ExtHashMap
open LeanQbe.T LeanQbe.T.Wasm LeanQbe.T.LinkScc
open LeanQbe.T.Examples.Arisca.Src.Module
open LeanQbe.T.Examples.Arisca.Spec LeanQbe.T.Examples.Arisca.Proofs.Full

public section

/-! ## 1. Target-Generic `LegalSigAll` & Wasm Guest Spec Bridge -/

private def isFullBasicTy : Ty → Bool
  | .bool => true
  | .bits 8 => true
  | .bits 32 => true
  | .bits 64 => true
  | _ => false

private theorem hostAriscaFullMod_basicTys :
    hostAriscaFullMod.fns.all
      (fun f => f.as.all isFullBasicTy && f.rs.all isFullBasicTy) = true := by
  decide

private theorem legalSig_eq_of_all_basic {lt : LegalTarget}
    (h8 : lt.legalTys i8 = [i8]) (h32 : lt.legalTys i32 = [i32]) (h64 : lt.legalTys i64 = [i64]) :
    ∀ ts : List Ty, ts.all isFullBasicTy = true → lt.legalSig ts = ts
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
        dsimp only [isFullBasicTy] at ht
        split at ht <;> simp_all
      rcases hn with rfl | rfl | rfl
      · dsimp only [LegalTarget.legalSig]; rw [h8, ih]; rfl
      · dsimp only [LegalTarget.legalSig]; rw [h32, ih]; rfl
      · dsimp only [LegalTarget.legalSig]; rw [h64, ih]; rfl
    | float _ => simp [isFullBasicTy] at ht
    | pair _ _ => simp [isFullBasicTy] at ht

/-- Every function in `hostAriscaFullMod.fns` (`47` fns) has its signature fixed by `lt.legalSig`
on any target whose `legalTys` preserves `[i8, i32, i64]` (`x64LegalTarget`, `armLegalTarget`). -/
theorem hostAriscaFullMod_legalSigAll {lt : LegalTarget}
    (h8 : lt.legalTys i8 = [i8]) (h32 : lt.legalTys i32 = [i32])
    (h64 : lt.legalTys i64 = [i64]) :
    LegalSigAll lt hostAriscaFullMod.fns := by
  intro f hf
  have hall := (List.all_eq_true.mp hostAriscaFullMod_basicTys) f hf
  simp only [Bool.and_eq_true] at hall
  exact ⟨legalSig_eq_of_all_basic h8 h32 h64 f.as hall.1,
    legalSig_eq_of_all_basic h8 h32 h64 f.rs hall.2⟩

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
    WasmSandboxEnv wm xs.2.1.toNat "arisca_wasm_solve_aig" [i64, i64, i32, i32, i32]
      [i32, i64, i32] xs m Q (fun _ _ _ _ => False) := by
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
  refine ⟨wf, hwf, hasEq.symm, hrsEq.symm, hname.symm,
    le_of_eq (congrArg BitVec.toNat hcast.2), memBase, memLen, memCap, R, ?_, ?_⟩
  · rw [hcast.1, hmem]; exact hinv
  · intro ys m' hwp
    rw [hcast.1, hcast.2, hmem] at hwp
    exact wasm_post_cast hft hrsEq.symm hpost ys hwp

private theorem hostAriscaFullMod_len : hostAriscaFullMod.fns.length = 47 := by rfl

private theorem hostAriscaFullMod_aigFn_mem :
    let f := hostAriscaFullMod.fns[45]'(by rw [hostAriscaFullMod_len]; decide)
    f ∈ hostAriscaFullMod.fns ∧ f.name = "arisca_full_solve_and_check_aig" ∧
      f.as = [i64, i64, i64, i64, i64, i64] ∧ f.rs = [i64] :=
  ⟨List.getElem_mem _, rfl, rfl, rfl⟩

private theorem hostAriscaFullMod_bytesFn_mem :
    let f := hostAriscaFullMod.fns[46]'(by rw [hostAriscaFullMod_len]; decide)
    f ∈ hostAriscaFullMod.fns ∧ f.name = "arisca_full_solve_and_check_bytes" ∧
      f.as = [i64, i64, i64, i64, i64] ∧ f.rs = [i64] :=
  ⟨List.getElem_mem _, rfl, rfl, rfl⟩

private theorem wasmSolveAig_fnSpec_to_legalEnv {T : Target} {lt : LegalTarget} {h : T.mach.Host}
    {guestBound : Nat}
    (h8 : lt.legalTys i8 = [i8]) (h32 : lt.legalTys i32 = [i32])
    (h64 : lt.legalTys i64 = [i64])
    (hguest : T.FnSpec h "arisca_wasm_solve_aig" wasmSolveAigSpec guestBound 0) :
    ∀ p ∈ [(wasmGuestExtern.sig, guestBound)],
      T.FnSpec h p.1.1
        (legalEnv lt (Env.ofModule hostAriscaFullMod fullEnv) p.1.1 p.1.2.1 p.1.2.2) p.2 0 := by
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  subst hp
  dsimp only [wasmGuestExtern, Extern.sig]
  refine Target.FnSpec.of_spec T hguest ?_
  rintro args m Q X ⟨as₀, bs₀, has₀, hbs₀, xs₀, P₀, E₀, hxs₀, hQ₀, _, ⟨_, hfull⟩⟩
  have hnot : "arisca_wasm_solve_aig" ∉ ariscaSpecTable.map SpecEntry.name := by decide
  have htail := env_ofTable_append_of_not_mem_left hnot hfull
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

private theorem fullEnv_entry_aig_fnSpec {T : Target} {lt : LegalTarget} {h : T.mach.Host}
    {bound : Nat}
    (h8 : lt.legalTys i8 = [i8]) (h32 : lt.legalTys i32 = [i32])
    (h64 : lt.legalTys i64 = [i64])
    (hf : T.FnSpec h "arisca_full_solve_and_check_aig"
      (legalEnv lt (Env.ofModule hostAriscaFullMod fullEnv) "arisca_full_solve_and_check_aig"
        (lt.legalSig [i64, i64, i64, i64, i64, i64]) (lt.legalSig [i64])) bound 0) :
    T.FnSpec h "arisca_full_solve_and_check_aig" ariscaFullSolveAndCheckAigSpec bound 0 := by
  have hasL : lt.legalSig [i64, i64, i64, i64, i64, i64] = [i64, i64, i64, i64, i64, i64] :=
    legalSig_eq_of_all_basic h8 h32 h64 _ (by decide)
  have hbsL : lt.legalSig [i64] = [i64] := legalSig_eq_of_all_basic h8 h32 h64 _ (by decide)
  have hmem : ("arisca_full_solve_and_check_aig", [i64, i64, i64, i64, i64, i64], [i64]) ∈
      hostAriscaFullMod.sigs := by
    rw [Module.sigs]
    have h45 := hostAriscaFullMod_aigFn_mem
    have hsig : ("arisca_full_solve_and_check_aig", [i64, i64, i64, i64, i64, i64], [i64]) =
        (hostAriscaFullMod.fns[45]'(by rw [hostAriscaFullMod_len]; decide)).sig := by
      simp [Fn.sig, h45.2.1, h45.2.2.1, h45.2.2.2]
    rw [hsig]
    exact List.mem_append_left _ (List.mem_map_of_mem h45.1)
  have hsrc := fnSpec_of_legalEnv_legalSig_eq_noExit hasL hbsL hmem
    (fun args m Q X X' hp => fullEnv_noExit _ _ _ args m Q X X' hp) hf
  exact Target.FnSpec.of_spec T hsrc (fullEnv_row_at 45 _)

private theorem fullEnv_entry_bytes_fnSpec {T : Target} {lt : LegalTarget} {h : T.mach.Host}
    {bound : Nat}
    (h8 : lt.legalTys i8 = [i8]) (h32 : lt.legalTys i32 = [i32])
    (h64 : lt.legalTys i64 = [i64])
    (hf : T.FnSpec h "arisca_full_solve_and_check_bytes"
      (legalEnv lt (Env.ofModule hostAriscaFullMod fullEnv) "arisca_full_solve_and_check_bytes"
        (lt.legalSig [i64, i64, i64, i64, i64]) (lt.legalSig [i64])) bound 0) :
    T.FnSpec h "arisca_full_solve_and_check_bytes" ariscaFullSolveAndCheckBytesSpec bound 0 := by
  have hasL : lt.legalSig [i64, i64, i64, i64, i64] = [i64, i64, i64, i64, i64] :=
    legalSig_eq_of_all_basic h8 h32 h64 _ (by decide)
  have hbsL : lt.legalSig [i64] = [i64] := legalSig_eq_of_all_basic h8 h32 h64 _ (by decide)
  have hmem : ("arisca_full_solve_and_check_bytes", [i64, i64, i64, i64, i64], [i64]) ∈
      hostAriscaFullMod.sigs := by
    rw [Module.sigs]
    have h46 := hostAriscaFullMod_bytesFn_mem
    have hsig : ("arisca_full_solve_and_check_bytes", [i64, i64, i64, i64, i64], [i64]) =
        (hostAriscaFullMod.fns[46]'(by rw [hostAriscaFullMod_len]; decide)).sig := by
      simp [Fn.sig, h46.2.1, h46.2.2.1, h46.2.2.2]
    rw [hsig]
    exact List.mem_append_left _ (List.mem_map_of_mem h46.1)
  have hsrc := fnSpec_of_legalEnv_legalSig_eq_noExit hasL hbsL hmem
    (fun args m Q X X' hp => fullEnv_noExit _ _ _ args m Q X X' hp) hf
  exact Target.FnSpec.of_spec T hsrc (fullEnv_row_at 46 _)

private theorem hostAriscaFullMod_wpAll :
    ∀ f ∈ hostAriscaFullMod.fns, ∀ xs m Q X,
      fullEnv f.name f.as f.rs xs m Q X → Func.wp fullEnv f.body xs m Q X := by
  intro f hf xs m Q X hsp
  obtain ⟨pre, post, hsplit⟩ := List.append_of_mem hf
  exact (hostAriscaFullMod_ok.fnsOk pre f post hsplit).2.2 xs m Q X hsp

private theorem hostCert_entries_of_guestFnSpec
    {T : Target} [PostPairOk T] {L : TargetLayout T} {lt : LegalTarget}
    {hcl : Rega.LabelClean T.toIsa}
    {guestBound maxBH : Nat}
    (hostCert : LinkedCert T L lt hcl hostAriscaFullMod
      [(wasmGuestExtern.sig, guestBound)] [] 0 maxBH)
    (h : T.mach.Host) (k_h : Nat)
    (hc_h : hostCert.code.IsInfixAt (T.mach.prog h) k_h)
    (hu : T.LabelsUnique h)
    (h8 : lt.legalTys i8 = [i8]) (h32 : lt.legalTys i32 = [i32])
    (h64 : lt.legalTys i64 = [i64])
    (hguest : T.FnSpec h "arisca_wasm_solve_aig" wasmSolveAigSpec guestBound 0) :
    (T.Defined h "arisca_full_solve_and_check_aig" ∧
      T.FnSpec h "arisca_full_solve_and_check_aig" ariscaFullSolveAndCheckAigSpec
        (hostCert.bound "arisca_full_solve_and_check_aig") 0) ∧
    (T.Defined h "arisca_full_solve_and_check_bytes" ∧
      T.FnSpec h "arisca_full_solve_and_check_bytes" ariscaFullSolveAndCheckBytesSpec
        (hostCert.bound "arisca_full_solve_and_check_bytes") 0) := by
  have hextU :
      (∀ p ∈ [(wasmGuestExtern.sig, guestBound)],
        ∀ q ∈ [(wasmGuestExtern.sig, guestBound)], p.1.1 = q.1.1 → p.2 = q.2) ∧
      (∀ p ∈ [(wasmGuestExtern.sig, guestBound)], p.1.1 ∉ hostAriscaFullMod.fns.map Fn.name) := by
    refine ⟨?_, ?_⟩
    · intro p hp q hq _; simp at hp hq; subst hp; subst hq; rfl
    · intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      subst hp; dsimp only [wasmGuestExtern, Extern.sig]; decide
  have hextH := wasmSolveAig_fnSpec_to_legalEnv h8 h32 h64 hguest
  have h45 := hostAriscaFullMod_aigFn_mem
  have h46 := hostAriscaFullMod_bytesFn_mem
  have hAig := hostCert.fnSpec h fullEnv k_h hc_h hu hostAriscaFullMod_checkAcyclic
    hostAriscaFullMod_wf hostAriscaFullMod_wpAll hextH hextU (fun _ hx => nomatch hx) h45.1
  have hBytes := hostCert.fnSpec h fullEnv k_h hc_h hu hostAriscaFullMod_checkAcyclic
    hostAriscaFullMod_wf hostAriscaFullMod_wpAll hextH hextU (fun _ hx => nomatch hx) h46.1
  rw [h45.2.1, h45.2.2.1, h45.2.2.2] at hAig
  rw [h46.2.1, h46.2.2.1, h46.2.2.2] at hBytes
  exact ⟨⟨hAig.1, fullEnv_entry_aig_fnSpec h8 h32 h64 hAig.2⟩,
    ⟨hBytes.1, fullEnv_entry_bytes_fnSpec h8 h32 h64 hBytes.2⟩⟩

/-! ## 2. Multi-Chunk `.acyc` Embedding of `WasmSandboxEnv` into `semChunks` -/

mutual
private theorem expr_callsOk_mono {allowed₁ allowed₂ : List SigEntry} {exits : List Sym}
    {rs : List Ty} (hsub : ∀ s, s ∈ allowed₁ → s ∈ allowed₂) :
    (e : Expr (fun _ => Unit) (fun _ => Unit) rs) →
    e.callsOk allowed₁ exits → e.callsOk allowed₂ exits
  | .let_ _ k, h => expr_callsOk_mono hsub (k (Tup.units _)) h
  | .load _ _ k, h => expr_callsOk_mono hsub (k ()) h
  | .store _ _ k, h => expr_callsOk_mono hsub k h
  | .call _ _ k, h => ⟨hsub _ h.1, expr_callsOk_mono hsub (k (Tup.units _)) h.2⟩
  | .jnz _ t e, h => ⟨expr_callsOk_mono hsub t h.1, expr_callsOk_mono hsub e h.2⟩
  | .jump _ _, _ | .ret _, _ | .hlt, _ => trivial
  | .exit _ _, h => h
  | .group bodies k, h =>
      ⟨blocks_callsOk_mono hsub (bodies (Tup.units _)) h.1,
       expr_callsOk_mono hsub (k (Tup.units _)) h.2⟩

private theorem blocks_callsOk_mono {allowed₁ allowed₂ : List SigEntry} {exits : List Sym}
    {rs : List Ty} (hsub : ∀ s, s ∈ allowed₁ → s ∈ allowed₂) :
    {sig : List (List Ty)} → (bs : Blocks (fun _ => Unit) (fun _ => Unit) rs sig) →
    bs.callsOk allowed₁ exits → bs.callsOk allowed₂ exits
  | _, .nil, _ => trivial
  | _, .cons b bs, h =>
      ⟨expr_callsOk_mono hsub (b (Tup.units _)) h.1, blocks_callsOk_mono hsub bs h.2⟩
end

private theorem fn_callsOk_of_checkAcyclic {M : Module} (hacyc : M.checkAcyclic = true)
    {f : Fn} (hf : f ∈ M.fns) : f.callsOk M.sigs M.exits := by
  simp only [Module.checkAcyclic, Bool.and_eq_true] at hacyc
  obtain ⟨pre, post, hsplit⟩ := List.append_of_mem hf
  have hpre := Module.checkFnsCallsOk_ok M.exits (M.externs.map Extern.sig) [] M.fns
    pre f post hacyc.2 hsplit
  simp only [List.nil_append] at hpre
  refine expr_callsOk_mono (fun s hs => ?_) _ hpre
  rw [Module.sigs]
  rcases List.mem_append.mp hs with h1 | h2
  · exact List.mem_append_left _
      (by rw [hsplit, List.map_append]; exact List.mem_append_left _ h1)
  · exact List.mem_append_right _ h2

private theorem wasm_subset_wp_any {wm : WModule} (hv : validateModule wm = true)
    (haux : wm.auxBytes = 0) {f : Fn} (hf : f ∈ (lowerModule wm).fns) :
    ∀ xs m Q X, WasmSandboxEnvAny wm f.name f.as f.rs xs m Q X →
      Func.wp (WasmSandboxEnvAny wm) f.body xs m Q X := by
  have hscc := lowerModule_moduleSccOk hv haux (fun _ _ _ _ _ _ _ => False)
  intro xs m Q X ⟨i, hsp⟩
  have hfnOk := hscc.fnsOk f hf
  refine wp_env_agree_of_callsOk
    (hfnOk.1 Val (fun _ => Unit) Cont (fun _ => Unit) xs (Tup.units f.as))
    hfnOk.2.1 (fun g as bs _ xs' m' P' E' hst => ?_) m (hfnOk.2.2 (0, i) xs m Q X hsp)
  rcases hst with ⟨_, i', _, _, hrec⟩ | ⟨hex, _⟩
  · exact ⟨i'.2, hrec⟩
  · simp [lowerModule] at hex

private theorem wasmSandboxEnv_le_semChunks_gen {T : Target} {lt : LegalTarget}
    {wm : WModule} (hv : validateModule wm = true) (haux : wm.auxBytes = 0) :
    ∀ (chunks : List (Chunk T lt [] 0)) (extSigs : List SigEntry) (Γ₀ : LeanQbe.T.Env),
      (∀ c ∈ chunks, ∃ cc, c = .acyc cc) →
      checkChunksCalls [] extSigs chunks = true →
      (∀ f ∈ sccChunksFns chunks, ∃ g ∈ (lowerModule wm).fns, f = g ∨ f = Fn.renorm g) →
      (∀ i, Env.le (Env.restrict (WasmSandboxEnv wm i) extSigs) Γ₀) →
      ∀ i, Env.le
        (Env.restrict (WasmSandboxEnv wm i) ((sccChunksFns chunks).map Fn.sig ++ extSigs))
        (semChunks extSigs Γ₀ chunks)
  | [], extSigs, Γ₀, _, _, _, hprev, i => by
      simpa only [sccChunksFns, List.map_nil, List.nil_append, semChunks] using hprev i
  | c :: cs, extSigs, Γ₀, hacyc, hcalls, hsub, hprev, i => by
      obtain ⟨cc, rfl⟩ := hacyc c List.mem_cons_self
      dsimp only [checkChunksCalls, Chunk.callsOk] at hcalls
      simp only [Bool.and_eq_true] at hcalls
      let M : Module := ⟨cc.fs, externsOfSigs extSigs, []⟩
      have hMacyc : M.checkAcyclic = true := hcalls.1
      have hsccW := lowerModule_moduleSccOk hv haux (fun _ _ _ _ _ _ _ => False)
      have hMscc : ModuleSccOk wasmLexRecIdx (WasmSandboxLexEnv wm) Γ₀ false M := by
        refine ⟨Module.namesNodup_of_checkNamesNodup
          (by simp only [Module.checkAcyclic, Bool.and_eq_true] at hMacyc; exact hMacyc.1),
          fun f hf => ?_⟩
        obtain ⟨g, hfwm, hfg⟩ := hsub f (List.mem_append_left _ hf)
        have hfnOk := hsccW.fnsOk g hfwm
        have hfwf : f.Wf := by
          rcases hfg with rfl | rfl
          · exact hfnOk.1
          · exact Func.renorm_wf g.body
        have hcallsM : f.callsOk M.sigs [] := fn_callsOk_of_checkAcyclic hMacyc hf
        refine ⟨hfwf, hcallsM, fun j xs m Q X hsp => ?_⟩
        let envJ := Env.stepIdx wasmLexRecIdx ((lowerModule wm).fns.map Fn.sig)
          ((lowerModule wm).externs.map Extern.sig) (WasmSandboxLexEnv wm)
          (fun _ _ _ _ _ _ _ => False) false j
        have hwpF : Func.wp envJ f.body xs m Q X := by
          rcases hfg with rfl | rfl
          · exact hfnOk.2.2 j xs m Q X hsp
          · exact Func.renorm_spec hfnOk.1 (hfnOk.2.2 j xs m Q X hsp)
        refine wp_env_agree_of_callsOk
          (hfwf Val (fun _ => Unit) Cont (fun _ => Unit) xs (Tup.units f.as))
          hcallsM (fun g' as bs hgM xs' m' P' E' hst => ?_) m hwpF
        rcases hst with ⟨_, j', hlt, _, hrec⟩ | ⟨hex, _⟩
        · rw [Module.sigs] at hgM
          rcases List.mem_append.mp hgM with hmf | hme
          · exact Or.inl ⟨hmf, j', hlt, Or.inl rfl, hrec⟩
          · have hme' : (g', as, bs) ∈ extSigs := by rwa [externsOfSigs_map_sig] at hme
            exact Or.inr ⟨hme, hprev j'.2 g' as bs xs' m' P' E' ⟨hme', hrec⟩⟩
        · simp [lowerModule] at hex
      have hle_M : ∀ j, Env.le (Env.restrict (WasmSandboxEnv wm j) (M.fns.map Fn.sig))
          (Env.semScc M Γ₀) := fun j => moduleSccOk_le_semScc hMscc (0, j)
      have hprev' : ∀ j, Env.le
          (Env.restrict (WasmSandboxEnv wm j) (cc.fs.map Fn.sig ++ extSigs))
          ((Chunk.acyc cc).sem extSigs Γ₀) := by
        intro j g as bs xs m Q X ⟨hmem, hsp⟩
        dsimp only [Chunk.sem, Env.sccStep]
        rcases List.mem_append.mp hmem with h1 | h2
        · exact Or.inl ⟨h1, hle_M j g as bs xs m Q X ⟨h1, hsp⟩⟩
        · refine Or.inr ⟨?_, hprev j g as bs xs m Q X ⟨h2, hsp⟩⟩
          rw [externsOfSigs_map_sig]; exact h2
      have hih := wasmSandboxEnv_le_semChunks_gen hv haux cs (cc.fs.map Fn.sig ++ extSigs)
        ((Chunk.acyc cc).sem extSigs Γ₀)
        (fun c' hc' => hacyc c' (List.mem_cons_of_mem _ hc'))
        hcalls.2
        (fun f hf => hsub f (List.mem_append_right _ hf))
        hprev' i
      intro g as bs xs m Q X ⟨hmem, hsp⟩
      dsimp only [semChunks, Chunk.fns]
      refine hih g as bs xs m Q X ⟨?_, hsp⟩
      dsimp only [sccChunksFns, Chunk.fns] at hmem
      simp only [List.map_append, List.mem_append] at hmem ⊢
      rcases hmem with (h1 | h2) | h3
      · exact Or.inr (Or.inl h1)
      · exact Or.inl h2
      · exact Or.inr (Or.inr h3)

/-- Any validated Wasm module's `WasmSandboxEnv` embeds into `semChunks` across any sequence of
`.acyc` chunks whose functions come from `(lowerModule wm).fns` and pass `checkChunksCalls`. -/
theorem wasmSandboxEnv_le_semChunks {T : Target} {lt : LegalTarget}
    {wm : WModule} (hv : validateModule wm = true) (haux : wm.auxBytes = 0)
    (chunks : List (Chunk T lt [] 0)) (extSigs : List SigEntry) (Γ₀ : LeanQbe.T.Env)
    (hacyc : ∀ c ∈ chunks, ∃ cc, c = .acyc cc)
    (hcalls : checkChunksCalls [] extSigs chunks = true)
    (hsub : ∀ f ∈ sccChunksFns chunks, f ∈ (lowerModule wm).fns)
    (hprev : ∀ i, Env.le (Env.restrict (WasmSandboxEnv wm i) extSigs) Γ₀)
    (i : Nat) :
    Env.le
      (Env.restrict (WasmSandboxEnv wm i) ((sccChunksFns chunks).map Fn.sig ++ extSigs))
      (semChunks extSigs Γ₀ chunks) :=
  wasmSandboxEnv_le_semChunks_gen hv haux chunks extSigs Γ₀ hacyc hcalls
    (fun f hf => ⟨f, hsub f hf, Or.inl rfl⟩) hprev i

/-- Any validated Wasm module's `WasmSandboxEnv` embeds into `semChunks` across `.acyc` chunks
containing `Fn.renorm`-materialized copies of `(lowerModule wm).fns`. -/
theorem wasmSandboxEnv_le_semChunks_renorm {T : Target} {lt : LegalTarget}
    {wm : WModule} (hv : validateModule wm = true) (haux : wm.auxBytes = 0)
    (chunks : List (Chunk T lt [] 0)) (extSigs : List SigEntry) (Γ₀ : LeanQbe.T.Env)
    (hacyc : ∀ c ∈ chunks, ∃ cc, c = .acyc cc)
    (hcalls : checkChunksCalls [] extSigs chunks = true)
    (hsub : ∀ f ∈ sccChunksFns chunks, ∃ g ∈ (lowerModule wm).fns, f = Fn.renorm g)
    (hprev : ∀ i, Env.le (Env.restrict (WasmSandboxEnv wm i) extSigs) Γ₀)
    (i : Nat) :
    Env.le
      (Env.restrict (WasmSandboxEnv wm i) ((sccChunksFns chunks).map Fn.sig ++ extSigs))
      (semChunks extSigs Γ₀ chunks) :=
  wasmSandboxEnv_le_semChunks_gen hv haux chunks extSigs Γ₀ hacyc hcalls
    (fun f hf => let ⟨g, hg, hfg⟩ := hsub f hf; ⟨g, hg, Or.inr hfg⟩) hprev i

/-! ## 3. Target-Generic Linked Single-Call Soundness Theorems (`<= std3`) -/

/-- **Target-generic `T.FnSpec` composition theorem (acyclic `LinkedCert` form):**
Composes ANY `decodeNormalizeAndLowerWasm`-accepted Wasm guest compiled in ANY topological order
`topoMod` (`topoMod.checkAcyclic = true`, `∀ f ∈ topoMod.fns, f ∈ qm.fns`) with
`hostAriscaFullMod` (`hostCert`) sharing a machine-code host `h` (`IsInfixAt` + `LabelsUnique`),
using `Target.FnSpec.mono_stack` so `hostCert` can fix any uniform `guestBound`
(`guestCert.bound "arisca_wasm_solve_aig" ≤ guestBound`), producing verified `T.FnSpec` contracts
for both `"arisca_full_solve_and_check_aig"` and `"arisca_full_solve_and_check_bytes"`. -/
theorem linked_full_fnSpec
    {T : Target} [PostPairOk T] {L : TargetLayout T} {lt : LegalTarget}
    {hcl : Rega.LabelClean T.toIsa}
    {maxBG maxBH guestBound : Nat} {cfg : WNormConfig}
    {bs : ByteArray} {wm : WModule} {qm topoMod : Module}
    (hdec : decodeNormalizeAndLowerWasm cfg bs = .ok (wm, qm)) (haux : wm.auxBytes = 0)
    (hsub : ∀ f ∈ topoMod.fns, f ∈ qm.fns)
    (hacycG : topoMod.checkAcyclic = true)
    (hextG : topoMod.externs = []) (hexitG : topoMod.exits = [])
    {wf : WFunc} (hwf : wf ∈ wm.funcs) (hname : wf.name = "arisca_wasm_solve_aig")
    (hmem : wm.memory.isSome = true)
    (hft : ((wm.types[wf.typeIdx]?).getD {}) = ⟨[.i32, .i32, .i32], [.i32]⟩)
    (hmemTopo : lowerFn wm wf ∈ topoMod.fns)
    (guestCert : LinkedCert T L lt hcl topoMod [] [] 0 maxBG)
    (hbound : guestCert.bound "arisca_wasm_solve_aig" ≤ guestBound)
    (hbound64 : guestBound + T.frame.raBytes ≤ 2 ^ 64)
    (hostCert : LinkedCert T L lt hcl hostAriscaFullMod
      [(wasmGuestExtern.sig, guestBound)] [] 0 maxBH)
    (h : T.mach.Host) (k_g k_h : Nat)
    (hc_g : guestCert.code.IsInfixAt (T.mach.prog h) k_g)
    (hc_h : hostCert.code.IsInfixAt (T.mach.prog h) k_h)
    (hu : T.LabelsUnique h)
    (h8 : lt.legalTys i8 = [i8]) (h32 : lt.legalTys i32 = [i32])
    (h64 : lt.legalTys i64 = [i64]) :
    (T.Defined h "arisca_full_solve_and_check_aig" ∧
      T.FnSpec h "arisca_full_solve_and_check_aig" ariscaFullSolveAndCheckAigSpec
        (hostCert.bound "arisca_full_solve_and_check_aig") 0) ∧
    (T.Defined h "arisca_full_solve_and_check_bytes" ∧
      T.FnSpec h "arisca_full_solve_and_check_bytes" ariscaFullSolveAndCheckBytesSpec
        (hostCert.bound "arisca_full_solve_and_check_bytes") 0) := by
  obtain ⟨hval, rfl⟩ := decodeNormalizeAndLowerWasm_ok hdec
  have hwfG : ∀ f ∈ topoMod.fns, f.Wf := fun f hf => lowerModule_wf wm f (hsub f hf)
  have hlegG : LegalSigAll lt topoMod.fns := fun f hf =>
    lowerModule_legalSig wm h32 h64 f (hsub f hf)
  have hwpG : ∀ f ∈ topoMod.fns, ∀ xs m Q X,
      WasmSandboxEnvAny wm f.name f.as f.rs xs m Q X →
      Func.wp (WasmSandboxEnvAny wm) f.body xs m Q X := fun f hf =>
    wasm_subset_wp_any hval haux (hsub f hf)
  have hfnG : T.Defined h wf.name ∧ T.FnSpec h wf.name
      (WasmSandboxEnvAny wm wf.name (lowerFn wm wf).as (lowerFn wm wf).rs)
      (guestCert.bound wf.name) 0 := by
    cases topoMod with
    | mk fns exts exits =>
      dsimp only at hextG hexitG
      subst hextG; subst hexitG
      exact guestCert.fnSpec_noExit_of_legalSigAll h (WasmSandboxEnvAny wm) k_g hc_g hu
        hacycG hwfG hlegG hwpG hmemTopo (fun _ _ _ _ _ x => x)
  have hguestRaw : T.FnSpec h "arisca_wasm_solve_aig" wasmSolveAigSpec
      (guestCert.bound "arisca_wasm_solve_aig") 0 := by
    have hftEq : (lowerFn wm wf).as = [i64, i64, i32, i32, i32] ∧
        (lowerFn wm wf).rs = [i32, i64, i32] := by
      dsimp only [lowerFn, wasmAbiParams, wasmAbiResults]; rw [hft]; exact ⟨rfl, rfl⟩
    rw [hname, hftEq.1, hftEq.2] at hfnG
    exact Target.FnSpec.of_spec T hfnG.2 fun xs m Q X hsp =>
      ⟨xs.2.1.toNat, wasmSolveAigSpec_to_sandbox hwf hname hmem hft
        (by rcases hsp with ⟨mb, ml, mc, R, hi, hp⟩; exact ⟨mb, ml, mc, R, hi, hp⟩)⟩
  have hguest : T.FnSpec h "arisca_wasm_solve_aig" wasmSolveAigSpec guestBound 0 :=
    Target.FnSpec.mono_stack T hguestRaw hbound hbound64
  exact hostCert_entries_of_guestFnSpec hostCert h k_h hc_h hu h8 h32 h64 hguest

private theorem env_cast_sig {Γ : LeanQbe.T.Env} {nm : Sym} {as as' bs bs' : List Ty}
    (ha : as' = as) (hb : bs' = bs) {xs : Tup Val as'} {m : Mem 64} {Q : Post bs'} {X : XPost}
    (h : Γ nm as' bs' xs m Q X) : Γ nm as bs (ha ▸ xs) m (hb ▸ Q) X := by
  subst ha; subst hb; exact h

private theorem linked_scc_chunks_full_fnSpec_core
    {T : Target} [PostPairOk T] {L : TargetLayout T} {lt : LegalTarget}
    {hcl : Rega.LabelClean T.toIsa}
    {maxBH guestBound : Nat} {wm : WModule}
    (hval : validateModule wm = true) (haux : wm.auxBytes = 0)
    {wf : WFunc} (hwf : wf ∈ wm.funcs) (hname : wf.name = "arisca_wasm_solve_aig")
    (hmem : wm.memory.isSome = true)
    (hft : ((wm.types[wf.typeIdx]?).getD {}) = ⟨[.i32, .i32, .i32], [.i32]⟩)
    (guestChunks : List (Chunk T lt [] 0))
    (hacyc : ∀ c ∈ guestChunks, ∃ cc, c = .acyc cc)
    (hsub : ∀ f ∈ sccChunksFns guestChunks,
      ∃ g ∈ (lowerModule wm).fns, f = g ∨ f = Fn.renorm g)
    (hchkExt : checkSccChunksExt [] guestChunks = true)
    (hcalls : checkChunksCalls [] [] guestChunks = true)
    (hnd : ((sccChunksFns guestChunks).map Fn.name).Nodup)
    {cEntry : Chunk T lt [] 0} (hcEntry : cEntry ∈ guestChunks)
    {fEntry : Fn} (hfEntry : fEntry ∈ cEntry.fns)
    (hfEntryEq : fEntry = lowerFn wm wf ∨ fEntry = Fn.renorm (lowerFn wm wf))
    (hbound : cEntry.bound "arisca_wasm_solve_aig" ≤ guestBound)
    (hbound64 : guestBound + T.frame.raBytes ≤ 2 ^ 64)
    (hostCert : LinkedCert T L lt hcl hostAriscaFullMod
      [(wasmGuestExtern.sig, guestBound)] [] 0 maxBH)
    (h : T.mach.Host) (k_g k_h : Nat)
    (hc_g : (sccChunksCode guestChunks).IsInfixAt (T.mach.prog h) k_g)
    (hc_h : hostCert.code.IsInfixAt (T.mach.prog h) k_h)
    (hu : T.LabelsUnique h)
    (h8 : lt.legalTys i8 = [i8]) (h32 : lt.legalTys i32 = [i32])
    (h64 : lt.legalTys i64 = [i64]) :
    (T.Defined h "arisca_full_solve_and_check_aig" ∧
      T.FnSpec h "arisca_full_solve_and_check_aig" ariscaFullSolveAndCheckAigSpec
        (hostCert.bound "arisca_full_solve_and_check_aig") 0) ∧
    (T.Defined h "arisca_full_solve_and_check_bytes" ∧
      T.FnSpec h "arisca_full_solve_and_check_bytes" ariscaFullSolveAndCheckBytesSpec
        (hostCert.bound "arisca_full_solve_and_check_bytes") 0) := by
  have hwfQ : ∀ f ∈ sccChunksFns guestChunks, f.Wf := fun f hf => by
    obtain ⟨g, hgm, hfg⟩ := hsub f hf
    have hgwf := lowerModule_wf wm g hgm
    rcases hfg with rfl | rfl
    · exact hgwf
    · exact Func.renorm_wf g.body
  have hsuppQ : ∀ f ∈ sccChunksFns guestChunks, (f.earlyOpt).body.supportsSource lt = true := by
    have aux : ∀ (cs : List (Chunk T lt [] 0)),
        (∀ c ∈ cs, ∃ cc, c = .acyc cc) →
        ∀ f ∈ sccChunksFns cs, (f.earlyOpt).body.supportsSource lt = true := by
      intro cs hcs f hf
      induction cs with
      | nil => simp [sccChunksFns] at hf
      | cons c rest ih =>
        obtain ⟨cc, rfl⟩ := hcs c List.mem_cons_self
        dsimp only [sccChunksFns, Chunk.fns] at hf
        rcases List.mem_append.mp hf with h1 | h2
        · exact cc.compiled.supportsSource f h1
        · exact ih (fun c' hc' => hcs c' (List.mem_cons_of_mem _ hc')) h2
    exact aux guestChunks hacyc
  have hnd' : ((sccChunksFns guestChunks).map Fn.name ++ ([] : List SigEntry).map Prod.fst).Nodup :=
    by simpa only [List.map_nil, List.append_nil] using hnd
  have hres := linkChunks_fnSpec h [] [] (fun _ _ _ _ _ _ _ => False) guestChunks k_g hc_g hu
    hchkExt hcalls hnd' hwfQ hsuppQ (fun _ hx => nomatch hx) (fun _ hx => nomatch hx)
    (fun _ hx => nomatch hx) (fun _ hx => nomatch hx) cEntry hcEntry fEntry hfEntry
  have hmemAll : fEntry ∈ sccChunksFns guestChunks := by
    have aux : ∀ (cs : List (Chunk T lt [] 0)), cEntry ∈ cs → fEntry ∈ sccChunksFns cs := by
      intro cs hcs
      induction cs with
      | nil => nomatch hcs
      | cons c rest ih =>
        rcases List.mem_cons.mp hcs with rfl | hrest
        · exact List.mem_append_left _ hfEntry
        · exact List.mem_append_right _ (ih hrest)
    exact aux guestChunks hcEntry
  have hfSigFields : fEntry.name = (lowerFn wm wf).name ∧
      fEntry.as = (lowerFn wm wf).as ∧ fEntry.rs = (lowerFn wm wf).rs ∧
      fEntry.sig = (lowerFn wm wf).sig := by
    rcases hfEntryEq with rfl | rfl <;> exact ⟨rfl, rfl, rfl, rfl⟩
  have hftEq : (lowerFn wm wf).as = [i64, i64, i32, i32, i32] ∧
      (lowerFn wm wf).rs = [i32, i64, i32] := by
    dsimp only [lowerFn, wasmAbiParams, wasmAbiResults]; rw [hft]; exact ⟨rfl, rfl⟩
  have hasL : lt.legalSig [i64, i64, i32, i32, i32] = [i64, i64, i32, i32, i32] :=
    legalSig_eq_of_all_basic h8 h32 h64 _ (by decide)
  have hbsL : lt.legalSig [i32, i64, i32] = [i32, i64, i32] :=
    legalSig_eq_of_all_basic h8 h32 h64 _ (by decide)
  have hle_sem := wasmSandboxEnv_le_semChunks_gen hval haux guestChunks []
    (fun _ _ _ _ _ _ _ => False) hacyc hcalls hsub (fun _ _ _ _ _ _ _ _ h0 => nomatch h0.1)
  have hguestRaw : T.FnSpec h "arisca_wasm_solve_aig" wasmSolveAigSpec
      (cEntry.bound "arisca_wasm_solve_aig") 0 := by
    have hspG := hres.2
    have hnmG : fEntry.name = "arisca_wasm_solve_aig" := hfSigFields.1.trans hname
    have hnmW : (lowerFn wm wf).name = "arisca_wasm_solve_aig" := hname
    rw [hfSigFields.1, hfSigFields.2.1, hfSigFields.2.2.1] at hspG
    rw [hnmW, hftEq.1, hftEq.2, hasL, hbsL] at hspG
    refine Target.FnSpec.of_spec T hspG ?_
    rintro xs m Q X hsp
    have hsb := wasmSolveAigSpec_to_sandbox hwf hname hmem hft
      (by rcases hsp with ⟨mb, ml, mc, R, hi, hp⟩; exact ⟨mb, ml, mc, R, hi, hp⟩)
    have hsigMem : ("arisca_wasm_solve_aig", [i64, i64, i32, i32, i32], [i32, i64, i32]) ∈
        (sccChunksFns guestChunks).map Fn.sig ++ [] := by
      rw [List.append_nil]
      have hsigEq : ("arisca_wasm_solve_aig", [i64, i64, i32, i32, i32], [i32, i64, i32]) =
          fEntry.sig := by
        simp [Fn.sig, hnmG, hfSigFields.2.1, hfSigFields.2.2.1, hftEq.1, hftEq.2]
      rw [hsigEq]
      exact List.mem_map_of_mem hmemAll
    have hsem := hle_sem xs.2.1.toNat _ _ _ xs m Q (fun _ _ _ _ => False) ⟨hsigMem, hsb⟩
    refine ⟨[i64, i64, i32, i32, i32], [i32, i64, i32], hasL, hbsL, xs, Q,
      (fun _ _ _ _ => False), ?_, ?_, ?_, ?_⟩
    · have hc := encodeTup_eq_cast_of_legalSig_eq hasL xs
      rw [hc, cast_cast, cast_eq]
    · rintro ys m' ⟨xs', hxs', hq⟩
      have hc := encodeTup_eq_cast_of_legalSig_eq hbsL xs'
      rw [hc] at hxs'
      subst hxs'
      simpa only [cast_cast, cast_eq] using hq
    · rintro _ _ _ _ ⟨_, _, _, _, hx⟩
      exact False.elim hx
    · refine ⟨hnmG.symm, (hfSigFields.2.1.trans hftEq.1).symm,
        (hfSigFields.2.2.1.trans hftEq.2).symm, ?_⟩
      exact env_cast_sig (hfSigFields.2.1.trans hftEq.1).symm
        (hfSigFields.2.2.1.trans hftEq.2).symm
        (by rw [hnmW] at hfSigFields; rw [hfSigFields.1]; exact hsem)
  have hguest : T.FnSpec h "arisca_wasm_solve_aig" wasmSolveAigSpec guestBound 0 :=
    Target.FnSpec.mono_stack T hguestRaw hbound hbound64
  exact hostCert_entries_of_guestFnSpec hostCert h k_h hc_h hu h8 h32 h64 hguest

/-- **Target-generic multi-chunk `MainLinkScc.linkChunks_fnSpec` composition theorem:**
Composes ANY multi-chunk `.acyc` compilation `guestChunks : List (Chunk T lt [] 0)` of a
`decodeNormalizeAndLowerWasm`-accepted Wasm guest with `hostCert` on any shared machine-code
host `h` (`IsInfixAt` + `LabelsUnique`), yielding verified `T.FnSpec` contracts for BOTH
`"arisca_full_solve_and_check_aig"` and `"arisca_full_solve_and_check_bytes"`. -/
theorem linked_scc_chunks_full_fnSpec
    {T : Target} [PostPairOk T] {L : TargetLayout T} {lt : LegalTarget}
    {hcl : Rega.LabelClean T.toIsa}
    {maxBH guestBound : Nat} {cfg : WNormConfig}
    {bs : ByteArray} {wm : WModule} {qm : Module}
    (hdec : decodeNormalizeAndLowerWasm cfg bs = .ok (wm, qm)) (haux : wm.auxBytes = 0)
    {wf : WFunc} (hwf : wf ∈ wm.funcs) (hname : wf.name = "arisca_wasm_solve_aig")
    (hmem : wm.memory.isSome = true)
    (hft : ((wm.types[wf.typeIdx]?).getD {}) = ⟨[.i32, .i32, .i32], [.i32]⟩)
    (guestChunks : List (Chunk T lt [] 0))
    (hacyc : ∀ c ∈ guestChunks, ∃ cc, c = .acyc cc)
    (hsub : ∀ f ∈ sccChunksFns guestChunks, f ∈ qm.fns)
    (hchkExt : checkSccChunksExt [] guestChunks = true)
    (hcalls : checkChunksCalls [] [] guestChunks = true)
    (hnd : ((sccChunksFns guestChunks).map Fn.name).Nodup)
    {cEntry : Chunk T lt [] 0} (hcEntry : cEntry ∈ guestChunks)
    (hfEntry : lowerFn wm wf ∈ cEntry.fns)
    (hbound : cEntry.bound "arisca_wasm_solve_aig" ≤ guestBound)
    (hbound64 : guestBound + T.frame.raBytes ≤ 2 ^ 64)
    (hostCert : LinkedCert T L lt hcl hostAriscaFullMod
      [(wasmGuestExtern.sig, guestBound)] [] 0 maxBH)
    (h : T.mach.Host) (k_g k_h : Nat)
    (hc_g : (sccChunksCode guestChunks).IsInfixAt (T.mach.prog h) k_g)
    (hc_h : hostCert.code.IsInfixAt (T.mach.prog h) k_h)
    (hu : T.LabelsUnique h)
    (h8 : lt.legalTys i8 = [i8]) (h32 : lt.legalTys i32 = [i32])
    (h64 : lt.legalTys i64 = [i64]) :
    (T.Defined h "arisca_full_solve_and_check_aig" ∧
      T.FnSpec h "arisca_full_solve_and_check_aig" ariscaFullSolveAndCheckAigSpec
        (hostCert.bound "arisca_full_solve_and_check_aig") 0) ∧
    (T.Defined h "arisca_full_solve_and_check_bytes" ∧
      T.FnSpec h "arisca_full_solve_and_check_bytes" ariscaFullSolveAndCheckBytesSpec
        (hostCert.bound "arisca_full_solve_and_check_bytes") 0) := by
  obtain ⟨hval, hqm⟩ := decodeNormalizeAndLowerWasm_ok hdec
  exact linked_scc_chunks_full_fnSpec_core hval haux hwf hname hmem hft guestChunks hacyc
    (fun f hf => ⟨f, hqm ▸ hsub f hf, Or.inl rfl⟩)
    hchkExt hcalls hnd hcEntry hfEntry (Or.inl rfl) hbound hbound64 hostCert
    h k_g k_h hc_g hc_h hu h8 h32 h64

/-- **`LinkedCertScc` direct-validated `Fn.renorm` composition theorem:**
Composes a `LinkedCertScc` guest certificate materialized via `TFlatFn` (`Fn.renorm`) over a
kernel-validated `wm : WModule` (`validateModule wm = true`) with `hostCert` on any shared host
`h`, with zero undischarged `decodeNormalizeAndLowerWasm` hypotheses. -/
theorem linked_certScc_full_fnSpec_of_validate_renorm
    {T : Target} [PostPairOk T] {L : TargetLayout T} {lt : LegalTarget}
    {hcl : Rega.LabelClean T.toIsa}
    {maxBG maxBH guestBound : Nat} {wm : WModule} {topoMod : Module}
    (hval : validateModule wm = true) (haux : wm.auxBytes = 0)
    (hsub : ∀ f ∈ topoMod.fns, ∃ g ∈ (lowerModule wm).fns, f = Fn.renorm g)
    {wf : WFunc} (hwf : wf ∈ wm.funcs) (hname : wf.name = "arisca_wasm_solve_aig")
    (hmem : wm.memory.isSome = true)
    (hft : ((wm.types[wf.typeIdx]?).getD {}) = ⟨[.i32, .i32, .i32], [.i32]⟩)
    (hmemTopo : Fn.renorm (lowerFn wm wf) ∈ topoMod.fns)
    (guestCert : LinkedCertScc T L lt hcl topoMod [] [] 0 maxBG [])
    (hacyc : ∀ c ∈ guestCert.chunks, ∃ cc, c = .acyc cc)
    (hbound : guestCert.bound "arisca_wasm_solve_aig" ≤ guestBound)
    (hbound64 : guestBound + T.frame.raBytes ≤ 2 ^ 64)
    (hostCert : LinkedCert T L lt hcl hostAriscaFullMod
      [(wasmGuestExtern.sig, guestBound)] [] 0 maxBH)
    (h : T.mach.Host) (k_g k_h : Nat)
    (hc_g : guestCert.code.IsInfixAt (T.mach.prog h) k_g)
    (hc_h : hostCert.code.IsInfixAt (T.mach.prog h) k_h)
    (hu : T.LabelsUnique h)
    (h8 : lt.legalTys i8 = [i8]) (h32 : lt.legalTys i32 = [i32])
    (h64 : lt.legalTys i64 = [i64]) :
    (T.Defined h "arisca_full_solve_and_check_aig" ∧
      T.FnSpec h "arisca_full_solve_and_check_aig" ariscaFullSolveAndCheckAigSpec
        (hostCert.bound "arisca_full_solve_and_check_aig") 0) ∧
    (T.Defined h "arisca_full_solve_and_check_bytes" ∧
      T.FnSpec h "arisca_full_solve_and_check_bytes" ariscaFullSolveAndCheckBytesSpec
        (hostCert.bound "arisca_full_solve_and_check_bytes") 0) := by
  have hp := checkLinkSccList_parts guestCert.linkCheck
  have hnd : ((sccChunksFns guestCert.chunks).map Fn.name).Nodup :=
    (List.nodup_append.mp hp.2.2.2.2.1).1
  have hmemScc : Fn.renorm (lowerFn wm wf) ∈ sccChunksFns guestCert.chunks :=
    guestCert.fns_eq ▸ hmemTopo
  have hex : ∃ c ∈ guestCert.chunks, Fn.renorm (lowerFn wm wf) ∈ c.fns := by
    have aux : ∀ (cs : List (Chunk T lt [] 0)),
        Fn.renorm (lowerFn wm wf) ∈ sccChunksFns cs →
        ∃ c ∈ cs, Fn.renorm (lowerFn wm wf) ∈ c.fns := by
      intro cs hcs
      induction cs with
      | nil => simp [sccChunksFns] at hcs
      | cons c rest ih =>
        dsimp only [sccChunksFns] at hcs
        rcases List.mem_append.mp hcs with h1 | h2
        · exact ⟨c, List.mem_cons_self, h1⟩
        · obtain ⟨c', hc', hf'⟩ := ih h2
          exact ⟨c', List.mem_cons_of_mem _ hc', hf'⟩
    exact aux guestCert.chunks hmemScc
  obtain ⟨cEntry, hcEntry, hfEntry⟩ := hex
  have hbeq : guestCert.bound "arisca_wasm_solve_aig" = cEntry.bound "arisca_wasm_solve_aig" := by
    have hnmMem : "arisca_wasm_solve_aig" ∈ cEntry.fns.map Fn.name := by
      have heqNm : (Fn.renorm (lowerFn wm wf)).name = "arisca_wasm_solve_aig" := hname
      rw [← heqNm]
      exact List.mem_map_of_mem hfEntry
    exact guestCert.bound_eq_chunk hcEntry hnmMem
  rw [hbeq] at hbound
  exact linked_scc_chunks_full_fnSpec_core hval haux hwf hname hmem hft guestCert.chunks hacyc
    (fun f hf => let ⟨g, hg, hfg⟩ := hsub f (guestCert.fns_eq ▸ hf); ⟨g, hg, Or.inr hfg⟩)
    hp.1 guestCert.callsCheck hnd hcEntry hfEntry (Or.inr rfl)
    hbound hbound64 hostCert h k_g k_h hc_g hc_h hu h8 h32 h64

/-- **`LinkedCertScc` guest composition theorem:**
Directly composes a `LinkedCertScc` guest certificate (whose chunks are `.acyc` and whose functions
come from `(lowerModule wm).fns`) with `hostCert` on any shared host `h` (e.g. a live `.so` binary
host bridged via `LinkedCertScc.{code_infix_of_prog, labelsUnique_of_prog}`). -/
theorem linked_certScc_full_fnSpec
    {T : Target} [PostPairOk T] {L : TargetLayout T} {lt : LegalTarget}
    {hcl : Rega.LabelClean T.toIsa}
    {maxBG maxBH guestBound : Nat} {cfg : WNormConfig}
    {bs : ByteArray} {wm : WModule} {qm topoMod : Module}
    (hdec : decodeNormalizeAndLowerWasm cfg bs = .ok (wm, qm)) (haux : wm.auxBytes = 0)
    (hsub : ∀ f ∈ topoMod.fns, f ∈ qm.fns)
    {wf : WFunc} (hwf : wf ∈ wm.funcs) (hname : wf.name = "arisca_wasm_solve_aig")
    (hmem : wm.memory.isSome = true)
    (hft : ((wm.types[wf.typeIdx]?).getD {}) = ⟨[.i32, .i32, .i32], [.i32]⟩)
    (hmemTopo : lowerFn wm wf ∈ topoMod.fns)
    (guestCert : LinkedCertScc T L lt hcl topoMod [] [] 0 maxBG [])
    (hacyc : ∀ c ∈ guestCert.chunks, ∃ cc, c = .acyc cc)
    (hbound : guestCert.bound "arisca_wasm_solve_aig" ≤ guestBound)
    (hbound64 : guestBound + T.frame.raBytes ≤ 2 ^ 64)
    (hostCert : LinkedCert T L lt hcl hostAriscaFullMod
      [(wasmGuestExtern.sig, guestBound)] [] 0 maxBH)
    (h : T.mach.Host) (k_g k_h : Nat)
    (hc_g : guestCert.code.IsInfixAt (T.mach.prog h) k_g)
    (hc_h : hostCert.code.IsInfixAt (T.mach.prog h) k_h)
    (hu : T.LabelsUnique h)
    (h8 : lt.legalTys i8 = [i8]) (h32 : lt.legalTys i32 = [i32])
    (h64 : lt.legalTys i64 = [i64]) :
    (T.Defined h "arisca_full_solve_and_check_aig" ∧
      T.FnSpec h "arisca_full_solve_and_check_aig" ariscaFullSolveAndCheckAigSpec
        (hostCert.bound "arisca_full_solve_and_check_aig") 0) ∧
    (T.Defined h "arisca_full_solve_and_check_bytes" ∧
      T.FnSpec h "arisca_full_solve_and_check_bytes" ariscaFullSolveAndCheckBytesSpec
        (hostCert.bound "arisca_full_solve_and_check_bytes") 0) := by
  have hp := checkLinkSccList_parts guestCert.linkCheck
  have hnd : ((sccChunksFns guestCert.chunks).map Fn.name).Nodup :=
    (List.nodup_append.mp hp.2.2.2.2.1).1
  have hmemScc : lowerFn wm wf ∈ sccChunksFns guestCert.chunks := guestCert.fns_eq ▸ hmemTopo
  have hex : ∃ c ∈ guestCert.chunks, lowerFn wm wf ∈ c.fns := by
    have aux : ∀ (cs : List (Chunk T lt [] 0)),
        lowerFn wm wf ∈ sccChunksFns cs → ∃ c ∈ cs, lowerFn wm wf ∈ c.fns := by
      intro cs hcs
      induction cs with
      | nil => simp [sccChunksFns] at hcs
      | cons c rest ih =>
        dsimp only [sccChunksFns] at hcs
        rcases List.mem_append.mp hcs with h1 | h2
        · exact ⟨c, List.mem_cons_self, h1⟩
        · obtain ⟨c', hc', hf'⟩ := ih h2
          exact ⟨c', List.mem_cons_of_mem _ hc', hf'⟩
    exact aux guestCert.chunks hmemScc
  obtain ⟨cEntry, hcEntry, hfEntry⟩ := hex
  have hbeq : guestCert.bound "arisca_wasm_solve_aig" = cEntry.bound "arisca_wasm_solve_aig" := by
    have hnmMem : "arisca_wasm_solve_aig" ∈ cEntry.fns.map Fn.name := by
      rw [← hname]; exact List.mem_map_of_mem hfEntry
    exact guestCert.bound_eq_chunk hcEntry hnmMem
  rw [hbeq] at hbound
  exact linked_scc_chunks_full_fnSpec hdec haux hwf hname hmem hft guestCert.chunks hacyc
    (fun f hf => hsub f (guestCert.fns_eq ▸ hf)) hp.1 guestCert.callsCheck hnd hcEntry hfEntry
    hbound hbound64 hostCert h k_g k_h hc_g hc_h hu h8 h32 h64

/-- Machine-level single-call `Eventually` soundness extractor from any `T.FnSpec` for
`"arisca_full_solve_and_check_bytes"` (`5` args, `spec ∈ {0, 1, 2}`). -/
theorem linked_full_bytes_sound_of_fnSpec {T : Target} {h : T.mach.Host} {bound : Nat}
    (hBytes : T.FnSpec h "arisca_full_solve_and_check_bytes"
      ariscaFullSolveAndCheckBytesSpec bound 0)
    (bytesDescPtr vmCtx fuel workPtr workLen : BitVec 64)
    (aigPtr aigLen spec : BitVec 64)
    (aigBytes : List UInt8) (memBase memLen memCap : BitVec 64) (R : Mem 64 → Prop) {m : Mem 64}
    (haigLen : aigLen.toNat = aigBytes.length)
    (hmemPre : WasmMemInv true vmCtx memBase memLen memCap
      (arBytesDescMem bytesDescPtr aigPtr aigLen spec ⋆
        bytes aigPtr aigBytes ⋆ region workPtr workLen.toNat ⋆ R) m)
    (s : T.mach.MData) (ra : T.mach.Addr) (Rext : Mem 64 → Prop)
    (hargs : T.ArgsIn (as := [i64, i64, i64, i64, i64])
      (bytesDescPtr, vmCtx, fuel, workPtr, workLen, ()) s)
    (hra : T.frameSpec.raReg s ra)
    (hspE : T.frameSpec.spEntry (T.mach.getGpr s T.frame.sp))
    (hmemS : (T.mach.mem s =⋆ Eq m ⋆ T.Entry (T.mach.getGpr s T.frame.sp) ra bound ⋆ Rext)) :
    Eventually (T.mach.step h)
      (fun st =>
        T.mach.pc st = ra ∧
        ∃ (ret : BitVec 64) (m' : Mem 64),
          (ret = 20#64 → spec.toNat ≤ 2 ∧
            ∃ g, parseAig (toNatBytes aigBytes) = some g ∧
              ariscaCircuitProp (spec.setWidth 32) g) ∧
          (∃ memLen', memLen.toNat ≤ memLen'.toNat ∧
            WasmMemInv true vmCtx memBase memLen' memCap
              (arBytesDescMem bytesDescPtr aigPtr aigLen spec ⋆
                bytes aigPtr aigBytes ⋆ region workPtr workLen.toNat ⋆ R) m') ∧
          T.RetsIn (bs := [i64]) (ret, ()) (T.mach.data st) ∧
          T.Restored s (T.mach.data st) ∧
          (T.mach.mem (T.mach.data st) =⋆
            Eq m' ⋆ T.Exit (T.mach.getGpr s T.frame.sp) bound ⋆ Rext))
      (T.mach.mkState s (T.mach.labelAddr h "arisca_full_solve_and_check_bytes")) := by
  let Q : Post [i64] := fun ⟨ret, ()⟩ m' =>
    (ret = 20#64 → spec.toNat ≤ 2 ∧
      ∃ g, parseAig (toNatBytes aigBytes) = some g ∧ ariscaCircuitProp (spec.setWidth 32) g) ∧
    (∃ memLen', memLen.toNat ≤ memLen'.toNat ∧
      WasmMemInv true vmCtx memBase memLen' memCap
        (arBytesDescMem bytesDescPtr aigPtr aigLen spec ⋆
          bytes aigPtr aigBytes ⋆ region workPtr workLen.toNat ⋆ R) m')
  have hspec : ariscaFullSolveAndCheckBytesSpec
      (bytesDescPtr, vmCtx, fuel, workPtr, workLen, ()) m Q (fun _ _ _ _ => False) :=
    ⟨aigPtr, aigLen, spec, aigBytes, memBase, memLen, memCap, R, haigLen, hmemPre,
      fun ret m' h20 hmem' => ⟨h20, hmem'⟩⟩
  refine eventually_weaken _ _ _ _ ?_ (hBytes _ _ _ _ hspec s ra Rext hargs hra hspE hmemS)
  rintro st (⟨hpc, ⟨ret, _⟩, m', hQ, hrets, hrest, hm'⟩ | ⟨_, _, _, _, hx, _⟩)
  · exact ⟨hpc, ret, m', hQ.1, hQ.2, hrets, hrest, hm'⟩
  · exact False.elim hx

/-- Closed machine-level single-call soundness corollary (`MainLinkScc` multi-chunk form):
invoking `"arisca_full_solve_and_check_bytes"` on `h` preserves host
`(arBytesDescMem ⋆ bytes aigPtr aigBytes ⋆ region workPtr workLen.toNat ⋆ R)` regardless of Wasm
outcome (`0`/`1`/`2`), and `ret = 20#64 → spec.toNat ≤ 2 ∧ ariscaCircuitProp (spec.setWidth 32) g`.
-/
theorem linked_full_bytes_sound
    {T : Target} [PostPairOk T] {L : TargetLayout T} {lt : LegalTarget}
    {hcl : Rega.LabelClean T.toIsa}
    {maxBH guestBound : Nat} {cfg : WNormConfig}
    {bs : ByteArray} {wm : WModule} {qm : Module}
    (hdec : decodeNormalizeAndLowerWasm cfg bs = .ok (wm, qm)) (haux : wm.auxBytes = 0)
    {wf : WFunc} (hwf : wf ∈ wm.funcs) (hname : wf.name = "arisca_wasm_solve_aig")
    (hmem : wm.memory.isSome = true)
    (hft : ((wm.types[wf.typeIdx]?).getD {}) = ⟨[.i32, .i32, .i32], [.i32]⟩)
    (guestChunks : List (Chunk T lt [] 0))
    (hacyc : ∀ c ∈ guestChunks, ∃ cc, c = .acyc cc)
    (hsub : ∀ f ∈ sccChunksFns guestChunks, f ∈ qm.fns)
    (hchkExt : checkSccChunksExt [] guestChunks = true)
    (hcalls : checkChunksCalls [] [] guestChunks = true)
    (hnd : ((sccChunksFns guestChunks).map Fn.name).Nodup)
    {cEntry : Chunk T lt [] 0} (hcEntry : cEntry ∈ guestChunks)
    (hfEntry : lowerFn wm wf ∈ cEntry.fns)
    (hbound : cEntry.bound "arisca_wasm_solve_aig" ≤ guestBound)
    (hbound64 : guestBound + T.frame.raBytes ≤ 2 ^ 64)
    (hostCert : LinkedCert T L lt hcl hostAriscaFullMod
      [(wasmGuestExtern.sig, guestBound)] [] 0 maxBH)
    (h : T.mach.Host) (k_g k_h : Nat)
    (hc_g : (sccChunksCode guestChunks).IsInfixAt (T.mach.prog h) k_g)
    (hc_h : hostCert.code.IsInfixAt (T.mach.prog h) k_h)
    (hu : T.LabelsUnique h)
    (h8 : lt.legalTys i8 = [i8]) (h32 : lt.legalTys i32 = [i32])
    (h64 : lt.legalTys i64 = [i64])
    (bytesDescPtr vmCtx fuel workPtr workLen : BitVec 64)
    (aigPtr aigLen spec : BitVec 64)
    (aigBytes : List UInt8) (memBase memLen memCap : BitVec 64) (R : Mem 64 → Prop) {m : Mem 64}
    (haigLen : aigLen.toNat = aigBytes.length)
    (hmemPre : WasmMemInv true vmCtx memBase memLen memCap
      (arBytesDescMem bytesDescPtr aigPtr aigLen spec ⋆
        bytes aigPtr aigBytes ⋆ region workPtr workLen.toNat ⋆ R) m)
    (s : T.mach.MData) (ra : T.mach.Addr) (Rext : Mem 64 → Prop)
    (hargs : T.ArgsIn (as := [i64, i64, i64, i64, i64])
      (bytesDescPtr, vmCtx, fuel, workPtr, workLen, ()) s)
    (hra : T.frameSpec.raReg s ra)
    (hspE : T.frameSpec.spEntry (T.mach.getGpr s T.frame.sp))
    (hmemS : (T.mach.mem s =⋆ Eq m ⋆
      T.Entry (T.mach.getGpr s T.frame.sp) ra
        (hostCert.bound "arisca_full_solve_and_check_bytes") ⋆ Rext)) :
    Eventually (T.mach.step h)
      (fun st =>
        T.mach.pc st = ra ∧
        ∃ (ret : BitVec 64) (m' : Mem 64),
          (ret = 20#64 → spec.toNat ≤ 2 ∧
            ∃ g, parseAig (toNatBytes aigBytes) = some g ∧
              ariscaCircuitProp (spec.setWidth 32) g) ∧
          (∃ memLen', memLen.toNat ≤ memLen'.toNat ∧
            WasmMemInv true vmCtx memBase memLen' memCap
              (arBytesDescMem bytesDescPtr aigPtr aigLen spec ⋆
                bytes aigPtr aigBytes ⋆ region workPtr workLen.toNat ⋆ R) m') ∧
          T.RetsIn (bs := [i64]) (ret, ()) (T.mach.data st) ∧
          T.Restored s (T.mach.data st) ∧
          (T.mach.mem (T.mach.data st) =⋆
            Eq m' ⋆ T.Exit (T.mach.getGpr s T.frame.sp)
              (hostCert.bound "arisca_full_solve_and_check_bytes") ⋆ Rext))
      (T.mach.mkState s (T.mach.labelAddr h "arisca_full_solve_and_check_bytes")) :=
  linked_full_bytes_sound_of_fnSpec
    (linked_scc_chunks_full_fnSpec hdec haux hwf hname hmem hft guestChunks hacyc hsub hchkExt
      hcalls hnd hcEntry hfEntry hbound hbound64 hostCert h k_g k_h hc_g hc_h hu h8 h32 h64).2.2
    bytesDescPtr vmCtx fuel workPtr workLen aigPtr aigLen spec aigBytes memBase memLen memCap R
    haigLen hmemPre s ra Rext hargs hra hspE hmemS

end

end LeanQbe.T.Examples.Arisca.WasmFull
