/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LratBytesProg
public import LeanQbe.T.Examples.LratBytes.Spec.Lib.Module
public import LeanQbe.T.Examples.LratBytes.Spec.Lib.TopContracts
public import LeanQbe.T.Examples.LratBytes.Spec.Prog
public import LeanQbe.T.Examples.LratBytes.Proofs.Lib.Leb128
public import LeanQbe.T.Examples.LratBytes.Proofs.Lib.DimacsScan
public import LeanQbe.T.Examples.LratBytes.Proofs.Lib.WorkState
public import LeanQbe.T.Examples.LratBytes.Proofs.Lib.RupSound
public import LeanQbe.T.Examples.LratBytes.Proofs.Lib.RatSound
public import LeanQbe.T.Examples.LratBytes.Proofs.Lib.CheckSound
import LeanQbe.T.Examples.LratBytes.Proofs.Prog.lb_parse_dimacs_body
import LeanQbe.T.Examples.LratBytes.Proofs.Prog.lb_read_add_lits
import LeanQbe.T.Examples.LratBytes.Proofs.Prog.lb_rat_check
import LeanQbe.T.Examples.LratBytes.Proofs.Prog.lb_rup_check
import LeanQbe.T.Examples.LratBytes.Proofs.Prog.lb_check_prf
import LeanQbe.T.Examples.LratBytes.Proofs.Prog.lrat_check_bytes
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.WnfTactics

/-!
# Closed `Env`, Soundness Corollaries & Concrete Non-Vacuity (`LratBytes.Proofs.LegacyEnv`)

Exports `mkLratBytesEnv`, `lratBytesExactEnv*`, `lratBytesEnv*`,
`lratCheckBytes_encoded_correct`, and concrete accepting/rejecting non-vacuity theorems
(`nv*`, `lratBytesAcceptEnv*`, `lratBytesRejectEnv*`, `lratCheckBytes_{accepts,rejects}`)
in `namespace LeanQbe.T.Examples.LratBytes` (`0` `public section`, `0` legacy imports).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LratBytes

open Std.ExtHashMap Std.Internal.Sat LeanQbe.T
open LeanQbe.T.Examples.LratBytes.Proofs.Prog
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf

local fc_recipe! simpCnf (c) := "simp [$c, cnfMaxVar, dimacsBound, CNF.empty, CNF.add]"
local fc_recipe! simpDimacs (d c) := "
  simp [$d, $c, encodeDimacs, cnfMaxVar, encodeDimacsClause, encodeDimacsLit, CNF.empty, CNF.add]
  rfl
"

/-! ## 1. Closed per-function correctness and exact module environment -/

public theorem lbParseDimacsHeader_correct (Γ : Env) :
    ∀ args m Q X, lbParseDimacsHeaderSpec args m Q X →
      Func.spec Γ lbParseDimacsHeader args m Q X :=
  Proofs.Prog.lb_parse_dimacs_header_wp Γ

public theorem lbParseDimacsBody_correct (Γ : Env) :
    ∀ args m Q X, lbParseDimacsBodySpec args m Q X →
      Func.spec Γ lbParseDimacsBody args m Q X :=
  Proofs.Prog.lb_parse_dimacs_body_wp Γ

public theorem lbReadAddLits_correct (Γ : Env) :
    ∀ args m Q X, lbReadAddLitsSpec args m Q X →
      Func.spec Γ lbReadAddLits args m Q X :=
  Proofs.Prog.lb_read_add_lits_wp Γ

public theorem lbRatExhaustive_correct (Γ : Env) :
    ∀ args m Q X, lbRatExhaustiveSpec args m Q X →
      Func.spec Γ lbRatExhaustive args m Q X :=
  Proofs.Prog.lb_rat_exhaustive_wp Γ

public theorem lbRatCheck_correct (Γ : Env)
    (hRatExh : ∀ args m Q X, lbRatExhaustiveSpec args m Q X →
      Γ "lb_rat_exhaustive" [i64, i64, i64, i64] [i64] args m Q X) :
    ∀ args m Q X, lbRatCheckSpec args m Q X →
      Func.spec Γ lbRatCheck args m Q X :=
  Proofs.Prog.lb_rat_check_wp Γ hRatExh

public theorem lbRupCheck_correct (Γ : Env)
    (hRatExh : ∀ args m Q X, lbRatExhaustiveSpec args m Q X →
      Γ "lb_rat_exhaustive" [i64, i64, i64, i64] [i64] args m Q X)
    (hRatChk : ∀ args m Q X, lbRatCheckSpec args m Q X →
      Γ "lb_rat_check" [i64, i64, i64, i64, i64] [i64] args m Q X) :
    ∀ args m Q X, lbRupCheckSpec args m Q X →
      Func.spec Γ lbRupCheck args m Q X :=
  Proofs.Prog.lb_rup_check_wp Γ hRatExh hRatChk

public theorem lbCheckPrf_correct_of (Γ : Env)
    (hReadAddLits : ∀ args m Q X,
      lbReadAddLitsSpec args m Q X → Γ "lb_read_add_lits" [i64, i64] [i64] args m Q X)
    (hRupCheck : ∀ args m Q X,
      lbRupCheckSpec args m Q X → Γ "lb_rup_check" [i64, i64, i64, i64] [i64] args m Q X) :
    ∀ args m Q X, lbCheckPrfSpec args m Q X → Func.spec Γ lbCheckPrf args m Q X :=
  Proofs.Prog.lb_check_prf_wp Γ hReadAddLits hRupCheck

public theorem lratCheckBytes_exact_of (Γ : Env)
    (hParseHeader : ∀ args m Q X,
      lbParseDimacsHeaderSpec args m Q X →
      Γ "lb_parse_dimacs_header" [i64, i64, i64] [i64] args m Q X)
    (hParseBody : ∀ args m Q X,
      lbParseDimacsBodySpec args m Q X →
      Γ "lb_parse_dimacs_body" [i64, i64] [i64] args m Q X)
    (hCheckPrf : ∀ args m Q X,
      lbCheckPrfSpec args m Q X →
      Γ "lb_check_prf" [i64, i64] [i64] args m Q X) :
    ∀ args m Q X, lratCheckBytesExactSpec args m Q X → Func.spec Γ lratCheckBytes args m Q X :=
  Proofs.Prog.lrat_check_bytes_wp Γ hParseHeader hParseBody hCheckPrf

public theorem lbCheckPrf_correct (Γ : Env)
    (hReadAddLits : ∀ args m Q X,
      lbReadAddLitsSpec args m Q X → Γ "lb_read_add_lits" [i64, i64] [i64] args m Q X)
    (hRupCheck : ∀ args m Q X,
      lbRupCheckSpec args m Q X → Γ "lb_rup_check" [i64, i64, i64, i64] [i64] args m Q X) :
    ∀ args m Q X, lbCheckPrfSpec args m Q X → Func.spec Γ lbCheckPrf args m Q X :=
  lb_check_prf_wp Γ hReadAddLits hRupCheck

public theorem lratCheckBytes_exact (Γ : Env)
    (hParseHeader : ∀ args m Q X, lbParseDimacsHeaderSpec args m Q X →
      Γ "lb_parse_dimacs_header" [i64, i64, i64] [i64] args m Q X)
    (hParseBody : ∀ args m Q X, lbParseDimacsBodySpec args m Q X →
      Γ "lb_parse_dimacs_body" [i64, i64] [i64] args m Q X)
    (hCheckPrf : ∀ args m Q X, lbCheckPrfSpec args m Q X →
      Γ "lb_check_prf" [i64, i64] [i64] args m Q X) :
    ∀ args m Q X, lratCheckBytesExactSpec args m Q X → Func.spec Γ lratCheckBytes args m Q X :=
  lrat_check_bytes_wp Γ hParseHeader hParseBody hCheckPrf

private theorem lratCheckBytesExactSpec_of_spec {args : Tup Val [i64, i64, i64, i64, i64, i64]}
    {m : Mem 64} {Q : Post [i64]} {X : XPost} (h : lratCheckBytesSpec args m Q X) :
    lratCheckBytesExactSpec args m Q X := by
  obtain ⟨cp, pp, wp, cb, pb, wl, Rm, ha, hc, hp, hw, hm, hQ⟩ := h
  refine ⟨cp, pp, wp, cb, pb, wl, Rm, ha, hc, hp, hw, hm, fun r m' hr hm' => ?_⟩
  cases hrun : runLratCheckBytes cb pb wl <;> rw [hrun] at hr
  · exact hQ r m' (Or.inl (by simpa using hr)) (fun h => by simp [h] at hr) hm'
  · simp only [↓reduceIte] at hr; subst hr
    exact hQ 1 m' (Or.inr rfl) (fun _ => runLratCheckBytes_sound hrun) hm'

public theorem lratCheckBytes_correct (Γ : Env)
    (hParseHeader : ∀ args m Q X, lbParseDimacsHeaderSpec args m Q X →
      Γ "lb_parse_dimacs_header" [i64, i64, i64] [i64] args m Q X)
    (hParseBody : ∀ args m Q X, lbParseDimacsBodySpec args m Q X →
      Γ "lb_parse_dimacs_body" [i64, i64] [i64] args m Q X)
    (hCheckPrf : ∀ args m Q X, lbCheckPrfSpec args m Q X →
      Γ "lb_check_prf" [i64, i64] [i64] args m Q X) :
    ∀ args m Q X, lratCheckBytesSpec args m Q X → Func.spec Γ lratCheckBytes args m Q X :=
  fun _ _ _ _ h => lratCheckBytes_exact Γ hParseHeader hParseBody hCheckPrf _ _ _ _
    (lratCheckBytesExactSpec_of_spec h)

@[expose] public noncomputable def lratBytesDisp
    (mainSpec : Spec [i64, i64, i64, i64, i64, i64] [i64])
    (name : Sym) (m : Mem 64) (X : XPost) :
    (as : List Ty) → (r : Ty) → Tup Val as → Post [r] → Prop
  | [.bits 64, .bits 64, .bits 64], .bits 64, args, Q =>
      cond (name == "lb_parse_dimacs_header") (lbParseDimacsHeaderSpec args m Q X) False
  | [.bits 64, .bits 64], .bits 64, args, Q =>
      cond (name == "lb_parse_dimacs_body") (lbParseDimacsBodySpec args m Q X)
        (cond (name == "lb_read_add_lits") (lbReadAddLitsSpec args m Q X)
          (cond (name == "lb_check_prf") (lbCheckPrfSpec args m Q X) False))
  | [.bits 64, .bits 64, .bits 64, .bits 64], .bits 64, args, Q =>
      cond (name == "lb_rat_exhaustive") (lbRatExhaustiveSpec args m Q X)
        (cond (name == "lb_rup_check") (lbRupCheckSpec args m Q X) False)
  | [.bits 64, .bits 64, .bits 64, .bits 64, .bits 64], .bits 64, args, Q =>
      cond (name == "lb_rat_check") (lbRatCheckSpec args m Q X) False
  | [.bits 64, .bits 64, .bits 64, .bits 64, .bits 64, .bits 64], .bits 64, args, Q =>
      cond (name == "lrat_check_bytes") (mainSpec args m Q X) False
  | _, _, _, _ => False

@[expose] public noncomputable def mkLratBytesEnv
    (mainSpec : Spec [i64, i64, i64, i64, i64, i64] [i64]) : Env
  | name, as, [r] => fun args m Q X => lratBytesDisp mainSpec name m X as r args Q
  | _, _, _ => fun _ _ _ _ => False

@[simp] public theorem lratBytesDisp_check_bytes
    (mainSpec : Spec [i64, i64, i64, i64, i64, i64] [i64]) (m : Mem 64) (X : XPost)
    (args : Tup Val [i64, i64, i64, i64, i64, i64]) (Q : Post [i64]) :
    lratBytesDisp mainSpec "lrat_check_bytes" m X [i64, i64, i64, i64, i64, i64] i64 args Q =
      mainSpec args m Q X := rfl

private theorem mkLratBytesEnv_sound (mainSpec : Spec [i64, i64, i64, i64, i64, i64] [i64])
    (hweaken : ∀ args m Q X, mainSpec args m Q X → lratCheckBytesExactSpec args m Q X) :
    ∀ f ∈ lratBytesFns, ∀ args m Q X,
      mkLratBytesEnv mainSpec f.name f.as f.rs args m Q X →
      Func.spec (mkLratBytesEnv mainSpec) f.body args m Q X := by
  intro f hf args m Q X hspec
  simp only [lratBytesFns, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lb_parse_dimacs_header_wp _ args m Q X hspec
  · exact lb_parse_dimacs_body_wp _ args m Q X hspec
  · exact lb_read_add_lits_wp _ args m Q X hspec
  · exact lb_rat_exhaustive_wp _ args m Q X hspec
  · exact lb_rat_check_wp _ (fun _ _ _ _ h => h) args m Q X hspec
  · exact lb_rup_check_wp _ (fun _ _ _ _ h => h) (fun _ _ _ _ h => h) args m Q X hspec
  · exact lb_check_prf_wp _ (fun _ _ _ _ h => h) (fun _ _ _ _ h => h) args m Q X hspec
  · exact lrat_check_bytes_wp _ (fun _ _ _ _ h => h) (fun _ _ _ _ h => h)
      (fun _ _ _ _ h => h) args m Q X (hweaken args m Q X hspec)

private theorem mkLratBytesEnv_moduleOk (mainSpec : Spec [i64, i64, i64, i64, i64, i64] [i64])
    (hweaken : ∀ args m Q X, mainSpec args m Q X → lratCheckBytesExactSpec args m Q X) :
    ModuleOk (mkLratBytesEnv mainSpec) lratBytesModule :=
  Module.moduleOk_of_checkAcyclic lratBytesModule_checkAcyclic
    lratBytesFns_wf (mkLratBytesEnv_sound mainSpec hweaken)

@[expose] public noncomputable def lratBytesExactEnv : Env := mkLratBytesEnv lratCheckBytesExactSpec

@[simp] public theorem lratBytesExactEnv_entry :
    lratBytesExactEnv "lrat_check_bytes" [i64, i64, i64, i64, i64, i64] [i64] =
      lratCheckBytesExactSpec := rfl

public theorem lratBytesExactEnv_sound : ∀ f ∈ lratBytesFns, ∀ args m Q X,
    lratBytesExactEnv f.name f.as f.rs args m Q X → Func.spec lratBytesExactEnv f.body args m Q X :=
  mkLratBytesEnv_sound lratCheckBytesExactSpec (fun _ _ _ _ h => h)

public theorem lratBytesExactEnv_moduleOk : ModuleOk lratBytesExactEnv lratBytesModule :=
  mkLratBytesEnv_moduleOk lratCheckBytesExactSpec (fun _ _ _ _ h => h)

/-! ## 2. Top-level soundness environment (`lratBytesEnv`, `lratBytesEnv_moduleOk`) -/

@[expose] public noncomputable def lratBytesEnv : Env := mkLratBytesEnv lratCheckBytesSpec

@[simp] public theorem lratBytesEnv_entry :
    lratBytesEnv "lrat_check_bytes" [i64, i64, i64, i64, i64, i64] [i64] =
      lratCheckBytesSpec := rfl

public theorem lratBytesEnv_sound : ∀ f ∈ lratBytesFns, ∀ args m Q X,
    lratBytesEnv f.name f.as f.rs args m Q X → Func.spec lratBytesEnv f.body args m Q X :=
  mkLratBytesEnv_sound lratCheckBytesSpec (fun _ _ _ _ => lratCheckBytesExactSpec_of_spec)

public theorem lratBytesEnv_moduleOk : ModuleOk lratBytesEnv lratBytesModule :=
  mkLratBytesEnv_moduleOk lratCheckBytesSpec (fun _ _ _ _ => lratCheckBytesExactSpec_of_spec)

public theorem lratBytesEnv_ofModule_ok :
    ModuleOk (Env.ofModule lratBytesModule lratBytesEnv) lratBytesModule :=
  lratBytesEnv_moduleOk.ofModule

/-! ## 3. Trivial-postcondition corollary for encoded `CNF Nat` formulas -/

private theorem lratCheckBytesSpec_of_encoded {cnf : CNF Nat}
    {args : Tup Val [i64, i64, i64, i64, i64, i64]} {m : Mem 64} {Q : Post [i64]} {X : XPost}
    (h : lratCheckBytesEncodedSpec cnf args m Q X) : lratCheckBytesSpec args m Q X := by
  obtain ⟨hv, cp, pp, wp, pb, wl, Rm, ha, hc, hp, hw, hm, hQ⟩ := h
  refine ⟨cp, pp, wp, encodeDimacs cnf, pb, wl, Rm, ha, hc, hp, hw, hm, fun r m' hr01 hu hm' => ?_⟩
  refine hQ r m' hr01 (fun hr1 => ?_) hm'
  obtain ⟨cnf', hp', hu'⟩ := hu hr1
  rw [parseDimacs_encodeDimacs hv] at hp'
  cases Option.some.inj hp'; exact hu'

public theorem lratCheckBytes_encoded_correct (cnf : CNF Nat) : ∀ args m Q X,
    lratCheckBytesEncodedSpec cnf args m Q X → Func.spec lratBytesEnv lratCheckBytes args m Q X :=
  fun args m Q X h => lratBytesEnv_sound
    ⟨"lrat_check_bytes", [i64, i64, i64, i64, i64, i64], [i64], lratCheckBytes⟩
    (by simp [lratBytesFns]) args m Q X (lratCheckBytesSpec_of_encoded h)

/-! ## 4. Concrete accepting and rejecting instances -/

public theorem nvBytesCnf_valid : ValidDimacsCnf nvBytesCnf := by
  refine ⟨by frecipe simpCnf nvBytesCnf, by frecipe simpCnf nvBytesCnf, fun cl hcl l hl => ?_⟩
  simp [nvBytesCnf, CNF.empty, CNF.add] at hcl
  rcases hcl with rfl | rfl <;> simp at hl <;> subst hl <;> wnf_omega

public theorem nvDimacsBytes_eq : nvDimacsBytes =
    [112, 32, 99, 110, 102, 32, 49, 32, 50, 10, 49, 32, 48, 10, 45, 49, 32, 48, 10] := by
  frecipe simpDimacs nvDimacsBytes nvBytesCnf

@[simp] public theorem nvDimacsBytes_length : nvDimacsBytes.length = 19 := by
  rw [nvDimacsBytes_eq]; rfl

@[simp] public theorem nvLratAcceptBytes_length : nvLratAcceptBytes.length = 15 := rfl
@[simp] public theorem nvLratRejectBytes_length : nvLratRejectBytes.length = 5 := rfl

private theorem nvDimacsBytes_parse : parseDimacs nvDimacsBytes = some nvBytesCnf :=
  parseDimacs_encodeDimacs nvBytesCnf_valid

public theorem nvAccept_run : runLratCheckBytes nvDimacsBytes nvLratAcceptBytes 512 = true := by
  rw [nvDimacsBytes_eq]; rfl

public theorem nvReject_run : runLratCheckBytes nvDimacsBytes nvLratRejectBytes 512 = false := by
  rw [nvDimacsBytes_eq]; rfl

public theorem nvBytesCnf_unsat : nvBytesCnf.Unsat := by
  obtain ⟨cnf, hp, hu⟩ := runLratCheckBytes_sound nvAccept_run
  rw [nvDimacsBytes_parse] at hp; cases Option.some.inj hp; exact hu

private theorem lratCheckBytesExactSpec_of_accept {args : Tup Val [i64, i64, i64, i64, i64, i64]}
    {m : Mem 64} {Q : Post [i64]} {X : XPost} (h : lratCheckBytesAcceptSpec args m Q X) :
    lratCheckBytesExactSpec args m Q X := by
  obtain ⟨cp, pp, wp, Rm, ha, hc, hp, hw, hm, hQ⟩ := h
  refine ⟨cp, pp, wp, nvDimacsBytes, nvLratAcceptBytes, 512, Rm,
    ha, hc, hp, hw, hm, fun r m' hr hm' => ?_⟩
  rw [nvAccept_run] at hr; simp only [↓reduceIte] at hr; subst hr
  exact hQ m' nvBytesCnf_unsat hm'

@[expose] public noncomputable def lratBytesAcceptEnv : Env :=
  mkLratBytesEnv lratCheckBytesAcceptSpec

@[simp] public theorem lratBytesAcceptEnv_entry :
    lratBytesAcceptEnv "lrat_check_bytes" [i64, i64, i64, i64, i64, i64] [i64] =
      lratCheckBytesAcceptSpec := rfl

public theorem lratBytesAcceptEnv_sound : ∀ f ∈ lratBytesFns, ∀ args m Q X,
    lratBytesAcceptEnv f.name f.as f.rs args m Q X →
    Func.spec lratBytesAcceptEnv f.body args m Q X :=
  mkLratBytesEnv_sound lratCheckBytesAcceptSpec (fun _ _ _ _ => lratCheckBytesExactSpec_of_accept)

public theorem lratBytesAcceptEnv_moduleOk : ModuleOk lratBytesAcceptEnv lratBytesModule :=
  mkLratBytesEnv_moduleOk lratCheckBytesAcceptSpec
    (fun _ _ _ _ => lratCheckBytesExactSpec_of_accept)

private theorem lratCheckBytesExactSpec_of_reject {args : Tup Val [i64, i64, i64, i64, i64, i64]}
    {m : Mem 64} {Q : Post [i64]} {X : XPost} (h : lratCheckBytesRejectSpec args m Q X) :
    lratCheckBytesExactSpec args m Q X := by
  obtain ⟨cp, pp, wp, Rm, ha, hc, hp, hw, hm, hQ⟩ := h
  refine ⟨cp, pp, wp, nvDimacsBytes, nvLratRejectBytes, 512, Rm,
    ha, hc, hp, hw, hm, fun r m' hr hm' => ?_⟩
  rw [nvReject_run] at hr
  simp only [Bool.false_eq_true, ↓reduceIte] at hr; subst hr
  exact hQ m' hm'

@[expose] public noncomputable def lratBytesRejectEnv : Env :=
  mkLratBytesEnv lratCheckBytesRejectSpec

@[simp] public theorem lratBytesRejectEnv_entry :
    lratBytesRejectEnv "lrat_check_bytes" [i64, i64, i64, i64, i64, i64] [i64] =
      lratCheckBytesRejectSpec := rfl

public theorem lratBytesRejectEnv_sound : ∀ f ∈ lratBytesFns, ∀ args m Q X,
    lratBytesRejectEnv f.name f.as f.rs args m Q X →
    Func.spec lratBytesRejectEnv f.body args m Q X :=
  mkLratBytesEnv_sound lratCheckBytesRejectSpec (fun _ _ _ _ => lratCheckBytesExactSpec_of_reject)

public theorem lratBytesRejectEnv_moduleOk : ModuleOk lratBytesRejectEnv lratBytesModule :=
  mkLratBytesEnv_moduleOk lratCheckBytesRejectSpec
    (fun _ _ _ _ => lratCheckBytesExactSpec_of_reject)

/-! ## 5. Concrete-memory source-level non-vacuity (`accepts` and `rejects`) -/

public theorem lratBytesPayload_length (cnfBytes prfBytes : List UInt8) :
    (lratBytesPayload cnfBytes prfBytes).length = cnfBytes.length + prfBytes.length + 512 := by
  simp only [lratBytesPayload, List.length_append, List.length_replicate]

public theorem lratBytesPayload_sep (cnfBytes prfBytes : List UInt8)
    (hcb : cnfBytes.length ≤ 4096) (hpb : prfBytes.length ≤ 4096) :
    (Eq (cnfBytes.At nvCnfPtr) ⋆
      Eq (prfBytes.At (nvPrfPtr cnfBytes)) ⋆
      region (nvWorkPtr cnfBytes prfBytes) 512)
      ((lratBytesPayload cnfBytes prfBytes).At nvCnfPtr) := by
  have hptr : nvCnfPtr.toNat = 4096 := rfl
  have h512 : (List.replicate 512 (0 : UInt8)).length = 512 := List.length_replicate
  have h1 := Mem.At_append_sep (cnfBytes ++ prfBytes) (List.replicate 512 0) nvCnfPtr
    (by simp only [List.length_append, h512]; wnf_omega)
  have hwp_eq : nvCnfPtr + BitVec.ofNat 64 (cnfBytes ++ prfBytes).length =
      nvWorkPtr cnfBytes prfBytes := by
    simp only [nvWorkPtr, nvPrfPtr, List.length_append, BitVec.ofNat_add, BitVec.add_assoc]
  rw [hwp_eq] at h1
  have h2 := Mem.At_append_sep cnfBytes prfBytes nvCnfPtr (by wnf_omega)
  have h0 : (Eq (((cnfBytes ++ prfBytes) ++ List.replicate 512 0).At nvCnfPtr))
      ((lratBytesPayload cnfBytes prfBytes).At nvCnfPtr) := rfl
  rw [h1, h2] at h0
  have hreg : ∀ fW : Mem 64,
      Eq ((List.replicate 512 (0 : UInt8)).At (nvWorkPtr cnfBytes prfBytes)) fW →
      region (nvWorkPtr cnfBytes prfBytes) 512 fW :=
    fun _ hfW => ⟨List.replicate 512 0, h512, hfW.symm⟩
  sep_frame h0 using [hreg]

private theorem concreteMem_sep (cnfBytes prfBytes : List UInt8)
    (hcb : cnfBytes.length ≤ 4096) (hpb : prfBytes.length ≤ 4096) :
    let cnf_ptr : BitVec 64 := 0x1000#64
    let prf_ptr : BitVec 64 := cnf_ptr + BitVec.ofNat 64 cnfBytes.length
    let work_ptr : BitVec 64 := prf_ptr + BitVec.ofNat 64 prfBytes.length
    let m0 : Mem 64 := ((cnfBytes ++ prfBytes) ++ List.replicate 512 0).At cnf_ptr
    ((Eq (cnfBytes.At cnf_ptr) ⋆ Eq (prfBytes.At prf_ptr) ⋆ region work_ptr 512) ⋆ emp) m0 := by
  intro _ _ _ _
  have h := lratBytesPayload_sep cnfBytes prfBytes hcb hpb
  unfold lratBytesPayload at h; fperm h

public theorem lratCheckBytes_accepts :
    let cnf_ptr : BitVec 64 := 0x1000#64
    let prf_ptr : BitVec 64 := cnf_ptr + BitVec.ofNat 64 nvDimacsBytes.length
    let work_ptr : BitVec 64 := prf_ptr + BitVec.ofNat 64 nvLratAcceptBytes.length
    let m0 : Mem 64 := ((nvDimacsBytes ++ nvLratAcceptBytes) ++ List.replicate 512 0).At cnf_ptr
    Func.spec lratBytesAcceptEnv lratCheckBytes
      (cnf_ptr, BitVec.ofNat 64 nvDimacsBytes.length,
       prf_ptr, BitVec.ofNat 64 nvLratAcceptBytes.length,
       work_ptr, 512#64, ())
      m0
      (fun rs m' => rs = (1, ()) ∧ nvBytesCnf.Unsat ∧
        ((Eq (nvDimacsBytes.At cnf_ptr) ⋆ Eq (nvLratAcceptBytes.At prf_ptr) ⋆
          region work_ptr 512) ⋆ emp) m')
      (fun _ _ _ _ => False) := by
  intro cp pp wp m0
  exact lratBytesAcceptEnv_sound
    ⟨"lrat_check_bytes", [i64, i64, i64, i64, i64, i64], [i64], lratCheckBytes⟩
    (by simp [lratBytesFns]) _ m0 _ _
    ⟨cp, pp, wp, emp, rfl, by simp [cp], by simp [pp, cp], by simp [wp, pp, cp],
      concreteMem_sep _ _ (by simp) (by simp), fun m' h hm' => ⟨rfl, h, hm'⟩⟩

public theorem lratCheckBytes_rejects :
    let cnf_ptr : BitVec 64 := 0x1000#64
    let prf_ptr : BitVec 64 := cnf_ptr + BitVec.ofNat 64 nvDimacsBytes.length
    let work_ptr : BitVec 64 := prf_ptr + BitVec.ofNat 64 nvLratRejectBytes.length
    let m0 : Mem 64 := ((nvDimacsBytes ++ nvLratRejectBytes) ++ List.replicate 512 0).At cnf_ptr
    Func.spec lratBytesRejectEnv lratCheckBytes
      (cnf_ptr, BitVec.ofNat 64 nvDimacsBytes.length,
       prf_ptr, BitVec.ofNat 64 nvLratRejectBytes.length,
       work_ptr, 512#64, ())
      m0
      (fun rs m' => rs = (0, ()) ∧
        ((Eq (nvDimacsBytes.At cnf_ptr) ⋆ Eq (nvLratRejectBytes.At prf_ptr) ⋆
          region work_ptr 512) ⋆ emp) m')
      (fun _ _ _ _ => False) := by
  intro cp pp wp m0
  exact lratBytesRejectEnv_sound
    ⟨"lrat_check_bytes", [i64, i64, i64, i64, i64, i64], [i64], lratCheckBytes⟩
    (by simp [lratBytesFns]) _ m0 _ _
    ⟨cp, pp, wp, emp, rfl, by simp [cp], by simp [pp, cp], by simp [wp, pp, cp],
      concreteMem_sep _ _ (by simp) (by simp), fun m' hm' => ⟨rfl, hm'⟩⟩

public theorem nvRatCnf_valid : ValidDimacsCnf nvRatCnf := by
  refine ⟨by frecipe simpCnf nvRatCnf, by frecipe simpCnf nvRatCnf, fun cl hcl l hl => ?_⟩
  simp [nvRatCnf, CNF.empty, CNF.add] at hcl
  rcases hcl with rfl | rfl | rfl | rfl | rfl | rfl <;> simp at hl <;>
    rcases hl with rfl | rfl | rfl <;> wnf_omega

public theorem nvRatDimacsBytes_eq : nvRatDimacsBytes =
    [112, 32, 99, 110, 102, 32, 51, 32, 54, 10,
     45, 49, 32, 50, 32, 51, 32, 48, 10,
     45, 49, 32, 50, 32, 45, 51, 32, 48, 10,
     45, 49, 32, 45, 50, 32, 51, 32, 48, 10,
     45, 49, 32, 45, 50, 32, 45, 51, 32, 48, 10,
     49, 32, 50, 32, 48, 10,
     49, 32, 45, 50, 32, 48, 10] := by
  frecipe simpDimacs nvRatDimacsBytes nvRatCnf

public theorem nvRatAcceptBytes_eq : nvRatAcceptBytes =
    [0x61, 14, 3, 0, 11, 2, 4, 13, 6, 8, 0, 0x61, 16, 0, 14, 10, 12, 0] := by
  decide

public theorem nvRatRejectOmitBytes_eq : nvRatRejectOmitBytes =
    [0x61, 14, 3, 0, 11, 2, 4, 0, 0x61, 16, 0, 14, 10, 12, 0] := by
  decide

public theorem nvRatAccept_run :
    runLratCheckBytes nvRatDimacsBytes nvRatAcceptBytes 1024 = true := by
  rw [nvRatDimacsBytes_eq, nvRatAcceptBytes_eq]; decide +kernel

public theorem nvRatRejectOmit_run :
    runLratCheckBytes nvRatDimacsBytes nvRatRejectOmitBytes 1024 = false := by
  rw [nvRatDimacsBytes_eq, nvRatRejectOmitBytes_eq]; decide +kernel

public theorem nvRatCnf_unsat : nvRatCnf.Unsat := by
  obtain ⟨cnf, hp, hu⟩ := runLratCheckBytes_sound nvRatAccept_run
  have hparse : parseDimacs nvRatDimacsBytes = some nvRatCnf :=
    parseDimacs_encodeDimacs nvRatCnf_valid
  rw [hparse] at hp; cases Option.some.inj hp; exact hu

end LeanQbe.T.Examples.LratBytes
