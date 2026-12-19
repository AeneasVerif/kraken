/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.DetReloc.BoundaryMem
public import LeanQbe.T.Examples.Kissat.DetReloc.DetEnv
import LeanQbe.T.Det.FlatInterpDet
import LeanQbe.T.Examples.Kissat.Proofs.Tiers.Basic
import LeanQbe.T.Examples.Kissat.Proofs.Tiers.kissat_tiers_init
import LeanQbe.T.Examples.Kissat.Proofs.Internal.InitHelpers
import Kraken.Mem
import Kraken.Separation
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Logic.MemLemmas

/-!
# Kissat Placement Normalization & `[0, 2304)` Invariance (`Kissat.DetReloc.PlacementBridge`)

Proves:
- `kissatModule_opsDet` & `runEnv` prefix-stepping combinators
- `kissat_solve_bytes_ext0_same_placement`: invariance wrt initial `[0, 2304)` bytes

Zero `Kissat.Proof.*` imports (`module`, `<= std3`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.DetReloc

open Std.Internal.Sat Std.ExtHashMap
open LeanQbe.T LeanQbe.T.Det.BoundaryKit
open LeanQbe.T.Examples.Kissat
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Src
open LeanQbe.T.Examples.Kissat.Src.Full
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Search
open LeanQbe.T.Examples.Kissat.Proofs.Full

/-! ## 1. `opsDet` & `runEnv` Prefix Stepping Combinators -/

/-- Expression-level deterministic operations across all `421` functions of `kissatModule`. -/
public theorem kissatModule_opsDet : kissatModule.opsDet = true :=
  Module.opsDet_of_exprOpsDet (fun _ hfn => full_moduleOk.wf_mem hfn) (by t_kernel_rfl)

public instance : ModuleNoStackAlloc kissatModule :=
  ModuleNoStackAlloc.of_opsDet kissatModule_opsDet

public theorem runEnv_kissat_moduleOk : ModuleOk (runEnv kissatModule) kissatModule :=
  ⟨full_moduleOk.nodup, fun pre fn post hsplit =>
    have ⟨hwf, hcalls, _⟩ := full_moduleOk.fnsOk pre fn post hsplit
    have hfn : fn ∈ kissatModule.fns := hsplit ▸ List.mem_append_right _ List.mem_cons_self
    ⟨hwf, hcalls, fun xs m Q X h =>
      runEnv_wp_of_mem full_moduleOk.nodup kissatModule_opsDet (fun _ _ _ _ _ _ _ hr => hr)
        hfn hwf xs m Q X h⟩⟩

public theorem runEnv_wp_of_det {fn : Fn} (hfn : fn ∈ kissatModule.fns)
    {args : Tup Val fn.as} {m : Mem 64} {fuel : Nat} {r : Tup Val fn.rs} {m' : Mem 64}
    (hrun : interpFn kissatModule fuel fn args m = .ok r m') :
    Func.wp (Env.ofModule kissatModule (runEnv kissatModule)) fn.body args m
      (fun r' m'' => r' = r ∧ m'' = m') (fun _ _ _ _ => False) :=
  runEnv_kissat_moduleOk.ofModule.wp_mem hfn
    ⟨List.mem_append_left _ (List.mem_map_of_mem hfn),
     ⟨fn.body, fuel, .ok r m', lookupFn_of_mem full_moduleOk.nodup hfn, hrun,
      (fun h => by cases h), ⟨rfl, rfl⟩⟩⟩

public theorem runEnv_call_extract {fn : Fn} (hfn : fn ∈ kissatModule.fns)
    {args : Tup Val fn.as} {m : Mem 64} {P : Post fn.rs} {X : XPost}
    {f0 : Nat} {r0 : Tup Val fn.rs} {m0 : Mem 64}
    (hdet0 : interpFn kissatModule f0 fn args m = .ok r0 m0)
    (hcall : (Env.ofModule kissatModule (runEnv kissatModule)) fn.name fn.as fn.rs args m P X) :
    P r0 m0 := by
  rcases hcall.2 with ⟨body, fuel, res, hlook, hrun, hne, hok⟩
  have hlook' := lookupFn_of_mem full_moduleOk.nodup hfn
  rw [hlook'] at hlook; cases hlook
  have heq := interpFn_det_result hrun hne hdet0 (fun h => by cases h)
  rw [heq] at hok; exact hok

public theorem runEnv_call_intro {fn : Fn} (hfn : fn ∈ kissatModule.fns)
    {args : Tup Val fn.as} {m : Mem 64} {P : Post fn.rs} {X : XPost}
    {f0 : Nat} {r0 : Tup Val fn.rs} {m0 : Mem 64}
    (hdet0 : interpFn kissatModule f0 fn args m = .ok r0 m0) (hp : P r0 m0) :
    (Env.ofModule kissatModule (runEnv kissatModule)) fn.name fn.as fn.rs args m P X :=
  ⟨List.mem_append_left _ (List.mem_map_of_mem hfn),
   ⟨fn.body, f0, .ok r0 m0, lookupFn_of_mem full_moduleOk.nodup hfn, hdet0,
     (fun h => by cases h), hp⟩⟩

private theorem runEnv_call_to_wp {fn : Fn} (hfn : fn ∈ kissatModule.fns)
    {args : Tup Val fn.as} {m : Mem 64} {P : Post fn.rs} {X : XPost}
    (hX : ∀ g cs xs m', X g cs xs m' → False)
    (hcall : (Env.ofModule kissatModule (runEnv kissatModule)) fn.name fn.as fn.rs args m P X) :
    ∃ r_out m_out, P r_out m_out ∧
      Func.wp (Env.ofModule kissatModule (runEnv kissatModule)) fn.body args m
        (fun r' m'' => r' = r_out ∧ m'' = m_out) (fun _ _ _ _ => False) := by
  rcases hcall.2 with ⟨body, fuel, res, hlook, hrun, hne, hok⟩
  rw [lookupFn_of_mem full_moduleOk.nodup hfn] at hlook; cases hlook
  cases res with
  | outOfFuel => exact False.elim (hne rfl)
  | ub => exact False.elim hok
  | exit g xs m' => exact False.elim (hX g _ xs m' hok)
  | ok r_out m_out =>
    exact ⟨r_out, m_out, hok, runEnv_wp_of_det hfn hrun⟩

private theorem wp_to_runEnv_call {fn : Fn} (hfn : fn ∈ kissatModule.fns)
    {args : Tup Val fn.as} {m : Mem 64} {P Q : Post fn.rs}
    (hwp : Func.wp (Env.ofModule kissatModule (runEnv kissatModule)) fn.body args m Q
      (fun _ _ _ _ => False))
    (hPQ : ∀ r m', Q r m' → P r m') :
    (Env.ofModule kissatModule (runEnv kissatModule)) fn.name fn.as fn.rs args m P
      (fun _ _ _ _ => False) := by
  obtain ⟨fuel, r, m', hrun, hq⟩ :=
    interpFn_terminates_of_wp runEnv_kissat_moduleOk rfl hfn hwp
  exact runEnv_call_intro hfn hrun (hPQ r m' hq)

public theorem sep_eq_eq_l {a : Mem 64} {P : Mem 64 → Prop} {m : Mem 64}
    (h : (Eq a ⋆ P) m) : ∃ b, m = a.union b ∧ a.inter b = ∅ ∧ P b := by
  rw [sep_iff] at h
  obtain ⟨_, b, hu, hdj, rfl, hb⟩ := h
  exact ⟨b, hu.symm, hdj, hb⟩

private theorem sep_eq_uniq {P Q : Mem 64 → Prop}
    (hP : ∀ {m₁ m₂}, P m₁ → P m₂ → m₁ = m₂) (hQ : ∀ {m₁ m₂}, Q m₁ → Q m₂ → m₁ = m₂)
    {m₁ m₂ : Mem 64} (h1 : (P ⋆ Q) m₁) (h2 : (P ⋆ Q) m₂) : m₁ = m₂ := by
  obtain ⟨_, _, rfl, _, ha₁, hb₁⟩ := sep_iff.mp h1
  obtain ⟨_, _, rfl, _, ha₂, hb₂⟩ := sep_iff.mp h2
  rw [hP ha₁ ha₂, hQ hb₁ hb₂]

public theorem sep_eq_uniq3 {a b c m₁ m₂ : Mem 64}
    (h1 : (Eq a ⋆ Eq b ⋆ Eq c) m₁) (h2 : (Eq a ⋆ Eq b ⋆ Eq c) m₂) : m₁ = m₂ :=
  sep_eq_uniq (sep_eq_uniq (fun h₁ h₂ => h₁.symm.trans h₂) (fun h₁ h₂ => h₁.symm.trans h₂))
    (fun h₁ h₂ => h₁.symm.trans h₂) h1 h2

public theorem bv64_ult_sub_allOnes_false (a b : BitVec 64)
    (hfit : a.toNat + b.toNat < 2 ^ 64) : (~~~(0 : BitVec 64) - a).ult b = false := by
  have hall : (~~~(0 : BitVec 64)).toNat = 2 ^ 64 - 1 := by decide
  have h1 : a ≤ ~~~(0 : BitVec 64) :=
    BitVec.le_def.mpr (hall ▸ Nat.le_sub_one_of_lt a.isLt)
  have hsub : (~~~(0 : BitVec 64) - a).toNat = 2 ^ 64 - 1 - a.toNat := by
    rw [BitVec.toNat_sub_of_le h1, hall]
  change decide ((~~~(0 : BitVec 64) - a) < b) = false
  rw [decide_eq_false_iff_not, BitVec.lt_def, hsub]
  exact Nat.not_lt.mpr (Nat.le_sub_of_add_le (Nat.add_comm _ _ ▸ Nat.le_sub_one_of_lt hfit))

public theorem bv64_ult_const_false {a b : Nat} (hlt : a < 2 ^ 64) (hb : b < 2 ^ 64)
    (hle : b ≤ a) : ((BitVec.ofNat 64 a).ult (BitVec.ofNat 64 b)) = false := by
  change decide (BitVec.ofNat 64 a < BitVec.ofNat 64 b) = false
  rw [decide_eq_false_iff_not, BitVec.lt_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt hb]
  exact Nat.not_lt.mpr hle

private theorem pad_zero_of_align64 {w : BitVec 64} (h : w.toNat % 64 = 0) :
    ((8 - (w &&& 7) &&& 7 : BitVec 64)) = 0#64 :=
  bv64_mod8_0 (Nat.mod_eq_zero_of_dvd
    (Nat.dvd_trans (by decide : 8 ∣ 64) (Nat.dvd_of_mod_eq_zero h)))

private theorem sbs_guards {cnfPtr workPtr : BitVec 64} {cnfLen wlen : Nat}
    (hbuf : DetBuffersFit cnfPtr workPtr cnfLen wlen) (hw3456 : 3456 ≤ wlen) :
    ((~~~(0 : BitVec 64) - cnfPtr).ult (BitVec.ofNat 64 cnfLen) = false) ∧
    ((~~~(0 : BitVec 64) - workPtr).ult (BitVec.ofNat 64 wlen) = false) ∧
    ((BitVec.ofNat 64 wlen).ult (((8 - (workPtr &&& 7)) &&& 7) + 3456) = false) ∧
    (((8 - (workPtr &&& 7)) &&& 7 : BitVec 64) = 0#64) := by
  have hclt : cnfLen < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.le_add_left _ _) hbuf.in_fit
  have hwlt : wlen < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.le_add_left _ _) hbuf.work_fit
  have hpad := pad_zero_of_align64 hbuf.workAlign64
  refine ⟨bv64_ult_sub_allOnes_false _ _
      (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hclt]; exact hbuf.in_fit),
    bv64_ult_sub_allOnes_false _ _
      (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hwlt]; exact hbuf.work_fit),
    ?_, hpad⟩
  rw [hpad]; exact bv64_ult_const_false hwlt (by decide : 3456 < 2 ^ 64) hw3456

private theorem solveBytes_wp_of_seeded
    {c cl w wl fl : BitVec 64} {m : Mem 64} {Q : Post [i64]}
    (h : Func.wp (Env.ofModule kissatModule (runEnv kissatModule))
      Src.Search.kissat_solve_bytes_seeded_body (c, cl, w, wl, fl, 0#64, ()) m Q
      (fun _ _ _ _ => False)) :
    Func.wp (Env.ofModule kissatModule (runEnv kissatModule))
      Src.Search.kissat_solve_bytes_body (c, cl, w, wl, fl, ()) m Q
      (fun _ _ _ _ => False) := by
  dsimp only [Func.wp, Src.Search.kissat_solve_bytes_body]
  exact ⟨_, _, wp_to_runEnv_call fnSolveBytesSeeded_mem h fun _ _ hp => hp,
    fun _ _ hp => hp, fun _ _ _ _ hx => hx⟩

private theorem wp_sbs_dispatch
    {c cl w wl fl : BitVec 64} {m : Mem 64} {Q : Post [i64]}
    (h : (fl = 0#64 ∧ Q (0#64, ()) m) ∨
      (fl ≠ 0#64 ∧ c ≠ 0#64 ∧ w ≠ 0#64 ∧
        (~~~(0 : BitVec 64) - c).ult cl = false ∧
        (~~~(0 : BitVec 64) - w).ult wl = false ∧
        wl.ult (((8 - (w &&& 7)) &&& 7) + 3456) = false ∧
        ((8 - (w &&& 7)) &&& 7 : BitVec 64) = 0#64 ∧
        ((∃ f_iw m_iw, interpFn kissatModule f_iw fnInitWorkspace
            (c, c + cl, w, wl, fl, ()) m = .ok (0#64, ()) m_iw ∧ Q (0#64, ()) m_iw) ∨
         (∃ (m₂ : Mem 64) (f₁ f₂ : Nat) (r_iw : Tup Val [i64]) (m_iw : Mem 64),
            interpFn kissatModule f₁ fnInitWorkspace (c, c + cl, w, wl, fl, ()) m =
              .ok r_iw m_iw ∧
            interpFn kissatModule f₂ fnInitWorkspace (c, c + cl, w, wl, fl, ()) m₂ =
              .ok r_iw m_iw ∧
            Func.wp (Env.ofModule kissatModule (runEnv kissatModule))
              Src.Search.kissat_solve_bytes_seeded_body (c, cl, w, wl, fl, 0#64, ()) m₂ Q
              (fun _ _ _ _ => False))))) :
    Func.wp (Env.ofModule kissatModule (runEnv kissatModule))
      Src.Search.kissat_solve_bytes_seeded_body (c, cl, w, wl, fl, 0#64, ()) m Q
      (fun _ _ _ _ => False) := by
  rcases h with ⟨rfl, hQ⟩ | ⟨hf_ne, hc_ne, hw_ne, hlt_c, hlt_w, hlt_a, hpad, hrest⟩
  · dsimp only [Func.wp, Src.Search.kissat_solve_bytes_seeded_body]
    exact jnz_true rfl hQ
  · rcases hrest with ⟨f_iw, m_iw, hiw, hQ⟩ | ⟨m₂, f₁, f₂, r_iw, m_iw, hiw₁, hiw₂, h2_sbs⟩
    · dsimp only [Func.wp, Src.Search.kissat_solve_bytes_seeded_body]
      refine jnz_false (beq_false_of_ne hf_ne) (jnz_false (beq_false_of_ne hc_ne)
        (jnz_false (beq_false_of_ne hw_ne) (jnz_false hlt_c (jnz_false hlt_w
          (jnz_false hlt_a ?_)))))
      refine ⟨fun (r : Tup Val [i64]) m' => r = (0#64, PUnit.unit) ∧ m' = m_iw,
        fun _ _ _ _ => False, ?_, ?_, fun _ _ _ _ hx => hx⟩
      · dsimp only [vals, Arg.val, lift2]
        rw [hpad, BitVec.add_zero, BitVec.sub_zero]
        exact runEnv_call_intro
          (P := fun (r : Tup Val [i64]) m' => r = (0#64, PUnit.unit) ∧ m' = m_iw)
          fnInitWorkspace_mem hiw ⟨rfl, rfl⟩
      · rintro _ _ ⟨rfl, rfl⟩
        exact jnz_true rfl hQ
    · dsimp only [Func.wp, Src.Search.kissat_solve_bytes_seeded_body] at h2_sbs ⊢
      refine jnz_false (beq_false_of_ne hf_ne) (jnz_false (beq_false_of_ne hc_ne)
        (jnz_false (beq_false_of_ne hw_ne) (jnz_false hlt_c (jnz_false hlt_w
          (jnz_false hlt_a ?_)))))
      have h2_iw := (((((h2_sbs.2 (beq_false_of_ne hf_ne)).2 (beq_false_of_ne hc_ne)).2
        (beq_false_of_ne hw_ne)).2 hlt_c).2 hlt_w).2 hlt_a
      obtain ⟨P_iw, E_iw, hcall_iw, hcont_iw, hX_iw⟩ := h2_iw
      change Env.ofModule kissatModule (runEnv kissatModule) "kissat_init_workspace"
        [i64, i64, i64, i64, i64] [i64]
        (c, c + cl, w + ((8 - (w &&& 7)) &&& 7), wl - ((8 - (w &&& 7)) &&& 7), fl, ())
        m₂ P_iw E_iw at hcall_iw
      rw [hpad, BitVec.add_zero, BitVec.sub_zero] at hcall_iw
      refine ⟨P_iw, E_iw, ?_, hcont_iw, hX_iw⟩
      dsimp only [vals, Arg.val, lift2]
      rw [hpad, BitVec.add_zero, BitVec.sub_zero]
      exact runEnv_call_intro fnInitWorkspace_mem hiw₁
        (runEnv_call_extract fnInitWorkspace_mem hiw₂ hcall_iw)

public theorem kissat_solve_bytes_fuel0_eq
    {cnfPtr workPtr : BitVec 64} {cnfLen wlen : Nat} {m : Mem 64} :
    detOutcome kissatModule fnSolveBytes
      (cnfPtr, BitVec.ofNat 64 cnfLen, workPtr, BitVec.ofNat 64 wlen, 0#64, ()) m =
      ((0#64, ()), m) :=
  detOutcome_eq_of_wp runEnv_kissat_moduleOk rfl fnSolveBytes_mem
    (solveBytes_wp_of_seeded (wp_sbs_dispatch (.inl ⟨rfl, ⟨rfl, rfl⟩⟩)))

public theorem solveBytes_iw0_eq
    {cnfPtr workPtr fuel : BitVec 64} {cnfBytes : List UInt8} {wlen : Nat}
    {m m_iw : Mem 64}
    (hbuf : DetBuffersFit cnfPtr workPtr cnfBytes.length wlen)
    (hw3456 : 3456 ≤ wlen) (hf_ne : fuel ≠ 0#64)
    {f_iw : Nat}
    (hiw : interpFn kissatModule f_iw fnInitWorkspace
      (cnfPtr, cnfPtr + BitVec.ofNat 64 cnfBytes.length, workPtr, BitVec.ofNat 64 wlen, fuel, ())
      m = .ok (0#64, ()) m_iw) :
    detOutcome kissatModule fnSolveBytes
      (cnfPtr, BitVec.ofNat 64 cnfBytes.length, workPtr, BitVec.ofNat 64 wlen, fuel, ()) m =
      ((0#64, ()), m_iw) := by
  obtain ⟨hlt_c, hlt_w, hlt_a, hpad⟩ := sbs_guards hbuf hw3456
  exact detOutcome_eq_of_wp runEnv_kissat_moduleOk rfl fnSolveBytes_mem
    (solveBytes_wp_of_seeded (wp_sbs_dispatch
      (.inr ⟨hf_ne, hbuf.1, hbuf.2.1, hlt_c, hlt_w, hlt_a, hpad,
        .inl ⟨f_iw, m_iw, hiw, rfl, rfl⟩⟩)))

public theorem solveBytes_eq_of_iw_eq
    {cnfPtr workPtr fuel : BitVec 64} {cnfBytes : List UInt8} {wlen : Nat}
    {m₁ m₂ : Mem 64}
    (hbuf : DetBuffersFit cnfPtr workPtr cnfBytes.length wlen)
    (hw3456 : 3456 ≤ wlen) (hf_ne : fuel ≠ 0#64)
    {f_sb : Nat} {res₂ : Tup Val [i64]} {m₂' : Mem 64}
    (hsb₂ : interpFn kissatModule f_sb fnSolveBytes
      (cnfPtr, BitVec.ofNat 64 cnfBytes.length, workPtr, BitVec.ofNat 64 wlen, fuel, ()) m₂ =
      .ok res₂ m₂')
    {f_iw1 f_iw2 : Nat} {r_iw : Tup Val [i64]} {m_iw : Mem 64}
    (hiw₁ : interpFn kissatModule f_iw1 fnInitWorkspace
      (cnfPtr, cnfPtr + BitVec.ofNat 64 cnfBytes.length, workPtr, BitVec.ofNat 64 wlen, fuel, ())
      m₁ = .ok r_iw m_iw)
    (hiw₂ : interpFn kissatModule f_iw2 fnInitWorkspace
      (cnfPtr, cnfPtr + BitVec.ofNat 64 cnfBytes.length, workPtr, BitVec.ofNat 64 wlen, fuel, ())
      m₂ = .ok r_iw m_iw) :
    detOutcome kissatModule fnSolveBytes
      (cnfPtr, BitVec.ofNat 64 cnfBytes.length, workPtr, BitVec.ofNat 64 wlen, fuel, ()) m₁ =
      detOutcome kissatModule fnSolveBytes
        (cnfPtr, BitVec.ofNat 64 cnfBytes.length, workPtr, BitVec.ofNat 64 wlen, fuel, ()) m₂ := by
  obtain ⟨hlt_c, hlt_w, hlt_a, hpad⟩ := sbs_guards hbuf hw3456
  have h2 := runEnv_wp_of_det fnSolveBytes_mem hsb₂
  change Func.wp _ Src.Search.kissat_solve_bytes_body _ _ _ _ at h2
  dsimp only [Func.wp, Src.Search.kissat_solve_bytes_body] at h2
  obtain ⟨_, _, hcall_sbs, hcont_sbs, hX_sb⟩ := h2
  obtain ⟨r_sbs, m_sbs, hP_sb, h2_sbs⟩ := runEnv_call_to_wp fnSolveBytesSeeded_mem hX_sb hcall_sbs
  have hcont_sb2 := hcont_sbs r_sbs m_sbs hP_sb
  change ((r_sbs.1, ()) = res₂ ∧ m_sbs = m₂') at hcont_sb2
  obtain ⟨hr_eq, rfl⟩ := hcont_sb2
  have hr_eq' : r_sbs = res₂ := Prod.ext (congrArg Prod.fst hr_eq) rfl
  subst hr_eq'
  change Func.wp (Env.ofModule kissatModule (runEnv kissatModule))
    Src.Search.kissat_solve_bytes_seeded_body _ _ _ _ at h2_sbs
  have hwp_sbs1 := wp_sbs_dispatch
    (.inr ⟨hf_ne, hbuf.1, hbuf.2.1, hlt_c, hlt_w, hlt_a, hpad,
      .inr ⟨m₂, f_iw1, f_iw2, r_iw, m_iw, hiw₁, hiw₂, h2_sbs⟩⟩)
  rw [detOutcome_eq_of_wp runEnv_kissat_moduleOk rfl fnSolveBytes_mem
      (solveBytes_wp_of_seeded hwp_sbs1),
    detOutcome_eq_of_interpFn hsb₂]

public theorem fullEnv_has_init_state :
    fullEnv.Has "kissat_init_state" Spec.Internal.kissatInitStateSpec :=
  Env.Sat.has fullEnv_sat_internal (List.mem_of_getElem? (i := 10) rfl) (fun _ _ _ _ _ h => h)

public theorem bytes_append_sep_mem {ext tail : List UInt8} {workPtr hdr_addr : BitVec 64}
    (he_len : ext.length = 2304) (hhdr : hdr_addr = workPtr + 2304#64)
    (hw_fit : workPtr.toNat + (ext.length + tail.length) < 2 ^ 64) :
    bytes workPtr (ext ++ tail) = (bytes workPtr ext ⋆ bytes hdr_addr tail) := by
  have hsep := Mem.At_append_sep ext tail workPtr
    (Nat.le_of_lt (Nat.lt_of_le_of_lt (Nat.le_add_left _ _) hw_fit))
  rwa [he_len, ← hhdr] at hsep

private def bytesInt64 (xs : List (BitVec 64)) : List UInt8 :=
  xs.flatMap fun v => Int.toBytes 8 v.toInt

private theorem bytesInt64_length (xs : List (BitVec 64)) :
    (bytesInt64 xs).length = 8 * xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    dsimp only [bytesInt64] at ih ⊢
    rw [List.flatMap_cons, List.length_append, Int.toBytes_length, ih, List.length_cons,
      Nat.mul_succ, Nat.add_comm]

private theorem array64_eq_bytesInt64 (a : BitVec 64) (xs : List (BitVec 64))
    (h : 8 * xs.length ≤ 2 ^ 64) :
    array64 a xs = Eq ((bytesInt64 xs).At a) := by
  induction xs generalizing a with
  | nil =>
    change emp = Eq (([] : List UInt8).At a)
    exact eq_nil_At a
  | cons x xs ih =>
    have hl := bytesInt64_length xs
    have h' : 8 * xs.length + 8 ≤ 2 ^ 64 := Nat.mul_succ 8 xs.length ▸ h
    dsimp only [bytesInt64]
    change (cell64 a x ⋆ array64 (a + 8#64) xs) = _
    rw [List.flatMap_cons, ih _ (Nat.le_trans (Nat.le_add_right _ _) h')]
    change Eq ((Int.toBytes 8 x.toInt).At a) ⋆ Eq ((bytesInt64 xs).At (a + 8#64)) =
      Eq ((Int.toBytes 8 x.toInt ++ bytesInt64 xs).At a)
    rw [Mem.At_append_sep _ _ _ (by rw [Int.toBytes_length, hl, Nat.add_comm]; exact h'),
      Int.toBytes_length]

private theorem sep_bytes_split_ext {inPtr workPtr hdr_addr : BitVec 64}
    {cnfBytes wInit ext tail : List UInt8}
    (hdj : (cnfBytes.At inPtr).inter (wInit.At workPtr) = ∅)
    (hsep : bytes workPtr wInit = (bytes workPtr ext ⋆ bytes hdr_addr tail)) :
    let m := (cnfBytes.At inPtr).union (wInit.At workPtr)
    let mTail := (cnfBytes.At inPtr).union (tail.At hdr_addr)
    m = mTail.union (ext.At workPtr) ∧ mTail.inter (ext.At workPtr) = ∅ := by
  have hm_b : (bytes inPtr cnfBytes ⋆ bytes workPtr wInit)
      ((cnfBytes.At inPtr).union (wInit.At workPtr)) :=
    sep_iff.mpr ⟨_, _, rfl, hdj, rfl, rfl⟩
  rw [hsep, sep_comm (bytes workPtr ext), ← sep_assoc] at hm_b
  obtain ⟨_, _, hu, hdj_ab, hfa, rfl⟩ := sep_iff.mp hm_b
  obtain ⟨_, _, hua, _, rfl, rfl⟩ := sep_iff.mp hfa
  rw [← hua] at hu hdj_ab
  exact ⟨hu.symm, hdj_ab⟩

private theorem sep_bytes_join_ext {inPtr workPtr hdr_addr : BitVec 64}
    {cnfBytes ext tail' : List UInt8} {mTail' : Mem 64}
    (he_len : ext.length = 2304) (hhdr : hdr_addr = workPtr + 2304#64)
    (hfit : workPtr.toNat + (ext.length + tail'.length) < 2 ^ 64)
    (hdj : mTail'.inter (ext.At workPtr) = ∅)
    (hm_t : (bytes inPtr cnfBytes ⋆ bytes hdr_addr tail') mTail') :
    (bytes inPtr cnfBytes ⋆ bytes workPtr (ext ++ tail')) (mTail'.union (ext.At workPtr)) := by
  have hsep_all : ((bytes inPtr cnfBytes ⋆ bytes hdr_addr tail') ⋆ bytes workPtr ext)
      (mTail'.union (ext.At workPtr)) :=
    sep_iff.mpr ⟨_, _, rfl, hdj, hm_t, rfl⟩
  rw [sep_assoc, sep_comm (bytes hdr_addr tail')] at hsep_all
  rwa [bytes_append_sep_mem he_len hhdr hfit]

private theorem tiers_fns_lt0 : 0 < Src.Tiers.fns.length := by decide

private theorem wp_initWorkspace_step
    {cnf_ptr cnf_end work_base avail fuel : BitVec 64} {m_in m_out : Mem 64}
    {r_is : Tup Val [.bool]} {f_is : Nat} {Q : Post [i64]}
    (hlt_av : avail.ult 3456 = false)
    (hlt_ov : (~~~0#64 - avail).ult work_base = false)
    (hris : interpFn kissatModule f_is fnInitState
      (cnf_ptr, cnf_end, work_base + 2304#64, avail - 2304#64, fuel, ()) m_in = .ok r_is m_out)
    (hk_t : r_is.1 = true → ∃ m_pt,
      (∃ f_ti, interpFn kissatModule f_ti (Src.Tiers.fns[0]'tiers_fns_lt0)
        (work_base + 2304#64, ()) m_out = .ok () m_pt) ∧ Q (work_base + 2304#64, ()) m_pt)
    (hk_f : r_is.1 = false → Q (0#64, ()) m_out) :
    Func.wp (Env.ofModule kissatModule (runEnv kissatModule))
      Src.Internal.kissat_init_workspace_body
      (cnf_ptr, cnf_end, work_base, avail, fuel, ()) m_in Q (fun _ _ _ _ => False) := by
  dsimp only [Func.wp, Src.Internal.kissat_init_workspace_body]
  refine jnz_false hlt_av (jnz_false hlt_ov ?_)
  refine ⟨fun r m' => r = r_is ∧ m' = m_out, fun _ _ _ _ => False,
    runEnv_call_intro fnInitState_mem hris ⟨rfl, rfl⟩, ?_, fun _ _ _ _ h => h⟩
  rintro _ _ ⟨rfl, rfl⟩
  refine ⟨fun ht => ?_, fun hf => hk_f hf⟩
  obtain ⟨m_pt, ⟨f_ti, hti⟩, hQ⟩ := hk_t ht
  exact ⟨fun r m' => r = () ∧ m' = m_pt, fun _ _ _ _ => False,
    runEnv_call_intro fnMem_tiers0 hti ⟨rfl, rfl⟩,
    fun _ _ ⟨_, hm⟩ => hm ▸ hQ, fun _ _ _ _ h => h⟩

/-- Single-placement invariance wrt initial `[0, 2304)` bytes (`M6HdrExt` / stale `BVHdr`):
if `wInit₁, wInit₂` have equal length `wlen ≥ 3456` and agree on all offsets `off ≥ 2304`, then
`kissat_solve_bytes` returns the exact same return code, preserves `cnfBytes` and work buffer
bytes agreeing on `[2304, wlen)`, and whenever `fuel ≠ 0#64` and `kissat_init_workspace` succeeds
(in particular `r = 10#64` or `r = 20#64`), produces **bit-for-bit identical** post-memories! -/
public theorem kissat_solve_bytes_ext0_same_placement
    {inPtr workPtr fuel : BitVec 64} {cnfBytes wInit₁ wInit₂ : List UInt8}
    (hbuf : DetBuffersFit inPtr workPtr cnfBytes.length wInit₁.length)
    (hdj : DisjointBytes inPtr cnfBytes.length workPtr wInit₁.length)
    (hw3456 : 3456 ≤ wInit₁.length) (hw_len : wInit₁.length = wInit₂.length)
    (htail : ∀ off, 2304 ≤ off → off < wInit₁.length → wInit₁[off]? = wInit₂[off]?) :
    let m₁ := (cnfBytes.At inPtr).union (wInit₁.At workPtr)
    let m₂ := (cnfBytes.At inPtr).union (wInit₂.At workPtr)
    let res₁ := detOutcome kissatModule fnSolveBytes
      (inPtr, BitVec.ofNat 64 cnfBytes.length, workPtr, BitVec.ofNat 64 wInit₁.length, fuel, ()) m₁
    let res₂ := detOutcome kissatModule fnSolveBytes
      (inPtr, BitVec.ofNat 64 cnfBytes.length, workPtr, BitVec.ofNat 64 wInit₂.length, fuel, ()) m₂
    res₁.1 = res₂.1 ∧
    ((fuel ≠ 0#64 ∧ (detOutcome kissatModule fnInitWorkspace
        (inPtr, inPtr + BitVec.ofNat 64 cnfBytes.length, workPtr,
          BitVec.ofNat 64 wInit₁.length, fuel, ()) m₁).1.1 ≠ 0#64) →
      res₁.2 = res₂.2) ∧
    (∃ wOut₁ wOut₂ : List UInt8,
      wOut₁.length = wInit₁.length ∧ wOut₂.length = wInit₂.length ∧
      (bytes inPtr cnfBytes ⋆ bytes workPtr wOut₁) res₁.2 ∧
      (bytes inPtr cnfBytes ⋆ bytes workPtr wOut₂) res₂.2 ∧
      (∀ off, 2304 ≤ off → off < wInit₁.length → wOut₁[off]? = wOut₂[off]?)) := by
  intro m₁ m₂ res₁ res₂
  have hw2_len : wInit₂.length = wInit₁.length := hw_len.symm
  have hfit_c := hbuf.in_fit; have hfit_w := hbuf.work_fit
  have hwlt : wInit₁.length < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.le_add_left _ _) hfit_w
  have hw2304 : 2304 ≤ wInit₁.length := Nat.le_trans (by decide : 2304 ≤ 3456) hw3456
  have hw2304_2 : 2304 ≤ wInit₂.length := hw_len ▸ hw2304
  have hdj_cw₁ : (cnfBytes.At inPtr).inter (wInit₁.At workPtr) = ∅ :=
    bytes_At_inter_empty hfit_c hfit_w hdj
  have hdj_cw₂ : (cnfBytes.At inPtr).inter (wInit₂.At workPtr) = ∅ :=
    bytes_At_inter_empty hfit_c (hw_len ▸ hfit_w) (hw_len ▸ hdj)
  by_cases hfl0 : fuel = 0#64
  · subst hfl0
    have hr1 : res₁ = ((0#64, ()), m₁) := kissat_solve_bytes_fuel0_eq
    have hr2 : res₂ = ((0#64, ()), m₂) := by
      have hm2_res_eq : res₂ = detOutcome kissatModule fnSolveBytes
          (inPtr, BitVec.ofNat 64 cnfBytes.length, workPtr, BitVec.ofNat 64 wInit₁.length,
            0#64, ()) m₂ :=
        congrArg (fun n => detOutcome kissatModule fnSolveBytes
          (inPtr, BitVec.ofNat 64 cnfBytes.length, workPtr, BitVec.ofNat 64 n, 0#64, ()) m₂)
          hw_len.symm
      exact hm2_res_eq.trans kissat_solve_bytes_fuel0_eq
    have hm1_b : (bytes inPtr cnfBytes ⋆ bytes workPtr wInit₁) m₁ :=
      sep_iff.mpr ⟨_, _, rfl, hdj_cw₁, rfl, rfl⟩
    have hm2_b : (bytes inPtr cnfBytes ⋆ bytes workPtr wInit₂) m₂ :=
      sep_iff.mpr ⟨_, _, rfl, hdj_cw₂, rfl, rfl⟩
    exact ⟨by rw [hr1, hr2], fun ⟨hf, _⟩ => absurd rfl hf,
      wInit₁, wInit₂, rfl, rfl, hr1 ▸ hm1_b, hr2 ▸ hm2_b, htail⟩
  · let ext₁ := wInit₁.take 2304
    let ext₂ := wInit₂.take 2304
    let tail := wInit₁.drop 2304
    have he1_len : ext₁.length = 2304 := by rw [List.length_take, Nat.min_eq_left hw2304]
    have he2_len : ext₂.length = 2304 := by rw [List.length_take, Nat.min_eq_left hw2304_2]
    have htail_len : tail.length = wInit₁.length - 2304 := List.length_drop
    have htail_eq2 : wInit₂.drop 2304 = tail := by
      apply List.ext_getElem?
      intro i
      by_cases hi : i < wInit₁.length - 2304
      · rw [List.getElem?_drop, List.getElem?_drop]
        exact (htail (2304 + i) (Nat.le_add_right _ _)
          (Nat.add_comm i 2304 ▸ Nat.add_lt_of_lt_sub hi)).symm
      · have hle : wInit₁.length - 2304 ≤ i := Nat.not_lt.mp hi
        rw [List.getElem?_eq_none (by rw [List.length_drop, hw2_len]; exact hle),
          List.getElem?_eq_none (by rw [List.length_drop]; exact hle)]
    have hw1_app : ext₁ ++ tail = wInit₁ := List.take_append_drop 2304 wInit₁
    have hw2_app : ext₂ ++ tail = wInit₂ := htail_eq2 ▸ List.take_append_drop 2304 wInit₂
    let hdr_addr := workPtr + 2304#64
    let cnf_end := inPtr + BitVec.ofNat 64 cnfBytes.length
    have hhdr_fit : workPtr.toNat + 2304 < 2 ^ 64 :=
      Nat.lt_of_le_of_lt (Nat.add_le_add_left hw2304 _) hfit_w
    have hhdr_nat : hdr_addr.toNat = workPtr.toNat + 2304 := by
      dsimp only [hdr_addr]
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by decide : 2304 < 2 ^ 64),
        Nat.mod_eq_of_lt hhdr_fit]
    have hsum_tail : 2304 + tail.length = wInit₁.length := by
      rw [htail_len]; exact Nat.add_sub_of_le hw2304
    have hwe1_sep : bytes workPtr wInit₁ = (bytes workPtr ext₁ ⋆ bytes hdr_addr tail) := by
      rw [← hw1_app]
      exact bytes_append_sep_mem he1_len rfl (by rw [he1_len, hsum_tail]; exact hfit_w)
    have hwe2_sep : bytes workPtr wInit₂ = (bytes workPtr ext₂ ⋆ bytes hdr_addr tail) := by
      rw [← hw2_app]
      exact bytes_append_sep_mem he2_len rfl (by rw [he2_len, hsum_tail]; exact hfit_w)
    have hhdr_tail_fit : hdr_addr.toNat + (wInit₁.length - 2304) < 2 ^ 64 := by
      rw [hhdr_nat, Nat.add_assoc, Nat.add_sub_of_le hw2304]; exact hfit_w
    let mTail := (cnfBytes.At inPtr).union (tail.At hdr_addr)
    have hmTail_sep : (bytes inPtr cnfBytes ⋆ region hdr_addr (wInit₁.length - 2304) ⋆ emp)
        mTail :=
      solveBytesSpec_mem htail_len hfit_c hhdr_tail_fit (by
        rcases hdj with h0 | h0 | hle | hle
        · exact .inl h0
        · exact .inr (.inl (Nat.sub_eq_zero_of_le (h0 ▸ Nat.zero_le _)))
        · exact .inr (.inr (.inl (by rw [hhdr_nat]; exact Nat.le_trans hle (Nat.le_add_right _ _))))
        · exact .inr (.inr (.inr (by
            rw [hhdr_nat, Nat.add_assoc, Nat.add_sub_of_le hw2304]; exact hle))))
    have hm1_eq : m₁ = mTail.union (ext₁.At workPtr) ∧ mTail.inter (ext₁.At workPtr) = ∅ :=
      sep_bytes_split_ext hdj_cw₁ hwe1_sep
    have hm2_eq : m₂ = mTail.union (ext₂.At workPtr) ∧ mTail.inter (ext₂.At workPtr) = ∅ :=
      sep_bytes_split_ext hdj_cw₂ hwe2_sep
    let Q_is : Post [.bool] := fun ok m' =>
      match ok.1 with
      | true =>
        ∃ (hd : FullHdr)
          (a : Spec.Internal.InitDynArrs hd.max_vars.toNat hd.arena_cap.toNat hd.wcap.toNat
            hd.delayed_cap.toNat hd.red_cap.toNat hd.extend_cap.toNat hd.scratch_cap.toNat)
          (j : Nat) (rest : List UInt8),
          Spec.Internal.InitStateHdrOk hd hdr_addr (wInit₁.length - 2304) inPtr cnfBytes j rest
            fuel ∧
          (bytes inPtr cnfBytes ⋆ Eq (hd.At hdr_addr) ⋆
            Spec.Internal.initStateArrsMem hd (wInit₁.length - 2304) a ⋆ emp) m'
      | false => (bytes inPtr cnfBytes ⋆ region hdr_addr (wInit₁.length - 2304) ⋆ emp) m'
    have hav_lt : wInit₁.length - 2304 < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.sub_le _ _) hwlt
    have hav_toNat : (BitVec.ofNat 64 (wInit₁.length - 2304)).toNat = wInit₁.length - 2304 := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hav_lt]
    have hmTail_sep' : (bytes inPtr cnfBytes ⋆
        region hdr_addr (BitVec.ofNat 64 (wInit₁.length - 2304)).toNat ⋆ emp) mTail := by
      rw [hav_toNat]; exact hmTail_sep
    have hwp_is : fullEnv "kissat_init_state" [i64, i64, i64, i64, i64] [.bool]
        (inPtr, cnf_end, hdr_addr, BitVec.ofNat 64 (wInit₁.length - 2304), fuel, ()) mTail
        Q_is (fun _ _ _ _ => False) :=
      fullEnv_has_init_state _ _ _ _
        ⟨cnfBytes, emp, rfl, hfit_c, by rw [hav_toNat]; exact hhdr_tail_fit,
          by rw [hav_toNat]; exact Nat.le_sub_of_add_le' hw3456, hmTail_sep',
          fun m' hm' _ => by dsimp only [Q_is]; rw [hav_toNat] at hm'; exact hm',
          fun hd a j rest m' hsOk hm' => by
            dsimp only [Q_is]
            rw [hav_toNat] at hsOk hm'
            exact ⟨hd, a, j, rest, hsOk, hm'⟩⟩
    obtain ⟨hq_is, f_is, hrun_is⟩ := detOutcome_spec full_moduleOk rfl fnInitState_mem hwp_is
    let r_is := (detOutcome kissatModule fnInitState
      (inPtr, cnf_end, hdr_addr, BitVec.ofNat 64 (wInit₁.length - 2304), fuel, ()) mTail).1
    let mTail' := (detOutcome kissatModule fnInitState
      (inPtr, cnf_end, hdr_addr, BitVec.ofNat 64 (wInit₁.length - 2304), fuel, ()) mTail).2
    change Q_is r_is mTail' at hq_is
    change interpFn kissatModule f_is fnInitState
      (inPtr, cnf_end, hdr_addr, BitVec.ofNat 64 (wInit₁.length - 2304), fuel, ()) mTail =
      .ok r_is mTail' at hrun_is
    obtain ⟨hdj_1, hrun_is1⟩ := interpFlat_frame hm1_eq.2 hrun_is
    obtain ⟨hdj_2, hrun_is2⟩ := interpFlat_frame hm2_eq.2 hrun_is
    rw [← hm1_eq.1] at hrun_is1
    rw [← hm2_eq.1] at hrun_is2
    have hlt_av := bv64_ult_const_false hwlt (by decide : 3456 < 2 ^ 64) hw3456
    have hlt_ov := bv64_ult_sub_allOnes_false (BitVec.ofNat 64 wInit₁.length) workPtr
      (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hwlt, Nat.add_comm]; exact hfit_w)
    have hsub_av : BitVec.ofNat 64 wInit₁.length - 2304#64 =
        BitVec.ofNat 64 (wInit₁.length - 2304) := by
      apply BitVec.eq_of_toNat_eq
      have h2304 : (2304#64 : BitVec 64).toNat = 2304 := by decide
      have h2304le : (2304#64 : BitVec 64) ≤ BitVec.ofNat 64 wInit₁.length := by
        rw [BitVec.le_def, h2304, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hwlt]; exact hw2304
      rw [BitVec.toNat_sub_of_le h2304le, h2304, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt hwlt, Nat.mod_eq_of_lt hav_lt]
    have hiw_step : ∀ (m_in m_out : Mem 64),
        interpFn kissatModule f_is fnInitState
          (inPtr, cnf_end, hdr_addr, BitVec.ofNat 64 (wInit₁.length - 2304), fuel, ()) m_in =
          .ok r_is m_out →
        ((r_is.1 = false → ∃ f_iw, interpFn kissatModule f_iw fnInitWorkspace
          (inPtr, cnf_end, workPtr, BitVec.ofNat 64 wInit₁.length, fuel, ()) m_in =
          .ok (0#64, ()) m_out) ∧
        (r_is.1 = true → ∀ m_pt,
          (∃ f_ti, interpFn kissatModule f_ti (Src.Tiers.fns[0]'tiers_fns_lt0) (hdr_addr, ())
            m_out = .ok () m_pt) →
          ∃ f_iw, interpFn kissatModule f_iw fnInitWorkspace
            (inPtr, cnf_end, workPtr, BitVec.ofNat 64 wInit₁.length, fuel, ()) m_in =
            .ok (hdr_addr, ()) m_pt)) := by
      intro m_in m_out hris
      have hris' : interpFn kissatModule f_is fnInitState
          (inPtr, cnf_end, workPtr + 2304#64, BitVec.ofNat 64 wInit₁.length - 2304#64, fuel, ())
          m_in = .ok r_is m_out := by rwa [hsub_av]
      constructor
      · intro hf_is
        have hwp_iw := wp_initWorkspace_step (Q := fun r m' => r = (0#64, ()) ∧ m' = m_out)
          hlt_av hlt_ov hris' (fun ht => Bool.noConfusion (hf_is.symm.trans ht))
          (fun _ => ⟨rfl, rfl⟩)
        obtain ⟨f_iw, _, _, hiw_run, h1, h2⟩ :=
          interpFn_terminates_of_wp runEnv_kissat_moduleOk rfl fnInitWorkspace_mem hwp_iw
        rw [h1, h2] at hiw_run; exact ⟨f_iw, hiw_run⟩
      · intro ht_is m_pt hti
        have hwp_iw := wp_initWorkspace_step (Q := fun r m' => r = (hdr_addr, ()) ∧ m' = m_pt)
          hlt_av hlt_ov hris' (fun _ => ⟨m_pt, hti, ⟨rfl, rfl⟩⟩)
          (fun hf => Bool.noConfusion (ht_is.symm.trans hf))
        obtain ⟨f_iw, _, _, hiw_run, h1, h2⟩ :=
          interpFn_terminates_of_wp runEnv_kissat_moduleOk rfl fnInitWorkspace_mem hwp_iw
        rw [h1, h2] at hiw_run; exact ⟨f_iw, hiw_run⟩
    have hm2_res_eq : res₂ = detOutcome kissatModule fnSolveBytes
        (inPtr, BitVec.ofNat 64 cnfBytes.length, workPtr, BitVec.ofNat 64 wInit₁.length, fuel, ())
        m₂ :=
      congrArg (fun n => detOutcome kissatModule fnSolveBytes
        (inPtr, BitVec.ofNat 64 cnfBytes.length, workPtr, BitVec.ofNat 64 n, fuel, ()) m₂)
        hw_len.symm
    cases hr_is_b : r_is.1 with
    | false =>
      dsimp only [Q_is] at hq_is; rw [hr_is_b] at hq_is
      obtain ⟨f_iw1, hiw1⟩ := (hiw_step m₁ (mTail'.union (ext₁.At workPtr)) hrun_is1).1 hr_is_b
      obtain ⟨f_iw2, hiw2⟩ := (hiw_step m₂ (mTail'.union (ext₂.At workPtr)) hrun_is2).1 hr_is_b
      have hres1 : res₁ = ((0#64, ()), mTail'.union (ext₁.At workPtr)) :=
        solveBytes_iw0_eq hbuf hw3456 hfl0 hiw1
      have hres2 : res₂ = ((0#64, ()), mTail'.union (ext₂.At workPtr)) :=
        hm2_res_eq.trans (solveBytes_iw0_eq hbuf hw3456 hfl0 hiw2)
      have hne0 : (detOutcome kissatModule fnInitWorkspace
          (inPtr, cnf_end, workPtr, BitVec.ofNat 64 wInit₁.length, fuel, ()) m₁).1.1 = 0#64 := by
        rw [detOutcome_eq_of_interpFn hiw1]
      rw [sep_emp] at hq_is
      have hm_rev : (region hdr_addr (wInit₁.length - 2304) ⋆ bytes inPtr cnfBytes) mTail' :=
        sep_comm (bytes inPtr cnfBytes) _ ▸ hq_is
      obtain ⟨tail', htail'_len, hm_t⟩ := region_sep_elim hm_rev
      have hm_t' : (bytes inPtr cnfBytes ⋆ bytes hdr_addr tail') mTail' :=
        sep_comm (bytes hdr_addr tail') _ ▸ hm_t
      have hsum_t' : 2304 + tail'.length = wInit₁.length := by
        rw [htail'_len]; exact Nat.add_sub_of_le hw2304
      have hm1_out := sep_bytes_join_ext he1_len rfl (by rw [he1_len, hsum_t']; exact hfit_w)
        hdj_1 hm_t'
      have hm2_out := sep_bytes_join_ext he2_len rfl (by rw [he2_len, hsum_t']; exact hfit_w)
        hdj_2 hm_t'
      refine ⟨by rw [hres1, hres2], fun ⟨_, hne⟩ => absurd hne0 hne,
        ext₁ ++ tail', ext₂ ++ tail',
        by rw [List.length_append, he1_len, hsum_t'],
        by rw [List.length_append, he2_len, hsum_t', hw_len],
        hres1 ▸ hm1_out, hres2 ▸ hm2_out, fun off hoff _ => ?_⟩
      rw [List.getElem?_append_right (he1_len.symm ▸ hoff),
        List.getElem?_append_right (he2_len.symm ▸ hoff), he1_len, he2_len]
    | true =>
      dsimp only [Q_is] at hq_is; rw [hr_is_b] at hq_is
      obtain ⟨hd, a, j, rest, _, hm_tail'⟩ := hq_is
      have hm_hd : (Eq (hd.At hdr_addr) ⋆
          (bytes inPtr cnfBytes ⋆ Spec.Internal.initStateArrsMem hd (wInit₁.length - 2304) a))
          mTail' := by
        rw [sep_emp, sep_comm (bytes inPtr cnfBytes), sep_assoc] at hm_tail'
        exact hm_tail'
      obtain ⟨m_rest, hm_rest_eq, hdj_rest, _⟩ := sep_eq_eq_l hm_hd
      have hm_tail_split : (Eq (hd.At hdr_addr) ⋆ Eq m_rest) mTail' :=
        hm_rest_eq ▸ sep_iff.mpr ⟨_, _, rfl, hdj_rest, rfl, rfl⟩
      obtain ⟨ew₁, hew1_len, hew1⟩ := region_to_array64 288 (by decide) ⟨ext₁, he1_len, rfl⟩
      obtain ⟨ew₂, hew2_len, hew2⟩ := region_to_array64 288 (by decide) ⟨ext₂, he2_len, rfl⟩
      have heq_base : hdr_addr - 2304#64 = workPtr := BitVec.add_sub_cancel workPtr 2304#64
      have run_tiers : ∀ (ext_w : Mem 64) (ew : List (BitVec 64)),
          ew.length = 288 → array64 workPtr ew ext_w → mTail'.inter ext_w = ∅ →
          ∃ m_pt, (∃ f_ti, interpFn kissatModule f_ti (Src.Tiers.fns[0]'tiers_fns_lt0)
            (hdr_addr, ()) (mTail'.union ext_w) = .ok () m_pt) ∧
            (Eq (hd.At hdr_addr) ⋆
              Eq ((bytesInt64 (Spec.Tiers.m6InitExt hd.switched)).At workPtr) ⋆ Eq m_rest)
              m_pt := by
        intro ext_w ew hew_len hew hdj_ew
        have hsep_in : (Eq (hd.At hdr_addr) ⋆ array64 (hdr_addr - 2304#64) ew ⋆ Eq m_rest)
            (mTail'.union ext_w) := by
          rw [heq_base]
          have hs1 : ((Eq (hd.At hdr_addr) ⋆ Eq m_rest) ⋆ array64 workPtr ew)
              (mTail'.union ext_w) :=
            sep_iff.mpr ⟨_, _, rfl, hdj_ew, hm_tail_split, hew⟩
          rw [sep_assoc, sep_comm (Eq m_rest), ← sep_assoc] at hs1
          exact hs1
        let rf : Mem 64 → Prop :=
          bytes hdr_addr ((Spec.FullHdr.toBytes hd).take 560) ⋆
          bytes (hdr_addr + 568#64) ((Spec.FullHdr.toBytes hd).drop 568) ⋆ Eq m_rest
        have hwm : (Config.wmMem false hdr_addr hd.switched ew ⋆ rf) (mTail'.union ext_w) :=
          (congrFun (Proofs.Tiers.hdr_ext_to_wmMem_false hd hdr_addr ew (Eq m_rest)) _).mp hsep_in
        have hwp_ti : fullEnv "kissat_tiers_init" [i64] [] (hdr_addr, ()) (mTail'.union ext_w)
            (fun _ m' => (Config.wmMem false hdr_addr hd.switched
              (Spec.Tiers.m6InitExt hd.switched) ⋆ rf) m')
            (fun _ _ _ _ => False) :=
          fullEnv_has_tiers_init _ _ _ _ ⟨hd.switched, ew, rf, hew_len, hwm, fun m' hm' => hm'⟩
        obtain ⟨hm'_ti, f_ti, hrun_ti⟩ := detOutcome_spec full_moduleOk rfl fnMem_tiers0 hwp_ti
        have hback : (Eq (hd.At hdr_addr) ⋆
            array64 (hdr_addr - 2304#64) (Spec.Tiers.m6InitExt hd.switched) ⋆ Eq m_rest)
            (detOutcome kissatModule (Src.Tiers.fns[0]'tiers_fns_lt0)
              (hdr_addr, ()) (mTail'.union ext_w)).2 :=
          (congrFun (Proofs.Tiers.hdr_ext_to_wmMem_false hd hdr_addr
            (Spec.Tiers.m6InitExt hd.switched) (Eq m_rest)) _).mpr hm'_ti
        rw [heq_base] at hback
        have hm6_len : (Spec.Tiers.m6InitExt hd.switched).length = 288 := by
          simp only [Spec.Tiers.m6InitExt, List.length_set, List.length_replicate,
            Config.m6ExtWords]
        have harr_eq : array64 workPtr (Spec.Tiers.m6InitExt hd.switched) =
            Eq ((bytesInt64 (Spec.Tiers.m6InitExt hd.switched)).At workPtr) :=
          array64_eq_bytesInt64 workPtr _ (by rw [hm6_len]; decide)
        rw [harr_eq] at hback
        exact ⟨_, ⟨f_ti, hrun_ti⟩, hback⟩
      obtain ⟨m_pt1, hti1, hm_pt1⟩ := run_tiers (ext₁.At workPtr) ew₁ hew1_len hew1 hdj_1
      obtain ⟨m_pt2, hti2, hm_pt2⟩ := run_tiers (ext₂.At workPtr) ew₂ hew2_len hew2 hdj_2
      obtain rfl := sep_eq_uniq3 hm_pt1 hm_pt2
      obtain ⟨f_iw1, hiw1⟩ :=
        (hiw_step m₁ (mTail'.union (ext₁.At workPtr)) hrun_is1).2 hr_is_b _ hti1
      obtain ⟨f_iw2, hiw2⟩ :=
        (hiw_step m₂ (mTail'.union (ext₂.At workPtr)) hrun_is2).2 hr_is_b _ hti2
      let ρ := placementOfBuffers inPtr workPtr cnfBytes.length wInit₁.length
      have hV := placementOfBuffers_valid hbuf hdj hw3456
      have hm2_sep := solveBytesSpec_mem hw_len.symm hfit_c hfit_w hdj
      have hwp₂ : detEnv ρ "kissat_solve_bytes" [i64, i64, i64, i64, i64] [i64]
          (inPtr, BitVec.ofNat 64 cnfBytes.length, workPtr, BitVec.ofNat 64 wInit₁.length, fuel, ())
          m₂ (fun _ m' => (bytes inPtr cnfBytes ⋆ region workPtr wInit₁.length ⋆ emp) m')
          (fun _ _ _ _ => False) :=
        detEnv_has_solve_bytes ρ _ _ _ _
          ⟨cnfBytes, wInit₁.length, emp, hV, ⟨Nat.le_refl _, Nat.le_refl _⟩,
            rfl, (Nat.add_sub_of_le hw3456).symm, rfl, rfl, rfl,
            hfit_c, hfit_w, hm2_sep, fun _ _ _ _ hm' => hm'⟩
      obtain ⟨hq2, f_sb2, hrun_sb2⟩ :=
        detOutcome_spec (kissatDetModuleOk ρ) rfl fnSolveBytes_mem hwp₂
      have heq_sb := solveBytes_eq_of_iw_eq hbuf hw3456 hfl0 hrun_sb2 hiw1 hiw2
      have hres_eq : res₁ = res₂ := heq_sb.trans hm2_res_eq.symm
      have hr_eq : res₁.1 = res₂.1 := congrArg Prod.fst hres_eq
      have hm_eq : res₁.2 = res₂.2 := congrArg Prod.snd hres_eq
      rw [sep_emp] at hq2
      have hq2_r : (region workPtr wInit₁.length ⋆ bytes inPtr cnfBytes) res₂.2 := by
        rw [hm2_res_eq, sep_comm]; exact hq2
      obtain ⟨wOut, hw_len_out, hm_out⟩ := region_sep_elim hq2_r
      change (bytes workPtr wOut ⋆ bytes inPtr cnfBytes) res₂.2 at hm_out
      have hm_out' : (bytes inPtr cnfBytes ⋆ bytes workPtr wOut) res₂.2 := by
        rw [sep_comm]; exact hm_out
      exact ⟨hr_eq, fun _ => hm_eq,
        wOut, wOut, hw_len_out, hw_len ▸ hw_len_out, hm_eq ▸ hm_out', hm_out', fun _ _ _ => rfl⟩

/-! ## 3. Initial Scalar Normalization Compatibility (`wInit` vs `canonWorkInit`) -/

private theorem fullEnv_has_skip_ws_comments :
    fullEnv.Has "kissat_skip_ws_comments" Spec.Dimacs.kissatSkipWsCommentsSpec :=
  Env.Sat.has fullEnv_sat_dimacs (List.mem_of_getElem? (i := 2) rfl) (fun _ _ _ _ _ h => h)

private theorem dimacs_fns_lt2 : 2 < Src.Dimacs.fns.length := by decide
public theorem dimacs_fns_lt5 : 5 < Src.Dimacs.fns.length := by decide
public theorem internal_fns_lt2 : 2 < Src.Internal.fns.length := by decide
public theorem internal_fns_lt5 : 5 < Src.Internal.fns.length := by decide
public theorem internal_fns_lt6 : 6 < Src.Internal.fns.length := by decide
public theorem internal_fns_lt7 : 7 < Src.Internal.fns.length := by decide
public theorem internal_fns_lt8 : 8 < Src.Internal.fns.length := by decide

private theorem fnMem_dimacs {fn : Fn} (h : fn ∈ Src.Dimacs.fns) : fn ∈ kissatModule.fns := by
  rw [kissatModule_fns]; unfold kissatFns
  repeat first | exact List.mem_append_right _ h | apply List.mem_append_left

private theorem fnMem_internal {fn : Fn} (h : fn ∈ Src.Internal.fns) : fn ∈ kissatModule.fns := by
  rw [kissatModule_fns]; unfold kissatFns
  repeat first | exact List.mem_append_right _ h | apply List.mem_append_left

private theorem fnMem_skipWsComments :
    Src.Dimacs.fns[2]'dimacs_fns_lt2 ∈ kissatModule.fns :=
  fnMem_dimacs (List.getElem_mem _)

public theorem fnMem_parseHeader :
    Src.Dimacs.fns[5]'dimacs_fns_lt5 ∈ kissatModule.fns :=
  fnMem_dimacs (List.getElem_mem _)

public theorem fnMem_fixedBytes :
    Src.Internal.fns[2]'internal_fns_lt2 ∈ kissatModule.fns :=
  fnMem_internal (List.getElem_mem _)

public theorem fnMem_calcMaxVars :
    Src.Internal.fns[5]'internal_fns_lt5 ∈ kissatModule.fns :=
  fnMem_internal (List.getElem_mem _)

public theorem fnMem_calcExtendCap :
    Src.Internal.fns[6]'internal_fns_lt6 ∈ kissatModule.fns :=
  fnMem_internal (List.getElem_mem _)

public theorem fnMem_calcScratchCap :
    Src.Internal.fns[7]'internal_fns_lt7 ∈ kissatModule.fns :=
  fnMem_internal (List.getElem_mem _)

public theorem fnMem_initArenas :
    Src.Internal.fns[8]'internal_fns_lt8 ∈ kissatModule.fns :=
  fnMem_internal (List.getElem_mem _)

private theorem ofInt_ofBytes_1 (b : UInt8) :
    BitVec.ofInt 8 (Int.ofBytes [b]) = b.toBitVec := by
  rw [Int.ofBytes_cons, show Int.ofBytes [] = 0 from rfl, Int.zero_mul, Int.zero_add,
    BitVec.ofInt_natCast]
  exact BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt b.toBitVec.isLt)

private theorem loadVal_bytes_At_i8 {p : BitVec 64} {bs : List UInt8} {i : Nat}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hfit : p.toNat + bs.length ≤ 2 ^ 64) (hi : i < bs.length)
    (hm : (bytes p bs ⋆ R) m) :
    loadVal m i8 (p + BitVec.ofNat 64 i) = some bs[i].toBitVec := by
  have hbs_le : bs.length ≤ 2 ^ 64 := Nat.le_trans (Nat.le_add_left _ _) hfit
  have h1 := Mem.At_append_sep (bs.take i) (bs.drop i) p
    (by rw [List.length_take, List.length_drop, Nat.min_eq_left (Nat.le_of_lt hi),
      Nat.add_sub_of_le (Nat.le_of_lt hi)]; exact hbs_le)
  rw [List.take_append_drop, List.length_take, Nat.min_eq_left (Nat.le_of_lt hi),
    List.drop_eq_getElem_cons hi] at h1
  have h2 := Mem.At_append_sep [bs[i]] (bs.drop (i + 1)) (p + BitVec.ofNat 64 i)
    (by
      rw [List.length_cons, List.length_nil, List.length_drop, Nat.zero_add]
      exact Nat.le_trans (Nat.add_le_add_right (Nat.le_add_left 1 i) _)
        (by rw [Nat.add_sub_of_le (Nat.succ_le_of_lt hi)]; exact hbs_le))
  change (Eq (bs.At p) ⋆ R) m at hm
  rw [h1, show (bs[i] :: bs.drop (i + 1)) = [bs[i]] ++ bs.drop (i + 1) from rfl, h2] at hm
  rw [sep_assoc, sep_comm (Eq ((bs.take i).At p)), sep_assoc, sep_assoc] at hm
  have hint : m.loadInt (p + BitVec.ofNat 64 i) 1 = some (Int.ofBytes [bs[i]]) :=
    Mem.loadInt_sep [bs[i]] (p + BitVec.ofNat 64 i) 1 _ m hm rfl (by decide)
  simp only [loadVal, Ty.bytes, Ty.size, hint, Option.bind_some, Option.some.injEq]
  exact ofInt_ofBytes_1 bs[i]

public theorem eq_At_cell64 (a v : BitVec 64) :
    Eq ((Int.toBytes 8 v.toInt).At a) = cell64 a v := by
  change _ = Eq ((Int.toBytes 8 ((v.setWidth 64).toInt)).At a)
  rw [BitVec.setWidth_eq]

public theorem dimacs_At_cells (d : KissatDimacs) (p : BitVec 64) :
    Eq (d.At p) = (cell64 p d.mv ⋆ cell64 (p + 8#64) d.nc ⋆
      cell64 (p + 16#64) d.cur ⋆ cell64 (p + 24#64) d.val) := by
  have h0 : d.toBytes = Int.toBytes 8 d.mv.toInt ++ Int.toBytes 8 d.nc.toInt ++
      Int.toBytes 8 d.cur.toInt ++ Int.toBytes 8 d.val.toInt := by
    simp only [KissatDimacs.toBytes, List.append_assoc]
  have hlen1 : (Int.toBytes 8 d.mv.toInt).length + (Int.toBytes 8 d.nc.toInt).length ≤ 2 ^ 64 := by
    rw [Int.toBytes_length, Int.toBytes_length]; decide
  have hlen2 : (Int.toBytes 8 d.mv.toInt ++ Int.toBytes 8 d.nc.toInt).length +
      (Int.toBytes 8 d.cur.toInt).length ≤ 2 ^ 64 := by
    rw [List.length_append, Int.toBytes_length, Int.toBytes_length, Int.toBytes_length]; decide
  have hlen3 : (Int.toBytes 8 d.mv.toInt ++ Int.toBytes 8 d.nc.toInt ++
      Int.toBytes 8 d.cur.toInt).length + (Int.toBytes 8 d.val.toInt).length ≤ 2 ^ 64 := by
    rw [List.length_append, List.length_append, Int.toBytes_length, Int.toBytes_length,
      Int.toBytes_length, Int.toBytes_length]; decide
  change Eq (d.toBytes.At p) = _
  rw [h0, Mem.At_append_sep _ _ p hlen3, Mem.At_append_sep _ _ p hlen2,
    Mem.At_append_sep _ _ p hlen1]
  simp only [List.length_append, Int.toBytes_length]
  rw [show p + BitVec.ofNat 64 (8 + 8) = p + 16#64 from rfl,
    show p + BitVec.ofNat 64 (8 + 8 + 8) = p + 24#64 from rfl,
    eq_At_cell64, eq_At_cell64, eq_At_cell64, eq_At_cell64]

private theorem sep_focus_cur {A B C D E : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ (((B ⋆ C) ⋆ D) ⋆ E)) m) : (D ⋆ (((A ⋆ B) ⋆ C) ⋆ E)) m := by
  rw [← sep_assoc A, ← sep_assoc A, ← sep_assoc A, sep_comm ((A ⋆ B) ⋆ C) D, sep_assoc D] at h
  exact h

public theorem dimacs_eq_mv_nc_val_of_bytes {d₁ d₂ : KissatDimacs}
    (hmv : d₁.toBytes.take 8 = d₂.toBytes.take 8)
    (hnc : (d₁.toBytes.drop 8).take 8 = (d₂.toBytes.drop 8).take 8)
    (hval : (d₁.toBytes.drop 24).take 8 = (d₂.toBytes.drop 24).take 8) :
    d₁.mv = d₂.mv ∧ d₁.nc = d₂.nc ∧ d₁.val = d₂.val := by
  have load_at : ∀ v : BitVec 64,
      loadVal ((Int.toBytes 8 v.toInt).At 0#64) i64 0#64 = some (BitVec.ofInt 64 v.toInt) :=
    fun v => loadVal_toBytes_bits (n := 64) (a := 0#64) (x := v.toInt) (by decide)
      (R := emp) (m := (Int.toBytes 8 v.toInt).At 0#64) (by rw [sep_emp]; rfl)
  have bv_eq : ∀ {x y : BitVec 64}, Int.toBytes 8 x.toInt = Int.toBytes 8 y.toInt → x = y := by
    intro x y hxy
    have l1 := load_at x; have l2 := load_at y
    rw [hxy, l2, Option.some.injEq, BitVec.ofInt_toInt, BitVec.ofInt_toInt] at l1
    exact l1.symm
  rw [KissatDimacs.slice_mv] at hmv
  rw [KissatDimacs.slice_nc] at hnc
  rw [KissatDimacs.slice_val] at hval
  exact ⟨bv_eq hmv, bv_eq hnc, bv_eq hval⟩

private theorem wp_parseHeader_dispatch
    {inPtr cnf_end hdr_addr p : BitVec 64} {f_swc : Nat} {m : Mem 64} {Q : Post [.bool]}
    (hsw : interpFn kissatModule f_swc (Src.Dimacs.fns[2]'dimacs_fns_lt2) (inPtr, cnf_end, ()) m =
      .ok (p, ()) m)
    (h : ((cnf_end.ule p) = true ∧ Q (false, ()) m) ∨
      ((cnf_end.ule p) = false ∧ ∃ b : BitVec 8, loadVal m i8 p = some b ∧
        (((b.setWidth 32 != 112#32) = true ∧ Q (false, ()) m) ∨
         ((b.setWidth 32 != 112#32) = false ∧ storeOk m i64 (hdr_addr + 16#64) ∧
          ∃ (m₁ : Mem 64),
            interpFn kissatModule f_swc (Src.Dimacs.fns[2]'dimacs_fns_lt2)
              (inPtr, cnf_end, ()) m₁ = .ok (p, ()) m₁ ∧
            loadVal m₁ i8 p = some b ∧
            storeMem m₁ i64 (hdr_addr + 16#64) (p + 1#64) =
              storeMem m i64 (hdr_addr + 16#64) (p + 1#64) ∧
            Func.wp (Env.ofModule kissatModule (runEnv kissatModule))
              Src.Dimacs.kissat_parse_header_body (inPtr, cnf_end, hdr_addr, ()) m₁ Q
              (fun _ _ _ _ => False))))) :
    Func.wp (Env.ofModule kissatModule (runEnv kissatModule))
      Src.Dimacs.kissat_parse_header_body (inPtr, cnf_end, hdr_addr, ()) m Q
      (fun _ _ _ _ => False) := by
  rcases h with ⟨hule_t, hQ⟩ | ⟨hule_f, b, hld, hrest⟩
  · dsimp only [Func.wp, Src.Dimacs.kissat_parse_header_body]
    refine ⟨fun r m' => r = (p, ()) ∧ m' = m, fun _ _ _ _ => False,
      runEnv_call_intro fnMem_skipWsComments hsw ⟨rfl, rfl⟩, ?_, fun _ _ _ _ hx => hx⟩
    rintro _ _ ⟨rfl, rfl⟩
    exact jnz_true hule_t hQ
  · rcases hrest with ⟨hne, hQ⟩ | ⟨hne, hst, m₁, hsw₁, hld₁, hmid, hwp₁⟩
    · dsimp only [Func.wp, Src.Dimacs.kissat_parse_header_body]
      refine ⟨fun r m' => r = (p, ()) ∧ m' = m, fun _ _ _ _ => False,
        runEnv_call_intro fnMem_skipWsComments hsw ⟨rfl, rfl⟩, ?_, fun _ _ _ _ hx => hx⟩
      rintro _ _ ⟨rfl, rfl⟩
      exact jnz_false hule_f ⟨b, hld, jnz_true hne hQ⟩
    · dsimp only [Func.wp, Src.Dimacs.kissat_parse_header_body] at hwp₁ ⊢
      obtain ⟨_, _, hcall1, hcont1, _⟩ := hwp₁
      obtain ⟨v1, hlv1, hwp1_v⟩ :=
        (hcont1 (p, ()) m₁ (runEnv_call_extract fnMem_skipWsComments hsw₁ hcall1)).2 hule_f
      dsimp only [Arg.val] at hlv1
      rw [hld₁, Option.some.injEq] at hlv1; subst hlv1
      refine ⟨fun r m' => r = (p, ()) ∧ m' = m, fun _ _ _ _ => False,
        runEnv_call_intro fnMem_skipWsComments hsw ⟨rfl, rfl⟩, ?_, fun _ _ _ _ hx => hx⟩
      rintro _ _ ⟨rfl, rfl⟩
      refine jnz_false hule_f ⟨b, hld, jnz_false hne ⟨hst, ?_⟩⟩
      change wp _ _ _ _ (storeMem _ i64 (hdr_addr + 16#64) (p + 1#64))
      rw [← hmid]; exact (hwp1_v.2 hne).2

private theorem parseHeader_ret_false_of_wp {inPtr cnf_end hdr_addr : BitVec 64} {m_cd : Mem 64}
    (hwp : Func.wp (Env.ofModule kissatModule (runEnv kissatModule))
      Src.Dimacs.kissat_parse_header_body (inPtr, cnf_end, hdr_addr, ()) m_cd
      (fun r m' => r = (false, ()) ∧ m' = m_cd) (fun _ _ _ _ => False)) :
    ∃ f, interpFn kissatModule f (Src.Dimacs.fns[5]'dimacs_fns_lt5)
      (inPtr, cnf_end, hdr_addr, ()) m_cd = .ok (false, ()) m_cd := by
  obtain ⟨f, _, _, hr, h1, h2⟩ :=
    interpFn_terminates_of_wp runEnv_kissat_moduleOk rfl fnMem_parseHeader hwp
  rw [h1, h2] at hr; exact ⟨f, hr⟩

public theorem parseHeader_cur_lockstep
    {inPtr hdr_addr : BitVec 64} {cnfBytes : List UInt8}
    {d₁ d₂ : KissatDimacs}
    (hbound : inPtr.toNat + cnfBytes.length < 2 ^ 64)
    (hfit_d : hdr_addr.toNat + 32 < 2 ^ 64)
    (hdj : DisjointBytes inPtr cnfBytes.length hdr_addr 32)
    (hmv : d₁.mv = d₂.mv) (hnc : d₁.nc = d₂.nc) (hval : d₁.val = d₂.val) :
    let cnf_end := inPtr + BitVec.ofNat 64 cnfBytes.length
    let m₁ := (cnfBytes.At inPtr).union (d₁.At hdr_addr)
    let m₂ := (cnfBytes.At inPtr).union (d₂.At hdr_addr)
    ∃ (ok : Bool) (m₁' m₂' : Mem 64),
      (∃ f₁, interpFn kissatModule f₁ (Src.Dimacs.fns[5]'dimacs_fns_lt5)
        (inPtr, cnf_end, hdr_addr, ()) m₁ = .ok (ok, ()) m₁') ∧
      (∃ f₂, interpFn kissatModule f₂ (Src.Dimacs.fns[5]'dimacs_fns_lt5)
        (inPtr, cnf_end, hdr_addr, ()) m₂ = .ok (ok, ()) m₂') ∧
      ((ok = false ∧ m₁' = m₁ ∧ m₂' = m₂) ∨
        (m₁' = m₂' ∧ ∃ d' : KissatDimacs, (bytes inPtr cnfBytes ⋆ Eq (d'.At hdr_addr)) m₁' ∧
          (ok = true → ∃ mv nc : Nat, mv < dimacsBound ∧ nc < dimacsBound ∧
            d'.mv = BitVec.ofNat 64 mv ∧ d'.nc = BitVec.ofNat 64 nc))) := by
  intro cnf_end m₁ m₂
  have hd_len1 : d₁.toBytes.length = 32 := KissatDimacs.toBytes_length d₁
  have hd_len2 : d₂.toBytes.length = 32 := KissatDimacs.toBytes_length d₂
  have hdj1 : (cnfBytes.At inPtr).inter (d₁.At hdr_addr) = ∅ :=
    bytes_At_inter_empty hbound (by rw [hd_len1]; exact hfit_d) (hd_len1 ▸ hdj)
  have hdj2 : (cnfBytes.At inPtr).inter (d₂.At hdr_addr) = ∅ :=
    bytes_At_inter_empty hbound (by rw [hd_len2]; exact hfit_d) (hd_len2 ▸ hdj)
  have hm1_sep : (bytes inPtr cnfBytes ⋆ Eq (d₁.At hdr_addr)) m₁ :=
    sep_iff.mpr ⟨_, _, rfl, hdj1, rfl, rfl⟩
  have hm2_sep : (bytes inPtr cnfBytes ⋆ Eq (d₂.At hdr_addr)) m₂ :=
    sep_iff.mpr ⟨_, _, rfl, hdj2, rfl, rfl⟩
  have hwp_swc : fullEnv "kissat_skip_ws_comments" [i64, i64] [i64]
      (inPtr, cnf_end, ()) (cnfBytes.At inPtr)
      (fun r m' => ∃ j1 ≤ cnfBytes.length, r = (inPtr + BitVec.ofNat 64 j1, ()) ∧
        cnfBytes.drop j1 = skipWsComments cnfBytes ∧ m' = cnfBytes.At inPtr)
      (fun _ _ _ _ => False) :=
    fullEnv_has_skip_ws_comments _ _ _ _
      ⟨inPtr, cnfBytes, 0, emp, (BitVec.add_zero inPtr).symm, rfl, hbound, Nat.zero_le _,
        by rw [sep_emp]; rfl, fun j1 _ hj1 hdrop => ⟨j1, hj1, rfl, hdrop, rfl⟩⟩
  obtain ⟨⟨j1, hj1_le, hp_eq, _, hm_swc⟩, f_swc, hrun_swc⟩ :=
    detOutcome_spec full_moduleOk rfl fnMem_skipWsComments hwp_swc
  have hrun_swc' : interpFn kissatModule f_swc (Src.Dimacs.fns[2]'dimacs_fns_lt2)
      (inPtr, cnf_end, ()) (cnfBytes.At inPtr) =
      .ok (inPtr + BitVec.ofNat 64 j1, ()) (cnfBytes.At inPtr) := by
    rwa [hp_eq, hm_swc] at hrun_swc
  obtain ⟨_, hrun_swc1⟩ := interpFlat_frame hdj1 hrun_swc'
  obtain ⟨_, hrun_swc2⟩ := interpFlat_frame hdj2 hrun_swc'
  change interpFn kissatModule f_swc (Src.Dimacs.fns[2]'dimacs_fns_lt2) (inPtr, cnf_end, ()) m₁ =
    .ok (inPtr + BitVec.ofNat 64 j1, ()) m₁ at hrun_swc1
  change interpFn kissatModule f_swc (Src.Dimacs.fns[2]'dimacs_fns_lt2) (inPtr, cnf_end, ()) m₂ =
    .ok (inPtr + BitVec.ofNat 64 j1, ()) m₂ at hrun_swc2
  let p := inPtr + BitVec.ofNat 64 j1
  have hclen_lt : cnfBytes.length < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.le_add_left _ _) hbound
  have hce_nat : cnf_end.toNat = inPtr.toNat + cnfBytes.length := by
    dsimp only [cnf_end]
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hclen_lt, Nat.mod_eq_of_lt hbound]
  have hp_nat : p.toNat = inPtr.toNat + j1 := by
    dsimp only [p]
    rw [BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hj1_le hclen_lt),
      Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.add_le_add_left hj1_le _) hbound)]
  by_cases hj1_end : j1 = cnfBytes.length
  · have hule_t : (cnf_end.ule p) = true := by
      dsimp only [BitVec.ule]; rw [decide_eq_true_eq, hce_nat, hp_nat, hj1_end]; exact Nat.le_refl _
    exact ⟨false, m₁, m₂,
      parseHeader_ret_false_of_wp (wp_parseHeader_dispatch hrun_swc1 (.inl ⟨hule_t, rfl, rfl⟩)),
      parseHeader_ret_false_of_wp (wp_parseHeader_dispatch hrun_swc2 (.inl ⟨hule_t, rfl, rfl⟩)),
      .inl ⟨rfl, rfl, rfl⟩⟩
  · have hj1_lt : j1 < cnfBytes.length := Nat.lt_of_le_of_ne hj1_le hj1_end
    have hule_f : (cnf_end.ule p) = false := by
      dsimp only [BitVec.ule]
      rw [decide_eq_false_iff_not, hce_nat, hp_nat]
      exact Nat.not_le.mpr (Nat.add_lt_add_left hj1_lt _)
    have hld1 : loadVal m₁ i8 p = some cnfBytes[j1].toBitVec :=
      loadVal_bytes_At_i8 (Nat.le_of_lt hbound) hj1_lt hm1_sep
    have hld2 : loadVal m₂ i8 p = some cnfBytes[j1].toBitVec :=
      loadVal_bytes_At_i8 (Nat.le_of_lt hbound) hj1_lt hm2_sep
    by_cases hc112 : cnfBytes[j1] = 112
    · have hwp_ph : fullEnv "kissat_parse_header" [i64, i64, i64] [.bool]
          (inPtr, cnf_end, hdr_addr, ()) m₁
          (fun r m' => ∃ d' : KissatDimacs,
            (bytes inPtr cnfBytes ⋆ Eq (d'.At hdr_addr)) m' ∧
            (r.1 = true → ∃ mv nc : Nat, mv < dimacsBound ∧ nc < dimacsBound ∧
              d'.mv = BitVec.ofNat 64 mv ∧ d'.nc = BitVec.ofNat 64 nc))
          (fun _ _ _ _ => False) :=
        fullEnv_has_parse_header _ _ _ _
          ⟨d₁, cnfBytes, emp, rfl, hbound, by rw [sep_emp]; exact hm1_sep,
            by cases parseHeader cnfBytes with
            | none => exact fun d' m' hm' =>
                ⟨d', by rw [sep_emp] at hm'; exact hm', fun h => by cases h⟩
            | some v => exact fun _ m' hmv hnc _ _ hm' =>
                ⟨_, by rw [sep_emp] at hm'; exact hm', fun _ => ⟨v.1, v.2.1, hmv, hnc, rfl, rfl⟩⟩⟩
      obtain ⟨⟨d_out, hsep_out, hok_out⟩, f_ph, hrun_ph1⟩ :=
        detOutcome_spec full_moduleOk rfl fnMem_parseHeader hwp_ph
      let r_ph := (detOutcome kissatModule (Src.Dimacs.fns[5]'dimacs_fns_lt5)
        (inPtr, cnf_end, hdr_addr, ()) m₁).1
      let m_ph := (detOutcome kissatModule (Src.Dimacs.fns[5]'dimacs_fns_lt5)
        (inPtr, cnf_end, hdr_addr, ()) m₁).2
      have hwp1 := runEnv_wp_of_det fnMem_parseHeader hrun_ph1
      have hne112 : ((cnfBytes[j1].toBitVec.setWidth 32 != 112#32)) = false := by
        rw [hc112]; decide
      have hm1_cells : (cell64 (hdr_addr + 16#64) d₁.cur ⋆
          (bytes inPtr cnfBytes ⋆ cell64 hdr_addr d₁.mv ⋆
            cell64 (hdr_addr + 8#64) d₁.nc ⋆ cell64 (hdr_addr + 24#64) d₁.val)) m₁ :=
        sep_focus_cur (dimacs_At_cells d₁ hdr_addr ▸ hm1_sep)
      have hm2_cells : (cell64 (hdr_addr + 16#64) d₂.cur ⋆
          (bytes inPtr cnfBytes ⋆ cell64 hdr_addr d₁.mv ⋆
            cell64 (hdr_addr + 8#64) d₁.nc ⋆ cell64 (hdr_addr + 24#64) d₁.val)) m₂ :=
        sep_focus_cur (by rwa [dimacs_At_cells, ← hmv, ← hnc, ← hval] at hm2_sep)
      have hst1 := store_cell64 (p + 1#64) hm1_cells
      have hst2 := store_cell64 (p + 1#64) hm2_cells
      have uEq : ∀ {x m₁ m₂ : Mem 64}, Eq x m₁ → Eq x m₂ → m₁ = m₂ :=
        fun h1 h2 => h1.symm.trans h2
      have hm_mid_eq : storeMem m₁ i64 (hdr_addr + 16#64) (p + 1#64) =
          storeMem m₂ i64 (hdr_addr + 16#64) (p + 1#64) :=
        sep_eq_uniq uEq (sep_eq_uniq (sep_eq_uniq (sep_eq_uniq uEq uEq) uEq) uEq) hst1.2 hst2.2
      change Func.wp (Env.ofModule kissatModule (runEnv kissatModule))
          Src.Dimacs.kissat_parse_header_body (inPtr, cnf_end, hdr_addr, ()) m₁
          (fun r' m'' => r' = r_ph ∧ m'' = m_ph) (fun _ _ _ _ => False) at hwp1
      have hwp2 := wp_parseHeader_dispatch hrun_swc2
        (.inr ⟨hule_f, cnfBytes[j1].toBitVec, hld2,
          .inr ⟨hne112, hst2.1, m₁, hrun_swc1, hld1, hm_mid_eq, hwp1⟩⟩)
      obtain ⟨f2, _, _, hrun_ph2, h1, h2⟩ :=
        interpFn_terminates_of_wp runEnv_kissat_moduleOk rfl fnMem_parseHeader hwp2
      rw [h1, h2] at hrun_ph2
      exact ⟨r_ph.1, m_ph, m_ph, ⟨f_ph, hrun_ph1⟩, ⟨f2, hrun_ph2⟩,
        .inr ⟨rfl, d_out, hsep_out, hok_out⟩⟩
    · have hne112 : ((cnfBytes[j1].toBitVec.setWidth 32 != 112#32)) = true := by
        simp only [bne_iff_ne, ne_eq]
        intro heq
        have hb : cnfBytes[j1].toBitVec = 112#8 := by
          simpa using congrArg (BitVec.truncate 8) heq
        exact hc112 (UInt8.eq_of_toBitVec_eq hb)
      exact ⟨false, m₁, m₂,
        parseHeader_ret_false_of_wp (wp_parseHeader_dispatch hrun_swc1
          (.inr ⟨hule_f, cnfBytes[j1].toBitVec, hld1, .inl ⟨hne112, rfl, rfl⟩⟩)),
        parseHeader_ret_false_of_wp (wp_parseHeader_dispatch hrun_swc2
          (.inr ⟨hule_f, cnfBytes[j1].toBitVec, hld2, .inl ⟨hne112, rfl, rfl⟩⟩)),
        .inl ⟨rfl, rfl, rfl⟩⟩

end LeanQbe.T.Examples.Kissat.DetReloc
