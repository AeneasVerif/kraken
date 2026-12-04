/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Cec.NvTier2.Shard10
public import LeanQbe.T.InlinePlanLemmas
import LeanQbe.T.FlatLemmas

/-!
# Sharded Kernel-Verified `xor6` Tier-2 Kissat NV Witness (`Cec.NvTier2.FullNvTier2`)

Composes the 20 checkpointed `NvKit.Shard` shards (`105,500` IR steps total, `d = 6` `560,160` B
slab, delta `WSlab.patchWords` checkpoints, `<= 3.6 GiB` peak RSS) with the zero-hypothesis
110-function `cecTier2UTbl_compiles` certificate to establish a closed, arch-free, `<= std3`
Tier-2 Kissat non-vacuity witness for `cec_check_bytes` on `xor6` (`0` `Kissat.Proof.*` and
`0` `Cec.Proofs.*` imports):

- **`cecTier2_run`**: `USlabRun cecRawMod "cec_check_bytes" ...` returning `20` (`CEC_ACCEPT`).
- **Tier-1 timeout → Tier-2 Kissat fallback proofs**:
  - `cecTier2_kitten_timeout_run`: `USlabRun` of `cec_cone_refute_kitten` at `tick_lim = 1`
    returning `false` (`[0]`).
  - `cecTier2_kissat_solve_run` / `cecTier2_kissat_refute_run`: `USlabRun` of `kissat_solve_bytes`
    returning `20` and `cec_cone_refute_kissat` returning `true` (`[1]`).
  - `cecTier2_without_kissat_fails`: removing `cec_cone_refute_kissat` from `cecTier2UTbl` causes
    `interpUMemo` on `cec_cone_refute` to fail (`= none`).
- **Concrete post-state observables on `Mem 64` (`cecTier2_evidence_of_rel`)**:
  `CecCtx.kitten_ok = 1`, `kitten_max_v = 704`, `out_ok = 1`, `cex_found = 0`, `subst[8] = 11`,
  and the exact `159`-byte 20-clause Tseitin DIMACS tail at `dimacs_buf + 10` written exclusively
  by `cec_cone_refute_kissat` → `cec_write_cone_dimacs`.
- **`cecTier2_check_bytes_nv`**: `USlabRun.wp_pin` pinning every `Func.wp` postcondition under
  any `ModuleOk Γ cecRawMod`.
- **`cecTier2_uSlabRunEnv_witness`, `cecTier2_uSlabRunEnv_wp`, &
  `cecPlanMod_moduleOk_uSlabRunEnv`**:
  zero-recomp `ModuleOk` lift onto plan-inlined `cecPlanModOf plan` (`Linked.cecMod`) for
  dual-arch x86-64 / AArch64 `Linked.cecCert.host` machine lifts!
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Cec.NvTier2

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.NvKit
open LeanQbe.T.Examples.Kissat.Src.Full
open LeanQbe.T.Examples.Kissat.NvCdcl
open LeanQbe.T.Examples.Bitblast.Src.Split
open LeanQbe.T.Examples.Cec.Ref
open LeanQbe.T.Examples.Cec.Src
open LeanQbe.T.Examples.Cec.Src.Module
open LeanQbe.T.Examples.Cec.Spec

public section

/-- Typed `cec_check_bytes` entry arguments for `xor6` (`560,000` B workspace, `tick_lim = 1`). -/
@[expose] def cecTier2Args : Tup Val [i64, i64, i64, i64, i64, i64] :=
  (cecTier2ProbPtr, cecTier2ProbLen, cecTier2HintsPtr, cecTier2HintsLen,
    cecTier2WorkPtr, cecTier2WorkCap, ())

/-- Untyped `Nat` arguments matching `cecTier2Args` (`TupValRep`). -/
@[expose] def cecTier2UArgs : List Nat :=
  [cecTier2ProbPtr.toNat, cecTier2ProbLen.toNat, cecTier2HintsPtr.toNat,
    cecTier2HintsLen.toNat, cecTier2WorkPtr.toNat, cecTier2WorkCap.toNat]

/-- Final post-state `WSlab` of `cec_check_bytes` on `xor6` (`3`-word delta from `shard19Out`). -/
@[expose] def cecTier2OutSlab : WSlab :=
  shard19Out.patchWords [(26, 4252), (49, 1), (77, 11)]

private theorem shard20_eval :
    interpUMemo 4 cecTier2UTbl [shard19Memo] 953 [] (pushListRev cecTier2UArgs []) uf_522
      cecTier2InitSlab = some ([20], cecTier2OutSlab) := by
  t_kernel_rfl

/-- Top-level checkpointed `USlabRun` certificate for `cec_check_bytes` on `xor6` (`rc = 20`,
`105,500` IR steps across 20 checkpointed shards, Tier-1 Kitten timeout → Tier-2 Kissat UNSAT). -/
theorem cecTier2_run :
    USlabRun cecRawMod "cec_check_bytes" [i64, i64, i64, i64, i64, i64] [i64]
      cecTier2UArgs cecTier2InitSlab [20] cecTier2OutSlab := by
  refine USlabRun.of_interpUMemo cecTier2UTbl_compiles (cache := [shard19Memo]) (fnId := 522)
    ?_ (by t_kernel_rfl) rfl shard20_eval
  intro e he f as bs hsig
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  subst he
  rw [show cecSigs[shard19Memo.fnId]? = some ("cec_cone_refute", [i64, i32, i32, i32, i64],
    [.bool]) by t_kernel_rfl] at hsig
  cases hsig; exact shard19_run

/-- Tier-1 Kitten timeout sub-call witness: `cec_cone_refute_kitten` executes on `xor6` at
`tick_lim = 1` and returns `false` (`[0]`). -/
theorem cecTier2_kitten_timeout_run :
    USlabRun cecRawMod "cec_cone_refute_kitten" [i64, i32, i32, i32, i32, i64] [.bool]
      shard1Args shard1In [0] shard1Out :=
  shard1_run

/-- Tier-2 Kissat solver sub-call witness: `kissat_solve_bytes` refutes the 8-var / 20-clause
Tseitin cone DIMACS and returns `20` (`UNSAT`). -/
theorem cecTier2_kissat_solve_run :
    USlabRun cecRawMod "kissat_solve_bytes" [i64, i64, i64, i64, i64] [i64]
      shard17Args shard17In [20] shard17Out :=
  shard17_run

/-- Tier-2 Kissat wrapper sub-call witness: `cec_cone_refute_kissat` writes the 169-byte cone
DIMACS, invokes `kissat_solve_bytes`, restores Kitten, and returns `true` (`[1]`). -/
theorem cecTier2_kissat_refute_run :
    USlabRun cecRawMod "cec_cone_refute_kissat" [i64, i32, i32, i32, i32] [.bool]
      shard18Args shard18In [1] shard18Out :=
  shard18_run

/-- Erase one function entry from a depth-`d` 8-way `UTbl` (for negative fallback checks). -/
@[expose] def utblErase : Nat → UTbl → Nat → UTbl
  | _, .empty, _ => .empty
  | 0, _, _ => .empty
  | d + 1, .node c0 c1 c2 c3 c4 c5 c6 c7, idx =>
    let shift := 8 ^ d
    let branch := idx / shift
    let rem := idx % shift
    match branch with
    | 0 => .node (utblErase d c0 rem) c1 c2 c3 c4 c5 c6 c7
    | 1 => .node c0 (utblErase d c1 rem) c2 c3 c4 c5 c6 c7
    | 2 => .node c0 c1 (utblErase d c2 rem) c3 c4 c5 c6 c7
    | 3 => .node c0 c1 c2 (utblErase d c3 rem) c4 c5 c6 c7
    | 4 => .node c0 c1 c2 c3 (utblErase d c4 rem) c5 c6 c7
    | 5 => .node c0 c1 c2 c3 c4 (utblErase d c5 rem) c6 c7
    | 6 => .node c0 c1 c2 c3 c4 c5 (utblErase d c6 rem) c7
    | _ => .node c0 c1 c2 c3 c4 c5 c6 (utblErase d c7 rem)
  | _ + 1, .leaf _, _ => .empty

/-- Negative witness: after `cec_cone_refute_kitten` times out (`shard1Memo`), removing
`cec_cone_refute_kissat` (fn `502`) from `cecTier2UTbl` causes `cec_cone_refute` to fail
(`= none`), confirming Tier-2 Kissat fallback is required. -/
theorem cecTier2_without_kissat_fails :
    interpUMemo 4 (utblErase 4 cecTier2UTbl 502) [shard1Memo] 944 []
      (pushListRev shard19Args []) uf_503 shard19In = none := by
  t_kernel_rfl

private theorem cecTier2_out_base : cecTier2OutSlab.base = cecTier2ProbPtr.toNat := by t_kernel_rfl
private theorem cecTier2_out_len : cecTier2OutSlab.len = 560160 := by t_kernel_rfl

private theorem cecTier2_out_pref_bytes :
    cecTier2OutSlab.loadBytes cecTier2ProbPtr 160 = some (cecTier2PrefixBs ++ cecTier2PadBs) := by
  t_kernel_rfl

private theorem cecTier2_load_kOk :
    cecTier2OutSlab.load 4 (cecTier2WorkPtr + 224#64).toNat = some 1 := by
  t_kernel_rfl

private theorem cecTier2_load_kMaxV :
    cecTier2OutSlab.load 4 (cecTier2WorkPtr + 228#64).toNat = some 704 := by
  t_kernel_rfl

private theorem cecTier2_load_outOk :
    cecTier2OutSlab.load 4 (cecTier2WorkPtr + 232#64).toNat = some 1 := by
  t_kernel_rfl

private theorem cecTier2_load_cexFound :
    cecTier2OutSlab.load 4 (cecTier2WorkPtr + 236#64).toNat = some 0 := by
  t_kernel_rfl

private theorem cecTier2_load_subst8 :
    cecTier2OutSlab.load 4 cecTier2Subst8Ptr.toNat = some 11 := by
  t_kernel_rfl

private theorem cecTier2_load_dimacsTail :
    cecTier2OutSlab.loadBytes cecTier2DimacsTailPtr 159 = some cecTier2DimacsTailBytes := by
  t_kernel_rfl

/-- Extract all concrete Tier-2 Kissat post-state observables (`cecTier2Evidence`) from any
`Mem 64` matching `cecTier2OutSlab`. -/
theorem cecTier2_evidence_of_rel {m' : Mem 64} (hm' : cecTier2OutSlab.Rel m') :
    cecTier2Evidence m' :=
  ⟨WSlab.loadVal_of_load hm' rfl cecTier2_load_kOk,
   WSlab.loadVal_of_load hm' rfl cecTier2_load_kMaxV,
   WSlab.loadVal_of_load hm' rfl cecTier2_load_outOk,
   WSlab.loadVal_of_load hm' rfl cecTier2_load_cexFound,
   WSlab.loadVal_of_load hm' rfl cecTier2_load_subst8,
   WSlab.loadBytes_eq hm' cecTier2_load_dimacsTail⟩

/-- Combined post-state predicate on `Mem 64`: preserved three-buffer + alignment-pad footprint
together with `cecTier2Evidence m'`. -/
@[expose] def cecTier2PostMem (m' : Mem 64) : Prop :=
  (bytesMem cecTier2ProbPtr cecTier2ProbBs ⋆ bytesMem cecTier2HintsPtr cecTier2HintsBs ⋆
    bytesMem cecTier2PadPtr cecTier2PadBs ⋆ region cecTier2WorkPtr 560000 ⋆ emp) m' ∧
  cecTier2Evidence m'

theorem cecTier2_postMem_of_rel {m' : Mem 64} (hm' : cecTier2OutSlab.Rel m') :
    cecTier2PostMem m' :=
  ⟨cecTier2_mem_sep_of_wslab hm' cecTier2_out_base cecTier2_out_len cecTier2_out_pref_bytes,
   cecTier2_evidence_of_rel hm'⟩

private theorem cecTier2Args_rep : TupValRep cecTier2Args cecTier2UArgs :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem cecTier2Rets_rep : TupValRep (ts := [i64]) (cecAccept64, ()) [20] :=
  ⟨rfl, rfl⟩

/-- Core IR `Func.wp` pin for `cec_check_bytes` on `xor6`: any valid `Func.wp` postcondition under
`Env.ofModule cecRawMod Γ` MUST hold at `(20#64, m')` with `cecTier2Evidence m'`. -/
theorem cecTier2_check_bytes_nv {Γ : Env} (hM : ModuleOk Γ cecRawMod) :
    ∀ (Q : Post [i64]),
      Func.wp (Env.ofModule cecRawMod Γ) Src.Driver.cec_check_bytes_body
        cecTier2Args cecTier2Mem Q (fun _ _ _ _ => False) →
      ∃ m' : Mem 64, Q (cecAccept64, ()) m' ∧ cecTier2Evidence m' := by
  intro Q hwp
  have hnd : (cecRawMod.fns.map Fn.name).Nodup := (List.nodup_append.mp hM.nodup).1
  obtain ⟨vrets, m', hvr, hm', hQ⟩ :=
    USlabRun.wp_pin hM hnd cecTier2CheckBytesFn_mem_cecRaw cecTier2_run cecTier2Args_rep
      cecTier2InitSlab_rel hwp
  have hreq : vrets = (cecAccept64, ()) := TupValRep.inj hvr cecTier2Rets_rep
  subst hreq
  exact ⟨m', hQ, cecTier2_evidence_of_rel hm'⟩

/-- `uSlabRunEnv` witness for `cec_check_bytes` on `xor6` ready for dual-arch x64/Arm64
`Linked.cecCert.host` machine lifts. -/
theorem cecTier2_uSlabRunEnv_witness :
    uSlabRunEnv cecRawMod "cec_check_bytes" [i64, i64, i64, i64, i64, i64] [i64]
      cecTier2Args cecTier2Mem
      (fun rets m' => rets = (cecAccept64, ()) ∧ cecTier2PostMem m')
      (fun _ _ _ _ => False) :=
  uSlabRunEnv_of_run_q cecTier2Args_rep cecTier2Rets_rep cecTier2InitSlab_rel cecTier2_run _
    (fun _ hm' => ⟨rfl, cecTier2_postMem_of_rel hm'⟩)
    (fun _ _ _ _ => False)

/-- Direct `uSlabRunEnv_wp_of_mem` completeness instantiation for `cecRawMod`. -/
theorem cecTier2_uSlabRunEnv_wp {Γ : Env} (hnd : (cecRawMod.fns.map Fn.name).Nodup)
    (hΓ : ∀ f as bs xs m P E,
      uSlabRunEnv cecRawMod f as bs xs m P E → Γ f as bs xs m P E) :
    ∀ fn ∈ cecRawMod.fns, ∀ xs m Q X,
      uSlabRunEnv cecRawMod fn.name fn.as fn.rs xs m Q X → Func.wp Γ fn.body xs m Q X :=
  uSlabRunEnv_wp_of_mem hnd hΓ

/-! ## Zero-Recompilation Plan-Inlined `ModuleOk` Lift -/

/-- Plan-inlined closed CEC module `((kissatModule.inlinePlan plan).link bbCoreModule).link
cecCoreModule` (defeq to `Cec.KissatLink.cecPlanLinkedMod` / `Linked.cecMod` at `fullPlan`). -/
@[expose] def cecPlanModOf (plan : InlPlan) : Module :=
  ((kissatModule.inlinePlan plan).link bbCoreModule).link cecCoreModule

/-- Linked `uSlabRunEnv` environment matching `cecPlanModOf plan`. -/
@[expose] noncomputable def cecTier2PlanEnv (plan : InlPlan) : Env :=
  Env.linkUnion ((kissatModule.inlinePlan plan).link bbCoreModule)
    (Env.linkUnion (kissatModule.inlinePlan plan) (uSlabRunEnv cecRawMod)
      bbCoreModule (uSlabRunEnv cecRawMod))
    cecCoreModule (uSlabRunEnv cecRawMod)

private theorem mem_fn_sig_of_getElem? {fs : List Fn} {i : Nat} {fn : Fn}
    (h : fs[i]? = some fn) : fn.sig ∈ fs.map Fn.sig :=
  List.mem_map.mpr ⟨fn, List.mem_of_getElem? h, rfl⟩

private theorem sig_bb_at {xs : List Fn} {i : Nat} {fn : Fn}
    (hsub : ∀ f ∈ xs, f ∈ bbCoreFns) (h : xs[i]? = some fn) :
    fn.sig ∈ bbCoreModule.fns.map Fn.sig :=
  List.mem_map.mpr ⟨fn, hsub fn (List.mem_of_getElem? h), rfl⟩

private theorem sig_k_at {xs : List Fn} {i : Nat} {fn : Fn}
    (hsub : ∀ f ∈ xs, f ∈ kissatModule.fns) (h : xs[i]? = some fn) :
    fn.sig ∈ kissatModule.fns.map Fn.sig :=
  List.mem_map.mpr ⟨fn, hsub fn (List.mem_of_getElem? h), rfl⟩

private theorem mem_kb_sigs_of_bb (plan : InlPlan) {s : SigEntry}
    (h : s ∈ bbCoreModule.fns.map Fn.sig) :
    s ∈ ((kissatModule.inlinePlan plan).link bbCoreModule).sigs :=
  List.mem_append_left _ (by
    rw [Module.link, List.map_append]
    exact List.mem_append_right _ h)

private theorem mem_kb_sigs_of_k (plan : InlPlan) {s : SigEntry}
    (h : s ∈ kissatModule.fns.map Fn.sig) :
    s ∈ ((kissatModule.inlinePlan plan).link bbCoreModule).sigs := by
  have hs : (kissatModule.inlinePlan plan).fns.map Fn.sig = kissatModule.fns.map Fn.sig := by
    have h0 := Module.inlinePlan_sigs kissatModule plan
    have he1 : (kissatModule.inlinePlan plan).externs = [] := rfl
    have he2 : kissatModule.externs = [] := rfl
    simpa [Module.sigs, he1, he2] using h0
  exact List.mem_append_left _ (by
    rw [Module.link, List.map_append, hs]
    exact List.mem_append_left _ h)

private theorem mem_kinl_sigs (plan : InlPlan) {s : SigEntry}
    (h : s ∈ kissatModule.fns.map Fn.sig) :
    s ∈ (kissatModule.inlinePlan plan).sigs := by
  rw [Module.inlinePlan_sigs]
  exact List.mem_append_left _ h

private theorem sig_bb_hash_pair :
    ("bv_hash_pair", [i32, i32], [i32]) ∈ bbCoreModule.fns.map Fn.sig :=
  sig_bb_at mem_bbCore_of_Aig
    (rfl : Bitblast.Src.Aig.fns[0]? =
      some ⟨"bv_hash_pair", [i32, i32], [i32], Bitblast.Src.Aig.bv_hash_pair_body⟩)

private theorem sig_bb_dec_len :
    ("bv_dec_len", [i32], [i64]) ∈ bbCoreModule.fns.map Fn.sig :=
  sig_bb_at mem_bbCore_of_Tseitin
    (rfl : Bitblast.Src.Tseitin.fns[1]? =
      some ⟨"bv_dec_len", [i32], [i64], Bitblast.Src.Tseitin.bv_dec_len_body⟩)

private theorem sig_bb_lit_bytes :
    ("bv_lit_bytes", [i32], [i64]) ∈ bbCoreModule.fns.map Fn.sig :=
  sig_bb_at mem_bbCore_of_Tseitin
    (rfl : Bitblast.Src.Tseitin.fns[2]? =
      some ⟨"bv_lit_bytes", [i32], [i64], Bitblast.Src.Tseitin.bv_lit_bytes_body⟩)

private theorem sig_bb_write_lit :
    ("bv_write_lit", [i64, i32], [i64]) ∈ bbCoreModule.fns.map Fn.sig :=
  sig_bb_at mem_bbCore_of_Tseitin
    (rfl : Bitblast.Src.Tseitin.fns[4]? =
      some ⟨"bv_write_lit", [i64, i32], [i64], Bitblast.Src.Tseitin.bv_write_lit_body⟩)

private theorem sig_bb_write_dimacs_hdr :
    ("bv_write_dimacs_hdr", [i64, i32, i32], [i64]) ∈ bbCoreModule.fns.map Fn.sig :=
  sig_bb_at mem_bbCore_of_Tseitin
    (rfl : Bitblast.Src.Tseitin.fns[5]? =
      some ⟨"bv_write_dimacs_hdr", [i64, i32, i32], [i64],
        Bitblast.Src.Tseitin.bv_write_dimacs_hdr_body⟩)

private theorem sig_bb_write_clause_end :
    ("bv_write_clause_end", [i64], [i64]) ∈ bbCoreModule.fns.map Fn.sig :=
  sig_bb_at mem_bbCore_of_Tseitin
    (rfl : Bitblast.Src.Tseitin.fns[6]? =
      some ⟨"bv_write_clause_end", [i64], [i64], Bitblast.Src.Tseitin.bv_write_clause_end_body⟩)

private theorem sig_k_init_ws :
    ("kissat_init_workspace", [i64, i64, i64, i64, i64], [i64]) ∈ kissatModule.fns.map Fn.sig :=
  sig_k_at mem_of_Internal
    (rfl : Kissat.Src.Internal.fns[11]? =
      some ⟨"kissat_init_workspace", [i64, i64, i64, i64, i64], [i64],
        Kissat.Src.Internal.kissat_init_workspace_body⟩)

private theorem sig_k_kitten_max_vars :
    ("kitten_max_vars", [i64], [i64]) ∈ kissatModule.fns.map Fn.sig :=
  sig_k_at mem_of_Kitten
    (rfl : Kissat.Src.Kitten.fns[0]? =
      some ⟨"kitten_max_vars", [i64], [i64], Kissat.Src.Kitten.kitten_max_vars_body⟩)

private theorem sig_k_kitten_init :
    ("kitten_init", [i64, i32], []) ∈ kissatModule.fns.map Fn.sig :=
  sig_k_at mem_of_Kitten
    (rfl : Kissat.Src.Kitten.fns[2]? =
      some ⟨"kitten_init", [i64, i32], [], Kissat.Src.Kitten.kitten_init_body⟩)

private theorem sig_k_kitten_add_clause :
    ("kitten_add_clause", [i64, i64, i32], [.bool]) ∈ kissatModule.fns.map Fn.sig :=
  sig_k_at mem_of_Kitten
    (rfl : Kissat.Src.Kitten.fns[5]? =
      some ⟨"kitten_add_clause", [i64, i64, i32], [.bool],
        Kissat.Src.Kitten.kitten_add_clause_body⟩)

private theorem sig_k_kitten_solve :
    ("kitten_solve", [i64, i64], [i64]) ∈ kissatModule.fns.map Fn.sig :=
  sig_k_at mem_of_Kitten
    (rfl : Kissat.Src.Kitten.fns[11]? =
      some ⟨"kitten_solve", [i64, i64], [i64], Kissat.Src.Kitten.kitten_solve_body⟩)

private theorem sig_k_solve_bytes :
    ("kissat_solve_bytes", [i64, i64, i64, i64, i64], [i64]) ∈ kissatModule.fns.map Fn.sig :=
  sig_k_at mem_of_Search
    (rfl : Kissat.Src.Search.fns[4]? =
      some ⟨"kissat_solve_bytes", [i64, i64, i64, i64, i64], [i64],
        Kissat.Src.Search.kissat_solve_bytes_body⟩)

/-- Zero-recompilation `ModuleOk` lift: for ANY `plan : InlPlan` and ANY `ModuleOk Γ₀ cecRawMod`,
the plan-inlined module `cecPlanModOf plan` satisfies `ModuleOk (cecTier2PlanEnv plan)` with
zero `Kissat.Proof.*` / `Cec.Proofs.*` imports (`<= std3`). -/
theorem cecPlanMod_moduleOk_uSlabRunEnv {Γ₀ : Env} (hM : ModuleOk Γ₀ cecRawMod) (plan : InlPlan) :
    ModuleOk (cecTier2PlanEnv plan) (cecPlanModOf plan) := by
  have hndRaw : (cecRawMod.fns.map Fn.name).Nodup := (List.nodup_append.mp hM.nodup).1
  have hwpRaw := uSlabRunEnv_wp_of_mem hndRaw (fun _ _ _ _ _ _ _ h => h)
  have hndK : kissatModule.namesNodup := by
    have h1 : ((kissatModule.fns ++ bbCoreFns).map Fn.name).Nodup := by
      have h' := hndRaw
      change (((kissatModule.fns ++ bbCoreFns) ++ cecCoreFns).map Fn.name).Nodup at h'
      rw [List.map_append] at h'
      exact (List.nodup_append.mp h').1
    rw [List.map_append] at h1
    change (kissatModule.fns.map Fn.name ++ [].map Extern.name).Nodup
    rw [List.map_nil, List.append_nil]
    exact (List.nodup_append.mp h1).1
  have hOkK : ModuleOk (uSlabRunEnv cecRawMod) kissatModule := by
    refine ⟨hndK, fun pre fn post hsp => ?_⟩
    have hsp' : cecRawMod.fns = pre ++ fn :: (post ++ bbCoreFns ++ cecCoreFns) := by
      change (kissatModule.fns ++ bbCoreFns) ++ cecCoreFns = _
      rw [hsp]
      simp only [List.append_assoc, List.cons_append]
    have h0 := hM.fnsOk pre fn (post ++ bbCoreFns ++ cecCoreFns) hsp'
    exact ⟨h0.1, h0.2.1, fun xs m Q X hu =>
      hwpRaw fn (hsp' ▸ List.mem_append_right _ List.mem_cons_self) xs m Q X hu⟩
  have hOkKInl : ModuleOk (uSlabRunEnv cecRawMod) (kissatModule.inlinePlan plan) :=
    Module.inlinePlan_ok plan hOkK
  have hOkB : ModuleOk (uSlabRunEnv cecRawMod) bbCoreModule :=
    Module.moduleOk_of_checkAcyclic bbCoreModule_checkAcyclic bbCoreModule_wf
      (fun fn hfn xs m Q X hu =>
        hwpRaw fn (List.mem_append_left _ (List.mem_append_right _ hfn)) xs m Q X hu)
  have hDisjBK : ∀ s ∈ bbCoreModule.fns.map Fn.name,
      s ∉ (kissatModule.inlinePlan plan).names := by
    intro s hs hmem
    rw [Module.inlinePlan_names] at hmem
    change s ∈ kissatModule.fns.map Fn.name ++ [].map Extern.name at hmem
    rw [List.map_nil, List.append_nil] at hmem
    exact bbCore_names_disj_kissat s hs hmem
  have hOkKB := ModuleOk.link hOkKInl hOkB rfl rfl hDisjBK
    (fun _ h => nomatch h) (fun _ h => nomatch h)
  have hOkC : ModuleOk (uSlabRunEnv cecRawMod) cecCoreModule :=
    Module.moduleOk_of_checkAcyclic cecCoreModule_checkAcyclic cecCoreModule_wf
      (fun fn hfn xs m Q X hu => hwpRaw fn (List.mem_append_right _ hfn) xs m Q X hu)
  have hDisjC : ∀ s ∈ cecCoreModule.fns.map Fn.name,
      s ∉ ((kissatModule.inlinePlan plan).link bbCoreModule).names := by
    intro s hs hmem
    have he1 : (kissatModule.inlinePlan plan).externs = [] := rfl
    have he2 : kissatModule.externs = [] := rfl
    have hkn : (kissatModule.inlinePlan plan).fns.map Fn.name = kissatModule.fns.map Fn.name := by
      have h := Module.inlinePlan_names kissatModule plan
      simpa [Module.names, he1, he2] using h
    simp only [Module.link, Module.names, he1, List.map_nil, List.append_nil,
      List.map_append, hkn, List.mem_append] at hmem
    rcases hmem with hK | hB
    · exact cecCore_names_disj_kissat s hs hK
    · exact cecCore_names_disj_bbCore s hs hB
  refine ModuleOk.link hOkKB hOkC rfl rfl hDisjC ?_ ?_
  · intro s hs
    simp only [cecCoreModule, cecCoreExterns, List.map_cons, List.map_nil, Extern.sig,
      List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact mem_kb_sigs_of_bb plan sig_bb_hash_pair
    · exact mem_kb_sigs_of_bb plan sig_bb_dec_len
    · exact mem_kb_sigs_of_bb plan sig_bb_lit_bytes
    · exact mem_kb_sigs_of_bb plan sig_bb_write_lit
    · exact mem_kb_sigs_of_bb plan sig_bb_write_dimacs_hdr
    · exact mem_kb_sigs_of_bb plan sig_bb_write_clause_end
    · exact mem_kb_sigs_of_k plan sig_k_init_ws
    · exact mem_kb_sigs_of_k plan sig_k_kitten_max_vars
    · exact mem_kb_sigs_of_k plan sig_k_kitten_init
    · exact mem_kb_sigs_of_k plan sig_k_kitten_add_clause
    · exact mem_kb_sigs_of_k plan sig_k_kitten_solve
    · exact mem_kb_sigs_of_k plan sig_k_solve_bytes
  · intro e he xs m Q X h
    simp only [cecCoreModule, cecCoreExterns, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Env.linkUnion_inr sig_bb_hash_pair h
    · exact Env.linkUnion_inr sig_bb_dec_len h
    · exact Env.linkUnion_inr sig_bb_lit_bytes h
    · exact Env.linkUnion_inr sig_bb_write_lit h
    · exact Env.linkUnion_inr sig_bb_write_dimacs_hdr h
    · exact Env.linkUnion_inr sig_bb_write_clause_end h
    · exact Env.linkUnion_inl (mem_kinl_sigs plan sig_k_init_ws) h
    · exact Env.linkUnion_inl (mem_kinl_sigs plan sig_k_kitten_max_vars) h
    · exact Env.linkUnion_inl (mem_kinl_sigs plan sig_k_kitten_init) h
    · exact Env.linkUnion_inl (mem_kinl_sigs plan sig_k_kitten_add_clause) h
    · exact Env.linkUnion_inl (mem_kinl_sigs plan sig_k_kitten_solve) h
    · exact Env.linkUnion_inl (mem_kinl_sigs plan sig_k_solve_bytes) h

/-- `cecTier2PlanEnv plan` is exit-free (`XPost`-independent). -/
theorem cecTier2PlanEnv_noExit (plan : InlPlan) :
    ∀ f as bs xs m Q X X',
      cecTier2PlanEnv plan f as bs xs m Q X → cecTier2PlanEnv plan f as bs xs m Q X' :=
  Env.linkUnion_noExit
    (fun f as bs xs m Q X X' _ =>
      Env.linkUnion_noExit
        (fun _ _ _ _ _ _ _ _ _ hu => uSlabRunEnv_noExit hu)
        (fun _ _ _ _ _ _ _ _ _ hu => uSlabRunEnv_noExit hu)
        f as bs xs m Q X X')
    (fun _ _ _ _ _ _ _ _ _ hu => uSlabRunEnv_noExit hu)

/-- Lift `cecTier2_uSlabRunEnv_witness` into `cecTier2PlanEnv plan` for `cec_check_bytes`. -/
theorem cecTier2PlanEnv_witness (plan : InlPlan) :
    cecTier2PlanEnv plan "cec_check_bytes" [i64, i64, i64, i64, i64, i64] [i64]
      cecTier2Args cecTier2Mem
      (fun rets m' => rets = (cecAccept64, ()) ∧ cecTier2PostMem m')
      (fun _ _ _ _ => False) :=
  Env.linkUnion_inr
    (List.mem_map.mpr ⟨cecTier2CheckBytesFn, cecTier2CheckBytesFn_mem_cecCore, rfl⟩)
    cecTier2_uSlabRunEnv_witness

end

end LeanQbe.T.Examples.Cec.NvTier2
