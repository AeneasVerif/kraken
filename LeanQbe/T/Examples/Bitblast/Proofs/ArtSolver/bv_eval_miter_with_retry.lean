/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Bitblast.Spec.ArtSolver.bv_eval_miter_with_retry
public import LeanQbe.T.Examples.Bitblast.Spec.Driver.bv_init_workspace
public import LeanQbe.T.Examples.Bitblast.Spec.Driver.bv_eval_program
public import LeanQbe.T.Examples.Bitblast.Src.ArtSolver
import LeanQbe.T.Examples.Bitblast.Proofs.ArtSolver.Basic
import LeanQbe.T.Examples.Bitblast.Proofs.Lib.Arena
import LeanQbe.T.Logic.C0StepRules
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Logic.ProofKit
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.HeadCore
import LeanQbe.T.Logic.FrameCalc.Std.C0

/-!
# WP Soundness Proof for `bv_eval_miter_with_retry` (`Proofs.ArtSolver.bv_eval_miter_with_retry`)

Proves `Γ`-parametric `Func.wp` soundness for `bv_eval_miter_with_retry` against
`bvEvalMiterWithRetrySpec` (`set_option framecalc.check true`, `0` `public section`).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Bitblast.Proofs.ArtSolver

open Std Std.ExtHashMap
open Std.Tactic.BVDecide
open LeanQbe.T
open LeanQbe.T.C0Step
open LeanQbe.T.ProofKit
open LeanQbe.T.ProofUtil
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Bitblast.Ref
open LeanQbe.T.Examples.Bitblast.Ref.BVProg
open LeanQbe.T.Examples.Bitblast.Spec
open LeanQbe.T.Examples.Bitblast.Spec.Driver
open LeanQbe.T.Examples.Bitblast.Spec.ArtSolver
open LeanQbe.T.Examples.Bitblast.Src.ArtSolver
open LeanQbe.T.Examples.Bitblast.Proofs.Lib

private theorem byte_toBytes_one (b : UInt8) :
    Int.toBytes 1 (BitVec.setWidth (8 * i8.bytes) (toBits i8 (BitVec.ofNat 8 b.toNat))).toInt =
      [b] := by
  have hb : b.toNat < 256 := UInt8.toNat_lt b
  have h8 : 8 * i8.bytes = 8 := rfl
  rw [h8, toBits, BitVec.setWidth_eq]
  have heq : (BitVec.ofNat 8 b.toNat).toInt.take 8 = (b.toNat : Int) := by
    simp only [Int.take, BitVec.toInt_eq_msb_cond]
    have hmod : (BitVec.ofNat 8 b.toNat).toNat = b.toNat := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hb]
    have h256 : ((2 ^ 8 : Nat) : Int) = 2 ^ 8 := rfl
    have hpow : (2 : Int) ^ 8 = 256 := rfl
    cases (BitVec.ofNat 8 b.toNat).msb
    · simp only [Bool.false_eq_true, ↓reduceIte, hmod, hpow]
      exact Int.emod_eq_of_lt (Int.natCast_nonneg _) (by omega)
    · simp only [↓reduceIte, hmod, h256, hpow]
      rw [Int.sub_emod_right]
      exact Int.emod_eq_of_lt (Int.natCast_nonneg _) (by omega)
  rw [← Int.toBytes_emod, show 8 * 1 = 8 from rfl, heq]
  simp only [Int.toBytes]
  congr 1
  apply UInt8.eq_of_toBitVec_eq
  apply BitVec.eq_of_toNat_eq
  have hmod2 : (b.toNat : Int).take 8 = (b.toNat : Int) := by
    simp only [Int.take, show (2 : Int) ^ 8 = 256 from rfl]
    exact Int.emod_eq_of_lt (Int.natCast_nonneg _) (by omega)
  rw [hmod2, Int.toNat_natCast]
  change (BitVec.ofNat 8 b.toNat).toNat = b.toNat
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hb]

private theorem retry_wp_group {Γ : Env} {rs : List Ty} {sig : List (List Ty)}
    {Q : Post rs} {X : XPost} (bodies : Tup Cont sig → Blocks Val Cont rs sig)
    (k : Tup Cont sig → Expr Val Cont rs) (m : Mem 64) :
    wp Γ Q X (.group bodies k) m =
      ∀ Js, Closed Γ Q X (bodies Js) Js → wp Γ Q X (k Js) m := rfl

private theorem retry_closed_cons {Γ : Env} {rs : List Ty} {ts : List Ty} {sig : List (List Ty)}
    {Q : Post rs} {X : XPost} (b : Tup Val ts → Expr Val Cont rs)
    (bs : Blocks Val Cont rs sig) (Js : Tup Cont (ts :: sig)) :
    Closed Γ Q X (.cons b bs) Js =
      ((∀ xs m, wp Γ Q X (b xs) m → Js.1 xs m) ∧ Closed Γ Q X bs Js.2) := rfl

private theorem retry_wp_jump {Γ : Env} {rs ts : List Ty} {Q : Post rs} {X : XPost}
    (j : Cont ts) (args : Tup (Arg Val) ts) (m : Mem 64) :
    wp Γ Q X (.jump j args) m = j (vals args) m := rfl

private theorem bytes_to_array8 (a : BitVec 64) (bs : List UInt8) (hlen : bs.length ≤ 2 ^ 64) :
    bytes a bs = array (t := i8) a (bs.map fun b => BitVec.ofNat 8 b.toNat) := by
  induction bs generalizing a with
  | nil =>
    rw [List.map_nil, array_nil]
    change Eq (List.At [] a) = Std.ExtHashMap.emp
    rw [← eq_empty_eq_emp, list_At_nil_eq_empty]
  | cons b bs ih =>
    have hlen1 : ([b] : List UInt8).length + bs.length ≤ 2 ^ 64 := by
      simp only [List.length_singleton]; simp only [List.length_cons] at hlen; omega
    have hb_sep := Mem.At_append_sep [b] bs a hlen1
    have hcell : Eq ([b].At a) = cell (t := i8) a (BitVec.ofNat 8 b.toNat) := by
      change Eq ([b].At a) = Eq ((Int.toBytes 1 _).At a)
      rw [byte_toBytes_one]
    have hcons : ([b] ++ bs) = b :: bs := rfl
    rw [List.map_cons, array_cons]
    have ha1 : a + BitVec.ofNat 64 i8.bytes = a + BitVec.ofNat 64 1 := rfl
    have hih := ih (a + BitVec.ofNat 64 1) (by simp only [List.length_cons] at hlen; omega)
    change Eq ((b :: bs).At a) = _
    rw [← hcons, hb_sep, show ([b] : List UInt8).length = 1 from rfl, hcell, ← ha1]
    exact congrArg (sep (cell (t := i8) a (BitVec.ofNat 8 b.toNat))) hih

private theorem region_to_array8 {a : BitVec 64} {n : Nat} {m : Mem 64}
    (hn : n ≤ 2 ^ 64) (hm : region a n m) :
    ∃ xs : List (BitVec 8), xs.length = n ∧ array (t := i8) a xs m := by
  obtain ⟨bs, hbs_len, hbs_mem⟩ := region_to_bytes hm
  refine ⟨bs.map fun b => BitVec.ofNat 8 b.toNat, by simp [hbs_len], ?_⟩
  rwa [← bytes_to_array8 a bs (hbs_len ▸ hn)]

private def evalRetryZeroInv (workBase : BitVec 64) (Rzero : Mem 64 → Prop) :
    BitVec 64 → Mem 64 → Prop :=
  fun zi ml =>
    zi.toNat ≤ 128 ∧
    ∃ zs : List (BitVec 8), zs.length = 128 ∧ (array (t := i8) workBase zs ⋆ Rzero) ml

private def evalRetryOuterInv (progPtr workBase maxBbAvail : BitVec 64)
    (progBytes : List UInt8) (R : Mem 64 → Prop) : BitVec 64 → Mem 64 → Prop :=
  fun bb ml =>
    bb.toNat ≤ maxBbAvail.toNat ∧
    (128 ≤ maxBbAvail.toNat → 128 ≤ bb.toNat) ∧
    (bytes progPtr progBytes ⋆ region workBase maxBbAvail.toNat ⋆ R) ml

private theorem retry_collapse_blast_clean {cfg : BVWorkspaceCfg} {hdr : BVHdrState}
    {workBase maxBbAvail : BitVec 64} {progPtr : BitVec 64} {progBytes : List UInt8}
    {ab so : List (BitVec 32)} {aw : List (BitVec 64)} {ht lp : List (BitVec 32)}
    {R : Mem 64 → Prop} {bb : BitVec 64} {m : Mem 64}
    (hok : BVWorkspaceOk cfg hdr ab so aw ht lp)
    (hwb : cfg.work_base = workBase) (hav : cfg.avail = bb.toNat)
    (hbb_le : bb.toNat ≤ maxBbAvail.toNat) (hmax_64 : maxBbAvail.toNat ≤ 2 ^ 64)
    (hm : (bytes progPtr progBytes ⋆ bvBlastMem cfg hdr ab so aw ht lp ⋆
      region (workBase + bb) (maxBbAvail.toNat - bb.toNat) ⋆ R) m) :
    (bytes progPtr progBytes ⋆ region workBase maxBbAvail.toNat ⋆ R) m := by
  have hbv : workBase + bb = workBase + BitVec.ofNat 64 bb.toNat := by simp [BitVec.ofNat_toNat]
  have hm0 : (bvBlastMem cfg hdr ab so aw ht lp ⋆
      (bytes progPtr progBytes ⋆
        region (workBase + BitVec.ofNat 64 bb.toNat) (maxBbAvail.toNat - bb.toNat) ⋆ R)) m := by
    rw [← hbv]; exact sep_ac hm
  have h1 : (region workBase bb.toNat ⋆
      (bytes progPtr progBytes ⋆
        region (workBase + BitVec.ofNat 64 bb.toNat) (maxBbAvail.toNat - bb.toNat) ⋆ R)) m :=
    sep_mono (fun _ hx => hwb ▸ hav ▸ bvBlastMem_to_region hok hx) hm0
  have h2 : ((region workBase bb.toNat ⋆
      region (workBase + BitVec.ofNat 64 bb.toNat) (maxBbAvail.toNat - bb.toNat)) ⋆
      (bytes progPtr progBytes ⋆ R)) m := sep_ac h1
  have h3 : (region workBase maxBbAvail.toNat ⋆ (bytes progPtr progBytes ⋆ R)) m :=
    sep_mono (fun _ hx => region_join_at hbb_le hmax_64 hx) h2
  exact sep_ac h3

private theorem retry_split_bb {progPtr workBase maxBbAvail bb : BitVec 64}
    {progBytes : List UInt8} {R : Mem 64 → Prop} {m : Mem 64}
    (hbb_le : bb.toNat ≤ maxBbAvail.toNat) (hmax_64 : maxBbAvail.toNat ≤ 2 ^ 64)
    (hm : (bytes progPtr progBytes ⋆ region workBase maxBbAvail.toNat ⋆ R) m) :
    (bytes progPtr progBytes ⋆ region workBase bb.toNat ⋆
      (region (workBase + bb) (maxBbAvail.toNat - bb.toNat) ⋆ R)) m := by
  have hbv : workBase + bb = workBase + BitVec.ofNat 64 bb.toNat := by simp [BitVec.ofNat_toNat]
  have h0 : (region workBase maxBbAvail.toNat ⋆ (bytes progPtr progBytes ⋆ R)) m := sep_ac hm
  have h1 : ((region workBase bb.toNat ⋆
      region (workBase + BitVec.ofNat 64 bb.toNat) (maxBbAvail.toNat - bb.toNat)) ⋆
      (bytes progPtr progBytes ⋆ R)) m :=
    sep_mono (fun _ hx => region_split_at hbb_le hmax_64 hx) h0
  rw [← hbv] at h1
  exact sep_ac h1

private theorem retry_join_bb {progPtr workBase maxBbAvail bb : BitVec 64}
    {progBytes : List UInt8} {R : Mem 64 → Prop} {m : Mem 64}
    (hbb_le : bb.toNat ≤ maxBbAvail.toNat) (hmax_64 : maxBbAvail.toNat ≤ 2 ^ 64)
    (hm : (bytes progPtr progBytes ⋆ region workBase bb.toNat ⋆
      (region (workBase + bb) (maxBbAvail.toNat - bb.toNat) ⋆ R)) m) :
    (bytes progPtr progBytes ⋆ region workBase maxBbAvail.toNat ⋆ R) m := by
  have hbv : workBase + bb = workBase + BitVec.ofNat 64 bb.toNat := by simp [BitVec.ofNat_toNat]
  have h0 : ((region workBase bb.toNat ⋆
      region (workBase + BitVec.ofNat 64 bb.toNat) (maxBbAvail.toNat - bb.toNat)) ⋆
      (bytes progPtr progBytes ⋆ R)) m := by
    rw [← hbv]; exact sep_ac hm
  have h1 : (region workBase maxBbAvail.toNat ⋆ (bytes progPtr progBytes ⋆ R)) m :=
    sep_mono (fun _ hx => region_join_at hbb_le hmax_64 hx) h0
  exact sep_ac h1

/-- FrameCalc WP soundness proof for `bv_eval_miter_with_retry` against
`bvEvalMiterWithRetrySpec`. -/
public theorem bv_eval_miter_with_retry_wp (Γ : Env)
    (hInit : Γ.Has "bv_init_workspace" bvInitWorkspaceSpec)
    (hEval : Γ.Has "bv_eval_program" bvEvalProgramSpec) :
    bvEvalMiterWithRetrySpec.Le (Func.wp Γ bv_eval_miter_with_retry_body) := by
  rintro ⟨progPtr, workBase, maxBbAvail, ⟨⟩⟩ m Q X
    ⟨progBytes, vars, cwords, nodes, prog, R, hp, hprog_fit, hwb_fit, hm, hQ⟩
  have hmax_64 : maxBbAvail.toNat ≤ 2 ^ 64 := by omega
  c0_hstraight
  refine wp_join_state1 (t := i64) (α := BitVec 64) id
    (fun bb ml =>
      bb.toNat ≤ maxBbAvail.toNat ∧
      (128 ≤ maxBbAvail.toNat → 128 ≤ bb.toNat) ∧
      ml = m) ?_ ?_
  · intro J bb0 ml ⟨hbb0_le, hbb0_ge, hml⟩
    subst ml
    c0_hstraight
    refine wp_while_state (α := BitVec 64)
      (fun bb => (bb, ()))
      (fun bb => maxBbAvail.toNat - bb.toNat)
      (evalRetryOuterInv progPtr workBase maxBbAvail progBytes R) ?_ ?_
    · intro Jw hJw
      exact hJw bb0 m ⟨hbb0_le, hbb0_ge, hm⟩
    · intro Jw bb ml ⟨hbb_le, hbb_ge, hml⟩ ih
      c0_hstraight
      c0_hsplit
      · have hbb_128 : 128 ≤ bb.toNat := by
          simpa [BitVec.ule, BitVec.toNat_ofNat] using hc
        have hav_128 : 128 ≤ maxBbAvail.toNat := Nat.le_trans hbb_128 hbb_le
        clear hc
        let Rzero := bytes progPtr progBytes ⋆
          region (workBase + 128#64) (maxBbAvail.toNat - 128) ⋆ R
        have hm_128 : (region workBase 128 ⋆ Rzero) ml := by
          have h0 : (region workBase maxBbAvail.toNat ⋆
              (bytes progPtr progBytes ⋆ R)) ml := sep_ac hml
          have h1 : ((region workBase 128 ⋆
              region (workBase + BitVec.ofNat 64 128) (maxBbAvail.toNat - 128)) ⋆
              (bytes progPtr progBytes ⋆ R)) ml :=
            sep_mono (fun _ hx => region_split_at hav_128 hmax_64 hx) h0
          simpa [Rzero, show BitVec.ofNat 64 128 = 128#64 from rfl] using sep_ac h1
        have h128_le_64 : 128 ≤ 2 ^ 64 := by decide
        obtain ⟨zs0, hzs0_len, hzs0_mem⟩ : ∃ zs0 : List (BitVec 8), zs0.length = 128 ∧
            (array (t := i8) workBase zs0 ⋆ Rzero) ml := by
          obtain ⟨m1, m2, hu, hd, hm1, hm2⟩ := sep_iff.mp hm_128
          obtain ⟨zs0, hzl, hza⟩ := region_to_array8 h128_le_64 hm1
          exact ⟨zs0, hzl, sep_iff.mpr ⟨m1, m2, hu, hd, hza, hm2⟩⟩
        c0_hstraight
        refine wp_while_state (α := BitVec 64)
          (fun zi => (zi, ()))
          (fun zi => 128 - zi.toNat)
          (evalRetryZeroInv workBase Rzero) ?_ ?_
        · intro Jz hJz
          exact hJz 0#64 ml ⟨Nat.zero_le _, zs0, hzs0_len, hzs0_mem⟩
        · intro Jz zi mz ⟨hzi_le, zs, hzs_len, hmz⟩ ihz
          c0_hstraight
          c0_hsplit
          · have hzi_lt : zi.toNat < 128 := by
              simpa [BitVec.ult, BitVec.toNat_ofNat] using hc
            clear hc
            c0_hstraight
            refine FC.Head.head_wp_store rfl rfl
              (c0_store_array8 (0#8 : BitVec 8) hmz (by omega)) fun mz' hmz' => ?_
            c0_hstraight
            have hzi1 : (zi + 1#64).toNat = zi.toNat + 1 := by
              rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
                Nat.mod_eq_of_lt (by omega)]
            refine ihz (zi + 1#64) mz' (by rw [hzi1]; omega)
              ⟨by rw [hzi1]; omega, zs.set zi.toNat 0#8, by simp [hzs_len], hmz'⟩
          · clear hc
            have hreg_z : (region workBase 128 ⋆ Rzero) mz :=
              sep_mono (fun _ hx => by
                have hb1 : (i8 : Ty).bytes = 1 := rfl
                have hlen_i8 : (i8 : Ty).bytes * zs.length = 128 := by rw [hb1, hzs_len]
                have h := array_to_region (t := i8) (by omega) hx
                rwa [hlen_i8] at h) hmz
            have hreg128 : ((region workBase 128 ⋆
                region (workBase + BitVec.ofNat 64 128) (maxBbAvail.toNat - 128)) ⋆
                (bytes progPtr progBytes ⋆ R)) mz := by
              have hbv : workBase + 128#64 = workBase + BitVec.ofNat 64 128 := rfl
              dsimp only [Rzero] at hreg_z
              rw [hbv] at hreg_z
              exact sep_ac hreg_z
            have hm_restored :
                (bytes progPtr progBytes ⋆ region workBase maxBbAvail.toNat ⋆ R) mz :=
              sep_ac (sep_mono (fun _ hx => region_join_at hav_128 hmax_64 hx) hreg128)
            have hm_split := retry_split_bb hbb_le hmax_64 hm_restored
            c0_hstraight
            refine wp_join0 (fun mj =>
                (bytes progPtr progBytes ⋆ region workBase maxBbAvail.toNat ⋆ R) mj) ?_ ?_
            · intro Js mj hmj
              c0_hstraight
              c0_hsplit
              · c0_hstraight
                exact (hQ 0#64 mj).1 rfl hmj
              · have hbb_lt_max : bb.toNat < maxBbAvail.toNat := by
                  have hnot := hc
                  simpa [BitVec.ule] using hnot
                clear hc
                rw [retry_wp_group]
                intro Jb hJb
                rw [retry_closed_cons] at hJb
                c0_hstraight
                c0_hsplit
                · c0_hstraight
                  refine hJb.1 (maxBbAvail, ()) mj ?_
                  rw [retry_wp_jump]; dsimp only [vals, Arg.val]
                  exact ih maxBbAvail mj (by omega) ⟨le_refl _, fun _ => hav_128, hmj⟩
                · have hshr_nat : (maxBbAvail >>> (1 : BitVec 64)).toNat =
                      maxBbAvail.toNat / 2 := by
                    change (maxBbAvail >>> (1 : BitVec 64).toNat).toNat = maxBbAvail.toNat / 2
                    rw [show (1 : BitVec 64).toNat = 1 from rfl, BitVec.toNat_ushiftRight,
                      Nat.shiftRight_eq_div_pow, Nat.pow_one]
                  have hle_half : bb.toNat ≤ maxBbAvail.toNat / 2 := by
                    simpa [BitVec.ult, hshr_nat] using hc
                  have h2bb_lt : 2 * bb.toNat ≤ maxBbAvail.toNat := by omega
                  have h2bb_64 : 2 * bb.toNat < 2 ^ 64 := by
                    have := maxBbAvail.isLt; omega
                  have hshl_nat : (bb <<< (1 : BitVec 64)).toNat = 2 * bb.toNat := by
                    change (bb <<< ((1 : BitVec 64).toNat)).toNat = 2 * bb.toNat
                    rw [show (1 : BitVec 64).toNat = 1 from rfl, BitVec.toNat_shiftLeft,
                      Nat.shiftLeft_eq, Nat.pow_one, Nat.mod_eq_of_lt (by omega)]
                    omega
                  c0_hstraight
                  refine hJb.1 (bb <<< (1 : BitVec 64), ()) mj ?_
                  rw [retry_wp_jump]; dsimp only [vals, Arg.val]
                  exact ih (bb <<< (1 : BitVec 64)) mj (by rw [hshl_nat]; omega)
                    ⟨by rw [hshl_nat]; omega, fun _ => by rw [hshl_nat]; omega, hmj⟩
            · intro Js hJs
              c0_hcall hInit
              refine ⟨progBytes, vars, cwords, nodes, prog,
                region (workBase + bb) (maxBbAvail.toNat - bb.toNat) ⋆ R,
                rfl, hp, hprog_fit, by omega, hm_split, ?_, ?_⟩
              · intro _ cfg hdr ab so aw ht lp m1 hcfg_wb hcfg_av hoom1 hinv1 hm1
                c0_hsplit
                · clear hc
                  c0_hcall hEval
                  refine ⟨cfg, progPtr, progBytes, vars, cwords, nodes, prog, hdr,
                    ⟨countAtoms progBytes cfg.n_vars - 1, #[]⟩, ab, so, aw, ht, lp,
                    region (workBase + bb) (maxBbAvail.toNat - bb.toNat) ⋆ R,
                    hcfg_wb.symm, hoom1, hinv1, hm1,
                    fun ret hdr' g' so' aw' ht' lp' m2 hok' _ _ _ hret_t _ hm2 => ?_⟩
                  c0_hsplit
                  · have hret : ret = true := hc
                    obtain ⟨hoom', hinv'⟩ := hret_t hret
                    c0_hstraight
                    refine (hQ bb m2).2
                      (by intro h0; rw [h0, BitVec.toNat_zero] at hbb_128; omega)
                      hbb_128 hbb_le cfg hdr' g' ab so' aw' ht' lp' hcfg_wb hcfg_av hoom' hinv' ?_
                    exact sep_ac hm2
                  · clear hc
                    c0_hstraight
                    exact hJs m2 (retry_collapse_blast_clean hok' hcfg_wb hcfg_av hbb_le hmax_64
                      (sep_ac hm2))
                · exfalso; cases hc
              · intro _
                refine ⟨?_, ?_⟩
                · intro cfg hdr ab so aw ht lp m1 hcfg_wb hcfg_av hoom1 hinv1 hm1
                  c0_hsplit
                  · clear hc
                    c0_hcall hEval
                    refine ⟨cfg, progPtr, progBytes, vars, cwords, nodes, prog, hdr,
                      ⟨countAtoms progBytes cfg.n_vars - 1, #[]⟩, ab, so, aw, ht, lp,
                      region (workBase + bb) (maxBbAvail.toNat - bb.toNat) ⋆ R,
                      hcfg_wb.symm, hoom1, hinv1, hm1,
                      fun ret hdr' g' so' aw' ht' lp' m2 hok' _ _ _ hret_t _ hm2 => ?_⟩
                    c0_hsplit
                    · have hret : ret = true := hc
                      obtain ⟨hoom', hinv'⟩ := hret_t hret
                      c0_hstraight
                      refine (hQ bb m2).2
                        (by intro h0; rw [h0, BitVec.toNat_zero] at hbb_128; omega)
                        hbb_128 hbb_le cfg hdr' g' ab so' aw' ht' lp' hcfg_wb hcfg_av hoom' hinv' ?_
                      exact sep_ac hm2
                    · clear hc
                      c0_hstraight
                      exact hJs m2 (retry_collapse_blast_clean hok' hcfg_wb hcfg_av hbb_le hmax_64
                        (sep_ac hm2))
                  · exfalso; cases hc
                · c0_hsplit
                  · exfalso; cases hc
                  · clear hc
                    c0_hstraight
                    exact hJs mz (retry_join_bb hbb_le hmax_64 hm_split)
      · c0_hstraight
        exact (hQ 0#64 ml).1 rfl hml
  · intro J hJ
    c0_hstraight
    c0_hsplit
    · c0_hstraight
      have hgt : 8388608 < maxBbAvail.toNat := by
        simpa [BitVec.ult, BitVec.toNat_ofNat] using hc
      have h8m : (8388608#64 : BitVec 64).toNat = 8388608 := rfl
      exact hJ 8388608#64 m ⟨by omega, fun _ => by rw [h8m]; decide, rfl⟩
    · c0_hstraight
      exact hJ maxBbAvail m ⟨le_refl _, fun h => h, rfl⟩

end LeanQbe.T.Examples.Bitblast.Proofs.ArtSolver
