/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Bitblast.Spec.ArtSolver.bv_solve_bytes_arisca_native
public import LeanQbe.T.Examples.Bitblast.Spec.ArtSolver.bv_solve_bytes_arisca
public import LeanQbe.T.Examples.Bitblast.Src.ArtSolver
import LeanQbe.T.Examples.Bitblast.Proofs.ArtSolver.Basic
import LeanQbe.T.Examples.Bitblast.Proofs.Lib.Arena
import LeanQbe.T.Wasm.BulkSafety
import LeanQbe.T.Logic.C0StepRules
import LeanQbe.T.Logic.C0HeadStep
import LeanQbe.T.Logic.ProofKit
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0

/-!
# WP Soundness Proof for `bv_solve_bytes_arisca_native`
(`Proofs.ArtSolver.bv_solve_bytes_arisca_native`)

Proves `Γ`-parametric `Func.wp` soundness for `bv_solve_bytes_arisca_native` against
`bvSolveBytesAriscaNativeSpec` (`set_option framecalc.check true`, `0` `public section`).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Bitblast.Proofs.ArtSolver

open Std Std.ExtHashMap
open Std.Tactic.BVDecide
open LeanQbe.T LeanQbe.T.Wasm
open LeanQbe.T.C0Step LeanQbe.T.C0HeadStep
open LeanQbe.T.ProofKit LeanQbe.T.ProofUtil
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Bitblast.Src.ArtSolver
open LeanQbe.T.Examples.Bitblast.Ref
open LeanQbe.T.Examples.Bitblast.Spec.ArtSolver
open LeanQbe.T.Examples.Bitblast.Proofs.Lib

/-! ## 1. Pure Arithmetic & Frame Helpers -/

private theorem bv_native_ml0_le (wmemCap : BitVec 64) :
    ((wmemCap >>> 1#64) &&& 0xFFFFFFFFFFFF0000#64).toNat ≤ wmemCap.toNat := by
  have hshr : (wmemCap >>> 1#64).toNat = wmemCap.toNat / 2 := by
    simp [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.pow_one]
  have hand : ((wmemCap >>> 1#64) &&& 0xFFFFFFFFFFFF0000#64).toNat ≤
      (wmemCap >>> 1#64).toNat := by
    rw [BitVec.toNat_and]
    exact Nat.and_le_left
  omega

private theorem bv_native_pad_lt (workPtr : BitVec 64) :
    let pad := (8#64 - (workPtr &&& 7#64)) &&& 7#64
    pad.toNat < 8 := by
  dsimp only
  rw [BitVec.toNat_and, show (7#64 : BitVec 64).toNat = 7 from rfl]
  exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide)

private theorem bv_add_8_8 (b : BitVec 64) : b + 8#64 + 8#64 = b + 16#64 := by
  rw [BitVec.add_assoc]; rfl

private theorem bv_add_16_8 (b : BitVec 64) : b + 16#64 + 8#64 = b + 24#64 := by
  rw [BitVec.add_assoc]; rfl

private theorem bv_native_split_work {P R : Mem 64 → Prop} {workPtr : BitVec 64}
    {workCapNat padNat : Nat} {m : Mem 64}
    (hpad : padNat + 32 ≤ workCapNat) (hcap_64 : workCapNat ≤ 2 ^ 64)
    (hm : (P ⋆ region workPtr workCapNat ⋆ R) m) :
    ∃ x0 x1 x2 x3 : BitVec 64,
      let workBase := workPtr + BitVec.ofNat 64 padNat
      let avail := workCapNat - padNat
      (P ⋆ (cell64 workBase x0 ⋆ cell64 (workBase + 8#64) x1 ⋆
        cell64 (workBase + 16#64) x2 ⋆ cell64 (workBase + 24#64) x3) ⋆
        region (workBase + 32#64) (avail - 32) ⋆ region workPtr padNat ⋆ R) m := by
  let workBase := workPtr + BitVec.ofNat 64 padNat
  have h1 : (region workPtr workCapNat ⋆ (P ⋆ R)) m := sep_ac hm
  have h2 := sep_mono (fun _ hx => region_split_at (n := workCapNat) (k := padNat)
    (by omega) hcap_64 hx) h1
  have h3 : (region workBase (workCapNat - padNat) ⋆
      (region workPtr padNat ⋆ P ⋆ R)) m := sep_ac h2
  have h4 := sep_mono (fun _ hx => region_split_at (n := workCapNat - padNat) (k := 32)
    (by omega) (by omega) hx) h3
  have h5 : (region workBase 32 ⋆
      (region (workBase + 32#64) (workCapNat - padNat - 32) ⋆
        region workPtr padNat ⋆ P ⋆ R)) m := by
    have heq32 : (BitVec.ofNat 64 32 : BitVec 64) = 32#64 := rfl
    rw [← heq32]
    exact sep_ac h4
  obtain ⟨m1, m2, hu, hd, hm1, hm2⟩ := sep_iff.mp h5
  obtain ⟨xs, hlen, harr⟩ := region_to_array64 4 (by decide) hm1
  rcases xs with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, _ | ⟨x3, _ | ⟨_, _⟩⟩⟩⟩⟩
  · simp at hlen
  · simp at hlen
  · simp at hlen
  · simp at hlen
  · rw [array64_cons, array64_cons, array64_cons, array64_cons, array64_nil, sep_emp] at harr
    have h8eq : (8 : BitVec 64) = 8#64 := rfl
    have hh : (cell64 workBase x0 ⋆ cell64 (workBase + 8#64) x1 ⋆
        cell64 (workBase + 16#64) x2 ⋆ cell64 (workBase + 24#64) x3) m1 := by
      have ha' : (cell64 workBase x0 ⋆
          (cell64 (workBase + 8#64) x1 ⋆
            (cell64 (workBase + 8#64 + 8#64) x2 ⋆
              cell64 (workBase + 8#64 + 8#64 + 8#64) x3))) m1 := by
        simpa [h8eq] using harr
      rw [bv_add_8_8, bv_add_16_8] at ha'
      exact sep_ac ha'
    have hm_all := sep_iff.mpr ⟨m1, m2, hu, hd, hh, hm2⟩
    refine ⟨x0, x1, x2, x3, ?_⟩
    dsimp only [workBase] at hm_all
    exact sep_ac hm_all
  · simp at hlen

private theorem bv_native_restore_work {P R : Mem 64 → Prop} {workPtr : BitVec 64}
    {workCapNat padNat : Nat} {x0 x1 x2 x3 : BitVec 64} {m : Mem 64}
    (hpad : padNat + 32 ≤ workCapNat) (hcap_64 : workCapNat ≤ 2 ^ 64)
    (hm : (WasmMemInv true (workPtr + BitVec.ofNat 64 padNat)
      x0 x1 x2 (P ⋆ region ((workPtr + BitVec.ofNat 64 padNat) + 32#64) (workCapNat - padNat - 32) ⋆
        (region workPtr padNat ⋆ cell64 ((workPtr + BitVec.ofNat 64 padNat) + 24#64) x3 ⋆ R)))
      m) :
    (P ⋆ region x0 x2.toNat ⋆ region workPtr workCapNat ⋆ R) m := by
  unfold WasmMemInv at hm
  simp only [↓reduceIte] at hm
  obtain ⟨_, hmem⟩ := hm
  let workBase := workPtr + BitVec.ofNat 64 padNat
  have harr_eq : (cell64 workBase x0 ⋆ cell64 (workBase + 8#64) x1 ⋆
      cell64 (workBase + 16#64) x2 ⋆ cell64 (workBase + 24#64) x3) =
      array64 workBase [x0, x1, x2, x3] := by
    rw [array64_cons, array64_cons, array64_cons, array64_cons, array64_nil, sep_emp]
    change (cell64 workBase x0 ⋆ cell64 (workBase + 8#64) x1 ⋆
        cell64 (workBase + 16#64) x2 ⋆ cell64 (workBase + 24#64) x3) =
      (cell64 workBase x0 ⋆ (cell64 (workBase + 8#64) x1 ⋆
        (cell64 (workBase + 8#64 + 8#64) x2 ⋆ cell64 (workBase + 8#64 + 8#64 + 8#64) x3)))
    rw [bv_add_8_8, bv_add_16_8]
    funext m'; exact propext (Iff.intro (fun h => sep_ac h) (fun h => sep_ac h))
  have hcell_sp : ((cell64 workBase x0 ⋆ cell64 (workBase + 8#64) x1 ⋆
      cell64 (workBase + 16#64) x2 ⋆ cell64 (workBase + 24#64) x3) ⋆
      (region (workBase + 32#64) (workCapNat - padNat - 32) ⋆
        region workPtr padNat ⋆ P ⋆ region x0 x2.toNat ⋆ R)) m := by
    dsimp only [workBase]; exact sep_ac hmem
  rw [harr_eq] at hcell_sp
  have hreg32 := sep_mono (fun _ hx => array64_to_region (by simp) hx) hcell_sp
  have h32eq : (32#64 : BitVec 64) = BitVec.ofNat 64 32 := rfl
  have hreg32' : ((region workBase 32 ⋆
      region (workBase + BitVec.ofNat 64 32) (workCapNat - padNat - 32)) ⋆
      (region workPtr padNat ⋆ P ⋆ region x0 x2.toNat ⋆ R)) m := by
    rw [← h32eq]
    have h0 : (region workBase 32 ⋆
        (region (workBase + 32#64) (workCapNat - padNat - 32) ⋆
          region workPtr padNat ⋆ P ⋆ region x0 x2.toNat ⋆ R)) m := by
      simpa only [show 8 * ([x0, x1, x2, x3] : List (BitVec 64)).length = 32 from rfl] using hreg32
    exact sep_ac h0
  have havail := sep_mono (fun _ hx =>
    region_join_at (n := workCapNat - padNat) (k := 32) (by omega) (by omega)
      (by simpa [show 32 + (workCapNat - padNat - 32) = workCapNat - padNat by omega] using hx))
    hreg32'
  have hpad' : ((region workPtr padNat ⋆
      region (workPtr + BitVec.ofNat 64 padNat) (workCapNat - padNat)) ⋆
      (P ⋆ region x0 x2.toNat ⋆ R)) m := by
    dsimp only [workBase] at havail; exact sep_ac havail
  have hfull := sep_mono (fun _ hx =>
    region_join_at (n := workCapNat) (k := padNat) (by omega) hcap_64 hx) hpad'
  have hfull' : (region workPtr workCapNat ⋆ (P ⋆ region x0 x2.toNat ⋆ R)) m := by
    simpa only [show padNat + (workCapNat - padNat) = workCapNat by omega] using hfull
  exact sep_ac hfull'

private theorem nat_wp_group {Γ : Env} {rs : List Ty} {sig : List (List Ty)}
    {Q : Post rs} {X : XPost} (bodies : Tup Cont sig → Blocks Val Cont rs sig)
    (k : Tup Cont sig → Expr Val Cont rs) (m : Mem 64) :
    wp Γ Q X (.group bodies k) m =
      ∀ Js, Closed Γ Q X (bodies Js) Js → wp Γ Q X (k Js) m := rfl

private theorem nat_closed_cons {Γ : Env} {rs : List Ty} {ts : List Ty}
    {sig : List (List Ty)} {Q : Post rs} {X : XPost}
    (b : Tup Val ts → Expr Val Cont rs)
    (bs : Blocks Val Cont rs sig) (Js : Tup Cont (ts :: sig)) :
    Closed Γ Q X (.cons b bs) Js =
      ((∀ xs m, wp Γ Q X (b xs) m → Js.1 xs m) ∧ Closed Γ Q X bs Js.2) := rfl

/-! ## 2. Factored Join-Block WP Helper -/

private theorem bv_native_join_wp (Γ : Env)
    (hBv : Γ.Has "bv_solve_bytes_arisca" bvSolveBytesAriscaSpec)
    (progPtr progLen wmemPtr wmemCap workPtr workCap pad workBase availBV : BitVec 64)
    (hwb : workBase = workPtr + pad) (_hav : availBV = workCap - pad)
    (_hpad_lt : pad.toNat < 8) (hcap_64 : workCap.toNat ≤ 2 ^ 64)
    (hsplit_ok : pad.toNat + 32 ≤ workCap.toNat)
    (hav_eq : (availBV - 32#64).toNat = workCap.toNat - pad.toNat - 32)
    (progBytes : List UInt8) (R : Mem 64 → Prop) (hplen : progLen.toNat = progBytes.length)
    (x0 x1 x2 x3 : BitVec 64) (mem : Mem 64)
    (hm2 : (cell64 workBase x0 ⋆ cell64 (workBase + 8#64) x1 ⋆
      cell64 (workBase + 16#64) x2 ⋆ cell64 (workBase + 24#64) x3 ⋆
      region (workBase + 32#64) (workCap.toNat - pad.toNat - 32) ⋆
      region workPtr pad.toNat ⋆ bytes progPtr progBytes ⋆
      region wmemPtr wmemCap.toNat ⋆ R) mem)
    (hge_wmem : 0x120000 ≤ wmemCap.toNat)
    (ml0 : BitVec 64)
    (hml0 : ml0 = (wmemCap >>> (1 : Nat)) &&& 18446744073709486080#64)
    (Q : Post [i64]) (X : XPost)
    (hQ : ∀ (ret : BitVec 64) (m' : Mem 64),
      (ret = 20#64 → ∀ prog : BVLogicalExpr, BVProg.parse progBytes = some prog → prog.Unsat) →
      (bytes progPtr progBytes ⋆ region wmemPtr wmemCap.toNat ⋆
        region workPtr workCap.toNat ⋆ R) m' → Q (ret, ()) m') :
    wp Γ Q X
      (Expr.group (rs := [i64]) (sig := [[i64]])
        (fun _Js =>
          Blocks.cons
            (fun (p_7 : Tup Val [i64]) =>
              Expr.group (rs := [i64]) (sig := [[i64]])
                (fun _Js =>
                  Blocks.cons
                    (fun (p_8 : Tup Val [i64]) =>
                      Expr.let_ { sig := [i32], code := OpCode.sext 32 64, args := (Arg.imm 0, ()) }
                        fun p_9 =>
                        Expr.let_
                          { sig := [i64, i64], code := OpCode.mul i64,
                            args := (Arg.var p_9.fst, Arg.imm 8, ()) } fun p_10 =>
                          Expr.let_
                            { sig := [i64, i64], code := OpCode.add i64,
                              args := (Arg.var workBase, Arg.var p_10.fst, ()) } fun p_11 =>
                            Expr.store (t := i64) (Arg.var wmemPtr) (Arg.var p_11.fst)
                              (Expr.let_
                                { sig := [i32], code := OpCode.sext 32 64,
                                  args := (Arg.imm 1, ()) } fun p_12 =>
                                Expr.let_
                                  { sig := [i64, i64], code := OpCode.mul i64,
                                    args := (Arg.var p_12.fst, Arg.imm 8, ()) } fun p_13 =>
                                  Expr.let_
                                    { sig := [i64, i64], code := OpCode.add i64,
                                      args := (Arg.var workBase, Arg.var p_13.fst, ()) } fun p_14 =>
                                    Expr.store (t := i64) (Arg.var p_7.fst) (Arg.var p_14.fst)
                                      (Expr.let_
                                        { sig := [i32], code := OpCode.sext 32 64,
                                          args := (Arg.imm 2, ()) } fun p_15 =>
                                        Expr.let_
                                          { sig := [i64, i64], code := OpCode.mul i64,
                                            args := (Arg.var p_15.fst, Arg.imm 8, ()) } fun p_16 =>
                                          Expr.let_
                                            { sig := [i64, i64], code := OpCode.add i64,
                                              args := (Arg.var workBase, Arg.var p_16.fst, ()) }
                                            fun p_17 =>
                                            Expr.store (t := i64) (Arg.var wmemCap)
                                              (Arg.var p_17.fst)
                                              (Expr.let_
                                                { sig := [i64, i64], code := OpCode.add i64,
                                                  args := (Arg.var workBase, Arg.imm 32, ()) }
                                                fun p_18 =>
                                                Expr.let_
                                                  { sig := [i64, i64],
                                                    code := OpCode.sub i64,
                                                    args := (Arg.var availBV, Arg.imm 32, ()) }
                                                  fun p_19 =>
                                                  Expr.call (as := [i64, i64, i64, i64, i64, i64])
                                                    "bv_solve_bytes_arisca"
                                                    ((Arg.var progPtr : Arg Val i64),
                                                      (Arg.var progLen : Arg Val i64),
                                                      (Arg.var workBase : Arg Val i64),
                                                      Arg.var p_8.fst,
                                                      Arg.var p_18.fst, Arg.var p_19.fst, ())
                                                    fun (p_20 : Tup Val [i64]) =>
                                                      Expr.ret (Arg.var p_20.fst, ())))))
                    Blocks.nil)
                fun Js =>
                Expr.let_
                  { sig := [i64, i64], code := OpCode.cmp CmpOp.uge i64 Ty.bool (by decide),
                    args := (Arg.var wmemCap, Arg.imm 536870912, ()) } fun p =>
                  Expr.jnz (Arg.var p.fst) (Expr.jump Js.fst (Arg.imm 16000000000, ()))
                    (Expr.group (rs := [i64]) (sig := [[i64]])
                      (fun _Js_1 =>
                        Blocks.cons (fun (p : Tup Val [i64]) =>
                          Expr.jump Js.fst (Arg.var p.fst, ())) Blocks.nil)
                      fun Js =>
                      Expr.let_
                        { sig := [i64, i64], code := OpCode.cmp CmpOp.uge i64 Ty.bool (by decide),
                          args := (Arg.var wmemCap, Arg.imm 268435456, ()) } fun p =>
                        Expr.jnz (Arg.var p.fst) (Expr.jump Js.fst (Arg.imm 4000000000, ()))
                          (Expr.jump Js.fst (Arg.imm 2000000000, ()))))
            Blocks.nil)
        fun Js =>
        Expr.let_
          { sig := [i64, i64], code := OpCode.cmp CmpOp.ult i64 Ty.bool (by decide),
            args := (Arg.var ml0, Arg.imm 1114112, ()) } fun p =>
          Expr.jnz (Arg.var p.fst) (Expr.jump Js.fst (Arg.imm 1114112, ()))
            (Expr.jump Js.fst (Arg.var ml0, ())))
      mem := by
  have hpad_bv : BitVec.ofNat 64 pad.toNat = pad := by simp
  have hcall : ∀ (memLen fuel : BitVec 64), memLen.toNat ≤ wmemCap.toNat →
      ∀ {m_s : Mem 64},
      WasmMemInv true workBase wmemPtr memLen wmemCap
        (bytes progPtr progBytes ⋆
          region (workBase + 32#64) (workCap.toNat - pad.toNat - 32) ⋆
          (region workPtr pad.toNat ⋆ cell64 (workBase + 24#64) x3 ⋆ R))
        m_s →
      Γ "bv_solve_bytes_arisca" [i64, i64, i64, i64, i64, i64] [i64]
        (progPtr, progLen, workBase, fuel, workBase + 32#64, availBV - 32#64, ()) m_s Q X := by
    intro memLen fuel _ m_s hm_s
    refine hBv (progPtr, progLen, workBase, fuel, workBase + 32#64, availBV - 32#64, ())
      m_s Q X ?_
    refine ⟨progBytes, wmemPtr, memLen, wmemCap,
      region workPtr pad.toNat ⋆ cell64 (workBase + 24#64) x3 ⋆ R,
      hplen, ?_, fun ret m' h20 ⟨memLen', _, hwmem'⟩ => ?_⟩
    · simpa [hav_eq] using hm_s
    · rw [hav_eq] at hwmem'
      exact hQ ret m' h20 (bv_native_restore_work hsplit_ok hcap_64 (by
        simpa only [hwb, hpad_bv] using hwmem'))
  rw [nat_wp_group]
  intro Js hJs
  rw [nat_closed_cons] at hJs
  have hCont : ∀ memLen : BitVec 64, memLen.toNat ≤ wmemCap.toNat →
      Js.1 (memLen, ()) mem := by
    intro memLen hml_le
    refine hJs.1 (memLen, ()) mem ?_
    rw [nat_wp_group]
    intro Js2 hJs2
    rw [nat_closed_cons] at hJs2
    have hInner : ∀ fuel : BitVec 64, Js2.1 (fuel, ()) mem := by
      intro fuel
      refine hJs2.1 (fuel, ()) mem ?_
      c0_hstraight
      have ha0 : (workBase + BitVec.ofNat 64 0 * 8 : BitVec 64) = workBase := by simp
      have ha1 : (workBase + BitVec.ofNat 64 1 * 8 : BitVec 64) = workBase + 8#64 := by simp
      have ha2 : (workBase + BitVec.ofNat 64 2 * 8 : BitVec 64) = workBase + 16#64 := by
        rw [show (BitVec.ofNat 64 2 * 8 : BitVec 64) = 16#64 from rfl]
      rw [ha0]
      have hm2_0 : (cell64 workBase x0 ⋆ (cell64 (workBase + 8#64) x1 ⋆
          cell64 (workBase + 16#64) x2 ⋆ cell64 (workBase + 24#64) x3 ⋆
          region (workBase + 32#64) (workCap.toNat - pad.toNat - 32) ⋆
          region workPtr pad.toNat ⋆ bytes progPtr progBytes ⋆
          region wmemPtr wmemCap.toNat ⋆ R)) mem := sep_ac hm2
      have ⟨hs0, hm_s0⟩ := store_cell64 (a := workBase) (v0 := x0) wmemPtr hm2_0
      rw [wp_store_]; refine ⟨hs0, ?_⟩
      c0_hstraight
      rw [ha1]
      have hm_s0' : (cell64 (workBase + 8#64) x1 ⋆ (cell64 workBase wmemPtr ⋆
          cell64 (workBase + 16#64) x2 ⋆ cell64 (workBase + 24#64) x3 ⋆
          region (workBase + 32#64) (workCap.toNat - pad.toNat - 32) ⋆
          region workPtr pad.toNat ⋆ bytes progPtr progBytes ⋆
          region wmemPtr wmemCap.toNat ⋆ R)) (storeMem mem i64 workBase wmemPtr) := sep_ac hm_s0
      have ⟨hs1, hm_s1⟩ := store_cell64 (a := workBase + 8#64) (v0 := x1) memLen hm_s0'
      rw [wp_store_]; refine ⟨hs1, ?_⟩
      c0_hstraight
      rw [ha2]
      have hm_s1' : (cell64 (workBase + 16#64) x2 ⋆ (cell64 workBase wmemPtr ⋆
          cell64 (workBase + 8#64) memLen ⋆ cell64 (workBase + 24#64) x3 ⋆
          region (workBase + 32#64) (workCap.toNat - pad.toNat - 32) ⋆
          region workPtr pad.toNat ⋆ bytes progPtr progBytes ⋆
          region wmemPtr wmemCap.toNat ⋆ R))
          (storeMem (storeMem mem i64 workBase wmemPtr) i64 (workBase + 8#64) memLen) :=
        sep_ac hm_s1
      have ⟨hs2, hm_s2⟩ := store_cell64 (a := workBase + 16#64) (v0 := x2) wmemCap hm_s1'
      rw [wp_store_]; refine ⟨hs2, ?_⟩
      c0_hstraight
      rw [wp_call_]
      refine ⟨Q, X, hcall memLen fuel hml_le ⟨hml_le, ?_⟩,
        fun _ _ h => h, fun _ _ _ _ h => h⟩
      dsimp only [Arg.val]
      exact sep_ac hm_s2
    c0_hstraight; c0_hsplit
    · exact hInner 16000000000#64
    · rw [nat_wp_group]
      intro Js3 hJs3
      rw [nat_closed_cons] at hJs3
      c0_hstraight; c0_hsplit
      · exact hJs3.1 (4000000000#64, ()) mem (hInner 4000000000#64)
      · exact hJs3.1 (2000000000#64, ()) mem (hInner 2000000000#64)
  c0_hstraight; c0_hsplit
  · exact hCont 1114112#64 (by
      rw [show (1114112#64 : BitVec 64).toNat = 0x110000 from rfl]; omega)
  · rw [hml0]; exact hCont ((wmemCap >>> (1 : Nat)) &&& 18446744073709486080#64)
      (by simpa [BitVec.ushiftRight_eq] using bv_native_ml0_le wmemCap)

/-! ## 3. Cap-Check & Top-Level WP Proof for `bv_solve_bytes_arisca_native` -/

private theorem bv_native_hwcap_ge (workPtr workCap : BitVec 64)
    (hc : ¬ workCap.toNat <
      (((8#64 - (workPtr &&& 7#64)) &&& 7#64) + 16384#64).toNat) :
    ((8#64 - (workPtr &&& 7#64)) &&& 7#64).toNat + 16384 ≤ workCap.toNat := by
  have hpad_lt : ((8#64 - (workPtr &&& 7#64)) &&& 7#64).toNat < 8 :=
    bv_native_pad_lt workPtr
  have h16 : (16384#64 : BitVec 64).toNat = 16384 := by decide
  rw [BitVec.toNat_add, h16, Nat.mod_eq_of_lt (by omega)] at hc
  omega

private theorem bv_native_wmem_ge (wmemCap : BitVec 64)
    (hc : ¬ wmemCap.toNat < (1179648#64 : BitVec 64).toNat) :
    0x120000 ≤ wmemCap.toNat := by
  have h12 : (1179648#64 : BitVec 64).toNat = 0x120000 := by decide
  omega

private theorem bv_native_args_wp (Γ : Env)
    (wmemCap workPtr workCap pad : BitVec 64) (mem : Mem 64)
    (Q : Post [i64]) (X : XPost)
    (rest : BitVec 64 → BitVec 64 → BitVec 64 → Expr Val Cont [i64])
    (hrest : wp Γ Q X (rest (workPtr + pad) (workCap - pad)
      ((wmemCap >>> (1 : Nat)) &&& 18446744073709486080#64)) mem) :
    wp Γ Q X
      (Expr.let_
        { sig := [i64, i64], code := OpCode.add i64,
          args := (Arg.var workPtr, Arg.var pad, ()) } fun p_3 =>
        Expr.let_
          { sig := [i64, i64], code := OpCode.sub i64,
            args := (Arg.var workCap, Arg.var pad, ()) } fun p =>
          Expr.let_
            { sig := [i32], code := OpCode.sext 32 64,
              args := (Arg.imm 1, ()) } fun p_4 =>
            Expr.let_
              { sig := [i64, i64], code := OpCode.lshr i64,
                args := (Arg.var wmemCap, Arg.var p_4.fst, ()) } fun p_5 =>
              Expr.let_
                { sig := [i64, i64], code := OpCode.and i64,
                  args := (Arg.var p_5.fst, Arg.imm 18446744073709486080, ()) }
                fun p_6 => rest p_3.fst p.fst p_6.fst) mem := by
  c0_hstraight
  exact hrest

private theorem bv_native_work_jnz_wp (Γ : Env)
    (wmemCap workPtr workCap pad : BitVec 64) (mem : Mem 64)
    (Q : Post [i64]) (X : XPost)
    (hret3 : Q (3#64, ()) mem)
    (rest : BitVec 64 → BitVec 64 → BitVec 64 → Expr Val Cont [i64])
    (hrest :
      ¬ workCap.toNat < (pad + 16384#64).toNat →
      wp Γ Q X (rest (workPtr + pad) (workCap - pad)
        ((wmemCap >>> (1 : Nat)) &&& 18446744073709486080#64)) mem) :
    wp Γ Q X
      (Expr.let_
        { sig := [i64, i64], code := OpCode.add i64,
          args := (Arg.var pad, Arg.imm 16384, ()) } fun p_1 =>
        Expr.let_
          { sig := [i64, i64], code := OpCode.cmp CmpOp.ult i64 Ty.bool (by decide),
            args := (Arg.var workCap, Arg.var p_1.fst, ()) } fun p_2 =>
          Expr.jnz (Arg.var p_2.fst) (Expr.ret (Arg.imm 3, ()))
            (Expr.let_
              { sig := [i64, i64], code := OpCode.add i64,
                args := (Arg.var workPtr, Arg.var pad, ()) } fun p_3 =>
              Expr.let_
                { sig := [i64, i64], code := OpCode.sub i64,
                  args := (Arg.var workCap, Arg.var pad, ()) } fun p =>
                Expr.let_
                  { sig := [i32], code := OpCode.sext 32 64,
                    args := (Arg.imm 1, ()) } fun p_4 =>
                  Expr.let_
                    { sig := [i64, i64], code := OpCode.lshr i64,
                      args := (Arg.var wmemCap, Arg.var p_4.fst, ()) } fun p_5 =>
                    Expr.let_
                      { sig := [i64, i64], code := OpCode.and i64,
                        args := (Arg.var p_5.fst, Arg.imm 18446744073709486080, ()) }
                      fun p_6 => rest p_3.fst p.fst p_6.fst)) mem := by
  c0_hstraight; c0_hsplit
  · c0_hstraight; exact hret3
  · exact bv_native_args_wp Γ wmemCap workPtr workCap pad mem Q X rest (hrest hc)

private theorem bv_native_work_cap_wp (Γ : Env)
    (wmemCap workPtr workCap : BitVec 64) (mem : Mem 64)
    (Q : Post [i64]) (X : XPost)
    (hret3 : Q (3#64, ()) mem)
    (rest : BitVec 64 → BitVec 64 → BitVec 64 → Expr Val Cont [i64])
    (hrest :
      let pad : BitVec 64 := (8#64 - (workPtr &&& 7#64)) &&& 7#64
      pad.toNat + 16384 ≤ workCap.toNat →
      wp Γ Q X (rest (workPtr + pad) (workCap - pad)
        ((wmemCap >>> (1 : Nat)) &&& 18446744073709486080#64)) mem) :
    wp Γ Q X
      (Expr.let_
        { sig := [i64, i64], code := OpCode.and i64,
          args := (Arg.var workPtr, Arg.imm 7, ()) } fun p =>
        Expr.let_
          { sig := [i64, i64], code := OpCode.sub i64,
            args := (Arg.imm 8, Arg.var p.fst, ()) } fun p =>
          Expr.let_
            { sig := [i64, i64], code := OpCode.and i64,
              args := (Arg.var p.fst, Arg.imm 7, ()) } fun p =>
            Expr.let_
              { sig := [i64, i64], code := OpCode.add i64,
                args := (Arg.var p.fst, Arg.imm 16384, ()) } fun p_1 =>
              Expr.let_
                { sig := [i64, i64], code := OpCode.cmp CmpOp.ult i64 Ty.bool (by decide),
                  args := (Arg.var workCap, Arg.var p_1.fst, ()) } fun p_2 =>
                Expr.jnz (Arg.var p_2.fst) (Expr.ret (Arg.imm 3, ()))
                  (Expr.let_
                    { sig := [i64, i64], code := OpCode.add i64,
                      args := (Arg.var workPtr, Arg.var p.fst, ()) } fun p_3 =>
                    Expr.let_
                      { sig := [i64, i64], code := OpCode.sub i64,
                        args := (Arg.var workCap, Arg.var p.fst, ()) } fun p =>
                      Expr.let_
                        { sig := [i32], code := OpCode.sext 32 64,
                          args := (Arg.imm 1, ()) } fun p_4 =>
                        Expr.let_
                          { sig := [i64, i64], code := OpCode.lshr i64,
                            args := (Arg.var wmemCap, Arg.var p_4.fst, ()) } fun p_5 =>
                          Expr.let_
                            { sig := [i64, i64], code := OpCode.and i64,
                              args := (Arg.var p_5.fst, Arg.imm 18446744073709486080, ()) }
                            fun p_6 => rest p_3.fst p.fst p_6.fst)) mem := by
  c0_hstraight
  exact bv_native_work_jnz_wp Γ wmemCap workPtr workCap
    ((8#64 - (workPtr &&& 7#64)) &&& 7#64) mem Q X hret3 rest
    (fun hc => hrest (bv_native_hwcap_ge workPtr workCap hc))

private theorem bv_native_cap_wp (Γ : Env)
    (wmemCap workPtr workCap : BitVec 64) (mem : Mem 64)
    (Q : Post [i64]) (X : XPost)
    (hret3 : Q (3#64, ()) mem)
    (rest : BitVec 64 → BitVec 64 → BitVec 64 → Expr Val Cont [i64])
    (hrest : 0x120000 ≤ wmemCap.toNat →
      let pad : BitVec 64 := (8#64 - (workPtr &&& 7#64)) &&& 7#64
      pad.toNat + 16384 ≤ workCap.toNat →
      wp Γ Q X (rest (workPtr + pad) (workCap - pad)
        ((wmemCap >>> (1 : Nat)) &&& 18446744073709486080#64)) mem) :
    wp Γ Q X
      (Expr.let_
        { sig := [i64, i64], code := OpCode.cmp CmpOp.ult i64 Ty.bool (by decide),
          args := (Arg.var wmemCap, Arg.imm 1179648, ()) } fun p =>
        Expr.jnz (Arg.var p.fst) (Expr.ret (Arg.imm 3, ()))
          (Expr.let_
            { sig := [i64, i64], code := OpCode.cmp CmpOp.ugt i64 Ty.bool (by decide),
              args := (Arg.var wmemCap, Arg.imm 4294901760, ()) } fun p =>
            Expr.jnz (Arg.var p.fst) (Expr.ret (Arg.imm 3, ()))
              (Expr.let_
                { sig := [i64, i64], code := OpCode.and i64,
                  args := (Arg.var workPtr, Arg.imm 7, ()) } fun p =>
                Expr.let_
                  { sig := [i64, i64], code := OpCode.sub i64,
                    args := (Arg.imm 8, Arg.var p.fst, ()) } fun p =>
                  Expr.let_
                    { sig := [i64, i64], code := OpCode.and i64,
                      args := (Arg.var p.fst, Arg.imm 7, ()) } fun p =>
                    Expr.let_
                      { sig := [i64, i64], code := OpCode.add i64,
                        args := (Arg.var p.fst, Arg.imm 16384, ()) } fun p_1 =>
                      Expr.let_
                        { sig := [i64, i64], code := OpCode.cmp CmpOp.ult i64 Ty.bool (by decide),
                          args := (Arg.var workCap, Arg.var p_1.fst, ()) } fun p_2 =>
                        Expr.jnz (Arg.var p_2.fst) (Expr.ret (Arg.imm 3, ()))
                          (Expr.let_
                            { sig := [i64, i64], code := OpCode.add i64,
                              args := (Arg.var workPtr, Arg.var p.fst, ()) } fun p_3 =>
                            Expr.let_
                              { sig := [i64, i64], code := OpCode.sub i64,
                                args := (Arg.var workCap, Arg.var p.fst, ()) } fun p =>
                              Expr.let_
                                { sig := [i32], code := OpCode.sext 32 64,
                                  args := (Arg.imm 1, ()) } fun p_4 =>
                                Expr.let_
                                  { sig := [i64, i64], code := OpCode.lshr i64,
                                    args := (Arg.var wmemCap, Arg.var p_4.fst, ()) } fun p_5 =>
                                  Expr.let_
                                    { sig := [i64, i64], code := OpCode.and i64,
                                      args := (Arg.var p_5.fst, Arg.imm 18446744073709486080, ()) }
                                    fun p_6 => rest p_3.fst p.fst p_6.fst)))) mem := by
  c0_hstraight; c0_hsplit
  · c0_hstraight; exact hret3
  · have hge_wmem : 0x120000 ≤ wmemCap.toNat := bv_native_wmem_ge wmemCap hc
    clear hc; c0_hstraight; c0_hsplit
    · c0_hstraight; exact hret3
    · clear hc
      exact bv_native_work_cap_wp Γ wmemCap workPtr workCap mem Q X hret3 rest (hrest hge_wmem)

/-- `Γ`-parametric FrameCalc V2 WP soundness proof for `bv_solve_bytes_arisca_native` against
`bvSolveBytesAriscaNativeSpec`. -/
public theorem bv_solve_bytes_arisca_native_wp (Γ : Env)
    (hBv : Γ.Has "bv_solve_bytes_arisca" bvSolveBytesAriscaSpec) :
    bvSolveBytesAriscaNativeSpec.Le (Func.wp Γ bv_solve_bytes_arisca_native_body) := by
  rintro ⟨progPtr, progLen, wmemPtr, wmemCap, workPtr, workCap, ⟨⟩⟩ mem Q X
    ⟨progBytes, R, hplen, hm, hQ⟩
  unfold bv_solve_bytes_arisca_native_body
  dsimp only [Func.wp]
  have hret : ∀ r : BitVec 64, r ≠ 20#64 → ∀ m',
      (bytes progPtr progBytes ⋆ region wmemPtr wmemCap.toNat ⋆
        region workPtr workCap.toNat ⋆ R) m' → Q (r, ()) m' :=
    fun r hr m' hm' => hQ r m' (fun h20 => absurd h20 hr) hm'
  c0_hstraight
  c0_hsplit
  · c0_hstraight; exact hret 0#64 (by decide) mem hm
  · clear hc; c0_hstraight; c0_hsplit
    · c0_hstraight; exact hret 0#64 (by decide) mem hm
    · clear hc; c0_hstraight; c0_hsplit
      · c0_hstraight; exact hret 0#64 (by decide) mem hm
      · clear hc; c0_hstraight; c0_hsplit
        · c0_hstraight; exact hret 0#64 (by decide) mem hm
        · clear hc; c0_hstraight; c0_hsplit
          · c0_hstraight; exact hret 0#64 (by decide) mem hm
          · clear hc; c0_hstraight; c0_hsplit
            · c0_hstraight; exact hret 0#64 (by decide) mem hm
            · have hcap_64 : workCap.toNat ≤ 2 ^ 64 := by
                have := workPtr.isLt; have := workCap.isLt
                have hmod : (2 ^ 64 - workPtr.toNat +
                    (18446744073709551615 : BitVec 64).toNat) % 2 ^ 64 =
                    2 ^ 64 - 1 - workPtr.toNat := by
                  rw [show (18446744073709551615 : BitVec 64).toNat = 2 ^ 64 - 1 from rfl]
                  omega
                rw [hmod] at hc
                omega
              clear hc
              refine bv_native_cap_wp Γ wmemCap workPtr workCap mem Q X
                (hret 3#64 (by decide) mem hm)
                (fun wb av ml0 =>
                  Expr.group (rs := [i64]) (sig := [[i64]])
                    (fun _Js =>
                      Blocks.cons
                        (fun (p_7 : Tup Val [i64]) =>
                          Expr.group (rs := [i64]) (sig := [[i64]])
                            (fun _Js =>
                              Blocks.cons
                                (fun (p_8 : Tup Val [i64]) =>
                                  Expr.let_
                                    { sig := [i32], code := OpCode.sext 32 64,
                                      args := (Arg.imm 0, ()) } fun p_9 =>
                                    Expr.let_
                                      { sig := [i64, i64], code := OpCode.mul i64,
                                        args := (Arg.var p_9.fst, Arg.imm 8, ()) } fun p_10 =>
                                      Expr.let_
                                        { sig := [i64, i64], code := OpCode.add i64,
                                          args := (Arg.var wb, Arg.var p_10.fst, ()) } fun p_11 =>
                                        Expr.store (t := i64) (Arg.var wmemPtr) (Arg.var p_11.fst)
                                          (Expr.let_
                                            { sig := [i32], code := OpCode.sext 32 64,
                                              args := (Arg.imm 1, ()) } fun p_12 =>
                                            Expr.let_
                                              { sig := [i64, i64], code := OpCode.mul i64,
                                                args := (Arg.var p_12.fst, Arg.imm 8, ()) }
                                              fun p_13 =>
                                              Expr.let_
                                                { sig := [i64, i64], code := OpCode.add i64,
                                                  args := (Arg.var wb, Arg.var p_13.fst, ()) }
                                                fun p_14 =>
                                                Expr.store (t := i64) (Arg.var p_7.fst)
                                                  (Arg.var p_14.fst)
                                                  (Expr.let_
                                                    { sig := [i32], code := OpCode.sext 32 64,
                                                      args := (Arg.imm 2, ()) } fun p_15 =>
                                                    Expr.let_
                                                      { sig := [i64, i64], code := OpCode.mul i64,
                                                        args := (Arg.var p_15.fst, Arg.imm 8, ()) }
                                                      fun p_16 =>
                                                      Expr.let_
                                                        { sig := [i64, i64], code := OpCode.add i64,
                                                          args := (Arg.var wb, Arg.var p_16.fst,
                                                            ()) } fun p_17 =>
                                                        Expr.store (t := i64) (Arg.var wmemCap)
                                                          (Arg.var p_17.fst)
                                                          (Expr.let_
                                                            { sig := [i64, i64],
                                                              code := OpCode.add i64,
                                                              args := (Arg.var wb, Arg.imm 32, ()) }
                                                            fun p_18 =>
                                                            Expr.let_
                                                              { sig := [i64, i64],
                                                                code := OpCode.sub i64,
                                                                args := (Arg.var av, Arg.imm 32,
                                                                  ()) } fun p_19 =>
                                                              Expr.call
                                                                (as := [i64, i64, i64, i64, i64,
                                                                  i64]) "bv_solve_bytes_arisca"
                                                                ((Arg.var progPtr : Arg Val i64),
                                                                  (Arg.var progLen : Arg Val i64),
                                                                  (Arg.var wb : Arg Val i64),
                                                                  Arg.var p_8.fst,
                                                                  Arg.var p_18.fst,
                                                                  Arg.var p_19.fst, ())
                                                                fun (p_20 : Tup Val [i64]) =>
                                                                  Expr.ret
                                                                    (Arg.var p_20.fst, ())))))
                                Blocks.nil)
                            fun Js =>
                            Expr.let_
                              { sig := [i64, i64],
                                code := OpCode.cmp CmpOp.uge i64 Ty.bool (by decide),
                                args := (Arg.var wmemCap, Arg.imm 536870912, ()) } fun p =>
                              Expr.jnz (Arg.var p.fst) (Expr.jump Js.fst (Arg.imm 16000000000, ()))
                                (Expr.group (rs := [i64]) (sig := [[i64]])
                                  (fun _Js_1 =>
                                    Blocks.cons (fun (p : Tup Val [i64]) =>
                                      Expr.jump Js.fst (Arg.var p.fst, ())) Blocks.nil)
                                  fun Js =>
                                  Expr.let_
                                    { sig := [i64, i64],
                                      code := OpCode.cmp CmpOp.uge i64 Ty.bool (by decide),
                                      args := (Arg.var wmemCap, Arg.imm 268435456, ()) } fun p =>
                                    Expr.jnz (Arg.var p.fst)
                                      (Expr.jump Js.fst (Arg.imm 4000000000, ()))
                                      (Expr.jump Js.fst (Arg.imm 2000000000, ()))))
                        Blocks.nil)
                    fun Js =>
                    Expr.let_
                      { sig := [i64, i64], code := OpCode.cmp CmpOp.ult i64 Ty.bool (by decide),
                        args := (Arg.var ml0, Arg.imm 1114112, ()) } fun p =>
                      Expr.jnz (Arg.var p.fst) (Expr.jump Js.fst (Arg.imm 1114112, ()))
                        (Expr.jump Js.fst (Arg.var ml0, ())))
                fun hge_wmem hwcap_ge => by
                  let pad : BitVec 64 := (8#64 - (workPtr &&& 7#64)) &&& 7#64
                  have hpad_lt : pad.toNat < 8 := bv_native_pad_lt workPtr
                  have hsplit_ok : pad.toNat + 32 ≤ workCap.toNat := by omega
                  have hpad_bv : BitVec.ofNat 64 pad.toNat = pad := by simp
                  have hm_sp : ((bytes progPtr progBytes ⋆ region wmemPtr wmemCap.toNat) ⋆
                      region workPtr workCap.toNat ⋆ R) mem := sep_ac hm
                  obtain ⟨x0, x1, x2, x3, hm1⟩ := bv_native_split_work hsplit_ok hcap_64 hm_sp
                  have hm2 : (cell64 (workPtr + pad) x0 ⋆
                      cell64 (workPtr + pad + 8#64) x1 ⋆
                      cell64 (workPtr + pad + 16#64) x2 ⋆
                      cell64 (workPtr + pad + 24#64) x3 ⋆
                      region (workPtr + pad + 32#64) (workCap.toNat - pad.toNat - 32) ⋆
                      region workPtr pad.toNat ⋆ bytes progPtr progBytes ⋆
                      region wmemPtr wmemCap.toNat ⋆ R) mem := by
                    rw [hpad_bv] at hm1
                    exact sep_ac hm1
                  have hle1 : pad ≤ workCap := BitVec.le_def.mpr (by omega)
                  have hle2 : 32#64 ≤ workCap - pad := by
                    rw [BitVec.le_def, BitVec.toNat_sub_of_le hle1]
                    change 32 ≤ workCap.toNat - pad.toNat
                    omega
                  have hav_eq : ((workCap - pad) - 32#64).toNat =
                      workCap.toNat - pad.toNat - 32 := by
                    rw [BitVec.toNat_sub_of_le hle2, BitVec.toNat_sub_of_le hle1]
                    rfl
                  exact bv_native_join_wp Γ hBv progPtr progLen wmemPtr wmemCap workPtr
                    workCap pad (workPtr + pad) (workCap - pad) rfl rfl hpad_lt hcap_64
                    hsplit_ok hav_eq progBytes R hplen x0 x1 x2 x3 mem hm2 hge_wmem
                    ((wmemCap >>> (1 : Nat)) &&& 18446744073709486080#64) rfl Q X hQ

end LeanQbe.T.Examples.Bitblast.Proofs.ArtSolver
