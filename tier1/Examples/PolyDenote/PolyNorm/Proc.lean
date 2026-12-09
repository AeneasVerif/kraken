module

public import PolyNorm.Proofs
public import LeanQbe.T.Native.Portable
public import LeanQbe.T.Native.InterpCodec
public import LeanQbe.T.Native.ExecConfig
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.FlatLemmas

/-!
# `PolyNorm.Proc`: the normalizer as a verified native procedure

Packages the C0 module of `PolyNorm.Program` as a `QbeUnit` (`polyUnit`) and its entry point
`poly_norm` as an arch-free `NativeProc` (`polyNormProc cap`) that `LeanQbe.Attest.runExec` can
run natively, in the verified interpreter, or in the kernel.

* ABI: `poly_norm(a, |a|, b, |b|, work, 32 * cap)`; `a` and `b` are the two input buffers and
  `work` is zeroed scratch for `2 * cap` records, whose first half (the output) is read back.
* `polyPost`: unless the return code is `~0`, the first `rc` records of the output are
  `PolyEq` to `a - b`.
* `polyNorm_denote`: for `SizedBytes` literals, that postcondition says
  `denoteK ctx rc out = denoteK ctx _ a - denoteK ctx _ b` in every ring.
-/

set_option autoImplicit false

namespace PolyNorm

open Std.ExtHashMap LeanQbe.T LeanQbe.T.Native PolyDenote
open scoped LeanQbe.T.FC

/-! ## 1. The verified unit -/

/-- Contracts of the five functions of `poly_module`. -/
@[expose] public def polyEnv : Env
  | "poly_find", [.bits 64, .bits 64, .bits 64], [.bits 64] => findSpec
  | "poly_accum", [.bits 64, .bits 64, .bits 64, .bits 64, .bits 64], [.bits 64] => accumSpec
  | "poly_compact", [.bits 64, .bits 64, .bits 64], [.bits 64] => compactSpec
  | "poly_norm_words",
      [.bits 64, .bits 64, .bits 64, .bits 64, .bits 64, .bits 64, .bits 64, .bits 64],
      [.bits 64] => normWordsSpec
  | "poly_norm", [.bits 64, .bits 64, .bits 64, .bits 64, .bits 64, .bits 64], [.bits 64] =>
    normSpec
  | _, _, _ => fun _ _ _ _ => False

private theorem poly_module_acyclic : poly_module.checkAcyclic = true := by t_kernel_rfl

/-- Every function of `poly_module` is well formed and satisfies its contract. -/
public theorem polyModule_ok : ModuleOk polyEnv poly_module := by
  refine Module.moduleOk_of_checkAcyclic poly_module_acyclic (fun fn hfn => ?_)
    (fun fn hfn => ?_)
  · simp only [poly_module, poly_fns, List.mem_cons, List.not_mem_nil, or_false] at hfn
    rcases hfn with rfl | rfl | rfl | rfl | rfl
    · exact poly_find_wf
    · exact poly_accum_wf
    · exact poly_compact_wf
    · exact poly_norm_words_wf
    · exact poly_norm_wf
  · simp only [poly_module, poly_fns, List.mem_cons, List.not_mem_nil, or_false] at hfn
    rcases hfn with rfl | rfl | rfl | rfl | rfl
    · exact poly_find_wp polyEnv
    · exact poly_accum_wp polyEnv (fun _ _ _ _ h => h)
    · exact poly_compact_wp polyEnv
    · exact poly_norm_words_wp polyEnv (fun _ _ _ _ h => h) (fun _ _ _ _ h => h)
    · exact poly_norm_wp polyEnv (fun _ _ _ _ h => h)

/-- The verified QBE unit of the normalizer. -/
@[expose] public def polyUnit : QbeUnit := ⟨poly_module, polyEnv, polyModule_ok⟩

/-- Certified interpreter realization of `polyUnit`, for `runExec` without native code. -/
@[expose, interp_realization] public def polyInterpReal : InterpRealization polyUnit :=
  InterpRealization.ofUnit polyUnit rfl

/-! ## 2. ABI, domain, postcondition -/

/-- `poly_norm(a_ptr, a_len, b_ptr, b_len, work_ptr, work_len)` with one zeroed scratch buffer
of `32 * cap` bytes, whose first `16 * cap` bytes (the output) are read back. -/
@[expose] public def polyAbi (cap : Nat) : NativeAbi :=
  NativeAbi.ofArgs #[.ptr 0, .len 0, .ptr 1, .len 1, .scratchPtr 0, .scratchLen 0]
    #[32 * cap] #[(0, 16 * cap)]

/-- The default length-only arena domain. -/
@[expose] public def polyDom (cap : Nat) : NativeDom :=
  nativeArenaDom (polyAbi cap) maxNativeArenaBytes

/-- Unless the return code is `~0`, the first `rc` records of the output buffer are a
polynomial equal to `ins[0] - ins[1]`: every monomial word has the same total coefficient. -/
@[expose] public def polyPost : NativePost := fun ins obs =>
  obs.rc ≠ 18446744073709551615#64 →
    ∃ (_ : 1 < ins.size) (_ : 0 < obs.outs.size),
      16 * obs.rc.toNat ≤ obs.outs[0].length ∧
      PolyEq (lcB obs.outs[0] obs.rc.toNat) (lcB ins[0] (ins[0].length / 16))
        (lcB ins[1] (ins[1].length / 16))

private theorem len01_le_sum {xs : List (List UInt8)} (h : 2 ≤ xs.length) :
    xs[0].length + xs[1].length ≤ (xs.map List.length).sum := by
  rcases xs with _ | ⟨x0, _ | ⟨x1, rest⟩⟩
  · simp at h
  · simp at h
  · simp

private theorem toNat_ofNat_len {n : Nat} (h : n < 2 ^ 64) : (BitVec.ofNat 64 n).toNat = n := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

/-- Arch-free contract of `poly_norm` for every capacity `cap`. -/
public theorem poly_callSpec (cap : Nat) :
    QbeCallSpec polyUnit "poly_norm" (polyAbi cap) (polyDom cap) polyPost := by
  refine ⟨poly_norm_body, ?_, ?_, fun _ h => h, ?_⟩
  · simp [polyUnit, poly_module, poly_fns, poly_norm, nativeSig, polyAbi, NativeAbi.ofArgs]
  · simp [NativeAbi.scratchWellFormed, NativeAbi.outsWellFormed, polyAbi, NativeAbi.ofArgs]
    omega
  intro ins hdom inBufs scrBufs hin hscr hnwi hnws m hm
  have hdom' : (polyAbi cap).guardDom (fun ins =>
      decide ((ins.toList.map List.length).sum + (polyAbi cap).scratch.toList.sum ≤
        maxNativeArenaBytes)) ins = true := hdom
  have hsum : (ins.toList.map List.length).sum + 32 * cap ≤ 2 ^ 40 := by
    have hx := of_decide_eq_true (NativeAbi.extra_of_guardDom hdom')
    simpa [polyAbi, NativeAbi.ofArgs, maxNativeArenaBytes] using hx
  have hwfAbi := NativeAbi.wellFormed_of_guardDom hdom'
  have hinsLen : 2 ≤ ins.size := by
    simp [NativeAbi.wellFormed, polyAbi, NativeAbi.ofArgs] at hwfAbi; omega
  rcases hin with ⟨hinLen, hinEq⟩
  rcases hscr with ⟨hscrLen, hscrEq⟩
  have hinLen2 : 2 ≤ inBufs.length := by omega
  have hscrLen1 : scrBufs.length = 1 := by simpa [polyAbi, NativeAbi.ofArgs] using hscrLen
  rcases inBufs with _ | ⟨⟨p0, b0⟩, _ | ⟨⟨p1, b1⟩, inRest⟩⟩
  · simp at hinLen2
  · simp at hinLen2
  rcases scrBufs with _ | ⟨⟨p2, b2⟩, _ | ⟨_, _⟩⟩
  · simp at hscrLen1
  · have hb0 : b0 = ins[0] := hinEq 0 (by omega)
    have hb1 : b1 = ins[1] := hinEq 1 (by omega)
    have hb2 : b2.length = 32 * cap := by
      have := hscrEq 0 (by simp [polyAbi, NativeAbi.ofArgs])
      simp [polyAbi, NativeAbi.ofArgs] at this
      rw [this, List.length_replicate]
    have hpair := len01_le_sum (xs := ins.toList) (by simpa using hinsLen)
    have hl0 : b0.length ≤ 2 ^ 40 := by
      rw [hb0]; change (ins.toList[0]'(by simp; omega)).length ≤ _; omega
    have hl1 : b1.length ≤ 2 ^ 40 := by
      rw [hb1]; change (ins.toList[1]'(by simp; omega)).length ≤ _; omega
    have hm' : (bytes p0 b0 ⋆ bytes p1 b1 ⋆ bytes p2 b2 ⋆ arenaMem inRest) m := by
      dsimp only [arenaMem] at hm
      rw [Std.ExtHashMap.sep_emp] at hm
      simp only [bytes]
      framecalc
    refine poly_norm_wp polyEnv (fun _ _ _ _ h => h) _ m _ _
      ⟨b0, b1, b2, arenaMem inRest, hm', toNat_ofNat_len (n := b0.length) (by omega),
        toNat_ofNat_len (n := b1.length) (by omega),
        toNat_ofNat_len (n := b2.length) (by omega),
        by omega, by omega, by omega, fun r ob' F m' hol hmo hr => ?_⟩
    have hol' : ob'.length = 16 * cap := by omega
    have hro : ArenaReadsOuts m' [(p2, b2)] #[(0, 16 * cap)] #[ob'] := by
      have hld := loadBytes_sep_At (a := p2) (bs := ob') (R := F) (by omega) hmo
      rw [hol'] at hld
      exact ArenaReadsOuts.singleton (by simpa [List.getD] using hld)
    refine ⟨#[ob'], by simpa [polyAbi, NativeAbi.ofArgs] using hro, fun hne => ?_⟩
    have hpe := hr hne
    rw [hb0, hb1] at hpe
    exact ⟨by omega, by simp, hpe.1, hpe.2⟩
  · simp at hscrLen1

/-- The normalizer as a verified native procedure with room for `cap` records. -/
@[expose] public def polyNormProc (cap : Nat) : NativeProc where
  unit := polyUnit
  fn := "poly_norm"
  abi := polyAbi cap
  dom := polyDom cap
  post := polyPost
  spec := poly_callSpec cap

/-! ## 3. What an observed run means to the kernel -/

private theorem lcB_sized (b : SizedBytes) (n : Nat) (h : 16 * n ≤ b.len) :
    lcB b.toList n = lcOf n b.n := by
  rw [lcB, SizedBytes.littleEndian_toList, SizedBytes.toNat,
    lcOf_mod n b.n (8 * b.len) (by omega)]

/-- **Soundness of an observed run.** If `poly_norm` returned `rc ≠ ~0` on the buffers `A` and
`B` with output buffer `O` (`SizedBytes` literals, as `LeanQbe.Attest.runExec` states them),
then in every ring and for every atom context the kernel-fast denotation of the first `rc`
output records is that of `A` minus that of `B`. -/
public theorem polyNorm_denote {cap : Nat} {A B O : SizedBytes} {rc : BitVec 64}
    (h : (polyNormProc cap).post (sizedInputs #[A, B]) ⟨rc, sizedOutputs #[O]⟩)
    (hrc : (rc == 18446744073709551615#64) = false)
    {α : Type} [Lean.Grind.Ring α] (ctx : Lean.Grind.CommRing.Context α) :
    denoteK ctx rc.toNat O.n =
      denoteK ctx (A.len / 16) A.n - denoteK ctx (B.len / 16) B.n := by
  obtain ⟨_, _, hle, hpe⟩ := h (by simpa using hrc)
  simp only [sizedInputs, sizedOutputs, List.map_toArray, List.map_cons, List.map_nil,
    List.getElem_toArray, List.getElem_cons_zero, List.getElem_cons_succ,
    SizedBytes.toList_length] at hle hpe
  rw [lcB_sized O _ hle, lcB_sized A _ (by omega), lcB_sized B _ (by omega)] at hpe
  rw [denoteK_eq_den, denoteK_eq_den, denoteK_eq_den]
  exact hpe.den ctx

/-- `polyNorm_denote` in the shape of `Poly.denote'`. -/
public theorem polyNorm_denote' {cap : Nat} {A B O : SizedBytes} {rc : BitVec 64}
    (h : (polyNormProc cap).post (sizedInputs #[A, B]) ⟨rc, sizedOutputs #[O]⟩)
    (hrc : (rc == 18446744073709551615#64) = false)
    {α : Type} [Lean.Grind.Ring α] (ctx : Lean.Grind.CommRing.Context α) :
    denoteK' ctx (A.len / 16) A.n - denoteK' ctx (B.len / 16) B.n =
      denoteK' ctx rc.toNat O.n := by
  rw [denoteK'_eq_denoteK, denoteK'_eq_denoteK, denoteK'_eq_denoteK]
  exact (polyNorm_denote h hrc ctx).symm

/-- **Equality by subtraction to zero.** If `poly_norm` returned `0` records, the two inputs
denote the same ring element. The output buffer is never denoted. -/
public theorem polyNorm_eq {cap : Nat} {A B O : SizedBytes} {rc : BitVec 64}
    (h : (polyNormProc cap).post (sizedInputs #[A, B]) ⟨rc, sizedOutputs #[O]⟩)
    (hrc : rc.toNat = 0)
    {α : Type} [Lean.Grind.Ring α] (ctx : Lean.Grind.CommRing.Context α) :
    denoteK' ctx (A.len / 16) A.n = denoteK' ctx (B.len / 16) B.n := by
  have hne : (rc == 18446744073709551615#64) = false := by
    have : rc = 0#64 := BitVec.eq_of_toNat_eq hrc
    subst this; rfl
  have hd := polyNorm_denote h hne ctx
  rw [hrc] at hd
  rw [denoteK'_eq_denoteK, denoteK'_eq_denoteK]
  exact Lean.Grind.AddCommGroup.sub_eq_zero_iff.mp
    (hd.symm.trans Lean.Grind.Ring.intCast_zero)

end PolyNorm
