module

public import LeanQbe.T.Examples.Vibesat.Src.XorGaussWasm
public import LeanQbe.T.Examples.Vibesat.Proof.XorGaussSpec
import LeanQbe.T.Logic.C0Step
import LeanQbe.T.Logic.C0HeadStep
import LeanQbe.T.Logic.ProofKit
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Logic.C0StepTactics
import LeanQbe.T.Logic.C0HeadStepTactics
import LeanQbe.T.Logic.ProofKitTactics
import LeanQbe.T.Examples.Kissat.Proof.Arena.Spec
import LeanQbe.T.Examples.Kissat.Proof.Clause.Spec
import LeanQbe.T.Examples.Kissat.Proof.Watch.Spec
import LeanQbe.T.Examples.Kissat.Proof.Spec.Tactics
import LeanQbe.T.Examples.Kissat.Proof.Spec.Tactics1
import LeanQbe.T.Examples.Kissat.Proof.Spec.Arena
import LeanQbe.T.Examples.Kissat.Proof.Spec.Arena1
import LeanQbe.T.Examples.Kissat.Proof.Spec.WitnessInv
import LeanQbe.T.Examples.Kissat.Proof.Spec.Contracts
import LeanQbe.T.Examples.Vibesat.Proof.XorF2
import LeanQbe.T.Examples.Vibesat.Proof.XorGaussWp0
import LeanQbe.T.Examples.Vibesat.Proof.XorGaussWp1

namespace LeanQbe.T.Examples.Vibesat.Proof.XorGaussWp2

section

open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Proof.Spec
open LeanQbe.T.Examples.Vibesat.Ref
open LeanQbe.T.Examples.Vibesat.Src.XorGaussWasm
open LeanQbe.T.Examples.Vibesat.Proof.XorGaussSpec
open LeanQbe.T.Examples.Vibesat.Proof.XorGaussWp0
open LeanQbe.T.Examples.Vibesat.Proof.XorGaussWp1

private theorem fullArenaScanRefs_step_mem {ar : List (BitVec 32)} {alen fuel pos r : Nat}
    (hFuel : alen - pos ≤ fuel) (hr : r ∈ fullArenaScanRefs ar alen pos fuel)
    (hNxt : fullArenaNextOff ar alen r + 3 ≤ alen) :
    fullArenaNextOff ar alen r ∈ fullArenaScanRefs ar alen pos fuel := by
  induction fuel generalizing pos with
  | zero => simp [fullArenaScanRefs.eq_1] at hr
  | succ f ih =>
    rw [fullArenaScanRefs.eq_2] at hr ⊢
    split at hr
    · rename_i hPos
      simp only [hPos, ↓reduceIte, List.mem_cons] at hr ⊢
      have hB := @fullArenaNextOff_bounds ar alen pos hPos
      rcases hr with rfl | hr
      · right
        obtain ⟨f', hf'⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : f ≠ 0)
        rw [hf', fullArenaScanRefs.eq_2]
        simp only [hNxt, ↓reduceIte, List.mem_cons, true_or]
      · right
        exact ih (by omega) hr
    · simp at hr

private theorem fullArenaClauseRefsCore_zero {c : FullCfg} {F_cur : List (List Nat)}
    {k : FullCoreState} (_hInv : FullArenaClausesInv c F_cur k) (hLen : 3 ≤ k.arena_len) :
    0 ∈ fullArenaClauseRefsCore k := by
  unfold fullArenaClauseRefsCore
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k.arena_len ≠ 0)
  rw [hn, fullArenaScanRefs.eq_2]
  simp
  omega

private theorem fullArenaClauseRefsCore_next {c : FullCfg} {F_cur : List (List Nat)}
    {k : FullCoreState} (hInv : FullArenaClausesInv c F_cur k)
    {r : Nat} (hr : r ∈ fullArenaClauseRefsCore k) :
    r < fullArenaNextOff k.arena k.arena_len r ∧
      fullArenaNextOff k.arena k.arena_len r ≤ k.arena_len ∧
      (fullArenaNextOff k.arena k.arena_len r + 3 ≤ k.arena_len →
        fullArenaNextOff k.arena k.arena_len r ∈ fullArenaClauseRefsCore k) := by
  have hWf := hInv.refs_wf r hr
  have hB := @fullArenaNextOff_bounds k.arena k.arena_len r hWf.1
  refine ⟨hB.1, hB.2, fun h3 => ?_⟩
  exact fullArenaScanRefs_step_mem (Nat.le_refl _) hr h3

private theorem vals_eq_255_of_not_sgt_ne_zero {c : FullCfg} {F0 : Std.Sat.CNF Nat}
    {F_cur : List (List Nat)} {k : FullCoreState} {l : Nat}
    (hWit : FullWitnessInv c F0 F_cur k) (hl : l < 2 * k.cur_vars)
    (hsgt : (0#8 : BitVec 8).slt (k.vals[l]?.getD 0#8) = false)
    (hne : k.vals[l]?.getD 0#8 ≠ 0#8) :
    k.vals[l]?.getD 0#8 = 255#8 := by
  rcases hWit.vals_domain l hl with h0 | h1 | h255
  · exact absurd h0 hne
  · have h1s : (0#8 : BitVec 8).slt 1#8 = true := by decide
    rw [h1, h1s] at hsgt; cases hsgt
  · exact h255

private theorem mem_xorMaskClause_of_eq {wmem : List UInt8} {baseOff b : Nat}
    {t32 lit mask : BitVec 32} (hkLe : baseRecK wmem baseOff b ≤ 5)
    (ht : t32.toNat < baseRecK wmem baseOff b)
    (hVar : (lit >>> 1#32) = rdU32At wmem (baseOff + 32 * b + 12 + 4 * t32.toNat))
    (hPol : (lit &&& 1#32) = (mask >>> (t32.toNat % 32) &&& 1#32)) :
    lit.toNat ∈ Vibesat.Ref.xorMaskClause (baseRecVars wmem baseOff b) mask.toNat := by
  dsimp only [Vibesat.Ref.xorMaskClause]
  rw [List.mem_map]
  dsimp only [baseRecK] at ht
  refine ⟨t32.toNat, ?_, ?_⟩
  · rw [List.mem_range]
    dsimp only [baseRecVars]
    simpa [List.length_map, List.length_range] using ht
  · have hk : (baseRecVars wmem baseOff b)[t32.toNat]?.getD 0 =
        (rdU32At wmem (baseOff + 32 * b + 12 + 4 * t32.toNat)).toNat := by
      dsimp only [baseRecVars]
      simp [ht]
    rw [hk]
    have hVarNat : lit.toNat / 2 =
        (rdU32At wmem (baseOff + 32 * b + 12 + 4 * t32.toNat)).toNat := by
      have hbv := congrArg BitVec.toNat hVar
      have hdiv : (lit >>> 1#32).toNat = lit.toNat / 2 := by simp [Nat.shiftRight_eq_div_pow]
      omega
    have ht32 : t32.toNat < 32 := by dsimp only [baseRecK] at hkLe; omega
    have hPolNat : lit.toNat % 2 = (mask.toNat >>> t32.toNat) % 2 := by
      have hbv := congrArg BitVec.toNat hPol
      simpa [BitVec.toNat_and, BitVec.toNat_ushiftRight, Nat.and_one_is_mod] using hbv
    rw [← hVarNat]
    dsimp only [Kissat.Ref.mkLit]
    cases hbit : ((mask.toNat >>> t32.toNat) % 2 == 1) <;> simp_all <;> omega

private theorem fullM6HdrMem_to_fullMem {c : FullCfg} {ext : List (BitVec 64)} {s : FullState}
    {wmem : List UInt8} {memBase : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (FullM6HdrMem c ext s ⋆ wasmMemBytes memBase wmem ⋆ R) m) :
    (FullMem c s ⋆ (m6ExtMem (m6ExtAddr c.hdr) ext ⋆ wasmMemBytes memBase wmem ⋆ R)) m := by
  dsimp only [FullM6HdrMem] at hm
  exact sep_cast hm (by ac_rfl)

private theorem load_full_hdr_ptrs {c : FullCfg} {ext : List (BitVec 64)} {s : FullState}
    {wmem : List UInt8} {memBase : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (FullM6HdrMem c ext s ⋆ wasmMemBytes memBase wmem ⋆ R) m) :
    loadVal m i64 (c.hdr + 776) = some (BitVec.ofNat 64 s.core.cur_vars) ∧
      loadVal m i64 (c.hdr + 64) = some c.pVals ∧
      loadVal m i64 (c.hdr + 112) = some c.pArena ∧
      loadVal m i64 (c.hdr + 48) = some (BitVec.ofNat 64 s.core.arena_len) := by
  have hm' := fullM6HdrMem_to_fullMem hm
  exact ⟨FullArenaTactics.load_full_cur_vars hm', FullArenaTactics.load_full_values_ptr hm',
    FullArenaTactics.load_full_arena_ptr hm', FullArenaTactics.load_full_arena_len hm'⟩

private theorem load_full_arena_hdr {c : FullCfg} {ext : List (BitVec 64)} {s : FullState}
    {wmem : List UInt8} {memBase : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64} {i : Nat}
    (hi : i < s.core.arena.length)
    (hm : (FullM6HdrMem c ext s ⋆ wasmMemBytes memBase wmem ⋆ R) m) :
    loadVal m i32 (c.pArena + BitVec.ofNat 64 (4 * i)) = some s.core.arena[i] :=
  FullArenaTactics.load_full_arena hi (fullM6HdrMem_to_fullMem hm)

private theorem load_full_vals_hdr {c : FullCfg} {ext : List (BitVec 64)} {s : FullState}
    {wmem : List UInt8} {memBase : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64} {i : Nat}
    (hi : i < s.core.vals.length)
    (hm : (FullM6HdrMem c ext s ⋆ wasmMemBytes memBase wmem ⋆ R) m) :
    loadVal m i8 (c.pVals + BitVec.ofNat 64 i) = some s.core.vals[i] :=
  FullArenaTactics.load_full_vals hi (fullM6HdrMem_to_fullMem hm)

private theorem vg_full_arena_next_step {Γ : Env}
    (hArena : Γ.Has "kissat_arena_next" fullArenaNextSpec)
    {c : FullCfg} {F0 : Std.Sat.CNF Nat} {F_cur : List (List Nat)} {ext : List (BitVec 64)}
    {s : FullState} {wmem : List UInt8} {memBase : BitVec 64} {R : Mem 64 → Prop}
    {m : Mem 64} {cref32 : BitVec 32} {ts : List Ty}
    {k : Tup Val [i32] → Expr Val Cont ts} {Q : Post ts} {X : XPost}
    (hInv : FullM6HdrInvW c F0 F_cur ext s)
    (hm : (FullM6HdrMem c ext s ⋆ wasmMemBytes memBase wmem ⋆ R) m)
    (hk : wp Γ Q X (k (BitVec.ofNat 32 (fullArenaNextOff s.core.arena s.core.arena_len
      cref32.toNat), ())) m) :
    wp Γ Q X (Expr.call (as := [i64, i32]) "kissat_arena_next"
      (Arg.var c.hdr, Arg.var cref32, ()) k) m := by
  apply wp_call_of_spec
  apply hArena
  refine ⟨c, s, m6ExtMem (m6ExtAddr c.hdr) ext ⋆ wasmMemBytes memBase wmem ⋆ R, rfl,
    hInv.sparseW.1, fullM6HdrMem_to_fullMem hm, hk⟩

private theorem rdU16At_eq_of_lt {w1 w2 : List UInt8} {bound off : Nat}
    (heq : ∀ i < bound, w1[i]? = w2[i]?) (h : off + 2 ≤ bound) :
    rdU16At w1 off = rdU16At w2 off := by
  have h0 := XorGaussWp1.rdU8_eq_of_lt_pub heq (by omega : off < bound)
  have h1 := XorGaussWp1.rdU8_eq_of_lt_pub heq (by omega : off + 1 < bound)
  simp [rdU16At, h0, h1]

private def vgCevMatchVarExpr (memBase recAddr : Val i64)
    (k32 mask32 lit32 v32 seen32 : Val i32)
    (outJ : Cont [i32, Ty.bool, i32]) : Expr Val Cont [Ty.bool] :=
  Expr.group (sig := [[i32]])
    (fun Js_4 => Blocks.cons
      (fun p_94 =>
        Expr.let_ ⟨OpCode.cmp CmpOp.ult i32, (Arg.var p_94.fst, Arg.var k32, ())⟩ fun p_95 =>
        Expr.jnz (Arg.var p_95.fst)
          (Expr.let_ ⟨OpCode.add i64, (Arg.var recAddr, Arg.imm 12, ())⟩ fun p_96 =>
          Expr.let_ ⟨OpCode.zext 32 64, (Arg.var p_94.fst, ())⟩ fun p_97 =>
          Expr.let_ ⟨OpCode.mul i64, (Arg.var p_97.fst, Arg.imm 4, ())⟩ fun p_98 =>
          Expr.let_ ⟨OpCode.add i64, (Arg.var p_96.fst, Arg.var p_98.fst, ())⟩ fun p_99 =>
          Expr.call (as := [i64, i64]) (bs := [i32]) "vg_rd32"
            (Arg.var memBase, Arg.var p_99.fst, ()) fun p =>
          Expr.let_ ⟨OpCode.cmp CmpOp.eq i32, (Arg.var p.fst, Arg.var v32, ())⟩ fun p =>
          Expr.jnz (Arg.var p.fst)
            (Expr.let_ ⟨OpCode.and i32, (Arg.var lit32, Arg.imm 1, ())⟩ fun p =>
            Expr.let_ ⟨OpCode.lshr i32, (Arg.var mask32, Arg.var p_94.fst, ())⟩ fun p_100 =>
            Expr.let_ ⟨OpCode.and i32, (Arg.var p_100.fst, Arg.imm 1, ())⟩ fun p_101 =>
            Expr.let_ ⟨OpCode.cmp CmpOp.ne i32, (Arg.var p.fst, Arg.var p_101.fst, ())⟩ fun p =>
            Expr.jnz (Arg.var p.fst) (Expr.ret (Arg.imm false, ()))
              (Expr.let_ ⟨OpCode.shl i32, (Arg.imm 1, Arg.var p_94.fst, ())⟩ fun p =>
              Expr.let_ ⟨OpCode.or i32, (Arg.var seen32, Arg.var p.fst, ())⟩ fun p =>
              Expr.jump outJ (Arg.var p.fst, Arg.imm true, Arg.var p_94.fst, ())))
            (Expr.let_ ⟨OpCode.zext 32 64, (Arg.var p_94.fst, ())⟩ fun p =>
            Expr.let_ ⟨OpCode.add i64, (Arg.var p.fst, Arg.imm 1, ())⟩ fun p =>
            Expr.let_ ⟨OpCode.trunc 64 32, (Arg.var p.fst, ())⟩ fun p =>
            Expr.jump Js_4.fst (Arg.var p.fst, ())))
          (Expr.jump outJ (Arg.var seen32, Arg.imm false, Arg.var p_94.fst, ())))
      Blocks.nil)
    fun Js => Expr.jump Js.fst (Arg.imm 0, ())

private theorem vg_cev_match_var_wp {Γ : Env} (hSat : Γ.Sat xorGaussSpecs)
    {c : FullCfg} {F0 : Std.Sat.CNF Nat} {F_cur : List (List Nat)} {ext : List (BitVec 64)}
    {s : FullState} {wmem wmem_c : List UInt8} {memBase recAddr : BitVec 64}
    {baseOff gmOff nBase b : Nat} {R : Mem 64 → Prop} {ml : Mem 64}
    {k32 mask32 lit32 v32 seen32 : BitVec 32} {outJ : Cont [i32, Ty.bool, i32]}
    {Q : Post [Ty.bool]} {X : XPost}
    (hInv : FullM6HdrInvW c F0 F_cur ext s)
    (hwclen : wmem_c.length = wmem.length)
    (hEqLt : ∀ k < gmOff, wmem_c[k]? = wmem[k]?)
    (hGmBound : baseOff + 32 * nBase ≤ gmOff)
    (hGmCap : gmOff ≤ wmem.length) (hw64 : wmem_c.length < 2 ^ 64)
    (hbLt : b < nBase) (hkLe5 : baseRecK wmem baseOff b ≤ 5)
    (hRecAddr : recAddr = BitVec.ofNat 64 (baseOff + 32 * b))
    (hkEq : k32 = BitVec.ofNat 32 (baseRecK wmem baseOff b))
    (hvEq : v32 = lit32 >>> 1#32)
    (hm_c : (FullM6HdrMem c ext s ⋆ wasmMemBytes memBase wmem_c ⋆ R) ml)
    (hFail : Q (false, ()) ml)
    (hOut : ∀ newSeen (found : Bool) tOut,
      (found = true →
        lit32.toNat ∈ Vibesat.Ref.xorMaskClause (baseRecVars wmem baseOff b) mask32.toNat) →
      outJ (newSeen, found, tOut, ()) ml) :
    wp Γ Q X (vgCevMatchVarExpr memBase recAddr k32 mask32 lit32 v32 seen32 outJ) ml := by
  subst hRecAddr; subst hkEq; subst hvEq
  let k := baseRecK wmem baseOff b
  let Inv : Tup Val [i32] → Mem 64 → Prop := fun xs m_t =>
    m_t = ml ∧ xs.fst.toNat ≤ k
  let μ : Tup Val [i32] → Mem 64 → Nat := fun xs _ => k - xs.fst.toNat
  dsimp only [vgCevMatchVarExpr]
  apply wp_loop_inv Inv μ
  · intro J hJ
    c0_hfast_nogrp
    exact hJ (0#32, ()) ml ⟨rfl, Nat.zero_le _⟩
  · intro J ⟨t32, ⟨⟩⟩ m_t hTInv hTRec
    rcases hTInv with ⟨rfl, htLe⟩
    dsimp only at htLe ⊢
    c0_hfast_nogrp
    · have htLt : t32.toNat < k := by
        dsimp only [k]
        rw [Nat.mod_eq_of_lt (by omega : baseRecK wmem baseOff b < 2 ^ 32)] at hc
        exact hc
      have hRec64 : baseOff + 32 * b + 12 + 4 * t32.toNat + 4 ≤ wmem_c.length := by omega
      have hOffT :
          (BitVec.ofNat 64 (baseOff + 32 * b) + 12 + BitVec.setWidth 64 t32 * 4, ()).fst.toNat =
          baseOff + 32 * b + 12 + 4 * t32.toNat := by
        dsimp only
        have hBase64 : (BitVec.ofNat 64 (baseOff + 32 * b)).toNat = baseOff + 32 * b := by
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt]; omega
        have ht32 : t32.toNat < 2 ^ 32 := BitVec.isLt _
        have h12 : (12 : BitVec 64).toNat = 12 := rfl
        have h4 : (4 : BitVec 64).toNat = 4 := rfl
        rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_setWidth,
          hBase64, h12, h4, Nat.mod_eq_of_lt (by omega : t32.toNat < 2 ^ 64),
          Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
          Nat.mod_eq_of_lt (by omega)]
        omega
      apply XorGaussWp1.vg_rd32_call (XorGaussWp0.has_vg_rd32 hSat) hInv hm_c
        (by rw [hOffT]; exact hRec64) hw64
      rw [hOffT]
      have hRdEq : rdU32At wmem_c (baseOff + 32 * b + 12 + 4 * t32.toNat) =
          rdU32At wmem (baseOff + 32 * b + 12 + 4 * t32.toNat) :=
        XorGaussWp1.rdU32At_eq_of_lt_pub hEqLt (by omega)
      rw [hRdEq]
      generalize hbvEq : rdU32At wmem (baseOff + 32 * b + 12 + 4 * t32.toNat) = bv
      c0_hfast_nogrp
      · exact hFail
      · rename_i _ hVarEq
        apply hOut _ true t32
        intro _
        exact mem_xorMaskClause_of_eq hkLe5 htLt (by rw [hbvEq]; exact hVarEq.symm) hc
      · have htInc : BitVec.setWidth 32 (BitVec.setWidth 64 t32 + 1) =
            BitVec.ofNat 32 (t32.toNat + 1) := by
          apply BitVec.eq_of_toNat_eq
          have ht32 : t32.toNat < 2 ^ 32 := BitVec.isLt _
          have h1 : (1 : BitVec 64).toNat = 1 := rfl
          rw [BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_setWidth, h1,
            Nat.mod_eq_of_lt (by omega : t32.toNat < 2 ^ 64),
            Nat.mod_eq_of_lt (by omega : t32.toNat + 1 < 2 ^ 64),
            BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : t32.toNat + 1 < 2 ^ 32)]
        rw [htInc]
        apply hTRec (BitVec.ofNat 32 (t32.toNat + 1), ()) m_t
        · dsimp only [μ]; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
        · exact ⟨rfl, by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega⟩
    · apply hOut seen32 false t32
      intro hf; cases hf

private def vgCevScanLitsExpr (hPtr memBase pArena pVals curVars64 recAddr nCev64
    cref64 i64v : Val i64) (sz32 k32 mask32 targetCref32 : Val i32)
    (outerJ : Cont [i64, i64, i32]) : Expr Val Cont [Ty.bool] :=
  Expr.group (sig := [[i32, i32]])
    (fun Js_3 => Blocks.cons
      (fun p_74 =>
        Expr.let_ ⟨OpCode.cmp CmpOp.ult i32, (Arg.var p_74.snd.fst, Arg.var sz32, ())⟩
          fun p_75 =>
        Expr.jnz (Arg.var p_75.fst)
          (Expr.let_ ⟨OpCode.add i64, (Arg.var cref64, Arg.imm 3, ())⟩ fun p_76 =>
          Expr.let_ ⟨OpCode.zext 32 64, (Arg.var p_74.snd.fst, ())⟩ fun p_77 =>
          Expr.let_ ⟨OpCode.add i64, (Arg.var p_76.fst, Arg.var p_77.fst, ())⟩ fun p_78 =>
          Expr.let_ ⟨OpCode.mul i64, (Arg.var p_78.fst, Arg.imm 4, ())⟩ fun p_79 =>
          Expr.let_ ⟨OpCode.add i64, (Arg.var pArena, Arg.var p_79.fst, ())⟩ fun p_80 =>
          Expr.load i32 (Arg.var p_80.fst) fun ld_8 =>
          Expr.let_ ⟨OpCode.lshr i32, (Arg.var ld_8, Arg.imm 1, ())⟩ fun p_81 =>
          Expr.let_ ⟨OpCode.zext 32 64, (Arg.var p_81.fst, ())⟩ fun p_82 =>
          Expr.let_ ⟨OpCode.cmp CmpOp.uge i64, (Arg.var p_82.fst, Arg.var curVars64, ())⟩
            fun p_83 =>
          Expr.jnz (Arg.var p_83.fst) (Expr.ret (Arg.imm false, ()))
            (Expr.let_ ⟨OpCode.zext 32 64, (Arg.var ld_8, ())⟩ fun p_84 =>
            Expr.let_ ⟨OpCode.add i64, (Arg.var pVals, Arg.var p_84.fst, ())⟩ fun p_85 =>
            Expr.load i8 (Arg.var p_85.fst) fun ld =>
            Expr.let_ ⟨OpCode.trunc 32 8, (Arg.imm 0, ())⟩ fun p_86 =>
            Expr.let_ ⟨OpCode.sext 8 32, (Arg.var ld, ())⟩ fun p_87 =>
            Expr.let_ ⟨OpCode.sext 8 32, (Arg.var p_86.fst, ())⟩ fun p_88 =>
            Expr.let_ ⟨OpCode.cmp CmpOp.sgt i32, (Arg.var p_87.fst, Arg.var p_88.fst, ())⟩
              fun p_89 =>
            Expr.jnz (Arg.var p_89.fst) (Expr.ret (Arg.imm false, ()))
              (Expr.group (sig := [[i32]])
                (fun Js => Blocks.cons
                  (fun p =>
                    Expr.let_ ⟨OpCode.zext 32 64, (Arg.var p_74.snd.fst, ())⟩ fun p_90 =>
                    Expr.let_ ⟨OpCode.add i64, (Arg.var p_90.fst, Arg.imm 1, ())⟩ fun p_91 =>
                    Expr.let_ ⟨OpCode.trunc 64 32, (Arg.var p_91.fst, ())⟩ fun p_92 =>
                    Expr.jump Js_3.fst (Arg.var p.fst, Arg.var p_92.fst, ()))
                  Blocks.nil)
                fun Js =>
                Expr.let_ ⟨OpCode.trunc 32 8, (Arg.imm 0, ())⟩ fun p_90 =>
                Expr.let_ ⟨OpCode.sext 8 32, (Arg.var ld, ())⟩ fun p_91 =>
                Expr.let_ ⟨OpCode.sext 8 32, (Arg.var p_90.fst, ())⟩ fun p_92 =>
                Expr.let_ ⟨OpCode.cmp CmpOp.eq i32, (Arg.var p_91.fst, Arg.var p_92.fst, ())⟩
                  fun p_93 =>
                Expr.jnz (Arg.var p_93.fst)
                  (Expr.group (sig := [[i32, Ty.bool, i32]])
                    (fun Js_4 => Blocks.cons
                      (fun p =>
                        Expr.jnz (Arg.var p.snd.fst)
                          (Expr.jump Js.fst (Arg.var p.fst, ()))
                          (Expr.ret (Arg.imm false, ())))
                      Blocks.nil)
                    fun Js_4 =>
                    vgCevMatchVarExpr memBase recAddr k32 mask32 ld_8 p_81.fst p_74.fst
                      Js_4.fst)
                  (Expr.jump Js.fst (Arg.var p_74.fst, ())))))
          (Expr.let_ ⟨OpCode.shl i32, (Arg.imm 1, Arg.var k32, ())⟩ fun p_76 =>
          Expr.let_ ⟨OpCode.sub i32, (Arg.var p_76.fst, Arg.imm 1, ())⟩ fun p_77 =>
          Expr.let_ ⟨OpCode.cmp CmpOp.ne i32, (Arg.var p_74.fst, Arg.var p_77.fst, ())⟩
            fun p_78 =>
          Expr.jnz (Arg.var p_78.fst) (Expr.ret (Arg.imm false, ()))
            (Expr.let_ ⟨OpCode.add i64, (Arg.var i64v, Arg.imm 1, ())⟩ fun p_79 =>
            Expr.let_ ⟨OpCode.trunc 64 32, (Arg.var cref64, ())⟩ fun p_80 =>
            Expr.call (as := [i64, i32]) (bs := [i32]) "kissat_arena_next"
              (Arg.var hPtr, Arg.var p_80.fst, ()) fun p =>
            Expr.let_ ⟨OpCode.zext 32 64, (Arg.var p.fst, ())⟩ fun p =>
            Expr.let_ ⟨OpCode.cmp CmpOp.ule i64, (Arg.var p.fst, Arg.var cref64, ())⟩
              fun p_81 =>
            Expr.jnz (Arg.var p_81.fst)
              (Expr.let_ ⟨OpCode.cmp CmpOp.ult i64, (Arg.var p_79.fst, Arg.var nCev64, ())⟩
                fun p_82 =>
                Expr.jnz (Arg.var p_82.fst) (Expr.ret (Arg.imm false, ()))
                  (Expr.jump outerJ
                    (Arg.var p.fst, Arg.var p_79.fst, Arg.var targetCref32, ())))
              (Expr.jump outerJ (Arg.var p.fst, Arg.var p_79.fst, Arg.var targetCref32, ())))))
      Blocks.nil)
    fun Js => Expr.jump Js.fst (Arg.imm 0, Arg.imm 0, ())

private theorem vg_cev_scan_lits_wp {Γ : Env} (hDeps : Γ.Sat xorGaussDeps)
    (hSat : Γ.Sat xorGaussSpecs) {c : FullCfg} {F0 : Std.Sat.CNF Nat}
    {F_cur : List (List Nat)} {ext : List (BitVec 64)} {s : FullState}
    {wmem wmem_c : List UInt8} {memBase recAddr : BitVec 64}
    {baseOff gmOff nBase b : Nat} {R : Mem 64 → Prop} {ml : Mem 64}
    {cref64 i64v : BitVec 64} {sz32 k32 mask32 targetCref32 : BitVec 32} {nCev : Nat}
    {outerJ : Cont [i64, i64, i32]} {Q : Post [Ty.bool]} {X : XPost}
    (hInv : FullM6HdrInvW c F0 F_cur ext s) (hLvl : s.core.cur_level = 0)
    (hwclen : wmem_c.length = wmem.length)
    (hEqLt : ∀ k < gmOff, wmem_c[k]? = wmem[k]?)
    (hGmBound : baseOff + 32 * nBase ≤ gmOff)
    (hGmCap : gmOff ≤ wmem.length) (hw64 : wmem_c.length < 2 ^ 64)
    (hArenaCap : s.core.arena_len < 2 ^ 29) (hCurVarsCap : s.core.cur_vars < 2 ^ 29)
    (hArenaArr : s.core.arena_len ≤ s.core.arena.length)
    (hbLt : b < nBase) (hkLe5 : baseRecK wmem baseOff b ≤ 5)
    (hRecAddr : recAddr = BitVec.ofNat 64 (baseOff + 32 * b))
    (hkEq : k32 = BitVec.ofNat 32 (baseRecK wmem baseOff b))
    (hCrefInRefs : cref64.toNat ∈ fullArenaClauseRefsCore s.core)
    (hNotGarb : fullArenaClauseGarbCore s.core cref64.toNat = false)
    (hSzEq : sz32.toNat = fullArenaClauseSizeCore s.core cref64.toNat)
    (hCrefSzBound : cref64.toNat + 3 + sz32.toNat ≤ s.core.arena_len)
    (hm_c : (FullM6HdrMem c ext s ⋆ wasmMemBytes memBase wmem_c ⋆ R) ml)
    (hFail : Q (false, ()) ml)
    (hEntailsToSound :
      (Kissat.Ref.cnfOfClauses F_cur).EntailsClause
        (Kissat.Ref.cnfClause
          (Vibesat.Ref.xorMaskClause (baseRecVars wmem baseOff b) mask32.toNat)) →
      GotMaskSound wmem_c baseOff gmOff nBase F_cur)
    (hOuter : GotMaskSound wmem_c baseOff gmOff nBase F_cur →
      ∀ nxt : Nat, nxt = fullArenaNextOff s.core.arena s.core.arena_len cref64.toNat →
        nxt ≤ s.core.arena_len → cref64.toNat < nxt →
        outerJ (BitVec.setWidth 64 (BitVec.ofNat 32 nxt), i64v + 1#64, targetCref32, ()) ml) :
    wp Γ Q X (vgCevScanLitsExpr c.hdr memBase c.pArena c.pVals
      (BitVec.ofNat 64 s.core.cur_vars) recAddr (BitVec.ofNat 64 nCev) cref64 i64v
      sz32 k32 mask32 targetCref32 outerJ) ml := by
  let sz := sz32.toNat
  let lits := fullArenaClauseLitsCore s.core cref64.toNat
  have hValsLen : s.core.vals.length = 2 * c.max_vars := hInv.sparseW.1.core_ok.vals_len
  have hCurVarsLe : s.core.cur_vars ≤ c.max_vars := hInv.sparseW.1.core_ok.cur_vars_le
  have hLitsLen : lits.length = sz := by
    dsimp only [lits, fullArenaClauseLitsCore, sz]
    rw [List.length_map, List.length_take, List.length_drop, ← hSzEq]
    omega
  let Inv : Tup Val [i32, i32] → Mem 64 → Prop := fun xs mj =>
    mj = ml ∧ xs.snd.fst.toNat ≤ sz ∧
    ∀ r < xs.snd.fst.toNat,
      lits[r]?.getD 0 < 2 * s.core.cur_vars ∧
      (s.core.vals[lits[r]?.getD 0]?.getD 0#8 = 255#8 ∨
        lits[r]?.getD 0 ∈ Vibesat.Ref.xorMaskClause (baseRecVars wmem baseOff b) mask32.toNat)
  let μ : Tup Val [i32, i32] → Mem 64 → Nat := fun xs _ => sz - xs.snd.fst.toNat
  dsimp only [vgCevScanLitsExpr]
  apply wp_loop_inv Inv μ
  · intro J hJ
    c0_hfast_nogrp
    exact hJ (0#32, 0#32, ()) ml ⟨rfl, Nat.zero_le _, fun _ h0 => absurd h0 (Nat.not_lt_zero _)⟩
  · intro J ⟨seen32, j32, ⟨⟩⟩ mj hJInv hJRec
    rcases hJInv with ⟨rfl, hjLe, hjOk⟩
    dsimp only at hjLe hjOk ⊢
    c0_hfast_nogrp
    · have hjLt : j32.toNat < sz := hc
      clear hc
      have hIdxArena : cref64.toNat + 3 + j32.toNat < s.core.arena.length := by omega
      have hArenaAddr :
          c.pArena + ((cref64 + 3 + BitVec.setWidth 64 j32) * 4, ()).fst =
          c.pArena + BitVec.ofNat 64 (4 * (cref64.toNat + 3 + j32.toNat)) := by
        dsimp only; congr 1; apply BitVec.eq_of_toNat_eq
        have hj32 : j32.toNat < 2 ^ 32 := BitVec.isLt _
        have hCrefLt : cref64.toNat ≤ s.core.arena_len := by omega
        have h3 : (3 : BitVec 64).toNat = 3 := rfl
        have h4 : (4 : BitVec 64).toNat = 4 := rfl
        rw [BitVec.toNat_mul, BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_setWidth,
          h3, h4, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega : j32.toNat < 2 ^ 64),
          Nat.mod_eq_of_lt (by omega : cref64.toNat + 3 < 2 ^ 64),
          Nat.mod_eq_of_lt (by omega : cref64.toNat + 3 + j32.toNat < 2 ^ 64),
          Nat.mod_eq_of_lt (by omega),
          Nat.mod_eq_of_lt (by omega)]
        omega
      have hLoadLit :
          loadVal mj i32 (c.pArena + ((cref64 + 3 + BitVec.setWidth 64 j32) * 4, ()).fst) =
          some s.core.arena[cref64.toNat + 3 + j32.toNat] := by
        rw [hArenaAddr]; exact load_full_arena_hdr hIdxArena hm_c
      rw [wp_load]; refine ⟨_, hLoadLit, ?_⟩
      generalize hlitEq : s.core.arena[cref64.toNat + 3 + j32.toNat] = lit32
      c0_hfast_nogrp
      · exact hFail
      · have hvLt : (lit32 >>> 1#32).toNat < s.core.cur_vars := by
          have hVarNotGe := hc
          have hdiv : (lit32 >>> 1#32).toNat = lit32.toNat / 2 := by
            simp [Nat.shiftRight_eq_div_pow]
          rw [Nat.mod_eq_of_lt (by omega : s.core.cur_vars < 2 ^ 64)] at hVarNotGe
          have hpow : (2 ^ 1 : Nat) = 2 := rfl
          rw [hpow] at hVarNotGe
          omega
        clear hc
        have hLitLt2V : lit32.toNat < 2 * s.core.cur_vars := by
          have hdiv : (lit32 >>> 1#32).toNat = lit32.toNat / 2 := by
            simp [Nat.shiftRight_eq_div_pow]
          omega
        have hIdxVals : lit32.toNat < s.core.vals.length := by omega
        have hValsAddr : c.pVals + BitVec.setWidth 64 lit32 =
            c.pVals + BitVec.ofNat 64 lit32.toNat := by
          congr 1; apply BitVec.eq_of_toNat_eq
          have hl32 : lit32.toNat < 2 ^ 32 := BitVec.isLt _
          rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (by omega : lit32.toNat < 2 ^ 64)]
        have hLoadVal : loadVal mj i8 (c.pVals + BitVec.setWidth 64 lit32) =
            some s.core.vals[lit32.toNat] := by
          rw [hValsAddr]; exact load_full_vals_hdr hIdxVals hm_c
        rw [wp_load]; refine ⟨_, hLoadVal, ?_⟩
        c0_hfast_nogrp
        · exact hFail
        · have hNotSgt := hc; clear hc
          have hLitAtJ : lits[j32.toNat]?.getD 0 = lit32.toNat := by
            dsimp only [lits, fullArenaClauseLitsCore]
            have hjSz32 : j32.toNat < sz32.toNat := hjLt
            rw [← hSzEq, List.getElem?_map, List.getElem?_take,
              List.getElem?_drop, List.getElem?_eq_getElem hIdxArena]
            simp [hjSz32]
            exact congrArg BitVec.toNat hlitEq
          apply wp_join_group
            (fun _ m_next => m_next = mj ∧
              (s.core.vals[lit32.toNat]?.getD 0#8 = 255#8 ∨
                lit32.toNat ∈ Vibesat.Ref.xorMaskClause
                  (baseRecVars wmem baseOff b) mask32.toNat))
          · intro _ ⟨newSeen, ⟨⟩⟩ m_next ⟨hmEq, hLitNext⟩
            subst hmEq
            c0_hfast_nogrp
            have hj1 : BitVec.setWidth 32 (BitVec.setWidth 64 j32 + 1) =
                BitVec.ofNat 32 (j32.toNat + 1) := by
              apply BitVec.eq_of_toNat_eq
              have hj32 : j32.toNat < 2 ^ 32 := BitVec.isLt _
              have h1 : (1 : BitVec 64).toNat = 1 := rfl
              rw [BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_setWidth, h1,
                Nat.mod_eq_of_lt (by omega : j32.toNat < 2 ^ 64),
                Nat.mod_eq_of_lt (by omega : j32.toNat + 1 < 2 ^ 64),
                BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : j32.toNat + 1 < 2 ^ 32)]
            rw [hj1]
            apply hJRec (newSeen, BitVec.ofNat 32 (j32.toNat + 1), ()) m_next
            · dsimp only [μ]; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
            · refine ⟨rfl, by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega, ?_⟩
              intro r hr
              have hr' : r < j32.toNat + 1 := by
                rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at hr; exact hr
              by_cases hrj : r = j32.toNat
              · subst hrj; rw [hLitAtJ]; exact ⟨hLitLt2V, hLitNext⟩
              · exact hjOk r (by omega)
          · intro Jnext hJnext
            c0_hfast_nogrp
            · clear hc
              apply wp_join_group (ts := [i32, Ty.bool, i32])
                (fun p m_j4 => m_j4 = mj ∧ (p.snd.fst = true →
                  lit32.toNat ∈ Vibesat.Ref.xorMaskClause
                    (baseRecVars wmem baseOff b) mask32.toNat))
              · intro _ ⟨ns, found, tOut, ⟨⟩⟩ m_j4 ⟨hmEq, hFound⟩
                subst hmEq
                dsimp only at hFound ⊢
                c0_hfast_nogrp
                · exact hJnext (ns, ()) m_j4 ⟨rfl, Or.inr (hFound hc)⟩
                · exact hFail
              · intro J4 hJ4
                exact vg_cev_match_var_wp hSat hInv hwclen hEqLt hGmBound hGmCap hw64
                  hbLt hkLe5 hRecAddr hkEq rfl hm_c hFail
                  (fun ns found tOut hf => hJ4 (ns, found, tOut, ()) mj ⟨rfl, hf⟩)
            · have hValNeZero := hc; clear hc
              have h255 : s.core.vals[lit32.toNat]?.getD 0#8 = 255#8 := by
                rcases hInv.sparseW.2.1.vals_domain lit32.toNat hLitLt2V with h0 | h1 | h255
                · exfalso; apply hValNeZero
                  rw [List.getElem?_eq_getElem hIdxVals, Option.getD_some] at h0
                  rw [h0]; decide
                · exfalso
                  rw [List.getElem?_eq_getElem hIdxVals, Option.getD_some] at h1
                  have h1s :
                      (BitVec.ofNat 32 0).slt (BitVec.signExtend 32 (1#8 : BitVec 8)) = true :=
                    by decide
                  rw [h1, h1s] at hNotSgt; cases hNotSgt
                · exact h255
              exact hJnext (seen32, ()) mj ⟨rfl, Or.inl h255⟩
    · exact hFail
    · have hjEqSz : j32.toNat = sz := by omega
      have hAllLits : ∀ l ∈ lits, l < 2 * s.core.cur_vars ∧
          (s.core.vals[l]?.getD 0#8 = 255#8 ∨
            l ∈ Vibesat.Ref.xorMaskClause (baseRecVars wmem baseOff b) mask32.toNat) := by
        intro l hl
        obtain ⟨r, hr, rfl⟩ := List.mem_iff_getElem.mp hl
        have hrSz : r < j32.toNat := by omega
        have okr := hjOk r hrSz
        rw [List.getElem?_eq_getElem hr, Option.getD_some] at okr
        exact okr
      have hArenaEnt := hInv.sparseW.2.1.arena.entails cref64.toNat hCrefInRefs hNotGarb
      have hXorEnt := entailsClause_filter_vals_false hInv.sparseW.2.1 hLvl hArenaEnt hAllLits
      have hSound1 := hEntailsToSound hXorEnt
      have hCrefTrunc : cref64.setWidth 32 = BitVec.ofNat 32 cref64.toNat := by
        apply BitVec.eq_of_toNat_eq; simp
      have hTruncNat : (BitVec.ofNat 32 cref64.toNat).toNat = cref64.toNat := by
        have : cref64.toNat ≤ s.core.arena_len := by omega
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : cref64.toNat < 2 ^ 32)]
      apply vg_full_arena_next_step
        (Kissat.Proof.Arena.Spec.has_kissat_arena_next
          (XorGaussWp0.deps_sat_arena hDeps)) hInv hm_c
      dsimp only; rw [hCrefTrunc, hTruncNat]
      have hNxt := fullArenaClauseRefsCore_next hInv.sparseW.2.1.arena hCrefInRefs
      have hNxt32 : (BitVec.setWidth 64
          (BitVec.ofNat 32 (fullArenaNextOff s.core.arena s.core.arena_len cref64.toNat))).toNat =
          fullArenaNextOff s.core.arena s.core.arena_len cref64.toNat := by
        rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt
            (by omega : fullArenaNextOff s.core.arena s.core.arena_len cref64.toNat < 2 ^ 32),
          Nat.mod_eq_of_lt
            (by omega : fullArenaNextOff s.core.arena s.core.arena_len cref64.toNat < 2 ^ 64)]
      c0_hfast_nogrp
      · exfalso
        have hNxtLe := hc
        omega
      · simpa using hOuter hSound1 _ rfl hNxt.2.1 hNxt.1
      · simpa using hOuter hSound1 _ rfl hNxt.2.1 hNxt.1

private theorem bv64_add_nat_toNat {a k : BitVec 64} {n : Nat} (hk : k.toNat = n)
    (hs : a.toNat + n < 2 ^ 64) : (a + k).toNat = a.toNat + n := by
  rw [BitVec.toNat_add, hk, Nat.mod_eq_of_lt hs]

private theorem bv64_add_ofNat_toNat {a : BitVec 64} {k : Nat} (hk : k < 2 ^ 64)
    (hs : a.toNat + k < 2 ^ 64) : (a + BitVec.ofNat 64 k).toNat = a.toNat + k :=
  bv64_add_nat_toNat (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk]) hs

private theorem bv32_and_524288_eq_zero {x : BitVec 32}
    (h : x &&& (524288#32 ||| 4194304#32) = 0#32) : x &&& 524288#32 = 0#32 := by
  have h1 := congrArg (· &&& 524288#32) h
  have hm : (524288#32 ||| 4194304#32) &&& 524288#32 = 524288#32 := by decide
  rw [BitVec.and_assoc, hm] at h1
  simpa using h1

private theorem bv64_nxt_toNat {nxt : Nat} (h : nxt < 2 ^ 32) :
    (BitVec.setWidth 64 (BitVec.ofNat 32 nxt)).toNat = nxt := by
  rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h, Nat.mod_eq_of_lt (by omega)]

private theorem bv64_pArena_off {pArena cref64 : BitVec 64} {k : Nat} (hk : k < 2 ^ 64)
    (hs : (cref64.toNat + k) * 4 < 2 ^ 64) :
    pArena + (cref64 + BitVec.ofNat 64 k) * 4 =
      pArena + BitVec.ofNat 64 (4 * (cref64.toNat + k)) := by
  congr 1; apply BitVec.eq_of_toNat_eq
  have h4 : (4 : BitVec 64).toNat = 4 := rfl
  rw [BitVec.toNat_mul, bv64_add_ofNat_toNat hk (by omega), h4, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt hs, Nat.mod_eq_of_lt (by omega)]; omega

private theorem baseRec_frame_eq {wmem wmem_c : List UInt8} {baseOff gmOff b0 : Nat}
    (hEqLt : ∀ k < gmOff, wmem_c[k]? = wmem[k]?) (hb : baseOff + 32 * b0 + 32 ≤ gmOff)
    (hk5 : baseRecK wmem baseOff b0 ≤ 5) :
    baseRecKind wmem_c baseOff b0 = baseRecKind wmem baseOff b0 ∧
    baseRecK wmem_c baseOff b0 = baseRecK wmem baseOff b0 ∧
    baseRecRhs wmem_c baseOff b0 = baseRecRhs wmem baseOff b0 ∧
    baseRecVars wmem_c baseOff b0 = baseRecVars wmem baseOff b0 := by
  have hknd : baseRecKind wmem_c baseOff b0 = baseRecKind wmem baseOff b0 := by
    dsimp only [baseRecKind]; rw [XorGaussWp1.rdU8_eq_of_lt_pub hEqLt (by omega)]
  have hkk : baseRecK wmem_c baseOff b0 = baseRecK wmem baseOff b0 := by
    dsimp only [baseRecK]; rw [XorGaussWp1.rdU8_eq_of_lt_pub hEqLt (by omega)]
  have hrhs : baseRecRhs wmem_c baseOff b0 = baseRecRhs wmem baseOff b0 := by
    dsimp only [baseRecRhs]; rw [XorGaussWp1.rdU8_eq_of_lt_pub hEqLt (by omega)]
  have hvars : baseRecVars wmem_c baseOff b0 = baseRecVars wmem baseOff b0 := by
    dsimp only [baseRecVars]; dsimp only [baseRecK] at hkk hk5; rw [hkk]
    apply List.map_congr_left; intro t ht; rw [List.mem_range] at ht
    rw [XorGaussWp1.rdU32At_eq_of_lt_pub hEqLt (by omega)]
  exact ⟨hknd, hkk, hrhs, hvars⟩

private def vgCevVerifyRecExpr (hPtr memBase baseOff64 gotMaskAddr pArena pVals curVars64
    arenaLen64 nBase64 cevAddr64 cref64 i64v nCev64 : Val i64)
    (targetCref32 : Val i32) (outerJ : Cont [i64, i64, i32]) : Expr Val Cont [Ty.bool] :=
  Expr.let_ ⟨OpCode.mul i64, (Arg.var cref64, Arg.imm 4, ())⟩ fun p_27 =>
  Expr.let_ ⟨OpCode.add i64, (Arg.var pArena, Arg.var p_27.fst, ())⟩ fun p_28 =>
  Expr.load i32 (Arg.var p_28.fst) fun ld_4 =>
  Expr.let_ ⟨OpCode.add i64, (Arg.var cref64, Arg.imm 2, ())⟩ fun p_29 =>
  Expr.let_ ⟨OpCode.mul i64, (Arg.var p_29.fst, Arg.imm 4, ())⟩ fun p_30 =>
  Expr.let_ ⟨OpCode.add i64, (Arg.var pArena, Arg.var p_30.fst, ())⟩ fun p_31 =>
  Expr.load i32 (Arg.var p_31.fst) fun ld_5 =>
  Expr.let_ ⟨OpCode.or i32, (Arg.imm 524288, Arg.imm 4194304, ())⟩ fun p_32 =>
  Expr.let_ ⟨OpCode.and i32, (Arg.var ld_4, Arg.var p_32.fst, ())⟩ fun p_33 =>
  Expr.let_ ⟨OpCode.cmp CmpOp.ne i32, (Arg.var p_33.fst, Arg.imm 0, ())⟩ fun p_34 =>
  Expr.jnz (Arg.var p_34.fst) (Expr.ret (Arg.imm false, ()))
    (Expr.let_ ⟨OpCode.cmp CmpOp.ult i32, (Arg.var ld_5, Arg.imm 2, ())⟩ fun p_35 =>
    Expr.jnz (Arg.var p_35.fst) (Expr.ret (Arg.imm false, ()))
      (Expr.let_ ⟨OpCode.add i64, (Arg.var cref64, Arg.imm 3, ())⟩ fun p_36 =>
      Expr.let_ ⟨OpCode.zext 32 64, (Arg.var ld_5, ())⟩ fun p_37 =>
      Expr.let_ ⟨OpCode.add i64, (Arg.var p_36.fst, Arg.var p_37.fst, ())⟩ fun p_38 =>
      Expr.let_ ⟨OpCode.cmp CmpOp.ugt i64, (Arg.var p_38.fst, Arg.var arenaLen64, ())⟩ fun p_39 =>
      Expr.jnz (Arg.var p_39.fst) (Expr.ret (Arg.imm false, ()))
        (Expr.let_ ⟨OpCode.add i64, (Arg.var cevAddr64, Arg.imm 4, ())⟩ fun p_40 =>
        Expr.call (as := [i64, i64]) (bs := [i32]) "vg_rd32"
          (Arg.var memBase, Arg.var p_40.fst, ()) fun p_41 =>
        Expr.let_ ⟨OpCode.add i64, (Arg.var cevAddr64, Arg.imm 8, ())⟩ fun p_42 =>
        Expr.call (as := [i64, i64]) (bs := [i32]) "vg_rd16"
          (Arg.var memBase, Arg.var p_42.fst, ()) fun p_43 =>
        Expr.let_ ⟨OpCode.zext 32 64, (Arg.var p_41.fst, ())⟩ fun p_44 =>
        Expr.let_ ⟨OpCode.cmp CmpOp.uge i64, (Arg.var p_44.fst, Arg.var nBase64, ())⟩ fun p_45 =>
        Expr.jnz (Arg.var p_45.fst) (Expr.ret (Arg.imm false, ()))
          (Expr.let_ ⟨OpCode.zext 32 64, (Arg.var p_41.fst, ())⟩ fun p_46 =>
          Expr.let_ ⟨OpCode.mul i64, (Arg.var p_46.fst, Arg.imm 32, ())⟩ fun p_47 =>
          Expr.let_ ⟨OpCode.add i64, (Arg.var baseOff64, Arg.var p_47.fst, ())⟩ fun p_48 =>
          Expr.call (as := [i64, i64]) (bs := [i32]) "vg_rd8"
            (Arg.var memBase, Arg.var p_48.fst, ()) fun p_49 =>
          Expr.let_ ⟨OpCode.cmp CmpOp.ne i32, (Arg.var p_49.fst, Arg.imm 3, ())⟩ fun p_50 =>
          Expr.jnz (Arg.var p_50.fst) (Expr.ret (Arg.imm false, ()))
            (Expr.let_ ⟨OpCode.add i64, (Arg.var p_48.fst, Arg.imm 1, ())⟩ fun p_51 =>
            Expr.call (as := [i64, i64]) (bs := [i32]) "vg_rd8"
              (Arg.var memBase, Arg.var p_51.fst, ()) fun p_52 =>
            Expr.let_ ⟨OpCode.add i64, (Arg.var p_48.fst, Arg.imm 2, ())⟩ fun p_53 =>
            Expr.call (as := [i64, i64]) (bs := [i32]) "vg_rd8"
              (Arg.var memBase, Arg.var p_53.fst, ()) fun p_54 =>
            Expr.let_ ⟨OpCode.shl i32, (Arg.imm 1, Arg.var p_52.fst, ())⟩ fun p_55 =>
            Expr.let_ ⟨OpCode.cmp CmpOp.uge i32, (Arg.var p_43.fst, Arg.var p_55.fst, ())⟩
              fun p_56 =>
            Expr.jnz (Arg.var p_56.fst) (Expr.ret (Arg.imm false, ()))
              (Expr.call (as := [i32]) (bs := [i32]) "vg_popcnt32"
                (Arg.var p_43.fst, ()) fun p_57 =>
              Expr.let_ ⟨OpCode.and i32, (Arg.var p_57.fst, Arg.imm 1, ())⟩ fun p_58 =>
              Expr.let_ ⟨OpCode.xor i32, (Arg.var p_54.fst, Arg.imm 1, ())⟩ fun p_59 =>
              Expr.let_ ⟨OpCode.cmp CmpOp.ne i32, (Arg.var p_58.fst, Arg.var p_59.fst, ())⟩
                fun p_60 =>
              Expr.jnz (Arg.var p_60.fst) (Expr.ret (Arg.imm false, ()))
                (Expr.let_ ⟨OpCode.shl i32, (Arg.imm 1, Arg.var p_43.fst, ())⟩ fun p_61 =>
                Expr.let_ ⟨OpCode.zext 32 64, (Arg.var p_41.fst, ())⟩ fun p_62 =>
                Expr.let_ ⟨OpCode.mul i64, (Arg.var p_62.fst, Arg.imm 4, ())⟩ fun p_63 =>
                Expr.let_ ⟨OpCode.add i64, (Arg.var gotMaskAddr, Arg.var p_63.fst, ())⟩
                  fun p_64 =>
                Expr.load i32 (Arg.var p_64.fst) fun ld_6 =>
                Expr.let_ ⟨OpCode.and i32, (Arg.var ld_6, Arg.var p_61.fst, ())⟩ fun p_65 =>
                Expr.let_ ⟨OpCode.cmp CmpOp.ne i32, (Arg.var p_65.fst, Arg.imm 0, ())⟩
                  fun p_66 =>
                Expr.jnz (Arg.var p_66.fst) (Expr.ret (Arg.imm false, ()))
                  (Expr.let_ ⟨OpCode.zext 32 64, (Arg.var p_41.fst, ())⟩ fun p_67 =>
                  Expr.let_ ⟨OpCode.mul i64, (Arg.var p_67.fst, Arg.imm 4, ())⟩ fun p_68 =>
                  Expr.let_ ⟨OpCode.add i64, (Arg.var gotMaskAddr, Arg.var p_68.fst, ())⟩
                    fun p_69 =>
                  Expr.let_ ⟨OpCode.zext 32 64, (Arg.var p_41.fst, ())⟩ fun p_70 =>
                  Expr.let_ ⟨OpCode.mul i64, (Arg.var p_70.fst, Arg.imm 4, ())⟩ fun p_71 =>
                  Expr.let_ ⟨OpCode.add i64, (Arg.var gotMaskAddr, Arg.var p_71.fst, ())⟩
                    fun p_72 =>
                  Expr.load i32 (Arg.var p_72.fst) fun ld_7 =>
                  Expr.let_ ⟨OpCode.or i32, (Arg.var ld_7, Arg.var p_61.fst, ())⟩ fun p_73 =>
                  Expr.store (Arg.var p_73.fst) (Arg.var p_69.fst)
                    (vgCevScanLitsExpr hPtr memBase pArena pVals curVars64 p_48.fst nCev64
                      cref64 i64v ld_5 p_52.fst p_43.fst targetCref32 outerJ)))))))))

private theorem vg_cev_verify_rec_wp {Γ : Env} (hDeps : Γ.Sat xorGaussDeps)
    (hSat : Γ.Sat xorGaussSpecs) {c : FullCfg} {F0 : Std.Sat.CNF Nat}
    {F_cur : List (List Nat)} {ext : List (BitVec 64)} {s : FullState}
    {wmem wmem_c : List UInt8} {memBase outOff gotMaskAddr : BitVec 64}
    {memCap gmOff nBase nCev : Nat} {R : Mem 64 → Prop} {ml : Mem 64}
    {cref64 i64v : BitVec 64} {targetCref32 : BitVec 32} {outerJ : Cont [i64, i64, i32]}
    {Q : Post [Ty.bool]} {X : XPost}
    (hInv : FullM6HdrInvW c F0 F_cur ext s) (hLvl : s.core.cur_level = 0)
    (hwlen : wmem.length = memCap) (hwclen : wmem_c.length = wmem.length)
    (hCap : memCap < 2 ^ 32)
    (hEqLt : ∀ k < gmOff, wmem_c[k]? = wmem[k]?)
    (hEqGe : ∀ k, gmOff + 4 * nBase ≤ k → k < memCap → wmem_c[k]? = wmem[k]?)
    (hGmAddr : gotMaskAddr = memBase + BitVec.ofNat 64 gmOff)
    (hGmBound : vxgCevOff outOff.toNat nBase + 12 * nCev ≤ gmOff)
    (hGmEnd : gmOff + 4 * nBase ≤ memCap)
    (hBaseWf : ∀ b < nBase,
      BaseRecWf wmem (vxgBaseOff outOff.toNat) s.core.cur_vars s.core.vals b)
    (hSound_c : GotMaskSound wmem_c (vxgBaseOff outOff.toNat) gmOff nBase F_cur)
    (hArenaCap : s.core.arena_len < 2 ^ 29) (hCurVarsCap : s.core.cur_vars < 2 ^ 29)
    (hArenaArr : s.core.arena_len ≤ s.core.arena.length)
    (hiLt : i64v.toNat < nCev) (hCref3 : cref64.toNat + 3 ≤ s.core.arena_len)
    (hCrefInRefs : cref64.toNat ∈ fullArenaClauseRefsCore s.core)
    (hm_c : (FullM6HdrMem c ext s ⋆ wasmMemBytes memBase wmem_c ⋆ R) ml)
    (hFail : ∀ (wmem' : List UInt8) (ml' : Mem 64), wmem'.length = wmem.length →
      (∀ k < gmOff, wmem'[k]? = wmem[k]?) →
      (∀ k, gmOff + 4 * nBase ≤ k → k < memCap → wmem'[k]? = wmem[k]?) →
      (FullM6HdrMem c ext s ⋆ wasmMemBytes memBase wmem' ⋆ R) ml' → Q (false, ()) ml')
    (hStep : ∀ (wmem1 : List UInt8) (ml' : Mem 64), wmem1.length = wmem.length →
      (∀ k < gmOff, wmem1[k]? = wmem[k]?) →
      (∀ k, gmOff + 4 * nBase ≤ k → k < memCap → wmem1[k]? = wmem[k]?) →
      GotMaskSound wmem1 (vxgBaseOff outOff.toNat) gmOff nBase F_cur →
      (FullM6HdrMem c ext s ⋆ wasmMemBytes memBase wmem1 ⋆ R) ml' →
      ∀ nxt : Nat, nxt = fullArenaNextOff s.core.arena s.core.arena_len cref64.toNat →
        nxt ≤ s.core.arena_len → cref64.toNat < nxt →
        outerJ (BitVec.setWidth 64 (BitVec.ofNat 32 nxt), i64v + 1#64, targetCref32, ()) ml') :
    wp Γ Q X (vgCevVerifyRecExpr c.hdr memBase (outOff + 32) gotMaskAddr c.pArena c.pVals
      (BitVec.ofNat 64 s.core.cur_vars) (BitVec.ofNat 64 s.core.arena_len)
      (BitVec.ofNat 64 nBase) (BitVec.ofNat 64 (vxgCevOff outOff.toNat nBase + 12 * i64v.toNat))
      cref64 i64v (BitVec.ofNat 64 nCev) targetCref32 outerJ) ml := by
  let baseOff := vxgBaseOff outOff.toNat
  let cevOff := vxgCevOff outOff.toNat nBase
  have hwg64 : wmem_c.length < 2 ^ 64 := by omega
  have hBaseGm : baseOff + 32 * nBase ≤ gmOff := by
    dsimp only [baseOff, vxgBaseOff, vxgCevOff] at hGmBound ⊢; omega
  have hOutBnd : baseOff + 32 * nBase + 12 * nCev + 4 * nBase ≤ wmem.length := by
    dsimp only [baseOff, vxgBaseOff, vxgCevOff] at hGmBound ⊢; omega
  dsimp only [vgCevVerifyRecExpr]; c0_hfast_nogrp
  have hAddrHdr : c.pArena + (cref64 + BitVec.ofNat 64 0) * 4 = c.pArena + cref64 * 4 := by simp
  have hLoadHdr : loadVal ml i32 (c.pArena + cref64 * 4) = some s.core.arena[cref64.toNat] := by
    rw [← hAddrHdr, bv64_pArena_off (by decide) (by omega), Nat.add_zero]
    exact load_full_arena_hdr (by omega) hm_c
  rw [wp_load]; refine ⟨_, hLoadHdr, ?_⟩; c0_hfast_nogrp
  have hLoadSz : loadVal ml i32 (c.pArena + (cref64 + 2) * 4) =
      some s.core.arena[cref64.toNat + 2] := by
    have : c.pArena + (cref64 + 2) * 4 = c.pArena + (cref64 + BitVec.ofNat 64 2) * 4 := rfl
    rw [this, bv64_pArena_off (by decide) (by omega)]; exact load_full_arena_hdr (by omega) hm_c
  rw [wp_load]; refine ⟨_, hLoadSz, ?_⟩
  generalize hSzEq_v : s.core.arena[cref64.toNat + 2] = sz32; c0_hfast_nogrp
  · exact hFail wmem_c ml hwclen hEqLt hEqGe hm_c
  · exact hFail wmem_c ml hwclen hEqLt hEqGe hm_c
  · exact hFail wmem_c ml hwclen hEqLt hEqGe hm_c
  · rename_i hNotGarbFlags hSzNotLt2
    have hCrefSzNotGt := hc; clear hc
    have hNotGarb : fullArenaClauseGarbCore s.core cref64.toNat = false := by
      dsimp only [fullArenaClauseGarbCore, fullArenaHdrCore]
      rw [List.getElem?_eq_getElem (by omega : cref64.toNat < s.core.arena.length),
        Option.getD_some]
      simp [bv32_and_524288_eq_zero hNotGarbFlags]
    have hSzEq : sz32.toNat = fullArenaClauseSizeCore s.core cref64.toNat := by
      dsimp only [fullArenaClauseSizeCore]
      rw [List.getElem?_eq_getElem (by omega : cref64.toNat + 2 < s.core.arena.length),
        Option.getD_some, hSzEq_v]
    have hCrefSzBound : cref64.toNat + 3 + sz32.toNat ≤ s.core.arena_len := by
      have hsz64 : sz32.toNat < 2 ^ 32 := BitVec.isLt _
      have h3 : (3 : BitVec 64).toNat = 3 := rfl
      rw [h3, Nat.mod_eq_of_lt (by omega : s.core.arena_len < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : cref64.toNat + 3 + sz32.toNat < 2 ^ 64)] at hCrefSzNotGt
      omega
    have hCev4 : (BitVec.ofNat 64 (cevOff + 12 * i64v.toNat) + 4 : BitVec 64).toNat =
        cevOff + 12 * i64v.toNat + 4 := by
      dsimp only [cevOff, vxgCevOff] at hGmBound ⊢
      rw [bv64_add_nat_toNat (n := 4) rfl
        (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega),
        BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    apply XorGaussWp1.vg_rd32_call (XorGaussWp0.has_vg_rd32 hSat) hInv hm_c
      (by dsimp only [cevOff, vxgCevOff] at hGmBound hCev4 ⊢; rw [hCev4]; omega) hwg64
    rw [hCev4]
    generalize hb32Eq : rdU32At wmem_c (cevOff + 12 * i64v.toNat + 4) = b32
    have hCev8 : (BitVec.ofNat 64 (cevOff + 12 * i64v.toNat) + 8 : BitVec 64).toNat =
        cevOff + 12 * i64v.toNat + 8 := by
      dsimp only [cevOff, vxgCevOff] at hGmBound ⊢
      rw [bv64_add_nat_toNat (n := 8) rfl
        (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega),
        BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    c0_hfast_nogrp
    apply XorGaussWp1.vg_rd16_step (XorGaussWp0.has_vg_rd16 hSat) hInv hm_c
      (by dsimp only [cevOff, vxgCevOff] at hGmBound hCev8 ⊢; rw [hCev8]; omega) hwg64
    rw [hCev8]; generalize hmaskEq : rdU16At wmem_c (cevOff + 12 * i64v.toNat + 8) = mask32
    c0_hfast_nogrp
    · exact hFail wmem_c ml hwclen hEqLt hEqGe hm_c
    · have hbLt : b32.toNat < nBase := by
        rw [Nat.mod_eq_of_lt (by omega : nBase < 2 ^ 64)] at hc; omega
      clear hc
      have hRecBnd0 : baseOff + 32 * b32.toNat + 32 ≤ gmOff := by
        have : 32 * b32.toNat + 32 ≤ 32 * nBase := by omega
        omega
      have hRecEq : outOff + 32 + BitVec.setWidth 64 b32 * 32 =
          BitVec.ofNat 64 (baseOff + 32 * b32.toNat) := by
        apply BitVec.eq_of_toNat_eq
        have h32 : (32 : BitVec 64).toNat = 32 := rfl
        have hb64 : b32.toNat < 2 ^ 32 := BitVec.isLt _
        dsimp only [baseOff, vxgBaseOff] at hRecBnd0 ⊢
        have hO32 : (outOff + 32 : BitVec 64).toNat = outOff.toNat + 32 :=
          bv64_add_nat_toNat (n := 32) rfl (by omega)
        rw [BitVec.toNat_add, hO32, BitVec.toNat_mul, BitVec.toNat_setWidth, h32,
          Nat.mod_eq_of_lt (by omega : b32.toNat < 2 ^ 64),
          Nat.mod_eq_of_lt (by omega : b32.toNat * 32 < 2 ^ 64),
          Nat.mod_eq_of_lt (by omega), BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
      rw [hRecEq]
      have hRecNat0 : (BitVec.ofNat 64 (baseOff + 32 * b32.toNat)).toNat =
          baseOff + 32 * b32.toNat := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      apply XorGaussWp1.vg_rd8_step (XorGaussWp0.has_vg_rd8 hSat) hInv hm_c
        (by rw [hRecNat0]; omega) hwg64
      rw [hRecNat0]
      generalize hkndEq : BitVec.ofNat 32 (rdU8 wmem_c (baseOff + 32 * b32.toNat)).toNat = knd32
      c0_hfast_nogrp
      · exact hFail wmem_c ml hwclen hEqLt hEqGe hm_c
      · have hkndVal : knd32 = 3#32 := hc; clear hc
        have hkndW : baseRecKind wmem baseOff b32.toNat = 3 := by
          have heq8 :=
            XorGaussWp1.rdU8_eq_of_lt_pub hEqLt (by omega : baseOff + 32 * b32.toNat < gmOff)
          dsimp only [baseRecKind]; rw [← heq8]
          have hto := congrArg BitVec.toNat (hkndEq.trans hkndVal)
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt
            (by have := UInt8.toNat_lt (rdU8 wmem_c (baseOff + 32 * b32.toNat)); omega)] at hto
          exact hto
        have hBW := hBaseWf b32.toNat hbLt
        dsimp only [BaseRecWf] at hBW; rw [hkndW] at hBW
        simp only [show (3 = 1) = False by decide, ↓reduceIte] at hBW
        have hkRange : 2 ≤ baseRecK wmem baseOff b32.toNat ∧
            baseRecK wmem baseOff b32.toNat ≤ 5 := by
          rcases hBW.2.1 with ⟨h2, _⟩ | ⟨_, hk2, hk5⟩; · cases h2
          · exact ⟨hk2, hk5⟩
        have hRecNat1 : (BitVec.ofNat 64 (baseOff + 32 * b32.toNat) + 1 : BitVec 64).toNat =
            baseOff + 32 * b32.toNat + 1 := by
          rw [bv64_add_nat_toNat (n := 1) rfl (by rw [hRecNat0]; omega), hRecNat0]
        apply XorGaussWp1.vg_rd8_step (XorGaussWp0.has_vg_rd8 hSat) hInv hm_c
          (by rw [hRecNat1]; omega) hwg64
        rw [hRecNat1]
        generalize hk8Eq :
          BitVec.ofNat 32 (rdU8 wmem_c (baseOff + 32 * b32.toNat + 1)).toNat = k32
        have hk32Def : k32 = BitVec.ofNat 32 (baseRecK wmem baseOff b32.toNat) := by
          rw [← hk8Eq, XorGaussWp1.rdU8_eq_of_lt_pub hEqLt (by omega)]; rfl
        have hRecNat2 : (BitVec.ofNat 64 (baseOff + 32 * b32.toNat) + 2 : BitVec 64).toNat =
            baseOff + 32 * b32.toNat + 2 := by
          rw [bv64_add_nat_toNat (n := 2) rfl (by rw [hRecNat0]; omega), hRecNat0]
        c0_hfast_nogrp
        apply XorGaussWp1.vg_rd8_step (XorGaussWp0.has_vg_rd8 hSat) hInv hm_c
          (by rw [hRecNat2]; omega) hwg64
        rw [hRecNat2]
        generalize hrhs8Eq :
          BitVec.ofNat 32 (rdU8 wmem_c (baseOff + 32 * b32.toNat + 2)).toNat = rhs32
        have hrhsDef : rhs32.toNat = (baseRecRhs wmem baseOff b32.toNat).toNat := by
          rw [← hrhs8Eq, XorGaussWp1.rdU8_eq_of_lt_pub hEqLt (by omega)]; dsimp only [baseRecRhs]
          simp
        c0_hfast_nogrp
        · exact hFail wmem_c ml hwclen hEqLt hEqGe hm_c
        · have hMaskLt : mask32.toNat < 2 ^ baseRecK wmem baseOff b32.toNat := by
            have hkShift : (1 : BitVec 32).toNat * 2 ^ (k32.toNat % 32) % 2 ^ 32 =
                2 ^ baseRecK wmem baseOff b32.toNat := by
              have h1 : (1 : BitVec 32).toNat = 1 := rfl
              have hle : 2 ^ baseRecK wmem baseOff b32.toNat < 2 ^ 32 :=
                Nat.lt_of_le_of_lt (Nat.pow_le_pow_right (by omega) hkRange.2) (by decide)
              rw [h1, Nat.one_mul, hk32Def, BitVec.toNat_ofNat,
                Nat.mod_eq_of_lt (by omega : baseRecK wmem baseOff b32.toNat < 2 ^ 32),
                Nat.mod_eq_of_lt (by omega : baseRecK wmem baseOff b32.toNat < 32),
                Nat.mod_eq_of_lt hle]
            rw [hkShift] at hc; omega
          clear hc
          apply XorGaussWp1.vg_popcnt32_step (XorGaussWp0.has_vg_popcnt32 hSat)
          generalize hpcEq : swarPopcnt32 mask32 = pc32; c0_hfast_nogrp
          · exact hFail wmem_c ml hwclen hEqLt hEqGe hm_c
          · have hPopOk :
                (swarPopcnt32 (BitVec.ofNat 32 mask32.toNat) &&& 1#32).toNat =
                (baseRecRhs wmem baseOff b32.toNat).toNat ^^^ 1 := by
              have hbv := congrArg BitVec.toNat (hc : (pc32 &&& 1) = (rhs32 ^^^ 1))
              have hm32 : BitVec.ofNat 32 mask32.toNat = mask32 := by
                apply BitVec.eq_of_toNat_eq; simp
              rw [hm32, hpcEq]
              have : (rhs32 ^^^ 1).toNat = rhs32.toNat ^^^ 1 := by simp
              rw [this, hrhsDef] at hbv; exact hbv
            clear hc
            have hb4Nat : (BitVec.setWidth 64 b32 * 4 : BitVec 64).toNat = 4 * b32.toNat := by
              have h4 : (4 : BitVec 64).toNat = 4 := rfl
              have hb64 : b32.toNat < 2 ^ 32 := BitVec.isLt _
              rw [BitVec.toNat_mul, BitVec.toNat_setWidth, h4,
                Nat.mod_eq_of_lt (by omega : b32.toNat < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]
              omega
            have hGmAddrEq : gotMaskAddr + BitVec.setWidth 64 b32 * 4 =
                memBase + BitVec.ofNat 64 (gmOff + 4 * b32.toNat) := by
              subst hGmAddr; rw [BitVec.add_assoc]; congr 1
              apply BitVec.eq_of_toNat_eq
              rw [BitVec.toNat_add, BitVec.toNat_ofNat, hb4Nat,
                Nat.mod_eq_of_lt (by omega : gmOff < 2 ^ 64),
                Nat.mod_eq_of_lt (by omega : gmOff + 4 * b32.toNat < 2 ^ 64),
                BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
            have hStOff : gmOff + 4 * b32.toNat + 4 ≤ wmem_c.length := by omega
            have hGmLoad : loadVal ml i32 (gotMaskAddr + BitVec.setWidth 64 b32 * 4) =
                some (rdU32At wmem_c (gmOff + 4 * b32.toNat)) := by
              rw [hGmAddrEq]; exact XorGaussWp1.load_wasmBytes_u32 hInv hStOff hwg64 hm_c
            rw [wp_load]; refine ⟨_, hGmLoad, ?_⟩; c0_hfast_nogrp
            · exact hFail wmem_c ml hwclen hEqLt hEqGe hm_c
            · clear hc
              let gmNew :=
                rdU32At wmem_c (gmOff + 4 * b32.toNat) ||| 1#32 <<< (mask32.toNat % 32)
              let wmem1 := XorGaussWp1.wrU32Bytes wmem_c (gmOff + 4 * b32.toNat) gmNew
              have ⟨hStOk, hStMem⟩ := XorGaussWp1.store_wasmBytes_u32 gmNew hInv hStOff hwg64 hm_c
              have hGmLoad' : loadVal ml i32 (memBase + BitVec.ofNat 64 (gmOff + 4 * b32.toNat)) =
                  some (rdU32At wmem_c (gmOff + 4 * b32.toNat)) := by
                rw [← hGmAddrEq]; exact hGmLoad
              rw [hGmAddrEq, wp_load]; refine ⟨_, hGmLoad', ?_⟩; c0_hfast_nogrp
              rw [wp_store]; refine ⟨hStOk, ?_⟩
              have hw1len : wmem1.length = wmem.length := by
                rw [XorGaussWp1.wrU32Bytes_length hStOff, hwclen]
              have hEqLt1 : ∀ k < gmOff, wmem1[k]? = wmem[k]? := fun k hk => by
                rw [XorGaussWp1.wrU32Bytes_getElem?_ne hStOff (Or.inl (by omega)), hEqLt k hk]
              have hEqGe1 : ∀ k, gmOff + 4 * nBase ≤ k → k < memCap → wmem1[k]? = wmem[k]? :=
                fun k hk1 hk2 => by
                  rw [XorGaussWp1.wrU32Bytes_getElem?_ne hStOff (Or.inr (by omega)),
                    hEqGe k hk1 hk2]
              have hEntToSound :
                  (Kissat.Ref.cnfOfClauses F_cur).EntailsClause
                    (Kissat.Ref.cnfClause (Vibesat.Ref.xorMaskClause
                      (baseRecVars wmem baseOff b32.toNat) mask32.toNat)) →
                  GotMaskSound wmem1 baseOff gmOff nBase F_cur := by
                intro hEnt
                have ⟨hKnd_c, hKC_b, hRhsC_b, hEqVars⟩ :=
                  baseRec_frame_eq hEqLt hRecBnd0 hkRange.2
                have hkLe5_c : ∀ b0 < nBase,
                    baseRecKind wmem_c baseOff b0 = 2 ∨ baseRecKind wmem_c baseOff b0 = 3 →
                    baseRecK wmem_c baseOff b0 ≤ 5 := fun b0 hb0 hOr => by
                  have hbw0 := hBaseWf b0 hb0
                  have hKnd0 : baseRecKind wmem_c baseOff b0 = baseRecKind wmem baseOff b0 := by
                    dsimp only [baseRecKind]; rw [XorGaussWp1.rdU8_eq_of_lt_pub hEqLt (by omega)]
                  have hKC : baseRecK wmem_c baseOff b0 = baseRecK wmem baseOff b0 := by
                    dsimp only [baseRecK]; rw [XorGaussWp1.rdU8_eq_of_lt_pub hEqLt (by omega)]
                  rw [hKC]; dsimp only [BaseRecWf] at hbw0; dsimp only [baseOff] at hOr hKnd0 hbw0 ⊢
                  split at hbw0
                  · next h1 =>
                    rcases hOr with h2 | h2
                    · rw [hKnd0, h1] at h2; omega
                    · rw [hKnd0, h1] at h2; omega
                  · rcases hbw0.2.1 with ⟨_, h2⟩ | ⟨_, _, h5⟩ <;> omega
                have hPow32 : 2 ^ baseRecK wmem baseOff b32.toNat ≤ 32 :=
                  Nat.pow_le_pow_right (by omega) hkRange.2
                have hShlEq : 1#32 <<< (mask32.toNat % 32) = 1#32 <<< mask32 := by
                  rw [Nat.mod_eq_of_lt (by omega : mask32.toNat < 32)]; rfl
                have hMaskEqBv : BitVec.ofNat 32 mask32.toNat = mask32 := by
                  apply BitVec.eq_of_toNat_eq; simp
                have hGmRes := XorGaussWp1.got_mask_sound_set
                  (wmem := wmem_c) (baseOff := baseOff) (gmOff := gmOff) (nBase := nBase)
                  (b0 := b32.toNat) (mask := mask32.toNat) (F_cur := F_cur)
                  hbLt (by omega) (by omega) hkLe5_c hSound_c (Or.inr (hKnd_c.trans hkndW))
                  (by rw [hKC_b]; exact hMaskLt) (by rw [hRhsC_b]; exact hPopOk)
                  (by rw [hEqVars]; exact hEnt)
                rw [hMaskEqBv] at hGmRes
                dsimp only [wmem1, gmNew]; rw [hShlEq]; exact hGmRes
              exact vg_cev_scan_lits_wp hDeps hSat hInv hLvl hw1len hEqLt1 (by omega) (by omega)
                (by omega) hArenaCap hCurVarsCap hArenaArr hbLt hkRange.2 rfl hk32Def
                hCrefInRefs hNotGarb hSzEq hCrefSzBound hStMem
                (hFail wmem1 _ hw1len hEqLt1 hEqGe1 hStMem) hEntToSound
                (fun hSound1 nxt hNxtEq hNxtLe hCrefLtNxt =>
                  hStep wmem1 _ hw1len hEqLt1 hEqGe1 hSound1 hStMem nxt hNxtEq hNxtLe hCrefLtNxt)

public theorem vg_check_clause_evs_wp (Γ : Env) (hDeps : Γ.Sat xorGaussDeps)
    (hSat : Γ.Sat xorGaussSpecs) :
    ∀ a m Q X, vgCheckClauseEvsSpec a m Q X →
      Func.wp Γ Part1.vg_check_clause_evs.body a m Q X := by
  intro a m Q X hPre
  rcases a with ⟨h, memBase, outOff, gotMaskAddr, ⟨⟩⟩
  rcases hPre with ⟨c, F0, F_cur, ext, s, wmem, memCap, gmOff, R, hh, hInv, hLvl,
    hwlen, hCap, hGmAddr, hGmBound, hGmEnd, hBaseWf, hSound, hm, hPost⟩
  subst hh
  let nBase := vxgNBase wmem outOff.toNat
  let nCev := vxgNCev wmem outOff.toNat
  let baseOff := vxgBaseOff outOff.toNat
  let cevOff := vxgCevOff outOff.toNat nBase
  have hOut32 : baseOff + 32 * nBase + 12 * nCev + 4 * nBase ≤ wmem.length := by
    dsimp only [baseOff, vxgBaseOff, vxgCevOff] at hGmBound ⊢; omega
  have hCevLt : cevOff + 12 * nCev ≤ gmOff := hGmBound
  have hw64 : wmem.length < 2 ^ 64 := by omega
  have hArenaCap : s.core.arena_len < 2 ^ 29 := by
    have := hInv.sparseW.1.core_ok.arena_len_le
    have := c.harena; dsimp only [Kissat.Ref.dimacsBound] at this; omega
  have hCurVarsCap : s.core.cur_vars < 2 ^ 29 := by
    have := hInv.sparseW.1.core_ok.cur_vars_le
    have := c.hmaxv; dsimp only [Kissat.Ref.dimacsBound] at this; omega
  have hArenaArr : s.core.arena_len ≤ s.core.arena.length := by
    have := hInv.sparseW.1.core_ok.arena_len_le
    have := hInv.sparseW.1.core_ok.arena_len_arr; omega
  dsimp only [Func.wp, Part1.vg_check_clause_evs, Part1.vg_check_clause_evs_body]
  c0_hfast_nogrp
  have hOff8 : (outOff + 8 : BitVec 64).toNat = outOff.toNat + 8 :=
    bv64_add_nat_toNat rfl (by dsimp only [baseOff, vxgBaseOff] at hOut32; omega)
  apply XorGaussWp1.vg_rd32_call (XorGaussWp0.has_vg_rd32 hSat) hInv hm
    (by dsimp only; rw [hOff8]; dsimp only [baseOff, vxgBaseOff] at hOut32; omega) hw64
  dsimp only; rw [hOff8]
  have hNB32 : (rdU32At wmem (outOff.toNat + 8)).setWidth 64 = BitVec.ofNat 64 nBase := by
    apply BitVec.eq_of_toNat_eq; simp [nBase, vxgNBase]
  c0_hfast_nogrp; rw [hNB32]
  have hOff12 : (outOff + 12 : BitVec 64).toNat = outOff.toNat + 12 :=
    bv64_add_nat_toNat rfl (by dsimp only [baseOff, vxgBaseOff] at hOut32; omega)
  apply XorGaussWp1.vg_rd32_call (XorGaussWp0.has_vg_rd32 hSat) hInv hm
    (by dsimp only; rw [hOff12]; dsimp only [baseOff, vxgBaseOff] at hOut32; omega) hw64
  dsimp only; rw [hOff12]
  have hNC32 : (rdU32At wmem (outOff.toNat + 12)).setWidth 64 = BitVec.ofNat 64 nCev := by
    apply BitVec.eq_of_toNat_eq; simp [nCev, vxgNCev]
  c0_hfast_nogrp
  · exact hPost true wmem m rfl (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ => hSound) hm
  · clear hc
    obtain ⟨hl1, hl2, hl3, hl4⟩ := load_full_hdr_ptrs hm
    rw [wp_load]; refine ⟨_, hl1, ?_⟩; c0_hfast_nogrp
    rw [wp_load]; refine ⟨_, hl2, ?_⟩; c0_hfast_nogrp
    rw [wp_load]; refine ⟨_, hl3, ?_⟩; c0_hfast_nogrp
    rw [wp_load]; refine ⟨_, hl4, ?_⟩; rw [hNC32]
    have hCevOffEq : (outOff + 32 + BitVec.ofNat 64 nBase * 32, ()).fst =
        BitVec.ofNat 64 cevOff := by
      dsimp only; apply BitVec.eq_of_toNat_eq
      have h32 : (32 : BitVec 64).toNat = 32 := rfl
      have hO32 : (outOff + 32 : BitVec 64).toNat = outOff.toNat + 32 :=
        bv64_add_nat_toNat (n := 32) rfl (by dsimp only [baseOff, vxgBaseOff] at hOut32; omega)
      have hnb : nBase < 2 ^ 64 := by dsimp only [baseOff, vxgBaseOff] at hOut32; omega
      have hnb32 : nBase * 32 < 2 ^ 64 := by dsimp only [baseOff, vxgBaseOff] at hOut32; omega
      have hCev64 : outOff.toNat + 32 + nBase * 32 < 2 ^ 64 := by
        dsimp only [baseOff, vxgBaseOff] at hOut32; omega
      have hCevLt64 : cevOff < 2 ^ 64 := by omega
      simp only [BitVec.toNat_add, hO32, BitVec.toNat_mul, h32, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt hnb, Nat.mod_eq_of_lt hnb32, Nat.mod_eq_of_lt hCev64,
        Nat.mod_eq_of_lt hCevLt64]
      dsimp only [cevOff, vxgCevOff, baseOff, vxgBaseOff] at hOut32 ⊢; omega
    rw [hCevOffEq]
    let Inv : Tup Val [i64, i64, i32] → Mem 64 → Prop := fun xs ml =>
      ∃ wmem_c : List UInt8, wmem_c.length = wmem.length ∧
        (∀ k < gmOff, wmem_c[k]? = wmem[k]?) ∧
        (∀ k, gmOff + 4 * nBase ≤ k → k < memCap → wmem_c[k]? = wmem[k]?) ∧
        GotMaskSound wmem_c baseOff gmOff nBase F_cur ∧
        (FullM6HdrMem c ext s ⋆ wasmMemBytes memBase wmem_c ⋆ R) ml ∧
        xs.snd.fst.toNat ≤ nCev ∧ xs.fst.toNat ≤ s.core.arena_len ∧
        (xs.fst.toNat + 3 ≤ s.core.arena_len → xs.fst.toNat ∈ fullArenaClauseRefsCore s.core)
    let μ : Tup Val [i64, i64, i32] → Mem 64 → Nat := fun xs _ =>
      (nCev - xs.snd.fst.toNat) * (s.core.arena_len + 1) + (s.core.arena_len - xs.fst.toNat)
    apply wp_loop_inv Inv μ
    · intro J hJ; c0_hfast_nogrp
      exact hJ (0#64, 0#64, 0#32, ()) m ⟨wmem, rfl, fun _ _ => rfl, fun _ _ _ => rfl, hSound,
        hm, Nat.zero_le _, Nat.zero_le _,
        fun h3 => fullArenaClauseRefsCore_zero hInv.sparseW.2.1.arena h3⟩
    · intro J ⟨cref64, i64v, lastCref32, ⟨⟩⟩ ml hLoopInv hRec
      rcases hLoopInv with ⟨wmem_c, hwclen, hEqLt, hEqGe, hSound_c, hm_c, hiLe, hCrefLe, hCrefMem⟩
      dsimp only at hiLe hCrefLe hCrefMem ⊢; c0_hfast_nogrp
      apply wp_unroll_group; intro J1 hJ1; c0_hfast_nogrp
      · rename_i hc1
        have hiLt : i64v.toNat < nCev := by
          rw [Nat.mod_eq_of_lt (by omega : nCev < 2 ^ 64)] at hc1; exact hc1
        have hCref3 : cref64.toNat + 3 ≤ s.core.arena_len := by
          have h3 : (3 : BitVec 64).toNat = 3 := rfl
          rw [h3, Nat.mod_eq_of_lt (by omega : cref64.toNat + 3 < 2 ^ 64),
            Nat.mod_eq_of_lt (by omega : s.core.arena_len < 2 ^ 64)] at hc; exact hc
        have hCrefInRefs : cref64.toNat ∈ fullArenaClauseRefsCore s.core := hCrefMem hCref3
        have hCevPtrEq : (BitVec.ofNat 64 cevOff + i64v * 12, ()).fst =
            BitVec.ofNat 64 (cevOff + 12 * i64v.toNat) := by
          dsimp only; apply BitVec.eq_of_toNat_eq
          have h12 : (12 : BitVec 64).toNat = 12 := rfl
          rw [BitVec.toNat_add, BitVec.toNat_mul, h12, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (by omega : cevOff < 2 ^ 64),
            Nat.mod_eq_of_lt (by omega : i64v.toNat * 12 < 2 ^ 64),
            Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
          omega
        have hwg64 : wmem_c.length < 2 ^ 64 := by omega
        rw [hCevPtrEq]
        have hCevAddrNat :
            (BitVec.ofNat 64 (cevOff + 12 * i64v.toNat)).toNat = cevOff + 12 * i64v.toNat := by
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        apply XorGaussWp1.vg_rd32_call (XorGaussWp0.has_vg_rd32 hSat) hInv hm_c
          (by rw [hCevAddrNat]; omega) hwg64
        rw [hCevAddrNat]
        generalize htcEq : rdU32At wmem_c (cevOff + 12 * i64v.toNat) = targetCref32
        apply wp_join_group (fun _ ml' => ml' = ml)
        · intro J2 _ ml' hmEq; subst hmEq; dsimp only
          c0_hfast_nogrp
          · clear hc
            have hCrefTrunc : (BitVec.setWidth 32 cref64, ()).fst =
                BitVec.ofNat 32 cref64.toNat := by
              dsimp only; apply BitVec.eq_of_toNat_eq; simp
            have hTruncNat : (BitVec.ofNat 32 cref64.toNat).toNat = cref64.toNat := by
              rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : cref64.toNat < 2 ^ 32)]
            apply vg_full_arena_next_step (Kissat.Proof.Arena.Spec.has_kissat_arena_next
              (XorGaussWp0.deps_sat_arena hDeps)) hInv hm_c
            rw [hCrefTrunc, hTruncNat]
            have hNxt := fullArenaClauseRefsCore_next hInv.sparseW.2.1.arena hCrefInRefs
            have hNxt32 := bv64_nxt_toNat (by omega :
              fullArenaNextOff s.core.arena s.core.arena_len cref64.toNat < 2 ^ 32)
            c0_hfast_nogrp
            · exfalso; omega
            · apply hRec
              · dsimp only [μ]; rw [hNxt32]; omega
              · exact ⟨wmem_c, hwclen, hEqLt, hEqGe, hSound_c, hm_c, hiLe,
                  by rw [hNxt32]; exact hNxt.2.1,
                  fun h3 => by rw [hNxt32] at h3 ⊢; exact hNxt.2.2 h3⟩
          · exact hPost false wmem_c ml' hwclen hEqLt hEqGe (fun hf => Bool.noConfusion hf) hm_c
          · clear hc
            change wp Γ Q X (vgCevVerifyRecExpr c.hdr memBase (outOff + 32) gotMaskAddr
              c.pArena c.pVals (BitVec.ofNat 64 s.core.cur_vars) (BitVec.ofNat 64 s.core.arena_len)
              (BitVec.ofNat 64 nBase) (BitVec.ofNat 64 (cevOff + 12 * i64v.toNat))
              cref64 i64v (BitVec.ofNat 64 nCev) targetCref32 J) ml'
            exact vg_cev_verify_rec_wp hDeps hSat hInv hLvl hwlen hwclen hCap hEqLt hEqGe
              hGmAddr hGmBound hGmEnd hBaseWf hSound_c hArenaCap hCurVarsCap hArenaArr
              hiLt hCref3 hCrefInRefs hm_c
              (fun wmem' ml1 hw' hlt' hge' hm' =>
                hPost false wmem' ml1 hw' hlt' hge' (fun hf => Bool.noConfusion hf) hm')
                (fun wmem1 ml1 hw1 hlt1 hge1 hs1 hm1 nxt hnxteq hnxtLe _ =>
                  hRec _ ml1
                    (by
                      dsimp only [μ]
                      have hMul :
                          (nCev - (i64v.toNat + 1)) * (s.core.arena_len + 1) +
                            (s.core.arena_len + 1) =
                          (nCev - i64v.toNat) * (s.core.arena_len + 1) := by
                        have h1 : nCev - (i64v.toNat + 1) + 1 = nCev - i64v.toNat := by omega
                        rw [← h1, Nat.add_mul, Nat.one_mul]
                      rw [bv64_add_nat_toNat (k := 1#64) (n := 1) rfl (by omega),
                        bv64_nxt_toNat (by omega)]
                      omega)
                    ⟨wmem1, hw1, hlt1, hge1, hs1, hm1,
                      by rw [bv64_add_nat_toNat (k := 1#64) (n := 1) rfl (by omega)]; omega,
                      by rw [bv64_nxt_toNat (by omega)]; exact hnxtLe,
                      fun h3 => by
                        rw [bv64_nxt_toNat (by omega), hnxteq] at h3 ⊢
                        exact (fullArenaClauseRefsCore_next hInv.sparseW.2.1.arena
                          hCrefInRefs).2.2 h3⟩)
        · intro J2 hJ2
          c0_hfast_nogrp
          · exact hPost false wmem_c ml hwclen hEqLt hEqGe (fun hf => Bool.noConfusion hf) hm_c
          · exact hJ2 () ml rfl
          · exact hJ2 () ml rfl
      · rename_i hc1
        have hiLt : i64v.toNat < nCev := by
          rw [Nat.mod_eq_of_lt (by omega : nCev < 2 ^ 64)] at hc1; exact hc1
        try (apply hJ1; c0_hfast_nogrp)
        have hNe : i64v ≠ BitVec.ofNat 64 nCev := fun heq => by
          have := congrArg BitVec.toNat heq
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this; omega
        rw [beq_eq_false_iff_ne.mpr hNe]
        exact hPost false wmem_c ml hwclen hEqLt hEqGe (fun hf => Bool.noConfusion hf) hm_c
      · have hiNat : i64v.toNat = nCev := by
          rw [Nat.mod_eq_of_lt (by omega : nCev < 2 ^ 64)] at hc; omega
        try (apply hJ1; c0_hfast_nogrp)
        have hEq : i64v = BitVec.ofNat 64 nCev := by
          apply BitVec.eq_of_toNat_eq
          rw [hiNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        rw [beq_iff_eq.mpr hEq]
        exact hPost true wmem_c ml hwclen hEqLt hEqGe (fun _ => hSound_c) hm_c

end

end LeanQbe.T.Examples.Vibesat.Proof.XorGaussWp2
