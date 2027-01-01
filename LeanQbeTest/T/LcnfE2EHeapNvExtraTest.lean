module

import LeanQbe.T.LeanLCNF.Sem.E2E
import LeanQbe.T.LeanLCNF.Sem.Tactic
import LeanQbe.T.LeanLCNF.LcnfC0Full
import LeanQbe.T.LeanLCNF.LcnfC0Ffi
import LeanQbe.T.LeanLCNF.Runtime.Proofs.Full
import LeanQbe.T.FlatInterp
import LeanQbe.T.Amd64.TargLemmas
import LeanQbe.T.Amd64.LcnfC0FullCertX64Bounds
import LeanQbe.T.MainCertSegApi
import LeanQbe.T.MainCertSegElab
import LeanQbeTest.T.Common.AxiomAudit
import LeanQbeTest.T.LcnfC0SlabX64Common
import LeanQbeTest.T.LcnfE2EHeapNvTest
meta import Lean
meta import LeanQbe.T.LeanLCNF.LcnfC0Full
meta import LeanQbe.T.LeanLCNF.LcnfC0LinkKit
meta import LeanQbe.T.LeanLCNF.Runtime.Proofs.Full
meta import LeanQbe.T.FlatInterp
meta import LeanQbe.T.Amd64.Isa
meta import LeanQbe.T.Amd64.LcnfC0FullCertX64Bounds
meta import LeanQbe.T.MainHints
meta import LeanQbeTest.T.Common.AxiomAudit
meta import LeanQbeTest.T.LcnfC0SlabX64Common
meta import LeanQbeTest.T.LcnfE2EHeapNvTest

/-!
# End-to-End `LeanLCNF` Heap-Allocating Non-Vacuity Suite — Extra (`LcnfE2EHeapNvExtraTest`)

Split from `LeanQbeTest.T.LcnfE2EHeapNvTest` to stay well below the per-file LOC ceiling while
verifying the full allocate → traverse → Perceus `lcnf_dec_ref_cold` zero-leak E2E proofs
(`<= std3` axioms, `0` sorry, `0` warnings) for:

1. **Multi-limb Big-`Nat` heap arithmetic** (`bigNatMul`: `2^40 * 2^40 = 2^80 ≥ 2^63`).
2. **`Array Nat` heap allocation, loop traversal, and Perceus cold-free** (`arrBuildAndSum`).
3. **`ByteArray` heap allocation, checksum traversal, and Perceus cold-free**
   (`baBuildAndChecksum`).
4. **Recursive `List Nat` borrowed traversal and fold** (`listSumLoop`).
-/

set_option autoImplicit false

section

namespace LeanQbeTest.T.LcnfE2EHeapNvExtraTest

open Kraken.X64
open Std Std.ExtHashMap
open Kraken (Labels)
open LeanQbe.T
open LeanQbe.T.Amd64
open LeanQbe.T.LeanLCNF
open LeanQbe.T.LeanLCNF.Sem
open LeanQbe.T.LeanLCNF.Runtime.Ref
open LeanQbe.T.LeanLCNF.Runtime.Spec
open LeanQbe.T.LeanLCNF.Runtime.Spec.Rt
open LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum
open LeanQbe.T.LeanLCNF.Runtime.Spec.Containers
open LeanQbe.T.LeanLCNF.Runtime.Spec.Strings
open LeanQbe.T.LeanLCNF.Runtime.Proofs.Full
open LeanQbe.T.LeanLCNF.Runtime.Proofs.Lib
open LeanQbeTest.T.Common.AxiomAudit
open LeanQbeTest.T.LcnfC0SlabX64Common
open LeanQbeTest.T.LcnfE2EHeapNvTest

/-! ## 0. Architecture Isolation Audit -/

#eval show Lean.CoreM Unit from do
  checkNoForbiddenMods "LcnfE2EHeapNvExtraTest" (← Lean.getEnv).allImportedModuleNames
    isForbiddenArmMod

/-! ## 5. Full Heap-Allocate → Traverse → Perceus `lcnf_dec_ref_cold` Zero-Leak E2E Proofs -/

/-! ### 5.1 Multi-Limb Big-`Nat` Heap Arithmetic (`bigNatMul`: `2^40 * 2^40 = 2^80 ≥ 2^63`) -/

def bigMulSym : Sym := mangleLc "LeanQbeTest.T.LcnfE2EHeapNvTest.BigNatWorkload.bigNatMul"

linked_seg_cert! bigMulX64ProgCert x64Target x64Layout x64LegalTarget x64LabelClean
  (lcnfProgMod bigMulTfs) (hints := live) (ext := rtC0CoreAllExt) (exits := rtExitSyms)
  (nX := 64) (maxBound := 2048) (maxDirs := 600) (chunkSize := 1)

theorem bigMul_fo : bigMulLcMod.inFirstOrderFragment = true := by decide
theorem bigMul_acyc : bigMulLinkedMod.checkAcyclic = true := by t_kernel_rfl
theorem bigMulLinkedMod_x64_legalSig : LegalSigAll x64LegalTarget bigMulLinkedMod.fns :=
  legalSigAll_of_check (by t_kernel_rfl)

def bigMulSpec : HSpec := fun ws σ Q _ =>
  ∃ a b : Nat,
    a < 2 ^ 63 ∧ b < 2 ^ 63 ∧ 2 ^ 63 ≤ a * b ∧
    ws = [Word.i64 (boxNat a), Word.i64 (boxNat b)] ∧
    natArithOk 3 a b σ.scrLimbs.length σ.st ∧
    ∀ res st' scrLimbs' objs',
      st'.PreservesMeta σ.st → st'.rem ≤ σ.st.rem →
      natRep res (BigNatWorkload.bigNatMul a b) objs' →
      (∀ o ∈ σ.objs, o ∈ objs') →
      Q (Word.i64 res) { st := st', objs := objs', scr := σ.scr, scrLimbs := scrLimbs' }

def bigMulDelta : HEnv := fun nm ws σ Q X =>
  if nm = "LeanQbeTest.T.LcnfE2EHeapNvTest.BigNatWorkload.bigNatMul" then bigMulSpec ws σ Q X
  else False

private theorem bigMulDelta_retTyped : HEnv.RetTyped bigMulLcMod bigMulDelta := by
  intro d hd _ _ Q₁ Q₂ _ _ hQ _ hS
  rcases List.mem_singleton.mp hd with rfl
  simp only [bigMulDelta, bigMulSpec] at hS ⊢
  rcases hS with ⟨a, b, ha, hb, hab, rfl, hok, hcont⟩
  exact ⟨a, b, ha, hb, hab, rfl, hok, fun res st' scrL' objs' h1 h2 h3 h4 =>
    hQ _ _ rfl (hcont res st' scrL' objs' h1 h2 h3 h4)⟩

private theorem boxNat_and_one_eq {n : Nat} (hn : n < 2 ^ 63) :
    (boxNat n &&& 1#64) = 1#64 := by
  apply BitVec.eq_of_toNat_eq
  have hlt : 2 * n + 1 < 2 ^ 64 := by omega
  rw [BitVec.toNat_and, boxNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
  change (2 * n + 1) &&& 1 = 1
  rw [Nat.and_one_is_mod]; omega

private theorem boxNat_and_boxNat_odd {a b : Nat} (ha : a < 2 ^ 63) (hb : b < 2 ^ 63) :
    (((boxNat a &&& boxNat b) &&& 1#64) == 0#64) = false := by
  rw [BitVec.and_assoc, boxNat_and_one_eq hb, boxNat_and_one_eq ha]
  decide

private theorem bigMul_hModuleOk : HModuleOk bigMulDelta bigMulLcMod := by
  intro d hd rt as σ Q X _ _ hcall
  rcases List.mem_singleton.mp hd with rfl
  simp only [bigMulDelta, bigMulSpec] at hcall
  rcases hcall with ⟨a, b, ha, hb, hab, rfl, hok, hcont⟩
  let ρ0 := HValEnv.empty.bindAll bigMulLcMod.d0.params [Word.i64 (boxNat a), Word.i64 (boxNat b)]
  have heval : ρ0.evalArgsOwn [.var 1, .var 2] =
      some [Word.i64 (boxNat a), Word.i64 (boxNat b)] := rfl
  have hnp : isPrimName "Nat.mul" = true := rfl
  have hodd := boxNat_and_boxNat_odd ha hb
  have hsa : (boxNat a >>> 1).toNat = a := boxNat_rshift1_toNat ha
  have hsb : (boxNat b >>> 1).toNat = b := boxNat_rshift1_toNat hb
  have hfast : natBinFast? "mul" (boxNat a) (boxNat b) = none := by
    change (if (((boxNat a &&& boxNat b) &&& 1#64) == 0#64) = true then none
      else if (boxNat a >>> 1).toNat * (boxNat b >>> 1).toNat < 2 ^ 63 then
        some (Word.i64 (BitVec.ofNat 64
          (2 * ((boxNat a >>> 1).toNat * (boxNat b >>> 1).toNat) + 1)))
      else none) = none
    rw [hodd, ite_eq_right Bool.false_ne_true, hsa, hsb]
    exact ite_eq_right (by omega)
  change HWp bigMulDelta rt .tobject HJEnv.empty ρ0 Q X bigMulLcMod.d0.body σ
  dsimp only [bigMulLcMod.d0]
  rw [HWp.eq_1, HVal.wp.eq_10, heval]
  dsimp only
  rw [ite_eq_left hnp]
  change (match natBinFast? "mul" (boxNat a) (boxNat b) with
    | some w => HWp bigMulDelta rt .tobject HJEnv.empty (ρ0.set 3 .tobject w) Q X (.ret (.var 3)) σ
    | none => HNatArithSlowWp rt 3 (boxNat a) (boxNat b) 64
      (fun r σ' => HWp bigMulDelta rt .tobject HJEnv.empty
        (ρ0.set 3 .tobject r) Q X (.ret (.var 3)) σ') σ)
  rw [hfast]
  refine ⟨a, b, by simp [natRep, ha, boxNat], Or.inr (by simp [natRep, hb, boxNat]), hok, ?_⟩
  intro res st' scrLimbs' objs' hm1 hm2 _ hpost
  have hrep : natRep res (BigNatWorkload.bigNatMul a b) objs' := by
    simpa [natArithPost, natArithRes, BigNatWorkload.bigNatMul] using hpost.1
  have hret : (ρ0.set 3 .tobject (Word.i64 res)).evalArgAt (.var 3) .tobject =
      some (Word.i64 res) := rfl
  simp only [BitVec.setWidth_eq]
  change HWp bigMulDelta rt .tobject HJEnv.empty (ρ0.set 3 .tobject (Word.i64 res)) Q X
    (.ret (.var 3)) { st := st', objs := objs', scr := σ.scr, scrLimbs := scrLimbs' }
  rw [HWp.eq_5, hret]
  exact hcont res st' scrLimbs' objs' hm1 hm2 hrep hpost.2

/-- Closed `0`-hypothesis `ModuleOk` for `BigNatWorkload.bigNatMul` linked with `rtC0CoreMod`. -/
theorem bigMul_moduleOk :
    ModuleOk (linkRtC0Env (liftEnv bigMulLcMod bigMulDelta)) bigMulLinkedMod :=
  lowerModule_moduleOk bigMul_fo bigMulTfs_lower bigMul_acyc bigMulDelta_retTyped
    bigMul_hModuleOk (fun d hd => by rcases List.mem_singleton.mp hd with rfl; decide)

/-- Concrete SysV x86-64 machine execution (`Eventually`) of `bigNatMul (2^40) (2^40)`
from empty heap `nvEmptyMem` (`objs = []`), proving `%rax = p` is an aligned heap `MPZ` pointer
(`(p &&& 1#64) = 0#64`) representing `2^80 ≥ 2^63` (`mpzTag`, `natRep p (2^80) objs'`). -/
theorem bigMul_2pow80_x64_run
    (rtCert : LinkedCert x64Target x64Layout x64LegalTarget x64LabelClean
      rtC0CoreMod [] rtExitSyms 64 2048)
    (hlink : checkLinkList x64Layout [] (rtCert.chunks ++ bigMulX64ProgCert.chunks) = true) :
    let cert := linkRtC0Cert rtCert bigMulX64ProgCert hlink
    let b := cert.bound bigMulSym
    let args : Tup Val [i64, i64, i64] := (nvBnRtBase, boxNat (2 ^ 40), boxNat (2 ^ 40), ())
    let s0 : MachineData :=
      { x64InitState b [] args with dmem := nvEmptyMem.union (x64InitState b [] args).dmem }
    letI : Host := cert.host
    Eventually (step1 cert.host.exe)
      (fun st =>
        st.pc = (0x1234 : Int64) ∧
        ∃ (p : BitVec 64) (st' : RtC0State) (scrLimbs' : List (BitVec 64))
          (objs' : List LcnfObj) (obj : LcnfObj) (m' : Mem 64),
          st.data.regs.get64 .rax = p ∧
          (p &&& 1#64) = 0#64 ∧ obj ∈ objs' ∧ obj.addr = p ∧ obj.tag = mpzTag ∧
          natRep p (BigNatWorkload.bigNatMul (2 ^ 40) (2 ^ 40)) objs' ∧
          (bigNumRtInv nvBnRtBase st' nvBnScr scrLimbs' ⋆ lcnfHeap objs') m' ∧
          (st.data.dmem =⋆ Eq m' ⋆
            region (0x0ff8#64 - BitVec.ofNat 64 b) (b + 8) ⋆ emp))
      ⟨s0, Labels.label! bigMulSym⟩ := by
  intro cert b args s0
  letI : Host := cert.host
  have hprogWp : ∀ fn ∈ (lcnfProgMod bigMulTfs).fns, ∀ xs m Q X,
      liftEnv bigMulLcMod bigMulDelta fn.name fn.as fn.rs xs m Q X →
      Func.wp (linkRtC0Env (liftEnv bigMulLcMod bigMulDelta)) fn.body xs m Q X := by
    intro fn hfn xs m Q X hsp
    have hdisj := lcnfProgMod_disjoint_rt_of_nodup
      (linkLcnfWithRtC0_nodup_of_checkAcyclic bigMul_acyc) fn hfn
    have hfLink : fn ∈ bigMulLinkedMod.fns := by
      rw [bigMulLinkedMod, linkLcnfWithRtC0_fns_eq]; exact List.mem_append_right _ hfn
    obtain ⟨pre, post, hsplit⟩ := List.mem_iff_append.mp hfLink
    exact (bigMul_moduleOk.fnsOk pre fn post hsplit).2.2 xs m Q X
      ((linkRtC0Env_prog _ hdisj).mpr hsp)
  let topSpec : Spec [i64, i64, i64] [i64] :=
    liftDeclSpec (bigMulDelta bigMulLcMod.d0.name) bigMulLcMod.d0.params bigMulLcMod.d0.retTy
  have hfn := (linkRtC0Cert_fnSpec_of_spec cert (liftEnv bigMulLcMod bigMulDelta)
    bigMul_acyc bigMulLinkedMod_x64_legalSig hprogWp
    (f := bigMulTfs.tf_0.toFn) (by simp [lcnfProgMod, bigMulTfs, Frontend.C0.tflatFnsToFns])
    (fun _ _ _ _ _ h => h)
    (spec := topSpec)
    (fun _ _ _ _ hs => ⟨bigMulLcMod.d0, List.mem_cons_self, rfl, rfl, rfl, hs⟩)).2
  have hb : b ≤ 2048 := Nat.le_trans (cert.bound_le_max bigMulSym) (by decide)
  let Q : Post [i64] := fun (p, ()) m' =>
    ∃ (st' : RtC0State) (scrLimbs' : List (BitVec 64)) (objs' : List LcnfObj) (obj : LcnfObj),
      (p &&& 1#64) = 0#64 ∧ obj ∈ objs' ∧ obj.addr = p ∧ obj.tag = mpzTag ∧
      natRep p (BigNatWorkload.bigNatMul (2 ^ 40) (2 ^ 40)) objs' ∧
      (bigNumRtInv nvBnRtBase st' nvBnScr scrLimbs' ⋆ lcnfHeap objs') m'
  have hspec : topSpec args nvEmptyMem Q (fun _ _ _ _ => False) := by
    refine ⟨nvEmptyState, emp, by decide, nvEmptyState_inv,
      by rw [sep_emp]; exact nvEmptyMem_ok, 2 ^ 40, 2 ^ 40, by decide, by decide, by decide,
      rfl, ?_, ?_⟩
    · dsimp only [natArithOk]
      rw [ite_eq_right (by decide), ite_eq_left (by decide)]
      have hcap : nvBnScrLimbs.length = 32 := List.length_replicate
      rw [show nvEmptyState.scrLimbs = nvBnScrLimbs from rfl, hcap]
      exact ⟨by decide, by decide, fun _ => Or.inr (by decide)⟩
    · intro res st' scrLimbs' objs' _ _ hrep _
      refine ⟨rfl, fun m' _ hm' => ?_⟩
      rw [sep_emp] at hm'
      have hge : ¬(BigNatWorkload.bigNatMul (2 ^ 40) (2 ^ 40) < 2 ^ 63) := by
        unfold BigNatWorkload.bigNatMul; decide
      have hrep' := hrep
      simp only [natRep, hge, ↓reduceIte] at hrep'
      rcases hrep' with ⟨halign, obj, hobjMem, hobjAddr, _, htag, _⟩
      exact ⟨st', scrLimbs', objs', obj, halign, hobjMem, hobjAddr, htag, hrep, hm'⟩
  have hrun := x64_of_returns hfn hspec s0 (0x1234 : Int64) emp
    (slab_machine_argsIn nvEmptyMem b args rfl) (slab_machine_rsp_ok nvEmptyMem b args)
    (slab_machine_dmem_entry b hb (nvEmptyMem_disjoint_x64InitMem hb) args)
  refine eventually_weaken _ _ _ _ ?_ hrun
  rintro st ⟨hpc, _, _, ⟨p, ⟨⟩⟩, m', ⟨st', scrLimbs', objs', obj, h1, h2, h3, h4, h5, hinv⟩,
    hrets, hdmem⟩
  have hsp : s0.regs.get64 .rsp = 0x0ff8#64 := x64Init.get_sp b [] args
  rw [hsp] at hdmem
  exact ⟨hpc, p, st', scrLimbs', objs', obj, m', x64Init.retsIn_singleton p st.data hrets,
    h1, h2, h3, h4, h5, hinv, hdmem⟩

/-! ### 5.2 Shared Tier-H Inline Arithmetic & Perceus Cold-Deallocation Helpers -/

private theorem boxNat_odd (n : Nat) : (boxNat n &&& 1#64) ≠ 0#64 :=
  boxNat_and1_ne_zero n

private theorem hdec1_boxNat (n : Nat) {K : HState → Prop} {σ : HState} (hk : K σ) :
    HDecN (boxNat n) .tobject true 1 K σ := by
  refine ⟨?_, fun σ' hrel => ?_⟩
  · unfold HDec1Pre
    rw [ite_eq_right (by decide), ite_eq_left (boxNat_odd n)]
    exact ⟨rfl, rfl⟩
  · unfold HDec1Rel at hrel
    rw [ite_eq_right (by decide), ite_eq_left (boxNat_odd n)] at hrel
    exact hrel ▸ hk

private theorem hdec1_excl_singleton {p : BitVec 64} {o : LcnfObj} {σ : HState}
    {K : HState → Prop}
    (hobjs : σ.objs = [o]) (ha : o.addr = p) (hwf : o.Wf) (hrc1 : o.rc = 1#32)
    (hwc : 1 ≤ σ.st.workCap) (hcf : ∀ f ∈ o.childFields, (f &&& 1#64) ≠ 0#64)
    (hk : ∀ st' : RtC0State, st'.PreservesMeta σ.st → st'.rem = σ.st.rem →
      K { σ with st := st', objs := [] }) :
    HDecN p .object false 1 K σ := by
  have hev : (p &&& 1#64) = 0#64 := ha ▸ obj_addr_and1_zero hwf
  refine ⟨?_, fun σ' hrel => ?_⟩
  · unfold HDec1Pre
    rw [ite_eq_right (by decide), ite_eq_right (fun h => h hev)]
    refine ⟨o, by rw [hobjs]; exact List.mem_cons_self, ha, hwf, fun _ =>
      ⟨by rw [hobjs]; exact hwc,
       fun obj hmem => by rw [hobjs] at hmem; rcases List.mem_singleton.mp hmem with rfl; exact hwf,
       fun obj hmem f hf hfev => by
         rw [hobjs] at hmem; rcases List.mem_singleton.mp hmem with rfl
         exact absurd hfev (hcf f hf),
       And.intro
         (fun q hq hqz => by
           rw [hobjs] at hq; rcases List.mem_singleton.mp hq with rfl
           rw [hrc1] at hqz; exact absurd hqz (by decide))
         (fun y hy _ => by
           rw [hobjs] at hy
           obtain rfl := (List.mem_singleton.mp hy).symm
           have hcnt : o.childFields.count o.addr = 0 :=
             List.count_eq_zero.mpr (fun hm => hcf o.addr hm (ha ▸ hev))
           rw [hobjs, hrc1, ← ha]
           simp only [nonPersistRefs, List.foldl, hrc1, hcnt, ↓reduceIte]
           decide)⟩⟩
  · unfold HDec1Rel at hrel
    rw [ite_eq_right (by decide), ite_eq_right (fun h => h hev)] at hrel
    rcases hrel with ⟨o0, ho0, _, hrc0, _⟩ | ⟨idx, hidx, _, hgt1, _⟩ |
        ⟨hmeta, hrem, hscr, hscrL, _, hcold⟩
    · rw [hobjs] at ho0; rcases List.mem_singleton.mp ho0 with rfl
      rw [hrc1] at hrc0; exact absurd hrc0 (by decide)
    · have hi0 : idx = 0 := by rw [hobjs] at hidx; simp at hidx; exact hidx
      subst hi0
      have h1 : σ.objs[0] = o := by simp [hobjs]
      rw [h1, hrc1] at hgt1; exact absurd hgt1 (by decide)
    · rw [hobjs, ← ha] at hcold
      have hemp : σ'.objs = [] := decColdRel_singleton_nil hrc1 hcold
      have hσ' : σ' = { σ with st := σ'.st, objs := [] } := by
        cases σ'; cases σ; dsimp only at hscr hscrL hemp; subst hscr hscrL hemp; rfl
      rw [hσ']
      exact hk σ'.st hmeta hrem

private theorem tagged_ofNat64_eq_boxNat {n : Nat} (hn : n < 2 ^ 63) :
    ((BitVec.ofNat 64 n <<< 1) ||| 1#64) = boxNat n := by
  have hlt : 2 * n + 1 < 2 ^ 64 := by omega
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_or, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    boxNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.shiftLeft_eq, Nat.pow_one,
    Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt hlt, Nat.mul_comm n 2]
  apply Nat.eq_of_testBit_eq
  intro i
  cases i with
  | zero => simp [Nat.testBit_zero]
  | succ k =>
    have h1 : (1 : Nat).testBit (k + 1) = false := by
      rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt (Nat.one_lt_two_pow (by omega))]
      rfl
    simp only [Nat.testBit_or, h1, Bool.or_false]
    rw [Nat.testBit_succ, Nat.testBit_succ, show (2 * n + 1) / 2 = n from by omega,
      show 2 * n / 2 = n from by omega]

private theorem natBinFast_add_eq {a b : Nat} (hab : a + b < 2 ^ 63) :
    natBinFast? "add" (boxNat a) (boxNat b) = some (Word.i64 (boxNat (a + b))) := by
  have hodd := boxNat_and_boxNat_odd (a := a) (b := b) (by omega) (by omega)
  have hsum : (boxNat a - 1#64) + boxNat b = boxNat (a + b) := by unfold boxNat; bv_omega
  have hnlt : ¬(boxNat (a + b) < boxNat b) := by
    change ¬((boxNat (a + b)).toNat < (boxNat b).toNat)
    rw [boxNat, boxNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    omega
  change (if (((boxNat a &&& boxNat b) &&& 1#64) == 0#64) = true then none
    else if (!decide ((boxNat a - 1#64) + boxNat b < boxNat b)) = true then
      some (Word.i64 ((boxNat a - 1#64) + boxNat b))
    else none) = _
  rw [hodd, ite_eq_right Bool.false_ne_true, hsum, ite_eq_left (by simp [hnlt])]

private theorem natBinFast_decLt_eq {a b : Nat} (ha : a < 2 ^ 63) (hb : b < 2 ^ 63) :
    natBinFast? "decLt" (boxNat a) (boxNat b) =
      some (Word.i8 (if a < b then 1#8 else 0#8)) := by
  have hodd := boxNat_and_boxNat_odd ha hb
  have hlt_iff : (boxNat a < boxNat b) ↔ (a < b) := by
    change (boxNat a).toNat < (boxNat b).toNat ↔ a < b
    rw [boxNat, boxNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    omega
  change (if (((boxNat a &&& boxNat b) &&& 1#64) == 0#64) = true then none
    else some (Word.i8 (if boxNat a < boxNat b then 1#8 else 0#8))) = _
  rw [hodd, ite_eq_right Bool.false_ne_true]
  simp only [hlt_iff]

private theorem hprim_nat_add_fast (rt : BitVec 64) {a b : Nat} (hab : a + b < 2 ^ 63)
    (K : HPost) (X : HXPost) (σ : HState) :
    HPrim.wp rt "Nat.add" [Word.i64 (boxNat a), Word.i64 (boxNat b)] K X σ =
      K (Word.i64 (boxNat (a + b))) σ := by
  change (match natBinFast? "add" (boxNat a) (boxNat b) with
    | some w => K w σ
    | none => HNatArithSlowWp rt 1 (boxNat a) (boxNat b) 64 K σ) = _
  rw [natBinFast_add_eq hab]

private theorem hprim_nat_decLt_fast (rt : BitVec 64) {a b : Nat}
    (ha : a < 2 ^ 63) (hb : b < 2 ^ 63) (K : HPost) (X : HXPost) (σ : HState) :
    HPrim.wp rt "Nat.decLt" [Word.i64 (boxNat a), Word.i64 (boxNat b)] K X σ =
      K (Word.i8 (if a < b then 1#8 else 0#8)) σ := by
  change (match natBinFast? "decLt" (boxNat a) (boxNat b) with
    | some w => K w σ
    | none => HNatArithSlowWp rt 7 (boxNat a) (boxNat b) 8 K σ) = _
  rw [natBinFast_decLt_eq ha hb]

private theorem hprim_arr_emptyWithCap (rt : BitVec 64) (cap : Nat)
    (hcap : cap ≤ arrMaxCap) (K : HPost) (X : HXPost) (σ : HState)
    (h : canAllocBytes σ.st (arrAllocBytes cap) ∧
      ∀ p st', p ≠ 0#64 → p.toNat % 8 = 0 → st'.PreservesMeta σ.st → st'.rem ≤ σ.st.rem →
        let arrObj := mkArrObj p 1#32 cap []
        ArrCanon arrObj → K (Word.i64 p) { σ with st := st', objs := arrObj :: σ.objs }) :
    HPrim.wp rt "Array.emptyWithCapacity" [Word.i64 1#64, Word.i64 (boxNat cap)] K X σ := by
  left
  change (let c := if (boxNat cap &&& 1#64) ≠ 0#64 then (boxNat cap >>> 1).toNat else 0
    if c ≤ arrMaxCap then _ else _)
  have hshr : (boxNat cap >>> 1).toNat = cap :=
    boxNat_rshift1_toNat (Nat.lt_of_le_of_lt hcap (by decide))
  rw [ite_eq_left (boxNat_odd cap), hshr, ite_eq_left hcap]
  exact h

private theorem hprim_ba_emptyWithCap (rt : BitVec 64) (cap : Nat)
    (hcap : cap ≤ baMaxCap) (K : HPost) (X : HXPost) (σ : HState)
    (h : canAllocBytes σ.st (baAllocBytes cap) ∧
      ∀ p st', p ≠ 0#64 → p.toNat % 8 = 0 → st'.PreservesMeta σ.st → st'.rem ≤ σ.st.rem →
        let baObj := mkBaObj p 1#32 cap []
        BaCanon baObj → K (Word.i64 p) { σ with st := st', objs := baObj :: σ.objs }) :
    HPrim.wp rt "ByteArray.emptyWithCapacity" [Word.i64 (boxNat cap)] K X σ := by
  right
  change (let c := if (boxNat cap &&& 1#64) ≠ 0#64 then (boxNat cap >>> 1).toNat else 0
    if c ≤ baMaxCap then _ else _)
  have hshr : (boxNat cap >>> 1).toNat = cap :=
    boxNat_rshift1_toNat (Nat.lt_of_le_of_lt hcap (by decide))
  rw [ite_eq_left (boxNat_odd cap), hshr, ite_eq_left hcap]
  exact h

private theorem arrCanon_wf {o : LcnfObj} (h : ArrCanon o) : o.Wf := by
  rcases h with ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
  have hmax : arrMaxCap = 33554428 := rfl
  refine ⟨h1, h2, h3, by rw [h4]; decide, by rw [h5]; decide, by rw [h6]; decide, ?_, ?_, ?_, ?_⟩
  · dsimp only [LcnfObj.totalBytes]; rw [ite_eq_left h6]
    change 16 ≤ 24 + 8 * o.cap; omega
  · dsimp only [LcnfObj.totalBytes]; rw [ite_eq_left h6]
    change 24 + 8 * o.cap < 268435456; omega
  · dsimp only [LcnfObj.totalBytes]; rw [ite_eq_left h6]; omega
  · rw [ite_eq_right (by rw [h6]; decide), ite_eq_left h6]
    exact ⟨h7, by omega⟩

private theorem preservesMeta_trans {s0 s1 s2 : RtC0State}
    (h01 : s1.PreservesMeta s0) (h12 : s2.PreservesMeta s1) : s2.PreservesMeta s0 :=
  ⟨h01.1.trans h12.1, h01.2.1.trans h12.2.1, h01.2.2.1.trans h12.2.2.1,
   h01.2.2.2.1.trans h12.2.2.2.1, h01.2.2.2.2.1.trans h12.2.2.2.2.1,
   h01.2.2.2.2.2.1.trans h12.2.2.2.2.2.1, h01.2.2.2.2.2.2.1.trans h12.2.2.2.2.2.2.1,
   h01.2.2.2.2.2.2.2.1.trans h12.2.2.2.2.2.2.2.1,
   h01.2.2.2.2.2.2.2.2.trans h12.2.2.2.2.2.2.2.2⟩

private theorem harr_push_excl {p v : BitVec 64} {cap : Nat} {elems : List (BitVec 64)}
    {σ : HState} {K : HPost} {X : HXPost}
    (hobjs : σ.objs = [mkArrObj p 1#32 cap elems])
    (hcan : ArrCanon (mkArrObj p 1#32 cap elems))
    (hlt : elems.length < cap)
    (hk : ArrCanon (mkArrObj p 1#32 cap (elems ++ [v])) →
      K (Word.i64 p) { σ with objs := [mkArrObj p 1#32 cap (elems ++ [v])] }) :
    HArrayPrimWp "push" [Word.i64 1#64, Word.i64 p, Word.i64 v] K X σ := by
  dsimp only [HArrayPrimWp, Word.toBV64?, Word.i64]
  refine ⟨0, by rw [hobjs]; exact Nat.zero_lt_succ 0, ?_⟩
  have hget : σ.objs[0]'(by rw [hobjs]; exact Nat.zero_lt_succ 0) = mkArrObj p 1#32 cap elems := by
    simp [hobjs]
  have herase : σ.objs.eraseIdx 0 = [] := by simp [hobjs]
  simp only [hget, herase]
  refine ⟨rfl, hcan, (fun _ hy => nomatch hy), (fun h => absurd rfl h), ?_⟩
  rw [ite_eq_right (by dsimp [mkArrObj]; omega)]
  refine ⟨fun h => by rcases h with h1 | h2; exact absurd rfl h1; dsimp [mkArrObj] at h2; omega,
    fun r1 st1' ch1 _ _ _ _ hinp hcan' hch _ => ?_⟩
  obtain ⟨hr, hst⟩ := hinp rfl hlt
  subst hr hst
  obtain rfl := hch rfl
  have hcap : arrEnsureCap elems.length cap 1#64 = cap := by
    unfold arrEnsureCap; simp [hlt]
  dsimp only [mkArrObj] at hcan' ⊢
  rw [hcap] at hcan' ⊢
  exact hk hcan'

/-! ### 5.3 `Array Nat` Heap Alloc + Push + Loop + Cold-Free (`arrBuildAndSum` → `objs' = []`) -/

def arrBuildSym : Sym := mangleLc "LeanQbeTest.T.LcnfE2EHeapNvTest.ContainerWorkload.arrBuildAndSum"

linked_seg_cert! arrFullX64ProgCert x64Target x64Layout x64LegalTarget x64LabelClean
  (lcnfProgMod arrFullTfs) (hints := live) (ext := rtC0CoreAllExt) (exits := rtExitSyms)
  (nX := 64) (maxBound := 2048) (maxDirs := 600) (chunkSize := 2)

theorem arrFull_fo : arrFullLcMod.inFirstOrderFragment = true := by decide
theorem arrFull_acyc : arrFullLinkedMod.checkAcyclic = true := by t_kernel_rfl
theorem arrFullLinkedMod_x64_legalSig : LegalSigAll x64LegalTarget arrFullLinkedMod.fns :=
  legalSigAll_of_check (by t_kernel_rfl)

def sumNatList : List Nat → Nat
  | [] => 0
  | x :: xs => x + sumNatList xs

private theorem drop_eq_cons_getElem {α : Type} :
    ∀ (xs : List α) (i : Nat) (hi : i < xs.length),
      xs.drop i = xs[i] :: xs.drop (i + 1)
  | [], _, hi => nomatch hi
  | _ :: _, 0, _ => rfl
  | _ :: xs, i + 1, hi => drop_eq_cons_getElem xs i (Nat.lt_of_succ_lt_succ hi)

private theorem arrBuildAndSum_eq_add (a b c : Nat) :
    ContainerWorkload.arrBuildAndSum a b c = a + b + c := by
  unfold ContainerWorkload.arrBuildAndSum
  let arr : Array Nat := #[a, b, c]
  change ContainerWorkload.arrSumLoop arr 0 0 = a + b + c
  have hs0 : ContainerWorkload.arrSumLoop arr 0 0 = ContainerWorkload.arrSumLoop arr 1 (0 + a) := by
    rw [ContainerWorkload.arrSumLoop.eq_def]; simp [arr]
  have hs1 : ContainerWorkload.arrSumLoop arr 1 (0 + a) =
      ContainerWorkload.arrSumLoop arr 2 (0 + a + b) := by
    rw [ContainerWorkload.arrSumLoop.eq_def]; simp [arr]
  have hs2 : ContainerWorkload.arrSumLoop arr 2 (0 + a + b) =
      ContainerWorkload.arrSumLoop arr 3 (0 + a + b + c) := by
    rw [ContainerWorkload.arrSumLoop.eq_def]; simp [arr]
  have hs3 : ContainerWorkload.arrSumLoop arr 3 (0 + a + b + c) = 0 + a + b + c := by
    rw [ContainerWorkload.arrSumLoop.eq_def]; simp [arr]
  rw [hs0, hs1, hs2, hs3]; omega

def arrSumLoopIdxSpec : Nat → HSpec
  | 0 => fun _ _ _ _ => False
  | k + 1 => fun ws σ Q _ =>
    ∃ (arr : BitVec 64) (arrObj : LcnfObj) (xs : List Nat) (i acc : Nat),
      ws = [Word.i64 arr, Word.i64 (boxNat i), Word.i64 (boxNat acc)] ∧
      arrObj ∈ σ.objs ∧ arrObj.addr = arr ∧ ArrCanon arrObj ∧ (∀ o ∈ σ.objs, o.Wf) ∧
      arrObj.fields = xs.map boxNat ∧ (∀ x ∈ xs, x < 2 ^ 63) ∧
      xs.length - i ≤ k ∧ i ≤ xs.length ∧ xs.length < 2 ^ 63 ∧
      acc + sumNatList (xs.drop i) < 2 ^ 63 ∧
      Q (Word.i64 (boxNat (acc + sumNatList (xs.drop i)))) σ

def arrBuildIdxSpec : Nat → HSpec
  | k => fun ws σ Q _ =>
    5 ≤ k ∧
    ∃ a b c : Nat,
      ws = [Word.i64 (boxNat a), Word.i64 (boxNat b), Word.i64 (boxNat c)] ∧
      a + b + c < 2 ^ 63 ∧ σ.objs = [] ∧
      1 ≤ σ.st.workCap ∧ canAllocBytes σ.st (arrAllocBytes 4) ∧
      ∀ st' : RtC0State, st'.PreservesMeta σ.st → st'.rem ≤ σ.st.rem →
        Q (Word.i64 (boxNat (a + b + c))) { σ with st := st', objs := [] }

def arrFullDelta (k : Nat) : HEnv := fun nm ws σ Q X =>
  if nm = "LeanQbeTest.T.LcnfE2EHeapNvTest.ContainerWorkload.arrSumLoop" then
    arrSumLoopIdxSpec k ws σ Q X
  else if nm = "LeanQbeTest.T.LcnfE2EHeapNvTest.ContainerWorkload.arrBuildAndSum" then
    arrBuildIdxSpec k ws σ Q X
  else False

private theorem arrFullDelta_le (k : Nat) : (arrFullDelta k).le (arrFullDelta (k + 1)) := by
  intro fn ws σ Q X h
  dsimp only [arrFullDelta] at h ⊢
  by_cases h0 : fn = "LeanQbeTest.T.LcnfE2EHeapNvTest.ContainerWorkload.arrSumLoop"
  · rw [ite_eq_left h0] at h ⊢
    cases k with
    | zero => exact False.elim h
    | succ k' =>
      rcases h with ⟨arr, o, xs, i, acc, hws, ho, ha, hc, hwf, hf, hxs, hrem, hi, hlen, hsum, hq⟩
      exact ⟨arr, o, xs, i, acc, hws, ho, ha, hc, hwf, hf, hxs, by omega, hi, hlen, hsum, hq⟩
  · rw [ite_eq_right h0] at h ⊢
    by_cases h1 : fn = "LeanQbeTest.T.LcnfE2EHeapNvTest.ContainerWorkload.arrBuildAndSum"
    · rw [ite_eq_left h1] at h ⊢
      dsimp only [arrBuildIdxSpec] at h ⊢
      exact ⟨by omega, h.2⟩
    · rw [ite_eq_right h1] at h
      exact False.elim h

private theorem arrFullDelta_retTyped (k : Nat) : HEnv.RetTyped arrFullLcMod (arrFullDelta k) := by
  intro d hd _ _ Q₁ Q₂ _ _ hQ _ hS
  dsimp only [arrFullLcMod] at hd
  rcases List.mem_cons.mp hd with rfl | hd1
  · cases k with
    | zero => exact False.elim hS
    | succ k' =>
      simp only [arrFullDelta, arrSumLoopIdxSpec] at hS ⊢
      rcases hS with ⟨arr, o, xs, i, acc, rfl, ho, ha, hc, hwf, hf, hxs, hrem, hi, hlen, hsum, hq⟩
      exact ⟨arr, o, xs, i, acc, rfl, ho, ha, hc, hwf, hf, hxs, hrem, hi, hlen, hsum,
        hQ _ _ rfl hq⟩
  · rcases List.mem_singleton.mp hd1 with rfl
    have hne : arrFullLcMod.d1.name ≠
        "LeanQbeTest.T.LcnfE2EHeapNvTest.ContainerWorkload.arrSumLoop" := by decide
    simp only [arrFullDelta, ite_eq_right (fun h => hne h), arrBuildIdxSpec] at hS ⊢
    rcases hS with ⟨hk, a, b, c, rfl, habc, hobjs, hwc, hca, hcont⟩
    exact ⟨hk, a, b, c, rfl, habc, hobjs, hwc, hca, fun st' h1 h2 => hQ _ _ rfl (hcont st' h1 h2)⟩

private theorem arrFull_hModuleOkIdx : HModuleOkIdx arrFullDelta arrFullLcMod := by
  refine ⟨arrFullDelta_le, fun k d hd rt as σ Q X _ _ hcall => ?_⟩
  dsimp only [arrFullLcMod] at hd
  rcases List.mem_cons.mp hd with rfl | hd1
  · cases k with
    | zero => exact False.elim hcall
    | succ k' =>
      simp only [arrFullDelta, arrSumLoopIdxSpec] at hcall
      rcases hcall with
        ⟨arr, arrObj, xs, i, acc, rfl, ho, ha, hcan, hwf, hfields, hxs63, hrem, hi, hlen63,
         hsum63, hq⟩
      dsimp only [arrFullLcMod.d0, HValEnv.bindAll]
      rw [HWp.eq_1, HVal.wp.eq_10]
      simp only [HValEnv.evalArgsOwn, HValEnv.evalArgOwn, HValEnv.set, Option.map,
        Nat.reduceEqDiff, ↓reduceIte, show isPrimName "Array.size" = true from rfl]
      left
      refine ⟨arrObj, ho, ha, hcan, ?_⟩
      have hflen : arrObj.fields.length = xs.length := by rw [hfields, List.length_map]
      rw [hflen, tagged_ofNat64_eq_boxNat hlen63]
      dsimp only
      rw [HWp.eq_1, HVal.wp.eq_10]
      simp only [HValEnv.evalArgsOwn, HValEnv.evalArgOwn, HValEnv.set, Option.map,
        Nat.reduceEqDiff, ↓reduceIte, show isPrimName "Nat.decLt" = true from rfl]
      rw [hprim_nat_decLt_fast rt (by omega) hlen63]
      by_cases hilt : i < xs.length
      · rw [HWp.eq_4]
        refine ⟨1, ?_, ?_⟩
        · simp [HState.casesTag, HValEnv.set, LcTy.isScalar, LcTy.width, Word.i8, hilt]
        dsimp only [HWpCtorAlts]
        rw [ite_eq_right (by decide), ite_eq_left rfl]
        rw [HWp.eq_1, HVal.wp.eq_1, ite_eq_left (by decide)]
        rw [HWp.eq_1, HVal.wp.eq_1, ite_eq_left (by decide)]
        rw [HWp.eq_1, HVal.wp.eq_10]
        simp only [HValEnv.evalArgsOwn, HValEnv.evalArgOwn, HValEnv.set, Option.map,
          Nat.reduceEqDiff, ↓reduceIte, show isPrimName "Nat.add" = true from rfl,
          show BitVec.ofNat 64 (2 * 1 + 1) = boxNat 1 from rfl]
        rw [hprim_nat_add_fast rt (by omega : i + 1 < 2 ^ 63)]
        rw [HWp.eq_1, HVal.wp.eq_10]
        simp only [HValEnv.evalArgsOwn, HValEnv.evalArgOwn, HValEnv.set, Option.map,
          Nat.reduceEqDiff, ↓reduceIte,
          show isPrimName "Array.get!InternalBorrowed" = true from rfl]
        left
        refine ⟨arrObj, ho, ha, hcan, hwf, ?_⟩
        have hi_shr : (boxNat i >>> 1).toNat = i := boxNat_rshift1_toNat (by omega)
        have hi_fld : i < arrObj.fields.length := hflen ▸ hilt
        have hget : arrObj.fields[i]'hi_fld = boxNat (xs[i]'hilt) := by simp [hfields]
        simp only [ite_eq_left (boxNat_odd i), hi_shr, dite_eq_left hi_fld, hget]
        rw [HWp.eq_12]
        simp only [HValEnv.getTypedBV64?, HValEnv.set, Nat.reduceEqDiff, ↓reduceIte,
          Word.toBV64?, Option.map]
        refine hdec1_boxNat i ?_
        have hdrop : xs.drop i = xs[i] :: xs.drop (i + 1) := drop_eq_cons_getElem xs i hilt
        have hsum_step : acc + sumNatList (xs.drop i) =
            (acc + xs[i]) + sumNatList (xs.drop (i + 1)) := by
          rw [hdrop, sumNatList]; omega
        rw [HWp.eq_1, HVal.wp.eq_10]
        simp only [HValEnv.evalArgsOwn, HValEnv.evalArgOwn, HValEnv.set, Option.map,
          Nat.reduceEqDiff, ↓reduceIte, show isPrimName "Nat.add" = true from rfl]
        rw [hprim_nat_add_fast rt (by omega : acc + xs[i] < 2 ^ 63)]
        rw [HWp.eq_12]
        simp only [HValEnv.getTypedBV64?, HValEnv.set, Nat.reduceEqDiff, ↓reduceIte,
          Word.toBV64?, Option.map]
        refine hdec1_boxNat acc ?_
        cases k' with
        | zero => omega
        | succ k'' =>
          rw [HWp.eq_1, HVal.wp.eq_10]
          simp only [HValEnv.evalArgsOwn, HValEnv.evalArgOwn, HValEnv.set, Option.map,
            Nat.reduceEqDiff, ↓reduceIte,
            show isPrimName "LeanQbeTest.T.LcnfE2EHeapNvTest.ContainerWorkload.arrSumLoop" = false
              from by decide, Bool.false_eq_true]
          rw [ite_eq_left (by decide)]
          refine ⟨fun r σ' => r = Word.i64 (boxNat (acc + sumNatList (xs.drop i))) ∧ σ' = σ,
            fun _ _ => False, ?_, ?_, fun _ _ hf => hf.elim⟩
          · dsimp only [arrFullDelta, arrSumLoopIdxSpec]
            exact ⟨arr, arrObj, xs, i + 1, acc + xs[i], rfl, ho, ha, hcan, hwf, hfields, hxs63,
              by omega, by omega, hlen63, by omega, ⟨by rw [hsum_step], rfl⟩⟩
          · rintro r σ' ⟨rfl, rfl⟩
            refine ⟨Word.i64 (boxNat (acc + sumNatList (xs.drop i))), rfl, ?_⟩
            rw [HWp.eq_5]
            simp only [HValEnv.evalArgAt, HValEnv.set, ↓reduceIte, LcTy.toTTy,
              LcTy.width, Word.i64]
            exact hq
      · have hi_eq : i = xs.length := by omega
        subst hi_eq
        rw [HWp.eq_4]
        refine ⟨0, ?_, ?_⟩
        · simp [HState.casesTag, HValEnv.set, LcTy.isScalar, LcTy.width, Word.i8]
        dsimp only [HWpCtorAlts]
        rw [ite_eq_left rfl, HWp.eq_12]
        simp only [HValEnv.getTypedBV64?, HValEnv.set, Nat.reduceEqDiff, ↓reduceIte,
          Word.toBV64?, Option.map]
        refine hdec1_boxNat xs.length ?_
        rw [HWp.eq_5]
        simp only [HValEnv.evalArgAt, HValEnv.set, Nat.reduceEqDiff, ↓reduceIte, LcTy.toTTy,
          LcTy.width]
        simpa [List.drop_length, sumNatList, Word.i64, Word.toWidth] using hq
  · -- arrBuildAndSum
    rcases List.mem_singleton.mp hd1 with rfl
    have hne : arrFullLcMod.d1.name ≠
        "LeanQbeTest.T.LcnfE2EHeapNvTest.ContainerWorkload.arrSumLoop" := by decide
    simp only [arrFullDelta, ite_eq_right (fun h => hne h), arrBuildIdxSpec] at hcall
    rcases hcall with ⟨hk, a, b, c, rfl, habc, hobjs, hwc, hca, hcont⟩
    cases k with
    | zero => omega
    | succ k' =>
      dsimp only [arrFullLcMod.d1, HValEnv.bindAll]
      -- let 4 := 4
      rw [HWp.eq_1, HVal.wp.eq_1, ite_eq_left (by decide)]
      -- let 5 := Array.emptyWithCapacity [erased, 4]
      rw [HWp.eq_1, HVal.wp.eq_10]
      simp only [HValEnv.evalArgsOwn, HValEnv.evalArgOwn, HValEnv.set, Option.map,
        ↓reduceIte, show isPrimName "Array.emptyWithCapacity" = true from rfl,
        show BitVec.ofNat 64 (2 * 4 + 1) = boxNat 4 from rfl]
      refine hprim_arr_emptyWithCap rt 4 (by decide) _ _ _
        ⟨hca, fun p st1 hp0 hp8 hmeta1 hrem1 hcan0 => ?_⟩
      let o0 := mkArrObj p 1#32 4 []
      let σ1 : HState := { σ with st := st1, objs := [o0] }
      have hobjs1 : { σ with st := st1, objs := o0 :: σ.objs } = σ1 := by simp [σ1, hobjs]
      rw [hobjs1]
      -- let 6 := Array.push [erased, 5, 1]
      rw [HWp.eq_1, HVal.wp.eq_10]
      simp only [HValEnv.evalArgsOwn, HValEnv.evalArgOwn, HValEnv.set, Option.map,
        Nat.reduceEqDiff, ↓reduceIte, show isPrimName "Array.push" = true from rfl]
      left
      refine harr_push_excl rfl hcan0 (by simp) fun hcan1 => ?_
      -- let 7 := Array.push [erased, 6, 2]
      rw [HWp.eq_1, HVal.wp.eq_10]
      simp only [HValEnv.evalArgsOwn, HValEnv.evalArgOwn, HValEnv.set, Option.map,
        Nat.reduceEqDiff, ↓reduceIte, show isPrimName "Array.push" = true from rfl]
      left
      refine harr_push_excl rfl hcan1 (by simp) fun hcan2 => ?_
      -- let 8 := Array.push [erased, 7, 3]
      rw [HWp.eq_1, HVal.wp.eq_10]
      simp only [HValEnv.evalArgsOwn, HValEnv.evalArgOwn, HValEnv.set, Option.map,
        Nat.reduceEqDiff, ↓reduceIte, show isPrimName "Array.push" = true from rfl]
      left
      refine harr_push_excl rfl hcan2 (by simp) fun hcan3 => ?_
      let o3 := mkArrObj p 1#32 4 [boxNat a, boxNat b, boxNat c]
      let σ3 : HState := { σ with st := st1, objs := [o3] }
      have ho3_wf : o3.Wf := arrCanon_wf hcan3
      -- let 9 := 0
      rw [HWp.eq_1, HVal.wp.eq_1, ite_eq_left (by decide)]
      -- let 10 := arrSumLoop [8, 9, 9]
      cases hk4 : k' with
      | zero => omega
      | succ k'' =>
        rw [HWp.eq_1, HVal.wp.eq_10]
        simp only [HValEnv.evalArgsOwn, HValEnv.evalArgOwn, HValEnv.set, Option.map,
          Nat.reduceEqDiff, ↓reduceIte,
          show isPrimName "LeanQbeTest.T.LcnfE2EHeapNvTest.ContainerWorkload.arrSumLoop" = false
            from by decide, Bool.false_eq_true,
          show BitVec.ofNat 64 (2 * 0 + 1) = boxNat 0 from rfl]
        rw [ite_eq_left (by decide)]
        refine ⟨fun r σ' => r = Word.i64 (boxNat (a + b + c)) ∧ σ' = σ3,
          fun _ _ => False, ?_, ?_, fun _ _ hf => hf.elim⟩
        · dsimp only [arrFullDelta, arrSumLoopIdxSpec]
          refine ⟨p, o3, [a, b, c], 0, 0, rfl, List.mem_cons_self, rfl, hcan3,
            (fun o ho => by rcases List.mem_singleton.mp ho with rfl; exact ho3_wf),
            rfl, (fun x hx => by simp at hx; rcases hx with rfl | rfl | rfl <;> omega),
            by simp; omega, Nat.zero_le _, by simp, by simp [sumNatList]; omega, ?_⟩
          exact ⟨by congr 2; simp [sumNatList]; omega, rfl⟩
        · rintro r σ' ⟨rfl, rfl⟩
          refine ⟨Word.i64 (boxNat (a + b + c)), rfl, ?_⟩
          -- dec 8 1 false -> decColdRel_singleton_nil -> objs' = []!
          rw [HWp.eq_12]
          simp only [HValEnv.getTypedBV64?, HValEnv.set, Nat.reduceEqDiff, ↓reduceIte,
            Word.toBV64?, Word.i64, Option.map]
          have hwc1 : 1 ≤ st1.workCap := by
            have hwEq : σ.st.workCap = st1.workCap := congrArg BitVec.toNat hmeta1.2.2.2.2.2.1
            omega
          refine hdec1_excl_singleton (σ := σ3) rfl rfl ho3_wf rfl hwc1
            (fun f hf => by
              simp [o3, mkArrObj, LcnfObj.childFields, arrayTag] at hf
              rcases hf with rfl | rfl | rfl
              · exact boxNat_and1_ne_zero a
              · exact boxNat_and1_ne_zero b
              · exact boxNat_and1_ne_zero c)
            (fun st2 hmeta2 hrem2 => ?_)
          rw [HWp.eq_5]
          simp only [HValEnv.evalArgAt, HValEnv.set, ↓reduceIte, LcTy.toTTy]
          exact hcont st2 (preservesMeta_trans hmeta1 hmeta2) (hrem2 ▸ hrem1)

/-- Closed `0`-hypothesis `ModuleOk` for `ContainerWorkload.{arrSumLoop, arrBuildAndSum}` linked
with `rtC0CoreMod`. -/
theorem arrFull_moduleOk :
    ModuleOk (linkRtC0Env (liftEnv arrFullLcMod (arrFullDelta 8))) arrFullLinkedMod :=
  lowerModule_moduleOk_idx arrFull_fo arrFullTfs_lower arrFull_acyc arrFullDelta_retTyped
    arrFull_hModuleOkIdx 8

/-- Concrete SysV x86-64 machine execution (`Eventually`) of `arrBuildAndSum 10 20 30` from empty
heap `nvEmptyMem` (`objs = []`), proving `%rax = boxNat 60 = 121#64` **and** `objs' = []`
(`lcnfHeap [] = emp` — complete Perceus `Array` deallocation, `0` memory leaks). -/
theorem arrFull_x64_run
    (rtCert : LinkedCert x64Target x64Layout x64LegalTarget x64LabelClean
      rtC0CoreMod [] rtExitSyms 64 2048)
    (hlink : checkLinkList x64Layout [] (rtCert.chunks ++ arrFullX64ProgCert.chunks) = true) :
    let cert := linkRtC0Cert rtCert arrFullX64ProgCert hlink
    let b := cert.bound arrBuildSym
    let args : Tup Val [i64, i64, i64, i64] :=
      (nvBnRtBase, boxNat 10, boxNat 20, boxNat 30, ())
    let s0 : MachineData :=
      { x64InitState b [] args with dmem := nvEmptyMem.union (x64InitState b [] args).dmem }
    letI : Host := cert.host
    Eventually (step1 cert.host.exe)
      (fun st =>
        st.pc = (0x1234 : Int64) ∧
        st.data.regs.get64 .rax = boxNat (ContainerWorkload.arrBuildAndSum 10 20 30) ∧
        ∃ (st' : RtC0State) (m' : Mem 64),
          (bigNumRtInv nvBnRtBase st' nvBnScr nvBnScrLimbs ⋆ lcnfHeap []) m' ∧
          (st.data.dmem =⋆ Eq m' ⋆
            region (0x0ff8#64 - BitVec.ofNat 64 b) (b + 8) ⋆ emp))
      ⟨s0, Labels.label! arrBuildSym⟩ := by
  intro cert b args s0
  letI : Host := cert.host
  have hprogWp : ∀ fn ∈ (lcnfProgMod arrFullTfs).fns, ∀ xs m Q X,
      liftEnv arrFullLcMod (arrFullDelta 8) fn.name fn.as fn.rs xs m Q X →
      Func.wp (linkRtC0Env (liftEnv arrFullLcMod (arrFullDelta 8))) fn.body xs m Q X := by
    intro fn hfn xs m Q X hsp
    have hdisj := lcnfProgMod_disjoint_rt_of_nodup
      (linkLcnfWithRtC0_nodup_of_checkAcyclic arrFull_acyc) fn hfn
    have hfLink : fn ∈ arrFullLinkedMod.fns := by
      rw [arrFullLinkedMod, linkLcnfWithRtC0_fns_eq]; exact List.mem_append_right _ hfn
    obtain ⟨pre, post, hsplit⟩ := List.mem_iff_append.mp hfLink
    exact (arrFull_moduleOk.fnsOk pre fn post hsplit).2.2 xs m Q X
      ((linkRtC0Env_prog _ hdisj).mpr hsp)
  let topSpec : Spec [i64, i64, i64, i64] [i64] :=
    liftDeclSpec (arrFullDelta 8 arrFullLcMod.d1.name) arrFullLcMod.d1.params arrFullLcMod.d1.retTy
  have hne : arrFullLcMod.d1.name ≠
      "LeanQbeTest.T.LcnfE2EHeapNvTest.ContainerWorkload.arrSumLoop" := by decide
  have hfn := (linkRtC0Cert_fnSpec_of_spec cert (liftEnv arrFullLcMod (arrFullDelta 8))
    arrFull_acyc arrFullLinkedMod_x64_legalSig hprogWp
    (f := arrFullTfs.tf_1.toFn) (by simp [lcnfProgMod, arrFullTfs, Frontend.C0.tflatFnsToFns])
    (fun _ _ _ _ _ h => h)
    (spec := topSpec)
    (fun _ _ _ _ hs => by
      have hd1 : arrFullLcMod.d1 ∈ arrFullLcMod.decls :=
        List.mem_cons_of_mem _ List.mem_cons_self
      exact ⟨arrFullLcMod.d1, hd1, rfl, rfl, rfl, hs⟩)).2
  have hb : b ≤ 2048 := Nat.le_trans (cert.bound_le_max arrBuildSym) (by decide)
  let Q : Post [i64] := fun (r, ()) m' =>
    r = boxNat (ContainerWorkload.arrBuildAndSum 10 20 30) ∧
    ∃ st' : RtC0State, (bigNumRtInv nvBnRtBase st' nvBnScr nvBnScrLimbs ⋆ lcnfHeap []) m'
  have hspec : topSpec args nvEmptyMem Q (fun _ _ _ _ => False) := by
    refine ⟨nvEmptyState, emp, by decide, nvEmptyState_inv,
      by rw [sep_emp]; exact nvEmptyMem_ok, ?_⟩
    simp only [arrFullDelta, ite_eq_right (fun h => hne h), arrBuildIdxSpec]
    refine ⟨by decide, 10, 20, 30, rfl, by decide, rfl,
      by decide, Or.inr (by decide), fun st' _ _ => ⟨rfl, fun m' _ hm' => ?_⟩⟩
    rw [sep_emp] at hm'
    dsimp only [Q, Word.i64]
    exact ⟨by rw [arrBuildAndSum_eq_add], st', hm'⟩
  have hrun := x64_of_returns hfn hspec s0 (0x1234 : Int64) emp
    (slab_machine_argsIn nvEmptyMem b args rfl) (slab_machine_rsp_ok nvEmptyMem b args)
    (slab_machine_dmem_entry b hb (nvEmptyMem_disjoint_x64InitMem hb) args)
  refine eventually_weaken _ _ _ _ ?_ hrun
  rintro st ⟨hpc, _, _, ⟨r, ⟨⟩⟩, m', ⟨hrEq, st', hinv⟩, hrets, hdmem⟩
  have hsp : s0.regs.get64 .rsp = 0x0ff8#64 := x64Init.get_sp b [] args
  have hrax := x64Init.retsIn_singleton r st.data hrets
  rw [hrEq] at hrax
  rw [hsp] at hdmem
  exact ⟨hpc, hrax, st', m', hinv, hdmem⟩

/-! ### 5.4 `ByteArray` Heap Alloc + Push + Checksum + Cold-Free (`baBuildAndChecksum`) -/

def baBuildSym : Sym :=
  mangleLc "LeanQbeTest.T.LcnfE2EHeapNvTest.ContainerWorkload.baBuildAndChecksum"

linked_seg_cert! baFullX64ProgCert x64Target x64Layout x64LegalTarget x64LabelClean
  (lcnfProgMod baFullTfs) (hints := live) (ext := rtC0CoreAllExt) (exits := rtExitSyms)
  (nX := 64) (maxBound := 2048) (maxDirs := 600) (chunkSize := 2)

theorem baFull_fo : baFullLcMod.inFirstOrderFragment = true := by decide
theorem baFull_acyc : baFullLinkedMod.checkAcyclic = true := by t_kernel_rfl
theorem baFullLinkedMod_x64_legalSig : LegalSigAll x64LegalTarget baFullLinkedMod.fns :=
  legalSigAll_of_check (by t_kernel_rfl)

def baFoldHash : List UInt8 → BitVec 64 → BitVec 64
  | [], acc => acc
  | b :: bs, acc =>
    baFoldHash bs (acc * 31#64 + ((BitVec.ofNat 64 b.toNat).setWidth 8).setWidth 64)

private theorem baCanon_wf {o : LcnfObj} (h : BaCanon o) : o.Wf := by
  rcases h with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
  have hmax : baMaxCap = 268435416 := rfl
  refine ⟨h1, h2, h3, by rw [h4]; decide, by rw [h5]; decide, by rw [h6]; decide, ?_, ?_, ?_, ?_⟩
  · dsimp only [LcnfObj.totalBytes, align8]
    rw [ite_eq_right (by rw [h6]; decide), ite_eq_left h6, h5]
    change 16 ≤ (24 + 1 % 128 * o.cap + 7) / 8 * 8; omega
  · dsimp only [LcnfObj.totalBytes, align8]
    rw [ite_eq_right (by rw [h6]; decide), ite_eq_left h6, h5]
    change (24 + 1 % 128 * o.cap + 7) / 8 * 8 < 268435456; omega
  · dsimp only [LcnfObj.totalBytes, align8]
    rw [ite_eq_right (by rw [h6]; decide), ite_eq_left h6]; omega
  · rw [ite_eq_right (by rw [h6]; decide), ite_eq_right (by rw [h6]; decide), ite_eq_left h6, h5]
    refine ⟨by omega, ?_, by simp [ ← h7]; omega⟩
    have hlt24 : o.cap ≤ 268435416 := h9
    omega

private theorem hba_push_excl {p : BitVec 64} {b : BitVec 8} {cap : Nat} {bs : List UInt8}
    {σ : HState} {K : HPost} {X : HXPost}
    (hobjs : σ.objs = [mkBaObj p 1#32 cap bs])
    (hcan : BaCanon (mkBaObj p 1#32 cap bs))
    (hlt : bs.length < cap)
    (hk : BaCanon (mkBaObj p 1#32 cap (bs ++ [UInt8.ofNat b.toNat])) →
      K (Word.i64 p) { σ with objs := [mkBaObj p 1#32 cap (bs ++ [UInt8.ofNat b.toNat])] }) :
    HByteArrayPrimWp "push" [Word.i64 p, Word.i8 b] K X σ := by
  dsimp only [HByteArrayPrimWp, Word.toBV64?, Word.i64, Word.i8, Word.toBits?, Word.toWidth]
  refine ⟨0, by rw [hobjs]; exact Nat.zero_lt_succ 0, ?_⟩
  have hget : σ.objs[0]'(by rw [hobjs]; exact Nat.zero_lt_succ 0) = mkBaObj p 1#32 cap bs := by
    simp [hobjs]
  simp only [hget]
  refine ⟨rfl, hcan, ?_⟩
  rw [ite_eq_right (by dsimp [mkBaObj]; omega)]
  refine ⟨fun h => by rcases h with h1 | h2; exact absurd rfl h1; dsimp [mkBaObj] at h2; omega,
    fun r1 st1' _ _ _ _ hinp hcan' => ?_⟩
  obtain ⟨hr, hst⟩ := hinp rfl hlt
  cases hr; cases hst
  have hcap : baEnsureCap bs.length cap 1#64 = cap := by
    unfold baEnsureCap; simp [hlt]
  dsimp only [mkBaObj] at hcan' ⊢
  rw [hcap] at hcan' ⊢
  simp only [↓reduceIte, hobjs, List.set]
  exact hk hcan'

private theorem baBuildAndChecksum_8_5_7_11 :
    (ContainerWorkload.baBuildAndChecksum 8 5 7 11).toBitVec = 5033#64 := by
  unfold ContainerWorkload.baBuildAndChecksum
  let ba : ByteArray := (((ByteArray.emptyWithCapacity 8).push 5).push 7).push 11
  have hsz : ba.size = 3 := rfl
  have hg0 : ba.get! 0 = 5 := rfl; have hg1 : ba.get! 1 = 7 := rfl; have hg2 : ba.get! 2 = 11 := rfl
  change (ContainerWorkload.baChecksumLoop ba 0 0).toBitVec = 5033#64
  have hs0 : ContainerWorkload.baChecksumLoop ba 0 0 = ContainerWorkload.baChecksumLoop ba 1 5 := by
    rw [ContainerWorkload.baChecksumLoop.eq_def]; simp [hsz, hg0]
  have hs1 : ContainerWorkload.baChecksumLoop ba 1 5 =
      ContainerWorkload.baChecksumLoop ba 2 162 := by
    rw [ContainerWorkload.baChecksumLoop.eq_def]; simp [hsz, hg1]
  have hs2 : ContainerWorkload.baChecksumLoop ba 2 162 =
      ContainerWorkload.baChecksumLoop ba 3 5033 := by
    rw [ContainerWorkload.baChecksumLoop.eq_def]; simp [hsz, hg2]
  have hs3 : ContainerWorkload.baChecksumLoop ba 3 5033 = 5033 := by
    rw [ContainerWorkload.baChecksumLoop.eq_def]; simp [hsz]
  rw [hs0, hs1, hs2, hs3]; rfl

def baChecksumLoopIdxSpec : Nat → HSpec
  | 0 => fun _ _ _ _ => False
  | k + 1 => fun ws σ Q _ =>
    ∃ (ba : BitVec 64) (baObj : LcnfObj) (bs : List UInt8) (i : Nat) (acc : BitVec 64),
      ws = [Word.i64 ba, Word.i64 (boxNat i), Word.i64 acc] ∧
      baObj ∈ σ.objs ∧ baObj.addr = ba ∧ BaCanon baObj ∧
      baObj.scalarData = bs ∧
      bs.length - i ≤ k ∧ i ≤ bs.length ∧ bs.length < 2 ^ 63 ∧
      Q (Word.i64 (baFoldHash (bs.drop i) acc)) σ

def baBuildIdxSpec : Nat → HSpec
  | k => fun ws σ Q _ =>
    5 ≤ k ∧
    ∃ b0 b1 b2 : BitVec 8,
      ws = [Word.i64 (boxNat 8), Word.i8 b0, Word.i8 b1, Word.i8 b2] ∧
      σ.objs = [] ∧ 1 ≤ σ.st.workCap ∧ canAllocBytes σ.st (baAllocBytes 8) ∧
      ∀ st' : RtC0State, st'.PreservesMeta σ.st → st'.rem ≤ σ.st.rem →
        let bs := [UInt8.ofNat b0.toNat, UInt8.ofNat b1.toNat, UInt8.ofNat b2.toNat]
        Q (Word.i64 (baFoldHash bs 0#64)) { σ with st := st', objs := [] }

def baFullDelta (k : Nat) : HEnv := fun nm ws σ Q X =>
  if nm = "LeanQbeTest.T.LcnfE2EHeapNvTest.ContainerWorkload.baChecksumLoop" then
    baChecksumLoopIdxSpec k ws σ Q X
  else if nm = "LeanQbeTest.T.LcnfE2EHeapNvTest.ContainerWorkload.baBuildAndChecksum" then
    baBuildIdxSpec k ws σ Q X
  else False

private theorem baFullDelta_le (k : Nat) : (baFullDelta k).le (baFullDelta (k + 1)) := by
  intro fn ws σ Q X h
  dsimp only [baFullDelta] at h ⊢
  by_cases h0 : fn = "LeanQbeTest.T.LcnfE2EHeapNvTest.ContainerWorkload.baChecksumLoop"
  · rw [ite_eq_left h0] at h ⊢
    cases k with
    | zero => exact False.elim h
    | succ k' =>
      rcases h with ⟨ba, o, bs, i, acc, hws, ho, ha, hc, hd, hrem, hi, hlen, hq⟩
      exact ⟨ba, o, bs, i, acc, hws, ho, ha, hc, hd, by omega, hi, hlen, hq⟩
  · rw [ite_eq_right h0] at h ⊢
    by_cases h1 : fn = "LeanQbeTest.T.LcnfE2EHeapNvTest.ContainerWorkload.baBuildAndChecksum"
    · rw [ite_eq_left h1] at h ⊢
      dsimp only [baBuildIdxSpec] at h ⊢
      exact ⟨by omega, h.2⟩
    · rw [ite_eq_right h1] at h
      exact False.elim h

private theorem baFullDelta_retTyped (k : Nat) : HEnv.RetTyped baFullLcMod (baFullDelta k) := by
  intro d hd _ _ Q₁ Q₂ _ _ hQ _ hS
  dsimp only [baFullLcMod] at hd
  rcases List.mem_cons.mp hd with rfl | hd1
  · cases k with
    | zero => exact False.elim hS
    | succ k' =>
      simp only [baFullDelta, baChecksumLoopIdxSpec] at hS ⊢
      rcases hS with ⟨ba, o, bs, i, acc, rfl, ho, ha, hc, hd, hrem, hi, hlen, hq⟩
      exact ⟨ba, o, bs, i, acc, rfl, ho, ha, hc, hd, hrem, hi, hlen, hQ _ _ rfl hq⟩
  · rcases List.mem_singleton.mp hd1 with rfl
    have hne : baFullLcMod.d1.name ≠
        "LeanQbeTest.T.LcnfE2EHeapNvTest.ContainerWorkload.baChecksumLoop" := by decide
    simp only [baFullDelta, ite_eq_right (fun h => hne h), baBuildIdxSpec] at hS ⊢
    rcases hS with ⟨hk, b0, b1, b2, rfl, hobjs, hwc, hca, hcont⟩
    exact ⟨hk, b0, b1, b2, rfl, hobjs, hwc, hca, fun st' h1 h2 => hQ _ _ rfl (hcont st' h1 h2)⟩

private theorem hprim_u64_mul (rt a b : BitVec 64) (K : HPost) (X : HXPost) (σ : HState) :
    HPrim.wp rt "UInt64.mul" [⟨.bits 64, a⟩, ⟨.bits 64, b⟩] K X σ = K ⟨.bits 64, a * b⟩ σ := rfl

private theorem hprim_u8_to_u64 (rt : BitVec 64) (a : BitVec 8) (K : HPost) (X : HXPost)
    (σ : HState) :
    HPrim.wp rt "UInt8.toUInt64" [Word.i8 a] K X σ = K (Word.i64 (a.setWidth 64)) σ := rfl

private theorem hprim_u64_add (rt a b : BitVec 64) (K : HPost) (X : HXPost) (σ : HState) :
    HPrim.wp rt "UInt64.add" [⟨.bits 64, a⟩, Word.i64 b] K X σ = K ⟨.bits 64, a + b⟩ σ := rfl

private theorem baFull_hModuleOkIdx : HModuleOkIdx baFullDelta baFullLcMod := by
  refine ⟨baFullDelta_le, fun k d hd rt as σ Q X _ _ hcall => ?_⟩
  dsimp only [baFullLcMod] at hd
  rcases List.mem_cons.mp hd with rfl | hd1
  · cases k with
    | zero => exact False.elim hcall
    | succ k' =>
      simp only [baFullDelta, baChecksumLoopIdxSpec] at hcall
      rcases hcall with ⟨ba, baObj, bs, i, acc, rfl, ho, ha, hcan, hdata, hrem, hi, hlen63, hq⟩
      dsimp only [baFullLcMod.d0, HValEnv.bindAll]
      -- let 4 := ByteArray.size [1]
      rw [HWp.eq_1, HVal.wp.eq_10]
      simp only [HValEnv.evalArgsOwn, HValEnv.evalArgOwn, HValEnv.set, Option.map,
        Nat.reduceEqDiff, ↓reduceIte, show isPrimName "ByteArray.size" = true from rfl]
      left
      refine ⟨baObj, ho, ha, hcan, ?_⟩
      have hasz : baObj.arrSize = bs.length := by rw [hcan.2.2.2.2.2.2.1, hdata]
      rw [hasz, tagged_ofNat64_eq_boxNat hlen63]
      dsimp only
      -- let 5 := Nat.decLt [2, 4]
      rw [HWp.eq_1, HVal.wp.eq_10]
      simp only [HValEnv.evalArgsOwn, HValEnv.evalArgOwn, HValEnv.set, Option.map,
        Nat.reduceEqDiff, ↓reduceIte, show isPrimName "Nat.decLt" = true from rfl]
      rw [hprim_nat_decLt_fast rt (by omega) hlen63]
      by_cases hilt : i < bs.length
      · rw [HWp.eq_4]
        refine ⟨1, ?_, ?_⟩
        · simp [HState.casesTag, HValEnv.set, LcTy.isScalar, LcTy.width, Word.i8, hilt]
        dsimp only [HWpCtorAlts]
        rw [ite_eq_right (by decide), ite_eq_left rfl]
        -- let 6 := 1; let 7 := Nat.add [2, 6]
        rw [HWp.eq_1, HVal.wp.eq_1, ite_eq_left (by decide)]
        rw [HWp.eq_1, HVal.wp.eq_10]
        simp only [HValEnv.evalArgsOwn, HValEnv.evalArgOwn, HValEnv.set, Option.map,
          Nat.reduceEqDiff, ↓reduceIte, show isPrimName "Nat.add" = true from rfl,
          show BitVec.ofNat 64 (2 * 1 + 1) = boxNat 1 from rfl]
        rw [hprim_nat_add_fast rt (by omega : i + 1 < 2 ^ 63)]
        -- let 8 := scalar 31; let 9 := UInt64.mul [3, 8]
        rw [HWp.eq_1, HVal.wp.eq_2]
        rw [HWp.eq_1, HVal.wp.eq_10]
        simp only [HValEnv.evalArgsOwn, HValEnv.evalArgOwn, HValEnv.set, Option.map,
          Nat.reduceEqDiff, ↓reduceIte, show isPrimName "UInt64.mul" = true from rfl,
          LcTy.toTTy, LcTy.width, Word.i64, hprim_u64_mul]
        -- let 10 := ByteArray.get! [1, 2]
        rw [HWp.eq_1, HVal.wp.eq_10]
        simp only [HValEnv.evalArgsOwn, HValEnv.evalArgOwn, HValEnv.set, Option.map,
          Nat.reduceEqDiff, ↓reduceIte, show isPrimName "ByteArray.get!" = true from rfl]
        left
        refine ⟨baObj, ho, ha, hcan, ?_⟩
        have hi_shr : (boxNat i >>> 1).toNat = i := boxNat_rshift1_toNat (by omega)
        have hget : baGetVal baObj.scalarData (boxNat i) 0#64 = BitVec.ofNat 64 bs[i].toNat := by
          unfold baGetVal
          rw [hdata, ite_eq_right (by decide), ite_eq_left (boxNat_odd i), hi_shr,
            dite_eq_left hilt]
        rw [hget]
        dsimp only
        -- dec 2 1 true
        rw [HWp.eq_12]
        simp only [HValEnv.getTypedBV64?, HValEnv.set, Nat.reduceEqDiff, ↓reduceIte,
          Word.toBV64?, Option.map]
        refine hdec1_boxNat i ?_
        -- let 11 := UInt8.toUInt64 [10]; let 12 := UInt64.add [9, 11]
        rw [HWp.eq_1, HVal.wp.eq_10]
        simp only [HValEnv.evalArgsOwn, HValEnv.evalArgOwn, HValEnv.set, Option.map,
          ↓reduceIte, show isPrimName "UInt8.toUInt64" = true from rfl, hprim_u8_to_u64]
        rw [HWp.eq_1, HVal.wp.eq_10]
        simp only [HValEnv.evalArgsOwn, HValEnv.evalArgOwn, HValEnv.set, Option.map,
          Nat.reduceEqDiff, ↓reduceIte, show isPrimName "UInt64.add" = true from rfl,
          hprim_u64_add]
        have hdrop : bs.drop i = bs[i] :: bs.drop (i + 1) := drop_eq_cons_getElem bs i hilt
        let acc' := acc * 31#64 + ((BitVec.ofNat 64 bs[i].toNat).setWidth 8).setWidth 64
        have hhash_step : baFoldHash (bs.drop i) acc = baFoldHash (bs.drop (i + 1)) acc' := by
          rw [hdrop]; rfl
        cases k' with
        | zero => omega
        | succ k'' =>
          rw [HWp.eq_1, HVal.wp.eq_10]
          simp only [HValEnv.evalArgsOwn, HValEnv.evalArgOwn, HValEnv.set, Option.map,
            Nat.reduceEqDiff, ↓reduceIte,
            show isPrimName
              "LeanQbeTest.T.LcnfE2EHeapNvTest.ContainerWorkload.baChecksumLoop" = false
              from by decide, Bool.false_eq_true]
          rw [ite_eq_left (by decide)]
          refine ⟨fun r σ' => r = Word.i64 (baFoldHash (bs.drop i) acc) ∧ σ' = σ,
            fun _ _ => False, ?_, ?_, fun _ _ hf => hf.elim⟩
          · dsimp only [baFullDelta, baChecksumLoopIdxSpec]
            exact ⟨ba, baObj, bs, i + 1, acc', rfl, ho, ha, hcan, hdata,
              by omega, by omega, hlen63, ⟨by rw [hhash_step], rfl⟩⟩
          · rintro r σ' ⟨rfl, rfl⟩
            refine ⟨Word.i64 (baFoldHash (bs.drop i) acc), rfl, ?_⟩
            rw [HWp.eq_5]
            simp only [HValEnv.evalArgAt, HValEnv.set, ↓reduceIte, LcTy.toTTy,
              LcTy.width, Word.i64]
            exact hq
      · have hi_eq : i = bs.length := by omega
        subst hi_eq
        rw [HWp.eq_4]
        refine ⟨0, ?_, ?_⟩
        · simp [HState.casesTag, HValEnv.set, LcTy.isScalar, LcTy.width, Word.i8]
        dsimp only [HWpCtorAlts]
        rw [ite_eq_left rfl, HWp.eq_12]
        simp only [HValEnv.getTypedBV64?, HValEnv.set, Nat.reduceEqDiff, ↓reduceIte,
          Word.toBV64?, Option.map]
        refine hdec1_boxNat bs.length ?_
        rw [HWp.eq_5]
        simp only [HValEnv.evalArgAt, HValEnv.set, Nat.reduceEqDiff, ↓reduceIte, LcTy.toTTy,
          LcTy.width]
        simpa [List.drop_length, baFoldHash, Word.i64, Word.toWidth] using hq
  · -- baBuildAndChecksum
    rcases List.mem_singleton.mp hd1 with rfl
    have hne : baFullLcMod.d1.name ≠
        "LeanQbeTest.T.LcnfE2EHeapNvTest.ContainerWorkload.baChecksumLoop" := by decide
    simp only [baFullDelta, ite_eq_right (fun h => hne h), baBuildIdxSpec] at hcall
    rcases hcall with ⟨hk, b0, b1, b2, rfl, hobjs, hwc, hca, hcont⟩
    cases k with
    | zero => omega
    | succ k' =>
      dsimp only [baFullLcMod.d1, HValEnv.bindAll]
      -- let 5 := ByteArray.emptyWithCapacity [1]
      rw [HWp.eq_1, HVal.wp.eq_10]
      simp only [HValEnv.evalArgsOwn, HValEnv.evalArgOwn, HValEnv.set, Option.map,
        Nat.reduceEqDiff, ↓reduceIte,
        show isPrimName "ByteArray.emptyWithCapacity" = true from rfl]
      refine hprim_ba_emptyWithCap rt 8 (by decide) _ _ _
        ⟨hca, fun p st1 hp0 hp8 hmeta1 hrem1 hcan0 => ?_⟩
      let o0 := mkBaObj p 1#32 8 []
      let σ1 : HState := { σ with st := st1, objs := [o0] }
      have hobjs1 : { σ with st := st1, objs := o0 :: σ.objs } = σ1 := by simp [σ1, hobjs]
      rw [hobjs1]
      -- let 6 := ByteArray.push [5, 2]
      rw [HWp.eq_1, HVal.wp.eq_10]
      simp only [HValEnv.evalArgsOwn, HValEnv.evalArgOwn, HValEnv.set, Option.map,
        Nat.reduceEqDiff, ↓reduceIte, show isPrimName "ByteArray.push" = true from rfl]
      left
      refine hba_push_excl rfl hcan0 (by simp) fun hcan1 => ?_
      -- let 7 := ByteArray.push [6, 3]
      rw [HWp.eq_1, HVal.wp.eq_10]
      simp only [HValEnv.evalArgsOwn, HValEnv.evalArgOwn, HValEnv.set, Option.map,
        Nat.reduceEqDiff, ↓reduceIte, show isPrimName "ByteArray.push" = true from rfl]
      left
      refine hba_push_excl rfl hcan1 (by simp) fun hcan2 => ?_
      -- let 8 := ByteArray.push [7, 4]
      rw [HWp.eq_1, HVal.wp.eq_10]
      simp only [HValEnv.evalArgsOwn, HValEnv.evalArgOwn, HValEnv.set, Option.map,
        Nat.reduceEqDiff, ↓reduceIte, show isPrimName "ByteArray.push" = true from rfl]
      left
      refine hba_push_excl rfl hcan2 (by simp) fun hcan3 => ?_
      let bs3 := [UInt8.ofNat b0.toNat, UInt8.ofNat b1.toNat, UInt8.ofNat b2.toNat]
      let o3 := mkBaObj p 1#32 8 bs3
      let σ3 : HState := { σ with st := st1, objs := [o3] }
      have ho3_wf : o3.Wf := baCanon_wf hcan3
      -- let 9 := nat 0; let 10 := scalar 0
      rw [HWp.eq_1, HVal.wp.eq_1, ite_eq_left (by decide)]
      rw [HWp.eq_1, HVal.wp.eq_2]
      -- let 11 := baChecksumLoop [8, 9, 10]
      cases hk4 : k' with
      | zero => omega
      | succ k'' =>
        rw [HWp.eq_1, HVal.wp.eq_10]
        simp only [HValEnv.evalArgsOwn, HValEnv.evalArgOwn, HValEnv.set, Option.map,
          Nat.reduceEqDiff, ↓reduceIte,
          show isPrimName
            "LeanQbeTest.T.LcnfE2EHeapNvTest.ContainerWorkload.baChecksumLoop" = false
            from by decide, Bool.false_eq_true,
          show BitVec.ofNat 64 (2 * 0 + 1) = boxNat 0 from rfl,
          LcTy.toTTy, LcTy.width]
        rw [ite_eq_left (by decide)]
        refine ⟨fun r σ' => r = Word.i64 (baFoldHash bs3 0#64) ∧ σ' = σ3,
          fun _ _ => False, ?_, ?_, fun _ _ hf => hf.elim⟩
        · dsimp only [baFullDelta, baChecksumLoopIdxSpec]
          refine ⟨p, o3, bs3, 0, 0#64, rfl, List.mem_cons_self, rfl, hcan3, rfl,
            by simp [bs3]; omega, Nat.zero_le _, by simp [bs3], ⟨by simp, rfl⟩⟩
        · rintro r σ' ⟨rfl, rfl⟩
          refine ⟨Word.i64 (baFoldHash bs3 0#64), rfl, ?_⟩
          -- dec 8 1 false -> decColdRel_singleton_nil -> objs' = []!
          rw [HWp.eq_12]
          simp only [HValEnv.getTypedBV64?, HValEnv.set, Nat.reduceEqDiff, ↓reduceIte,
            Word.toBV64?, Word.i64, Option.map]
          have hwc1 : 1 ≤ st1.workCap := by
            have hwEq : σ.st.workCap = st1.workCap := congrArg BitVec.toNat hmeta1.2.2.2.2.2.1
            omega
          refine hdec1_excl_singleton (σ := σ3) rfl rfl ho3_wf rfl hwc1
            (fun f hf => by simp [o3, mkBaObj, LcnfObj.childFields, sarrayTag] at hf)
            (fun st2 hmeta2 hrem2 => ?_)
          rw [HWp.eq_5]
          simp only [HValEnv.evalArgAt, HValEnv.set, ↓reduceIte, LcTy.toTTy, LcTy.width]
          exact hcont st2 (preservesMeta_trans hmeta1 hmeta2) (hrem2 ▸ hrem1)

/-- Closed `0`-hypothesis `ModuleOk` for `ContainerWorkload.{baChecksumLoop, baBuildAndChecksum}`
linked with `rtC0CoreMod`. -/
theorem baFull_moduleOk :
    ModuleOk (linkRtC0Env (liftEnv baFullLcMod (baFullDelta 8))) baFullLinkedMod :=
  lowerModule_moduleOk_idx baFull_fo baFullTfs_lower baFull_acyc baFullDelta_retTyped
    baFull_hModuleOkIdx 8

/-- Concrete SysV x86-64 machine execution (`Eventually`) of `baBuildAndChecksum 8 5 7 11` from
empty heap `nvEmptyMem` (`objs = []`), proving `%rax = 5033#64` **and** `objs' = []`
(`lcnfHeap [] = emp` — complete Perceus `ByteArray` deallocation, `0` memory leaks). -/
theorem baFull_x64_run
    (rtCert : LinkedCert x64Target x64Layout x64LegalTarget x64LabelClean
      rtC0CoreMod [] rtExitSyms 64 2048)
    (hlink : checkLinkList x64Layout [] (rtCert.chunks ++ baFullX64ProgCert.chunks) = true) :
    let cert := linkRtC0Cert rtCert baFullX64ProgCert hlink
    let b := cert.bound baBuildSym
    let args : Tup Val [i64, i64, i8, i8, i8] := (nvBnRtBase, boxNat 8, 5#8, 7#8, 11#8, ())
    let s0 : MachineData :=
      { x64InitState b [] args with dmem := nvEmptyMem.union (x64InitState b [] args).dmem }
    letI : Host := cert.host
    Eventually (step1 cert.host.exe)
      (fun st =>
        st.pc = (0x1234 : Int64) ∧
        st.data.regs.get64 .rax = (ContainerWorkload.baBuildAndChecksum 8 5 7 11).toBitVec ∧
        ∃ (st' : RtC0State) (m' : Mem 64),
          (bigNumRtInv nvBnRtBase st' nvBnScr nvBnScrLimbs ⋆ lcnfHeap []) m' ∧
          (st.data.dmem =⋆ Eq m' ⋆
            region (0x0ff8#64 - BitVec.ofNat 64 b) (b + 8) ⋆ emp))
      ⟨s0, Labels.label! baBuildSym⟩ := by
  intro cert b args s0
  letI : Host := cert.host
  have hprogWp : ∀ fn ∈ (lcnfProgMod baFullTfs).fns, ∀ xs m Q X,
      liftEnv baFullLcMod (baFullDelta 8) fn.name fn.as fn.rs xs m Q X →
      Func.wp (linkRtC0Env (liftEnv baFullLcMod (baFullDelta 8))) fn.body xs m Q X := by
    intro fn hfn xs m Q X hsp
    have hdisj := lcnfProgMod_disjoint_rt_of_nodup
      (linkLcnfWithRtC0_nodup_of_checkAcyclic baFull_acyc) fn hfn
    have hfLink : fn ∈ baFullLinkedMod.fns := by
      rw [baFullLinkedMod, linkLcnfWithRtC0_fns_eq]; exact List.mem_append_right _ hfn
    obtain ⟨pre, post, hsplit⟩ := List.mem_iff_append.mp hfLink
    exact (baFull_moduleOk.fnsOk pre fn post hsplit).2.2 xs m Q X
      ((linkRtC0Env_prog _ hdisj).mpr hsp)
  let topSpec : Spec [i64, i64, i8, i8, i8] [i64] :=
    liftDeclSpec (baFullDelta 8 baFullLcMod.d1.name) baFullLcMod.d1.params baFullLcMod.d1.retTy
  have hne : baFullLcMod.d1.name ≠
      "LeanQbeTest.T.LcnfE2EHeapNvTest.ContainerWorkload.baChecksumLoop" := by decide
  have hfn := (linkRtC0Cert_fnSpec_of_spec cert (liftEnv baFullLcMod (baFullDelta 8))
    baFull_acyc baFullLinkedMod_x64_legalSig hprogWp
    (f := baFullTfs.tf_1.toFn) (by simp [lcnfProgMod, baFullTfs, Frontend.C0.tflatFnsToFns])
    (fun _ _ _ _ _ h => h)
    (spec := topSpec)
    (fun _ _ _ _ hs => by
      have hd1 : baFullLcMod.d1 ∈ baFullLcMod.decls :=
        List.mem_cons_of_mem _ List.mem_cons_self
      exact ⟨baFullLcMod.d1, hd1, rfl, rfl, rfl, hs⟩)).2
  have hb : b ≤ 2048 := Nat.le_trans (cert.bound_le_max baBuildSym) (by decide)
  let Q : Post [i64] := fun (r, ()) m' =>
    r = (ContainerWorkload.baBuildAndChecksum 8 5 7 11).toBitVec ∧
    ∃ st' : RtC0State, (bigNumRtInv nvBnRtBase st' nvBnScr nvBnScrLimbs ⋆ lcnfHeap []) m'
  have hspec : topSpec args nvEmptyMem Q (fun _ _ _ _ => False) := by
    refine ⟨nvEmptyState, emp, by decide, nvEmptyState_inv,
      by rw [sep_emp]; exact nvEmptyMem_ok, ?_⟩
    simp only [baFullDelta, ite_eq_right (fun h => hne h), baBuildIdxSpec]
    refine ⟨by decide, 5#8, 7#8, 11#8, rfl, rfl, by decide, Or.inr (by decide),
      fun st' _ _ => ⟨rfl, fun m' _ hm' => ?_⟩⟩
    rw [sep_emp] at hm'
    dsimp only [Q, Word.i64]
    exact ⟨by rw [baBuildAndChecksum_8_5_7_11]; decide, st', hm'⟩
  have hrun := x64_of_returns hfn hspec s0 (0x1234 : Int64) emp
    (slab_machine_argsIn nvEmptyMem b args rfl) (slab_machine_rsp_ok nvEmptyMem b args)
    (slab_machine_dmem_entry b hb (nvEmptyMem_disjoint_x64InitMem hb) args)
  refine eventually_weaken _ _ _ _ ?_ hrun
  rintro st ⟨hpc, _, _, ⟨r, ⟨⟩⟩, m', ⟨hrEq, st', hinv⟩, hrets, hdmem⟩
  have hsp : s0.regs.get64 .rsp = 0x0ff8#64 := x64Init.get_sp b [] args
  have hrax := x64Init.retsIn_singleton r st.data hrets
  rw [hrEq] at hrax
  rw [hsp] at hdmem
  exact ⟨hpc, hrax, st', m', hinv, hdmem⟩

/-! ### 5.5 Recursive `List Nat` Heap Traversal & Fold (`listSumLoop`, `lean_fn_compiled_loop`) -/

def listSumSym : Sym := mangleLc "LeanQbeTest.T.LcnfE2EHeapNvTest.ListWorkload.listSumLoop"
def listSumLinkedMod : Module := linkLcnfWithRtC0 listSumTfs false

theorem listSum_wf :
    listSumLcMod.inFirstOrderFragment = true ∧
    RcCheck listSumLcMod = true ∧
    perceusModWf listSumLcMod = true ∧
    listSumLinkedMod.checkAcyclic = true :=
  ⟨by decide, by decide, by decide, by t_kernel_rfl⟩

def listSumPEnv : Nat → PEnv
  | 0 => PEnv.bot
  | k + 1 => fun fn pvs Q _ =>
    fn = "LeanQbeTest.T.LcnfE2EHeapNvTest.ListWorkload.listSumLoop" ∧
    ∃ (xs : List Nat) (acc : Nat),
      xs.length < k + 1 ∧ pvs = [PEnc.enc xs, PEnc.enc acc] ∧
      Q (PEnc.enc (ListWorkload.listSumLoop xs acc))

def listSumResEnv : Nat → PResEnv
  | 0 => PResEnv.bot
  | k + 1 => fun fn pvs rem wr rcr Pr _ =>
    fn = "LeanQbeTest.T.LcnfE2EHeapNvTest.ListWorkload.listSumLoop" ∧
    ∃ (xs : List Nat) (acc : Nat),
      xs.length < k + 1 ∧ acc + sumNatList xs < 2 ^ 63 ∧
      pvs = [PEnc.enc xs, PEnc.enc acc] ∧
      Pr (PEnc.enc (ListWorkload.listSumLoop xs acc)) rem wr rcr

private theorem listSum_pModuleOk : PModuleOkIdx listSumPEnv listSumLcMod := by
  refine ⟨?_, fun k d hd pvs Q _ _ hΔ => ?_⟩
  · intro k fn pvs Q _ h
    cases k with
    | zero => exact False.elim h
    | succ k' =>
      rcases h with ⟨rfl, xs, acc, hlen, hpvs, hq⟩
      exact ⟨rfl, xs, acc, Nat.lt_succ_of_lt hlen, hpvs, hq⟩
  · rcases List.mem_singleton.mp hd with rfl
    cases k with
    | zero => exact False.elim hΔ
    | succ k' =>
      rcases hΔ with ⟨_, xs, acc, hlen, has, hq⟩
      subst has
      cases xs with
      | nil => dsimp only [PEnc.enc, PVal.ofList, List.map]; lcnf_sim; exact hq
      | cons x rest =>
        dsimp only [PEnc.enc, PVal.ofList, List.map]; lcnf_sim
        lcnf_call (fun r => r = PEnc.enc (ListWorkload.listSumLoop rest (acc + x)))
        · cases k' with
          | zero => dsimp at hlen; omega
          | succ k'' => exact ⟨rfl, rest, acc + x, by dsimp at hlen; omega, rfl, rfl⟩
        · intro r hr; rw [hr]; lcnf_sim; exact hq

private theorem listSum_pResOk : PResOkIdx listSumResEnv listSumLcMod := by
  refine ⟨?_, fun k d hd pvs rem wr rcr Pr _ _ hΔ => ?_⟩
  · intro k fn pvs rem wr rcr Pr _ h
    cases k with
    | zero => exact False.elim h
    | succ k' =>
      rcases h with ⟨rfl, xs, acc, hlen, hsum, hpvs, hpr⟩
      exact ⟨rfl, xs, acc, Nat.lt_succ_of_lt hlen, hsum, hpvs, hpr⟩
  · rcases List.mem_singleton.mp hd with rfl
    cases k with
    | zero => exact False.elim hΔ
    | succ k' =>
      rcases hΔ with ⟨_, xs, acc, hlen, hsum, has, hpr⟩
      subst has
      cases xs with
      | nil => dsimp only [PEnc.enc, PVal.ofList, List.map]; lcnf_res_sim; exact hpr
      | cons x rest =>
        dsimp only [sumNatList] at hsum
        dsimp only [PEnc.enc, PVal.ofList, List.map]; lcnf_res_sim
        lcnf_res_call (fun r rem' wr' rcr' =>
          r = PEnc.enc (ListWorkload.listSumLoop rest (acc + x)) ∧
          rem' = rem ∧ wr' = wr ∧ rcr' = rcr)
        · cases k' with
          | zero => dsimp at hlen; omega
          | succ k'' =>
            exact ⟨rfl, rest, acc + x, by dsimp at hlen; omega, by omega, rfl, rfl, rfl, rfl, rfl⟩
        · rintro r _ _ _ ⟨hr, rfl, rfl, rfl⟩; rw [hr]; lcnf_res_sim; exact hpr

private theorem listSum_lowerD :
    lowerDecl (firstOrderLEnv listSumLcMod) listSumLcMod.decls[0] = .ok listSumTfs.tf_0 := by
  t_kernel_rfl

/-- Arbitrary-host verified compilation theorem for `ListWorkload.listSumLoop` via
`lean_fn_compiled_loop`, proving borrowed recursive `List Nat` traversal & fold in `0` bytes of
heap allocation while preserving `HeapClean` and Perceus `HandlesRcSound`. -/
theorem listSum_compiled
    {T : Target} [PostPairOk T] {L : TargetLayout T} {lt : LegalTarget}
    {hcl : Rega.LabelClean T.toIsa} {maxB : Nat}
    (cert : LinkedCert T L lt hcl listSumLinkedMod [] rtExitSyms 64 maxB)
    (h : T.mach.Host) (k₀ : Nat) (hc : cert.code.IsInfixAt (T.mach.prog h) k₀)
    (hu : T.LabelsUnique h) (hexits : ∀ g ∈ rtExitSyms, T.Defined h g)
    (hleg : LegalSigAll lt listSumLinkedMod.fns) (lenBound : Nat) :
    T.Defined h listSumSym ∧
      T.FnSpec h listSumSym
        (encSpec2 (listSumLcMod.decls[0])
          (fun (xs : List Nat) (acc : Nat) _ _ _ =>
            xs.length ≤ lenBound ∧ acc + sumNatList xs < 2 ^ 63)
          ListWorkload.listSumLoop)
        (cert.bound listSumSym) 64 := by
  have hd : listSumLcMod.decls[0] ∈ listSumLcMod.decls := List.getElem_mem (by decide)
  have htf : listSumTfs.tf_0 ∈ listSumTfs := by simp [listSumTfs]
  exact lean_fn_compiled_loop listSum_wf.1 listSum_wf.2.1 listSum_wf.2.2.1 listSumTfs_lower
    listSum_wf.2.2.2 listSum_pModuleOk (lenBound + 1) cert h k₀ hc hu hexits hleg hd htf
    listSum_lowerD listSum_pResOk
    (fun pvs rem₀ wr₀ rcr₀ ⟨xs, acc, hpvs, hlen, hsum⟩ =>
      ⟨fun r => r = PEnc.enc (ListWorkload.listSumLoop xs acc),
       fun r rem' wr' _ => r = PEnc.enc (ListWorkload.listSumLoop xs acc) ∧
         rem' = rem₀ ∧ wr' = wr₀,
       ⟨rfl, xs, acc, Nat.lt_succ_of_le hlen, hpvs, rfl⟩,
       ⟨rfl, xs, acc, Nat.lt_succ_of_le hlen, hsum, hpvs, ⟨rfl, rfl, rfl⟩⟩,
       fun r _ _ _ hr _ xs' acc' hpvs' => by
         rw [hpvs] at hpvs'
         injection hpvs' with h1 h2
         obtain rfl := listNat_enc_inj' (congrArg ([·]) h1)
         injection h2 with hacc
         injection hacc with hacc'
         subst hacc'
         exact ⟨hr, trivial⟩⟩)
    rfl rfl


/-! ## 6. Kernel Axiom Audit (`<= std3`, `0` `unsafe`) -/

#eval checkAllowedAxioms
  [ ``bigMul_moduleOk, ``bigMul_2pow80_x64_run
  , ``arrFull_moduleOk, ``arrFull_x64_run
  , ``baFull_moduleOk, ``baFull_x64_run
  , ``listSum_compiled ]

end LeanQbeTest.T.LcnfE2EHeapNvExtraTest

end
