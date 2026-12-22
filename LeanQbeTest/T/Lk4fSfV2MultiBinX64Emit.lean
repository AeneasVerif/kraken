/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbeTest.T.Lk4fSfV2X64Emit
import LeanQbeTest.T.Lk4fSfV2MultiBinX64Solvers
import LeanQbe.T.MainCertGen
import LeanQbe.T.MainCertProof
import LeanQbe.T.MainCertScc
import LeanQbe.T.MainLinkScc
import LeanQbe.T.FlatLemmas
import LeanQbe.T.RodataLemmas
import LeanQbe.T.WPLemmas
import LeanQbe.T.Logic.Ops
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.FrameCalc.Tactic
import Kraken.Separation
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Logic.FrameCalc.Tactic
meta import LeanQbe.T.Examples.LeanKernel.SingleFile.Kernel
meta import LeanQbe.T.Examples.LeanKernel.SingleFile.KernelV2
meta import LeanQbe.T.Examples.Bitblast.Build.Amd64.KEmitData
meta import LeanQbeTest.T.Lk3cFullKernelMeta
meta import LeanQbeTest.T.Lk4fSingleFileX64RtPlan
meta import LeanQbeTest.T.Lk4fSfV2X64TcPlan
meta import LeanQbeTest.T.Lk4fSfV2X64AdPlan
meta import LeanQbeTest.T.Lk4fSfV2MultiBinX64Solvers
meta import LeanQbeTest.T.Common.AxiomAudit

/-!
# X64 SingleFile V2 Multi-Binary `8 MiB` Native Emitter (`Lk4fSfV2MultiBinX64Emit`)

Links ALL 6 verified static 3-`ByteArray` deterministic solvers (`bv_solve_bytes_buf`,
`cec_check_bytes`, `cec_fd_check_bytes`, `arisca_check_bytes`, `lrat_check_bytes`,
`order_check_unsat_bytes` — `599` deduplicated fns, `≤ 4096 B`) into the `8 MiB` SingleFile V2
x86-64 stream (`862` V2 fns + `599` solver fns = `1,461` fns total, ZERO recompilation of
L1/L1b/L2/L2nb/L3b, ZERO edits to `MR 127` `Lk4fSfV2X64Emit`) targeting
`Amd64.Native.byteSemRoRel8M` (`maxNativeStack8M = 8_388_608 B`)!

Strictly X64-isolated (`checkEnvNoArm`, `0` Arm64 imports), `<= std3`, `100%` direct
`#assert_std3`, `0` `sorry`, `0` `unsafe`, `0` `maxHeartbeats`, ZERO new
`structure`/`inductive`/`class`/`abbrev .*Hyp` declarations.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbeTest.T.Lk4fSfV2MultiBinX64Emit

open _root_.Std _root_.Std.ExtHashMap
open LeanQbe.T LeanQbe.T.LinkRec LeanQbe.T.Native
open LeanQbe.T.Amd64 LeanQbe.T.Amd64.AsmV2 LeanQbe.T.Amd64.AsmV2.NativeBridge LeanQbe.T.Amd64.Native
open LeanQbe.T.Amd64.Examples
open LeanQbe.T.Examples.Native.NativeBvSolveProc
open LeanQbe.T.Examples.Bitblast.Build.Amd64
open LeanQbe.T.Examples.LeanKernel.FullKernelElf LeanQbe.T.Examples.LeanKernel.Env.AddDecl
open LeanQbe.T.Examples.LeanKernel.SingleFile.Kernel
open LeanQbe.T.Examples.LeanKernel.SingleFile.SimpleInductV2
open LeanQbe.T.Examples.LeanKernel.SingleFile.KernelV2
open LeanQbe.T.Examples.LeanKernel.SingleFile.KissatWitness
open LeanQbe.T.Examples.LeanKernel.SingleFile.NativeBinCb
open LeanQbe.T.Examples.LeanKernel.SingleFile.NativeBinSpec
open LeanQbe.T.Examples.LeanKernel.SingleFile.NativeBinWpCore
open LeanQbe.T.Examples.LeanKernel.SingleFile.NativeBinWp
open LeanQbe.T.Examples.LeanKernel.SingleFile.NativeBinMulti
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivModeVRootedCbSafeGate4
open LeanQbeTest.T.Lk3cFullKernelMeta LeanQbeTest.T.Lk3cFullKernelAssemble
open LeanQbeTest.T.Lk4fSingleFileCommon LeanQbeTest.T.Lk4fSingleFileRoSpec
open LeanQbeTest.T.Lk4fSingleFileRoImgExistBase LeanQbeTest.T.Lk4fSingleFileX64RtPlan
open LeanQbeTest.T.Lk4fSingleFileX64RtFlat LeanQbeTest.T.Lk4fSingleFileX64RtCert
open LeanQbeTest.T.Lk4fSfV2X64TcPlan LeanQbeTest.T.Lk4fSfV2X64TcFlat LeanQbeTest.T.Lk4fSfV2X64TcCert
open LeanQbeTest.T.Lk4fSfV2X64TcAbi LeanQbeTest.T.Lk4fSfV2X64AdPlan LeanQbeTest.T.Lk4fSfV2X64AdCert
open LeanQbeTest.T.Lk4fSfV2X64Emit LeanQbeTest.T.Lk4fSfV2MultiBinX64Solvers

#eval LeanQbeTest.T.Common.AxiomAudit.checkEnvNoArm "Lk4fSfV2MultiBinX64Emit"

private local instance : PostPairOkGen lkSfRtX64Targ := postPairOkGen_noPostPair x64Target
private local instance : PostPairOkGen lkSfV2AdX64Targ := postPairOkGen_noPostPair x64Target
private local instance : PostPairOkTables (targetNoPostPair x64Target) :=
  lkSfV2TcX64PostPairOkTables

public section

/-! ## 1. V2 Multi-Binary Export Table, Rodata, `1,461`-Fn Stream & Hygiene -/

/-- Extra exported accelerator / native-binary code symbols (`3` V2 hooks + all `6` verified
3-`ByteArray` solver entry points). -/
@[expose] def lkSfV2MultiBinExtraCodeSyms : List Sym :=
  [ "lk_sf_v2_native_bin_cb", "lk_sf_v2_native_bin5_cb", "lk_sf_v2_mode_v_cb" ] ++
    multi6EntrySyms

/-- Complete `38`-symbol export table (`33` `lkSfV2RoExports` + `5` additional verified solver
entries `cec_check_bytes`, `cec_fd_check_bytes`, `arisca_check_bytes`, `lrat_check_bytes`,
`order_check_unsat_bytes`). -/
@[expose] def lkSfV2MultiBinRoExports : List Sym :=
  lkSfV2RoExports ++
    [ "cec_check_bytes", "cec_fd_check_bytes", "arisca_check_bytes"
    , "lrat_check_bytes", "order_check_unsat_bytes" ]

theorem lkSfV2MultiBinRoExports_nodup : lkSfV2MultiBinRoExports.Nodup :=
  listNodup_nodup (by t_kernel_rfl : listNodup lkSfV2MultiBinRoExports = true)
theorem lkSfV2RoExports_sub_multiBinRoExports :
    ∀ s ∈ lkSfV2RoExports, s ∈ lkSfV2MultiBinRoExports :=
  fun _ hs => List.mem_append_left _ hs
theorem lkSfV2AllFnAddrSyms_sub_multiBinRoExports :
    ∀ s ∈ lkSfV2AllFnAddrSyms, s ∈ lkSfV2MultiBinRoExports :=
  fun s hs => lkSfV2RoExports_sub_multiBinRoExports s (lkSfV2AllFnAddrSyms_sub_roExports s hs)
theorem lkSfV2MultiBinExtraCodeSyms_sub_roExports :
    ∀ s ∈ lkSfV2MultiBinExtraCodeSyms, s ∈ lkSfV2MultiBinRoExports := by
  have hchk : lkSfV2MultiBinExtraCodeSyms.all
      (fun s => lkSfV2MultiBinRoExports.contains s) = true := by t_kernel_rfl
  intro s hs; exact List.contains_iff_mem.mp (List.all_eq_true.mp hchk s hs)

/-- Non-null code-address witnesses for ALL `7` `.fnAddr` callbacks plus the `3` V2 accelerator
hooks and ALL `6` statically linked verified 3-`ByteArray` solver entries. -/
@[expose] def LkSfV2MultiBinCodeAddrsNonNull (ro : RoState) : Prop :=
  LkSfV2CodeAddrsNonNull ro ∧
  (∀ s ∈ multi6EntrySyms, ∃ p : BitVec 64, ro.codeAddr s = some p ∧ p ≠ 0#64)

/-- Complete V2 multi-binary `.rodata` + `.data.rel.ro` definitions (`6` UTF-8 triggers +
`6`-entry `lk_sf_native_bin_table` + `lk_sf_native_bin_count = 6` + baked-in `mv_kissat` `2018 B`
+ `lk_sf_v2_builtin_mv_len_val = 2018`). -/
@[expose] def lkSfV2MultiBinRoDefs : List RodataDef :=
  mkLkSfV2NativeBinRodataDefs "lk_sf_native_bin_table" multi6TableEntries mv_kissat

/-- Full V2 module carrying `lkSfV2MultiBinRoDefs`. -/
@[expose] def lkSfV2MultiBinMod : LeanQbe.T.Module :=
  lkSfV2FullModWithRodata "lk_sf_native_bin_table" multi6TableEntries

/-- Complete `1,461`-fn V2 + 6-solver function list (`862` V2 + `599` deduplicated solvers). -/
def lkSfV2MultiBinAllFns : List Fn :=
  lkSfV2FullMod.fns ++ lkSfV2MultiSolverFns

/-- Complete `1,461`-fn x86-64 directive stream (`1,345` `lkSfV2KissatAllX64Code` + `+116`
deduplicated solver tail fns, ZERO recompilation of L1/L1b/L2/L2nb/L3b!). -/
noncomputable def lkSfV2MultiBinAllX64Code : List x64Target.Directive :=
  lkSfV2KissatAllX64Code ++ lkSfV2MultiSolverTailCode

/-- All-6-conjuncts build predicate for the closed `1,461`-fn V2 multi-binary NX `RoCodeImage`. -/
@[expose] def lkSfV2MultiBinX64Built (img : RoCodeImage) : Prop :=
  assembleX64RoCodeImage {} lkSfV2MultiBinRoExports lkSfV2MultiBinAllX64Code
      lkSfV2MultiBinRoDefs = .ok img ∧
  img.toCodeImage.checkValid lkSfV2MultiBinRoExports = .ok img.toCodeImage ∧
  img.nxValid lkSfV2MultiBinRoExports = true ∧
  checkRoImgConformsAt img lkSfV2MultiBinRoDefs = true ∧
  checkCodeOffsetsPosGen img lkSfV2AllFnAddrSyms = true ∧
  checkCodeOffsetsPosGen img lkSfV2MultiBinExtraCodeSyms = true

/-! ## 2. Pairwise-Distinct `1,461` Names, `abiClean`, & `noBareRelLabelProg` -/

private theorem mbRt_fns_eq_flat : lkSfRtLiveMod.fns = lkSfRtX64AllFlat.map TFlatFn.toFn :=
  lkSfRtX64MatMod_fns_eq.symm.trans lkSfRtX64MatMod_fns_flat_eq
private theorem mbAcc_fns_eq_flat : lkSfAccHookMod.fns = lkSfV2AccX64AllFlat.map TFlatFn.toFn :=
  lkSfV2AccX64MatMod_fns_eq.symm.trans lkSfV2AccX64MatMod_fns_flat_eq
private theorem mbNbHelper_fns_eq_flat :
    lkSfV2NbHelperMod.fns = lkSfV2NbHelperX64AllFlat.map TFlatFn.toFn :=
  lkSfV2NbHelperX64MatMod_fns_eq.symm.trans lkSfV2NbHelperX64MatMod_fns_flat_eq
private theorem mbAd_fns_eq_flat :
    lkSfV2AdLayerCodeMod.fns = lkSfV2AdX64AllFlat.map TFlatFn.toFn :=
  lkSfV2AdX64MatMod_fns_eq.symm.trans lkSfV2AdX64MatMod_fns_flat_eq

private noncomputable def v2Multi1461NamesFlat : List String :=
  lkSfRtX64AllFlat.map TFlatFn.name ++ lkSfV2AccX64AllFlat.map TFlatFn.name ++
  lkSfTcEngine_fns.map Fn.name ++ lkSfV2NbHelperX64AllFlat.map TFlatFn.name ++
  lkSfV2AdX64AllFlat.map TFlatFn.name ++
  NativeBvSolve.bvSolveNativeCert.bounds.map Prod.fst ++ lkSfV2MultiSolverTailNames

private def v2Multi1461NamesBst : FastStrBst := by_elab
  return mkFastStrBstExpr
    (lkSfV2FullMod.fns.map Fn.name ++ KEmitData.fns.map Fn.name ++ ["bv_solve_bytes_buf"] ++
     lkSfV2MultiSolverTailNames)

private theorem v2Multi1461Names_eq_flat :
    lkSfV2MultiBinAllFns.map Fn.name = v2Multi1461NamesFlat := by
  dsimp only [lkSfV2MultiBinAllFns, lkSfV2FullMod, v2Multi1461NamesFlat]
  change (lkSfRtLiveMod.fns ++ lkSfAccHookMod.fns ++ lkSfTcEngine_fns ++
      lkSfV2NbHelperMod.fns ++ lkSfV2AdLayerCodeMod.fns ++ lkSfV2MultiSolverFns).map Fn.name = _
  simp only [List.map_append]
  rw [mbRt_fns_eq_flat, mbAcc_fns_eq_flat, mbNbHelper_fns_eq_flat, mbAd_fns_eq_flat,
    lkSfV2MultiSolverFns_map_name]
  simp only [List.map_map, List.append_assoc]; rfl

theorem lkSfV2MultiBinAllX64_namesNodup : (lkSfV2MultiBinAllFns.map Fn.name).Nodup := by
  rw [v2Multi1461Names_eq_flat]
  exact nodup_of_left_inv (fun s => v2Multi1461NamesBst.lookup s) _ 0 (by t_kernel_rfl)
theorem lkSfV2MultiBinAllX64_total_fns : lkSfV2MultiBinAllFns.length = 1461 := by
  have hlen : v2Multi1461NamesFlat.length = 1461 := by t_kernel_rfl
  have hmap := congrArg List.length v2Multi1461Names_eq_flat
  simp only [List.length_map] at hmap; omega
theorem lkSfV2MultiBinAllX64Code_abiClean : abiClean lkSfV2MultiBinAllX64Code = true := by
  dsimp only [lkSfV2MultiBinAllX64Code]
  rw [abiClean_append, lkSfV2KissatAllX64Code_abiClean, lkSfV2MultiSolverTailCode_abiClean]; rfl
theorem lkSfV2MultiBinAllX64Code_noBareRel :
    noBareRelLabelProg lkSfV2MultiBinAllX64Code = true := by
  dsimp only [lkSfV2MultiBinAllX64Code]
  rw [noBareRelLabelProg_append, lkSfV2KissatAllX64Code_noBareRel,
    lkSfV2MultiSolverTailCode_noBareRel]; rfl

/-! ## 3. Spatially-Disjoint `.rodata` Extraction (`6`-Entry MultiBin Table `⋆` `mv_kissat`) -/

private theorem mb_eq_u64ToLeBytes_at_eq_cell64 (p v : BitVec 64) :
    Eq ((u64ToLeBytes v).At p) = cell64 p v := by
  have htake : v.toInt.take 64 = (v.toNat : Int) := by
    unfold BitVec.toInt Int.take
    split
    · exact Int.emod_eq_of_lt (Int.natCast_nonneg _) (by exact_mod_cast v.isLt)
    · have hlt := v.isLt
      have h1 : ((v.toNat : Int) - (2 ^ 64 : Nat)) + (2 ^ 64 : Int) = (v.toNat : Int) := by omega
      rw [← Int.add_emod_right _ (2 ^ 64 : Int), h1]
      exact Int.emod_eq_of_lt (Int.natCast_nonneg _) (by exact_mod_cast hlt)
  have hnat : u64ToLeBytes v = Int.toBytes 8 (v.toNat : Int) := by
    have h255 : ∀ n : Nat, n &&& 0xFF = n % 256 := fun n => Nat.and_two_pow_sub_one_eq_mod n 8
    have hsh : ∀ n k : Nat, n >>> k = n / 2 ^ k := fun n k => Nat.shiftRight_eq_div_pow n k
    have hed : ∀ n : Nat, ((n : Int) / (256 : Int)) = ((n / 256 : Nat) : Int) := fun _ => rfl
    have hdiv : ∀ n k : Nat, n / 2 ^ k / 256 = n / 2 ^ (k + 8) := fun n k => by
      rw [Nat.div_div_eq_div_mul, show (256 : Nat) = 2 ^ 8 from rfl, ← Nat.pow_add]
    simp only [u64ToLeBytes, Int.toBytes, Int.take, h255, hsh, hed]
    have h8 : v.toNat / 256 = v.toNat / 2 ^ 8 := rfl
    rw [h8, hdiv, hdiv, hdiv, hdiv, hdiv, hdiv]; rfl
  have hbytes : u64ToLeBytes v = Int.toBytes 8 v.toInt := by
    rw [hnat, ← htake]; exact Int.toBytes_emod 8 v.toInt
  rw [hbytes]
  change Eq ((Int.toBytes 8 v.toInt).At p) =
    Eq ((Int.toBytes (i64.bytes) ((toBits i64 v).setWidth (8 * i64.bytes)).toInt).At p)
  rfl

private theorem mb_evalBytesAt_single_bytes {roAddr : RoEnv} {ca : CodeAddrEnv}
    {nm : Sym} {al : Nat} {g : Bool} {arr : ByteArray} {bs : List UInt8}
    (h : ({ name := nm, align := al, items := [.bytes arr], isGlobal := g } :
          RodataDef).evalBytesAt roAddr ca = some bs) : bs = arr.data.toList := by
  unfold RodataDef.evalBytesAt at h
  simp only [RodataItem.listEvalBytesAt, RodataItem.evalBytesAt, bind, Option.bind, pure,
    List.append_nil, Option.some.injEq] at h
  exact h.symm

private theorem mb_rodataMemAt_cons_elim {roAddr : RoEnv} {ca : CodeAddrEnv}
    {d : RodataDef} {ds : List RodataDef} {R : Mem 64 → Prop} {m : Mem 64}
    (h : (rodataMemAt roAddr ca (d :: ds) ⋆ R) m) :
    ∃ p bs, roAddr d.name = some p ∧ d.evalBytesAt roAddr ca = some bs ∧
      (Eq (bs.At p) ⋆ (rodataMemAt roAddr ca ds ⋆ R)) m := by
  dsimp only [rodataMemAt] at h
  rcases sep_iff.mp h with ⟨m1, m2, hu, hd, ⟨p, bs, ha, he, _, _, _, h12⟩, hR⟩
  exact ⟨p, bs, ha, he, sep_cast (sep_iff.mpr ⟨m1, m2, hu, hd, h12, hR⟩) (sep_assoc _ _ _)⟩

private theorem mb_rodataMemAt_append {roAddr : RoEnv} {ca : CodeAddrEnv} :
    ∀ (ds1 ds2 : List RodataDef),
      rodataMemAt roAddr ca (ds1 ++ ds2) = (rodataMemAt roAddr ca ds1 ⋆ rodataMemAt roAddr ca ds2)
  | [], _ => by simp [rodataMemAt, emp_sep]
  | d :: ds1, ds2 => by
    funext m; dsimp only [List.cons_append, rodataMemAt]; rw [mb_rodataMemAt_append ds1 ds2]
    exact propext ⟨fun ⟨p, bs, ha, he, hsz, h0, h1, hsep⟩ => by
        rcases sep_iff.mp (sep_cast hsep (sep_assoc _ _ _).symm) with ⟨m1, m2, hu, hd, h12, h2⟩
        exact sep_iff.mpr ⟨m1, m2, hu, hd, ⟨p, bs, ha, he, hsz, h0, h1, h12⟩, h2⟩,
      fun hsep => by
        rcases sep_iff.mp hsep with ⟨m1, m2, hu, hd, ⟨p, bs, ha, he, hsz, h0, h1, h12⟩, h2⟩
        exact ⟨p, bs, ha, he, hsz, h0, h1,
          sep_cast (sep_iff.mpr ⟨m1, m2, hu, hd, h12, h2⟩) (sep_assoc _ _ _)⟩⟩

private theorem mb_listEvalBytesAt_append {roAddr : RoEnv} {ca : CodeAddrEnv} :
    ∀ {xs ys : List RodataItem} {bs : List UInt8},
      RodataItem.listEvalBytesAt roAddr ca (xs ++ ys) = some bs →
      ∃ bs1 bs2, RodataItem.listEvalBytesAt roAddr ca xs = some bs1 ∧
        RodataItem.listEvalBytesAt roAddr ca ys = some bs2 ∧ bs = bs1 ++ bs2
  | [], _, bs, h => ⟨[], bs, rfl, h, rfl⟩
  | x :: xs, ys, bs, h => by
    dsimp only [List.cons_append, RodataItem.listEvalBytesAt] at h
    cases hx : x.evalBytesAt roAddr ca with
    | none => simp [hx] at h
    | some b0 =>
      rw [hx] at h
      simp only [bind, Option.bind, pure] at h
      cases hr : RodataItem.listEvalBytesAt roAddr ca (xs ++ ys) with
      | none => rw [hr] at h; cases h
      | some br =>
        rw [hr] at h; cases h
        obtain ⟨bs1, bs2, h1, h2, hbr⟩ := mb_listEvalBytesAt_append hr
        refine ⟨b0 ++ bs1, bs2, ?_, h2, by rw [hbr, List.append_assoc]⟩
        simp only [RodataItem.listEvalBytesAt, hx, h1, bind, Option.bind, pure]

private theorem mb_evalBytesAt_tableItems (ro : RoState) :
    ∀ (es : List NativeBinTableEntry) (p : BitVec 64) (bs : List UInt8),
      es.length * 40 ≤ 2 ^ 64 →
      RodataItem.listEvalBytesAt ro.addr ro.codeAddr (es.flatMap nativeBinEntryRodataItems) =
        some bs →
      ∃ (vals : List NativeBinEntryVal) (hlen : vals.length = es.length),
        (∀ i (hi : i < es.length),
          let e := es[i]'hi; let v := vals[i]'(hlen ▸ hi)
          ro.addr e.roNameSym = some v.trigPtr ∧
          v.trigLen = BitVec.ofNat 64 e.triggerName.utf8ByteSize ∧
          ro.codeAddr e.fnSym = some v.fnPtr ∧
          v.maxWork = BitVec.ofNat 64 e.maxWorkCap ∧ v.outLen = BitVec.ofNat 64 e.outLen) ∧
        bs.length = es.length * 40 ∧ Eq (bs.At p) = lkSfNativeBinTableMem p vals
  | [], p, bs, _, h => by
    simp only [List.flatMap_nil, RodataItem.listEvalBytesAt, Option.some.injEq] at h
    subst h
    exact ⟨[], rfl, (fun _ hi => nomatch hi), rfl, (eq_nil_At p).symm⟩
  | e :: es, p, bs, hfit, h => by
    rw [List.flatMap_cons] at h
    obtain ⟨bs1, bs2, h1, h2, rfl⟩ := mb_listEvalBytesAt_append h
    dsimp only [nativeBinEntryRodataItems, RodataItem.listEvalBytesAt, RodataItem.evalBytesAt,
      bind, Option.bind, pure] at h1
    cases htr : ro.addr e.roNameSym with
    | none => rw [htr] at h1; cases h1
    | some pTrig =>
      rw [htr] at h1
      cases hfn : ro.codeAddr e.fnSym with
      | none => rw [hfn] at h1; cases h1
      | some pFn =>
        rw [hfn] at h1
        have h1eq := Option.some.inj h1
        let v0 : NativeBinEntryVal :=
          { trigPtr := pTrig, trigLen := BitVec.ofNat 64 e.triggerName.utf8ByteSize
          , fnPtr := pFn, maxWork := BitVec.ofNat 64 e.maxWorkCap
          , outLen := BitVec.ofNat 64 e.outLen }
        have hbs1 : bs1 = u64ToLeBytes v0.trigPtr ++ u64ToLeBytes v0.trigLen ++
            u64ToLeBytes v0.fnPtr ++ u64ToLeBytes v0.maxWork ++ u64ToLeBytes v0.outLen := by
          simpa [v0, List.append_assoc, show (0 : Int64).toBitVec = 0#64 from rfl] using h1eq.symm
        have hbs1Len : bs1.length = 40 := by rw [hbs1]; rfl
        have hfit' : es.length * 40 ≤ 2 ^ 64 := by simp at hfit; omega
        obtain ⟨vals', hlen', hall', hbs2Len, hmem'⟩ :=
          mb_evalBytesAt_tableItems ro es (p + 40#64) bs2 hfit' h2
        have hEntry : Eq (bs1.At p) = lkSfNativeBinEntryMem p v0 := by
          rw [hbs1, List.append_assoc, List.append_assoc, List.append_assoc,
            eq_append_At _ _ _ (by simp [u64ToLeBytes_length]),
            eq_append_At _ _ _ (by simp [u64ToLeBytes_length]),
            eq_append_At _ _ _ (by simp [u64ToLeBytes_length]),
            eq_append_At _ _ _ (by simp [u64ToLeBytes_length])]
          simp only [u64ToLeBytes_length, mb_eq_u64ToLeBytes_at_eq_cell64, lkSfNativeBinEntryMem,
            BitVec.add_assoc, show (8#64 : BitVec 64) + 8#64 = 16#64 by decide,
            show (16#64 : BitVec 64) + 8#64 = 24#64 by decide,
            show (24#64 : BitVec 64) + 8#64 = 32#64 by decide, sep_assoc]
        refine ⟨v0 :: vals', by simp [hlen'], ?_,
          by simp only [List.length_append, List.length_cons, hbs1Len, hbs2Len]; omega, ?_⟩
        · intro i hi
          cases i with
          | zero => exact ⟨htr, rfl, hfn, rfl, rfl⟩
          | succ j => exact hall' j (Nat.lt_of_succ_lt_succ hi)
        · rw [eq_append_At p bs1 bs2 (by rw [hbs1Len, hbs2Len]; simp at hfit; omega),
            hbs1Len, hmem', hEntry]; rfl

private theorem mb_rodataMemAt_trigs_elim {ro : RoState} :
    ∀ (es : List NativeBinTableEntry) (vals : List NativeBinEntryVal)
      (hlen : vals.length = es.length)
      (_haddr : ∀ i (hi : i < es.length),
        ro.addr (es[i]'hi).roNameSym = some (vals[i]'(hlen ▸ hi)).trigPtr)
      {R : Mem 64 → Prop} {m : Mem 64},
      (rodataMemAt ro.addr ro.codeAddr
        (es.map fun e => RodataDef.ofBytes e.roNameSym e.triggerName.toUTF8 1 false) ⋆ R) m →
      (SfNativeBinTrigsMem (vals.zip (es.map fun e => e.triggerName.toUTF8.data.toList)) ⋆ R) m
  | [], [], _, _, _, _, hm => hm
  | e :: es, v :: vals, hlen, haddr, R, m, hm => by
    simp only [List.map_cons, List.zip_cons_cons, SfNativeBinTrigsMem] at hm ⊢
    obtain ⟨p, bs, ha, he, hm1⟩ := mb_rodataMemAt_cons_elim hm
    have hbs : bs = e.triggerName.toUTF8.data.toList := mb_evalBytesAt_single_bytes he
    have hp := Option.some.inj (ha.symm.trans (haddr 0 (Nat.zero_lt_succ _)))
    subst hp; subst hbs
    have hm1' : (rodataMemAt ro.addr ro.codeAddr
        (es.map fun e => RodataDef.ofBytes e.roNameSym e.triggerName.toUTF8 1 false) ⋆
        (bytes v.trigPtr e.triggerName.toUTF8.data.toList ⋆ R)) m := by
      change (bytes v.trigPtr e.triggerName.toUTF8.data.toList ⋆ _) m at hm1
      framecalc using hm1
    have ih := mb_rodataMemAt_trigs_elim es vals (Nat.succ.inj hlen)
      (fun i hi => haddr (i + 1) (Nat.succ_lt_succ hi)) hm1'
    framecalc using ih

private theorem mb_mv_kissat_len_eq : mv_kissat.length = 2018 := by t_kernel_rfl

/-- **Master V2 Multi-Binary `.rodata` + `.data.rel.ro` Extraction (`<= std3`):**
Extracts ALL 6 trigger strings + `6`-entry `SfNativeBinTableMem ro multi6VerifiedBins tblPtr` +
`lk_sf_native_bin_count = 6` + baked-in `mv_kissat` (`2018 B`) + `lk_sf_v2_builtin_mv_len_val =
2018` simultaneously separated (`⋆`) in `ro.mem`, plus per-entry address witnesses for all `6`
statically linked solvers! -/
theorem rodataMemAt_extract_v2MultiBinTable_and_builtinMv {ro : RoState}
    (hconf : RoConformsAt lkSfV2MultiBinMod ro) :
    ∃ (tblPtr cntPtr mvPtr mvLenPtr : BitVec 64)
      (vals : List NativeBinEntryVal) (hlen : vals.length = 6) (R : Mem 64 → Prop),
      ro.addr "lk_sf_native_bin_table" = some tblPtr ∧
      ro.addr "lk_sf_native_bin_count" = some cntPtr ∧
      ro.addr "lk_sf_v2_builtin_mv_bytes" = some mvPtr ∧
      ro.addr "lk_sf_v2_builtin_mv_len_val" = some mvLenPtr ∧
      mv_kissat.length = 2018 ∧
      ((SfNativeBinTableMem ro multi6VerifiedBins tblPtr ⋆ cell64 cntPtr 6#64) ⋆
       (bytes mvPtr mv_kissat ⋆ cell64 mvLenPtr 2018#64) ⋆ R) ro.mem ∧
      (∀ i (hi : i < 6),
        let e := multi6TableEntries[i]'hi; let v := vals[i]'(hlen ▸ hi)
        ro.addr e.roNameSym = some v.trigPtr ∧
        v.trigLen = BitVec.ofNat 64 e.triggerName.utf8ByteSize ∧
        ro.codeAddr e.fnSym = some v.fnPtr ∧
        v.maxWork = BitVec.ofNat 64 e.maxWorkCap ∧ v.outLen = 0#64) := by
  obtain ⟨_, R0, hm0⟩ := hconf
  let trigDefs : List RodataDef :=
    multi6TableEntries.map fun e => RodataDef.ofBytes e.roNameSym e.triggerName.toUTF8 1 false
  let tailDefs : List RodataDef :=
    [ { name := "lk_sf_native_bin_table", align := 8
      , items := multi6TableEntries.flatMap nativeBinEntryRodataItems, isGlobal := true }
    , { name := "lk_sf_native_bin_count", align := 8
      , items := [.bytes (ByteArray.mk (u64ToLeBytes 6#64).toArray)], isGlobal := true }
    , { name := "lk_sf_v2_builtin_mv_bytes", align := 8
      , items := [.bytes (ByteArray.mk mv_kissat.toArray)], isGlobal := true }
    , { name := "lk_sf_v2_builtin_mv_len_val", align := 8
      , items := [.bytes (ByteArray.mk (u64ToLeBytes 2018#64).toArray)], isGlobal := true } ]
  have hroEq : lkSfV2MultiBinMod.rodata = trigDefs ++ tailDefs := by
    have hne : mv_kissat.isEmpty = false := by decide
    unfold lkSfV2MultiBinMod lkSfV2FullModWithRodata mkLkSfV2NativeBinRodataDefs
      mkNativeBinRodataDefs mkLkSfV2BuiltinMvRodataDefs
    dsimp only [trigDefs, tailDefs]; rw [hne, mb_mv_kissat_len_eq]
    simp only [List.append_assoc, List.cons_append, List.nil_append]; rfl
  rw [hroEq, mb_rodataMemAt_append] at hm0
  have hmTail : (rodataMemAt ro.addr ro.codeAddr tailDefs ⋆
      (rodataMemAt ro.addr ro.codeAddr trigDefs ⋆ R0)) ro.mem := by framecalc using hm0
  dsimp only [tailDefs] at hmTail
  obtain ⟨tblPtr, bsTbl, haTbl, heTbl, hm1⟩ := mb_rodataMemAt_cons_elim hmTail
  obtain ⟨cntPtr, bsCnt, haCnt, heCnt, hm2⟩ :=
    mb_rodataMemAt_cons_elim (show (rodataMemAt _ _ _ ⋆ _) ro.mem by framecalc using hm1)
  obtain ⟨mvPtr, bsMv, haMv, heMv, hm3⟩ :=
    mb_rodataMemAt_cons_elim (show (rodataMemAt _ _ _ ⋆ _) ro.mem by framecalc using hm2)
  obtain ⟨mvLenPtr, bsMvL, haMvL, heMvL, hm4⟩ :=
    mb_rodataMemAt_cons_elim (show (rodataMemAt _ _ _ ⋆ _) ro.mem by framecalc using hm3)
  obtain ⟨vals, hlen, hall, _, htblMemEq⟩ :=
    mb_evalBytesAt_tableItems ro multi6TableEntries tblPtr bsTbl (by decide) heTbl
  have hbsCnt : bsCnt = u64ToLeBytes 6#64 := by simpa using mb_evalBytesAt_single_bytes heCnt
  have hbsMv : bsMv = mv_kissat := by simpa using mb_evalBytesAt_single_bytes heMv
  have hbsMvL : bsMvL = u64ToLeBytes 2018#64 := by simpa using mb_evalBytesAt_single_bytes heMvL
  subst hbsCnt; subst hbsMv; subst hbsMvL
  have hm4' : (Eq ((u64ToLeBytes 2018#64).At mvLenPtr) ⋆
      (rodataMemAt ro.addr ro.codeAddr [] ⋆ (bytes mvPtr mv_kissat ⋆
        (Eq ((u64ToLeBytes 6#64).At cntPtr) ⋆ (Eq (bsTbl.At tblPtr) ⋆
          (rodataMemAt ro.addr ro.codeAddr trigDefs ⋆ R0)))))) ro.mem := hm4
  rw [htblMemEq, mb_eq_u64ToLeBytes_at_eq_cell64, mb_eq_u64ToLeBytes_at_eq_cell64] at hm4'
  have hmTrigs := mb_rodataMemAt_trigs_elim multi6TableEntries vals hlen (fun i hi => (hall i hi).1)
    (show (rodataMemAt ro.addr ro.codeAddr trigDefs ⋆
        (lkSfNativeBinTableMem tblPtr vals ⋆ cell64 cntPtr 6#64 ⋆
         bytes mvPtr mv_kissat ⋆ cell64 mvLenPtr 2018#64 ⋆
         rodataMemAt ro.addr ro.codeAddr [] ⋆ R0)) ro.mem by framecalc using hm4')
  let pairs := vals.zip (multi6TableEntries.map fun e => e.triggerName.toUTF8.data.toList)
  have hpairsFst : pairs.map Prod.fst = vals :=
    List.map_fst_zip (by simp [hlen, multi6TableEntries])
  have hmPacked :
      (((lkSfNativeBinTableMem tblPtr (pairs.map Prod.fst) ⋆ SfNativeBinTrigsMem pairs) ⋆
        cell64 cntPtr 6#64) ⋆ (bytes mvPtr mv_kissat ⋆ cell64 mvLenPtr 2018#64) ⋆
       (rodataMemAt ro.addr ro.codeAddr [] ⋆ R0)) ro.mem := by
    rw [hpairsFst]; framecalc using hmTrigs
  have hTrigsLenOk : multi6TableEntries.all (fun e =>
      e.triggerName.toUTF8.data.toList.length ==
        (BitVec.ofNat 64 e.triggerName.utf8ByteSize).toNat) = true := by t_kernel_rfl
  have hImp : ∀ m,
      (lkSfNativeBinTableMem tblPtr (pairs.map Prod.fst) ⋆ SfNativeBinTrigsMem pairs) m →
      SfNativeBinTableMem ro multi6VerifiedBins tblPtr m := by
    intro m hm
    refine ⟨by decide, pairs,
      by simp [pairs, hlen, multi6TableEntries, multi6VerifiedBins], ?_, hm⟩
    intro i hi hiE
    have hi6 : i < 6 := hi
    obtain ⟨_, htl, hfn, hmw, hout⟩ := hall i hi6
    rw [show pairs[i]'hiE =
        (vals[i]'(hlen ▸ hi6), (multi6TableEntries[i]'hi6).triggerName.toUTF8.data.toList) by
      simp [pairs]; rfl]
    have hfnSym : (multi6TableEntries[i]'hi6).fnSym = (multi6VerifiedBins[i]'hi).fn := by
      match i, hi6 with | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ => rfl | _ + 6, h => omega
    have hmwEq :
        (multi6TableEntries[i]'hi6).maxWorkCap = (multi6VerifiedBins[i]'hi).maxWorkCap := by
      match i, hi6 with | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ => rfl | _ + 6, h => omega
    have hout0 : (multi6TableEntries[i]'hi6).outLen = 0 := by
      match i, hi6 with | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ => rfl | _ + 6, h => omega
    have htl1 := List.all_eq_true.mp hTrigsLenOk (multi6TableEntries[i]'hi6) (List.getElem_mem hi6)
    exact ⟨hfnSym ▸ hfn, hmwEq ▸ hmw, by rw [hout, hout0],
      by rw [htl]; exact beq_iff_eq.mp htl1, BitVec.isLt _⟩
  refine ⟨tblPtr, cntPtr, mvPtr, mvLenPtr, vals, hlen, rodataMemAt ro.addr ro.codeAddr [] ⋆ R0,
    haTbl, haCnt, haMv, haMvL, mb_mv_kissat_len_eq, ?_, fun i hi => ?_⟩
  · rcases sep_iff.mp hmPacked with ⟨mAB, mR, huAB, hdAB, hAB, hR⟩
    rcases sep_iff.mp hAB with ⟨mA, mB, huA, hdA, hA, hB⟩
    rcases sep_iff.mp hA with ⟨mA1, mA2, huA1, hdA1, hA1, hA2⟩
    exact sep_iff.mpr ⟨mAB, mR, huAB, hdAB, sep_iff.mpr ⟨mA, mB, huA, hdA,
      sep_iff.mpr ⟨mA1, mA2, huA1, hdA1, hImp mA1 hA1, hA2⟩, hB⟩, hR⟩
  · obtain ⟨h1, h2, h3, h4, h5⟩ := hall i hi
    have hout0 : (multi6TableEntries[i]'hi).outLen = 0 := by
      match i, hi with | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ => rfl | _ + 6, h => omega
    exact ⟨h1, h2, h3, h4, by rw [h5, hout0]⟩

/-- Extract baked-in `mv_kissat` (`2018 B`) + `lk_sf_v2_builtin_mv_len_val = 2018` from `ro.mem`. -/
theorem rodataMemAt_extract_v2MultiBinBuiltinMv {ro : RoState}
    (hconf : RoConformsAt lkSfV2MultiBinMod ro) :
    ∃ (mvPtr mvLenPtr : BitVec 64) (R : Mem 64 → Prop),
      ro.addr "lk_sf_v2_builtin_mv_bytes" = some mvPtr ∧
      ro.addr "lk_sf_v2_builtin_mv_len_val" = some mvLenPtr ∧
      mv_kissat.length = 2018 ∧
      ((bytes mvPtr mv_kissat ⋆ cell64 mvLenPtr 2018#64) ⋆ R) ro.mem := by
  obtain ⟨tblPtr, cntPtr, mvPtr, mvLenPtr, _, _, R, _, _, haMv, haMvL, hlen, hm, _⟩ :=
    rodataMemAt_extract_v2MultiBinTable_and_builtinMv hconf
  exact ⟨mvPtr, mvLenPtr,
    (SfNativeBinTableMem ro multi6VerifiedBins tblPtr ⋆ cell64 cntPtr 6#64) ⋆ R,
    haMv, haMvL, hlen, by framecalc using hm⟩

private theorem mb_codeAddr_ne_zero_of_check {img : RoCodeImage} {syms : List Sym}
    (hchk : checkCodeOffsetsPosGen img syms = true) (baseAddr : Int64)
    (hfit : baseAddr.toUInt64.toNat + img.text.size < 2 ^ 64) :
    ∀ s ∈ syms, ∃ p : BitVec 64,
      (img.roStateAtWith baseAddr (fun _ => none)).codeAddr s = some p ∧ p ≠ 0#64 := by
  dsimp only [checkCodeOffsetsPosGen] at hchk
  obtain ⟨hszB, hallB⟩ := Bool.and_eq_true _ _ |>.mp hchk
  have hcodeLe : img.codeSize ≤ img.text.size := of_decide_eq_true hszB
  intro s hs; have hall := List.all_eq_true.mp hallB s hs
  cases he : img.entry? s with
  | none => rw [he] at hall; cases hall
  | some off =>
    rw [he] at hall; obtain ⟨h0, hlt⟩ := of_decide_eq_true hall
    refine ⟨baseAddr.toBitVec + BitVec.ofNat 64 off,
      by simp [RoCodeImage.roStateAtWith, RoCodeImage.codeAddrAt, he], fun hz => ?_⟩
    have htn := congrArg BitVec.toNat hz
    rw [BitVec.toNat_add, show baseAddr.toBitVec.toNat = baseAddr.toUInt64.toNat from rfl,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at htn
    simp at htn; omega

/-- From any built `1,461`-fn V2 multi-binary `RoCodeImage`, extracts
`LkSfV2MultiBinCodeAddrsNonNull`, `RoConformsAt lkSfV2MultiBinMod ro`, and spatially-disjoint
`6`-entry table + count `6` + `mv_kissat` + `mv_len` in `ro.mem` at every 4 KiB-aligned
non-wrapping `baseAddr`. -/
theorem ro_v2MultiBin_codeAddrs_and_rodata_of_built {img : RoCodeImage}
    (hbuilt : lkSfV2MultiBinX64Built img)
    (baseAddr : Int64) (halign : baseAddr.toUInt64.toNat % 4096 = 0)
    (hfit : baseAddr.toUInt64.toNat + img.text.size < 2 ^ 64) :
    let ro := img.roStateAtWith baseAddr (fun _ => none)
    LkSfV2MultiBinCodeAddrsNonNull ro ∧ RoConformsAt lkSfV2MultiBinMod ro ∧
    ∃ (tblPtr cntPtr mvPtr mvLenPtr : BitVec 64)
      (vals : List NativeBinEntryVal) (hlen : vals.length = 6) (R : Mem 64 → Prop),
      ro.addr "lk_sf_native_bin_table" = some tblPtr ∧
      ro.addr "lk_sf_native_bin_count" = some cntPtr ∧
      ro.addr "lk_sf_v2_builtin_mv_bytes" = some mvPtr ∧
      ro.addr "lk_sf_v2_builtin_mv_len_val" = some mvLenPtr ∧
      mv_kissat.length = 2018 ∧
      ((SfNativeBinTableMem ro multi6VerifiedBins tblPtr ⋆ cell64 cntPtr 6#64) ⋆
       (bytes mvPtr mv_kissat ⋆ cell64 mvLenPtr 2018#64) ⋆ R) ro.mem ∧
      (∀ i (hi : i < 6),
        let e := multi6TableEntries[i]'hi; let v := vals[i]'(hlen ▸ hi)
        ro.addr e.roNameSym = some v.trigPtr ∧
        v.trigLen = BitVec.ofNat 64 e.triggerName.utf8ByteSize ∧
        ro.codeAddr e.fnSym = some v.fnPtr ∧ v.fnPtr ≠ 0#64 ∧
        v.maxWork = BitVec.ofNat 64 e.maxWorkCap ∧ v.outLen = 0#64) := by
  intro ro
  have hA := mb_codeAddr_ne_zero_of_check hbuilt.2.2.2.2.1 baseAddr hfit
  have hB := mb_codeAddr_ne_zero_of_check hbuilt.2.2.2.2.2 baseAddr hfit
  have hSubE : ∀ s ∈ lkSfV2ExtraCodeSyms, s ∈ lkSfV2MultiBinExtraCodeSyms := by
    have hc : lkSfV2ExtraCodeSyms.all
        (fun s => lkSfV2MultiBinExtraCodeSyms.contains s) = true := by t_kernel_rfl
    intro s hs; exact List.contains_iff_mem.mp (List.all_eq_true.mp hc s hs)
  have hAddrs : LkSfV2MultiBinCodeAddrsNonNull ro :=
    ⟨⟨hA, fun s hs => hB s (hSubE s hs)⟩, fun s hs => hB s (List.mem_append_right _ hs)⟩
  have hconf : RoConformsAt lkSfV2MultiBinMod ro :=
    (RoImgConformsAt.of_check hbuilt.2.2.2.1) baseAddr halign hfit
  obtain ⟨tblPtr, cntPtr, mvPtr, mvLenPtr, vals, hlen, R,
      haTbl, haCnt, haMv, haMvL, hmvLen, hm, hall⟩ :=
    rodataMemAt_extract_v2MultiBinTable_and_builtinMv hconf
  refine ⟨hAddrs, hconf, tblPtr, cntPtr, mvPtr, mvLenPtr, vals, hlen, R,
    haTbl, haCnt, haMv, haMvL, hmvLen, hm, fun i hi => ?_⟩
  obtain ⟨h1, h2, h3, h4, h5⟩ := hall i hi
  have hfnMem : (multi6TableEntries[i]'hi).fnSym ∈ multi6EntrySyms := by
    match i, hi with
    | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ =>
      simp [multi6TableEntries, multi6EntrySyms, VerifiedNativeBin.toTableEntry,
        bvSolveVerifiedBin, cecVerifiedBin, cecFdVerifiedBin, ariscaVerifiedBin,
        lratVerifiedBin, orderVerifiedBin]
    | _ + 6, h => omega
  obtain ⟨_, hpFn, hpNe⟩ := hAddrs.2 _ hfnMem
  exact ⟨h1, h2, h3, (Option.some.inj (h3.symm.trans hpFn)) ▸ hpNe, h4, h5⟩

/-! ## 4. V2 Multi-Binary `CodeSpecEnv`s & Compact DAG Extern-Resolution Plumbing -/

/-- Layer-3b Pass-1 `CbCore` multi-binary indirect-call `CodeSpecEnv` (`≤ 4096 B`): dispatches ALL
`6` statically linked 3-`ByteArray` verified solvers (`multi6VerifiedBins`) OR `Ψjit`! -/
@[expose] def lkSfV2MultiBinCbCoreCodeSpec (Ψjit : RoState → CodeSpecEnv) (ro : RoState) :
    CodeSpecEnv :=
  fun p as bs xs m Q X =>
    lkSfNativeBinsCodeSpec ro multi6VerifiedBins p as bs xs m Q X ∨
    Ψjit ro p as bs xs m Q X

/-- Layer-3b Pass-2 `Post` multi-binary indirect-call `CodeSpecEnv` (`≤ 8_257_536 B`): all `5`
`LkAddDeclTcOps` callbacks + `lk_sf_v2_accel_cb` + `lk_sf_corevm_exec_cb` +
`lkSfV2MultiBinCbCoreCodeSpec Ψjit`! -/
@[expose] def lkSfV2MultiBinAdCodeSpec (Γplain Γ : RoState → Env) (Ψjit : RoState → CodeSpecEnv)
    (ro : RoState) : CodeSpecEnv :=
  fun p as bs xs m Q X =>
    (∃ g ∈ lkSfV2AdCbSrc_fns, ro.codeAddr g.name = some p ∧
      ∃ (has : g.as = as) (hbs : g.rs = bs), Γ ro g.name g.as g.rs (has ▸ xs) m (hbs ▸ Q) X) ∨
    (ro.codeAddr "lk_sf_v2_ad_add_inductive" = some p ∧
      ∃ (has : lk_sf_v2_ad_add_inductive.as = as) (hbs : lk_sf_v2_ad_add_inductive.rs = bs),
        Γ ro "lk_sf_v2_ad_add_inductive" lk_sf_v2_ad_add_inductive.as lk_sf_v2_ad_add_inductive.rs
          (has ▸ xs) m (hbs ▸ Q) X) ∨
    (ro.codeAddr "lk_sf_v2_accel_cb" = some p ∧
      ∃ (has : [i64, i64, i64, i64] = as) (hbs : [i64] = bs),
        Γplain ro "lk_sf_v2_accel_cb" [i64, i64, i64, i64] [i64] (has ▸ xs) m (hbs ▸ Q) X) ∨
    (ro.codeAddr "lk_sf_corevm_exec_cb" = some p ∧
      ∃ (has : [i64, i64, i64, i64, i64, i64] = as) (hbs : [i32] = bs),
        Γ ro "lk_sf_corevm_exec_cb" [i64, i64, i64, i64, i64, i64] [i32]
          (has ▸ xs) m (hbs ▸ Q) X) ∨
    lkSfV2MultiBinCbCoreCodeSpec Ψjit ro p as bs xs m Q X

private def mbFlatAt? : List TFlatFn → Nat → Option TFlatFn
  | [], _ => none | x :: _, 0 => some x | _ :: xs, n + 1 => mbFlatAt? xs n
private theorem mbFlatAt?_mem : ∀ {xs : List TFlatFn} {n : Nat} {x : TFlatFn},
    mbFlatAt? xs n = some x → x ∈ xs
  | _ :: _, 0, _, h => by cases h; exact List.Mem.head _
  | _ :: _, _ + 1, _, h => List.Mem.tail _ (mbFlatAt?_mem h)
private def mbCheckZip {α β : Type} (f : α → β → Bool) : List α → List β → Bool
  | [], [] => true | a :: as, b :: bs => f a b && mbCheckZip f as bs | _, _ => false
private theorem mbCheckZip_mem {α β : Type} {f : α → β → Bool} :
    ∀ {xs : List α} {ys : List β}, mbCheckZip f xs ys = true → ∀ x ∈ xs, ∃ y, f x y = true
  | [], [], _, _, hx => nomatch hx
  | [], _ :: _, h, _, _ => by cases h
  | _ :: _, [], h, _, _ => by cases h
  | _ :: _, y0 :: _, h, x, hx => by
    dsimp only [mbCheckZip] at h; obtain ⟨h0, hr⟩ := Bool.and_eq_true _ _ |>.mp h
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact ⟨y0, h0⟩
    · exact mbCheckZip_mem hr x hx'
private def mbCheckFlat (tfs : List TFlatFn) (b : Nat) (p : SigEntry × Nat) (idx : Nat) : Bool :=
  (Nat.ble b p.2 && Nat.ble p.2 8388608) &&
  (match mbFlatAt? tfs idx with
   | some tf => SigEntry.beq (tf.name, tf.as, tf.rs) p.1
   | none => false)
private theorem mbCheckFlat_sound {fns : List Fn} {tfs : List TFlatFn} {b : Nat}
    (hflat : fns = tfs.map TFlatFn.toFn) {p : SigEntry × Nat} {idx : Nat}
    (h : mbCheckFlat tfs b p idx = true) :
    (∃ f ∈ fns, f.name = p.1.1 ∧ f.as = p.1.2.1 ∧ f.rs = p.1.2.2 ∧ b ≤ p.2) ∧
    p.2 + x64Target.frame.raBytes ≤ 2 ^ 64 := by
  dsimp only [mbCheckFlat] at h
  obtain ⟨hbnds, hsig⟩ := Bool.and_eq_true _ _ |>.mp h
  obtain ⟨hge, hle⟩ := Bool.and_eq_true _ _ |>.mp hbnds
  cases hget : mbFlatAt? tfs idx with
  | none => rw [hget] at hsig; cases hsig
  | some tf =>
    rw [hget] at hsig; have heq := SigEntry.beq_iff_eq.mp hsig
    cases p with | mk s bd => cases s with | mk nm ar => cases ar with | mk as rs =>
    cases heq; have hleN : bd ≤ 8388608 := Nat.le_of_ble_eq_true hle
    exact ⟨⟨tf.toFn, hflat ▸ List.mem_map.mpr ⟨tf, mbFlatAt?_mem hget, rfl⟩,
      rfl, rfl, rfl, Nat.le_of_ble_eq_true hge⟩, by change bd + 8 ≤ 2 ^ 64; omega⟩
private theorem mb_extEq {ext : List (SigEntry × Nat)} (h : (ext.map (·.1.1)).Nodup) :
    ∀ p ∈ ext, ∀ q ∈ ext, p.1.1 = q.1.1 → p.2 = q.2 :=
  fun p hp q hq hnm => congrArg Prod.snd (eq_of_map_nodup_multi h p hp q hq hnm)
private theorem mb_extDisj {ext : List (SigEntry × Nat)} {fns : List Fn}
    (h : (ext.map (·.1.1) ++ fns.map Fn.name).Nodup) :
    ∀ p ∈ ext, p.1.1 ∉ fns.map Fn.name :=
  fun p hp hy => (List.nodup_append.mp h).2.2 p.1.1 (List.mem_map_of_mem hp) p.1.1 hy rfl
private theorem mb_tcWf {M : List Fn}
    (hflat : ∀ f ∈ M, f ∈ lkSfV2TcX64FlatFns.map TFlatFn.toFn) :
    ∀ f ∈ M, f.Wf := fun f hf => by
  obtain ⟨tf, _, rfl⟩ := List.mem_map.mp (hflat f hf); exact Func.wf_of_denote tf.body rfl
private theorem mb_tcLeg {M : List Fn}
    (hflat : ∀ f ∈ M, f ∈ lkSfV2TcX64FlatFns.map TFlatFn.toFn) :
    ∀ f ∈ M, x64LegalTarget.legalSig f.as = f.as ∧ x64LegalTarget.legalSig f.rs = f.rs := by
  have hc : lkSfV2TcX64FlatFns.all (fun tf =>
      (x64LegalTarget.legalSig tf.as == tf.as) &&
      (x64LegalTarget.legalSig tf.rs == tf.rs)) = true := by t_kernel_rfl
  intro f hf; obtain ⟨tf, htf, rfl⟩ := List.mem_map.mp (hflat f hf)
  obtain ⟨ha, hr⟩ := Bool.and_eq_true _ _ |>.mp (List.all_eq_true.mp hc tf htf)
  exact ⟨beq_iff_eq.mp ha, beq_iff_eq.mp hr⟩

private def mbL2AndExtBst : FastStrBst := by_elab
  return mkFastStrBstExpr
    ((sccOrder lkSfTcEngine_fns).flatten.map Fn.name ++ lkSfV2TcX64ExtSigs.map Prod.fst)
private def mbExt1bAndFnBst : FastStrBst := by_elab
  return mkFastStrBstExpr (lkSfV2AccX64Ext0.map (·.1.1) ++ lkSfAccHook_fns.map Fn.name)
private def mbExt2nbAndFnBst : FastStrBst := by_elab
  return mkFastStrBstExpr (lkSfV2NbHelperX64Ext0.map (·.1.1) ++ lkSfV2NbHelper_fns.map Fn.name)
private def mbExtCbCoreAndFnBst : FastStrBst := by_elab
  return mkFastStrBstExpr (lkSfV2CbCoreX64Ext0.map (·.1.1) ++ lkSfV2CbCoreMod.fns.map Fn.name)
private def mbExt3bAndFnBst : FastStrBst := by_elab
  return mkFastStrBstExpr (lkSfV2AdX64Ext0.map (·.1.1) ++ lkSfV2AdLayerCodeMod.fns.map Fn.name)

private theorem mbL2AndExt_nodup :
    (lkSfV2TcX64FlatFns.map TFlatFn.name ++ lkSfV2TcX64ExtSigs.map Prod.fst).Nodup :=
  nodup_of_left_inv (fun s => mbL2AndExtBst.lookup s) _ 0 (by t_kernel_rfl)
private theorem mbExt1b_nodup :
    (lkSfV2AccX64Ext0.map (·.1.1) ++ lkSfAccHookMod.fns.map Fn.name).Nodup := by
  rw [mbAcc_fns_eq_flat, List.map_map]
  exact nodup_of_left_inv (fun s => mbExt1bAndFnBst.lookup s) _ 0 (by t_kernel_rfl)
private theorem mbExt2nb_nodup :
    (lkSfV2NbHelperX64Ext0.map (·.1.1) ++ lkSfV2NbHelperMod.fns.map Fn.name).Nodup := by
  rw [mbNbHelper_fns_eq_flat, List.map_map]
  exact nodup_of_left_inv (fun s => mbExt2nbAndFnBst.lookup s) _ 0 (by t_kernel_rfl)
private theorem mbExtSync_nodup :
    (lkSfV2SyncX64PlainExt0.map (·.1.1) ++ lkSfV2SyncMod.fns.map Fn.name).Nodup :=
  listNodup_nodup (by t_kernel_rfl : listNodup _ = true)
private theorem mbExtCbCore_nodup :
    (lkSfV2CbCoreX64Ext0.map (·.1.1) ++ lkSfV2CbCoreMod.fns.map Fn.name).Nodup := by
  rw [lkSfV2CbCoreX64MatMod_fns_eq.symm.trans lkSfV2CbCoreX64MatMod_fns_flat_eq, List.map_map]
  exact nodup_of_left_inv (fun s => mbExtCbCoreAndFnBst.lookup s) _ 0 (by t_kernel_rfl)
private theorem mbExtAccelCb_nodup :
    (lkSfV2AccelCbX64Ext0.map (·.1.1) ++ lkSfV2AccelCbMod.fns.map Fn.name).Nodup :=
  listNodup_nodup (by t_kernel_rfl : listNodup _ = true)
private theorem mbExt3b_nodup :
    (lkSfV2AdX64Ext0.map (·.1.1) ++ lkSfV2AdLayerCodeMod.fns.map Fn.name).Nodup := by
  rw [mbAd_fns_eq_flat, List.map_map]
  exact nodup_of_left_inv (fun s => mbExt3bAndFnBst.lookup s) _ 0 (by t_kernel_rfl)
private theorem mbRt_fns_nodup : (lkSfRtLiveMod.fns.map Fn.name).Nodup := by
  rw [mbRt_fns_eq_flat, List.map_map]
  exact nodup_of_left_inv (fun s => lkSfRtX64NamesBst.lookup s) _ 0 (by t_kernel_rfl)
private theorem mbNbHelper_fns_nodup : (lkSfV2NbHelperMod.fns.map Fn.name).Nodup :=
  listNodup_nodup (by t_kernel_rfl : listNodup _ = true)
private theorem mbSync_fns_nodup : (lkSfV2SyncMod.fns.map Fn.name).Nodup :=
  listNodup_nodup (by t_kernel_rfl : listNodup _ = true)
private theorem mbCbCore_fns_nodup : (lkSfV2CbCoreMod.fns.map Fn.name).Nodup :=
  listNodup_nodup (by t_kernel_rfl : listNodup _ = true)
private theorem mbAccelCb_fns_nodup : (lkSfV2AccelCbMod.fns.map Fn.name).Nodup :=
  listNodup_nodup (by t_kernel_rfl : listNodup _ = true)
private theorem mbExt0Eq : lkSfAccX64Ext0 = lkSfV2AccX64Ext0 := by t_kernel_rfl
private theorem mbExt2PlainEq : ∀ p ∈ lkSfV2TcX64PlainExtBounds, ∀ q ∈ lkSfV2TcX64PlainExtBounds,
    p.1.1 = q.1.1 → p.2 = q.2 :=
  mb_extEq (by
    rw [show lkSfV2TcX64PlainExtBounds.map (·.1.1) = lkSfV2TcX64ExtSigs.map Prod.fst by
      t_kernel_rfl]
    exact (List.nodup_append.mp mbL2AndExt_nodup).2.1)
private theorem mbExt2Eq : ∀ p ∈ lkSfV2TcX64ExtBounds, ∀ q ∈ lkSfV2TcX64ExtBounds,
    p.1.1 = q.1.1 → p.2 = q.2 :=
  mb_extEq (by
    rw [show lkSfV2TcX64ExtBounds.map (·.1.1) = lkSfV2TcX64ExtSigs.map Prod.fst by t_kernel_rfl]
    exact (List.nodup_append.mp mbL2AndExt_nodup).2.1)

private meta def mkMbSrc (lists : List (List String)) (ext : List (SigEntry × Nat)) :
    List (Nat × Nat) :=
  ext.map fun p =>
    let rec go (t : Nat) : List (List String) → Nat × Nat
      | [] => (t, 0)
      | l :: ls => match l.findIdx? (· == p.1.1) with | some i => (t, i) | none => go (t + 1) ls
    go 0 lists

private def mbExt1bSrc : List (Nat × Nat) := by_elab
  return Lean.toExpr (mkMbSrc [lkSfRtLive_fns.map Fn.name] lkSfV2AccX64Ext0)
private def mbExt2nbSrc : List (Nat × Nat) := by_elab
  return Lean.toExpr (mkMbSrc [lkSfRtLive_fns.map Fn.name, lkSfAccHook_fns.map Fn.name]
    lkSfV2NbHelperX64Ext0)
private def mbExt2Src : List (Nat × Nat) := by_elab
  return Lean.toExpr (mkMbSrc [lkSfRtLive_fns.map Fn.name, lkSfAccHook_fns.map Fn.name]
    lkSfV2TcX64ExtBounds)
private def mbExt2PlainSrc : List (Nat × Nat) := by_elab
  return Lean.toExpr (mkMbSrc [lkSfRtLive_fns.map Fn.name, lkSfAccHook_fns.map Fn.name]
    lkSfV2TcX64PlainExtBounds)
private def mbExtSyncSrc : List (Nat × Nat) := by_elab
  return Lean.toExpr (mkMbSrc [(sccOrder lkSfTcEngine_fns).flatten.map Fn.name]
    lkSfV2SyncX64PlainExt0)
private def mbExtCbCoreSrc : List (Nat × Nat) := by_elab
  return Lean.toExpr (mkMbSrc [lkSfRtLive_fns.map Fn.name, lkSfAccHook_fns.map Fn.name,
    (sccOrder lkSfTcEngine_fns).flatten.map Fn.name, lkSfV2NbHelper_fns.map Fn.name,
    lkSfV2SyncMod.fns.map Fn.name] lkSfV2CbCoreX64Ext0)
private def mbExtAccelCbSrc : List (Nat × Nat) := by_elab
  return Lean.toExpr (mkMbSrc [lkSfV2CbCoreMod.fns.map Fn.name] lkSfV2AccelCbX64Ext0)
private def mbExt3bSrc : List (Nat × Nat) := by_elab
  return Lean.toExpr (mkMbSrc [lkSfRtLive_fns.map Fn.name, lkSfAccHook_fns.map Fn.name,
    (sccOrder lkSfTcEngine_fns).flatten.map Fn.name, lkSfV2NbHelper_fns.map Fn.name]
    lkSfV2AdX64Ext0)

private theorem mb_hExt1bMem : ∀ p ∈ lkSfV2AccX64Ext0,
    (∃ f ∈ lkSfRtLiveMod.fns, f.name = p.1.1 ∧ f.as = p.1.2.1 ∧ f.rs = p.1.2.2 ∧ 1280 ≤ p.2) ∧
    p.2 + x64Target.frame.raBytes ≤ 2 ^ 64 := fun p hp => by
  have hc : mbCheckZip (fun p t => mbCheckFlat lkSfRtX64AllFlat 1280 p t.2)
      lkSfV2AccX64Ext0 mbExt1bSrc = true := by t_kernel_rfl
  obtain ⟨⟨_, idx⟩, h⟩ := mbCheckZip_mem hc p hp
  exact mbCheckFlat_sound mbRt_fns_eq_flat h

private theorem mb_hExt2nbMem : ∀ p ∈ lkSfV2NbHelperX64Ext0,
    ((∃ f ∈ lkSfRtLiveMod.fns, f.name = p.1.1 ∧ f.as = p.1.2.1 ∧ f.rs = p.1.2.2 ∧ 1280 ≤ p.2) ∨
     (∃ f ∈ lkSfAccHookMod.fns, f.name = p.1.1 ∧ f.as = p.1.2.1 ∧ f.rs = p.1.2.2 ∧ 1536 ≤ p.2 ∧
        lkSfV2AccX64Cert.bound f.name ≤ p.2)) ∧
    p.2 + x64Target.frame.raBytes ≤ 2 ^ 64 := fun p hp => by
  have hc : mbCheckZip (fun p tag => match tag.1 with
      | 0 => mbCheckFlat lkSfRtX64AllFlat 1280 p tag.2
      | _ => mbCheckFlat lkSfV2AccX64AllFlat 1536 p tag.2 &&
             Nat.ble ((lookupFnBound lkSfV2AccX64AllBnds p.1.1).getD 0) p.2)
      lkSfV2NbHelperX64Ext0 mbExt2nbSrc = true := by t_kernel_rfl
  obtain ⟨⟨tag, idx⟩, h⟩ := mbCheckZip_mem hc p hp
  cases tag with
  | zero => obtain ⟨hf, hfit⟩ := mbCheckFlat_sound mbRt_fns_eq_flat h; exact ⟨Or.inl hf, hfit⟩
  | succ _ =>
    obtain ⟨h1, hble⟩ := Bool.and_eq_true _ _ |>.mp h
    obtain ⟨⟨f, hf, hnm, ha, hr, hb⟩, hfit⟩ := mbCheckFlat_sound mbAcc_fns_eq_flat h1
    have hbd : lkSfV2AccX64Cert.bound f.name ≤ p.2 := by
      change (lookupFnBound (lkSfV2AccX64AllBnds ++ []) f.name).getD 0 ≤ p.2
      rw [List.append_nil, hnm]; exact Nat.le_of_ble_eq_true hble
    exact ⟨Or.inr ⟨f, hf, hnm, ha, hr, hb, hbd⟩, hfit⟩

private theorem mb_hExt2Gen {ext : List (SigEntry × Nat)} {src : List (Nat × Nat)} {b1b : Nat}
    (hc : mbCheckZip (fun p tag =>
      ((match tag.1 with | 0 => mbCheckFlat lkSfRtX64AllFlat 1280 p tag.2
                         | _ => mbCheckFlat lkSfV2AccX64AllFlat b1b p tag.2) &&
       (x64LegalTarget.legalSig p.1.2.1 == p.1.2.1) &&
       (x64LegalTarget.legalSig p.1.2.2 == p.1.2.2)) &&
      lkSfV2TcX64ExtSigs.all (fun s =>
        if s.1 == p.1.1 then (s.2.1 == p.1.2.1) && (s.2.2 == p.1.2.2) else true))
      ext src = true) :
    ∀ p ∈ ext,
      ((∃ f ∈ lkSfRtLiveMod.fns, f.name = p.1.1 ∧ f.as = p.1.2.1 ∧ f.rs = p.1.2.2 ∧ 1280 ≤ p.2) ∨
       (∃ f ∈ lkSfAccHookMod.fns, f.name = p.1.1 ∧ f.as = p.1.2.1 ∧ f.rs = p.1.2.2 ∧ b1b ≤ p.2)) ∧
      x64LegalTarget.legalSig p.1.2.1 = p.1.2.1 ∧ x64LegalTarget.legalSig p.1.2.2 = p.1.2.2 ∧
      (∀ e ∈ lkSfV2TcX64ExtSigs, e.1 = p.1.1 → e.2.1 = p.1.2.1 ∧ e.2.2 = p.1.2.2) ∧
      p.2 + x64Target.frame.raBytes ≤ 2 ^ 64 := fun p hp => by
  obtain ⟨⟨tag, idx⟩, h⟩ := mbCheckZip_mem hc p hp
  obtain ⟨h1, hall⟩ := Bool.and_eq_true _ _ |>.mp h
  obtain ⟨h2, hrs⟩ := Bool.and_eq_true _ _ |>.mp h1
  obtain ⟨hsrc, has⟩ := Bool.and_eq_true _ _ |>.mp h2
  have huniq : ∀ e ∈ lkSfV2TcX64ExtSigs, e.1 = p.1.1 → e.2.1 = p.1.2.1 ∧ e.2.2 = p.1.2.2 := by
    intro e hm heq; have hs := List.all_eq_true.mp hall e hm; rw [heq] at hs
    simp only [beq_self_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at hs; exact hs
  cases tag with
  | zero => obtain ⟨hf, hfit⟩ := mbCheckFlat_sound mbRt_fns_eq_flat hsrc
            exact ⟨Or.inl hf, beq_iff_eq.mp has, beq_iff_eq.mp hrs, huniq, hfit⟩
  | succ _ => obtain ⟨hf, hfit⟩ := mbCheckFlat_sound mbAcc_fns_eq_flat hsrc
              exact ⟨Or.inr hf, beq_iff_eq.mp has, beq_iff_eq.mp hrs, huniq, hfit⟩

private theorem mb_hExt2PlainMem : ∀ p ∈ lkSfV2TcX64PlainExtBounds,
    ((∃ f ∈ lkSfRtLiveMod.fns, f.name = p.1.1 ∧ f.as = p.1.2.1 ∧ f.rs = p.1.2.2 ∧ 1280 ≤ p.2) ∨
     (∃ f ∈ lkSfAccHookMod.fns, f.name = p.1.1 ∧ f.as = p.1.2.1 ∧ f.rs = p.1.2.2 ∧ 1536 ≤ p.2)) ∧
    x64LegalTarget.legalSig p.1.2.1 = p.1.2.1 ∧ x64LegalTarget.legalSig p.1.2.2 = p.1.2.2 ∧
    (∀ e ∈ lkSfV2TcX64ExtSigs, e.1 = p.1.1 → e.2.1 = p.1.2.1 ∧ e.2.2 = p.1.2.2) ∧
    p.2 + x64Target.frame.raBytes ≤ 2 ^ 64 :=
  mb_hExt2Gen (ext := lkSfV2TcX64PlainExtBounds) (src := mbExt2PlainSrc) (b1b := 1536)
    (by t_kernel_rfl)
private theorem mb_hExt2Mem : ∀ p ∈ lkSfV2TcX64ExtBounds,
    ((∃ f ∈ lkSfRtLiveMod.fns, f.name = p.1.1 ∧ f.as = p.1.2.1 ∧ f.rs = p.1.2.2 ∧ 1280 ≤ p.2) ∨
     (∃ f ∈ lkSfAccHookMod.fns,
        f.name = p.1.1 ∧ f.as = p.1.2.1 ∧ f.rs = p.1.2.2 ∧ 4063232 ≤ p.2)) ∧
    x64LegalTarget.legalSig p.1.2.1 = p.1.2.1 ∧ x64LegalTarget.legalSig p.1.2.2 = p.1.2.2 ∧
    (∀ e ∈ lkSfV2TcX64ExtSigs, e.1 = p.1.1 → e.2.1 = p.1.2.1 ∧ e.2.2 = p.1.2.2) ∧
    p.2 + x64Target.frame.raBytes ≤ 2 ^ 64 :=
  mb_hExt2Gen (ext := lkSfV2TcX64ExtBounds) (src := mbExt2Src) (b1b := 4063232) (by t_kernel_rfl)
private theorem mb_hExtSyncMem : ∀ p ∈ lkSfV2SyncX64PlainExt0,
    (∃ f ∈ lkSfV2TcX64PlainBudgetMod.toModule.fns,
      f.name = p.1.1 ∧ f.as = p.1.2.1 ∧ f.rs = p.1.2.2 ∧ 3932160 ≤ p.2) ∧
    p.2 + x64Target.frame.raBytes ≤ 2 ^ 64 := fun p hp => by
  have hc : mbCheckZip (fun p t => mbCheckFlat lkSfV2TcX64FlatFns 3932160 p t.2)
      lkSfV2SyncX64PlainExt0 mbExtSyncSrc = true := by t_kernel_rfl
  obtain ⟨⟨_, idx⟩, h⟩ := mbCheckZip_mem hc p hp
  exact mbCheckFlat_sound lkSfV2TcX64PlainBudgetMod_fns_flat_eq h
private theorem mb_hExtCbCoreMem : ∀ p ∈ lkSfV2CbCoreX64Ext0,
    ((∃ f ∈ lkSfRtLiveMod.fns, f.name = p.1.1 ∧ f.as = p.1.2.1 ∧ f.rs = p.1.2.2 ∧ 1280 ≤ p.2) ∨
     (∃ f ∈ lkSfAccHookMod.fns, f.name = p.1.1 ∧ f.as = p.1.2.1 ∧ f.rs = p.1.2.2 ∧ 1536 ≤ p.2) ∨
     (∃ f ∈ lkSfV2TcX64PlainBudgetMod.toModule.fns,
        f.name = p.1.1 ∧ f.as = p.1.2.1 ∧ f.rs = p.1.2.2 ∧ 3932160 ≤ p.2) ∨
     (∃ f ∈ lkSfV2NbHelperMod.fns, f.name = p.1.1 ∧ f.as = p.1.2.1 ∧ f.rs = p.1.2.2 ∧ 8192 ≤ p.2) ∨
     (∃ f ∈ lkSfV2SyncMod.fns,
        f.name = p.1.1 ∧ f.as = p.1.2.1 ∧ f.rs = p.1.2.2 ∧ 3936256 ≤ p.2)) ∧
    p.2 + x64Target.frame.raBytes ≤ 2 ^ 64 := fun p hp => by
  have hc : mbCheckZip (fun p tag => match tag.1 with
      | 0 => mbCheckFlat lkSfRtX64AllFlat 1280 p tag.2
      | 1 => mbCheckFlat lkSfV2AccX64AllFlat 1536 p tag.2
      | 2 => mbCheckFlat lkSfV2TcX64FlatFns 3932160 p tag.2
      | 3 => mbCheckFlat lkSfV2NbHelperX64AllFlat 8192 p tag.2
      | _ => mbCheckFlat lkSfV2SyncX64PlainAllFlat 3936256 p tag.2)
      lkSfV2CbCoreX64Ext0 mbExtCbCoreSrc = true := by t_kernel_rfl
  obtain ⟨⟨tag, idx⟩, h⟩ := mbCheckZip_mem hc p hp
  match tag with
  | 0 => obtain ⟨hf, hfit⟩ := mbCheckFlat_sound mbRt_fns_eq_flat h; exact ⟨Or.inl hf, hfit⟩
  | 1 => obtain ⟨hf, hfit⟩ := mbCheckFlat_sound mbAcc_fns_eq_flat h
         exact ⟨Or.inr (Or.inl hf), hfit⟩
  | 2 => obtain ⟨hf, hfit⟩ := mbCheckFlat_sound lkSfV2TcX64PlainBudgetMod_fns_flat_eq h
         exact ⟨Or.inr (Or.inr (Or.inl hf)), hfit⟩
  | 3 => obtain ⟨hf, hfit⟩ := mbCheckFlat_sound mbNbHelper_fns_eq_flat h
         exact ⟨Or.inr (Or.inr (Or.inr (Or.inl hf))), hfit⟩
  | _ + 4 =>
    obtain ⟨hf, hfit⟩ := mbCheckFlat_sound
      (lkSfV2SyncX64PlainMatMod_fns_eq.symm.trans lkSfV2SyncX64PlainMatMod_fns_flat_eq) h
    exact ⟨Or.inr (Or.inr (Or.inr (Or.inr hf))), hfit⟩
private theorem mb_hExtAccelCbMem : ∀ p ∈ lkSfV2AccelCbX64Ext0,
    (∃ f ∈ lkSfV2CbCoreMod.fns, f.name = p.1.1 ∧ f.as = p.1.2.1 ∧ f.rs = p.1.2.2 ∧ 4000000 ≤ p.2) ∧
    p.2 + x64Target.frame.raBytes ≤ 2 ^ 64 := fun p hp => by
  have hc : mbCheckZip (fun p t => mbCheckFlat lkSfV2CbCoreX64AllFlat 4000000 p t.2)
      lkSfV2AccelCbX64Ext0 mbExtAccelCbSrc = true := by t_kernel_rfl
  obtain ⟨⟨_, idx⟩, h⟩ := mbCheckZip_mem hc p hp
  exact mbCheckFlat_sound
    (lkSfV2CbCoreX64MatMod_fns_eq.symm.trans lkSfV2CbCoreX64MatMod_fns_flat_eq) h
private theorem mb_hExt3bMem : ∀ p ∈ lkSfV2AdX64Ext0,
    ((∃ f ∈ lkSfRtLiveMod.fns, f.name = p.1.1 ∧ f.as = p.1.2.1 ∧ f.rs = p.1.2.2 ∧ 1280 ≤ p.2) ∨
     (∃ f ∈ lkSfAccHookMod.fns, f.name = p.1.1 ∧ f.as = p.1.2.1 ∧ f.rs = p.1.2.2 ∧ 4063232 ≤ p.2) ∨
     (∃ f ∈ lkSfV2TcX64BudgetMod.toModule.fns,
        f.name = p.1.1 ∧ f.as = p.1.2.1 ∧ f.rs = p.1.2.2 ∧ 8126464 ≤ p.2) ∨
     (∃ f ∈ lkSfV2NbHelperMod.fns,
        f.name = p.1.1 ∧ f.as = p.1.2.1 ∧ f.rs = p.1.2.2 ∧ 8192 ≤ p.2)) ∧
    p.2 + x64Target.frame.raBytes ≤ 2 ^ 64 := fun p hp => by
  have hc : mbCheckZip (fun p tag => match tag.1 with
      | 0 => mbCheckFlat lkSfRtX64AllFlat 1280 p tag.2
      | 1 => mbCheckFlat lkSfV2AccX64AllFlat 4063232 p tag.2
      | 2 => mbCheckFlat lkSfV2TcX64FlatFns 8126464 p tag.2
      | _ => mbCheckFlat lkSfV2NbHelperX64AllFlat 8192 p tag.2)
      lkSfV2AdX64Ext0 mbExt3bSrc = true := by t_kernel_rfl
  obtain ⟨⟨tag, idx⟩, h⟩ := mbCheckZip_mem hc p hp
  match tag with
  | 0 => obtain ⟨hf, hfit⟩ := mbCheckFlat_sound mbRt_fns_eq_flat h; exact ⟨Or.inl hf, hfit⟩
  | 1 => obtain ⟨hf, hfit⟩ := mbCheckFlat_sound mbAcc_fns_eq_flat h
         exact ⟨Or.inr (Or.inl hf), hfit⟩
  | 2 => obtain ⟨hf, hfit⟩ := mbCheckFlat_sound lkSfV2TcX64BudgetMod_fns_flat_eq h
         exact ⟨Or.inr (Or.inr (Or.inl hf)), hfit⟩
  | _ + 3 => obtain ⟨hf, hfit⟩ := mbCheckFlat_sound mbNbHelper_fns_eq_flat h
             exact ⟨Or.inr (Or.inr (Or.inr hf)), hfit⟩

private theorem mb_isInfixAt_7 {α : Type _} {c1 c1b c2 c2nb c3b cbv ctail tail p : List α}
    (h : p = ((((((c1 ++ c1b) ++ c2) ++ c2nb) ++ c3b) ++ cbv) ++ ctail) ++ tail) :
    c1.IsInfixAt p 0 ∧ c1b.IsInfixAt p c1.length ∧ c2.IsInfixAt p (c1.length + c1b.length) ∧
    c2nb.IsInfixAt p (c1.length + c1b.length + c2.length) ∧
    c3b.IsInfixAt p (c1.length + c1b.length + c2.length + c2nb.length) ∧
    cbv.IsInfixAt p (c1.length + c1b.length + c2.length + c2nb.length + c3b.length) ∧
    ctail.IsInfixAt p
      (c1.length + c1b.length + c2.length + c2nb.length + c3b.length + cbv.length) := by
  have hL : ∀ (pre mid suf : List α), p = pre ++ mid ++ suf → mid.IsInfixAt p pre.length :=
    fun pre mid suf heq => ⟨suf, by rw [heq, List.append_assoc, List.drop_left]⟩
  have h1 := hL [] c1 (c1b ++ c2 ++ c2nb ++ c3b ++ cbv ++ ctail ++ tail)
    (by simpa [List.append_assoc] using h)
  have h2 := hL c1 c1b (c2 ++ c2nb ++ c3b ++ cbv ++ ctail ++ tail)
    (by simpa [List.append_assoc] using h)
  have h3 := hL (c1 ++ c1b) c2 (c2nb ++ c3b ++ cbv ++ ctail ++ tail)
    (by simpa [List.append_assoc] using h)
  have h4 := hL (c1 ++ c1b ++ c2) c2nb (c3b ++ cbv ++ ctail ++ tail)
    (by simpa [List.append_assoc] using h)
  have h5 := hL (c1 ++ c1b ++ c2 ++ c2nb) c3b (cbv ++ ctail ++ tail)
    (by simpa [List.append_assoc] using h)
  have h6 := hL (c1 ++ c1b ++ c2 ++ c2nb ++ c3b) cbv (ctail ++ tail)
    (by simpa [List.append_assoc] using h)
  have h7 := hL (c1 ++ c1b ++ c2 ++ c2nb ++ c3b ++ cbv) ctail tail
    (by simpa [List.append_assoc] using h)
  simp only [List.length_append] at h3 h4 h5 h6 h7
  exact ⟨h1, h2, h3, h4, h5, h6, h7⟩

private theorem mb_codeSpecOk_singleton {h : x64Target.mach.Host} {ro : RoState} {nm : Sym}
    {as bs : List Ty} {S : Spec as bs} {b : Nat}
    (hca : x64Target.CodeAddrOk h ro) (hfn : x64Target.FnSpecRo h ro nm S b 0)
    {p : BitVec 64} (hp : ro.codeAddr nm = some p) :
    x64Target.FnSpecGen h (some ro) (x64Target.mach.ofBits p) S b 0 := by
  have haddr : x64Target.mach.ofBits p = x64Target.mach.labelAddr h nm := by
    rw [← hca nm p hp, x64Target.mach.ofBits_addrBits (x64Target.mach.addrValid_labelAddr h nm)]
  rw [haddr]; exact hfn

private theorem mb_codeSpecOk_v2Ad {h : x64Target.mach.Host} {ro : RoState}
    {Γplain Γ : RoState → Env} {Ψjit : RoState → CodeSpecEnv} (hca : x64Target.CodeAddrOk h ro)
    (hAdCbs : ∀ g ∈ lkSfV2AdCbSrc_fns,
      x64Target.FnSpecRo h ro g.name (Γ ro g.name g.as g.rs) 8257536 0)
    (hAddInd : x64Target.FnSpecRo h ro "lk_sf_v2_ad_add_inductive"
      (Γ ro "lk_sf_v2_ad_add_inductive" lk_sf_v2_ad_add_inductive.as
        lk_sf_v2_ad_add_inductive.rs) 8257536 0)
    (hAcc : x64Target.FnSpecRo h ro "lk_sf_v2_accel_cb"
      (Γplain ro "lk_sf_v2_accel_cb" [i64, i64, i64, i64] [i64]) 8257536 0)
    (hCoreVm : x64Target.FnSpecRo h ro "lk_sf_corevm_exec_cb"
      (Γ ro "lk_sf_corevm_exec_cb" [i64, i64, i64, i64, i64, i64] [i32]) 8257536 0)
    (hCbCore : x64Target.CodeSpecOk h ro (lkSfV2MultiBinCbCoreCodeSpec Ψjit ro) 4096 0) :
    x64Target.CodeSpecOk h ro (lkSfV2MultiBinAdCodeSpec Γplain Γ Ψjit ro) 8257536 0 := by
  intro p as bs xs m Q X hor s ra R hargs hra hspSt hm
  rcases hor with ⟨g, hg, hcaG, has, hbs, hsp⟩ | ⟨hcaI, has, hbs, hsp⟩ |
      ⟨hcaA, has, hbs, hsp⟩ | ⟨hcaC, has, hbs, hsp⟩ | hcb
  · subst has; subst hbs
    exact mb_codeSpecOk_singleton hca (hAdCbs g hg) hcaG xs m Q X hsp s ra R hargs hra hspSt hm
  · subst has; subst hbs
    exact mb_codeSpecOk_singleton hca hAddInd hcaI xs m Q X hsp s ra R hargs hra hspSt hm
  · subst has; subst hbs
    exact mb_codeSpecOk_singleton hca hAcc hcaA xs m Q X hsp s ra R hargs hra hspSt hm
  · subst has; subst hbs
    exact mb_codeSpecOk_singleton hca hCoreVm hcaC xs m Q X hsp s ra R hargs hra hspSt hm
  · have hfn : x64Target.FnSpecGen h (some ro) (x64Target.mach.ofBits p)
        (fun xs' m' Q' X' => lkSfV2MultiBinCbCoreCodeSpec Ψjit ro p as bs xs' m' Q' X') 4096 0 :=
      fun xs' m' Q' X' h' s' ra' R' ha' hr' hs' hm' =>
        hCbCore p as bs xs' m' Q' X' h' s' ra' R' ha' hr' hs' hm'
    exact (hfn.mono_bound (by omega : 4096 ≤ 8257536) (by change 8257536 + 8 ≤ 2 ^ 64; omega))
      xs m Q X hcb s ra R hargs hra hspSt hm

private theorem mb_env_le_unframe_frameRo (ro : RoState) {Γ : Env}
    (hnoex : ∀ g as bs xs m Q X, Γ g as bs xs m Q X → Γ g as bs xs m Q (fun _ _ _ _ => False)) :
    Env.le Γ (unframeEnv ro.mem (frameRoEnv ro Γ)) := by
  intro f as bs xs m Q X hΓ hdisj
  refine ⟨m, Q, sep_cast (sep_iff.mpr ⟨m, ro.mem, rfl, hdisj, rfl, rfl⟩) (sep_comm _ _),
    hnoex f as bs xs m Q X hΓ, fun _ _ hm' => sep_cast hm' (sep_comm _ _)⟩

/-! ## 5. Master 2-Pass `8 MiB` Realization & `Amd64.Native.byteSemRoRel8M` Theorems -/

private theorem lkSfV2MultiBinX64_pass1_core
    {h : x64Target.mach.Host} {ro : RoState} {Γplain : RoState → Env} {Ψjit : RoState → CodeSpecEnv}
    (hnoexPlain : ∀ g as bs xs m Q X,
      Γplain ro g as bs xs m Q X → Γplain ro g as bs xs m Q (fun _ _ _ _ => False))
    (hL1Plain : ∀ f ∈ lkSfRtLiveMod.fns, f.Wf ∧
      ∀ xs m P E, Γplain ro f.name f.as f.rs xs m P E →
        Func.wpRoInd ro (Γplain ro) lkSfBotCodeSpec f.body xs m P E)
    (hL1bPlain : ∀ f ∈ lkSfAccHookMod.fns, f.Wf ∧
      ∀ xs m P E, Γplain ro f.name f.as f.rs xs m P E →
        Func.wpRoInd ro (Γplain ro) lkSfBotCodeSpec f.body xs m P E)
    (hL2PlainRef : ∀ f ∈ lkSfV2TcX64PlainBudgetMod.toModule.fns,
      ∀ xs m P E, Γplain ro f.name f.as f.rs xs m P E →
        lkSfV2TcX64PlainSccCert.sem (Γplain ro) f.name f.as f.rs xs m P E)
    (hL2nbPlain : ∀ f ∈ lkSfV2NbHelperMod.fns, f.Wf ∧
      ∀ xs m P E, Γplain ro f.name f.as f.rs xs m P E →
        Func.wpRoInd ro (Γplain ro) (lkSfNativeBinsCodeSpec ro multi6VerifiedBins) f.body xs m P E)
    (hSyncPlain : ∀ f ∈ lkSfV2SyncMod.fns, f.Wf ∧
      ∀ xs m P E, Γplain ro f.name f.as f.rs xs m P E →
        Func.wpRoInd ro (Γplain ro) lkSfBotCodeSpec f.body xs m P E)
    (hCbCorePlain : ∀ f ∈ lkSfV2CbCoreMod.fns, f.Wf ∧
      ∀ xs m P E, Γplain ro f.name f.as f.rs xs m P E →
        Func.wpRoInd ro (Γplain ro) (lkSfV2MultiBinCbCoreCodeSpec Ψjit ro) f.body xs m P E)
    (hAccelCbPlain : ∀ f ∈ lkSfV2AccelCbMod.fns, f.Wf ∧
      ∀ xs m P E, Γplain ro f.name f.as f.rs xs m P E →
        Func.wpRoInd ro (Γplain ro) lkSfBotCodeSpec f.body xs m P E)
    (hcsNb : x64Target.CodeSpecOk h ro (lkSfNativeBinsCodeSpec ro multi6VerifiedBins) 4096 0)
    (hcsJit : x64Target.CodeAddrOk h ro →
      x64Target.FnSpecRo h ro "lk_sf_corevm_exec_cb"
        (Γplain ro "lk_sf_corevm_exec_cb" [i64, i64, i64, i64, i64, i64] [i32]) 1024 0 →
      x64Target.CodeSpecOk h ro (Ψjit ro) 4096 0)
    (hlblUniq : x64Target.LabelsUnique h) (hroOk : x64Target.RoAddrOk h ro)
    (hcaOk : x64Target.CodeAddrOk h ro) {k1 k1b k2 k2nb k3b : Nat}
    (hinf1 : lkSfRtX64Cert.code.IsInfixAt (x64Target.mach.prog h) k1)
    (hinf1b : lkSfV2AccX64Cert.code.IsInfixAt (x64Target.mach.prog h) k1b)
    (hinf2 : lkSfV2TcX64SccCert.code.IsInfixAt (x64Target.mach.prog h) k2)
    (hinf2nb : lkSfV2NbHelperX64Cert.code.IsInfixAt (x64Target.mach.prog h) k2nb)
    (hinf3b : lkSfV2AdX64Cert.code.IsInfixAt (x64Target.mach.prog h) k3b) :
    x64Target.FnSpecRo h ro "lk_sf_v2_accel_cb"
      (Γplain ro "lk_sf_v2_accel_cb" [i64, i64, i64, i64] [i64]) 4060000 0 ∧
    x64Target.CodeSpecOk h ro (lkSfV2MultiBinCbCoreCodeSpec Ψjit ro) 4096 0 := by
  have hL1 : ∀ f ∈ lkSfRtLiveMod.fns,
      x64Target.FnSpecRo h ro f.name (Γplain ro f.name f.as f.rs) 1280 0 := fun f hf =>
    (targetNoPostPair_fnSpecRo_iff.mp
      (directCertGen_fnSpecGen_of_fnsOk lkSfRtX64Cert mbRt_fns_nodup hL1Plain hinf1 hlblUniq
        (Target.TablesOk_nil lkSfRtX64Targ h) hroOk hcaOk
        (fun _ _ _ _ _ _ _ _ hF => False.elim hF)
        (fun _ hx => nomatch hx) (fun _ hx => nomatch hx) (fun _ hx => nomatch hx) hf).2).mono_bound
      (lkSfRtX64Cert.bound_le_max f.name) (by change 1280 + 8 ≤ 2 ^ 64; omega)
  have hCoreVm : x64Target.FnSpecRo h ro "lk_sf_corevm_exec_cb"
      (Γplain ro "lk_sf_corevm_exec_cb" [i64, i64, i64, i64, i64, i64] [i32]) 1024 0 :=
    (targetNoPostPair_fnSpecRo_iff.mp
      (directCertGen_fnSpecGen_of_fnsOk lkSfRtX64Cert mbRt_fns_nodup hL1Plain hinf1 hlblUniq
        (Target.TablesOk_nil lkSfRtX64Targ h) hroOk hcaOk
        (fun _ _ _ _ _ _ _ _ hF => False.elim hF)
        (fun _ hx => nomatch hx) (fun _ hx => nomatch hx) (fun _ hx => nomatch hx)
        lk_sf_corevm_exec_cb_mem_rtLive).2).mono_bound
      lkSfCoreVmX64_bound_le_indMv (by change 1024 + 8 ≤ 2 ^ 64; omega)
  have hL1b : ∀ f ∈ lkSfAccHookMod.fns,
      x64Target.FnSpecRo h ro f.name (Γplain ro f.name f.as f.rs) 1536 0 := fun f hf =>
    (targetNoPostPair_fnSpecRo_iff.mp
      (directCertGen_fnSpecGen_of_fnsOk lkSfAccX64PlainCert lkSfAccHookMod_fns_nodup hL1bPlain
        (by rw [lkSfAccX64PlainCert_code_eq_v2Acc]; exact hinf1b) hlblUniq
        (Target.TablesOk_nil lkSfRtX64Targ h) hroOk hcaOk
        (fun _ _ _ _ _ _ _ _ hF => False.elim hF)
        (fun p hp => by
          rw [mbExt0Eq] at hp; obtain ⟨⟨g, hg, hnm, ha, hr, hb⟩, hfit⟩ := mb_hExt1bMem p hp
          rw [← hnm, ← ha, ← hr]
          exact targetNoPostPair_fnSpecRo_iff.mpr ((hL1 g hg).mono_bound hb hfit))
        (mbExt0Eq ▸ mb_extEq (List.nodup_append.mp mbExt1b_nodup).1)
        (mbExt0Eq ▸ mb_extDisj mbExt1b_nodup) hf).2).mono_bound
      (lkSfAccX64PlainCert.bound_le_max f.name) (by change 1536 + 8 ≤ 2 ^ 64; omega)
  have hL2PlainWf := mb_tcWf (fun f hf => lkSfV2TcX64PlainBudgetMod_fns_flat_eq ▸ hf)
  have hL2PlainLeg := mb_tcLeg (fun f hf => lkSfV2TcX64PlainBudgetMod_fns_flat_eq ▸ hf)
  have hL2 : ∀ f ∈ lkSfV2TcX64PlainBudgetMod.toModule.fns,
      x64Target.FnSpecRo h ro f.name (Γplain ro f.name f.as f.rs) 3932160 0 := fun f hf => by
    have h2raw := (lkSfV2TcX64PlainSccCert.fnSpec h (frameRoEnv ro (Γplain ro)) _
      (by rw [lkSfV2TcX64PlainSccCert_code_eq_tc]; exact hinf2) hlblUniq
      (List.nodup_append.mp mbL2AndExt_nodup).2.1
      (by rw [lkSfV2TcX64PlainBudgetMod_fns_flat_eq, List.map_map]
          exact fun x hx hy => (List.nodup_append.mp mbL2AndExt_nodup).2.2 x hx x hy rfl)
      hL2PlainWf
      (fun p hp => by
        obtain ⟨hsrc, has, hrs, huniq, hfit⟩ := mb_hExt2PlainMem p hp
        have hb : x64Target.FnSpecRo h ro p.1.1 (Γplain ro p.1.1 p.1.2.1 p.1.2.2) p.2 0 := by
          rcases hsrc with ⟨g, hg, hnm, ha, hr, hb⟩ | ⟨g, hg, hnm, ha, hr, hb⟩
          · rw [← hnm, ← ha, ← hr]; exact (hL1 g hg).mono_bound hb hfit
          · rw [← hnm, ← ha, ← hr]; exact (hL1b g hg).mono_bound hb hfit
        exact targetNoPostPair_fnSpecGen_iff.mpr
          (fnSpec_legalEnv_restrict_of_id (fun _ _ _ _ _ _ _ _ h => h) huniq has hrs
            (fnSpec_frameRoSpec_of_fnSpecRo hb)))
      mbExt2PlainEq (fun _ hx => nomatch hx)
      (Target.TablesOk_nil (targetNoPostPair x64Target) h) hf).2
    obtain ⟨has, hrs⟩ := hL2PlainLeg f hf
    have h2ro : x64Target.FnSpecRo h ro f.name (Γplain ro f.name f.as f.rs)
        (lkSfV2TcX64PlainSccCert.bound f.name) 0 :=
      fnSpecRo_of_fnSpec_framed
        (fnSpec_of_legalEnv_onlyFn has hrs (targetNoPostPair_fnSpecGen_iff.mp h2raw))
        fun xs m_mut Q X hdisj hΓ => by
          have hfr := semChunksTables_frame_ro ro.mem lkSfV2TcX64PlainSccCert.chunks
            lkSfV2TcX64ExtSigs (fun g hg => hL2PlainWf g (lkSfV2TcX64PlainSccCert.fns_eq ▸ hg))
            (mb_env_le_unframe_frameRo ro hnoexPlain) f.name f.as f.rs xs m_mut Q
            (fun _ _ _ _ => False) (hL2PlainRef f hf xs m_mut Q _ (hnoexPlain _ _ _ _ _ _ _ hΓ))
            hdisj
          rwa [xpost_false_sep_eq ro.mem] at hfr
    exact h2ro.mono_bound (lkSfV2TcX64PlainSccCert.bound_le_max f.name)
      (by change 3932160 + 8 ≤ 2 ^ 64; omega)
  have hL2nb : ∀ f ∈ lkSfV2NbHelperMod.fns,
      x64Target.FnSpecRo h ro f.name (Γplain ro f.name f.as f.rs) 8192 0 := fun f hf =>
    (targetNoPostPair_fnSpecRo_iff.mp
      (directCertGen_fnSpecGen_of_fnsOk lkSfV2NbHelperX64Cert mbNbHelper_fns_nodup
        hL2nbPlain hinf2nb hlblUniq (Target.TablesOk_nil lkSfV2AdX64Targ h) hroOk hcaOk
        (fun _ => targetNoPostPair_codeSpecOk_iff.mpr hcsNb)
        (fun p hp => by
          obtain ⟨hsrc, hfit⟩ := mb_hExt2nbMem p hp; apply targetNoPostPair_fnSpecRo_iff.mpr
          rcases hsrc with ⟨g, hg, hnm, ha, hr, hb⟩ | ⟨g, hg, hnm, ha, hr, hb, _⟩
          · rw [← hnm, ← ha, ← hr]; exact (hL1 g hg).mono_bound hb hfit
          · rw [← hnm, ← ha, ← hr]; exact (hL1b g hg).mono_bound hb hfit)
        (mb_extEq (List.nodup_append.mp mbExt2nb_nodup).1)
        (mb_extDisj mbExt2nb_nodup) hf).2).mono_bound
      (lkSfV2NbHelperX64Cert.bound_le_max f.name) (by change 8192 + 8 ≤ 2 ^ 64; omega)
  obtain ⟨_, _, hSyncEq⟩ := lkSfV2SyncX64PlainCert_sub
  have hSync : ∀ f ∈ lkSfV2SyncMod.fns,
      x64Target.FnSpecRo h ro f.name (Γplain ro f.name f.as f.rs) 3936256 0 := fun f hf =>
    (targetNoPostPair_fnSpecRo_iff.mp
      (directCertGen_fnSpecGen_of_fnsOk lkSfV2SyncX64PlainCert mbSync_fns_nodup
        hSyncPlain (list_isInfixAt_of_split hSyncEq hinf3b) hlblUniq
        (Target.TablesOk_nil lkSfV2AdX64Targ h) hroOk hcaOk (fun hci => by cases hci)
        (fun p hp => by
          obtain ⟨⟨g, hg, hnm, ha, hr, hb⟩, hfit⟩ := mb_hExtSyncMem p hp
          rw [← hnm, ← ha, ← hr]
          exact targetNoPostPair_fnSpecRo_iff.mpr ((hL2 g hg).mono_bound hb hfit))
        (mb_extEq (List.nodup_append.mp mbExtSync_nodup).1)
        (mb_extDisj mbExtSync_nodup) hf).2).mono_bound
      (lkSfV2SyncX64PlainCert.bound_le_max f.name) (by change 3936256 + 8 ≤ 2 ^ 64; omega)
  have hcsCbCore : x64Target.CodeSpecOk h ro (lkSfV2MultiBinCbCoreCodeSpec Ψjit ro) 4096 0 := by
    intro p as bs xs m Q X hor s ra R hargs hra hspSt hm
    rcases hor with hnb | hjit
    · exact hcsNb p as bs xs m Q X hnb s ra R hargs hra hspSt hm
    · exact hcsJit hcaOk hCoreVm p as bs xs m Q X hjit s ra R hargs hra hspSt hm
  obtain ⟨_, _, hCbEq⟩ := lkSfV2CbCoreX64Cert_sub
  have hCbCore : ∀ f ∈ lkSfV2CbCoreMod.fns,
      x64Target.FnSpecRo h ro f.name (Γplain ro f.name f.as f.rs) 4000000 0 := fun f hf =>
    (targetNoPostPair_fnSpecRo_iff.mp
      (directCertGen_fnSpecGen_of_fnsOk lkSfV2CbCoreX64Cert mbCbCore_fns_nodup
        hCbCorePlain (list_isInfixAt_of_split hCbEq hinf3b) hlblUniq
        (Target.TablesOk_nil lkSfV2AdX64Targ h) hroOk hcaOk
        (fun _ => targetNoPostPair_codeSpecOk_iff.mpr hcsCbCore)
        (fun p hp => by
          obtain ⟨hsrc, hfit⟩ := mb_hExtCbCoreMem p hp; apply targetNoPostPair_fnSpecRo_iff.mpr
          rcases hsrc with ⟨g, hg, hnm, ha, hr, hb⟩ | ⟨g, hg, hnm, ha, hr, hb⟩ |
              ⟨g, hg, hnm, ha, hr, hb⟩ | ⟨g, hg, hnm, ha, hr, hb⟩ | ⟨g, hg, hnm, ha, hr, hb⟩
          · rw [← hnm, ← ha, ← hr]; exact (hL1 g hg).mono_bound hb hfit
          · rw [← hnm, ← ha, ← hr]; exact (hL1b g hg).mono_bound hb hfit
          · rw [← hnm, ← ha, ← hr]; exact (hL2 g hg).mono_bound hb hfit
          · rw [← hnm, ← ha, ← hr]; exact (hL2nb g hg).mono_bound hb hfit
          · rw [← hnm, ← ha, ← hr]; exact (hSync g hg).mono_bound hb hfit)
        (mb_extEq (List.nodup_append.mp mbExtCbCore_nodup).1)
        (mb_extDisj mbExtCbCore_nodup) hf).2).mono_bound
      (lkSfV2CbCoreX64Cert.bound_le_max f.name) (by change 4000000 + 8 ≤ 2 ^ 64; omega)
  obtain ⟨_, _, hAccEq⟩ := lkSfV2AccelCbX64Cert_sub
  have hAcc := (targetNoPostPair_fnSpecRo_iff.mp
    (directCertGen_fnSpecGen_of_fnsOk lkSfV2AccelCbX64Cert mbAccelCb_fns_nodup
      hAccelCbPlain (list_isInfixAt_of_split hAccEq hinf3b) hlblUniq
      (Target.TablesOk_nil lkSfV2AdX64Targ h) hroOk hcaOk (fun hci => by cases hci)
      (fun p hp => by
        obtain ⟨⟨g, hg, hnm, ha, hr, hb⟩, hfit⟩ := mb_hExtAccelCbMem p hp
        rw [← hnm, ← ha, ← hr]
        exact targetNoPostPair_fnSpecRo_iff.mpr ((hCbCore g hg).mono_bound hb hfit))
      (mb_extEq (List.nodup_append.mp mbExtAccelCb_nodup).1)
      (mb_extDisj mbExtAccelCb_nodup) (List.Mem.head _)).2).mono_bound
    lkSfV2AccelCbX64_bound_le_ind1b (by change 4060000 + 8 ≤ 2 ^ 64; omega)
  exact ⟨hAcc, hcsCbCore⟩

section MultiBin8M

variable
  (img : RoCodeImage) (hbuilt : lkSfV2MultiBinX64Built img)
  (Γplain Γ : RoState → Env)
  (hnoexPlain : ∀ ro g as bs xs m Q X,
    Γplain ro g as bs xs m Q X → Γplain ro g as bs xs m Q (fun _ _ _ _ => False))
  (hnoex : ∀ ro g as bs xs m Q X,
    Γ ro g as bs xs m Q X → Γ ro g as bs xs m Q (fun _ _ _ _ => False))
  (hL1Plain : ∀ ro, RoConformsAt lkSfV2MultiBinMod ro → LkSfV2MultiBinCodeAddrsNonNull ro →
    ∀ f ∈ lkSfRtLiveMod.fns, f.Wf ∧
      ∀ xs m P E, Γplain ro f.name f.as f.rs xs m P E →
        Func.wpRoInd ro (Γplain ro) lkSfBotCodeSpec f.body xs m P E)
  (hL1bPlain : ∀ ro, RoConformsAt lkSfV2MultiBinMod ro → LkSfV2MultiBinCodeAddrsNonNull ro →
    ∀ f ∈ lkSfAccHookMod.fns, f.Wf ∧
      ∀ xs m P E, Γplain ro f.name f.as f.rs xs m P E →
        Func.wpRoInd ro (Γplain ro) lkSfBotCodeSpec f.body xs m P E)
  (hL2PlainRef : ∀ ro, RoConformsAt lkSfV2MultiBinMod ro → LkSfV2MultiBinCodeAddrsNonNull ro →
    ∀ f ∈ lkSfV2TcX64PlainBudgetMod.toModule.fns,
      ∀ xs m P E, Γplain ro f.name f.as f.rs xs m P E →
        lkSfV2TcX64PlainSccCert.sem (Γplain ro) f.name f.as f.rs xs m P E)
  (hL2nbPlain : ∀ ro, RoConformsAt lkSfV2MultiBinMod ro → LkSfV2MultiBinCodeAddrsNonNull ro →
    ∀ f ∈ lkSfV2NbHelperMod.fns, f.Wf ∧
      ∀ xs m P E, Γplain ro f.name f.as f.rs xs m P E →
        Func.wpRoInd ro (Γplain ro) (lkSfNativeBinsCodeSpec ro multi6VerifiedBins) f.body xs m P E)
  (hSyncPlain : ∀ ro, RoConformsAt lkSfV2MultiBinMod ro → LkSfV2MultiBinCodeAddrsNonNull ro →
    ∀ f ∈ lkSfV2SyncMod.fns, f.Wf ∧
      ∀ xs m P E, Γplain ro f.name f.as f.rs xs m P E →
        Func.wpRoInd ro (Γplain ro) lkSfBotCodeSpec f.body xs m P E)
  (hAccelCbPlain : ∀ ro, RoConformsAt lkSfV2MultiBinMod ro → LkSfV2MultiBinCodeAddrsNonNull ro →
    ∀ f ∈ lkSfV2AccelCbMod.fns, f.Wf ∧
      ∀ xs m P E, Γplain ro f.name f.as f.rs xs m P E →
        Func.wpRoInd ro (Γplain ro) lkSfBotCodeSpec f.body xs m P E)
  (hL1 : ∀ ro, RoConformsAt lkSfV2MultiBinMod ro → LkSfV2MultiBinCodeAddrsNonNull ro →
    ∀ f ∈ lkSfRtLiveMod.fns, f.Wf ∧
      ∀ xs m P E, Γ ro f.name f.as f.rs xs m P E →
        Func.wpRoInd ro (Γ ro) lkSfBotCodeSpec f.body xs m P E)
  (hL1b : ∀ ro, RoConformsAt lkSfV2MultiBinMod ro → LkSfV2MultiBinCodeAddrsNonNull ro →
    ∀ f ∈ lkSfAccHookMod.fns, f.Wf ∧
      ∀ xs m P E, Γ ro f.name f.as f.rs xs m P E →
        Func.wpRoInd ro (Γ ro) (lkSfV2AccelCodeSpec Γplain ro) f.body xs m P E)
  (hL2Ref : ∀ ro, RoConformsAt lkSfV2MultiBinMod ro → LkSfV2MultiBinCodeAddrsNonNull ro →
    ∀ f ∈ lkSfV2TcX64BudgetMod.toModule.fns,
      ∀ xs m P E, Γ ro f.name f.as f.rs xs m P E →
        lkSfV2TcX64SccCert.sem (Γ ro) f.name f.as f.rs xs m P E)
  (hL2nb : ∀ ro, RoConformsAt lkSfV2MultiBinMod ro → LkSfV2MultiBinCodeAddrsNonNull ro →
    ∀ f ∈ lkSfV2NbHelperMod.fns, f.Wf ∧
      ∀ xs m P E, Γ ro f.name f.as f.rs xs m P E →
        Func.wpRoInd ro (Γ ro) (lkSfNativeBinsCodeSpec ro multi6VerifiedBins) f.body xs m P E)
  (hL3bPre : ∀ ro, RoConformsAt lkSfV2MultiBinMod ro → LkSfV2MultiBinCodeAddrsNonNull ro →
    ∀ f ∈ lkSfV2AdPre_fns, f.Wf ∧
      ∀ xs m P E, Γ ro f.name f.as f.rs xs m P E →
        Func.wpRoInd ro (Γ ro) lkSfBotCodeSpec f.body xs m P E)
  (hpolyMulti : ∀ bin ∈ multi6VerifiedBins, ∀ (b0 b1 : ByteArray) (workCap : Nat),
    Qbe3WpSingleton bin.unit.mod bin.fn b0 b1 (zeroByteArray workCap) →
    ∃ rc : UInt64, NativeBinAlignedSlabIndep bin b0 b1 workCap rc)

include hbuilt hnoexPlain hnoex hL1Plain hL1bPlain hL2PlainRef hL2nbPlain hSyncPlain
  hAccelCbPlain hL1 hL1b hL2Ref hL2nb hL3bPre hpolyMulti

/-- **Complete 2-Pass Multi-Binary `FnSpecGen` Realization (`≤ 8_388_608 = maxNativeStack8M`,
`<= std3`):** realizes ANY `f ∈ lkSfV2AdLayerMod.fns` over ALL `6` verified static 3-`ByteArray`
solvers (`multi6VerifiedBins`, `1,461` total fns) on `x64RoHostOfBuild`! -/
theorem lkSfV2MultiBinX64_fnSpecGen_8M
    (Ψjit : RoState → CodeSpecEnv)
    (hCbCorePlain : ∀ ro, RoConformsAt lkSfV2MultiBinMod ro → LkSfV2MultiBinCodeAddrsNonNull ro →
      ∀ f ∈ lkSfV2CbCoreMod.fns, f.Wf ∧
        ∀ xs m P E, Γplain ro f.name f.as f.rs xs m P E →
          Func.wpRoInd ro (Γplain ro) (lkSfV2MultiBinCbCoreCodeSpec Ψjit ro) f.body xs m P E)
    (hL3bPost : ∀ ro, RoConformsAt lkSfV2MultiBinMod ro → LkSfV2MultiBinCodeAddrsNonNull ro →
      ∀ f ∈ lkSfV2AdPost_fns, f.Wf ∧
        ∀ xs m P E, Γ ro f.name f.as f.rs xs m P E →
          Func.wpRoInd ro (Γ ro) (lkSfV2MultiBinAdCodeSpec Γplain Γ Ψjit ro) f.body xs m P E)
    (hcsJit : ∀ (baseAddr : Int64), baseAddr.toUInt64.toNat % 4096 = 0 →
      baseAddr.toUInt64.toNat + img.text.size < 2 ^ 64 →
      let h := x64RoHostOfBuild {} lkSfV2MultiBinRoExports lkSfV2MultiBinAllX64Code
        lkSfV2MultiBinRoDefs img hbuilt.1 baseAddr
      let ro := img.roStateAtWith baseAddr (fun _ => none)
      x64Target.CodeAddrOk h ro →
      x64Target.FnSpecRo h ro "lk_sf_corevm_exec_cb"
        (Γplain ro "lk_sf_corevm_exec_cb" [i64, i64, i64, i64, i64, i64] [i32]) 1024 0 →
      x64Target.CodeSpecOk h ro (Ψjit ro) 4096 0)
    {f : Fn} (hf : f ∈ lkSfV2AdLayerMod.fns)
    (baseAddr : Int64) (halign : baseAddr.toUInt64.toNat % 4096 = 0)
    (hfit : baseAddr.toUInt64.toNat + img.text.size < 2 ^ 64) :
    let h := x64RoHostOfBuild {} lkSfV2MultiBinRoExports lkSfV2MultiBinAllX64Code
      lkSfV2MultiBinRoDefs img hbuilt.1 baseAddr
    let ro := img.roStateAtWith baseAddr (fun _ => none)
    x64Target.FnSpecGen h (some ro) (x64Target.mach.labelAddr h f.name)
      (Γ ro f.name f.as f.rs) (lkSfV2AdX64Cert.bound f.name) 0 := by
  intro h ro
  have hbuildOk := x64_roHostBuildOk {} lkSfV2MultiBinRoExports lkSfV2MultiBinAllX64Code
    lkSfV2MultiBinRoDefs img hbuilt.1 lkSfV2MultiBinAllX64Code_noBareRel
  obtain ⟨⟨tail, hprog⟩, hlblUniq, hroOk, hcaOk⟩ := hbuildOk.host_loaded baseAddr halign hfit
  have ⟨hAddrs, hconf, _⟩ := ro_v2MultiBin_codeAddrs_and_rodata_of_built hbuilt baseAddr halign hfit
  let c1 : List x64Target.Directive := lkSfRtX64Cert.code
  let c1b : List x64Target.Directive := lkSfV2AccX64Cert.code
  let c2 : List x64Target.Directive := lkSfV2TcX64SccCert.code
  let c2nb : List x64Target.Directive := lkSfV2NbHelperX64Cert.code
  let c3b : List x64Target.Directive := lkSfV2AdX64Cert.code
  let cbv : List x64Target.Directive := NativeBvSolve.bvSolveNativeCert.code
  let ctail : List x64Target.Directive := lkSfV2MultiSolverTailCode
  have hprog7 : x64Target.mach.prog h =
      ((((((c1 ++ c1b) ++ c2) ++ c2nb) ++ c3b) ++ cbv) ++ ctail) ++ tail := by
    rw [hprog]; dsimp only [lkSfV2MultiBinAllX64Code]
    rw [lkSfV2KissatAllX64Code_eq_certs]; rfl
  obtain ⟨hinf1, hinf1b, hinf2, hinf2nb, hinf3b, hinfBv, hinfTail⟩ := mb_isInfixAt_7 hprog7
  have hcsNb := lkSfV2MultiSolver_codeSpecOk_multi6 hcaOk hlblUniq hinfBv hinfTail hpolyMulti
  obtain ⟨hAccP1, hcsCbCore⟩ := lkSfV2MultiBinX64_pass1_core (hnoexPlain ro)
    (hL1Plain ro hconf hAddrs) (hL1bPlain ro hconf hAddrs) (hL2PlainRef ro hconf hAddrs)
    (hL2nbPlain ro hconf hAddrs) (hSyncPlain ro hconf hAddrs) (hCbCorePlain ro hconf hAddrs)
    (hAccelCbPlain ro hconf hAddrs) hcsNb (hcsJit baseAddr halign hfit)
    hlblUniq hroOk hcaOk hinf1 hinf1b hinf2 hinf2nb hinf3b
  have hL1Spec : ∀ g ∈ lkSfRtLiveMod.fns,
      x64Target.FnSpecRo h ro g.name (Γ ro g.name g.as g.rs) 1280 0 := fun g hg =>
    (targetNoPostPair_fnSpecRo_iff.mp
      (directCertGen_fnSpecGen_of_fnsOk lkSfRtX64Cert mbRt_fns_nodup (hL1 ro hconf hAddrs) hinf1
        hlblUniq (Target.TablesOk_nil lkSfRtX64Targ h) hroOk hcaOk
        (fun _ _ _ _ _ _ _ _ hF => False.elim hF)
        (fun _ hx => nomatch hx) (fun _ hx => nomatch hx) (fun _ hx => nomatch hx) hg).2).mono_bound
      (lkSfRtX64Cert.bound_le_max g.name) (by change 1280 + 8 ≤ 2 ^ 64; omega)
  have hcs1b : x64Target.CodeSpecOk h ro (lkSfV2AccelCodeSpec Γplain ro) 4060000 0 :=
    fun _ _ _ xs m Q X ⟨hcaA, has, hbs, hsp⟩ s ra R ha hr hs hm => by
      subst has; subst hbs
      exact mb_codeSpecOk_singleton hcaOk hAccP1 hcaA xs m Q X hsp s ra R ha hr hs hm
  have hL1bExact : ∀ g ∈ lkSfAccHookMod.fns,
      x64Target.FnSpecRo h ro g.name (Γ ro g.name g.as g.rs) (lkSfV2AccX64Cert.bound g.name) 0 :=
    fun g hg =>
      targetNoPostPair_fnSpecRo_iff.mp
        (directCertGen_fnSpecGen_of_fnsOk lkSfV2AccX64Cert lkSfAccHookMod_fns_nodup
          (hL1b ro hconf hAddrs) hinf1b hlblUniq (Target.TablesOk_nil lkSfV2AdX64Targ h) hroOk hcaOk
          (fun _ => targetNoPostPair_codeSpecOk_iff.mpr hcs1b)
          (fun p hp => by
            obtain ⟨⟨k, hk, hnm, ha, hr, hb⟩, hfitB⟩ := mb_hExt1bMem p hp; rw [← hnm, ← ha, ← hr]
            exact targetNoPostPair_fnSpecRo_iff.mpr ((hL1Spec k hk).mono_bound hb hfitB))
          (mb_extEq (List.nodup_append.mp mbExt1b_nodup).1) (mb_extDisj mbExt1b_nodup) hg).2
  have hL1bSpec : ∀ g ∈ lkSfAccHookMod.fns,
      x64Target.FnSpecRo h ro g.name (Γ ro g.name g.as g.rs) 4063232 0 := fun g hg =>
    (hL1bExact g hg).mono_bound (lkSfV2AccX64Cert.bound_le_max g.name)
      (by change 4063232 + 8 ≤ 2 ^ 64; omega)
  have hL2Wf := mb_tcWf (fun g hg => lkSfV2TcX64BudgetMod_fns_flat_eq ▸ hg)
  have hL2Leg := mb_tcLeg (fun g hg => lkSfV2TcX64BudgetMod_fns_flat_eq ▸ hg)
  have hL2Spec : ∀ g ∈ lkSfV2TcX64BudgetMod.toModule.fns,
      x64Target.FnSpecRo h ro g.name (Γ ro g.name g.as g.rs) 8126464 0 := fun g hg => by
    have h2raw := (lkSfV2TcX64SccCert.fnSpec h (frameRoEnv ro (Γ ro)) _ hinf2 hlblUniq
      (List.nodup_append.mp mbL2AndExt_nodup).2.1
      (by rw [lkSfV2TcX64BudgetMod_fns_flat_eq, List.map_map]
          exact fun x hx hy => (List.nodup_append.mp mbL2AndExt_nodup).2.2 x hx x hy rfl)
      hL2Wf
      (fun p hp => by
        obtain ⟨hsrc, has, hrs, huniq, hfitB⟩ := mb_hExt2Mem p hp
        have hb : x64Target.FnSpecRo h ro p.1.1 (Γ ro p.1.1 p.1.2.1 p.1.2.2) p.2 0 := by
          rcases hsrc with ⟨k, hk, hnm, ha, hr, hb⟩ | ⟨k, hk, hnm, ha, hr, hb⟩
          · rw [← hnm, ← ha, ← hr]; exact (hL1Spec k hk).mono_bound hb hfitB
          · rw [← hnm, ← ha, ← hr]; exact (hL1bSpec k hk).mono_bound hb hfitB
        exact targetNoPostPair_fnSpecGen_iff.mpr
          (fnSpec_legalEnv_restrict_of_id (fun _ _ _ _ _ _ _ _ h => h) huniq has hrs
            (fnSpec_frameRoSpec_of_fnSpecRo hb)))
      mbExt2Eq (fun _ hx => nomatch hx)
      (Target.TablesOk_nil (targetNoPostPair x64Target) h) hg).2
    obtain ⟨has, hrs⟩ := hL2Leg g hg
    have h2ro : x64Target.FnSpecRo h ro g.name (Γ ro g.name g.as g.rs)
        (lkSfV2TcX64SccCert.bound g.name) 0 :=
      fnSpecRo_of_fnSpec_framed
        (fnSpec_of_legalEnv_onlyFn has hrs (targetNoPostPair_fnSpecGen_iff.mp h2raw))
        fun xs m_mut Q X hdisj hΓ => by
          have hfr := semChunksTables_frame_ro ro.mem lkSfV2TcX64SccCert.chunks lkSfV2TcX64ExtSigs
            (fun k hk => hL2Wf k (lkSfV2TcX64SccCert.fns_eq ▸ hk))
            (mb_env_le_unframe_frameRo ro (hnoex ro)) g.name g.as g.rs xs m_mut Q
            (fun _ _ _ _ => False)
            (hL2Ref ro hconf hAddrs g hg xs m_mut Q _ (hnoex ro _ _ _ _ _ _ _ hΓ)) hdisj
          rwa [xpost_false_sep_eq ro.mem] at hfr
    exact h2ro.mono_bound (lkSfV2TcX64SccCert.bound_le_max g.name)
      (by change 8126464 + 8 ≤ 2 ^ 64; omega)
  have hL2nbSpec : ∀ g ∈ lkSfV2NbHelperMod.fns,
      x64Target.FnSpecRo h ro g.name (Γ ro g.name g.as g.rs) 8192 0 := fun g hg =>
    (targetNoPostPair_fnSpecRo_iff.mp
      (directCertGen_fnSpecGen_of_fnsOk lkSfV2NbHelperX64Cert mbNbHelper_fns_nodup
        (hL2nb ro hconf hAddrs) hinf2nb hlblUniq (Target.TablesOk_nil lkSfV2AdX64Targ h) hroOk hcaOk
        (fun _ => targetNoPostPair_codeSpecOk_iff.mpr hcsNb)
        (fun p hp => by
          obtain ⟨hsrc, hfitB⟩ := mb_hExt2nbMem p hp; apply targetNoPostPair_fnSpecRo_iff.mpr
          rcases hsrc with ⟨k, hk, hnm, ha, hr, hb⟩ | ⟨k, hk, hnm, ha, hr, _, hbd⟩
          · rw [← hnm, ← ha, ← hr]; exact (hL1Spec k hk).mono_bound hb hfitB
          · rw [← hnm, ← ha, ← hr]; exact (hL1bExact k hk).mono_bound hbd hfitB)
        (mb_extEq (List.nodup_append.mp mbExt2nb_nodup).1)
        (mb_extDisj mbExt2nb_nodup) hg).2).mono_bound
      (lkSfV2NbHelperX64Cert.bound_le_max g.name) (by change 8192 + 8 ≤ 2 ^ 64; omega)
  have hSplit3b : lkSfV2AdLayerCodeMod.fns = lkSfV2AdPre_fns ++ lkSfV2AdPost_fns := by
    dsimp only [lkSfV2AdLayerCodeMod, lkSfV2AdLayer_fns, lkSfV2AdPre_fns, lkSfV2AdPost_fns]
    simp only [List.append_assoc]
  have hAddIndPre : lk_sf_v2_ad_add_inductive ∈ lkSfV2AdPre_fns := by
    refine List.mem_append_left _ (List.mem_append_left _ ?_)
    dsimp only [lkSfV2SimpleInd_fns]
    repeat (first | exact List.Mem.head _ | refine List.Mem.tail _ ?_)
  exact targetNoPostPair_fnSpecGen_iff.mp
    (directCertGen_split_fnSpecGen lkSfV2AdX64Cert hSplit3b lkSfV2AdLayer_names_nodup
      (hL3bPre ro hconf hAddrs) (hL3bPost ro hconf hAddrs) hinf3b hlblUniq
      (Target.TablesOk_nil lkSfV2AdX64Targ h) hroOk hcaOk
      (fun hPre _ => targetNoPostPair_codeSpecOk_iff.mpr (mb_codeSpecOk_v2Ad hcaOk
        (fun g hg => (targetNoPostPair_fnSpecRo_iff.mp
            (hPre g (List.mem_append_right _ hg))).mono_bound
          (lkSfV2AdCbX64_bounds g hg) (by change 8257536 + 8 ≤ 2 ^ 64; omega))
        ((targetNoPostPair_fnSpecRo_iff.mp
            (hPre lk_sf_v2_ad_add_inductive hAddIndPre)).mono_bound
          lkSfV2AdAddInd_bound_le (by change 8257536 + 8 ≤ 2 ^ 64; omega))
        (hAccP1.mono_bound (by omega) (by change 8257536 + 8 ≤ 2 ^ 64; omega))
        ((hL1Spec _ lk_sf_corevm_exec_cb_mem_rtLive).mono_bound (by omega)
          (by change 8257536 + 8 ≤ 2 ^ 64; omega)) hcsCbCore))
      (fun p hp => by
        obtain ⟨hsrc, hfitB⟩ := mb_hExt3bMem p hp; apply targetNoPostPair_fnSpecRo_iff.mpr
        rcases hsrc with ⟨k, hk, hnm, ha, hr, hb⟩ | ⟨k, hk, hnm, ha, hr, hb⟩ |
            ⟨k, hk, hnm, ha, hr, hb⟩ | ⟨k, hk, hnm, ha, hr, hb⟩
        · rw [← hnm, ← ha, ← hr]; exact (hL1Spec k hk).mono_bound hb hfitB
        · rw [← hnm, ← ha, ← hr]; exact (hL1bSpec k hk).mono_bound hb hfitB
        · rw [← hnm, ← ha, ← hr]; exact (hL2Spec k hk).mono_bound hb hfitB
        · rw [← hnm, ← ha, ← hr]; exact (hL2nbSpec k hk).mono_bound hb hfitB)
      (mb_extEq (List.nodup_append.mp mbExt3b_nodup).1) (mb_extDisj mbExt3b_nodup) hf).2

/-- **Master End-to-End 2-Pass `Amd64.Native.byteSemRoRel8M` Realization (Parametric `Ψjit`,
`1,461` fns, ALL `6` verified 3-`ByteArray` solvers, `<= std3`)!** -/
theorem lkSfV2MultiBinX64_spec_byteSemRoRel8M_withJit
    (Ψjit : RoState → CodeSpecEnv)
    (hCbCorePlain : ∀ ro, RoConformsAt lkSfV2MultiBinMod ro → LkSfV2MultiBinCodeAddrsNonNull ro →
      ∀ f ∈ lkSfV2CbCoreMod.fns, f.Wf ∧
        ∀ xs m P E, Γplain ro f.name f.as f.rs xs m P E →
          Func.wpRoInd ro (Γplain ro) (lkSfV2MultiBinCbCoreCodeSpec Ψjit ro) f.body xs m P E)
    (hL3bPost : ∀ ro, RoConformsAt lkSfV2MultiBinMod ro → LkSfV2MultiBinCodeAddrsNonNull ro →
      ∀ f ∈ lkSfV2AdPost_fns, f.Wf ∧
        ∀ xs m P E, Γ ro f.name f.as f.rs xs m P E →
          Func.wpRoInd ro (Γ ro) (lkSfV2MultiBinAdCodeSpec Γplain Γ Ψjit ro) f.body xs m P E)
    (hcsJit : ∀ (baseAddr : Int64), baseAddr.toUInt64.toNat % 4096 = 0 →
      baseAddr.toUInt64.toNat + img.text.size < 2 ^ 64 →
      let h := x64RoHostOfBuild {} lkSfV2MultiBinRoExports lkSfV2MultiBinAllX64Code
        lkSfV2MultiBinRoDefs img hbuilt.1 baseAddr
      let ro := img.roStateAtWith baseAddr (fun _ => none)
      x64Target.CodeAddrOk h ro →
      x64Target.FnSpecRo h ro "lk_sf_corevm_exec_cb"
        (Γplain ro "lk_sf_corevm_exec_cb" [i64, i64, i64, i64, i64, i64] [i32]) 1024 0 →
      x64Target.CodeSpecOk h ro (Ψjit ro) 4096 0)
    {fn : Sym} {abi : NativeAbi} {dom : NativeDom} {post : NativePost}
    (hfn : fn ∈ lkSfV2MultiBinRoExports)
    (body : Func (nativeSig abi.args.toList) [i64])
    (hmemFn : (⟨fn, nativeSig abi.args.toList, [i64], body⟩ : Fn) ∈ lkSfV2AdLayerMod.fns)
    (hsw : abi.scratchWellFormed = true)
    (hdomArena : ∀ ins, dom ins = true → nativeArenaDom abi maxNativeArenaBytes ins = true)
    (hbodySpec : ∀ ro, RoConformsAt lkSfV2MultiBinMod ro → LkSfV2MultiBinCodeAddrsNonNull ro →
      ∀ ins, dom ins = true → ∀ inBufs scrBufs,
        ArenaMatchesInputs inBufs ins → ArenaMatchesScratch scrBufs abi.scratch →
        ArenaNoWrap inBufs → ArenaNoWrap scrBufs →
        ∀ m, (arenaMem inBufs ⋆ arenaMem scrBufs) m → ro.mem.inter m = ∅ →
          Γ ro fn (nativeSig abi.args.toList) [i64]
            (nativeArgs inBufs scrBufs abi.args.toList) m
            (fun rets m' => ∃ outs : NativeOutputs,
              ArenaReadsOuts m' scrBufs abi.outs outs ∧ post ins ⟨rets.1, outs⟩)
            (fun _ _ _ _ => False)) :
    img.Spec Amd64.Native.byteSemRoRel8M dom fn abi post := by
  let hsp := assembleX64RoCodeImage_spec {} lkSfV2MultiBinRoExports lkSfV2MultiBinAllX64Code
    lkSfV2MultiBinRoDefs img hbuilt.1
  rcases hsp.choose_spec.choose_spec with ⟨hdo, _, _, harch, hcr, hrt, hsz63, _, _, _, _⟩
  have hok := RoImageOk.of_nxValid hbuilt.2.2.1
  refine spec_byteSemRoRel8M_of_fnSpecGen (nX := 0) (roDirs := hsp.choose)
    (hostOf := x64RoHostOfBuild {} lkSfV2MultiBinRoExports lkSfV2MultiBinAllX64Code
      lkSfV2MultiBinRoDefs img hbuilt.1)
    harch hcr hrt hsz63 (lkSfV2AdX64Cert.bound_le_max fn) hsw lkSfV2MultiBinAllX64Code_noBareRel
    hdo (fun ins hdom =>
      x64_conformingCallRoRel8M_of_dom hcr hrt hsz63 (hok.entry_ok fn hfn) (Nat.le_refl _)
        ins (hdomArena ins hdom))
    fun baseAddr halign hfit => ?_
  obtain ⟨hprog, _, hcodeEnd, hload, _⟩ :=
    x64RoHostOfBuild_loaded {} lkSfV2MultiBinRoExports lkSfV2MultiBinAllX64Code
      lkSfV2MultiBinRoDefs img hbuilt.1 baseAddr hfit
  have ⟨hAddrs, hconf, _⟩ := ro_v2MultiBin_codeAddrs_and_rodata_of_built hbuilt baseAddr halign hfit
  exact ⟨hprog, hcodeEnd, hload, _,
    lkSfV2MultiBinX64_fnSpecGen_8M img hbuilt Γplain Γ hnoexPlain hnoex hL1Plain hL1bPlain
      hL2PlainRef hL2nbPlain hSyncPlain hAccelCbPlain hL1 hL1b hL2Ref hL2nb hL3bPre hpolyMulti
      Ψjit hCbCorePlain hL3bPost hcsJit hmemFn baseAddr halign hfit,
    fun ins hdom inB scrB hin hscr hnwi hnws m hm hdisj =>
      hbodySpec _ hconf hAddrs ins hdom inB scrB hin hscr hnwi hnws m hm hdisj⟩

/-- **Master End-to-End 2-Pass `Amd64.Native.byteSemRoRel8M` Realization (`1,461` fns, ALL `6`
verified 3-`ByteArray` solvers, `0` `CodeSpecOk` hypotheses, `<= std3`)!** -/
theorem lkSfV2MultiBinX64_spec_byteSemRoRel8M
    (hCbCorePlain : ∀ ro, RoConformsAt lkSfV2MultiBinMod ro → LkSfV2MultiBinCodeAddrsNonNull ro →
      ∀ f ∈ lkSfV2CbCoreMod.fns, f.Wf ∧
        ∀ xs m P E, Γplain ro f.name f.as f.rs xs m P E →
          Func.wpRoInd ro (Γplain ro)
            (lkSfV2MultiBinCbCoreCodeSpec (lkSfCoreVmCodeSpec Γplain) ro) f.body xs m P E)
    (hL3bPost : ∀ ro, RoConformsAt lkSfV2MultiBinMod ro → LkSfV2MultiBinCodeAddrsNonNull ro →
      ∀ f ∈ lkSfV2AdPost_fns, f.Wf ∧
        ∀ xs m P E, Γ ro f.name f.as f.rs xs m P E →
          Func.wpRoInd ro (Γ ro)
            (lkSfV2MultiBinAdCodeSpec Γplain Γ (lkSfCoreVmCodeSpec Γplain) ro) f.body xs m P E)
    {fn : Sym} {abi : NativeAbi} {dom : NativeDom} {post : NativePost}
    (hfn : fn ∈ lkSfV2MultiBinRoExports)
    (body : Func (nativeSig abi.args.toList) [i64])
    (hmemFn : (⟨fn, nativeSig abi.args.toList, [i64], body⟩ : Fn) ∈ lkSfV2AdLayerMod.fns)
    (hsw : abi.scratchWellFormed = true)
    (hdomArena : ∀ ins, dom ins = true → nativeArenaDom abi maxNativeArenaBytes ins = true)
    (hbodySpec : ∀ ro, RoConformsAt lkSfV2MultiBinMod ro → LkSfV2MultiBinCodeAddrsNonNull ro →
      ∀ ins, dom ins = true → ∀ inBufs scrBufs,
        ArenaMatchesInputs inBufs ins → ArenaMatchesScratch scrBufs abi.scratch →
        ArenaNoWrap inBufs → ArenaNoWrap scrBufs →
        ∀ m, (arenaMem inBufs ⋆ arenaMem scrBufs) m → ro.mem.inter m = ∅ →
          Γ ro fn (nativeSig abi.args.toList) [i64]
            (nativeArgs inBufs scrBufs abi.args.toList) m
            (fun rets m' => ∃ outs : NativeOutputs,
              ArenaReadsOuts m' scrBufs abi.outs outs ∧ post ins ⟨rets.1, outs⟩)
            (fun _ _ _ _ => False)) :
    img.Spec Amd64.Native.byteSemRoRel8M dom fn abi post :=
  lkSfV2MultiBinX64_spec_byteSemRoRel8M_withJit img hbuilt Γplain Γ hnoexPlain hnoex hL1Plain
    hL1bPlain hL2PlainRef hL2nbPlain hSyncPlain hAccelCbPlain hL1 hL1b hL2Ref hL2nb hL3bPre
    hpolyMulti (lkSfCoreVmCodeSpec Γplain) hCbCorePlain hL3bPost
    (fun _ _ _ hca hcv => lkSf_csMv_of_singleton hca
      (hcv.mono_bound (by omega : 1024 ≤ 4096) (by change 4096 + 8 ≤ 2 ^ 64; omega)))
    hfn body hmemFn hsw hdomArena hbodySpec

end MultiBin8M

end

/-! ## 6. Direct `<= std3` Audit (`100%` Direct `#assert_std3`) -/

#assert_std3 lkSfV2MultiBinExtraCodeSyms
#assert_std3 lkSfV2MultiBinRoExports
#assert_std3 lkSfV2MultiBinRoExports_nodup
#assert_std3 lkSfV2RoExports_sub_multiBinRoExports
#assert_std3 lkSfV2AllFnAddrSyms_sub_multiBinRoExports
#assert_std3 lkSfV2MultiBinExtraCodeSyms_sub_roExports
#assert_std3 LkSfV2MultiBinCodeAddrsNonNull
#assert_std3 lkSfV2MultiBinRoDefs
#assert_std3 lkSfV2MultiBinMod
#assert_std3 lkSfV2MultiBinAllFns
#assert_std3 lkSfV2MultiBinAllX64Code
#assert_std3 lkSfV2MultiBinX64Built
#assert_std3 lkSfV2MultiBinAllX64_namesNodup
#assert_std3 lkSfV2MultiBinAllX64_total_fns
#assert_std3 lkSfV2MultiBinAllX64Code_abiClean
#assert_std3 lkSfV2MultiBinAllX64Code_noBareRel
#assert_std3 rodataMemAt_extract_v2MultiBinTable_and_builtinMv
#assert_std3 rodataMemAt_extract_v2MultiBinBuiltinMv
#assert_std3 ro_v2MultiBin_codeAddrs_and_rodata_of_built
#assert_std3 lkSfV2MultiBinCbCoreCodeSpec
#assert_std3 lkSfV2MultiBinAdCodeSpec
#assert_std3 lkSfV2MultiBinX64_fnSpecGen_8M
#assert_std3 lkSfV2MultiBinX64_spec_byteSemRoRel8M_withJit
#assert_std3 lkSfV2MultiBinX64_spec_byteSemRoRel8M

end LeanQbeTest.T.Lk4fSfV2MultiBinX64Emit
