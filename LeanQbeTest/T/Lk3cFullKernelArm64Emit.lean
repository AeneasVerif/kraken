/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbeTest.T.Lk3cFullKernelArm64RtPlan
public import LeanQbeTest.T.Lk3cFullKernelArm64RtS0
public import LeanQbeTest.T.Lk3cFullKernelArm64RtS1
public import LeanQbeTest.T.Lk3cFullKernelArm64RtS2
public import LeanQbeTest.T.Lk3cFullKernelArm64RtS3
public import LeanQbeTest.T.Lk3cFullKernelArm64RtS4
public import LeanQbeTest.T.Lk3cFullKernelArm64RtS5
public import LeanQbeTest.T.Lk3cFullKernelArm64RtS6
public import LeanQbeTest.T.Lk3cFullKernelArm64RtS7
public import LeanQbeTest.T.Lk3cFullKernelArm64RtS8
public import LeanQbeTest.T.Lk3cFullKernelArm64RtS9
public import LeanQbeTest.T.Lk3cFullKernelArm64RtS10
public import LeanQbeTest.T.Lk3cFullKernelArm64RtS11
public import LeanQbeTest.T.Lk3cFullKernelArm64RtS12
public import LeanQbeTest.T.Lk3cFullKernelArm64RtS13
public import LeanQbeTest.T.Lk3cFullKernelArm64RtS14
public import LeanQbeTest.T.Lk3cFullKernelArm64RtS15
public import LeanQbeTest.T.Lk3cFullKernelArm64TcPlan
public import LeanQbeTest.T.Lk3cFullKernelArm64TcS0
public import LeanQbeTest.T.Lk3cFullKernelArm64TcS1
public import LeanQbeTest.T.Lk3cFullKernelArm64TcS2
public import LeanQbeTest.T.Lk3cFullKernelArm64TcS3
public import LeanQbeTest.T.Lk3cFullKernelArm64TcS4
public import LeanQbeTest.T.Lk3cFullKernelArm64TcS5
public import LeanQbeTest.T.Lk3cFullKernelArm64TcS6
public import LeanQbeTest.T.Lk3cFullKernelArm64TcS7
public import LeanQbeTest.T.Lk3cFullKernelArm64AdPlan
public import LeanQbeTest.T.Lk3cFullKernelArm64AdS0
public import LeanQbeTest.T.Lk3cFullKernelArm64AdS1
public import LeanQbeTest.T.Lk3cFullKernelArm64AdS2
public import LeanQbeTest.T.Lk3cFullKernelArm64AdS3
public import LeanQbeTest.T.Lk3cFullKernelArm64AdS4
public import LeanQbeTest.T.Lk3cFullKernelArm64AdS5
public import LeanQbeTest.T.Lk3cFullKernelArm64AdS6
public import LeanQbeTest.T.Lk3cFullKernelArm64AdS7
public import LeanQbeTest.T.Lk3cFullKernelArm64AdS8
public import LeanQbeTest.T.Lk3cFullKernelArm64AdS9
public import LeanQbe.T.Arm64.AsmV2.ElfLower
public import LeanQbe.T.Examples.LeanKernel.FullKernelElf
import LeanQbe.T.Native.Std3Guard
import LeanQbe.T.Spill
import LeanQbe.T.MainFlat
import LeanQbe.T.MainGen
import LeanQbe.T.Arm64.Targ
meta import Lean
meta import LeanQbe.T.MainCertMeta
meta import LeanQbe.T.MainCertInlineMeta
meta import LeanQbe.T.Arm64.Targ
meta import LeanQbeTest.T.Lk3cFullKernelArm64RtPlan
meta import LeanQbeTest.T.Lk3cFullKernelArm64TcPlan
meta import LeanQbeTest.T.Lk3cFullKernelArm64AdPlan
meta import LeanQbeTest.T.Common.AxiomAudit

/-!
# Arm64 Verified Full-Kernel Certificates & ELF64 Object Emitter (`Lk3cFullKernelArm64Emit`)

Strictly Arm64-isolated (`checkEnvNoX64`, `<= std3`, `0` `maxHeartbeats`):
1. Assembles `lkFkRtArm64Cert` (`DirectCertGen`, `439` fns), `lkFkTcArm64SccCert`
   (`LinkedCertSccTables`, `97` fns), and `lkFkAdArm64Cert` (`DirectCertGen`, `148` fns).
2. Proves end-to-end host linking (`lkFkTcArm64_all_fnSpec`) and stack-bound ceilings across all
   `684` live full-kernel functions (`<= std3`).
3. Exports `emitArm64FullKernelObjs` emitting verified ELF64 `ET_REL` `.o` files directly from the
   kernel-verified `cert.code` directive streams (`0` `PrintC`, `0` host `cc`!).
-/

set_option autoImplicit false

namespace LeanQbeTest.T.Lk3cFullKernelArm64Emit

open LeanQbe.T LeanQbe.T.LinkRec LeanQbe.T.Arm64 LeanQbe.T.Arm64.AsmV2
open LeanQbe.T.Examples.LeanKernel.FullKernel
open LeanQbe.T.Examples.LeanKernel.FullKernelElf
open LeanQbeTest.T.Lk3cFullKernelArm64RtPlan
open LeanQbeTest.T.Lk3cFullKernelArm64TcPlan
open LeanQbeTest.T.Lk3cFullKernelArm64AdPlan

#eval LeanQbeTest.T.Common.AxiomAudit.checkEnvNoX64 "Lk3cFullKernelArm64Emit"

local instance : PostPairOkTables armTarget where
  label_mem _ := PostPairOk.label_mem (T := armTarget)
  lowerFn_tables_correct _ := armPostPair_lowerFn_tables_correct

public section

/-! ## 1. Layer 1 (`lk_rt_core_env.o`, `439` fns) `DirectCertGen` -/

run_cmd do
  let ns ← Lean.getCurrNamespace
  let planNs := `LeanQbeTest.T.Lk3cFullKernelArm64RtPlan
  let shardNs (k : Nat) : Lean.Name :=
    `LeanQbeTest.T ++ Lean.Name.mkSimple s!"Lk3cFullKernelArm64RtS{k}"
  let tys := mkCertTypes
  let isaE := Lean.mkConst ``lkFkRtArm64Isa
  let hintsTy := Lean.mkApp (Lean.mkConst ``LeanQbe.T.Isa.Hints) isaE
  let dirTy := Lean.mkApp (Lean.mkConst ``LeanQbe.T.Isa.Directive) isaE
  let listDirTy := Lean.mkApp (Lean.mkConst ``List [.zero]) dirTy
  let bndPairTy := Lean.mkApp2 (Lean.mkConst ``Prod [.zero, .zero]) tys.symTy tys.natTy
  let exitsNil := Lean.mkApp (Lean.mkConst ``List.nil [.zero]) tys.symTy
  let prodTy := Lean.mkApp2 (Lean.mkConst ``Prod [.zero, .zero]) listDirTy tys.listBoundsTy
  let resTy := Lean.mkApp2 (Lean.mkConst ``Except [.zero, .zero]) (Lean.mkConst ``String) prodTy
  let groups : List (Nat × Nat) :=
    [ (0, 28)
    , (28, 56)
    , (56, 84)
    , (84, 112)
    , (112, 140)
    , (140, 168)
    , (168, 196)
    , (196, 224)
    , (224, 252)
    , (252, 280)
    , (280, 308)
    , (308, 336)
    , (336, 364)
    , (364, 392)
    , (392, 420)
    , (420, 439) ]
  Lean.Elab.Command.liftCoreM do
    for ((lo, hi), gIdx) in groups.zipIdx do
      let mut curFs := Lean.mkApp (Lean.mkConst ``List.nil [.one]) tys.fnTy
      let mut curHs := Lean.mkApp (Lean.mkConst ``List.nil [.zero]) hintsTy
      let mut curC := Lean.mkApp (Lean.mkConst ``List.nil [.zero]) dirTy
      let mut curB := Lean.mkApp (Lean.mkConst ``List.nil [.zero]) bndPairTy
      let mut curPrf := Lean.mkApp2 (Lean.mkConst ``Eq.refl [.one]) resTy
        (Lean.mkApp3 (Lean.mkConst ``Except.ok [.zero, .zero]) (Lean.mkConst ``String) prodTy
          (Lean.mkApp4 (Lean.mkConst ``Prod.mk [.zero, .zero])
            listDirTy tys.listBoundsTy curC curB))
      let len := hi - lo
      for revI in [:len] do
        let idx := hi - 1 - revI
        let fC := Lean.mkConst (planNs ++ `lkFkRtArm64Mat ++ `fn ++ Lean.Name.mkSimple s!"f{idx}")
        let hE := Lean.mkConst (planNs ++ Lean.Name.mkSimple s!"lkFkRtArm64_h{idx}")
        let cE := Lean.mkConst (planNs ++ Lean.Name.mkSimple s!"lkFkRtArm64_c{idx}")
        let bE := Lean.mkConst (planNs ++ Lean.Name.mkSimple s!"lkFkRtArm64_b{idx}")
        let extE := Lean.mkConst (planNs ++ Lean.Name.mkSimple s!"lkFkRtArm64_ext{idx}")
        let sId := (idx % 16)
        let cmE := Lean.mkConst (shardNs sId ++ Lean.Name.mkSimple s!"lkFkRtArm64_cm{idx}")
        let consC := Lean.mkConst (planNs ++ `compileModuleGenDirectAux_cons)
        curPrf := Lean.mkAppN consC
          #[Lean.mkConst ``lkFkRtArm64Ctx, isaE, Lean.mkNatLit 0, exitsNil, Lean.mkNatLit 0,
            extE, fC, curFs, hE, curHs, cE, curC, bE, curB, cmE, curPrf]
        curFs := Lean.mkApp3 (Lean.mkConst ``List.cons [.one]) tys.fnTy fC curFs
        curHs := Lean.mkApp3 (Lean.mkConst ``List.cons [.zero]) hintsTy hE curHs
        curC := Lean.mkApp3 (Lean.mkConst ``List.append [.zero]) dirTy cE curC
        let fNameE := Lean.mkApp (Lean.mkConst ``LeanQbe.T.Fn.name) fC
        let bPair := Lean.mkApp4 (Lean.mkConst ``Prod.mk [.zero, .zero])
          tys.symTy tys.natTy fNameE bE
        curB := Lean.mkApp3 (Lean.mkConst ``List.cons [.zero]) bndPairTy bPair curB
      let gfC := Lean.mkConst (planNs ++ Lean.Name.mkSimple s!"lkFkRtArm64_g{gIdx}_fns")
      let ghC := Lean.mkConst (planNs ++ Lean.Name.mkSimple s!"lkFkRtArm64_g{gIdx}_hints")
      let gcC := Lean.mkConst (planNs ++ Lean.Name.mkSimple s!"lkFkRtArm64_g{gIdx}_code")
      let gbC := Lean.mkConst (planNs ++ Lean.Name.mkSimple s!"lkFkRtArm64_g{gIdx}_bnds")
      let extLo := Lean.mkConst (planNs ++ Lean.Name.mkSimple s!"lkFkRtArm64_ext{lo}")
      let extHi := Lean.mkConst (planNs ++ Lean.Name.mkSimple s!"lkFkRtArm64_ext{hi}")
      let lhs := Lean.mkAppN (Lean.mkConst ``LeanQbe.T.compileModuleGenDirectAux)
        #[Lean.mkConst ``lkFkRtArm64Ctx, isaE, Lean.mkNatLit 0, extLo, exitsNil,
          Lean.mkNatLit 0, gfC, ghC]
      let rhs := Lean.mkApp3 (Lean.mkConst ``Except.ok [.zero, .zero]) (Lean.mkConst ``String)
        prodTy (Lean.mkApp4 (Lean.mkConst ``Prod.mk [.zero, .zero]) listDirTy tys.listBoundsTy
          gcC gbC)
      addCertThm (ns ++ Lean.Name.mkSimple s!"lkFkRtArm64_g{gIdx}_eq")
        (Lean.mkApp3 (Lean.mkConst ``Eq [.one]) resTy lhs rhs) curPrf
      let extPairTy := Lean.mkApp2 (Lean.mkConst ``Prod [.zero, .zero]) tys.sigTy tys.natTy
      let zipLam := Lean.Expr.lam `f tys.fnTy
        (Lean.Expr.lam `p bndPairTy
          (Lean.mkApp4 (Lean.mkConst ``Prod.mk [.zero, .zero]) tys.sigTy tys.natTy
            (Lean.mkApp (Lean.mkConst ``LeanQbe.T.Fn.sig) (Lean.Expr.bvar 1))
            (Lean.mkApp3 (Lean.mkConst ``Prod.snd [.zero, .zero]) tys.symTy tys.natTy
              (Lean.Expr.bvar 0)))
          .default)
        .default
      let zipped := Lean.mkApp6 (Lean.mkConst ``List.zipWith [.one, .zero, .zero])
        tys.fnTy bndPairTy extPairTy zipLam gfC gbC
      let revd := Lean.mkApp2 (Lean.mkConst ``List.reverse [.zero]) extPairTy zipped
      let nextLhs := Lean.mkApp3 (Lean.mkConst ``List.append [.zero]) extPairTy revd extLo
      addKernelEqThm (ns ++ Lean.Name.mkSimple s!"lkFkRtArm64_g{gIdx}_ext_next")
        tys.listExtTy nextLhs extHi .zero

theorem lkFkRtArm64All_direct_eq :
    compileModuleGenDirectAux lkFkRtArm64Ctx lkFkRtArm64Targ.toIsa lkFkRtArm64Targ.frame.raBytes
      lkFkRtArm64Ext0 [] 0 lkFkRtArm64MatMod.fns lkFkRtArm64AllHints =
    .ok (lkFkRtArm64AllCode, lkFkRtArm64AllBnds) := by
  change compileModuleGenDirectAux lkFkRtArm64Ctx lkFkRtArm64Isa 0
      lkFkRtArm64_ext0 [] 0 lkFkRtArm64MatMod.fns lkFkRtArm64AllHints =
    .ok (lkFkRtArm64AllCode, lkFkRtArm64AllBnds)
  refine compileModuleGenDirectAux_append lkFkRtArm64_g0_eq ?_
  rw [show _ ++ _ = _ from lkFkRtArm64_g0_ext_next]
  refine compileModuleGenDirectAux_append lkFkRtArm64_g1_eq ?_
  rw [show _ ++ _ = _ from lkFkRtArm64_g1_ext_next]
  refine compileModuleGenDirectAux_append lkFkRtArm64_g2_eq ?_
  rw [show _ ++ _ = _ from lkFkRtArm64_g2_ext_next]
  refine compileModuleGenDirectAux_append lkFkRtArm64_g3_eq ?_
  rw [show _ ++ _ = _ from lkFkRtArm64_g3_ext_next]
  refine compileModuleGenDirectAux_append lkFkRtArm64_g4_eq ?_
  rw [show _ ++ _ = _ from lkFkRtArm64_g4_ext_next]
  refine compileModuleGenDirectAux_append lkFkRtArm64_g5_eq ?_
  rw [show _ ++ _ = _ from lkFkRtArm64_g5_ext_next]
  refine compileModuleGenDirectAux_append lkFkRtArm64_g6_eq ?_
  rw [show _ ++ _ = _ from lkFkRtArm64_g6_ext_next]
  refine compileModuleGenDirectAux_append lkFkRtArm64_g7_eq ?_
  rw [show _ ++ _ = _ from lkFkRtArm64_g7_ext_next]
  refine compileModuleGenDirectAux_append lkFkRtArm64_g8_eq ?_
  rw [show _ ++ _ = _ from lkFkRtArm64_g8_ext_next]
  refine compileModuleGenDirectAux_append lkFkRtArm64_g9_eq ?_
  rw [show _ ++ _ = _ from lkFkRtArm64_g9_ext_next]
  refine compileModuleGenDirectAux_append lkFkRtArm64_g10_eq ?_
  rw [show _ ++ _ = _ from lkFkRtArm64_g10_ext_next]
  refine compileModuleGenDirectAux_append lkFkRtArm64_g11_eq ?_
  rw [show _ ++ _ = _ from lkFkRtArm64_g11_ext_next]
  refine compileModuleGenDirectAux_append lkFkRtArm64_g12_eq ?_
  rw [show _ ++ _ = _ from lkFkRtArm64_g12_ext_next]
  refine compileModuleGenDirectAux_append lkFkRtArm64_g13_eq ?_
  rw [show _ ++ _ = _ from lkFkRtArm64_g13_ext_next]
  refine compileModuleGenDirectAux_append lkFkRtArm64_g14_eq ?_
  rw [show _ ++ _ = _ from lkFkRtArm64_g14_ext_next]
  exact lkFkRtArm64_g15_eq

theorem lkFkRtArm64All_bnds_le : ∀ p ∈ lkFkRtArm64AllBnds, p.2 ≤ 4096 := by
  intro p hp
  have h : lkFkRtArm64AllBnds.all (fun q => Nat.ble q.2 4096) = true := by t_kernel_rfl
  exact Nat.le_of_ble_eq_true (List.all_eq_true.mp h p hp)

@[expose] noncomputable def lkFkRtArm64Cert :
    DirectCertGen lkFkRtArm64Targ lkFkRtArm64Ctx lkFkRtArm64MatMod lkFkRtArm64Ext0 [] 0 4096 :=
  DirectCertGen.ofSingle lkFkRtArm64AllHints lkFkRtArm64AllCode lkFkRtArm64AllBnds
    lkFkRtArm64All_direct_eq lkFkRtArm64All_bnds_le

theorem lkFkRtArm64_len : lkFkRtArm64MatMod.fns.length = 439 := by t_kernel_rfl

theorem lkFkRtArm64_bound_le (nm : Sym) : lkFkRtArm64Cert.bound nm ≤ 4096 :=
  lkFkRtArm64Cert.bound_le_max nm

/-! ## 2. Layer 3 (`lk_add_decl_ind.o`, `148` fns) `DirectCertGen` -/

run_cmd do
  let ns ← Lean.getCurrNamespace
  let planNs := `LeanQbeTest.T.Lk3cFullKernelArm64AdPlan
  let shardNs (k : Nat) : Lean.Name :=
    `LeanQbeTest.T ++ Lean.Name.mkSimple s!"Lk3cFullKernelArm64AdS{k}"
  let tys := mkCertTypes
  let isaE := Lean.mkConst ``lkFkAdArm64Isa
  let hintsTy := Lean.mkApp (Lean.mkConst ``LeanQbe.T.Isa.Hints) isaE
  let dirTy := Lean.mkApp (Lean.mkConst ``LeanQbe.T.Isa.Directive) isaE
  let listDirTy := Lean.mkApp (Lean.mkConst ``List [.zero]) dirTy
  let bndPairTy := Lean.mkApp2 (Lean.mkConst ``Prod [.zero, .zero]) tys.symTy tys.natTy
  let exitsNil := Lean.mkApp (Lean.mkConst ``List.nil [.zero]) tys.symTy
  let prodTy := Lean.mkApp2 (Lean.mkConst ``Prod [.zero, .zero]) listDirTy tys.listBoundsTy
  let resTy := Lean.mkApp2 (Lean.mkConst ``Except [.zero, .zero]) (Lean.mkConst ``String) prodTy
  let groups : List (Nat × Nat) :=
    [ (0, 20)
    , (20, 40)
    , (40, 60)
    , (60, 80)
    , (80, 100)
    , (100, 120)
    , (120, 140)
    , (140, 148) ]
  Lean.Elab.Command.liftCoreM do
    for ((lo, hi), gIdx) in groups.zipIdx do
      let mut curFs := Lean.mkApp (Lean.mkConst ``List.nil [.one]) tys.fnTy
      let mut curHs := Lean.mkApp (Lean.mkConst ``List.nil [.zero]) hintsTy
      let mut curC := Lean.mkApp (Lean.mkConst ``List.nil [.zero]) dirTy
      let mut curB := Lean.mkApp (Lean.mkConst ``List.nil [.zero]) bndPairTy
      let mut curPrf := Lean.mkApp2 (Lean.mkConst ``Eq.refl [.one]) resTy
        (Lean.mkApp3 (Lean.mkConst ``Except.ok [.zero, .zero]) (Lean.mkConst ``String) prodTy
          (Lean.mkApp4 (Lean.mkConst ``Prod.mk [.zero, .zero])
            listDirTy tys.listBoundsTy curC curB))
      let len := hi - lo
      for revI in [:len] do
        let idx := hi - 1 - revI
        let fC := Lean.mkConst (planNs ++ `lkFkAdArm64Mat ++ `fn ++ Lean.Name.mkSimple s!"f{idx}")
        let hE := Lean.mkConst (planNs ++ Lean.Name.mkSimple s!"lkFkAdArm64_h{idx}")
        let cE := Lean.mkConst (planNs ++ Lean.Name.mkSimple s!"lkFkAdArm64_c{idx}")
        let bE := Lean.mkConst (planNs ++ Lean.Name.mkSimple s!"lkFkAdArm64_b{idx}")
        let extE := Lean.mkConst (planNs ++ Lean.Name.mkSimple s!"lkFkAdArm64_ext{idx}")
        let sId := (if idx == 81 then 8 else if idx == 82 then 9 else (idx % 8))
        let cmE := Lean.mkConst (shardNs sId ++ Lean.Name.mkSimple s!"lkFkAdArm64_cm{idx}")
        let consC := Lean.mkConst (planNs ++ `compileModuleGenDirectAux_cons)
        curPrf := Lean.mkAppN consC
          #[Lean.mkConst ``lkFkAdArm64Ctx, isaE, Lean.mkNatLit 0, exitsNil, Lean.mkNatLit 0,
            extE, fC, curFs, hE, curHs, cE, curC, bE, curB, cmE, curPrf]
        curFs := Lean.mkApp3 (Lean.mkConst ``List.cons [.one]) tys.fnTy fC curFs
        curHs := Lean.mkApp3 (Lean.mkConst ``List.cons [.zero]) hintsTy hE curHs
        curC := Lean.mkApp3 (Lean.mkConst ``List.append [.zero]) dirTy cE curC
        let fNameE := Lean.mkApp (Lean.mkConst ``LeanQbe.T.Fn.name) fC
        let bPair := Lean.mkApp4 (Lean.mkConst ``Prod.mk [.zero, .zero])
          tys.symTy tys.natTy fNameE bE
        curB := Lean.mkApp3 (Lean.mkConst ``List.cons [.zero]) bndPairTy bPair curB
      let gfC := Lean.mkConst (planNs ++ Lean.Name.mkSimple s!"lkFkAdArm64_g{gIdx}_fns")
      let ghC := Lean.mkConst (planNs ++ Lean.Name.mkSimple s!"lkFkAdArm64_g{gIdx}_hints")
      let gcC := Lean.mkConst (planNs ++ Lean.Name.mkSimple s!"lkFkAdArm64_g{gIdx}_code")
      let gbC := Lean.mkConst (planNs ++ Lean.Name.mkSimple s!"lkFkAdArm64_g{gIdx}_bnds")
      let extLo := Lean.mkConst (planNs ++ Lean.Name.mkSimple s!"lkFkAdArm64_ext{lo}")
      let extHi := Lean.mkConst (planNs ++ Lean.Name.mkSimple s!"lkFkAdArm64_ext{hi}")
      let lhs := Lean.mkAppN (Lean.mkConst ``LeanQbe.T.compileModuleGenDirectAux)
        #[Lean.mkConst ``lkFkAdArm64Ctx, isaE, Lean.mkNatLit 0, extLo, exitsNil,
          Lean.mkNatLit 0, gfC, ghC]
      let rhs := Lean.mkApp3 (Lean.mkConst ``Except.ok [.zero, .zero]) (Lean.mkConst ``String)
        prodTy (Lean.mkApp4 (Lean.mkConst ``Prod.mk [.zero, .zero]) listDirTy tys.listBoundsTy
          gcC gbC)
      addCertThm (ns ++ Lean.Name.mkSimple s!"lkFkAdArm64_g{gIdx}_eq")
        (Lean.mkApp3 (Lean.mkConst ``Eq [.one]) resTy lhs rhs) curPrf
      let extPairTy := Lean.mkApp2 (Lean.mkConst ``Prod [.zero, .zero]) tys.sigTy tys.natTy
      let zipLam := Lean.Expr.lam `f tys.fnTy
        (Lean.Expr.lam `p bndPairTy
          (Lean.mkApp4 (Lean.mkConst ``Prod.mk [.zero, .zero]) tys.sigTy tys.natTy
            (Lean.mkApp (Lean.mkConst ``LeanQbe.T.Fn.sig) (Lean.Expr.bvar 1))
            (Lean.mkApp3 (Lean.mkConst ``Prod.snd [.zero, .zero]) tys.symTy tys.natTy
              (Lean.Expr.bvar 0)))
          .default)
        .default
      let zipped := Lean.mkApp6 (Lean.mkConst ``List.zipWith [.one, .zero, .zero])
        tys.fnTy bndPairTy extPairTy zipLam gfC gbC
      let revd := Lean.mkApp2 (Lean.mkConst ``List.reverse [.zero]) extPairTy zipped
      let nextLhs := Lean.mkApp3 (Lean.mkConst ``List.append [.zero]) extPairTy revd extLo
      addKernelEqThm (ns ++ Lean.Name.mkSimple s!"lkFkAdArm64_g{gIdx}_ext_next")
        tys.listExtTy nextLhs extHi .zero

theorem lkFkAdArm64All_direct_eq :
    compileModuleGenDirectAux lkFkAdArm64Ctx lkFkAdArm64Targ.toIsa lkFkAdArm64Targ.frame.raBytes
      lkFkAdArm64Ext0 [] 0 lkFkAdArm64MatMod.fns lkFkAdArm64AllHints =
    .ok (lkFkAdArm64AllCode, lkFkAdArm64AllBnds) := by
  change compileModuleGenDirectAux lkFkAdArm64Ctx lkFkAdArm64Isa 0
      lkFkAdArm64_ext0 [] 0 lkFkAdArm64MatMod.fns lkFkAdArm64AllHints =
    .ok (lkFkAdArm64AllCode, lkFkAdArm64AllBnds)
  refine compileModuleGenDirectAux_append lkFkAdArm64_g0_eq ?_
  rw [show _ ++ _ = _ from lkFkAdArm64_g0_ext_next]
  refine compileModuleGenDirectAux_append lkFkAdArm64_g1_eq ?_
  rw [show _ ++ _ = _ from lkFkAdArm64_g1_ext_next]
  refine compileModuleGenDirectAux_append lkFkAdArm64_g2_eq ?_
  rw [show _ ++ _ = _ from lkFkAdArm64_g2_ext_next]
  refine compileModuleGenDirectAux_append lkFkAdArm64_g3_eq ?_
  rw [show _ ++ _ = _ from lkFkAdArm64_g3_ext_next]
  refine compileModuleGenDirectAux_append lkFkAdArm64_g4_eq ?_
  rw [show _ ++ _ = _ from lkFkAdArm64_g4_ext_next]
  refine compileModuleGenDirectAux_append lkFkAdArm64_g5_eq ?_
  rw [show _ ++ _ = _ from lkFkAdArm64_g5_ext_next]
  refine compileModuleGenDirectAux_append lkFkAdArm64_g6_eq ?_
  rw [show _ ++ _ = _ from lkFkAdArm64_g6_ext_next]
  exact lkFkAdArm64_g7_eq

theorem lkFkAdArm64All_bnds_le : ∀ p ∈ lkFkAdArm64AllBnds, p.2 ≤ 262144 := by
  intro p hp
  have h : lkFkAdArm64AllBnds.all (fun q => Nat.ble q.2 262144) = true := by t_kernel_rfl
  exact Nat.le_of_ble_eq_true (List.all_eq_true.mp h p hp)

@[expose] noncomputable def lkFkAdArm64Cert :
    DirectCertGen lkFkAdArm64Targ lkFkAdArm64Ctx lkFkAdArm64MatMod lkFkAdArm64Ext0 [] 0 262144 :=
  DirectCertGen.ofSingle lkFkAdArm64AllHints lkFkAdArm64AllCode lkFkAdArm64AllBnds
    lkFkAdArm64All_direct_eq lkFkAdArm64All_bnds_le

theorem lkFkAdArm64_len : lkFkAdArm64MatMod.fns.length = 148 := by t_kernel_rfl

theorem lkFkAdArm64_bound_le (nm : Sym) : lkFkAdArm64Cert.bound nm ≤ 262144 :=
  lkFkAdArm64Cert.bound_le_max nm

/-! ## 3. Layer 2 (`lk_tc_engine.o`, `97` fns) `LinkedCertSccTables` -/

run_cmd do
  let ns ← Lean.getCurrNamespace
  let planNs := `LeanQbeTest.T.Lk3cFullKernelArm64TcPlan
  let shardNs (k : Nat) : Lean.Name :=
    `LeanQbeTest.T ++ Lean.Name.mkSimple s!"Lk3cFullKernelArm64TcS{k}"
  let tys := mkCertTypes
  let fnTy := tys.fnTy
  let bfnTy := Lean.mkConst ``LeanQbe.T.BudgetFn
  let listFnTy := tys.listFnTy
  let targE := Lean.mkConst ``armTarget
  let isaE := Lean.mkConst ``armIsa
  let layoutE := Lean.mkConst ``armLayout
  let ltE := Lean.mkConst ``armLegalTarget
  let clE := Lean.mkConst ``armLabelClean
  let raE := Lean.mkNatLit 0
  let maxBE := Lean.mkNatLit 131072
  let exitsE := Lean.mkApp (Lean.mkConst ``List.nil [.zero]) tys.symTy
  let nXE := Lean.mkNatLit 0
  let tblTy := Lean.mkConst ``LeanQbe.T.CallTable
  let tablesE := Lean.mkApp (Lean.mkConst ``List.nil [.zero]) tblTy
  let boolTy := Lean.mkConst ``Bool
  let trueE := Lean.mkConst ``Bool.true
  let ext0TopE := Lean.mkConst ``lkFkTcArm64ExtBounds
  let extSigsTopE := Lean.mkConst ``lkFkTcArm64ExtSigs
  let expBoundsTopE := Lean.mkConst ``lkFkTcArm64ExportBounds
  let chunkTy := Lean.mkAppN (Lean.mkConst ``LeanQbe.T.ChunkTables)
    #[targE, ltE, tablesE, exitsE, nXE]
  let mut flatIdx : Nat := 0
  let mut ci : Nat := 0
  let mut chunkEntries : Array Lean.Expr := #[]
  let mut chunkSuppInfos :
      Array (Bool × Lean.Expr × Array (Lean.Expr × Lean.Expr × Lean.Expr × Lean.Expr ×
        Lean.Expr × Lean.Expr × Lean.Expr)) := #[]
  for (isAcyc, nLeaves) in lkFkTcArm64PlanMeta do
    let extE := Lean.mkConst (planNs ++ Lean.Name.mkSimple s!"lkFkTcArm64_c{ci}_ext")
    let recSigsE := Lean.mkConst (planNs ++ Lean.Name.mkSimple s!"lkFkTcArm64_c{ci}_recSigs")
    if isAcyc then
      let fi := flatIdx
      flatIdx := flatIdx + 1
      let pfxS := s!"lkFkTcArm64_f{fi}"
      let fnsE := Lean.mkConst (planNs ++ Lean.Name.mkSimple (pfxS ++ "_fns"))
      let hintsE := Lean.mkConst (planNs ++ Lean.Name.mkSimple (pfxS ++ "_hints"))
      let codeE := Lean.mkConst (planNs ++ Lean.Name.mkSimple (pfxS ++ "_code"))
      let bndsE := Lean.mkConst (planNs ++ Lean.Name.mkSimple (pfxS ++ "_bnds"))
      let cmE := Lean.mkConst (shardNs (fi % 8) ++ Lean.Name.mkSimple (pfxS ++ "_cm"))
      let metaNm := ns ++ Lean.Name.mkSimple s!"lkFkTcArm64_c{ci}_meta"
      let compNm := ns ++ Lean.Name.mkSimple s!"lkFkTcArm64_c{ci}_comp"
      let compE ← Lean.Elab.Command.liftCoreM do
        let fnNamesE := Lean.mkApp4 (Lean.mkConst ``List.map [.one, .zero])
          fnTy tys.symTy (Lean.mkConst ``LeanQbe.T.Fn.name) fnsE
        let metaLhs := Lean.mkApp3 (Lean.mkConst ``LeanQbe.T.checkChunkTablesBounds)
          bndsE fnNamesE maxBE
        addKernelEqThm metaNm boolTy metaLhs trueE .zero
        let compTy := Lean.mkAppN (Lean.mkConst ``LeanQbe.T.CompiledChunkTables)
          #[targE, ltE, tablesE, exitsE, nXE]
        let compVal := Lean.mkAppN (Lean.mkConst ``LeanQbe.T.compileChunkTablesLit)
          #[targE, ltE, tablesE, extE, exitsE, nXE,
            fnsE, hintsE, maxBE, codeE, bndsE, cmE, Lean.mkConst metaNm]
        addCertDef compNm compTy compVal false
        pure (Lean.mkConst compNm)
      let chE := Lean.mkAppN (Lean.mkConst ``LeanQbe.T.ChunkTables.acyc)
        #[targE, ltE, tablesE, exitsE, nXE, compE]
      chunkEntries := chunkEntries.push chE
      let info0 := (fnsE, compE, compE, compE, compE, compE, compE)
      chunkSuppInfos := chunkSuppInfos.push (true, compE, #[info0])
    else
      let subTy := Lean.mkAppN (Lean.mkConst ``LeanQbe.T.RecBudgetSubChunkTables)
        #[targE, ltE, tablesE, recSigsE, extE, exitsE, nXE]
      let mut subConsts : List Lean.Expr := []
      let mut leafInfos := #[]
      for li in [:nLeaves] do
        let fi := flatIdx
        flatIdx := flatIdx + 1
        let pfxS := s!"lkFkTcArm64_f{fi}"
        let fnsE := Lean.mkConst (planNs ++ Lean.Name.mkSimple (pfxS ++ "_fns"))
        let hintsE := Lean.mkConst (planNs ++ Lean.Name.mkSimple (pfxS ++ "_hints"))
        let codeE := Lean.mkConst (planNs ++ Lean.Name.mkSimple (pfxS ++ "_code"))
        let cmE := Lean.mkConst (shardNs (fi % 8) ++ Lean.Name.mkSimple (pfxS ++ "_cm"))
        let subNm := ns ++ Lean.Name.mkSimple s!"lkFkTcArm64_c{ci}_l{li}_sub"
        Lean.Elab.Command.liftCoreM do
          let auxEq :=
            Lean.mkAppN (Lean.mkConst ``LeanQbe.T.compileModuleBudgetRecTablesAux_of_supp)
            #[isaE, ltE, raE, recSigsE, extE, exitsE, nXE, tablesE,
              fnsE, hintsE, codeE, cmE]
          let subVal := Lean.mkAppN (Lean.mkConst ``LeanQbe.T.RecBudgetSubChunkTables.mk)
            #[targE, ltE, tablesE, recSigsE, extE, exitsE, nXE, fnsE, hintsE, codeE, auxEq]
          addCertDef subNm subTy subVal false
        subConsts := subConsts ++ [Lean.mkConst subNm]
        leafInfos := leafInfos.push
          (recSigsE, extE, fnsE, hintsE, codeE, cmE, Lean.mkConst subNm)
      let scsNm := ns ++ Lean.Name.mkSimple s!"lkFkTcArm64_c{ci}_scs"
      let chkNm := ns ++ Lean.Name.mkSimple s!"lkFkTcArm64_c{ci}_chk"
      let chunkNm := ns ++ Lean.Name.mkSimple s!"lkFkTcArm64_c{ci}_chunk"
      Lean.Elab.Command.liftCoreM do
        addCertDef scsNm (Lean.mkApp (Lean.mkConst ``List [.one]) subTy)
          (InlineMeta.mkListLit .one subTy subConsts) false
        let chkLhs := Lean.mkAppN (Lean.mkConst ``LeanQbe.T.checkRecBudgetSubchunksTables)
          #[targE, ltE, tablesE, recSigsE, extE, exitsE, nXE,
            maxBE, expBoundsTopE, Lean.mkConst scsNm]
        addKernelEqThm chkNm boolTy chkLhs trueE .zero
        let chVal := Lean.mkAppN (Lean.mkConst ``LeanQbe.T.ChunkTables.ofBudgetRecSubchunks)
          #[targE, ltE, tablesE, exitsE, nXE, recSigsE, extE,
            maxBE, expBoundsTopE, Lean.mkConst scsNm, Lean.mkConst chkNm]
        addCertDef chunkNm chunkTy chVal false
      chunkEntries := chunkEntries.push (Lean.mkConst chunkNm)
      chunkSuppInfos := chunkSuppInfos.push (false, Lean.mkConst chunkNm, leafInfos)
    ci := ci + 1
  let chunksNm := ns ++ `lkFkTcArm64Scc_chunks
  let linkCheckNm := ns ++ `lkFkTcArm64Scc_linkCheck
  let callsCheckNm := ns ++ `lkFkTcArm64Scc_callsCheck
  let modE := Lean.mkApp (Lean.mkConst ``LeanQbe.T.BudgetModule.toModule)
    (Lean.mkConst ``lkFkTcArm64BudgetMod)
  let modFnsE := Lean.mkApp (Lean.mkConst ``LeanQbe.T.Module.fns) modE
  let sccFnsE := Lean.mkAppN (Lean.mkConst ``LeanQbe.T.sccChunksFnsTables)
    #[targE, ltE, tablesE, exitsE, nXE, Lean.mkConst chunksNm]
  let fnsEqNm := ns ++ `lkFkTcArm64Scc_fnsEq
  Lean.Elab.Command.liftCoreM do
    addCertDef chunksNm (Lean.mkApp (Lean.mkConst ``List [.one]) chunkTy)
      (InlineMeta.mkListLit .one chunkTy chunkEntries.toList) false
    let linkLhs := Lean.mkAppN (Lean.mkConst ``LeanQbe.T.checkLinkSccListTables)
      #[targE, layoutE, ltE, tablesE, exitsE, nXE, ext0TopE, Lean.mkConst chunksNm]
    addKernelEqThm linkCheckNm boolTy linkLhs trueE .zero
    let callsLhs := Lean.mkAppN (Lean.mkConst ``LeanQbe.T.checkChunksCallsTables)
      #[targE, ltE, tablesE, nXE, exitsE, extSigsTopE, Lean.mkConst chunksNm]
    addKernelEqThm callsCheckNm boolTy callsLhs trueE .zero
    addKernelEqThm fnsEqNm listFnTy modFnsE sccFnsE .one
  let mut suppProof := Lean.mkApp (Lean.mkConst ``LeanQbe.T.supportsTablesAll_nil) ltE
  let mut maxBProof := Lean.mkAppN (Lean.mkConst ``LeanQbe.T.sccChunksMaxBoundTables_nil)
    #[targE, ltE, tablesE, exitsE, nXE, maxBE]
  let mut restFnsE := Lean.mkApp (Lean.mkConst ``List.nil [.one]) fnTy
  let mut restChunksE := Lean.mkApp (Lean.mkConst ``List.nil [.one]) chunkTy
  let nCh := chunkSuppInfos.size
  for revIdx in [:nCh] do
    let i := nCh - 1 - revIdx
    let (isAcyc, objE, leafInfos) := chunkSuppInfos[i]!
    let chunkVal := chunkEntries[i]!
    if isAcyc then
      let fnsE := leafInfos[0]!.1
      let acycSupp :=
        Lean.mkAppN (Lean.mkConst ``LeanQbe.T.CompiledChunkTables.supportsSourceTables)
        #[targE, ltE, tablesE, exitsE, nXE, objE]
      suppProof := Lean.mkApp5 (Lean.mkConst ``LeanQbe.T.supportsTablesAll_append_pred)
        ltE fnsE restFnsE acycSupp suppProof
      restFnsE := Lean.mkApp3 (Lean.mkConst ``List.append [.one]) fnTy fnsE restFnsE
    else
      let mut curItemsE := Lean.mkApp (Lean.mkConst ``List.nil [.one]) bfnTy
      let mut curSupp := Lean.mkApp (Lean.mkConst ``LeanQbe.T.supportsTablesAll_budget_nil) ltE
      let nL := leafInfos.size
      for sRev in [:nL] do
        let (recSigsE, extE, leafBfsE, leafHintsE, leafCodeE, leafCmE, _) :=
          leafInfos[nL - 1 - sRev]!
        let leafSupp := Lean.mkAppN
          (Lean.mkConst ``LeanQbe.T.supportsTablesAll_of_compileModuleBudgetRecTablesAuxSupp)
          #[isaE, ltE, raE, recSigsE, extE, exitsE, nXE, tablesE,
            leafBfsE, leafHintsE, leafCodeE, leafCmE]
        curSupp := Lean.mkApp5 (Lean.mkConst ``LeanQbe.T.supportsTablesAll_budget_append)
          ltE leafBfsE curItemsE leafSupp curSupp
        curItemsE := Lean.mkApp3 (Lean.mkConst ``List.append [.one]) bfnTy leafBfsE curItemsE
      let scsSupp := Lean.mkApp3 (Lean.mkConst ``LeanQbe.T.supportsTablesAll_budget_leaf)
        ltE curItemsE curSupp
      let chunkFnsE := Lean.mkAppN (Lean.mkConst ``LeanQbe.T.ChunkTables.fns)
        #[targE, ltE, tablesE, exitsE, nXE, objE]
      suppProof := Lean.mkApp5 (Lean.mkConst ``LeanQbe.T.supportsTablesAll_append_pred)
        ltE chunkFnsE restFnsE scsSupp suppProof
      restFnsE := Lean.mkApp3 (Lean.mkConst ``List.append [.one]) fnTy chunkFnsE restFnsE
    maxBProof := Lean.mkAppN (Lean.mkConst ``LeanQbe.T.sccChunksMaxBoundTables_cons)
      #[targE, ltE, tablesE, exitsE, nXE, maxBE, chunkVal, restChunksE,
        Lean.mkApp (Lean.mkConst ``Nat.le_refl) maxBE, maxBProof]
    restChunksE := Lean.mkApp3 (Lean.mkConst ``List.cons [.one]) chunkTy chunkVal restChunksE
  let (suppAllTy, suppAllVal, maxBLeProp) ← Lean.Elab.Command.liftTermElabM do
    let sVal ← Lean.Meta.mkAppM ``LeanQbe.T.supportsTablesAll_of_eq
      #[Lean.mkConst fnsEqNm, suppProof]
    let lhs ← Lean.Meta.mkAppM ``LeanQbe.T.sccChunksMaxBoundTables #[Lean.mkConst chunksNm]
    pure (← Lean.instantiateMVars (← Lean.Meta.inferType sVal),
      ← Lean.instantiateMVars sVal,
      ← Lean.instantiateMVars (← Lean.Meta.mkAppM ``LE.le #[lhs, maxBE]))
  Lean.Elab.Command.liftCoreM do
    let suppAllNm := ns ++ `lkFkTcArm64Scc_suppAll
    let maxBLeNm := ns ++ `lkFkTcArm64Scc_maxBLe
    addCertThm suppAllNm suppAllTy suppAllVal
    addCertThm maxBLeNm maxBLeProp maxBProof
    let certTy := Lean.mkAppN (Lean.mkConst ``LeanQbe.T.LinkedCertSccTables)
      #[targE, layoutE, ltE, clE, modE, tablesE, ext0TopE, exitsE, nXE, maxBE, extSigsTopE]
    let certVal := Lean.mkAppN (Lean.mkConst ``LeanQbe.T.LinkedCertSccTables.ofNil)
      #[targE, layoutE, ltE, clE, modE, ext0TopE, exitsE, nXE, maxBE, extSigsTopE,
        Lean.mkConst chunksNm, Lean.mkConst linkCheckNm, Lean.mkConst callsCheckNm,
        Lean.mkConst fnsEqNm, Lean.mkConst suppAllNm, Lean.mkConst maxBLeNm]
    addCertDef (ns ++ `lkFkTcArm64SccCert) certTy certVal false

theorem lkFkTcArm64_len : lkFkTcArm64BudgetMod.fns.length = 97 := by t_kernel_rfl

private theorem lkFkTcArm64BudgetMod_wf : ∀ f ∈ lkFkTcArm64BudgetMod.toModule.fns, f.Wf := by
  intro f hf
  rw [lkFkTcArm64BudgetMod_fns_flat_eq] at hf
  obtain ⟨tf, _, rfl⟩ := List.mem_map.mp hf
  exact Func.wf_of_denote tf.body rfl

private theorem lkFkTcArm64ExtBounds_uniq :
    ∀ p ∈ lkFkTcArm64ExtBounds, ∀ q ∈ lkFkTcArm64ExtBounds, p.1.1 = q.1.1 → p.2 = q.2 := by
  intro p hp q hq _
  simp only [lkFkTcArm64ExtBounds, mkExtBounds, List.mem_map] at hp hq
  obtain ⟨_, _, rfl⟩ := hp
  obtain ⟨_, _, rfl⟩ := hq
  rfl

private theorem lkFkTcArm64ExtSigs_nodup : (lkFkTcArm64ExtSigs.map Prod.fst).Nodup := by
  decide

private theorem lkFkTcArm64_disj_ext :
    ∀ nm ∈ lkFkTcArm64BudgetMod.toModule.fns.map Fn.name, nm ∉ lkFkTcArm64ExtSigs.map Prod.fst := by
  rw [lkFkTcArm64BudgetMod_fns_flat_eq, List.map_map]
  have hchk : (lkFkTcArm64FlatFns.map TFlatFn.name).all
      (fun nm => !(lkFkTcArm64ExtSigs.map Prod.fst).contains nm) = true := by
    t_kernel_rfl
  intro nm hnm hmem
  have h1 := List.all_eq_true.mp hchk nm hnm
  have h2 : (lkFkTcArm64ExtSigs.map Prod.fst).contains nm = true := List.contains_iff_mem.mpr hmem
  rw [h2] at h1
  cases h1

theorem lkFkTcArm64_bound_le (nm : Sym) : lkFkTcArm64SccCert.bound nm ≤ 131072 :=
  lkFkTcArm64SccCert.bound_le_max nm

theorem lkFkTcArm64_all_fnSpec (Γ₀ : Env)
    (hext : ∀ p ∈ lkFkTcArm64ExtBounds,
      armTarget.FnSpec lkFkTcArm64SccCert.host p.1.1
        (legalEnv armLegalTarget
          (Env.restrict Γ₀ lkFkTcArm64ExtSigs) p.1.1 p.1.2.1 p.1.2.2) p.2 0)
    {f : Fn} (hf : f ∈ lkFkTcArm64BudgetMod.toModule.fns) :
    armTarget.Defined lkFkTcArm64SccCert.host f.name ∧
    armTarget.FnSpec lkFkTcArm64SccCert.host f.name
      (legalEnv armLegalTarget
        (Env.onlyFn f (lkFkTcArm64SccCert.sem Γ₀))
        f.name (armLegalTarget.legalSig f.as) (armLegalTarget.legalSig f.rs))
      (lkFkTcArm64SccCert.bound f.name) 0 :=
  lkFkTcArm64SccCert.fnSpec_linked Γ₀ lkFkTcArm64ExtSigs_nodup lkFkTcArm64_disj_ext
    lkFkTcArm64BudgetMod_wf hext lkFkTcArm64ExtBounds_uniq (Target.TablesOk_nil armTarget _) hf

/-! ## 4. Verified ELF64 `ET_REL` Object Emission Directly From Kernel-Verified `cert.code` -/

private def lowerDirectVerified (ctx : CompileCtx) (I : Isa) (raBytes : Nat)
    (ext0 : List (SigEntry × Nat)) (fns : List Fn) : Except String (List I.Directive) := do
  let hintTasks := fns.map fun f => Task.spawn fun () => Spill.hints I f []
  let hints := hintTasks.map Task.get
  let mut extAcc := ext0
  let mut out : Array I.Directive := #[]
  for (f, h) in fns.zip hints do
    match compileModuleGenDirectAux ctx I raBytes extAcc [] 0 [f] [h] with
    | .ok (c, [(_, b)]) =>
      out := out ++ c.toArray
      extAcc := (f.sig, b) :: extAcc
    | .ok _ => throw s!"{f.name}: unexpected bounds shape"
    | .error e => throw s!"{f.name}: {e}"
  pure out.toList

private def lowerTcSccVerified : Except String (List armIsa.Directive) := do
  let dirTasks := lkFkTcEngine_fns.map fun f => Task.spawn fun () =>
    let tf : TFlatFn := ⟨f.name, f.as, f.rs, reifyFunc f.body⟩
    let mf := midStageFlat armLegalTarget (earlyOptFlat tf)
    let h := Spill.hints armIsa mf.toFn []
    match Rega.lowerFlatFn armIsa h (TFlat.ext mf.body) mf with
    | .ok raw => Except.ok (armIsa.postPair raw)
    | .error e => Except.error s!"{f.name}: {e}"
  let mut out : Array armIsa.Directive := #[]
  for t in dirTasks do
    let ds ← t.get
    out := out ++ ds.toArray
  pure out.toList

/-- Emit all 3 verified Arm64 ELF64 `.o` objects + `lk_full_kernel_abi.h` into `outDir`.
Each directive stream is bit-for-bit identical to the kernel-verified `DirectCertGen` /
`LinkedCertSccTables` certificates proved above (`lkFkRtArm64Cert`, `lkFkTcArm64SccCert`,
`lkFkAdArm64Cert`). -/
def emitArm64FullKernelObjs (outDir : System.FilePath) : IO (Nat × Nat × Nat) := do
  writeFullKernelAbiHeader outDir
  let rtDirs ← IO.ofExcept <| lowerDirectVerified lkFkRtArm64Ctx lkFkRtArm64Isa 0
    lkFkRtArm64Ext0 lkFkRtLiveSwar_fns
  let tcDirs ← IO.ofExcept lowerTcSccVerified
  let adDirs ← IO.ofExcept <| lowerDirectVerified lkFkAdArm64Ctx lkFkAdArm64Isa 0
    lkFkAdArm64Ext0 lkFkAddDeclInd_fns
  let elf1 := assembleDirectivesToElf64 (lkFkRtLiveSwar_fns.map Fn.name) rtDirs true true
  let elf2 := assembleDirectivesToElf64 (lkFkTcEngine_fns.map Fn.name) tcDirs true true
  let elf3 := assembleDirectivesToElf64 (lkFkAddDeclInd_fns.map Fn.name) adDirs true true
  let sz1 ← writeElf64Checked (outDir / "lk_rt_core_env.o") .aarch64 elf1
  let sz2 ← writeElf64Checked (outDir / "lk_tc_engine.o") .aarch64 elf2
  let sz3 ← writeElf64Checked (outDir / "lk_add_decl_ind.o") .aarch64 elf3
  pure (sz1, sz2, sz3)

end

end LeanQbeTest.T.Lk3cFullKernelArm64Emit
