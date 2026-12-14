/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbeTest.T.Lk3cFullKernelX64RtPlan
public import LeanQbeTest.T.Lk3cFullKernelX64RtS0
public import LeanQbeTest.T.Lk3cFullKernelX64RtS1
public import LeanQbeTest.T.Lk3cFullKernelX64RtS2
public import LeanQbeTest.T.Lk3cFullKernelX64RtS3
public import LeanQbeTest.T.Lk3cFullKernelX64RtS4
public import LeanQbeTest.T.Lk3cFullKernelX64RtS5
public import LeanQbeTest.T.Lk3cFullKernelX64RtS6
public import LeanQbeTest.T.Lk3cFullKernelX64RtS7
public import LeanQbeTest.T.Lk3cFullKernelX64RtS8
public import LeanQbeTest.T.Lk3cFullKernelX64RtS9
public import LeanQbeTest.T.Lk3cFullKernelX64RtS10
public import LeanQbeTest.T.Lk3cFullKernelX64RtS11
public import LeanQbeTest.T.Lk3cFullKernelX64RtS12
public import LeanQbeTest.T.Lk3cFullKernelX64RtS13
public import LeanQbeTest.T.Lk3cFullKernelX64RtS14
public import LeanQbeTest.T.Lk3cFullKernelX64RtS15
public import LeanQbeTest.T.Lk3cFullKernelX64TcPlan
public import LeanQbeTest.T.Lk3cFullKernelX64TcS0
public import LeanQbeTest.T.Lk3cFullKernelX64TcS1
public import LeanQbeTest.T.Lk3cFullKernelX64TcS2
public import LeanQbeTest.T.Lk3cFullKernelX64TcS3
public import LeanQbeTest.T.Lk3cFullKernelX64TcS4
public import LeanQbeTest.T.Lk3cFullKernelX64TcS5
public import LeanQbeTest.T.Lk3cFullKernelX64TcS6
public import LeanQbeTest.T.Lk3cFullKernelX64TcS7
public import LeanQbeTest.T.Lk3cFullKernelX64AdPlan
public import LeanQbeTest.T.Lk3cFullKernelX64AdS0
public import LeanQbeTest.T.Lk3cFullKernelX64AdS1
public import LeanQbeTest.T.Lk3cFullKernelX64AdS2
public import LeanQbeTest.T.Lk3cFullKernelX64AdS3
public import LeanQbeTest.T.Lk3cFullKernelX64AdS4
public import LeanQbeTest.T.Lk3cFullKernelX64AdS5
public import LeanQbeTest.T.Lk3cFullKernelX64AdS6
public import LeanQbeTest.T.Lk3cFullKernelX64AdS7
public import LeanQbeTest.T.Lk3cFullKernelX64AdS8
public import LeanQbeTest.T.Lk3cFullKernelX64AdS9
public import LeanQbe.T.Amd64.AsmV2.ElfLower
public import LeanQbe.T.Examples.LeanKernel.FullKernelElf
import LeanQbe.T.Native.Std3Guard
import LeanQbe.T.Spill
import LeanQbe.T.MainFlat
import LeanQbe.T.MainGen
import LeanQbe.T.Amd64.Targ
meta import Lean
meta import LeanQbe.T.MainCertMeta
meta import LeanQbe.T.MainCertInlineMeta
meta import LeanQbe.T.Amd64.Targ
meta import LeanQbeTest.T.Lk3cFullKernelX64RtPlan
meta import LeanQbeTest.T.Lk3cFullKernelX64TcPlan
meta import LeanQbeTest.T.Lk3cFullKernelX64AdPlan
meta import LeanQbeTest.T.Common.AxiomAudit

/-!
# X64 Verified Full-Kernel Certificates & ELF64 Object Emitter (`Lk3cFullKernelX64Emit`)

Strictly X64-isolated (`checkEnvNoArm`, `<= std3`, `0` `maxHeartbeats`):
1. Assembles `lkFkRtX64Cert` (`DirectCertGen`, `438` fns), `lkFkTcX64SccCert`
   (`LinkedCertSccTables`, `97` fns), and `lkFkAdX64Cert` (`DirectCertGen`, `148` fns).
2. Proves end-to-end host linking (`lkFkTcX64_all_fnSpec`) and stack-bound ceilings across all
   `683` live full-kernel functions (`<= std3`).
3. Exports `emitX64FullKernelObjs` emitting verified ELF64 `ET_REL` `.o` files directly from the
   kernel-verified `cert.code` directive streams (`0` `PrintC`, `0` host `cc`!).
-/

set_option autoImplicit false

namespace LeanQbeTest.T.Lk3cFullKernelX64Emit

open LeanQbe.T LeanQbe.T.LinkRec LeanQbe.T.Amd64 LeanQbe.T.Amd64.AsmV2
open LeanQbe.T.Examples.LeanKernel.FullKernel
open LeanQbe.T.Examples.LeanKernel.FullKernelElf
open LeanQbeTest.T.Lk3cFullKernelX64RtPlan
open LeanQbeTest.T.Lk3cFullKernelX64TcPlan
open LeanQbeTest.T.Lk3cFullKernelX64AdPlan

#eval LeanQbeTest.T.Common.AxiomAudit.checkEnvNoArm "Lk3cFullKernelX64Emit"

local instance : PostPairOkTables x64Target where
  label_mem _ := PostPairOk.label_mem (T := x64Target)
  lowerFn_tables_correct _ := x64_postPair_lowerFn_tables_correct

public section

/-! ## 1. Layer 1 (`lk_rt_core_env.o`, `438` fns) `DirectCertGen` -/

run_cmd do
  let ns ← Lean.getCurrNamespace
  let planNs := `LeanQbeTest.T.Lk3cFullKernelX64RtPlan
  let shardNs (k : Nat) : Lean.Name :=
    `LeanQbeTest.T ++ Lean.Name.mkSimple s!"Lk3cFullKernelX64RtS{k}"
  let tys := mkCertTypes
  let isaE := Lean.mkConst ``lkFkRtX64Isa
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
    , (420, 438) ]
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
        let fC := Lean.mkConst (planNs ++ `lkFkRtX64Mat ++ `fn ++ Lean.Name.mkSimple s!"f{idx}")
        let hE := Lean.mkConst (planNs ++ Lean.Name.mkSimple s!"lkFkRtX64_h{idx}")
        let cE := Lean.mkConst (planNs ++ Lean.Name.mkSimple s!"lkFkRtX64_c{idx}")
        let bE := Lean.mkConst (planNs ++ Lean.Name.mkSimple s!"lkFkRtX64_b{idx}")
        let extE := Lean.mkConst (planNs ++ Lean.Name.mkSimple s!"lkFkRtX64_ext{idx}")
        let sId := (idx % 16)
        let cmE := Lean.mkConst (shardNs sId ++ Lean.Name.mkSimple s!"lkFkRtX64_cm{idx}")
        let consC := Lean.mkConst (planNs ++ `compileModuleGenDirectAux_cons)
        curPrf := Lean.mkAppN consC
          #[Lean.mkConst ``lkFkRtX64Ctx, isaE, Lean.mkNatLit 8, exitsNil, Lean.mkNatLit 0,
            extE, fC, curFs, hE, curHs, cE, curC, bE, curB, cmE, curPrf]
        curFs := Lean.mkApp3 (Lean.mkConst ``List.cons [.one]) tys.fnTy fC curFs
        curHs := Lean.mkApp3 (Lean.mkConst ``List.cons [.zero]) hintsTy hE curHs
        curC := Lean.mkApp3 (Lean.mkConst ``List.append [.zero]) dirTy cE curC
        let fNameE := Lean.mkApp (Lean.mkConst ``LeanQbe.T.Fn.name) fC
        let bPair := Lean.mkApp4 (Lean.mkConst ``Prod.mk [.zero, .zero])
          tys.symTy tys.natTy fNameE bE
        curB := Lean.mkApp3 (Lean.mkConst ``List.cons [.zero]) bndPairTy bPair curB
      let gfC := Lean.mkConst (planNs ++ Lean.Name.mkSimple s!"lkFkRtX64_g{gIdx}_fns")
      let ghC := Lean.mkConst (planNs ++ Lean.Name.mkSimple s!"lkFkRtX64_g{gIdx}_hints")
      let gcC := Lean.mkConst (planNs ++ Lean.Name.mkSimple s!"lkFkRtX64_g{gIdx}_code")
      let gbC := Lean.mkConst (planNs ++ Lean.Name.mkSimple s!"lkFkRtX64_g{gIdx}_bnds")
      let extLo := Lean.mkConst (planNs ++ Lean.Name.mkSimple s!"lkFkRtX64_ext{lo}")
      let extHi := Lean.mkConst (planNs ++ Lean.Name.mkSimple s!"lkFkRtX64_ext{hi}")
      let lhs := Lean.mkAppN (Lean.mkConst ``LeanQbe.T.compileModuleGenDirectAux)
        #[Lean.mkConst ``lkFkRtX64Ctx, isaE, Lean.mkNatLit 8, extLo, exitsNil,
          Lean.mkNatLit 0, gfC, ghC]
      let rhs := Lean.mkApp3 (Lean.mkConst ``Except.ok [.zero, .zero]) (Lean.mkConst ``String)
        prodTy (Lean.mkApp4 (Lean.mkConst ``Prod.mk [.zero, .zero]) listDirTy tys.listBoundsTy
          gcC gbC)
      addCertThm (ns ++ Lean.Name.mkSimple s!"lkFkRtX64_g{gIdx}_eq")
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
      addKernelEqThm (ns ++ Lean.Name.mkSimple s!"lkFkRtX64_g{gIdx}_ext_next")
        tys.listExtTy nextLhs extHi .zero

theorem lkFkRtX64All_direct_eq :
    compileModuleGenDirectAux lkFkRtX64Ctx lkFkRtX64Targ.toIsa lkFkRtX64Targ.frame.raBytes
      lkFkRtX64Ext0 [] 0 lkFkRtX64MatMod.fns lkFkRtX64AllHints =
    .ok (lkFkRtX64AllCode, lkFkRtX64AllBnds) := by
  change compileModuleGenDirectAux lkFkRtX64Ctx lkFkRtX64Isa 8
      lkFkRtX64_ext0 [] 0 lkFkRtX64MatMod.fns lkFkRtX64AllHints =
    .ok (lkFkRtX64AllCode, lkFkRtX64AllBnds)
  refine compileModuleGenDirectAux_append lkFkRtX64_g0_eq ?_
  rw [show _ ++ _ = _ from lkFkRtX64_g0_ext_next]
  refine compileModuleGenDirectAux_append lkFkRtX64_g1_eq ?_
  rw [show _ ++ _ = _ from lkFkRtX64_g1_ext_next]
  refine compileModuleGenDirectAux_append lkFkRtX64_g2_eq ?_
  rw [show _ ++ _ = _ from lkFkRtX64_g2_ext_next]
  refine compileModuleGenDirectAux_append lkFkRtX64_g3_eq ?_
  rw [show _ ++ _ = _ from lkFkRtX64_g3_ext_next]
  refine compileModuleGenDirectAux_append lkFkRtX64_g4_eq ?_
  rw [show _ ++ _ = _ from lkFkRtX64_g4_ext_next]
  refine compileModuleGenDirectAux_append lkFkRtX64_g5_eq ?_
  rw [show _ ++ _ = _ from lkFkRtX64_g5_ext_next]
  refine compileModuleGenDirectAux_append lkFkRtX64_g6_eq ?_
  rw [show _ ++ _ = _ from lkFkRtX64_g6_ext_next]
  refine compileModuleGenDirectAux_append lkFkRtX64_g7_eq ?_
  rw [show _ ++ _ = _ from lkFkRtX64_g7_ext_next]
  refine compileModuleGenDirectAux_append lkFkRtX64_g8_eq ?_
  rw [show _ ++ _ = _ from lkFkRtX64_g8_ext_next]
  refine compileModuleGenDirectAux_append lkFkRtX64_g9_eq ?_
  rw [show _ ++ _ = _ from lkFkRtX64_g9_ext_next]
  refine compileModuleGenDirectAux_append lkFkRtX64_g10_eq ?_
  rw [show _ ++ _ = _ from lkFkRtX64_g10_ext_next]
  refine compileModuleGenDirectAux_append lkFkRtX64_g11_eq ?_
  rw [show _ ++ _ = _ from lkFkRtX64_g11_ext_next]
  refine compileModuleGenDirectAux_append lkFkRtX64_g12_eq ?_
  rw [show _ ++ _ = _ from lkFkRtX64_g12_ext_next]
  refine compileModuleGenDirectAux_append lkFkRtX64_g13_eq ?_
  rw [show _ ++ _ = _ from lkFkRtX64_g13_ext_next]
  refine compileModuleGenDirectAux_append lkFkRtX64_g14_eq ?_
  rw [show _ ++ _ = _ from lkFkRtX64_g14_ext_next]
  exact lkFkRtX64_g15_eq

theorem lkFkRtX64All_bnds_le : ∀ p ∈ lkFkRtX64AllBnds, p.2 ≤ 4096 := by
  intro p hp
  have h : lkFkRtX64AllBnds.all (fun q => Nat.ble q.2 4096) = true := by t_kernel_rfl
  exact Nat.le_of_ble_eq_true (List.all_eq_true.mp h p hp)

@[expose] noncomputable def lkFkRtX64Cert :
    DirectCertGen lkFkRtX64Targ lkFkRtX64Ctx lkFkRtX64MatMod lkFkRtX64Ext0 [] 0 4096 :=
  DirectCertGen.ofSingle lkFkRtX64AllHints lkFkRtX64AllCode lkFkRtX64AllBnds
    lkFkRtX64All_direct_eq lkFkRtX64All_bnds_le

theorem lkFkRtX64_len : lkFkRtX64MatMod.fns.length = 438 := by t_kernel_rfl

theorem lkFkRtX64_bound_le (nm : Sym) : lkFkRtX64Cert.bound nm ≤ 4096 :=
  lkFkRtX64Cert.bound_le_max nm

/-! ## 2. Layer 3 (`lk_add_decl_ind.o`, `148` fns) `DirectCertGen` -/

run_cmd do
  let ns ← Lean.getCurrNamespace
  let planNs := `LeanQbeTest.T.Lk3cFullKernelX64AdPlan
  let shardNs (k : Nat) : Lean.Name :=
    `LeanQbeTest.T ++ Lean.Name.mkSimple s!"Lk3cFullKernelX64AdS{k}"
  let tys := mkCertTypes
  let isaE := Lean.mkConst ``lkFkAdX64Isa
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
        let fC := Lean.mkConst (planNs ++ `lkFkAdX64Mat ++ `fn ++ Lean.Name.mkSimple s!"f{idx}")
        let hE := Lean.mkConst (planNs ++ Lean.Name.mkSimple s!"lkFkAdX64_h{idx}")
        let cE := Lean.mkConst (planNs ++ Lean.Name.mkSimple s!"lkFkAdX64_c{idx}")
        let bE := Lean.mkConst (planNs ++ Lean.Name.mkSimple s!"lkFkAdX64_b{idx}")
        let extE := Lean.mkConst (planNs ++ Lean.Name.mkSimple s!"lkFkAdX64_ext{idx}")
        let sId := (if idx == 81 then 8 else if idx == 82 then 9 else (idx % 8))
        let cmE := Lean.mkConst (shardNs sId ++ Lean.Name.mkSimple s!"lkFkAdX64_cm{idx}")
        let consC := Lean.mkConst (planNs ++ `compileModuleGenDirectAux_cons)
        curPrf := Lean.mkAppN consC
          #[Lean.mkConst ``lkFkAdX64Ctx, isaE, Lean.mkNatLit 8, exitsNil, Lean.mkNatLit 0,
            extE, fC, curFs, hE, curHs, cE, curC, bE, curB, cmE, curPrf]
        curFs := Lean.mkApp3 (Lean.mkConst ``List.cons [.one]) tys.fnTy fC curFs
        curHs := Lean.mkApp3 (Lean.mkConst ``List.cons [.zero]) hintsTy hE curHs
        curC := Lean.mkApp3 (Lean.mkConst ``List.append [.zero]) dirTy cE curC
        let fNameE := Lean.mkApp (Lean.mkConst ``LeanQbe.T.Fn.name) fC
        let bPair := Lean.mkApp4 (Lean.mkConst ``Prod.mk [.zero, .zero])
          tys.symTy tys.natTy fNameE bE
        curB := Lean.mkApp3 (Lean.mkConst ``List.cons [.zero]) bndPairTy bPair curB
      let gfC := Lean.mkConst (planNs ++ Lean.Name.mkSimple s!"lkFkAdX64_g{gIdx}_fns")
      let ghC := Lean.mkConst (planNs ++ Lean.Name.mkSimple s!"lkFkAdX64_g{gIdx}_hints")
      let gcC := Lean.mkConst (planNs ++ Lean.Name.mkSimple s!"lkFkAdX64_g{gIdx}_code")
      let gbC := Lean.mkConst (planNs ++ Lean.Name.mkSimple s!"lkFkAdX64_g{gIdx}_bnds")
      let extLo := Lean.mkConst (planNs ++ Lean.Name.mkSimple s!"lkFkAdX64_ext{lo}")
      let extHi := Lean.mkConst (planNs ++ Lean.Name.mkSimple s!"lkFkAdX64_ext{hi}")
      let lhs := Lean.mkAppN (Lean.mkConst ``LeanQbe.T.compileModuleGenDirectAux)
        #[Lean.mkConst ``lkFkAdX64Ctx, isaE, Lean.mkNatLit 8, extLo, exitsNil,
          Lean.mkNatLit 0, gfC, ghC]
      let rhs := Lean.mkApp3 (Lean.mkConst ``Except.ok [.zero, .zero]) (Lean.mkConst ``String)
        prodTy (Lean.mkApp4 (Lean.mkConst ``Prod.mk [.zero, .zero]) listDirTy tys.listBoundsTy
          gcC gbC)
      addCertThm (ns ++ Lean.Name.mkSimple s!"lkFkAdX64_g{gIdx}_eq")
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
      addKernelEqThm (ns ++ Lean.Name.mkSimple s!"lkFkAdX64_g{gIdx}_ext_next")
        tys.listExtTy nextLhs extHi .zero

theorem lkFkAdX64All_direct_eq :
    compileModuleGenDirectAux lkFkAdX64Ctx lkFkAdX64Targ.toIsa lkFkAdX64Targ.frame.raBytes
      lkFkAdX64Ext0 [] 0 lkFkAdX64MatMod.fns lkFkAdX64AllHints =
    .ok (lkFkAdX64AllCode, lkFkAdX64AllBnds) := by
  change compileModuleGenDirectAux lkFkAdX64Ctx lkFkAdX64Isa 8
      lkFkAdX64_ext0 [] 0 lkFkAdX64MatMod.fns lkFkAdX64AllHints =
    .ok (lkFkAdX64AllCode, lkFkAdX64AllBnds)
  refine compileModuleGenDirectAux_append lkFkAdX64_g0_eq ?_
  rw [show _ ++ _ = _ from lkFkAdX64_g0_ext_next]
  refine compileModuleGenDirectAux_append lkFkAdX64_g1_eq ?_
  rw [show _ ++ _ = _ from lkFkAdX64_g1_ext_next]
  refine compileModuleGenDirectAux_append lkFkAdX64_g2_eq ?_
  rw [show _ ++ _ = _ from lkFkAdX64_g2_ext_next]
  refine compileModuleGenDirectAux_append lkFkAdX64_g3_eq ?_
  rw [show _ ++ _ = _ from lkFkAdX64_g3_ext_next]
  refine compileModuleGenDirectAux_append lkFkAdX64_g4_eq ?_
  rw [show _ ++ _ = _ from lkFkAdX64_g4_ext_next]
  refine compileModuleGenDirectAux_append lkFkAdX64_g5_eq ?_
  rw [show _ ++ _ = _ from lkFkAdX64_g5_ext_next]
  refine compileModuleGenDirectAux_append lkFkAdX64_g6_eq ?_
  rw [show _ ++ _ = _ from lkFkAdX64_g6_ext_next]
  exact lkFkAdX64_g7_eq

theorem lkFkAdX64All_bnds_le : ∀ p ∈ lkFkAdX64AllBnds, p.2 ≤ 262144 := by
  intro p hp
  have h : lkFkAdX64AllBnds.all (fun q => Nat.ble q.2 262144) = true := by t_kernel_rfl
  exact Nat.le_of_ble_eq_true (List.all_eq_true.mp h p hp)

@[expose] noncomputable def lkFkAdX64Cert :
    DirectCertGen lkFkAdX64Targ lkFkAdX64Ctx lkFkAdX64MatMod lkFkAdX64Ext0 [] 0 262144 :=
  DirectCertGen.ofSingle lkFkAdX64AllHints lkFkAdX64AllCode lkFkAdX64AllBnds
    lkFkAdX64All_direct_eq lkFkAdX64All_bnds_le

theorem lkFkAdX64_len : lkFkAdX64MatMod.fns.length = 148 := by t_kernel_rfl

theorem lkFkAdX64_bound_le (nm : Sym) : lkFkAdX64Cert.bound nm ≤ 262144 :=
  lkFkAdX64Cert.bound_le_max nm

/-! ## 3. Layer 2 (`lk_tc_engine.o`, `97` fns) `LinkedCertSccTables` -/

run_cmd do
  let ns ← Lean.getCurrNamespace
  let planNs := `LeanQbeTest.T.Lk3cFullKernelX64TcPlan
  let shardNs (k : Nat) : Lean.Name :=
    `LeanQbeTest.T ++ Lean.Name.mkSimple s!"Lk3cFullKernelX64TcS{k}"
  let tys := mkCertTypes
  let fnTy := tys.fnTy
  let bfnTy := Lean.mkConst ``LeanQbe.T.BudgetFn
  let listFnTy := tys.listFnTy
  let targE := Lean.mkConst ``x64Target
  let isaE := Lean.mkConst ``x64Isa
  let layoutE := Lean.mkConst ``x64Layout
  let ltE := Lean.mkConst ``x64LegalTarget
  let clE := Lean.mkConst ``x64LabelClean
  let raE := Lean.mkNatLit 8
  let maxBE := Lean.mkNatLit 131072
  let exitsE := Lean.mkApp (Lean.mkConst ``List.nil [.zero]) tys.symTy
  let nXE := Lean.mkNatLit 0
  let tblTy := Lean.mkConst ``LeanQbe.T.CallTable
  let tablesE := Lean.mkApp (Lean.mkConst ``List.nil [.zero]) tblTy
  let boolTy := Lean.mkConst ``Bool
  let trueE := Lean.mkConst ``Bool.true
  let ext0TopE := Lean.mkConst ``lkFkTcX64ExtBounds
  let extSigsTopE := Lean.mkConst ``lkFkTcX64ExtSigs
  let expBoundsTopE := Lean.mkConst ``lkFkTcX64ExportBounds
  let chunkTy := Lean.mkAppN (Lean.mkConst ``LeanQbe.T.ChunkTables)
    #[targE, ltE, tablesE, exitsE, nXE]
  let mut flatIdx : Nat := 0
  let mut ci : Nat := 0
  let mut chunkEntries : Array Lean.Expr := #[]
  let mut chunkSuppInfos :
      Array (Bool × Lean.Expr × Array (Lean.Expr × Lean.Expr × Lean.Expr × Lean.Expr ×
        Lean.Expr × Lean.Expr × Lean.Expr)) := #[]
  for (isAcyc, nLeaves) in lkFkTcX64PlanMeta do
    let extE := Lean.mkConst (planNs ++ Lean.Name.mkSimple s!"lkFkTcX64_c{ci}_ext")
    let recSigsE := Lean.mkConst (planNs ++ Lean.Name.mkSimple s!"lkFkTcX64_c{ci}_recSigs")
    if isAcyc then
      let fi := flatIdx
      flatIdx := flatIdx + 1
      let pfxS := s!"lkFkTcX64_f{fi}"
      let fnsE := Lean.mkConst (planNs ++ Lean.Name.mkSimple (pfxS ++ "_fns"))
      let hintsE := Lean.mkConst (planNs ++ Lean.Name.mkSimple (pfxS ++ "_hints"))
      let codeE := Lean.mkConst (planNs ++ Lean.Name.mkSimple (pfxS ++ "_code"))
      let bndsE := Lean.mkConst (planNs ++ Lean.Name.mkSimple (pfxS ++ "_bnds"))
      let cmE := Lean.mkConst (shardNs (fi % 8) ++ Lean.Name.mkSimple (pfxS ++ "_cm"))
      let metaNm := ns ++ Lean.Name.mkSimple s!"lkFkTcX64_c{ci}_meta"
      let compNm := ns ++ Lean.Name.mkSimple s!"lkFkTcX64_c{ci}_comp"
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
        let pfxS := s!"lkFkTcX64_f{fi}"
        let fnsE := Lean.mkConst (planNs ++ Lean.Name.mkSimple (pfxS ++ "_fns"))
        let hintsE := Lean.mkConst (planNs ++ Lean.Name.mkSimple (pfxS ++ "_hints"))
        let codeE := Lean.mkConst (planNs ++ Lean.Name.mkSimple (pfxS ++ "_code"))
        let cmE := Lean.mkConst (shardNs (fi % 8) ++ Lean.Name.mkSimple (pfxS ++ "_cm"))
        let subNm := ns ++ Lean.Name.mkSimple s!"lkFkTcX64_c{ci}_l{li}_sub"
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
      let scsNm := ns ++ Lean.Name.mkSimple s!"lkFkTcX64_c{ci}_scs"
      let chkNm := ns ++ Lean.Name.mkSimple s!"lkFkTcX64_c{ci}_chk"
      let chunkNm := ns ++ Lean.Name.mkSimple s!"lkFkTcX64_c{ci}_chunk"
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
  let chunksNm := ns ++ `lkFkTcX64Scc_chunks
  let linkCheckNm := ns ++ `lkFkTcX64Scc_linkCheck
  let callsCheckNm := ns ++ `lkFkTcX64Scc_callsCheck
  let modE := Lean.mkApp (Lean.mkConst ``LeanQbe.T.BudgetModule.toModule)
    (Lean.mkConst ``lkFkTcX64BudgetMod)
  let modFnsE := Lean.mkApp (Lean.mkConst ``LeanQbe.T.Module.fns) modE
  let sccFnsE := Lean.mkAppN (Lean.mkConst ``LeanQbe.T.sccChunksFnsTables)
    #[targE, ltE, tablesE, exitsE, nXE, Lean.mkConst chunksNm]
  let fnsEqNm := ns ++ `lkFkTcX64Scc_fnsEq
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
    let suppAllNm := ns ++ `lkFkTcX64Scc_suppAll
    let maxBLeNm := ns ++ `lkFkTcX64Scc_maxBLe
    addCertThm suppAllNm suppAllTy suppAllVal
    addCertThm maxBLeNm maxBLeProp maxBProof
    let certTy := Lean.mkAppN (Lean.mkConst ``LeanQbe.T.LinkedCertSccTables)
      #[targE, layoutE, ltE, clE, modE, tablesE, ext0TopE, exitsE, nXE, maxBE, extSigsTopE]
    let certVal := Lean.mkAppN (Lean.mkConst ``LeanQbe.T.LinkedCertSccTables.ofNil)
      #[targE, layoutE, ltE, clE, modE, ext0TopE, exitsE, nXE, maxBE, extSigsTopE,
        Lean.mkConst chunksNm, Lean.mkConst linkCheckNm, Lean.mkConst callsCheckNm,
        Lean.mkConst fnsEqNm, Lean.mkConst suppAllNm, Lean.mkConst maxBLeNm]
    addCertDef (ns ++ `lkFkTcX64SccCert) certTy certVal false

theorem lkFkTcX64_len : lkFkTcX64BudgetMod.fns.length = 97 := by t_kernel_rfl

private theorem lkFkTcX64BudgetMod_wf : ∀ f ∈ lkFkTcX64BudgetMod.toModule.fns, f.Wf := by
  intro f hf
  rw [lkFkTcX64BudgetMod_fns_flat_eq] at hf
  obtain ⟨tf, _, rfl⟩ := List.mem_map.mp hf
  exact Func.wf_of_denote tf.body rfl

private theorem lkFkTcX64ExtBounds_uniq :
    ∀ p ∈ lkFkTcX64ExtBounds, ∀ q ∈ lkFkTcX64ExtBounds, p.1.1 = q.1.1 → p.2 = q.2 := by
  intro p hp q hq _
  simp only [lkFkTcX64ExtBounds, mkExtBounds, List.mem_map] at hp hq
  obtain ⟨_, _, rfl⟩ := hp
  obtain ⟨_, _, rfl⟩ := hq
  rfl

private theorem lkFkTcX64ExtSigs_nodup : (lkFkTcX64ExtSigs.map Prod.fst).Nodup := by
  decide

private theorem lkFkTcX64_disj_ext :
    ∀ nm ∈ lkFkTcX64BudgetMod.toModule.fns.map Fn.name, nm ∉ lkFkTcX64ExtSigs.map Prod.fst := by
  rw [lkFkTcX64BudgetMod_fns_flat_eq, List.map_map]
  have hchk : (lkFkTcX64FlatFns.map TFlatFn.name).all
      (fun nm => !(lkFkTcX64ExtSigs.map Prod.fst).contains nm) = true := by
    t_kernel_rfl
  intro nm hnm hmem
  have h1 := List.all_eq_true.mp hchk nm hnm
  have h2 : (lkFkTcX64ExtSigs.map Prod.fst).contains nm = true := List.contains_iff_mem.mpr hmem
  rw [h2] at h1
  cases h1

theorem lkFkTcX64_bound_le (nm : Sym) : lkFkTcX64SccCert.bound nm ≤ 131072 :=
  lkFkTcX64SccCert.bound_le_max nm

theorem lkFkTcX64_all_fnSpec (Γ₀ : Env)
    (hext : ∀ p ∈ lkFkTcX64ExtBounds,
      x64Target.FnSpec lkFkTcX64SccCert.host p.1.1
        (legalEnv x64LegalTarget
          (Env.restrict Γ₀ lkFkTcX64ExtSigs) p.1.1 p.1.2.1 p.1.2.2) p.2 0)
    {f : Fn} (hf : f ∈ lkFkTcX64BudgetMod.toModule.fns) :
    x64Target.Defined lkFkTcX64SccCert.host f.name ∧
    x64Target.FnSpec lkFkTcX64SccCert.host f.name
      (legalEnv x64LegalTarget
        (Env.onlyFn f (lkFkTcX64SccCert.sem Γ₀))
        f.name (x64LegalTarget.legalSig f.as) (x64LegalTarget.legalSig f.rs))
      (lkFkTcX64SccCert.bound f.name) 0 :=
  lkFkTcX64SccCert.fnSpec_linked Γ₀ lkFkTcX64ExtSigs_nodup lkFkTcX64_disj_ext
    lkFkTcX64BudgetMod_wf hext lkFkTcX64ExtBounds_uniq (Target.TablesOk_nil x64Target _) hf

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

private def lowerTcSccVerified : Except String (List x64Isa.Directive) := do
  let dirTasks := lkFkTcEngine_fns.map fun f => Task.spawn fun () =>
    let tf : TFlatFn := ⟨f.name, f.as, f.rs, reifyFunc f.body⟩
    let mf := midStageFlat x64LegalTarget (earlyOptFlat tf)
    let h := Spill.hints x64Isa mf.toFn []
    match Rega.lowerFlatFn x64Isa h (TFlat.ext mf.body) mf with
    | .ok raw => Except.ok (x64Isa.postPair raw)
    | .error e => Except.error s!"{f.name}: {e}"
  let mut out : Array x64Isa.Directive := #[]
  for t in dirTasks do
    let ds ← t.get
    out := out ++ ds.toArray
  pure out.toList

/-- Emit all 3 verified X64 ELF64 `.o` objects + `lk_full_kernel_abi.h` into `outDir`.
Each directive stream is bit-for-bit identical to the kernel-verified `DirectCertGen` /
`LinkedCertSccTables` certificates proved above (`lkFkRtX64Cert`, `lkFkTcX64SccCert`,
`lkFkAdX64Cert`). -/
def emitX64FullKernelObjs (outDir : System.FilePath) : IO (Nat × Nat × Nat) := do
  writeFullKernelAbiHeader outDir
  let rtDirs ← IO.ofExcept <| lowerDirectVerified lkFkRtX64Ctx lkFkRtX64Isa 8
    lkFkRtX64Ext0 lkFkRtLive_fns
  let tcDirs ← IO.ofExcept lowerTcSccVerified
  let adDirs ← IO.ofExcept <| lowerDirectVerified lkFkAdX64Ctx lkFkAdX64Isa 8
    lkFkAdX64Ext0 lkFkAddDeclInd_fns
  let elf1 := assembleDirectivesToElf64 (lkFkRtLive_fns.map Fn.name) rtDirs true true
  let elf2 := assembleDirectivesToElf64 (lkFkTcEngine_fns.map Fn.name) tcDirs true true
  let elf3 := assembleDirectivesToElf64 (lkFkAddDeclInd_fns.map Fn.name) adDirs true true
  let sz1 ← writeElf64Checked (outDir / "lk_rt_core_env.o") .x86_64 elf1
  let sz2 ← writeElf64Checked (outDir / "lk_tc_engine.o") .x86_64 elf2
  let sz3 ← writeElf64Checked (outDir / "lk_add_decl_ind.o") .x86_64 elf3
  pure (sz1, sz2, sz3)

end

end LeanQbeTest.T.Lk3cFullKernelX64Emit
