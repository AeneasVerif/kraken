/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.FastInterp.RB64
import LeanQbe.T.FastInterp.RB64.Live
import LeanQbe.T.FastInterp.RB64.SlotAlloc
import LeanQbe.T.FastInterp.RB64.BlockOptCheck
import LeanQbe.T.FastInterp.RB64.OptPasses
import LeanQbe.T.FastInterp.RB64.BlockOpt
import LeanQbe.T.FastInterp.RB64.ProgPassSim
import LeanQbe.T.FastInterp.RB64.BlockOptLemmas
import LeanQbe.T.Native.Std3Guard
import LeanQbe.T.FastInterp.ParallelCompile
import LeanQbe.T.FastInterp.IrPrepass
import LeanQbe.T.Inline
import LeanQbe.T.InlinePlan
import LeanQbe.T.Notation
import LeanQbe.T.Examples.FastInterp.BenchCollatz
import LeanQbe.T.Examples.Native.Collatz
import LeanQbe.T.Examples.LratBytes.Spec.Lib.Module
import LeanQbe.T.Examples.UnionFindProg
import LeanQbe.T.Examples.FastInterp.BigNumFiPrepass
import LeanQbe.T.Examples.FastInterp.AriscaFi
import LeanQbe.T.Examples.FastInterp.SolverFiPrepass
import LeanQbe.T.Examples.Bitblast.Src.Full
import LeanQbe.T.Examples.FastInterp.BvFi
import LeanQbe.T.Examples.Kissat.Src.Full
import LeanQbe.T.Examples.Kissat.Build.Oracle.FullPlan
import LeanQbe.T.Examples.FastInterp.CecFi
import LeanQbe.T.Examples.Cec.KissatLinkMod
import LeanQbe.T.Examples.FastInterp.KissatFi
import LeanQbe.T.Examples.FastInterp.KissatFiPrepass
meta import LeanQbe.T.FastInterp.RB64
meta import LeanQbe.T.FastInterp.RB64.Live
meta import LeanQbe.T.FastInterp.RB64.SlotAlloc
meta import LeanQbe.T.FastInterp.RB64.BlockOptCheck
meta import LeanQbe.T.FastInterp.RB64.OptPasses
meta import LeanQbe.T.FastInterp.RB64.BlockOpt
meta import LeanQbe.T.FastInterp.RB64.ProgPassSim
meta import LeanQbe.T.FastInterp.RB64.BlockOptLemmas
meta import LeanQbe.T.FastInterp.ParallelCompile
meta import LeanQbe.T.FastInterp.IrPrepass
meta import LeanQbe.T.Inline
meta import LeanQbe.T.InlinePlan
meta import LeanQbe.T.Notation
meta import LeanQbe.T.Examples.FastInterp.BenchCollatz
meta import LeanQbe.T.Examples.Native.Collatz
meta import LeanQbe.T.Examples.LratBytes.Spec.Lib.Module
meta import LeanQbe.T.Examples.UnionFindProg
meta import LeanQbe.T.Examples.FastInterp.BigNumFiPrepass
meta import LeanQbe.T.Examples.FastInterp.AriscaFi
meta import LeanQbe.T.Examples.FastInterp.SolverFiPrepass
meta import LeanQbe.T.Examples.Bitblast.Src.Full
meta import LeanQbe.T.Examples.FastInterp.BvFi
meta import LeanQbe.T.Examples.Kissat.Src.Full
meta import LeanQbe.T.Examples.Kissat.Build.Oracle.FullPlan
meta import LeanQbe.T.Examples.FastInterp.CecFi
meta import LeanQbe.T.Examples.Cec.KissatLinkMod
meta import LeanQbe.T.Examples.FastInterp.KissatFi
meta import LeanQbe.T.Examples.FastInterp.KissatFiPrepass
meta import LeanQbeTest.T.Common.AxiomAudit

/-!
# RB64S-PR3 Unified `checkBlockOpt` 9/9 Corpus Parity, `FUSEAMODE-TRUNC-ST4` & Axiom Tests

Verifies across all 9 corpus modules (`collatz_sweep`, `collatz`, `lrat`, `uf`, `bignum`,
`arisca`, `bv`, `cec`, `kissat`):
1. `RB64.checkProgOpt` validates 100% of functions in both base (`truncSt4 := false`) and
   default `PR-R67-4` / `FUSEAMODE-TRUNC-ST4` (`truncSt4 := true`) modes, with parallel/sequential
   equivalence (`optProgPar == optProg`).
2. `optProgWithCerts` defaults `truncSt4 := true` (`PR-R67-4`) and passes `checkProgOpt`.
3. `wf`, `closed`, `canon`, and `RB64.checkProgLiveEntry` hold in both modes.
4. `FUSEAMODE-TRUNC-ST4` (`truncSt4 := true`) eliminates `trunc32 → st4*` / `andi 0xff → st1*`
   peepholes on Solvers (`bv`, `cec`, `kissat`), `arisca`, and `bignum`.
5. All headline soundness theorems satisfy strict `<= std3` kernel axiom audits.
-/

set_option autoImplicit false

namespace LeanQbeTest.T.FastInterp.RB64BlockOptTest

open LeanQbe.T
open LeanQbe.T.FastInterp
open LeanQbe.T.FastInterp.RB64
open LeanQbe.T.FastInterp.QbeToRB64
open LeanQbe.T.Examples.FastInterp
open LeanQbe.T.Examples.Native.Collatz
open LeanQbe.T.Examples.LratBytes
open LeanQbe.T.Examples.UnionFind

private def checkModuleOpt (M : Module) (minSaved : Nat := 0) : Bool :=
  match QbeToRB64.compileModulePar M with
  | .error _ => false
  | .ok R =>
    let rbAlloc := RB64.slotAllocPar R
    let (rbBase, okBase, _) := RB64.optProgWithStats rbAlloc false RB64.fiKernelProt
    let rbBasePar := RB64.optProgPar rbAlloc false RB64.fiKernelProt
    let (rbT4, okT4, stT4) := RB64.optProgWithStats rbAlloc true RB64.fiKernelProt
    let rbT4Par := RB64.optProgPar rbAlloc true RB64.fiKernelProt
    let (rbDef, certsDef, _) := RB64.optProgWithCerts rbAlloc (protFn := RB64.fiKernelProt)
    let okDef := RB64.checkProgOpt rbAlloc rbDef certsDef
    let savedOk := rbT4.code.size + minSaved ≤ rbBase.code.size &&
      (minSaved == 0 || 0 < stT4.truncSt4Folds + stT4.truncSt1Folds + stT4.ld1xFolds)
    okBase && okT4 && okDef &&
    rbBasePar == rbBase &&
    rbT4Par == rbT4 &&
    rbDef == rbT4 &&
    rbBase.wf && rbBase.closed && rbBase.canon && RB64.checkProgLiveEntry rbBase &&
    rbT4.wf && rbT4.closed && rbT4.canon && RB64.checkProgLiveEntry rbT4 &&
    savedOk

-- 1. collatz_sweep
private def stageCollatzSweepFn : Fn :=
  tqbe $collatz_sweep_fi(%p1:l, %len1:l, %p2:l, %len2:l, %po:l, %n:l) -> l {
    %short =b cultl %len1, 16
    jnz %short, { ret 0 }, {
      %lim =l load %p1
      %p1_8 =l add %p1, 8
      %fuel =l load %p1_8
      loop @sw(%k:l = %lim) {
        %done =b ceql %k, 0
        jnz %done, { ret 1 }, {
          %r =l call $collatz_check(%k, %fuel)
          %bad =b ceql %r, 0
          jnz %bad, { ret 0 }, {
            %k1 =l sub %k, 1
            continue @sw(%k1)
          }
        }
      }
    }
  }

private def stageCollatzSweepMod : Module :=
  fiPrepassPar [("collatz_sweep_fi", ["collatz_check"])]
    (linkEntry collatzMod stageCollatzSweepFn collatzFiExtern)

#guard checkModuleOpt stageCollatzSweepMod

-- 2. collatz
#guard checkModuleOpt collatzFiMod

-- 3. lrat
private def stageLratMod : Module :=
  let m0 := lratBytesModule
  fiPrepassPar (policyToInlPlan InlinePolicy.b5 m0) m0

#guard checkModuleOpt stageLratMod

-- 4. uf
private def ufSplitMixK {V : Ty → Type} {L : List Ty → Type} {rs : List Ty}
    (seed mask : V i64) (k : V i64 → V i64 → Expr V L rs) : Expr V L rs :=
  tqbe {
    %ns =l add %seed, 0x9e3779b97f4a7c15
    %t1 =l shr %ns, 30
    %t2 =l xor %ns, %t1
    %t3 =l mul %t2, 0xbf58476d1ce4e5b9
    %t4 =l shr %t3, 27
    %t5 =l xor %t3, %t4
    %t6 =l mul %t5, 0x94d049bb133111eb
    %t7 =l shr %t6, 31
    %z =l xor %t6, %t7
    %idx =l and %z, %mask
    ⟨k ns idx⟩
  }

private def stageUfFiFn : Fn :=
  tqbe $uf_fi(%p1:l, %len1:l, %p2:l, %len2:l, %po:l, %n:l) -> l {
    %short =b cultl %len1, 24
    jnz %short, { ret 0 }, {
      %cnt =l load %p1
      %p1_8 =l add %p1, 8
      %rounds =l load %p1_8
      %p1_16 =l add %p1, 16
      %use_inl =l load %p1_16
      %zcnt =b ceql %cnt, 0
      jnz %zcnt, { ret 0 }, {
        %mask =l sub %cnt, 1
        %p2chk =l and %cnt, %mask
        %notp2 =b cnel %p2chk, 0
        jnz %notp2, { ret 0 }, {
          %cap =l shr %n, 3
          %badCap =b cultl %cap, %cnt
          jnz %badCap, { ret 0 }, {
            %pairs =l shr %cnt, 1
            %queries =l shl %cnt, 1
            loop @rlp(%remR:l = %rounds, %seed:l = 0x123456789abcdef0, %chk:l = 0) {
              %rdone =b ceql %remR, 0
              jnz %rdone, { ret %chk }, {
                loop @ilp(%i:l = 0) {
                  %ilt =b cultl %i, %cnt
                  jnz %ilt, {
                    %ioff =l shl %i, 3
                    %ia =l add %po, %ioff
                    store %i, %ia
                    %i1 =l add %i, 1
                    continue @ilp(%i1)
                  }, {
                    loop @ulp(%remU:l = %pairs, %sU:l = %seed) {
                      %udone =b ceql %remU, 0
                      jnz %udone, {
                        loop @flp(%remF:l = %queries, %sF:l = %sU, %cF:l = %chk) {
                          %fdone =b ceql %remF, 0
                          jnz %fdone, {
                            %remR1 =l sub %remR, 1
                            continue @rlp(%remR1, %sF, %cF)
                          }, {
                            %nsF:l, %x:l <- ufSplitMixK(%sF, %mask)
                            %root =l call $find(%po, %x)
                            %cm =l mul %cF, 1315423911
                            %cF1 =l xor %cm, %root
                            %remF1 =l sub %remF, 1
                            continue @flp(%remF1, %nsF, %cF1)
                          }
                        }
                      }, {
                        %s1:l, %a:l <- ufSplitMixK(%sU, %mask)
                        %s2:l, %b:l <- ufSplitMixK(%s1, %mask)
                        %remU1 =l sub %remU, 1
                        %isinl =b cnel %use_inl, 0
                        jnz %isinl, {
                          call $unionInline(%po, %a, %b)
                          continue @ulp(%remU1, %s2)
                        }, {
                          call $union(%po, %a, %b)
                          continue @ulp(%remU1, %s2)
                        }
                      }
                    }
                  }
                }
              }
            }
          }
        }
      }
    }
  }

private def stageUfMod : Module :=
  fiPrepassNoInlPar { fns := ufFns ++ [stageUfFiFn], externs := [], exits := [] }

#guard checkModuleOpt stageUfMod

-- 5. bignum (`FUSEAMODE-TRUNC-ST4` saves >= 1 word via `andi 0xff -> st1`)
#guard checkModuleOpt bignumFiOptMod 1

-- 6. arisca (`FUSEAMODE-TRUNC-ST4` saves >= 4 words via `zextw -> st4`)
private def stageAriscaMod : Module :=
  fiPrepassPar ariscaFiPlan ariscaFiMod

#guard checkModuleOpt stageAriscaMod 4

-- 7. bv (`FUSEAMODE-TRUNC-ST4` saves >= 180 words via `zextw -> st4*`)
private def stageBvMod : Module :=
  let kInl := LeanQbe.T.Examples.Kissat.Src.Full.kissatModule.inlinePlan
    LeanQbe.T.Examples.Kissat.Build.Oracle.FullPlan.fullPlan
  let kb : Module := {
    fns := kInl.fns ++ LeanQbe.T.Examples.Bitblast.Src.Full.bitblastModule.fns
    externs := []
    exits := []
  }
  let m0 := bvFiModOf kb
  let plan := mergeInlPlan (policyToInlPlan (InlinePolicy.const 40) m0)
    [("bv_dimacs_write", ["bv_write_lit"])]
  fiPrepassPar plan m0

#guard checkModuleOpt stageBvMod 180

-- 8. cec (`FUSEAMODE-TRUNC-ST4` saves >= 155 words via `zextw -> st4*`)
private def stageCecMod : Module :=
  let m0 := cecFiModOf LeanQbe.T.Examples.Cec.KissatLink.cecPlanLinkedMod
  fiPrepassPar (policyToInlPlan (InlinePolicy.const 40) m0) m0

#guard checkModuleOpt stageCecMod 155

-- 9. kissat (`FUSEAMODE-TRUNC-ST4` saves >= 115 words via `zextw -> st4*`)
private def stageKissatMod : Module :=
  fiPrepassPar kissatFiPlan kissatFiMod

#guard checkModuleOpt stageKissatMod 115

/-! ## `FUSEAMODE-AFFINE2` & `JS8-NORM` Direct `checkProgOpt` Unit Tests -/

-- 2-level multi-use affine `addi` chain + indexed base/index `disp` folding (4-round dead-elim)
#guard
  let pAff : RB64.Prog := {
    code := #[
      .core (.addi 3 1 3),
      .core (.addi 8 3 1),
      .core (.slli 5 3 2),
      .core (.slli 9 8 2),
      .core (.add 6 0 5),
      .core (.add 10 0 9),
      .core (.lwu 7 6 0),
      .core (.lwu 11 10 0),
      .core (.addi 3 2 24),
      .core (.addi 4 1 2),
      .amode (.ld8x 5 3 4 8),
      .core (.add 6 7 11),
      .core (.add 0 6 5),
      .core (.bret 0)
    ]
    fns := #[⟨0, 14, 3, 1, 12⟩]
    fnNames := #["affine2_rb64"]
  }
  let (pOpt, certs, _) := RB64.optProgWithCerts pAff
  pAff.wf && pAff.closed && pAff.canon && RB64.checkProgLiveEntry pAff &&
    RB64.checkProgOpt pAff pOpt certs &&
    pOpt.wf && pOpt.closed && pOpt.canon && RB64.checkProgLiveEntry pOpt &&
    pOpt.code == #[
      .amode (.ld4x 7 0 1 12),
      .amode (.ld4x 11 0 1 16),
      .amode (.ld8x 5 2 1 48),
      .core (.add 6 7 11),
      .core (.add 0 6 5),
      .core (.bret 0)
    ]

-- Post-`CleanJmp` `JS8-NORM` (`sge8(1) -> jsgt8`), `¬sge8(0) -> jslt8`, and `¬slt8(0) -> jvge`
#guard
  let pJs8 : RB64.Prog := {
    code := #[
      .opt (.cmpi 9 2 0 1 .w8),
      .core (.jmp 2),
      .core (.bnez 2 9),
      .opt (.cmpi 9 2 0 0 .w8),
      .core (.beqz 2 9),
      .core (.add 2 1 0),
      .core (.lbu 3 2 0),
      .opt (.cmpi 6 4 3 0 .w8),
      .core (.beqz 4 9),
      .core (.bret 0)
    ]
    fns := #[⟨0, 10, 2, 1, 5⟩]
    fnNames := #["js8_norm_rb64"]
  }
  let (pOpt, certs, _) := RB64.optProgWithCerts pJs8
  pJs8.wf && pJs8.closed && pJs8.canon && RB64.checkProgLiveEntry pJs8 &&
    RB64.checkProgOpt pJs8 pOpt certs &&
    pOpt.wf && pOpt.closed && pOpt.canon && RB64.checkProgLiveEntry pOpt &&
    pOpt.code.size == 4 &&
    !(pOpt.code.any fun | .opt (.cmpi ..) => true | _ => false) &&
    pOpt.code.any (fun | .fbr (.jsgt8 0 _) => true | _ => false) &&
    pOpt.code.any (fun | .fbr (.jslt8 0 _) => true | _ => false) &&
    pOpt.code.any (fun | .fbr (.jvge 1 0 _) => true | _ => false)

/-! ## Strict `<= std3` Kernel Axiom Audits -/

#assert_std3 LeanQbe.T.FastInterp.RB64.checkProgOpt_wf
#assert_std3 LeanQbe.T.FastInterp.RB64.checkProgOpt_closed
#assert_std3 LeanQbe.T.FastInterp.RB64.checkProgOpt_fn_spec
#assert_std3 LeanQbe.T.FastInterp.RB64.checkProgOpt_findFn
#assert_std3 LeanQbe.T.FastInterp.RB64.checkProgOpt_sound
#assert_std3 LeanQbe.T.FastInterp.RB64.optProg_wf
#assert_std3 LeanQbe.T.FastInterp.RB64.optProg_closed
#assert_std3 LeanQbe.T.FastInterp.RB64.optProg_fn_spec
#assert_std3 LeanQbe.T.FastInterp.RB64.optProg_findFn
#assert_std3 LeanQbe.T.FastInterp.RB64.optProg_sound

#eval LeanQbeTest.T.Common.AxiomAudit.checkDeclsStd3 [
  ``LeanQbe.T.FastInterp.RB64.checkProgOpt_wf,
  ``LeanQbe.T.FastInterp.RB64.checkProgOpt_closed,
  ``LeanQbe.T.FastInterp.RB64.checkProgOpt_fn_spec,
  ``LeanQbe.T.FastInterp.RB64.checkProgOpt_findFn,
  ``LeanQbe.T.FastInterp.RB64.checkProgOpt_sound,
  ``LeanQbe.T.FastInterp.RB64.optProg_wf,
  ``LeanQbe.T.FastInterp.RB64.optProg_closed,
  ``LeanQbe.T.FastInterp.RB64.optProg_fn_spec,
  ``LeanQbe.T.FastInterp.RB64.optProg_findFn,
  ``LeanQbe.T.FastInterp.RB64.optProg_sound
]

/-- info:
'LeanQbe.T.FastInterp.RB64.optProgPar_eq'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.FastInterp.RB64.optProgPar_eq

/-- info:
'LeanQbe.T.FastInterp.RB64.optProgPar_sound'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.FastInterp.RB64.optProgPar_sound

#eval LeanQbeTest.T.Common.AxiomAudit.checkAllowedAxioms [
  ``LeanQbe.T.FastInterp.RB64.optProgPar_eq,
  ``LeanQbe.T.FastInterp.RB64.optProgPar_wf,
  ``LeanQbe.T.FastInterp.RB64.optProgPar_closed,
  ``LeanQbe.T.FastInterp.RB64.optProgPar_sound
]

end LeanQbeTest.T.FastInterp.RB64BlockOptTest
