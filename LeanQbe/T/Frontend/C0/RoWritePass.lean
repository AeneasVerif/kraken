/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Frontend.C0.Syntax
public import LeanQbe.T.Frontend.C0.Layout
public import LeanQbe.T.Frontend.C0.LowerBase
public import LeanQbe.T.Frontend.C0.RoWriteQueries

/-!
# Whole-TU Flow-Insensitive `.rodata` Write-Protection Pass (`Frontend/C0/RoWritePass.lean`)

Runs an order-independent whole-TU AST fixpoint pass over all C0 `FnDef`s before lowering to reject
writes through read-only `.rodata` / `.data.rel.ro` pointers across control flow, aggregates,
indirections, and indirect calls, delegating AST query/alias helpers to `RoWriteQueries`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Frontend.C0

private def roApplyCalleeSummary (ctx : RoCheckCtx) (st0 : RoCheckFnState)
    (fnSums : Std.HashMap String RoFnSummary) (roRet : Std.HashSet String)
    (disp : String) (args : List Expr) (sum : RoFnSummary) : Except String RoCheckFnState := do
  let mut cur := st0
  let allMut := sum.mutFields ++
    (sum.mutFlags.zipIdx.filterMap fun (isMut, i) => if isMut then some (i, []) else none)
  for (i, flds) in allMut do
    if let some a := args[i]? then
      let bad :=
        if flds.isEmpty then roExprHasAnySubfieldRo ctx roRet fnSums cur a
        else roExprFieldIsRo ctx roRet fnSums cur a flds
      if bad then
        throw s!"cannot pass read-only .rodata pointer to mutating call '{disp}'"
      let ovfPaths :=
        if flds.isEmpty then roExprAllParamPaths ctx cur fnSums a
        else (roExprParamPaths ctx cur fnSums a).toList ++
             (roExprFieldParamPaths ctx cur fnSums a flds).toList
      if roPathsHaveReachedOvf ctx ovfPaths then
        throw s!"cannot pass >={roMaxDerefDepth}-deref read-only pointer to mutating call '{disp}'"
      let aPaths :=
        if flds.isEmpty then roExprAllParamPaths ctx cur fnSums a
        else
          (roExprParamPaths ctx cur fnSums a).toList.map (roIdxPathAppendFields · flds) ++
            (roExprFieldParamPaths ctx cur fnSums a flds).toList
      if flds.isEmpty then
        for (cIdx, cFlds) in (roExprParamFields ctx cur fnSums a).toList do
          cur := roMarkParamMut cur cIdx cFlds
        if roExprIsStructVal ctx cur a then
          let (_, subP, subA) := roCollectStructExprTaint ctx roRet fnSums cur a
          for (_, cIdx, cFlds) in subP do
            cur := roMarkParamMut cur cIdx cFlds
          for (_, p) in subA do
            cur := roRecordMutPath cur p
      else
        for (cIdx, cFlds) in (roExprParamFields ctx cur fnSums a).toList do
          cur := roMarkParamMut cur cIdx (roAppendFldsNoCycle cFlds flds)
        for (cIdx, cFlds) in (roExprFieldParamFields ctx cur fnSums a flds).toList do
          cur := roMarkParamMut cur cIdx cFlds
      for p in aPaths do
        let effLen := (if p.pendingAddr then p.segs.dropLast else p.segs).length
        if effLen ≥ 2 || (flds.isEmpty && effLen == 1) then
          cur := roRecordMutPath cur p
      if aPaths.isEmpty then
        let pds := (roExprParamDerefFields ctx cur fnSums a).toList
        if flds.isEmpty then
          for (cIdx, cFlds) in pds do
            cur := { cur with derefMutFields := cur.derefMutFields.insert (cIdx, cFlds) }
        else
          for (cIdx, cFlds) in pds do
            let dm := cur.derefMutFields.insert (cIdx, roAppendFldsNoCycle cFlds flds)
            cur := { cur with derefMutFields := dm }
          for (cIdx, cFlds) in (roExprFieldParamDerefFields ctx cur fnSums a flds).toList do
            cur := { cur with derefMutFields := cur.derefMutFields.insert (cIdx, cFlds) }
  for i in sum.mutAnySubfieldParams do
    if let some a := args[i]? then
      let ks := roDedup (roExprAddrTargets ctx cur fnSums a ++ roExprStructKeys ctx cur fnSums a)
      if roExprHasAnySubfieldRo ctx roRet fnSums cur a ||
          roKeyReachableMayBeRo ctx cur ctx.roParamReached ctx.curFn ks then
        throw s!"cannot pass read-only .rodata pointer to mutating call '{disp}'"
  for (i, flds) in sum.derefMutFields do
    if let some a := args[i]? then
      let valBad := !flds.isEmpty && roExprIsStructVal ctx cur a &&
        (roFieldValueExprTargets ctx cur fnSums a flds).1.any fun k =>
          ctx.roSyms.contains k || roKeyOrPrefixIsRo cur k || roKeySubfieldIsRo cur k
      let structReachBad := flds.isEmpty && roExprIsStructVal ctx cur a &&
        (roExprHasAnySubfieldRo ctx roRet fnSums cur a ||
         roKeyReachableMayBeRo ctx cur ctx.roParamReached ctx.curFn
           (roExprStructKeys ctx cur fnSums a))
      if roExprAddrFieldContentIsRo ctx roRet fnSums cur a flds || valBad || structReachBad then
        throw s!"cannot pass read-only .rodata pointer contents to mutating call '{disp}'"
      let ptrPun := (roExprAddrTargets ctx cur fnSums a).any (roPtrTargetTypeMismatch ctx cur a)
      let segs :=
        if flds.isEmpty then [[], []]
        else if roExprIsStructVal ctx cur a then [flds, []]
        else [[], flds]
      let (resKeys, resPaths, _) := roResolveSegsTargetsWithInterm ctx cur fnSums a segs
      let keyPaths := resKeys.flatMap fun k => (cur.paramAccessPaths.getD k {}).toList
      let aPaths :=
        if flds.isEmpty then roExprAllParamPaths ctx cur fnSums a
        else (roExprParamPaths ctx cur fnSums a).toList ++
             (roExprFieldParamPaths ctx cur fnSums a flds).toList
      if roPathsHaveReachedDerefOvf ctx (aPaths ++ resPaths ++ keyPaths) then
        throw s!"cannot pass >={roMaxDerefDepth}-deref read-only contents to mutating call '{disp}'"
      let mutPaths := resPaths ++ keyPaths
      for p in mutPaths do
        let p' := if ptrPun then { p with segs := [[], []] } else p
        cur := roRecordMutPath cur p'
      if mutPaths.isEmpty then
        let pfs0 := roUnionPSet (roExprParamFields ctx cur fnSums a)
          (roExprParamDerefFields ctx cur fnSums a)
        if flds.isEmpty || ptrPun then
          for (cIdx, cFlds) in pfs0.toList do
            let f' := if ptrPun then [] else cFlds
            cur := { cur with derefMutFields := cur.derefMutFields.insert (cIdx, f') }
          if roExprIsStructVal ctx cur a then
            let (_, subP, subA) := roCollectStructExprTaint ctx roRet fnSums cur a
            for (_, cIdx, cFlds) in subP do
              cur := { cur with derefMutFields := cur.derefMutFields.insert (cIdx, cFlds) }
            for (_, p) in subA do
              cur := roRecordMutPath cur (roIdxPathDeref p)
            for p in aPaths do
              cur := roRecordMutPath cur (roIdxPathDeref p)
        else
          for (cIdx, cFlds) in pfs0.toList do
            let dm := cur.derefMutFields.insert (cIdx, roAppendFldsNoCycle cFlds flds)
            cur := { cur with derefMutFields := dm }
          let fpfs := roUnionPSet (roExprFieldParamFields ctx cur fnSums a flds)
            (roExprFieldParamDerefFields ctx cur fnSums a flds)
          for (cIdx, cFlds) in fpfs.toList do
            cur := { cur with derefMutFields := cur.derefMutFields.insert (cIdx, cFlds) }
  for (i, segs) in sum.derefMutSegs do
    if let some a := args[i]? then
      if roExprSegsIsRo ctx roRet fnSums cur a segs then
        throw s!"cannot pass read-only .rodata pointer contents to mutating call '{disp}'"
      let (resKeys, resPaths, _) := roResolveSegsTargetsWithInterm ctx cur fnSums a segs
      let keyPaths := resKeys.flatMap fun k => (cur.paramAccessPaths.getD k {}).toList
      let allPaths := resPaths ++ keyPaths
      if roPathsHaveReachedDerefOvf ctx allPaths then
        throw s!"cannot pass >={roMaxDerefDepth}-deref read-only contents to mutating call '{disp}'"
      for p in allPaths do
        cur := roRecordMutPath cur p
  for (i, flds) in sum.outRoFields do
    if let some a := args[i]? then
      for tgt in roExprAddrTargets ctx cur fnSums a do
        let k := roAppendFieldSuffix ctx cur.varTys tgt flds
        cur := { cur with roVars := cur.roVars.insert k }
      for p in (roExprParamPaths ctx cur fnSums a).toList do
        let (tSegs, tPend, tOvf) := roPathDerefFields p flds
        if !tPend && tOvf then
          throw s!"cannot store read-only .rodata pointer through >={roMaxDerefDepth} dereferences"
        if !tPend && !tOvf && tSegs.length ≥ 2 then
          cur := roRecordOutRo cur p.paramIdx tSegs
  let mut outPCache : Std.HashMap (Nat × List String) RoExtractedAliases := {}
  let mut outPDstCache : Std.HashMap Nat (List String × List RoParamPath) := {}
  let mut outPSrcPathCache : Std.HashMap Nat (List RoParamPath) := {}
  for (dstIdx, dstFlds, srcIdx, srcFlds) in sum.outParamFields do
    if let (some dstA, some srcA) := (args[dstIdx]?, args[srcIdx]?) then
      let (dstTgts, dstPaths) ← match outPDstCache.get? dstIdx with
        | some v => pure v
        | none =>
          let v := (roExprAddrTargets ctx cur fnSums dstA,
            (roExprParamPaths ctx cur fnSums dstA).toList)
          outPDstCache := outPDstCache.insert dstIdx v
          pure v
      if !dstTgts.isEmpty || !dstPaths.isEmpty then
        let info ← match outPCache.get? (srcIdx, srcFlds) with
          | some i => pure i
          | none =>
            let i := roExtractFieldAliases ctx fnSums roRet cur srcA srcFlds
            outPCache := outPCache.insert (srcIdx, srcFlds) i
            pure i
        for tgt in dstTgts do
          let dk := roAppendFieldSuffix ctx cur.varTys tgt dstFlds
          cur := roApplyExtractedAliases cur dk info
          if dstFlds.isEmpty && srcFlds.isEmpty then
            for sk in roExprStructKeys ctx cur fnSums srcA do
              cur := roCopyStructSubfields ctx cur sk dk
            if roExprIsStructVal ctx cur srcA then
              cur := roApplyCallStructAliases ctx roRet fnSums cur dk srcA
        let (subRo, subP, subA) :=
          if srcFlds.isEmpty && roExprIsStructVal ctx cur srcA then
            roCollectStructExprTaint ctx roRet fnSums cur srcA
          else ([], [], [])
        let srcPaths ← match outPSrcPathCache.get? srcIdx with
          | some ps => pure ps
          | none =>
            let ps := (roExprParamPaths ctx cur fnSums srcA).toList
            outPSrcPathCache := outPSrcPathCache.insert srcIdx ps
            pure ps
        let srcFieldPaths :=
          if srcFlds.isEmpty then []
          else (roFieldValueExprTargets ctx cur fnSums srcA srcFlds).2
        let srcAllPaths :=
          if srcFlds.isEmpty then roExprAllParamPaths ctx cur fnSums srcA else srcPaths
        if roPathsHaveReachedOvf ctx srcAllPaths || roPathsHaveReachedOvf ctx srcFieldPaths then
          throw s!"cannot propagate read-only pointer from >={roMaxDerefDepth} dereferences"
        let srcMayCarryRo :=
          info.srcRo || !subRo.isEmpty || roPathsHaveReached ctx srcPaths ||
          roPathsHaveReached ctx srcFieldPaths ||
          subP.any (fun (_, cSrc, _) => ctx.roParamReached.contains (ctx.curFn, cSrc)) ||
          subA.any (fun (_, p) => ctx.roParamReached.contains (ctx.curFn, p.paramIdx)) ||
          roArgMayCarryRo ctx roRet fnSums cur ctx.roParamReached ctx.curFn srcA
        for dp in dstPaths do
          let (dSegs, dPend, dOvf) := roPathDerefFields dp dstFlds
          if !dPend && dOvf then
            if srcMayCarryRo then
              throw s!"cannot store read-only pointer through >={roMaxDerefDepth} dereferences"
          else if !dPend && dSegs.length ≥ 2 then
            if info.srcRo then
              cur := roRecordOutRo cur dp.paramIdx dSegs
            for sp in srcPaths do
              if !sp.pendingAddr then
                let (sSegs, _, _) :=
                  roPathAppendFields (sp.segs, false, sp.overflow) (roCapFlds srcFlds)
                cur := roRecordOutParam ctx cur dp.paramIdx dSegs sp.paramIdx sSegs
            for sp in srcFieldPaths do
              if !sp.pendingAddr then
                cur := roRecordOutParam ctx cur dp.paramIdx dSegs sp.paramIdx sp.segs
            cur := roRecordSubOutTaintSegs ctx cur dp.paramIdx dSegs subRo subP subA
  for (i, dstSegs) in sum.derefOutRoFields do
    if let some a := args[i]? then
      let (localKeys, outPaths, _) := roResolveSegsTargetsWithInterm ctx cur fnSums a dstSegs
      for k in localKeys do
        cur := { cur with roVars := cur.roVars.insert k }
      for p in outPaths do
        if !p.pendingAddr && p.overflow then
          throw s!"cannot store read-only .rodata pointer through >={roMaxDerefDepth} dereferences"
        if !p.pendingAddr && !p.overflow && p.segs.length ≥ 2 then
          cur := roRecordOutRo cur p.paramIdx p.segs
  let mut dDstCache : Std.HashMap (Nat × List (List String))
      (List String × List RoParamPath) := {}
  let mut dSrcCache : Std.HashMap (Nat × List (List String) × Bool)
      (Bool × List String × List RoParamPath) := {}
  for (dstIdx, dstSegs, srcIdx, srcSegs, isLt64) in sum.derefOutParamFields do
    if let (some dstA, some srcA) := (args[dstIdx]?, args[srcIdx]?) then
      let (dstLocalKeys, dstOutPaths) ← match dDstCache.get? (dstIdx, dstSegs) with
        | some v => pure v
        | none =>
          let (ks, ps, _) := roResolveSegsTargetsWithInterm ctx cur fnSums dstA dstSegs
          dDstCache := dDstCache.insert (dstIdx, dstSegs) (ks, ps)
          pure (ks, ps)
      if !dstLocalKeys.isEmpty || !dstOutPaths.isEmpty then
        let (srcRo, srcLocalKeys, srcOutPaths) ←
          match dSrcCache.get? (srcIdx, srcSegs, isLt64) with
          | some v => pure v
          | none =>
            let sRo := roExprSegsIsRo ctx roRet fnSums cur srcA srcSegs
              (checkSubfields := false) (isLt64 := isLt64)
            let (sKs, sPs) :=
              if srcSegs == [[]] then
                (roExprAddrTargets ctx cur fnSums srcA,
                  (roExprParamPaths ctx cur fnSums srcA).toList)
              else if srcSegs.length == 1 then
                let sf := srcSegs.headD []
                let (ks, ps) := roFieldValueExprTargets ctx cur fnSums srcA sf
                let ps' := ps ++ (roExprParamPaths ctx cur fnSums srcA).toList.map
                  (roIdxPathAppendFields · sf)
                (ks, ps')
              else
                let (ks, ps, _) := roResolveSegsTargetsWithInterm ctx cur fnSums srcA srcSegs
                (ks, ps)
            let v := (sRo, sKs, sPs)
            dSrcCache := dSrcCache.insert (srcIdx, srcSegs, isLt64) v
            pure v
        if roPathsHaveReachedOvf ctx srcOutPaths then
          throw s!"cannot propagate read-only pointer from >={roMaxDerefDepth} dereferences"
        for dk in dstLocalKeys do
          if srcSegs == [[]] then
            if !isLt64 then
              cur := roApplyStoreAliases ctx cur fnSums roRet dk srcA
              let isAgg := (roResolveKeyType? ctx cur.varTys dk).any fun t =>
                t matches .structRef _ | .unionRef _ | .anonAggregate _ _ | .array _ _
              if !isAgg && roExprHasAnySubfieldRo ctx roRet fnSums cur srcA then
                cur := { cur with roVars := cur.roVars.insert dk }
            else if srcRo then
              cur := { cur with roVars := cur.roVars.insert dk }
          else if srcSegs.length == 1 then
            if !isLt64 then
              let info := roExtractFieldAliases ctx fnSums roRet cur srcA (srcSegs.headD [])
              cur := roApplyExtractedAliases cur dk info
            else if srcRo then
              cur := { cur with roVars := cur.roVars.insert dk }
          else
            if srcRo then
              cur := { cur with roVars := cur.roVars.insert dk }
            if !isLt64 then
              for sk in srcLocalKeys do
                if sk != dk then
                  cur := roCopyStructSubfields ctx cur sk dk
              let srcPSet := srcOutPaths.foldl (fun s p =>
                if p.segs.length ≤ 1 && !p.pendingAddr then s.insert p.paramIdx else s) {}
              let srcPASet := srcOutPaths.foldl (fun s p => s.insert p) {}
              let filteredKeys := srcLocalKeys.filter (· != dk)
              cur := roRecordKeyAliases cur dk srcPSet {} {} filteredKeys srcPASet
        let (subRo, subP, subPAs) :=
          if srcSegs == [[]] && roExprIsStructVal ctx cur srcA then
            roCollectStructExprTaint ctx roRet fnSums cur srcA
          else if srcSegs.length ≥ 2 then Id.run do
            let mut sr : List (List String) := []
            let mut sp : List (List String × Nat × List String) := []
            let mut spas : List (List String × RoParamPath) := []
            for sk in srcLocalKeys do
              let pfx := sk ++ "."
              for k in cur.roVars.toList do
                if k.startsWith pfx then
                  sr := roCapFlds (roDropDotPrefixFlds pfx k) :: sr
              for (k, pfSet) in cur.paramFieldAliases.toList do
                if k.startsWith pfx then
                  let rf := roCapFlds (roDropDotPrefixFlds pfx k)
                  for (cIdx, cFlds) in pfSet.toList do
                    sp := (rf, cIdx, cFlds) :: sp
              for (k, paSet) in cur.paramAccessPaths.toList do
                if k.startsWith pfx then
                  let rf := roCapFlds (roDropDotPrefixFlds pfx k)
                  for p in paSet.toList do
                    if !p.pendingAddr then
                      spas := (rf, p) :: spas
            (sr, sp, spas)
          else ([], [], [])
        let srcMayCarryRo :=
          srcRo || !subRo.isEmpty || roPathsHaveReached ctx srcOutPaths ||
          subP.any (fun (_, cSrc, _) => ctx.roParamReached.contains (ctx.curFn, cSrc)) ||
          subPAs.any (fun (_, p) => ctx.roParamReached.contains (ctx.curFn, p.paramIdx)) ||
          roArgMayCarryRo ctx roRet fnSums cur ctx.roParamReached ctx.curFn srcA
        for dp in dstOutPaths do
          if !dp.pendingAddr && dp.overflow then
            if srcMayCarryRo then
              throw s!"cannot store read-only pointer through >={roMaxDerefDepth} dereferences"
          else if !dp.pendingAddr && dp.segs.length ≥ 2 then
            if srcRo then
              cur := roRecordOutRo cur dp.paramIdx dp.segs
            for sp in srcOutPaths do
              if !sp.pendingAddr then
                cur := roRecordOutParam ctx cur dp.paramIdx dp.segs sp.paramIdx sp.segs isLt64
            cur := roRecordSubOutTaintSegs ctx cur dp.paramIdx dp.segs subRo subP subPAs
  for i in sum.derefMutSiblingParams do
    if let some a := args[i]? then
      let wTgts := roDedup ((roExprAddrTargets ctx cur fnSums a).map
        (roWidenKeyToStructRoot ctx cur))
      let bad := wTgts.any (fun k =>
        ctx.roSyms.contains k || roKeyOrPrefixIsRo cur k || roKeySubfieldIsRo cur k) ||
        roKeyReachableMayBeRo ctx cur ctx.roParamReached ctx.curFn wTgts
      if bad then
        throw s!"cannot pass read-only .rodata pointer contents to mutating call '{disp}'"
      for p in (roExprParamPaths ctx cur fnSums a).toList do
        if p.segs.length == 1 || p.pendingAddr then
          cur := { cur with derefMutSiblingParams := cur.derefMutSiblingParams.insert p.paramIdx }
  for i in sum.outRoSiblingParams do
    if let some a := args[i]? then
      for tgt in roExprAddrTargets ctx cur fnSums a do
        let wt := roWidenKeyToStructRoot ctx cur tgt
        cur := { cur with roVars := cur.roVars.insert wt }
      for p in (roExprParamPaths ctx cur fnSums a).toList do
        if p.segs.length == 1 || p.pendingAddr then
          cur := { cur with outRoSiblingParams := cur.outRoSiblingParams.insert p.paramIdx }
  for (dstIdx, srcIdx, srcFlds) in sum.outParamSiblingParams do
    if let (some dstA, some srcA) := (args[dstIdx]?, args[srcIdx]?) then
      let info := roExtractFieldAliases ctx fnSums roRet cur srcA srcFlds
      for tgt in roExprAddrTargets ctx cur fnSums dstA do
        let wt := roWidenKeyToStructRoot ctx cur tgt
        cur := roApplyExtractedAliases cur wt info
      for dp in (roExprParamPaths ctx cur fnSums dstA).toList do
        if dp.segs.length == 1 || dp.pendingAddr then
          if info.srcRo then
            cur := { cur with outRoSiblingParams := cur.outRoSiblingParams.insert dp.paramIdx }
          for sp in (roExprParamPaths ctx cur fnSums srcA).toList do
            if !sp.pendingAddr then
              let op := cur.outParamSiblingParams.insert (dp.paramIdx, sp.paramIdx, srcFlds)
              cur := { cur with outParamSiblingParams := op }
  pure cur

mutual
  private partial def roCheckExprCalls (ctx : RoCheckCtx) (st : RoCheckFnState)
      (fnSums : Std.HashMap String RoFnSummary) (roRet : Std.HashSet String) (e : Expr) :
      Except String RoCheckFnState := do
    match e with
    | .cast _ sub | .unary _ sub | .field sub _ | .arrow sub _ =>
      roCheckExprCalls ctx st fnSums roRet sub
    | .binary _ l r | .index l r =>
      let st1 ← roCheckExprCalls ctx st fnSums roRet l
      roCheckExprCalls ctx st1 fnSums roRet r
    | .ternary c t el =>
      let st1 ← roCheckExprCalls ctx st fnSums roRet c
      let st2 ← roCheckExprCalls ctx st1 fnSums roRet t
      roCheckExprCalls ctx st2 fnSums roRet el
    | c@(.call _ _) | c@(.callInd _ _) =>
      let mut cur := st
      let args := match c with
        | .call _ as => as
        | .callInd callee as => callee :: as
        | _ => []
      for a in args do cur ← roCheckExprCalls ctx cur fnSums roRet a
      match c with
      | .call fn [p, v] =>
        if !roIsFnPtrVar ctx cur fn && (fn == "c0_v4f64_storeu" || fn == "c0_v8f64_storeu") then
          if roExprIsRo ctx roRet fnSums cur p then
            throw s!"cannot pass read-only .rodata pointer to mutating call '{fn}'"
          let pPFs := (roExprParamFields ctx cur fnSums p).toList
          for (pIdx, flds) in pPFs do
            cur := roMarkParamMut cur pIdx flds
          let pPaths := (roExprParamPaths ctx cur fnSums p).toList
          let vPaths := (roExprParamPaths ctx cur fnSums v).toList
          if roPathsHaveReachedOvf ctx vPaths then
            throw s!"cannot propagate read-only pointer from >={roMaxDerefDepth} dereferences"
          let vMayCarryRo := roExprIsRo ctx roRet fnSums cur v ||
            roArgMayCarryRo ctx roRet fnSums cur ctx.roParamReached ctx.curFn v
          for dp in pPaths do
            let (_, tPend, tOvf) := roPathDerefFields dp
            if !tPend && tOvf && vMayCarryRo then
              throw s!"cannot store read-only pointer through >={roMaxDerefDepth} dereferences"
          if roExprIsRo ctx roRet fnSums cur v then
            for tgt in roExprAddrTargets ctx cur fnSums p do
              cur := { cur with roVars := cur.roVars.insert tgt }
            for dp in pPaths do
              let (tSegs, tPend, tOvf) := roPathDerefFields dp
              if !tPend && !tOvf && tSegs.length ≥ 2 then
                cur := roRecordOutRo cur dp.paramIdx tSegs
          for sp in vPaths do
            if !sp.pendingAddr then
              for dp in pPaths do
                let (tSegs, tPend, tOvf) := roPathDerefFields dp
                if !tPend && !tOvf && tSegs.length ≥ 2 then
                  cur := roRecordOutParam ctx cur dp.paramIdx tSegs sp.paramIdx sp.segs
          return cur
      | _ => pure ()
      let cSig? := roCallCallerSig? ctx cur c
      for (disp, tgt, rArgs) in roCalleeTargetsWithDisp ctx cur c do
        for (a, aIdx) in rArgs.zipIdx do
          let carryRo := roArgMayCarryRo ctx roRet fnSums cur ctx.roParamReached ctx.curFn a
          let carryDerefRo := roArgDerefMayCarryRo ctx roRet fnSums cur
            ctx.roParamReached ctx.roDerefParamReached ctx.curFn a
          if carryRo || carryDerefRo then
            let tgtIdxs : List Nat := match cSig?, ctx.fnSigs.get? tgt with
              | some (_, cPs), some (_, tPs) =>
                if cPs == tPs then [aIdx]
                else roAbiOverlappingCalleeParams ctx.layout cPs tPs aIdx
              | _, _ => [aIdx]
            for j in tgtIdxs do
              if carryRo && !ctx.roParamReached.contains (tgt, j) then
                cur := { cur with newReached := cur.newReached.insert (tgt, j) }
              if carryDerefRo && !ctx.roDerefParamReached.contains (tgt, j) then
                cur := { cur with newDerefReached := cur.newDerefReached.insert (tgt, j) }
        cur ← roApplyCalleeSummary ctx cur fnSums roRet disp rArgs
          (roEffectiveFnSum ctx cur fnSums c tgt)
      pure cur
    | _ => pure st

  private partial def roCheckLValCalls (ctx : RoCheckCtx) (st : RoCheckFnState)
      (fnSums : Std.HashMap String RoFnSummary) (roRet : Std.HashSet String) :
      LVal → Except String RoCheckFnState
    | .var _ => pure st
    | .deref ptr | .arrow ptr _ => roCheckExprCalls ctx st fnSums roRet ptr
    | .index arr idx => do
      let st1 ← roCheckExprCalls ctx st fnSums roRet arr
      roCheckExprCalls ctx st1 fnSums roRet idx
    | .dot base _ => roCheckLValCalls ctx st fnSums roRet base
end

private def roCheckStoreThroughLVal (ctx : RoCheckCtx) (st0 : RoCheckFnState)
    (fnSums : Std.HashMap String RoFnSummary) (roRet : Std.HashSet String)
    (lv : LVal) (rhs? : Option Expr) : Except String RoCheckFnState := do
  let mut cur := st0
  let rhsIsRo := rhs?.any (roExprIsRo ctx roRet fnSums cur)
  if let some ptrE := roLValStorePtr? ctx cur lv then
    let widenLv := roLValHasNonZeroPtrIndex ctx cur lv
    if roExprIsRo ctx roRet fnSums cur ptrE then
      throw "cannot write through read-only .rodata pointer"
    let steps := roLValFieldSteps ctx cur lv
    let flds := steps.map Prod.fst
    let ptrPFs := (roExprParamFields ctx cur fnSums ptrE).toList
    for (pIdx, pFlds) in ptrPFs do
      cur := roMarkParamMut cur pIdx (roAppendFldsNoCycle pFlds flds)
    let ptrPaths := (roExprParamPaths ctx cur fnSums ptrE).toList
    for p in ptrPaths do
      let effLen := (if p.pendingAddr then p.segs.dropLast else p.segs).length
      if effLen ≥ 2 then
        cur := roRecordMutPath cur p
      if p.widenSibling && (effLen ≥ 2 || (effLen == 1 && !widenLv)) then
        cur := { cur with derefMutSiblingParams := cur.derefMutSiblingParams.insert p.paramIdx }
    if ptrPaths.isEmpty then
      for (pIdx, pFlds) in (roExprParamDerefFields ctx cur fnSums ptrE).toList do
        let dm := cur.derefMutFields.insert (pIdx, roAppendFldsNoCycle pFlds flds)
        cur := { cur with derefMutFields := dm }
    let rawTgts := roExprAddrTargets ctx cur fnSums ptrE
    let lvIdx? := roLValSingleIndex? lv
    let tgts := if widenLv then
      roDedup (rawTgts.map (roWidenKeyToStructRoot ctx cur · lvIdx?))
    else rawTgts
    let rhsPaths := match rhs? with
      | some rhs => (roExprParamPaths ctx cur fnSums rhs).toList
      | none => []
    let (rhsSubRo, rhsSubP, rhsSubA) := match rhs? with
      | some rhs =>
        if roExprIsStructVal ctx cur rhs then roCollectStructExprTaint ctx roRet fnSums cur rhs
        else ([], [], [])
      | none => ([], [], [])
    let rhsAllPaths := match rhs? with
      | some rhs => roExprAllParamPaths ctx cur fnSums rhs
      | none => []
    if roPathsHaveReachedOvf ctx rhsAllPaths then
      throw s!"cannot propagate read-only pointer from >={roMaxDerefDepth} levels of indirection"
    let rhsMayCarryRo := rhs?.any fun rhs =>
      rhsIsRo || !rhsSubRo.isEmpty || roPathsHaveReached ctx rhsPaths ||
      rhsSubP.any (fun (_, cSrc, _) => ctx.roParamReached.contains (ctx.curFn, cSrc)) ||
      rhsSubA.any (fun (_, p) => ctx.roParamReached.contains (ctx.curFn, p.paramIdx)) ||
      roArgMayCarryRo ctx roRet fnSums cur ctx.roParamReached ctx.curFn rhs
    for p in ptrPaths do
      let (_, tPend, tOvf) := roPathDerefFields p flds
      if !tPend && tOvf then
        if rhsIsRo then
          throw s!"cannot store read-only .rodata pointer through >={roMaxDerefDepth} dereferences"
        if ctx.roParamReached.contains (ctx.curFn, p.paramIdx) then
          throw s!"cannot write through >={roMaxDerefDepth} derefs on potentially read-only param"
        if rhsMayCarryRo then
          throw s!"cannot store potentially read-only pointer through >={roMaxDerefDepth} derefs"
    let anyPtrPun := tgts.any (roPtrTargetTypeMismatch ctx cur ptrE)
    if rhsIsRo then
      for v in tgts do
        let dstK :=
          if steps.isEmpty || widenLv || roPtrTargetTypeMismatch ctx cur ptrE v then v
          else roAppendLValSuffix ctx cur.varTys v steps
        cur := { cur with roVars := cur.roVars.insert dstK }
      for p in ptrPaths do
        let (tSegs, tPend, tOvf) := roPathDerefFields p flds
        if !tPend && !tOvf && tSegs.length ≥ 2 then
          let tSegs' := if anyPtrPun && !flds.isEmpty then tSegs.dropLast ++ [[]] else tSegs
          cur := roRecordOutRo cur p.paramIdx tSegs'
          if tSegs.length == 2 && (widenLv || p.widenSibling) then
            cur := { cur with outRoSiblingParams := cur.outRoSiblingParams.insert p.paramIdx }
    if let some rhs := rhs? then
      let rhsLt64 := roExprIsIntLt64 ctx cur rhs
      for v in tgts do
        let dstK :=
          if steps.isEmpty || widenLv || roPtrTargetTypeMismatch ctx cur ptrE v then v
          else roAppendLValSuffix ctx cur.varTys v steps
        cur := roApplyStoreAliases ctx cur fnSums roRet dstK rhs
      for p in ptrPaths do
        let (tSegs, tPend, tOvf) := roPathDerefFields p flds
        if !tPend && !tOvf && tSegs.length ≥ 2 then
          let tSegs' := if anyPtrPun && !flds.isEmpty then tSegs.dropLast ++ [[]] else tSegs
          for sp in rhsPaths do
            if !sp.pendingAddr then
              cur := roRecordOutParam ctx cur p.paramIdx tSegs' sp.paramIdx sp.segs rhsLt64
              if tSegs.length == 2 && (widenLv || p.widenSibling) then
                let op := cur.outParamSiblingParams.insert
                  (p.paramIdx, sp.paramIdx, sp.segs.headD [])
                cur := { cur with outParamSiblingParams := op }
          cur := roRecordSubOutTaintSegs ctx cur p.paramIdx tSegs' rhsSubRo rhsSubP rhsSubA
  else if let some key := roFieldKeyOfLVal ctx cur lv then
    if ctx.roSyms.contains key || (roLValRootVar lv).any ctx.roSyms.contains then
      throw s!"cannot write to read-only constant .rodata object '{key}'"
    if let some rhs := rhs? then
      cur := roApplyStoreAliases ctx cur fnSums roRet key rhs
  else if let some key := roLValFallbackKey? ctx cur lv then
    if ctx.roSyms.contains key || (roLValRootVar lv).any ctx.roSyms.contains then
      throw s!"cannot write to read-only constant .rodata object '{key}'"
    if let some rhs := rhs? then
      cur := roApplyStoreAliases ctx cur fnSums roRet key rhs
  pure cur

private def roCheckCallStmtTargets (ctx : RoCheckCtx) (st0 : RoCheckFnState)
    (fnSums : Std.HashMap String RoFnSummary) (roRet : Std.HashSet String)
    (lhs : List CallTarget) (callExpr : Expr) : Except String RoCheckFnState := do
  let mut cur ← roCheckExprCalls ctx st0 fnSums roRet callExpr
  for tgt in lhs do
    match tgt with
    | .decl ty nm =>
      cur := { cur with varTys := cur.varTys.insert nm ty }
      cur := roApplyStoreAliases ctx cur fnSums roRet nm callExpr
    | .lval lv =>
      cur ← roCheckLValCalls ctx cur fnSums roRet lv
      cur ← roCheckStoreThroughLVal ctx cur fnSums roRet lv (some callExpr)
    | .discard => pure ()
  pure cur

private partial def roWalkStmts (ctx : RoCheckCtx) (st0 : RoCheckFnState)
    (fnSums : Std.HashMap String RoFnSummary) (roRet : Std.HashSet String) (ss : List Stmt) :
    Except String RoCheckFnState := do
  let mut cur := st0
  for s in ss do
    match s with
    | .empty | .breakStmt | .continueStmt | .gotoStmt _ | .staticAssertStmt _ _ => pure ()
    | .block bs => cur ← roWalkStmts ctx cur fnSums roRet bs
    | .labelStmt _ inner => cur ← roWalkStmts ctx cur fnSums roRet [inner]
    | .decl ty nm init =>
      cur := { cur with varTys := cur.varTys.insert nm ty }
      if let .expr e := init then
        cur ← roCheckExprCalls ctx cur fnSums roRet e
        cur ← roCheckStoreThroughLVal ctx cur fnSums roRet (.var nm) (some e)
    | .assign lv _ rhs =>
      cur ← roCheckLValCalls ctx cur fnSums roRet lv
      cur ← roCheckExprCalls ctx cur fnSums roRet rhs
      cur ← roCheckStoreThroughLVal ctx cur fnSums roRet lv (some rhs)
    | .incDec lv _ =>
      cur ← roCheckLValCalls ctx cur fnSums roRet lv
      cur ← roCheckStoreThroughLVal ctx cur fnSums roRet lv none
    | .callStmt lhs fn args =>
      let ce := if roIsFnPtrVar ctx cur fn then .callInd (.var fn) args else .call fn args
      cur ← roCheckCallStmtTargets ctx cur fnSums roRet lhs ce
    | .callIndStmt lhs callee args =>
      cur ← roCheckCallStmtTargets ctx cur fnSums roRet lhs (.callInd callee args)
    | .ifStmt c t e? =>
      cur ← roCheckExprCalls ctx cur fnSums roRet c
      cur ← roWalkStmts ctx cur fnSums roRet [t]
      if let some el := e? then cur ← roWalkStmts ctx cur fnSums roRet [el]
    | .whileStmt c b | .doWhileStmt b c =>
      cur ← roCheckExprCalls ctx cur fnSums roRet c
      cur ← roWalkStmts ctx cur fnSums roRet [b]
    | .forStmt i? c? stp? b =>
      if let some i := i? then cur ← roWalkStmts ctx cur fnSums roRet [i]
      if let some c := c? then cur ← roCheckExprCalls ctx cur fnSums roRet c
      if let some stp := stp? then cur ← roWalkStmts ctx cur fnSums roRet [stp]
      cur ← roWalkStmts ctx cur fnSums roRet [b]
    | .switchStmt sc arms =>
      cur ← roCheckExprCalls ctx cur fnSums roRet sc
      for arm in arms do cur ← roWalkStmts ctx cur fnSums roRet arm.body
    | .retStmt vs =>
      for v in vs do
        cur ← roCheckExprCalls ctx cur fnSums roRet v
        if roPathsHaveReachedOvf ctx (roExprAllParamPaths ctx cur fnSums v) then
          throw s!"cannot return read-only pointer from >={roMaxDerefDepth} levels of indirection"
        if roExprIsRo ctx roRet fnSums cur v then
          cur := { cur with retRo := true }
        let pfs := roExprParamFields ctx cur fnSums v
        cur := { cur with retParamFields := roUnionPSet cur.retParamFields pfs }
        for rp in (roExprParamPaths ctx cur fnSums v).toList do
          if rp.segs.length ≥ 2 || rp.overflow || rp.pendingAddr then
            cur := { cur with retParamPaths := cur.retParamPaths.insert rp }
        if roExprIsStructVal ctx cur v then
          let (subRo, subP, subA) := roCollectStructExprTaint ctx roRet fnSums cur v
          for rf in subRo do
            if rf.isEmpty then
              cur := { cur with retRo := true }
            else
              cur := { cur with retRoFields := cur.retRoFields.insert rf }
          for (rf, srcIdx, srcFlds) in subP do
            if rf.isEmpty then
              cur := { cur with retParamFields := cur.retParamFields.insert (srcIdx, srcFlds) }
            else
              let rfp := cur.retFieldParamFields.insert (rf, srcIdx, srcFlds)
              cur := { cur with retFieldParamFields := rfp }
          for (rf, rp) in subA do
            if rf.isEmpty then
              cur := { cur with retParamPaths := cur.retParamPaths.insert rp }
            else
              let rfp := cur.retFieldParamPaths.insert (rf, rp)
              cur := { cur with retFieldParamPaths := rfp }
    | .assumeStmt c | .checkStmt c _ | .assertStmt c _ =>
      cur ← roCheckExprCalls ctx cur fnSums roRet c
  pure cur

private def roStateMeasure (st : RoCheckFnState) : Nat :=
  st.roVars.size + st.mutFields.size + st.derefMutFields.size + st.derefMutSegs.size +
  st.derefMutSiblingParams.size + st.retRoFields.size + st.retParamFields.size +
  st.retFieldParamFields.size + st.retParamPaths.size + st.retFieldParamPaths.size +
  st.outRoFields.size + st.outParamFields.size + st.outRoSiblingParams.size +
  st.outParamSiblingParams.size + st.derefOutRoFields.size + st.derefOutParamFields.size +
  st.addrOfLocal.fold (fun a _ s => a + s.size) 0 +
  st.paramAliases.fold (fun a _ s => a + s.size) 0 +
  st.paramFieldAliases.fold (fun a _ s => a + s.size) 0 +
  st.paramDerefFields.fold (fun a _ s => a + s.size) 0 +
  st.paramAccessPaths.fold (fun a _ s => a + s.size) 0

private def roSummaryOfState (st : RoCheckFnState) : RoFnSummary := {
  mutFlags := st.mutFlags.toList
  mutFields := st.mutFields.toList
  derefMutFields := st.derefMutFields.toList
  derefMutSegs := st.derefMutSegs.toList
  derefMutSiblingParams := st.derefMutSiblingParams.toList
  retRo := st.retRo
  retRoFields := st.retRoFields.toList
  retParamFields := st.retParamFields.toList
  retFieldParamFields := st.retFieldParamFields.toList
  retParamPaths := st.retParamPaths.toList
  retFieldParamPaths := st.retFieldParamPaths.toList
  outRoFields := st.outRoFields.toList
  outParamFields := st.outParamFields.toList
  outRoSiblingParams := st.outRoSiblingParams.toList
  outParamSiblingParams := st.outParamSiblingParams.toList
  derefOutRoFields := st.derefOutRoFields.toList
  derefOutParamFields := st.derefOutParamFields.toList
}

private def roSumSize (s : RoFnSummary) : Nat :=
  s.mutFields.length + s.derefMutFields.length + s.derefMutSegs.length +
  s.derefMutSiblingParams.length + s.retRoFields.length + s.retParamFields.length +
  s.retFieldParamFields.length + s.retParamPaths.length + s.retFieldParamPaths.length +
  s.outRoFields.length + s.outParamFields.length + s.outRoSiblingParams.length +
  s.outParamSiblingParams.length + s.derefOutRoFields.length + s.derefOutParamFields.length +
  (if s.retRo then 1 else 0)

private partial def roExprDirectCallees (ctx : RoCheckCtx) (fnVars : Std.HashSet String) :
    Expr → List String
  | .cast _ s | .unary _ s | .field s _ | .arrow s _ => roExprDirectCallees ctx fnVars s
  | .binary _ l r | .index l r =>
    roExprDirectCallees ctx fnVars l ++ roExprDirectCallees ctx fnVars r
  | .ternary c t e =>
    roExprDirectCallees ctx fnVars c ++ roExprDirectCallees ctx fnVars t ++
      roExprDirectCallees ctx fnVars e
  | .call fn args =>
    let sub := args.flatMap (roExprDirectCallees ctx fnVars)
    let here :=
      if fnVars.contains fn then ctx.addrTaken.toList
      else if let some tblNm := parseCallTableCallee? fn then
        match ctx.callTableMap.get? tblNm with | some ct => ct.tbl.targets | none => []
      else [fn]
    here ++ sub
  | .callInd callee args =>
    let sub := roExprDirectCallees ctx fnVars callee ++
      args.flatMap (roExprDirectCallees ctx fnVars)
    let here := match callee with
      | .index (.var tblNm) _ =>
        if !fnVars.contains tblNm then
          match ctx.callTableMap.get? tblNm with | some ct => ct.tbl.targets | none => []
        else ctx.addrTaken.toList
      | _ => ctx.addrTaken.toList
    here ++ sub
  | _ => []

private partial def roLValCallees (ctx : RoCheckCtx) (fnVars : Std.HashSet String) :
    LVal → List String
  | .var _ => []
  | .deref p | .arrow p _ => roExprDirectCallees ctx fnVars p
  | .index a i =>
    roExprDirectCallees ctx fnVars a ++ roExprDirectCallees ctx fnVars i
  | .dot b _ => roLValCallees ctx fnVars b

private partial def roCollectStmtVarNames (ss : List Stmt) (acc : Std.HashSet String) :
    Std.HashSet String :=
  ss.foldl (fun a s =>
    match s with
    | .decl _ nm _ => a.insert nm
    | .callStmt lhs _ _ | .callIndStmt lhs _ _ =>
      lhs.foldl (fun a' t => match t with | .decl _ nm => a'.insert nm | _ => a') a
    | .block bs => roCollectStmtVarNames bs a
    | .labelStmt _ inner => roCollectStmtVarNames [inner] a
    | .ifStmt _ t e? =>
      let a1 := roCollectStmtVarNames [t] a
      match e? with | some el => roCollectStmtVarNames [el] a1 | none => a1
    | .whileStmt _ b | .doWhileStmt b _ => roCollectStmtVarNames [b] a
    | .forStmt i? _ stp? b =>
      let a1 := match i? with | some i => roCollectStmtVarNames [i] a | none => a
      let a2 := match stp? with | some stp => roCollectStmtVarNames [stp] a1 | none => a1
      roCollectStmtVarNames [b] a2
    | .switchStmt _ arms =>
      arms.foldl (fun a' arm => roCollectStmtVarNames arm.body a') a
    | _ => a) acc

private partial def roCollectStmtsCallees (ctx : RoCheckCtx) (fnVars : Std.HashSet String)
    (ss : List Stmt) : List String :=
  ss.flatMap fun s =>
    match s with
    | .decl _ _ (.expr e) => roExprDirectCallees ctx fnVars e
    | .assign lv _ rhs =>
      roLValCallees ctx fnVars lv ++ roExprDirectCallees ctx fnVars rhs
    | .incDec lv _ => roLValCallees ctx fnVars lv
    | .callStmt lhs fn args =>
      let ce := if fnVars.contains fn then .callInd (.var fn) args else .call fn args
      let lcs := lhs.flatMap fun t =>
        match t with | .lval lv => roLValCallees ctx fnVars lv | _ => []
      roExprDirectCallees ctx fnVars ce ++ lcs
    | .callIndStmt lhs callee args =>
      let lcs := lhs.flatMap fun t =>
        match t with | .lval lv => roLValCallees ctx fnVars lv | _ => []
      roExprDirectCallees ctx fnVars (.callInd callee args) ++ lcs
    | .block bs => roCollectStmtsCallees ctx fnVars bs
    | .labelStmt _ inner => roCollectStmtsCallees ctx fnVars [inner]
    | .ifStmt c t e? =>
      roExprDirectCallees ctx fnVars c ++ roCollectStmtsCallees ctx fnVars [t] ++
        (match e? with | some el => roCollectStmtsCallees ctx fnVars [el] | none => [])
    | .whileStmt c b | .doWhileStmt b c =>
      roExprDirectCallees ctx fnVars c ++ roCollectStmtsCallees ctx fnVars [b]
    | .forStmt i? c? stp? b =>
      (match i? with | some i => roCollectStmtsCallees ctx fnVars [i] | none => []) ++
      (match c? with | some c => roExprDirectCallees ctx fnVars c | none => []) ++
      (match stp? with | some stp => roCollectStmtsCallees ctx fnVars [stp] | none => []) ++
      roCollectStmtsCallees ctx fnVars [b]
    | .switchStmt sc arms =>
      roExprDirectCallees ctx fnVars sc ++
        arms.flatMap (fun arm => roCollectStmtsCallees ctx fnVars arm.body)
    | .retStmt vs => vs.flatMap (roExprDirectCallees ctx fnVars)
    | .assumeStmt c | .checkStmt c _ | .assertStmt c _ =>
      roExprDirectCallees ctx fnVars c
    | _ => []

public section

/-- Whole-TU pre-lowering flow-insensitive `.rodata` write-protection pass. Returns the converged
`RoUnitSummary` (`fnMutatedParams`, `roRetFns`, and per-function field/out-param/passthrough
summaries) for downstream lowering. -/
def checkRoWritesInUnit (layout : LayoutEnv) (allFns : List FnDef)
    (roSyms : Std.HashSet String) (roSymTys : Std.HashMap String C0Type)
    (addrTaken : Std.HashSet String)
    (callTableMap : Std.HashMap String ResolvedCallTable) :
    Except String RoUnitSummary := do
  if roSyms.isEmpty then
    return {}
  let mut fnMut : Std.HashMap String (List Bool) := {}
  let mut fnSums : Std.HashMap String RoFnSummary := {}
  let mut roRet : Std.HashSet String := {}
  for fd in allFns do
    let m0 := List.replicate fd.params.length false
    fnMut := fnMut.insert fd.name m0
    fnSums := fnSums.insert fd.name { mutFlags := m0 }
  let fnArity : Std.HashMap String Nat :=
    allFns.foldl (fun m fd => m.insert fd.name fd.params.length) {}
  let fnSigs : Std.HashMap String (C0Type × List C0Type) :=
    allFns.foldl (fun m fd =>
      match roResolveSig layout fd.retTy (fd.params.map Prod.fst) with
      | some sig => m.insert fd.name sig
      | none => m) {}
  let fnParamAbi : Std.HashMap String (List Ty) :=
    allFns.foldl (fun m fd =>
      match fd.params.flatMapM (fun (t, _) => (lowerParamTys layout t).toOption) with
      | some abi => m.insert fd.name abi
      | none => m) {}
  let ctxBase : RoCheckCtx := {
    layout, roSyms, roSymTys, addrTaken, callTableMap, fnArity, fnSigs, fnParamAbi
  }
  let mut callersOf : Std.HashMap String (List String) := {}
  let roKeys := roSymTys.fold (fun s k _ => s.insert k) {}
  for fd in allFns do
    let v0 := fd.params.foldl (fun s (_, nm) => s.insert nm) roKeys
    let fnVars := roCollectStmtVarNames fd.body v0
    for callee in roDedup (roCollectStmtsCallees ctxBase fnVars fd.body) do
      let prev := callersOf.getD callee []
      if !prev.contains fd.name then
        callersOf := callersOf.insert callee (fd.name :: prev)
  let fnIdxMap : Std.HashMap String Nat :=
    allFns.zipIdx.foldl (fun m (fd, i) => m.insert fd.name i) {}
  let mut dirty : Std.HashSet String := allFns.foldl (fun s fd => s.insert fd.name) {}
  let mut roParamReached : Std.HashSet (String × Nat) := {}
  let mut roDerefParamReached : Std.HashSet (String × Nat) := {}
  let maxRounds := 4 * allFns.length + 16
  for _ in [:maxRounds] do
    let mut nextDirty : Std.HashSet String := {}
    for (fd, curIdx) in allFns.zipIdx do
      if dirty.contains fd.name then
        let ctx : RoCheckCtx := {
          ctxBase with curFn := fd.name, roParamReached, roDerefParamReached
        }
        let prevSum := fnSums.getD fd.name {}
        let mut st : RoCheckFnState := {
          mutFlags := prevSum.mutFlags.toArray
          mutFields := prevSum.mutFields.foldl (fun s x => s.insert x) {}
          derefMutFields := prevSum.derefMutFields.foldl (fun s x => s.insert x) {}
          derefMutSegs := prevSum.derefMutSegs.foldl (fun s x => s.insert x) {}
          derefMutSiblingParams := prevSum.derefMutSiblingParams.foldl (fun s x => s.insert x) {}
          retRo := prevSum.retRo
          retRoFields := prevSum.retRoFields.foldl (fun s x => s.insert x) {}
          retParamFields := prevSum.retParamFields.foldl (fun s x => s.insert x) {}
          retFieldParamFields := prevSum.retFieldParamFields.foldl (fun s x => s.insert x) {}
          retParamPaths := prevSum.retParamPaths.foldl (fun s x => s.insert x) {}
          retFieldParamPaths := prevSum.retFieldParamPaths.foldl (fun s x => s.insert x) {}
          outRoFields := prevSum.outRoFields.foldl (fun s x => s.insert x) {}
          outParamFields := prevSum.outParamFields.foldl (fun s x => s.insert x) {}
          outRoSiblingParams := prevSum.outRoSiblingParams.foldl (fun s x => s.insert x) {}
          outParamSiblingParams := prevSum.outParamSiblingParams.foldl (fun s x => s.insert x) {}
          derefOutRoFields := prevSum.derefOutRoFields.foldl (fun s x => s.insert x) {}
          derefOutParamFields := prevSum.derefOutParamFields.foldl (fun s x => s.insert x) {}
        }
        for ((pty, pnm), idx) in fd.params.zipIdx do
          st := {
            st with
            varTys := st.varTys.insert pnm pty
            paramAliases := st.paramAliases.insert pnm (({} : Std.HashSet Nat).insert idx)
            paramFieldAliases :=
              let s0 : Std.HashSet (Nat × List String) := {}
              st.paramFieldAliases.insert pnm (s0.insert (idx, []))
            paramAccessPaths :=
              let s0 : Std.HashSet RoParamPath := {}
              st.paramAccessPaths.insert pnm (s0.insert { paramIdx := idx, segs := [[]] })
          }
        let mut converged := false
        let mut iter := 0
        let mut maxInner := max 64 (fd.params.length + st.varTys.size * 4 + 16)
        while iter < maxInner do
          let prevM := roStateMeasure st
          let prevMut := st.mutFlags
          let prevRet := st.retRo
          st ← roWalkStmts ctx st fnSums roRet fd.body
          if iter == 0 then
            maxInner := max 64 (fd.params.length + st.varTys.size * 4 + 16)
          if roStateMeasure st == prevM && st.mutFlags == prevMut && st.retRo == prevRet then
            converged := true
            break
          iter := iter + 1
        if !converged then
          throw <|
            s!"rodata write-check intra-function fixpoint did not converge in '{fd.name}' " ++
            s!"within {maxInner} iterations"
        for (tgt, aIdx) in st.newReached.toList do
          if !roParamReached.contains (tgt, aIdx) then
            roParamReached := roParamReached.insert (tgt, aIdx)
            if fnIdxMap.contains tgt then
              if fnIdxMap.getD tgt 0 ≤ curIdx then
                nextDirty := nextDirty.insert tgt
              else
                dirty := dirty.insert tgt
        for (tgt, aIdx) in st.newDerefReached.toList do
          if !roDerefParamReached.contains (tgt, aIdx) then
            roDerefParamReached := roDerefParamReached.insert (tgt, aIdx)
            if fnIdxMap.contains tgt then
              if fnIdxMap.getD tgt 0 ≤ curIdx then
                nextDirty := nextDirty.insert tgt
              else
                dirty := dirty.insert tgt
        let newSum := roSummaryOfState st
        let mut fnChanged := false
        if newSum.mutFlags != prevSum.mutFlags || newSum.retRo != prevSum.retRo ||
            roSumSize newSum != roSumSize prevSum then
          fnSums := fnSums.insert fd.name newSum
          fnMut := fnMut.insert fd.name newSum.mutFlags
          fnChanged := true
        if st.retRo && !roRet.contains fd.name then
          roRet := roRet.insert fd.name
          fnChanged := true
        if fnChanged then
          for caller in callersOf.getD fd.name [] do
            if fnIdxMap.contains caller then
              if fnIdxMap.getD caller 0 ≤ curIdx then
                nextDirty := nextDirty.insert caller
              else
                dirty := dirty.insert caller
    dirty := nextDirty
    if dirty.isEmpty then break
  if !dirty.isEmpty then
    throw s!"rodata write-check fixpoint did not converge within {maxRounds} rounds"
  pure { fnMutatedParams := fnMut, roRetFns := roRet, fnSummaries := fnSums }

end

end LeanQbe.T.Frontend.C0
