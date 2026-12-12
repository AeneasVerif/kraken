module

public import LeanQbe.T.ZeroPeelUnroll2Lemmas0a
import LeanQbe.T.OptUtilLemmas
import LeanQbe.T.OpsLemmas

/-!
# Soundness Helpers for `LeanQbe.T.ZeroPeelUnroll2` (Part 0: Wrapper WF & `CallsOk`)

Proves syntactic well-scopedness (`wfCheck`) and static call-closure (`callsOkTF`) preservation
for `unrollScan4Single`, `unrollPrefixSum4Single`, and `unrollCounted2Single`, re-exporting
shared context, `Sym2`, and matcher WF helpers from `ZeroPeelUnroll2Lemmas0a`.
-/

set_option autoImplicit false

namespace LeanQbe.T

open TFlatShiftKit
open ZeroPeel

namespace ZeroPeelUnroll2

/-! ## Section 4: Factored Wrapper WF -/

private theorem wfCheck_countedWrapperEntry {rs : List Ty} {GOuter : List Ty}
    {DOuter : List (List Ty)} {w : Nat} {tAcc : Ty} {ivIsSecond isLt : Bool}
    {initArgs : Tup (Arg K) (pairSig w tAcc ivIsSecond)} {bnd : Arg K (.bits w)}
    {body wideSetup : TFlat rs} {u : Nat}
    (hBody : body.wfCheck (pushTypes (pairSig w tAcc ivIsSecond) GOuter)
      (pairSig w tAcc ivIsSecond :: DOuter) = true)
    (hInit : checkArgs GOuter initArgs = true)
    (hBnd : checkArg GOuter (.bits w) bnd = true)
    (hWide : wideSetup.wfCheck ([.bits w, .bool, .bits w, .bool] ++ GOuter)
      (pairSig w tAcc ivIsSecond :: pairSig w tAcc ivIsSecond :: DOuter) = true) :
    (mkDoWhileTail2 w tAcc ivIsSecond isLt bnd body
      (.let_ (op2 (.cmp (if isLt then .ult else .ule) (.bits w) .bool rfl)
          (getPairIv w tAcc ivIsSecond initArgs) bnd)
        (.jnz (.var 0)
          (.let_ (op2 (.sub (.bits w)) (tArgShift 1 bnd)
              (tArgShift 1 (getPairIv w tAcc ivIsSecond initArgs)))
            (.let_ (op2 (.cmp .uge (.bits w) .bool rfl) (.var 0) (.imm (BitVec.ofNat w u)))
              (.jnz (.var 0)
                (.let_ (op2 (.sub (.bits w)) (tArgShift 3 bnd) (.imm (BitVec.ofNat w u)))
                  wideSetup)
                (.jump (ts := pairSig w tAcc ivIsSecond) 0 (shiftTupAbove 0 3 initArgs)))))
          (.jump (ts := pairSig w tAcc ivIsSecond) 1 (shiftTupAbove 0 1 initArgs))))).wfCheck
      GOuter DOuter = true := by
  refine wfCheck_mkDoWhileTail2 hBody hBnd ?_
  have hInitIv := checkArg_getPairIv w tAcc ivIsSecond hInit
  simp only [wfCheck_let_eq, wfCheck_jnz_eq, pushTypes, Bool.and_eq_true]
  dsimp only [op2, checkArgs]; simp only [Bool.and_true, Bool.and_eq_true]
  exact ⟨⟨hInitIv, hBnd⟩, ⟨rfl,
    ⟨checkArg_tArgShift_pre [.bool] GOuter bnd hBnd,
      checkArg_tArgShift_pre [.bool] GOuter _ hInitIv⟩,
    ⟨checkArg_var0 _ _, rfl⟩,
    ⟨rfl, ⟨checkArg_tArgShift_pre [.bool, .bits w, .bool] GOuter bnd hBnd, rfl⟩, hWide⟩,
    checkJumpPair rfl (checkArgs_shiftTupAbove_pre [.bool, .bits w, .bool] GOuter initArgs hInit)⟩,
    checkJumpPair rfl (checkArgs_shiftTupAbove_pre [.bool] GOuter initArgs hInit)⟩

private theorem checkArg_pairIvIdx_off (w : Nat) (tAcc : Ty) (ivIsSecond : Bool)
    (GLocal GRest : List Ty) (idx : Nat) (h : idx = GLocal.length + pairIvIdx 0 ivIsSecond) :
    checkArg (GLocal ++ pushTypes (pairSig w tAcc ivIsSecond) GRest) (.bits w) (.var idx) =
      true := by
  have hEq : idx = pairIvIdx GLocal.length ivIsSecond := by
    cases ivIsSecond <;> simp [pairIvIdx] at h ⊢ <;> omega
  rw [hEq]; exact checkArg_pairIvIdx w tAcc ivIsSecond GLocal GRest

private theorem checkArg_pairAccIdx_off (w : Nat) (tAcc : Ty) (ivIsSecond : Bool)
    (GLocal GRest : List Ty) (idx : Nat) (h : idx = GLocal.length + pairAccIdx 0 ivIsSecond) :
    checkArg (GLocal ++ pushTypes (pairSig w tAcc ivIsSecond) GRest) tAcc (.var idx) =
      true := by
  have hEq : idx = pairAccIdx GLocal.length ivIsSecond := by
    cases ivIsSecond <;> simp [pairAccIdx] at h ⊢ <;> omega
  rw [hEq]; exact checkArg_pairAccIdx w tAcc ivIsSecond GLocal GRest

private theorem checkArg_tArgShift_pair (w : Nat) (tAcc : Ty) (ivIsSecond : Bool)
    (GLocal GMid GOuter : List Ty) {t : Ty} {n : Nat} (a : Arg K t)
    (hn : n = GLocal.length + 2 + GMid.length) (ha : checkArg GOuter t a = true) :
    checkArg (GLocal ++ pushTypes (pairSig w tAcc ivIsSecond) (GMid ++ GOuter)) t
      (tArgShift n a) = true := by
  have hPre : GLocal ++ pushTypes (pairSig w tAcc ivIsSecond) (GMid ++ GOuter) =
      (GLocal ++ pushTypes (pairSig w tAcc ivIsSecond) GMid) ++ GOuter := by
    cases ivIsSecond <;> simp [pairSig, pushTypes, List.append_assoc]
  have hLen : (GLocal ++ pushTypes (pairSig w tAcc ivIsSecond) GMid).length = n := by
    cases ivIsSecond <;> simp [pairSig, pushTypes] <;> omega
  rw [hPre, ← hLen]; exact checkArg_tArgShift_pre _ GOuter a ha

private theorem wfCheck_hoistBaseWideLoop4 {rs : List Ty} {GOuter : List Ty}
    {DOuter : List (List Ty)} {w : Nat} {tAcc : Ty} {ivIsSecond isLt : Bool}
    {initArgs : Tup (Arg K) (pairSig w tAcc ivIsSecond)} {bnd : Arg K (.bits w)}
    {baseArg : Arg K i64} {baseDisp : BitVec 64} {wideBody : TFlat rs}
    (hInit : checkArgs GOuter initArgs = true)
    (hBnd : checkArg GOuter (.bits w) bnd = true)
    (hBase : checkArg GOuter i64 baseArg = true)
    (hWideBody : wideBody.wfCheck
      (Ty.bool :: pushTypes (pairSig w tAcc ivIsSecond)
        ([i64, .bits w, .bool, .bits w, .bool] ++ GOuter))
      (pairSig w tAcc ivIsSecond :: pairSig w tAcc ivIsSecond ::
        pairSig w tAcc ivIsSecond :: DOuter) = true) :
    (TFlat.let_ (op2 (.add i64) (tArgShift 4 baseArg) (.imm baseDisp))
      (.group (sig := [pairSig w tAcc ivIsSecond])
        (.cons
          (.let_ (op2 (.cmp .ule (.bits w) .bool rfl) (.var (pairIvIdx 0 ivIsSecond)) (.var 3))
            (.jnz (.var 0) wideBody
              (.let_ (op2 (.cmp (if isLt then .ult else .ule) (.bits w) .bool rfl)
                  (.var (pairIvIdx 0 ivIsSecond + 1)) (tArgShift 8 bnd))
                (.jnz (.var 0)
                  (.jump (ts := pairSig w tAcc ivIsSecond) 1
                    (mkPairTup w tAcc ivIsSecond (.var (pairIvIdx 0 ivIsSecond + 2))
                      (.var (pairAccIdx 0 ivIsSecond + 2))))
                  (.jump (ts := pairSig w tAcc ivIsSecond) 2
                    (mkPairTup w tAcc ivIsSecond (.var (pairIvIdx 0 ivIsSecond + 2))
                      (.var (pairAccIdx 0 ivIsSecond + 2))))))))
          .nil)
        (.jump (ts := pairSig w tAcc ivIsSecond) 0 (shiftTupAbove 0 5 initArgs)))).wfCheck
      ([.bits w, .bool, .bits w, .bool] ++ GOuter)
      (pairSig w tAcc ivIsSecond :: pairSig w tAcc ivIsSecond :: DOuter) = true := by
  let sig := pairSig w tAcc ivIsSecond
  let G5 : List Ty := [i64, .bits w, .bool, .bits w, .bool] ++ GOuter
  rw [wfCheck_let_eq]; dsimp only [op2]; rw [checkArgs_pair_eq, Bool.and_eq_true, Bool.and_eq_true]
  refine ⟨⟨checkArg_tArgShift_pre [.bits w, .bool, .bits w, .bool] GOuter baseArg hBase, rfl⟩, ?_⟩
  rw [wfCheck_group_eq, wfCheckB_cons_nil, Bool.and_eq_true]
  refine ⟨?_, checkJumpPair rfl
    (checkArgs_shiftTupAbove_pre [i64, .bits w, .bool, .bits w, .bool] GOuter initArgs hInit)⟩
  rw [wfCheck_let_eq]; dsimp only [op2]; rw [checkArgs_pair_eq, Bool.and_eq_true, Bool.and_eq_true]
  refine ⟨⟨checkArg_pairIvIdx w tAcc ivIsSecond [] G5,
    by cases ivIsSecond <;> exact checkArg_var_of_listGet? rfl⟩, ?_⟩
  rw [wfCheck_jnz_eq, Bool.and_eq_true, Bool.and_eq_true]
  refine ⟨⟨rfl, hWideBody⟩, ?_⟩
  dsimp only [pushTypes]; rw [wfCheck_let_eq]; dsimp only [op2]
  rw [checkArgs_pair_eq, Bool.and_eq_true, Bool.and_eq_true]
  have hIv1 := checkArg_pairIvIdx_off w tAcc ivIsSecond [.bool] G5
    (pairIvIdx 0 ivIsSecond + 1) (by simp; omega)
  have hBnd8 := checkArg_tArgShift_pair w tAcc ivIsSecond [.bool]
    [i64, .bits w, .bool, .bits w, .bool] GOuter bnd rfl hBnd
  refine ⟨⟨by simpa [G5] using hIv1, by simpa [G5] using hBnd8⟩, ?_⟩
  rw [wfCheck_jnz_eq, Bool.and_eq_true, Bool.and_eq_true]
  have hIv2 := checkArg_pairIvIdx_off w tAcc ivIsSecond [.bool, .bool] G5
    (pairIvIdx 0 ivIsSecond + 2) (by simp; omega)
  have hAcc2 := checkArg_pairAccIdx_off w tAcc ivIsSecond [.bool, .bool] G5
    (pairAccIdx 0 ivIsSecond + 2) (by simp; omega)
  have hPair := checkArgs_mkPairTup w tAcc ivIsSecond
    (by simpa [G5, pushTypes] using hIv2) (by simpa [G5, pushTypes] using hAcc2)
  exact ⟨⟨rfl, checkJumpPair rfl hPair⟩, checkJumpPair rfl hPair⟩

private theorem wfCheck_load4Contig {rs : List Ty} {GRest GTail : List Ty}
    {D : List (List Ty)} {k4 : TFlat rs}
    (hk4 : k4.wfCheck (([i32, i64, i32, i64, i32, i64, i32, i64] ++ GRest) ++ GTail) D = true) :
    TFlat.wfCheck ((i64 :: GRest) ++ GTail) D
      (.load i32 (.var 0) (.let_ (op2 (.add i64) (.var 1) (.imm 4#64))
        (.load i32 (.var 0) (.let_ (op2 (.add i64) (.var 3) (.imm 8#64))
          (.load i32 (.var 0) (.let_ (op2 (.add i64) (.var 5) (.imm 12#64))
            (.load i32 (.var 0) k4))))))) = true := by
  have hAdd : ∀ {G : List Ty} {n : Nat} (c : BitVec 64), listGet? G n = some i64 →
      checkArgs G (op2 (.add i64) (.var n) (.imm c)).args = true := fun _ h => by
    delta op2; dsimp only; rw [checkArgs_pair_eq, Bool.and_eq_true]
    exact ⟨checkArg_var_of_listGet? h, rfl⟩
  simp only [List.cons_append, wfCheck_load_eq, wfCheck_let_eq, pushTypes, Bool.and_eq_true]
  exact ⟨checkArg_var0 _ _, hAdd _ rfl, checkArg_var0 _ _, hAdd _ rfl, checkArg_var0 _ _,
    hAdd _ rfl, checkArg_var0 _ _, by simpa [List.append_assoc] using hk4⟩

private theorem tArgShift_add (a b : Nat) {t : Ty} (x : Arg K t) :
    tArgShift a (tArgShift b x) = tArgShift (a + b) x := by
  cases x with
  | imm _ => rfl
  | var idx => dsimp only [K] at idx; delta tArgShift shiftArgAbove; dsimp only
               exact congrArg Arg.var (by ac_rfl)

private theorem wfCheck_mkScan4Wrapper {rs : List Ty} {GOuter : List Ty}
    {DOuter : List (List Ty)} {ivIsSecond : Bool}
    {initArgs : Tup (Arg K) (pairSig 32 .bool ivIsSecond)} {sp : Scan4Spec} {body : TFlat rs}
    (hBody : body.wfCheck (pushTypes (pairSig 32 .bool ivIsSecond) GOuter)
      (pairSig 32 .bool ivIsSecond :: DOuter) = true)
    (hInit : checkArgs GOuter initArgs = true)
    (hBnd : checkArg GOuter i32 sp.bound = true)
    (hBase : checkArg GOuter i64 sp.baseArg = true)
    (hOff : ∀ o, sp.off? = some o → checkArg GOuter i64 o = true)
    (hTgt : checkArg GOuter i32 sp.target = true) :
    (mkScan4Wrapper ivIsSecond initArgs sp body).wfCheck GOuter DOuter = true := by
  delta mkScan4Wrapper; dsimp only
  let sig := pairSig 32 .bool ivIsSecond
  let G5Pre : List Ty := [i64, i32, .bool, i32, .bool]
  let G5 : List Ty := G5Pre ++ GOuter
  let DWb : List (List Ty) := sig :: sig :: sig :: DOuter
  refine wfCheck_countedWrapperEntry (u := 4) hBody hInit hBnd
    (wfCheck_hoistBaseWideLoop4 hInit hBnd hBase ?_)
  have hCore : ∀ (GRest : List Ty),
      (let d3 := (i64 :: GRest).length + 7
       let tgt := tArgShift (d3 + 7) sp.target
       let hitBlk : TFlat rs :=
         if sp.isLt then
           .jump (ts := sig) 3
             (mkPairTup 32 .bool ivIsSecond (tArgShift (d3 + 7) sp.bound) (.imm true))
         else
           .let_ (op2 (.add i32) (.var (d3 + pairIvIdx 0 ivIsSecond)) (.imm 4#32))
             (.jump (ts := sig) 1 (mkPairTup 32 .bool ivIsSecond (.var 0) (.imm true)))
       let miss : TFlat rs :=
         .let_ (op2 (.add i32) (.var (d3 + 4 + pairIvIdx 0 ivIsSecond)) (.imm 4#32))
           (.jump (ts := sig) 1
             (mkPairTup 32 .bool ivIsSecond (.var 0) (.var (d3 + 5 + pairAccIdx 0 ivIsSecond))))
       let cmpChain : TFlat rs :=
         .let_ (op2 (.eq i32) (.var 6) tgt) (.jnz (.var 0) (.jump (ts := []) 0 ())
           (.let_ (op2 (.eq i32) (.var 5) (tArgShift 1 tgt)) (.jnz (.var 0) (.jump (ts := []) 0 ())
             (.let_ (op2 (.eq i32) (.var 4) (tArgShift 2 tgt))
               (.jnz (.var 0) (.jump (ts := []) 0 ())
                 (.let_ (op2 (.eq i32) (.var 3) (tArgShift 3 tgt))
                   (.jnz (.var 0) (.jump (ts := []) 0 ()) miss)))))))
       TFlat.wfCheck (([i32, i64, i32, i64, i32, i64, i32, i64] ++ GRest) ++ pushTypes sig G5) DWb
         (.group (sig := [[]]) (.cons hitBlk .nil) cmpChain)) = true := by
    intro GRest
    rw [wfCheck_group_eq, wfCheckB_cons_nil, Bool.and_eq_true]
    let G3 : List Ty := [i32, i64, i32, i64, i32, i64, i32, i64] ++ GRest
    have hShO : ∀ (extra : List Ty) {t : Ty} (a : Arg K t), checkArg GOuter t a = true →
        checkArg ((extra ++ G3) ++ pushTypes sig G5) t
          (tArgShift (extra.length + ((i64 :: GRest).length + 7 + 7)) a) = true :=
      fun extra _ a ha => checkArg_tArgShift_pair 32 .bool ivIsSecond (extra ++ G3) G5Pre GOuter a
        (by simp [G3, G5Pre]; omega) ha
    have hTgtWf : ∀ (extra : List Ty), checkArg (extra ++ G3 ++ pushTypes sig G5) i32
        (tArgShift extra.length (tArgShift ((i64 :: GRest).length + 7 + 7) sp.target)) = true :=
      fun extra => by rw [tArgShift_add]; simpa [List.append_assoc] using hShO extra sp.target hTgt
    constructor
    · cases sp.isLt with
      | true =>
        simp only [↓reduceIte, pushTypes]
        refine checkJumpPair rfl (checkArgs_mkPairTup 32 .bool ivIsSecond ?_ rfl)
        simpa [G3, List.append_assoc] using hShO [] sp.bound hBnd
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, pushTypes, wfCheck_let_eq]
        dsimp only [op2]; rw [checkArgs_pair_eq, Bool.and_eq_true, Bool.and_eq_true]
        have hIv3 := checkArg_pairIvIdx_off 32 .bool ivIsSecond G3 G5
          ((i64 :: GRest).length + 7 + pairIvIdx 0 ivIsSecond) (by simp [G3])
        exact ⟨⟨by simpa [G3, List.append_assoc] using hIv3, rfl⟩,
          checkJumpPair rfl (checkArgs_mkPairTup 32 .bool ivIsSecond (checkArg_var0 _ _) rfl)⟩
    · have hCmpStep : ∀ (extra : List Ty) {idx : Nat} {tgtArg : Arg K i32} {kNext : TFlat rs},
          listGet? (extra ++ (G3 ++ pushTypes sig G5)) idx = some i32 →
          checkArg (extra ++ G3 ++ pushTypes sig G5) i32 tgtArg = true →
          kNext.wfCheck ((Ty.bool :: extra) ++ (G3 ++ pushTypes sig G5)) ([] :: DWb) = true →
          TFlat.wfCheck (extra ++ (G3 ++ pushTypes sig G5)) ([] :: DWb)
            (.let_ (op2 (.eq i32) (.var idx) tgtArg)
              (.jnz (.var 0) (.jump (ts := []) 0 ()) kNext)) = true := by
        intro extra idx tgtArg kNext hIdx hTg hkN
        rw [wfCheck_let_eq]; dsimp only [op2]
        rw [checkArgs_pair_eq, Bool.and_eq_true, Bool.and_eq_true]
        refine ⟨⟨checkArg_var_of_listGet? hIdx, by simpa [List.append_assoc] using hTg⟩, ?_⟩
        rw [wfCheck_jnz_eq, Bool.and_eq_true, Bool.and_eq_true]
        exact ⟨⟨rfl, checkJumpPair rfl rfl⟩, by simpa [pushTypes, List.cons_append] using hkN⟩
      refine hCmpStep [] (idx := 6) rfl (by simpa using hShO [] sp.target hTgt)
        (hCmpStep [.bool] (idx := 5) rfl (hTgtWf [.bool])
          (hCmpStep [.bool, .bool] (idx := 4) rfl (hTgtWf [.bool, .bool])
            (hCmpStep [.bool, .bool, .bool] (idx := 3) rfl (hTgtWf [.bool, .bool, .bool]) ?_)))
      rw [wfCheck_let_eq]; dsimp only [op2, pushTypes]
      rw [checkArgs_pair_eq, Bool.and_eq_true, Bool.and_eq_true]
      have hIvM := checkArg_pairIvIdx_off 32 .bool ivIsSecond
        ([.bool, .bool, .bool, .bool] ++ G3) G5
        ((i64 :: GRest).length + 7 + 4 + pairIvIdx 0 ivIsSecond) (by simp [G3])
      have hAccM := checkArg_pairAccIdx_off 32 .bool ivIsSecond
        ([i32, .bool, .bool, .bool, .bool] ++ G3) G5
        ((i64 :: GRest).length + 7 + 5 + pairAccIdx 0 ivIsSecond) (by simp [G3])
      exact ⟨⟨by simpa [G3, List.append_assoc] using hIvM, rfl⟩,
        checkJumpPair rfl (checkArgs_mkPairTup 32 .bool ivIsSecond (checkArg_var0 _ _)
          (by simpa [G3, List.append_assoc] using hAccM))⟩
  have hIv1 := checkArg_pairIvIdx_off 32 .bool ivIsSecond [.bool] G5
    (pairIvIdx 0 ivIsSecond + 1) (by simp; omega)
  rw [wfCheck_let_eq]; dsimp only [op1]; rw [checkArgs_singleton_eq, Bool.and_eq_true]
  refine ⟨by simpa [G5, G5Pre] using hIv1, ?_⟩
  cases hOffEq : sp.off? with
  | none =>
    simp only [wfCheck_let_eq, pushTypes, Bool.and_eq_true]
    dsimp only [op2, checkArgs]; simp only [Bool.and_true, Bool.and_eq_true]
    exact ⟨⟨checkArg_var0 _ _, rfl⟩,
      ⟨by cases ivIsSecond <;> exact checkArg_var_of_listGet? rfl, checkArg_var0 _ _⟩,
      wfCheck_load4Contig (hCore [i64, i64, .bool])⟩
  | some off =>
    have hOff9 := checkArg_tArgShift_pair 32 .bool ivIsSecond [i64, .bool] G5Pre GOuter off rfl
      (hOff off hOffEq)
    simp only [wfCheck_let_eq, pushTypes, Bool.and_eq_true]
    dsimp only [op2, checkArgs]; simp only [Bool.and_true, Bool.and_eq_true]
    exact ⟨⟨checkArg_var0 _ _, by simpa [G5, G5Pre] using hOff9⟩, ⟨checkArg_var0 _ _, rfl⟩,
      ⟨by cases ivIsSecond <;> exact checkArg_var_of_listGet? rfl, checkArg_var0 _ _⟩,
      wfCheck_load4Contig (hCore [i64, i64, i64, .bool])⟩

private theorem wfCheck_mkPrefixSum4Wrapper {rs : List Ty} {GOuter : List Ty}
    {DOuter : List (List Ty)} {ivIsSecond : Bool}
    {initArgs : Tup (Arg K) (pairSig 64 i32 ivIsSecond)} {sp : PrefixSum4Spec} {body : TFlat rs}
    (hBody : body.wfCheck (pushTypes (pairSig 64 i32 ivIsSecond) GOuter)
      (pairSig 64 i32 ivIsSecond :: DOuter) = true)
    (hInit : checkArgs GOuter initArgs = true)
    (hBnd : checkArg GOuter i64 sp.bound = true)
    (hBase : checkArg GOuter i64 sp.baseArg = true)
    (hOff : ∀ o, sp.off? = some o → checkArg GOuter i64 o = true) :
    (mkPrefixSum4Wrapper ivIsSecond initArgs sp body).wfCheck GOuter DOuter = true := by
  delta mkPrefixSum4Wrapper; dsimp only
  let sig := pairSig 64 i32 ivIsSecond
  let G5Pre : List Ty := [i64, i64, .bool, i64, .bool]
  let G5 : List Ty := G5Pre ++ GOuter
  let DWb : List (List Ty) := sig :: sig :: sig :: DOuter
  refine wfCheck_countedWrapperEntry (u := 4) hBody hInit hBnd
    (wfCheck_hoistBaseWideLoop4 hInit hBnd hBase ?_)
  have hCore : ∀ (GRest : List Ty),
      (let d2 := (i64 :: GRest).length
       TFlat.wfCheck (rs := rs)
         (([i32, i64, i32, i64, i32, i64, i32, i64] ++ GRest) ++ pushTypes sig G5) DWb
         (.let_ (op2 (.add i32) (.var (d2 + 7 + pairAccIdx 0 ivIsSecond)) (.var 6))
           (.let_ (op2 (.add i32) (.var 0) (.var 5))
             (.let_ (op2 (.add i32) (.var 0) (.var 4))
               (.let_ (op2 (.add i32) (.var 0) (.var 3))
                 (.store (t := i32) (.var (d2 + 11 + pairAccIdx 0 ivIsSecond)) (.var 11)
                   (.store (t := i32) (.var 3) (.var 9)
                     (.store (t := i32) (.var 2) (.var 7)
                       (.store (t := i32) (.var 1) (.var 5)
                         (.let_ (op2 (.add i64) (.var (d2 + 11 + pairIvIdx 0 ivIsSecond))
                             (.imm 4#64))
                           (.jump (ts := sig) 0
                             (mkPairTup 64 i32 ivIsSecond (.var 0) (.var 1))))))))))))) = true := by
    intro GRest
    let G7 : List Ty := [i32, i64, i32, i64, i32, i64, i32, i64] ++ GRest
    let G11 : List Ty := [i32, i32, i32, i32] ++ G7
    have hAcc7 := checkArg_pairAccIdx_off 64 i32 ivIsSecond G7 G5
      ((i64 :: GRest).length + 7 + pairAccIdx 0 ivIsSecond) (by simp [G7])
    have hAcc11 := checkArg_pairAccIdx_off 64 i32 ivIsSecond G11 G5
      ((i64 :: GRest).length + 11 + pairAccIdx 0 ivIsSecond) (by simp [G11, G7])
    have hIv11 := checkArg_pairIvIdx_off 64 i32 ivIsSecond G11 G5
      ((i64 :: GRest).length + 11 + pairIvIdx 0 ivIsSecond) (by simp [G11, G7])
    simp only [wfCheck_let_eq, wfCheck_store_eq, pushTypes, Bool.and_eq_true]
    dsimp only [op2, checkArgs]; simp only [Bool.and_true, Bool.and_eq_true]
    exact ⟨⟨by simpa [G7, List.append_assoc] using hAcc7, checkArg_var_of_listGet? rfl⟩,
      ⟨checkArg_var0 _ _, checkArg_var_of_listGet? rfl⟩,
      ⟨checkArg_var0 _ _, checkArg_var_of_listGet? rfl⟩,
      ⟨checkArg_var0 _ _, checkArg_var_of_listGet? rfl⟩,
      ⟨by simpa [G11, G7, List.append_assoc] using hAcc11, checkArg_var_of_listGet? rfl⟩,
      ⟨checkArg_var_of_listGet? rfl, checkArg_var_of_listGet? rfl⟩,
      ⟨checkArg_var_of_listGet? rfl, checkArg_var_of_listGet? rfl⟩,
      ⟨checkArg_var_of_listGet? rfl, checkArg_var_of_listGet? rfl⟩,
      ⟨by simpa [G11, G7, List.append_assoc] using hIv11, rfl⟩,
      checkJumpPair rfl (checkArgs_mkPairTup 64 i32 ivIsSecond
        (checkArg_var0 _ _) (checkArg_var_of_listGet? rfl))⟩
  have hIv1 := checkArg_pairIvIdx_off 64 i32 ivIsSecond [.bool] G5
    (pairIvIdx 0 ivIsSecond + 1) (by simp; omega)
  cases hOffEq : sp.off? with
  | none =>
    simp only [wfCheck_let_eq, pushTypes, Bool.and_eq_true]
    dsimp only [op2, checkArgs]; simp only [Bool.and_true, Bool.and_eq_true]
    exact ⟨⟨by simpa [G5, G5Pre] using hIv1, rfl⟩,
      ⟨by cases ivIsSecond <;> exact checkArg_var_of_listGet? rfl, checkArg_var0 _ _⟩,
      wfCheck_load4Contig (hCore [i64, .bool])⟩
  | some off =>
    have hOff8 := checkArg_tArgShift_pair 64 i32 ivIsSecond [.bool] G5Pre GOuter off rfl
      (hOff off hOffEq)
    simp only [wfCheck_let_eq, pushTypes, Bool.and_eq_true]
    dsimp only [op2, checkArgs]; simp only [Bool.and_true, Bool.and_eq_true]
    exact ⟨⟨by simpa [G5, G5Pre] using hIv1, by simpa [G5, G5Pre] using hOff8⟩,
      ⟨checkArg_var0 _ _, rfl⟩,
      ⟨by cases ivIsSecond <;> exact checkArg_var_of_listGet? rfl, checkArg_var0 _ _⟩,
      wfCheck_load4Contig (hCore [i64, i64, .bool])⟩

private theorem wfCheck_mkUnrollWrapper2 {rs : List Ty} {GOuter : List Ty}
    {DOuter : List (List Ty)} {w : Nat} {tAcc : Ty} {ivIsSecond isLt : Bool}
    {initArgs : Tup (Arg K) (pairSig w tAcc ivIsSecond)} {bnd : Arg K (.bits w)}
    {body : TFlat rs} {u : Nat}
    (hBody : body.wfCheck (pushTypes (pairSig w tAcc ivIsSecond) GOuter)
      (pairSig w tAcc ivIsSecond :: DOuter) = true)
    (hInit : checkArgs GOuter initArgs = true)
    (hBnd : checkArg GOuter (.bits w) bnd = true)
    (hChain : (mkUnrollChain2 (stripJnzTrue body) (if ivIsSecond then tAcc else .bits w)
        (if ivIsSecond then .bits w else tAcc) u).wfCheck
      (pushTypes (pairSig w tAcc ivIsSecond) GOuter)
      (pairSig w tAcc ivIsSecond :: pairSig w tAcc ivIsSecond ::
        pairSig w tAcc ivIsSecond :: DOuter) = true) :
    (mkUnrollWrapper2 w tAcc ivIsSecond isLt initArgs bnd body u).wfCheck GOuter DOuter = true := by
  delta mkUnrollWrapper2; dsimp only
  let sig := pairSig w tAcc ivIsSecond
  let t0 := if ivIsSecond then tAcc else .bits w
  let t1 := if ivIsSecond then .bits w else tAcc
  have hSigEq : sig = [t0, t1] := by cases ivIsSecond <;> rfl
  refine wfCheck_countedWrapperEntry hBody hInit hBnd ?_
  rw [wfCheck_group_eq, wfCheckB_cons_nil, Bool.and_eq_true]
  let G4Pre : List Ty := [.bits w, .bool, .bits w, .bool]
  let G4 : List Ty := G4Pre ++ GOuter
  let DWb : List (List Ty) := sig :: sig :: sig :: DOuter
  refine ⟨?_, checkJumpPair rfl (checkArgs_shiftTupAbove_pre G4Pre GOuter initArgs hInit)⟩
  rw [wfCheck_let_eq]; dsimp only [op2]; rw [checkArgs_pair_eq, Bool.and_eq_true, Bool.and_eq_true]
  refine ⟨⟨checkArg_pairIvIdx w tAcc ivIsSecond [] G4,
    by cases ivIsSecond <;> exact checkArg_var_of_listGet? rfl⟩, ?_⟩
  rw [wfCheck_jnz_eq, Bool.and_eq_true, Bool.and_eq_true]
  have hPush : pushTypes sig G4 = t1 :: t0 :: G4 := by rw [hSigEq]; rfl
  refine ⟨⟨rfl, ?_⟩, ?_⟩
  · change TFlat.wfCheck (Ty.bool :: pushTypes sig G4) DWb _ = true
    rw [hPush, wfCheck_let_eq]; dsimp only [op1]; rw [checkArgs_singleton_eq, Bool.and_eq_true]
    refine ⟨checkArg_var_of_listGet? rfl, ?_⟩
    rw [wfCheck_let_eq]; dsimp only [op1]; rw [checkArgs_singleton_eq, Bool.and_eq_true]
    refine ⟨checkArg_var_of_listGet? rfl, ?_⟩
    have hSh := wfCheck_shiftTFlat [t1, t0] [Ty.bool, t1, t0, .bits w, Ty.bool, .bits w, Ty.bool]
      GOuter DWb (mkUnrollChain2 (stripJnzTrue body) t0 t1 u)
    have hPushOut : pushTypes sig GOuter = t1 :: t0 :: GOuter := by rw [hSigEq]; rfl
    rw [hPushOut] at hChain; simpa [G4, G4Pre, pushTypes, List.append_assoc] using hSh.trans hChain
  · change TFlat.wfCheck (Ty.bool :: pushTypes sig G4) DWb _ = true
    rw [wfCheck_let_eq]; dsimp only [op2]
    rw [checkArgs_pair_eq, Bool.and_eq_true, Bool.and_eq_true]
    have hIv1 := checkArg_pairIvIdx_off w tAcc ivIsSecond [.bool] G4
      (pairIvIdx 0 ivIsSecond + 1) (by simp; omega)
    have hBnd7 := checkArg_tArgShift_pair w tAcc ivIsSecond [.bool] G4Pre GOuter bnd rfl hBnd
    refine ⟨⟨hIv1, hBnd7⟩, ?_⟩
    rw [wfCheck_jnz_eq, Bool.and_eq_true, Bool.and_eq_true]; dsimp only [pushTypes]; rw [hPush]
    have hPair : checkArgs (ts := [t0, t1]) (Ty.bool :: Ty.bool :: t1 :: t0 :: G4)
        (.var 3, .var 2, ()) = true := by
      rw [checkArgs_pair_eq, Bool.and_eq_true]
      exact ⟨checkArg_var_of_listGet? rfl, checkArg_var_of_listGet? rfl⟩
    exact ⟨⟨rfl, checkJumpPair (by dsimp only [DWb, listGet?]; rw [hSigEq]) hPair⟩,
      checkJumpPair (by dsimp only [DWb, listGet?]; rw [hSigEq]) hPair⟩

/-! ### Top-Level Unroller Elimination & WF Lemmas -/

private theorem sc_list1 {α : Type} {xs : List Ty} {f : Ty → List Ty → Option α} {v : α}
    (h : ZeroPeelAffine.evalSymAff._sparseCasesOn_1 (motive := fun _ => Option α) xs f
      (fun _ => none) = some v) : ∃ hd tl, xs = hd :: tl ∧ f hd tl = some v := by
  cases xs with | nil => cases h | cons hd tl => exact ⟨hd, tl, rfl, h⟩
private theorem sc_list_nil {α : Type} {xs : List Ty} {x : Option α} {v : α}
    (h : ZeroPeelAffine.evalSymAff._sparseCasesOn_2 (motive := fun _ => Option α) xs x
      (fun _ => none) = some v) : xs = [] ∧ x = some v := by
  cases xs with | nil => exact ⟨rfl, h⟩ | cons _ _ => cases h
private theorem sc_ty_bits {α : Type} {t : Ty} {f : Nat → Option α} {v : α}
    (h : ZeroPeelAffine.argToSymAff._sparseCasesOn_1 (motive := fun _ => Option α) t f
      (fun _ => none) = some v) : ∃ n, t = .bits n ∧ f n = some v := by
  cases t with | bits n => exact ⟨n, rfl, h⟩ | _ => cases h
private theorem sc_tflat_jump {α : Type} {rs : List Ty} {k : TFlat rs}
    {f : ∀ {ts : List Ty}, Nat → Tup (Arg K) ts → Option α} {v : α}
    (h : ZeroPeelAffine.widenAffine._sparseCasesOn_7 (motive_1 := fun _ => Option α) k f
      (fun _ => none) = some v) : ∃ ts j args, k = .jump (ts := ts) j args ∧ f j args = some v := by
  cases k with | jump j args => exact ⟨_, j, args, rfl, h⟩ | _ => cases h
private theorem sc_list1_dep {β : List Ty → Type} {α : Type} {xs : List Ty} {x : β xs}
    {f : ∀ (hd : Ty) (tl : List Ty), β (hd :: tl) → Option α} {v : α}
    (h : ZeroPeelAffine.evalSymAff._sparseCasesOn_1 (motive := fun l => β l → Option α) xs f
      (fun _ _ => none) x = some v) :
    ∃ (hd : Ty) (tl : List Ty) (x' : β (hd :: tl)),
      xs = hd :: tl ∧ HEq x x' ∧ f hd tl x' = some v := by
  cases xs with | nil => cases h | cons hd tl => exact ⟨hd, tl, x, rfl, HEq.rfl, h⟩
private theorem sc_list_nil_dep {β : List Ty → Type} {α : Type} {xs : List Ty} {x : β xs}
    {f : β [] → Option α} {v : α}
    (h : ZeroPeelAffine.evalSymAff._sparseCasesOn_2 (motive := fun l => β l → Option α) xs f
      (fun _ _ => none) x = some v) : ∃ (x' : β []), xs = [] ∧ HEq x x' ∧ f x' = some v := by
  cases xs with | nil => exact ⟨x, rfl, HEq.rfl, h⟩ | cons _ _ => cases h
private theorem sc_ty_bits_dep {β : Ty → Type} {α : Type} {t : Ty} {x : β t}
    {f : ∀ n, β (.bits n) → Option α} {v : α}
    (h : ZeroPeelAffine.argToSymAff._sparseCasesOn_1 (motive := fun t => β t → Option α) t f
      (fun _ _ => none) x = some v) :
    ∃ (n : Nat) (x' : β (.bits n)), t = .bits n ∧ HEq x x' ∧ f n x' = some v := by
  cases t with | bits n => exact ⟨n, x, rfl, HEq.rfl, h⟩ | _ => cases h

private theorem scan4_match3_elim {α : Type} {rs : List Ty} {ts0 : List Ty} {k : TFlat rs}
    {fT : Tup (Arg K) [.bool, .bits 32] → Option α}
    {fF : Tup (Arg K) [.bits 32, .bool] → Option α} {out : α}
    (hu : unrollScan4Single.match_3 (fun _ _ => Option α) ts0 k fT fF (fun _ _ => none) =
      some out) :
    (∃ args, ts0 = [.bool, i32] ∧ k = .jump (ts := [.bool, i32]) 0 args ∧ fT args = some out) ∨
    (∃ args, ts0 = [i32, .bool] ∧ k = .jump (ts := [i32, .bool]) 0 args ∧ fF args = some out) := by
  delta unrollScan4Single.match_3 at hu
  obtain ⟨t0, ts1, rfl, h1⟩ := sc_list1 hu; clear hu
  cases t0 with
  | bool =>
    dsimp only at h1; obtain ⟨t1, ts2, rfl, h2⟩ := sc_list1 h1; clear h1
    obtain ⟨w1, rfl, h3⟩ := sc_ty_bits h2; clear h2
    if hw1 : w1 = 32 then
      subst hw1; rw [dite_eq_left rfl] at h3; dsimp only at h3
      obtain ⟨rfl, h4⟩ := sc_list_nil h3; clear h3
      obtain ⟨tsJ, j, args, rfl, h5⟩ := sc_tflat_jump h4; clear h4
      obtain ⟨j0, js1, args1, rfl, hE1, h6⟩ := sc_list1_dep h5; clear h5; cases hE1
      rcases args1 with ⟨a0, rest⟩
      cases j0 with
      | bool =>
        obtain ⟨j1, js2, args2, rfl, hE2, h7⟩ :=
          sc_list1_dep (β := fun l => Tup (Arg K) (.bool :: l)) (x := (a0, rest)) h6
        clear h6; cases hE2
        obtain ⟨wj1, args3, rfl, hE3, h8⟩ :=
          sc_ty_bits_dep (β := fun t => Tup (Arg K) (.bool :: t :: js2)) h7; clear h7; cases hE3
        if hwj1 : wj1 = 32 then
          subst hwj1; rw [dite_eq_left rfl] at h8; dsimp only at h8
          obtain ⟨_, rfl, hE4, h9⟩ :=
            sc_list_nil_dep (β := fun l => Tup (Arg K) (.bool :: .bits 32 :: l)) h8
          clear h8; cases hE4
          cases j with
          | succ n => rw [dite_eq_right (Nat.succ_ne_zero n)] at h9; cases h9
          | zero => rw [dite_eq_left rfl] at h9; exact Or.inl ⟨_, rfl, rfl, h9⟩
        else rw [dite_eq_right hwj1] at h8; cases h8
      | _ => cases h6
    else rw [dite_eq_right hw1] at h3; cases h3
  | bits w0 =>
    delta unrollScan4Single._sparseCasesOn_3 at h1; dsimp only at h1
    if hw0 : w0 = 32 then
      subst hw0; rw [dite_eq_left rfl] at h1; dsimp only at h1
      obtain ⟨t1, ts2, rfl, h2⟩ := sc_list1 h1; clear h1
      cases t1 with
      | bool =>
        obtain ⟨rfl, h3⟩ := sc_list_nil h2; clear h2
        obtain ⟨tsJ, j, args, rfl, h4⟩ := sc_tflat_jump h3; clear h3
        obtain ⟨j0, js1, args1, rfl, hE1, h5⟩ := sc_list1_dep h4; clear h4; cases hE1
        obtain ⟨wj0, args2, rfl, hE2, h6⟩ :=
          sc_ty_bits_dep (β := fun t => Tup (Arg K) (t :: js1)) h5; clear h5; cases hE2
        if hwj0 : wj0 = 32 then
          subst hwj0; rw [dite_eq_left rfl] at h6; dsimp only at h6
          obtain ⟨j1, js2, args3, rfl, hE3, h7⟩ :=
            sc_list1_dep (β := fun l => Tup (Arg K) (.bits 32 :: l)) h6
          clear h6; cases hE3; rcases args3 with ⟨_, a1, rest2⟩
          cases j1 with
          | bool =>
            obtain ⟨_, rfl, hE4, h8⟩ :=
              sc_list_nil_dep (β := fun l => Tup (Arg K) (.bits 32 :: .bool :: l)) h7
            clear h7; cases hE4
            cases j with
            | succ n => rw [dite_eq_right (Nat.succ_ne_zero n)] at h8; cases h8
            | zero => rw [dite_eq_left rfl] at h8; exact Or.inr ⟨_, rfl, rfl, h8⟩
          | _ => cases h7
        else rw [dite_eq_right hwj0] at h6; cases h6
      | _ => cases h2
    else rw [dite_eq_right hw0] at h1; cases h1
  | _ => cases h1

public theorem unrollScan4Single_elim {unrollN flsJ0 : Nat} {rs ts0 : List Ty}
    {body k out : TFlat rs} (hu : unrollScan4Single unrollN flsJ0 ts0 body k = some out) :
    4 ≤ unrollN ∧ unrollN ≤ 64 ∧ flsJ0 = 0 ∧
      ∃ (ivIsSecond : Bool) (initArgs : Tup (Arg K) (pairSig 32 .bool ivIsSecond)) (sp : Scan4Spec),
        ts0 = pairSig 32 .bool ivIsSecond ∧
        k = .jump (ts := pairSig 32 .bool ivIsSecond) 0 initArgs ∧
        matchScan4Body ivIsSecond #[] body = some sp ∧
        out = mkScan4Wrapper ivIsSecond initArgs sp body := by
  delta unrollScan4Single at hu
  cases hCond : (decide (unrollN < 4) || decide (unrollN > 64) || decide (flsJ0 > 0)) <;>
    rw [hCond] at hu
  · rw [ite_eq_right Bool.false_ne_true] at hu
    have hB : 4 ≤ unrollN ∧ unrollN ≤ 64 ∧ flsJ0 = 0 := by
      simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not] at hCond
      exact ⟨by omega, by omega, by omega⟩
    rcases scan4_match3_elim hu with ⟨args, rfl, rfl, hf⟩ | ⟨args, rfl, rfl, hf⟩
    · cases hm : matchScan4Body true #[] body with
      | none => rw [hm] at hf; cases hf
      | some sp =>
        rw [hm] at hf; cases hf; exact ⟨hB.1, hB.2.1, hB.2.2, true, args, sp, rfl, rfl, hm, rfl⟩
    · cases hm : matchScan4Body false #[] body with
      | none => rw [hm] at hf; cases hf
      | some sp =>
        rw [hm] at hf; cases hf; exact ⟨hB.1, hB.2.1, hB.2.2, false, args, sp, rfl, rfl, hm, rfl⟩
  · cases hu

private theorem prefixSum4_match3_elim {α : Type} {rs : List Ty} {ts0 : List Ty} {k : TFlat rs}
    {fF : Tup (Arg K) [.bits 64, .bits 32] → Option α}
    {fT : Tup (Arg K) [.bits 32, .bits 64] → Option α} {out : α}
    (hu : unrollPrefixSum4Single.match_3 (fun _ _ => Option α) ts0 k fF fT (fun _ _ => none) =
      some out) :
    (∃ args, ts0 = [i64, i32] ∧ k = .jump (ts := [i64, i32]) 0 args ∧ fF args = some out) ∨
    (∃ args, ts0 = [i32, i64] ∧ k = .jump (ts := [i32, i64]) 0 args ∧ fT args = some out) := by
  delta unrollPrefixSum4Single.match_3 at hu
  obtain ⟨t0, ts1, rfl, h1⟩ := sc_list1 hu; clear hu
  obtain ⟨w0, rfl, h2⟩ := sc_ty_bits h1; clear h1
  if h64 : w0 = 64 then
    subst h64; rw [dite_eq_left rfl] at h2; dsimp only at h2
    obtain ⟨t1, ts2, rfl, h3⟩ := sc_list1 h2; clear h2
    obtain ⟨w1, rfl, h4⟩ := sc_ty_bits h3; clear h3
    if h32 : w1 = 32 then
      subst h32; rw [dite_eq_left rfl] at h4; dsimp only at h4
      obtain ⟨rfl, h5⟩ := sc_list_nil h4; clear h4
      obtain ⟨tsJ, j, args, rfl, h6⟩ := sc_tflat_jump h5; clear h5
      obtain ⟨j0, js1, args1, rfl, hE1, h7⟩ := sc_list1_dep h6; clear h6; cases hE1
      obtain ⟨wj0, args2, rfl, hE2, h8⟩ :=
        sc_ty_bits_dep (β := fun t => Tup (Arg K) (t :: js1)) h7; clear h7; cases hE2
      if hj0 : wj0 = 64 then
        subst hj0; rw [dite_eq_left rfl] at h8; dsimp only at h8
        obtain ⟨j1, js2, args3, rfl, hE3, h9⟩ :=
          sc_list1_dep (β := fun l => Tup (Arg K) (.bits 64 :: l)) h8; clear h8; cases hE3
        obtain ⟨wj1, args4, rfl, hE4, h10⟩ :=
          sc_ty_bits_dep (β := fun t => Tup (Arg K) (.bits 64 :: t :: js2)) h9; clear h9; cases hE4
        if hj1 : wj1 = 32 then
          subst hj1; rw [dite_eq_left rfl] at h10; dsimp only at h10
          obtain ⟨argsF, rfl, hE5, h11⟩ :=
            sc_list_nil_dep (β := fun l => Tup (Arg K) (.bits 64 :: .bits 32 :: l)) h10
          clear h10; cases hE5
          cases j with
          | succ n => rw [dite_eq_right (Nat.succ_ne_zero n)] at h11; cases h11
          | zero => rw [dite_eq_left rfl] at h11; exact Or.inl ⟨argsF, rfl, rfl, h11⟩
        else rw [dite_eq_right hj1] at h10; cases h10
      else rw [dite_eq_right hj0] at h8; cases h8
    else rw [dite_eq_right h32] at h4; cases h4
  else
    rw [dite_eq_right h64] at h2
    if h32 : w0 = 32 then
      subst h32; rw [dite_eq_left rfl] at h2; dsimp only at h2
      obtain ⟨t1, ts2, rfl, h3⟩ := sc_list1 h2; clear h2
      obtain ⟨w1, rfl, h4⟩ := sc_ty_bits h3; clear h3
      if h1_64 : w1 = 64 then
        subst h1_64; rw [dite_eq_left rfl] at h4; dsimp only at h4
        obtain ⟨rfl, h5⟩ := sc_list_nil h4; clear h4
        obtain ⟨tsJ, j, args, rfl, h6⟩ := sc_tflat_jump h5; clear h5
        obtain ⟨j0, js1, args1, rfl, hE1, h7⟩ := sc_list1_dep h6; clear h6; cases hE1
        obtain ⟨wj0, args2, rfl, hE2, h8⟩ :=
          sc_ty_bits_dep (β := fun t => Tup (Arg K) (t :: js1)) h7; clear h7; cases hE2
        if hj0 : wj0 = 32 then
          subst hj0; rw [dite_eq_left rfl] at h8; dsimp only at h8
          obtain ⟨j1, js2, args3, rfl, hE3, h9⟩ :=
            sc_list1_dep (β := fun l => Tup (Arg K) (.bits 32 :: l)) h8; clear h8; cases hE3
          obtain ⟨wj1, args4, rfl, hE4, h10⟩ :=
            sc_ty_bits_dep (β := fun t => Tup (Arg K) (.bits 32 :: t :: js2)) h9
          clear h9; cases hE4
          if hj1 : wj1 = 64 then
            subst hj1; rw [dite_eq_left rfl] at h10; dsimp only at h10
            obtain ⟨argsF, rfl, hE5, h11⟩ :=
              sc_list_nil_dep (β := fun l => Tup (Arg K) (.bits 32 :: .bits 64 :: l)) h10
            clear h10; cases hE5
            cases j with
            | succ n => rw [dite_eq_right (Nat.succ_ne_zero n)] at h11; cases h11
            | zero => rw [dite_eq_left rfl] at h11; exact Or.inr ⟨argsF, rfl, rfl, h11⟩
          else rw [dite_eq_right hj1] at h10; cases h10
        else rw [dite_eq_right hj0] at h8; cases h8
      else rw [dite_eq_right h1_64] at h4; cases h4
    else rw [dite_eq_right h32] at h2; cases h2

public theorem unrollPrefixSum4Single_elim {unrollN flsJ0 : Nat} {rs ts0 : List Ty}
    {body k out : TFlat rs} (hu : unrollPrefixSum4Single unrollN flsJ0 ts0 body k = some out) :
    4 ≤ unrollN ∧ unrollN ≤ 64 ∧ flsJ0 = 0 ∧
      ∃ (ivIsSecond : Bool) (initArgs : Tup (Arg K) (pairSig 64 i32 ivIsSecond))
        (sp : PrefixSum4Spec),
        ts0 = pairSig 64 i32 ivIsSecond ∧
        k = .jump (ts := pairSig 64 i32 ivIsSecond) 0 initArgs ∧
        matchPrefixSum4Body ivIsSecond #[] body = some sp ∧
        out = mkPrefixSum4Wrapper ivIsSecond initArgs sp body := by
  delta unrollPrefixSum4Single at hu
  cases hCond : (decide (unrollN < 4) || decide (unrollN > 64) || decide (flsJ0 > 0)) <;>
    rw [hCond] at hu
  · rw [ite_eq_right Bool.false_ne_true] at hu
    have hB : 4 ≤ unrollN ∧ unrollN ≤ 64 ∧ flsJ0 = 0 := by
      simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not] at hCond
      exact ⟨by omega, by omega, by omega⟩
    rcases prefixSum4_match3_elim hu with ⟨args, rfl, rfl, hf⟩ | ⟨args, rfl, rfl, hf⟩
    · cases hm : matchPrefixSum4Body false #[] body with
      | none => rw [hm] at hf; cases hf
      | some sp =>
        rw [hm] at hf; cases hf; exact ⟨hB.1, hB.2.1, hB.2.2, false, args, sp, rfl, rfl, hm, rfl⟩
    · cases hm : matchPrefixSum4Body true #[] body with
      | none => rw [hm] at hf; cases hf
      | some sp =>
        rw [hm] at hf; cases hf; exact ⟨hB.1, hB.2.1, hB.2.2, true, args, sp, rfl, rfl, hm, rfl⟩
  · cases hu

public theorem tryUnroll2Arms_elim {rs : List Ty} {t0 t1 : Ty}
    {initArgs : Tup (Arg K) [t0, t1]} {body out : TFlat rs} {u : Nat}
    (hu : tryUnroll2Arms t0 t1 initArgs body u = some out) {P : Prop}
    (h32F : ∀ (args : Tup (Arg K) [i32, t1]) (isLt : Bool) (bnd : Arg K i32),
      t0 = i32 → HEq initArgs args →
      matchCountedBody2 true false t1 #[] body = some (.b32 isLt bnd) →
      out = mkUnrollWrapper2 32 t1 false isLt args bnd body u → P)
    (h64F : ∀ (args : Tup (Arg K) [i64, t1]) (isLt : Bool) (bnd : Arg K i64),
      t0 = i64 → HEq initArgs args →
      matchCountedBody2 false false t1 #[] body = some (.b64 isLt bnd) →
      out = mkUnrollWrapper2 64 t1 false isLt args bnd body u → P)
    (h32T : ∀ (args : Tup (Arg K) [t0, i32]) (isLt : Bool) (bnd : Arg K i32),
      t1 = i32 → HEq initArgs args →
      matchCountedBody2 true true t0 #[] body = some (.b32 isLt bnd) →
      out = mkUnrollWrapper2 32 t0 true isLt args bnd body u → P)
    (h64T : ∀ (args : Tup (Arg K) [t0, i64]) (isLt : Bool) (bnd : Arg K i64),
      t1 = i64 → HEq initArgs args →
      matchCountedBody2 false true t0 #[] body = some (.b64 isLt bnd) →
      out = mkUnrollWrapper2 64 t0 true isLt args bnd body u → P) : P := by
  rcases initArgs with ⟨a0, a1, ⟨⟩⟩
  have hSplit : ∀ (o0 o1 : Option (TFlat rs)),
      tryUnroll2Arms.match_11 (fun _ => Option (TFlat rs)) o0 (fun g => some g) (fun _ => o1) =
        some out → o0 = some out ∨ o1 = some out :=
    fun o0 _ h => by cases o0 with | none => exact Or.inr h | some _ => exact Or.inl h
  delta tryUnroll2Arms at hu
  rcases hSplit _ _ hu with h0 | h1
  · delta tryUnroll2Arms.match_1 tryUnroll2Arms.match_4 tryUnroll2Arms.match_7
      tryUnroll2Arms._sparseCasesOn_1 tryUnroll2Arms._sparseCasesOn_4
      ZeroPeelAffine.argToSymAff._sparseCasesOn_1
      ZeroPeelAffine.matchAddrU32._sparseCasesOn_1 at h0
    cases t0 with
    | bits w0 =>
      dsimp only at h0
      if h32 : w0 = 32 then
        subst h32; rw [dite_eq_left rfl] at h0
        cases hm : matchCountedBody2 true false t1 #[] body <;> rw [hm] at h0
        case none => cases h0
        case some fb => cases fb <;> cases h0; exact h32F (a0, a1, ()) _ _ rfl HEq.rfl hm rfl
      else
        rw [dite_eq_right h32] at h0
        if h64 : w0 = 64 then
          subst h64; rw [dite_eq_left rfl] at h0
          cases hm : matchCountedBody2 false false t1 #[] body <;> rw [hm] at h0
          case none => cases h0
          case some fb => cases fb <;> cases h0; exact h64F (a0, a1, ()) _ _ rfl HEq.rfl hm rfl
        else rw [dite_eq_right h64] at h0; cases h0
    | _ => cases h0
  · delta tryUnroll2Arms.match_1 tryUnroll2Arms.match_4 tryUnroll2Arms.match_7
      tryUnroll2Arms.match_9 tryUnroll2Arms._sparseCasesOn_1 tryUnroll2Arms._sparseCasesOn_4
      ZeroPeelAffine.argToSymAff._sparseCasesOn_1
      ZeroPeelAffine.matchAddrU32._sparseCasesOn_1 at h1
    cases t1 with
    | bits w1 =>
      dsimp only at h1
      if h32 : w1 = 32 then
        subst h32; rw [dite_eq_left rfl] at h1
        cases hm : matchCountedBody2 true true t0 #[] body <;> rw [hm] at h1
        case none => cases h1
        case some fb => cases fb <;> cases h1; exact h32T (a0, a1, ()) _ _ rfl HEq.rfl hm rfl
      else
        rw [dite_eq_right h32] at h1
        if h64 : w1 = 64 then
          subst h64; rw [dite_eq_left rfl] at h1
          cases hm : matchCountedBody2 false true t0 #[] body <;> rw [hm] at h1
          case none => cases h1
          case some fb => cases fb <;> cases h1; exact h64T (a0, a1, ()) _ _ rfl HEq.rfl hm rfl
        else rw [dite_eq_right h64] at h1; cases h1
    | _ => cases h1

public theorem unrollCounted2Single_elim {unrollN sz loops jnz flsJ0 : Nat}
    {hasSt hasInd : Bool} {rs ts0 : List Ty} {body k out : TFlat rs}
    (hu : unrollCounted2Single unrollN sz loops jnz flsJ0 hasSt hasInd ts0 body k = some out) :
    (hasSt = false ∧ unrollScan4Single unrollN flsJ0 ts0 body k = some out) ∨
    (hasSt = true ∧ unrollPrefixSum4Single unrollN flsJ0 ts0 body k = some out) ∨
    (flsJ0 = 0 ∧ 2 ≤ min unrollN 4 ∧
      ∃ (t0 t1 : Ty) (initArgs : Tup (Arg K) [t0, t1]),
        ts0 = [t0, t1] ∧ k = .jump (ts := [t0, t1]) 0 initArgs ∧
        isEligibleSig2 hasSt t0 t1 = true ∧
        tryUnroll2Arms t0 t1 initArgs body (min unrollN 4) = some out) := by
  delta unrollCounted2Single tryUnroll2Arms.match_11 at hu
  cases hCond :
      (decide (unrollN < 2) || decide (unrollN > 64) || decide (loops > 0) ||
        decide (jnz > 0) || decide (flsJ0 > 0) || (hasSt && hasInd) || decide (sz > 16)) <;>
    rw [hCond] at hu
  · have hFls0 : flsJ0 = 0 := by
      simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not] at hCond; omega
    rw [ite_eq_right Bool.false_ne_true] at hu
    have hSpec : ((if (!hasSt) = true then unrollScan4Single unrollN flsJ0 ts0 body k
        else unrollPrefixSum4Single unrollN flsJ0 ts0 body k) = none) ∨
        ((hasSt = false ∧ unrollScan4Single unrollN flsJ0 ts0 body k = some out) ∨
          (hasSt = true ∧ unrollPrefixSum4Single unrollN flsJ0 ts0 body k = some out)) := by
      cases hasSt
      · rw [show (!false) = true from rfl, ite_eq_left rfl] at hu ⊢
        cases hs : unrollScan4Single unrollN flsJ0 ts0 body k
        · exact Or.inl rfl
        · rw [hs] at hu; cases hu; exact Or.inr (Or.inl ⟨rfl, rfl⟩)
      · rw [show (!true) = false from rfl, ite_eq_right Bool.false_ne_true] at hu ⊢
        cases hs : unrollPrefixSum4Single unrollN flsJ0 ts0 body k
        · exact Or.inl rfl
        · rw [hs] at hu; cases hu; exact Or.inr (Or.inr ⟨rfl, rfl⟩)
    rcases hSpec with hNone | (hS | hP)
    · dsimp only at hu; rw [hNone] at hu; dsimp only at hu
      if hU : min unrollN 4 < 2 then rw [ite_eq_left hU] at hu; cases hu
      else
        have hu2 : 2 ≤ min unrollN 4 := by omega
        rw [ite_eq_right hU] at hu
        delta unrollCounted2Single.match_1 at hu
        obtain ⟨t0, ts1, rfl, h1⟩ := sc_list1 hu; clear hu
        obtain ⟨t1, ts2, rfl, h2⟩ := sc_list1 h1; clear h1
        obtain ⟨rfl, h3⟩ := sc_list_nil h2; clear h2
        obtain ⟨tsJ, j, args, rfl, h4⟩ := sc_tflat_jump h3; clear h3
        obtain ⟨t0', js1, args1, rfl, hE1, h5⟩ := sc_list1_dep h4; clear h4; cases hE1
        obtain ⟨t1', js2, args2, rfl, hE2, h6⟩ :=
          sc_list1_dep (β := fun l => Tup (Arg K) (t0' :: l)) h5
        clear h5; cases hE2
        obtain ⟨initArgs, rfl, hE3, h7⟩ :=
          sc_list_nil_dep (β := fun l => Tup (Arg K) (t0' :: t1' :: l)) h6
        clear h6; cases hE3
        cases j with
        | succ n => rw [dite_eq_right (Nat.succ_ne_zero n)] at h7; cases h7
        | zero =>
          rw [dite_eq_left rfl] at h7; dsimp only at h7
          if hEq : t0' = t0 ∧ t1' = t1 then
            obtain ⟨rfl, rfl⟩ := hEq; rw [dite_eq_left ⟨rfl, rfl⟩] at h7
            cases hEl : isEligibleSig2 hasSt t0' t1' with
            | false => rw [hEl] at h7; cases h7
            | true =>
              rw [hEl, ite_eq_left rfl] at h7
              exact Or.inr (Or.inr ⟨hFls0, hu2, t0', t1', initArgs, rfl, rfl, hEl, h7⟩)
          else rw [dite_eq_right hEq] at h7; cases h7
    · exact Or.inl hS
    · exact Or.inr (Or.inl hP)
  · cases hu

private theorem unrollScan4Single_wf {unrollN flsJ0 : Nat} {rs ts0 : List Ty}
    {GOuter : List Ty} {DOuter : List (List Ty)} {body k res : TFlat rs}
    (hwf : TFlat.wfCheck GOuter DOuter (.group (@TBlocks.cons rs ts0 [] body .nil) k) = true)
    (hu : unrollScan4Single unrollN flsJ0 ts0 body k = some res) :
    res.wfCheck GOuter DOuter = true := by
  rw [wfCheck_group_eq, wfCheckB_cons_nil, Bool.and_eq_true] at hwf
  obtain ⟨_, _, _, ivIsSecond, initArgs, sp, rfl, rfl, hm, rfl⟩ := unrollScan4Single_elim hu
  rw [wfCheck_jump_eq, Bool.and_eq_true] at hwf
  have ⟨hBnd, hBase, hOff, hTgt⟩ := matchScan4Body_wf body (sym2EnvWf_empty GOuter) hwf.1 hm
  exact wfCheck_mkScan4Wrapper hwf.1 hwf.2.2 hBnd hBase hOff hTgt

private theorem unrollPrefixSum4Single_wf {unrollN flsJ0 : Nat} {rs ts0 : List Ty}
    {GOuter : List Ty} {DOuter : List (List Ty)} {body k res : TFlat rs}
    (hwf : TFlat.wfCheck GOuter DOuter (.group (@TBlocks.cons rs ts0 [] body .nil) k) = true)
    (hu : unrollPrefixSum4Single unrollN flsJ0 ts0 body k = some res) :
    res.wfCheck GOuter DOuter = true := by
  rw [wfCheck_group_eq, wfCheckB_cons_nil, Bool.and_eq_true] at hwf
  obtain ⟨_, _, _, ivIsSecond, initArgs, sp, rfl, rfl, hm, rfl⟩ := unrollPrefixSum4Single_elim hu
  rw [wfCheck_jump_eq, Bool.and_eq_true] at hwf
  have ⟨hBnd, hBase, hOff⟩ := matchPrefixSum4Body_wf body (sym2EnvWf_empty GOuter) hwf.1 hm
  exact wfCheck_mkPrefixSum4Wrapper hwf.1 hwf.2.2 hBnd hBase hOff

public theorem unrollCounted2Single_wf {unrollN sz loops jnz flsJ0 : Nat}
    {hasSt hasInd : Bool} {rs ts0 : List Ty} {GOuter : List Ty} {DOuter : List (List Ty)}
    {body k res : TFlat rs}
    (hwf : TFlat.wfCheck GOuter DOuter (.group (@TBlocks.cons rs ts0 [] body .nil) k) = true)
    (hu : unrollCounted2Single unrollN sz loops jnz flsJ0 hasSt hasInd ts0 body k = some res) :
    res.wfCheck GOuter DOuter = true := by
  rcases unrollCounted2Single_elim hu with
    ⟨_, hs⟩ | ⟨_, hp⟩ | ⟨_, _, t0, t1, initArgs, rfl, rfl, _, hTry⟩
  · exact unrollScan4Single_wf hwf hs
  · exact unrollPrefixSum4Single_wf hwf hp
  · rw [wfCheck_group_eq, wfCheckB_cons_nil, Bool.and_eq_true] at hwf
    have hInit : checkArgs GOuter initArgs = true := by
      rw [wfCheck_jump_eq, Bool.and_eq_true] at hwf; exact hwf.2.2
    have hDoArm : ∀ (is32 ivIsSecond : Bool) (tAcc : Ty)
        (args : Tup (Arg K) (pairSig (if is32 then 32 else 64) tAcc ivIsSecond))
        (isLt : Bool) (bnd : Arg K (.bits (if is32 then 32 else 64))) (fb : Bound2),
        body.wfCheck (pushTypes (pairSig (if is32 then 32 else 64) tAcc ivIsSecond) GOuter)
          (pairSig (if is32 then 32 else 64) tAcc ivIsSecond :: DOuter) = true →
        checkArgs GOuter args = true →
        matchCountedBody2 is32 ivIsSecond tAcc #[] body = some fb →
        (Bound2Wf GOuter is32 fb →
          checkArg GOuter (.bits (if is32 then 32 else 64)) bnd = true) →
        (mkUnrollWrapper2 (if is32 then 32 else 64) tAcc ivIsSecond isLt args bnd body
          (min unrollN 4)).wfCheck GOuter DOuter = true := by
      intro is32 ivIsSecond tAcc args isLt bnd fb hB hI hm hFb
      have hBnd := hFb (matchCountedBody2_wf body (sym2EnvWf_empty GOuter) hB hm)
      have hArm := matchCountedBody2_checkTrueArm body hm
      have hStep1 := checkTrueArm2_wf_labels
        (D2 := pairSig (if is32 then 32 else 64) tAcc ivIsSecond ::
          pairSig (if is32 then 32 else 64) tAcc ivIsSecond :: DOuter)
        (stripJnzTrue body) hArm (wfCheck_stripJnzTrue body _ _ hB)
      have hChain := wfCheck_mkUnrollChain2 (stripJnzTrue body)
        (if ivIsSecond then tAcc else .bits (if is32 then 32 else 64))
        (if ivIsSecond then .bits (if is32 then 32 else 64) else tAcc)
        GOuter (pairSig (if is32 then 32 else 64) tAcc ivIsSecond ::
          pairSig (if is32 then 32 else 64) tAcc ivIsSecond :: DOuter)
        (by cases ivIsSecond <;> exact hStep1) (min unrollN 4)
      exact wfCheck_mkUnrollWrapper2 hB hI hBnd (by cases ivIsSecond <;> exact hChain)
    exact tryUnroll2Arms_elim hTry
      (fun a lt b ht hE hm h => by
        subst ht; cases hE; exact h ▸ hDoArm true false t1 a lt b _ hwf.1 hInit hm (·.2))
      (fun a lt b ht hE hm h => by
        subst ht; cases hE; exact h ▸ hDoArm false false t1 a lt b _ hwf.1 hInit hm (·.2))
      (fun a lt b ht hE hm h => by
        subst ht; cases hE; exact h ▸ hDoArm true true t0 a lt b _ hwf.1 hInit hm (·.2))
      (fun a lt b ht hE hm h => by
        subst ht; cases hE; exact h ▸ hDoArm false true t0 a lt b _ hwf.1 hInit hm (·.2))

/-! ## Section 5: Static Call-Closure (`callsOkTF`) Preservation -/

public theorem callsOk_letBindTup {allowed : List SigEntry} {exits : List Sym} {rs : List Ty}
    {cont : TFlat rs} (hCont : PassFlatKit.callsOkTF allowed exits cont) :
    {ts : List Ty} → (args : Tup (Arg K) ts) → (d : Nat) →
    PassFlatKit.callsOkTF allowed exits (letBindTup args d cont)
  | [], (), _ => hCont
  | _ :: _, (_, rest), d => by
    rw [letBindTup_cons, PassFlatKit.callsOkTF_let]; exact callsOk_letBindTup hCont rest (d + 1)

public theorem callsOk_stripJnzTrue {allowed : List SigEntry} {exits : List Sym} {rs : List Ty} :
    ∀ (tf : TFlat rs), PassFlatKit.callsOkTF allowed exits tf →
      PassFlatKit.callsOkTF allowed exits (stripJnzTrue tf)
  | .let_ _ k, h => by
    rw [stripJnzTrue_let]; rw [PassFlatKit.callsOkTF_let] at h ⊢; exact callsOk_stripJnzTrue k h
  | .jnz _ _ _, h => by rw [stripJnzTrue_jnz]; rw [PassFlatKit.callsOkTF_jnz] at h; exact h.1
  | .roAddr _ _, h | .fnAddr _ _, h | .load _ _ _, h | .store _ _ _, h | .call _ _ _ _ _, h
  | .callTable _ _ _ _ _, h | .callInd _ _ _ _, h | .stackalloc _ _ _ _ _, h | .jump _ _, h
  | .ret _, h | .exit _ _, h | .hlt, h | .group _ _, h => h

public theorem callsOk_stripJnzFalse {allowed : List SigEntry} {exits : List Sym} {rs : List Ty} :
    ∀ (tf : TFlat rs), PassFlatKit.callsOkTF allowed exits tf →
      PassFlatKit.callsOkTF allowed exits (stripJnzFalse tf)
  | .let_ _ k, h => by
    rw [stripJnzFalse_let]; rw [PassFlatKit.callsOkTF_let] at h ⊢; exact callsOk_stripJnzFalse k h
  | .jnz _ _ _, h => by rw [stripJnzFalse_jnz]; rw [PassFlatKit.callsOkTF_jnz] at h; exact h.2
  | .roAddr _ _, h | .fnAddr _ _, h | .load _ _ _, h | .store _ _ _, h | .call _ _ _ _ _, h
  | .callTable _ _ _ _ _, h | .callInd _ _ _ _, h | .stackalloc _ _ _ _ _, h | .jump _ _, h
  | .ret _, h | .exit _ _, h | .hlt, h | .group _ _, h => h

mutual
private theorem callsOk_inlineJumpTarget2 {allowed : List SigEntry} {exits : List Sym}
    {rs : List Ty} (nb : TFlat rs) (t0 t1 : Ty) (hNext : PassFlatKit.callsOkTF allowed exits nb) :
    ∀ (tl d : Nat) (tf : TFlat rs), PassFlatKit.callsOkTF allowed exits tf →
      PassFlatKit.callsOkTF allowed exits (inlineJumpTarget2 nb t0 t1 tl d tf)
  | tl, d, .let_ (ts := ts) _ k, h => by
    rw [inlineJumpTarget2_let]; rw [PassFlatKit.callsOkTF_let] at h ⊢
    exact callsOk_inlineJumpTarget2 nb t0 t1 hNext tl (d + ts.length) k h
  | tl, d, .roAddr sym k, h => by
    show PassFlatKit.callsOkTF allowed exits (.roAddr sym (inlineJumpTarget2 nb t0 t1 tl (d + 1) k))
    rw [PassFlatKit.callsOkTF_roAddr] at h ⊢
    exact callsOk_inlineJumpTarget2 nb t0 t1 hNext tl (d + 1) k h
  | tl, d, .fnAddr sym k, h => by
    show PassFlatKit.callsOkTF allowed exits (.fnAddr sym (inlineJumpTarget2 nb t0 t1 tl (d + 1) k))
    rw [PassFlatKit.callsOkTF_fnAddr] at h ⊢
    exact callsOk_inlineJumpTarget2 nb t0 t1 hNext tl (d + 1) k h
  | tl, d, .load _ _ k, h => by
    rw [inlineJumpTarget2_load]; rw [PassFlatKit.callsOkTF_load] at h ⊢
    exact callsOk_inlineJumpTarget2 nb t0 t1 hNext tl (d + 1) k h
  | tl, d, .store _ _ k, h => by
    rw [inlineJumpTarget2_store]; rw [PassFlatKit.callsOkTF_store] at h ⊢
    exact callsOk_inlineJumpTarget2 nb t0 t1 hNext tl d k h
  | tl, d, .call _ bs _ k _, h => by
    rw [inlineJumpTarget2_call]; rw [PassFlatKit.callsOkTF_call] at h ⊢
    exact ⟨h.1, callsOk_inlineJumpTarget2 nb t0 t1 hNext tl (d + bs.length) k h.2⟩
  | tl, d, .callTable _ bs _ _ k, h => by
    rw [inlineJumpTarget2_callTable]; rw [PassFlatKit.callsOkTF_callTable] at h ⊢
    exact ⟨h.1, callsOk_inlineJumpTarget2 nb t0 t1 hNext tl (d + bs.length) k h.2⟩
  | tl, d, .callInd _ bs _ k, h => by
    rw [inlineJumpTarget2_callInd]; rw [PassFlatKit.callsOkTF_callInd] at h ⊢
    exact callsOk_inlineJumpTarget2 nb t0 t1 hNext tl (d + bs.length) k h
  | tl, d, .stackalloc _ _ ts _ k, h => by
    rw [inlineJumpTarget2_stackalloc]; rw [PassFlatKit.callsOkTF_stackalloc] at h ⊢
    exact ⟨h.1, callsOk_inlineJumpTarget2 nb t0 t1 hNext tl (d + ts.length) k h.2⟩
  | tl, d, .jnz _ t e, h => by
    rw [inlineJumpTarget2_jnz]; rw [PassFlatKit.callsOkTF_jnz] at h ⊢
    exact ⟨callsOk_inlineJumpTarget2 nb t0 t1 hNext tl d t h.1,
      callsOk_inlineJumpTarget2 nb t0 t1 hNext tl d e h.2⟩
  | tl, d, .jump (ts := ts) j _, h => by
    rw [inlineJumpTarget2_jump]
    cases hj : (j == tl) with
    | false => exact h
    | true =>
      rw [ite_eq_left rfl]
      if hTs : ts = [t0, t1] then
        subst hTs; rw [dite_eq_left rfl]
        exact callsOk_letBindTup
          (callsOk_shiftTFlat 2 (d + 2) _ (callsOk_shiftLabelsTFlat 0 tl _ hNext)) _ 0
      else rw [dite_eq_right hTs]; exact h
  | _, _, .ret _, h | _, _, .exit _ _, h | _, _, .hlt, h => h
  | tl, d, .group (sig := sig) bs k, h => by
    rw [inlineJumpTarget2_group]; rw [PassFlatKit.callsOkTF_group] at h ⊢
    exact ⟨callsOk_inlineJumpTarget2B nb t0 t1 hNext (tl + sig.length) d bs h.1,
      callsOk_inlineJumpTarget2 nb t0 t1 hNext (tl + sig.length) d k h.2⟩

private theorem callsOk_inlineJumpTarget2B {allowed : List SigEntry} {exits : List Sym}
    {rs : List Ty} (nb : TFlat rs) (t0 t1 : Ty) (hNext : PassFlatKit.callsOkTF allowed exits nb) :
    ∀ {sig : List (List Ty)} (tl d : Nat) (bs : TBlocks rs sig),
      PassFlatKit.callsOkBs allowed exits bs →
      PassFlatKit.callsOkBs allowed exits (inlineJumpTarget2B nb t0 t1 tl d bs)
  | _, _, _, .nil, h => h
  | _, tl, d, .cons (ts := ts) b bs, h => by
    rw [inlineJumpTarget2B_cons]; rw [PassFlatKit.callsOkBs_cons] at h ⊢
    exact ⟨callsOk_inlineJumpTarget2 nb t0 t1 hNext tl (d + ts.length) b h.1,
      callsOk_inlineJumpTarget2B nb t0 t1 hNext tl d bs h.2⟩
end

private theorem callsOk_mkUnrollChain2 {allowed : List SigEntry} {exits : List Sym} {rs : List Ty}
    (stepBody : TFlat rs) (t0 t1 : Ty) (hStep : PassFlatKit.callsOkTF allowed exits stepBody) :
    ∀ u : Nat, PassFlatKit.callsOkTF allowed exits (mkUnrollChain2 stepBody t0 t1 u)
  | 0 => by rw [mkUnrollChain2_zero, PassFlatKit.callsOkTF_jump]; trivial
  | u + 1 => by
    rw [mkUnrollChain2_succ]
    exact callsOk_inlineJumpTarget2 _ t0 t1 (callsOk_mkUnrollChain2 stepBody t0 t1 hStep u) 0 0
      stepBody hStep

private theorem callsOk_mkDoWhileTail2 {allowed : List SigEntry} {exits : List Sym} {rs : List Ty}
    {w : Nat} {tAcc : Ty} {ivIsSecond isLt : Bool} {bound : Arg K (.bits w)}
    {body innerK : TFlat rs}
    (hb : PassFlatKit.callsOkTF allowed exits body)
    (hk : PassFlatKit.callsOkTF allowed exits innerK) :
    PassFlatKit.callsOkTF allowed exits
      (mkDoWhileTail2 w tAcc ivIsSecond isLt bound body innerK) := by
  delta mkDoWhileTail2 mkDoWhileBody2; dsimp only
  simp only [PassFlatKit.callsOkTF_group, PassFlatKit.callsOkBs_cons, PassFlatKit.callsOkBs_nil,
    and_true]
  refine ⟨callsOk_stripJnzFalse body hb, ?_, hk⟩
  exact callsOk_inlineJumpTarget2 _ _ _ (by simp) 0 0 _
    (callsOk_shiftLabelsTFlat 1 1 _ (callsOk_stripJnzTrue body hb))

public theorem unrollCounted2Single_callsOk {allowed : List SigEntry} {exits : List Sym}
    {unrollN sz loops jnz flsJ0 : Nat} {hasSt hasInd : Bool} {rs ts0 : List Ty}
    {body k res : TFlat rs}
    (hb : PassFlatKit.callsOkTF allowed exits body)
    (hu : unrollCounted2Single unrollN sz loops jnz flsJ0 hasSt hasInd ts0 body k = some res) :
    PassFlatKit.callsOkTF allowed exits res := by
  have hWrap2 : ∀ (w : Nat) (tAcc : Ty) (ivIsSecond isLt : Bool) initArgs bnd u,
      PassFlatKit.callsOkTF allowed exits
        (mkUnrollWrapper2 (rs := rs) w tAcc ivIsSecond isLt initArgs bnd body u) := by
    intro w tAcc ivIsSecond isLt initArgs bnd u
    delta mkUnrollWrapper2; dsimp only
    refine callsOk_mkDoWhileTail2 hb ?_
    simp only [PassFlatKit.callsOkTF_group, PassFlatKit.callsOkBs_cons, PassFlatKit.callsOkBs_nil,
      PassFlatKit.callsOkTF_let, PassFlatKit.callsOkTF_jnz, PassFlatKit.callsOkTF_jump, and_true]
    exact callsOk_shiftTFlat 2 7 _ (callsOk_mkUnrollChain2 _ _ _ (callsOk_stripJnzTrue body hb) u)
  rcases unrollCounted2Single_elim hu with
    ⟨_, hs⟩ | ⟨_, hp⟩ | ⟨_, _, _, _, _, _, _, _, hTry⟩
  · obtain ⟨_, _, _, _, _, sp, _, _, _, rfl⟩ := unrollScan4Single_elim hs
    delta mkScan4Wrapper; dsimp only; refine callsOk_mkDoWhileTail2 hb ?_
    cases sp.off? <;> cases sp.isLt <;> simp
  · obtain ⟨_, _, _, _, _, sp, _, _, _, rfl⟩ := unrollPrefixSum4Single_elim hp
    delta mkPrefixSum4Wrapper; dsimp only; refine callsOk_mkDoWhileTail2 hb ?_
    cases sp.off? <;> simp
  · exact tryUnroll2Arms_elim hTry
      (fun _ _ _ _ _ _ h => h ▸ hWrap2 _ _ _ _ _ _ _)
      (fun _ _ _ _ _ _ h => h ▸ hWrap2 _ _ _ _ _ _ _)
      (fun _ _ _ _ _ _ h => h ▸ hWrap2 _ _ _ _ _ _ _)
      (fun _ _ _ _ _ _ h => h ▸ hWrap2 _ _ _ _ _ _ _)

end ZeroPeelUnroll2
end LeanQbe.T
