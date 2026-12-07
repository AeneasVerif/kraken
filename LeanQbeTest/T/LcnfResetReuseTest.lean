module

import LeanQbe.T.LeanLCNF.Passes.ResetReuse.Sound
meta import LeanQbe.T.LeanLCNF.Passes.ResetReuse.Sound

/-!
# LCNF `ResetReuse` / `FBIP` Verified Pass Test Suite (`LcnfResetReuseTest`)

End-to-end tests and formal instantiations for the verified LCNF `ResetReuse` pass pair
(`insertResetReuse` + `expandResetReuse` / `fbipCode` / `fbipMod`):

1. **`List.map` (`listMapIncMod`)**: `reset`/`reuse` insertion, 100% `.reset`/`.reuse` elimination
   by `expandResetReuse` into `isShared` + `oset`, `PEval` equivalence on concrete lists, and
   formal `insertResetReuse_peval_eq` + `fbipMod_noResetReuse` instantiations.
2. **`Tree.insert` (`treeInsertMod`)**: multi-branch BST insert reusing `Tree.node` cells across
   both left and right recursive insertion paths, concrete `PEval` checks, and formal soundness.
3. **`List.reverse` (`listRevMod`)**: tail-recursive in-place pointer reversal (`listRevAux`),
   concrete `PEval` reversal of `[1, 2, 3, 4] → [4, 3, 2, 1]`, and formal soundness.
4. **Cross-Constructor `setTag` Reuse (`exceptToOkCode`) & End-to-End Tier-P / Tier-H / `LExprSem`
   FBIP Soundness (`pairSwapResetCode`, `pairSwapResetMod`)**, plus `#print axioms` (`<= std3`).
-/

set_option autoImplicit false

namespace LeanQbeTest.T.LcnfResetReuseTest

open LeanQbe.T
open LeanQbe.T.Frontend.C0
open LeanQbe.T.LeanLCNF
open LeanQbe.T.LeanLCNF.Runtime.Ref
open LeanQbe.T.LeanLCNF.Runtime.Spec
open LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum
open LeanQbe.T.LeanLCNF.Sem
open LeanQbe.T.LeanLCNF.Passes
open LeanQbe.T.LeanLCNF.Passes.ResetReuse
open Std.ExtHashMap

/-! ## 1. Constructors, Value Builders, and Inspection Predicates -/

def mkMod (name : String) (decls : List LcDecl) : LcModule :=
  { name := name, roots := decls.map (·.name), decls := decls, externs := [], snaps := [] }

def ctorNil : LcCtor :=
  { name := "List.nil", cidx := 0, size := 0, usize := 0, ssize := 0 }
def ctorCons : LcCtor :=
  { name := "List.cons", cidx := 1, size := 2, usize := 0, ssize := 0 }

def ctorLeaf : LcCtor :=
  { name := "Tree.leaf", cidx := 0, size := 0, usize := 0, ssize := 0 }
def ctorNode : LcCtor :=
  { name := "Tree.node", cidx := 1, size := 3, usize := 0, ssize := 0 }

def ctorErr : LcCtor :=
  { name := "Except.error", cidx := 0, size := 1, usize := 0, ssize := 0 }
def ctorOk : LcCtor :=
  { name := "Except.ok", cidx := 1, size := 1, usize := 0, ssize := 0 }

def ctorPair : LcCtor :=
  { name := "Pair.mk", cidx := 0, size := 2, usize := 0, ssize := 0 }

def pList : List Nat → PVal
  | [] => .ctor 0 [] []
  | x :: xs => .ctor 1 [.nat x, pList xs] []

mutual
/-- Check whether lowered `LcCode` contains `.isShared`. -/
def codeHasIsShared : LcCode → Bool
  | .let_ _ _ (.isShared _) _ => true
  | .let_ _ _ _ k | .oset _ _ _ k | .uset _ _ _ k | .sset _ _ _ _ _ k
  | .setTag _ _ k | .inc _ _ _ k | .dec _ _ _ k | .del _ k => codeHasIsShared k
  | .jp _ _ b k => codeHasIsShared b || codeHasIsShared k
  | .cases _ alts => altsHasIsShared alts
  | .jmp _ _ | .ret _ | .unreach => false

def altsHasIsShared : List (LcPat × LcCode) → Bool
  | [] => false
  | (_, b) :: rest => codeHasIsShared b || altsHasIsShared rest
end

mutual
/-- Check whether lowered `LcCode` contains `.oset`. -/
def codeHasOset : LcCode → Bool
  | .oset _ _ _ _ => true
  | .let_ _ _ _ k | .uset _ _ _ k | .sset _ _ _ _ _ k
  | .setTag _ _ k | .inc _ _ _ k | .dec _ _ _ k | .del _ k => codeHasOset k
  | .jp _ _ b k => codeHasOset b || codeHasOset k
  | .cases _ alts => altsHasOset alts
  | .jmp _ _ | .ret _ | .unreach => false

def altsHasOset : List (LcPat × LcCode) → Bool
  | [] => false
  | (_, b) :: rest => codeHasOset b || altsHasOset rest
end

mutual
/-- Check whether lowered `LcCode` contains `.setTag`. -/
def codeHasSetTag : LcCode → Bool
  | .setTag _ _ _ => true
  | .let_ _ _ _ k | .oset _ _ _ k | .uset _ _ _ k | .sset _ _ _ _ _ k
  | .inc _ _ _ k | .dec _ _ _ k | .del _ k => codeHasSetTag k
  | .jp _ _ b k => codeHasSetTag b || codeHasSetTag k
  | .cases _ alts => altsHasSetTag alts
  | .jmp _ _ | .ret _ | .unreach => false

def altsHasSetTag : List (LcPat × LcCode) → Bool
  | [] => false
  | (_, b) :: rest => codeHasSetTag b || altsHasSetTag rest
end

/-! ## 2. FBIP Benchmark 1: `List.map` (`listMapInc`) -/

/-- `listMapInc xs`: maps `(· + 1)` over `List Nat`. -/
def listMapIncDecl : LcDecl :=
  { name := "listMapInc"
    params := [{ id := 1, ty := .tobject, borrow := false }]
    retTy := .tobject
    body := .cases 1
      [ (.ctor 0 "List.nil",
          .let_ 2 .tobject (.ctor ctorNil []) (.ret (.var 2)))
      , (.ctor 1 "List.cons",
          .let_ 3 .tobject (.oproj 0 1)
            (.let_ 4 .tobject (.oproj 1 1)
              (.let_ 5 .tagged (.lit (.nat 1))
                (.let_ 6 .tobject (.fap "Nat.add" [.var 3, .var 5])
                  (.let_ 7 .tobject (.fap "listMapInc" [.var 4])
                    (.let_ 8 .tobject (.ctor ctorCons [.var 6, .var 7])
                      (.ret (.var 8)))))))) ] }

def listMapIncMod : LcModule := mkMod "ListMapIncMod" [listMapIncDecl]

-- `insertResetReuse` inserts a `.reset`/`.reuse` pair on the `List.cons` cell:
#guard codeHasResetReuse listMapIncDecl.body == false
#guard codeHasResetReuse (insertResetReuse listMapIncDecl.body) == true

-- `fbipCode` (`expandResetReuse ∘ insertResetReuse`) eliminates 100% of `.reset`/`.reuse` and
-- emits `isShared`-guarded in-place `.oset` writes:
#guard codeHasResetReuse (fbipCode listMapIncDecl.body) == false
#guard codeHasIsShared (fbipCode listMapIncDecl.body) == true
#guard codeHasOset (fbipCode listMapIncDecl.body) == true
#guard (fbipMod listMapIncMod).inFbipFragment == true

-- `PEval` execution equivalence on `[]` and `[10, 20, 30]`:
#guard PEval 40 listMapIncMod "listMapInc" [pList []] false ==
  some (.ret (pList []))
#guard PEval 40 (insertResetReuseMod listMapIncMod) "listMapInc" [pList []] false ==
  some (.ret (pList []))
#guard PEval 40 listMapIncMod "listMapInc" [pList [10, 20, 30]] false ==
  some (.ret (pList [11, 21, 31]))
#guard PEval 40 (insertResetReuseMod listMapIncMod) "listMapInc" [pList [10, 20, 30]] false ==
  some (.ret (pList [11, 21, 31]))

theorem listMapInc_insert_peval_eq {fuel : Nat} {args : List PVal} {out : POutcome}
    (hev : PEval fuel listMapIncMod "listMapInc" args false = some out) :
    ∃ fuel', PEval fuel' (insertResetReuseMod listMapIncMod) "listMapInc" args false = some out :=
  insertResetReuse_peval_eq (by decide) (by simp [listMapIncMod, mkMod]) hev

theorem listMapInc_fbip_noResetReuse :
    ∀ d ∈ (fbipMod listMapIncMod).decls, codeHasResetReuse d.body = false :=
  fbipMod_noResetReuse (m := listMapIncMod) (by simp [listMapIncMod, mkMod]; decide)

/-! ## 3. FBIP Benchmark 2: `Tree.insert` (Binary Search Tree Insert) -/

/-- `treeInsert t x`: inserts `x : Nat` into BST `t` (`Tree.leaf` / `Tree.node key left right`). -/
def treeInsertDecl : LcDecl :=
  { name := "treeInsert"
    params := [{ id := 1, ty := .tobject, borrow := false },
               { id := 2, ty := .tobject, borrow := true }]
    retTy := .tobject
    body := .cases 1
      [ (.ctor 0 "Tree.leaf",
          .let_ 3 .tobject (.ctor ctorLeaf [])
            (.let_ 4 .tobject (.ctor ctorLeaf [])
              (.let_ 5 .tobject (.ctor ctorNode [.var 2, .var 3, .var 4])
                (.ret (.var 5)))))
      , (.ctor 1 "Tree.node",
          .let_ 6 .tobject (.oproj 0 1)
            (.let_ 7 .tobject (.oproj 1 1)
              (.let_ 8 .tobject (.oproj 2 1)
                (.let_ 9 .uint8 (.fap "Nat.blt" [.var 2, .var 6])
                  (.cases 9
                    [ (.ctor 1 "Bool.true",
                        .let_ 10 .tobject (.fap "treeInsert" [.var 7, .var 2])
                          (.let_ 11 .tobject (.ctor ctorNode [.var 6, .var 10, .var 8])
                            (.ret (.var 11))))
                    , (.ctor 0 "Bool.false",
                        .let_ 12 .uint8 (.fap "Nat.blt" [.var 6, .var 2])
                          (.cases 12
                            [ (.ctor 1 "Bool.true",
                                .let_ 13 .tobject (.fap "treeInsert" [.var 8, .var 2])
                                  (.let_ 14 .tobject (.ctor ctorNode [.var 6, .var 7, .var 13])
                                    (.ret (.var 14))))
                            , (.ctor 0 "Bool.false",
                                .let_ 15 .tobject (.ctor ctorNode [.var 6, .var 7, .var 8])
                                  (.ret (.var 15))) ])) ]))))) ] }

def treeInsertMod : LcModule := mkMod "TreeInsertMod" [treeInsertDecl]

-- `insertResetReuse` inserts `reset 3 1` and `reuse` across the `Tree.node` branches:
#guard codeHasResetReuse treeInsertDecl.body == false
#guard codeHasResetReuse (insertResetReuse treeInsertDecl.body) == true
#guard codeHasResetReuse (fbipCode treeInsertDecl.body) == false
#guard codeHasIsShared (fbipCode treeInsertDecl.body) == true
#guard codeHasOset (fbipCode treeInsertDecl.body) == true
#guard (fbipMod treeInsertMod).inFbipFragment == true

def pLeaf : PVal := .ctor 0 [] []
def pNode (k : Nat) (l r : PVal) : PVal := .ctor 1 [.nat k, l, r] []

def sampleBst : PVal := pNode 20 (pNode 10 pLeaf pLeaf) (pNode 30 pLeaf pLeaf)
def expectedBst : PVal :=
  pNode 20 (pNode 10 pLeaf pLeaf) (pNode 30 (pNode 25 pLeaf pLeaf) pLeaf)

#guard PEval 50 treeInsertMod "treeInsert" [sampleBst, .nat 25] false ==
  some (.ret expectedBst)
#guard PEval 50 (insertResetReuseMod treeInsertMod) "treeInsert" [sampleBst, .nat 25] false ==
  some (.ret expectedBst)

theorem treeInsert_insert_peval_eq {fuel : Nat} {args : List PVal} {out : POutcome}
    (hev : PEval fuel treeInsertMod "treeInsert" args false = some out) :
    ∃ fuel', PEval fuel' (insertResetReuseMod treeInsertMod) "treeInsert" args false = some out :=
  insertResetReuse_peval_eq (by decide) (by simp [treeInsertMod, mkMod]) hev

theorem treeInsert_fbip_noResetReuse :
    ∀ d ∈ (fbipMod treeInsertMod).decls, codeHasResetReuse d.body = false :=
  fbipMod_noResetReuse (m := treeInsertMod) (by simp [treeInsertMod, mkMod]; decide)

/-! ## 4. FBIP Benchmark 3: `List.reverse` (`listRevAux` + `listReverse`) -/

/-- Tail-recursive `listRevAux xs acc`: reverses `xs` onto `acc` in place when exclusive. -/
def listRevAuxDecl : LcDecl :=
  { name := "listRevAux"
    params := [{ id := 1, ty := .tobject, borrow := false },
               { id := 2, ty := .tobject, borrow := false }]
    retTy := .tobject
    body := .cases 1
      [ (.ctor 0 "List.nil", .ret (.var 2))
      , (.ctor 1 "List.cons",
          .let_ 3 .tobject (.oproj 0 1)
            (.let_ 4 .tobject (.oproj 1 1)
              (.let_ 5 .tobject (.ctor ctorCons [.var 3, .var 2])
                (.let_ 6 .tobject (.fap "listRevAux" [.var 4, .var 5])
                  (.ret (.var 6)))))) ] }

def listReverseDecl : LcDecl :=
  { name := "listReverse"
    params := [{ id := 1, ty := .tobject, borrow := false }]
    retTy := .tobject
    body :=
      .let_ 2 .tobject (.ctor ctorNil [])
        (.let_ 3 .tobject (.fap "listRevAux" [.var 1, .var 2])
          (.ret (.var 3))) }

def listRevMod : LcModule := mkMod "ListRevMod" [listRevAuxDecl, listReverseDecl]

#guard codeHasResetReuse listRevAuxDecl.body == false
#guard codeHasResetReuse (insertResetReuse listRevAuxDecl.body) == true
#guard codeHasResetReuse (fbipCode listRevAuxDecl.body) == false
#guard codeHasIsShared (fbipCode listRevAuxDecl.body) == true
#guard codeHasOset (fbipCode listRevAuxDecl.body) == true
#guard (fbipMod listRevMod).inFbipFragment == true

#guard PEval 50 listRevMod "listReverse" [pList [1, 2, 3, 4]] false ==
  some (.ret (pList [4, 3, 2, 1]))
#guard PEval 50 (insertResetReuseMod listRevMod) "listReverse" [pList [1, 2, 3, 4]] false ==
  some (.ret (pList [4, 3, 2, 1]))

theorem listRev_insert_peval_eq {fuel : Nat} {fn : String} {args : List PVal} {out : POutcome}
    (hev : PEval fuel listRevMod fn args false = some out) :
    ∃ fuel', PEval fuel' (insertResetReuseMod listRevMod) fn args false = some out :=
  insertResetReuse_peval_eq (by decide)
    (by simp [listRevMod, mkMod, listRevAuxDecl, listReverseDecl]) hev

theorem listRev_fbip_noResetReuse :
    ∀ d ∈ (fbipMod listRevMod).decls, codeHasResetReuse d.body = false :=
  fbipMod_noResetReuse (m := listRevMod) (by simp [listRevMod, mkMod]; decide)

/-! ## 5. Cross-Constructor `setTag` Reuse & End-to-End Tier-P / Tier-H / `LExprSem` Proofs -/

/-- Cross-constructor `Except.error e → Except.ok e` reuse (`relaxed = true` emits `upd = true`,
which `expandResetReuse` lowers to `.setTag` + `.oset`). -/
def exceptToOkCode : LcCode :=
  .cases 1
    [ (.ctor 0 "Except.error",
        .let_ 2 .tobject (.oproj 0 1)
          (.let_ 3 .tobject (.ctor ctorOk [.var 2])
            (.ret (.var 3))))
    , (.ctor 1 "Except.ok", .ret (.var 1)) ]

def exceptToOkInserted : LcCode :=
  insertResetReuseWith [ctorErr, ctorOk] [] exceptToOkCode

#guard codeHasResetReuse exceptToOkInserted == true
#guard codeHasResetReuse (expandResetReuse exceptToOkInserted) == false
#guard codeHasSetTag (expandResetReuse exceptToOkInserted) == true
#guard codeHasOset (expandResetReuse exceptToOkInserted) == true

/-- Concrete `.reset` + `.reuse` pair-swap code verified through `expandResetReuse_pwp_sound`,
`expandResetReuse_hModuleOk`, and `expandResetReuse_decl_lowerCode_sound` → `LExpr.wp`. -/
def pairSwapResetCode : LcCode :=
  .let_ 2 .tobject (.oproj 0 1)
    (.let_ 3 .tobject (.oproj 1 1)
      (.let_ 4 .object (.reset 2 1)
        (.let_ 5 .object (.reuse 4 ctorPair false [.var 3, .var 2])
          (.ret (.var 5)))))

def pairSwapResetDecl : LcDecl :=
  { name := "pairSwapReset"
    params := [{ id := 1, ty := .object, borrow := false }]
    retTy := .object
    body := pairSwapResetCode }

def pairSwapResetMod : LcModule := mkMod "PairSwapResetMod" [pairSwapResetDecl]

#guard NoOrphanReuse [] pairSwapResetCode == true
#guard ExpandPureWf pairSwapResetCode == true
#guard ResetContWf pairSwapResetCode == true
#guard codeHasResetReuse (expandResetReuse pairSwapResetCode) == false
#guard codeHasIsShared (expandResetReuse pairSwapResetCode) == true
#guard codeHasOset (expandResetReuse pairSwapResetCode) == true
#guard (expandResetReuseMod pairSwapResetMod).inFbipFragment == true

theorem pairSwapReset_expand_pwp_sound (a b : PVal) (shared : Nat → Bool) :
    PWp (fun _ => none) PEnv.bot PJEnv.empty
      (PValEnv.empty.set 1 (.ctor 0 [a, b] []))
      (fun r => r = .ctor 0 [b, a] []) (fun _ => False)
      (expandResetReuse pairSwapResetCode) := by
  have _ := shared
  refine expandResetReuse_pwp_sound (by decide) (by decide) ?_
  dsimp only [pairSwapResetCode]
  rw [PWpResetOk.eq_1]; dsimp only [PVal.wpResetOk, PVal.wp]
  simp only [PValEnv.set, ↓reduceIte, Option.bind_some, PVal.getObj?, List.getElem?_cons_zero]
  rw [PWpResetOk.eq_1]; dsimp only [PVal.wpResetOk, PVal.wp]
  simp only [PValEnv.set, show (1 : Nat) ≠ 2 by decide, ↓reduceIte, Option.bind_some,
    PVal.getObj?, List.getElem?_cons_succ, List.getElem?_cons_zero]
  rw [PWpResetOk.eq_1]; dsimp only [PVal.wpResetOk]
  refine ⟨0, [a, b], by simp [PValEnv.set], rfl, ?_⟩
  rw [PWpResetOk.eq_1]; dsimp only [PVal.wpResetOk]
  refine ⟨rfl, rfl, rfl, ?_, ?_⟩
  · intro origTag origFields h4
    simp only [PValEnv.set, ↓reduceIte, Option.some.injEq, PVal.ctor.injEq] at h4
    rcases h4 with ⟨rfl, rfl, _⟩
    exact ⟨rfl, Or.inr rfl⟩
  · have h4 : (((PValEnv.empty.set 1 (.ctor 0 [a, b] [])).set 2 a).set 3 b).set 4
        (.ctor 0 [a, b] []) 4 = some (.ctor 0 [a, b] []) := by simp [PValEnv.set]
    have hev : ((((PValEnv.empty.set 1 (.ctor 0 [a, b] [])).set 2 a).set 3 b).set 4
        (.ctor 0 [a, b] [])).evalArgs [.var 3, .var 2] = some [b, a] := by
      simp [PValEnv.evalArgs, PValEnv.evalArg, PValEnv.set]
    have hmk : PVal.mkCtor .object ctorPair [b, a] = some (.ctor 0 [b, a] []) := rfl
    rw [h4, hev]; dsimp only; rw [hmk]; dsimp only
    rw [PWpResetOk.eq_5]
    simp [PValEnv.evalArg, PValEnv.set]

private theorem lcnfObj_wf_of_fields_len {o : LcnfObj} {fs : List (BitVec 64)}
    (hwf : o.Wf) (hlen : fs.length = o.fields.length) :
    ({ o with fields := fs } : LcnfObj).Wf := by
  dsimp only [LcnfObj.Wf, LcnfObj.totalBytes] at hwf ⊢
  rw [hlen]
  exact hwf

private theorem addr_and1_zero_of_wf {o : LcnfObj} (hwf : o.Wf) :
    (o.addr &&& 1#64) = 0#64 := by
  have hmod : o.addr.toNat % 8 = 0 := hwf.2.1
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  rw [show (1 : Nat) % 2 ^ 64 = 1 by decide, Nat.and_one_is_mod]
  omega

/-- Tier-H Perceus specification for `pairSwapReset`:
- When `o.rc = 1#32` (exclusive): reuses `o` **in place** at `o.addr` (`fields := [b, a]`) with
  **zero** allocation (`canAllocBytes` not required);
- When `o.rc = 2#32` (shared): decrements `o.rc` (`2#32 → 1#32`) leaving `o.fields = [a, b]`
  intact, and allocates a fresh `Pair.mk b a` cell at `p ≠ o.addr`. -/
def pairSwapHEnv : HEnv := fun fn as σ Q _ =>
  fn = "pairSwapReset" ∧
  ∃ (o : LcnfObj) (a b : BitVec 64),
    as = [Word.i64 o.addr] ∧ σ.objs = [o] ∧
    o.Wf ∧ o.tag = 0 ∧ o.fields = [a, b] ∧
    (a &&& 1#64) ≠ 0#64 ∧ (b &&& 1#64) ≠ 0#64 ∧
    ((o.rc = 1#32 ∧ Q (Word.i64 o.addr) { σ with objs := [{ o with fields := [b, a] }] }) ∨
     (o.rc = 2#32 ∧ canAllocBytes σ.st ctorPair.byteSize ∧
      ∀ (p : BitVec 64) (st' : RtC0State),
        p ≠ 0#64 → p.toNat % 8 = 0 → p ≠ o.addr → st'.PreservesMeta σ.st →
        let newObj : LcnfObj :=
          { addr := p, rc := 1#32, csSz := ctorPair.byteSize, other := 2, tag := 0,
            fields := [b, a], scalarData := [] }
        Q (Word.i64 p) { σ with st := st', objs := [newObj, { o with rc := 1#32 }] }))

theorem pairSwapReset_hModuleOkFbip : HModuleOkFbip pairSwapHEnv pairSwapResetMod := by
  intro d hd rt as σ Q X _ _ hΔ
  simp only [pairSwapResetMod, mkMod, List.mem_singleton] at hd
  subst hd
  rcases hΔ with ⟨_, o, a, b, rfl, hobjs, hoWf, htag, hfields, haSc, hbSc, hcase⟩
  have htag244 : o.tag ≤ 244 := by omega
  have halign : ¬ ((o.addr &&& 1#64) ≠ 0#64) := by rw [addr_and1_zero_of_wf hoWf]; decide
  dsimp only [pairSwapResetDecl, pairSwapResetCode, HValEnv.bindAll]
  let ρ1 := HValEnv.empty.set 1 .object (Word.i64 o.addr)
  change HWpFbip pairSwapHEnv rt .object HJEnv.empty ρ1 Q X _ σ
  rw [HWpFbip.eq_1]; dsimp only [HVal.wpFbip, HVal.wp]
  have hg1 : ρ1.getBV64? 1 = some o.addr := by
    simp [ρ1, HValEnv.getBV64?, HValEnv.evalArgOwn, HValEnv.set, Word.toBV64?, Word.i64]
  rw [hg1]
  refine ⟨o, by simp [hobjs], rfl, htag244, ⟨by simp [hfields], ?_⟩⟩
  have hf0 : o.fields[0]'(by simp [hfields]) = a := by simp [hfields]
  rw [hf0]
  let ρ2 := ρ1.set 2 .tobject (Word.i64 a)
  change HWpFbip pairSwapHEnv rt .object HJEnv.empty ρ2 Q X _ σ
  rw [HWpFbip.eq_1]; dsimp only [HVal.wpFbip, HVal.wp]
  have hg1_2 : ρ2.getBV64? 1 = some o.addr := by
    simp [ρ2, ρ1, HValEnv.getBV64?, HValEnv.evalArgOwn, HValEnv.set, Word.toBV64?, Word.i64]
  rw [hg1_2]
  refine ⟨o, by simp [hobjs], rfl, htag244, ⟨by simp [hfields], ?_⟩⟩
  have hf1 : o.fields[1]'(by simp [hfields]) = b := by simp [hfields]
  rw [hf1]
  let ρ3 := ρ2.set 3 .tobject (Word.i64 b)
  change HWpFbip pairSwapHEnv rt .object HJEnv.empty ρ3 Q X _ σ
  rw [HWpFbip.eq_1]; dsimp only [HVal.wpFbip]
  have hg1_3 : ρ3.getBV64? 1 = some o.addr := by
    simp [ρ3, ρ2, ρ1, HValEnv.getBV64?, HValEnv.evalArgOwn, HValEnv.set, Word.toBV64?, Word.i64]
  rw [hg1_3]
  refine ⟨0, by simp [hobjs], ?_⟩
  simp only [hobjs, List.getElem_cons_zero]
  refine ⟨trivial, hoWf, htag244, by simp [hfields], ?_⟩
  rcases hcase with ⟨hrc1, hQ⟩ | ⟨hrc2, hcan, hQ⟩
  · rw [ite_eq_left hrc1]
    rw [HResetReleaseFbip.eq_2]
    refine ⟨0, by simp [hobjs], ?_⟩
    simp only [hobjs, List.getElem_cons_zero]
    refine ⟨trivial, htag244, by simp [hfields], ?_⟩
    have hgd0 : o.fields.getD 0 1#64 = a := by simp [hfields]
    rw [hgd0, HDecN.eq_2]
    refine ⟨by simp [HDec1Pre, LcTy.needsRc, haSc], fun σ' hrel => ?_⟩
    simp only [HDec1Rel, LcTy.needsRc, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hrel
    rw [ite_eq_left haSc] at hrel
    subst σ'
    rw [HDecN.eq_1]
    refine ⟨0, by simp [hobjs], ?_⟩
    simp only [hobjs, List.getElem_cons_zero, List.set_cons_zero]
    let o1 : LcnfObj := { o with fields := o.fields.set 0 1#64 }
    refine ⟨trivial, htag244, by simp [hfields], ?_⟩
    rw [HResetReleaseFbip.eq_2]
    refine ⟨0, by simp, ?_⟩
    simp only [List.getElem_cons_zero]
    refine ⟨trivial, htag244, by simp [hfields], ?_⟩
    have hgd1 : o1.fields.getD 1 1#64 = b := by simp [o1, hfields]
    rw [hgd1, HDecN.eq_2]
    refine ⟨by simp [HDec1Pre, LcTy.needsRc, hbSc], fun σ'' hrel2 => ?_⟩
    simp only [HDec1Rel, LcTy.needsRc, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hrel2
    rw [ite_eq_left hbSc] at hrel2
    subst σ''
    rw [HDecN.eq_1]
    refine ⟨0, by simp, ?_⟩
    simp only [List.getElem_cons_zero, List.set_cons_zero]
    let o2 : LcnfObj := { o1 with fields := o1.fields.set 1 1#64 }
    refine ⟨trivial, htag244, by simp [hfields], ?_⟩
    rw [HResetReleaseFbip.eq_1]
    let ρ4 := ρ3.set 4 .object (Word.i64 o.addr)
    change HWpFbip pairSwapHEnv rt .object HJEnv.empty ρ4 Q X _ { σ with objs := [o2] }
    rw [HWpFbip.eq_1]; dsimp only [HVal.wpFbip]
    have hg4 : ρ4.getBV64? 4 = some o.addr := by
      simp [ρ4, HValEnv.getBV64?, HValEnv.evalArgOwn, HValEnv.set, Word.toBV64?, Word.i64]
    have hevArgs : ρ4.evalObjArgs [.var 3, .var 2] = some [b, a] := by
      simp [ρ4, ρ3, ρ2, HValEnv.evalObjArgs, HValEnv.evalArgAt, HValEnv.set,
        LcTy.toTTy, LcTy.width, Word.toBV64?, Word.i64]
    rw [hg4, hevArgs]; dsimp only
    rw [ite_eq_right halign]
    have ho2Wf : o2.Wf :=
      lcnfObj_wf_of_fields_len (lcnfObj_wf_of_fields_len hoWf List.length_set) List.length_set
    refine ⟨0, by simp, ?_⟩
    simp only [List.getElem_cons_zero, List.set_cons_zero, Bool.false_eq_true, ↓reduceIte]
    refine ⟨rfl, ho2Wf, htag244, by decide, by simp [o2, o1, hfields], ?_⟩
    rw [HWpFbip.eq_5]
    have hret5 : (ρ4.set 5 .object (Word.i64 o.addr)).evalArgAt (.var 5) .object =
        some (Word.i64 o.addr) := by
      simp [HValEnv.evalArgAt, HValEnv.set, LcTy.toTTy, LcTy.width, Word.i64]
    rw [hret5]; dsimp only
    simpa [o2, o1, hfields] using hQ
  · have hrcNe1 : o.rc ≠ 1#32 := by rw [hrc2]; decide
    rw [ite_eq_right hrcNe1, HDecN.eq_2]
    refine ⟨?_, fun σ1 hrel => ?_⟩
    · simp only [HDec1Pre, LcTy.needsRc, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      rw [ite_eq_right halign]
      exact ⟨o, by simp [hobjs], rfl, hoWf, fun h1 => absurd h1 hrcNe1⟩
    · rw [HDecN.eq_1]
      simp only [HDec1Rel, LcTy.needsRc, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hrel
      rw [ite_eq_right halign] at hrel
      rcases hrel with ⟨o0, ho0, _, hrc0, _⟩ | ⟨idx, hidx, _, _, hσ1⟩ | hcold
      · simp only [hobjs, List.mem_singleton] at ho0; subst ho0
        rw [hrc2] at hrc0; exact absurd hrc0 (by decide)
      · have hidx0 : idx = 0 := by simp [hobjs] at hidx; omega
        subst hidx0
        simp only [hobjs, List.getElem_cons_zero, List.set_cons_zero, LcnfObj.withRc, hrc2] at hσ1
        have h2sub1 : (2#32 : BitVec 32) - 1#32 = 1#32 := by decide
        rw [h2sub1] at hσ1
        subst hσ1
        let ρ4 := ρ3.set 4 .object (Word.i64 1#64)
        change HWpFbip pairSwapHEnv rt .object HJEnv.empty ρ4 Q X _
          { σ with objs := [{ o with rc := 1#32 }] }
        rw [HWpFbip.eq_1]; dsimp only [HVal.wpFbip]
        have hg4 : ρ4.getBV64? 4 = some 1#64 := by
          simp [ρ4, HValEnv.getBV64?, HValEnv.evalArgOwn, HValEnv.set, Word.toBV64?, Word.i64]
        have hevArgs : ρ4.evalObjArgs [.var 3, .var 2] = some [b, a] := by
          simp [ρ4, ρ3, ρ2, HValEnv.evalObjArgs, HValEnv.evalArgAt, HValEnv.set,
            LcTy.toTTy, LcTy.width, Word.toBV64?, Word.i64]
        rw [hg4, hevArgs]; dsimp only
        rw [ite_eq_left (by decide : ((1#64 : BitVec 64) &&& 1#64) ≠ 0#64)]
        refine ⟨rfl, by decide, by decide, by decide, by decide, hcan, ?_⟩
        intro p st' scal hpNe0 hpMod8 hpFresh hpres _ _ hscalLen
        have hscalNil : scal = [] := List.eq_nil_of_length_eq_zero hscalLen
        subst hscalNil
        have hpNeAddr : p ≠ o.addr := fun heq =>
          hpFresh { o with rc := 1#32 } (by simp) heq.symm
        dsimp only [ctorPair]
        rw [HWpFbip.eq_5]
        have hret5 : (ρ4.set 5 .object (Word.i64 p)).evalArgAt (.var 5) .object =
            some (Word.i64 p) := by
          simp [HValEnv.evalArgAt, HValEnv.set, LcTy.toTTy, LcTy.width, Word.i64]
        rw [hret5]; dsimp only
        exact hQ p st' hpNe0 hpMod8 hpNeAddr hpres
      · rcases hcold with ⟨_, _, _, _, ⟨obj, hobj, _, hrc1⟩, _⟩
        simp only [hobjs, List.mem_singleton] at hobj; subst hobj
        rw [hrc2] at hrc1; exact absurd hrc1 (by decide)

theorem pairSwapReset_expand_hModuleOk :
    HModuleOk pairSwapHEnv (expandResetReuseMod pairSwapResetMod) :=
  expandResetReuse_hModuleOk (by simp [pairSwapResetMod, mkMod]; decide)
    pairSwapReset_hModuleOkFbip

/-- End-to-end verification from `pairSwapReset_hModuleOkFbip` through `expandResetReuseMod` and
`lowerCode_fbip_sound` directly to `LeanLCNF.LExprSem` (`LExpr.wp`)! -/
theorem pairSwapReset_expand_lowerCode_sound {Γ : Env} {rt : BitVec 64} {R : Mem 64 → Prop}
    {c : LCtx} {n n' : Nat} {e : LExpr} {as : List Word}
    {QH : HPost} {XH : HXPost} {QT : Post [c.retTy.toTTy]} {XT : XPost}
    {ρL : Frontend.C0.VEnv} {JL : JEnv} {σ : HState} {mem : Mem 64}
    (hΓ : HCallEnvOk (expandResetReuseMod pairSwapResetMod) pairSwapHEnv Γ)
    (hret : HEnv.RetTyped (expandResetReuseMod pairSwapResetMod) pairSwapHEnv)
    (hcRet : c.retTy = .object) (hcJps : c.jps = []) (hcLoop : c.loop? = none)
    (hrun : (lowerCode (firstOrderLEnv (expandResetReuseMod pairSwapResetMod)) c
      (expandResetReuseDecl pairSwapResetDecl).body).run n = .ok (e, n'))
    (hsim : HSimInv pairSwapHEnv rt R c n QH XH QT XT
      HJEnv.empty (HValEnv.empty.bindAll pairSwapResetDecl.params as) ρL JL)
    (hinv : HInv rt σ) (hpm : paramsMatch pairSwapResetDecl.params as)
    (hspec : pairSwapHEnv "pairSwapReset" as σ QH XH)
    (hm : (HState.mem rt σ ⋆ R) mem) :
    LExpr.wp Γ QT XT e ρL JL mem :=
  expandResetReuse_decl_lowerCode_sound (m := pairSwapResetMod) (d := pairSwapResetDecl)
    (by simp [pairSwapResetMod, mkMod]; decide) pairSwapReset_hModuleOkFbip
    (by decide) hΓ hret (by simp [pairSwapResetMod, mkMod]) hcRet
    (by rw [hcJps]; decide) hrun hsim
    (fun lbl hlbl => by rw [hcLoop] at hlbl; cases hlbl)
    hinv hpm hspec hm

/-! ## 6. Axiom Audit (`<= std3`) -/

#print axioms insertResetReuse_sound
#print axioms insertResetReuse_pwp_sound
#print axioms insertResetReuse_pModuleOk
#print axioms insertResetReuse_pModuleOkIdx
#print axioms insertResetReuse_peval_sound
#print axioms insertResetReuse_peval_eq
#print axioms insertResetReuse_noOrphanReuse
#print axioms fbipCode_noResetReuse
#print axioms fbipMod_noResetReuse
#print axioms expandResetReuse_pwp_sound
#print axioms expandResetReuse_pModuleOk
#print axioms expandResetReuse_pModuleOkIdx
#print axioms expandResetReuse_sound
#print axioms expandResetReuse_hwpFbip_sound
#print axioms expandResetReuse_hwp_sound
#print axioms expandResetReuse_hModuleOk
#print axioms expandResetReuse_hModuleOkIdx
#print axioms lowerCode_fbip_sound
#print axioms expandResetReuse_lowerCode_sound
#print axioms expandResetReuse_decl_lowerCode_sound
#print axioms expandResetReuse_decl_lowerCode_sound_idx
#print axioms listMapInc_insert_peval_eq
#print axioms treeInsert_insert_peval_eq
#print axioms listRev_insert_peval_eq
#print axioms pairSwapReset_expand_pwp_sound
#print axioms pairSwapReset_expand_hModuleOk
#print axioms pairSwapReset_expand_lowerCode_sound

end LeanQbeTest.T.LcnfResetReuseTest
