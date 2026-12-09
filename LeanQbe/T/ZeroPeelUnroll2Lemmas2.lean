module

public import LeanQbe.T.ZeroPeelAffine
public import LeanQbe.T.ZeroPeelUnroll2Lemmas0
public import LeanQbe.T.ZeroPeelUnroll2Lemmas1
public import LeanQbe.T.ZeroPeelLemmas1
public import LeanQbe.T.Wf
public import LeanQbe.T.FlatLemmas
public import LeanQbe.T.TFlatShiftKitLemmas
public import LeanQbe.T.WPLemmas
public import LeanQbe.T.PassFlatKit
import LeanQbe.T.GroupLfpLemmas
import LeanQbe.T.OptUtilLemmas
import LeanQbe.T.OpsLemmas
import LeanQbe.T.Logic.MemLemmas
import Kraken.Mem

/-!
# Soundness Proofs for `LeanQbe.T.ZeroPeelUnroll2` (Part 2A: Shared Helpers & `Scan4` WP)

Proves:
1. BitVec address step algebra (`bv64_shl2_add`, `scanElemAddr_step32`, `scanElemAddr_step64`),
   unconditional 4-slot `u32` memory disjointness (`loadVal_storeMem_u32_disjoint`), and `EnvIvSub`
   invariants relating `matchScan4Body`/`matchPrefixSum4Body` to `checkTrueArm2`.
2. Shared hoisted-base `4×` wide-loop combinator (`hoistBaseWideLoop4_wp`), `matchScan4Body_step`,
   `scan4_true_skip`, `mkScan4Wrapper_wp`, and `unrollScan4Single_wp`.
-/

set_option autoImplicit false

namespace LeanQbe.T

open Std Std.ExtHashMap
open TFlatShiftKit
open ZeroPeel
open PassFlatKit (pushTup_singleton)

namespace ZeroPeelUnroll2

/-! ## Section 1: BitVec Address, Disjoint 4-Slot Memory, & `EnvIvSub` Helpers -/

public theorem bv64_shl2_add (a b : BitVec 64) :
    ((a + b) <<< 2) = (a <<< 2) + (b <<< 2) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_add]
  change ((a.toNat + b.toNat) % 2 ^ 64) <<< 2 % 2 ^ 64 =
    ((a.toNat <<< 2) % 2 ^ 64 + (b.toNat <<< 2) % 2 ^ 64) % 2 ^ 64
  simp only [Nat.shiftLeft_eq]
  have h1 : ((a.toNat + b.toNat) % 2 ^ 64 * 2 ^ 2) % 2 ^ 64 =
      ((a.toNat + b.toNat) * 2 ^ 2) % 2 ^ 64 := by
    rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
  rw [h1, Nat.add_mul, Nat.add_mod]

public theorem scanElemAddr_step32 (b d o : BitVec 64) {iv : BitVec 32} {k : Nat}
    (hk : iv.toNat + k < 2 ^ 32) :
    scanElemAddr b d o ((iv + BitVec.ofNat 32 k).setWidth 64) =
      scanElemAddr b d o (iv.setWidth 64) + BitVec.ofNat 64 (4 * k) := by
  have hSw : (iv + BitVec.ofNat 32 k).setWidth 64 = iv.setWidth 64 + BitVec.ofNat 64 k := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_ofNat]
    have hK32 : k < 2 ^ 32 := by omega
    have hK64 : k < 2 ^ 64 := by omega
    have hI64 : iv.toNat < 2 ^ 64 := by have := iv.isLt; omega
    rw [Nat.mod_eq_of_lt hK32, Nat.mod_eq_of_lt hk,
      Nat.mod_eq_of_lt (by omega : iv.toNat + k < 2 ^ 64),
      Nat.mod_eq_of_lt hI64, Nat.mod_eq_of_lt hK64,
      Nat.mod_eq_of_lt (by omega : iv.toNat + k < 2 ^ 64)]
  delta scanElemAddr; rw [hSw]
  have hComm : iv.setWidth 64 + BitVec.ofNat 64 k + o =
      (iv.setWidth 64 + o) + BitVec.ofNat 64 k := by
    rw [BitVec.add_assoc, BitVec.add_comm (BitVec.ofNat 64 k) o, ← BitVec.add_assoc]
  rw [hComm, bv64_shl2_add, ← BitVec.add_assoc]; congr 1
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftLeft_eq,
    Nat.mod_eq_of_lt (by omega : k < 2 ^ 64), Nat.mul_comm 4 k]

public theorem scanElemAddr_step64 (b d o iv : BitVec 64) (k : Nat) (hk : k < 4) :
    scanElemAddr b d o ((iv + BitVec.ofNat 64 k).setWidth 64) =
      scanElemAddr b d o (iv.setWidth 64) + BitVec.ofNat 64 (4 * k) := by
  have hSw1 : (iv + BitVec.ofNat 64 k).setWidth 64 = iv + BitVec.ofNat 64 k := rfl
  have hSw2 : iv.setWidth 64 = iv := rfl
  delta scanElemAddr; rw [hSw1, hSw2]
  have hComm : iv + BitVec.ofNat 64 k + o = (iv + o) + BitVec.ofNat 64 k := by
    rw [BitVec.add_assoc, BitVec.add_comm (BitVec.ofNat 64 k) o, ← BitVec.add_assoc]
  rw [hComm, bv64_shl2_add, ← BitVec.add_assoc]; congr 1
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftLeft_eq,
    Nat.mod_eq_of_lt (by omega : k < 2 ^ 64), Nat.mul_comm 4 k]

public theorem disjoint_u32_slots (ptr : BitVec 64) {d1 d2 : Nat}
    (hd1 : d1 < 4) (hd2 : d2 < 4) (hne : d1 ≠ d2) :
    ∀ i < 4, ∀ j < 4,
      (ptr + BitVec.ofNat 64 (4 * d1)) + BitVec.ofNat 64 i ≠
      (ptr + BitVec.ofNat 64 (4 * d2)) + BitVec.ofNat 64 j := by
  intro i hi j hj heq
  have hL : (ptr + BitVec.ofNat 64 (4 * d1)) + BitVec.ofNat 64 i =
      ptr + BitVec.ofNat 64 (4 * d1 + i) := by rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have hR : (ptr + BitVec.ofNat 64 (4 * d2)) + BitVec.ofNat 64 j =
      ptr + BitVec.ofNat 64 (4 * d2 + j) := by rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  rw [hL, hR] at heq
  have h1 : BitVec.ofNat 64 (4 * d1 + i) = BitVec.ofNat 64 (4 * d2 + j) := by
    simpa [BitVec.add_comm, BitVec.add_sub_cancel] using congrArg (fun x => x - ptr) heq
  have h2 := congrArg BitVec.toNat h1
  simp only [BitVec.toNat_ofNat] at h2
  rw [Nat.mod_eq_of_lt (by omega : 4 * d1 + i < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : 4 * d2 + j < 2 ^ 64)] at h2
  omega

public theorem loadBytes_storeMem_u32_disjoint (m : Mem 64) (ptr : BitVec 64)
    {d1 d2 : Nat} (hd1 : d1 < 4) (hd2 : d2 < 4) (hne : d1 ≠ d2) (v : BitVec 32) :
    (storeMem m i32 (ptr + BitVec.ofNat 64 (4 * d2)) v).loadBytes
      (ptr + BitVec.ofNat 64 (4 * d1)) 4 =
    m.loadBytes (ptr + BitVec.ofNat 64 (4 * d1)) 4 := by
  rw [storeMem_eq_storeBytes]
  let bs := Int.toBytes i32.bytes ((toBits i32 v).setWidth (8 * i32.bytes)).toInt
  have hLen : bs.length = 4 := Int.toBytes_length 4 _
  simp only [mem_loadBytes_def]; congr 1
  apply List.map_congr_left; intro i hi
  have hi4 : i < 4 := List.mem_range.mp hi
  simp only [mem_storeBytes_def, Std.ExtHashMap.get?_eq_getElem?, Std.ExtHashMap.union_eq,
    Std.ExtHashMap.getElem?_union]
  have hNot : (ptr + BitVec.ofNat 64 (4 * d1)) + BitVec.ofNat 64 i ∉
      bs.At (ptr + BitVec.ofNat 64 (4 * d2)) := fun hMem => by
    obtain ⟨j, hj, heq⟩ := (mem_At_iff bs _ _).1 hMem
    rw [hLen] at hj; exact disjoint_u32_slots ptr hd1 hd2 hne i hi4 j hj heq
  rw [Std.ExtHashMap.getElem?_eq_none hNot, Option.none_or]

public theorem loadVal_storeMem_u32_disjoint (m : Mem 64) (ptr : BitVec 64)
    {d1 d2 : Nat} (hd1 : d1 < 4) (hd2 : d2 < 4) (hne : d1 ≠ d2) (v : BitVec 32) :
    loadVal (storeMem m i32 (ptr + BitVec.ofNat 64 (4 * d2)) v) i32
      (ptr + BitVec.ofNat 64 (4 * d1)) =
    loadVal m i32 (ptr + BitVec.ofNat 64 (4 * d1)) := by
  have hB : i32.bytes = 4 := rfl
  simp only [loadVal, mem_loadInt_def, hB]
  rw [loadBytes_storeMem_u32_disjoint m ptr hd1 hd2 hne v]

public theorem storeOk_storeMem_u32_disjoint (m : Mem 64) (ptr : BitVec 64)
    {d1 d2 : Nat} (hd1 : d1 < 4) (hd2 : d2 < 4) (hne : d1 ≠ d2) (v : BitVec 32) :
    storeOk (storeMem m i32 (ptr + BitVec.ofNat 64 (4 * d2)) v) i32
      (ptr + BitVec.ofNat 64 (4 * d1)) ↔
    storeOk m i32 (ptr + BitVec.ofNat 64 (4 * d1)) := by
  have hB : i32.bytes = 4 := rfl
  simp only [storeOk, mem_loadInt_def, hB]
  rw [loadBytes_storeMem_u32_disjoint m ptr hd1 hd2 hne v]

public theorem denoteArg_var_append {vsPre vsMid vsRest : List ((t : Ty) × Val t)}
    {t : Ty} {v : Val t} {idx : Nat}
    (h : listGet? vsMid idx = some ⟨t, v⟩) :
    denoteArg (vsPre ++ vsMid ++ vsRest) (.var (vsPre.length + idx)) = some (.var v) := by
  have hLt : idx < vsMid.length := by
    rw [listGet?_eq_getElem?] at h
    cases Nat.lt_or_ge idx vsMid.length with
    | inl hlt => exact hlt
    | inr hge => rw [List.getElem?_eq_none hge] at h; cases h
  have hGet : listGet? (vsPre ++ vsMid ++ vsRest) (vsPre.length + idx) = some ⟨t, v⟩ := by
    rw [List.append_assoc, listGet?_eq_getElem?, List.getElem?_append_right (by omega)]
    have hSub : vsPre.length + idx - vsPre.length = idx := by omega
    rw [hSub, List.getElem?_append_left hLt, ← listGet?_eq_getElem?]; exact h
  delta denoteArg lookupV; dsimp only; rw [hGet]; dsimp only; rw [castTy_self]

public theorem denoteArg_getPairAcc_val {vs : List ((t : Ty) × Val t)} (w : Nat) (tAcc : Ty)
    (ivIsSecond : Bool) {args : Tup (Arg K) (pairSig w tAcc ivIsSecond)}
    {pA : Tup (Arg Val) (pairSig w tAcc ivIsSecond)}
    (h : denoteArgs vs args = some pA) :
    ∃ a : Arg Val tAcc, denoteArg vs (getPairAcc w tAcc ivIsSecond args) = some a ∧
      a.val = getPairAccVal w tAcc ivIsSecond (vals pA) := by
  cases ivIsSecond <;> rcases args with ⟨a0, a1, ⟨⟩⟩ <;> rw [denoteArgs_pair_eq] at h
  · cases h0 : denoteArg vs a0 <;> rw [h0] at h
    case none => cases h
    case some v0 =>
      cases h1 : denoteArg vs a1 <;> rw [h1] at h <;> cases h; exact ⟨_, h1, rfl⟩
  · cases h0 : denoteArg vs a0 <;> rw [h0] at h
    case none => cases h
    case some v0 =>
      cases h1 : denoteArg vs a1 <;> rw [h1] at h <;> cases h; exact ⟨v0, h0, rfl⟩

@[expose] public def Sym2IvSub : Sym2 → Sym2 → Prop
  | .iv, s2 => s2 = .iv
  | .const32 c, s2 => s2 = .const32 c
  | .const64 c, s2 => s2 = .const64 c
  | .add32 a b, s2 => match s2 with | .add32 a' b' => Sym2IvSub a a' ∧ Sym2IvSub b b' | _ => False
  | .add64 a b, s2 => match s2 with | .add64 a' b' => Sym2IvSub a a' ∧ Sym2IvSub b b' | _ => False
  | _, _ => True

@[expose] public def NoLoaded : Sym2 → Prop
  | .loadedU32 _ _ _ => False
  | _ => True

public theorem matchInc1Sym2_of_sub {is32 : Bool} {s1 s2 : Sym2}
    (hSub : Sym2IvSub s1 s2) (hm : matchInc1Sym2 is32 s1 = true) :
    matchInc1Sym2 is32 s2 = true := by
  rcases matchInc1Sym2_elim hm with ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩
  · cases s2 with | add32 _ _ => rw [hSub.1, hSub.2]; rfl | _ => nomatch hSub
  · cases s2 with | add32 _ _ => rw [hSub.1, hSub.2]; rfl | _ => nomatch hSub
  · cases s2 with | add64 _ _ => rw [hSub.1, hSub.2]; rfl | _ => nomatch hSub
  · cases s2 with | add64 _ _ => rw [hSub.1, hSub.2]; rfl | _ => nomatch hSub

@[expose] public def EnvIvSub (e1 e2 : Array Sym2) : Prop :=
  e1.size = e2.size ∧
  ∀ i (hi1 : i < e1.size) (hi2 : i < e2.size), Sym2IvSub e1[i] e2[i] ∧ NoLoaded e2[i]

public theorem envIvSub_empty : EnvIvSub #[] #[] :=
  ⟨rfl, fun _ hi _ => by simp at hi⟩

public theorem envIvSub_push_other {e1 e2 : Array Sym2} (hEnv : EnvIvSub e1 e2)
    (s1 : Sym2) (hSub : Sym2IvSub s1 .other) :
    EnvIvSub (e1.push s1) (e2.push .other) := by
  have hSz := hEnv.1
  refine ⟨by simp [hSz], fun i hi1 hi2 => ?_⟩
  if hlt : i < e1.size then
    rw [Array.getElem_push_lt hlt, Array.getElem_push_lt (by omega)]; exact hEnv.2 i hlt (by omega)
  else
    have hEq1 : i = e1.size := by simp at hi1; omega
    subst hEq1; rw [Array.getElem_push_eq]
    have hR : (e2.push .other)[e1.size]'hi2 = .other := by simp [hSz]
    rw [hR]; exact ⟨hSub, trivial⟩

public theorem argToSym2_ivSub {is32 ivIsSecond : Bool} {tAcc : Ty} {e1 e2 : Array Sym2}
    (hEnv : EnvIvSub e1 e2) {t : Ty} (a : Arg K t) :
    Sym2IvSub (argToSym2 is32 ivIsSecond tAcc e1 a) (argToSym2 is32 ivIsSecond tAcc e2 a) ∧
    NoLoaded (argToSym2 is32 ivIsSecond tAcc e2 a) := by
  have hSz := hEnv.1
  cases a with
  | imm v =>
    cases t with
    | bits w =>
      if h64 : w = 64 then subst h64; exact ⟨rfl, trivial⟩
      else if h32 : w = 32 then subst h32; exact ⟨rfl, trivial⟩
      else
        rw [argToSym2_imm_bits_ne is32 ivIsSecond tAcc e1 h64 h32 v,
          argToSym2_imm_bits_ne is32 ivIsSecond tAcc e2 h64 h32 v]
        exact ⟨trivial, trivial⟩
    | _ => exact ⟨trivial, trivial⟩
  | var idx =>
    dsimp only [K] at idx
    rw [argToSym2_var is32 ivIsSecond tAcc e1, argToSym2_var is32 ivIsSecond tAcc e2]
    dsimp only; rw [hSz]
    if hlt : idx < e2.size then
      simp only [hlt, ↓reduceIte]
      rw [getElem!_pos e1 _ (by omega), getElem!_pos e2 _ (by omega)]
      have h := hEnv.2 (e1.size - 1 - idx) (by omega) (by omega)
      simpa [hSz] using h
    else
      simp only [hlt, ↓reduceIte]
      have hRefl : ∀ s : Sym2, Sym2IvSub s s := fun s => by
        induction s with
        | add32 _ _ iha ihb | add64 _ _ iha ihb => exact ⟨iha, ihb⟩
        | iv | const32 _ | const64 _ => rfl
        | _ => trivial
      refine ⟨hRefl _, ?_⟩
      cases (idx == pairIvIdx e2.size ivIsSecond)
      · cases (idx == pairAccIdx e2.size ivIsSecond)
        · if hge : e2.size + 2 ≤ idx then
            rw [ite_eq_left hge]
            cases (t == i64)
            · cases (t == i32) <;> trivial
            · trivial
          else rw [ite_eq_right hge]; trivial
        · cases (t == tAcc) <;> trivial
      · cases ((is32 && t == i32) || (!is32 && t == i64)) <;> trivial

private theorem evalSym2Op_len (is32 ivIsSecond : Bool) (tAcc : Ty) (env : Array Sym2)
    {ts : List Ty} (op : Op K ts) :
    (evalSym2Op is32 ivIsSecond tAcc env op).length = ts.length := by
  cases ts with
  | nil => rfl
  | cons _ ts' =>
    cases ts' with
    | cons _ _ => rw [evalSym2Op_cons2, List.length_map]
    | nil => rw [evalSym2Op_singleton]; rfl

public theorem evalSym2Op_ivSub {is32 ivIsSecond : Bool} {tAcc : Ty} {e1 e2 : Array Sym2}
    (hEnv : EnvIvSub e1 e2) {ts : List Ty} (op : Op K ts) :
    EnvIvSub (e1 ++ (evalSym2Op is32 ivIsSecond tAcc e1 op).toArray)
      (e2 ++ (evalSym2Op is32 ivIsSecond tAcc e2 op).toArray) := by
  have hSz := hEnv.1
  have hL1 := evalSym2Op_len is32 ivIsSecond tAcc e1 op
  have hL2 := evalSym2Op_len is32 ivIsSecond tAcc e2 op
  have hItem : ∀ j (hj1 : j < (evalSym2Op is32 ivIsSecond tAcc e1 op).length)
      (hj2 : j < (evalSym2Op is32 ivIsSecond tAcc e2 op).length),
      Sym2IvSub (evalSym2Op is32 ivIsSecond tAcc e1 op)[j]
        (evalSym2Op is32 ivIsSecond tAcc e2 op)[j] ∧
      NoLoaded (evalSym2Op is32 ivIsSecond tAcc e2 op)[j] := by
    intro j hj1 hj2
    cases ts with
    | nil => rw [hL1] at hj1; nomatch hj1
    | cons t tsRest =>
      cases tsRest with
      | cons _ _ =>
        simp only [evalSym2Op_cons2] at hj1 hj2 ⊢; rw [List.getElem_map]; exact ⟨trivial, trivial⟩
      | nil =>
        have hj0 : j = 0 := by rw [hL1] at hj1; simp at hj1; omega
        subst hj0
        simp only [evalSym2Op_singleton, List.getElem_cons_zero]
        have hNo2 : NoLoaded ((evalSym2Op1 is32 ivIsSecond tAcc e2 op).getD .other) := by
          cases h2 : evalSym2Op1 is32 ivIsSecond tAcc e2 op with
          | none => trivial
          | some s2 =>
            exact evalSym2Op1_elim (P := fun _ s => NoLoaded s)
              (fun _ => trivial) (fun a _ => (argToSym2_ivSub hEnv a).2)
              (fun _ _ _ => trivial) (fun _ _ => trivial) (fun _ _ _ _ _ _ => trivial)
              (fun _ _ => trivial) (fun _ _ _ _ => trivial) (fun _ _ _ _ _ _ _ _ => trivial)
              (fun _ _ _ _ _ _ _ => trivial) (fun _ _ _ _ _ _ _ _ => trivial)
              (fun _ _ _ _ _ _ _ _ => trivial) (fun _ _ _ _ _ _ _ _ => trivial) op h2
        refine ⟨?_, hNo2⟩
        cases h1 : evalSym2Op1 is32 ivIsSecond tAcc e1 op with
        | none => trivial
        | some s1 =>
          exact evalSym2Op1_elim
            (P := fun op' s1' =>
              Sym2IvSub s1' ((evalSym2Op1 is32 ivIsSecond tAcc e2 op').getD .other))
            (fun _ => trivial)
            (fun a ht => by rw [evalSym2Op1_copy_eq e2 a ht]; exact (argToSym2_ivSub hEnv a).1)
            (fun _ _ _ => trivial)
            (fun a b => by
              rw [evalSym2Op1_add64_eq]
              exact ⟨(argToSym2_ivSub hEnv a).1, (argToSym2_ivSub hEnv b).1⟩)
            (fun _ _ _ _ _ _ => trivial)
            (fun a b => by
              have ha := argToSym2_ivSub (is32 := is32) (ivIsSecond := ivIsSecond)
                (tAcc := tAcc) hEnv a
              have hb := argToSym2_ivSub (is32 := is32) (ivIsSecond := ivIsSecond)
                (tAcc := tAcc) hEnv b
              rw [evalSym2Op1_add32_noLoaded is32 ivIsSecond tAcc e2 a b
                (fun _ _ _ h => by have hn := ha.2; rw [h] at hn; exact hn)
                (fun _ _ _ h => by have hn := hb.2; rw [h] at hn; exact hn)]
              exact ⟨ha.1, hb.1⟩)
            (fun _ _ _ _ => trivial) (fun _ _ _ _ _ _ _ _ => trivial)
            (fun _ _ _ _ _ _ _ => trivial) (fun _ _ _ _ _ _ _ _ => trivial)
            (fun _ _ _ _ _ _ _ _ => trivial) (fun _ _ _ _ _ _ _ _ => trivial) op h1
  refine ⟨by simp [hSz, hL1, hL2], fun i hi1 hi2 => ?_⟩
  if hlt : i < e1.size then
    rw [Array.getElem_append_left hlt, Array.getElem_append_left (by omega)]
    exact hEnv.2 i hlt (by omega)
  else
    rw [Array.getElem_append_right (Nat.le_of_not_lt hlt),
      Array.getElem_append_right (by omega : e2.size ≤ i)]
    simp only [hSz]
    have hSub1 : i - e2.size < (evalSym2Op is32 ivIsSecond tAcc e1 op).length := by
      simp only [Array.size_append, List.size_toArray] at hi1; omega
    exact hItem (i - e2.size) hSub1 (by omega)

/-! ## Section 2: Shared Hoisted-Base `4×` Wide-Loop Combinator (`hoistBaseWideLoop4_wp`) -/

public theorem hoistBaseWideLoop4_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {vs : List ((t : Ty) × Val t)} {ls : List ((ts : List Ty) × Cont ts)}
    {is32 ivIsSecond isLt : Bool} {tAcc : Ty}
    {initArgs : Tup (Arg K) (pairSig (if is32 then 32 else 64) tAcc ivIsSecond)}
    {initA : Tup (Arg Val) (pairSig (if is32 then 32 else 64) tAcc ivIsSecond)}
    {bnd : Arg K (.bits (if is32 then 32 else 64))}
    {bndA : Arg Val (.bits (if is32 then 32 else 64))}
    {baseArg : Arg K i64} {bA : Arg Val i64} {baseDisp : BitVec 64}
    {body wideBody : TFlat rs} {m : Mem 64}
    (hInit : denoteArgs vs initArgs = some initA)
    (hBnd : denoteArg vs bnd = some bndA)
    (hBase : denoteArg vs baseArg = some bA)
    (hFlsJ0 : zpJumps 0 (stripJnzFalse body) = 0)
    (hArm : checkTrueArm2 is32 ivIsSecond tAcc #[] (stripJnzTrue body) = true)
    (hStepTrue : ∀ (J : Cont (pairSig (if is32 then 32 else 64) tAcc ivIsSecond))
      (iv : BitVec (if is32 then 32 else 64)) (acc : Val tAcc) (m' : Mem 64),
      cmpBoundOk2 _ isLt iv bndA.val →
      wp Γ Q X (denote Val Cont body (pushTup (mkPairVal _ tAcc ivIsSecond iv acc) vs)
        (⟨_, J⟩ :: ls)) m' →
      wp Γ Q X (denote Val Cont (stripJnzTrue body)
        (pushTup (mkPairVal _ tAcc ivIsSecond iv acc) vs) (⟨_, J⟩ :: ls)) m')
    (hStepFalse : ∀ (J : Cont (pairSig (if is32 then 32 else 64) tAcc ivIsSecond))
      (iv : BitVec (if is32 then 32 else 64)) (acc : Val tAcc) (m' : Mem 64),
      ¬ cmpBoundOk2 _ isLt iv bndA.val →
      wp Γ Q X (denote Val Cont body (pushTup (mkPairVal _ tAcc ivIsSecond iv acc) vs)
        (⟨_, J⟩ :: ls)) m' →
      wp Γ Q X (denote Val Cont (stripJnzFalse body)
        (pushTup (mkPairVal _ tAcc ivIsSecond iv acc) vs) (⟨_, J⟩ :: ls)) m')
    (hwp : wp Γ Q X (denote Val Cont
      (.group (sig := [pairSig (if is32 then 32 else 64) tAcc ivIsSecond]) (.cons body .nil)
        (.jump (ts := pairSig (if is32 then 32 else 64) tAcc ivIsSecond) 0 initArgs)) vs ls) m)
    (hWideStep :
      ∀ (JLoop JWide JDoWhile JExit : Cont (pairSig (if is32 then 32 else 64) tAcc ivIsSecond))
        (vs4 : List ((t : Ty) × Val t))
        (iv : BitVec (if is32 then 32 else 64)) (acc : Val tAcc) (cCan4 : Bool) (m' : Mem 64),
        vs4.length = 4 →
        iv.toNat + 4 ≤ bndA.val.toNat →
        JLoop (mkPairVal _ tAcc ivIsSecond iv acc) m' →
        (∀ xs m'', JLoop xs m'' →
          wp Γ Q X (denote Val Cont body (pushTup xs vs) (⟨_, JLoop⟩ :: ls)) m'') →
        (∀ iv' acc' m'', ¬ cmpBoundOk2 _ isLt iv' bndA.val →
          JLoop (mkPairVal _ tAcc ivIsSecond iv' acc') m'' →
          JExit (mkPairVal _ tAcc ivIsSecond iv' acc') m'') →
        (∀ (ivEnd : BitVec (if is32 then 32 else 64)) (accEnd : Val tAcc) (mEnd : Mem 64),
          iv.toNat < ivEnd.toNat → ivEnd.toNat ≤ bndA.val.toNat →
          JLoop (mkPairVal _ tAcc ivIsSecond ivEnd accEnd) mEnd →
          JWide (mkPairVal _ tAcc ivIsSecond ivEnd accEnd) mEnd) →
        wp Γ Q X (denote Val Cont wideBody
          (⟨.bool, cCan4⟩ ::
            pushTup (mkPairVal _ tAcc ivIsSecond iv acc)
              ((⟨i64, bA.val + baseDisp⟩ :: vs4) ++ vs))
          (⟨_, JWide⟩ :: ⟨_, JDoWhile⟩ :: ⟨_, JExit⟩ :: ls)) m') :
    wp Γ Q X (denote Val Cont
      (mkDoWhileTail2 (if is32 then 32 else 64) tAcc ivIsSecond isLt bnd body
        (.let_ (op2 (.cmp (if isLt then .ult else .ule) (.bits (if is32 then 32 else 64)) .bool rfl)
            (getPairIv _ tAcc ivIsSecond initArgs) bnd)
          (.jnz (.var 0)
            (.let_ (op2 (.sub (.bits (if is32 then 32 else 64))) (tArgShift 1 bnd)
                (tArgShift 1 (getPairIv _ tAcc ivIsSecond initArgs)))
              (.let_ (op2 (.cmp .uge (.bits (if is32 then 32 else 64)) .bool rfl) (.var 0)
                  (.imm (BitVec.ofNat (if is32 then 32 else 64) 4)))
                (.jnz (.var 0)
                  (.let_ (op2 (.sub (.bits (if is32 then 32 else 64))) (tArgShift 3 bnd)
                      (.imm (BitVec.ofNat (if is32 then 32 else 64) 4)))
                    (.let_ (op2 (.add i64) (tArgShift 4 baseArg) (.imm baseDisp))
                      (.group (sig := [pairSig (if is32 then 32 else 64) tAcc ivIsSecond])
                        (.cons
                          (.let_ (op2 (.cmp .ule (.bits (if is32 then 32 else 64)) .bool rfl)
                              (.var (pairIvIdx 0 ivIsSecond)) (.var 3))
                            (.jnz (.var 0) wideBody
                              (.let_ (op2 (.cmp (if isLt then .ult else .ule)
                                    (.bits (if is32 then 32 else 64)) .bool rfl)
                                  (.var (pairIvIdx 0 ivIsSecond + 1)) (tArgShift 8 bnd))
                                (.jnz (.var 0)
                                  (.jump (ts := pairSig (if is32 then 32 else 64) tAcc ivIsSecond) 1
                                    (mkPairTup (if is32 then 32 else 64) tAcc ivIsSecond
                                      (.var (pairIvIdx 0 ivIsSecond + 2))
                                      (.var (pairAccIdx 0 ivIsSecond + 2))))
                                  (.jump (ts := pairSig (if is32 then 32 else 64) tAcc ivIsSecond) 2
                                    (mkPairTup (if is32 then 32 else 64) tAcc ivIsSecond
                                      (.var (pairIvIdx 0 ivIsSecond + 2))
                                      (.var (pairAccIdx 0 ivIsSecond + 2))))))))
                          .nil)
                        (.jump (ts := pairSig (if is32 then 32 else 64) tAcc ivIsSecond) 0
                          (shiftTupAbove 0 5 initArgs)))))
                  (.jump (ts := pairSig (if is32 then 32 else 64) tAcc ivIsSecond) 0
                    (shiftTupAbove 0 3 initArgs)))))
            (.jump (ts := pairSig (if is32 then 32 else 64) tAcc ivIsSecond) 1
              (shiftTupAbove 0 1 initArgs)))))
      vs ls) m := by
  let w := if is32 then 32 else 64
  let sig := pairSig w tAcc ivIsSecond
  have hwEq : w = 32 ∨ w = 64 := by cases is32 <;> simp [w]
  refine countedWrapperEntry_wp (u := 4) (Nat.le_refl 4) hInit hBnd hFlsJ0 hArm hStepTrue hStepFalse
    hwp ?_
  intro JLoop JDoWhile JExit vs3 hVs3Len huW huBnd hInitLe hJInit hLoopStep hExitOk hDwOk
  let lim := bndA.val - BitVec.ofNat w 4
  let vs4 : List ((t : Ty) × Val t) := ⟨.bits w, lim⟩ :: vs3
  have hVs4Len : vs4.length = 4 := by simp [vs4, hVs3Len]
  have hBase4 : denoteArg (vs4 ++ vs) (tArgShift 4 baseArg) = some bA := by
    rw [← hVs4Len]; simpa [hBase] using denoteArg_shiftArgAbove [] vs4 vs baseArg
  have hDisp4 : denoteArg (vs4 ++ vs) (.imm baseDisp : Arg K i64) = some (.imm baseDisp) := rfl
  rw [wp_let_op2, hBase4, hDisp4]
  change (OpCode.add i64).wp (bA.val, baseDisp, ()) _
  dsimp only [OpCode.wp, lift2]; rw [pushTup_singleton (t := i64)]
  let basePtr : BitVec 64 := bA.val + baseDisp
  let vs5 : List ((t : Ty) × Val t) := ⟨i64, basePtr⟩ :: vs4
  have hVs5Len : vs5.length = 5 := by simp [vs5, hVs4Len]
  let vsAll := vs5 ++ vs
  let ls2 : List ((ts : List Ty) × Cont ts) := ⟨sig, JDoWhile⟩ :: ⟨sig, JExit⟩ :: ls
  have hG5 := ctx_diagV_of_vs (vs := vsAll); have hD2 := ctx_monoD_of_ls (ls := ls2)
  have hRelV5 := ctxRel_refl_vs (vs := vsAll); have hRelL2 := ctxRel_refl_ls (ls := ls2)
  rw [denote_group_eq]
  let wb : TFlat rs :=
    .let_ (op2 (.cmp .ule (.bits w) .bool rfl) (.var (pairIvIdx 0 ivIsSecond)) (.var 3))
      (.jnz (.var 0) wideBody
        (.let_ (op2 (.cmp (if isLt then .ult else .ule) (.bits w) .bool rfl)
            (.var (pairIvIdx 0 ivIsSecond + 1)) (tArgShift 8 bnd))
          (.jnz (.var 0)
            (.jump (ts := sig) 1
              (mkPairTup w tAcc ivIsSecond (.var (pairIvIdx 0 ivIsSecond + 2))
                (.var (pairAccIdx 0 ivIsSecond + 2))))
            (.jump (ts := sig) 2
              (mkPairTup w tAcc ivIsSecond (.var (pairIvIdx 0 ivIsSecond + 2))
                (.var (pairAccIdx 0 ivIsSecond + 2)))))))
  let wbBodies : Tup Cont [sig] → Blocks Val Cont rs [sig] := fun Js =>
    denoteB Val Cont (.cons (ts := sig) wb .nil) vsAll (pushTup Js ls2)
  have hWfWb (Js₁ Js₂ : Tup Cont [sig]) :=
    denoteB_wf (.cons (ts := sig) wb .nil) hRelV5 (ctxRel_pushTup Js₁ Js₂ hRelL2)
  change wp Γ Q X (Expr.group wbBodies (fun Js =>
    denote Val Cont (.jump (ts := sig) 0 (shiftTupAbove 0 5 initArgs)) vsAll (pushTup Js ls2))) m
  rw [wp_group_iff hG5 hD2 hWfWb (fun Js₁ Js₂ =>
    denote_wf (.jump (ts := sig) 0 (shiftTupAbove 0 5 initArgs)) hRelV5
      (ctxRel_pushTup Js₁ Js₂ hRelL2))]
  let JWide : Cont sig := (lfp Γ Q X wbBodies).fst
  have hPushW : pushTup (lfp Γ Q X wbBodies) ls2 = ⟨sig, JWide⟩ :: ls2 := by
    cases hEq : lfp Γ Q X wbBodies with | mk _ u' => cases u'; dsimp only [JWide]; rw [hEq]; rfl
  have hInit5 : denoteArgs vsAll (shiftTupAbove 0 5 initArgs) = some initA := by
    rw [← hVs5Len]; simpa [vsAll, hInit] using denoteArgs_shiftTupAbove [] vs5 vs initArgs
  rw [hPushW, denote_jump_eq, lookupL_0, hInit5]; dsimp only; rw [wp_jump]
  have hWideInd : ∀ (remN : Nat) (iv : BitVec w) (acc : Val tAcc) (m' : Mem 64),
      iv.toNat ≤ bndA.val.toNat → bndA.val.toNat - iv.toNat = remN →
      JLoop (mkPairVal w tAcc ivIsSecond iv acc) m' →
      JWide (mkPairVal w tAcc ivIsSecond iv acc) m' := by
    intro remN
    refine Nat.strongRecOn (motive := fun remN =>
      ∀ (iv : BitVec w) (acc : Val tAcc) (m' : Mem 64),
        iv.toNat ≤ bndA.val.toNat → bndA.val.toNat - iv.toNat = remN →
        JLoop (mkPairVal w tAcc ivIsSecond iv acc) m' →
        JWide (mkPairVal w tAcc ivIsSecond iv acc) m') remN fun remN ih => by
      intro iv acc m' hLeN hRemEq hJL
      apply (closed_iff Γ Q X (wbBodies (lfp Γ Q X wbBodies)) (lfp Γ Q X wbBodies)).mp
        (lfp_closed hG5 hD2 hWfWb) .here (mkPairVal w tAcc ivIsSecond iv acc) m'
      dsimp only [wbBodies]; rw [denoteB_cons_eq, hPushW]
      change wp Γ Q X (denote Val Cont wb (pushTup (mkPairVal w tAcc ivIsSecond iv acc) vsAll)
        (⟨sig, JWide⟩ :: ls2)) m'
      dsimp only [wb]
      let vsW := pushTup (mkPairVal w tAcc ivIsSecond iv acc) vsAll
      have hdIvW : denoteArg vsW (.var (pairIvIdx 0 ivIsSecond)) =
          some (.var (t := .bits w) iv) := denoteArg_pairIvIdx [] vsAll iv acc
      have hdLimW : denoteArg vsW (.var 3) = some (.var (t := .bits w) lim) := by
        cases ivIsSecond
        · have hP : vsW = ⟨tAcc, acc⟩ :: ⟨.bits w, iv⟩ :: ⟨i64, basePtr⟩ :: ⟨.bits w, lim⟩ ::
              (vs3 ++ vs) := rfl
          rw [hP]; delta denoteArg lookupV; dsimp only [listGet?]; rw [castTy_self]
        · have hP : vsW = ⟨.bits w, iv⟩ :: ⟨tAcc, acc⟩ :: ⟨i64, basePtr⟩ :: ⟨.bits w, lim⟩ ::
              (vs3 ++ vs) := rfl
          rw [hP]; delta denoteArg lookupV; dsimp only [listGet?]; rw [castTy_self]
      rw [wp_let_op2, hdIvW, hdLimW]
      refine liftOp_cmp_args_wp hwEq (o := .ule)
        (a := (.var iv : Arg Val (.bits w))) (b := (.var lim : Arg Val (.bits w))) ?_
      rw [pushTup_singleton (t := Ty.bool), denote_jnz_eq, denoteArg_var0]; dsimp only [wp]
      let cCan4 : Bool := CmpOp.ule.evalBits
        (Arg.var (t := .bits w) iv).val (Arg.var (t := .bits w) lim).val
      have hcCan4 : cCan4 = decide (iv.toNat + 4 ≤ bndA.val.toNat) :=
        ule_sub_iff_nat huW huBnd hLeN
      constructor
      · intro hCan4
        exact hWideStep JLoop JWide JDoWhile JExit vs4 iv acc cCan4 m' hVs4Len
          (of_decide_eq_true (hcCan4.symm.trans hCan4)) hJL hLoopStep hExitOk
          (fun ivEnd accEnd mEnd _ hEndLe hJEnd =>
            ih (bndA.val.toNat - ivEnd.toNat) (by omega) ivEnd accEnd mEnd hEndLe rfl hJEnd)
      · intro _
        have hIv1 : denoteArg (⟨.bool, cCan4⟩ :: vsW) (.var (pairIvIdx 0 ivIsSecond + 1)) =
            some (.var (t := .bits w) iv) := by
          have h := denoteArg_pairIvIdx (ivIsSecond := ivIsSecond) [⟨.bool, cCan4⟩] vsAll iv acc
          cases ivIsSecond <;> simpa [pairIvIdx] using h
        have hBnd8 : denoteArg (⟨.bool, cCan4⟩ :: vsW) (tArgShift 8 bnd) = some bndA := by
          let vPre8 := ⟨.bool, cCan4⟩ :: pushTup (mkPairVal w tAcc ivIsSecond iv acc) vs5
          have hP : ⟨.bool, cCan4⟩ :: vsW = vPre8 ++ vs := by cases ivIsSecond <;> rfl
          have hL : vPre8.length = 8 := by
            dsimp only [vPre8]; rw [List.length_cons, pushTup_length, hVs5Len]
            cases ivIsSecond <;> rfl
          rw [hP, ← hL]; simpa [hBnd] using denoteArg_shiftArgAbove [] vPre8 vs bnd
        rw [wp_let_op2, hIv1, hBnd8]
        refine liftOp_cmp_args_wp hwEq (o := if isLt then .ult else .ule)
          (a := (.var iv : Arg Val (.bits w))) (b := bndA) ?_
        rw [pushTup_singleton (t := Ty.bool), denote_jnz_eq, denoteArg_var0]; dsimp only [wp]
        have hJump2 : ∀ (b : Bool) (J0 : Cont sig) (j : Nat),
            lookupL (⟨sig, JWide⟩ :: ls2) sig j = some J0 →
            J0 (mkPairVal w tAcc ivIsSecond iv acc) m' →
            wp Γ Q X (denote Val Cont (.jump (ts := sig) j
                (mkPairTup w tAcc ivIsSecond (.var (pairIvIdx 0 ivIsSecond + 2))
                  (.var (pairAccIdx 0 ivIsSecond + 2))))
              (⟨.bool, b⟩ :: ⟨.bool, cCan4⟩ :: vsW) (⟨sig, JWide⟩ :: ls2)) m' := by
          intro b J0 j hLook hJ0; rw [denote_jump_eq, hLook]
          have hdI : denoteArg (⟨.bool, b⟩ :: ⟨.bool, cCan4⟩ :: vsW)
              (.var (pairIvIdx 0 ivIsSecond + 2)) = some (.var (t := .bits w) iv) := by
            have h := denoteArg_pairIvIdx (ivIsSecond := ivIsSecond)
              [⟨.bool, b⟩, ⟨.bool, cCan4⟩] vsAll iv acc
            cases ivIsSecond <;> simpa [pairIvIdx] using h
          have hdA : denoteArg (⟨.bool, b⟩ :: ⟨.bool, cCan4⟩ :: vsW)
              (.var (pairAccIdx 0 ivIsSecond + 2)) = some (.var (t := tAcc) acc) := by
            have h := denoteArg_pairAccIdx (ivIsSecond := ivIsSecond)
              [⟨.bool, b⟩, ⟨.bool, cCan4⟩] vsAll iv acc
            cases ivIsSecond <;> simpa [pairAccIdx] using h
          obtain ⟨vArgs, hda, hvEq⟩ := denoteArgs_mkPairTup w tAcc ivIsSecond hdI hdA
          rw [hda]; dsimp only; rw [wp_jump, hvEq]; exact hJ0
        have hCmpT : ∀ (b : Bool),
            (if isLt then CmpOp.ult else CmpOp.ule).evalBits iv bndA.val = b →
            (b = true → cmpBoundOk2 w isLt iv bndA.val) ∧
            (b = false → ¬ cmpBoundOk2 w isLt iv bndA.val) := by
          intro b hb; refine ⟨fun hT => ?_, fun hF => ?_⟩
          · rw [hT] at hb; cases isLt <;>
              simp [cmpBoundOk2, CmpOp.evalBits, BitVec.ult, BitVec.ule, BitVec.lt_def,
                BitVec.le_def] at hb ⊢ <;> exact hb
          · rw [hF] at hb; cases isLt <;>
              simp [cmpBoundOk2, CmpOp.evalBits, BitVec.ult, BitVec.ule, BitVec.lt_def,
                BitVec.le_def] at hb ⊢ <;> omega
        refine ⟨fun ht => hJump2 _ JDoWhile 1 (lookupL_1 _ _ _)
          (hDwOk iv acc m' ((hCmpT true ht).1 rfl) hJL),
          fun hf => hJump2 _ JExit 2
            (by dsimp only [ls2, lookupL, listGet?]; exact castListTy_self _ _)
            (hExitOk iv acc m' ((hCmpT false hf).2 rfl) hJL)⟩
  rw [← mkPairVal_eta w tAcc ivIsSecond (vals initA)] at hJInit ⊢
  exact hWideInd _ _ _ m hInitLe rfl hJInit

/-! ## Section 3: `matchScan4Body` Spec & `unrollScan4Single_wp` -/

private theorem matchScan4Tail_fields {ivIsSecond isLt : Bool} {bnd : Arg K i32} :
    ∀ {rs : List Ty} (u : TFlat rs) (env : Array Sym2) (hl : Bool) {sp : Scan4Spec},
      matchScan4Tail ivIsSecond env hl isLt bnd u = some sp →
      sp.isLt = isLt ∧ sp.bound = bnd
  | _, .let_ op k, _, hl, _, h => by
    rw [matchScan4Tail_let] at h
    cases hp : isTotalPureOp op.code <;> rw [hp] at h
    case false => cases h
    case true => rw [ite_eq_left rfl] at h; exact matchScan4Tail_fields k _ hl h
  | _, .load _ _ k, _, _, _, h => by
    obtain ⟨_, _, _, _, _, _, h'⟩ := matchScan4Tail_load_elim h
    exact matchScan4Tail_fields k _ true h'
  | _, .jump 0 _, _, _, _, h => by
    obtain ⟨_, _, _, _, _, _, _, rfl⟩ := matchScan4Tail_jump0_elim h; exact ⟨rfl, rfl⟩
  | _, .store _ _ _, _, _, _, h | _, .call _ _ _ _, _, _, _, h
  | _, .jnz _ _ _, _, _, _, h | _, .jump (_ + 1) _, _, _, _, h
  | _, .ret _, _, _, _, h | _, .exit _ _, _, _, _, h
  | _, .hlt, _, _, _, h | _, .group _ _, _, _, _, h => by cases h

private theorem matchScan4Tail_checkTrueArm {ivIsSecond isLt : Bool} {bnd : Arg K i32} :
    ∀ {rs : List Ty} (u : TFlat rs) (e1 e2 : Array Sym2) (hl : Bool) {sp : Scan4Spec},
      EnvIvSub e1 e2 →
      matchScan4Tail ivIsSecond e1 hl isLt bnd u = some sp →
      checkTrueArm2 true ivIsSecond .bool e2 u = true
  | _, .let_ op k, _, _, hl, _, hSub, h => by
    rw [matchScan4Tail_let] at h
    cases hp : isTotalPureOp op.code <;> rw [hp] at h
    case false => cases h
    case true =>
      rw [ite_eq_left rfl] at h; rw [checkTrueArm2_let, hp, Bool.true_and]
      exact matchScan4Tail_checkTrueArm k _ _ hl (evalSym2Op_ivSub hSub op) h
  | _, .load _ _ k, _, _, _, _, hSub, h => by
    obtain ⟨_, _, b, d, o, _, h'⟩ := matchScan4Tail_load_elim h
    rw [checkTrueArm2_load]
    exact matchScan4Tail_checkTrueArm k _ _ true
      (envIvSub_push_other hSub (.loadedU32 b d o) trivial) h'
  | _, .jump 0 _, _, e2, _, _, hSub, h => by
    obtain ⟨rfl, _, _, _, _, hInc, _, _⟩ := matchScan4Tail_jump0_elim h
    rw [checkTrueArm2_jump0]; change (if _ : pairSig 32 .bool ivIsSecond =
      pairSig 32 .bool ivIsSecond then _ else false) = true
    rw [dite_eq_left rfl]; exact matchInc1Sym2_of_sub (argToSym2_ivSub hSub _).1 hInc
  | _, .store _ _ _, _, _, _, _, _, h | _, .call _ _ _ _, _, _, _, _, _, h
  | _, .jnz _ _ _, _, _, _, _, _, h | _, .jump (_ + 1) _, _, _, _, _, _, h
  | _, .ret _, _, _, _, _, _, h | _, .exit _ _, _, _, _, _, _, h
  | _, .hlt, _, _, _, _, _, h | _, .group _ _, _, _, _, _, _, h => by cases h

private theorem matchScan4Body_checkTrueArm {ivIsSecond : Bool} :
    ∀ {rs : List Ty} (body : TFlat rs) (e1 e2 : Array Sym2) {sp : Scan4Spec},
      EnvIvSub e1 e2 →
      matchScan4Body ivIsSecond e1 body = some sp →
      checkTrueArm2 true ivIsSecond .bool e2 (stripJnzTrue body) = true
  | _, .let_ op k, _, _, _, hSub, h => by
    rw [matchScan4Body_let] at h
    cases hp : isTotalPureOp op.code <;> rw [hp] at h
    case false => cases h
    case true =>
      rw [ite_eq_left rfl] at h; rw [stripJnzTrue_let, checkTrueArm2_let, hp, Bool.true_and]
      exact matchScan4Body_checkTrueArm k _ _ (evalSym2Op_ivSub hSub op) h
  | _, .jnz _ t _, e1, e2, _, hSub, h => by
    obtain ⟨_, _, _, hm'⟩ := matchScan4Body_jnz_elim h
    rw [stripJnzTrue_jnz]; exact matchScan4Tail_checkTrueArm t e1 e2 false hSub hm'
  | _, .load _ _ _, _, _, _, _, h | _, .store _ _ _, _, _, _, _, h
  | _, .call _ _ _ _, _, _, _, _, h | _, .jump _ _, _, _, _, _, h
  | _, .ret _, _, _, _, _, h | _, .exit _ _, _, _, _, _, h
  | _, .hlt, _, _, _, _, h | _, .group _ _, _, _, _, _, h => by cases h

private theorem matchScan4Tail_spec {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {vsOuter : List ((t : Ty) × Val t)} {lsOuter : List ((ts : List Ty) × Cont ts)}
    {m0 : Mem 64} {ivIsSecond isLt : Bool} {bnd : Arg K i32}
    {iVal : BitVec 32} {accVal : Bool} {JLoop : Cont (pairSig 32 .bool ivIsSecond)} :
    (tf : TFlat rs) → {env : Array Sym2} → {vsLocal : List ((t : Ty) × Val t)} →
    {hasLoad : Bool} → {sp : Scan4Spec} →
    Sym2EnvMatch vsOuter m0 true .bool iVal accVal vsLocal env →
    matchScan4Tail ivIsSecond env hasLoad isLt bnd tf = some sp →
    wp Γ Q X (denote Val Cont tf
      (vsLocal ++ pushTup (mkPairVal 32 .bool ivIsSecond iVal accVal) vsOuter)
      (⟨_, JLoop⟩ :: lsOuter)) m0 →
    ∃ (bA : Arg Val i64) (oVal : BitVec 64) (tgtA : Arg Val i32) (v : BitVec 32),
      denoteArg vsOuter sp.baseArg = some bA ∧
      offVal2 vsOuter sp.off? = some oVal ∧
      denoteArg vsOuter sp.target = some tgtA ∧
      loadVal m0 i32 (scanElemAddr bA.val sp.baseDisp oVal (iVal.setWidth 64)) = some v ∧
      JLoop (mkPairVal 32 .bool ivIsSecond (iVal + 1#32) (accVal || decide (v = tgtA.val))) m0
  | .let_ op k, _, _, _, _, hEnv, hm, hwp => by
    rw [matchScan4Tail_let] at hm
    cases hp : isTotalPureOp op.code <;> rw [hp] at hm
    case false => cases hm
    case true =>
      rw [ite_eq_left rfl] at hm; rw [denote_let_eq] at hwp
      cases hda : denoteArgs _ op.args <;> rw [hda] at hwp
      case none => exact False.elim (wp_hlt_false hwp)
      case some valArgs =>
        dsimp only [Op.wp] at hwp; rw [wp_let] at hwp
        obtain ⟨res, hP, hm', _⟩ := totalPure_let_wp_step2 hEnv op hp hda hwp
        rw [pushTup_append_assoc] at hP; exact matchScan4Tail_spec k hm' hm hP
  | .load _ a k, _, _, _, _, hEnv, hm, hwp => by
    obtain ⟨_, rfl, bArg, disp, o?, hAddr, hm'⟩ := matchScan4Tail_load_elim hm
    rw [denote_load_eq] at hwp
    cases hda : denoteArg _ a <;> rw [hda] at hwp
    case none => exact False.elim (wp_hlt_false hwp)
    case some =>
      dsimp only [wp] at hwp; obtain ⟨v, hlv, hk⟩ := hwp
      obtain ⟨bA, oVal, hdb, hdo, hAddrEq⟩ :=
        matchAddrU32_correct (argToSym2_correct hEnv a hda) hAddr
      exact matchScan4Tail_spec k (sym2EnvMatch_push1 hEnv
        (s := .loadedU32 bArg disp o?) ⟨bA, oVal, v, hdb, hdo, hAddrEq ▸ hlv, rfl⟩) hm' hk
  | .jump 0 args, _, _, _, _, hEnv, hm, hwp => by
    obtain ⟨rfl, bArg, disp, o?, tgt, hInc, hSym, rfl⟩ := matchScan4Tail_jump0_elim hm
    rw [denote_jump_eq, lookupL_0] at hwp
    cases hda : denoteArgs _ args <;> rw [hda] at hwp
    case none => exact False.elim (wp_hlt_false hwp)
    case some vArgs =>
      dsimp only at hwp; rw [wp_jump] at hwp
      obtain ⟨ivA, hdIv, hIvEq⟩ := denoteArg_getPairIv_val 32 .bool ivIsSecond hda
      have hStep := matchInc1Sym2_correct (argToSym2_correct hEnv _ hdIv) hInc
      rw [hIvEq] at hStep
      obtain ⟨accA, hdaAcc, hAccEq⟩ := denoteArg_getPairAcc_val 32 .bool ivIsSecond hda
      have hAccRel := argToSym2_correct hEnv _ hdaAcc; rw [hSym] at hAccRel
      obtain ⟨accB, bA, oVal, tgtA, v, hAccB, hdb, hdo, hdt, hld, hvEq⟩ := hAccRel
      have hValEq : accA.val = (accVal || decide (v = tgtA.val)) := by
        rw [sigma_val_eq hAccB]; exact sigma_val_eq hvEq
      refine ⟨bA, oVal, tgtA, v, hdb, hdo, hdt, hld, ?_⟩
      rw [← mkPairVal_eta 32 .bool ivIsSecond (vals vArgs), hStep, ← hAccEq, hValEq] at hwp
      exact hwp
  | .store _ _ _, _, _, _, _, _, hm, _ | .call _ _ _ _, _, _, _, _, _, hm, _
  | .jnz _ _ _, _, _, _, _, _, hm, _ | .jump (_ + 1) _, _, _, _, _, _, hm, _
  | .ret _, _, _, _, _, _, hm, _ | .exit _ _, _, _, _, _, _, hm, _
  | .hlt, _, _, _, _, _, hm, _ | .group _ _, _, _, _, _, _, hm, _ => by cases hm

private theorem matchScan4Body_step {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {vsOuter : List ((t : Ty) × Val t)} {lsOuter : List ((ts : List Ty) × Cont ts)}
    {m0 : Mem 64} {ivIsSecond : Bool} {sp : Scan4Spec}
    {bndA : Arg Val i32} {iVal : BitVec 32} {accVal : Bool}
    {JLoop : Cont (pairSig 32 .bool ivIsSecond)}
    (hBnd : denoteArg vsOuter sp.bound = some bndA)
    (hCmp : cmpBoundOk2 32 sp.isLt iVal bndA.val) :
    (tf : TFlat rs) → {env : Array Sym2} → {vsLocal : List ((t : Ty) × Val t)} →
    Sym2EnvMatch vsOuter m0 true .bool iVal accVal vsLocal env →
    matchScan4Body ivIsSecond env tf = some sp →
    wp Γ Q X (denote Val Cont tf
      (vsLocal ++ pushTup (mkPairVal 32 .bool ivIsSecond iVal accVal) vsOuter)
      (⟨_, JLoop⟩ :: lsOuter)) m0 →
    ∃ (bA : Arg Val i64) (oVal : BitVec 64) (tgtA : Arg Val i32) (v : BitVec 32),
      denoteArg vsOuter sp.baseArg = some bA ∧
      offVal2 vsOuter sp.off? = some oVal ∧
      denoteArg vsOuter sp.target = some tgtA ∧
      loadVal m0 i32 (scanElemAddr bA.val sp.baseDisp oVal (iVal.setWidth 64)) = some v ∧
      JLoop (mkPairVal 32 .bool ivIsSecond (iVal + 1#32) (accVal || decide (v = tgtA.val))) m0
  | .let_ op k, _, _, hEnv, hm, hwp => by
    rw [matchScan4Body_let] at hm
    cases hp : isTotalPureOp op.code <;> rw [hp] at hm
    case false => cases hm
    case true =>
      rw [ite_eq_left rfl] at hm; rw [denote_let_eq] at hwp
      cases hda : denoteArgs _ op.args <;> rw [hda] at hwp
      case none => exact False.elim (wp_hlt_false hwp)
      case some =>
        dsimp only [Op.wp] at hwp; rw [wp_let] at hwp
        obtain ⟨res, hP, hm', _⟩ := totalPure_let_wp_step2 hEnv op hp hda hwp
        rw [pushTup_append_assoc] at hP; exact matchScan4Body_step hBnd hCmp k hm' hm hP
  | .jnz c t _, env, _, hEnv, hm, hwp => by
    obtain ⟨isLt, bnd, hc, hm'⟩ := matchScan4Body_jnz_elim hm
    obtain ⟨hLtEq, hBndEq⟩ := matchScan4Tail_fields t env false hm'
    rw [denote_jnz_eq] at hwp
    cases hdc : denoteArg _ c <;> rw [hdc] at hwp
    case none => exact False.elim (wp_hlt_false hwp)
    case some cV =>
      dsimp only [wp] at hwp
      have hRel := argToSym2_correct hEnv c hdc; rw [hc] at hRel
      obtain ⟨_, bndA', hdb', hEqC⟩ := hRel
      rw [hBndEq] at hBnd; rw [hBnd] at hdb'; cases hdb'
      have hcTrue : cV.val = true := by
        have hC := sigma_val_eq hEqC; change cV.val = _ at hC
        rw [hC, ← hLtEq]; exact hCmp
      exact matchScan4Tail_spec t hEnv hm' (hwp.1 hcTrue)
  | .load _ _ _, _, _, _, hm, _ | .store _ _ _, _, _, _, hm, _
  | .call _ _ _ _, _, _, _, hm, _ | .jump _ _, _, _, _, hm, _
  | .ret _, _, _, _, hm, _ | .exit _ _, _, _, _, hm, _
  | .hlt, _, _, _, hm, _ | .group _ _, _, _, _, hm, _ => by cases hm

private theorem stripJnzTrue_of_matchScan4 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {vsOuter : List ((t : Ty) × Val t)} {lsOuter : List ((ts : List Ty) × Cont ts)}
    {m0 : Mem 64} {ivIsSecond : Bool} {sp : Scan4Spec}
    {bndA : Arg Val i32} {iVal : BitVec 32} {accVal : Bool}
    {JLoop : Cont (pairSig 32 .bool ivIsSecond)}
    (hBnd : denoteArg vsOuter sp.bound = some bndA)
    (hCmp : cmpBoundOk2 32 sp.isLt iVal bndA.val) :
    (tf : TFlat rs) → {env : Array Sym2} → {vsLocal : List ((t : Ty) × Val t)} →
    Sym2EnvMatch vsOuter m0 true .bool iVal accVal vsLocal env →
    matchScan4Body ivIsSecond env tf = some sp →
    wp Γ Q X (denote Val Cont tf
      (vsLocal ++ pushTup (mkPairVal 32 .bool ivIsSecond iVal accVal) vsOuter)
      (⟨_, JLoop⟩ :: lsOuter)) m0 →
    wp Γ Q X (denote Val Cont (stripJnzTrue tf)
      (vsLocal ++ pushTup (mkPairVal 32 .bool ivIsSecond iVal accVal) vsOuter)
      (⟨_, JLoop⟩ :: lsOuter)) m0
  | .let_ op k, _, _, hEnv, hm, hwp => by
    rw [matchScan4Body_let] at hm
    cases hp : isTotalPureOp op.code <;> rw [hp] at hm
    case false => cases hm
    case true =>
      rw [ite_eq_left rfl] at hm; rw [stripJnzTrue_let, denote_let_eq]
      rw [denote_let_eq] at hwp
      cases hda : denoteArgs _ op.args <;> rw [hda] at hwp
      case none => exact False.elim (wp_hlt_false hwp)
      case some =>
        dsimp only [Op.wp] at hwp ⊢; rw [wp_let] at hwp ⊢
        obtain ⟨res, hP, hm', hBack⟩ := totalPure_let_wp_step2 hEnv op hp hda hwp
        refine hBack _ ?_; rw [pushTup_append_assoc] at hP ⊢
        exact stripJnzTrue_of_matchScan4 hBnd hCmp k hm' hm hP
  | .jnz c t _, env, _, hEnv, hm, hwp => by
    obtain ⟨_, _, hc, hm'⟩ := matchScan4Body_jnz_elim hm
    obtain ⟨hLtEq, hBndEq⟩ := matchScan4Tail_fields t env false hm'
    rw [stripJnzTrue_jnz]; rw [denote_jnz_eq] at hwp
    cases hdc : denoteArg _ c <;> rw [hdc] at hwp
    case none => exact False.elim (wp_hlt_false hwp)
    case some cV =>
      dsimp only [wp] at hwp
      have hRel := argToSym2_correct hEnv c hdc; rw [hc] at hRel
      obtain ⟨_, bndA', hdb', hEqC⟩ := hRel
      rw [hBndEq] at hBnd; rw [hBnd] at hdb'; cases hdb'
      exact hwp.1 (by
        have hC := sigma_val_eq hEqC; change cV.val = _ at hC; rw [hC, ← hLtEq]; exact hCmp)
  | .load _ _ _, _, _, _, hm, _ | .store _ _ _, _, _, _, hm, _
  | .call _ _ _ _, _, _, _, hm, _ | .jump _ _, _, _, _, hm, _
  | .ret _, _, _, _, hm, _ | .exit _ _, _, _, _, hm, _
  | .hlt, _, _, _, hm, _ | .group _ _, _, _, _, hm, _ => by cases hm

private theorem stripJnzFalse_of_matchScan4 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {vsOuter : List ((t : Ty) × Val t)} {lsOuter : List ((ts : List Ty) × Cont ts)}
    {m0 : Mem 64} {ivIsSecond : Bool} {sp : Scan4Spec}
    {bndA : Arg Val i32} {iVal : BitVec 32} {accVal : Bool}
    {JLoop : Cont (pairSig 32 .bool ivIsSecond)}
    (hBnd : denoteArg vsOuter sp.bound = some bndA)
    (hNotCmp : ¬ cmpBoundOk2 32 sp.isLt iVal bndA.val) :
    (tf : TFlat rs) → {env : Array Sym2} → {vsLocal : List ((t : Ty) × Val t)} →
    Sym2EnvMatch vsOuter m0 true .bool iVal accVal vsLocal env →
    matchScan4Body ivIsSecond env tf = some sp →
    wp Γ Q X (denote Val Cont tf
      (vsLocal ++ pushTup (mkPairVal 32 .bool ivIsSecond iVal accVal) vsOuter)
      (⟨_, JLoop⟩ :: lsOuter)) m0 →
    wp Γ Q X (denote Val Cont (stripJnzFalse tf)
      (vsLocal ++ pushTup (mkPairVal 32 .bool ivIsSecond iVal accVal) vsOuter)
      (⟨_, JLoop⟩ :: lsOuter)) m0
  | .let_ op k, _, _, hEnv, hm, hwp => by
    rw [matchScan4Body_let] at hm
    cases hp : isTotalPureOp op.code <;> rw [hp] at hm
    case false => cases hm
    case true =>
      rw [ite_eq_left rfl] at hm; rw [stripJnzFalse_let, denote_let_eq]
      rw [denote_let_eq] at hwp
      cases hda : denoteArgs _ op.args <;> rw [hda] at hwp
      case none => exact False.elim (wp_hlt_false hwp)
      case some =>
        dsimp only [Op.wp] at hwp ⊢; rw [wp_let] at hwp ⊢
        obtain ⟨res, hP, hm', hBack⟩ := totalPure_let_wp_step2 hEnv op hp hda hwp
        refine hBack _ ?_; rw [pushTup_append_assoc] at hP ⊢
        exact stripJnzFalse_of_matchScan4 hBnd hNotCmp k hm' hm hP
  | .jnz c t _, env, _, hEnv, hm, hwp => by
    obtain ⟨_, _, hc, hm'⟩ := matchScan4Body_jnz_elim hm
    obtain ⟨hLtEq, hBndEq⟩ := matchScan4Tail_fields t env false hm'
    rw [stripJnzFalse_jnz]; rw [denote_jnz_eq] at hwp
    cases hdc : denoteArg _ c <;> rw [hdc] at hwp
    case none => exact False.elim (wp_hlt_false hwp)
    case some cV =>
      dsimp only [wp] at hwp
      have hRel := argToSym2_correct hEnv c hdc; rw [hc] at hRel
      obtain ⟨_, bndA', hdb', hEqC⟩ := hRel
      rw [hBndEq] at hBnd; rw [hBnd] at hdb'; cases hdb'
      exact hwp.2 (Bool.eq_false_iff.mpr
        (by have hC := sigma_val_eq hEqC; change cV.val = _ at hC; rw [hC, ← hLtEq]; exact hNotCmp))
  | .load _ _ _, _, _, _, hm, _ | .store _ _ _, _, _, _, hm, _
  | .call _ _ _ _, _, _, _, hm, _ | .jump _ _, _, _, _, hm, _
  | .ret _, _, _, _, hm, _ | .exit _ _, _, _, _, hm, _
  | .hlt, _, _, _, hm, _ | .group _ _, _, _, _, hm, _ => by cases hm

private theorem scan4_true_skip {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {vsOuter : List ((t : Ty) × Val t)} {lsOuter : List ((ts : List Ty) × Cont ts)}
    {ivIsSecond : Bool} {sp : Scan4Spec} {bndA : Arg Val i32} {body : TFlat rs}
    {JLoop : Cont (pairSig 32 .bool ivIsSecond)}
    (hLt : sp.isLt = true)
    (hBnd : denoteArg vsOuter sp.bound = some bndA)
    (hm : matchScan4Body ivIsSecond #[] body = some sp)
    (hLoopStep : ∀ xs m', JLoop xs m' →
      wp Γ Q X (denote Val Cont body (pushTup xs vsOuter) (⟨_, JLoop⟩ :: lsOuter)) m') :
    ∀ (k : Nat) (iv : BitVec 32) (m : Mem 64),
      iv.toNat ≤ bndA.val.toNat → bndA.val.toNat - iv.toNat = k →
      JLoop (mkPairVal 32 .bool ivIsSecond iv true) m →
      JLoop (mkPairVal 32 .bool ivIsSecond bndA.val true) m
  | 0, iv, _, _, _, hJL => by
    have hEq : iv = bndA.val := BitVec.eq_of_toNat_eq (by omega)
    rw [← hEq]; exact hJL
  | k + 1, iv, m, _, _, hJL => by
    have hCmp : cmpBoundOk2 32 sp.isLt iv bndA.val := by
      rw [hLt]; dsimp only [cmpBoundOk2]; simp [BitVec.lt_def]; omega
    obtain ⟨_, _, _, _, _, _, _, _, hNext⟩ :=
      matchScan4Body_step hBnd hCmp body sym2EnvMatch_empty hm (hLoopStep _ m hJL)
    simp only [Bool.true_or] at hNext
    have hNextNat : (iv + 1#32).toNat = iv.toNat + 1 := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]
      have hB := bndA.val.isLt
      rw [Nat.mod_eq_of_lt (by decide : 1 < 2 ^ 32), Nat.mod_eq_of_lt (by omega)]
    exact scan4_true_skip hLt hBnd hm hLoopStep k (iv + 1#32) m (by omega) (by omega) hNext

private def mkScan4Core {rs : List Ty} (ivIsSecond : Bool) (sp : Scan4Spec) (d2 : Nat) : TFlat rs :=
  let ivIdx0 := pairIvIdx 0 ivIsSecond
  let accIdx0 := pairAccIdx 0 ivIsSecond
  let d3 := d2 + 7
  let tgt := tArgShift (d3 + 7) sp.target
  let hitBlk : TFlat rs :=
    if sp.isLt then
      .jump (ts := pairSig 32 .bool ivIsSecond) 3
        (mkPairTup 32 .bool ivIsSecond (tArgShift (d3 + 7) sp.bound) (.imm true))
    else
      .let_ (op2 (.add i32) (.var (d3 + ivIdx0)) (.imm 4#32))
        (.jump (ts := pairSig 32 .bool ivIsSecond) 1
          (mkPairTup 32 .bool ivIsSecond (.var 0) (.imm true)))
  let miss : TFlat rs :=
    .let_ (op2 (.add i32) (.var (d3 + 4 + ivIdx0)) (.imm 4#32))
      (.jump (ts := pairSig 32 .bool ivIsSecond) 1
        (mkPairTup 32 .bool ivIsSecond (.var 0) (.var (d3 + 5 + accIdx0))))
  let cmpChain : TFlat rs :=
    .let_ (op2 (.eq i32) (.var 6) tgt)
      (.jnz (.var 0) (.jump (ts := []) 0 ())
        (.let_ (op2 (.eq i32) (.var 5) (tArgShift 1 tgt))
          (.jnz (.var 0) (.jump (ts := []) 0 ())
            (.let_ (op2 (.eq i32) (.var 4) (tArgShift 2 tgt))
              (.jnz (.var 0) (.jump (ts := []) 0 ())
                (.let_ (op2 (.eq i32) (.var 3) (tArgShift 3 tgt))
                  (.jnz (.var 0) (.jump (ts := []) 0 ()) miss)))))))
  .load i32 (.var 0)
    (.let_ (op2 (.add i64) (.var 1) (.imm 4#64))
      (.load i32 (.var 0)
        (.let_ (op2 (.add i64) (.var 3) (.imm 8#64))
          (.load i32 (.var 0)
            (.let_ (op2 (.add i64) (.var 5) (.imm 12#64))
              (.load i32 (.var 0)
                (.group (sig := [[]]) (.cons hitBlk .nil) cmpChain)))))))

private theorem mkScan4Core_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {vs vs5 vsCore : List ((t : Ty) × Val t)} {ls : List ((ts : List Ty) × Cont ts)}
    {ivIsSecond : Bool} {sp : Scan4Spec}
    {bndA : Arg Val i32} {tgtA : Arg Val i32}
    {iv : BitVec 32} {acc : Bool} {ptr0 : BitVec 64} {v0 v1 v2 v3 : BitVec 32}
    {m' : Mem 64} {d2 : Nat}
    {JWide JDoWhile JExit : Cont (pairSig 32 .bool ivIsSecond)}
    (hLen5 : vs5.length = 5)
    (hLenC : vsCore.length = d2)
    (hHeadC : listGet? vsCore 0 = some ⟨i64, ptr0⟩)
    (hBnd : denoteArg vs sp.bound = some bndA)
    (hTgt : denoteArg vs sp.target = some tgtA)
    (hld0 : loadVal m' i32 ptr0 = some v0)
    (hld1 : loadVal m' i32 (ptr0 + 4#64) = some v1)
    (hld2 : loadVal m' i32 (ptr0 + 8#64) = some v2)
    (hld3 : loadVal m' i32 (ptr0 + 12#64) = some v3)
    (hHitLt : sp.isLt = true →
      (decide (v0 = tgtA.val) || decide (v1 = tgtA.val) ||
        decide (v2 = tgtA.val) || decide (v3 = tgtA.val)) = true →
      JExit (mkPairVal 32 .bool ivIsSecond bndA.val true) m')
    (hHitLe : sp.isLt = false →
      (decide (v0 = tgtA.val) || decide (v1 = tgtA.val) ||
        decide (v2 = tgtA.val) || decide (v3 = tgtA.val)) = true →
      JWide (mkPairVal 32 .bool ivIsSecond (iv + 4#32) true) m')
    (hMiss : decide (v0 = tgtA.val) = false → decide (v1 = tgtA.val) = false →
      decide (v2 = tgtA.val) = false → decide (v3 = tgtA.val) = false →
      JWide (mkPairVal 32 .bool ivIsSecond (iv + 4#32) acc) m') :
    wp Γ Q X (denote Val Cont (mkScan4Core ivIsSecond sp d2)
      (vsCore ++ pushTup (mkPairVal 32 .bool ivIsSecond iv acc) (vs5 ++ vs))
      (⟨pairSig 32 .bool ivIsSecond, JWide⟩ :: ⟨pairSig 32 .bool ivIsSecond, JDoWhile⟩ ::
        ⟨pairSig 32 .bool ivIsSecond, JExit⟩ :: ls)) m' := by
  let sig := pairSig 32 .bool ivIsSecond
  let ivIdx0 := pairIvIdx 0 ivIsSecond
  let accIdx0 := pairAccIdx 0 ivIsSecond
  let vsAll := vs5 ++ vs
  let vsW := pushTup (mkPairVal 32 .bool ivIsSecond iv acc) vsAll
  let ls3 : List ((ts : List Ty) × Cont ts) := ⟨sig, JWide⟩ :: ⟨sig, JDoWhile⟩ :: ⟨sig, JExit⟩ :: ls
  have hw32 : (32 : Nat) = 32 ∨ (32 : Nat) = 64 := Or.inl rfl
  have hShiftPre : ∀ (vsPre : List ((t : Ty) × Val t)) {t : Ty} (a : Arg K t) {aV : Arg Val t},
      denoteArg vs a = some aV → denoteArg (vsPre ++ vs) (tArgShift vsPre.length a) = some aV :=
    fun vsPre _ a _ ha => by simpa [ha] using denoteArg_shiftArgAbove [] vsPre vs a
  have hPtrVar : ∀ (vsPre : List ((t : Ty) × Val t)),
      denoteArg (vsPre ++ (vsCore ++ vsW)) (.var vsPre.length) = some (.var (t := i64) ptr0) :=
    fun vsPre => by
      simpa using denoteArg_var_append (vsPre := vsPre) (vsMid := vsCore) (vsRest := vsW) hHeadC
  delta mkScan4Core; dsimp only
  have hdP0 : denoteArg (vsCore ++ vsW) (.var 0) = some (.var (t := i64) ptr0) := by
    simpa using hPtrVar []
  have hdP1 : denoteArg (⟨i32, v0⟩ :: (vsCore ++ vsW)) (.var 1) = some (.var (t := i64) ptr0) := by
    simpa using hPtrVar [⟨i32, v0⟩]
  have hdP3 : denoteArg (⟨i32, v1⟩ :: ⟨i64, ptr0 + 4#64⟩ :: ⟨i32, v0⟩ :: (vsCore ++ vsW)) (.var 3) =
      some (.var (t := i64) ptr0) := by
    simpa using hPtrVar [⟨i32, v1⟩, ⟨i64, ptr0 + 4#64⟩, ⟨i32, v0⟩]
  have hdP5 : denoteArg (⟨i32, v2⟩ :: ⟨i64, ptr0 + 8#64⟩ :: ⟨i32, v1⟩ :: ⟨i64, ptr0 + 4#64⟩ ::
      ⟨i32, v0⟩ :: (vsCore ++ vsW)) (.var 5) = some (.var (t := i64) ptr0) := by
    simpa using hPtrVar [⟨i32, v2⟩, ⟨i64, ptr0 + 8#64⟩, ⟨i32, v1⟩, ⟨i64, ptr0 + 4#64⟩, ⟨i32, v0⟩]
  rw [denote_load_eq, hdP0]; dsimp only [wp]; refine ⟨v0, hld0, ?_⟩
  rw [wp_let_op2, hdP1]; change (OpCode.add i64).wp (ptr0, 4#64, ()) _
  dsimp only [OpCode.wp, lift2]; rw [pushTup_singleton (t := i64)]
  rw [denote_load_eq, denoteArg_var0]; dsimp only [wp]; refine ⟨v1, hld1, ?_⟩
  rw [wp_let_op2, hdP3]; change (OpCode.add i64).wp (ptr0, 8#64, ()) _
  dsimp only [OpCode.wp, lift2]; rw [pushTup_singleton (t := i64)]
  rw [denote_load_eq, denoteArg_var0]; dsimp only [wp]; refine ⟨v2, hld2, ?_⟩
  rw [wp_let_op2, hdP5]; change (OpCode.add i64).wp (ptr0, 12#64, ()) _
  dsimp only [OpCode.wp, lift2]; rw [pushTup_singleton (t := i64)]
  rw [denote_load_eq, denoteArg_var0]; dsimp only [wp]; refine ⟨v3, hld3, ?_⟩
  let vs7 : List ((t : Ty) × Val t) :=
    [⟨i32, v3⟩, ⟨i64, ptr0 + 12#64⟩, ⟨i32, v2⟩, ⟨i64, ptr0 + 8#64⟩,
     ⟨i32, v1⟩, ⟨i64, ptr0 + 4#64⟩, ⟨i32, v0⟩]
  let vsGrp := vs7 ++ (vsCore ++ vsW)
  have hGG := ctx_diagV_of_vs (vs := vsGrp); have hDG := ctx_monoD_of_ls (ls := ls3)
  have hRelVG := ctxRel_refl_vs (vs := vsGrp); have hRelLG := ctxRel_refl_ls (ls := ls3)
  let d3 := d2 + 7
  let tgt := tArgShift (d3 + 7) sp.target
  let hitBlk : TFlat rs :=
    if sp.isLt then
      .jump (ts := sig) 3 (mkPairTup 32 .bool ivIsSecond (tArgShift (d3 + 7) sp.bound) (.imm true))
    else
      .let_ (op2 (.add i32) (.var (d3 + ivIdx0)) (.imm 4#32))
        (.jump (ts := sig) 1 (mkPairTup 32 .bool ivIsSecond (.var 0) (.imm true)))
  let miss : TFlat rs :=
    .let_ (op2 (.add i32) (.var (d3 + 4 + ivIdx0)) (.imm 4#32))
      (.jump (ts := sig) 1 (mkPairTup 32 .bool ivIsSecond (.var 0) (.var (d3 + 5 + accIdx0))))
  let cmpChain : TFlat rs :=
    .let_ (op2 (.eq i32) (.var 6) tgt)
      (.jnz (.var 0) (.jump (ts := []) 0 ())
        (.let_ (op2 (.eq i32) (.var 5) (tArgShift 1 tgt))
          (.jnz (.var 0) (.jump (ts := []) 0 ())
            (.let_ (op2 (.eq i32) (.var 4) (tArgShift 2 tgt))
              (.jnz (.var 0) (.jump (ts := []) 0 ())
                (.let_ (op2 (.eq i32) (.var 3) (tArgShift 3 tgt))
                  (.jnz (.var 0) (.jump (ts := []) 0 ()) miss)))))))
  change wp Γ Q X (denote Val Cont (.group (sig := [[]]) (.cons hitBlk .nil) cmpChain) vsGrp ls3) m'
  rw [denote_group_eq]
  let hBodies : Tup Cont [[]] → Blocks Val Cont rs [[]] := fun Js =>
    denoteB Val Cont (.cons (ts := []) hitBlk .nil) vsGrp (pushTup Js ls3)
  have hWfH (Js₁ Js₂ : Tup Cont [[]]) :=
    denoteB_wf (.cons (ts := []) hitBlk .nil) hRelVG (ctxRel_pushTup Js₁ Js₂ hRelLG)
  rw [wp_group_iff hGG hDG hWfH (fun Js₁ Js₂ =>
    denote_wf cmpChain hRelVG (ctxRel_pushTup Js₁ Js₂ hRelLG))]
  let JHit : Cont [] := (lfp Γ Q X hBodies).fst
  have hPushH : pushTup (lfp Γ Q X hBodies) ls3 = ⟨[], JHit⟩ :: ls3 := by
    cases hEq : lfp Γ Q X hBodies with | mk _ u' => cases u'; dsimp only [JHit]; rw [hEq]; rfl
  rw [hPushH]
  have hShiftGrp : ∀ (vsExtra : List ((t : Ty) × Val t)) {t : Ty} (a : Arg K t)
      {aV : Arg Val t}, denoteArg vs a = some aV →
      denoteArg (vsExtra ++ vsGrp) (tArgShift (vsExtra.length + (d3 + 7)) a) = some aV := by
    intro vsExtra t a aV ha
    let vsP := vsExtra ++ vs7 ++ vsCore ++ pushTup (mkPairVal 32 .bool ivIsSecond iv acc) vs5
    have hP5 : (pushTup (mkPairVal 32 .bool ivIsSecond iv acc) vs5).length = 7 := by
      rw [pushTup_length, hLen5]; cases ivIsSecond <;> rfl
    have hLenP : vsP.length = vsExtra.length + (d3 + 7) := by simp [vsP, vs7, hLenC, hP5, d3]
    have hW : vsW = pushTup (mkPairVal 32 .bool ivIsSecond iv acc) vs5 ++ vs := by
      cases ivIsSecond <;> rfl
    have hEqP : vsExtra ++ vsGrp = vsP ++ vs := by simp [vsP, vsGrp, hW, List.append_assoc]
    rw [hEqP, ← hLenP]; exact hShiftPre vsP a ha
  have hHitOk : (decide (v0 = tgtA.val) || decide (v1 = tgtA.val) ||
      decide (v2 = tgtA.val) || decide (v3 = tgtA.val)) = true → JHit () m' := by
    intro hAnyHit
    apply (closed_iff Γ Q X (hBodies (lfp Γ Q X hBodies)) (lfp Γ Q X hBodies)).mp
      (lfp_closed hGG hDG hWfH) .here () m'
    dsimp only [hBodies]; rw [denoteB_cons_eq, hPushH]
    change wp Γ Q X (denote Val Cont hitBlk vsGrp (⟨[], JHit⟩ :: ls3)) m'; dsimp only [hitBlk]
    cases hLtC : sp.isLt with
    | true =>
      simp only [↓reduceIte]; rw [denote_jump_eq]
      have hL3 : lookupL (⟨[], JHit⟩ :: ls3) sig 3 = some JExit := by
        dsimp only [ls3, lookupL, listGet?]; exact castListTy_self _ _
      have hBndG : denoteArg vsGrp (tArgShift (d3 + 7) sp.bound) = some bndA := by
        simpa using hShiftGrp [] sp.bound hBnd
      obtain ⟨vArgs, hda, hvEq⟩ := denoteArgs_mkPairTup 32 .bool ivIsSecond hBndG
        (rfl : denoteArg vsGrp (.imm (t := .bool) true) = some (.imm true))
      rw [hL3, hda]; dsimp only; rw [wp_jump, hvEq]; exact hHitLt hLtC hAnyHit
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]; rw [wp_let_op2]
      have hdIvG : denoteArg vsGrp (.var (d3 + ivIdx0)) = some (.var (t := i32) iv) := by
        have hBase7 := denoteArg_pairIvIdx (tAcc := .bool) (ivIsSecond := ivIsSecond)
          (vs7 ++ vsCore) vsAll iv acc
        have hLen : (vs7 ++ vsCore).length = d3 := by simp [vs7, hLenC, d3]
        have hIdx : pairIvIdx (vs7 ++ vsCore).length ivIsSecond = d3 + ivIdx0 := by
          cases ivIsSecond <;> simp [pairIvIdx, ivIdx0, hLen]
        rw [hIdx] at hBase7; simpa [vsGrp, vsW, List.append_assoc] using hBase7
      rw [hdIvG]; change (OpCode.add i32).wp (iv, 4#32, ()) _
      dsimp only [OpCode.wp, lift2]; rw [pushTup_singleton (t := i32), denote_jump_eq, lookupL_1]
      obtain ⟨vArgs, hda, hvEq⟩ := denoteArgs_mkPairTup 32 .bool ivIsSecond
        (denoteArg_var0 _ _ : denoteArg (⟨i32, iv + 4#32⟩ :: vsGrp) (.var 0) = _)
        (rfl : denoteArg (⟨i32, iv + 4#32⟩ :: vsGrp) (.imm (t := .bool) true) = some (.imm true))
      rw [hda]; dsimp only; rw [wp_jump, hvEq]; exact hHitLe hLtC hAnyHit
  have hCmpStep : ∀ (vsEx : List ((t : Ty) × Val t)) {idx : Nat} {vi : BitVec 32}
      {tgtArg : Arg K i32} {kNext : TFlat rs},
      listGet? (vsEx ++ vsGrp) idx = some ⟨i32, vi⟩ →
      tgtArg = tArgShift (vsEx.length + (d3 + 7)) sp.target →
      (decide (vi = tgtA.val) = true → JHit () m') →
      (∀ eB : Bool, decide (vi = tgtA.val) = false →
        wp Γ Q X (denote Val Cont kNext ((⟨.bool, eB⟩ :: vsEx) ++ vsGrp) (⟨[], JHit⟩ :: ls3)) m') →
      wp Γ Q X (denote Val Cont
        (.let_ (op2 (.eq i32) (.var idx) tgtArg) (.jnz (.var 0) (.jump (ts := []) 0 ()) kNext))
        (vsEx ++ vsGrp) (⟨[], JHit⟩ :: ls3)) m' := by
    intro vsEx idx vi tgtArg kNext hIdx hTgEq hOnHit hOnMiss
    have hV : denoteArg (vsEx ++ vsGrp) (.var idx) = some (.var (t := i32) vi) := by
      delta denoteArg lookupV; dsimp only; rw [hIdx]; dsimp only; rw [castTy_self]
    rw [wp_let_op2, hV, hTgEq, hShiftGrp vsEx sp.target hTgt]
    refine liftOp_cmp_args_wp hw32 (o := .eq) (a := (.var vi : Arg Val i32)) (b := tgtA) ?_
    rw [pushTup_singleton (t := Ty.bool), denote_jnz_eq, denoteArg_var0]; dsimp only [wp]
    refine ⟨fun he => ?_, fun hne => hOnMiss _ hne⟩
    rw [denote_jump_eq, lookupL_0]; exact hOnHit he
  have hShAdd : ∀ n, tArgShift n tgt = tArgShift (n + (d3 + 7)) sp.target := fun n => by
    dsimp only [tgt, d3]; cases sp.target with
    | imm _ => rfl
    | var idx =>
      delta tArgShift shiftArgAbove; dsimp only; exact congrArg Arg.var (by ac_rfl)
  dsimp only [cmpChain]
  refine hCmpStep [] (vi := v0) rfl (by simp [tgt]) (fun h => hHitOk (by simp [h]))
    fun e0 hNe0 => hCmpStep [⟨.bool, e0⟩] (vi := v1) rfl (hShAdd 1)
      (fun h => hHitOk (by simp [h]))
      fun e1 hNe1 => hCmpStep [⟨.bool, e1⟩, ⟨.bool, e0⟩] (vi := v2) rfl (hShAdd 2)
        (fun h => hHitOk (by simp [h]))
        fun e2 hNe2 => hCmpStep [⟨.bool, e2⟩, ⟨.bool, e1⟩, ⟨.bool, e0⟩] (vi := v3) rfl (hShAdd 3)
          (fun h => hHitOk (by simp [h]))
          fun e3 hNe3 => ?_
  dsimp only [miss]
  let vsMiss := [⟨.bool, e3⟩, ⟨.bool, e2⟩, ⟨.bool, e1⟩, ⟨.bool, e0⟩] ++ vs7 ++ vsCore
  have hdIvM : denoteArg (([⟨.bool, e3⟩, ⟨.bool, e2⟩, ⟨.bool, e1⟩, ⟨.bool, e0⟩]) ++ vsGrp)
      (.var (d3 + 4 + ivIdx0)) = some (.var (t := i32) iv) := by
    have hBase := denoteArg_pairIvIdx (tAcc := .bool) (ivIsSecond := ivIsSecond) vsMiss vsAll iv acc
    have hLen : vsMiss.length = d3 + 4 := by simp [vsMiss, vs7, hLenC, d3]
    have hIdx : pairIvIdx vsMiss.length ivIsSecond = d3 + 4 + ivIdx0 := by
      cases ivIsSecond <;> simp [pairIvIdx, ivIdx0, hLen]
    rw [hIdx] at hBase; simpa [vsMiss, vsGrp, vsW, List.append_assoc] using hBase
  rw [wp_let_op2, hdIvM]; change (OpCode.add i32).wp (iv, 4#32, ()) _
  dsimp only [OpCode.wp, lift2]; rw [pushTup_singleton (t := i32), denote_jump_eq, lookupL_1]
  have hdAccM : denoteArg (⟨i32, iv + 4#32⟩ :: ([⟨.bool, e3⟩, ⟨.bool, e2⟩, ⟨.bool, e1⟩,
      ⟨.bool, e0⟩] ++ vsGrp)) (.var (d3 + 5 + accIdx0)) = some (.var (t := .bool) acc) := by
    have hBase := denoteArg_pairAccIdx (tAcc := .bool) (ivIsSecond := ivIsSecond)
      (⟨i32, iv + 4#32⟩ :: vsMiss) vsAll iv acc
    have hLen : (⟨i32, iv + 4#32⟩ :: vsMiss).length = d3 + 5 := by simp [vsMiss, vs7, hLenC, d3]
    have hIdx : pairAccIdx (⟨i32, iv + 4#32⟩ :: vsMiss).length ivIsSecond = d3 + 5 + accIdx0 := by
      cases ivIsSecond <;> simp [pairAccIdx, accIdx0, hLen]
    rw [hIdx] at hBase; simpa [vsMiss, vsGrp, vsW, List.append_assoc] using hBase
  obtain ⟨vArgs, hda, hvEq⟩ := denoteArgs_mkPairTup 32 .bool ivIsSecond (denoteArg_var0 _ _) hdAccM
  rw [hda]; dsimp only; rw [wp_jump, hvEq]; exact hMiss hNe0 hNe1 hNe2 hNe3

public theorem mkScan4Wrapper_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {vs : List ((t : Ty) × Val t)} {ls : List ((ts : List Ty) × Cont ts)}
    {ivIsSecond : Bool}
    {initArgs : Tup (Arg K) (pairSig 32 .bool ivIsSecond)}
    {initA : Tup (Arg Val) (pairSig 32 .bool ivIsSecond)}
    {sp : Scan4Spec} {bndA : Arg Val i32} {bA : Arg Val i64} {oVal : BitVec 64} {tgtA : Arg Val i32}
    {body : TFlat rs} {m : Mem 64}
    (hInit : denoteArgs vs initArgs = some initA)
    (hBnd : denoteArg vs sp.bound = some bndA)
    (hBase : denoteArg vs sp.baseArg = some bA)
    (hOff : offVal2 vs sp.off? = some oVal)
    (hTgt : denoteArg vs sp.target = some tgtA)
    (hFlsJ0 : zpJumps 0 (stripJnzFalse body) = 0)
    (hm : matchScan4Body ivIsSecond #[] body = some sp)
    (hwp : wp Γ Q X (denote Val Cont
      (.group (sig := [pairSig 32 .bool ivIsSecond]) (.cons body .nil)
        (.jump (ts := pairSig 32 .bool ivIsSecond) 0 initArgs)) vs ls) m) :
    wp Γ Q X (denote Val Cont (mkScan4Wrapper ivIsSecond initArgs sp body) vs ls) m := by
  let sig := pairSig 32 .bool ivIsSecond
  let ivIdx0 := pairIvIdx 0 ivIsSecond
  delta mkScan4Wrapper; dsimp only
  refine hoistBaseWideLoop4_wp (is32 := true) hInit hBnd hBase hFlsJ0
    (matchScan4Body_checkTrueArm body #[] #[] envIvSub_empty hm)
    (fun _ _ _ m' hc h => stripJnzTrue_of_matchScan4 (m0 := m') hBnd hc body sym2EnvMatch_empty
      hm h)
    (fun _ _ _ m' hnc h => stripJnzFalse_of_matchScan4 (m0 := m') hBnd hnc body sym2EnvMatch_empty
      hm h)
    hwp ?_
  intro (JLoop : Cont sig) (JWide : Cont sig) (JDoWhile : Cont sig) (JExit : Cont sig) vs4
    (iv : BitVec 32) (acc : Bool) cCan4 m' hVs4Len hSum hJL hLoopStep hExitOk hWideNext
  let basePtr : BitVec 64 := bA.val + sp.baseDisp
  let vs5 : List ((t : Ty) × Val t) := ⟨i64, basePtr⟩ :: vs4
  have hVs5Len : vs5.length = 5 := by simp [vs5, hVs4Len]
  let vsW := pushTup (mkPairVal 32 .bool ivIsSecond iv acc) (vs5 ++ vs)
  let ls2 : List ((ts : List Ty) × Cont ts) := ⟨sig, JDoWhile⟩ :: ⟨sig, JExit⟩ :: ls
  change wp Γ Q X (denote Val Cont _ (⟨.bool, cCan4⟩ :: vsW) (⟨sig, JWide⟩ :: ls2)) m'
  have hBndLt : bndA.val.toNat < 2 ^ 32 := bndA.val.isLt
  have hStepK : ∀ (k : Nat) (accK : Bool), k < 4 →
      JLoop (mkPairVal 32 .bool ivIsSecond (iv + BitVec.ofNat 32 k) accK) m' →
      ∃ v : BitVec 32,
        loadVal m' i32 (scanElemAddr bA.val sp.baseDisp oVal (iv.setWidth 64) +
          BitVec.ofNat 64 (4 * k)) = some v ∧
        JLoop (mkPairVal 32 .bool ivIsSecond (iv + BitVec.ofNat 32 (k + 1))
          (accK || decide (v = tgtA.val))) m' := by
    intro k accK hk hJK
    have hkNat : (iv + BitVec.ofNat 32 k).toNat = iv.toNat + k := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : k < 2 ^ 32), Nat.mod_eq_of_lt (by omega)]
    have hCmpK : cmpBoundOk2 32 sp.isLt (iv + BitVec.ofNat 32 k) bndA.val := by
      dsimp only [cmpBoundOk2]
      cases sp.isLt <;> simp [BitVec.lt_def, BitVec.le_def, hkNat] <;> omega
    obtain ⟨bA', oVal', tgtA', v, hdb', hdo', hdt', hld', hJN⟩ :=
      matchScan4Body_step hBnd hCmpK body sym2EnvMatch_empty hm (hLoopStep _ m' hJK)
    rw [hBase] at hdb'; cases hdb'; rw [hOff] at hdo'; cases hdo'; rw [hTgt] at hdt'; cases hdt'
    rw [scanElemAddr_step32 bA.val sp.baseDisp oVal (by omega)] at hld'
    have hAdd1 : iv + BitVec.ofNat 32 k + 1#32 = iv + BitVec.ofNat 32 (k + 1) := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    rw [hAdd1] at hJN; exact ⟨v, hld', hJN⟩
  have hJL0 : JLoop (mkPairVal 32 .bool ivIsSecond (iv + BitVec.ofNat 32 0) acc) m' := by
    simpa [BitVec.add_zero] using hJL
  obtain ⟨v0, hld0, hJL1⟩ := hStepK 0 acc (by omega) hJL0
  obtain ⟨v1, hld1, hJL2⟩ := hStepK 1 _ (by omega) hJL1
  obtain ⟨v2, hld2, hJL3⟩ := hStepK 2 _ (by omega) hJL2
  obtain ⟨v3, hld3, hJL4⟩ := hStepK 3 _ (by omega) hJL3
  let ptr0 : BitVec 64 := scanElemAddr bA.val sp.baseDisp oVal (iv.setWidth 64)
  have hld0' : loadVal m' i32 ptr0 = some v0 := by simpa [ptr0, BitVec.add_zero] using hld0
  have hIv4Nat : (iv + 4#32).toNat = iv.toNat + 4 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by decide : 4 < 2 ^ 32),
      Nat.mod_eq_of_lt (by omega)]
  let withIdx (d1 : Nat) : TFlat rs :=
    .let_ (op2 (.shl i64) (.var 0) (.imm 2#64))
      (.let_ (op2 (.add i64) (.var (d1 + 3)) (.var 0))
        (mkScan4Core ivIsSecond sp (d1 + 2)))
  have hWithIdx : ∀ (d1 : Nat) (vsIdx : List ((t : Ty) × Val t)),
      vsIdx.length = d1 → listGet? vsIdx 0 = some ⟨i64, iv.setWidth 64 + oVal⟩ →
      wp Γ Q X (denote Val Cont (withIdx d1) (vsIdx ++ vsW) (⟨sig, JWide⟩ :: ls2)) m' := by
    intro d1 vsIdx hLenI hHeadI
    dsimp only [withIdx]; rw [wp_let_op2]
    have hdI0 : denoteArg (vsIdx ++ vsW) (.var 0) =
        some (.var (t := i64) (iv.setWidth 64 + oVal)) := by
      simpa using denoteArg_var_append (vsPre := []) (vsMid := vsIdx) (vsRest := vsW) hHeadI
    rw [hdI0]; change (OpCode.shl i64).wp (iv.setWidth 64 + oVal, 2#64, ()) _
    dsimp only [OpCode.wp, Ty.hasFloat, lift2]; simp only [Bool.false_eq_true, ↓reduceIte]
    rw [pushTup_singleton (t := i64)]
    have hShMod : (2#64).toNat % 64 = 2 := rfl
    rw [hShMod, wp_let_op2]
    have hdBP : denoteArg (⟨i64, (iv.setWidth 64 + oVal) <<< 2⟩ :: (vsIdx ++ vsW))
        (.var (d1 + 3)) = some (.var (t := i64) basePtr) := by
      have hB : listGet? vsW 2 = some ⟨i64, basePtr⟩ := by cases ivIsSecond <;> rfl
      have hLen : (⟨i64, (iv.setWidth 64 + oVal) <<< 2⟩ :: vsIdx).length = d1 + 1 := by
        simp [hLenI]
      have h := denoteArg_var_append
        (vsPre := ⟨i64, (iv.setWidth 64 + oVal) <<< 2⟩ :: vsIdx) (vsMid := vsW) (vsRest := []) hB
      rw [hLen] at h; simpa [Nat.add_assoc, List.append_assoc] using h
    rw [hdBP, denoteArg_var0]
    change (OpCode.add i64).wp (basePtr, (iv.setWidth 64 + oVal) <<< 2, ()) _
    dsimp only [OpCode.wp, Ty.hasFloat, lift2]; simp only [Bool.false_eq_true, ↓reduceIte]
    rw [pushTup_singleton (t := i64)]
    have hPtrEq : basePtr + ((iv.setWidth 64 + oVal) <<< 2) = ptr0 := rfl
    rw [hPtrEq]
    let vsC := ⟨i64, ptr0⟩ :: ⟨i64, (iv.setWidth 64 + oVal) <<< 2⟩ :: vsIdx
    refine mkScan4Core_wp (vs5 := vs5) (vsCore := vsC) hVs5Len (by simp [vsC, hLenI]) rfl
      hBnd hTgt hld0' hld1 hld2 hld3 ?_ ?_ ?_
    · intro hLtC hAnyHit
      have hAcc4T : ((((acc || decide (v0 = tgtA.val)) || decide (v1 = tgtA.val)) ||
          decide (v2 = tgtA.val)) || decide (v3 = tgtA.val)) = true := by
        cases acc <;> simp_all
      rw [hAcc4T] at hJL4
      have hAtB := scan4_true_skip hLtC hBnd hm hLoopStep
        (bndA.val.toNat - (iv + 4#32).toNat) (iv + 4#32) m' (by omega) rfl hJL4
      have hNotB : ¬ cmpBoundOk2 32 sp.isLt bndA.val bndA.val := by
        rw [hLtC]; dsimp only [cmpBoundOk2]; simp
      exact hExitOk bndA.val true m' hNotB hAtB
    · intro _ hAnyHit
      have hAcc4T : ((((acc || decide (v0 = tgtA.val)) || decide (v1 = tgtA.val)) ||
          decide (v2 = tgtA.val)) || decide (v3 = tgtA.val)) = true := by
        cases acc <;> simp_all
      rw [hAcc4T] at hJL4
      exact hWideNext (iv + 4#32) true m' (by omega) (by omega) hJL4
    · intro h0 h1 h2 h3
      rw [h0, h1, h2, h3] at hJL4; simp only [Bool.or_false] at hJL4
      exact hWideNext (iv + 4#32) acc m' (by omega) (by omega) hJL4
  rw [wp_let_op1]
  have hdIv1 : denoteArg (⟨.bool, cCan4⟩ :: vsW) (.var (ivIdx0 + 1)) =
      some (.var (t := i32) iv) := by
    have hBase1 := denoteArg_pairIvIdx (tAcc := .bool) (ivIsSecond := ivIsSecond)
      [⟨.bool, cCan4⟩] (vs5 ++ vs) iv acc
    cases ivIsSecond <;> simpa [pairIvIdx, ivIdx0] using hBase1
  rw [hdIv1]; dsimp only [OpCode.wp]; refine ⟨by decide, ?_⟩
  rw [pushTup_singleton (t := i64)]
  change wp Γ Q X (denote Val Cont _ (⟨i64, iv.setWidth 64⟩ :: ⟨.bool, cCan4⟩ :: vsW)
    (⟨sig, JWide⟩ :: ls2)) m'
  cases hOffEq : sp.off? with
  | none =>
    rw [hOffEq] at hOff; cases hOff
    have hZ : iv.setWidth 64 = iv.setWidth 64 + 0#64 := (BitVec.add_zero _).symm
    exact hWithIdx 2 [⟨i64, iv.setWidth 64⟩, ⟨.bool, cCan4⟩] rfl (by simp [listGet?, ← hZ])
  | some off =>
    rw [hOffEq] at hOff; change (denoteArg vs off).map Arg.val = some oVal at hOff
    cases hdOff : denoteArg vs off <;> rw [hdOff] at hOff
    case none => cases hOff
    case some offA =>
      cases hOff; rw [wp_let_op2, denoteArg_var0]
      have hdOff9 : denoteArg (⟨i64, iv.setWidth 64⟩ :: ⟨.bool, cCan4⟩ :: vsW)
          (tArgShift 9 off) = some offA := by
        let vPre9 := ⟨i64, iv.setWidth 64⟩ :: ⟨.bool, cCan4⟩ ::
          pushTup (mkPairVal 32 .bool ivIsSecond iv acc) vs5
        have hP : ⟨i64, iv.setWidth 64⟩ :: ⟨.bool, cCan4⟩ :: vsW = vPre9 ++ vs := by
          cases ivIsSecond <;> rfl
        have hL : vPre9.length = 9 := by
          dsimp only [vPre9]; rw [List.length_cons, List.length_cons, pushTup_length, hVs5Len]
          cases ivIsSecond <;> rfl
        rw [hP, ← hL]; simpa [hdOff] using denoteArg_shiftArgAbove [] vPre9 vs off
      rw [hdOff9]; change (OpCode.add i64).wp (iv.setWidth 64, offA.val, ()) _
      dsimp only [OpCode.wp, lift2]; rw [pushTup_singleton (t := i64)]
      exact hWithIdx 3 [⟨i64, iv.setWidth 64 + offA.val⟩, ⟨i64, iv.setWidth 64⟩, ⟨.bool, cCan4⟩]
        rfl rfl

public theorem unrollScan4Single_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {G : List Ty} {D : List (List Ty)}
    {vs : List ((t : Ty) × Val t)} {ls : List ((ts : List Ty) × Cont ts)}
    (hCtxV : CtxTypes G vs)
    {unrollN flsJ0 : Nat} {ts0 : List Ty} {body k out : TFlat rs} {m : Mem 64}
    (hBodyWf : body.wfCheck (pushTypes ts0 G) (ts0 :: D) = true)
    (hKWf : k.wfCheck G (ts0 :: D) = true)
    (hFls : zpJumps 0 (stripJnzFalse body) = flsJ0)
    (hu : unrollScan4Single unrollN flsJ0 ts0 body k = some out)
    (hwp : wp Γ Q X (denote Val Cont (.group (sig := [ts0]) (.cons body .nil) k) vs ls) m) :
    wp Γ Q X (denote Val Cont out vs ls) m := by
  obtain ⟨_, _, hFls0, ivIsSecond, initArgs, sp, rfl, rfl, hm, rfl⟩ := unrollScan4Single_elim hu
  rw [hFls0] at hFls
  rw [wfCheck_jump_eq, Bool.and_eq_true] at hKWf
  obtain ⟨initA, hInit⟩ := Option.isSome_iff_exists.mp (denoteArgs_isSome_of_checkArgs hCtxV hKWf.2)
  have hSpWf := matchScan4Body_wf body (sym2EnvWf_empty G) hBodyWf hm
  obtain ⟨bndA, hBnd⟩ := Option.isSome_iff_exists.mp (denoteArg_isSome_of_checkArg hCtxV hSpWf.1)
  obtain ⟨bA, hBase⟩ := Option.isSome_iff_exists.mp (denoteArg_isSome_of_checkArg hCtxV hSpWf.2.1)
  obtain ⟨oVal, hOff⟩ : ∃ oVal, offVal2 vs sp.off? = some oVal := by
    cases hO : sp.off? with
    | none => exact ⟨0#64, rfl⟩
    | some off =>
      obtain ⟨oA, hdo⟩ := Option.isSome_iff_exists.mp
        (denoteArg_isSome_of_checkArg hCtxV (hSpWf.2.2.1 off hO))
      exact ⟨oA.val, by change (denoteArg vs off).map Arg.val = _; rw [hdo]; rfl⟩
  obtain ⟨tgtA, hTgt⟩ :=
    Option.isSome_iff_exists.mp (denoteArg_isSome_of_checkArg hCtxV hSpWf.2.2.2)
  exact mkScan4Wrapper_wp hInit hBnd hBase hOff hTgt hFls hm hwp

end ZeroPeelUnroll2
end LeanQbe.T
