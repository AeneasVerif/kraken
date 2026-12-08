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
2. `matchScan4Body_spec`, `scan4_true_skip`, `mkScan4Wrapper_wp`, and `unrollScan4Single_wp`.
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
  dsimp only [scanElemAddr]
  rw [hSw]
  have hComm : iv.setWidth 64 + BitVec.ofNat 64 k + o =
      (iv.setWidth 64 + o) + BitVec.ofNat 64 k := by
    rw [BitVec.add_assoc, BitVec.add_comm (BitVec.ofNat 64 k) o, ← BitVec.add_assoc]
  rw [hComm, bv64_shl2_add, ← BitVec.add_assoc]
  congr 1
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  have hK64 : k < 2 ^ 64 := by omega
  rw [Nat.mod_eq_of_lt hK64, Nat.mul_comm 4 k]

public theorem scanElemAddr_step64 (b d o iv : BitVec 64) (k : Nat) (hk : k < 4) :
    scanElemAddr b d o ((iv + BitVec.ofNat 64 k).setWidth 64) =
      scanElemAddr b d o (iv.setWidth 64) + BitVec.ofNat 64 (4 * k) := by
  have hSw1 : (iv + BitVec.ofNat 64 k).setWidth 64 = iv + BitVec.ofNat 64 k := rfl
  have hSw2 : iv.setWidth 64 = iv := rfl
  dsimp only [scanElemAddr]
  rw [hSw1, hSw2]
  have hComm : iv + BitVec.ofNat 64 k + o = (iv + o) + BitVec.ofNat 64 k := by
    rw [BitVec.add_assoc, BitVec.add_comm (BitVec.ofNat 64 k) o, ← BitVec.add_assoc]
  rw [hComm, bv64_shl2_add, ← BitVec.add_assoc]
  congr 1
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  have hK64 : k < 2 ^ 64 := by omega
  rw [Nat.mod_eq_of_lt hK64, Nat.mul_comm 4 k]

public theorem disjoint_u32_slots (ptr : BitVec 64) {d1 d2 : Nat}
    (hd1 : d1 < 4) (hd2 : d2 < 4) (hne : d1 ≠ d2) :
    ∀ i < 4, ∀ j < 4,
      (ptr + BitVec.ofNat 64 (4 * d1)) + BitVec.ofNat 64 i ≠
      (ptr + BitVec.ofNat 64 (4 * d2)) + BitVec.ofNat 64 j := by
  intro i hi j hj heq
  have hL : (ptr + BitVec.ofNat 64 (4 * d1)) + BitVec.ofNat 64 i =
      ptr + BitVec.ofNat 64 (4 * d1 + i) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have hR : (ptr + BitVec.ofNat 64 (4 * d2)) + BitVec.ofNat 64 j =
      ptr + BitVec.ofNat 64 (4 * d2 + j) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  rw [hL, hR] at heq
  have h1 : BitVec.ofNat 64 (4 * d1 + i) = BitVec.ofNat 64 (4 * d2 + j) := by
    have hSub := congrArg (fun x => x - ptr) heq
    simpa [BitVec.add_comm, BitVec.add_sub_cancel] using hSub
  have h2 := congrArg BitVec.toNat h1
  simp only [BitVec.toNat_ofNat] at h2
  have hB1 : 4 * d1 + i < 2 ^ 64 := by omega
  have hB2 : 4 * d2 + j < 2 ^ 64 := by omega
  rw [Nat.mod_eq_of_lt hB1, Nat.mod_eq_of_lt hB2] at h2
  omega

public theorem loadBytes_storeMem_u32_disjoint (m : Mem 64) (ptr : BitVec 64)
    {d1 d2 : Nat} (hd1 : d1 < 4) (hd2 : d2 < 4) (hne : d1 ≠ d2) (v : BitVec 32) :
    (storeMem m i32 (ptr + BitVec.ofNat 64 (4 * d2)) v).loadBytes
      (ptr + BitVec.ofNat 64 (4 * d1)) 4 =
    m.loadBytes (ptr + BitVec.ofNat 64 (4 * d1)) 4 := by
  rw [storeMem_eq_storeBytes]
  let bs := Int.toBytes i32.bytes ((toBits i32 v).setWidth (8 * i32.bytes)).toInt
  have hLen : bs.length = 4 := Int.toBytes_length 4 _
  simp only [mem_loadBytes_def]
  congr 1
  apply List.map_congr_left
  intro i hi
  have hi4 : i < 4 := List.mem_range.mp hi
  simp only [mem_storeBytes_def, Std.ExtHashMap.get?_eq_getElem?, Std.ExtHashMap.union_eq,
    Std.ExtHashMap.getElem?_union]
  have hNot : (ptr + BitVec.ofNat 64 (4 * d1)) + BitVec.ofNat 64 i ∉
      bs.At (ptr + BitVec.ofNat 64 (4 * d2)) := by
    intro hMem
    obtain ⟨j, hj, heq⟩ := (mem_At_iff bs _ _).1 hMem
    rw [hLen] at hj
    exact disjoint_u32_slots ptr hd1 hd2 hne i hi4 j hj heq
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
  dsimp only [denoteArg, lookupV]; rw [hGet]; dsimp only; rw [castTy_self]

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
  unfold matchInc1Sym2 at hm
  split at hm
  · cases s2 with
    | add32 a b => obtain ⟨ha, hb⟩ := hSub; rw [ha, hb]; exact hm
    | _ => exact False.elim hSub
  · cases s2 with
    | add32 a b => obtain ⟨ha, hb⟩ := hSub; rw [ha, hb]; exact hm
    | _ => exact False.elim hSub
  · cases s2 with
    | add64 a b => obtain ⟨ha, hb⟩ := hSub; rw [ha, hb]; exact hm
    | _ => exact False.elim hSub
  · cases s2 with
    | add64 a b => obtain ⟨ha, hb⟩ := hSub; rw [ha, hb]; exact hm
    | _ => exact False.elim hSub
  · cases hm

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
  by_cases hlt : i < e1.size
  · have hlt2 : i < e2.size := by omega
    rw [Array.getElem_push_lt hlt, Array.getElem_push_lt hlt2]
    exact hEnv.2 i hlt hlt2
  · have hEq1 : i = e1.size := by simp at hi1; omega
    subst hEq1
    rw [Array.getElem_push_eq]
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
      by_cases h64 : w = 64
      · subst h64; exact ⟨rfl, trivial⟩
      · by_cases h32 : w = 32
        · subst h32; exact ⟨rfl, trivial⟩
        · simp [argToSym2, h64, h32]; exact ⟨trivial, trivial⟩
    | bool | float _ | pair _ _ => exact ⟨trivial, trivial⟩
  | var idx =>
    dsimp only [K] at idx
    simp only [argToSym2, hSz]
    by_cases hlt : idx < e2.size
    · simp only [hlt, ↓reduceIte]
      rw [getElem!_pos _ _ (by omega), getElem!_pos _ _ (by omega)]
      have h := hEnv.2 (e1.size - 1 - idx) (by omega) (by omega)
      simpa [hSz] using h
    · simp only [hlt, ↓reduceIte]
      have hRefl : ∀ s : Sym2, Sym2IvSub s s := by
        intro s; induction s with
        | add32 a b iha ihb => exact ⟨iha, ihb⟩
        | add64 a b iha ihb => exact ⟨iha, ihb⟩
        | iv | const32 _ | const64 _ => rfl
        | _ => trivial
      refine ⟨hRefl _, ?_⟩
      repeat (first | trivial | split)

private theorem evalSym2Op_len (is32 ivIsSecond : Bool) (tAcc : Ty) (env : Array Sym2)
    {ts : List Ty} (op : Op K ts) : (evalSym2Op is32 ivIsSecond tAcc env op).length = ts.length :=
      by
  dsimp only [evalSym2Op]
  cases ts with
  | nil => rfl
  | cons t ts' =>
    cases ts' with
    | nil => cases evalSym2Op1 is32 ivIsSecond tAcc env op <;> rfl
    | cons _ _ => simp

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
    | nil => simp [evalSym2Op_len] at hj1
    | cons t tsRest =>
      cases tsRest with
      | cons _ _ =>
        dsimp only [evalSym2Op] at hj1 hj2 ⊢
        rw [List.getElem_map]; exact ⟨trivial, trivial⟩
      | nil =>
        have hj0 : j = 0 := by rw [evalSym2Op_len] at hj1; simp at hj1; omega
        subst hj0
        rcases op with ⟨code, args⟩
        have hGoal : ∀ (o1 o2 : Option Sym2),
            (∀ s1 s2, o1 = some s1 → o2 = some s2 → Sym2IvSub s1 s2 ∧ NoLoaded s2) →
            (∀ s1, o1 = some s1 → o2 = none → Sym2IvSub s1 .other) →
            (∀ s2, o2 = some s2 → NoLoaded s2) →
            Sym2IvSub (o1.getD .other) (o2.getD .other) ∧ NoLoaded (o2.getD .other) := by
          intro o1 o2 h12 h1n hn2
          cases o1 with
          | none =>
            cases o2 with
            | none => exact ⟨trivial, trivial⟩
            | some s2 => exact ⟨trivial, hn2 s2 rfl⟩
          | some s1 =>
            cases o2 with
            | none => exact ⟨h1n s1 rfl rfl, trivial⟩
            | some s2 => exact h12 s1 s2 rfl rfl
        have hEvEq : ∀ (e : Array Sym2), evalSym2Op is32 ivIsSecond tAcc e ⟨code, args⟩ =
            [(evalSym2Op1 is32 ivIsSecond tAcc e ⟨code, args⟩).getD .other] := by
          intro e; dsimp only [evalSym2Op]
          cases evalSym2Op1 is32 ivIsSecond tAcc e ⟨code, args⟩ <;> rfl
        simp only [hEvEq, List.getElem_cons_zero]
        refine hGoal _ _ ?_ ?_ ?_
        · intro s1 s2 h1 h2
          cases code with
          | copy =>
            dsimp only [evalSym2Op1] at h1 h2
            by_cases hc1 : t = i64
            · subst hc1; simp only [↓reduceDIte, Option.some.injEq] at h1 h2; subst h1 h2
              exact argToSym2_ivSub hEnv _
            · rw [dite_eq_right hc1] at h1 h2
              by_cases hc2 : t = i32
              · subst hc2; simp only [↓reduceDIte, Option.some.injEq] at h1 h2; subst h1 h2
                exact argToSym2_ivSub hEnv _
              · rw [dite_eq_right hc2] at h1 h2
                by_cases hc3 : t = .bool
                · subst hc3; simp only [↓reduceDIte, Option.some.injEq] at h1 h2; subst h1 h2
                  exact argToSym2_ivSub hEnv _
                · rw [dite_eq_right hc3] at h1; cases h1
          | zext m n =>
            dsimp only [evalSym2Op1] at h1 h2
            by_cases hm32 : m = 32
            · subst hm32; simp only [↓reduceDIte] at h1 h2
              cases hn64 : (n == 64) <;> simp only [hn64, Bool.false_eq_true, ↓reduceIte] at h1 h2
              · cases h1
              · split at h1 <;> try cases h1
                split at h1 <;> try cases h1
                split at h2 <;> try cases h2
                split at h2 <;> try cases h2
                all_goals exact ⟨trivial, trivial⟩
            · rw [dite_eq_right hm32] at h1; cases h1
          | add =>
            dsimp only [evalSym2Op1] at h1 h2
            by_cases hc1 : t = i64
            · subst hc1; simp only [↓reduceDIte, Option.some.injEq] at h1 h2; subst h1 h2
              rcases args with ⟨a, b, u⟩; cases u
              exact ⟨⟨(argToSym2_ivSub hEnv a).1, (argToSym2_ivSub hEnv b).1⟩, trivial⟩
            · rw [dite_eq_right hc1] at h1 h2
              by_cases hc2 : t = i32
              · subst hc2; simp only [↓reduceDIte, Option.some.injEq] at h1 h2; subst h1 h2
                rcases args with ⟨a, b, u⟩; cases u
                have hra := argToSym2_ivSub (is32 := is32) (ivIsSecond := ivIsSecond) (tAcc :=
                  tAcc) hEnv a
                have hrb := argToSym2_ivSub (is32 := is32) (ivIsSecond := ivIsSecond) (tAcc :=
                  tAcc) hEnv b
                have hNotA := hra.2; have hNotB := hrb.2
                dsimp only
                split
                · split <;> exact ⟨trivial, trivial⟩
                · split <;> exact ⟨trivial, trivial⟩
                · split
                  · simp_all [NoLoaded]
                  · simp_all [NoLoaded]
                  · exact ⟨⟨hra.1, hrb.1⟩, trivial⟩
              · rw [dite_eq_right hc2] at h1; cases h1
          | shl =>
            dsimp only [evalSym2Op1] at h1 h2
            by_cases hc1 : t = i64
            · subst hc1; simp only [↓reduceDIte, Option.some.injEq] at h1 h2; subst h1 h2
              split <;> split <;> exact ⟨trivial, trivial⟩
            · rw [dite_eq_right hc1] at h1; cases h1
          | select =>
            dsimp only [evalSym2Op1] at h1 h2
            by_cases hc1 : t = .bool
            · subst hc1; simp only [↓reduceDIte] at h1 h2
              split at h1 <;> cases h1 <;> (split at h2 <;> cases h2 <;> exact ⟨trivial, trivial⟩)
            · rw [dite_eq_right hc1] at h1; cases h1
          | or =>
            dsimp only [evalSym2Op1] at h1 h2
            by_cases hc1 : t = .bool
            · subst hc1; simp only [↓reduceDIte, Option.some.injEq] at h1 h2; subst h1 h2
              split <;> split <;> exact ⟨trivial, trivial⟩
            · rw [dite_eq_right hc1] at h1; cases h1
          | cmp o ta _ _ =>
            dsimp only [evalSym2Op1] at h1 h2
            have hGetD : ∀ x : Option Sym2,
                (∀ y, x = some y → NoLoaded y) → NoLoaded (x.getD .other) := by
              intro x hx; cases x with | none => trivial | some y => exact hx y rfl
            have hSymSub : ∀ x : Option Sym2,
                (∀ y, x = some y → ∀ s', Sym2IvSub y s') → ∀ s', Sym2IvSub (x.getD .other) s' := by
              intro x hx s'; cases x with | none => trivial | some y => exact hx y rfl s'
            by_cases hc1 : ta = i64
            · subst hc1; simp only [↓reduceDIte] at h1 h2
              cases is32 with
              | true => simp at h1
              | false =>
                simp only [Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at h1 h2; subst h1 h2
                refine ⟨hSymSub _ (fun y hy _ => ?_) _, hGetD _ (fun y hy => ?_)⟩
                · split at hy <;> try cases hy
                  all_goals
                    simp only [Option.map_eq_some_iff] at hy
                    obtain ⟨_, _, rfl⟩ := hy; trivial
                · split at hy <;> try cases hy
                  all_goals
                    simp only [Option.map_eq_some_iff] at hy
                    obtain ⟨_, _, rfl⟩ := hy; trivial
            · rw [dite_eq_right hc1] at h1 h2
              by_cases hc2 : ta = i32
              · subst hc2; simp only [↓reduceDIte, Option.some.injEq] at h1 h2; subst h1 h2
                refine ⟨hSymSub _ (fun y hy _ => ?_) _, hGetD _ (fun y hy => ?_)⟩
                · split at hy <;> try cases hy
                  all_goals (try (split at hy <;> try cases hy))
                  all_goals
                    simp only [Option.map_eq_some_iff] at hy
                    obtain ⟨_, _, rfl⟩ := hy; trivial
                · split at hy <;> try cases hy
                  all_goals (try (split at hy <;> try cases hy))
                  all_goals
                    simp only [Option.map_eq_some_iff] at hy
                    obtain ⟨_, _, rfl⟩ := hy; trivial
              · rw [dite_eq_right hc2] at h1; cases h1
          | _ => dsimp only [evalSym2Op1] at h1; simp at h1
        · intro s1 h1 h2
          cases code with
          | zext m n =>
            dsimp only [evalSym2Op1] at h1
            split at h1 <;> try cases h1
            split at h1 <;> try cases h1
            split at h1 <;> try cases h1
            split at h1 <;> try cases h1
            trivial
          | copy =>
            dsimp only [evalSym2Op1] at h1 h2
            by_cases hc1 : t = i64
            · subst hc1; simp at h2
            · rw [dite_eq_right hc1] at h1 h2
              by_cases hc2 : t = i32
              · subst hc2; simp at h2
              · rw [dite_eq_right hc2] at h1 h2
                by_cases hc3 : t = .bool
                · subst hc3; simp at h2
                · rw [dite_eq_right hc3] at h1; cases h1
          | add =>
            dsimp only [evalSym2Op1] at h1 h2
            by_cases hc1 : t = i64
            · subst hc1; simp at h2
            · rw [dite_eq_right hc1] at h1 h2
              by_cases hc2 : t = i32
              · subst hc2; simp at h2
              · rw [dite_eq_right hc2] at h1; cases h1
          | shl =>
            dsimp only [evalSym2Op1] at h1 h2
            by_cases hc1 : t = i64
            · subst hc1; simp at h2
            · rw [dite_eq_right hc1] at h1; cases h1
          | select =>
            dsimp only [evalSym2Op1] at h1 h2
            by_cases hc1 : t = .bool
            · subst hc1; simp only [↓reduceDIte] at h2; split at h2 <;> cases h2
            · rw [dite_eq_right hc1] at h1; cases h1
          | or =>
            dsimp only [evalSym2Op1] at h1 h2
            by_cases hc1 : t = .bool
            · subst hc1; simp at h2
            · rw [dite_eq_right hc1] at h1; cases h1
          | cmp _ ta _ _ =>
            dsimp only [evalSym2Op1] at h1 h2
            by_cases hc1 : ta = i64
            · subst hc1; simp only [↓reduceDIte] at h1 h2
              cases is32 <;> simp at h1 h2
            · rw [dite_eq_right hc1] at h1 h2
              by_cases hc2 : ta = i32
              · subst hc2; simp at h2
              · rw [dite_eq_right hc2] at h1; cases h1
          | _ => dsimp only [evalSym2Op1] at h1; simp at h1
        · intro s2 h2
          cases code with
          | copy =>
            dsimp only [evalSym2Op1] at h2
            by_cases hc1 : t = i64
            · subst hc1; simp only [↓reduceDIte, Option.some.injEq] at h2; subst h2
              exact (argToSym2_ivSub hEnv _).2
            · rw [dite_eq_right hc1] at h2
              by_cases hc2 : t = i32
              · subst hc2; simp only [↓reduceDIte, Option.some.injEq] at h2; subst h2
                exact (argToSym2_ivSub hEnv _).2
              · rw [dite_eq_right hc2] at h2
                by_cases hc3 : t = .bool
                · subst hc3; simp only [↓reduceDIte, Option.some.injEq] at h2; subst h2
                  exact (argToSym2_ivSub hEnv _).2
                · rw [dite_eq_right hc3] at h2; cases h2
          | zext _ _ =>
            dsimp only [evalSym2Op1] at h2
            split at h2 <;> try cases h2
            split at h2 <;> try cases h2
            split at h2 <;> try cases h2
            split at h2 <;> try cases h2
            trivial
          | add =>
            dsimp only [evalSym2Op1] at h2
            split at h2
            · cases h2; trivial
            · split at h2
              · cases h2; split <;> trivial
              · cases h2
          | shl =>
            dsimp only [evalSym2Op1] at h2
            split at h2 <;> try cases h2
            split <;> trivial
          | select =>
            dsimp only [evalSym2Op1] at h2
            split at h2 <;> try cases h2
            split at h2 <;> cases h2 <;> trivial
          | or =>
            dsimp only [evalSym2Op1] at h2
            split at h2 <;> try cases h2
            split <;> trivial
          | cmp _ _ _ _ =>
            dsimp only [evalSym2Op1] at h2
            have hGetD : ∀ x : Option Sym2,
                (∀ y, x = some y → NoLoaded y) → NoLoaded (x.getD .other) := by
              intro x hx; cases x with | none => trivial | some y => exact hx y rfl
            split at h2
            · split at h2 <;> try cases h2
              exact hGetD _ fun y hy => by
                split at hy <;> try cases hy
                all_goals
                  simp only [Option.map_eq_some_iff] at hy
                  obtain ⟨_, _, rfl⟩ := hy; trivial
            · split at h2 <;> try cases h2
              exact hGetD _ fun y hy => by
                split at hy <;> try cases hy
                all_goals (try (split at hy <;> try cases hy))
                all_goals
                  simp only [Option.map_eq_some_iff] at hy
                  obtain ⟨_, _, rfl⟩ := hy; trivial
          | _ => dsimp only [evalSym2Op1] at h2; simp at h2
  refine ⟨by simp [hSz, hL1, hL2], fun i hi1 hi2 => ?_⟩
  by_cases hlt : i < e1.size
  · have hlt2 : i < e2.size := by omega
    rw [Array.getElem_append_left hlt, Array.getElem_append_left hlt2]
    exact hEnv.2 i hlt hlt2
  · have hge2 : ¬ i < e2.size := by omega
    rw [Array.getElem_append_right (Nat.le_of_not_lt hlt),
      Array.getElem_append_right (Nat.le_of_not_lt hge2)]
    simp only [hSz]
    have hSub : i - e2.size < (evalSym2Op is32 ivIsSecond tAcc e1 op).length := by
      simp only [Array.size_append, List.size_toArray] at hi1; omega
    have hSub2 : i - e2.size < (evalSym2Op is32 ivIsSecond tAcc e2 op).length := by omega
    exact hItem (i - e2.size) hSub hSub2

/-! ## Section 2: `matchScan4Body` Spec & `unrollScan4Single_wp` -/

private theorem matchScan4Tail_fields {ivIsSecond isLt : Bool} {bnd : Arg K i32} :
    ∀ {rs : List Ty} (u : TFlat rs) (env : Array Sym2) (hl : Bool) {sp : Scan4Spec},
      matchScan4Tail ivIsSecond env hl isLt bnd u = some sp →
      sp.isLt = isLt ∧ sp.bound = bnd
  | _, .let_ op k, env, hl, _, h => by
    dsimp only [matchScan4Tail] at h
    split at h
    · exact matchScan4Tail_fields k _ hl h
    · cases h
  | _, .load _ _ k, env, hl, _, h => by
    dsimp only [matchScan4Tail] at h
    split at h
    · cases h
    · split at h
      · exact matchScan4Tail_fields k _ true h
      · cases h
  | _, .jump 0 _, _, _, _, h => by
    simp only [matchScan4Tail] at h
    split at h <;> try cases h
    split at h <;> try cases h
    split at h <;> try cases h
    exact ⟨rfl, rfl⟩
  | _, .store _ _ _, _, _, _, h | _, .call _ _ _ _, _, _, _, h
  | _, .jnz _ _ _, _, _, _, h | _, .jump (_ + 1) _, _, _, _, h
  | _, .ret _, _, _, _, h | _, .exit _ _, _, _, _, h
  | _, .hlt, _, _, _, h | _, .group _ _, _, _, _, h => by simp [matchScan4Tail] at h

private theorem matchScan4Tail_checkTrueArm {ivIsSecond isLt : Bool} {bnd : Arg K i32} :
    ∀ {rs : List Ty} (u : TFlat rs) (e1 e2 : Array Sym2) (hl : Bool) {sp : Scan4Spec},
      EnvIvSub e1 e2 →
      matchScan4Tail ivIsSecond e1 hl isLt bnd u = some sp →
      checkTrueArm2 true ivIsSecond .bool e2 u = true
  | _, .let_ op k, e1, e2, hl, _, hSub, h => by
    dsimp only [matchScan4Tail] at h
    cases hp : isTotalPureOp op.code with
    | false => rw [hp] at h; cases h
    | true =>
      rw [hp] at h; dsimp only [checkTrueArm2]; rw [hp, Bool.true_and]
      exact matchScan4Tail_checkTrueArm k _ _ hl (evalSym2Op_ivSub hSub op) h
  | _, .load t a k, e1, e2, hl, _, hSub, h => by
    dsimp only [matchScan4Tail] at h
    split at h
    · cases h
    · split at h
      · next b d o _ =>
        exact matchScan4Tail_checkTrueArm k _ _ true
          (envIvSub_push_other hSub (.loadedU32 b d o) trivial) h
      · cases h
  | _, .jump 0 args, e1, e2, _, _, hSub, h => by
    simp only [matchScan4Tail] at h
    split at h
    · next hTs =>
      subst hTs; simp only [checkTrueArm2, ↓reduceIte, ↓reduceDIte]
      split at h
      · next hInc => exact matchInc1Sym2_of_sub (argToSym2_ivSub hSub _).1 hInc
      · cases h
    · cases h
  | _, .store _ _ _, _, _, _, _, _, h | _, .call _ _ _ _, _, _, _, _, _, h
  | _, .jnz _ _ _, _, _, _, _, _, h | _, .jump (_ + 1) _, _, _, _, _, _, h
  | _, .ret _, _, _, _, _, _, h | _, .exit _ _, _, _, _, _, _, h
  | _, .hlt, _, _, _, _, _, h | _, .group _ _, _, _, _, _, _, h => by
    simp [matchScan4Tail] at h

private theorem matchScan4Body_checkTrueArm {ivIsSecond : Bool} :
    ∀ {rs : List Ty} (body : TFlat rs) (e1 e2 : Array Sym2) {sp : Scan4Spec},
      EnvIvSub e1 e2 →
      matchScan4Body ivIsSecond e1 body = some sp →
      checkTrueArm2 true ivIsSecond .bool e2 (stripJnzTrue body) = true
  | _, .let_ op k, e1, e2, _, hSub, h => by
    dsimp only [matchScan4Body] at h
    cases hp : isTotalPureOp op.code with
    | false => rw [hp] at h; cases h
    | true =>
      rw [hp] at h; dsimp only [stripJnzTrue, checkTrueArm2]; rw [hp, Bool.true_and]
      exact matchScan4Body_checkTrueArm k _ _ (evalSym2Op_ivSub hSub op) h
  | _, .jnz c t _, e1, e2, _, hSub, h => by
    dsimp only [matchScan4Body] at h
    split at h
    · dsimp only [stripJnzTrue]
      exact matchScan4Tail_checkTrueArm t e1 e2 false hSub h
    · cases h
  | _, .load _ _ _, _, _, _, _, h | _, .store _ _ _, _, _, _, _, h
  | _, .call _ _ _ _, _, _, _, _, h | _, .jump _ _, _, _, _, _, h
  | _, .ret _, _, _, _, _, h | _, .exit _ _, _, _, _, _, h
  | _, .hlt, _, _, _, _, h | _, .group _ _, _, _, _, _, h => by
    simp [matchScan4Body] at h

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
  | .let_ op k, env, vsLocal, hasLoad, sp, hEnv, hm, hwp => by
    dsimp only [matchScan4Tail] at hm
    cases hp : isTotalPureOp op.code with
    | false => rw [hp] at hm; cases hm
    | true =>
      rw [hp] at hm
      rw [denote_let_eq] at hwp
      cases hda : denoteArgs _ op.args with
      | none => rw [hda] at hwp; exact False.elim (wp_hlt_false hwp)
      | some valArgs =>
        rw [hda] at hwp; dsimp only [Op.wp] at hwp; rw [wp_let] at hwp
        obtain ⟨res, hP, hm', _⟩ := totalPure_let_wp_step2 hEnv op hp hda hwp
        rw [pushTup_append_assoc] at hP
        exact matchScan4Tail_spec k hm' hm hP
  | .load t a k, env, vsLocal, hasLoad, sp, hEnv, hm, hwp => by
    dsimp only [matchScan4Tail] at hm
    cases hBad : (hasLoad || t != i32) with
    | true => rw [hBad] at hm; cases hm
    | false =>
      rw [hBad] at hm; simp only [Bool.false_eq_true, ↓reduceIte] at hm
      have htEq : t = i32 := by
        simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hBad; exact hBad.2
      subst htEq
      cases hAddr : matchAddrU32 true (argToSym2 true ivIsSecond .bool env a) with
      | none => rw [hAddr] at hm; cases hm
      | some bdo =>
        rcases bdo with ⟨bArg, disp, o?⟩; rw [hAddr] at hm
        rw [denote_load_eq] at hwp
        cases hda : denoteArg _ a with
        | none => rw [hda] at hwp; exact False.elim (wp_hlt_false hwp)
        | some addrA =>
          rw [hda] at hwp; dsimp only [wp] at hwp
          obtain ⟨v, hlv, hk⟩ := hwp
          obtain ⟨bA, oVal, hdb, hdo, hAddrEq⟩ :=
            matchAddrU32_correct (argToSym2_correct hEnv a hda) hAddr
          have hRel : Sym2Rel vsOuter m0 true .bool iVal accVal
              (.loadedU32 bArg disp o?) ⟨i32, v⟩ :=
            ⟨bA, oVal, v, hdb, hdo, by rw [hAddrEq]; exact hlv, rfl⟩
          exact matchScan4Tail_spec k (sym2EnvMatch_push1 hEnv hRel) hm hk
  | .jump (ts := ts) 0 args, env, vsLocal, hasLoad, sp, hEnv, hm, hwp => by
    simp only [matchScan4Tail] at hm
    by_cases hTs : ts = pairSig 32 .bool ivIsSecond
    · subst hTs; rw [dite_eq_left rfl] at hm
      cases hInc : matchInc1Sym2 true (argToSym2 true ivIsSecond .bool env
          (getPairIv 32 .bool ivIsSecond args)) with
      | false => rw [hInc] at hm; cases hm
      | true =>
        rw [hInc] at hm; simp only [↓reduceIte] at hm
        rw [denote_jump_eq, lookupL_0] at hwp
        cases hda : denoteArgs _ args with
        | none => rw [hda] at hwp; exact False.elim (wp_hlt_false hwp)
        | some vArgs =>
          rw [hda] at hwp; dsimp only at hwp; rw [wp_jump] at hwp
          obtain ⟨ivA, hdIv, hIvEq⟩ := denoteArg_getPairIv_val 32 .bool ivIsSecond hda
          have hStep := matchInc1Sym2_correct (argToSym2_correct hEnv _ hdIv) hInc
          rw [hIvEq] at hStep
          let accArg : Arg K .bool := match ivIsSecond, args with
            | false, (_, a, ()) => a | true, (a, _, ()) => a
          have hdAcc : ∃ accA : Arg Val .bool,
              denoteArg (vsLocal ++ pushTup (mkPairVal 32 .bool ivIsSecond iVal accVal) vsOuter)
                accArg = some accA ∧
              accA.val = getPairAccVal 32 .bool ivIsSecond (vals vArgs) := by
            cases ivIsSecond with
            | false =>
              rcases args with ⟨a0, a1, u⟩; cases u
              rw [denoteArgs_pair_eq] at hda
              cases h0 : denoteArg _ a0 with
              | none => rw [h0] at hda; cases hda
              | some v0 =>
                rw [h0] at hda
                cases h1 : denoteArg _ a1 with
                | none => rw [h1] at hda; cases hda
                | some v1 => rw [h1] at hda; cases hda; exact ⟨v1, rfl, rfl⟩
            | true =>
              rcases args with ⟨a0, a1, u⟩; cases u
              rw [denoteArgs_pair_eq] at hda
              cases h0 : denoteArg _ a0 with
              | none => rw [h0] at hda; cases hda
              | some v0 =>
                rw [h0] at hda
                cases h1 : denoteArg _ a1 with
                | none => rw [h1] at hda; cases hda
                | some v1 => rw [h1] at hda; cases hda; exact ⟨v0, rfl, rfl⟩
          obtain ⟨accA, hdaAcc, hAccEq⟩ := hdAcc
          have hAccRel := argToSym2_correct hEnv accArg hdaAcc
          have hAccMatch : (match argToSym2 true ivIsSecond .bool env accArg with
            | .accOrEqU32 baseArg baseDisp off? target =>
              some (Scan4Spec.mk isLt bnd baseArg baseDisp off? target)
            | _ => none) = some sp := by
            cases ivIsSecond <;> exact hm
          cases hSym : argToSym2 true ivIsSecond .bool env accArg with
          | accOrEqU32 bArg disp o? tgt =>
            rw [hSym] at hAccMatch hAccRel
            simp only [Option.some.injEq] at hAccMatch; subst hAccMatch
            obtain ⟨accB, bA, oVal, tgtA, v, hAccB, hdb, hdo, hdt, hld, hvEq⟩ := hAccRel
            have hBEq : accVal = accB := sigma_val_eq hAccB
            have hValEq : accA.val = (accVal || decide (v = tgtA.val)) := by
              rw [hBEq]; exact sigma_val_eq hvEq
            refine ⟨bA, oVal, tgtA, v, hdb, hdo, hdt, hld, ?_⟩
            have hEta := mkPairVal_eta 32 .bool ivIsSecond (vals vArgs)
            rw [← hEta, hStep, ← hAccEq, hValEq] at hwp
            exact hwp
          | _ => rw [hSym] at hAccMatch; cases hAccMatch
    · rw [dite_eq_right hTs] at hm; cases hm
  | .store _ _ _, _, _, _, _, _, hm, _ | .call _ _ _ _, _, _, _, _, _, hm, _
  | .jnz _ _ _, _, _, _, _, _, hm, _ | .jump (_ + 1) _, _, _, _, _, _, hm, _
  | .ret _, _, _, _, _, _, hm, _ | .exit _ _, _, _, _, _, _, hm, _
  | .hlt, _, _, _, _, _, hm, _ | .group _ _, _, _, _, _, _, hm, _ => by
    simp [matchScan4Tail] at hm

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
  | .let_ op k, env, vsLocal, hEnv, hm, hwp => by
    dsimp only [matchScan4Body] at hm
    cases hp : isTotalPureOp op.code with
    | false => rw [hp] at hm; cases hm
    | true =>
      rw [hp] at hm
      rw [denote_let_eq] at hwp
      cases hda : denoteArgs _ op.args with
      | none => rw [hda] at hwp; exact False.elim (wp_hlt_false hwp)
      | some valArgs =>
        rw [hda] at hwp; dsimp only [Op.wp] at hwp; rw [wp_let] at hwp
        obtain ⟨res, hP, hm', _⟩ := totalPure_let_wp_step2 hEnv op hp hda hwp
        rw [pushTup_append_assoc] at hP
        exact matchScan4Body_step hBnd hCmp k hm' hm hP
  | .jnz c t _, env, vsLocal, hEnv, hm, hwp => by
    dsimp only [matchScan4Body] at hm
    cases hc : argToSym2 true ivIsSecond .bool env c with
    | cmpU32 isLt bnd =>
      rw [hc] at hm
      obtain ⟨hLtEq, hBndEq⟩ := matchScan4Tail_fields t env false hm
      rw [denote_jnz_eq] at hwp
      cases hdc : denoteArg _ c with
      | none => rw [hdc] at hwp; exact False.elim (wp_hlt_false hwp)
      | some cV =>
        rw [hdc] at hwp; dsimp only [wp] at hwp
        have hRel := argToSym2_correct hEnv c hdc; rw [hc] at hRel
        obtain ⟨_, bndA', hdb', hEqC⟩ := hRel
        rw [hBndEq] at hBnd; rw [hBnd] at hdb'; cases hdb'
        have hcTrue : cV.val = true := by
          have hC := sigma_val_eq hEqC
          have hSw : iVal.setWidth 32 = iVal := rfl
          rw [hSw] at hC; rw [hC, ← hLtEq]
          cases hLt : sp.isLt <;> simp [cmpBoundOk2, hLt] at hCmp ⊢ <;> exact hCmp
        exact matchScan4Tail_spec t hEnv hm (hwp.1 hcTrue)
    | _ => rw [hc] at hm; cases hm
  | .load _ _ _, _, _, _, hm, _ | .store _ _ _, _, _, _, hm, _
  | .call _ _ _ _, _, _, _, hm, _ | .jump _ _, _, _, _, hm, _
  | .ret _, _, _, _, hm, _ | .exit _ _, _, _, _, hm, _
  | .hlt, _, _, _, hm, _ | .group _ _, _, _, _, hm, _ => by
    simp [matchScan4Body] at hm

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
  | .let_ op k, env, vsLocal, hEnv, hm, hwp => by
    dsimp only [matchScan4Body] at hm
    cases hp : isTotalPureOp op.code with
    | false => rw [hp] at hm; cases hm
    | true =>
      rw [hp] at hm; dsimp only [stripJnzTrue]
      rw [denote_let_eq] at hwp ⊢
      cases hda : denoteArgs _ op.args with
      | none => rw [hda] at hwp; exact False.elim (wp_hlt_false hwp)
      | some valArgs =>
        rw [hda] at hwp; dsimp only [Op.wp] at hwp ⊢; rw [wp_let] at hwp ⊢
        obtain ⟨res, hP, hm', hBack⟩ := totalPure_let_wp_step2 hEnv op hp hda hwp
        refine hBack _ ?_
        rw [pushTup_append_assoc] at hP ⊢
        exact stripJnzTrue_of_matchScan4 hBnd hCmp k hm' hm hP
  | .jnz c t _, env, vsLocal, hEnv, hm, hwp => by
    dsimp only [matchScan4Body] at hm
    cases hc : argToSym2 true ivIsSecond .bool env c with
    | cmpU32 isLt bnd =>
      rw [hc] at hm
      obtain ⟨hLtEq, hBndEq⟩ := matchScan4Tail_fields t env false hm
      dsimp only [stripJnzTrue]; rw [denote_jnz_eq] at hwp
      cases hdc : denoteArg _ c with
      | none => rw [hdc] at hwp; exact False.elim (wp_hlt_false hwp)
      | some cV =>
        rw [hdc] at hwp; dsimp only [wp] at hwp
        have hRel := argToSym2_correct hEnv c hdc; rw [hc] at hRel
        obtain ⟨_, bndA', hdb', hEqC⟩ := hRel
        rw [hBndEq] at hBnd; rw [hBnd] at hdb'; cases hdb'
        have hcTrue : cV.val = true := by
          have hC := sigma_val_eq hEqC
          have hSw : iVal.setWidth 32 = iVal := rfl
          rw [hSw] at hC; rw [hC, ← hLtEq]
          cases hLt : sp.isLt <;> simp [cmpBoundOk2, hLt] at hCmp ⊢ <;> exact hCmp
        exact hwp.1 hcTrue
    | _ => rw [hc] at hm; cases hm
  | .load _ _ _, _, _, _, hm, _ | .store _ _ _, _, _, _, hm, _
  | .call _ _ _ _, _, _, _, hm, _ | .jump _ _, _, _, _, hm, _
  | .ret _, _, _, _, hm, _ | .exit _ _, _, _, _, hm, _
  | .hlt, _, _, _, hm, _ | .group _ _, _, _, _, hm, _ => by
    simp [matchScan4Body] at hm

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
  | .let_ op k, env, vsLocal, hEnv, hm, hwp => by
    dsimp only [matchScan4Body] at hm
    cases hp : isTotalPureOp op.code with
    | false => rw [hp] at hm; cases hm
    | true =>
      rw [hp] at hm; dsimp only [stripJnzFalse]
      rw [denote_let_eq] at hwp ⊢
      cases hda : denoteArgs _ op.args with
      | none => rw [hda] at hwp; exact False.elim (wp_hlt_false hwp)
      | some valArgs =>
        rw [hda] at hwp; dsimp only [Op.wp] at hwp ⊢; rw [wp_let] at hwp ⊢
        obtain ⟨res, hP, hm', hBack⟩ := totalPure_let_wp_step2 hEnv op hp hda hwp
        refine hBack _ ?_
        rw [pushTup_append_assoc] at hP ⊢
        exact stripJnzFalse_of_matchScan4 hBnd hNotCmp k hm' hm hP
  | .jnz c t _, env, vsLocal, hEnv, hm, hwp => by
    dsimp only [matchScan4Body] at hm
    cases hc : argToSym2 true ivIsSecond .bool env c with
    | cmpU32 isLt bnd =>
      rw [hc] at hm
      obtain ⟨hLtEq, hBndEq⟩ := matchScan4Tail_fields t env false hm
      dsimp only [stripJnzFalse]; rw [denote_jnz_eq] at hwp
      cases hdc : denoteArg _ c with
      | none => rw [hdc] at hwp; exact False.elim (wp_hlt_false hwp)
      | some cV =>
        rw [hdc] at hwp; dsimp only [wp] at hwp
        have hRel := argToSym2_correct hEnv c hdc; rw [hc] at hRel
        obtain ⟨_, bndA', hdb', hEqC⟩ := hRel
        rw [hBndEq] at hBnd; rw [hBnd] at hdb'; cases hdb'
        have hcFalse : cV.val = false := by
          have hC := sigma_val_eq hEqC
          have hSw : iVal.setWidth 32 = iVal := rfl
          rw [hSw] at hC; rw [hC, ← hLtEq]
          cases hLt : sp.isLt <;> simp [cmpBoundOk2, hLt] at hNotCmp ⊢ <;> exact hNotCmp
        exact hwp.2 hcFalse
    | _ => rw [hc] at hm; cases hm
  | .load _ _ _, _, _, _, hm, _ | .store _ _ _, _, _, _, hm, _
  | .call _ _ _ _, _, _, _, hm, _ | .jump _ _, _, _, _, hm, _
  | .ret _, _, _, _, hm, _ | .exit _ _, _, _, _, hm, _
  | .hlt, _, _, _, hm, _ | .group _ _, _, _, _, hm, _ => by
    simp [matchScan4Body] at hm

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
  | 0, iv, m, hLe, hDiff, hJL => by
    have hEq : iv = bndA.val := BitVec.eq_of_toNat_eq (by omega)
    rw [← hEq]; exact hJL
  | k + 1, iv, m, hLe, hDiff, hJL => by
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
  dsimp only [mkScan4Core]
  rw [denote_load_eq]
  have hdP0 : denoteArg (vsCore ++ vsW) (.var 0) = some (.var (t := i64) ptr0) := by
    simpa using denoteArg_var_append (vsPre := []) (vsMid := vsCore) (vsRest := vsW) hHeadC
  rw [hdP0]; dsimp only [wp]; refine ⟨v0, hld0, ?_⟩
  rw [wp_let_op2]
  have hdP0_1 : denoteArg (⟨i32,
    v0⟩ :: (vsCore ++ vsW)) (.var 1) = some (.var (t := i64) ptr0) := by
    simpa using denoteArg_var_append (vsPre := [⟨i32, v0⟩]) (vsMid := vsCore) (vsRest := vsW) hHeadC
  rw [hdP0_1]; change (OpCode.add i64).wp (ptr0, 4#64, ()) _
  dsimp only [OpCode.wp, lift2]; rw [pushTup_singleton (t := i64)]
  rw [denote_load_eq, denoteArg_var0]; dsimp only [wp]; refine ⟨v1, hld1, ?_⟩
  rw [wp_let_op2]
  have hdP0_3 : denoteArg (⟨i32, v1⟩ :: ⟨i64, ptr0 + 4#64⟩ :: ⟨i32, v0⟩ :: (vsCore ++ vsW))
      (.var 3) = some (.var (t := i64) ptr0) := by
    simpa using denoteArg_var_append
      (vsPre := [⟨i32, v1⟩, ⟨i64, ptr0 + 4#64⟩, ⟨i32, v0⟩]) (vsMid := vsCore) (vsRest := vsW) hHeadC
  rw [hdP0_3]; change (OpCode.add i64).wp (ptr0, 8#64, ()) _
  dsimp only [OpCode.wp, lift2]; rw [pushTup_singleton (t := i64)]
  rw [denote_load_eq, denoteArg_var0]; dsimp only [wp]; refine ⟨v2, hld2, ?_⟩
  rw [wp_let_op2]
  have hdP0_5 : denoteArg (⟨i32, v2⟩ :: ⟨i64, ptr0 + 8#64⟩ :: ⟨i32, v1⟩ ::
      ⟨i64, ptr0 + 4#64⟩ :: ⟨i32, v0⟩ :: (vsCore ++ vsW)) (.var 5) =
      some (.var (t := i64) ptr0) := by
    simpa using denoteArg_var_append
      (vsPre := [⟨i32, v2⟩, ⟨i64, ptr0 + 8#64⟩, ⟨i32, v1⟩, ⟨i64, ptr0 + 4#64⟩, ⟨i32, v0⟩])
      (vsMid := vsCore) (vsRest := vsW) hHeadC
  rw [hdP0_5]; change (OpCode.add i64).wp (ptr0, 12#64, ()) _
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
  change wp Γ Q X (denote Val Cont (.group (sig := [[]]) (.cons hitBlk .nil) cmpChain)
    vsGrp ls3) m'
  rw [denote_group_eq]
  let hBodies : Tup Cont [[]] → Blocks Val Cont rs [[]] := fun Js =>
    denoteB Val Cont (.cons (ts := []) hitBlk .nil) vsGrp (pushTup Js ls3)
  have hWfH (Js₁ Js₂ : Tup Cont [[]]) :=
    denoteB_wf (.cons (ts := []) hitBlk .nil) hRelVG (ctxRel_pushTup Js₁ Js₂ hRelLG)
  rw [wp_group_iff hGG hDG hWfH (fun Js₁ Js₂ =>
    denote_wf cmpChain hRelVG (ctxRel_pushTup Js₁ Js₂ hRelLG))]
  let JHit : Cont [] := (lfp Γ Q X hBodies).fst
  have hPushH : pushTup (lfp Γ Q X hBodies) ls3 = ⟨[], JHit⟩ :: ls3 := by
    cases hEq : lfp Γ Q X hBodies with | mk jh u' => cases u'; dsimp only [JHit]; rw [hEq]; rfl
  rw [hPushH]
  have hVsGrpSplit : ∀ (vsExtra : List ((t : Ty) × Val t)),
      ∃ vsP : List ((t : Ty) × Val t),
        vsP.length = vsExtra.length + (d3 + 7) ∧ vsExtra ++ vsGrp = vsP ++ vs := by
    intro vsExtra
    refine ⟨vsExtra ++ vs7 ++ vsCore ++ pushTup (mkPairVal 32 .bool ivIsSecond iv acc) vs5, ?_, ?_⟩
    · have hP5 : (pushTup (mkPairVal 32 .bool ivIsSecond iv acc) vs5).length = 7 := by
        cases ivIsSecond with
        | false =>
          have hP : pushTup (mkPairVal 32 .bool false iv acc) vs5 = ⟨.bool, acc⟩ :: ⟨i32,
            iv⟩ :: vs5 := rfl
          rw [hP]; simp [hLen5]
        | true =>
          have hP : pushTup (mkPairVal 32 .bool true iv acc) vs5 = ⟨i32, iv⟩ :: ⟨.bool,
            acc⟩ :: vs5 := rfl
          rw [hP]; simp [hLen5]
      simp [vs7, hLenC, hP5, d3]
    · have hW : vsW = pushTup (mkPairVal 32 .bool ivIsSecond iv acc) vs5 ++ vs := by
        cases ivIsSecond <;> rfl
      simp [vsGrp, hW, List.append_assoc]
  have hShiftGrp : ∀ (vsExtra : List ((t : Ty) × Val t)) {t : Ty} (a : Arg K t)
      {aV : Arg Val t}, denoteArg vs a = some aV →
      denoteArg (vsExtra ++ vsGrp) (tArgShift (vsExtra.length + (d3 + 7)) a) = some aV := by
    intro vsExtra t a aV ha
    obtain ⟨vsP, hLenP, hEqP⟩ := hVsGrpSplit vsExtra
    rw [hEqP, ← hLenP]; exact hShiftPre vsP a ha
  have hHitOk : (decide (v0 = tgtA.val) || decide (v1 = tgtA.val) ||
      decide (v2 = tgtA.val) || decide (v3 = tgtA.val)) = true → JHit () m' := by
    intro hAnyHit
    have hClH := (closed_iff Γ Q X (hBodies (lfp Γ Q X hBodies)) (lfp Γ Q X hBodies)).mp
      (lfp_closed hGG hDG hWfH) .here () m'
    apply hClH
    dsimp only [hBodies]; rw [denoteB_cons_eq, hPushH]
    change wp Γ Q X (denote Val Cont hitBlk vsGrp (⟨[], JHit⟩ :: ls3)) m'
    dsimp only [hitBlk]
    cases hLtC : sp.isLt with
    | true =>
      simp only [↓reduceIte]
      rw [denote_jump_eq]
      have hL3 : lookupL (⟨[], JHit⟩ :: ls3) sig 3 = some JExit := by
        dsimp only [ls3, lookupL, listGet?]; exact castListTy_self _ _
      have hBndG : denoteArg vsGrp (tArgShift (d3 + 7) sp.bound) = some bndA := by
        simpa using hShiftGrp [] sp.bound hBnd
      obtain ⟨vArgs, hda, hvEq⟩ := denoteArgs_mkPairTup 32 .bool ivIsSecond
        hBndG (show denoteArg vsGrp (.imm (t := .bool) true) = some (.imm (t :=
          .bool) true) from rfl)
      rw [hL3, hda]; dsimp only; rw [wp_jump, hvEq]
      exact hHitLt hLtC hAnyHit
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [wp_let_op2]
      have hdIvG : denoteArg vsGrp (.var (d3 + ivIdx0)) = some (.var (t := i32) iv) := by
        have hBase7 := denoteArg_pairIvIdx (tAcc := .bool) (ivIsSecond := ivIsSecond)
          (vs7 ++ vsCore) vsAll iv acc
        have hLen : (vs7 ++ vsCore).length = d3 := by simp [vs7, hLenC, d3]
        have hIdx : pairIvIdx (vs7 ++ vsCore).length ivIsSecond = d3 + ivIdx0 := by
          cases ivIsSecond <;> simp [pairIvIdx, ivIdx0, hLen]
        rw [hIdx] at hBase7; simpa [vsGrp, vsW, List.append_assoc] using hBase7
      rw [hdIvG]; change (OpCode.add i32).wp (iv, 4#32, ()) _
      dsimp only [OpCode.wp, lift2]; rw [pushTup_singleton (t := i32)]
      rw [denote_jump_eq, lookupL_1]
      obtain ⟨vArgs, hda, hvEq⟩ := denoteArgs_mkPairTup 32 .bool ivIsSecond
        (show denoteArg (⟨i32, iv + 4#32⟩ :: vsGrp) (.var 0) = some (.var (t := i32) (iv + 4#32))
          from denoteArg_var0 _ _)
        (show denoteArg (⟨i32, iv + 4#32⟩ :: vsGrp) (.imm (t := .bool) true) =
          some (.imm (t := .bool) true) from rfl)
      rw [hda]; dsimp only; rw [wp_jump, hvEq]
      exact hHitLe hLtC hAnyHit
  have hJumpHit : ∀ (vsX : List ((t : Ty) × Val t)),
      JHit () m' →
      wp Γ Q X (denote Val Cont (.jump (ts := []) 0 ()) vsX (⟨[], JHit⟩ :: ls3)) m' := by
    intro vsX hJ; rw [denote_jump_eq, lookupL_0]; exact hJ
  dsimp only [cmpChain]
  have hTgt0 : denoteArg vsGrp tgt = some tgtA := by simpa [tgt] using hShiftGrp [] sp.target hTgt
  have hV0 : denoteArg vsGrp (.var 6) = some (.var (t := i32) v0) := by
    simp only [vsGrp, vs7, List.cons_append, List.nil_append, denoteArg, lookupV, listGet?]
    rw [castTy_self]
  rw [wp_let_op2, hV0, hTgt0]
  refine liftOp_cmp_args_wp hw32 (o := .eq) (a := (.var v0 : Arg Val i32)) (b := tgtA) ?_
  rw [pushTup_singleton (t := Ty.bool), denote_jnz_eq, denoteArg_var0]; dsimp only [wp]
  let e0 : Bool := CmpOp.eq.evalBits (Arg.var (t := i32) v0).val tgtA.val
  constructor
  · intro he0
    have hEq0 : decide (v0 = tgtA.val) = true := he0
    exact hJumpHit _ (hHitOk (by simp [hEq0]))
  · intro hne0
    have hNe0 : decide (v0 = tgtA.val) = false := hne0
    have hTgt1 : denoteArg (⟨.bool, e0⟩ :: vsGrp) (tArgShift 1 tgt) = some tgtA := by
      have h1 := hShiftGrp [⟨.bool, e0⟩] sp.target hTgt
      have hSh : tArgShift 1 tgt = tArgShift (1 + (d3 + 7)) sp.target := by
        dsimp only [tgt, d3]; cases sp.target with
        | imm _ => rfl
        | var idx =>
          simp only [tArgShift, shiftArgAbove, Nat.zero_le, ↓reduceIte]
          exact congrArg Arg.var (by ac_rfl)
      rw [hSh]; simpa using h1
    have hV1 : denoteArg (⟨.bool, e0⟩ :: vsGrp) (.var 5) = some (.var (t := i32) v1) := by
      simp only [vsGrp, vs7, List.cons_append, List.nil_append, denoteArg, lookupV, listGet?]
      rw [castTy_self]
    rw [wp_let_op2, hV1, hTgt1]
    refine liftOp_cmp_args_wp hw32 (o := .eq) (a := (.var v1 : Arg Val i32)) (b := tgtA) ?_
    rw [pushTup_singleton (t := Ty.bool), denote_jnz_eq, denoteArg_var0]; dsimp only [wp]
    let e1 : Bool := CmpOp.eq.evalBits (Arg.var (t := i32) v1).val tgtA.val
    constructor
    · intro he1
      have hEq1 : decide (v1 = tgtA.val) = true := he1
      exact hJumpHit _ (hHitOk (by simp [hEq1]))
    · intro hne1
      have hNe1 : decide (v1 = tgtA.val) = false := hne1
      have hTgt2 : denoteArg (⟨.bool, e1⟩ :: ⟨.bool,
        e0⟩ :: vsGrp) (tArgShift 2 tgt) = some tgtA := by
        have h2 := hShiftGrp [⟨.bool, e1⟩, ⟨.bool, e0⟩] sp.target hTgt
        have hSh : tArgShift 2 tgt = tArgShift (2 + (d3 + 7)) sp.target := by
          dsimp only [tgt, d3]; cases sp.target with
          | imm _ => rfl
          | var idx =>
            simp only [tArgShift, shiftArgAbove, Nat.zero_le, ↓reduceIte]
            exact congrArg Arg.var (by ac_rfl)
        rw [hSh]; simpa using h2
      have hV2 : denoteArg (⟨.bool, e1⟩ :: ⟨.bool, e0⟩ :: vsGrp) (.var 4) =
          some (.var (t := i32) v2) := by
        simp only [vsGrp, vs7, List.cons_append, List.nil_append, denoteArg, lookupV, listGet?]
        rw [castTy_self]
      rw [wp_let_op2, hV2, hTgt2]
      refine liftOp_cmp_args_wp hw32 (o := .eq) (a := (.var v2 : Arg Val i32)) (b := tgtA) ?_
      rw [pushTup_singleton (t := Ty.bool), denote_jnz_eq, denoteArg_var0]; dsimp only [wp]
      let e2 : Bool := CmpOp.eq.evalBits (Arg.var (t := i32) v2).val tgtA.val
      constructor
      · intro he2
        have hEq2 : decide (v2 = tgtA.val) = true := he2
        exact hJumpHit _ (hHitOk (by simp [hEq2]))
      · intro hne2
        have hNe2 : decide (v2 = tgtA.val) = false := hne2
        have hTgt3 : denoteArg (⟨.bool, e2⟩ :: ⟨.bool, e1⟩ :: ⟨.bool, e0⟩ :: vsGrp)
            (tArgShift 3 tgt) = some tgtA := by
          have h3 := hShiftGrp [⟨.bool, e2⟩, ⟨.bool, e1⟩, ⟨.bool, e0⟩] sp.target hTgt
          have hSh : tArgShift 3 tgt = tArgShift (3 + (d3 + 7)) sp.target := by
            dsimp only [tgt, d3]; cases sp.target with
            | imm _ => rfl
            | var idx =>
              simp only [tArgShift, shiftArgAbove, Nat.zero_le, ↓reduceIte]
              exact congrArg Arg.var (by ac_rfl)
          rw [hSh]; simpa using h3
        have hV3 : denoteArg (⟨.bool, e2⟩ :: ⟨.bool, e1⟩ :: ⟨.bool, e0⟩ :: vsGrp) (.var 3) =
            some (.var (t := i32) v3) := by
          simp only [vsGrp, vs7, List.cons_append, List.nil_append, denoteArg, lookupV, listGet?]
          rw [castTy_self]
        rw [wp_let_op2, hV3, hTgt3]
        refine liftOp_cmp_args_wp hw32 (o := .eq) (a := (.var v3 : Arg Val i32)) (b := tgtA) ?_
        rw [pushTup_singleton (t := Ty.bool), denote_jnz_eq, denoteArg_var0]; dsimp only [wp]
        let e3 : Bool := CmpOp.eq.evalBits (Arg.var (t := i32) v3).val tgtA.val
        constructor
        · intro he3
          have hEq3 : decide (v3 = tgtA.val) = true := he3
          exact hJumpHit _ (hHitOk (by simp [hEq3]))
        · intro hne3
          have hNe3 : decide (v3 = tgtA.val) = false := hne3
          dsimp only [miss]
          let vsMiss := [⟨.bool, e3⟩, ⟨.bool, e2⟩, ⟨.bool, e1⟩, ⟨.bool, e0⟩] ++ vs7 ++ vsCore
          rw [wp_let_op2]
          have hdIvM : denoteArg (⟨.bool, e3⟩ :: ⟨.bool, e2⟩ :: ⟨.bool, e1⟩ :: ⟨.bool, e0⟩ :: vsGrp)
              (.var (d3 + 4 + ivIdx0)) = some (.var (t := i32) iv) := by
            have hBase := denoteArg_pairIvIdx (tAcc := .bool) (ivIsSecond :=
              ivIsSecond) vsMiss vsAll iv acc
            have hLen : vsMiss.length = d3 + 4 := by simp [vsMiss, vs7, hLenC, d3]
            have hIdx : pairIvIdx vsMiss.length ivIsSecond = d3 + 4 + ivIdx0 := by
              cases ivIsSecond <;> simp [pairIvIdx, ivIdx0, hLen]
            rw [hIdx] at hBase; simpa [vsMiss, vsGrp, vsW, List.append_assoc] using hBase
          rw [hdIvM]; change (OpCode.add i32).wp (iv, 4#32, ()) _
          dsimp only [OpCode.wp, lift2]; rw [pushTup_singleton (t := i32)]
          rw [denote_jump_eq, lookupL_1]
          have hdAccM : denoteArg (⟨i32, iv + 4#32⟩ :: ⟨.bool, e3⟩ :: ⟨.bool, e2⟩ ::
              ⟨.bool, e1⟩ :: ⟨.bool, e0⟩ :: vsGrp) (.var (d3 + 5 + accIdx0)) =
              some (.var (t := .bool) acc) := by
            have hBase := denoteArg_pairAccIdx (tAcc := .bool) (ivIsSecond := ivIsSecond)
              (⟨i32, iv + 4#32⟩ :: vsMiss) vsAll iv acc
            have hLen : (⟨i32, iv + 4#32⟩ :: vsMiss).length = d3 + 5 := by
              simp [vsMiss, vs7, hLenC, d3]
            have hIdx : pairAccIdx (⟨i32, iv + 4#32⟩ :: vsMiss).length ivIsSecond =
                d3 + 5 + accIdx0 := by
              cases ivIsSecond <;> simp [pairAccIdx, accIdx0, hLen]
            rw [hIdx] at hBase; simpa [vsMiss, vsGrp, vsW, List.append_assoc] using hBase
          obtain ⟨vArgs, hda, hvEq⟩ := denoteArgs_mkPairTup 32 .bool ivIsSecond
            (show denoteArg (⟨i32, iv + 4#32⟩ :: ⟨.bool, e3⟩ :: ⟨.bool, e2⟩ :: ⟨.bool, e1⟩ ::
              ⟨.bool, e0⟩ :: vsGrp) (.var 0) = some (.var (t := i32) (iv +
                4#32)) from denoteArg_var0 _ _)
            hdAccM
          rw [hda]; dsimp only; rw [wp_jump, hvEq]
          exact hMiss hNe0 hNe1 hNe2 hNe3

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
  let hM32 : (Ty.bits 32).mask = Ty.bool := rfl
  let cmpOp : CmpOp := if sp.isLt then .ult else .ule
  let ivIdx0 := pairIvIdx 0 ivIsSecond
  let accIdx0 := pairAccIdx 0 ivIsSecond
  dsimp only [mkScan4Wrapper]
  refine mkDoWhileTail2_wp (is32 := true) hInit hBnd hFlsJ0
    (matchScan4Body_checkTrueArm body #[] #[] envIvSub_empty hm)
    (fun J iv acc m' hc h => stripJnzTrue_of_matchScan4 (m0 :=
      m') hBnd hc body sym2EnvMatch_empty hm h)
    (fun J iv acc m' hnc h => stripJnzFalse_of_matchScan4 (m0 :=
      m') hBnd hnc body sym2EnvMatch_empty hm h)
    hwp ?_
  intro JLoop JDoWhile JExit hJInit hLoopStep hExitOk hDwOk
  obtain ⟨initIvA, hdInitIv, hInitIvEq⟩ := denoteArg_getPairIv_val 32 .bool ivIsSecond hInit
  have hw32 : (32 : Nat) = 32 ∨ (32 : Nat) = 64 := Or.inl rfl
  have hShiftPre : ∀ (vsPre : List ((t : Ty) × Val t)) {t : Ty} (a : Arg K t) {aV : Arg Val t},
      denoteArg vs a = some aV → denoteArg (vsPre ++ vs) (tArgShift vsPre.length a) = some aV :=
    fun vsPre _ a _ ha => by simpa [ha] using denoteArg_shiftArgAbove [] vsPre vs a
  have hShiftInit : ∀ (vsPre : List ((t : Ty) × Val t)),
      denoteArgs (vsPre ++ vs) (shiftTupAbove 0 vsPre.length initArgs) = some initA :=
    fun vsPre => by simpa [hInit] using denoteArgs_shiftTupAbove [] vsPre vs initArgs
  rw [wp_let_op2, hdInitIv, hBnd]
  refine liftOp_cmp_args_wp hw32 (o := cmpOp) (a := initIvA) (b := bndA) ?_
  rw [pushTup_singleton (t := Ty.bool), denote_jnz_eq, denoteArg_var0]; dsimp only [wp]
  let cInit : Bool := cmpOp.evalBits initIvA.val bndA.val
  constructor
  · intro hInitTrue
    change cmpOp.evalBits initIvA.val bndA.val = true at hInitTrue
    have hInitOk : cmpBoundOk2 32 sp.isLt initIvA.val bndA.val := by
      dsimp only [cmpOp] at hInitTrue
      cases hLt : sp.isLt <;>
        simp [cmpBoundOk2, hLt, CmpOp.evalBits, BitVec.ult, BitVec.ule, BitVec.lt_def,
          BitVec.le_def]
          at hInitTrue ⊢ <;> omega
    have hInitLe : initIvA.val ≤ bndA.val := by
      cases hLt : sp.isLt <;> simp [cmpBoundOk2, hLt, BitVec.le_def,
        BitVec.lt_def] at hInitOk ⊢ <;> omega
    have hBnd1 : denoteArg (⟨.bool, cInit⟩ :: vs) (tArgShift 1 sp.bound) = some bndA :=
      hShiftPre [⟨.bool, cInit⟩] sp.bound hBnd
    have hInitIv1 : denoteArg (⟨.bool,
      cInit⟩ :: vs) (tArgShift 1 (getPairIv 32 .bool ivIsSecond initArgs)) =
        some initIvA := hShiftPre [⟨.bool, cInit⟩] _ hdInitIv
    rw [wp_let_op2, hBnd1, hInitIv1]
    refine liftOp_sub_args_wp hw32 (a := bndA) (b := initIvA) ?_
    rw [pushTup_singleton (t := i32), wp_let_op2, denoteArg_var0]
    have hImm4 : denoteArg (⟨i32, bndA.val - initIvA.val⟩ :: ⟨.bool, cInit⟩ :: vs)
        (.imm 4#32 : Arg K i32) = some (.imm 4#32) := rfl
    rw [hImm4]
    refine liftOp_cmp_args_wp hw32 (o := .uge)
      (a := (.var (bndA.val - initIvA.val) : Arg Val i32)) (b := (.imm 4#32 : Arg Val i32)) ?_
    rw [pushTup_singleton (t := Ty.bool), denote_jnz_eq, denoteArg_var0]; dsimp only [wp]
    let cGe4 : Bool := CmpOp.uge.evalBits
      (Arg.var (t := i32) (bndA.val - initIvA.val)).val (Arg.imm (t := i32) 4#32).val
    let vs3 : List ((t : Ty) × Val t) := [⟨.bool, cGe4⟩, ⟨i32, bndA.val - initIvA.val⟩, ⟨.bool,
      cInit⟩]
    constructor
    · intro hGe4
      have huW : (4 : Nat) < 2 ^ 32 := by decide
      have hRemGe : 4 ≤ (bndA.val - initIvA.val).toNat := by
        change CmpOp.uge.evalBits (bndA.val - initIvA.val) 4#32 = true at hGe4
        simp only [CmpOp.evalBits, BitVec.ule, decide_eq_true_eq] at hGe4
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt huW] at hGe4; exact hGe4
      have hSubNat : (bndA.val - initIvA.val).toNat = bndA.val.toNat - initIvA.val.toNat :=
        BitVec.toNat_sub_of_le hInitLe
      have huBnd : 4 ≤ bndA.val.toNat := by omega
      have hBnd3 : denoteArg (⟨.bool, cGe4⟩ :: ⟨i32, bndA.val - initIvA.val⟩ :: ⟨.bool,
        cInit⟩ :: vs)
          (tArgShift 3 sp.bound) = some bndA := hShiftPre vs3 sp.bound hBnd
      have hImm4' : denoteArg (⟨.bool, cGe4⟩ :: ⟨i32, bndA.val - initIvA.val⟩ :: ⟨.bool,
        cInit⟩ :: vs)
          (.imm 4#32 : Arg K i32) = some (.imm 4#32) := rfl
      rw [wp_let_op2, hBnd3, hImm4']
      refine liftOp_sub_args_wp hw32 (a := bndA) (b := (.imm 4#32 : Arg Val i32)) ?_
      rw [pushTup_singleton (t := i32)]
      let lim : BitVec 32 := bndA.val - (Arg.imm (t := i32) 4#32).val
      let vs4 : List ((t : Ty) × Val t) := ⟨i32, lim⟩ :: vs3
      have hBase4 : denoteArg (⟨i32, lim⟩ :: ⟨.bool, cGe4⟩ :: ⟨i32, bndA.val - initIvA.val⟩ ::
          ⟨.bool, cInit⟩ :: vs) (tArgShift 4 sp.baseArg) = some bA := hShiftPre vs4 sp.baseArg hBase
      have hDisp4 : denoteArg (⟨i32, lim⟩ :: ⟨.bool, cGe4⟩ :: ⟨i32, bndA.val - initIvA.val⟩ ::
          ⟨.bool, cInit⟩ :: vs) (.imm sp.baseDisp : Arg K i64) = some (.imm sp.baseDisp) := rfl
      rw [wp_let_op2, hBase4, hDisp4]
      change (OpCode.add i64).wp (bA.val, sp.baseDisp, ()) _
      dsimp only [OpCode.wp, lift2]; rw [pushTup_singleton (t := i64)]
      let basePtr : BitVec 64 := bA.val + sp.baseDisp
      let vs5 : List ((t : Ty) × Val t) := ⟨i64, basePtr⟩ :: vs4
      let vsAll := vs5 ++ vs
      let ls2 : List ((ts : List Ty) × Cont ts) := ⟨sig, JDoWhile⟩ :: ⟨sig, JExit⟩ :: ls
      have hG5 := ctx_diagV_of_vs (vs := vsAll); have hD2 := ctx_monoD_of_ls (ls := ls2)
      have hRelV5 := ctxRel_refl_vs (vs := vsAll); have hRelL2 := ctxRel_refl_ls (ls := ls2)
      rw [denote_group_eq]
      let withIdx (d1 : Nat) : TFlat rs :=
        .let_ (op2 (.shl i64) (.var 0) (.imm 2#64))
          (.let_ (op2 (.add i64) (.var (d1 + 3)) (.var 0))
            (mkScan4Core ivIsSecond sp (d1 + 2)))
      let wideBody : TFlat rs :=
        .let_ (op1 (.zext 32 64) (.var (ivIdx0 + 1)))
          (match sp.off? with
           | none => withIdx 2
           | some off =>
             .let_ (op2 (.add i64) (.var 0) (tArgShift 9 off))
               (withIdx 3))
      let wb : TFlat rs :=
        .let_ (op2 (.cmp .ule i32 .bool hM32) (.var ivIdx0) (.var 3))
          (.jnz (.var 0) wideBody
            (.let_ (op2 (.cmp cmpOp i32 .bool hM32) (.var (ivIdx0 + 1)) (tArgShift 8 sp.bound))
              (.jnz (.var 0)
                (.jump (ts := sig) 1
                  (mkPairTup 32 .bool ivIsSecond (.var (ivIdx0 + 2)) (.var (accIdx0 + 2))))
                (.jump (ts := sig) 2
                  (mkPairTup 32 .bool ivIsSecond (.var (ivIdx0 + 2)) (.var (accIdx0 + 2)))))))
      let wbBodies : Tup Cont [sig] → Blocks Val Cont rs [sig] := fun Js =>
        denoteB Val Cont (.cons (ts := sig) wb .nil) vsAll (pushTup Js ls2)
      have hWfWb (Js₁ Js₂ : Tup Cont [sig]) :=
        denoteB_wf (.cons (ts := sig) wb .nil) hRelV5 (ctxRel_pushTup Js₁ Js₂ hRelL2)
      change wp Γ Q X (Expr.group wbBodies (fun Js =>
        denote Val Cont (.jump (ts :=
          sig) 0 (shiftTupAbove 0 5 initArgs)) vsAll (pushTup Js ls2))) m
      rw [wp_group_iff hG5 hD2 hWfWb (fun Js₁ Js₂ =>
        denote_wf (.jump (ts :=
          sig) 0 (shiftTupAbove 0 5 initArgs)) hRelV5 (ctxRel_pushTup Js₁ Js₂ hRelL2))]
      let JWide : Cont sig := (lfp Γ Q X wbBodies).fst
      have hPushW : pushTup (lfp Γ Q X wbBodies) ls2 = ⟨sig, JWide⟩ :: ls2 := by
        cases hEq : lfp Γ Q X wbBodies with
        | mk jw u' => cases u'; dsimp only [JWide]; rw [hEq]; rfl
      have hInit5 : denoteArgs vsAll (shiftTupAbove 0 5 initArgs) = some initA := hShiftInit vs5
      rw [hPushW, denote_jump_eq, lookupL_0, hInit5]; dsimp only; rw [wp_jump]
      have hWideInd : ∀ (remN : Nat) (iv : BitVec 32) (acc : Bool) (m' : Mem 64),
          iv.toNat ≤ bndA.val.toNat → bndA.val.toNat - iv.toNat = remN →
          JLoop (mkPairVal 32 .bool ivIsSecond iv acc) m' →
          JWide (mkPairVal 32 .bool ivIsSecond iv acc) m' := by
        intro remN
        refine Nat.strongRecOn (motive := fun remN =>
          ∀ (iv : BitVec 32) (acc : Bool) (m' : Mem 64),
            iv.toNat ≤ bndA.val.toNat → bndA.val.toNat - iv.toNat = remN →
            JLoop (mkPairVal 32 .bool ivIsSecond iv acc) m' →
            JWide (mkPairVal 32 .bool ivIsSecond iv acc) m') remN fun remN ih => by
          intro iv acc m' hLeN hRemEq hJL
          have hClW := (closed_iff Γ Q X (wbBodies (lfp Γ Q X wbBodies)) (lfp Γ Q X wbBodies)).mp
            (lfp_closed hG5 hD2 hWfWb) .here (mkPairVal 32 .bool ivIsSecond iv acc) m'
          apply hClW
          dsimp only [wbBodies]; rw [denoteB_cons_eq, hPushW]
          change wp Γ Q X (denote Val Cont wb (pushTup (mkPairVal 32 .bool ivIsSecond iv acc) vsAll)
            (⟨sig, JWide⟩ :: ls2)) m'
          dsimp only [wb]
          let vsW := pushTup (mkPairVal 32 .bool ivIsSecond iv acc) vsAll
          rw [wp_let_op2]
          have hdIvW : denoteArg vsW (.var ivIdx0) = some (.var (t := i32) iv) :=
            denoteArg_pairIvIdx (tAcc := .bool) (ivIsSecond := ivIsSecond) [] vsAll iv acc
          have hdLimW : denoteArg vsW (.var 3) = some (.var (t := i32) lim) := by
            cases ivIsSecond with
            | false =>
              have hP : vsW = ⟨.bool, acc⟩ :: ⟨i32, iv⟩ :: ⟨i64, basePtr⟩ :: ⟨i32,
                lim⟩ :: (vs3 ++ vs) := rfl
              rw [hP]; dsimp only [denoteArg, lookupV, listGet?]; rw [castTy_self]
            | true =>
              have hP : vsW = ⟨i32, iv⟩ :: ⟨.bool, acc⟩ :: ⟨i64, basePtr⟩ :: ⟨i32,
                lim⟩ :: (vs3 ++ vs) := rfl
              rw [hP]; dsimp only [denoteArg, lookupV, listGet?]; rw [castTy_self]
          rw [hdIvW, hdLimW]
          refine liftOp_cmp_args_wp hw32 (o := .ule)
            (a := (.var iv : Arg Val i32)) (b := (.var lim : Arg Val i32)) ?_
          rw [pushTup_singleton (t := Ty.bool), denote_jnz_eq, denoteArg_var0]; dsimp only [wp]
          let cCan4 : Bool := CmpOp.ule.evalBits
            (Arg.var (t := i32) iv).val (Arg.var (t := i32) lim).val
          have hcCan4 : cCan4 = decide (iv.toNat + 4 ≤ bndA.val.toNat) :=
            ule_sub_iff_nat huW huBnd hLeN
          constructor
          · intro hCan4
            have hSum : iv.toNat + 4 ≤ bndA.val.toNat := by
              have h1 : decide (iv.toNat + 4 ≤ bndA.val.toNat) = true := by
                rw [← hcCan4]; exact hCan4
              simpa using h1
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
              rw [hBase] at hdb'; cases hdb'
              rw [hOff] at hdo'; cases hdo'
              rw [hTgt] at hdt'; cases hdt'
              rw [scanElemAddr_step32 bA.val sp.baseDisp oVal (by omega)] at hld'
              have hAdd1 : iv + BitVec.ofNat 32 k + 1#32 = iv + BitVec.ofNat 32 (k + 1) := by
                rw [BitVec.add_assoc, ← BitVec.ofNat_add]
              rw [hAdd1] at hJN
              exact ⟨v, hld', hJN⟩
            have hJL0 : JLoop (mkPairVal 32 .bool ivIsSecond (iv + BitVec.ofNat 32 0) acc) m' := by
              simpa [BitVec.add_zero] using hJL
            obtain ⟨v0, hld0, hJL1⟩ := hStepK 0 acc (by omega) hJL0
            obtain ⟨v1, hld1, hJL2⟩ := hStepK 1 _ (by omega) hJL1
            obtain ⟨v2, hld2, hJL3⟩ := hStepK 2 _ (by omega) hJL2
            obtain ⟨v3, hld3, hJL4⟩ := hStepK 3 _ (by omega) hJL3
            let ptr0 : BitVec 64 := scanElemAddr bA.val sp.baseDisp oVal (iv.setWidth 64)
            have hld0' : loadVal m' i32 ptr0 = some v0 := by simpa [ptr0,
              BitVec.add_zero] using hld0
            have hIv4Nat : (iv + 4#32).toNat = iv.toNat + 4 := by
              rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt huW,
                Nat.mod_eq_of_lt (by omega)]
            have hWithIdx : ∀ (d1 : Nat) (vsIdx : List ((t : Ty) × Val t)),
                vsIdx.length = d1 →
                listGet? vsIdx 0 = some ⟨i64, iv.setWidth 64 + oVal⟩ →
                wp Γ Q X (denote Val Cont (withIdx d1) (vsIdx ++ vsW) (⟨sig,
                  JWide⟩ :: ls2)) m' := by
              intro d1 vsIdx hLenI hHeadI
              dsimp only [withIdx]
              rw [wp_let_op2]
              have hdI0 : denoteArg (vsIdx ++ vsW) (.var 0) =
                  some (.var (t := i64) (iv.setWidth 64 + oVal)) := by
                simpa using denoteArg_var_append (vsPre := []) (vsMid := vsIdx) (vsRest :=
                  vsW) hHeadI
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
                have := denoteArg_var_append
                  (vsPre := ⟨i64, (iv.setWidth 64 + oVal) <<< 2⟩ :: vsIdx)
                  (vsMid := vsW) (vsRest := []) hB
                rw [hLen] at this; simpa [Nat.add_assoc, List.append_assoc] using this
              rw [hdBP, denoteArg_var0]
              change (OpCode.add i64).wp (basePtr, (iv.setWidth 64 + oVal) <<< 2, ()) _
              dsimp only [OpCode.wp, Ty.hasFloat, lift2]; simp only [Bool.false_eq_true, ↓reduceIte]
              rw [pushTup_singleton (t := i64)]
              have hPtrEq : basePtr + ((iv.setWidth 64 + oVal) <<< 2) = ptr0 := rfl
              rw [hPtrEq]
              let vsC := ⟨i64, ptr0⟩ :: ⟨i64, (iv.setWidth 64 + oVal) <<< 2⟩ :: vsIdx
              refine mkScan4Core_wp (vs5 := vs5) (vsCore := vsC) rfl (by simp [vsC, hLenI]) rfl
                hBnd hTgt hld0' hld1 hld2 hld3 ?_ ?_ ?_
              · intro hLtC hAnyHit
                have hAcc4T : ((((acc || decide (v0 = tgtA.val)) || decide (v1 = tgtA.val)) ||
                    decide (v2 = tgtA.val)) || decide (v3 = tgtA.val)) = true := by
                  cases acc with
                  | false => simpa [Bool.false_or] using hAnyHit
                  | true => simp
                rw [hAcc4T] at hJL4
                have hAtB := scan4_true_skip hLtC hBnd hm hLoopStep
                  (bndA.val.toNat - (iv + 4#32).toNat) (iv + 4#32) m' (by omega) rfl hJL4
                have hNotB : ¬ cmpBoundOk2 32 sp.isLt bndA.val bndA.val := by
                  rw [hLtC]; dsimp only [cmpBoundOk2]; simp
                exact hExitOk bndA.val true m' hNotB hAtB
              · intro _ hAnyHit
                have hAcc4T : ((((acc || decide (v0 = tgtA.val)) || decide (v1 = tgtA.val)) ||
                    decide (v2 = tgtA.val)) || decide (v3 = tgtA.val)) = true := by
                  cases acc with
                  | false => simpa [Bool.false_or] using hAnyHit
                  | true => simp
                rw [hAcc4T] at hJL4
                exact ih (bndA.val.toNat - (iv + 4#32).toNat) (by omega) (iv + 4#32) true m'
                  (by omega) rfl hJL4
              · intro h0 h1 h2 h3
                rw [h0, h1, h2, h3] at hJL4; simp only [Bool.or_false] at hJL4
                exact ih (bndA.val.toNat - (iv + 4#32).toNat) (by omega) (iv + 4#32) acc m'
                  (by omega) rfl hJL4
            dsimp only [wideBody]
            rw [wp_let_op1]
            have hdIv1 : denoteArg (⟨.bool, cCan4⟩ :: vsW) (.var (ivIdx0 + 1)) =
                some (.var (t := i32) iv) := by
              have hBase := denoteArg_pairIvIdx (tAcc := .bool) (ivIsSecond := ivIsSecond)
                [⟨.bool, cCan4⟩] vsAll iv acc
              cases ivIsSecond <;> simpa [pairIvIdx, ivIdx0] using hBase
            rw [hdIv1]; dsimp only [OpCode.wp]; refine ⟨by decide, ?_⟩
            rw [pushTup_singleton (t := i64)]
            change wp Γ Q X (denote Val Cont _ (⟨i64, iv.setWidth 64⟩ :: ⟨.bool, cCan4⟩ :: vsW)
              (⟨sig, JWide⟩ :: ls2)) m'
            cases hOffEq : sp.off? with
            | none =>
              rw [hOffEq] at hOff; dsimp only [offVal2] at hOff; cases hOff
              have hZ : iv.setWidth 64 = iv.setWidth 64 + 0#64 := (BitVec.add_zero _).symm
              let vsI : List ((t : Ty) × Val t) := [⟨i64, iv.setWidth 64⟩, ⟨.bool, cCan4⟩]
              exact hWithIdx 2 vsI rfl (by simp [vsI, listGet?, ← hZ])
            | some off =>
              rw [hOffEq] at hOff; dsimp only [offVal2] at hOff
              cases hdOff : denoteArg vs off with
              | none => rw [hdOff] at hOff; cases hOff
              | some offA =>
                rw [hdOff] at hOff; cases hOff
                rw [wp_let_op2, denoteArg_var0]
                have hdOff9 : denoteArg (⟨i64, iv.setWidth 64⟩ :: ⟨.bool, cCan4⟩ :: vsW)
                    (tArgShift 9 off) = some offA := by
                  have hP : ⟨i64, iv.setWidth 64⟩ :: ⟨.bool, cCan4⟩ :: vsW =
                      (⟨i64, iv.setWidth 64⟩ :: ⟨.bool, cCan4⟩ ::
                        pushTup (mkPairVal 32 .bool ivIsSecond iv acc) vs5) ++ vs := by
                    cases ivIsSecond <;> rfl
                  have hL : (⟨i64, iv.setWidth 64⟩ :: ⟨.bool, cCan4⟩ ::
                      pushTup (mkPairVal 32 .bool ivIsSecond iv acc) vs5).length = 9 := by
                    cases ivIsSecond <;> rfl
                  rw [hP, ← hL]; exact hShiftPre _ off hdOff
                rw [hdOff9]
                change (OpCode.add i64).wp (iv.setWidth 64, offA.val, ()) _
                dsimp only [OpCode.wp, lift2]; rw [pushTup_singleton (t := i64)]
                let vsI : List ((t : Ty) × Val t) :=
                  [⟨i64, iv.setWidth 64 + offA.val⟩, ⟨i64, iv.setWidth 64⟩, ⟨.bool, cCan4⟩]
                exact hWithIdx 3 vsI rfl rfl
          · intro _
            have hIv1 : denoteArg (⟨.bool, cCan4⟩ :: vsW) (.var (ivIdx0 + 1)) =
                some (.var (t := i32) iv) := by
              have hBase := denoteArg_pairIvIdx (tAcc := .bool) (ivIsSecond := ivIsSecond)
                [⟨.bool, cCan4⟩] vsAll iv acc
              cases ivIsSecond <;> simpa [pairIvIdx, ivIdx0] using hBase
            have hBnd8 : denoteArg (⟨.bool, cCan4⟩ :: vsW) (tArgShift 8 sp.bound) = some bndA := by
              have hP : ⟨.bool, cCan4⟩ :: vsW =
                  (⟨.bool, cCan4⟩ :: pushTup (mkPairVal 32 .bool ivIsSecond iv acc) vs5) ++ vs := by
                cases ivIsSecond <;> rfl
              have hL : (⟨.bool,
                cCan4⟩ :: pushTup (mkPairVal 32 .bool ivIsSecond iv acc) vs5).length = 8 := by
                cases ivIsSecond <;> rfl
              rw [hP, ← hL]; exact hShiftPre _ sp.bound hBnd
            rw [wp_let_op2, hIv1, hBnd8]
            refine liftOp_cmp_args_wp hw32 (o := cmpOp) (a := (.var iv : Arg Val i32)) (b :=
              bndA) ?_
            rw [pushTup_singleton (t := Ty.bool), denote_jnz_eq, denoteArg_var0]; dsimp only [wp]
            have hJump2 : ∀ (b : Bool) (J0 : Cont sig) (j : Nat)
                (hLook : lookupL (⟨sig, JWide⟩ :: ls2) sig j = some J0),
                J0 (mkPairVal 32 .bool ivIsSecond iv acc) m' →
                wp Γ Q X (denote Val Cont (.jump (ts := sig) j
                    (mkPairTup 32 .bool ivIsSecond (.var (ivIdx0 + 2)) (.var (accIdx0 + 2))))
                  (⟨.bool, b⟩ :: ⟨.bool, cCan4⟩ :: vsW) (⟨sig, JWide⟩ :: ls2)) m' := by
              intro b J0 j hLook hJ0
              rw [denote_jump_eq, hLook]
              have hdI : denoteArg (⟨.bool, b⟩ :: ⟨.bool, cCan4⟩ :: vsW) (.var (ivIdx0 + 2)) =
                  some (.var (t := i32) iv) := by
                have hBase := denoteArg_pairIvIdx (tAcc := .bool) (ivIsSecond := ivIsSecond)
                  [⟨.bool, b⟩, ⟨.bool, cCan4⟩] vsAll iv acc
                cases ivIsSecond <;> simpa [pairIvIdx, ivIdx0] using hBase
              have hdA : denoteArg (⟨.bool, b⟩ :: ⟨.bool, cCan4⟩ :: vsW) (.var (accIdx0 + 2)) =
                  some (.var (t := .bool) acc) := by
                have hBase := denoteArg_pairAccIdx (tAcc := .bool) (ivIsSecond := ivIsSecond)
                  [⟨.bool, b⟩, ⟨.bool, cCan4⟩] vsAll iv acc
                cases ivIsSecond <;> simpa [pairAccIdx, accIdx0] using hBase
              obtain ⟨vArgs, hda, hvEq⟩ := denoteArgs_mkPairTup 32 .bool ivIsSecond hdI hdA
              rw [hda]; dsimp only; rw [wp_jump, hvEq]; exact hJ0
            constructor
            · intro ht
              change cmpOp.evalBits iv bndA.val = true at ht
              have hc : cmpBoundOk2 32 sp.isLt iv bndA.val := by
                dsimp only [cmpOp] at ht
                cases hLt : sp.isLt <;>
                  simp [cmpBoundOk2, hLt, CmpOp.evalBits, BitVec.ult, BitVec.ule, BitVec.lt_def,
                    BitVec.le_def]
                    at ht ⊢ <;> omega
              exact hJump2 _ JDoWhile 1 (lookupL_1 _ _ _) (hDwOk iv acc m' hc hJL)
            · intro hf
              change cmpOp.evalBits iv bndA.val = false at hf
              have hnc : ¬ cmpBoundOk2 32 sp.isLt iv bndA.val := by
                dsimp only [cmpOp] at hf
                cases hLt : sp.isLt <;>
                  simp [cmpBoundOk2, hLt, CmpOp.evalBits, BitVec.ult, BitVec.ule, BitVec.lt_def,
                    BitVec.le_def]
                    at hf ⊢ <;> omega
              exact hJump2 _ JExit 2 (by
                dsimp only [ls2, lookupL, listGet?]; exact castListTy_self _ _)
                (hExitOk iv acc m' hnc hJL)
      have hEtaI := mkPairVal_eta 32 .bool ivIsSecond (vals initA)
      rw [← hEtaI] at hJInit ⊢; rw [← hInitIvEq]
      exact hWideInd (bndA.val.toNat - initIvA.val.toNat) initIvA.val
        (getPairAccVal 32 .bool ivIsSecond (vals initA)) m
        (BitVec.le_def.mp hInitLe) rfl (by rw [hInitIvEq]; exact hJInit)
    · intro _
      have hInit3 : denoteArgs
          (⟨.bool, cGe4⟩ :: ⟨i32, bndA.val - initIvA.val⟩ :: ⟨.bool, cInit⟩ :: vs)
          (shiftTupAbove 0 3 initArgs) = some initA := hShiftInit vs3
      have hL0 : lookupL (⟨pairSig (if true = true then 32 else 64) .bool ivIsSecond, JDoWhile⟩ ::
          ⟨pairSig (if true = true then 32 else 64) .bool ivIsSecond, JExit⟩ :: ls) sig 0 =
          some JDoWhile := lookupL_0 _ _
      rw [denote_jump_eq, hL0, hInit3]; dsimp only; rw [wp_jump]
      have hEtaI := mkPairVal_eta 32 .bool ivIsSecond (vals initA)
      rw [← hEtaI] at hJInit ⊢
      exact hDwOk _ _ m (by rw [← hInitIvEq]; exact hInitOk) hJInit
  · intro hInitFalse
    change cmpOp.evalBits initIvA.val bndA.val = false at hInitFalse
    have hInitNot : ¬ cmpBoundOk2 32 sp.isLt initIvA.val bndA.val := by
      dsimp only [cmpOp] at hInitFalse
      cases hLt : sp.isLt <;>
        simp [cmpBoundOk2, hLt, CmpOp.evalBits, BitVec.ult, BitVec.ule, BitVec.lt_def,
          BitVec.le_def]
          at hInitFalse ⊢ <;> omega
    have hInit1 : denoteArgs (⟨.bool, cInit⟩ :: vs) (shiftTupAbove 0 1 initArgs) = some initA :=
      hShiftInit [⟨.bool, cInit⟩]
    have hL1 : lookupL (⟨pairSig (if true = true then 32 else 64) .bool ivIsSecond, JDoWhile⟩ ::
        ⟨pairSig (if true = true then 32 else 64) .bool ivIsSecond, JExit⟩ :: ls) sig 1 =
        some JExit := lookupL_1 _ _ _
    rw [denote_jump_eq, hL1, hInit1]; dsimp only; rw [wp_jump]
    have hEtaI := mkPairVal_eta 32 .bool ivIsSecond (vals initA)
    rw [← hEtaI] at hJInit ⊢
    exact hExitOk _ _ m (by rw [← hInitIvEq]; exact hInitNot) hJInit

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
  dsimp only [unrollScan4Single] at hu
  split at hu
  · cases hu
  · next hCond =>
    have hFls0 : zpJumps 0 (stripJnzFalse body) = 0 := by
      simp only [Bool.or_eq_true, decide_eq_true_eq] at hCond; omega
    have hGo : ∀ (ivIsSecond : Bool) (initArgs : Tup (Arg K) (pairSig 32 .bool ivIsSecond))
        (sp : Scan4Spec),
        ts0 = pairSig 32 .bool ivIsSecond →
        k = .jump (ts := pairSig 32 .bool ivIsSecond) 0 initArgs →
        matchScan4Body ivIsSecond #[] body = some sp →
        out = mkScan4Wrapper ivIsSecond initArgs sp body →
        wp Γ Q X (denote Val Cont out vs ls) m := by
      intro ivIsSecond initArgs sp hTs hK hm hOut
      subst hTs hK hOut
      rw [wfCheck_jump_eq, Bool.and_eq_true] at hKWf
      obtain ⟨initA,
        hInit⟩ := Option.isSome_iff_exists.mp (denoteArgs_isSome_of_checkArgs hCtxV hKWf.2)
      have hSpWf := matchScan4Body_wf body (sym2EnvWf_empty G) hBodyWf hm
      obtain ⟨bndA,
        hBnd⟩ := Option.isSome_iff_exists.mp (denoteArg_isSome_of_checkArg hCtxV hSpWf.1)
      obtain ⟨bA,
        hBase⟩ := Option.isSome_iff_exists.mp (denoteArg_isSome_of_checkArg hCtxV hSpWf.2.1)
      obtain ⟨oVal, hOff⟩ : ∃ oVal, offVal2 vs sp.off? = some oVal := by
        cases hO : sp.off? with
        | none => exact ⟨0#64, rfl⟩
        | some off =>
          have hOw := hSpWf.2.2.1 off hO
          obtain ⟨oA, hdo⟩ := Option.isSome_iff_exists.mp (denoteArg_isSome_of_checkArg hCtxV hOw)
          exact ⟨oA.val, by simp [offVal2, hdo]⟩
      obtain ⟨tgtA,
        hTgt⟩ := Option.isSome_iff_exists.mp (denoteArg_isSome_of_checkArg hCtxV hSpWf.2.2.2)
      exact mkScan4Wrapper_wp hInit hBnd hBase hOff hTgt hFls0 hm hwp
    split at hu
    · next initArgs =>
      cases hm : matchScan4Body true #[] body with
      | none => rw [hm] at hu; cases hu
      | some sp => rw [hm] at hu; cases hu; exact hGo true initArgs sp rfl rfl hm rfl
    · next initArgs =>
      cases hm : matchScan4Body false #[] body with
      | none => rw [hm] at hu; cases hu
      | some sp => rw [hm] at hu; cases hu; exact hGo false initArgs sp rfl rfl hm rfl
    · cases hu

end ZeroPeelUnroll2
end LeanQbe.T
