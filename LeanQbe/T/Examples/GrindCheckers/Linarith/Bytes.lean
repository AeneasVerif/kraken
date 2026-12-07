/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.GrindCheckers.Linarith.Wire
public import LeanQbe.T.Logic.MemLemmas
public import LeanQbe.T.Native.NatBytes
import LeanQbe.T.Examples.Native.Curve25519Limbs
import LeanQbe.T.Logic.Bytes

/-!
# `GrindCheckers.Linarith.Bytes`: Byte Buffers ↔ `array64` ↔ `SizedBytes` Bridge

Connects the three views of `LFK1` and `ORD1` buffers (`<= std3`, arch-free):
1. Native ABI byte buffers (`bytes p bs`, `List UInt8`)
2. C0 64-bit word arrays (`array64 p ws`, `List (BitVec 64)`)
3. Kernel `SizedBytes` `Nat` literals (`hypsHoldK ctx prob.n`, `orderHypsHoldK ctx prob.n`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.GrindCheckers.Linarith

open Std.ExtHashMap LeanQbe.T LeanQbe.T.Native
open LeanQbe.T.Examples.Native.Curve25519Limbs
open Lean.Grind Lean.Grind.Linarith

/-! ## 1. `bytes64` ↔ `streamOf` & `array64` ↔ `bytes` -/

private theorem limbsVal_eq_streamOf (ws : List (BitVec 64)) : limbsVal ws = streamOf ws := by
  induction ws with
  | nil => rfl
  | cons w t ih => show w.toNat + 2 ^ 64 * limbsVal t = _; rw [ih]; rfl

/-- Little-endian `Nat` value of `bytes64 ws` equals `streamOf ws`. -/
public theorem littleEndian_bytes64_eq (ws : List (BitVec 64)) :
    littleEndian (bytes64 ws) = streamOf ws := by
  rw [littleEndian_bytes64, limbsVal_eq_streamOf]

/-- Length of `bytes64 ws` is `8 * ws.length`. -/
public theorem bytes64_length_eq (ws : List (BitVec 64)) :
    (bytes64 ws).length = 8 * ws.length := by
  induction ws with
  | nil => rfl
  | cons w t ih =>
    change (Int.toBytes 8 w.toInt ++ bytes64 t).length = 8 * (t.length + 1)
    rw [List.length_append, show (Int.toBytes 8 w.toInt).length = 8 by simp [Int.toBytes], ih]
    omega

private theorem toBytes_ofInt64_eq (x : Int) :
    Int.toBytes 8 (BitVec.ofInt 64 x).toInt = Int.toBytes 8 x := by
  rw [← Int.toBytes_emod 8, ← Int.toBytes_emod 8 x]
  congr 1
  simp only [Int.take, BitVec.toInt_eq_msb_cond]
  have hpos : (0 : Int) < 2 ^ 64 := Int.pow_pos (by decide)
  have hx : ((BitVec.ofInt 64 x).toNat : Int) = x % (2 ^ 64 : Int) := by
    rw [BitVec.toNat_ofInt]
    exact Int.toNat_of_nonneg (Int.emod_nonneg _ (Int.ne_of_gt hpos))
  rw [hx]
  cases (BitVec.ofInt 64 x).msb
  · simp
  · simp only [↓reduceIte]
    rw [show (2 : Int) ^ 64 = ((2 ^ 64 : Nat) : Int) from rfl, Int.sub_emod_right, Int.emod_emod]

/-- Every byte string of length `8 * k` is `bytes64 ws` for some `k`-word list `ws`. -/
public theorem exists_words :
    ∀ (k : Nat) (bs : List UInt8),
      bs.length = 8 * k → ∃ ws : List (BitVec 64), ws.length = k ∧ bytes64 ws = bs
  | 0, bs, hlen => by
    have hnil : bs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hnil; exact ⟨[], rfl, rfl⟩
  | k + 1, bs, hlen => by
    have h8 : 8 ≤ bs.length := by omega
    have hlen1 : (bs.take 8).length = 8 := List.length_take_of_le h8
    have hlen2 : (bs.drop 8).length = 8 * k := by rw [List.length_drop, hlen]; omega
    obtain ⟨ws, hws, hbw⟩ := exists_words k (bs.drop 8) hlen2
    refine ⟨BitVec.ofInt 64 (Int.ofBytes (bs.take 8)) :: ws, by simp [hws], ?_⟩
    change Int.toBytes 8 (BitVec.ofInt 64 (Int.ofBytes (bs.take 8))).toInt ++ bytes64 ws = bs
    rw [hbw, toBytes_ofInt64_eq]
    have htb := Int.toBytes_ofBytes_all (bs.take 8)
    rw [hlen1] at htb
    rw [htb]
    exact List.take_append_drop 8 bs

private theorem bytesOf_i64_eq_bytes64 (ws : List (BitVec 64)) :
    bytesOf (t := i64) ws = bytes64 ws := by
  induction ws with
  | nil => rfl
  | cons w t ih =>
    change Int.toBytes 8 ((toBits i64 w).setWidth 64).toInt ++ bytesOf (t := i64) t =
      Int.toBytes 8 w.toInt ++ bytes64 t
    rw [ih]; rfl

/-- An array of 64-bit words equals its byte buffer at any address (no alignment required). -/
public theorem array64_eq_bytes (p : BitVec 64) (ws : List (BitVec 64))
    (h : 8 * ws.length ≤ 2 ^ 64) : array64 p ws = bytes p (bytes64 ws) := by
  funext m
  apply propext
  constructor
  · intro hm
    rw [array64_eq_array] at hm
    exact ((array_eq_bytesOf (t := i64) p ws h hm).trans
      (congrArg (·.At p) (bytesOf_i64_eq_bytes64 ws))).symm
  · intro hm
    rw [← hm]
    exact array64_bytes p ws h

/-- Split a 64-bit word array at index `k ≤ ws.length`. -/
public theorem array64_split (p : BitVec 64) (ws : List (BitVec 64)) (k : Nat)
    (hk : k ≤ ws.length) (hfit : 8 * ws.length ≤ 2 ^ 64) :
    array64 p ws = (array64 p (ws.take k) ⋆
      array64 (p + BitVec.ofNat 64 (8 * k)) (ws.drop k)) := by
  have h1 : 8 * (ws.take k).length ≤ 2 ^ 64 := by rw [List.length_take]; omega
  have h2 : 8 * (ws.drop k).length ≤ 2 ^ 64 := by rw [List.length_drop]; omega
  rw [array64_eq_bytes p ws hfit, array64_eq_bytes p (ws.take k) h1,
    array64_eq_bytes _ (ws.drop k) h2]
  have hb : bytes64 ws = bytes64 (ws.take k) ++ bytes64 (ws.drop k) := by
    have hsplit : ws = ws.take k ++ ws.drop k := (List.take_append_drop k ws).symm
    conv => lhs; rw [hsplit]
    clear hsplit
    induction (ws.take k) with
    | nil => rfl
    | cons w rest ih =>
      change Int.toBytes 8 w.toInt ++ bytes64 (rest ++ ws.drop k) =
        (Int.toBytes 8 w.toInt ++ bytes64 rest) ++ bytes64 (ws.drop k)
      rw [ih, List.append_assoc]
  rw [hb, show bytes p (bytes64 (ws.take k) ++ bytes64 (ws.drop k)) =
      (bytes p (bytes64 (ws.take k)) ⋆
        bytes (p + BitVec.ofNat 64 (bytes64 (ws.take k)).length) (bytes64 (ws.drop k))) from
      eq_append_At p _ _ (by
        rw [bytes64_length_eq, bytes64_length_eq, List.length_take, List.length_drop]; omega)]
  rw [bytes64_length_eq, List.length_take_of_le hk]

/-! ## 2. `SizedBytes` Modulo-Sentinel Invariance for `hypsHoldK` and `orderHypsHoldK` -/

private theorem shiftRight_mod_pow_land (x k off w : Nat) (h : off + w ≤ k) :
    Nat.land (Nat.shiftRight (x % 2 ^ k) off) (2 ^ w - 1) =
      Nat.land (Nat.shiftRight x off) (2 ^ w - 1) := by
  change ((x % 2 ^ k) >>> off) &&& (2 ^ w - 1) = (x >>> off) &&& (2 ^ w - 1)
  rw [Nat.and_two_pow_sub_one_eq_mod, Nat.and_two_pow_sub_one_eq_mod,
    Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
  have h1 : x % 2 ^ k / 2 ^ off = x / 2 ^ off % 2 ^ (k - off) := by
    have hpow : 2 ^ k = 2 ^ off * 2 ^ (k - off) := by
      rw [← Nat.pow_add, Nat.add_sub_cancel' (by omega)]
    rw [hpow, Nat.mod_mul_right_div_self]
  rw [h1]
  have hdvd : 2 ^ w ∣ 2 ^ (k - off) := Nat.pow_dvd_pow 2 (by omega)
  exact Nat.mod_mod_of_dvd (x / 2 ^ off) hdvd

private theorem polyStreamK_mod_pow {α : Type} [IntModule α] (ctx : Context α) :
    ∀ (nt off k x : Nat), off + 128 * nt ≤ k →
      polyStreamK ctx nt (Nat.shiftRight (x % 2 ^ k) off) =
        polyStreamK ctx nt (Nat.shiftRight x off)
  | 0, _, _, _, _ => rfl
  | nt + 1, off, k, x, hle => by
    show coefK (Nat.land (Nat.shiftRight (Nat.shiftRight (x % 2 ^ k) off) 64) mask64) •
        ctx.get (Nat.land (Nat.shiftRight (x % 2 ^ k) off) mask64) +
      polyStreamK ctx nt (Nat.shiftRight (Nat.shiftRight (x % 2 ^ k) off) 128) = _
    have hv : Nat.land (Nat.shiftRight (x % 2 ^ k) off) mask64 =
        Nat.land (Nat.shiftRight x off) mask64 :=
      shiftRight_mod_pow_land x k off 64 (by omega)
    have hc : Nat.land (Nat.shiftRight (Nat.shiftRight (x % 2 ^ k) off) 64) mask64 =
        Nat.land (Nat.shiftRight (Nat.shiftRight x off) 64) mask64 := by
      rw [shiftRight_add_eq, shiftRight_add_eq]
      exact shiftRight_mod_pow_land x k (off + 64) 64 (by omega)
    have hrest : polyStreamK ctx nt (Nat.shiftRight (Nat.shiftRight (x % 2 ^ k) off) 128) =
        polyStreamK ctx nt (Nat.shiftRight (Nat.shiftRight x off) 128) := by
      rw [shiftRight_add_eq, shiftRight_add_eq]
      exact polyStreamK_mod_pow ctx nt (off + 128) k x (by omega)
    rw [hv, hc, hrest]
    rfl

private theorem hypsLoopK_mod_pow {α : Type} [IntModule α] [LE α] [LT α] (ctx : Context α) :
    ∀ (nHyps off k x : Nat) (ws : List (BitVec 64)) (hyps : List LinHyp) (endOff : Nat),
      x % 2 ^ k = streamOf ws →
      64 * ws.length ≤ k →
      decodeHyps ws nHyps off = some (hyps, endOff) →
      hypsLoopK ctx nHyps (Nat.shiftRight (x % 2 ^ k) (64 * off)) =
        hypsLoopK ctx nHyps (Nat.shiftRight x (64 * off))
  | 0, _, _, _, _, _, _, _, _, _ => rfl
  | n + 1, off, k, x, ws, hyps, endOff, hmod, hkl, hdec => by
    unfold decodeHyps at hdec; dsimp only at hdec
    split at hdec
    · rename_i hoff
      split at hdec
      · cases hdec
      · rename_i kind hdk
        split at hdec
        · rename_i hlen
          split at hdec
          · cases hdec
          · rename_i rest endOff' hrest
            have hhw : Nat.land (Nat.shiftRight (x % 2 ^ k) (64 * off)) mask64 =
                Nat.land (Nat.shiftRight x (64 * off)) mask64 :=
              shiftRight_mod_pow_land x k (64 * off) 64 (by omega)
            have hhwVal : Nat.land (Nat.shiftRight (x % 2 ^ k) (64 * off)) mask64 =
                (ws.getD off 0#64).toNat := by
              rw [hmod, streamOf_getD_eq ws off hoff, List.getD_eq_getElem?_getD,
                List.getElem?_eq_getElem hoff, Option.getD_some]
            have hnt : Nat.land (Nat.shiftRight (ws.getD off 0#64).toNat 8) mask24 =
                ((ws.getD off 0#64).toNat / 256) % 2 ^ 24 := by
              rw [land_mask24]
              change ((ws.getD off 0#64).toNat >>> 8) % 2 ^ 24 = _
              rw [Nat.shiftRight_eq_div_pow]
            let nt := ((ws.getD off 0#64).toNat / 256) % 2 ^ 24
            show (let hw1 := Nat.land (Nat.shiftRight (x % 2 ^ k) (64 * off)) mask64
                  let k1 := Nat.land (Nat.shiftRight hw1 8) mask24
                  hypPropK (Nat.land hw1 mask8)
                    (polyStreamK ctx k1
                      (Nat.shiftRight (Nat.shiftRight (x % 2 ^ k) (64 * off)) 64)) ∧
                  hypsLoopK ctx n (Nat.shiftRight (Nat.shiftRight (x % 2 ^ k) (64 * off))
                    (Nat.add 64 (Nat.mul 128 k1)))) =
                 (let hw2 := Nat.land (Nat.shiftRight x (64 * off)) mask64
                  let k2 := Nat.land (Nat.shiftRight hw2 8) mask24
                  hypPropK (Nat.land hw2 mask8)
                    (polyStreamK ctx k2 (Nat.shiftRight (Nat.shiftRight x (64 * off)) 64)) ∧
                  hypsLoopK ctx n (Nat.shiftRight (Nat.shiftRight x (64 * off))
                    (Nat.add 64 (Nat.mul 128 k2))))
            dsimp only
            rw [← hhw, hhwVal, hnt]
            have hp : polyStreamK ctx nt
                (Nat.shiftRight (Nat.shiftRight (x % 2 ^ k) (64 * off)) 64) =
                polyStreamK ctx nt (Nat.shiftRight (Nat.shiftRight x (64 * off)) 64) := by
              rw [shiftRight_add_eq, shiftRight_add_eq]
              exact polyStreamK_mod_pow ctx nt (64 * off + 64) k x (by omega)
            have htl : hypsLoopK ctx n (Nat.shiftRight (Nat.shiftRight (x % 2 ^ k) (64 * off))
                (Nat.add 64 (Nat.mul 128 nt))) =
                hypsLoopK ctx n (Nat.shiftRight (Nat.shiftRight x (64 * off))
                (Nat.add 64 (Nat.mul 128 nt))) := by
              rw [shiftRight_add_eq, shiftRight_add_eq,
                show 64 * off + Nat.add 64 (Nat.mul 128 nt) = 64 * (off + 1 + 2 * nt) by
                  change 64 * off + (64 + 128 * nt) = _; omega]
              exact hypsLoopK_mod_pow ctx n (off + 1 + 2 * nt) k x ws rest endOff' hmod hkl hrest
            rw [hp, htl]
        · cases hdec
    · cases hdec

/-- Bridge from kernel `hypsHoldK ctx prob.n` directly to `hypsHold ctx hyps` for `SizedBytes`. -/
public theorem hypsHoldK_sized_eq {α : Type} [IntModule α] [LE α] [LT α]
    (ctx : Context α) (prob : SizedBytes) (ws : List (BitVec 64))
    (hbytes : bytes64 ws = prob.toList)
    (hlen : 2 ≤ ws.length) {hyps : List LinHyp} {endOff : Nat}
    (hdec : decodeHyps ws ((ws.getD 1 0#64).toNat % 2 ^ 32) 2 = some (hyps, endOff)) :
    hypsHoldK ctx prob.n = hypsHold ctx hyps := by
  have hmod : prob.n % 2 ^ (8 * prob.len) = streamOf ws := by
    rw [← littleEndian_bytes64_eq, hbytes, SizedBytes.littleEndian_toList]; rfl
  have hkl : 64 * ws.length = 8 * prob.len := by
    have := congrArg List.length hbytes
    rw [bytes64_length_eq, SizedBytes.toList_length] at this
    omega
  have hw1 : Nat.land (Nat.shiftRight prob.n 64) mask32 =
      Nat.land (Nat.shiftRight (prob.n % 2 ^ (8 * prob.len)) 64) mask32 :=
    (shiftRight_mod_pow_land prob.n (8 * prob.len) 64 32 (by omega)).symm
  have hloop : hypsLoopK ctx (Nat.land (Nat.shiftRight (prob.n % 2 ^ (8 * prob.len)) 64) mask32)
        (Nat.shiftRight (prob.n % 2 ^ (8 * prob.len)) 128) =
      hypsLoopK ctx (Nat.land (Nat.shiftRight (prob.n % 2 ^ (8 * prob.len)) 64) mask32)
        (Nat.shiftRight prob.n 128) := by
    have hn : Nat.land (Nat.shiftRight (prob.n % 2 ^ (8 * prob.len)) 64) mask32 =
        (ws.getD 1 0#64).toNat % 2 ^ 32 := by
      rw [hmod]
      have h64 : Nat.land (Nat.shiftRight (streamOf ws) (64 * 1)) mask64 =
          (ws.getD 1 0#64).toNat := by
        rw [streamOf_getD_eq ws 1 (by omega), List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem (by omega), Option.getD_some]
      rw [land_mask32, show Nat.shiftRight (streamOf ws) 64 =
        Nat.shiftRight (streamOf ws) (64 * 1) from rfl]
      rw [land_mask64] at h64
      have hd : 2 ^ 32 ∣ 2 ^ 64 := ⟨2 ^ 32, by decide⟩
      rw [(Nat.mod_mod_of_dvd _ hd).symm, h64]
    rw [hn]
    exact hypsLoopK_mod_pow ctx _ 2 (8 * prob.len) prob.n ws hyps endOff hmod (by omega) hdec
  unfold hypsHoldK
  rw [hw1, ← hloop, hmod]
  exact hypsHoldK_streamOf_eq ctx ws hlen hdec

private theorem orderLoopK_mod_pow {α : Type} [LE α] [Ring α] (ctx : Context α) :
    ∀ (nEdges off k x : Nat), off + 128 * nEdges ≤ k →
      orderLoopK ctx nEdges (Nat.shiftRight (x % 2 ^ k) off) =
        orderLoopK ctx nEdges (Nat.shiftRight x off)
  | 0, _, _, _, _ => rfl
  | n + 1, off, k, x, hle => by
    show (let uv1 := Nat.land (Nat.shiftRight (x % 2 ^ k) off) mask64
          let u1 := Nat.land uv1 mask32
          let v1 := Nat.shiftRight uv1 32
          let k1 := coefK (Nat.land (Nat.shiftRight (Nat.shiftRight (x % 2 ^ k) off) 64) mask64)
          ctx.get u1 ≤ ctx.get v1 + @Int.cast α Ring.intCast k1 ∧
            orderLoopK ctx n (Nat.shiftRight (Nat.shiftRight (x % 2 ^ k) off) 128)) =
         (let uv2 := Nat.land (Nat.shiftRight x off) mask64
          let u2 := Nat.land uv2 mask32
          let v2 := Nat.shiftRight uv2 32
          let k2 := coefK (Nat.land (Nat.shiftRight (Nat.shiftRight x off) 64) mask64)
          ctx.get u2 ≤ ctx.get v2 + @Int.cast α Ring.intCast k2 ∧
            orderLoopK ctx n (Nat.shiftRight (Nat.shiftRight x off) 128))
    dsimp only
    have huv : Nat.land (Nat.shiftRight (x % 2 ^ k) off) mask64 =
        Nat.land (Nat.shiftRight x off) mask64 :=
      shiftRight_mod_pow_land x k off 64 (by omega)
    have hk : Nat.land (Nat.shiftRight (Nat.shiftRight (x % 2 ^ k) off) 64) mask64 =
        Nat.land (Nat.shiftRight (Nat.shiftRight x off) 64) mask64 := by
      rw [shiftRight_add_eq, shiftRight_add_eq]
      exact shiftRight_mod_pow_land x k (off + 64) 64 (by omega)
    have htl : orderLoopK ctx n (Nat.shiftRight (Nat.shiftRight (x % 2 ^ k) off) 128) =
        orderLoopK ctx n (Nat.shiftRight (Nat.shiftRight x off) 128) := by
      rw [shiftRight_add_eq, shiftRight_add_eq]
      exact orderLoopK_mod_pow ctx n (off + 128) k x (by omega)
    rw [huv, hk, htl]

/-- Bridge from kernel `orderHypsHoldK ctx prob.n` directly to `orderHypsHold` for `SizedBytes`. -/
public theorem orderHypsHoldK_sized_eq {α : Type} [LE α] [Ring α]
    (ctx : Context α) (prob : SizedBytes) (ws : List (BitVec 64))
    (hbytes : bytes64 ws = prob.toList)
    (hlen : 2 + 2 * (ws.getD 1 0#64).toNat ≤ ws.length) :
    orderHypsHoldK ctx prob.n =
      orderHypsHold ctx (decodeEdges ws 2 (ws.getD 1 0#64).toNat) := by
  have hmod : prob.n % 2 ^ (8 * prob.len) = streamOf ws := by
    rw [← littleEndian_bytes64_eq, hbytes, SizedBytes.littleEndian_toList]; rfl
  have hkl : 64 * ws.length = 8 * prob.len := by
    have := congrArg List.length hbytes
    rw [bytes64_length_eq, SizedBytes.toList_length] at this
    omega
  have hw1 : Nat.land (Nat.shiftRight prob.n 64) mask64 =
      Nat.land (Nat.shiftRight (prob.n % 2 ^ (8 * prob.len)) 64) mask64 :=
    (shiftRight_mod_pow_land prob.n (8 * prob.len) 64 64 (by omega)).symm
  have hn : Nat.land (Nat.shiftRight (prob.n % 2 ^ (8 * prob.len)) 64) mask64 =
      (ws.getD 1 0#64).toNat := by
    rw [hmod, show Nat.shiftRight (streamOf ws) 64 = Nat.shiftRight (streamOf ws) (64 * 1) from rfl,
      streamOf_getD_eq ws 1 (by omega), List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by omega), Option.getD_some]
  unfold orderHypsHoldK
  rw [hw1, ← orderLoopK_mod_pow ctx _ 128 (8 * prob.len) prob.n (by rw [hn]; omega), hmod]
  exact orderHypsHoldK_streamOf_eq ctx ws hlen

end LeanQbe.T.Examples.GrindCheckers.Linarith
