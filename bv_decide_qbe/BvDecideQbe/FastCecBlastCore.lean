/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import BvDecideQbe.FastParse
public import LeanQbe.T.Examples.Cec.BvAigBridge
public import LeanQbe.T.Examples.Quartz.Backend.FastEncode

/-!
# `O(W)` Strict-Spine `List UInt32` & `O(G log G)` Tree Kernel Primitives
  (`BvDecideQbe.FastCecBlastCore`)

Eliminates `Nat.brecOn` / `List.brecOn`, `HMod` / `HDiv` typeclass dictionaries, `O(W^2)`
`Array.ofFn` / `Array.push` / `Array.getD` list traversals, unforced `BlastNode` DAG thunks, and
`O(G^2)` linear GMP bignum shifts during Lean 4 kernel reduction of `fastBlastPackedCecSized` and
`fastBlastPackedAigerSized`:
1. `unpackWordsTree`: `O(M log M)` `Nat.rec` + `Nat.land`/`Nat.shiftRight` accumulator unpacker
   (`0` `++`, `0` `HMod`/`HDiv`, `0` `Nat.brecOn`), proved equal to `unpackWordsLinear`.
2. `packWordsTree` & `mapRevGateWordsTail`: `O(G log G)` `Nat.rec` divide-and-conquer GMP word
   packer (`<= 128`-bit leaves), proved equal to `packWordsRev 1`.
3. `u32Force`, `listU32Force`, `blastNodeForce`, `revAigForce`: strict WHNF spine forcers stripping
   intermediate closures before `BinTree` insertion so DAG fanout never re-reduces thunks.
4. `fastMkAndChecked` & `O(W)` `List UInt32`-backed bit-vector operators proved equal (`=`) to
   `revMkAndChecked` and `Cec.BvAigOps` `Array UInt32` operators (`<= std3`, `0` `sorry`).
-/

set_option autoImplicit false

public section

namespace BvDecideQbe.FastCecBlastCore

open Std.Tactic.BVDecide
open LeanQbe.T.Native
open LeanQbe.T.Examples.Bitblast.Ref
open LeanQbe.T.Examples.Bitblast.Ref.BVProg (BinTree u32Bound isU32)
open LeanQbe.T.Examples.Cec
open LeanQbe.T.Examples.Cec.Ref
open LeanQbe.T.Examples.Cec.Seq
open LeanQbe.T.Examples.Quartz.Backend

/-! ## 1. `O(M log M)` Zero-Append `Nat.rec` Word Unpacker (`unpackWordsTree`) -/

@[expose] noncomputable def unpackWordsLeaf (m : Nat) : Nat → List Nat → List Nat :=
  Nat.rec
    (fun _ tail => tail)
    (fun _ ih stream tail =>
      Nat.land stream u32Mask :: ih (Nat.shiftRight stream 32) tail)
    m

@[expose] noncomputable def unpackWordsTreeAux (fuel : Nat) :
    Nat → Nat → List Nat → List Nat :=
  Nat.rec
    (fun m stream tail => unpackWordsLeaf m stream tail)
    (fun _ ih m stream tail =>
      Bool.rec
        (let mid := Nat.shiftRight m 1
         let bitOff := Nat.mul 32 mid
         let hi := Nat.shiftRight stream bitOff
         let lo := Nat.sub stream (Nat.shiftLeft hi bitOff)
         ih mid lo (ih (Nat.sub m mid) hi tail))
        (unpackWordsLeaf m stream tail)
        (Nat.ble m 4))
    fuel

@[expose] noncomputable def unpackWordsTree (wordCount packed : Nat) : List Nat :=
  unpackWordsTreeAux 20 wordCount packed []

private theorem u32Pow_eq_loc (k : Nat) : BVProg.u32Bound ^ k = 2 ^ (32 * k) := by
  change (2 ^ 32) ^ k = 2 ^ (32 * k)
  rw [← Nat.pow_mul]

private theorem nat_shr_eq_loc (x k : Nat) : Nat.shiftRight x k = x / 2 ^ k :=
  Nat.shiftRight_eq_div_pow x k

private theorem nat_shl_eq_loc (x k : Nat) : Nat.shiftLeft x k = x * 2 ^ k :=
  Nat.shiftLeft_eq x k

private theorem land_u32Mask_eq_loc (x : Nat) : Nat.land x u32Mask = x % BVProg.u32Bound := by
  change Nat.land x (2 ^ 32 - 1) = x % 2 ^ 32
  exact Nat.and_two_pow_sub_one_eq_mod x 32

private theorem shr32_eq_loc (x : Nat) : Nat.shiftRight x 32 = x / BVProg.u32Bound :=
  Nat.shiftRight_eq_div_pow x 32

private theorem unpackWordsLeaf_eq (m : Nat) :
    ∀ (stream : Nat) (tail : List Nat),
      unpackWordsLeaf m stream tail = unpackWordsLinear m stream ++ tail := by
  induction m with
  | zero => intro _ _; rfl
  | succ k ih =>
    intro stream tail
    change Nat.land stream u32Mask :: unpackWordsLeaf k (Nat.shiftRight stream 32) tail =
      (stream % BVProg.u32Bound) :: (unpackWordsLinear k (stream / BVProg.u32Bound) ++ tail)
    rw [land_u32Mask_eq_loc, shr32_eq_loc, ih]

private theorem unpackWordsLinear_add_pow_loc (m p q : Nat) :
    unpackWordsLinear m (p + BVProg.u32Bound ^ m * q) = unpackWordsLinear m p := by
  induction m generalizing p with
  | zero => rfl
  | succ k ih =>
    have hpow : BVProg.u32Bound ^ (k + 1) * q =
        BVProg.u32Bound * (BVProg.u32Bound ^ k * q) := by
      rw [Nat.pow_succ', Nat.mul_assoc]
    simp only [unpackWordsLinear, hpow]
    have hmod : (p + BVProg.u32Bound * (BVProg.u32Bound ^ k * q)) % BVProg.u32Bound =
        p % BVProg.u32Bound := Nat.add_mul_mod_self_left _ _ _
    have hdiv : (p + BVProg.u32Bound * (BVProg.u32Bound ^ k * q)) / BVProg.u32Bound =
        p / BVProg.u32Bound + BVProg.u32Bound ^ k * q :=
      Nat.add_mul_div_left _ _ (by decide)
    rw [hmod, hdiv, ih]

private theorem unpackWordsLinear_mod_pow_loc (m p : Nat) :
    unpackWordsLinear m (p % (BVProg.u32Bound ^ m)) = unpackWordsLinear m p := by
  have hdm := (Nat.div_add_mod p (BVProg.u32Bound ^ m)).symm
  rw [Nat.add_comm] at hdm
  conv => rhs; rw [hdm]
  exact (unpackWordsLinear_add_pow_loc m
    (p % (BVProg.u32Bound ^ m)) (p / (BVProg.u32Bound ^ m))).symm

private theorem unpackWordsLinear_add_loc (a b p : Nat) :
    unpackWordsLinear (a + b) p =
      unpackWordsLinear a p ++ unpackWordsLinear b (p / BVProg.u32Bound ^ a) := by
  induction a generalizing p with
  | zero => simp [unpackWordsLinear]
  | succ k ih =>
    rw [Nat.succ_add]
    simp only [unpackWordsLinear, List.cons_append]
    rw [ih (p / BVProg.u32Bound), Nat.div_div_eq_div_mul, ← Nat.pow_succ']

private theorem unpackWordsTreeAux_succ (f m stream : Nat) (tail : List Nat) :
    unpackWordsTreeAux (f + 1) m stream tail =
      Bool.rec
        (let mid := Nat.shiftRight m 1
         let bitOff := Nat.mul 32 mid
         let hi := Nat.shiftRight stream bitOff
         let lo := Nat.sub stream (Nat.shiftLeft hi bitOff)
         unpackWordsTreeAux f mid lo (unpackWordsTreeAux f (Nat.sub m mid) hi tail))
        (unpackWordsLeaf m stream tail)
        (Nat.ble m 4) := rfl

private theorem unpackWordsTreeAux_eq (fuel : Nat) :
    ∀ (m stream : Nat) (tail : List Nat),
      unpackWordsTreeAux fuel m stream tail = unpackWordsLinear m stream ++ tail := by
  induction fuel with
  | zero => intro m stream tail; exact unpackWordsLeaf_eq m stream tail
  | succ f ih =>
    intro m stream tail
    rw [unpackWordsTreeAux_succ]
    cases Nat.ble m 4
    · dsimp only
      let mid := Nat.shiftRight m 1
      have hmid_le : mid ≤ m := by
        dsimp only [mid]; rw [nat_shr_eq_loc]; exact Nat.div_le_self m 2
      have hm_eq : m = mid + (m - mid) := (Nat.add_sub_of_le hmid_le).symm
      rw [ih mid, ih (Nat.sub m mid), ← List.append_assoc]
      have hhi : Nat.shiftRight stream (Nat.mul 32 mid) = stream / BVProg.u32Bound ^ mid := by
        change Nat.shiftRight stream (32 * mid) = _
        rw [nat_shr_eq_loc, u32Pow_eq_loc]
      have hlo : Nat.sub stream
          (Nat.shiftLeft (Nat.shiftRight stream (Nat.mul 32 mid)) (Nat.mul 32 mid)) =
          stream % BVProg.u32Bound ^ mid := by
        change stream - Nat.shiftLeft (Nat.shiftRight stream (32 * mid)) (32 * mid) = _
        rw [show Nat.shiftRight stream (32 * mid) = stream / BVProg.u32Bound ^ mid from hhi,
          nat_shl_eq_loc, ← u32Pow_eq_loc]
        have hdm := Nat.div_add_mod stream (BVProg.u32Bound ^ mid)
        exact Nat.sub_eq_of_eq_add (by rw [Nat.mul_comm, Nat.add_comm]; exact hdm.symm)
      rw [hlo, hhi, unpackWordsLinear_mod_pow_loc]
      conv => rhs; rw [hm_eq, unpackWordsLinear_add_loc]
      rfl
    · exact unpackWordsLeaf_eq m stream tail

theorem unpackWordsTree_eq (wordCount packed : Nat) :
    unpackWordsTree wordCount packed = unpackWordsLinear wordCount packed := by
  unfold unpackWordsTree
  rw [unpackWordsTreeAux_eq, List.append_nil]

/-! ## 2. `O(G log G)` Divide-and-Conquer GMP Word Packer (`packWordsTree`) -/

@[expose] noncomputable def packZeroLeaf (n : Nat) : Nat → List Nat → Nat × List Nat :=
  Nat.rec
    (fun acc ws => (acc, ws))
    (fun _ ih acc ws =>
      @List.casesOn Nat (fun _ => Nat × List Nat) ws
        (acc, [])
        (fun w rest => ih (Nat.add (Nat.shiftLeft acc 32) w) rest))
    n

@[expose] noncomputable def packZeroChunk (fuel : Nat) : Nat → List Nat → Nat × List Nat :=
  Nat.rec
    (fun n ws => packZeroLeaf n 0 ws)
    (fun _ ih n ws =>
      Bool.rec
        (let mid := Nat.shiftRight n 1
         let rem := Nat.sub n mid
         let r1 := ih mid ws
         let r2 := ih rem r1.2
         (Nat.add (Nat.shiftLeft r1.1 (Nat.mul 32 rem)) r2.1, r2.2))
        (packZeroLeaf n 0 ws)
        (Nat.ble n 4))
    fuel

@[expose] noncomputable def packWordsTree (totalWords : Nat) (revAll : List Nat) : Nat :=
  Nat.add (Nat.shiftLeft 1 (Nat.mul 32 totalWords)) (packZeroChunk 20 totalWords revAll).1

private theorem packWordsRev_append_loc (acc : Nat) :
    ∀ (xs ys : List Nat),
      packWordsRev acc (xs ++ ys) = packWordsRev (packWordsRev acc xs) ys
  | [], _ => rfl
  | _ :: xs, ys => packWordsRev_append_loc _ xs ys

private theorem shl_eq_mul_pow_loc (a k : Nat) : a <<< k = a * 2 ^ k :=
  Nat.shiftLeft_eq a k

private theorem packWordsRev_acc_loc :
    ∀ (xs : List Nat) (acc : Nat),
      packWordsRev acc xs = (acc <<< (32 * xs.length)) + packWordsRev 0 xs
  | [], acc => by simp [packWordsRev, shl_eq_mul_pow_loc]
  | w :: rest, acc => by
    have h0 : packWordsRev 0 (w :: rest) = packWordsRev w rest := by
      simp [packWordsRev, shl_eq_mul_pow_loc]
    rw [h0]
    dsimp only [packWordsRev, List.length_cons]
    rw [packWordsRev_acc_loc rest ((acc <<< 32) + w), packWordsRev_acc_loc rest w]
    simp only [shl_eq_mul_pow_loc]
    have hpow : 2 ^ (32 * (rest.length + 1)) = 2 ^ 32 * 2 ^ (32 * rest.length) := by
      rw [Nat.mul_add, Nat.mul_one, Nat.add_comm (32 * rest.length) 32, Nat.pow_add]
    rw [hpow, Nat.add_mul, Nat.mul_assoc, Nat.add_assoc]

private theorem packZeroLeaf_eq (n : Nat) :
    ∀ (acc : Nat) (ws : List Nat),
      n ≤ ws.length →
      packZeroLeaf n acc ws = (packWordsRev acc (ws.take n), ws.drop n) := by
  induction n with
  | zero => intro _ _ _; rfl
  | succ k ih =>
    intro acc ws hle
    cases ws with
    | nil => simp at hle
    | cons w rest =>
      have hle' : k ≤ rest.length := Nat.le_of_succ_le_succ hle
      change packZeroLeaf k ((acc <<< 32) + w) rest =
        (packWordsRev ((acc <<< 32) + w) (rest.take k), rest.drop k)
      exact ih ((acc <<< 32) + w) rest hle'

private theorem packZeroChunk_succ (f n : Nat) (ws : List Nat) :
    packZeroChunk (f + 1) n ws =
      Bool.rec
        (let mid := Nat.shiftRight n 1
         let rem := Nat.sub n mid
         let r1 := packZeroChunk f mid ws
         let r2 := packZeroChunk f rem r1.2
         (Nat.add (Nat.shiftLeft r1.1 (Nat.mul 32 rem)) r2.1, r2.2))
        (packZeroLeaf n 0 ws)
        (Nat.ble n 4) := rfl

private theorem packZeroChunk_eq (fuel : Nat) :
    ∀ (n : Nat) (ws : List Nat),
      n ≤ ws.length →
      packZeroChunk fuel n ws = (packWordsRev 0 (ws.take n), ws.drop n) := by
  induction fuel with
  | zero => intro n ws hle; exact packZeroLeaf_eq n 0 ws hle
  | succ f ih =>
    intro n ws hle
    rw [packZeroChunk_succ]
    cases Nat.ble n 4
    · dsimp only
      let mid := Nat.shiftRight n 1
      let rem := Nat.sub n mid
      have hmid_le : mid ≤ n := by
        dsimp only [mid]; rw [nat_shr_eq_loc]; exact Nat.div_le_self n 2
      have hsum : mid + rem = n := Nat.add_sub_of_le hmid_le
      have hmid_ws : mid ≤ ws.length := Nat.le_trans hmid_le hle
      have hrem_ws : rem ≤ (ws.drop mid).length := by
        rw [List.length_drop]; omega
      rw [ih mid ws hmid_ws, ih rem (ws.drop mid) hrem_ws]
      dsimp only
      rw [List.drop_drop, hsum]
      refine Prod.ext ?_ rfl
      have htake : ws.take n = ws.take mid ++ (ws.drop mid).take rem := by
        rw [← hsum, List.take_add]
      have hlen_rem : ((ws.drop mid).take rem).length = rem := by
        rw [List.length_take]; exact Nat.min_eq_left hrem_ws
      rw [htake, packWordsRev_append_loc,
        packWordsRev_acc_loc ((ws.drop mid).take rem) (packWordsRev 0 (ws.take mid)), hlen_rem]
      rfl
    · exact packZeroLeaf_eq n 0 ws hle

theorem packWordsTree_eq (totalWords : Nat) (revAll : List Nat)
    (hlen : revAll.length = totalWords) :
    packWordsTree totalWords revAll = packWordsRev 1 revAll := by
  subst hlen
  unfold packWordsTree
  rw [packZeroChunk_eq 20 revAll.length revAll (Nat.le_refl _), List.take_length]
  change (1 <<< (32 * revAll.length)) + packWordsRev 0 revAll = packWordsRev 1 revAll
  exact (packWordsRev_acc_loc revAll 1).symm

@[expose] noncomputable def mapRevGateWordsTail (gs : List (UInt32 × UInt32))
    (tail : List Nat) : List Nat :=
  @List.rec (UInt32 × UInt32) (fun _ => List Nat)
    tail
    (fun p _ ih => p.2.toNat :: p.1.toNat :: ih)
    gs

@[expose] noncomputable def pushPairWordsRevFast (acc : List Nat)
    (ps : List (UInt32 × UInt32)) : List Nat :=
  (@List.rec (UInt32 × UInt32) (fun _ => List Nat → List Nat)
    (fun a => a)
    (fun p _ ih a => ih (p.2.toNat :: p.1.toNat :: a))
    ps) acc

theorem pushPairWordsRevFast_eq (ps : List (UInt32 × UInt32)) :
    ∀ (acc : List Nat), pushPairWordsRevFast acc ps = pushPairWordsRev acc ps := by
  induction ps with
  | nil => intro _; rfl
  | cons p rest ih =>
    intro acc
    rcases p with ⟨a, b⟩
    exact ih (b.toNat :: a.toNat :: acc)

private theorem pushPairWordsRev_append_ps (acc : List Nat) :
    ∀ (xs ys : List (UInt32 × UInt32)),
      pushPairWordsRev acc (xs ++ ys) = pushPairWordsRev (pushPairWordsRev acc xs) ys
  | [], _ => rfl
  | (_, _) :: xs, ys => pushPairWordsRev_append_ps _ xs ys

theorem mapRevGateWordsTail_eq (gs : List (UInt32 × UInt32)) (tail : List Nat) :
    mapRevGateWordsTail gs tail = pushPairWordsRev [] gs.reverse ++ tail := by
  induction gs with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨a, b⟩
    have hcons : mapRevGateWordsTail ((a, b) :: rest) tail =
        b.toNat :: a.toNat :: mapRevGateWordsTail rest tail := rfl
    rw [hcons, List.reverse_cons, pushPairWordsRev_append_ps, ih]
    rfl

/-! ## 3. Strict WHNF Spine Forcers (`u32Force`, `listU32Force`, `blastNodeForce`, `revAigForce`) -/

@[expose] noncomputable def u32Force {β : Type} (x : UInt32) (k : UInt32 → β) : β :=
  Bool.rec (k x) (k 0) (Nat.beq x.toNat 0)

theorem u32Force_eq {β : Type} (x : UInt32) (k : UInt32 → β) : u32Force x k = k x := by
  unfold u32Force
  cases h : Nat.beq x.toNat 0
  · rfl
  · have hx : x = 0 :=
      UInt32.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq (Nat.beq_eq.mp h))
    subst hx
    rfl

@[expose] noncomputable def listU32Force {β : Type} (xs : List UInt32)
    (k : List UInt32 → β) : β :=
  (@List.rec UInt32 (fun _ => (List UInt32 → β) → β)
    (fun k => k [])
    (fun x _ ih k => u32Force x fun x' => ih fun tl' => k (x' :: tl'))
    xs) k

theorem listU32Force_eq {β : Type} (xs : List UInt32) :
    ∀ (k : List UInt32 → β), listU32Force xs k = k xs := by
  induction xs with
  | nil => intro _; rfl
  | cons x tl ih =>
    intro k
    change u32Force x (fun x' => listU32Force tl (fun tl' => k (x' :: tl'))) = k (x :: tl)
    rw [u32Force_eq, ih]

@[expose] noncomputable def blastNodeForce {β : Type} (bn : BlastNode)
    (k : BlastNode → β) : β :=
  match bn with
  | .bv w arr =>
    listU32Force arr.toList fun ls => k (.bv w (Array.mk ls))
  | .bool l =>
    u32Force l fun l' => k (.bool l')
  | .boolEq w l lhs rhs =>
    u32Force l fun l' =>
      listU32Force lhs.toList fun l1 =>
        listU32Force rhs.toList fun r1 =>
          k (.boolEq w l' (Array.mk l1) (Array.mk r1))
  | .boolNeq w l lhs rhs =>
    u32Force l fun l' =>
      listU32Force lhs.toList fun l1 =>
        listU32Force rhs.toList fun r1 =>
          k (.boolNeq w l' (Array.mk l1) (Array.mk r1))

theorem blastNodeForce_eq {β : Type} (bn : BlastNode) (k : BlastNode → β) :
    blastNodeForce bn k = k bn := by
  cases bn with
  | bv w arr =>
    cases arr
    dsimp only [blastNodeForce]
    rw [listU32Force_eq]
  | bool l =>
    dsimp only [blastNodeForce]
    rw [u32Force_eq]
  | boolEq w l lhs rhs =>
    cases lhs; cases rhs
    dsimp only [blastNodeForce]
    rw [u32Force_eq, listU32Force_eq, listU32Force_eq]
  | boolNeq w l lhs rhs =>
    cases lhs; cases rhs
    dsimp only [blastNodeForce]
    rw [u32Force_eq, listU32Force_eq, listU32Force_eq]

@[expose] noncomputable def revAigForce {β : Type} (r : RevAig) (k : RevAig → β) : β :=
  @RevAig.rec (fun _ => β)
    (fun nPi nGates gatesRev =>
      match gatesRev with
      | [] => k ⟨nPi, nGates, []⟩
      | (l, r') :: tl =>
        u32Force l fun l1 => u32Force r' fun r1 => k ⟨nPi, nGates, (l1, r1) :: tl⟩)
    r

theorem revAigForce_eq {β : Type} (r : RevAig) (k : RevAig → β) :
    revAigForce r k = k r := by
  rcases r with ⟨nPi, nGates, _ | ⟨⟨l, r'⟩, tl⟩⟩
  · rfl
  · dsimp only [revAigForce]
    rw [u32Force_eq, u32Force_eq]

/-! ## 4. `Bool.rec` `fastMkAndChecked` & `O(W)` `List UInt32` Bit-Vector Operators -/

@[expose] noncomputable def fastMkAndChecked (r : RevAig) (a b : UInt32) :
    Option (RevAig × UInt32) :=
  @RevAig.rec (fun _ => Option (RevAig × UInt32))
    (fun nPi nGates gatesRev =>
      let nid := Nat.add (Nat.add nPi 1) nGates
      Bool.rec none
        (let an := a.toNat
         let bn := b.toNat
         let bx1 := (b ^^^ 1).toNat
         Bool.rec
           (Bool.rec
             (Bool.rec
               (Bool.rec
                 (Bool.rec
                   (let pair := Bool.rec (a, b) (b, a) (Nat.blt bn an)
                    let lit := UInt32.ofNat (Nat.mul 2 nid)
                    some (⟨nPi, Nat.add nGates 1, pair :: gatesRev⟩, lit))
                   (some (⟨nPi, nGates, gatesRev⟩, 0))
                   (Nat.beq an bx1))
                 (some (⟨nPi, nGates, gatesRev⟩, a))
                 (Nat.beq an bn))
               (some (⟨nPi, nGates, gatesRev⟩, a))
               (Nat.beq bn 1))
             (some (⟨nPi, nGates, gatesRev⟩, b))
             (Nat.beq an 1))
           (some (⟨nPi, nGates, gatesRev⟩, 0))
           (Bool.or (Nat.beq an 0) (Nat.beq bn 0)))
        (Nat.blt nid aigerMaxM))
    r

private theorem u32_beq_eq_nat_beq (x y : UInt32) : (x == y) = Nat.beq x.toNat y.toNat := rfl

theorem fastMkAndChecked_eq (r : RevAig) (a b : UInt32) :
    fastMkAndChecked r a b = revMkAndChecked r a b := by
  rcases r with ⟨nPi, nGates, gatesRev⟩
  unfold fastMkAndChecked revMkAndChecked
  dsimp only
  have hnid : Nat.add (Nat.add nPi 1) nGates = nPi + 1 + nGates := rfl
  have hor : Bool.or (Nat.beq a.toNat 0) (Nat.beq b.toNat 0) =
      (Nat.beq a.toNat 0 || Nat.beq b.toNat 0) := rfl
  rw [hnid, hor]
  cases Nat.blt (nPi + 1 + nGates) aigerMaxM
  · rfl
  · dsimp only
    rw [u32_beq_eq_nat_beq a 0, u32_beq_eq_nat_beq b 0,
      u32_beq_eq_nat_beq a 1, u32_beq_eq_nat_beq b 1,
      u32_beq_eq_nat_beq a b, u32_beq_eq_nat_beq a (b ^^^ 1),
      show (0 : UInt32).toNat = 0 from rfl, show (1 : UInt32).toNat = 1 from rfl]
    cases (Nat.beq a.toNat 0 || Nat.beq b.toNat 0)
    · simp only [Bool.false_eq_true, ↓reduceIte]
      cases Nat.beq a.toNat 1
      · simp only [Bool.false_eq_true, ↓reduceIte]
        cases Nat.beq b.toNat 1
        · simp only [Bool.false_eq_true, ↓reduceIte]
          cases Nat.beq a.toNat b.toNat
          · simp only [Bool.false_eq_true, ↓reduceIte]
            cases Nat.beq a.toNat (b ^^^ 1).toNat
            · simp only [Bool.false_eq_true, ↓reduceIte]
              by_cases hgt : a > b
              · have hblt : Nat.blt b.toNat a.toNat = true := Nat.blt_eq.mpr hgt
                simp [hgt, hblt]
              · have hblt : Nat.blt b.toNat a.toNat = false :=
                  Bool.eq_false_iff.mpr fun hc => hgt (Nat.blt_eq.mp hc)
                simp [hgt, hblt]
            · rfl
          · rfl
        · rfl
      · rfl
    · rfl

@[expose] noncomputable def listRevAcc {α : Type} (xs : List α) : List α → List α :=
  @List.rec α (fun _ => List α → List α)
    (fun acc => acc)
    (fun x _ ih acc => ih (x :: acc))
    xs

private theorem listRevAcc_eq {α : Type} (xs : List α) :
    ∀ (acc : List α), listRevAcc xs acc = xs.reverse ++ acc := by
  induction xs with
  | nil => intro _; rfl
  | cons x tl ih =>
    intro acc
    have hcons : listRevAcc (x :: tl) acc = listRevAcc tl (x :: acc) := rfl
    rw [hcons, List.reverse_cons, List.append_assoc, ih]
    rfl

@[expose] noncomputable def listAppend {α : Type} (xs ys : List α) : List α :=
  @List.rec α (fun _ => List α) ys (fun x _ ih => x :: ih) xs

private theorem listAppend_eq {α : Type} (xs ys : List α) : listAppend xs ys = xs ++ ys := by
  induction xs with
  | nil => rfl
  | cons x tl ih => change x :: listAppend tl ys = x :: (tl ++ ys); rw [ih]

@[expose] noncomputable def listHd0 (xs : List UInt32) : UInt32 :=
  @List.casesOn UInt32 (fun _ => UInt32) xs 0 (fun x _ => x)

@[expose] noncomputable def listTl {α : Type} (xs : List α) : List α :=
  @List.casesOn α (fun _ => List α) xs [] (fun _ tl => tl)

@[expose] noncomputable def listDrop {α : Type} (n : Nat) : List α → List α :=
  Nat.rec
    (fun xs => xs)
    (fun _ ih xs => ih (listTl xs))
    n

private theorem listDrop_eq {α : Type} (n : Nat) :
    ∀ (xs : List α), listDrop n xs = xs.drop n := by
  induction n with
  | zero => intro _; rfl
  | succ k ih =>
    intro xs
    cases xs with
    | nil =>
      change listDrop k [] = List.drop (k + 1) []
      rw [ih, List.drop_nil, List.drop_nil]
    | cons _ tl =>
      change listDrop k tl = tl.drop k
      exact ih tl

@[expose] noncomputable def listGetD (n : Nat) (xs : List UInt32) : UInt32 :=
  listHd0 (listDrop n xs)

private theorem array_getD_eq_drop_hd0 (arr : Array UInt32) (idx : Nat) :
    arr.getD idx 0 = listHd0 (arr.toList.drop idx) := by
  by_cases h : idx < arr.size
  · have hlt : idx < arr.toList.length := by simpa using h
    simp only [Array.getD, h, ↓reduceDIte]
    have hdrop : arr.toList.drop idx = arr.toList[idx] :: arr.toList.drop (idx + 1) := by
      simpa using (List.getElem_cons_drop hlt).symm
    rw [hdrop]
    rfl
  · have hge : arr.toList.length ≤ idx := Nat.le_of_not_lt (by simpa using h)
    simp only [Array.getD, h, ↓reduceDIte]
    rw [List.drop_eq_nil_of_le hge]
    rfl

theorem listGetD_eq (arr : Array UInt32) (idx : Nat) :
    listGetD idx arr.toList = arr.getD idx 0 := by
  unfold listGetD
  rw [listDrop_eq, array_getD_eq_drop_hd0]

@[expose] noncomputable def listTakePad (n : Nat) : List UInt32 → List UInt32 :=
  Nat.rec
    (fun _ => [])
    (fun _ ih xs => listHd0 xs :: ih (listTl xs))
    n

private theorem listTakePad_length (n : Nat) :
    ∀ (xs : List UInt32), (listTakePad n xs).length = n := by
  induction n with
  | zero => intro _; rfl
  | succ k ih =>
    intro xs
    change (listHd0 xs :: listTakePad k (listTl xs)).length = k + 1
    simp [ih]

private theorem listTakePad_getElem (n : Nat) :
    ∀ (xs : List UInt32) (j : Nat) (hj : j < (listTakePad n xs).length),
      (listTakePad n xs)[j]'hj = listHd0 (xs.drop j) := by
  induction n with
  | zero => intro _ _ hj; cases hj
  | succ k ih =>
    intro xs j hj
    cases j with
    | zero => rfl
    | succ j' =>
      have hj' : j' < (listTakePad k (listTl xs)).length := by
        rw [listTakePad_length] at hj ⊢; omega
      change (listTakePad k (listTl xs))[j']'hj' = listHd0 (xs.drop (j' + 1))
      rw [ih (listTl xs) j' hj']
      cases xs <;> simp [listTl]

@[expose] noncomputable def listReplicate (n : Nat) (v : UInt32) : List UInt32 :=
  Nat.rec [] (fun _ ih => v :: ih) n

private theorem listReplicate_eq (n : Nat) (v : UInt32) :
    listReplicate n v = List.replicate n v := by
  induction n with
  | zero => rfl
  | succ k ih => change v :: listReplicate k v = v :: List.replicate k v; rw [ih]

@[expose] noncomputable def listMapXor1 (xs : List UInt32) : List UInt32 :=
  @List.rec UInt32 (fun _ => List UInt32) [] (fun x _ ih => (x ^^^ 1) :: ih) xs

private theorem listMapXor1_eq (xs : List UInt32) :
    listMapXor1 xs = xs.map (fun x => x ^^^ 1) := by
  induction xs with
  | nil => rfl
  | cons x tl ih => change (x ^^^ 1) :: listMapXor1 tl = (x ^^^ 1) :: tl.map _; rw [ih]

@[expose] noncomputable def fastOfFnGo {α : Type} (f : Nat → α) (rem : Nat) :
    List α → List α :=
  Nat.rec
    (fun acc => acc)
    (fun k ih acc => ih (f k :: acc))
    rem

@[expose] noncomputable def fastOfFn {α : Type} (w : Nat) (f : Nat → α) : Array α :=
  Array.mk (fastOfFnGo f w [])

private theorem fastOfFnGo_eq {α : Type} (f : Nat → α) (rem : Nat) :
    ∀ (acc : List α),
      fastOfFnGo f rem acc = (List.range rem).map f ++ acc := by
  induction rem with
  | zero => intro _; rfl
  | succ k ih =>
    intro acc
    change fastOfFnGo f k (f k :: acc) = (List.range (k + 1)).map f ++ acc
    rw [ih, List.range_succ, List.map_append, List.append_assoc]
    rfl

theorem fastOfFn_eq {α : Type} (w : Nat) (f : Nat → α) :
    fastOfFn w f = Array.ofFn (fun j : Fin w => f j.val) := by
  unfold fastOfFn
  apply Array.ext
  · change (fastOfFnGo f w []).length = _
    rw [fastOfFnGo_eq, List.append_nil, List.length_map, List.length_range, Array.size_ofFn]
  · intro i hi1 hi2
    rw [Array.getElem_ofFn]
    have hgo := fastOfFnGo_eq f w []
    rw [List.append_nil] at hgo
    change (fastOfFnGo f w [])[i]'hi1 = f i
    simp [hgo]

@[expose] noncomputable def fastVarVec (va : VarAlloc) : Array UInt32 :=
  fastOfFn va.width fun j => UInt32.ofNat (Nat.mul 2 (Nat.add va.base j))

theorem fastVarVec_eq (va : VarAlloc) : fastVarVec va = blastVarVec va :=
  fastOfFn_eq va.width _

@[expose] noncomputable def fastZerosVec (w : Nat) : Array UInt32 :=
  fastOfFn w fun _ => 0

theorem fastZerosVec_eq (w : Nat) : fastZerosVec w = blastConstVec w 0#w := by
  unfold fastZerosVec blastConstVec
  rw [fastOfFn_eq]
  congr 1; funext j
  simp

@[expose] noncomputable def fastOneBitVec (w : Nat) (bit : UInt32) : Array UInt32 :=
  fastOfFn w fun j => Bool.rec 0 bit (Nat.beq j 0)

theorem fastOneBitVec_eq (w : Nat) (bit : UInt32) : fastOneBitVec w bit = oneBitVec w bit := by
  unfold fastOneBitVec oneBitVec
  rw [fastOfFn_eq]
  congr 1; funext j
  cases h : Nat.beq j.val 0
  · have hne : (j.val == 0) = false := h
    simp [hne]
  · have heq : (j.val == 0) = true := h
    simp [heq]

@[expose] noncomputable def fastConstList (w : Nat) : Nat → List UInt32 :=
  Nat.rec
    (fun _ => [])
    (fun _ ih cur =>
      Bool.rec 0 1 (Nat.beq (Nat.land cur 1) 1) :: ih (Nat.shiftRight cur 1))
    w

@[expose] noncomputable def fastConstVec (w val : Nat) : Array UInt32 :=
  Array.mk (fastConstList w val)

private theorem fastConstList_len (w : Nat) :
    ∀ (val : Nat), (fastConstList w val).length = w := by
  induction w with
  | zero => intro _; rfl
  | succ k ih =>
    intro val
    change (_ :: fastConstList k (Nat.shiftRight val 1)).length = k + 1
    simp [ih]

private theorem fastConstList_succ (k val : Nat) :
    fastConstList (k + 1) val =
      Bool.rec 0 1 (Nat.beq (Nat.land val 1) 1) :: fastConstList k (Nat.shiftRight val 1) := rfl

private theorem fastConstList_getElem (w : Nat) :
    ∀ (val j : Nat) (hj : j < (fastConstList w val).length),
      (fastConstList w val)[j]'hj = if val.testBit j then 1 else 0 := by
  induction w with
  | zero => intro _ _ hj; cases hj
  | succ k ih =>
    intro val j hj
    cases j with
    | zero =>
      simp only [fastConstList_succ, List.getElem_cons_zero]
      have hl : Nat.land val 1 = val % 2 := Nat.and_two_pow_sub_one_eq_mod val 1
      rw [hl, Nat.testBit_zero]
      cases h : decide (val % 2 = 1)
      · have hb : Nat.beq (val % 2) 1 = false :=
          Bool.eq_false_iff.mpr fun hc => of_decide_eq_false h (Nat.beq_eq.mp hc)
        simp [hb]
      · have hb : Nat.beq (val % 2) 1 = true := Nat.beq_eq.mpr (of_decide_eq_true h)
        simp [hb]
    | succ j' =>
      simp only [fastConstList_succ, List.getElem_cons_succ]
      rw [ih (Nat.shiftRight val 1) j', show Nat.shiftRight val 1 = val >>> 1 from rfl,
        Nat.testBit_shiftRight, Nat.add_comm 1 j']

theorem fastConstVec_eq (w val : Nat) :
    fastConstVec w val = blastConstVec w (BitVec.ofNat w val) := by
  unfold fastConstVec blastConstVec
  apply Array.ext
  · change (fastConstList w val).length = _
    rw [fastConstList_len, Array.size_ofFn]
  · intro j hj1 hj2
    rw [Array.getElem_ofFn]
    have hj_lt : j < w := by rw [Array.size_ofFn] at hj2; exact hj2
    change (fastConstList w val)[j]'hj1 = _
    rw [fastConstList_getElem, BitVec.getLsbD_ofNat, decide_eq_true hj_lt, Bool.true_and]

@[expose] noncomputable def fastNotVec (w : Nat) (src : Array UInt32) : Array UInt32 :=
  Array.mk (listMapXor1 (listTakePad w src.toList))

theorem fastNotVec_eq (w : Nat) (src : Array UInt32) :
    fastNotVec w src = blastNotVec w src := by
  unfold fastNotVec blastNotVec
  apply Array.ext
  · change (listMapXor1 (listTakePad w src.toList)).length = _
    rw [listMapXor1_eq, List.length_map, listTakePad_length, Array.size_ofFn]
  · intro j hj1 hj2
    rw [Array.getElem_ofFn]
    change (listMapXor1 (listTakePad w src.toList))[j]'hj1 = src.getD j 0 ^^^ 1
    simp only [listMapXor1_eq, List.getElem_map]
    rw [listTakePad_getElem, ← array_getD_eq_drop_hd0]

@[expose] noncomputable def fastExtractVec (start len : Nat) (src : Array UInt32) : Array UInt32 :=
  Array.mk (listTakePad len (listDrop start src.toList))

theorem fastExtractVec_eq (start len : Nat) (src : Array UInt32) :
    fastExtractVec start len src = blastExtractVec start len src := by
  unfold fastExtractVec blastExtractVec
  apply Array.ext
  · change (listTakePad len (listDrop start src.toList)).length = _
    rw [listTakePad_length, Array.size_ofFn]
  · intro j hj1 hj2
    rw [Array.getElem_ofFn]
    change (listTakePad len (listDrop start src.toList))[j]'hj1 = _
    rw [listTakePad_getElem, listDrop_eq, List.drop_drop, ← array_getD_eq_drop_hd0]
    by_cases h : start + j < src.size
    · simp [h]
    · simp [h, Array.getD]

@[expose] noncomputable def fastAppendVec (lw rw : Nat) (lhs rhs : Array UInt32) : Array UInt32 :=
  Array.mk (listAppend (listTakePad rw rhs.toList) (listTakePad lw lhs.toList))

theorem fastAppendVec_eq (lw rw : Nat) (lhs rhs : Array UInt32) :
    fastAppendVec lw rw lhs rhs = blastAppendVec lw rw lhs rhs := by
  unfold fastAppendVec blastAppendVec
  apply Array.ext
  · change (listAppend (listTakePad rw rhs.toList) (listTakePad lw lhs.toList)).length = _
    rw [listAppend_eq, List.length_append, listTakePad_length, listTakePad_length,
      Array.size_ofFn, Nat.add_comm]
  · intro j hj1 hj2
    rw [Array.getElem_ofFn]
    change (listAppend (listTakePad rw rhs.toList) (listTakePad lw lhs.toList))[j]'hj1 = _
    simp only [listAppend_eq]
    by_cases hlt : j < rw
    · have hlt' : j < (listTakePad rw rhs.toList).length := by
        rw [listTakePad_length]; exact hlt
      rw [List.getElem_append_left hlt', listTakePad_getElem, ← array_getD_eq_drop_hd0,
        ite_eq_left hlt]
    · have hge : (listTakePad rw rhs.toList).length ≤ j := by
        rw [listTakePad_length]; omega
      rw [List.getElem_append_right hge]
      simp only [listTakePad_length]
      rw [listTakePad_getElem, ← array_getD_eq_drop_hd0, ite_eq_right hlt]

@[expose] noncomputable def fastMin (a b : Nat) : Nat :=
  Bool.rec b a (Nat.ble a b)

private theorem fastMin_eq (a b : Nat) : fastMin a b = min a b := by
  unfold fastMin
  cases h : Nat.ble a b
  · have hgt : ¬ a ≤ b := fun hle => Bool.noConfusion (h.symm.trans (Nat.ble_eq.mpr hle))
    exact (Nat.min_eq_right (Nat.le_of_lt (Nat.lt_of_not_le hgt))).symm
  · exact (Nat.min_eq_left (Nat.ble_eq.mp h)).symm

@[expose] noncomputable def fastConstShlVec (w s : Nat) (src : Array UInt32) : Array UInt32 :=
  Array.mk (listAppend (listReplicate (fastMin w s) 0)
    (listTakePad (Nat.sub w s) src.toList))

theorem fastConstShlVec_eq (w s : Nat) (src : Array UInt32) :
    fastConstShlVec w s src = constShlVec w s src := by
  have hlen : min w s + (w - s) = w := by omega
  unfold fastConstShlVec constShlVec
  apply Array.ext
  · change (listAppend (listReplicate (fastMin w s) 0)
      (listTakePad (Nat.sub w s) src.toList)).length = _
    rw [listAppend_eq, List.length_append, listReplicate_eq, List.length_replicate,
      fastMin_eq, listTakePad_length, Array.size_ofFn]
    exact hlen
  · intro j hj1 hj2
    have hjw : j < w := by rw [Array.size_ofFn] at hj2; exact hj2
    rw [Array.getElem_ofFn]
    change (listAppend (listReplicate (fastMin w s) 0)
      (listTakePad (Nat.sub w s) src.toList))[j]'hj1 = _
    simp only [listAppend_eq, listReplicate_eq, fastMin_eq]
    by_cases hle : s ≤ j
    · have hmin : min w s = s := Nat.min_eq_right (Nat.le_trans hle (Nat.le_of_lt hjw))
      have hge : (List.replicate (min w s) (0 : UInt32)).length ≤ j := by
        rw [List.length_replicate, hmin]; exact hle
      rw [List.getElem_append_right hge]
      simp only [List.length_replicate, hmin]
      rw [listTakePad_getElem, ← array_getD_eq_drop_hd0, ite_eq_left hle]
    · have hlt : j < (List.replicate (min w s) (0 : UInt32)).length := by
        rw [List.length_replicate]; omega
      rw [List.getElem_append_left hlt, List.getElem_replicate, ite_eq_right hle]

@[expose] noncomputable def fastConstUshrVec (w s : Nat) (src : Array UInt32) : Array UInt32 :=
  Array.mk (listAppend (listTakePad (Nat.sub w s) (listDrop s src.toList))
    (listReplicate (fastMin w s) 0))

theorem fastConstUshrVec_eq (w s : Nat) (src : Array UInt32) :
    fastConstUshrVec w s src = constUshrVec w s src := by
  have hlen : (w - s) + min w s = w := by omega
  unfold fastConstUshrVec constUshrVec
  apply Array.ext
  · change (listAppend (listTakePad (Nat.sub w s) (listDrop s src.toList))
      (listReplicate (fastMin w s) 0)).length = _
    rw [listAppend_eq, List.length_append, listTakePad_length, listReplicate_eq,
      List.length_replicate, fastMin_eq, Array.size_ofFn]
    exact hlen
  · intro j hj1 hj2
    have hjw : j < w := by rw [Array.size_ofFn] at hj2; exact hj2
    have hsub_eq : Nat.sub w s = w - s := rfl
    rw [Array.getElem_ofFn]
    change (listAppend (listTakePad (Nat.sub w s) (listDrop s src.toList))
      (listReplicate (fastMin w s) 0))[j]'hj1 = _
    simp only [listAppend_eq, listReplicate_eq, fastMin_eq, hsub_eq]
    by_cases hlt : j + s < w
    · have hj_sub : j < (listTakePad (w - s) (listDrop s src.toList)).length := by
        rw [listTakePad_length]; omega
      rw [List.getElem_append_left hj_sub, listTakePad_getElem, listDrop_eq, List.drop_drop,
        Nat.add_comm s j, ← array_getD_eq_drop_hd0, ite_eq_left hlt]
    · have hge : (listTakePad (w - s) (listDrop s src.toList)).length ≤ j := by
        rw [listTakePad_length]; omega
      rw [List.getElem_append_right hge, List.getElem_replicate, ite_eq_right hlt]

@[expose] noncomputable def fastConstAshrVec (w s : Nat) (src : Array UInt32) : Array UInt32 :=
  let msb := listGetD (Nat.sub w 1) src.toList
  Array.mk (listAppend (listTakePad (Nat.sub w s) (listDrop s src.toList))
    (listReplicate (fastMin w s) msb))

theorem fastConstAshrVec_eq (w s : Nat) (src : Array UInt32) :
    fastConstAshrVec w s src = constAshrVec w s src := by
  have hlen : (w - s) + min w s = w := by omega
  unfold fastConstAshrVec constAshrVec
  dsimp only
  apply Array.ext
  · change (listAppend _ (listReplicate (fastMin w s) _)).length = _
    rw [listAppend_eq, List.length_append, listTakePad_length, listReplicate_eq,
      List.length_replicate, fastMin_eq, Array.size_ofFn]
    exact hlen
  · intro j hj1 hj2
    have hjw : j < w := by rw [Array.size_ofFn] at hj2; exact hj2
    have hsub_eq : Nat.sub w s = w - s := rfl
    rw [Array.getElem_ofFn]
    change (listAppend (listTakePad (Nat.sub w s) (listDrop s src.toList))
      (listReplicate (fastMin w s) (listGetD (Nat.sub w 1) src.toList)))[j]'hj1 = _
    simp only [listAppend_eq, listReplicate_eq, fastMin_eq, listGetD_eq, hsub_eq]
    by_cases hlt : j + s < w
    · have hj_sub : j < (listTakePad (w - s) (listDrop s src.toList)).length := by
        rw [listTakePad_length]; omega
      rw [List.getElem_append_left hj_sub, listTakePad_getElem, listDrop_eq, List.drop_drop,
        Nat.add_comm s j, ← array_getD_eq_drop_hd0, ite_eq_left hlt]
    · have hge : (listTakePad (w - s) (listDrop s src.toList)).length ≤ j := by
        rw [listTakePad_length]; omega
      rw [List.getElem_append_right hge, List.getElem_replicate, ite_eq_right hlt]
      rfl

theorem fastBlastAshrCVec_eq (w n : Nat) (src : Array UInt32) :
    fastConstAshrVec w n src = blastAshrCVec w n src := by
  rw [fastConstAshrVec_eq]
  unfold constAshrVec blastAshrCVec
  congr 1; funext j
  rw [Nat.add_comm n j.val]

@[expose] noncomputable def fastConstShiftKind (kind : ShiftKind) (w s : Nat)
    (src : Array UInt32) : Array UInt32 :=
  match kind with
  | .shl => fastConstShlVec w s src
  | .ushr => fastConstUshrVec w s src
  | .ashr => fastConstAshrVec w s src

theorem fastConstShiftKind_eq (kind : ShiftKind) (w s : Nat) (src : Array UInt32) :
    fastConstShiftKind kind w s src = constShiftKind kind w s src := by
  cases kind with
  | shl => exact fastConstShlVec_eq w s src
  | ushr => exact fastConstUshrVec_eq w s src
  | ashr => exact fastConstAshrVec_eq w s src

@[expose] noncomputable def fastShiftConcatVec (w : Nat) (src : Array UInt32)
    (bit : UInt32) : Array UInt32 :=
  Array.mk (Nat.rec [] (fun k _ => bit :: listTakePad k src.toList) w)

theorem fastShiftConcatVec_eq (w : Nat) (src : Array UInt32) (bit : UInt32) :
    fastShiftConcatVec w src bit = shiftConcatVec w src bit := by
  cases w with
  | zero => rfl
  | succ k =>
    unfold fastShiftConcatVec shiftConcatVec
    apply Array.ext
    · change (bit :: listTakePad k src.toList).length = _
      rw [List.length_cons, listTakePad_length, Array.size_ofFn]
    · intro j hj1 hj2
      rw [Array.getElem_ofFn]
      cases j with
      | zero => rfl
      | succ j' =>
        change (listTakePad k src.toList)[j']'(Nat.lt_of_succ_lt_succ hj1) =
          if (j' + 1 == 0) = true then bit else src.getD j' 0
        rw [listTakePad_getElem, ← array_getD_eq_drop_hd0]
        rfl

@[expose] noncomputable def fastReverseVec (w : Nat) (src : Array UInt32) : Array UInt32 :=
  Array.mk (listRevAcc (listTakePad w src.toList) [])

theorem fastReverseVec_eq (w : Nat) (src : Array UInt32) :
    fastReverseVec w src = blastReverseVec w src := by
  unfold fastReverseVec blastReverseVec
  apply Array.ext
  · change (listRevAcc (listTakePad w src.toList) []).length = _
    rw [listRevAcc_eq, List.append_nil, List.length_reverse, listTakePad_length, Array.size_ofFn]
  · intro j hj1 hj2
    rw [Array.getElem_ofFn]
    change (listRevAcc (listTakePad w src.toList) [])[j]'hj1 = src.getD (w - 1 - j) 0
    have hrev : listRevAcc (listTakePad w src.toList) [] = (listTakePad w src.toList).reverse := by
      rw [listRevAcc_eq, List.append_nil]
    simp only [hrev, List.getElem_reverse, listTakePad_length]
    rw [listTakePad_getElem, ← array_getD_eq_drop_hd0]

/-! ## 5. `O(W)` `Nat.rec` Gate Zippers (`fastZipWithGo`, `fastAddCarryGo`, `fastEqGo`) -/

@[expose] noncomputable def fastZipWithGo
    (step : RevAig → UInt32 → UInt32 → Option (RevAig × UInt32)) (rem : Nat) :
    List UInt32 → List UInt32 → RevAig → List UInt32 → Option (RevAig × Array UInt32) :=
  Nat.rec
    (fun _ _ r revAcc => some (r, Array.mk (listRevAcc revAcc [])))
    (fun _ ih ls rs r revAcc =>
      match step r (listHd0 ls) (listHd0 rs) with
      | none => none
      | some (r1, bit) => ih (listTl ls) (listTl rs) r1 (bit :: revAcc))
    rem

theorem drop_succ_tl {α : Type} (xs : List α) (idx : Nat) :
    listTl (xs.drop idx) = xs.drop (idx + 1) := by
  by_cases h : idx < xs.length
  · have hdrop : xs.drop idx = xs[idx] :: xs.drop (idx + 1) := by
      simp [List.getElem_cons_drop h]
    rw [hdrop]; rfl
  · have hge : xs.length ≤ idx := Nat.le_of_not_lt h
    rw [List.drop_eq_nil_of_le hge, List.drop_eq_nil_of_le (by omega)]; rfl

theorem fastZipWithGo_zero (step : RevAig → UInt32 → UInt32 → Option (RevAig × UInt32))
    (ls rs : List UInt32) (r : RevAig) (acc : Array UInt32) :
    fastZipWithGo step 0 ls rs r acc.toList.reverse = some (r, acc) := by
  cases acc
  change some (r, Array.mk (listRevAcc _ [])) = _
  rw [listRevAcc_eq, List.append_nil, List.reverse_reverse]

theorem fastZipWithGo_succ (step : RevAig → UInt32 → UInt32 → Option (RevAig × UInt32))
    (k : Nat) (ls rs : List UInt32) (r : RevAig) (revAcc : List UInt32) :
    fastZipWithGo step (k + 1) ls rs r revAcc =
      match step r (listHd0 ls) (listHd0 rs) with
      | none => none
      | some (r1, bit) => fastZipWithGo step k (listTl ls) (listTl rs) r1 (bit :: revAcc) := rfl

@[expose] noncomputable def fastEqGo
    (mkBeq mkAnd : RevAig → UInt32 → UInt32 → Option (RevAig × UInt32)) (rem : Nat) :
    List UInt32 → List UInt32 → RevAig → UInt32 → Option (RevAig × UInt32) :=
  Nat.rec
    (fun _ _ r acc => some (r, acc))
    (fun _ ih ls rs r acc =>
      match mkBeq r (listHd0 ls) (listHd0 rs) with
      | none => none
      | some (r1, eqBit) =>
        match mkAnd r1 acc eqBit with
        | none => none
        | some (r2, acc') => ih (listTl ls) (listTl rs) r2 acc')
    rem

theorem fastEqGo_succ
    (mkBeq mkAnd : RevAig → UInt32 → UInt32 → Option (RevAig × UInt32))
    (k : Nat) (ls rs : List UInt32) (r : RevAig) (acc : UInt32) :
    fastEqGo mkBeq mkAnd (k + 1) ls rs r acc =
      match mkBeq r (listHd0 ls) (listHd0 rs) with
      | none => none
      | some (r1, eqBit) =>
        match mkAnd r1 acc eqBit with
        | none => none
        | some (r2, acc') => fastEqGo mkBeq mkAnd k (listTl ls) (listTl rs) r2 acc' := rfl

@[expose] noncomputable def fastAddCarryGo
    (fa : RevAig → UInt32 → UInt32 → UInt32 → Option (RevAig × UInt32 × UInt32)) (rem : Nat) :
    List UInt32 → List UInt32 → RevAig → UInt32 → List UInt32 →
    Option (RevAig × Array UInt32 × UInt32) :=
  Nat.rec
    (fun _ _ r carry revAcc => some (r, Array.mk (listRevAcc revAcc []), carry))
    (fun _ ih ls rs r carry revAcc =>
      match fa r (listHd0 ls) (listHd0 rs) carry with
      | none => none
      | some (r1, sBit, cout) => ih (listTl ls) (listTl rs) r1 cout (sBit :: revAcc))
    rem

theorem fastAddCarryGo_zero
    (fa : RevAig → UInt32 → UInt32 → UInt32 → Option (RevAig × UInt32 × UInt32))
    (ls rs : List UInt32) (r : RevAig) (carry : UInt32) (acc : Array UInt32) :
    fastAddCarryGo fa 0 ls rs r carry acc.toList.reverse = some (r, acc, carry) := by
  cases acc
  change some (r, Array.mk (listRevAcc _ []), carry) = _
  rw [listRevAcc_eq, List.append_nil, List.reverse_reverse]

theorem fastAddCarryGo_succ
    (fa : RevAig → UInt32 → UInt32 → UInt32 → Option (RevAig × UInt32 × UInt32))
    (k : Nat) (ls rs : List UInt32) (r : RevAig) (carry : UInt32) (revAcc : List UInt32) :
    fastAddCarryGo fa (k + 1) ls rs r carry revAcc =
      match fa r (listHd0 ls) (listHd0 rs) carry with
      | none => none
      | some (r1, sBit, cout) =>
        fastAddCarryGo fa k (listTl ls) (listTl rs) r1 cout (sBit :: revAcc) := rfl

theorem array_getD_eq_hd0_drop (arr : Array UInt32) (idx : Nat) :
    listHd0 (arr.toList.drop idx) = arr.getD idx 0 :=
  (array_getD_eq_drop_hd0 arr idx).symm

end BvDecideQbe.FastCecBlastCore
