/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Crypto.Sha256.Program
public import LeanQbe.T.Logic.Mem
public import LeanQbe.T.SemExt.CT
import LeanQbe.T.Examples.Crypto.CtKit
import LeanQbe.T.Logic.BytesWord
import LeanQbe.T.Logic.BvBits
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Rules
import LeanQbe.T.WfLemmas
import LeanQbe.T.FlatLemmas
import LeanQbe.T.WPGenLemmas
import LeanQbe.T.WPGenConjLemmas
import LeanQbe.T.Logic.C0Grind
import LeanQbe.T.Logic.LimbGrind
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper

/-!
# Functional Correctness & DOIT Constant-Time Proofs (`LeanQbe.T.Examples.Crypto.Sha256.Proofs`)

Zero `sorry`, zero arch imports, strictly `<= std3`:
- Hardware `bswapBits` equivalence (`bswapBits_eq_bswap32`) and little-endian `i32` byte-marshaling
  bridges (`array32_eq_flatMap_At`, `eq_At_eq_array32_leBytesToWords`, `State.ofLEBytes_toLEBytes`).
- Full PHOAS `wp` functional correctness for `sha256LoadK8` and `sha256Compress`
  (`sha256LoadK8_correct`, `sha256Compress_word_correct`, `sha256Compress_correct`), `Func.Wf`,
  `sha256_moduleOk : ModuleOk sha256Env sha256Mod`, and NIST FIPS 180-4 corollaries.
- SmoothCT DOIT constant-time verification (`sha256LoadK8_doitSafe`, `sha256Compress_doitSafe`,
  `sha256LoadK8_ct_sound`, `sha256Compress_isCT`), 2-run secret-input trace noninterference
  (`sha256Compress_ct_noninterference`), and conjoined `(ObsSem.plain.prod ObsSem.ct)` theorem
  (`sha256Compress_wp_and_ct`).
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.Crypto.Sha256

open Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.ProofUtil LeanQbe.T.SemExt
open LeanQbe.T.C0Grind LeanQbe.T.LimbGrind
open LeanQbe.T.Examples.Crypto.CtKit
open scoped LeanQbe.T.FC LeanQbe.T.C0Grind LeanQbe.T.LimbGrind

/-! ## 1. `bswapBits` Equivalence & Little-Endian `i32` Byte Marshaling -/

public theorem bswapBits_eq_bswap32 (w : Word) : bswapBits w = bswap32 w := by
  have hgo (n : Nat) :
      (bswapBits.go w (n + 1)).toNat =
        (bswapBits.go w n).toNat * 256 + (w.toNat / 2 ^ (8 * n)) % 256 := by
    dsimp only [bswapBits.go]
    rw [BitVec.toNat_cast, BitVec.toNat_append, BitVec.extractLsb'_toNat,
      ← Nat.shiftLeft_add_eq_or_of_lt (Nat.mod_lt _ (by decide)),
      Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
  apply BitVec.eq_of_toNat_eq
  dsimp only [bswapBits, bswap32, beBytesToWord]
  rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, hgo 3, hgo 2, hgo 1, hgo 0]
  have h0 : (bswapBits.go w 0).toNat = 0 := rfl
  rw [h0]
  c0_grind

private theorem int_toBytes4_eq_wordToLEBytes (w : Word) :
    Int.toBytes 4 w.toInt = wordToLEBytes w := by
  rw [BytesWord.int_toBytes4_eq_u32ToBytesLE]
  simp only [BytesWord.u32ToBytesLE, BytesWord.byteOf_eq_ofNat, wordToLEBytes,
    Nat.shiftRight_eq_div_pow, Nat.reduceMul, Nat.reducePow, Nat.div_one]

private theorem bytesOf_i32_eq_flatMap_wordToLEBytes (ws : List Word) :
    bytesOf (t := i32) ws = ws.flatMap wordToLEBytes := by
  induction ws with
  | nil => rfl
  | cons w rest ih =>
    change Int.toBytes 4 w.toInt ++ bytesOf (t := i32) rest =
      wordToLEBytes w ++ rest.flatMap wordToLEBytes
    rw [int_toBytes4_eq_wordToLEBytes, ih]

public theorem wordToLEBytes_leBytesToWord (b0 b1 b2 b3 : UInt8) :
    wordToLEBytes (leBytesToWord b0 b1 b2 b3) = [b0, b1, b2, b3] := by
  dsimp only [wordToLEBytes, leBytesToWord]
  simp only [List.cons.injEq, and_true]
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    (apply UInt8.toBitVec_inj.mp; apply BitVec.eq_of_toNat_eq; c0_grind)

public theorem flatMap_wordToLEBytes_leBytesToWords :
    ∀ {k : Nat} {bs : List UInt8}, bs.length = 4 * k →
      (leBytesToWords bs).flatMap wordToLEBytes = bs
  | 0, bs, h => by cases bs with | nil => rfl | cons _ _ => simp at h
  | k + 1, bs, h => by
    rcases bs with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, rest⟩⟩⟩⟩ <;> simp at h
    · omega
    · omega
    · omega
    · simp only [leBytesToWords, List.flatMap_cons, wordToLEBytes_leBytesToWord]
      rw [flatMap_wordToLEBytes_leBytesToWords (k := k) (by omega)]; rfl

private theorem leBytesToWords_wordToLEBytes (w : Word) :
    leBytesToWords (wordToLEBytes w) = [w] := by
  dsimp only [wordToLEBytes, leBytesToWords, leBytesToWord]
  apply congrArg (· :: []); apply BitVec.eq_of_toNat_eq; c0_grind

private theorem leBytesToWords_flatMap_wordToLEBytes (ws : List Word) :
    leBytesToWords (ws.flatMap wordToLEBytes) = ws := by
  induction ws with
  | nil => rfl
  | cons w rest ih =>
    rw [List.flatMap_cons]
    dsimp only [wordToLEBytes, List.cons_append, List.nil_append, leBytesToWords]
    rw [ih]
    have h1 := leBytesToWords_wordToLEBytes w
    dsimp only [wordToLEBytes, leBytesToWords] at h1
    injection h1 with hw _; rw [hw]

public theorem State.ofLEBytes_toLEBytes (s : State) :
    State.ofLEBytes s.toLEBytes = s := by
  rcases s with ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩
  dsimp only [State.ofLEBytes, State.toLEBytes, State.toWords]
  rw [leBytesToWords_flatMap_wordToLEBytes]; rfl

public theorem array32_eq_flatMap_At (p : BitVec 64) (ws : List Word)
    (h : 4 * ws.length ≤ 2 ^ 64) :
    array (t := i32) p ws = Eq ((ws.flatMap wordToLEBytes).At p) := by
  funext m; apply propext
  have hb : i32.bytes * ws.length ≤ 2 ^ 64 := h
  constructor
  · intro hm
    exact ((array_eq_bytesOf (t := i32) p ws hb hm).trans
      (congrArg (·.At p) (bytesOf_i32_eq_flatMap_wordToLEBytes ws))).symm
  · intro hm
    rw [← hm, ← bytesOf_i32_eq_flatMap_wordToLEBytes ws]
    exact array_bytes (t := i32) p ws hb

public theorem eq_At_eq_array32_leBytesToWords (p : BitVec 64) {k : Nat} {bs : List UInt8}
    (hk : 4 * k ≤ 2 ^ 64) (hlen : bs.length = 4 * k) :
    Eq (bs.At p) = array (t := i32) p (leBytesToWords bs) := by
  have hwlen : (leBytesToWords bs).length = k := leBytesToWords_length hlen
  rw [array32_eq_flatMap_At p (leBytesToWords bs) (hwlen ▸ hk),
    flatMap_wordToLEBytes_leBytesToWords hlen]

/-! ## 2. Arithmetic & Array Indexing Helpers for Loop Proofs -/

@[expose] public def kBatchWords (b : Nat) : List Word :=
  [ K (8 * b + 0), K (8 * b + 1), K (8 * b + 2), K (8 * b + 3)
  , K (8 * b + 4), K (8 * b + 5), K (8 * b + 6), K (8 * b + 7) ]

private theorem kBatchWords_length (b : Nat) : (kBatchWords b).length = 8 := rfl

private theorem kBatchWords_getD (b : Nat) {j : Nat} (hj : j < 8) :
    (kBatchWords b).getD j 0#32 = K (8 * b + j) := by
  match j with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => rfl
  | n + 8 => omega

private theorem getD_map_bswap32 (raw : List Word) {t : Nat} (ht : t < raw.length) :
    bswap32 (raw.getD t 0#32) = (raw.map bswap32).getD t 0#32 := by
  c0_grind

private theorem zext32_shl2_nat (n : Nat) (hn : n < 64) :
    ((BitVec.ofNat 32 n).setWidth 64) <<< (2 : Nat) = BitVec.ofNat 64 (4 * n) := by
  apply BitVec.eq_of_toNat_eq; simp [Nat.shiftLeft_eq]; omega

private theorem shl3_add_u32_nat (b j : Nat) (_hb : b < 8) (_hj : j < 8) :
    ((BitVec.ofNat 32 b) <<< (3 : Nat)) + BitVec.ofNat 32 j =
      BitVec.ofNat 32 (8 * b + j) := by
  apply BitVec.eq_of_toNat_eq; simp [Nat.shiftLeft_eq]; omega

private theorem add_u32_nat (a : Nat) {c : Nat} (cv : Word) (_h : a + c < 256)
    (hc : cv.toNat = c := by decide) :
    BitVec.ofNat 32 a + cv = BitVec.ofNat 32 (a + c) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, hc, BitVec.toNat_ofNat]; omega

private theorem and15_u32 (n : Nat) (_hn : n < 256) :
    (BitVec.ofNat 32 n) &&& (15 : BitVec 32) = BitVec.ofNat 32 (n % 16) := by
  apply BitVec.eq_of_toNat_eq; c0_grind

private theorem bv32_ult_decide (a : Nat) {k : Nat} (kv : Word) (ha : a < 2 ^ 32)
    (hk : kv.toNat = k := by decide) :
    (BitVec.ofNat 32 a).ult kv = decide (a < k) := by
  simp only [BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, hk]

private theorem shl3_u32_nat (b : Nat) (_hb : b < 8) :
    (BitVec.ofNat 32 b) <<< (3 : Nat) = BitVec.ofNat 32 (8 * b) := by
  apply BitVec.eq_of_toNat_eq; simp [Nat.shiftLeft_eq]; omega

private theorem u32_toNat_lt (n : Nat) (hn : n < 256) : (BitVec.ofNat 32 n).toNat = n := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

private theorem u32_idx0_mod16 (t : Nat) (ht : t < 256) :
    (BitVec.ofNat 32 t &&& 15#32).toNat = t % 16 := by
  change (BitVec.ofNat 32 t &&& (15 : Word)).toNat = t % 16
  rw [and15_u32 t ht, u32_toNat_lt _ (by omega)]

private theorem u32_idx_mod16 (t c : Nat) (cv : Word) (ht : t + c < 256)
    (hc : cv.toNat = c := by decide) :
    ((BitVec.ofNat 32 t + cv) &&& 15#32).toNat = (t + c) % 16 := by
  rw [add_u32_nat t cv ht hc, u32_idx0_mod16 _ ht]

private theorem batch_lt8_cases {batch : Word} (hlt8 : batch.toNat < 8) :
    batch = 0#32 ∨ batch = 1#32 ∨ batch = 2#32 ∨ batch = 3#32 ∨
    batch = 4#32 ∨ batch = 5#32 ∨ batch = 6#32 ∨ batch = 7#32 := by
  rw [show batch = BitVec.ofNat 32 batch.toNat by simp]
  rcases (by omega : batch.toNat = 0 ∨ batch.toNat = 1 ∨ batch.toNat = 2 ∨ batch.toNat = 3 ∨
      batch.toNat = 4 ∨ batch.toNat = 5 ∨ batch.toNat = 6 ∨ batch.toNat = 7)
    with hb | hb | hb | hb | hb | hb | hb | hb <;> rw [hb] <;> decide

private abbrev sha256BufMem (out state block work : BitVec 64)
    (outW stW blkW wrkW : List Word) (R : Mem 64 → Prop) : Mem 64 → Prop :=
  array (t := i32) out outW ⋆ array (t := i32) state stW ⋆
    array (t := i32) block blkW ⋆ array (t := i32) work wrkW ⋆ R

private theorem sha256_bytes_to_bufMem {out state block work : BitVec 64} {init : State}
    {out0 blk work0 : List UInt8} {R : Mem 64 → Prop} {m : Mem 64}
    (hout : out0.length = 32) (hblk : blk.length = 64) (hwork : work0.length = 64)
    (hm : (Eq (out0.At out) ⋆ Eq (init.toLEBytes.At state) ⋆
      Eq (blk.At block) ⋆ Eq (work0.At work) ⋆ R) m) :
    sha256BufMem out state block work (leBytesToWords out0) init.toWords
      (leBytesToWords blk) (leBytesToWords work0) R m := by
  have hOutEq := eq_At_eq_array32_leBytesToWords out (k := 8) (by decide) hout
  have hStEq : Eq (init.toLEBytes.At state) = array (t := i32) state init.toWords := by
    dsimp only [State.toLEBytes]
    exact (array32_eq_flatMap_At state init.toWords (by simp [State.toWords])).symm
  have hBlkEq := eq_At_eq_array32_leBytesToWords block (k := 16) (by decide) hblk
  have hWrkEq := eq_At_eq_array32_leBytesToWords work (k := 16) (by decide) hwork
  rwa [hOutEq, hStEq, hBlkEq, hWrkEq] at hm

/-! ## 3. Compositional `WP.wp` Proofs for `sha256LoadK8` & `sha256Compress` -/

private theorem wp_let_bswap32 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {x : Word} {k : Tup Val [i32] → Expr Val Cont rs}
    (hk : wp Γ Q X (k (bswap32 x, ())) m) :
    wp Γ Q X (.let_ (Op.mk (.bswap i32) (.var x, ())) k) m := by
  simpa only [wp_let, Op.wp, OpCode.wp_bswap, CtKit.not_bswap32_bad, Bool.false_eq_true,
    ↓reduceIte, vals, Arg.val, lift1, bswapBits_eq_bswap32] using hk

private theorem loadWordK_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {base : BitVec 64} {xs : List Word} {R : Mem 64 → Prop} (idx : Nat)
    (hi : idx < xs.length) (hm : (array (t := i32) base xs ⋆ R) m)
    {k : Word → Expr Val Cont rs} (hk : wp Γ Q X (k (xs.getD idx 0#32)) m) :
    wp Γ Q X (loadWordK base idx k) m := by
  dsimp only [loadWordK]
  sym =>
    fsteps_nogrp
    tactic =>
      simp only [Nat.mul_div_cancel_left _ (by decide : 0 < 4)]
      rwa [← list_getD_eq_getElem hi]

private theorem storeWordK_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {base : BitVec 64} {xs : List Word} {R : Mem 64 → Prop} (idx : Nat) (v : Word)
    (hi : idx < xs.length) (hm : (array (t := i32) base xs ⋆ R) m)
    {k : Expr Val Cont rs}
    (hk : ∀ m', (array (t := i32) base (xs.set idx v) ⋆ R) m' → wp Γ Q X k m') :
    wp Γ Q X (storeWordK base idx v k) m := by
  dsimp only [storeWordK]
  sym =>
    fsteps_nogrp
    tactic =>
      rename_i m' pk hpk _ hm'
      subst hpk
      simp only [Nat.mul_div_cancel_left _ (by decide : 0 < 4)] at hm'
      exact hk m' hm'

private theorem storeImmWordK_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {base : BitVec 64} {xs : List Word} {R : Mem 64 → Prop} (idx : Nat) (c : Word)
    (hi : idx < xs.length) (hm : (array (t := i32) base xs ⋆ R) m)
    {k : Expr Val Cont rs}
    (hk : ∀ m', (array (t := i32) base (xs.set idx c) ⋆ R) m' → wp Γ Q X k m') :
    wp Γ Q X (storeImmWordK base idx c k) m := by
  dsimp only [storeImmWordK]
  sym =>
    fsteps_nogrp
    tactic => exact storeWordK_wp idx c hi hm hk

private theorem storeK8BatchK_wp {Γ : Env} {Q : Post []} {X : XPost} {m : Mem 64}
    {out : BitVec 64} {outWords : List Word} {R : Mem 64 → Prop} (b : Nat)
    (hout : outWords.length = 8)
    (hm : (array (t := i32) out outWords ⋆ R) m)
    (hQ : ∀ m', (array (t := i32) out (kBatchWords b) ⋆ R) m' → Q () m') :
    wp Γ Q X (storeK8BatchK out b) m := by
  rcases outWords with
    _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | _⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    simp at hout
  dsimp only [storeK8BatchK]
  refine storeImmWordK_wp 0 (K (8 * b + 0)) (by simp) hm fun m1 hm1 => ?_
  refine storeImmWordK_wp 1 (K (8 * b + 1)) (by simp) hm1 fun m2 hm2 => ?_
  refine storeImmWordK_wp 2 (K (8 * b + 2)) (by simp) hm2 fun m3 hm3 => ?_
  refine storeImmWordK_wp 3 (K (8 * b + 3)) (by simp) hm3 fun m4 hm4 => ?_
  refine storeImmWordK_wp 4 (K (8 * b + 4)) (by simp) hm4 fun m5 hm5 => ?_
  refine storeImmWordK_wp 5 (K (8 * b + 5)) (by simp) hm5 fun m6 hm6 => ?_
  refine storeImmWordK_wp 6 (K (8 * b + 6)) (by simp) hm6 fun m7 hm7 => ?_
  refine storeImmWordK_wp 7 (K (8 * b + 7)) (by simp) hm7 fun m8 hm8 => ?_
  sym =>
    fsteps
    tactic => exact by simpa [kBatchWords, List.set] using hm8

/-- Separation-logic contract for `sha256_load_k8(out, batch)`. -/
@[expose] public def sha256LoadK8Spec : Spec [i64, i32] [] :=
  fun (out, batch, ()) m Q _ =>
    ∃ (out0 : List Word) (R : Mem 64 → Prop),
      batch.toNat < 8 ∧ out0.length = 8 ∧
      (array (t := i32) out out0 ⋆ R) m ∧
      ∀ m', (array (t := i32) out (kBatchWords batch.toNat) ⋆ R) m' → Q () m'

public theorem sha256LoadK8_correct (Γ : Env) :
    ∀ args m Q X, sha256LoadK8Spec args m Q X → Func.spec Γ sha256LoadK8 args m Q X := by
  rintro ⟨out, batch, ⟨⟩⟩ m Q X ⟨out0, R, hlt8, hout, hm, hQ⟩
  dsimp only [Func.spec, Func.wp, sha256LoadK8]
  have hjnz : ∀ {c n : Word} {t e : Expr Val Cont []},
      (if c < n then wp Γ Q X t m else wp Γ Q X e m) →
      wp Γ Q X (.let_ (Op.mk (.cmp .ult i32 .bool (by decide)) (.var c, .imm n, ()))
        fun (b, ()) => .jnz (.var b) t e) m := by
    intro c n t e h
    sym =>
      fsteps_nogrp
      · tactic => rwa [ite_eq_left ‹_›] at h
      · tactic => rwa [ite_eq_right ‹_›] at h
  rcases batch_lt8_cases hlt8 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    (repeat (apply hjnz; first | rw [ite_eq_left (by decide)] | rw [ite_eq_right (by decide)]);
     exact storeK8BatchK_wp _ hout hm hQ)

private theorem bv32_add_left_comm (a b c : Word) : a + (b + c) = b + (a + c) := by
  rw [← BitVec.add_assoc, BitVec.add_comm a b, BitVec.add_assoc]

private theorem roundDynK_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    (st : State) (kt w : Word)
    (k : Word → Word → Word → Word → Word → Word → Word → Word → Expr Val Cont rs)
    (hk : let st' := round st kt w
      wp Γ Q X (k st'.h0 st'.h1 st'.h2 st'.h3 st'.h4 st'.h5 st'.h6 st'.h7) m) :
    wp Γ Q X (roundDynK st.h0 st.h1 st.h2 st.h3 st.h4 st.h5 st.h6 st.h7 kt w k) m := by
  dsimp only [roundDynK]
  have hrot :
      (2 : Word).toNat % 32 = 2 ∧ (6 : Word).toNat % 32 = 6 ∧
      (11 : Word).toNat % 32 = 11 ∧ (13 : Word).toNat % 32 = 13 ∧
      (22 : Word).toNat % 32 = 22 ∧ (25 : Word).toNat % 32 = 25 :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  sym =>
    fsteps_nogrp
    tactic =>
      simp only [hrot.1, hrot.2.1, hrot.2.2.1, hrot.2.2.2.1, hrot.2.2.2.2.1, hrot.2.2.2.2.2,
        Ch_eq_opt, Maj_eq_opt]
      have ht1 : st.h7 + kt + w + (st.h4.rotateRight 6 ^^^ st.h4.rotateRight 11 ^^^
          st.h4.rotateRight 25) + Ch st.h4 st.h5 st.h6 =
          st.h7 + Sigma1 st.h4 + Ch st.h4 st.h5 st.h6 + kt + w := by
        dsimp only [Sigma1]; simp only [BitVec.add_assoc, bv32_add_left_comm, BitVec.add_comm]
      have ha1 : (st.h7 + Sigma1 st.h4 + Ch st.h4 st.h5 st.h6 + kt + w) +
          (st.h0.rotateRight 2 ^^^ st.h0.rotateRight 13 ^^^ st.h0.rotateRight 22) +
          Maj st.h0 st.h1 st.h2 =
          (st.h7 + Sigma1 st.h4 + Ch st.h4 st.h5 st.h6 + kt + w) +
          (Sigma0 st.h0 + Maj st.h0 st.h1 st.h2) :=
        BitVec.add_assoc _ _ _
      rw [ht1, ha1]
      exact hk

private theorem loadStateK_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {state : BitVec 64} (init : State) {R : Mem 64 → Prop}
    (hm : (array (t := i32) state init.toWords ⋆ R) m)
    {k : Word → Word → Word → Word → Word → Word → Word → Word → Expr Val Cont rs}
    (hk : wp Γ Q X (k init.h0 init.h1 init.h2 init.h3 init.h4 init.h5 init.h6 init.h7) m) :
    wp Γ Q X (loadStateK state k) m := by
  dsimp only [loadStateK]
  refine loadWordK_wp 0 (by simp [State.toWords]) hm ?_
  refine loadWordK_wp 1 (by simp [State.toWords]) hm ?_
  refine loadWordK_wp 2 (by simp [State.toWords]) hm ?_
  refine loadWordK_wp 3 (by simp [State.toWords]) hm ?_
  refine loadWordK_wp 4 (by simp [State.toWords]) hm ?_
  refine loadWordK_wp 5 (by simp [State.toWords]) hm ?_
  refine loadWordK_wp 6 (by simp [State.toWords]) hm ?_
  refine loadWordK_wp 7 (by simp [State.toWords]) hm ?_
  simpa [State.toWords, List.getD] using hk

private theorem addStoreWordK_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {out state : BitVec 64} {outWords : List Word} (init : State) {R : Mem 64 → Prop}
    (idx : Nat) (hi8 : idx < 8) (hout : outWords.length = 8) (v : Word)
    (hm : (array (t := i32) out outWords ⋆ array (t := i32) state init.toWords ⋆ R) m)
    {k : Expr Val Cont rs}
    (hk : ∀ m',
      (array (t := i32) out (outWords.set idx (v + init.toWords.getD idx 0#32)) ⋆
        array (t := i32) state init.toWords ⋆ R) m' → wp Γ Q X k m') :
    wp Γ Q X (addStoreWordK out state idx v k) m := by
  dsimp only [addStoreWordK]
  have hmSt : (array (t := i32) state init.toWords ⋆
      (array (t := i32) out outWords ⋆ R)) m := by fperm hm
  refine loadWordK_wp idx (by simp [State.toWords]; omega) hmSt ?_
  sym =>
    fsteps_nogrp
    tactic =>
      have hmOut : (array (t := i32) out outWords ⋆
          (array (t := i32) state init.toWords ⋆ R)) m := by fperm hm
      exact storeWordK_wp idx (v + init.toWords.getD idx 0#32) (by omega) hmOut fun m' hm' =>
        hk m' (by fperm hm')

private theorem finishStateK_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {out state : BitVec 64} {outWords : List Word} (init fin : State) {R : Mem 64 → Prop}
    (hout : outWords.length = 8)
    (hm : (array (t := i32) out outWords ⋆ array (t := i32) state init.toWords ⋆ R) m)
    {k : Expr Val Cont rs}
    (hk : ∀ m',
      (array (t := i32) out (fin.add init).toWords ⋆
        array (t := i32) state init.toWords ⋆ R) m' → wp Γ Q X k m') :
    wp Γ Q X
      (finishStateK out state fin.h0 fin.h1 fin.h2 fin.h3 fin.h4 fin.h5 fin.h6 fin.h7 k) m := by
  rcases outWords with
    _ | ⟨o0, _ | ⟨o1, _ | ⟨o2, _ | ⟨o3, _ | ⟨o4, _ | ⟨o5, _ | ⟨o6, _ | ⟨o7, _ | _⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    simp at hout
  dsimp only [finishStateK]
  refine addStoreWordK_wp init 0 (by decide) (by rfl) fin.h0 hm fun m1 hm1 => ?_
  refine addStoreWordK_wp init 1 (by decide) (by rfl) fin.h1 hm1 fun m2 hm2 => ?_
  refine addStoreWordK_wp init 2 (by decide) (by rfl) fin.h2 hm2 fun m3 hm3 => ?_
  refine addStoreWordK_wp init 3 (by decide) (by rfl) fin.h3 hm3 fun m4 hm4 => ?_
  refine addStoreWordK_wp init 4 (by decide) (by rfl) fin.h4 hm4 fun m5 hm5 => ?_
  refine addStoreWordK_wp init 5 (by decide) (by rfl) fin.h5 hm5 fun m6 hm6 => ?_
  refine addStoreWordK_wp init 6 (by decide) (by rfl) fin.h6 hm6 fun m7 hm7 => ?_
  refine addStoreWordK_wp init 7 (by decide) (by rfl) fin.h7 hm7 fun m8 hm8 => ?_
  exact hk m8 (by simpa [State.toWords, State.add, List.getD, List.set] using hm8)

/-- Word-array separation-logic contract for `sha256_compress(out, state, block, work)`. -/
@[expose] public def sha256CompressWordSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (out, state, block, work, ()) m Q _ =>
    ∃ (init : State) (out0 rawBlock work0 : List Word) (R : Mem 64 → Prop),
      out0.length = 8 ∧ rawBlock.length = 16 ∧ work0.length = 16 ∧
      (array (t := i32) out out0 ⋆ array (t := i32) state init.toWords ⋆
        array (t := i32) block rawBlock ⋆ array (t := i32) work work0 ⋆ R) m ∧
      ∀ (work' : List Word) (m' : Mem 64),
        work'.length = 16 →
        (array (t := i32) out (compress init (rawBlock.map bswap32)).toWords ⋆
          array (t := i32) state init.toWords ⋆
          array (t := i32) block rawBlock ⋆
          array (t := i32) work work' ⋆ R) m' →
        Q (0#64, ()) m'

/-- Byte-buffer separation-logic contract for `sha256_compress(out, state, block, work)`. -/
@[expose] public def sha256CompressSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (out, state, block, work, ()) m Q _ =>
    ∃ (init : State) (out0 blk work0 : List UInt8) (R : Mem 64 → Prop),
      out0.length = 32 ∧ blk.length = 64 ∧ work0.length = 64 ∧
      (Eq (out0.At out) ⋆ Eq (init.toLEBytes.At state) ⋆
        Eq (blk.At block) ⋆ Eq (work0.At work) ⋆ R) m ∧
      ∀ (work' : List UInt8) (m' : Mem 64),
        work'.length = 64 →
        (Eq ((compressBytes init blk).toLEBytes.At out) ⋆
          Eq (init.toLEBytes.At state) ⋆
          Eq (blk.At block) ⋆ Eq (work'.At work) ⋆ R) m' →
        Q (0#64, ()) m'

@[expose] public def sha256Env : Env
  | "sha256_load_k8", [.bits 64, .bits 32], [] => sha256LoadK8Spec
  | "sha256_compress", [.bits 64, .bits 64, .bits 64, .bits 64], [.bits 64] => sha256CompressSpec
  | _, _, _ => fun _ _ _ _ => False

private theorem stepCall_wp {Γ : Env} {as bs rs : List Ty}
    {Q : Post rs} {X : XPost} {m : Mem 64}
    (f : Sym) (args : Tup (Arg Val) as) {k : Tup Val bs → Expr Val Cont rs}
    (P : Post bs)
    (hcall : Γ f as bs (vals args) m P X)
    (hk : ∀ r m', P r m' → wp Γ Q X (k r) m') :
    wp Γ Q X (.call f (as := as) (bs := bs) args k) m :=
  ⟨P, X, hcall, hk, fun _ _ _ _ hx => hx⟩

private theorem stepLoadK8_wp {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    (hLoadK8 : ∀ args m Q X, sha256LoadK8Spec args m Q X →
      Γ "sha256_load_k8" [i64, i32] [] args m Q X)
    {out state block work : BitVec 64} {outB stW blkW workB : List Word} {R : Mem 64 → Prop}
    (b : Nat) (hb8 : b < 8) (houtB : outB.length = 8)
    (hmB : sha256BufMem out state block work outB stW blkW workB R m)
    {k : Tup Val [] → Expr Val Cont rs}
    (hk : ∀ mK, sha256BufMem out state block work (kBatchWords b) stW blkW workB R mK →
      wp Γ Q X (k ()) mK) :
    wp Γ Q X (.call "sha256_load_k8" (as := [i64, i32]) (bs := [])
      (.var out, .var (BitVec.ofNat 32 b), ()) k) m := by
  have hbn : (BitVec.ofNat 32 b).toNat = b := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  refine stepCall_wp _ _ (fun () mK =>
      sha256BufMem out state block work (kBatchWords b) stW blkW workB R mK) ?_
    (fun () mK hmK => hk mK hmK)
  dsimp only [vals, Arg.val]
  refine hLoadK8 _ m _ X ⟨outB, array (t := i32) state stW ⋆
      array (t := i32) block blkW ⋆ array (t := i32) work workB ⋆ R,
    by rw [hbn]; omega, houtB, by dsimp only [sha256BufMem] at hmB; fperm hmB,
    fun mK hmK => by rw [hbn] at hmK; dsimp only [sha256BufMem]; fperm hmK⟩

public theorem sha256Compress_word_correct (Γ : Env)
    (hLoadK8 : ∀ args m Q X, sha256LoadK8Spec args m Q X →
      Γ "sha256_load_k8" [i64, i32] [] args m Q X) :
    ∀ args m Q X, sha256CompressWordSpec args m Q X → Func.spec Γ sha256Compress args m Q X := by
  rintro ⟨out, state, block, work, ⟨⟩⟩ m Q X
    ⟨init, out0, rawBlock, work0, R, hout, hraw, hwork, hm, hQ⟩
  let M := rawBlock.map bswap32
  dsimp only [Func.spec, Func.wp, sha256Compress]
  have hmSt : (array (t := i32) state init.toWords ⋆
      (array (t := i32) out out0 ⋆ array (t := i32) block rawBlock ⋆
        array (t := i32) work work0 ⋆ R)) m := by fperm hm
  refine loadStateK_wp init hmSt ?_
  generalize hstW : init.toWords = stW at hm
  -- Phase 1 outer loop (@b1, b ∈ {0, 1})
  refine wp_loop_break_group
    (fun (ma, mb, mc, md, me, mf, mg, mh, ()) m1 =>
      State.mk ma mb mc md me mf mg mh = roundsRange M 0 16 init ∧
      ∃ out1 work1 : List Word, out1.length = 8 ∧ work1.length = 16 ∧
        (∀ s < 16, work1.getD s 0#32 = msgWord M s) ∧
        sha256BufMem out state block work out1 stW rawBlock work1 R m1)
    (fun rem1 (a0, b0, c0, d0, e0, f0, g0, h0v, batch1, ()) mB =>
      ∃ b : Nat, b < 2 ∧ rem1 = 2 - b ∧ batch1 = BitVec.ofNat 32 b ∧
        State.mk a0 b0 c0 d0 e0 f0 g0 h0v = roundsRange M 0 (8 * b) init ∧
        ∃ outB workB : List Word, outB.length = 8 ∧ workB.length = 16 ∧
          (∀ s < 8 * b, workB.getD s 0#32 = msgWord M s) ∧
          sha256BufMem out state block work outB stW rawBlock workB R mB)
    ?_ ?_ ?_
  · -- Continuation after @b1: Phase 2 outer loop (@b2, b ∈ {2..7})
    rintro _ ⟨ma, mb, mc, md, me, mf, mg, mh, ⟨⟩⟩ m1
      ⟨hst1, out1, work1, hout1, hwork1, hinv1, hm1⟩
    dsimp only [Blocks.get_here]
    refine wp_loop_break_group
      (fun (fa, fb, fc, fd, fe, ff, fg, fh, ()) m2 =>
        State.mk fa fb fc fd fe ff fg fh = roundsRange M 0 64 init ∧
        ∃ out2 work2 : List Word, out2.length = 8 ∧ work2.length = 16 ∧
          sha256BufMem out state block work out2 stW rawBlock work2 R m2)
      (fun rem2 (a2, b2, c2, d2, e2, f2, g2, h2, batch2, ()) mB =>
        ∃ b : Nat, 2 ≤ b ∧ b < 8 ∧ rem2 = 8 - b ∧ batch2 = BitVec.ofNat 32 b ∧
          State.mk a2 b2 c2 d2 e2 f2 g2 h2 = roundsRange M 0 (8 * b) init ∧
          ∃ outB workB : List Word, outB.length = 8 ∧ workB.length = 16 ∧
            (∀ s, 8 * b - 16 ≤ s → s < 8 * b → workB.getD (s % 16) 0#32 = msgWord M s) ∧
            sha256BufMem out state block work outB stW rawBlock workB R mB)
      ?_ ?_ ?_
    · -- Continuation after @b2: feedforward `finishStateK` + `ret 0`
      rintro _ ⟨fa, fb, fc, fd, fe, ff, fg, fh, ⟨⟩⟩ m2 ⟨hst2, out2, work2, hout2, hwork2, hm2⟩
      dsimp only [Blocks.get_here]
      rw [← hstW] at hm2
      have hmFin : (array (t := i32) out out2 ⋆ array (t := i32) state init.toWords ⋆
          (array (t := i32) block rawBlock ⋆ array (t := i32) work work2 ⋆ R)) m2 := by
        dsimp only [sha256BufMem] at hm2; fperm hm2
      refine finishStateK_wp init ⟨fa, fb, fc, fd, fe, ff, fg, fh⟩ hout2 hmFin fun m3 hm3 => ?_
      rw [hst2, ← compress_eq_roundsRange init (by simp [M, hraw])] at hm3
      sym =>
        fsteps
        tactic => exact hQ work2 m3 hwork2 (by fperm hm3)
    · -- Body of @b2 (`2 ≤ b < 8`)
      rintro B2 L2 rem2 ⟨a2, b2, c2, d2, e2, f2, g2, h2, batch2, ⟨⟩⟩ mB hB2 hL2
        ⟨b, hb2, hb8, hrem2, rfl, hstB, outB, workB, houtB, hworkB, hinvB, hmB⟩
      dsimp only [Blocks.get_here]
      refine stepLoadK8_wp hLoadK8 b hb8 houtB hmB fun mK hmK => ?_
      have hkB : ∃ outK : List Word, outK.length = 8 ∧
          (∀ j < 8, outK.getD j 0#32 = K (8 * b + j)) ∧
          sha256BufMem out state block work outK stW rawBlock workB R mK :=
        ⟨kBatchWords b, kBatchWords_length b, fun _ hj => kBatchWords_getD b hj, hmK⟩
      rcases hkB with ⟨outK, houtK, hKget, hmK⟩
      sym =>
        fsteps_nogrp
        ftactic =>
          rw [shl3_u32_nat b hb8]
          -- Inner loop @in2 (`j ∈ {0..7}`, `t = 8 * b + j ∈ [16, 64)`)
          refine wp_loop_break_group
            (fun (na, nb, nc, nd, ne, nf, ng, nh, ()) mIn =>
              State.mk na nb nc nd ne nf ng nh = roundsRange M 0 (8 * (b + 1)) init ∧
              ∃ workIn : List Word, workIn.length = 16 ∧
                (∀ s, 8 * (b + 1) - 16 ≤ s → s < 8 * (b + 1) →
                  workIn.getD (s % 16) 0#32 = msgWord M s) ∧
                sha256BufMem out state block work outK stW rawBlock workIn R mIn)
            (fun remJ (ca, cb, cc, cd, ce, cf, cg, ch, jv, ()) mJ =>
              ∃ jn : Nat, jn < 8 ∧ remJ = 8 - jn ∧ jv = BitVec.ofNat 32 jn ∧
                State.mk ca cb cc cd ce cf cg ch = roundsRange M 0 (8 * b + jn) init ∧
                ∃ workJ : List Word, workJ.length = 16 ∧
                  (∀ s, 8 * b + jn - 16 ≤ s → s < 8 * b + jn →
                    workJ.getD (s % 16) 0#32 = msgWord M s) ∧
                  sha256BufMem out state block work outK stW rawBlock workJ R mJ)
            ?_ ?_ ?_
          · -- After @in2: advance `batch2`
            rintro _ ⟨na, nb, nc, nd, ne, nf, ng, nh, ⟨⟩⟩ mIn ⟨hstIn, workIn, hworkIn, hinvIn, hmIn⟩
            dsimp only [Blocks.get_here]
            sym =>
              fsteps
              · tactic =>
                  change (b + 1) % 2 ^ 32 < 8 at hc
                  rw [add_u32_nat b (c := 1) 1 (by omega)]
                  exact hL2 (8 - (b + 1)) _ mIn (by omega)
                    ⟨b + 1, by omega, by omega, rfl, rfl, hstIn, outK, workIn,
                      houtK, hworkIn, hinvIn, hmIn⟩
              · tactic =>
                  change ¬ (b + 1) % 2 ^ 32 < 8 at hc
                  have hb1eq : b + 1 = 8 := by omega
                  rw [hb1eq] at hstIn
                  exact ⟨hstIn, outK, workIn, houtK, hworkIn, hmIn⟩
          · -- Body of @in2 (`jn < 8`, round `t = 8 * b + jn`)
            rintro BI2 LI2 remJ ⟨ca, cb, cc, cd, ce, cf, cg, ch, jv, ⟨⟩⟩ mJ hBI2 hLI2
              ⟨jn, hjn8, hremJ, rfl, hstJ, workJ, hworkJ, hinvJ, hmJ⟩
            dsimp only [Blocks.get_here, sha256BufMem] at hmJ ⊢
            let t := 8 * b + jn
            have htAdd : BitVec.ofNat 32 (8 * b) + BitVec.ofNat 32 jn = BitVec.ofNat 32 t :=
              (BitVec.ofNat_add (8 * b) jn).symm
            have hstNext : round ⟨ca, cb, cc, cd, ce, cf, cg, ch⟩ (K t) (msgWord M t) =
                roundsRange M 0 (t + 1) init := by
              rw [roundsRange_add M 0 t 1 init, Nat.zero_add, ← hstJ, roundsRange, roundsRange]
            have hinvNext : ∀ s, t + 1 - 16 ≤ s → s < t + 1 →
                (workJ.set (t % 16) (msgWord M t)).getD (s % 16) 0#32 = msgWord M s := by
              intro s _ _
              by_cases hst : s = t
              · subst hst; rw [list_getD_set_eq (by omega)]
              · rw [list_getD_set_ne (by omega)]; exact hinvJ s (by omega) (by omega)
            have hwEq : workJ.getD (t % 16) 0#32 + workJ.getD ((t + 9) % 16) 0#32 +
                (((workJ.getD ((t + 1) % 16) 0#32).rotateRight 7 ^^^
                  (workJ.getD ((t + 1) % 16) 0#32).rotateRight 18) ^^^
                  (workJ.getD ((t + 1) % 16) 0#32 >>> 3)) +
                (((workJ.getD ((t + 14) % 16) 0#32).rotateRight 17 ^^^
                  (workJ.getD ((t + 14) % 16) 0#32).rotateRight 19) ^^^
                  (workJ.getD ((t + 14) % 16) 0#32 >>> 10)) = msgWord M t := by
              rw [show (t + 9) % 16 = (t - 7) % 16 by omega,
                show (t + 1) % 16 = (t - 15) % 16 by omega,
                show (t + 14) % 16 = (t - 2) % 16 by omega,
                show t % 16 = (t - 16) % 16 by omega,
                hinvJ (t - 16) (by omega) (by omega), hinvJ (t - 7) (by omega) (by omega),
                hinvJ (t - 15) (by omega) (by omega), hinvJ (t - 2) (by omega) (by omega)]
              conv => rhs; rw [msgWord]
              simp only [show ¬ t < 16 by omega, ↓reduceIte, schedStep, sigma0, sigma1,
                BitVec.add_assoc, bv32_add_left_comm, BitVec.add_comm]
            have hrotNorm :
                (7 : Word).toNat % 32 = 7 ∧ (17 : Word).toNat % 32 = 17 ∧
                (18 : Word).toNat % 32 = 18 ∧ (19 : Word).toNat % 32 = 19 ∧
                (OfNat.ofNat 3 : Nat) = 3 ∧ (OfNat.ofNat 10 : Nat) = 10 :=
              ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
            generalize hRk : @roundDynK Val Cont [] = rk
            sym =>
              fsteps_nogrp
              ftactic =>
                rename_i mJ' pk hpk _ hmJ'
                subst hpk; clear hRk rk
                simp only [← list_getD_eq_getElem (d := 0#32)] at hmJ' ⊢
                simp only [htAdd, u32_toNat_lt jn (by omega), hKget jn hjn8,
                  u32_idx0_mod16 t (by omega),
                  u32_idx_mod16 t 9 9#32 (by omega),
                  u32_idx_mod16 t 1 1#32 (by omega),
                  u32_idx_mod16 t 14 14#32 (by omega),
                  hrotNorm.1, hrotNorm.2.1, hrotNorm.2.2.1, hrotNorm.2.2.2.1,
                  hrotNorm.2.2.2.2.1, hrotNorm.2.2.2.2.2, hwEq] at hmJ' ⊢
                refine roundDynK_wp ⟨ca, cb, cc, cd, ce, cf, cg, ch⟩ (K t) (msgWord M t) _ ?_
                dsimp only
              fsteps
              · tactic =>
                  change (jn + 1) % 2 ^ 32 < 8 at hc
                  rw [add_u32_nat jn (c := 1) 1 (by omega)]
                  exact hLI2 (8 - (jn + 1)) _ _ (by omega)
                    ⟨jn + 1, by omega, rfl, rfl, by simpa [t, Nat.add_assoc] using hstNext,
                      workJ.set (t % 16) (msgWord M t), by simp [hworkJ],
                      by simpa [t, Nat.add_assoc] using hinvNext, by fperm⟩
              · tactic =>
                  change ¬ (jn + 1) % 2 ^ 32 < 8 at hc
                  have htEnd : t + 1 = 8 * (b + 1) := by omega
                  rw [htEnd] at hstNext hinvNext
                  exact ⟨hstNext, workJ.set (t % 16) (msgWord M t),
                    by simp [hworkJ], hinvNext, by fperm⟩
          · -- Entry of @in2 (`jn = 0`)
            intro _ LI2 _ hLI2; sym => fsteps; tactic =>
              exact hLI2 8 _ mK ⟨0, by decide, rfl, rfl, by simpa using hstB,
                workB, hworkB, by simpa using hinvB, hmK⟩
    · -- Entry of @b2 (`b = 2`)
      intro _ L2 _ hL2; sym => fsteps; tactic =>
        exact hL2 6 _ m1 ⟨2, by decide, by decide, rfl, rfl, hst1, out1, work1,
          hout1, hwork1, fun s _ hs2 => by rw [Nat.mod_eq_of_lt hs2]; exact hinv1 s hs2, hm1⟩
  · -- Body of @b1 (`b ∈ {0, 1}`)
    rintro B1 L1 rem1 ⟨a0, b0, c0, d0, e0, f0, g0, h0v, batch1, ⟨⟩⟩ mB hB1 hL1
      ⟨b, hb2, hrem1, rfl, hstB, outB, workB, houtB, hworkB, hinvB, hmB⟩
    dsimp only [Blocks.get_here]
    refine stepLoadK8_wp hLoadK8 b (by omega) houtB hmB fun mK hmK => ?_
    have hkB : ∃ outK : List Word, outK.length = 8 ∧
        (∀ j < 8, outK.getD j 0#32 = K (8 * b + j)) ∧
        sha256BufMem out state block work outK stW rawBlock workB R mK :=
      ⟨kBatchWords b, kBatchWords_length b, fun _ hj => kBatchWords_getD b hj, hmK⟩
    rcases hkB with ⟨outK, houtK, hKget, hmK⟩
    sym =>
      fsteps_nogrp
      ftactic =>
        rw [shl3_u32_nat b (by omega)]
        -- Inner loop @in1 (`j ∈ {0..7}`, `t = 8 * b + j < 16`)
        refine wp_loop_break_group
          (fun (na, nb, nc, nd, ne, nf, ng, nh, ()) mIn =>
            State.mk na nb nc nd ne nf ng nh = roundsRange M 0 (8 * (b + 1)) init ∧
            ∃ workIn : List Word, workIn.length = 16 ∧
              (∀ s < 8 * (b + 1), workIn.getD s 0#32 = msgWord M s) ∧
              sha256BufMem out state block work outK stW rawBlock workIn R mIn)
          (fun remJ (ca, cb, cc, cd, ce, cf, cg, ch, jv, ()) mJ =>
            ∃ jn : Nat, jn < 8 ∧ remJ = 8 - jn ∧ jv = BitVec.ofNat 32 jn ∧
              State.mk ca cb cc cd ce cf cg ch = roundsRange M 0 (8 * b + jn) init ∧
              ∃ workJ : List Word, workJ.length = 16 ∧
                (∀ s < 8 * b + jn, workJ.getD s 0#32 = msgWord M s) ∧
                sha256BufMem out state block work outK stW rawBlock workJ R mJ)
          ?_ ?_ ?_
        · -- After @in1: advance `batch1`
          rintro _ ⟨na, nb, nc, nd, ne, nf, ng, nh, ⟨⟩⟩ mIn ⟨hstIn, workIn, hworkIn, hinvIn, hmIn⟩
          dsimp only [Blocks.get_here]
          sym =>
            fsteps
            · tactic =>
                change (b + 1) % 2 ^ 32 < 2 at hc
                rw [add_u32_nat b (c := 1) 1 (by omega)]
                exact hL1 (2 - (b + 1)) _ mIn (by omega)
                  ⟨b + 1, by omega, rfl, rfl, hstIn, outK, workIn,
                    houtK, hworkIn, hinvIn, hmIn⟩
            · tactic =>
                change ¬ (b + 1) % 2 ^ 32 < 2 at hc
                have hb1eq : b + 1 = 2 := by omega
                rw [hb1eq] at hstIn hinvIn
                exact ⟨hstIn, outK, workIn, houtK, hworkIn, hinvIn, hmIn⟩
        · -- Body of @in1 (`jn < 8`, `t = 8 * b + jn < 16`)
          rintro BI1 LI1 remJ ⟨ca, cb, cc, cd, ce, cf, cg, ch, jv, ⟨⟩⟩ mJ hBI1 hLI1
            ⟨jn, hjn8, hremJ, rfl, hstJ, workJ, hworkJ, hinvJ, hmJ⟩
          dsimp only [Blocks.get_here, sha256BufMem] at hmJ ⊢
          let t := 8 * b + jn
          have htAdd : BitVec.ofNat 32 (8 * b) + BitVec.ofNat 32 jn = BitVec.ofNat 32 t :=
            (BitVec.ofNat_add (8 * b) jn).symm
          have htLt1 : (BitVec.ofNat 32 (8 * b) + BitVec.ofNat 32 jn).toNat < rawBlock.length := by
            rw [htAdd, u32_toNat_lt t (by omega), hraw]; omega
          have htLt2 : (BitVec.ofNat 32 (8 * b) + BitVec.ofNat 32 jn).toNat < workJ.length := by
            rw [htAdd, u32_toNat_lt t (by omega), hworkJ]; omega
          have hstNext : round ⟨ca, cb, cc, cd, ce, cf, cg, ch⟩ (K t) (msgWord M t) =
              roundsRange M 0 (t + 1) init := by
            rw [roundsRange_add M 0 t 1 init, Nat.zero_add, ← hstJ, roundsRange, roundsRange]
          have hinvNext : ∀ s < t + 1, (workJ.set t (msgWord M t)).getD s 0#32 = msgWord M s := by
            intro s _
            by_cases hst : s = t
            · subst hst; rw [list_getD_set_eq (by omega)]
            · rw [list_getD_set_ne (Ne.symm hst)]; exact hinvJ s (by omega)
          have hrawElem : bswap32 (rawBlock.getD t 0#32) = msgWord M t := by
            rw [getD_map_bswap32 rawBlock (by omega)]
            dsimp only [M]; rw [msgWord]; simp [show t < 16 by omega]
          generalize hRk : @roundDynK Val Cont [] = rk
          sym =>
            fsteps_nogrp
            ftactic => apply wp_let_bswap32
            fsteps_nogrp
            ftactic =>
              rename_i mJ' pk hpk _ hmJ'
              subst hpk; clear hRk rk
              dsimp only at hmJ' ⊢
              simp only [← list_getD_eq_getElem (d := 0#32)] at hmJ' ⊢
              simp only [htAdd, u32_toNat_lt jn (by omega), u32_toNat_lt t (by omega),
                hKget jn hjn8, hrawElem] at hmJ' ⊢
              refine roundDynK_wp ⟨ca, cb, cc, cd, ce, cf, cg, ch⟩ (K t) (msgWord M t) _ ?_
              dsimp only
            fsteps
            · tactic =>
                change (jn + 1) % 2 ^ 32 < 8 at hc
                rw [add_u32_nat jn (c := 1) 1 (by omega)]
                exact hLI1 (8 - (jn + 1)) _ _ (by omega)
                  ⟨jn + 1, by omega, rfl, rfl, by simpa [t, Nat.add_assoc] using hstNext,
                    workJ.set t (msgWord M t), by simp [hworkJ],
                    by simpa [t, Nat.add_assoc] using hinvNext, by fperm⟩
            · tactic =>
                change ¬ (jn + 1) % 2 ^ 32 < 8 at hc
                have htEnd : t + 1 = 8 * (b + 1) := by omega
                rw [htEnd] at hstNext hinvNext
                exact ⟨hstNext, workJ.set t (msgWord M t),
                  by simp [hworkJ], hinvNext, by fperm⟩
        · -- Entry of @in1 (`jn = 0`)
          intro _ LI1 _ hLI1; sym => fsteps; tactic =>
            exact hLI1 8 _ mK ⟨0, by decide, rfl, rfl, by simpa using hstB,
              workB, hworkB, by simpa using hinvB, hmK⟩
  · -- Entry of @b1 (`b = 0`)
    intro _ L1 _ hL1; sym => fsteps; tactic =>
      exact hL1 2 _ m ⟨0, by decide, rfl, rfl, rfl, out0, work0, hout, hwork,
        fun _ h => absurd h (by omega), hm⟩

public theorem sha256Compress_correct (Γ : Env)
    (hLoadK8 : ∀ args m Q X, sha256LoadK8Spec args m Q X →
      Γ "sha256_load_k8" [i64, i32] [] args m Q X) :
    ∀ args m Q X, sha256CompressSpec args m Q X → Func.spec Γ sha256Compress args m Q X := by
  rintro ⟨out, state, block, work, ⟨⟩⟩ m Q X ⟨init, out0, blk, work0, R, hout, hblk, hwork, hm, hQ⟩
  refine sha256Compress_word_correct Γ hLoadK8 (out, state, block, work, ()) m Q X
    ⟨init, leBytesToWords out0, leBytesToWords blk, leBytesToWords work0, R,
      leBytesToWords_length hout, leBytesToWords_length hblk, leBytesToWords_length hwork,
      sha256_bytes_to_bufMem hout hblk hwork hm, fun work' m' hw' hm' => ?_⟩
  have hcompEq : compress init ((leBytesToWords blk).map bswap32) = compressBytes init blk := by
    unfold compressBytes; rw [beBytesToWords_eq_map_bswap32]
  have hStEq : Eq (init.toLEBytes.At state) = array (t := i32) state init.toWords := by
    dsimp only [State.toLEBytes]
    exact (array32_eq_flatMap_At state init.toWords (by simp [State.toWords])).symm
  rw [hcompEq, array32_eq_flatMap_At out _ (by simp [State.toWords]), ← hStEq,
    ← eq_At_eq_array32_leBytesToWords block (k := 16) (by decide) hblk,
    array32_eq_flatMap_At work work' (by rw [hw']; decide)] at hm'
  have hwBytesLen : (work'.flatMap wordToLEBytes).length = 64 := by
    rw [← bytesOf_i32_eq_flatMap_wordToLEBytes, bytesOf_length, hw']; rfl
  exact hQ (work'.flatMap wordToLEBytes) m' hwBytesLen hm'

/-! ## 4. `Func.Wf`, `ModuleOk`, & Official NIST FIPS 180-4 Corollaries -/

public theorem sha256LoadK8_wf : sha256LoadK8.Wf := by
  t_wf_reify

public theorem sha256Compress_wf : sha256Compress.Wf := by
  t_wf_reify

private theorem sha256Mod_checkAcyclic : sha256Mod.checkAcyclic = true := by
  t_kernel_rfl

public theorem sha256_moduleOk : ModuleOk sha256Env sha256Mod :=
  Module.moduleOk_of_checkAcyclic sha256Mod_checkAcyclic
    (fun fn hmem => by
      simp only [sha256Mod, List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl
      · exact sha256LoadK8_wf
      · exact sha256Compress_wf)
    (fun fn hmem => by
      simp only [sha256Mod, List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl
      · exact sha256LoadK8_correct sha256Env
      · exact sha256Compress_correct sha256Env (fun _ _ _ _ h => h))

/-- Non-vacuous NIST FIPS 180-4 empty-message (`""`) verification corollary. -/
public theorem sha256Compress_nist_empty (out state block work : BitVec 64)
    (out0 work0 : List UInt8) (R : Mem 64 → Prop) (m : Mem 64)
    (hout : out0.length = 32) (hwork : work0.length = 64)
    (hm : (Eq (out0.At out) ⋆ Eq (H0.toLEBytes.At state) ⋆
      Eq (vecEmptyBlock0.At block) ⋆ Eq (work0.At work) ⋆ R) m) :
    Func.spec sha256Env sha256Compress (out, state, block, work, ()) m
      (fun (rc, ()) m' => rc = 0#64 ∧ ∃ (res : State) (work' : List UInt8),
        res.toBEBytes = vecEmptyExpected ∧ work'.length = 64 ∧
        (Eq (res.toLEBytes.At out) ⋆ Eq (H0.toLEBytes.At state) ⋆
          Eq (vecEmptyBlock0.At block) ⋆ Eq (work'.At work) ⋆ R) m')
      (fun _ _ _ _ => False) :=
  sha256Compress_correct sha256Env (fun _ _ _ _ h => h) (out, state, block, work, ()) m _ _
    ⟨H0, out0, vecEmptyBlock0, work0, R, hout, rfl, hwork, hm,
      fun work' _ hw' hm' => ⟨rfl, compressBytes H0 vecEmptyBlock0, work',
        nist_vector_empty_compress, hw', hm'⟩⟩

/-- Non-vacuous NIST FIPS 180-4 `"abc"` verification corollary. -/
public theorem sha256Compress_nist_abc (out state block work : BitVec 64)
    (out0 work0 : List UInt8) (R : Mem 64 → Prop) (m : Mem 64)
    (hout : out0.length = 32) (hwork : work0.length = 64)
    (hm : (Eq (out0.At out) ⋆ Eq (H0.toLEBytes.At state) ⋆
      Eq (vecAbcBlock0.At block) ⋆ Eq (work0.At work) ⋆ R) m) :
    Func.spec sha256Env sha256Compress (out, state, block, work, ()) m
      (fun (rc, ()) m' => rc = 0#64 ∧ ∃ (res : State) (work' : List UInt8),
        res.toBEBytes = vecAbcExpected ∧ work'.length = 64 ∧
        (Eq (res.toLEBytes.At out) ⋆ Eq (H0.toLEBytes.At state) ⋆
          Eq (vecAbcBlock0.At block) ⋆ Eq (work'.At work) ⋆ R) m')
      (fun _ _ _ _ => False) :=
  sha256Compress_correct sha256Env (fun _ _ _ _ h => h) (out, state, block, work, ()) m _ _
    ⟨H0, out0, vecAbcBlock0, work0, R, hout, rfl, hwork, hm,
      fun work' _ hw' hm' => ⟨rfl, compressBytes H0 vecAbcBlock0, work',
        nist_vector_abc_compress, hw', hm'⟩⟩

/-- Non-vacuous 2-block NIST FIPS 180-4 448-bit verification corollary (`block 0` → `block 1`). -/
public theorem sha256Compress_nist_448_step1 (out state block work : BitVec 64)
    (out0 work0 : List UInt8) (R : Mem 64 → Prop) (m : Mem 64)
    (hout : out0.length = 32) (hwork : work0.length = 64)
    (hm : (Eq (out0.At out) ⋆ Eq ((compressBytes H0 vec448Block0).toLEBytes.At state) ⋆
      Eq (vec448Block1.At block) ⋆ Eq (work0.At work) ⋆ R) m) :
    Func.spec sha256Env sha256Compress (out, state, block, work, ()) m
      (fun (rc, ()) m' => rc = 0#64 ∧ ∃ (res : State) (work' : List UInt8),
        res.toBEBytes = vec448Expected ∧ work'.length = 64 ∧
        (Eq (res.toLEBytes.At out) ⋆ Eq ((compressBytes H0 vec448Block0).toLEBytes.At state) ⋆
          Eq (vec448Block1.At block) ⋆ Eq (work'.At work) ⋆ R) m')
      (fun _ _ _ _ => False) :=
  sha256Compress_correct sha256Env (fun _ _ _ _ h => h) (out, state, block, work, ()) m _ _
    ⟨compressBytes H0 vec448Block0, out0, vec448Block1, work0, R, hout, rfl, hwork, hm,
      fun work' _ hw' hm' =>
        ⟨rfl, compressBytes (compressBytes H0 vec448Block0) vec448Block1, work',
          nist_vector_448_compress, hw', hm'⟩⟩

/-! ## 5. SmoothCT DOIT Constant-Time (`Func.IsCT`) & 2-Run Trace Noninterference -/

public theorem sha256LoadK8_doitSafe : funcIsDoitSafe sha256LoadK8 = true := by
  t_kernel_rfl

public theorem sha256Compress_doitSafe : funcIsDoitSafe sha256Compress = true := by
  t_kernel_rfl

/-- Public inputs to `sha256_compress`: the four buffer base addresses. -/
public structure Sha256Pub where
  out : BitVec 64
  state : BitVec 64
  block : BitVec 64
  work : BitVec 64
  deriving DecidableEq, Repr

/-- Secret inputs to `sha256_compress`: chaining hash state `init`, 64-byte message block `blk`,
stale scratch contents `out0`/`work0`, and initial heap `m` (with frame `R`). -/
public structure Sha256Sec where
  init : State
  blk : List UInt8
  out0 : List UInt8
  work0 : List UInt8
  m : Mem 64
  R : Mem 64 → Prop

public def sha256CtValid (pub : Sha256Pub) (sec : Sha256Sec) : Prop :=
  sec.out0.length = 32 ∧ sec.blk.length = 64 ∧ sec.work0.length = 64 ∧
  (Eq (sec.out0.At pub.out) ⋆ Eq (sec.init.toLEBytes.At pub.state) ⋆
    Eq (sec.blk.At pub.block) ⋆ Eq (sec.work0.At pub.work) ⋆ sec.R) sec.m

private def loadWordLeak (base : BitVec 64) (idx : Nat) : LeakTrace :=
  [.load i32 (base + BitVec.ofNat 64 (4 * idx))]

private def storeWordLeak (base : BitVec 64) (idx : Nat) : LeakTrace :=
  [.store i32 (base + BitVec.ofNat 64 (4 * idx))]

private def loadK8TreeBranches (b : Nat) : LeakTrace :=
  if b < 4 then
    if b < 2 then [.branch true, .branch true, .branch (decide (b < 1))]
    else [.branch true, .branch false, .branch (decide (b < 3))]
  else
    if b < 6 then [.branch false, .branch true, .branch (decide (b < 5))]
    else [.branch false, .branch false, .branch (decide (b < 7))]

private def loadK8Leak (out : BitVec 64) (b : Nat) : LeakTrace :=
  loadK8TreeBranches b ++ (List.range 8).flatMap (storeWordLeak out)

private def loadStateLeak (state : BitVec 64) : LeakTrace :=
  (List.range 8).flatMap (loadWordLeak state)

private def finishStateLeak (out state : BitVec 64) : LeakTrace :=
  (List.range 8).flatMap fun idx => loadWordLeak state idx ++ storeWordLeak out idx

private def in1IterLeak (out block work : BitVec 64) (b j : Nat) : LeakTrace :=
  let t := 8 * b + j
  loadWordLeak out j ++ loadWordLeak block t ++ storeWordLeak work t ++
    [.branch (decide (j + 1 < 8))]

private def in1RangeLeak (out block work : BitVec 64) (b : Nat) : Nat → Nat → LeakTrace
  | _, 0 => []
  | j, n + 1 => in1IterLeak out block work b j ++ in1RangeLeak out block work b (j + 1) n

private def b1RangeLeak (out block work : BitVec 64) : Nat → Nat → LeakTrace
  | _, 0 => []
  | b, n + 1 => [.call "sha256_load_k8"] ++ loadK8Leak out b ++
      in1RangeLeak out block work b 0 8 ++ [.branch (decide (b + 1 < 2))] ++
      b1RangeLeak out block work (b + 1) n

private def in2IterLeak (out work : BitVec 64) (b j : Nat) : LeakTrace :=
  let t := 8 * b + j
  loadWordLeak out j ++ loadWordLeak work (t % 16) ++ loadWordLeak work ((t + 9) % 16) ++
    loadWordLeak work ((t + 1) % 16) ++ loadWordLeak work ((t + 14) % 16) ++
    storeWordLeak work (t % 16) ++ [.branch (decide (j + 1 < 8))]

private def in2RangeLeak (out work : BitVec 64) (b : Nat) : Nat → Nat → LeakTrace
  | _, 0 => []
  | j, n + 1 => in2IterLeak out work b j ++ in2RangeLeak out work b (j + 1) n

private def b2RangeLeak (out work : BitVec 64) : Nat → Nat → LeakTrace
  | _, 0 => []
  | b, n + 1 => [.call "sha256_load_k8"] ++ loadK8Leak out b ++
      in2RangeLeak out work b 0 8 ++ [.branch (decide (b + 1 < 8))] ++
      b2RangeLeak out work (b + 1) n

/-- Deterministic public leakage trace of `sha256_compress`, 100% independent of `Sha256Sec`. -/
public def sha256PubLeak (pub : Sha256Pub) : LeakTrace :=
  loadStateLeak pub.state ++
    b1RangeLeak pub.out pub.block pub.work 0 2 ++
    b2RangeLeak pub.out pub.work 2 6 ++
    finishStateLeak pub.out pub.state

/-- Constant-time verification environment specifying `sha256_load_k8`. -/
public def sha256CtEnv : WpEnvG LeakTrace where
  call
    | "sha256_load_k8", [.bits 64, .bits 32], [] => fun (out, batch, ()) m tr Q _ =>
        ∃ (out0 : List Word) (R : Mem 64 → Prop),
          batch.toNat < 8 ∧ out0.length = 8 ∧
          (array (t := i32) out out0 ⋆ R) m ∧
          ∀ (out' : List Word) (m' : Mem 64),
            out'.length = 8 →
            (array (t := i32) out out' ⋆ R) m' →
            Q () m' (tr ++ loadK8Leak out batch.toNat)
    | _, _, _ => fun _ _ _ _ _ => False

private theorem loadWordK_ct {Γ : WpEnvG LeakTrace} {rs : List Ty}
    {Q : PostG LeakTrace rs} {X : XPostG LeakTrace} {m : Mem 64} {tr : LeakTrace}
    {base : BitVec 64} {xs : List Word} {R : Mem 64 → Prop} (idx : Nat)
    (hi : idx < xs.length) (hm : (array (t := i32) base xs ⋆ R) m)
    {k : Word → Expr Val (ContG LeakTrace) rs}
    (hk : ∀ v, wpGen ObsSem.ct Γ Q X (k v) m (tr ++ loadWordLeak base idx)) :
    wpGen ObsSem.ct Γ Q X (loadWordK base idx k) m tr := by
  dsimp only [loadWordK]; t_ct_unfold
  exact ⟨xs[idx], loadVal_array (t := i32) (by decide) hi hm, hk _⟩

private theorem storeWordK_ct {Γ : WpEnvG LeakTrace} {rs : List Ty}
    {Q : PostG LeakTrace rs} {X : XPostG LeakTrace} {m : Mem 64} {tr : LeakTrace}
    {base : BitVec 64} {xs : List Word} {R : Mem 64 → Prop} (idx : Nat) (v : Word)
    (hi : idx < xs.length) (hm : (array (t := i32) base xs ⋆ R) m)
    {k : Expr Val (ContG LeakTrace) rs}
    (hk : ∀ m', (array (t := i32) base (xs.set idx v) ⋆ R) m' →
      wpGen ObsSem.ct Γ Q X k m' (tr ++ storeWordLeak base idx)) :
    wpGen ObsSem.ct Γ Q X (storeWordK base idx v k) m tr := by
  dsimp only [storeWordK]; t_ct_unfold
  obtain ⟨hok, hm'⟩ := store_array (t := i32) v (by decide) hi hm
  exact ⟨hok, hk _ hm'⟩

private theorem stepLet_ct {Γ : WpEnvG LeakTrace} {r₀ : Ty} {lrs rs : List Ty}
    {Q : PostG LeakTrace rs} {X : XPostG LeakTrace} {m : Mem 64} {tr : LeakTrace}
    (op : Op Val (r₀ :: lrs)) {k : Tup Val (r₀ :: lrs) → Expr Val (ContG LeakTrace) rs}
    {r : Tup Val (r₀ :: lrs)} (hdoit : OpCode.isDoitSafe op.code = true)
    (hwp : op.wp (fun v => v = r)) (hk : wpGen ObsSem.ct Γ Q X (k r) m tr) :
    wpGen ObsSem.ct Γ Q X (.let_ op k) m tr := by
  rw [wpGen_ct_let]
  exact OpCode.wp_mono op.code (vals op.args) (fun v (hv : v = r) => hv ▸ ⟨hdoit, hk⟩) hwp

private theorem storeK8BatchK_ct {Γ : WpEnvG LeakTrace} {Q : PostG LeakTrace []}
    {X : XPostG LeakTrace} {m : Mem 64} {tr : LeakTrace}
    {out : BitVec 64} {outWords : List Word} {R : Mem 64 → Prop} (b : Nat)
    (hout : outWords.length = 8) (hm : (array (t := i32) out outWords ⋆ R) m)
    (hQ : ∀ (out' : List Word) (m' : Mem 64),
      out'.length = 8 → (array (t := i32) out out' ⋆ R) m' →
      Q () m' (tr ++ (List.range 8).flatMap (storeWordLeak out))) :
    wpGen ObsSem.ct Γ Q X (storeK8BatchK out b) m tr := by
  dsimp only [storeK8BatchK, storeImmWordK]
  refine stepLet_ct _ rfl rfl (storeWordK_ct 0 _ (by omega) hm fun m1 hm1 => ?_)
  refine stepLet_ct _ rfl rfl (storeWordK_ct 1 _ (by simp [hout]) hm1 fun m2 hm2 => ?_)
  refine stepLet_ct _ rfl rfl (storeWordK_ct 2 _ (by simp [hout]) hm2 fun m3 hm3 => ?_)
  refine stepLet_ct _ rfl rfl (storeWordK_ct 3 _ (by simp [hout]) hm3 fun m4 hm4 => ?_)
  refine stepLet_ct _ rfl rfl (storeWordK_ct 4 _ (by simp [hout]) hm4 fun m5 hm5 => ?_)
  refine stepLet_ct _ rfl rfl (storeWordK_ct 5 _ (by simp [hout]) hm5 fun m6 hm6 => ?_)
  refine stepLet_ct _ rfl rfl (storeWordK_ct 6 _ (by simp [hout]) hm6 fun m7 hm7 => ?_)
  refine stepLet_ct _ rfl rfl (storeWordK_ct 7 _ (by simp [hout]) hm7 fun m8 hm8 => ?_)
  t_ct_unfold
  simpa [List.range_succ, List.append_assoc] using hQ _ m8 (by simp [hout]) hm8

/-- `sha256LoadK8` satisfies its DOIT constant-time contract in `sha256CtEnv`. -/
public theorem sha256LoadK8_ct_sound (Γ : WpEnvG LeakTrace) :
    ∀ args m tr Q X,
      sha256CtEnv.call "sha256_load_k8" [i64, i32] [] args m tr Q X →
      sha256LoadK8.wpGen ObsSem.ct Γ args m tr Q X := by
  rintro ⟨out, batch, ⟨⟩⟩ m tr Q X ⟨out0, R, hlt8, hout, hm, hQ⟩
  dsimp only [Func.wpGen, sha256LoadK8]
  have hjnz : ∀ {c n : Word} {t e : Expr Val (ContG LeakTrace) []} {tr' : LeakTrace},
      (if c.ult n then wpGen ObsSem.ct Γ Q X t m (tr' ++ [.branch true])
       else wpGen ObsSem.ct Γ Q X e m (tr' ++ [.branch false])) →
      wpGen ObsSem.ct Γ Q X
        (.let_ (Op.mk (.cmp .ult i32 .bool (by decide)) (.var c, .imm n, ()))
          fun (b, ()) => .jnz (.var b) t e) m tr' := by
    intro c n t e tr' h; t_ct_unfold; dsimp only [CmpOp.evalBits]
    cases hc : c.ult n <;> simp [hc] at h ⊢ <;> exact h
  rcases batch_lt8_cases hlt8 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    (repeat (apply hjnz; first | rw [ite_eq_left (by decide)] | rw [ite_eq_right (by decide)]);
     refine storeK8BatchK_ct _ hout hm fun out' m' ho' hm' => ?_;
     simpa [loadK8Leak, loadK8TreeBranches, List.append_assoc] using hQ out' m' ho' hm')

private theorem roundDynK_ct {Γ : WpEnvG LeakTrace} {rs : List Ty}
    {Q : PostG LeakTrace rs} {X : XPostG LeakTrace} {m : Mem 64} {tr : LeakTrace}
    (a b c d e f g h kt w : Word)
    (k : Word → Word → Word → Word → Word → Word → Word → Word →
      Expr Val (ContG LeakTrace) rs)
    (hk : ∀ a' b' c' d' e' f' g' h', wpGen ObsSem.ct Γ Q X (k a' b' c' d' e' f' g' h') m tr) :
    wpGen ObsSem.ct Γ Q X (roundDynK a b c d e f g h kt w k) m tr := by
  dsimp only [roundDynK]; t_ct_unfold; exact hk _ _ _ _ _ _ _ _

private theorem loadStateK_ct {Γ : WpEnvG LeakTrace} {rs : List Ty}
    {Q : PostG LeakTrace rs} {X : XPostG LeakTrace}
    {m : Mem 64} {tr : LeakTrace} {state : BitVec 64} {stWords : List Word}
    {R : Mem 64 → Prop} (hst : stWords.length = 8)
    (hm : (array (t := i32) state stWords ⋆ R) m)
    {k : Word → Word → Word → Word → Word → Word → Word → Word →
      Expr Val (ContG LeakTrace) rs}
    (hk : ∀ h0 h1 h2 h3 h4 h5 h6 h7,
      wpGen ObsSem.ct Γ Q X (k h0 h1 h2 h3 h4 h5 h6 h7) m (tr ++ loadStateLeak state)) :
    wpGen ObsSem.ct Γ Q X (loadStateK state k) m tr := by
  dsimp only [loadStateK]
  refine loadWordK_ct 0 (by omega) hm fun h0 => ?_
  refine loadWordK_ct 1 (by omega) hm fun h1 => ?_
  refine loadWordK_ct 2 (by omega) hm fun h2 => ?_
  refine loadWordK_ct 3 (by omega) hm fun h3 => ?_
  refine loadWordK_ct 4 (by omega) hm fun h4 => ?_
  refine loadWordK_ct 5 (by omega) hm fun h5 => ?_
  refine loadWordK_ct 6 (by omega) hm fun h6 => ?_
  refine loadWordK_ct 7 (by omega) hm fun h7 => ?_
  simpa [loadStateLeak, List.range_succ, List.append_assoc] using hk h0 h1 h2 h3 h4 h5 h6 h7

private theorem addStoreWordK_ct {Γ : WpEnvG LeakTrace} {rs : List Ty}
    {Q : PostG LeakTrace rs} {X : XPostG LeakTrace}
    {m : Mem 64} {tr : LeakTrace} {out state : BitVec 64} {outWords stWords : List Word}
    {R : Mem 64 → Prop} (idx : Nat) (hi8 : idx < 8)
    (hout : outWords.length = 8) (hst : stWords.length = 8) (v : Word)
    (hm : (array (t := i32) out outWords ⋆ array (t := i32) state stWords ⋆ R) m)
    {k : Expr Val (ContG LeakTrace) rs}
    (hk : ∀ (out' : List Word) (m' : Mem 64),
      out'.length = 8 →
      (array (t := i32) out out' ⋆ array (t := i32) state stWords ⋆ R) m' →
      wpGen ObsSem.ct Γ Q X k m' (tr ++ (loadWordLeak state idx ++ storeWordLeak out idx))) :
    wpGen ObsSem.ct Γ Q X (addStoreWordK out state idx v k) m tr := by
  dsimp only [addStoreWordK]
  have hmSt : (array (t := i32) state stWords ⋆ (array (t := i32) out outWords ⋆ R)) m := by
    fperm hm
  refine loadWordK_ct idx (by omega) hmSt fun h => ?_
  t_ct_unfold
  have hmOut : (array (t := i32) out outWords ⋆ (array (t := i32) state stWords ⋆ R)) m := by
    fperm hm
  refine storeWordK_ct idx (v + h) (by omega) hmOut fun m' hm' => ?_
  simpa [List.append_assoc] using
    hk (outWords.set idx (v + h)) m' (by rw [List.length_set]; exact hout) (by fperm hm')

private theorem finishStateK_ct {Γ : WpEnvG LeakTrace} {rs : List Ty}
    {Q : PostG LeakTrace rs} {X : XPostG LeakTrace}
    {m : Mem 64} {tr : LeakTrace} {out state : BitVec 64} {outWords stWords : List Word}
    {R : Mem 64 → Prop} (hout : outWords.length = 8) (hst : stWords.length = 8)
    (hm : (array (t := i32) out outWords ⋆ array (t := i32) state stWords ⋆ R) m)
    (a b c d e f g h : Word)
    {k : Expr Val (ContG LeakTrace) rs}
    (hk : ∀ (out' : List Word) (m' : Mem 64),
      out'.length = 8 →
      (array (t := i32) out out' ⋆ array (t := i32) state stWords ⋆ R) m' →
      wpGen ObsSem.ct Γ Q X k m' (tr ++ finishStateLeak out state)) :
    wpGen ObsSem.ct Γ Q X (finishStateK out state a b c d e f g h k) m tr := by
  dsimp only [finishStateK]
  refine addStoreWordK_ct 0 (by decide) hout hst a hm fun o1 m1 ho1 hm1 => ?_
  refine addStoreWordK_ct 1 (by decide) ho1 hst b hm1 fun o2 m2 ho2 hm2 => ?_
  refine addStoreWordK_ct 2 (by decide) ho2 hst c hm2 fun o3 m3 ho3 hm3 => ?_
  refine addStoreWordK_ct 3 (by decide) ho3 hst d hm3 fun o4 m4 ho4 hm4 => ?_
  refine addStoreWordK_ct 4 (by decide) ho4 hst e hm4 fun o5 m5 ho5 hm5 => ?_
  refine addStoreWordK_ct 5 (by decide) ho5 hst f hm5 fun o6 m6 ho6 hm6 => ?_
  refine addStoreWordK_ct 6 (by decide) ho6 hst g hm6 fun o7 m7 ho7 hm7 => ?_
  refine addStoreWordK_ct 7 (by decide) ho7 hst h hm7 fun o8 m8 ho8 hm8 => ?_
  simpa [finishStateLeak, List.range_succ, List.append_assoc] using hk o8 m8 ho8 hm8

private theorem in1RangeLeak_snoc (out block work : BitVec 64) (b j : Nat) (hj : j < 8) :
    in1RangeLeak out block work b 0 (j + 1) =
      in1RangeLeak out block work b 0 j ++ in1IterLeak out block work b j := by
  match j with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => simp [in1RangeLeak, List.append_assoc]
  | n + 8 => omega

private theorem in2RangeLeak_snoc (out work : BitVec 64) (b j : Nat) (hj : j < 8) :
    in2RangeLeak out work b 0 (j + 1) =
      in2RangeLeak out work b 0 j ++ in2IterLeak out work b j := by
  match j with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => simp [in2RangeLeak, List.append_assoc]
  | n + 8 => omega

private theorem b2RangeLeak_snoc (out work : BitVec 64) (b : Nat) (hb2 : 2 ≤ b) (hb8 : b < 8) :
    b2RangeLeak out work 2 (b + 1 - 2) =
      b2RangeLeak out work 2 (b - 2) ++
        ([.call "sha256_load_k8"] ++ loadK8Leak out b ++
          in2RangeLeak out work b 0 8 ++ [.branch (decide (b + 1 < 8))]) := by
  match b with
  | 2 | 3 | 4 | 5 | 6 | 7 => simp [b2RangeLeak, List.append_assoc]
  | 0 | 1 | n + 8 => omega

private theorem stepLoadK8_ct {rs : List Ty} {Q : PostG LeakTrace rs} {X : XPostG LeakTrace}
    {m : Mem 64} {trB : LeakTrace} {out state block work : BitVec 64}
    {outB stW blkW workB : List Word} {R : Mem 64 → Prop}
    (b : Nat) (hb8 : b < 8) (houtB : outB.length = 8)
    (hmB : sha256BufMem out state block work outB stW blkW workB R m)
    {k : Tup Val [] → Expr Val (ContG LeakTrace) rs}
    (hk : ∀ outK mK trK,
      trK = trB ++ [.call "sha256_load_k8"] ++ loadK8Leak out b → outK.length = 8 →
      sha256BufMem out state block work outK stW blkW workB R mK →
      wpGen ObsSem.ct sha256CtEnv Q X (k ()) mK trK) :
    wpGen ObsSem.ct sha256CtEnv Q X
      (.call "sha256_load_k8" (as := [i64, i32]) (bs := [])
        (.var out, .var (BitVec.ofNat 32 b), ()) k) m trB := by
  have hbn : (BitVec.ofNat 32 b).toNat = b := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  refine wpGen_ct_call_has (fun () mK trK =>
      trK = trB ++ [.call "sha256_load_k8"] ++ loadK8Leak out b ∧
      ∃ outK : List Word, outK.length = 8 ∧
        sha256BufMem out state block work outK stW blkW workB R mK) ?_
    (fun () mK trK ⟨htrK, outK, houtK, hmK⟩ => hk outK mK trK htrK houtK hmK)
  dsimp only [vals, Arg.val]
  refine ⟨outB, array (t := i32) state stW ⋆ array (t := i32) block blkW ⋆
      array (t := i32) work workB ⋆ R,
    by rw [hbn]; omega, houtB, by dsimp only [sha256BufMem] at hmB; fperm hmB,
    fun outK mK hoK hmK => by
      rw [hbn]
      exact ⟨by simp [List.append_assoc], outK, hoK,
        by dsimp only [sha256BufMem]; fperm hmK⟩⟩

/-- SmoothCT unary DOIT constant-time theorem for `sha256Compress`: every opcode is `isDoitSafe`
and the observed leakage trace equals `tr₀ ++ sha256PubLeak pub`, independent of secret hash state
`sec.init` and secret 64-byte message block `sec.blk`. -/
public theorem sha256Compress_isCT :
    Func.IsCT sha256CtEnv sha256Compress
      (fun pub _ => (pub.out, pub.state, pub.block, pub.work, ()))
      (fun _ sec => sec.m)
      sha256CtValid
      sha256PubLeak := by
  rintro pub ⟨init, blk, out0, work0, m, R⟩ tr₀ ⟨hout, hblk, hwork, hm⟩
  have hb32 : i32.bytes ≤ 2 ^ 64 := by decide
  have hmBuf := sha256_bytes_to_bufMem hout hblk hwork hm
  let raw := leBytesToWords blk
  have hraw : raw.length = 16 := leBytesToWords_length hblk
  dsimp only [Func.wpGen, sha256Compress]
  have hmSt : (array (t := i32) pub.state init.toWords ⋆
      (array (t := i32) pub.out (leBytesToWords out0) ⋆
        array (t := i32) pub.block raw ⋆
        array (t := i32) pub.work (leBytesToWords work0) ⋆ R)) m := by
    dsimp only [sha256BufMem] at hmBuf; fperm hmBuf
  refine loadStateK_ct (by simp [State.toWords]) hmSt fun h0 h1 h2 h3 h4 h5 h6 h7 => ?_
  let trS := tr₀ ++ loadStateLeak pub.state
  -- Phase 1 outer loop (@b1)
  refine wpGen_ct_loop_break_group
    (fun _ m1 tr1 =>
      tr1 = trS ++ b1RangeLeak pub.out pub.block pub.work 0 2 ∧
      ∃ out1 work1 : List Word, out1.length = 8 ∧ work1.length = 16 ∧
        sha256BufMem pub.out pub.state pub.block pub.work out1 init.toWords raw work1 R m1)
    (fun rem1 (_, _, _, _, _, _, _, _, batch1, ()) mB trB =>
      ∃ b : Nat, b < 2 ∧ rem1 = 2 - b ∧ batch1 = BitVec.ofNat 32 b ∧
        trB = trS ++ b1RangeLeak pub.out pub.block pub.work 0 b ∧
        ∃ outB workB : List Word, outB.length = 8 ∧ workB.length = 16 ∧
          sha256BufMem pub.out pub.state pub.block pub.work outB init.toWords raw workB R mB)
    ?_ ?_ ?_
  · -- Continuation after @b1: Phase 2 outer loop (@b2)
    rintro _ ⟨ma, mb, mc, md, me, mf, mg, mh, ⟨⟩⟩ m1 tr1
      ⟨htr1, out1, work1, hout1, hwork1, hm1⟩
    dsimp only [Blocks.get_here]
    let trB1 := trS ++ b1RangeLeak pub.out pub.block pub.work 0 2
    refine wpGen_ct_loop_break_group
      (fun _ m2 tr2 =>
        tr2 = trB1 ++ b2RangeLeak pub.out pub.work 2 6 ∧
        ∃ out2 work2 : List Word, out2.length = 8 ∧ work2.length = 16 ∧
          sha256BufMem pub.out pub.state pub.block pub.work out2 init.toWords raw work2 R m2)
      (fun rem2 (_, _, _, _, _, _, _, _, batch2, ()) mB trB =>
        ∃ b : Nat, 2 ≤ b ∧ b < 8 ∧ rem2 = 8 - b ∧ batch2 = BitVec.ofNat 32 b ∧
          trB = trB1 ++ b2RangeLeak pub.out pub.work 2 (b - 2) ∧
          ∃ outB workB : List Word, outB.length = 8 ∧ workB.length = 16 ∧
            sha256BufMem pub.out pub.state pub.block pub.work outB init.toWords raw workB R mB)
      ?_ ?_ ?_
    · -- After @b2: `finishStateK` + `ret 0`
      rintro _ ⟨fa, fb, fc, fd, fe, ff, fg, fh, ⟨⟩⟩ m2 tr2 ⟨htr2, out2, work2, hout2, _, hm2⟩
      dsimp only [Blocks.get_here]
      have hmFin : (array (t := i32) pub.out out2 ⋆ array (t := i32) pub.state init.toWords ⋆
          (array (t := i32) pub.block raw ⋆ array (t := i32) pub.work work2 ⋆ R)) m2 := by
        dsimp only [sha256BufMem] at hm2; fperm hm2
      refine finishStateK_ct hout2 (by simp [State.toWords]) hmFin
        fa fb fc fd fe ff fg fh fun _ m3 _ _ => ?_
      t_ct_unfold; rw [htr2]
      simp [trB1, trS, sha256PubLeak, List.append_assoc]
    · -- Body of @b2 (`2 ≤ b < 8`)
      rintro B2 L2 rem2 ⟨a2, b2, c2, d2, e2, f2, g2, h2, batch2, ⟨⟩⟩ mB trB hB2 hL2
        ⟨b, hb2, hb8, hrem2, rfl, htrB, outB, workB, houtB, hworkB, hmB⟩
      dsimp only [Blocks.get_here]
      refine stepLoadK8_ct b hb8 houtB hmB fun outK mK trK htrK houtK hmK => ?_
      refine stepLet_ct _ rfl rfl ?_
      -- Inner loop @in2
      refine wpGen_ct_loop_break_group
        (fun _ mIn trIn =>
          trIn = trK ++ in2RangeLeak pub.out pub.work b 0 8 ∧
          ∃ workIn : List Word, workIn.length = 16 ∧
            sha256BufMem pub.out pub.state pub.block pub.work outK init.toWords raw workIn R mIn)
        (fun remJ (_, _, _, _, _, _, _, _, jv, ()) mJ trJ =>
          ∃ jn : Nat, jn < 8 ∧ remJ = 8 - jn ∧ jv = BitVec.ofNat 32 jn ∧
            trJ = trK ++ in2RangeLeak pub.out pub.work b 0 jn ∧
            ∃ workJ : List Word, workJ.length = 16 ∧
              sha256BufMem pub.out pub.state pub.block pub.work outK init.toWords raw workJ R mJ)
        ?_ ?_ ?_
      · -- After @in2
        rintro _ ⟨na, nb, nc, nd, ne, nf, ng, nh, ⟨⟩⟩ mIn trIn ⟨htrIn, workIn, hworkIn, hmIn⟩
        t_ct_unfold; dsimp only [CmpOp.evalBits]
        rw [add_u32_nat b (c := 1) 1#32 (by omega),
          bv32_ult_decide (b + 1) (k := 8) 8#32 (by omega)]
        have hsp := b2RangeLeak_snoc pub.out pub.work b hb2 hb8
        refine ⟨fun hlt => ?_, fun hge => ?_⟩
        · have hb1lt : b + 1 < 8 := of_decide_eq_true hlt
          refine hL2 (8 - (b + 1)) _ mIn _ (by omega)
            ⟨b + 1, by omega, hb1lt, rfl, rfl, ?_, outK, workIn, houtK, hworkIn, hmIn⟩
          rw [hsp, htrIn, htrK, htrB, hlt]; simp [List.append_assoc]
        · have hb1eq : b + 1 - 2 = 6 := by have := of_decide_eq_false hge; omega
          rw [hb1eq] at hsp
          refine hB2 _ mIn _ ⟨?_, outK, workIn, houtK, hworkIn, hmIn⟩
          rw [hsp, htrIn, htrK, htrB, hge]; simp [List.append_assoc]
      · -- Body of @in2 (`jn < 8`)
        rintro BI2 LI2 remJ ⟨ca, cb, cc, cd, ce, cf, cg, ch, jv, ⟨⟩⟩ mJ trJ hBI2 hLI2
          ⟨jn, hjn8, hremJ, rfl, htrJ, workJ, hworkJ, hmJ⟩
        dsimp only [Blocks.get_here]
        let t := 8 * b + jn
        have hmOutJ : (array (t := i32) pub.out outK ⋆
            (array (t := i32) pub.state init.toWords ⋆ array (t := i32) pub.block raw ⋆
              array (t := i32) pub.work workJ ⋆ R)) mJ := by
            dsimp only [sha256BufMem] at hmJ; fperm hmJ
        have hmWrkJ : (array (t := i32) pub.work workJ ⋆
            (array (t := i32) pub.out outK ⋆ array (t := i32) pub.state init.toWords ⋆
              array (t := i32) pub.block raw ⋆ R)) mJ := by
            dsimp only [sha256BufMem] at hmJ; fperm hmJ
        t_ct_unfold; simp only [show (2#64).toNat % 64 = 2 from rfl,
          show (3#32).toNat % 32 = 3 from rfl, show 15#32 = (15 : Word) from rfl]
        rw [zext32_shl2_nat jn (by omega), shl3_add_u32_nat b jn hb8 hjn8,
          and15_u32 t (by omega), zext32_shl2_nat (t % 16) (by omega),
          add_u32_nat t (c := 9) 9#32 (by omega), and15_u32 (t + 9) (by omega),
          zext32_shl2_nat ((t + 9) % 16) (by omega),
          add_u32_nat t (c := 1) 1#32 (by omega), and15_u32 (t + 1) (by omega),
          zext32_shl2_nat ((t + 1) % 16) (by omega),
          add_u32_nat t (c := 14) 14#32 (by omega), and15_u32 (t + 14) (by omega),
          zext32_shl2_nat ((t + 14) % 16) (by omega)]
        refine ⟨outK[jn]'(by omega), loadVal_array hb32 (by omega) hmOutJ,
          workJ[t % 16]'(by omega), loadVal_array hb32 (by omega) hmWrkJ,
          workJ[(t + 9) % 16]'(by omega), loadVal_array hb32 (by omega) hmWrkJ,
          workJ[(t + 1) % 16]'(by omega), loadVal_array hb32 (by omega) hmWrkJ,
          workJ[(t + 14) % 16]'(by omega), loadVal_array hb32 (by omega) hmWrkJ, ?_⟩
        generalize (workJ[t % 16]'(by omega)) + (workJ[(t + 9) % 16]'(by omega)) +
          (BitVec.rotateRight (workJ[(t + 1) % 16]'(by omega)) ((7#32).toNat % 32) ^^^
            BitVec.rotateRight (workJ[(t + 1) % 16]'(by omega)) ((18#32).toNat % 32) ^^^
            (workJ[(t + 1) % 16]'(by omega)) >>> 3) +
          (BitVec.rotateRight (workJ[(t + 14) % 16]'(by omega)) ((17#32).toNat % 32) ^^^
            BitVec.rotateRight (workJ[(t + 14) % 16]'(by omega)) ((19#32).toNat % 32) ^^^
            (workJ[(t + 14) % 16]'(by omega)) >>> ((10#32).toNat % 32)) = wVal
        obtain ⟨hokW, hmJ'⟩ := store_array (t := i32) (i := t % 16) wVal hb32 (by omega) hmWrkJ
        dsimp only [Ty.bytes, Ty.size, i32] at hmJ'
        refine ⟨hokW, roundDynK_ct ca cb cc cd ce cf cg ch _ _ _ fun a1 b1 c1 d1 e1 f1 g1 h1 => ?_⟩
        t_ct_unfold; dsimp only [CmpOp.evalBits]
        rw [add_u32_nat jn (c := 1) 1#32 (by omega),
          bv32_ult_decide (jn + 1) (k := 8) 8#32 (by omega)]
        have hsp := in2RangeLeak_snoc pub.out pub.work b jn hjn8
        refine ⟨fun hlt => ?_, fun hge => ?_⟩
        · have hj1 : jn + 1 < 8 := of_decide_eq_true hlt
          refine hLI2 (8 - (jn + 1)) _ _ _ (by omega)
            ⟨jn + 1, hj1, rfl, rfl, ?_, workJ.set (t % 16) wVal, by simp [hworkJ],
              (by dsimp only [sha256BufMem]; fperm hmJ')⟩
          rw [hsp, htrJ, hlt]
          simp [in2IterLeak, loadWordLeak, storeWordLeak, t, hj1, List.append_assoc]
        · have hj1 : jn + 1 = 8 := by have := of_decide_eq_false hge; omega
          rw [hj1] at hsp
          refine hBI2 _ _ _ ⟨?_, workJ.set (t % 16) wVal, by simp [hworkJ],
            (by dsimp only [sha256BufMem]; fperm hmJ')⟩
          rw [hsp, htrJ, hge]
          simp [in2IterLeak, loadWordLeak, storeWordLeak, t, show jn = 7 by omega,
            List.append_assoc]
      · -- Entry of @in2 (`jn = 0`)
        intro _ LI2 _ hLI2
        exact hLI2 8 _ mK trK ⟨0, by decide, rfl, rfl, by simp [in2RangeLeak], workB, hworkB, hmK⟩
    · -- Entry of @b2 (`b = 2`)
      intro _ L2 _ hL2
      exact hL2 6 _ m1 tr1 ⟨2, by decide, by decide, rfl, rfl,
        by rw [htr1]; simp [trB1, b2RangeLeak], out1, work1, hout1, hwork1, hm1⟩
  · -- Body of @b1 (`b < 2`)
    rintro B1 L1 rem1 ⟨a0, b0, c0, d0, e0, f0, g0, h0v, batch1, ⟨⟩⟩ mB trB hB1 hL1
      ⟨b, hb2, hrem1, rfl, htrB, outB, workB, houtB, hworkB, hmB⟩
    dsimp only [Blocks.get_here]
    refine stepLoadK8_ct b (by omega) houtB hmB fun outK mK trK htrK houtK hmK => ?_
    refine stepLet_ct _ rfl rfl ?_
    -- Inner loop @in1
    refine wpGen_ct_loop_break_group
      (fun _ mIn trIn =>
        trIn = trK ++ in1RangeLeak pub.out pub.block pub.work b 0 8 ∧
        ∃ workIn : List Word, workIn.length = 16 ∧
          sha256BufMem pub.out pub.state pub.block pub.work outK init.toWords raw workIn R mIn)
      (fun remJ (_, _, _, _, _, _, _, _, jv, ()) mJ trJ =>
        ∃ jn : Nat, jn < 8 ∧ remJ = 8 - jn ∧ jv = BitVec.ofNat 32 jn ∧
          trJ = trK ++ in1RangeLeak pub.out pub.block pub.work b 0 jn ∧
          ∃ workJ : List Word, workJ.length = 16 ∧
            sha256BufMem pub.out pub.state pub.block pub.work outK init.toWords raw workJ R mJ)
      ?_ ?_ ?_
    · -- After @in1
      rintro _ ⟨na, nb, nc, nd, ne, nf, ng, nh, ⟨⟩⟩ mIn trIn ⟨htrIn, workIn, hworkIn, hmIn⟩
      t_ct_unfold; dsimp only [CmpOp.evalBits]
      rw [add_u32_nat b (c := 1) 1#32 (by omega), bv32_ult_decide (b + 1) (k := 2) 2#32 (by omega)]
      refine ⟨fun hlt => ?_, fun hge => ?_⟩
      · have hb1lt : b + 1 < 2 := of_decide_eq_true hlt
        have hb0 : b = 0 := by omega
        subst hb0
        refine hL1 1 _ mIn _ (by omega)
          ⟨1, hb1lt, rfl, rfl, ?_, outK, workIn, houtK, hworkIn, hmIn⟩
        rw [htrIn, htrK, htrB, hlt]; simp [b1RangeLeak, List.append_assoc]
      · have hb1 : b = 1 := by have := of_decide_eq_false hge; omega
        subst hb1
        refine hB1 _ mIn _ ⟨?_, outK, workIn, houtK, hworkIn, hmIn⟩
        rw [htrIn, htrK, htrB, hge]; simp [b1RangeLeak, List.append_assoc]
    · -- Body of @in1 (`jn < 8`)
      rintro BI1 LI1 remJ ⟨ca, cb, cc, cd, ce, cf, cg, ch, jv, ⟨⟩⟩ mJ trJ hBI1 hLI1
        ⟨jn, hjn8, hremJ, rfl, htrJ, workJ, hworkJ, hmJ⟩
      dsimp only [Blocks.get_here]
      let t := 8 * b + jn
      have hmOutJ : (array (t := i32) pub.out outK ⋆
          (array (t := i32) pub.state init.toWords ⋆ array (t := i32) pub.block raw ⋆
            array (t := i32) pub.work workJ ⋆ R)) mJ := by
            dsimp only [sha256BufMem] at hmJ; fperm hmJ
      have hmBlkJ : (array (t := i32) pub.block raw ⋆
          (array (t := i32) pub.out outK ⋆ array (t := i32) pub.state init.toWords ⋆
            array (t := i32) pub.work workJ ⋆ R)) mJ := by
            dsimp only [sha256BufMem] at hmJ; fperm hmJ
      have hmWrkJ : (array (t := i32) pub.work workJ ⋆
          (array (t := i32) pub.out outK ⋆ array (t := i32) pub.state init.toWords ⋆
            array (t := i32) pub.block raw ⋆ R)) mJ := by
            dsimp only [sha256BufMem] at hmJ; fperm hmJ
      t_ct_unfold; simp only [show (2#64).toNat % 64 = 2 from rfl,
        show (3#32).toNat % 32 = 3 from rfl]
      rw [zext32_shl2_nat jn (by omega), shl3_add_u32_nat b jn (by omega) hjn8,
        zext32_shl2_nat t (by omega)]
      refine ⟨outK[jn]'(by omega), loadVal_array hb32 (by omega) hmOutJ,
        raw[t]'(by omega), loadVal_array hb32 (by omega) hmBlkJ, ?_⟩
      obtain ⟨hokW, hmJ'⟩ := store_array (t := i32) (i := t)
        (bswapBits (raw[t]'(by omega))) hb32 (by omega) hmWrkJ
      dsimp only [Ty.bytes, Ty.size, i32] at hmJ'
      refine ⟨hokW, roundDynK_ct ca cb cc cd ce cf cg ch _ _ _ fun a1 b1 c1 d1 e1 f1 g1 h1 => ?_⟩
      t_ct_unfold; dsimp only [CmpOp.evalBits]
      rw [add_u32_nat jn (c := 1) 1#32 (by omega),
        bv32_ult_decide (jn + 1) (k := 8) 8#32 (by omega)]
      have hsp := in1RangeLeak_snoc pub.out pub.block pub.work b jn hjn8
      refine ⟨fun hlt => ?_, fun hge => ?_⟩
      · have hj1 : jn + 1 < 8 := of_decide_eq_true hlt
        refine hLI1 (8 - (jn + 1)) _ _ _ (by omega)
          ⟨jn + 1, hj1, rfl, rfl, ?_, workJ.set t (bswapBits (raw[t]'(by omega))),
            by simp [hworkJ], (by dsimp only [sha256BufMem]; fperm hmJ')⟩
        rw [hsp, htrJ, hlt]
        simp [in1IterLeak, loadWordLeak, storeWordLeak, t, hj1, List.append_assoc]
      · have hj1 : jn + 1 = 8 := by have := of_decide_eq_false hge; omega
        rw [hj1] at hsp
        refine hBI1 _ _ _ ⟨?_, workJ.set t (bswapBits (raw[t]'(by omega))),
          by simp [hworkJ], (by dsimp only [sha256BufMem]; fperm hmJ')⟩
        rw [hsp, htrJ, hge]
        simp [in1IterLeak, loadWordLeak, storeWordLeak, t, show jn = 7 by omega, List.append_assoc]
    · -- Entry of @in1 (`jn = 0`)
      intro _ LI1 _ hLI1
      exact hLI1 8 _ mK trK ⟨0, by decide, rfl, rfl, by simp [in1RangeLeak], workB, hworkB, hmK⟩
  · -- Entry of @b1 (`b = 0`)
    intro _ L1 _ hL1
    exact hL1 2 _ m trS ⟨0, by decide, rfl, rfl, by simp [b1RangeLeak],
      leBytesToWords out0, leBytesToWords work0,
      leBytesToWords_length hout, leBytesToWords_length hwork, hmBuf⟩

/-- Two-run secret-input trace noninterference for `sha256Compress`. -/
public theorem sha256Compress_ct_noninterference
    {pub : Sha256Pub} {sec₁ sec₂ : Sha256Sec}
    (hv₁ : sha256CtValid pub sec₁) (hv₂ : sha256CtValid pub sec₂) :
    ∃ L : LeakTrace,
      sha256Compress.wpGen ObsSem.ct sha256CtEnv
        (pub.out, pub.state, pub.block, pub.work, ()) sec₁.m []
        (fun _ _ tr => tr = L) (fun _ _ _ _ _ => False) ∧
      sha256Compress.wpGen ObsSem.ct sha256CtEnv
        (pub.out, pub.state, pub.block, pub.work, ()) sec₂.m []
        (fun _ _ tr => tr = L) (fun _ _ _ _ _ => False) :=
  Func.ct_noninterference sha256Compress_isCT hv₁ hv₂

/-- Conjoined functional correctness + DOIT constant-time contract for `sha256Compress`. -/
public theorem sha256Compress_wp_and_ct
    (pub : Sha256Pub) (sec : Sha256Sec) (hv : sha256CtValid pub sec) :
    sha256Compress.wpGen (ObsSem.plain.prod ObsSem.ct)
      ((WpEnvG.ofEnv sha256Env).Prod sha256CtEnv)
      (pub.out, pub.state, pub.block, pub.work, ()) sec.m ((), [])
      (fun (rc, ()) m' w =>
        (rc = 0#64 ∧ ∃ work' : List UInt8, work'.length = 64 ∧
          (Eq ((compressBytes sec.init sec.blk).toLEBytes.At pub.out) ⋆
            Eq (sec.init.toLEBytes.At pub.state) ⋆
            Eq (sec.blk.At pub.block) ⋆ Eq (work'.At pub.work) ⋆ sec.R) m') ∧
        w.2 = sha256PubLeak pub)
      (fun _ _ _ _ _ => False) := by
  rcases hv with ⟨hout, hblk, hwork, hm⟩
  exact wp_and_ct_conj_false sha256Compress_wf
    (Q := fun (rc, ()) m' => rc = 0#64 ∧ ∃ work' : List UInt8, work'.length = 64 ∧
      (Eq ((compressBytes sec.init sec.blk).toLEBytes.At pub.out) ⋆
        Eq (sec.init.toLEBytes.At pub.state) ⋆
        Eq (sec.blk.At pub.block) ⋆ Eq (work'.At pub.work) ⋆ sec.R) m')
    (Q_ct := fun _ _ tr => tr = sha256PubLeak pub)
    (sha256Compress_correct sha256Env (fun _ _ _ _ h => h)
      (pub.out, pub.state, pub.block, pub.work, ()) sec.m _ _
      ⟨sec.init, sec.out0, sec.blk, sec.work0, sec.R, hout, hblk, hwork, hm,
        fun work' _ hw' hm' => ⟨rfl, work', hw', hm'⟩⟩)
    (by simpa only [List.nil_append] using sha256Compress_isCT pub sec [] ⟨hout, hblk, hwork, hm⟩)

end LeanQbe.T.Examples.Crypto.Sha256
