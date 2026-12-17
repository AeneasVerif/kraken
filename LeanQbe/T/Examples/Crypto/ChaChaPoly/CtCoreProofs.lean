/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Crypto.ChaChaPoly.CoreProofs
public import LeanQbe.T.Examples.Crypto.CtKit
import LeanQbe.T.Logic.Rules
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.WPGenLemmas
import LeanQbe.T.WPGenConjLemmas
import LeanQbe.T.WfLemmas
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Logic.FrameCalcExt.SimpRecipe
meta import LeanQbe.T.Logic.FrameCalc.Tactic
import LeanQbe.T.Examples.Crypto.ArithKit

/-!
# Compositional Constant-Time (`ObsSem.ct`) Callee Specifications & Proofs (`CtCoreProofs.lean`)

Fixes `S6-02`: replaces all summary/stub CT traces with **exact** microarchitectural `LeakTrace`s
for every one of the 16 functions in `chaChaPolyMod`
(`ct_eq16` through `aead_chacha20_poly1305_open`),
defines `ModuleOkG` (generalized `ModuleOk` over arbitrary `ObsSem W` / `WpEnvG W`), defines the
complete 16-function CT environment `chaChaPolyCtEnv : WpEnvG LeakTrace`, and proves CT soundness
and `Func.IsCT` for all 12 lower helpers/callees (`ct_eq16` .. `chacha20_xor_core`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Crypto.ChaChaPoly

open Std.ExtHashMap
open LeanQbe.T LeanQbe.T.ProofUtil LeanQbe.T.SemExt
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Crypto.ArithKit (ct_le16_64 dec_sub1_lt n_mul8_add_le n_sub_mul_div)

private theorem n_sub_eq_succ {n k : Nat} (h : k < n) : n - k = n - (k + 1) + 1 := by
  rw [← Nat.sub_sub, Nat.sub_add_cancel (Nat.sub_pos_of_lt h)]
private theorem n_sub_sub_succ {n k : Nat} (h : k < n) : n - (n - (k + 1) + 1) = k := by
  rw [← n_sub_eq_succ h, Nat.sub_sub_self (Nat.le_of_lt h)]
private theorem n_sub_zero_of_not_lt {n k : Nat} (h : ¬ k < n) : n - k = 0 :=
  Nat.sub_eq_zero_of_le (Nat.not_lt.mp h)
private theorem n_mul4_add4_le {k m : Nat} (hk : k < m) : 4 * k + 4 ≤ 4 * m :=
  Nat.mul_succ 4 k ▸ Nat.mul_le_mul_left 4 hk
private theorem n_mul16_add8_le {k nb : Nat} (hk : k < nb) : 16 * k + 8 ≤ 16 * nb :=
  Nat.le_trans (Nat.add_le_add_left (by decide : 8 ≤ 16) _)
    (Nat.mul_succ 16 k ▸ Nat.mul_le_mul_left 16 hk)
private theorem n_mul16_add16_le {k nb : Nat} (hk : k < nb) : 16 * k + 16 ≤ 16 * nb :=
  Nat.mul_succ 16 k ▸ Nat.mul_le_mul_left 16 hk
private theorem n_mul64_add8w_le {blk w n : Nat} (hw : w < 8) (hb : 64 * blk + 64 ≤ n) :
    64 * blk + 8 * w + 8 ≤ n := by
  rw [Nat.add_assoc]
  exact Nat.le_trans (Nat.add_le_add_left (n_mul8_add_le hw (Nat.le_refl 64)) _) hb

/-! ## 1. Generalized Acyclic Module Soundness (`ModuleOkG`) -/

/-- Alias to `CtKit.ModuleOkG` (generalized `ModuleOk` over `ObsSem W` / `WpEnvG W`). -/
public abbrev ModuleOkG := @CtKit.ModuleOkG

/-- Alias to `CtKit.moduleOkG_of_checkAcyclic`. -/
public theorem moduleOkG_of_checkAcyclic {W : Type} {S : ObsSem W} {Γ : WpEnvG W} {M : Module}
    (hcheck : M.checkAcyclic = true)
    (hwf : ∀ fn ∈ M.fns, fn.Wf)
    (hwp : ∀ fn ∈ M.fns, ∀ xs m w Q X,
      Γ.call fn.name fn.as fn.rs xs m w Q X → Func.wpGen S Γ fn.body xs m w Q X) :
    ModuleOkG S Γ M :=
  CtKit.moduleOkG_of_checkAcyclic hcheck hwf hwp

/-! ## 2. Static DOIT Safety & SmoothCT Proof Infrastructure -/

/-- Static DOIT safety certificate: every single function in `chaChaPolyMod` lowers exclusively to
constant-time DOIT / `FEAT_DIT` opcodes (`0` variable-latency divisions, `0` float instructions). -/
public theorem chaChaPoly_all_doitSafe :
    chaChaPolyMod.fns.all fnIsDoitSafe = true := by rfl

public theorem wpGen_ct_let_eq {Γ : WpEnvG LeakTrace} {rs : List Ty} {t : Ty} {ts : List Ty}
    {Q : PostG LeakTrace rs} {X : XPostG LeakTrace} {op : Op Val (t :: ts)}
    {k : Tup Val (t :: ts) → Expr Val (ContG LeakTrace) rs} {m : Mem 64} {tr : LeakTrace} :
    wpGen ObsSem.ct Γ Q X (.let_ op k) m tr =
      op.wp (fun r => OpCode.isDoitSafe op.code = true ∧
        wpGen ObsSem.ct Γ Q X (k r) m tr) := rfl

private theorem ct_le8_64 : ((8 : Nat) ≤ 64) = True :=
  propext ⟨fun _ => trivial, fun _ => by decide⟩
private theorem ct_le32_64 : ((32 : Nat) ≤ 64) = True :=
  propext ⟨fun _ => trivial, fun _ => by decide⟩
local fc_recipe! csp := "repeat (rw [wpGen_ct_let_eq]; dsimp only [Op.wp, OpCode.wp, vals, \
  Arg.val, lift1, lift2, lift3, liftCmp, Ty.hasFloat, Ty.isFloatTree]; (try simp only \
  [Bool.false_eq_true, ↓reduceIte, ↓reduceDIte, cast_eq, ct_le8_64, ct_le16_64, ct_le32_64, \
  true_and, evalBits_eq_beq, evalBits_ne_bne, evalBits_ult_eq, evalBits_ule_eq]); \
  refine ⟨by first | rfl | decide, ?_⟩)"

public theorem wpGen_ct_jnz_eq {Γ : WpEnvG LeakTrace} {rs : List Ty}
    {Q : PostG LeakTrace rs} {X : XPostG LeakTrace} {c : Arg Val .bool}
    {t e : Expr Val (ContG LeakTrace) rs} {m : Mem 64} {tr : LeakTrace} :
    wpGen ObsSem.ct Γ Q X (.jnz c t e) m tr =
      ((c.val = true → wpGen ObsSem.ct Γ Q X t m (tr ++ [.branch c.val])) ∧
       (c.val = false → wpGen ObsSem.ct Γ Q X e m (tr ++ [.branch c.val]))) := rfl

public theorem eq_At_to_region {base : BitVec 64} {bs : List UInt8} {n : Nat}
    (hn : bs.length = n) {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (Eq (bs.At base) ⋆ R) m) : (region base n ⋆ R) m :=
  sep_mono (fun _ hf => ⟨bs, hn, hf.symm⟩) hm

public theorem wpGen_ct_load_region {Γ : WpEnvG LeakTrace} {rs : List Ty}
    {Q : PostG LeakTrace rs} {X : XPostG LeakTrace} {m : Mem 64} {tr : LeakTrace}
    {base : BitVec 64} {len off : Nat} {t : Ty} {a : Arg Val i64}
    {R : Mem 64 → Prop} {k : Val t → Expr Val (ContG LeakTrace) rs}
    (ht : t = i8 ∨ t = i32 ∨ t = i64)
    (hm : (region base len ⋆ R) m)
    (ha : a.val = base + BitVec.ofNat 64 off)
    (hoff : off + t.bytes ≤ len) (hlen : len ≤ 2 ^ 64)
    (hk : ∀ v : Val t, wpGen ObsSem.ct Γ Q X (k v) m (tr ++ [.load t a.val])) :
    wpGen ObsSem.ct Γ Q X (.load t a k) m tr := by
  obtain ⟨v, hv⟩ := load_region_bits ht hoff hlen hm
  exact ⟨v, ha ▸ hv, hk v⟩

public theorem wpGen_ct_store_region {Γ : WpEnvG LeakTrace} {rs : List Ty}
    {Q : PostG LeakTrace rs} {X : XPostG LeakTrace} {m : Mem 64} {tr : LeakTrace}
    {base : BitVec 64} {len off : Nat} {t : Ty} {v : Arg Val t} {a : Arg Val i64}
    {R : Mem 64 → Prop} {k : Expr Val (ContG LeakTrace) rs}
    (ht : t = i8 ∨ t = i32 ∨ t = i64)
    (hm : (region base len ⋆ R) m)
    (ha : a.val = base + BitVec.ofNat 64 off)
    (hoff : off + t.bytes ≤ len) (hlen : len ≤ 2 ^ 64)
    (hk : ∀ m', (region base len ⋆ R) m' → wpGen ObsSem.ct Γ Q X k m' (tr ++ [.store t a.val])) :
    wpGen ObsSem.ct Γ Q X (.store v a k) m tr := by
  obtain ⟨hok, hm'⟩ := store_region_bits v.val ht hoff hlen hm
  exact ⟨ha ▸ hok, hk _ (ha ▸ hm')⟩

public theorem wpGen_ct_call_direct {Γ : WpEnvG LeakTrace} {rs as bs : List Ty}
    {Q : PostG LeakTrace rs} {X : XPostG LeakTrace} {m : Mem 64} {tr : LeakTrace}
    {f : Sym} {args : Tup (Arg Val) as} {k : Tup Val bs → Expr Val (ContG LeakTrace) rs}
    (hspec : Γ.call f as bs (vals args) m (tr ++ [.call f])
      (fun r m' tr' => wpGen ObsSem.ct Γ Q X (k r) m' tr') X) :
    wpGen ObsSem.ct Γ Q X (.call f (as := as) (bs := bs) args k) m tr :=
  ⟨fun r m' tr' => wpGen ObsSem.ct Γ Q X (k r) m' tr', X, hspec,
    fun _ _ _ h => h, fun _ _ _ _ _ h => h⟩

public theorem bv_add_ofNat_ofNat (b : BitVec 64) (x y : Nat) :
    b + BitVec.ofNat 64 x + BitVec.ofNat 64 y = b + BitVec.ofNat 64 (x + y) := by
  rw [BitVec.add_assoc, bv64_add_ofNat_nat]

private theorem bv64_sub_one (k : Nat) (hk1 : 1 ≤ k) (_hk : k < 2 ^ 64) :
    BitVec.ofNat 64 k - 1 = BitVec.ofNat 64 (k - 1) := by
  rw [show BitVec.ofNat 64 k = BitVec.ofNat 64 (k - 1) + BitVec.ofNat 64 1 by
    rw [bv64_add_ofNat_nat, Nat.sub_add_cancel hk1],
    show BitVec.ofNat 64 1 = (1 : BitVec 64) from rfl, BitVec.add_sub_cancel]

public theorem bv64_bne_zero (x : Nat) (hx : x < 2 ^ 64) :
    (BitVec.ofNat 64 x != 0) = decide (x ≠ 0) := by
  by_cases h0 : x = 0
  · subst h0; decide
  · have hne : BitVec.ofNat 64 x ≠ 0#64 := fun h => by
      have hnat := congrArg BitVec.toNat h
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx] at hnat
      exact h0 (by simpa using hnat)
    simp [hne, h0]

public theorem bv64_ult_const_iff (x k : Nat) (hx : x < 2 ^ 64) (hk : k < 2 ^ 64) :
    ((BitVec.ofNat 64 x).ult (BitVec.ofNat 64 k)) = decide (x < k) := by
  rw [Bool.eq_iff_iff, decide_eq_true_eq, bv64_ofNat_ult_iff hx hk]

public theorem bv64_beq_const_iff (x k : Nat) (hx : x < 2 ^ 64) (hk : k < 2 ^ 64) :
    (BitVec.ofNat 64 x == BitVec.ofNat 64 k) = decide (x = k) := by
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq]
  constructor
  · intro h
    have hnat := congrArg BitVec.toNat h
    rwa [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hk] at hnat
  · intro h; subst h; rfl

public theorem bv64_cultl_decide {k step n : Nat} (hstep : 0 < step) (hn : step * n < 2 ^ 64)
    (hk : k < n) :
    BitVec.ofNat 64 (step * k) + BitVec.ofNat 64 step = BitVec.ofNat 64 (step * (k + 1)) ∧
    ((BitVec.ofNat 64 (step * (k + 1))).ult (BitVec.ofNat 64 (step * n)) =
      decide (k + 1 < n)) := by
  have hadd : BitVec.ofNat 64 (step * k) + BitVec.ofNat 64 step =
      BitVec.ofNat 64 (step * (k + 1)) := by rw [bv64_add_ofNat_nat, Nat.mul_succ]
  have hlt1 : step * (k + 1) < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.mul_le_mul_left step hk) hn
  refine ⟨hadd, Bool.eq_iff_iff.mpr ?_⟩
  rw [bv64_ofNat_ult_iff hlt1 hn, decide_eq_true_eq]
  exact ⟨Nat.lt_of_mul_lt_mul_left, fun h => Nat.mul_lt_mul_of_pos_left h hstep⟩

public theorem bv64_cultl_decide1 {k n : Nat} (hn : n < 2 ^ 64) (hk : k < n) :
    BitVec.ofNat 64 k + BitVec.ofNat 64 1 = BitVec.ofNat 64 (k + 1) ∧
    ((BitVec.ofNat 64 (k + 1)).ult (BitVec.ofNat 64 n) = decide (k + 1 < n)) := by
  simpa using bv64_cultl_decide (k := k) (step := 1) (n := n) (by decide) (by simpa using hn) hk

public theorem feedPadded_lshr4_nat {n : Nat} (hn : n < 2 ^ 64) :
    BitVec.ofNat 64 n >>> ((4 : BitVec 64).toNat % 64) = BitVec.ofNat 64 (n / 16) := by
  have h4 : (4 : BitVec 64).toNat % 64 = 4 := rfl
  rw [h4]
  apply BitVec.eq_of_toNat_eq
  rw [(feedPadded_shifts hn).1, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hn)]

public theorem feedPadded_shl4_nat {nb : Nat} (h16 : 16 * nb < 2 ^ 64) :
    BitVec.ofNat 64 nb <<< ((4 : BitVec 64).toNat % 64) = BitVec.ofNat 64 (16 * nb) := by
  have h4 : (4 : BitVec 64).toNat % 64 = 4 := rfl
  rw [h4]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_left nb (by decide)) h16),
    Nat.shiftLeft_eq, show nb * 2 ^ 4 = 16 * nb from Nat.mul_comm nb 16,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt h16]

private theorem bv32_sub_one (k : Nat) (hk1 : 1 ≤ k) (hk : k < 2 ^ 32) :
    BitVec.ofNat 32 k - 1 = BitVec.ofNat 32 (k - 1) := by
  apply BitVec.eq_of_toNat_eq
  have hle : (1 : BitVec 32) ≤ BitVec.ofNat 32 k := by
    rw [BitVec.le_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk]
    change 1 ≤ k; exact hk1
  rw [BitVec.toNat_sub_of_le hle, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt hk, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.sub_le k 1) hk)]
  rfl

private theorem bv32_bne_zero (x : Nat) (hx : x < 2 ^ 32) :
    (BitVec.ofNat 32 x != 0) = decide (x ≠ 0) := by
  by_cases h0 : x = 0
  · subst h0; decide
  · have hne : BitVec.ofNat 32 x ≠ 0#32 := fun h => by
      have hnat := congrArg BitVec.toNat h
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx] at hnat
      exact h0 (by simpa using hnat)
    simp [hne, h0]

private theorem bv64_and_15 {n : Nat} (hn : n < 2 ^ 64) :
    BitVec.ofNat 64 n &&& 15 = BitVec.ofNat 64 (n % 16) :=
  (feedPadded_shifts hn).2.2.2

/-! ## 3. Exact Microarchitectural `LeakTrace` Definitions (`16/16` Functions) -/

/-- Exact CT leakage trace of `ct_eq16(pa, pb)`: 4 fixed 64-bit loads, `0` branches. -/
@[expose] public def ctEq16Leak (pa pb : BitVec 64) : LeakTrace :=
  [.load i64 pa, .load i64 (pa + 8), .load i64 pb, .load i64 (pb + 8)]

@[expose] public def memzeroBytesLoopLeak (buf : BitVec 64) (total : Nat) : Nat → LeakTrace
  | 0 => []
  | rem + 1 =>
    let k := total - (rem + 1)
    [.store i8 (buf + BitVec.ofNat 64 k), .branch (decide (k + 1 < total))] ++
      memzeroBytesLoopLeak buf total rem

/-- Exact CT leakage trace of `memzero_bytes(buf, n)`. -/
@[expose] public def memzeroBytesLeak (buf : BitVec 64) (n : Nat) : LeakTrace :=
  if n == 0 then [.branch true]
  else [.branch false] ++ memzeroBytesLoopLeak buf n n

@[expose] public def ctMaskBytesLoopLeak (buf : BitVec 64) (total : Nat) : Nat → LeakTrace
  | 0 => []
  | rem + 1 =>
    let k := total - (rem + 1)
    let p := buf + BitVec.ofNat 64 k
    [.load i8 p, .store i8 p, .branch (decide (k + 1 < total))] ++
      ctMaskBytesLoopLeak buf total rem

/-- Exact CT leakage trace of `ct_mask_bytes(buf, n, keep)`. -/
@[expose] public def ctMaskBytesLeak (buf : BitVec 64) (n : Nat) : LeakTrace :=
  if n == 0 then [.branch true]
  else [.branch false] ++ ctMaskBytesLoopLeak buf n n

@[expose] public def poly1305BlocksLoopLeak (ptr : BitVec 64) (total : Nat) : Nat → LeakTrace
  | 0 => []
  | rem + 1 =>
    let k := total - (rem + 1)
    let cp := ptr + BitVec.ofNat 64 (16 * k)
    [.load i64 cp, .load i64 (cp + 8), .branch (decide (k + 1 < total))] ++
      poly1305BlocksLoopLeak ptr total rem

/-- Exact CT leakage trace of `poly1305_blocks(st24, ptr, nb, key16)`. -/
@[expose] public def poly1305BlocksLeak (st24 ptr : BitVec 64) (nb : Nat) (key16 : BitVec 64) :
    LeakTrace :=
  if nb == 0 then [.branch true]
  else
    [ .branch false
    , .load i64 key16, .load i64 (key16 + 8)
    , .load i64 st24, .load i64 (st24 + 8), .load i64 (st24 + 16) ] ++
    poly1305BlocksLoopLeak ptr nb nb ++
    [ .store i64 st24, .store i64 (st24 + 8), .store i64 (st24 + 16) ]

/-- Exact CT leakage trace of `poly1305_step_block(st24, key16, ...)`. -/
@[expose] public def poly1305StepBlockLeak (st24 key16 : BitVec 64) : LeakTrace :=
  [ .load i64 key16, .load i64 (key16 + 8)
  , .load i64 st24, .load i64 (st24 + 8), .load i64 (st24 + 16)
  , .store i64 st24, .store i64 (st24 + 8), .store i64 (st24 + 16) ]

@[expose] public def poly1305HornerTailLoopLeak (ptr : BitVec 64) : Nat → LeakTrace
  | 0 => []
  | rem + 1 =>
    [.load i8 (ptr + BitVec.ofNat 64 rem), .branch (decide (rem ≠ 0))] ++
      poly1305HornerTailLoopLeak ptr rem

/-- Exact CT leakage trace of `poly1305_horner_tail(ptr, r, init0, out16)`. -/
@[expose] public def poly1305HornerTailLeak (ptr : BitVec 64) (r : Nat) (out16 : BitVec 64) :
    LeakTrace :=
  poly1305HornerTailLoopLeak ptr r ++ [.store i64 out16, .store i64 (out16 + 8)]

/-- Exact CT leakage trace of `poly1305_finish(tag16, st24, key32)`. -/
@[expose] public def poly1305FinishLeak (tag16 st24 key32 : BitVec 64) : LeakTrace :=
  [ .load i64 st24, .load i64 (st24 + 8), .load i64 (st24 + 16)
  , .load i64 (key32 + 16), .load i64 (key32 + 24)
  , .store i64 tag16, .store i64 (tag16 + 8) ]

/-- Exact CT leakage trace of `poly1305_feed_padded(ws72, ptr, n)`. -/
@[expose] public def poly1305FeedPaddedLeak (ws72 ptr : BitVec 64) (n : Nat) : LeakTrace :=
  let st24 := ws72 + 32
  let tail16 := ws72 + 56
  let nb := n / 16
  let rem := n % 16
  [.call "poly1305_blocks"] ++ poly1305BlocksLeak st24 ptr nb ws72 ++
  [.branch (decide (rem ≠ 0))] ++
  (if rem ≠ 0 then
    [.call "poly1305_horner_tail"] ++
      poly1305HornerTailLeak (ptr + BitVec.ofNat 64 (16 * nb)) rem tail16 ++
    [.load i64 tail16, .load i64 (tail16 + 8), .call "poly1305_step_block"] ++
      poly1305StepBlockLeak st24 ws72
   else [])

/-- Exact CT leakage trace of `poly1305_aead_mac(tag16, ws72, aad, na, ct, nc)`. -/
@[expose] public def poly1305AeadMacLeak
    (tag16 ws72 aad : BitVec 64) (na : Nat) (ct : BitVec 64) (nc : Nat) : LeakTrace :=
  let st24 := ws72 + 32
  [.call "memzero_bytes"] ++ memzeroBytesLeak st24 24 ++
  [.call "poly1305_feed_padded"] ++ poly1305FeedPaddedLeak ws72 aad na ++
  [.call "poly1305_feed_padded"] ++ poly1305FeedPaddedLeak ws72 ct nc ++
  [.call "poly1305_step_block"] ++ poly1305StepBlockLeak st24 ws72 ++
  [.call "poly1305_finish"] ++ poly1305FinishLeak tag16 st24 ws72

/-- Exact CT leakage trace of `chacha_qr_mem(buf, ia, ib, ic, id)`. -/
@[expose] public def chachaQrMemLeak (buf : BitVec 64) (ia ib ic id : Nat) : LeakTrace :=
  let pa := buf + BitVec.ofNat 64 (4 * ia)
  let pb := buf + BitVec.ofNat 64 (4 * ib)
  let pc := buf + BitVec.ofNat 64 (4 * ic)
  let pd := buf + BitVec.ofNat 64 (4 * id)
  [ .load i32 pa, .load i32 pb, .load i32 pc, .load i32 pd
  , .store i32 pa, .store i32 pb, .store i32 pc, .store i32 pd ]

@[expose] public def chacha20KeyCopyLoopLeak (out64 key32 : BitVec 64) : Nat → LeakTrace
  | 0 => []
  | rem + 1 =>
    let k := 8 - (rem + 1)
    let off := BitVec.ofNat 64 (4 * k)
    [ .load i32 (key32 + off), .store i32 (out64 + 16 + off)
    , .branch (decide (k + 1 < 8)) ] ++
      chacha20KeyCopyLoopLeak out64 key32 rem

@[expose] public def chacha20DoubleRoundLeak (out64 : BitVec 64) : LeakTrace :=
  [.call "chacha_qr_mem"] ++ chachaQrMemLeak out64 0 4 8 12 ++
  [.call "chacha_qr_mem"] ++ chachaQrMemLeak out64 1 5 9 13 ++
  [.call "chacha_qr_mem"] ++ chachaQrMemLeak out64 2 6 10 14 ++
  [.call "chacha_qr_mem"] ++ chachaQrMemLeak out64 3 7 11 15 ++
  [.call "chacha_qr_mem"] ++ chachaQrMemLeak out64 0 5 10 15 ++
  [.call "chacha_qr_mem"] ++ chachaQrMemLeak out64 1 6 11 12 ++
  [.call "chacha_qr_mem"] ++ chachaQrMemLeak out64 2 7 8 13 ++
  [.call "chacha_qr_mem"] ++ chachaQrMemLeak out64 3 4 9 14

@[expose] public def chacha20RoundsLoopLeak (out64 : BitVec 64) : Nat → LeakTrace
  | 0 => []
  | rem + 1 =>
    chacha20DoubleRoundLeak out64 ++ [.branch (decide (rem ≠ 0))] ++
      chacha20RoundsLoopLeak out64 rem

@[expose] public def chacha20AddKeyLoopLeak (out64 key32 : BitVec 64) : Nat → LeakTrace
  | 0 => []
  | rem + 1 =>
    let k := 8 - (rem + 1)
    let off := BitVec.ofNat 64 (4 * k)
    [ .load i32 (key32 + off), .load i32 (out64 + 16 + off)
    , .store i32 (out64 + 16 + off), .branch (decide (k + 1 < 8)) ] ++
      chacha20AddKeyLoopLeak out64 key32 rem

/-- Exact CT leakage trace of `chacha20_block(out64, key32, ctr, nonce12)`. -/
@[expose] public def chacha20BlockLeak (out64 key32 nonce12 : BitVec 64) : LeakTrace :=
  [ .store i32 out64, .store i32 (out64 + 4)
  , .store i32 (out64 + 8), .store i32 (out64 + 12) ] ++
  chacha20KeyCopyLoopLeak out64 key32 8 ++
  [ .store i32 (out64 + 48)
  , .load i32 nonce12, .load i32 (nonce12 + 4), .load i32 (nonce12 + 8)
  , .store i32 (out64 + 52), .store i32 (out64 + 56), .store i32 (out64 + 60) ] ++
  chacha20RoundsLoopLeak out64 10 ++
  [ .load i32 out64, .store i32 out64
  , .load i32 (out64 + 4), .store i32 (out64 + 4)
  , .load i32 (out64 + 8), .store i32 (out64 + 8)
  , .load i32 (out64 + 12), .store i32 (out64 + 12) ] ++
  chacha20AddKeyLoopLeak out64 key32 8 ++
  [ .load i32 (out64 + 48), .store i32 (out64 + 48)
  , .load i32 nonce12, .load i32 (nonce12 + 4), .load i32 (nonce12 + 8)
  , .load i32 (out64 + 52), .store i32 (out64 + 52)
  , .load i32 (out64 + 56), .store i32 (out64 + 56)
  , .load i32 (out64 + 60), .store i32 (out64 + 60) ]

@[expose] public def chacha20XorWordLoopLeak (cop ks64 cip : BitVec 64) : Nat → LeakTrace
  | 0 => []
  | rem + 1 =>
    let w := 8 - (rem + 1)
    let off := BitVec.ofNat 64 (8 * w)
    [ .load i64 (cip + off), .load i64 (ks64 + off), .store i64 (cop + off)
    , .branch (decide (w + 1 < 8)) ] ++
      chacha20XorWordLoopLeak cop ks64 cip rem

@[expose] public def chacha20XorBlocksLoopLeak
    (out ks64 inp : BitVec 64) (kn44 : BitVec 64) (totalBlocks : Nat) : Nat → LeakTrace
  | 0 => []
  | rem + 1 =>
    let blk := totalBlocks - (rem + 1)
    let bOff := BitVec.ofNat 64 (64 * blk)
    [.call "chacha20_block"] ++ chacha20BlockLeak ks64 kn44 (kn44 + 32) ++
    chacha20XorWordLoopLeak (out + bOff) ks64 (inp + bOff) 8 ++
    [.branch (decide (blk + 1 < totalBlocks))] ++
      chacha20XorBlocksLoopLeak out ks64 inp kn44 totalBlocks rem

@[expose] public def chacha20XorTailLoopLeak
    (rop ks64 rip : BitVec 64) (total : Nat) : Nat → LeakTrace
  | 0 => []
  | rem + 1 =>
    let k := total - (rem + 1)
    let off := BitVec.ofNat 64 k
    [ .load i8 (rip + off), .load i8 (ks64 + off), .store i8 (rop + off)
    , .branch (decide (k + 1 < total)) ] ++
      chacha20XorTailLoopLeak rop ks64 rip total rem

@[expose] public def chacha20XorTailLeak
    (rop ks64 rip : BitVec 64) (rlen : Nat) (kn44 : BitVec 64) : LeakTrace :=
  [.branch (decide (rlen ≠ 0))] ++
  (if rlen ≠ 0 then
    [.call "chacha20_block"] ++ chacha20BlockLeak ks64 kn44 (kn44 + 32) ++
    chacha20XorTailLoopLeak rop ks64 rip rlen rlen
   else [])

/-- Exact CT leakage trace of `chacha20_xor_core(out, ks64, inp, n, kn44, ctr0)`. -/
@[expose] public def chacha20XorCoreLeak
    (out ks64 inp : BitVec 64) (n : Nat) (kn44 : BitVec 64) : LeakTrace :=
  let nb := n / 64
  let rem := n % 64
  let bOff := BitVec.ofNat 64 (64 * nb)
  [.branch (decide (64 ≤ n))] ++
  chacha20XorBlocksLoopLeak out ks64 inp kn44 nb nb ++
  chacha20XorTailLeak (out + bOff) ks64 (inp + bOff) rem kn44

/-- Exact CT leakage trace of `poly1305_mac(tag_ws, key32, keyLen, msg, n)`. -/
@[expose] public def poly1305MacLeak
    (tag_ws key32 : BitVec 64) (keyLen : Nat) (msg : BitVec 64) (n : Nat) : LeakTrace :=
  if keyLen == 32 then
    let st24 := tag_ws + 16
    let tail16 := tag_ws + 40
    let nb := n / 16
    let rem := n % 16
    [.branch true, .call "memzero_bytes"] ++ memzeroBytesLeak st24 24 ++
    [.call "poly1305_blocks"] ++ poly1305BlocksLeak st24 msg nb key32 ++
    [.branch (decide (rem ≠ 0))] ++
    (if rem ≠ 0 then
      [.call "poly1305_horner_tail"] ++
        poly1305HornerTailLeak (msg + BitVec.ofNat 64 (16 * nb)) rem tail16 ++
      [.load i64 tail16, .load i64 (tail16 + 8), .call "poly1305_step_block"] ++
        poly1305StepBlockLeak st24 key32
     else []) ++
    [.call "poly1305_finish"] ++ poly1305FinishLeak tag_ws st24 key32 ++
    [.call "memzero_bytes"] ++ memzeroBytesLeak st24 40
  else
    [.branch false]

/-- Exact CT leakage trace of `chacha20_xor(out, ks64, knc48, kncLen, inp, n)`. -/
@[expose] public def chacha20XorLeak
    (out ks64 knc48 : BitVec 64) (kncLen : Nat) (inp : BitVec 64) (n : Nat) : LeakTrace :=
  if kncLen == 48 then
    [.branch true, .load i32 (knc48 + 44), .call "chacha20_xor_core"] ++
      chacha20XorCoreLeak out ks64 inp n knc48 ++
    [.call "memzero_bytes"] ++ memzeroBytesLeak ks64 64
  else
    [.branch false]

/-- Exact CT leakage trace of `aead_chacha20_poly1305_seal` over arbitrary `ptLen`. -/
@[expose] public def aeadSealLeakAux
    (out_ws kn44 aad : BitVec 64) (aadLen : Nat) (pt : BitVec 64) (ptLen : Nat) : LeakTrace :=
  if aeadMaxPtLen < ptLen then
    [.branch true]
  else
    let tag_p := out_ws + BitVec.ofNat 64 ptLen
    let ws72 := tag_p + 16
    [.branch false, .call "chacha20_xor_core"] ++
      chacha20XorCoreLeak out_ws ws72 pt ptLen kn44 ++
    [.call "chacha20_block"] ++ chacha20BlockLeak ws72 kn44 (kn44 + 32) ++
    [.call "poly1305_aead_mac"] ++
      poly1305AeadMacLeak tag_p ws72 aad aadLen out_ws ptLen ++
    [.call "memzero_bytes"] ++ memzeroBytesLeak ws72 72

/-- Public inputs to `aead_chacha20_poly1305_seal`: buffer addresses + public `(aadLen, ptLen)`. -/
public structure AeadSealPub where
  out_ws : BitVec 64
  kn44   : BitVec 64
  aad    : BitVec 64
  aadLen : Nat
  pt     : BitVec 64
  ptLen  : Nat

/-- Exact public leakage trace of `aead_chacha20_poly1305_seal`. -/
@[expose] public def aeadSealLeak (p : AeadSealPub) : LeakTrace :=
  aeadSealLeakAux p.out_ws p.kn44 p.aad p.aadLen p.pt p.ptLen

/-- Exact CT leakage trace of `aead_chacha20_poly1305_open` over arbitrary `ctTagLen`. -/
@[expose] public def aeadOpenLeakAux
    (out_ws kn44 aad : BitVec 64) (aadLen : Nat) (ct_tag : BitVec 64) (ctTagLen : Nat) :
    LeakTrace :=
  if ctTagLen < 16 then
    [.branch true]
  else
    let ctLen := ctTagLen - 16
    if aeadMaxPtLen < ctLen then
      [.branch false, .branch true]
    else
      let tag_in := ct_tag + BitVec.ofNat 64 ctLen
      let ws72 := out_ws + BitVec.ofNat 64 ctLen
      let calc_tag := ws72 + 72
      [.branch false, .branch false] ++
      [.call "chacha20_block"] ++ chacha20BlockLeak ws72 kn44 (kn44 + 32) ++
      [.call "poly1305_aead_mac"] ++
        poly1305AeadMacLeak calc_tag ws72 aad aadLen ct_tag ctLen ++
      [.call "ct_eq16"] ++ ctEq16Leak tag_in calc_tag ++
      [.call "chacha20_xor_core"] ++ chacha20XorCoreLeak out_ws ws72 ct_tag ctLen kn44 ++
      [.call "ct_mask_bytes"] ++ ctMaskBytesLeak out_ws ctLen ++
      [.call "memzero_bytes"] ++ memzeroBytesLeak ws72 88

/-- Public inputs to `aead_chacha20_poly1305_open`: buffer addresses + public `(aadLen, ctLen)`. -/
public structure AeadOpenPub where
  out_ws : BitVec 64
  kn44   : BitVec 64
  aad    : BitVec 64
  aadLen : Nat
  ct_tag : BitVec 64
  ctLen  : Nat

/-- Exact public leakage trace of `aead_chacha20_poly1305_open`. -/
@[expose] public def aeadOpenLeak (p : AeadOpenPub) : LeakTrace :=
  aeadOpenLeakAux p.out_ws p.kn44 p.aad p.aadLen p.ct_tag (p.ctLen + 16)

@[expose] public def ctEnvEntry (targetAs targetRs : List Ty)
    (spec : SpecG LeakTrace targetAs targetRs) (as rs : List Ty) : SpecG LeakTrace as rs :=
  if h : as = targetAs ∧ rs = targetRs then
    h.1 ▸ h.2 ▸ spec
  else
    fun _ _ _ _ _ => False

/-- Complete, exact compositional CT environment `chaChaPolyCtEnv` covering all `16` functions in
`chaChaPolyMod` with real microarchitectural leakage traces (`0` stubs!). -/
@[expose] public def chaChaPolyCtEnv : WpEnvG LeakTrace where
  call
    | "ct_eq16", as, rs => ctEnvEntry [i64, i64] [i64]
        (fun (pa, pb, ()) m tr Q _ =>
          ∃ R, (region pa 16 ⋆ region pb 16 ⋆ R) m ∧
            ∀ (rc : BitVec 64) m', (region pa 16 ⋆ region pb 16 ⋆ R) m' →
              Q (rc, ()) m' (tr ++ ctEq16Leak pa pb)) as rs
    | "memzero_bytes", as, rs => ctEnvEntry [i64, i64] []
        (fun (buf, len, ()) m tr Q _ =>
          ∃ (n : Nat) (R : Mem 64 → Prop), n < 2 ^ 64 ∧ len = BitVec.ofNat 64 n ∧
            (region buf n ⋆ R) m ∧
            ∀ m', (region buf n ⋆ R) m' → Q () m' (tr ++ memzeroBytesLeak buf n)) as rs
    | "ct_mask_bytes", as, rs => ctEnvEntry [i64, i64, .bool] []
        (fun (buf, len, _, ()) m tr Q _ =>
          ∃ (n : Nat) (R : Mem 64 → Prop), n < 2 ^ 64 ∧ len = BitVec.ofNat 64 n ∧
            (region buf n ⋆ R) m ∧
            ∀ m', (region buf n ⋆ R) m' → Q () m' (tr ++ ctMaskBytesLeak buf n)) as rs
    | "poly1305_blocks", as, rs => ctEnvEntry [i64, i64, i64, i64] []
        (fun (st24, ptr, nblocks, key16, ()) m tr Q _ =>
          ∃ (nb : Nat) (R : Mem 64 → Prop), 16 * nb < 2 ^ 64 ∧
            nblocks = BitVec.ofNat 64 nb ∧
            (region st24 24 ⋆ region ptr (16 * nb) ⋆ region key16 16 ⋆ R) m ∧
            ∀ m', (region st24 24 ⋆ region ptr (16 * nb) ⋆ region key16 16 ⋆ R) m' →
              Q () m' (tr ++ poly1305BlocksLeak st24 ptr nb key16)) as rs
    | "poly1305_step_block", as, rs => ctEnvEntry [i64, i64, i64, i64, i64] []
        (fun (st24, key16, _, _, _, ()) m tr Q _ =>
          ∃ R, (region st24 24 ⋆ region key16 16 ⋆ R) m ∧
            ∀ m', (region st24 24 ⋆ region key16 16 ⋆ R) m' →
              Q () m' (tr ++ poly1305StepBlockLeak st24 key16)) as rs
    | "poly1305_horner_tail", as, rs => ctEnvEntry [i64, i64, i64, i64] []
        (fun (ptr, rem, _, out16, ()) m tr Q _ =>
          ∃ (r : Nat) (R : Mem 64 → Prop), 1 ≤ r ∧ r < 2 ^ 64 ∧
            rem = BitVec.ofNat 64 r ∧
            (region ptr r ⋆ region out16 16 ⋆ R) m ∧
            ∀ m', (region ptr r ⋆ region out16 16 ⋆ R) m' →
              Q () m' (tr ++ poly1305HornerTailLeak ptr r out16)) as rs
    | "poly1305_finish", as, rs => ctEnvEntry [i64, i64, i64] []
        (fun (tag16, st24, key32, ()) m tr Q _ =>
          ∃ R, (region tag16 16 ⋆ region st24 24 ⋆ region key32 32 ⋆ R) m ∧
            ∀ m', (region tag16 16 ⋆ region st24 24 ⋆ region key32 32 ⋆ R) m' →
              Q () m' (tr ++ poly1305FinishLeak tag16 st24 key32)) as rs
    | "poly1305_feed_padded", as, rs => ctEnvEntry [i64, i64, i64] []
        (fun (ws72, ptr, len, ()) m tr Q _ =>
          ∃ (n : Nat) (R : Mem 64 → Prop), n < 2 ^ 64 ∧ len = BitVec.ofNat 64 n ∧
            (region ws72 72 ⋆ region ptr n ⋆ R) m ∧
            ∀ m', (region ws72 72 ⋆ region ptr n ⋆ R) m' →
              Q () m' (tr ++ poly1305FeedPaddedLeak ws72 ptr n)) as rs
    | "poly1305_aead_mac", as, rs => ctEnvEntry [i64, i64, i64, i64, i64, i64] []
        (fun (tag16, ws72, aad, aad_len, ct, ct_len, ()) m tr Q _ =>
          ∃ (na nc : Nat) (R : Mem 64 → Prop), na < 2 ^ 64 ∧ nc < 2 ^ 64 ∧
            aad_len = BitVec.ofNat 64 na ∧ ct_len = BitVec.ofNat 64 nc ∧
            (region tag16 16 ⋆ region ws72 72 ⋆ region aad na ⋆ region ct nc ⋆ R) m ∧
            ∀ m', (region tag16 16 ⋆ region ws72 72 ⋆ region aad na ⋆ region ct nc ⋆ R) m' →
              Q () m' (tr ++ poly1305AeadMacLeak tag16 ws72 aad na ct nc)) as rs
    | "chacha_qr_mem", as, rs => ctEnvEntry [i64, i64, i64, i64, i64] []
        (fun (buf, oa, ob, oc, od, ()) m tr Q _ =>
          ∃ (ia ib ic id : Nat) (R : Mem 64 → Prop),
            ia < 16 ∧ ib < 16 ∧ ic < 16 ∧ id < 16 ∧
            oa = BitVec.ofNat 64 (4 * ia) ∧ ob = BitVec.ofNat 64 (4 * ib) ∧
            oc = BitVec.ofNat 64 (4 * ic) ∧ od = BitVec.ofNat 64 (4 * id) ∧
            (region buf 64 ⋆ R) m ∧
            ∀ m', (region buf 64 ⋆ R) m' →
              Q () m' (tr ++ chachaQrMemLeak buf ia ib ic id)) as rs
    | "chacha20_block", as, rs => ctEnvEntry [i64, i64, i32, i64] []
        (fun (out64, key32, _, nonce12, ()) m tr Q _ =>
          ∃ R, (region out64 64 ⋆ region key32 32 ⋆ region nonce12 12 ⋆ R) m ∧
            ∀ m', (region out64 64 ⋆ region key32 32 ⋆ region nonce12 12 ⋆ R) m' →
              Q () m' (tr ++ chacha20BlockLeak out64 key32 nonce12)) as rs
    | "chacha20_xor_core", as, rs => ctEnvEntry [i64, i64, i64, i64, i64, i32] []
        (fun (out, ks64, inp, len, kn44, _, ()) m tr Q _ =>
          ∃ (n : Nat) (R : Mem 64 → Prop), n < 2 ^ 64 ∧ len = BitVec.ofNat 64 n ∧
            (region out n ⋆ region ks64 64 ⋆ region inp n ⋆ region kn44 44 ⋆ R) m ∧
            ∀ m', (region out n ⋆ region ks64 64 ⋆ region inp n ⋆ region kn44 44 ⋆ R) m' →
              Q () m' (tr ++ chacha20XorCoreLeak out ks64 inp n kn44)) as rs
    | "poly1305_mac", as, rs => ctEnvEntry [i64, i64, i64, i64, i64] [i64]
        (fun (tag_ws, key32, key_len, msg, msg_len, ()) m tr Q _ =>
          ∃ (kLen n : Nat) (R : Mem 64 → Prop),
            kLen < 2 ^ 64 ∧ n < 2 ^ 64 ∧
            key_len = BitVec.ofNat 64 kLen ∧ msg_len = BitVec.ofNat 64 n ∧
            (kLen = 32 → (region tag_ws 56 ⋆ region key32 32 ⋆ region msg n ⋆ R) m) ∧
            ∀ (rc : BitVec 64) m',
              (kLen = 32 → (region tag_ws 56 ⋆ region key32 32 ⋆ region msg n ⋆ R) m') →
              Q (rc, ()) m' (tr ++ poly1305MacLeak tag_ws key32 kLen msg n)) as rs
    | "chacha20_xor", as, rs => ctEnvEntry [i64, i64, i64, i64, i64, i64] [i64]
        (fun (out, ks64, knc48, knc_len, inp, len, ()) m tr Q _ =>
          ∃ (kLen n : Nat) (R : Mem 64 → Prop),
            kLen < 2 ^ 64 ∧ n < 2 ^ 64 ∧
            knc_len = BitVec.ofNat 64 kLen ∧ len = BitVec.ofNat 64 n ∧
            (kLen = 48 → (region out n ⋆ region ks64 64 ⋆ region knc48 48 ⋆ region inp n ⋆ R) m) ∧
            ∀ (rc : BitVec 64) m',
              (kLen = 48 →
                (region out n ⋆ region ks64 64 ⋆ region knc48 48 ⋆ region inp n ⋆ R) m') →
              Q (rc, ()) m' (tr ++ chacha20XorLeak out ks64 knc48 kLen inp n)) as rs
    | "aead_chacha20_poly1305_seal", as, rs => ctEnvEntry [i64, i64, i64, i64, i64, i64] [i64]
        (fun (out_ws, kn44, aad, aad_len, pt, pt_len, ()) m tr Q _ =>
          (aeadMaxPtLen < pt_len.toNat ∧
            ∀ (rc : BitVec 64),
              Q (rc, ()) m (tr ++ aeadSealLeakAux out_ws kn44 aad 0 pt pt_len.toNat)) ∨
          ∃ (aadLen ptLen : Nat) (R : Mem 64 → Prop),
            aadLen < 2 ^ 64 ∧ ptLen ≤ aeadMaxPtLen ∧ ptLen + 88 ≤ 2 ^ 64 ∧
            aad_len = BitVec.ofNat 64 aadLen ∧ pt_len = BitVec.ofNat 64 ptLen ∧
            (region out_ws (ptLen + 88) ⋆ region kn44 44 ⋆
              region aad aadLen ⋆ region pt ptLen ⋆ R) m ∧
            ∀ (rc : BitVec 64) m',
              (region out_ws (ptLen + 88) ⋆ region kn44 44 ⋆
                region aad aadLen ⋆ region pt ptLen ⋆ R) m' →
              Q (rc, ()) m' (tr ++ aeadSealLeakAux out_ws kn44 aad aadLen pt ptLen)) as rs
    | "aead_chacha20_poly1305_open", as, rs => ctEnvEntry [i64, i64, i64, i64, i64, i64] [i64]
        (fun (out_ws, kn44, aad, aad_len, ct_tag, ct_tag_len, ()) m tr Q _ =>
          ((ct_tag_len.toNat < 16 ∨ 16 + aeadMaxPtLen < ct_tag_len.toNat) ∧
            ∀ (rc : BitVec 64),
              Q (rc, ()) m (tr ++ aeadOpenLeakAux out_ws kn44 aad 0 ct_tag ct_tag_len.toNat)) ∨
          ∃ (aadLen ctLen : Nat) (R : Mem 64 → Prop),
            aadLen < 2 ^ 64 ∧ ctLen ≤ aeadMaxPtLen ∧ ctLen + 88 ≤ 2 ^ 64 ∧
            aad_len = BitVec.ofNat 64 aadLen ∧ ct_tag_len = BitVec.ofNat 64 (ctLen + 16) ∧
            (region out_ws (ctLen + 88) ⋆ region kn44 44 ⋆
              region aad aadLen ⋆ region ct_tag (ctLen + 16) ⋆ R) m ∧
            ∀ (rc : BitVec 64) m',
              (region out_ws (ctLen + 88) ⋆ region kn44 44 ⋆
                region aad aadLen ⋆ region ct_tag (ctLen + 16) ⋆ R) m' →
              Q (rc, ()) m'
                (tr ++ aeadOpenLeakAux out_ws kn44 aad aadLen ct_tag (ctLen + 16))) as rs
    | _, _, _ => fun _ _ _ _ _ => False

/-! ## 4. CT Soundness & `Func.IsCT` for Lower Leaf & Callee Functions (`1..12`) -/

/-- CT soundness of `ct_eq16`: exact 4-load trace, preserves secret memory regions. -/
public theorem ctEq16_ct_sound (Γ : WpEnvG LeakTrace) :
    ∀ args m tr Q X,
      chaChaPolyCtEnv.call "ct_eq16" [i64, i64] [i64] args m tr Q X →
      Func.wpGen ObsSem.ct Γ ctEq16Body args m tr Q X := by
  rintro ⟨pa, pb, ⟨⟩⟩ m tr Q X ⟨R, hm, hQ⟩
  have h16 : 16 ≤ 2 ^ 64 := le_pow64_of_le64 (by decide)
  have hmA : (region pa 16 ⋆ (region pb 16 ⋆ R)) m := by fperm hm
  have hmB : (region pb 16 ⋆ (region pa 16 ⋆ R)) m := by fperm hm
  dsimp only [Func.wpGen, ctEq16Body]
  refine wpGen_ct_load_region (Or.inr (Or.inr rfl)) hmA (off := 0) (by simp) (by decide) h16
    fun _ => ?_
  frecipe csp
  refine wpGen_ct_load_region (Or.inr (Or.inr rfl)) hmA (off := 8) rfl (by decide) h16
    fun _ => ?_
  refine wpGen_ct_load_region (Or.inr (Or.inr rfl)) hmB (off := 0) (by simp) (by decide) h16
    fun _ => ?_
  frecipe csp
  refine wpGen_ct_load_region (Or.inr (Or.inr rfl)) hmB (off := 8) rfl (by decide) h16
    fun _ => ?_
  frecipe csp
  dsimp only [wpGen, vals, Arg.val]
  simpa only [ctEq16Leak, List.append_assoc, List.cons_append, List.nil_append] using hQ _ m hm

/-- `ct_eq16` satisfies SmoothCT `Func.IsCT` for arbitrary secret 16-byte tags (`0` branches). -/
public theorem ctEq16_isCT (Γ : WpEnvG LeakTrace) :
    Func.IsCT (Pub := BitVec 64 × BitVec 64) (Sec := Mem 64)
      Γ ctEq16Body
      (fun (pa, pb) _ => (pa, pb, ()))
      (fun _ m => m)
      (fun (pa, pb) m => ∃ R, (region pa 16 ⋆ region pb 16 ⋆ R) m)
      (fun (pa, pb) => ctEq16Leak pa pb) := by
  rintro ⟨pa, pb⟩ m tr₀ ⟨R, hm⟩
  exact ctEq16_ct_sound Γ (pa, pb, ()) m tr₀ _ _ ⟨R, hm, fun _ _ _ => rfl⟩

/-- Two-run secret-tag noninterference for `ct_eq16`. -/
public theorem ctEq16_noninterference (Γ : WpEnvG LeakTrace) (pa pb : BitVec 64)
    {m₁ m₂ : Mem 64}
    (hv₁ : ∃ R, (region pa 16 ⋆ region pb 16 ⋆ R) m₁)
    (hv₂ : ∃ R, (region pa 16 ⋆ region pb 16 ⋆ R) m₂) :
    ∃ L : LeakTrace,
      ctEq16Body.wpGen ObsSem.ct Γ (pa, pb, ()) m₁ []
        (fun _ _ tr => tr = L) (fun _ _ _ _ _ => False) ∧
      ctEq16Body.wpGen ObsSem.ct Γ (pa, pb, ()) m₂ []
        (fun _ _ tr => tr = L) (fun _ _ _ _ _ => False) :=
  Func.ct_noninterference (pub := (pa, pb)) (ctEq16_isCT Γ) hv₁ hv₂

/-- Conjoined functional correctness + DOIT constant-time theorem for `ct_eq16`. -/
public theorem ctEq16_functional_and_ct (Γ_fn : Env) (Γ_ct : WpEnvG LeakTrace)
    (pa pb : BitVec 64) (bsA bsB : List UInt8) (R : Mem 64 → Prop) (m : Mem 64)
    (hA : bsA.length = 16) (hB : bsB.length = 16)
    (hm : (Eq (bsA.At pa) ⋆ Eq (bsB.At pb) ⋆ R) m) :
    ctEq16Body.wpGen (ObsSem.plain.prod ObsSem.ct) ((WpEnvG.ofEnv Γ_fn).Prod Γ_ct)
      (pa, pb, ()) m ((), [])
      (fun (r, ()) m' w =>
        (r = if ctEq16 bsA bsB then 1#64 else 0#64) ∧
        (Eq (bsA.At pa) ⋆ Eq (bsB.At pb) ⋆ R) m' ∧
        w.2 = ctEq16Leak pa pb)
      (fun _ _ _ _ _ => False) := by
  have hwp := ctEq16_wp Γ_fn (pa, pb, ()) m
    (fun (r, ()) m' =>
      (r = if ctEq16 bsA bsB then 1#64 else 0#64) ∧ (Eq (bsA.At pa) ⋆ Eq (bsB.At pb) ⋆ R) m')
    (fun _ _ _ _ => False) ⟨bsA, bsB, R, hA, hB, hm, fun m' hm' => ⟨rfl, hm'⟩⟩
  have hm1 := eq_At_to_region hA (by fperm hm : (Eq (bsA.At pa) ⋆ (Eq (bsB.At pb) ⋆ R)) m)
  have hm2 := eq_At_to_region hB (by fperm hm1 : (Eq (bsB.At pb) ⋆ (region pa 16 ⋆ R)) m)
  have hct := ctEq16_isCT Γ_ct (pa, pb) m [] ⟨R, by fperm hm2⟩
  have hcomb := Func.wp_and_ct_conj ctEq16Body_wf hwp (by simpa using hct)
  exact Func.wpGen_conseq (ObsSem.prod_mono ObsSem.plain_mono ObsSem.ct_mono)
    (fun _ _ _ _ _ _ _ _ h => h) ctEq16Body_wf
    (fun (r, ()) m' w ⟨⟨hr, hm'⟩, htr⟩ => ⟨hr, hm', htr⟩)
    (fun _ _ _ _ _ ⟨hf, _⟩ => False.elim hf) hcomb

/-- CT soundness of `memzero_bytes`: trace depends solely on `(buf, n)`. -/
public theorem memzeroBytes_ct_sound (Γ : WpEnvG LeakTrace) :
    ∀ args m tr Q X,
      chaChaPolyCtEnv.call "memzero_bytes" [i64, i64] [] args m tr Q X →
      Func.wpGen ObsSem.ct Γ memzeroBytesBody args m tr Q X := by
  rintro ⟨buf, len, ⟨⟩⟩ m tr₀ Q X ⟨n, R, hnLt, rfl, hm, hQ⟩
  dsimp only [Func.wpGen, memzeroBytesBody]
  frecipe csp
  rw [wpGen_ct_jnz_eq]; dsimp only [Arg.val]
  rcases Nat.eq_zero_or_pos n with rfl | hpos
  · refine ⟨fun _ => ?_, fun h => Bool.noConfusion h⟩
    dsimp only [wpGen]
    simpa [memzeroBytesLeak, List.append_assoc] using hQ m hm
  · have hne0 : (BitVec.ofNat 64 n == (0 : BitVec 64)) = false := by
      rw [show (0 : BitVec 64) = BitVec.ofNat 64 0 from rfl,
        bv64_beq_const_iff n 0 hnLt (by decide)]
      simp [Nat.ne_of_gt hpos]
    rw [hne0]
    refine ⟨fun h => False.elim (Bool.false_ne_true h), fun _ => ?_⟩
    have hnB0 : (n == 0) = false := by simp [Nat.ne_of_gt hpos]
    refine wpGen_loop_break_group
      (fun () m' tr' => (region buf n ⋆ R) m' ∧ tr' = tr₀ ++ memzeroBytesLeak buf n)
      (fun rem (i, ()) m1 tr1 => ∃ k : Nat, k < n ∧ rem = n - 1 - k ∧
        i = BitVec.ofNat 64 k ∧ (region buf n ⋆ R) m1 ∧
        tr1 ++ memzeroBytesLoopLeak buf n (n - k) = tr₀ ++ memzeroBytesLeak buf n)
      (fun _ () m' tr' ⟨hm', htr⟩ => by
        simp only [Blocks.get_here]; dsimp only [wpGen]; exact htr ▸ hQ m' hm')
      (fun B L rem ⟨i, ⟨⟩⟩ m1 tr1 hB hL ⟨k, hk, hrem, hi, hm1, htr1⟩ => ?_)
      (fun B L _ hL => by
        dsimp only [wpGen, ObsSem.ct, vals, Arg.val]
        refine hL (n - 1) (0#64, ()) m (tr₀ ++ [.branch false])
          ⟨0, hpos, rfl, rfl, hm, by simp [memzeroBytesLeak, hnB0, List.append_assoc]⟩)
    subst hi
    simp only [Blocks.get_here]
    frecipe csp
    have hi8 : i8.bytes = 1 := rfl
    refine wpGen_ct_store_region (Or.inl rfl) hm1 (off := k) rfl (by rw [hi8]; exact hk)
      (Nat.le_of_lt hnLt) fun m2 hm2 => ?_
    frecipe csp
    rw [wpGen_ct_jnz_eq]; dsimp only [Arg.val]
    obtain ⟨hi1, hult⟩ := bv64_cultl_decide1 hnLt hk
    rw [show BitVec.ofNat 64 k + (1 : BitVec 64) = BitVec.ofNat 64 (k + 1) from hi1,
      show (BitVec.ofNat 64 (k + 1)).ult (BitVec.ofNat 64 n) = decide (k + 1 < n) from hult]
    have hloopUnfold : memzeroBytesLoopLeak buf n (n - k) =
        [.store i8 (buf + BitVec.ofNat 64 k), .branch (decide (k + 1 < n))] ++
          memzeroBytesLoopLeak buf n (n - (k + 1)) := by
      have hnk : n - k = (n - (k + 1)) + 1 := n_sub_eq_succ hk
      conv => lhs; rw [hnk, memzeroBytesLoopLeak]
      have hsub : n - (n - (k + 1) + 1) = k := n_sub_sub_succ hk
      simp only [hsub]
    rw [hloopUnfold, ← List.append_assoc] at htr1
    refine ⟨fun hmore => ?_, fun hdone => ?_⟩
    · have hk1 : k + 1 < n := of_decide_eq_true hmore
      dsimp only [wpGen, ObsSem.ct, vals, Arg.val]
      refine hL (n - 1 - (k + 1)) (BitVec.ofNat 64 (k + 1), ()) m2 _ (hrem ▸ dec_sub1_lt hk1)
        ⟨k + 1, hk1, rfl, rfl, hm2, ?_⟩
      simpa only [List.append_assoc, List.cons_append, List.nil_append] using htr1
    · have hsub0 : n - (k + 1) = 0 := n_sub_zero_of_not_lt (of_decide_eq_false hdone)
      dsimp only [wpGen, ObsSem.ct, vals, Arg.val]
      refine hB () m2 _ ⟨hm2, ?_⟩
      rw [hsub0, memzeroBytesLoopLeak, List.append_nil] at htr1
      simpa only [List.append_assoc, List.cons_append, List.nil_append] using htr1

/-- `memzero_bytes` satisfies SmoothCT `Func.IsCT`. -/
public theorem memzeroBytes_isCT (Γ : WpEnvG LeakTrace) :
    Func.IsCT (Pub := BitVec 64 × Nat) (Sec := Mem 64)
      Γ memzeroBytesBody
      (fun (buf, n) _ => (buf, BitVec.ofNat 64 n, ()))
      (fun _ m => m)
      (fun (buf, n) m => n < 2 ^ 64 ∧ ∃ R, (region buf n ⋆ R) m)
      (fun (buf, n) => memzeroBytesLeak buf n) := by
  rintro ⟨buf, n⟩ m tr₀ ⟨hn, R, hm⟩
  exact memzeroBytes_ct_sound Γ (buf, BitVec.ofNat 64 n, ()) m tr₀ _ _
    ⟨n, R, hn, rfl, hm, fun _ _ => rfl⟩

/-- CT soundness of `ct_mask_bytes`: authentication `keep` is never branched on. -/
public theorem ctMaskBytes_ct_sound (Γ : WpEnvG LeakTrace) :
    ∀ args m tr Q X,
      chaChaPolyCtEnv.call "ct_mask_bytes" [i64, i64, .bool] [] args m tr Q X →
      Func.wpGen ObsSem.ct Γ ctMaskBytesBody args m tr Q X := by
  rintro ⟨buf, len, keep, ⟨⟩⟩ m tr₀ Q X ⟨n, R, hnLt, rfl, hm, hQ⟩
  dsimp only [Func.wpGen, ctMaskBytesBody]
  frecipe csp
  rw [wpGen_ct_jnz_eq]; dsimp only [Arg.val]
  rcases Nat.eq_zero_or_pos n with rfl | hpos
  · refine ⟨fun _ => ?_, fun h => Bool.noConfusion h⟩
    dsimp only [wpGen]
    simpa [ctMaskBytesLeak, List.append_assoc] using hQ m hm
  · have hne0 : (BitVec.ofNat 64 n == (0 : BitVec 64)) = false := by
      rw [show (0 : BitVec 64) = BitVec.ofNat 64 0 from rfl,
        bv64_beq_const_iff n 0 hnLt (by decide)]
      simp [Nat.ne_of_gt hpos]
    rw [hne0]
    refine ⟨fun h => False.elim (Bool.false_ne_true h), fun _ => ?_⟩
    have hnB0 : (n == 0) = false := by simp [Nat.ne_of_gt hpos]
    refine wpGen_loop_break_group
      (fun () m' tr' => (region buf n ⋆ R) m' ∧ tr' = tr₀ ++ ctMaskBytesLeak buf n)
      (fun rem (i, ()) m1 tr1 => ∃ k : Nat, k < n ∧ rem = n - 1 - k ∧
        i = BitVec.ofNat 64 k ∧ (region buf n ⋆ R) m1 ∧
        tr1 ++ ctMaskBytesLoopLeak buf n (n - k) = tr₀ ++ ctMaskBytesLeak buf n)
      (fun _ () m' tr' ⟨hm', htr⟩ => by
        simp only [Blocks.get_here]; dsimp only [wpGen]; exact htr ▸ hQ m' hm')
      (fun B L rem ⟨i, ⟨⟩⟩ m1 tr1 hB hL ⟨k, hk, hrem, hi, hm1, htr1⟩ => ?_)
      (fun B L _ hL => by
        dsimp only [wpGen, ObsSem.ct, vals, Arg.val]
        refine hL (n - 1) (0#64, ()) m (tr₀ ++ [.branch false])
          ⟨0, hpos, rfl, rfl, hm, by simp [ctMaskBytesLeak, hnB0, List.append_assoc]⟩)
    subst hi
    simp only [Blocks.get_here]
    frecipe csp
    have hi8 : i8.bytes = 1 := rfl
    refine wpGen_ct_load_region (Or.inl rfl) hm1 (off := k) rfl (by rw [hi8]; exact hk)
      (Nat.le_of_lt hnLt) fun v => ?_
    frecipe csp
    refine wpGen_ct_store_region (Or.inl rfl) hm1 (off := k) rfl (by rw [hi8]; exact hk)
      (Nat.le_of_lt hnLt) fun m2 hm2 => ?_
    frecipe csp
    rw [wpGen_ct_jnz_eq]; dsimp only [Arg.val]
    obtain ⟨hi1, hult⟩ := bv64_cultl_decide1 hnLt hk
    rw [show BitVec.ofNat 64 k + (1 : BitVec 64) = BitVec.ofNat 64 (k + 1) from hi1,
      show (BitVec.ofNat 64 (k + 1)).ult (BitVec.ofNat 64 n) = decide (k + 1 < n) from hult]
    have hloopUnfold : ctMaskBytesLoopLeak buf n (n - k) =
        [.load i8 (buf + BitVec.ofNat 64 k), .store i8 (buf + BitVec.ofNat 64 k),
          .branch (decide (k + 1 < n))] ++ ctMaskBytesLoopLeak buf n (n - (k + 1)) := by
      have hnk : n - k = (n - (k + 1)) + 1 := n_sub_eq_succ hk
      conv => lhs; rw [hnk, ctMaskBytesLoopLeak]
      have hsub : n - (n - (k + 1) + 1) = k := n_sub_sub_succ hk
      simp only [hsub]
    rw [hloopUnfold, ← List.append_assoc] at htr1
    refine ⟨fun hmore => ?_, fun hdone => ?_⟩
    · have hk1 : k + 1 < n := of_decide_eq_true hmore
      dsimp only [wpGen, ObsSem.ct, vals, Arg.val]
      refine hL (n - 1 - (k + 1)) (BitVec.ofNat 64 (k + 1), ()) m2 _ (hrem ▸ dec_sub1_lt hk1)
        ⟨k + 1, hk1, rfl, rfl, hm2, ?_⟩
      simpa only [List.append_assoc, List.cons_append, List.nil_append] using htr1
    · have hsub0 : n - (k + 1) = 0 := n_sub_zero_of_not_lt (of_decide_eq_false hdone)
      dsimp only [wpGen, ObsSem.ct, vals, Arg.val]
      refine hB () m2 _ ⟨hm2, ?_⟩
      rw [hsub0, ctMaskBytesLoopLeak, List.append_nil] at htr1
      simpa only [List.append_assoc, List.cons_append, List.nil_append] using htr1

/-- `ct_mask_bytes` satisfies SmoothCT `Func.IsCT`. -/
public theorem ctMaskBytes_isCT (Γ : WpEnvG LeakTrace) :
    Func.IsCT (Pub := BitVec 64 × Nat) (Sec := Bool × Mem 64)
      Γ ctMaskBytesBody
      (fun (buf, n) (keep, _) => (buf, BitVec.ofNat 64 n, keep, ()))
      (fun _ (_, m) => m)
      (fun (buf, n) (_, m) => n < 2 ^ 64 ∧ ∃ R, (region buf n ⋆ R) m)
      (fun (buf, n) => ctMaskBytesLeak buf n) := by
  rintro ⟨buf, n⟩ ⟨keep, m⟩ tr₀ ⟨hn, R, hm⟩
  exact ctMaskBytes_ct_sound Γ (buf, BitVec.ofNat 64 n, keep, ()) m tr₀ _ _
    ⟨n, R, hn, rfl, hm, fun _ _ => rfl⟩

/-- CT soundness of `poly1305_blocks`: exact full-block loop trace depending only on
`(st24, ptr, nb, key16)`. -/
public theorem poly1305Blocks_ct_sound (Γ : WpEnvG LeakTrace) :
    ∀ args m tr Q X,
      chaChaPolyCtEnv.call "poly1305_blocks" [i64, i64, i64, i64] [] args m tr Q X →
      Func.wpGen ObsSem.ct Γ poly1305BlocksBody args m tr Q X := by
  rintro ⟨st24, ptr, nblocks, key16, ⟨⟩⟩ m tr₀ Q X ⟨nb, R, hnb16, rfl, hm, hQ⟩
  have hnbLt : nb < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_left nb (by decide)) hnb16
  dsimp only [Func.wpGen, poly1305BlocksBody]
  frecipe csp
  rw [wpGen_ct_jnz_eq]; dsimp only [Arg.val]
  rcases Nat.eq_zero_or_pos nb with rfl | hpos
  · refine ⟨fun _ => ?_, fun h => Bool.noConfusion h⟩
    dsimp only [wpGen]
    simpa [poly1305BlocksLeak, List.append_assoc] using hQ m hm
  · have hne0 : (BitVec.ofNat 64 nb == (0 : BitVec 64)) = false := by
      rw [show (0 : BitVec 64) = BitVec.ofNat 64 0 from rfl,
        bv64_beq_const_iff nb 0 hnbLt (by decide)]
      simp [Nat.ne_of_gt hpos]
    rw [hne0]
    refine ⟨fun h => False.elim (Bool.false_ne_true h), fun _ => ?_⟩
    have hnbB0 : (nb == 0) = false := by simp [Nat.ne_of_gt hpos]
    have h24 : 24 ≤ 2 ^ 64 := le_pow64_of_le64 (by decide)
    have h16 : 16 ≤ 2 ^ 64 := le_pow64_of_le64 (by decide)
    have hmSt : (region st24 24 ⋆ (region ptr (16 * nb) ⋆ region key16 16 ⋆ R)) m := by fperm hm
    have hmK : (region key16 16 ⋆ (region st24 24 ⋆ region ptr (16 * nb) ⋆ R)) m := by fperm hm
    dsimp only [poly1305ClampK]
    refine wpGen_ct_load_region (Or.inr (Or.inr rfl)) hmK (off := 0) (by simp) (by decide) h16
      fun _ => ?_
    frecipe csp
    refine wpGen_ct_load_region (Or.inr (Or.inr rfl)) hmK (off := 8) rfl (by decide) h16
      fun _ => ?_
    frecipe csp
    refine wpGen_ct_load_region (Or.inr (Or.inr rfl)) hmSt (off := 0) (by simp) (by decide) h24
      fun h0_0 => ?_
    frecipe csp
    refine wpGen_ct_load_region (Or.inr (Or.inr rfl)) hmSt (off := 8) rfl (by decide) h24
      fun h1_0 => ?_
    frecipe csp
    refine wpGen_ct_load_region (Or.inr (Or.inr rfl)) hmSt (off := 16) rfl (by decide) h24
      fun h2_0 => ?_
    let sfx : LeakTrace := [.store i64 st24, .store i64 (st24 + 8), .store i64 (st24 + 16)]
    refine wpGen_loop_break_group
      (fun (_, _, _, ()) m' tr' =>
        (region st24 24 ⋆ region ptr (16 * nb) ⋆ region key16 16 ⋆ R) m' ∧
        tr' ++ sfx = tr₀ ++ poly1305BlocksLeak st24 ptr nb key16)
      (fun r (cp, rem, _, _, _, ()) m1 tr1 => ∃ k : Nat, k < nb ∧ r = nb - 1 - k ∧
        cp = ptr + BitVec.ofNat 64 (16 * k) ∧ rem = BitVec.ofNat 64 (nb - k) ∧
        (region st24 24 ⋆ region ptr (16 * nb) ⋆ region key16 16 ⋆ R) m1 ∧
        tr1 ++ poly1305BlocksLoopLeak ptr nb (nb - k) ++ sfx =
          tr₀ ++ poly1305BlocksLeak st24 ptr nb key16)
      (fun _ ⟨_, _, _, ⟨⟩⟩ m' tr' ⟨hm', htr⟩ => by
        simp only [Blocks.get_here]
        have hm'St : (region st24 24 ⋆ (region ptr (16 * nb) ⋆ region key16 16 ⋆ R)) m' := by
          fperm hm'
        refine wpGen_ct_store_region (Or.inr (Or.inr rfl)) hm'St (off := 0) (by simp) (by decide)
          h24 fun m1 hm1 => ?_
        refine wpGen_ct_store_region (Or.inr (Or.inr rfl)) hm1 (off := 8) rfl (by decide) h24
          fun m2 hm2 => ?_
        refine wpGen_ct_store_region (Or.inr (Or.inr rfl)) hm2 (off := 16) rfl (by decide) h24
          fun m3 hm3 => ?_
        dsimp only [wpGen, vals, Arg.val]
        have hm3' : (region st24 24 ⋆ region ptr (16 * nb) ⋆ region key16 16 ⋆ R) m3 := by fperm hm3
        simpa only [sfx, List.append_assoc, List.cons_append, List.nil_append, htr] using
          hQ m3 hm3')
      (fun B L r ⟨cp, rem, h0, h1, h2, ⟨⟩⟩ m1 tr1 hB hL ⟨k, hk, hr, hcp, hrem, hm1, htr1⟩ => ?_)
      (fun B L _ hL => by
        dsimp only [wpGen, ObsSem.ct, vals, Arg.val]
        refine hL (nb - 1) (ptr, BitVec.ofNat 64 nb, h0_0, h1_0, h2_0, ()) m _
          ⟨0, hpos, rfl, by simp, rfl, hm, ?_⟩
        rw [Nat.sub_zero]
        simp [poly1305BlocksLeak, hnbB0, sfx, List.append_assoc])
    subst hcp hrem
    simp only [Blocks.get_here]
    have hm1P : (region ptr (16 * nb) ⋆ (region st24 24 ⋆ region key16 16 ⋆ R)) m1 := by fperm hm1
    have hi64 : i64.bytes = 8 := rfl
    refine wpGen_ct_load_region (Or.inr (Or.inr rfl)) hm1P (off := 16 * k) rfl
      (by rw [hi64]; exact n_mul16_add8_le hk) (Nat.le_of_lt hnb16) fun _ => ?_
    frecipe csp
    refine wpGen_ct_load_region (Or.inr (Or.inr rfl)) hm1P (off := 16 * k + 8)
      (by exact bv_add_ofNat_ofNat ptr (16 * k) 8)
      (by rw [hi64, Nat.add_assoc]; exact n_mul16_add16_le hk) (Nat.le_of_lt hnb16) fun _ => ?_
    dsimp only [poly1305StepK]; frecipe csp
    rw [wpGen_ct_jnz_eq]; dsimp only [Arg.val]
    have hnp : ptr + BitVec.ofNat 64 (16 * k) + 16 = ptr + BitVec.ofNat 64 (16 * (k + 1)) := by
      simpa [Nat.mul_add] using bv_add_ofNat_ofNat ptr (16 * k) 16
    have hnrem : BitVec.ofNat 64 (nb - k) - 1 = BitVec.ofNat 64 (nb - (k + 1)) :=
      bv64_sub_one (nb - k) (Nat.sub_pos_of_lt hk) (Nat.lt_of_le_of_lt (Nat.sub_le nb k) hnbLt)
    have hmoreEq : ((BitVec.ofNat 64 (nb - k) - 1) != 0) = decide (k + 1 < nb) := by
      rw [hnrem, bv64_bne_zero (nb - (k + 1)) (Nat.lt_of_le_of_lt (Nat.sub_le _ _) hnbLt)]
      simp only [decide_eq_decide]
      exact ⟨fun h => Nat.lt_of_sub_pos (Nat.pos_of_ne_zero h),
        fun h => Nat.ne_of_gt (Nat.sub_pos_of_lt h)⟩
    have hloopUnfold : poly1305BlocksLoopLeak ptr nb (nb - k) =
        [ .load i64 (ptr + BitVec.ofNat 64 (16 * k)),
          .load i64 (ptr + BitVec.ofNat 64 (16 * k) + 8),
          .branch (decide (k + 1 < nb)) ] ++ poly1305BlocksLoopLeak ptr nb (nb - (k + 1)) := by
      have hnk : nb - k = (nb - (k + 1)) + 1 := n_sub_eq_succ hk
      conv => lhs; rw [hnk, poly1305BlocksLoopLeak]
      have hsub : nb - (nb - (k + 1) + 1) = k := n_sub_sub_succ hk
      simp only [hsub]
    rw [hnp, hmoreEq, hnrem]; simp only [hloopUnfold, List.append_assoc] at htr1
    refine ⟨fun hmore => ?_, fun hdone => ?_⟩
    · have hk1 : k + 1 < nb := of_decide_eq_true hmore
      dsimp only [wpGen, ObsSem.ct, vals, Arg.val]
      refine hL (nb - 1 - (k + 1)) _ m1 _ (hr ▸ dec_sub1_lt hk1)
        ⟨k + 1, hk1, rfl, rfl, rfl, hm1, ?_⟩
      simpa only [List.append_assoc, List.cons_append, List.nil_append] using htr1
    · have hsub0 : nb - (k + 1) = 0 := n_sub_zero_of_not_lt (of_decide_eq_false hdone)
      dsimp only [wpGen, ObsSem.ct, vals, Arg.val]
      refine hB _ m1 _ ⟨hm1, ?_⟩
      simp only [hsub0, poly1305BlocksLoopLeak, List.nil_append] at htr1
      simpa only [List.append_assoc, List.cons_append, List.nil_append] using htr1

/-- `poly1305_blocks` satisfies SmoothCT `Func.IsCT`. -/
public theorem poly1305Blocks_isCT (Γ : WpEnvG LeakTrace) :
    Func.IsCT (Pub := BitVec 64 × BitVec 64 × Nat × BitVec 64) (Sec := Mem 64)
      Γ poly1305BlocksBody
      (fun (st24, ptr, nb, key16) _ => (st24, ptr, BitVec.ofNat 64 nb, key16, ()))
      (fun _ m => m)
      (fun (st24, ptr, nb, key16) m => 16 * nb < 2 ^ 64 ∧
        ∃ R, (region st24 24 ⋆ region ptr (16 * nb) ⋆ region key16 16 ⋆ R) m)
      (fun (st24, ptr, nb, key16) => poly1305BlocksLeak st24 ptr nb key16) := by
  rintro ⟨st24, ptr, nb, key16⟩ m tr₀ ⟨hnb, R, hm⟩
  exact poly1305Blocks_ct_sound Γ (st24, ptr, BitVec.ofNat 64 nb, key16, ()) m tr₀ _ _
    ⟨nb, R, hnb, rfl, hm, fun _ _ => rfl⟩

/-- CT soundness of `poly1305_step_block`. -/
public theorem poly1305StepBlock_ct_sound (Γ : WpEnvG LeakTrace) :
    ∀ args m tr Q X,
      chaChaPolyCtEnv.call "poly1305_step_block" [i64, i64, i64, i64, i64] [] args m tr Q X →
      Func.wpGen ObsSem.ct Γ poly1305StepBlockBody args m tr Q X := by
  rintro ⟨st24, key16, m0, m1, m2, ⟨⟩⟩ m tr₀ Q X ⟨R, hm, hQ⟩
  have h24 : 24 ≤ 2 ^ 64 := le_pow64_of_le64 (by decide)
  have h16 : 16 ≤ 2 ^ 64 := le_pow64_of_le64 (by decide)
  have hmSt : (region st24 24 ⋆ (region key16 16 ⋆ R)) m := by fperm hm
  have hmK : (region key16 16 ⋆ (region st24 24 ⋆ R)) m := by fperm hm
  dsimp only [Func.wpGen, poly1305StepBlockBody, poly1305ClampK, poly1305StepK]
  refine wpGen_ct_load_region (Or.inr (Or.inr rfl)) hmK (off := 0) (by simp) (by decide) h16
    fun _ => ?_
  frecipe csp
  refine wpGen_ct_load_region (Or.inr (Or.inr rfl)) hmK (off := 8) rfl (by decide) h16
    fun _ => ?_
  frecipe csp
  refine wpGen_ct_load_region (Or.inr (Or.inr rfl)) hmSt (off := 0) (by simp) (by decide) h24
    fun _ => ?_
  frecipe csp
  refine wpGen_ct_load_region (Or.inr (Or.inr rfl)) hmSt (off := 8) rfl (by decide) h24
    fun _ => ?_
  frecipe csp
  refine wpGen_ct_load_region (Or.inr (Or.inr rfl)) hmSt (off := 16) rfl (by decide) h24
    fun _ => ?_
  frecipe csp
  refine wpGen_ct_store_region (Or.inr (Or.inr rfl)) hmSt (off := 0) (by simp) (by decide) h24
    fun m1 hm1 => ?_
  refine wpGen_ct_store_region (Or.inr (Or.inr rfl)) hm1 (off := 8) rfl (by decide) h24
    fun m2 hm2 => ?_
  refine wpGen_ct_store_region (Or.inr (Or.inr rfl)) hm2 (off := 16) rfl (by decide) h24
    fun m3 hm3 => ?_
  dsimp only [wpGen, vals, Arg.val]
  have hm3' : (region st24 24 ⋆ region key16 16 ⋆ R) m3 := by fperm hm3
  simpa only [poly1305StepBlockLeak, List.append_assoc, List.cons_append, List.nil_append]
    using hQ m3 hm3'

/-- `poly1305_step_block` (`umulw` + `addc` 2×64+2 limb core) satisfies `Func.IsCT`. -/
public theorem poly1305StepBlock_isCT (Γ : WpEnvG LeakTrace) :
    Func.IsCT (Pub := BitVec 64 × BitVec 64)
      (Sec := BitVec 64 × BitVec 64 × BitVec 64 × Mem 64)
      Γ poly1305StepBlockBody
      (fun (st24, key16) (m0, m1, m2, _) => (st24, key16, m0, m1, m2, ()))
      (fun _ (_, _, _, m) => m)
      (fun (st24, key16) (_, _, _, m) => ∃ R, (region st24 24 ⋆ region key16 16 ⋆ R) m)
      (fun (st24, key16) => poly1305StepBlockLeak st24 key16) := by
  rintro ⟨st24, key16⟩ ⟨m0, m1, m2, m⟩ tr₀ ⟨R, hm⟩
  exact poly1305StepBlock_ct_sound Γ (st24, key16, m0, m1, m2, ()) m tr₀ _ _ ⟨R, hm, fun _ _ => rfl⟩

/-- CT soundness of `poly1305_horner_tail`. -/
public theorem poly1305HornerTail_ct_sound (Γ : WpEnvG LeakTrace) :
    ∀ args m tr Q X,
      chaChaPolyCtEnv.call "poly1305_horner_tail" [i64, i64, i64, i64] [] args m tr Q X →
      Func.wpGen ObsSem.ct Γ poly1305HornerTailBody args m tr Q X := by
  rintro ⟨ptr, remArg, init0, out16, ⟨⟩⟩ m tr₀ Q X ⟨r, R, hr1, hrLt, rfl, hm, hQ⟩
  have h16 : 16 ≤ 2 ^ 64 := le_pow64_of_le64 (by decide)
  dsimp only [Func.wpGen, poly1305HornerTailBody]
  let sfx : LeakTrace := [.store i64 out16, .store i64 (out16 + 8)]
  refine wpGen_loop_break_group
    (fun (_, _, ()) m' tr' => (region ptr r ⋆ region out16 16 ⋆ R) m' ∧
      tr' ++ sfx = tr₀ ++ poly1305HornerTailLeak ptr r out16)
    (fun remBv (idx, _, _, ()) m1 tr1 => ∃ rem : Nat, rem < r ∧ remBv = rem ∧
      idx = BitVec.ofNat 64 (rem + 1) ∧ (region ptr r ⋆ region out16 16 ⋆ R) m1 ∧
      tr1 ++ poly1305HornerTailLoopLeak ptr (rem + 1) ++ sfx =
        tr₀ ++ poly1305HornerTailLeak ptr r out16)
    (fun _ ⟨_, _, ⟨⟩⟩ m' tr' ⟨hm', htr⟩ => by
      simp only [Blocks.get_here]
      have hmO : (region out16 16 ⋆ (region ptr r ⋆ R)) m' := by fperm hm'
      refine wpGen_ct_store_region (Or.inr (Or.inr rfl)) hmO (off := 0) (by simp) (by decide) h16
        fun m1 hm1 => ?_
      frecipe csp
      refine wpGen_ct_store_region (Or.inr (Or.inr rfl)) hm1 (off := 8) rfl (by decide) h16
        fun m2 hm2 => ?_
      dsimp only [wpGen, vals, Arg.val]
      simpa only [sfx, List.append_assoc, List.cons_append, List.nil_append, htr] using
        hQ m2 (by fperm hm2))
    (fun B L remBv ⟨idx, acc0, acc1, ⟨⟩⟩ m1 tr1 hB hL ⟨rem, hremLt, hremEq, hidx, hm1, htr1⟩ => ?_)
    (fun B L _ hL => by
      dsimp only [wpGen, ObsSem.ct, vals, Arg.val]
      refine hL (r - 1) (BitVec.ofNat 64 r, init0, 0#64, ()) m tr₀
        ⟨r - 1, Nat.sub_lt hr1 Nat.zero_lt_one, rfl, by rw [Nat.sub_add_cancel hr1], hm, ?_⟩
      rw [Nat.sub_add_cancel hr1]; simp [poly1305HornerTailLeak, sfx, List.append_assoc])
  subst hidx; simp only [Blocks.get_here]; frecipe csp
  rw [bv64_sub_one (rem + 1) (Nat.succ_pos rem) (Nat.lt_of_le_of_lt hremLt hrLt),
    Nat.add_sub_cancel]
  have hi8 : i8.bytes = 1 := rfl
  refine wpGen_ct_load_region (base := ptr) (len := r) (R := (region out16 16 ⋆ R))
    (Or.inl rfl) (by fperm hm1) (off := rem) rfl (by rw [hi8]; exact hremLt)
    (Nat.le_of_lt hrLt) fun _ => ?_
  frecipe csp; rw [wpGen_ct_jnz_eq]; dsimp only [Arg.val]
  rw [bv64_bne_zero rem (Nat.lt_trans hremLt hrLt)]
  simp only [poly1305HornerTailLoopLeak, List.append_assoc] at htr1
  refine ⟨fun hmore => ?_, fun hdone => ?_⟩
  · have hremPos : 0 < rem := Nat.pos_of_ne_zero (of_decide_eq_true hmore)
    dsimp only [wpGen, ObsSem.ct, vals, Arg.val]
    refine hL (rem - 1) (BitVec.ofNat 64 rem, _, _, ()) m1 _
      (by rw [hremEq]; exact Nat.sub_lt hremPos Nat.zero_lt_one)
      ⟨rem - 1, Nat.lt_trans (Nat.sub_lt hremPos Nat.zero_lt_one) hremLt, rfl,
        by rw [Nat.sub_add_cancel hremPos], hm1, ?_⟩
    rw [Nat.sub_add_cancel hremPos]
    simpa only [List.append_assoc, List.cons_append, List.nil_append] using htr1
  · have hrem0 : rem = 0 := Decidable.byContradiction (of_decide_eq_false hdone)
    dsimp only [wpGen, ObsSem.ct, vals, Arg.val]
    refine hB (_, _, ()) m1 _ ⟨hm1, ?_⟩
    rw [hrem0] at htr1 ⊢
    rw [poly1305HornerTailLoopLeak, List.nil_append] at htr1
    simpa only [BitVec.ofNat_eq_ofNat, List.append_assoc, List.cons_append,
      List.nil_append] using htr1

/-- `poly1305_horner_tail` satisfies SmoothCT `Func.IsCT`. -/
public theorem poly1305HornerTail_isCT (Γ : WpEnvG LeakTrace) :
    Func.IsCT (Pub := BitVec 64 × Nat × BitVec 64) (Sec := BitVec 64 × Mem 64)
      Γ poly1305HornerTailBody
      (fun (ptr, r, out16) (init0, _) => (ptr, BitVec.ofNat 64 r, init0, out16, ()))
      (fun _ (_, m) => m)
      (fun (ptr, r, out16) (_, m) =>
        1 ≤ r ∧ r < 2 ^ 64 ∧ ∃ R, (region ptr r ⋆ region out16 16 ⋆ R) m)
      (fun (ptr, r, out16) => poly1305HornerTailLeak ptr r out16) := by
  rintro ⟨ptr, r, out16⟩ ⟨init0, m⟩ tr₀ ⟨hr1, hrLt, R, hm⟩
  exact poly1305HornerTail_ct_sound Γ (ptr, BitVec.ofNat 64 r, init0, out16, ()) m tr₀ _ _
    ⟨r, R, hr1, hrLt, rfl, hm, fun _ _ => rfl⟩

/-- CT soundness of `poly1305_finish`. -/
public theorem poly1305Finish_ct_sound (Γ : WpEnvG LeakTrace) :
    ∀ args m tr Q X,
      chaChaPolyCtEnv.call "poly1305_finish" [i64, i64, i64] [] args m tr Q X →
      Func.wpGen ObsSem.ct Γ poly1305FinishBody args m tr Q X := by
  rintro ⟨tag16, st24, key32, ⟨⟩⟩ m tr₀ Q X ⟨R, hm, hQ⟩
  have h16 : 16 ≤ 2 ^ 64 := le_pow64_of_le64 (by decide)
  have h24 : 24 ≤ 2 ^ 64 := le_pow64_of_le64 (by decide)
  have h32 : 32 ≤ 2 ^ 64 := le_pow64_of_le64 (by decide)
  have hmT : (region tag16 16 ⋆ (region st24 24 ⋆ region key32 32 ⋆ R)) m := by fperm hm
  have hmSt : (region st24 24 ⋆ (region tag16 16 ⋆ region key32 32 ⋆ R)) m := by fperm hm
  have hmK : (region key32 32 ⋆ (region tag16 16 ⋆ region st24 24 ⋆ R)) m := by fperm hm
  dsimp only [Func.wpGen, poly1305FinishBody]
  refine wpGen_ct_load_region (Or.inr (Or.inr rfl)) hmSt (off := 0) (by simp) (by decide) h24
    fun _ => ?_
  frecipe csp
  refine wpGen_ct_load_region (Or.inr (Or.inr rfl)) hmSt (off := 8) rfl (by decide) h24 fun _ => ?_
  frecipe csp
  refine wpGen_ct_load_region (Or.inr (Or.inr rfl)) hmSt (off := 16) rfl (by decide) h24
    fun _ => ?_
  frecipe csp
  refine wpGen_ct_load_region (Or.inr (Or.inr rfl)) hmK (off := 16) rfl (by decide) h32 fun _ => ?_
  refine wpGen_ct_load_region (Or.inr (Or.inr rfl)) hmK (off := 24) rfl (by decide) h32 fun _ => ?_
  frecipe csp
  refine wpGen_ct_store_region (Or.inr (Or.inr rfl)) hmT (off := 0) (by simp) (by decide) h16
    fun m1 hm1 => ?_
  frecipe csp
  refine wpGen_ct_store_region (Or.inr (Or.inr rfl)) hm1 (off := 8) rfl (by decide) h16
    fun m2 hm2 => ?_
  dsimp only [wpGen, vals, Arg.val]
  simpa only [poly1305FinishLeak, List.append_assoc, List.cons_append, List.nil_append]
    using hQ m2 (by fperm hm2)

/-- `poly1305_finish` satisfies `Func.IsCT` (`0` branches on carry / prime subtraction). -/
public theorem poly1305Finish_isCT (Γ : WpEnvG LeakTrace) :
    Func.IsCT (Pub := BitVec 64 × BitVec 64 × BitVec 64) (Sec := Mem 64)
      Γ poly1305FinishBody
      (fun (tag16, st24, key32) _ => (tag16, st24, key32, ()))
      (fun _ m => m)
      (fun (tag16, st24, key32) m =>
        ∃ R, (region tag16 16 ⋆ region st24 24 ⋆ region key32 32 ⋆ R) m)
      (fun (tag16, st24, key32) => poly1305FinishLeak tag16 st24 key32) := by
  rintro ⟨tag16, st24, key32⟩ m tr₀ ⟨R, hm⟩
  exact poly1305Finish_ct_sound Γ (tag16, st24, key32, ()) m tr₀ _ _ ⟨R, hm, fun _ _ => rfl⟩

/-- CT soundness of `poly1305_feed_padded`. -/
public theorem poly1305FeedPadded_ct_sound :
    ∀ args m tr Q X,
      chaChaPolyCtEnv.call "poly1305_feed_padded" [i64, i64, i64] [] args m tr Q X →
      Func.wpGen ObsSem.ct chaChaPolyCtEnv poly1305FeedPaddedBody args m tr Q X := by
  rintro ⟨ws72, ptr, len, ⟨⟩⟩ m tr₀ Q X ⟨n, R, hnLt, rfl, hm, hQ⟩
  revert ws72 ptr hm hQ
  intro (ws72 : BitVec 64) (ptr : BitVec 64) hm hQ
  let nb := n / 16
  let rem := n % 16
  have hnbEq := feedPadded_lshr4_nat hnLt
  have hremEq : BitVec.ofNat 64 n &&& 15#64 = BitVec.ofNat 64 rem := by
    simpa only [BitVec.ofNat_eq_ofNat] using bv64_and_15 hnLt
  have hoffEq : BitVec.ofNat 64 nb <<< ((4#64).toNat % 64) = BitVec.ofNat 64 (16 * nb) := by
    simpa only [BitVec.ofNat_eq_ofNat] using
      feedPadded_shl4_nat (Nat.lt_of_le_of_lt (Nat.mul_div_le n 16) hnLt)
  have hregWs : region ws72 72 =
      (region ws72 16 ⋆ region (ws72 + 16#64) 16 ⋆ region (ws72 + 32#64) 24 ⋆
        region (ws72 + 56#64) 16) := by
    rw [show (72 : Nat) = 16 + 56 from rfl,
      region_split (le_pow64_of_le128 (by decide)),
      show (56 : Nat) = 16 + 40 from rfl,
      region_split (le_pow64_of_le128 (by decide)),
      show (40 : Nat) = 24 + 16 from rfl,
      region_split (le_pow64_of_le128 (by decide))]
    rw [show ws72 + 16#64 + 16#64 = ws72 + 32#64 from by rw [BitVec.add_assoc]; rfl,
      show ws72 + 32#64 + 24#64 = ws72 + 56#64 from by rw [BitVec.add_assoc]; rfl,
      ← sep_assoc, ← sep_assoc]
  have hregPtr : region ptr n =
      (region ptr (16 * nb) ⋆ region (ptr + BitVec.ofNat 64 (16 * nb)) rem) := by
    rw [show n = 16 * nb + rem from (Nat.div_add_mod n 16).symm]
    exact region_split (Nat.div_add_mod n 16 ▸ Nat.le_of_lt hnLt)
  dsimp only [Func.wpGen, poly1305FeedPaddedBody]
  frecipe csp
  rw [hnbEq]
  apply wpGen_ct_call_direct; dsimp only [vals, Arg.val]
  try simp only [BitVec.ofNat_eq_ofNat]
  refine ⟨nb,
    region (ws72 + 16#64) 16 ⋆ region (ws72 + 56#64) 16 ⋆
      region (ptr + BitVec.ofNat 64 (16 * nb)) rem ⋆ R,
    Nat.lt_of_le_of_lt (Nat.mul_div_le n 16) hnLt, rfl,
    by rw [hregWs, hregPtr] at hm; fperm hm,
    fun m1 hm1 => ?_⟩
  dsimp only
  frecipe csp
  rw [hremEq]
  rw [wpGen_ct_jnz_eq]; dsimp only [Arg.val]
  have hremLt64 : rem < 2 ^ 64 := Nat.lt_trans (Nat.mod_lt n (by decide)) (by decide)
  have hmoreEq : (BitVec.ofNat 64 rem != 0#64) = decide (rem ≠ 0) :=
    bv64_bne_zero rem hremLt64
  rw [hmoreEq]
  refine ⟨fun hrem => ?_, fun h0 => ?_⟩
  · have hremNe : rem ≠ 0 := of_decide_eq_true hrem
    have hremPos : 1 ≤ rem := Nat.pos_of_ne_zero hremNe
    frecipe csp
    rw [hoffEq]
    apply wpGen_ct_call_direct; dsimp only [vals, Arg.val]
    try simp only [BitVec.ofNat_eq_ofNat]
    refine ⟨rem,
      region (ws72 + 32#64) 24 ⋆ region ptr (16 * nb) ⋆ region ws72 16 ⋆
        region (ws72 + 16#64) 16 ⋆ R,
      hremPos, hremLt64, rfl, by fperm hm1,
      fun m2 hm2 => ?_⟩
    have hm2T : (region (ws72 + 56#64) 16 ⋆ (region (ptr + BitVec.ofNat 64 (16 * nb)) rem ⋆
        region (ws72 + 32#64) 24 ⋆ region ptr (16 * nb) ⋆ region ws72 16 ⋆
        region (ws72 + 16#64) 16 ⋆ R)) m2 := by fperm hm2
    have h16 : 16 ≤ 2 ^ 64 := le_pow64_of_le64 (by decide)
    refine wpGen_ct_load_region (Or.inr (Or.inr rfl)) hm2T (off := 0)
      (by dsimp only [Arg.val]; rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero])
      (by decide) h16 fun _ => ?_
    frecipe csp
    refine wpGen_ct_load_region (Or.inr (Or.inr rfl)) hm2T (off := 8)
      rfl (by decide) h16
      fun _ => ?_
    apply wpGen_ct_call_direct; dsimp only [vals, Arg.val]
    try simp only [BitVec.ofNat_eq_ofNat]
    refine ⟨region (ptr + BitVec.ofNat 64 (16 * nb)) rem ⋆ region (ws72 + 56#64) 16 ⋆
        region ptr (16 * nb) ⋆ region (ws72 + 16#64) 16 ⋆ R, by fperm hm2, fun m3 hm3 => ?_⟩
    dsimp only [wpGen, vals, Arg.val]
    have hm3' : (region ws72 72 ⋆ region ptr n ⋆ R) m3 := by
      have hm3a : ((region ws72 16 ⋆ region (ws72 + 16#64) 16 ⋆ region (ws72 + 32#64) 24 ⋆
          region (ws72 + 56#64) 16) ⋆
          (region ptr (16 * nb) ⋆ region (ptr + BitVec.ofNat 64 (16 * nb)) rem) ⋆ R) m3 := by
        fperm hm3
      rw [← hregWs, ← hregPtr] at hm3a; exact hm3a
    have htr : tr₀ ++ [.call "poly1305_blocks"] ++ poly1305BlocksLeak (ws72 + 32#64) ptr nb ws72 ++
        [.branch (decide (rem ≠ 0))] ++ [.call "poly1305_horner_tail"] ++
        poly1305HornerTailLeak (ptr + BitVec.ofNat 64 (16 * nb)) rem (ws72 + 56#64) ++
        [.load i64 (ws72 + 56#64)] ++ [.load i64 (ws72 + 56#64 + 8#64)] ++
        [.call "poly1305_step_block"] ++ poly1305StepBlockLeak (ws72 + 32#64) ws72 =
        tr₀ ++ poly1305FeedPaddedLeak ws72 ptr n := by
      dsimp only [poly1305FeedPaddedLeak]
      simp only [nb, rem, BitVec.ofNat_eq_ofNat, eq_true (by exact hremNe : n % 16 ≠ 0),
        decide_true, ↓reduceIte, List.append_assoc, List.cons_append, List.nil_append]
    rw [htr]; exact hQ m3 hm3'
  · have hrem0 : ¬ (rem ≠ 0) := of_decide_eq_false h0
    dsimp only [wpGen, vals, Arg.val]
    have hm1' : (region ws72 72 ⋆ region ptr n ⋆ R) m1 := by
      have hm1a : ((region ws72 16 ⋆ region (ws72 + 16#64) 16 ⋆ region (ws72 + 32#64) 24 ⋆
          region (ws72 + 56#64) 16) ⋆
          (region ptr (16 * nb) ⋆ region (ptr + BitVec.ofNat 64 (16 * nb)) rem) ⋆ R) m1 := by
        fperm hm1
      rw [← hregWs, ← hregPtr] at hm1a; exact hm1a
    have htr : tr₀ ++ [.call "poly1305_blocks"] ++ poly1305BlocksLeak (ws72 + 32#64) ptr nb ws72 ++
        [.branch (decide (rem ≠ 0))] = tr₀ ++ poly1305FeedPaddedLeak ws72 ptr n := by
      dsimp only [poly1305FeedPaddedLeak]
      simp only [show ¬ n % 16 ≠ 0 from hrem0, ↓reduceIte, nb, rem, BitVec.ofNat_eq_ofNat,
        List.append_assoc, List.append_nil]
    rw [htr]; exact hQ m1 hm1'

/-- `poly1305_feed_padded` satisfies SmoothCT `Func.IsCT`. -/
public theorem poly1305FeedPadded_isCT :
    Func.IsCT (Pub := BitVec 64 × BitVec 64 × Nat) (Sec := Mem 64)
      chaChaPolyCtEnv poly1305FeedPaddedBody
      (fun (ws72, ptr, n) _ => (ws72, ptr, BitVec.ofNat 64 n, ()))
      (fun _ m => m)
      (fun (ws72, ptr, n) m => n < 2 ^ 64 ∧ ∃ R, (region ws72 72 ⋆ region ptr n ⋆ R) m)
      (fun (ws72, ptr, n) => poly1305FeedPaddedLeak ws72 ptr n) := by
  rintro ⟨ws72, ptr, n⟩ m tr₀ ⟨hn, R, hm⟩
  exact poly1305FeedPadded_ct_sound (ws72, ptr, BitVec.ofNat 64 n, ()) m tr₀ _ _
    ⟨n, R, hn, rfl, hm, fun _ _ => rfl⟩

/-- CT soundness of `poly1305_aead_mac`. -/
public theorem poly1305AeadMac_ct_sound :
    ∀ args m tr Q X,
      chaChaPolyCtEnv.call "poly1305_aead_mac" [i64, i64, i64, i64, i64, i64] [] args m tr Q X →
      Func.wpGen ObsSem.ct chaChaPolyCtEnv poly1305AeadMacBody args m tr Q X := by
  rintro ⟨tag16, ws72, aad, aad_len, ct, ct_len, ⟨⟩⟩ m tr₀ Q X
    ⟨na, nc, R, hna, hnc, rfl, rfl, hm, hQ⟩
  let st24 := ws72 + 32
  have hregWs : region ws72 72 = (region ws72 32 ⋆ region st24 24 ⋆ region (ws72 + 56) 16) := by
    rw [show (72 : Nat) = 32 + 40 from rfl,
      region_split (le_pow64_of_le128 (by decide)),
      show (40 : Nat) = 24 + 16 from rfl,
      region_split (le_pow64_of_le128 (by decide))]
    dsimp only [st24]; simp only [BitVec.ofNat_eq_ofNat]
    rw [show ws72 + 32#64 + 24#64 = ws72 + 56#64 from by rw [BitVec.add_assoc]; rfl,
      ← sep_assoc]
  have hregWs16 : region ws72 32 = (region ws72 16 ⋆ region (ws72 + 16) 16) := by
    rw [show (32 : Nat) = 16 + 16 from rfl, region_split (le_pow64_of_le64 (by decide))]
    simp only [BitVec.ofNat_eq_ofNat]
  dsimp only [Func.wpGen, poly1305AeadMacBody]
  frecipe csp
  apply wpGen_ct_call_direct; dsimp only [vals, Arg.val]
  refine ⟨24, region ws72 32 ⋆ region (ws72 + 56) 16 ⋆ region tag16 16 ⋆
      region aad na ⋆ region ct nc ⋆ R, by decide, rfl,
    by rw [hregWs] at hm; fperm hm, fun m1 hm1 => ?_⟩
  apply wpGen_ct_call_direct; dsimp only [vals, Arg.val]
  refine ⟨na, region tag16 16 ⋆ region ct nc ⋆ R, hna, rfl,
    by have hm1' : (region ws72 32 ⋆ region st24 24 ⋆ region (ws72 + 56) 16 ⋆
         region tag16 16 ⋆ region aad na ⋆ region ct nc ⋆ R) m1 := by fperm hm1
       rw [← hregWs] at hm1'; fperm hm1', fun m2 hm2 => ?_⟩
  apply wpGen_ct_call_direct; dsimp only [vals, Arg.val]
  refine ⟨nc, region tag16 16 ⋆ region aad na ⋆ R, hnc, rfl, by fperm hm2, fun m3 hm3 => ?_⟩
  apply wpGen_ct_call_direct; dsimp only [vals, Arg.val]
  have hm3Ws : (region ws72 72 ⋆ (region tag16 16 ⋆ region aad na ⋆ region ct nc ⋆ R)) m3 := by
    fperm hm3
  rw [hregWs, hregWs16] at hm3Ws
  refine ⟨region (ws72 + 16) 16 ⋆ region (ws72 + 56) 16 ⋆ region tag16 16 ⋆
      region aad na ⋆ region ct nc ⋆ R, by fperm hm3Ws, fun m4 hm4 => ?_⟩
  apply wpGen_ct_call_direct; dsimp only [vals, Arg.val]
  refine ⟨region (ws72 + 56) 16 ⋆ region aad na ⋆ region ct nc ⋆ R,
    by have hm4a : (region ws72 16 ⋆ region (ws72 + 16) 16 ⋆ region st24 24 ⋆
         region (ws72 + 56) 16 ⋆ region tag16 16 ⋆ region aad na ⋆ region ct nc ⋆ R) m4 := by
         fperm hm4
       rw [← hregWs16] at hm4a; fperm hm4a, fun m5 hm5 => ?_⟩
  dsimp only [wpGen, vals, Arg.val]
  have hm5a : (region ws72 32 ⋆ region st24 24 ⋆ region (ws72 + 56) 16 ⋆
      region tag16 16 ⋆ region aad na ⋆ region ct nc ⋆ R) m5 := by fperm hm5
  rw [← hregWs] at hm5a
  simpa only [poly1305AeadMacLeak, st24, List.append_assoc, List.cons_append, List.nil_append]
    using hQ m5 (by fperm hm5a)

/-- `poly1305_aead_mac` satisfies SmoothCT `Func.IsCT`. -/
public theorem poly1305AeadMac_isCT :
    Func.IsCT (Pub := BitVec 64 × BitVec 64 × BitVec 64 × Nat × BitVec 64 × Nat) (Sec := Mem 64)
      chaChaPolyCtEnv poly1305AeadMacBody
      (fun (tag16, ws72, aad, na, ct, nc) _ =>
        (tag16, ws72, aad, BitVec.ofNat 64 na, ct, BitVec.ofNat 64 nc, ()))
      (fun _ m => m)
      (fun (tag16, ws72, aad, na, ct, nc) m =>
        na < 2 ^ 64 ∧ nc < 2 ^ 64 ∧
        ∃ R, (region tag16 16 ⋆ region ws72 72 ⋆ region aad na ⋆ region ct nc ⋆ R) m)
      (fun (tag16, ws72, aad, na, ct, nc) => poly1305AeadMacLeak tag16 ws72 aad na ct nc) := by
  rintro ⟨tag16, ws72, aad, na, ct, nc⟩ m tr₀ ⟨hna, hnc, R, hm⟩
  exact poly1305AeadMac_ct_sound
    (tag16, ws72, aad, BitVec.ofNat 64 na, ct, BitVec.ofNat 64 nc, ()) m tr₀ _ _
    ⟨na, nc, R, hna, hnc, rfl, rfl, hm, fun _ _ => rfl⟩

/-- CT soundness of `chacha_qr_mem`. -/
public theorem chachaQrMem_ct_sound (Γ : WpEnvG LeakTrace) :
    ∀ args m tr Q X,
      chaChaPolyCtEnv.call "chacha_qr_mem" [i64, i64, i64, i64, i64] [] args m tr Q X →
      Func.wpGen ObsSem.ct Γ chachaQrMemBody args m tr Q X := by
  rintro ⟨buf, oa, ob, oc, od, ⟨⟩⟩ m tr₀ Q X
    ⟨ia, ib, ic, id, R, hia, hib, hic, hid, rfl, rfl, rfl, rfl, hm, hQ⟩
  have h64 : 64 ≤ 2 ^ 64 := le_pow64_of_le64 (by decide)
  have hi32 : i32.bytes = 4 := rfl
  dsimp only [Func.wpGen, chachaQrMemBody, chachaQrK]
  frecipe csp
  refine wpGen_ct_load_region (Or.inr (Or.inl rfl)) hm (off := 4 * ia) rfl
    (by rw [hi32]; exact n_mul4_add4_le hia) h64 fun _ => ?_
  refine wpGen_ct_load_region (Or.inr (Or.inl rfl)) hm (off := 4 * ib) rfl
    (by rw [hi32]; exact n_mul4_add4_le hib) h64 fun _ => ?_
  refine wpGen_ct_load_region (Or.inr (Or.inl rfl)) hm (off := 4 * ic) rfl
    (by rw [hi32]; exact n_mul4_add4_le hic) h64 fun _ => ?_
  refine wpGen_ct_load_region (Or.inr (Or.inl rfl)) hm (off := 4 * id) rfl
    (by rw [hi32]; exact n_mul4_add4_le hid) h64 fun _ => ?_
  frecipe csp
  refine wpGen_ct_store_region (Or.inr (Or.inl rfl)) hm (off := 4 * ia) rfl
    (by rw [hi32]; exact n_mul4_add4_le hia) h64 fun m1 hm1 => ?_
  refine wpGen_ct_store_region (Or.inr (Or.inl rfl)) hm1 (off := 4 * ib) rfl
    (by rw [hi32]; exact n_mul4_add4_le hib) h64 fun m2 hm2 => ?_
  refine wpGen_ct_store_region (Or.inr (Or.inl rfl)) hm2 (off := 4 * ic) rfl
    (by rw [hi32]; exact n_mul4_add4_le hic) h64 fun m3 hm3 => ?_
  refine wpGen_ct_store_region (Or.inr (Or.inl rfl)) hm3 (off := 4 * id) rfl
    (by rw [hi32]; exact n_mul4_add4_le hid) h64 fun m4 hm4 => ?_
  dsimp only [wpGen, vals, Arg.val]
  simpa only [chachaQrMemLeak, List.append_assoc, List.cons_append, List.nil_append]
    using hQ m4 hm4

/-- `chacha_qr_mem` satisfies `Func.IsCT` (`0` branches on secret ChaCha20 state words). -/
public theorem chachaQrMem_isCT (Γ : WpEnvG LeakTrace) :
    Func.IsCT (Pub := BitVec 64 × Nat × Nat × Nat × Nat) (Sec := Mem 64)
      Γ chachaQrMemBody
      (fun (buf, ia, ib, ic, id) _ =>
        (buf, BitVec.ofNat 64 (4 * ia), BitVec.ofNat 64 (4 * ib),
          BitVec.ofNat 64 (4 * ic), BitVec.ofNat 64 (4 * id), ()))
      (fun _ m => m)
      (fun (buf, ia, ib, ic, id) m =>
        ia < 16 ∧ ib < 16 ∧ ic < 16 ∧ id < 16 ∧ ∃ R, (region buf 64 ⋆ R) m)
      (fun (buf, ia, ib, ic, id) => chachaQrMemLeak buf ia ib ic id) := by
  rintro ⟨buf, ia, ib, ic, id⟩ m tr₀ ⟨hia, hib, hic, hid, R, hm⟩
  exact chachaQrMem_ct_sound Γ
    (buf, BitVec.ofNat 64 (4 * ia), BitVec.ofNat 64 (4 * ib),
      BitVec.ofNat 64 (4 * ic), BitVec.ofNat 64 (4 * id), ()) m tr₀ _ _
    ⟨ia, ib, ic, id, R, hia, hib, hic, hid, rfl, rfl, rfl, rfl, hm, fun _ _ => rfl⟩

private theorem step_chacha_qr_ct {out64 : BitVec 64} {R : Mem 64 → Prop} {rs : List Ty}
    {Q : PostG LeakTrace rs} {X : XPostG LeakTrace}
    (ia ib ic id : Nat) (hia : ia < 16) (hib : ib < 16) (hic : ic < 16) (hid : id < 16)
    {k : Tup Val [] → Expr Val (ContG LeakTrace) rs} {m : Mem 64} {tr : LeakTrace}
    (hm : (region out64 64 ⋆ R) m)
    (hk : ∀ m', (region out64 64 ⋆ R) m' →
      wpGen ObsSem.ct chaChaPolyCtEnv Q X (k ()) m'
        (tr ++ [.call "chacha_qr_mem"] ++ chachaQrMemLeak out64 ia ib ic id)) :
    wpGen ObsSem.ct chaChaPolyCtEnv Q X
      (.call "chacha_qr_mem" (as := [i64, i64, i64, i64, i64]) (bs := [])
        (Arg.var out64, Arg.imm (BitVec.ofNat 64 (4 * ia)), Arg.imm (BitVec.ofNat 64 (4 * ib)),
          Arg.imm (BitVec.ofNat 64 (4 * ic)), Arg.imm (BitVec.ofNat 64 (4 * id)), ()) k) m tr := by
  apply wpGen_ct_call_direct; dsimp only [vals, Arg.val]
  exact ⟨ia, ib, ic, id, R, hia, hib, hic, hid, rfl, rfl, rfl, rfl, hm,
    fun m' hm' => by simpa only [List.append_assoc] using hk m' hm'⟩

private theorem step_addWordAtK_ct {rs : List Ty} {Q : PostG LeakTrace rs}
    {X : XPostG LeakTrace} {buf64 : BitVec 64} {len : Nat} (off : Nat) (valW : BitVec 32)
    {R : Mem 64 → Prop} {k : Expr Val (ContG LeakTrace) rs} {m : Mem 64} {tr : LeakTrace}
    (hoff : off + 4 ≤ len) (hlen : len ≤ 2 ^ 64) (hm : (region buf64 len ⋆ R) m)
    (hk : ∀ m', (region buf64 len ⋆ R) m' →
      wpGen ObsSem.ct chaChaPolyCtEnv Q X k m'
        (tr ++ [.load i32 (buf64 + BitVec.ofNat 64 off),
          .store i32 (buf64 + BitVec.ofNat 64 off)])) :
    wpGen ObsSem.ct chaChaPolyCtEnv Q X (addWordAtK buf64 (BitVec.ofNat 64 off) valW k) m tr := by
  unfold addWordAtK; frecipe csp
  have hi32 : i32.bytes = 4 := rfl
  refine wpGen_ct_load_region (Or.inr (Or.inl rfl)) hm (off := off) rfl (by rw [hi32]; exact hoff)
    hlen fun _ => ?_
  frecipe csp
  refine wpGen_ct_store_region (Or.inr (Or.inl rfl)) hm (off := off) rfl (by rw [hi32]; exact hoff)
    hlen fun m' hm' => ?_
  dsimp only [Arg.val]
  simpa only [List.append_assoc, List.cons_append, List.nil_append] using hk m' hm'

private theorem chacha20DoubleRound_ct_steps {rs : List Ty} {Q : PostG LeakTrace rs}
    {X : XPostG LeakTrace} {out64 : BitVec 64} {Rest : Mem 64 → Prop}
    {k : Expr Val (ContG LeakTrace) rs} {m : Mem 64} {tr : LeakTrace}
    (hm : (region out64 64 ⋆ Rest) m)
    (hk : ∀ m', (region out64 64 ⋆ Rest) m' →
      wpGen ObsSem.ct chaChaPolyCtEnv Q X k m' (tr ++ chacha20DoubleRoundLeak out64)) :
    wpGen ObsSem.ct chaChaPolyCtEnv Q X
      (.call "chacha_qr_mem" (as := [i64, i64, i64, i64, i64]) (bs := [])
        (.var out64, .imm 0, .imm 16, .imm 32, .imm 48, ()) fun () =>
       .call "chacha_qr_mem" (as := [i64, i64, i64, i64, i64]) (bs := [])
        (.var out64, .imm 4, .imm 20, .imm 36, .imm 52, ()) fun () =>
       .call "chacha_qr_mem" (as := [i64, i64, i64, i64, i64]) (bs := [])
        (.var out64, .imm 8, .imm 24, .imm 40, .imm 56, ()) fun () =>
       .call "chacha_qr_mem" (as := [i64, i64, i64, i64, i64]) (bs := [])
        (.var out64, .imm 12, .imm 28, .imm 44, .imm 60, ()) fun () =>
       .call "chacha_qr_mem" (as := [i64, i64, i64, i64, i64]) (bs := [])
        (.var out64, .imm 0, .imm 20, .imm 40, .imm 60, ()) fun () =>
       .call "chacha_qr_mem" (as := [i64, i64, i64, i64, i64]) (bs := [])
        (.var out64, .imm 4, .imm 24, .imm 44, .imm 48, ()) fun () =>
       .call "chacha_qr_mem" (as := [i64, i64, i64, i64, i64]) (bs := [])
        (.var out64, .imm 8, .imm 28, .imm 32, .imm 52, ()) fun () =>
       .call "chacha_qr_mem" (as := [i64, i64, i64, i64, i64]) (bs := [])
        (.var out64, .imm 12, .imm 16, .imm 36, .imm 56, ()) fun () => k) m tr := by
  refine step_chacha_qr_ct 0 4 8 12 (by decide) (by decide) (by decide) (by decide) hm fun _ hm1 =>
    step_chacha_qr_ct 1 5 9 13 (by decide) (by decide) (by decide) (by decide) hm1 fun _ hm2 =>
    step_chacha_qr_ct 2 6 10 14 (by decide) (by decide) (by decide) (by decide) hm2 fun _ hm3 =>
    step_chacha_qr_ct 3 7 11 15 (by decide) (by decide) (by decide) (by decide) hm3 fun _ hm4 =>
    step_chacha_qr_ct 0 5 10 15 (by decide) (by decide) (by decide) (by decide) hm4 fun _ hm5 =>
    step_chacha_qr_ct 1 6 11 12 (by decide) (by decide) (by decide) (by decide) hm5 fun _ hm6 =>
    step_chacha_qr_ct 2 7 8 13 (by decide) (by decide) (by decide) (by decide) hm6 fun _ hm7 =>
    step_chacha_qr_ct 3 4 9 14 (by decide) (by decide) (by decide) (by decide) hm7 fun m8 hm8 => ?_
  simpa only [chacha20DoubleRoundLeak, List.append_assoc] using hk m8 hm8

private theorem chacha20Block_setup_ct {Q : PostG LeakTrace []} {X : XPostG LeakTrace}
    {out64 key32 nonce12 : BitVec 64} {ctr : BitVec 32}
    {R : Mem 64 → Prop} {m : Mem 64} {tr₀ : LeakTrace} {after : Expr Val (ContG LeakTrace) []}
    (hm : (region out64 64 ⋆ region key32 32 ⋆ region nonce12 12 ⋆ R) m)
    (hcont : ∀ m',
      (region out64 64 ⋆ region key32 32 ⋆ region nonce12 12 ⋆ R) m' →
      wpGen ObsSem.ct chaChaPolyCtEnv Q X after m'
        (tr₀ ++ [ .store i32 out64, .store i32 (out64 + 4),
          .store i32 (out64 + 8), .store i32 (out64 + 12) ] ++
          chacha20KeyCopyLoopLeak out64 key32 8 ++
          [ .store i32 (out64 + 48), .load i32 nonce12, .load i32 (nonce12 + 4),
            .load i32 (nonce12 + 8), .store i32 (out64 + 52),
            .store i32 (out64 + 56), .store i32 (out64 + 60) ])) :
    wpGen ObsSem.ct chaChaPolyCtEnv Q X
      (chacha20BlockSetupK out64 key32 ctr nonce12 after) m tr₀ := by
  have h64 : 64 ≤ 2 ^ 64 := le_pow64_of_le64 (by decide)
  have h32 : 32 ≤ 2 ^ 64 := le_pow64_of_le64 (by decide)
  have h12 : 12 ≤ 2 ^ 64 := le_pow64_of_le64 (by decide)
  have hi32 : i32.bytes = 4 := rfl
  let trPre : LeakTrace :=
    [ .store i32 out64, .store i32 (out64 + 4), .store i32 (out64 + 8), .store i32 (out64 + 12) ]
  let trMid : LeakTrace :=
    [ .store i32 (out64 + 48), .load i32 nonce12, .load i32 (nonce12 + 4),
      .load i32 (nonce12 + 8), .store i32 (out64 + 52),
      .store i32 (out64 + 56), .store i32 (out64 + 60) ]
  have hmOut : (region out64 64 ⋆ (region key32 32 ⋆ region nonce12 12 ⋆ R)) m := by fperm hm
  unfold chacha20BlockSetupK
  refine wpGen_ct_store_region (Or.inr (Or.inl rfl)) hmOut (off := 0) (by simp) (by decide) h64
    fun m1 hm1 => ?_
  frecipe csp
  refine wpGen_ct_store_region (Or.inr (Or.inl rfl)) hm1 (off := 4) rfl (by decide) h64
    fun m2 hm2 => ?_
  frecipe csp
  refine wpGen_ct_store_region (Or.inr (Or.inl rfl)) hm2 (off := 8) rfl (by decide) h64
    fun m3 hm3 => ?_
  frecipe csp
  refine wpGen_ct_store_region (Or.inr (Or.inl rfl)) hm3 (off := 12) rfl (by decide) h64
    fun m4 hm4 => ?_
  try simp only [BitVec.add_zero] at *
  refine wpGen_loop_break_group
    (fun () mk trk =>
      (region out64 64 ⋆ region key32 32 ⋆ region nonce12 12 ⋆ R) mk ∧
      trk = tr₀ ++ trPre ++ chacha20KeyCopyLoopLeak out64 key32 8)
    (fun rem (ki, ()) ml trl => ∃ k : Nat, k < 8 ∧ rem = 7 - k ∧
      ki = BitVec.ofNat 64 (4 * k) ∧
      (region out64 64 ⋆ region key32 32 ⋆ region nonce12 12 ⋆ R) ml ∧
      trl ++ chacha20KeyCopyLoopLeak out64 key32 (8 - k) =
        tr₀ ++ trPre ++ chacha20KeyCopyLoopLeak out64 key32 8)
    (fun _ () mk trk ⟨hmk, htrk⟩ => ?_)
    (fun B L rem ⟨ki, ⟨⟩⟩ ml trl hB hL ⟨k, hk, hrem, hki, hml, htrl⟩ => ?_)
    (fun B L _ hL => by
      dsimp only [wpGen, ObsSem.ct, vals, Arg.val]
      exact hL 7 (0#64, ()) m4 _ ⟨0, by decide, rfl, rfl, by fperm hm4,
        by simp [trPre, List.append_assoc]⟩)
  · simp only [Blocks.get_here]; frecipe csp
    have hmO : (region out64 64 ⋆ (region key32 32 ⋆ region nonce12 12 ⋆ R)) mk := by fperm hmk
    refine wpGen_ct_store_region (Or.inr (Or.inl rfl)) hmO (off := 48) rfl (by decide) h64
      fun mk1 hmk1 => ?_
    have hmk1N : (region nonce12 12 ⋆ (region out64 64 ⋆ region key32 32 ⋆ R)) mk1 := by fperm hmk1
    refine wpGen_ct_load_region (Or.inr (Or.inl rfl)) hmk1N (off := 0) (by simp) (by decide) h12
      fun _ => ?_
    frecipe csp
    refine wpGen_ct_load_region (Or.inr (Or.inl rfl)) hmk1N (off := 4) rfl (by decide) h12
      fun _ => ?_
    frecipe csp
    refine wpGen_ct_load_region (Or.inr (Or.inl rfl)) hmk1N (off := 8) rfl (by decide) h12
      fun _ => ?_
    frecipe csp
    refine wpGen_ct_store_region (Or.inr (Or.inl rfl)) hmk1 (off := 52) rfl (by decide) h64
      fun mk2 hmk2 => ?_
    frecipe csp
    refine wpGen_ct_store_region (Or.inr (Or.inl rfl)) hmk2 (off := 56) rfl (by decide) h64
      fun mk3 hmk3 => ?_
    frecipe csp
    refine wpGen_ct_store_region (Or.inr (Or.inl rfl)) hmk3 (off := 60) rfl (by decide) h64
      fun mk4 hmk4 => ?_
    dsimp only [Arg.val]
    try simp only [BitVec.add_zero] at *
    simpa only [htrk, trPre, trMid, List.append_assoc, List.cons_append, List.nil_append] using
      hcont mk4 (by fperm hmk4)
  · subst hki; simp only [Blocks.get_here]; frecipe csp
    have hmlK : (region key32 32 ⋆ (region out64 64 ⋆ region nonce12 12 ⋆ R)) ml := by fperm hml
    have hmlO : (region out64 64 ⋆ (region key32 32 ⋆ region nonce12 12 ⋆ R)) ml := by fperm hml
    refine wpGen_ct_load_region (Or.inr (Or.inl rfl)) hmlK (off := 4 * k) rfl
      (by rw [hi32]; exact n_mul4_add4_le hk) h32 fun _ => ?_
    refine wpGen_ct_store_region (Or.inr (Or.inl rfl)) hmlO (off := 16 + 4 * k)
      (by exact bv_add_ofNat_ofNat out64 16 (4 * k))
      (by rw [hi32, Nat.add_assoc]
          exact Nat.le_trans (Nat.add_le_add_left (n_mul4_add4_le hk) 16) (by decide))
      h64 fun ml1 hml1 => ?_
    frecipe csp
    rw [wpGen_ct_jnz_eq]; dsimp only [Arg.val]
    obtain ⟨hki1, hult⟩ := bv64_cultl_decide (by decide : 0 < 4) (by decide : 4 * 8 < 2 ^ 64) hk
    rw [show BitVec.ofNat 64 (4 * k) + 4 = BitVec.ofNat 64 (4 * (k + 1)) from hki1,
      show (BitVec.ofNat 64 (4 * (k + 1))).ult 32 = decide (k + 1 < 8) from hult]
    have hunf : chacha20KeyCopyLoopLeak out64 key32 (8 - k) =
        [ .load i32 (key32 + BitVec.ofNat 64 (4 * k)),
          .store i32 (out64 + 16 + BitVec.ofNat 64 (4 * k)),
          .branch (decide (k + 1 < 8)) ] ++ chacha20KeyCopyLoopLeak out64 key32 (8 - (k + 1)) := by
      have h8k : 8 - k = (8 - (k + 1)) + 1 := n_sub_eq_succ hk
      have hsub : 8 - (8 - (k + 1) + 1) = k := n_sub_sub_succ hk
      conv => lhs; rw [h8k, chacha20KeyCopyLoopLeak, hsub]
    simp only [hunf, List.append_assoc] at htrl
    refine ⟨fun hmore => ?_, fun hdone => ?_⟩
    · have hk1 : k + 1 < 8 := of_decide_eq_true hmore
      dsimp only [wpGen, ObsSem.ct, vals, Arg.val]
      refine hL (7 - (k + 1)) (BitVec.ofNat 64 (4 * (k + 1)), ()) ml1 _
        (hrem ▸ dec_sub1_lt (n := 8) hk1) ⟨k + 1, hk1, rfl, rfl, by fperm hml1, ?_⟩
      simpa only [List.append_assoc, List.cons_append, List.nil_append] using htrl
    · have hsub0 : 8 - (k + 1) = 0 := n_sub_zero_of_not_lt (of_decide_eq_false hdone)
      dsimp only [wpGen, ObsSem.ct, vals, Arg.val]
      refine hB () ml1 _ ⟨by fperm hml1, ?_⟩
      rw [hsub0, chacha20KeyCopyLoopLeak, List.append_nil] at htrl
      simpa only [List.append_assoc, List.cons_append, List.nil_append] using htrl

private theorem chacha20Block_rounds_ct {Q : PostG LeakTrace []} {X : XPostG LeakTrace}
    {out64 : BitVec 64} {Rest : Mem 64 → Prop} {m : Mem 64} {tr₀ : LeakTrace}
    {after : Expr Val (ContG LeakTrace) []}
    (hm : (region out64 64 ⋆ Rest) m)
    (hcont : ∀ mR, (region out64 64 ⋆ Rest) mR →
      wpGen ObsSem.ct chaChaPolyCtEnv Q X after mR (tr₀ ++ chacha20RoundsLoopLeak out64 10)) :
    wpGen ObsSem.ct chaChaPolyCtEnv Q X (chacha20BlockRoundsK out64 after) m tr₀ := by
  unfold chacha20BlockRoundsK
  refine wpGen_loop_break_group
    (fun () mr trr => (region out64 64 ⋆ Rest) mr ∧ trr = tr₀ ++ chacha20RoundsLoopLeak out64 10)
    (fun remBv (cnt, ()) ml trl => ∃ r : Nat, 1 ≤ r ∧ r ≤ 10 ∧ remBv = r - 1 ∧
      cnt = BitVec.ofNat 32 r ∧ (region out64 64 ⋆ Rest) ml ∧
      trl ++ chacha20RoundsLoopLeak out64 r = tr₀ ++ chacha20RoundsLoopLeak out64 10)
    (fun _ () mr trr ⟨hmr, htrr⟩ => by simp only [Blocks.get_here]; exact htrr ▸ hcont mr hmr)
    (fun B L remBv ⟨cnt, ⟨⟩⟩ ml trl hB hL ⟨r, hr1, hr10, hrem, hcnt, hml, htrl⟩ => ?_)
    (fun B L _ hL => by
      dsimp only [wpGen, ObsSem.ct, vals, Arg.val]
      exact hL 9 (10#32, ()) m tr₀ ⟨10, by decide, by decide, rfl, rfl, hm, rfl⟩)
  subst hcnt; simp only [Blocks.get_here]
  refine chacha20DoubleRound_ct_steps hml fun m8 hm8 => ?_
  frecipe csp; rw [wpGen_ct_jnz_eq]; dsimp only [Arg.val]
  have hcnt1 : BitVec.ofNat 32 r - 1 = BitVec.ofNat 32 (r - 1) :=
    bv32_sub_one r hr1 (Nat.lt_of_le_of_lt hr10 (by decide))
  have hmoreEq : (BitVec.ofNat 32 (r - 1) != 0) = decide (r - 1 ≠ 0) :=
    bv32_bne_zero (r - 1) (Nat.lt_of_le_of_lt (Nat.le_trans (Nat.sub_le r 1) hr10) (by decide))
  rw [hcnt1, hmoreEq]
  have hron : chacha20RoundsLoopLeak out64 r =
      chacha20DoubleRoundLeak out64 ++ [.branch (decide (r - 1 ≠ 0))] ++
        chacha20RoundsLoopLeak out64 (r - 1) := by
    obtain ⟨r', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hr1)
    simp [chacha20RoundsLoopLeak]
  simp only [hron, List.append_assoc] at htrl
  refine ⟨fun hmore => ?_, fun hdone => ?_⟩
  · have hne : r - 1 ≠ 0 := of_decide_eq_true hmore
    have hr1Pos : 0 < r - 1 := Nat.pos_of_ne_zero hne
    dsimp only [wpGen, ObsSem.ct, vals, Arg.val]
    refine hL (r - 1 - 1) (BitVec.ofNat 32 (r - 1), ()) m8 _
      (by rw [hrem]; exact Nat.sub_lt hr1Pos Nat.zero_lt_one)
      ⟨r - 1, hr1Pos, Nat.le_trans (Nat.sub_le r 1) hr10, rfl, rfl, hm8, ?_⟩
    simpa only [List.append_assoc, List.cons_append, List.nil_append] using htrl
  · have heq0 : r - 1 = 0 := Decidable.byContradiction (of_decide_eq_false hdone)
    dsimp only [wpGen, ObsSem.ct, vals, Arg.val]
    refine hB () m8 _ ⟨hm8, ?_⟩
    rw [heq0] at htrl ⊢
    rw [chacha20RoundsLoopLeak, List.append_nil] at htrl
    simpa only [List.append_assoc] using htrl

private theorem chacha20Block_feedforward_ct {Q : PostG LeakTrace []} {X : XPostG LeakTrace}
    {out64 key32 nonce12 : BitVec 64} {ctr : BitVec 32}
    {R : Mem 64 → Prop} {m : Mem 64} {tr₀ : LeakTrace}
    (hm : (region out64 64 ⋆ region key32 32 ⋆ region nonce12 12 ⋆ R) m)
    (hQ : ∀ m',
      (region out64 64 ⋆ region key32 32 ⋆ region nonce12 12 ⋆ R) m' →
      Q () m' (tr₀ ++
        [ .load i32 out64, .store i32 out64,
          .load i32 (out64 + 4), .store i32 (out64 + 4),
          .load i32 (out64 + 8), .store i32 (out64 + 8),
          .load i32 (out64 + 12), .store i32 (out64 + 12) ] ++
        chacha20AddKeyLoopLeak out64 key32 8 ++
        [ .load i32 (out64 + 48), .store i32 (out64 + 48),
          .load i32 nonce12, .load i32 (nonce12 + 4), .load i32 (nonce12 + 8),
          .load i32 (out64 + 52), .store i32 (out64 + 52),
          .load i32 (out64 + 56), .store i32 (out64 + 56),
          .load i32 (out64 + 60), .store i32 (out64 + 60) ])) :
    wpGen ObsSem.ct chaChaPolyCtEnv Q X
      (chacha20BlockFeedforwardK out64 key32 ctr nonce12) m tr₀ := by
  have h64 : 64 ≤ 2 ^ 64 := le_pow64_of_le64 (by decide)
  have h32 : 32 ≤ 2 ^ 64 := le_pow64_of_le64 (by decide)
  have h12 : 12 ≤ 2 ^ 64 := le_pow64_of_le64 (by decide)
  have hi32 : i32.bytes = 4 := rfl
  let trAddPre : LeakTrace :=
    [ .load i32 out64, .store i32 out64, .load i32 (out64 + 4), .store i32 (out64 + 4),
      .load i32 (out64 + 8), .store i32 (out64 + 8),
      .load i32 (out64 + 12), .store i32 (out64 + 12) ]
  let trPost : LeakTrace :=
    [ .load i32 (out64 + 48), .store i32 (out64 + 48), .load i32 nonce12,
      .load i32 (nonce12 + 4), .load i32 (nonce12 + 8),
      .load i32 (out64 + 52), .store i32 (out64 + 52),
      .load i32 (out64 + 56), .store i32 (out64 + 56),
      .load i32 (out64 + 60), .store i32 (out64 + 60) ]
  have hmO : (region out64 64 ⋆ (region key32 32 ⋆ region nonce12 12 ⋆ R)) m := by fperm hm
  unfold chacha20BlockFeedforwardK; frecipe csp
  refine step_addWordAtK_ct 0 _ (by decide) h64 hmO fun mr1 hmr1 => ?_
  refine step_addWordAtK_ct 4 _ (by decide) h64 hmr1 fun mr2 hmr2 => ?_
  refine step_addWordAtK_ct 8 _ (by decide) h64 hmr2 fun mr3 hmr3 => ?_
  refine step_addWordAtK_ct 12 _ (by decide) h64 hmr3 fun mr4 hmr4 => ?_
  simp only [BitVec.ofNat_eq_ofNat, BitVec.add_zero] at hmr4 ⊢
  refine wpGen_loop_break_group
    (fun () mf trf =>
      (region out64 64 ⋆ region key32 32 ⋆ region nonce12 12 ⋆ R) mf ∧
      trf ++ trPost = tr₀ ++ trAddPre ++ chacha20AddKeyLoopLeak out64 key32 8 ++ trPost)
    (fun rem (ai, ()) ml trl => ∃ k : Nat, k < 8 ∧ rem = 7 - k ∧ ai = BitVec.ofNat 64 (4 * k) ∧
      (region out64 64 ⋆ region key32 32 ⋆ region nonce12 12 ⋆ R) ml ∧
      trl ++ chacha20AddKeyLoopLeak out64 key32 (8 - k) ++ trPost =
        tr₀ ++ trAddPre ++ chacha20AddKeyLoopLeak out64 key32 8 ++ trPost)
    (fun _ () mf trf ⟨hmf, htrf⟩ => ?_)
    (fun B L rem ⟨ai, ⟨⟩⟩ ml trl hB hL ⟨k, hk, hrem, hai, hml, htrl⟩ => ?_)
    (fun B L _ hL => by
      dsimp only [wpGen, ObsSem.ct, vals, Arg.val]
      refine hL 7 (0#64, ()) mr4 _ ⟨0, by decide, rfl, rfl, by fperm hmr4, ?_⟩
      simp only [trAddPre, BitVec.ofNat_eq_ofNat, Nat.sub_zero, List.append_assoc,
        List.cons_append, List.nil_append])
  · simp only [Blocks.get_here]; frecipe csp
    have hmfO : (region out64 64 ⋆ (region key32 32 ⋆ region nonce12 12 ⋆ R)) mf := by fperm hmf
    refine step_addWordAtK_ct 48 _ (by decide) h64 hmfO fun mf1 hmf1 => ?_
    have hmf1N : (region nonce12 12 ⋆ (region out64 64 ⋆ region key32 32 ⋆ R)) mf1 := by fperm hmf1
    refine wpGen_ct_load_region (Or.inr (Or.inl rfl)) hmf1N (off := 0) (by simp) (by decide) h12
      fun _ => ?_
    frecipe csp
    refine wpGen_ct_load_region (Or.inr (Or.inl rfl)) hmf1N (off := 4) rfl (by decide) h12
      fun _ => ?_
    frecipe csp
    refine wpGen_ct_load_region (Or.inr (Or.inl rfl)) hmf1N (off := 8) rfl (by decide) h12
      fun _ => ?_
    frecipe csp
    refine step_addWordAtK_ct 52 _ (by decide) h64 hmf1 fun mf2 hmf2 => ?_
    refine step_addWordAtK_ct 56 _ (by decide) h64 hmf2 fun mf3 hmf3 => ?_
    refine step_addWordAtK_ct 60 _ (by decide) h64 hmf3 fun mf4 hmf4 => ?_
    dsimp only [wpGen, vals, Arg.val]
    have hmf4' : (region out64 64 ⋆ region key32 32 ⋆ region nonce12 12 ⋆ R) mf4 := by fperm hmf4
    have htrEnd : trf ++ [.load i32 (out64 + 48#64), .store i32 (out64 + 48#64),
        .load i32 nonce12, .load i32 (nonce12 + 4#64), .load i32 (nonce12 + 8#64),
        .load i32 (out64 + 52#64), .store i32 (out64 + 52#64),
        .load i32 (out64 + 56#64), .store i32 (out64 + 56#64),
        .load i32 (out64 + 60#64), .store i32 (out64 + 60#64)] =
        tr₀ ++ trAddPre ++ chacha20AddKeyLoopLeak out64 key32 8 ++ trPost := by
      simpa only [trPost, BitVec.ofNat_eq_ofNat, List.append_assoc, List.cons_append,
        List.nil_append] using htrf
    simpa only [trAddPre, trPost, BitVec.add_zero, BitVec.ofNat_eq_ofNat, List.append_assoc,
      List.cons_append, List.nil_append] using (htrEnd ▸ hQ mf4 hmf4')
  · subst hai; simp only [Blocks.get_here]; frecipe csp
    have hmlK : (region key32 32 ⋆ (region out64 64 ⋆ region nonce12 12 ⋆ R)) ml := by fperm hml
    have hmlO : (region out64 64 ⋆ (region key32 32 ⋆ region nonce12 12 ⋆ R)) ml := by fperm hml
    refine wpGen_ct_load_region (Or.inr (Or.inl rfl)) hmlK (off := 4 * k) rfl
      (by rw [hi32]; exact n_mul4_add4_le hk) h32 fun _ => ?_
    refine wpGen_ct_load_region (Or.inr (Or.inl rfl)) hmlO (off := 16 + 4 * k)
      (by exact bv_add_ofNat_ofNat out64 16 (4 * k))
      (by rw [hi32, Nat.add_assoc]
          exact Nat.le_trans (Nat.add_le_add_left (n_mul4_add4_le hk) 16) (by decide))
      h64 fun _ => ?_
    frecipe csp
    refine wpGen_ct_store_region (Or.inr (Or.inl rfl)) hmlO (off := 16 + 4 * k)
      (by exact bv_add_ofNat_ofNat out64 16 (4 * k))
      (by rw [hi32, Nat.add_assoc]
          exact Nat.le_trans (Nat.add_le_add_left (n_mul4_add4_le hk) 16) (by decide))
      h64 fun ml1 hml1 => ?_
    frecipe csp; rw [wpGen_ct_jnz_eq]; dsimp only [Arg.val]
    obtain ⟨hai1, hult⟩ := bv64_cultl_decide (by decide : 0 < 4) (by decide : 4 * 8 < 2 ^ 64) hk
    simp only [BitVec.ofNat_eq_ofNat] at *
    rw [show BitVec.ofNat 64 (4 * k) + 4#64 = BitVec.ofNat 64 (4 * (k + 1)) from hai1,
      show (BitVec.ofNat 64 (4 * (k + 1))).ult 32#64 = decide (k + 1 < 8) from hult]
    have hunf : chacha20AddKeyLoopLeak out64 key32 (8 - k) =
        [ .load i32 (key32 + BitVec.ofNat 64 (4 * k)),
          .load i32 (out64 + 16 + BitVec.ofNat 64 (4 * k)),
          .store i32 (out64 + 16 + BitVec.ofNat 64 (4 * k)),
          .branch (decide (k + 1 < 8)) ] ++ chacha20AddKeyLoopLeak out64 key32 (8 - (k + 1)) := by
      have h8k : 8 - k = (8 - (k + 1)) + 1 := n_sub_eq_succ hk
      have hsub : 8 - (8 - (k + 1) + 1) = k := n_sub_sub_succ hk
      conv => lhs; rw [h8k, chacha20AddKeyLoopLeak, hsub]
    simp only [hunf, List.append_assoc] at htrl
    refine ⟨fun hmore => ?_, fun hdone => ?_⟩
    · have hk1 : k + 1 < 8 := of_decide_eq_true hmore
      dsimp only [wpGen, ObsSem.ct, vals, Arg.val]
      refine hL (7 - (k + 1)) (BitVec.ofNat 64 (4 * (k + 1)), ()) ml1 _
        (hrem ▸ dec_sub1_lt (n := 8) hk1) ⟨k + 1, hk1, rfl, rfl, by fperm hml1, ?_⟩
      simpa only [BitVec.ofNat_eq_ofNat, List.append_assoc, List.cons_append,
        List.nil_append] using htrl
    · have hsub0 : 8 - (k + 1) = 0 := n_sub_zero_of_not_lt (of_decide_eq_false hdone)
      dsimp only [wpGen, ObsSem.ct, vals, Arg.val]
      refine hB () ml1 _ ⟨by fperm hml1, ?_⟩
      rw [hsub0, chacha20AddKeyLoopLeak, List.nil_append] at htrl
      simpa only [BitVec.ofNat_eq_ofNat, List.append_assoc, List.cons_append,
        List.nil_append] using htrl

/-- CT soundness of `chacha20_block`: exact 20-round ChaCha20 block trace (`0` secret branches). -/
public theorem chacha20Block_ct_sound :
    ∀ args m tr Q X,
      chaChaPolyCtEnv.call "chacha20_block" [i64, i64, i32, i64] [] args m tr Q X →
      Func.wpGen ObsSem.ct chaChaPolyCtEnv chacha20BlockBody args m tr Q X := by
  rintro ⟨out64, key32, ctr, nonce12, ⟨⟩⟩ m tr₀ Q X ⟨R, hm, hQ⟩
  dsimp only [Func.wpGen, chacha20BlockBody]
  refine chacha20Block_setup_ct hm fun m1 hm1 => ?_
  refine chacha20Block_rounds_ct
    (Rest := region key32 32 ⋆ region nonce12 12 ⋆ R) (by fperm hm1) fun m2 hm2 => ?_
  refine chacha20Block_feedforward_ct (R := R) (by fperm hm2) fun m3 hm3 => ?_
  simpa only [chacha20BlockLeak, BitVec.ofNat_eq_ofNat, List.append_assoc,
    List.cons_append, List.nil_append] using hQ m3 hm3

/-- `chacha20_block` satisfies SmoothCT `Func.IsCT`. -/
public theorem chacha20Block_isCT :
    Func.IsCT (Pub := BitVec 64 × BitVec 64 × BitVec 64) (Sec := BitVec 32 × Mem 64)
      chaChaPolyCtEnv chacha20BlockBody
      (fun (out64, key32, nonce12) (ctr, _) => (out64, key32, ctr, nonce12, ()))
      (fun _ (_, m) => m)
      (fun (out64, key32, nonce12) (_, m) =>
        ∃ R, (region out64 64 ⋆ region key32 32 ⋆ region nonce12 12 ⋆ R) m)
      (fun (out64, key32, nonce12) => chacha20BlockLeak out64 key32 nonce12) := by
  rintro ⟨out64, key32, nonce12⟩ ⟨ctr, m⟩ tr₀ ⟨R, hm⟩
  exact chacha20Block_ct_sound (out64, key32, ctr, nonce12, ()) m tr₀ _ _
    ⟨R, hm, fun _ _ => rfl⟩

private theorem chacha20XorCore_tail_gen_ct {Γ : WpEnvG LeakTrace}
    {Q : PostG LeakTrace []} {X : XPostG LeakTrace}
    (hblk : ∀ args m tr Q X,
      chaChaPolyCtEnv.call "chacha20_block" [i64, i64, i32, i64] [] args m tr Q X →
      Γ.call "chacha20_block" [i64, i64, i32, i64] [] args m tr Q X)
    {out ks64 inp kn44 : BitVec 64} {n nb rem : Nat} {rctr : BitVec 32}
    {inReg R : Mem 64 → Prop} {mT : Mem 64} {trT : LeakTrace}
    (hIn : ∀ {F m}, (region out n ⋆ inReg ⋆ F) m → ∃ F_in, (region inp n ⋆ F_in) m)
    (hnLt : n < 2 ^ 64) (hremLt : rem < 64) (hsum : 64 * nb + rem = n)
    (hmT : (region out n ⋆ region ks64 64 ⋆ inReg ⋆ region kn44 44 ⋆ R) mT)
    (hQ : ∀ m',
      (region out n ⋆ region ks64 64 ⋆ inReg ⋆ region kn44 44 ⋆ R) m' →
      Q () m' (trT ++
        chacha20XorTailLeak (out + BitVec.ofNat 64 (64 * nb)) ks64
          (inp + BitVec.ofNat 64 (64 * nb)) rem kn44)) :
    wpGen ObsSem.ct Γ Q X
      (chacha20XorTailK (out + BitVec.ofNat 64 (64 * nb)) (inp + BitVec.ofNat 64 (64 * nb))
        (BitVec.ofNat 64 rem) rctr ks64 kn44 (kn44 + 32)) mT trT := by
  let bOff := BitVec.ofNat 64 (64 * nb)
  have h64 : 64 ≤ 2 ^ 64 := le_pow64_of_le64 (by decide)
  have hregKn : region kn44 44 = (region kn44 32 ⋆ region (kn44 + 32) 12) := by
    rw [show (44 : Nat) = 32 + 12 from rfl, region_split (le_pow64_of_le64 (by decide))]
    simp only [BitVec.ofNat_eq_ofNat]
  unfold chacha20XorTailK; frecipe csp
  rw [wpGen_ct_jnz_eq]; dsimp only [Arg.val]
  rw [bv64_bne_zero rem (Nat.lt_trans hremLt (by decide))]
  refine ⟨fun hhas => ?_, fun hzero => ?_⟩
  · have hremNe : rem ≠ 0 := of_decide_eq_true hhas
    have hremPos : 0 < rem := Nat.pos_of_ne_zero hremNe
    apply wpGen_ct_call_direct; apply hblk; dsimp only [vals, Arg.val]
    refine ⟨region out n ⋆ inReg ⋆ R, by rw [hregKn] at hmT; fperm hmT, fun m1 hm1 => ?_⟩
    refine wpGen_loop_break_group
      (fun () m' tr' =>
        (region out n ⋆ region ks64 64 ⋆ inReg ⋆ region kn44 44 ⋆ R) m' ∧
        tr' = trT ++ chacha20XorTailLeak (out + bOff) ks64 (inp + bOff) rem kn44)
      (fun r (i, ()) ml trl => ∃ k : Nat, k < rem ∧ r = rem - 1 - k ∧
        i = BitVec.ofNat 64 k ∧
        (region out n ⋆ region ks64 64 ⋆ inReg ⋆ region kn44 44 ⋆ R) ml ∧
        trl ++ chacha20XorTailLoopLeak (out + bOff) ks64 (inp + bOff) rem (rem - k) =
          trT ++ chacha20XorTailLeak (out + bOff) ks64 (inp + bOff) rem kn44)
      (fun _ () m' tr' ⟨hm', htr'⟩ => by
        simp only [Blocks.get_here]; dsimp only [wpGen]; exact htr' ▸ hQ m' hm')
      (fun B L r ⟨i, ⟨⟩⟩ ml trl hB hL ⟨k, hk, hr, hi, hml, htrl⟩ => ?_)
      (fun B L _ hL => by
        dsimp only [wpGen, ObsSem.ct, vals, Arg.val]
        have hm1' : (region out n ⋆ region ks64 64 ⋆ inReg ⋆ region kn44 44 ⋆ R) m1 := by
          have h1 : ((region ks64 64 ⋆ (region kn44 32 ⋆ region (kn44 + 32) 12)) ⋆
              region out n ⋆ inReg ⋆ R) m1 := by fperm hm1
          rw [← hregKn] at h1; fperm h1
        refine hL (rem - 1) (0#64, ()) m1 _ ⟨0, hremPos, rfl, rfl, hm1', ?_⟩
        simp [chacha20XorTailLeak, hremNe, List.append_assoc])
    subst hi; simp only [Blocks.get_here]; frecipe csp
    have hi8 : i8.bytes = 1 := rfl
    obtain ⟨F_in, hmlI⟩ := hIn (F := region ks64 64 ⋆ region kn44 44 ⋆ R) (m := ml) (by fperm hml)
    have hmlK : (region ks64 64 ⋆ (region out n ⋆ inReg ⋆ region kn44 44 ⋆ R)) ml := by fperm hml
    have hmlO : (region out n ⋆ (region ks64 64 ⋆ inReg ⋆ region kn44 44 ⋆ R)) ml := by fperm hml
    refine wpGen_ct_load_region (Or.inl rfl) hmlI (off := 64 * nb + k)
      (bv_add_ofNat_ofNat inp (64 * nb) k)
      (by rw [hi8, Nat.add_assoc]; exact hsum ▸ Nat.add_le_add_left hk (64 * nb))
      (Nat.le_of_lt hnLt) fun _ => ?_
    refine wpGen_ct_load_region (Or.inl rfl) hmlK (off := k) rfl
      (by rw [hi8]; exact Nat.lt_trans hk hremLt) h64 fun _ => ?_
    frecipe csp
    refine wpGen_ct_store_region (Or.inl rfl) hmlO (off := 64 * nb + k)
      (bv_add_ofNat_ofNat out (64 * nb) k)
      (by rw [hi8, Nat.add_assoc]; exact hsum ▸ Nat.add_le_add_left hk (64 * nb))
      (Nat.le_of_lt hnLt) fun m2 hm2 => ?_
    frecipe csp; rw [wpGen_ct_jnz_eq]; dsimp only [Arg.val]
    obtain ⟨hi1, hult⟩ := bv64_cultl_decide1 (Nat.lt_trans hremLt (by decide)) hk
    rw [show BitVec.ofNat 64 k + 1 = BitVec.ofNat 64 (k + 1) from hi1,
      show (BitVec.ofNat 64 (k + 1)).ult (BitVec.ofNat 64 rem) = decide (k + 1 < rem) from hult]
    have hunf : chacha20XorTailLoopLeak (out + bOff) ks64 (inp + bOff) rem (rem - k) =
        [ .load i8 (inp + bOff + BitVec.ofNat 64 k), .load i8 (ks64 + BitVec.ofNat 64 k),
          .store i8 (out + bOff + BitVec.ofNat 64 k), .branch (decide (k + 1 < rem)) ] ++
          chacha20XorTailLoopLeak (out + bOff) ks64 (inp + bOff) rem (rem - (k + 1)) := by
      have hrk : rem - k = (rem - (k + 1)) + 1 := n_sub_eq_succ hk
      have hsub : rem - (rem - (k + 1) + 1) = k := n_sub_sub_succ hk
      conv => lhs; rw [hrk, chacha20XorTailLoopLeak, hsub]
    simp only [hunf] at htrl
    refine ⟨fun hmore => ?_, fun hdone => ?_⟩
    · have hk1 : k + 1 < rem := of_decide_eq_true hmore
      dsimp only [wpGen, ObsSem.ct, vals, Arg.val]
      refine hL (rem - 1 - (k + 1)) (BitVec.ofNat 64 (k + 1), ()) m2 _ (hr ▸ dec_sub1_lt hk1)
        ⟨k + 1, hk1, rfl, rfl, by fperm hm2, ?_⟩
      simpa only [List.append_assoc, List.cons_append, List.nil_append] using htrl
    · have hsub0 : rem - (k + 1) = 0 := n_sub_zero_of_not_lt (of_decide_eq_false hdone)
      dsimp only [wpGen, ObsSem.ct, vals, Arg.val]
      refine hB () m2 _ ⟨by fperm hm2, ?_⟩
      rw [hsub0, chacha20XorTailLoopLeak, List.append_nil] at htrl
      simpa only [List.append_assoc, List.cons_append, List.nil_append] using htrl
  · have hrem0 : ¬ (rem ≠ 0) := of_decide_eq_false hzero
    dsimp only [wpGen, vals, Arg.val]
    simpa [chacha20XorTailLeak, hrem0, List.append_assoc] using hQ mT hmT

private theorem chacha20XorCore_block64_gen_ct {Γ : WpEnvG LeakTrace}
    {Q : PostG LeakTrace []} {X : XPostG LeakTrace}
    (hblk : ∀ args m tr Q X,
      chaChaPolyCtEnv.call "chacha20_block" [i64, i64, i32, i64] [] args m tr Q X →
      Γ.call "chacha20_block" [i64, i64, i32, i64] [] args m tr Q X)
    {out ks64 inp kn44 : BitVec 64} {n blk : Nat} {cctr : BitVec 32}
    {inReg R : Mem 64 → Prop} {mb : Mem 64} {trb : LeakTrace}
    {after : Expr Val (ContG LeakTrace) []}
    (hIn : ∀ {F m}, (region out n ⋆ inReg ⋆ F) m → ∃ F_in, (region inp n ⋆ F_in) m)
    (hnLt : n < 2 ^ 64) (hblkBound : 64 * blk + 64 ≤ n)
    (hmb : (region out n ⋆ region ks64 64 ⋆ inReg ⋆ region kn44 44 ⋆ R) mb)
    (hcont : ∀ m',
      (region out n ⋆ region ks64 64 ⋆ inReg ⋆ region kn44 44 ⋆ R) m' →
      wpGen ObsSem.ct Γ Q X after m'
        (trb ++ [.call "chacha20_block"] ++ chacha20BlockLeak ks64 kn44 (kn44 + 32) ++
          chacha20XorWordLoopLeak (out + BitVec.ofNat 64 (64 * blk)) ks64
            (inp + BitVec.ofNat 64 (64 * blk)) 8)) :
    wpGen ObsSem.ct Γ Q X
      (chacha20XorBlock64K (out + BitVec.ofNat 64 (64 * blk)) ks64
        (inp + BitVec.ofNat 64 (64 * blk)) kn44 (kn44 + 32) cctr after) mb trb := by
  have h64 : 64 ≤ 2 ^ 64 := le_pow64_of_le64 (by decide)
  have hregKn : region kn44 44 = (region kn44 32 ⋆ region (kn44 + 32) 12) := by
    rw [show (44 : Nat) = 32 + 12 from rfl, region_split (le_pow64_of_le64 (by decide))]
    simp only [BitVec.ofNat_eq_ofNat]
  unfold chacha20XorBlock64K
  apply wpGen_ct_call_direct; apply hblk; dsimp only [vals, Arg.val]
  refine ⟨region out n ⋆ inReg ⋆ R, by rw [hregKn] at hmb; fperm hmb, fun m1 hm1 => ?_⟩
  have hm1Full : (region out n ⋆ region ks64 64 ⋆ inReg ⋆ region kn44 44 ⋆ R) m1 := by
    have h1 : ((region ks64 64 ⋆ (region kn44 32 ⋆ region (kn44 + 32) 12)) ⋆
        region out n ⋆ inReg ⋆ R) m1 := by fperm hm1
    rw [← hregKn] at h1; fperm h1
  let trBlkStart := trb ++ [.call "chacha20_block"] ++ chacha20BlockLeak ks64 kn44 (kn44 + 32)
  refine wpGen_loop_break_group
    (fun () mw trw =>
      (region out n ⋆ region ks64 64 ⋆ inReg ⋆ region kn44 44 ⋆ R) mw ∧
      trw = trBlkStart ++ chacha20XorWordLoopLeak (out + BitVec.ofNat 64 (64 * blk)) ks64
        (inp + BitVec.ofNat 64 (64 * blk)) 8)
    (fun r (j, ()) mw trw => ∃ w : Nat, w < 8 ∧ r = 7 - w ∧ j = BitVec.ofNat 64 (8 * w) ∧
      (region out n ⋆ region ks64 64 ⋆ inReg ⋆ region kn44 44 ⋆ R) mw ∧
      trw ++ chacha20XorWordLoopLeak (out + BitVec.ofNat 64 (64 * blk)) ks64
        (inp + BitVec.ofNat 64 (64 * blk)) (8 - w) =
        trBlkStart ++ chacha20XorWordLoopLeak (out + BitVec.ofNat 64 (64 * blk)) ks64
          (inp + BitVec.ofNat 64 (64 * blk)) 8)
    (fun _ () mw trw ⟨hmw, htrw⟩ => by simp only [Blocks.get_here]; exact htrw ▸ hcont mw hmw)
    (fun BW LW r ⟨j, ⟨⟩⟩ mw trw hBW hLW ⟨w, hw, hr, hj, hmw, htrw⟩ => ?_)
    (fun BW LW _ hLW => by
      dsimp only [wpGen, ObsSem.ct, vals, Arg.val]
      refine hLW 7 (0#64, ()) m1 trBlkStart ⟨0, by decide, rfl, rfl, hm1Full, ?_⟩
      simp [trBlkStart, List.append_assoc])
  subst hj; simp only [Blocks.get_here]; frecipe csp
  have hi64 : i64.bytes = 8 := rfl
  obtain ⟨F_in, hmwI⟩ := hIn (F := region ks64 64 ⋆ region kn44 44 ⋆ R) (m := mw) (by fperm hmw)
  have hmwK : (region ks64 64 ⋆ (region out n ⋆ inReg ⋆ region kn44 44 ⋆ R)) mw := by fperm hmw
  have hmwO : (region out n ⋆ (region ks64 64 ⋆ inReg ⋆ region kn44 44 ⋆ R)) mw := by fperm hmw
  refine wpGen_ct_load_region (Or.inr (Or.inr rfl)) hmwI (off := 64 * blk + 8 * w)
    (bv_add_ofNat_ofNat inp (64 * blk) (8 * w))
    (by rw [hi64]; exact n_mul64_add8w_le hw hblkBound) (Nat.le_of_lt hnLt) fun _ => ?_
  refine wpGen_ct_load_region (Or.inr (Or.inr rfl)) hmwK (off := 8 * w) rfl
    (by rw [hi64]; exact n_mul8_add_le hw (Nat.le_refl 64)) h64 fun _ => ?_
  frecipe csp
  refine wpGen_ct_store_region (Or.inr (Or.inr rfl)) hmwO (off := 64 * blk + 8 * w)
    (bv_add_ofNat_ofNat out (64 * blk) (8 * w))
    (by rw [hi64]; exact n_mul64_add8w_le hw hblkBound) (Nat.le_of_lt hnLt) fun m2 hm2 => ?_
  frecipe csp; rw [wpGen_ct_jnz_eq]; dsimp only [Arg.val]
  obtain ⟨hj1, hult⟩ := bv64_cultl_decide (by decide : 0 < 8) (by decide : 8 * 8 < 2 ^ 64) hw
  rw [show BitVec.ofNat 64 (8 * w) + 8 = BitVec.ofNat 64 (8 * (w + 1)) from hj1,
    show (BitVec.ofNat 64 (8 * (w + 1))).ult 64 = decide (w + 1 < 8) from hult]
  have hunf : chacha20XorWordLoopLeak (out + BitVec.ofNat 64 (64 * blk)) ks64
      (inp + BitVec.ofNat 64 (64 * blk)) (8 - w) =
      [ .load i64 (inp + BitVec.ofNat 64 (64 * blk) + BitVec.ofNat 64 (8 * w)),
        .load i64 (ks64 + BitVec.ofNat 64 (8 * w)),
        .store i64 (out + BitVec.ofNat 64 (64 * blk) + BitVec.ofNat 64 (8 * w)),
        .branch (decide (w + 1 < 8)) ] ++
        chacha20XorWordLoopLeak (out + BitVec.ofNat 64 (64 * blk)) ks64
          (inp + BitVec.ofNat 64 (64 * blk)) (8 - (w + 1)) := by
    have h8w : 8 - w = (8 - (w + 1)) + 1 := n_sub_eq_succ hw
    have hsub : 8 - (8 - (w + 1) + 1) = w := n_sub_sub_succ hw
    conv => lhs; rw [h8w, chacha20XorWordLoopLeak, hsub]
  simp only [hunf] at htrw
  refine ⟨fun hmore => ?_, fun hdone => ?_⟩
  · have hw1 : w + 1 < 8 := of_decide_eq_true hmore
    dsimp only [wpGen, ObsSem.ct, vals, Arg.val]
    refine hLW (7 - (w + 1)) (BitVec.ofNat 64 (8 * (w + 1)), ()) m2 _
      (hr ▸ dec_sub1_lt (n := 8) hw1) ⟨w + 1, hw1, rfl, rfl, by fperm hm2, ?_⟩
    simpa only [List.append_assoc, List.cons_append, List.nil_append] using htrw
  · have hsub0 : 8 - (w + 1) = 0 := n_sub_zero_of_not_lt (of_decide_eq_false hdone)
    dsimp only [wpGen, ObsSem.ct, vals, Arg.val]
    refine hBW () m2 _ ⟨by fperm hm2, ?_⟩
    rw [hsub0, chacha20XorWordLoopLeak, List.append_nil] at htrw
    simpa only [List.append_assoc, List.cons_append, List.nil_append] using htrw

/-- Parametric CT soundness of `chacha20_xor_core` unifying disjoint and exact in-place modes. -/
public theorem chacha20XorCore_gen_ct {Γ : WpEnvG LeakTrace}
    (hblk : ∀ args m tr Q X,
      chaChaPolyCtEnv.call "chacha20_block" [i64, i64, i32, i64] [] args m tr Q X →
      Γ.call "chacha20_block" [i64, i64, i32, i64] [] args m tr Q X)
    {out ks64 inp kn44 : BitVec 64} {ctr0 : BitVec 32} {n : Nat}
    {inReg R : Mem 64 → Prop} {m : Mem 64} {tr₀ : LeakTrace}
    {Q : PostG LeakTrace []} {X : XPostG LeakTrace}
    (hIn : ∀ {F m}, (region out n ⋆ inReg ⋆ F) m → ∃ F_in, (region inp n ⋆ F_in) m)
    (hnLt : n < 2 ^ 64)
    (hm : (region out n ⋆ region ks64 64 ⋆ inReg ⋆ region kn44 44 ⋆ R) m)
    (hQ : ∀ m', (region out n ⋆ region ks64 64 ⋆ inReg ⋆ region kn44 44 ⋆ R) m' →
      Q () m' (tr₀ ++ chacha20XorCoreLeak out ks64 inp n kn44)) :
    Func.wpGen ObsSem.ct Γ chacha20XorCoreBody
      (out, ks64, inp, BitVec.ofNat 64 n, kn44, ctr0, ()) m tr₀ Q X := by
  let nb := n / 64; let rem := n % 64; let bOff := BitVec.ofNat 64 (64 * nb)
  dsimp only [Func.wpGen, chacha20XorCoreBody]; frecipe csp
  refine wpGen_join_group
    (fun (rop, rip, rlen, _, ()) mT trT =>
      rop = out + bOff ∧ rip = inp + bOff ∧ rlen = BitVec.ofNat 64 rem ∧
      (region out n ⋆ region ks64 64 ⋆ inReg ⋆ region kn44 44 ⋆ R) mT ∧
      trT = tr₀ ++ [.branch (decide (64 ≤ n))] ++ chacha20XorBlocksLoopLeak out ks64 inp kn44 nb nb)
    (fun T ⟨rop, rip, rlen, rctr, ⟨⟩⟩ mT trT ⟨hrop, hrip, hrlen, hmT, htrT⟩ => ?_)
    (fun T hT => ?_)
  · subst hrop hrip hrlen; simp only [Blocks.get_here]
    refine chacha20XorCore_tail_gen_ct hblk hIn hnLt (Nat.mod_lt n (by decide))
      (Nat.div_add_mod n 64) hmT fun m' hm' => ?_
    simpa only [htrT, chacha20XorCoreLeak, nb, rem, bOff, List.append_assoc] using hQ m' hm'
  · frecipe csp; rw [wpGen_ct_jnz_eq]; dsimp only [Arg.val]
    have h64Eq : ((64 : BitVec 64).ule (BitVec.ofNat 64 n)) = decide (64 ≤ n) := by
      rw [Bool.eq_iff_iff, BitVec.ule_iff_toNat_le, decide_eq_true_eq, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt hnLt]; rfl
    rw [h64Eq]
    refine ⟨fun h64True => ?_, fun h64False => ?_⟩
    · have h64Le : 64 ≤ n := of_decide_eq_true h64True
      have hnbPos : 0 < nb := Nat.div_pos h64Le (by decide)
      refine wpGen_loop_break_group
        (fun (nop, nip, nlen, _, ()) mb trb =>
          nop = out + bOff ∧ nip = inp + bOff ∧ nlen = BitVec.ofNat 64 rem ∧
          (region out n ⋆ region ks64 64 ⋆ inReg ⋆ region kn44 44 ⋆ R) mb ∧
          trb = tr₀ ++ [.branch (decide (64 ≤ n))] ++
            chacha20XorBlocksLoopLeak out ks64 inp kn44 nb nb)
        (fun r (cop, cip, clen, _, ()) mb trb => ∃ blk : Nat, blk < nb ∧ r = nb - 1 - blk ∧
          cop = out + BitVec.ofNat 64 (64 * blk) ∧ cip = inp + BitVec.ofNat 64 (64 * blk) ∧
          clen = BitVec.ofNat 64 (n - 64 * blk) ∧
          (region out n ⋆ region ks64 64 ⋆ inReg ⋆ region kn44 44 ⋆ R) mb ∧
          trb ++ chacha20XorBlocksLoopLeak out ks64 inp kn44 nb (nb - blk) =
            tr₀ ++ [.branch (decide (64 ≤ n))] ++
              chacha20XorBlocksLoopLeak out ks64 inp kn44 nb nb)
        (fun _ ⟨nop, nip, nlen, nctr, ⟨⟩⟩ mb trb ⟨hnop, hnip, hnlen, hmb, htrb⟩ => by
          simp only [Blocks.get_here]; dsimp only [wpGen, ObsSem.ct, vals, Arg.val]
          exact hT (nop, nip, nlen, nctr, ()) mb trb ⟨hnop, hnip, hnlen, hmb, htrb⟩)
        (fun B L r ⟨cop, cip, clen, cctr, ⟨⟩⟩ mb trb hB hL
          ⟨blk, hblkLt, hr, hcop, hcip, hclen, hmb, htrb⟩ => ?_)
        (fun B L _ hL => by
          dsimp only [wpGen, ObsSem.ct, vals, Arg.val]
          exact hL (nb - 1) (out, inp, BitVec.ofNat 64 n, ctr0, ()) m
            (tr₀ ++ [.branch (decide (64 ≤ n))])
            ⟨0, hnbPos, rfl, by simp, by simp, by simp, hm, by simp [List.append_assoc]⟩)
      subst hcop hcip hclen; simp only [Blocks.get_here]
      have hblkBound : 64 * blk + 64 ≤ n :=
        Nat.mul_succ 64 blk ▸ Nat.le_trans (Nat.mul_le_mul_left 64 hblkLt) (Nat.mul_div_le n 64)
      refine chacha20XorCore_block64_gen_ct hblk hIn hnLt hblkBound hmb fun mw hmw => ?_
      frecipe csp; rw [wpGen_ct_jnz_eq]; dsimp only [Arg.val]
      have hcop1 : out + BitVec.ofNat 64 (64 * blk) + 64 =
          out + BitVec.ofNat 64 (64 * (blk + 1)) := by
        simpa [Nat.mul_add] using bv_add_ofNat_ofNat out (64 * blk) 64
      have hcip1 : inp + BitVec.ofNat 64 (64 * blk) + 64 =
          inp + BitVec.ofNat 64 (64 * (blk + 1)) := by
        simpa [Nat.mul_add] using bv_add_ofNat_ofNat inp (64 * blk) 64
      have hclen1 : BitVec.ofNat 64 (n - 64 * blk) - 64 =
          BitVec.ofNat 64 (n - 64 * (blk + 1)) := by
        rw [show n - 64 * blk = (n - 64 * (blk + 1)) + 64 by
              rw [Nat.mul_succ, ← Nat.sub_sub,
                Nat.sub_add_cancel (Nat.le_sub_of_add_le' hblkBound)],
          ← bv64_add_ofNat_nat, show BitVec.ofNat 64 64 = (64 : BitVec 64) from rfl,
          BitVec.add_sub_cancel]
      have hmoreEq :
          ((64 : BitVec 64).ule (BitVec.ofNat 64 (n - 64 * (blk + 1)))) =
            decide (blk + 1 < nb) := by
        rw [Bool.eq_iff_iff, BitVec.ule_iff_toNat_le, decide_eq_true_eq,
          BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.sub_le _ _) hnLt)]
        show 64 ≤ n - 64 * (blk + 1) ↔ blk + 1 < nb
        constructor
        · intro hle
          have h1 := Nat.add_le_add_left hle (64 * (blk + 1))
          rw [Nat.add_sub_of_le (Nat.mul_succ 64 blk ▸ hblkBound),
            ← Nat.mul_succ, Nat.mul_comm] at h1
          exact (Nat.le_div_iff_mul_le (by decide : 0 < 64)).mpr h1
        · intro hlt
          have h1 : 64 * (blk + 1) + 64 ≤ n :=
            Nat.mul_succ 64 (blk + 1) ▸
              Nat.le_trans (Nat.mul_le_mul_left 64 hlt) (Nat.mul_div_le n 64)
          exact Nat.le_sub_of_add_le' h1
      rw [hcop1, hcip1, hclen1, hmoreEq]
      have hunf : chacha20XorBlocksLoopLeak out ks64 inp kn44 nb (nb - blk) =
          [.call "chacha20_block"] ++ chacha20BlockLeak ks64 kn44 (kn44 + 32) ++
          chacha20XorWordLoopLeak (out + BitVec.ofNat 64 (64 * blk)) ks64
            (inp + BitVec.ofNat 64 (64 * blk)) 8 ++
          [.branch (decide (blk + 1 < nb))] ++
            chacha20XorBlocksLoopLeak out ks64 inp kn44 nb (nb - (blk + 1)) := by
        have hnbk : nb - blk = (nb - (blk + 1)) + 1 := n_sub_eq_succ hblkLt
        have hsub : nb - (nb - (blk + 1) + 1) = blk := n_sub_sub_succ hblkLt
        conv => lhs; rw [hnbk, chacha20XorBlocksLoopLeak, hsub]
      rw [hunf, ← List.append_assoc, ← List.append_assoc] at htrb
      refine ⟨fun hmore => ?_, fun hdone => ?_⟩
      · have hblk1 : blk + 1 < nb := of_decide_eq_true hmore
        dsimp only [wpGen, ObsSem.ct, vals, Arg.val]
        refine hL (nb - 1 - (blk + 1)) _ mw _ (hr ▸ dec_sub1_lt hblk1)
          ⟨blk + 1, hblk1, rfl, rfl, rfl, rfl, hmw, ?_⟩
        simpa only [List.append_assoc, List.cons_append, List.nil_append] using htrb
      · have hsub0 : nb - (blk + 1) = 0 := n_sub_zero_of_not_lt (of_decide_eq_false hdone)
        have hblk1Eq : blk + 1 = nb :=
          Nat.le_antisymm hblkLt (Nat.not_lt.mp (of_decide_eq_false hdone))
        have hremEq : n - 64 * (blk + 1) = rem := by rw [hblk1Eq]; exact n_sub_mul_div n 64
        dsimp only [wpGen, ObsSem.ct, vals, Arg.val]
        refine hB _ mw _ ⟨by rw [hblk1Eq], by rw [hblk1Eq], by rw [hremEq], hmw, ?_⟩
        rw [hsub0, chacha20XorBlocksLoopLeak, List.append_nil] at htrb
        simpa only [List.append_assoc, List.cons_append, List.nil_append] using htrb
    · have hn64 : n < 64 := Nat.lt_of_not_le (of_decide_eq_false h64False)
      have hnb0 : nb = 0 := Nat.div_eq_of_lt hn64
      dsimp only [wpGen, ObsSem.ct, vals, Arg.val]
      refine hT (out, inp, BitVec.ofNat 64 n, ctr0, ()) m _
        ⟨by simp [bOff, hnb0], by simp [bOff, hnb0], by simp [rem, Nat.mod_eq_of_lt hn64], hm, ?_⟩
      simp [nb, hnb0, chacha20XorBlocksLoopLeak]

/-- CT soundness of `chacha20_xor_core`: exact 64-byte word loop + byte tail trace
(`0` secret branches). -/
public theorem chacha20XorCore_ct_sound :
    ∀ args m tr Q X,
      chaChaPolyCtEnv.call "chacha20_xor_core" [i64, i64, i64, i64, i64, i32] [] args m tr Q X →
      Func.wpGen ObsSem.ct chaChaPolyCtEnv chacha20XorCoreBody args m tr Q X := by
  rintro ⟨out, ks64, inp, len, kn44, ctr0, ⟨⟩⟩ m tr₀ Q X ⟨n, R, hnLt, rfl, hm, hQ⟩
  exact chacha20XorCore_gen_ct (fun _ _ _ _ _ h => h)
    (fun {F _} h => ⟨region out n ⋆ F, by fperm h⟩) hnLt hm hQ

/-- `chacha20_xor_core` satisfies SmoothCT `Func.IsCT`. -/
public theorem chacha20XorCore_isCT :
    Func.IsCT (Pub := BitVec 64 × BitVec 64 × BitVec 64 × Nat × BitVec 64)
      (Sec := BitVec 32 × Mem 64)
      chaChaPolyCtEnv chacha20XorCoreBody
      (fun (out, ks64, inp, n, kn44) (ctr0, _) =>
        (out, ks64, inp, BitVec.ofNat 64 n, kn44, ctr0, ()))
      (fun _ (_, m) => m)
      (fun (out, ks64, inp, n, kn44) (_, m) => n < 2 ^ 64 ∧
        ∃ R, (region out n ⋆ region ks64 64 ⋆ region inp n ⋆ region kn44 44 ⋆ R) m)
      (fun (out, ks64, inp, n, kn44) => chacha20XorCoreLeak out ks64 inp n kn44) := by
  rintro ⟨out, ks64, inp, n, kn44⟩ ⟨ctr0, m⟩ tr₀ ⟨hn, R, hm⟩
  exact chacha20XorCore_ct_sound
    (out, ks64, inp, BitVec.ofNat 64 n, kn44, ctr0, ()) m tr₀ _ _
    ⟨n, R, hn, rfl, hm, fun _ _ => rfl⟩

end LeanQbe.T.Examples.Crypto.ChaChaPoly
