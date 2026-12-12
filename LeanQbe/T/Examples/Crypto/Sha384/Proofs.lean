/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Crypto.Sha384.ProofsWp
public import LeanQbe.T.Examples.Crypto.CtKit
public import LeanQbe.T.SemExt.CT
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Rules
import LeanQbe.T.WPGenLemmas
import LeanQbe.T.OpsLemmas
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Examples.FastInterp.KitLemmas

/-!
# Verified Constant-Time DOIT Noninterference Proofs for SHA-384, HMAC-SHA384, & HKDF-SHA384

Proves (`<= std3`, `0` sorry, `0` warnings):
1. Deterministic public-address/public-length `LeakTrace` contracts (`ObsSem.ct`) for all
   functions in `sha384Mod` (`sha384CtEnv`).
2. `Func.IsCT`, 2-run trace noninterference (`Func.ct_noninterference`), and conjoined
   functional + CT (`Func.wp_and_ct_conj`) for `sha384HashFn`, `hmacSha384Fn`,
   `hmacSha384VerifyFn` (leak trace strictly independent of MAC equality), `hkdfExtractSha384Fn`,
   and `hkdfExpandSha384Fn`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Crypto.Sha384

open LeanQbe.T LeanQbe.T.SemExt LeanQbe.T.ProofUtil LeanQbe.T.FastInterp
open LeanQbe.T.Examples.FastInterp LeanQbe.T.Examples.Crypto.CtKit
open LeanQbe.T.Examples.Crypto.Sha512 LeanQbe.T.Examples.Crypto.Sha512.Spec
open LeanQbe.T.Examples.Crypto.Sha384.Spec Std.ExtHashMap

/-! ## 1. Region & Structural `ObsSem.ct` Combinators -/

private theorem sep_swap2 {A B C : Mem 64 → Prop} :
    ∀ m, (A ⋆ (B ⋆ C)) m → (B ⋆ (A ⋆ C)) m := fun _ h => by
  rw [← sep_assoc, sep_comm A B, sep_assoc] at h; exact h
private theorem sep_lift {X P Q : Mem 64 → Prop} (f : ∀ m, P m → Q m) :
    ∀ m, (X ⋆ P) m → (X ⋆ Q) m := fun _ hm => sep_mono_r f hm
private theorem s0 {A B C : Mem 64 → Prop} :
    ∀ m, (A ⋆ (B ⋆ C)) m → (B ⋆ (A ⋆ C)) m := sep_swap2
private theorem s1 {X A B C : Mem 64 → Prop} :
    ∀ m, (X ⋆ (A ⋆ (B ⋆ C))) m → (X ⋆ (B ⋆ (A ⋆ C))) m := sep_lift s0
private theorem s2 {X0 X1 A B C : Mem 64 → Prop} :
    ∀ m, (X0 ⋆ (X1 ⋆ (A ⋆ (B ⋆ C)))) m → (X0 ⋆ (X1 ⋆ (B ⋆ (A ⋆ C)))) m := sep_lift s1
private theorem s3 {X0 X1 X2 A B C : Mem 64 → Prop} :
    ∀ m, (X0 ⋆ (X1 ⋆ (X2 ⋆ (A ⋆ (B ⋆ C))))) m → (X0 ⋆ (X1 ⋆ (X2 ⋆ (B ⋆ (A ⋆ C))))) m := sep_lift s2
private theorem s4 {X0 X1 X2 X3 A B C : Mem 64 → Prop} :
    ∀ m, (X0 ⋆ (X1 ⋆ (X2 ⋆ (X3 ⋆ (A ⋆ (B ⋆ C)))))) m →
      (X0 ⋆ (X1 ⋆ (X2 ⋆ (X3 ⋆ (B ⋆ (A ⋆ C)))))) m := sep_lift s3
private theorem s5 {X0 X1 X2 X3 X4 A B C : Mem 64 → Prop} :
    ∀ m, (X0 ⋆ (X1 ⋆ (X2 ⋆ (X3 ⋆ (X4 ⋆ (A ⋆ (B ⋆ C))))))) m →
      (X0 ⋆ (X1 ⋆ (X2 ⋆ (X3 ⋆ (X4 ⋆ (B ⋆ (A ⋆ C))))))) m := sep_lift s4
private theorem s6 {X0 X1 X2 X3 X4 X5 A B C : Mem 64 → Prop} :
    ∀ m, (X0 ⋆ (X1 ⋆ (X2 ⋆ (X3 ⋆ (X4 ⋆ (X5 ⋆ (A ⋆ (B ⋆ C)))))))) m →
      (X0 ⋆ (X1 ⋆ (X2 ⋆ (X3 ⋆ (X4 ⋆ (X5 ⋆ (B ⋆ (A ⋆ C)))))))) m := sep_lift s5
private theorem s7 {X0 X1 X2 X3 X4 X5 X6 A B C : Mem 64 → Prop} :
    ∀ m, (X0 ⋆ (X1 ⋆ (X2 ⋆ (X3 ⋆ (X4 ⋆ (X5 ⋆ (X6 ⋆ (A ⋆ (B ⋆ C))))))))) m →
      (X0 ⋆ (X1 ⋆ (X2 ⋆ (X3 ⋆ (X4 ⋆ (X5 ⋆ (X6 ⋆ (B ⋆ (A ⋆ C))))))))) m := sep_lift s6
private theorem s8 {X0 X1 X2 X3 X4 X5 X6 X7 A B C : Mem 64 → Prop} :
    ∀ m, (X0 ⋆ (X1 ⋆ (X2 ⋆ (X3 ⋆ (X4 ⋆ (X5 ⋆ (X6 ⋆ (X7 ⋆ (A ⋆ (B ⋆ C)))))))))) m →
      (X0 ⋆ (X1 ⋆ (X2 ⋆ (X3 ⋆ (X4 ⋆ (X5 ⋆ (X6 ⋆ (X7 ⋆ (B ⋆ (A ⋆ C)))))))))) m := sep_lift s7
private theorem s9 {X0 X1 X2 X3 X4 X5 X6 X7 X8 A B C : Mem 64 → Prop} :
    ∀ m, (X0 ⋆ (X1 ⋆ (X2 ⋆ (X3 ⋆ (X4 ⋆ (X5 ⋆ (X6 ⋆ (X7 ⋆ (X8 ⋆ (A ⋆ (B ⋆ C))))))))))) m →
      (X0 ⋆ (X1 ⋆ (X2 ⋆ (X3 ⋆ (X4 ⋆ (X5 ⋆ (X6 ⋆ (X7 ⋆ (X8 ⋆ (B ⋆ (A ⋆ C))))))))))) m :=
  sep_lift s8

private theorem load_reg_u8 {a : BitVec 64} {len i : Nat} {R : Mem 64 → Prop} {m : Mem 64}
    (hi : i < len) (hle : len ≤ 2 ^ 64) (hm : (region a len ⋆ R) m) :
    ∃ v : BitVec 8, loadVal m i8 (a + BitVec.ofNat 64 i) = some v :=
  load_region_bits (b := 1) (by decide) hi hle hm

private theorem store_reg_u8 {a : BitVec 64} {len i : Nat} (v : BitVec 8) {R : Mem 64 → Prop}
    {m : Mem 64} (hi : i < len) (hle : len ≤ 2 ^ 64) (hm : (region a len ⋆ R) m) :
    storeOk m i8 (a + BitVec.ofNat 64 i) ∧
      (region a len ⋆ R) (storeMem m i8 (a + BitVec.ofNat 64 i) v) :=
  store_region_bits v (b := 1) (by decide) hi hle hm

private theorem load_reg_u64 {a : BitVec 64} {len off : Nat} {R : Mem 64 → Prop} {m : Mem 64}
    (hoff : off + 8 ≤ len) (hle : len ≤ 2 ^ 64) (hm : (region a len ⋆ R) m) :
    ∃ v : BitVec 64, loadVal m i64 (a + BitVec.ofNat 64 off) = some v :=
  load_region_bits (b := 8) (by decide) hoff hle hm

private theorem store_reg_u64 {a : BitVec 64} {len off : Nat} (v : BitVec 64) {R : Mem 64 → Prop}
    {m : Mem 64} (hoff : off + 8 ≤ len) (hle : len ≤ 2 ^ 64) (hm : (region a len ⋆ R) m) :
    storeOk m i64 (a + BitVec.ofNat 64 off) ∧
      (region a len ⋆ R) (storeMem m i64 (a + BitVec.ofNat 64 off) v) :=
  store_region_bits v (b := 8) (by decide) hoff hle hm

private theorem bv64_ct_ule_maxMsg (x : BitVec 64) :
    (CmpOp.ule.evalBits (BitVec.ofNat 64 maxMsgBytes) x = true ↔ ¬ x.toNat < maxMsgBytes) ∧
      (CmpOp.ule.evalBits (BitVec.ofNat 64 maxMsgBytes) x = false ↔ x.toNat < maxMsgBytes) := by
  have hm : (BitVec.ofNat 64 maxMsgBytes).toNat = maxMsgBytes := by decide
  constructor <;> simp [CmpOp.evalBits, BitVec.ule, hm]

private theorem wpGen_ct_initKRange {Γ : WpEnvG LeakTrace} {rs : List Ty}
    {Q : PostG LeakTrace rs} {X : XPostG LeakTrace} {kptr : BitVec 64} {R : Mem 64 → Prop}
    {k : Expr Val (ContG LeakTrace) rs} (count start : Nat) (hbound : start + count ≤ 80)
    {m : Mem 64} {tr : LeakTrace} (hm : (region kptr 640 ⋆ R) m) (hk : ∀ m', (region kptr 640 ⋆
      R) m' → wpGen ObsSem.ct Γ Q X k m' (tr ++ iterLeak start count fun i =>
      [.store i64 (kptr + BitVec.ofNat 64 (8 * i))])) :
    wpGen ObsSem.ct Γ Q X (initKRangeK kptr count start k) m tr := by
  induction count generalizing start m tr with
  | zero => simpa [initKRangeK, iterLeak] using hk m hm
  | succ c ih =>
    dsimp only [initKRangeK]; t_ct_unfold_raw
    have hst := store_reg_u64 (k512Imm start) (a := kptr) (len := 640) (off := 8 * start)
      (by omega) (by decide) hm
    exact ⟨hst.1, ih (start + 1) (by omega) hst.2 fun m' hm' => by
      simpa only [iterLeak, ← List.append_assoc] using hk m' hm'⟩

private theorem wpGen_ct_for1 {Γ : WpEnvG LeakTrace} {rs : List Ty} {Q : PostG LeakTrace rs}
    {X : XPostG LeakTrace} {lim : Arg Val i64} {nLim : BitVec 64} (hlim : lim.val = nLim)
    (step : Val i64 → ContG LeakTrace [i64] → Expr Val (ContG LeakTrace) rs)
    {k : Expr Val (ContG LeakTrace) rs} (Inv : Nat → Mem 64 → Prop) (lstep : Nat → LeakTrace)
    {m : Mem 64} {tr : LeakTrace} (hm : Inv 0 m) (hstep : ∀ J i m' tr', i < nLim.toNat → Inv i m' →
      tr' = tr ++ iterLeak 0 i (fun j => [.branch true] ++ lstep j) ++ [.branch true] →
      (∀ m'' tr'', Inv (i + 1) m'' → tr'' = tr' ++ lstep i → J (BitVec.ofNat 64 (i + 1), ()) m''
        tr'') → wpGen ObsSem.ct Γ Q X (step (BitVec.ofNat 64 i) J) m' tr') (hk : ∀ m',
      Inv nLim.toNat m' → wpGen ObsSem.ct Γ Q X k m' (tr ++ forLeak nLim.toNat lstep)) :
    wpGen ObsSem.ct Γ Q X (.group (sig := [[]]) (fun _ => .cons (fun _ => k) .nil) fun Js =>
        .group (sig := [[i64]]) (fun Ls => .cons (fun p =>
            .let_ { sig := [i64, i64], code := .cmp .ult i64 .bool rfl, args := (.var p.1, lim,
              ()) } fun c => .jnz (.var c.1) (step p.1 Ls.1) (.jump Js.1 ())) .nil)
          fun Ls => .jump Ls.1 (.imm 0, ())) m tr := by
  subst hlim
  refine wpGen_ct_join_group (fun _ m' tr' => Inv lim.val.toNat m' ∧ tr' = tr ++
      forLeak lim.val.toNat lstep) (fun _ _ m' tr' ⟨hm', htr'⟩ => htr' ▸ hk m' hm') fun Jd hJd => ?_
  refine wpGen_ct_loop_group (fun n (idx, _) m' tr' => n ≤ lim.val.toNat ∧
      idx = BitVec.ofNat 64 (lim.val.toNat - n) ∧ Inv (lim.val.toNat - n) m' ∧
      tr' = tr ++ iterLeak 0 (lim.val.toNat - n) fun j => [.branch true] ++ lstep j) ?_ ?_
  · intro J n (idx, _) m' tr' ih ⟨hn, hidx, hm', htr'⟩; t_ct_unfold_raw
    dsimp only [CmpOp.evalBits]; let i := lim.val.toNat - n
    have hult := bv64_ult_iff (i := i) (c := lim.val) (by omega); rw [← hidx] at hult
    refine ⟨fun hc => ?_, fun hc => ?_⟩
    · have hi := hult.1 hc; rw [hc, hidx]
      refine hstep J i m' _ hi hm' (htr' ▸ rfl) fun m'' tr'' hm'' htr'' => ?_
      have hsub : lim.val.toNat - (lim.val.toNat - (i + 1)) = i + 1 := by omega
      refine ih (lim.val.toNat - (i + 1)) _ _ _ (by omega)
        ⟨by omega, by rw [hsub], by rw [hsub]; exact hm'', ?_⟩
      rw [hsub, htr'', htr']; exact forLeak_step tr i lstep
    · have := hult.2 hc; have heq : i = lim.val.toNat := by omega
      rw [hc]; refine hJd () _ _ ⟨heq ▸ hm', ?_⟩
      simp only [htr', i, heq, forLeak, List.append_assoc]
  · intro J hJ; t_ct_unfold_raw; exact hJ lim.val.toNat (0#64, ()) m tr
      ⟨Nat.le_refl _, by simp, (Nat.sub_self _).symm ▸ hm, by simp [iterLeak]⟩

private theorem wpGen_ct_zeroU64 {Γ : WpEnvG LeakTrace} {rs : List Ty}
    {Q : PostG LeakTrace rs} {X : XPostG LeakTrace} (dst count : BitVec 64)
    {len : Nat} {R : Mem 64 → Prop} {k : Expr Val (ContG LeakTrace) rs} {m : Mem 64}
    {tr : LeakTrace} (hfit : 8 * count.toNat ≤ len) (hle : len ≤ 2 ^ 64)
    (hm : (region dst len ⋆ R) m) (hk : ∀ m', (region dst len ⋆ R) m' → wpGen ObsSem.ct Γ Q X k m'
      (tr ++ forLeak count.toNat fun i => [.store i64 (dst + BitVec.ofNat 64 (8 * i))])) :
    wpGen ObsSem.ct Γ Q X (zeroU64K dst count k) m tr := by
  dsimp only [zeroU64K]
  refine wpGen_ct_for1 (lim := .imm count) (nLim := count) rfl
    (fun idx J => .let_ (op2 (.shl i64) (.var idx) (.imm 3)) fun (o, _) =>
      .let_ (op2 (.add i64) (.var dst) (.var o)) fun (p, _) => .store (t := i64) (.imm 0) (.var p)
      (.let_ (op2 (.add i64) (.var idx) (.imm 1)) fun (nx, _) => .jump J (.var nx, ())))
    (fun _ m' => (region dst len ⋆ R) m') (fun i => [.store i64 (dst + BitVec.ofNat 64 (8 * i))])
    hm ?_ hk
  rintro J i m' _ hi hm' rfl hJ; t_ct_unfold_raw
  have hst := store_reg_u64 0#64 (a := dst) (len := len) (off := 8 * i) (by omega) hle hm'
  rw [bv64_shl3_eq, bv64_ofNat_add_one i]
  exact ⟨hst.1, hJ _ _ hst.2 rfl⟩

private theorem wpGen_ct_copyBytes {Γ : WpEnvG LeakTrace} {rs : List Ty}
    {Q : PostG LeakTrace rs} {X : XPostG LeakTrace} (dst src n : BitVec 64)
    {dlen slen : Nat} {R : Mem 64 → Prop} {k : Expr Val (ContG LeakTrace) rs} {m : Mem 64}
    {tr : LeakTrace} (hd : n.toNat ≤ dlen) (hs : n.toNat ≤ slen) (hdle : dlen ≤ 2 ^ 64)
    (hsle : slen ≤ 2 ^ 64) (hm : (region dst dlen ⋆ region src slen ⋆ R) m)
    (hk : ∀ m', (region dst dlen ⋆ region src slen ⋆ R) m' → wpGen ObsSem.ct Γ Q X k m' (tr ++
      forLeak n.toNat fun i => [.load i8 (src + BitVec.ofNat 64 i),
        .store i8 (dst + BitVec.ofNat 64 i)])) :
    wpGen ObsSem.ct Γ Q X (copyBytesK dst src n k) m tr := by
  dsimp only [copyBytesK]
  refine wpGen_ct_for1 (lim := .var n) (nLim := n) rfl
    (fun idx J => .let_ (op2 (.add i64) (.var src) (.var idx)) fun (sp, _) =>
      .load i8 (.var sp) fun b => .let_ (op2 (.add i64) (.var dst) (.var idx)) fun (dp, _) =>
      .store (t := i8) (.var b) (.var dp) (.let_ (op2 (.add i64) (.var idx) (.imm 1)) fun (nx, _) =>
      .jump J (.var nx, ())))
    (fun _ m' => (region dst dlen ⋆ region src slen ⋆ R) m') (fun i => [.load i8 (src + BitVec.ofNat
    64 i), .store i8 (dst + BitVec.ofNat 64 i)]) hm ?_ hk
  rintro J i m' _ hi hm' rfl hJ; t_ct_unfold_raw
  have ⟨v, hv⟩ := load_reg_u8 (a := src) (len := slen) (i := i) (R := region dst dlen ⋆ R)
    (by omega) hsle (sep_ac hm')
  have hst := store_reg_u8 v (a := dst) (len := dlen) (i := i) (R := region src slen ⋆ R)
    (by omega) hdle (by rw [← sep_assoc]; exact hm')
  exact ⟨v, hv, hst.1, bv64_ofNat_add_one i ▸ hJ _ _ (by rw [sep_assoc]; exact hst.2)
    (by simp [List.append_assoc])⟩

private theorem wpGen_ct_round1K {Γ : WpEnvG LeakTrace} {rs : List Ty} {Q : PostG LeakTrace rs}
    {X : XPostG LeakTrace} (a b c d e f g h kt wt : BitVec 64) (k : BitVec 64 → BitVec 64 →
      BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Expr Val (ContG
      LeakTrace) rs) {m : Mem 64} {tr : LeakTrace} (hk : ∀ a' b' c' d' e' f' g' h',
      wpGen ObsSem.ct Γ Q X (k a' b' c' d' e' f' g' h') m tr) :
    wpGen ObsSem.ct Γ Q X (sha512Round1K a b c d e f g h kt wt k) m tr := by
  dsimp only [sha512Round1K]; t_ct_unfold_raw; exact hk _ _ _ _ _ _ _ _

/-! ## 2. Deterministic Public-Only `LeakTrace` Definitions & `sha384CtEnv` -/

@[expose] public def loads8 (st : BitVec 64) : LeakTrace :=
  ([st, st + 8, st + 16, st + 24, st + 32, st + 40, st + 48, st + 56] : List _).map (.load i64)
@[expose] public def stores8 (st : BitVec 64) : LeakTrace :=
  ([st, st + 8, st + 16, st + 24, st + 32, st + 40, st + 48, st + 56] : List _).map (.store i64)
@[expose] public def loads6 (p : BitVec 64) : LeakTrace :=
  ([p, p + 8, p + 16, p + 24, p + 32, p + 40] : List _).map (.load i64)

@[expose] public def sha512InitKLeak (kptr : BitVec 64) : LeakTrace :=
  iterLeak 0 80 fun i => [.store i64 (kptr + BitVec.ofNat 64 (8 * i))]
@[expose] public def sha512CompressWLeak (st blk kptr wptr : BitVec 64) : LeakTrace :=
  loads8 st ++ doWhileLeak 0 16 (fun i => [.load i64 (blk + BitVec.ofNat 64 (8 * i)),
    .store i64 (wptr + BitVec.ofNat 64 (8 * i)), .load i64 (kptr + BitVec.ofNat 64 (8 * i))]) ++
  doWhileLeak 16 64 (fun i => [.load i64 (wptr + BitVec.ofNat 64 (8 * (i % 16))),
    .load i64 (wptr + BitVec.ofNat 64 (8 * ((i + 1) % 16))), .load i64 (wptr + BitVec.ofNat 64
      (8 * ((i + 9) % 16))), .load i64 (wptr + BitVec.ofNat 64 (8 * ((i + 14) % 16))),
    .store i64 (wptr + BitVec.ofNat 64 (8 * (i % 16))), .load i64 (kptr + BitVec.ofNat 64
      (8 * i))]) ++ stores8 st
@[expose] public def sha512CompressBlocksLeak (st data n kptr wk : BitVec 64) : LeakTrace :=
  forLeak n.toNat fun i => [.call "sha512_compress_w"] ++ sha512CompressWLeak st (data +
    BitVec.ofNat 64 (128 * i)) kptr wk
@[expose] public def sha512FinalizeTailLeak (st tail len kptr wk : BitVec 64) : LeakTrace :=
  let blk := wk + 128
  forLeak 16 (fun i => [.store i64 (blk + BitVec.ofNat 64 (8 * i))]) ++
  forLeak len.toNat (fun i => [.load i8 (tail + BitVec.ofNat 64 i), .store i8 (blk + BitVec.ofNat
    64 i)]) ++ [.store i8 (blk + len)] ++ (if len.toNat < 112 then [.branch true, .store i64 (blk +
      112), .store i64 (blk + 120), .call "sha512_compress_w"] ++ sha512CompressWLeak st blk kptr wk
  else [.branch false, .call "sha512_compress_w"] ++ sha512CompressWLeak st blk kptr wk ++ forLeak
    14 (fun i => [.store i64 (blk + BitVec.ofNat 64 (8 * i))]) ++ [.store i64 (blk + 112), .store
    i64 (blk + 120), .call "sha512_compress_w"] ++ sha512CompressWLeak st blk kptr wk)

@[expose] public def sha384InitIvLeak (st : BitVec 64) : LeakTrace := stores8 st
@[expose] public def sha384StoreBeLeak (out st : BitVec 64) : LeakTrace := forLeak 6 fun i =>
  [.load i64 (st + BitVec.ofNat 64 (8 * i)), .store i64 (out + BitVec.ofNat 64 (8 * i))]
@[expose] public def ctEq48Leak (pa pb : BitVec 64) : LeakTrace := loads6 pa ++ loads6 pb
@[expose] public def sha384MemzeroLeak (buf len : BitVec 64) : LeakTrace :=
  if len = 0#64 then [.branch true]
  else [.branch false] ++ doWhileLeak 0 len.toNat fun i => [.store i8 (buf + BitVec.ofNat 64 i)]
@[expose] public def sha384CopyBytesLeak (dst src len : BitVec 64) : LeakTrace :=
  if len = 0#64 then [.branch true]
  else [.branch false] ++ doWhileLeak 0 len.toNat fun i =>
    [.load i8 (src + BitVec.ofNat 64 i), .store i8 (dst + BitVec.ofNat 64 i)]
@[expose] public def sha384XorPad128Leak (dst src : BitVec 64) : LeakTrace := forLeak 16 fun i =>
  [.load i64 (src + BitVec.ofNat 64 (8 * i)), .store i64 (dst + BitVec.ofNat 64 (8 * i))]

@[expose] public def sha384CtxAlignLeak (ctx data len kptr : BitVec 64) : LeakTrace :=
  [.call "sha512_compress_blocks"] ++
    sha512CompressBlocksLeak ctx data (len >>> (7 : Nat)) kptr (ctx + 192) ++
  [.call "sha384_copy_bytes"] ++
    sha384CopyBytesLeak (ctx + 64) (data + ((len >>> (7 : Nat)) <<< (7 : Nat))) (len &&& 127#64)

@[expose] public def sha384CtxUpdateLeak (ctx total data len kptr : BitVec 64) : LeakTrace :=
  let blen := total &&& 127#64
  if blen = 0#64 then [.branch true] ++ sha384CtxAlignLeak ctx data len kptr
  else
    let need := 128#64 - blen
    if need.ule len then
      [.branch false, .branch true, .call "sha384_copy_bytes"] ++
        sha384CopyBytesLeak (ctx + 64 + blen) data need ++
      [.call "sha512_compress_w"] ++ sha512CompressWLeak ctx (ctx + 64) kptr (ctx + 192) ++
        sha384CtxAlignLeak ctx (data + need) (len - need) kptr
    else [.branch false, .branch false, .call "sha384_copy_bytes"] ++
      sha384CopyBytesLeak (ctx + 64 + blen) data len

@[expose] public def sha384CtxFinalLeak (out ctx total kptr : BitVec 64) : LeakTrace :=
  let buf := ctx + 64; let wptr := ctx + 192; let blen := total &&& 127#64
  let p80 := buf + blen; let zp := p80 + 1
  [.store i8 p80] ++ (if blen.toNat < 112 then
    [.branch true, .call "sha384_memzero"] ++ sha384MemzeroLeak zp (111#64 - blen) ++
    [.store i64 (buf + 112), .store i64 (buf + 120), .call "sha512_compress_w"] ++
      sha512CompressWLeak ctx buf kptr wptr ++
    [.call "sha384_store_be"] ++ sha384StoreBeLeak out ctx
  else
    [.branch false, .call "sha384_memzero"] ++ sha384MemzeroLeak zp (127#64 - blen) ++
    [.call "sha512_compress_w"] ++ sha512CompressWLeak ctx buf kptr wptr ++
    [.call "sha384_memzero"] ++ sha384MemzeroLeak buf 112#64 ++
    [.store i64 (buf + 112), .store i64 (buf + 120), .call "sha512_compress_w"] ++
      sha512CompressWLeak ctx buf kptr wptr ++
    [.call "sha384_store_be"] ++ sha384StoreBeLeak out ctx)

@[expose] public def sha384HashKLeak (out msg mlen kptr work : BitVec 64) : LeakTrace :=
  if mlen.toNat < maxMsgBytes then
    [.branch false, .call "sha384_init_iv"] ++ sha384InitIvLeak work ++
    [.call "sha512_compress_blocks"] ++ sha512CompressBlocksLeak work msg (mlen >>> (7 : Nat))
      kptr (work + 64) ++
    [.call "sha512_finalize_tail"] ++ sha512FinalizeTailLeak work (msg + (mlen &&& ~~~127#64))
      (mlen &&& 127#64) kptr (work + 64) ++
    [.call "sha384_store_be"] ++ sha384StoreBeLeak out work
  else [.branch true]

@[expose] public def sha384HashLeak (out msg mlen work : BitVec 64) : LeakTrace :=
  if mlen.toNat < maxMsgBytes then
    [.branch false, .call "sha512_init_k"] ++ sha512InitKLeak work ++
    [.call "sha384_hash_k"] ++ sha384HashKLeak out msg mlen work (work + 640) ++
    [.call "sha384_memzero"] ++ sha384MemzeroLeak work 960#64
  else [.branch true]

@[expose] public def hmacNormKey384Leak (kblk key klen kptr work : BitVec 64) : LeakTrace :=
  [.call "sha384_memzero"] ++ sha384MemzeroLeak kblk 128#64 ++
  (if 128 < klen.toNat then
    [.branch true, .call "sha384_hash_k"] ++ sha384HashKLeak kblk key klen kptr work
  else [.branch false, .call "sha384_copy_bytes"] ++ sha384CopyBytesLeak kblk key klen)

@[expose] public def hmacOuterHash384Leak (out opad idig kptr ctx : BitVec 64) : LeakTrace :=
  [.call "sha384_init_iv"] ++ sha384InitIvLeak ctx ++
  [.call "sha384_ctx_update"] ++ sha384CtxUpdateLeak ctx 0#64 opad 128#64 kptr ++
  [.call "sha384_ctx_update"] ++ sha384CtxUpdateLeak ctx 128#64 idig 48#64 kptr ++
  [.call "sha384_ctx_final"] ++ sha384CtxFinalLeak out ctx 176#64 kptr

@[expose] public def hmacSha384Leak (out key klen msg mlen work : BitVec 64) : LeakTrace :=
  if klen.toNat < maxMsgBytes then
    if mlen.toNat < maxMsgBytes then
      [.branch false, .branch false, .call "sha512_init_k"] ++ sha512InitKLeak work ++
      [.call "hmac_norm_key384"] ++ hmacNormKey384Leak (work + 960) key klen work (work + 640) ++
      [.call "sha384_xor_pad128"] ++ sha384XorPad128Leak (work + 832) (work + 960) ++
      [.call "sha384_init_iv"] ++ sha384InitIvLeak (work + 640) ++
      [.call "sha512_compress_w"] ++ sha512CompressWLeak (work + 640) (work + 832) work
        (work + 704) ++
      [.call "sha512_compress_blocks"] ++ sha512CompressBlocksLeak (work + 640) msg
        (mlen >>> (7 : Nat)) work (work + 704) ++
      [.call "sha512_finalize_tail"] ++ sha512FinalizeTailLeak (work + 640)
        (msg + (mlen &&& ~~~127#64)) (mlen &&& 127#64) work (work + 704) ++
      [.call "sha384_store_be"] ++ sha384StoreBeLeak (work + 1088) (work + 640) ++
      [.call "sha384_xor_pad128"] ++ sha384XorPad128Leak (work + 832) (work + 960) ++
      [.call "sha384_init_iv"] ++ sha384InitIvLeak (work + 640) ++
      [.call "sha512_compress_w"] ++ sha512CompressWLeak (work + 640) (work + 832) work
        (work + 704) ++
      [.call "sha512_finalize_tail"] ++ sha512FinalizeTailLeak (work + 640) (work + 1088) 48#64
        work (work + 704) ++
      [.call "sha384_store_be"] ++ sha384StoreBeLeak out (work + 640) ++
      [.call "sha384_memzero"] ++ sha384MemzeroLeak work 1152#64
    else [.branch false, .branch true]
  else [.branch true]

@[expose] public def hmacSha384VerifyLeak (tag key klen msg mlen work : BitVec 64) : LeakTrace :=
  [.call "hmac_sha384"] ++ hmacSha384Leak work key klen msg mlen (work + 48) ++
  (if klen.toNat < maxMsgBytes ∧ mlen.toNat < maxMsgBytes then
    [.branch false, .call "ct_eq48"] ++ ctEq48Leak tag work ++
    [.call "sha384_memzero"] ++ sha384MemzeroLeak work 48#64
  else [.branch true])

@[expose] public def hkdfExtractSha384Leak (prk salt slen ikm ilen work : BitVec 64) : LeakTrace :=
  [.call "hmac_sha384"] ++ hmacSha384Leak prk salt slen ikm ilen work

@[expose] public def hkdfExpandStepLeak (outWs okmLen info infoLen : BitVec 64) (i : Nat) :
    LeakTrace :=
  let ws := outWs + okmLen
  let plen : BitVec 64 := if i = 0 then 0#64 else 48#64
  let written := BitVec.ofNat 64 (48 * i)
  let takeL := BitVec.ofNat 64 (min 48 (okmLen.toNat - 48 * i))
  [.store i8 (ws + 1312), .call "sha384_xor_pad128"] ++
    sha384XorPad128Leak (ws + 1088) (ws + 960) ++
  [.call "sha384_init_iv"] ++ sha384InitIvLeak (ws + 640) ++
  [.call "sha384_ctx_update"] ++ sha384CtxUpdateLeak (ws + 640) 0#64 (ws + 1088) 128#64 ws ++
  [.call "sha384_ctx_update"] ++ sha384CtxUpdateLeak (ws + 640) 128#64 (ws + 1216) plen ws ++
  [.call "sha384_ctx_update"] ++
    sha384CtxUpdateLeak (ws + 640) (128#64 + plen) info infoLen ws ++
  [.call "sha384_ctx_update"] ++
    sha384CtxUpdateLeak (ws + 640) (128#64 + plen + infoLen) (ws + 1312) 1#64 ws ++
  [.call "sha384_ctx_final"] ++
    sha384CtxFinalLeak (ws + 1264) (ws + 640) (128#64 + plen + infoLen + 1#64) ws ++
  [.call "sha384_xor_pad128"] ++ sha384XorPad128Leak (ws + 1088) (ws + 960) ++
  [.call "hmac_outer_hash384"] ++
    hmacOuterHash384Leak (ws + 1216) (ws + 1088) (ws + 1264) ws (ws + 640) ++
  [.call "sha384_copy_bytes"] ++ sha384CopyBytesLeak (outWs + written) (ws + 1216) takeL

@[expose] public def hkdfExpandSha384Leak
    (outWs okmLen prk prkLen info infoLen : BitVec 64) : LeakTrace :=
  if 12240 < okmLen.toNat then [.branch true]
  else if prkLen.toNat < 48 then [.branch false, .branch true]
  else if ¬ prkLen.toNat < maxMsgBytes then [.branch false, .branch false, .branch true]
  else if ¬ infoLen.toNat < maxMsgBytes then
    [.branch false, .branch false, .branch false, .branch true]
  else if okmLen = 0#64 then
    [.branch false, .branch false, .branch false, .branch false, .branch true,
      .call "sha384_memzero"] ++ sha384MemzeroLeak (outWs + okmLen) 1360#64
  else
    let ws := outWs + okmLen
    [.branch false, .branch false, .branch false, .branch false, .branch false,
      .call "sha512_init_k"] ++ sha512InitKLeak ws ++
    [.call "hmac_norm_key384"] ++ hmacNormKey384Leak (ws + 960) prk prkLen ws (ws + 640) ++
    doWhileLeak 0 ((okmLen.toNat + 47) / 48) (hkdfExpandStepLeak outWs okmLen info infoLen) ++
    [.call "sha384_memzero"] ++ sha384MemzeroLeak ws 1360#64

public abbrev ctSpec (P : Mem 64 → Prop) (l : LeakTrace) :
    PostG LeakTrace [] → Mem 64 → LeakTrace → Prop :=
  fun Q m tr => ∃ R, (P ⋆ R) m ∧ ∀ m', (P ⋆ R) m' → Q () m' (tr ++ l)

public abbrev ctSpecCond (cond : Prop) [Decidable cond] (P : Mem 64 → Prop) (l : LeakTrace) :
    PostG LeakTrace [i64] → Mem 64 → LeakTrace → Prop :=
  fun Q m tr => if cond then ∃ R, (P ⋆ R) m ∧ ∀ m', (P ⋆ R) m' → Q (1#64, ()) m' (tr ++ l)
    else Q (0#64, ()) m (tr ++ l)

@[expose] public def sha512InitKCtSpec : SpecG LeakTrace [i64] [] := fun (kptr, ()) m tr Q _ =>
  ctSpec (region kptr 640) (sha512InitKLeak kptr) Q m tr
@[expose] public def sha512CompressWCtSpec : SpecG LeakTrace [i64, i64, i64, i64] [] :=
  fun (st, blk, kptr, wk, ()) m tr Q _ => ctSpec (region st 64 ⋆ region blk 128 ⋆ region kptr 640
    ⋆ region wk 128) (sha512CompressWLeak st blk kptr wk) Q m tr
@[expose] public def sha512CompressBlocksCtSpec : SpecG LeakTrace [i64, i64, i64, i64, i64] [] :=
  fun (st, data, nBlocks, kptr, wk, ()) m tr Q _ => ∃ dataLen R, 128 * nBlocks.toNat ≤ dataLen ∧
    dataLen ≤ 2 ^ 64 ∧ (region st 64 ⋆ region data dataLen ⋆ region kptr 640 ⋆ region wk 128 ⋆
    R) m ∧ ∀ m', (region st 64 ⋆ region data dataLen ⋆ region kptr 640 ⋆ region wk 128 ⋆ R) m' →
    Q () m' (tr ++ sha512CompressBlocksLeak st data nBlocks kptr wk)
@[expose] public def sha512FinalizeTailCtSpec :
    SpecG LeakTrace [i64, i64, i64, i64, i64, i64] [] :=
  fun (st, tail, len, _tot, kptr, wk, ()) m tr Q _ => ∃ tailLen R, len.toNat ≤ tailLen ∧
    len.toNat < 128 ∧ tailLen ≤ 2 ^ 64 ∧ (region st 64 ⋆ region tail tailLen ⋆ region kptr 640 ⋆
    region wk finalizeWorkBytes ⋆ R) m ∧ ∀ m', (region st 64 ⋆ region tail tailLen ⋆ region kptr 640
    ⋆ region wk finalizeWorkBytes ⋆ R) m' → Q () m' (tr ++ sha512FinalizeTailLeak st tail len
    kptr wk)
@[expose] public def sha384InitIvCtSpec : SpecG LeakTrace [i64] [] := fun (st, ()) m tr Q _ =>
  ctSpec (region st 64) (sha384InitIvLeak st) Q m tr
@[expose] public def sha384StoreBeCtSpec : SpecG LeakTrace [i64, i64] [] :=
  fun (out, st, ()) m tr Q _ =>
    ctSpec (region out 48 ⋆ region st 64) (sha384StoreBeLeak out st) Q m tr
@[expose] public def ctEq48CtSpec : SpecG LeakTrace [i64, i64] [i64] :=
  fun (pa, pb, ()) m tr Q _ => ∃ R, (region pa 48 ⋆ region pb 48 ⋆ R) m ∧
    ∀ r m', (region pa 48 ⋆ region pb 48 ⋆ R) m' → Q (r, ()) m' (tr ++ ctEq48Leak pa pb)
@[expose] public def sha384MemzeroCtSpec : SpecG LeakTrace [i64, i64] [] :=
  fun (buf, len, ()) m tr Q _ =>
    ctSpec (region buf len.toNat) (sha384MemzeroLeak buf len) Q m tr
@[expose] public def sha384CopyBytesCtSpec : SpecG LeakTrace [i64, i64, i64] [] :=
  fun (dst, src, len, ()) m tr Q _ => ∃ dlen slen R, len.toNat ≤ dlen ∧ len.toNat ≤ slen ∧
    dlen ≤ 2 ^ 64 ∧ slen ≤ 2 ^ 64 ∧ (region dst dlen ⋆ region src slen ⋆ R) m ∧ ∀ m',
    (region dst dlen ⋆ region src slen ⋆ R) m' → Q () m' (tr ++ sha384CopyBytesLeak dst src len)
@[expose] public def sha384XorPad128CtSpec : SpecG LeakTrace [i64, i64, i64] [] :=
  fun (dst, src, _, ()) m tr Q _ =>
    ctSpec (region dst 128 ⋆ region src 128) (sha384XorPad128Leak dst src) Q m tr
@[expose] public def sha384CtxUpdateCtSpec : SpecG LeakTrace [i64, i64, i64, i64, i64] [i64] :=
  fun (ctx, total, data, len, kptr, ()) m tr Q _ => ∃ slen R, len.toNat ≤ slen ∧
    slen ≤ 2 ^ 64 ∧ (region ctx 320 ⋆ region data slen ⋆ region kptr 640 ⋆ R) m ∧
    ∀ m', (region ctx 320 ⋆ region data slen ⋆ region kptr 640 ⋆ R) m' →
      Q (total + len, ()) m' (tr ++ sha384CtxUpdateLeak ctx total data len kptr)
@[expose] public def sha384CtxFinalCtSpec : SpecG LeakTrace [i64, i64, i64, i64] [] :=
  fun (out, ctx, total, kptr, ()) m tr Q _ =>
    ctSpec (region out 48 ⋆ region ctx 320 ⋆ region kptr 640)
      (sha384CtxFinalLeak out ctx total kptr) Q m tr
@[expose] public def sha384HashKCtSpec : SpecG LeakTrace [i64, i64, i64, i64, i64] [i64] :=
  fun (out, msg, mlen, kptr, work, ()) m tr Q _ => ctSpecCond (mlen.toNat < maxMsgBytes)
    (region out 48 ⋆ region msg mlen.toNat ⋆ region kptr 640 ⋆ region work 320)
    (sha384HashKLeak out msg mlen kptr work) Q m tr
@[expose] public def sha384HashCtSpec : SpecG LeakTrace [i64, i64, i64, i64] [i64] :=
  fun (out, msg, mlen, work, ()) m tr Q _ => ctSpecCond (mlen.toNat < maxMsgBytes)
    (region out 48 ⋆ region msg mlen.toNat ⋆ region work sha384HashWorkBytes)
    (sha384HashLeak out msg mlen work) Q m tr
@[expose] public def hmacNormKey384CtSpec : SpecG LeakTrace [i64, i64, i64, i64, i64] [] :=
  fun (kblk, key, klen, kptr, work, ()) m tr Q _ => klen.toNat < maxMsgBytes ∧
    ctSpec (region kblk 128 ⋆ region key klen.toNat ⋆ region kptr 640 ⋆ region work 320)
      (hmacNormKey384Leak kblk key klen kptr work) Q m tr
@[expose] public def hmacOuterHash384CtSpec : SpecG LeakTrace [i64, i64, i64, i64, i64] [] :=
  fun (out, opad, idig, kptr, ctx, ()) m tr Q _ =>
    ctSpec (region out 48 ⋆ region opad 128 ⋆ region idig 48 ⋆ region kptr 640 ⋆ region ctx 320)
      (hmacOuterHash384Leak out opad idig kptr ctx) Q m tr
@[expose] public def hmacSha384CtSpec : SpecG LeakTrace [i64, i64, i64, i64, i64, i64] [i64] :=
  fun (out, key, klen, msg, mlen, work, ()) m tr Q _ =>
    ctSpecCond (klen.toNat < maxMsgBytes ∧ mlen.toNat < maxMsgBytes)
      (region out 48 ⋆ region key klen.toNat ⋆ region msg mlen.toNat ⋆ region work
        hmacSha384WorkBytes) (hmacSha384Leak out key klen msg mlen work) Q m tr
@[expose] public def hmacSha384VerifyCtSpec :
    SpecG LeakTrace [i64, i64, i64, i64, i64, i64] [i64] :=
  fun (tag, key, klen, msg, mlen, work, ()) m tr Q _ =>
    if klen.toNat < maxMsgBytes ∧ mlen.toNat < maxMsgBytes then
      ∃ R, (region tag 48 ⋆ region key klen.toNat ⋆ region msg mlen.toNat ⋆
        region work hmacSha384VerifyWorkBytes ⋆ R) m ∧ ∀ r m', (region tag 48 ⋆ region key
        klen.toNat ⋆ region msg mlen.toNat ⋆ region work hmacSha384VerifyWorkBytes ⋆ R) m' →
        Q (r, ()) m' (tr ++ hmacSha384VerifyLeak tag key klen msg mlen work)
    else Q (0#64, ()) m (tr ++ hmacSha384VerifyLeak tag key klen msg mlen work)
@[expose] public def hkdfExtractSha384CtSpec :
    SpecG LeakTrace [i64, i64, i64, i64, i64, i64] [i64] :=
  fun (prk, salt, slen, ikm, ilen, work, ()) m tr Q _ =>
    ctSpecCond (slen.toNat < maxMsgBytes ∧ ilen.toNat < maxMsgBytes)
      (region prk 48 ⋆ region salt slen.toNat ⋆ region ikm ilen.toNat ⋆
        region work hmacSha384WorkBytes)
      (hkdfExtractSha384Leak prk salt slen ikm ilen work) Q m tr
@[expose] public def hkdfExpandSha384CtSpec :
    SpecG LeakTrace [i64, i64, i64, i64, i64, i64] [i64] :=
  fun (outWs, okmLen, prk, prkLen, info, infoLen, ()) m tr Q _ =>
    ctSpecCond (hkdfExpandValid384 okmLen prkLen infoLen)
      (region outWs (okmLen.toNat + hkdfExpandWorkBytes384) ⋆ region prk prkLen.toNat ⋆
        region info infoLen.toNat)
      (hkdfExpandSha384Leak outWs okmLen prk prkLen info infoLen) Q m tr

@[expose] public def sha384CtEnv : WpEnvG LeakTrace where
  call f as bs := match f, as, bs with
    | "sha512_init_k", [Ty.bits 64], [] => sha512InitKCtSpec
    | "sha512_compress_w", [Ty.bits 64, Ty.bits 64, Ty.bits 64, Ty.bits 64], [] =>
        sha512CompressWCtSpec
    | "sha512_compress_blocks",
        [Ty.bits 64, Ty.bits 64, Ty.bits 64, Ty.bits 64, Ty.bits 64], [] =>
        sha512CompressBlocksCtSpec
    | "sha512_finalize_tail",
        [Ty.bits 64, Ty.bits 64, Ty.bits 64, Ty.bits 64, Ty.bits 64, Ty.bits 64], [] =>
        sha512FinalizeTailCtSpec
    | "sha384_init_iv", [Ty.bits 64], [] => sha384InitIvCtSpec
    | "sha384_store_be", [Ty.bits 64, Ty.bits 64], [] => sha384StoreBeCtSpec
    | "ct_eq48", [Ty.bits 64, Ty.bits 64], [Ty.bits 64] => ctEq48CtSpec
    | "sha384_memzero", [Ty.bits 64, Ty.bits 64], [] => sha384MemzeroCtSpec
    | "sha384_copy_bytes", [Ty.bits 64, Ty.bits 64, Ty.bits 64], [] => sha384CopyBytesCtSpec
    | "sha384_xor_pad128", [Ty.bits 64, Ty.bits 64, Ty.bits 64], [] => sha384XorPad128CtSpec
    | "sha384_ctx_update",
        [Ty.bits 64, Ty.bits 64, Ty.bits 64, Ty.bits 64, Ty.bits 64], [Ty.bits 64] =>
        sha384CtxUpdateCtSpec
    | "sha384_ctx_final", [Ty.bits 64, Ty.bits 64, Ty.bits 64, Ty.bits 64], [] =>
        sha384CtxFinalCtSpec
    | "sha384_hash_k", [Ty.bits 64, Ty.bits 64, Ty.bits 64, Ty.bits 64, Ty.bits 64],
        [Ty.bits 64] => sha384HashKCtSpec
    | "sha384_hash", [Ty.bits 64, Ty.bits 64, Ty.bits 64, Ty.bits 64], [Ty.bits 64] =>
        sha384HashCtSpec
    | "hmac_norm_key384",
        [Ty.bits 64, Ty.bits 64, Ty.bits 64, Ty.bits 64, Ty.bits 64], [] =>
        hmacNormKey384CtSpec
    | "hmac_outer_hash384",
        [Ty.bits 64, Ty.bits 64, Ty.bits 64, Ty.bits 64, Ty.bits 64], [] =>
        hmacOuterHash384CtSpec
    | "hmac_sha384",
        [Ty.bits 64, Ty.bits 64, Ty.bits 64, Ty.bits 64, Ty.bits 64, Ty.bits 64], [Ty.bits 64] =>
        hmacSha384CtSpec
    | "hmac_sha384_verify",
        [Ty.bits 64, Ty.bits 64, Ty.bits 64, Ty.bits 64, Ty.bits 64, Ty.bits 64], [Ty.bits 64] =>
        hmacSha384VerifyCtSpec
    | "hkdf_extract_sha384",
        [Ty.bits 64, Ty.bits 64, Ty.bits 64, Ty.bits 64, Ty.bits 64, Ty.bits 64], [Ty.bits 64] =>
        hkdfExtractSha384CtSpec
    | "hkdf_expand_sha384",
        [Ty.bits 64, Ty.bits 64, Ty.bits 64, Ty.bits 64, Ty.bits 64, Ty.bits 64], [Ty.bits 64] =>
        hkdfExpandSha384CtSpec
    | _, _, _ => fun _ _ _ _ _ => False

/-! ## 3. Reused Core & Primitive `ObsSem.ct` Proofs (`sha384CtEnv`) -/

private theorem ctSpec_call {rs as : List Ty} {Q : PostG LeakTrace rs} {X : XPostG LeakTrace}
    {f : Sym} {args : Tup (Arg Val) as} {k : Expr Val (ContG LeakTrace) rs} {P R : Mem 64 → Prop}
    {l : LeakTrace} {m : Mem 64} {tr : LeakTrace}
    (hhas : ∀ Q0 X0, ctSpec P l Q0 m (tr ++ [.call f]) →
      sha384CtEnv.call f as [] (vals args) m (tr ++ [.call f]) Q0 X0)
    (hm : (P ⋆ R) m)
    (hk : ∀ m', (P ⋆ R) m' → wpGen ObsSem.ct sha384CtEnv Q X k m' ((tr ++ [.call f]) ++ l)) :
    wpGen ObsSem.ct sha384CtEnv Q X (.call (as := as) (bs := []) f args fun _ => k) m tr :=
  ⟨fun _ m' tr' => (P ⋆ R) m' ∧ tr' = (tr ++ [.call f]) ++ l, fun _ _ _ _ _ => False,
    hhas _ _ ⟨R, hm, fun _ hm' => ⟨hm', rfl⟩⟩, fun _ m' _ ⟨hm', htr'⟩ => htr' ▸ hk m' hm',
    fun _ _ _ _ _ hf => False.elim hf⟩

private theorem ctInitK_call {rs : List Ty} {Q : PostG LeakTrace rs} {X : XPostG LeakTrace}
    (kptr : BitVec 64) (R : Mem 64 → Prop) {k : Expr Val (ContG LeakTrace) rs} {m : Mem 64}
    {tr : LeakTrace} (hm : (region kptr 640 ⋆ R) m) (hk : ∀ m', (region kptr 640 ⋆ R) m' →
      wpGen ObsSem.ct sha384CtEnv Q X k m'
        (tr ++ [.call "sha512_init_k"] ++ sha512InitKLeak kptr)) :
    wpGen ObsSem.ct sha384CtEnv Q X (.call (as := [i64]) (bs := []) "sha512_init_k" (.var kptr, ())
      fun _ => k) m tr :=
  ctSpec_call (P := region kptr 640) (R := R) (l := sha512InitKLeak kptr) (fun _ _ h => h) hm
    fun m' hm' => by simpa only [List.append_assoc] using hk m' hm'

private theorem ctInitIv384_call {rs : List Ty} {Q : PostG LeakTrace rs} {X : XPostG LeakTrace}
    (st : BitVec 64) (R : Mem 64 → Prop) {k : Expr Val (ContG LeakTrace) rs} {m : Mem 64}
    {tr : LeakTrace} (hm : (region st 64 ⋆ R) m) (hk : ∀ m', (region st 64 ⋆ R) m' → wpGen
      ObsSem.ct sha384CtEnv Q X k m' (tr ++ [.call "sha384_init_iv"] ++ sha384InitIvLeak st)) :
    wpGen ObsSem.ct sha384CtEnv Q X (.call (as := [i64]) (bs := []) "sha384_init_iv" (.var st, ())
      fun _ => k) m tr :=
  ctSpec_call (P := region st 64) (R := R) (l := sha384InitIvLeak st) (fun _ _ h => h) hm
    fun m' hm' => by simpa only [List.append_assoc] using hk m' hm'

private theorem ctStoreBe384_call {rs : List Ty} {Q : PostG LeakTrace rs} {X : XPostG LeakTrace}
    (out st : BitVec 64) (R : Mem 64 → Prop) {k : Expr Val (ContG LeakTrace) rs} {m : Mem 64}
    {tr : LeakTrace} (hm : (region out 48 ⋆ region st 64 ⋆ R) m)
    (hk : ∀ m', (region out 48 ⋆ region st 64 ⋆ R) m' → wpGen ObsSem.ct sha384CtEnv Q X k m'
      (tr ++ [.call "sha384_store_be"] ++ sha384StoreBeLeak out st)) :
    wpGen ObsSem.ct sha384CtEnv Q X (.call (as := [i64, i64]) (bs := []) "sha384_store_be"
      (.var out, .var st, ()) fun _ => k) m tr :=
  ctSpec_call (P := region out 48 ⋆ region st 64) (R := R) (l := sha384StoreBeLeak out st)
    (fun _ _ h => h) hm fun m' hm' => by simpa only [List.append_assoc] using hk m' hm'

private theorem ctCompressW_call {rs : List Ty} {Q : PostG LeakTrace rs} {X : XPostG LeakTrace}
    (st blk kptr wk : BitVec 64) (R : Mem 64 → Prop) {k : Expr Val (ContG LeakTrace) rs}
    {m : Mem 64} {tr : LeakTrace} (hm : (region st 64 ⋆ region blk 128 ⋆ region kptr 640 ⋆
      region wk 128 ⋆ R) m) (hk : ∀ m', (region st 64 ⋆ region blk 128 ⋆ region kptr 640 ⋆
      region wk 128 ⋆ R) m' → wpGen ObsSem.ct sha384CtEnv Q X k m'
      (tr ++ [.call "sha512_compress_w"] ++ sha512CompressWLeak st blk kptr wk)) :
    wpGen ObsSem.ct sha384CtEnv Q X (.call (as := [i64, i64, i64, i64]) (bs := [])
      "sha512_compress_w" (.var st, .var blk, .var kptr, .var wk, ()) fun _ => k) m tr :=
  ctSpec_call (P := region st 64 ⋆ region blk 128 ⋆ region kptr 640 ⋆ region wk 128) (R := R)
    (l := sha512CompressWLeak st blk kptr wk) (fun _ _ h => h) hm
    fun m' hm' => by simpa only [List.append_assoc] using hk m' hm'

private theorem ctMemzero384_call {rs : List Ty} {Q : PostG LeakTrace rs} {X : XPostG LeakTrace}
    (buf len : BitVec 64) {n : Nat} (hn : len.toNat = n) (R : Mem 64 → Prop)
    {k : Expr Val (ContG LeakTrace) rs} {m : Mem 64} {tr : LeakTrace} (hm : (region buf n ⋆ R) m)
    (hk : ∀ m', (region buf n ⋆ R) m' → wpGen ObsSem.ct sha384CtEnv Q X k m'
      (tr ++ [.call "sha384_memzero"] ++ sha384MemzeroLeak buf len)) :
    wpGen ObsSem.ct sha384CtEnv Q X (.call (as := [i64, i64]) (bs := []) "sha384_memzero"
      (.var buf, .var len, ()) fun _ => k) m tr :=
  ctSpec_call (P := region buf len.toNat) (R := R) (l := sha384MemzeroLeak buf len)
    (fun _ _ h => h) (hn.symm ▸ hm) fun m' hm' => by
      simpa only [List.append_assoc] using hk m' (hn ▸ hm')

private theorem ctMemzero384_arg_call {rs : List Ty} {Q : PostG LeakTrace rs}
    {X : XPostG LeakTrace} (buf len : BitVec 64) {n : Nat} (hn : len.toNat = n)
    (R : Mem 64 → Prop) {k : Expr Val (ContG LeakTrace) rs} {m : Mem 64} {tr : LeakTrace}
    {lenArg : Arg Val i64} (hlen : lenArg.val = len) (hm : (region buf n ⋆ R) m)
    (hk : ∀ m', (region buf n ⋆ R) m' → wpGen ObsSem.ct sha384CtEnv Q X k m'
      (tr ++ [.call "sha384_memzero"] ++ sha384MemzeroLeak buf len)) :
    wpGen ObsSem.ct sha384CtEnv Q X (.call (as := [i64, i64]) (bs := []) "sha384_memzero"
      (.var buf, lenArg, ()) fun _ => k) m tr :=
  ctSpec_call (as := [i64, i64]) (args := (Arg.var buf, lenArg, ())) (P := region buf len.toNat)
    (R := R) (l := sha384MemzeroLeak buf len)
    (fun _ _ hs => by dsimp only [vals]; rw [hlen]; exact hs) (hn.symm ▸ hm) fun m' hm' => by
      simpa only [List.append_assoc] using hk m' (hn ▸ hm')

private theorem ctCopyBytes384_call {rs : List Ty} {Q : PostG LeakTrace rs} {X : XPostG LeakTrace}
    (dst src len : BitVec 64) {dlen slen : Nat} (hd : len.toNat ≤ dlen) (hs : len.toNat ≤ slen)
    (hdle : dlen ≤ 2 ^ 64) (hsle : slen ≤ 2 ^ 64) (R : Mem 64 → Prop)
    {k : Expr Val (ContG LeakTrace) rs} {m : Mem 64} {tr : LeakTrace}
    (hm : (region dst dlen ⋆ region src slen ⋆ R) m)
    (hk : ∀ m', (region dst dlen ⋆ region src slen ⋆ R) m' → wpGen ObsSem.ct sha384CtEnv Q X k m'
      (tr ++ [.call "sha384_copy_bytes"] ++ sha384CopyBytesLeak dst src len)) :
    wpGen ObsSem.ct sha384CtEnv Q X (.call (as := [i64, i64, i64]) (bs := []) "sha384_copy_bytes"
      (.var dst, .var src, .var len, ()) fun _ => k) m tr := by
  refine wpGen_ct_call_has (fun _ m' tr' => (region dst dlen ⋆ region src slen ⋆ R) m' ∧
      tr' = (tr ++ [.call "sha384_copy_bytes"]) ++ sha384CopyBytesLeak dst src len) ?_ ?_
  · rw [show sha384CtEnv.call "sha384_copy_bytes" [i64, i64, i64] [] = sha384CopyBytesCtSpec
      from rfl]
    exact ⟨dlen, slen, R, hd, hs, hdle, hsle, hm, fun m' hm' => ⟨hm', rfl⟩⟩
  · rintro ⟨⟩ m' _ ⟨hm', rfl⟩; simpa only [List.append_assoc] using hk m' hm'

private theorem ctXorPad128_call {rs : List Ty} {Q : PostG LeakTrace rs} {X : XPostG LeakTrace}
    (dst src pw : BitVec 64) (R : Mem 64 → Prop) {k : Expr Val (ContG LeakTrace) rs}
    {m : Mem 64} {tr : LeakTrace} (hm : (region dst 128 ⋆ region src 128 ⋆ R) m)
    (hk : ∀ m', (region dst 128 ⋆ region src 128 ⋆ R) m' → wpGen ObsSem.ct sha384CtEnv Q X k m'
      (tr ++ [.call "sha384_xor_pad128"] ++ sha384XorPad128Leak dst src)) :
    wpGen ObsSem.ct sha384CtEnv Q X (.call (as := [i64, i64, i64]) (bs := []) "sha384_xor_pad128"
      (.var dst, .var src, .var pw, ()) fun _ => k) m tr :=
  ctSpec_call (P := region dst 128 ⋆ region src 128) (R := R) (l := sha384XorPad128Leak dst src)
    (fun _ _ h => h) hm fun m' hm' => by simpa only [List.append_assoc] using hk m' hm'

public theorem sha512InitK_ct (Γ : WpEnvG LeakTrace) {kptr : BitVec 64} {R : Mem 64 → Prop}
    {m : Mem 64} {tr : LeakTrace} {Q : PostG LeakTrace []} {X : XPostG LeakTrace}
    (hm : (region kptr 640 ⋆ R) m) (hk : ∀ m', (region kptr 640 ⋆ R) m' → Q () m' (tr ++
      sha512InitKLeak kptr)) : Func.wpGen ObsSem.ct Γ sha512InitKFn.body (kptr, ()) m tr Q X :=
  wpGen_ct_initKRange 80 0 (by decide) hm hk

public theorem sha512CompressW_ct (Γ : WpEnvG LeakTrace) {st blk kptr wk : BitVec 64}
    {R : Mem 64 → Prop} {m : Mem 64} {tr : LeakTrace} {Q : PostG LeakTrace []}
    {X : XPostG LeakTrace}
    (hm : (region st 64 ⋆ region blk 128 ⋆ region kptr 640 ⋆ region wk 128 ⋆ R) m)
    (hk : ∀ m', (region st 64 ⋆ region blk 128 ⋆ region kptr 640 ⋆ region wk 128 ⋆ R) m' →
      Q () m' (tr ++ sha512CompressWLeak st blk kptr wk)) :
    Func.wpGen ObsSem.ct Γ sha512CompressWFn.body (st, blk, kptr, wk, ()) m tr Q X := by
  dsimp only [Func.wpGen, sha512CompressWFn, sha512CompressWLeak]; t_ct_unfold_raw
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, hl0, hl1, hl2, hl3, hl4, hl5, hl6, hl7⟩ :=
    load8_region_bits (b := 8) (by decide) (by decide) st
      (sep_ac hm : (region st 64 ⋆ (region blk 128 ⋆ region kptr 640 ⋆ region wk 128 ⋆ R)) m)
  refine ⟨h0, hl0, h1, hl1, h2, hl2, h3, hl3, h4, hl4, h5, hl5, h6, hl6, h7, hl7, ?_⟩
  let body1 : Nat → LeakTrace := fun i => [.load i64 (blk + BitVec.ofNat 64 (8 * i)),
    .store i64 (wk + BitVec.ofNat 64 (8 * i)), .load i64 (kptr + BitVec.ofNat 64 (8 * i))]
  let body2 : Nat → LeakTrace := fun i => [.load i64 (wk + BitVec.ofNat 64 (8 * (i % 16))),
    .load i64 (wk + BitVec.ofNat 64 (8 * ((i + 1) % 16))), .load i64 (wk + BitVec.ofNat 64
      (8 * ((i + 9) % 16))), .load i64 (wk + BitVec.ofNat 64 (8 * ((i + 14) % 16))),
    .store i64 (wk + BitVec.ofNat 64 (8 * (i % 16))), .load i64 (kptr + BitVec.ofNat 64 (8 * i))]
  let tr0 := tr ++ loads8 st; let tr1 := tr0 ++ doWhileLeak 0 16 body1
  refine wpGen_ct_join_group (ts := [i64, i64, i64, i64, i64, i64, i64, i64]) (fun _ m' tr' =>
      (region st 64 ⋆ region blk 128 ⋆ region kptr 640 ⋆ region wk 128 ⋆ R) m' ∧ tr' = tr1) ?_ ?_
  · rintro _ ⟨a'', b'', c'', d'', e'', f'', g'', h'', ⟨⟩⟩ m' tr' ⟨hm', htr'⟩
    subst htr'; t_ct_unfold_raw
    refine wpGen_ct_join_group (ts := [i64, i64, i64, i64, i64, i64, i64, i64]) (fun _ m'' tr'' =>
        (region st 64 ⋆ region blk 128 ⋆ region kptr 640 ⋆ region wk 128 ⋆ R) m'' ∧
        tr'' = tr1 ++ doWhileLeak 16 64 body2) ?_ ?_
    · rintro D ⟨a', b', c', d', e', f', g', h', ⟨⟩⟩ m'' tr'' ⟨hm'', htr''⟩; t_ct_unfold_raw
      have s := store8_region_bits (b := 8) (by decide) (by decide) st (h0 + a') (h1 + b')
        (h2 + c') (h3 + d') (h4 + e') (h5 + f') (h6 + g') (h7 + h') (sep_ac hm'' :
          (region st 64 ⋆ (region blk 128 ⋆ region kptr 640 ⋆ region wk 128 ⋆ R)) m'')
      have htr_fin : tr1 ++ doWhileLeak 16 64 body2 ++ [.store i64 st] ++ [.store i64 (st + 8)] ++
          [.store i64 (st + 16)] ++ [.store i64 (st + 24)] ++ [.store i64 (st + 32)] ++
          [.store i64 (st + 40)] ++ [.store i64 (st + 48)] ++ [.store i64 (st + 56)] =
          tr ++ sha512CompressWLeak st blk kptr wk := by
        dsimp only [tr1, tr0, sha512CompressWLeak, stores8]
        simp only [List.append_assoc, List.map_cons, List.map_nil]; rfl
      exact ⟨s.1, s.2.1, s.2.2.1, s.2.2.2.1, s.2.2.2.2.1, s.2.2.2.2.2.1, s.2.2.2.2.2.2.1,
        s.2.2.2.2.2.2.2.1, htr'' ▸ htr_fin ▸ hk _ (sep_ac s.2.2.2.2.2.2.2.2)⟩
    · intro Jd2 hJd2
      refine wpGen_ct_loop_group (fun n (idx, _, _, _, _, _, _, _, _, ()) m'' tr'' => 1 ≤ n ∧
          n ≤ 64 ∧ idx = BitVec.ofNat 64 (80 - n) ∧ (region st 64 ⋆ region blk 128 ⋆
            region kptr 640 ⋆ region wk 128 ⋆ R) m'' ∧ tr'' = tr1 ++ iterLeak 16 (64 - n) fun i =>
            body2 i ++ [.branch (decide (i + 1 < 80))]) ?_ ?_
      · intro J2 n (idx, a, b, c, d, e, f, g, h, ()) m'' tr'' ih ⟨hn1, hn64, hidx, hm'', htr''⟩
        t_ct_unfold_raw; let i := 80 - n
        have hm16 k : 8 * ((i + k) % 16) + 8 ≤ 128 := by
          have := Nat.mod_lt (i + k) (by decide : 0 < 16); omega
        let hldW k := load_reg_u64 (a := wk) (len := 128) (off := 8 * ((i + k) % 16))
          (R := region st 64 ⋆ region blk 128 ⋆ region kptr 640 ⋆ R) (hm16 k) (by decide)
          (sep_ac hm'')
        have hr0 : (BitVec.ofNat 64 i &&& (15 : BitVec 64)) <<< (BitVec.toNat (3 : BitVec 64) % 64)
            = BitVec.ofNat 64 (8 * (i % 16)) := by simpa using bv64_ring_mod16 i 0
        rw [hidx, hr0]; have ⟨w0, hw0⟩ : ∃ v, loadVal m'' i64 (wk + BitVec.ofNat 64 (8 * (i % 16)))
          = some v := by simpa only [Nat.add_zero] using hldW 0
        rw [show (80 - n : Nat) = i from rfl, bv64_ring_mod16 i 1, show (1 : BitVec 64).toNat = 1
          from rfl]; have ⟨w1, hw1⟩ := hldW 1
        rw [bv64_ring_mod16 i 9, show (9 : BitVec 64).toNat = 9 from rfl]; have ⟨w9, hw9⟩ := hldW 9
        rw [bv64_ring_mod16 i 14, show (14 : BitVec 64).toNat = 14 from rfl]
        have ⟨w14, hw14⟩ := hldW 14
        let wnew := w0 + (w1.rotateRight 1 ^^^ w1.rotateRight 8 ^^^ (w1 >>> 7)) + w9 +
          (w14.rotateRight 19 ^^^ w14.rotateRight 61 ^^^ (w14 >>> 6))
        have hst := store_reg_u64 wnew (a := wk) (len := 128) (off := 8 * (i % 16)) (R := region
          st 64 ⋆ region blk 128 ⋆ region kptr 640 ⋆ R) (hm16 0) (by decide) (sep_ac hm'')
        rw [bv64_shl3_eq]; have ⟨kt, hkt⟩ := load_reg_u64 (a := kptr) (len := 640) (off := 8 * i)
          (R := region st 64 ⋆ region blk 128 ⋆ region wk 128 ⋆ R) (by omega) (by decide)
          (sep_ac hst.2)
        refine ⟨w0, hw0, w1, hw1, w9, hw9, w14, hw14, hst.1, kt, hkt,
          wpGen_ct_round1K _ _ _ _ _ _ _ _ kt wnew _ fun _ _ _ _ _ _ _ _ => ?_⟩
        exact wpGen_ct_doWhile8_step (start := 16) (count := 64) (body := body2) (Inv := region st
          64 ⋆ region blk 128 ⋆ region kptr 640 ⋆ region wk 128 ⋆ R) hn1 hn64 (by decide) rfl
          (sep_ac hst.2) (by rw [htr'']; simp only [body2, List.append_assoc]; rfl) ih hJd2
      · intro J2 hJ2; t_ct_unfold_raw; exact hJ2 64 (16#64, _, _, _, _, _, _, _, _, ()) m' tr1
          ⟨by decide, Nat.le_refl _, rfl, hm', by simp [iterLeak]⟩
  · intro Jd1 hJd1
    refine wpGen_ct_loop_group (fun n (idx, _, _, _, _, _, _, _, _, ()) m' tr' => 1 ≤ n ∧ n ≤ 16
        ∧ idx = BitVec.ofNat 64 (16 - n) ∧ (region st 64 ⋆ region blk 128 ⋆ region kptr 640 ⋆
          region wk 128 ⋆ R) m' ∧ tr' = tr0 ++ iterLeak 0 (16 - n) fun i => body1 i ++ [.branch
          (decide (i + 1 < 16))]) ?_ ?_
    · intro J1 n (idx, a, b, c, d, e, f, g, h, ()) m' tr' ih ⟨hn1, hn16, hidx, hm', htr'⟩
      t_ct_unfold_raw; let i := 16 - n; rw [hidx, bv64_shl3_eq]
      have ⟨rv, hrv⟩ := load_reg_u64 (a := blk) (len := 128) (off := 8 * i) (R := region st 64 ⋆
        region kptr 640 ⋆ region wk 128 ⋆ R) (by omega) (by decide) (sep_ac hm')
      have hst := store_reg_u64 (bswapBits rv) (a := wk) (len := 128) (off := 8 * i) (R := region
        st 64 ⋆ region blk 128 ⋆ region kptr 640 ⋆ R) (by omega) (by decide) (sep_ac hm')
      have ⟨kt, hkt⟩ := load_reg_u64 (a := kptr) (len := 640) (off := 8 * i) (R := region st 64 ⋆
        region blk 128 ⋆ region wk 128 ⋆ R) (by omega) (by decide) (sep_ac hst.2)
      refine ⟨rv, hrv, hst.1, kt, hkt,
        wpGen_ct_round1K _ _ _ _ _ _ _ _ kt _ _ fun _ _ _ _ _ _ _ _ => ?_⟩
      exact wpGen_ct_doWhile8_step (start := 0) (count := 16) (body := body1) (Inv := region st 64
        ⋆ region blk 128 ⋆ region kptr 640 ⋆ region wk 128 ⋆ R) hn1 hn16 (by decide) rfl
        (sep_ac hst.2) (by rw [htr']; simp only [body1, List.append_assoc]; rfl) ih hJd1
    · intro J1 hJ1; t_ct_unfold_raw; exact hJ1 16 (0#64, _, _, _, _, _, _, _, _, ()) m _
        ⟨by decide, Nat.le_refl _, by simp, hm, by simp [tr0, loads8, iterLeak, List.append_assoc,
          BitVec.ofNat_eq_ofNat]⟩

public theorem sha512CompressBlocks_ct : ∀ xs m tr Q X, sha512CompressBlocksCtSpec xs m tr Q X →
    Func.wpGen ObsSem.ct sha384CtEnv sha512CompressBlocksFn.body xs m tr Q X := by
  rintro ⟨st, data, nBlocks, kptr, wk, ⟨⟩⟩ m tr Q X ⟨dataLen, R, hfit, hdle, hm, hQ⟩
  dsimp only [Func.wpGen, sha512CompressBlocksFn, sha512CompressBlocksLeak]
  let body := fun i : Nat =>
    [.call "sha512_compress_w"] ++ sha512CompressWLeak st (data + BitVec.ofNat 64 (128 * i)) kptr wk
  refine wpGen_ct_join_group (fun _ m' tr' => (region st 64 ⋆ region data dataLen ⋆
      region kptr 640 ⋆ region wk 128 ⋆ R) m' ∧ tr' = tr ++ forLeak nBlocks.toNat body)
    (fun _ _ m' tr' ⟨hm', htr'⟩ => by t_ct_unfold_raw; exact htr' ▸ hQ m' hm') fun Jd hJd => ?_
  refine wpGen_ct_loop_group (fun n (idx, ptr, _) m' tr' => n ≤ nBlocks.toNat ∧ idx =
      BitVec.ofNat 64 (nBlocks.toNat - n) ∧ ptr = data + BitVec.ofNat 64 (128 * (nBlocks.toNat -
      n)) ∧ (region st 64 ⋆ region data dataLen ⋆ region kptr 640 ⋆ region wk 128 ⋆ R) m' ∧ tr' =
      tr ++ iterLeak 0 (nBlocks.toNat - n) fun j => [.branch true] ++ body j) ?_ ?_
  · intro J n (idx, ptr, _) m' tr' ih ⟨hn, hidx, hptr, hm', htr'⟩; t_ct_unfold_raw
    dsimp only [CmpOp.evalBits]; let i := nBlocks.toNat - n
    have hult := bv64_ult_iff (i := i) (c := nBlocks) (by omega); rw [← hidx] at hult
    refine ⟨fun hc => ?_, fun hc => ?_⟩
    · have hi := hult.1 hc; rw [hc]
      have hsp := hm'; rw [region_slice data (off := 128 * i) (slice := 128) (len := dataLen)
        (by omega) hdle] at hsp
      refine ctCompressW_call st ptr kptr wk (region data (128 * i) ⋆ region (data + BitVec.ofNat 64
          (128 * i + 128)) (dataLen - 128 * i - 128) ⋆ R)
        (by rw [hptr, show nBlocks.toNat - n = i from rfl]; exact sep_ac hsp)
        fun m1 hm1 => by
          rw [hptr, show nBlocks.toNat - n = i from rfl] at hm1
          have hum : (region st 64 ⋆ (region data (128 * i) ⋆ region (data + BitVec.ofNat 64
            (128 * i)) 128 ⋆ region (data + BitVec.ofNat 64 (128 * i + 128)) (dataLen - 128 * i -
            128)) ⋆ region kptr 640 ⋆ region wk 128 ⋆ R) m1 := sep_ac hm1
          rw [← region_slice data (off := 128 * i) (slice := 128) (len := dataLen) (by omega) hdle]
            at hum; t_ct_unfold_raw
          have hsub : nBlocks.toNat - (nBlocks.toNat - (i + 1)) = i + 1 := by omega
          refine ih (nBlocks.toNat - (i + 1)) _ _ _ (by omega) ⟨by omega,
            by rw [hsub, hidx, bv64_ofNat_add_one], by rw [hsub, hptr, BitVec.add_assoc, show (128
              : BitVec 64) = BitVec.ofNat 64 128 from rfl, ← BitVec.ofNat_add, show 128 * i + 128
              = 128 * (i + 1) by omega], hum, ?_⟩
          rw [hsub, htr', hptr]; simpa only [body, List.append_assoc] using forLeak_step tr i body
    · have := hult.2 hc; have heq : i = nBlocks.toNat := by omega
      rw [hc]; refine hJd () _ _ ⟨hm', ?_⟩; simp [htr', i, heq, forLeak, List.append_assoc]
  · intro J hJ; t_ct_unfold_raw; exact hJ nBlocks.toNat (0#64, data, ()) m tr
      ⟨Nat.le_refl _, by simp, by simp [Nat.sub_self], hm, by simp [iterLeak]⟩

private theorem sha512FinalizeTail_ct_emit {st tail kptr wk vhi vlo p112 p120 : Val i64}
    {tailLen : Nat} {R : Mem 64 → Prop} {m : Mem 64} {trPfx : LeakTrace} {Q : PostG LeakTrace []}
    {X : XPostG LeakTrace} (hp112 : p112 = (wk + 128 : BitVec 64) + 112)
    (hp120 : p120 = (wk + 128 : BitVec 64) + 120)
    (hm : (region (wk + 128) 128 ⋆ (region st 64 ⋆ region tail tailLen ⋆ region kptr 640 ⋆
      region wk 128 ⋆ R)) m) (htr : ∀ m', (region st 64 ⋆ region tail tailLen ⋆ region kptr 640 ⋆
      region wk finalizeWorkBytes ⋆ R) m' → Q () m' (trPfx ++ [.store i64 ((wk + 128) + 112),
      .store i64 ((wk + 128) + 120), .call "sha512_compress_w"] ++ sha512CompressWLeak st (wk +
      128) kptr wk)) :
    wpGen ObsSem.ct sha384CtEnv Q X (.store (t := i64) (.var vhi) (.var p112) (.store (t := i64)
      (.var vlo) (.var p120) (.call (as := [i64, i64, i64, i64]) (bs := []) "sha512_compress_w"
      (.var st, .var (wk + 128), .var kptr, .var wk, ()) fun _ => .ret ()))) m trPfx := by
  subst hp112 hp120; t_ct_unfold_raw
  have h112 := store_reg_u64 vhi (a := wk + 128) (len := 128) (off := 112) (R := region tail
    tailLen ⋆ region st 64 ⋆ region wk 128 ⋆ region kptr 640 ⋆ R)
      (by decide) (by decide) (sep_ac hm)
  have h120 := store_reg_u64 vlo (a := wk + 128) (len := 128) (off := 120) (R := region tail
    tailLen ⋆ region st 64 ⋆ region wk 128 ⋆ region kptr 640 ⋆ R) (by decide) (by decide) h112.2
  refine ⟨h112.1, h120.1, ctCompressW_call st (wk + 128) kptr wk (region tail tailLen ⋆ R)
    (sep_ac h120.2) fun m' hm' => by
      t_ct_unfold_raw; have hmg := sep_region_merge (a := wk) (n1 := 128) (n2 := 128) (by decide)
        (sep_ac hm' : (region wk 128 ⋆ region (wk + 128) 128 ⋆
          (region st 64 ⋆ region tail tailLen ⋆ region kptr 640 ⋆ R)) m')
      simpa [List.append_assoc] using htr m' (sep_ac hmg)⟩

public theorem sha512FinalizeTail_ct : ∀ xs m tr Q X, sha512FinalizeTailCtSpec xs m tr Q X →
    Func.wpGen ObsSem.ct sha384CtEnv sha512FinalizeTailFn.body xs m tr Q X := by
  rintro ⟨st, tail, len, tot, kptr, wk, ⟨⟩⟩ m tr Q X ⟨tailLen, R, hfit, hlen128, htlen, hm, hQ⟩
  dsimp only [Func.wpGen, sha512FinalizeTailFn, sha512FinalizeTailLeak]; t_ct_unfold_raw
  have hm0 := hm; rw [show finalizeWorkBytes = 128 + 128 from rfl, region_split (by decide),
    show BitVec.ofNat 64 128 = (128 : BitVec 64) from rfl] at hm0
  refine wpGen_ct_zeroU64 (wk + 128) 16#64 (len := 128) (R := region st 64 ⋆ region tail tailLen ⋆
      region kptr 640 ⋆ region wk 128 ⋆ R) (by decide) (by decide) (sep_ac hm0)
    fun m1 hm1 => wpGen_ct_copyBytes (wk + 128) tail len (dlen := 128) (slen := tailLen)
      (R := region st 64 ⋆ region kptr 640 ⋆ region wk 128 ⋆ R) (by omega) hfit (by decide) htlen
      (sep_ac hm1) fun m2 hm2 => by
    t_ct_unfold_raw
    have hst80 := store_reg_u8 (128 : BitVec 8) (a := wk + 128) (len := 128) (i := len.toNat)
      (R := region tail tailLen ⋆ region st 64 ⋆ region wk 128 ⋆ region kptr 640 ⋆ R) hlen128
      (by decide) (sep_ac hm2)
    rw [BitVec.ofNat_toNat] at hst80
    have hult := bv64_ult_const (x := len) (c := 112) (by decide); dsimp only [CmpOp.evalBits]
    refine ⟨hst80.1, fun hlt => ?_, fun hge => ?_⟩
    · have hlt112 := hult.1 hlt; have hlt' : len.ult 112#64 = true := hlt
      exact sha512FinalizeTail_ct_emit (tail := tail) (tailLen := tailLen) (R := R) rfl rfl
        (sep_ac hst80.2) fun m' hm' => by
          simpa [sha512FinalizeTailLeak, hlt', hlt112, List.append_assoc] using hQ m' hm'
    · have hge112 : ¬ len.toNat < 112 := by have := hult.2 hge; omega
      have hge' : len.ult 112#64 = false := hge
      refine ctCompressW_call st (wk + 128) kptr wk (region tail tailLen ⋆ R) (sep_ac hst80.2)
        fun m3 hm3 => wpGen_ct_zeroU64 (wk + 128) 14#64 (len := 128) (R := region st 64 ⋆
        region tail tailLen ⋆ region kptr 640 ⋆ region wk 128 ⋆ R) (by decide) (by decide)
        (sep_ac hm3) fun m4 hm4 => sha512FinalizeTail_ct_emit (tail := tail)
          (tailLen := tailLen) (R := R) rfl rfl (sep_ac hm4) fun m' hm' => by
            simpa [sha512FinalizeTailLeak, hge112, hge', List.append_assoc] using hQ m' hm'

public theorem sha384InitIv_ct (Γ : WpEnvG LeakTrace) :
    ∀ xs m tr Q X, sha384InitIvCtSpec xs m tr Q X →
      Func.wpGen ObsSem.ct Γ sha384InitIvFn.body xs m tr Q X := by
  rintro ⟨st, ⟨⟩⟩ m tr Q X ⟨R, hm, hQ⟩
  dsimp only [Func.wpGen, sha384InitIvFn, sha384InitIvLeak, stores8]; t_ct_unfold_raw
  have s := store8_region_bits (b := 8) (by decide) (by decide) st initState384.h0 initState384.h1
    initState384.h2 initState384.h3 initState384.h4 initState384.h5 initState384.h6 initState384.h7
    hm
  exact ⟨s.1, s.2.1, s.2.2.1, s.2.2.2.1, s.2.2.2.2.1, s.2.2.2.2.2.1, s.2.2.2.2.2.2.1,
    s.2.2.2.2.2.2.2.1, by simpa [sha384InitIvLeak, stores8, List.append_assoc,
      BitVec.ofNat_eq_ofNat] using hQ _ s.2.2.2.2.2.2.2.2⟩

public theorem sha384StoreBe_ct (Γ : WpEnvG LeakTrace) :
    ∀ xs m tr Q X, sha384StoreBeCtSpec xs m tr Q X →
      Func.wpGen ObsSem.ct Γ sha384StoreBeFn.body xs m tr Q X := by
  rintro ⟨out, st, ⟨⟩⟩ m tr Q X ⟨R, hm, hQ⟩
  refine wpGen_ct_for1 (lim := .imm 6#64) (nLim := 6#64) rfl (k := .ret (rs := []) ())
    (step := fun idx J => .let_ (op2 (.shl i64) (.var idx) (.imm 3)) fun (o, _) =>
      .let_ (op2 (.add i64) (.var st) (.var o)) fun (sp, _) => .load i64 (.var sp) fun v =>
      .let_ (op1 (.bswap i64) (.var v)) fun (b, _) => .let_ (op2 (.add i64) (.var out) (.var o))
        fun (op, _) => .store (.var b) (.var op) (.let_ (op2 (.add i64) (.var idx) (.imm 1))
          fun (nx, _) => .jump J (.var nx, ())))
    (fun _ m' => (region out 48 ⋆ region st 64 ⋆ R) m') (fun i =>
      [.load i64 (st + BitVec.ofNat 64 (8 * i)), .store i64 (out + BitVec.ofNat 64 (8 * i))])
    hm ?_ (fun m' hm' => by simpa [wpGen, sha384StoreBeLeak] using hQ m' hm')
  rintro J i m' _ hi hm' rfl hJ; t_ct_unfold_raw; rw [bv64_shl3_eq]
  rw [show (6#64 : BitVec 64).toNat = 6 by decide] at hi
  have ⟨v, hv⟩ := load_reg_u64 (a := st) (len := 64) (off := 8 * i) (R := region out 48 ⋆ R)
    (by omega) (by decide) (sep_ac hm')
  have hst := store_reg_u64 (bswapBits v) (a := out) (len := 48) (off := 8 * i)
    (R := region st 64 ⋆ R) (by omega) (by decide) (sep_ac hm')
  exact ⟨v, hv, hst.1, bv64_ofNat_add_one i ▸ hJ _ _ (sep_ac hst.2) (by simp [List.append_assoc])⟩

public theorem ctEq48_ct (Γ : WpEnvG LeakTrace) :
    ∀ xs m tr Q X, ctEq48CtSpec xs m tr Q X →
      Func.wpGen ObsSem.ct Γ ctEq48Fn.body xs m tr Q X := by
  rintro ⟨pa, pb, ⟨⟩⟩ m tr Q X ⟨R, hm, hQ⟩
  dsimp only [Func.wpGen, ctEq48Fn]; t_ct_unfold_raw
  have ldA (k : Nat) (hk : k < 6) := load_reg_u64 (a := pa) (len := 48) (off := 8 * k)
    (R := region pb 48 ⋆ R) (by omega) (by decide) (sep_ac hm)
  have ldB (k : Nat) (hk : k < 6) := load_reg_u64 (a := pb) (len := 48) (off := 8 * k)
    (R := region pa 48 ⋆ R) (by omega) (by decide) (sep_ac hm)
  have la0 := ldA 0 (by decide)
  rw [Nat.mul_zero, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at la0
  have lb0 := ldB 0 (by decide)
  rw [Nat.mul_zero, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at lb0
  obtain ⟨a0, ha0⟩ := la0; obtain ⟨a1, ha1⟩ := ldA 1 (by decide)
  obtain ⟨a2, ha2⟩ := ldA 2 (by decide); obtain ⟨a3, ha3⟩ := ldA 3 (by decide)
  obtain ⟨a4, ha4⟩ := ldA 4 (by decide); obtain ⟨a5, ha5⟩ := ldA 5 (by decide)
  obtain ⟨b0, hb0⟩ := lb0; obtain ⟨b1, hb1⟩ := ldB 1 (by decide)
  obtain ⟨b2, hb2⟩ := ldB 2 (by decide); obtain ⟨b3, hb3⟩ := ldB 3 (by decide)
  obtain ⟨b4, hb4⟩ := ldB 4 (by decide); obtain ⟨b5, hb5⟩ := ldB 5 (by decide)
  refine ⟨a0, ha0, a1, ha1, a2, ha2, a3, ha3, a4, ha4, a5, ha5,
    b0, hb0, b1, hb1, b2, hb2, b3, hb3, b4, hb4, b5, hb5, ?_⟩
  simpa [ctEq48Leak, loads6, List.append_assoc] using hQ _ m hm

public theorem sha384Memzero_ct (Γ : WpEnvG LeakTrace) :
    ∀ xs m tr Q X, sha384MemzeroCtSpec xs m tr Q X →
      Func.wpGen ObsSem.ct Γ sha384MemzeroFn.body xs m tr Q X := by
  rintro ⟨buf, len, ⟨⟩⟩ m tr Q X ⟨R, hm, hQ⟩
  dsimp only [Func.wpGen, sha384MemzeroFn, sha384MemzeroLeak]; t_ct_unfold_raw
  dsimp only [CmpOp.evalBits]
  by_cases h0 : len = 0#64
  · subst h0; rw [show decide ((0#64 : BitVec 64) = 0) = true from rfl]
    refine ⟨fun _ => by
        dsimp only [sha384MemzeroLeak] at hQ; simp only [ite_true] at hQ; exact hQ m hm,
      fun h => Bool.noConfusion h⟩
  · have hbd : decide (len = (0 : BitVec 64)) = false := decide_eq_false h0
    rw [hbd]; refine ⟨fun h => Bool.noConfusion h, fun _ => ?_⟩
    refine wpGen_ct_doWhile_u64 (ts := []) (fun m' => (region buf len.toNat ⋆ R) m') len
      (fun _ => ()) (fun i => [.store i8 (buf + BitVec.ofNat 64 i)]) h0 hm
      (fun _ mE hmE => by
        t_ct_unfold_raw; dsimp only [sha384MemzeroLeak] at hQ; rw [ite_eq_right h0] at hQ
        simpa only [List.append_assoc] using hQ mE hmE) (fun _ L hL => by
        t_ct_unfold_raw; exact hL) ?_
    rintro B L i mL trL hi hmL hstep; t_ct_unfold_raw
    have hst := store_reg_u8 0#8 (a := buf) (len := len.toNat) (i := i) hi
      (Nat.le_of_lt len.isLt) hmL
    exact ⟨hst.1, hstep _ _ hst.2 rfl⟩

public theorem sha384CopyBytes_ct (Γ : WpEnvG LeakTrace) :
    ∀ xs m tr Q X, sha384CopyBytesCtSpec xs m tr Q X →
      Func.wpGen ObsSem.ct Γ sha384CopyBytesFn.body xs m tr Q X := by
  rintro ⟨dst, src, len, ⟨⟩⟩ m tr Q X ⟨dlen, slen, R, hd, hs, hdle, hsle, hm, hQ⟩
  dsimp only [Func.wpGen, sha384CopyBytesFn, sha384CopyBytesLeak]; t_ct_unfold_raw
  dsimp only [CmpOp.evalBits]
  by_cases h0 : len = 0#64
  · subst h0; rw [show decide ((0#64 : BitVec 64) = 0) = true from rfl]
    refine ⟨fun _ => by
        dsimp only [sha384CopyBytesLeak] at hQ; simp only [ite_true] at hQ; exact hQ m hm,
      fun h => Bool.noConfusion h⟩
  · have hbd : decide (len = (0 : BitVec 64)) = false := decide_eq_false h0
    rw [hbd]; refine ⟨fun h => Bool.noConfusion h, fun _ => ?_⟩
    refine wpGen_ct_doWhile_u64 (ts := []) (fun m' => (region dst dlen ⋆ region src slen ⋆ R) m')
      len (fun _ => ()) (fun i => [.load i8 (src + BitVec.ofNat 64 i), .store i8 (dst +
      BitVec.ofNat 64 i)]) h0 hm (fun _ mE hmE => by
        t_ct_unfold_raw; dsimp only [sha384CopyBytesLeak] at hQ; rw [ite_eq_right h0] at hQ
        simpa only [List.append_assoc] using hQ mE hmE) (fun _ L hL => by
        t_ct_unfold_raw; exact hL) ?_
    rintro B L i mL trL hi hmL hstep; t_ct_unfold_raw
    have ⟨v, hv⟩ := load_reg_u8 (a := src) (len := slen) (i := i) (R := region dst dlen ⋆ R)
      (by omega) hsle (sep_ac hmL)
    have hst := store_reg_u8 v (a := dst) (len := dlen) (i := i) (R := region src slen ⋆ R)
      (by omega) hdle (by rw [← sep_assoc]; exact hmL)
    exact ⟨v, hv, hst.1, hstep _ _ (by rw [sep_assoc]; exact hst.2) (by simp [List.append_assoc])⟩

public theorem sha384XorPad128_ct (Γ : WpEnvG LeakTrace) :
    ∀ xs m tr Q X, sha384XorPad128CtSpec xs m tr Q X →
      Func.wpGen ObsSem.ct Γ sha384XorPad128Fn.body xs m tr Q X := by
  rintro ⟨dst, src, pw, ⟨⟩⟩ m tr Q X ⟨R, hm, hQ⟩
  refine wpGen_ct_for1 (lim := .imm 16#64) (nLim := 16#64) rfl (k := .ret (rs := []) ())
    (step := fun idx J => .let_ (op2 (.shl i64) (.var idx) (.imm 3)) fun (o, _) =>
      .let_ (op2 (.add i64) (.var src) (.var o)) fun (sp, _) => .load i64 (.var sp) fun v =>
      .let_ (op2 (.xor i64) (.var v) (.var pw)) fun (xv, _) => .let_ (op2 (.add i64) (.var dst)
        (.var o)) fun (dp, _) => .store (.var xv) (.var dp) (.let_ (op2 (.add i64) (.var idx)
        (.imm 1)) fun (nx, _) => .jump J (.var nx, ())))
    (fun _ m' => (region dst 128 ⋆ region src 128 ⋆ R) m') (fun i =>
      [.load i64 (src + BitVec.ofNat 64 (8 * i)), .store i64 (dst + BitVec.ofNat 64 (8 * i))])
    hm ?_ (fun m' hm' => by simpa [wpGen, sha384XorPad128Leak] using hQ m' hm')
  rintro J i m' _ hi hm' rfl hJ; t_ct_unfold_raw; rw [bv64_shl3_eq]
  rw [show (16#64 : BitVec 64).toNat = 16 by decide] at hi
  have ⟨v, hv⟩ := load_reg_u64 (a := src) (len := 128) (off := 8 * i) (R := region dst 128 ⋆ R)
    (by omega) (by decide) (sep_ac hm')
  have hst := store_reg_u64 (v ^^^ pw) (a := dst) (len := 128) (off := 8 * i)
    (R := region src 128 ⋆ R) (by omega) (by decide) (sep_ac hm')
  exact ⟨v, hv, hst.1, bv64_ofNat_add_one i ▸ hJ _ _ (sep_ac hst.2) (by simp [List.append_assoc])⟩

/-! ## 4. Streaming Context, One-Shot SHA-384, HMAC-SHA384, & HKDF-SHA384 `ObsSem.ct` Proofs -/

private theorem ctCompressBlocks_call {rs : List Ty} {Q : PostG LeakTrace rs}
    {X : XPostG LeakTrace} (st data nBlocks kptr wk : BitVec 64) {dataLen : Nat}
    (hfit : 128 * nBlocks.toNat ≤ dataLen) (hdle : dataLen ≤ 2 ^ 64) (R : Mem 64 → Prop)
    {k : Expr Val (ContG LeakTrace) rs} {m : Mem 64} {tr : LeakTrace} (hm : (region st 64 ⋆ region
      data dataLen ⋆ region kptr 640 ⋆ region wk 128 ⋆ R) m) (hk : ∀ m', (region st 64 ⋆ region
      data dataLen ⋆ region kptr 640 ⋆ region wk 128 ⋆ R) m' → wpGen ObsSem.ct sha384CtEnv Q X k m'
      (tr ++ [.call "sha512_compress_blocks"] ++
        sha512CompressBlocksLeak st data nBlocks kptr wk)) :
    wpGen ObsSem.ct sha384CtEnv Q X (.call (as := [i64, i64, i64, i64, i64]) (bs := [])
      "sha512_compress_blocks" (.var st, .var data, .var nBlocks, .var kptr, .var wk, ())
      fun _ => k) m tr := by
  refine wpGen_ct_call_has (fun _ m' tr' => (region st 64 ⋆ region data dataLen ⋆ region kptr 640
      ⋆ region wk 128 ⋆ R) m' ∧ tr' = (tr ++ [.call "sha512_compress_blocks"]) ++
      sha512CompressBlocksLeak st data nBlocks kptr wk) ?_ ?_
  · rw [show sha384CtEnv.call "sha512_compress_blocks" [i64, i64, i64, i64, i64] [] =
        sha512CompressBlocksCtSpec from rfl]
    exact ⟨dataLen, R, hfit, hdle, hm, fun m' hm' => ⟨hm', rfl⟩⟩
  · rintro ⟨⟩ m' _ ⟨hm', rfl⟩; simpa only [List.append_assoc] using hk m' hm'

public theorem sha384CtxUpdate_ct : ∀ xs m tr Q X, sha384CtxUpdateCtSpec xs m tr Q X →
    Func.wpGen ObsSem.ct sha384CtEnv sha384CtxUpdateFn.body xs m tr Q X := by
  rintro ⟨ctx, total, data, len, kptr, ⟨⟩⟩ m tr Q X ⟨slen, R, hle, hsle, hm, hQ⟩
  dsimp only [Func.wpGen, sha384CtxUpdateFn]; t_ct_unfold_raw
  refine wpGen_ct_join_group (ts := [i64, i64, i64])
    (fun (totA, datA, lenA, ()) mA trA => ∃ slenA RA,
      lenA.toNat ≤ slenA ∧ slenA ≤ 2 ^ 64 ∧ (region ctx 320 ⋆ region datA slenA ⋆ region kptr 640
      ⋆ RA) mA ∧ (∀ m', (region ctx 320 ⋆ region datA slenA ⋆ region kptr 640 ⋆ RA) m' →
        Q (total + len, ()) m' (tr ++ sha384CtxUpdateLeak ctx total data len kptr)) ∧
      trA = tr ++ (if (total &&& 127#64) = 0#64 then [.branch true] else [.branch false,
        .branch true, .call "sha384_copy_bytes"] ++ sha384CopyBytesLeak (ctx + 64 + (total &&&
        127#64)) data (128#64 - (total &&& 127#64)) ++ [.call "sha512_compress_w"] ++
        sha512CompressWLeak ctx (ctx + 64) kptr (ctx + 192)) ∧ (if (total &&& 127#64) = 0#64 then
        datA = data ∧ lenA = len else (128#64 - (total &&& 127#64)).ule len = true ∧ datA = data +
        (128#64 - (total &&& 127#64)) ∧ lenA = len - (128#64 - (total &&& 127#64))) ∧ totA + lenA =
        total + len) ?_ ?_
  · rintro _ ⟨totA, datA, lenA, ⟨⟩⟩ mA trA ⟨slenA, RA, hleA, hsleA, hmA, hQA, htrA, hif, htotEq⟩
    t_ct_unfold_raw; obtain ⟨hq, hrem, hal⟩ := bv64_stream_split lenA
    have hmA' := hmA; rw [show (320 : Nat) = 64 + (128 + 128) from rfl, region_split (by decide),
      region_split (by decide), show ctx + BitVec.ofNat 64 64 + BitVec.ofNat 64 128 = ctx + 192 from
      by rw [BitVec.add_assoc, ← BitVec.ofNat_add]; rfl] at hmA'
    have hnb : 128 * (lenA >>> 7 : BitVec 64).toNat ≤ slenA := by rw [hq]; omega
    refine ctCompressBlocks_call ctx datA (lenA >>> 7) kptr (ctx + 192) hnb hsleA
      (region (ctx + 64) 128 ⋆ RA) (sep_ac hmA') fun m1 hm1 => ?_
    have hspD := sep_region_split (a := datA) (n1 := 128 * (lenA.toNat / 128))
      (n2 := slenA - 128 * (lenA.toNat / 128))
      (R := region ctx 64 ⋆ region (ctx + 64) 128 ⋆ region kptr 640 ⋆
        region (ctx + 192) 128 ⋆ RA) (by omega)
      (by rw [show 128 * (lenA.toNat / 128) + (slenA - 128 * (lenA.toNat / 128)) = slenA by omega]
          exact sep_ac hm1)
    have hremLe : (lenA &&& 127#64).toNat ≤ slenA - 128 * (lenA.toNat / 128) := by
      rw [show (127#64 : BitVec 64) = 127 from rfl, hrem]
      have := Nat.div_add_mod lenA.toNat 128; omega
    have hsh7 : lenA >>> (7 : Nat) <<< (7 : Nat) = BitVec.ofNat 64 (128 * (lenA.toNat / 128)) := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_shiftLeft, hq, BitVec.toNat_ofNat, Nat.shiftLeft_eq,
        show (2 ^ 7 : Nat) = 128 from rfl, Nat.mul_comm,
        Nat.mod_eq_of_lt (by have := Nat.div_mul_le_self lenA.toNat 128; have := lenA.isLt; omega)]
    have htailEq : datA + (lenA >>> (7 : Nat) <<< (7 : Nat)) =
        datA + BitVec.ofNat 64 (128 * (lenA.toNat / 128)) := by rw [hsh7]
    t_ct_unfold_raw
    rw [show (BitVec.toNat (7 : BitVec 64) % 64) = 7 from rfl,
      show (127 : BitVec 64) = 127#64 from rfl]
    refine ctCopyBytes384_call (ctx + 64) (datA + (lenA >>> (7 : Nat) <<< (7 : Nat)))
      (lenA &&& 127#64) (dlen := 128) (slen := slenA - 128 * (lenA.toNat / 128))
      (by rw [show (127#64 : BitVec 64) = 127 from rfl, hrem]
          exact Nat.le_of_lt (Nat.mod_lt _ (by decide))) hremLe (by decide) (by omega)
      (region ctx 64 ⋆ region datA (128 * (lenA.toNat / 128)) ⋆ region kptr 640 ⋆
        region (ctx + 192) 128 ⋆ RA)
      (by rw [htailEq]; simp only [sep_assoc] at hspD ⊢
          exact s2 _ (s0 _ (s1 _ (s2 _ (s0 _ hspD)))))
      fun m2 hm2 => ?_
    t_ct_unfold_raw; rw [htotEq]
    have hm2_d := sep_region_merge (a := datA) (n1 := 128 * (lenA.toNat / 128))
      (n2 := slenA - 128 * (lenA.toNat / 128))
      (R := region ctx 64 ⋆ region (ctx + 64) 128 ⋆ region kptr 640 ⋆
        region (ctx + 192) 128 ⋆ RA) (by omega) (by rw [← htailEq]; exact sep_ac hm2)
    rw [show 128 * (lenA.toNat / 128) + (slenA - 128 * (lenA.toNat / 128)) = slenA
      by omega] at hm2_d
    have hm2_c := sep_region_merge (a := ctx + 64) (n1 := 128) (n2 := 128)
      (R := region ctx 64 ⋆ region datA slenA ⋆ region kptr 640 ⋆ RA) (by decide)
      (by rw [show ctx + 64 + BitVec.ofNat 64 128 = ctx + 192 from by
            rw [BitVec.add_assoc]; rfl]; exact sep_ac hm2_d)
    have hm2_c2 := sep_region_merge (a := ctx) (n1 := 64) (n2 := 256)
      (R := region datA slenA ⋆ region kptr 640 ⋆ RA) (by decide)
      (by rw [show (128 + 128 : Nat) = 256 from rfl] at hm2_c; exact sep_ac hm2_c)
    have htr : trA ++ [LeakEvent.call "sha512_compress_blocks"] ++ sha512CompressBlocksLeak ctx
        datA (lenA >>> (7 : Nat)) kptr (ctx + 192) ++ [LeakEvent.call "sha384_copy_bytes"] ++
        sha384CopyBytesLeak (ctx + 64) (datA + (lenA >>> (7 : Nat) <<< (7 : Nat))) (lenA &&&
        127#64) = tr ++ sha384CtxUpdateLeak ctx total data len kptr := by
      rw [htrA]
      by_cases h0 : (total &&& 127#64) = 0#64
      · rw [ite_eq_left h0] at hif; rcases hif with ⟨rfl, rfl⟩
        dsimp only [sha384CtxUpdateLeak, sha384CtxAlignLeak]
        rw [ite_eq_left h0, ite_eq_left h0]
        simp only [List.cons_append, List.nil_append, List.append_assoc]
      · rw [ite_eq_right h0] at hif; rcases hif with ⟨hc, rfl, rfl⟩
        dsimp only [sha384CtxUpdateLeak, sha384CtxAlignLeak]
        rw [ite_eq_right h0, ite_eq_right h0, ite_eq_left hc]
        simp only [List.cons_append, List.nil_append, List.append_assoc]
    have hQ2 := hQA m2 (sep_ac hm2_c2)
    rw [← htr] at hQ2
    simpa only [List.append_assoc] using hQ2
  · intro J hJ; t_ct_unfold_raw; dsimp only [CmpOp.evalBits]
    rw [show (127 : BitVec 64) = 127#64 from rfl, show (0 : BitVec 64) = 0#64 from rfl,
      show (128 : BitVec 64) = 128#64 from rfl]
    by_cases h0 : (total &&& 127#64) = 0#64
    · have hb : decide ((total &&& 127#64) = 0#64) = true := decide_eq_true h0
      refine ⟨fun _ => hJ (total, data, len, ()) m _ ⟨slen, R, hle, hsle, hm, hQ, by
          rw [hb, ite_eq_left h0], by rw [ite_eq_left h0]; exact ⟨rfl, rfl⟩, rfl⟩,
        fun hf => absurd hb (by rw [hf]; decide)⟩
    · have hb : decide ((total &&& 127#64) = 0#64) = false := decide_eq_false h0
      refine ⟨fun ht => absurd hb (by rw [ht]; decide), fun _ => ?_⟩
      let blen := total &&& 127#64; let need := 128#64 - blen
      have hblenLt : blen.toNat < 128 := by
        dsimp [blen]; exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
      have hneedEq : need.toNat = 128 - blen.toNat := by
        rw [show need = 128#64 - blen from rfl,
          BitVec.toNat_sub_of_le (by simp [BitVec.le_def]; omega)]; rfl
      have hm_sp := hm
      rw [show (320 : Nat) = 64 + (128 + 128) from rfl, region_split (by decide),
        region_split (by decide), show ctx + BitVec.ofNat 64 64 + BitVec.ofNat 64 128 = ctx + 192
        from by rw [BitVec.add_assoc, ← BitVec.ofNat_add]; rfl,
        show ctx + 64#64 = ctx + 64 from rfl] at hm_sp
      have hbufSp := region_split (a := ctx + 64) (n1 := blen.toNat) (n2 := 128 - blen.toNat)
        (by omega)
      rw [show blen.toNat + (128 - blen.toNat) = 128 by omega, BitVec.ofNat_toNat,
        BitVec.setWidth_eq] at hbufSp
      rw [hbufSp] at hm_sp
      by_cases hcan : need.ule len = true
      · refine ⟨fun _ => ?_, fun hf => Bool.noConfusion (hcan.symm.trans hf)⟩
        have hneedLe : need.toNat ≤ slen := by
          have := BitVec.ule_iff_le.mp hcan; simp [BitVec.le_def] at this; omega
        refine ctCopyBytes384_call (ctx + 64 + blen) data need (dlen := 128 - blen.toNat)
          (slen := slen) (by omega) hneedLe (by omega) hsle
          (region ctx 64 ⋆ region (ctx + 64) blen.toNat ⋆ region kptr 640 ⋆
            region (ctx + 192) 128 ⋆ R)
          (by simp only [sep_assoc] at hm_sp ⊢
              exact s4 _ (s1 _ (s2 _ (s3 _ (s0 _ (s1 _ hm_sp)))))) fun m1 hm1 => ?_
        have hm1_m := sep_region_merge (a := ctx + 64) (n1 := blen.toNat) (n2 := 128 - blen.toNat)
          (R := region ctx 64 ⋆ region data slen ⋆ region kptr 640 ⋆ region (ctx + 192) 128 ⋆ R)
          (by omega) (by
            rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]; simp only [sep_assoc] at hm1 ⊢
            exact s2 _ (s0 _ (s1 _ (s2 _ hm1))))
        rw [show blen.toNat + (128 - blen.toNat) = 128 by omega] at hm1_m
        refine ctCompressW_call ctx (ctx + 64) kptr (ctx + 192) (region data slen ⋆ R)
          (by simp only [sep_assoc] at hm1_m ⊢; exact s3 _ (s2 _ (s0 _ hm1_m))) fun m2 hm2 => ?_
        t_ct_unfold_raw
        have hm2_c := sep_region_merge (a := ctx + 64) (n1 := 128) (n2 := 128)
          (R := region ctx 64 ⋆ region data slen ⋆ region kptr 640 ⋆ R) (by decide)
          (by rw [show ctx + 64 + BitVec.ofNat 64 128 = ctx + 192 from by
                rw [BitVec.add_assoc]; rfl]; exact sep_ac hm2)
        have hm2_c2 := sep_region_merge (a := ctx) (n1 := 64) (n2 := 256)
          (R := region data slen ⋆ region kptr 640 ⋆ R) (by decide)
          (by rw [show (128 + 128 : Nat) = 256 from rfl] at hm2_c; exact sep_ac hm2_c)
        have hdatSp := sep_region_split (a := data) (n1 := need.toNat) (n2 := slen - need.toNat)
          (R := region ctx 320 ⋆ region kptr 640 ⋆ R) (by omega)
          (by rw [show need.toNat + (slen - need.toNat) = slen by omega]; exact sep_ac hm2_c2)
        rw [BitVec.ofNat_toNat, BitVec.setWidth_eq] at hdatSp
        refine hJ (total + need, data + need, len - need, ()) m2 _ ⟨slen - need.toNat,
          region data need.toNat ⋆ R, (by rw [BitVec.toNat_sub_of_le (BitVec.ule_iff_le.mp hcan)]
                                          omega), by omega, sep_ac hdatSp, fun m' hm' => ?_, ?_, ?_,
          (by rw [BitVec.add_assoc, BitVec.add_comm need, BitVec.sub_add_cancel])⟩
        · have hm'_d := sep_region_merge (a := data) (n1 := need.toNat) (n2 := slen - need.toNat)
            (R := region ctx 320 ⋆ region kptr 640 ⋆ R) (by omega)
            (by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]; exact sep_ac hm')
          rw [show need.toNat + (slen - need.toNat) = slen by omega] at hm'_d
          exact hQ m' (sep_ac hm'_d)
        · dsimp only [blen, need] at hcan ⊢; rw [hb, hcan, ite_eq_right h0]
          simp only [List.cons_append, List.nil_append, List.append_assoc]
        · rw [ite_eq_right h0]; exact ⟨hcan, rfl, rfl⟩
      · have hcanF : need.ule len = false := Bool.eq_false_iff.mpr hcan
        refine ⟨fun ht => absurd hcanF (by rw [ht]; decide), fun _ => ?_⟩
        have hltNeed : len.toNat < need.toNat := by
          have : ¬ need ≤ len := fun h => hcan (BitVec.ule_iff_le.mpr h)
          rw [BitVec.le_def] at this; omega
        refine ctCopyBytes384_call (ctx + 64 + blen) data len (dlen := 128 - blen.toNat)
          (slen := slen) (by omega) hle (by omega) hsle
          (region ctx 64 ⋆ region (ctx + 64) blen.toNat ⋆ region kptr 640 ⋆
            region (ctx + 192) 128 ⋆ R)
          (by simp only [sep_assoc] at hm_sp ⊢
              exact s4 _ (s1 _ (s2 _ (s3 _ (s0 _ (s1 _ hm_sp)))))) fun m1 hm1 => ?_
        t_ct_unfold_raw
        have hm1_m := sep_region_merge (a := ctx + 64) (n1 := blen.toNat) (n2 := 128 - blen.toNat)
          (R := region ctx 64 ⋆ region data slen ⋆ region kptr 640 ⋆ region (ctx + 192) 128 ⋆ R)
          (by omega) (by
            rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]; simp only [sep_assoc] at hm1 ⊢
            exact s2 _ (s0 _ (s1 _ (s2 _ hm1))))
        rw [show blen.toNat + (128 - blen.toNat) = 128 by omega] at hm1_m
        have hm1_c := sep_region_merge (a := ctx + 64) (n1 := 128) (n2 := 128)
          (R := region ctx 64 ⋆ region data slen ⋆ region kptr 640 ⋆ R) (by decide)
          (by rw [show ctx + 64 + BitVec.ofNat 64 128 = ctx + 192 from by
                rw [BitVec.add_assoc]; rfl]
              simp only [sep_assoc] at hm1_m ⊢; exact s1 _ (s2 _ (s3 _ hm1_m)))
        have hm1_c2 := sep_region_merge (a := ctx) (n1 := 64) (n2 := 256)
          (R := region data slen ⋆ region kptr 640 ⋆ R) (by decide)
          (by rw [show (128 + 128 : Nat) = 256 from rfl] at hm1_c
              simp only [sep_assoc] at hm1_c ⊢; exact s0 _ hm1_c)
        dsimp only [sha384CtxUpdateLeak] at hQ; rw [ite_eq_right h0, ite_eq_right hcan] at hQ
        rw [hb, hcanF]
        simpa only [blen, need, List.cons_append, List.nil_append, List.append_assoc] using
          hQ m1 (sep_ac hm1_c2)

public theorem sha384CtxFinal_ct : ∀ xs m tr Q X, sha384CtxFinalCtSpec xs m tr Q X →
    Func.wpGen ObsSem.ct sha384CtEnv sha384CtxFinalFn.body xs m tr Q X := by
  rintro ⟨out, ctx, total, kptr, ⟨⟩⟩ m tr Q X ⟨R, hm, hQ⟩
  dsimp only [Func.wpGen, sha384CtxFinalFn, sha384CtxFinalLeak]; t_ct_unfold_raw
  let blen := total &&& 127#64
  have hblenLt : blen.toNat < 128 := by
    dsimp [blen]; exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
  have hm_sp := hm
  rw [show (320 : Nat) = 64 + (128 + 128) from rfl, region_split (by decide),
    region_split (by decide), show ctx + BitVec.ofNat 64 64 + BitVec.ofNat 64 128 = ctx + 192 from
    by rw [BitVec.add_assoc, ← BitVec.ofNat_add]; rfl] at hm_sp
  have hst80 := store_reg_u8 128#8 (a := ctx + 64) (len := 128) (i := blen.toNat)
    (R := region ctx 64 ⋆ region out 48 ⋆ region kptr 640 ⋆ region (ctx + 192) 128 ⋆ R)
    hblenLt (by decide) (sep_ac hm_sp)
  rw [BitVec.ofNat_toNat] at hst80
  have hult := bv64_ult_const (x := blen) (c := 112) (by decide); dsimp only [CmpOp.evalBits]
  refine ⟨hst80.1, fun hlt => ?_, fun hge => ?_⟩
  · have hlt112 : blen.toNat < 112 := hult.1 hlt
    have hspZ := region_split (a := ctx + 64) (n1 := blen.toNat + 1) (n2 := 111 - blen.toNat)
      (by omega)
    have hsp16 := region_split (a := ctx + 64) (n1 := 112) (n2 := 16) (by decide)
    rw [show (blen.toNat + 1) + (111 - blen.toNat) = 112 by omega, BitVec.ofNat_add,
      ← BitVec.add_assoc, BitVec.ofNat_toNat, BitVec.setWidth_eq,
      show (1#64 : BitVec 64) = 1 from rfl] at hspZ
    rw [show 112 + 16 = 128 by decide] at hsp16
    have hm_z := hst80.2; rw [hsp16, hspZ] at hm_z
    have hzLen : (111#64 - blen).toNat = 111 - blen.toNat := by
      rw [BitVec.toNat_sub_of_le (by simp [BitVec.le_def]; omega)]; rfl
    refine ctMemzero384_call (ctx + 64 + blen + 1) (111#64 - blen) hzLen
      (region (ctx + 64) (blen.toNat + 1) ⋆ region (ctx + 64 + BitVec.ofNat 64 112) 16 ⋆
        region ctx 64 ⋆ region out 48 ⋆ region kptr 640 ⋆ region (ctx + 192) 128 ⋆ R)
      (by simp only [sep_assoc] at hm_z ⊢; exact s0 _ hm_z) fun m1 hm1 => ?_
    have hm1_m : (region (ctx + 64) 128 ⋆ (region ctx 64 ⋆ region out 48 ⋆ region kptr 640 ⋆
        region (ctx + 192) 128 ⋆ R)) m1 := by
      have hm1' : (((region (ctx + 64) (blen.toNat + 1) ⋆ region (ctx + 64 + blen + 1)
          (111 - blen.toNat)) ⋆ region (ctx + 64 + BitVec.ofNat 64 112) 16) ⋆ (region ctx 64 ⋆
          region out 48 ⋆ region kptr 640 ⋆ region (ctx + 192) 128 ⋆ R)) m1 := sep_ac hm1
      rw [← hspZ, ← hsp16] at hm1'; exact hm1'
    t_ct_unfold_raw
    have h112 := store_reg_u64 (bswapBits (total >>> 61)) (a := ctx + 64) (len := 128) (off := 112)
      (R := region ctx 64 ⋆ region out 48 ⋆ region kptr 640 ⋆ region (ctx + 192) 128 ⋆ R)
      (by decide) (by decide) hm1_m
    have h120 := store_reg_u64 (bswapBits (total <<< 3)) (a := ctx + 64) (len := 128) (off := 120)
      (R := region ctx 64 ⋆ region out 48 ⋆ region kptr 640 ⋆ region (ctx + 192) 128 ⋆ R)
      (by decide) (by decide) h112.2
    refine ⟨h112.1, h120.1, ctCompressW_call ctx (ctx + 64) kptr (ctx + 192) (region out 48 ⋆ R)
      (sep_ac h120.2) fun m2 hm2 => ctStoreBe384_call out ctx (region (ctx + 64) 128 ⋆
      region kptr 640 ⋆ region (ctx + 192) 128 ⋆ R) (sep_ac hm2) fun m3 hm3 => by
        t_ct_unfold_raw
        have hm3_c := sep_region_merge (a := ctx + 64) (n1 := 128) (n2 := 128)
          (R := region out 48 ⋆ region ctx 64 ⋆ region kptr 640 ⋆ R) (by decide)
          (by rw [show ctx + 64 + BitVec.ofNat 64 128 = ctx + 192 from by
                rw [BitVec.add_assoc]; rfl]; exact sep_ac hm3)
        have hm3_c2 := sep_region_merge (a := ctx) (n1 := 64) (n2 := 256)
          (R := region out 48 ⋆ region kptr 640 ⋆ R) (by decide)
          (by rw [show ctx + BitVec.ofNat 64 64 = ctx + 64 from rfl]
              rw [show (128 + 128 : Nat) = 256 from rfl] at hm3_c; exact sep_ac hm3_c)
        rw [show (64 + 256 : Nat) = 320 from rfl] at hm3_c2
        dsimp only [sha384CtxFinalLeak] at hQ; rw [ite_eq_left hlt112] at hQ
        rw [hlt, show (127 : BitVec 64) = 127#64 from rfl]
        simpa only [blen, List.cons_append, List.nil_append, List.append_assoc] using
          hQ m3 (sep_ac hm3_c2)⟩
  · have hge112 : ¬ blen.toNat < 112 := by have := hult.2 hge; omega
    have hspZ := region_split (a := ctx + 64) (n1 := blen.toNat + 1) (n2 := 127 - blen.toNat)
      (by omega)
    rw [show (blen.toNat + 1) + (127 - blen.toNat) = 128 by omega, BitVec.ofNat_add,
      ← BitVec.add_assoc, BitVec.ofNat_toNat, BitVec.setWidth_eq,
      show (1#64 : BitVec 64) = 1 from rfl] at hspZ
    have hm_z := hst80.2; rw [hspZ] at hm_z
    have hzLen : (127#64 - blen).toNat = 127 - blen.toNat := by
      rw [BitVec.toNat_sub_of_le (by simp [BitVec.le_def]; omega)]; rfl
    refine ctMemzero384_call (ctx + 64 + blen + 1) (127#64 - blen) hzLen
      (region (ctx + 64) (blen.toNat + 1) ⋆ region ctx 64 ⋆ region out 48 ⋆ region kptr 640 ⋆
        region (ctx + 192) 128 ⋆ R) (by simp only [sep_assoc] at hm_z ⊢; exact s0 _ hm_z)
      fun m1 hm1 => ?_
    have hm1_m : (region (ctx + 64) 128 ⋆ (region ctx 64 ⋆ region out 48 ⋆ region kptr 640 ⋆
        region (ctx + 192) 128 ⋆ R)) m1 := by
      have hm1' : ((region (ctx + 64) (blen.toNat + 1) ⋆ region (ctx + 64 + blen + 1)
          (127 - blen.toNat)) ⋆ (region ctx 64 ⋆ region out 48 ⋆ region kptr 640 ⋆
            region (ctx + 192) 128 ⋆ R)) m1 := sep_ac hm1
      rw [← hspZ] at hm1'; exact hm1'
    refine ctCompressW_call ctx (ctx + 64) kptr (ctx + 192) (region out 48 ⋆ R) (sep_ac hm1_m)
      fun m2 hm2 => ?_
    have hsp112 := region_split (a := ctx + 64) (n1 := 112) (n2 := 16) (by decide)
    rw [show 112 + 16 = 128 by decide, show BitVec.ofNat 64 112 = 112#64 from rfl] at hsp112
    have hm2' := hm2; rw [hsp112] at hm2'
    refine ctMemzero384_call (ctx + 64) 112#64 (n := 112) (by decide)
      (region (ctx + 64 + 112#64) 16 ⋆ region ctx 64 ⋆ region kptr 640 ⋆ region (ctx + 192) 128 ⋆
        region out 48 ⋆ R) (by
          simp only [sep_assoc] at hm2' ⊢; exact s1 _ (s0 _ hm2')) fun m3 hm3 => ?_
    have hm3_m : (region (ctx + 64) 128 ⋆ (region ctx 64 ⋆ region out 48 ⋆ region kptr 640 ⋆
        region (ctx + 192) 128 ⋆ R)) m3 := by
      have hm3' : ((region (ctx + 64) 112 ⋆ region (ctx + 64 + 112#64) 16) ⋆
          (region ctx 64 ⋆ region out 48 ⋆ region kptr 640 ⋆ region (ctx + 192) 128 ⋆ R)) m3 := by
        simp only [sep_assoc] at hm3 ⊢; exact s3 _ (s4 _ hm3)
      rw [← hsp112] at hm3'; exact hm3'
    t_ct_unfold_raw
    have h112 := store_reg_u64 (bswapBits (total >>> 61)) (a := ctx + 64) (len := 128) (off := 112)
      (R := region ctx 64 ⋆ region out 48 ⋆ region kptr 640 ⋆ region (ctx + 192) 128 ⋆ R)
      (by decide) (by decide) hm3_m
    have h120 := store_reg_u64 (bswapBits (total <<< 3)) (a := ctx + 64) (len := 128) (off := 120)
      (R := region ctx 64 ⋆ region out 48 ⋆ region kptr 640 ⋆ region (ctx + 192) 128 ⋆ R)
      (by decide) (by decide) h112.2
    refine ⟨h112.1, h120.1, ctCompressW_call ctx (ctx + 64) kptr (ctx + 192) (region out 48 ⋆ R)
      (sep_ac h120.2) fun m4 hm4 => ctStoreBe384_call out ctx (region (ctx + 64) 128 ⋆
      region kptr 640 ⋆ region (ctx + 192) 128 ⋆ R) (sep_ac hm4) fun m5 hm5 => by
        t_ct_unfold_raw
        have hm5_c := sep_region_merge (a := ctx + 64) (n1 := 128) (n2 := 128)
          (R := region out 48 ⋆ region ctx 64 ⋆ region kptr 640 ⋆ R) (by decide)
          (by rw [show ctx + 64 + BitVec.ofNat 64 128 = ctx + 192 from by
                rw [BitVec.add_assoc]; rfl]; exact sep_ac hm5)
        have hm5_c2 := sep_region_merge (a := ctx) (n1 := 64) (n2 := 256)
          (R := region out 48 ⋆ region kptr 640 ⋆ R) (by decide)
          (by rw [show ctx + BitVec.ofNat 64 64 = ctx + 64 from rfl]
              rw [show (128 + 128 : Nat) = 256 from rfl] at hm5_c; exact sep_ac hm5_c)
        rw [show (64 + 256 : Nat) = 320 from rfl] at hm5_c2
        dsimp only [sha384CtxFinalLeak] at hQ; rw [ite_eq_right hge112] at hQ
        rw [hge, show (127 : BitVec 64) = 127#64 from rfl]
        simpa only [blen, List.cons_append, List.nil_append, List.append_assoc] using
          hQ m5 (sep_ac hm5_c2)⟩

private theorem wpGen_ct_stream384_tail {st wk256 out msg mlen kptr : BitVec 64}
    (add128 : Bool) {R : Mem 64 → Prop} {k : Expr Val (ContG LeakTrace) [i64]} {m : Mem 64}
    {tr : LeakTrace} (Q : PostG LeakTrace [i64]) (X : XPostG LeakTrace)
    (_hmok : mlen.toNat < maxMsgBytes) (hm : (region wk256 256 ⋆ region out 48 ⋆ region st 64 ⋆
      region msg mlen.toNat ⋆ region kptr 640 ⋆ R) m) (hk : ∀ m', (region out 48 ⋆
      region msg mlen.toNat ⋆ region kptr 640 ⋆ region st 64 ⋆ region wk256 256 ⋆ R) m' →
        wpGen ObsSem.ct sha384CtEnv Q X k m' (tr ++ [.call "sha512_compress_blocks"] ++
          sha512CompressBlocksLeak st msg (mlen >>> (7 : Nat)) kptr wk256 ++
          [.call "sha512_finalize_tail"] ++ sha512FinalizeTailLeak st
            (msg + (mlen &&& ~~~127#64)) (mlen &&& 127#64) kptr wk256 ++
          [.call "sha384_store_be"] ++ sha384StoreBeLeak out st)) :
    wpGen ObsSem.ct sha384CtEnv Q X
      (.call "sha512_compress_blocks" (as := [i64, i64, i64, i64, i64]) (bs := [])
        (.var st, .var msg, .var (mlen >>> (7 : Nat)), .var kptr, .var wk256, ()) fun _ =>
       .let_ (op2 (.add i64) (.var msg) (.var (mlen &&& ~~~127#64))) fun (tailp, _) =>
       (if add128 then .let_ (op2 (.add i64) (.var mlen) (.imm 128)) fun (tot, _) =>
          .call "sha512_finalize_tail" (as := [i64, i64, i64, i64, i64, i64]) (bs := [])
            (.var st, .var tailp, .var (mlen &&& 127#64), .var tot, .var kptr, .var wk256, ())
            fun _ =>
          .call "sha384_store_be" (as := [i64, i64]) (bs := []) (.var out, .var st, ()) fun _ => k
        else .call "sha512_finalize_tail" (as := [i64, i64, i64, i64, i64, i64]) (bs := [])
          (.var st, .var tailp, .var (mlen &&& 127#64), .var mlen, .var kptr, .var wk256, ())
          fun _ =>
          .call "sha384_store_be" (as := [i64, i64]) (bs := []) (.var out, .var st, ())
            fun _ => k)) m tr := by
  obtain ⟨hq, hrem, hal⟩ := bv64_stream_split mlen
  have hsp := hm; rw [show (256 : Nat) = 128 + 128 from rfl, region_split (by decide),
    show BitVec.ofNat 64 128 = 128#64 from rfl] at hsp
  have hnb : 128 * (mlen >>> (7 : Nat) : BitVec 64).toNat ≤ mlen.toNat := by
    rw [hq]; exact Nat.mul_div_le _ _
  refine ctCompressBlocks_call st msg (mlen >>> (7 : Nat)) kptr wk256 hnb
    (Nat.le_of_lt mlen.isLt) (region (wk256 + 128) 128 ⋆ region out 48 ⋆ R) (sep_ac hsp)
    fun m1 hm1 => ?_
  have hm1_w := sep_region_merge (a := wk256) (n1 := 128) (n2 := 128)
    (R := region st 64 ⋆ region msg mlen.toNat ⋆ region kptr 640 ⋆ region out 48 ⋆ R)
    (by decide) (by rw [show wk256 + BitVec.ofNat 64 128 = wk256 + 128 from rfl]; exact sep_ac hm1)
  have hdiv : 128 * (mlen.toNat / 128) + mlen.toNat % 128 = mlen.toNat := by
    have := Nat.div_add_mod mlen.toNat 128; omega
  have hsp_t := sep_region_split (a := msg) (n1 := 128 * (mlen.toNat / 128))
    (n2 := mlen.toNat % 128) (R := region wk256 256 ⋆ region st 64 ⋆ region kptr 640 ⋆
      region out 48 ⋆ R) (by omega)
    (by rw [show (128 + 128 : Nat) = 256 from rfl] at hm1_w
        rw [hdiv]; exact sep_ac hm1_w)
  have hfin : ∀ tot, wpGen ObsSem.ct sha384CtEnv Q X
      (.call "sha512_finalize_tail" (as := [i64, i64, i64, i64, i64, i64]) (bs := [])
        (.var st, .var (msg + (mlen &&& ~~~127#64)), .var (mlen &&& 127#64), .var tot, .var kptr,
          .var wk256, ()) fun _ =>
        .call "sha384_store_be" (as := [i64, i64]) (bs := []) (.var out, .var st, ()) fun _ => k)
      m1 (tr ++ [.call "sha512_compress_blocks"] ++ sha512CompressBlocksLeak st msg
        (mlen >>> (7 : Nat)) kptr wk256) := fun tot => by
    refine wpGen_ct_call_has (fun _ m2 tr2 => (region st 64 ⋆ region (msg + (mlen &&& ~~~127#64))
        (mlen.toNat % 128) ⋆ region kptr 640 ⋆ region wk256 256 ⋆ (region msg (128 *
          (mlen.toNat / 128)) ⋆ region out 48 ⋆ R)) m2 ∧ tr2 = tr ++
        [.call "sha512_compress_blocks"] ++ sha512CompressBlocksLeak st msg (mlen >>> (7 : Nat))
          kptr wk256 ++ [.call "sha512_finalize_tail"] ++ sha512FinalizeTailLeak st
          (msg + (mlen &&& ~~~127#64)) (mlen &&& 127#64) kptr wk256) ?_ ?_
    · rw [show sha384CtEnv.call "sha512_finalize_tail" [i64, i64, i64, i64, i64, i64] [] =
          sha512FinalizeTailCtSpec from rfl]
      dsimp only [vals, Arg.val]
      rw [show (mlen &&& ~~~127#64) = (mlen &&& ~~~127) from rfl,
        show (mlen &&& 127#64) = (mlen &&& 127) from rfl]
      refine ⟨mlen.toNat % 128, region msg (128 * (mlen.toNat / 128)) ⋆ region out 48 ⋆ R,
        by rw [hrem]; exact Nat.le_refl _, by rw [hrem]; exact Nat.mod_lt _ (by decide), by omega,
        ?_, fun m2 hm2 => ⟨hal ▸ hm2, by simp [List.append_assoc]⟩⟩
      rw [hal, show finalizeWorkBytes = 256 from rfl]; exact sep_ac hsp_t
    · rintro ⟨⟩ m2 _ ⟨hm2, rfl⟩
      have hmg_m : (region out 48 ⋆ region st 64 ⋆ region wk256 256 ⋆ (region msg (128 *
          (mlen.toNat / 128)) ⋆ region (msg + BitVec.ofNat 64 (128 * (mlen.toNat / 128)))
          (mlen.toNat % 128)) ⋆ region kptr 640 ⋆ R) m2 := by rw [← hal]; exact sep_ac hm2
      rw [← region_split (by omega), hdiv] at hmg_m
      exact ctStoreBe384_call out st (region msg mlen.toNat ⋆ region kptr 640 ⋆ region wk256 256 ⋆
        R) (sep_ac hmg_m) fun m3 hm3 => by simpa only [List.append_assoc] using hk m3 (sep_ac hm3)
  cases add128
  · t_ct_unfold_raw; exact hfin _
  · simp only [ite_true]; t_ct_unfold_raw; exact hfin _

private theorem wpGen_ct_stream384_steps {st wk256 out msg mlen kptr : BitVec 64}
    (add128 : Bool) {R : Mem 64 → Prop} {k : Expr Val (ContG LeakTrace) [i64]} {m : Mem 64}
    {tr : LeakTrace} (Q : PostG LeakTrace [i64]) (X : XPostG LeakTrace)
    (hmok : mlen.toNat < maxMsgBytes) (hm : (region wk256 256 ⋆ region out 48 ⋆ region st 64 ⋆
      region msg mlen.toNat ⋆ region kptr 640 ⋆ R) m) (hk : ∀ m', (region out 48 ⋆
      region msg mlen.toNat ⋆ region kptr 640 ⋆ region st 64 ⋆ region wk256 256 ⋆ R) m' →
        wpGen ObsSem.ct sha384CtEnv Q X k m' (tr ++ [.call "sha512_compress_blocks"] ++
          sha512CompressBlocksLeak st msg (mlen >>> (7 : Nat)) kptr wk256 ++
          [.call "sha512_finalize_tail"] ++ sha512FinalizeTailLeak st
            (msg + (mlen &&& ~~~127#64)) (mlen &&& 127#64) kptr wk256 ++
          [.call "sha384_store_be"] ++ sha384StoreBeLeak out st)) :
    wpGen ObsSem.ct sha384CtEnv Q X
      (.let_ (op2 (.lshr i64) (.var mlen) (.imm 7)) fun (nb, _) =>
       .let_ (op2 (.and i64) (.var mlen) (.imm 127)) fun (rem, _) =>
       .let_ (op1 (.not i64) (.imm 127)) fun (mask, _) =>
       .let_ (op2 (.and i64) (.var mlen) (.var mask)) fun (al, _) =>
       .call "sha512_compress_blocks" (as := [i64, i64, i64, i64, i64]) (bs := [])
         (.var st, .var msg, .var nb, .var kptr, .var wk256, ()) fun _ =>
       .let_ (op2 (.add i64) (.var msg) (.var al)) fun (tailp, _) =>
       (if add128 then .let_ (op2 (.add i64) (.var mlen) (.imm 128)) fun (tot, _) =>
          .call "sha512_finalize_tail" (as := [i64, i64, i64, i64, i64, i64]) (bs := [])
            (.var st, .var tailp, .var rem, .var tot, .var kptr, .var wk256, ()) fun _ =>
          .call "sha384_store_be" (as := [i64, i64]) (bs := []) (.var out, .var st, ()) fun _ => k
        else .call "sha512_finalize_tail" (as := [i64, i64, i64, i64, i64, i64]) (bs := [])
          (.var st, .var tailp, .var rem, .var mlen, .var kptr, .var wk256, ()) fun _ =>
          .call "sha384_store_be" (as := [i64, i64]) (bs := []) (.var out, .var st, ())
            fun _ => k)) m tr := by
  t_ct_unfold_raw
  rw [show (mlen >>> (BitVec.toNat (7 : BitVec 64) % 64)) = mlen >>> (7 : Nat) from rfl,
    show (mlen &&& ~~~127) = (mlen &&& ~~~127#64) from rfl,
    show (mlen &&& 127) = (mlen &&& 127#64) from rfl]
  exact wpGen_ct_stream384_tail add128 Q X hmok hm hk

public theorem sha384HashK_ct : ∀ xs m tr Q X, sha384HashKCtSpec xs m tr Q X →
    Func.wpGen ObsSem.ct sha384CtEnv sha384HashKFn.body xs m tr Q X := by
  rintro ⟨out, msg, mlen, kptr, wk, ⟨⟩⟩ m tr Q X hpre
  dsimp only [Func.wpGen, sha384HashKFn]; dsimp only [sha384HashKCtSpec] at hpre
  t_ct_unfold_raw; have hule := bv64_ct_ule_maxMsg mlen
  refine ⟨fun hge => by
      dsimp only [sha384HashKLeak, ctSpecCond] at hpre
      rw [ite_eq_right (hule.1.mp hge), ite_eq_right (hule.1.mp hge)] at hpre
      rw [hge, show (0 : BitVec 64) = 0#64 from rfl]
      simpa only [List.append_assoc] using hpre,
    fun hlt => ?_⟩
  have hmok := hule.2.mp hlt; simp only [ctSpecCond, hmok, ite_true] at hpre
  rcases hpre with ⟨R, hm, hQ⟩
  have hm0 := hm; rw [show (320 : Nat) = 64 + 256 from rfl, region_split (by decide),
    show BitVec.ofNat 64 64 = 64#64 from rfl] at hm0; rw [hlt]
  refine ctInitIv384_call wk (region (wk + 64) 256 ⋆ region out 48 ⋆ region msg mlen.toNat ⋆
      region kptr 640 ⋆ R) (sep_ac hm0) fun m1 hm1 => by
    t_ct_unfold_raw
    rw [show (mlen >>> (BitVec.toNat (7 : BitVec 64) % 64)) = mlen >>> (7 : Nat) from rfl,
      show (mlen &&& ~~~127) = (mlen &&& ~~~127#64) from rfl,
      show (mlen &&& 127) = (mlen &&& 127#64) from rfl]
    exact wpGen_ct_stream384_tail false Q X hmok (st := wk) (wk256 := wk + 64) (out := out)
      (msg := msg) (kptr := kptr) (R := R) (sep_ac hm1) fun m2 hm2 => by
        t_ct_unfold_raw
        have hmg : (region out 48 ⋆ region msg mlen.toNat ⋆ region kptr 640 ⋆
          (region wk 64 ⋆ region (wk + 64) 256) ⋆ R) m2 := sep_ac hm2
        rw [show (64 : BitVec 64) = BitVec.ofNat 64 64 from rfl, ← region_split (by decide)] at hmg
        have htrEq :
            ((tr ++ [.branch false] ++ [.call "sha384_init_iv"] ++ sha384InitIvLeak wk) ++
              [.call "sha512_compress_blocks"] ++ sha512CompressBlocksLeak wk msg (mlen >>>
                (7 : Nat)) kptr (wk + 64) ++ [.call "sha512_finalize_tail"] ++
              sha512FinalizeTailLeak wk (msg + (mlen &&& ~~~127#64)) (mlen &&& 127#64) kptr
                (wk + 64) ++ [.call "sha384_store_be"] ++ sha384StoreBeLeak out wk) =
            tr ++ sha384HashKLeak out msg mlen kptr wk := by
          dsimp only [sha384HashKLeak]; rw [ite_eq_left hmok]
          simp only [List.cons_append, List.nil_append, List.append_assoc]
        rw [show (1 : BitVec 64) = 1#64 from rfl, htrEq]; exact hQ m2 hmg

public theorem sha384Hash_ct : ∀ xs m tr Q X, sha384HashCtSpec xs m tr Q X →
    Func.wpGen ObsSem.ct sha384CtEnv sha384HashFn.body xs m tr Q X := by
  rintro ⟨out, msg, mlen, wk, ⟨⟩⟩ m tr Q X hpre
  dsimp only [Func.wpGen, sha384HashFn]; dsimp only [sha384HashCtSpec] at hpre
  t_ct_unfold_raw; have hule := bv64_ct_ule_maxMsg mlen
  refine ⟨fun hge => by
      dsimp only [sha384HashLeak, ctSpecCond] at hpre
      rw [ite_eq_right (hule.1.mp hge), ite_eq_right (hule.1.mp hge)] at hpre
      rw [hge, show (0 : BitVec 64) = 0#64 from rfl]
      simpa only [List.append_assoc] using hpre,
    fun hlt => ?_⟩
  have hmok := hule.2.mp hlt; simp only [ctSpecCond, hmok, ite_true] at hpre
  rcases hpre with ⟨R, hm, hQ⟩
  have hm0 := hm; rw [show sha384HashWorkBytes = 640 + 320 from rfl, region_split (by decide),
    show BitVec.ofNat 64 640 = 640#64 from rfl] at hm0; rw [hlt]
  refine ctInitK_call wk (region (wk + 640) 320 ⋆ region out 48 ⋆ region msg mlen.toNat ⋆ R)
      (sep_ac hm0) fun m1 hm1 => by
    t_ct_unfold_raw
    refine wpGen_ct_call_has (fun r m2 tr2 => r = (1#64, ()) ∧ (region out 48 ⋆
        region msg mlen.toNat ⋆ region wk 640 ⋆ region (wk + 640) 320 ⋆ R) m2 ∧
        tr2 = tr ++ [.branch false, .call "sha512_init_k"] ++ sha512InitKLeak wk ++
          [.call "sha384_hash_k"] ++ sha384HashKLeak out msg mlen wk (wk + 640)) ?_ ?_
    · rw [show sha384CtEnv.call "sha384_hash_k" [i64, i64, i64, i64, i64] [i64] = sha384HashKCtSpec
        from rfl]
      dsimp only [sha384HashKCtSpec, ctSpecCond, vals, Arg.val]; rw [ite_eq_left hmok]
      exact ⟨R, sep_ac hm1, fun m2 hm2 => ⟨rfl, hm2, by
        simp only [List.cons_append, List.nil_append, List.append_assoc]⟩⟩
    · rintro _ m2 _ ⟨rfl, hm2, rfl⟩
      have hmg : (region out 48 ⋆ region msg mlen.toNat ⋆ (region wk 640 ⋆ region (wk +
        BitVec.ofNat 64 640) 320) ⋆ R) m2 := sep_ac hm2
      rw [← region_split (by decide)] at hmg
      refine ctMemzero384_call wk 960#64 (n := sha384HashWorkBytes) (by decide)
        (region out 48 ⋆ region msg mlen.toNat ⋆ R) (sep_ac hmg) fun m3 hm3 => by
          t_ct_unfold_raw; dsimp only [sha384HashLeak] at hQ; rw [ite_eq_left hmok] at hQ
          simpa only [List.cons_append, List.nil_append, List.append_assoc] using hQ m3 (sep_ac hm3)

public theorem hmacNormKey384_ct : ∀ xs m tr Q X, hmacNormKey384CtSpec xs m tr Q X →
    Func.wpGen ObsSem.ct sha384CtEnv hmacNormKey384Fn.body xs m tr Q X := by
  rintro ⟨kblk, key, klen, kptr, wk, ⟨⟩⟩ m tr Q X ⟨hkok, R, hm, hQ⟩
  dsimp only [Func.wpGen, hmacNormKey384Fn, hmacNormKey384Leak]
  refine ctMemzero384_call kblk 128#64 (n := 128) (by decide) (region key klen.toNat ⋆
      region kptr 640 ⋆ region wk 320 ⋆ R) (sep_ac hm) fun m1 hm1 => ?_
  t_ct_unfold_raw; have hugt := bv64_ult_const (x := klen) (c := 128) (by decide)
  dsimp only [CmpOp.evalBits]; refine ⟨fun hgt => ?_, fun hle => ?_⟩
  · have hkgt : 128 < klen.toNat := by
      have : (128#64 : BitVec 64).ult klen = true := hgt
      rw [BitVec.ult, BitVec.toNat_ofNat] at this; simp at this; omega
    have hsp := region_split (a := kblk) (n1 := 48) (n2 := 80) (by decide)
    rw [show 48 + 80 = 128 by decide] at hsp; have hm1' := hm1; rw [hsp] at hm1'
    refine wpGen_ct_call_has (fun _ m2 tr2 => (region kblk 48 ⋆ region key klen.toNat ⋆
        region kptr 640 ⋆ region wk 320 ⋆ (region (kblk + 48#64) 80 ⋆ R)) m2 ∧ tr2 = tr ++
        [.call "sha384_memzero"] ++ sha384MemzeroLeak kblk 128#64 ++ [.branch true,
        .call "sha384_hash_k"] ++ sha384HashKLeak kblk key klen kptr wk) ?_ ?_
    · rw [show sha384CtEnv.call "sha384_hash_k" [i64, i64, i64, i64, i64] [i64] = sha384HashKCtSpec
        from rfl]
      dsimp only [sha384HashKCtSpec, ctSpecCond, vals, Arg.val]; rw [ite_eq_left hkok]
      exact ⟨region (kblk + 48#64) 80 ⋆ R, sep_ac hm1', fun m2 hm2 => ⟨hm2, by
        simp only [hgt, List.cons_append, List.nil_append, List.append_assoc]⟩⟩
    · rintro _ m2 _ ⟨hm2, rfl⟩; t_ct_unfold_raw
      have hmg : ((region kblk 48 ⋆ region (kblk + BitVec.ofNat 64 48) 80) ⋆ region key klen.toNat
        ⋆ region kptr 640 ⋆ region wk 320 ⋆ R) m2 := sep_ac hm2
      rw [← hsp] at hmg
      dsimp only [hmacNormKey384Leak] at hQ; rw [ite_eq_left hkgt] at hQ
      simpa only [List.append_assoc] using hQ m2 hmg
  · have hkLe : ¬ 128 < klen.toNat := by
      have : (128#64 : BitVec 64).ult klen = false := hle
      rw [BitVec.ult, BitVec.toNat_ofNat] at this; simp at this; omega
    refine ctCopyBytes384_call kblk key klen (dlen := 128) (slen := klen.toNat) (by omega)
      (Nat.le_refl _) (by decide) (Nat.le_of_lt klen.isLt) (region kptr 640 ⋆ region wk 320 ⋆ R)
      (sep_ac hm1) fun m2 hm2 => by
        t_ct_unfold_raw; dsimp only [hmacNormKey384Leak] at hQ; rw [ite_eq_right hkLe] at hQ
        rw [hle]
        simpa only [List.cons_append, List.nil_append, List.append_assoc] using hQ m2 (sep_ac hm2)

private theorem ctCtxUpdate384_call {rs : List Ty} {Q : PostG LeakTrace rs} {X : XPostG LeakTrace}
    (ctx : BitVec 64) (totalArg : Arg Val i64) (data : BitVec 64) (lenArg : Arg Val i64)
    (kptr : BitVec 64) {total len : BitVec 64} (htot : totalArg.val = total)
    (hlen : lenArg.val = len) {slen : Nat} (hle : len.toNat ≤ slen) (hsle : slen ≤ 2 ^ 64)
    (R : Mem 64 → Prop) {k : Tup Val [i64] → Expr Val (ContG LeakTrace) rs} {m : Mem 64}
    {tr : LeakTrace} (hm : (region ctx 320 ⋆ region data slen ⋆ region kptr 640 ⋆ R) m)
    (hk : ∀ m', (region ctx 320 ⋆ region data slen ⋆ region kptr 640 ⋆ R) m' → wpGen ObsSem.ct
      sha384CtEnv Q X (k (total + len, ())) m' (tr ++ [.call "sha384_ctx_update"] ++
      sha384CtxUpdateLeak ctx total data len kptr)) :
    wpGen ObsSem.ct sha384CtEnv Q X (.call (as := [i64, i64, i64, i64, i64]) (bs := [i64])
      "sha384_ctx_update" (.var ctx, totalArg, .var data, lenArg, .var kptr, ()) k) m tr := by
  refine wpGen_ct_call_has (fun (r, ()) m' tr' => r = total + len ∧ (region ctx 320 ⋆ region data
      slen ⋆ region kptr 640 ⋆ R) m' ∧ tr' = (tr ++ [.call "sha384_ctx_update"]) ++
      sha384CtxUpdateLeak ctx total data len kptr) ?_ ?_
  · rw [show sha384CtEnv.call "sha384_ctx_update" [i64, i64, i64, i64, i64] [i64] =
        sha384CtxUpdateCtSpec from rfl]
    dsimp only [sha384CtxUpdateCtSpec, vals]; rw [htot, hlen]
    exact ⟨slen, R, hle, hsle, hm, fun m' hm' => ⟨rfl, hm', rfl⟩⟩
  · rintro ⟨r, ⟨⟩⟩ m' _ ⟨rfl, hm', rfl⟩; simpa only [List.append_assoc] using hk m' hm'

public theorem hmacOuterHash384_ct : ∀ xs m tr Q X, hmacOuterHash384CtSpec xs m tr Q X →
    Func.wpGen ObsSem.ct sha384CtEnv hmacOuterHash384Fn.body xs m tr Q X := by
  rintro ⟨out, opad, idig, kptr, ctx, ⟨⟩⟩ m tr Q X ⟨R, hm, hQ⟩
  dsimp only [Func.wpGen, hmacOuterHash384Fn, hmacOuterHash384Leak]
  have hm0 := hm; rw [show (320 : Nat) = 64 + 256 from rfl, region_split (by decide)] at hm0
  refine ctInitIv384_call ctx (region (ctx + BitVec.ofNat 64 64) 256 ⋆ region out 48 ⋆ region opad
      128 ⋆ region idig 48 ⋆ region kptr 640 ⋆ R) (sep_ac hm0) fun m1 hm1 => ?_
  have hm1_c := sep_region_merge (a := ctx) (n1 := 64) (n2 := 256)
    (R := region out 48 ⋆ region opad 128 ⋆ region idig 48 ⋆ region kptr 640 ⋆ R)
    (by decide) (sep_ac hm1)
  rw [show (64 + 256 : Nat) = 320 from rfl] at hm1_c
  refine ctCtxUpdate384_call ctx (.imm 0) opad (.imm 128) kptr rfl rfl (slen := 128) (by decide)
    (by decide) (region out 48 ⋆ region idig 48 ⋆ R) (sep_ac hm1_c) fun m2 hm2 => ?_
  refine ctCtxUpdate384_call ctx (.var (0#64 + 128#64)) idig (.imm 48) kptr rfl rfl (slen := 48)
    (by decide) (by decide) (region out 48 ⋆ region opad 128 ⋆ R) (sep_ac hm2) fun m3 hm3 => ?_
  refine ctSpec_call (P := region out 48 ⋆ region ctx 320 ⋆ region kptr 640)
    (R := region opad 128 ⋆ region idig 48 ⋆ R) (l := sha384CtxFinalLeak out ctx (0#64 + 128#64
      + 48#64) kptr) (fun _ _ h => h) (sep_ac hm3) fun m4 hm4 => by
    t_ct_unfold_raw; dsimp only [hmacOuterHash384Leak] at hQ
    rw [show (0#64 + 128#64 + 48#64 : BitVec 64) = 176#64 from rfl,
      show (0#64 + 128#64 : BitVec 64) = 128#64 from rfl,
      show (0 : BitVec 64) = 0#64 from rfl, show (128 : BitVec 64) = 128#64 from rfl,
      show (48 : BitVec 64) = 48#64 from rfl]
    simpa only [List.cons_append, List.nil_append, List.append_assoc] using hQ m4 (sep_ac hm4)

private theorem hmacSha384_ct_xor_iv_comp (wk pw : BitVec 64) {R0 : Mem 64 → Prop}
    {k : Expr Val (ContG LeakTrace) [i64]} {m : Mem 64} {tr : LeakTrace} (Q : PostG LeakTrace [i64])
    (X : XPostG LeakTrace) (hm : (region wk 640 ⋆ region (wk + 640) 64 ⋆ region (wk + 704) 256 ⋆
      region (wk + 960) 128 ⋆ R0) m) (hk : ∀ m', (region wk 640 ⋆ region (wk + 640) 64 ⋆
      region (wk + 704) 256 ⋆ region (wk + 960) 128 ⋆ R0) m' → wpGen ObsSem.ct sha384CtEnv Q X k m'
      (tr ++ [.call "sha384_xor_pad128"] ++ sha384XorPad128Leak (wk + 832) (wk + 960) ++
        [.call "sha384_init_iv"] ++ sha384InitIvLeak (wk + 640) ++ [.call "sha512_compress_w"] ++
        sha512CompressWLeak (wk + 640) (wk + 832) wk (wk + 704))) :
    wpGen ObsSem.ct sha384CtEnv Q X (.call "sha384_xor_pad128" (as := [i64, i64, i64]) (bs := [])
      (.var (wk + 832), .var (wk + 960), .var pw, ()) fun _ => .call "sha384_init_iv" (as :=
      [i64]) (bs := []) (.var (wk + 640), ()) fun _ => .call "sha512_compress_w" (as := [i64, i64,
      i64, i64]) (bs := []) (.var (wk + 640), .var (wk + 832), .var wk, .var (wk + 704), ())
      fun _ => k) m tr := by
  have h704 : region (wk + 704) 256 = (region (wk + 704) 128 ⋆ region (wk + 832) 128) := by
    have hs := region_split (a := wk + 704) (n1 := 128) (n2 := 128) (by decide)
    rw [show wk + 704 + BitVec.ofNat 64 128 = wk + 832 from by
      rw [BitVec.add_assoc]; rfl] at hs; exact hs
  have hm0 := hm; rw [h704] at hm0
  refine ctXorPad128_call (wk + 832) (wk + 960) pw (region wk 640 ⋆ region (wk + 640) 64 ⋆
      region (wk + 704) 128 ⋆ R0) (sep_ac hm0) fun m1 hm1 =>
    ctInitIv384_call (wk + 640) (region wk 640 ⋆ region (wk + 704) 128 ⋆ region (wk + 832) 128 ⋆
      region (wk + 960) 128 ⋆ R0) (sep_ac hm1) fun m2 hm2 =>
    ctCompressW_call (wk + 640) (wk + 832) wk (wk + 704) (region (wk + 960) 128 ⋆ R0) (sep_ac hm2)
      fun m3 hm3 => by
        have hm3' : (region wk 640 ⋆ region (wk + 640) 64 ⋆ region (wk + 704) 256 ⋆
            region (wk + 960) 128 ⋆ R0) m3 := by rw [h704]; exact sep_ac hm3
        simpa only [List.append_assoc] using hk m3 hm3'

public theorem hmacSha384_ct : ∀ xs m tr Q X, hmacSha384CtSpec xs m tr Q X →
    Func.wpGen ObsSem.ct sha384CtEnv hmacSha384Fn.body xs m tr Q X := by
  rintro ⟨out, key, klen, msg, mlen, wk, ⟨⟩⟩ m tr Q X hpre
  dsimp only [Func.wpGen, hmacSha384Fn]; dsimp only [hmacSha384CtSpec] at hpre
  t_ct_unfold_raw; have hku := bv64_ct_ule_maxMsg klen; have hmu := bv64_ct_ule_maxMsg mlen
  refine ⟨fun hkge => by
      dsimp only [hmacSha384Leak, ctSpecCond] at hpre
      rw [ite_eq_right (fun h => hku.1.mp hkge h.1)] at hpre
      rw [ite_eq_right (hku.1.mp hkge)] at hpre
      rw [hkge, show (0 : BitVec 64) = 0#64 from rfl]
      simpa only [List.append_assoc] using hpre,
    fun hklt => ⟨fun hmge => by
      dsimp only [hmacSha384Leak, ctSpecCond] at hpre
      rw [ite_eq_right (fun h => hmu.1.mp hmge h.2)] at hpre
      rw [ite_eq_left (hku.2.mp hklt), ite_eq_right (hmu.1.mp hmge)] at hpre
      rw [hklt, hmge, show (0 : BitVec 64) = 0#64 from rfl]
      simpa only [List.cons_append, List.nil_append, List.append_assoc] using hpre,
    fun hmlt => ?_⟩⟩
  have hkok := hku.2.mp hklt; have hmok := hmu.2.mp hmlt
  simp only [ctSpecCond, hkok, hmok, and_self, ite_true] at hpre; rcases hpre with ⟨R, hm, hQ⟩
  have hm0 := hm; rw [Detail.region_hmacWorkBytes384 wk] at hm0; rw [hklt, hmlt]
  refine ctInitK_call wk (region (wk + 640) 64 ⋆ region (wk + 704) 256 ⋆ region (wk + 960) 128 ⋆
      region (wk + 1088) 48 ⋆ region (wk + 1136) 16 ⋆ region out 48 ⋆ region key klen.toNat ⋆
      region msg mlen.toNat ⋆ R) (sep_ac hm0) fun m1 hm1 => ?_
  t_ct_unfold_raw
  have hm1_m := sep_region_merge (a := wk + 640) (n1 := 64) (n2 := 256)
    (R := region wk 640 ⋆ region (wk + 960) 128 ⋆ region (wk + 1088) 48 ⋆
      region (wk + 1136) 16 ⋆ region out 48 ⋆ region key klen.toNat ⋆ region msg mlen.toNat ⋆ R)
    (by decide) (by
      rw [show wk + 640 + BitVec.ofNat 64 64 = wk + 704 from by rw [BitVec.add_assoc]; rfl]
      simp only [sep_assoc] at hm1 ⊢; exact s1 _ (s0 _ hm1))
  rw [show 64 + 256 = 320 by decide] at hm1_m
  refine wpGen_ct_call_has (fun _ m2 tr2 => (region (wk + 960) 128 ⋆ region key klen.toNat ⋆
      region wk 640 ⋆ region (wk + 640) 320 ⋆ region (wk + 1088) 48 ⋆ region (wk + 1136) 16 ⋆
      region out 48 ⋆ region msg mlen.toNat ⋆ R) m2 ∧ tr2 = tr ++ [.branch false, .branch false,
      .call "sha512_init_k"] ++ sha512InitKLeak wk ++ [.call "hmac_norm_key384"] ++
      hmacNormKey384Leak (wk + 960) key klen wk (wk + 640)) ?_ ?_
  · rw [show sha384CtEnv.call "hmac_norm_key384" [i64, i64, i64, i64, i64] [] = hmacNormKey384CtSpec
      from rfl]
    dsimp only [hmacNormKey384CtSpec, ctSpec, vals, Arg.val]
    exact ⟨hkok, region (wk + 1088) 48 ⋆ region (wk + 1136) 16 ⋆ region out 48 ⋆
      region msg mlen.toNat ⋆ R, (by
        simp only [sep_assoc] at hm1_m ⊢
        have a1 := s0 _ (s1 _ hm1_m)
        have a2 := s1 _ (s2 _ (s3 _ (s4 _ (s5 _ a1))))
        exact s2 _ a2), fun m2 hm2 => ⟨(by simp only [sep_assoc] at hm2 ⊢; exact hm2), by
          simp only [List.cons_append, List.nil_append, List.append_assoc]⟩⟩
  · rintro ⟨⟩ m2 _ ⟨hm2, rfl⟩
    have hm2_sp := sep_region_split (a := wk + 640) (n1 := 64) (n2 := 256)
      (R := region (wk + 960) 128 ⋆ region key klen.toNat ⋆ region wk 640 ⋆
        region (wk + 1088) 48 ⋆ region (wk + 1136) 16 ⋆ region out 48 ⋆ region msg mlen.toNat ⋆ R)
      (by decide) (by
        rw [show (64 + 256 : Nat) = 320 from rfl]
        simp only [sep_assoc] at hm2 ⊢; exact s0 _ (s1 _ (s2 _ hm2)))
    rw [show wk + 640 + BitVec.ofNat 64 64 = wk + 704 from by
      rw [BitVec.add_assoc]; rfl] at hm2_sp
    let Rrr := region (wk + 1136) 16 ⋆ region key klen.toNat ⋆ R
    let R0 := region (wk + 1088) 48 ⋆ region out 48 ⋆ region msg mlen.toNat ⋆ Rrr
    refine hmacSha384_ct_xor_iv_comp wk ipadWord64 Q X (R0 := R0) (by
      dsimp only [R0, Rrr]; simp only [sep_assoc] at hm2_sp ⊢
      have b1 := s0 _ (s1 _ (s2 _ (s3 _ hm2_sp)))
      have b2 := s7 _ (s6 _ (s5 _ (s4 _ b1)))
      exact s6 _ (s5 _ b2)) fun m5 hm5 => ?_
    let R1 := region (wk + 960) 128 ⋆ region out 48 ⋆ Rrr
    refine wpGen_ct_stream384_steps true Q X hmok (st := wk + 640) (wk256 := wk + 704)
      (out := wk + 1088) (msg := msg) (kptr := wk) (R := R1) (by
        dsimp only [R0, R1, Rrr] at hm5 ⊢; simp only [sep_assoc] at hm5 ⊢
        have c1 := s0 _ (s1 _ hm5)
        have c2 := s1 _ (s2 _ (s3 _ c1))
        have c3 := s2 _ c2
        exact s3 _ (s4 _ (s5 _ c3))) fun m6 hm6 => ?_
    refine hmacSha384_ct_xor_iv_comp wk opadWord64 Q X (R0 := R0) (by
      dsimp only [R1, R0, Rrr] at hm6 ⊢; simp only [sep_assoc] at hm6 ⊢
      have d1 := s3 _ (s2 _ (s1 _ (s0 _ hm6)))
      have d2 := s5 _ (s4 _ (s3 _ (s2 _ (s1 _ (s0 _ d1)))))
      exact s3 _ d2) fun m9 hm9 => ?_
    refine wpGen_ct_call_has (fun _ m10 tr10 => (region (wk + 640) 64 ⋆ region (wk + 1088) 48 ⋆
        region wk 640 ⋆ region (wk + 704) finalizeWorkBytes ⋆ (region (wk + 960) 128 ⋆
          region out 48 ⋆ region msg mlen.toNat ⋆ Rrr)) m10 ∧ tr10 = tr ++ [.branch false,
        .branch false, .call "sha512_init_k"] ++ sha512InitKLeak wk ++ [.call "hmac_norm_key384"]
        ++ hmacNormKey384Leak (wk + 960) key klen wk (wk + 640) ++ [.call "sha384_xor_pad128"] ++
        sha384XorPad128Leak (wk + 832) (wk + 960) ++ [.call "sha384_init_iv"] ++
        sha384InitIvLeak (wk + 640) ++ [.call "sha512_compress_w"] ++
        sha512CompressWLeak (wk + 640) (wk + 832) wk (wk + 704) ++ [.call "sha512_compress_blocks"]
        ++ sha512CompressBlocksLeak (wk + 640) msg (mlen >>> (7 : Nat)) wk (wk + 704) ++
        [.call "sha512_finalize_tail"] ++ sha512FinalizeTailLeak (wk + 640) (msg + (mlen &&&
        ~~~127#64)) (mlen &&& 127#64) wk (wk + 704) ++ [.call "sha384_store_be"] ++
        sha384StoreBeLeak (wk + 1088) (wk + 640) ++ [.call "sha384_xor_pad128"] ++
        sha384XorPad128Leak (wk + 832) (wk + 960) ++ [.call "sha384_init_iv"] ++
        sha384InitIvLeak (wk + 640) ++ [.call "sha512_compress_w"] ++
        sha512CompressWLeak (wk + 640) (wk + 832) wk (wk + 704) ++ [.call "sha512_finalize_tail"]
        ++ sha512FinalizeTailLeak (wk + 640) (wk + 1088) 48#64 wk (wk + 704)) ?_ ?_
    · rw [show sha384CtEnv.call "sha512_finalize_tail" [i64, i64, i64, i64, i64, i64] [] =
          sha512FinalizeTailCtSpec from rfl]
      dsimp only [sha512FinalizeTailCtSpec, vals, Arg.val]
      rw [show finalizeWorkBytes = 256 from rfl]
      exact ⟨48, region (wk + 960) 128 ⋆ region out 48 ⋆ region msg mlen.toNat ⋆ Rrr,
        by decide, by decide, by decide, (by
          dsimp only [R0, Rrr] at hm9 ⊢; simp only [sep_assoc] at hm9 ⊢
          exact s1 _ (s2 _ (s3 _ (s0 _ hm9)))),
        fun m10 hm10 => ⟨hm10, by rw [show (48 : BitVec 64) = 48#64 from rfl]⟩⟩
    · rintro ⟨⟩ m10 tr10 ⟨hm10, htr10⟩
      refine ctStoreBe384_call out (wk + 640) (region (wk + 1088) 48 ⋆ region wk 640 ⋆
          region (wk + 704) 256 ⋆ region (wk + 960) 128 ⋆ region msg mlen.toNat ⋆ Rrr) (by
            rw [show finalizeWorkBytes = 256 from rfl] at hm10
            simp only [sep_assoc] at hm10 ⊢; exact s0 _ (s1 _ (s2 _ (s3 _ (s4 _ hm10)))))
          fun m11 hm11 => ?_
      have hm11_wk : (region wk hmacSha384WorkBytes ⋆ (region out 48 ⋆ region key klen.toNat ⋆
          region msg mlen.toNat ⋆ R)) m11 := by
        rw [Detail.region_hmacWorkBytes384 wk]
        dsimp only [Rrr] at hm11; simp only [sep_assoc] at hm11 ⊢
        have f1 := s5 _ (s4 _ (s3 _ (s2 _ (s1 _ (s0 _ hm11)))))
        have f2 := s7 _ (s6 _ (s5 _ f1))
        have f3 := s0 _ (s1 _ f2)
        have f4 := s3 _ (s2 _ f3)
        exact s5 _ f4
      refine ctMemzero384_call wk 1152#64 (n := hmacSha384WorkBytes) (by decide)
        (region out 48 ⋆ region key klen.toNat ⋆ region msg mlen.toNat ⋆ R) hm11_wk
        fun m12 hm12 => by
          t_ct_unfold_raw; rw [htr10]; dsimp only [hmacSha384Leak] at hQ
          rw [ite_eq_left hkok, ite_eq_left hmok] at hQ
          rw [show (1 : BitVec 64) = 1#64 from rfl]
          simpa only [List.cons_append, List.nil_append, List.append_assoc] using
            hQ m12 (sep_ac hm12)

public theorem hmacSha384Verify_ct : ∀ xs m tr Q X, hmacSha384VerifyCtSpec xs m tr Q X →
    Func.wpGen ObsSem.ct sha384CtEnv hmacSha384VerifyFn.body xs m tr Q X := by
  rintro ⟨tag, key, klen, msg, mlen, wk, ⟨⟩⟩ m tr Q X hpre
  dsimp only [Func.wpGen, hmacSha384VerifyFn, hmacSha384VerifyLeak]
  dsimp only [hmacSha384VerifyCtSpec] at hpre; t_ct_unfold_raw
  by_cases hok : klen.toNat < maxMsgBytes ∧ mlen.toNat < maxMsgBytes
  · rw [ite_eq_left hok] at hpre; rcases hpre with ⟨R, hm, hQ⟩
    have hm_sp := hm; rw [show hmacSha384VerifyWorkBytes = 48 + hmacSha384WorkBytes from rfl,
      region_split (by decide), show BitVec.ofNat 64 48 = 48#64 from rfl] at hm_sp
    refine wpGen_ct_call_has (fun (r : Tup Val [i64]) m1 tr1 => r = (1#64, ()) ∧ (region wk 48 ⋆
        region key klen.toNat ⋆ region msg mlen.toNat ⋆ region (wk + 48) hmacSha384WorkBytes ⋆
        (region tag 48 ⋆ R)) m1 ∧ tr1 = tr ++ [.call "hmac_sha384"] ++ hmacSha384Leak wk key klen
        msg mlen (wk + 48)) ?_ ?_
    · rw [show sha384CtEnv.call "hmac_sha384" [i64, i64, i64, i64, i64, i64] [i64] =
          hmacSha384CtSpec from rfl]
      dsimp only [hmacSha384CtSpec, ctSpecCond, vals, Arg.val]; rw [ite_eq_left hok]
      exact ⟨region tag 48 ⋆ R, sep_ac hm_sp,
        fun m1 hm1 => ⟨rfl, hm1, by simp [List.append_assoc]⟩⟩
    · rintro _ m1 _ ⟨rfl, hm1, rfl⟩; t_ct_unfold_raw
      refine ⟨fun h => absurd h (by decide), fun h => ?_⟩
      rw [h]
      refine wpGen_ct_call_has (fun (r, ()) m2 tr2 => (region tag 48 ⋆ region wk 48 ⋆ (region key
          klen.toNat ⋆ region msg mlen.toNat ⋆ region (wk + 48) hmacSha384WorkBytes ⋆ R)) m2 ∧
          tr2 = tr ++ [.call "hmac_sha384"] ++ hmacSha384Leak wk key klen msg mlen (wk + 48) ++
          [.branch false, .call "ct_eq48"] ++ ctEq48Leak tag wk) ?_ ?_
      · rw [show sha384CtEnv.call "ct_eq48" [i64, i64] [i64] = ctEq48CtSpec from rfl]
        dsimp only [ctEq48CtSpec, vals, Arg.val]
        exact ⟨region key klen.toNat ⋆ region msg mlen.toNat ⋆
          region (wk + 48) hmacSha384WorkBytes ⋆ R, sep_ac hm1,
          fun r m2 hm2 => ⟨hm2, by
            simp only [List.cons_append, List.nil_append, List.append_assoc]⟩⟩
      · rintro ⟨eqv, ⟨⟩⟩ m2 _ ⟨hm2, rfl⟩
        refine ctMemzero384_call wk 48#64 (n := 48) (by decide) (region tag 48 ⋆ region key
            klen.toNat ⋆ region msg mlen.toNat ⋆ region (wk + 48) hmacSha384WorkBytes ⋆ R)
            (sep_ac hm2) fun m3 hm3 => ?_
        t_ct_unfold_raw
        have hm3_m : (region tag 48 ⋆ region key klen.toNat ⋆ region msg mlen.toNat ⋆
            (region wk 48 ⋆ region (wk + BitVec.ofNat 64 48) hmacSha384WorkBytes) ⋆ R) m3 :=
          sep_ac hm3
        rw [← region_split (by decide)] at hm3_m
        dsimp only [hmacSha384VerifyLeak] at hQ; rw [ite_eq_left hok] at hQ
        simpa only [List.append_assoc] using hQ eqv m3 (sep_ac hm3_m)
  · rw [ite_eq_right hok] at hpre
    refine wpGen_ct_call_has (fun (r : Tup Val [i64]) m1 tr1 => r = (0#64, ()) ∧ m1 = m ∧ tr1 = tr
        ++ [.call "hmac_sha384"] ++ hmacSha384Leak wk key klen msg mlen (wk + 48)) ?_ ?_
    · rw [show sha384CtEnv.call "hmac_sha384" [i64, i64, i64, i64, i64, i64] [i64] =
          hmacSha384CtSpec from rfl]
      dsimp only [hmacSha384CtSpec, ctSpecCond, vals, Arg.val]; rw [ite_eq_right hok]
      exact ⟨rfl, rfl, by simp only [List.cons_append, List.nil_append, List.append_assoc]⟩
    · rintro _ m1 _ ⟨rfl, rfl, rfl⟩; t_ct_unfold_raw
      dsimp only [hmacSha384VerifyLeak] at hpre; rw [ite_eq_right hok] at hpre
      exact ⟨fun h => by
          rw [h, show (0 : BitVec 64) = 0#64 from rfl]
          simpa only [List.cons_append, List.nil_append, List.append_assoc] using hpre,
        fun h => False.elim (Bool.noConfusion
          (h.symm.trans (rfl : CmpOp.eq.evalBits (0#64) 0 = true)))⟩

public theorem hkdfExtractSha384_ct : ∀ xs m tr Q X, hkdfExtractSha384CtSpec xs m tr Q X →
    Func.wpGen ObsSem.ct sha384CtEnv hkdfExtractSha384Fn.body xs m tr Q X := by
  rintro ⟨prk, salt, slen, ikm, ilen, wk, ⟨⟩⟩ m tr Q X hpre
  dsimp only [Func.wpGen, hkdfExtractSha384Fn, hkdfExtractSha384Leak]
  dsimp only [hkdfExtractSha384CtSpec] at hpre
  by_cases hok : slen.toNat < maxMsgBytes ∧ ilen.toNat < maxMsgBytes
  · dsimp only [ctSpecCond] at hpre; rw [ite_eq_left hok] at hpre; rcases hpre with ⟨R, hm, hQ⟩
    refine wpGen_ct_call_has (fun (r : Tup Val [i64]) m1 tr1 => r = (1#64, ()) ∧ Q (1#64, ()) m1 tr1
        ∧ tr1 = tr ++ hkdfExtractSha384Leak prk salt slen ikm ilen wk) ?_ ?_
    · rw [show sha384CtEnv.call "hmac_sha384" [i64, i64, i64, i64, i64, i64] [i64] =
          hmacSha384CtSpec from rfl]
      dsimp only [hmacSha384CtSpec, ctSpecCond, vals, Arg.val]; rw [ite_eq_left hok]
      exact ⟨R, hm, fun m1 hm1 => ⟨rfl, List.append_assoc _ _ _ ▸ hQ m1 hm1, by
        simp [hkdfExtractSha384Leak, List.append_assoc]⟩⟩
    · rintro _ m1 _ ⟨rfl, hQ, rfl⟩; t_ct_unfold_raw; exact hQ
  · dsimp only [ctSpecCond] at hpre; rw [ite_eq_right hok] at hpre
    refine wpGen_ct_call_has (fun (r : Tup Val [i64]) m1 tr1 => r = (0#64, ()) ∧ Q (0#64, ()) m1 tr1
        ∧ tr1 = tr ++ hkdfExtractSha384Leak prk salt slen ikm ilen wk) ?_ ?_
    · rw [show sha384CtEnv.call "hmac_sha384" [i64, i64, i64, i64, i64, i64] [i64] =
          hmacSha384CtSpec from rfl]
      dsimp only [hmacSha384CtSpec, ctSpecCond, vals, Arg.val]; rw [ite_eq_right hok]
      exact ⟨rfl, List.append_assoc _ _ _ ▸ hpre,
        by simp [hkdfExtractSha384Leak, List.append_assoc]⟩
    · rintro _ m1 _ ⟨rfl, hQ, rfl⟩; t_ct_unfold_raw; exact hQ

public theorem hkdfExpandSha384_ct : ∀ xs m tr Q X, hkdfExpandSha384CtSpec xs m tr Q X →
    Func.wpGen ObsSem.ct sha384CtEnv hkdfExpandSha384Fn.body xs m tr Q X := by
  rintro ⟨outWs, okmLen, prk, prkLen, info, infoLen, ⟨⟩⟩ m tr Q X hpre
  dsimp only [Func.wpGen, hkdfExpandSha384Fn]; dsimp only [hkdfExpandSha384CtSpec] at hpre
  t_ct_unfold_raw; dsimp only [CmpOp.evalBits]
  rw [show (12240 : BitVec 64).ult okmLen = decide (12240 < okmLen.toNat) by
    simp [BitVec.ult, BitVec.toNat_ofNat],
    show prkLen.ult 48 = decide (prkLen.toNat < 48) by simp [BitVec.ult, BitVec.toNat_ofNat]]
  have hpu := bv64_ct_ule_maxMsg prkLen; have hiu := bv64_ct_ule_maxMsg infoLen
  dsimp only [CmpOp.evalBits] at hpu hiu
  refine ⟨fun hbad => ?_, fun hokm => ⟨fun hsh => ?_, fun hprk => ⟨fun hpb => ?_, fun hpl =>
      ⟨fun hib => ?_, fun hil => ?_⟩⟩⟩⟩
  · have hok12 : 12240 < okmLen.toNat := of_decide_eq_true hbad
    have hno : ¬ hkdfExpandValid384 okmLen prkLen infoLen :=
      fun h => absurd h.1 (by dsimp [hkdfMaxOkmBytes384]; omega)
    simpa [ctSpecCond, hno, hkdfExpandSha384Leak, hok12] using hpre
  · have hno : ¬ hkdfExpandValid384 okmLen prkLen infoLen :=
      fun h => absurd h.2.1 (by have := of_decide_eq_true hsh; omega)
    have hn12 : ¬ 12240 < okmLen.toNat := by have := of_decide_eq_false hokm; omega
    simpa [ctSpecCond, hno, hkdfExpandSha384Leak, hn12, of_decide_eq_true hsh] using hpre
  · have hno : ¬ hkdfExpandValid384 okmLen prkLen infoLen := fun h => hpu.1.mp hpb h.2.2.1
    have hn12 : ¬ 12240 < okmLen.toNat := by have := of_decide_eq_false hokm; omega
    have hn48 : ¬ prkLen.toNat < 48 := by have := of_decide_eq_false hprk; omega
    simpa [ctSpecCond, hno, hkdfExpandSha384Leak, hn12, hn48, hpu.1.mp hpb, hpb] using hpre
  · have hno : ¬ hkdfExpandValid384 okmLen prkLen infoLen := fun h => hiu.1.mp hib h.2.2.2
    have hn12 : ¬ 12240 < okmLen.toNat := by have := of_decide_eq_false hokm; omega
    have hn48 : ¬ prkLen.toNat < 48 := by have := of_decide_eq_false hprk; omega
    simpa [ctSpecCond, hno, hkdfExpandSha384Leak, hn12, hn48, hpu.2.mp hpl, hpl, hiu.1.mp hib, hib]
      using hpre
  · have hLle : okmLen.toNat ≤ hkdfMaxOkmBytes384 := by
      have := of_decide_eq_false hokm; dsimp [hkdfMaxOkmBytes384]; omega
    have hn12 : ¬ 12240 < okmLen.toNat := by dsimp [hkdfMaxOkmBytes384] at hLle; omega
    have hn48 : ¬ prkLen.toNat < 48 := by have := of_decide_eq_false hprk; omega
    have h48 : 48 ≤ prkLen.toNat := by omega
    have hvalid : hkdfExpandValid384 okmLen prkLen infoLen :=
      ⟨hLle, h48, hpu.2.mp hpl, hiu.2.mp hil⟩
    simp only [ctSpecCond, hvalid, ite_true] at hpre; rcases hpre with ⟨R, hm, hQ⟩
    let ws := outWs + okmLen
    by_cases hL0 : okmLen = 0#64
    · subst hL0
      simp only [BitVec.toNat_ofNat, Nat.zero_mod, Nat.zero_add] at hm hQ
      rw [hokm, hprk, hpl, hil, show decide ((0#64 : BitVec 64) = 0) = true from rfl]
      refine ⟨fun _ => ?_, fun h => Bool.noConfusion h⟩
      rw [BitVec.add_zero]
      refine ctMemzero384_arg_call outWs 1360#64 (n := hkdfExpandWorkBytes384) (by decide)
        (region prk prkLen.toNat ⋆ region info infoLen.toNat ⋆ R) ?_ (sep_ac hm)
        fun m1 hm1 => ?_
      · rfl
      · t_ct_unfold_raw; dsimp only [hkdfExpandSha384Leak] at hQ
        rw [ite_eq_right hn12, ite_eq_right hn48, ite_eq_right (fun hn => hn (hpu.2.mp hpl)),
          ite_eq_right (fun hn => hn (hiu.2.mp hil)), ite_eq_left rfl, BitVec.add_zero] at hQ
        rw [show (1 : BitVec 64) = 1#64 from rfl]
        simpa only [List.cons_append, List.nil_append, List.append_assoc] using hQ m1 (sep_ac hm1)
    · have hbL0 : decide (okmLen = (0 : BitVec 64)) = false := decide_eq_false hL0
      have hLpos : 0 < okmLen.toNat := by
        have : okmLen.toNat ≠ 0 := fun hz => hL0 (BitVec.eq_of_toNat_eq (by simpa using hz)); omega
      rw [hokm, hprk, hpl, hil, hbL0]; refine ⟨fun h => Bool.noConfusion h, fun _ => ?_⟩
      let L := okmLen.toNat; let nBlocks := (L + 47) / 48
      have hnPos : 0 < nBlocks := by dsimp [nBlocks]; omega
      have hsp := region_split (a := outWs) (n1 := L) (n2 := hkdfExpandWorkBytes384)
        (by dsimp [L, hkdfMaxOkmBytes384, hkdfExpandWorkBytes384] at *; omega)
      rw [BitVec.ofNat_toNat, BitVec.setWidth_eq] at hsp
      have hm_sp := hm; rw [hsp, Detail.split_work1360 ws] at hm_sp
      let trBase :=
        tr ++ [.branch false, .branch false, .branch false, .branch false, .branch false]
      refine ctInitK_call ws (region outWs L ⋆ region (ws + 640) 320 ⋆ region (ws + 960) 128 ⋆
          region (ws + 1088) 128 ⋆ region (ws + 1216) 48 ⋆ region (ws + 1264) 48 ⋆
          region (ws + 1312) 1 ⋆ region (ws + 1313) 47 ⋆ region prk prkLen.toNat ⋆
          region info infoLen.toNat ⋆ R)
        (by simp only [sep_assoc] at hm_sp ⊢; exact s0 _ hm_sp) fun m1 hm1 => ?_
      refine wpGen_ct_call_has (fun _ m2 tr2 => (region outWs L ⋆ region ws 640 ⋆ region (ws + 640)
          320 ⋆ region (ws + 960) 128 ⋆ region (ws + 1088) 128 ⋆ region (ws + 1216) 48 ⋆
          region (ws + 1264) 48 ⋆ region (ws + 1312) 1 ⋆ region (ws + 1313) 47 ⋆
          region prk prkLen.toNat ⋆ region info infoLen.toNat ⋆ R) m2 ∧ tr2 = trBase ++
          [.call "sha512_init_k"] ++ sha512InitKLeak ws ++ [.call "hmac_norm_key384"] ++
          hmacNormKey384Leak (ws + 960) prk prkLen ws (ws + 640)) ?_ ?_
      · rw [show sha384CtEnv.call "hmac_norm_key384" [i64, i64, i64, i64, i64] [] =
            hmacNormKey384CtSpec from rfl]
        dsimp only [hmacNormKey384CtSpec, ctSpec, vals, Arg.val]; dsimp only [ws] at hm1 ⊢
        refine ⟨hvalid.2.2.1, region outWs L ⋆ region (ws + 1088) 128 ⋆ region (ws + 1216) 48 ⋆
          region (ws + 1264) 48 ⋆ region (ws + 1312) 1 ⋆ region (ws + 1313) 47 ⋆
          region info infoLen.toNat ⋆ R, (by
            dsimp only [ws]; simp only [sep_assoc] at hm1 ⊢
            have a1 := s0 _ (s1 _ (s2 _ hm1))
            have a2 := s1 _ (s2 _ (s3 _ (s4 _ (s5 _ (s6 _ (s7 _ (s8 _ a1)))))))
            exact s3 _ a2),
          fun m2 hm2 => ⟨(by
            dsimp only [ws] at hm2 ⊢; simp only [sep_assoc] at hm2 ⊢
            have b1 := s0 _ (s1 _ (s2 _ (s3 _ hm2)))
            have b2 := s3 _ (s2 _ (s1 _ b1))
            exact s8 _ (s7 _ (s6 _ (s5 _ (s4 _ (s3 _ (s2 _ (s1 _ b2)))))))), by
              dsimp only [trBase]
              simp only [List.cons_append, List.nil_append, List.append_assoc]⟩⟩
      · rintro ⟨⟩ m2 _ ⟨hm2, rfl⟩
        let trL0 := trBase ++ [.call "sha512_init_k"] ++ sha512InitKLeak ws ++
          [.call "hmac_norm_key384"] ++ hmacNormKey384Leak (ws + 960) prk prkLen ws (ws + 640)
        let InvReg := (region outWs L ⋆ region ws 640 ⋆ region (ws + 640) 320 ⋆ region (ws + 960)
          128 ⋆ region (ws + 1088) 128 ⋆ region (ws + 1216) 48 ⋆ region (ws + 1264) 48 ⋆
          region (ws + 1312) 1 ⋆ region (ws + 1313) 47 ⋆ region prk prkLen.toNat ⋆
          region info infoLen.toNat ⋆ R)
        let bodyFn := hkdfExpandStepLeak outWs okmLen info infoLen
        refine wpGen_ct_loop_break_group (fun () mEnd trEnd => InvReg mEnd ∧ trEnd = trL0 ++
            doWhileLeak 0 nBlocks bodyFn) (fun n (idx, written, plen, ()) mL trL => 1 ≤ n ∧
            n ≤ nBlocks ∧ idx = BitVec.ofNat 64 (nBlocks - n) ∧ written = BitVec.ofNat 64 (48 *
            (nBlocks - n)) ∧ plen = BitVec.ofNat 64 (if nBlocks - n = 0 then 0 else 48) ∧ InvReg mL
            ∧ trL = trL0 ++ iterLeak 0 (nBlocks - n) fun j => bodyFn j ++ [.branch (decide (j + 1 <
            nBlocks))]) (fun _ () mEnd trEnd ⟨hmE, htrE⟩ => by
          dsimp only [Blocks.get_here]
          have hmE' : (region ws hkdfExpandWorkBytes384 ⋆ region outWs L ⋆ region prk prkLen.toNat ⋆
              region info infoLen.toNat ⋆ R) mEnd := by
            dsimp only [InvReg] at hmE; simp only [sep_assoc] at hmE
            rw [Detail.split_work1360 ws]; simp only [sep_assoc]
            exact s7 _ (s6 _ (s5 _ (s4 _ (s3 _ (s2 _ (s1 _ (s0 _ hmE)))))))
          refine ctMemzero384_arg_call ws 1360#64 (n := hkdfExpandWorkBytes384) (by decide)
              (region outWs L ⋆ region prk prkLen.toNat ⋆ region info infoLen.toNat ⋆ R) ?_
              (by simp only [sep_assoc] at hmE' ⊢; exact hmE') fun mF hmF => ?_
          · rfl
          · t_ct_unfold_raw; rw [htrE]
            dsimp only [hkdfExpandSha384Leak] at hQ
            rw [ite_eq_right hn12, ite_eq_right hn48, ite_eq_right (fun hn => hn (hpu.2.mp hpl)),
              ite_eq_right (fun hn => hn (hiu.2.mp hil)), ite_eq_right hL0] at hQ
            rw [show (1 : BitVec 64) = 1#64 from rfl]; dsimp only [ws] at hQ ⊢
            simpa only [trL0, trBase, bodyFn, nBlocks, L, ws, List.cons_append, List.nil_append,
              List.append_assoc] using hQ mF (by
                simp only [sep_assoc] at hmF; rw [hsp]; simp only [sep_assoc]; exact s0 _ hmF))
          ?_ (fun B Loop _ hL => by
            t_ct_unfold_raw; exact hL nBlocks (0#64, 0#64, 0#64, ()) m2 _ ⟨hnPos, Nat.le_refl _,
              by rw [Nat.sub_self], by rw [Nat.sub_self, Nat.mul_zero],
              by rw [Nat.sub_self]; rfl, hm2, by
                rw [Nat.sub_self]; dsimp only [trL0, iterLeak]
                simp only [List.append_nil, List.cons_append, List.nil_append, List.append_assoc]⟩)
        rintro B Loop n ⟨idx, written, plen, ⟨⟩⟩ mL trL hB hLoop ⟨hn1, hnLe, rfl, rfl, rfl, hmL,
          htrL⟩
        dsimp only [Blocks.get_here]; t_ct_unfold_raw; let i := nBlocks - n
        have hiLt : i < nBlocks := by omega
        have h48i : 48 * i < L := by dsimp [nBlocks] at hiLt; omega
        let Rtail := region (ws + 1313) 47 ⋆ region prk prkLen.toNat ⋆ R
        have hmL0 : (region outWs L ⋆ region ws 640 ⋆ region (ws + 640) 320 ⋆
            region (ws + 960) 128 ⋆ region (ws + 1088) 128 ⋆ region (ws + 1216) 48 ⋆
            region (ws + 1264) 48 ⋆ region (ws + 1312) 1 ⋆ region info infoLen.toNat ⋆
            Rtail) mL := by
          dsimp only [InvReg] at hmL; dsimp only [Rtail]; simp only [sep_assoc] at hmL ⊢
          exact s8 _ (s9 _ hmL)
        simp only [sep_assoc] at hmL0
        have hst80 := store_reg_u8 (BitVec.setWidth 8 (BitVec.ofNat 64 i + 1)) (a := ws + 1312)
          (len := 1) (i := 0) (R := region outWs L ⋆ region ws 640 ⋆ region (ws + 640) 320 ⋆
            region (ws + 960) 128 ⋆ region (ws + 1088) 128 ⋆ region (ws + 1216) 48 ⋆
            region (ws + 1264) 48 ⋆ region info infoLen.toNat ⋆ Rtail) (by decide) (by decide)
          (by simp only [sep_assoc]; exact s0 _ (s1 _ (s2 _ (s3 _ (s4 _ (s5 _ (s6 _ hmL0)))))))
        rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at hst80
        have hst80_r := hst80.2; simp only [sep_assoc] at hst80_r
        refine ⟨hst80.1, ?_⟩
        refine ctXorPad128_call (ws + 1088) (ws + 960) ipadWord64 (region (ws + 1312) 1 ⋆
            region outWs L ⋆ region ws 640 ⋆ region (ws + 640) 320 ⋆ region (ws + 1216) 48 ⋆
            region (ws + 1264) 48 ⋆ region info infoLen.toNat ⋆ Rtail)
          (by simp only [sep_assoc]
              exact s1 _ (s2 _ (s3 _ (s4 _ (s0 _ (s1 _ (s2 _ (s3 _ (s4 _ hst80_r)))))))))
          fun m3 hm3 => ?_
        have hspCtx := region_split (a := ws + 640) (n1 := 64) (n2 := 256) (by decide)
        rw [show 64 + 256 = 320 by decide] at hspCtx; have hm3' := hm3; rw [hspCtx] at hm3'
        simp only [sep_assoc] at hm3'
        refine ctInitIv384_call (ws + 640) (region (ws + 1088) 128 ⋆ region (ws + 960) 128 ⋆
            region (ws + 1312) 1 ⋆ region outWs L ⋆ region ws 640 ⋆
            region (ws + 640 + BitVec.ofNat 64 64) 256 ⋆ region (ws + 1216) 48 ⋆
            region (ws + 1264) 48 ⋆ region info infoLen.toNat ⋆ Rtail)
          (by simp only [sep_assoc]; exact s0 _ (s1 _ (s2 _ (s3 _ (s4 _ hm3'))))) fun m4 hm4 => ?_
        simp only [sep_assoc] at hm4
        have hm4_c := sep_region_merge (a := ws + 640) (n1 := 64) (n2 := 256)
          (R := region (ws + 1088) 128 ⋆ region (ws + 960) 128 ⋆ region (ws + 1312) 1 ⋆
            region outWs L ⋆ region ws 640 ⋆ region (ws + 1216) 48 ⋆ region (ws + 1264) 48 ⋆
            region info infoLen.toNat ⋆ Rtail) (by decide)
          (by simp only [sep_assoc]; exact s1 _ (s2 _ (s3 _ (s4 _ (s5 _ hm4)))))
        rw [show (64 + 256 : Nat) = 320 from rfl] at hm4_c; simp only [sep_assoc] at hm4_c
        let plBv := BitVec.ofNat 64 (if i = 0 then 0 else 48)
        refine ctCtxUpdate384_call (ws + 640) (.imm 0) (ws + 1088) (.imm 128) ws
          (total := 0#64) (len := 128#64) rfl rfl (slen := 128) (by decide) (by decide)
          (region (ws + 960) 128 ⋆ region (ws + 1312) 1 ⋆ region outWs L ⋆
            region (ws + 1216) 48 ⋆ region (ws + 1264) 48 ⋆ region info infoLen.toNat ⋆ Rtail)
          (by simp only [sep_assoc]; exact s2 _ (s3 _ (s4 _ hm4_c))) fun m5 hm5 =>
          ctCtxUpdate384_call (ws + 640) (.var (0#64 + 128#64)) (ws + 1216) (.var plBv) ws rfl rfl
            (slen := 48) (by dsimp [plBv]; split <;> decide) (by decide)
            (region (ws + 1088) 128 ⋆ region (ws + 960) 128 ⋆ region (ws + 1312) 1 ⋆
              region outWs L ⋆ region (ws + 1264) 48 ⋆ region info infoLen.toNat ⋆ Rtail)
            (by simp only [sep_assoc] at hm5 ⊢
                exact s2 _ (s1 _ (s2 _ (s3 _ (s4 _ (s5 _ hm5)))))) fun m6 hm6 =>
          ctCtxUpdate384_call (ws + 640) (.var (0#64 + 128#64 + plBv)) info (.var infoLen) ws
            rfl rfl (slen := infoLen.toNat) (Nat.le_refl _) (Nat.le_of_lt infoLen.isLt)
            (region (ws + 1216) 48 ⋆ region (ws + 1088) 128 ⋆ region (ws + 960) 128 ⋆
              region (ws + 1312) 1 ⋆ region outWs L ⋆ region (ws + 1264) 48 ⋆ Rtail)
            (by simp only [sep_assoc] at hm6 ⊢
                exact s2 _ (s1 _ (s2 _ (s3 _ (s4 _ (s5 _ (s6 _ (s7 _ hm6)))))))) fun m7 hm7 =>
          ctCtxUpdate384_call (ws + 640) (.var (0#64 + 128#64 + plBv + infoLen)) (ws + 1312)
            (.imm 1) ws rfl (len := 1#64) rfl (slen := 1) (by decide) (by decide)
            (region info infoLen.toNat ⋆ region (ws + 1216) 48 ⋆ region (ws + 1088) 128 ⋆
              region (ws + 960) 128 ⋆ region outWs L ⋆ region (ws + 1264) 48 ⋆ Rtail)
            (by simp only [sep_assoc] at hm7 ⊢
                exact s2 _ (s1 _ (s2 _ (s3 _ (s4 _ (s5 _ hm7)))))) fun m8 hm8 =>
          ctSpec_call (P := region (ws + 1264) 48 ⋆ region (ws + 640) 320 ⋆ region ws 640)
            (R := region (ws + 1312) 1 ⋆ region info infoLen.toNat ⋆ region (ws + 1216) 48 ⋆
              region (ws + 1088) 128 ⋆ region (ws + 960) 128 ⋆ region outWs L ⋆ Rtail)
            (l := sha384CtxFinalLeak (ws + 1264) (ws + 640) (0#64 + 128#64 + plBv + infoLen + 1#64)
              ws) (fun _ _ h => h)
            (by simp only [sep_assoc] at hm8 ⊢
                exact s2 _ (s0 _ (s1 _ (s2 _ (s3 _ (s4 _ (s5 _ (s6 _ (s7 _ hm8)))))))))
            fun m9 hm9 =>
          ctXorPad128_call (ws + 1088) (ws + 960) opadWord64 (region (ws + 1264) 48 ⋆
              region (ws + 640) 320 ⋆ region ws 640 ⋆ region (ws + 1312) 1 ⋆
              region info infoLen.toNat ⋆ region (ws + 1216) 48 ⋆ region outWs L ⋆ Rtail)
            (by simp only [sep_assoc] at hm9 ⊢
                exact s1 _ (s2 _ (s3 _ (s4 _ (s5 _ (s6 _ (s0 _ (s1 _ (s2 _ (s3 _ (s4 _ (s5 _
                  hm9))))))))))))
            fun m10 hm10 =>
          ctSpec_call (P := region (ws + 1216) 48 ⋆ region (ws + 1088) 128 ⋆ region (ws + 1264) 48
              ⋆ region ws 640 ⋆ region (ws + 640) 320)
            (R := region (ws + 960) 128 ⋆ region (ws + 1312) 1 ⋆ region info infoLen.toNat ⋆
              region outWs L ⋆ Rtail)
            (l := hmacOuterHash384Leak (ws + 1216) (ws + 1088) (ws + 1264) ws (ws + 640))
            (fun _ _ h => h)
            (by simp only [sep_assoc] at hm10 ⊢
                exact s4 _ (s3 _ (s4 _ (s2 _ (s0 _ (s1 _ (s2 _ (s3 _ (s4 _ (s5 _ (s6 _
                  hm10)))))))))))
            fun m11 hm11 => by
          t_ct_unfold_raw; let takeLen := min 48 (L - 48 * i)
          have hremBv : okmLen - BitVec.ofNat 64 (48 * i) = BitVec.ofNat 64 (L - 48 * i) := by
            rw [show okmLen = BitVec.ofNat 64 L from BitVec.eq_of_toNat_eq (by simp [L]),
              bv64_sub_nat L (48 * i) (by omega) (by omega)]
          have htakeBv : ∀ d, @ite (BitVec 64) (CmpOp.ult.evalBits (okmLen - BitVec.ofNat 64
              (48 * i)) 48 = true) d (okmLen - BitVec.ofNat 64 (48 * i)) 48 =
              BitVec.ofNat 64 takeLen := fun d => by
            have hrem2 := hremBv
            simp only [hrem2]
            rw [show CmpOp.ult.evalBits (BitVec.ofNat 64 (L - 48 * i)) 48 =
                decide (L - 48 * i < 48) from by
              simp [CmpOp.evalBits, BitVec.ult, BitVec.toNat_ofNat,
                Nat.mod_eq_of_lt (by omega : L - 48 * i < 2 ^ 64)]]
            by_cases hp : L - 48 * i < 48
            · rw [ite_eq_left (by simp [hp])]
              dsimp [takeLen]; rw [Nat.min_eq_right (Nat.le_of_lt hp)]
            · rw [ite_eq_right (by simp [hp])]
              dsimp [takeLen]; rw [Nat.min_eq_left (by omega : 48 ≤ L - 48 * i)]
          erw [htakeBv]
          have hspOut := region_split (a := outWs) (n1 := 48 * i) (n2 := L - 48 * i) (by omega)
          have hspTk := region_split (a := outWs + BitVec.ofNat 64 (48 * i)) (n1 := takeLen)
            (n2 := L - 48 * i - takeLen) (by dsimp [takeLen]; omega)
          rw [show 48 * i + (L - 48 * i) = L by omega] at hspOut
          rw [show takeLen + (L - 48 * i - takeLen) = L - 48 * i by dsimp [takeLen]; omega] at hspTk
          simp only [sep_assoc] at hm11
          have hm11' := s0 _ (s1 _ (s2 _ (s3 _ (s4 _ (s5 _ (s6 _ (s7 _ hm11)))))))
          rw [hspOut, hspTk] at hm11'; simp only [sep_assoc] at hm11'
          refine ctCopyBytes384_call (outWs + BitVec.ofNat 64 (48 * i)) (ws + 1216)
            (BitVec.ofNat 64 takeLen) (dlen := takeLen) (slen := 48)
            (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by dsimp [takeLen]; omega)]
                exact Nat.le_refl _)
            (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by dsimp [takeLen]; omega)]
                dsimp [takeLen]; omega) (by dsimp [takeLen]; omega) (by decide)
            (region outWs (48 * i) ⋆ region (outWs + BitVec.ofNat 64 (48 * i) + BitVec.ofNat 64
              takeLen) (L - 48 * i - takeLen) ⋆ region (ws + 1088) 128 ⋆ region (ws + 1264) 48 ⋆
              region ws 640 ⋆ region (ws + 640) 320 ⋆ region (ws + 960) 128 ⋆
              region (ws + 1312) 1 ⋆ region info infoLen.toNat ⋆ Rtail)
            (by simp only [sep_assoc]; exact s1 _ (s2 _ (s0 _ hm11'))) fun m12 hm12 => ?_
          t_ct_unfold_raw; simp only [sep_assoc] at hm12
          have hm12_m : InvReg m12 := by
            have hm12a := s0 _ (s2 _ (s1 _ hm12))
            rw [← sep_assoc (region (outWs + BitVec.ofNat 64 (48 * i)) takeLen), ← hspTk,
              ← sep_assoc (region outWs (48 * i)), ← hspOut] at hm12a
            have hm12b := s4 _ (s3 _ (s4 _ (s5 _ (s2 _ (s3 _ (s4 _ (s1 _ (s2 _ (s3 _ hm12a)))))))))
            dsimp only [InvReg]; dsimp only [Rtail] at hm12b
            simp only [sep_assoc] at hm12b ⊢; exact s9 _ (s8 _ hm12b)
          rw [bv64_add_nat (48 * i) takeLen (by dsimp [takeLen]; omega),
            show BitVec.ofNat 64 i + 1 = BitVec.ofNat 64 (i + 1) from (BitVec.ofNat_add i 1).symm,
            show CmpOp.ult.evalBits (BitVec.ofNat 64 (48 * i + takeLen)) okmLen =
              decide (48 * i + takeLen < L) from by
                dsimp only [CmpOp.evalBits, BitVec.ult, L]
                rw [BitVec.toNat_ofNat,
                  Nat.mod_eq_of_lt (by dsimp [takeLen] at *; have := okmLen.isLt; omega)]]
          have hplEq : plBv = (if i = 0 then 0#64 else 48#64) := by
            dsimp [plBv]; split <;> rfl
          have h0add : (0#64 + 128#64 : BitVec 64) = 128#64 := BitVec.zero_add _
          have hbodyEq :
              ([LeakEvent.store i8 (outWs + okmLen + 1312)] ++
                [LeakEvent.call "sha384_xor_pad128"] ++
                sha384XorPad128Leak (outWs + okmLen + 1088) (outWs + okmLen + 960) ++
                [LeakEvent.call "sha384_init_iv"] ++ sha384InitIvLeak (outWs + okmLen + 640) ++
                [LeakEvent.call "sha384_ctx_update"] ++ sha384CtxUpdateLeak (outWs + okmLen + 640)
                  0#64 (outWs + okmLen + 1088) 128#64 (outWs + okmLen) ++
                [LeakEvent.call "sha384_ctx_update"] ++ sha384CtxUpdateLeak (outWs + okmLen + 640)
                  128#64 (outWs + okmLen + 1216) (if i = 0 then 0#64 else 48#64) (outWs + okmLen)
                  ++ [LeakEvent.call "sha384_ctx_update"] ++ sha384CtxUpdateLeak (outWs + okmLen +
                    640) (128#64 + if i = 0 then 0#64 else 48#64) info infoLen (outWs + okmLen) ++
                [LeakEvent.call "sha384_ctx_update"] ++ sha384CtxUpdateLeak (outWs + okmLen + 640)
                  (128#64 + (if i = 0 then 0#64 else 48#64) + infoLen) (outWs + okmLen + 1312)
                  1#64 (outWs + okmLen) ++ [LeakEvent.call "sha384_ctx_final"] ++
                sha384CtxFinalLeak (outWs + okmLen + 1264) (outWs + okmLen + 640)
                  (128#64 + (if i = 0 then 0#64 else 48#64) + infoLen + 1#64) (outWs + okmLen) ++
                [LeakEvent.call "sha384_xor_pad128"] ++
                sha384XorPad128Leak (outWs + okmLen + 1088) (outWs + okmLen + 960) ++
                [LeakEvent.call "hmac_outer_hash384"] ++
                hmacOuterHash384Leak (outWs + okmLen + 1216) (outWs + okmLen + 1088)
                  (outWs + okmLen + 1264) (outWs + okmLen) (outWs + okmLen + 640) ++
                [LeakEvent.call "sha384_copy_bytes"] ++
                sha384CopyBytesLeak (outWs + BitVec.ofNat 64 (48 * i)) (outWs + okmLen + 1216)
                  (BitVec.ofNat 64 takeLen)) = bodyFn i := by
            dsimp only [bodyFn, hkdfExpandStepLeak, ws, takeLen, L]
            simp only [List.cons_append, List.nil_append, List.append_assoc]
          simp only [List.cons_append, List.nil_append, List.append_assoc] at hbodyEq
          refine ⟨fun hmore => ?_, fun hdone => ?_⟩
          · have hmLt := of_decide_eq_true hmore
            have htk48 : takeLen = 48 := by dsimp [takeLen] at *; omega
            have hi1 : i + 1 < nBlocks := by rw [htk48] at hmLt; dsimp [nBlocks]; omega
            have hsub : nBlocks - (nBlocks - (i + 1)) = i + 1 := by omega
            refine hLoop (nBlocks - (i + 1)) _ m12 _ (by omega) ⟨by omega, by omega,
              by rw [hsub], by rw [hsub, show 48 * (i + 1) = 48 * i + takeLen by rw [htk48]; omega],
              by rw [hsub, ite_eq_right (show i + 1 ≠ 0 by omega)]; rfl, hm12_m, ?_⟩
            rw [hsub, htrL, hmore, hplEq, h0add]; dsimp only [ws]
            simp only [List.cons_append, List.nil_append, List.append_assoc]
            have hstep := doWhileLeak_step trL0 0 i nBlocks bodyFn hi1
            simp only [Nat.zero_add, List.append_assoc] at hstep
            rw [← hstep, ← hbodyEq, show nBlocks - n = i from rfl]
            simp only [List.cons_append, List.append_assoc]
          · have hmGe := of_decide_eq_false hdone
            have hiEnd : i + 1 = nBlocks := by dsimp [nBlocks, takeLen] at *; omega
            refine hB () m12 _ ⟨hm12_m, ?_⟩
            rw [htrL, hdone, hplEq, h0add]; dsimp only [ws]
            simp only [List.cons_append, List.nil_append, List.append_assoc]
            have hlast := doWhileLeak_last trL0 0 i nBlocks bodyFn hiEnd
            simp only [Nat.zero_add, List.append_assoc] at hlast
            rw [← hlast, ← hbodyEq, show nBlocks - n = i from rfl]
            simp only [List.cons_append, List.append_assoc]

/-! ## 5. `Func.IsCT`, 2-Run Noninterference, & Conjoined Functional + CT Theorems -/

public abbrev sha384HashCtPre (out msg mlen work : BitVec 64) (m : Mem 64) : Prop :=
  if mlen.toNat < maxMsgBytes then ∃ R, (region out 48 ⋆ region msg mlen.toNat ⋆
    region work sha384HashWorkBytes ⋆ R) m else True

public abbrev hmacSha384CtPre (out key klen msg mlen work : BitVec 64) (m : Mem 64) : Prop :=
  if klen.toNat < maxMsgBytes ∧ mlen.toNat < maxMsgBytes then ∃ R, (region out 48 ⋆
    region key klen.toNat ⋆ region msg mlen.toNat ⋆ region work hmacSha384WorkBytes ⋆ R) m else True

public abbrev hmacSha384VerifyCtPre (tag key klen msg mlen work : BitVec 64) (m : Mem 64) : Prop :=
  if klen.toNat < maxMsgBytes ∧ mlen.toNat < maxMsgBytes then ∃ R, (region tag 48 ⋆
    region key klen.toNat ⋆ region msg mlen.toNat ⋆ region work hmacSha384VerifyWorkBytes ⋆ R) m
  else True

public abbrev hkdfExpandSha384CtPre (outWs okmLen prk prkLen info infoLen : BitVec 64)
    (m : Mem 64) : Prop :=
  if hkdfExpandValid384 okmLen prkLen infoLen then ∃ R, (region outWs (okmLen.toNat +
    hkdfExpandWorkBytes384) ⋆ region prk prkLen.toNat ⋆ region info infoLen.toNat ⋆ R) m else True

private theorem isCT_of_cond_ct {as : List Ty} {body : Func as [i64]} {P : Type}
    {arg : P → Mem 64 → Tup Val as} {cond : P → Prop} [∀ p, Decidable (cond p)]
    {reg : P → Mem 64 → Prop} {leak : P → LeakTrace} (hct : ∀ p m tr₀ Q, ctSpecCond (cond p)
      (reg p) (leak p) Q m tr₀ → Func.wpGen ObsSem.ct sha384CtEnv body (arg p m) m tr₀ Q
      (fun _ _ _ _ _ => False)) : Func.IsCT sha384CtEnv body arg (fun _ m => m) (fun p m => if
      cond p then ∃ R, (reg p ⋆ R) m else True) leak := by
  intro p m tr₀ hval; apply hct p m tr₀; dsimp only [ctSpecCond]; split
  · next hok => simp only [hok] at hval; rcases hval with ⟨R, hm⟩; exact ⟨R, hm, fun _ _ => rfl⟩
  · exact rfl

public theorem sha384Hash_isCT : Func.IsCT sha384CtEnv sha384HashFn.body (fun (p : BitVec 64 ×
      BitVec 64 × BitVec 64 × BitVec 64) _ => (p.1, p.2.1, p.2.2.1, p.2.2.2, ())) (fun _ m => m)
    (fun p m => sha384HashCtPre p.1 p.2.1 p.2.2.1 p.2.2.2 m)
    (fun p => sha384HashLeak p.1 p.2.1 p.2.2.1 p.2.2.2) :=
  isCT_of_cond_ct fun _ m tr₀ Q h => sha384Hash_ct _ m tr₀ Q _ h

public theorem hmacSha384_isCT : Func.IsCT sha384CtEnv hmacSha384Fn.body (fun (p : BitVec 64 ×
      BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64) _ => (p.1, p.2.1, p.2.2.1,
      p.2.2.2.1, p.2.2.2.2.1, p.2.2.2.2.2, ())) (fun _ m => m) (fun p m => hmacSha384CtPre p.1 p.2.1
      p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2 m)
    (fun p => hmacSha384Leak p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2) :=
  isCT_of_cond_ct fun _ m tr₀ Q h => hmacSha384_ct _ m tr₀ Q _ h

public theorem hmacSha384Verify_isCT : Func.IsCT sha384CtEnv hmacSha384VerifyFn.body (fun (p :
      BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64) _ => (p.1, p.2.1,
      p.2.2.1, p.2.2.2.1, p.2.2.2.2.1, p.2.2.2.2.2, ())) (fun _ m => m)
    (fun p m => hmacSha384VerifyCtPre p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2 m)
    (fun p => hmacSha384VerifyLeak p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2) := by
  intro p m tr₀ hval; apply hmacSha384Verify_ct _ m tr₀; dsimp only [hmacSha384VerifyCtSpec]
  dsimp only [hmacSha384VerifyCtPre] at hval; split
  · next hok => rw [ite_eq_left hok] at hval; rcases hval with ⟨R, hm⟩
                exact ⟨R, hm, fun _ _ _ => rfl⟩
  · exact rfl

public theorem hkdfExtractSha384_isCT : Func.IsCT sha384CtEnv hkdfExtractSha384Fn.body (fun (p :
      BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64) _ => (p.1, p.2.1,
      p.2.2.1, p.2.2.2.1, p.2.2.2.2.1, p.2.2.2.2.2, ())) (fun _ m => m) (fun p m => hmacSha384CtPre
      p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2 m)
    (fun p => hkdfExtractSha384Leak p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2) :=
  isCT_of_cond_ct fun _ m tr₀ Q h => hkdfExtractSha384_ct _ m tr₀ Q _ h

public theorem hkdfExpandSha384_isCT : Func.IsCT sha384CtEnv hkdfExpandSha384Fn.body (fun (p :
      BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64) _ => (p.1, p.2.1,
      p.2.2.1, p.2.2.2.1, p.2.2.2.2.1, p.2.2.2.2.2, ())) (fun _ m => m)
    (fun p m => hkdfExpandSha384CtPre p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2 m)
    (fun p => hkdfExpandSha384Leak p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2) :=
  isCT_of_cond_ct fun _ m tr₀ Q h => hkdfExpandSha384_ct _ m tr₀ Q _ h

public theorem sha384Hash_noninterference {out msg mlen wk : BitVec 64} {m₁ m₂ : Mem 64}
    (h1 : sha384HashCtPre out msg mlen wk m₁) (h2 : sha384HashCtPre out msg mlen wk m₂) :
    ∃ L, Func.wpGen ObsSem.ct sha384CtEnv sha384HashFn.body (out, msg, mlen, wk, ()) m₁ []
        (fun _ _ tr => tr = L) (fun _ _ _ _ _ => False) ∧
      Func.wpGen ObsSem.ct sha384CtEnv sha384HashFn.body (out, msg, mlen, wk, ()) m₂ []
        (fun _ _ tr => tr = L) (fun _ _ _ _ _ => False) :=
  Func.ct_noninterference sha384Hash_isCT (pub := (out, msg, mlen, wk)) h1 h2

public theorem hmacSha384_noninterference {out key klen msg mlen wk : BitVec 64} {m₁ m₂ : Mem 64}
    (h1 : hmacSha384CtPre out key klen msg mlen wk m₁)
    (h2 : hmacSha384CtPre out key klen msg mlen wk m₂) :
    ∃ L, Func.wpGen ObsSem.ct sha384CtEnv hmacSha384Fn.body (out, key, klen, msg, mlen, wk, ()) m₁
        [] (fun _ _ tr => tr = L) (fun _ _ _ _ _ => False) ∧
      Func.wpGen ObsSem.ct sha384CtEnv hmacSha384Fn.body (out, key, klen, msg, mlen, wk, ()) m₂
        [] (fun _ _ tr => tr = L) (fun _ _ _ _ _ => False) :=
  Func.ct_noninterference hmacSha384_isCT (pub := (out, key, klen, msg, mlen, wk)) h1 h2

public theorem hmacSha384Verify_noninterference {tag key klen msg mlen wk : BitVec 64}
    {m₁ m₂ : Mem 64} (h1 : hmacSha384VerifyCtPre tag key klen msg mlen wk m₁)
    (h2 : hmacSha384VerifyCtPre tag key klen msg mlen wk m₂) :
    ∃ L, Func.wpGen ObsSem.ct sha384CtEnv hmacSha384VerifyFn.body (tag, key, klen, msg, mlen, wk,
        ()) m₁ [] (fun _ _ tr => tr = L) (fun _ _ _ _ _ => False) ∧
      Func.wpGen ObsSem.ct sha384CtEnv hmacSha384VerifyFn.body (tag, key, klen, msg, mlen, wk,
        ()) m₂ [] (fun _ _ tr => tr = L) (fun _ _ _ _ _ => False) :=
  Func.ct_noninterference hmacSha384Verify_isCT (pub := (tag, key, klen, msg, mlen, wk)) h1 h2

public theorem hkdfExtractSha384_noninterference {prk salt slen ikm ilen wk : BitVec 64}
    {m₁ m₂ : Mem 64} (h1 : hmacSha384CtPre prk salt slen ikm ilen wk m₁)
    (h2 : hmacSha384CtPre prk salt slen ikm ilen wk m₂) :
    ∃ L, Func.wpGen ObsSem.ct sha384CtEnv hkdfExtractSha384Fn.body (prk, salt, slen, ikm, ilen, wk,
        ()) m₁ [] (fun _ _ tr => tr = L) (fun _ _ _ _ _ => False) ∧
      Func.wpGen ObsSem.ct sha384CtEnv hkdfExtractSha384Fn.body (prk, salt, slen, ikm, ilen, wk,
        ()) m₂ [] (fun _ _ tr => tr = L) (fun _ _ _ _ _ => False) :=
  Func.ct_noninterference hkdfExtractSha384_isCT (pub := (prk, salt, slen, ikm, ilen, wk)) h1 h2

public theorem hkdfExpandSha384_noninterference {outWs okmLen prk prkLen info infoLen : BitVec 64}
    {m₁ m₂ : Mem 64} (h1 : hkdfExpandSha384CtPre outWs okmLen prk prkLen info infoLen m₁)
    (h2 : hkdfExpandSha384CtPre outWs okmLen prk prkLen info infoLen m₂) :
    ∃ L, Func.wpGen ObsSem.ct sha384CtEnv hkdfExpandSha384Fn.body (outWs, okmLen, prk, prkLen, info,
        infoLen, ()) m₁ [] (fun _ _ tr => tr = L) (fun _ _ _ _ _ => False) ∧
      Func.wpGen ObsSem.ct sha384CtEnv hkdfExpandSha384Fn.body (outWs, okmLen, prk, prkLen, info,
        infoLen, ()) m₂ [] (fun _ _ tr => tr = L) (fun _ _ _ _ _ => False) :=
  Func.ct_noninterference hkdfExpandSha384_isCT
    (pub := (outWs, okmLen, prk, prkLen, info, infoLen)) h1 h2

private theorem allFns_tail {P : Fn → Prop} {f : Fn} {fs : List Fn} (h : AllFns P (f :: fs)) :
    AllFns P fs := h.2
private theorem allFns_drop5 {P : Fn → Prop} {a b c d e : Fn} {fs : List Fn}
    (h : AllFns P (a :: b :: c :: d :: e :: fs)) : AllFns P fs :=
  h.2.2.2.2.2
private theorem sha384Hash_wf : sha384HashFn.Wf :=
  (allFns_tail (allFns_tail (allFns_tail (allFns_drop5 (allFns_drop5 sha384Mod_fn_wf))))).1
private theorem hmacSha384_wf : hmacSha384Fn.Wf :=
  (allFns_tail (allFns_drop5 (allFns_drop5 (allFns_drop5 sha384Mod_fn_wf)))).1
private theorem hmacSha384Verify_wf : hmacSha384VerifyFn.Wf :=
  (allFns_tail (allFns_tail (allFns_drop5 (allFns_drop5 (allFns_drop5 sha384Mod_fn_wf))))).1
private theorem hkdfExtractSha384_wf : hkdfExtractSha384Fn.Wf :=
  (allFns_tail (allFns_tail (allFns_tail
    (allFns_drop5 (allFns_drop5 (allFns_drop5 sha384Mod_fn_wf)))))).1
private theorem hkdfExpandSha384_wf : hkdfExpandSha384Fn.Wf :=
  (allFns_tail (allFns_tail (allFns_tail (allFns_tail
    (allFns_drop5 (allFns_drop5 (allFns_drop5 sha384Mod_fn_wf))))))).1

private theorem ct_sat_has0 {Γ : Env} {e : SpecEntry} {es : List SpecEntry}
    (h : Γ.Sat (e :: es)) (hn : e.noExit = false) : Γ.Has e.name e.spec :=
  h.has_of_noExit_false (.head _) hn
private theorem ct_sat_drop5 {Γ : Env} {a b c d e : SpecEntry} {es : List SpecEntry}
    (h : Γ.Sat (a :: b :: c :: d :: e :: es)) : Γ.Sat es := fun x hx =>
  h x (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ hx)))))

public theorem sha384Hash_wp_and_ct {out msg mlen wk : BitVec 64} {m : Mem 64}
    {Q : Post [i64]} {Qct : PostG LeakTrace [i64]}
    (hwp : sha384HashSpec (out, msg, mlen, wk, ()) m Q (fun _ _ _ _ => False))
    (hct : sha384HashCtSpec (out, msg, mlen, wk, ()) m [] Qct (fun _ _ _ _ _ => False)) :
    sha384HashFn.body.wpGen (ObsSem.plain.prod ObsSem.ct)
      ((WpEnvG.ofEnv sha384Env).Prod sha384CtEnv) (out, msg, mlen, wk, ()) m ((), [])
      (fun vs m' w => Q vs m' ∧ Qct vs m' w.2) (fun _ _ _ _ _ => False) :=
  wp_and_ct_conj_false sha384Hash_wf
    ((sha384Mod_ok.2 (sha384Mod.fns.take 13) sha384HashFn (sha384Mod.fns.drop 14) rfl).2.2
      _ m Q _ (sha384Env_has_hash _ m Q _ hwp))
    (sha384Hash_ct _ m [] Qct _ hct)

public theorem hmacSha384_wp_and_ct {out key klen msg mlen wk : BitVec 64} {m : Mem 64}
    {Q : Post [i64]} {Qct : PostG LeakTrace [i64]}
    (hwp : hmacSha384Spec (out, key, klen, msg, mlen, wk, ()) m Q (fun _ _ _ _ => False))
    (hct : hmacSha384CtSpec (out, key, klen, msg, mlen, wk, ()) m [] Qct (fun _ _ _ _ _ => False)) :
    hmacSha384Fn.body.wpGen (ObsSem.plain.prod ObsSem.ct)
      ((WpEnvG.ofEnv sha384Env).Prod sha384CtEnv) (out, key, klen, msg, mlen, wk, ()) m ((), [])
      (fun vs m' w => Q vs m' ∧ Qct vs m' w.2) (fun _ _ _ _ _ => False) :=
  wp_and_ct_conj_false hmacSha384_wf
    ((sha384Mod_ok.2 (sha384Mod.fns.take 16) hmacSha384Fn (sha384Mod.fns.drop 17) rfl).2.2
      _ m Q _ (sha384Env_has_hmac _ m Q _ hwp))
    (hmacSha384_ct _ m [] Qct _ hct)

public theorem hmacSha384Verify_wp_and_ct {tag key klen msg mlen wk : BitVec 64} {m : Mem 64}
    {Q : Post [i64]} {Qct : PostG LeakTrace [i64]}
    (hwp : hmacSha384VerifySpec (tag, key, klen, msg, mlen, wk, ()) m Q (fun _ _ _ _ => False))
    (hct : hmacSha384VerifyCtSpec (tag, key, klen, msg, mlen, wk, ()) m [] Qct
      (fun _ _ _ _ _ => False)) :
    hmacSha384VerifyFn.body.wpGen (ObsSem.plain.prod ObsSem.ct)
      ((WpEnvG.ofEnv sha384Env).Prod sha384CtEnv) (tag, key, klen, msg, mlen, wk, ()) m ((), [])
      (fun vs m' w => Q vs m' ∧ Qct vs m' w.2) (fun _ _ _ _ _ => False) :=
  have hHasV : sha384Env.Has "hmac_sha384_verify" hmacSha384VerifySpec :=
    ct_sat_has0 (fun x hx =>
      (ct_sat_drop5 (ct_sat_drop5 (ct_sat_drop5 sha384Env_sat))) x (.tail _ (.tail _ hx))) rfl
  wp_and_ct_conj_false hmacSha384Verify_wf
    ((sha384Mod_ok.2 (sha384Mod.fns.take 17) hmacSha384VerifyFn (sha384Mod.fns.drop 18) rfl).2.2
      _ m Q _ (hHasV _ m Q _ hwp))
    (hmacSha384Verify_ct _ m [] Qct _ hct)

public theorem hkdfExtractSha384_wp_and_ct {prk salt slen ikm ilen wk : BitVec 64} {m : Mem 64}
    {Q : Post [i64]} {Qct : PostG LeakTrace [i64]}
    (hwp : hkdfExtractSha384Spec (prk, salt, slen, ikm, ilen, wk, ()) m Q (fun _ _ _ _ => False))
    (hct : hkdfExtractSha384CtSpec (prk, salt, slen, ikm, ilen, wk, ()) m [] Qct
      (fun _ _ _ _ _ => False)) :
    hkdfExtractSha384Fn.body.wpGen (ObsSem.plain.prod ObsSem.ct)
      ((WpEnvG.ofEnv sha384Env).Prod sha384CtEnv) (prk, salt, slen, ikm, ilen, wk, ()) m ((), [])
      (fun vs m' w => Q vs m' ∧ Qct vs m' w.2) (fun _ _ _ _ _ => False) :=
  wp_and_ct_conj_false hkdfExtractSha384_wf
    ((sha384Mod_ok.2 (sha384Mod.fns.take 18) hkdfExtractSha384Fn (sha384Mod.fns.drop 19) rfl).2.2
      _ m Q _ (sha384Env_has_extract _ m Q _ hwp))
    (hkdfExtractSha384_ct _ m [] Qct _ hct)

public theorem hkdfExpandSha384_wp_and_ct {outWs okmLen prk prkLen info infoLen : BitVec 64}
    {m : Mem 64} {Q : Post [i64]} {Qct : PostG LeakTrace [i64]}
    (hwp : hkdfExpandSha384Spec (outWs, okmLen, prk, prkLen, info, infoLen, ()) m Q
      (fun _ _ _ _ => False))
    (hct : hkdfExpandSha384CtSpec (outWs, okmLen, prk, prkLen, info, infoLen, ()) m [] Qct
      (fun _ _ _ _ _ => False)) :
    hkdfExpandSha384Fn.body.wpGen (ObsSem.plain.prod ObsSem.ct)
      ((WpEnvG.ofEnv sha384Env).Prod sha384CtEnv)
      (outWs, okmLen, prk, prkLen, info, infoLen, ()) m ((), [])
      (fun vs m' w => Q vs m' ∧ Qct vs m' w.2) (fun _ _ _ _ _ => False) :=
  wp_and_ct_conj_false hkdfExpandSha384_wf
    ((sha384Mod_ok.2 (sha384Mod.fns.take 19) hkdfExpandSha384Fn (sha384Mod.fns.drop 20) rfl).2.2
      _ m Q _ (sha384Env_has_expand _ m Q _ hwp))
    (hkdfExpandSha384_ct _ m [] Qct _ hct)

end LeanQbe.T.Examples.Crypto.Sha384
