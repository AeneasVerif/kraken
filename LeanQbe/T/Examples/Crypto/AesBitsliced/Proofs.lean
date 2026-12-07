/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Crypto.AesBitsliced.Functional
import LeanQbe.T.Logic.Rules
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.WPGenLemmas
import LeanQbe.T.WPGenConjLemmas

/-!
# Top-Level Proof Hub & Dynamic DOIT Constant-Time Noninterference (`AesBitsliced.Proofs`)

Re-exports the complete algebraic (`Algebra.lean`) and separation-logic functional correctness /
`ModuleOk` (`Functional.lean`) layers, and proves SmoothCT unary DOIT constant-time contracts
(`Func.IsCT`), 2-run microarchitectural trace noninterference (`Func.ct_noninterference`), and
conjoined functional + constant-time specifications (`Func.wp_and_ct_conj`) over `ObsSem.ct`:

1. `aesSubWordCt_isCT`, `aesSubWordCt_noninterference`, `aesSubWordCt_wp_and_ct`
2. `aesSboxBs_isCT`, `aesSboxBs_noninterference`, `aesSboxBs_wp_and_ct`
3. `aesStoreRkBs_isCT`, `aesStoreRkBs_noninterference`
4. `aes128ExpandKey_isCT`, `aes128ExpandKey_noninterference`,
   `aes256ExpandKey_isCT`, `aes256ExpandKey_noninterference`
5. `aesEncrypt4BlocksRounds_isCT`,
   `aes128Encrypt4Blocks_isCT`, `aes128Encrypt4Blocks_noninterference`,
   `aes128Encrypt4Blocks_wp_and_ct`,
   `aes256Encrypt4Blocks_isCT`, `aes256Encrypt4Blocks_noninterference`,
   `aes256Encrypt4Blocks_wp_and_ct`
6. `ghashBlocks_isCT`, `ghashBlocks_noninterference`, `ghashBlocks_wp_and_ct`
-/

set_option autoImplicit false
set_option maxRecDepth 4096

public section

namespace LeanQbe.T.Examples.Crypto.AesBitsliced

open Std.ExtHashMap Kraken.Bedrock2.Test
open LeanQbe.T LeanQbe.T.Native LeanQbe.T.SemExt
open scoped LeanQbe.T.FC

/-! ## 1. World-Parameterized Loop Rules for `wpGen` (`ObsSem.ct`) -/

private theorem wpGen_loop_group {W : Type} {S : ObsSem W} {Γ : WpEnvG W} {rs ts : List Ty}
    {Q : PostG W rs} {X : XPostG W} {m : Mem 64} {w : W}
    {bodies : Tup (ContG W) [ts] → Blocks Val (ContG W) rs [ts]}
    {entry : Tup (ContG W) [ts] → Expr Val (ContG W) rs}
    (Inv : Nat → Tup Val ts → Mem 64 → W → Prop)
    (hbody : ∀ (J : ContG W ts) n xs m w,
      (∀ n' ys m' w', n' < n → Inv n' ys m' w' → J ys m' w') →
      Inv n xs m w →
      wpGen S Γ Q X (Blocks.get (bodies (J, ())) .here xs) m w)
    (hentry : ∀ (J : ContG W ts),
      (∀ n xs m w, Inv n xs m w → J xs m w) →
      wpGen S Γ Q X (entry (J, ())) m w) :
    wpGen S Γ Q X (.group (sig := [ts]) bodies entry) m w := by
  simp only [wpGen]
  intro Js hc
  rcases Js with ⟨J, ⟨⟩⟩
  cases hcons : bodies (J, ()) with
  | cons b bs =>
    have hc' : ∀ xs m w, wpGen S Γ Q X (b xs) m w → J xs m w := by
      rw [hcons] at hc; exact hc.1
    apply hentry J
    intro n
    induction n using Nat.strongRecOn with
    | _ n ih =>
      intro xs m w hinv
      refine hc' xs m w ?_
      have hb := hbody J n xs m w (fun n' ys m' w' h => ih n' h ys m' w') hinv
      simpa [hcons] using hb

private theorem wpGen_join_group {W : Type} {S : ObsSem W} {Γ : WpEnvG W} {rs ts : List Ty}
    {Q : PostG W rs} {X : XPostG W} {m : Mem 64} {w : W}
    {bodies : Tup (ContG W) [ts] → Blocks Val (ContG W) rs [ts]}
    {entry : Tup (ContG W) [ts] → Expr Val (ContG W) rs}
    (P : Tup Val ts → Mem 64 → W → Prop)
    (hbody : ∀ (J : ContG W ts) xs m w, P xs m w →
      wpGen S Γ Q X (Blocks.get (bodies (J, ())) .here xs) m w)
    (hentry : ∀ (J : ContG W ts), (∀ xs m w, P xs m w → J xs m w) →
      wpGen S Γ Q X (entry (J, ())) m w) :
    wpGen S Γ Q X (.group (sig := [ts]) bodies entry) m w :=
  wpGen_loop_group (fun _ => P) (fun J _ xs m w _ h => hbody J xs m w h)
    fun J hJ => hentry J (hJ 0)

private theorem wpGen_loop_break_group {W : Type} {S : ObsSem W} {Γ : WpEnvG W}
    {rs brkTs lpTs : List Ty} {Q : PostG W rs} {X : XPostG W} {m : Mem 64} {w : W}
    {outerBodies : Tup (ContG W) [brkTs] → Blocks Val (ContG W) rs [brkTs]}
    {innerBodies : Tup (ContG W) [brkTs] → Tup (ContG W) [lpTs] → Blocks Val (ContG W) rs [lpTs]}
    {innerEntry : Tup (ContG W) [brkTs] → Tup (ContG W) [lpTs] → Expr Val (ContG W) rs}
    (BrkPost : Tup Val brkTs → Mem 64 → W → Prop)
    (Inv : Nat → Tup Val lpTs → Mem 64 → W → Prop)
    (hafter : ∀ (B : ContG W brkTs) xs m w, BrkPost xs m w →
      wpGen S Γ Q X (Blocks.get (outerBodies (B, ())) .here xs) m w)
    (hbody : ∀ (B : ContG W brkTs) (L : ContG W lpTs) n xs m w,
      (∀ r m' w', BrkPost r m' w' → B r m' w') →
      (∀ n' ys m' w', n' < n → Inv n' ys m' w' → L ys m' w') →
      Inv n xs m w →
      wpGen S Γ Q X (Blocks.get (innerBodies (B, ()) (L, ())) .here xs) m w)
    (hentry : ∀ (B : ContG W brkTs) (L : ContG W lpTs),
      (∀ r m' w', BrkPost r m' w' → B r m' w') →
      (∀ n xs m w, Inv n xs m w → L xs m w) →
      wpGen S Γ Q X (innerEntry (B, ()) (L, ())) m w) :
    wpGen S Γ Q X (.group (sig := [brkTs]) outerBodies
      (fun oJs => .group (sig := [lpTs]) (innerBodies oJs) (innerEntry oJs))) m w :=
  wpGen_join_group BrkPost hafter fun B hB =>
    wpGen_loop_group Inv (fun L n xs m w hL hinv => hbody B L n xs m w hB hL hinv)
      fun L hL => hentry B L hB hL

/-! ## 2. Public Leakage Trace Descriptors & Combinator `ObsSem.ct` Lemmas -/

/-- Deterministic 8-word load trace at `p + 0, p + 8, ..., p + 56`. -/
@[expose] def load8Leak (p : BitVec 64) : LeakTrace :=
  [.load i64 p, .load i64 (p + 8), .load i64 (p + 16), .load i64 (p + 24),
   .load i64 (p + 32), .load i64 (p + 40), .load i64 (p + 48), .load i64 (p + 56)]

/-- Deterministic 8-word store trace at `p + 0, p + 8, ..., p + 56`. -/
@[expose] def store8Leak (p : BitVec 64) : LeakTrace :=
  [.store i64 p, .store i64 (p + 8), .store i64 (p + 16), .store i64 (p + 24),
   .store i64 (p + 32), .store i64 (p + 40), .store i64 (p + 48), .store i64 (p + 56)]

/-- Deterministic leakage trace of `n` middle rounds starting at round-key pointer `rkp`. -/
@[expose] def aesMidRoundsLeak : Nat → BitVec 64 → LeakTrace
  | 0, _ => []
  | 1, rkp => load8Leak rkp ++ [.branch false]
  | n + 2, rkp => load8Leak rkp ++ [.branch true] ++ aesMidRoundsLeak (n + 1) (rkp + 64)

/-- Deterministic leakage trace of `$aes_encrypt_4blocks_rounds` (`1 ≤ midN`). -/
@[expose] def aesEncrypt4RoundsLeak (out_ptr rk_buf pt_ptr : BitVec 64) (midN : Nat) : LeakTrace :=
  load8Leak pt_ptr ++ load8Leak rk_buf ++
    aesMidRoundsLeak midN (rk_buf + 64) ++
    load8Leak (rk_buf + BitVec.ofNat 64 (64 * (midN + 1))) ++
    store8Leak out_ptr

/-- Deterministic leakage trace of 16 inner `gf128Step8K` iterations (15 `true`, 1 `false`). -/
@[expose] def gf128InnerLeak : Nat → LeakTrace
  | 0 => []
  | 1 => [.branch false]
  | k + 2 => [.branch true] ++ gf128InnerLeak (k + 1)

/-- Deterministic leakage trace of `n` outer GHASH block iterations starting at `dp`. -/
@[expose] def ghashOuterLeak : Nat → BitVec 64 → LeakTrace
  | 0, _ => []
  | 1, dp => [.load i64 dp, .load i64 (dp + 8)] ++ gf128InnerLeak 16 ++ [.branch false]
  | n + 2, dp =>
      [.load i64 dp, .load i64 (dp + 8)] ++ gf128InnerLeak 16 ++ [.branch true] ++
        ghashOuterLeak (n + 1) (dp + 16)

/-- Deterministic leakage trace of `$ghash_blocks(out16, h16, data_ptr, nBlk)`. -/
@[expose] def ghashBlocksLeak (out16 h16 data_ptr : BitVec 64) (nBlk : Nat) : LeakTrace :=
  [.load i64 h16, .load i64 (h16 + 8)] ++
    if nBlk = 0 then
      [.branch true, .store i64 out16, .store i64 (out16 + 8)]
    else
      [.branch false] ++ ghashOuterLeak nBlk data_ptr ++
        [.store i64 out16, .store i64 (out16 + 8)]

/-- Deterministic leakage trace of `n` key-schedule `$aes_store_rk_bs` steps from `idx`. -/
@[expose] def aes128KeyStepsLeak (rk_buf : BitVec 64) : Nat → Nat → LeakTrace
  | 0, _ => []
  | n + 1, idx =>
      [.call "aes_sub_word_ct", .call "aes_store_rk_bs"] ++
        store8Leak (rk_buf + BitVec.ofNat 64 (64 * idx)) ++
        aes128KeyStepsLeak rk_buf n (idx + 1)

/-- Deterministic leakage trace of `$aes128_expand_key(rk_buf, key_ptr)`. -/
@[expose] def aes128ExpandKeyLeak (rk_buf key_ptr : BitVec 64) : LeakTrace :=
  [.load i64 key_ptr, .load i64 (key_ptr + 8), .call "aes_store_rk_bs"] ++
    store8Leak rk_buf ++ aes128KeyStepsLeak rk_buf 10 1

/-- Deterministic leakage trace of `$aes256_expand_key(rk_buf, key_ptr)`. -/
@[expose] def aes256ExpandKeyLeak (rk_buf key_ptr : BitVec 64) : LeakTrace :=
  [.load i64 key_ptr, .load i64 (key_ptr + 8), .load i64 (key_ptr + 16), .load i64 (key_ptr + 24),
   .call "aes_store_rk_bs"] ++ store8Leak rk_buf ++
    [.call "aes_store_rk_bs"] ++ store8Leak (rk_buf + 64) ++
    aes128KeyStepsLeak rk_buf 13 2

private theorem spread32K_ct {Γ : WpEnvG LeakTrace} {rs : List Ty}
    {Q : PostG LeakTrace rs} {X : XPostG LeakTrace} {m : Mem 64} {tr : LeakTrace}
    (x : BitVec 64) (k : BitVec 64 → Expr Val (ContG LeakTrace) rs)
    (hk : wpGen ObsSem.ct Γ Q X (k (spread32Word x)) m tr) :
    wpGen ObsSem.ct Γ Q X (spread32K x k) m tr := by
  dsimp only [spread32K, spread32Word]
  repeat refine ⟨rfl, ?_⟩
  exact hk

private theorem compact32K_ct {Γ : WpEnvG LeakTrace} {rs : List Ty}
    {Q : PostG LeakTrace rs} {X : XPostG LeakTrace} {m : Mem 64} {tr : LeakTrace}
    (x : BitVec 64) (k : BitVec 64 → Expr Val (ContG LeakTrace) rs)
    (hk : wpGen ObsSem.ct Γ Q X (k (compact32Word x)) m tr) :
    wpGen ObsSem.ct Γ Q X (compact32K x k) m tr := by
  dsimp only [compact32K, compact32Word]
  repeat refine ⟨rfl, ?_⟩
  exact hk

private theorem interleaveInK_ct {Γ : WpEnvG LeakTrace} {rs : List Ty}
    {Q : PostG LeakTrace rs} {X : XPostG LeakTrace} {m : Mem 64} {tr : LeakTrace}
    (lo hi : BitVec 64) (k : BitVec 64 → BitVec 64 → Expr Val (ContG LeakTrace) rs)
    (hk : let p := interleaveInWords lo hi; wpGen ObsSem.ct Γ Q X (k p.1 p.2) m tr) :
    wpGen ObsSem.ct Γ Q X (interleaveInK lo hi k) m tr := by
  dsimp only [interleaveInK, interleaveInWords]
  refine spread32K_ct lo _ ⟨rfl, ?_⟩
  refine spread32K_ct (lo >>> 32) _ ?_
  refine spread32K_ct hi _ ⟨rfl, ?_⟩
  refine spread32K_ct (hi >>> 32) _ ⟨rfl, rfl, rfl, rfl, hk⟩

private theorem interleaveOutK_ct {Γ : WpEnvG LeakTrace} {rs : List Ty}
    {Q : PostG LeakTrace rs} {X : XPostG LeakTrace} {m : Mem 64} {tr : LeakTrace}
    (ev od : BitVec 64) (k : BitVec 64 → BitVec 64 → Expr Val (ContG LeakTrace) rs)
    (hk : let p := interleaveOutWords ev od; wpGen ObsSem.ct Γ Q X (k p.1 p.2) m tr) :
    wpGen ObsSem.ct Γ Q X (interleaveOutK ev od k) m tr := by
  dsimp only [interleaveOutK, interleaveOutWords]
  refine compact32K_ct ev _ ⟨rfl, ?_⟩
  refine compact32K_ct (ev >>> 8) _ ?_
  refine compact32K_ct od _ ⟨rfl, ?_⟩
  refine compact32K_ct (od >>> 8) _ ⟨rfl, rfl, rfl, rfl, hk⟩

private theorem orthoPairK_ct {Γ : WpEnvG LeakTrace} {rs : List Ty}
    {Q : PostG LeakTrace rs} {X : XPostG LeakTrace} {m : Mem 64} {tr : LeakTrace}
    (d mask a b : BitVec 64) (hd : d.toNat % 64 = d.toNat)
    (k : BitVec 64 → BitVec 64 → Expr Val (ContG LeakTrace) rs)
    (hk : let p := orthoPair d.toNat mask a b; wpGen ObsSem.ct Γ Q X (k p.1 p.2) m tr) :
    wpGen ObsSem.ct Γ Q X (orthoPairK d mask a b k) m tr := by
  dsimp only [orthoPairK]
  dsimp only [orthoPair] at hk
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
  change wpGen ObsSem.ct Γ Q X
    (k (a ^^^ (((a >>> (d.toNat % 64) ^^^ b) &&& mask) <<< (d.toNat % 64)))
      (b ^^^ ((a >>> (d.toNat % 64) ^^^ b) &&& mask))) m tr
  simpa only [hd] using hk

private theorem ortho8K_ct {Γ : WpEnvG LeakTrace} {rs : List Ty}
    {Q : PostG LeakTrace rs} {X : XPostG LeakTrace} {m : Mem 64} {tr : LeakTrace}
    (q : BsWords)
    (k : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 →
         BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Expr Val (ContG LeakTrace) rs)
    (hk : let r := ortho8Words q
          wpGen ObsSem.ct Γ Q X (k r.q0 r.q1 r.q2 r.q3 r.q4 r.q5 r.q6 r.q7) m tr) :
    wpGen ObsSem.ct Γ Q X (ortho8K q.q0 q.q1 q.q2 q.q3 q.q4 q.q5 q.q6 q.q7 k) m tr := by
  dsimp only [ortho8K, ortho8Words]
  repeat refine orthoPairK_ct _ _ _ _ rfl _ ?_
  exact hk

private theorem bpSboxK_ct {Γ : WpEnvG LeakTrace} {rs : List Ty}
    {Q : PostG LeakTrace rs} {X : XPostG LeakTrace} {m : Mem 64} {tr : LeakTrace}
    (q : BsWords)
    (k : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 →
         BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Expr Val (ContG LeakTrace) rs)
    (hk : let r := bpSboxWords q
          wpGen ObsSem.ct Γ Q X (k r.q0 r.q1 r.q2 r.q3 r.q4 r.q5 r.q6 r.q7) m tr) :
    wpGen ObsSem.ct Γ Q X (bpSboxK q.q0 q.q1 q.q2 q.q3 q.q4 q.q5 q.q6 q.q7 k) m tr := by
  dsimp only [bpSboxK, bpSboxWords]
  repeat refine ⟨rfl, ?_⟩
  exact hk

private theorem shiftRowsWordK_ct {Γ : WpEnvG LeakTrace} {rs : List Ty}
    {Q : PostG LeakTrace rs} {X : XPostG LeakTrace} {m : Mem 64} {tr : LeakTrace}
    (x : BitVec 64) (k : BitVec 64 → Expr Val (ContG LeakTrace) rs)
    (hk : wpGen ObsSem.ct Γ Q X (k (shiftRowsWord x)) m tr) :
    wpGen ObsSem.ct Γ Q X (shiftRowsWordK x k) m tr := by
  dsimp only [shiftRowsWordK, shiftRowsWord]
  repeat refine ⟨rfl, ?_⟩
  exact hk

private theorem shiftRowsK_ct {Γ : WpEnvG LeakTrace} {rs : List Ty}
    {Q : PostG LeakTrace rs} {X : XPostG LeakTrace} {m : Mem 64} {tr : LeakTrace}
    (q : BsWords)
    (k : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 →
         BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Expr Val (ContG LeakTrace) rs)
    (hk : let r := shiftRowsWords q
          wpGen ObsSem.ct Γ Q X (k r.q0 r.q1 r.q2 r.q3 r.q4 r.q5 r.q6 r.q7) m tr) :
    wpGen ObsSem.ct Γ Q X (shiftRowsK q.q0 q.q1 q.q2 q.q3 q.q4 q.q5 q.q6 q.q7 k) m tr := by
  dsimp only [shiftRowsK, shiftRowsWords]
  refine shiftRowsWordK_ct q.q0 _ ?_
  refine shiftRowsWordK_ct q.q1 _ ?_
  refine shiftRowsWordK_ct q.q2 _ ?_
  refine shiftRowsWordK_ct q.q3 _ ?_
  refine shiftRowsWordK_ct q.q4 _ ?_
  refine shiftRowsWordK_ct q.q5 _ ?_
  refine shiftRowsWordK_ct q.q6 _ ?_
  refine shiftRowsWordK_ct q.q7 _ hk

private theorem mixColumnsK_ct {Γ : WpEnvG LeakTrace} {rs : List Ty}
    {Q : PostG LeakTrace rs} {X : XPostG LeakTrace} {m : Mem 64} {tr : LeakTrace}
    (q : BsWords)
    (k : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 →
         BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Expr Val (ContG LeakTrace) rs)
    (hk : let r := mixColumnsWords q
          wpGen ObsSem.ct Γ Q X (k r.q0 r.q1 r.q2 r.q3 r.q4 r.q5 r.q6 r.q7) m tr) :
    wpGen ObsSem.ct Γ Q X (mixColumnsK q.q0 q.q1 q.q2 q.q3 q.q4 q.q5 q.q6 q.q7 k) m tr := by
  dsimp only [mixColumnsK, mixColumnsWords]
  repeat refine ⟨rfl, ?_⟩
  exact hk

private theorem gf128StepK_ct {Γ : WpEnvG LeakTrace} {rs : List Ty}
    {Q : PostG LeakTrace rs} {X : XPostG LeakTrace} {m : Mem 64} {tr : LeakTrace}
    (xh xl vh vl zh zl : BitVec 64)
    (k : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 →
         Expr Val (ContG LeakTrace) rs)
    (hk : let (xh', xl', vh', vl', zh', zl') := gf128StepWords xh xl vh vl zh zl
          wpGen ObsSem.ct Γ Q X (k xh' xl' vh' vl' zh' zl') m tr) :
    wpGen ObsSem.ct Γ Q X (gf128StepK xh xl vh vl zh zl k) m tr := by
  dsimp only [gf128StepK, gf128StepWords]
  repeat refine ⟨rfl, ?_⟩
  exact hk

private theorem gf128Step8K_ct {Γ : WpEnvG LeakTrace} {rs : List Ty}
    {Q : PostG LeakTrace rs} {X : XPostG LeakTrace} {m : Mem 64} {tr : LeakTrace}
    (xh xl vh vl zh zl : BitVec 64)
    (k : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 →
         Expr Val (ContG LeakTrace) rs)
    (hk : ∀ a b c d e f, wpGen ObsSem.ct Γ Q X (k a b c d e f) m tr) :
    wpGen ObsSem.ct Γ Q X (gf128Step8K xh xl vh vl zh zl k) m tr := by
  dsimp only [gf128Step8K]
  refine gf128StepK_ct _ _ _ _ _ _ _ ?_
  refine gf128StepK_ct _ _ _ _ _ _ _ ?_
  refine gf128StepK_ct _ _ _ _ _ _ _ ?_
  refine gf128StepK_ct _ _ _ _ _ _ _ ?_
  refine gf128StepK_ct _ _ _ _ _ _ _ ?_
  refine gf128StepK_ct _ _ _ _ _ _ _ ?_
  refine gf128StepK_ct _ _ _ _ _ _ _ ?_
  refine gf128StepK_ct _ _ _ _ _ _ _ (hk _ _ _ _ _ _)

private theorem load8K_ct {Γ : WpEnvG LeakTrace} {rs : List Ty}
    {Q : PostG LeakTrace rs} {X : XPostG LeakTrace} {m : Mem 64} {tr : LeakTrace}
    (p : BitVec 64) (w0 w1 w2 w3 w4 w5 w6 w7 : BitVec 64) {R : Mem 64 → Prop}
    (hm : (word8Array p [w0, w1, w2, w3, w4, w5, w6, w7] ⋆ R) m)
    (k : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 →
         BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Expr Val (ContG LeakTrace) rs)
    (hk : wpGen ObsSem.ct Γ Q X (k w0 w1 w2 w3 w4 w5 w6 w7) m (tr ++ load8Leak p)) :
    wpGen ObsSem.ct Γ Q X (load8K p k) m tr := by
  dsimp only [load8K]
  have l0 := load_word8Array (i := 0) (by simp) hm
  have l1 := load_word8Array (i := 1) (by simp) hm
  have l2 := load_word8Array (i := 2) (by simp) hm
  have l3 := load_word8Array (i := 3) (by simp) hm
  have l4 := load_word8Array (i := 4) (by simp) hm
  have l5 := load_word8Array (i := 5) (by simp) hm
  have l6 := load_word8Array (i := 6) (by simp) hm
  have l7 := load_word8Array (i := 7) (by simp) hm
  simp only [Nat.mul_zero, BitVec.add_zero, List.getElem_cons_zero,
    List.getElem_cons_succ] at l0 l1 l2 l3 l4 l5 l6 l7
  refine ⟨w0, l0, rfl, w1, l1, rfl, w2, l2, rfl, w3, l3, rfl, w4, l4, rfl,
    w5, l5, rfl, w6, l6, rfl, w7, l7, ?_⟩
  change wpGen ObsSem.ct Γ Q X (k w0 w1 w2 w3 w4 w5 w6 w7) m
    ((((((((tr ++ [.load i64 p]) ++ [.load i64 (p + 8)]) ++ [.load i64 (p + 16)]) ++
      [.load i64 (p + 24)]) ++ [.load i64 (p + 32)]) ++ [.load i64 (p + 40)]) ++
      [.load i64 (p + 48)]) ++ [.load i64 (p + 56)])
  have htr :
      ((((((((tr ++ [.load i64 p]) ++ [.load i64 (p + 8)]) ++ [.load i64 (p + 16)]) ++
        [.load i64 (p + 24)]) ++ [.load i64 (p + 32)]) ++ [.load i64 (p + 40)]) ++
        [.load i64 (p + 48)]) ++ [.load i64 (p + 56)]) = tr ++ load8Leak p := by
    simp [load8Leak, List.append_assoc]
  rwa [htr]

private theorem store8K_ct {Γ : WpEnvG LeakTrace} {rs : List Ty}
    {Q : PostG LeakTrace rs} {X : XPostG LeakTrace} {m : Mem 64} {tr : LeakTrace}
    (p v0 v1 v2 v3 v4 v5 v6 v7 : BitVec 64) (old : List (BitVec 64)) {R : Mem 64 → Prop}
    (hold : old.length = 8)
    (hm : (word8Array p old ⋆ R) m)
    (k : Expr Val (ContG LeakTrace) rs)
    (hk : ∀ m', (word8Array p [v0, v1, v2, v3, v4, v5, v6, v7] ⋆ R) m' →
      wpGen ObsSem.ct Γ Q X k m' (tr ++ store8Leak p)) :
    wpGen ObsSem.ct Γ Q X (store8K p v0 v1 v2 v3 v4 v5 v6 v7 k) m tr := by
  rcases old with _ | ⟨o0, _ | ⟨o1, _ | ⟨o2, _ | ⟨o3, _ | ⟨o4, _ | ⟨o5, _ | ⟨o6, _ | ⟨o7,
    _ | _⟩⟩⟩⟩⟩⟩⟩⟩ <;> simp at hold
  dsimp only [store8K]
  obtain ⟨ok0, hm0⟩ := store_word8Array (i := 0) v0 (by simp) hm
  simp only [Nat.mul_zero, BitVec.add_zero, List.set_cons_zero] at ok0 hm0
  refine ⟨ok0, rfl, ?_⟩
  obtain ⟨ok1, hm1⟩ := store_word8Array (i := 1) v1 (by simp) hm0
  simp only [List.set_cons_succ, List.set_cons_zero] at ok1 hm1
  refine ⟨ok1, rfl, ?_⟩
  obtain ⟨ok2, hm2⟩ := store_word8Array (i := 2) v2 (by simp) hm1
  simp only [List.set_cons_succ, List.set_cons_zero] at ok2 hm2
  refine ⟨ok2, rfl, ?_⟩
  obtain ⟨ok3, hm3⟩ := store_word8Array (i := 3) v3 (by simp) hm2
  simp only [List.set_cons_succ, List.set_cons_zero] at ok3 hm3
  refine ⟨ok3, rfl, ?_⟩
  obtain ⟨ok4, hm4⟩ := store_word8Array (i := 4) v4 (by simp) hm3
  simp only [List.set_cons_succ, List.set_cons_zero] at ok4 hm4
  refine ⟨ok4, rfl, ?_⟩
  obtain ⟨ok5, hm5⟩ := store_word8Array (i := 5) v5 (by simp) hm4
  simp only [List.set_cons_succ, List.set_cons_zero] at ok5 hm5
  refine ⟨ok5, rfl, ?_⟩
  obtain ⟨ok6, hm6⟩ := store_word8Array (i := 6) v6 (by simp) hm5
  simp only [List.set_cons_succ, List.set_cons_zero] at ok6 hm6
  refine ⟨ok6, rfl, ?_⟩
  obtain ⟨ok7, hm7⟩ := store_word8Array (i := 7) v7 (by simp) hm6
  simp only [List.set_cons_succ, List.set_cons_zero] at ok7 hm7
  refine ⟨ok7, ?_⟩
  have hk7 := hk _ hm7
  have htr :
      ((((((((tr ++ [.store i64 p]) ++ [.store i64 (p + 8)]) ++ [.store i64 (p + 16)]) ++
        [.store i64 (p + 24)]) ++ [.store i64 (p + 32)]) ++ [.store i64 (p + 40)]) ++
        [.store i64 (p + 48)]) ++ [.store i64 (p + 56)]) = tr ++ store8Leak p := by
    simp [store8Leak, List.append_assoc]
  rw [← htr] at hk7
  exact hk7

private theorem xorRkMemK_ct {Γ : WpEnvG LeakTrace} {rs : List Ty}
    {Q : PostG LeakTrace rs} {X : XPostG LeakTrace} {m : Mem 64} {tr : LeakTrace}
    (q rk : BsWords) (rk_p : BitVec 64) {R : Mem 64 → Prop}
    (hm : (word8Array rk_p rk.toList ⋆ R) m)
    (k : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 →
         BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Expr Val (ContG LeakTrace) rs)
    (hk : let o := q.xor rk
          wpGen ObsSem.ct Γ Q X (k o.q0 o.q1 o.q2 o.q3 o.q4 o.q5 o.q6 o.q7) m
            (tr ++ load8Leak rk_p)) :
    wpGen ObsSem.ct Γ Q X (xorRkMemK q.q0 q.q1 q.q2 q.q3 q.q4 q.q5 q.q6 q.q7 rk_p k) m tr := by
  dsimp only [xorRkMemK]
  refine load8K_ct rk_p rk.q0 rk.q1 rk.q2 rk.q3 rk.q4 rk.q5 rk.q6 rk.q7 hm _ ?_
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hk⟩

/-! ## 3. DOIT Constant-Time Environment & `Func.IsCT` / Noninterference / Conjoined Theorems -/

private theorem ct_let_bswap64 {Γ : WpEnvG LeakTrace} {rs : List Ty}
    {Q : PostG LeakTrace rs} {X : XPostG LeakTrace} {m : Mem 64} {tr : LeakTrace}
    (x : BitVec 64) (k : Tup Val [i64] → Expr Val (ContG LeakTrace) rs)
    (hk : wpGen ObsSem.ct Γ Q X (k (bswapBits x, ())) m tr) :
    wpGen ObsSem.ct Γ Q X
      (.let_ { sig := [i64], code := .bswap i64, args := (.var x, ()) } k) m tr :=
  ⟨rfl, hk⟩

/-- `ObsSem.ct` environment for `aesBitslicedMod` internal callees. -/
@[expose] def aesBitslicedCtEnv : WpEnvG LeakTrace where
  call
  | "aes_sub_word_ct", [.bits 64], [.bits 64], (_w, ()), m, tr, Q, _ =>
      ∀ r : BitVec 64, Q (r, ()) m tr
  | "aes_store_rk_bs", [.bits 64, .bits 64, .bits 64], [], (rk_dst, w01, w23, ()), m, tr, Q, _ =>
      ∃ (old : List (BitVec 64)) (R : Mem 64 → Prop),
        old.length = 8 ∧ (word8Array rk_dst old ⋆ R) m ∧
        ∀ m',
          (word8Array rk_dst
            (encode4Blocks (AesBlock.ofWords64LE w01 w23) (AesBlock.ofWords64LE w01 w23)
              (AesBlock.ofWords64LE w01 w23) (AesBlock.ofWords64LE w01 w23)).toList ⋆ R) m' →
          Q () m' (tr ++ store8Leak rk_dst)
  | "aes_encrypt_4blocks_rounds", [.bits 64, .bits 64, .bits 64, .bits 64], [],
      (out_ptr, rk_buf, pt_ptr, mid_rounds, ()), m, tr, Q, _ =>
      ∃ (rk0 rkFin : AesBlock) (mid : List AesBlock)
        (b0 b1 b2 b3 : AesBlock) (oldOut : List (BitVec 64)) (R : Mem 64 → Prop),
        let rks := rk0 :: (mid ++ [rkFin])
        1 ≤ mid.length ∧ mid.length ≤ 32 ∧
        mid_rounds = BitVec.ofNat 64 mid.length ∧
        oldOut.length = 8 ∧
        (word8Array out_ptr oldOut ⋆ word8Array rk_buf (encodeRks rks) ⋆
         word8Array pt_ptr (blocks4Words b0 b1 b2 b3) ⋆ R) m ∧
        ∀ m', Q () m' (tr ++ aesEncrypt4RoundsLeak out_ptr rk_buf pt_ptr mid.length)
  | _, _, _, _, _, _, _, _ => False

/-- **1. SmoothCT Unary DOIT Constant-Time for `$aes_sub_word_ct` (`<= std3`)**:
zero memory accesses, zero branches (`pubLeak = []`), independent of secret word `w`. -/
theorem aesSubWordCt_isCT (Γ : WpEnvG LeakTrace) (m₀ : Mem 64) :
    Func.IsCT (Pub := Unit) (Sec := BitVec 64)
      Γ aesSubWordCtFn.body
      (fun _ w => (w, ()))
      (fun _ _ => m₀)
      (fun _ _ => True)
      (fun _ => []) := by
  intro _ w tr₀ _
  dsimp only [Func.wpGen, aesSubWordCtFn]
  refine ⟨rfl, rfl, ?_⟩
  refine interleaveInK_ct _ _ _ ?_
  refine ortho8K_ct ⟨_, 0, 0, 0, _, 0, 0, 0⟩ _ ?_
  refine bpSboxK_ct _ _ ?_
  refine ortho8K_ct _ _ ?_
  refine interleaveOutK_ct _ _ _ ⟨rfl, ?_⟩
  dsimp only [wpGen]; simp

/-- Two-run noninterference for `$aes_sub_word_ct` (`<= std3`). -/
theorem aesSubWordCt_noninterference (Γ : WpEnvG LeakTrace) (m₀ : Mem 64) (w₁ w₂ : BitVec 64) :
    ∃ L : LeakTrace,
      aesSubWordCtFn.body.wpGen ObsSem.ct Γ (w₁, ()) m₀ []
        (fun _ _ tr => tr = L) (fun _ _ _ _ _ => False) ∧
      aesSubWordCtFn.body.wpGen ObsSem.ct Γ (w₂, ()) m₀ []
        (fun _ _ tr => tr = L) (fun _ _ _ _ _ => False) :=
  Func.ct_noninterference (pub := ()) (aesSubWordCt_isCT Γ m₀) trivial trivial

/-- Conjoined functional correctness + DOIT constant-time for `$aes_sub_word_ct` (`<= std3`). -/
theorem aesSubWordCt_wp_and_ct (Γ : Env) (Γ_ct : WpEnvG LeakTrace) (w : BitVec 64) (m : Mem 64) :
    aesSubWordCtFn.body.wpGen (ObsSem.plain.prod ObsSem.ct) ((WpEnvG.ofEnv Γ).Prod Γ_ct)
      (w, ()) m ((), [])
      (fun (r, ()) m' wt =>
        (r = (subWord (w.setWidth 32)).setWidth 64 ∧ m' = m) ∧ wt.2 = [])
      (fun _ _ _ _ _ => False) := by
  have hwp := aesSubWordCtFn_wp Γ (w, ()) m
    (fun (r, ()) m' => r = (subWord (w.setWidth 32)).setWidth 64 ∧ m' = m)
    (fun _ _ _ _ => False) ⟨rfl, rfl⟩
  have hcomb := Func.wp_and_ct_conj aesSubWordCtFn_wf hwp
    (by simpa using aesSubWordCt_isCT Γ_ct m () w [] trivial)
  exact Func.wpGen_conseq (ObsSem.prod_mono ObsSem.plain_mono ObsSem.ct_mono)
    (fun _ _ _ _ _ _ _ _ h => h) aesSubWordCtFn_wf
    (fun _ _ _ h => h) (fun _ _ _ _ _ ⟨hf, _⟩ => False.elim hf) hcomb

/-- Secret state bundle for `$aes_sbox_bs(q_ptr)`. -/
structure SboxBsSec where
  q : BsWords
  R : Mem 64 → Prop
  m : Mem 64

/-- **2. SmoothCT Unary DOIT Constant-Time for `$aes_sbox_bs` (`<= std3`)**:
leakage trace `load8Leak q_ptr ++ store8Leak q_ptr` depends exclusively on public `q_ptr`. -/
theorem aesSboxBs_isCT (Γ : WpEnvG LeakTrace) :
    Func.IsCT (Pub := BitVec 64) (Sec := SboxBsSec)
      Γ aesSboxBsFn.body
      (fun q_ptr _ => (q_ptr, ()))
      (fun _ sec => sec.m)
      (fun q_ptr sec => (word8Array q_ptr sec.q.toList ⋆ sec.R) sec.m)
      (fun q_ptr => load8Leak q_ptr ++ store8Leak q_ptr) := by
  intro q_ptr sec tr₀ hm
  dsimp only [Func.wpGen, aesSboxBsFn]
  refine load8K_ct q_ptr sec.q.q0 sec.q.q1 sec.q.q2 sec.q.q3
    sec.q.q4 sec.q.q5 sec.q.q6 sec.q.q7 hm _ ?_
  refine bpSboxK_ct sec.q _ ?_
  refine store8K_ct q_ptr _ _ _ _ _ _ _ _ sec.q.toList rfl hm _ fun _ _ => ?_
  simp [wpGen, List.append_assoc]

/-- Two-run noninterference for `$aes_sbox_bs` (`<= std3`). -/
theorem aesSboxBs_noninterference (Γ : WpEnvG LeakTrace) (q_ptr : BitVec 64)
    (sec₁ sec₂ : SboxBsSec)
    (hv₁ : (word8Array q_ptr sec₁.q.toList ⋆ sec₁.R) sec₁.m)
    (hv₂ : (word8Array q_ptr sec₂.q.toList ⋆ sec₂.R) sec₂.m) :
    ∃ L : LeakTrace,
      aesSboxBsFn.body.wpGen ObsSem.ct Γ (q_ptr, ()) sec₁.m []
        (fun _ _ tr => tr = L) (fun _ _ _ _ _ => False) ∧
      aesSboxBsFn.body.wpGen ObsSem.ct Γ (q_ptr, ()) sec₂.m []
        (fun _ _ tr => tr = L) (fun _ _ _ _ _ => False) :=
  Func.ct_noninterference (aesSboxBs_isCT Γ) hv₁ hv₂

/-- Conjoined functional correctness + DOIT constant-time for `$aes_sbox_bs` (`<= std3`). -/
theorem aesSboxBs_wp_and_ct (Γ : Env) (Γ_ct : WpEnvG LeakTrace)
    (q_ptr : BitVec 64) (b0 b1 b2 b3 : AesBlock) (R : Mem 64 → Prop) (m : Mem 64)
    (hm : (word8Array q_ptr (encode4Blocks b0 b1 b2 b3).toList ⋆ R) m) :
    aesSboxBsFn.body.wpGen (ObsSem.plain.prod ObsSem.ct) ((WpEnvG.ofEnv Γ).Prod Γ_ct)
      (q_ptr, ()) m ((), [])
      (fun _ m' wt =>
        (word8Array q_ptr
          (encode4Blocks (subBytes b0) (subBytes b1) (subBytes b2) (subBytes b3)).toList ⋆ R) m' ∧
        wt.2 = load8Leak q_ptr ++ store8Leak q_ptr)
      (fun _ _ _ _ _ => False) := by
  have hcomb := Func.wp_and_ct_conj aesSboxBsFn_wf
    (aesSboxBsFn_wp_blocks Γ q_ptr b0 b1 b2 b3 R m hm)
    (by simpa using aesSboxBs_isCT Γ_ct q_ptr ⟨encode4Blocks b0 b1 b2 b3, R, m⟩ [] hm)
  exact Func.wpGen_conseq (ObsSem.prod_mono ObsSem.plain_mono ObsSem.ct_mono)
    (fun _ _ _ _ _ _ _ _ h => h) aesSboxBsFn_wf
    (fun _ _ _ h => h) (fun _ _ _ _ _ ⟨hf, _⟩ => False.elim hf) hcomb

/-- Secret state bundle for `$aes_store_rk_bs(rk_dst, w01, w23)`. -/
structure StoreRkSec where
  w01 : BitVec 64
  w23 : BitVec 64
  old : List (BitVec 64)
  R : Mem 64 → Prop
  m : Mem 64

/-- **3. SmoothCT Unary DOIT Constant-Time for `$aes_store_rk_bs` (`<= std3`)**. -/
theorem aesStoreRkBs_isCT (Γ : WpEnvG LeakTrace) :
    Func.IsCT (Pub := BitVec 64) (Sec := StoreRkSec)
      Γ aesStoreRkBsFn.body
      (fun rk_dst sec => (rk_dst, sec.w01, sec.w23, ()))
      (fun _ sec => sec.m)
      (fun rk_dst sec => sec.old.length = 8 ∧ (word8Array rk_dst sec.old ⋆ sec.R) sec.m)
      (fun rk_dst => store8Leak rk_dst) := by
  rintro rk_dst sec tr₀ ⟨hold, hm⟩
  dsimp only [Func.wpGen, aesStoreRkBsFn]
  refine interleaveInK_ct sec.w01 sec.w23 _ ?_
  refine ortho8K_ct ⟨_, _, _, _, _, _, _, _⟩ _ ?_
  refine store8K_ct rk_dst _ _ _ _ _ _ _ _ sec.old hold hm _ fun _ _ => ?_
  rfl

/-- Two-run noninterference for `$aes_store_rk_bs` (`<= std3`). -/
theorem aesStoreRkBs_noninterference (Γ : WpEnvG LeakTrace) (rk_dst : BitVec 64)
    (sec₁ sec₂ : StoreRkSec)
    (hv₁ : sec₁.old.length = 8 ∧ (word8Array rk_dst sec₁.old ⋆ sec₁.R) sec₁.m)
    (hv₂ : sec₂.old.length = 8 ∧ (word8Array rk_dst sec₂.old ⋆ sec₂.R) sec₂.m) :
    ∃ L : LeakTrace,
      aesStoreRkBsFn.body.wpGen ObsSem.ct Γ (rk_dst, sec₁.w01, sec₁.w23, ()) sec₁.m []
        (fun _ _ tr => tr = L) (fun _ _ _ _ _ => False) ∧
      aesStoreRkBsFn.body.wpGen ObsSem.ct Γ (rk_dst, sec₂.w01, sec₂.w23, ()) sec₂.m []
        (fun _ _ tr => tr = L) (fun _ _ _ _ _ => False) :=
  Func.ct_noninterference (aesStoreRkBs_isCT Γ) hv₁ hv₂

private theorem callStoreRk_ct_step {rs : List Ty}
    {Q : PostG LeakTrace rs} {X : XPostG LeakTrace} {m : Mem 64} {tr : LeakTrace}
    (rk_buf : BitVec 64) (done : List AesBlock) (remCount : Nat) (remOld : List (BitVec 64))
    (w01 w23 : BitVec 64) {R : Mem 64 → Prop}
    (hfit : 64 * (done.length + (remCount + 1)) ≤ 2 ^ 64)
    (hrem : remOld.length = 8 * (remCount + 1))
    (hm : (word8Array rk_buf (encodeRks done) ⋆
           word8Array (rk_buf + BitVec.ofNat 64 (64 * done.length)) remOld ⋆ R) m)
    (k : Unit → Expr Val (ContG LeakTrace) rs)
    (hk : ∀ m',
      (word8Array rk_buf (encodeRks (done ++ [AesBlock.ofWords64LE w01 w23])) ⋆
       word8Array (rk_buf + BitVec.ofNat 64 (64 * (done.length + 1))) (remOld.drop 8) ⋆ R) m' →
      wpGen ObsSem.ct aesBitslicedCtEnv Q X (k ()) m'
        (tr ++ [.call "aes_store_rk_bs"] ++
          store8Leak (rk_buf + BitVec.ofNat 64 (64 * done.length)))) :
    wpGen ObsSem.ct aesBitslicedCtEnv Q X
      (.call "aes_store_rk_bs" (as := [i64, i64, i64]) (bs := [])
        (.var (rk_buf + BitVec.ofNat 64 (64 * done.length)), .var w01, .var w23, ()) k) m tr := by
  have htakeLen : (remOld.take 8).length = 8 := List.length_take_of_le (by omega)
  have hdropLen : (remOld.drop 8).length = 8 * remCount := by rw [List.length_drop, hrem]; omega
  have hsp : word8Array (rk_buf + BitVec.ofNat 64 (64 * done.length)) remOld =
      (word8Array (rk_buf + BitVec.ofNat 64 (64 * done.length)) (remOld.take 8) ⋆
       word8Array (rk_buf + BitVec.ofNat 64 (64 * (done.length + 1))) (remOld.drop 8)) := by
    conv => lhs; rw [← List.take_append_drop 8 remOld]
    rw [word8Array_append _ (remOld.take 8) (remOld.drop 8)
      (by rw [htakeLen, hdropLen]; omega), htakeLen]
    have haddr : rk_buf + BitVec.ofNat 64 (64 * done.length) + BitVec.ofNat 64 (8 * 8) =
        rk_buf + BitVec.ofNat 64 (64 * (done.length + 1)) := by
      rw [BitVec.add_assoc]; congr 1
      have : 64 * (done.length + 1) = 64 * done.length + 64 := by omega
      rw [this, BitVec.ofNat_add]
    rw [haddr]
  rw [hsp] at hm
  have hmFocus :
      (word8Array (rk_buf + BitVec.ofNat 64 (64 * done.length)) (remOld.take 8) ⋆
       (word8Array rk_buf (encodeRks done) ⋆
        word8Array (rk_buf + BitVec.ofNat 64 (64 * (done.length + 1))) (remOld.drop 8) ⋆ R)) m := by
    framecalc using hm
  refine ⟨fun _ m' tr' =>
      (word8Array (rk_buf + BitVec.ofNat 64 (64 * done.length))
        (encode4Blocks (AesBlock.ofWords64LE w01 w23) (AesBlock.ofWords64LE w01 w23)
          (AesBlock.ofWords64LE w01 w23) (AesBlock.ofWords64LE w01 w23)).toList ⋆
       (word8Array rk_buf (encodeRks done) ⋆
        word8Array (rk_buf + BitVec.ofNat 64 (64 * (done.length + 1))) (remOld.drop 8) ⋆ R)) m' ∧
      tr' = (tr ++ [.call "aes_store_rk_bs"]) ++
        store8Leak (rk_buf + BitVec.ofNat 64 (64 * done.length)),
    fun _ _ _ _ _ => False,
    ⟨remOld.take 8, _, htakeLen, hmFocus, fun m' hm' => ⟨hm', rfl⟩⟩,
    fun () m' tr' ⟨hm', htr'⟩ => ?_,
    fun _ _ _ _ _ hf => False.elim hf⟩
  subst htr'
  have hmComb :
      ((word8Array rk_buf (encodeRks done) ⋆
        word8Array (rk_buf + BitVec.ofNat 64 (8 * (encodeRks done).length))
          (encode4Blocks (AesBlock.ofWords64LE w01 w23) (AesBlock.ofWords64LE w01 w23)
            (AesBlock.ofWords64LE w01 w23) (AesBlock.ofWords64LE w01 w23)).toList) ⋆
       word8Array (rk_buf + BitVec.ofNat 64 (64 * (done.length + 1))) (remOld.drop 8) ⋆ R) m' := by
    rw [encodeRks_length, show 8 * (8 * done.length) = 64 * done.length by omega]
    framecalc using hm'
  rw [← word8Array_append rk_buf (encodeRks done) _
        (by rw [encodeRks_length, BsWords.toList_length]; omega)] at hmComb
  have henc : encodeRks done ++
      (encode4Blocks (AesBlock.ofWords64LE w01 w23) (AesBlock.ofWords64LE w01 w23)
        (AesBlock.ofWords64LE w01 w23) (AesBlock.ofWords64LE w01 w23)).toList =
      encodeRks (done ++ [AesBlock.ofWords64LE w01 w23]) := by
    rw [encodeRks_append]; rfl
  rw [henc] at hmComb
  exact hk m' hmComb

private theorem keyStepStore_ct {rs : List Ty}
    {Q : PostG LeakTrace rs} {X : XPostG LeakTrace} {m : Mem 64} {tr : LeakTrace}
    (rk_buf : BitVec 64) (done : List AesBlock) (remCount : Nat) (remOld : List (BitVec 64))
    (rcon : BitVec 64) (w0 w1 w2 w3 : BitVec 64) {R : Mem 64 → Prop}
    (hfit : 64 * (done.length + (remCount + 1)) ≤ 2 ^ 64)
    (hrem : remOld.length = 8 * (remCount + 1))
    (hm : (word8Array rk_buf (encodeRks done) ⋆
           word8Array (rk_buf + BitVec.ofNat 64 (64 * done.length)) remOld ⋆ R) m)
    (k : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Expr Val (ContG LeakTrace) rs)
    (hk : ∀ (rkNew : AesBlock) u0 u1 u2 u3 m',
      (word8Array rk_buf (encodeRks (done ++ [rkNew])) ⋆
       word8Array (rk_buf + BitVec.ofNat 64 (64 * (done.length + 1))) (remOld.drop 8) ⋆ R) m' →
      wpGen ObsSem.ct aesBitslicedCtEnv Q X (k u0 u1 u2 u3) m'
        (tr ++ ([.call "aes_sub_word_ct", .call "aes_store_rk_bs"] ++
          store8Leak (rk_buf + BitVec.ofNat 64 (64 * done.length))))) :
    wpGen ObsSem.ct aesBitslicedCtEnv Q X
      (aes128KeyStepStoreK rk_buf (BitVec.ofNat 64 (64 * done.length)) rcon
        w0 w1 w2 w3 k) m tr := by
  dsimp only [aes128KeyStepStoreK, callStoreRk4K]
  refine ⟨rfl, rfl, rfl, rfl, rfl, ?_⟩
  refine ⟨fun _ m1 tr1 => m1 = m ∧ tr1 = tr ++ [.call "aes_sub_word_ct"],
    fun _ _ _ _ _ => False,
    fun _ => ⟨rfl, rfl⟩,
    fun ⟨sw, ⟨⟩⟩ m1 tr1 ⟨hm1, htr1⟩ => ?_,
    fun _ _ _ _ _ hf => False.elim hf⟩
  subst hm1; subst htr1
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
  refine callStoreRk_ct_step rk_buf done remCount remOld _ _ hfit hrem hm _ fun m' hm' => ?_
  simpa only [List.append_assoc, List.singleton_append] using hk _ _ _ _ _ m' hm'

private theorem keyStep256A_ct {rs : List Ty}
    {Q : PostG LeakTrace rs} {X : XPostG LeakTrace} {m : Mem 64} {tr : LeakTrace}
    (rk_buf : BitVec 64) (done : List AesBlock) (remCount : Nat) (remOld : List (BitVec 64))
    (rcon : BitVec 64) (w0 w1 w2 w3 w7 : BitVec 64) {R : Mem 64 → Prop}
    (hfit : 64 * (done.length + (remCount + 1)) ≤ 2 ^ 64)
    (hrem : remOld.length = 8 * (remCount + 1))
    (hm : (word8Array rk_buf (encodeRks done) ⋆
           word8Array (rk_buf + BitVec.ofNat 64 (64 * done.length)) remOld ⋆ R) m)
    (k : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Expr Val (ContG LeakTrace) rs)
    (hk : ∀ (rkNew : AesBlock) u0 u1 u2 u3 m',
      (word8Array rk_buf (encodeRks (done ++ [rkNew])) ⋆
       word8Array (rk_buf + BitVec.ofNat 64 (64 * (done.length + 1))) (remOld.drop 8) ⋆ R) m' →
      wpGen ObsSem.ct aesBitslicedCtEnv Q X (k u0 u1 u2 u3) m'
        (tr ++ ([.call "aes_sub_word_ct", .call "aes_store_rk_bs"] ++
          store8Leak (rk_buf + BitVec.ofNat 64 (64 * done.length))))) :
    wpGen ObsSem.ct aesBitslicedCtEnv Q X
      (aes256KeyStepAStoreK rk_buf (BitVec.ofNat 64 (64 * done.length)) rcon
        w0 w1 w2 w3 w7 k) m tr := by
  dsimp only [aes256KeyStepAStoreK, callStoreRk4K]
  refine ⟨rfl, rfl, rfl, rfl, rfl, ?_⟩
  refine ⟨fun _ m1 tr1 => m1 = m ∧ tr1 = tr ++ [.call "aes_sub_word_ct"],
    fun _ _ _ _ _ => False,
    fun _ => ⟨rfl, rfl⟩,
    fun ⟨sw, ⟨⟩⟩ m1 tr1 ⟨hm1, htr1⟩ => ?_,
    fun _ _ _ _ _ hf => False.elim hf⟩
  subst hm1; subst htr1
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
  refine callStoreRk_ct_step rk_buf done remCount remOld _ _ hfit hrem hm _ fun m' hm' => ?_
  simpa only [List.append_assoc, List.singleton_append] using hk _ _ _ _ _ m' hm'

private theorem keyStep256B_ct {rs : List Ty}
    {Q : PostG LeakTrace rs} {X : XPostG LeakTrace} {m : Mem 64} {tr : LeakTrace}
    (rk_buf : BitVec 64) (done : List AesBlock) (remCount : Nat) (remOld : List (BitVec 64))
    (w4 w5 w6 w7 u3 : BitVec 64) {R : Mem 64 → Prop}
    (hfit : 64 * (done.length + (remCount + 1)) ≤ 2 ^ 64)
    (hrem : remOld.length = 8 * (remCount + 1))
    (hm : (word8Array rk_buf (encodeRks done) ⋆
           word8Array (rk_buf + BitVec.ofNat 64 (64 * done.length)) remOld ⋆ R) m)
    (k : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Expr Val (ContG LeakTrace) rs)
    (hk : ∀ (rkNew : AesBlock) u4 u5 u6 u7 m',
      (word8Array rk_buf (encodeRks (done ++ [rkNew])) ⋆
       word8Array (rk_buf + BitVec.ofNat 64 (64 * (done.length + 1))) (remOld.drop 8) ⋆ R) m' →
      wpGen ObsSem.ct aesBitslicedCtEnv Q X (k u4 u5 u6 u7) m'
        (tr ++ ([.call "aes_sub_word_ct", .call "aes_store_rk_bs"] ++
          store8Leak (rk_buf + BitVec.ofNat 64 (64 * done.length))))) :
    wpGen ObsSem.ct aesBitslicedCtEnv Q X
      (aes256KeyStepBStoreK rk_buf (BitVec.ofNat 64 (64 * done.length))
        w4 w5 w6 w7 u3 k) m tr := by
  dsimp only [aes256KeyStepBStoreK, callStoreRk4K]
  refine ⟨fun _ m1 tr1 => m1 = m ∧ tr1 = tr ++ [.call "aes_sub_word_ct"],
    fun _ _ _ _ _ => False,
    fun _ => ⟨rfl, rfl⟩,
    fun ⟨sw, ⟨⟩⟩ m1 tr1 ⟨hm1, htr1⟩ => ?_,
    fun _ _ _ _ _ hf => False.elim hf⟩
  subst hm1; subst htr1
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
  refine callStoreRk_ct_step rk_buf done remCount remOld _ _ hfit hrem hm _ fun m' hm' => ?_
  simpa only [List.append_assoc, List.singleton_append] using hk _ _ _ _ _ m' hm'

/-- Secret state bundle for `$aes128_expand_key(rk_buf, key_ptr)`. -/
structure ExpandKey128Sec where
  key : AesBlock
  old : List (BitVec 64)
  R : Mem 64 → Prop
  m : Mem 64

/-- **4a. SmoothCT Unary DOIT Constant-Time for `$aes128_expand_key` (`<= std3`)**:
leakage trace `aes128ExpandKeyLeak rk_buf key_ptr` is 100% independent of secret `key`. -/
theorem aes128ExpandKey_isCT :
    Func.IsCT (Pub := BitVec 64 × BitVec 64) (Sec := ExpandKey128Sec)
      aesBitslicedCtEnv aes128ExpandKeyFn.body
      (fun (rk_buf, key_ptr) _ => (rk_buf, key_ptr, ()))
      (fun _ sec => sec.m)
      (fun (rk_buf, key_ptr) sec =>
        sec.old.length = 88 ∧
        (word8Array rk_buf sec.old ⋆
         word8Array key_ptr [sec.key.toWords64LE.1, sec.key.toWords64LE.2] ⋆ sec.R) sec.m)
      (fun (rk_buf, key_ptr) => aes128ExpandKeyLeak rk_buf key_ptr) := by
  rintro ⟨rk_buf, key_ptr⟩ sec tr₀ ⟨hold, hm⟩
  dsimp only [Func.wpGen, aes128ExpandKeyFn]
  have hmKey : (word8Array key_ptr [sec.key.toWords64LE.1, sec.key.toWords64LE.2] ⋆
      (word8Array rk_buf sec.old ⋆ sec.R)) sec.m := by framecalc using hm
  have l0 := load_word8Array (i := 0) (by simp) hmKey
  have l1 := load_word8Array (i := 1) (by simp) hmKey
  simp only [Nat.mul_zero, BitVec.add_zero, List.getElem_cons_zero,
    List.getElem_cons_succ] at l0 l1
  refine ⟨sec.key.toWords64LE.1, l0, rfl, sec.key.toWords64LE.2, l1, rfl, rfl, rfl, rfl, ?_⟩
  have hm0 : (word8Array rk_buf (encodeRks []) ⋆
      word8Array (rk_buf + BitVec.ofNat 64 (64 * ([] : List AesBlock).length)) sec.old ⋆
      (word8Array key_ptr [sec.key.toWords64LE.1, sec.key.toWords64LE.2] ⋆ sec.R)) sec.m := by
    simp only [encodeRks_nil, word8Array_nil, List.length_nil, Nat.mul_zero, BitVec.add_zero]
    framecalc using hm
  have h00 := callStoreRk_ct_step (rs := [])
    (Q := fun _ _ tr => tr = tr₀ ++ aes128ExpandKeyLeak rk_buf key_ptr)
    (X := fun _ _ _ _ _ => False) (tr := (tr₀ ++ [.load i64 key_ptr]) ++ [.load i64 (key_ptr + 8)])
    rk_buf [] 10 sec.old sec.key.toWords64LE.1 sec.key.toWords64LE.2
    (by simp) (by omega) hm0
  simp only [List.length_nil, Nat.mul_zero, BitVec.ofNat_eq_ofNat, BitVec.add_zero] at h00
  refine h00 _ fun m0 hm0' => ?_
  let rk0 := AesBlock.ofWords64LE sec.key.toWords64LE.1 sec.key.toWords64LE.2
  change (word8Array rk_buf (encodeRks [rk0]) ⋆ _ ⋆ _) m0 at hm0'
  let o1 := sec.old.drop 8; let o2 := o1.drop 8; let o3 := o2.drop 8; let o4 := o3.drop 8
  let o5 := o4.drop 8; let o6 := o5.drop 8; let o7 := o6.drop 8; let o8 := o7.drop 8
  let o9 := o8.drop 8; let o10 := o9.drop 8
  refine keyStepStore_ct rk_buf [rk0] 9 o1 _ _ _ _ _ (by simp) (by simp [o1, hold]) hm0' _
    fun rk1 _ _ _ _ m1 hm1 => ?_
  refine keyStepStore_ct rk_buf [rk0, rk1] 8 o2 _ _ _ _ _ (by simp) (by simp [o2, o1, hold]) hm1 _
    fun rk2 _ _ _ _ m2 hm2 => ?_
  refine keyStepStore_ct rk_buf [rk0, rk1, rk2] 7 o3 _ _ _ _ _
    (by simp) (by simp [o3, o2, o1, hold]) hm2 _ fun rk3 _ _ _ _ m3 hm3 => ?_
  refine keyStepStore_ct rk_buf [rk0, rk1, rk2, rk3] 6 o4 _ _ _ _ _
    (by simp) (by simp [o4, o3, o2, o1, hold]) hm3 _ fun rk4 _ _ _ _ m4 hm4 => ?_
  refine keyStepStore_ct rk_buf [rk0, rk1, rk2, rk3, rk4] 5 o5 _ _ _ _ _
    (by simp) (by simp [o5, o4, o3, o2, o1, hold]) hm4 _ fun rk5 _ _ _ _ m5 hm5 => ?_
  refine keyStepStore_ct rk_buf [rk0, rk1, rk2, rk3, rk4, rk5] 4 o6 _ _ _ _ _
    (by simp) (by simp [o6, o5, o4, o3, o2, o1, hold]) hm5 _ fun rk6 _ _ _ _ m6 hm6 => ?_
  refine keyStepStore_ct rk_buf [rk0, rk1, rk2, rk3, rk4, rk5, rk6] 3 o7 _ _ _ _ _
    (by simp) (by simp [o7, o6, o5, o4, o3, o2, o1, hold]) hm6 _ fun rk7 _ _ _ _ m7 hm7 => ?_
  refine keyStepStore_ct rk_buf [rk0, rk1, rk2, rk3, rk4, rk5, rk6, rk7] 2 o8 _ _ _ _ _
    (by simp) (by simp [o8, o7, o6, o5, o4, o3, o2, o1, hold]) hm7 _ fun rk8 _ _ _ _ m8 hm8 => ?_
  refine keyStepStore_ct rk_buf [rk0, rk1, rk2, rk3, rk4, rk5, rk6, rk7, rk8] 1 o9 _ _ _ _ _
    (by simp) (by simp [o9, o8, o7, o6, o5, o4, o3, o2, o1, hold]) hm8 _
    fun rk9 _ _ _ _ m9 hm9 => ?_
  refine keyStepStore_ct rk_buf
    [rk0, rk1, rk2, rk3, rk4, rk5, rk6, rk7, rk8, rk9] 0 o10 _ _ _ _ _
    (by simp) (by simp [o10, o9, o8, o7, o6, o5, o4, o3, o2, o1, hold]) hm9 _
    fun _ _ _ _ _ _ _ => ?_
  simp [wpGen, aes128ExpandKeyLeak, aes128KeyStepsLeak, List.append_assoc]

/-- Two-run noninterference for `$aes128_expand_key` (`<= std3`). -/
theorem aes128ExpandKey_noninterference (rk_buf key_ptr : BitVec 64)
    (sec₁ sec₂ : ExpandKey128Sec)
    (hv₁ : sec₁.old.length = 88 ∧
      (word8Array rk_buf sec₁.old ⋆
       word8Array key_ptr [sec₁.key.toWords64LE.1, sec₁.key.toWords64LE.2] ⋆ sec₁.R) sec₁.m)
    (hv₂ : sec₂.old.length = 88 ∧
      (word8Array rk_buf sec₂.old ⋆
       word8Array key_ptr [sec₂.key.toWords64LE.1, sec₂.key.toWords64LE.2] ⋆ sec₂.R) sec₂.m) :
    ∃ L : LeakTrace,
      aes128ExpandKeyFn.body.wpGen ObsSem.ct aesBitslicedCtEnv (rk_buf, key_ptr, ()) sec₁.m []
        (fun _ _ tr => tr = L) (fun _ _ _ _ _ => False) ∧
      aes128ExpandKeyFn.body.wpGen ObsSem.ct aesBitslicedCtEnv (rk_buf, key_ptr, ()) sec₂.m []
        (fun _ _ tr => tr = L) (fun _ _ _ _ _ => False) :=
  Func.ct_noninterference (pub := (rk_buf, key_ptr)) aes128ExpandKey_isCT hv₁ hv₂

/-- Secret state bundle for `$aes256_expand_key(rk_buf, key_ptr)`. -/
structure ExpandKey256Sec where
  key : Aes256Key
  old : List (BitVec 64)
  R : Mem 64 → Prop
  m : Mem 64

/-- **4b. SmoothCT Unary DOIT Constant-Time for `$aes256_expand_key` (`<= std3`)**. -/
theorem aes256ExpandKey_isCT :
    Func.IsCT (Pub := BitVec 64 × BitVec 64) (Sec := ExpandKey256Sec)
      aesBitslicedCtEnv aes256ExpandKeyFn.body
      (fun (rk_buf, key_ptr) _ => (rk_buf, key_ptr, ()))
      (fun _ sec => sec.m)
      (fun (rk_buf, key_ptr) sec =>
        sec.old.length = 120 ∧
        (word8Array rk_buf sec.old ⋆
         word8Array key_ptr
           [sec.key.lo.toWords64LE.1, sec.key.lo.toWords64LE.2,
            sec.key.hi.toWords64LE.1, sec.key.hi.toWords64LE.2] ⋆ sec.R) sec.m)
      (fun (rk_buf, key_ptr) => aes256ExpandKeyLeak rk_buf key_ptr) := by
  rintro ⟨rk_buf, key_ptr⟩ sec tr₀ ⟨hold, hm⟩
  dsimp only [Func.wpGen, aes256ExpandKeyFn]
  let kw := [sec.key.lo.toWords64LE.1, sec.key.lo.toWords64LE.2,
             sec.key.hi.toWords64LE.1, sec.key.hi.toWords64LE.2]
  have hmKey : (word8Array key_ptr kw ⋆ (word8Array rk_buf sec.old ⋆ sec.R)) sec.m := by
    framecalc using hm
  have l0 := load_word8Array (i := 0) (by simp [kw]) hmKey
  have l1 := load_word8Array (i := 1) (by simp [kw]) hmKey
  have l2 := load_word8Array (i := 2) (by simp [kw]) hmKey
  have l3 := load_word8Array (i := 3) (by simp [kw]) hmKey
  simp only [kw, Nat.mul_zero, BitVec.add_zero, List.getElem_cons_zero,
    List.getElem_cons_succ] at l0 l1 l2 l3
  refine ⟨sec.key.lo.toWords64LE.1, l0, rfl, sec.key.lo.toWords64LE.2, l1, rfl,
          sec.key.hi.toWords64LE.1, l2, rfl, sec.key.hi.toWords64LE.2, l3,
          rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
  have hm0 : (word8Array rk_buf (encodeRks []) ⋆
      word8Array (rk_buf + BitVec.ofNat 64 (64 * ([] : List AesBlock).length)) sec.old ⋆
      (word8Array key_ptr kw ⋆ sec.R)) sec.m := by
    simp only [encodeRks_nil, word8Array_nil, List.length_nil, Nat.mul_zero, BitVec.add_zero]
    framecalc using hm
  have h00 := callStoreRk_ct_step (rs := [])
    (Q := fun _ _ tr => tr = tr₀ ++ aes256ExpandKeyLeak rk_buf key_ptr)
    (X := fun _ _ _ _ _ => False)
    (tr := (((tr₀ ++ [.load i64 key_ptr]) ++ [.load i64 (key_ptr + 8)]) ++
      [.load i64 (key_ptr + 16)]) ++ [.load i64 (key_ptr + 24)])
    rk_buf [] 14 sec.old sec.key.lo.toWords64LE.1 sec.key.lo.toWords64LE.2
    (by simp) (by omega) hm0
  simp only [List.length_nil, Nat.mul_zero, BitVec.ofNat_eq_ofNat, BitVec.add_zero] at h00
  refine h00 _ fun m0 hm0' => ?_
  let rk0 := AesBlock.ofWords64LE sec.key.lo.toWords64LE.1 sec.key.lo.toWords64LE.2
  change (word8Array rk_buf (encodeRks [rk0]) ⋆ _ ⋆ _) m0 at hm0'
  refine ⟨rfl, ?_⟩
  refine callStoreRk_ct_step rk_buf [rk0] 13 (sec.old.drop 8) _ _
    (by simp) (by simp [hold]) hm0' _ fun m1 hm1 => ?_
  let rk1 := AesBlock.ofWords64LE sec.key.hi.toWords64LE.1 sec.key.hi.toWords64LE.2
  change (word8Array rk_buf (encodeRks [rk0, rk1]) ⋆ _ ⋆ _) m1 at hm1
  let o1 := sec.old.drop 8; let o2 := o1.drop 8; let o3 := o2.drop 8; let o4 := o3.drop 8
  let o5 := o4.drop 8; let o6 := o5.drop 8; let o7 := o6.drop 8; let o8 := o7.drop 8
  let o9 := o8.drop 8; let o10 := o9.drop 8; let o11 := o10.drop 8; let o12 := o11.drop 8
  let o13 := o12.drop 8; let o14 := o13.drop 8
  refine keyStep256A_ct rk_buf [rk0, rk1] 12 o2 _ _ _ _ _ _
    (by simp) (by simp [o2, o1, hold]) hm1 _ fun rk2 _ _ _ _ m2 hm2 => ?_
  refine keyStep256B_ct rk_buf [rk0, rk1, rk2] 11 o3 _ _ _ _ _
    (by simp) (by simp [o3, o2, o1, hold]) hm2 _ fun rk3 _ _ _ _ m3 hm3 => ?_
  refine keyStep256A_ct rk_buf [rk0, rk1, rk2, rk3] 10 o4 _ _ _ _ _ _
    (by simp) (by simp [o4, o3, o2, o1, hold]) hm3 _ fun rk4 _ _ _ _ m4 hm4 => ?_
  refine keyStep256B_ct rk_buf [rk0, rk1, rk2, rk3, rk4] 9 o5 _ _ _ _ _
    (by simp) (by simp [o5, o4, o3, o2, o1, hold]) hm4 _ fun rk5 _ _ _ _ m5 hm5 => ?_
  refine keyStep256A_ct rk_buf [rk0, rk1, rk2, rk3, rk4, rk5] 8 o6 _ _ _ _ _ _
    (by simp) (by simp [o6, o5, o4, o3, o2, o1, hold]) hm5 _ fun rk6 _ _ _ _ m6 hm6 => ?_
  refine keyStep256B_ct rk_buf [rk0, rk1, rk2, rk3, rk4, rk5, rk6] 7 o7 _ _ _ _ _
    (by simp) (by simp [o7, o6, o5, o4, o3, o2, o1, hold]) hm6 _ fun rk7 _ _ _ _ m7 hm7 => ?_
  refine keyStep256A_ct rk_buf [rk0, rk1, rk2, rk3, rk4, rk5, rk6, rk7] 6 o8 _ _ _ _ _ _
    (by simp) (by simp [o8, o7, o6, o5, o4, o3, o2, o1, hold]) hm7 _ fun rk8 _ _ _ _ m8 hm8 => ?_
  refine keyStep256B_ct rk_buf [rk0, rk1, rk2, rk3, rk4, rk5, rk6, rk7, rk8] 5 o9 _ _ _ _ _
    (by simp) (by simp [o9, o8, o7, o6, o5, o4, o3, o2, o1, hold]) hm8 _
    fun rk9 _ _ _ _ m9 hm9 => ?_
  refine keyStep256A_ct rk_buf [rk0, rk1, rk2, rk3, rk4, rk5, rk6, rk7, rk8, rk9] 4 o10 _ _ _ _ _ _
    (by simp) (by simp [o10, o9, o8, o7, o6, o5, o4, o3, o2, o1, hold]) hm9 _
    fun rk10 _ _ _ _ m10 hm10 => ?_
  refine keyStep256B_ct rk_buf
    [rk0, rk1, rk2, rk3, rk4, rk5, rk6, rk7, rk8, rk9, rk10] 3 o11 _ _ _ _ _
    (by simp) (by simp [o11, o10, o9, o8, o7, o6, o5, o4, o3, o2, o1, hold]) hm10 _
    fun rk11 _ _ _ _ m11 hm11 => ?_
  refine keyStep256A_ct rk_buf
    [rk0, rk1, rk2, rk3, rk4, rk5, rk6, rk7, rk8, rk9, rk10, rk11] 2 o12 _ _ _ _ _ _
    (by simp) (by simp [o12, o11, o10, o9, o8, o7, o6, o5, o4, o3, o2, o1, hold]) hm11 _
    fun rk12 _ _ _ _ m12 hm12 => ?_
  refine keyStep256B_ct rk_buf
    [rk0, rk1, rk2, rk3, rk4, rk5, rk6, rk7, rk8, rk9, rk10, rk11, rk12] 1 o13 _ _ _ _ _
    (by simp) (by simp [o13, o12, o11, o10, o9, o8, o7, o6, o5, o4, o3, o2, o1, hold]) hm12 _
    fun rk13 _ _ _ _ m13 hm13 => ?_
  refine keyStep256A_ct rk_buf
    [rk0, rk1, rk2, rk3, rk4, rk5, rk6, rk7, rk8, rk9, rk10, rk11, rk12, rk13] 0 o14 _ _ _ _ _ _
    (by simp) (by simp [o14, o13, o12, o11, o10, o9, o8, o7, o6, o5, o4, o3, o2, o1, hold]) hm13 _
    fun _ _ _ _ _ _ _ => ?_
  simp [wpGen, aes256ExpandKeyLeak, aes128KeyStepsLeak, List.append_assoc]

/-- Two-run noninterference for `$aes256_expand_key` (`<= std3`). -/
theorem aes256ExpandKey_noninterference (rk_buf key_ptr : BitVec 64)
    (sec₁ sec₂ : ExpandKey256Sec)
    (hv₁ : sec₁.old.length = 120 ∧
      (word8Array rk_buf sec₁.old ⋆
       word8Array key_ptr
         [sec₁.key.lo.toWords64LE.1, sec₁.key.lo.toWords64LE.2,
          sec₁.key.hi.toWords64LE.1, sec₁.key.hi.toWords64LE.2] ⋆ sec₁.R) sec₁.m)
    (hv₂ : sec₂.old.length = 120 ∧
      (word8Array rk_buf sec₂.old ⋆
       word8Array key_ptr
         [sec₂.key.lo.toWords64LE.1, sec₂.key.lo.toWords64LE.2,
          sec₂.key.hi.toWords64LE.1, sec₂.key.hi.toWords64LE.2] ⋆ sec₂.R) sec₂.m) :
    ∃ L : LeakTrace,
      aes256ExpandKeyFn.body.wpGen ObsSem.ct aesBitslicedCtEnv (rk_buf, key_ptr, ()) sec₁.m []
        (fun _ _ tr => tr = L) (fun _ _ _ _ _ => False) ∧
      aes256ExpandKeyFn.body.wpGen ObsSem.ct aesBitslicedCtEnv (rk_buf, key_ptr, ()) sec₂.m []
        (fun _ _ tr => tr = L) (fun _ _ _ _ _ => False) :=
  Func.ct_noninterference (pub := (rk_buf, key_ptr)) aes256ExpandKey_isCT hv₁ hv₂

/-- Secret state bundle for `$aes_encrypt_4blocks_rounds`. -/
structure Encrypt4RoundsSec where
  rk0 : AesBlock
  rkFin : AesBlock
  mid : List AesBlock
  b0 : AesBlock
  b1 : AesBlock
  b2 : AesBlock
  b3 : AesBlock
  oldOut : List (BitVec 64)
  R : Mem 64 → Prop
  m : Mem 64

private theorem word8Array_encodeRks_focus_ct (base : BitVec 64) (rks : List AesBlock) (idx : Nat)
    (hidx : idx < rks.length) (hfit : 64 * rks.length ≤ 2 ^ 64) :
    ∃ F : Mem 64 → Prop,
      word8Array base (encodeRks rks) =
        (word8Array (base + BitVec.ofNat 64 (64 * idx))
          (encode4Blocks rks[idx] rks[idx] rks[idx] rks[idx]).toList ⋆ F) := by
  have hsp : rks = rks.take idx ++ (rks[idx] :: rks.drop (idx + 1)) := by
    rw [← List.drop_eq_getElem_cons hidx, List.take_append_drop]
  have htk : (rks.take idx).length = idx := List.length_take_of_le (by omega)
  have hdr : (rks.drop (idx + 1)).length = rks.length - (idx + 1) := List.length_drop
  refine ⟨word8Array base (encodeRks (rks.take idx)) ⋆
    word8Array (base + BitVec.ofNat 64 (64 * idx) + 64#64) (encodeRks (rks.drop (idx + 1))), ?_⟩
  conv => lhs; rw [hsp]
  rw [encodeRks_append, encodeRks_cons,
      word8Array_append base (encodeRks (rks.take idx)) _
        (by rw [encodeRks_length, htk, List.length_append, BsWords.toList_length,
                encodeRks_length, hdr]; omega),
      encodeRks_length, htk, show 8 * (8 * idx) = 64 * idx by omega,
      word8Array_append (base + BitVec.ofNat 64 (64 * idx)) _ _
        (by rw [BsWords.toList_length, encodeRks_length, hdr]; omega),
      BsWords.toList_length]
  funext m; apply propext; constructor <;> (intro h; framecalc using h)

/-- **5a. SmoothCT Unary DOIT Constant-Time for `$aes_encrypt_4blocks_rounds` (`<= std3`)**:
leakage trace `aesEncrypt4RoundsLeak out_ptr rk_buf pt_ptr midN` depends solely on public pointers
and round count `midN`, never on secret round keys or secret 4-block plaintext. -/
theorem aesEncrypt4BlocksRounds_isCT (Γ : WpEnvG LeakTrace) :
    Func.IsCT (Pub := BitVec 64 × BitVec 64 × BitVec 64 × Nat) (Sec := Encrypt4RoundsSec)
      Γ aesEncrypt4BlocksRoundsFn.body
      (fun (out_ptr, rk_buf, pt_ptr, midN) _ => (out_ptr, rk_buf, pt_ptr, BitVec.ofNat 64 midN, ()))
      (fun _ sec => sec.m)
      (fun (out_ptr, rk_buf, pt_ptr, midN) sec =>
        let rks := sec.rk0 :: (sec.mid ++ [sec.rkFin])
        1 ≤ midN ∧ midN ≤ 32 ∧ sec.mid.length = midN ∧ sec.oldOut.length = 8 ∧
        (word8Array out_ptr sec.oldOut ⋆ word8Array rk_buf (encodeRks rks) ⋆
         word8Array pt_ptr (blocks4Words sec.b0 sec.b1 sec.b2 sec.b3) ⋆ sec.R) sec.m)
      (fun (out_ptr, rk_buf, pt_ptr, midN) =>
        aesEncrypt4RoundsLeak out_ptr rk_buf pt_ptr midN) := by
  rintro ⟨out_ptr, rk_buf, pt_ptr, midN⟩ sec tr₀ ⟨hge1, hle32, hmidLen, hold, hm⟩
  let rks := sec.rk0 :: (sec.mid ++ [sec.rkFin])
  have hrksLen : rks.length = midN + 2 := by simp [rks, hmidLen]
  have hrksFit : 64 * rks.length ≤ 2 ^ 64 := by omega
  dsimp only [Func.wpGen, aesEncrypt4BlocksRoundsFn]
  have hmPt : (word8Array pt_ptr (blocks4Words sec.b0 sec.b1 sec.b2 sec.b3) ⋆
      (word8Array out_ptr sec.oldOut ⋆ word8Array rk_buf (encodeRks rks) ⋆ sec.R)) sec.m := by
    framecalc using hm
  refine load8K_ct pt_ptr _ _ _ _ _ _ _ _ hmPt _ ?_
  refine interleaveInK_ct _ _ _ ?_
  refine interleaveInK_ct _ _ _ ?_
  refine interleaveInK_ct _ _ _ ?_
  refine interleaveInK_ct _ _ _ ?_
  refine ortho8K_ct ⟨_, _, _, _, _, _, _, _⟩ _ ?_
  obtain ⟨F0, hF0⟩ := word8Array_encodeRks_focus_ct rk_buf rks 0 (by omega) hrksFit
  have hmRk0 : (word8Array rk_buf (encode4Blocks sec.rk0 sec.rk0 sec.rk0 sec.rk0).toList ⋆
      (F0 ⋆ word8Array out_ptr sec.oldOut ⋆
       word8Array pt_ptr (blocks4Words sec.b0 sec.b1 sec.b2 sec.b3) ⋆ sec.R)) sec.m := by
    have hm0 := hm; rw [hF0] at hm0
    simp only [rks, Nat.mul_zero, BitVec.add_zero, List.getElem_cons_zero] at hm0
    framecalc using hm0
  refine xorRkMemK_ct ⟨_, _, _, _, _, _, _, _⟩ (encode4Blocks sec.rk0 sec.rk0 sec.rk0 sec.rk0)
    rk_buf hmRk0 _ ?_
  dsimp only
  refine ⟨rfl, ?_⟩
  let trInit := (tr₀ ++ load8Leak pt_ptr) ++ load8Leak rk_buf
  refine wpGen_loop_break_group
    (fun (_, _, _, _, _, _, _, _, rk_fin, ()) m' tr' =>
      m' = sec.m ∧
      rk_fin = rk_buf + BitVec.ofNat 64 (64 * (midN + 1)) ∧
      tr' = trInit ++ aesMidRoundsLeak midN (rk_buf + 64))
    (fun n (_, _, _, _, _, _, _, _, rkp, rem, ()) m' tr' =>
      m' = sec.m ∧ 1 ≤ n ∧ n ≤ midN ∧
      rem = BitVec.ofNat 64 n ∧
      rkp = rk_buf + BitVec.ofNat 64 (64 * (midN - n + 1)) ∧
      tr' ++ aesMidRoundsLeak n rkp = trInit ++ aesMidRoundsLeak midN (rk_buf + 64))
    ?_ ?_ ?_
  · rintro _ ⟨f0, f1, f2, f3, f4, f5, f6, f7, rk_fin, ⟨⟩⟩ m' tr' ⟨hmEq, hrkEq, htrEq⟩
    subst hmEq; subst hrkEq; subst htrEq
    dsimp only [Blocks.get_here]
    refine bpSboxK_ct ⟨f0, f1, f2, f3, f4, f5, f6, f7⟩ _ ?_
    refine shiftRowsK_ct _ _ ?_
    obtain ⟨Ffin, hFfin⟩ := word8Array_encodeRks_focus_ct rk_buf rks (midN + 1) (by omega) hrksFit
    have hmFin : (word8Array (rk_buf + BitVec.ofNat 64 (64 * (midN + 1)))
        (encode4Blocks rks[midN + 1] rks[midN + 1] rks[midN + 1] rks[midN + 1]).toList ⋆
        (Ffin ⋆ word8Array out_ptr sec.oldOut ⋆
         word8Array pt_ptr (blocks4Words sec.b0 sec.b1 sec.b2 sec.b3) ⋆ sec.R)) sec.m := by
      have hm1 := hm; rw [hFfin] at hm1; framecalc using hm1
    refine xorRkMemK_ct _ _ _ hmFin _ ?_
    refine ortho8K_ct ⟨_, _, _, _, _, _, _, _⟩ _ ?_
    refine interleaveOutK_ct _ _ _ ?_
    refine interleaveOutK_ct _ _ _ ?_
    refine interleaveOutK_ct _ _ _ ?_
    refine interleaveOutK_ct _ _ _ ?_
    have hmOut : (word8Array out_ptr sec.oldOut ⋆
        (word8Array rk_buf (encodeRks rks) ⋆
         word8Array pt_ptr (blocks4Words sec.b0 sec.b1 sec.b2 sec.b3) ⋆ sec.R)) sec.m := by
      framecalc using hm
    refine store8K_ct out_ptr _ _ _ _ _ _ _ _ sec.oldOut hold hmOut _ fun _ _ => ?_
    simp [wpGen, trInit, aesEncrypt4RoundsLeak, List.append_assoc]
  · rintro B L n ⟨r0, r1, r2, r3, r4, r5, r6, r7, rkp, rem, ⟨⟩⟩ m' tr' hB hL
      ⟨hmEq, hn1, hnLe, hremEq, hrkpEq, htrInv⟩
    subst hmEq; subst hremEq; subst hrkpEq
    dsimp only [Blocks.get_here]
    let done := midN - n
    refine bpSboxK_ct ⟨r0, r1, r2, r3, r4, r5, r6, r7⟩ _ ?_
    refine shiftRowsK_ct _ _ ?_
    refine mixColumnsK_ct _ _ ?_
    obtain ⟨Fcur, hFcur⟩ := word8Array_encodeRks_focus_ct rk_buf rks (done + 1) (by omega) hrksFit
    have hmCur : (word8Array (rk_buf + BitVec.ofNat 64 (64 * (done + 1)))
        (encode4Blocks rks[done + 1] rks[done + 1] rks[done + 1] rks[done + 1]).toList ⋆
        (Fcur ⋆ word8Array out_ptr sec.oldOut ⋆
         word8Array pt_ptr (blocks4Words sec.b0 sec.b1 sec.b2 sec.b3) ⋆ sec.R)) sec.m := by
      have hm1 := hm; rw [hFcur] at hm1; framecalc using hm1
    refine xorRkMemK_ct _ _ _ hmCur _ ?_
    dsimp only [wpGen, Op.wp, OpCode.wp, ObsSem.ct, vals, Arg.val, lift2, liftCmp, Ty.hasFloat]
    simp only [evalBits_ne_bne]
    have hsub : BitVec.ofNat 64 n - (1 : BitVec 64) = BitVec.ofNat 64 (n - 1) := by
      apply BitVec.eq_of_toNat_eq; simp; omega
    have hptr : rk_buf + BitVec.ofNat 64 (64 * (done + 1)) + (64 : BitVec 64) =
        rk_buf + BitVec.ofNat 64 (64 * (done + 2)) := by
      rw [BitVec.add_assoc]; congr 1
      have : 64 * (done + 2) = 64 * (done + 1) + 64 := by omega
      rw [this, BitVec.ofNat_add]; rfl
    refine ⟨rfl, rfl, rfl, fun hne => ?_, fun heq => ?_⟩
    · rcases n with _ | _ | k
      · omega
      · exact absurd rfl (bne_iff_ne.mp hne)
      · have hcond : (BitVec.ofNat 64 (k + 2) - 1 != 0) = true := by
          rw [hsub]; simp [bne_iff_ne]
          intro hz
          have := congrArg BitVec.toNat hz
          simp [Nat.mod_eq_of_lt (show k + 1 < 2 ^ 64 by omega)] at this
        rw [hcond, hsub, hptr]
        have hd2 : done + 2 = midN - (k + 1) + 1 := by omega
        refine hL (k + 1) _ sec.m _ (by omega) ⟨rfl, by omega, by omega, rfl, by rw [hd2], ?_⟩
        dsimp only [aesMidRoundsLeak] at htrInv
        rw [hptr] at htrInv
        simpa only [List.append_assoc] using htrInv
    · rcases n with _ | _ | k
      · omega
      · have hcond : (BitVec.ofNat 64 1 - 1 != 0) = false := rfl
        rw [hcond, hptr]
        have hd2 : done + 2 = midN + 1 := by omega
        refine hB _ sec.m _ ⟨rfl, by rw [hd2], ?_⟩
        dsimp only [aesMidRoundsLeak] at htrInv
        simpa only [List.append_assoc] using htrInv
      · exfalso
        have hz : BitVec.ofNat 64 (k + 1) = 0 := by
          rw [hsub] at heq; exact bne_eq_false_iff_eq.mp heq
        have := congrArg BitVec.toNat hz
        simp [Nat.mod_eq_of_lt (show k + 1 < 2 ^ 64 by omega)] at this
  · intro _ L _ hL
    dsimp only [wpGen, ObsSem.ct, vals, Arg.val, lift2]
    have h64 : rk_buf + (64 : BitVec 64) = rk_buf + BitVec.ofNat 64 (64 * (midN - midN + 1)) := by
      simp
    exact hL midN _ sec.m trInit ⟨rfl, hge1, Nat.le_refl _, rfl, h64, rfl⟩

/-- Secret state bundle for `$aes128_encrypt_4blocks(out_ptr, rk_buf, pt_ptr)`. -/
structure Encrypt4Aes128Sec where
  key : AesBlock
  b0 : AesBlock
  b1 : AesBlock
  b2 : AesBlock
  b3 : AesBlock
  oldOut : List (BitVec 64)
  R : Mem 64 → Prop
  m : Mem 64

/-- **5b. SmoothCT Unary DOIT Constant-Time for `$aes128_encrypt_4blocks` (`<= std3`)**. -/
theorem aes128Encrypt4Blocks_isCT :
    Func.IsCT (Pub := BitVec 64 × BitVec 64 × BitVec 64) (Sec := Encrypt4Aes128Sec)
      aesBitslicedCtEnv aes128Encrypt4BlocksFn.body
      (fun (out_ptr, rk_buf, pt_ptr) _ => (out_ptr, rk_buf, pt_ptr, ()))
      (fun _ sec => sec.m)
      (fun (out_ptr, rk_buf, pt_ptr) sec =>
        sec.oldOut.length = 8 ∧
        (word8Array out_ptr sec.oldOut ⋆
         word8Array rk_buf (encodeRks (expandKey128 sec.key)) ⋆
         word8Array pt_ptr (blocks4Words sec.b0 sec.b1 sec.b2 sec.b3) ⋆ sec.R) sec.m)
      (fun (out_ptr, rk_buf, pt_ptr) =>
        [.call "aes_encrypt_4blocks_rounds"] ++ aesEncrypt4RoundsLeak out_ptr rk_buf pt_ptr 9) := by
  rintro ⟨out_ptr, rk_buf, pt_ptr⟩ sec tr₀ ⟨hold, hm⟩
  dsimp only [Func.wpGen, aes128Encrypt4BlocksFn, wpGen, ObsSem.ct, vals, Arg.val]
  let ks := expandKey128 sec.key
  let k0 := ks[0]'(by simp [ks, expandKey128])
  let k10 := ks[10]'(by simp [ks, expandKey128])
  let mid := ks.tail.dropLast
  have hrks : expandKey128 sec.key = k0 :: (mid ++ [k10]) := rfl
  refine ⟨fun _ _ tr' =>
      tr' = (tr₀ ++ [.call "aes_encrypt_4blocks_rounds"]) ++
        aesEncrypt4RoundsLeak out_ptr rk_buf pt_ptr mid.length,
    fun _ _ _ _ _ => False,
    ⟨k0, k10, mid, sec.b0, sec.b1, sec.b2, sec.b3, sec.oldOut, sec.R,
      by simp [mid, ks, expandKey128], by simp [mid, ks, expandKey128], rfl, hold,
      hrks ▸ hm, fun _ => rfl⟩,
    fun () _ _ htr => ?_,
    fun _ _ _ _ _ hf => False.elim hf⟩
  have hml : mid.length = 9 := by simp [mid, ks, expandKey128]
  rw [hml] at htr
  simpa only [List.append_assoc] using htr

/-- Two-run noninterference for `$aes128_encrypt_4blocks` (`<= std3`). -/
theorem aes128Encrypt4Blocks_noninterference (out_ptr rk_buf pt_ptr : BitVec 64)
    (sec₁ sec₂ : Encrypt4Aes128Sec)
    (hv₁ : sec₁.oldOut.length = 8 ∧
      (word8Array out_ptr sec₁.oldOut ⋆
       word8Array rk_buf (encodeRks (expandKey128 sec₁.key)) ⋆
       word8Array pt_ptr (blocks4Words sec₁.b0 sec₁.b1 sec₁.b2 sec₁.b3) ⋆ sec₁.R) sec₁.m)
    (hv₂ : sec₂.oldOut.length = 8 ∧
      (word8Array out_ptr sec₂.oldOut ⋆
       word8Array rk_buf (encodeRks (expandKey128 sec₂.key)) ⋆
       word8Array pt_ptr (blocks4Words sec₂.b0 sec₂.b1 sec₂.b2 sec₂.b3) ⋆ sec₂.R) sec₂.m) :
    ∃ L : LeakTrace,
      aes128Encrypt4BlocksFn.body.wpGen ObsSem.ct aesBitslicedCtEnv
        (out_ptr, rk_buf, pt_ptr, ()) sec₁.m []
        (fun _ _ tr => tr = L) (fun _ _ _ _ _ => False) ∧
      aes128Encrypt4BlocksFn.body.wpGen ObsSem.ct aesBitslicedCtEnv
        (out_ptr, rk_buf, pt_ptr, ()) sec₂.m []
        (fun _ _ tr => tr = L) (fun _ _ _ _ _ => False) :=
  Func.ct_noninterference (pub := (out_ptr, rk_buf, pt_ptr)) aes128Encrypt4Blocks_isCT hv₁ hv₂

/-- Conjoined functional + DOIT constant-time for `$aes128_encrypt_4blocks` (`<= std3`). -/
theorem aes128Encrypt4Blocks_wp_and_ct (out_ptr rk_buf pt_ptr : BitVec 64)
    (key b0 b1 b2 b3 : AesBlock) (oldOut : List (BitVec 64)) (R : Mem 64 → Prop) (m : Mem 64)
    (hold : oldOut.length = 8)
    (hm : (word8Array out_ptr oldOut ⋆ word8Array rk_buf (encodeRks (expandKey128 key)) ⋆
           word8Array pt_ptr (blocks4Words b0 b1 b2 b3) ⋆ R) m) :
    aes128Encrypt4BlocksFn.body.wpGen (ObsSem.plain.prod ObsSem.ct)
      ((WpEnvG.ofEnv aesBitslicedEnv).Prod aesBitslicedCtEnv)
      (out_ptr, rk_buf, pt_ptr, ()) m ((), [])
      (fun _ m' wt =>
        (word8Array out_ptr
          (blocks4Words (aes128Encrypt4 key b0 b1 b2 b3).1
            (aes128Encrypt4 key b0 b1 b2 b3).2.1
            (aes128Encrypt4 key b0 b1 b2 b3).2.2.1
            (aes128Encrypt4 key b0 b1 b2 b3).2.2.2) ⋆
          word8Array rk_buf (encodeRks (expandKey128 key)) ⋆
          word8Array pt_ptr (blocks4Words b0 b1 b2 b3) ⋆ R) m' ∧
        wt.2 = [.call "aes_encrypt_4blocks_rounds"] ++
          aesEncrypt4RoundsLeak out_ptr rk_buf pt_ptr 9)
      (fun _ _ _ _ _ => False) := by
  have hwp := aes128Encrypt4BlocksFn_wp aesBitslicedEnv (fun _ _ _ _ h => h)
    (out_ptr, rk_buf, pt_ptr, ()) m
    (fun _ m' =>
      (word8Array out_ptr
        (blocks4Words (aes128Encrypt4 key b0 b1 b2 b3).1
          (aes128Encrypt4 key b0 b1 b2 b3).2.1
          (aes128Encrypt4 key b0 b1 b2 b3).2.2.1
          (aes128Encrypt4 key b0 b1 b2 b3).2.2.2) ⋆
        word8Array rk_buf (encodeRks (expandKey128 key)) ⋆
        word8Array pt_ptr (blocks4Words b0 b1 b2 b3) ⋆ R) m')
    (fun _ _ _ _ => False) ⟨key, b0, b1, b2, b3, oldOut, R, hold, hm, fun _ h => h⟩
  have hct := aes128Encrypt4Blocks_isCT (out_ptr, rk_buf, pt_ptr)
    ⟨key, b0, b1, b2, b3, oldOut, R, m⟩ [] ⟨hold, hm⟩
  have hcomb := Func.wp_and_ct_conj aes128Encrypt4BlocksFn_wf hwp (by simpa using hct)
  exact Func.wpGen_conseq (ObsSem.prod_mono ObsSem.plain_mono ObsSem.ct_mono)
    (fun _ _ _ _ _ _ _ _ h => h) aes128Encrypt4BlocksFn_wf
    (fun _ _ _ h => h) (fun _ _ _ _ _ ⟨hf, _⟩ => False.elim hf) hcomb

/-- Secret state bundle for `$aes256_encrypt_4blocks(out_ptr, rk_buf, pt_ptr)`. -/
structure Encrypt4Aes256Sec where
  key : Aes256Key
  b0 : AesBlock
  b1 : AesBlock
  b2 : AesBlock
  b3 : AesBlock
  oldOut : List (BitVec 64)
  R : Mem 64 → Prop
  m : Mem 64

/-- **5c. SmoothCT Unary DOIT Constant-Time for `$aes256_encrypt_4blocks` (`<= std3`)**. -/
theorem aes256Encrypt4Blocks_isCT :
    Func.IsCT (Pub := BitVec 64 × BitVec 64 × BitVec 64) (Sec := Encrypt4Aes256Sec)
      aesBitslicedCtEnv aes256Encrypt4BlocksFn.body
      (fun (out_ptr, rk_buf, pt_ptr) _ => (out_ptr, rk_buf, pt_ptr, ()))
      (fun _ sec => sec.m)
      (fun (out_ptr, rk_buf, pt_ptr) sec =>
        sec.oldOut.length = 8 ∧
        (word8Array out_ptr sec.oldOut ⋆
         word8Array rk_buf (encodeRks (expandKey256 sec.key)) ⋆
         word8Array pt_ptr (blocks4Words sec.b0 sec.b1 sec.b2 sec.b3) ⋆ sec.R) sec.m)
      (fun (out_ptr, rk_buf, pt_ptr) =>
        [.call "aes_encrypt_4blocks_rounds"] ++
          aesEncrypt4RoundsLeak out_ptr rk_buf pt_ptr 13) := by
  rintro ⟨out_ptr, rk_buf, pt_ptr⟩ sec tr₀ ⟨hold, hm⟩
  dsimp only [Func.wpGen, aes256Encrypt4BlocksFn, wpGen, ObsSem.ct, vals, Arg.val]
  let ks := expandKey256 sec.key
  let k0 := ks[0]'(by simp [ks, expandKey256])
  let k14 := ks[14]'(by simp [ks, expandKey256])
  let mid := ks.tail.dropLast
  have hrks : expandKey256 sec.key = k0 :: (mid ++ [k14]) := rfl
  refine ⟨fun _ _ tr' =>
      tr' = (tr₀ ++ [.call "aes_encrypt_4blocks_rounds"]) ++
        aesEncrypt4RoundsLeak out_ptr rk_buf pt_ptr mid.length,
    fun _ _ _ _ _ => False,
    ⟨k0, k14, mid, sec.b0, sec.b1, sec.b2, sec.b3, sec.oldOut, sec.R,
      by simp [mid, ks, expandKey256], by simp [mid, ks, expandKey256], rfl, hold,
      hrks ▸ hm, fun _ => rfl⟩,
    fun () _ _ htr => ?_,
    fun _ _ _ _ _ hf => False.elim hf⟩
  have hml : mid.length = 13 := by simp [mid, ks, expandKey256]
  rw [hml] at htr
  simpa only [List.append_assoc] using htr

/-- Two-run noninterference for `$aes256_encrypt_4blocks` (`<= std3`). -/
theorem aes256Encrypt4Blocks_noninterference (out_ptr rk_buf pt_ptr : BitVec 64)
    (sec₁ sec₂ : Encrypt4Aes256Sec)
    (hv₁ : sec₁.oldOut.length = 8 ∧
      (word8Array out_ptr sec₁.oldOut ⋆
       word8Array rk_buf (encodeRks (expandKey256 sec₁.key)) ⋆
       word8Array pt_ptr (blocks4Words sec₁.b0 sec₁.b1 sec₁.b2 sec₁.b3) ⋆ sec₁.R) sec₁.m)
    (hv₂ : sec₂.oldOut.length = 8 ∧
      (word8Array out_ptr sec₂.oldOut ⋆
       word8Array rk_buf (encodeRks (expandKey256 sec₂.key)) ⋆
       word8Array pt_ptr (blocks4Words sec₂.b0 sec₂.b1 sec₂.b2 sec₂.b3) ⋆ sec₂.R) sec₂.m) :
    ∃ L : LeakTrace,
      aes256Encrypt4BlocksFn.body.wpGen ObsSem.ct aesBitslicedCtEnv
        (out_ptr, rk_buf, pt_ptr, ()) sec₁.m []
        (fun _ _ tr => tr = L) (fun _ _ _ _ _ => False) ∧
      aes256Encrypt4BlocksFn.body.wpGen ObsSem.ct aesBitslicedCtEnv
        (out_ptr, rk_buf, pt_ptr, ()) sec₂.m []
        (fun _ _ tr => tr = L) (fun _ _ _ _ _ => False) :=
  Func.ct_noninterference (pub := (out_ptr, rk_buf, pt_ptr)) aes256Encrypt4Blocks_isCT hv₁ hv₂

/-- Conjoined functional + DOIT constant-time for `$aes256_encrypt_4blocks` (`<= std3`). -/
theorem aes256Encrypt4Blocks_wp_and_ct (out_ptr rk_buf pt_ptr : BitVec 64)
    (key : Aes256Key) (b0 b1 b2 b3 : AesBlock) (oldOut : List (BitVec 64))
    (R : Mem 64 → Prop) (m : Mem 64)
    (hold : oldOut.length = 8)
    (hm : (word8Array out_ptr oldOut ⋆ word8Array rk_buf (encodeRks (expandKey256 key)) ⋆
           word8Array pt_ptr (blocks4Words b0 b1 b2 b3) ⋆ R) m) :
    aes256Encrypt4BlocksFn.body.wpGen (ObsSem.plain.prod ObsSem.ct)
      ((WpEnvG.ofEnv aesBitslicedEnv).Prod aesBitslicedCtEnv)
      (out_ptr, rk_buf, pt_ptr, ()) m ((), [])
      (fun _ m' wt =>
        (word8Array out_ptr
          (blocks4Words (aes256Encrypt4 key b0 b1 b2 b3).1
            (aes256Encrypt4 key b0 b1 b2 b3).2.1
            (aes256Encrypt4 key b0 b1 b2 b3).2.2.1
            (aes256Encrypt4 key b0 b1 b2 b3).2.2.2) ⋆
          word8Array rk_buf (encodeRks (expandKey256 key)) ⋆
          word8Array pt_ptr (blocks4Words b0 b1 b2 b3) ⋆ R) m' ∧
        wt.2 = [.call "aes_encrypt_4blocks_rounds"] ++
          aesEncrypt4RoundsLeak out_ptr rk_buf pt_ptr 13)
      (fun _ _ _ _ _ => False) := by
  have hwp := aes256Encrypt4BlocksFn_wp aesBitslicedEnv (fun _ _ _ _ h => h)
    (out_ptr, rk_buf, pt_ptr, ()) m
    (fun _ m' =>
      (word8Array out_ptr
        (blocks4Words (aes256Encrypt4 key b0 b1 b2 b3).1
          (aes256Encrypt4 key b0 b1 b2 b3).2.1
          (aes256Encrypt4 key b0 b1 b2 b3).2.2.1
          (aes256Encrypt4 key b0 b1 b2 b3).2.2.2) ⋆
        word8Array rk_buf (encodeRks (expandKey256 key)) ⋆
        word8Array pt_ptr (blocks4Words b0 b1 b2 b3) ⋆ R) m')
    (fun _ _ _ _ => False) ⟨key, b0, b1, b2, b3, oldOut, R, hold, hm, fun _ h => h⟩
  have hct := aes256Encrypt4Blocks_isCT (out_ptr, rk_buf, pt_ptr)
    ⟨key, b0, b1, b2, b3, oldOut, R, m⟩ [] ⟨hold, hm⟩
  have hcomb := Func.wp_and_ct_conj aes256Encrypt4BlocksFn_wf hwp (by simpa using hct)
  exact Func.wpGen_conseq (ObsSem.prod_mono ObsSem.plain_mono ObsSem.ct_mono)
    (fun _ _ _ _ _ _ _ _ h => h) aes256Encrypt4BlocksFn_wf
    (fun _ _ _ h => h) (fun _ _ _ _ _ ⟨hf, _⟩ => False.elim hf) hcomb

/-- Secret state bundle for `$ghash_blocks(out16, h16, data_ptr, n_blocks)`. -/
structure GhashBlocksSec where
  h : GhashBlock
  xs : List GhashBlock
  oldOut : List (BitVec 64)
  R : Mem 64 → Prop
  m : Mem 64

private theorem ghashBlocksToWords_get_ct (xs : List GhashBlock) (idx : Nat)
    (hidx : idx < xs.length) :
    (ghashBlocksToWords xs)[2 * idx]'(by rw [ghashBlocksToWords_length]; omega) =
      xs[idx].toWords64LE.1 ∧
    (ghashBlocksToWords xs)[2 * idx + 1]'(by rw [ghashBlocksToWords_length]; omega) =
      xs[idx].toWords64LE.2 := by
  induction xs generalizing idx with
  | nil => simp at hidx
  | cons g rest ih =>
    cases idx with
    | zero => simp [ghashBlocksToWords_cons]
    | succ k =>
      have hk : k < rest.length := by simp at hidx; omega
      have i1 : 2 * (k + 1) = (2 * k) + 2 := by omega
      have i2 : 2 * (k + 1) + 1 = (2 * k + 1) + 2 := by omega
      simp only [ghashBlocksToWords_cons, List.getElem_cons_succ]
      exact ⟨by simpa [i1] using (ih k hk).1, by simpa [i2] using (ih k hk).2⟩

/-- **6. SmoothCT Unary DOIT Constant-Time for `$ghash_blocks` (`<= std3`)**:
leakage trace `ghashBlocksLeak out16 h16 data_ptr nBlk` depends exclusively on public addresses
`(out16, h16, data_ptr)` and public block count `nBlk`, never on secret subkey `H` or secret
message blocks `xs`. -/
theorem ghashBlocks_isCT (Γ : WpEnvG LeakTrace) :
    Func.IsCT (Pub := BitVec 64 × BitVec 64 × BitVec 64 × Nat) (Sec := GhashBlocksSec)
      Γ ghashBlocksFn.body
      (fun (out16, h16, data_ptr, nBlk) _ => (out16, h16, data_ptr, BitVec.ofNat 64 nBlk, ()))
      (fun _ sec => sec.m)
      (fun (out16, h16, data_ptr, nBlk) sec =>
        nBlk ≤ maxNativeArenaBytes ∧ sec.xs.length = nBlk ∧ sec.oldOut.length = 2 ∧
        (word8Array out16 sec.oldOut ⋆
         word8Array h16 [sec.h.toWords64LE.1, sec.h.toWords64LE.2] ⋆
         word8Array data_ptr (ghashBlocksToWords sec.xs) ⋆ sec.R) sec.m)
      (fun (out16, h16, data_ptr, nBlk) => ghashBlocksLeak out16 h16 data_ptr nBlk) := by
  rintro ⟨out16, h16, data_ptr, nBlk⟩ sec tr₀ ⟨hlenMax, hxsLen, hold, hm⟩
  rcases hOld : sec.oldOut with _ | ⟨o0, _ | ⟨o1, _ | _⟩⟩ <;> rw [hOld] at hold hm <;> simp at hold
  dsimp only [Func.wpGen, ghashBlocksFn]
  have hmH : (word8Array h16 [sec.h.toWords64LE.1, sec.h.toWords64LE.2] ⋆
      (word8Array out16 [o0, o1] ⋆ word8Array data_ptr (ghashBlocksToWords sec.xs) ⋆ sec.R))
      sec.m := by framecalc using hm
  have lh0 := load_word8Array (i := 0) (by simp) hmH
  have lh1 := load_word8Array (i := 1) (by simp) hmH
  simp only [Nat.mul_zero, BitVec.add_zero, List.getElem_cons_zero,
    List.getElem_cons_succ] at lh0 lh1
  refine ⟨sec.h.toWords64LE.1, lh0, rfl, sec.h.toWords64LE.2, lh1, rfl, rfl, rfl, rfl, ?_⟩
  have hlt64 : nBlk < 2 ^ 64 := by unfold maxNativeArenaBytes at hlenMax; omega
  rcases Nat.eq_zero_or_pos nBlk with rfl | hpos
  · have hcond : CmpOp.eq.evalBits (BitVec.ofNat 64 0) (0 : BitVec 64) = true := rfl
    refine ⟨fun _ => ?_, fun hf => Bool.noConfusion (hf.symm.trans hcond)⟩
    have hmOut : (word8Array out16 [o0, o1] ⋆
        (word8Array h16 [sec.h.toWords64LE.1, sec.h.toWords64LE.2] ⋆
         word8Array data_ptr (ghashBlocksToWords sec.xs) ⋆ sec.R)) sec.m := by framecalc using hm
    obtain ⟨ok0, hm0⟩ := store_word8Array (i := 0) (0 : BitVec 64) (by simp) hmOut
    simp only [Nat.mul_zero, BitVec.add_zero, List.set_cons_zero] at ok0 hm0
    refine ⟨ok0, ?_⟩
    obtain ⟨ok1, _⟩ := store_word8Array (i := 1) (0 : BitVec 64) (by simp) hm0
    refine ⟨ok1, ?_⟩
    dsimp only [wpGen, ObsSem.ct, vals, Arg.val, liftCmp, lift2]
    rw [hcond]
    simp [ghashBlocksLeak, List.append_assoc]
  · have hcond : CmpOp.eq.evalBits (BitVec.ofNat 64 nBlk) (0 : BitVec 64) = false := by
      rw [evalBits_eq_beq, beq_eq_false_iff_ne]; intro hz
      have := congrArg BitVec.toNat hz
      simp [Nat.mod_eq_of_lt hlt64] at this; omega
    refine ⟨fun ht => Bool.noConfusion (ht.symm.trans hcond), fun _ => ?_⟩
    let trPre := ((tr₀ ++ [.load i64 h16]) ++ [.load i64 (h16 + 8)]) ++ [.branch false]
    have htrPre : ((tr₀ ++ [.load i64 h16]) ++ [.load i64 (h16 + 8)]) ++
        [.branch (CmpOp.eq.evalBits (BitVec.ofNat 64 nBlk) (0 : BitVec 64))] = trPre := by
      simp only [trPre, hcond]
    change wpGen ObsSem.ct Γ _ _ _ sec.m
      (((tr₀ ++ [.load i64 h16]) ++ [.load i64 (h16 + 8)]) ++
        [.branch (CmpOp.eq.evalBits (BitVec.ofNat 64 nBlk) (0 : BitVec 64))])
    rw [htrPre]
    refine wpGen_loop_break_group
      (fun (_, _, ()) m' tr' =>
        m' = sec.m ∧ tr' = trPre ++ ghashOuterLeak nBlk data_ptr)
      (fun n (_, _, dp, rem, ()) m' tr' =>
        m' = sec.m ∧ 1 ≤ n ∧ n ≤ nBlk ∧
        rem = BitVec.ofNat 64 n ∧
        dp = data_ptr + BitVec.ofNat 64 (16 * (nBlk - n)) ∧
        tr' ++ ghashOuterLeak n dp = trPre ++ ghashOuterLeak nBlk data_ptr)
      ?_ ?_ ?_
    · rintro _ ⟨fh, fl, ⟨⟩⟩ m' tr' ⟨hmEq, htrEq⟩
      subst hmEq; subst htrEq
      dsimp only [Blocks.get_here, wpGen, Op.wp, OpCode.wp, ObsSem.ct, vals, Arg.val, lift1,
        lift2, Ty.bswapOk]
      refine ⟨rfl, rfl, ?_⟩
      have hmOut : (word8Array out16 [o0, o1] ⋆
          (word8Array h16 [sec.h.toWords64LE.1, sec.h.toWords64LE.2] ⋆
           word8Array data_ptr (ghashBlocksToWords sec.xs) ⋆ sec.R)) sec.m := by framecalc using hm
      obtain ⟨ok0, hm0⟩ := store_word8Array (i := 0) (bswapBits fh) (by simp) hmOut
      simp only [Nat.mul_zero, BitVec.add_zero, List.set_cons_zero] at ok0 hm0
      refine ⟨ok0, ?_⟩
      obtain ⟨ok1, _⟩ := store_word8Array (i := 1) (bswapBits fl) (by simp) hm0
      refine ⟨ok1, ?_⟩
      have hnzNat : nBlk ≠ 0 := by omega
      simp [trPre, ghashBlocksLeak, hnzNat, List.append_assoc]
    · rintro B L n ⟨yh, yl, dp, rem, ⟨⟩⟩ m' tr' hB hL
        ⟨hmEq, hn1, hnLe, hremEq, hdpEq, htrInv⟩
      subst hmEq; subst hremEq; subst hdpEq
      dsimp only [Blocks.get_here]
      let done := nBlk - n
      have hdoneLt : done < sec.xs.length := by omega
      have hmD : (word8Array data_ptr (ghashBlocksToWords sec.xs) ⋆
          (word8Array out16 [o0, o1] ⋆
           word8Array h16 [sec.h.toWords64LE.1, sec.h.toWords64LE.2] ⋆ sec.R)) sec.m := by
        framecalc using hm
      have ld0 := load_word8Array (i := 2 * done)
        (by rw [ghashBlocksToWords_length]; omega) hmD
      have ld1 := load_word8Array (i := 2 * done + 1)
        (by rw [ghashBlocksToWords_length]; omega) hmD
      have hget := ghashBlocksToWords_get_ct sec.xs done hdoneLt
      rw [hget.1, show 8 * (2 * done) = 16 * done by omega] at ld0
      have ha1 : data_ptr + BitVec.ofNat 64 (8 * (2 * done + 1)) =
          data_ptr + BitVec.ofNat 64 (16 * done) + (8 : BitVec 64) := by
        rw [BitVec.add_assoc]; congr 1
        have : 8 * (2 * done + 1) = 16 * done + 8 := by omega
        rw [this, BitVec.ofNat_add]; rfl
      rw [hget.2, ha1] at ld1
      refine ⟨sec.xs[done].toWords64LE.1, ld0, rfl, sec.xs[done].toWords64LE.2, ld1, ?_⟩
      let curDp := data_ptr + BitVec.ofNat 64 (16 * done)
      let trLd := (tr' ++ [.load i64 curDp]) ++ [.load i64 (curDp + 8)]
      refine (?_ : wpGen ObsSem.ct Γ _ _ _ sec.m trLd)
      refine ct_let_bswap64 _ _ ?_
      refine ct_let_bswap64 _ _ ?_
      refine ⟨rfl, rfl, ?_⟩
      refine wpGen_loop_break_group
        (fun (_, _, ()) m1 tr1 =>
          m1 = sec.m ∧ tr1 = trLd ++ gf128InnerLeak 16)
        (fun k (_, _, _, _, _, _, icnt, ()) m1 tr1 =>
          m1 = sec.m ∧ 1 ≤ k ∧ k ≤ 16 ∧
          icnt = BitVec.ofNat 64 k ∧
          tr1 ++ gf128InnerLeak k = trLd ++ gf128InnerLeak 16)
        ?_ ?_ ?_
      · rintro _ ⟨nh, nl, ⟨⟩⟩ m1 tr1 ⟨hm1Eq, htr1Eq⟩
        subst hm1Eq; subst htr1Eq
        dsimp only [Blocks.get_here, wpGen, Op.wp, OpCode.wp, ObsSem.ct, vals, Arg.val, lift2,
          liftCmp, Ty.hasFloat]
        simp only [evalBits_ne_bne]
        have hsub : BitVec.ofNat 64 n - (1 : BitVec 64) = BitVec.ofNat 64 (n - 1) := by
          apply BitVec.eq_of_toNat_eq; simp; omega
        have hdp : curDp + (16 : BitVec 64) = data_ptr + BitVec.ofNat 64 (16 * (done + 1)) := by
          dsimp only [curDp]; rw [BitVec.add_assoc]; congr 1
          have : 16 * (done + 1) = 16 * done + 16 := by omega
          rw [this, BitVec.ofNat_add]; rfl
        refine ⟨rfl, rfl, rfl, fun hmore => ?_, fun hdoneAll => ?_⟩
        · rcases n with _ | _ | j
          · omega
          · exact absurd rfl (bne_iff_ne.mp hmore)
          · have hc : (BitVec.ofNat 64 (j + 2) - 1 != 0) = true := by
              rw [hsub]; simp [bne_iff_ne]; intro hz
              have := congrArg BitVec.toNat hz
              simp [Nat.mod_eq_of_lt (show j + 1 < 2 ^ 64 by omega)] at this
            rw [hc, hsub, hdp]
            have hd1 : done + 1 = nBlk - (j + 1) := by omega
            refine hL (j + 1) _ sec.m _ (by omega) ⟨rfl, by omega, by omega, rfl, by rw [hd1], ?_⟩
            dsimp only [ghashOuterLeak] at htrInv
            change tr' ++ ([.load i64 curDp, .load i64 (curDp + 8)] ++ gf128InnerLeak 16 ++
              [.branch true] ++ ghashOuterLeak (j + 1) (curDp + 16)) = _ at htrInv
            rw [hdp] at htrInv
            simpa only [trLd, List.append_assoc, List.singleton_append] using htrInv
        · rcases n with _ | _ | j
          · omega
          · have hc : (BitVec.ofNat 64 1 - 1 != 0) = false := rfl
            rw [hc]
            refine hB _ sec.m _ ⟨rfl, ?_⟩
            dsimp only [ghashOuterLeak] at htrInv
            simpa only [trLd, curDp, List.append_assoc, List.singleton_append] using htrInv
          · exfalso
            have hz : BitVec.ofNat 64 (j + 1) = 0 := by
              rw [hsub] at hdoneAll; exact bne_eq_false_iff_eq.mp hdoneAll
            have := congrArg BitVec.toNat hz
            simp [Nat.mod_eq_of_lt (show j + 1 < 2 ^ 64 by omega)] at this
      · rintro B2 L2 k ⟨xh, xl, vh, vl, zh, zl, icnt, ⟨⟩⟩ m1 tr1 hB2 hL2
          ⟨hm1Eq, hk1, hk16, hicntEq, htr1Inv⟩
        subst hm1Eq; subst hicntEq
        dsimp only [Blocks.get_here]
        refine gf128Step8K_ct xh xl vh vl zh zl _ fun xh1 xl1 vh1 vl1 zh1 zl1 => ?_
        dsimp only [wpGen, Op.wp, OpCode.wp, ObsSem.ct, vals, Arg.val, lift2, liftCmp,
          Ty.hasFloat]
        simp only [evalBits_ne_bne]
        have hsubk : BitVec.ofNat 64 k - (1 : BitVec 64) = BitVec.ofNat 64 (k - 1) := by
          apply BitVec.eq_of_toNat_eq; simp; omega
        refine ⟨rfl, rfl, fun hkm => ?_, fun hkz => ?_⟩
        · rcases k with _ | _ | i
          · omega
          · exact absurd rfl (bne_iff_ne.mp hkm)
          · have hc : (BitVec.ofNat 64 (i + 2) - 1 != 0) = true := by
              rw [hsubk]; simp [bne_iff_ne]; intro hz
              have := congrArg BitVec.toNat hz
              simp [Nat.mod_eq_of_lt (show i + 1 < 2 ^ 64 by omega)] at this
            rw [hc, hsubk]
            refine hL2 (i + 1) _ sec.m _ (by omega) ⟨rfl, by omega, by omega, rfl, ?_⟩
            change tr1 ++ ([.branch true] ++ gf128InnerLeak (i + 1)) =
              trLd ++ gf128InnerLeak 16 at htr1Inv
            rwa [← List.append_assoc] at htr1Inv
        · rcases k with _ | _ | i
          · omega
          · have hc : (BitVec.ofNat 64 1 - 1 != 0) = false := rfl
            rw [hc]
            refine hB2 _ sec.m _ ⟨rfl, ?_⟩
            exact htr1Inv
          · exfalso
            have hz : BitVec.ofNat 64 (i + 1) = 0 := by
              rw [hsubk] at hkz; exact bne_eq_false_iff_eq.mp hkz
            have := congrArg BitVec.toNat hz
            simp [Nat.mod_eq_of_lt (show i + 1 < 2 ^ 64 by omega)] at this
      · intro _ L2 _ hL2
        exact hL2 16 _ sec.m trLd ⟨rfl, by decide, by decide, rfl, rfl⟩
    · intro _ L _ hL
      dsimp only [wpGen, ObsSem.ct, vals, Arg.val]
      have hdp0 : data_ptr = data_ptr + BitVec.ofNat 64 (16 * (nBlk - nBlk)) := by
        apply BitVec.eq_of_toNat_eq; simp
      exact hL nBlk _ sec.m trPre ⟨rfl, hpos, Nat.le_refl _, rfl, hdp0, rfl⟩

/-- Two-run noninterference for `$ghash_blocks` (`<= std3`). -/
theorem ghashBlocks_noninterference (Γ : WpEnvG LeakTrace)
    (out16 h16 data_ptr : BitVec 64) (nBlk : Nat) (sec₁ sec₂ : GhashBlocksSec)
    (hv₁ : nBlk ≤ maxNativeArenaBytes ∧ sec₁.xs.length = nBlk ∧ sec₁.oldOut.length = 2 ∧
      (word8Array out16 sec₁.oldOut ⋆
       word8Array h16 [sec₁.h.toWords64LE.1, sec₁.h.toWords64LE.2] ⋆
       word8Array data_ptr (ghashBlocksToWords sec₁.xs) ⋆ sec₁.R) sec₁.m)
    (hv₂ : nBlk ≤ maxNativeArenaBytes ∧ sec₂.xs.length = nBlk ∧ sec₂.oldOut.length = 2 ∧
      (word8Array out16 sec₂.oldOut ⋆
       word8Array h16 [sec₂.h.toWords64LE.1, sec₂.h.toWords64LE.2] ⋆
       word8Array data_ptr (ghashBlocksToWords sec₂.xs) ⋆ sec₂.R) sec₂.m) :
    ∃ L : LeakTrace,
      ghashBlocksFn.body.wpGen ObsSem.ct Γ
        (out16, h16, data_ptr, BitVec.ofNat 64 nBlk, ()) sec₁.m []
        (fun _ _ tr => tr = L) (fun _ _ _ _ _ => False) ∧
      ghashBlocksFn.body.wpGen ObsSem.ct Γ
        (out16, h16, data_ptr, BitVec.ofNat 64 nBlk, ()) sec₂.m []
        (fun _ _ tr => tr = L) (fun _ _ _ _ _ => False) :=
  Func.ct_noninterference (pub := (out16, h16, data_ptr, nBlk)) (ghashBlocks_isCT Γ) hv₁ hv₂

/-- Conjoined functional + DOIT constant-time for `$ghash_blocks` (`<= std3`). -/
theorem ghashBlocks_wp_and_ct (Γ : Env) (Γ_ct : WpEnvG LeakTrace)
    (out16 h16 data_ptr : BitVec 64) (h : GhashBlock) (xs : List GhashBlock)
    (oldOut : List (BitVec 64)) (R : Mem 64 → Prop) (m : Mem 64)
    (hlenMax : xs.length ≤ maxNativeArenaBytes) (hold : oldOut.length = 2)
    (hm : (word8Array out16 oldOut ⋆ word8Array h16 [h.toWords64LE.1, h.toWords64LE.2] ⋆
           word8Array data_ptr (ghashBlocksToWords xs) ⋆ R) m) :
    ghashBlocksFn.body.wpGen (ObsSem.plain.prod ObsSem.ct) ((WpEnvG.ofEnv Γ).Prod Γ_ct)
      (out16, h16, data_ptr, BitVec.ofNat 64 xs.length, ()) m ((), [])
      (fun _ m' wt =>
        (word8Array out16
          [(ghashBlocks h xs).toWords64LE.1, (ghashBlocks h xs).toWords64LE.2] ⋆
          word8Array h16 [h.toWords64LE.1, h.toWords64LE.2] ⋆
          word8Array data_ptr (ghashBlocksToWords xs) ⋆ R) m' ∧
        wt.2 = ghashBlocksLeak out16 h16 data_ptr xs.length)
      (fun _ _ _ _ _ => False) := by
  have hwp := ghashBlocksFn_wp Γ (out16, h16, data_ptr, BitVec.ofNat 64 xs.length, ()) m
    (fun _ m' =>
      (word8Array out16 [(ghashBlocks h xs).toWords64LE.1, (ghashBlocks h xs).toWords64LE.2] ⋆
       word8Array h16 [h.toWords64LE.1, h.toWords64LE.2] ⋆
       word8Array data_ptr (ghashBlocksToWords xs) ⋆ R) m')
    (fun _ _ _ _ => False)
    ⟨h, xs, oldOut, R, hlenMax, rfl, hold, hm, fun _ h => h⟩
  have hct := ghashBlocks_isCT Γ_ct (out16, h16, data_ptr, xs.length)
    ⟨h, xs, oldOut, R, m⟩ [] ⟨hlenMax, rfl, hold, hm⟩
  have hcomb := Func.wp_and_ct_conj ghashBlocksFn_wf hwp (by simpa using hct)
  exact Func.wpGen_conseq (ObsSem.prod_mono ObsSem.plain_mono ObsSem.ct_mono)
    (fun _ _ _ _ _ _ _ _ h => h) ghashBlocksFn_wf
    (fun _ _ _ h => h) (fun _ _ _ _ _ ⟨hf, _⟩ => False.elim hf) hcomb

end LeanQbe.T.Examples.Crypto.AesBitsliced

end
