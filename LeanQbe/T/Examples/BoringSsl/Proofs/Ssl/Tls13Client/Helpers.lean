/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.Tls13Client.Basic
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.Bytes
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.WpRoHeadRules
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Logic.FrameCalc.Tactic
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Native.Std3Guard

/-!
# Shared WP & Structural Helpers for `Ssl/Tls13Client` Proofs

Factoring common FrameCalc stepping rules, `hs_read_u16` / `bssl_transcript_*` call
wrappers, `SeenU16Arr` extension-dedup invariants, and cell/field load lemmas across
the per-function `Tls13Client` WP proof leaves.
-/

set_option autoImplicit false
set_option maxHeartbeats 400000
set_option framecalc.check true
set_option framecalc.foldPk true
set_option framecalc.compactSteps true

namespace LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.Tls13Client

open Std Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Native
open LeanQbe.T.Examples.Crypto.Tls13
open LeanQbe.T.Examples.BoringSsl.Ref
open LeanQbe.T.Examples.BoringSsl.Spec
open LeanQbe.T.Examples.BoringSsl.Spec.Ssl.SslAeadCtx
open LeanQbe.T.Examples.BoringSsl.Spec.Ssl.SslTranscript
open LeanQbe.T.Examples.BoringSsl.Spec.Ssl.SslX509
open LeanQbe.T.Examples.BoringSsl.Spec.Ssl.Tls13Enc
open LeanQbe.T.Examples.BoringSsl.Spec.Ssl.Tls13Client
open LeanQbe.T.Examples.BoringSsl.Src
open LeanQbe.T.Examples.BoringSsl.Proofs.Lib.Base
open scoped LeanQbe.T.FC

/-! ## 1. Generic `wpRoInd` Unfolding & Control-Flow Helpers -/

public theorem wpRoInd_let {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv} {rs ts : List Ty}
    {Q : Post rs} {X : XPost} {op : Op Val ts} {k : Tup Val ts → Expr Val Cont rs} {m : Mem 64} :
    wpRoInd ro Γ Ψ Q X (.let_ op k) m ↔ op.wp (fun r => wpRoInd ro Γ Ψ Q X (k r) m) := by
  rw [wpRoInd.eq_def]

public theorem wpRoInd_jnz {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv} {rs : List Ty}
    {Q : Post rs} {X : XPost} {c : Arg Val .bool} {t e : Expr Val Cont rs} {m : Mem 64} :
    wpRoInd ro Γ Ψ Q X (.jnz c t e) m ↔
      (c.val = true → wpRoInd ro Γ Ψ Q X t m) ∧ (c.val = false → wpRoInd ro Γ Ψ Q X e m) := by
  rw [wpRoInd.eq_def]

public theorem wpRoInd_load {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv} {rs : List Ty}
    {Q : Post rs} {X : XPost} {t : Ty} {p : Arg Val i64} {k : Val t → Expr Val Cont rs}
    {m : Mem 64} :
    wpRoInd ro Γ Ψ Q X (.load t p k) m ↔
      ∃ v, loadVal (roLoadMem ro.mem m) t p.val = some v ∧ wpRoInd ro Γ Ψ Q X (k v) m := by
  rw [wpRoInd.eq_def]

public theorem wpRoInd_store {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv} {rs : List Ty}
    {Q : Post rs} {X : XPost} {t : Ty} {p : Arg Val i64} {v : Arg Val t}
    {k : Expr Val Cont rs} {m : Mem 64} :
    wpRoInd ro Γ Ψ Q X (.store (t := t) v p k) m ↔
      storeOk m t p.val ∧ wpRoInd ro Γ Ψ Q X k (storeMem m t p.val v.val) := by
  rw [wpRoInd.eq_def]

public theorem wpRoInd_jump {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv} {rs ts : List Ty}
    {Q : Post rs} {X : XPost} {j : Cont ts} {args : Tup (Arg Val) ts} {m : Mem 64} :
    wpRoInd ro Γ Ψ Q X (.jump j args) m ↔ j (vals args) m := by
  rw [wpRoInd.eq_def]

public theorem wpRoInd_ret {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv} {rs : List Ty}
    {Q : Post rs} {X : XPost} {args : Tup (Arg Val) rs} {m : Mem 64} :
    wpRoInd ro Γ Ψ Q X (.ret args) m ↔ Q (vals args) m := by
  rw [wpRoInd.eq_def]

public theorem capture_mem {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv} {rs : List Ty}
    {Q : Post rs} {X : XPost} {e : Expr Val Cont rs} {m_cur : Mem 64} {P : Mem 64 → Prop}
    (hP : P m_cur) (h : ∀ m1, P m1 → wpRoInd ro Γ Ψ Q X e m1) :
    wpRoInd ro Γ Ψ Q X e m_cur := h m_cur hP

public theorem wpRoInd_call_q {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv}
    {as bs rs : List Ty} {hint : InlineHint} {f : Sym} {S : Spec as bs} (hS : Γ.Has f S)
    {args : Tup (Arg Val) as} {k : Tup Val bs → Expr Val Cont rs} {m : Mem 64}
    {Q : Post rs} {X : XPost} (Q' : Post bs)
    (hpre : S (vals args) m Q' X)
    (hcont : ∀ r m', Q' r m' → wpRoInd ro Γ Ψ Q X (k r) m') :
    wpRoInd ro Γ Ψ Q X (.call f (hint := hint) args k) m := by
  rw [wpRoInd.eq_def]
  exact ⟨Q', X, hS _ _ _ _ hpre, hcont, fun _ _ _ _ hx => hx⟩

public theorem wpRoInd_group1_rev {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv} {rs ts : List Ty}
    {Q : Post rs} {X : XPost} {m : Mem 64}
    {bodies : Tup Cont [ts] → Blocks Val Cont rs [ts]}
    {entry : Tup Cont [ts] → Expr Val Cont rs}
    (Inv : Tup Val ts → Mem 64 → Prop)
    (hb : ∀ (J : Cont ts) xs m', Inv xs m' →
      wpRoInd ro Γ Ψ Q X (Blocks.get (bodies (J, ())) .here xs) m')
    (he : ∀ J : Cont ts, (∀ xs m', Inv xs m' → J xs m') → wpRoInd ro Γ Ψ Q X (entry (J, ())) m) :
    wpRoInd ro Γ Ψ Q X (.group (sig := [ts]) bodies entry) m :=
  wpRoInd_group1 Inv he hb

/-! ## 2. BitVec, List, Cell, and Field Load Helpers -/

public theorem bv16_zext32_and_eq_zero {x y : BitVec 16} :
    (BitVec.setWidth 32 x &&& BitVec.setWidth 32 y = 0) ↔ (x &&& y = 0#16) := by
  have h1 : (BitVec.setWidth 32 x &&& BitVec.setWidth 32 y).toNat = (x &&& y).toNat := by
    simp [BitVec.toNat_and, BitVec.toNat_setWidth,
      Nat.mod_eq_of_lt (Nat.lt_trans x.isLt (by decide : 2 ^ 16 < 2 ^ 32)),
      Nat.mod_eq_of_lt (Nat.lt_trans y.isLt (by decide : 2 ^ 16 < 2 ^ 32))]
  constructor <;> intro h
  · exact BitVec.eq_of_toNat_eq (by rw [← h1, h]; rfl)
  · exact BitVec.eq_of_toNat_eq (by rw [h1, h]; rfl)

public theorem bv64_and1_eq_zero {x : BitVec 64} : (x &&& 1 = 0) ↔ x.toNat % 2 = 0 := by
  have h1 : (x &&& 1#64).toNat = x.toNat % 2 := by
    rw [BitVec.toNat_and, show (1#64 : BitVec 64).toNat = 1 from rfl, Nat.and_one_is_mod]
  constructor <;> intro h
  · rw [← h1, show (1#64 : BitVec 64) = 1 from rfl, h]; rfl
  · exact BitVec.eq_of_toNat_eq (by rw [show (1 : BitVec 64) = 1#64 from rfl, h1, h]; rfl)

public theorem bv32_and_eq_zero_iff {a b : Nat} (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) :
    (BitVec.ofNat 32 a &&& BitVec.ofNat 32 b = 0) ↔ (a &&& b = 0) := by
  have h1 : (BitVec.ofNat 32 a &&& BitVec.ofNat 32 b).toNat = a &&& b := by
    rw [BitVec.toNat_and, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]
  constructor <;> intro h
  · rw [← h1, h]; rfl
  · exact BitVec.eq_of_toNat_eq (by rw [h1, h]; rfl)

public theorem bv32_or_ofNat {a b : Nat} (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) :
    BitVec.ofNat 32 a ||| BitVec.ofNat 32 b = BitVec.ofNat 32 (a ||| b) :=
  BitVec.eq_of_toNat_eq (by
    rw [BitVec.toNat_or, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb,
      Nat.mod_eq_of_lt (Nat.or_lt_two_pow ha hb)])

public theorem list_contains_of_getElem {l : List Nat} {x : Nat} {j : Nat}
    (hj : j < l.length) (heq : l[j]'hj = x) : l.contains x = true := by
  rw [List.contains_iff_mem, ← heq]; exact List.getElem_mem hj

public theorem list_contains_false_of_forall_ne {l : List Nat} {x : Nat}
    (hne : ∀ k (hk : k < l.length), l[k]'hk ≠ x) : l.contains x = false := by
  refine Bool.eq_false_iff.mpr fun h => ?_
  obtain ⟨k, hk, heq⟩ := List.mem_iff_getElem.mp (List.contains_iff_mem.mp h)
  exact hne k hk heq

public theorem loadVal_cell16_ro {ro : RoState} {a : BitVec 64} {v : BitVec 16}
    {R : Mem 64 → Prop} {m : Mem 64} (h : (cell (t := i16) a v ⋆ R) m) :
    loadVal (roLoadMem ro.mem m) i16 a = some v := by
  have h1 : (Eq (Int.toBytes 2 v.toInt |>.At a) ⋆ R) m :=
    sep_mono (fun _ hc => by rw [cell_i16_eq_bytes] at hc; exact hc) h
  have hld := loadVal_toBytes_bits (n := 16) (a := a) (x := v.toInt) (by decide) h1
  rw [BitVec.ofInt_toInt] at hld
  exact loadVal_roLoadMem_of_mem hld

public theorem loadVal_cell64_ro {ro : RoState} {a v : BitVec 64}
    {R : Mem 64 → Prop} {m : Mem 64} (h : (cell64 a v ⋆ R) m) :
    loadVal (roLoadMem ro.mem m) i64 a = some v := by
  unfold cell64 at h
  have hld := loadVal_toBytes_bits (n := 64) (a := a) (x := v.toInt) (by decide) h
  rw [BitVec.ofInt_toInt] at hld
  exact loadVal_roLoadMem_of_mem hld

public theorem load_hs_field_bits {ro : RoState} {hsPtr : BitVec 64} {hs : SSL_HANDSHAKE}
    {off n : Nat} {v : BitVec n} {R : Mem 64 → Prop} {m : Mem 64}
    (halign : n % 8 = 0 ∧ 0 < n ∧ n ≤ 64) (hbound : off + n / 8 ≤ 2752)
    (hslice : (hs.toBytes.drop off).take (n / 8) = Int.toBytes (n / 8) v.toInt)
    (hm : (Eq (hs.At hsPtr) ⋆ R) m) :
    loadVal (roLoadMem ro.mem m) (.bits n) (hsPtr + BitVec.ofNat 64 off) = some v := by
  have hdiv : (n + 7) / 8 = n / 8 := by omega
  have hld := loadVal_bits_mem_off ro hsPtr hs.toBytes 2752 off n v R m
    (SSL_HANDSHAKE.toBytes_length hs)
    (by simp only [Ty.bytes, Ty.size]; omega) (by decide)
    (by simp only [Ty.bytes, Ty.size, hdiv]; exact hslice) hm
  rwa [bv64_ofInt_eq_ofNat (by omega)] at hld

/-! ## 3. `hs_read_u16` Direct WP Helper -/

public theorem wpRoInd_call_u16 {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv} {rs : List Ty}
    {hint : InlineHint} {argPtr : Arg Val i64}
    {k : Tup Val [i16] → Expr Val Cont rs} {m : Mem 64} {Q : Post rs} {X : XPost}
    {base : BitVec 64} {bs : List UInt8} {off : Nat}
    (hU16 : Γ.Has "hs_read_u16" (hsReadU16Spec ro))
    (hbr : BytesReadable ro m base bs)
    (hle : off + 2 ≤ bs.length) (hmax : bs.length < 2 ^ 64)
    (hptr : argPtr.val = base + BitVec.ofNat 64 off)
    (hk : wpRoInd ro Γ Ψ Q X (k (hsReadU16At bs off, ())) m) :
    wpRoInd ro Γ Ψ Q X (.call (as := [i64]) (bs := [i16]) "hs_read_u16" (hint := hint)
      (argPtr, ()) k) m := by
  refine wpRoInd_call_q hU16 (fun r m' => r.1 = hsReadU16At bs off ∧ m' = m) ?_ ?_
  · dsimp only [vals]
    rw [hptr]
    exact bytesReadable_hsReadU16 hle hmax hbr ⟨rfl, rfl⟩
  · rintro ⟨_, ⟨⟩⟩ _ ⟨rfl, rfl⟩; exact hk

/-! ## 4. Stack Array `SeenU16Arr` (`u16 seen[16]`, 32 B) -/

/-- Stack array `u16 seen[16]` (`32` B) tracking up to `16` seen extension types. -/
@[expose] public def SeenU16Arr (pSeen : BitVec 64) (seen : List Nat) (m_s : Mem 64) : Prop :=
  seen.length ≤ 16 ∧ (∀ x ∈ seen, x < 65536) ∧
  ∃ bs : List UInt8, bs.length = 32 ∧ m_s = bs.At pSeen ∧
    ∀ j (hj : j < seen.length),
      (bs.drop (2 * j)).take 2 = Int.toBytes 2 (BitVec.ofNat 16 (seen[j]'hj)).toInt

public theorem seenU16Arr_to_region {pSeen : BitVec 64} {seen : List Nat} {m_s : Mem 64}
    (h : SeenU16Arr pSeen seen m_s) : region pSeen 32 m_s := by
  obtain ⟨_, _, bs, hl, rfl, _⟩ := h; exact ⟨bs, hl, rfl⟩

public theorem seenU16Arr_load {ro : RoState} {pSeen : BitVec 64} {seen : List Nat}
    {R : Mem 64 → Prop} {m : Mem 64} {j : Nat} (hj : j < seen.length)
    (hm : (SeenU16Arr pSeen seen ⋆ R) m) :
    loadVal (roLoadMem ro.mem m) i16 (pSeen + BitVec.ofNat 64 (2 * j)) =
      some (BitVec.ofNat 16 (seen[j]'hj)) := by
  obtain ⟨ms, mR, hu, hd, ⟨_, _, bs, hbsL, rfl, hslot⟩, hR⟩ := sep_iff.mp hm
  have hsep : (Eq (bs.At pSeen) ⋆ R) m := sep_iff.mpr ⟨bs.At pSeen, mR, hu, hd, rfl, hR⟩
  have hld := loadVal_bits_mem_off ro pSeen bs 32 (2 * j) 16 (BitVec.ofNat 16 (seen[j]'hj)) R m
    hbsL (by simp [Ty.bytes, Ty.size]; omega) (by decide)
    (by simpa [Ty.bytes, Ty.size] using hslot j hj) hsep
  rwa [bv64_ofInt_eq_ofNat (by omega)] at hld

public theorem seenU16Arr_push {pSeen : BitVec 64} {seen : List Nat} {et : BitVec 16}
    {R : Mem 64 → Prop} {m : Mem 64} (hlt : seen.length < 16)
    (hm : (SeenU16Arr pSeen seen ⋆ R) m) :
    storeOk m i16 (pSeen + BitVec.ofNat 64 (2 * seen.length)) ∧
    (SeenU16Arr pSeen (seen ++ [et.toNat]) ⋆ R)
      (storeMem m i16 (pSeen + BitVec.ofNat 64 (2 * seen.length)) et) := by
  obtain ⟨ms, mR, hu, hd, ⟨_, hbd, bs, hbsL, rfl, hslot⟩, hR⟩ := sep_iff.mp hm
  have hsep : (Eq (bs.At pSeen) ⋆ R) m := sep_iff.mpr ⟨bs.At pSeen, mR, hu, hd, rfl, hR⟩
  have hf := sep_slice_focus pSeen bs 32 (2 * seen.length) 2 R m hbsL (by omega) (by decide) hsep
  have hmidL : ((bs.drop (2 * seen.length)).take 2).length = 2 :=
    List.length_take_of_le (by rw [List.length_drop, hbsL]; omega)
  have hcell : (cell (t := i16) (pSeen + BitVec.ofNat 64 (2 * seen.length))
      (BitVec.ofInt 16 (Int.ofBytes ((bs.drop (2 * seen.length)).take 2))) ⋆ _) m :=
    sep_mono (fun _ h => by
      rw [cell_i16_eq_bytes]; dsimp only [bytes]; rw [toBytes_ofInt_ofBytes 16 2 rfl hmidL]
      exact h) hf
  obtain ⟨hst, hm'⟩ := store_cell (t := i16) et (by decide) hcell
  refine ⟨hst, ?_⟩
  rw [cell_i16_eq_bytes] at hm'; dsimp only [bytes] at hm'
  let bs' := bs.take (2 * seen.length) ++ Int.toBytes 2 et.toInt ++ bs.drop (2 * seen.length + 2)
  have hbs'L : bs'.length = 32 := by
    simp only [bs', List.length_append, List.length_take, List.length_drop, Int.toBytes_length,
      hbsL]; omega
  have hrep := sep_slice_repack pSeen bs (Int.toBytes 2 et.toInt) bs' 32 (2 * seen.length) 2 R _
    hbsL (Int.toBytes_length 2 _) (by omega) (by decide) rfl hm'
  refine sep_mono (fun _ heq => ?_) hrep
  refine ⟨by simp; omega, fun x hx => ?_, bs', hbs'L, heq.symm, fun j hj => ?_⟩
  · rcases List.mem_append.mp hx with h1 | h2
    · exact hbd x h1
    · simp only [List.mem_singleton] at h2; subst h2; exact et.isLt
  · by_cases hje : j < seen.length
    · have hget : (seen ++ [et.toNat])[j]'hj = seen[j]'hje := List.getElem_append_left hje
      rw [hget]
      have hdrop : (bs'.drop (2 * j)).take 2 = (bs.drop (2 * j)).take 2 := by
        have hpreL : (bs.take (2 * seen.length)).length = 2 * seen.length :=
          List.length_take_of_le (by omega)
        dsimp only [bs']
        rw [List.append_assoc, List.drop_append_of_le_length (by omega),
          List.take_append_of_le_length (by rw [List.length_drop, hpreL]; omega),
          List.drop_take, List.take_take, Nat.min_eq_left (by omega)]
      rw [hdrop]; exact hslot j hje
    · have hjEq : j = seen.length := by simp at hj; omega
      subst hjEq
      have hget : (seen ++ [et.toNat])[seen.length]'hj = et.toNat := by simp
      rw [hget, BitVec.ofNat_toNat, BitVec.setWidth_eq]
      have hpreL : (bs.take (2 * seen.length)).length = 2 * seen.length :=
        List.length_take_of_le (by omega)
      dsimp only [bs']
      rw [List.append_assoc, List.drop_append_of_le_length (by omega),
        List.drop_eq_nil_of_le (by omega), List.nil_append,
        List.take_append_of_le_length (by rw [Int.toBytes_length]; exact Nat.le_refl _),
        List.take_of_length_le (by rw [Int.toBytes_length]; exact Nat.le_refl _)]

/-! ## 5. Transcript Disjointness & Call Helpers -/

public theorem tr_replace_disj_ro {ro : RoState} {trPtr bufPtr : BitVec 64}
    {bt1 bt2 : BufferedTranscript} {cid1? cid2? : Option Tls13Cipher}
    {m1 m2 m_rem : Mem 64}
    (hdisj1 : m1.inter ro.mem = ∅)
    (hm1 : (TranscriptStructMem ro trPtr bt1 cid1? bufPtr ⋆ Eq m_rem) m1)
    (hm2 : (TranscriptStructMem ro trPtr bt2 cid2? bufPtr ⋆ Eq m_rem) m2) :
    m2.inter ro.mem = ∅ := by
  obtain ⟨mt1, _, hu1, hd1, htr1, rfl⟩ := sep_iff.mp hm1
  obtain ⟨tr1, rfl, _⟩ := transcriptStructMem_to_struct htr1
  obtain ⟨mt2, _, hu2, hd2, htr2, rfl⟩ := sep_iff.mp hm2
  obtain ⟨tr2, rfl, _⟩ := transcriptStructMem_to_struct htr2
  obtain ⟨hm1d, hremd⟩ := sep_inter_ro_split hdisj1
    (sep_iff.mpr ⟨tr1.At _, m_rem, hu1, hd1, rfl, rfl⟩)
  exact sep_inter_ro_empty
    (bytes_inter_ro_same_len hm1d
      (by rw [SSL_TRANSCRIPT.toBytes_length, SSL_TRANSCRIPT.toBytes_length]))
    hremd (sep_iff.mpr ⟨tr2.At _, m_rem, hu2, hd2, rfl, rfl⟩)

public theorem tr_init_buf_replace_disj_ro {ro : RoState} {trPtr bufPtr : BitVec 64}
    {bt1 bt2 : BufferedTranscript} {cid1? cid2? : Option Tls13Cipher}
    {buf1 buf2 : List UInt8} {m1 m2 m_rem : Mem 64}
    (hlen : buf1.length = buf2.length)
    (hdisj1 : m1.inter ro.mem = ∅)
    (hm1 : ((TranscriptStructMem ro trPtr bt1 cid1? bufPtr ⋆ Eq (buf1.At bufPtr)) ⋆
      Eq m_rem) m1)
    (hm2 : ((TranscriptStructMem ro trPtr bt2 cid2? bufPtr ⋆ Eq (buf2.At bufPtr)) ⋆
      Eq m_rem) m2) :
    m2.inter ro.mem = ∅ := by
  obtain ⟨m1ab, _, hu1, hd1, h1ab, rfl⟩ := sep_iff.mp hm1
  obtain ⟨m1a, _, hu1a, hd1a, htr1, rfl⟩ := sep_iff.mp h1ab
  obtain ⟨tr1, rfl, _⟩ := transcriptStructMem_to_struct htr1
  obtain ⟨m2ab, _, hu2, hd2, h2ab, rfl⟩ := sep_iff.mp hm2
  obtain ⟨m2a, _, hu2a, hd2a, htr2, rfl⟩ := sep_iff.mp h2ab
  obtain ⟨tr2, rfl, _⟩ := transcriptStructMem_to_struct htr2
  obtain ⟨h1ab_d, hrem_d⟩ := sep_inter_ro_split hdisj1
    (sep_iff.mpr ⟨m1ab, m_rem, hu1, hd1, rfl, rfl⟩)
  obtain ⟨ha_d, hbuf_d⟩ := sep_inter_ro_split h1ab_d
    (sep_iff.mpr ⟨tr1.At _, buf1.At _, hu1a, hd1a, rfl, rfl⟩)
  have hb_d : (tr2.At trPtr).inter ro.mem = ∅ :=
    bytes_inter_ro_same_len ha_d
      (by rw [SSL_TRANSCRIPT.toBytes_length, SSL_TRANSCRIPT.toBytes_length])
  have hbuf2_d : (buf2.At bufPtr).inter ro.mem = ∅ :=
    bytes_inter_ro_same_len hbuf_d hlen
  have h2ab_d : m2ab.inter ro.mem = ∅ :=
    sep_inter_ro_empty hb_d hbuf2_d (sep_iff.mpr ⟨tr2.At _, buf2.At _, hu2a, hd2a, rfl, rfl⟩)
  exact sep_inter_ro_empty h2ab_d hrem_d (sep_iff.mpr ⟨m2ab, m_rem, hu2, hd2, rfl, rfl⟩)

/-- Shared spec discharge for `bssl_transcript_init_hash(&hs->transcript, cipher)` in the valid
path (unifying `bt.md? = some _` and `bt.md? = none` with `trBufZero`). -/
public theorem tr_init_hash_ok_spec {ro : RoState} {hsPtr : BitVec 64} {cipher : BitVec 16}
    {hs : SSL_HANDSHAKE} {bt : BufferedTranscript} {cid? : Option Tls13Cipher} {c : Tls13Cipher}
    {R : Mem 64 → Prop} {m : Mem 64} {X : XPost} {mdPtr : BitVec 64}
    (hv : HsPtrValid hsPtr) (hdisj : m.inter ro.mem = ∅)
    (hcip : cipherIdToCipher? cipher = some c)
    (herrF : bt.err = false) (hmdOk : bt.md?.isSome = true → cid? = some c)
    (hmdAddr : ro.addr (evpMdSym c.hash) = some mdPtr)
    (hbufMax : bt.md? = none → bt.buffer.length < maxHashMsgBytes c.hash)
    (hm_wt : (HsWithTranscriptMem ro hsPtr hs bt cid? ⋆ R) m) :
    let bt1 := if bt.md?.isSome then bt else (bt.initHash (UInt16.ofBitVec cipher)).2
    let trBufZero : Mem 64 → Prop := match bt.md? with
      | none =>
        Eq ((List.replicate bt.buffer.length 0).At hs.transcript.buffer) ⋆
        region (hs.transcript.buffer + BitVec.ofNat 64 bt.buffer.length)
          (bt.bufferCap - bt.buffer.length)
      | some _ => emp
    bsslTranscriptInitHashSpec ro (hsPtr + 48#64, cipher, ()) m
      (fun r m1 => r.1 = 1#32 ∧ m1.inter ro.mem = ∅ ∧
        (TranscriptStructMem ro (hsPtr + 48#64) bt1 (some c) hs.transcript.buffer ⋆
          hsFieldFrame hs hsPtr 48 248 (trBufZero ⋆ R)) m1) X := by
  intro bt1 trBufZero
  have htrPtrNe : hsPtr + 48#64 ≠ 0#64 := hsPtr_add_ne_zero hv (by decide)
  have htrF := hsWithTranscriptMem_focus_tr hm_wt
  obtain ⟨htr0, _⟩ := hsWithTranscriptMem_to_hs hm_wt
  dsimp only [bsslTranscriptInitHashSpec]
  rw [ite_eq_right htrPtrNe]
  cases hmd : bt.md? with
  | some h =>
    have hcid : cid? = some c := hmdOk (by simp [hmd])
    subst hcid
    simp only [hmd, Option.isNone_some, Bool.false_eq_true, ↓reduceIte, emp_sep] at htrF
    refine ⟨bt, some c, hs.transcript.buffer, hsFieldFrame hs hsPtr 48 248 R, htrF, ?_⟩
    rw [ite_eq_right (by simp [herrF]),
      show cipherFromId? (UInt16.ofBitVec cipher) = some c from hcip]
    refine ⟨mdPtr, hmdAddr, ?_⟩
    rw [ite_eq_left (by simp [hmd]), ite_eq_left rfl]
    refine ⟨rfl, hdisj, ?_⟩
    have hbt1Eq : bt1 = bt := by simp [bt1, hmd]
    have htbz : trBufZero = emp := by simp [trBufZero, hmd]
    rw [hbt1Eq, htbz, emp_sep]; exact htrF
  | none =>
    have hcid : cid? = none := by
      unfold TranscriptStructMem at htr0; rw [hmd] at htr0; exact htr0.2.2.1
    subst hcid
    simp only [hmd, Option.isNone_none, ↓reduceIte] at htrF
    unfold TranscriptBufMem at htrF
    obtain ⟨m_rem, hm_eq_tr, hm_R_tr⟩ := sep_eq_rem_intro
      (by fperm htrF : ((TranscriptStructMem ro (hsPtr + 48#64) bt none hs.transcript.buffer ⋆
        Eq (bt.buffer.At hs.transcript.buffer)) ⋆
        (region (hs.transcript.buffer + BitVec.ofNat 64 bt.buffer.length)
          (bt.bufferCap - bt.buffer.length) ⋆ hsFieldFrame hs hsPtr 48 248 R)) m)
    refine ⟨bt, none, hs.transcript.buffer, Eq (bt.buffer.At hs.transcript.buffer) ⋆ Eq m_rem,
      by fperm hm_eq_tr, ?_⟩
    rw [ite_eq_right (by simp [herrF]),
      show cipherFromId? (UInt16.ofBitVec cipher) = some c from hcip]
    refine ⟨mdPtr, hmdAddr, ?_⟩
    rw [ite_eq_right (by simp [hmd])]
    refine ⟨Eq m_rem, hbufMax hmd, hdisj, by fperm hm_eq_tr, fun m1 hm1 => ?_⟩
    have hdisj1 : m1.inter ro.mem = ∅ :=
      tr_init_buf_replace_disj_ro
        (by simp : bt.buffer.length = (List.replicate bt.buffer.length (0 : UInt8)).length)
        hdisj hm_eq_tr (by fperm hm1)
    refine ⟨rfl, hdisj1, ?_⟩
    have hbt1Eq : bt1 = (bt.initHash (UInt16.ofBitVec cipher)).2 := by simp [bt1, hmd]
    have h0 : ((TranscriptStructMem ro (hsPtr + 48#64) bt1 (some c) hs.transcript.buffer ⋆
        Eq ((List.replicate bt.buffer.length 0).At hs.transcript.buffer)) ⋆
        (region (hs.transcript.buffer + BitVec.ofNat 64 bt.buffer.length)
          (bt.bufferCap - bt.buffer.length) ⋆ hsFieldFrame hs hsPtr 48 248 R)) m1 := by
      rw [hbt1Eq]; exact sep_eq_rem_elim (by fperm hm1) hm_R_tr
    dsimp only [trBufZero]; rw [hmd]
    unfold hsFieldFrame at h0 ⊢; fperm h0

/-- Shared spec discharge for `bssl_transcript_update(&hs->transcript, in, in_len)` on
`HsWithTranscriptMem ro hsPtr hs bt cid? ⋆ (region pStk stkSz ⋆ R)` when `bt.md?` may be
`some _` or `none` (covering error, buffer-overflow, and normal update paths). -/
public theorem tr_update_stk_spec {ro : RoState} {hsPtr inPtr inLen pStk : BitVec 64}
    {stkSz : Nat} {hs : SSL_HANDSHAKE} {bt : BufferedTranscript} {cid? : Option Tls13Cipher}
    {msg : List UInt8} {R : Mem 64 → Prop} {m : Mem 64} {Q : Post [i32]} {X : XPost}
    (hml : msg.length = inLen.toNat) (hdisj : m.inter ro.mem = ∅)
    (hm_wt : (HsWithTranscriptMem ro hsPtr hs bt cid? ⋆ (region pStk stkSz ⋆ R)) m)
    (hfb : TrFrameBytesReadable ro m
      (hsFieldFrame hs hsPtr 48 248 (region pStk stkSz ⋆ R)) inPtr msg)
    (hnext : BitVec 32)
    (hpost : if bt.err = true then
        ∀ mf, (HsWithTranscriptMem ro hsPtr hs bt cid? ⋆ R) mf → Q (-80#32, ()) mf
      else match bt.md? with
      | some h => bt.hashedMsgs.length + msg.length < maxHashMsgBytes h ∧
          ∀ hs' mf, hs' = ((hs.set_transcript hs'.transcript).set_state hnext).set_wait 3#32 →
            (HsWithTranscriptMem ro hsPtr hs' (bt.update msg).2 cid? ⋆ R) mf → Q (1#32, ()) mf
      | none => if bt.bufferCap - bt.buffer.length < msg.length then
          ∀ hs' mf, hs' = hs.set_transcript hs'.transcript →
            (HsWithTranscriptMem ro hsPtr hs' { bt with err := true } cid? ⋆ R) mf →
            Q (-80#32, ()) mf
        else
          ∀ hs' mf, hs' = ((hs.set_transcript hs'.transcript).set_state hnext).set_wait 3#32 →
            (HsWithTranscriptMem ro hsPtr hs' (bt.update msg).2 cid? ⋆ R) mf → Q (1#32, ()) mf) :
    bsslTranscriptUpdateSpec ro (hsPtr + 48#64, inPtr, inLen, ()) m
      (fun r m1 => if r.1 ≠ 0#32 then
          ∃ hs1, hs1 = hs.set_transcript hs1.transcript ∧
            (HsWithTranscriptMem ro hsPtr hs1 (bt.update msg).2 cid? ⋆ (region pStk stkSz ⋆ R)) m1 ∧
            ∀ hs' mf, hs' = ((hs.set_transcript hs'.transcript).set_state hnext).set_wait 3#32 →
              (HsWithTranscriptMem ro hsPtr hs' (bt.update msg).2 cid? ⋆ R) mf → Q (1#32, ()) mf
        else ∃ mf, (Eq mf ⋆ region pStk stkSz) m1 ∧ Q (-80#32, ()) mf) X := by
  have htrF := hsWithTranscriptMem_focus_tr hm_wt
  obtain ⟨htr0, _⟩ := hsWithTranscriptMem_to_hs hm_wt
  dsimp only [bsslTranscriptUpdateSpec]
  by_cases herr : bt.err = true
  · rw [ite_eq_left herr] at hpost
    refine ⟨bt, cid?, hs.transcript.buffer,
      (if bt.md?.isNone then TranscriptBufMem hs.transcript.buffer bt else emp) ⋆
        hsFieldFrame hs hsPtr 48 248 (region pStk stkSz ⋆ R), ?_⟩
    rw [ite_eq_left herr]
    refine ⟨htrF, ?_⟩
    rw [ite_eq_right (by decide)]
    obtain ⟨mf, hmf, hm_f⟩ := pop_stack_1
      (by fperm hm_wt : (region pStk stkSz ⋆ (HsWithTranscriptMem ro hsPtr hs bt cid? ⋆ R)) m)
    exact ⟨mf, hmf, hpost mf hm_f⟩
  · rw [ite_eq_right herr] at hpost
    cases hmd : bt.md? with
    | some h =>
      rw [hmd] at hpost
      rcases hpost with ⟨hmaxUpd, hQok⟩
      simp only [hmd, Option.isNone_some, Bool.false_eq_true, ↓reduceIte, emp_sep] at htrF
      refine ⟨bt, cid?, hs.transcript.buffer,
        hsFieldFrame hs hsPtr 48 248 (region pStk stkSz ⋆ R), ?_⟩
      rw [ite_eq_right herr, hmd]
      refine ⟨msg, hml, hmaxUpd, hdisj, htrF, hfb, fun m1 hm1 => ?_⟩
      have hmd1 : (bt.update msg).2.md? = some h := by
        unfold BufferedTranscript.update; rw [ite_eq_right herr, hmd]
      obtain ⟨hs1, _, hhs1, hm1_wt⟩ := hsWithTranscriptMem_repack_tr
        (bt' := (bt.update msg).2) (cid'? := cid?)
        (by simp only [hmd1, Option.isNone_some, Bool.false_eq_true, ↓reduceIte, emp_sep]
            exact hm1)
      rw [ite_eq_left (by decide)]
      exact ⟨hs1, hhs1, hm1_wt, hQok⟩
    | none =>
      rw [hmd] at hpost
      have hcidNone : cid? = none := by
        unfold TranscriptStructMem at htr0; rw [hmd] at htr0; exact htr0.2.2.1
      subst hcidNone
      simp only [hmd, Option.isNone_none, ↓reduceIte] at htrF
      by_cases hovf : bt.bufferCap - bt.buffer.length < msg.length
      · rw [ite_eq_left hovf] at hpost
        refine ⟨bt, none, hs.transcript.buffer,
          TranscriptBufMem hs.transcript.buffer bt ⋆
            hsFieldFrame hs hsPtr 48 248 (region pStk stkSz ⋆ R), ?_⟩
        rw [ite_eq_right herr, hmd, ite_eq_left (by rw [← hml]; exact hovf)]
        refine ⟨htrF, fun m1 hm1 => ?_⟩
        have hbufEq : TranscriptBufMem hs.transcript.buffer bt =
            TranscriptBufMem hs.transcript.buffer { bt with md? := none, err := true } := rfl
        rw [hbufEq] at hm1
        obtain ⟨hs1, _, hhs1, hm1_wt⟩ := hsWithTranscriptMem_repack_tr
          (bt' := { bt with md? := none, err := true }) (cid'? := none)
          (by simp only [Option.isNone_none, ↓reduceIte]; exact hm1)
        rw [ite_eq_right (by decide)]
        obtain ⟨mf, hmf, hm_f⟩ := pop_stack_1
          (by fperm hm1_wt : (region pStk stkSz ⋆
            (HsWithTranscriptMem ro hsPtr hs1 { bt with md? := none, err := true } none ⋆ R)) m1)
        exact ⟨mf, hmf, hpost hs1 mf hhs1 (by simpa [hmd] using hm_f)⟩
      · rw [ite_eq_right hovf] at hpost
        refine ⟨bt, none, hs.transcript.buffer,
          hsFieldFrame hs hsPtr 48 248 (region pStk stkSz ⋆ R), ?_⟩
        rw [ite_eq_right herr, hmd, ite_eq_right (by rw [← hml]; exact hovf)]
        refine ⟨msg, hml, by unfold TranscriptStateMem; fperm htrF, hfb, fun m1 hm1 => ?_⟩
        have hmd1 : (bt.update msg).2.md? = none := by
          unfold BufferedTranscript.update; rw [ite_eq_right herr, hmd, ite_eq_right (by omega)]
        obtain ⟨hs1, _, hhs1, hm1_wt⟩ := hsWithTranscriptMem_repack_tr
          (bt' := (bt.update msg).2) (cid'? := none)
          (by unfold TranscriptStateMem at hm1
              simp only [hmd1, Option.isNone_none, ↓reduceIte]
              change (TranscriptStructMem ro (hsPtr + 48#64) (bt.update msg).2 none
                hs.transcript.buffer ⋆ (TranscriptBufMem hs.transcript.buffer (bt.update msg).2 ⋆
                  hsFieldFrame hs hsPtr 48 248 (region pStk stkSz ⋆ R))) m1
              fperm hm1)
        rw [ite_eq_left (by decide)]
        exact ⟨hs1, hhs1, hm1_wt, hpost⟩

#assert_std3 wpRoInd_let
#assert_std3 wpRoInd_jnz
#assert_std3 wpRoInd_load
#assert_std3 wpRoInd_store
#assert_std3 wpRoInd_jump
#assert_std3 wpRoInd_ret
#assert_std3 capture_mem
#assert_std3 wpRoInd_call_q
#assert_std3 wpRoInd_group1_rev
#assert_std3 bv16_zext32_and_eq_zero
#assert_std3 bv64_and1_eq_zero
#assert_std3 bv32_and_eq_zero_iff
#assert_std3 bv32_or_ofNat
#assert_std3 list_contains_of_getElem
#assert_std3 list_contains_false_of_forall_ne
#assert_std3 loadVal_cell16_ro
#assert_std3 loadVal_cell64_ro
#assert_std3 load_hs_field_bits
#assert_std3 wpRoInd_call_u16
#assert_std3 seenU16Arr_to_region
#assert_std3 seenU16Arr_load
#assert_std3 seenU16Arr_push
#assert_std3 tr_replace_disj_ro
#assert_std3 tr_init_buf_replace_disj_ro
#assert_std3 tr_init_hash_ok_spec
#assert_std3 tr_update_stk_spec

end LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.Tls13Client
