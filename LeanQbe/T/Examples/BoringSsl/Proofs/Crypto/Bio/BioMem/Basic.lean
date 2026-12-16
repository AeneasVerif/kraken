/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BoringSsl.Proofs.Lib.Base
public import LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Mem
public import LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Bio.BioMem
public import LeanQbe.T.Examples.BoringSsl.Src.Crypto.Bio.BioMem
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.BytesUnaligned
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.Bytes
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.WpRoHeadRules
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Logic.FrameCalc.Tactic
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Logic.FrameCalc.Registry
meta import LeanQbe.T.Native.Std3Guard

/-!
# Shared FrameCalc V2.9 Helpers for `BIO_s_mem` (`Proofs.Crypto.Bio.BioMem.Basic`)
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true
set_option framecalc.compactSteps true

namespace LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Bio.BioMem

open Std Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Native
open LeanQbe.T.Examples.Crypto
open LeanQbe.T.Examples.BoringSsl.Spec
open LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Mem
open LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Bio.BioMem
open LeanQbe.T.Examples.BoringSsl.Src
open LeanQbe.T.Examples.BoringSsl.Proofs.Lib.Base
open scoped LeanQbe.T.FC

public theorem wpRoInd_call_m {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv}
    {as bs rs : List Ty} {hint : InlineHint} {f : Sym} {S : Spec as bs} (hS : Γ.Has f S)
    {args : Tup (Arg Val) as} {k : Tup Val bs → Expr Val Cont rs} {m : Mem 64} {Q : Post rs}
    {X : XPost} (hpre : S (vals args) m (fun r m' => wpRoInd ro Γ Ψ Q X (k r) m') X) :
    wpRoInd ro Γ Ψ Q X (.call f (hint := hint) args k) m :=
  ⟨_, _, hS _ _ _ _ hpre, fun _ _ hr => hr, fun _ _ _ _ hx => hx⟩

public theorem wpRoInd_while_record_mem {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv}
    {rs ts : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {bodies : Tup Cont [ts] → Blocks Val Cont rs [ts]} {entry : Tup Cont [ts] → Expr Val Cont rs}
    {α : Type _} (proj : α → Tup Val ts) (μ : α → Nat) (Inv : α → Mem 64 → Prop)
    (hentry : ∀ J : Cont ts, (∀ st ml, Inv st ml → J (proj st) ml) →
      wpRoInd ro Γ Ψ Q X (entry (J, ())) m)
    (hbody : ∀ (J : Cont ts) (st : α) (ml : Mem 64), Inv st ml →
      (∀ st' ml', μ st' < μ st → Inv st' ml' → J (proj st') ml') →
      wpRoInd ro Γ Ψ Q X (Blocks.get (bodies (J, ())) .here (proj st)) ml) :
    wpRoInd ro Γ Ψ Q X (.group (sig := [ts]) bodies entry) m := by
  simp only [wpRoInd]; rintro ⟨J, ⟨⟩⟩ hc
  cases hcons : bodies (J, ()) with
  | cons b _ =>
    have hc' : ∀ xs ml, wpRoInd ro Γ Ψ Q X (b xs) ml → J xs ml := by rw [hcons] at hc; exact hc.1
    have hP : ∀ n st ml, μ st = n → Inv st ml → J (proj st) ml := by
      intro n; induction n using Nat.strongRecOn with
      | _ n ih =>
        intro st ml hμ hi; refine hc' (proj st) ml ?_
        have hb := hbody J st ml hi fun st' ml' hlt hi' => ih (μ st') (hμ ▸ hlt) st' ml' rfl hi'
        simpa only [hcons, Blocks.get] using hb
    exact hentry J fun st ml hi => hP (μ st) st ml rfl hi

public theorem bytes_eq_eq_At (p : BitVec 64) (bs : List UInt8) :
    bytes p bs = Eq (bs.At p) := ChaChaPoly.bytes_eq_eq_At p bs

public theorem region_to_eq_At {p : BitVec 64} {n : Nat} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (region p n ⋆ R) m) : ∃ bs : List UInt8, bs.length = n ∧ (Eq (bs.At p) ⋆ R) m := by
  rcases sep_iff.mp hm with ⟨_, m2, hu, hd, ⟨bs, hl, rfl⟩, hR⟩
  exact ⟨bs, hl, sep_iff.mpr ⟨bs.At p, m2, hu, hd, rfl, hR⟩⟩

public theorem eq_At_to_region_sep {p : BitVec 64} {bs : List UInt8} {n : Nat}
    {R : Mem 64 → Prop} {m : Mem 64} (hl : bs.length = n) (hm : (Eq (bs.At p) ⋆ R) m) :
    (region p n ⋆ R) m := sep_mono (fun _ h => ⟨bs, hl, h.symm⟩) hm

public theorem cell_i32_to_bytes_eq (p : BitVec 64) (v : BitVec 32) :
    cell (t := i32) p v = Eq ((Int.toBytes 4 v.toInt).At p) := by
  rw [FC.cell_i32_eq_bytes, bytes_eq_eq_At]

public theorem cell64_to_bytes_eq (p : BitVec 64) (v : BitVec 64) :
    cell64 p v = Eq ((Int.toBytes 8 v.toInt).At p) := rfl

public theorem sep_bytes_merge {p : BitVec 64} {xs ys : List UInt8} {R : Mem 64 → Prop}
    {m : Mem 64} (hfit : xs.length + ys.length ≤ 2 ^ 64)
    (hm : (Eq (xs.At p) ⋆ Eq (ys.At (p + BitVec.ofNat 64 xs.length)) ⋆ R) m) :
    (Eq ((xs ++ ys).At p) ⋆ R) m := by rw [Mem.At_append_sep xs ys p hfit]; fperm hm

public theorem sep_bytes_split {p : BitVec 64} {xs ys : List UInt8} {R : Mem 64 → Prop}
    {m : Mem 64} (hfit : xs.length + ys.length ≤ 2 ^ 64) (hm : (Eq ((xs ++ ys).At p) ⋆ R) m) :
    (Eq (xs.At p) ⋆ Eq (ys.At (p + BitVec.ofNat 64 xs.length)) ⋆ R) m := by
  rw [Mem.At_append_sep xs ys p hfit] at hm; fperm hm

public theorem bv64_add_ofNat {a b : Nat} (hlt : a + b < 2 ^ 64) :
    BitVec.ofNat 64 a + BitVec.ofNat 64 b = BitVec.ofNat 64 (a + b) := by
  apply BitVec.eq_of_toNat_eq; simp [Nat.mod_eq_of_lt (by omega : a < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : b < 2 ^ 64), Nat.mod_eq_of_lt hlt]

public theorem bv64_sub_ofNat {a b : Nat} (hle : b ≤ a) (hlt : a < 2 ^ 64) :
    BitVec.ofNat 64 a - BitVec.ofNat 64 b = BitVec.ofNat 64 (a - b) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; simp [Nat.mod_eq_of_lt hlt,
    Nat.mod_eq_of_lt (by omega : b < 2 ^ 64)]; exact hle)]
  simp [Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt (by omega : b < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : a - b < 2 ^ 64)]

public theorem bv64_trunc32_ofNat {n : Nat} (h : n < 2 ^ 32) :
    BitVec.setWidth 32 (BitVec.ofNat 64 n) = BitVec.ofNat 32 n :=
  BitVec.eq_of_toNat_eq (by simp [Nat.mod_eq_of_lt h])

public theorem bv32_slt0_false_lt {l : BitVec 32} (h : l.slt 0#32 = false) :
    l.toNat < 2 ^ 31 := by
  have h1 : ¬ l.toInt < 0 := by
    intro hlt
    have : l.slt 0#32 = true := by simp [BitVec.slt, hlt]
    rw [this] at h; exact Bool.noConfusion h
  rw [BitVec.toInt_eq_toNat_cond] at h1
  split at h1
  · omega
  · have := l.isLt; omega

public theorem bv32_sle0_false_pos {l : BitVec 32} (h : l.sle 0#32 = false) :
    0 < l.toNat ∧ l.toNat < 2 ^ 31 := by
  have h1 : ¬ l.toInt ≤ 0 := by
    intro hle
    have : l.sle 0#32 = true := by simp [BitVec.sle, hle]
    rw [this] at h; exact Bool.noConfusion h
  rw [BitVec.toInt_eq_toNat_cond] at h1
  split at h1
  · omega
  · have := l.isLt; omega

public theorem bv32_sext64_pos {l : BitVec 32} (hl : l.toNat < 2 ^ 31) :
    BitVec.signExtend 64 l = BitVec.ofNat 64 l.toNat := by
  apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_signExtend]
  have hmsb : l.msb = false := by
    rw [BitVec.msb_eq_toInt]; simp only [BitVec.toInt_eq_toNat_cond,
      show 2 * l.toNat < 2 ^ 32 by omega, ↓reduceIte, decide_eq_false_iff_not]; omega
  simp [hmsb, Nat.mod_eq_of_lt (by omega : l.toNat < 2 ^ 64)]

public theorem bio_bwrite_sext_eq {l : BitVec 32} {n : Nat} (hl : l.toNat < 2 ^ 31)
    (h : l.toNat = n) : BitVec.signExtend 64 l = BitVec.ofNat 64 n := by rw [bv32_sext64_pos hl, h]

public theorem bio_bwrite_sub_eq {a b n : Nat} (hle : b ≤ a) (hlt : a < 2 ^ 64) (h : a - b = n) :
    BitVec.ofNat 64 a - BitVec.ofNat 64 b = BitVec.ofNat 64 n := by rw [bv64_sub_ofNat hle hlt, h]

/-! ## 1. `BSSL_BIO_MEM` Layout & `region 40` Cell Splitting -/

private theorem list_split6_40 (xs : List UInt8) (h : xs.length = 40) :
    xs = xs.take 8 ++ (xs.drop 8).take 8 ++ (xs.drop 16).take 8 ++ (xs.drop 24).take 8 ++
      (xs.drop 32).take 4 ++ (xs.drop 36).take 4 := by
  have step (k n : Nat) (ys : List UInt8) : ys.drop k = (ys.drop k).take n ++ ys.drop (k + n) := by
    simpa [List.drop_drop, Nat.add_comm] using (List.take_append_drop n (ys.drop k)).symm
  have hd40 : xs.drop 40 = [] := List.drop_of_length_le (by omega)
  have h0 := (List.take_append_drop 8 xs).symm
  rw [step 8 8, step 16 8, step 24 8, step 32 4, step 36 4, hd40, List.append_nil] at h0
  simpa [List.append_assoc] using h0

public theorem bioMem_At_eq_cells (bio : BSSL_BIO_MEM) (p : BitVec 64) :
    Eq (bio.At p) = (cell64 p bio.buf ⋆ cell64 (p + 8#64) bio.cap ⋆ cell64 (p + 16#64) bio.rd ⋆
      cell64 (p + 24#64) bio.wr ⋆ cell (t := i32) (p + 32#64) bio.flags ⋆
      cell (t := i32) (p + 36#64) bio.eof) := by
  have hsp := list_split6_40 bio.toBytes (BSSL_BIO_MEM.toBytes_length bio)
  rw [BSSL_BIO_MEM.slice_buf, BSSL_BIO_MEM.slice_cap, BSSL_BIO_MEM.slice_rd,
    BSSL_BIO_MEM.slice_wr, BSSL_BIO_MEM.slice_flags, BSSL_BIO_MEM.slice_eof] at hsp
  have h8 : ∀ v : BitVec 64, (Int.toBytes 8 v.toInt).length = 8 := fun _ => Int.toBytes_length 8 _
  have h4 : ∀ v : BitVec 32, (Int.toBytes 4 v.toInt).length = 4 := fun _ => Int.toBytes_length 4 _
  change Eq (bio.toBytes.At p) = _; conv => lhs; rw [hsp]
  rw [Mem.At_append_sep _ _ p (by simp [h8, h4]), Mem.At_append_sep _ _ p (by simp [h8, h4]),
    Mem.At_append_sep _ _ p (by simp [h8]), Mem.At_append_sep _ _ p (by simp [h8]),
    Mem.At_append_sep _ _ p (by simp [h8])]
  simp only [List.length_append, h8, h4, ← cell64_to_bytes_eq, ← cell_i32_to_bytes_eq]

public theorem region_40_to_bioMem_cells {p : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (region p 40 ⋆ R) m) :
    ∃ (v0 v1 v2 v3 : BitVec 64) (v4 v5 : BitVec 32),
      (cell64 p v0 ⋆ cell64 (p + 8#64) v1 ⋆ cell64 (p + 16#64) v2 ⋆ cell64 (p + 24#64) v3 ⋆
        cell (t := i32) (p + 32#64) v4 ⋆ cell (t := i32) (p + 36#64) v5 ⋆ R) m := by
  rw [show (40 : Nat) = 8 + (8 + (8 + (8 + (4 + 4)))) from rfl,
    region_split (by decide), region_split (by decide), region_split (by decide),
    region_split (by decide), region_split (by decide)] at hm
  simp only [BitVec.add_assoc, show (8#64 : BitVec 64) + 8#64 = 16#64 from rfl] at hm
  have hc0 := sep_mono (fun _ hf => region_to_cell_bits (b := 8) hf)
    (by fperm hm : (region p 8 ⋆ _) m)
  rw [sep_ex_l] at hc0; obtain ⟨v0, hc0⟩ := hc0
  have hc1 := sep_mono (fun _ hf => region_to_cell_bits (b := 8) hf)
    (by fperm hc0 : (region (p + 8#64) 8 ⋆ _) m)
  rw [sep_ex_l] at hc1; obtain ⟨v1, hc1⟩ := hc1
  have hc2 := sep_mono (fun _ hf => region_to_cell_bits (b := 8) hf)
    (by fperm hc1 : (region (p + 16#64) 8 ⋆ _) m)
  rw [sep_ex_l] at hc2; obtain ⟨v2, hc2⟩ := hc2
  have hc3 := sep_mono (fun _ hf => region_to_cell_bits (b := 8) hf)
    (by fperm hc2 : (region (p + 24#64) 8 ⋆ _) m)
  rw [sep_ex_l] at hc3; obtain ⟨v3, hc3⟩ := hc3
  have hc4 := sep_mono (fun _ hf => region_to_cell_bits (b := 4) hf)
    (by fperm hc3 : (region (p + 32#64) 4 ⋆ _) m)
  rw [sep_ex_l] at hc4; obtain ⟨v4, hc4⟩ := hc4
  have hc5 := sep_mono (fun _ hf => region_to_cell_bits (b := 4) hf)
    (by fperm hc4 : (region (p + 36#64) 4 ⋆ _) m)
  rw [sep_ex_l] at hc5; obtain ⟨v5, hc5⟩ := hc5
  refine ⟨v0, v1, v2, v3, v4, v5, ?_⟩
  rw [← FC.cell_i64_eq, ← FC.cell_i64_eq, ← FC.cell_i64_eq, ← FC.cell_i64_eq]; fperm hc5

/-! ## 2. Frame Readability, `bwrite` Monotonicity, `BytesReadable` Loads, & `takeUpToInclusive` -/

public theorem bioFrameBytes_take_weaken {ro : RoState} {m m1 : Mem 64} {P R : Mem 64 → Prop}
    {d : BitVec 64} {src : List UInt8} {n : Nat}
    (hn : n ≤ src.length) (hlt : src.length < 2 ^ 64)
    (hdisj : m.inter ro.mem = ∅ → m1.inter ro.mem = ∅)
    (hread : BioFrameBytesReadable ro m R d src) :
    (∀ mr, (P ⋆ R) mr → ∃ R', (Eq ((src.take n).At d) ⋆ R') mr) ∨
    (m1.inter ro.mem = ∅ ∧ ∃ R_ro, (Eq ((src.take n).At d) ⋆ R_ro) ro.mem) := by
  have hsp : ∀ {R0 : Mem 64 → Prop} {mx : Mem 64}, (Eq (src.At d) ⋆ R0) mx →
      ∃ R', (Eq ((src.take n).At d) ⋆ R') mx := fun hmx => by
    have h1 := sep_bytes_split (p := d) (xs := src.take n) (ys := src.drop n)
      (by simp; omega) (by rw [List.take_append_drop]; exact hmx)
    exact ⟨_, by fperm h1⟩
  rcases hread with hram | ⟨hdm, R_ro, hro⟩
  · left; intro mr hmr
    rcases sep_iff.mp hmr with ⟨m1', m2', hu, hd, _, h2'⟩
    rcases hram m2' h2' with ⟨R1, hsub⟩
    rcases hsp hsub with ⟨R2, htk⟩
    have hj : (Eq m1' ⋆ (Eq ((src.take n).At d) ⋆ R2)) mr :=
      sep_iff.mpr ⟨m1', m2', hu, hd, rfl, htk⟩
    exact ⟨R2 ⋆ Eq m1', by fperm hj⟩
  · right; exact ⟨hdisj hdm, hsp hro⟩

public theorem bsslBioMemBwriteSpec_mono {ro : RoState} {xs m Q1 Q2 X1 X2}
    (h : bsslBioMemBwriteSpec ro xs m Q1 X1) (himp : ∀ r m', Q1 r m' → Q2 r m') :
    bsslBioMemBwriteSpec ro xs m Q2 X2 := by
  rcases xs with ⟨b, d, l, ⟨⟩⟩; dsimp only [bsslBioMemBwriteSpec] at h ⊢
  by_cases h1 : b = 0#64 ∨ d = 0#64 ∨ l.slt 0#32
  · rw [ite_eq_left h1] at h ⊢; exact himp _ _ h
  · rw [ite_eq_right h1] at h ⊢
    by_cases h2 : l = 0#32
    · rw [ite_eq_left h2] at h ⊢; exact himp _ _ h
    · rw [ite_eq_right h2] at h ⊢
      rcases h with ⟨bio, R0, hm0, hrest⟩
      refine ⟨bio, R0, hm0, ?_⟩
      by_cases hb0 : bio.buf = 0#64
      · rw [ite_eq_left hb0] at hrest ⊢; exact himp _ _ hrest
      · rw [ite_eq_right hb0] at hrest ⊢
        by_cases hfull : bio.cap.toNat ≤ if bio.rd = bio.wr then 0 else bio.wr.toNat
        · rw [ite_eq_left hfull] at hrest ⊢; exact fun m' hm' => himp _ _ (hrest m' hm')
        · rw [ite_eq_right hfull] at hrest ⊢
          rcases hrest with ⟨buf, src, R, hwf, hsl, hm, hread, hQ⟩
          exact ⟨buf, src, R, hwf, hsl, hm, hread, fun m' hwf' hm' => himp _ _ (hQ m' hwf' hm')⟩

private theorem loadVal_i8_at {bs : List UInt8} {s : BitVec 64} {i : Nat}
    (hi : i < bs.length) (hi64 : i < 2 ^ 64) (hlen : bs.length ≤ 2 ^ 64) :
    loadVal (bs.At s) i8 (s + BitVec.ofNat 64 i) = some (bs[i]'hi).toBitVec := by
  have hg : (bs.At s).get? (s + BitVec.ofNat 64 i) = some (bs[i]'hi) := by
    rw [get?_At_idx bs s i hi64 hlen, List.getElem?_eq_getElem hi]
  unfold loadVal
  rw [mem_loadInt_def, mem_loadBytes_def]
  simp only [Ty.bytes, Ty.size, i8, List.range_succ, List.range_zero, List.nil_append,
    List.map_cons, List.map_nil, BitVec.add_zero, hg, List.mapM_cons, List.mapM_nil, id_eq,
    Option.pure_def]
  change some (BitVec.ofInt 8 (Int.ofBytes [bs[i]'hi])) = some (bs[i]'hi).toBitVec
  congr 1
  have h1 : Int.ofBytes [bs[i]'hi] = ((bs[i]'hi).toNat : Int) := by simp [Int.ofBytes]
  rw [h1]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofInt]
  have hlt := (bs[i]'hi).toBitVec.isLt
  change (bs[i]'hi).toNat < 2 ^ 8 at hlt
  change (((bs[i]'hi).toNat : Int) % (2 ^ 8 : Nat)).toNat = (bs[i]'hi).toNat
  omega

public theorem load_byte_of_bytesReadable {ro : RoState} {m : Mem 64} {s : BitVec 64}
    {strBs : List UInt8} {i : Nat} (hbr : BytesReadable ro m s strBs)
    (hlen : strBs.length ≤ 2 ^ 64) (hi : i < strBs.length) (hi64 : i < 2 ^ 64) :
    loadVal (roLoadMem ro.mem m) i8 (s + BitVec.ofNat 64 i) = some (strBs[i]'hi).toBitVec := by
  have h1 := loadVal_i8_at (s := s) hi hi64 hlen
  rcases hbr with ⟨R, hm⟩ | ⟨hdisj, R_ro, hro⟩
  · exact loadVal_roLoadMem_of_mem (loadVal_of_sep_eq_at hm h1)
  · exact loadVal_roLoadMem_of_sep_ro hdisj hro h1

public theorem takeUpToInclusive_prefix (xs : List UInt8) (stop : UInt8) :
    ∃ rest, xs = takeUpToInclusive xs stop ++ rest := by
  induction xs with
  | nil => exact ⟨[], rfl⟩
  | cons x tl ih =>
    simp only [takeUpToInclusive]
    by_cases hx : (x == stop) = true
    · rw [ite_eq_left hx]; exact ⟨tl, rfl⟩
    · rw [ite_eq_right hx]
      rcases ih with ⟨rest, hrest⟩
      exact ⟨rest, congrArg (x :: ·) hrest⟩

public theorem takeUpToInclusive_eq_take (xs : List UInt8) (stop : UInt8) :
    takeUpToInclusive xs stop = xs.take (takeUpToInclusive xs stop).length := by
  rcases takeUpToInclusive_prefix xs stop with ⟨rest, hrest⟩
  have h1 := congrArg (List.take (takeUpToInclusive xs stop).length) hrest
  rw [List.take_left] at h1
  exact h1.symm

public theorem takeUpToInclusive_length_le (xs : List UInt8) (stop : UInt8) :
    (takeUpToInclusive xs stop).length ≤ xs.length := by
  rcases takeUpToInclusive_prefix xs stop with ⟨rest, hrest⟩
  have := congrArg List.length hrest; rw [List.length_append] at this; omega

public theorem takeUpToInclusive_length_pos {xs : List UInt8}
    (hpos : 0 < xs.length) (stop : UInt8) :
    0 < (takeUpToInclusive xs stop).length := by
  cases xs with
  | nil => simp at hpos
  | cons x tl =>
    simp only [takeUpToInclusive]
    by_cases hx : (x == stop) = true <;> simp [hx]

public theorem takeUpToInclusive_no_stop_before (xs : List UInt8) (stop : UInt8) :
    ∀ i (hi : i + 1 < (takeUpToInclusive xs stop).length),
      xs[i]'(Nat.lt_of_lt_of_le (by omega) (takeUpToInclusive_length_le xs stop)) ≠ stop := by
  induction xs with
  | nil => intro i hi; simp [takeUpToInclusive] at hi
  | cons x tl ih =>
    intro i hi
    simp only [takeUpToInclusive] at hi
    by_cases hx : (x == stop) = true
    · rw [ite_eq_left hx] at hi; simp at hi
    · rw [ite_eq_right hx] at hi
      cases i with
      | zero => exact fun heq => hx (beq_iff_eq.mpr heq)
      | succ k =>
        simp only [List.length_cons] at hi
        exact ih k (by omega)

public theorem takeUpToInclusive_last (xs : List UInt8) (stop : UInt8)
    (hpos : 0 < xs.length) :
    let n := (takeUpToInclusive xs stop).length
    xs[n - 1]'(Nat.lt_of_lt_of_le (by have := takeUpToInclusive_length_pos hpos stop; omega)
      (takeUpToInclusive_length_le xs stop)) = stop ∨ n = xs.length := by
  induction xs with
  | nil => simp at hpos
  | cons x tl ih =>
    cases hx : (x == stop) with
    | true =>
      have hlen1 : (takeUpToInclusive (x :: tl) stop).length = 1 := by
        simp [takeUpToInclusive, hx]
      left
      simp only [hlen1, Nat.sub_self, List.getElem_cons_zero]
      exact beq_iff_eq.mp hx
    | false =>
      cases tl with
      | nil =>
        right; simp [takeUpToInclusive, hx]
      | cons y tl' =>
        have htlpos : 0 < (y :: tl').length := Nat.succ_pos _
        have hrec := ih htlpos
        dsimp only at hrec ⊢
        have hlenPos := takeUpToInclusive_length_pos htlpos stop
        have hstep : (takeUpToInclusive (x :: y :: tl') stop).length =
            (takeUpToInclusive (y :: tl') stop).length + 1 := by
          simp [takeUpToInclusive, hx]
        rcases hrec with hstop | heq
        · left
          have hidx : (takeUpToInclusive (x :: y :: tl') stop).length - 1 =
              ((takeUpToInclusive (y :: tl') stop).length - 1) + 1 := by omega
          simp only [hidx, List.getElem_cons_succ]; exact hstop
        · right; simp [hstep, heq]

#assert_std3 wpRoInd_call_m
#assert_std3 wpRoInd_while_record_mem
#assert_std3 bytes_eq_eq_At
#assert_std3 region_to_eq_At
#assert_std3 eq_At_to_region_sep
#assert_std3 cell_i32_to_bytes_eq
#assert_std3 cell64_to_bytes_eq
#assert_std3 sep_bytes_merge
#assert_std3 sep_bytes_split
#assert_std3 bv64_add_ofNat
#assert_std3 bv64_sub_ofNat
#assert_std3 bv64_trunc32_ofNat
#assert_std3 bv32_slt0_false_lt
#assert_std3 bv32_sle0_false_pos
#assert_std3 bv32_sext64_pos
#assert_std3 bio_bwrite_sext_eq
#assert_std3 bio_bwrite_sub_eq
#assert_std3 bioMem_At_eq_cells
#assert_std3 region_40_to_bioMem_cells
#assert_std3 bioFrameBytes_take_weaken
#assert_std3 bsslBioMemBwriteSpec_mono
#assert_std3 load_byte_of_bytesReadable
#assert_std3 takeUpToInclusive_prefix
#assert_std3 takeUpToInclusive_eq_take
#assert_std3 takeUpToInclusive_length_le
#assert_std3 takeUpToInclusive_length_pos
#assert_std3 takeUpToInclusive_no_stop_before
#assert_std3 takeUpToInclusive_last

end LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Bio.BioMem
