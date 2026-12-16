/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpCanon
public import LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpDecode
public import LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpDecode2
public import LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpEmbed
public import LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpPlain
public import LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpBadHdr
public import LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpL1Env
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.Std.Loop
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.WpRoHeadRules
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Native.Std3Guard
import Kraken.Separation

/-!
# Structurally-Recursive String Hash, Name Construction, & Full Valid `LKSF` Decode WPs in Layer 1
(`SingleFile/FullWpL1Decode`)

Architecture-free (`0` ISA imports, `0` `Core.Cert` imports, `0` `lkHashStrBlocks._unsafe_rec`,
`set_option framecalc.check true`, `XPost := False`, `<= std3`, `0` `sorry`, `0` `maxHeartbeats`):

1. **Structurally-Recursive MurmurHash64A (`sfHashStrBytes`, `0` `_unsafe_rec`!):**
   - `sf_hash_str_bytes_wp`, `sf_string_hash_wp`, `sf_name_mk_str_wp` + Layer-1 lifts into
     `sfCanonΓL1 lkSfRtLiveMod ro` (auto-lifted to Arm64 SWAR via `foldFnEnv_rtLive_le_swar`).
2. **All SingleFile `Decode` Layer-1 Capabilities in `sfCanonΓL1 lkSfRtLiveMod ro`:**
   `lk_sf_cur_u8`, `lk_sf_free_obj_array`, `lk_sf_alloc_zero_u64s`, `lk_sf_free_mode_v_spec`
   (all-zero), `lk_sf_dec_hints`, `lk_sf_dec_string`, `lk_sf_dec_idx_list` (empty),
   `lk_sf_dec_names`, `lk_sf_dec_levels`, `lk_sf_dec_expr_one` (Sort), `lk_sf_dec_exprs`,
   `lk_sf_dec_cval`, `lk_sf_dec_decl_one` (defn).
3. **Valid 1-Declaration `LKSF` `lk_sf_decode_file` WP (`lk_sf_decode_file_ok_wp` &
   `sfCanonΓL1_has_decode_file_ok`):**
   verifies full decoding of valid non-empty `LKSF` declaration streams (`sfStreamDefP0` &
   `sfStreamBadSort`), returning `0#32` with `*out_decls = decls`, `*out_n = 1#64`, and freeing
   all temporary decode tables (`exprs`, `levels`, `names`, `st`).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpL1Decode

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Index64 LeanQbe.T.Rep
open LeanQbe.T.Std.Alloc.Spec
open LeanQbe.T.Std.Alloc.Growable.Src.MultiHeap
open LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.MpzBridge
open LeanQbe.T.Examples.LeanKernel.Runtime.Spec
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObj2
open LeanQbe.T.Examples.LeanKernel.Core.Name
open LeanQbe.T.Examples.LeanKernel.Core.Level
open LeanQbe.T.Examples.LeanKernel.Core.Expr
open LeanQbe.T.Examples.LeanKernel.Core.ExprEq
open LeanQbe.T.Examples.LeanKernel.Core.Abstract
open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Core.ProofsExprCtors
open LeanQbe.T.Examples.LeanKernel.Env.Decl
open LeanQbe.T.Examples.LeanKernel.Env.Spec
open LeanQbe.T.Examples.LeanKernel.Env.ProofsDecl
open LeanQbe.T.Examples.LeanKernel.Env.ProofsDeclCtors
open LeanQbe.T.Examples.LeanKernel.SingleFile.Decode
open LeanQbe.T.Examples.LeanKernel.SingleFile.Kernel
open LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpCanon
open LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpDecode
open LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpDecode2
open LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpEmbed
open LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpPlain
open LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpBadHdr
open LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpL1Env
open scoped LeanQbe.T.FC

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.FullWpL1Decode leaked arch imports: {arch.toList}"

public section

attribute [local irreducible] sfCanonΓL1

private theorem list_sublist_of_filter_eq {α : Type _} (p : α → Bool) {xs ys : List α}
    (h : ys.filter p = xs) : List.Sublist xs ys :=
  h ▸ List.filter_sublist

/-! ## 1. Structurally-Recursive MurmurHash64A (`0` `_unsafe_rec`) & `lk_name_mk_str` WP -/

/-- Pure 8-byte LE block loader for MurmurHash64A. -/
@[expose] def sfHashStrBlock (bs : List UInt8) (off : Nat) : BitVec 64 :=
  let b0 : BitVec 64 := (bs.getD off 0).toBitVec.setWidth 64
  let b (k : Nat) : BitVec 64 := (bs.getD (off + k) 0).toBitVec.setWidth 64
  b0 ||| (b 1 <<< 8) ||| (b 2 <<< 16) ||| (b 3 <<< 24) |||
    (b 4 <<< 32) ||| (b 5 <<< 40) ||| (b 6 <<< 48) ||| (b 7 <<< 56)

/-- Single-block MurmurHash64A mixing step (`0` recursion). -/
@[expose] def sfHashBlockStep (bs : List UInt8) (i : Nat) (h : BitVec 64) : BitVec 64 :=
  let m : BitVec 64 := 0xc6a4a7935bd1e995#64
  let k0 := sfHashStrBlock bs (i * 8)
  let k1 := k0 * m
  let k2 := k1 ^^^ (k1 >>> 47)
  let k3 := k2 * m
  (h ^^^ k3) * m

/-- Pure `Nat.rec` iterator parameterized by `step` (`0` `_unsafe_rec`, instant kernel check!). -/
@[expose] def sfIterBlocks (step : Nat → BitVec 64 → BitVec 64) (nblocks : Nat) :
    Nat → BitVec 64 → BitVec 64 :=
  Nat.rec (fun _ h => h) (fun _ ih i h => ih (i + 1) (step i h)) nblocks

theorem sfIterBlocks_zero (step : Nat → BitVec 64 → BitVec 64) (i : Nat) (h : BitVec 64) :
    sfIterBlocks step 0 i h = h := rfl

theorem sfIterBlocks_succ (step : Nat → BitVec 64 → BitVec 64) (n i : Nat) (h : BitVec 64) :
    sfIterBlocks step (n + 1) i h = sfIterBlocks step n (i + 1) (step i h) := rfl

/-- Pure `Nat.rec` MurmurHash64A block loop (`0` `_unsafe_rec`, instant `#assert_std3`!). -/
@[expose] def sfHashStrBlocks (bs : List UInt8) (nblocks : Nat) (i : Nat) (h : BitVec 64) :
    BitVec 64 :=
  sfIterBlocks (sfHashBlockStep bs) nblocks i h

theorem sfHashStrBlocks_zero (bs : List UInt8) (i : Nat) (h : BitVec 64) :
    sfHashStrBlocks bs 0 i h = h := sfIterBlocks_zero _ i h

theorem sfHashStrBlocks_succ (bs : List UInt8) (n i : Nat) (h : BitVec 64) :
    sfHashStrBlocks bs (n + 1) i h = sfHashStrBlocks bs n (i + 1) (sfHashBlockStep bs i h) :=
  sfIterBlocks_succ _ n i h

/-- Single-byte MurmurHash64A tail mixing step (`0` recursion). -/
@[expose] def sfHashTailStep (bs : List UInt8) (tailOff j : Nat) (h : BitVec 64) : BitVec 64 :=
  let b : BitVec 64 := (bs.getD (tailOff + j) 0).toBitVec.setWidth 64
  h ^^^ (b <<< (j * 8))

/-- Pure `Nat.rec` MurmurHash64A tail loop (`0` `_unsafe_rec`, instant `#assert_std3`!). -/
@[expose] def sfHashStrTail (bs : List UInt8) (tailOff rem : Nat) : BitVec 64 → BitVec 64 :=
  Nat.rec (fun h => h) (fun j ih h => ih (sfHashTailStep bs tailOff j h)) rem

theorem sfHashStrTail_zero (bs : List UInt8) (tailOff : Nat) (h : BitVec 64) :
    sfHashStrTail bs tailOff 0 h = h := rfl

theorem sfHashStrTail_succ (bs : List UInt8) (tailOff j : Nat) (h : BitVec 64) :
    sfHashStrTail bs tailOff (j + 1) h =
      sfHashStrTail bs tailOff j (sfHashTailStep bs tailOff j h) := rfl

/-- Structurally recursive MurmurHash64A matching `lk_hash_str_bytes` (`0` `_unsafe_rec`!). -/
@[expose] def sfHashStrBytes (bs : List UInt8) (seed : BitVec 64 := 11#64) : BitVec 64 :=
  let m : BitVec 64 := 0xc6a4a7935bd1e995#64
  let h0 := seed ^^^ (BitVec.ofNat 64 bs.length * m)
  let nblocks := bs.length / 8
  let h1 := sfHashStrBlocks bs nblocks 0 h0
  let rem := bs.length % 8
  let h2 := if rem = 0 then h1 else (sfHashStrTail bs (nblocks * 8) rem h1) * m
  let h3 := (h2 ^^^ (h2 >>> 47)) * m
  h3 ^^^ (h3 >>> 47)

/-- Specification for `lk_hash_str_bytes` using structurally-recursive `sfHashStrBytes`. -/
@[expose] def sfHashStrBytesSpec : Spec [i64, i64, i64] [i64] :=
  fun (data, len, seed, ()) m Q _ =>
    ∃ (bs : List UInt8) (F : Mem 64 → Prop),
      bs.length < 2 ^ 64 ∧ len = BitVec.ofNat 64 bs.length ∧
      (bytes data bs ⋆ F) m ∧ Q (sfHashStrBytes bs seed, ()) m

private theorem sf_bv64_shr3_toNat (x : BitVec 64) : (x >>> (3 : Nat)).toNat = x.toNat / 8 := by
  simp [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]

private theorem sf_bv64_and7_toNat (x : BitVec 64) : (x &&& 7#64).toNat = x.toNat % 8 := by
  have h := BitVec.toNat_and x 7#64
  rw [h, show (7#64 : BitVec 64).toNat = 2 ^ 3 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]

private theorem sf_bv64_shl3_eq_mul8 (x : BitVec 64) :
    x <<< (3 : Nat) = BitVec.ofNat 64 (x.toNat * 8) := by
  apply BitVec.eq_of_toNat_eq
  simp; omega

private theorem sf_loadVal_i8_bytes_at {bs : List UInt8} {base : BitVec 64} {off : Nat}
    {F : Mem 64 → Prop} {m : Mem 64} (hoff : off < bs.length) (hfit : bs.length < 2 ^ 64)
    (hm : (bytes base bs ⋆ F) m) :
    loadVal m i8 (base + BitVec.ofNat 64 off) = some (bs.getD off 0).toBitVec := by
  have hsp : bs = bs.take off ++ [bs[off]'hoff] ++ bs.drop (off + 1) := by
    have h0 := List.drop_eq_getElem_cons (l := bs) (i := off) hoff
    rw [List.append_assoc]
    conv => lhs; rw [← List.take_append_drop off bs]
    rw [h0]; rfl
  have hg : bs.getD off 0 = bs[off]'hoff := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hoff]; rfl
  have hlt : (bs.take off).length = off := List.length_take_of_le (Nat.le_of_lt hoff)
  have h1 := Mem.At_append_sep (bs.take off) ([bs[off]'hoff] ++ bs.drop (off + 1)) base
    (by simp [hlt, List.length_drop]; omega)
  have h2 := Mem.At_append_sep [bs[off]'hoff] (bs.drop (off + 1)) (base + BitVec.ofNat 64 off)
    (by simp [List.length_drop]; omega)
  rw [hlt] at h1
  simp only [List.length_singleton] at h2
  have hcell : Eq ([bs[off]'hoff].At (base + BitVec.ofNat 64 off)) =
      cell (t := i8) (base + BitVec.ofNat 64 off) (bs.getD off 0).toBitVec := by
    rw [hg]
    change bytes (base + BitVec.ofNat 64 off) [bs[off]'hoff] =
      cell (t := i8) (base + BitVec.ofNat 64 off) (bs[off]'hoff).toBitVec
    rw [LeanQbe.T.FC.cell_i8_eq_bytes]
    congr 1; dsimp only [Int.toBytes]
    have hu : ((bs[off]'hoff).toBitVec.toInt.take 8).toNat.toUInt8 = bs[off]'hoff := by
      generalize bs[off]'hoff = u
      cases u with
      | ofBitVec bv =>
        show UInt8.ofNat (bv.toInt.take 8).toNat = UInt8.ofBitVec bv
        rw [UInt8.ofNat]; congr 1; apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_ofNat]; unfold Int.take; rw [BitVec.toInt_eq_toNat_cond]
        have := bv.isLt; split <;> omega
    rw [hu]
  have hcomb : bytes base bs =
      (bytes base (bs.take off) ⋆
       cell (t := i8) (base + BitVec.ofNat 64 off) (bs.getD off 0).toBitVec ⋆
       bytes (base + BitVec.ofNat 64 off + BitVec.ofNat 64 1) (bs.drop (off + 1))) := by
    have hsp' : bs = bs.take off ++ ([bs[off]'hoff] ++ bs.drop (off + 1)) := by
      rw [← List.append_assoc]; exact hsp
    change Eq (bs.At base) = _
    conv => lhs; rw [hsp']
    rw [h1, h2, hcell]
    dsimp only [bytes]; simp only [sep_assoc]
  rw [hcomb] at hm
  have hc : (cell (t := i8) (base + BitVec.ofNat 64 off) (bs.getD off 0).toBitVec ⋆
      (bytes base (bs.take off) ⋆
       bytes (base + BitVec.ofNat 64 off + BitVec.ofNat 64 1) (bs.drop (off + 1)) ⋆ F)) m := by
    framecalc using hm
  exact loadVal_cell (by decide) hc

private theorem sf_loadVal_i8_bytes_off {bs : List UInt8} {base : BitVec 64} {off k : Nat}
    {F : Mem 64 → Prop} {m : Mem 64} (hoff : off + k < bs.length) (hfit : bs.length < 2 ^ 64)
    (hm : (bytes base bs ⋆ F) m) :
    loadVal m i8 (base + (BitVec.ofNat 64 off + BitVec.ofNat 64 k)) =
      some (bs.getD (off + k) 0).toBitVec := by
  rw [← BitVec.ofNat_add]
  exact sf_loadVal_i8_bytes_at hoff hfit hm

private theorem sf_le_8_64 : 8 ≤ 64 := by decide

private theorem head_wp_shl_imm_bind {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {n : Nat} {a b : Arg Val (.bits n)} {va : BitVec n} {c : Nat} {k : FC.Head.K1 rs (.bits n)}
    (ha : a.val = va) (hc : b.val.toNat % n = c)
    (h : ∀ r : BitVec n, r = va <<< c → wp Γ Q X (k (r, ())) m) :
    wp Γ Q X (.let_ (Op.mk (.shl (.bits n)) (a, b, ())) k) m :=
  FC.Head.head_wp_shl_imm ha hc (h (va <<< c) rfl)

private theorem head_wp_load_bind {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {t : Ty} {a : Arg Val i64} {addr : BitVec 64} {k : Val t → Expr Val Cont rs} {v : Val t}
    (ha : a.val = addr) (hl : loadVal m t addr = some v)
    (h : ∀ r : Val t, r = v → wp Γ Q X (k r) m) :
    wp Γ Q X (.load t a k) m :=
  FC.Head.head_wp_load ha hl (h v rfl)

private theorem head_wp_zext_bind {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {n w : Nat} {a : Arg Val (.bits n)} {va : BitVec n} {k : FC.Head.K1 rs (.bits w)}
    (ha : a.val = va) (hle : n ≤ w)
    (h : ∀ r : BitVec w, r = va.setWidth w → wp Γ Q X (k (r, ())) m) :
    wp Γ Q X (.let_ (Op.mk (.zext n w) (a, ())) k) m :=
  FC.Head.head_wp_zext ha hle (h (va.setWidth w) rfl)

private theorem head_wp_or_bind {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {n : Nat} {a b : Arg Val (.bits n)} {va vb : BitVec n} {k : FC.Head.K1 rs (.bits n)}
    (ha : a.val = va) (hb : b.val = vb)
    (h : ∀ r : BitVec n, r = (va ||| vb) → wp Γ Q X (k (r, ())) m) :
    wp Γ Q X (.let_ (Op.mk (.or (.bits n)) (a, b, ())) k) m :=
  FC.Head.head_wp_or ha hb (h (va ||| vb) rfl)

private theorem head_wp_mul_bind {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {n : Nat} {a b : Arg Val (.bits n)} {va vb : BitVec n} {k : FC.Head.K1 rs (.bits n)}
    (ha : a.val = va) (hb : b.val = vb)
    (h : ∀ r : BitVec n, r = va * vb → wp Γ Q X (k (r, ())) m) :
    wp Γ Q X (.let_ (Op.mk (.mul (.bits n)) (a, b, ())) k) m :=
  FC.Head.head_wp_mul ha hb (h (va * vb) rfl)

private theorem head_wp_xor_bind {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {n : Nat} {a b : Arg Val (.bits n)} {va vb : BitVec n} {k : FC.Head.K1 rs (.bits n)}
    (ha : a.val = va) (hb : b.val = vb)
    (h : ∀ r : BitVec n, r = (va ^^^ vb) → wp Γ Q X (k (r, ())) m) :
    wp Γ Q X (.let_ (Op.mk (.xor (.bits n)) (a, b, ())) k) m :=
  FC.Head.head_wp_xor ha hb (h (va ^^^ vb) rfl)

private theorem head_wp_sub_bind {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {n : Nat} {a b : Arg Val (.bits n)} {va vb : BitVec n} {k : FC.Head.K1 rs (.bits n)}
    (ha : a.val = va) (hb : b.val = vb)
    (h : ∀ r : BitVec n, r = va - vb → wp Γ Q X (k (r, ())) m) :
    wp Γ Q X (.let_ (Op.mk (.sub (.bits n)) (a, b, ())) k) m :=
  FC.Head.head_wp_sub ha hb (h (va - vb) rfl)

theorem sf_hash_str_bytes_wp (Γ : Env) :
    ∀ xs m Q X, sfHashStrBytesSpec xs m Q X → Func.wp Γ lk_hash_str_bytes.body xs m Q X := by
  dsimp [lk_hash_str_bytes]; rintro ⟨data, len, seed, ⟨⟩⟩ m Q X ⟨bs, F, hlenLt, rfl, hm, hQ⟩
  unfold Func.wp lk_hash_str_bytes_body
  let mC : BitVec 64 := 0xc6a4a7935bd1e995#64
  let lenBv : BitVec 64 := BitVec.ofNat 64 bs.length
  let h0 : BitVec 64 := seed ^^^ (lenBv * mC)
  let nbBv : BitVec 64 := lenBv >>> (3 : Nat)
  let tailOffBv : BitVec 64 := nbBv <<< (3 : Nat)
  let remBv : BitVec 64 := lenBv &&& 7#64
  have hlen_tn : lenBv.toNat = bs.length := by
    dsimp only [lenBv]; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlenLt]
  have hnb_tn : nbBv.toNat = bs.length / 8 := by
    dsimp only [nbBv]; rw [sf_bv64_shr3_toNat, hlen_tn]
  have hrem_tn : remBv.toNat = bs.length % 8 := by
    dsimp only [remBv]; rw [sf_bv64_and7_toNat, hlen_tn]
  have htail_eq : tailOffBv = BitVec.ofNat 64 ((bs.length / 8) * 8) := by
    dsimp only [tailOffBv]; rw [sf_bv64_shl3_eq_mul8 nbBv, hnb_tn]
  let h1 : BitVec 64 := sfHashStrBlocks bs (bs.length / 8) 0 h0
  let h2 : BitVec 64 :=
    if bs.length % 8 = 0 then h1
    else (sfHashStrTail bs ((bs.length / 8) * 8) (bs.length % 8) h1) * mC
  have hfinal_eq :
      (((h2 ^^^ (h2 >>> 47)) * mC) ^^^ (((h2 ^^^ (h2 >>> 47)) * mC) >>> 47)) =
      sfHashStrBytes bs seed := by
    dsimp only [h2, h1, h0, lenBv, mC]; unfold sfHashStrBytes; rfl
  apply FC.Head.head_wp_mul rfl rfl
  apply FC.Head.head_wp_xor rfl rfl
  apply FC.Head.head_wp_lshr_imm (c := 3) rfl rfl
  dsimp only [Arg.val, Prod.fst, Prod.snd]
  refine wp_while_record (ts := [i64, i64]) (α := BitVec 64 × BitVec 64)
    (fun s => (s.1, s.2, ())) (fun s => bs.length / 8 - s.2.toNat)
    (fun s => s.2.toNat ≤ bs.length / 8 ∧
      sfHashStrBlocks bs (bs.length / 8 - s.2.toNat) s.2.toNat s.1 = h1)
    (fun _ => Eq m) emp
    (fun _L hL => hL (h0, 0#64) m ⟨Nat.zero_le _, by simp [h1]⟩ (by rw [sep_emp]))
    fun _L ⟨hCur, i⟩ m1 ⟨hi_le, hblk⟩ hm1 ih => ?_
  rw [sep_emp] at hm1; subst hm1
  dsimp only at hi_le hblk
  by_cases hilt : i.toNat < bs.length / 8
  · have hult : i.ult nbBv = true := by
      unfold BitVec.ult; rw [hnb_tn]; change decide (i.toNat < bs.length / 8) = true
      exact decide_eq_true hilt
    have hoff : i <<< (3 : Nat) = BitVec.ofNat 64 (i.toNat * 8) := sf_bv64_shl3_eq_mul8 i
    have hl0 := sf_loadVal_i8_bytes_at (bs := bs) (off := i.toNat * 8) (by omega) hlenLt hm
    have hl1 := sf_loadVal_i8_bytes_off (bs := bs) (off := i.toNat * 8) (k :=
      1) (by omega) hlenLt hm
    have hl2 := sf_loadVal_i8_bytes_off (bs := bs) (off := i.toNat * 8) (k :=
      2) (by omega) hlenLt hm
    have hl3 := sf_loadVal_i8_bytes_off (bs := bs) (off := i.toNat * 8) (k :=
      3) (by omega) hlenLt hm
    have hl4 := sf_loadVal_i8_bytes_off (bs := bs) (off := i.toNat * 8) (k :=
      4) (by omega) hlenLt hm
    have hl5 := sf_loadVal_i8_bytes_off (bs := bs) (off := i.toNat * 8) (k :=
      5) (by omega) hlenLt hm
    have hl6 := sf_loadVal_i8_bytes_off (bs := bs) (off := i.toNat * 8) (k :=
      6) (by omega) hlenLt hm
    have hl7 := sf_loadVal_i8_bytes_off (bs := bs) (off := i.toNat * 8) (k :=
      7) (by omega) hlenLt hm
    rw [← hoff] at hl0 hl1 hl2 hl3 hl4 hl5 hl6 hl7
    let k0 : BitVec 64 := sfHashStrBlock bs (i.toNat * 8)
    let k1 : BitVec 64 := k0 * mC
    let k2 : BitVec 64 := k1 ^^^ (k1 >>> 47)
    let k3 : BitVec 64 := k2 * mC
    let hNext : BitVec 64 := (hCur ^^^ k3) * mC
    have hi1 : (i + 1#64).toNat = i.toNat + 1 := by
      rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
        Nat.mod_eq_of_lt (by omega)]
    have hblk' : sfHashStrBlocks bs (bs.length / 8 - (i + 1#64).toNat)
        (i + 1#64).toNat hNext = h1 := by
      rw [hi1]
      have hsub : bs.length / 8 - i.toNat = (bs.length / 8 - (i.toNat + 1)) + 1 := by omega
      rw [hsub, sfHashStrBlocks_succ] at hblk
      exact hblk
    have hih : _L (hNext, i + 1#64, ()) m :=
      ih (hNext, i + 1#64) m (by dsimp only; rw [hi1]; omega)
        ⟨by dsimp only; rw [hi1]; omega, hblk'⟩ (by rw [sep_emp])
    clear ih
    dsimp only [Blocks.get]
    apply FC.Head.head_wp_cmp_ult rfl rfl
    refine ⟨fun _ => ?_, fun hf => absurd (hult.symm.trans hf) (by decide)⟩
    apply head_wp_shl_imm_bind (c := 3) rfl rfl; intro offV hoffV
    dsimp only [Arg.val, Prod.fst, Prod.snd] at hoffV
    rw [← hoffV] at hl0 hl1 hl2 hl3 hl4 hl5 hl6 hl7
    apply FC.Head.head_wp_add rfl rfl
    apply head_wp_load_bind rfl hl0; intro b0 hb0
    apply head_wp_zext_bind rfl sf_le_8_64; intro a0 ha0
    apply FC.Head.head_wp_add rfl rfl; apply FC.Head.head_wp_add rfl rfl
    apply head_wp_load_bind rfl hl1; intro b1 hb1
    apply FC.Head.head_wp_zext rfl sf_le_8_64; apply FC.Head.head_wp_shl_imm (c := 8) rfl rfl
    apply head_wp_or_bind rfl rfl; intro a1 ha1
    apply FC.Head.head_wp_add rfl rfl; apply FC.Head.head_wp_add rfl rfl
    apply head_wp_load_bind rfl hl2; intro b2 hb2
    apply FC.Head.head_wp_zext rfl sf_le_8_64; apply FC.Head.head_wp_shl_imm (c := 16) rfl rfl
    apply head_wp_or_bind rfl rfl; intro a2 ha2
    apply FC.Head.head_wp_add rfl rfl; apply FC.Head.head_wp_add rfl rfl
    apply head_wp_load_bind rfl hl3; intro b3 hb3
    apply FC.Head.head_wp_zext rfl sf_le_8_64; apply FC.Head.head_wp_shl_imm (c := 24) rfl rfl
    apply head_wp_or_bind rfl rfl; intro a3 ha3
    apply FC.Head.head_wp_add rfl rfl; apply FC.Head.head_wp_add rfl rfl
    apply head_wp_load_bind rfl hl4; intro b4 hb4
    apply FC.Head.head_wp_zext rfl sf_le_8_64; apply FC.Head.head_wp_shl_imm (c := 32) rfl rfl
    apply head_wp_or_bind rfl rfl; intro a4 ha4
    apply FC.Head.head_wp_add rfl rfl; apply FC.Head.head_wp_add rfl rfl
    apply head_wp_load_bind rfl hl5; intro b5 hb5
    apply FC.Head.head_wp_zext rfl sf_le_8_64; apply FC.Head.head_wp_shl_imm (c := 40) rfl rfl
    apply head_wp_or_bind rfl rfl; intro a5 ha5
    apply FC.Head.head_wp_add rfl rfl; apply FC.Head.head_wp_add rfl rfl
    apply head_wp_load_bind rfl hl6; intro b6 hb6
    apply FC.Head.head_wp_zext rfl sf_le_8_64; apply FC.Head.head_wp_shl_imm (c := 48) rfl rfl
    apply head_wp_or_bind rfl rfl; intro a6 ha6
    apply FC.Head.head_wp_add rfl rfl; apply FC.Head.head_wp_add rfl rfl
    apply head_wp_load_bind rfl hl7; intro b7 hb7
    apply FC.Head.head_wp_zext rfl sf_le_8_64; apply FC.Head.head_wp_shl_imm (c := 56) rfl rfl
    apply head_wp_or_bind rfl rfl; intro a7 ha7
    apply head_wp_mul_bind rfl rfl; intro k1v hk1v
    apply FC.Head.head_wp_lshr_imm (c := 47) rfl rfl
    apply head_wp_xor_bind rfl rfl; intro k2v hk2v
    apply head_wp_mul_bind rfl rfl; intro k3v hk3v
    apply head_wp_xor_bind rfl rfl; intro hxv hhxv
    apply head_wp_mul_bind rfl rfl; intro hnv hhnv
    apply FC.Head.head_wp_add rfl rfl
    apply FC.Head.head_wp_jump rfl rfl
    dsimp only [Arg.val, Prod.fst, Prod.snd] at ha0 ha1 ha2 ha3 ha4 ha5 ha6 ha7
    dsimp only [Arg.val, Prod.fst, Prod.snd] at hk1v hk2v hk3v hhxv hhnv ⊢
    have ha7_eq : a7 = k0 := by
      rw [ha7, ha6, ha5, ha4, ha3, ha2, ha1, ha0, hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7]; rfl
    have hnv_eq : hnv = hNext := by rw [hhnv, hhxv, hk3v, hk2v, hk1v, ha7_eq]; rfl
    rw [hnv_eq]; exact hih
  · have hult : i.ult nbBv = false := by
      unfold BitVec.ult; rw [hnb_tn]; change decide (i.toNat < bs.length / 8) = false
      exact decide_eq_false hilt
    have hsub0 : bs.length / 8 - i.toNat = 0 := by omega
    rw [hsub0, sfHashStrBlocks_zero] at hblk
    clear ih
    dsimp only [Blocks.get]
    apply FC.Head.head_wp_cmp_ult rfl rfl
    refine ⟨fun ht => absurd (ht.symm.trans hult) (by decide), fun _ => ?_⟩
    apply FC.Head.head_wp_shl_imm (c := 3) rfl rfl; dsimp only [Arg.val, Prod.fst, Prod.snd]
    apply FC.Head.head_wp_and rfl rfl; dsimp only [Arg.val, Prod.fst, Prod.snd]
    refine wp_join_state1 (α := BitVec 64) (t := i64) (fun v => v)
      (fun v m2 => v = h2 ∧ m = m2) ?_ ?_
    · rintro _J1 vh2 _ ⟨hvh2, rfl⟩
      apply FC.Head.head_wp_lshr_imm (c := 47) rfl rfl
      apply head_wp_xor_bind rfl rfl; intro x1 hx1
      apply head_wp_mul_bind rfl rfl; intro x2 hx2
      apply FC.Head.head_wp_lshr_imm (c := 47) rfl rfl
      apply FC.Head.head_wp_xor rfl rfl
      apply FC.Head.head_wp_ret rfl
      dsimp only [Arg.val, Prod.fst, Prod.snd] at hx1 hx2 ⊢
      rw [hx2, hx1, hvh2]
      change Q (((h2 ^^^ (h2 >>> 47)) * mC) ^^^ (((h2 ^^^ (h2 >>> 47)) * mC) >>> 47), ()) m
      rw [hfinal_eq]; exact hQ
    · intro J1 hJ1
      apply FC.Head.head_wp_cmp_ne rfl rfl
      by_cases hrem0 : bs.length % 8 = 0
      · have hremZ : remBv = 0#64 := BitVec.eq_of_toNat_eq (by rw [hrem_tn, hrem0]; rfl)
        have hne : (remBv != 0#64) = false := by rw [hremZ]; rfl
        have hvh : hCur = h2 := by dsimp only [h2]; rw [ite_eq_left hrem0, hblk]
        refine ⟨fun ht => absurd (ht.symm.trans hne) (by decide), fun _ => hJ1 _ m ⟨hvh, rfl⟩⟩
      · have hremNe : remBv ≠ 0#64 := fun hz => hrem0 (by rw [← hrem_tn, hz]; rfl)
        have hne : (remBv != 0#64) = true := bne_iff_ne.mpr hremNe
        refine ⟨fun _ => ?_, fun hf => absurd (hne.symm.trans hf) (by decide)⟩
        refine wp_while_record (ts := [i64, i64]) (α := BitVec 64 × BitVec 64)
          (fun s => (s.1, s.2, ())) (fun s => s.2.toNat)
          (fun s => s.2.toNat ≤ bs.length % 8 ∧
            sfHashStrTail bs ((bs.length / 8) * 8) s.2.toNat s.1 =
              sfHashStrTail bs ((bs.length / 8) * 8) (bs.length % 8) h1)
          (fun _ => Eq m) emp
          (fun _L2 hL2 => hL2 (hCur, remBv) m
            ⟨by dsimp only; rw [hrem_tn]; exact Nat.le_refl _, by dsimp only; rw [hrem_tn, hblk]⟩
            (by rw [sep_emp]))
          fun _L2 ⟨htCur, j⟩ m2 ⟨hj_le, htail⟩ hm2 ih2 => ?_
        rw [sep_emp] at hm2; subst hm2
        dsimp only at hj_le htail
        by_cases hjpos : 0 < j.toNat
        · have hultJ : (0#64 : BitVec 64).ult j = true := by
            unfold BitVec.ult; change decide (0 < j.toNat) = true; exact decide_eq_true hjpos
          have hj1_tn : (j - 1#64).toNat = j.toNat - 1 := by
            rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; change 1 ≤ j.toNat; omega)]; rfl
          have hj1_bv : BitVec.ofNat 64 (j.toNat - 1) = j - 1#64 :=
            BitVec.eq_of_toNat_eq (by
              rw [BitVec.toNat_ofNat, hj1_tn, Nat.mod_eq_of_lt (by omega)])
          have hlj := sf_loadVal_i8_bytes_off (bs := bs)
            (off := (bs.length / 8) * 8) (k := j.toNat - 1) (by omega) hlenLt hm
          rw [← htail_eq, hj1_bv] at hlj
          have hsh : ((j - 1#64) <<< (3 : Nat)).toNat % 64 = (j.toNat - 1) * 8 := by
            have h1 := sf_bv64_shl3_eq_mul8 (j - 1#64)
            rw [hj1_tn] at h1
            rw [h1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
          let b64 : BitVec 64 :=
            (bs.getD ((bs.length / 8) * 8 + (j.toNat - 1)) 0).toBitVec.setWidth 64
          let htNext : BitVec 64 := htCur ^^^ (b64 <<< (((j - 1#64) <<< (3 : Nat)).toNat % 64))
          have htail' : sfHashStrTail bs ((bs.length / 8) * 8) (j - 1#64).toNat htNext =
              sfHashStrTail bs ((bs.length / 8) * 8) (bs.length % 8) h1 := by
            rw [hj1_tn]
            have hjs : j.toNat = (j.toNat - 1) + 1 := by omega
            rw [hjs, sfHashStrTail_succ] at htail
            dsimp only [htNext]; rw [hsh]; exact htail
          have hih2 : _L2 (htNext, j - 1#64, ()) m :=
            ih2 (htNext, j - 1#64) m (by dsimp only; rw [hj1_tn]; omega)
              ⟨by dsimp only; rw [hj1_tn]; omega, htail'⟩ (by rw [sep_emp])
          clear ih2
          dsimp only [Blocks.get]
          apply FC.Head.head_wp_cmp_ugt rfl rfl
          refine ⟨fun _ => ?_, fun hf => absurd (hultJ.symm.trans hf) (by decide)⟩
          apply head_wp_sub_bind rfl rfl; intro jm1 hjm1
          dsimp only [Arg.val, Prod.fst, Prod.snd] at hjm1
          change jm1 = j - 1#64 at hjm1
          rw [← hjm1] at hlj
          apply FC.Head.head_wp_add rfl rfl
          apply FC.Head.head_wp_add rfl rfl
          apply FC.Head.head_wp_load rfl hlj
          apply FC.Head.head_wp_zext rfl sf_le_8_64
          apply FC.Head.head_wp_shl_imm (c := 3) rfl rfl
          apply FC.Head.head_wp_shl rfl rfl
          apply FC.Head.head_wp_xor rfl rfl
          apply FC.Head.head_wp_jump rfl rfl
          dsimp only [Arg.val, Prod.fst, Prod.snd]
          rw [hjm1]; exact hih2
        · have hultJ : (0#64 : BitVec 64).ult j = false := by
            unfold BitVec.ult; change decide (0 < j.toNat) = false; exact decide_eq_false hjpos
          have hj0 : j.toNat = 0 := by omega
          rw [hj0, sfHashStrTail_zero] at htail
          have hvh : htCur * mC = h2 := by dsimp only [h2]; rw [ite_eq_right hrem0, htail]
          clear ih2
          dsimp only [Blocks.get]
          apply FC.Head.head_wp_cmp_ugt rfl rfl
          refine ⟨fun ht => absurd (ht.symm.trans hultJ) (by decide), fun _ => ?_⟩
          apply FC.Head.head_wp_mul rfl rfl
          apply FC.Head.head_wp_jump rfl rfl
          exact hJ1 _ m ⟨hvh, rfl⟩

/-- Specification for `lk_string_hash` using structurally-recursive `sfHashStrBytes`. -/
@[expose] def sfStringHashSpec : Spec [i64] [i64] :=
  fun (s, ()) m Q _ =>
    ∃ (bs : List UInt8) (F : Mem 64 → Prop),
      bs.length + 1 < 2 ^ 64 ∧
      (cell64 (s + 8#64) (BitVec.ofNat 64 (bs.length + 1)) ⋆ bytes (s + 32#64) bs ⋆ F) m ∧
      Q (sfHashStrBytes bs 11#64, ()) m

theorem sf_string_hash_wp (Γ : Env)
    (hSz : Γ.Has "lk_string_size" lkStringSizeSpec)
    (hHsb : Γ.Has "lk_hash_str_bytes" sfHashStrBytesSpec) :
    ∀ xs m Q X, sfStringHashSpec xs m Q X → Func.wp Γ lk_string_hash.body xs m Q X := by
  dsimp [lk_string_hash]; rintro ⟨s, ⟨⟩⟩ m Q X ⟨bs, F, hl, hm, hQ⟩
  unfold Func.wp lk_string_hash_body
  have htn1 : (BitVec.ofNat 64 (bs.length + 1)).toNat = bs.length + 1 := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hl]
  have hsub1 : BitVec.ofNat 64 (bs.length + 1) - 1#64 = BitVec.ofNat 64 bs.length := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, htn1]; change 1 ≤ bs.length + 1; omega),
      htn1, show (1#64 : BitVec 64).toNat = 1 from rfl, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega)]; omega
  apply wp_call_of_spec; apply hSz; dsimp only [vals, Arg.val, lkStringSizeSpec]
  refine ⟨BitVec.ofNat 64 (bs.length + 1), bytes (s + 32#64) bs ⋆ F, by framecalc using hm, ?_⟩
  refine wp_join_state1 (α := BitVec 64) (t := i64) (fun v => v)
    (fun v m1 => v = BitVec.ofNat 64 bs.length ∧ m = m1) ?_ ?_
  · rintro _J v _ ⟨hv, rfl⟩; subst hv
    sym =>
      fsteps_nogrp
      ftactic =>
        apply wp_call_of_spec; apply hHsb; dsimp only [vals, Arg.val, sfHashStrBytesSpec]
        exact ⟨bs, cell64 (s + 8#64) (BitVec.ofNat 64 (bs.length + 1)) ⋆ F,
          by omega, rfl, by framecalc using hm, hQ⟩
  · intro J hJ
    apply FC.Head.head_wp_cmp_ugt rfl rfl
    have hgt : (0#64 : BitVec 64).ult (BitVec.ofNat 64 (bs.length + 1)) = true := by
      unfold BitVec.ult; rw [htn1]; change decide (0 < bs.length + 1) = true
      exact decide_eq_true (Nat.succ_pos _)
    refine ⟨fun _ => ?_, fun hf => absurd (hgt.symm.trans hf) (by decide)⟩
    apply FC.Head.head_wp_sub rfl rfl
    apply FC.Head.head_wp_jump rfl rfl
    exact hJ _ m ⟨hsub1, rfl⟩

private theorem lkAllocCtorRegionSpec_mono : SfSpecMono lkAllocCtorRegionSpec := by
  rintro ⟨rt0, tag0, no0, ss0, ⟨⟩⟩ m0 P1 P2 _ _ h0 imp0
  dsimp only [lkAllocCtorRegionSpec] at h0 ⊢
  by_cases hbad : lkMaxCtorTag < tag0.toNat ∨ lkMaxCtorNumObjs < no0.toNat ∨
      lkMaxCtorScalarsSize < ss0.toNat
  · rw [ite_eq_left hbad] at h0 ⊢; exact imp0 _ _ h0
  · rw [ite_eq_right hbad] at h0 ⊢
    rcases h0 with ⟨regs, live, rm, Rm, hm0, hk0⟩
    refine ⟨regs, live, rm, Rm, hm0, fun o m' ho => ?_⟩
    rcases ho with ⟨rfl, hoom, hmo⟩ | ⟨r1, cap, hg, hne, h1, h2, h3, h4, h5, h6, h7, h8, hmo⟩
    · exact imp0 _ _ (hk0 0#64 m' (Or.inl ⟨rfl, hoom, hmo⟩))
    · exact imp0 _ _ (hk0 o m' (Or.inr ⟨r1, cap, hg, hne, h1, h2, h3, h4, h5, h6, h7, h8, hmo⟩))

private theorem sf_lkDecCoreSpec_mono : SfSpecMono lkDecCoreSpec :=
  fun _ _ _ _ _ _ h imp =>
    LeanQbe.T.Examples.LeanKernel.Core.ProofsNameLevel.lkDecCoreSpec_mono h imp

private theorem sf_lkIncSpec_mono : SfSpecMono lkIncSpec :=
  fun _ _ _ _ _ _ h imp =>
    LeanQbe.T.Examples.LeanKernel.Core.ProofsNameLevelCtors.lkIncSpec_mono h imp

private theorem sf_lkDecChainSpec_mono {rt : BitVec 64} {xs : List (BitVec 64)} {m : Mem 64}
    {P1 P2 : Mem 64 → Prop} (h : lkDecChainSpec rt xs m P1) (imp : ∀ m', P1 m' → P2 m') :
    lkDecChainSpec rt xs m P2 := by
  induction xs generalizing m with
  | nil => exact imp m h
  | cons x rest ih =>
    exact LeanQbe.T.Examples.LeanKernel.Core.ProofsNameLevel.lkDecCoreSpec_mono h
      fun _ m1 h1 => ih h1

private theorem sf_lkMkCtorSpecCore_mono {rt : BitVec 64} {tag : Nat}
    {objs : List (BitVec 64)} {scBytes : List (BitVec 8)} {oomDrops : List (BitVec 64)}
    {m : Mem 64} {Q1 Q2 : Post [i64]}
    (h : lkMkCtorSpecCore rt tag objs scBytes oomDrops m Q1)
    (imp : ∀ r m', Q1 r m' → Q2 r m') :
    lkMkCtorSpecCore rt tag objs scBytes oomDrops m Q2 := by
  rcases h with ⟨regs, live, rm, R, hm, hOom, hOk⟩
  exact ⟨regs, live, rm, R, hm,
    fun m1 ho hm1 => sf_lkDecChainSpec_mono (hOom m1 ho hm1) (fun m2 hq => imp _ m2 hq),
    fun p m' hp => imp _ m' (hOk p m' hp)⟩

private theorem sf_lkAllocStringRegionSpec_mono : SfSpecMono lkAllocStringRegionSpec := by
  rintro ⟨rt0, sz0, cap0, len0, ⟨⟩⟩ m0 P1 P2 _ _ h0 imp0
  dsimp only [lkAllocStringRegionSpec] at h0 ⊢
  by_cases hbad : sz0 = 0#64 ∨ cap0.toNat < sz0.toNat ∨ 268435456 < cap0.toNat
  · rw [ite_eq_left hbad] at h0 ⊢; exact imp0 _ _ h0
  · rw [ite_eq_right hbad] at h0 ⊢
    rcases h0 with ⟨regs, live, rm, R, hm0, hk0⟩
    exact ⟨regs, live, rm, R, hm0, fun p m' hp => imp0 _ _ (hk0 p m' hp)⟩

private theorem sf_lkExprMkSortSpec_mono : SfSpecMono lkExprMkSortSpec := by
  rintro ⟨rt0, u0, ⟨⟩⟩ m0 P1 P2 _ _ ⟨ud, regs, live, rm, R, hAt, hm0, hOom, hOk⟩ imp0
  exact ⟨ud, regs, live, rm, R, hAt, hm0,
    fun m1 ho hm1 =>
      LeanQbe.T.Examples.LeanKernel.Core.ProofsNameLevel.lkDecCoreSpec_mono (hOom m1 ho hm1)
        fun _ m2 hq => imp0 _ m2 hq,
    fun p m' hp => imp0 _ m' (hOk p m' hp)⟩

/-- Specification for `lk_name_mk_str` using structurally-recursive `sfHashStrBytes`
(`0` `lkHashStrBlocks`!). -/
@[expose] def sfNameMkStrSpec : Spec [i64, i64, i64] [i64] :=
  fun (rt, pre, s, ()) m Q _ =>
    ∃ (preH : BitVec 64) (bs : List UInt8) (F1 F2 : Mem 64 → Prop),
      (if isTaggedScalar pre = true then preH = 1723#64
       else (cell64 (pre + 24#64) preH ⋆ F1) m) ∧
      bs.length + 1 < 2 ^ 64 ∧
      (cell64 (s + 8#64) (BitVec.ofNat 64 (bs.length + 1)) ⋆ bytes (s + 32#64) bs ⋆ F2) m ∧
      let hVal := lkMixHash preH (sfHashStrBytes bs 11#64)
      sfCps lkAllocCtorRegionSpec (rt, 1#32, 2#32, 8#32, ()) (fun (o, ()) m1 =>
        if o = 0#64 then
          sfCps lkDecCoreSpec (rt, pre, ()) (fun _ m2 =>
            sfCps lkDecCoreSpec (rt, s, ()) (fun _ m3 => Q (0#64, ()) m3) m2) m1
        else
          ∃ (f0 f1 f2 : BitVec 64) (Ro : Mem 64 → Prop),
            (cell64 (o + 8#64) f0 ⋆ cell64 (o + 16#64) f1 ⋆ cell64 (o + 24#64) f2 ⋆ Ro) m1 ∧
            ∀ m2,
              (cell64 (o + 8#64) pre ⋆ cell64 (o + 16#64) s ⋆ cell64 (o + 24#64) hVal ⋆ Ro) m2 →
              Q (o, ()) m2) m

theorem sfNameMkStrSpec_mono : SfSpecMono sfNameMkStrSpec := by
  rintro ⟨rt, pre, s, ⟨⟩⟩ m Q1 Q2 _ _ ⟨preH, bs, F1, F2, hpre, hl, hstr, hmal⟩ himp
  refine ⟨preH, bs, F1, F2, hpre, hl, hstr, ?_⟩
  refine sfCps_mono lkAllocCtorRegionSpec_mono hmal fun ⟨o, ⟨⟩⟩ m1 h1 => ?_
  dsimp only at h1 ⊢
  by_cases ho : o = 0#64
  · rw [ite_eq_left ho] at h1 ⊢
    exact sfCps_mono sf_lkDecCoreSpec_mono h1 fun _ m2 h2 =>
      sfCps_mono sf_lkDecCoreSpec_mono h2 fun _ m3 hq => himp _ _ hq
  · rw [ite_eq_right ho] at h1 ⊢
    rcases h1 with ⟨f0, f1, f2, Ro, hm1, hk2⟩
    exact ⟨f0, f1, f2, Ro, hm1, fun m2 hm2 => himp _ _ (hk2 m2 hm2)⟩

theorem sf_name_mk_str_wp (Γ : Env)
    (hDec : Γ.Has "lk_dec" lkDecCoreSpec)
    (hAlloc : Γ.Has "lk_alloc_ctor" lkAllocCtorRegionSpec)
    (hSet : Γ.Has "lk_ctor_set" lkCtorSetSpec)
    (hSetU64 : Γ.Has "lk_ctor_set_uint64" lkCtorSetU64Spec)
    (hMix : Γ.Has "lk_mix_hash" lkMixHashSpec)
    (hNH : Γ.Has "lk_name_hash" lkNameHashSpec)
    (hStrH : Γ.Has "lk_string_hash" sfStringHashSpec) :
    ∀ xs m Q X, sfNameMkStrSpec xs m Q X → Func.wp Γ lk_name_mk_str.body xs m Q X := by
  dsimp [lk_name_mk_str]
  rintro ⟨rt, pre, s, ⟨⟩⟩ m Q X ⟨preH, bs, F1, F2, hpre, hl, hstr, hmal⟩
  unfold Func.wp lk_name_mk_str_body
  apply wp_call_of_spec; apply hNH; dsimp only [vals, Arg.val]
  refine LeanQbe.T.Examples.LeanKernel.Core.ProofsNameLevelCtors.lkNameHashSpec_of_at (h :=
    preH) ?_ ?_
  · dsimp only [lkNameHashAt]
    by_cases hp : isTaggedScalar pre = true
    · rw [ite_eq_left hp] at hpre ⊢; exact hpre
    · rw [ite_eq_right hp] at hpre ⊢; exact ⟨F1, hpre⟩
  · apply wp_call_of_spec; apply hStrH; dsimp only [vals, Arg.val, sfStringHashSpec]
    refine ⟨bs, F2, hl, hstr, ?_⟩
    apply wp_call_of_spec; apply hMix; dsimp only [vals, Arg.val, lkMixHashSpec]
    apply wp_call_of_spec; apply hAlloc; dsimp only [vals, Arg.val]
    refine lkAllocCtorRegionSpec_mono _ m _ _ _ _ hmal fun ⟨o, ⟨⟩⟩ m1 h1 => ?_
    dsimp only at h1 ⊢
    by_cases ho : o = 0#64
    · rw [ite_eq_left ho] at h1; subst ho
      sym =>
        fsteps_nogrp
        ftactic =>
          apply wp_call_of_spec; apply hDec; dsimp only [vals, Arg.val]
          refine sf_lkDecCoreSpec_mono _ m1 _ _ _ _ h1 fun _ m2 h2 => ?_
          apply wp_call_of_spec; apply hDec; dsimp only [vals, Arg.val]
          refine sf_lkDecCoreSpec_mono _ m2 _ _ _ _ h2 fun _ m3 h3 => ?_
          sym => fsteps
    · rw [ite_eq_right ho] at h1
      rcases h1 with ⟨f0, f1, f2, Ro, hm1, hk2⟩
      sym =>
        fsteps_nogrp
        ftactic =>
          have ha0 : o + 8#64 + ((0 : BitVec 32).setWidth 64 <<< 3) = o + 8#64 := by
            rw [BitVec.add_assoc]; rfl
          have ha1 : o + 8#64 + ((1 : BitVec 32).setWidth 64 <<< 3) = o + 16#64 := by
            rw [BitVec.add_assoc]; rfl
          have ha2 : o + 8#64 + (16 : BitVec 32).setWidth 64 = o + 24#64 := by
            rw [BitVec.add_assoc]; rfl
          apply wp_call_of_spec; apply hSet; dsimp only [vals, Arg.val, lkCtorSetSpec]
          refine ⟨f0, cell64 (o + 16#64) f1 ⋆ cell64 (o + 24#64) f2 ⋆ Ro,
            by rw [ha0]; framecalc using hm1, fun m1a hm1a => ?_⟩
          rw [ha0] at hm1a
          apply wp_call_of_spec; apply hSet; dsimp only [vals, Arg.val, lkCtorSetSpec]
          refine ⟨f1, cell64 (o + 8#64) pre ⋆ cell64 (o + 24#64) f2 ⋆ Ro,
            by rw [ha1]; framecalc using hm1a, fun m1b hm1b => ?_⟩
          rw [ha1] at hm1b
          apply wp_call_of_spec; apply hSetU64; dsimp only [vals, Arg.val, lkCtorSetU64Spec]
          refine ⟨f2, cell64 (o + 8#64) pre ⋆ cell64 (o + 16#64) s ⋆ Ro,
            by rw [ha2]; framecalc using hm1b, fun m2 hm2 => ?_⟩
          rw [ha2] at hm2
          apply FC.Head.head_wp_ret rfl
          exact hk2 m2 (by framecalc using hm2)

/-! ## 2. Lifting Hash/Name & All SingleFile Decode Primitives into `sfCanonΓL1` -/

private theorem lkCorePrim_sublist_rtCoreEnv_l1d {fs : List Fn}
    (h : List.Sublist fs lkCoreFullMod.fns) : List.Sublist fs lkSfRtCoreEnv_fns := by
  dsimp only [lkSfRtCoreEnv_fns]
  exact h.trans (List.sublist_append_left _ _ |>.trans (List.sublist_append_left _ _) |>.trans
    (List.sublist_append_left _ _) |>.trans (List.sublist_append_left _ _) |>.trans
    (List.sublist_append_left _ _) |>.trans (List.sublist_append_left _ _) |>.trans
    (List.sublist_append_left _ _) |>.trans (List.sublist_append_left _ _) |>.trans
    (List.sublist_append_left _ _) |>.trans (List.sublist_append_left _ _) |>.trans
    (List.sublist_append_left _ _) |>.trans (List.sublist_append_left _ _) |>.trans
    (List.sublist_append_left _ _))

private theorem sfL1Core_has (ro : RoState) (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup)
    {callees : List Fn} {f : Fn} {S : Spec f.as f.rs}
    (hSub : List.Sublist (callees ++ [f]) lkCoreFullMod.fns)
    (hLive : ((callees ++ [f]).map Fn.name).all sfIsLiveName = true)
    (hwf : f.Wf)
    (hchk : Module.checkFnsCallsOk [] (callees.map Fn.sig) [] [f] = true)
    (hnoInd : fnNoCallInd f = true)
    (hxf : S.XFree)
    (hwp : ∀ xs m Q, S xs m Q (fun _ _ _ _ => False) →
      Func.wp (sfCanonΓL1 lkSfRtLiveMod ro) f.body xs m Q (fun _ _ _ _ => False)) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has f.name S := by
  have hSub0 := sublist_rtLive_filter_split (lkCorePrim_sublist_rtCoreEnv_l1d hSub)
  have hfLive : (callees ++ [f]).filter (fun g => sfIsLiveName g.name) = callees ++ [f] :=
    List.filter_eq_self.mpr fun g hg => List.all_eq_true.mp hLive g.name (List.mem_map_of_mem hg)
  rw [hfLive] at hSub0
  have hcalls : f.callsOk (callees.map Fn.sig ++ []) [] := by
    have hc := Module.checkFnsCallsOk_ok [] (callees.map Fn.sig) [] [f] [] f [] hchk rfl
    simpa using hc
  unfold sfCanonΓL1 at hwp ⊢
  generalize lkSfRtLiveMod.fns = fnsL at hnd hSub0 hwp ⊢
  exact foldFnEnv_has_of_sublist_prefix (Ψ := sfBotCodeSpec) (extSigs := [])
    (fun _ _ _ _ _ _ _ _ h => False.elim h) hnd hSub0 (fun _ h => nomatch h)
    hwf hcalls hnoInd hxf hwp

private theorem sfL1Dec_has (ro : RoState) (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup)
    {coreCallees declCallees decCallees : List Fn} {f : Fn} {S : Spec f.as f.rs}
    (hCore : List.Sublist coreCallees lkCoreFullMod.fns)
    (hDecl : List.Sublist declCallees lkDecl_fns)
    (hDec : List.Sublist (decCallees ++ [f]) lkSfDecodeLayer1_fns)
    (hLive : ((coreCallees ++ declCallees ++ decCallees ++ [f]).map Fn.name).all sfIsLiveName =
      true)
    (hwf : f.Wf)
    (hchk : Module.checkFnsCallsOk [] ((coreCallees ++ declCallees ++
      decCallees).map Fn.sig) [] [f] = true)
    (hnoInd : fnNoCallInd f = true)
    (hxf : S.XFree)
    (hwp : ∀ xs m Q, S xs m Q (fun _ _ _ _ => False) →
      Func.wp (sfCanonΓL1 lkSfRtLiveMod ro) f.body xs m Q (fun _ _ _ _ => False)) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has f.name S := by
  have hSubAll : List.Sublist ((coreCallees ++ declCallees ++ decCallees) ++ [f])
      lkSfRtCoreEnv_fns := by
    dsimp only [lkSfRtCoreEnv_fns]
    rw [List.append_assoc (coreCallees ++ declCallees) decCallees [f]]
    refine (?_ : List.Sublist (coreCallees ++ declCallees) _).append hDec
    exact (hCore.append hDecl).trans (List.sublist_append_left _ _ |>.trans
      (List.sublist_append_left _ _) |>.trans (List.sublist_append_left _ _) |>.trans
      (List.sublist_append_left _ _) |>.trans (List.sublist_append_left _ _) |>.trans
      (List.sublist_append_left _ _) |>.trans (List.sublist_append_left _ _) |>.trans
      (List.sublist_append_left _ _) |>.trans (List.sublist_append_left _ _) |>.trans
      (List.sublist_append_left _ _) |>.trans (List.sublist_append_left _ _))
  have hSub0 := sublist_rtLive_filter_split hSubAll
  have hfLive : ((coreCallees ++ declCallees ++ decCallees) ++ [f]).filter
      (fun g => sfIsLiveName g.name) = (coreCallees ++ declCallees ++ decCallees) ++ [f] :=
    List.filter_eq_self.mpr fun g hg => List.all_eq_true.mp hLive g.name (List.mem_map_of_mem hg)
  rw [hfLive] at hSub0
  have hcalls : f.callsOk ((coreCallees ++ declCallees ++ decCallees).map Fn.sig ++ []) [] := by
    have hc := Module.checkFnsCallsOk_ok []
      ((coreCallees ++ declCallees ++ decCallees).map Fn.sig) [] [f] [] f [] hchk rfl
    simpa using hc
  unfold sfCanonΓL1 at hwp ⊢
  generalize lkSfRtLiveMod.fns = fnsL at hnd hSub0 hwp ⊢
  exact foldFnEnv_has_of_sublist_prefix (Ψ := sfBotCodeSpec) (extSigs := [])
    (fun _ _ _ _ _ _ _ _ h => False.elim h) hnd hSub0 (fun _ h => nomatch h)
    hwf hcalls hnoInd hxf hwp

theorem sfCanonΓL1_has_hash_str_bytes (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_hash_str_bytes" sfHashStrBytesSpec := by
  refine sfL1Core_has (callees := []) (f := lk_hash_str_bytes) ro hnd ?_ (by t_kernel_rfl)
    lk_hash_str_bytes_wf (by t_kernel_rfl) (by t_kernel_rfl) (fun _ _ _ _ _ h => h)
    (fun xs m Q hs => sf_hash_str_bytes_wp _ xs m Q _ hs)
  have h1 : List.Sublist [lk_hash_str_bytes] lkName_fns :=
    list_sublist_of_filter_eq (fun f => f.name == "lk_hash_str_bytes") rfl
  dsimp only [List.nil_append, lkCoreFullMod, lkExprEqMod, lkExprMod, lkLevelMod, lkNameMod]
  exact h1.trans ((List.sublist_append_right _ _).trans
    ((List.sublist_append_left _ _).trans ((List.sublist_append_left _ _).trans
    ((List.sublist_append_left _ _).trans ((List.sublist_append_left _ _).trans
    ((List.sublist_append_left _ _).trans ((List.sublist_append_left _ _).trans
    (List.sublist_append_left _ _))))))))

theorem sfCanonΓL1_has_string_hash (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_string_hash" sfStringHashSpec := by
  have hSz := sfCanonΓL1_has_string_size ro hnd
  have hHsb := sfCanonΓL1_has_hash_str_bytes ro hnd
  refine sfL1Core_has (callees := [lk_string_size, lk_hash_str_bytes]) (f := lk_string_hash)
    ro hnd ?_ (by t_kernel_rfl) lk_string_hash_wf (by t_kernel_rfl) (by t_kernel_rfl)
    (fun _ _ _ _ _ h => h) (fun xs m Q hs => sf_string_hash_wp _ hSz hHsb xs m Q _ hs)
  have hL : List.Sublist [lk_string_size] lkMpzBridgeMod.fns := by
    have hObj : List.Sublist [lk_string_size] lkObj_fns :=
      list_sublist_of_filter_eq (fun f => f.name == "lk_string_size") rfl
    dsimp only [lkMpzBridgeMod]
    exact hObj.trans ((List.sublist_append_right _ _).trans (List.sublist_append_left _ _))
  have hR : List.Sublist [lk_hash_str_bytes, lk_string_hash] lkName_fns :=
    list_sublist_of_filter_eq
      (fun f => f.name == "lk_hash_str_bytes" || f.name == "lk_string_hash") rfl
  dsimp only [lkCoreFullMod, lkExprEqMod, lkExprMod, lkLevelMod, lkNameMod]
  exact (hL.append hR).trans
    ((List.sublist_append_left _ _).trans ((List.sublist_append_left _ _).trans
    ((List.sublist_append_left _ _).trans ((List.sublist_append_left _ _).trans
    ((List.sublist_append_left _ _).trans ((List.sublist_append_left _ _).trans
    (List.sublist_append_left _ _)))))))

theorem sfCanonΓL1_has_name_mk_str (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_name_mk_str" sfNameMkStrSpec := by
  have hDec := sfCanonΓL1_has_dec_core ro hnd
  have hAlloc := sfCanonΓL1_has_alloc_ctor_region ro hnd
  have hSet := sfCanonΓL1_has_ctor_set ro hnd
  have hSetU64 := sfCanonΓL1_has_ctor_set_u64 ro hnd
  have hMix := sfCanonΓL1_has_mix_hash ro hnd
  have hNH := sfCanonΓL1_has_name_hash ro hnd
  have hStrH := sfCanonΓL1_has_string_hash ro hnd
  refine sfL1Core_has
    (callees := [lk_dec, lk_alloc_ctor, lk_ctor_set, lk_ctor_set_uint64,
      lk_mix_hash, lk_string_hash, lk_name_hash])
    (f := lk_name_mk_str) ro hnd ?_ (by t_kernel_rfl) lk_name_mk_str_wf
    (by t_kernel_rfl) (by t_kernel_rfl) (fun _ _ _ _ _ h => h)
    (fun xs m Q hs => sf_name_mk_str_wp _ hDec hAlloc hSet hSetU64 hMix hNH hStrH xs m Q _ hs)
  have hL : List.Sublist [lk_dec, lk_alloc_ctor, lk_ctor_set, lk_ctor_set_uint64]
      lkMpzBridgeMod.fns := by
    have hObj : List.Sublist [lk_dec, lk_alloc_ctor, lk_ctor_set, lk_ctor_set_uint64] lkObj_fns :=
      list_sublist_of_filter_eq (fun f =>
        (["lk_dec", "lk_alloc_ctor", "lk_ctor_set",
          "lk_ctor_set_uint64"] : List Sym).contains f.name)
        rfl
    dsimp only [lkMpzBridgeMod]
    exact hObj.trans ((List.sublist_append_right _ _).trans (List.sublist_append_left _ _))
  have hR : List.Sublist [lk_mix_hash, lk_string_hash, lk_name_hash, lk_name_mk_str] lkName_fns :=
    list_sublist_of_filter_eq (fun f =>
      (["lk_mix_hash", "lk_string_hash", "lk_name_hash",
        "lk_name_mk_str"] : List Sym).contains f.name)
      rfl
  dsimp only [lkCoreFullMod, lkExprEqMod, lkExprMod, lkLevelMod, lkNameMod]
  exact (hL.append hR).trans
    ((List.sublist_append_left _ _).trans ((List.sublist_append_left _ _).trans
    ((List.sublist_append_left _ _).trans ((List.sublist_append_left _ _).trans
    ((List.sublist_append_left _ _).trans ((List.sublist_append_left _ _).trans
    (List.sublist_append_left _ _)))))))

theorem sfCanonΓL1_has_rh_abbrev (ro : RoState) (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_rh_abbrev" lkRhAbbrevSpec := by
  have hSubDecl : List.Sublist ([] ++ [lk_rh_abbrev]) lkDecl_fns :=
    list_sublist_of_filter_eq (fun f => f.name == "lk_rh_abbrev") rfl
  have hSub0 := sublist_rtLive_filter_split
    (((List.nil_sublist lkCoreFullMod.fns).append hSubDecl).trans
      (by dsimp only [lkSfRtCoreEnv_fns]
          exact List.sublist_append_left _ _ |>.trans (List.sublist_append_left _ _) |>.trans
            (List.sublist_append_left _ _) |>.trans (List.sublist_append_left _ _) |>.trans
            (List.sublist_append_left _ _) |>.trans (List.sublist_append_left _ _) |>.trans
            (List.sublist_append_left _ _) |>.trans (List.sublist_append_left _ _) |>.trans
            (List.sublist_append_left _ _) |>.trans (List.sublist_append_left _ _) |>.trans
            (List.sublist_append_left _ _) |>.trans (List.sublist_append_left _ _)))
  have hlive : [lk_rh_abbrev].filter (fun g => sfIsLiveName g.name) = [lk_rh_abbrev] := by
    have ha : (([lk_rh_abbrev]).map Fn.name).all sfIsLiveName = true := by t_kernel_rfl
    exact List.filter_eq_self.mpr fun g hg => List.all_eq_true.mp ha g.name (List.mem_map_of_mem hg)
  simp only [List.nil_append] at hSub0
  rw [hlive] at hSub0
  have hcalls : lk_rh_abbrev.callsOk ((List.map Fn.sig []) ++ []) [] := by
    have hc := Module.checkFnsCallsOk_ok [] [] [] [lk_rh_abbrev] [] lk_rh_abbrev []
      (by t_kernel_rfl) rfl
    simpa using hc
  unfold sfCanonΓL1
  generalize lkSfRtLiveMod.fns = fnsL at hnd hSub0 ⊢
  exact foldFnEnv_has_of_sublist_prefix (Ψ := sfBotCodeSpec) (extSigs := []) (callees := [])
    (fun _ _ _ _ _ _ _ _ h => False.elim h) hnd hSub0 (fun _ h => nomatch h)
    lk_rh_abbrev_wf hcalls (by t_kernel_rfl) (fun _ _ _ _ _ h => h)
    (fun xs m Q hs => lk_rh_abbrev_wp _ xs m Q _ hs)

/-! ### 2a. SingleFile Decode Layer-1 Capabilities -/

private theorem lkCoreMhPart_sublist_core {fs : List Fn}
    (h : List.Sublist fs c0MultiHeapMod.fns) : List.Sublist fs lkCoreFullMod.fns := by
  dsimp only [lkCoreFullMod, lkExprEqMod, lkExprMod, lkLevelMod, lkNameMod, lkMpzBridgeMod]
  exact h.trans ((List.sublist_append_left _ _).trans ((List.sublist_append_left _ _).trans
    ((List.sublist_append_left _ _).trans ((List.sublist_append_left _ _).trans
    ((List.sublist_append_left _ _).trans ((List.sublist_append_left _ _).trans
    ((List.sublist_append_left _ _).trans ((List.sublist_append_left _ _).trans
    ((List.sublist_append_left _ _).trans ((List.sublist_append_left _ _).trans
    (List.sublist_append_left _ _)))))))))))

theorem sfCanonΓL1_has_cur_u8 (ro : RoState) (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_sf_cur_u8" sfCurU8Spec :=
  sfL1Dec_has (coreCallees := []) (declCallees := []) (decCallees := []) (f := lk_sf_cur_u8) ro hnd
    (List.nil_sublist _) (List.nil_sublist _)
    (list_sublist_of_filter_eq (fun f => f.name == "lk_sf_cur_u8") rfl)
    (by t_kernel_rfl) lk_sf_cur_u8_wf (by t_kernel_rfl) (by t_kernel_rfl)
    (fun _ _ _ _ _ h => h) (fun xs m Q hs => sf_cur_u8_wp _ xs m Q _ hs)

theorem sfCanonΓL1_has_free_obj_array (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_sf_free_obj_array"
      (lkSfFreeObjArraySpec lkDecCoreSpec c0MheapFreeSpec) := by
  have hDec := sfCanonΓL1_has_dec_core ro hnd
  have hFr := sfCanonΓL1_has_mheap_free ro hnd
  have hFrMono : SfSpecMono c0MheapFreeSpec := fun ⟨mh, p, ⟨⟩⟩ _ _ _ _ _ h imp => by
    rcases h with ⟨regs, live, Rm, hb⟩
    refine ⟨regs, live, Rm, ?_⟩
    by_cases hp : p = 0#64
    · rw [ite_eq_left hp] at hb ⊢; exact ⟨hb.1, fun m' hm' => imp _ _ (hb.2 m' hm')⟩
    · rw [ite_eq_right hp] at hb ⊢
      rcases hb with ⟨cap, hl, hm, hk⟩
      exact ⟨cap, hl, hm, fun r' m' hg hm' => imp _ _ (hk r' m' hg hm')⟩
  refine sfL1Dec_has (coreCallees := [c0_mheap_free, lk_dec]) (declCallees := []) (decCallees := [])
    (f := lk_sf_free_obj_array) ro hnd ?_ (List.nil_sublist _)
    (list_sublist_of_filter_eq (fun f => f.name == "lk_sf_free_obj_array") rfl)
    (by t_kernel_rfl) lk_sf_free_obj_array_wf (by t_kernel_rfl) (by t_kernel_rfl)
    (fun _ _ _ _ _ h => h)
    (fun xs m Q hs => lk_sf_free_obj_array_wp _ sf_lkDecCoreSpec_mono hFrMono hDec hFr xs m Q _ hs)
  have h1 : List.Sublist [c0_mheap_free] c0MultiHeapMod.fns :=
    list_sublist_of_filter_eq (fun f => f.name == "c0_mheap_free") rfl
  have h2 : List.Sublist [lk_dec] lkObj_fns :=
    list_sublist_of_filter_eq (fun f => f.name == "lk_dec") rfl
  have hB : List.Sublist [c0_mheap_free, lk_dec] lkMpzBridgeMod.fns := by
    dsimp only [lkMpzBridgeMod]
    exact ((h1.trans (List.sublist_append_left _ lkMpzLimbPrims)).append h2).trans
      (List.sublist_append_left _ _)
  dsimp only [lkCoreFullMod, lkExprEqMod, lkExprMod, lkLevelMod, lkNameMod]
  exact hB.trans ((List.sublist_append_left _ _).trans ((List.sublist_append_left _ _).trans
    ((List.sublist_append_left _ _).trans ((List.sublist_append_left _ _).trans
    ((List.sublist_append_left _ _).trans ((List.sublist_append_left _ _).trans
    ((List.sublist_append_left _ _).trans (List.sublist_append_left _ _))))))))

theorem sfCanonΓL1_has_alloc_zero_u64s (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_sf_alloc_zero_u64s"
      (lkSfAllocZeroU64sSpec c0MheapMallocSpec) := by
  have hMal := sfCanonΓL1_has_mheap_malloc ro hnd
  have hMalMono : SfSpecMono c0MheapMallocSpec := fun _ _ _ _ _ _ h imp => by
    rcases h with ⟨regs, live, Rm, hm, hk⟩
    exact ⟨regs, live, Rm, hm, fun p m' hp => imp _ _ (hk p m' hp)⟩
  exact sfL1Dec_has (coreCallees := [c0_mheap_malloc]) (declCallees := []) (decCallees := [])
    (f := lk_sf_alloc_zero_u64s) ro hnd
    (lkCoreMhPart_sublist_core (list_sublist_of_filter_eq (fun f =>
      f.name == "c0_mheap_malloc") rfl))
    (List.nil_sublist _)
    (list_sublist_of_filter_eq (fun f => f.name == "lk_sf_alloc_zero_u64s") rfl)
    (by t_kernel_rfl) lk_sf_alloc_zero_u64s_wf (by t_kernel_rfl) (by t_kernel_rfl)
    (fun _ _ _ _ _ h => h)
    (fun xs m Q hs => lk_sf_alloc_zero_u64s_wp _ hMalMono hMal xs m Q _ hs)

/-- All-zero `lk_sf_free_mode_v_spec` spec for Plain mode. -/
@[expose] def sfFreeModeVZerosSpec : Spec [i64, i64] [] :=
  fun (rt, mv, ()) m Q _ =>
    rt ≠ 0#64 ∧ mv ≠ 0#64 ∧
    ∃ (pad : BitVec 32) (R : Mem 64 → Prop),
      (sfModeVSpecMem mv 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#32 pad ⋆ R) m ∧
      ∀ m', (sfModeVSpecMem mv 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#64 0#32 pad ⋆ R) m' → Q () m'

theorem sfCanonΓL1_has_free_mode_v_spec_zeros (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_sf_free_mode_v_spec" sfFreeModeVZerosSpec := by
  refine sfL1Dec_has (coreCallees := [c0_mheap_free, lk_dec]) (declCallees := []) (decCallees := [])
    (f := lk_sf_free_mode_v_spec) ro hnd ?_ (List.nil_sublist _)
    (list_sublist_of_filter_eq (fun f => f.name == "lk_sf_free_mode_v_spec") rfl)
    (by t_kernel_rfl) lk_sf_free_mode_v_spec_wf (by t_kernel_rfl) (by t_kernel_rfl)
    (fun _ _ _ _ _ h => h)
    fun ⟨rt, mv, ⟨⟩⟩ m Q ⟨hrt, hmv, pad, R, hm, hk⟩ =>
      lk_sf_free_mode_v_spec_zeros_wp _ rt mv pad R m Q _ hrt hmv hm hk
  have h1 : List.Sublist [c0_mheap_free] c0MultiHeapMod.fns :=
    list_sublist_of_filter_eq (fun f => f.name == "c0_mheap_free") rfl
  have h2 : List.Sublist [lk_dec] lkObj_fns :=
    list_sublist_of_filter_eq (fun f => f.name == "lk_dec") rfl
  have hB : List.Sublist [c0_mheap_free, lk_dec] lkMpzBridgeMod.fns := by
    dsimp only [lkMpzBridgeMod]
    exact ((h1.trans (List.sublist_append_left _ lkMpzLimbPrims)).append h2).trans
      (List.sublist_append_left _ _)
  dsimp only [lkCoreFullMod, lkExprEqMod, lkExprMod, lkLevelMod, lkNameMod]
  exact hB.trans ((List.sublist_append_left _ _).trans ((List.sublist_append_left _ _).trans
    ((List.sublist_append_left _ _).trans ((List.sublist_append_left _ _).trans
    ((List.sublist_append_left _ _).trans ((List.sublist_append_left _ _).trans
    ((List.sublist_append_left _ _).trans (List.sublist_append_left _ _))))))))

theorem sfCanonΓL1_has_dec_hints (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_sf_dec_hints"
      (lkSfDecHintsSpec sfCurU8Spec sfCurU32Spec (fun _ _ _ _ => False)) := by
  have hU8 := sfCanonΓL1_has_cur_u8 ro hnd
  have hU32 := sfCanonΓL1_has_cur_u32 ro hnd
  have hOp := sfCanonΓL1_has_rh_opaque ro hnd
  have hAb := sfCanonΓL1_has_rh_abbrev ro hnd
  refine sfL1Dec_has (coreCallees := []) (declCallees := [lk_rh_opaque, lk_rh_abbrev,
    lk_rh_mk_regular])
    (decCallees := [lk_sf_cur_u8, lk_sf_cur_u32]) (f := lk_sf_dec_hints) ro hnd
    (List.nil_sublist _)
    (list_sublist_of_filter_eq (fun f =>
      (["lk_rh_opaque", "lk_rh_abbrev", "lk_rh_mk_regular"] : List Sym).contains f.name) rfl)
    (list_sublist_of_filter_eq (fun f =>
      (["lk_sf_cur_u8", "lk_sf_cur_u32", "lk_sf_dec_hints"] : List Sym).contains f.name) rfl)
    (by t_kernel_rfl) lk_sf_dec_hints_wf (by t_kernel_rfl) (by t_kernel_rfl)
    (fun _ _ _ _ _ h => h)
    fun xs m Q hs =>
      lk_sf_dec_hints_wp _ sfCurU8Spec_mono sfCurU32Spec_mono (fun _ _ _ _ _ _ h _ => False.elim h)
        hU8 hU32 hOp hAb (fun _ _ _ _ h => False.elim h) xs m Q _ hs

theorem sfCanonΓL1_has_dec_string (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_sf_dec_string"
      (lkSfDecStringSpec sfCurU32Spec lkAllocStringRegionSpec) := by
  have hU32 := sfCanonΓL1_has_cur_u32 ro hnd
  have hAlloc := sfCanonΓL1_has_alloc_string_region ro hnd
  refine sfL1Dec_has (coreCallees := [lk_alloc_string]) (declCallees := [])
    (decCallees := [lk_sf_cur_u32]) (f := lk_sf_dec_string) ro hnd ?_ (List.nil_sublist _)
    (list_sublist_of_filter_eq (fun f =>
      f.name == "lk_sf_cur_u32" || f.name == "lk_sf_dec_string") rfl)
    (by t_kernel_rfl) lk_sf_dec_string_wf (by t_kernel_rfl) (by t_kernel_rfl)
    (fun _ _ _ _ _ h => h)
    (fun xs m Q hs =>
      lk_sf_dec_string_wp _ sfCurU32Spec_mono sf_lkAllocStringRegionSpec_mono hU32 hAlloc xs m Q _
        hs)
  have hObj : List.Sublist [lk_alloc_string] lkObj_fns :=
    list_sublist_of_filter_eq (fun f => f.name == "lk_alloc_string") rfl
  dsimp only [lkCoreFullMod, lkExprEqMod, lkExprMod, lkLevelMod, lkNameMod, lkMpzBridgeMod]
  exact hObj.trans ((List.sublist_append_right _ _).trans ((List.sublist_append_left _ _).trans
    ((List.sublist_append_left _ _).trans ((List.sublist_append_left _ _).trans
    ((List.sublist_append_left _ _).trans ((List.sublist_append_left _ _).trans
    ((List.sublist_append_left _ _).trans ((List.sublist_append_left _ _).trans
    ((List.sublist_append_left _ _).trans (List.sublist_append_left _ _))))))))))

/-- Empty-list specialization of `lk_sf_dec_idx_list` for Layer 1. -/
@[expose] def sfDecIdxListEmptySpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (_, c, _, _, ()) m Q _ =>
    sfCps sfCurU32Spec (c, ()) (fun (cnt, ()) m1 =>
      cnt = 0#32 ∧
      ∃ (buf len pos : BitVec 64) (pad : BitVec 32) (R : Mem 64 → Prop),
        (sfCursorMem c buf len pos 0#32 pad ⋆ R) m1 ∧
        ∀ m2, (sfCursorMem c buf len pos 0#32 pad ⋆ R) m2 → Q (1#64, ()) m2) m

theorem sfDecIdxListEmptySpec_mono : SfSpecMono sfDecIdxListEmptySpec := by
  rintro ⟨rt, c, tbl, tlen, ⟨⟩⟩ m Q1 Q2 _ _ h imp
  exact sfCps_mono sfCurU32Spec_mono h fun ⟨cnt, ⟨⟩⟩ m1 ⟨hcnt, buf, len, pos, pad, R, hm1, hk2⟩ =>
    ⟨hcnt, buf, len, pos, pad, R, hm1, fun m2 hm2 => imp _ _ (hk2 m2 hm2)⟩

theorem sfCanonΓL1_has_dec_idx_list_empty (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_sf_dec_idx_list" sfDecIdxListEmptySpec := by
  have hU32 := sfCanonΓL1_has_cur_u32 ro hnd
  have hNil := sfCanonΓL1_has_list_nil ro hnd
  refine sfL1Dec_has
    (coreCallees := [c0_mheap_malloc, c0_mheap_free, lk_inc, lk_dec, lk_list_nil, lk_list_cons])
    (declCallees := []) (decCallees := [lk_sf_cur_u32]) (f := lk_sf_dec_idx_list) ro hnd
    ?_ (List.nil_sublist _)
    (list_sublist_of_filter_eq
      (fun f => f.name == "lk_sf_cur_u32" || f.name == "lk_sf_dec_idx_list") rfl)
    (by t_kernel_rfl) lk_sf_dec_idx_list_wf (by t_kernel_rfl) (by t_kernel_rfl)
    (fun _ _ _ _ _ h => h)
    fun ⟨rt, c, tbl, tlen, ⟨⟩⟩ m Q hs =>
      lk_sf_dec_idx_list_empty_wp _ sfCurU32Spec_mono hU32 hNil rt c tbl tlen m Q _ hs
  have hMh : List.Sublist [c0_mheap_malloc, c0_mheap_free] c0MultiHeapMod.fns :=
    list_sublist_of_filter_eq (fun f =>
      f.name == "c0_mheap_malloc" || f.name == "c0_mheap_free") rfl
  have hObj : List.Sublist [lk_inc, lk_dec] lkObj_fns :=
    list_sublist_of_filter_eq (fun f => f.name == "lk_inc" || f.name == "lk_dec") rfl
  have hB : List.Sublist [c0_mheap_malloc, c0_mheap_free, lk_inc, lk_dec] lkMpzBridgeMod.fns := by
    dsimp only [lkMpzBridgeMod]
    exact ((hMh.trans (List.sublist_append_left _ lkMpzLimbPrims)).append hObj).trans
      (List.sublist_append_left _ _)
  have hLev : List.Sublist [lk_list_nil, lk_list_cons] lkLevel_fns :=
    list_sublist_of_filter_eq (fun f => f.name == "lk_list_nil" || f.name == "lk_list_cons") rfl
  dsimp only [lkCoreFullMod, lkExprEqMod, lkExprMod, lkLevelMod, lkNameMod]
  exact ((hB.trans (List.sublist_append_left _ _)).append hLev).trans
    ((List.sublist_append_left _ _).trans ((List.sublist_append_left _ _).trans
    ((List.sublist_append_left _ _).trans ((List.sublist_append_left _ _).trans
    ((List.sublist_append_left _ _).trans (List.sublist_append_left _ _))))))

theorem sfCanonΓL1_has_dec_cval (ro : RoState) (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_sf_dec_cval"
      (lkSfDecCvalOkSpec sfCurU32Spec sfDecIdxListEmptySpec lkIncSpec lkCvalMkSpec) := by
  have hU32 := sfCanonΓL1_has_cur_u32 ro hnd
  have hIdx := sfCanonΓL1_has_dec_idx_list_empty ro hnd
  have hInc := sfCanonΓL1_has_inc ro hnd
  have hCv := sfCanonΓL1_has_cval_mk ro hnd
  have hCvMono : SfSpecMono lkCvalMkSpec := fun _ _ _ _ _ _ h imp => sf_lkMkCtorSpecCore_mono h imp
  refine sfL1Dec_has (coreCallees := [lk_inc, lk_dec]) (declCallees := [lk_cval_mk])
    (decCallees := [lk_sf_cur_u32, lk_sf_dec_idx_list]) (f := lk_sf_dec_cval) ro hnd
    ?_ (list_sublist_of_filter_eq (fun f => f.name == "lk_cval_mk") rfl)
    (list_sublist_of_filter_eq (fun f =>
      (["lk_sf_cur_u32", "lk_sf_dec_idx_list", "lk_sf_dec_cval"] : List Sym).contains f.name) rfl)
    (by t_kernel_rfl) lk_sf_dec_cval_wf (by t_kernel_rfl) (by t_kernel_rfl)
    (fun _ _ _ _ _ h => h)
    (fun xs m Q hs =>
      lk_sf_dec_cval_ok_wp _ sfCurU32Spec_mono sfDecIdxListEmptySpec_mono sf_lkIncSpec_mono hCvMono
        hU32 hIdx hInc hCv xs m Q _ hs)
  have hObj : List.Sublist [lk_inc, lk_dec] lkObj_fns :=
    list_sublist_of_filter_eq (fun f => f.name == "lk_inc" || f.name == "lk_dec") rfl
  dsimp only [lkCoreFullMod, lkExprEqMod, lkExprMod, lkLevelMod, lkNameMod, lkMpzBridgeMod]
  exact hObj.trans ((List.sublist_append_right _ _).trans ((List.sublist_append_left _ _).trans
    ((List.sublist_append_left _ _).trans ((List.sublist_append_left _ _).trans
    ((List.sublist_append_left _ _).trans ((List.sublist_append_left _ _).trans
    ((List.sublist_append_left _ _).trans ((List.sublist_append_left _ _).trans
    ((List.sublist_append_left _ _).trans (List.sublist_append_left _ _))))))))))

theorem sfCanonΓL1_has_dec_expr_one_sort (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_sf_dec_expr_one"
      (lkSfDecExprOneSortSpec sfCurU8Spec sfCurU32Spec lkIncSpec lkExprMkSortSpec) := by
  have hU8 := sfCanonΓL1_has_cur_u8 ro hnd
  have hU32 := sfCanonΓL1_has_cur_u32 ro hnd
  have hInc := sfCanonΓL1_has_inc ro hnd
  have hSort := sfCanonΓL1_has_expr_mk_sort ro hnd
  have hCoreCal : List.Sublist
      [ lk_inc, lk_nat_from_u64, lk_list_nil, lk_lit_mk_nat, lk_lit_mk_str
      , lk_expr_mk_bvar, lk_expr_mk_sort, lk_expr_mk_const
      , lk_expr_mk_app, lk_expr_mk_lam, lk_expr_mk_forall, lk_expr_mk_let
      , lk_expr_mk_lit, lk_expr_mk_mdata, lk_expr_mk_proj ] lkCoreFullMod.fns := by
    have hObj : List.Sublist [lk_inc] lkObj_fns :=
      list_sublist_of_filter_eq (fun f => f.name == "lk_inc") rfl
    have hMpz : List.Sublist [lk_nat_from_u64] lkMpz_fns :=
      list_sublist_of_filter_eq (fun f => f.name == "lk_nat_from_u64") rfl
    have hB : List.Sublist [lk_inc, lk_nat_from_u64] lkMpzBridgeMod.fns := by
      dsimp only [lkMpzBridgeMod]
      exact (hObj.trans (List.sublist_append_right _ _)).append hMpz
    have hLev : List.Sublist [lk_list_nil] lkLevel_fns :=
      list_sublist_of_filter_eq (fun f => f.name == "lk_list_nil") rfl
    have hExp : List.Sublist
        [ lk_lit_mk_nat, lk_lit_mk_str
        , lk_expr_mk_bvar, lk_expr_mk_sort, lk_expr_mk_const
        , lk_expr_mk_app, lk_expr_mk_lam, lk_expr_mk_forall, lk_expr_mk_let
        , lk_expr_mk_lit, lk_expr_mk_mdata, lk_expr_mk_proj ] lkExpr_fns :=
      list_sublist_of_filter_eq (fun f =>
        ([ "lk_lit_mk_nat", "lk_lit_mk_str"
         , "lk_expr_mk_bvar", "lk_expr_mk_sort", "lk_expr_mk_const"
         , "lk_expr_mk_app", "lk_expr_mk_lam", "lk_expr_mk_forall", "lk_expr_mk_let"
         , "lk_expr_mk_lit", "lk_expr_mk_mdata",
           "lk_expr_mk_proj" ] : List Sym).contains f.name) rfl
    dsimp only [lkCoreFullMod, lkExprEqMod, lkExprMod, lkLevelMod, lkNameMod]
    have hBL : List.Sublist [lk_inc, lk_nat_from_u64, lk_list_nil]
        (lkMpzBridgeMod.fns ++ lkName_fns ++ lkLevel_fns) :=
      (hB.trans (List.sublist_append_left _ lkName_fns)).append hLev
    exact (hBL.append hExp).trans ((List.sublist_append_left _ _).trans
      ((List.sublist_append_left _ _).trans ((List.sublist_append_left _ _).trans
      ((List.sublist_append_left _ _).trans (List.sublist_append_left _ _)))))
  exact sfL1Dec_has
    (coreCallees := [ lk_inc, lk_nat_from_u64, lk_list_nil, lk_lit_mk_nat, lk_lit_mk_str
                    , lk_expr_mk_bvar, lk_expr_mk_sort, lk_expr_mk_const
                    , lk_expr_mk_app, lk_expr_mk_lam, lk_expr_mk_forall, lk_expr_mk_let
                    , lk_expr_mk_lit, lk_expr_mk_mdata, lk_expr_mk_proj ])
    (declCallees := [])
    (decCallees := [lk_sf_cur_u8, lk_sf_cur_u32, lk_sf_cur_u64, lk_sf_dec_string,
      lk_sf_dec_idx_list, lk_sf_dec_nat_limbs_expr])
    (f := lk_sf_dec_expr_one) ro hnd hCoreCal (List.nil_sublist _)
    (list_sublist_of_filter_eq (fun f =>
      ([ "lk_sf_cur_u8", "lk_sf_cur_u32", "lk_sf_cur_u64", "lk_sf_dec_string"
       , "lk_sf_dec_idx_list", "lk_sf_dec_nat_limbs_expr",
         "lk_sf_dec_expr_one" ] : List Sym).contains f.name) rfl)
    (by t_kernel_rfl) lk_sf_dec_expr_one_wf (by t_kernel_rfl) (by t_kernel_rfl)
    (fun _ _ _ _ _ h => h)
    (fun xs m Q hs =>
      lk_sf_dec_expr_one_sort_wp _ sfCurU8Spec_mono sfCurU32Spec_mono sf_lkIncSpec_mono
        sf_lkExprMkSortSpec_mono hU8 hU32 hInc hSort xs m Q _ hs)

private theorem sf_lkLevelMkSuccSpec_mono :
    SfSpecMono LeanQbe.T.Examples.LeanKernel.Core.ProofsNameLevelCtors.lkLevelMkSuccSpec := by
  rintro ⟨rt0, u0, ⟨⟩⟩ m0 P1 P2 _ _ ⟨ud, hAt, hbr⟩ imp0
  refine ⟨ud, hAt, ?_⟩
  by_cases hgt : lkLevelMaxDepth < lkLvlDataDepth ud + 1
  · rw [ite_eq_left hgt] at hbr ⊢
    exact LeanQbe.T.Examples.LeanKernel.Core.ProofsNameLevel.lkDecCoreSpec_mono hbr
      fun _ m1 hq => imp0 _ m1 hq
  · rw [ite_eq_right hgt] at hbr ⊢
    rcases hbr with ⟨regs, live, rm, R, hm0, hOom, hOk⟩
    exact ⟨regs, live, rm, R, hm0,
      fun m1 ho hm1 =>
        LeanQbe.T.Examples.LeanKernel.Core.ProofsNameLevel.lkDecCoreSpec_mono (hOom m1 ho hm1)
          fun _ m2 hq => imp0 _ m2 hq,
      fun p m' hp => imp0 _ m' (hOk p m' hp)⟩

private theorem sf_lkDecStringSpec_mono :
    SfSpecMono (lkSfDecStringSpec sfCurU32Spec lkAllocStringRegionSpec) :=
  lkSfDecStringSpec_mono sfCurU32Spec_mono sf_lkAllocStringRegionSpec_mono

/-- Layer-1 specification for `lk_sf_dec_names` over `.anon` and `.str` entries. -/
@[expose] def sfDecNamesSpec : Spec [i64, i64, i64, i64] [i32] :=
  fun (rt, c, names, numNames, ()) m Q _ =>
    ∃ olds : List (BitVec 64),
      olds.length = numNames.toNat ∧ numNames.toNat * 8 < 2 ^ 64 ∧
      lkSfDecNamesLoopSpec sfCurU8Spec sfCurU32Spec
        (lkSfDecStringSpec sfCurU32Spec lkAllocStringRegionSpec)
        lkIncSpec sfNameMkStrSpec rt c names 0 olds m Q

theorem sfCanonΓL1_has_dec_names (ro : RoState) (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_sf_dec_names" sfDecNamesSpec := by
  have hU8 := sfCanonΓL1_has_cur_u8 ro hnd
  have hU32 := sfCanonΓL1_has_cur_u32 ro hnd
  have hAn := sfCanonΓL1_has_name_anon ro hnd
  have hStr := sfCanonΓL1_has_dec_string ro hnd
  have hInc := sfCanonΓL1_has_inc ro hnd
  have hMkStr := sfCanonΓL1_has_name_mk_str ro hnd
  have hCoreCal : List.Sublist
      [lk_inc, lk_nat_from_u64, lk_name_anon, lk_name_mk_str, lk_name_mk_num]
      lkCoreFullMod.fns := by
    have hObj : List.Sublist [lk_inc] lkObj_fns :=
      list_sublist_of_filter_eq (fun f => f.name == "lk_inc") rfl
    have hMpz : List.Sublist [lk_nat_from_u64] lkMpz_fns :=
      list_sublist_of_filter_eq (fun f => f.name == "lk_nat_from_u64") rfl
    have hB : List.Sublist [lk_inc, lk_nat_from_u64] lkMpzBridgeMod.fns := by
      dsimp only [lkMpzBridgeMod]
      exact (hObj.trans (List.sublist_append_right _ _)).append hMpz
    have hNm : List.Sublist [lk_name_anon, lk_name_mk_str, lk_name_mk_num] lkName_fns :=
      list_sublist_of_filter_eq (fun f =>
        (["lk_name_anon", "lk_name_mk_str", "lk_name_mk_num"] : List Sym).contains f.name) rfl
    dsimp only [lkCoreFullMod, lkExprEqMod, lkExprMod, lkLevelMod, lkNameMod]
    exact (hB.append hNm).trans ((List.sublist_append_left _ _).trans
      ((List.sublist_append_left _ _).trans ((List.sublist_append_left _ _).trans
      ((List.sublist_append_left _ _).trans ((List.sublist_append_left _ _).trans
      ((List.sublist_append_left _ _).trans (List.sublist_append_left _ _)))))))
  exact sfL1Dec_has
    (coreCallees := [lk_inc, lk_nat_from_u64, lk_name_anon, lk_name_mk_str, lk_name_mk_num])
    (declCallees := [])
    (decCallees := [lk_sf_cur_u8, lk_sf_cur_u32, lk_sf_cur_u64, lk_sf_dec_string])
    (f := lk_sf_dec_names) ro hnd hCoreCal (List.nil_sublist _)
    (list_sublist_of_filter_eq (fun f =>
      (["lk_sf_cur_u8", "lk_sf_cur_u32", "lk_sf_cur_u64", "lk_sf_dec_string",
        "lk_sf_dec_names"] : List Sym).contains f.name) rfl)
    (by t_kernel_rfl) lk_sf_dec_names_wf (by t_kernel_rfl) (by t_kernel_rfl)
    (fun _ _ _ _ _ h => h)
    (fun ⟨rt, c, names, numNames, ⟨⟩⟩ m Q ⟨olds, hlen, hfit, hlp⟩ =>
      lk_sf_dec_names_wp _ sfCurU8Spec_mono sfCurU32Spec_mono sf_lkDecStringSpec_mono
        sf_lkIncSpec_mono sfNameMkStrSpec_mono hU8 hU32 hAn hStr hInc hMkStr
        rt c names numNames olds m Q _ hlen hfit hlp)

/-- Layer-1 specification for `lk_sf_dec_levels` over `.zero` and `.succ` entries. -/
@[expose] def sfDecLevelsSpec : Spec [i64, i64, i64] [i32] :=
  fun (rt, c, tbl, ()) m Q _ =>
    ∃ (levelsPtr numLevels : BitVec 64) (olds : List (BitVec 64)) (Q0 : Post [i32]),
      (∀ r m', Q0 r m' → Q r m') ∧
      olds.length = numLevels.toNat ∧ numLevels.toNat * 8 < 2 ^ 64 ∧
      (∀ (i : Nat) (ds : List (BitVec 64)) (ml : Mem 64),
        lkSfDecLevelsLoopSpec sfCurU8Spec sfCurU32Spec lkIncSpec
          LeanQbe.T.Examples.LeanKernel.Core.ProofsNameLevelCtors.lkLevelMkSuccSpec
          rt c tbl levelsPtr i ds ml Q0 →
        ∃ R, (cell64 (tbl + 24#64) numLevels ⋆ R) ml) ∧
      lkSfDecLevelsLoopSpec sfCurU8Spec sfCurU32Spec lkIncSpec
        LeanQbe.T.Examples.LeanKernel.Core.ProofsNameLevelCtors.lkLevelMkSuccSpec
        rt c tbl levelsPtr 0 olds m Q0

theorem sfCanonΓL1_has_dec_levels (ro : RoState) (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_sf_dec_levels" sfDecLevelsSpec := by
  have hU8 := sfCanonΓL1_has_cur_u8 ro hnd
  have hU32 := sfCanonΓL1_has_cur_u32 ro hnd
  have hZero := sfCanonΓL1_has_level_zero ro hnd
  have hInc := sfCanonΓL1_has_inc ro hnd
  have hMkSucc := sfCanonΓL1_has_level_mk_succ ro hnd
  have hCoreCal : List.Sublist
      [lk_inc, lk_level_zero, lk_level_mk_succ, lk_level_mk_max_raw,
       lk_level_mk_imax_raw, lk_level_mk_param] lkCoreFullMod.fns := by
    have hObj : List.Sublist [lk_inc] lkObj_fns :=
      list_sublist_of_filter_eq (fun f => f.name == "lk_inc") rfl
    have hLev : List.Sublist
        [lk_level_zero, lk_level_mk_succ, lk_level_mk_max_raw,
         lk_level_mk_imax_raw, lk_level_mk_param] lkLevel_fns :=
      list_sublist_of_filter_eq (fun f =>
        (["lk_level_zero", "lk_level_mk_succ", "lk_level_mk_max_raw",
          "lk_level_mk_imax_raw", "lk_level_mk_param"] : List Sym).contains f.name) rfl
    dsimp only [lkCoreFullMod, lkExprEqMod, lkExprMod, lkLevelMod, lkNameMod, lkMpzBridgeMod]
    have hL : List.Sublist [lk_inc]
        (((c0MultiHeapMod.fns ++ lkMpzLimbPrims ++ lkObj_fns) ++ lkMpz_fns) ++ lkName_fns) :=
      (hObj.trans ((List.sublist_append_right _ _).trans (List.sublist_append_left _
        lkMpz_fns))).trans
        (List.sublist_append_left _ lkName_fns)
    exact (hL.append hLev).trans ((List.sublist_append_left _ _).trans
      ((List.sublist_append_left _ _).trans ((List.sublist_append_left _ _).trans
      ((List.sublist_append_left _ _).trans ((List.sublist_append_left _ _).trans
      (List.sublist_append_left _ _))))))
  exact sfL1Dec_has
    (coreCallees := [lk_inc, lk_level_zero, lk_level_mk_succ, lk_level_mk_max_raw,
      lk_level_mk_imax_raw, lk_level_mk_param])
    (declCallees := [])
    (decCallees := [lk_sf_cur_u8, lk_sf_cur_u32])
    (f := lk_sf_dec_levels) ro hnd hCoreCal (List.nil_sublist _)
    (list_sublist_of_filter_eq (fun f =>
      (["lk_sf_cur_u8", "lk_sf_cur_u32", "lk_sf_dec_levels"] : List Sym).contains f.name) rfl)
    (by t_kernel_rfl) lk_sf_dec_levels_wf (by t_kernel_rfl) (by t_kernel_rfl)
    (fun _ _ _ _ _ h => h)
    (fun ⟨rt, c, tbl, ⟨⟩⟩ m Q ⟨lvs, nl, olds, Q0, himp, hlen, hfit, hnl, hlp⟩ =>
      wp_mono himp (fun _ _ _ _ h => h) _ m
        (lk_sf_dec_levels_wp _ sfCurU8Spec_mono sfCurU32Spec_mono sf_lkIncSpec_mono
          sf_lkLevelMkSuccSpec_mono hU8 hU32 hZero hInc hMkSucc
          rt c tbl lvs nl olds m Q0 _ hlen hfit hnl hlp))

/-- Layer-1 specification for `lk_sf_dec_exprs` over `.sort` entries. -/
@[expose] def sfDecExprsSortSpec : Spec [i64, i64, i64] [i32] :=
  fun (rt, c, tbl, ()) m Q _ =>
    ∃ (exprsPtr numExprs : BitVec 64) (olds : List (BitVec 64)) (Q0 : Post [i32]),
      (∀ r m', Q0 r m' → Q r m') ∧
      olds.length = numExprs.toNat ∧ numExprs.toNat * 8 < 2 ^ 64 ∧
      (∀ (i : Nat) (ds : List (BitVec 64)) (ml : Mem 64),
        lkSfDecExprsLoopSpec
          (lkSfDecExprOneSortSpec sfCurU8Spec sfCurU32Spec lkIncSpec lkExprMkSortSpec)
          rt c tbl exprsPtr i ds ml Q0 →
        ∃ R, (cell64 (tbl + 40#64) numExprs ⋆ R) ml) ∧
      lkSfDecExprsLoopSpec
        (lkSfDecExprOneSortSpec sfCurU8Spec sfCurU32Spec lkIncSpec lkExprMkSortSpec)
        rt c tbl exprsPtr 0 olds m Q0

theorem sfCanonΓL1_has_dec_exprs_sort (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_sf_dec_exprs" sfDecExprsSortSpec := by
  have hOne := sfCanonΓL1_has_dec_expr_one_sort ro hnd
  have hOneMono := lkSfDecExprOneSortSpec_mono sfCurU8Spec_mono sfCurU32Spec_mono
    sf_lkIncSpec_mono sf_lkExprMkSortSpec_mono
  exact sfL1Dec_has (coreCallees := []) (declCallees := [])
    (decCallees := [lk_sf_dec_expr_one]) (f := lk_sf_dec_exprs) ro hnd
    (List.nil_sublist _) (List.nil_sublist _)
    (list_sublist_of_filter_eq (fun f =>
      f.name == "lk_sf_dec_expr_one" || f.name == "lk_sf_dec_exprs") rfl)
    (by t_kernel_rfl) lk_sf_dec_exprs_wf (by t_kernel_rfl) (by t_kernel_rfl)
    (fun _ _ _ _ _ h => h)
    (fun ⟨rt, c, tbl, ⟨⟩⟩ m Q ⟨ex, ne, olds, Q0, himp, hlen, hfit, hne, hlp⟩ =>
      wp_mono himp (fun _ _ _ _ h => h) _ m
        (lk_sf_dec_exprs_wp _ hOneMono hOne rt c tbl ex ne olds m Q0 _ hlen hfit (fun _ h =>
          h) hne hlp))

/-- Layer-1 specification for `lk_sf_dec_decl_one` on `LK_DECL_DEFN` (`tag = 1`). -/
@[expose] def sfDecDeclOneDefnSpec : Spec [i64, i64, i64] [i64] :=
  lkSfDecDeclOneDefnSpec sfCurU8Spec sfCurU32Spec
    (lkSfDecCvalOkSpec sfCurU32Spec sfDecIdxListEmptySpec lkIncSpec lkCvalMkSpec)
    (lkSfDecHintsSpec sfCurU8Spec sfCurU32Spec (fun _ _ _ _ => False))
    lkIncSpec lkDefnValMkSpec (lkWrap1Spec 1)

theorem sfCanonΓL1_has_dec_decl_one_defn (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_sf_dec_decl_one" sfDecDeclOneDefnSpec := by
  have hU8 := sfCanonΓL1_has_cur_u8 ro hnd
  have hU32 := sfCanonΓL1_has_cur_u32 ro hnd
  have hCv := sfCanonΓL1_has_dec_cval ro hnd
  have hHi := sfCanonΓL1_has_dec_hints ro hnd
  have hInc := sfCanonΓL1_has_inc ro hnd
  have hNil := sfCanonΓL1_has_list_nil ro hnd
  have hDvMk := sfCanonΓL1_has_defn_val_mk ro hnd
  have hDMk := sfCanonΓL1_has_decl_mk_defn ro hnd
  have hCvMkMono : SfSpecMono lkCvalMkSpec := fun _ _ _ _ _ _ h imp =>
    sf_lkMkCtorSpecCore_mono h imp
  have hCvMono := lkSfDecCvalOkSpec_mono sfCurU32Spec_mono sfDecIdxListEmptySpec_mono
    sf_lkIncSpec_mono hCvMkMono
  have hHiMono := lkSfDecHintsSpec_mono sfCurU8Spec_mono sfCurU32Spec_mono
    (fun _ _ _ _ _ _ h _ => False.elim h)
  have hDvMono : SfSpecMono lkDefnValMkSpec := fun _ _ _ _ _ _ h imp =>
    sf_lkMkCtorSpecCore_mono h imp
  have hDMono : SfSpecMono (lkWrap1Spec 1) := fun _ _ _ _ _ _ h imp =>
    sf_lkMkCtorSpecCore_mono h imp
  have hCoreCal : List.Sublist
      [c0_mheap_free, lk_inc, lk_dec, lk_nat_from_u64, lk_list_nil, lk_list_cons]
      lkCoreFullMod.fns := by
    have hMh : List.Sublist [c0_mheap_free] c0MultiHeapMod.fns :=
      list_sublist_of_filter_eq (fun f => f.name == "c0_mheap_free") rfl
    have hObj : List.Sublist [lk_inc, lk_dec] lkObj_fns :=
      list_sublist_of_filter_eq (fun f => f.name == "lk_inc" || f.name == "lk_dec") rfl
    have hMpz : List.Sublist [lk_nat_from_u64] lkMpz_fns :=
      list_sublist_of_filter_eq (fun f => f.name == "lk_nat_from_u64") rfl
    have hB : List.Sublist [c0_mheap_free, lk_inc, lk_dec, lk_nat_from_u64] lkMpzBridgeMod.fns := by
      dsimp only [lkMpzBridgeMod]
      exact (((hMh.trans (List.sublist_append_left _ lkMpzLimbPrims)).append hObj).append hMpz)
    have hLev : List.Sublist [lk_list_nil, lk_list_cons] lkLevel_fns :=
      list_sublist_of_filter_eq (fun f => f.name == "lk_list_nil" || f.name == "lk_list_cons") rfl
    dsimp only [lkCoreFullMod, lkExprEqMod, lkExprMod, lkLevelMod, lkNameMod]
    exact ((hB.trans (List.sublist_append_left _ _)).append hLev).trans
      ((List.sublist_append_left _ _).trans ((List.sublist_append_left _ _).trans
      ((List.sublist_append_left _ _).trans ((List.sublist_append_left _ _).trans
      ((List.sublist_append_left _ _).trans (List.sublist_append_left _ _))))))
  exact sfL1Dec_has
    (coreCallees := [c0_mheap_free, lk_inc, lk_dec, lk_nat_from_u64, lk_list_nil, lk_list_cons])
    (declCallees := [lk_ax_val_mk, lk_defn_val_mk, lk_thm_val_mk, lk_decl_mk_ax,
      lk_decl_mk_defn, lk_decl_mk_thm, lk_decl_quot, lk_decl_mk_induct])
    (decCallees := [lk_sf_cur_u8, lk_sf_cur_u32, lk_sf_cur_u64, lk_sf_free_obj_array,
      lk_sf_alloc_zero_u64s, lk_sf_dec_idx_list, lk_sf_dec_hints, lk_sf_dec_cval,
      lk_sf_dec_indtype])
    (f := lk_sf_dec_decl_one) ro hnd hCoreCal
    (list_sublist_of_filter_eq (fun f =>
      (["lk_ax_val_mk", "lk_defn_val_mk", "lk_thm_val_mk", "lk_decl_mk_ax",
        "lk_decl_mk_defn", "lk_decl_mk_thm", "lk_decl_quot",
          "lk_decl_mk_induct"] : List Sym).contains f.name) rfl)
    (list_sublist_of_filter_eq (fun f =>
      (["lk_sf_cur_u8", "lk_sf_cur_u32", "lk_sf_cur_u64", "lk_sf_free_obj_array",
        "lk_sf_alloc_zero_u64s", "lk_sf_dec_idx_list", "lk_sf_dec_hints",
        "lk_sf_dec_cval", "lk_sf_dec_indtype",
          "lk_sf_dec_decl_one"] : List Sym).contains f.name) rfl)
    (by t_kernel_rfl) lk_sf_dec_decl_one_wf (by t_kernel_rfl) (by t_kernel_rfl)
    (fun _ _ _ _ _ h => h)
    (fun xs m Q hs =>
      lk_sf_dec_decl_one_defn_wp _ sfCurU8Spec_mono sfCurU32Spec_mono hCvMono hHiMono
        sf_lkIncSpec_mono hDvMono hDMono hU8 hU32 hCv hHi hInc hNil hDvMk hDMk xs m Q _ hs)

/-! ## 3. General Valid-Stream `lk_sf_decode_file` WP & Layer-1 Lift -/

/-- Inductive CPS specification for the declaration-decoding loop in `lk_sf_decode_file`. -/
@[expose] def lkSfDecDeclsLoopSpec (S_declOne : Spec [i64, i64, i64] [i64])
    (rt c tbl decls : BitVec 64) : Nat → List (BitVec 64) → Mem 64 → (Mem 64 → Prop) → Prop
  | _, [], m, K => K m
  | idx, old :: rest, m, K =>
    sfCps S_declOne (rt, c, tbl, ()) (fun (d, ()) m1 =>
      d ≠ 0#64 ∧
      ∃ Rw, (cell64 (decls + BitVec.ofNat 64 (idx * 8)) old ⋆ Rw) m1 ∧
      ∀ m2, (cell64 (decls + BitVec.ofNat 64 (idx * 8)) d ⋆ Rw) m2 →
        lkSfDecDeclsLoopSpec S_declOne rt c tbl decls (idx + 1) rest m2 K) m

/-- Post-loop tail specification for `lk_sf_decode_file`: verifies `c->pos == c->len`, frees
`exprs`, `levels`, `names`, `st`, writes `*out_decls = decls` and `*out_n = nd`, and returns `0#32`.
-/
@[expose] def lkSfDecodeFilePostLoopSpec
    (S_free : Spec [i64, i64] []) (S_freeArr : Spec [i64, i64, i64] [])
    (rt inLen outDecls outN st nn nl ne nd names levels exprs decls : BitVec 64)
    (m16 : Mem 64) (Q : Post [i32]) : Prop :=
  ∃ (R16 : Mem 64 → Prop),
    (cell64 (st + 8#64) inLen ⋆ cell64 (st + 16#64) inLen ⋆
     cell (t := i32) (st + 24#64) 0#32 ⋆
     cell64 (st + 32#64) names ⋆ cell64 (st + 48#64) levels ⋆
     cell64 (st + 64#64) exprs ⋆ R16) m16 ∧
    sfCps S_freeArr (rt, exprs, ne, ()) (fun () m17 =>
      (∃ R17, (cell64 (st + 48#64) levels ⋆ R17) m17) ∧
      sfCps S_freeArr (rt, levels, nl, ()) (fun () m18 =>
        (∃ R18, (cell64 (st + 32#64) names ⋆ R18) m18) ∧
        sfCps S_freeArr (rt, names, nn, ()) (fun () m19 =>
          sfCps S_free (rt, st, ()) (fun () m20 =>
            ∃ (od' on' : BitVec 64) (R20 : Mem 64 → Prop),
              (cell64 outDecls od' ⋆ cell64 outN on' ⋆ R20) m20 ∧
              ∀ m21, (cell64 outDecls decls ⋆ cell64 outN nd ⋆ R20) m21 →
                Q (0#32, ()) m21) m19) m18) m17) m16

/-- Post-header allocation + section-decoding specification for `lk_sf_decode_file`. -/
@[expose] def lkSfDecodeFileAllocSpec
    (S_free : Spec [i64, i64] []) (S_allocZ : Spec [i64, i64] [i64])
    (S_freeArr : Spec [i64, i64, i64] [])
    (S_decNames : Spec [i64, i64, i64, i64] [i32])
    (S_decLevels : Spec [i64, i64, i64] [i32])
    (S_decExprs : Spec [i64, i64, i64] [i32])
    (S_decDeclOne : Spec [i64, i64, i64] [i64])
    (rt inLen outDecls outN st nn nl ne nd : BitVec 64)
    (m8 : Mem 64) (Q : Post [i32]) : Prop :=
  sfCps S_allocZ (rt, nn, ()) (fun (names, ()) m9 =>
    names ≠ 0#64 ∧
    ∃ (tn0 : BitVec 64) (R9 : Mem 64 → Prop),
      (cell64 (st + 32#64) tn0 ⋆ R9) m9 ∧
      ∀ m9b, (cell64 (st + 32#64) names ⋆ R9) m9b →
        sfCps S_allocZ (rt, nl, ()) (fun (levels, ()) m10 =>
          levels ≠ 0#64 ∧
          ∃ (tl0 : BitVec 64) (R10 : Mem 64 → Prop),
            (cell64 (st + 48#64) tl0 ⋆ R10) m10 ∧
            ∀ m10b, (cell64 (st + 48#64) levels ⋆ R10) m10b →
              sfCps S_allocZ (rt, ne, ()) (fun (exprs, ()) m11 =>
                exprs ≠ 0#64 ∧
                ∃ (te0 : BitVec 64) (R11 : Mem 64 → Prop),
                  (cell64 (st + 64#64) te0 ⋆ R11) m11 ∧
                  ∀ m11b, (cell64 (st + 64#64) exprs ⋆ R11) m11b →
                    sfCps S_allocZ (rt, nd, ()) (fun (decls, ()) m12 =>
                      decls ≠ 0#64 ∧
                      ∃ (R12 : Mem 64 → Prop),
                        (cell64 (st + 32#64) names ⋆ R12) m12 ∧
                        sfCps S_decNames (rt, st, names, nn, ()) (fun (ok1, ()) m13 =>
                          ok1 ≠ 0#32 ∧
                          sfCps S_decLevels (rt, st, st + 32#64, ()) (fun (ok2, ()) m14 =>
                            ok2 ≠ 0#32 ∧
                            sfCps S_decExprs (rt, st, st + 32#64, ()) (fun (ok3, ()) m15 =>
                              ok3 ≠ 0#32 ∧
                              ∃ olds : List (BitVec 64),
                                olds.length = nd.toNat ∧
                                lkSfDecDeclsLoopSpec S_decDeclOne rt st (st + 32#64) decls 0 olds
                                  m15
                                  (fun m16 =>
                                    lkSfDecodeFilePostLoopSpec S_free S_freeArr
                                      rt inLen outDecls outN st nn nl ne nd names levels exprs
                                        decls m16 Q))
                            m14) m13) m12) m11b) m10b) m9b) m8

/-- General valid-stream (`0 < n_names, n_levels, n_exprs, n_decls ≤ 65536`) CPS contract for
`lk_sf_decode_file`, returning `0#32` with `*out_decls = decls` and `*out_n = n_decls`. -/
@[expose] def lkSfDecodeFileOkSpec
    (S_mal : Spec [i64, i64] [i64]) (S_free : Spec [i64, i64] [])
    (S_u32 : Spec [i64] [i32]) (S_allocZ : Spec [i64, i64] [i64])
    (S_freeArr : Spec [i64, i64, i64] [])
    (S_decNames : Spec [i64, i64, i64, i64] [i32])
    (S_decLevels : Spec [i64, i64, i64] [i32])
    (S_decExprs : Spec [i64, i64, i64] [i32])
    (S_decDeclOne : Spec [i64, i64, i64] [i64]) :
    Spec [i64, i64, i64, i64, i64] [i32] :=
  fun (rt, inPtr, inLen, outDecls, outN, ()) m Q _ =>
    rt ≠ 0#64 ∧ inPtr ≠ 0#64 ∧ outDecls ≠ 0#64 ∧ outN ≠ 0#64 ∧
    inLen.ult 20#64 = false ∧
    ∃ (oldD oldN : BitVec 64) (Ro : Mem 64 → Prop),
      (cell64 outDecls oldD ⋆ cell64 outN oldN ⋆ Ro) m ∧
      ∀ m0, (cell64 outDecls 0#64 ⋆ cell64 outN 0#64 ⋆ Ro) m0 →
        sfCps S_mal (rt, 80#64, ()) (fun (st, ()) m1 =>
          st ≠ 0#64 ∧
          ∃ (c0 c1 c2 : BitVec 64) (ce cp : BitVec 32)
            (t0 t1 t2 t3 t4 t5 : BitVec 64) (Rst : Mem 64 → Prop),
            (sfCursorMem st c0 c1 c2 ce cp ⋆ lkSfDecTablesMem (st + 32#64) t0 t1 t2 t3 t4 t5 ⋆
              Rst) m1 ∧
            ∀ m2,
              (sfCursorMem st inPtr inLen 0#64 0#32 0#32 ⋆
               lkSfDecTablesMem (st + 32#64) 0#64 0#64 0#64 0#64 0#64 0#64 ⋆ Rst) m2 →
              sfCps S_u32 (st, ()) (fun (magic, ()) m3 =>
                sfCps S_u32 (st, ()) (fun (nn32, ()) m4 =>
                  sfCps S_u32 (st, ()) (fun (nl32, ()) m5 =>
                    sfCps S_u32 (st, ()) (fun (ne32, ()) m6 =>
                      sfCps S_u32 (st, ()) (fun (nd32, ()) m7 =>
                        let nn := nn32.setWidth 64
                        let nl := nl32.setWidth 64
                        let ne := ne32.setWidth 64
                        let nd := nd32.setWidth 64
                        magic = 0x46534b4c#32 ∧
                        0 < nn.toNat ∧ nn.toNat ≤ 65536 ∧
                        0 < nl.toNat ∧ nl.toNat ≤ 65536 ∧
                        0 < ne.toNat ∧ ne.toNat ≤ 65536 ∧
                        0 < nd.toNat ∧ nd.toNat ≤ 65536 ∧
                        ∃ (t1' t3' t5' : BitVec 64) (Rh : Mem 64 → Prop),
                          (cell (t := i32) (st + 24#64) 0#32 ⋆
                           cell64 (st + 40#64) t1' ⋆ cell64 (st + 56#64) t3' ⋆
                           cell64 (st + 72#64) t5' ⋆ Rh) m7 ∧
                          ∀ m8,
                            (cell (t := i32) (st + 24#64) 0#32 ⋆
                             cell64 (st + 40#64) nn ⋆ cell64 (st + 56#64) nl ⋆
                             cell64 (st + 72#64) ne ⋆ Rh) m8 →
                            lkSfDecodeFileAllocSpec S_free S_allocZ S_freeArr
                              S_decNames S_decLevels S_decExprs S_decDeclOne
                              rt inLen outDecls outN st nn nl ne nd m8 Q)
                      m6) m5) m4) m3) m2) m0

private theorem bv64_ult_le65536 {x : BitVec 64} (hpos : 0 < x.toNat) (hle : x.toNat ≤ 65536) :
    (0#64 : BitVec 64).ult x = true ∧ (65536#64 : BitVec 64).ult x = false := by
  refine ⟨?_, ?_⟩
  · unfold BitVec.ult; change decide (0 < x.toNat) = true; exact decide_eq_true hpos
  · unfold BitVec.ult; change decide (65536 < x.toNat) = false
    exact decide_eq_false (by omega)

private theorem sf_le_32_64 : 32 ≤ 64 := by decide

private theorem lkSfDecodeFileAllocSpec_unfold
    {S_free : Spec [i64, i64] []} {S_allocZ : Spec [i64, i64] [i64]}
    {S_freeArr : Spec [i64, i64, i64] []}
    {S_decNames : Spec [i64, i64, i64, i64] [i32]}
    {S_decLevels : Spec [i64, i64, i64] [i32]}
    {S_decExprs : Spec [i64, i64, i64] [i32]}
    {S_decDeclOne : Spec [i64, i64, i64] [i64]}
    {rt inLen outDecls outN st nn nl ne nd : BitVec 64} {m8 : Mem 64} {Q : Post [i32]}
    (h : lkSfDecodeFileAllocSpec S_free S_allocZ S_freeArr
      S_decNames S_decLevels S_decExprs S_decDeclOne
      rt inLen outDecls outN st nn nl ne nd m8 Q) :
    sfCps S_allocZ (rt, nn, ()) (fun (names, ()) m9 =>
      names ≠ 0#64 ∧
      ∃ (tn0 : BitVec 64) (R9 : Mem 64 → Prop),
        (cell64 (st + 32#64) tn0 ⋆ R9) m9 ∧
        ∀ m9b, (cell64 (st + 32#64) names ⋆ R9) m9b →
          sfCps S_allocZ (rt, nl, ()) (fun (levels, ()) m10 =>
            levels ≠ 0#64 ∧
            ∃ (tl0 : BitVec 64) (R10 : Mem 64 → Prop),
              (cell64 (st + 48#64) tl0 ⋆ R10) m10 ∧
              ∀ m10b, (cell64 (st + 48#64) levels ⋆ R10) m10b →
                sfCps S_allocZ (rt, ne, ()) (fun (exprs, ()) m11 =>
                  exprs ≠ 0#64 ∧
                  ∃ (te0 : BitVec 64) (R11 : Mem 64 → Prop),
                    (cell64 (st + 64#64) te0 ⋆ R11) m11 ∧
                    ∀ m11b, (cell64 (st + 64#64) exprs ⋆ R11) m11b →
                      sfCps S_allocZ (rt, nd, ()) (fun (decls, ()) m12 =>
                        decls ≠ 0#64 ∧
                        ∃ (R12 : Mem 64 → Prop),
                          (cell64 (st + 32#64) names ⋆ R12) m12 ∧
                          sfCps S_decNames (rt, st, names, nn, ()) (fun (ok1, ()) m13 =>
                            ok1 ≠ 0#32 ∧
                            sfCps S_decLevels (rt, st, st + 32#64, ()) (fun (ok2, ()) m14 =>
                              ok2 ≠ 0#32 ∧
                              sfCps S_decExprs (rt, st, st + 32#64, ()) (fun (ok3, ()) m15 =>
                                ok3 ≠ 0#32 ∧
                                ∃ olds : List (BitVec 64),
                                  olds.length = nd.toNat ∧
                                  lkSfDecDeclsLoopSpec S_decDeclOne rt st (st + 32#64) decls 0 olds
                                    m15
                                    (fun m16 =>
                                      lkSfDecodeFilePostLoopSpec S_free S_freeArr
                                        rt inLen outDecls outN st nn nl ne nd names levels exprs
                                          decls m16 Q))
                              m14) m13) m12) m11b) m10b) m9b) m8 := h

attribute [local irreducible] lkSfDecodeFilePostLoopSpec lkSfDecodeFileAllocSpec

theorem lk_sf_decode_file_ok_wp (Γ : Env)
    {S_mal : Spec [i64, i64] [i64]} {S_free : Spec [i64, i64] []}
    {S_u32 : Spec [i64] [i32]} {S_allocZ : Spec [i64, i64] [i64]}
    {S_freeArr : Spec [i64, i64, i64] []}
    {S_decNames : Spec [i64, i64, i64, i64] [i32]}
    {S_decLevels : Spec [i64, i64, i64] [i32]}
    {S_decExprs : Spec [i64, i64, i64] [i32]}
    {S_decDeclOne : Spec [i64, i64, i64] [i64]}
    (hMa : SfSpecMono S_mal) (hFr : SfSpecMono S_free) (h32 : SfSpecMono S_u32)
    (hAl : SfSpecMono S_allocZ) (hFA : SfSpecMono S_freeArr)
    (hDN : SfSpecMono S_decNames) (hDL : SfSpecMono S_decLevels)
    (hDE : SfSpecMono S_decExprs) (hDD : SfSpecMono S_decDeclOne)
    (hMal : Γ.Has "c0_mheap_malloc" S_mal) (hFree : Γ.Has "c0_mheap_free" S_free)
    (hU32 : Γ.Has "lk_sf_cur_u32" S_u32) (hAllocZ : Γ.Has "lk_sf_alloc_zero_u64s" S_allocZ)
    (hFreeArr : Γ.Has "lk_sf_free_obj_array" S_freeArr)
    (hDecNames : Γ.Has "lk_sf_dec_names" S_decNames)
    (hDecLevels : Γ.Has "lk_sf_dec_levels" S_decLevels)
    (hDecExprs : Γ.Has "lk_sf_dec_exprs" S_decExprs)
    (hDecDeclOne : Γ.Has "lk_sf_dec_decl_one" S_decDeclOne) :
    ∀ xs m Q X,
      lkSfDecodeFileOkSpec S_mal S_free S_u32 S_allocZ S_freeArr
        S_decNames S_decLevels S_decExprs S_decDeclOne xs m Q X →
      Func.wp Γ lk_sf_decode_file.body xs m Q X := by
  dsimp [lk_sf_decode_file]
  rintro ⟨rt, inPtr, inLen, outDecls, outN, ⟨⟩⟩ m Q X
    ⟨hrt, hin, hod, hon, hlenGe, oldD, oldN, Ro, hm, hk0⟩
  unfold Func.wp lk_sf_decode_file_body
  sym => fsteps_nogrp; ftactic =>
    rintro ⟨_Ja, ⟨⟩⟩ ⟨hJa, _⟩; dsimp only [Blocks.get] at hJa
    sym => fsteps_nogrp; ftactic =>
      clear hJa
      rintro ⟨_Jb, ⟨⟩⟩ ⟨hJb, _⟩; dsimp only [Blocks.get] at hJb
      sym => fsteps_nogrp; ftactic =>
        clear hJb
        refine sf_wp_call_m hMal hMa (hk0 _ (by framecalc))
          fun ⟨st, ⟨⟩⟩ m1 ⟨hst, c0, c1, c2, ce, cp, t0, t1, t2, t3, t4, t5, Rst, hm1, hk2⟩ => ?_
        clear hk0 hm; unfold sfCursorMem lkSfDecTablesMem at hm1
        sym => fsteps_nogrp; ftactic =>
          refine sf_wp_call_m hU32 h32 (hk2 _ (by unfold sfCursorMem lkSfDecTablesMem; framecalc))
            fun ⟨magic, ⟨⟩⟩ m3 h3 => ?_
          clear hk2 hm1
          refine sf_wp_call_m hU32 h32 h3 fun ⟨nn32, ⟨⟩⟩ m4 h4 => ?_
          apply FC.Head.head_wp_zext rfl sf_le_32_64; dsimp only [Arg.val]
          refine sf_wp_call_m hU32 h32 h4 fun ⟨nl32, ⟨⟩⟩ m5 h5 => ?_
          apply FC.Head.head_wp_zext rfl sf_le_32_64; dsimp only [Arg.val]
          refine sf_wp_call_m hU32 h32 h5 fun ⟨ne32, ⟨⟩⟩ m6 h6 => ?_
          apply FC.Head.head_wp_zext rfl sf_le_32_64; dsimp only [Arg.val]
          refine sf_wp_call_m hU32 h32 h6 fun ⟨nd32, ⟨⟩⟩ m7
            ⟨hmag, hnnP, hnnLe, hnlP, hnlLe, hneP, hneLe, hndP, hndLe,
             t1', t3', t5', Rh, hm7, hk8⟩ => ?_
          apply FC.Head.head_wp_zext rfl sf_le_32_64; dsimp only [Arg.val]
          subst hmag
          obtain ⟨hnnGt0, hnnUltF⟩ := bv64_ult_le65536 hnnP hnnLe
          obtain ⟨hnlGt0, hnlUltF⟩ := bv64_ult_le65536 hnlP hnlLe
          obtain ⟨hneGt0, hneUltF⟩ := bv64_ult_le65536 hneP hneLe
          obtain ⟨hndGt0, hndUltF⟩ := bv64_ult_le65536 hndP hndLe
          sym => fsteps_nogrp; ftactic =>
            rintro ⟨_Jerr, ⟨⟩⟩ ⟨_, _⟩
            sym => fsteps_nogrp; ftactic =>
              rintro ⟨_Jn, ⟨⟩⟩ ⟨hJn, _⟩; dsimp only [Blocks.get] at hJn
              sym => fsteps_nogrp; ftactic =>
                refine sf_wp_call_m hAllocZ hAl (lkSfDecodeFileAllocSpec_unfold (hk8 _ (by
                  framecalc)))
                  fun ⟨names, ⟨⟩⟩ m9 ⟨hnames, tn0, R9, hm9, hk9b⟩ => ?_
                clear hk8 hm7
                sym => fsteps_nogrp; ftactic =>
                  clear hJn
                  rintro ⟨_Jl, ⟨⟩⟩ ⟨hJl, _⟩; dsimp only [Blocks.get] at hJl
                  sym => fsteps_nogrp; ftactic =>
                    refine sf_wp_call_m hAllocZ hAl (hk9b _ (by framecalc))
                      fun ⟨levels, ⟨⟩⟩ m10 ⟨hlevels, tl0, R10, hm10, hk10b⟩ => ?_
                    clear hk9b hm9
                    sym => fsteps_nogrp; ftactic =>
                      clear hJl
                      rintro ⟨_Je, ⟨⟩⟩ ⟨hJe, _⟩; dsimp only [Blocks.get] at hJe
                      sym => fsteps_nogrp; ftactic =>
                        refine sf_wp_call_m hAllocZ hAl (hk10b _ (by framecalc))
                          fun ⟨exprs, ⟨⟩⟩ m11 ⟨hexprs, te0, R11, hm11, hk11b⟩ => ?_
                        clear hk10b hm10
                        sym => fsteps_nogrp; ftactic =>
                          clear hJe
                          rintro ⟨_Jd, ⟨⟩⟩ ⟨hJd, _⟩; dsimp only [Blocks.get] at hJd
                          sym => fsteps_nogrp; ftactic =>
                            refine sf_wp_call_m hAllocZ hAl (hk11b _ (by framecalc))
                              fun ⟨decls, ⟨⟩⟩ m12 ⟨hdecls, R12, hm12, h12⟩ => ?_
                            clear hk11b hm11
                            sym => fsteps_nogrp; ftactic =>
                              clear hJd hm12
                              refine sf_wp_call_m hDecNames hDN h12
                                fun ⟨ok1, ⟨⟩⟩ m13 ⟨hok1, h13⟩ => ?_
                              sym => fsteps_nogrp; ftactic =>
                                rintro ⟨_Jok1, ⟨⟩⟩ ⟨hJok1, _⟩
                                dsimp only [Blocks.get] at hJok1
                                sym => fsteps_nogrp; ftactic =>
                                  refine sf_wp_call_m hDecLevels hDL h13
                                    fun ⟨ok2, ⟨⟩⟩ m14 ⟨hok2, h14⟩ => ?_
                                  sym => fsteps_nogrp; ftactic =>
                                    clear hJok1
                                    rintro ⟨_Jok2, ⟨⟩⟩ ⟨hJok2, _⟩
                                    dsimp only [Blocks.get] at hJok2
                                    sym => fsteps_nogrp; ftactic =>
                                      refine sf_wp_call_m hDecExprs hDE h14
                                        fun ⟨ok3, ⟨⟩⟩ m15 ⟨hok3, olds, hOldLen, hLoop⟩ => ?_
                                      sym => fsteps_nogrp; ftactic =>
                                        clear hJok2
                                        rintro ⟨_Jloop, ⟨⟩⟩ ⟨hJloop, _⟩
                                        dsimp only [Blocks.get] at hJloop
                                        have hExit : ∀ (okF : BitVec 32) (diF : BitVec 64) (m16 :
                                          Mem 64),
                                            okF ≠ 0#32 →
                                            lkSfDecodeFilePostLoopSpec S_free S_freeArr
                                              rt inLen outDecls outN st
                                              (nn32.setWidth 64) (nl32.setWidth 64)
                                              (ne32.setWidth 64) (nd32.setWidth 64)
                                              names levels exprs decls m16 Q →
                                            _Jloop (okF, diF, ()) m16 := by
                                          intro okF diF m16 hokF hpost
                                          unfold lkSfDecodeFilePostLoopSpec at hpost
                                          rcases hpost with ⟨R16, hm16, hfa1⟩
                                          apply hJloop; clear hJloop
                                          sym => fsteps_nogrp; ftactic =>
                                            rintro ⟨_Jpos, ⟨⟩⟩ ⟨hJpos, _⟩
                                            dsimp only [Blocks.get] at hJpos
                                            sym => fsteps_nogrp; ftactic =>
                                              clear hJpos hm16
                                              refine sf_wp_call_m hFreeArr hFA hfa1
                                                fun () m17 ⟨⟨R17, hm17⟩, hfa2⟩ => ?_
                                              sym => fsteps_nogrp; ftactic =>
                                                clear hm17
                                                refine sf_wp_call_m hFreeArr hFA hfa2
                                                  fun () m18 ⟨⟨R18, hm18⟩, hfa3⟩ => ?_
                                                sym => fsteps_nogrp; ftactic =>
                                                  clear hm18
                                                  refine sf_wp_call_m hFreeArr hFA hfa3
                                                    fun () m19 hfr => ?_
                                                  sym => fsteps_nogrp; ftactic =>
                                                    refine sf_wp_call_m hFree hFr hfr
                                                      fun () m20 ⟨od', on', R20, hm20, hk21⟩ => ?_
                                                    sym => fsteps_nogrp; tactic => framecalc
                                        clear hJloop
                                        dsimp only
                                        refine wp_while_record_mem (ts := [i64]) (α := BitVec 64)
                                          (fun di => (di, ()))
                                          (fun di => (nd32.setWidth 64).toNat - di.toNat)
                                          (fun di ml => di.toNat ≤ (nd32.setWidth 64).toNat ∧
                                            lkSfDecDeclsLoopSpec S_decDeclOne rt st (st + 32#64)
                                              decls
                                              di.toNat (olds.drop di.toNat) ml
                                              (fun m16 => ∀ diF, _Jloop (ok3, diF, ()) m16))
                                          (fun _L hL => by
                                            dsimp only [wp, vals, Arg.val]
                                            refine hL 0#64 m15 ⟨Nat.zero_le _, ?_⟩
                                            simpa using (by
                                              have hM : ∀ (idx : Nat) (ds : List (BitVec 64)) (mx :
                                                Mem 64)
                                                  (K1 K2 : Mem 64 → Prop),
                                                  (∀ mz, K1 mz → K2 mz) →
                                                  lkSfDecDeclsLoopSpec S_decDeclOne rt st (st +
                                                    32#64) decls idx ds mx K1 →
                                                  lkSfDecDeclsLoopSpec S_decDeclOne rt st (st +
                                                    32#64) decls idx ds mx K2 := by
                                                intro idx ds; induction ds generalizing idx with
                                                | nil => intro mx K1 K2 hi h; exact hi mx h
                                                | cons o rs ihD =>
                                                  intro mx K1 K2 hi h
                                                  exact sfCps_mono hDD h fun ⟨d, ⟨⟩⟩ my ⟨hd, Rw,
                                                    hmw, hk⟩ =>
                                                    ⟨hd, Rw, hmw,
                                                      fun mz hmz =>
                                                        ihD (idx + 1) mz K1 K2 hi (hk mz hmz)⟩
                                              exact hM 0 olds m15 _ _ (fun m16 hm16 diF =>
                                                hExit ok3 diF m16 hok3 hm16) hLoop))
                                          fun _L di ml ⟨hdiLe, hcur⟩ ih => ?_
                                        dsimp only [Blocks.get] at hdiLe hcur ⊢
                                        by_cases hdilt : di.toNat < (nd32.setWidth 64).toNat
                                        · have hult : di.ult (nd32.setWidth 64) = true := by
                                            unfold BitVec.ult
                                            change decide (di.toNat < (nd32.setWidth 64).toNat) =
                                              true
                                            exact decide_eq_true hdilt
                                          have hdiO : di.toNat < olds.length := by omega
                                          have hdrop : olds.drop di.toNat =
                                            olds[di.toNat] :: olds.drop (di.toNat + 1) :=
                                            List.drop_eq_getElem_cons hdiO
                                          rw [hdrop] at hcur
                                          dsimp only [lkSfDecDeclsLoopSpec] at hcur
                                          have hdi1 : (di + 1#64).toNat = di.toNat + 1 := by
                                            rw [BitVec.toNat_add,
                                              show (1#64 : BitVec 64).toNat = 1 from rfl,
                                              Nat.mod_eq_of_lt (by omega)]
                                          have hm8 : di * 8#64 = BitVec.ofNat 64 (di.toNat * 8) :=
                                            sfBv64MulEq di 8 (by decide) (by omega)
                                          have hNext : ∃ _ : Unit, ∀ y ml',
                                              (nd32.setWidth 64).toNat - y.toNat <
                                                (nd32.setWidth 64).toNat - di.toNat →
                                              (y.toNat ≤ (nd32.setWidth 64).toNat ∧
                                                lkSfDecDeclsLoopSpec S_decDeclOne rt st (st +
                                                  32#64) decls
                                                  y.toNat (olds.drop y.toNat) ml'
                                                  (fun m16 => ∀ diF, _Jloop (ok3, diF, ()) m16)) →
                                              _L (y, ()) ml' := ⟨(), ih⟩
                                          clear ih
                                          sym => fsteps_nogrp; ftactic =>
                                            refine sf_wp_call_m hDecDeclOne hDD hcur
                                              fun ⟨d, ⟨⟩⟩ m1' ⟨hd, Rw, hmw, hk2'⟩ => ?_
                                            rw [← hm8] at hmw
                                            sym => fsteps_nogrp; ftactic =>
                                              rcases hNext with ⟨_, hNext⟩
                                              exact hNext (di + 1#64) _ (by rw [hdi1]; omega)
                                                ⟨by rw [hdi1]; omega,
                                                  by
                                                    rw [hdi1]
                                                    exact hk2' _ (by rw [← hm8]; framecalc)⟩
                                        · have hult : di.ult (nd32.setWidth 64) = false := by
                                            unfold BitVec.ult
                                            change decide (di.toNat < (nd32.setWidth 64).toNat) =
                                              false
                                            exact decide_eq_false hdilt
                                          have hnil : olds.drop di.toNat = [] :=
                                            List.drop_eq_nil_of_le (by omega)
                                          rw [hnil] at hcur
                                          dsimp only [lkSfDecDeclsLoopSpec] at hcur; clear ih
                                          have hj := hcur di
                                          apply FC.Head.head_wp_cmp_ne rfl rfl
                                          refine ⟨fun _ => ?_,
                                            fun _ => FC.Head.head_wp_jump rfl rfl hj⟩
                                          apply FC.Head.head_wp_cmp_ult rfl rfl
                                          exact ⟨fun ht => absurd (ht.symm.trans hult) (by decide),
                                            fun _ => FC.Head.head_wp_jump rfl rfl hj⟩

private theorem sf_c0MheapMallocSpec_mono : SfSpecMono c0MheapMallocSpec :=
  fun _ _ _ _ _ _ ⟨regs, live, Rm, hm, hk⟩ imp =>
    ⟨regs, live, Rm, hm, fun p m' hp => imp _ _ (hk p m' hp)⟩

private theorem sf_c0MheapFreeSpec_mono : SfSpecMono c0MheapFreeSpec :=
  fun ⟨mh, p, ⟨⟩⟩ _ _ _ _ _ ⟨regs, live, Rm, hb⟩ imp => by
    refine ⟨regs, live, Rm, ?_⟩
    by_cases hp : p = 0#64
    · rw [ite_eq_left hp] at hb ⊢; exact ⟨hb.1, fun m' hm' => imp _ _ (hb.2 m' hm')⟩
    · rw [ite_eq_right hp] at hb ⊢
      rcases hb with ⟨cap, hl, hm, hk⟩
      exact ⟨cap, hl, hm, fun r' m' hg hm' => imp _ _ (hk r' m' hg hm')⟩

private theorem sf_decNamesLoop_mono :
    ∀ rt c names idx ds mx Q1 Q2, (∀ r mz, Q1 r mz → Q2 r mz) →
      lkSfDecNamesLoopSpec sfCurU8Spec sfCurU32Spec
        (lkSfDecStringSpec sfCurU32Spec lkAllocStringRegionSpec)
        lkIncSpec sfNameMkStrSpec rt c names idx ds mx Q1 →
      lkSfDecNamesLoopSpec sfCurU8Spec sfCurU32Spec
        (lkSfDecStringSpec sfCurU32Spec lkAllocStringRegionSpec)
        lkIncSpec sfNameMkStrSpec rt c names idx ds mx Q2 := by
  intro rt c names idx ds; induction ds generalizing idx with
  | nil => intro mx Q1 Q2 hi h; exact hi _ mx h
  | cons old rest ih =>
    intro mx Q1 Q2 hi h
    refine sfCps_mono sfCurU8Spec_mono h fun ⟨tag, ⟨⟩⟩ m1 ⟨h1, hbr⟩ => ⟨h1, ?_⟩
    by_cases ht0 : tag = 0#32
    · rw [ite_eq_left ht0] at hbr ⊢
      rcases hbr with ⟨Rw, hmw, hk⟩
      exact ⟨Rw, hmw, fun m2 hm2 => ih (idx + 1) m2 Q1 Q2 hi (hk m2 hm2)⟩
    · rw [ite_eq_right ht0] at hbr ⊢
      refine ⟨hbr.1, sfCps_mono sfCurU32Spec_mono hbr.2 fun ⟨pre32, ⟨⟩⟩ m2 ⟨h2a, h2b, h2c⟩ =>
        ⟨h2a, h2b, sfCps_mono sf_lkDecStringSpec_mono h2c fun ⟨s, ⟨⟩⟩ m3 ⟨hs, pNm, R3, hm3, h3⟩ =>
          ⟨hs, pNm, R3, hm3, sfCps_mono sf_lkIncSpec_mono h3 fun () m4 ⟨h4a, h4b⟩ =>
            ⟨h4a, sfCps_mono sfNameMkStrSpec_mono h4b fun ⟨nm, ⟨⟩⟩ m5 ⟨hnm, Rw, hmw, hk6⟩ =>
              ⟨hnm, Rw, hmw, fun m6 hm6 => ih (idx + 1) m6 Q1 Q2 hi (hk6 m6 hm6)⟩⟩⟩⟩⟩

private theorem sf_lkSfFreeObjArraySpec_mono :
    SfSpecMono (lkSfFreeObjArraySpec lkDecCoreSpec c0MheapFreeSpec) :=
  lkSfFreeObjArraySpec_mono sf_lkDecCoreSpec_mono sf_c0MheapFreeSpec_mono

private theorem sf_lkSfAllocZeroU64sSpec_mono :
    SfSpecMono (lkSfAllocZeroU64sSpec c0MheapMallocSpec) := by
  rintro ⟨rt, cnt, ⟨⟩⟩ m Q1 Q2 _ _ h imp
  dsimp only [lkSfAllocZeroU64sSpec] at h ⊢
  by_cases hc : cnt = 0#64
  · rw [ite_eq_left hc] at h ⊢; exact imp _ _ h
  · rw [ite_eq_right hc] at h ⊢
    refine sfCps_mono sf_c0MheapMallocSpec_mono h fun ⟨raw, ⟨⟩⟩ m1 h1 => ?_
    dsimp only at h1 ⊢
    by_cases hr : raw = 0#64
    · rw [ite_eq_left hr] at h1 ⊢; exact imp _ _ h1
    · rw [ite_eq_right hr] at h1 ⊢
      rcases h1 with ⟨olds, R, hl, hf, hm1, hk2⟩
      exact ⟨olds, R, hl, hf, hm1, fun m2 hm2 => imp _ _ (hk2 m2 hm2)⟩

/-- Layer-1 valid-stream `lk_sf_decode_file` capability for `.sort`-expr `LK_DECL_DEFN` streams
(discharging BOTH `sfStreamDefP0` and `sfStreamBadSort`!). -/
@[expose] def sfDecodeFileOkDefnSpec : Spec [i64, i64, i64, i64, i64] [i32] :=
  lkSfDecodeFileOkSpec c0MheapMallocSpec c0MheapFreeSpec sfCurU32Spec
    (lkSfAllocZeroU64sSpec c0MheapMallocSpec)
    (lkSfFreeObjArraySpec lkDecCoreSpec c0MheapFreeSpec)
    sfDecNamesSpec sfDecLevelsSpec sfDecExprsSortSpec sfDecDeclOneDefnSpec

theorem sfCanonΓL1_has_decode_file_ok_defn (ro : RoState)
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) :
    (sfCanonΓL1 lkSfRtLiveMod ro).Has "lk_sf_decode_file" sfDecodeFileOkDefnSpec := by
  have hMal := sfCanonΓL1_has_mheap_malloc ro hnd
  have hFr := sfCanonΓL1_has_mheap_free ro hnd
  have hU32 := sfCanonΓL1_has_cur_u32 ro hnd
  have hAlZ := sfCanonΓL1_has_alloc_zero_u64s ro hnd
  have hFA := sfCanonΓL1_has_free_obj_array ro hnd
  have hDN := sfCanonΓL1_has_dec_names ro hnd
  have hDL := sfCanonΓL1_has_dec_levels ro hnd
  have hDE := sfCanonΓL1_has_dec_exprs_sort ro hnd
  have hDD := sfCanonΓL1_has_dec_decl_one_defn ro hnd
  have hDNMono : SfSpecMono sfDecNamesSpec := by
    rintro ⟨rt, c, names, nn, ⟨⟩⟩ m Q1 Q2 _ _ ⟨olds, hl, hf, hlp⟩ imp
    exact ⟨olds, hl, hf, sf_decNamesLoop_mono rt c names 0 olds m Q1 Q2 imp hlp⟩
  have hDLMono : SfSpecMono sfDecLevelsSpec := by
    rintro ⟨rt, c, tbl, ⟨⟩⟩ m Q1 Q2 _ _ ⟨lvs, nl, olds, Q0, himp, hl, hf, hnl, hlp⟩ imp
    exact ⟨lvs, nl, olds, Q0, fun r m' h0 => imp r m' (himp r m' h0), hl, hf, hnl, hlp⟩
  have hDEMono : SfSpecMono sfDecExprsSortSpec := by
    rintro ⟨rt, c, tbl, ⟨⟩⟩ m Q1 Q2 _ _ ⟨ex, ne, olds, Q0, himp, hl, hf, hne, hlp⟩ imp
    exact ⟨ex, ne, olds, Q0, fun r m' h0 => imp r m' (himp r m' h0), hl, hf, hne, hlp⟩
  have hCvMkMono : SfSpecMono lkCvalMkSpec := fun _ _ _ _ _ _ h imp =>
    sf_lkMkCtorSpecCore_mono h imp
  have hDvMkMono : SfSpecMono lkDefnValMkSpec := fun _ _ _ _ _ _ h imp =>
    sf_lkMkCtorSpecCore_mono h imp
  have hDMkMono : SfSpecMono (lkWrap1Spec 1) := fun _ _ _ _ _ _ h imp =>
    sf_lkMkCtorSpecCore_mono h imp
  have hDDMono : SfSpecMono sfDecDeclOneDefnSpec :=
    lkSfDecDeclOneDefnSpec_mono sfCurU8Spec_mono sfCurU32Spec_mono
      (lkSfDecCvalOkSpec_mono sfCurU32Spec_mono sfDecIdxListEmptySpec_mono sf_lkIncSpec_mono
        hCvMkMono)
      (lkSfDecHintsSpec_mono sfCurU8Spec_mono sfCurU32Spec_mono (fun _ _ _ _ _ _ h _ =>
        False.elim h))
      sf_lkIncSpec_mono hDvMkMono hDMkMono
  exact sfL1Dec_has
    (coreCallees := [c0_mheap_malloc, c0_mheap_free])
    (declCallees := [])
    (decCallees := [lk_sf_cur_u32, lk_sf_free_obj_array, lk_sf_alloc_zero_u64s,
      lk_sf_dec_names, lk_sf_dec_levels, lk_sf_dec_exprs, lk_sf_dec_decl_one])
    (f := lk_sf_decode_file) ro hnd
    (lkCoreMhPart_sublist_core
      (list_sublist_of_filter_eq (fun f =>
        f.name == "c0_mheap_malloc" || f.name == "c0_mheap_free") rfl))
    (List.nil_sublist _)
    (list_sublist_of_filter_eq (fun f =>
      (["lk_sf_cur_u32", "lk_sf_free_obj_array", "lk_sf_alloc_zero_u64s",
        "lk_sf_dec_names", "lk_sf_dec_levels", "lk_sf_dec_exprs",
        "lk_sf_dec_decl_one", "lk_sf_decode_file"] : List Sym).contains f.name) rfl)
    (by t_kernel_rfl) lk_sf_decode_file_wf (by t_kernel_rfl) (by t_kernel_rfl)
    (fun _ _ _ _ _ h => h)
    (fun xs m Q hs =>
      lk_sf_decode_file_ok_wp _ sf_c0MheapMallocSpec_mono sf_c0MheapFreeSpec_mono
        sfCurU32Spec_mono sf_lkSfAllocZeroU64sSpec_mono sf_lkSfFreeObjArraySpec_mono
        hDNMono hDLMono hDEMono hDDMono
        hMal hFr hU32 hAlZ hFA hDN hDL hDE hDD xs m Q _ hs)

end

private theorem lkSfFullWpL1Decode_std3_bundle : True := by
  let _ := @sf_hash_str_bytes_wp
  let _ := @sf_string_hash_wp
  let _ := @sf_name_mk_str_wp
  let _ := @sfCanonΓL1_has_hash_str_bytes
  let _ := @sfCanonΓL1_has_string_hash
  let _ := @sfCanonΓL1_has_name_mk_str
  let _ := @sfCanonΓL1_has_rh_abbrev
  let _ := @sfCanonΓL1_has_cur_u8
  let _ := @sfCanonΓL1_has_free_obj_array
  let _ := @sfCanonΓL1_has_alloc_zero_u64s
  let _ := @sfCanonΓL1_has_free_mode_v_spec_zeros
  let _ := @sfCanonΓL1_has_dec_hints
  let _ := @sfCanonΓL1_has_dec_string
  let _ := @sfCanonΓL1_has_dec_idx_list_empty
  let _ := @sfCanonΓL1_has_dec_cval
  let _ := @sfCanonΓL1_has_dec_expr_one_sort
  let _ := @sfCanonΓL1_has_dec_names
  let _ := @sfCanonΓL1_has_dec_levels
  let _ := @sfCanonΓL1_has_dec_exprs_sort
  let _ := @sfCanonΓL1_has_dec_decl_one_defn
  let _ := @lk_sf_decode_file_ok_wp
  let _ := @sfCanonΓL1_has_decode_file_ok_defn
  trivial

#assert_std3 lkSfFullWpL1Decode_std3_bundle

end LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpL1Decode
