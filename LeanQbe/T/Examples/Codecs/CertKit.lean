/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Native.Portable
public import LeanQbe.T.FastInterp.Entry
public import LeanQbe.T.Module
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.FastInterp.LayoutLemmas

/-!
# Shared Codec Certificate & Arena Proof Kit (`LeanQbe.T.Examples.Codecs.CertKit`)

Canonical single-input arena domain helpers (`buf1Dom`, `buf1Dom_spec`, `buf1Dom_of`),
module-WP lifting (`wp_ofMod_of_env`), arena buffer unpacking (`arena_in1_unpack`,
`arena_scr0_empty`, `arena_scr1_unpack`, `arena_scr2_unpack`), separation-logic layout
helpers (`sep_at0_append2`, `sep_at0_append3`), and `ByteArray`/`loadBytes` lemmas
shared across `Codecs.Cert` and `Codecs.CborJsonCert`.
-/

set_option autoImplicit false
set_option linter.unusedVariables true

namespace LeanQbe.T.Examples.Codecs.CertKit

open Std Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.Native
open LeanQbe.T.FastInterp
open LeanQbe.T.FC
open scoped LeanQbe.T.FC

/-- Single-input arena domain helper checking `abi` layout and `extra bs`. -/
@[expose] public def buf1Dom (abi : NativeAbi)
    (extra : List UInt8 → Bool := fun _ => true) : NativeDom :=
  fun ins =>
    nativeArenaDom abi maxNativeArenaBytes ins &&
      match ins.toList with
      | [bs] => extra bs
      | _ => false

public theorem wp_ofMod_of_env {env : Env} {mod : Module} (hOk : ModuleOk env mod) {fn : Fn}
    (hfn : fn ∈ mod.fns) {xs : Tup Val fn.as} {m : Mem 64} {Q : Post fn.rs} {X : XPost}
    (h : env fn.name fn.as fn.rs xs m Q X) :
    Func.wp (Env.ofModule mod env) fn.body xs m Q X := by
  obtain ⟨pre, post, hsplit⟩ := List.mem_iff_append.mp hfn
  exact (hOk.ofModule.fnsOk pre fn post hsplit).2.2 xs m Q X
    ⟨List.mem_append_left _ (List.mem_map_of_mem hfn), h⟩

public theorem buf1Dom_spec {abi : NativeAbi} {extra : List UInt8 → Bool}
    {ins : NativeInputs} (h : buf1Dom abi extra ins = true) :
    nativeArenaDom abi maxNativeArenaBytes ins = true ∧
      ∃ bs : List UInt8, ins = #[bs] ∧ extra bs = true := by
  simp only [buf1Dom, Bool.and_eq_true] at h
  refine ⟨h.1, ?_⟩
  cases htl : ins.toList with
  | nil => simp [htl] at h
  | cons bs tl =>
    cases tl with
    | cons _ _ => simp [htl] at h
    | nil =>
      have hex : extra bs = true := by simpa [htl] using h.2
      exact ⟨bs, Array.toList_inj.mp htl, hex⟩

public theorem buf1Dom_of {abi : NativeAbi} {extra : List UInt8 → Bool} {bs : List UInt8}
    (hwf : abi.wellFormed 1 = true)
    (hfit : bs.length + abi.scratch.toList.sum ≤ maxNativeArenaBytes)
    (hex : extra bs = true) :
    buf1Dom abi extra #[bs] = true := by
  simp only [buf1Dom, Bool.and_eq_true]
  refine ⟨?_, hex⟩
  simp only [nativeArenaDom, NativeAbi.guardDom, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨hwf, by simpa using hfit⟩

public theorem list_replicate_add (n m : Nat) (x : UInt8) :
    List.replicate (n + m) x = List.replicate n x ++ List.replicate m x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.succ_add, List.replicate_succ, List.replicate_succ, ih]
    rfl

public theorem ba_append_rep_size (a : ByteArray) (n : Nat) :
    (a ++ ByteArray.mk (Array.replicate n 0)).size = a.size + n := by
  rw [ByteArray.size_append]
  change a.size + (Array.replicate n 0).size = a.size + n
  rw [Array.size_replicate]

public theorem list_range_add (k d : Nat) :
    List.range (k + d) = List.range k ++ (List.range d).map (k + ·) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [← Nat.add_assoc, List.range_succ, ih, List.range_succ, List.map_append,
      List.map_singleton, List.append_assoc]

public theorem list_range_split {k n : Nat} (hk : k ≤ n) :
    List.range n = List.range k ++ (List.range (n - k)).map (k + ·) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [Nat.add_sub_cancel_left]
  exact list_range_add k d

public theorem option_mapM_append {α β : Type} (f : α → Option β) :
    ∀ (xs ys : List α) {zs : List β},
      (xs ++ ys).mapM f = some zs →
      ∃ xs' ys', xs.mapM f = some xs' ∧ ys.mapM f = some ys' ∧ zs = xs' ++ ys' ∧
        xs'.length = xs.length := by
  intro xs
  induction xs with
  | nil => intro ys zs h; exact ⟨[], zs, rfl, h, rfl, rfl⟩
  | cons a tl ih =>
    intro ys zs h
    rw [List.cons_append, List.mapM_cons] at h
    cases hfa : f a with
    | none => simp [hfa] at h
    | some b =>
      simp only [hfa, Option.pure_def, Option.bind_eq_bind, Option.bind_some] at h
      cases hrest : (tl ++ ys).mapM f with
      | none => simp [hrest] at h
      | some tl' =>
        simp only [hrest, Option.bind_some, Option.some.injEq] at h
        obtain ⟨xs', ys', hxs', hys', hzs, hlen⟩ := ih ys hrest
        refine ⟨b :: xs', ys', ?_, hys', by rw [← h, hzs, List.cons_append], by simp [hlen]⟩
        simp [List.mapM_cons, hfa, hxs']

public theorem loadBytes_prefix {m : Mem 64} {a : BitVec 64} {k n : Nat} {bs : List UInt8}
    (hk : k ≤ n) (h : m.loadBytes a n = some bs) : m.loadBytes a k = some (bs.take k) := by
  rw [mem_loadBytes_def] at h ⊢
  rw [list_range_split hk, List.map_append] at h
  obtain ⟨xs', _, hxs', _, hzs, hlen⟩ := option_mapM_append id _ _ h
  have htake : bs.take k = xs' := by
    rw [hzs, List.take_left' (by simp [hlen])]
  rw [htake]
  exact hxs'

public theorem arena_in1_unpack {ins : NativeInputs} {inBufs : List (BitVec 64 × List UInt8)}
    {bs : List UInt8} (heq : ins = #[bs]) (hin : ArenaMatchesInputs inBufs ins)
    (hnw : ArenaNoWrap inBufs) :
    ∃ p0 : BitVec 64,
      inBufs = [(p0, bs)] ∧ p0.toNat + bs.length < 2 ^ 64 ∧ arenaMem inBufs = bytes p0 bs := by
  subst heq
  rcases hin with ⟨hl, hg⟩
  cases inBufs with
  | nil => simp at hl
  | cons a tl =>
    cases tl with
    | cons _ _ => simp at hl
    | nil =>
      rcases a with ⟨p0, b0⟩
      have hb0 : b0 = bs := by simpa using hg 0 (by simp)
      subst hb0
      refine ⟨p0, rfl, hnw (p0, b0) (by simp), ?_⟩
      funext m
      simp [arenaMem, bytes, Std.ExtHashMap.sep_emp]

public theorem arena_scr0_empty {scrBufs : List (BitVec 64 × List UInt8)}
    (hscr : ArenaMatchesScratch scrBufs #[]) :
    scrBufs = [] ∧ arenaMem scrBufs = Std.ExtHashMap.emp := by
  rcases hscr with ⟨hl, _⟩
  cases scrBufs with
  | nil => exact ⟨rfl, rfl⟩
  | cons _ _ => simp at hl

public theorem arena_scr1_unpack {cap : Nat} {scrBufs : List (BitVec 64 × List UInt8)}
    (hscr : ArenaMatchesScratch scrBufs #[cap]) (hnw : ArenaNoWrap scrBufs) :
    ∃ (p : BitVec 64) (wb : List UInt8),
      scrBufs = [(p, wb)] ∧ wb.length = cap ∧ p.toNat + wb.length < 2 ^ 64 ∧
      wb = List.replicate cap 0 ∧ arenaMem scrBufs = bytes p wb := by
  rcases hscr with ⟨hl, hg⟩
  cases scrBufs with
  | nil => simp at hl
  | cons a tl =>
    cases tl with
    | cons _ _ => simp at hl
    | nil =>
      rcases a with ⟨p, wb⟩
      have hwb : wb = List.replicate cap 0 := by simpa using hg 0 (by simp)
      refine ⟨p, wb, rfl, by simp [hwb], hnw (p, wb) (by simp), hwb, ?_⟩
      funext m
      simp [arenaMem, bytes, Std.ExtHashMap.sep_emp]

public theorem arena_scr2_unpack {c0 c1 : Nat} {scrBufs : List (BitVec 64 × List UInt8)}
    (hscr : ArenaMatchesScratch scrBufs #[c0, c1]) (hnw : ArenaNoWrap scrBufs) :
    ∃ (p0 p1 : BitVec 64) (w0 w1 : List UInt8),
      scrBufs = [(p0, w0), (p1, w1)] ∧ w0.length = c0 ∧ w1.length = c1 ∧
      w1 = List.replicate c1 0 ∧ p0.toNat + w0.length < 2 ^ 64 ∧ p1.toNat + w1.length < 2 ^ 64 ∧
      arenaMem scrBufs = (bytes p0 w0 ⋆ bytes p1 w1) := by
  rcases hscr with ⟨hl, hg⟩
  cases scrBufs with
  | nil => simp at hl
  | cons a0 tl1 =>
    cases tl1 with
    | nil => simp at hl
    | cons a1 tl2 =>
      cases tl2 with
      | cons _ _ => simp at hl
      | nil =>
        rcases a0 with ⟨p0, w0⟩
        rcases a1 with ⟨p1, w1⟩
        have hw0 : w0 = List.replicate c0 0 := by simpa using hg 0 (by simp)
        have hw1 : w1 = List.replicate c1 0 := by simpa using hg 1 (by simp)
        refine ⟨p0, p1, w0, w1, rfl, by simp [hw0], by simp [hw1], hw1,
          hnw (p0, w0) (by simp), hnw (p1, w1) (by simp), ?_⟩
        rw [arenaMem, arenaMem, arenaMem, Std.ExtHashMap.sep_emp]
        rfl

public theorem sep_at0_append2 (a b : List UInt8) (hle : a.length + b.length ≤ 2 ^ 64) :
    (bytes 0#64 a ⋆ bytes (BitVec.ofNat 64 a.length) b) ((a ++ b).At 0#64) := by
  have hsep := Mem.At_append_sep a b 0#64 hle
  rw [BitVec.zero_add] at hsep
  change (Eq (a.At 0#64) ⋆ Eq (b.At (BitVec.ofNat 64 a.length))) ((a ++ b).At 0#64)
  rw [← hsep]

public theorem sep_at0_append3 (a b c : List UInt8)
    (hle : a.length + b.length + c.length ≤ 2 ^ 64) :
    (bytes 0#64 a ⋆ bytes (BitVec.ofNat 64 a.length) b ⋆
      bytes (BitVec.ofNat 64 (a.length + b.length)) c) ((a ++ b ++ c).At 0#64) := by
  have h1 := Mem.At_append_sep (a ++ b) c 0#64 (by simpa [List.length_append] using hle)
  have h2 := Mem.At_append_sep a b 0#64 (by omega)
  rw [BitVec.zero_add, List.length_append] at h1
  rw [BitVec.zero_add] at h2
  have hcomb :
      Eq (((a ++ b) ++ c).At 0#64) =
        (Eq (a.At 0#64) ⋆ Eq (b.At (BitVec.ofNat 64 a.length)) ⋆
          Eq (c.At (BitVec.ofNat 64 (a.length + b.length)))) :=
    h1.trans (congrArg (· ⋆ Eq (c.At (BitVec.ofNat 64 (a.length + b.length)))) h2)
  change (Eq (a.At 0#64) ⋆ Eq (b.At (BitVec.ofNat 64 a.length)) ⋆
    Eq (c.At (BitVec.ofNat 64 (a.length + b.length)))) (((a ++ b) ++ c).At 0#64)
  rw [← hcomb]

public theorem extract_of_loadBytes {mem' : ByteArray} {m' : Mem 64}
    {off k : Nat} {out : List UInt8}
    (href : MemRefines mem' m') (hsz : mem'.size < USize.size)
    (hfit : off + k ≤ mem'.size)
    (hload : m'.loadBytes (BitVec.ofNat 64 off) k = some out) :
    mem'.extract off (off + k) = ⟨out.toArray⟩ := by
  have husize : USize.size ≤ 2 ^ 64 := USize.size_le
  by_cases h0 : k = 0
  · subst h0
    rw [mem_loadBytes_def] at hload
    simp only [List.range_zero, List.map_nil, List.mapM_nil, Option.pure_def,
      Option.some.injEq] at hload
    subst hload
    apply ByteArray.ext
    apply Array.toList_inj.mp
    rw [ByteArray.data_extract]
    simp
  · have hk : 1 ≤ k := Nat.pos_of_ne_zero h0
    have hmb := memRefines_loadBytes href hsz hk hload
    rw [show (BitVec.ofNat 64 off).toNat = off from by
      simp [BitVec.toNat_ofNat]; omega] at hmb
    have hlist : (mem'.extract off (off + k)).data.toList = out := by
      rw [ByteArray.data_extract, Array.toList_extract, List.extract_eq_take_drop,
        show off + k - off = k by omega, ← baSlice_eq_drop_take mem' off k hfit]
      exact hmb.2
    exact ByteArray.ext (Array.toList_inj.mp hlist)

end LeanQbe.T.Examples.Codecs.CertKit
