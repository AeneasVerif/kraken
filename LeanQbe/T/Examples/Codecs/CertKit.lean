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

private theorem list_range_add (k d : Nat) :
    List.range (k + d) = List.range k ++ (List.range d).map (k + ·) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [← Nat.add_assoc, List.range_succ, ih, List.range_succ, List.map_append,
      List.map_singleton, List.append_assoc]

private theorem list_range_split {k n : Nat} (hk : k ≤ n) :
    List.range n = List.range k ++ (List.range (n - k)).map (k + ·) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [Nat.add_sub_cancel_left]
  exact list_range_add k d

private theorem option_mapM_append {α β : Type} (f : α → Option β) :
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

public theorem bv64_ofNat_lt {n : Nat} (h : n < 2 ^ 64) : (BitVec.ofNat 64 n).toNat = n := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

public theorem bv64_ne_allOnes {n : Nat} (h : n < 2 ^ 64 - 1) :
    BitVec.ofNat 64 n ≠ 0xFFFFFFFFFFFFFFFF#64 := by
  intro heq
  have ht := congrArg BitVec.toNat heq
  rw [bv64_ofNat_lt (by omega),
    show (0xFFFFFFFFFFFFFFFF#64 : BitVec 64).toNat = 2 ^ 64 - 1 from rfl] at ht
  omega

public theorem arena_in1_scr1_bounds {abi : NativeAbi} {src : List UInt8} {cap : Nat}
    (harena : nativeArenaDom abi maxNativeArenaBytes #[src] = true)
    (hscr : abi.scratch = #[cap]) :
    src.length < 2 ^ 64 - 1 ∧ cap ≤ maxNativeArenaBytes ∧
    cap < 2 ^ 64 ∧ BitVec.ofNat 64 cap ≠ 0xFFFFFFFFFFFFFFFF#64 := by
  have hsum : (#[src].toList.map List.length).sum + abi.scratch.toList.sum ≤
      maxNativeArenaBytes := by
    have hx := NativeAbi.extra_of_guardDom harena
    simpa using hx
  rw [hscr] at hsum
  have hmax : maxNativeArenaBytes = 2 ^ 40 := rfl
  dsimp only [Array.toList] at hsum
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero] at hsum
  exact ⟨by omega, by omega, by omega, bv64_ne_allOnes (by omega)⟩

public theorem arena_in1_scr2_bounds {abi : NativeAbi} {src : List UInt8} {c0 c1 : Nat}
    (harena : nativeArenaDom abi maxNativeArenaBytes #[src] = true)
    (hscr : abi.scratch = #[c0, c1]) :
    src.length < 2 ^ 64 - 1 ∧ c0 < 2 ^ 64 ∧ c1 < 2 ^ 64 := by
  have hsum : (#[src].toList.map List.length).sum + abi.scratch.toList.sum ≤
      maxNativeArenaBytes := by
    have hx := NativeAbi.extra_of_guardDom harena
    simpa using hx
  rw [hscr] at hsum
  have hmax : maxNativeArenaBytes = 2 ^ 40 := rfl
  dsimp only [Array.toList] at hsum
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero] at hsum
  exact ⟨by omega, by omega, by omega⟩

public theorem arenaReadsOut_scr1 {m' : Mem 64} {pd : BitVec 64} {dst dst' : List UInt8}
    {cap : Nat} {R : Mem 64 → Prop} (hdst' : dst'.length = dst.length) (hdst : dst.length = cap)
    (hpd : pd.toNat + dst.length < 2 ^ 64) (hm' : (bytes pd dst' ⋆ R) m') :
    dst'.length = cap ∧ ArenaReadsOuts m' [(pd, dst)] #[(0, cap)] #[dst'] := by
  have hlen : dst'.length = cap := hdst'.trans hdst
  have hload : m'.loadBytes pd dst'.length = some dst' := loadBytes_sep_At (by omega) hm'
  rw [hlen] at hload
  exact ⟨hlen, ArenaReadsOuts.singleton (j := 0) (len := cap) hload⟩

public theorem arenaReadsOut_scr2_0 {m' : Mem 64} {pd pw : BitVec 64} {dst wb dst' : List UInt8}
    {cap : Nat} {R : Mem 64 → Prop} (hdst' : dst'.length = dst.length) (hdst : dst.length = cap)
    (hpd : pd.toNat + dst.length < 2 ^ 64) (hm' : (bytes pd dst' ⋆ R) m') :
    dst'.length = cap ∧ ArenaReadsOuts m' [(pd, dst), (pw, wb)] #[(0, cap)] #[dst'] := by
  have hlen : dst'.length = cap := hdst'.trans hdst
  have hload : m'.loadBytes pd dst'.length = some dst' := loadBytes_sep_At (by omega) hm'
  rw [hlen] at hload
  exact ⟨hlen, ArenaReadsOuts.singleton (j := 0) (len := cap) hload⟩

public theorem arenaReadsOut_scr2_1 {m' : Mem 64} {pw po : BitVec 64}
    {wb outBs outBs' : List UInt8} {cap : Nat} {R : Mem 64 → Prop}
    (hout' : outBs'.length = outBs.length) (hout : outBs.length = cap)
    (hpo : po.toNat + outBs.length < 2 ^ 64) (hm' : (bytes po outBs' ⋆ R) m') :
    outBs'.length = cap ∧ ArenaReadsOuts m' [(pw, wb), (po, outBs)] #[(1, cap)] #[outBs'] := by
  have hlen : outBs'.length = cap := hout'.trans hout
  have hload : m'.loadBytes po outBs'.length = some outBs' := loadBytes_sep_At (by omega) hm'
  rw [hlen] at hload
  exact ⟨hlen, ArenaReadsOuts.singleton (j := 1) (len := cap) hload⟩

public theorem append_rep_inj {a b : List UInt8} {k : Nat}
    (h : a ++ List.replicate k (0 : UInt8) = b ++ List.replicate k 0) : a = b := by
  have hlen : a.length = b.length := by
    have := congrArg List.length h
    simp only [List.length_append, List.length_replicate] at this
    omega
  exact (List.append_inj h hlen).1

public theorem append_rep2_inj {a b : List UInt8} {k1 k2 : Nat}
    (h : a ++ (List.replicate k1 (0 : UInt8) ++ List.replicate k2 0) =
      b ++ List.replicate (k1 + k2) 0) : a = b := by
  rw [← list_replicate_add k1 k2 0] at h
  exact append_rep_inj h

public theorem loadBytes_exact_of_sep {m' : Mem 64} {p : BitVec 64} {cap : Nat}
    {dst' : List UInt8} {R : Mem 64 → Prop}
    (hdst' : dst'.length = (List.replicate cap (0 : UInt8)).length)
    (hm' : (bytes p dst' ⋆ R) m') (hfit : cap ≤ 2 ^ 64) :
    dst'.length = cap ∧ m'.loadBytes p cap = some dst' := by
  have hlen : dst'.length = cap := by simpa using hdst'
  have hload : m'.loadBytes p dst'.length = some dst' := loadBytes_sep_At (hlen ▸ hfit) hm'
  exact ⟨hlen, hlen ▸ hload⟩

public theorem loadBytes_prefix_of_sep {m' : Mem 64} {p : BitVec 64} {cap : Nat}
    {dst' out : List UInt8} {R : Mem 64 → Prop}
    (hdst' : dst'.length = (List.replicate cap (0 : UInt8)).length)
    (hle : out.length ≤ cap) (htake : dst'.take out.length = out)
    (hm' : (bytes p dst' ⋆ R) m') (hfit : cap ≤ 2 ^ 64) :
    m'.loadBytes p out.length = some out := by
  have hload := (loadBytes_exact_of_sep hdst' hm' hfit).2
  have hp := loadBytes_prefix hle hload
  rwa [htake] at hp

public theorem callSpec_in1_scr1_rc {U : QbeUnit} {f : Fn} (hmem : f ∈ U.mod.fns)
    (hsig : f.sig = (f.name, [i64, i64, i64, i64], [i64]))
    (cap : Nat) (rcOf : List UInt8 → BitVec 64)
    (hEnv : ∀ (p0 pw : BitVec 64) (src wb : List UInt8) (m : Mem 64) (Q : Post [i64]) (X : XPost),
      (BitVec.ofNat 64 src.length).toNat = src.length → src.length < 2 ^ 64 - 1 →
      (BitVec.ofNat 64 wb.length).toNat = cap → wb.length = cap → cap < 2 ^ 64 →
      (bytes p0 src ⋆ bytes pw wb ⋆ emp) m → (∀ m', Q (rcOf src, ()) m') →
      U.env f.name [i64, i64, i64, i64] [i64]
        (p0, BitVec.ofNat 64 src.length, pw, BitVec.ofNat 64 wb.length, ()) m Q X) :
    let abi := NativeAbi.ofArgs #[.ptr 0, .len 0, .scratchPtr 0, .scratchLen 0] #[cap] #[]
    QbeCallSpec U f.name abi (buf1Dom abi)
      (fun ins obs => ∃ bs, ins = #[bs] ∧ obs.rc = rcOf bs ∧ obs.outs = #[]) := by
  have hwf : (NativeAbi.ofArgs #[.ptr 0, .len 0, .scratchPtr 0, .scratchLen 0]
      #[cap] #[]).wellFormed 1 = true := by
    simp [NativeAbi.wellFormed, NativeAbi.outsWellFormed, NativeAbi.ofArgs]
  refine QbeCallSpec.ofIn (U := U) ⟨⟨f, hmem, hsig⟩,
    NativeAbi.scratchWellFormed_of_wellFormed hwf, (fun _ h => (buf1Dom_spec h).1), ?_⟩
  intro ins hdom inBufs scrBufs hin hscr hnwi hnws m hm
  obtain ⟨harena, src, hins, _⟩ := buf1Dom_spec hdom
  obtain ⟨p0, rfl, _, haIn⟩ := arena_in1_unpack hins hin hnwi
  obtain ⟨pw, wb, rfl, hwbLen, _, _, haScr⟩ := arena_scr1_unpack hscr hnws
  obtain ⟨hsrcLt, _, hcapLt, _⟩ := arena_in1_scr1_bounds (hins ▸ harena) rfl
  rw [haIn, haScr] at hm
  dsimp only [NativeAbi.ofArgs, nativeSig, nativeArgs, evalNativeArg]
  rw [show [(p0, src)].getD 0 (0#64, []) = (p0, src) from rfl,
    show [(pw, wb)].getD 0 (0#64, []) = (pw, wb) from rfl]
  exact hEnv p0 pw src wb m _ _ (bv64_ofNat_lt (by omega)) hsrcLt
    (by rw [hwbLen, bv64_ofNat_lt hcapLt]) hwbLen hcapLt (by fperm hm)
    (fun _ => ⟨#[], ArenaReadsOuts.empty, src, hins, rfl, rfl⟩)

public theorem callSpec_in1_scr1_imm_opt {U : QbeUnit} {f : Fn} (hmem : f ∈ U.mod.fns)
    (hsig : f.sig = (f.name, [i64, i64, i64, i64, i64], [i64]))
    (immVal : UInt64) (dstCap : Nat) (resOf : List UInt8 → Option (List UInt8))
    (hEnv : ∀ (p0 pd : BitVec 64) (src dst : List UInt8) (m : Mem 64)
      (Q : Post [i64]) (X : XPost),
      (BitVec.ofNat 64 src.length).toNat = src.length → src.length < 2 ^ 64 - 1 →
      (BitVec.ofNat 64 dst.length).toNat = dstCap → dst.length = dstCap → dstCap < 2 ^ 64 →
      (bytes p0 src ⋆ bytes pd dst ⋆ emp) m →
      (∀ (rc : BitVec 64) (dst' : List UInt8) (m' : Mem 64), dst'.length = dst.length →
        (match resOf src with
         | some e =>
           if e.length ≤ dstCap then rc = BitVec.ofNat 64 e.length ∧ dst'.take e.length = e
           else rc = 0xffffffffffffffff#64 ∧ dst' = dst
         | none => rc = 0xffffffffffffffff#64 ∧ dst' = dst) →
        (bytes p0 src ⋆ bytes pd dst' ⋆ emp) m' → Q (rc, ()) m') →
      U.env f.name [i64, i64, i64, i64, i64] [i64]
        (p0, BitVec.ofNat 64 src.length, pd, BitVec.ofNat 64 dst.length, immVal.toBitVec, ())
        m Q X) :
    let abi := NativeAbi.ofArgs
      #[.ptr 0, .len 0, .scratchPtr 0, .scratchLen 0, .imm immVal] #[dstCap] #[(0, dstCap)]
    QbeCallSpec U f.name abi (buf1Dom abi) (fun ins obs =>
      ∃ (src dst' : List UInt8), ins = #[src] ∧ obs.outs = #[dst'] ∧ dst'.length = dstCap ∧
        match resOf src with
        | some e =>
          if e.length ≤ dstCap then obs.rc = BitVec.ofNat 64 e.length ∧ dst'.take e.length = e
          else obs.rc = 0xffffffffffffffff#64 ∧ dst' = List.replicate dstCap 0
        | none => obs.rc = 0xffffffffffffffff#64 ∧ dst' = List.replicate dstCap 0) := by
  have hwf : (NativeAbi.ofArgs #[.ptr 0, .len 0, .scratchPtr 0, .scratchLen 0, .imm immVal]
      #[dstCap] #[(0, dstCap)]).wellFormed 1 = true := by
    simp [NativeAbi.wellFormed, NativeAbi.outsWellFormed, NativeAbi.ofArgs]
  refine QbeCallSpec.ofIn (U := U) ⟨⟨f, hmem, hsig⟩,
    NativeAbi.scratchWellFormed_of_wellFormed hwf, (fun _ h => (buf1Dom_spec h).1), ?_⟩
  intro ins hdom inBufs scrBufs hin hscr hnwi hnws m hm
  obtain ⟨harena, src, hins, _⟩ := buf1Dom_spec hdom
  obtain ⟨p0, rfl, _, haIn⟩ := arena_in1_unpack hins hin hnwi
  obtain ⟨pd, dst, rfl, hdstLen, hpd, hdstRep, haScr⟩ := arena_scr1_unpack hscr hnws
  obtain ⟨hsrcLt, _, hcapLt, _⟩ := arena_in1_scr1_bounds (hins ▸ harena) rfl
  rw [haIn, haScr] at hm
  dsimp only [NativeAbi.ofArgs, nativeSig, nativeArgs, evalNativeArg]
  rw [show [(p0, src)].getD 0 (0#64, []) = (p0, src) from rfl,
    show [(pd, dst)].getD 0 (0#64, []) = (pd, dst) from rfl]
  refine hEnv p0 pd src dst m _ _ (bv64_ofNat_lt (by omega)) hsrcLt
    (by rw [hdstLen, bv64_ofNat_lt hcapLt]) hdstLen hcapLt (by fperm hm)
    (fun _ dst' m' hdst' hpost hm' => ?_)
  obtain ⟨hdst'Len, houts⟩ := arenaReadsOut_scr1 hdst' hdstLen hpd (by fperm hm')
  refine ⟨#[dst'], houts, src, dst', hins, rfl, hdst'Len, ?_⟩
  subst hdstRep
  exact hpost

@[expose] public def OptLoadPost (dstCap srcSz : Nat) (res : Option (List UInt8))
    (rc : BitVec 64) (m' : Mem 64) : Prop :=
  match res with
  | some out =>
    if out.length ≤ dstCap then
      rc = BitVec.ofNat 64 out.length ∧
      m'.loadBytes (BitVec.ofNat 64 srcSz) out.length = some out
    else rc = 0xffffffffffffffff#64
  | none => rc = 0xffffffffffffffff#64

@[expose] public def optBytesToBA (dstCap : Nat) : Option (List UInt8) → Option ByteArray
  | some out => if out.length ≤ dstCap then some ⟨out.toArray⟩ else none
  | none => none

public theorem specAt_in1_scr1_imm_opt {env : Env} {mod : Module} (hOk : ModuleOk env mod)
    {fn : Fn} (hmem : fn ∈ mod.fns)
    (has : fn.as = [i64, i64, i64, i64, i64]) (hrs : fn.rs = [i64])
    (immBv : BitVec 64) (dstCap : Nat) (resOf : List UInt8 → Option (List UInt8))
    {Pre : Tup Val [i64, i64, i64, i64, i64] → List UInt8 → Prop}
    {PostP : Tup Val [i64, i64, i64, i64, i64] → List UInt8 → BitVec 64 → Mem 64 → Prop}
    (hPre : ∀ args mem, Pre args mem → ∃ src : List UInt8,
      mem = src ++ List.replicate dstCap 0 ∧
      args = (0#64, BitVec.ofNat 64 src.length, BitVec.ofNat 64 src.length,
        BitVec.ofNat 64 dstCap, immBv, ()) ∧
      src.length + dstCap < 2 ^ 64 ∧ dstCap < 2 ^ 64 - 1)
    (hPost : ∀ args src rc (m' : Mem 64),
      OptLoadPost dstCap src.length (resOf src) rc m' →
      PostP args (src ++ List.replicate dstCap 0) rc m')
    (hEnv : ∀ (src : List UInt8) (m : Mem 64) (Q : Post [i64]) (X : XPost),
      (BitVec.ofNat 64 src.length).toNat = src.length →
      (BitVec.ofNat 64 dstCap).toNat = dstCap → src.length + dstCap < 2 ^ 64 →
      (bytes 0#64 src ⋆ bytes (BitVec.ofNat 64 src.length) (List.replicate dstCap 0) ⋆ emp) m →
      (∀ (rc : BitVec 64) (dst' : List UInt8) (m' : Mem 64),
        dst'.length = (List.replicate dstCap (0 : UInt8)).length →
        (match resOf src with
         | some e =>
           if e.length ≤ dstCap then rc = BitVec.ofNat 64 e.length ∧ dst'.take e.length = e
           else rc = 0xffffffffffffffff#64 ∧ dst' = List.replicate dstCap 0
         | none => rc = 0xffffffffffffffff#64 ∧ dst' = List.replicate dstCap 0) →
        (bytes 0#64 src ⋆ bytes (BitVec.ofNat 64 src.length) dst' ⋆ emp) m' → Q (rc, ()) m') →
      env fn.name [i64, i64, i64, i64, i64] [i64]
        (0#64, BitVec.ofNat 64 src.length, BitVec.ofNat 64 src.length,
          BitVec.ofNat 64 dstCap, immBv, ()) m Q X) :
    SpecAt [i64, i64, i64, i64, i64] env mod fn Pre PostP := by
  cases fn; dsimp only at has hrs; subst has hrs
  refine ⟨⟨rfl, rfl⟩, fun args mem hp _ => ?_⟩
  obtain ⟨src, rfl, rfl, hfit, _⟩ := hPre args mem hp
  have hm := sep_at0_append2 src (List.replicate dstCap 0) (by simp; omega)
  refine wp_ofMod_of_env hOk hmem (hEnv src _ _ _
    (bv64_ofNat_lt (by omega)) (bv64_ofNat_lt (by omega)) hfit (by fperm hm)
    fun rc dst' m' hdst' hpost hm' => hPost _ src rc m' ?_)
  dsimp only [OptLoadPost]
  cases hres : resOf src with
  | none => rw [hres] at hpost; exact hpost.1
  | some e =>
    rw [hres] at hpost; dsimp only at hpost ⊢
    by_cases hle : e.length ≤ dstCap
    · rw [ite_eq_left hle] at hpost ⊢
      exact ⟨hpost.1, loadBytes_prefix_of_sep hdst' hle hpost.2 (by fperm hm') (by omega)⟩
    · rw [ite_eq_right hle] at hpost ⊢; exact hpost.1

public theorem cross_arch_eq_rc {semX semA : NativeSem} {P : NativeProc}
    (RX : Realization semX P.unit) (RA : Realization semA P.unit)
    {f : List UInt8 → BitVec 64}
    (hpost : ∀ ins obs, P.post ins obs →
      ∃ bs, ins = #[bs] ∧ obs.rc = f bs ∧ obs.outs = #[])
    (hexX : P.fn ∈ RX.exports) (hexA : P.fn ∈ RA.exports)
    {bs : List UInt8} (hdom : P.dom #[bs] = true)
    {obsX obsA : NativeObs}
    (hrX : RX.image.Returns semX P.fn P.abi #[bs] obsX)
    (hrA : RA.image.Returns semA P.fn P.abi #[bs] obsA) :
    obsX = obsA ∧ obsX.rc = f bs := by
  obtain ⟨bsX, h1, hrcX, hoX⟩ :=
    hpost _ _ (NativeProc.post_of_returns (RX.returns hexX hdom hrX))
  obtain ⟨bsA, h2, hrcA, hoA⟩ :=
    hpost _ _ (NativeProc.post_of_returns (RA.returns hexA hdom hrA))
  have hbsX : bs = bsX := by simpa using h1
  have hbsA : bs = bsA := by simpa using h2
  subst hbsX; subst hbsA
  cases obsX; cases obsA
  simp only at hrcX hoX hrcA hoA
  subst hrcX; subst hoX; subst hrcA; subst hoA
  exact ⟨rfl, rfl⟩

public theorem runVerifiedPackedOpt_eq {as : List Ty} (V : Verified as) (pp : PackedProg)
    (args : Tup Val as) (src : ByteArray) (dstCap : Nat)
    (hFit : src.size + dstCap < USize.size) (hCapNe : dstCap < 2 ^ 64 - 1)
    (hPre : V.Pre args (src ++ ByteArray.mk (Array.replicate dstCap 0)).data.toList)
    (res : Option (List UInt8))
    (hPost : ∀ (rc : BitVec 64) (m' : Mem 64),
      V.Post args (src ++ ByteArray.mk (Array.replicate dstCap 0)).data.toList rc m' →
      OptLoadPost dstCap src.size res rc m') :
    runVerifiedPackedWith V pp args (src ++ ByteArray.mk (Array.replicate dstCap 0)) hPre
      (by rw [ba_append_rep_size]; exact hFit)
      (fun rc mem' =>
        if rc == 0xffffffffffffffff then none
        else some (mem'.extract src.size (src.size + rc.toNat))) =
      optBytesToBA dstCap res := by
  obtain ⟨rc, mem', m', heq, hsz, href, hpost0⟩ :=
    runVerifiedPackedWith_sound V pp args (src ++ ByteArray.mk (Array.replicate dstCap 0)) hPre
      (by rw [ba_append_rep_size]; exact hFit)
      (fun rc mem' =>
        if rc == 0xffffffffffffffff then none
        else some (mem'.extract src.size (src.size + rc.toNat)))
  erw [heq]
  have hmemSize : mem'.size = src.size + dstCap := by rw [hsz, ba_append_rep_size]
  have hsp := hPost rc.toBitVec m' hpost0
  dsimp only [OptLoadPost] at hsp
  cases res with
  | none =>
    dsimp only [optBytesToBA] at hsp ⊢
    have hrc : rc = 0xffffffffffffffff := UInt64.eq_of_toBitVec_eq hsp
    simp [hrc]
  | some out =>
    dsimp only [optBytesToBA] at hsp ⊢
    by_cases hle : out.length ≤ dstCap
    · rw [ite_eq_left hle] at hsp ⊢
      rcases hsp with ⟨hrcBv, hload⟩
      have husize : USize.size ≤ 2 ^ 64 := USize.size_le
      have hrcNat : rc.toNat = out.length := by
        have ht := congrArg BitVec.toNat hrcBv
        rwa [bv64_ofNat_lt (by omega)] at ht
      have hrcNe : (rc == 0xffffffffffffffff) = false := by
        rw [beq_false_of_ne]
        intro hbad
        have ht := congrArg UInt64.toNat hbad
        change rc.toNat = 2 ^ 64 - 1 at ht
        omega
      rw [hrcNe]
      simp only [Bool.false_eq_true, ↓reduceIte, hrcNat]
      exact congrArg some (extract_of_loadBytes href (by rw [hmemSize]; exact hFit)
        (by omega) hload)
    · rw [ite_eq_right hle] at hsp ⊢
      have hrc : rc = 0xffffffffffffffff := UInt64.eq_of_toBitVec_eq hsp
      simp [hrc]

end LeanQbe.T.Examples.Codecs.CertKit
