/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Frontend.Bare.Vm.ProofsLeaf
public import LeanQbe.T.Frontend.Bare.Vm.ProofsRomVal
public import LeanQbe.T.Frontend.Bare.Vm.ProofsDupKeys
public import LeanQbe.T.Frontend.Bare.Vm.SpecRefine
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Logic.BytesWord
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.FrameCalc

/-!
# `Bare.Vm.ProofsVmHelpers`: Shared Call Helpers, Work-Buffer Carving, & VM Invariants (`<= std3`)

Provides reusable separation-logic and pure lemmas for `ProofsExec.lean`:
* Call helpers (`call_rom_validate`, `call_union_find_tag`, `call_check_no_dup_keys`,
  `call_eval_leaf`, `call_emit_tape`, `call_vm_exec`)
* 4-word `VmFrame` stack encoding (`frameWords`, `StkEnc`) and push/pop/replace lemmas
* 6-slice work-buffer carving & reassembly (`work_carve`, `work_reassemble`)
* Flat tape serialization (`bytesOf64_tapeNodes_append`)
* Abstract `vmStep` / `vmRunFuel` / `VmStateWf` advancement & completeness helpers
* Byte-buffer ↔ `u64`-array bridge for `bare_validate_exact`/`tid`/`bare_decode_tape`
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Frontend.Bare.Vm

open Std Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.Frontend.C0 LeanQbe.T.Frontend.Bare
open scoped LeanQbe.T.FC

public section

/-! ## 1. Call Helpers for VM Subroutines (`<= std3`) -/

theorem call_rom_validate {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {rom romLen depths depthCap : Val i64} {k : Tup Val [i64] → Expr Val Cont rs}
    {m : Mem 64} {romBs : List UInt8} {ds : List (BitVec 64)} {R : Mem 64 → Prop}
    (hFn : Γ.Has "bare_rom_validate" romValidateSpec)
    (hm : (bytes rom romBs ⋆ array (t := i64) depths ds ⋆ R) m)
    (hlen : romLen.toNat = romBs.length) (hfit : romBs.length < 2 ^ 60)
    (hcap : depthCap.toNat ≤ ds.length) (hds : ds.length < 2 ^ 32)
    (hcont : ∀ res ds' m', ds'.length = ds.length →
      (bytes rom romBs ⋆ array (t := i64) depths ds' ⋆ R) m' →
      (res = 0#64 ∨ res = 1#64) →
      (res = 1#64 → ∃ r : BareRom, decodeRom (toBA romBs) = some r ∧
        r.nodes.size ≤ depthCap.toNat) →
      (∀ r : BareRom, decodeRom (toBA romBs) = some r → r.nodes.size ≤ depthCap.toNat →
        res = 1#64) →
      wp Γ Q X (k (res, ())) m') :
    wp Γ Q X (Expr.call (as := [i64, i64, i64, i64]) (bs := [i64]) "bare_rom_validate"
      (Arg.var rom, Arg.var romLen, Arg.var depths, Arg.var depthCap, ()) k) m := by
  dsimp only [wp, vals, Arg.val]
  exact ⟨_, X, hFn (rom, romLen, depths, depthCap, ()) m _ _
    ⟨romBs, ds, R, hm, hlen, hfit, hcap, hds, hcont⟩, fun _ _ h => h, fun _ _ _ _ h => h⟩

theorem call_union_find_tag {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {rom tagsBoff off cnt tag : Val i64} {k : Tup Val [i64] → Expr Val Cont rs}
    {m : Mem 64} {r : BareRom} {R : Mem 64 → Prop}
    (hFn : Γ.Has "bare_union_find_tag" unionFindTagSpec)
    (hm : (bytes rom (encodeRom r).data.toList ⋆ R) m)
    (hfit : (encodeRom r).size < 2 ^ 60)
    (htb : tagsBoff.toNat = 24 + 16 * r.nodes.size)
    (hbd : off.toNat + 2 * cnt.toNat ≤ r.tags.size)
    (hcont : wp Γ Q X
      (k (match romUnionSearch r.tags off.toNat (UInt64.ofBitVec tag) 0 cnt.toNat with
      | some armTid => BitVec.ofNat 64 armTid
      | none => 0xFFFFFFFFFFFFFFFF#64, ())) m) :
    wp Γ Q X (Expr.call (as := [i64, i64, i64, i64, i64]) (bs := [i64]) "bare_union_find_tag"
      (Arg.var rom, Arg.var tagsBoff, Arg.var off, Arg.var cnt, Arg.var tag, ()) k) m := by
  dsimp only [wp, vals, Arg.val]
  exact ⟨_, X, hFn (rom, tagsBoff, off, cnt, tag, ()) m _ _
    ⟨r, R, hm, hfit, htb, hbd, hcont⟩, fun _ _ h => h, fun _ _ _ _ h => h⟩

theorem call_check_no_dup_keys {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {wire descs tmp n : Val i64} {k : Tup Val [i64] → Expr Val Cont rs}
    {m : Mem 64} {wbs : List UInt8} {ds ts : List (BitVec 64)} {cap : Nat} {R : Mem 64 → Prop}
    (hFn : Γ.Has "bare_check_no_dup_keys" checkNoDupKeysSpec)
    (hm : (bytes wire wbs ⋆ array (t := i64) descs ds ⋆ array (t := i64) tmp ts ⋆ R) m)
    (hfit : wbs.length < 2 ^ 60) (hds : ds.length = 2 * cap) (hts : ts.length = 2 * cap)
    (hn : n.toNat ≤ cap) (hcap : cap < 2 ^ 30)
    (hbd : PairsInBounds wbs.length (pairsSlice ds 0 n.toNat))
    (hcont : ∀ ds' ts' m', ds'.length = ds.length → ts'.length = ts.length →
      (bytes wire wbs ⋆ array (t := i64) descs ds' ⋆ array (t := i64) tmp ts' ⋆ R) m' →
      wp Γ Q X (k (if hasNoDupsB ((pairsSlice ds 0 n.toNat).map (wireSlice (toBA wbs)))
        then 1#64 else 0#64, ())) m') :
    wp Γ Q X (Expr.call (as := [i64, i64, i64, i64]) (bs := [i64]) "bare_check_no_dup_keys"
      (Arg.var wire, Arg.var descs, Arg.var tmp, Arg.var n, ()) k) m := by
  dsimp only [wp, vals, Arg.val]
  exact ⟨_, X, hFn (wire, descs, tmp, n, ()) m _ _
    ⟨wbs, ds, ts, cap, R, hm, hfit, hds, hts, hn, hcap, hbd, hcont⟩,
    fun _ _ h => h, fun _ _ _ _ h => h⟩

theorem call_eval_leaf {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {rom tid wire pos wireLen outTn : Val i64} {k : Tup Val [i64] → Expr Val Cont rs}
    {m : Mem 64} {r : BareRom} {wbs : List UInt8} {t0 t1 t2 : BitVec 64} {R : Mem 64 → Prop}
    (hFn : Γ.Has "bare_eval_leaf" evalLeafSpec)
    (hm : (bytes rom (encodeRom r).data.toList ⋆ bytes wire wbs ⋆
      array (t := i64) outTn [t0, t1, t2] ⋆ R) m)
    (hwf : r.Wf) (hfitR : (encodeRom r).size < 2 ^ 60)
    (hwLen : wireLen.toNat = wbs.length) (hpos : pos.toNat ≤ wbs.length)
    (hfitW : wbs.length < 2 ^ 60) (htid : tid.toNat < r.nodes.size)
    (hcont : match vmEvalLeaf r (r.nodes[tid.toNat]'htid) (toBA wbs) pos.toNat with
      | some (ep, tn) =>
        ∀ m', (bytes rom (encodeRom r).data.toList ⋆ bytes wire wbs ⋆
          array (t := i64) outTn [tn.kind.toBitVec, tn.a.toBitVec, tn.b.toBitVec] ⋆ R) m' →
          wp Γ Q X (k (BitVec.ofNat 64 ep, ())) m'
      | none =>
        ∀ t0' t1' t2' m', (bytes rom (encodeRom r).data.toList ⋆ bytes wire wbs ⋆
          array (t := i64) outTn [t0', t1', t2'] ⋆ R) m' →
          wp Γ Q X (k (0xFFFFFFFFFFFFFFFF#64, ())) m') :
    wp Γ Q X (Expr.call (as := [i64, i64, i64, i64, i64, i64]) (bs := [i64]) "bare_eval_leaf"
      (Arg.var rom, Arg.var tid, Arg.var wire, Arg.var pos, Arg.var wireLen, Arg.var outTn, ())
      k) m := by
  dsimp only [wp, vals, Arg.val]
  exact ⟨_, X, hFn (rom, tid, wire, pos, wireLen, outTn, ()) m _ _
    ⟨r, wbs, t0, t1, t2, R, hm, hwf, hfitR, hwLen, hpos, hfitW, htid, hcont⟩,
    fun _ _ h => h, fun _ _ _ _ h => h⟩

private theorem call_emit_tape {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {work twpos twlim tk ta tb : Val i64} {k : Tup Val [i64] → Expr Val Cont rs}
    {m : Mem 64} {ws : List (BitVec 64)} {R : Mem 64 → Prop}
    (hFn : Γ.Has "bare_emit_tape" emitTapeSpec)
    (hm : (array (t := i64) work ws ⋆ R) m)
    (hle : twpos.toNat ≤ twlim.toNat) (hlim : twlim.toNat ≤ ws.length) (hlen : ws.length < 2 ^ 32)
    (hcont : if twpos.toNat + 3 ≤ twlim.toNat then
        ∀ m', (array (t := i64) work
          (((ws.set twpos.toNat tk).set (twpos.toNat + 1) ta).set (twpos.toNat + 2) tb) ⋆ R) m' →
          wp Γ Q X (k (BitVec.ofNat 64 (twpos.toNat + 3), ())) m'
      else
        wp Γ Q X (k (0xFFFFFFFFFFFFFFFF#64, ())) m) :
    wp Γ Q X (Expr.call (as := [i64, i64, i64, i64, i64, i64]) (bs := [i64]) "bare_emit_tape"
      (Arg.var work, Arg.var twpos, Arg.var twlim, Arg.var tk, Arg.var ta, Arg.var tb, ())
      k) m := by
  dsimp only [wp, vals, Arg.val]
  exact ⟨_, X, hFn (work, twpos, twlim, tk, ta, tb, ()) m _ _
    ⟨ws, R, hm, hle, hlim, hlen, hcont⟩, fun _ _ h => h, fun _ _ _ _ h => h⟩

theorem call_vm_exec {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {rom romLen wire wireLen work cfg : Val i64} {k : Tup Val [i64] → Expr Val Cont rs}
    {m : Mem 64} {romBs wbs : List UInt8} {ws : List (BitVec 64)} {R : Mem 64 → Prop}
    (hFn : Γ.Has "bare_vm_exec" vmExecSpec)
    (hm : (bytes rom romBs ⋆ bytes wire wbs ⋆ array (t := i64) work ws ⋆ R) m)
    (hrLen : romLen.toNat = romBs.length) (hwLen : wireLen.toNat = wbs.length)
    (hfitR : romBs.length < 2 ^ 60) (hfitW : wbs.length < 2 ^ 60)
    (hww : cfg.toNat % 2 ^ 32 ≤ ws.length) (hws : ws.length < 2 ^ 32)
    (hcont :
      let workWords := cfg.toNat % 2 ^ 32
      let rootRaw := (cfg.toNat / 2 ^ 32) % 2 ^ 31
      let emitTape := cfg.toNat / 2 ^ 63 ≠ 0
      ∀ rc ws' m', ws'.length = ws.length →
        (bytes rom romBs ⋆ bytes wire wbs ⋆ array (t := i64) work ws' ⋆ R) m' →
        (rc ≠ 0xFFFFFFFFFFFFFFFF#64 →
          ∃ (r : BareRom) (rootTid : Nat) (ty : ResolvedTy)
            (tape : List TapeNode) (v : BareVal),
            decodeRom (toBA romBs) = some r ∧
            rootTid = (if rootRaw = 0x7FFFFFFF then r.nodes.size - 1 else rootRaw) ∧
            rootTid < r.nodes.size ∧
            romToResolvedTy? r rootTid = some ty ∧
            vmRunExact r (toBA wbs) rootTid = some tape ∧
            decodeExact ty (toBA wbs) = some v ∧
            encode ty v = toBA wbs ∧
            encodeTapeNodes (toBA wbs) tape = some (toBA wbs) ∧
            (if emitTape then
              rc.toNat = tape.length ∧
              3 * tape.length ≤ ws'.length ∧
              bytesOf (t := i64) (ws'.take (3 * tape.length)) =
                (tapeNodesToBytes tape).data.toList
             else rc = 0#64)) →
        (∀ (r : BareRom) (ty : ResolvedTy),
          decodeRom (toBA romBs) = some r →
          let rootTid := if rootRaw = 0x7FFFFFFF then r.nodes.size - 1 else rootRaw
          rootTid < r.nodes.size →
          romToResolvedTy? r rootTid = some ty →
          wbs.length ≤ 0x0FFFFFFF →
          r.nodes.size ≤ workWords →
          vmScratchWords r wbs.length ≤ workWords →
          (∀ tape, vmRunExact r (toBA wbs) rootTid = some tape →
            emitTape → vmScratchWords r wbs.length + 3 * tape.length ≤ workWords) →
          rc = 0xFFFFFFFFFFFFFFFF#64 → decodeExact ty (toBA wbs) = none) →
        wp Γ Q X (k (rc, ())) m') :
    wp Γ Q X (Expr.call (as := [i64, i64, i64, i64, i64, i64]) (bs := [i64]) "bare_vm_exec"
      (Arg.var rom, Arg.var romLen, Arg.var wire, Arg.var wireLen, Arg.var work, Arg.var cfg, ())
      k) m := by
  dsimp only [wp, vals, Arg.val]
  exact ⟨_, X, hFn (rom, romLen, wire, wireLen, work, cfg, ()) m _ _
    ⟨romBs, wbs, ws, R, hm, hrLen, hwLen, hfitR, hfitW, hww, hws, hcont⟩,
    fun _ _ h => h, fun _ _ _ _ h => h⟩

/-! ## 2. Work-Stack Encoding (`frameWords`, `StkEnc`) & Array Helpers (`<= std3`) -/

/-- Exact 4-word C0 representation of one `VmFrame`. -/
@[expose] def frameWords : VmFrame → BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64
  | .val tid => (0#64, BitVec.ofNat 64 tid, 0#64, 0#64)
  | .list etid rem => (1#64, BitVec.ofNat 64 etid, BitVec.ofNat 64 rem, 0#64)
  | .struct_ stid foff rem =>
      (2#64, BitVec.ofNat 64 foff, BitVec.ofNat 64 rem, BitVec.ofNat 64 stid)
  | .map _ foff rem kbase =>
      (3#64, BitVec.ofNat 64 foff, BitVec.ofNat 64 rem, BitVec.ofNat 64 kbase)

/-- Stack encoding invariant: `fs` (head = top) is stored bottom-up in `stk[0 .. 4 * fs.length)`. -/
@[expose] def StkEnc (stk : List (BitVec 64)) (fs : List VmFrame) : Prop :=
  4 * fs.length ≤ stk.length ∧
  ∀ idx, (h : idx < fs.length) →
    let f := fs[fs.length - 1 - idx]'(Nat.lt_of_le_of_lt (Nat.sub_le _ _)
      (Nat.sub_lt (Nat.lt_of_le_of_lt (Nat.zero_le _) h) Nat.one_pos))
    let w := frameWords f
    stk.getD (4 * idx) 0#64 = w.1 ∧
    stk.getD (4 * idx + 1) 0#64 = w.2.1 ∧
    stk.getD (4 * idx + 2) 0#64 = w.2.2.1 ∧
    stk.getD (4 * idx + 3) 0#64 = w.2.2.2

private theorem nat_mul4_lt_len {n k len : Nat} (h : 4 * (n + 1) ≤ len) (hk : k < 4) :
    4 * n + k < len :=
  Nat.lt_of_lt_of_le (Nat.add_lt_add_left hk (4 * n)) (Nat.mul_succ 4 n ▸ h)
private theorem nat_mul4_ne0 {i j k2 : Nat} (hij : i < j) : 4 * i ≠ 4 * j + k2 :=
  Nat.ne_of_lt (Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left hij (by decide))
    (Nat.le_add_right _ _))
private theorem nat_mul4_ne1 {i j k1 k2 : Nat} (hij : i < j) (hk1 : k1 < 4) :
    4 * i + k1 ≠ 4 * j + k2 :=
  Nat.ne_of_lt (Nat.lt_of_lt_of_le (nat_mul4_lt_len (Nat.mul_le_mul_left 4 hij) hk1)
    (Nat.le_add_right _ _))
private theorem nat_add_ne_add {a k1 k2 : Nat} (h : k1 ≠ k2) : a + k1 ≠ a + k2 :=
  fun he => h (Nat.add_left_cancel he)
private theorem nat_ne_add_pos {a k : Nat} (h : 0 < k) : a ≠ a + k :=
  Nat.ne_of_lt (Nat.lt_add_of_pos_right h)
private theorem nat_rev_idx {n idx : Nat} (h : idx < n) :
    n + 1 - 1 - idx = n - 1 - idx + 1 := by
  rw [Nat.add_sub_cancel, Nat.sub_right_comm, Nat.sub_add_cancel (Nat.sub_pos_of_lt h)]
private theorem nat_rev_top (n : Nat) : n + 1 - 1 - n = 0 := by
  rw [Nat.add_sub_cancel, Nat.sub_self]
private theorem nat_le_take_drop {a b c : Nat} (h : a + b ≤ c) : b ≤ c - a :=
  Nat.le_sub_of_add_le (Nat.add_comm b a ▸ h)

private theorem stkEnc_set_keep {stk : List (BitVec 64)} {n k : Nat} {v : BitVec 64}
    {fs : List VmFrame} (hn : fs.length ≤ n) (h : StkEnc stk fs) :
    StkEnc (stk.set (4 * n + k) v) fs := by
  rcases h with ⟨hlen, hall⟩
  refine ⟨by rw [List.length_set]; exact hlen, fun idx hidx => ?_⟩
  have hlt : idx < n := Nat.lt_of_lt_of_le hidx hn
  have hr := hall idx hidx
  exact ⟨by rw [getD0_set_ne _ _ _ _ (nat_mul4_ne0 hlt)]; exact hr.1,
    by rw [getD0_set_ne _ _ _ _ (nat_mul4_ne1 hlt (by decide))]; exact hr.2.1,
    by rw [getD0_set_ne _ _ _ _ (nat_mul4_ne1 hlt (by decide))]; exact hr.2.2.1,
    by rw [getD0_set_ne _ _ _ _ (nat_mul4_ne1 hlt (by decide))]; exact hr.2.2.2⟩

private theorem stkEnc_cons_of_tail {stk : List (BitVec 64)} {f : VmFrame} {rest : List VmFrame}
    (hbd : 4 * (rest.length + 1) ≤ stk.length) (htail : StkEnc stk rest)
    (h0 : stk.getD (4 * rest.length) 0#64 = (frameWords f).1)
    (h1 : stk.getD (4 * rest.length + 1) 0#64 = (frameWords f).2.1)
    (h2 : stk.getD (4 * rest.length + 2) 0#64 = (frameWords f).2.2.1)
    (h3 : stk.getD (4 * rest.length + 3) 0#64 = (frameWords f).2.2.2) :
    StkEnc stk (f :: rest) := by
  refine ⟨hbd, fun idx hidx => ?_⟩
  simp only [List.length_cons] at hidx ⊢
  by_cases htop : idx = rest.length
  · subst htop; simp only [nat_rev_top, List.getElem_cons_zero]; exact ⟨h0, h1, h2, h3⟩
  · have hlt : idx < rest.length := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hidx) htop
    simp only [nat_rev_idx hlt, List.getElem_cons_succ]; exact htail.2 idx hlt

theorem stkEnc_top {stk : List (BitVec 64)} {f : VmFrame} {rest : List VmFrame}
    (h : StkEnc stk (f :: rest)) :
    let top := 4 * rest.length
    top + 3 < stk.length ∧
    stk.getD top 0#64 = (frameWords f).1 ∧
    stk.getD (top + 1) 0#64 = (frameWords f).2.1 ∧
    stk.getD (top + 2) 0#64 = (frameWords f).2.2.1 ∧
    stk.getD (top + 3) 0#64 = (frameWords f).2.2.2 := by
  rcases h with ⟨hlen, hall⟩
  simp only [List.length_cons] at hlen hall
  have htop := hall rest.length (Nat.lt_succ_self _)
  simp only [nat_rev_top, List.getElem_cons_zero] at htop
  exact ⟨nat_mul4_lt_len hlen (by decide), htop⟩

theorem stkEnc_pop {stk : List (BitVec 64)} {f : VmFrame} {rest : List VmFrame}
    (h : StkEnc stk (f :: rest)) : StkEnc stk rest := by
  rcases h with ⟨hlen, hall⟩
  simp only [List.length_cons] at hlen hall
  refine ⟨Nat.le_trans (Nat.mul_le_mul_left 4 (Nat.le_succ _)) hlen, fun idx hidx => ?_⟩
  have hr := hall idx (Nat.lt_succ_of_lt hidx)
  simp only [nat_rev_idx hidx, List.getElem_cons_succ] at hr
  exact hr

theorem stkEnc_set4 {stk : List (BitVec 64)} {fs : List VmFrame} {f : VmFrame}
    (h : StkEnc stk fs) (hbd : 4 * (fs.length + 1) ≤ stk.length) :
    let top := 4 * fs.length
    let w := frameWords f
    let stk' :=
      (((stk.set top w.1).set (top + 1) w.2.1).set (top + 2) w.2.2.1).set (top + 3) w.2.2.2
    StkEnc stk' (f :: fs) := by
  have hlt0 : 4 * fs.length < stk.length := by
    have := nat_mul4_lt_len hbd (k := 0) (by decide); rwa [Nat.add_zero] at this
  have htail0 : StkEnc (stk.set (4 * fs.length) (frameWords f).1) fs := by
    have := stkEnc_set_keep (k := 0) (v := (frameWords f).1) (Nat.le_refl _) h
    rwa [Nat.add_zero] at this
  have htail := stkEnc_set_keep (k := 3) (v := (frameWords f).2.2.2) (Nat.le_refl _)
    (stkEnc_set_keep (k := 2) (v := (frameWords f).2.2.1) (Nat.le_refl _)
      (stkEnc_set_keep (k := 1) (v := (frameWords f).2.1) (Nat.le_refl _) htail0))
  have hlt1 : 4 * fs.length + 1 < (stk.set (4 * fs.length) (frameWords f).1).length := by
    rw [List.length_set]; exact nat_mul4_lt_len hbd (by decide)
  have hlt2 : 4 * fs.length + 2 < ((stk.set (4 * fs.length) (frameWords f).1).set
      (4 * fs.length + 1) (frameWords f).2.1).length := by
    simp only [List.length_set]; exact nat_mul4_lt_len hbd (by decide)
  have hlt3 : 4 * fs.length + 3 < (((stk.set (4 * fs.length) (frameWords f).1).set
      (4 * fs.length + 1) (frameWords f).2.1).set (4 * fs.length + 2)
      (frameWords f).2.2.1).length := by
    simp only [List.length_set]; exact nat_mul4_lt_len hbd (by decide)
  refine stkEnc_cons_of_tail (by simp only [List.length_set]; exact hbd) htail
    (by rw [getD0_set_ne _ _ _ _ (nat_ne_add_pos (by decide)),
            getD0_set_ne _ _ _ _ (nat_ne_add_pos (by decide)),
            getD0_set_ne _ _ _ _ (nat_ne_add_pos (by decide)), getD0_set_self _ _ _ hlt0])
    (by rw [getD0_set_ne _ _ _ _ (nat_add_ne_add (by decide)),
            getD0_set_ne _ _ _ _ (nat_add_ne_add (by decide)), getD0_set_self _ _ _ hlt1])
    (by rw [getD0_set_ne _ _ _ _ (nat_add_ne_add (by decide)), getD0_set_self _ _ _ hlt2])
    (getD0_set_self _ _ _ hlt3)

theorem stkEnc_replace_top {stk : List (BitVec 64)} {f f' : VmFrame} {rest : List VmFrame}
    (h : StkEnc stk (f :: rest)) :
    let top := 4 * rest.length
    let w := frameWords f'
    let stk' :=
      (((stk.set top w.1).set (top + 1) w.2.1).set (top + 2) w.2.2.1).set (top + 3) w.2.2.2
    StkEnc stk' (f' :: rest) :=
  stkEnc_set4 (stkEnc_pop h) (by simpa using h.1)

theorem stkEnc_set_top_field1 {stk : List (BitVec 64)} {f f' : VmFrame} {rest : List VmFrame}
    (h : StkEnc stk (f :: rest))
    (h0 : (frameWords f').1 = (frameWords f).1)
    (h2 : (frameWords f').2.2.1 = (frameWords f).2.2.1)
    (h3 : (frameWords f').2.2.2 = (frameWords f).2.2.2) :
    StkEnc (stk.set (4 * rest.length + 1) (frameWords f').2.1) (f' :: rest) := by
  have ht := stkEnc_top h; have hlen : 4 * (rest.length + 1) ≤ stk.length := h.1
  refine stkEnc_cons_of_tail (by rw [List.length_set]; exact hlen)
    (stkEnc_set_keep (Nat.le_refl _) (stkEnc_pop h))
    (by rw [getD0_set_ne _ _ _ _ (nat_ne_add_pos (by decide)), ht.2.1, h0])
    (getD0_set_self _ _ _ (nat_mul4_lt_len hlen (by decide)))
    (by rw [getD0_set_ne _ _ _ _ (nat_add_ne_add (by decide)), ht.2.2.2.1, h2])
    (by rw [getD0_set_ne _ _ _ _ (nat_add_ne_add (by decide)), ht.2.2.2.2, h3])

theorem stkEnc_set_top_field2 {stk : List (BitVec 64)} {f f' : VmFrame} {rest : List VmFrame}
    (h : StkEnc stk (f :: rest))
    (h0 : (frameWords f').1 = (frameWords f).1)
    (h1 : (frameWords f').2.1 = (frameWords f).2.1)
    (h3 : (frameWords f').2.2.2 = (frameWords f).2.2.2) :
    StkEnc (stk.set (4 * rest.length + 2) (frameWords f').2.2.1) (f' :: rest) := by
  have ht := stkEnc_top h; have hlen : 4 * (rest.length + 1) ≤ stk.length := h.1
  refine stkEnc_cons_of_tail (by rw [List.length_set]; exact hlen)
    (stkEnc_set_keep (Nat.le_refl _) (stkEnc_pop h))
    (by rw [getD0_set_ne _ _ _ _ (nat_ne_add_pos (by decide)), ht.2.1, h0])
    (by rw [getD0_set_ne _ _ _ _ (nat_add_ne_add (by decide)), ht.2.2.1, h1])
    (getD0_set_self _ _ _ (nat_mul4_lt_len hlen (by decide)))
    (by rw [getD0_set_ne _ _ _ _ (nat_add_ne_add (by decide)), ht.2.2.2.2, h3])

theorem stkEnc_set_top_field12 {stk : List (BitVec 64)} {f f' : VmFrame} {rest : List VmFrame}
    (h : StkEnc stk (f :: rest))
    (h0 : (frameWords f').1 = (frameWords f).1)
    (h3 : (frameWords f').2.2.2 = (frameWords f).2.2.2) :
    StkEnc ((stk.set (4 * rest.length + 1) (frameWords f').2.1).set
      (4 * rest.length + 2) (frameWords f').2.2.1) (f' :: rest) := by
  have ht := stkEnc_top h; have hlen : 4 * (rest.length + 1) ≤ stk.length := h.1
  refine stkEnc_cons_of_tail (by simp only [List.length_set]; exact hlen)
    (stkEnc_set_keep (Nat.le_refl _) (stkEnc_set_keep (Nat.le_refl _) (stkEnc_pop h)))
    (by rw [getD0_set_ne _ _ _ _ (nat_ne_add_pos (by decide)),
            getD0_set_ne _ _ _ _ (nat_ne_add_pos (by decide)), ht.2.1, h0])
    (by rw [getD0_set_ne _ _ _ _ (nat_add_ne_add (by decide)),
            getD0_set_self _ _ _ (nat_mul4_lt_len hlen (by decide))])
    (getD0_set_self _ _ _ (by rw [List.length_set]; exact nat_mul4_lt_len hlen (by decide)))
    (by rw [getD0_set_ne _ _ _ _ (nat_add_ne_add (by decide)),
            getD0_set_ne _ _ _ _ (nat_add_ne_add (by decide)), ht.2.2.2.2, h3])

theorem stkEnc_init {stk : List (BitVec 64)} {rootTid : Nat} (hbd : 4 ≤ stk.length) :
    StkEnc ((((stk.set 0 0#64).set 1 (BitVec.ofNat 64 rootTid)).set 2 0#64).set 3 0#64)
      [.val rootTid] := by
  have hempty : StkEnc stk [] := ⟨Nat.zero_le _, fun _ h => by simp at h⟩
  simpa [frameWords] using stkEnc_set4 hempty (f := .val rootTid) (by simpa using hbd)

/-! ## 3. Work-Buffer Carving & Flat Tape Serialization (`<= std3`) -/

theorem work_carve {work : BitVec 64} {ws : List (BitVec 64)}
    {tapeWlim stackCap wireLen : Nat} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (array (t := i64) work ws ⋆ R) m)
    (hbd : tapeWlim + (4 + 4 * stackCap + 4 * wireLen) ≤ ws.length) :
    let tmp4 := work + BitVec.ofNat 64 (8 * tapeWlim)
    let stk := tmp4 + BitVec.ofNat 64 (8 * 4)
    let kdescs := stk + BitVec.ofNat 64 (8 * (4 * stackCap))
    let stmp := kdescs + BitVec.ofNat 64 (8 * (2 * wireLen))
    let tail := stmp + BitVec.ofNat 64 (8 * (2 * wireLen))
    ∃ wsTape wsTmp4 wsStk wsKdescs wsStmp wsTail : List (BitVec 64),
      wsTape.length = tapeWlim ∧ wsTmp4.length = 4 ∧ wsStk.length = 4 * stackCap ∧
      wsKdescs.length = 2 * wireLen ∧ wsStmp.length = 2 * wireLen ∧
      wsTail.length = ws.length - (tapeWlim + (4 + 4 * stackCap + 4 * wireLen)) ∧
      (array64 work wsTape ⋆ array64 tmp4 wsTmp4 ⋆ array64 stk wsStk ⋆
        array64 kdescs wsKdescs ⋆ array64 stmp wsStmp ⋆ array64 tail wsTail ⋆ R) m := by
  let r1 := ws.drop tapeWlim
  let r2 := r1.drop 4
  let r3 := r2.drop (4 * stackCap)
  let r4 := r3.drop (2 * wireLen)
  have h4w : 4 * wireLen = 2 * wireLen + 2 * wireLen := by rw [← Nat.add_mul]
  have hbd2 : 4 + 4 * stackCap + 4 * wireLen ≤ ws.length - tapeWlim := nat_le_take_drop hbd
  have hbd3 : 4 * stackCap + 4 * wireLen ≤ ws.length - tapeWlim - 4 :=
    nat_le_take_drop (Nat.add_assoc 4 _ _ ▸ hbd2)
  have hbd4 : 2 * wireLen + 2 * wireLen ≤ ws.length - tapeWlim - 4 - 4 * stackCap :=
    h4w ▸ nat_le_take_drop hbd3
  have hl1 : (ws.take tapeWlim).length = tapeWlim :=
    List.length_take_of_le (Nat.le_trans (Nat.le_add_right _ _) hbd)
  have hl2 : (r1.take 4).length = 4 := List.length_take_of_le (by
    rw [List.length_drop]; exact Nat.le_trans (Nat.le_add_right _ _) (Nat.add_assoc 4 _ _ ▸ hbd2))
  have hl3 : (r2.take (4 * stackCap)).length = 4 * stackCap := List.length_take_of_le (by
    simp only [r2, r1, List.length_drop]; exact Nat.le_trans (Nat.le_add_right _ _) hbd3)
  have hl4 : (r3.take (2 * wireLen)).length = 2 * wireLen := List.length_take_of_le (by
    simp only [r3, r2, r1, List.length_drop]; exact Nat.le_trans (Nat.le_add_right _ _) hbd4)
  have hl5 : (r4.take (2 * wireLen)).length = 2 * wireLen := List.length_take_of_le (by
    simp only [r4, r3, r2, r1, List.length_drop]; exact nat_le_take_drop hbd4)
  have hl6 : (r4.drop (2 * wireLen)).length =
      ws.length - (tapeWlim + (4 + 4 * stackCap + 4 * wireLen)) := by
    simp only [r4, r3, r2, r1, List.length_drop, Nat.sub_sub, Nat.add_assoc, h4w]
  have h1 := array64_append work (ws.take tapeWlim) r1
  have h2 := array64_append (work + BitVec.ofNat 64 (8 * tapeWlim)) (r1.take 4) r2
  have h3 := array64_append (work + BitVec.ofNat 64 (8 * tapeWlim) + BitVec.ofNat 64 (8 * 4))
    (r2.take (4 * stackCap)) r3
  have h4 := array64_append (work + BitVec.ofNat 64 (8 * tapeWlim) + BitVec.ofNat 64 (8 * 4) +
    BitVec.ofNat 64 (8 * (4 * stackCap))) (r3.take (2 * wireLen)) r4
  have h5 := array64_append (work + BitVec.ofNat 64 (8 * tapeWlim) + BitVec.ofNat 64 (8 * 4) +
    BitVec.ofNat 64 (8 * (4 * stackCap)) + BitVec.ofNat 64 (8 * (2 * wireLen)))
    (r4.take (2 * wireLen)) (r4.drop (2 * wireLen))
  rw [List.take_append_drop, hl1] at h1; rw [List.take_append_drop, hl2] at h2
  rw [List.take_append_drop, hl3] at h3; rw [List.take_append_drop, hl4] at h4
  rw [List.take_append_drop, hl5] at h5
  refine ⟨ws.take tapeWlim, r1.take 4, r2.take (4 * stackCap),
    r3.take (2 * wireLen), r4.take (2 * wireLen), r4.drop (2 * wireLen),
    hl1, hl2, hl3, hl4, hl5, hl6, ?_⟩
  rw [← array64_eq_array, h1, h2, h3, h4, h5] at hm; fperm hm

theorem work_reassemble {work : BitVec 64}
    {wsTape wsTmp4 wsStk wsKdescs wsStmp wsTail : List (BitVec 64)}
    {tapeWlim stackCap wireLen totalLen : Nat} {R : Mem 64 → Prop} {m : Mem 64}
    (h1 : wsTape.length = tapeWlim) (h2 : wsTmp4.length = 4)
    (h3 : wsStk.length = 4 * stackCap) (h4 : wsKdescs.length = 2 * wireLen)
    (h5 : wsStmp.length = 2 * wireLen)
    (h6 : wsTail.length = totalLen - (tapeWlim + (4 + 4 * stackCap + 4 * wireLen)))
    (hbd : tapeWlim + (4 + 4 * stackCap + 4 * wireLen) ≤ totalLen)
    (hm : (array64 work wsTape ⋆
      array64 (work + BitVec.ofNat 64 (8 * tapeWlim)) wsTmp4 ⋆
      array64 (work + BitVec.ofNat 64 (8 * tapeWlim) + BitVec.ofNat 64 (8 * 4)) wsStk ⋆
      array64 (work + BitVec.ofNat 64 (8 * tapeWlim) + BitVec.ofNat 64 (8 * 4) +
        BitVec.ofNat 64 (8 * (4 * stackCap))) wsKdescs ⋆
      array64 (work + BitVec.ofNat 64 (8 * tapeWlim) + BitVec.ofNat 64 (8 * 4) +
        BitVec.ofNat 64 (8 * (4 * stackCap)) + BitVec.ofNat 64 (8 * (2 * wireLen))) wsStmp ⋆
      array64 (work + BitVec.ofNat 64 (8 * tapeWlim) + BitVec.ofNat 64 (8 * 4) +
        BitVec.ofNat 64 (8 * (4 * stackCap)) + BitVec.ofNat 64 (8 * (2 * wireLen)) +
        BitVec.ofNat 64 (8 * (2 * wireLen))) wsTail ⋆ R) m) :
    let ws' := wsTape ++ wsTmp4 ++ wsStk ++ wsKdescs ++ wsStmp ++ wsTail
    ws'.length = totalLen ∧ ws'.take tapeWlim = wsTape ∧
      (array (t := i64) work ws' ⋆ R) m := by
  have hlen : (wsTape ++ wsTmp4 ++ wsStk ++ wsKdescs ++ wsStmp ++ wsTail).length = totalLen := by
    have h4w : 2 * wireLen + 2 * wireLen = 4 * wireLen := (Nat.add_mul 2 2 wireLen).symm
    simp only [List.length_append, h1, h2, h3, h4, h5, h6]
    rw [Nat.add_assoc (tapeWlim + 4 + 4 * stackCap), h4w, Nat.add_assoc tapeWlim 4,
      Nat.add_assoc tapeWlim (4 + 4 * stackCap), Nat.add_sub_of_le hbd]
  have htake : (wsTape ++ wsTmp4 ++ wsStk ++ wsKdescs ++ wsStmp ++ wsTail).take tapeWlim =
      wsTape := by
    simp only [List.append_assoc]; rw [List.take_left' h1]
  refine ⟨hlen, htake, ?_⟩
  have hA := array64_append work wsTape (wsTmp4 ++ (wsStk ++ (wsKdescs ++ (wsStmp ++ wsTail))))
  have hB := array64_append (work + BitVec.ofNat 64 (8 * tapeWlim))
    wsTmp4 (wsStk ++ (wsKdescs ++ (wsStmp ++ wsTail)))
  have hC := array64_append (work + BitVec.ofNat 64 (8 * tapeWlim) + BitVec.ofNat 64 (8 * 4))
    wsStk (wsKdescs ++ (wsStmp ++ wsTail))
  have hD := array64_append (work + BitVec.ofNat 64 (8 * tapeWlim) + BitVec.ofNat 64 (8 * 4) +
    BitVec.ofNat 64 (8 * (4 * stackCap))) wsKdescs (wsStmp ++ wsTail)
  have hE := array64_append (work + BitVec.ofNat 64 (8 * tapeWlim) + BitVec.ofNat 64 (8 * 4) +
    BitVec.ofNat 64 (8 * (4 * stackCap)) + BitVec.ofNat 64 (8 * (2 * wireLen))) wsStmp wsTail
  rw [h1] at hA; rw [h2] at hB; rw [h3] at hC; rw [h4] at hD; rw [h5] at hE
  rw [← array64_eq_array]
  simp only [List.append_assoc]
  rw [hA, hB, hC, hD, hE]
  fperm hm

private theorem toBytes8_bv64_eq_encodeU64 (u : UInt64) :
    Int.toBytes 8 u.toBitVec.toInt = (encodeU64 u).data.toList := by
  rw [BytesWord.int_toBytes8_eq_u64ToBytesLE]
  simp [BytesWord.u64ToBytesLE, BytesWord.byteOf_eq_ofNat, encodeU64, encodeFixedLE,
    encodeFixedLENat, Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul]

private theorem tapeNodesToBytes_append (xs ys : List TapeNode) :
    tapeNodesToBytes (xs ++ ys) = tapeNodesToBytes xs ++ tapeNodesToBytes ys := by
  induction xs with
  | nil => simp [tapeNodesToBytes]
  | cons x rest ih =>
    simp only [List.cons_append, tapeNodesToBytes, ih, ByteArray.append_assoc]

private theorem bytesOf64_tapeNodes_append {ws : List (BitVec 64)} {emitted : List TapeNode}
    {tn : TapeNode}
    (hbd : 3 * emitted.length + 3 ≤ ws.length)
    (hpre : bytesOf (t := i64) (ws.take (3 * emitted.length)) =
      (tapeNodesToBytes emitted).data.toList) :
    let k := 3 * emitted.length
    let ws' := ((ws.set k tn.kind.toBitVec).set (k + 1) tn.a.toBitVec).set (k + 2) tn.b.toBitVec
    bytesOf (t := i64) (ws'.take (3 * (emitted ++ [tn]).length)) =
      (tapeNodesToBytes (emitted ++ [tn])).data.toList := by
  intro k ws'
  have hlen : 3 * (emitted ++ [tn]).length = k + 3 := by
    rw [List.length_append, List.length_singleton, Nat.mul_succ]
  have hlenT : (ws.take k).length = k :=
    List.length_take_of_le (Nat.le_trans (Nat.le_add_right k 3) hbd)
  have hbdK : k + 3 ≤ ws.length := hbd
  have htakeEq : ws'.take (k + 3) =
      ws.take k ++ [tn.kind.toBitVec, tn.a.toBitVec, tn.b.toBitVec] := by
    apply List.ext_getElem
    · simp only [ws', List.length_take, List.length_set, List.length_append, List.length_cons,
        List.length_nil, Nat.min_eq_left hbdK, hlenT]
    · intro i hi1 hi2
      simp only [ws', List.length_take, List.length_set, Nat.min_eq_left hbdK] at hi1
      rw [List.getElem_take]
      by_cases hlt : i < k
      · have hne2 := Nat.ne_of_gt (Nat.lt_trans hlt (Nat.lt_add_of_pos_right (by decide : 0 < 2)))
        rw [List.getElem_set_ne hne2, List.getElem_set_ne (Nat.ne_of_gt (Nat.lt_succ_of_lt hlt)),
            List.getElem_set_ne (Nat.ne_of_gt hlt),
            List.getElem_append_left (hlenT.symm ▸ hlt), List.getElem_take]
      · have hge : k ≤ i := Nat.le_of_not_lt hlt
        rw [List.getElem_append_right (hlenT.symm ▸ hge)]
        simp only [hlenT]
        rcases Nat.eq_or_lt_of_le hge with rfl | hgt0
        · rw [List.getElem_set_ne (Nat.ne_of_gt (Nat.lt_add_of_pos_right (by decide))),
              List.getElem_set_ne (Nat.ne_of_gt (Nat.lt_succ_self _)), List.getElem_set_self]
          simp only [Nat.sub_self, List.getElem_cons_zero]
        · rcases Nat.eq_or_lt_of_le hgt0 with rfl | hgt1
          · rw [List.getElem_set_ne (Nat.ne_of_gt (Nat.lt_succ_self _)), List.getElem_set_self]
            simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel_left, List.getElem_cons_succ,
              List.getElem_cons_zero]
          · have hi2Eq : i = k + 2 := Nat.le_antisymm (Nat.le_of_lt_succ hi1) hgt1
            subst hi2Eq; rw [List.getElem_set_self]
            simp only [Nat.add_sub_cancel_left, List.getElem_cons_succ, List.getElem_cons_zero]
  rw [hlen, htakeEq, bytesOf64_append, hpre, tapeNodesToBytes_append]
  have hbaApp : ∀ a b : ByteArray, (a ++ b).data.toList = a.data.toList ++ b.data.toList := by
    intro a b
    refine List.ext_getElem (by rw [List.length_append]; exact ByteArray.size_append)
      fun i hi _ => ?_
    change (a ++ b)[i]'hi = _
    by_cases h : i < a.size
    · rw [ByteArray.getElem_append_left h, List.getElem_append_left h]; rfl
    · have hge := Nat.le_of_not_lt h
      rw [ByteArray.getElem_append_right hge, List.getElem_append_right hge]; rfl
  rw [hbaApp]; congr 1
  simp only [tapeNodesToBytes, tapeNodeToBytes, ByteArray.append_empty, hbaApp]
  change Int.toBytes 8 tn.kind.toBitVec.toInt ++
    (Int.toBytes 8 tn.a.toBitVec.toInt ++ (Int.toBytes 8 tn.b.toBitVec.toInt ++ [])) = _
  rw [List.append_nil, toBytes8_bv64_eq_encodeU64, toBytes8_bv64_eq_encodeU64,
      toBytes8_bv64_eq_encodeU64, List.append_assoc]

/-! ## 4. Abstract VM Step Advancement & Completeness Lemmas (`<= std3`) -/

private theorem vmRunFuel_step_some {r : BareRom} {wire : ByteArray} {fuel pos pos' : Nat}
    {ks ks' : List (Nat × Nat)} {fs fs' : List VmFrame} {tn? : Option TapeNode}
    (hfuel : 0 < fuel) (hne : fs ≠ [])
    (hstep : vmStep r wire pos ks fs = some (pos', ks', fs', tn?)) :
    vmRunFuel r wire fuel pos ks fs =
      (vmRunFuel r wire (fuel - 1) pos' ks' fs').map fun (ep, rest) =>
        match tn? with | some tn => (ep, tn :: rest) | none => (ep, rest) := by
  cases fuel with
  | zero => exact absurd hfuel (Nat.lt_irrefl _)
  | succ f' =>
    cases fs with
    | nil => exact absurd rfl hne
    | cons _ _ =>
      simp only [Nat.add_sub_cancel, vmRunFuel, hstep]
      cases vmRunFuel r wire f' pos' ks' fs' with
      | none => rfl | some _ => cases tn? <;> rfl

theorem vmRunFuel_step_none {r : BareRom} {wire : ByteArray} {fuel pos : Nat}
    {ks : List (Nat × Nat)} {fs : List VmFrame}
    (hfuel : 0 < fuel) (hne : fs ≠ []) (hstep : vmStep r wire pos ks fs = none) :
    vmRunFuel r wire fuel pos ks fs = none := by
  cases fuel with
  | zero => exact absurd hfuel (Nat.lt_irrefl _)
  | succ _ => cases fs with | nil => exact absurd rfl hne | cons _ _ => simp [vmRunFuel, hstep]

theorem vm_step_advance {r : BareRom} {wbs : List UInt8} {rootTid fuel pos pos' : Nat}
    {ks ks' : List (Nat × Nat)} {fs fs' : List VmFrame} {emitted : List TapeNode}
    {tn? : Option TapeNode}
    (hwf : r.Wf) (hfitW : wbs.length < 2 ^ 60)
    (hst : VmStateWf r (toBA wbs) pos ks fs)
    (hfuel : stackWeight (wbs.length + r.fields.size + 2) r fs < fuel)
    (hne : fs ≠ [])
    (hrun : vmRunAt r (toBA wbs) rootTid 0 =
      (vmRunFuel r (toBA wbs) fuel pos ks fs).map fun (ep, rest) => (ep, emitted ++ rest))
    (hstep : vmStep r (toBA wbs) pos ks fs = some (pos', ks', fs', tn?)) :
    VmStateWf r (toBA wbs) pos' ks' fs' ∧
    stackWeight (wbs.length + r.fields.size + 2) r fs' <
      stackWeight (wbs.length + r.fields.size + 2) r fs ∧
    stackWeight (wbs.length + r.fields.size + 2) r fs' < fuel - 1 ∧
    vmRunAt r (toBA wbs) rootTid 0 =
      (vmRunFuel r (toBA wbs) (fuel - 1) pos' ks' fs').map fun (ep, rest) =>
        (ep, (match tn? with | some tn => emitted ++ [tn] | none => emitted) ++ rest) := by
  obtain ⟨hst', hlt⟩ := vmStep_wf_and_weight hwf
    (by rw [toBA_size]; exact Nat.lt_trans hfitW (by decide)) hst hstep
  rw [toBA_size] at hlt
  refine ⟨hst', hlt, Nat.lt_sub_of_add_lt (Nat.lt_of_le_of_lt hlt hfuel), ?_⟩
  rw [hrun, vmRunFuel_step_some (Nat.lt_of_le_of_lt (Nat.zero_le _) hfuel) hne hstep]
  cases vmRunFuel r (toBA wbs) (fuel - 1) pos' ks' fs' with
  | none => rfl | some _ => cases tn? with | none => rfl | some _ => simp [List.append_assoc]

theorem vm_step_none_decodeExact_none {r : BareRom} {wbs : List UInt8}
    {rootTid fuel pos : Nat} {ks : List (Nat × Nat)} {fs : List VmFrame}
    {emitted : List TapeNode} {ty : ResolvedTy}
    (hwf : r.Wf) (hroot : rootTid < r.nodes.size) (hty : romToResolvedTy? r rootTid = some ty)
    (hfitW : wbs.length < 2 ^ 60)
    (hfuel : 0 < fuel) (hne : fs ≠ [])
    (hrun : vmRunAt r (toBA wbs) rootTid 0 =
      (vmRunFuel r (toBA wbs) fuel pos ks fs).map fun (ep, rest) => (ep, emitted ++ rest))
    (hstep : vmStep r (toBA wbs) pos ks fs = none) :
    decodeExact ty (toBA wbs) = none := by
  have hnone : vmRunExact r (toBA wbs) rootTid = none := by
    unfold vmRunExact
    rw [hrun, vmRunFuel_step_none hfuel hne hstep]; rfl
  exact (vmRunExact_refines_decodeExact hwf hroot hty (toBA wbs)
    (by rw [toBA_size]; exact Nat.lt_trans hfitW (by decide))).2.mp hnone

private theorem vm_emit_overflow_decodeExact_none {r : BareRom} {wbs : List UInt8}
    {rootTid fuel pos workWords tapeWlim : Nat} {ks : List (Nat × Nat)} {fs : List VmFrame}
    {emitted : List TapeNode} {tn : TapeNode} {ty : ResolvedTy}
    (hwf : r.Wf) (hroot : rootTid < r.nodes.size) (hty : romToResolvedTy? r rootTid = some ty)
    (hfitW : wbs.length < 2 ^ 60)
    (hlim : tapeWlim = workWords - vmScratchWords r wbs.length)
    (_hscr : vmScratchWords r wbs.length ≤ workWords)
    (hov : ¬ (3 * emitted.length + 3 ≤ tapeWlim))
    (hcapTape : ∀ tape, vmRunExact r (toBA wbs) rootTid = some tape →
      vmScratchWords r wbs.length + 3 * tape.length ≤ workWords)
    (hrun : vmRunAt r (toBA wbs) rootTid 0 =
      (vmRunFuel r (toBA wbs) fuel pos ks fs).map fun (ep, rest) =>
        (ep, (emitted ++ [tn]) ++ rest)) :
    decodeExact ty (toBA wbs) = none := by
  have href := vmRunExact_refines_decodeExact hwf hroot hty (toBA wbs)
    (by rw [toBA_size]; exact Nat.lt_trans hfitW (by decide))
  apply href.2.mp
  cases hex : vmRunExact r (toBA wbs) rootTid with
  | none => rfl
  | some tape =>
    exfalso; have hbd := hcapTape tape hex; unfold vmRunExact at hex; rw [hrun] at hex
    cases hf : vmRunFuel r (toBA wbs) fuel pos ks fs with
    | none => simp [hf] at hex
    | some p =>
      simp only [hf, Option.map_some] at hex
      by_cases heq : p.1 == (toBA wbs).size
      · simp only [heq, ↓reduceIte, Option.some.injEq] at hex; subst hex
        simp only [List.length_append, List.length_singleton] at hbd
        have h3 : 3 * emitted.length + 3 ≤ 3 * (emitted.length + 1 + p.2.length) := by
          rw [Nat.mul_add, Nat.mul_succ]; exact Nat.le_add_right _ _
        exact hov (hlim ▸ Nat.le_trans h3 (nat_le_take_drop hbd))
      · simp [heq] at hex

/-! ## 5. Byte-Buffer ↔ `u64`-Array Bridge for Top-Level Wrappers (`<= std3`) -/

theorem bytes_to_array64_split {work : BitVec 64} {wb : List UInt8} {ww : Nat}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (bytes work wb ⋆ R) m) (hww : 8 * ww ≤ wb.length) (hfit : wb.length < 2 ^ 60) :
    ∃ ws : List (BitVec 64), ws.length = ww ∧
      (array (t := i64) work ws ⋆
        bytes (work + BitVec.ofNat 64 (8 * ww)) (wb.drop (8 * ww)) ⋆ R) m := by
  have h64 : wb.length ≤ 2 ^ 64 := Nat.le_of_lt (Nat.lt_trans hfit (by decide))
  have hsp : bytes work wb =
      (bytes work (wb.take (8 * ww)) ⋆
        bytes (work + BitVec.ofNat 64 (8 * ww)) (wb.drop (8 * ww))) := by
    have e := Mem.At_append_sep (wb.take (8 * ww)) (wb.drop (8 * ww)) work
      (by rw [List.length_take, List.length_drop, Nat.min_eq_left hww, Nat.add_sub_of_le hww]
          exact h64)
    rw [List.take_append_drop, List.length_take, Nat.min_eq_left hww] at e; exact e
  rw [hsp] at hm
  obtain ⟨ws, hwsLen, hbw⟩ := exists_words64 ww (wb.take (8 * ww)) (List.length_take_of_le hww)
  refine ⟨ws, hwsLen, ?_⟩
  have h8ws : 8 * ws.length ≤ 2 ^ 64 := by rw [hwsLen]; exact Nat.le_trans hww h64
  rw [← hbw, ← array64_eq_bytes work ws h8ws] at hm
  fperm hm

theorem array64_to_bytes_join {work : BitVec 64} {ws' : List (BitVec 64)} {tail : List UInt8}
    {ww : Nat} {R : Mem 64 → Prop} {m : Mem 64}
    (hws : ws'.length = ww) (hfit : 8 * ww + tail.length < 2 ^ 60)
    (hm : (array (t := i64) work ws' ⋆ bytes (work + BitVec.ofNat 64 (8 * ww)) tail ⋆ R) m) :
    let wb' := bytesOf (t := i64) ws' ++ tail
    wb'.length = 8 * ww + tail.length ∧ (bytes work wb' ⋆ R) m := by
  have hlen1 : (bytesOf (t := i64) ws').length = 8 * ww := by rw [bytesOf64_length, hws]
  have h64 : 8 * ww + tail.length ≤ 2 ^ 64 := Nat.le_of_lt (Nat.lt_trans hfit (by decide))
  refine ⟨by rw [List.length_append, hlen1], ?_⟩
  rw [array64_eq_bytes work ws' (by rw [hws]; exact Nat.le_trans (Nat.le_add_right _ _) h64)] at hm
  have e := Mem.At_append_sep (bytesOf (t := i64) ws') tail work (hlen1.symm ▸ h64)
  rw [hlen1] at e
  change (Eq ((bytesOf (t := i64) ws' ++ tail).At work) ⋆ R) m
  rw [e]; dsimp only [bytes] at hm; fperm hm

theorem bytesOf64_take_eq {ws' : List (BitVec 64)} {tail : List UInt8} {k : Nat}
    (hk : k ≤ ws'.length) :
    (bytesOf (t := i64) ws' ++ tail).take (8 * k) = bytesOf (t := i64) (ws'.take k) := by
  have hsp : ws' = ws'.take k ++ ws'.drop k := (List.take_append_drop k ws').symm
  conv => lhs; rw [hsp, bytesOf64_append, List.append_assoc]
  have hlen : (bytesOf (t := i64) (ws'.take k)).length = 8 * k := by
    rw [bytesOf64_length, List.length_take, Nat.min_eq_left hk]
  exact List.take_left' hlen

/-! ## 6. Reusable `bare_emit_tape` Continuation Handler (`<= std3`) -/

theorem vm_emit_tape_step {Γ : Env} {Q : Post [i64]} {X : XPost}
    {r : BareRom} {wbs : List UInt8} {romBs : List UInt8}
    {wsTape wsTmp4 wsStk wsKdescs wsStmp wsTail : List (BitVec 64)}
    {emitted : List TapeNode} {tn : TapeNode} {fs' : List VmFrame} {ks' : List (Nat × Nat)}
    {rom wire work twpos twlim tnodes emitTapeVal : Val i64}
    {workWords rootTid stackCap tapeWlim totalLen fuel pos' : Nat}
    {R : Mem 64 → Prop} {m : Mem 64}
    {Jcont : Tup Val [i64, i64] → Mem 64 → Prop}
    {k : Tup Val [i64] → Expr Val Cont [i64]}
    (hET : Γ.Has "bare_emit_tape" emitTapeSpec)
    (hm : (bytes rom romBs ⋆ bytes wire wbs ⋆ array64 work wsTape ⋆
      array64 (work + BitVec.ofNat 64 (8 * tapeWlim)) wsTmp4 ⋆
      array64 (work + BitVec.ofNat 64 (8 * tapeWlim) + BitVec.ofNat 64 (8 * 4)) wsStk ⋆
      array64 (work + BitVec.ofNat 64 (8 * tapeWlim) + BitVec.ofNat 64 (8 * 4) +
        BitVec.ofNat 64 (8 * (4 * stackCap))) wsKdescs ⋆
      array64 (work + BitVec.ofNat 64 (8 * tapeWlim) + BitVec.ofNat 64 (8 * 4) +
        BitVec.ofNat 64 (8 * (4 * stackCap)) + BitVec.ofNat 64 (8 * (2 * wbs.length))) wsStmp ⋆
      array64 (work + BitVec.ofNat 64 (8 * tapeWlim) + BitVec.ofNat 64 (8 * 4) +
        BitVec.ofNat 64 (8 * (4 * stackCap)) + BitVec.ofNat 64 (8 * (2 * wbs.length)) +
        BitVec.ofNat 64 (8 * (2 * wbs.length))) wsTail ⋆ R) m)
    (hwf : r.Wf) (hroot : rootTid < r.nodes.size)
    (hfitW : wbs.length < 2 ^ 60)
    (h1 : wsTape.length = tapeWlim) (h2 : wsTmp4.length = 4)
    (h3 : wsStk.length = 4 * stackCap) (h4 : wsKdescs.length = 2 * wbs.length)
    (h5 : wsStmp.length = 2 * wbs.length)
    (h6 : wsTail.length = totalLen - (tapeWlim + (4 + 4 * stackCap + 4 * wbs.length)))
    (hbd : tapeWlim + (4 + 4 * stackCap + 4 * wbs.length) ≤ totalLen) (htot : totalLen < 2 ^ 32)
    (hww : vmScratchWords r wbs.length ≤ workWords)
    (htwlimEq : twlim.toNat = tapeWlim)
    (htapeDef : tapeWlim =
      if emitTapeVal ≠ 0 then workWords - vmScratchWords r wbs.length else 0)
    (hEmitInv : if emitTapeVal ≠ 0 then
        tnodes.toNat = emitted.length ∧ twpos.toNat = 3 * emitted.length ∧
        twpos.toNat ≤ tapeWlim ∧
        bytesOf (t := i64) (wsTape.take (3 * emitted.length)) =
          (tapeNodesToBytes emitted).data.toList
      else twpos = 0#64 ∧ tnodes = 0#64)
    (hrun : vmRunAt r (toBA wbs) rootTid 0 =
      (vmRunFuel r (toBA wbs) fuel pos' ks' fs').map fun (ep, rest) =>
        (ep, (emitted ++ [tn]) ++ rest))
    (hk : ∀ res m',
      ((res = 0xFFFFFFFFFFFFFFFF#64 → Q (res, ()) m') ∧
       (res ≠ 0xFFFFFFFFFFFFFFFF#64 → Jcont (res, tnodes + 1, ()) m')) →
      wp Γ Q X (k (res, ())) m')
    (hRetFail : ∀ ws' m', ws'.length = totalLen →
      (bytes rom romBs ⋆ bytes wire wbs ⋆ array (t := i64) work ws' ⋆ R) m' →
      (∀ ty, romToResolvedTy? r rootTid = some ty →
        (∀ tape, vmRunExact r (toBA wbs) rootTid = some tape →
          emitTapeVal ≠ 0 → vmScratchWords r wbs.length + 3 * tape.length ≤ workWords) →
        decodeExact ty (toBA wbs) = none) →
      Q (0xFFFFFFFFFFFFFFFF#64, ()) m')
    (hNext : ∀ wsTape' twpos' tnodes' m',
      wsTape'.length = tapeWlim →
      (bytes rom romBs ⋆ bytes wire wbs ⋆ array64 work wsTape' ⋆
        array64 (work + BitVec.ofNat 64 (8 * tapeWlim)) wsTmp4 ⋆
        array64 (work + BitVec.ofNat 64 (8 * tapeWlim) + BitVec.ofNat 64 (8 * 4)) wsStk ⋆
        array64 (work + BitVec.ofNat 64 (8 * tapeWlim) + BitVec.ofNat 64 (8 * 4) +
          BitVec.ofNat 64 (8 * (4 * stackCap))) wsKdescs ⋆
        array64 (work + BitVec.ofNat 64 (8 * tapeWlim) + BitVec.ofNat 64 (8 * 4) +
          BitVec.ofNat 64 (8 * (4 * stackCap)) + BitVec.ofNat 64 (8 * (2 * wbs.length))) wsStmp ⋆
        array64 (work + BitVec.ofNat 64 (8 * tapeWlim) + BitVec.ofNat 64 (8 * 4) +
          BitVec.ofNat 64 (8 * (4 * stackCap)) + BitVec.ofNat 64 (8 * (2 * wbs.length)) +
          BitVec.ofNat 64 (8 * (2 * wbs.length))) wsTail ⋆ R) m' →
      (if emitTapeVal ≠ 0 then
        tnodes'.toNat = (emitted ++ [tn]).length ∧
        twpos'.toNat = 3 * (emitted ++ [tn]).length ∧
        twpos'.toNat ≤ tapeWlim ∧
        bytesOf (t := i64) (wsTape'.take (3 * (emitted ++ [tn]).length)) =
          (tapeNodesToBytes (emitted ++ [tn])).data.toList
       else twpos' = 0#64 ∧ tnodes' = 0#64) →
      Jcont (twpos', tnodes', ()) m') :
    (emitTapeVal ≠ 0 →
      wp Γ Q X (Expr.call (as := [i64, i64, i64, i64, i64, i64]) (bs := [i64]) "bare_emit_tape"
        (Arg.var work, Arg.var twpos, Arg.var twlim,
          Arg.var tn.kind.toBitVec, Arg.var tn.a.toBitVec, Arg.var tn.b.toBitVec, ()) k) m) ∧
    (emitTapeVal = 0 → Jcont (twpos, tnodes, ()) m) := by
  refine ⟨fun hne => ?_, fun heq => ?_⟩
  · simp only [eq_true hne, ↓reduceIte] at hEmitInv htapeDef
    rcases hEmitInv with ⟨htnEq, htwEq, htwLe, hbytesPre⟩
    have htwlimLt : tapeWlim < 2 ^ 32 :=
      Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_right _ _) hbd) htot
    refine call_emit_tape hET
      (R := bytes rom romBs ⋆ bytes wire wbs ⋆
        array64 (work + BitVec.ofNat 64 (8 * tapeWlim)) wsTmp4 ⋆
        array64 (work + BitVec.ofNat 64 (8 * tapeWlim) + BitVec.ofNat 64 (8 * 4)) wsStk ⋆
        array64 (work + BitVec.ofNat 64 (8 * tapeWlim) + BitVec.ofNat 64 (8 * 4) +
          BitVec.ofNat 64 (8 * (4 * stackCap))) wsKdescs ⋆
        array64 (work + BitVec.ofNat 64 (8 * tapeWlim) + BitVec.ofNat 64 (8 * 4) +
          BitVec.ofNat 64 (8 * (4 * stackCap)) + BitVec.ofNat 64 (8 * (2 * wbs.length))) wsStmp ⋆
        array64 (work + BitVec.ofNat 64 (8 * tapeWlim) + BitVec.ofNat 64 (8 * 4) +
          BitVec.ofNat 64 (8 * (4 * stackCap)) + BitVec.ofNat 64 (8 * (2 * wbs.length)) +
          BitVec.ofNat 64 (8 * (2 * wbs.length))) wsTail ⋆ R)
      (by rw [array64_eq_array] at hm; fperm hm) (htwlimEq.symm ▸ htwLe)
      (by rw [htwlimEq, h1]; exact Nat.le_refl _) (h1.symm ▸ htwlimLt) ?_
    by_cases hfit : twpos.toNat + 3 ≤ twlim.toNat
    · simp only [hfit, ↓reduceIte]
      intro m1 hm1
      refine hk _ m1 ?_
      have htw3Lt32 : twpos.toNat + 3 < 2 ^ 32 := Nat.lt_of_le_of_lt hfit (htwlimEq ▸ htwlimLt)
      have htw3Nat : (BitVec.ofNat 64 (twpos.toNat + 3)).toNat = twpos.toNat + 3 := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans htw3Lt32 (by decide))]
      have hneMax : BitVec.ofNat 64 (twpos.toNat + 3) ≠ 0xFFFFFFFFFFFFFFFF#64 := fun h => by
        have hc := congrArg BitVec.toNat h; rw [htw3Nat] at hc
        exact Nat.ne_of_lt (Nat.lt_trans htw3Lt32
          (by decide : 2 ^ 32 < (0xFFFFFFFFFFFFFFFF#64 : BitVec 64).toNat)) hc
      refine ⟨fun h => absurd h hneMax, fun _ => ?_⟩
      let wsTape' := ((wsTape.set twpos.toNat tn.kind.toBitVec).set
        (twpos.toNat + 1) tn.a.toBitVec).set (twpos.toNat + 2) tn.b.toBitVec
      have hlen' : wsTape'.length = tapeWlim := by simp [wsTape', h1]
      refine hNext wsTape' (BitVec.ofNat 64 (twpos.toNat + 3)) (tnodes + 1) m1 hlen'
        (by rw [← array64_eq_array] at hm1; fperm hm1) ?_
      simp only [eq_true hne, ↓reduceIte]
      have hem1Lt : emitted.length + 1 < 2 ^ 32 :=
        Nat.lt_of_le_of_lt (Nat.add_le_add_right
          (Nat.one_mul emitted.length ▸ Nat.mul_le_mul_right _ (by decide : 1 ≤ 3)) 1)
          (Nat.lt_of_le_of_lt (Nat.add_le_add_left (by decide : 1 ≤ 3) _) (htwEq ▸ htw3Lt32))
      have htn1 : (tnodes + 1).toNat = (emitted ++ [tn]).length := by
        rw [List.length_append, List.length_singleton, BitVec.toNat_add, htnEq]
        exact Nat.mod_eq_of_lt (Nat.lt_trans hem1Lt (by decide))
      have htw1 : (BitVec.ofNat 64 (twpos.toNat + 3)).toNat = 3 * (emitted ++ [tn]).length := by
        rw [htw3Nat, htwEq, List.length_append, List.length_singleton, Nat.mul_succ]
      refine ⟨htn1, htw1, htw3Nat.symm ▸ (htwlimEq ▸ hfit), ?_⟩
      have hbt := bytesOf64_tapeNodes_append (ws := wsTape) (emitted := emitted) (tn := tn)
        (by rw [h1, ← htwlimEq, ← htwEq]; exact hfit) hbytesPre
      simpa only [wsTape', htwEq] using hbt
    · simp only [hfit, ↓reduceIte]
      refine hk _ m ?_
      refine ⟨fun _ => ?_, fun h => absurd rfl h⟩
      obtain ⟨hwsLen, _, hreasm⟩ := work_reassemble (m := m) h1 h2 h3 h4 h5 h6 hbd
        (R := bytes rom romBs ⋆ bytes wire wbs ⋆ R) (by fperm hm)
      refine hRetFail _ m hwsLen (by fperm hreasm) fun ty hty hcapTape => ?_
      exact vm_emit_overflow_decodeExact_none hwf hroot hty hfitW htapeDef hww
        (by rw [← htwEq, ← htwlimEq]; exact hfit) (fun tape hex => hcapTape tape hex hne) hrun
  · have heq' : ¬ (emitTapeVal ≠ 0) := fun h => h heq
    simp only [eq_false heq', ↓reduceIte] at hEmitInv
    refine hNext wsTape twpos tnodes m h1 hm
      (by simp only [eq_false heq', ↓reduceIte]; exact hEmitInv)

end

end LeanQbe.T.Frontend.Bare.Vm
