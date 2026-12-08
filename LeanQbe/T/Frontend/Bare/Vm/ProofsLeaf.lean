/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Frontend.Bare.Vm.ProofsRom
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.C0

/-!
# `Bare.Vm.ProofsLeaf`: WP Proofs for Leaf Evaluator, Tape Emitter, & Tape Encoder (`<= std3`)

Verifies (`set_option framecalc.check true`, `<= std3`, `0` sorry, `0` warnings) 3 functions of
`barevm_module` and exports reusable `call_*` helpers for `ProofsExec.lean`:
* `bare_eval_leaf_wp`
* `bare_emit_tape_wp`
* `bare_encode_tape_wp`
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Frontend.Bare.Vm

open Std Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.Frontend.C0 LeanQbe.T.Frontend.Bare
open scoped LeanQbe.T.FC

public section

/-! ## 1. Reusable Call Helpers & Byte/Array Bridge Lemmas (`<= std3`) -/

theorem call_zigzag_enc {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {s : Val i64} {k : Tup Val [i64] → Expr Val Cont rs} {m : Mem 64}
    (hFn : Γ.Has "bare_zigzag_enc" zigzagEncSpec)
    (hk : wp Γ Q X (k ((zigzagEncode (Int64.ofUInt64 (UInt64.ofBitVec s))).toBitVec, ())) m) :
    wp Γ Q X (Expr.call (as := [i64]) (bs := [i64]) "bare_zigzag_enc" (Arg.var s, ()) k) m := by
  dsimp only [wp, vals, Arg.val]
  refine ⟨fun res m' => wp Γ Q X (k res) m', X, ?_, fun _ _ h => h, fun _ _ _ _ h => h⟩
  exact hFn (s, ()) m _ _ hk

theorem call_zigzag_dec {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {u : Val i64} {k : Tup Val [i64] → Expr Val Cont rs} {m : Mem 64}
    (hFn : Γ.Has "bare_zigzag_dec" zigzagDecSpec)
    (hk : wp Γ Q X (k ((zigzagDecode (UInt64.ofBitVec u)).toUInt64.toBitVec, ())) m) :
    wp Γ Q X (Expr.call (as := [i64]) (bs := [i64]) "bare_zigzag_dec" (Arg.var u, ()) k) m := by
  dsimp only [wp, vals, Arg.val]
  refine ⟨fun res m' => wp Γ Q X (k res) m', X, ?_, fun _ _ h => h, fun _ _ _ _ h => h⟩
  exact hFn (u, ()) m _ _ hk

theorem call_read_uint {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {buf pos len outVal : Val i64} {k : Tup Val [i64] → Expr Val Cont rs}
    {m : Mem 64} {bs : List UInt8} {v0 : BitVec 64} {R : Mem 64 → Prop}
    (hFn : Γ.Has "bare_read_uint" readUintSpec)
    (hm : (bytes buf bs ⋆ array (t := i64) outVal [v0] ⋆ R) m)
    (hlen : len.toNat = bs.length) (hfit : bs.length < 2 ^ 60)
    (hcont : match decodeUintAt (toBA bs) pos.toNat with
      | some (v, ep) =>
        ∀ m', (bytes buf bs ⋆ array (t := i64) outVal [v.toBitVec] ⋆ R) m' →
          wp Γ Q X (k (BitVec.ofNat 64 ep, ())) m'
      | none =>
        wp Γ Q X (k (0xFFFFFFFFFFFFFFFF#64, ())) m) :
    wp Γ Q X (Expr.call (as := [i64, i64, i64, i64]) (bs := [i64]) "bare_read_uint"
      (Arg.var buf, Arg.var pos, Arg.var len, Arg.var outVal, ()) k) m := by
  dsimp only [wp, vals, Arg.val]
  refine ⟨fun res m' => wp Γ Q X (k res) m', X, ?_, fun _ _ h => h, fun _ _ _ _ h => h⟩
  exact hFn (buf, pos, len, outVal, ()) m _ _ ⟨bs, v0, R, hm, hlen, hfit, hcont⟩

theorem call_write_uint {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {out pos cap val : Val i64} {k : Tup Val [i64] → Expr Val Cont rs}
    {m : Mem 64} {obs : List UInt8} {R : Mem 64 → Prop}
    (hFn : Γ.Has "bare_write_uint" writeUintSpec)
    (hm : (bytes out obs ⋆ R) m)
    (hcap : cap.toNat = obs.length) (hpos : pos.toNat ≤ obs.length) (hfit : obs.length < 2 ^ 60)
    (hcont : let enc := (encodeUint (UInt64.ofBitVec val)).data.toList
      if pos.toNat + enc.length ≤ obs.length then
        ∀ obs' m', obs'.length = obs.length →
          obs'.take pos.toNat = obs.take pos.toNat →
          (obs'.drop pos.toNat).take enc.length = enc →
          (bytes out obs' ⋆ R) m' →
          wp Γ Q X (k (BitVec.ofNat 64 (pos.toNat + enc.length), ())) m'
      else
        ∀ obs' m', obs'.length = obs.length → (bytes out obs' ⋆ R) m' →
          wp Γ Q X (k (0xFFFFFFFFFFFFFFFF#64, ())) m') :
    wp Γ Q X (Expr.call (as := [i64, i64, i64, i64]) (bs := [i64]) "bare_write_uint"
      (Arg.var out, Arg.var pos, Arg.var cap, Arg.var val, ()) k) m := by
  dsimp only [wp, vals, Arg.val]
  refine ⟨fun res m' => wp Γ Q X (k res) m', X, ?_, fun _ _ h => h, fun _ _ _ _ h => h⟩
  exact hFn (out, pos, cap, val, ()) m _ _ ⟨obs, R, hm, hcap, hpos, hfit, hcont⟩

theorem call_utf8_valid {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {buf pos len : Val i64} {k : Tup Val [i64] → Expr Val Cont rs}
    {m : Mem 64} {bs : List UInt8} {R : Mem 64 → Prop}
    (hFn : Γ.Has "bare_utf8_valid" utf8ValidSpec)
    (hm : (bytes buf bs ⋆ R) m) (hbd : pos.toNat + len.toNat ≤ bs.length)
    (hfit : bs.length < 2 ^ 60)
    (hcont : wp Γ Q X (k (if utf8ValidSlice (toBA bs) pos.toNat len.toNat
      then 1#64 else 0#64, ())) m) :
    wp Γ Q X (Expr.call (as := [i64, i64, i64]) (bs := [i64]) "bare_utf8_valid"
      (Arg.var buf, Arg.var pos, Arg.var len, ()) k) m := by
  dsimp only [wp, vals, Arg.val]
  refine ⟨fun res m' => wp Γ Q X (k res) m', X, ?_, fun _ _ h => h, fun _ _ _ _ h => h⟩
  exact hFn (buf, pos, len, ()) m _ _ ⟨bs, R, hm, hbd, hfit, hcont⟩

theorem call_enum_has_tag {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {rom tagsBoff off cnt tag : Val i64} {k : Tup Val [i64] → Expr Val Cont rs}
    {m : Mem 64} {r : BareRom} {R : Mem 64 → Prop}
    (hFn : Γ.Has "bare_enum_has_tag" enumHasTagSpec)
    (hm : (bytes rom (encodeRom r).data.toList ⋆ R) m)
    (hfit : (encodeRom r).size < 2 ^ 60)
    (htb : tagsBoff.toNat = 24 + 16 * r.nodes.size)
    (hbd : off.toNat + cnt.toNat ≤ r.tags.size)
    (hcont : wp Γ Q X (k (if romEnumSearch r.tags off.toNat (UInt64.ofBitVec tag) 0 cnt.toNat
      then 1#64 else 0#64, ())) m) :
    wp Γ Q X (Expr.call (as := [i64, i64, i64, i64, i64]) (bs := [i64]) "bare_enum_has_tag"
      (Arg.var rom, Arg.var tagsBoff, Arg.var off, Arg.var cnt, Arg.var tag, ()) k) m := by
  dsimp only [wp, vals, Arg.val]
  refine ⟨fun res m' => wp Γ Q X (k res) m', X, ?_, fun _ _ h => h, fun _ _ _ _ h => h⟩
  exact hFn (rom, tagsBoff, off, cnt, tag, ()) m _ _ ⟨r, R, hm, hfit, htb, hbd, hcont⟩

theorem call_copy_bytes {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {src soff dst doff n : Val i64} {k : Tup Val [i64] → Expr Val Cont rs}
    {m : Mem 64} {sbs dbs : List UInt8} {R : Mem 64 → Prop}
    (hFn : Γ.Has "bare_copy_bytes" copyBytesSpec)
    (hm : (bytes src sbs ⋆ bytes dst dbs ⋆ R) m)
    (hs : soff.toNat + n.toNat ≤ sbs.length) (hd : doff.toNat + n.toNat ≤ dbs.length)
    (hfs : sbs.length < 2 ^ 60) (hfd : dbs.length < 2 ^ 60)
    (hcont : ∀ dbs' m', dbs'.length = dbs.length →
      dbs'.take doff.toNat = dbs.take doff.toNat →
      (dbs'.drop doff.toNat).take n.toNat = (sbs.drop soff.toNat).take n.toNat →
      (bytes src sbs ⋆ bytes dst dbs' ⋆ R) m' →
      wp Γ Q X (k (BitVec.ofNat 64 (doff.toNat + n.toNat), ())) m') :
    wp Γ Q X (Expr.call (as := [i64, i64, i64, i64, i64]) (bs := [i64]) "bare_copy_bytes"
      (Arg.var src, Arg.var soff, Arg.var dst, Arg.var doff, Arg.var n, ()) k) m := by
  dsimp only [wp, vals, Arg.val]
  refine ⟨fun res m' => wp Γ Q X (k res) m', X, ?_, fun _ _ h => h, fun _ _ _ _ h => h⟩
  exact hFn (src, soff, dst, doff, n, ()) m _ _ ⟨sbs, dbs, R, hm, hs, hd, hfs, hfd, hcont⟩

theorem call_write_fixed_le {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {out pos cap kLen val : Val i64} {k : Tup Val [i64] → Expr Val Cont rs}
    {m : Mem 64} {obs : List UInt8} {R : Mem 64 → Prop}
    (hFn : Γ.Has "bare_write_fixed_le" writeFixedLeSpec)
    (hm : (bytes out obs ⋆ R) m)
    (hcap : cap.toNat = obs.length) (hpos : pos.toNat ≤ obs.length) (hfit : obs.length < 2 ^ 60)
    (hk : kLen.toNat = 1 ∨ kLen.toNat = 2 ∨ kLen.toNat = 4 ∨ kLen.toNat = 8)
    (hcont : if pos.toNat + kLen.toNat ≤ obs.length then
        let enc := (encodeFixedLE kLen.toNat (val.toNat % 256 ^ kLen.toNat)).data.toList
        ∀ obs' m', obs'.length = obs.length →
          obs'.take pos.toNat = obs.take pos.toNat →
          (obs'.drop pos.toNat).take kLen.toNat = enc →
          (bytes out obs' ⋆ R) m' →
          wp Γ Q X (k (BitVec.ofNat 64 (pos.toNat + kLen.toNat), ())) m'
      else
        wp Γ Q X (k (0xFFFFFFFFFFFFFFFF#64, ())) m) :
    wp Γ Q X (Expr.call (as := [i64, i64, i64, i64, i64]) (bs := [i64]) "bare_write_fixed_le"
      (Arg.var out, Arg.var pos, Arg.var cap, Arg.var kLen, Arg.var val, ()) k) m := by
  dsimp only [wp, vals, Arg.val]
  refine ⟨fun res m' => wp Γ Q X (k res) m', X, ?_, fun _ _ h => h, fun _ _ _ _ h => h⟩
  exact hFn (out, pos, cap, kLen, val, ()) m _ _ ⟨obs, R, hm, hcap, hpos, hfit, hk, hcont⟩

private theorem array_triple_split (p : BitVec 64) (t0 t1 t2 : BitVec 64) :
    array (t := i64) p [t0, t1, t2] =
      (array (t := i64) p [t0, t1] ⋆ array (t := i64) (p + 16#64) [t2]) := by
  have h := array_append (t := i64) p [t0, t1] [t2]
  simpa [Ty.bytes, Ty.size] using h

private theorem array64_triple_rejoin {rom wire outTn : Val i64} {rbs wbs : List UInt8}
    {t0 t1 v : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (bytes wire wbs ⋆ array (t := i64) (outTn + 2 * 8) [v] ⋆
      (bytes rom rbs ⋆ array (t := i64) outTn [t0, t1] ⋆ R)) m) :
    (array64 outTn [t0, t1, v] ⋆ (bytes rom rbs ⋆ bytes wire wbs ⋆ R)) m := by
  have h16 : outTn + 2 * 8 = outTn + 16#64 := by bv_omega
  rw [h16] at hm
  have hjoin : (array (t := i64) outTn [t0, t1, v] ⋆ (bytes rom rbs ⋆ bytes wire wbs ⋆ R)) m := by
    rw [array_triple_split]; framecalc using hm
  framecalc using hjoin

private theorem array64_triple_set_all {p : BitVec 64} {t0 t1 t2 v0 v1 v2 : BitVec 64}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (array64 p [t0, t1, t2] ⋆ R) m) :
    storeOk m i64 (p + 0#64 * 8) ∧
    storeOk (storeMem m i64 (p + 0#64 * 8) v0) i64 (p + 1#64 * 8) ∧
    storeOk (storeMem (storeMem m i64 (p + 0#64 * 8) v0) i64 (p + 1#64 * 8) v1)
      i64 (p + 2#64 * 8) ∧
    (array64 p [v0, v1, v2] ⋆ R)
      (storeMem (storeMem (storeMem m i64 (p + 0#64 * 8) v0) i64 (p + 1#64 * 8) v1)
        i64 (p + 2#64 * 8) v2) := by
  obtain ⟨h0, hm1⟩ := store_array64 v0 (i := 0) (by simp) hm
  have ha0 : p + BitVec.ofNat 64 (8 * 0) = p + 0#64 * 8 := by bv_omega
  rw [ha0] at h0 hm1
  obtain ⟨h1, hm2⟩ := store_array64 v1 (i := 1) (by simp) hm1
  have ha1 : p + BitVec.ofNat 64 (8 * 1) = p + 1#64 * 8 := by bv_omega
  rw [ha1] at h1 hm2
  obtain ⟨h2, hm3⟩ := store_array64 v2 (i := 2) (by simp) hm2
  have ha2 : p + BitVec.ofNat 64 (8 * 2) = p + 2#64 * 8 := by bv_omega
  rw [ha2] at h2 hm3
  exact ⟨h0, h1, h2, hm3⟩

private theorem array64_triple_set01 {p : BitVec 64} {t0 t1 t2 v0 v1 : BitVec 64}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (array64 p [t0, t1, t2] ⋆ R) m) :
    storeOk m i64 (p + 0#64 * 8) ∧
    storeOk (storeMem m i64 (p + 0#64 * 8) v0) i64 (p + 1#64 * 8) ∧
    (array64 p [v0, v1, t2] ⋆ R)
      (storeMem (storeMem m i64 (p + 0#64 * 8) v0) i64 (p + 1#64 * 8) v1) := by
  obtain ⟨h0, hm1⟩ := store_array64 v0 (i := 0) (by simp) hm
  have ha0 : p + BitVec.ofNat 64 (8 * 0) = p + 0#64 * 8 := by bv_omega
  rw [ha0] at h0 hm1
  obtain ⟨h1, hm2⟩ := store_array64 v1 (i := 1) (by simp) hm1
  have ha1 : p + BitVec.ofNat 64 (8 * 1) = p + 1#64 * 8 := by bv_omega
  rw [ha1] at h1 hm2
  exact ⟨h0, h1, hm2⟩

private theorem bv64_ofNat_ne_max {n : Nat} (hn : n < 2 ^ 60) :
    BitVec.ofNat 64 n ≠ 0xFFFFFFFFFFFFFFFF#64 := by
  intro h
  have h1 := congrArg BitVec.toNat h
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at h1
  have h2 : (0xFFFFFFFFFFFFFFFF#64 : BitVec 64).toNat = 2 ^ 64 - 1 := by decide
  omega

private theorem u64_ofNat_toBitVec {n : Nat} (hn : n < 2 ^ 64) :
    (UInt64.ofNat n).toBitVec = BitVec.ofNat 64 n := by
  apply BitVec.eq_of_toNat_eq
  change (UInt64.ofNat n).toNat = (BitVec.ofNat 64 n).toNat
  rw [UInt64.toNat_ofNat', BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn]

private theorem u8_eq_of_toNat {a b : UInt8} (h : a.toNat = b.toNat) : a = b :=
  UInt8.toNat.inj h

private theorem bv64_ofNat_toNat_eq (x : BitVec 64) : BitVec.ofNat 64 x.toNat = x :=
  BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt x.isLt])

private theorem ba_append_toList (a b : ByteArray) :
    (a ++ b).data.toList = a.data.toList ++ b.data.toList := by
  apply List.ext_getElem
  · rw [List.length_append]
    change (a ++ b).size = a.size + b.size
    exact ByteArray.size_append
  · intro i hi1 hi2
    have hlt : i < (a ++ b).size := hi1
    change (a ++ b)[i]'hlt = _
    by_cases h : i < a.size
    · rw [ByteArray.getElem_append_left h, List.getElem_append_left h]; rfl
    · have hge : a.size ≤ i := by omega
      have hgeL : a.data.toList.length ≤ i := hge
      rw [ByteArray.getElem_append_right hge, List.getElem_append_right hgeL]; rfl

private theorem u64_ofNat_of_toNat (x : BitVec 64) :
    (UInt64.ofNat x.toNat).toBitVec = x := by
  rw [u64_ofNat_toBitVec x.isLt]
  exact bv64_ofNat_toNat_eq x

theorem encodeRom_header_nTypes (r : BareRom) :
    decodeU32At (encodeRom r) 4 = some (UInt32.ofNat r.nodes.size, 8) := by
  unfold encodeRom encodeRomHeader romHeaderOf
  have hsz : (encodeU32 bareRomMagic).size = 4 := encodeFixedLE_size 4 _
  have h := decodeU32At_encodeU32_append (UInt32.ofNat r.nodes.size) (encodeU32 bareRomMagic)
    (encodeU32 r.maxDepth ++ encodeU32 (UInt32.ofNat r.fields.size) ++
      encodeU32 (UInt32.ofNat r.tags.size) ++ encodeU32 (UInt32.ofNat (romByteSize r)) ++
      encodeSeq encodeRomNode r.nodes.toList ++ encodeSeq encodeU64 r.tags.toList ++
      encodeSeq encodeU32 r.fields.toList)
  rw [hsz] at h
  simpa [ByteArray.append_assoc] using h

theorem romWf_sizes_lt (r : BareRom) (hwf : r.Wf) :
    0 < r.nodes.size ∧ r.nodes.size < 2 ^ 32 ∧ r.tags.size < 2 ^ 32 ∧
      r.fields.size < 2 ^ 32 ∧ romByteSize r < 2 ^ 32 := by
  unfold BareRom.Wf romWfB u32Limit at hwf
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hwf
  exact ⟨hwf.1.1.1.1.1.1, hwf.1.1.1.1.1.2, hwf.1.1.1.1.2, hwf.1.1.1.2, hwf.1.1.2⟩

/-! ## 2. WP Proof for `bare_emit_tape` (`<= std3`) -/

theorem bare_emit_tape_wp (Γ : Env) :
    ∀ xs m Q X, emitTapeSpec xs m Q X → Func.wp Γ bare_emit_tape_body xs m Q X := by
  rintro ⟨work, twpos, twlim, k, a, b, ⟨⟩⟩ mem Q X ⟨ws, R, hm, hle, hlim, hlen, hQ⟩
  unfold Func.wp bare_emit_tape_body
  wp_unfold
  have hsub : (twlim - twpos).toNat = twlim.toNat - twpos.toNat := by bv_omega
  refine ⟨fun hlt => ?_, fun hge => ?_⟩
  · have hlt' : ¬ (twpos.toNat + 3 ≤ twlim.toNat) := by
      simp only [BitVec.ult, hsub] at hlt
      have := of_decide_eq_true hlt
      have h3 : (3 : BitVec 64).toNat = 3 := rfl
      omega
    simpa [hlt'] using hQ
  · have hge' : twpos.toNat + 3 ≤ twlim.toNat := by
      simp only [BitVec.ult, hsub] at hge
      have := of_decide_eq_false hge
      have h3 : (3 : BitVec 64).toNat = 3 := rfl
      omega
    have hQ' : ∀ m', (array (t := i64) work
        (((ws.set twpos.toNat k).set (twpos.toNat + 1) a).set (twpos.toNat + 2) b) ⋆ R) m' →
        Q (BitVec.ofNat 64 (twpos.toNat + 3), ()) m' := by
      simpa [hge'] using hQ
    have hm64 : (array64 work ws ⋆ R) mem := by framecalc using hm
    obtain ⟨h0, hm1⟩ := store_array64 k (i := twpos.toNat) (by omega) hm64
    have ha0 : work + BitVec.ofNat 64 (8 * twpos.toNat) = work + twpos * 8 := by
      congr 1; apply BitVec.eq_of_toNat_eq; bv_omega
    rw [ha0] at h0 hm1
    obtain ⟨h1, hm2⟩ := store_array64 a (i := twpos.toNat + 1)
      (by rw [List.length_set]; omega) hm1
    have ha1 : work + BitVec.ofNat 64 (8 * (twpos.toNat + 1)) = work + (twpos + 1) * 8 := by
      congr 1; apply BitVec.eq_of_toNat_eq; bv_omega
    rw [ha1] at h1 hm2
    obtain ⟨h2, hm3⟩ := store_array64 b (i := twpos.toNat + 2)
      (by rw [List.length_set, List.length_set]; omega) hm2
    have ha2 : work + BitVec.ofNat 64 (8 * (twpos.toNat + 2)) = work + (twpos + 2) * 8 := by
      congr 1; apply BitVec.eq_of_toNat_eq; bv_omega
    rw [ha2] at h2 hm3
    refine ⟨h0, h1, h2, ?_⟩
    have hret : twpos + 3 = BitVec.ofNat 64 (twpos.toNat + 3) := by
      apply BitVec.eq_of_toNat_eq; bv_omega
    rw [hret]
    exact hQ' _ (by framecalc using hm3)

/-! ## 3. WP Proof for `bare_eval_leaf` (`<= std3`) -/

private theorem decodeFixedLEAt_1_eq {wbs : List UInt8} {pos : Nat} (h : pos + 1 ≤ wbs.length) :
    decodeFixedLEAt 1 (toBA wbs) pos = some ((wbs[pos]'(by omega)).toNat, pos + 1) := by
  have h0 : pos < (toBA wbs).size := by rw [toBA_size]; omega
  have h1 : pos + 1 ≤ (toBA wbs).size := by rw [toBA_size]; omega
  simp only [decodeFixedLEAt, h0, h1, ↓reduceDIte, ↓reduceIte, Nat.mul_zero, Nat.add_zero]
  rfl

private theorem decodeFixedLEAt_2_of_u16 {wbs : List UInt8} {pos : Nat} {v : UInt16}
    (h : decodeU16At (toBA wbs) pos = some (v, pos + 2)) :
    decodeFixedLEAt 2 (toBA wbs) pos = some (v.toNat, pos + 2) := by
  unfold decodeU16At at h
  cases hd : decodeFixedLEAt 2 (toBA wbs) pos with
  | none => simp [hd] at h
  | some p =>
    rcases p with ⟨n, ep⟩
    simp only [hd, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    obtain ⟨_, _, hnlt, _⟩ := encodeFixedLE_of_decodeFixedLEAt hd
    simp only [UInt16.toNat_ofNat', Nat.mod_eq_of_lt (show n < 2 ^ 16 by omega)]

private theorem decodeFixedLEAt_4_of_u32 {wbs : List UInt8} {pos : Nat} {v : UInt32}
    (h : decodeU32At (toBA wbs) pos = some (v, pos + 4)) :
    decodeFixedLEAt 4 (toBA wbs) pos = some (v.toNat, pos + 4) := by
  unfold decodeU32At at h
  cases hd : decodeFixedLEAt 4 (toBA wbs) pos with
  | none => simp [hd] at h
  | some p =>
    rcases p with ⟨n, ep⟩
    simp only [hd, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    obtain ⟨_, _, hnlt, _⟩ := encodeFixedLE_of_decodeFixedLEAt hd
    simp only [UInt32.toNat_ofNat', Nat.mod_eq_of_lt (show n < 2 ^ 32 by omega)]

private theorem decodeFixedLEAt_8_of_u64 {wbs : List UInt8} {pos : Nat} {v : UInt64}
    (h : decodeU64At (toBA wbs) pos = some (v, pos + 8)) :
    decodeFixedLEAt 8 (toBA wbs) pos = some (v.toNat, pos + 8) := by
  unfold decodeU64At at h
  cases hd : decodeFixedLEAt 8 (toBA wbs) pos with
  | none => simp [hd] at h
  | some p =>
    rcases p with ⟨n, ep⟩
    simp only [hd, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    obtain ⟨_, _, hnlt, _⟩ := encodeFixedLE_of_decodeFixedLEAt hd
    simp only [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (show n < 2 ^ 64 by omega)]

private theorem romWf_fixed_scalar_blen {r : BareRom} {tid : Nat} {nd : RomNode}
    (hwf : r.Wf) (htid : tid < r.nodes.size) (hnd : r.nodes[tid]'htid = nd)
    (hopc : nd.opc = opFixed) (hnf3 : nd.flags ≠ fixedFlagData) :
    nd.b.toNat = 1 ∨ nd.b.toNat = 2 ∨ nd.b.toNat = 4 ∨ nd.b.toNat = 8 := by
  have hn := romWf_node hwf htid
  rw [hnd] at hn
  unfold romNodeWfB at hn
  simp only [hopc, show (opFixed == opUint) = false by decide,
    show (opFixed == opInt) = false by decide, show (opFixed == opBool) = false by decide,
    show (opFixed == opStr) = false by decide, show (opFixed == opDataVar) = false by decide,
    show (opFixed == opVoid) = false by decide, show (opFixed == opFixed) = true by decide,
    Bool.or_false, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hn
  rcases hn with ⟨_, hfl⟩
  by_cases h0 : nd.flags = fixedFlagUint
  · simp only [h0, beq_self_eq_true, Bool.true_or, ↓reduceIte, Bool.or_eq_true, beq_iff_eq] at hfl
    rcases hfl with ((h | h) | h) | h <;> rw [h] <;> decide
  · by_cases h1 : nd.flags = fixedFlagSint
    · simp only [h1, beq_self_eq_true, Bool.or_true, ↓reduceIte, Bool.or_eq_true, beq_iff_eq] at hfl
      rcases hfl with ((h | h) | h) | h <;> rw [h] <;> decide
    · by_cases h2 : nd.flags = fixedFlagFloat
      · simp only [h2, fixedFlagUint, fixedFlagSint, fixedFlagFloat, beq_iff_eq,
          Bool.or_eq_true, ↓reduceIte] at hfl
        have hfl' : nd.b = 4 ∨ nd.b = 8 := by
          simp only [show (2 : UInt8) ≠ 0 by decide, show (2 : UInt8) ≠ 1 by decide,
            or_self, ↓reduceIte, Bool.or_eq_true, beq_iff_eq] at hfl
          exact hfl
        rcases hfl' with h | h <;> rw [h] <;> decide
      · simp [beq_false_of_ne h0, beq_false_of_ne h1, beq_false_of_ne h2,
          beq_false_of_ne hnf3] at hfl

private theorem romWf_enum_tags_bd {r : BareRom} {tid : Nat} {nd : RomNode}
    (hwf : r.Wf) (htid : tid < r.nodes.size) (hnd : r.nodes[tid]'htid = nd)
    (hopc : nd.opc = opEnum) : nd.a.toNat + nd.b.toNat ≤ r.tags.size := by
  have hn := romWf_node hwf htid
  rw [hnd] at hn
  unfold romNodeWfB at hn
  simp only [hopc, show (opEnum == opUint) = false by decide,
    show (opEnum == opInt) = false by decide, show (opEnum == opBool) = false by decide,
    show (opEnum == opStr) = false by decide, show (opEnum == opDataVar) = false by decide,
    show (opEnum == opVoid) = false by decide, show (opEnum == opFixed) = false by decide,
    show (opEnum == opEnum) = true by decide, Bool.or_false, Bool.false_eq_true,
    ↓reduceIte, Bool.and_eq_true] at hn
  have hss := hn.2
  unfold strictlySortedU64SliceB at hss
  cases hbn : nd.b.toNat with
  | zero => simp [hbn] at hss
  | succ k =>
    rw [hbn] at hss
    by_cases hbd : nd.a.toNat + (k + 1) ≤ r.tags.size
    · exact hbd
    · simp [hbd] at hss

private theorem eval_leaf_nonleaf_none {r : BareRom} {nd : RomNode} {wbs : List UInt8} {pos : Nat}
    (hn0 : BitVec.setWidth 64 (BitVec.ofNat 8 nd.opc.toNat) ≠ 0)
    (hn1 : BitVec.setWidth 64 (BitVec.ofNat 8 nd.opc.toNat) ≠ 1)
    (hn2 : BitVec.setWidth 64 (BitVec.ofNat 8 nd.opc.toNat) ≠ 2)
    (hn3 : BitVec.setWidth 64 (BitVec.ofNat 8 nd.opc.toNat) ≠ 3)
    (hn4 : BitVec.setWidth 64 (BitVec.ofNat 8 nd.opc.toNat) ≠ 4)
    (hn5 : BitVec.setWidth 64 (BitVec.ofNat 8 nd.opc.toNat) ≠ 5)
    (hn6 : BitVec.setWidth 64 (BitVec.ofNat 8 nd.opc.toNat) ≠ 6)
    (hn7 : BitVec.setWidth 64 (BitVec.ofNat 8 nd.opc.toNat) ≠ 7) :
    vmEvalLeaf r nd (toBA wbs) pos = none := by
  have hne : ∀ k : Nat, k < 8 →
      BitVec.setWidth 64 (BitVec.ofNat 8 nd.opc.toNat) ≠ BitVec.ofNat 64 k →
      nd.opc ≠ UInt8.ofNat k := fun k hk hne heq =>
    hne ((bv64_eq_iff_u8_toNat (k := k) (by omega)).mpr (by
      rw [heq, UInt8.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]))
  unfold vmEvalLeaf
  have h0 := beq_false_of_ne (hne 0 (by decide) hn0)
  have h1 := beq_false_of_ne (hne 1 (by decide) hn1)
  have h2 := beq_false_of_ne (hne 2 (by decide) hn2)
  have h3 := beq_false_of_ne (hne 3 (by decide) hn3)
  have h4 := beq_false_of_ne (hne 4 (by decide) hn4)
  have h5 := beq_false_of_ne (hne 5 (by decide) hn5)
  have h6 := beq_false_of_ne (hne 6 (by decide) hn6)
  have h7 := beq_false_of_ne (hne 7 (by decide) hn7)
  simp only [opUint, opInt, opFixed, opBool, opVoid, opStr, opDataVar, opEnum]
  change (if (nd.opc == UInt8.ofNat 0) = true then _ else
    if (nd.opc == UInt8.ofNat 1) = true then _ else
    if (nd.opc == UInt8.ofNat 2) = true then _ else
    if (nd.opc == UInt8.ofNat 3) = true then _ else
    if (nd.opc == UInt8.ofNat 4) = true then _ else
    if (nd.opc == UInt8.ofNat 5) = true then _ else
    if (nd.opc == UInt8.ofNat 6) = true then _ else
    if (nd.opc == UInt8.ofNat 7) = true then _ else none) = none
  simp only [h0, h1, h2, h3, h4, h5, h6, h7, Bool.false_eq_true, ↓reduceIte]

private theorem eval_leaf_bool_ok {Q : Post [i64]} {r : BareRom} {wbs : List UInt8} {nd : RomNode}
    {rom wire pos wireLen outTn : Val i64} {t0 t1 t2 : BitVec 64}
    {R : Mem 64 → Prop} {mem : Mem 64}
    (hm : (bytes rom (encodeRom r).data.toList ⋆ bytes wire wbs ⋆
      array (t := i64) outTn [t0, t1, t2] ⋆ R) mem)
    (hwLen : wireLen.toNat = wbs.length) (hfitW : wbs.length < 2 ^ 60)
    (hopc : nd.opc = opBool)
    (hQ : match vmEvalLeaf r nd (toBA wbs) pos.toNat with
      | some (ep, tn) =>
        ∀ m', (bytes rom (encodeRom r).data.toList ⋆ bytes wire wbs ⋆
          array (t := i64) outTn [tn.kind.toBitVec, tn.a.toBitVec, tn.b.toBitVec] ⋆ R) m' →
          Q (BitVec.ofNat 64 ep, ()) m'
      | none =>
        ∀ t0' t1' t2' m', (bytes rom (encodeRom r).data.toList ⋆ bytes wire wbs ⋆
          array (t := i64) outTn [t0', t1', t2'] ⋆ R) m' →
          Q (0xFFFFFFFFFFFFFFFF#64, ()) m') :
    (BitVec.ule wireLen pos = true → Q (0xFFFFFFFFFFFFFFFF#64, ()) mem) ∧
    (BitVec.ule wireLen pos = false →
      ∃ v, loadVal mem i8 (wire + pos) = some v ∧
        (BitVec.ult 1 (BitVec.setWidth 64 v) = true → Q (0xFFFFFFFFFFFFFFFF#64, ()) mem) ∧
        (BitVec.ult 1 (BitVec.setWidth 64 v) = false →
          storeOk mem i64 (outTn + 0 * 8) ∧
          storeOk (storeMem mem i64 (outTn + 0 * 8) 3) i64 (outTn + 1 * 8) ∧
          storeOk (storeMem (storeMem mem i64 (outTn + 0 * 8) 3) i64 (outTn + 1 * 8) 0)
            i64 (outTn + 2 * 8) ∧
          Q (pos + 1, ())
            (storeMem (storeMem (storeMem mem i64 (outTn + 0 * 8) 3) i64 (outTn + 1 * 8) 0)
              i64 (outTn + 2 * 8) (BitVec.setWidth 64 v)))) := by
  have h64W : wbs.length ≤ 2 ^ 64 := by omega
  have hmW : (bytes wire wbs ⋆
      (bytes rom (encodeRom r).data.toList ⋆ array (t := i64) outTn [t0, t1, t2] ⋆ R)) mem := by
    framecalc using hm
  have hmT : (array64 outTn [t0, t1, t2] ⋆
      (bytes rom (encodeRom r).data.toList ⋆ bytes wire wbs ⋆ R)) mem := by framecalc using hm
  have hvm : vmEvalLeaf r nd (toBA wbs) pos.toNat =
      if h : pos.toNat < wbs.length then
        if wbs[pos.toNat]'h == 0 then some (pos.toNat + 1, ⟨tapeKindBool, 0, 0⟩)
        else if wbs[pos.toNat]'h == 1 then some (pos.toNat + 1, ⟨tapeKindBool, 0, 1⟩)
        else none
      else none := by
    unfold vmEvalLeaf; simp [hopc, opBool, opUint, opInt, opFixed, toBA_size]; rfl
  rw [hvm] at hQ
  refine ⟨fun hge => ?_, fun hlt => ?_⟩
  · have hge' : ¬ (pos.toNat < wbs.length) := by
      simp only [BitVec.ule, hwLen] at hge; have := of_decide_eq_true hge; omega
    simp only [hge', ↓reduceDIte] at hQ; exact hQ t0 t1 t2 mem hm
  · have hlt' : pos.toNat < wbs.length := by
      simp only [BitVec.ule, hwLen] at hlt; have := of_decide_eq_false hlt; omega
    simp only [hlt', ↓reduceDIte] at hQ
    refine load_bytes_step wire pos.toNat hlt' h64W hmW
      (by congr 1; exact (bv64_ofNat_toNat_eq pos).symm) ?_
    have hlt8 := (wbs[pos.toNat]'hlt').toNat_lt
    have hbvNat : (BitVec.setWidth 64 (BitVec.ofNat 8 (wbs[pos.toNat]'hlt').toNat)).toNat =
        (wbs[pos.toNat]'hlt').toNat := by
      rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt8,
        Nat.mod_eq_of_lt (by omega)]
    refine ⟨fun hgt1 => ?_, fun hle1 => ?_⟩
    · have hgt1' : 1 < (wbs[pos.toNat]'hlt').toNat := by
        simp only [BitVec.ult, hbvNat] at hgt1; exact of_decide_eq_true hgt1
      have hne0 : (wbs[pos.toNat]'hlt' == 0) = false := beq_false_of_ne (fun h => by
        have := congrArg UInt8.toNat h; change (wbs[pos.toNat]'hlt').toNat = 0 at this; omega)
      have hne1 : (wbs[pos.toNat]'hlt' == 1) = false := beq_false_of_ne (fun h => by
        have := congrArg UInt8.toNat h; change (wbs[pos.toNat]'hlt').toNat = 1 at this; omega)
      simp only [hne0, hne1, Bool.false_eq_true, ↓reduceIte] at hQ
      exact hQ t0 t1 t2 mem hm
    · have hle1' : (wbs[pos.toNat]'hlt').toNat ≤ 1 := by
        simp only [BitVec.ult, hbvNat] at hle1; have := of_decide_eq_false hle1
        have h1 : (1 : BitVec 64).toNat = 1 := rfl; omega
      obtain ⟨hs0, hs1, hs2, hm3⟩ := array64_triple_set_all (v0 := 3#64) (v1 := 0#64)
        (v2 := BitVec.setWidth 64 (BitVec.ofNat 8 (wbs[pos.toNat]'hlt').toNat)) hmT
      refine ⟨hs0, hs1, hs2, ?_⟩
      have hp1 : pos + 1 = BitVec.ofNat 64 (pos.toNat + 1) := by
        apply BitVec.eq_of_toNat_eq; bv_omega
      rw [hp1]
      have htk3 : (tapeKindBool : UInt64).toBitVec = 3#64 := rfl
      have ha0 : (0 : UInt64).toBitVec = 0#64 := rfl
      have ha1 : (1 : UInt64).toBitVec = 1#64 := rfl
      by_cases hb0 : (wbs[pos.toNat]'hlt').toNat = 0
      · have he0 : wbs[pos.toNat]'hlt' = 0 := UInt8.toNat.inj hb0
        have hv0 : BitVec.setWidth 64 (BitVec.ofNat 8 (wbs[pos.toNat]'hlt').toNat) = 0#64 :=
          BitVec.eq_of_toNat_eq (by rw [hbvNat, hb0]; rfl)
        simp only [he0, beq_self_eq_true, ↓reduceIte] at hQ
        rw [htk3, ha0] at hQ; rw [hv0] at hm3 ⊢; exact hQ _ (by framecalc using hm3)
      · have hb1 : (wbs[pos.toNat]'hlt').toNat = 1 := by omega
        have he1 : wbs[pos.toNat]'hlt' = 1 := UInt8.toNat.inj hb1
        have hv1 : BitVec.setWidth 64 (BitVec.ofNat 8 (wbs[pos.toNat]'hlt').toNat) = 1#64 :=
          BitVec.eq_of_toNat_eq (by rw [hbvNat, hb1]; rfl)
        simp only [he1, show ((1 : UInt8) == 0) = false by decide, beq_self_eq_true,
          Bool.false_eq_true, ↓reduceIte] at hQ
        rw [htk3, ha0, ha1] at hQ; rw [hv1] at hm3 ⊢; exact hQ _ (by framecalc using hm3)

private theorem eval_leaf_void_ok {Q : Post [i64]} {r : BareRom} {wbs : List UInt8} {nd : RomNode}
    {rom wire pos outTn : Val i64} {t0 t1 t2 : BitVec 64} {R : Mem 64 → Prop} {mem : Mem 64}
    (hm : (bytes rom (encodeRom r).data.toList ⋆ bytes wire wbs ⋆
      array (t := i64) outTn [t0, t1, t2] ⋆ R) mem)
    (hposLe : pos.toNat ≤ wbs.length) (hopc : nd.opc = opVoid)
    (hQ : match vmEvalLeaf r nd (toBA wbs) pos.toNat with
      | some (ep, tn) =>
        ∀ m', (bytes rom (encodeRom r).data.toList ⋆ bytes wire wbs ⋆
          array (t := i64) outTn [tn.kind.toBitVec, tn.a.toBitVec, tn.b.toBitVec] ⋆ R) m' →
          Q (BitVec.ofNat 64 ep, ()) m'
      | none =>
        ∀ t0' t1' t2' m', (bytes rom (encodeRom r).data.toList ⋆ bytes wire wbs ⋆
          array (t := i64) outTn [t0', t1', t2'] ⋆ R) m' →
          Q (0xFFFFFFFFFFFFFFFF#64, ()) m') :
    storeOk mem i64 (outTn + 0 * 8) ∧
    storeOk (storeMem mem i64 (outTn + 0 * 8) 4) i64 (outTn + 1 * 8) ∧
    storeOk (storeMem (storeMem mem i64 (outTn + 0 * 8) 4) i64 (outTn + 1 * 8) 0)
      i64 (outTn + 2 * 8) ∧
    Q (pos, ())
      (storeMem (storeMem (storeMem mem i64 (outTn + 0 * 8) 4) i64 (outTn + 1 * 8) 0)
        i64 (outTn + 2 * 8) 0) := by
  have hmT : (array64 outTn [t0, t1, t2] ⋆
      (bytes rom (encodeRom r).data.toList ⋆ bytes wire wbs ⋆ R)) mem := by framecalc using hm
  have hvm : vmEvalLeaf r nd (toBA wbs) pos.toNat = some (pos.toNat, ⟨tapeKindVoid, 0, 0⟩) := by
    unfold vmEvalLeaf; simp [hopc, opVoid, opUint, opInt, opFixed, opBool, toBA_size, hposLe]
  rw [hvm] at hQ
  obtain ⟨hs0, hs1, hs2, hm3⟩ := array64_triple_set_all (v0 := 4#64) (v1 := 0#64) (v2 := 0#64) hmT
  refine ⟨hs0, hs1, hs2, ?_⟩
  have htk4 : (tapeKindVoid : UInt64).toBitVec = 4#64 := rfl
  have ha0 : (0 : UInt64).toBitVec = 0#64 := rfl
  dsimp only at hQ; rw [htk4, ha0, bv64_ofNat_toNat_eq pos] at hQ
  exact hQ _ (by framecalc using hm3)

private theorem eval_leaf_fixed_scalar_ok {Γ : Env} {Q : Post [i64]} {X : XPost}
    {r : BareRom} {wbs : List UInt8} {nd : RomNode}
    {rom wire pos outTn : Val i64} {t0 t1 t2 : BitVec 64} {R : Mem 64 → Prop} {mem : Mem 64}
    (hRD16 : Γ.Has "bare_rd_u16" rdU16Spec) (hRD32 : Γ.Has "bare_rd_u32" rdU32Spec)
    (hRD64 : Γ.Has "bare_rd_u64" rdU64Spec)
    (hmW : (bytes wire wbs ⋆
      (bytes rom (encodeRom r).data.toList ⋆ array (t := i64) outTn [t0, t1, t2] ⋆ R)) mem)
    (hmT : (array64 outTn [t0, t1, t2] ⋆
      (bytes rom (encodeRom r).data.toList ⋆ bytes wire wbs ⋆ R)) mem)
    (hfitW : wbs.length < 2 ^ 60) (hle' : pos.toNat + nd.b.toNat ≤ wbs.length)
    (hbValid : nd.b.toNat = 1 ∨ nd.b.toNat = 2 ∨ nd.b.toNat = 4 ∨ nd.b.toNat = 8)
    (hQ : match (match decodeFixedLEAt nd.b.toNat (toBA wbs) pos.toNat with
        | some (v, ep) => some (ep, (⟨tapeKindFixedScalar, nd.b, UInt64.ofNat v⟩ : TapeNode))
        | none => none) with
      | some (ep, tn) => ∀ m', (bytes rom (encodeRom r).data.toList ⋆ bytes wire wbs ⋆
          array (t := i64) outTn [tn.kind.toBitVec, tn.a.toBitVec, tn.b.toBitVec] ⋆ R) m' →
          Q (BitVec.ofNat 64 ep, ()) m'
      | none => ∀ t0' t1' t2' m', (bytes rom (encodeRom r).data.toList ⋆ bytes wire wbs ⋆
          array (t := i64) outTn [t0', t1', t2'] ⋆ R) m' → Q (0xFFFFFFFFFFFFFFFF#64, ()) m') :
    wp Γ Q X (.group (sig := [[i64]]) (fun _ => .cons (fun p =>
      .let_ (Op.mk (.mul i64) (Arg.imm 0, Arg.imm 8, ())) fun p_1 =>
      .let_ (Op.mk (.add i64) (Arg.var outTn, Arg.var p_1.fst, ())) fun p_2 =>
      .store (t := i64) (Arg.imm 2) (Arg.var p_2.fst)
        (.let_ (Op.mk (.mul i64) (Arg.imm 1, Arg.imm 8, ())) fun p_3 =>
         .let_ (Op.mk (.add i64) (Arg.var outTn, Arg.var p_3.fst, ())) fun p_4 =>
         .store (t := i64) (Arg.var nd.b.toBitVec) (Arg.var p_4.fst)
           (.let_ (Op.mk (.mul i64) (Arg.imm 2, Arg.imm 8, ())) fun p_5 =>
            .let_ (Op.mk (.add i64) (Arg.var outTn, Arg.var p_5.fst, ())) fun p_6 =>
            .store (t := i64) (Arg.var p.fst) (Arg.var p_6.fst)
              (.let_ (Op.mk (.add i64) (Arg.var pos, Arg.var nd.b.toBitVec, ())) fun p =>
               .ret (Arg.var p.fst, ()))))) .nil) fun Js =>
      .let_ (Op.mk (.cmp .eq i64 .bool rfl) (Arg.var nd.b.toBitVec, Arg.imm 1, ())) fun p =>
      .jnz (Arg.var p.fst)
        (.let_ (Op.mk (.add i64) (Arg.var wire, Arg.var pos, ())) fun p =>
         .load i8 (Arg.var p.fst) fun ld =>
         .let_ (Op.mk (.zext 8 64) (Arg.var ld, ())) fun p => .jump Js.fst (Arg.var p.fst, ()))
        (.group (sig := [[i64]])
          (fun _ => .cons (fun p => .jump Js.fst (Arg.var p.fst, ())) .nil) fun Js =>
          .let_ (Op.mk (.cmp .eq i64 .bool rfl) (Arg.var nd.b.toBitVec, Arg.imm 2, ())) fun p =>
          .jnz (Arg.var p.fst)
            (.call (as := [i64, i64]) (bs := [i64]) "bare_rd_u16"
              (Arg.var wire, Arg.var pos, ()) fun p => .jump Js.fst (Arg.var p.fst, ()))
            (.group (sig := [[i64]])
              (fun _ => .cons (fun p => .jump Js.fst (Arg.var p.fst, ())) .nil) fun Js =>
              .let_ (Op.mk (.cmp .eq i64 .bool rfl) (Arg.var nd.b.toBitVec, Arg.imm 4, ())) fun p =>
              .jnz (Arg.var p.fst)
                (.call (as := [i64, i64]) (bs := [i64]) "bare_rd_u32"
                  (Arg.var wire, Arg.var pos, ()) fun p => .jump Js.fst (Arg.var p.fst, ()))
                (.let_ (Op.mk (.cmp .eq i64 .bool rfl)
                  (Arg.var nd.b.toBitVec, Arg.imm 8, ())) fun p =>
                 .jnz (Arg.var p.fst)
                   (.call (as := [i64, i64]) (bs := [i64]) "bare_rd_u64"
                     (Arg.var wire, Arg.var pos, ()) fun p => .jump Js.fst (Arg.var p.fst, ()))
                   (.ret (Arg.imm 0xFFFFFFFFFFFFFFFF#64, ())))))) mem := by
  have h64W : wbs.length ≤ 2 ^ 64 := by omega
  have hbNat : nd.b.toBitVec.toNat = nd.b.toNat := rfl
  rintro ⟨Jv, ⟨⟩⟩ ⟨hJv, ⟨⟩⟩
  have hDone : ∀ v : Val i64, decodeFixedLEAt nd.b.toNat (toBA wbs) pos.toNat =
      some (v.toNat, pos.toNat + nd.b.toNat) → Jv (v, ()) mem := fun v hdec => by
    refine hJv (v, ()) mem ?_; wp_unfold; rw [hdec] at hQ
    obtain ⟨hs0, hs1, hs2, hm3⟩ := array64_triple_set_all (v0 := 2#64)
      (v1 := nd.b.toBitVec) (v2 := v) hmT
    refine ⟨hs0, hs1, hs2, ?_⟩
    have hposAdd : pos + nd.b.toBitVec = BitVec.ofNat 64 (pos.toNat + nd.b.toNat) := by
      apply BitVec.eq_of_toNat_eq; bv_omega
    have htk2 : (tapeKindFixedScalar : UInt64).toBitVec = 2#64 := rfl
    dsimp only at hQ; rw [htk2, u64_ofNat_of_toNat v] at hQ; rw [hposAdd]
    exact hQ _ (by framecalc using hm3)
  wp_unfold; refine ⟨fun hb1 => ?_, fun hnb1 => ?_⟩
  · have hb1' : nd.b.toNat = 1 := by rw [← hbNat, hb1]; rfl
    refine load_bytes_step wire pos.toNat (by omega) h64W hmW
      (by congr 1; exact (bv64_ofNat_toNat_eq pos).symm) ?_
    refine hDone _ ?_
    have hvNat : (BitVec.setWidth 64
        (BitVec.ofNat 8 (wbs[pos.toNat]'(by omega)).toNat)).toNat =
        (wbs[pos.toNat]'(by omega)).toNat := by
      rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (wbs[pos.toNat]'(by omega)).toNat_lt,
        Nat.mod_eq_of_lt (Nat.lt_trans (wbs[pos.toNat]'(by omega)).toNat_lt (by decide))]
    rw [hb1', hvNat]; exact decodeFixedLEAt_1_eq (by omega)
  · rintro ⟨Jv2, ⟨⟩⟩ ⟨hJv2, ⟨⟩⟩
    have hDone2 : ∀ v : Val i64, decodeFixedLEAt nd.b.toNat (toBA wbs) pos.toNat =
        some (v.toNat, pos.toNat + nd.b.toNat) → Jv2 (v, ()) mem := fun v hdec =>
      hJv2 (v, ()) mem (by wp_unfold; exact hDone v hdec)
    wp_unfold; refine ⟨fun hb2 => ?_, fun hnb2 => ?_⟩
    · have hb2' : nd.b.toNat = 2 := by rw [← hbNat, hb2]; rfl
      have hd16 := decodeU16At_eq_of_le (bs := wbs) (off := pos.toNat) (by omega)
      generalize hv16 : (UInt16.ofNat _ : UInt16) = v16 at hd16; clear hv16
      refine call_rd_u16 hRD16 hmW rfl (by omega) hfitW hd16 ?_; wp_unfold; refine hDone2 _ ?_
      have hvNat : (BitVec.ofNat 64 v16.toNat).toNat = v16.toNat := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans v16.toNat_lt (by decide))]
      rw [hb2', hvNat]; exact decodeFixedLEAt_2_of_u16 hd16
    · rintro ⟨Jv4, ⟨⟩⟩ ⟨hJv4, ⟨⟩⟩
      have hDone4 : ∀ v : Val i64, decodeFixedLEAt nd.b.toNat (toBA wbs) pos.toNat =
          some (v.toNat, pos.toNat + nd.b.toNat) → Jv4 (v, ()) mem := fun v hdec =>
        hJv4 (v, ()) mem (by wp_unfold; exact hDone2 v hdec)
      wp_unfold; refine ⟨fun hb4 => ?_, fun hnb4 => ?_⟩
      · have hb4' : nd.b.toNat = 4 := by rw [← hbNat, hb4]; rfl
        have hd32 := decodeU32At_eq_of_le (bs := wbs) (off := pos.toNat) (by omega)
        generalize hv32 : (UInt32.ofNat _ : UInt32) = v32 at hd32; clear hv32
        refine call_rd_u32 hRD32 hmW rfl (by omega) hfitW hd32 ?_; wp_unfold; refine hDone4 _ ?_
        have hvNat : (BitVec.ofNat 64 v32.toNat).toNat = v32.toNat := by
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans v32.toNat_lt (by decide))]
        rw [hb4', hvNat]; exact decodeFixedLEAt_4_of_u32 hd32
      · refine ⟨fun hb8 => ?_, fun hnb8 => ?_⟩
        · have hb8' : nd.b.toNat = 8 := by rw [← hbNat, hb8]; rfl
          obtain ⟨_, _, _, _, hd64⟩ := decodeU64At_eq_split (bs := wbs) (off := pos.toNat)
            (by omega)
          refine call_rd_u64 hRD64 hmW rfl (by omega) hfitW hd64 ?_; wp_unfold
          refine hDone4 _ (by rw [hb8']; exact decodeFixedLEAt_8_of_u64 hd64)
        · exfalso
          rcases hbValid with h | h | h | h
          · exact hnb1 (BitVec.eq_of_toNat_eq (by rw [hbNat, h]; rfl))
          · exact hnb2 (BitVec.eq_of_toNat_eq (by rw [hbNat, h]; rfl))
          · exact hnb4 (BitVec.eq_of_toNat_eq (by rw [hbNat, h]; rfl))
          · exact hnb8 (BitVec.eq_of_toNat_eq (by rw [hbNat, h]; rfl))

private theorem eval_leaf_str_ok {Γ : Env} {Q : Post [i64]} {X : XPost}
    {r : BareRom} {wbs : List UInt8} {nd : RomNode}
    {rom wire pos wireLen outTn : Val i64} {t0 t1 t2 : BitVec 64}
    {R : Mem 64 → Prop} {mem : Mem 64}
    (hRU : Γ.Has "bare_read_uint" readUintSpec) (hUTF : Γ.Has "bare_utf8_valid" utf8ValidSpec)
    (hm : (bytes rom (encodeRom r).data.toList ⋆ bytes wire wbs ⋆
      array (t := i64) outTn [t0, t1, t2] ⋆ R) mem)
    (hmS : (bytes wire wbs ⋆ array (t := i64) (outTn + 2 * 8) [t2] ⋆
      (bytes rom (encodeRom r).data.toList ⋆ array (t := i64) outTn [t0, t1] ⋆ R)) mem)
    (hwLen : wireLen.toNat = wbs.length) (hfitW : wbs.length < 2 ^ 60) (hopc : nd.opc = opStr)
    (hQ : match vmEvalLeaf r nd (toBA wbs) pos.toNat with
      | some (ep, tn) => ∀ m', (bytes rom (encodeRom r).data.toList ⋆ bytes wire wbs ⋆
          array (t := i64) outTn [tn.kind.toBitVec, tn.a.toBitVec, tn.b.toBitVec] ⋆ R) m' →
          Q (BitVec.ofNat 64 ep, ()) m'
      | none => ∀ t0' t1' t2' m', (bytes rom (encodeRom r).data.toList ⋆ bytes wire wbs ⋆
          array (t := i64) outTn [t0', t1', t2'] ⋆ R) m' → Q (0xFFFFFFFFFFFFFFFF#64, ()) m') :
    wp Γ Q X (.call (as := [i64, i64, i64, i64]) (bs := [i64]) "bare_read_uint"
      (Arg.var wire, Arg.var pos, Arg.var wireLen, Arg.var (outTn + 2 * 8), ()) fun p =>
      .let_ (Op.mk (.cmp .eq i64 .bool rfl) (Arg.var p.fst, Arg.imm 0xFFFFFFFFFFFFFFFF#64, ()))
        fun p_1 =>
      .jnz (Arg.var p_1.fst) (.ret (Arg.var p.fst, ()))
        (.let_ (Op.mk (.mul i64) (Arg.imm 2, Arg.imm 8, ())) fun p_2 =>
         .let_ (Op.mk (.add i64) (Arg.var outTn, Arg.var p_2.fst, ())) fun p_3 =>
         .load i64 (Arg.var p_3.fst) fun ld =>
         .let_ (Op.mk (.sub i64) (Arg.var wireLen, Arg.var p.fst, ())) fun p_4 =>
         .let_ (Op.mk (.cmp .ugt i64 .bool rfl) (Arg.var ld, Arg.var p_4.fst, ())) fun p_5 =>
         .jnz (Arg.var p_5.fst) (.ret (Arg.imm 0xFFFFFFFFFFFFFFFF#64, ()))
           (.call (as := [i64, i64, i64]) (bs := [i64]) "bare_utf8_valid"
             (Arg.var wire, Arg.var p.fst, Arg.var ld, ()) fun p_6 =>
             .let_ (Op.mk (.cmp .eq i64 .bool rfl) (Arg.var p_6.fst, Arg.imm 0, ())) fun p_7 =>
             .jnz (Arg.var p_7.fst) (.ret (Arg.imm 0xFFFFFFFFFFFFFFFF#64, ()))
               (.let_ (Op.mk (.mul i64) (Arg.imm 0, Arg.imm 8, ())) fun p_8 =>
                .let_ (Op.mk (.add i64) (Arg.var outTn, Arg.var p_8.fst, ())) fun p_9 =>
                .store (t := i64) (Arg.imm 5) (Arg.var p_9.fst)
                  (.let_ (Op.mk (.mul i64) (Arg.imm 1, Arg.imm 8, ())) fun p_10 =>
                   .let_ (Op.mk (.add i64) (Arg.var outTn, Arg.var p_10.fst, ())) fun p_11 =>
                   .store (t := i64) (Arg.var p.fst) (Arg.var p_11.fst)
                     (.let_ (Op.mk (.mul i64) (Arg.imm 2, Arg.imm 8, ())) fun p_12 =>
                      .let_ (Op.mk (.add i64) (Arg.var outTn, Arg.var p_12.fst, ())) fun p_13 =>
                      .store (t := i64) (Arg.var ld) (Arg.var p_13.fst)
                        (.let_ (Op.mk (.add i64) (Arg.var p.fst, Arg.var ld, ())) fun p =>
                         .ret (Arg.var p.fst, ())))))))) mem := by
  have hvm : vmEvalLeaf r nd (toBA wbs) pos.toNat =
      match decodeUintAt (toBA wbs) pos.toNat with
      | some (len, dp) =>
        if dp + len.toNat ≤ wbs.length then
          if utf8ValidSlice (toBA wbs) dp len.toNat then
            some (dp + len.toNat, ⟨tapeKindStr, UInt64.ofNat dp, len⟩)
          else none
        else none
      | none => none := by
    unfold vmEvalLeaf
    simp only [hopc, show (opStr == opUint) = false by decide,
      show (opStr == opInt) = false by decide, show (opStr == opFixed) = false by decide,
      show (opStr == opBool) = false by decide, show (opStr == opVoid) = false by decide,
      beq_self_eq_true, Bool.false_eq_true, ↓reduceIte, toBA_size]; rfl
  rw [hvm] at hQ; refine call_read_uint hRU hmS hwLen hfitW ?_
  cases hd : decodeUintAt (toBA wbs) pos.toNat with
  | none => rw [hd] at hQ; wp_unfold; exact hQ t0 t1 t2 mem hm
  | some pr =>
    rcases pr with ⟨len, dp⟩; rw [hd] at hQ; intro m1 hm1; wp_unfold
    obtain ⟨_, hdpLe, _⟩ := encodeUint_of_decodeUintAt hd; rw [toBA_size] at hdpLe
    have hne : BitVec.ofNat 64 dp ≠ 0xFFFFFFFFFFFFFFFF#64 := bv64_ofNat_ne_max (by omega)
    refine ⟨fun h => absurd h hne, fun _ => ?_⟩
    have hm1T := array64_triple_rejoin hm1
    refine load_array64_step outTn 2 (by simp) hm1T (by bv_omega) ?_
    dsimp only [List.getElem_cons_succ, List.getElem_cons_zero]
    have hdpBv : (BitVec.ofNat 64 dp).toNat = dp := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have hrem : (wireLen - BitVec.ofNat 64 dp).toNat = wbs.length - dp := by
      rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, hwLen, hdpBv]; exact hdpLe), hwLen, hdpBv]
    have hlenBv : len.toBitVec.toNat = len.toNat := rfl
    refine ⟨fun hgt => ?_, fun hle => ?_⟩
    · have hgt' : ¬ (dp + len.toNat ≤ wbs.length) := by
        simp only [BitVec.ult, hrem] at hgt; have := of_decide_eq_true hgt; rw [hlenBv] at this
        omega
      simp only [hgt', ↓reduceIte] at hQ; exact hQ t0 t1 len.toBitVec m1 (by framecalc using hm1T)
    · have hle' : dp + len.toNat ≤ wbs.length := by
        simp only [BitVec.ult, hrem] at hle; have := of_decide_eq_false hle; rw [hlenBv] at this
        omega
      simp only [hle', ↓reduceIte] at hQ
      refine call_utf8_valid hUTF (R := bytes rom (encodeRom r).data.toList ⋆
          array64 outTn [t0, t1, len.toBitVec] ⋆ R) (by framecalc using hm1T)
        (by rw [hdpBv, hlenBv]; exact hle') hfitW ?_
      wp_unfold; rw [hdpBv, hlenBv]
      cases hok : utf8ValidSlice (toBA wbs) dp len.toNat
      · simp only [hok, Bool.false_eq_true, ↓reduceIte] at hQ ⊢
        exact ⟨fun _ => hQ t0 t1 len.toBitVec m1 (by framecalc using hm1T), fun h => absurd rfl h⟩
      · simp only [hok, ↓reduceIte] at hQ ⊢
        refine ⟨fun h => (by cases h), fun _ => ?_⟩
        obtain ⟨hs0, hs1, hs2, hm3⟩ := array64_triple_set_all (v0 := 5#64)
          (v1 := BitVec.ofNat 64 dp) (v2 := len.toBitVec) hm1T
        refine ⟨hs0, hs1, hs2, ?_⟩
        have hadd : BitVec.ofNat 64 dp + len.toBitVec = BitVec.ofNat 64 (dp + len.toNat) := by
          apply BitVec.eq_of_toNat_eq; bv_omega
        have htk5 : (tapeKindStr : UInt64).toBitVec = 5#64 := rfl
        rw [htk5, u64_ofNat_toBitVec (by omega)] at hQ; rw [hadd]
        exact hQ _ (by framecalc using hm3)

private theorem eval_leaf_datavar_ok {Γ : Env} {Q : Post [i64]} {X : XPost}
    {r : BareRom} {wbs : List UInt8} {nd : RomNode}
    {rom wire pos wireLen outTn : Val i64} {t0 t1 t2 : BitVec 64}
    {R : Mem 64 → Prop} {mem : Mem 64}
    (hRU : Γ.Has "bare_read_uint" readUintSpec)
    (hm : (bytes rom (encodeRom r).data.toList ⋆ bytes wire wbs ⋆
      array (t := i64) outTn [t0, t1, t2] ⋆ R) mem)
    (hmS : (bytes wire wbs ⋆ array (t := i64) (outTn + 2 * 8) [t2] ⋆
      (bytes rom (encodeRom r).data.toList ⋆ array (t := i64) outTn [t0, t1] ⋆ R)) mem)
    (hwLen : wireLen.toNat = wbs.length) (hfitW : wbs.length < 2 ^ 60) (hopc : nd.opc = opDataVar)
    (hQ : match vmEvalLeaf r nd (toBA wbs) pos.toNat with
      | some (ep, tn) => ∀ m', (bytes rom (encodeRom r).data.toList ⋆ bytes wire wbs ⋆
          array (t := i64) outTn [tn.kind.toBitVec, tn.a.toBitVec, tn.b.toBitVec] ⋆ R) m' →
          Q (BitVec.ofNat 64 ep, ()) m'
      | none => ∀ t0' t1' t2' m', (bytes rom (encodeRom r).data.toList ⋆ bytes wire wbs ⋆
          array (t := i64) outTn [t0', t1', t2'] ⋆ R) m' → Q (0xFFFFFFFFFFFFFFFF#64, ()) m') :
    wp Γ Q X (.call (as := [i64, i64, i64, i64]) (bs := [i64]) "bare_read_uint"
      (Arg.var wire, Arg.var pos, Arg.var wireLen, Arg.var (outTn + 2 * 8), ()) fun p =>
      .let_ (Op.mk (.cmp .eq i64 .bool rfl) (Arg.var p.fst, Arg.imm 0xFFFFFFFFFFFFFFFF#64, ()))
        fun p_1 =>
      .jnz (Arg.var p_1.fst) (.ret (Arg.var p.fst, ()))
        (.let_ (Op.mk (.mul i64) (Arg.imm 2, Arg.imm 8, ())) fun p_2 =>
         .let_ (Op.mk (.add i64) (Arg.var outTn, Arg.var p_2.fst, ())) fun p_3 =>
         .load i64 (Arg.var p_3.fst) fun ld =>
         .let_ (Op.mk (.sub i64) (Arg.var wireLen, Arg.var p.fst, ())) fun p_4 =>
         .let_ (Op.mk (.cmp .ugt i64 .bool rfl) (Arg.var ld, Arg.var p_4.fst, ())) fun p_5 =>
         .jnz (Arg.var p_5.fst) (.ret (Arg.imm 0xFFFFFFFFFFFFFFFF#64, ()))
           (.let_ (Op.mk (.mul i64) (Arg.imm 0, Arg.imm 8, ())) fun p_6 =>
            .let_ (Op.mk (.add i64) (Arg.var outTn, Arg.var p_6.fst, ())) fun p_7 =>
            .store (t := i64) (Arg.imm 6) (Arg.var p_7.fst)
              (.let_ (Op.mk (.mul i64) (Arg.imm 1, Arg.imm 8, ())) fun p_8 =>
               .let_ (Op.mk (.add i64) (Arg.var outTn, Arg.var p_8.fst, ())) fun p_9 =>
               .store (t := i64) (Arg.var p.fst) (Arg.var p_9.fst)
                 (.let_ (Op.mk (.mul i64) (Arg.imm 2, Arg.imm 8, ())) fun p_10 =>
                  .let_ (Op.mk (.add i64) (Arg.var outTn, Arg.var p_10.fst, ())) fun p_11 =>
                  .store (t := i64) (Arg.var ld) (Arg.var p_11.fst)
                    (.let_ (Op.mk (.add i64) (Arg.var p.fst, Arg.var ld, ())) fun p =>
                     .ret (Arg.var p.fst, ()))))))) mem := by
  have hvm : vmEvalLeaf r nd (toBA wbs) pos.toNat =
      match decodeUintAt (toBA wbs) pos.toNat with
      | some (len, dp) =>
        if dp + len.toNat ≤ wbs.length then
          some (dp + len.toNat, ⟨tapeKindDataVar, UInt64.ofNat dp, len⟩)
        else none
      | none => none := by
    unfold vmEvalLeaf
    simp only [hopc, show (opDataVar == opUint) = false by decide,
      show (opDataVar == opInt) = false by decide, show (opDataVar == opFixed) = false by decide,
      show (opDataVar == opBool) = false by decide, show (opDataVar == opVoid) = false by decide,
      show (opDataVar == opStr) = false by decide, beq_self_eq_true, Bool.false_eq_true,
      ↓reduceIte, toBA_size]; rfl
  rw [hvm] at hQ; refine call_read_uint hRU hmS hwLen hfitW ?_
  cases hd : decodeUintAt (toBA wbs) pos.toNat with
  | none => rw [hd] at hQ; wp_unfold; exact hQ t0 t1 t2 mem hm
  | some pr =>
    rcases pr with ⟨len, dp⟩; rw [hd] at hQ; intro m1 hm1; wp_unfold
    obtain ⟨_, hdpLe, _⟩ := encodeUint_of_decodeUintAt hd; rw [toBA_size] at hdpLe
    have hne : BitVec.ofNat 64 dp ≠ 0xFFFFFFFFFFFFFFFF#64 := bv64_ofNat_ne_max (by omega)
    refine ⟨fun h => absurd h hne, fun _ => ?_⟩
    have hm1T := array64_triple_rejoin hm1
    refine load_array64_step outTn 2 (by simp) hm1T (by bv_omega) ?_
    dsimp only [List.getElem_cons_succ, List.getElem_cons_zero]
    have hdpBv : (BitVec.ofNat 64 dp).toNat = dp := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have hrem : (wireLen - BitVec.ofNat 64 dp).toNat = wbs.length - dp := by
      rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, hwLen, hdpBv]; exact hdpLe), hwLen, hdpBv]
    have hlenBv : len.toBitVec.toNat = len.toNat := rfl
    refine ⟨fun hgt => ?_, fun hle => ?_⟩
    · have hgt' : ¬ (dp + len.toNat ≤ wbs.length) := by
        simp only [BitVec.ult, hrem] at hgt; have := of_decide_eq_true hgt; rw [hlenBv] at this
        omega
      simp only [hgt', ↓reduceIte] at hQ; exact hQ t0 t1 len.toBitVec m1 (by framecalc using hm1T)
    · have hle' : dp + len.toNat ≤ wbs.length := by
        simp only [BitVec.ult, hrem] at hle; have := of_decide_eq_false hle; rw [hlenBv] at this
        omega
      simp only [hle', ↓reduceIte] at hQ
      obtain ⟨hs0, hs1, hs2, hm3⟩ := array64_triple_set_all (v0 := 6#64)
        (v1 := BitVec.ofNat 64 dp) (v2 := len.toBitVec) hm1T
      refine ⟨hs0, hs1, hs2, ?_⟩
      have hadd : BitVec.ofNat 64 dp + len.toBitVec = BitVec.ofNat 64 (dp + len.toNat) := by
        apply BitVec.eq_of_toNat_eq; bv_omega
      have htk6 : (tapeKindDataVar : UInt64).toBitVec = 6#64 := rfl
      rw [htk6, u64_ofNat_toBitVec (by omega)] at hQ; rw [hadd]
      exact hQ _ (by framecalc using hm3)

theorem bare_eval_leaf_wp (Γ : Env)
    (hRD16 : Γ.Has "bare_rd_u16" rdU16Spec)
    (hRD32 : Γ.Has "bare_rd_u32" rdU32Spec)
    (hRD64 : Γ.Has "bare_rd_u64" rdU64Spec)
    (hRU : Γ.Has "bare_read_uint" readUintSpec)
    (hZD : Γ.Has "bare_zigzag_dec" zigzagDecSpec)
    (hUTF : Γ.Has "bare_utf8_valid" utf8ValidSpec)
    (hENUM : Γ.Has "bare_enum_has_tag" enumHasTagSpec) :
    ∀ xs m Q X, evalLeafSpec xs m Q X → Func.wp Γ bare_eval_leaf_body xs m Q X := by
  rintro ⟨rom, tid, wire, pos, wireLen, outTn, ⟨⟩⟩ mem Q X
    ⟨r, wbs, t0, t1, t2, R, hm, hwf, hfitR, hwLen, hposLe, hfitW, htid, hQ⟩
  have hlenR : (encodeRom r).data.toList.length =
      24 + 16 * r.nodes.size + 8 * r.tags.size + 4 * r.fields.size := encodeRom_toList_length r
  have hfitRL : (encodeRom r).data.toList.length < 2 ^ 60 := hfitR
  have h64R : (encodeRom r).data.toList.length ≤ 2 ^ 64 := by omega
  have h64W : wbs.length ≤ 2 ^ 64 := by omega
  have hN32 : r.nodes.size < 2 ^ 32 := (romWf_sizes_lt r hwf).2.1
  have hmR : (bytes rom (encodeRom r).data.toList ⋆
      (bytes wire wbs ⋆ array (t := i64) outTn [t0, t1, t2] ⋆ R)) mem := by framecalc using hm
  have hmW : (bytes wire wbs ⋆
      (bytes rom (encodeRom r).data.toList ⋆ array (t := i64) outTn [t0, t1, t2] ⋆ R)) mem := by
    framecalc using hm
  have hmT : (array64 outTn [t0, t1, t2] ⋆
      (bytes rom (encodeRom r).data.toList ⋆ bytes wire wbs ⋆ R)) mem := by framecalc using hm
  have hmS : (bytes wire wbs ⋆ array (t := i64) (outTn + 2 * 8) [t2] ⋆
      (bytes rom (encodeRom r).data.toList ⋆ array (t := i64) outTn [t0, t1] ⋆ R)) mem := by
    rw [array_triple_split] at hm
    have h16 : outTn + 2 * 8 = outTn + 16#64 := by bv_omega
    rw [h16]; framecalc using hm
  unfold Func.wp bare_eval_leaf_body
  wp_unfold
  refine call_rd_u32 hRD32 hmR (n := 4) rfl (by omega) hfitRL
    (by rw [toBA_encodeRom]; exact encodeRom_header_nTypes r) ?_
  wp_unfold
  have hntBv : (BitVec.ofNat 64 (UInt32.ofNat r.nodes.size).toNat).toNat = r.nodes.size := by
    rw [UInt32.toNat_ofNat', Nat.mod_eq_of_lt hN32, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega)]
  have htbEq : (24 + (BitVec.ofNat 64 (UInt32.ofNat r.nodes.size).toNat <<< (4 : Nat))).toNat =
      24 + 16 * r.nodes.size := by
    have hsh : (BitVec.ofNat 64 (UInt32.ofNat r.nodes.size).toNat <<< (4 : Nat)).toNat =
        16 * r.nodes.size := by
      rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, show (2 : Nat) ^ 4 = 16 from rfl, hntBv,
        Nat.mul_comm, Nat.mod_eq_of_lt (by omega)]
    rw [BitVec.toNat_add, show (24 : BitVec 64).toNat = 24 from rfl, hsh,
      Nat.mod_eq_of_lt (by omega)]
  have hnoEq : (24 + (tid <<< (4 : Nat))).toNat = 24 + 16 * tid.toNat := by
    have hsh : (tid <<< (4 : Nat)).toNat = 16 * tid.toNat := by
      rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, show (2 : Nat) ^ 4 = 16 from rfl,
        Nat.mul_comm, Nat.mod_eq_of_lt (by omega)]
    rw [BitVec.toNat_add, show (24 : BitVec 64).toNat = 24 from rfl, hsh,
      Nat.mod_eq_of_lt (by omega)]
  refine load_bytes_step rom (24 + 16 * tid.toNat) (by omega) h64R hmR
    (by congr 1; apply BitVec.eq_of_toNat_eq; rw [hnoEq, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega)]) ?_
  rw [encodeRom_node_opc r htid]
  generalize hndEq : r.nodes[tid.toNat]'htid = nd
  rw [hndEq] at hQ
  -- opc == 0 (uint)
  refine ⟨fun h0 => ?_, fun hn0 => ?_⟩
  · have hopc : nd.opc = opUint :=
      u8_eq_of_toNat ((bv64_eq_iff_u8_toNat (k := 0) (by decide)).mp h0)
    have hvm : vmEvalLeaf r nd (toBA wbs) pos.toNat =
        match decodeUintAt (toBA wbs) pos.toNat with
        | some (v, ep) => some (ep, ⟨tapeKindUint, 0, v⟩)
        | none => none := by
      unfold vmEvalLeaf; simp only [hopc, beq_self_eq_true, ↓reduceIte]; rfl
    rw [hvm] at hQ
    refine call_read_uint hRU hmS hwLen hfitW ?_
    cases hd : decodeUintAt (toBA wbs) pos.toNat with
    | none => rw [hd] at hQ; wp_unfold; exact ⟨fun _ => hQ t0 t1 t2 mem hm, fun h => absurd rfl h⟩
    | some pr =>
      rcases pr with ⟨v, ep⟩; rw [hd] at hQ; intro m1 hm1; wp_unfold
      obtain ⟨_, hepLe, _⟩ := encodeUint_of_decodeUintAt hd
      rw [toBA_size] at hepLe
      have hne : BitVec.ofNat 64 ep ≠ 0xFFFFFFFFFFFFFFFF#64 := bv64_ofNat_ne_max (by omega)
      refine ⟨fun h => absurd h hne, fun _ => ?_⟩
      have hm1T := array64_triple_rejoin hm1
      obtain ⟨hs0, hs1, hm2⟩ := array64_triple_set01 (v0 := 0#64) (v1 := 0#64) hm1T
      refine ⟨hs0, hs1, ?_⟩
      have htk0 : (tapeKindUint : UInt64).toBitVec = 0#64 := rfl
      have ha0 : (0 : UInt64).toBitVec = 0#64 := rfl
      dsimp only at hQ; rw [htk0, ha0] at hQ
      exact hQ _ (by framecalc using hm2)
  -- opc == 1 (int)
  refine ⟨fun h1 => ?_, fun hn1 => ?_⟩
  · have hopc : nd.opc = opInt :=
      u8_eq_of_toNat ((bv64_eq_iff_u8_toNat (k := 1) (by decide)).mp h1)
    have hvm : vmEvalLeaf r nd (toBA wbs) pos.toNat =
        match decodeUintAt (toBA wbs) pos.toNat with
        | some (u, ep) => some (ep, ⟨tapeKindInt, 0, (zigzagDecode u).toUInt64⟩)
        | none => none := by
      unfold vmEvalLeaf
      simp only [hopc, show (opInt == opUint) = false by decide, beq_self_eq_true,
        Bool.false_eq_true, ↓reduceIte]; rfl
    rw [hvm] at hQ
    refine call_read_uint hRU hmS hwLen hfitW ?_
    cases hd : decodeUintAt (toBA wbs) pos.toNat with
    | none => rw [hd] at hQ; wp_unfold; exact ⟨fun _ => hQ t0 t1 t2 mem hm, fun h => absurd rfl h⟩
    | some pr =>
      rcases pr with ⟨u, ep⟩; rw [hd] at hQ; intro m1 hm1; wp_unfold
      obtain ⟨_, hepLe, _⟩ := encodeUint_of_decodeUintAt hd
      rw [toBA_size] at hepLe
      have hne : BitVec.ofNat 64 ep ≠ 0xFFFFFFFFFFFFFFFF#64 := bv64_ofNat_ne_max (by omega)
      refine ⟨fun h => absurd h hne, fun _ => ?_⟩
      have hm1T := array64_triple_rejoin hm1
      obtain ⟨hs0, hs1, hm2⟩ := array64_triple_set01 (v0 := 1#64) (v1 := 0#64) hm1T
      refine ⟨hs0, hs1, ?_⟩
      refine load_array64_step outTn 2 (by simp) hm2 (by bv_omega) ?_
      dsimp only [List.getElem_cons_succ, List.getElem_cons_zero]
      refine call_zigzag_dec hZD ?_
      wp_unfold
      have hzd : UInt64.ofBitVec u.toBitVec = u := by cases u; rfl
      rw [hzd]
      obtain ⟨hs2, hm3⟩ := store_array64 (zigzagDecode u).toUInt64.toBitVec (i := 2) (by simp) hm2
      have ha2 : outTn + BitVec.ofNat 64 (8 * 2) = outTn + 2#64 * 8 := by bv_omega
      rw [ha2] at hs2 hm3
      dsimp only [List.set] at hm3
      have htk1 : (tapeKindInt : UInt64).toBitVec = 1#64 := rfl
      have ha0 : (0 : UInt64).toBitVec = 0#64 := rfl
      dsimp only at hQ; rw [htk1, ha0] at hQ
      exact ⟨hs2, hQ _ (by framecalc using hm3)⟩
  -- opc == 2 (fixed)
  refine ⟨fun h2 => ?_, fun hn2 => ?_⟩
  · have hopc : nd.opc = opFixed :=
      u8_eq_of_toNat ((bv64_eq_iff_u8_toNat (k := 2) (by decide)).mp h2)
    have hvm : vmEvalLeaf r nd (toBA wbs) pos.toNat =
        if pos.toNat + nd.b.toNat ≤ wbs.length then
          if nd.flags == fixedFlagData then
            some (pos.toNat + nd.b.toNat, ⟨tapeKindDataFixed, UInt64.ofNat pos.toNat, nd.b⟩)
          else
            match decodeFixedLEAt nd.b.toNat (toBA wbs) pos.toNat with
            | some (v, ep) => some (ep, ⟨tapeKindFixedScalar, nd.b, UInt64.ofNat v⟩)
            | none => none
        else none := by
      unfold vmEvalLeaf
      simp only [hopc, show (opFixed == opUint) = false by decide,
        show (opFixed == opInt) = false by decide, beq_self_eq_true, Bool.false_eq_true,
        ↓reduceIte, toBA_size]; rfl
    rw [hvm] at hQ
    refine load_bytes_step rom (24 + 16 * tid.toNat + 1) (by omega) h64R hmR
      (by congr 1; apply BitVec.eq_of_toNat_eq; bv_omega) ?_
    rw [encodeRom_node_flags r htid, hndEq]
    refine call_rd_u64 hRD64 hmR (n := 24 + 16 * tid.toNat + 8) (by bv_omega) (by omega) hfitRL
      (by rw [toBA_encodeRom]; simpa [hndEq] using encodeRom_node_b r htid) ?_
    wp_unfold
    have hrem : (wireLen - pos).toNat = wbs.length - pos.toNat := by bv_omega
    have hbNat : nd.b.toBitVec.toNat = nd.b.toNat := rfl
    refine ⟨fun hgt => ?_, fun hle => ?_⟩
    · have hgt' : ¬ (pos.toNat + nd.b.toNat ≤ wbs.length) := by
        simp only [BitVec.ult, hrem, hbNat] at hgt; have := of_decide_eq_true hgt; omega
      simp only [hgt', ↓reduceIte] at hQ
      exact hQ t0 t1 t2 mem hm
    · have hle' : pos.toNat + nd.b.toNat ≤ wbs.length := by
        simp only [BitVec.ult, hrem, hbNat] at hle; have := of_decide_eq_false hle; omega
      simp only [hle', ↓reduceIte] at hQ
      refine ⟨fun hf3 => ?_, fun hnf3 => ?_⟩
      · have hfl : nd.flags = fixedFlagData :=
          u8_eq_of_toNat ((bv64_eq_iff_u8_toNat (k := 3) (by decide)).mp hf3)
        simp only [hfl, beq_self_eq_true, ↓reduceIte] at hQ
        obtain ⟨hs0, hs1, hs2, hm3⟩ := array64_triple_set_all (v0 := 7#64) (v1 := pos)
          (v2 := nd.b.toBitVec) hmT
        refine ⟨hs0, hs1, hs2, ?_⟩
        have hposAdd : pos + nd.b.toBitVec = BitVec.ofNat 64 (pos.toNat + nd.b.toNat) := by
          apply BitVec.eq_of_toNat_eq; bv_omega
        rw [hposAdd]
        have huPos : (UInt64.ofNat pos.toNat).toBitVec = pos := u64_ofNat_of_toNat pos
        have htk7 : (tapeKindDataFixed : UInt64).toBitVec = 7#64 := rfl
        rw [huPos, htk7] at hQ
        exact hQ _ (by framecalc using hm3)
      · have hflNe : nd.flags ≠ fixedFlagData := fun h =>
          hnf3 ((bv64_eq_iff_u8_toNat (k := 3) (by decide)).mpr (by rw [h]; rfl))
        simp only [beq_false_of_ne hflNe, Bool.false_eq_true, ↓reduceIte] at hQ
        have hbValid := romWf_fixed_scalar_blen hwf htid hndEq hopc hflNe
        exact eval_leaf_fixed_scalar_ok hRD16 hRD32 hRD64 hmW hmT hfitW hle' hbValid hQ
  -- opc == 3 (bool)
  refine ⟨fun h3 => ?_, fun hn3 => ?_⟩
  · have hopc : nd.opc = opBool :=
      u8_eq_of_toNat ((bv64_eq_iff_u8_toNat (k := 3) (by decide)).mp h3)
    exact eval_leaf_bool_ok hm hwLen hfitW hopc hQ
  -- opc == 4 (void)
  refine ⟨fun h4 => ?_, fun hn4 => ?_⟩
  · have hopc : nd.opc = opVoid :=
      u8_eq_of_toNat ((bv64_eq_iff_u8_toNat (k := 4) (by decide)).mp h4)
    exact eval_leaf_void_ok hm hposLe hopc hQ
  -- opc == 5 (str)
  refine ⟨fun h5 => ?_, fun hn5 => ?_⟩
  · have hopc : nd.opc = opStr :=
      u8_eq_of_toNat ((bv64_eq_iff_u8_toNat (k := 5) (by decide)).mp h5)
    exact eval_leaf_str_ok hRU hUTF hm hmS hwLen hfitW hopc hQ
  -- opc == 6 (data_var)
  refine ⟨fun h6 => ?_, fun hn6 => ?_⟩
  · have hopc : nd.opc = opDataVar :=
      u8_eq_of_toNat ((bv64_eq_iff_u8_toNat (k := 6) (by decide)).mp h6)
    exact eval_leaf_datavar_ok hRU hm hmS hwLen hfitW hopc hQ
  -- opc == 7 (enum) vs non-leaf
  refine ⟨fun h7 => ?_, fun hn7 => ?_⟩
  · have hopc : nd.opc = opEnum :=
      u8_eq_of_toNat ((bv64_eq_iff_u8_toNat (k := 7) (by decide)).mp h7)
    have hvm : vmEvalLeaf r nd (toBA wbs) pos.toNat =
        match decodeUintAt (toBA wbs) pos.toNat with
        | some (tag, ep) =>
          if romEnumSearch r.tags nd.a.toNat tag 0 nd.b.toNat then
            some (ep, ⟨tapeKindEnum, 0, tag⟩)
          else none
        | none => none := by
      unfold vmEvalLeaf romEnumHasTagB
      simp only [hopc, show (opEnum == opUint) = false by decide,
        show (opEnum == opInt) = false by decide, show (opEnum == opFixed) = false by decide,
        show (opEnum == opBool) = false by decide, show (opEnum == opVoid) = false by decide,
        show (opEnum == opStr) = false by decide, show (opEnum == opDataVar) = false by decide,
        beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]; rfl
    rw [hvm] at hQ
    have htagBd := romWf_enum_tags_bd hwf htid hndEq hopc
    refine call_read_uint hRU hmS hwLen hfitW ?_
    cases hd : decodeUintAt (toBA wbs) pos.toNat with
    | none => rw [hd] at hQ; wp_unfold; exact ⟨fun _ => hQ t0 t1 t2 mem hm, fun h => absurd rfl h⟩
    | some pr =>
      rcases pr with ⟨tag, ep⟩; rw [hd] at hQ; intro m1 hm1; wp_unfold
      obtain ⟨_, hepLe, _⟩ := encodeUint_of_decodeUintAt hd
      rw [toBA_size] at hepLe
      have hne : BitVec.ofNat 64 ep ≠ 0xFFFFFFFFFFFFFFFF#64 := bv64_ofNat_ne_max (by omega)
      refine ⟨fun h => absurd h hne, fun _ => ?_⟩
      have hm1T := array64_triple_rejoin hm1
      have hm1R : (bytes rom (encodeRom r).data.toList ⋆
          (bytes wire wbs ⋆ array64 outTn [t0, t1, tag.toBitVec] ⋆ R)) m1 := by framecalc using hm1T
      refine load_array64_step outTn 2 (by simp) hm1T (by bv_omega) ?_
      dsimp only [List.getElem_cons_succ, List.getElem_cons_zero]
      refine call_rd_u32 hRD32 hm1R (n := 24 + 16 * tid.toNat + 4) (by bv_omega) (by omega) hfitRL
        (by rw [toBA_encodeRom]; simpa [hndEq] using encodeRom_node_a r htid) ?_; wp_unfold
      refine call_rd_u64 hRD64 hm1R (n := 24 + 16 * tid.toNat + 8) (by bv_omega) (by omega) hfitRL
        (by rw [toBA_encodeRom]; simpa [hndEq] using encodeRom_node_b r htid) ?_; wp_unfold
      have haBv : (BitVec.ofNat 64 nd.a.toNat).toNat = nd.a.toNat := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans nd.a.toNat_lt (by decide))]
      have hbBv : nd.b.toBitVec.toNat = nd.b.toNat := rfl
      refine call_enum_has_tag hENUM hm1R hfitR htbEq (by rw [haBv, hbBv]; exact htagBd) ?_
      wp_unfold
      have htagEq : UInt64.ofBitVec tag.toBitVec = tag := by cases tag; rfl
      rw [haBv, hbBv, htagEq]
      cases hok : romEnumSearch r.tags nd.a.toNat tag 0 nd.b.toNat
      · simp only [hok, Bool.false_eq_true, ↓reduceIte] at hQ ⊢
        exact ⟨fun _ => hQ t0 t1 tag.toBitVec m1 (by framecalc using hm1T), fun h => absurd rfl h⟩
      · simp only [hok, ↓reduceIte] at hQ ⊢
        refine ⟨fun h => (by cases h), fun _ => ?_⟩
        obtain ⟨hs0, hs1, hs2, hm3⟩ := array64_triple_set_all (v0 := 8#64) (v1 := 0#64)
          (v2 := tag.toBitVec) hm1T
        refine ⟨hs0, hs1, hs2, ?_⟩
        have htk8 : (tapeKindEnum : UInt64).toBitVec = 8#64 := rfl
        have ha0 : (0 : UInt64).toBitVec = 0#64 := rfl
        rw [htk8, ha0] at hQ
        exact hQ _ (by framecalc using hm3)
  · rw [eval_leaf_nonleaf_none hn0 hn1 hn2 hn3 hn4 hn5 hn6 hn7] at hQ
    exact hQ t0 t1 t2 mem hm

/-! ## 4. Tape Encoder Helper Lemmas & `bare_encode_tape_wp` (`<= std3`) -/

private theorem decodeTapeNodesAt_add (a b : Nat) (bs : ByteArray) (pos : Nat) :
    decodeTapeNodesAt (a + b) bs pos =
      match decodeTapeNodesAt a bs pos with
      | some (xs, mid) =>
        match decodeTapeNodesAt b bs mid with
        | some (ys, ep) => some (xs ++ ys, ep)
        | none => none
      | none => none := by
  induction a generalizing pos with
  | zero =>
    simp only [Nat.zero_add, decodeTapeNodesAt]
    by_cases hle : pos ≤ bs.size
    · simp only [hle, ↓reduceIte]
      cases decodeTapeNodesAt b bs pos with | none => rfl | some p => simp
    · simp only [hle, ↓reduceIte]
      cases h : decodeTapeNodesAt b bs pos with
      | none => rfl
      | some p =>
        cases b with
        | zero => simp [decodeTapeNodesAt, hle] at h
        | succ b' =>
          simp only [decodeTapeNodesAt] at h
          cases h1 : decodeTapeNodeAt bs pos with
          | none => simp [h1] at h
          | some q =>
            unfold decodeTapeNodeAt at h1
            cases h2 : decodeU64At bs pos with
            | none => simp [h2] at h1
            | some u =>
              rcases u with ⟨v, ep⟩
              obtain ⟨_, hle', _⟩ := encodeU64_of_decodeU64At h2
              omega
  | succ a ih =>
    rw [Nat.succ_add]
    simp only [decodeTapeNodesAt]
    cases decodeTapeNodeAt bs pos with
    | none => rfl
    | some p =>
      rcases p with ⟨nd, mid⟩
      dsimp only
      rw [ih mid]
      cases h1 : decodeTapeNodesAt a bs mid with
      | none => simp
      | some q =>
        rcases q with ⟨xs, mid2⟩
        cases h2 : decodeTapeNodesAt b bs mid2 with
        | none => simp [h2]
        | some r => simp [h2]

private theorem decodeTapeNodeAt_of_u64s {tbs : List UInt8} {off : Nat} {k a b : UInt64}
    (hk : decodeU64At (toBA tbs) off = some (k, off + 8))
    (ha : decodeU64At (toBA tbs) (off + 8) = some (a, off + 16))
    (hb : decodeU64At (toBA tbs) (off + 16) = some (b, off + 24)) :
    decodeTapeNodeAt (toBA tbs) off = some (⟨k, a, b⟩, off + 24) := by
  unfold decodeTapeNodeAt; simp only [hk, ha, hb]

private theorem decodeTapeBytes_split {tbs : List UInt8} {nodes pref : List TapeNode}
    {nd : TapeNode} {idx : Nat}
    (hdec : decodeTapeBytes (toBA tbs) = some nodes)
    (hpref : decodeTapeNodesAt idx (toBA tbs) 0 = some (pref, 24 * idx))
    (hnd : decodeTapeNodeAt (toBA tbs) (24 * idx) = some (nd, 24 * idx + 24))
    (hle : 24 * idx + 24 ≤ tbs.length) :
    ∃ rest, nodes = pref ++ nd :: rest := by
  unfold decodeTapeBytes at hdec
  by_cases hmod : (toBA tbs).size % 24 == 0
  · simp only [hmod, ↓reduceIte, Option.map_eq_some_iff] at hdec
    rcases hdec with ⟨⟨allN, ep⟩, hall, rfl⟩
    have hdiv : (toBA tbs).size / 24 = idx + 1 + ((toBA tbs).size / 24 - (idx + 1)) := by
      rw [toBA_size]; omega
    rw [hdiv, decodeTapeNodesAt_add, decodeTapeNodesAt_add] at hall
    simp only [hpref, decodeTapeNodesAt, hnd] at hall
    have hbd1 : 24 * idx + 24 ≤ (toBA tbs).size := by rw [toBA_size]; omega
    simp only [hbd1, ↓reduceIte] at hall
    cases hr : decodeTapeNodesAt ((toBA tbs).size / 24 - (idx + 1)) (toBA tbs) (24 * idx + 24) with
    | none => simp [hr] at hall
    | some pr =>
      rcases pr with ⟨rest, ep'⟩
      simp only [hr, Option.some.injEq, Prod.mk.injEq] at hall
      rcases hall with ⟨rfl, _⟩
      exact ⟨rest, by simp⟩
  · simp [hmod] at hdec

private theorem encodeTapeNodes_split_none {wbs : List UInt8} {pref rest : List TapeNode}
    {nd : TapeNode} (hnone : encodeTapeNode (toBA wbs) nd = none) :
    encodeTapeNodes (toBA wbs) (pref ++ nd :: rest) = none := by
  rw [encodeTapeNodes_append]
  cases encodeTapeNodes (toBA wbs) pref <;> simp [encodeTapeNodes, hnone]

private theorem encodeTapeNodes_split_size {wbs : List UInt8} {pref rest : List TapeNode}
    {nd : TapeNode} {pEnc nEnc enc : ByteArray}
    (hp : encodeTapeNodes (toBA wbs) pref = some pEnc)
    (hn : encodeTapeNode (toBA wbs) nd = some nEnc)
    (hall : encodeTapeNodes (toBA wbs) (pref ++ nd :: rest) = some enc) :
    pEnc.size + nEnc.size ≤ enc.size := by
  rw [encodeTapeNodes_append, hp] at hall
  simp only [encodeTapeNodes, hn] at hall
  cases hr : encodeTapeNodes (toBA wbs) rest with
  | none => simp [hr] at hall
  | some rEnc =>
    simp only [hr, Option.some.injEq] at hall
    subst hall
    simp only [ByteArray.size_append]; omega

private theorem take_append_of_slice {obs obs' : List UInt8} {pos n : Nat} {pEnc sEnc : List UInt8}
    (hlen : obs'.length = obs.length) (hbd : pos + n ≤ obs.length)
    (hpre : obs'.take pos = obs.take pos) (hp : obs.take pos = pEnc)
    (hs : (obs'.drop pos).take n = sEnc) :
    obs'.take (pos + n) = pEnc ++ sEnc := by
  rw [← hp, ← hpre, ← hs]
  apply List.ext_getElem
  · simp only [List.length_take, List.length_append, List.length_drop]; omega
  · intro i hi1 hi2
    simp only [List.length_take] at hi1
    by_cases h : i < pos
    · rw [List.getElem_append_left (by simp; omega)]
      simp only [List.getElem_take]
    · rw [List.getElem_append_right (by simp; omega)]
      simp only [List.getElem_take, List.getElem_drop, List.length_take,
        Nat.min_eq_left (by omega : pos ≤ obs'.length)]
      congr 1; omega

private theorem bytes_split_at (a : BitVec 64) (bs : List UInt8) (k : Nat)
    (hk : k ≤ bs.length) (h64 : bs.length ≤ 2 ^ 64) :
    bytes a bs = (bytes a (bs.take k) ⋆ bytes (a + BitVec.ofNat 64 k) (bs.drop k)) := by
  have e := Mem.At_append_sep (bs.take k) (bs.drop k) a (by simp; omega)
  rw [List.take_append_drop, List.length_take, Nat.min_eq_left hk] at e
  exact e

private theorem encode_tape_step_byte {obs obs' : List UInt8} {pEnc : ByteArray} {out : Val i64}
    {opos : Val i64} {bval : Val i64} {R : Mem 64 → Prop} {ml : Mem 64}
    (hml : (bytes out obs' ⋆ R) ml) (hobsLen : obs'.length = obs.length)
    (hfitO : obs.length < 2 ^ 60) (hopos : opos.toNat = pEnc.size)
    (hlt : opos.toNat < obs.length) (htake : obs'.take opos.toNat = pEnc.data.toList)
    (hb : bval.toNat < 256) :
    let m1 := storeMem ml i8 (out + opos) (BitVec.setWidth 8 bval)
    let obs1 := obs'.set opos.toNat (UInt8.ofNat bval.toNat)
    storeOk ml i8 (out + opos) ∧
    obs1.length = obs.length ∧
    (bytes out obs1 ⋆ R) m1 ∧
    (opos + 1#64).toNat = (pEnc ++ [UInt8.ofNat bval.toNat].toByteArray).size ∧
    (opos + 1#64).toNat ≤ obs.length ∧
    obs1.take (opos + 1#64).toNat =
      (pEnc ++ [UInt8.ofNat bval.toNat].toByteArray).data.toList := by
  have hlt' : opos.toNat < obs'.length := by omega
  have h64 : obs'.length ≤ 2 ^ 64 := by omega
  have hsplit := bytes_split_at out obs' opos.toNat (by omega) h64
  have hsplit2 := bytes_split_at (out + BitVec.ofNat 64 opos.toNat) (obs'.drop opos.toNat) 1
    (by simp; omega) (by simp; omega)
  have hdrop1 : (obs'.drop opos.toNat).take 1 = [obs'[opos.toNat]'hlt'] := by
    apply List.ext_getElem
    · simp; omega
    · intro i hi1 hi2
      simp only [List.length_take, List.length_drop] at hi1
      have hi0 : i = 0 := by omega
      subst hi0; simp
  have htake1 : (obs'.set opos.toNat (UInt8.ofNat bval.toNat)).take (opos.toNat + 1) =
      pEnc.data.toList ++ [UInt8.ofNat bval.toNat] := by
    have hsp := bytes_set_splice (bs := obs') (k := opos.toNat) (b := UInt8.ofNat bval.toNat) hlt'
    have hlenT : (obs'.take opos.toNat).length = opos.toNat := by simp; omega
    have hlenP : pEnc.data.toList.length = opos.toNat := by rw [← htake, hlenT]
    apply List.ext_getElem
    · simp only [List.length_take, List.length_set, List.length_append, List.length_cons,
        List.length_nil, hlenP]; omega
    · intro i hi1 hi2
      simp only [List.length_take, List.length_set] at hi1
      rw [List.getElem_take]
      by_cases h : i < opos.toNat
      · rw [List.getElem_set_ne (by omega), List.getElem_append_left (by omega)]
        have hg := congrArg (fun l => l[i]?) htake
        rw [List.getElem?_eq_getElem (by simp; omega),
            List.getElem?_eq_getElem (by omega)] at hg
        simp only [Option.some.injEq, List.getElem_take] at hg; exact hg
      · have hie : i = opos.toNat := by omega
        subst hie
        rw [List.getElem_set_self, List.getElem_append_right (by omega)]
        simp [hlenP]
  have hofToNat : BitVec.ofNat 64 opos.toNat = opos :=
    BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt opos.isLt])
  have hcell : (Eq (([obs'[opos.toNat]'hlt'] : List UInt8).At (out + opos)) ⋆
      (bytes out (obs'.take opos.toNat) ⋆
       bytes (out + opos + 1#64) (obs'.drop (opos.toNat + 1)) ⋆ R)) ml := by
    rw [hsplit] at hml
    rw [hsplit2, hdrop1, List.drop_drop, hofToNat,
        show BitVec.ofNat 64 1 = 1#64 from rfl] at hml
    change (bytes out (obs'.take opos.toNat) ⋆
      (Eq (([obs'[opos.toNat]'hlt'] : List UInt8).At (out + opos)) ⋆
       bytes (out + opos + 1#64) (obs'.drop (opos.toNat + 1))) ⋆ R) ml at hml
    framecalc using hml
  have hbyteEq : ([obs'[opos.toNat]'hlt'] : List UInt8) =
      Int.toBytes 1 (obs'[opos.toNat]'hlt').toNat := by
    have h := int_toBytes1_bv8 (BitVec.ofNat 8 (obs'[opos.toNat]'hlt').toNat)
    have hlt8 := (obs'[opos.toNat]'hlt').toNat_lt
    have hv : (BitVec.ofNat 8 (obs'[opos.toNat]'hlt').toNat).toNat =
        (obs'[opos.toNat]'hlt').toNat := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt8]
    rw [hv] at h
    have h2 : Int.toBytes 1 (BitVec.ofNat 8 (obs'[opos.toNat]'hlt').toNat).toInt =
        Int.toBytes 1 (obs'[opos.toNat]'hlt').toNat := by
      rw [← Int.toBytes_emod 1, ← Int.toBytes_emod 1 (x := (obs'[opos.toNat]'hlt').toNat)]
      congr 1; simp only [Int.take, BitVec.toInt_eq_msb_cond]
      cases (BitVec.ofNat 8 (obs'[opos.toNat]'hlt').toNat).msb
      · simp
      · simp only [↓reduceIte, hv]
        change ((obs'[opos.toNat]'hlt').toNat - 256 : Int) % 256 = _
        rw [Int.sub_emod_right]; rfl
    rw [← h2, h, UInt8.ofNat_toNat]
  rw [hbyteEq] at hcell
  obtain ⟨hok, hm1⟩ := store_toBytes_bits (n := 8) (BitVec.setWidth 8 bval) rfl (by decide) hcell
  have hstBytes : Int.toBytes 1 (BitVec.setWidth 8 bval).toNat = [UInt8.ofNat bval.toNat] := by
    have h1 := int_toBytes1_bv8 (BitVec.setWidth 8 bval)
    have hv : (BitVec.setWidth 8 bval).toNat = bval.toNat := by
      rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt hb]
    rw [hv] at h1
    have h2 : Int.toBytes 1 (BitVec.setWidth 8 bval).toInt =
        Int.toBytes 1 (BitVec.setWidth 8 bval).toNat := by
      rw [← Int.toBytes_emod 1, ← Int.toBytes_emod 1 (x := (BitVec.setWidth 8 bval).toNat)]
      congr 1; simp only [Int.take, BitVec.toInt_eq_msb_cond]
      cases (BitVec.setWidth 8 bval).msb
      · simp
      · simp only [↓reduceIte]
        change ((BitVec.setWidth 8 bval).toNat - 256 : Int) % 256 = _
        rw [Int.sub_emod_right]; rfl
    rw [← h2, h1]
  change (Eq ((Int.toBytes 1 (BitVec.setWidth 8 bval).toNat).At (out + opos)) ⋆ _) _ at hm1
  rw [hstBytes] at hm1
  have hm1' : (bytes out (obs'.set opos.toNat (UInt8.ofNat bval.toNat)) ⋆ R)
      (storeMem ml i8 (out + opos) (BitVec.setWidth 8 bval)) := by
    have hsp := bytes_set_splice (bs := obs') (k := opos.toNat) (b := UInt8.ofNat bval.toNat) hlt'
    rw [← hsp]
    have hs1 := bytes_split_at out (obs'.take opos.toNat ++ [UInt8.ofNat bval.toNat] ++
      obs'.drop (opos.toNat + 1)) opos.toNat (by simp; omega) (by simp; omega)
    rw [hs1, List.take_append_of_le_length (by simp; omega),
        List.take_append_of_le_length (by simp; omega), List.take_take,
        Nat.min_eq_left (Nat.le_refl _), List.drop_append_of_le_length (by simp; omega),
        List.drop_append_of_le_length (by simp; omega),
        List.drop_eq_nil_of_le (by simp; omega), List.nil_append]
    have hs2 := bytes_split_at (out + BitVec.ofNat 64 opos.toNat)
      ([UInt8.ofNat bval.toNat] ++ obs'.drop (opos.toNat + 1)) 1
      (by simp) (by simp; omega)
    rw [hs2, List.take_left' (show [UInt8.ofNat bval.toNat].length = 1 from rfl),
        List.drop_left' (show [UInt8.ofNat bval.toNat].length = 1 from rfl), hofToNat,
        show BitVec.ofNat 64 1 = 1#64 from rfl]
    change (bytes out (obs'.take opos.toNat) ⋆
      (Eq (([UInt8.ofNat bval.toNat] : List UInt8).At (out + opos)) ⋆
       bytes (out + opos + 1#64) (obs'.drop (opos.toNat + 1))) ⋆ R) _
    framecalc using hm1
  have hop1 : (opos + 1#64).toNat = opos.toNat + 1 := by bv_omega
  refine ⟨hok, by simp [hobsLen], hm1', ?_, by omega, ?_⟩
  · rw [hop1, hopos, ByteArray.size_append]; rfl
  · rw [hop1, htake1, ba_append_toList]; rfl

private theorem encode_tape_fixed_scalar_eq {wbs : List UInt8} {kv av bv : UInt64}
    (hkv : kv = tapeKindFixedScalar)
    (haV : av.toNat = 1 ∨ av.toNat = 2 ∨ av.toNat = 4 ∨ av.toNat = 8) :
    encodeTapeNode (toBA wbs) ⟨kv, av, bv⟩ =
      some (encodeFixedLE av.toNat (bv.toNat % 256 ^ av.toNat)) := by
  have havNat : av.toBitVec.toNat = av.toNat := rfl
  have hbMod : bv.toNat % 256 ^ 8 = bv.toNat := Nat.mod_eq_of_lt bv.toNat_lt
  unfold encodeTapeNode
  rcases haV with h | h | h | h
  · have ha1 : av = 1 := UInt64.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq (by rw [havNat, h]; rfl))
    simp [hkv, ha1, tapeKindFixedScalar, tapeKindUint, tapeKindInt]
  · have ha2 : av = 2 := UInt64.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq (by rw [havNat, h]; rfl))
    simp [hkv, ha2, tapeKindFixedScalar, tapeKindUint, tapeKindInt]
  · have ha4 : av = 4 := UInt64.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq (by rw [havNat, h]; rfl))
    simp [hkv, ha4, tapeKindFixedScalar, tapeKindUint, tapeKindInt]
  · have ha8 : av = 8 := UInt64.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq (by rw [havNat, h]; rfl))
    simp [hkv, ha8, hbMod, tapeKindFixedScalar, tapeKindUint, tapeKindInt]

private theorem encode_tape_fixed_scalar_none {wbs : List UInt8} {kv av bv : UInt64}
    (hkv : kv = tapeKindFixedScalar)
    (ha1 : av.toBitVec ≠ 1) (ha2 : av.toBitVec ≠ 2)
    (ha4 : av.toBitVec ≠ 4) (ha8 : av.toBitVec ≠ 8) :
    encodeTapeNode (toBA wbs) ⟨kv, av, bv⟩ = none := by
  have hneA : ∀ n : Nat, av.toBitVec ≠ BitVec.ofNat 64 n → n < 10 →
      (av == UInt64.ofNat n) = false := fun n hne hn =>
    beq_false_of_ne (fun h => hne (by rw [h, u64_ofNat_toBitVec (by omega)]))
  have h1 := hneA 1 ha1 (by decide); have h2 := hneA 2 ha2 (by decide)
  have h4 := hneA 4 ha4 (by decide); have h8 := hneA 8 ha8 (by decide)
  unfold encodeTapeNode
  simp only [hkv, show (tapeKindFixedScalar == tapeKindUint) = false by decide,
    show (tapeKindFixedScalar == tapeKindInt) = false by decide, beq_self_eq_true,
    Bool.false_eq_true, ↓reduceIte]
  change (if (av == UInt64.ofNat 1) = true then _ else
    if (av == UInt64.ofNat 2) = true then _ else
    if (av == UInt64.ofNat 4) = true then _ else
    if (av == UInt64.ofNat 8) = true then _ else none) = none
  simp only [h1, h2, h4, h8, Bool.false_eq_true, ↓reduceIte]

private theorem encode_tape_kind_data_fixed_ok {Γ : Env} {Q : Post [i64]} {X : XPost}
    {wbs tbs obs obs' : List UInt8} {pref : List TapeNode} {pEnc : ByteArray}
    {kv av bv : UInt64} {wire wireLen tape out outCap opos toff : Val i64}
    {R : Mem 64 → Prop} {ml : Mem 64} {J7 : Cont [i64]}
    (hCB : Γ.Has "bare_copy_bytes" copyBytesSpec)
    (hml : (bytes wire wbs ⋆ bytes tape tbs ⋆ bytes out obs' ⋆ R) ml)
    (hwLen : wireLen.toNat = wbs.length) (hobsLen : obs'.length = obs.length)
    (hcap : outCap.toNat = obs.length) (hfitW : wbs.length < 2 ^ 60)
    (hfitO : obs.length < 2 ^ 60) (hoposEq : opos.toNat = pEnc.size)
    (hoposLe : opos.toNat ≤ obs.length) (htake : obs'.take opos.toNat = pEnc.data.toList)
    (hprefDec : decodeTapeNodesAt (toff.toNat / 24) (toBA tbs) 0 = some (pref, toff.toNat))
    (hndDec : decodeTapeNodeAt (toBA tbs) toff.toNat = some (⟨kv, av, bv⟩, toff.toNat + 24))
    (h24mul : 24 * (toff.toNat / 24) = toff.toNat) (h24 : toff.toNat + 24 ≤ tbs.length)
    (hprefEnc : encodeTapeNodes (toBA wbs) pref = some pEnc)
    (hkv7 : kv = tapeKindDataFixed)
    (hRetFail : ∀ obs1 m1, obs1.length = obs.length →
      (bytes wire wbs ⋆ bytes tape tbs ⋆ bytes out obs1 ⋆ R) m1 →
      (∀ nodes enc, decodeTapeBytes (toBA tbs) = some nodes →
        encodeTapeNodes (toBA wbs) nodes = some enc → enc.size ≤ obs.length → False) →
      Q (0xFFFFFFFFFFFFFFFF#64, ()) m1)
    (hStep : ∀ opos1 obs1 m1 nEnc, obs1.length = obs.length →
      (bytes wire wbs ⋆ bytes tape tbs ⋆ bytes out obs1 ⋆ R) m1 →
      encodeTapeNode (toBA wbs) ⟨kv, av, bv⟩ = some nEnc →
      opos1.toNat = (pEnc ++ nEnc).size → opos1.toNat ≤ obs.length →
      obs1.take opos1.toNat = (pEnc ++ nEnc).data.toList → J7 (opos1, ()) m1) :
    (BitVec.ult wireLen av.toBitVec = true → Q (0xFFFFFFFFFFFFFFFF#64, ()) ml) ∧
    (BitVec.ult wireLen av.toBitVec = false →
      (BitVec.ult (wireLen - av.toBitVec) bv.toBitVec = true → Q (0xFFFFFFFFFFFFFFFF#64, ()) ml) ∧
      (BitVec.ult (wireLen - av.toBitVec) bv.toBitVec = false →
        (BitVec.ult (outCap - opos) bv.toBitVec = true → Q (0xFFFFFFFFFFFFFFFF#64, ()) ml) ∧
        (BitVec.ult (outCap - opos) bv.toBitVec = false →
          wp Γ Q X (Expr.call (as := [i64, i64, i64, i64, i64]) (bs := [i64]) "bare_copy_bytes"
            (Arg.var wire, Arg.var av.toBitVec, Arg.var out, Arg.var opos, Arg.var bv.toBitVec, ())
            (fun p => Expr.jump J7 (Arg.var p.1, ()))) ml))) := by
  have havNat : av.toBitVec.toNat = av.toNat := rfl
  have hbvNat : bv.toBitVec.toNat = bv.toNat := rfl
  have hndSpec : encodeTapeNode (toBA wbs) ⟨kv, av, bv⟩ =
      if av.toNat + bv.toNat ≤ wbs.length then
        some ((toBA wbs).extract av.toNat (av.toNat + bv.toNat))
      else none := by
    unfold encodeTapeNode
    simp [hkv7, toBA_size, tapeKindUint, tapeKindInt, tapeKindFixedScalar,
      tapeKindBool, tapeKindVoid, tapeKindStr, tapeKindDataVar, tapeKindDataFixed]; rfl
  have hFailNone : encodeTapeNode (toBA wbs) ⟨kv, av, bv⟩ = none →
      Q (0xFFFFFFFFFFFFFFFF#64, ()) ml := fun hnone =>
    hRetFail obs' ml hobsLen hml fun nodes enc hdec henc _ => by
      obtain ⟨rest, rfl⟩ := decodeTapeBytes_split hdec (by rwa [h24mul]) (by rwa [h24mul])
        (by omega)
      rw [encodeTapeNodes_split_none hnone] at henc; cases henc
  refine ⟨fun hgtA => hFailNone (by
      have : ¬ (av.toNat + bv.toNat ≤ wbs.length) := by
        simp only [BitVec.ult, hwLen, havNat] at hgtA; have := of_decide_eq_true hgtA; omega
      rw [hndSpec]; simp [this]),
    fun hleA => ?_⟩
  have haLeW : av.toNat ≤ wbs.length := by
    simp only [BitVec.ult, hwLen, havNat] at hleA; have := of_decide_eq_false hleA; omega
  have hremW : (wireLen - av.toBitVec).toNat = wbs.length - av.toNat := by bv_omega
  refine ⟨fun hgtB => hFailNone (by
      have : ¬ (av.toNat + bv.toNat ≤ wbs.length) := by
        simp only [BitVec.ult, hremW, hbvNat] at hgtB; have := of_decide_eq_true hgtB; omega
      rw [hndSpec]; simp [this]),
    fun hleB => ?_⟩
  have habLeW : av.toNat + bv.toNat ≤ wbs.length := by
    simp only [BitVec.ult, hremW, hbvNat] at hleB; have := of_decide_eq_false hleB; omega
  have hndE : encodeTapeNode (toBA wbs) ⟨kv, av, bv⟩ =
      some ((toBA wbs).extract av.toNat (av.toNat + bv.toNat)) := by
    rw [hndSpec]; simp [habLeW]
  have hremO : (outCap - opos).toNat = obs.length - opos.toNat := by bv_omega
  refine ⟨fun hgtO => ?_, fun hleO => ?_⟩
  · have hgtO' : obs.length < opos.toNat + bv.toNat := by
      simp only [BitVec.ult, hremO, hbvNat] at hgtO; have := of_decide_eq_true hgtO; omega
    refine hRetFail obs' ml hobsLen hml fun nodes enc hdec henc hsz => ?_
    obtain ⟨rest, rfl⟩ := decodeTapeBytes_split hdec (by rwa [h24mul]) (by rwa [h24mul]) (by omega)
    have hge := encodeTapeNodes_split_size hprefEnc hndE henc
    rw [ByteArray.size_extract, toBA_size] at hge; omega
  · have hleO' : opos.toNat + bv.toNat ≤ obs.length := by
      simp only [BitVec.ult, hremO, hbvNat] at hleO; have := of_decide_eq_false hleO; omega
    refine call_copy_bytes hCB (R := bytes tape tbs ⋆ R) (by framecalc using hml)
      (by rw [havNat, hbvNat]; exact habLeW) (by rw [hbvNat]; omega) hfitW (by omega) ?_
    intro obs1 m1 hlen1 hpre1 hdrop1 hm1; wp_unfold
    rw [havNat] at hdrop1
    rw [hbvNat] at hdrop1 ⊢
    have htk1 : obs1.take (opos.toNat + bv.toNat) =
        (pEnc ++ (toBA wbs).extract av.toNat (av.toNat + bv.toNat)).data.toList := by
      have htk := take_append_of_slice hlen1 (by omega : opos.toNat + bv.toNat ≤ obs'.length)
        hpre1 htake hdrop1
      have hex := toBA_extract_toList wbs av.toNat (av.toNat + bv.toNat) (by omega) habLeW
      simp only [Nat.add_sub_cancel_left] at hex
      rw [htk, ← hex, ba_append_toList]
    refine hStep _ obs1 m1 _ (by omega) (by framecalc using hm1) hndE ?_ ?_ ?_
    · rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), hoposEq,
          ByteArray.size_append, ByteArray.size_extract, toBA_size]; omega
    · rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
    · rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact htk1

private theorem encode_tape_invalid_none {wbs : List UInt8} {kv av bv : UInt64}
    (hk0 : kv.toBitVec ≠ 0) (hk1 : kv.toBitVec ≠ 1) (hk2 : kv.toBitVec ≠ 2)
    (hk3 : kv.toBitVec ≠ 3) (hk4 : kv.toBitVec ≠ 4) (hk5 : kv.toBitVec ≠ 5)
    (hk6 : kv.toBitVec ≠ 6) (hk7 : kv.toBitVec ≠ 7) (hk8 : kv.toBitVec ≠ 8)
    (hk9 : kv.toBitVec ≠ 9) (hk10 : kv.toBitVec ≠ 10) (hk11 : kv.toBitVec ≠ 11)
    (hk12 : kv.toBitVec ≠ 12) (hk13 : kv.toBitVec ≠ 13) (hk14 : kv.toBitVec ≠ 14) :
    encodeTapeNode (toBA wbs) ⟨kv, av, bv⟩ = none := by
  have hneK : ∀ n : Nat, n < 20 → kv.toBitVec ≠ BitVec.ofNat 64 n →
      (kv == UInt64.ofNat n) = false := fun n hn hne =>
    beq_false_of_ne (fun h => hne (by rw [h, u64_ofNat_toBitVec (by omega)]))
  unfold encodeTapeNode
  have h0 := hneK 0 (by decide) hk0; have h1 := hneK 1 (by decide) hk1
  have h2 := hneK 2 (by decide) hk2; have h3 := hneK 3 (by decide) hk3
  have h4 := hneK 4 (by decide) hk4; have h5 := hneK 5 (by decide) hk5
  have h6 := hneK 6 (by decide) hk6; have h7 := hneK 7 (by decide) hk7
  have h8 := hneK 8 (by decide) hk8; have h9 := hneK 9 (by decide) hk9
  have h10 := hneK 10 (by decide) hk10; have h11 := hneK 11 (by decide) hk11
  have h12 := hneK 12 (by decide) hk12; have h13 := hneK 13 (by decide) hk13
  have h14 := hneK 14 (by decide) hk14
  simp only [tapeKindUint, tapeKindInt, tapeKindFixedScalar, tapeKindBool, tapeKindVoid,
    tapeKindStr, tapeKindDataVar, tapeKindDataFixed, tapeKindEnum, tapeKindOpt,
    tapeKindListVar, tapeKindListFixed, tapeKindMap, tapeKindUnion, tapeKindStruct]
  change (if (kv == UInt64.ofNat 0) = true then _ else
    if (kv == UInt64.ofNat 1) = true then _ else
    if (kv == UInt64.ofNat 2) = true then _ else
    if (kv == UInt64.ofNat 3) = true then _ else
    if (kv == UInt64.ofNat 4) = true then _ else
    if ((kv == UInt64.ofNat 5) || (kv == UInt64.ofNat 6)) = true then _ else
    if (kv == UInt64.ofNat 7) = true then _ else
    if (kv == UInt64.ofNat 8) = true then _ else
    if (kv == UInt64.ofNat 9) = true then _ else
    if (kv == UInt64.ofNat 10) = true then _ else
    if (kv == UInt64.ofNat 11) = true then _ else
    if (kv == UInt64.ofNat 12) = true then _ else
    if (kv == UInt64.ofNat 13) = true then _ else
    if (kv == UInt64.ofNat 14) = true then _ else none) = none
  simp only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14,
    Bool.false_or, Bool.false_eq_true, ↓reduceIte]

private theorem encode_tape_kind_bool_opt_ok {Q : Post [i64]}
    {wbs tbs obs obs' : List UInt8} {pref : List TapeNode} {pEnc : ByteArray}
    {kv av bv : UInt64} {wire tape out outCap opos toff : Val i64}
    {R : Mem 64 → Prop} {ml : Mem 64} {Jk : Tup Val [i64] → Mem 64 → Prop}
    {flag : UInt64}
    (hml : (bytes wire wbs ⋆ bytes tape tbs ⋆ bytes out obs' ⋆ R) ml)
    (hobsLen : obs'.length = obs.length) (hcap : outCap.toNat = obs.length)
    (hfitO : obs.length < 2 ^ 60) (hoposEq : opos.toNat = pEnc.size)
    (htake : obs'.take opos.toNat = pEnc.data.toList)
    (hprefDec : decodeTapeNodesAt (toff.toNat / 24) (toBA tbs) 0 = some (pref, toff.toNat))
    (hndDec : decodeTapeNodeAt (toBA tbs) toff.toNat = some (⟨kv, av, bv⟩, toff.toNat + 24))
    (h24mul : 24 * (toff.toNat / 24) = toff.toNat) (h24 : toff.toNat + 24 ≤ tbs.length)
    (hprefEnc : encodeTapeNodes (toBA wbs) pref = some pEnc)
    (hSpec : encodeTapeNode (toBA wbs) ⟨kv, av, bv⟩ =
      if flag == 0 then some [0].toByteArray
      else if flag == 1 then some [1].toByteArray
      else none)
    (hRetFail : ∀ obs1 m1, obs1.length = obs.length →
      (bytes wire wbs ⋆ bytes tape tbs ⋆ bytes out obs1 ⋆ R) m1 →
      (∀ nodes enc, decodeTapeBytes (toBA tbs) = some nodes →
        encodeTapeNodes (toBA wbs) nodes = some enc → enc.size ≤ obs.length → False) →
      Q (0xFFFFFFFFFFFFFFFF#64, ()) m1)
    (hStep : ∀ opos1 obs1 m1 nEnc, obs1.length = obs.length →
      (bytes wire wbs ⋆ bytes tape tbs ⋆ bytes out obs1 ⋆ R) m1 →
      encodeTapeNode (toBA wbs) ⟨kv, av, bv⟩ = some nEnc →
      opos1.toNat = (pEnc ++ nEnc).size → opos1.toNat ≤ obs.length →
      obs1.take opos1.toNat = (pEnc ++ nEnc).data.toList → Jk (opos1, ()) m1) :
    (BitVec.ult 1 flag.toBitVec = true → Q (0xFFFFFFFFFFFFFFFF#64, ()) ml) ∧
    (BitVec.ult 1 flag.toBitVec = false →
      (BitVec.ule outCap opos = true → Q (0xFFFFFFFFFFFFFFFF#64, ()) ml) ∧
      (BitVec.ule outCap opos = false →
        storeOk ml i8 (out + opos) ∧
        Jk (opos + 1, ()) (storeMem ml i8 (out + opos) (BitVec.setWidth 8 flag.toBitVec)))) := by
  have hflNat : flag.toBitVec.toNat = flag.toNat := rfl
  refine ⟨fun hgt1 => ?_, fun hle1 => ⟨fun hgeCap => ?_, fun hltCap => ?_⟩⟩
  · have hgt : 1 < flag.toNat := by
      simp only [BitVec.ult, hflNat] at hgt1; exact of_decide_eq_true hgt1
    refine hRetFail obs' ml hobsLen hml fun nodes enc hdec henc _ => ?_
    obtain ⟨rest, rfl⟩ := decodeTapeBytes_split hdec (by rwa [h24mul]) (by rwa [h24mul])
      (by omega)
    have hnone : encodeTapeNode (toBA wbs) ⟨kv, av, bv⟩ = none := by
      rw [hSpec]
      have hne0 : (flag == 0) = false := beq_false_of_ne (fun h => by
        have := congrArg UInt64.toNat h; change flag.toNat = 0 at this; omega)
      have hne1 : (flag == 1) = false := beq_false_of_ne (fun h => by
        have := congrArg UInt64.toNat h; change flag.toNat = 1 at this; omega)
      simp [hne0, hne1]
    rw [encodeTapeNodes_split_none hnone] at henc; cases henc
  · have hcapB : obs.length ≤ opos.toNat := by
      simp only [BitVec.ule, hcap] at hgeCap; exact of_decide_eq_true hgeCap
    refine hRetFail obs' ml hobsLen hml fun nodes enc hdec henc hsz => ?_
    obtain ⟨rest, rfl⟩ := decodeTapeBytes_split hdec (by rwa [h24mul]) (by rwa [h24mul])
      (by omega)
    cases hne : encodeTapeNode (toBA wbs) ⟨kv, av, bv⟩ with
    | none => rw [encodeTapeNodes_split_none hne] at henc; cases henc
    | some nEnc =>
      have hge := encodeTapeNodes_split_size hprefEnc hne henc
      have hsz1 : nEnc.size = 1 := by
        rw [hSpec] at hne
        by_cases hf0 : flag == 0
        · simp only [hf0, ↓reduceIte, Option.some.injEq] at hne; subst hne; rfl
        · simp only [hf0, Bool.false_eq_true, ↓reduceIte] at hne
          by_cases hf1 : flag == 1
          · simp only [hf1, ↓reduceIte, Option.some.injEq] at hne; subst hne; rfl
          · simp [hf1] at hne
      omega
  · have hflLe1 : flag.toNat ≤ 1 := by
      simp only [BitVec.ult, hflNat] at hle1; have := of_decide_eq_false hle1
      have h1 : (1 : BitVec 64).toNat = 1 := rfl; omega
    have hopLt : opos.toNat < obs.length := by
      simp only [BitVec.ule, hcap] at hltCap; have := of_decide_eq_false hltCap; omega
    obtain ⟨hok, hlen1, hm1, hop1, hop1Le, htk1⟩ := encode_tape_step_byte
      (obs := obs) (ml := ml) (bval := flag.toBitVec)
      (R := bytes wire wbs ⋆ bytes tape tbs ⋆ R)
      (by framecalc using hml) hobsLen hfitO hoposEq hopLt htake (by omega)
    refine ⟨hok, ?_⟩
    have hndE : encodeTapeNode (toBA wbs) ⟨kv, av, bv⟩ =
        some [UInt8.ofNat flag.toNat].toByteArray := by
      rw [hSpec]
      by_cases hf0 : flag.toNat = 0
      · have h0 : flag = 0 := UInt64.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq
          (by rw [hflNat, hf0]; rfl))
        simp [h0]
      · have hf1 : flag.toNat = 1 := by omega
        have h1 : flag = 1 := UInt64.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq
          (by rw [hflNat, hf1]; rfl))
        simp [h1]
    exact hStep (opos + 1#64) _ _ _ hlen1 (by framecalc using hm1) hndE hop1 hop1Le htk1

private theorem encode_tape_write_uint_ok {Γ : Env} {Q : Post [i64]} {X : XPost}
    {wbs tbs obs obs' : List UInt8} {pref : List TapeNode} {pEnc : ByteArray}
    {nd : TapeNode} {wire tape out outCap opos toff val : Val i64}
    {R : Mem 64 → Prop} {ml : Mem 64} {Jk : Cont [i64]}
    (hWU : Γ.Has "bare_write_uint" writeUintSpec)
    (hml : (bytes wire wbs ⋆ bytes tape tbs ⋆ bytes out obs' ⋆ R) ml)
    (hobsLen : obs'.length = obs.length) (hcap : outCap.toNat = obs.length)
    (hoposLe : opos.toNat ≤ obs.length) (hfitO : obs.length < 2 ^ 60)
    (hoposEq : opos.toNat = pEnc.size) (htake : obs'.take opos.toNat = pEnc.data.toList)
    (hprefDec : decodeTapeNodesAt (toff.toNat / 24) (toBA tbs) 0 = some (pref, toff.toNat))
    (hndDec : decodeTapeNodeAt (toBA tbs) toff.toNat = some (nd, toff.toNat + 24))
    (h24mul : 24 * (toff.toNat / 24) = toff.toNat) (h24 : toff.toNat + 24 ≤ tbs.length)
    (hprefEnc : encodeTapeNodes (toBA wbs) pref = some pEnc)
    (hndE : encodeTapeNode (toBA wbs) nd = some (encodeUint (UInt64.ofBitVec val)))
    (hRetFail : ∀ obs1 m1, obs1.length = obs.length →
      (bytes wire wbs ⋆ bytes tape tbs ⋆ bytes out obs1 ⋆ R) m1 →
      (∀ nodes enc, decodeTapeBytes (toBA tbs) = some nodes →
        encodeTapeNodes (toBA wbs) nodes = some enc → enc.size ≤ obs.length → False) →
      Q (0xFFFFFFFFFFFFFFFF#64, ()) m1)
    (hStep : ∀ opos1 obs1 m1 nEnc, obs1.length = obs.length →
      (bytes wire wbs ⋆ bytes tape tbs ⋆ bytes out obs1 ⋆ R) m1 →
      encodeTapeNode (toBA wbs) nd = some nEnc →
      opos1.toNat = (pEnc ++ nEnc).size → opos1.toNat ≤ obs.length →
      obs1.take opos1.toNat = (pEnc ++ nEnc).data.toList → Jk (opos1, ()) m1) :
    wp Γ Q X
      (.call (as := [i64, i64, i64, i64]) (bs := [i64]) "bare_write_uint"
        (Arg.var out, Arg.var opos, Arg.var outCap, Arg.var val, ()) fun p =>
        .let_ (Op.mk (.cmp .eq i64 .bool rfl) (Arg.var p.fst, Arg.imm 0xFFFFFFFFFFFFFFFF#64, ()))
          fun p_1 =>
        .jnz (Arg.var p_1.fst) (.ret (Arg.var p.fst, ())) (.jump Jk (Arg.var p.fst, ()))) ml := by
  refine call_write_uint hWU (R := bytes wire wbs ⋆ bytes tape tbs ⋆ R)
    (by framecalc using hml) (by omega) (by omega) (by omega) ?_
  dsimp only
  by_cases hfit : opos.toNat + (encodeUint (UInt64.ofBitVec val)).data.toList.length ≤ obs'.length
  · simp only [hfit, ↓reduceIte]
    intro obs1 m1 hlen1 hpre1 hdrop1 hm1; wp_unfold
    have hne : BitVec.ofNat 64 (opos.toNat +
        (encodeUint (UInt64.ofBitVec val)).data.toList.length) ≠
        0xFFFFFFFFFFFFFFFF#64 := bv64_ofNat_ne_max (by omega)
    refine ⟨fun h => absurd h hne, fun _ => ?_⟩
    refine hStep _ obs1 m1 _ (by omega) (by framecalc using hm1) hndE ?_ ?_ ?_
    · rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), hoposEq, ByteArray.size_append]; rfl
    · rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
    · rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), ba_append_toList]
      exact take_append_of_slice hlen1 hfit hpre1 htake hdrop1
  · simp only [hfit, ↓reduceIte]
    intro obs1 m1 hlen1 hm1; wp_unfold
    refine hRetFail obs1 m1 (by omega) (by framecalc using hm1) fun nodes enc hdec henc hsz => ?_
    obtain ⟨rest, rfl⟩ := decodeTapeBytes_split hdec (by rwa [h24mul]) (by rwa [h24mul]) (by omega)
    have hge := encodeTapeNodes_split_size hprefEnc hndE henc
    change ¬ (opos.toNat + (encodeUint (UInt64.ofBitVec val)).size ≤ obs'.length) at hfit; omega

private theorem encode_tape_kind_str_datavar_ok {Γ : Env} {Q : Post [i64]} {X : XPost}
    {wbs tbs obs obs' : List UInt8} {pref : List TapeNode} {pEnc : ByteArray}
    {kv av bv : UInt64} {wire wireLen tape out outCap opos toff : Val i64}
    {R : Mem 64 → Prop} {ml : Mem 64} {J5 : Cont [i64]}
    (hWU : Γ.Has "bare_write_uint" writeUintSpec)
    (hCB : Γ.Has "bare_copy_bytes" copyBytesSpec)
    (hml : (bytes wire wbs ⋆ bytes tape tbs ⋆ bytes out obs' ⋆ R) ml)
    (hwLen : wireLen.toNat = wbs.length) (hobsLen : obs'.length = obs.length)
    (hcap : outCap.toNat = obs.length) (hfitW : wbs.length < 2 ^ 60)
    (hfitO : obs.length < 2 ^ 60) (hoposEq : opos.toNat = pEnc.size)
    (hoposLe : opos.toNat ≤ obs.length) (htake : obs'.take opos.toNat = pEnc.data.toList)
    (hprefDec : decodeTapeNodesAt (toff.toNat / 24) (toBA tbs) 0 = some (pref, toff.toNat))
    (hndDec : decodeTapeNodeAt (toBA tbs) toff.toNat = some (⟨kv, av, bv⟩, toff.toNat + 24))
    (h24mul : 24 * (toff.toNat / 24) = toff.toNat) (h24 : toff.toNat + 24 ≤ tbs.length)
    (hprefEnc : encodeTapeNodes (toBA wbs) pref = some pEnc)
    (hk : kv = tapeKindStr ∨ kv = tapeKindDataVar)
    (hRetFail : ∀ obs1 m1, obs1.length = obs.length →
      (bytes wire wbs ⋆ bytes tape tbs ⋆ bytes out obs1 ⋆ R) m1 →
      (∀ nodes enc, decodeTapeBytes (toBA tbs) = some nodes →
        encodeTapeNodes (toBA wbs) nodes = some enc → enc.size ≤ obs.length → False) →
      Q (0xFFFFFFFFFFFFFFFF#64, ()) m1)
    (hStep : ∀ opos1 obs1 m1 nEnc, obs1.length = obs.length →
      (bytes wire wbs ⋆ bytes tape tbs ⋆ bytes out obs1 ⋆ R) m1 →
      encodeTapeNode (toBA wbs) ⟨kv, av, bv⟩ = some nEnc →
      opos1.toNat = (pEnc ++ nEnc).size → opos1.toNat ≤ obs.length →
      obs1.take opos1.toNat = (pEnc ++ nEnc).data.toList → J5 (opos1, ()) m1) :
    (BitVec.ult wireLen av.toBitVec = true → Q (0xFFFFFFFFFFFFFFFF#64, ()) ml) ∧
    (BitVec.ult wireLen av.toBitVec = false →
      (BitVec.ult (wireLen - av.toBitVec) bv.toBitVec = true → Q (0xFFFFFFFFFFFFFFFF#64, ()) ml) ∧
      (BitVec.ult (wireLen - av.toBitVec) bv.toBitVec = false →
        wp Γ Q X
          (.call (as := [i64, i64, i64, i64]) (bs := [i64]) "bare_write_uint"
            (Arg.var out, Arg.var opos, Arg.var outCap, Arg.var bv.toBitVec, ()) fun p =>
            .let_ (Op.mk (.cmp .eq i64 .bool rfl)
              (Arg.var p.fst, Arg.imm 0xFFFFFFFFFFFFFFFF#64, ())) fun p_1 =>
            .jnz (Arg.var p_1.fst) (.ret (Arg.var p.fst, ()))
              (.let_ (Op.mk (.sub i64) (Arg.var outCap, Arg.var p.fst, ())) fun p_2 =>
               .let_ (Op.mk (.cmp .ugt i64 .bool rfl) (Arg.var bv.toBitVec, Arg.var p_2.fst, ()))
                 fun p_3 =>
               .jnz (Arg.var p_3.fst) (.ret (Arg.imm 0xFFFFFFFFFFFFFFFF#64, ()))
                 (.call (as := [i64, i64, i64, i64, i64]) (bs := [i64]) "bare_copy_bytes"
                   (Arg.var wire, Arg.var av.toBitVec, Arg.var out, Arg.var p.fst,
                     Arg.var bv.toBitVec, ())
                   fun p => .jump J5 (Arg.var p.fst, ())))) ml)) := by
  let nd : TapeNode := ⟨kv, av, bv⟩
  have havNat : av.toBitVec.toNat = av.toNat := rfl
  have hbvNat : bv.toBitVec.toNat = bv.toNat := rfl
  have hFailNone : encodeTapeNode (toBA wbs) nd = none → Q (0xFFFFFFFFFFFFFFFF#64, ()) ml :=
    fun hnone => hRetFail obs' ml hobsLen hml fun nodes enc hdec henc _ => by
      obtain ⟨rest, rfl⟩ := decodeTapeBytes_split hdec (by rwa [h24mul]) (by rwa [h24mul])
        (by omega)
      rw [encodeTapeNodes_split_none hnone] at henc; cases henc
  have hndSpec : encodeTapeNode (toBA wbs) nd = if av.toNat + bv.toNat ≤ wbs.length then
      some (encodeUint bv ++ (toBA wbs).extract av.toNat (av.toNat + bv.toNat)) else none := by
    unfold encodeTapeNode; rcases hk with h | h <;>
      (simp [nd, h, toBA_size, tapeKindUint, tapeKindInt, tapeKindFixedScalar, tapeKindBool,
        tapeKindVoid, tapeKindStr, tapeKindDataVar]; rfl)
  refine ⟨fun hgtA => hFailNone (by
      have : ¬ (av.toNat + bv.toNat ≤ wbs.length) := by
        simp only [BitVec.ult, hwLen, havNat] at hgtA; have := of_decide_eq_true hgtA; omega
      rw [hndSpec]; simp [this]), fun hleA => ?_⟩
  have haLeW : av.toNat ≤ wbs.length := by
    simp only [BitVec.ult, hwLen, havNat] at hleA; have := of_decide_eq_false hleA; omega
  have hremW : (wireLen - av.toBitVec).toNat = wbs.length - av.toNat := by bv_omega
  refine ⟨fun hgtB => hFailNone (by
      have : ¬ (av.toNat + bv.toNat ≤ wbs.length) := by
        simp only [BitVec.ult, hremW, hbvNat] at hgtB; have := of_decide_eq_true hgtB; omega
      rw [hndSpec]; simp [this]), fun hleB => ?_⟩
  have habLeW : av.toNat + bv.toNat ≤ wbs.length := by
    simp only [BitVec.ult, hremW, hbvNat] at hleB; have := of_decide_eq_false hleB; omega
  have hndE : encodeTapeNode (toBA wbs) nd =
      some (encodeUint bv ++ (toBA wbs).extract av.toNat (av.toNat + bv.toNat)) := by
    rw [hndSpec]; simp [habLeW]
  have hbvId : UInt64.ofBitVec bv.toBitVec = bv := by cases bv; rfl
  refine call_write_uint hWU (R := bytes wire wbs ⋆ bytes tape tbs ⋆ R)
    (by framecalc using hml) (by omega) (by omega) (by omega) ?_
  dsimp only; rw [hbvId]
  by_cases hfit1 : opos.toNat + (encodeUint bv).data.toList.length ≤ obs'.length
  · simp only [hfit1, ↓reduceIte]; intro obs1 m1 hlen1 hpre1 hdrop1 hm1; wp_unfold
    have hne1 : BitVec.ofNat 64 (opos.toNat + (encodeUint bv).data.toList.length) ≠
        0xFFFFFFFFFFFFFFFF#64 := bv64_ofNat_ne_max (by omega)
    refine ⟨fun h => absurd h hne1, fun _ => ?_⟩
    have hop1Le : opos.toNat + (encodeUint bv).size ≤ obs.length := by
      have h1 : opos.toNat + (encodeUint bv).size ≤ obs'.length := hfit1; omega
    have hop1Nat : (BitVec.ofNat 64 (opos.toNat + (encodeUint bv).data.toList.length)).toNat =
        opos.toNat + (encodeUint bv).size := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; rfl
    have hremO : (outCap -
        BitVec.ofNat 64 (opos.toNat + (encodeUint bv).data.toList.length)).toNat =
        obs.length - (opos.toNat + (encodeUint bv).size) := by
      rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, hcap, hop1Nat]; exact hop1Le),
          hcap, hop1Nat]
    refine ⟨fun hgtO => ?_, fun hleO => ?_⟩
    · have hgtO' : obs.length < opos.toNat + (encodeUint bv).size + bv.toNat := by
        simp only [BitVec.ult, hremO, hbvNat] at hgtO; have := of_decide_eq_true hgtO; omega
      refine hRetFail obs1 m1 (by omega) (by framecalc using hm1) fun nodes enc hdec henc hsz => ?_
      obtain ⟨rest, rfl⟩ := decodeTapeBytes_split hdec (by rwa [h24mul]) (by rwa [h24mul])
        (by omega)
      have hge := encodeTapeNodes_split_size hprefEnc hndE henc
      rw [ByteArray.size_append, ByteArray.size_extract, toBA_size] at hge; omega
    · have hleO' : opos.toNat + (encodeUint bv).size + bv.toNat ≤ obs.length := by
        simp only [BitVec.ult, hremO, hbvNat] at hleO; have := of_decide_eq_false hleO; omega
      refine call_copy_bytes hCB (R := bytes tape tbs ⋆ R) (by framecalc using hm1)
        (by rw [havNat, hbvNat]; exact habLeW)
        (by rw [hop1Nat, hbvNat]; omega) hfitW (by omega) ?_
      intro obs2 m2 hlen2 hpre2 hdrop2 hm2; wp_unfold
      have htk1 : obs1.take (opos.toNat + (encodeUint bv).size) =
          (pEnc ++ encodeUint bv).data.toList := by
        rw [ba_append_toList]; exact take_append_of_slice hlen1 hfit1 hpre1 htake hdrop1
      rw [hop1Nat] at hpre2 hdrop2 ⊢; rw [havNat] at hdrop2; rw [hbvNat] at hdrop2 ⊢
      have htk2 : obs2.take (opos.toNat + (encodeUint bv).size + bv.toNat) =
          (pEnc ++ (encodeUint bv ++
            (toBA wbs).extract av.toNat (av.toNat + bv.toNat))).data.toList := by
        have htk := take_append_of_slice hlen2
          (by omega : opos.toNat + (encodeUint bv).size + bv.toNat ≤ obs1.length) hpre2 htk1 hdrop2
        have hex := toBA_extract_toList wbs av.toNat (av.toNat + bv.toNat) (by omega) habLeW
        simp only [Nat.add_sub_cancel_left] at hex
        rw [htk, ← hex, ba_append_toList, ba_append_toList, ba_append_toList, List.append_assoc]
      refine hStep _ obs2 m2 _ (by omega) (by framecalc using hm2) hndE ?_ ?_ ?_
      · rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), hoposEq,
            ByteArray.size_append, ByteArray.size_append, ByteArray.size_extract, toBA_size]; omega
      · rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
      · rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact htk2
  · simp only [hfit1, ↓reduceIte]
    intro obs1 m1 hlen1 hm1; wp_unfold
    refine hRetFail obs1 m1 (by omega) (by framecalc using hm1) fun nodes enc hdec henc hsz => ?_
    obtain ⟨rest, rfl⟩ := decodeTapeBytes_split hdec (by rwa [h24mul]) (by rwa [h24mul]) (by omega)
    have hge := encodeTapeNodes_split_size hprefEnc hndE henc; rw [ByteArray.size_append] at hge
    change ¬ (opos.toNat + (encodeUint bv).size ≤ obs'.length) at hfit1; omega

private theorem encode_tape_loop_exit_ok {Q : Post [i64]}
    {wbs tbs obs obs' : List UInt8} {pref : List TapeNode} {pEnc : ByteArray}
    {wire tape tapeBytes out opos toff : Val i64} {R : Mem 64 → Prop} {ml : Mem 64}
    (hml : (bytes wire wbs ⋆ bytes tape tbs ⋆ bytes out obs' ⋆ R) ml)
    (htLen : tapeBytes.toNat = tbs.length) (hobsLen : obs'.length = obs.length)
    (_hfitO : obs.length < 2 ^ 60) (htoffLe : toff.toNat ≤ tbs.length)
    (htoffMod : toff.toNat % 24 = 0) (hoposLe : opos.toNat ≤ obs.length)
    (hoposEq : opos.toNat = pEnc.size) (htake : obs'.take opos.toNat = pEnc.data.toList)
    (hprefDec : decodeTapeNodesAt (toff.toNat / 24) (toBA tbs) 0 = some (pref, toff.toNat))
    (hprefEnc : encodeTapeNodes (toBA wbs) pref = some pEnc)
    (hlt24 : BitVec.ule 24 (tapeBytes - toff) = false)
    (hRetFail : ∀ obs1 m1, obs1.length = obs.length →
      (bytes wire wbs ⋆ bytes tape tbs ⋆ bytes out obs1 ⋆ R) m1 →
      (∀ nodes enc, decodeTapeBytes (toBA tbs) = some nodes →
        encodeTapeNodes (toBA wbs) nodes = some enc → enc.size ≤ obs.length → False) →
      Q (0xFFFFFFFFFFFFFFFF#64, ()) m1)
    (hQ : ∀ (ret : BitVec 64) (obs1 : List UInt8) (m1 : Mem 64),
      obs1.length = obs.length → (bytes wire wbs ⋆ bytes tape tbs ⋆ bytes out obs1 ⋆ R) m1 →
      (ret ≠ 0xFFFFFFFFFFFFFFFF#64 → ∃ nodes enc, decodeTapeBytes (toBA tbs) = some nodes ∧
        encodeTapeNodes (toBA wbs) nodes = some enc ∧ ret.toNat = enc.size ∧
        enc.size ≤ obs1.length ∧ obs1.take enc.size = enc.data.toList) →
      (∀ nodes enc, decodeTapeBytes (toBA tbs) = some nodes →
        encodeTapeNodes (toBA wbs) nodes = some enc → enc.size ≤ obs.length →
        ret = BitVec.ofNat 64 enc.size ∧ obs1.take enc.size = enc.data.toList) →
      Q (ret, ()) m1) :
    (toff ≠ tapeBytes → Q (0xFFFFFFFFFFFFFFFF#64, ()) ml) ∧
    (toff = tapeBytes → Q (opos, ()) ml) := by
  have hrem : (tapeBytes - toff).toNat = tbs.length - toff.toNat := by bv_omega
  have hlt : tbs.length - toff.toNat < 24 := by
    simp only [BitVec.ule, hrem] at hlt24; have := of_decide_eq_false hlt24
    have hc : (24 : BitVec 64).toNat = 24 := rfl; omega
  refine ⟨fun hne => ?_, fun heq => ?_⟩
  · have hne' : toff.toNat ≠ tbs.length := fun h => hne (BitVec.eq_of_toNat_eq (by rw [htLen, h]))
    have hmodNe : tbs.length % 24 ≠ 0 := by omega
    refine hRetFail obs' ml hobsLen hml fun nodes _ hdec _ _ => ?_
    unfold decodeTapeBytes at hdec; simp [toBA_size, beq_false_of_ne hmodNe] at hdec
  · have heq' : toff.toNat = tbs.length := by rw [← htLen, heq]
    have hdecB : decodeTapeBytes (toBA tbs) = some pref := by
      unfold decodeTapeBytes
      simp only [toBA_size, ← heq', htoffMod, beq_self_eq_true, ↓reduceIte, hprefDec]; rfl
    refine hQ opos obs' ml hobsLen hml (fun _ => ⟨pref, pEnc, hdecB, hprefEnc, hoposEq,
        by omega, by rw [← hoposEq]; exact htake⟩) fun nodes enc hdec henc _ => ?_
    rw [hdecB, Option.some.injEq] at hdec; subst hdec
    rw [hprefEnc, Option.some.injEq] at henc; subst henc
    exact ⟨BitVec.eq_of_toNat_eq (by rw [hoposEq, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega)]), by rw [← hoposEq]; exact htake⟩

theorem bare_encode_tape_wp (Γ : Env)
    (hRD64 : Γ.Has "bare_rd_u64" rdU64Spec)
    (hWU : Γ.Has "bare_write_uint" writeUintSpec)
    (hZE : Γ.Has "bare_zigzag_enc" zigzagEncSpec)
    (hWF : Γ.Has "bare_write_fixed_le" writeFixedLeSpec)
    (hCB : Γ.Has "bare_copy_bytes" copyBytesSpec) :
    ∀ xs m Q X, encodeTapeSpec xs m Q X → Func.wp Γ bare_encode_tape_body xs m Q X := by
  rintro ⟨wire, wireLen, tape, tapeBytes, out, outCap, ⟨⟩⟩ mem Q X
    ⟨wbs, tbs, obs, R, hm, hwLen, htLen, hcap, hfitW, hfitT, hfitO, hQ⟩
  have hRetFail : ∀ obs1 m1, obs1.length = obs.length →
      (bytes wire wbs ⋆ bytes tape tbs ⋆ bytes out obs1 ⋆ R) m1 →
      (∀ nodes enc, decodeTapeBytes (toBA tbs) = some nodes →
        encodeTapeNodes (toBA wbs) nodes = some enc → enc.size ≤ obs.length → False) →
      Q (0xFFFFFFFFFFFFFFFF#64, ()) m1 := fun obs1 m1 hlen1 hm1 hno =>
    hQ 0xFFFFFFFFFFFFFFFF#64 obs1 m1 hlen1 hm1 (fun h => absurd rfl h)
      (fun nodes enc hd he hle => False.elim (hno nodes enc hd he hle))
  unfold Func.wp bare_encode_tape_body
  wp_unfold
  refine wp_loop_inv (ts := [i64, i64])
    (fun (toff, opos, ()) ml =>
      ∃ (obs' : List UInt8) (pref : List TapeNode) (pEnc : ByteArray),
        (bytes wire wbs ⋆ bytes tape tbs ⋆ bytes out obs' ⋆ R) ml ∧
        obs'.length = obs.length ∧
        toff.toNat ≤ tbs.length ∧ toff.toNat % 24 = 0 ∧
        opos.toNat ≤ obs.length ∧ opos.toNat = pEnc.size ∧
        obs'.take opos.toNat = pEnc.data.toList ∧
        decodeTapeNodesAt (toff.toNat / 24) (toBA tbs) 0 = some (pref, toff.toNat) ∧
        encodeTapeNodes (toBA wbs) pref = some pEnc)
    (fun (toff, _, ()) _ => tbs.length - toff.toNat)
    (fun J hJ => ?_) (fun J (toff, opos, ()) ml hinv ih => ?_)
  · refine hJ (0#64, 0#64, ()) mem ⟨obs, [], ByteArray.empty, hm, rfl, Nat.zero_le _, rfl,
      Nat.zero_le _, rfl, by simp, ?_, rfl⟩
    show decodeTapeNodesAt 0 (toBA tbs) 0 = some ([], 0)
    simp [decodeTapeNodesAt]
  · rcases hinv with ⟨obs', pref, pEnc, hml, hobsLen, htoffLe, htoffMod, hoposLe, hoposEq,
      htake, hprefDec, hprefEnc⟩
    wp_unfold
    have hrem : (tapeBytes - toff).toNat = tbs.length - toff.toNat := by bv_omega
    refine ⟨fun hge24 => ?_, fun hlt24 => ?_⟩
    · have h24 : toff.toNat + 24 ≤ tbs.length := by
        simp only [BitVec.ule, hrem] at hge24
        have := of_decide_eq_true hge24
        have hc : (24 : BitVec 64).toNat = 24 := rfl; omega
      have hmlT : (bytes tape tbs ⋆ (bytes wire wbs ⋆ bytes out obs' ⋆ R)) ml := by
        framecalc using hml
      obtain ⟨_, _, _, _, hkDec⟩ := decodeU64At_eq_split (bs := tbs) (off := toff.toNat) (by omega)
      obtain ⟨_, _, _, _, haDec⟩ := decodeU64At_eq_split (bs := tbs) (off := toff.toNat + 8)
        (by omega)
      obtain ⟨_, _, _, _, hbDec⟩ := decodeU64At_eq_split (bs := tbs) (off := toff.toNat + 16)
        (by omega)
      generalize hkEq : (UInt64.ofNat _ : UInt64) = kv at hkDec
      generalize haEq : (UInt64.ofNat _ : UInt64) = av at haDec
      generalize hbEq : (UInt64.ofNat _ : UInt64) = bv at hbDec
      clear hkEq haEq hbEq
      have hndDec := decodeTapeNodeAt_of_u64s hkDec haDec hbDec
      let nd : TapeNode := ⟨kv, av, bv⟩
      have h24mul : 24 * (toff.toNat / 24) = toff.toNat := by omega
      have hFailNone : encodeTapeNode (toBA wbs) nd = none → Q (0xFFFFFFFFFFFFFFFF#64, ()) ml :=
        fun hnone => hRetFail obs' ml hobsLen hml fun nodes enc hdec henc _ => by
          obtain ⟨rest, rfl⟩ := decodeTapeBytes_split hdec (by rwa [h24mul]) (by rwa [h24mul])
            (by omega)
          rw [encodeTapeNodes_split_none hnone] at henc; cases henc
      refine call_rd_u64 hRD64 hmlT rfl (by omega) hfitT hkDec ?_; wp_unfold
      refine call_rd_u64 hRD64 hmlT (n := toff.toNat + 8) (by bv_omega) (by omega) hfitT haDec ?_
      wp_unfold
      refine call_rd_u64 hRD64 hmlT (n := toff.toNat + 16) (by bv_omega) (by omega) hfitT hbDec ?_
      wp_unfold
      rintro ⟨Jstep, ⟨⟩⟩ ⟨hJstep, ⟨⟩⟩
      have hStepOk : ∀ (opos1 : Val i64) (obs1 : List UInt8) (m1 : Mem 64) (nEnc : ByteArray),
          obs1.length = obs.length →
          (bytes wire wbs ⋆ bytes tape tbs ⋆ bytes out obs1 ⋆ R) m1 →
          encodeTapeNode (toBA wbs) nd = some nEnc →
          opos1.toNat = (pEnc ++ nEnc).size →
          opos1.toNat ≤ obs.length →
          obs1.take opos1.toNat = (pEnc ++ nEnc).data.toList →
          Jstep (opos1, ()) m1 := fun opos1 obs1 m1 nEnc hlen1 hm1 hndE hop1 hop1Le htk1 => by
        refine hJstep (opos1, ()) m1 ?_; wp_unfold
        have ht24 : (toff + 24).toNat = toff.toNat + 24 := by bv_omega
        refine ih (toff + 24, opos1, ()) m1 (by dsimp only; rw [ht24]; omega)
          ⟨obs1, pref ++ [nd], pEnc ++ nEnc, hm1, hlen1, by rw [ht24]; omega, by rw [ht24]; omega,
           hop1Le, hop1, htk1, ?_, ?_⟩
        · rw [ht24, show (toff.toNat + 24) / 24 = toff.toNat / 24 + 1 by omega,
              decodeTapeNodesAt_add, hprefDec]
          simp [decodeTapeNodesAt, hndDec, show toff.toNat + 24 ≤ (toBA tbs).size by
            rw [toBA_size]; omega]; rfl
        · rw [encodeTapeNodes_append, hprefEnc]
          simp [encodeTapeNodes, hndE]
      have havNat : av.toBitVec.toNat = av.toNat := rfl
      have hbvNat : bv.toBitVec.toNat = bv.toNat := rfl
      have hU64Eq : ∀ n : Nat, n < 20 →
          (kv.toBitVec = BitVec.ofNat 64 n ↔ kv = UInt64.ofNat n) := fun n hn => by
        constructor
        · intro h; apply UInt64.eq_of_toBitVec_eq; rw [h, u64_ofNat_toBitVec (by omega)]
        · intro h; rw [h, u64_ofNat_toBitVec (by omega)]
      -- Group 1: kind ∈ {0, 8, 10, 12, 13} (encodeUint b)
      rintro ⟨Jwu, ⟨⟩⟩ ⟨hJwu, ⟨⟩⟩
      have hDoWU : (kv = tapeKindUint ∨ kv = tapeKindEnum ∨ kv = tapeKindListVar ∨
          kv = tapeKindMap ∨ kv = tapeKindUnion) → Jwu () ml := fun hk => by
        refine hJwu () ml ?_
        have hndE : encodeTapeNode (toBA wbs) nd =
            some (encodeUint (UInt64.ofBitVec bv.toBitVec)) := by
          have hbId : UInt64.ofBitVec bv.toBitVec = bv := by cases bv; rfl
          rw [hbId]; unfold encodeTapeNode
          rcases hk with h | h | h | h | h <;>
            simp [nd, h, tapeKindUint, tapeKindInt, tapeKindFixedScalar, tapeKindBool,
              tapeKindVoid, tapeKindStr, tapeKindDataVar, tapeKindDataFixed, tapeKindEnum,
              tapeKindOpt, tapeKindListVar, tapeKindListFixed, tapeKindMap, tapeKindUnion]
        exact encode_tape_write_uint_ok hWU hml hobsLen hcap hoposLe hfitO hoposEq htake
          hprefDec hndDec h24mul h24 hprefEnc hndE hRetFail hStepOk
      wp_unfold
      refine ⟨fun h => hDoWU (Or.inl ((hU64Eq 0 (by decide)).mp h)), fun hk0 =>
        ⟨fun h => hDoWU (Or.inr (Or.inl ((hU64Eq 8 (by decide)).mp h))), fun hk8 =>
        ⟨fun h => hDoWU (Or.inr (Or.inr (Or.inl ((hU64Eq 10 (by decide)).mp h)))), fun hk10 =>
        ⟨fun h => hDoWU (Or.inr (Or.inr (Or.inr (Or.inl ((hU64Eq 12 (by decide)).mp h))))),
        fun hk12 =>
        ⟨fun h => hDoWU (Or.inr (Or.inr (Or.inr (Or.inr ((hU64Eq 13 (by decide)).mp h))))),
        fun hk13 => ?_⟩⟩⟩⟩⟩
      -- kind == 1 (int)
      rintro ⟨J1, ⟨⟩⟩ ⟨hJ1, ⟨⟩⟩
      have hStep1 := fun opos1 obs1 m1 nEnc hl1 hm1 hne hop1 hop1Le htk1 =>
        hJ1 (opos1, ()) m1
          (by wp_unfold; exact hStepOk opos1 obs1 m1 nEnc hl1 hm1 hne hop1 hop1Le htk1)
      wp_unfold
      refine ⟨fun hk1 => ?_, fun hnk1 => ?_⟩
      · have hkv1 : kv = tapeKindInt := (hU64Eq 1 (by decide)).mp hk1
        refine call_zigzag_enc hZE ?_
        have hndE : encodeTapeNode (toBA wbs) nd =
            some (encodeUint (UInt64.ofBitVec (zigzagEncode (Int64.ofUInt64
              (UInt64.ofBitVec bv.toBitVec))).toBitVec)) := by
          have hbId : UInt64.ofBitVec bv.toBitVec = bv := by cases bv; rfl
          have hzId : UInt64.ofBitVec (zigzagEncode (Int64.ofUInt64 bv)).toBitVec =
              zigzagEncode (Int64.ofUInt64 bv) := by cases (zigzagEncode (Int64.ofUInt64 bv)); rfl
          rw [hbId, hzId]; unfold encodeTapeNode encodeInt
          simp [nd, hkv1, tapeKindInt, tapeKindUint]
        exact encode_tape_write_uint_ok hWU hml hobsLen hcap hoposLe hfitO hoposEq htake
          hprefDec hndDec h24mul h24 hprefEnc hndE hRetFail hStep1
      -- kind == 2 (fixed scalar)
      rintro ⟨J2, ⟨⟩⟩ ⟨hJ2, ⟨⟩⟩
      have hStep2 := fun opos1 obs1 m1 nEnc hl1 hm1 hne hop1 hop1Le htk1 =>
        hJ2 (opos1, ()) m1
          (by wp_unfold; exact hStep1 opos1 obs1 m1 nEnc hl1 hm1 hne hop1 hop1Le htk1)
      wp_unfold
      refine ⟨fun hk2 => ?_, fun hnk2 => ?_⟩
      · have hkv2 : kv = tapeKindFixedScalar := (hU64Eq 2 (by decide)).mp hk2
        rintro ⟨Jwf, ⟨⟩⟩ ⟨hJwf, ⟨⟩⟩
        have hDoWF : (av.toNat = 1 ∨ av.toNat = 2 ∨ av.toNat = 4 ∨ av.toNat = 8) → Jwf () ml :=
          fun haV => by
            refine hJwf () ml ?_; wp_unfold
            have hndE := encode_tape_fixed_scalar_eq (wbs := wbs) (bv := bv) hkv2 haV
            refine call_write_fixed_le hWF (R := bytes wire wbs ⋆ bytes tape tbs ⋆ R)
              (by framecalc using hml) (by omega) (by omega) (by omega)
              (by rw [havNat]; exact haV) ?_
            rw [havNat, hbvNat]
            by_cases hfit : opos.toNat + av.toNat ≤ obs'.length
            · simp only [hfit, ↓reduceIte]
              intro obs1 m1 hlen1 hpre1 hdrop1 hm1; wp_unfold
              have hne : BitVec.ofNat 64 (opos.toNat + av.toNat) ≠ 0xFFFFFFFFFFFFFFFF#64 :=
                bv64_ofNat_ne_max (by omega)
              refine ⟨fun h => absurd h hne, fun _ => ?_⟩
              have hszEnc : (encodeFixedLE av.toNat (bv.toNat % 256 ^ av.toNat)).size = av.toNat :=
                encodeFixedLE_size _ _
              refine hStep2 _ obs1 m1 _ (by omega) (by framecalc using hm1) hndE ?_ ?_ ?_
              · rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), hoposEq,
                    ByteArray.size_append, hszEnc]
              · rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
              · rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), ba_append_toList]
                exact take_append_of_slice hlen1 hfit hpre1 htake hdrop1
            · simp only [hfit, ↓reduceIte]; wp_unfold
              refine ⟨fun _ => ?_, fun h => absurd rfl h⟩
              refine hRetFail obs' ml hobsLen hml fun nodes enc hdec henc hsz => ?_
              obtain ⟨rest, rfl⟩ := decodeTapeBytes_split hdec (by rwa [h24mul]) (by rwa [h24mul])
                (by omega)
              have hge := encodeTapeNodes_split_size hprefEnc hndE henc
              rw [encodeFixedLE_size] at hge; omega
        wp_unfold
        refine ⟨fun ha1 => ⟨fun ha2 => ⟨fun ha4 => ⟨fun ha8 => ?_,
            fun h => hDoWF (Or.inr (Or.inr (Or.inr (by rw [← havNat, h]; rfl))))⟩,
            fun h => hDoWF (Or.inr (Or.inr (Or.inl (by rw [← havNat, h]; rfl))))⟩,
            fun h => hDoWF (Or.inr (Or.inl (by rw [← havNat, h]; rfl)))⟩,
            fun h => hDoWF (Or.inl (by rw [← havNat, h]; rfl))⟩
        exact hFailNone (encode_tape_fixed_scalar_none hkv2 ha1 ha2 ha4 ha8)
      -- kind == 3 (bool)
      rintro ⟨J3, ⟨⟩⟩ ⟨hJ3, ⟨⟩⟩
      have hStep3 := fun opos1 obs1 m1 nEnc hl1 hm1 hne hop1 hop1Le htk1 =>
        hJ3 (opos1, ()) m1
          (by wp_unfold; exact hStep2 opos1 obs1 m1 nEnc hl1 hm1 hne hop1 hop1Le htk1)
      wp_unfold
      refine ⟨fun hk3 => ?_, fun hnk3 => ?_⟩
      · have hkv3 : kv = tapeKindBool := (hU64Eq 3 (by decide)).mp hk3
        exact encode_tape_kind_bool_opt_ok (flag := bv) hml hobsLen hcap hfitO hoposEq htake
          hprefDec hndDec h24mul h24 hprefEnc (by
            unfold encodeTapeNode
            simp only [hkv3, show (tapeKindBool == tapeKindUint) = false by decide,
              show (tapeKindBool == tapeKindInt) = false by decide,
              show (tapeKindBool == tapeKindFixedScalar) = false by decide,
              beq_self_eq_true, Bool.false_eq_true, ↓reduceIte])
          hRetFail hStep3
      -- kind ∈ {4, 11, 14} (0 bytes)
      rintro ⟨J4, ⟨⟩⟩ ⟨hJ4, ⟨⟩⟩
      have hStep4 := fun opos1 obs1 m1 nEnc hl1 hm1 hne hop1 hop1Le htk1 =>
        hJ4 (opos1, ()) m1
          (by wp_unfold; exact hStep3 opos1 obs1 m1 nEnc hl1 hm1 hne hop1 hop1Le htk1)
      have hDoNop : (kv = tapeKindVoid ∨ kv = tapeKindListFixed ∨ kv = tapeKindStruct) →
          J4 (opos, ()) ml := fun hk => by
        have hndE : encodeTapeNode (toBA wbs) nd = some ByteArray.empty := by
          unfold encodeTapeNode
          rcases hk with h | h | h <;>
            simp [nd, h, tapeKindUint, tapeKindInt, tapeKindFixedScalar, tapeKindBool,
              tapeKindVoid, tapeKindStr, tapeKindDataVar, tapeKindDataFixed, tapeKindEnum,
              tapeKindOpt, tapeKindListVar, tapeKindListFixed, tapeKindMap, tapeKindUnion,
              tapeKindStruct]
        exact hStep4 opos obs' ml ByteArray.empty hobsLen hml hndE
          (by rw [hoposEq, ByteArray.append_empty]) hoposLe
          (by rw [ByteArray.append_empty]; exact htake)
      wp_unfold
      refine ⟨fun h => hDoNop (Or.inl ((hU64Eq 4 (by decide)).mp h)), fun hnk4 =>
        ⟨fun h => hDoNop (Or.inr (Or.inl ((hU64Eq 11 (by decide)).mp h))), fun hnk11 =>
        ⟨fun h => hDoNop (Or.inr (Or.inr ((hU64Eq 14 (by decide)).mp h))), fun hnk14 => ?_⟩⟩⟩
      -- kind ∈ {5, 6} (str / data_var)
      rintro ⟨J5, ⟨⟩⟩ ⟨hJ5, ⟨⟩⟩
      have hStep5 := fun opos1 obs1 m1 nEnc hl1 hm1 hne hop1 hop1Le htk1 =>
        hJ5 (opos1, ()) m1
          (by wp_unfold; exact hStep4 opos1 obs1 m1 nEnc hl1 hm1 hne hop1 hop1Le htk1)
      rintro ⟨Jsd, ⟨⟩⟩ ⟨hJsd, ⟨⟩⟩
      have hDoSD : (kv = tapeKindStr ∨ kv = tapeKindDataVar) → Jsd () ml := fun hk => by
        refine hJsd () ml ?_; wp_unfold
        exact encode_tape_kind_str_datavar_ok hWU hCB hml hwLen hobsLen hcap hfitW hfitO
          hoposEq hoposLe htake hprefDec hndDec h24mul h24 hprefEnc hk hRetFail hStep5
      wp_unfold
      refine ⟨fun h => hDoSD (Or.inl ((hU64Eq 5 (by decide)).mp h)), fun hnk5 =>
        ⟨fun h => hDoSD (Or.inr ((hU64Eq 6 (by decide)).mp h)), fun hnk6 => ?_⟩⟩
      -- kind == 7 (data_fixed)
      rintro ⟨J7, ⟨⟩⟩ ⟨hJ7, ⟨⟩⟩
      have hStep7 := fun opos1 obs1 m1 nEnc hl1 hm1 hne hop1 hop1Le htk1 =>
        hJ7 (opos1, ()) m1
          (by wp_unfold; exact hStep5 opos1 obs1 m1 nEnc hl1 hm1 hne hop1 hop1Le htk1)
      wp_unfold
      refine ⟨fun hk7 => ?_, fun hnk7 => ?_⟩
      · exact encode_tape_kind_data_fixed_ok hCB hml hwLen hobsLen hcap hfitW hfitO hoposEq
          hoposLe htake hprefDec hndDec h24mul h24 hprefEnc ((hU64Eq 7 (by decide)).mp hk7)
          hRetFail hStep7
      -- kind == 9 (opt) vs invalid kind
      refine ⟨fun hk9 => ?_, fun hnk9 => ?_⟩
      · have hkv9 : kv = tapeKindOpt := (hU64Eq 9 (by decide)).mp hk9
        exact encode_tape_kind_bool_opt_ok (flag := av) hml hobsLen hcap hfitO hoposEq htake
          hprefDec hndDec h24mul h24 hprefEnc (by
            unfold encodeTapeNode
            simp only [hkv9, show (tapeKindOpt == tapeKindUint) = false by decide,
              show (tapeKindOpt == tapeKindInt) = false by decide,
              show (tapeKindOpt == tapeKindFixedScalar) = false by decide,
              show (tapeKindOpt == tapeKindBool) = false by decide,
              show (tapeKindOpt == tapeKindVoid) = false by decide,
              show (tapeKindOpt == tapeKindStr) = false by decide,
              show (tapeKindOpt == tapeKindDataVar) = false by decide,
              show (tapeKindOpt == tapeKindDataFixed) = false by decide,
              show (tapeKindOpt == tapeKindEnum) = false by decide,
              beq_self_eq_true, Bool.false_or, Bool.false_eq_true, ↓reduceIte])
          hRetFail hStep7
      · exact hFailNone (encode_tape_invalid_none hk0 hnk1 hnk2 hnk3 hnk4 hnk5 hnk6 hnk7 hk8
          hnk9 hk10 hnk11 hk12 hk13 hnk14)
    · exact encode_tape_loop_exit_ok hml htLen hobsLen hfitO htoffLe htoffMod hoposLe hoposEq
        htake hprefDec hprefEnc hlt24 hRetFail hQ

end

end LeanQbe.T.Frontend.Bare.Vm
