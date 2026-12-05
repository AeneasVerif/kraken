/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.FastInterp.Byte3Det
import LeanQbe.T.Det.FlatInterpDet
import LeanQbe.T.Module
import LeanQbe.T.IL
import LeanQbe.T.FastInterp.Instr
import LeanQbe.T.FastInterp.Compile
import LeanQbe.T.Notation
import LeanQbe.T.Logic.Rules
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Logic.MemLemmas
meta import LeanQbe.T.FastInterp.Byte3Det
meta import LeanQbe.T.Notation
meta import LeanQbe.T.Det.FlatInterpDet
meta import LeanQbe.T.Module
meta import LeanQbe.T.IL
meta import LeanQbe.T.FastInterp.Instr
meta import LeanQbe.T.FastInterp.Compile

/-! # 3-Array (`ByteArray → ByteArray → ByteArray`) Determinism & Bridge Tests -/

set_option autoImplicit false
namespace LeanQbeTest.T.FastInterpByte3DetTest
open Std Std.ExtHashMap LeanQbe.T LeanQbe.T.FastInterp LeanQbe.T.Native

/-! ## 1. Pure 3-Array Mix Spec & Byte/Index Helpers -/

private def emptyEnv : Env := fun _ _ _ _ _ _ _ => False

private def mixByte (b1 b2 : ByteArray) (i : Nat) : UInt8 :=
  let x1 := if h1 : b1.size = 0 then 0x55
    else b1[i % b1.size]'(Nat.mod_lt i (Nat.pos_of_ne_zero h1))
  let x2 := if h2 : b2.size = 0 then 0xAA
    else b2[i % b2.size]'(Nat.mod_lt i (Nat.pos_of_ne_zero h2))
  x1 ^^^ x2

private def mixOut (b1 b2 : ByteArray) (outLen : Nat) : ByteArray :=
  ⟨Array.ofFn fun (i : Fin outLen) => mixByte b1 b2 i.1⟩

private def mixRc (b1 b2 : ByteArray) (k : Nat) : UInt64 :=
  (List.range k).foldl (fun acc i => acc + (mixByte b1 b2 i).toUInt64) 0

private theorem ba_len (b : ByteArray) : b.data.toList.length = b.size := Array.length_toList
private theorem mixRc_succ (b1 b2 : ByteArray) (k : Nat) :
    mixRc b1 b2 (k + 1) = mixRc b1 b2 k + (mixByte b1 b2 k).toUInt64 := by
  simp [mixRc, List.range_succ, List.foldl_append]

private theorem u8_xor_bv (x y : UInt8) :
    UInt8.ofBitVec (BitVec.setWidth 8 (x.toBitVec.setWidth 64 ^^^ y.toBitVec.setWidth 64)) =
      x ^^^ y ∧ (x.toBitVec.setWidth 64 ^^^ y.toBitVec.setWidth 64).toNat = (x ^^^ y).toNat := by
  have hx := x.toNat_lt; have hy := y.toNat_lt
  have hxt : (x.toBitVec.setWidth 64 ^^^ y.toBitVec.setWidth 64).toNat = x.toNat ^^^ y.toNat := by
    simp [BitVec.toNat_xor, Nat.mod_eq_of_lt (by omega : x.toNat < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : y.toNat < 2 ^ 64)]
  exact ⟨UInt8.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq (by
    rw [BitVec.toNat_setWidth, hxt, Nat.mod_eq_of_lt (Nat.xor_lt_two_pow hx hy), UInt8.toBitVec_xor]
    simp [BitVec.toNat_xor])), by rw [hxt, UInt8.toNat_xor]⟩

private theorem mixByte_mod_toBitVec (b1 b2 : ByteArray) (i : Nat) :
    let x1 : BitVec 64 := if h1 : b1.size = 0 then (0x55 : UInt8).toBitVec.setWidth 64
      else (b1[i % b1.size]'(Nat.mod_lt i (Nat.pos_of_ne_zero h1))).toBitVec.setWidth 64
    let x2 : BitVec 64 := if h2 : b2.size = 0 then (0xAA : UInt8).toBitVec.setWidth 64
      else (b2[i % b2.size]'(Nat.mod_lt i (Nat.pos_of_ne_zero h2))).toBitVec.setWidth 64
    UInt8.ofBitVec (BitVec.setWidth 8 (x1 ^^^ x2)) = mixByte b1 b2 i ∧
    (x1 ^^^ x2).toNat = (mixByte b1 b2 i).toNat := by
  dsimp only [mixByte]; split <;> split
  · exact ⟨by decide, by decide⟩
  all_goals exact u8_xor_bv _ _

private theorem int_toBytes_u8 : ∀ b : UInt8,
    Int.toBytes 1 (BitVec.setWidth (8 * 1) b.toBitVec).toInt = [b] := by decide
private theorem cell_i8_eq (a : BitVec 64) (b : UInt8) :
    cell (t := i8) a b.toBitVec = Eq ([b].At a) := by
  funext m; dsimp only [cell, toBits]; rw [show (i8 : Ty).bytes = 1 from rfl, int_toBytes_u8]
private theorem array_i8_eq (a : BitVec 64) (bs : List UInt8) (hbs : bs.length ≤ 2 ^ 64) :
    array (t := i8) a (bs.map UInt8.toBitVec) = Eq (bs.At a) := by
  induction bs generalizing a with
  | nil => funext m; simp [array, list_At_nil_eq_empty, emp_iff, eq_comm]
  | cons b rest ih =>
    rw [List.map_cons, array_cons, show (i8 : Ty).bytes = 1 from rfl]
    change (cell (t := i8) a b.toBitVec ⋆ array (t := i8) (a + 1#64) (rest.map UInt8.toBitVec)) = _
    rw [cell_i8_eq, ih (a + 1#64) (Nat.le_trans (Nat.le_succ _) hbs)]
    have hsep := Mem.At_append_sep [b] rest a (by simpa [Nat.add_comm] using hbs)
    simpa [bytes, show BitVec.ofNat 64 [b].length = 1#64 from rfl] using hsep.symm

private theorem next_cyclic_bv {len j : BitVec 64} {n i : Nat}
    (hpos : 0 < n) (hn : n < 2 ^ 64) (hlen : len.toNat = n) (hj : j.toNat = i % n) :
    (if j + 1#64 = len then 0#64 else j + 1#64) = BitVec.ofNat 64 ((i + 1) % n) := by
  have hmodlt := Nat.mod_lt i hpos
  have hjp : (j + 1#64).toNat = i % n + 1 := by
    rw [BitVec.toNat_add, hj, show (1#64 : BitVec 64).toNat = 1 from rfl,
      Nat.mod_eq_of_lt (by omega)]
  by_cases hwrap : i % n + 1 = n
  · have hbv : j + 1#64 = len := BitVec.eq_of_toNat_eq (by rw [hjp, hlen, hwrap])
    have hmod0 : (i + 1) % n = 0 := if h1 : n = 1 then by subst h1; exact Nat.mod_one _
      else by rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < n), hwrap, Nat.mod_self]
    apply BitVec.eq_of_toNat_eq; simp [hbv, hmod0]
  · have hbv : j + 1#64 ≠ len := fun e => hwrap (by
      have := congrArg BitVec.toNat e; rwa [hjp, hlen] at this)
    have hm1 : (i + 1) % n = i % n + 1 := by
      rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < n), Nat.mod_eq_of_lt (by omega)]
    simp only [hbv, ↓reduceIte]; apply BitVec.eq_of_toNat_eq
    rw [hjp, ← hm1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (lt_trans (Nat.mod_lt _ hpos) hn)]

/-! ## 2. Cyclic 3-Array QBE Function (`mix3Fn`), Spec & Determinism -/

private def mix3Fn : Fn :=
  tqbe $mix3_xor(%p1:l, %len1:l, %p2:l, %len2:l, %po:l, %outLen:l) -> l {
    loop @lp(%i:l = 0, %j1:l = 0, %j2:l = 0, %acc:l = 0) {
      %cont =b cultl %i, %outLen
      jnz %cont, {
        @got1(%x1:l, %nj1:l) {
          @got2(%x2:l, %nj2:l) {
            %v =l xor %x1, %x2
            %vb =i8 trunc %v
            %dst =l add %po, %i
            store i8 %vb, %dst
            %ni =l add %i, 1
            %nacc =l add %acc, %v
            continue @lp(%ni, %nj1, %nj2, %nacc)
          }
          %has2 =b cnel %len2, 0
          jnz %has2, {
            %src2 =l add %p2, %j2
            %xb2 =i8 load %src2
            %xx2 =l extub %xb2
            %j2p =l add %j2, 1
            %w2 =b ceql %j2p, %len2
            %nj2 =l select %w2, 0, %j2p
            jmp @got2(%xx2, %nj2)
          }, { jmp @got2(0xAA, 0) }
        }
        %has1 =b cnel %len1, 0
        jnz %has1, {
          %src1 =l add %p1, %j1
          %xb1 =i8 load %src1
          %xx1 =l extub %xb1
          %j1p =l add %j1, 1
          %w1 =b ceql %j1p, %len1
          %nj1 =l select %w1, 0, %j1p
          jmp @got1(%xx1, %nj1)
        }, { jmp @got1(0x55, 0) }
      }, { ret %acc }
    }
  }

private def mix3Mod : Module := ⟨[mix3Fn], [], []⟩
private theorem mix3Fn_wf : Fn.Wf mix3Fn := by t_wf_reify
private theorem mix3Mod_acyclic : mix3Mod.checkAcyclic = true := by t_kernel_rfl
private def mix3Prog : Prog :=
  match FastInterp.compile mix3Mod with | .ok p => p | .error _ => default
private theorem mix3Mod_compile_ok : FastInterp.compile mix3Mod = .ok mix3Prog := by t_kernel_rfl

private theorem wp_load_cyclic_byte {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {p len j : BitVec 64} {bs : ByteArray} {R : Mem 64 → Prop} {dflt : UInt8}
    {i : Nat} {J : Cont [i64, i64]} (hb : bs.size < 2 ^ 64) (hlen : len.toNat = bs.size)
    (hj : 0 < bs.size → j.toNat = i % bs.size)
    (hm : (array (t := i8) p (bs.data.toList.map UInt8.toBitVec) ⋆ R) m)
    (hk : J ((if h : bs.size = 0 then dflt.toBitVec.setWidth 64
      else (bs[i % bs.size]'(Nat.mod_lt _ (Nat.pos_of_ne_zero h))).toBitVec.setWidth 64),
      (if bs.size = 0 then 0#64 else BitVec.ofNat 64 ((i + 1) % bs.size)), ()) m) :
    wp Γ Q X (.let_ ⟨.cmp .ne i64, (.var len, .imm 0#64, ())⟩ fun (has, ()) => .jnz (.var has)
      (.let_ ⟨.add i64, (.var p, .var j, ())⟩ fun (src, ()) => .load i8 (.var src) fun xb =>
       .let_ ⟨.zext 8 64, (.var xb, ())⟩ fun (xx, ()) =>
       .let_ ⟨.add i64, (.var j, .imm 1#64, ())⟩ fun (jp, ()) =>
       .let_ ⟨.cmp .eq i64, (.var jp, .var len, ())⟩ fun (w, ()) =>
       .let_ ⟨.select i64, (.var w, .imm 0#64, .var jp, ())⟩ fun (nj, ()) =>
       .jump J (.var xx, .var nj, ()))
      (.jump J (.imm (dflt.toBitVec.setWidth 64), .imm 0#64, ()))) m := by
  t_wp_unfold; refine ⟨fun hhas => ?_, fun hhas => ?_⟩
  · have hnz : bs.size ≠ 0 := fun hz => by
      have h0 : len = 0#64 := BitVec.eq_of_toNat_eq (by simp [hlen, hz]); simp [h0] at hhas
    have hpos := Nat.pos_of_ne_zero hnz; have hjeq := hj hpos
    have hlt : j.toNat < (bs.data.toList.map UInt8.toBitVec).length := by
      rw [List.length_map, ba_len, hjeq]; exact Nat.mod_lt _ hpos
    have hload := loadVal_array (t := i8) (R := R) (m := m) (by decide) hlt hm
    have haddr : p + BitVec.ofNat 64 ((i8 : Ty).bytes * j.toNat) = p + j := by
      simp [show (i8 : Ty).bytes = 1 from rfl, BitVec.ofNat_toNat]
    refine ⟨(bs.data.toList.map UInt8.toBitVec)[j.toNat], by rwa [haddr] at hload, ?_⟩
    have hxeq : (bs.data.toList.map UInt8.toBitVec)[j.toNat] =
        (bs[i % bs.size]'(Nat.mod_lt _ hpos)).toBitVec := by
      rw [List.getElem_map]; simp only [hjeq]; rfl
    rw [hxeq, next_cyclic_bv hpos hb hlen hjeq]
    simp only [hnz, ↓reduceDIte, ↓reduceIte] at hk; exact hk
  · have hz : bs.size = 0 := by rw [← hlen, hhas]; rfl
    simp only [hz, ↓reduceDIte, ↓reduceIte] at hk; exact hk

private theorem mix3Fn_wp (Γ : Env) (b1 b2 : ByteArray) (outLen : Nat)
    (p1 p2 po : BitVec 64) (m : Mem 64) (hOk : Byte3PlacementOk p1 p2 po b1 b2 outLen)
    (hm : byte3Heap p1 b1.data.toList p2 b2.data.toList po (List.replicate outLen 0) m) :
    Func.wp Γ mix3Fn.body
      (p1, BitVec.ofNat 64 b1.size, p2, BitVec.ofNat 64 b2.size,
        po, BitVec.ofNat 64 outLen, ()) m
      (fun (rc, ()) m' => ∃ out : ByteArray, out.size = outLen ∧
        byte3Heap p1 b1.data.toList p2 b2.data.toList po out.data.toList m' ∧
        (UInt64.ofBitVec rc, out) = (mixRc b1 b2 outLen, mixOut b1 b2 outLen))
      (fun _ _ _ _ => False) := by
  dsimp only [Func.wp, mix3Fn]; have ⟨hw1, hw2, hwo⟩ := hOk
  have hto (k : Nat) (hk : k < 2 ^ 64) : (BitVec.ofNat 64 k).toNat = k := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk]
  have hl1 := hto b1.size (by omega); have hl2 := hto b2.size (by omega)
  have hlo := hto outLen (by omega)
  refine wp_loop_group (fun rem (i, j1, j2, acc, ()) ml =>
    i.toNat ≤ outLen ∧ rem = outLen - i.toNat ∧ (0 < b1.size → j1.toNat = i.toNat % b1.size) ∧
    (0 < b2.size → j2.toNat = i.toNat % b2.size) ∧ acc = (mixRc b1 b2 i.toNat).toBitVec ∧
    ∃ out : List UInt8, out.length = outLen ∧
      (∀ k, k < i.toNat → out[k]? = some (mixByte b1 b2 k)) ∧
      byte3Heap p1 b1.data.toList p2 b2.data.toList po out ml) ?_ (fun J hJ => by
      t_wp_unfold
      refine hJ outLen (0#64, 0#64, 0#64, 0#64, ()) m ⟨Nat.zero_le _, rfl, fun _ => by simp,
        fun _ => by simp, rfl, List.replicate outLen 0, List.length_replicate,
        fun _ hk => absurd hk (Nat.not_lt_zero _), hm⟩)
  intro J rem ⟨i, j1, j2, acc, ⟨⟩⟩ ml hJ ⟨hile, hrem, hj1, hj2, hacc, out, hol, hout, hml⟩
  dsimp only [Blocks.get_here] at *; t_wp_unfold
  refine ⟨fun hcont => ?_, fun hcont => ?_⟩
  · have hio : i.toNat < outLen := by
      have := hcont; simp only [BitVec.ult, hlo, decide_eq_true_eq] at this; exact this
    let x1v : BitVec 64 := if h1 : b1.size = 0 then (0x55 : UInt8).toBitVec.setWidth 64
      else (b1[i.toNat % b1.size]'(Nat.mod_lt _ (Nat.pos_of_ne_zero h1))).toBitVec.setWidth 64
    let nj1v : BitVec 64 := if b1.size = 0 then 0#64 else BitVec.ofNat 64 ((i.toNat + 1) % b1.size)
    refine wp_join_group (fun (x1, nj1, ()) ml1 => ml1 = ml ∧ x1 = x1v ∧ nj1 = nj1v)
      (fun J1 (x1, nj1, ()) ml1 ⟨hm1, hx1, hnj1⟩ => ?_)
      (fun J1 hJ1 => by
        have hm1Arr : (array (t := i8) p1 (b1.data.toList.map UInt8.toBitVec) ⋆
            (bytes p2 b2.data.toList ⋆ bytes po out)) ml := by
          rw [array_i8_eq _ _ (by rw [ba_len]; omega)]
          dsimp only [byte3Heap] at hml ⊢; rw [sep_assoc] at hml; exact hml
        exact wp_load_cyclic_byte (by omega) hl1 hj1 hm1Arr
          (hJ1 (x1v, nj1v, ()) ml ⟨rfl, rfl, rfl⟩))
    · subst ml1; subst hx1; subst hnj1
      let x2v : BitVec 64 := if h2 : b2.size = 0 then (0xAA : UInt8).toBitVec.setWidth 64
        else (b2[i.toNat % b2.size]'(Nat.mod_lt _ (Nat.pos_of_ne_zero h2))).toBitVec.setWidth 64
      let nj2v : BitVec 64 :=
        if b2.size = 0 then 0#64 else BitVec.ofNat 64 ((i.toNat + 1) % b2.size)
      refine wp_join_group (fun (x2, nj2, ()) ml2 => ml2 = ml ∧ x2 = x2v ∧ nj2 = nj2v)
        (fun J2 (x2, nj2, ()) ml2 ⟨hm2, hx2, hnj2⟩ => ?_)
        (fun J2 hJ2 => by
          have hm2Arr : (array (t := i8) p2 (b2.data.toList.map UInt8.toBitVec) ⋆
              (bytes p1 b1.data.toList ⋆ bytes po out)) ml := by
            rw [array_i8_eq _ _ (by rw [ba_len]; omega)]
            dsimp only [byte3Heap] at hml ⊢
            rw [sep_comm (bytes p1 _), sep_assoc] at hml; exact hml
          exact wp_load_cyclic_byte (by omega) hl2 hj2 hm2Arr
            (hJ2 (x2v, nj2v, ()) ml ⟨rfl, rfl, rfl⟩))
      subst ml2; subst hx2; subst hnj2; t_wp_unfold
      have hmArr : (array (t := i8) po (out.map UInt8.toBitVec) ⋆
          (bytes p1 b1.data.toList ⋆ bytes p2 b2.data.toList)) ml := by
        rw [array_i8_eq _ _ (by omega)]; dsimp only [byte3Heap] at hml ⊢; rwa [sep_comm] at hml
      have hlt_o : i.toNat < (out.map UInt8.toBitVec).length := by simp [hol, hio]
      obtain ⟨hok, hm'⟩ := store_array (t := i8)
        (R := bytes p1 b1.data.toList ⋆ bytes p2 b2.data.toList)
        (BitVec.setWidth 8 (x1v ^^^ x2v)) (by decide) hlt_o hmArr
      have hdst : po + BitVec.ofNat 64 ((i8 : Ty).bytes * i.toNat) = po + i := by
        simp [show (i8 : Ty).bytes = 1 from rfl, BitVec.ofNat_toNat]
      refine ⟨by rwa [hdst] at hok, ?_⟩; rw [hdst] at hm'
      have heqMap : (out.map UInt8.toBitVec).set i.toNat (BitVec.setWidth 8 (x1v ^^^ x2v)) =
          (out.set i.toNat (UInt8.ofBitVec (BitVec.setWidth 8 (x1v ^^^ x2v)))).map
            UInt8.toBitVec := by rw [List.map_set]
      rw [heqMap, array_i8_eq _ _ (by simp only [List.length_set]; omega)] at hm'
      rw [sep_comm] at hm'
      obtain ⟨hmb1, hmb2⟩ := mixByte_mod_toBitVec b1 b2 i.toNat
      have hi1 : (i + 1#64).toNat = i.toNat + 1 := by
        rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
          Nat.mod_eq_of_lt (by omega)]
      have hacc' : acc + (x1v ^^^ x2v) = (mixRc b1 b2 (i + 1#64).toNat).toBitVec := by
        have hxv : x1v ^^^ x2v = (mixByte b1 b2 i.toNat).toUInt64.toBitVec :=
          BitVec.eq_of_toNat_eq hmb2
        rw [hi1, mixRc_succ, hacc, hxv, UInt64.toBitVec_add]
      refine hJ (outLen - (i + 1#64).toNat) (i + 1#64, nj1v, nj2v, acc + (x1v ^^^ x2v), ()) _
        (by rw [hi1]; omega) ⟨by rw [hi1]; omega, rfl,
          fun hb1 => by
            simp only [nj1v, Nat.ne_of_gt hb1, ↓reduceIte, hi1]; rw [BitVec.toNat_ofNat]
            exact Nat.mod_eq_of_lt (lt_trans (Nat.mod_lt _ hb1) (by omega)),
          fun hb2 => by
            simp only [nj2v, Nat.ne_of_gt hb2, ↓reduceIte, hi1]; rw [BitVec.toNat_ofNat]
            exact Nat.mod_eq_of_lt (lt_trans (Nat.mod_lt _ hb2) (by omega)),
          hacc', out.set i.toNat (UInt8.ofBitVec (BitVec.setWidth 8 (x1v ^^^ x2v))),
          by simp [hol], fun k hk => ?_, hm'⟩
      rw [hi1] at hk
      by_cases hki : k = i.toNat
      · subst hki; rw [List.getElem?_set_self (by omega), hmb1]
      · simp [List.getElem?_set_ne (Ne.symm hki), hout k (by omega)]
  · have hio : i.toNat = outLen := by
      have := hcont; simp only [BitVec.ult, hlo, decide_eq_false_iff_not] at this; omega
    subst hio
    have hOutEq : (⟨out.toArray⟩ : ByteArray) = mixOut b1 b2 i.toNat := by
      apply ByteArray.ext; apply Array.ext; · simp [hol, mixOut]
      · intro k hk1 _; rw [List.size_toArray] at hk1
        have hsome := hout k (by rw [← hol]; exact hk1)
        rw [List.getElem?_eq_getElem hk1, Option.some.injEq] at hsome
        simp only [List.getElem_toArray, mixOut, Array.getElem_ofFn, hsome]
    exact ⟨⟨out.toArray⟩, by dsimp only [ByteArray.size]; rw [List.size_toArray, hol],
      hml, Prod.ext (by rw [hacc]) hOutEq⟩

private theorem mix3_mem : mix3Fn ∈ mix3Mod.fns := by simp [mix3Mod]
private theorem mix3_moduleOk : ModuleOk emptyEnv mix3Mod :=
  Module.moduleOk_of_checkAcyclic mix3Mod_acyclic
    (fun _ h => by simp [mix3Mod] at h; subst h; exact mix3Fn_wf)
    (fun _ h => by simp [mix3Mod] at h; subst h; exact fun _ _ _ _ hr => nomatch hr)
theorem mix3_spec : Byte3Spec emptyEnv mix3Mod mix3Fn (fun _ _ _ => True)
    (fun b1 b2 outLen rc out => (rc, out) = (mixRc b1 b2 outLen, mixOut b1 b2 outLen)) :=
  Byte3Spec.ofWp rfl rfl fun b1 b2 outLen _ p1 p2 po m hOk hm =>
    mix3Fn_wp _ b1 b2 outLen p1 p2 po m hOk hm
theorem mix3_det : DetByte3 emptyEnv mix3Mod mix3Fn (fun _ _ _ => True) :=
  DetByte3.ofFn (fun b1 b2 outLen => (mixRc b1 b2 outLen, mixOut b1 b2 outLen)) mix3_spec
theorem mix3_det_out : DetByte3Out emptyEnv mix3Mod mix3Fn (fun _ _ => 7)
    (fun _ _ => True) := DetByte3.toDetByte3Out (fun _ _ => 7)
      (DetByte3.ofFn _ ⟨mix3_spec.sig, fun b1 b2 outLen _ => mix3_spec.wp b1 b2 outLen trivial⟩)

/-! ## 3. Compilation Variants, Heterogeneous `#guard` Runs & Agreements -/

private def mix3FastC : fastInterpByte3.Compiled mix3Mod := ⟨mix3Prog, mix3Mod_compile_ok⟩
private def mix3SafC : fastInterpSlotAllocFuseByte3.Compiled mix3Mod :=
  ⟨mix3Prog, mix3Mod_compile_ok⟩
private theorem fit_small (n : Nat) (h : n < 1024) : n < USize.size :=
  Nat.lt_of_lt_of_le (Nat.lt_trans h (by decide : 1024 < 2 ^ 32)) USize.le_size
private def tB1a : ByteArray := ⟨#[1, 2, 3]⟩
private def tB2a : ByteArray := ⟨#[10, 20, 30, 40, 50]⟩
private def tB1b : ByteArray := ⟨#[0x11, 0x22, 0x33, 0x44, 0x55, 0x66]⟩
private def tB2b : ByteArray := ⟨#[0xA0, 0xB0]⟩
#guard fastInterpByte3.run mix3_moduleOk rfl mix3_mem mix3_spec.toSafe mix3FastC tB1a tB2a 7
  trivial (fit_small _ (by decide)) == (mixRc tB1a tB2a 7, mixOut tB1a tB2a 7)
#guard fastInterpSlotAllocFuseByte3.run mix3_moduleOk rfl mix3_mem mix3_spec.toSafe mix3SafC
  tB1a tB2a 7 trivial (fit_small _ (by decide)) == (mixRc tB1a tB2a 7, mixOut tB1a tB2a 7)
#guard fastInterpByte3.run mix3_moduleOk rfl mix3_mem mix3_spec.toSafe mix3FastC tB1b tB2b 4
  trivial (fit_small _ (by decide)) == (mixRc tB1b tB2b 4, mixOut tB1b tB2b 4)
#guard fastInterpSlotAllocFuseByte3.run mix3_moduleOk rfl mix3_mem mix3_spec.toSafe mix3SafC
  ByteArray.empty tB2a 3 trivial (fit_small _ (by decide)) ==
  (mixRc ByteArray.empty tB2a 3, mixOut ByteArray.empty tB2a 3)

theorem mix3_fast_eq_flat (b1 b2 : ByteArray) (outLen : Nat)
    (hFit : b1.size + b2.size + outLen < USize.size) :
    fastInterpByte3.run mix3_moduleOk rfl mix3_mem mix3_spec.toSafe mix3FastC
      b1 b2 outLen trivial hFit =
    flatInterpByte3.run mix3_moduleOk rfl mix3_mem mix3_spec.toSafe ()
      b1 b2 outLen trivial hFit :=
  byte3Interp_agree fastInterpByte3 flatInterpByte3 mix3_moduleOk rfl mix3_mem
    mix3_det mix3FastC () b1 b2 outLen trivial hFit
theorem mix3_fast_fuse_eq_flatAt (placer : ValidByte3Placer)
    (b1 b2 : ByteArray) (outLen : Nat) (hFit : b1.size + b2.size + outLen < USize.size) :
    fastInterpSlotAllocFuseByte3.run mix3_moduleOk rfl mix3_mem mix3_spec.toSafe mix3SafC
      b1 b2 outLen trivial hFit =
    flatInterpAtByte3.run mix3_moduleOk rfl mix3_mem mix3_spec.toSafe placer
      b1 b2 outLen trivial hFit :=
  byte3Interp_agree fastInterpSlotAllocFuseByte3 flatInterpAtByte3 mix3_moduleOk rfl
    mix3_mem mix3_det mix3SafC placer b1 b2 outLen trivial hFit
theorem mix3_fast_eq_native {T : Target} [PostPairOk T] {L : TargetLayout T}
    {lt : LegalTarget} {hcl : Rega.LabelClean T.toIsa} {nX maxBound : Nat}
    (cert : LinkedCert T L lt hcl mix3Mod [] [] nX maxBound) (h : T.mach.Host) (k₀ : Nat)
    (hc : cert.code.IsInfixAt (T.mach.prog h) k₀) (hu : T.LabelsUnique h)
    (hdet : mix3Mod.opsDet = true) (hleg : LegalSigAll lt mix3Mod.fns)
    {b1 b2 : ByteArray} {outLen : Nat} (hFit : b1.size + b2.size + outLen < USize.size)
    {p1 p2 po : BitVec 64} {m₀ : Mem 64} (hOk : Byte3PlacementOk p1 p2 po b1 b2 outLen)
    (hm₀ : byte3Heap p1 b1.data.toList p2 b2.data.toList po (List.replicate outLen 0) m₀)
    (s : T.mach.MData) (ra : T.mach.Addr) (R : Mem 64 → Prop)
    (hargs : T.ArgsIn (mix3_det.sig.1 ▸ byte3ArgsTuple p1 b1.size p2 b2.size po outLen) s)
    (hra : T.frameSpec.raReg s ra) (hsp : T.frameSpec.spEntry (T.mach.getGpr s T.frame.sp))
    (hmem : (Eq m₀ ⋆ T.Entry (T.mach.getGpr s T.frame.sp) ra (cert.bound mix3Fn.name) ⋆ R)
      (T.mach.mem s)) :
    let res := fastInterpByte3.run mix3_moduleOk rfl mix3_mem mix3_spec.toSafe mix3FastC
      b1 b2 outLen trivial hFit
    res.2.size = outLen ∧ Eventually (T.mach.step h) (fun st => T.mach.pc st = ra ∧ ∃ m',
      byte3Heap p1 b1.data.toList p2 b2.data.toList po res.2.data.toList m' ∧
      T.RetsIn (mix3_det.sig.2 ▸ byte3RetTuple res.1) (T.mach.data st) ∧
      T.Restored s (T.mach.data st) ∧
      (Eq m' ⋆ T.Exit (T.mach.getGpr s T.frame.sp) (cert.bound mix3Fn.name) ⋆ R)
        (T.mach.mem (T.mach.data st)))
      (T.mach.mkState s (T.mach.labelAddr h mix3Fn.name)) :=
  byte3_fastInterp_eq_native cert h k₀ hc hu mix3_moduleOk rfl rfl hdet hleg mix3_mem
    mix3_det mix3FastC b1 b2 outLen trivial hFit p1 p2 po m₀ hOk hm₀ s ra R hargs hra hsp hmem

/-! ## 4. Relocation Check (`byte3_reloc_valid_det`) on `relocXorFn` -/

private def relocXorFn : Fn :=
  tqbe $reloc_xor3(%p1:l, %len1:l, %p2:l, %len2:l, %po:l, %outLen:l) -> l {
    %x1 =i8 load %p1
    %x2 =i8 load %p2
    %u1 =l extub %x1
    %u2 =l extub %x2
    %v =l xor %u1, %u2
    %vb =i8 trunc %v
    store i8 %vb, %po
    ret %v
  }
private def relocXorMod : Module := ⟨[relocXorFn], [], []⟩
private theorem relocXor_wf : Fn.Wf relocXorFn := by t_wf_reify
private theorem relocXorMod_acyclic : relocXorMod.checkAcyclic = true := by t_kernel_rfl
private theorem relocXorMod_opsDet : relocXorMod.opsDet = true := by t_kernel_rfl
private def relocXorTbl : SigTable := [("reloc_xor3", byte3RelocSig)]
private theorem relocXorMod_relocCheck : Module.relocCheck byte3RelocCfg relocXorTbl
    (fun _ => default) relocXorMod = true := by t_kernel_rfl
private theorem relocXor_moduleOk : ModuleOk emptyEnv relocXorMod :=
  Module.moduleOk_of_checkAcyclic relocXorMod_acyclic
    (fun _ h => by simp [relocXorMod] at h; subst h; exact relocXor_wf)
    (fun _ h => by simp [relocXorMod] at h; subst h; exact fun _ _ _ _ hr => nomatch hr)
private theorem relocXor_safe : Byte3Safe emptyEnv relocXorMod relocXorFn
    (fun b1 b2 outLen => 1 ≤ b1.size ∧ 1 ≤ b2.size ∧ 1 ≤ outLen) := by
  refine Byte3Spec.ofWp rfl rfl fun b1 b2 outLen ⟨hb1, hb2, hbo⟩ p1 p2 po m
      ⟨hw1, hw2, hwo⟩ hm => ?_
  dsimp only [Func.wp, relocXorFn]
  have hz (a : BitVec 64) : a + BitVec.ofNat 64 ((i8 : Ty).bytes * 0) = a := by simp
  have hlen (b : ByteArray) (hb : 1 ≤ b.size) :
      0 < (b.data.toList.map UInt8.toBitVec).length := by rw [List.length_map, ba_len]; omega
  have hm1 : (array (t := i8) p1 (b1.data.toList.map UInt8.toBitVec) ⋆
      (bytes p2 b2.data.toList ⋆ bytes po (List.replicate outLen 0))) m := by
    rw [array_i8_eq _ _ (by rw [ba_len]; omega)]
    dsimp only [byte3Heap] at hm ⊢; rwa [sep_assoc] at hm
  have hl1 := loadVal_array (i := 0) (t := i8) (by decide) (hlen b1 hb1) hm1
  refine ⟨_, by rwa [hz] at hl1, ?_⟩
  have hm2 : (array (t := i8) p2 (b2.data.toList.map UInt8.toBitVec) ⋆
      (bytes p1 b1.data.toList ⋆ bytes po (List.replicate outLen 0))) m := by
    rw [array_i8_eq _ _ (by rw [ba_len]; omega)]
    dsimp only [byte3Heap] at hm ⊢; rw [sep_comm (bytes p1 _), sep_assoc] at hm; exact hm
  have hl2 := loadVal_array (i := 0) (t := i8) (by decide) (hlen b2 hb2) hm2
  refine ⟨_, by rwa [hz] at hl2, ?_⟩; t_wp_unfold
  have hmo : (array (t := i8) po ((List.replicate outLen 0).map UInt8.toBitVec) ⋆
      (bytes p1 b1.data.toList ⋆ bytes p2 b2.data.toList)) m := by
    rw [array_i8_eq _ _ (by simp only [List.length_replicate]; omega)]
    dsimp only [byte3Heap] at hm ⊢; rwa [sep_comm] at hm
  let v1 := (b1.data.toList.map UInt8.toBitVec)[0]'(hlen b1 hb1)
  let v2 := (b2.data.toList.map UInt8.toBitVec)[0]'(hlen b2 hb2)
  let vbBV : BitVec 8 := BitVec.setWidth 8 (v1.setWidth 64 ^^^ v2.setWidth 64)
  obtain ⟨hok, hm'⟩ := store_array (i := 0) (t := i8)
    (R := bytes p1 b1.data.toList ⋆ bytes p2 b2.data.toList) vbBV (by decide)
    (by rw [List.length_map, List.length_replicate]; omega) hmo
  refine ⟨by rwa [hz] at hok, ?_⟩; rw [hz] at hm'
  let outL := (List.replicate outLen (0 : UInt8)).set 0 (UInt8.ofBitVec vbBV)
  exact ⟨⟨outL.toArray⟩,
    by dsimp only [ByteArray.size]; rw [List.size_toArray]; simp [outL, List.length_set],
    by rw [show (((List.replicate outLen (0 : UInt8)).map UInt8.toBitVec).set 0 vbBV) =
          outL.map UInt8.toBitVec from by rw [List.map_set],
          array_i8_eq _ _ (by simp [outL, List.length_set]; omega)] at hm'
       rwa [sep_comm] at hm'⟩
theorem relocXor_valid_det {b1 b2 : ByteArray} {outLen : Nat}
    (hPre : 1 ≤ b1.size ∧ 1 ≤ b2.size ∧ 1 ≤ outLen)
    {p1₁ p2₁ po₁ p1₂ p2₂ po₂ : BitVec 64} {m₁ m₂ : Mem 64}
    (hOk1 : Byte3PlacementOk p1₁ p2₁ po₁ b1 b2 outLen)
    (hOk2 : Byte3PlacementOk p1₂ p2₂ po₂ b1 b2 outLen)
    (hm1 : byte3Heap p1₁ b1.data.toList p2₁ b2.data.toList po₁ (List.replicate outLen 0) m₁)
    (hm2 : byte3Heap p1₂ b1.data.toList p2₂ b2.data.toList po₂ (List.replicate outLen 0) m₂)
    (hvp1 : ValidPlacement byte3RelocCfg (byte3Placement p1₁ p2₁ po₁ b1 b2 outLen))
    (hvp2 : ValidPlacement byte3RelocCfg (byte3Placement p1₂ p2₂ po₂ b1 b2 outLen))
    (hmid : RelocMidFit byte3RelocCfg (byte3Placement p1₁ p2₁ po₁ b1 b2 outLen)) :
    let args₁ := relocXor_safe.sig.1 ▸ byte3ArgsTuple p1₁ b1.size p2₁ b2.size po₁ outLen
    let args₂ := relocXor_safe.sig.1 ▸ byte3ArgsTuple p1₂ b1.size p2₂ b2.size po₂ outLen
    (detOutcome relocXorMod relocXorFn args₁ m₁).1 =
      (detOutcome relocXorMod relocXorFn args₂ m₂).1 ∧
    (∀ off, off < outLen → logicalByte (byte3Placement p1₁ p2₁ po₁ b1 b2 outLen)
        (detOutcome relocXorMod relocXorFn args₁ m₁).2 2 off =
      logicalByte (byte3Placement p1₂ p2₂ po₂ b1 b2 outLen)
        (detOutcome relocXorMod relocXorFn args₂ m₂).2 2 off) :=
  byte3_reloc_valid_det relocXorMod_relocCheck relocXor_moduleOk rfl
    relocXorMod_opsDet (by simp [relocXorMod]) (by rfl) relocXor_safe
    hPre hOk1 hOk2 hm1 hm2 hvp1 hvp2 hmid

/-! ## 5. Exhaustive `#print axioms` Audit (`<= std3`, `0` unsafe) -/

#print axioms Byte3Spec.toSafe
#print axioms Byte3Spec.weaken
#print axioms Byte3Spec.ofWp
#print axioms Byte3Spec.toSpec6At
#print axioms DetByte3.sig
#print axioms DetByte3.toSafe
#print axioms DetByte3.toDetByte3Out
#print axioms DetByte3.ofFn
#print axioms DetByte3.ofPureOut
#print axioms DetByte3.ofSubsingleton
#print axioms DetByte3.ofOpsDet_detOutcome
#print axioms byte3Interp_agree
#print axioms byte3Interp_agree_out
#print axioms byte3Interp_agree_detOut
#print axioms fastInterp_sound_of_verified6
#print axioms mkFastInterpByte3
#print axioms fastInterpByte3
#print axioms fastInterpSlotAllocByte3
#print axioms fastInterpFuseByte3
#print axioms fastInterpSlotAllocFuseByte3
#print axioms ValidByte3Placer.base0
#print axioms ValidByte3Placer.ofDisjoint
#print axioms flatInterpAtByte3
#print axioms flatInterpByte3
#print axioms byte3_interp_eq_native
#print axioms byte3_fastInterp_eq_native
#print axioms byte3_reloc_valid_det
#print axioms mix3_spec
#print axioms mix3_det
#print axioms mix3_det_out
#print axioms mix3_fast_eq_flat
#print axioms mix3_fast_fuse_eq_flatAt
#print axioms mix3_fast_eq_native
#print axioms relocXor_valid_det

end LeanQbeTest.T.FastInterpByte3DetTest
