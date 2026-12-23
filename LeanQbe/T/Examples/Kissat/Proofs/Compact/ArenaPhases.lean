/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Compact
public import LeanQbe.T.Examples.Kissat.Proofs.Compact.Callees
public import LeanQbe.T.Examples.Kissat.Proofs.Compact.ArenaInv
public import LeanQbe.T.Examples.Kissat.Src.Compact
public import LeanQbe.T.Logic.CanonicalEnv
public import LeanQbe.T.Logic.FrameCalc
public import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Examples.Kissat.Proofs.Compact.Basic
import LeanQbe.T.Examples.Kissat.Proofs.Compact.BinsInv
import LeanQbe.T.Examples.Kissat.Proofs.Lib.RefLemmas
import LeanQbe.T.Examples.Kissat.Proofs.Common.BitVec
import LeanQbe.T.Logic.FrameCalc.HeadRules
import LeanQbe.T.Logic.FrameCalc.Std.BytesLemmas
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Logic.MemLemmas
meta import LeanQbe.T.Logic.FrameCalcExt.SubExpr

/-!
# WP Phase Helpers for `kissat_compact_arena` (`Proofs.Compact.ArenaPhases`)

Exports `@[expose] public` AST sub-expressions (`arenaKeepExpr`, `arenaInnerExpr`), loop-header
helpers (`arenaLoopHdr`, `arenaArrVals`), and their framed `O(1)` `FC.Head` WP proofs
parameterized over `F : BitVec 64 → FullHdr → Mem 64 → Prop`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.Proofs.Compact

open Std Std.Internal.Sat Std.ExtHashMap LeanQbe.T FC.Head
open LeanQbe.T.FC hiding bv32_shr1_toNat
open LeanQbe.T.Examples.Kissat.Ref LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Arena LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Compact LeanQbe.T.Examples.Kissat.Src.Compact
open LeanQbe.T.Examples.Kissat.Proofs.Common

/-! ## 1. Pure `Nat`/`BitVec`, Separation, Header & `O(1)` Head-Step Micro-Kit -/

private theorem ap_s_cases {s : Nat} (hs : s < 2) : s = 0 ∨ s = 1 :=
  match s, hs with
  | 0, _ => Or.inl rfl
  | 1, _ => Or.inr rfl
  | k + 2, h => absurd h (Nat.not_lt.mpr (Nat.le_add_left 2 k))

private theorem div2_eq_of_eq {a v s : Nat} (hs : s < 2) (h : a = 2 * v + s) : a / 2 = v := by
  rw [h]; rcases ap_s_cases hs with rfl | rfl
  · exact Nat.mul_div_right v (by decide)
  · have h1 := Nat.add_mul_div_left 1 v (by decide : 0 < 2)
    rw [Nat.add_comm, show 1 / 2 = 0 from rfl, Nat.zero_add] at h1; exact h1

private theorem ap_div2_lt {l n : Nat} (h : l < 2 * n) : l / 2 < n :=
  Nat.div_lt_of_lt_mul (Nat.mul_comm 2 n ▸ h)

private theorem ap_sub_lt {a b c : Nat} (h1 : a < b) (h2 : b ≤ c) : c - b < c - a :=
  Nat.sub_lt_sub_left (Nat.lt_of_lt_of_le h1 h2) h1

private theorem bv64_add3_sw_toNat {a : BitVec 64} {b : BitVec 32}
    (h : a.toNat + 3 + b.toNat < 2 ^ 64) :
    (a + 3#64 + b.setWidth 64).toNat = a.toNat + 3 + b.toNat := by
  have ha3 : (a + 3#64).toNat = a.toNat + 3 :=
    Common.bv64_add_toNat (Nat.lt_of_le_of_lt (Nat.le_add_right _ _) h)
  rw [Common.bv64_add_toNat (by rw [ha3, Common.bv32_setWidth64_toNat]; exact h), ha3,
    Common.bv32_setWidth64_toNat]

private theorem bv64_sw32_eq_ofNat (a : BitVec 64) : a.setWidth 32 = BitVec.ofNat 32 a.toNat :=
  BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat])

private theorem bv32_ge3_of_ne {x : BitVec 32}
    (h0 : x ≠ 0#32) (h1 : x ≠ 1#32) (h2 : x ≠ 2#32) : 3 ≤ x.toNat :=
  match hx : x.toNat with
  | 0 => absurd (BitVec.eq_of_toNat_eq hx) h0
  | 1 => absurd (BitVec.eq_of_toNat_eq hx) h1
  | 2 => absurd (BitVec.eq_of_toNat_eq hx) h2
  | _ + 3 => Nat.le_add_left 3 _

private theorem bv32_ne_ff_of_lt {x : BitVec 32} {b : Nat} (h1 : x.toNat < b) (h2 : b ≤ 2 ^ 31) :
    x ≠ 0xFFFFFFFF#32 := fun h =>
  Nat.not_lt.mpr (Nat.le_trans h2 (by decide : 2 ^ 31 ≤ (0xFFFFFFFF#32 : BitVec 32).toNat))
    (h ▸ h1)

private theorem rsns_ne_ff_msb0 {r : BitVec 32} {src : Nat} (hrs : r.toNat = src)
    (hsrc31 : src < 2 ^ 31) : r ≠ 0xFFFFFFFF#32 ∧ (r &&& 0x80000000#32) = 0#32 := by
  refine ⟨bv32_ne_ff_of_lt (hrs ▸ hsrc31) (Nat.le_refl _), BitVec.eq_of_toNat_eq ?_⟩
  rw [BitVec.toNat_and, hrs, show (0x80000000#32 : BitVec 32).toNat = 2 ^ 31 from rfl,
    show (0#32 : BitVec 32).toNat = 0 from rfl]
  refine Nat.eq_of_testBit_eq fun i => ?_
  rw [Nat.testBit_and, Nat.testBit_two_pow, Nat.zero_testBit]
  by_cases hi : 31 = i
  · subst hi; rw [Nat.testBit_lt_two_pow hsrc31]; rfl
  · rw [decide_eq_false hi, Bool.and_false]

private theorem ap_addr4 {base idx : BitVec 64} {n : Nat} (hn : idx.toNat = n) :
    base + idx * 4#64 = base + BitVec.ofNat 64 (i32.bytes * n) :=
  congrArg (base + ·) <| BitVec.eq_of_toNat_eq <| by
    change (idx * 4#64).toNat = (BitVec.ofNat 64 (4 * n)).toNat
    rw [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by decide : 4 < 2 ^ 64), hn, Nat.mul_comm]

private theorem ap_addr1 {base idx : BitVec 64} {n : Nat} (hn : idx.toNat = n) :
    base + idx = base + BitVec.ofNat 64 (i8.bytes * n) :=
  congrArg (base + ·) <| BitVec.eq_of_toNat_eq <| by
    change idx.toNat = (BitVec.ofNat 64 (1 * n)).toNat
    rw [Nat.one_mul, BitVec.toNat_ofNat, ← hn, Nat.mod_eq_of_lt idx.isLt]

private theorem ap_add64 {a b : BitVec 64} (h : a.toNat + b.toNat < 2 ^ 64) :
    (a + b).toNat = a.toNat + b.toNat := by rw [BitVec.toNat_add, Nat.mod_eq_of_lt h]

private theorem ap_z64 (x : BitVec 32) : (x.setWidth 64).toNat = x.toNat :=
  Common.bv32_setWidth64_toNat x

private theorem ap_sep_r {A B C : Mem 64 → Prop} {m : Mem 64}
    (h : ∀ {x}, B x → C x) (hm : (A ⋆ B) m) : (A ⋆ C) m := sep_mono_r (fun _ hx => h hx) hm
private theorem ap_sep_l {A B C : Mem 64 → Prop} {m : Mem 64}
    (h : ∀ {x}, A x → C x) (hm : (A ⋆ B) m) : (C ⋆ B) m := sep_mono (fun _ hx => h hx) hm
private theorem ap_f1 {A B C : Mem 64 → Prop} {m : Mem 64} (h : (A ⋆ B ⋆ C) m) :
    (A ⋆ (B ⋆ C)) m := sep_assoc A B C ▸ h
private theorem ap_u1 {A B C : Mem 64 → Prop} {m : Mem 64} (h : (A ⋆ (B ⋆ C)) m) :
    (A ⋆ B ⋆ C) m := (sep_assoc A B C).symm ▸ h
private theorem ap_f2 {A B C : Mem 64 → Prop} {m : Mem 64} (h : (A ⋆ B ⋆ C) m) :
    (B ⋆ (A ⋆ C)) m := sep_assoc B A C ▸ sep_comm A B ▸ h
private theorem ap_u2 {A B C : Mem 64 → Prop} {m : Mem 64} (h : (B ⋆ (A ⋆ C)) m) :
    (A ⋆ B ⋆ C) m := sep_comm B A ▸ (sep_assoc B A C).symm ▸ h
private theorem ap_sw12 {A B C : Mem 64 → Prop} {m : Mem 64} (h : (A ⋆ (B ⋆ C)) m) :
    (B ⋆ (A ⋆ C)) m := ap_f2 (ap_u1 h)

private theorem ap_sep_focus_ar {H A V L Rsn W1 Wv Ws Ll Wso Fp R : Mem 64 → Prop} {m : Mem 64}
    (h : (H ⋆ (A ⋆ V ⋆ L ⋆ Rsn ⋆ W1 ⋆ Wv ⋆ Ws ⋆ Ll ⋆ Wso) ⋆ Fp ⋆ R) m) :
    (A ⋆ (H ⋆ V ⋆ L ⋆ Rsn ⋆ W1 ⋆ Wv ⋆ Ws ⋆ Ll ⋆ Wso ⋆ Fp ⋆ R)) m := by
  have heq : (H ⋆ (A ⋆ V ⋆ L ⋆ Rsn ⋆ W1 ⋆ Wv ⋆ Ws ⋆ Ll ⋆ Wso) ⋆ Fp ⋆ R) =
      (A ⋆ (H ⋆ V ⋆ L ⋆ Rsn ⋆ W1 ⋆ Wv ⋆ Ws ⋆ Ll ⋆ Wso ⋆ Fp ⋆ R)) := by
    funext x; simp only [sep_assoc]
    rw [← sep_assoc H A, sep_comm H A, sep_assoc]
  exact heq ▸ h

private theorem ap_sep_hdr_rsn_iff (H A V L Rsn W1 Wv Ws Ll Wso Fp R : Mem 64 → Prop) :
    (H ⋆ (A ⋆ V ⋆ L ⋆ Rsn ⋆ W1 ⋆ Wv ⋆ Ws ⋆ Ll ⋆ Wso) ⋆ Fp ⋆ R) =
    (H ⋆ Rsn ⋆ (A ⋆ V ⋆ L ⋆ W1 ⋆ Wv ⋆ Ws ⋆ Ll ⋆ Wso ⋆ Fp ⋆ R)) := by
  funext x; simp only [sep_assoc]
  rw [← sep_assoc L Rsn, sep_comm L Rsn, sep_assoc,
      ← sep_assoc V Rsn, sep_comm V Rsn, sep_assoc,
      ← sep_assoc A Rsn, sep_comm A Rsn, sep_assoc]

private theorem ap_sep_ar_rsn_iff (H A V L Rsn W1 Wv Ws Ll Wso Fp R : Mem 64 → Prop) :
    (H ⋆ (A ⋆ V ⋆ L ⋆ Rsn ⋆ W1 ⋆ Wv ⋆ Ws ⋆ Ll ⋆ Wso) ⋆ Fp ⋆ R) =
    (A ⋆ Rsn ⋆ (H ⋆ V ⋆ L ⋆ W1 ⋆ Wv ⋆ Ws ⋆ Ll ⋆ Wso ⋆ Fp ⋆ R)) := by
  rw [ap_sep_hdr_rsn_iff]
  funext x; simp only [sep_assoc]
  rw [← sep_assoc Rsn A, sep_comm Rsn A, sep_assoc,
      ← sep_assoc H A, sep_comm H A, sep_assoc,
      ← sep_assoc H Rsn, sep_comm H Rsn, sep_assoc]

private theorem ap_sep_inner5_iff (H A V L Rsn W1 Wv Ws Ll Wso Fp R : Mem 64 → Prop) :
    (H ⋆ A ⋆ V ⋆ L ⋆ Rsn ⋆ W1 ⋆ Wv ⋆ Ws ⋆ Ll ⋆ Wso ⋆ Fp ⋆ R) =
    (A ⋆ (V ⋆ (L ⋆ (Rsn ⋆ (W1 ⋆ (H ⋆ Wv ⋆ Ws ⋆ Ll ⋆ Wso ⋆ Fp ⋆ R)))))) := by
  funext x; simp only [sep_assoc]
  rw [← sep_assoc H A, sep_comm H A, sep_assoc,
      ← sep_assoc H V, sep_comm H V, sep_assoc,
      ← sep_assoc H L, sep_comm H L, sep_assoc,
      ← sep_assoc H Rsn, sep_comm H Rsn, sep_assoc,
      ← sep_assoc H W1, sep_comm H W1, sep_assoc]

/-- Header state tracked inside the outer compaction loop (`wlen`, `wusable`, `num_binary`,
`oom`). -/
@[expose] public def arenaLoopHdr (h : FullHdr) (wl wu nb oom : BitVec 64) : FullHdr :=
  { h with wlen := wl, wusable := wu, num_binary := nb, oom := oom }

public theorem arenaLoopHdr_eq_init (h : FullHdr) :
    arenaLoopHdr h h.wlen h.wusable h.num_binary h.oom = h := rfl
private theorem arenaLoopHdr_set_oom (h : FullHdr) (wl wu nb oom oom' : BitVec 64) :
    (arenaLoopHdr h wl wu nb oom).set_oom oom' = arenaLoopHdr h wl wu nb oom' := rfl
private theorem arenaLoopHdr_set_nb (h : FullHdr) (wl wu nb oom nb' : BitVec 64) :
    (arenaLoopHdr h wl wu nb oom).set_num_binary nb' = arenaLoopHdr h wl wu nb' oom := rfl

/-- `ArrVals` bundle populated on the `9` fields in `compactArenaArrs`. -/
@[expose] public def arenaArrVals (ar : List (BitVec 32)) (vals : List (BitVec 8))
    (lvl rsns ws1 wvec wstk ll ws : List (BitVec 32)) : ArrVals :=
  { ArrVals.empty with
    arena := ar, values := vals, level := lvl, reason := rsns,
    work_stk1 := ws1, watch_vec := wvec, watch_stk := wstk, last_learned := ll, wsort := ws }

public theorem arenaArrSet_loopHdr {h : FullHdr} {wl wu nb oom : BitVec 64}
    {ar : List (BitVec 32)} {vals : List (BitVec 8)}
    {lvl rsns ws1 wvec wstk ll ws : List (BitVec 32)} :
    ArrSet (arenaLoopHdr h wl wu nb oom) compactArenaArrs
      (arenaArrVals ar vals lvl rsns ws1 wvec wstk ll ws) =
    (array (t := i32) h.arena ar ⋆ array (t := i8) h.values vals ⋆
      array (t := i32) h.level lvl ⋆ array (t := i32) h.reason rsns ⋆
      array (t := i32) h.work_stk1 ws1 ⋆ array (t := i32) h.watch_vec wvec ⋆
      array (t := i32) h.watch_stk wstk ⋆ array (t := i32) h.last_learned ll ⋆
      array (t := i32) h.wsort ws) := by
  dsimp only [compactArenaArrs, arenaArrVals, arenaLoopHdr, ArrSet.cons, ArrSet.nil,
    arrAtom, ArrVals.get, ArrayFieldTag.ptr, ArrayFieldTag.elemTy]
  rw [sep_emp, ← sep_assoc, ← sep_assoc, ← sep_assoc, ← sep_assoc, ← sep_assoc,
    ← sep_assoc, ← sep_assoc]

public theorem arena_frame_upd {F : BitVec 64 → FullHdr → Mem 64 → Prop}
    (hF : CompactFrameOk F) {hp : BitVec 64} {h h1 h2 : FullHdr} (hrel : CompactFrameRel h1 h2)
    {ar lvl rsns ws1 wvec wstk ll ws : List (BitVec 32)} {vals : List (BitVec 8)}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (Eq (h2.toBytes.At hp) ⋆ (array (t := i32) h.arena ar ⋆ (array (t := i8) h.values vals ⋆
      (array (t := i32) h.level lvl ⋆ (array (t := i32) h.reason rsns ⋆
      (array (t := i32) h.work_stk1 ws1 ⋆ (array (t := i32) h.watch_vec wvec ⋆
      (array (t := i32) h.watch_stk wstk ⋆ (array (t := i32) h.last_learned ll ⋆
      (array (t := i32) h.wsort ws ⋆ (F hp h1 ⋆ R))))))))))) m) :
    (Eq (h2.At hp) ⋆ (array (t := i32) h.arena ar ⋆ (array (t := i8) h.values vals ⋆
      (array (t := i32) h.level lvl ⋆ (array (t := i32) h.reason rsns ⋆
      (array (t := i32) h.work_stk1 ws1 ⋆ (array (t := i32) h.watch_vec wvec ⋆
      (array (t := i32) h.watch_stk wstk ⋆ (array (t := i32) h.last_learned ll ⋆
      (array (t := i32) h.wsort ws ⋆ (F hp h2 ⋆ R))))))))))) m :=
  ap_sep_r (ap_sep_r (ap_sep_r (ap_sep_r (ap_sep_r (ap_sep_r (ap_sep_r (ap_sep_r
    (ap_sep_r (ap_sep_r (ap_sep_l fun hy => hF hp h1 h2 _ hrel hy)))))))))) hm

private theorem arena_frame_upd_loop {F : BitVec 64 → FullHdr → Mem 64 → Prop}
    (hF : CompactFrameOk F) {hp : BitVec 64} {h : FullHdr}
    {wl wu nb1 nb2 oom1 oom2 : BitVec 64}
    {ar lvl rsns ws1 wvec wstk ll ws : List (BitVec 32)} {vals : List (BitVec 8)}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (Eq ((arenaLoopHdr h wl wu nb2 oom2).At hp) ⋆
      (ArrSet (arenaLoopHdr h wl wu nb1 oom1) compactArenaArrs
        (arenaArrVals ar vals lvl rsns ws1 wvec wstk ll ws) ⋆
        (F hp (arenaLoopHdr h wl wu nb1 oom1) ⋆ R))) m) :
    (Eq ((arenaLoopHdr h wl wu nb2 oom2).At hp) ⋆
      ArrSet (arenaLoopHdr h wl wu nb2 oom2) compactArenaArrs
        (arenaArrVals ar vals lvl rsns ws1 wvec wstk ll ws) ⋆
      F hp (arenaLoopHdr h wl wu nb2 oom2) ⋆ R) m := by
  have harr : ArrSet (arenaLoopHdr h wl wu nb1 oom1) compactArenaArrs
      (arenaArrVals ar vals lvl rsns ws1 wvec wstk ll ws) =
      ArrSet (arenaLoopHdr h wl wu nb2 oom2) compactArenaArrs
        (arenaArrVals ar vals lvl rsns ws1 wvec wstk ll ws) := by
    rw [arenaArrSet_loopHdr, arenaArrSet_loopHdr]
  rw [harr] at hm
  exact ap_u1 (ap_u1 (ap_sep_r (ap_sep_r (ap_sep_l fun hy =>
    hF hp (arenaLoopHdr h wl wu nb1 oom1) (arenaLoopHdr h wl wu nb2 oom2) _
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, id⟩ hy)) hm))

private theorem ap_arr_lens_ok {h : FullHdr} {wl wu nb oom : BitVec 64}
    {ar lvl rsns ws1 wvec wstk ll ws : List (BitVec 32)} {vals : List (BitVec 8)}
    (h0 : ar.length = h.arena_cap.toNat) (h1 : vals.length = 2 * h.max_vars.toNat)
    (h2 : lvl.length = h.max_vars.toNat) (h3 : rsns.length = h.max_vars.toNat)
    (h4 : ws1.length = 2 * h.max_vars.toNat) (h5 : wvec.length = 4 * h.max_vars.toNat)
    (h6 : wstk.length = h.wcap.toNat) (h7 : ll.length = 16)
    (h8 : ws.length = 2 * h.max_vars.toNat) :
    ArrLensOk (arenaLoopHdr h wl wu nb oom) compactArenaArrs
      (arenaArrVals ar vals lvl rsns ws1 wvec wstk ll ws) := by
  intro a ha
  simp only [compactArenaArrs, List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption

section HeadKit
variable {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64} {R : Mem 64 → Prop}

private theorem ap_ld_hdr {h : FullHdr} {hp val : BitVec 64} {off : Nat}
    {k : Val i64 → Expr Val Cont rs} (hoff : off + 8 ≤ 1152)
    (hslice : (h.toBytes.drop off).take 8 = Int.toBytes 8 val.toInt)
    (hm : (Eq (h.At hp) ⋆ R) m) (hk : wp Γ Q X (k val) m) :
    wp Γ Q X (.let_ (Op.mk (.add i64) (.var hp, .imm (BitVec.ofNat 64 off), ())) fun p =>
      .load i64 (.var p.1) k) m := by
  refine head_wp_add rfl rfl ?_
  have hbl := FullHdr.toBytes_length h
  have hsp := bytes_slice hp h.toBytes off 8 (hbl.symm ▸ hoff) (hbl.symm ▸ (by decide))
  rw [hslice] at hsp; have hm1 : (bytes hp h.toBytes ⋆ R) m := hm
  rw [hsp, sep_assoc] at hm1; exact wp_load_cell64 hm1 hk

private theorem ap_st_hdr {h h' : FullHdr} {hp v0 : BitVec 64} {off : Nat} {v : Arg Val i64}
    {k : Expr Val Cont rs} (hoff : off + 8 ≤ 1152)
    (hslice : (h.toBytes.drop off).take 8 = Int.toBytes 8 v0.toInt)
    (hupd : h.toBytes.take off ++ Int.toBytes 8 v.val.toInt ++ h.toBytes.drop (off + 8) =
      h'.toBytes) (hm : (Eq (h.At hp) ⋆ R) m)
    (hk : ∀ m', (Eq (h'.At hp) ⋆ R) m' → wp Γ Q X k m') :
    wp Γ Q X (.let_ (Op.mk (.add i64) (.var hp, .imm (BitVec.ofNat 64 off), ())) fun p =>
      .store (t := i64) v (.var p.1) k) m := by
  refine head_wp_add rfl rfl ?_
  have hlen : off + 8 ≤ h.toBytes.length := (FullHdr.toBytes_length h).symm ▸ hoff
  have hfit : h.toBytes.length ≤ 2 ^ 64 := (FullHdr.toBytes_length h).symm ▸ (by decide)
  have hsp := bytes_slice hp h.toBytes off 8 hlen hfit; rw [hslice] at hsp
  have hm1 : (bytes hp h.toBytes ⋆ R) m := hm; rw [hsp, sep_assoc] at hm1
  refine wp_store_cell64 hm1 fun m' hm' => hk m' ?_
  show (bytes hp h'.toBytes ⋆ R) m'
  rw [← hupd, bytes_slice_replace hp h.toBytes (Int.toBytes 8 v.val.toInt) off 8 hlen
    (Int.toBytes_length _ _) hfit, sep_assoc]; exact hm'

private theorem ap_ld32 {base idx : BitVec 64} {xs : List (BitVec 32)} {n : Nat}
    {k : Val i32 → Expr Val Cont rs} (hn : idx.toNat = n) (hlt : n < xs.length)
    (hm : (array (t := i32) base xs ⋆ R) m) (hk : wp Γ Q X (k (xs[n]'hlt)) m) :
    wp Γ Q X (.let_ (Op.mk (.mul i64) (.var idx, .imm 4#64, ())) fun o =>
      .let_ (Op.mk (.add i64) (.var base, .var o.1, ())) fun p => .load i32 (.var p.1) k) m :=
  head_wp_mul rfl rfl <| head_wp_add rfl rfl <|
    wp_load_array (t := i32) (by decide) (ap_addr4 hn) hlt hm hk

private theorem ap_ld8 {base idx : BitVec 64} {xs : List (BitVec 8)} {n : Nat}
    {k : Val i8 → Expr Val Cont rs} (hn : idx.toNat = n) (hlt : n < xs.length)
    (hm : (array (t := i8) base xs ⋆ R) m) (hk : wp Γ Q X (k (xs[n]'hlt)) m) :
    wp Γ Q X (.let_ (Op.mk (.add i64) (.var base, .var idx, ())) fun p => .load i8 (.var p.1) k)
      m :=
  head_wp_add rfl rfl <| wp_load_array (t := i8) (by decide) (ap_addr1 hn) hlt hm hk

private theorem ap_st32_at {base idx : BitVec 64} {xs : List (BitVec 32)} {n : Nat}
    {v : Arg Val i32} {a : Arg Val i64} {k : Expr Val Cont rs}
    (ha : a.val = base + idx * 4#64) (hn : idx.toNat = n) (hlt : n < xs.length)
    (hm : (array (t := i32) base xs ⋆ R) m)
    (hk : ∀ m', (array (t := i32) base (xs.set n v.val) ⋆ R) m' → wp Γ Q X k m') :
    wp Γ Q X (.store (t := i32) v a k) m :=
  wp_store_array (t := i32) (by decide) (ha.trans (ap_addr4 hn)) hlt hm hk

private theorem ap_st32 {base idx : BitVec 64} {xs : List (BitVec 32)} {n : Nat}
    {v : Arg Val i32} {k : Expr Val Cont rs} (hn : idx.toNat = n) (hlt : n < xs.length)
    (hm : (array (t := i32) base xs ⋆ R) m)
    (hk : ∀ m', (array (t := i32) base (xs.set n v.val) ⋆ R) m' → wp Γ Q X k m') :
    wp Γ Q X (.let_ (Op.mk (.mul i64) (.var idx, .imm 4#64, ())) fun o =>
      .let_ (Op.mk (.add i64) (.var base, .var o.1, ())) fun p =>
      .store (t := i32) v (.var p.1) k) m :=
  head_wp_mul rfl rfl <| head_wp_add rfl rfl <| ap_st32_at rfl hn hlt hm hk

private theorem ap_mul4 {x : BitVec 64} {k : Tup Val [i64] → Expr Val Cont rs}
    (hk : wp Γ Q X (k (x * 4#64, ())) m) :
    wp Γ Q X (.let_ (Op.mk (.mul i64) (.var x, .imm 4#64, ())) k) m := head_wp_mul rfl rfl hk
private theorem ap_addI {n : Nat} {x c : BitVec n} {k : Tup Val [.bits n] → Expr Val Cont rs}
    (hk : wp Γ Q X (k (x + c, ())) m) :
    wp Γ Q X (.let_ (Op.mk (.add (.bits n)) (.var x, .imm c, ())) k) m := head_wp_add rfl rfl hk
private theorem ap_addV {n : Nat} {x y : BitVec n} {k : Tup Val [.bits n] → Expr Val Cont rs}
    (hk : wp Γ Q X (k (x + y, ())) m) :
    wp Γ Q X (.let_ (Op.mk (.add (.bits n)) (.var x, .var y, ())) k) m := head_wp_add rfl rfl hk
private theorem ap_andI {x c : BitVec 32} {k : Tup Val [i32] → Expr Val Cont rs}
    (hk : wp Γ Q X (k (x &&& c, ())) m) :
    wp Γ Q X (.let_ (Op.mk (.and i32) (.var x, .imm c, ())) k) m := head_wp_and rfl rfl hk
private theorem ap_orI {x c : BitVec 32} {k : Tup Val [i32] → Expr Val Cont rs}
    (hk : wp Γ Q X (k (x ||| c, ())) m) :
    wp Γ Q X (.let_ (Op.mk (.or i32) (.var x, .imm c, ())) k) m := head_wp_or rfl rfl hk
private theorem ap_orV {x y : BitVec 32} {k : Tup Val [i32] → Expr Val Cont rs}
    (hk : wp Γ Q X (k (x ||| y, ())) m) :
    wp Γ Q X (.let_ (Op.mk (.or i32) (.var x, .var y, ())) k) m := head_wp_or rfl rfl hk
private theorem ap_z32 {x : BitVec 32} {k : Tup Val [i64] → Expr Val Cont rs}
    (hk : wp Γ Q X (k (x.setWidth 64, ())) m) :
    wp Γ Q X (.let_ (Op.mk (.zext 32 64) (.var x, ())) k) m := head_wp_zext rfl (by decide) hk
private theorem ap_t32 {x : BitVec 64} {k : Tup Val [i32] → Expr Val Cont rs}
    (hk : wp Γ Q X (k (x.setWidth 32, ())) m) :
    wp Γ Q X (.let_ (Op.mk (.trunc 64 32) (.var x, ())) k) m := head_wp_trunc rfl (by decide) hk
private theorem ap_shl1_32 {x : BitVec 32} {k : Tup Val [i32] → Expr Val Cont rs}
    (hk : wp Γ Q X (k (x <<< (1 : Nat), ())) m) :
    wp Γ Q X (.let_ (Op.mk (.shl i32) (.var x, .imm 1#32, ())) k) m := head_wp_shl_imm rfl rfl hk
private theorem ap_shr1_32 {x : BitVec 32} {k : Tup Val [i32] → Expr Val Cont rs}
    (hk : wp Γ Q X (k (x >>> (1 : Nat), ())) m) :
    wp Γ Q X (.let_ (Op.mk (.lshr i32) (.var x, .imm 1#32, ())) k) m := head_wp_lshr_imm rfl rfl hk

private theorem ap_jnz_bool {b : Bool} {e₁ e₂ : Expr Val Cont rs}
    (hT : b = true → wp Γ Q X e₁ m) (hF : b = false → wp Γ Q X e₂ m) :
    wp Γ Q X (.jnz (.var b) e₁ e₂) m := head_wp_jnz rfl hT hF

private theorem ap_jnz_eqI {n : Nat} {va vb : BitVec n} {e₁ e₂ : Expr Val Cont rs}
    (hT : va = vb → wp Γ Q X e₁ m) (hF : va ≠ vb → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .eq (.bits n) .bool rfl) (.var va, .imm vb, ())) fun c =>
      .jnz (.var c.1) e₁ e₂) m :=
  head_wp_cmp_eq rfl rfl <| head_wp_jnz rfl
    (fun ht => hT (beq_iff_eq.mp ht)) (fun hf => hF (beq_eq_false_iff_ne.mp hf))

private theorem ap_jnz_eqV {n : Nat} {va vb : BitVec n} {e₁ e₂ : Expr Val Cont rs}
    (hT : va = vb → wp Γ Q X e₁ m) (hF : va ≠ vb → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .eq (.bits n) .bool rfl) (.var va, .var vb, ())) fun c =>
      .jnz (.var c.1) e₁ e₂) m :=
  head_wp_cmp_eq rfl rfl <| head_wp_jnz rfl
    (fun ht => hT (beq_iff_eq.mp ht)) (fun hf => hF (beq_eq_false_iff_ne.mp hf))

private theorem ap_jnz_neI {n : Nat} {va vb : BitVec n} {e₁ e₂ : Expr Val Cont rs}
    (hT : va ≠ vb → wp Γ Q X e₁ m) (hF : va = vb → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .ne (.bits n) .bool rfl) (.var va, .imm vb, ())) fun c =>
      .jnz (.var c.1) e₁ e₂) m :=
  head_wp_cmp_ne rfl rfl <| head_wp_jnz rfl
    (fun ht => hT (bne_iff_ne.mp ht)) (fun hf => hF (bne_eq_false_iff_eq.mp hf))

private theorem ap_jnz_ult {n : Nat} {va vb : BitVec n} {e₁ e₂ : Expr Val Cont rs}
    (hT : va.toNat < vb.toNat → wp Γ Q X e₁ m) (hF : vb.toNat ≤ va.toNat → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .ult (.bits n) .bool rfl) (.var va, .var vb, ())) fun c =>
      .jnz (.var c.1) e₁ e₂) m :=
  head_wp_cmp_ult rfl rfl <| head_wp_jnz rfl
    (fun ht => hT (of_decide_eq_true ht)) (fun hf => hF (Nat.le_of_not_lt (of_decide_eq_false hf)))

private theorem ap_jnz_ugt0 {va : BitVec 32} {e₁ e₂ : Expr Val Cont rs}
    (hT : 0 < va.toNat → wp Γ Q X e₁ m) (hF : va.toNat = 0 → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .ugt i32 .bool rfl) (.var va, .imm 0#32, ())) fun c =>
      .jnz (.var c.1) e₁ e₂) m :=
  head_wp_cmp_ugt rfl rfl <| head_wp_jnz rfl
    (fun ht => hT (of_decide_eq_true ht))
    (fun hf => hF (Nat.le_zero.mp (Nat.le_of_not_lt (of_decide_eq_false hf))))

private theorem ap_jnz_sgt0_i8 {v8 : BitVec 8} {e₁ e₂ : Expr Val Cont rs}
    (hT : (0#32).slt (v8.signExtend 32) = true → wp Γ Q X e₁ m)
    (hF : (0#32).slt (v8.signExtend 32) = false → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ (Op.mk (.trunc 32 8) (.imm 0#32, ())) fun p0 =>
      .let_ (Op.mk (.sext 8 32) (.var v8, ())) fun sv =>
      .let_ (Op.mk (.sext 8 32) (.var p0.1, ())) fun s0 =>
      .let_ (Op.mk (.cmp .sgt i32 .bool rfl) (.var sv.1, .var s0.1, ())) fun c =>
      .jnz (.var c.1) e₁ e₂) m :=
  head_wp_trunc rfl (by decide) <| head_wp_sext rfl (by decide) <| head_wp_sext rfl (by decide) <|
    head_wp_cmp_sgt rfl rfl <| head_wp_jnz rfl hT hF

private theorem ap_jnz_slt0_i8 {v8 : BitVec 8} {e₁ e₂ : Expr Val Cont rs}
    (hT : (v8.signExtend 32).slt 0#32 = true → wp Γ Q X e₁ m)
    (hF : (v8.signExtend 32).slt 0#32 = false → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ (Op.mk (.trunc 32 8) (.imm 0#32, ())) fun p0 =>
      .let_ (Op.mk (.sext 8 32) (.var v8, ())) fun sv =>
      .let_ (Op.mk (.sext 8 32) (.var p0.1, ())) fun s0 =>
      .let_ (Op.mk (.cmp .slt i32 .bool rfl) (.var sv.1, .var s0.1, ())) fun c =>
      .jnz (.var c.1) e₁ e₂) m :=
  head_wp_trunc rfl (by decide) <| head_wp_sext rfl (by decide) <| head_wp_sext rfl (by decide) <|
    head_wp_cmp_slt rfl rfl <| head_wp_jnz rfl hT hF

end HeadKit

/-! ## 2. Extracted Public Sub-Expressions & Postconditions -/

c0_subexpr! arenaKeepSub from kissat_compact_arena_body at
  [to_group, entry, to_group, body 0, to_jnz, jnzT, to_jnz 4, jnzF, to_group, body 0]

c0_subexpr! arenaInnerSub from kissat_compact_arena_body at
  [to_group, entry, to_group, body 0, to_jnz, jnzT, to_jnz 4, jnzF, to_group, entry]

@[expose, reducible] public noncomputable def arenaKeepExpr (_ : Ty → Type) (_ : List Ty → Type)
    (h src dst fred irred redd nsrc arP rsnsP : Val i64) (hdr : Val i32)
    (sat : Val .bool) (new_sz forced_v other_old : Val i32)
    (J1 : Cont [i64, i64, i64, i64, i64, i64])
    (Jl : Cont [i64, i64, i64, i64, i64]) : Expr Val Cont [i64] :=
  arenaKeepSub h arP rsnsP (J1, ()) (Jl, ()) src dst fred irred redd hdr nsrc
    sat new_sz forced_v other_old

@[expose, reducible] public noncomputable def arenaInnerExpr (_ : Ty → Type) (_ : List Ty → Type)
    (src dst nlits arP valsP lvlP rsnsP mapP : Val i64) (old_sz hdr : Val i32)
    (Ji : Cont [.bool, i32, i32, i32, i32]) : Expr Val Cont [i64] :=
  arenaInnerSub arP valsP lvlP rsnsP mapP nlits src dst hdr old_sz (Ji, ())

/-- Shared exit-join postcondition `J1` across `kissat_compact_arena` and phase helpers. -/
@[expose] public def ArenaJ1Post (F : BitVec 64 → FullHdr → Mem 64 → Prop)
    (F0 : CNF Nat) (F_cur : List (List Nat)) (ncv : Nat) (inv : List (BitVec 32))
    (hp : BitVec 64) (h : FullHdr) (old_cv : BitVec 64)
    (ar_orig : List (BitVec 32)) (vals : List (BitVec 8))
    (lvl rsns_orig ws1 ll : List (BitVec 32)) (R : Mem 64 → Prop)
    (xs : Tup Val [i64, i64, i64, i64, i64, i64]) (mE : Mem 64) : Prop :=
  xs.2.1.toNat ≤ h.arena_len.toNat ∧
  (xs.2.2.2.2.2.1 = 0#64 ∨ xs.2.2.2.2.2.1 = 2#64 ∨ xs.2.2.2.2.2.1 = 3#64) ∧
  (xs.2.2.2.2.2.1 = 2#64 → F0.Unsat) ∧
  ∃ (arE rsnsE wvecE wstkE wsE : List (BitVec 32)) (wlE wuE nbE oomE : BitVec 64),
    wlE.toNat ≤ h.wcap.toNat ∧ arE.length = h.arena_cap.toNat ∧
    rsnsE.length = h.max_vars.toNat ∧ wvecE.length = 4 * h.max_vars.toNat ∧
    wstkE.length = h.wcap.toNat ∧ wsE.length = 2 * h.max_vars.toNat ∧
    (xs.2.2.2.2.2.1 = 3#64 → oomE = 1#64) ∧ CompactArenaPrefix ncv inv F_cur arE xs.2.1.toNat ∧
    FirstReducibleOk xs.2.1.toNat xs.2.2.1 arE ∧
    CompactUnmapBinsOk ncv inv F_cur old_cv.toNat wlE.toNat wvecE wstkE ∧
    (xs.2.2.2.2.2.1 = 0#64 →
      CompactArenaReasonsInv F_cur old_cv.toNat ncv xs.1.toNat xs.2.1.toNat inv
        ar_orig arE vals lvl rsns_orig rsnsE ws1 ∧
      ∀ r ∈ arenaClauseRefs ar_orig h.arena_len.toNat, r < xs.1.toNat) ∧
    (Eq ((arenaLoopHdr h wlE wuE nbE oomE).At hp) ⋆
      ArrSet (arenaLoopHdr h wlE wuE nbE oomE) compactArenaArrs
        (arenaArrVals arE vals lvl rsnsE ws1 wvecE wstkE ll wsE) ⋆
      F hp (arenaLoopHdr h wlE wuE nbE oomE) ⋆ R) mE

/-- Shared outer-loop continuation invariant `Jl` across `kissat_compact_arena` helpers. -/
@[expose] public def ArenaJlPost (F : BitVec 64 → FullHdr → Mem 64 → Prop)
    (F_cur : List (List Nat)) (ncv : Nat) (inv : List (BitVec 32))
    (hp : BitVec 64) (h : FullHdr) (old_cv : BitVec 64)
    (ar_orig : List (BitVec 32)) (vals : List (BitVec 8))
    (lvl rsns_orig ws1 ll : List (BitVec 32)) (R : Mem 64 → Prop)
    (xs : Tup Val [i64, i64, i64, i64, i64]) (m' : Mem 64) : Prop :=
  xs.2.1.toNat ≤ xs.1.toNat ∧ xs.1.toNat ≤ h.arena_len.toNat ∧
  (xs.1.toNat = h.arena_len.toNat ∨
    xs.1.toNat ∈ arenaClauseRefs ar_orig h.arena_len.toNat) ∧
  ∃ (arL' rsnsL' wvecL' wstkL' wsL' : List (BitVec 32)) (wlL' wuL' nbL' oomL' : BitVec 64),
    wlL'.toNat ≤ h.wcap.toNat ∧ arL'.length = h.arena_cap.toNat ∧
    rsnsL'.length = h.max_vars.toNat ∧ wvecL'.length = 4 * h.max_vars.toNat ∧
    wstkL'.length = h.wcap.toNat ∧ wsL'.length = 2 * h.max_vars.toNat ∧
    (∀ j, xs.1.toNat ≤ j → j < h.arena_len.toNat → arL'[j]? = ar_orig[j]?) ∧
    CompactArenaPrefix ncv inv F_cur arL' xs.2.1.toNat ∧
    FirstReducibleOk xs.2.1.toNat xs.2.2.1 arL' ∧
    CompactUnmapBinsOk ncv inv F_cur old_cv.toNat wlL'.toNat wvecL' wstkL' ∧
    CompactArenaReasonsInv F_cur old_cv.toNat ncv xs.1.toNat xs.2.1.toNat inv
      ar_orig arL' vals lvl rsns_orig rsnsL' ws1 ∧
    (Eq ((arenaLoopHdr h wlL' wuL' nbL' oomL').At hp) ⋆
      ArrSet (arenaLoopHdr h wlL' wuL' nbL' oomL') compactArenaArrs
        (arenaArrVals arL' vals lvl rsnsL' ws1 wvecL' wstkL' ll wsL') ⋆
      F hp (arenaLoopHdr h wlL' wuL' nbL' oomL') ⋆ R) m'

/-- Reason-tracking invariant guaranteed on exit from `arenaInnerExpr`. -/
@[expose] public def ArenaInnerReasonPost (old_cv src : Nat) (_inv : List (BitVec 32))
    (ar_orig : List (BitVec 32)) (vals : List (BitVec 8)) (lvl rsns_orig : List (BitVec 32))
    (sat : Bool) (new_sz : Nat) (keptU : List Nat) (forced_v other_old : BitVec 32) : Prop :=
  (∀ v < old_cv, ∀ s < 2,
    vals[2 * v + s]?.getD 0#8 = 1#8 → 0 < (lvl[v]?.getD 0#32).toNat →
    (rsns_orig[v]?.getD 0xFFFFFFFF#32).toNat = src →
    sat = false ∧ 2 ≤ new_sz ∧ forced_v ≠ 0xFFFFFFFF#32 ∧ v = forced_v.toNat) ∧
  (sat = false → forced_v ≠ 0xFFFFFFFF#32 →
    ∃ s < 2, forced_v.toNat < old_cv ∧
      vals[2 * forced_v.toNat + s]?.getD 0#8 = 1#8 ∧
      0 < (lvl[forced_v.toNat]?.getD 0#32).toNat ∧
      (rsns_orig[forced_v.toNat]?.getD 0xFFFFFFFF#32).toNat = src ∧
      (new_sz = 2 →
        other_old ≠ 0xFFFFFFFF#32 ∧ other_old.toNat ∈ arenaClauseLits ar_orig src ∧
        other_old.toNat ≠ 2 * forced_v.toNat + s ∧
        0 < (lvl[other_old.toNat / 2]?.getD 0#32).toNat ∧
        other_old.toNat ∈ keptU ∧ (2 * forced_v.toNat + s) ∈ keptU) ∧
      (2 * forced_v.toNat + s) ∈ keptU ∧
      ∀ nq ∈ keptU, nq ∈ arenaClauseLits ar_orig src ∧
        (nq = 2 * forced_v.toNat + s ∨
          (0 < (lvl[nq / 2]?.getD 0#32).toNat ∧ nq ≠ 2 * forced_v.toNat + s)))

/-! ## 3. Domain Lemmas for Kept-Clause Relocation (`arenaKeepExpr`) -/

private theorem arena_keep_bin_facts {F_cur : List (List Nat)}
    {ncv max_vars arena_len old_cv src dst : Nat}
    {inv lvl rsns_orig ws1 ar_orig arI : List (BitVec 32)} {vals : List (BitVec 8)}
    {new_sz forced_v other_old : BitVec 32}
    (hmax_lt : max_vars < 2 * dimacsBound) (hal_lt : arena_len < 2 ^ 31)
    (hcv_le : old_cv ≤ max_vars) (hncv_le : ncv ≤ old_cv) (hd4_lt : dst + 4 < arI.length)
    (hsrc_ref : src ∈ arenaClauseRefs ar_orig arena_len)
    (hpre_r : CompactReasonPre old_cv arena_len ar_orig vals lvl rsns_orig ws1)
    (hns2 : new_sz.toNat = 2)
    (hkl_lt : ∀ j < new_sz.toNat, (arI[dst + 3 + j]?.getD 0#32).toNat < 2 * ncv)
    (hkl_ent : (cnfOfClauses F_cur).EntailsClause (cnfClause
      ((((arI.drop (dst + 3)).take new_sz.toNat).map BitVec.toNat).map (compactUnmapLit inv))))
    (hreas : ArenaInnerReasonPost old_cv src inv ar_orig vals lvl rsns_orig false new_sz.toNat
      ((((arI.drop (dst + 3)).take new_sz.toNat).map BitVec.toNat).map (compactUnmapLit inv))
      forced_v other_old) :
    let hd3_lt : dst + 3 < arI.length := Nat.lt_of_succ_lt hd4_lt
    let l0 := arI[dst + 3]'hd3_lt
    let l1 := arI[dst + 4]'hd4_lt
    l0.toNat < 2 * ncv ∧ l1.toNat < 2 * ncv ∧ l0.toNat < 0x7FFFFFFF ∧ l1.toNat < 0x7FFFFFFF ∧
    ((l1 &&& 0x7FFFFFFF#32) ||| 0x80000000#32) ≠ 0xFFFFFFFF#32 ∧
    ((l0 &&& 0x7FFFFFFF#32) ||| 0x80000000#32) ≠ 0xFFFFFFFF#32 ∧
    (cnfOfClauses F_cur).EntailsClause
      (cnfClause [compactUnmapLit inv l0.toNat, compactUnmapLit inv l1.toNat]) ∧
    (cnfOfClauses F_cur).EntailsClause
      (cnfClause [compactUnmapLit inv l1.toNat, compactUnmapLit inv l0.toNat]) ∧
    (forced_v ≠ 0xFFFFFFFF#32 → forced_v.toNat < max_vars) ∧
    (∀ v < old_cv, ∀ s < 2,
      vals[2 * v + s]?.getD 0#8 = 1#8 → 0 < (lvl[v]?.getD 0#32).toNat →
      (rsns_orig[v]?.getD 0xFFFFFFFF#32).toNat = src →
      forced_v ≠ 0xFFFFFFFF#32 ∧ v = forced_v.toNat) ∧
    (forced_v ≠ 0xFFFFFFFF#32 →
      ∃ s < 2, forced_v.toNat < old_cv ∧
        vals[2 * forced_v.toNat + s]?.getD 0#8 = 1#8 ∧
        0 < (lvl[forced_v.toNat]?.getD 0#32).toNat ∧
        (rsns_orig[forced_v.toNat]?.getD 0xFFFFFFFF#32).toNat = src ∧
        other_old ≠ 0xFFFFFFFF#32 ∧
        other_old.toNat ∈ arenaClauseLits ar_orig src ∧
        other_old.toNat ≠ 2 * forced_v.toNat + s ∧
        0 < (lvl[other_old.toNat / 2]?.getD 0#32).toNat ∧
        other_old.toNat / 2 < old_cv ∧
        (ws1[other_old.toNat / 2]?.getD 0xFFFFFFFF#32) ≠ 0xFFFFFFFF#32 ∧
        (cnfOfClauses F_cur).EntailsClause
          (cnfClause [2 * forced_v.toNat + s, other_old.toNat])) := by
  have h2ncv_7f : 2 * ncv < 0x7FFFFFFF :=
    Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 2 (Nat.le_trans hncv_le hcv_le))
      (Nat.lt_trans (Nat.mul_lt_mul_of_pos_left hmax_lt (by decide))
        (by unfold dimacsBound; decide))
  have hd3_lt : dst + 3 < arI.length := Nat.lt_of_succ_lt hd4_lt
  let l0 := arI[dst + 3]'hd3_lt
  let l1 := arI[dst + 4]'hd4_lt
  have hl0_lt : l0.toNat < 2 * ncv := by
    have := hkl_lt 0 (hns2.symm ▸ (by decide : 0 < 2))
    rwa [Nat.add_zero, List.getElem?_eq_getElem hd3_lt, Option.getD_some] at this
  have hl1_lt : l1.toNat < 2 * ncv := by
    have := hkl_lt 1 (hns2.symm ▸ (by decide : 1 < 2))
    rwa [List.getElem?_eq_getElem hd4_lt, Option.getD_some] at this
  have hkept2 : ((arI.drop (dst + 3)).take new_sz.toNat).map BitVec.toNat =
      [l0.toNat, l1.toNat] := by
    rw [hns2]
    have ha := drop_take_succ hd3_lt (off := dst + 3) (n := 0)
    have hb := drop_take_succ hd4_lt (off := dst + 3) (n := 1)
    simp only [Nat.add_zero, List.take_zero, List.nil_append] at ha
    rw [hb, ha]; rfl
  rw [hkept2] at hkl_ent hreas
  have hkl_ent10 : (cnfOfClauses F_cur).EntailsClause
      (cnfClause [compactUnmapLit inv l1.toNat, compactUnmapLit inv l0.toNat]) := by
    refine entails_of_mem_or_false hkl_ent fun x hx => ?_
    simp only [List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at hx
    obtain ⟨a, rfl | rfl, rfl⟩ := hx <;> exact Or.inl (by simp)
  have hl0_7f : l0.toNat < 0x7FFFFFFF := Nat.lt_trans hl0_lt h2ncv_7f
  have hl1_7f : l1.toNat < 0x7FFFFFFF := Nat.lt_trans hl1_lt h2ncv_7f
  have hbw0 := bv32_bin_word_props hl1_7f; have hbw1 := bv32_bin_word_props hl0_7f
  have hno_other : ∀ v < old_cv, ∀ s < 2,
      vals[2 * v + s]?.getD 0#8 = 1#8 → 0 < (lvl[v]?.getD 0#32).toNat →
      (rsns_orig[v]?.getD 0xFFFFFFFF#32).toNat = src →
      forced_v ≠ 0xFFFFFFFF#32 ∧ v = forced_v.toNat := fun v hv s hs hval hlvl hrs => by
    obtain ⟨_, _, h3, h4⟩ := hreas.1 v hv s hs hval hlvl hrs; exact ⟨h3, h4⟩
  have hforced_bin : forced_v ≠ 0xFFFFFFFF#32 →
      ∃ s < 2, forced_v.toNat < old_cv ∧
        vals[2 * forced_v.toNat + s]?.getD 0#8 = 1#8 ∧
        0 < (lvl[forced_v.toNat]?.getD 0#32).toNat ∧
        (rsns_orig[forced_v.toNat]?.getD 0xFFFFFFFF#32).toNat = src ∧
        other_old ≠ 0xFFFFFFFF#32 ∧ other_old.toNat ∈ arenaClauseLits ar_orig src ∧
        other_old.toNat ≠ 2 * forced_v.toNat + s ∧
        0 < (lvl[other_old.toNat / 2]?.getD 0#32).toNat ∧
        other_old.toNat / 2 < old_cv ∧
        (ws1[other_old.toNat / 2]?.getD 0xFFFFFFFF#32) ≠ 0xFFFFFFFF#32 ∧
        (cnfOfClauses F_cur).EntailsClause
          (cnfClause [2 * forced_v.toNat + s, other_old.toNat]) := by
    intro hfn
    obtain ⟨s, hs, hlt, hv, hl, hrs, h2, _⟩ := hreas.2 rfl hfn
    obtain ⟨ho_ne, ho_mem, ho_nep, ho_lvl, ho_in, hp_in⟩ := h2 hns2
    obtain ⟨hne, hbit⟩ := rsns_ne_ff_msb0 hrs (Nat.lt_trans
      (Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide : 0 < 3))
        (Dense.arenaScanRefs_mem_bounds hsrc_ref).2) hal_lt)
    obtain ⟨_, _, _, _, _, _, hqs, _⟩ := hpre_r forced_v.toNat hlt s hs hv hl hne hbit
    rw [hrs] at hqs
    obtain ⟨_, ho_rest⟩ := hqs other_old.toNat ho_mem ho_nep
    have ho_pos : other_old.toNat / 2 < old_cv ∧
        (ws1[other_old.toNat / 2]?.getD 0xFFFFFFFF#32) ≠ 0xFFFFFFFF#32 :=
      ho_rest.elim (fun hl0 => absurd hl0 (Nat.ne_of_gt ho_lvl)) fun ⟨hws, hcv⟩ => ⟨hcv, hws⟩
    have ho_ent : (cnfOfClauses F_cur).EntailsClause
        (cnfClause [2 * forced_v.toNat + s, other_old.toNat]) := by
      refine entails_of_mem_or_false hkl_ent fun x hx => ?_
      rw [List.mem_map] at hp_in ho_in hx
      obtain ⟨xp, hxp, hxp_eq⟩ := hp_in; obtain ⟨xo, hxo, hxo_eq⟩ := ho_in
      obtain ⟨y, hy, hy_eq⟩ := hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hxp hxo hy
      rcases hy with rfl | rfl
      · rcases hxp with rfl | rfl
        · exact Or.inl (by simp [hy_eq.symm.trans hxp_eq])
        · rcases hxo with rfl | rfl
          · exact Or.inl (by simp [hy_eq.symm.trans hxo_eq])
          · exact absurd (hxp_eq.symm.trans hxo_eq) ho_nep.symm
      · rcases hxp with rfl | rfl
        · rcases hxo with rfl | rfl
          · exact absurd (hxp_eq.symm.trans hxo_eq) ho_nep.symm
          · exact Or.inl (by simp [hy_eq.symm.trans hxo_eq])
        · exact Or.inl (by simp [hy_eq.symm.trans hxp_eq])
    exact ⟨s, hs, hlt, hv, hl, hrs, ho_ne, ho_mem, ho_nep, ho_lvl, ho_pos.1, ho_pos.2, ho_ent⟩
  exact ⟨hl0_lt, hl1_lt, hl0_7f, hl1_7f, hbw0.2.1, hbw1.2.1, hkl_ent, hkl_ent10,
    fun hfn => let ⟨_, _, h3, _⟩ := hforced_bin hfn; Nat.lt_of_lt_of_le h3 hcv_le,
    hno_other, hforced_bin⟩

private theorem arena_keep_drop_eq {arI : List (BitVec 32)} {dst nsz : Nat}
    {h0 h2 hsz : BitVec 32} (har_len : dst + 3 + nsz ≤ arI.length) :
    let arW := ((arI.set dst h0).set (dst + 1) h2).set (dst + 2) hsz
    (arW.drop (dst + 3)).take nsz = (arI.drop (dst + 3)).take nsz := by
  intro arW
  refine List.ext_getElem (by simp [arW]) fun j h1 h2 => ?_
  simp only [List.length_take, List.length_drop, arW, List.length_set] at h1 h2
  have hj_nsz : j < nsz := Nat.lt_of_lt_of_le h1 (Nat.min_le_left _ _)
  have hdj : dst + 3 + j < arI.length := Nat.lt_of_lt_of_le (Nat.add_lt_add_left hj_nsz _) har_len
  rw [List.getElem_take, List.getElem_drop, List.getElem_take, List.getElem_drop]
  apply Option.some.inj
  rw [← List.getElem?_eq_getElem (by simp only [arW, List.length_set]; exact hdj),
    ← List.getElem?_eq_getElem hdj]
  dsimp only [arW]
  have hne2 : dst + 2 ≠ dst + 3 + j :=
    Nat.ne_of_lt (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_add_right _ _))
  have hne1 : dst + 1 ≠ dst + 3 + j :=
    Nat.ne_of_lt (Nat.lt_trans (Nat.lt_succ_self _)
      (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_add_right _ _)))
  have hne0 : dst ≠ dst + 3 + j :=
    Nat.ne_of_lt (Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide : 0 < 3))
      (Nat.le_add_right _ _))
  rw [List.getElem?_set_ne hne2, List.getElem?_set_ne hne1, List.getElem?_set_ne hne0]

private theorem arena_keep_arW_get {arI : List (BitVec 32)} {dst : Nat}
    {h0 h1 h2 : BitVec 32} (hfit : dst + 2 < arI.length) :
    let arW := ((arI.set dst h0).set (dst + 1) h1).set (dst + 2) h2
    arW.length = arI.length ∧ arW[dst]? = some h0 ∧
      arW[dst + 1]? = some h1 ∧ arW[dst + 2]? = some h2 ∧
      ∀ j, (j < dst ∨ dst + 3 ≤ j) → arW[j]? = arI[j]? := by
  have hd1 : dst + 1 < arI.length := Nat.lt_of_succ_lt hfit
  have hd0 : dst < arI.length := Nat.lt_of_succ_lt hd1
  refine ⟨by simp, ?_, ?_, ?_, fun j hj => ?_⟩
  · rw [List.getElem?_set_ne (Nat.ne_of_gt (Nat.lt_add_of_pos_right (by decide : 0 < 2))),
      List.getElem?_set_ne (Nat.ne_of_gt (Nat.lt_succ_self dst)), List.getElem?_set_self hd0]
  · rw [List.getElem?_set_ne (Nat.ne_of_gt (Nat.lt_succ_self (dst + 1))),
      List.getElem?_set_self (by rw [List.length_set]; exact hd1)]
  · rw [List.getElem?_set_self (by rw [List.length_set, List.length_set]; exact hfit)]
  · rcases hj with hj | hj
    · rw [List.getElem?_set_ne (Nat.ne_of_gt (Nat.lt_of_lt_of_le hj (Nat.le_add_right _ _))),
        List.getElem?_set_ne (Nat.ne_of_gt (Nat.lt_of_lt_of_le hj (Nat.le_add_right _ _))),
        List.getElem?_set_ne (Nat.ne_of_gt hj)]
    · rw [List.getElem?_set_ne (Nat.ne_of_lt (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) hj)),
        List.getElem?_set_ne (Nat.ne_of_lt (Nat.lt_trans (Nat.lt_succ_self _)
          (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) hj))),
        List.getElem?_set_ne (Nat.ne_of_lt (Nat.lt_of_lt_of_le
          (Nat.lt_add_of_pos_right (by decide : 0 < 3)) hj))]

private theorem arena_keep_large_bds
    {max_vars arena_cap arena_len old_cv src nsrc_nat arI_len rsns_len : Nat}
    {dst : BitVec 64} {old_sz new_sz : BitVec 32}
    (hcap_lt : arena_cap < 2 * dimacsBound) (hcv_le : old_cv ≤ max_vars)
    (hal_le : arena_len ≤ arena_cap) (harI_len : arI_len = arena_cap)
    (hrsns_len : rsns_len = max_vars) (hd_le : dst.toNat ≤ src)
    (hfit_src : src + 3 + old_sz.toNat ≤ arena_len)
    (hnsrc1 : src + 3 + old_sz.toNat ≤ nsrc_nat) (hnsrc2 : nsrc_nat ≤ arena_len)
    (hns_le : new_sz.toNat ≤ old_sz.toNat) :
    dst.toNat + 2 < arI_len ∧ dst.toNat + 3 + new_sz.toNat ≤ arI_len ∧
    dst.toNat ≤ arI_len ∧ dst.toNat + 3 + new_sz.toNat ≤ arena_cap ∧
    dst.toNat + 3 + new_sz.toNat < 2 ^ 64 ∧ arena_len - nsrc_nat < arena_len - src ∧
    dst.toNat + 3 + new_sz.toNat ≤ nsrc_nat ∧ arena_len < 2 ^ 31 ∧ old_cv ≤ rsns_len ∧
    dst.toNat < 2 ^ 31 := by
  have hcap31 : arena_cap < 2 ^ 31 := Nat.lt_trans hcap_lt (by unfold dimacsBound; decide)
  have hal31 : arena_len < 2 ^ 31 := Nat.lt_of_le_of_lt hal_le hcap31
  have hd_s : dst.toNat + 3 + new_sz.toNat ≤ src + 3 + old_sz.toNat :=
    Nat.add_le_add (Nat.add_le_add_right hd_le 3) hns_le
  have hd_ns : dst.toNat + 3 + new_sz.toNat ≤ nsrc_nat := Nat.le_trans hd_s hnsrc1
  have hd_al : dst.toNat + 3 + new_sz.toNat ≤ arena_len := Nat.le_trans hd_s hfit_src
  have hd_cap : dst.toNat + 3 + new_sz.toNat ≤ arena_cap := Nat.le_trans hd_al hal_le
  have hd_ar : dst.toNat + 3 + new_sz.toNat ≤ arI_len := harI_len.symm ▸ hd_cap
  have hd3_ar : dst.toNat + 3 ≤ arI_len := Nat.le_trans (Nat.le_add_right _ _) hd_ar
  have hs_lt_ns : src < nsrc_nat :=
    Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide : 0 < 3))
      (Nat.le_add_right _ _)) hnsrc1
  exact ⟨hd3_ar, hd_ar, Nat.le_trans (Nat.le_add_right _ _) hd3_ar, hd_cap,
    Nat.lt_trans (Nat.lt_of_le_of_lt hd_cap hcap31) (by decide),
    ap_sub_lt hs_lt_ns hnsrc2, hd_ns, hal31, hrsns_len.symm ▸ hcv_le,
    Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_right _ _)
      (Nat.le_trans (Nat.le_add_right _ _) hd_al)) hal31⟩

private theorem arena_next_off_unchanged {arW : List (BitVec 32)} {r dst nsz : Nat}
    (hfit_r : r + 3 + (arW[r + 2]?.getD 0#32).toNat ≤ dst)
    (hnsr : (arW[r]?.getD 0#32 &&& 0x00800000#32) = 0#32) :
    arenaNextOff arW (dst + 3 + nsz) r = arenaNextOff arW dst r := by
  have hd_le : dst ≤ dst + 3 + nsz := Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)
  have h1 : ¬ dst < r + 3 := Nat.not_lt.mpr (Nat.le_trans (Nat.le_add_right _ _) hfit_r)
  have h2 : ¬ dst + 3 + nsz < r + 3 :=
    Nat.not_lt.mpr (Nat.le_trans (Nat.le_trans (Nat.le_add_right _ _) hfit_r) hd_le)
  have h3 : ¬ dst < r + 3 + (arW[r + 2]?.getD 0#32).toNat := Nat.not_lt.mpr hfit_r
  have h4 : ¬ dst + 3 + nsz < r + 3 + (arW[r + 2]?.getD 0#32).toNat :=
    Nat.not_lt.mpr (Nat.le_trans hfit_r hd_le)
  unfold arenaNextOff; simp [h1, h2, h3, h4, hnsr]

private theorem arena_keep_large_facts {F_cur : List (List Nat)}
    {ncv max_vars arena_cap arena_len old_cv src nsrc_nat : Nat}
    {dst fred : BitVec 64} {inv lvl rsns_orig rsnsL ws1 ar_orig arI : List (BitVec 32)}
    {vals : List (BitVec 8)} {hdr old_sz new_sz forced_v other_old : BitVec 32}
    (hcap_lt : arena_cap < 2 * dimacsBound) (hcv_le : old_cv ≤ max_vars)
    (hal_le : arena_len ≤ arena_cap) (harI_len : arI.length = arena_cap)
    (hrsns_len : rsnsL.length = max_vars) (hd_le : dst.toNat ≤ src)
    (hsrc_ref : src ∈ arenaClauseRefs ar_orig arena_len)
    (hfit_src : src + 3 + old_sz.toNat ≤ arena_len)
    (hnsrc1 : src + 3 + old_sz.toNat ≤ nsrc_nat) (hnsrc2 : nsrc_nat ≤ arena_len)
    (hnsrc_eq : nsrc_nat = arenaNextOff ar_orig arena_len src)
    (hng : (hdr &&& 0x00080000#32) = 0#32)
    (har_tailI : ∀ j, nsrc_nat ≤ j → j < arena_len → arI[j]? = ar_orig[j]?)
    (hpreI : CompactArenaPrefix ncv inv F_cur arI dst.toNat)
    (hfrI : FirstReducibleOk dst.toNat fred arI)
    (hpre_r : CompactReasonPre old_cv arena_len ar_orig vals lvl rsns_orig ws1)
    (hr_invI : CompactArenaReasonsInv F_cur old_cv ncv src dst.toNat inv
      ar_orig arI vals lvl rsns_orig rsnsL ws1)
    (hns3 : 3 ≤ new_sz.toNat) (hns_le : new_sz.toNat ≤ old_sz.toNat)
    (hkl_lt : ∀ j < new_sz.toNat, (arI[dst.toNat + 3 + j]?.getD 0#32).toNat < 2 * ncv)
    (hkl_nd : (((((arI.drop (dst.toNat + 3)).take new_sz.toNat).map BitVec.toNat)).map
      (· / 2)).Nodup)
    (hkl_ent : (cnfOfClauses F_cur).EntailsClause (cnfClause
      ((((arI.drop (dst.toNat + 3)).take new_sz.toNat).map BitVec.toNat).map
        (compactUnmapLit inv))))
    (hreas : ArenaInnerReasonPost old_cv src inv ar_orig vals lvl rsns_orig false new_sz.toNat
      ((((arI.drop (dst.toNat + 3)).take new_sz.toNat).map BitVec.toNat).map
        (compactUnmapLit inv))
      forced_v other_old) :
    let arW :=
      ((arI.set dst.toNat (hdr &&& ~~~(0x00800000#32 ||| 0x00200000#32))).set
        (dst.toNat + 1) 2#32).set (dst.toNat + 2) new_sz
    dst.toNat + 3 + new_sz.toNat ≤ arena_cap ∧
    (dst + 3#64 + new_sz.setWidth 64).toNat = dst.toNat + 3 + new_sz.toNat ∧
    arena_len - nsrc_nat < arena_len - src ∧ dst.toNat + 3 + new_sz.toNat ≤ nsrc_nat ∧
    (forced_v ≠ 0xFFFFFFFF#32 → forced_v.toNat < max_vars) ∧ arW.length = arena_cap ∧
    (∀ j, nsrc_nat ≤ j → j < arena_len → arW[j]? = ar_orig[j]?) ∧
    CompactArenaPrefix ncv inv F_cur arW (dst.toNat + 3 + new_sz.toNat) ∧
    FirstReducibleOk (dst.toNat + 3 + new_sz.toNat) dst arW ∧
    FirstReducibleOk (dst.toNat + 3 + new_sz.toNat) fred arW ∧
    ∀ rsnsR,
      rsnsR = (if forced_v ≠ 0xFFFFFFFF#32 then
        rsnsL.set forced_v.toNat (BitVec.ofNat 32 dst.toNat) else rsnsL) →
      CompactArenaReasonsInv F_cur old_cv ncv nsrc_nat (dst.toNat + 3 + new_sz.toNat) inv
        ar_orig arW vals lvl rsns_orig rsnsR ws1 := by
  obtain ⟨hd2_lt, hd_arI, hd_le_arI, hd_cap, hd_64, hdec, hd_nsrc, hal_lt, hcv_rsns, hd_31⟩ :=
    arena_keep_large_bds hcap_lt hcv_le hal_le harI_len hrsns_len hd_le hfit_src hnsrc1 hnsrc2
      hns_le
  let arW :=
    ((arI.set dst.toNat (hdr &&& ~~~(0x00800000#32 ||| 0x00200000#32))).set
      (dst.toNat + 1) 2#32).set (dst.toNat + 2) new_sz
  have hclear := bv32_clear_shrk_rsn hdr hng
  have hW := arena_keep_arW_get (arI := arI) (dst := dst.toNat)
    (h0 := hdr &&& ~~~(0x00800000#32 ||| 0x00200000#32)) (h1 := 2#32) (h2 := new_sz) hd2_lt
  have hdrop_eq := arena_keep_drop_eq (arI := arI) (dst := dst.toNat)
    (nsz := new_sz.toNat) (h0 := hdr &&& ~~~(0x00800000#32 ||| 0x00200000#32))
    (h2 := 2#32) (hsz := new_sz) hd_arI
  have harW_len : arW.length = arena_cap := hW.1.trans harI_len
  have hd_arW : dst.toNat + 3 + new_sz.toNat ≤ arW.length := hW.1.symm ▸ hd_arI
  have hagreeW : ∀ i < dst.toNat, arW[i]? = arI[i]? := fun j hj => hW.2.2.2.2 j (Or.inl hj)
  have hszW : (arW[dst.toNat + 2]?.getD 0#32).toNat = new_sz.toNat := by
    rw [hW.2.2.2.1, Option.getD_some]
  have hnsW : (arW[dst.toNat]?.getD 0#32 &&& 0x00800000#32) = 0#32 := by
    rw [hW.2.1, Option.getD_some]; exact hclear.1
  have hpreW : CompactArenaPrefix ncv inv F_cur arW (dst.toNat + 3 + new_sz.toNat) :=
    compactArenaPrefix_append hpreI hns3 hd_arW hagreeW hnsW
      (by rw [hW.2.1, Option.getD_some]; exact hclear.2)
      (by rw [hW.2.2.1, Option.getD_some]; rfl) hszW
      (fun j hj => by rw [hW.2.2.2.2 _ (Or.inr (Nat.le_add_right _ _))]; exact hkl_lt j hj)
      (hdrop_eq ▸ hkl_nd) (hdrop_eq ▸ hkl_ent)
  have hdst_mem : dst.toNat ∈ arenaScanRefs arW (dst.toNat + 3 + new_sz.toNat) 0
      (dst.toNat + 3 + new_sz.toNat) := by
    have hpreW_pre := compactArenaPrefix_congr hpreI (hW.1.symm ▸ hd_le_arI) hagreeW
    have hlastW : dst.toNat = 0 ∨
        ∃ r ∈ arenaScanRefs arW dst.toNat 0 dst.toNat,
          arenaNextOff arW dst.toNat r = dst.toNat :=
      hpreW_pre.dst_ok.elim Or.inl fun h3 =>
        Or.inr (arenaScanRefs_last (Nat.sub_le _ 0) h3 fun r hr =>
          (hpreW_pre.refs_wf r hr).2.2.2.2)
    have hnxtsW : ∀ r ∈ arenaScanRefs arW dst.toNat 0 dst.toNat,
        arenaNextOff arW (dst.toNat + 3 + new_sz.toNat) r = arenaNextOff arW dst.toNat r :=
      fun r hr => arena_next_off_unchanged
        (Nat.le_trans (Nat.le_of_eq (hpreW_pre.refs_wf r hr).2.2.1)
          ((hpreW_pre.refs_wf r hr).2.2.2.2.elim Nat.le_of_eq
            fun h => Nat.le_trans (Nat.le_add_right _ _) h))
        (hpreW_pre.no_shrk r hr)
    rw [arenaScanRefs_eq_of_prefix hns3 hnsW hszW
      (fun r hr => (hpreW_pre.refs_wf r hr).2.2.2.2) hlastW hnxtsW]
    simp
  have hno_other : ∀ v < old_cv, ∀ s < 2,
      vals[2 * v + s]?.getD 0#8 = 1#8 → 0 < (lvl[v]?.getD 0#32).toNat →
      (rsns_orig[v]?.getD 0xFFFFFFFF#32).toNat = src →
      forced_v ≠ 0xFFFFFFFF#32 ∧ v = forced_v.toNat := fun v hv s hs hv1 hl hrs => by
    obtain ⟨_, _, h3, h4⟩ := hreas.1 v hv s hs hv1 hl hrs; exact ⟨h3, h4⟩
  have hforced_lg : forced_v ≠ 0xFFFFFFFF#32 →
      ∃ s < 2, forced_v.toNat < old_cv ∧
        vals[2 * forced_v.toNat + s]?.getD 0#8 = 1#8 ∧
        0 < (lvl[forced_v.toNat]?.getD 0#32).toNat ∧
        (rsns_orig[forced_v.toNat]?.getD 0xFFFFFFFF#32).toNat = src ∧
        (∃ np ∈ arenaClauseLits arW dst.toNat,
          compactUnmapLit inv np = 2 * forced_v.toNat + s) ∧
        (∀ nq ∈ arenaClauseLits arW dst.toNat,
          compactUnmapLit inv nq ∈ arenaClauseLits ar_orig src ∧
          (compactUnmapLit inv nq = 2 * forced_v.toNat + s ∨
            (0 < (lvl[(compactUnmapLit inv nq) / 2]?.getD 0#32).toNat ∧
             compactUnmapLit inv nq ≠ 2 * forced_v.toNat + s))) := by
    intro hfn
    obtain ⟨s, hs, hlt, hv1, hl, hrs, _, hp_in, hall⟩ := hreas.2 rfl hfn
    have hlitsW : arenaClauseLits arW dst.toNat =
        ((arI.drop (dst.toNat + 3)).take new_sz.toNat).map BitVec.toNat := by
      unfold arenaClauseLits arenaClauseSize; rw [hszW, hdrop_eq]
    rw [hlitsW]; refine ⟨s, hs, hlt, hv1, hl, hrs, ?_, fun nq hnq => ?_⟩
    · rw [List.mem_map] at hp_in; obtain ⟨np, hnp1, hnp2⟩ := hp_in; exact ⟨np, hnp1, hnp2⟩
    · exact hall (compactUnmapLit inv nq) (List.mem_map_of_mem hnq)
  exact ⟨hd_cap, bv64_add3_sw_toNat hd_64, hdec, hd_nsrc,
    fun hfn => let ⟨_, _, h3, _⟩ := hreas.2 rfl hfn; Nat.lt_of_lt_of_le h3 hcv_le,
    harW_len,
    fun j hj1 hj2 =>
      (hW.2.2.2.2 j (Or.inr (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans hd_nsrc hj1)))).trans
        (har_tailI j hj1 hj2),
    hpreW, Or.inr hdst_mem,
    firstReducibleOk_append hpreI hns3 hd_arW hagreeW hnsW hszW hfrI,
    fun rsnsR hrsnsR_eq =>
      compactArenaReasonsInv_step_large hr_invI hpre_r hpreI hpreW
        hal_lt hd_31 hagreeW hcv_rsns hsrc_ref hnsrc_eq hszW hdst_mem
        hno_other hforced_lg hrsnsR_eq⟩

/-! ## 4. Direct `FC.Head` WP Proof for `arenaKeepExpr` -/

/-- Framed WP proof for post-inner-loop clause retention/relocation (`arenaKeepExpr`). -/
public theorem kissat_compact_arena_keep {Γ : Env} {Q : Post [i64]} {X : XPost}
    {F : BitVec 64 → FullHdr → Mem 64 → Prop} (hF : CompactFrameOk F)
    (hpush : Γ.Has "kissat_push_watch" (Dense.pushWatchSpecWith compactArenaArrs F))
    {J1 : Cont [i64, i64, i64, i64, i64, i64]} {Jl : Cont [i64, i64, i64, i64, i64]}
    {F0 : CNF Nat} {F_cur : List (List Nat)} {ncv : Nat} {hp : BitVec 64} {h : FullHdr}
    {old_cv : BitVec 64} {inv : List (BitVec 32)} {vals : List (BitVec 8)}
    {lvl rsns_orig rsnsL ws1 ll ar_orig : List (BitVec 32)} {R : Mem 64 → Prop}
    {arL arI wvecL wstkL wsL : List (BitVec 32)} {wlL wuL nbL oomL : BitVec 64}
    {src dst fred irred redd nsrc : BitVec 64}
    {hdr old_sz new_sz forced_v other_old : BitVec 32} {sat : Bool} {nsrc_nat : Nat} {mI : Mem 64}
    (hmax_lt : h.max_vars.toNat < 2 * dimacsBound) (hcap_lt : h.arena_cap.toNat < 2 * dimacsBound)
    (hwc_lt : h.wcap.toNat < 2 * dimacsBound)
    (hcur : h.cur_vars = old_cv) (hcv_le : old_cv.toNat ≤ h.max_vars.toNat)
    (hal_le : h.arena_len.toNat ≤ h.arena_cap.toNat) (hwl_le : wlL.toNat ≤ h.wcap.toNat)
    (har0_len : ar_orig.length = h.arena_cap.toNat)
    (hvals_len : vals.length = 2 * h.max_vars.toNat) (hlvl_len : lvl.length = h.max_vars.toNat)
    (hrsns_len : rsnsL.length = h.max_vars.toNat) (hws1_len : ws1.length = 2 * h.max_vars.toNat)
    (hwv_len : wvecL.length = 4 * h.max_vars.toNat) (hws_len : wstkL.length = h.wcap.toNat)
    (hll_len : ll.length = 16) (hwsL_len : wsL.length = 2 * h.max_vars.toNat)
    (hext_u : ExtUnsatSound F0 old_cv.toNat F_cur)
    (hncv_le : ncv ≤ old_cv.toNat) (hd_le : dst.toNat ≤ src.toNat)
    (hsrc_lt : src.toNat < h.arena_len.toNat)
    (hsrc_ref : src.toNat ∈ arenaClauseRefs ar_orig h.arena_len.toNat) (hsz3 : 3 ≤ old_sz.toNat)
    (hfit_src : src.toNat + 3 + old_sz.toNat ≤ h.arena_len.toNat)
    (hnsrc_bounds : src.toNat + 3 + old_sz.toNat ≤ nsrc_nat ∧ nsrc_nat ≤ h.arena_len.toNat ∧
      (nsrc_nat = h.arena_len.toNat ∨ nsrc_nat + 3 ≤ h.arena_len.toNat))
    (hnsrc_eq : nsrc_nat = arenaNextOff ar_orig h.arena_len.toNat src.toNat)
    (hnsrc_to : (BitVec.ofNat 64 nsrc_nat).toNat = nsrc_nat)
    (hnsrc64 : nsrc = BitVec.ofNat 64 nsrc_nat)
    (hnsrc_mem :
      nsrc_nat = h.arena_len.toNat ∨ nsrc_nat ∈ arenaClauseRefs ar_orig h.arena_len.toNat)
    (hng : (hdr &&& 0x00080000#32) = 0#32)
    (har_tail : ∀ j, nsrc_nat ≤ j → j < h.arena_len.toNat → arL[j]? = ar_orig[j]?)
    (hpreL : CompactArenaPrefix ncv inv F_cur arL dst.toNat)
    (hfrL : FirstReducibleOk dst.toNat fred arL)
    (hbinL : CompactUnmapBinsOk ncv inv F_cur old_cv.toNat wlL.toNat wvecL wstkL)
    (hpre_r : CompactReasonPre old_cv.toNat h.arena_len.toNat ar_orig vals lvl rsns_orig ws1)
    (hr_invL : CompactArenaReasonsInv F_cur old_cv.toNat ncv src.toNat dst.toNat inv
      ar_orig arL vals lvl rsns_orig rsnsL ws1)
    (hns_le : new_sz.toNat ≤ old_sz.toNat) (harI_len : arI.length = h.arena_cap.toNat)
    (hpresI : ∀ k, (k < dst.toNat ∨ dst.toNat + 3 + new_sz.toNat ≤ k) →
      k < h.arena_len.toNat → arI[k]? = arL[k]?)
    (hsatI : sat = false →
      let kept := ((arI.drop (dst.toNat + 3)).take new_sz.toNat).map BitVec.toNat
      (∀ j < new_sz.toNat, (arI[dst.toNat + 3 + j]?.getD 0#32).toNat < 2 * ncv) ∧
      (kept.map (· / 2)).Nodup ∧
      (cnfOfClauses F_cur).EntailsClause (cnfClause (kept.map (compactUnmapLit inv))))
    (hreas : ArenaInnerReasonPost old_cv.toNat src.toNat inv ar_orig vals lvl rsns_orig
      sat new_sz.toNat
      ((((arI.drop (dst.toNat + 3)).take new_sz.toNat).map BitVec.toNat).map
        (compactUnmapLit inv))
      forced_v other_old)
    (hmI : (Eq ((arenaLoopHdr h wlL wuL nbL oomL).At hp) ⋆
      ArrSet (arenaLoopHdr h wlL wuL nbL oomL) compactArenaArrs
        (arenaArrVals arI vals lvl rsnsL ws1 wvecL wstkL ll wsL) ⋆
      F hp (arenaLoopHdr h wlL wuL nbL oomL) ⋆ R) mI)
    (hJ1 : ∀ xs mE,
      ArenaJ1Post F F0 F_cur ncv inv hp h old_cv ar_orig vals lvl rsns_orig ws1 ll R xs mE →
      J1 xs mE)
    (hLoopL : ∀ xs m',
      h.arena_len.toNat - xs.1.toNat < h.arena_len.toNat - src.toNat →
      ArenaJlPost F F_cur ncv inv hp h old_cv ar_orig vals lvl rsns_orig ws1 ll R xs m' →
      Jl xs m') :
    wp Γ Q X (arenaKeepExpr Val Cont hp src dst fred irred redd nsrc h.arena h.reason
      hdr sat new_sz forced_v other_old J1 Jl) mI := by
  obtain ⟨hnsrc1, hnsrc2, _⟩ := hnsrc_bounds
  have _ := har0_len; have _ := hsz3
  have hdst_al : dst.toNat ≤ h.arena_len.toNat := Nat.le_trans hd_le (Nat.le_of_lt hsrc_lt)
  have hdst_arI : dst.toNat ≤ arI.length := harI_len.symm ▸ Nat.le_trans hdst_al hal_le
  have hsrc_lt_ns : src.toNat < nsrc_nat :=
    Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide : 0 < 3))
      (Nat.le_add_right _ _)) hnsrc1
  have hdst_ns : dst.toNat ≤ nsrc_nat := Nat.le_trans hd_le (Nat.le_of_lt hsrc_lt_ns)
  have hd3_ns : dst.toNat + 3 + new_sz.toNat ≤ nsrc_nat :=
    Nat.le_trans (Nat.add_le_add (Nat.add_le_add_right hd_le 3) hns_le) hnsrc1
  have hpreI : CompactArenaPrefix ncv inv F_cur arI dst.toNat :=
    compactArenaPrefix_congr hpreL hdst_arI fun i hi =>
      hpresI i (Or.inl hi) (Nat.lt_of_lt_of_le hi hdst_al)
  have hfrI : FirstReducibleOk dst.toNat fred arI :=
    firstReducibleOk_congr hpreL
      (fun i hi => hpresI i (Or.inl hi) (Nat.lt_of_lt_of_le hi hdst_al)) hfrL
  have hr_invI : CompactArenaReasonsInv F_cur old_cv.toNat ncv src.toNat dst.toNat inv
      ar_orig arI vals lvl rsns_orig rsnsL ws1 :=
    compactArenaReasonsInv_congr_ar hr_invL hpreL (Nat.le_refl _) hdst_arI
      fun i hi => hpresI i (Or.inl hi) (Nat.lt_of_lt_of_le hi hdst_al)
  have har_tailI : ∀ j, nsrc_nat ≤ j → j < h.arena_len.toNat → arI[j]? = ar_orig[j]? :=
    fun j hj1 hj2 => (hpresI j (Or.inr (Nat.le_trans hd3_ns hj1)) hj2).trans (har_tail j hj1 hj2)
  have hskip : (sat = true ∨ new_sz = 1#32) → Jl (nsrc, dst, fred, irred, redd, ()) mI := fun hsk =>
    hLoopL (nsrc, dst, fred, irred, redd, ()) mI
      (by dsimp only; rw [hnsrc64, hnsrc_to]; exact ap_sub_lt hsrc_lt_ns hnsrc2)
      ⟨by dsimp only; rw [hnsrc64, hnsrc_to]; exact hdst_ns,
       by dsimp only; rw [hnsrc64, hnsrc_to]; exact hnsrc2,
       by dsimp only; rw [hnsrc64, hnsrc_to]; exact hnsrc_mem,
       arI, rsnsL, wvecL, wstkL, wsL, wlL, wuL, nbL, oomL, hwl_le, harI_len, hrsns_len,
       hwv_len, hws_len, hwsL_len, by dsimp only; rw [hnsrc64, hnsrc_to]; exact har_tailI,
       hpreI, hfrI, hbinL,
       by dsimp only; rw [hnsrc64, hnsrc_to]
          refine compactArenaReasonsInv_step_skip hr_invI hpre_r hsrc_ref hnsrc_eq
            fun v hv s hs hv1 hl hrs => ?_
          have hr1 := hreas.1 v hv s hs hv1 hl hrs
          exact hsk.elim (fun hst => Bool.noConfusion (hst.symm.trans hr1.1))
            (fun h1 => absurd (h1 ▸ hr1.2.1) (by decide)),
       hmI⟩
  dsimp only [arenaKeepExpr, arenaKeepSub]
  refine ap_jnz_bool (fun hsat_t => head_wp_jump rfl rfl (hskip (Or.inl hsat_t))) fun hsat_f => ?_
  refine ap_jnz_eqI (fun h0 => ?_) fun hne0 => ?_
  · obtain ⟨_, _, hkl_ent⟩ := hsatI hsat_f
    have hnil : ((arI.drop (dst.toNat + 3)).take new_sz.toNat).map BitVec.toNat = [] := by simp [h0]
    rw [hnil, List.map_nil] at hkl_ent
    exact head_wp_jump rfl rfl <| hJ1 (src, dst, fred, irred, redd, 2#64, ()) mI
      ⟨hdst_al, Or.inr (Or.inl rfl), fun _ => hext_u.2 (unsat_of_entails_nil hkl_ent),
       arI, rsnsL, wvecL, wstkL, wsL, wlL, wuL, nbL, oomL, hwl_le, harI_len, hrsns_len,
       hwv_len, hws_len, hwsL_len, fun h2 => absurd h2 (by dsimp only; decide),
       hpreI, hfrI, hbinL, fun h0' => absurd h0' (by dsimp only; decide), hmI⟩
  refine ap_jnz_eqI (fun h1 => head_wp_jump rfl rfl (hskip (Or.inr h1))) fun hne1 => ?_
  refine ap_jnz_eqI (fun h2 => ?_) fun hne2 => ?_
  · -- Binary clause branch (`new_sz = 2`)
    obtain ⟨hkl_lt, _, hkl_ent⟩ := hsatI hsat_f
    have hns2 : new_sz.toNat = 2 := by rw [h2]; rfl
    have hal_lt : h.arena_len.toNat < 2 ^ 31 :=
      Nat.lt_of_le_of_lt hal_le (Nat.lt_trans hcap_lt (by unfold dimacsBound; decide))
    have hd4_lt : dst.toNat + 4 < arI.length :=
      harI_len.symm ▸ Nat.lt_of_lt_of_le
        (Nat.lt_of_lt_of_le (by rw [hns2]; exact Nat.lt_succ_self _) (Nat.le_trans hd3_ns hnsrc2))
        hal_le
    have hd3_lt : dst.toNat + 3 < arI.length := Nat.lt_of_succ_lt hd4_lt
    have hd4_64 : dst.toNat + 4 < 2 ^ 64 :=
      Nat.lt_trans (harI_len ▸ hd4_lt) (Nat.lt_trans hcap_lt (by unfold dimacsBound; decide))
    have hd3_n : (dst + 3#64).toNat = dst.toNat + 3 :=
      ap_add64 (Nat.lt_of_succ_lt hd4_64)
    have hd4_n : (dst + 4#64).toNat = dst.toNat + 4 := ap_add64 hd4_64
    obtain ⟨hl0_lt, hl1_lt, hl0_7f, hl1_7f, hbw0, hbw1, hkl_ent01, hkl_ent10,
      hfv_mx, hno_other, hforced_bin⟩ :=
      arena_keep_bin_facts hmax_lt hal_lt hcv_le hncv_le hd4_lt hsrc_ref hpre_r hns2 hkl_lt
        hkl_ent (hsat_f ▸ hreas)
    have hmI_ar : (array (t := i32) h.arena arI ⋆
        (Eq ((arenaLoopHdr h wlL wuL nbL oomL).At hp) ⋆ array (t := i8) h.values vals ⋆
         array (t := i32) h.level lvl ⋆ array (t := i32) h.reason rsnsL ⋆
         array (t := i32) h.work_stk1 ws1 ⋆ array (t := i32) h.watch_vec wvecL ⋆
         array (t := i32) h.watch_stk wstkL ⋆ array (t := i32) h.last_learned ll ⋆
         array (t := i32) h.wsort wsL ⋆ F hp (arenaLoopHdr h wlL wuL nbL oomL) ⋆ R)) mI :=
      ap_sep_focus_ar (arenaArrSet_loopHdr ▸ hmI)
    refine ap_addI <| ap_ld32 hd3_n hd3_lt hmI_ar <| ap_addI <| ap_ld32 hd4_n hd4_lt hmI_ar <|
      ap_andI <| ap_orI <| ap_andI <| ap_orI ?_
    let POom : BitVec 64 → BitVec 64 → List (BitVec 32) → List (BitVec 32) → List (BitVec 32) →
        Prop := fun wlO _ wvecO wstkO wsO =>
      wlO.toNat ≤ h.wcap.toNat ∧ wvecO.length = 4 * h.max_vars.toNat ∧
        wstkO.length = h.wcap.toNat ∧ wsO.length = 2 * h.max_vars.toNat ∧
        CompactUnmapBinsOk ncv inv F_cur old_cv.toNat wlO.toNat wvecO wstkO
    refine wp_join_group (ts := []) (fun _ mO =>
      ∃ (wlO wuO : BitVec 64) (wvecO wstkO wsO : List (BitVec 32)),
        POom wlO wuO wvecO wstkO wsO ∧
        (Eq ((arenaLoopHdr h wlO wuO nbL oomL).At hp) ⋆
          ArrSet (arenaLoopHdr h wlO wuO nbL oomL) compactArenaArrs
            (arenaArrVals arI vals lvl rsnsL ws1 wvecO wstkO ll wsO) ⋆
          F hp (arenaLoopHdr h wlO wuO nbL oomL) ⋆ R) mO) ?_ ?_
    · rintro _ ⟨⟩ mO ⟨wlO, wuO, wvecO, wstkO, wsO, ⟨hwlO, hwvO, hwsO, hwsO', hbinO⟩, hmO⟩
      rw [Blocks.get_here]
      refine ap_st_hdr (by decide) (FullHdr.slice_oom (arenaLoopHdr h wlO wuO nbL oomL))
        (FullHdr.set_oom_toBytes _ 1#64) (ap_f1 (ap_f1 hmO)) fun mO' hmO' => head_wp_jump rfl rfl ?_
      rw [arenaLoopHdr_set_oom] at hmO'
      exact hJ1 _ mO' ⟨hdst_al, Or.inr (Or.inr rfl),
        fun h2' => absurd (show (3#64 : BitVec 64) = 2#64 from h2') (by decide),
        arI, rsnsL, wvecO, wstkO, wsO, wlO, wuO, nbL, 1#64, hwlO, harI_len, hrsns_len, hwvO, hwsO,
        hwsO', fun _ => rfl, hpreI, hfrI, hbinO,
        fun h0 => absurd (show (3#64 : BitVec 64) = 0#64 from h0) (by decide),
        arena_frame_upd_loop hF hmO'⟩
    · intro Jo hJo
      refine head_wp_call rfl <| hpush _ mI _ X ⟨arenaLoopHdr h wlL wuL nbL oomL,
        arenaArrVals arI vals lvl rsnsL ws1 wvecL wstkL ll wsL, R, hmax_lt, hcap_lt, hwc_lt,
        hcur.symm ▸ hcv_le, hal_le, hwl_le,
        ap_arr_lens_ok harI_len hvals_len hlvl_len hrsns_len hws1_len hwv_len hws_len hll_len
          hwsL_len, hcur.symm ▸ hbinL.layout, fun _ => hbw0, fun hc => absurd hc (by decide),
        hmI, fun ok0 wl0 wu0 wvec0 wstk0 ws0 m0 hp0 hm0 => ?_⟩
      dsimp only [Arg.val] at hp0 hm0
      have hbin0' : CompactUnmapBinsOk ncv inv F_cur old_cv.toNat wl0.toNat wvec0 wstk0 :=
        hcur.symm ▸ compactArena_push_watch_bins_ok (h := arenaLoopHdr h wlL wuL nbL oomL)
          (inv := inv) (F_cur := F_cur) (hncv := hcur.symm ▸ hncv_le)
          hl0_lt hl1_lt hl1_7f hkl_ent01 (hcur ▸ hbinL) hp0
      have hpo0 : POom wl0 wu0 wvec0 wstk0 ws0 :=
        ⟨hp0.1, hp0.2.1, hp0.2.2.1, hp0.2.2.2.1, hbin0'⟩
      refine head_wp_jnz rfl (fun _ => ?_)
        (fun _ => head_wp_jump rfl rfl (hJo _ m0 ⟨wl0, wu0, wvec0, wstk0, ws0, hpo0, hm0⟩))
      refine head_wp_call rfl <| hpush _ m0 _ X ⟨arenaLoopHdr h wl0 wu0 nbL oomL,
        arenaArrVals arI vals lvl rsnsL ws1 wvec0 wstk0 ll ws0, R, hmax_lt, hcap_lt, hwc_lt,
        hcur.symm ▸ hcv_le, hal_le, hp0.1,
        ap_arr_lens_ok harI_len hvals_len hlvl_len hrsns_len hws1_len hp0.2.1 hp0.2.2.1 hll_len
          hp0.2.2.2.1, hcur.symm ▸ hbin0'.layout, fun _ => hbw1, fun hc => absurd hc (by decide),
        hm0, fun ok1 wl1 wu1 wvec1 wstk1 ws1_new m1 hp1 hm1 => ?_⟩
      dsimp only [Arg.val] at hp1 hm1
      change (Eq ((arenaLoopHdr h wl1 wu1 nbL oomL).At hp) ⋆
        ArrSet (arenaLoopHdr h wl1 wu1 nbL oomL) compactArenaArrs
          (arenaArrVals arI vals lvl rsnsL ws1 wvec1 wstk1 ll ws1_new) ⋆
        F hp (arenaLoopHdr h wl1 wu1 nbL oomL) ⋆ R) m1 at hm1
      have hbin1' : CompactUnmapBinsOk ncv inv F_cur old_cv.toNat wl1.toNat wvec1 wstk1 :=
        hcur.symm ▸ compactArena_push_watch_bins_ok (h := arenaLoopHdr h wl0 wu0 nbL oomL)
          (inv := inv) (F_cur := F_cur) (hncv := hcur.symm ▸ hncv_le)
          hl1_lt hl0_lt hl0_7f hkl_ent10 (hcur ▸ hbin0') hp1
      have hpo1 : POom wl1 wu1 wvec1 wstk1 ws1_new :=
        ⟨hp1.1, hp1.2.1, hp1.2.2.1, hp1.2.2.2.1, hbin1'⟩
      refine head_wp_jnz rfl (fun _ => ?_)
        (fun _ => head_wp_jump rfl rfl (hJo _ m1 ⟨wl1, wu1, wvec1, wstk1, ws1_new, hpo1, hm1⟩))
      rw [arenaArrSet_loopHdr, ap_sep_hdr_rsn_iff] at hm1
      refine wp_join_group (ts := []) (fun _ mB =>
        ∃ rsnsB : List (BitVec 32), rsnsB.length = h.max_vars.toNat ∧
          rsnsB = (if forced_v ≠ 0xFFFFFFFF#32 ∧ other_old ≠ 0xFFFFFFFF#32 then
            rsnsL.set forced_v.toNat ((other_old &&& 0x7FFFFFFF#32) ||| 0x80000000#32)
          else rsnsL) ∧
          (Eq ((arenaLoopHdr h wl1 wu1 nbL oomL).At hp) ⋆ array (t := i32) h.reason rsnsB ⋆
            (array (t := i32) h.arena arI ⋆ array (t := i8) h.values vals ⋆
             array (t := i32) h.level lvl ⋆ array (t := i32) h.work_stk1 ws1 ⋆
             array (t := i32) h.watch_vec wvec1 ⋆ array (t := i32) h.watch_stk wstk1 ⋆
             array (t := i32) h.last_learned ll ⋆ array (t := i32) h.wsort ws1_new ⋆
             F hp (arenaLoopHdr h wl1 wu1 nbL oomL) ⋆ R)) mB) ?_ ?_
      · rintro _ ⟨⟩ mB ⟨rsnsB, hrsnsB_len, hrsnsB_eq, hmB⟩
        rw [Blocks.get_here]
        refine ap_ld_hdr (by decide) (FullHdr.slice_num_binary (arenaLoopHdr h wl1 wu1 nbL oomL))
          (ap_f1 hmB) <| ap_addI <| ap_st_hdr (by decide)
            (FullHdr.slice_num_binary (arenaLoopHdr h wl1 wu1 nbL oomL))
            (FullHdr.set_num_binary_toBytes _ (nbL + 1#64)) (ap_f1 hmB) fun m' hm' =>
          head_wp_jump rfl rfl ?_
        rw [arenaLoopHdr_set_nb] at hm'
        have hm'' := ap_u1 hm'
        rw [← ap_sep_hdr_rsn_iff, ← arenaArrSet_loopHdr (wl := wl1) (wu := wu1) (nb := nbL)
          (oom := oomL)] at hm''
        exact hLoopL _ m'
          (by change h.arena_len.toNat - nsrc.toNat < _; rw [hnsrc64, hnsrc_to]
              exact ap_sub_lt hsrc_lt_ns hnsrc2)
          ⟨by change dst.toNat ≤ nsrc.toNat; rw [hnsrc64, hnsrc_to]; exact hdst_ns,
           by change nsrc.toNat ≤ h.arena_len.toNat; rw [hnsrc64, hnsrc_to]; exact hnsrc2,
           by change nsrc.toNat = _ ∨ nsrc.toNat ∈ _; rw [hnsrc64, hnsrc_to]; exact hnsrc_mem,
           arI, rsnsB, wvec1, wstk1, ws1_new, wl1, wu1, nbL + 1#64, oomL, hp1.1, harI_len,
           hrsnsB_len, hp1.2.1, hp1.2.2.1, hp1.2.2.2.1,
           by change ∀ j, nsrc.toNat ≤ j → _; rw [hnsrc64, hnsrc_to]; exact har_tailI,
           hpreI, hfrI, hbin1',
           by change CompactArenaReasonsInv _ _ _ nsrc.toNat _ _ _ _ _ _ _ _ _
              rw [hnsrc64, hnsrc_to]
              exact compactArenaReasonsInv_step_bin hr_invI hpre_r hal_lt
                (hrsns_len.symm ▸ hcv_le) hsrc_ref hnsrc_eq hno_other hforced_bin hrsnsB_eq,
           arena_frame_upd_loop hF (ap_f1 (ap_f1 hm''))⟩
      · intro _ hJs
        refine ap_jnz_neI (fun hfn => ?_)
          (fun hfe => head_wp_jump rfl rfl (hJs _ m1 ⟨rsnsL, hrsns_len,
            (ite_eq_right_iff.mpr fun ⟨hf, _⟩ => absurd hfe hf).symm, hm1⟩))
        refine ap_jnz_neI (fun ho_ne => ?_)
          (fun hoe => head_wp_jump rfl rfl (hJs _ m1 ⟨rsnsL, hrsns_len,
            (ite_eq_right_iff.mpr fun ⟨_, ho⟩ => absurd hoe ho).symm, hm1⟩))
        have hfv_lt : forced_v.toNat < rsnsL.length := hrsns_len.symm ▸ hfv_mx hfn
        exact ap_z32 <| ap_mul4 <| ap_addV <| ap_andI <| ap_orI <|
          ap_st32_at rfl (ap_z64 forced_v) hfv_lt (ap_f2 hm1) fun mB hmB =>
          head_wp_jump rfl rfl (hJs _ mB ⟨_, List.length_set.trans hrsns_len,
            (ite_eq_left_iff.mpr fun h => absurd ⟨hfn, ho_ne⟩ h).symm, ap_u2 hmB⟩)
  · -- Large clause branch (`new_sz ≥ 3`)
    obtain ⟨hkl_lt, hkl_nd, hkl_ent⟩ := hsatI hsat_f
    have hns3 : 3 ≤ new_sz.toNat := bv32_ge3_of_ne hne0 hne1 hne2
    obtain ⟨hd_fit, hd3_eq, hdec, hd_nsrc, hfv_mx, harW_len, har_tailW,
      hpreW, hfr_dstW, hfr_keepW, hr_step⟩ :=
      arena_keep_large_facts hcap_lt hcv_le hal_le harI_len hrsns_len hd_le hsrc_ref hfit_src
        hnsrc1 hnsrc2 hnsrc_eq hng har_tailI hpreI hfrI hpre_r hr_invI hns3 hns_le
        hkl_lt hkl_nd hkl_ent (hsat_f ▸ hreas)
    rw [arenaArrSet_loopHdr, ap_sep_ar_rsn_iff] at hmI
    refine wp_join_group (ts := []) (fun _ mR =>
      ∃ rsnsR : List (BitVec 32), rsnsR.length = h.max_vars.toNat ∧
        rsnsR = (if forced_v ≠ 0xFFFFFFFF#32 then
          rsnsL.set forced_v.toNat (BitVec.ofNat 32 dst.toNat) else rsnsL) ∧
        (array (t := i32) h.arena arI ⋆ array (t := i32) h.reason rsnsR ⋆
          (Eq ((arenaLoopHdr h wlL wuL nbL oomL).At hp) ⋆ array (t := i8) h.values vals ⋆
           array (t := i32) h.level lvl ⋆ array (t := i32) h.work_stk1 ws1 ⋆
           array (t := i32) h.watch_vec wvecL ⋆ array (t := i32) h.watch_stk wstkL ⋆
           array (t := i32) h.last_learned ll ⋆ array (t := i32) h.wsort wsL ⋆
           F hp (arenaLoopHdr h wlL wuL nbL oomL) ⋆ R)) mR) ?_ ?_
    · rintro _ ⟨⟩ mR ⟨rsnsR, hrsnsR_len, hrsnsR_eq, hmR⟩
      rw [Blocks.get_here]
      have hd2_lt : dst.toNat + 2 < arI.length :=
        harI_len.symm ▸ Nat.lt_of_lt_of_le (Nat.lt_succ_self _)
          (Nat.le_trans (Nat.le_add_right _ _) hd_fit)
      have hd1_lt : dst.toNat + 1 < arI.length := Nat.lt_of_succ_lt hd2_lt
      have hd0_lt : dst.toNat < arI.length := Nat.lt_of_succ_lt hd1_lt
      have hd2_64 : dst.toNat + 2 < 2 ^ 64 :=
        Nat.lt_trans (harI_len ▸ hd2_lt) (Nat.lt_trans hcap_lt (by unfold dimacsBound; decide))
      refine ap_mul4 <| ap_addV <| head_wp_or rfl rfl <| head_wp_not_bits rfl <|
        head_wp_and rfl rfl <| ap_st32_at rfl rfl hd0_lt (ap_f1 hmR) fun m1 hm1 =>
        ap_addI <| ap_st32 (ap_add64 (Nat.lt_of_succ_lt hd2_64)) (List.length_set.symm ▸ hd1_lt) hm1
          fun m2 hm2 => ap_addI <|
        ap_st32 (ap_add64 hd2_64) (List.length_set.symm ▸ List.length_set.symm ▸ hd2_lt) hm2
          fun mW hmW => ?_
      refine wp_join_group (ts := [i64, i64, i64])
        (fun xs mx => mW = mx ∧ (xs.1 = dst ∨ xs.1 = fred)) ?_ ?_
      · rintro _ ⟨fred', irred', redd', ⟨⟩⟩ mx ⟨rfl, hfr_c⟩
        rw [Blocks.get_here]; dsimp only at hfr_c ⊢
        have hmW' := ap_u1 hmW
        rw [← ap_sep_ar_rsn_iff, ← arenaArrSet_loopHdr (wl := wlL) (wu := wuL) (nb := nbL)
          (oom := oomL)] at hmW'
        exact ap_addI <| ap_z32 <| ap_addV <| head_wp_jump rfl rfl <|
          hLoopL (nsrc, dst + 3#64 + new_sz.setWidth 64, fred', irred', redd', ()) mW
            (by dsimp only; rw [hnsrc64, hnsrc_to]; exact hdec)
            ⟨by dsimp only; rw [hd3_eq, hnsrc64, hnsrc_to]; exact hd_nsrc,
             by dsimp only; rw [hnsrc64, hnsrc_to]; exact hnsrc2,
             by dsimp only; rw [hnsrc64, hnsrc_to]; exact hnsrc_mem,
             _, rsnsR, wvecL, wstkL, wsL, wlL, wuL, nbL, oomL, hwl_le, harW_len, hrsnsR_len,
             hwv_len, hws_len, hwsL_len, by dsimp only; rw [hnsrc64, hnsrc_to]; exact har_tailW,
             by dsimp only; rw [hd3_eq]; exact hpreW,
             by dsimp only; rw [hd3_eq]; exact hfr_c.elim (· ▸ hfr_dstW) (· ▸ hfr_keepW),
             hbinL, by dsimp only; rw [hd3_eq, hnsrc64, hnsrc_to]; exact hr_step rsnsR hrsnsR_eq,
             hmW'⟩
      · intro _ hCnt
        refine ap_andI <| ap_jnz_neI (fun _ => ?_)
          (fun _ => ap_addI <| head_wp_jump rfl rfl (hCnt _ mW ⟨rfl, Or.inr rfl⟩))
        refine wp_join_group (ts := [i64]) (fun xs mx => mW = mx ∧ (xs.1 = dst ∨ xs.1 = fred))
          (fun _ xs mx ⟨rfl, hfr1⟩ => by
            rw [Blocks.get_here]; dsimp only at hfr1 ⊢
            exact ap_addI <| head_wp_jump rfl rfl (hCnt _ mW ⟨rfl, hfr1⟩)) ?_
        intro _ hFr
        exact ap_jnz_eqI (fun _ => head_wp_jump rfl rfl (hFr _ mW ⟨rfl, Or.inl rfl⟩))
          (fun _ => head_wp_jump rfl rfl (hFr _ mW ⟨rfl, Or.inr rfl⟩))
    · intro _ hJs
      refine ap_jnz_neI (fun hfn => ?_)
        (fun hfe => head_wp_jump rfl rfl (hJs _ mI ⟨rsnsL, hrsns_len,
          (ite_eq_right_iff.mpr fun hf => absurd hfe hf).symm, hmI⟩))
      have hfv_lt : forced_v.toNat < rsnsL.length := hrsns_len.symm ▸ hfv_mx hfn
      exact ap_z32 <| ap_mul4 <| ap_addV <| ap_t32 <|
        ap_st32_at rfl (ap_z64 forced_v) hfv_lt (ap_f2 hmI) fun mR hmR =>
        head_wp_jump rfl rfl (hJs _ mR ⟨_, List.length_set.trans hrsns_len,
          by rw [bv64_sw32_eq_ofNat dst]; exact (ite_eq_left_iff.mpr fun h => absurd hfn h).symm,
          ap_u2 hmR⟩)

/-! ## 5. Inner Literal Remapping & Filtering Invariant (`arenaInnerExpr`) -/

private theorem arena_inner_post_step {arI arI' : List (BitVec 32)} {dst i new_sz ncv : Nat}
    {old_cv : Nat} {inv : List (BitVec 32)} {F_cur : List (List Nat)}
    {olits : List Nat} {lvl : List (BitVec 32)} {lnew lit : BitVec 32}
    (harI_len : dst + 3 + new_sz < arI.length) (harI' : arI' = arI.set (dst + 3 + new_sz) lnew)
    (hol_nd : (olits.map (· / 2)).Nodup)
    (htake_succ : olits.take (i + 1) = olits.take i ++ [lit.toNat])
    (hjl : ∀ j < new_sz, (arI[dst + 3 + j]?.getD 0#32).toNat < 2 * ncv)
    (hndK : ((((arI.drop (dst + 3)).take new_sz).map BitVec.toNat).map (· / 2)).Nodup)
    (hcovK : ∀ x ∈ ((arI.drop (dst + 3)).take new_sz).map BitVec.toNat,
      x / 2 < ncv ∧ (inv[x / 2]?.getD 0#32).toNat ∈ (olits.take i).map (· / 2))
    (hsubK : ∀ l ∈ olits.take i,
      l ∈ (((arI.drop (dst + 3)).take new_sz).map BitVec.toNat).map (compactUnmapLit inv) ∨
      (l < 2 * old_cv ∧ (lvl[l / 2]?.getD 0#32).toNat = 0 ∧
        (cnfOfClauses F_cur).EntailsClause (cnfClause [l ^^^ 1])))
    (hlnew_lt : lnew.toNat < 2 * ncv)
    (hinv_new : (inv[lnew.toNat / 2]?.getD 0#32).toNat = lit.toNat / 2)
    (hum_new : compactUnmapLit inv lnew.toNat = lit.toNat)
    (hinv_inj : ∀ {n1 n2}, n1 < ncv → n2 < ncv →
      (inv[n1]?.getD 0#32).toNat = (inv[n2]?.getD 0#32).toNat → n1 = n2) :
    let kept' := ((arI'.drop (dst + 3)).take (new_sz + 1)).map BitVec.toNat
    (∀ j < new_sz + 1, (arI'[dst + 3 + j]?.getD 0#32).toNat < 2 * ncv) ∧
    (kept'.map (· / 2)).Nodup ∧
    (∀ x ∈ kept', x / 2 < ncv ∧ (inv[x / 2]?.getD 0#32).toNat ∈ (olits.take (i + 1)).map (· / 2)) ∧
    ∀ l ∈ olits.take (i + 1), l ∈ kept'.map (compactUnmapLit inv) ∨
      (l < 2 * old_cv ∧ (lvl[l / 2]?.getD 0#32).toNat = 0 ∧
        (cnfOfClauses F_cur).EntailsClause (cnfClause [l ^^^ 1])) := by
  intro kept'
  have hkept' :
      kept' = ((arI.drop (dst + 3)).take new_sz).map BitVec.toNat ++ [lnew.toNat] := by
    dsimp only [kept']
    have hlen_pre : (arI'.drop (dst + 3)).take new_sz = (arI.drop (dst + 3)).take new_sz := by
      refine List.ext_getElem (by simp [harI']) fun j hj _ => ?_
      simp only [List.length_take, List.length_drop, harI', List.length_set] at hj
      have hj_ns : j < new_sz := Nat.lt_of_lt_of_le hj (Nat.min_le_left _ _)
      have hdj : dst + 3 + j < arI.length :=
        Nat.lt_trans (Nat.add_lt_add_left hj_ns _) harI_len
      rw [List.getElem_take, List.getElem_drop, List.getElem_take, List.getElem_drop]
      apply Option.some.inj
      rw [← List.getElem?_eq_getElem (by simp only [harI', List.length_set]; exact hdj),
        ← List.getElem?_eq_getElem hdj, harI',
        List.getElem?_set_ne (Nat.ne_of_gt (Nat.add_lt_add_left hj_ns _))]
    have hdt := drop_take_succ (xs := arI') (off := dst + 3) (n := new_sz)
      (by simp only [harI', List.length_set]; exact harI_len)
    rw [hdt, hlen_pre, List.map_append, List.map_singleton]; congr 2
    have hset : arI'[dst + 3 + new_sz]'(by simp only [harI', List.length_set]; exact harI_len) =
        lnew := by simp only [harI']; exact List.getElem_set_self _
    exact congrArg BitVec.toNat hset
  refine ⟨fun j hj => ?_, ?_, fun x hx => ?_, fun l hl => ?_⟩
  · by_cases hjn : j = new_sz
    · subst hjn; rw [harI', List.getElem?_set_self harI_len, Option.getD_some]; exact hlnew_lt
    · have hj_lt : j < new_sz := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hj) hjn
      rw [harI', List.getElem?_set_ne (Nat.ne_of_gt (Nat.add_lt_add_left hj_lt _))]
      exact hjl j hj_lt
  · rw [hkept']
    refine nodup_unmap_kept (fun x hx => (hcovK x hx).1) hndK (ap_div2_lt hlnew_lt) hinv_new
      (fun hn1 hn2 heq => hinv_inj hn1 hn2 heq) ?_
    intro hmem_in; rw [List.mem_map] at hmem_in; obtain ⟨x, hx, hxe⟩ := hmem_in
    have hxo := (hcovK x hx).2
    rw [hxe, List.mem_map] at hxo; obtain ⟨y, hy, hye⟩ := hxo
    have hnd_take : ((olits.take (i + 1)).map (· / 2)).Nodup :=
      List.Pairwise.sublist (List.Sublist.map _ (List.take_sublist _ _)) hol_nd
    rw [htake_succ, List.map_append, List.map_singleton, List.nodup_append] at hnd_take
    exact hnd_take.2.2 _ (List.mem_map_of_mem hy) _ (List.mem_singleton.mpr rfl) hye
  · rw [hkept', List.mem_append, List.mem_singleton] at hx
    rcases hx with hx | rfl
    · obtain ⟨h1, h2⟩ := hcovK x hx
      refine ⟨h1, ?_⟩; rw [htake_succ, List.map_append]; exact List.mem_append_left _ h2
    · refine ⟨ap_div2_lt hlnew_lt, ?_⟩
      rw [hinv_new, htake_succ, List.map_append, List.map_singleton]
      exact List.mem_append_right _ (List.mem_singleton.mpr rfl)
  · rw [htake_succ, List.mem_append, List.mem_singleton] at hl
    rcases hl with hl | rfl
    · rcases hsubK l hl with hin | hunit
      · rw [hkept', List.map_append]; exact Or.inl (List.mem_append_left _ hin)
      · exact Or.inr hunit
    · left; rw [hkept', List.map_append, List.map_singleton]
      exact List.mem_append_right _ (List.mem_singleton.mpr hum_new.symm)

private def InnerReasonInv (old_cv src : Nat) (hdr : BitVec 32)
    (olits : List Nat) (vals : List (BitVec 8)) (lvl rsns_orig : List (BitVec 32))
    (i new_sz : Nat) (keptU : List Nat) (forced_v other_old : BitVec 32) : Prop :=
  (∀ nq ∈ keptU, nq ∈ olits.take i) ∧
  (∀ nq ∈ keptU, ¬ ((lvl[nq / 2]?.getD 0#32).toNat = 0 ∧ vals[nq]?.getD 0#8 = 0xFF#8)) ∧
  (forced_v = 0xFFFFFFFF#32 →
    ∀ l ∈ olits.take i, ∀ v < old_cv, ∀ s < 2, l = 2 * v + s →
      vals[l]?.getD 0#8 = 1#8 → 0 < (lvl[v]?.getD 0#32).toNat →
      (rsns_orig[v]?.getD 0xFFFFFFFF#32).toNat = src → False) ∧
  ((hdr &&& 0x200000#32) ≠ 0#32 → 1 ≤ new_sz → forced_v = 0xFFFFFFFF#32 →
    other_old ≠ 0xFFFFFFFF#32 ∧ other_old.toNat ∈ keptU) ∧
  (forced_v ≠ 0xFFFFFFFF#32 →
    ∃ s < 2, forced_v.toNat < old_cv ∧
      vals[2 * forced_v.toNat + s]?.getD 0#8 = 1#8 ∧
      0 < (lvl[forced_v.toNat]?.getD 0#32).toNat ∧
      (rsns_orig[forced_v.toNat]?.getD 0xFFFFFFFF#32).toNat = src ∧
      (2 * forced_v.toNat + s) ∈ keptU ∧
      (∀ nq ∈ keptU, nq = 2 * forced_v.toNat + s ∨
        (0 < (lvl[nq / 2]?.getD 0#32).toNat ∧ nq ≠ 2 * forced_v.toNat + s)) ∧
      (2 ≤ new_sz →
        other_old ≠ 0xFFFFFFFF#32 ∧ other_old.toNat ∈ keptU ∧
        other_old.toNat ≠ 2 * forced_v.toNat + s))

private theorem arena_inner_sat_no_reason {old_cv src alen : Nat}
    {inv ar_orig : List (BitVec 32)} {vals : List (BitVec 8)}
    {lvl rsns_orig ws1 : List (BitVec 32)} {new_sz : Nat} {keptU : List Nat}
    {forced_v other_old : BitVec 32} {lit : Nat}
    (hpre_r : CompactReasonPre old_cv alen ar_orig vals lvl rsns_orig ws1)
    (hal_lt : alen < 2 ^ 31) (hsrc_lt : src < alen) (hlit_mem : lit ∈ arenaClauseLits ar_orig src)
    (hfail : ((lvl[lit / 2]?.getD 0#32).toNat = 0 ∧ vals[lit]?.getD 0#8 = 1#8) ∨
      ((ws1[lit / 2]?.getD 0xFFFFFFFF#32) = 0xFFFFFFFF#32 ∧
        ¬ ((lvl[lit / 2]?.getD 0#32).toNat = 0 ∧ vals[lit]?.getD 0#8 = 0xFF#8))) :
    ArenaInnerReasonPost old_cv src inv ar_orig vals lvl rsns_orig true
      new_sz keptU forced_v other_old := by
  refine ⟨fun v hv s hs hv1 hl0 hrs => False.elim ?_, fun hf => Bool.noConfusion hf⟩
  obtain ⟨hrs_ne, hrs_bit⟩ := rsns_ne_ff_msb0 hrs (Nat.lt_trans hsrc_lt hal_lt)
  obtain ⟨_, hws_v, _, _, _, hp_mem, hq_all, _⟩ := hpre_r v hv s hs hv1 hl0 hrs_ne hrs_bit
  rw [hrs] at hp_mem hq_all
  rcases hfail with ⟨hl0_lit, hv1_lit⟩ | ⟨hws_lit, hnskip⟩
  · by_cases heq : lit = 2 * v + s
    · subst heq; rw [div2_eq_of_eq hs rfl] at hl0_lit; exact Nat.ne_of_gt hl0 hl0_lit
    · have hff := (hq_all lit hlit_mem heq).1; rw [hv1_lit] at hff; cases hff
  · by_cases heq : lit = 2 * v + s
    · subst heq; rw [div2_eq_of_eq hs rfl] at hws_lit; exact hws_v hws_lit
    · obtain ⟨hq_val, hq_lvl⟩ := hq_all lit hlit_mem heq
      exact hq_lvl.elim (fun h0 => hnskip ⟨h0, hq_val⟩) fun ⟨hws_ne, _⟩ => hws_ne hws_lit

private theorem arena_inner_reason_skip {old_cv src : Nat} {hdr : BitVec 32}
    {olits : List Nat} {vals : List (BitVec 8)} {lvl rsns_orig : List (BitVec 32)}
    {i new_sz : Nat} {keptU : List Nat} {forced_v other_old lit : BitVec 32}
    (hinv : InnerReasonInv old_cv src hdr olits vals lvl rsns_orig i new_sz keptU forced_v
      other_old)
    (htake_succ : olits.take (i + 1) = olits.take i ++ [lit.toNat])
    (_hlvl0 : (lvl[lit.toNat / 2]?.getD 0#32).toNat = 0)
    (hvalff : vals[lit.toNat]?.getD 0#8 = 0xFF#8) :
    InnerReasonInv old_cv src hdr olits vals lvl rsns_orig (i + 1) new_sz keptU
      forced_v other_old := by
  refine ⟨fun nq hnq => ?_, hinv.2.1, fun hfn l hl v hv s hs heq hv1 hl0 hrs => ?_,
    hinv.2.2.2.1, hinv.2.2.2.2⟩
  · rw [htake_succ]; exact List.mem_append_left _ (hinv.1 nq hnq)
  · rw [htake_succ, List.mem_append, List.mem_singleton] at hl
    rcases hl with hl | rfl
    · exact hinv.2.2.1 hfn l hl v hv s hs heq hv1 hl0 hrs
    · rw [hvalff] at hv1; cases hv1

private theorem arena_inner_reason_keep {old_cv src alen : Nat} {hdr : BitVec 32}
    {olits : List Nat} {ar_orig : List (BitVec 32)} {vals : List (BitVec 8)}
    {lvl rsns_orig ws1 : List (BitVec 32)} {i new_sz : Nat} {keptU : List Nat}
    {forced_v other_old lit fv' oo' : BitVec 32}
    (hinv : InnerReasonInv old_cv src hdr olits vals lvl rsns_orig i new_sz keptU forced_v
      other_old)
    (hpre_r : CompactReasonPre old_cv alen ar_orig vals lvl rsns_orig ws1)
    (hal_lt : alen < 2 ^ 31) (hsrc_lt : src < alen) (hcv_lt : old_cv < 2 ^ 30)
    (hol_eq : olits = arenaClauseLits ar_orig src) (hhdr_eq : hdr = ar_orig[src]?.getD 0#32)
    (hol_nd : (olits.map (· / 2)).Nodup)
    (htake_succ : olits.take (i + 1) = olits.take i ++ [lit.toNat])
    (hlit_lt : lit.toNat < 2 * old_cv)
    (hnot_skip : ¬ ((lvl[lit.toNat / 2]?.getD 0#32).toNat = 0 ∧ vals[lit.toNat]?.getD 0#8 = 0xFF#8))
    (hbranch : (fv', oo') =
      if (hdr &&& 0x200000#32) = 0#32 then (forced_v, other_old)
      else if vals[lit.toNat]?.getD 0#8 = 1#8 ∧
          0 < (lvl[lit.toNat / 2]?.getD 0#32).toNat ∧
          (rsns_orig[lit.toNat / 2]?.getD 0xFFFFFFFF#32).toNat = src
      then (lit >>> (1 : Nat), other_old) else (forced_v, lit)) :
    InnerReasonInv old_cv src hdr olits vals lvl rsns_orig (i + 1) (new_sz + 1)
      (keptU ++ [lit.toNat]) fv' oo' := by
  have hkept_sub' : ∀ nq ∈ keptU ++ [lit.toNat], nq ∈ olits.take (i + 1) := by
    intro nq hnq; rw [htake_succ, List.mem_append, List.mem_singleton]
    rw [List.mem_append, List.mem_singleton] at hnq
    exact hnq.elim (fun h => Or.inl (hinv.1 nq h)) Or.inr
  have hkept_pos' : ∀ nq ∈ keptU ++ [lit.toNat],
      ¬ ((lvl[nq / 2]?.getD 0#32).toNat = 0 ∧ vals[nq]?.getD 0#8 = 0xFF#8) := by
    intro nq hnq; rw [List.mem_append, List.mem_singleton] at hnq
    exact hnq.elim (hinv.2.1 nq) fun h => h ▸ hnot_skip
  have hlit_ne_ff : lit ≠ 0xFFFFFFFF#32 :=
    bv32_ne_ff_of_lt hlit_lt (Nat.le_of_lt (Nat.lt_of_lt_of_le
      (Nat.mul_lt_mul_of_pos_left hcv_lt (by decide)) (by decide)))
  have hlit_lt_prev : ∀ nq ∈ keptU, nq / 2 ≠ lit.toNat / 2 := by
    intro nq hnq heq
    have hm1 := hinv.1 nq hnq
    have hnd_take : ((olits.take (i + 1)).map (· / 2)).Nodup :=
      List.Pairwise.sublist (List.Sublist.map _ (List.take_sublist _ _)) hol_nd
    rw [htake_succ, List.map_append, List.map_singleton, List.nodup_append] at hnd_take
    exact hnd_take.2.2 _ (List.mem_map_of_mem hm1) _ (List.mem_singleton.mpr rfl) heq
  by_cases hhdr0 : (hdr &&& 0x200000#32) = 0#32
  · simp only [hhdr0, ↓reduceIte] at hbranch
    obtain ⟨hfv_eq, hoo_eq⟩ := Prod.mk.inj hbranch; rw [hfv_eq, hoo_eq]
    refine ⟨hkept_sub', hkept_pos', fun hfn l hl v hv s hs heq hv1 hl0 hrs => ?_,
      fun hnz => absurd hhdr0 hnz, fun hne => ?_⟩
    · rw [htake_succ, List.mem_append, List.mem_singleton] at hl
      rcases hl with hl | rfl
      · exact hinv.2.2.1 hfn l hl v hv s hs heq hv1 hl0 hrs
      · obtain ⟨hrs_ne, hrs_bit⟩ := rsns_ne_ff_msb0 hrs (Nat.lt_trans hsrc_lt hal_lt)
        obtain ⟨_, _, _, _, hbit_hdr, _⟩ := hpre_r v hv s hs (by rwa [← heq]) hl0 hrs_ne hrs_bit
        rw [hrs] at hbit_hdr; exact hbit_hdr (by unfold arenaHdr; rw [← hhdr_eq]; exact hhdr0)
    · obtain ⟨_, _, hf_lt, hvf, hlf, hrsf, _⟩ := hinv.2.2.2.2 hne
      obtain ⟨hrs_ne, hrs_bit⟩ := rsns_ne_ff_msb0 hrsf (Nat.lt_trans hsrc_lt hal_lt)
      obtain ⟨_, _, _, _, hbit_hdr, _⟩ := hpre_r forced_v.toNat hf_lt _ ‹_› hvf hlf hrs_ne hrs_bit
      rw [hrsf] at hbit_hdr
      exact absurd (by unfold arenaHdr; rw [← hhdr_eq]; exact hhdr0) hbit_hdr
  · simp only [hhdr0, ↓reduceIte] at hbranch
    by_cases hhit0 : vals[lit.toNat]?.getD 0#8 = 1#8 ∧
        0 < (lvl[lit.toNat / 2]?.getD 0#32).toNat ∧
        (rsns_orig[lit.toNat / 2]?.getD 0xFFFFFFFF#32).toNat = src
    · simp only [hhit0] at hbranch
      have hhit : (hdr &&& 0x200000#32) ≠ 0#32 ∧ vals[lit.toNat]?.getD 0#8 = 1#8 ∧
          0 < (lvl[lit.toNat / 2]?.getD 0#32).toNat ∧
          (rsns_orig[lit.toNat / 2]?.getD 0xFFFFFFFF#32).toNat = src := ⟨hhdr0, hhit0⟩
      obtain ⟨hfv_eq, hoo_eq⟩ := Prod.mk.inj hbranch; rw [hfv_eq, hoo_eq]
      have hfv_not_already : forced_v = 0xFFFFFFFF#32 := Classical.byContradiction fun hne => by
        obtain ⟨sf, hsf, hf_lt, hvf, hlf, hrsf, hmem_f, _⟩ := hinv.2.2.2.2 hne
        obtain ⟨hrs_ne, hrs_bit⟩ := rsns_ne_ff_msb0 hrsf (Nat.lt_trans hsrc_lt hal_lt)
        obtain ⟨_, _, _, _, _, _, hq_all, _⟩ :=
          hpre_r forced_v.toNat hf_lt sf hsf hvf hlf hrs_ne hrs_bit
        rw [hrsf, ← hol_eq] at hq_all
        have hlit_ol : lit.toNat ∈ olits :=
          List.mem_of_mem_take
            (by rw [htake_succ]; exact List.mem_append_right _ (List.mem_singleton.mpr rfl))
        have hne_q : lit.toNat ≠ 2 * forced_v.toNat + sf :=
          fun heq => hlit_lt_prev (2 * forced_v.toNat + sf) hmem_f (congrArg (· / 2) heq.symm)
        have hff := (hq_all lit.toNat hlit_ol hne_q).1; rw [hhit.2.1] at hff; cases hff
      have hshr_nat : (lit >>> (1 : Nat)).toNat = lit.toNat / 2 := bv32_shr1_toNat lit
      have hlit_div_lt : lit.toNat / 2 < old_cv := ap_div2_lt hlit_lt
      have hshr_ne : (lit >>> (1 : Nat)) ≠ 0xFFFFFFFF#32 :=
        bv32_ne_ff_of_lt (hshr_nat ▸ hlit_div_lt) (Nat.le_trans (Nat.le_of_lt hcv_lt) (by decide))
      obtain ⟨hrs_ne, hrs_bit⟩ := rsns_ne_ff_msb0 hhit.2.2.2 (Nat.lt_trans hsrc_lt hal_lt)
      have hmod_lt : lit.toNat % 2 < 2 := Nat.mod_lt _ (by decide)
      have h2m : 2 * (lit.toNat / 2) + lit.toNat % 2 = lit.toNat := Nat.div_add_mod lit.toNat 2
      obtain ⟨_, _, _, _, _, _, hq_all, _⟩ := hpre_r (lit.toNat / 2) hlit_div_lt (lit.toNat % 2)
        hmod_lt (by rw [h2m]; exact hhit.2.1) hhit.2.2.1 hrs_ne hrs_bit
      rw [hhit.2.2.2, ← hol_eq] at hq_all
      refine ⟨hkept_sub', hkept_pos', fun h => absurd h hshr_ne, fun _ _ h => absurd h hshr_ne,
        fun _ => ?_⟩
      refine ⟨lit.toNat % 2, hmod_lt, hlit_div_lt, by rw [hshr_nat, h2m]; exact hhit.2.1,
        by rw [hshr_nat]; exact hhit.2.2.1, by rw [hshr_nat]; exact hhit.2.2.2,
        by rw [hshr_nat, h2m]; simp, fun nq hnq => ?_, fun h2 => ?_⟩
      · rw [List.mem_append, List.mem_singleton] at hnq
        rcases hnq with hnq | rfl
        · have hnq_ne : nq ≠ lit.toNat :=
            fun heq => hlit_lt_prev nq hnq (congrArg (· / 2) heq)
          have hnq_ol : nq ∈ olits := List.mem_of_mem_take (hinv.1 nq hnq)
          have hff := (hq_all nq hnq_ol (h2m.symm ▸ hnq_ne)).1
          have hpos_nq : 0 < (lvl[nq / 2]?.getD 0#32).toNat :=
            Classical.byContradiction fun hz =>
              (hinv.2.1 nq hnq) ⟨Nat.eq_zero_of_not_pos hz, hff⟩
          right; rw [hshr_nat, h2m]; exact ⟨hpos_nq, hnq_ne⟩
        · left; rw [hshr_nat, h2m]
      · obtain ⟨ho_ne, ho_mem⟩ := hinv.2.2.2.1 hhit.1 (Nat.le_of_succ_le_succ h2) hfv_not_already
        have ho_ne_l : other_old.toNat ≠ lit.toNat :=
          fun heq => hlit_lt_prev other_old.toNat ho_mem (congrArg (· / 2) heq)
        refine ⟨ho_ne, List.mem_append_left _ ho_mem, ?_⟩; rw [hshr_nat, h2m]; exact ho_ne_l
    · simp only [hhit0] at hbranch
      obtain ⟨hfv_eq, hoo_eq⟩ := Prod.mk.inj hbranch; rw [hfv_eq, hoo_eq]
      refine ⟨hkept_sub', hkept_pos', fun hfn l hl v hv s hs heq hv1 hl0 hrs => ?_,
        fun _ _ _ => ⟨hlit_ne_ff, by simp⟩, fun hne => ?_⟩
      · rw [htake_succ, List.mem_append, List.mem_singleton] at hl
        rcases hl with hl | rfl
        · exact hinv.2.2.1 hfn l hl v hv s hs heq hv1 hl0 hrs
        · obtain ⟨hrs_ne, hrs_bit⟩ := rsns_ne_ff_msb0 hrs (Nat.lt_trans hsrc_lt hal_lt)
          obtain ⟨_, _, _, _, hbit_hdr, _⟩ := hpre_r v hv s hs (by rwa [← heq]) hl0 hrs_ne hrs_bit
          rw [hrs] at hbit_hdr
          have hv_eq : lit.toNat / 2 = v := div2_eq_of_eq hs heq
          exact hhit0 ⟨hv1, by rwa [hv_eq], by rwa [hv_eq]⟩
      · obtain ⟨sf, hsf, hf_lt, hvf, hlf, hrsf, hmem_f, hrest_f, _⟩ := hinv.2.2.2.2 hne
        obtain ⟨hrs_ne, hrs_bit⟩ := rsns_ne_ff_msb0 hrsf (Nat.lt_trans hsrc_lt hal_lt)
        obtain ⟨_, _, _, _, _, _, hq_all, _⟩ :=
          hpre_r forced_v.toNat hf_lt sf hsf hvf hlf hrs_ne hrs_bit
        rw [hrsf, ← hol_eq] at hq_all
        have hlit_ol : lit.toNat ∈ olits :=
          List.mem_of_mem_take
            (by rw [htake_succ]; exact List.mem_append_right _ (List.mem_singleton.mpr rfl))
        have hlit_ne_f : lit.toNat ≠ 2 * forced_v.toNat + sf :=
          fun heq => hlit_lt_prev (2 * forced_v.toNat + sf) hmem_f (congrArg (· / 2) heq.symm)
        have hff := (hq_all lit.toNat hlit_ol hlit_ne_f).1
        have hpos_lit : 0 < (lvl[lit.toNat / 2]?.getD 0#32).toNat :=
          Classical.byContradiction fun hz => hnot_skip ⟨Nat.eq_zero_of_not_pos hz, hff⟩
        refine ⟨sf, hsf, hf_lt, hvf, hlf, hrsf, List.mem_append_left _ hmem_f, fun nq hnq => ?_,
          fun _ => ⟨hlit_ne_ff, by simp, hlit_ne_f⟩⟩
        rw [List.mem_append, List.mem_singleton] at hnq
        exact hnq.elim (hrest_f nq) fun h => h ▸ Or.inr ⟨hpos_lit, hlit_ne_f⟩

private theorem arena_inner_reason_exit {old_cv src alen : Nat} {hdr : BitVec 32}
    {inv ar_orig : List (BitVec 32)} {olits : List Nat}
    {vals : List (BitVec 8)} {lvl rsns_orig ws1 : List (BitVec 32)} {F_cur : List (List Nat)}
    {old_sz new_sz : Nat} {keptU : List Nat} {forced_v other_old : BitVec 32}
    (hinv : InnerReasonInv old_cv src hdr olits vals lvl rsns_orig old_sz new_sz keptU
      forced_v other_old)
    (hpre_r : CompactReasonPre old_cv alen ar_orig vals lvl rsns_orig ws1)
    (hal_lt : alen < 2 ^ 31) (hsrc_lt : src < alen) (hol_eq : olits = arenaClauseLits ar_orig src)
    (hol_len : olits.length = old_sz) (hol_nd : (olits.map (· / 2)).Nodup)
    (hlen_kept : keptU.length = new_sz)
    (hsubK : ∀ l ∈ olits, l ∈ keptU ∨
      (l < 2 * old_cv ∧ (lvl[l / 2]?.getD 0#32).toNat = 0 ∧
        (cnfOfClauses F_cur).EntailsClause (cnfClause [l ^^^ 1]))) :
    ArenaInnerReasonPost old_cv src inv ar_orig vals lvl rsns_orig false new_sz keptU
      forced_v other_old := by
  have htake_all : olits.take old_sz = olits := by rw [← hol_len]; exact List.take_length
  have htwo_pos : ∀ {v s}, v < old_cv → s < 2 → vals[2 * v + s]?.getD 0#8 = 1#8 →
      0 < (lvl[v]?.getD 0#32).toNat → (rsns_orig[v]?.getD 0xFFFFFFFF#32).toNat = src →
      2 ≤ new_sz ∧ forced_v ≠ 0xFFFFFFFF#32 ∧ v = forced_v.toNat := by
    intro v s hv hs hv1 hl0 hrs
    obtain ⟨hrs_ne, hrs_bit⟩ := rsns_ne_ff_msb0 hrs (Nat.lt_trans hsrc_lt hal_lt)
    obtain ⟨_, _, _, _, _, hp_mem, hq_all, hcnt⟩ := hpre_r v hv s hs hv1 hl0 hrs_ne hrs_bit
    rw [hrs, ← hol_eq] at hp_mem hq_all hcnt
    have hfn_ne : forced_v ≠ 0xFFFFFFFF#32 := fun hff =>
      hinv.2.2.1 hff (2 * v + s) (by rwa [htake_all]) v hv s hs rfl hv1 hl0 hrs
    obtain ⟨sf, hsf, _, hvf, _, _, hmem_f, _⟩ := hinv.2.2.2.2 hfn_ne
    have hf_in_ol : 2 * forced_v.toNat + sf ∈ olits := by
      have := hinv.1 _ hmem_f; rwa [htake_all] at this
    have hv_eq : v = forced_v.toNat := Classical.byContradiction fun hne => by
      have hp_ne : 2 * forced_v.toNat + sf ≠ 2 * v + s := fun heq => hne <| by
        have h := congrArg (· / 2) heq
        rw [div2_eq_of_eq hsf rfl, div2_eq_of_eq hs rfl] at h; exact h.symm
      have hff := (hq_all _ hf_in_ol hp_ne).1; rw [hvf] at hff; cases hff
    have hnd_ol : olits.Nodup := by
      have go : ∀ l : List Nat, (l.map (· / 2)).Nodup → l.Nodup := fun l hl => by
        induction l with
        | nil => exact List.nodup_nil
        | cons x xs ih =>
          rw [List.map_cons, List.nodup_cons] at hl
          exact List.nodup_cons.mpr ⟨fun hx => hl.1 (List.mem_map_of_mem hx), ih hl.2⟩
      exact go olits hol_nd
    let pfilt := olits.filter (fun q => decide (0 < (lvl[q / 2]?.getD 0#32).toNat))
    have hpfilt_nd : pfilt.Nodup := hnd_ol.filter _
    have hpfilt_len : 2 ≤ pfilt.length := by
      have hcf : ∀ (p : Nat → Bool) (l : List Nat), l.countP p = (l.filter p).length :=
        fun p l => by
          induction l with
          | nil => rfl
          | cons x xs ih =>
            simp only [List.countP_cons, List.filter_cons]; cases p x <;> simp [ih]
      dsimp only [pfilt]; rw [← hcf]; exact hcnt
    have h2_kept : 2 ≤ keptU.length := by
      match hp_eq : pfilt with
      | [] => simp at hpfilt_len
      | [_] => simp at hpfilt_len
      | a :: b :: t =>
        rw [List.nodup_cons] at hpfilt_nd
        have ha_filt : a ∈ pfilt := hp_eq ▸ List.mem_cons_self
        have ha_ol : a ∈ olits := (List.mem_filter.mp ha_filt).1
        have ha_pos : 0 < (lvl[a / 2]?.getD 0#32).toNat :=
          of_decide_eq_true (List.mem_filter.mp ha_filt).2
        have hb_filt : b ∈ pfilt := hp_eq ▸ List.mem_cons_of_mem _ List.mem_cons_self
        have hb_ol : b ∈ olits := (List.mem_filter.mp hb_filt).1
        have hb_pos : 0 < (lvl[b / 2]?.getD 0#32).toNat :=
          of_decide_eq_true (List.mem_filter.mp hb_filt).2
        have ha_k : a ∈ keptU :=
          (hsubK a ha_ol).elim id fun ⟨_, hz, _⟩ => absurd hz (Nat.ne_of_gt ha_pos)
        have hb_k : b ∈ keptU :=
          (hsubK b hb_ol).elim id fun ⟨_, hz, _⟩ => absurd hz (Nat.ne_of_gt hb_pos)
        have hab : a ≠ b := fun h => hpfilt_nd.1 (h ▸ List.mem_cons_self)
        cases keptU with
        | nil => cases ha_k
        | cons x xs =>
          cases xs with
          | nil => simp at ha_k hb_k; exact absurd (ha_k.trans hb_k.symm) hab
          | cons _ _ => simp
    exact ⟨hlen_kept ▸ h2_kept, hfn_ne, hv_eq⟩
  refine ⟨fun v hv s hs hv1 hl0 hrs => ⟨rfl, htwo_pos hv hs hv1 hl0 hrs⟩, fun _ hfn => ?_⟩
  obtain ⟨sf, hsf, hf_lt, hvf, hlf, hrsf, hmem_f, hrest_f, hoo_f⟩ := hinv.2.2.2.2 hfn
  refine ⟨sf, hsf, hf_lt, hvf, hlf, hrsf, fun h2 => ?_, hmem_f, fun nq hnq => ?_⟩
  · obtain ⟨ho_ne, ho_mem, ho_nep⟩ := hoo_f (Nat.le_of_eq h2.symm)
    have ho_ol : other_old.toNat ∈ olits := by have := hinv.1 _ ho_mem; rwa [htake_all] at this
    have ho_pos : 0 < (lvl[other_old.toNat / 2]?.getD 0#32).toNat :=
      (hrest_f _ ho_mem).elim (fun heq => absurd heq ho_nep) fun ⟨hp, _⟩ => hp
    exact ⟨ho_ne, hol_eq ▸ ho_ol, ho_nep, ho_pos, ho_mem, hmem_f⟩
  · have hnq_ol : nq ∈ olits := by have := hinv.1 nq hnq; rwa [htake_all] at this
    exact ⟨hol_eq ▸ hnq_ol, hrest_f nq hnq⟩

private def ArenaInnerInv (F_cur : List (List Nat)) (ncv arena_cap arena_len : Nat)
    (arP valsP lvlP rsnsP mapP old_cv src dst : BitVec 64)
    (inv lvl rsns_orig rsnsL ws1 arL : List (BitVec 32))
    (vals : List (BitVec 8)) (R_hdr : Mem 64 → Prop) (old_sz hdr : BitVec 32) (olits : List Nat)
    (new_sz forced_v other_old i : BitVec 32) (mI : Mem 64) : Prop :=
  i.toNat ≤ old_sz.toNat ∧ new_sz.toNat ≤ i.toNat ∧
  ∃ arI : List (BitVec 32), arI.length = arena_cap ∧
    (∀ k, (k < dst.toNat ∨ dst.toNat + 3 + new_sz.toNat ≤ k) →
      k < arena_len → arI[k]? = arL[k]?) ∧
    (let kept := ((arI.drop (dst.toNat + 3)).take new_sz.toNat).map BitVec.toNat
     (∀ j < new_sz.toNat, (arI[dst.toNat + 3 + j]?.getD 0#32).toNat < 2 * ncv) ∧
     (kept.map (· / 2)).Nodup ∧ (∀ x ∈ kept, x / 2 < ncv ∧
       (inv[x / 2]?.getD 0#32).toNat ∈ (olits.take i.toNat).map (· / 2)) ∧
     (∀ l ∈ olits.take i.toNat, l ∈ kept.map (compactUnmapLit inv) ∨
       (l < 2 * old_cv.toNat ∧ (lvl[l / 2]?.getD 0#32).toNat = 0 ∧
         (cnfOfClauses F_cur).EntailsClause (cnfClause [l ^^^ 1]))) ∧
     InnerReasonInv old_cv.toNat src.toNat hdr olits vals lvl rsns_orig i.toNat
       new_sz.toNat (kept.map (compactUnmapLit inv)) forced_v other_old) ∧
    (array (t := i32) arP arI ⋆ (array (t := i8) valsP vals ⋆
      (array (t := i32) lvlP lvl ⋆ (array (t := i32) rsnsP rsnsL ⋆
      (array (t := i32) mapP ws1 ⋆ R_hdr))))) mI

private theorem drop_take_set_self {α : Type} {xs : List α} {off n : Nat} (v : α)
    (h : off + n < xs.length) :
    ((xs.set (off + n) v).drop off).take (n + 1) = (xs.drop off).take n ++ [v] := by
  have hpre : ((xs.set (off + n) v).drop off).take n = (xs.drop off).take n := by
    refine List.ext_getElem (by simp) fun j hj _ => ?_
    simp only [List.length_take, List.length_drop, List.length_set] at hj
    have hj_n : j < n := Nat.lt_of_lt_of_le hj (Nat.min_le_left _ _)
    have hoj : off + j < xs.length := Nat.lt_trans (Nat.add_lt_add_left hj_n _) h
    rw [List.getElem_take, List.getElem_drop, List.getElem_take, List.getElem_drop]
    apply Option.some.inj
    rw [← List.getElem?_eq_getElem (by rw [List.length_set]; exact hoj),
      ← List.getElem?_eq_getElem hoj,
      List.getElem?_set_ne (Nat.ne_of_gt (Nat.add_lt_add_left hj_n _))]
  rw [drop_take_succ (xs := xs.set (off + n) v) (off := off) (n := n)
    (by rw [List.length_set]; exact h), hpre, List.getElem_set_self]

private theorem lit_arr_bds {max_vars old_cv vals_len lvl_len rsns_len ws1_len l : Nat}
    (hcv_le : old_cv ≤ max_vars) (hvals_len : vals_len = 2 * max_vars)
    (hlvl_len : lvl_len = max_vars) (hrsns_len : rsns_len = max_vars)
    (hws1_len : ws1_len = 2 * max_vars) (hl : l < 2 * old_cv) :
    l < vals_len ∧ l / 2 < lvl_len ∧ l / 2 < rsns_len ∧ l / 2 < ws1_len := by
  have hl2 : l < 2 * max_vars := Nat.lt_of_lt_of_le hl (Nat.mul_le_mul_left 2 hcv_le)
  have hd : l / 2 < max_vars := ap_div2_lt hl2
  exact ⟨hvals_len.symm ▸ hl2, hlvl_len.symm ▸ hd, hrsns_len.symm ▸ hd,
    hws1_len.symm ▸ Nat.lt_of_lt_of_le hd (Nat.le_mul_of_pos_left _ (by decide))⟩

private theorem arena_inner_step_bds
    {arena_cap arena_len src dst : Nat} {old_sz new_sz i : BitVec 32} {arI_len : Nat}
    (hcap_lt : arena_cap < 2 * dimacsBound) (hal_le : arena_len ≤ arena_cap)
    (harI_len : arI_len = arena_cap) (hd_le : dst ≤ src)
    (hfit_src : src + 3 + old_sz.toNat ≤ arena_len)
    (hi_lt : i.toNat < old_sz.toNat) (hns_le : new_sz.toNat ≤ i.toNat) :
    arena_len < 2 ^ 31 ∧ src < arena_len ∧ src + 3 + i.toNat < 2 ^ 60 ∧
    dst + 3 + new_sz.toNat < 2 ^ 60 ∧ src + 3 + i.toNat < arI_len ∧
    dst + 3 + new_sz.toNat < arI_len ∧ dst + 3 + new_sz.toNat ≤ src + 3 + i.toNat ∧
    src + 3 + i.toNat < arena_len ∧ src + 3 ≤ src + 3 + i.toNat ∧
    src + 3 + i.toNat < src + 3 + old_sz.toNat ∧
    (i + 1#32).toNat = i.toNat + 1 ∧ (i + 1#32).toNat ≤ old_sz.toNat ∧
    new_sz.toNat ≤ (i + 1#32).toNat := by
  have hcap31 : arena_cap < 2 ^ 31 := Nat.lt_trans hcap_lt (by unfold dimacsBound; decide)
  have hal31 : arena_len < 2 ^ 31 := Nat.lt_of_le_of_lt hal_le hcap31
  have hsi_ub : src + 3 + i.toNat < src + 3 + old_sz.toNat := Nat.add_lt_add_left hi_lt _
  have hsi_al : src + 3 + i.toNat < arena_len := Nat.lt_of_lt_of_le hsi_ub hfit_src
  have hsi_cap : src + 3 + i.toNat < arena_cap := Nat.lt_of_lt_of_le hsi_al hal_le
  have hsi_60 : src + 3 + i.toNat < 2 ^ 60 := Nat.lt_trans hsi_cap (Nat.lt_trans hcap31 (by decide))
  have hd_si : dst + 3 + new_sz.toNat ≤ src + 3 + i.toNat :=
    Nat.add_le_add (Nat.add_le_add_right hd_le 3) hns_le
  have hi1 : (i + 1#32).toNat = i.toNat + 1 :=
    Common.bv32_add1_toNat (Nat.lt_of_le_of_lt hi_lt old_sz.isLt)
  have hsrc_le : src ≤ src + 3 + i.toNat :=
    Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)
  exact ⟨hal31, Nat.lt_of_le_of_lt hsrc_le hsi_al, hsi_60, Nat.lt_of_le_of_lt hd_si hsi_60,
    harI_len.symm ▸ hsi_cap, harI_len.symm ▸ Nat.lt_of_le_of_lt hd_si hsi_cap, hd_si, hsi_al,
    Nat.le_add_right _ _, hsi_ub, hi1, hi1.symm ▸ hi_lt,
    hi1.symm ▸ Nat.le_trans hns_le (Nat.le_add_right _ 1)⟩

private theorem arena_inner_kept_bds
    {ncv max_vars arena_cap arena_len old_cv src dst arI_len : Nat}
    {old_sz new_sz i lit : BitVec 32}
    (hmax_lt : max_vars < 2 * dimacsBound) (hcap_lt : arena_cap < 2 * dimacsBound)
    (hcv_le : old_cv ≤ max_vars) (hal_le : arena_len ≤ arena_cap)
    (harI_len : arI_len = arena_cap) (_hncv_le : ncv ≤ old_cv)
    (hd_le : dst ≤ src) (hfit_src : src + 3 + old_sz.toNat ≤ arena_len)
    (hi_lt : i.toNat < old_sz.toNat) (hns_le : new_sz.toNat ≤ i.toNat)
    (hlit_lt : lit.toNat < 2 * old_cv) :
    arena_len < 2 ^ 31 ∧ src < arena_len ∧ old_cv < 2 ^ 30 ∧
    dst + 3 + new_sz.toNat < arI_len ∧ (i + 1#32).toNat = i.toNat + 1 ∧
    (new_sz + 1#32).toNat = new_sz.toNat + 1 ∧ lit.toNat / 2 < old_cv ∧
    lit.toNat / 2 < 2 ^ 32 ∧ (i + 1#32).toNat ≤ old_sz.toNat ∧
    (new_sz + 1#32).toNat ≤ (i + 1#32).toNat := by
  have hcap31 : arena_cap < 2 ^ 31 := Nat.lt_trans hcap_lt (by unfold dimacsBound; decide)
  have hal31 : arena_len < 2 ^ 31 := Nat.lt_of_le_of_lt hal_le hcap31
  have hcv30 : old_cv < 2 ^ 30 :=
    Nat.lt_of_le_of_lt hcv_le (Nat.lt_trans hmax_lt (by unfold dimacsBound; decide))
  have hsi_al : src + 3 + i.toNat < arena_len :=
    Nat.lt_of_lt_of_le (Nat.add_lt_add_left hi_lt _) hfit_src
  have hd_si : dst + 3 + new_sz.toNat ≤ src + 3 + i.toNat :=
    Nat.add_le_add (Nat.add_le_add_right hd_le 3) hns_le
  have hi1 : (i + 1#32).toNat = i.toNat + 1 :=
    Common.bv32_add1_toNat (Nat.lt_of_le_of_lt hi_lt old_sz.isLt)
  have hns1 : (new_sz + 1#32).toNat = new_sz.toNat + 1 :=
    Common.bv32_add1_toNat
      (Nat.lt_of_le_of_lt (Nat.add_le_add_right hns_le 1) (Nat.lt_of_le_of_lt hi_lt old_sz.isLt))
  have hdiv_cv : lit.toNat / 2 < old_cv := ap_div2_lt hlit_lt
  have hsrc_le : src ≤ src + 3 + i.toNat :=
    Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)
  exact ⟨hal31, Nat.lt_of_le_of_lt hsrc_le hsi_al, hcv30,
    harI_len.symm ▸ Nat.lt_of_le_of_lt hd_si (Nat.lt_of_lt_of_le hsi_al hal_le),
    hi1, hns1, hdiv_cv, Nat.lt_trans hdiv_cv (Nat.lt_trans hcv30 (by decide)),
    hi1.symm ▸ hi_lt, hi1 ▸ hns1 ▸ Nat.add_le_add_right hns_le 1⟩

private theorem lnew_pack_bds {lnew nv ncv p : Nat} (hp : p < 2) (hpack : lnew = 2 * nv + p)
    (hnv : nv < ncv) : lnew / 2 = nv ∧ lnew < 2 * ncv := by
  refine ⟨div2_eq_of_eq hp hpack, hpack ▸ ?_⟩
  rcases ap_s_cases hp with rfl | rfl
  · exact Nat.mul_lt_mul_of_pos_left hnv (by decide)
  · have h1 : 2 * (nv + 1) ≤ 2 * ncv := Nat.mul_le_mul_left 2 hnv
    rw [Nat.mul_add, Nat.mul_one] at h1
    exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by decide : 1 < 2) _) h1

private theorem ne_of_lt_or_gt {k d nsz : Nat} (hk : k < d ∨ d + 3 + (nsz + 1) ≤ k) :
    d + 3 + nsz ≠ k :=
  hk.elim
    (fun h => Nat.ne_of_gt (Nat.lt_of_lt_of_le h
      (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))))
    (fun h => Nat.ne_of_lt (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) h))

private theorem arena_inner_kept_facts {F_cur : List (List Nat)}
    {ncv max_vars arena_cap arena_len : Nat} {old_cv src dst : BitVec 64}
    {inv lvl rsns_orig rsnsL ws1 arL ar_orig arI : List (BitVec 32)} {vals : List (BitVec 8)}
    {old_sz hdr new_sz forced_v other_old i lit fv' oo' : BitVec 32} {olits : List Nat}
    (hmax_lt : max_vars < 2 * dimacsBound) (hcap_lt : arena_cap < 2 * dimacsBound)
    (hcv_le : old_cv.toNat ≤ max_vars) (hal_le : arena_len ≤ arena_cap)
    (harI_len : arI.length = arena_cap) (hbij : CompactBijOk old_cv.toNat ncv vals ws1 inv)
    (hdom_l : vals[lit.toNat]?.getD 0#8 = 0#8 ∨ vals[lit.toNat]?.getD 0#8 = 1#8 ∨
      vals[lit.toNat]?.getD 0#8 = 0xFF#8)
    (hd_le : dst.toNat ≤ src.toNat) (hfit_src : src.toNat + 3 + old_sz.toNat ≤ arena_len)
    (hol_eq : olits = arenaClauseLits ar_orig src.toNat)
    (hhdr_eq : hdr = ar_orig[src.toNat]?.getD 0#32) (hol_nd : (olits.map (· / 2)).Nodup)
    (hpreL : CompactArenaPrefix ncv inv F_cur arL dst.toNat)
    (hpre_r : CompactReasonPre old_cv.toNat arena_len ar_orig vals lvl rsns_orig ws1)
    (hr_invL : CompactArenaReasonsInv F_cur old_cv.toNat ncv src.toNat dst.toNat inv
      ar_orig arL vals lvl rsns_orig rsnsL ws1)
    (hi_lt : i.toNat < old_sz.toNat) (hns_le : new_sz.toNat ≤ i.toNat)
    (hlit_lt_cv : lit.toNat < 2 * old_cv.toNat)
    (htake_succ : olits.take (i.toNat + 1) = olits.take i.toNat ++ [lit.toNat])
    (hpresI : ∀ k, (k < dst.toNat ∨ dst.toNat + 3 + new_sz.toNat ≤ k) →
      k < arena_len → arI[k]? = arL[k]?)
    (hsatI :
      let kept := ((arI.drop (dst.toNat + 3)).take new_sz.toNat).map BitVec.toNat
      (∀ j < new_sz.toNat, (arI[dst.toNat + 3 + j]?.getD 0#32).toNat < 2 * ncv) ∧
      (kept.map (· / 2)).Nodup ∧
      (∀ x ∈ kept, x / 2 < ncv ∧
        (inv[x / 2]?.getD 0#32).toNat ∈ (olits.take i.toNat).map (· / 2)) ∧
      (∀ l ∈ olits.take i.toNat, l ∈ kept.map (compactUnmapLit inv) ∨
        (l < 2 * old_cv.toNat ∧ (lvl[l / 2]?.getD 0#32).toNat = 0 ∧
          (cnfOfClauses F_cur).EntailsClause (cnfClause [l ^^^ 1]))) ∧
      InnerReasonInv old_cv.toNat src.toNat hdr olits vals lvl rsns_orig i.toNat
        new_sz.toNat (kept.map (compactUnmapLit inv)) forced_v other_old)
    (hlit_ws1 : lit.toNat / 2 < ws1.length)
    (hnskip : ¬ ((lvl[lit.toNat / 2]?.getD 0#32).toNat = 0 ∧ vals[lit.toNat]?.getD 0#8 = 0xFF#8))
    (hws_ne : ws1[lit.toNat / 2]'hlit_ws1 ≠ 0xFFFFFFFF#32)
    (hbr : (fv', oo') =
      if (hdr &&& 0x200000#32) = 0#32 then (forced_v, other_old)
      else if (0#32).slt ((vals[lit.toNat]?.getD 0#8).signExtend 32) = true ∧
          0 < (lvl[lit.toNat / 2]?.getD 0#32).toNat ∧
          (rsnsL[lit.toNat / 2]?.getD 0xFFFFFFFF#32).setWidth 64 = src
      then (lit >>> (1 : Nat), other_old) else (forced_v, lit)) :
    let arI' := arI.set (dst.toNat + 3 + new_sz.toNat)
      (((ws1[lit.toNat / 2]'hlit_ws1) <<< (1 : Nat)) ||| (lit &&& 1#32))
    (i + 1#32).toNat ≤ old_sz.toNat ∧ (new_sz + 1#32).toNat ≤ (i + 1#32).toNat ∧
    arI'.length = arena_cap ∧
    (∀ k, (k < dst.toNat ∨ dst.toNat + 3 + (new_sz + 1#32).toNat ≤ k) →
      k < arena_len → arI'[k]? = arL[k]?) ∧
    (let kept := ((arI'.drop (dst.toNat + 3)).take (new_sz + 1#32).toNat).map BitVec.toNat
     (∀ j < (new_sz + 1#32).toNat, (arI'[dst.toNat + 3 + j]?.getD 0#32).toNat < 2 * ncv) ∧
     (kept.map (· / 2)).Nodup ∧ (∀ x ∈ kept, x / 2 < ncv ∧
       (inv[x / 2]?.getD 0#32).toNat ∈ (olits.take (i + 1#32).toNat).map (· / 2)) ∧
     (∀ l ∈ olits.take (i + 1#32).toNat, l ∈ kept.map (compactUnmapLit inv) ∨
       (l < 2 * old_cv.toNat ∧ (lvl[l / 2]?.getD 0#32).toNat = 0 ∧
         (cnfOfClauses F_cur).EntailsClause (cnfClause [l ^^^ 1]))) ∧
     InnerReasonInv old_cv.toNat src.toNat hdr olits vals lvl rsns_orig (i + 1#32).toNat
       (new_sz + 1#32).toNat (kept.map (compactUnmapLit inv)) fv' oo') := by
  obtain ⟨hal_lt, hsrc_lt, hcv_lt, hd_lt, hi1_val, hns1_eq, hlit_div_cv,
    hlit_div_32, hi1_le, hns1_le⟩ :=
    arena_inner_kept_bds hmax_lt hcap_lt hcv_le hal_le harI_len hbij.ncv_le
      hd_le hfit_src hi_lt hns_le hlit_lt_cv
  have hmap_ne : ws1[lit.toNat / 2]? ≠ some 0xFFFFFFFF#32 := by
    rw [List.getElem?_eq_getElem hlit_ws1]; exact fun h => hws_ne (Option.some.inj h)
  rcases hbij.map_ok (lit.toNat / 2) hlit_div_cv with hff | ⟨nv, hnv, _, hm_l, hi_l⟩
  · exact absurd hff hmap_ne
  · obtain ⟨hjl, hndK, hcovK, hsubK, hri⟩ := hsatI
    have hws_nv : ws1[lit.toNat / 2]'hlit_ws1 = BitVec.ofNat 32 nv := by
      rw [List.getElem?_eq_getElem hlit_ws1] at hm_l; exact Option.some.inj hm_l
    have hpack := bv32_lit_pack (Nat.lt_trans (Nat.lt_of_lt_of_le hnv hbij.ncv_le) hcv_lt) lit
    let lnew : BitVec 32 := (BitVec.ofNat 32 nv <<< 1#32) ||| (lit &&& 1#32)
    have hlnew_eq : ((ws1[lit.toNat / 2]'hlit_ws1) <<< (1 : Nat)) ||| (lit &&& 1#32) = lnew := by
      rw [hws_nv]; rfl
    let arI' := arI.set (dst.toNat + 3 + new_sz.toNat) lnew
    let keptU := (((arI.drop (dst.toNat + 3)).take new_sz.toNat).map BitVec.toNat).map
      (compactUnmapLit inv)
    have hbr_dom : (fv', oo') =
        if (hdr &&& 0x200000#32) = 0#32 then (forced_v, other_old)
        else if vals[lit.toNat]?.getD 0#8 = 1#8 ∧
            0 < (lvl[lit.toNat / 2]?.getD 0#32).toNat ∧
            (rsns_orig[lit.toNat / 2]?.getD 0xFFFFFFFF#32).toNat = src.toNat
        then (lit >>> (1 : Nat), other_old) else (forced_v, lit) := by
      rw [hbr]
      by_cases hhdr0 : (hdr &&& 0x200000#32) = 0#32
      · simp only [hhdr0, ↓reduceIte]
      · simp only [hhdr0, ↓reduceIte]
        have h1 : ((0#32).slt ((vals[lit.toNat]?.getD 0#8).signExtend 32) = true)
            ↔ vals[lit.toNat]?.getD 0#8 = 1#8 := bv8_sext32_sgt0_iff hdom_l
        have hrs_iff : vals[lit.toNat]?.getD 0#8 = 1#8 →
            0 < (lvl[lit.toNat / 2]?.getD 0#32).toNat →
            (((rsnsL[lit.toNat / 2]?.getD 0xFFFFFFFF#32).setWidth 64 = src) ↔
              (rsns_orig[lit.toNat / 2]?.getD 0xFFFFFFFF#32).toNat = src.toNat) :=
          fun hv1 hl1 => by
            have hiff0 := compactArenaReasonsInv_rsns_eq_src hr_invL hpreL hsrc_lt hal_lt
              hd_le (v := lit.toNat / 2) (s := lit.toNat % 2) hlit_div_cv
              (Nat.mod_lt _ (by decide)) (by rw [Nat.div_add_mod]; exact hv1) hl1
            refine ⟨fun heq64 => hiff0.mp ?_, fun horig => ?_⟩
            · have h64 := congrArg BitVec.toNat heq64; rw [ap_z64] at h64; exact h64
            · exact BitVec.eq_of_toNat_eq (by rw [ap_z64]; exact hiff0.mpr horig)
        have hcond_eq :
            ((0#32).slt ((vals[lit.toNat]?.getD 0#8).signExtend 32) = true ∧
              0 < (lvl[lit.toNat / 2]?.getD 0#32).toNat ∧
              (rsnsL[lit.toNat / 2]?.getD 0xFFFFFFFF#32).setWidth 64 = src) ↔
            (vals[lit.toNat]?.getD 0#8 = 1#8 ∧
              0 < (lvl[lit.toNat / 2]?.getD 0#32).toNat ∧
              (rsns_orig[lit.toNat / 2]?.getD 0xFFFFFFFF#32).toNat = src.toNat) :=
          ⟨fun ⟨ha, hb, hc'⟩ => ⟨h1.mp ha, hb, (hrs_iff (h1.mp ha) hb).mp hc'⟩,
           fun ⟨ha, hb, hc'⟩ => ⟨h1.mpr ha, hb, (hrs_iff ha hb).mpr hc'⟩⟩
        simp only [hcond_eq]
    have hri' := arena_inner_reason_keep hri hpre_r hal_lt hsrc_lt hcv_lt hol_eq
      hhdr_eq hol_nd htake_succ hlit_lt_cv hnskip hbr_dom
    obtain ⟨hlnew_div, hlnew_2ncv⟩ := lnew_pack_bds (Nat.mod_lt lit.toNat (by decide)) hpack hnv
    have hlit_div_val : (BitVec.ofNat 32 (lit.toNat / 2)).toNat = lit.toNat / 2 := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlit_div_32]
    have hinv_new : (inv[lnew.toNat / 2]?.getD 0#32).toNat = lit.toNat / 2 := by
      rw [hlnew_div, hi_l, Option.getD_some, hlit_div_val]
    have hum_new : compactUnmapLit inv lnew.toNat = lit.toNat := by
      have h1 := compactUnmapLit_pair (inv := inv) (nv := nv) (ov := lit.toNat / 2)
        (p := lit.toNat % 2) (by rw [hi_l, Option.getD_some, hlit_div_val])
        (Nat.mod_lt _ (by decide))
      rw [hpack, h1, Nat.div_add_mod]
    have hkept_eq' :
        ((((arI'.drop (dst.toNat + 3)).take (new_sz.toNat + 1)).map BitVec.toNat).map
          (compactUnmapLit inv)) = keptU ++ [lit.toNat] := by
      simp [arI', keptU, drop_take_set_self lnew hd_lt, hum_new]
    have hpost := arena_inner_post_step hd_lt rfl hol_nd htake_succ hjl hndK hcovK hsubK
      hlnew_2ncv hinv_new hum_new (fun h1 h2 heq => compactBijOk_inv_inj hbij h1 h2 heq)
    dsimp only; rw [hlnew_eq]
    refine ⟨hi1_le, hns1_le, List.length_set.trans harI_len, fun k hk hk_al => ?_, ?_⟩
    · rw [hns1_eq] at hk
      rw [List.getElem?_set_ne (ne_of_lt_or_gt hk)]
      exact hpresI k (hk.elim Or.inl fun h2 => Or.inr (Nat.le_of_succ_le h2)) hk_al
    · rw [hns1_eq, hi1_val]
      refine ⟨hpost.1, hpost.2.1, hpost.2.2.1, hpost.2.2.2, ?_⟩
      rw [hkept_eq']; exact hri'

/-! ## 6. Direct `FC.Head` WP Proof for `arenaInnerExpr` -/

/-- Framed WP proof for literal remapping & satisfied/falsified filtering (`arenaInnerExpr`). -/
public theorem kissat_compact_arena_inner {Γ : Env} {Q : Post [i64]} {X : XPost}
    {F : BitVec 64 → FullHdr → Mem 64 → Prop}
    {Ji : Cont [.bool, i32, i32, i32, i32]} {F_cur : List (List Nat)} {ncv : Nat}
    {hp : BitVec 64} {h : FullHdr} {old_cv nlits src dst : BitVec 64}
    {inv lvl rsns_orig rsnsL ws1 wvecL wstkL ll wsL arL ar_orig : List (BitVec 32)}
    {vals : List (BitVec 8)} {wlL wuL nbL oomL : BitVec 64} {R : Mem 64 → Prop}
    {old_sz hdr : BitVec 32} {olits : List Nat} {mL : Mem 64}
    (hmax_lt : h.max_vars.toNat < 2 * dimacsBound)
    (hcap_lt : h.arena_cap.toNat < 2 * dimacsBound) (hcv_le : old_cv.toNat ≤ h.max_vars.toNat)
    (hal_le : h.arena_len.toNat ≤ h.arena_cap.toNat)
    (harL_len : arL.length = h.arena_cap.toNat) (_har0_len : ar_orig.length = h.arena_cap.toNat)
    (hvals_len : vals.length = 2 * h.max_vars.toNat) (hlvl_len : lvl.length = h.max_vars.toNat)
    (hrsns_len : rsnsL.length = h.max_vars.toNat)
    (hws1_len : ws1.length = 2 * h.max_vars.toNat) (hnlits : nlits.toNat = 2 * old_cv.toNat)
    (hbij : CompactBijOk old_cv.toNat ncv vals ws1 inv)
    (hdom : ∀ l < 2 * old_cv.toNat,
      vals[l]?.getD 0#8 = 0#8 ∨ vals[l]?.getD 0#8 = 1#8 ∨ vals[l]?.getD 0#8 = 0xFF#8)
    (hfent : ∀ l < 2 * old_cv.toNat, (lvl[l / 2]?.getD 0#32).toNat = 0 →
      vals[l]?.getD 0#8 = 0xFF#8 → (cnfOfClauses F_cur).EntailsClause (cnfClause [l ^^^ 1]))
    (hd_le : dst.toNat ≤ src.toNat) (hfit_src : src.toNat + 3 + old_sz.toNat ≤ h.arena_len.toNat)
    (hol_eq : olits = arenaClauseLits ar_orig src.toNat)
    (hhdr_eq : hdr = ar_orig[src.toNat]?.getD 0#32) (hol_len : olits.length = old_sz.toNat)
    (hol_mem : ∀ j < old_sz.toNat,
      olits[j]? = (ar_orig[src.toNat + 3 + j]?).map BitVec.toNat)
    (hol_lt : ∀ l ∈ olits, l < 2 * old_cv.toNat) (hol_nd : (olits.map (· / 2)).Nodup)
    (hent_ol : (cnfOfClauses F_cur).EntailsClause (cnfClause olits))
    (har_tail_inner : ∀ j, src.toNat + 3 ≤ j → j < src.toNat + 3 + old_sz.toNat →
      arL[j]? = ar_orig[j]?)
    (hpreL : CompactArenaPrefix ncv inv F_cur arL dst.toNat)
    (hpre_r : CompactReasonPre old_cv.toNat h.arena_len.toNat ar_orig vals lvl rsns_orig ws1)
    (hr_invL : CompactArenaReasonsInv F_cur old_cv.toNat ncv src.toNat dst.toNat inv
      ar_orig arL vals lvl rsns_orig rsnsL ws1)
    (hmL : (Eq ((arenaLoopHdr h wlL wuL nbL oomL).At hp) ⋆
      array (t := i32) h.arena arL ⋆ array (t := i8) h.values vals ⋆
      array (t := i32) h.level lvl ⋆ array (t := i32) h.reason rsnsL ⋆
      array (t := i32) h.work_stk1 ws1 ⋆ array (t := i32) h.watch_vec wvecL ⋆
      array (t := i32) h.watch_stk wstkL ⋆ array (t := i32) h.last_learned ll ⋆
      array (t := i32) h.wsort wsL ⋆ F hp (arenaLoopHdr h wlL wuL nbL oomL) ⋆ R) mL)
    (hJi : ∀ (xs : Tup Val [.bool, i32, i32, i32, i32]) (mI : Mem 64),
      (xs.2.1.toNat ≤ old_sz.toNat ∧
        ∃ arI : List (BitVec 32), arI.length = h.arena_cap.toNat ∧
          (∀ k, (k < dst.toNat ∨ dst.toNat + 3 + xs.2.1.toNat ≤ k) →
            k < h.arena_len.toNat → arI[k]? = arL[k]?) ∧
          (xs.1 = false →
            let kept := ((arI.drop (dst.toNat + 3)).take xs.2.1.toNat).map BitVec.toNat
            (∀ j < xs.2.1.toNat, (arI[dst.toNat + 3 + j]?.getD 0#32).toNat < 2 * ncv) ∧
            (kept.map (· / 2)).Nodup ∧
            (cnfOfClauses F_cur).EntailsClause
              (cnfClause (kept.map (compactUnmapLit inv)))) ∧
          ArenaInnerReasonPost old_cv.toNat src.toNat inv ar_orig vals lvl rsns_orig
            xs.1 xs.2.1.toNat
            ((((arI.drop (dst.toNat + 3)).take xs.2.1.toNat).map BitVec.toNat).map
              (compactUnmapLit inv))
            xs.2.2.1 xs.2.2.2.1 ∧
          (Eq ((arenaLoopHdr h wlL wuL nbL oomL).At hp) ⋆
            array (t := i32) h.arena arI ⋆ array (t := i8) h.values vals ⋆
            array (t := i32) h.level lvl ⋆ array (t := i32) h.reason rsnsL ⋆
            array (t := i32) h.work_stk1 ws1 ⋆ array (t := i32) h.watch_vec wvecL ⋆
            array (t := i32) h.watch_stk wstkL ⋆ array (t := i32) h.last_learned ll ⋆
            array (t := i32) h.wsort wsL ⋆ F hp (arenaLoopHdr h wlL wuL nbL oomL) ⋆ R) mI) →
      Ji xs mI) :
    wp Γ Q X
      (arenaInnerExpr Val Cont src dst nlits h.arena h.values h.level h.reason h.work_stk1
        old_sz hdr Ji) mL := by
  let R_hdr : Mem 64 → Prop :=
    Eq ((arenaLoopHdr h wlL wuL nbL oomL).At hp) ⋆ array (t := i32) h.watch_vec wvecL ⋆
      array (t := i32) h.watch_stk wstkL ⋆ array (t := i32) h.last_learned ll ⋆
      array (t := i32) h.wsort wsL ⋆ F hp (arenaLoopHdr h wlL wuL nbL oomL) ⋆ R
  have hcap31 : h.arena_cap.toNat < 2 ^ 31 := Nat.lt_trans hcap_lt (by unfold dimacsBound; decide)
  have hal_lt : h.arena_len.toNat < 2 ^ 31 := Nat.lt_of_le_of_lt hal_le hcap31
  have hsrc_lt : src.toNat < h.arena_len.toNat :=
    Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide : 0 < 3))
      (Nat.le_add_right _ _)) hfit_src
  have hmL5 : (array (t := i32) h.arena arL ⋆ (array (t := i8) h.values vals ⋆
      (array (t := i32) h.level lvl ⋆ (array (t := i32) h.reason rsnsL ⋆
      (array (t := i32) h.work_stk1 ws1 ⋆ R_hdr))))) mL := ap_sep_inner5_iff .. ▸ hmL
  have hJi5 : ∀ (xs : Tup Val [.bool, i32, i32, i32, i32]) (mI : Mem 64),
      (xs.2.1.toNat ≤ old_sz.toNat ∧
        ∃ arI : List (BitVec 32), arI.length = h.arena_cap.toNat ∧
          (∀ k, (k < dst.toNat ∨ dst.toNat + 3 + xs.2.1.toNat ≤ k) →
            k < h.arena_len.toNat → arI[k]? = arL[k]?) ∧
          (xs.1 = false →
            let kept := ((arI.drop (dst.toNat + 3)).take xs.2.1.toNat).map BitVec.toNat
            (∀ j < xs.2.1.toNat, (arI[dst.toNat + 3 + j]?.getD 0#32).toNat < 2 * ncv) ∧
            (kept.map (· / 2)).Nodup ∧
            (cnfOfClauses F_cur).EntailsClause (cnfClause (kept.map (compactUnmapLit inv)))) ∧
          ArenaInnerReasonPost old_cv.toNat src.toNat inv ar_orig vals lvl rsns_orig
            xs.1 xs.2.1.toNat
            ((((arI.drop (dst.toNat + 3)).take xs.2.1.toNat).map BitVec.toNat).map
              (compactUnmapLit inv))
            xs.2.2.1 xs.2.2.2.1 ∧
          (array (t := i32) h.arena arI ⋆ (array (t := i8) h.values vals ⋆
            (array (t := i32) h.level lvl ⋆ (array (t := i32) h.reason rsnsL ⋆
            (array (t := i32) h.work_stk1 ws1 ⋆ R_hdr))))) mI) → Ji xs mI :=
    fun xs mI ⟨h1, arI, h2, h3, h4, h5, hmI⟩ =>
      hJi xs mI ⟨h1, arI, h2, h3, h4, h5, (ap_sep_inner5_iff ..).symm ▸ hmI⟩
  dsimp only [arenaInnerExpr, arenaInnerSub]
  refine wp_loop_inv (ts := [i32, i32, i32, i32])
    (fun xs mI => ArenaInnerInv F_cur ncv h.arena_cap.toNat h.arena_len.toNat
      h.arena h.values h.level h.reason h.work_stk1 old_cv src dst
      inv lvl rsns_orig rsnsL ws1 arL vals R_hdr old_sz hdr olits
      xs.1 xs.2.1 xs.2.2.1 xs.2.2.2.1 mI)
    (fun xs _ => old_sz.toNat - xs.2.2.2.1.toNat)
    (fun _ hEnt => head_wp_jump rfl rfl <| hEnt _ mL
      ⟨Nat.zero_le _, Nat.zero_le _, arL, harL_len, fun _ _ _ => rfl,
       ⟨fun j hj => absurd hj (Nat.not_lt_zero j), (by simp), (by simp), (by simp),
        ⟨(by simp), (by simp), (by simp),
         fun _ h1 => absurd h1 (by decide), fun hc => absurd rfl hc⟩⟩,
       hmL5⟩) ?_
  rintro Js_1 ⟨new_sz, forced_v, other_old, i, ⟨⟩⟩ mI
    ⟨hi_le, hns_le, arI, harI_len, hpresI, hsatI, hmI⟩ hLoopI
  rw [Blocks.get_here]; dsimp only
  refine ap_jnz_ult (fun hi_lt => ?_) (fun hni => ?_)
  · -- Loop body (`i < old_sz`)
    obtain ⟨_, _, hsi_60, hd_60, hsi_lt, hd_lt, hd_le_si, hsi_al,
      hsi_lb, hsi_ub, hi1_val, hi1_le, hns_le_i1⟩ :=
      arena_inner_step_bds hcap_lt hal_le harI_len hd_le hfit_src hi_lt hns_le
    have hsi_ar : arI[src.toNat + 3 + i.toNat]? = ar_orig[src.toNat + 3 + i.toNat]? :=
      (hpresI _ (Or.inr hd_le_si) hsi_al).trans (har_tail_inner _ hsi_lb hsi_ub)
    let lit := arI[src.toNat + 3 + i.toNat]'hsi_lt
    have hlit_eq_ol : olits[i.toNat]? = some lit.toNat := by
      have hm' := hol_mem i.toNat hi_lt
      rwa [← hsi_ar, List.getElem?_eq_getElem hsi_lt, Option.map_some] at hm'
    have hlit_mem : lit.toNat ∈ olits := List.mem_of_getElem? hlit_eq_ol
    have hlit_lt_cv : lit.toNat < 2 * old_cv.toNat := hol_lt lit.toNat hlit_mem
    have htake_succ : olits.take (i.toNat + 1) = olits.take i.toNat ++ [lit.toNat] := by
      rw [List.take_add_one, hlit_eq_ol, Option.toList_some]
    obtain ⟨hlit_vals, hlit_lvl, hlit_rsns, hlit_ws1⟩ :=
      lit_arr_bds hcv_le hvals_len hlvl_len hrsns_len hws1_len hlit_lt_cv
    have hdom_l := hdom lit.toNat hlit_lt_cv
    have hval_d : vals[lit.toNat]'hlit_vals = vals[lit.toNat]?.getD 0#8 :=
      (List.getElem?_eq_getElem hlit_vals ▸ rfl : Option.getD (some _) 0#8 = _)
    have hlvl_d : lvl[lit.toNat / 2]'hlit_lvl = lvl[lit.toNat / 2]?.getD 0#32 :=
      (List.getElem?_eq_getElem hlit_lvl ▸ rfl : Option.getD (some _) 0#32 = _)
    have hsi_n : (src + 3#64 + i.setWidth 64).toNat = src.toNat + 3 + i.toNat :=
      bv64_add3_sw_toNat (Nat.lt_trans hsi_60 (by decide))
    refine ap_addI <| ap_z32 <| ap_addV <| ap_ld32 hsi_n hsi_lt hmI ?_
    refine wp_join_group (ts := [.bool, i32, i32, i32, i32])
      (fun xs mJ => Js_1 (xs.2.1, xs.2.2.1, xs.2.2.2.1, xs.2.2.2.2.1 + 1#32, ()) mJ)
      (fun _ xs mJ hJ => by rw [Blocks.get_here]; exact ap_addI <| head_wp_jump rfl rfl hJ) ?_
    intro _ hJs3
    refine ap_z32 <| ap_jnz_ult (fun _ => ?_)
      (fun hge => False.elim (Nat.not_lt.mpr (by rw [ap_z64, hnlits] at hge; exact hge) hlit_lt_cv))
    have hshr_n : ((lit >>> (1 : Nat)).setWidth 64).toNat = lit.toNat / 2 := by
      rw [ap_z64, bv32_shr1_toNat]
    have hm_vals : (array (t := i8) h.values vals ⋆ (array (t := i32) h.arena arI ⋆
        (array (t := i32) h.level lvl ⋆ (array (t := i32) h.reason rsnsL ⋆
        (array (t := i32) h.work_stk1 ws1 ⋆ R_hdr))))) mI := ap_sw12 hmI
    have hm_lvl : (array (t := i32) h.level lvl ⋆ (array (t := i32) h.arena arI ⋆
        (array (t := i8) h.values vals ⋆ (array (t := i32) h.reason rsnsL ⋆
        (array (t := i32) h.work_stk1 ws1 ⋆ R_hdr))))) mI := ap_sw12 (ap_sep_r ap_sw12 hmI)
    have hm_ws1 : (array (t := i32) h.work_stk1 ws1 ⋆ (array (t := i32) h.arena arI ⋆
        (array (t := i8) h.values vals ⋆ (array (t := i32) h.level lvl ⋆
        (array (t := i32) h.reason rsnsL ⋆ R_hdr))))) mI :=
      ap_sw12 (ap_sep_r ap_sw12
        (ap_sep_r (ap_sep_r ap_sw12) (ap_sep_r (ap_sep_r (ap_sep_r ap_sw12)) hmI)))
    have hm_rsn : (array (t := i32) h.reason rsnsL ⋆ (array (t := i32) h.arena arI ⋆
        (array (t := i8) h.values vals ⋆ (array (t := i32) h.level lvl ⋆
        (array (t := i32) h.work_stk1 ws1 ⋆ R_hdr))))) mI :=
      ap_sw12 (ap_sep_r ap_sw12 (ap_sep_r (ap_sep_r ap_sw12) hmI))
    refine ap_z32 <| ap_ld8 (ap_z64 lit) hlit_vals hm_vals <|
      ap_shr1_32 <| ap_z32 <| ap_ld32 hshr_n hlit_lvl hm_lvl ?_
    let lv := lvl[lit.toNat / 2]'hlit_lvl
    let v8 := vals[lit.toNat]'hlit_vals
    refine wp_join_group (ts := [])
      (fun _ mJ => mI = mJ ∧ ¬ (lv = 0#32 ∧ (0#32).slt (v8.signExtend 32) = true)) ?_ ?_
    · rintro _ ⟨⟩ mJ ⟨rfl, hnsat0⟩
      rw [Blocks.get_here]
      refine wp_join_group (ts := [])
        (fun _ mK => mI = mK ∧ ¬ (lv = 0#32 ∧ (v8.signExtend 32).slt 0#32 = true)) ?_ ?_
      · rintro _ ⟨⟩ mK ⟨rfl, hnskip0⟩
        rw [Blocks.get_here]
        refine ap_shr1_32 <| ap_z32 <| ap_ld32 hshr_n hlit_ws1 hm_ws1 <|
          ap_jnz_eqI (fun hws_hc => ?_) fun hws_ne => ?_
        · -- Unmapped literal (`nv == 0xFFFFFFFF`): clause satisfied / eliminated
          have hnskip : ¬ ((lvl[lit.toNat / 2]?.getD 0#32).toNat = 0 ∧
              vals[lit.toNat]?.getD 0#8 = 0xFF#8) := fun ⟨hl0, hff⟩ =>
            hnskip0 ⟨BitVec.eq_of_toNat_eq (by dsimp only [lv]; rw [hlvl_d]; exact hl0),
              by dsimp only [v8]; rw [hval_d]; exact (bv8_sext32_slt0_iff hdom_l).mpr hff⟩
          have hws_get : ws1[lit.toNat / 2]?.getD 0xFFFFFFFF#32 = 0xFFFFFFFF#32 := by
            rw [List.getElem?_eq_getElem hlit_ws1, Option.getD_some]; exact hws_hc
          exact head_wp_jump rfl rfl <| hJi5 (true, new_sz, forced_v, other_old, i, ()) mI
            ⟨Nat.le_trans hns_le hi_le, arI, harI_len, hpresI, fun hf => Bool.noConfusion hf,
             arena_inner_sat_no_reason hpre_r hal_lt hsrc_lt (hol_eq ▸ hlit_mem)
               (Or.inr ⟨hws_get, hnskip⟩), hmI⟩
        · -- Kept literal: update `(forced_v, other_old)` and store remapped literal
          refine wp_join_group (ts := [i32, i32]) (fun xs mR => mI = mR ∧
            (xs.1, xs.2.1) =
              (if (hdr &&& 0x200000#32) = 0#32 then (forced_v, other_old)
               else if (0#32).slt ((vals[lit.toNat]?.getD 0#8).signExtend 32) = true ∧
                   0 < (lvl[lit.toNat / 2]?.getD 0#32).toNat ∧
                   (rsnsL[lit.toNat / 2]?.getD 0xFFFFFFFF#32).setWidth 64 = src
               then (lit >>> (1 : Nat), other_old) else (forced_v, lit))) ?_ ?_
          · rintro _ ⟨fv', oo', ⟨⟩⟩ mR ⟨rfl, hbr⟩
            rw [Blocks.get_here]; dsimp only at hbr ⊢
            have hnskip : ¬ ((lvl[lit.toNat / 2]?.getD 0#32).toNat = 0 ∧
                vals[lit.toNat]?.getD 0#8 = 0xFF#8) := fun ⟨hl0, hff⟩ =>
              hnskip0 ⟨BitVec.eq_of_toNat_eq (by dsimp only [lv]; rw [hlvl_d]; exact hl0),
                by dsimp only [v8]; rw [hval_d]; exact (bv8_sext32_slt0_iff hdom_l).mpr hff⟩
            obtain ⟨h1, h2, h3, h4, h5⟩ := arena_inner_kept_facts hmax_lt hcap_lt hcv_le hal_le
              harI_len hbij hdom_l hd_le hfit_src hol_eq hhdr_eq hol_nd hpreL hpre_r hr_invL
              hi_lt hns_le hlit_lt_cv htake_succ hpresI hsatI hlit_ws1 hnskip hws_ne hbr
            have hd_n : (dst + 3#64 + new_sz.setWidth 64).toNat = dst.toNat + 3 + new_sz.toNat :=
              bv64_add3_sw_toNat (Nat.lt_trans hd_60 (by decide))
            exact ap_addI <| ap_z32 <| ap_addV <| ap_mul4 <| ap_addV <|
              ap_shl1_32 <| ap_andI <| ap_orV <| ap_st32_at rfl hd_n hd_lt hmI fun mJ hmJ =>
              ap_addI <| head_wp_jump rfl rfl <| hJs3 _ mJ <|
              hLoopI (new_sz + 1#32, fv', oo', i + 1#32, ()) mJ
                (by dsimp only; rw [hi1_val]; exact ap_sub_lt (Nat.lt_succ_self _) hi_lt)
                ⟨h1, h2, _, h3, h4, h5, hmJ⟩
          · intro _ hKR
            refine ap_andI <| ap_jnz_neI (fun hhdr_nz => ?_)
              (fun hhdr0 => head_wp_jump rfl rfl (hKR _ mI ⟨rfl,
                (ite_eq_left_iff.mpr fun h => absurd hhdr0 h).symm⟩))
            refine wp_join_group (ts := [i32, i32]) (fun xs mR => mI = mR ∧
              (xs.1, xs.2.1) =
                (if (hdr &&& 0x200000#32) = 0#32 then (forced_v, other_old)
                 else if (0#32).slt ((vals[lit.toNat]?.getD 0#8).signExtend 32) = true ∧
                     0 < (lvl[lit.toNat / 2]?.getD 0#32).toNat ∧
                     (rsnsL[lit.toNat / 2]?.getD 0xFFFFFFFF#32).setWidth 64 = src
                 then (lit >>> (1 : Nat), other_old) else (forced_v, lit)))
              (fun _ xs mR hR => by
                rw [Blocks.get_here]; exact head_wp_jump rfl rfl (hKR xs mR hR)) ?_
            intro _ hKR2
            refine ap_jnz_sgt0_i8 (fun hsgt => ?_)
              (fun hnsgt => head_wp_jump rfl rfl (hKR2 _ mI ⟨rfl, by
                rw [hval_d] at hnsgt
                exact ((ite_eq_right_iff.mpr fun h => absurd h hhdr_nz).trans
                  (ite_eq_right_iff.mpr fun ⟨ha, _⟩ =>
                    Bool.noConfusion (hnsgt.symm.trans ha))).symm⟩))
            refine ap_jnz_ugt0 (fun hlv_pos => ?_)
              (fun hlv0 => head_wp_jump rfl rfl (hKR2 _ mI ⟨rfl, by
                rw [hlvl_d] at hlv0
                exact ((ite_eq_right_iff.mpr fun h => absurd h hhdr_nz).trans
                  (ite_eq_right_iff.mpr fun ⟨_, hb, _⟩ =>
                    False.elim (Nat.ne_of_gt hb hlv0))).symm⟩))
            have hrs_get :
                rsnsL[lit.toNat / 2]'hlit_rsns = rsnsL[lit.toNat / 2]?.getD 0xFFFFFFFF#32 := by
              rw [List.getElem?_eq_getElem hlit_rsns, Option.getD_some]
            refine ap_shr1_32 <| ap_z32 <| ap_ld32 hshr_n hlit_rsns hm_rsn <| ap_z32 <|
              ap_jnz_eqV (fun heq => ap_shr1_32 <| head_wp_jump rfl rfl (hKR2 _ mI ⟨rfl, by
                rw [hval_d] at hsgt; rw [hlvl_d] at hlv_pos; rw [hrs_get] at heq
                exact ((ite_eq_right_iff.mpr fun h => absurd h hhdr_nz).trans
                  (ite_eq_left_iff.mpr fun h => absurd ⟨hsgt, hlv_pos, heq⟩ h)).symm⟩))
              (fun hne => head_wp_jump rfl rfl (hKR2 _ mI ⟨rfl, by
                rw [hrs_get] at hne
                exact ((ite_eq_right_iff.mpr fun h => absurd h hhdr_nz).trans
                  (ite_eq_right_iff.mpr fun ⟨_, _, hc⟩ => False.elim (hne hc))).symm⟩))
      · intro _ hSkJ
        refine ap_jnz_eqI (fun hlv0 => ?_)
          (fun hlv_ne => head_wp_jump rfl rfl (hSkJ _ mI ⟨rfl, fun ⟨h1, _⟩ => hlv_ne h1⟩))
        refine ap_jnz_slt0_i8 (fun hslt => ?_)
          (fun hnslt => head_wp_jump rfl rfl
            (hSkJ _ mI ⟨rfl, fun ⟨_, h2⟩ => Bool.noConfusion (hnslt.symm.trans h2)⟩))
        have hl0 : (lvl[lit.toNat / 2]?.getD 0#32).toNat = 0 := by rw [← hlvl_d, hlv0]; rfl
        have hff : vals[lit.toNat]?.getD 0#8 = 0xFF#8 :=
          (bv8_sext32_slt0_iff hdom_l).mp (hval_d ▸ hslt)
        have hent_neg := hfent lit.toNat hlit_lt_cv hl0 hff
        obtain ⟨hjl, hndK, hcovK, hsubK, hri⟩ := hsatI
        refine ap_addI <| head_wp_jump rfl rfl <|
          hLoopI (new_sz, forced_v, other_old, i + 1#32, ()) mI
          (by dsimp only; rw [hi1_val]; exact ap_sub_lt (Nat.lt_succ_self _) hi_lt)
          ⟨hi1_le, hns_le_i1, arI, harI_len, hpresI, ?_, hmI⟩
        dsimp only; rw [hi1_val, htake_succ]
        refine ⟨hjl, hndK, fun x hx => ?_, fun l hl => ?_,
          arena_inner_reason_skip hri htake_succ hl0 hff⟩
        · obtain ⟨h1, h2⟩ := hcovK x hx; rw [List.map_append]; exact ⟨h1, List.mem_append_left _ h2⟩
        · rw [List.mem_append, List.mem_singleton] at hl
          exact hl.elim (hsubK l) fun h => h ▸ Or.inr ⟨hlit_lt_cv, hl0, hent_neg⟩
    · intro _ hSatJ
      refine ap_jnz_eqI (fun hlv0 => ?_)
        (fun hlv_ne => head_wp_jump rfl rfl (hSatJ _ mI ⟨rfl, fun ⟨h1, _⟩ => hlv_ne h1⟩))
      refine ap_jnz_sgt0_i8 (fun hsgt => ?_)
        (fun hnsgt => head_wp_jump rfl rfl
          (hSatJ _ mI ⟨rfl, fun ⟨_, h2⟩ => Bool.noConfusion (hnsgt.symm.trans h2)⟩))
      have hl0 : (lvl[lit.toNat / 2]?.getD 0#32).toNat = 0 := by rw [← hlvl_d, hlv0]; rfl
      have hv1 : vals[lit.toNat]?.getD 0#8 = 1#8 :=
        (bv8_sext32_sgt0_iff hdom_l).mp (hval_d ▸ hsgt)
      exact head_wp_jump rfl rfl <| hJi5 (true, new_sz, forced_v, other_old, i, ()) mI
        ⟨Nat.le_trans hns_le hi_le, arI, harI_len, hpresI, fun hf => Bool.noConfusion hf,
         arena_inner_sat_no_reason hpre_r hal_lt hsrc_lt (hol_eq ▸ hlit_mem) (Or.inl ⟨hl0, hv1⟩),
         hmI⟩
  · -- Loop exit (`i == old_sz`)
    have hi_eq : i.toNat = old_sz.toNat := Nat.le_antisymm hi_le hni
    obtain ⟨hjl, hndK, _, hsubK, hri⟩ := hsatI
    have htake_all : olits.take i.toNat = olits := by rw [hi_eq, ← hol_len]; exact List.take_length
    rw [htake_all] at hsubK; rw [hi_eq] at hri
    have hlen_kept :
        ((((arI.drop (dst.toNat + 3)).take new_sz.toNat).map BitVec.toNat).map
          (compactUnmapLit inv)).length = new_sz.toNat := by
      simp only [List.length_map, List.length_take, List.length_drop]
      have hd_arI : dst.toNat + 3 + new_sz.toNat ≤ arI.length :=
        harI_len.symm ▸ Nat.le_trans
          (Nat.le_trans (Nat.add_le_add (Nat.add_le_add_right hd_le 3) (Nat.le_trans hns_le hi_le))
            hfit_src) hal_le
      exact Nat.min_eq_left (Nat.le_sub_of_add_le' (Nat.add_comm new_sz.toNat _ ▸ hd_arI))
    refine head_wp_jump rfl rfl <| hJi5 (false, new_sz, forced_v, other_old, i, ()) mI
      ⟨Nat.le_trans hns_le (Nat.le_of_eq hi_eq), arI, harI_len, hpresI, fun _ => ?_,
       arena_inner_reason_exit hri hpre_r hal_lt hsrc_lt hol_eq hol_len hol_nd hlen_kept hsubK, hmI⟩
    exact ⟨hjl, hndK, compactArena_entails_kept hent_ol fun l hl =>
      (hsubK l hl).elim Or.inl fun ⟨_, _, hunit⟩ => Or.inr hunit⟩

end LeanQbe.T.Examples.Kissat.Proofs.Compact
