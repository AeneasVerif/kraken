/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Logic.CanonicalEnv
public import LeanQbe.T.Examples.Vibesat.Mab.Ref
public import LeanQbe.T.Examples.Vibesat.Mab.Src
public import LeanQbe.T.Examples.Vibesat.Mab.Spec
public import LeanQbe.T.Examples.Vibesat.Mab.ProofsCore
public import LeanQbe.T.Examples.Kissat.Spec.Float64
public import LeanQbe.T.Examples.Kissat.Spec.Heap
public import LeanQbe.T.Examples.Kissat.Spec.Restart
public import LeanQbe.T.Examples.Kissat.Proofs.Search.Callees
import LeanQbe.T.Examples.Kissat.Proofs.Full.Adapters3
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetLemmas
import LeanQbe.T.Examples.Kissat.Proofs.Search.Basic
import LeanQbe.T.Logic.FrameCalc.HeadRules
import LeanQbe.T.Logic.FrameCalc.Std.BytesLemmas
import LeanQbe.T.Logic.ControlComb

/-! # FrameCalc WP Soundness Proofs for `Kissat-MAB` (`Vibesat.Mab.Proofs`) -/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Vibesat.Mab.Proofs

open Std.Internal.Sat Std.ExtHashMap LeanQbe.T LeanQbe.T.FC FC.Head
open LeanQbe.T.Examples.Kissat.Proofs.Lib LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Float64 LeanQbe.T.Examples.Kissat.Spec.Heap
open LeanQbe.T.Examples.Kissat.Spec.Restart LeanQbe.T.Examples.Kissat.Spec.Search
open LeanQbe.T.Examples.Kissat.Proofs.Search LeanQbe.T.Examples.Vibesat.Mab.Ref
open LeanQbe.T.Examples.Vibesat.Mab.Src LeanQbe.T.Examples.Vibesat.Mab.Spec

/-! ## 0. Pure Bounds, Separation, & `O(1)` Head-Step Micro-Kit -/
private theorem mb_z64 (x : BitVec 32) : (x.setWidth 64).toNat = x.toNat := by
  rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans x.isLt (by decide))]
private theorem mb_add64 {a b : BitVec 64} (h : a.toNat + b.toNat < 2 ^ 64) :
    (a + b).toNat = a.toNat + b.toNat := by rw [BitVec.toNat_add, Nat.mod_eq_of_lt h]
private theorem mb_step64 {v n : BitVec 64} (h : v.toNat < n.toNat) :
    (v + 1#64).toNat ≤ n.toNat ∧ n.toNat - (v + 1#64).toNat < n.toNat - v.toNat :=
  have h1 := mb_add64 (a := v) (b := 1#64) (Nat.lt_of_le_of_lt (Nat.succ_le_of_lt h) n.isLt)
  ⟨h1 ▸ h, h1 ▸ Nat.sub_lt_sub_left h (Nat.lt_succ_self _)⟩
private theorem mb_step3 {i : BitVec 32} (h : i.toNat < 3) :
    (i + 1#32).toNat = i.toNat + 1 ∧ 3 - (i + 1#32).toNat < 3 - i.toNat :=
  have h1 : (i + 1#32).toNat = i.toNat + 1 := by
    rw [BitVec.toNat_add, show (1#32 : BitVec 32).toNat = 1 from rfl,
      Nat.mod_eq_of_lt (Nat.lt_trans (Nat.add_lt_add_right h 1) (by decide : 3 + 1 < 2 ^ 32))]
  ⟨h1, h1 ▸ Nat.sub_lt_sub_left h (Nat.lt_succ_self _)⟩
private theorem mb_off3 {k : Nat} {x : BitVec 32} (hk : k + 3 < 23) (hx : x.toNat < 3) :
    (BitVec.ofNat 32 k + x).toNat = k + x.toNat ∧ k + x.toNat < 64 ∧ k + x.toNat ≠ 23 :=
  have h23 := Nat.lt_trans (Nat.add_lt_add_left hx k) hk
  have h64 := Nat.lt_trans h23 (by decide : 23 < 64)
  have hk32 : k < 2 ^ 32 := Nat.lt_trans (Nat.lt_of_le_of_lt (Nat.le_add_right k 3) hk) (by decide)
  ⟨by rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk32,
      Nat.mod_eq_of_lt (Nat.lt_trans h64 (by decide))], h64, Nat.ne_of_lt h23⟩
private theorem mb_addr {t : Ty} {b idx : BitVec 64} {n : Nat} (hb : t.bytes < 2 ^ 64)
    (hn : idx.toNat = n) : b + idx * BitVec.ofNat 64 t.bytes = b + BitVec.ofNat 64 (t.bytes * n) :=
  congrArg (b + ·) <| BitVec.eq_of_toNat_eq (by
    rw [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hb, hn,
      Nat.mul_comm])
private theorem mb_ld_l {P S : Mem 64 → Prop} {t : Ty} {a : BitVec 64} {v : Val t} {m : Mem 64}
    (hm : (P ⋆ S) m) (hl : ∀ {m1}, P m1 → loadVal m1 t a = some v) : loadVal m t a = some v :=
  let ⟨_, hp1, h1⟩ := sep_extract_eq2 hm; loadVal_frame h1 (hl hp1)
private theorem mb_st_l {P P' S : Mem 64 → Prop} {t : Ty} {a : BitVec 64} {v : Val t} {m : Mem 64}
    (hm : (P ⋆ S) m) (hs : ∀ {m1}, P m1 → storeOk m1 t a ∧ P' (storeMem m1 t a v)) :
    storeOk m t a ∧ (P' ⋆ S) (storeMem m t a v) :=
  let ⟨_, hp1, h1⟩ := sep_extract_eq2 hm; let ⟨hok, hp'⟩ := hs hp1
  ⟨storeOk_frame h1 hok, sep_eq_subst hp' (storeMem_frame h1 hok v)⟩
private theorem mb_arr_r {P : Mem 64 → Prop} {t : Ty} {a : BitVec 64} {xs : List (Val t)} {i : Nat}
    {m : Mem 64} (hb : t.bytes ≤ 2 ^ 64) (hi : i < xs.length) (hm : (P ⋆ array a xs) m) :
    loadVal m t (a + BitVec.ofNat 64 (t.bytes * i)) = some (xs[i]'hi) :=
  loadVal_array hb hi (sep_comm P _ ▸ hm)
private theorem mb_st_r {P : Mem 64 → Prop} {t : Ty} {a : BitVec 64} {xs : List (Val t)} {i : Nat}
    {m : Mem 64} (v : Val t) (hb : t.bytes ≤ 2 ^ 64) (hi : i < xs.length)
    (hm : (P ⋆ array a xs) m) : storeOk m t (a + BitVec.ofNat 64 (t.bytes * i)) ∧
    (P ⋆ array a (xs.set i v)) (storeMem m t (a + BitVec.ofNat 64 (t.bytes * i)) v) :=
  let ⟨h1, h2⟩ := store_array v hb hi (sep_comm P _ ▸ hm); ⟨h1, sep_comm _ P ▸ h2⟩
private theorem mb_hdr_ld_base {h0 : FullHdr} {hp val : BitVec 64} {off : Nat} {m1 : Mem 64}
    (hoff : off + 8 ≤ 1152) (hs : (h0.toBytes.drop off).take 8 = Int.toBytes 8 val.toInt)
    (hh : h0.At hp = m1) : loadVal m1 i64 (hp + BitVec.ofNat 64 off) = some val := by
  have hbl := FullHdr.toBytes_length h0
  have hsp := bytes_slice hp h0.toBytes off 8 (hbl.symm ▸ hoff) (hbl.symm ▸ (by decide))
  rw [hs] at hsp; have hm1 : bytes hp h0.toBytes m1 := hh; rw [hsp] at hm1; exact loadVal_cell64 hm1
private theorem mb_hdr_st_base {h0 h1 : FullHdr} {hp v0 v : BitVec 64} {off : Nat} {m1 : Mem 64}
    (hoff : off + 8 ≤ 1152) (hs : (h0.toBytes.drop off).take 8 = Int.toBytes 8 v0.toInt)
    (hupd : h0.toBytes.take off ++ Int.toBytes 8 v.toInt ++ h0.toBytes.drop (off + 8) = h1.toBytes)
    (hh : h0.At hp = m1) : storeOk m1 i64 (hp + BitVec.ofNat 64 off) ∧
    Eq (h1.At hp) (storeMem m1 i64 (hp + BitVec.ofNat 64 off) v) := by
  have hbl := FullHdr.toBytes_length h0
  have hsp := bytes_slice hp h0.toBytes off 8 (hbl.symm ▸ hoff) (hbl.symm ▸ (by decide))
  rw [hs] at hsp; have hm1 : bytes hp h0.toBytes m1 := hh; rw [hsp] at hm1
  have hr := store_cell64 v hm1; refine ⟨hr.1, ?_⟩; show bytes hp h1.toBytes _
  rw [← hupd, bytes_slice_replace hp h0.toBytes (Int.toBytes 8 v.toInt) off 8
    (hbl.symm ▸ hoff) (Int.toBytes_length _ _) (hbl.symm ▸ (by decide))]; exact hr.2
private theorem sep_swap {A B C : Mem 64 → Prop} : A ⋆ B ⋆ C = A ⋆ C ⋆ B := by
  rw [sep_assoc A B C, sep_comm B C, ← sep_assoc]
private theorem mabApplyMem_eq_heap {hp : BitVec 64} {h : FullHdr}
    {fl hpa ps qs : List (BitVec 32)} {sc : List (BitVec 64)} {R : Mem 64 → Prop} :
    (MabApplyMem hp h fl hpa ps qs sc ⋆ R) = (HeapMem hp h hpa ps sc ⋆
      (array (t := i32) h.flags fl ⋆ array (t := i32) h.q_stamp qs ⋆ R)) := by
  dsimp only [MabApplyMem, HeapMem]; rw [array64_eq_array]
  let P := Eq (h.At hp) ⋆ array (t := i32) h.heap hpa ⋆ array (t := i32) h.pos ps
  rw [sep_swap (A := Eq (h.At hp)) (B := array (t := i32) h.flags fl),
    sep_swap (A := Eq (h.At hp) ⋆ array (t := i32) h.heap hpa) (B := array (t := i32) h.flags fl),
    sep_swap (A := P) (B := array (t := i32) h.flags fl),
    sep_assoc (P ⋆ array (t := i64) h.score sc), sep_assoc (P ⋆ array (t := i64) h.score sc)]

section Kit
variable {Γ : Env} {Q : Post []} {X : XPost} {m : Mem 64}
private theorem sA {n} {a b : Arg Val (.bits n)} {k : K1 [] (.bits n)}
    (h : wp Γ Q X (k (a.val + b.val, ())) m) :
    wp Γ Q X (.let_ (Op.mk (.add (.bits n)) (a, b, ())) k) m := head_wp_add rfl rfl h
private theorem sZ {a : Arg Val i32} {k : K1 [] i64} (h : wp Γ Q X (k (a.val.setWidth 64, ())) m) :
    wp Γ Q X (.let_ (Op.mk (.zext 32 64) (a, ())) k) m := head_wp_zext rfl (by decide) h
private theorem sT {a : Arg Val i64} {k : K1 [] i32} (h : wp Γ Q X (k (a.val.setWidth 32, ())) m) :
    wp Γ Q X (.let_ (Op.mk (.trunc 64 32) (a, ())) k) m := head_wp_trunc rfl (by decide) h
private theorem sJ {ts} {L : Cont ts} {args : Tup (Arg Val) ts} (h : L (vals args) m) :
    wp Γ Q X (.jump L args) m := head_wp_jump rfl rfl h
private theorem jEq {n} {a b : Arg Val (.bits n)} {e₁ e₂ : Expr Val Cont []}
    (hT : (a.val == b.val) = true → wp Γ Q X e₁ m) (hF : (a.val == b.val) = false → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .eq (.bits n) .bool rfl) (a, b, ())) fun c =>
      .jnz (.var c.1) e₁ e₂) m := head_wp_cmp_eq rfl rfl <| head_wp_jnz rfl hT hF
private theorem jNe {n} {a b : Arg Val (.bits n)} {e₁ e₂ : Expr Val Cont []}
    (hT : (a.val != b.val) = true → wp Γ Q X e₁ m) (hF : (a.val != b.val) = false → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .ne (.bits n) .bool rfl) (a, b, ())) fun c =>
      .jnz (.var c.1) e₁ e₂) m := head_wp_cmp_ne rfl rfl <| head_wp_jnz rfl hT hF
private theorem jUltV {n} {va vb : BitVec n} {e₁ e₂ : Expr Val Cont []}
    (hT : va.toNat < vb.toNat → wp Γ Q X e₁ m) (hF : vb.toNat ≤ va.toNat → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .ult (.bits n) .bool rfl) (.var va, .var vb, ())) fun c =>
      .jnz (.var c.1) e₁ e₂) m := head_wp_cmp_ult rfl rfl <| head_wp_jnz rfl
    (fun h => hT (of_decide_eq_true h)) (fun h => hF (Nat.le_of_not_lt (of_decide_eq_false h)))
private theorem jUltI {n} {va vb : BitVec n} {e₁ e₂ : Expr Val Cont []}
    (hT : va.toNat < vb.toNat → wp Γ Q X e₁ m) (hF : vb.toNat ≤ va.toNat → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .ult (.bits n) .bool rfl) (.var va, .imm vb, ())) fun c =>
      .jnz (.var c.1) e₁ e₂) m := head_wp_cmp_ult rfl rfl <| head_wp_jnz rfl
    (fun h => hT (of_decide_eq_true h)) (fun h => hF (Nat.le_of_not_lt (of_decide_eq_false h)))
private theorem jUgt {n} {a b : Arg Val (.bits n)} {e₁ e₂ : Expr Val Cont []}
    (hT : b.val.toNat < a.val.toNat → wp Γ Q X e₁ m)
    (hF : a.val.toNat ≤ b.val.toNat → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .ugt (.bits n) .bool rfl) (a, b, ())) fun c =>
      .jnz (.var c.1) e₁ e₂) m := head_wp_cmp_ugt rfl rfl <| head_wp_jnz rfl
    (fun h => hT (of_decide_eq_true h)) (fun h => hF (Nat.le_of_not_lt (of_decide_eq_false h)))
private theorem jVal {t : Ty} {bodies : Tup Cont [[t]] → Blocks Val Cont [] [[t]]}
    {entry : Tup Cont [[t]] → Expr Val Cont []}
    (hb : ∀ (J : Cont [t]) (v : Val t), wp Γ Q X (Blocks.get (bodies (J, ())) .here (v, ())) m)
    (he : ∀ (J : Cont [t]), (∀ v, J (v, ()) m) → wp Γ Q X (entry (J, ())) m) :
    wp Γ Q X (.group (sig := [[t]]) bodies entry) m :=
  wp_join_state1 (t := t) (fun x : Val t => x) (fun _ m' => m = m')
    (fun J v _ h => h ▸ hb J v) (fun J hJ => he J fun v => hJ v m rfl)
private theorem ldArr {t : Ty} {b idx : BitVec 64} {n : Nat} {v : Val t}
    {k : Val t → Expr Val Cont []} (hb : t.bytes < 2 ^ 64) (hn : idx.toNat = n)
    (hl : loadVal m t (b + BitVec.ofNat 64 (t.bytes * n)) = some v) (hk : wp Γ Q X (k v) m) :
    wp Γ Q X (.let_ (Op.mk (.mul i64) (.var idx, .imm (BitVec.ofNat 64 t.bytes), ())) fun o =>
      .let_ (Op.mk (.add i64) (.var b, .var o.1, ())) fun p => .load t (.var p.1) k) m :=
  head_wp_mul rfl rfl <| sA <| head_wp_load rfl (mb_addr hb hn ▸ hl) hk
private theorem maLd {hp val : BitVec 64} {h : FullHdr} {fl hpa ps qs : List (BitVec 32)}
    {sc : List (BitVec 64)} {R : Mem 64 → Prop} {off : Nat} {k : Val i64 → Expr Val Cont []}
    (hs : (h.toBytes.drop off).take 8 = Int.toBytes 8 val.toInt)
    (hm : (MabApplyMem hp h fl hpa ps qs sc ⋆ R) m) (hk : wp Γ Q X (k val) m)
    (hoff : off + 8 ≤ 1152 := by decide) :
    wp Γ Q X (.let_ (Op.mk (.add i64) (.var hp, .imm (BitVec.ofNat 64 off), ())) fun p =>
      .load i64 (.var p.1) k) m :=
  sA <| head_wp_load rfl (mb_ld_l hm fun h1 => mb_ld_l h1 fun h2 => mb_ld_l h2 fun h3 =>
    mb_ld_l h3 fun h4 => mb_ld_l h4 fun h5 => mb_ld_l h5 fun h6 => mb_hdr_ld_base hoff hs h6) hk
end Kit
/-! ## 1. `vibesat_mab_apply_arm` WP Proof -/
public theorem vibesat_mab_apply_arm_wp (Γ : Env)
    (hAdd : Γ.Has "f64u_add" f64uAddSpec)
    (hMul : Γ.Has "f64u_mul" f64uMulSpec)
    (hFrom : Γ.Has "f64u_from_u64" f64uFromU64Spec)
    (hPush : Γ.Has "kissat_push_heap" pushHeapSpec) :
    ∀ a m Q X, mabApplyArmSpec a m Q X →
      Func.wp Γ vibesat_mab_apply_arm_body a m Q X := by
  rintro ⟨hp, arm, ⟨⟩⟩ m Q X
    ⟨h, fl, hpa, ps, qs, sc, R, hcv32, hcv_mx, hfl, hhpa, hps, hsc, hqs, hm, hQ⟩
  have hret0 : Q () m := hQ h.heap_len hpa ps sc m rfl rfl rfl
    ((show h.set_heap_len h.heap_len = h by cases h; rfl) ▸ hm)
  show wp Γ Q X (@vibesat_mab_apply_arm_body Val Cont (hp, arm, ())) m
  dsimp only [vibesat_mab_apply_arm_body]
  refine maLd h.slice_stable hm (jEq (fun _ => head_wp_ret rfl hret0) fun _ =>
    maLd h.slice_cur_vars hm (jEq (fun _ => head_wp_ret rfl hret0) fun _ =>
    maLd h.slice_max_vars hm (jUgt (fun _ => head_wp_ret rfl hret0) fun _ =>
    maLd h.slice_flags hm <| maLd h.slice_q_stamp hm <| maLd h.slice_score hm <|
    maLd h.slice_pos hm <| maLd h.slice_q_cur_stamp hm <| jVal (t := i64) ?_ fun _ hJ =>
      maLd h.slice_scinc hm <| jEq (fun _ => sJ (hJ _))
        (fun _ => maLd h.slice_scinc hm <| sJ (hJ _)))))
  intro _ inc; rw [Blocks.get_here]
  let ScPost (m1 : Mem 64) : Prop :=
    ∃ sc1 : List (BitVec 64), sc1.length = sc.length ∧ (MabApplyMem hp h fl hpa ps qs sc1 ⋆ R) m1
  refine wp_join0 ScPost ?_ ?_
  · rintro _ m1 ⟨sc1, hsc1, hm1⟩; rw [Blocks.get_here]
    refine wp_while_state (α := BitVec 64 × List (BitVec 32)) (fun s => (s.1, ()))
      (fun s => h.cur_vars.toNat - s.1.toNat)
      (fun s m2 => s.1.toNat ≤ h.cur_vars.toNat ∧ s.2.length = ps.length ∧
        (MabApplyMem hp h fl hpa s.2 qs sc1 ⋆ R) m2)
      (fun _ hL => sJ (hL (0#64, ps) m1 ⟨Nat.zero_le _, rfl, hm1⟩)) ?_
    rintro _ ⟨v, ps2⟩ m2 ⟨hv_le, hps2, hm2⟩ hRec; rw [Blocks.get_here]; dsimp only
    refine jUltV (fun hv_lt => ?_) fun _ => ?_
    · have hs := mb_step64 hv_lt
      exact head_wp_mul rfl rfl <| sA <| head_wp_store rfl (mb_addr (t := i32) (by decide) rfl)
        (mb_st_l hm2 fun h1 => mb_st_l h1 fun h2 => mb_st_l h2 fun h3 => mb_st_r (t := i32)
          0xFFFFFFFF#32 (by decide) (Nat.lt_of_lt_of_le hv_lt (hps2.symm ▸ hps)) h3)
        fun m2' hm2' => sA <| sJ (hRec (v + 1#64, ps2.set v.toNat 0xFFFFFFFF#32) m2' hs.2
          ⟨hs.1, (List.length_set ..).trans hps2, hm2'⟩)
    · refine sA <| head_wp_store rfl rfl
        (mb_st_l hm2 fun h1 => mb_st_l h1 fun h2 => mb_st_l h2 fun h3 => mb_st_l h3 fun h4 =>
          mb_st_l h4 fun h5 => mb_st_l h5 fun h6 => mb_hdr_st_base (by decide) h.slice_heap_len
            (h.set_heap_len_toBytes 0#64) h6) fun m2' hm2' =>
        wp_while_state (α := BitVec 64 × BitVec 64 × List (BitVec 32) × List (BitVec 32))
          (fun s => (s.1, ())) (fun s => h.cur_vars.toNat - s.1.toNat)
          (fun s m3 => s.1.toNat ≤ h.cur_vars.toNat ∧ s.2.2.1.length = hpa.length ∧
            s.2.2.2.length = ps.length ∧
            (MabApplyMem hp (h.set_heap_len s.2.1) fl s.2.2.1 s.2.2.2 qs sc1 ⋆ R) m3)
          (fun _ hL => sJ (hL (0#64, 0#64, hpa, ps2) m2' ⟨Nat.zero_le _, rfl, hps2, hm2'⟩)) ?_
      rintro _ ⟨v3, hl3, hpa3, ps3⟩ m3 ⟨hv3_le, hhpa3, hps3, hm3⟩ hRec3
      rw [Blocks.get_here]; dsimp only at hv3_le hhpa3 hps3 hm3 ⊢
      refine jUltV (fun hv3_lt => ?_)
        (fun _ => head_wp_ret rfl (hQ hl3 hpa3 ps3 sc1 m3 hhpa3 hps3 hsc1 hm3))
      have hs3 := mb_step64 hv3_lt
      refine wp_join0 (fun m4 => ∃ hl4 hpa4 ps4, hpa4.length = hpa.length ∧ ps4.length = ps.length ∧
          (MabApplyMem hp (h.set_heap_len hl4) fl hpa4 ps4 qs sc1 ⋆ R) m4)
        (fun _ m4 ⟨hl4, hpa4, ps4, hh4, hp4, hm4⟩ => by
          rw [Blocks.get_here]; exact sA <| sJ (hRec3 (v3 + 1#64, hl4, hpa4, ps4) m4 hs3.2
            ⟨hs3.1, hh4, hp4, hm4⟩)) fun _ hJ4 =>
        ldArr (t := i32) (by decide) rfl (mb_ld_l hm3 fun h1 => mb_ld_l h1 fun h2 =>
          mb_ld_l h2 fun h3 => mb_ld_l h3 fun h4 => mb_ld_l h4 fun h5 =>
            (show (h.set_heap_len hl3).flags = h.flags from rfl) ▸
              mb_arr_r (by decide) (Nat.lt_of_lt_of_le hv3_lt hfl) h5) <|
        head_wp_and rfl rfl <| jNe (fun _ => sT <| head_wp_call rfl <|
          hPush (hp, v3.setWidth 32, ()) m3 _ X ⟨h.set_heap_len hl3, hpa3, ps3, sc1,
            array (t := i32) h.flags fl ⋆ array (t := i32) h.q_stamp qs ⋆ R,
            by cases h; exact ⟨hcv32, hhpa3 ▸ hhpa, hps3 ▸ hps, hsc1 ▸ hsc⟩,
            mabApplyMem_eq_heap (h := h.set_heap_len hl3) ▸ hm3,
            fun hl4 hpa4 ps4 m4 hh4 hp4 hm4 => sJ (hJ4 m4 ⟨hl4, hpa4, ps4, hh4.trans hhpa3,
              hp4.trans hps3, mabApplyMem_eq_heap (h := h.set_heap_len hl4) |>.symm ▸
                ((show (h.set_heap_len hl3).set_heap_len hl4 = h.set_heap_len hl4 by
                  cases h; rfl) ▸ hm4)⟩)⟩)
          (fun _ => sJ (hJ4 m3 ⟨hl3, hpa3, ps3, hhpa3, hps3, hm3⟩))
  · intro _ hJSc
    refine wp_join0 (fun m0 => m = m0) ?_ (fun _ hOr => jEq (fun _ => sJ (hOr m rfl)) fun _ =>
      jEq (fun _ => sJ (hOr m rfl)) (fun _ => sJ (hJSc m ⟨sc, rfl, hm⟩)))
    rintro _ _ rfl; rw [Blocks.get_here]
    refine wp_while_state (α := BitVec 64 × List (BitVec 64)) (fun s => (s.1, ()))
      (fun s => h.cur_vars.toNat - s.1.toNat)
      (fun s m1 => s.1.toNat ≤ h.cur_vars.toNat ∧ s.2.length = sc.length ∧
        (MabApplyMem hp h fl hpa ps qs s.2 ⋆ R) m1)
      (fun _ hL => sJ (hL (0#64, sc) m ⟨Nat.zero_le _, rfl, hm⟩)) ?_
    rintro _ ⟨v, sc1⟩ m1 ⟨hv_le, hsc1, hm1⟩ hRec; rw [Blocks.get_here]; dsimp only
    refine jUltV (fun hv_lt => ?_) (fun _ => sJ (hJSc m1 ⟨sc1, hsc1, hm1⟩))
    have hs := mb_step64 hv_lt
    refine wp_join0 ScPost (fun _ m2 ⟨sc2, hsc2_len, hm2⟩ => by
        rw [Blocks.get_here]; exact sA <| sJ (hRec (v + 1#64, sc2) m2 hs.2 ⟨hs.1, hsc2_len, hm2⟩))
      fun _ hJ2 => ldArr (t := i32) (by decide) rfl (mb_ld_l hm1 fun h1 => mb_ld_l h1 fun h2 =>
        mb_ld_l h2 fun h3 => mb_ld_l h3 fun h4 => mb_ld_l h4 fun h5 =>
          mb_arr_r (by decide) (Nat.lt_of_lt_of_le hv_lt hfl) h5) <|
      head_wp_and rfl rfl <| jNe (fun _ => ldArr (t := i32) (by decide) rfl (mb_ld_l hm1 fun h1 =>
        mb_arr_r (by decide) (Nat.lt_of_lt_of_le hv_lt hqs) h1) <| sZ <| jVal (t := i64) ?_
        fun _ hAge => jUgt (fun _ => head_wp_sub rfl rfl <| sJ (hAge _)) (fun _ => sJ (hAge _)))
        (fun _ => sJ (hJ2 m1 ⟨sc1, hsc1, hm1⟩))
    intro _ age; rw [Blocks.get_here]
    refine wp_join0 ScPost (fun _ m2 hsc2 => by rw [Blocks.get_here]; exact sJ (hJ2 m2 hsc2))
      fun _ hJAge => jUltI (fun hage_lt => ?_) (fun _ => sJ (hJAge m1 ⟨sc1, hsc1, hm1⟩))
    have hage_nz : age + 1#64 ≠ 0#64 := fun heq => Nat.succ_ne_zero _
      (mb_add64 (a := age) (b := 1#64)
        (Nat.lt_trans (Nat.add_lt_add_right hage_lt 1) (by decide)) ▸ congrArg BitVec.toNat heq)
    have hsc_lt := Nat.lt_of_lt_of_le hv_lt (hsc1.symm ▸ hsc)
    refine sA <| head_wp_udiv rfl rfl hage_nz <| jVal (t := i64) ?_ fun _ hSc =>
      jEq (fun _ => sJ (hSc _)) (fun _ => sJ (hSc _))
    intro _ _; rw [Blocks.get_here]
    refine head_wp_call rfl <| hFrom _ m1 _ X fun _ => head_wp_call rfl <| hMul _ m1 _ X fun _ =>
      head_wp_call rfl <| hMul _ m1 _ X fun _ => jVal (t := i64) ?_ fun _ hBs => jEq
        (fun _ => ldArr (t := i64) (by decide) rfl (mb_ld_l hm1 fun h1 => mb_ld_l h1 fun h2 =>
          mb_arr_r (by decide) hsc_lt h2) <| head_wp_call rfl <| hMul _ m1 _ X fun r => sJ (hBs r))
        (fun _ => ldArr (t := i64) (by decide) rfl (mb_ld_l hm1 fun h1 => mb_ld_l h1 fun h2 =>
          mb_arr_r (by decide) hsc_lt h2) <| sJ (hBs _))
    intro _ _; rw [Blocks.get_here]
    exact head_wp_mul rfl rfl <| sA <| head_wp_call rfl <| hAdd _ m1 _ X fun nsc =>
      head_wp_store rfl (mb_addr (t := i64) (by decide) rfl)
        (mb_st_l hm1 fun h1 => mb_st_l h1 fun h2 => mb_st_r (t := i64) nsc (by decide) hsc_lt h2)
        fun m2 hm2 => sJ (hJAge m2 ⟨sc1.set v.toNat nsc, (List.length_set ..).trans hsc1, hm2⟩)

/-! ## 2. `vibesat_mab_switch_mode` WP Proof & `searchM6ScalarSpecWith` Bridge -/
private def GuMem (hp : BitVec 64) (h : FullHdr) (ext : List (BitVec 64))
    (vs : ArrVals) (R : Mem 64 → Prop) (gu : List (BitVec 32)) : Mem 64 → Prop :=
  (Eq (h.At hp) ⋆ array (t := i32) h.glue_used gu) ⋆
    (array64 (hp - 2304#64) ext ⋆ ArrSet h (searchArrs.filter (· ∉ [.glue_used])) vs ⋆
      swpSchedRegion h ⋆ R)
private def GuInv (hp : BitVec 64) (h : FullHdr) (ext : List (BitVec 64))
    (vs : ArrVals) (R : Mem 64 → Prop) (m : Mem 64) : Prop :=
  ∃ gu : List (BitVec 32), gu.length = 64 ∧ gu[23]? = vs.glue_used[23]? ∧ GuMem hp h ext vs R gu m
private theorem searchSparseInv_set_gu_lt23 {F0 : CNF Nat} {h : FullHdr} {vs : ArrVals}
    {gu' : List (BitVec 32)} (hinv : SearchSparseInv F0 h vs)
    (h23 : gu'[23]? = vs.glue_used[23]?) : SearchSparseInv F0 h (vs.set .glue_used gu') := by
  rcases hinv with ⟨Fc, hw⟩; exact ⟨Fc, { hw with
    witness := { hw.witness with }
    swp_sched_len_le := by simpa [arrset_simp, h23] using hw.swp_sched_len_le }⟩
private theorem searchSparseInv_mab_apply {F0 : CNF Nat} {h : FullHdr} {vs : ArrVals}
    {hl' : BitVec 64} {hpa' ps' : List (BitVec 32)} {sc' : List (BitVec 64)}
    (hinv : SearchSparseInv F0 h vs) :
    SearchSparseInv F0 (h.set_heap_len hl') (((vs.set .heap hpa').set .pos ps').set .score sc') :=
  let ⟨Fc, hw⟩ := hinv; by cases vs; exact ⟨Fc, { hw with witness := { hw.witness with } }⟩
private theorem searchMem_eq_gu {hp : BitVec 64} {h : FullHdr} {ext : List (BitVec 64)}
    {vs : ArrVals} {R : Mem 64 → Prop} :
    (SearchMem hp h ext vs ⋆ R) = GuMem hp h ext vs R vs.glue_used := by
  dsimp only [SearchMem, GuMem]
  rw [ArrSet.carve [.glue_used] (by decide) searchArrs_nodup (by decide)]
  simp only [ArrSet.cons, ArrSet.nil, arrset_simp, sep_emp]
  rw [← sep_assoc (Eq (h.At hp) ⋆ array64 (hp - 2304#64) ext),
    sep_swap (A := Eq (h.At hp)) (B := array64 (hp - 2304#64) ext)]; simp only [sep_assoc]
private theorem searchMem_merge_gu {hp : BitVec 64} {h : FullHdr} {ext : List (BitVec 64)}
    {vs : ArrVals} {gu' : List (BitVec 32)} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : GuMem hp h ext vs R gu' m) : (SearchMem hp h ext (vs.set .glue_used gu') ⋆ R) m := by
  rw [searchMem_eq_gu]; dsimp only [GuMem] at hm ⊢
  rw [ArrSet.set_of_not_mem (a := .glue_used) (by decide) gu']; simp only [arrset_simp]; exact hm
private theorem searchMem_eq_mabApply {hp : BitVec 64} {h : FullHdr} {ext : List (BitVec 64)}
    {vs : ArrVals} {R : Mem 64 → Prop} :
    (SearchMem hp h ext vs ⋆ R) =
      (MabApplyMem hp h vs.flags vs.heap vs.pos vs.q_stamp vs.score ⋆ (array64 (hp - 2304#64) ext ⋆
        ArrSet h (searchArrs.filter (· ∉ mabApplyArrs)) vs ⋆ swpSchedRegion h ⋆ R)) := by
  dsimp only [SearchMem, MabApplyMem]
  rw [ArrSet.carve mabApplyArrs (by decide) searchArrs_nodup (by decide),
    show ArrSet h mabApplyArrs vs = ArrSet h [.flags, .heap, .pos, .score, .q_stamp] vs from rfl]
  simp only [ArrSet.cons, ArrSet.nil, arrset_simp, sep_emp]; rw [array64_eq_array (a := h.score)]
  have h1 : ∀ A B X Y : Mem 64 → Prop, (A ⋆ B ⋆ (X ⋆ Y)) = (A ⋆ X ⋆ (B ⋆ Y)) := fun A B X Y => by
    rw [← sep_assoc (A ⋆ B) X Y, sep_swap (A := A) (B := B) (C := X), sep_assoc (A ⋆ X) B Y]
  simpa only [sep_assoc] using h1 (Eq (h.At hp)) (array64 (hp - 2304#64) ext)
    (array (t := i32) h.flags vs.flags ⋆ (array (t := i32) h.heap vs.heap ⋆
      (array (t := i32) h.pos vs.pos ⋆ (array (t := i64) h.score vs.score ⋆
        array (t := i32) h.q_stamp vs.q_stamp))))
    (ArrSet h (searchArrs.filter (· ∉ mabApplyArrs)) vs ⋆ swpSchedRegion h ⋆ R)

section GuKit
variable {Γ : Env} {Q : Post []} {X : XPost} {hp : BitVec 64} {h : FullHdr}
  {ext : List (BitVec 64)} {vs : ArrVals} {gu : List (BitVec 32)} {R : Mem 64 → Prop} {m : Mem 64}
private theorem guLdHG {off : Nat} {val : BitVec 64} {k : Val i64 → Expr Val Cont []}
    (hs : (h.toBytes.drop off).take 8 = Int.toBytes 8 val.toInt) (hg : GuInv hp h ext vs R m)
    (hk : wp Γ Q X (k val) m) (hoff : off + 8 ≤ 1152 := by decide) :
    wp Γ Q X (.let_ (Op.mk (.add i64) (.var hp, .imm (BitVec.ofNat 64 off), ())) fun p =>
      .load i64 (.var p.1) k) m := let ⟨_, _, _, hm⟩ := hg
  sA <| head_wp_load rfl (mb_ld_l hm fun h1 => mb_ld_l h1 fun h2 => mb_hdr_ld_base hoff hs h2) hk
private theorem guLdI {off : Nat} {k : Val i32 → Expr Val Cont []}
    (hm : GuMem hp h ext vs R gu m) (hi : off < gu.length) (hk : wp Γ Q X (k (gu[off]'hi)) m) :
    wp Γ Q X (.let_ (Op.mk (.add i64) (.var h.glue_used, .imm (BitVec.ofNat 64 (i32.bytes * off)),
      ())) fun p => .load i32 (.var p.1) k) m :=
  sA <| head_wp_load (addr := h.glue_used + BitVec.ofNat 64 (i32.bytes * off)) rfl
    (mb_ld_l hm fun h1 => mb_arr_r (by decide) hi h1) hk
private theorem guStG (off : Nat) {v : Arg Val i32} {k : Expr Val Cont []}
    (hg : GuInv hp h ext vs R m) (hk : ∀ m', GuInv hp h ext vs R m' → wp Γ Q X k m')
    (hlt : off < 64 := by decide) (hne : off ≠ 23 := by decide) :
    wp Γ Q X (.let_ (Op.mk (.add i64) (.var h.glue_used, .imm (BitVec.ofNat 64 (i32.bytes * off)),
      ())) fun p => .store (t := i32) v (.var p.1) k) m := let ⟨_, hl, h23, hm⟩ := hg
  sA <| head_wp_store (addr := h.glue_used + BitVec.ofNat 64 (i32.bytes * off)) rfl rfl
    (mb_st_l hm fun h1 => mb_st_r (t := i32) v.val (by decide) (hl.symm ▸ hlt) h1) fun m' hm' =>
    hk m' ⟨_, (List.length_set ..).trans hl, (List.getElem?_set_ne hne).trans h23, hm'⟩
private theorem guLdO {base idx : BitVec 32} {n : Nat} {k : Val i32 → Expr Val Cont []}
    (hm : GuMem hp h ext vs R gu m) (hn : (base + idx).toNat = n) (hi : n < gu.length)
    (hk : wp Γ Q X (k (gu[n]'hi)) m) :
    wp Γ Q X (.let_ (Op.mk (.add i32) (.imm base, .var idx, ())) fun s =>
      .let_ (Op.mk (.zext 32 64) (.var s.1, ())) fun z =>
      .let_ (Op.mk (.mul i64) (.var z.1, .imm 4#64, ())) fun o =>
      .let_ (Op.mk (.add i64) (.var h.glue_used, .var o.1, ())) fun p =>
      .load i32 (.var p.1) k) m := sA <| sZ <| ldArr (t := i32) (by decide) ((mb_z64 _).trans hn)
    (mb_ld_l hm fun h1 => mb_arr_r (by decide) hi h1) hk
end GuKit
public theorem vibesat_mab_switch_mode_wp (Γ : Env)
    (hSw : Γ.Has "kissat_switch_search_mode" switchModeSpec)
    (hRew : Γ.Has "vibesat_mab_epoch_reward" mabEpochRewardSpec)
    (hLog : Γ.Has "vibesat_mab_ilog2" mabIlog2Spec)
    (hSqrt : Γ.Has "vibesat_mab_isqrt" mabIsqrtSpec)
    (hApply : Γ.Has "vibesat_mab_apply_arm" mabApplyArmSpec) :
    ∀ a m Q X, mabSwitchModeSpec a m Q X →
      Func.wp Γ vibesat_mab_switch_mode_body a m Q X := by
  rintro ⟨hp, ⟨⟩⟩ m Q X ⟨F0, h, ext, vs, R, hm6, hb, hlen, hinv, hm, hQ⟩
  have hQv : ∀ h' ext' vs' m', M6Geom hp ext' → searchView h' = searchView h → h'.fuel = h.fuel →
      h'.oom = h.oom → ArrLensOk h' searchArrs vs' → SearchSparseInv F0 h' vs' →
      (SearchMem hp h' ext' vs' ⋆ R) m' → Q () m' := fun h' ext' vs' m' hm6' hv =>
    hQ h' ext' vs' m' hm6' (congrArg SearchCoreView.cfg hv) (congrArg SearchCoreView.cur_vars hv)
      (congrArg SearchCoreView.arena_len hv) (congrArg SearchCoreView.first_reducible hv)
      (congrArg SearchCoreView.wlen hv) (congrArg SearchCoreView.trail_end hv)
      (congrArg SearchCoreView.propagated hv) (congrArg SearchCoreView.cur_level hv)
      (congrArg SearchCoreView.tmp_len hv) (congrArg SearchCoreView.min_clr_len hv)
      (congrArg SearchCoreView.inconsistent hv) (congrArg SearchCoreView.dense_mode hv)
      (congrArg SearchCoreView.extend_len hv)
  show wp Γ Q X (@vibesat_mab_switch_mode_body Val Cont (hp, ())) m
  dsimp only [vibesat_mab_switch_mode_body]
  refine head_wp_call rfl <| hSw (hp, ()) m _ X (Kissat.Proofs.Full.search_switchMode_le (hp, ())
    m _ X ⟨F0, h, ext, vs, R, hm6, hb, hlen, hinv, by simpa [empHdrFrame, sep_emp] using hm, ?_⟩)
  intro h1 ext1 vs1 m1 hm6_1 hview1 hfl1 hoom1 hlen1 hinv1 hm1_raw
  have hb1 := searchHdrBounds_of_view hview1 hb
  have hm1 : GuMem hp h1 ext1 vs1 R vs1.glue_used m1 :=
    searchMem_eq_gu ▸ (by simpa [empHdrFrame, sep_emp] using hm1_raw)
  have hgu1_len : vs1.glue_used.length = 64 := hlen1 .glue_used (by decide)
  have hg1 : GuInv hp h1 ext1 vs1 R m1 := ⟨_, hgu1_len, rfl, hm1⟩
  have finG : ∀ {m'}, GuInv hp h1 ext1 vs1 R m' → Q () m' := fun ⟨_, hl, h23, hm'⟩ =>
    hQv h1 ext1 _ _ hm6_1 hview1 hfl1 hoom1 (arrLensOk_set hlen1 .glue_used _ hl)
      (searchSparseInv_set_gu_lt23 hinv1 h23) (searchMem_merge_gu hm')
  clear hm hm1_raw
  refine guLdHG h1.slice_glue_used hg1 <|
    guLdI (off := 8) hm1 (hgu1_len.symm ▸ (by decide)) <| jNe (fun _ => ?_) fun _ => ?_
  · exact guStG 8 hg1 fun _ hg => guStG 9 hg fun _ hg => guStG 10 hg fun _ hg =>
      guLdHG h1.slice_conflicts hg <| sT <| guStG 11 hg fun _ hg =>
      guLdHG h1.slice_q_cur_stamp hg <| sT <| guStG 12 hg fun _ hg => guStG 13 hg fun _ hg =>
      guStG 14 hg fun _ hg => guStG 15 hg fun _ hg => guStG 16 hg fun _ hg =>
      guStG 17 hg fun _ hg => guStG 18 hg fun _ hg => head_wp_ret rfl (finG hg)
  · refine guLdI (off := 9) hm1 (hgu1_len.symm ▸ (by decide)) <|
      wp_join_state1 (fun x : BitVec 32 => x) (fun ca m' => ca.toNat < 3 ∧ m1 = m') ?_
        (fun _ hCa => head_wp_cmp_uge rfl rfl <| head_wp_jnz rfl
          (fun _ => sJ (hCa 0#32 m1 ⟨by decide, rfl⟩))
          (fun hf => sJ (hCa _ m1 ⟨Nat.lt_of_not_ge (of_decide_eq_false hf), rfl⟩)))
    rintro _ ca _ ⟨hca_lt, rfl⟩; rw [Blocks.get_here]
    refine guLdHG h1.slice_conflicts hg1 <| sT <|
      guLdI (off := 11) hm1 (hgu1_len.symm ▸ (by decide)) <| head_wp_sub rfl rfl <| sZ <|
      guLdHG h1.slice_q_cur_stamp hg1 <| sT <|
      guLdI (off := 12) hm1 (hgu1_len.symm ▸ (by decide)) <| head_wp_sub rfl rfl <| sZ <|
      wp_join0 (GuInv hp h1 ext1 vs1 R) ?_ ?_
    · rintro _ m2 hg2; rw [Blocks.get_here]
      refine guLdHG h1.slice_conflicts hg2 <| sT <| guStG 11 hg2 fun m2 hg2 =>
        guLdHG h1.slice_q_cur_stamp hg2 <| sT <| guStG 12 hg2 fun m2 hg3 =>
        guLdHG h1.slice_stable hg3 <| jEq (fun _ => head_wp_ret rfl (finG hg3)) fun _ => ?_
      rcases hg3 with ⟨gu3, hgu3_len, hgu3_23, hm2⟩
      refine wp_while_break_state (α := BitVec 32) (β := BitVec 32 × Bool × BitVec 32)
        (fun b => (b.1, b.2.1, b.2.2, ()))
        (fun b m' => m2 = m' ∧ b.1.toNat < 3 ∧
          (b.2.1 = false → ∀ j < 3, (gu3[13 + j]?.getD 0#32).toNat ≠ 0))
        (fun ai => (ai, ())) (fun ai => 3 - ai.toNat)
        (fun ai m' => m2 = m' ∧ ai.toNat ≤ 3 ∧
          ∀ j < ai.toNat, (gu3[13 + j]?.getD 0#32).toNat ≠ 0) ?_ ?_
        (fun _ _ _ hL => sJ (hL 0#32 m2
          ⟨rfl, Nat.zero_le _, fun _ hj => absurd hj (Nat.not_lt_zero _)⟩))
      · rintro _ ⟨ba, fu, ai0⟩ _ ⟨rfl, hba_lt, hfn⟩; rw [Blocks.get_here]; dsimp only
        refine wp_join_state (α := BitVec 32 × BitVec 32) (fun s => (s.1, s.2, ()))
          (fun s m' => s.1.toNat < 3 ∧ m2 = m') ?_ ?_
        · rintro _ ⟨arm32, _⟩ _ ⟨_, rfl⟩; rw [Blocks.get_here]; dsimp only
          refine guStG 9 ⟨_, hgu3_len, hgu3_23, hm2⟩ fun m3 ⟨gu4, hl3, h23_3, hm3⟩ =>
            sZ <| head_wp_call_ret rfl rfl <| hApply (hp, arm32.setWidth 64, ()) m3 Q X ?_
          let vs3 := vs1.set .glue_used gu4; have hcv := hb1.dense.cur_vars_le
          have hlen3 := arrLensOk_set hlen1 .glue_used gu4 hl3
          refine ⟨h1, vs3.flags, vs3.heap, vs3.pos, vs3.q_stamp, vs3.score,
            array64 (hp - 2304#64) ext1 ⋆
              ArrSet h1 (searchArrs.filter (· ∉ mabApplyArrs)) vs3 ⋆ swpSchedRegion h1 ⋆ R,
            Nat.lt_of_le_of_lt hcv (Nat.lt_trans hb1.dense.max_vars_lt (by decide)), hcv,
            (hlen3 .flags (by decide)).symm ▸ hcv, (hlen3 .heap (by decide)).symm ▸ hcv,
            (hlen3 .pos (by decide)).symm ▸ hcv, (hlen3 .score (by decide)).symm ▸ hcv,
            (hlen3 .q_stamp (by decide)).symm ▸ hcv, searchMem_eq_mabApply ▸ searchMem_merge_gu hm3,
            fun hl4 hpa4 ps4 sc4 m4 hh4 hp4 hs4 hm4 => by
              have hcfg : h1.CfgEq (h1.set_heap_len hl4) := by cases h1; rfl
              have hl4' := arrLensOk_subset_congr_hdr hcfg (List.Subset.refl _) hlen3
              refine hQv _ ext1 _ m4 hm6_1 (by cases h1; exact hview1) (by cases h1; exact hfl1)
                (by cases h1; exact hoom1) (arrLensOk_set (arrLensOk_set (arrLensOk_set hl4' .heap
                  hpa4 (hh4.trans (hl4' .heap (by decide)))) .pos ps4
                  (hp4.trans (hl4' .pos (by decide)))) .score sc4
                  (hs4.trans (hl4' .score (by decide))))
                (searchSparseInv_mab_apply (searchSparseInv_set_gu_lt23 hinv1 h23_3)) ?_
              rw [searchMem_eq_mabApply, ← ArrSet.congr_hdr hcfg, swpSchedRegion_cfgEq hcfg,
                ArrSet.set_of_not_mem (a := .score) (by decide) sc4,
                ArrSet.set_of_not_mem (a := .pos) (by decide) ps4,
                ArrSet.set_of_not_mem (a := .heap) (by decide) hpa4]
              simp only [arrset_simp]; exact hm4⟩
        · intro _ hArm
          refine head_wp_jnz rfl (fun _ => sJ (hArm (ba, ai0) m2 ⟨hba_lt, rfl⟩)) fun hfu => ?_
          have hp_nz : ∀ (i : BitVec 32) (hi : i.toNat < 3),
              (gu3[13 + i.toNat]'(hgu3_len.symm ▸ (mb_off3 (k := 13) (by decide) hi).2.1)).setWidth
                64 ≠ 0#64 := fun i hi heq => by
            have hnz := hfn hfu i.toNat hi
            rw [List.getElem?_eq_getElem (hgu3_len.symm ▸ (mb_off3 (k := 13) (by decide) hi).2.1),
              Option.getD_some] at hnz; exact hnz (mb_z64 _ ▸ congrArg BitVec.toNat heq)
          refine guLdI (off := 10) hm2 (hgu3_len.symm ▸ (by decide)) <| sZ <| sA <|
            head_wp_call rfl <| hLog _ m2 _ X <| sA <|
            wp_while_state (α := BitVec 32 × BitVec 32 × BitVec 64)
              (fun s => (s.1, s.2.1, s.2.2, ())) (fun s => 3 - s.2.1.toNat)
              (fun s m' => m2 = m' ∧ s.2.1.toNat ≤ 3 ∧ s.1.toNat < 3)
              (fun _ hL => sJ (hL (ba, 0#32, 0#64) m2 ⟨rfl, Nat.zero_le _, hba_lt⟩)) ?_
          rintro _ ⟨ba2, ai2, bv2⟩ _ ⟨rfl, hai2_le, hba2_lt⟩ hRec; rw [Blocks.get_here]; dsimp only
          refine jUltI (fun hai2 => ?_) (fun _ => sJ (hArm (ba2, ai2) m2 ⟨hba2_lt, rfl⟩))
          have h13 := mb_off3 (k := 13) (by decide) hai2
          have h16 := mb_off3 (k := 16) (by decide) hai2; have hs := mb_step3 hai2
          refine guLdO hm2 h13.1 (hgu3_len.symm ▸ h13.2.1) <| sZ <|
            guLdO hm2 h16.1 (hgu3_len.symm ▸ h16.2.1) <| sZ <|
            head_wp_udiv rfl rfl (hp_nz ai2 hai2) <| head_wp_sext rfl (by decide) <|
            head_wp_shl_imm rfl rfl <| head_wp_udiv rfl rfl (hp_nz ai2 hai2) <|
            head_wp_call rfl <| hSqrt _ m2 _ X <| head_wp_mul rfl rfl <|
            head_wp_sext rfl (by decide) <| head_wp_lshr_imm rfl rfl <| jVal (t := i64) ?_
              fun _ hSc => head_wp_not_bits rfl <| head_wp_sub rfl rfl <|
                jUgt (fun _ => head_wp_not_bits rfl <| sJ (hSc _)) (fun _ => sA <| sJ (hSc _))
          intro _ _; rw [Blocks.get_here]
          exact wp_join_state (α := BitVec 32 × BitVec 64) (fun s => (s.1, s.2, ()))
            (fun s m' => s.1.toNat < 3 ∧ m2 = m') (fun _ s _ ⟨hba3, rfl⟩ => by
              rw [Blocks.get_here]; dsimp only
              exact sA <| sJ (hRec (s.1, ai2 + 1#32, s.2) m2 hs.2 ⟨rfl, hs.1 ▸ hai2, hba3⟩))
            fun _ hUpd => jEq (fun _ => sJ (hUpd (ai2, _) m2 ⟨hai2, rfl⟩)) fun _ =>
              jUgt (fun _ => sJ (hUpd (ai2, _) m2 ⟨hai2, rfl⟩))
                (fun _ => sJ (hUpd (ba2, bv2) m2 ⟨hba2_lt, rfl⟩))
      · rintro _ _ ai _ hB hL ⟨rfl, hai_le, hprev⟩; rw [Blocks.get_here]; dsimp only
        refine jUltI (fun hai => ?_) fun hai_ge => ?_
        · have h13 := mb_off3 (k := 13) (by decide) hai; have hs := mb_step3 hai
          exact guLdO hm2 h13.1 (hgu3_len.symm ▸ h13.2.1) <| jEq
            (fun _ => sJ (hB (ai, true, ai) m2 ⟨rfl, hai, fun hf => Bool.noConfusion hf⟩))
            fun hne => sA <| sJ (hL (ai + 1#32) m2 hs.2 ⟨rfl, hs.1 ▸ hai, fun j hj => by
              rw [hs.1] at hj; rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
              · exact hprev j hlt
              · rw [List.getElem?_eq_getElem (hgu3_len.symm ▸ h13.2.1), Option.getD_some]
                exact fun hz => beq_eq_false_iff_ne.mp hne (BitVec.eq_of_toNat_eq hz)⟩)
        · exact sJ (hB (0#32, false, ai) m2 ⟨rfl, show (0#32 : BitVec 32).toNat < 3 from by decide,
            fun _ j hj => hprev j ((Nat.le_antisymm hai_le hai_ge) ▸ hj)⟩)
    · intro _ hGu2
      refine jUgt (fun _ => ?_) (fun _ => sJ (hGu2 m1 hg1))
      refine head_wp_call rfl <| hRew _ m1 _ X <| jVal (t := i32) ?_ fun _ hR32 =>
        jUgt (fun _ => sJ (hR32 _)) (fun _ => sT <| sJ (hR32 _))
      intro _ _; rw [Blocks.get_here]
      have h16 := mb_off3 (k := 16) (by decide) hca_lt
      have h13 := mb_off3 (k := 13) (by decide) hca_lt
      refine guLdO hm1 h16.1 (hgu1_len.symm ▸ h16.2.1) <| sA <| sZ <| head_wp_mul rfl rfl <| sA <|
        jVal (t := i32) ?_ fun _ hNr => head_wp_sub rfl rfl <| jUgt (fun _ => sJ (hNr _))
          (fun _ => sA <| sJ (hNr _))
      intro _ nrew; rw [Blocks.get_here]
      refine head_wp_store rfl (mb_addr (t := i32) (by decide) ((mb_z64 _).trans h16.1))
        (mb_st_l hm1 fun h1 => mb_st_r (t := i32) nrew (by decide) (hgu1_len.symm ▸ h16.2.1) h1)
        fun m1a hm1a => ?_
      have hg1a_l : (vs1.glue_used.set (16 + ca.toNat) nrew).length = 64 :=
        (List.length_set ..).trans hgu1_len
      have hg1a_23 : (vs1.glue_used.set (16 + ca.toNat) nrew)[23]? = vs1.glue_used[23]? :=
        List.getElem?_set_ne h16.2.2
      refine wp_join0 (GuInv hp h1 ext1 vs1 R) ?_ ?_
      · rintro _ m1b ⟨gu1b, hlen1b, h23_1b, hm1b⟩; rw [Blocks.get_here]
        exact wp_join0 (GuInv hp h1 ext1 vs1 R)
          (fun _ m1c hi => by rw [Blocks.get_here]; exact sJ (hGu2 m1c hi))
          fun _ hJ1c => guLdI (off := 10) hm1b (hlen1b.symm ▸ (by decide)) <| jUltI (fun _ =>
            guLdI (off := 10) hm1b (hlen1b.symm ▸ (by decide)) <| sA <|
            guStG 10 ⟨_, hlen1b, h23_1b, hm1b⟩ fun m1c hg1c => sJ (hJ1c m1c hg1c))
            (fun _ => sJ (hJ1c m1b ⟨gu1b, hlen1b, h23_1b, hm1b⟩))
      · intro _ hJ1b
        exact guLdO hm1a h13.1 (hg1a_l.symm ▸ h13.2.1) <| jUltI (fun _ =>
          sA <| sZ <| head_wp_mul rfl rfl <| sA <| guLdO hm1a h13.1 (hg1a_l.symm ▸ h13.2.1) <| sA <|
          head_wp_store rfl (mb_addr (t := i32) (by decide) ((mb_z64 _).trans h13.1))
            (mb_st_l hm1a fun h1 => mb_st_r (t := i32) _ (by decide) (hg1a_l.symm ▸ h13.2.1) h1)
            fun m1b hm1b => sJ (hJ1b m1b ⟨_, (List.length_set ..).trans hg1a_l,
              (List.getElem?_set_ne h13.2.2).trans hg1a_23, hm1b⟩))
          (fun _ => sJ (hJ1b m1a ⟨_, hg1a_l, hg1a_23, hm1a⟩))

/-- `mabSwitchModeSpec` directly discharges Kissat's `searchM6ScalarSpecWith [] empHdrFrame`. -/
public theorem mabSwitchModeSpec_implies_searchM6 :
    ∀ a m Q X, searchM6ScalarSpecWith [] empHdrFrame a m Q X →
      mabSwitchModeSpec a m Q X := by
  rintro ⟨hp, ⟨⟩⟩ m Q X ⟨F0, h, ext, vs, R, hm6, hb, hlen, hinv, hm, hQ⟩
  refine ⟨F0, h, ext, vs, R, hm6, hb, hlen, hinv, by simpa [empHdrFrame, sep_emp] using hm,
    fun h' ext' vs' m' hm6' hcfg hcv hal hfr hwl hte hpr hcl htl hmc hinc hdm hel hfl hoom
      hlen' hinv' hm' => hQ h' ext' vs' m' hm6' (by
        unfold searchView
        rw [hcfg.symm, hcv, hal, hfr, hwl, hte, hpr, hcl, htl, hmc, hel, hdm, hinc, hoom])
      hfl hoom hlen' hinv' (by simpa [empHdrFrame, sep_emp] using hm')⟩
/-! ## 3. Canonical `TableImpl` Assembly for `Vibesat.Mab` -/
/-- Upstream Kissat dependencies required by `Vibesat.Mab.Src.fns`. -/
@[expose] public def deps : List SpecEntry :=
  [ ⟨"f64u_add", [i64, i64], [i64], f64uAddSpec, true⟩
  , ⟨"f64u_mul", [i64, i64], [i64], f64uMulSpec, true⟩
  , ⟨"f64u_from_u64", [i64], [i64], f64uFromU64Spec, true⟩
  , ⟨"kissat_push_heap", [i64, i32], [], pushHeapSpec, true⟩
  , ⟨"kissat_switch_search_mode", [i64], [], switchModeSpec, true⟩ ]
public theorem specs_sigs : Spec.specs.map SpecEntry.sig = Src.fns.map Fn.sig := by decide
private theorem sat_at {Γ : Env} {tbl : List SpecEntry} (hSat : Γ.Sat tbl) (i : Nat)
    {nm : String} {as bs : List Ty} {S : Spec as bs}
    (hmem : tbl[i]? = some ⟨nm, as, bs, S, true⟩) (hxf : S.XFree) : Γ.Has nm S :=
  Env.Sat.has hSat (List.mem_of_getElem? hmem) hxf
public theorem cert (Γ : Env) (hDeps : Γ.Sat deps) (hSelf : Γ.Sat Spec.specs) :
    TableImpl Γ Src.fns Spec.specs :=
  let hLog := sat_at hSelf 0 rfl mabIlog2Spec_xfree
  let hSqrt := sat_at hSelf 1 rfl mabIsqrtSpec_xfree
  ⟨⟨⟨rfl, rfl, rfl⟩, vibesat_mab_ilog2_wp Γ⟩, ⟨⟨rfl, rfl, rfl⟩, vibesat_mab_isqrt_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, vibesat_mab_epoch_reward_wp Γ hLog⟩,
    ⟨⟨rfl, rfl, rfl⟩, vibesat_mab_ucb1_select_wp Γ hLog hSqrt⟩,
    ⟨⟨rfl, rfl, rfl⟩, vibesat_mab_apply_arm_wp Γ
      (sat_at hDeps 0 rfl (fun _ _ _ _ _ h => h)) (sat_at hDeps 1 rfl (fun _ _ _ _ _ h => h))
      (sat_at hDeps 2 rfl (fun _ _ _ _ _ h => h)) (sat_at hDeps 3 rfl (fun _ _ _ _ _ h => h))⟩,
    ⟨⟨rfl, rfl, rfl⟩, vibesat_mab_switch_mode_wp Γ (sat_at hDeps 4 rfl (fun _ _ _ _ _ h => h))
      (sat_at hSelf 2 rfl mabEpochRewardSpec_xfree) hLog hSqrt
      (sat_at hSelf 4 rfl mabApplyArmSpec_xfree)⟩, trivial⟩

end LeanQbe.T.Examples.Vibesat.Mab.Proofs
