/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Congruence
public import LeanQbe.T.Examples.Kissat.Src.Congruence
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Kissat.Proofs.Congruence.WorklistPhases
import LeanQbe.T.Logic.FrameCalc.HeadRules

/-!
# Congruence Worklist Extract WP Proof (`Proofs.Congruence.kissat_congruence_worklist_extract`)

Canonical V2 `Func.wp` proof for `kissat_congruence_worklist_extract` against
`congWorklistExtractSpec`. Zero `FullMem`, zero `Proof.*`, zero `public section`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.Proofs.Congruence

open Std Std.Internal.Sat LeanQbe.T LeanQbe.T.FC FC.Head
open LeanQbe.T.Examples.Kissat.Ref LeanQbe.T.Examples.Kissat.Src.Congruence
open LeanQbe.T.Examples.Kissat.Spec LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Congruence

/-! ## 0. Pure `Nat`/`BitVec`, Separation & `FC.Head` Micro-Kit -/

private abbrev WeScrRem (h : FullHdr) (vs : ArrVals) (R : Mem 64 → Prop) : Mem 64 → Prop :=
  ArrSet h (congEvalGateArrs.filter (· ≠ .scratch_buf)) vs ⋆ R

private theorem we_le_add_r {a b c : Nat} (h : a + b ≤ c) : a ≤ c :=
  Nat.le_trans (Nat.le_add_right a b) h
private theorem we_le_add_l {a b c : Nat} (h : a + b ≤ c) : b ≤ c :=
  Nat.le_trans (Nat.le_add_left b a) h
private theorem we_add_lt {a b c d : Nat} (h1 : b < c) (h2 : a + c ≤ d) : a + b < d :=
  Nat.lt_of_lt_of_le (Nat.add_lt_add_left h1 a) h2
private theorem we_add_ne {c a b : Nat} (h : a ≠ b) : c + a ≠ c + b :=
  fun e => h (Nat.add_left_cancel e)
private theorem we_sub_succ {n k : Nat} (hk : k < n) : n - (k + 1) < n - k :=
  Nat.sub_lt_sub_left hk (Nat.lt_succ_self k)
private theorem we_lt_succ_ne {a b : Nat} (h1 : a < b + 1) (h2 : a ≠ b) : a < b :=
  Nat.lt_of_le_of_ne (Nat.le_of_lt_succ h1) h2
private theorem we_out_ne {a len idx k : Nat} (hk : k < len) (h : idx < a ∨ a + len ≤ idx) :
    a + k ≠ idx :=
  h.elim (fun h1 => Nat.ne_of_gt (Nat.lt_of_lt_of_le h1 (Nat.le_add_right a k)))
    (fun h2 => Nat.ne_of_lt (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hk a) h2))
private theorem we_disj_ne {a b len i k : Nat} (hab : a + len ≤ b) (hi : i < len) : a + i ≠ b + k :=
  Nat.ne_of_lt (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hi a)
    (Nat.le_trans hab (Nat.le_add_right b k)))
private theorem we_add64 {a b : BitVec 64} (h : a.toNat + b.toNat < 2 ^ 64) :
    (a + b).toNat = a.toNat + b.toNat := by rw [BitVec.toNat_add, Nat.mod_eq_of_lt h]
private theorem we_add64_k (a : BitVec 64) (k : Nat) (h : a.toNat + k < 2 ^ 64) :
    (a + BitVec.ofNat 64 k).toNat = a.toNat + k := by
  have hk := Nat.lt_of_le_of_lt (Nat.le_add_left k a.toNat) h
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk, Nat.mod_eq_of_lt h]
private theorem we_add64_1_lt {a : BitVec 64} {n : Nat} (h : a.toNat < n) (hn : n < 2 ^ 64) :
    (a + 1#64).toNat = a.toNat + 1 :=
  we_add64_k a 1 (Nat.lt_of_le_of_lt (Nat.succ_le_of_lt h) hn)
private theorem we_add64_ofNat {off : Nat} {i : BitVec 64} (h : off + i.toNat < 2 ^ 64) :
    (BitVec.ofNat 64 off + i).toNat = off + i.toNat := by
  have ho := Nat.lt_of_le_of_lt (Nat.le_add_right off i.toNat) h
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ho, Nat.mod_eq_of_lt h]
private theorem we_add64_2_zext {g : BitVec 64} {s : BitVec 32}
    (h : g.toNat + 2 + s.toNat < 2 ^ 64) :
    (g + 2#64 + s.setWidth 64).toNat = g.toNat + 2 + s.toNat := by
  have h2 := we_add64_k g 2 (Nat.lt_of_le_of_lt (Nat.le_add_right _ _) h)
  rw [we_add64 (by rw [h2, wl_zext32_toNat]; exact h), h2, wl_zext32_toNat]
private theorem we_addr4 (base idx : BitVec 64) {n : Nat} (hn : idx.toNat = n) :
    base + idx * 4#64 = base + BitVec.ofNat 64 (i32.bytes * n) :=
  congrArg (base + ·) <| BitVec.eq_of_toNat_eq <| by
    rw [BitVec.toNat_mul, hn, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by decide : 4 < 2 ^ 64), Nat.mul_comm]; rfl
private theorem we_sep2_in {A B C : Mem 64 → Prop} {m : Mem 64} (h : (A ⋆ B ⋆ C) m) :
    (B ⋆ (A ⋆ C)) m := by rw [Std.ExtHashMap.sep_comm A B, Std.ExtHashMap.sep_assoc] at h; exact h
private theorem we_sep2_out {A B C : Mem 64 → Prop} {m : Mem 64} (h : (B ⋆ (A ⋆ C)) m) :
    (A ⋆ B ⋆ C) m := by rw [← Std.ExtHashMap.sep_assoc, Std.ExtHashMap.sep_comm B A] at h; exact h
private theorem we_pack_scr {h : FullHdr} {hp : BitVec 64} {vs : ArrVals}
    {scr' : List (BitVec 32)} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scr' ⋆ WeScrRem h vs R) m) :
    EvHeap h hp (vs.set .scratch_buf scr') R m := by
  have hm' : (Eq ((h.set_res_sz h.res_sz).At hp) ⋆ array (t := i32) h.scratch_buf scr' ⋆
      WeScrRem h vs R) m := by rw [wl_set_res_sz_self h]; exact hm
  have hp' := wl_pack_set_scr hm'; rw [wl_set_res_sz_self h] at hp'; exact hp'

section HeadKit
variable {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}

private theorem we_ld_hdr_ev {h : FullHdr} {hp : BitVec 64} {vs : ArrVals} {R : Mem 64 → Prop}
    {off : Nat} {val : BitVec 64} {k : Val i64 → Expr Val Cont [i64]} (hoff : off + 8 ≤ 1152)
    (hslice : (h.toBytes.drop off).take 8 = Int.toBytes 8 val.toInt)
    (hm : EvHeap h hp vs R m) (hk : wp Γ Q X (k val) m) :
    wp Γ Q X (.let_ ⟨.add i64, (.var hp, (.imm (BitVec.ofNat 64 off), ()))⟩ fun p =>
      .load i64 (.var p.fst) k) m := by
  have hm' : (bytes hp h.toBytes ⋆ (ArrSet h congEvalGateArrs vs ⋆ R)) m := by
    dsimp only [EvHeap] at hm; rwa [Std.ExtHashMap.sep_assoc] at hm
  have hbl := FullHdr.toBytes_length h
  have hsp := bytes_slice hp h.toBytes off 8 (hbl.symm ▸ hoff) (hbl.symm ▸ (by decide))
  rw [hslice] at hsp; rw [hsp, Std.ExtHashMap.sep_assoc] at hm'
  exact head_wp_add rfl rfl <| wp_load_cell64 hm' hk
private theorem we_ld32 {A R : Mem 64 → Prop} {base idx : BitVec 64} {xs : List (BitVec 32)}
    {n : Nat} {v : BitVec 32} {k : Val i32 → Expr Val Cont [i64]}
    (hn : idx.toNat = n) (hlt : n < xs.length) (hv : xs[n]'hlt = v)
    (hm : (A ⋆ array (t := i32) base xs ⋆ R) m) (hk : wp Γ Q X (k v) m) :
    wp Γ Q X (.let_ ⟨.mul i64, (.var idx, (.imm 4, ()))⟩ fun p1 =>
      .let_ ⟨.add i64, (.var base, (.var p1.fst, ()))⟩ fun p2 =>
      .load i32 (.var p2.fst) k) m :=
  head_wp_mul rfl rfl <| head_wp_add rfl rfl <|
    wp_load_array (t := i32) (by decide) (we_addr4 base idx hn) hlt (we_sep2_in hm) (hv.symm ▸ hk)
private theorem we_add_ld32 {A R : Mem 64 → Prop} {base a : BitVec 64} {b : Arg Val i64}
    {xs : List (BitVec 32)} {n : Nat} {v : BitVec 32} {k : Val i32 → Expr Val Cont [i64]}
    (hn : (a + b.val).toNat = n) (hlt : n < xs.length) (hv : xs[n]'hlt = v)
    (hm : (A ⋆ array (t := i32) base xs ⋆ R) m) (hk : wp Γ Q X (k v) m) :
    wp Γ Q X (.let_ ⟨.add i64, (.var a, (b, ()))⟩ fun p0 =>
      .let_ ⟨.mul i64, (.var p0.fst, (.imm 4, ()))⟩ fun p1 =>
      .let_ ⟨.add i64, (.var base, (.var p1.fst, ()))⟩ fun p2 =>
      .load i32 (.var p2.fst) k) m :=
  head_wp_add rfl rfl <| we_ld32 hn hlt hv hm hk
private theorem we_add_st32 {A R : Mem 64 → Prop} {base a : BitVec 64} {b : Arg Val i64}
    {xs : List (BitVec 32)} {n : Nat} {v : Arg Val i32} {k : Expr Val Cont [i64]}
    (hn : (a + b.val).toNat = n) (hlt : n < xs.length) (hm : (A ⋆ array (t := i32) base xs ⋆ R) m)
    (hk : ∀ m', (A ⋆ array (t := i32) base (xs.set n v.val) ⋆ R) m' → wp Γ Q X k m') :
    wp Γ Q X (.let_ ⟨.add i64, (.var a, (b, ()))⟩ fun p0 =>
      .let_ ⟨.mul i64, (.var p0.fst, (.imm 4, ()))⟩ fun p1 =>
      .let_ ⟨.add i64, (.var base, (.var p1.fst, ()))⟩ fun p2 =>
      .store (t := i32) v (.var p2.fst) k) m :=
  head_wp_add rfl rfl <| head_wp_mul rfl rfl <| head_wp_add rfl rfl <|
    wp_store_array (t := i32) (by decide) (we_addr4 base (a + b.val) hn) hlt (we_sep2_in hm)
      fun m' hm' => hk m' (we_sep2_out hm')
private theorem we_jnz_ult {n : Nat} {a b : Arg Val (.bits n)} {va vb : BitVec n}
    {e₁ e₂ : Expr Val Cont [i64]} (ha : a.val = va) (hb : b.val = vb)
    (hT : va.toNat < vb.toNat → wp Γ Q X e₁ m) (hF : vb.toNat ≤ va.toNat → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ ⟨.cmp .ult (.bits n) .bool rfl, (a, (b, ()))⟩ fun c =>
      .jnz (.var c.fst) e₁ e₂) m :=
  head_wp_cmp_ult ha hb <| head_wp_jnz rfl
    (fun h => hT (of_decide_eq_true h)) (fun h => hF (Nat.le_of_not_lt (of_decide_eq_false h)))
private theorem we_jnz_ugt {n : Nat} {a b : Arg Val (.bits n)} {va vb : BitVec n}
    {e₁ e₂ : Expr Val Cont [i64]} (ha : a.val = va) (hb : b.val = vb)
    (hT : vb.toNat < va.toNat → wp Γ Q X e₁ m) (hF : va.toNat ≤ vb.toNat → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ ⟨.cmp .ugt (.bits n) .bool rfl, (a, (b, ()))⟩ fun c =>
      .jnz (.var c.fst) e₁ e₂) m :=
  head_wp_cmp_ugt ha hb <| head_wp_jnz rfl
    (fun h => hT (of_decide_eq_true h)) (fun h => hF (Nat.le_of_not_lt (of_decide_eq_false h)))
private theorem we_jnz_eq {n : Nat} {a b : Arg Val (.bits n)} {va vb : BitVec n}
    {e₁ e₂ : Expr Val Cont [i64]} (ha : a.val = va) (hb : b.val = vb)
    (hT : va = vb → wp Γ Q X e₁ m) (hF : va ≠ vb → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ ⟨.cmp .eq (.bits n) .bool rfl, (a, (b, ()))⟩ fun c =>
      .jnz (.var c.fst) e₁ e₂) m :=
  head_wp_cmp_eq ha hb <| head_wp_jnz rfl
    (fun h => hT (beq_iff_eq.mp h)) (fun h => hF (beq_eq_false_iff_ne.mp h))
private theorem we_jnz_ne {n : Nat} {a b : Arg Val (.bits n)} {va vb : BitVec n}
    {e₁ e₂ : Expr Val Cont [i64]} (ha : a.val = va) (hb : b.val = vb)
    (hT : va ≠ vb → wp Γ Q X e₁ m) (hF : va = vb → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ ⟨.cmp .ne (.bits n) .bool rfl, (a, (b, ()))⟩ fun c =>
      .jnz (.var c.fst) e₁ e₂) m :=
  head_wp_cmp_ne ha hb <| head_wp_jnz rfl
    (fun h => hT (bne_iff_ne.mp h)) (fun h => hF (bne_eq_false_iff_eq.mp h))
end HeadKit

/-! ## 1. Main Gate-Extraction Loop Sub-Expression & WP Theorem -/

private noncomputable def wl_ext_mainLoopExpr {V : Ty → Type} {L : List Ty → Type}
    (hp gLen ctrlOff tlim scrPtr : V i64) (occU : V i32)
    (bkt64 htOff tail64 htSzInit dummy : V i64) :
    Expr V L [i64] :=
  .group (sig := [[i64, i64, i64, i64, i64]]) (fun Js => .cons (fun p_47 =>
    .group (sig := [[]]) (fun _Js_1 => .cons (fun _p_48 =>
      .group (sig := [[i64]]) (fun _Js_2 => .cons (fun p => .ret (.var p.fst, ())) .nil)
      fun Js_2 =>
      .let_ ⟨.add i64, (.var hp, (.imm 1024, ()))⟩ fun p =>
      .load i64 (.var p.fst) fun ld =>
      .let_ ⟨.cmp .ne i64 .bool rfl, (.var ld, (.imm 0, ()))⟩ fun p =>
      .jnz (.var p.fst) (.jump Js_2.fst (.imm 20, ())) (.jump Js_2.fst (.imm 1, ()))
    ) .nil) fun Js_1 =>
    .let_ ⟨.cmp .ult i64 .bool rfl, (.var p_47.snd.snd.snd.snd.fst, (.var gLen, ()))⟩ fun p_48 =>
    .jnz (.var p_48.fst) (
      .let_ ⟨.add i64, (.var hp, (.imm 1024, ()))⟩ fun p_49 =>
      .load i64 (.var p_49.fst) fun ld_8 =>
      .let_ ⟨.cmp .eq i64 .bool rfl, (.var ld_8, (.imm 0, ()))⟩ fun p_50 =>
      .jnz (.var p_50.fst) (
        .let_ ⟨.cmp .ult i64 .bool rfl, (.var p_47.snd.snd.snd.fst, (.var tlim, ()))⟩ fun p_51 =>
        .jnz (.var p_51.fst) (
          .let_ ⟨.add i64, (.var p_47.snd.snd.snd.snd.fst, (.imm 1, ()))⟩ fun p_52 =>
          .let_ ⟨.mul i64, (.var p_52.fst, (.imm 4, ()))⟩ fun p_53 =>
          .let_ ⟨.add i64, (.var scrPtr, (.var p_53.fst, ()))⟩ fun p_54 =>
          .load i32 (.var p_54.fst) fun ld_9 =>
          .group (sig := [[i32]]) (fun _Js_2 => .cons (fun p_55 =>
            .group (sig := [[i32]]) (fun _Js_3 => .cons (fun p_56 =>
              .let_ ⟨.add i64, (.var p_47.snd.snd.snd.snd.fst, (.imm 2, ()))⟩ fun p_57 =>
              .let_ ⟨.zext 32 64, (.var p_56.fst, ())⟩ fun p_58 =>
              .let_ ⟨.add i64, (.var p_57.fst, (.var p_58.fst, ()))⟩ fun p_59 =>
              .let_ ⟨.add i64, (.var p_47.snd.snd.snd.fst, (.imm 2, ()))⟩ fun p_60 =>
              .call (as := [i64, i64, i64, i64, i32, i64]) (bs := [i64])
                "kissat_congruence_eval_gate"
                (.var hp, (.var p_47.snd.snd.snd.snd.fst, (.var htOff, (.var p_47.fst,
                  (.imm 2, (.var ctrlOff, ())))))) fun p_61 =>
              .let_ ⟨.and i64, (.var p_61.fst, (.imm 2, ()))⟩ fun p_62 =>
              .let_ ⟨.cmp .ne i64 .bool rfl, (.var p_62.fst, (.imm 0, ()))⟩ fun p_63 =>
              .jnz (.var p_63.fst) (.ret (.imm 20, ())) (
                .group (sig := [[i64]]) (fun _Js_4 => .cons (fun p_64 =>
                  wl_ext_growRehashExpr hp scrPtr tlim htOff p_47.fst p_59.fst ctrlOff
                    p_64.fst p_60.fst p_47.snd.fst Js.fst) .nil) fun Js_4 =>
                wl_ext_pushBlockExpr scrPtr occU bkt64 tail64 ctrlOff
                  p_47.snd.snd.fst p_47.snd.snd.snd.snd.fst p_61.fst p_55.fst Js_4.fst)
            ) .nil) fun Js_3 =>
              .let_ ⟨.and i32, (.var ld_9, (.imm 134217728, ()))⟩ fun p =>
              .let_ ⟨.cmp .ne i32 .bool rfl, (.var p.fst, (.imm 0, ()))⟩ fun p =>
              .jnz (.var p.fst) (.jump Js_3.fst (.imm 3, ()))
                (.jump Js_3.fst (.var p_55.fst, ()))
          ) .nil) fun Js_2 =>
            .let_ ⟨.lshr i32, (.var ld_9, (.imm 28, ()))⟩ fun p =>
            .let_ ⟨.cmp .eq i32 .bool rfl, (.var p.fst, (.imm 3, ()))⟩ fun p =>
            .jnz (.var p.fst)
              (.let_ ⟨.and i32, (.var ld_9, (.imm 67108863, ()))⟩ fun p =>
                .jump Js_2.fst (.var p.fst, ()))
              (.let_ ⟨.and i32, (.var ld_9, (.imm 255, ()))⟩ fun p =>
                .jump Js_2.fst (.var p.fst, ()))
        ) (.jump Js_1.fst ())
      ) (.jump Js_1.fst ())
    ) (.jump Js_1.fst ())
  ) .nil) fun Js =>
    .jump Js.fst (.var htSzInit, (.var dummy, (.var gLen, (.imm 0, (.imm 0, ())))))

private theorem wl_ext_mainLoop_wp (Γ : Env)
    (hEval : Γ.Has "kissat_congruence_eval_gate" congEvalGateSpec)
    {F0 : CNF Nat} {F_cur : List (List Nat)}
    {occ_bkt bkt_off tail_off inq_off q_off ht_off ht_sz_0 : Nat}
    {h0 h_init : FullHdr} {vs0 vs_init : ArrVals}
    {hp g_len ctrl_off tlim dummy : BitVec 64} {m_init : Mem 64}
    {R : Mem 64 → Prop} {Q : Post [i64]} {X : XPost}
    (hg_le : g_len.toNat ≤ ctrl_off.toNat)
    (hc_cap : ctrl_off.toNat < h0.scratch_cap.toNat)
    (htlim_le : tlim.toNat ≤ 2 ^ 63 - 1)
    (hht_pos0 : 0 < ht_sz_0) (hht_bnd0 : ht_sz_0 < 2 ^ 30)
    (hg_ht_le : g_len.toNat ≤ ht_off) (hht_cap0 : ht_off + ht_sz_0 ≤ h0.scratch_cap.toNat)
    (hho_n : (BitVec.ofNat 64 ht_off).toNat = ht_off)
    (hht0_n : (BitVec.ofNat 64 ht_sz_0).toNat = ht_sz_0)
    (_hbo_n : (BitVec.ofNat 64 bkt_off).toNat = bkt_off)
    (_hto_n : (BitVec.ofNat 64 tail_off).toNat = tail_off)
    (ho_pos : 0 < occ_bkt) (hopow : ∃ p, 1 ≤ p ∧ p ≤ 22 ∧ occ_bkt = 2 ^ p)
    (hin0 : CongGateInSeq vs_init.scratch_buf g_len.toNat 0 0)
    (hc10_i : vs_init.scratch_buf[ctrl_off.toNat + 10]? = some 0xFFFFFFFF#32)
    (hc11_i : vs_init.scratch_buf[ctrl_off.toNat + 11]? = some 0#32)
    (hok_init : WlStOk F0 F_cur g_len.toNat ctrl_off.toNat occ_bkt bkt_off tail_off inq_off q_off
      ht_off ht_sz_0 g_len.toNat h0 h_init vs0 vs_init)
    (hm_init : EvHeap h_init hp vs_init R m_init)
    (hQ : ∀ (r : BitVec 64) (h' : FullHdr) (vs' : ArrVals) (ht_sz' : Nat) (m' : Mem 64),
      h0.CfgEq h' → ArrLensOk h' congEvalGateArrs vs' → CongDenseCore F0 F_cur h' vs' →
      CongLitMarksClear h'.max_vars.toNat vs'.lit_mark →
      h'.cur_vars = h0.cur_vars → h'.fuel = h0.fuel → h'.arena_len = h0.arena_len →
      h'.tmp_len = h0.tmp_len → h'.min_clr_len = h0.min_clr_len →
      h'.extend_len = h0.extend_len → h'.delayed_len = h0.delayed_len → h'.d = h0.d →
      arenaClauseRefs vs'.arena h'.arena_len.toNat =
        arenaClauseRefs vs0.arena h0.arena_len.toNat →
      CongReprInv F_cur (2 * h'.cur_vars.toNat) vs'.repr →
      CongGateSeqOk congAndArityMax F_cur h'.cur_vars.toNat vs'.scratch_buf g_len.toNat 0 →
      CongCtrlLayout h' vs'.scratch_buf g_len.toNat ctrl_off.toNat occ_bkt bkt_off tail_off
        inq_off q_off ht_off ht_sz' →
      CongHtInv congAndArityMax F_cur h'.cur_vars.toNat vs'.scratch_buf vs'.scratch_buf
        g_len.toNat ht_off ht_sz' →
      (∃ occ_end, CongOccListsOk g_len.toNat occ_end ctrl_off.toNat occ_bkt bkt_off tail_off
        vs'.scratch_buf) →
      (r = 1#64 ∨ r = 20#64) → (r = 20#64 → F0.Unsat) →
      vs'.glue_used[23]? = vs0.glue_used[23]? → EvHeap h' hp vs' R m' → Q (r, ()) m') :
    wp Γ Q X (wl_ext_mainLoopExpr hp g_len ctrl_off tlim h0.scratch_buf (BitVec.ofNat 32 occ_bkt)
      (BitVec.ofNat 64 bkt_off) (BitVec.ofNat 64 ht_off) (BitVec.ofNat 64 tail_off)
      (BitVec.ofNat 64 ht_sz_0) dummy) m_init := by
  have hsc := hok_init.1.core.caps.scratch_cap_lt; unfold dimacsBound at hsc
  have hscp_i := wl_scap_congr hok_init.1.hdr.cfg
  dsimp only [wl_ext_mainLoopExpr]
  refine wp_loop_inv
    (Inv := fun (ht_sz_m, _dm, occ_end_m, tk_m, g_m, ()) mm => ∃ hm vsm,
      0 < ht_sz_m.toNat ∧ ht_sz_m.toNat < 2 ^ 30 ∧
      ht_off + ht_sz_m.toNat ≤ h0.scratch_cap.toNat ∧
      g_len.toNat ≤ occ_end_m.toNat ∧ occ_end_m.toNat ≤ ctrl_off.toNat ∧
      (occ_end_m.toNat - g_len.toNat) % 3 = 0 ∧
      tk_m.toNat ≤ tlim.toNat + 1 ∧ g_m.toNat ≤ g_len.toNat ∧
      (g_m.toNat < g_len.toNat → CongGateInSeq vsm.scratch_buf g_len.toNat g_m.toNat 0) ∧
      vsm.scratch_buf[ctrl_off.toNat + 10]? = some 0xFFFFFFFF#32 ∧
      vsm.scratch_buf[ctrl_off.toNat + 11]? = some 0#32 ∧
      WlStOk F0 F_cur g_len.toNat ctrl_off.toNat occ_bkt bkt_off tail_off inq_off q_off
        ht_off ht_sz_m.toNat occ_end_m.toNat h0 hm vs0 vsm ∧
      EvHeap hm hp vsm R mm)
    (μ := fun (_, _, _, _, g_m, ()) _ => g_len.toNat - g_m.toNat)
    (fun _ hJ => head_wp_jump rfl
      (vs := (BitVec.ofNat 64 ht_sz_0, dummy, g_len, 0#64, 0#64, ())) rfl <| hJ _ _
      ⟨h_init, vs_init, hht0_n.symm ▸ hht_pos0, hht0_n.symm ▸ hht_bnd0, hht0_n.symm ▸ hht_cap0,
        Nat.le_refl _, hg_le, by rw [Nat.sub_self], Nat.zero_le _, Nat.zero_le _,
        fun _ => hin0, hc10_i, hc11_i, hht0_n.symm ▸ hok_init, hm_init⟩)
    (fun _ ⟨ht_sz_m, _dm, occ_end_m, tk_m, g_m, ⟨⟩⟩ mm
      ⟨hm, vsm, hht_pos, hht_bnd, hht_cap, hoe_lo, hoe_hi, hoe_m3, htk_le, hg_le_g, hin_gm,
        hc10_m, hc11_m, hok_m, hmm⟩ ih_main => ?_)
  have hst_m := hok_m.1
  have hscrl_m : vsm.scratch_buf.length = hm.scratch_cap.toNat :=
    hst_m.arr_lens .scratch_buf (by decide)
  have hscp_m := wl_scap_congr hst_m.hdr.cfg
  have hsc_m := wl_scr_congr hst_m.hdr.cfg
  have hsc_m0 : hm.scratch_cap.toNat < 2 ^ 28 := by rw [hscp_m, ← hscp_i]; exact hsc
  have hc_cap_m : ctrl_off.toNat < hm.scratch_cap.toNat := hscp_m.symm ▸ hc_cap
  refine wp_join_group (ts := []) (fun _ m_ex => m_ex = mm)
    (fun _ _ m_ex hm_ex => by
      subst hm_ex
      exact wp_join_group (ts := [i64])
        (fun (r, ()) mret => mret = m_ex ∧ (r = 1#64 ∨ r = 20#64) ∧ (r = 20#64 → F0.Unsat))
        (fun _ ⟨r, ⟨⟩⟩ mret ⟨hmret, hr, huns⟩ => by
          subst hmret
          exact head_wp_ret rfl <| hQ r hm vsm ht_sz_m.toNat mret hst_m.hdr.cfg hst_m.arr_lens
            hst_m.core hok_m.2.1 hst_m.hdr.cur_vars hst_m.hdr.fuel hst_m.hdr.arena_len
            hst_m.hdr.tmp_len hst_m.hdr.min_clr_len hst_m.hdr.extend_len hst_m.hdr.delayed_len
            hst_m.hdr.d_eq hst_m.arena_refs hst_m.repr_inv hok_m.2.2.2.1 hok_m.2.2.1
            hok_m.2.2.2.2.1 ⟨occ_end_m.toNat, hok_m.2.2.2.2.2⟩ hr huns hst_m.glue_used23_eq hmm)
        fun _ hJret => we_ld_hdr_ev (off := 1024) (by decide) hm.slice_inconsistent hmm <|
          we_jnz_ne (va := hm.inconsistent) (vb := 0#64) rfl rfl
            (fun hinc => head_wp_jump rfl rfl <|
              hJret (20#64, ()) m_ex ⟨rfl, Or.inr rfl, fun _ =>
                cg_unsat_of_inconsistent hst_m.core.witness hinc⟩)
            (fun _ => head_wp_jump rfl rfl <|
              hJret (1#64, ()) m_ex ⟨rfl, Or.inl rfl, fun h => absurd h (by decide)⟩))
    fun Jex hJex =>
      let hexit : wp Γ Q X (.jump Jex ()) mm := head_wp_jump rfl rfl (hJex () mm rfl)
      we_jnz_ult (va := g_m) (vb := g_len) rfl rfl (fun hgm_lt =>
        we_ld_hdr_ev (off := 1024) (by decide) hm.slice_inconsistent hmm <|
        we_jnz_eq (va := hm.inconsistent) (vb := 0#64) rfl rfl (fun _ =>
          we_jnz_ult (va := tk_m) (vb := tlim) rfl rfl (fun htk_lt => ?_) fun _ => hexit)
        fun _ => hexit)
      fun _ => hexit
  have hin_g := hin_gm hgm_lt
  have hgat_g := congGateSeqOk_at_of_inSeq hok_m.2.2.2.1 hin_g
  have ⟨_, mw, _, _, hscr_g1, _, hbd_g, hle_st, _⟩ := hgat_g
  have hg_lt64 : g_len.toNat < 2 ^ 64 := g_len.isLt
  have hg1_n : (g_m + 1#64).toNat = g_m.toNat + 1 := we_add64_1_lt hgm_lt hg_lt64
  have hg1_lt_g : g_m.toNat + 1 < g_len.toNat :=
    Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (we_le_add_r hbd_g)
  have hg1_arr : g_m.toNat + 1 < vsm.scratch_buf.length :=
    hscrl_m.symm ▸ Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le hg1_lt_g hg_le) (Nat.le_of_lt hc_cap_m)
  have hsm_g1 : vsm.scratch_buf[g_m.toNat + 1]'hg1_arr = mw :=
    Option.some.inj <| (List.getElem?_eq_getElem hg1_arr).symm.trans hscr_g1
  refine we_add_ld32 (v := mw) hg1_n hg1_arr hsm_g1 (hsc_m ▸ wl_carve_scr hmm) ?_
  refine wp_join_group (ts := [i32])
    (fun (arity, ()) ma_g => ma_g = mm ∧ arity.toNat = congGateArity mw ∧ arity.toNat ≤ g_len.toNat)
    (fun _ ⟨arity, ⟨⟩⟩ ma_g ⟨hma_g, har_eq, har_le⟩ => by
      subst hma_g
      refine wp_join_group (ts := [i32])
        (fun (stride, ()) ms_g => ms_g = ma_g ∧ stride.toNat = congGateStride mw ∧
          stride.toNat ≤ g_len.toNat)
        (fun _ ⟨stride, ⟨⟩⟩ ms_g ⟨hms_g, hstr_eq, hstr_le⟩ => by
          subst hms_g
          have hng_lt64 : g_m.toNat + 2 + stride.toNat < 2 ^ 64 :=
            Nat.lt_of_le_of_lt (hstr_eq.symm ▸ hbd_g) hg_lt64
          have hng : (g_m + 2#64 + stride.setWidth 64).toNat = g_m.toNat + 2 + stride.toNat :=
            we_add64_2_zext hng_lt64
          have hm_mw : vsm.scratch_buf[g_m.toNat + 1]?.getD 0#32 = mw := by
            rw [hscr_g1, Option.getD_some]
          have hgm'_le : (g_m + 2#64 + stride.setWidth 64).toNat ≤ g_len.toNat := by
            rw [hng, hstr_eq]; exact hbd_g
          have htk2 : (tk_m + 2#64).toNat = tk_m.toNat + 2 :=
            we_add64_k tk_m 2 (Nat.lt_trans (Nat.add_lt_add_right
              (Nat.lt_of_lt_of_le htk_lt htlim_le) 2) (by decide))
          have htk2_le : (tk_m + 2#64).toNat ≤ tlim.toNat + 1 :=
            htk2.symm ▸ Nat.add_le_add_right (Nat.succ_le_of_lt htk_lt) 1
          refine head_wp_add rfl rfl <| head_wp_zext rfl (by decide) <| head_wp_add rfl rfl <|
            head_wp_add rfl rfl <|
            head_wp_call (vs := (hp, g_m, BitVec.ofNat 64 ht_off, ht_sz_m, 2#32, ctrl_off, ()))
              rfl <| hEval _ ms_g _ X ?_
          refine ⟨congAndArityMax, F0, F_cur, hm, vsm, vsm.scratch_buf,
            g_len.toNat, occ_bkt, bkt_off, tail_off, inq_off, q_off, R,
            Nat.le_refl _, hst_m.arr_lens, hst_m.core, hok_m.2.1, hst_m.repr_inv,
            hht_pos, hht_bnd, hgm_lt, hho_n.symm ▸ hg_ht_le,
            hho_n.symm ▸ hscp_m.symm ▸ hht_cap, fun _ _ => rfl, hgat_g,
            hok_m.2.2.2.1, hin_g, hho_n.symm ▸ hok_m.2.2.2.2.1, hho_n.symm ▸ hok_m.2.2.1,
            fun ⟨h1, _⟩ => by rw [hc10_m] at h1; exact absurd rfl h1,
            hmm, ?_⟩
          intro er hj vsj mj hcfgj hlenj hcorej hclrj hcvj hflj harj htpj hmcj
            hexj hdlj hdj hrefsj hreprj _stride0 hprefj hseqj hstrj har_le_j hhtj
            hlayj hctrlj he2u hguj hmj
          have hctj := hctrlj
          rw [hho_n] at hhtj hlayj hctj
          have hokj := wlStOk_of_eval hok_m hin_g hcfgj hlenj hcorej hclrj hcvj
            hflj harj htpj hmcj hexj hdlj hdj hrefsj hreprj hprefj hseqj hstrj hhtj
            hlayj hctj.2.2.2.2.2 hguj
          have hin_gj := congGateInSeq_replace_gate hok_m.2.2.2.1 hin_g hprefj hstrj hin_g
          have hnext_in_j : (g_m + 2#64 + stride.setWidth 64).toNat < g_len.toNat →
              CongGateInSeq vsj.scratch_buf g_len.toNat
                (g_m + 2#64 + stride.setWidth 64).toNat 0 := fun hlt => by
            dsimp only [_stride0] at hstrj
            exact congGateInSeq_step_prefix (k0 := g_m.toNat) hg1_lt_g hlt
              (by rw [hng, hstr_eq, ← hm_mw, ← hstrj]) hin_gj
          refine head_wp_and (va := er) (vb := 2#64) rfl rfl <|
            we_jnz_ne (va := er &&& 2#64) (vb := 0#64) rfl rfl
              (fun he2 => head_wp_ret rfl <|
                let hstj := hokj.1
                hQ 20#64 hj vsj ht_sz_m.toNat mj hstj.hdr.cfg hstj.arr_lens
                  hstj.core hclrj hstj.hdr.cur_vars hstj.hdr.fuel
                  hstj.hdr.arena_len hstj.hdr.tmp_len hstj.hdr.min_clr_len
                  hstj.hdr.extend_len hstj.hdr.delayed_len hstj.hdr.d_eq
                  hstj.arena_refs hstj.repr_inv hokj.2.2.2.1 hokj.2.2.1
                  hokj.2.2.2.2.1 ⟨occ_end_m.toNat, hokj.2.2.2.2.2⟩
                  (Or.inr rfl) (fun _ => he2u he2) hstj.glue_used23_eq hmj)
              fun _ => wp_join_group (ts := [i64])
                (fun (occ_e', ()) me => ∃ vse,
                  g_len.toNat ≤ occ_e'.toNat ∧ occ_e'.toNat ≤ ctrl_off.toNat ∧
                  (occ_e'.toNat - g_len.toNat) % 3 = 0 ∧
                  (∀ idx < g_len.toNat, vse.scratch_buf[idx]? = vsj.scratch_buf[idx]?) ∧
                  (∀ a ≠ .scratch_buf, vse a = vsj a) ∧
                  vse.scratch_buf[ctrl_off.toNat + 10]? = vsj.scratch_buf[ctrl_off.toNat + 10]? ∧
                  vse.scratch_buf[ctrl_off.toNat + 11]? = vsj.scratch_buf[ctrl_off.toNat + 11]? ∧
                  WlStOk F0 F_cur g_len.toNat ctrl_off.toNat occ_bkt bkt_off
                    tail_off inq_off q_off ht_off ht_sz_m.toNat occ_e'.toNat h0 hj vs0 vse ∧
                  EvHeap hj hp vse R me)
                (fun _ ⟨occ_e', ⟨⟩⟩ me ⟨vse, hoe_lo', hoe_hi', hoe_m3',
                    hpre_e, _, hc10_e, hc11_e, hok_e, hme⟩ => by
                  have hnext_in_e : (g_m + 2#64 + stride.setWidth 64).toNat < g_len.toNat →
                      CongGateInSeq vse.scratch_buf g_len.toNat
                        (g_m + 2#64 + stride.setWidth 64).toNat 0 :=
                    fun hlt => congGateInSeq_frame hpre_e (hnext_in_j hlt)
                  exact wl_ext_growRehash_wp Γ hEval hgm'_le hht_pos hht_bnd
                    hg_ht_le hht_cap hc_cap htlim_le htk2_le hho_n hnext_in_e
                    (by rw [hc10_e, hctj.2.2.2.1, hc10_m])
                    (by rw [hc11_e, hctj.2.2.2.2.1, hc11_m]) hok_e hme hQ
                    fun mb ⟨ht_sz_b, _db, occ_b, ticks_b, ng_b, ⟨⟩⟩ hinv => by
                      rcases hinv with ⟨hb, vsb, hpos_b, hbnd_b, hcap_b, hocc_b,
                        htkb, hng_b, hnxt_b, h10b, h11b, hokb, hmb⟩
                      subst hocc_b hng_b
                      exact ih_main (ht_sz_b, _db, occ_b, ticks_b,
                        g_m + 2#64 + stride.setWidth 64, ()) mb
                        (by dsimp only; rw [hng, hstr_eq]
                            exact Nat.sub_lt_sub_left hgm_lt
                              (Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide : 0 < 2))
                                (Nat.le_add_right _ _)))
                        ⟨hb, vsb, hpos_b, hbnd_b, hcap_b, hoe_lo', hoe_hi', hoe_m3', htkb,
                          hgm'_le, hnxt_b, h10b, h11b, hokb, hmb⟩)
                fun _ hJs => wl_ext_pushBlock_wp Γ hc_cap ho_pos hopow hgm_lt
                  hin_gj har_eq (hm_mw.symm ▸ har_le_j) hoe_lo hoe_hi hoe_m3 hokj hmj
                  fun occ_e' me h => hJs (occ_e', ()) me h)
        fun _ hJs3 => head_wp_and (va := mw) (vb := 0x08000000#32) rfl rfl <|
          we_jnz_ne (va := mw &&& 0x08000000#32) (vb := 0#32) rfl rfl
            (fun hfl => head_wp_jump rfl rfl <| hJs3 (3#32, ()) ma_g
              ⟨rfl, (congGateStride_of_flag hfl).symm, by
                change 3 ≤ g_len.toNat; rw [← congGateStride_of_flag hfl]; exact we_le_add_l hbd_g⟩)
            (fun hnf => head_wp_jump rfl rfl <| hJs3 (arity, ()) ma_g
              ⟨rfl, (congGateStride_eq_arity hnf).symm ▸ har_eq, har_le⟩))
    fun _ hJs2 =>
      head_wp_lshr_imm (va := mw) rfl (by decide : (28#32 : BitVec 32).toNat % 32 = 28) <|
      we_jnz_eq (va := mw >>> (28 : Nat)) (vb := 3#32) rfl rfl
        (fun ht3 => head_wp_and (va := mw) (vb := 0x03FFFFFF#32) rfl rfl <| head_wp_jump rfl rfl <|
          hJs2 (mw &&& 0x03FFFFFF#32, ()) mm
            ⟨rfl, (congGateArity_of_eq3 ht3).symm,
              (congGateArity_of_eq3 ht3).symm ▸ Nat.le_trans hle_st (we_le_add_l hbd_g)⟩)
        (fun hne3 => head_wp_and (va := mw) (vb := 255#32) rfl rfl <| head_wp_jump rfl rfl <|
          hJs2 (mw &&& 255#32, ()) mm
            ⟨rfl, (congGateArity_of_ne3 hne3).symm,
              (congGateArity_of_ne3 hne3).symm ▸ Nat.le_trans hle_st (we_le_add_l hbd_g)⟩)

/-! ## 2. Initialization Loops (`wl_ext_clearBkt`, `wl_ext_clearInq`) -/

private noncomputable def wl_ext_clearBktExpr {V : Ty → Type} {L : List Ty → Type}
    (scrPtr : V i64) (occ32 : V i32) (bkt64 tail64 : V i64)
    (kAfter : Expr V L [i64]) : Expr V L [i64] :=
  .group (sig := [[i64]]) (fun Js => .cons (fun p =>
    .let_ ⟨.zext 32 64, (.var occ32, ())⟩ fun p_1 =>
    .let_ ⟨.cmp .ult i64 .bool rfl, (.var p.fst, (.var p_1.fst, ()))⟩ fun p_2 =>
    .jnz (.var p_2.fst)
      (.let_ ⟨.add i64, (.var bkt64, (.var p.fst, ()))⟩ fun p_3 =>
       .let_ ⟨.mul i64, (.var p_3.fst, (.imm 4, ()))⟩ fun p_4 =>
       .let_ ⟨.add i64, (.var scrPtr, (.var p_4.fst, ()))⟩ fun p_5 =>
       .store (t := i32) (.imm 4294967295) (.var p_5.fst)
         (.let_ ⟨.add i64, (.var tail64, (.var p.fst, ()))⟩ fun p_6 =>
          .let_ ⟨.mul i64, (.var p_6.fst, (.imm 4, ()))⟩ fun p_7 =>
          .let_ ⟨.add i64, (.var scrPtr, (.var p_7.fst, ()))⟩ fun p_8 =>
          .store (t := i32) (.imm 4294967295) (.var p_8.fst)
            (.let_ ⟨.add i64, (.var p.fst, (.imm 1, ()))⟩ fun p =>
              .jump Js.fst (.var p.fst, ()))))
      kAfter) .nil) (fun Js => .jump Js.fst (.imm 0, ()))

private theorem wl_ext_clearBkt_wp (Γ : Env)
    {occ_bkt bkt_off tail_off : Nat} {h0 : FullHdr} {vs0 : ArrVals}
    {hp : BitVec 64} {m0 : Mem 64} {occ32 : Val i32} {bkt64 tail64 : Val i64}
    {R : Mem 64 → Prop} {Q : Post [i64]} {X : XPost}
    {kAfter : Expr Val Cont [i64]}
    (ho_bnd : occ_bkt < 2 ^ 31)
    (hb_cap : bkt_off + occ_bkt ≤ h0.scratch_cap.toNat)
    (ht_cap : tail_off + occ_bkt ≤ h0.scratch_cap.toNat)
    (hbt_disj : tail_off + occ_bkt ≤ bkt_off)
    (hsc_lt : h0.scratch_cap.toNat < 2 ^ 28)
    (hscrl0 : vs0.scratch_buf.length = h0.scratch_cap.toNat)
    (hocc_eq : occ32 = BitVec.ofNat 32 occ_bkt)
    (hbkt_eq : bkt64 = BitVec.ofNat 64 bkt_off)
    (htail_eq : tail64 = BitVec.ofNat 64 tail_off)
    (hm_in : EvHeap h0 hp vs0 R m0)
    (hk : ∀ (vsa : ArrVals) (ma : Mem 64),
      (∀ a ≠ .scratch_buf, vsa a = vs0 a) →
      vsa.scratch_buf.length = h0.scratch_cap.toNat →
      (∀ k < occ_bkt,
        vsa.scratch_buf[bkt_off + k]? = some 0xFFFFFFFF#32 ∧
        vsa.scratch_buf[tail_off + k]? = some 0xFFFFFFFF#32) →
      (∀ idx, (idx < bkt_off ∨ bkt_off + occ_bkt ≤ idx) →
        (idx < tail_off ∨ tail_off + occ_bkt ≤ idx) →
        vsa.scratch_buf[idx]? = vs0.scratch_buf[idx]?) →
      EvHeap h0 hp vsa R ma → wp Γ Q X kAfter ma) :
    wp Γ Q X (wl_ext_clearBktExpr h0.scratch_buf occ32 bkt64 tail64 kAfter) m0 := by
  subst hocc_eq hbkt_eq htail_eq
  dsimp only [wl_ext_clearBktExpr]
  have hocc_z : ((BitVec.ofNat 32 occ_bkt).setWidth 64).toNat = occ_bkt := by
    rw [wl_zext32_toNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans ho_bnd (by decide))]
  refine wp_loop_inv (ts := [i64])
    (Inv := fun (ia, ()) ma => ∃ vsa,
      ia.toNat ≤ occ_bkt ∧ (∀ a ≠ .scratch_buf, vsa a = vs0 a) ∧
      vsa.scratch_buf.length = h0.scratch_cap.toNat ∧
      (∀ k < ia.toNat,
        vsa.scratch_buf[bkt_off + k]? = some 0xFFFFFFFF#32 ∧
        vsa.scratch_buf[tail_off + k]? = some 0xFFFFFFFF#32) ∧
      (∀ idx, (idx < bkt_off ∨ bkt_off + occ_bkt ≤ idx) →
        (idx < tail_off ∨ tail_off + occ_bkt ≤ idx) →
        vsa.scratch_buf[idx]? = vs0.scratch_buf[idx]?) ∧
      EvHeap h0 hp vsa R ma)
    (μ := fun (ia, ()) _ => occ_bkt - ia.toNat)
    (fun _ hJ => head_wp_jump rfl rfl <| hJ _ _
      ⟨vs0, Nat.zero_le _, fun _ _ => rfl, hscrl0,
        fun _ h => absurd h (Nat.not_lt_zero _), fun _ _ _ => rfl, hm_in⟩)
    (fun _ ⟨ia, ⟨⟩⟩ ma ⟨vsa, hia_le, hvsa_eq, hscrl_a, hbk_a, hagree_a, hma⟩ ih => ?_)
  refine head_wp_zext (va := BitVec.ofNat 32 occ_bkt) rfl (by decide) <|
    we_jnz_ult (va := ia) (vb := (BitVec.ofNat 32 occ_bkt).setWidth 64) rfl rfl
      (fun hia_lt' => ?_)
      (fun hia_ge' => hk vsa ma hvsa_eq hscrl_a
        ((Nat.le_antisymm hia_le (hocc_z ▸ hia_ge')) ▸ hbk_a) hagree_a hma)
  have hia_lt : ia.toNat < occ_bkt := hocc_z ▸ hia_lt'
  have hia1 : (ia + 1#64).toNat = ia.toNat + 1 :=
    we_add64_1_lt hia_lt (Nat.lt_trans ho_bnd (by decide))
  have hbi_arr : bkt_off + ia.toNat < vsa.scratch_buf.length :=
    hscrl_a.symm ▸ we_add_lt hia_lt hb_cap
  have hbi_64 : bkt_off + ia.toNat < 2 ^ 64 :=
    Nat.lt_trans (Nat.lt_trans (we_add_lt hia_lt hb_cap) hsc_lt) (by decide)
  have hti_arr : tail_off + ia.toNat <
      (vsa.scratch_buf.set (bkt_off + ia.toNat) 0xFFFFFFFF#32).length :=
    (List.length_set.trans hscrl_a).symm ▸ we_add_lt hia_lt ht_cap
  have hti_64 : tail_off + ia.toNat < 2 ^ 64 :=
    Nat.lt_trans (Nat.lt_trans (we_add_lt hia_lt ht_cap) hsc_lt) (by decide)
  refine we_add_st32 (we_add64_ofNat hbi_64) hbi_arr (wl_carve_scr hma) fun _ hm1 =>
    we_add_st32 (we_add64_ofNat hti_64) hti_arr hm1 fun m_new hm_new =>
    head_wp_add rfl rfl <| head_wp_jump rfl rfl <| ih (ia + 1#64, ()) m_new
      (by dsimp only; rw [hia1]; exact we_sub_succ hia_lt) ?_
  let scr_a' := (vsa.scratch_buf.set (bkt_off + ia.toNat) 0xFFFFFFFF#32).set
    (tail_off + ia.toNat) 0xFFFFFFFF#32
  let vs_a' := vsa.set .scratch_buf scr_a'
  have hsb_a' : vs_a'.scratch_buf = scr_a' := ArrVals.get_set_self vsa .scratch_buf scr_a'
  refine ⟨vs_a', hia1.symm ▸ Nat.succ_le_of_lt hia_lt,
    fun a ha => (ArrVals.get_set_ne vsa ha scr_a').trans (hvsa_eq a ha),
    hsb_a'.symm ▸ (List.length_set.trans (List.length_set.trans hscrl_a)),
    fun k hk => ?_, fun idx hb_o ht_o => ?_, we_pack_scr hm_new⟩
  · rw [hsb_a']; dsimp only [scr_a']
    by_cases hki : k = ia.toNat
    · subst hki
      rw [List.getElem?_set_ne (we_disj_ne hbt_disj hia_lt),
        List.getElem?_set_self hbi_arr, List.getElem?_set_self hti_arr]
      exact ⟨rfl, rfl⟩
    · have hk_lt : k < ia.toNat := we_lt_succ_ne (hia1 ▸ hk) hki
      rw [List.getElem?_set_ne (we_disj_ne hbt_disj hia_lt),
        List.getElem?_set_ne (we_add_ne (Ne.symm hki)),
        List.getElem?_set_ne (we_add_ne (Ne.symm hki)),
        List.getElem?_set_ne (Ne.symm (we_disj_ne hbt_disj (Nat.lt_trans hk_lt hia_lt)))]
      exact hbk_a k hk_lt
  · rw [hsb_a']; dsimp only [scr_a']
    rw [List.getElem?_set_ne (we_out_ne hia_lt ht_o), List.getElem?_set_ne (we_out_ne hia_lt hb_o)]
    exact hagree_a idx hb_o ht_o

private noncomputable def wl_ext_clearInqExpr {V : Ty → Type} {L : List Ty → Type}
    (scrPtr inq64 iw : V i64) (kAfter : Tup V [i64] → Expr V L [i64]) : Expr V L [i64] :=
  .group (sig := [[i64]]) (fun Js => .cons (fun p_1 =>
    .let_ ⟨.cmp .ult i64 .bool rfl, (.var p_1.fst, (.var iw, ()))⟩ fun p =>
    .jnz (.var p.fst)
      (.let_ ⟨.add i64, (.var inq64, (.var p_1.fst, ()))⟩ fun p =>
       .let_ ⟨.mul i64, (.var p.fst, (.imm 4, ()))⟩ fun p =>
       .let_ ⟨.add i64, (.var scrPtr, (.var p.fst, ()))⟩ fun p =>
       .store (t := i32) (.imm 0) (.var p.fst)
         (.let_ ⟨.add i64, (.var p_1.fst, (.imm 1, ()))⟩ fun p =>
           .jump Js.fst (.var p.fst, ())))
      (kAfter p_1)) .nil) (fun Js => .jump Js.fst (.imm 0, ()))

private theorem wl_ext_clearInq_wp (Γ : Env)
    {inq_off : Nat} {h0 : FullHdr} {vsa : ArrVals} {hp : BitVec 64} {ma : Mem 64}
    {inq64 iw : Val i64} {R : Mem 64 → Prop} {Q : Post [i64]} {X : XPost}
    {kAfter : Tup Val [i64] → Expr Val Cont [i64]}
    (hin_cap : inq_off + iw.toNat ≤ h0.scratch_cap.toNat)
    (hsc_lt : h0.scratch_cap.toNat < 2 ^ 28)
    (hscrl_a : vsa.scratch_buf.length = h0.scratch_cap.toNat)
    (hinq_eq : inq64 = BitVec.ofNat 64 inq_off)
    (hm_in : EvHeap h0 hp vsa R ma)
    (hk : ∀ (vsb : ArrVals) (mb : Mem 64),
      (∀ a ≠ .scratch_buf, vsb a = vsa a) →
      vsb.scratch_buf.length = h0.scratch_cap.toNat →
      (∀ idx, (idx < inq_off ∨ inq_off + iw.toNat ≤ idx) →
        vsb.scratch_buf[idx]? = vsa.scratch_buf[idx]?) →
      EvHeap h0 hp vsb R mb → wp Γ Q X (kAfter (iw, ())) mb) :
    wp Γ Q X (wl_ext_clearInqExpr h0.scratch_buf inq64 iw kAfter) ma := by
  subst hinq_eq
  dsimp only [wl_ext_clearInqExpr]
  refine wp_loop_inv (ts := [i64])
    (Inv := fun (ib, ()) mb => ∃ vsb,
      ib.toNat ≤ iw.toNat ∧ (∀ a ≠ .scratch_buf, vsb a = vsa a) ∧
      vsb.scratch_buf.length = h0.scratch_cap.toNat ∧
      (∀ idx, (idx < inq_off ∨ inq_off + iw.toNat ≤ idx) →
        vsb.scratch_buf[idx]? = vsa.scratch_buf[idx]?) ∧
      EvHeap h0 hp vsb R mb)
    (μ := fun (ib, ()) _ => iw.toNat - ib.toNat)
    (fun _ hJ => head_wp_jump rfl rfl <| hJ _ _
      ⟨vsa, Nat.zero_le _, fun _ _ => rfl, hscrl_a, fun _ _ => rfl, hm_in⟩)
    (fun _ ⟨ib, ⟨⟩⟩ mb ⟨vsb, hib_le, hvsb_eq, hscrl_b, hagree_b, hmb⟩ ih => ?_)
  refine we_jnz_ult (va := ib) (vb := iw) rfl rfl (fun hib_lt => ?_) fun hib_ge => by
    have hib_eq : ib = iw := BitVec.eq_of_toNat_eq (Nat.le_antisymm hib_le hib_ge)
    subst hib_eq; exact hk vsb mb hvsb_eq hscrl_b hagree_b hmb
  have hib1 : (ib + 1#64).toNat = ib.toNat + 1 := we_add64_1_lt hib_lt iw.isLt
  have hii_arr : inq_off + ib.toNat < vsb.scratch_buf.length :=
    hscrl_b.symm ▸ we_add_lt hib_lt hin_cap
  have hii_64 : inq_off + ib.toNat < 2 ^ 64 :=
    Nat.lt_trans (Nat.lt_trans (we_add_lt hib_lt hin_cap) hsc_lt) (by decide)
  refine we_add_st32 (we_add64_ofNat hii_64) hii_arr (wl_carve_scr hmb) fun m_new hm_new =>
    head_wp_add rfl rfl <| head_wp_jump rfl rfl <| ih (ib + 1#64, ()) m_new
      (by dsimp only; rw [hib1]; exact we_sub_succ hib_lt) ?_
  let scr_b' := vsb.scratch_buf.set (inq_off + ib.toNat) 0#32
  let vs_b' := vsb.set .scratch_buf scr_b'
  have hsb_b' : vs_b'.scratch_buf = scr_b' := ArrVals.get_set_self vsb .scratch_buf scr_b'
  exact ⟨vs_b', hib1.symm ▸ Nat.succ_le_of_lt hib_lt,
    fun a ha => (ArrVals.get_set_ne vsb ha scr_b').trans (hvsb_eq a ha),
    hsb_b'.symm ▸ (List.length_set.trans hscrl_b),
    fun idx hi => by
      rw [hsb_b']; dsimp only [scr_b']
      rw [List.getElem?_set_ne (we_out_ne hib_lt hi)]; exact hagree_b idx hi,
    we_pack_scr hm_new⟩

/-! ## 3. Canonical Top-Level WP Theorem (`kissat_congruence_worklist_extract_wp`) -/

/-- Canonical V2 WP proof for `kissat_congruence_worklist_extract` (`congWorklistExtractSpec`). -/
public theorem kissat_congruence_worklist_extract_wp (Γ : Env)
    (hEval : Γ.Has "kissat_congruence_eval_gate" congEvalGateSpec) :
    ∀ args m Q X, congWorklistExtractSpec args m Q X →
      Func.wp Γ kissat_congruence_worklist_extract_body args m Q X := by
  rintro ⟨hp, g_len, ctrl_off, tick_lim, ⟨⟩⟩ m Q X
    ⟨F0, F_cur, h0, vs0, occ_bkt, bkt_off, tail_off, inq_off, q_off, ht_off, ht_sz, R,
      hlen0, hd0, hclr0, hrepr0, hg_pos, hg_le, hseq0, hlay0, hht0, hm, hQ⟩
  have hsc := hd0.caps.scratch_cap_lt; unfold dimacsBound at hsc
  have hscrl0 : vs0.scratch_buf.length = h0.scratch_cap.toNat := hlen0 .scratch_buf (by decide)
  have hceqs := wl_ctrl_eqs hsc hscrl0 hlay0
  rcases hlay0 with ⟨hc_pos, hc_cap, hco12, _, hg_max, hs0, hs1, hs2, hs3, hs6, hs7, hs9,
    ho_pos, ho_max, hopow, hht_pos, hcq, hqi, hit, htb, hbh, hht_cap, _, _, _⟩
  unfold congOccBktMax at ho_max
  have hcv_bnd : h0.cur_vars.toNat < 2 ^ 29 := by
    have hmv := hd0.bounds.max_vars_lt; unfold dimacsBound at hmv
    exact Nat.lt_of_le_of_lt hd0.bounds.cur_vars_le hmv
  have hc_inq : ctrl_off.toNat + 12 ≤ inq_off :=
    Nat.le_trans hcq (Nat.le_trans (Nat.le_add_right _ _) hqi)
  have hc_tail : ctrl_off.toNat + 12 ≤ tail_off :=
    Nat.le_trans hc_inq (Nat.le_trans (Nat.le_add_right _ _) hit)
  have hc_bkt : ctrl_off.toNat + 12 ≤ bkt_off :=
    Nat.le_trans hc_tail (Nat.le_trans (Nat.le_add_right _ _) htb)
  have hc_ht : ctrl_off.toNat + 12 ≤ ht_off :=
    Nat.le_trans hc_bkt (Nat.le_trans (Nat.le_add_right _ _) hbh)
  have hb_cap : bkt_off + occ_bkt ≤ h0.scratch_cap.toNat := Nat.le_trans hbh (we_le_add_r hht_cap)
  have ht_cap : tail_off + occ_bkt ≤ h0.scratch_cap.toNat :=
    Nat.le_trans htb (Nat.le_trans (Nat.le_add_right _ _) hb_cap)
  have hi_cap : inq_off + congInqWords h0.cur_vars.toNat ≤ h0.scratch_cap.toNat :=
    Nat.le_trans hit (Nat.le_trans (Nat.le_add_right _ _) ht_cap)
  have hht_bnd0 : ht_sz < 2 ^ 30 :=
    Nat.lt_trans (Nat.lt_of_le_of_lt (we_le_add_l hht_cap) hsc) (by decide)
  have hg_ht_le : g_len.toNat ≤ ht_off :=
    Nat.le_trans hg_le (Nat.le_trans (Nat.le_add_right _ _) hc_ht)
  have hco_arr : ∀ k < 12, ctrl_off.toNat + k < vs0.scratch_buf.length := fun k hk =>
    hscrl0.symm ▸ we_add_lt hk hco12
  have hco0_arr : ctrl_off.toNat < vs0.scratch_buf.length := hscrl0.symm ▸ hc_cap
  dsimp only [Func.wp, kissat_congruence_worklist_extract_body]
  refine wp_join_group (ts := [i64]) (fun (tlim, ()) mt => mt = m ∧ tlim.toNat ≤ 2 ^ 63 - 1)
    (fun _ ⟨tlim, ⟨⟩⟩ mt ⟨hmt, htlim_le⟩ => ?_)
    fun _ hJt => we_jnz_ugt (va := tick_lim) (vb := 9223372036854775807#64) rfl rfl
      (fun _ => head_wp_jump rfl rfl <| hJt (9223372036854775807#64, ()) m ⟨rfl, by decide⟩)
      (fun hle => head_wp_jump rfl rfl <| hJt (tick_lim, ()) m ⟨rfl, hle⟩)
  subst hmt
  have hld0_eq : vs0.scratch_buf[ctrl_off.toNat]'hco0_arr = BitVec.ofNat 32 occ_bkt := by
    rwa [List.getElem?_eq_getElem hco0_arr, Option.getD_some] at hs0
  have hld_z : ∀ {k : Nat} (hk : ctrl_off.toNat + k < vs0.scratch_buf.length) {n : Nat},
      (vs0.scratch_buf[ctrl_off.toNat + k]?.getD 0#32).setWidth 64 = BitVec.ofNat 64 n →
      (vs0.scratch_buf[ctrl_off.toNat + k]'hk).setWidth 64 = BitVec.ofNat 64 n :=
    fun {_} hk {_} hv => by rwa [List.getElem?_eq_getElem hk, Option.getD_some] at hv
  have hm_c := wl_carve_scr hm
  refine we_ld_hdr_ev (off := 920) (by decide) h0.slice_scratch_buf hm <|
    we_ld32 rfl hco0_arr rfl hm_c <|
    we_add_ld32 (hceqs.1 1 (by decide)) (hco_arr 1 (by decide)) rfl hm_c <|
    head_wp_zext rfl (by decide) <|
    we_add_ld32 (hceqs.1 2 (by decide)) (hco_arr 2 (by decide)) rfl hm_c <|
    head_wp_zext rfl (by decide) <|
    we_add_ld32 (hceqs.1 6 (by decide)) (hco_arr 6 (by decide)) rfl hm_c <|
    head_wp_zext rfl (by decide) <|
    we_add_ld32 (hceqs.1 7 (by decide)) (hco_arr 7 (by decide)) rfl hm_c <|
    head_wp_zext rfl (by decide) <|
    we_add_ld32 (hceqs.1 9 (by decide)) (hco_arr 9 (by decide)) rfl hm_c <|
    head_wp_zext rfl (by decide) ?_
  have hld2_eq := hld_z (hco_arr 1 (by decide)) hceqs.2.2.2.2.2.2.2.2.1
  have hld3_eq := hld_z (hco_arr 2 (by decide)) hceqs.2.2.2.2.2.2.2.2.2.1
  have hld4_eq := hld_z (hco_arr 6 (by decide)) hceqs.2.2.2.2.2.2.2.2.2.2.2.1
  have hld5_eq := hld_z (hco_arr 7 (by decide)) hceqs.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hld6_eq := hld_z (hco_arr 9 (by decide)) hceqs.2.2.2.2.2.2.2.2.2.2.2.2.2
  refine wl_ext_clearBkt_wp Γ (Nat.lt_of_le_of_lt ho_max (by decide)) hb_cap ht_cap htb hsc
    hscrl0 hld0_eq hld2_eq hld6_eq hm fun vsa ma hvsa_eq hscrl_a hbk_a hagree_a hma => ?_
  have hsh5 : ((h0.cur_vars + 31#64) >>> (5 : Nat)).toNat = (h0.cur_vars.toNat + 31) / 32 := by
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, show 2 ^ 5 = 32 from rfl]
    congr 1
    exact we_add64_k h0.cur_vars 31 (Nat.lt_trans (Nat.add_lt_add_right hcv_bnd 31) (by decide))
  refine we_ld_hdr_ev (off := 776) (by decide) h0.slice_cur_vars hma <|
    head_wp_add (va := h0.cur_vars) (vb := 31#64) rfl rfl <|
    head_wp_sext_lit (v := 5#64) (by decide) rfl <|
    head_wp_lshr_imm (va := h0.cur_vars + 31#64) rfl
      (by decide : (5#64 : BitVec 64).toNat % 64 = 5) <|
    wp_join_group (ts := [i64])
      (fun (iw, ()) m_iw => m_iw = ma ∧ iw.toNat = congInqWords h0.cur_vars.toNat)
      (fun _ ⟨iw, ⟨⟩⟩ m_iw ⟨hm_iw, hiw_eq⟩ => ?_)
      fun _ hJiw => we_jnz_eq (va := (h0.cur_vars + 31#64) >>> (5 : Nat)) (vb := 0#64) rfl rfl
        (fun h0b => head_wp_jump rfl rfl <| hJiw (1#64, ()) ma
          ⟨rfl, by have h0c := hsh5.symm.trans (congrArg BitVec.toNat h0b)
                   rw [congInqWords, h0c]; rfl⟩)
        (fun hneb => head_wp_jump rfl rfl <| hJiw ((h0.cur_vars + 31#64) >>> (5 : Nat), ()) ma
          ⟨rfl, by
            have hne0 : (h0.cur_vars.toNat + 31) / 32 ≠ 0 :=
              fun h => hneb (BitVec.eq_of_toNat_eq (hsh5.trans h))
            rw [hsh5, congInqWords, Nat.max_eq_right (Nat.pos_of_ne_zero hne0)]⟩)
  subst hm_iw; rw [Blocks.get_here]
  refine wl_ext_clearInq_wp Γ (hiw_eq.symm ▸ hi_cap) hsc hscrl_a hld3_eq hma
    fun vsb mb hvsb_eq hscrl_b hagree_b hmb => ?_
  have hagree_b' : ∀ idx, (idx < inq_off ∨ inq_off + congInqWords h0.cur_vars.toNat ≤ idx) →
      vsb.scratch_buf[idx]? = vsa.scratch_buf[idx]? := hiw_eq ▸ hagree_b
  have hco4 : ctrl_off.toNat + 4 < vsb.scratch_buf.length :=
    hscrl_b.symm ▸ we_add_lt (by decide) hco12
  have hco5 : ctrl_off.toNat + 5 < (vsb.scratch_buf.set (ctrl_off.toNat + 4) 0#32).length :=
    (List.length_set.trans hscrl_b).symm ▸ we_add_lt (by decide) hco12
  have hco10 : ctrl_off.toNat + 10 <
      ((vsb.scratch_buf.set (ctrl_off.toNat + 4) 0#32).set (ctrl_off.toNat + 5) 0#32).length :=
    (List.length_set.trans (List.length_set.trans hscrl_b)).symm ▸ we_add_lt (by decide) hco12
  have hco11 : ctrl_off.toNat + 11 <
      (((vsb.scratch_buf.set (ctrl_off.toNat + 4) 0#32).set (ctrl_off.toNat + 5) 0#32).set
        (ctrl_off.toNat + 10) 0xFFFFFFFF#32).length :=
    (List.length_set.trans (List.length_set.trans (List.length_set.trans hscrl_b))).symm ▸
      we_add_lt (by decide) hco12
  refine we_add_st32 (hceqs.1 4 (by decide)) hco4 (wl_carve_scr hmb) fun _ hm1 =>
    we_add_st32 (hceqs.1 5 (by decide)) hco5 hm1 fun _ hm2 =>
    we_add_st32 (hceqs.1 10 (by decide)) hco10 hm2 fun _ hm3 =>
    we_add_st32 (hceqs.1 11 (by decide)) hco11 hm3 fun m_init hm_init => ?_
  let scr_i := (((vsb.scratch_buf.set (ctrl_off.toNat + 4) 0#32).set (ctrl_off.toNat + 5) 0#32).set
    (ctrl_off.toNat + 10) 0xFFFFFFFF#32).set (ctrl_off.toNat + 11) 0#32
  let vs_i := vsb.set .scratch_buf scr_i
  have hm_i : EvHeap h0 hp vs_i R m_init := we_pack_scr hm_init
  have hsb_i : vs_i.scratch_buf = scr_i := ArrVals.get_set_self vsb .scratch_buf scr_i
  have hscrl_i : vs_i.scratch_buf.length = h0.scratch_cap.toNat :=
    hsb_i.symm ▸ List.length_set.trans (List.length_set.trans (List.length_set.trans
      (List.length_set.trans hscrl_b)))
  have hother_i : ∀ a ≠ .scratch_buf, vs_i a = vs0 a := fun a ha =>
    (ArrVals.get_set_ne vsb ha scr_i).trans ((hvsb_eq a ha).trans (hvsa_eq a ha))
  have hlen_i : ArrLensOk h0 congEvalGateArrs vs_i := fun a hmem => by
    by_cases hsa : a = .scratch_buf
    · subst hsa; exact hscrl_i
    · rw [hother_i a hsa]; exact hlen0 a hmem
  have hcore_i := cg_congDenseCore_congr hd0 rfl rfl rfl rfl rfl rfl
    hd0.cur_level_zero rfl rfl hd0.witness.inconsistent_sound
    (hother_i .values (by decide)) (hother_i .level (by decide))
    (hother_i .reason (by decide)) (hother_i .trail (by decide))
    (hother_i .trail_pos (by decide)) (hother_i .frame_trail (by decide))
    (hother_i .arena (by decide)) (hother_i .watch_vec (by decide))
    (hother_i .watch_stk (by decide))
  have hst_i : CongCoreState F0 F_cur congEvalGateArrs h0 h0 vs0 vs_i :=
    ⟨hlen_i, hcore_i, UnitHdrFrame.refl h0,
      by rw [show vs_i.arena = vs0.arena from hother_i .arena (by decide)],
      by rw [show vs_i.repr = vs0.repr from hother_i .repr (by decide)]; exact hrepr0,
      by rw [show vs_i.glue_used = vs0.glue_used from hother_i .glue_used (by decide)]⟩
  have hno_ctl : ∀ idx, idx ≠ ctrl_off.toNat + 4 → idx ≠ ctrl_off.toNat + 5 →
      idx ≠ ctrl_off.toNat + 10 → idx ≠ ctrl_off.toNat + 11 →
      scr_i[idx]? = vsb.scratch_buf[idx]? := fun idx h4 h5 h10 h11 => by
    dsimp only [scr_i]
    rw [List.getElem?_set_ne (Ne.symm h11), List.getElem?_set_ne (Ne.symm h10),
      List.getElem?_set_ne (Ne.symm h5), List.getElem?_set_ne (Ne.symm h4)]
  have hdisj : ∀ idx, (idx < inq_off ∨ inq_off + congInqWords h0.cur_vars.toNat ≤ idx) →
      (idx < bkt_off ∨ bkt_off + occ_bkt ≤ idx) → (idx < tail_off ∨ tail_off + occ_bkt ≤ idx) →
      idx ≠ ctrl_off.toNat + 4 → idx ≠ ctrl_off.toNat + 5 →
      idx ≠ ctrl_off.toNat + 10 → idx ≠ ctrl_off.toNat + 11 →
      vs_i.scratch_buf[idx]? = vs0.scratch_buf[idx]? := fun idx h1 h2 h3 h4 h5 h10 h11 => by
    rw [hsb_i, hno_ctl idx h4 h5 h10 h11, hagree_b' idx h1, hagree_a idx h2 h3]
  have hctl_eq : ∀ k < 12, k ≠ 4 → k ≠ 5 → k ≠ 10 → k ≠ 11 →
      vs_i.scratch_buf[ctrl_off.toNat + k]? = vs0.scratch_buf[ctrl_off.toNat + k]? :=
    fun k hk h4 h5 h10 h11 => hdisj _
      (Or.inl (we_add_lt hk hc_inq)) (Or.inl (we_add_lt hk hc_bkt)) (Or.inl (we_add_lt hk hc_tail))
      (we_add_ne h4) (we_add_ne h5) (we_add_ne h10) (we_add_ne h11)
  have hlay_i : CongCtrlLayout h0 vs_i.scratch_buf g_len.toNat ctrl_off.toNat
      occ_bkt bkt_off tail_off inq_off q_off ht_off ht_sz := by
    refine ⟨hc_pos, hc_cap, hco12, hg_le, hg_max,
      by simpa only [Nat.add_zero] using
           hctl_eq 0 (by decide) (by decide) (by decide) (by decide) (by decide) ▸ hs0,
      hctl_eq 1 (by decide) (by decide) (by decide) (by decide) (by decide) ▸ hs1,
      hctl_eq 2 (by decide) (by decide) (by decide) (by decide) (by decide) ▸ hs2,
      hctl_eq 3 (by decide) (by decide) (by decide) (by decide) (by decide) ▸ hs3,
      hctl_eq 6 (by decide) (by decide) (by decide) (by decide) (by decide) ▸ hs6,
      hctl_eq 7 (by decide) (by decide) (by decide) (by decide) (by decide) ▸ hs7,
      hctl_eq 9 (by decide) (by decide) (by decide) (by decide) (by decide) ▸ hs9,
      ho_pos, ho_max, hopow, hht_pos, hcq, hqi, hit, htb, hbh, hht_cap, ?_, ?_, ?_⟩
    · rw [hsb_i]; dsimp only [scr_i]
      rw [List.getElem?_set_ne (we_add_ne (by decide)),
        List.getElem?_set_ne (we_add_ne (by decide)),
        List.getElem?_set_ne (we_add_ne (by decide)), List.getElem?_set_self hco4]
      exact ho_pos
    · rw [hsb_i]; dsimp only [scr_i]
      rw [List.getElem?_set_ne (we_add_ne (by decide)),
        List.getElem?_set_ne (we_add_ne (by decide)), List.getElem?_set_self hco5]
      exact Nat.zero_le _
    · rw [hsb_i]; dsimp only [scr_i]
      rw [List.getElem?_set_ne (we_add_ne (by decide)),
        List.getElem?_set_ne (we_add_ne (by decide)), List.getElem?_set_self hco5]
      intro _ hk; exact absurd hk (Nat.not_lt_zero _)
  have hpre_i : ∀ idx < g_len.toNat, vs_i.scratch_buf[idx]? = vs0.scratch_buf[idx]? := fun idx hi =>
    have hlt_c := Nat.lt_of_lt_of_le hi hg_le
    have hlt12 := Nat.lt_of_lt_of_le hlt_c (Nat.le_add_right ctrl_off.toNat 12)
    hdisj idx (Or.inl (Nat.lt_of_lt_of_le hlt12 hc_inq))
      (Or.inl (Nat.lt_of_lt_of_le hlt12 hc_bkt)) (Or.inl (Nat.lt_of_lt_of_le hlt12 hc_tail))
      (Nat.ne_of_lt (Nat.lt_of_lt_of_le hlt_c (Nat.le_add_right _ _)))
      (Nat.ne_of_lt (Nat.lt_of_lt_of_le hlt_c (Nat.le_add_right _ _)))
      (Nat.ne_of_lt (Nat.lt_of_lt_of_le hlt_c (Nat.le_add_right _ _)))
      (Nat.ne_of_lt (Nat.lt_of_lt_of_le hlt_c (Nat.le_add_right _ _)))
  have htb_ht : tail_off + occ_bkt ≤ ht_off :=
    Nat.le_trans htb (Nat.le_trans (Nat.le_add_right _ _) hbh)
  have hht_i : CongHtInv congAndArityMax F_cur h0.cur_vars.toNat vs_i.scratch_buf
      vs_i.scratch_buf g_len.toNat ht_off ht_sz := fun k hk => by
    have hge_c12 : ctrl_off.toNat + 12 ≤ ht_off + k := Nat.le_trans hc_ht (Nat.le_add_right _ _)
    have hne_c : ∀ j < 12, ht_off + k ≠ ctrl_off.toNat + j := fun j hj =>
      Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hj ctrl_off.toNat) hge_c12)
    rw [hdisj (ht_off + k)
      (Or.inr (Nat.le_trans hit (Nat.le_trans (Nat.le_add_right _ _)
        (Nat.le_trans htb_ht (Nat.le_add_right _ _)))))
      (Or.inr (Nat.le_trans hbh (Nat.le_add_right _ _)))
      (Or.inr (Nat.le_trans htb_ht (Nat.le_add_right _ _)))
      (hne_c 4 (by decide)) (hne_c 5 (by decide)) (hne_c 10 (by decide)) (hne_c 11 (by decide))]
    rcases hht0 k hk with h1 | h2 | ⟨hg, hin⟩
    · exact Or.inl h1
    · exact Or.inr (Or.inl h2)
    · exact Or.inr (Or.inr ⟨congGateAt_frame hpre_i hg, congGateInSeq_frame hpre_i hin⟩)
  have hocc_i : CongOccListsOk g_len.toNat g_len.toNat ctrl_off.toNat occ_bkt
      bkt_off tail_off vs_i.scratch_buf := by
    have hne_of_ge : ∀ {x : Nat}, ctrl_off.toNat + 12 ≤ x → ∀ j < 12, x ≠ ctrl_off.toNat + j :=
      fun hx j hj => Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hj ctrl_off.toNat) hx)
    refine congOccListsOk_empty hg_le (fun b hb => ?_) (fun b hb => ?_)
    · have hx := Nat.le_trans hc_bkt (Nat.le_add_right bkt_off b)
      rw [hsb_i, hno_ctl _ (hne_of_ge hx 4 (by decide)) (hne_of_ge hx 5 (by decide))
        (hne_of_ge hx 10 (by decide)) (hne_of_ge hx 11 (by decide)),
        hagree_b' _ (Or.inr (Nat.le_trans hit (Nat.le_trans (Nat.le_add_right _ _)
          (Nat.le_trans htb (Nat.le_add_right _ _))))), (hbk_a b hb).1]; rfl
    · have hx := Nat.le_trans hc_tail (Nat.le_add_right tail_off b)
      rw [hsb_i, hno_ctl _ (hne_of_ge hx 4 (by decide)) (hne_of_ge hx 5 (by decide))
        (hne_of_ge hx 10 (by decide)) (hne_of_ge hx 11 (by decide)),
        hagree_b' _ (Or.inr (Nat.le_trans hit (Nat.le_add_right _ _))), (hbk_a b hb).2]; rfl
  have hc10_i : vs_i.scratch_buf[ctrl_off.toNat + 10]? = some 0xFFFFFFFF#32 := by
    rw [hsb_i]; dsimp only [scr_i]
    rw [List.getElem?_set_ne (we_add_ne (by decide)), List.getElem?_set_self hco10]
  have hc11_i : vs_i.scratch_buf[ctrl_off.toNat + 11]? = some 0#32 := by
    rw [hsb_i]; dsimp only [scr_i]; rw [List.getElem?_set_self hco11]
  have hml := wl_ext_mainLoop_wp Γ hEval (dummy := iw) (X := X)
    hg_le hc_cap htlim_le hht_pos hht_bnd0 hg_ht_le hht_cap
    hceqs.2.1 hceqs.2.2.1 hceqs.2.2.2.1 hceqs.2.2.2.2.1 ho_pos hopow
    (congGateInSeq_frame hpre_i (.here hg_pos)) hc10_i hc11_i
    ⟨hst_i,
      by rw [show vs_i.lit_mark = vs0.lit_mark from hother_i .lit_mark (by decide)]; exact hclr0,
      hlay_i, congGateSeqOk_frame_slice (fun idx _ hi => hpre_i idx hi) hseq0, hht_i, hocc_i⟩
    hm_i hQ
  rw [← hld0_eq, ← hld2_eq, ← hld4_eq, ← hld5_eq, ← hld6_eq] at hml
  exact hml

end LeanQbe.T.Examples.Kissat.Proofs.Congruence
