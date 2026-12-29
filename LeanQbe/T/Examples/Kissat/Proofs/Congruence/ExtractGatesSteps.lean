/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Src.Congruence
public import LeanQbe.T.Examples.Kissat.Spec.Congruence
public import LeanQbe.T.Examples.Kissat.Spec.Arena
public import LeanQbe.T.Examples.Kissat.Proofs.Congruence.Basic
public import LeanQbe.T.Examples.Kissat.Proofs.Congruence.Deps
public import LeanQbe.T.Examples.Kissat.Proofs.Congruence.GateTheory
public import LeanQbe.T.Examples.Kissat.Proofs.Congruence.ExtractGatesHelpers
public import LeanQbe.T.Examples.Kissat.Proofs.Congruence.ExtractGatesHelpers2
import LeanQbe.T.Examples.Kissat.Proofs.Common.BitVec
import LeanQbe.T.Logic.FrameCalc.HeadRules
import LeanQbe.T.Logic.FrameCalc.Std.BytesLemmas
import LeanQbe.T.Logic.ControlComb

/-!
# Pass-1 Step Proofs for `kissat_congruence_extract_gates` (`Proofs.Congruence.ExtractGatesSteps`)

Small-footprint `O(1)` `FC.Head` proofs for Pass 1 (`work_stk2` / `red_refs` stores, `h->res_sz`
`extract_and_clause` wrapper, `eg_pass1_collect_wp`, `eg_pass1_narrow_v2_wp`, and `eg_pass1_wp`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.Proofs.Congruence

open Std Std.Internal.Sat Std.ExtHashMap LeanQbe.T LeanQbe.T.FC FC.Head
open LeanQbe.T.Examples.Kissat.Ref LeanQbe.T.Examples.Kissat.Src.Congruence
open LeanQbe.T.Examples.Kissat.Spec LeanQbe.T.Examples.Kissat.Spec.Arena
open LeanQbe.T.Examples.Kissat.Spec.Dense LeanQbe.T.Examples.Kissat.Spec.Congruence
open LeanQbe.T.Examples.Kissat.Proofs.Common

/-! ## 1. Pure Arithmetic, Separation & `FC.Head` Micro-Kit -/

public theorem eg_clht_congr {h : FullHdr} {vs vs' : ArrVals} {ht_off ht_sz : Nat}
    (hht : CongClHtInv h vs ht_off ht_sz) (har : vs'.arena = vs.arena)
    (hscr : ∀ idx, ht_off ≤ idx → vs'.scratch_buf[idx]? = vs.scratch_buf[idx]?) :
    CongClHtInv h vs' ht_off ht_sz := by
  intro h64; obtain ⟨hbd, hpow, ⟨e, he, hemp⟩, hrefs⟩ := hht h64
  refine ⟨hbd, hpow, ⟨e, he, by rwa [hscr (ht_off + e) (Nat.le_add_right _ _)]⟩, fun idx hidx => ?_⟩
  dsimp only; rw [hscr (ht_off + idx) (Nat.le_add_right _ _), har]; exact hrefs idx hidx

private theorem eg_hdr_set_res_sz_twice (h : FullHdr) (a b : BitVec 64) :
    (h.set_res_sz a).set_res_sz b = h.set_res_sz b := rfl
private theorem eg_arrset_rest_set_ws2 (h : FullHdr) (vs : ArrVals) (ws2 : List (BitVec 32)) :
    ArrSet h [.tmp_lits, .lit_mark, .watch_vec, .watch_stk, .min_clr, .wsort]
      (vs.set .work_stk2 ws2) =
    ArrSet h [.tmp_lits, .lit_mark, .watch_vec, .watch_stk, .min_clr, .wsort] vs :=
  ArrSet.congr_vals fun a ha => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
private theorem eg_arrset_rest_set_rr (h : FullHdr) (vs : ArrVals) (rr : List (BitVec 32)) :
    ArrSet h [.tmp_lits, .lit_mark, .watch_vec, .watch_stk, .min_clr, .wsort]
      (vs.set .red_refs rr) =
    ArrSet h [.tmp_lits, .lit_mark, .watch_vec, .watch_stk, .min_clr, .wsort] vs :=
  ArrSet.congr_vals fun a ha => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
private theorem eg_scan_set_ws2 (h : FullHdr) (vs : ArrVals) (ws2 : List (BitVec 32)) :
    eg_scan_mem h (vs.set .work_stk2 ws2) =
      array (t := i32) h.arena vs.arena ⋆ array (t := i8) h.values vs.values ⋆
      array (t := i32) h.work_stk1 vs.work_stk1 ⋆ array (t := i32) h.work_stk2 ws2 ⋆
      array (t := i32) h.red_refs vs.red_refs ⋆ array (t := i32) h.tarjan_reach vs.tarjan_reach ⋆
      array (t := i32) h.scratch_buf vs.scratch_buf ⋆
      ArrSet h [.tmp_lits, .lit_mark, .watch_vec, .watch_stk, .min_clr, .wsort] vs := by
  unfold eg_scan_mem; rw [eg_arrset_rest_set_ws2]; rfl
private theorem eg_scan_set_rr (h : FullHdr) (vs : ArrVals) (rr : List (BitVec 32)) :
    eg_scan_mem h (vs.set .red_refs rr) =
      array (t := i32) h.arena vs.arena ⋆ array (t := i8) h.values vs.values ⋆
      array (t := i32) h.work_stk1 vs.work_stk1 ⋆ array (t := i32) h.work_stk2 vs.work_stk2 ⋆
      array (t := i32) h.red_refs rr ⋆ array (t := i32) h.tarjan_reach vs.tarjan_reach ⋆
      array (t := i32) h.scratch_buf vs.scratch_buf ⋆
      ArrSet h [.tmp_lits, .lit_mark, .watch_vec, .watch_stk, .min_clr, .wsort] vs := by
  unfold eg_scan_mem; rw [eg_arrset_rest_set_rr]; rfl
private theorem eg_add32_1 {a : BitVec 32} (h : a.toNat + 1 < 2 ^ 32) :
    (a + 1#32).toNat = a.toNat + 1 := by
  rw [BitVec.toNat_add, show (1#32 : BitVec 32).toNat = 1 from rfl, Nat.mod_eq_of_lt h]
private theorem eg_add64_2 {a : BitVec 64} (h : a.toNat + 2 < 2 ^ 64) :
    (a + 2#64).toNat = a.toNat + 2 := by
  rw [BitVec.toNat_add, show (2#64 : BitVec 64).toNat = 2 from rfl, Nat.mod_eq_of_lt h]
private theorem eg_addr_u64 (base idx : BitVec 64) :
    base + idx * 4#64 = base + BitVec.ofNat 64 (i32.bytes * idx.toNat) :=
  congrArg (base + ·) <| BitVec.eq_of_toNat_eq (by
    rw [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by decide : 4 < 2 ^ 64), Nat.mul_comm]; rfl)
private theorem eg_addr_i8 (base : BitVec 64) (idx : BitVec 32) :
    base + idx.setWidth 64 = base + BitVec.ofNat 64 (i8.bytes * idx.toNat) :=
  congrArg (base + ·) <| BitVec.eq_of_toNat_eq (by
    rw [Common.bv32_setWidth64_toNat, BitVec.toNat_ofNat, show i8.bytes = 1 from rfl, Nat.one_mul,
      Nat.mod_eq_of_lt (Nat.lt_trans idx.isLt (by decide))])

section Kit
variable {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}

private theorem eg_ld_l {P R : Mem 64 → Prop} {t : Ty} {a : BitVec 64} {v : Val t}
    (h : (P ⋆ R) m) (hl : ∀ {m1}, P m1 → loadVal m1 t a = some v) : loadVal m t a = some v :=
  let ⟨_, hp, hm⟩ := sep_extract_eq2 h; loadVal_frame hm (hl hp)
private theorem eg_st_l {P P' R : Mem 64 → Prop} {t : Ty} {a : BitVec 64} {v : Val t}
    (h : (P ⋆ R) m) (hs : ∀ {m1}, P m1 → storeOk m1 t a ∧ P' (storeMem m1 t a v)) :
    storeOk m t a ∧ (P' ⋆ R) (storeMem m t a v) :=
  let ⟨_, hp, hm⟩ := sep_extract_eq2 h; let ⟨hok, hp'⟩ := hs hp
  ⟨storeOk_frame hm hok, sep_eq_subst hp' (storeMem_frame hm hok v)⟩
private theorem eg_mid_ld {A B C : Mem 64 → Prop} {t : Ty} {a : BitVec 64} {v : Val t}
    (h : (A ⋆ B ⋆ C) m) (hl : ∀ {m1}, B m1 → loadVal m1 t a = some v) : loadVal m t a = some v :=
  eg_ld_l h fun h1 => eg_ld_l (sep_comm A B ▸ h1) hl
private theorem eg_mid_st {A B B' C : Mem 64 → Prop} {t : Ty} {a : BitVec 64} {v : Val t}
    (h : (A ⋆ B ⋆ C) m) (hs : ∀ {m1}, B m1 → storeOk m1 t a ∧ B' (storeMem m1 t a v)) :
    storeOk m t a ∧ (A ⋆ B' ⋆ C) (storeMem m t a v) :=
  eg_st_l h fun h1 =>
    let ⟨hok, h'⟩ := eg_st_l (sep_comm A B ▸ h1) hs; ⟨hok, sep_comm B' A ▸ h'⟩
private theorem eg_ld_r {P : Mem 64 → Prop} {t : Ty} {a : BitVec 64} {xs : List (Val t)} {i : Nat}
    (hb : t.bytes ≤ 2 ^ 64) (hi : i < xs.length) (h : (P ⋆ array a xs) m) :
    loadVal m t (a + BitVec.ofNat 64 (t.bytes * i)) = some (xs[i]'hi) :=
  loadVal_array hb hi (sep_comm P _ ▸ h)
private theorem eg_st_r {P : Mem 64 → Prop} {t : Ty} {a : BitVec 64} {xs : List (Val t)} {i : Nat}
    (v : Val t) (hb : t.bytes ≤ 2 ^ 64) (hi : i < xs.length) (h : (P ⋆ array a xs) m) :
    storeOk m t (a + BitVec.ofNat 64 (t.bytes * i)) ∧
    (P ⋆ array a (xs.set i v)) (storeMem m t (a + BitVec.ofNat 64 (t.bytes * i)) v) :=
  let ⟨h1, h2⟩ := store_array v hb hi (sep_comm P _ ▸ h); ⟨h1, sep_comm _ P ▸ h2⟩
private theorem eg_hdr_sl {hp val : BitVec 64} {h : FullHdr} {off : Nat} {m1 : Mem 64}
    (hoff : off + 8 ≤ 1152) (hs : (h.toBytes.drop off).take 8 = Int.toBytes 8 val.toInt)
    (hh : h.At hp = m1) :
    (bytes (hp + BitVec.ofNat 64 off) (Int.toBytes 8 val.toInt) ⋆
      (bytes hp (h.toBytes.take off) ⋆
        bytes (hp + BitVec.ofNat 64 (off + 8)) (h.toBytes.drop (off + 8)))) m1 := by
  have hbl := FullHdr.toBytes_length h
  have hsp := bytes_slice hp h.toBytes off 8 (hbl.symm ▸ hoff) (hbl.symm ▸ (by decide))
  rw [hs] at hsp; exact hsp ▸ (show bytes hp h.toBytes m1 from hh)
private theorem eg_ld_hdr {hp val : BitVec 64} {h : FullHdr} {P R : Mem 64 → Prop} {off : Nat}
    {k : Val i64 → Expr Val Cont [i64]} (hoff : off + 8 ≤ 1152)
    (hs : (h.toBytes.drop off).take 8 = Int.toBytes 8 val.toInt)
    (hm : (Eq (h.At hp) ⋆ P ⋆ R) m) (hk : wp Γ Q X (k val) m) :
    wp Γ Q X (egL2 (.add i64) (.var hp) (.imm (BitVec.ofNat 64 off)) fun p =>
      .load i64 (.var p) k) m :=
  head_wp_add rfl rfl <| head_wp_load (addr := hp + BitVec.ofNat 64 off) rfl
    (eg_ld_l hm fun h1 => eg_ld_l h1 fun hh => loadVal_cell64 (eg_hdr_sl hoff hs hh)) hk
private theorem eg_st_res_sz {hp rsz tk : BitVec 64} {h : FullHdr} {P R : Mem 64 → Prop}
    {k : Expr Val Cont [i64]} (hm : (Eq ((h.set_res_sz rsz).At hp) ⋆ P ⋆ R) m)
    (hk : ∀ m', (Eq ((h.set_res_sz tk).At hp) ⋆ P ⋆ R) m' → wp Γ Q X k m') :
    wp Γ Q X (egL2 (.add i64) (.var hp) (.imm (1144 : BitVec 64)) fun prs =>
      .store (t := i64) (.var tk) (.var prs) k) m := by
  have hs := eg_st_l hm fun h1 => eg_st_l h1 fun hh => by
    let h0 := h.set_res_sz rsz; have hbl := FullHdr.toBytes_length h0
    have hr := store_cell64 tk (eg_hdr_sl (by decide) (FullHdr.slice_res_sz h0) hh)
    refine ⟨hr.1, ?_⟩; show bytes hp (h.set_res_sz tk).toBytes _
    rw [← eg_hdr_set_res_sz_twice h rsz tk, ← FullHdr.set_res_sz_toBytes h0 tk,
      bytes_slice_replace hp h0.toBytes (Int.toBytes 8 tk.toInt) 1144 8
        (hbl.symm ▸ (by decide)) (Int.toBytes_length _ _) (hbl.symm ▸ (by decide))]
    exact hr.2
  exact head_wp_add rfl rfl ⟨hs.1, hk _ hs.2⟩
private theorem eg_ld_arena {hp rsz : BitVec 64} {h : FullHdr} {vs : ArrVals} {R : Mem 64 → Prop}
    {i : Nat} (hm : (Eq ((h.set_res_sz rsz).At hp) ⋆ ArrSet h congExtractGatesArrs vs ⋆ R) m)
    (hi : i < vs.arena.length) :
    loadVal m i32 (h.arena + BitVec.ofNat 64 (i32.bytes * i)) = some (vs.arena[i]'hi) :=
  eg_mid_ld hm fun h1 => eg_ld_l (eg_mem_eq_scan h vs ▸ h1) fun h1 => eg_ld_l h1 fun h1 =>
    eg_ld_l h1 fun h1 => eg_ld_l h1 fun h1 => eg_ld_l h1 fun h1 =>
    eg_ld_l h1 fun h1 => loadVal_array (by decide) hi h1
private theorem eg_ld_vals {hp rsz : BitVec 64} {h : FullHdr} {vs : ArrVals} {R : Mem 64 → Prop}
    {i : Nat} (hm : (Eq ((h.set_res_sz rsz).At hp) ⋆ ArrSet h congExtractGatesArrs vs ⋆ R) m)
    (hi : i < vs.values.length) :
    loadVal m i8 (h.values + BitVec.ofNat 64 (i8.bytes * i)) = some (vs.values[i]'hi) :=
  eg_mid_ld hm fun h1 => eg_ld_l (eg_mem_eq_scan h vs ▸ h1) fun h1 => eg_ld_l h1 fun h1 =>
    eg_ld_l h1 fun h1 => eg_ld_l h1 fun h1 => eg_ld_l h1 fun h1 =>
    eg_ld_l h1 fun h1 => eg_ld_r (by decide) hi h1
private theorem eg_ld_ws1 {hp rsz : BitVec 64} {h : FullHdr} {vs : ArrVals} {R : Mem 64 → Prop}
    {i : Nat} (hm : (Eq ((h.set_res_sz rsz).At hp) ⋆ ArrSet h congExtractGatesArrs vs ⋆ R) m)
    (hi : i < vs.work_stk1.length) :
    loadVal m i32 (h.work_stk1 + BitVec.ofNat 64 (i32.bytes * i)) = some (vs.work_stk1[i]'hi) :=
  eg_mid_ld hm fun h1 => eg_ld_l (eg_mem_eq_scan h vs ▸ h1) fun h1 => eg_ld_l h1 fun h1 =>
    eg_ld_l h1 fun h1 => eg_ld_l h1 fun h1 => eg_ld_l h1 fun h1 => eg_ld_r (by decide) hi h1
private theorem eg_st_ws2 {hp rsz : BitVec 64} {h : FullHdr} {vs : ArrVals} {R : Mem 64 → Prop}
    {i : Nat} (v : BitVec 32)
    (hm : (Eq ((h.set_res_sz rsz).At hp) ⋆ ArrSet h congExtractGatesArrs vs ⋆ R) m)
    (hi : i < vs.work_stk2.length) :
    storeOk m i32 (h.work_stk2 + BitVec.ofNat 64 (i32.bytes * i)) ∧
    (Eq ((h.set_res_sz rsz).At hp) ⋆ ArrSet h congExtractGatesArrs
      (vs.set .work_stk2 (vs.work_stk2.set i v)) ⋆ R)
      (storeMem m i32 (h.work_stk2 + BitVec.ofNat 64 (i32.bytes * i)) v) :=
  eg_mid_st hm fun h1 => by
    rw [eg_mem_eq_scan] at h1; unfold eg_scan_mem at h1
    obtain ⟨hok, h'⟩ := eg_st_l h1 fun h2 => eg_st_l h2 fun h3 => eg_st_l h3 fun h4 =>
      eg_st_l h4 fun h5 => eg_st_r v (by decide) hi h5
    exact ⟨hok, (eg_mem_eq_scan h _).symm ▸ (eg_scan_set_ws2 h vs _).symm ▸ h'⟩
private theorem eg_st_rr {hp rsz : BitVec 64} {h : FullHdr} {vs : ArrVals} {R : Mem 64 → Prop}
    {i : Nat} (v : BitVec 32)
    (hm : (Eq ((h.set_res_sz rsz).At hp) ⋆ ArrSet h congExtractGatesArrs vs ⋆ R) m)
    (hi : i < vs.red_refs.length) :
    storeOk m i32 (h.red_refs + BitVec.ofNat 64 (i32.bytes * i)) ∧
    (Eq ((h.set_res_sz rsz).At hp) ⋆ ArrSet h congExtractGatesArrs
      (vs.set .red_refs (vs.red_refs.set i v)) ⋆ R)
      (storeMem m i32 (h.red_refs + BitVec.ofNat 64 (i32.bytes * i)) v) :=
  eg_mid_st hm fun h1 => by
    rw [eg_mem_eq_scan] at h1; unfold eg_scan_mem at h1
    obtain ⟨hok, h'⟩ := eg_st_l h1 fun h2 => eg_st_l h2 fun h3 => eg_st_l h3 fun h4 =>
      eg_st_r v (by decide) hi h4
    exact ⟨hok, (eg_mem_eq_scan h _).symm ▸ (eg_scan_set_rr h vs _).symm ▸ h'⟩
private theorem eg_wp_ld32Idx {arr idx : BitVec 64} {i : Nat} {v : BitVec 32}
    {k : BitVec 32 → Expr Val Cont [i64]} (hi : idx.toNat = i)
    (hl : loadVal m i32 (arr + BitVec.ofNat 64 (i32.bytes * i)) = some v)
    (hk : wp Γ Q X (k v) m) : wp Γ Q X (egLd32Idx arr idx k) m :=
  head_wp_mul rfl rfl <| head_wp_add rfl rfl <|
    head_wp_load (addr := arr + idx * 4#64) rfl (by rw [eg_addr_u64, hi]; exact hl) hk
private theorem eg_wp_ld8 {arr : BitVec 64} {idx : BitVec 32} {v : BitVec 8}
    {k : BitVec 8 → Expr Val Cont [i64]}
    (hl : loadVal m i8 (arr + BitVec.ofNat 64 (i8.bytes * idx.toNat)) = some v)
    (hk : wp Γ Q X (k v) m) : wp Γ Q X (egLd8 arr idx k) m :=
  head_wp_zext rfl (by decide) <| head_wp_add rfl rfl <|
    head_wp_load (addr := arr + idx.setWidth 64) rfl (eg_addr_i8 arr idx ▸ hl) hk
private theorem eg_wp_sgn0_sgt {v : BitVec 8} {e₁ e₂ : Expr Val Cont [i64]}
    (hT : (0#32 : BitVec 32).slt (v.signExtend 32) = true → wp Γ Q X e₁ m)
    (hF : (0#32 : BitVec 32).slt (v.signExtend 32) = false → wp Γ Q X e₂ m) :
    wp Γ Q X (egSgn0 .sgt v fun c => .jnz (.var c) e₁ e₂) m :=
  head_wp_trunc_lit (by decide) rfl <| head_wp_sext (va := v) rfl (by decide) <|
    head_wp_sext_lit (v := 0#32) (by decide) rfl <|
    head_wp_cmp_sgt (va := v.signExtend 32) (vb := 0#32) rfl rfl <| head_wp_jnz rfl hT hF
private theorem eg_wp_sgn0_eq {v : BitVec 8} {e₁ e₂ : Expr Val Cont [i64]}
    (hT : v.signExtend 32 = 0#32 → wp Γ Q X e₁ m) (hF : v.signExtend 32 ≠ 0#32 → wp Γ Q X e₂ m) :
    wp Γ Q X (egSgn0 .eq v fun c => .jnz (.var c) e₁ e₂) m :=
  head_wp_trunc_lit (by decide) rfl <| head_wp_sext (va := v) rfl (by decide) <|
    head_wp_sext_lit (v := 0#32) (by decide) rfl <|
    head_wp_cmp_eq (va := v.signExtend 32) (vb := 0#32) rfl rfl <| head_wp_jnz rfl
      (fun ht => hT (beq_iff_eq.mp ht)) (fun hf => hF (beq_eq_false_iff_ne.mp hf))
private theorem eg_c32_ult {a b : Arg Val i32} {va vb : BitVec 32} {e₁ e₂ : Expr Val Cont [i64]}
    (ha : a.val = va) (hb : b.val = vb) (hT : va.toNat < vb.toNat → wp Γ Q X e₁ m)
    (hF : vb.toNat ≤ va.toNat → wp Γ Q X e₂ m) :
    wp Γ Q X (egCmp32 .ult a b fun c => .jnz (.var c) e₁ e₂) m :=
  head_wp_cmp_ult ha hb <| head_wp_jnz rfl
    (fun ht => hT (of_decide_eq_true ht)) (fun hf => hF (Nat.le_of_not_lt (of_decide_eq_false hf)))
private theorem eg_c32_ule {a b : Arg Val i32} {va vb : BitVec 32} {e₁ e₂ : Expr Val Cont [i64]}
    (ha : a.val = va) (hb : b.val = vb) (hT : va.toNat ≤ vb.toNat → wp Γ Q X e₁ m)
    (hF : vb.toNat < va.toNat → wp Γ Q X e₂ m) :
    wp Γ Q X (egCmp32 .ule a b fun c => .jnz (.var c) e₁ e₂) m :=
  head_wp_cmp_ule ha hb <| head_wp_jnz rfl
    (fun ht => hT (of_decide_eq_true ht)) (fun hf => hF (Nat.lt_of_not_ge (of_decide_eq_false hf)))
private theorem eg_c32_ugt {a b : Arg Val i32} {va vb : BitVec 32} {e₁ e₂ : Expr Val Cont [i64]}
    (ha : a.val = va) (hb : b.val = vb) (hT : vb.toNat < va.toNat → wp Γ Q X e₁ m)
    (hF : va.toNat ≤ vb.toNat → wp Γ Q X e₂ m) :
    wp Γ Q X (egCmp32 .ugt a b fun c => .jnz (.var c) e₁ e₂) m :=
  head_wp_cmp_ugt ha hb <| head_wp_jnz rfl
    (fun ht => hT (of_decide_eq_true ht)) (fun hf => hF (Nat.le_of_not_lt (of_decide_eq_false hf)))
private theorem eg_c32_uge {a b : Arg Val i32} {va vb : BitVec 32} {e₁ e₂ : Expr Val Cont [i64]}
    (ha : a.val = va) (hb : b.val = vb) (hT : vb.toNat ≤ va.toNat → wp Γ Q X e₁ m)
    (hF : va.toNat < vb.toNat → wp Γ Q X e₂ m) :
    wp Γ Q X (egCmp32 .uge a b fun c => .jnz (.var c) e₁ e₂) m :=
  head_wp_cmp_uge ha hb <| head_wp_jnz rfl
    (fun ht => hT (of_decide_eq_true ht)) (fun hf => hF (Nat.lt_of_not_ge (of_decide_eq_false hf)))
private theorem eg_c32_eq {a b : Arg Val i32} {va vb : BitVec 32} {e₁ e₂ : Expr Val Cont [i64]}
    (ha : a.val = va) (hb : b.val = vb) (hT : va = vb → wp Γ Q X e₁ m)
    (hF : va ≠ vb → wp Γ Q X e₂ m) :
    wp Γ Q X (egCmp32 .eq a b fun c => .jnz (.var c) e₁ e₂) m :=
  head_wp_cmp_eq ha hb <| head_wp_jnz rfl
    (fun ht => hT (beq_iff_eq.mp ht)) (fun hf => hF (beq_eq_false_iff_ne.mp hf))
private theorem eg_c64_ult {a b : Arg Val i64} {va vb : BitVec 64} {e₁ e₂ : Expr Val Cont [i64]}
    (ha : a.val = va) (hb : b.val = vb) (hT : va.toNat < vb.toNat → wp Γ Q X e₁ m)
    (hF : vb.toNat ≤ va.toNat → wp Γ Q X e₂ m) :
    wp Γ Q X (egCmp64 .ult a b fun c => .jnz (.var c) e₁ e₂) m :=
  head_wp_cmp_ult ha hb <| head_wp_jnz rfl
    (fun ht => hT (of_decide_eq_true ht)) (fun hf => hF (Nat.le_of_not_lt (of_decide_eq_false hf)))
private theorem eg_c64_ule {a b : Arg Val i64} {va vb : BitVec 64} {e₁ e₂ : Expr Val Cont [i64]}
    (ha : a.val = va) (hb : b.val = vb) (hT : va.toNat ≤ vb.toNat → wp Γ Q X e₁ m)
    (hF : vb.toNat < va.toNat → wp Γ Q X e₂ m) :
    wp Γ Q X (egCmp64 .ule a b fun c => .jnz (.var c) e₁ e₂) m :=
  head_wp_cmp_ule ha hb <| head_wp_jnz rfl
    (fun ht => hT (of_decide_eq_true ht)) (fun hf => hF (Nat.lt_of_not_ge (of_decide_eq_false hf)))
private theorem eg_c64_uge {a b : Arg Val i64} {va vb : BitVec 64} {e₁ e₂ : Expr Val Cont [i64]}
    (ha : a.val = va) (hb : b.val = vb) (hT : vb.toNat ≤ va.toNat → wp Γ Q X e₁ m)
    (hF : va.toNat < vb.toNat → wp Γ Q X e₂ m) :
    wp Γ Q X (egCmp64 .uge a b fun c => .jnz (.var c) e₁ e₂) m :=
  head_wp_cmp_uge ha hb <| head_wp_jnz rfl
    (fun ht => hT (of_decide_eq_true ht)) (fun hf => hF (Nat.lt_of_not_ge (of_decide_eq_false hf)))
end Kit

/-! ## 2. Shared Heap Stores & `extract_and_clause` Header Wrapper -/

@[expose] public noncomputable def egWs2SetExpr {V : Ty → Type} {L : List Ty → Type}
    (base : V i64) (usz l : V i32) (k : Expr V L [i64]) : Expr V L [i64] :=
  egL1 (.zext 32 64) (.var usz) fun u64 =>
  egL2 (.mul i64) (.var u64) (.imm (4 : BitVec 64)) fun uoff =>
  egL2 (.add i64) (.var base) (.var uoff) fun bptr =>
  .store (t := i32) (.var l) (.var bptr) k

public theorem eg_ws2_set_wp {Γ : Env} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h : FullHdr} {vs : ArrVals} {hp rsz : BitVec 64} {usz l : BitVec 32}
    {R : Mem 64 → Prop} {m : Mem 64} {Q : Post [i64]} {X : XPost} {k : Expr Val Cont [i64]}
    (inv : EgInv F0 F_cur h vs) (hu_lt : (usz.setWidth 64).toNat < vs.work_stk2.length)
    (hm : (Eq ((h.set_res_sz rsz).At hp) ⋆ ArrSet h congExtractGatesArrs vs ⋆ R) m)
    (hk : ∀ ws2' m', ws2'.length = 2 * h.max_vars.toNat → ws2' = vs.work_stk2.set usz.toNat l →
      (Eq ((h.set_res_sz rsz).At hp) ⋆ ArrSet h congExtractGatesArrs
        (vs.set .work_stk2 ws2') ⋆ R) m' →
      wp Γ Q X k m') :
    wp Γ Q X (egWs2SetExpr h.work_stk2 usz l k) m := by
  have hu_n := Common.bv32_setWidth64_toNat usz
  have hws2l : vs.work_stk2.length = 2 * h.max_vars.toNat := inv.arr_lens .work_stk2 (by decide)
  have hs := eg_st_ws2 l hm (hu_n ▸ hu_lt)
  have ha : h.work_stk2 + usz.setWidth 64 * 4#64 =
      h.work_stk2 + BitVec.ofNat 64 (i32.bytes * usz.toNat) := by rw [eg_addr_u64, hu_n]
  exact head_wp_zext (va := usz) rfl (by decide) <| head_wp_mul rfl rfl <| head_wp_add rfl rfl
    ⟨ha.symm ▸ hs.1, hk _ _ (by rw [List.length_set, hws2l]) rfl (ha.symm ▸ hs.2)⟩

@[expose] public noncomputable def egRrSetExpr {V : Ty → Type} {L : List Ty → Type}
    (rr wn p : V i64) (k : Expr V L [i64]) : Expr V L [i64] :=
  egL2 (.mul i64) (.var wn) (.imm (4 : BitVec 64)) fun woff =>
  egL2 (.add i64) (.var rr) (.var woff) fun rptr =>
  egL1 (.trunc 64 32) (.var p) fun p32 =>
  .store (t := i32) (.var p32) (.var rptr) k

private theorem eg_rr_set_wp {Γ : Env} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h : FullHdr} {vs : ArrVals} {hp rsz wn p : BitVec 64}
    {R : Mem 64 → Prop} {m : Mem 64} {Q : Post [i64]} {X : XPost} {k : Expr Val Cont [i64]}
    (inv : EgInv F0 F_cur h vs) (hwn_lt : wn.toNat < h.red_cap.toNat)
    (hm : (Eq ((h.set_res_sz rsz).At hp) ⋆ ArrSet h congExtractGatesArrs vs ⋆ R) m)
    (hk : ∀ rr' m', rr'.length = h.red_cap.toNat →
      rr' = vs.red_refs.set wn.toNat (p.setWidth 32) →
      (Eq ((h.set_res_sz rsz).At hp) ⋆ ArrSet h congExtractGatesArrs
        (vs.set .red_refs rr') ⋆ R) m' →
      wp Γ Q X k m') :
    wp Γ Q X (egRrSetExpr h.red_refs wn p k) m := by
  have hrrl : vs.red_refs.length = h.red_cap.toNat := inv.arr_lens .red_refs (by decide)
  have hs := eg_st_rr (p.setWidth 32) hm (hrrl.symm ▸ hwn_lt)
  have ha := eg_addr_u64 h.red_refs wn
  exact head_wp_mul rfl rfl <| head_wp_add rfl rfl <| head_wp_trunc (va := p) rfl (by decide)
    ⟨ha.symm ▸ hs.1, hk _ _ (by rw [List.length_set, hrrl]) rfl (ha.symm ▸ hs.2)⟩

@[expose] public noncomputable def egCallExtAndHdrExpr {V : Ty → Type} {L : List Ty → Type}
    (hp tk gl g_cap tick_lim : V i64) (usz : V i32)
    (k : Tup V [i64, i64] → Expr V L [i64]) : Expr V L [i64] :=
  egL2 (.add i64) (.var hp) (.imm (1144 : BitVec 64)) fun prs =>
  .store (t := i64) (.var tk) (.var prs) (
  .call (as := [i64, i32, i64, i64, i64]) (bs := [i64])
    "kissat_congruence_extract_and_clause"
    (.var hp, (.var usz, (.var gl, (.var g_cap, (.var tick_lim, ()))))) fun (ret, ()) =>
  egL2 (.add i64) (.var hp) (.imm (1144 : BitVec 64)) fun prs' =>
  .load i64 (.var prs') fun rsz' =>
  k (ret, (rsz', ())))

public theorem eg_call_extAnd_hdr_wp {Γ : Env}
    (hExtAnd : Γ.Has "kissat_congruence_extract_and_clause" congExtractAndClauseSpec)
    {maxA : Nat} {hp rsz tk g_len g_cap tick_lim : BitVec 64} {usz : BitVec 32}
    {F0 : CNF Nat} {F_cur : List (List Nat)} {h : FullHdr} {vs : ArrVals}
    {R : Mem 64 → Prop} {m : Mem 64} {Q : Post [i64]} {X : XPost}
    {k : Tup Val [i64, i64] → Expr Val Cont [i64]}
    (hmaxA : maxA ≤ congAndArityMax) (inv : EgInv F0 F_cur h vs)
    (husz3 : 3 ≤ usz.toNat) (husz_maxA : usz.toNat - 1 ≤ maxA)
    (husz_cv : usz.toNat ≤ h.cur_vars.toNat)
    (hg_le : g_len.toNat ≤ g_cap.toNat) (hg_cap : g_cap.toNat ≤ h.scratch_cap.toNat)
    (hseq : CongGateSeqOk maxA F_cur h.cur_vars.toNat vs.scratch_buf g_len.toNat 0)
    (hlt : ∀ j < usz.toNat, (vs.work_stk2[j]?.getD 0#32).toNat < 2 * h.cur_vars.toNat)
    (hdiff : ∀ j < usz.toNat, ∀ j2 < usz.toNat, j ≠ j2 →
      (vs.work_stk2[j]?.getD 0#32).toNat ≠ (vs.work_stk2[j2]?.getD 0#32).toNat)
    (hent : (cnfOfClauses F_cur).EntailsClause (cnfClause
      ((List.range usz.toNat).map fun j => (vs.work_stk2[j]?.getD 0#32).toNat)))
    (hm : (Eq ((h.set_res_sz rsz).At hp) ⋆ ArrSet h congExtractGatesArrs vs ⋆ R) m)
    (hk : ∀ (ret rsz' : BitVec 64) (vs' : ArrVals) (m' : Mem 64),
      EgInv F0 F_cur h vs' →
      vs'.arena = vs.arena → vs'.values = vs.values →
      vs'.watch_vec = vs.watch_vec → vs'.watch_stk = vs.watch_stk →
      vs'.work_stk1 = vs.work_stk1 → vs'.work_stk2 = vs.work_stk2 →
      vs'.red_refs = vs.red_refs →
      g_len.toNat ≤ ret.toNat → ret.toNat ≤ g_cap.toNat →
      (∀ idx < g_len.toNat, vs'.scratch_buf[idx]? = vs.scratch_buf[idx]?) →
      (∀ idx, g_cap.toNat ≤ idx → vs'.scratch_buf[idx]? = vs.scratch_buf[idx]?) →
      CongGateSeqOk maxA F_cur h.cur_vars.toNat vs'.scratch_buf ret.toNat 0 →
      (Eq ((h.set_res_sz rsz').At hp) ⋆ ArrSet h congExtractGatesArrs vs' ⋆ R) m' →
      wp Γ Q X (k (ret, (rsz', ()))) m') :
    wp Γ Q X (egCallExtAndHdrExpr hp tk g_len g_cap tick_lim usz k) m :=
  eg_st_res_sz hm fun _ hm1 =>
    eg_call_extractAnd hExtAnd hmaxA inv husz3 husz_maxA husz_cv hg_le hg_cap hseq hlt hdiff hent
      hm1 fun ret rsz' vs' m2 inv' ha' hv' hwv' hws' hws1' hws2' hrr' hlo hhi hpre hpost hseq'
        hm2 =>
      eg_ld_hdr (by decide) (FullHdr.slice_res_sz (h.set_res_sz rsz')) hm2 <|
        hk ret rsz' vs' m2 inv' ha' hv' hwv' hws' hws1' hws2' hrr' hlo hhi hpre hpost hseq' hm2

/-! ## 3. Pass-1 Literal Collection (`eg_pass1_collect_wp`) -/

@[expose] public noncomputable def egPass1CollectExpr {V : Ty → Type} {L : List Ty → Type}
    (ar base nbc vals cv : V i64) (p : V i64) (sz : V i32)
    (k : Tup V [i32, i32, i32, .bool, i32] → Expr V L [i64]) : Expr V L [i64] :=
  .group (sig := [[i32, i32, i32, .bool, i32]]) (fun (_B1, ()) => .cons k .nil)
    fun (B1, ()) =>
  .group (sig := [[i32, i32, i32, i32]]) (fun (L1, ()) =>
    .cons (fun (usz, (mx, (mn, (kk, ())))) =>
      egCmp32 .ult (.var kk) (.var sz) fun ck => .jnz (.var ck) (
        egL2 (.add i64) (.var p) (.imm (3 : BitVec 64)) fun p3 =>
        egL1 (.zext 32 64) (.var kk) fun k64 =>
        egL2 (.add i64) (.var p3) (.var k64) fun pk =>
        egLd32Idx ar pk fun l => egLd8 vals l fun lv =>
        egSgn0 .sgt lv fun hp => .jnz (.var hp) (
          .jump B1 (.var usz, (.var mx, (.var mn, (.imm (true : Bool), (.var kk, ())))))) (
        .group (sig := [[i32, i32, i32, .bool]])
          (fun (_Jl, ()) => .cons (fun (u', (mx', (mn', (_sat', ())))) =>
            egL2 (.add i32) (.var kk) (.imm (1 : BitVec 32)) fun kk1 =>
            .jump L1 (.var u', (.var mx', (.var mn', (.var kk1, ()))))) .nil) fun (Jl, ()) =>
        egSgn0 .eq lv fun hz => .jnz (.var hz) (
          egCmp32 .uge (.var usz) (.imm (1000001 : BitVec 32)) fun u1m =>
          .jnz (.var u1m) (.jump B1 (.var usz, (.var mx, (.var mn,
            (.imm (true : Bool), (.var kk, ())))))) (
          egL1 (.zext 32 64) (.var usz) fun u64 =>
          egCmp64 .uge (.var u64) (.var cv) fun ucv =>
          .jnz (.var ucv) (.jump B1 (.var usz, (.var mx, (.var mn,
            (.imm (true : Bool), (.var kk, ())))))) (
          egWs2SetExpr base usz l (
          egL2 (.add i32) (.var usz) (.imm (1 : BitVec 32)) fun u1 =>
          egL1 (.zext 32 64) (.var l) fun l64 =>
          egLd32Idx nbc l64 fun cn =>
          .group (sig := [[i32]]) (fun (_Jmx, ()) => .cons (fun (mx', ()) =>
            .group (sig := [[i32]]) (fun (_Jmn, ()) => .cons (fun (mn', ()) =>
              .jump Jl (.var u1, (.var mx', (.var mn',
                (.imm (false : Bool), ()))))) .nil) fun (Jmn, ()) =>
            egCmp32 .ult (.var cn) (.var mn) fun clt => .jnz (.var clt)
              (.jump Jmn (.var cn, ())) (.jump Jmn (.var mn, ()))) .nil) fun (Jmx, ()) =>
          egCmp32 .ugt (.var cn) (.var mx) fun cgt => .jnz (.var cgt)
            (.jump Jmx (.var cn, ())) (.jump Jmx (.var mx, ()))))))
        (.jump Jl (.var usz, (.var mx, (.var mn, (.imm (false : Bool), ())))))))
      (.jump B1 (.var usz, (.var mx, (.var mn, (.imm (false : Bool), (.var kk, ()))))))) .nil)
    fun (L1, ()) =>
  .jump L1 (.imm (0 : BitVec 32), (.imm (0 : BitVec 32), (.imm (4294967295 : BitVec 32),
    (.imm (0 : BitVec 32), ()))))

private theorem eg_pass1_collect_wp {Γ : Env} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h : FullHdr} {vs : ArrVals} {hp rsz p : BitVec 64} {sz_bv : BitVec 32}
    {R : Mem 64 → Prop} {mp : Mem 64} {Q : Post [i64]} {X : XPost}
    {k : Tup Val [i32, i32, i32, .bool, i32] → Expr Val Cont [i64]}
    (inv : EgInv F0 F_cur h vs) (hp_ref : p.toNat ∈ arenaClauseRefs vs.arena h.arena_len.toNat)
    (hng : arenaClauseGarb vs.arena p.toNat = false)
    (hsz_eq : arenaClauseSize vs.arena p.toNat = sz_bv.toNat)
    (hbd_sz : p.toNat + 3 + sz_bv.toNat ≤ vs.arena.length)
    (hm : (Eq ((h.set_res_sz rsz).At hp) ⋆ ArrSet h congExtractGatesArrs vs ⋆ R) mp)
    (hk : ∀ usz mx mn sat kk ws2' m',
      ws2'.length = 2 * h.max_vars.toNat →
      (sat = false → egCollectDone F_cur h.cur_vars.toNat usz ws2') →
      (Eq ((h.set_res_sz rsz).At hp) ⋆ ArrSet h congExtractGatesArrs
        (vs.set .work_stk2 ws2') ⋆ R) m' →
      wp Γ Q X (k (usz, (mx, (mn, (sat, (kk, ())))))) m') :
    wp Γ Q X (egPass1CollectExpr h.arena h.work_stk2 h.work_stk1 h.values
      h.cur_vars p sz_bv k) mp := by
  have hac := inv.bounds.arena_cap_lt; have hcv_le := inv.bounds.cur_vars_le
  have harl : vs.arena.length = h.arena_cap.toNat := inv.arr_lens .arena (by decide)
  have hws1l : vs.work_stk1.length = 2 * h.max_vars.toNat := inv.arr_lens .work_stk1 (by decide)
  have hws2l : vs.work_stk2.length = 2 * h.max_vars.toNat := inv.arr_lens .work_stk2 (by decide)
  refine wp_loop_break_group (brkTs := [i32, i32, i32, .bool, i32])
    (lpTs := [i32, i32, i32, i32])
    (fun q mb => ∃ ws2 : List (BitVec 32), ws2.length = 2 * h.max_vars.toNat ∧
      (q.2.2.2.1 = false → egCollectDone F_cur h.cur_vars.toNat q.1 ws2) ∧
      (Eq ((h.set_res_sz rsz).At hp) ⋆ ArrSet h congExtractGatesArrs
        (vs.set .work_stk2 ws2) ⋆ R) mb)
    (fun rem q mk => ∃ ws2 : List (BitVec 32), rem = sz_bv.toNat - q.2.2.2.1.toNat ∧
      egCollectBase h.max_vars.toNat h.cur_vars.toNat vs.arena vs.values
        p.toNat sz_bv.toNat q.1 q.2.2.2.1 ws2 ∧
      (Eq ((h.set_res_sz rsz).At hp) ⋆ ArrSet h congExtractGatesArrs
        (vs.set .work_stk2 ws2) ⋆ R) mk) ?_ ?_ ?_
  · rintro _ ⟨usz, mx, mn, sat, kk, ⟨⟩⟩ mb ⟨ws2, hws2_l, hnsat, hmb⟩
    rw [Blocks.get_here]; exact hk usz mx mn sat kk ws2 mb hws2_l hnsat hmb
  · rintro B1 L1 _ ⟨usz, mx, mn, kk, ⟨⟩⟩ mk hB1 hL1
      ⟨ws2, rfl, ⟨hws2_l, hkk_le, hu_max, hu_k, hu_cv, hlt_u,
        ⟨idxs, hid_len, hid_nd, hid_lt, hws2_map, hcov_k⟩⟩, hmk⟩
    rw [Blocks.get_here]
    let vsb := vs.set .work_stk2 ws2
    have hinvb : EgInv F0 F_cur h vsb := egInv_with_ws2 inv hws2_l
    refine eg_c32_ult rfl rfl (fun hkk_lt => ?_) fun hkk_ge => ?_
    · have hkk1_n : (kk + 1#32).toNat = kk.toNat + 1 :=
        eg_add32_1 (Nat.lt_of_le_of_lt hkk_lt sz_bv.isLt)
      have hp3k_lt : p.toNat + 3 + kk.toNat < vs.arena.length :=
        Nat.lt_of_lt_of_le (Nat.add_lt_add_left hkk_lt (p.toNat + 3)) hbd_sz
      have hp3k_64 : p.toNat + 3 + kk.toNat < 2 ^ 64 :=
        Nat.lt_trans (harl ▸ hp3k_lt) (Nat.lt_trans hac (by decide))
      have hp3k_n : (p + 3#64 + kk.setWidth 64).toNat = p.toNat + 3 + kk.toNat :=
        eg_bv64_add_zext32 (k := 3#32) hp3k_64
      have hp3k_arr : (p + 3#64 + kk.setWidth 64).toNat < vs.arena.length := hp3k_n.symm ▸ hp3k_lt
      let lk := vs.arena[(p + 3#64 + kk.setWidth 64).toNat]'hp3k_arr
      obtain ⟨hlk_eq, hlk_lt, hlk_v, hdom_lk⟩ :=
        eg_arena_lit_ok inv hp_ref hng hsz_eq hbd_sz hkk_lt hp3k_n hp3k_arr
      have hlk_vn : lk.toNat < vs.values.length := Common.bv32_setWidth64_toNat lk ▸ hlk_v
      have hbr : B1 (usz, (mx, (mn, (true, (kk, ()))))) mk :=
        hB1 _ mk ⟨ws2, hws2_l, fun hf => Bool.noConfusion hf, hmk⟩
      refine head_wp_add rfl rfl <| head_wp_zext rfl (by decide) <| head_wp_add rfl rfl <|
        eg_wp_ld32Idx rfl (eg_ld_arena (vs := vsb) hmk hp3k_arr) <|
        eg_wp_ld8 (eg_ld_vals (vs := vsb) hmk hlk_vn) <|
        eg_wp_sgn0_sgt (fun _ => head_wp_jump rfl rfl hbr) fun hnsgt => ?_
      refine wp_join_group (ts := [i32, i32, i32, .bool])
        (fun q mc' => ∃ ws2' : List (BitVec 32),
          egCollectBase h.max_vars.toNat h.cur_vars.toNat vs.arena vs.values
            p.toNat sz_bv.toNat q.1 (kk + 1#32) ws2' ∧
          (Eq ((h.set_res_sz rsz).At hp) ⋆ ArrSet h congExtractGatesArrs
            (vs.set .work_stk2 ws2') ⋆ R) mc')
        (fun _ ⟨u', mx', mn', _, ⟨⟩⟩ mc' ⟨ws2', hbase', hmc'⟩ => by
          rw [Blocks.get_here]
          exact head_wp_add rfl rfl <| head_wp_jump rfl rfl <|
            hL1 (sz_bv.toNat - (kk + 1#32).toNat) (u', mx', mn', kk + 1#32, ()) mc'
              (by rw [hkk1_n]; exact Nat.sub_lt_sub_left hkk_lt (Nat.lt_succ_self _))
              ⟨ws2', rfl, hbase', hmc'⟩) fun Jl hJl => ?_
      refine eg_wp_sgn0_eq (fun _ => ?_) fun hne0 => head_wp_jump rfl rfl <|
        hJl (usz, mx, mn, false, ()) mk ⟨ws2, ⟨hws2_l, hkk1_n.symm ▸ hkk_lt, hu_max,
          Nat.le_trans hu_k (hkk1_n.symm ▸ Nat.le_succ _), hu_cv, hlt_u,
          ⟨idxs, hid_len, hid_nd, fun q hq => hkk1_n.symm ▸ Nat.lt_succ_of_lt (hid_lt q hq),
            hws2_map, hkk1_n.symm ▸ eg_collect_false_ok hp3k_lt hlk_eq hdom_lk
              (eg_vals_nsgt hlk_v (Common.bv32_setWidth64_toNat lk).symm hnsgt)
              (eg_vals_ne0 hlk_v (Common.bv32_setWidth64_toNat lk).symm hne0) hcov_k⟩⟩, hmk⟩
      refine eg_c32_uge rfl rfl (fun _ => head_wp_jump rfl rfl hbr) fun hu_ltm =>
        head_wp_zext (va := usz) rfl (by decide) <|
        eg_c64_uge rfl rfl (fun _ => head_wp_jump rfl rfl hbr) fun hu_lt_cv0 => ?_
      have hu_lt_cv : usz.toNat < h.cur_vars.toNat := Common.bv32_setWidth64_toNat usz ▸ hu_lt_cv0
      have hu1_n : (usz + 1#32).toNat = usz.toNat + 1 :=
        eg_add32_1 (Nat.lt_trans (Nat.add_lt_add_right hu_ltm 1) (by decide))
      have hu_ws2 : usz.toNat < ws2.length :=
        hws2_l.symm ▸ Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le hu_lt_cv hcv_le)
          (Nat.le_mul_of_pos_left _ (by decide))
      have hu_ws2_64 : (usz.setWidth 64).toNat < vsb.work_stk2.length :=
        (Common.bv32_setWidth64_toNat usz).symm ▸ hu_ws2
      have hlk_ws1 : lk.toNat < vsb.work_stk1.length :=
        hws1l.symm ▸ Nat.lt_of_lt_of_le hlk_lt (Nat.mul_le_mul_left 2 hcv_le)
      refine eg_ws2_set_wp hinvb hu_ws2_64 hmk fun ws2' m_st hws2'_l hset_eq hm2' => ?_
      have hm2'' : (Eq ((h.set_res_sz rsz).At hp) ⋆ ArrSet h congExtractGatesArrs
          (vs.set .work_stk2 ws2') ⋆ R) m_st := by
        rwa [show vsb.set .work_stk2 ws2' = vs.set .work_stk2 ws2' by cases vs; rfl] at hm2'
      have hstep := eg_collect_append_ok hu_ws2 hp3k_lt hlk_eq hlk_lt hlt_u hid_len hid_nd hid_lt
        hws2_map hcov_k
      refine head_wp_add rfl rfl <| head_wp_zext (va := lk) rfl (by decide) <|
        eg_wp_ld32Idx (Common.bv32_setWidth64_toNat lk)
          (eg_ld_ws1 (vs := vs.set .work_stk2 ws2') hm2'' hlk_ws1) <|
        wp_join_group (ts := [i32]) (fun _ mmx => mmx = m_st)
          (fun _ ⟨mx', ⟨⟩⟩ mmx hmmx => by
            rw [hmmx, Blocks.get_here]
            refine wp_join_group (ts := [i32]) (fun _ mmn => mmn = m_st)
              (fun _ ⟨mn', ⟨⟩⟩ mmn hmmn => by
                rw [hmmn, Blocks.get_here]
                exact head_wp_jump rfl rfl <| hJl (usz + 1#32, mx', mn', false, ()) m_st
                  ⟨ws2', ⟨hws2'_l, hkk1_n.symm ▸ hkk_lt, hu1_n.symm ▸ hu_ltm,
                    hu1_n.symm ▸ hkk1_n.symm ▸ Nat.succ_le_succ hu_k, hu1_n.symm ▸ hu_lt_cv,
                    by rw [hu1_n, hset_eq]; exact hstep.1,
                    by rw [hu1_n, hkk1_n, hset_eq]; exact hstep.2⟩, hm2''⟩)
              fun _ hJmn => eg_c32_ult rfl rfl (fun _ => head_wp_jump rfl rfl (hJmn _ m_st rfl))
                fun _ => head_wp_jump rfl rfl (hJmn _ m_st rfl))
          fun _ hJmx => eg_c32_ugt rfl rfl (fun _ => head_wp_jump rfl rfl (hJmx _ m_st rfl))
            fun _ => head_wp_jump rfl rfl (hJmx _ m_st rfl)
    · have hkk_e : kk.toNat = sz_bv.toNat := Nat.le_antisymm hkk_le hkk_ge
      have hu_ws2_le : usz.toNat ≤ ws2.length :=
        hws2_l.symm ▸ Nat.le_trans (Nat.le_trans hu_cv hcv_le)
          (Nat.le_mul_of_pos_left _ (by decide))
      obtain ⟨hdiff_u, hent_u⟩ := eg_clause_collect_done inv hp_ref hng hsz_eq hbd_sz
        hu_ws2_le hid_len hid_nd (hkk_e ▸ hid_lt) hws2_map (hkk_e ▸ hcov_k)
      exact head_wp_jump rfl rfl <| hB1 _ mk
        ⟨ws2, hws2_l, fun _ => ⟨hu_max, hu_cv, hlt_u, hdiff_u, hent_u⟩, hmk⟩
  · intro _ _ _ hL1
    exact head_wp_jump rfl rfl <| hL1 sz_bv.toNat (0#32, 0#32, 0xFFFFFFFF#32, 0#32, ()) mp
      ⟨vs.work_stk2, rfl, eg_collect_init hws2l, by
        rwa [show vs.set .work_stk2 vs.work_stk2 = vs by cases vs; rfl]⟩

/-! ## 4. Full Pass-1 Loop (`eg_pass1_wp`) -/

@[expose] public noncomputable def egPass1NarrowV2Expr {V : Ty → Type} {L : List Ty → Type}
    (hp g_cap tick_lim gl tk1 wn : V i64) (usz mx mn : V i32)
    (Jw : L [i64, i64, i64]) : Expr V L [i64] :=
  egL2 (.sub i32) (.var usz) (.imm (1 : BitVec 32)) fun arity =>
  .group (sig := [[i64, i64]]) (fun (_Jn, ()) => .cons (fun (gl', (tk'', ())) =>
    .jump Jw (.var gl', (.var tk'', (.var wn, ())))) .nil) fun (Jn, ()) =>
  egCmp32 .ugt (.var mn) (.imm (0 : BitVec 32)) fun cmn => .jnz (.var cmn) (
    egCmp32 .uge (.var mx) (.var arity) fun cmx => .jnz (.var cmx) (
      egCallExtAndHdrExpr hp tk1 gl g_cap tick_lim usz fun (ret, (rsz', ())) =>
      .jump Jn (.var ret, (.var rsz', ())))
    (.jump Jn (.var gl, (.var tk1, ()))))
  (.jump Jn (.var gl, (.var tk1, ())))

private theorem eg_pass1_narrow_v2_wp {Γ : Env}
    (hExtAnd : Γ.Has "kissat_congruence_extract_and_clause" congExtractAndClauseSpec)
    {F0 : CNF Nat} {F_cur : List (List Nat)} {h : FullHdr} {vs : ArrVals}
    {hp rsz g_start g_cap tick_lim ht_sz gl1 tk1 wn : BitVec 64} {usz mx mn : BitVec 32}
    {R : Mem 64 → Prop} {mp : Mem 64} {Q : Post [i64]} {X : XPost} {Jw : Cont [i64, i64, i64]}
    (inv : EgInv F0 F_cur h vs) (hu3 : 3 ≤ usz.toNat) (hu65 : usz.toNat ≤ 65)
    (hucv : usz.toNat ≤ h.cur_vars.toNat)
    (hdone : egCollectDone F_cur h.cur_vars.toNat usz vs.work_stk2)
    (hgl_lo : g_start.toNat ≤ gl1.toNat) (hgl_hi : gl1.toNat ≤ g_cap.toNat)
    (hgcap : g_cap.toNat ≤ h.scratch_cap.toNat)
    (hht : CongClHtInv h vs g_cap.toNat ht_sz.toNat)
    (hseq : CongGateSeqOk 64 F_cur h.cur_vars.toNat vs.scratch_buf gl1.toNat 0)
    (hm : (Eq ((h.set_res_sz rsz).At hp) ⋆ ArrSet h congExtractGatesArrs vs ⋆ R) mp)
    (hJw : ∀ gl'' tk'' rsz'' vs'' m'',
      EgInv F0 F_cur h vs'' →
      vs''.arena = vs.arena → vs''.values = vs.values →
      vs''.watch_vec = vs.watch_vec → vs''.watch_stk = vs.watch_stk →
      vs''.red_refs = vs.red_refs →
      g_start.toNat ≤ gl''.toNat → gl''.toNat ≤ g_cap.toNat →
      CongClHtInv h vs'' g_cap.toNat ht_sz.toNat →
      CongGateSeqOk 64 F_cur h.cur_vars.toNat vs''.scratch_buf gl''.toNat 0 →
      (Eq ((h.set_res_sz rsz'').At hp) ⋆ ArrSet h congExtractGatesArrs vs'' ⋆ R) m'' →
      Jw (gl'', (tk'', (wn, ()))) m'') :
    wp Γ Q X (egPass1NarrowV2Expr hp g_cap tick_lim gl1 tk1 wn usz mx mn Jw) mp := by
  obtain ⟨_, _, hlt_u, hdiff_u, hent_u⟩ := hdone
  refine head_wp_sub rfl rfl <| wp_join_group (ts := [i64, i64])
    (fun q mg => ∃ vs' : ArrVals, ∃ rsz' : BitVec 64,
      EgInv F0 F_cur h vs' ∧ vs'.arena = vs.arena ∧ vs'.values = vs.values ∧
      vs'.watch_vec = vs.watch_vec ∧ vs'.watch_stk = vs.watch_stk ∧ vs'.red_refs = vs.red_refs ∧
      g_start.toNat ≤ q.1.toNat ∧ q.1.toNat ≤ g_cap.toNat ∧
      CongClHtInv h vs' g_cap.toNat ht_sz.toNat ∧
      CongGateSeqOk 64 F_cur h.cur_vars.toNat vs'.scratch_buf q.1.toNat 0 ∧
      (Eq ((h.set_res_sz rsz').At hp) ⋆ ArrSet h congExtractGatesArrs vs' ⋆ R) mg)
    (fun _ ⟨gl', tk'', ⟨⟩⟩ mg ⟨vs', rsz', inv', ha', hv', hwv', hws', hrr', hlo', hhi', hht',
        hseq', hmg⟩ => by
      rw [Blocks.get_here]
      exact head_wp_jump rfl rfl <|
        hJw gl' tk'' rsz' vs' mg inv' ha' hv' hwv' hws' hrr' hlo' hhi' hht' hseq' hmg)
    fun Jn hJn => ?_
  have hjn_same : wp Γ Q X (.jump Jn (.var gl1, (.var tk1, ()))) mp :=
    head_wp_jump rfl rfl (hJn (gl1, (tk1, ())) mp
      ⟨vs, rsz, inv, rfl, rfl, rfl, rfl, rfl, hgl_lo, hgl_hi, hht, hseq, hm⟩)
  refine eg_c32_ugt rfl rfl (fun _ => eg_c32_uge rfl rfl (fun _ => ?_) fun _ => hjn_same)
    fun _ => hjn_same
  have hdiff_lit : ∀ j < usz.toNat, ∀ j2 < usz.toNat, j ≠ j2 →
      (vs.work_stk2[j]?.getD 0#32).toNat ≠ (vs.work_stk2[j2]?.getD 0#32).toNat :=
    fun j hj j2 hj2 hne heq => hdiff_u j hj j2 hj2 hne (congrArg (· / 2) heq)
  exact eg_call_extAnd_hdr_wp hExtAnd (maxA := 64) (by decide) inv hu3 (Nat.sub_le_of_le_add hu65)
    hucv hgl_hi hgcap hseq hlt_u hdiff_lit hent_u hm
    fun ret rsz' vs' m' inv' ha' hv' hwv' hws' _ _ hrr' hlo hhi _ hpost hseq' hm' =>
      head_wp_jump rfl rfl <| hJn (ret, (rsz', ())) m' ⟨vs', rsz', inv', ha', hv', hwv', hws',
        hrr', Nat.le_trans hgl_lo hlo, hhi, eg_clht_congr hht ha' hpost, hseq', hm'⟩

@[expose] public noncomputable def egPass1Expr {V : Ty → Type} {L : List Ty → Type}
    (hp g_start g_cap tick_lim ar nbc base rr vals cv rcap tk0 : V i64)
    (k : Tup V [i64, i64, i64] → Expr V L [i64]) : Expr V L [i64] :=
  .group (sig := [[i64, i64, i64, i64]]) (fun (L1, ()) => .cons (fun (p, (gl, (tk, (wn, ())))) =>
    .group (sig := [[]]) (fun (_J1ex, ()) =>
      .cons (fun () => k (gl, (tk, (wn, ())))) .nil) fun (J1ex, ()) =>
    egL2 (.add i64) (.var hp) (.imm (48 : BitVec 64)) fun pal =>
    .load i64 (.var pal) fun alen =>
    egCmp64 .ult (.var p) (.var alen) fun cp => .jnz (.var cp) (
      egL2 (.add i64) (.var gl) (.imm (4 : BitVec 64)) fun g4 =>
      egCmp64 .ule (.var g4) (.var g_cap) fun cg => .jnz (.var cg) (
        egCmp64 .ult (.var tk) (.var tick_lim) fun ct => .jnz (.var ct) (
          egLd32Idx ar p fun hdr =>
          egL2 (.add i64) (.var p) (.imm (2 : BitVec 64)) fun p2 =>
          egLd32Idx ar p2 fun sz =>
          egL1 (.trunc 64 32) (.var p) fun p32 =>
          .call (as := [i64, i32]) (bs := [i32]) "kissat_arena_next" (.var hp, (.var p32, ()))
            fun (np32, ()) =>
          egL1 (.zext 32 64) (.var np32) fun np =>
          egL2 (.add i64) (.var tk) (.imm (1 : BitVec 64)) fun tk1 =>
          .group (sig := [[i64, i64, i64]]) (fun (_J1s, ()) =>
            .cons (fun (gl', (tk', (wn', ()))) =>
              .jump L1 (.var np, (.var gl', (.var tk', (.var wn', ()))))) .nil) fun (J1s, ()) =>
          egL2 (.or i32) (.imm (524288 : BitVec 32)) (.imm (4194304 : BitVec 32)) fun hm =>
          egL2 (.and i32) (.var hdr) (.var hm) fun hmv =>
          egCmp32 .eq (.var hmv) (.imm (0 : BitVec 32)) fun ch => .jnz (.var ch) (
            egCmp32 .uge (.var sz) (.imm (3 : BitVec 32)) fun cs => .jnz (.var cs) (
              egPass1CollectExpr ar base nbc vals cv p sz
                fun (usz, (mx, (mn, (sat, (_kk, ()))))) =>
              .group (sig := [[i64, i64, i64]]) (fun (_Jw, ()) =>
                .cons (fun (gl', (tk', (wn', ()))) =>
                  .jump J1s (.var gl', (.var tk', (.var wn', ())))) .nil) fun (Jw, ()) =>
              .group (sig := [[]]) (fun (_Jelse, ()) => .cons (fun () =>
                .group (sig := [[i64]]) (fun (_Jwn, ()) => .cons (fun (wn', ()) =>
                  .jump Jw (.var gl, (.var tk1, (.var wn', ())))) .nil) fun (Jwn, ()) =>
                .jnz (.var sat) (.jump Jwn (.var wn, ())) (
                  egCmp32 .uge (.var usz) (.imm (66 : BitVec 32)) fun u66 => .jnz (.var u66) (
                    egCmp32 .ule (.var usz) (.imm (1000001 : BitVec 32)) fun umx =>
                    .jnz (.var umx) (
                      egL1 (.zext 32 64) (.var usz) fun u64 =>
                      egCmp64 .ule (.var u64) (.var cv) fun ucv => .jnz (.var ucv) (
                        egL2 (.sub i32) (.var usz) (.imm (1 : BitVec 32)) fun arity =>
                        .group (sig := [[i64]]) (fun (_Jwn2, ()) => .cons (fun (wn', ()) =>
                          .jump Jwn (.var wn', ())) .nil) fun (Jwn2, ()) =>
                        egCmp32 .ugt (.var mn) (.imm (0 : BitVec 32)) fun cmn => .jnz (.var cmn) (
                          egCmp32 .uge (.var mx) (.var arity) fun cmx => .jnz (.var cmx) (
                            egCmp64 .ult (.var wn) (.var rcap) fun cwn => .jnz (.var cwn) (
                              egRrSetExpr rr wn p (
                              egL2 (.add i64) (.var wn) (.imm (1 : BitVec 64)) fun wn1 =>
                              .jump Jwn2 (.var wn1, ())))
                            (.jump Jwn2 (.var wn, ())))
                          (.jump Jwn2 (.var wn, ())))
                        (.jump Jwn2 (.var wn, ())))
                      (.jump Jwn (.var wn, ())))
                    (.jump Jwn (.var wn, ())))
                  (.jump Jwn (.var wn, ())))) .nil) fun (Jelse, ()) =>
              .jnz (.var sat) (.jump Jelse ()) (
                egCmp32 .uge (.var usz) (.imm (3 : BitVec 32)) fun u3 => .jnz (.var u3) (
                  egCmp32 .ule (.var usz) (.imm (65 : BitVec 32)) fun u65 => .jnz (.var u65) (
                    egL1 (.zext 32 64) (.var usz) fun u64 =>
                    egCmp64 .ule (.var u64) (.var cv) fun ucv => .jnz (.var ucv) (
                      egPass1NarrowV2Expr hp g_cap tick_lim gl tk1 wn usz mx mn Jw)
                    (.jump Jelse ()))
                  (.jump Jelse ()))
                (.jump Jelse ())))
            (.jump J1s (.var gl, (.var tk1, (.var wn, ())))))
          (.jump J1s (.var gl, (.var tk1, (.var wn, ())))))
        (.jump J1ex ()))
      (.jump J1ex ()))
    (.jump J1ex ())) .nil) fun (L1, ()) =>
  .jump L1 (.imm (0 : BitVec 64), (.var g_start, (.var tk0, (.imm (0 : BitVec 64), ()))))

public theorem eg_pass1_wp {Γ : Env}
    (hNext : Γ.Has "kissat_arena_next" arenaNextSpec)
    (hExtAnd : Γ.Has "kissat_congruence_extract_and_clause" congExtractAndClauseSpec)
    {F0 : CNF Nat} {F_cur : List (List Nat)} {h : FullHdr} {vs1 vs0 : ArrVals}
    {hp rsz g_start g_cap tick_lim ht_sz tk0 : BitVec 64}
    {R : Mem 64 → Prop} {mp : Mem 64} {Q : Post [i64]} {X : XPost}
    {k : Tup Val [i64, i64, i64] → Expr Val Cont [i64]}
    (inv0 : EgInv F0 F_cur h vs0)
    (ha0 : vs0.arena = vs1.arena) (hv0 : vs0.values = vs1.values)
    (hwv0 : vs0.watch_vec = vs1.watch_vec) (hws0 : vs0.watch_stk = vs1.watch_stk)
    (hgs : g_start.toNat ≤ g_cap.toNat) (hgcap : g_cap.toNat ≤ h.scratch_cap.toNat)
    (hht0 : CongClHtInv h vs0 g_cap.toNat ht_sz.toNat)
    (hseq0 : CongGateSeqOk 64 F_cur h.cur_vars.toNat vs0.scratch_buf g_start.toNat 0)
    (hm0 : (Eq ((h.set_res_sz rsz).At hp) ⋆ ArrSet h congExtractGatesArrs vs0 ⋆ R) mp)
    (hk : ∀ gl1 tk1 wn rsz1 vs' m',
      EgInv F0 F_cur h vs' →
      vs'.arena = vs1.arena → vs'.values = vs1.values →
      vs'.watch_vec = vs1.watch_vec → vs'.watch_stk = vs1.watch_stk →
      g_start.toNat ≤ gl1.toNat → gl1.toNat ≤ g_cap.toNat → wn.toNat ≤ h.red_cap.toNat →
      (∀ idx < wn.toNat,
        (vs'.red_refs[idx]?.getD 0#32).toNat ∈ arenaClauseRefs vs1.arena h.arena_len.toNat) →
      CongClHtInv h vs' g_cap.toNat ht_sz.toNat →
      CongGateSeqOk 64 F_cur h.cur_vars.toNat vs'.scratch_buf gl1.toNat 0 →
      (Eq ((h.set_res_sz rsz1).At hp) ⋆ ArrSet h congExtractGatesArrs vs' ⋆ R) m' →
      wp Γ Q X (k (gl1, (tk1, (wn, ())))) m') :
    wp Γ Q X (egPass1Expr hp g_start g_cap tick_lim h.arena h.work_stk1 h.work_stk2
      h.red_refs h.values h.cur_vars h.red_cap tk0 k) mp := by
  have h0_mem : 0 = h.arena_len.toNat ∨ 0 ∈ arenaClauseRefs vs1.arena h.arena_len.toNat := by
    rw [← ha0]; exact eg_arena0_mem inv0.arena_inv
  refine wp_while_state (α := BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64)
    (fun s => (s.1, s.2.1, s.2.2.1, s.2.2.2, ())) (fun s => h.arena_len.toNat - s.1.toNat)
    (fun s mp1 => ∃ rsz1 : BitVec 64,
      egPass1Inv hp F0 F_cur h vs1 g_start g_cap ht_sz R s.1 s.2.1 s.2.2.2 rsz1 mp1)
    (fun _ hJ1 => head_wp_jump rfl rfl <| hJ1 (0#64, g_start, tk0, 0#64) mp
      ⟨rsz, vs0, inv0, ha0, hv0, hwv0, hws0, Nat.zero_le _, h0_mem, Nat.le_refl _, hgs,
        Nat.zero_le _, fun _ h => absurd h (Nat.not_lt_zero _), hht0, hseq0, hm0⟩) ?_
  rintro _ ⟨p1, gl1, tk1, wn⟩ mp1
    ⟨rsz1, vp, invp, hap, hvp, hwvp, hwsp, hp1_le, hp1_mem, hgl1_lo, hgl1_hi, hwn_le, hrr_p,
      hht_p, hseq_p, hmp1⟩ ih1
  rw [Blocks.get_here]
  have hac := invp.bounds.arena_cap_lt; have hale := invp.bounds.arena_len_le
  have hrc := invp.caps.red_cap_lt
  have harl : vp.arena.length = h.arena_cap.toNat := invp.arr_lens .arena (by decide)
  refine wp_join0 (fun m => m = mp1)
    (fun _ m hm => by
      rw [hm, Blocks.get_here]
      exact hk gl1 tk1 wn rsz1 vp mp1 invp hap hvp hwvp hwsp hgl1_lo hgl1_hi hwn_le hrr_p
        hht_p hseq_p hmp1) fun J1ex hJ1ex => ?_
  have hex : wp Γ Q X (.jump J1ex ()) mp1 := head_wp_jump rfl rfl (hJ1ex mp1 rfl)
  refine eg_ld_hdr (val := h.arena_len) (by decide) (FullHdr.slice_arena_len (h.set_res_sz rsz1))
      hmp1 <|
    eg_c64_ult rfl rfl (fun hp1_lt => head_wp_add rfl rfl <|
      eg_c64_ule rfl rfl (fun _ => eg_c64_ult rfl rfl (fun _ => ?_) fun _ => hex) fun _ => hex)
      fun _ => hex
  have hp1_ref_s1 := hp1_mem.resolve_left (Nat.ne_of_lt hp1_lt)
  have hp1_ref : p1.toNat ∈ arenaClauseRefs vp.arena h.arena_len.toNat := by rwa [hap]
  have hp1_wf := invp.arena_inv.refs_wf p1.toNat hp1_ref
  have hp1_arr : p1.toNat < vp.arena.length := harl.symm ▸ Nat.lt_of_lt_of_le hp1_lt hale
  have hp12_lt : p1.toNat + 2 < h.arena_len.toNat :=
    Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by decide : 2 < 3) p1.toNat) hp1_wf.1
  have hp12_n : (p1 + 2#64).toNat = p1.toNat + 2 :=
    eg_add64_2 (Nat.lt_trans (Nat.lt_of_lt_of_le hp12_lt hale) (Nat.lt_trans hac (by decide)))
  have hp12_arr : (p1 + 2#64).toNat < vp.arena.length :=
    hp12_n.symm ▸ harl.symm ▸ Nat.lt_of_lt_of_le hp12_lt hale
  obtain ⟨hp1_tr, hnp1_le, hnp1_mem, hp1_np1⟩ := eg_arena_next_ok invp hp1_lt (by rwa [hap])
  let np1 := (BitVec.ofNat 32 (arenaNextOff vp.arena h.arena_len.toNat
    (p1.setWidth 32).toNat)).setWidth 64
  have hnp1_mem' : np1.toNat = h.arena_len.toNat ∨
      np1.toNat ∈ arenaClauseRefs vs1.arena h.arena_len.toNat := by rw [← hap]; exact hnp1_mem
  refine eg_wp_ld32Idx rfl (eg_ld_arena hmp1 hp1_arr) <| head_wp_add rfl rfl <|
    eg_wp_ld32Idx rfl (eg_ld_arena hmp1 hp12_arr) <| head_wp_trunc (va := p1) rfl (by decide) <|
    eg_call_arenaNext hNext invp hmp1 <| head_wp_zext rfl (by decide) <| head_wp_add rfl rfl ?_
  refine wp_join_group (ts := [i64, i64, i64])
    (fun q mj => ∃ rszj : BitVec 64,
      egPass1Inv hp F0 F_cur h vs1 g_start g_cap ht_sz R np1 q.1 q.2.2.1 rszj mj)
    (fun _ ⟨gl', tk', wn', ⟨⟩⟩ mj ⟨rszj, hinvj⟩ => by
      rw [Blocks.get_here]
      exact head_wp_jump rfl rfl <| ih1 (np1, gl', tk', wn') mj
        (Nat.sub_lt_sub_left hp1_lt hp1_np1) ⟨rszj, hinvj⟩) fun J1s hJ1s => ?_
  have hj1s_same : wp Γ Q X (.jump J1s (.var gl1, (.var (tk1 + 1#64), (.var wn, ())))) mp1 :=
    head_wp_jump rfl rfl <| hJ1s (gl1, (tk1 + 1#64, (wn, ()))) mp1
      ⟨rsz1, vp, invp, hap, hvp, hwvp, hwsp, hnp1_le, hnp1_mem', hgl1_lo, hgl1_hi,
        hwn_le, hrr_p, hht_p, hseq_p, hmp1⟩
  refine head_wp_or (va := 524288#32) (vb := 4194304#32) rfl rfl <|
    head_wp_and (va := vp.arena[p1.toNat]'hp1_arr) (vb := 524288#32 ||| 4194304#32) rfl rfl <|
    eg_c32_eq (va := vp.arena[p1.toNat]'hp1_arr &&& 0x00480000#32) (vb := 0#32) rfl rfl
      (fun hng_s => eg_c32_uge rfl rfl (fun _ => ?_) fun _ => hj1s_same) fun _ => hj1s_same
  obtain ⟨hng, hsz_eq, hbd_sz⟩ := eg_clause_hdr_ok invp hp1_ref hp1_arr hp12_n hp12_arr hng_s
  refine eg_pass1_collect_wp invp hp1_ref hng hsz_eq hbd_sz hmp1
    fun usz mx mn sat _kk ws2 m_b hws2_l hnsat hmb => ?_
  let vsb := vp.set .work_stk2 ws2
  have hinvb : EgInv F0 F_cur h vsb := egInv_with_ws2 invp hws2_l
  have hht_b : CongClHtInv h vsb g_cap.toNat ht_sz.toNat := fun h64 => hht_p h64
  refine wp_join_group (ts := [i64, i64, i64])
    (fun q mj => ∃ rszj : BitVec 64,
      egPass1Inv hp F0 F_cur h vs1 g_start g_cap ht_sz R np1 q.1 q.2.2.1 rszj mj)
    (fun _ ⟨gl', tk', wn', ⟨⟩⟩ mj h => by
      rw [Blocks.get_here]; exact head_wp_jump rfl rfl <| hJ1s (gl', (tk', (wn', ()))) mj h)
    fun Jw hJw => wp_join0 (fun me => me = m_b) ?_ ?_
  · intro _ me hme; rw [hme, Blocks.get_here]
    refine wp_join_group (ts := [i64])
      (fun q mw => ∃ rszw : BitVec 64,
        egPass1Inv hp F0 F_cur h vs1 g_start g_cap ht_sz R np1 gl1 q.1 rszw mw)
      (fun _ ⟨wn', ⟨⟩⟩ mw h => by
        rw [Blocks.get_here]; exact head_wp_jump rfl rfl <| hJw (gl1, (tk1 + 1#64, (wn', ()))) mw h)
      fun Jwn hJwn => ?_
    have hjwn : wp Γ Q X (.jump Jwn (.var wn, ())) m_b := head_wp_jump rfl rfl <|
      hJwn (wn, ()) m_b ⟨rsz1, vsb, hinvb, hap, hvp, hwvp, hwsp, hnp1_le, hnp1_mem', hgl1_lo,
        hgl1_hi, hwn_le, hrr_p, hht_b, hseq_p, hmb⟩
    refine head_wp_jnz (vc := sat) rfl (fun _ => hjwn) fun _ =>
      eg_c32_uge rfl rfl (fun _ => eg_c32_ule rfl rfl (fun _ =>
        head_wp_zext rfl (by decide) <| eg_c64_ule rfl rfl (fun _ => head_wp_sub rfl rfl ?_)
          fun _ => hjwn) fun _ => hjwn) fun _ => hjwn
    refine wp_join_group (ts := [i64])
      (fun q mw => ∃ rszw : BitVec 64,
        egPass1Inv hp F0 F_cur h vs1 g_start g_cap ht_sz R np1 gl1 q.1 rszw mw)
      (fun _ ⟨wn', ⟨⟩⟩ mw h => by
        rw [Blocks.get_here]; exact head_wp_jump rfl rfl <| hJwn (wn', ()) mw h)
      fun Jwn2 hJwn2 => ?_
    have hjwn2 : wp Γ Q X (.jump Jwn2 (.var wn, ())) m_b := head_wp_jump rfl rfl <|
      hJwn2 (wn, ()) m_b ⟨rsz1, vsb, hinvb, hap, hvp, hwvp, hwsp, hnp1_le, hnp1_mem', hgl1_lo,
        hgl1_hi, hwn_le, hrr_p, hht_b, hseq_p, hmb⟩
    refine eg_c32_ugt rfl rfl (fun _ => eg_c32_uge rfl rfl (fun _ =>
      eg_c64_ult rfl rfl (fun hwn_lt => ?_) fun _ => hjwn2) fun _ => hjwn2) fun _ => hjwn2
    refine eg_rr_set_wp hinvb hwn_lt hmb fun rr' m_rr hrr_len hrr_eq hm_rr =>
      head_wp_add rfl rfl <| head_wp_jump rfl rfl ?_
    have hwn1 : (wn + 1#64).toNat = wn.toNat + 1 :=
      eg_bv64_add1_lt (Nat.lt_of_le_of_lt hwn_lt (Nat.lt_trans hrc (by decide)))
    have hrrl_b : vsb.red_refs.length = h.red_cap.toNat := hinvb.arr_lens .red_refs (by decide)
    exact hJwn2 (wn + 1#64, ()) m_rr ⟨rsz1, vsb.set .red_refs rr', egInv_with_rr hinvb hrr_len,
      hap, hvp, hwvp, hwsp, hnp1_le, hnp1_mem', hgl1_lo, hgl1_hi, hwn1.symm ▸ hwn_lt,
      by rw [hwn1, hrr_eq]; exact eg_rr_push_ok (hrrl_b.symm ▸ hwn_lt) hp1_tr hp1_ref_s1 hrr_p,
      fun h64 => hht_b h64, hseq_p, hm_rr⟩
  · intro Jelse hJelse
    have helse : wp Γ Q X (.jump Jelse ()) m_b := head_wp_jump rfl rfl (hJelse m_b rfl)
    refine head_wp_jnz (vc := sat) rfl (fun _ => helse) fun hsat_f =>
      eg_c32_uge rfl rfl (fun hu3 => eg_c32_ule rfl rfl (fun hu65 =>
        head_wp_zext (va := usz) rfl (by decide) <|
        eg_c64_ule rfl rfl (fun hucv0 => ?_) fun _ => helse) fun _ => helse) fun _ => helse
    have hucv : usz.toNat ≤ h.cur_vars.toNat := Common.bv32_setWidth64_toNat usz ▸ hucv0
    obtain ⟨_, _, hlt_u, hdiff_u, hent_u⟩ := hnsat hsat_f
    exact eg_pass1_narrow_v2_wp hExtAnd hinvb hu3 hu65 hucv
      ⟨Nat.le_trans hu65 (by decide), hucv, hlt_u, hdiff_u, hent_u⟩
      hgl1_lo hgl1_hi hgcap hht_b hseq_p hmb
      fun gl'' tk'' rsz'' vs'' m'' inv'' ha'' hv'' hwv'' hws'' hrr'' hlo'' hhi'' hht'' hseq''
        hm'' => hJw (gl'', (tk'', (wn, ()))) m'' ⟨rsz'', vs'', inv'', ha''.trans hap,
          hv''.trans hvp, hwv''.trans hwvp, hws''.trans hwsp, hnp1_le, hnp1_mem', hlo'', hhi'',
          hwn_le, fun idx hidx => by rw [hrr'']; exact hrr_p idx hidx, hht'', hseq'', hm''⟩

end LeanQbe.T.Examples.Kissat.Proofs.Congruence
