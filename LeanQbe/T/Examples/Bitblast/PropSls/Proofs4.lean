/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Bitblast.PropSls.Proofs3
public import LeanQbe.T.Logic.CanonicalEnv
public import LeanQbe.T.ModuleLink
import LeanQbe.T.Logic.FrameCalc.HeadRules
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Logic.MemLemmas

/-!
# `Bitblast.PropSls.Proofs4`: Verified `bvp1_eval_model_bytes`, Paradigm-C `bvprop_solve_bytes`,
`bvpropHostModule_ok`, & Closed Linked `bvpropLinked_moduleOk`

Proves (`<= std3`, `0` `sorry`):
1. `bvp1_eval_model_bytes_wp`: returning `10#64` certifies
   `∃ prog env, BVProg.parse progBs = some prog ∧ prog.eval env = true`.
2. `bvprop_solve_bytes_wp`: Paradigm-C Wasm-SFI soundness assuming ONLY
   `HostGuestLink.wasmI32x3GuestSpec` for `bvprop_wasm_solve`.
3. `bvpropHostModule_ok`: full `ModuleOk bvpropHostEnv bvpropHostModule` (`<= std3`).
4. `bvprop_wasm_guest_moduleOk`, `bvpropLinked_moduleOk`, `validBvpropLinked_moduleOk`, &
   `hostileBvpropLinked_moduleOk`: closed guest+host `ModuleOk`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Bitblast.PropSls

open Std Std.ExtHashMap Std.Tactic.BVDecide LeanQbe.T LeanQbe.T.LinkScc LeanQbe.T.Wasm
open LeanQbe.T.Wasm.HostGuestLink LeanQbe.T.Wasm.GuestLinkKit FC.Head
open LeanQbe.T.Examples.Bitblast.Ref LeanQbe.T.Examples.Bitblast.Ref.BVProg
open LeanQbe.T.Examples.Bitblast.Spec LeanQbe.T.Examples.Bitblast.Spec.Validate
open LeanQbe.T.Examples.Bitblast.Proofs.Lib LeanQbe.T.Examples.Bitblast.Proofs.Validate
open LeanQbe.T.Examples.Bitblast.Src LeanQbe.T.Examples.Bitblast.Rewrite
open LeanQbe.T.Examples.Bitblast.PropSls.Host

/-! ## 1. Pure `Nat`, `BitVec`, `Sep`, & Step Micro-Kit -/

private theorem p4_zext (x : BitVec 32) : (x.setWidth 64).toNat = x.toNat := by
  rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans x.isLt (by decide))]
private theorem p4_ult_t {w : Nat} {a b : BitVec w} (h : a.ult b = true) : a.toNat < b.toNat := by
  simpa only [BitVec.ult, decide_eq_true_eq] using h
private theorem p4_ult_f {w : Nat} {a b : BitVec w} (h : a.ult b = false) : b.toNat ≤ a.toNat :=
  Nat.le_of_not_lt (by simpa only [BitVec.ult, decide_eq_false_iff_not] using h)
private theorem p4_add1_32 {k : BitVec 32} {n : Nat} (hlt : k.toNat < n) (hn : n < 2 ^ 32) :
    (k + 1#32).toNat = k.toNat + 1 := by
  rw [BitVec.toNat_add, show (1#32 : BitVec 32).toNat = 1 from rfl,
    Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hlt hn)]
private theorem p4_idx64_addr (ptr : BitVec 64) (idx : BitVec 32) :
    ptr + idx.setWidth 64 * 8#64 = ptr + BitVec.ofNat 64 (i64.bytes * idx.toNat) := by
  congr 1; apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_mul, p4_zext, show (8#64 : BitVec 64).toNat = 8 from rfl, Nat.mul_comm,
    BitVec.toNat_ofNat]; rfl
private theorem p4_tot_work {w p a b : Nat} (hp : p ≤ w) (hneed : a + b ≤ w - p) :
    p + a + b + (w - p - a - b) = w ∧ p + a + b ≤ w := by
  have h1 : p + (a + b) ≤ w := Nat.add_le_of_le_sub' hp hneed
  rw [← Nat.add_assoc] at h1
  exact ⟨by rw [Nat.sub_sub, Nat.sub_sub, ← Nat.add_assoc, Nat.add_sub_of_le h1], h1⟩
private theorem p4_sep_pull4_1 (A B C D : Mem 64 → Prop) : (A ⋆ B ⋆ C ⋆ D) = (A ⋆ (B ⋆ C ⋆ D)) := by
  simp only [sep_assoc]
private theorem p4_sep_pull4_3 (A B C D : Mem 64 → Prop) : (A ⋆ B ⋆ C ⋆ D) = (C ⋆ (A ⋆ B ⋆ D)) := by
  rw [sep_comm (A ⋆ B) C, sep_assoc]
private theorem p4_sep_r4_pull1 (A B C D E : Mem 64 → Prop) :
    (A ⋆ (B ⋆ C ⋆ D ⋆ E)) = (B ⋆ (A ⋆ C ⋆ D ⋆ E)) := by
  simp only [sep_assoc]; rw [sep_comm_l A B]
private theorem p4_sep_r4_pull2 (A B C D E : Mem 64 → Prop) :
    (A ⋆ (B ⋆ C ⋆ D ⋆ E)) = (C ⋆ (A ⋆ B ⋆ D ⋆ E)) := by
  simp only [sep_assoc]; rw [sep_comm_l B C, sep_comm_l A C]
private theorem p4_sep_l4_pull2 (A B C D E : Mem 64 → Prop) :
    (A ⋆ B ⋆ C ⋆ D ⋆ E) = (B ⋆ (A ⋆ C ⋆ D ⋆ E)) := by
  simp only [sep_assoc]; rw [sep_comm_l A B]
private theorem p4_sep_l4_pull3 (A B C D E : Mem 64 → Prop) :
    (A ⋆ B ⋆ C ⋆ D ⋆ E) = (C ⋆ (A ⋆ B ⋆ D ⋆ E)) := by
  simp only [sep_assoc]; rw [sep_comm_l B C, sep_comm_l A C]
private theorem p4_sep_pack_work (P M V1 V2 R1 R2 F : Mem 64 → Prop) :
    (V2 ⋆ (V1 ⋆ R1 ⋆ R2 ⋆ (P ⋆ M ⋆ F))) = (P ⋆ M ⋆ V1 ⋆ (V2 ⋆ R1 ⋆ R2 ⋆ F)) := by
  simp only [sep_assoc]
  rw [sep_comm_l R2 P, sep_comm_l R1 P, sep_comm_l V1 P, sep_comm_l V2 P,
    sep_comm_l R2 M, sep_comm_l R1 M, sep_comm_l V1 M, sep_comm_l V2 M, sep_comm_l V2 V1]
private theorem p4_sep_split_eval (P M V1 V2 R1 R2 F : Mem 64 → Prop) :
    (P ⋆ M ⋆ V1 ⋆ (V2 ⋆ R1 ⋆ R2 ⋆ F)) = (P ⋆ M ⋆ V1 ⋆ V2 ⋆ R1 ⋆ R2 ⋆ F) := by
  simp only [sep_assoc]
private theorem p4_sep_repack_v1 (P M V1 V2 R1 R2 F : Mem 64 → Prop) :
    (P ⋆ M ⋆ V1 ⋆ V2 ⋆ R1 ⋆ R2 ⋆ F) = (V1 ⋆ (V2 ⋆ R1 ⋆ R2 ⋆ (P ⋆ M ⋆ F))) := by
  simp only [sep_assoc]
  rw [sep_comm_l M V1, sep_comm_l P V1, sep_comm_l M V2, sep_comm_l P V2,
    sep_comm_l M R1, sep_comm_l P R1, sep_comm_l M R2, sep_comm_l P R2]
private theorem p4_sep_repack_4 (R2 R1 R0 R3 F : Mem 64 → Prop) :
    (R2 ⋆ (R1 ⋆ R0 ⋆ R3 ⋆ F)) = (R0 ⋆ R1 ⋆ R2 ⋆ R3 ⋆ F) := by
  simp only [sep_assoc]; rw [sep_comm_l R1 R0, sep_comm_l R2 R0, sep_comm_l R2 R1]
private theorem p4_sep_node_focus (P M V1 V2 R1 R2 F : Mem 64 → Prop) :
    (P ⋆ M ⋆ V1 ⋆ V2 ⋆ R1 ⋆ R2 ⋆ F) = (P ⋆ V1 ⋆ V2 ⋆ (M ⋆ R1 ⋆ R2 ⋆ F)) := by
  simp only [sep_assoc]; rw [sep_comm_l M V1, sep_comm_l M V2]
private theorem p4_sep_vals_focus (P M V1 V2 R1 R2 F : Mem 64 → Prop) :
    (P ⋆ M ⋆ V1 ⋆ V2 ⋆ R1 ⋆ R2 ⋆ F) = (V2 ⋆ (P ⋆ M ⋆ V1 ⋆ R1 ⋆ R2 ⋆ F)) := by
  simp only [sep_assoc]; rw [sep_comm_l V1 V2, sep_comm_l M V2, sep_comm_l P V2]
private theorem p4_sep_wasm_copy1 (C0 C1 C2 Reg P W R : Mem 64 → Prop) :
    (C0 ⋆ C1 ⋆ C2 ⋆ Reg ⋆ (P ⋆ W ⋆ R)) = (Reg ⋆ (P ⋆ (C0 ⋆ C1 ⋆ C2 ⋆ W ⋆ R))) := by
  simp only [sep_assoc]
  rw [sep_comm_l C2 Reg, sep_comm_l C1 Reg, sep_comm_l C0 Reg,
    sep_comm_l C2 P, sep_comm_l C1 P, sep_comm_l C0 P]
private theorem p4_sep_wasm_copy2 (B R0 R1 P F : Mem 64 → Prop) :
    (B ⋆ (R0 ⋆ R1 ⋆ (P ⋆ F))) = (B ⋆ P ⋆ (R0 ⋆ R1 ⋆ F)) := by
  simp only [sep_assoc]; rw [sep_comm_l R1 P, sep_comm_l R0 P]
private theorem p4_sep_wasm_eval1 (C0 C1 C2 Reg P W R : Mem 64 → Prop) :
    (C0 ⋆ C1 ⋆ C2 ⋆ Reg ⋆ (P ⋆ W ⋆ R)) = (Reg ⋆ (P ⋆ W ⋆ (C0 ⋆ C1 ⋆ C2 ⋆ R))) := by
  simp only [sep_assoc]
  rw [sep_comm_l C2 Reg, sep_comm_l C1 Reg, sep_comm_l C0 Reg, sep_comm_l C2 P, sep_comm_l C1 P,
    sep_comm_l C0 P, sep_comm_l C2 W, sep_comm_l C1 W, sep_comm_l C0 W]
private theorem p4_sep_wasm_eval2 (B R0 R1 P W F : Mem 64 → Prop) :
    (B ⋆ (R0 ⋆ R1 ⋆ (P ⋆ W ⋆ F))) = (P ⋆ B ⋆ W ⋆ (R0 ⋆ R1 ⋆ F)) := by
  simp only [sep_assoc]
  rw [sep_comm_l R1 P, sep_comm_l R0 P, sep_comm_l B P, sep_comm_l R1 W, sep_comm_l R0 W]
private theorem wp_eq_ret0 {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {n : Nat} {a b : Arg Val (.bits n)} {va vb : BitVec n} {e : Expr Val Cont [i64]}
    (ha : a.val = va) (hb : b.val = vb) (hf : Q (0#64, ()) m) (hk : va ≠ vb → wp Γ Q X e m) :
    wp Γ Q X (.let_ ⟨.cmp .eq (.bits n) .bool rfl, (a, b, ())⟩ fun p =>
      .jnz (.var p.1) (.ret (.imm 0#64, ())) e) m :=
  head_wp_cmp_eq ha hb <| head_wp_jnz (vc := va == vb) rfl (fun _ => head_wp_ret rfl hf)
    fun h => hk (beq_eq_false_iff_ne.mp h)
private theorem wp_ne_ret0 {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {n : Nat} {a b : Arg Val (.bits n)} {va vb : BitVec n} {e : Expr Val Cont [i64]}
    (ha : a.val = va) (hb : b.val = vb) (hf : Q (0#64, ()) m) (hk : va = vb → wp Γ Q X e m) :
    wp Γ Q X (.let_ ⟨.cmp .ne (.bits n) .bool rfl, (a, b, ())⟩ fun p =>
      .jnz (.var p.1) (.ret (.imm 0#64, ())) e) m :=
  head_wp_cmp_ne ha hb <| head_wp_jnz (vc := va != vb) rfl (fun _ => head_wp_ret rfl hf)
    fun h => hk (bne_eq_false_iff_eq.mp h)
private theorem wp_ult_ret0 {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {n : Nat} {a b : Arg Val (.bits n)} {va vb : BitVec n} {e : Expr Val Cont [i64]}
    (ha : a.val = va) (hb : b.val = vb) (hf : Q (0#64, ()) m)
    (hk : vb.toNat ≤ va.toNat → wp Γ Q X e m) :
    wp Γ Q X (.let_ ⟨.cmp .ult (.bits n) .bool rfl, (a, b, ())⟩ fun p =>
      .jnz (.var p.1) (.ret (.imm 0#64, ())) e) m :=
  head_wp_cmp_ult ha hb <| head_wp_jnz (vc := va.ult vb) rfl (fun _ => head_wp_ret rfl hf)
    fun h => hk (p4_ult_f h)
private theorem wp_ugt_ret0 {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {n : Nat} {a b : Arg Val (.bits n)} {va vb : BitVec n} {e : Expr Val Cont [i64]}
    (ha : a.val = va) (hb : b.val = vb) (hf : Q (0#64, ()) m)
    (hk : va.toNat ≤ vb.toNat → wp Γ Q X e m) :
    wp Γ Q X (.let_ ⟨.cmp .ugt (.bits n) .bool rfl, (a, b, ())⟩ fun p =>
      .jnz (.var p.1) (.ret (.imm 0#64, ())) e) m :=
  head_wp_cmp_ugt ha hb <| head_wp_jnz (vc := vb.ult va) rfl (fun _ => head_wp_ret rfl hf)
    fun h => hk (p4_ult_f h)
private theorem wp_ev_rd32_at {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {hint : InlineHint}
    (hRd : Γ.Has "ev_rd32" evRd32Spec) {pArg idx : Arg Val i64} {vp vidx : BitVec 64} {off : Nat}
    {bs : List UInt8} {R : Mem 64 → Prop} {m : Mem 64} {k : Tup Val [i32] → Expr Val Cont rs}
    (hp : pArg.val = vp) (hi : idx.val = vidx) (hm : (bytes vp bs ⋆ R) m) (hoff : vidx.toNat = off)
    (hfit : 4 * off + 4 ≤ bs.length) (hlen : bs.length < 2 ^ 40)
    (hk : wp Γ Q X (k (BitVec.ofNat 32 (u32At bs off), ())) m) :
    wp Γ Q X (.call "ev_rd32" (as := [i64, i64]) (bs := [i32]) (hint := hint) (pArg, idx, ()) k)
      m := by
  subst hp hi; exact wp_call_of_spec _ _ (hRd (pArg.val, idx.val, ()) m _ X
    ⟨bs, R, hm, by rwa [hoff], Nat.lt_trans hlen (by decide), by rwa [hoff]⟩)
private theorem wp_join_ret {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {body : Tup Cont [[i64]] → Expr Val Cont [i64]}
    (h : ∀ J : Cont [i64], (∀ r m', Q (r, ()) m' → J (r, ()) m') → wp Γ Q X (body (J, ())) m) :
    wp Γ Q X (.group (fun _ => .cons (fun p : Tup Val [i64] => .ret (.var p.1, ())) .nil) body)
      m :=
  wp_join_state (ts := [i64]) (fun r : BitVec 64 => (r, ())) (fun r m' => Q (r, ()) m')
    (fun _ _ _ hq => by rw [Blocks.get_here]; exact head_wp_ret rfl hq) h

/-! ## 2. WP Proof for `bvp1_eval_model_bytes` -/

private theorem eval_need_le {nv nn workLen : Nat} {workCap padBv : BitVec 64}
    (hnv : nv < 2 ^ 32) (hnn : nn < 2 ^ 32) (hwcap : workCap.toNat = workLen)
    (hpad_le : padBv.toNat ≤ workLen)
    (hc : (((BitVec.ofNat 32 nv).setWidth 64 + (BitVec.ofNat 32 nn).setWidth 64)
      <<< (3 : Nat)).toNat ≤ (workCap - padBv).toNat) :
    8 * nv + 8 * nn ≤ workLen - padBv.toNat := by
  have hsum_lt : nv + nn < 2 ^ 33 := by
    rw [show (2 ^ 33 : Nat) = 2 ^ 32 + 2 ^ 32 by decide]; exact Nat.add_lt_add hnv hnn
  have hmul_lt : 8 * (nv + nn) < 2 ^ 64 :=
    Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left hsum_lt (by decide)) (by decide)
  have hsum : ((BitVec.ofNat 32 nv).setWidth 64 + (BitVec.ofNat 32 nn).setWidth 64).toNat =
      nv + nn := by
    rw [BitVec.toNat_add, p4_zext, p4_zext, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt hnv, Nat.mod_eq_of_lt hnn,
      Nat.mod_eq_of_lt (Nat.lt_trans hsum_lt (by decide))]
  have hneed : (((BitVec.ofNat 32 nv).setWidth 64 + (BitVec.ofNat 32 nn).setWidth 64)
      <<< (3 : Nat)).toNat = 8 * nv + 8 * nn := by
    rw [BitVec.toNat_shiftLeft, hsum, Nat.shiftLeft_eq, show 2 ^ 3 = 8 from rfl, Nat.mul_comm,
      Nat.mod_eq_of_lt hmul_lt, Nat.mul_add]
  have hav : (workCap - padBv).toNat = workLen - padBv.toNat := by
    rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (hwcap.symm ▸ hpad_le)), hwcap]
  rwa [hneed, hav] at hc

private theorem eval_valsPtr_eq (workPtr padBv : BitVec 64) {nv : Nat}
    (hnv : nv < 2 ^ 32) (hfit : padBv.toNat + 8 * nv < 2 ^ 64) :
    workPtr + padBv = workPtr + BitVec.ofNat 64 padBv.toNat ∧
    workPtr + padBv + ((BitVec.ofNat 32 nv).setWidth 64 <<< (3 : Nat)) =
      workPtr + BitVec.ofNat 64 (padBv.toNat + 8 * nv) := by
  have hwb : workPtr + padBv = workPtr + BitVec.ofNat 64 padBv.toNat := by
    congr 1; apply BitVec.eq_of_toNat_eq; simp
  refine ⟨hwb, ?_⟩
  rw [hwb, BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
  have hsh : ((BitVec.ofNat 32 nv).setWidth 64 <<< (3 : Nat)).toNat = 8 * nv := by
    rw [BitVec.toNat_shiftLeft, p4_zext, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnv,
      Nat.shiftLeft_eq, show 2 ^ 3 = 8 from rfl, Nat.mul_comm,
      Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.le_add_left _ _) hfit)]
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, hsh,
    Nat.mod_eq_of_lt padBv.isLt, Nat.mod_eq_of_lt hfit]

private theorem eval_work_split {progPtr modelPtr workPtr padBv : BitVec 64}
    {progBs modelBs workBs : List UInt8} {nv nn : Nat} {R : Mem 64 → Prop} {mem : Mem 64}
    (hwfit : workBs.length < 2 ^ 40) (hpad_le : padBv.toNat ≤ workBs.length)
    (hneed_le : 8 * nv + 8 * nn ≤ workBs.length - padBv.toNat) (hnv : nv < 2 ^ 32)
    (hm : (bytes progPtr progBs ⋆ bytes modelPtr modelBs ⋆ bytes workPtr workBs ⋆ R) mem) :
    ∃ (vs0 vals0 : List (BitVec 64)), vs0.length = nv ∧ vals0.length = nn ∧
      (bytes progPtr progBs ⋆ bytes modelPtr modelBs ⋆ array (t := i64) (workPtr + padBv) vs0 ⋆
        (array (t := i64) (workPtr + padBv + ((BitVec.ofNat 32 nv).setWidth 64 <<< (3 : Nat)))
          vals0 ⋆ region workPtr padBv.toNat ⋆
          region (workPtr + BitVec.ofNat 64 (padBv.toNat + 8 * nv + 8 * nn))
            (workBs.length - padBv.toNat - 8 * nv - 8 * nn) ⋆ R)) mem := by
  have ⟨htotW, hleW⟩ := p4_tot_work hpad_le hneed_le
  have hw64 : workBs.length ≤ 2 ^ 64 := Nat.le_of_lt (Nat.lt_trans hwfit (by decide))
  have h8nv : 8 * nv ≤ 2 ^ 64 := Nat.le_trans (Nat.le_trans (Nat.le_add_left _ _)
    (Nat.le_trans (Nat.le_add_right _ _) hleW)) hw64
  have h8nn : 8 * nn ≤ 2 ^ 64 := Nat.le_trans (Nat.le_trans (Nat.le_add_left _ _) hleW) hw64
  have hmReg : (region workPtr (padBv.toNat + 8 * nv + 8 * nn +
      (workBs.length - padBv.toNat - 8 * nv - 8 * nn)) ⋆
      (bytes progPtr progBs ⋆ bytes modelPtr modelBs ⋆ R)) mem := by
    rw [htotW]; exact sep_mono (fun _ hx => bytes_to_region hx) ((p4_sep_pull4_3 _ _ _ _) ▸ hm)
  have hmS := region_split4 (a := workPtr) (n1 := padBv.toNat) (n2 := 8 * nv) (n3 := 8 * nn)
    (n4 := workBs.length - padBv.toNat - 8 * nv - 8 * nn) (htotW.symm ▸ hw64) hmReg
  obtain ⟨vs0, hvs0Len, hmS1⟩ :=
    region_sep_to_array64 nv h8nv (m := mem) (a := workPtr + BitVec.ofNat 64 padBv.toNat)
      ((p4_sep_l4_pull2 _ _ _ _ _) ▸ hmS)
  obtain ⟨vals0, hvals0Len, hmS2⟩ :=
    region_sep_to_array64 nn h8nn (m := mem) (a := workPtr + BitVec.ofNat 64 (padBv.toNat + 8 * nv))
      ((p4_sep_r4_pull2 _ _ _ _ _) ▸ hmS1)
  have ⟨hwb_eq, hvalsPtr_eq⟩ := eval_valsPtr_eq workPtr padBv hnv
    (Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_right _ _) hleW) (Nat.lt_trans hwfit (by decide)))
  refine ⟨vs0, vals0, hvs0Len, hvals0Len, ?_⟩
  rw [hvalsPtr_eq, hwb_eq]; exact (p4_sep_pack_work _ _ _ _ _ _ _) ▸ hmS2

private theorem eval_work_repack (progPtr modelPtr workPtr padBv : BitVec 64)
    (progBs modelBs : List UInt8) {workLen nv nn : Nat}
    (vs' vals' : List (BitVec 64)) (R : Mem 64 → Prop) {m' : Mem 64}
    (hwfit : workLen < 2 ^ 40) (hpad_le : padBv.toNat ≤ workLen)
    (hneed_le : 8 * nv + 8 * nn ≤ workLen - padBv.toNat) (hnv : nv < 2 ^ 32)
    (hvl1 : vs'.length = nv) (hvl2 : vals'.length = nn)
    (hm' : (bytes progPtr progBs ⋆ bytes modelPtr modelBs ⋆ array (t := i64) (workPtr + padBv) vs' ⋆
      array (t := i64) (workPtr + padBv + ((BitVec.ofNat 32 nv).setWidth 64 <<< (3 : Nat))) vals' ⋆
      region workPtr padBv.toNat ⋆
      region (workPtr + BitVec.ofNat 64 (padBv.toNat + 8 * nv + 8 * nn))
        (workLen - padBv.toNat - 8 * nv - 8 * nn) ⋆ R) m') :
    ∃ wb' : List UInt8, wb'.length = workLen ∧
      (bytes progPtr progBs ⋆ bytes modelPtr modelBs ⋆ bytes workPtr wb' ⋆ R) m' := by
  have ⟨htotW, hleW⟩ := p4_tot_work hpad_le hneed_le
  have hw64 : workLen ≤ 2 ^ 64 := Nat.le_of_lt (Nat.lt_trans hwfit (by decide))
  have ⟨hwb_eq, hvalsPtr_eq⟩ := eval_valsPtr_eq workPtr padBv hnv
    (Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_right _ _) hleW) (Nat.lt_trans hwfit (by decide)))
  rw [hvalsPtr_eq, hwb_eq] at hm'
  have hr1 : (region (workPtr + BitVec.ofNat 64 padBv.toNat) (8 * nv) ⋆
      (array (t := i64) (workPtr + BitVec.ofNat 64 (padBv.toNat + 8 * nv)) vals' ⋆
        region workPtr padBv.toNat ⋆
        region (workPtr + BitVec.ofNat 64 (padBv.toNat + 8 * nv + 8 * nn))
          (workLen - padBv.toNat - 8 * nv - 8 * nn) ⋆
        (bytes progPtr progBs ⋆ bytes modelPtr modelBs ⋆ R))) m' := by
    refine sep_mono (fun _ hx => ?_) ((p4_sep_repack_v1 _ _ _ _ _ _ _) ▸ hm')
    have h8 : 8 * vs'.length ≤ 2 ^ 64 := hvl1.symm ▸ Nat.le_trans
      (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_trans (Nat.le_add_right _ _) hleW)) hw64
    simpa only [show i64.bytes = 8 from rfl, hvl1] using array_to_region (t := i64) h8 hx
  have hr2 : (region (workPtr + BitVec.ofNat 64 (padBv.toNat + 8 * nv)) (8 * nn) ⋆
      (region (workPtr + BitVec.ofNat 64 padBv.toNat) (8 * nv) ⋆ region workPtr padBv.toNat ⋆
        region (workPtr + BitVec.ofNat 64 (padBv.toNat + 8 * nv + 8 * nn))
          (workLen - padBv.toNat - 8 * nv - 8 * nn) ⋆
        (bytes progPtr progBs ⋆ bytes modelPtr modelBs ⋆ R))) m' := by
    refine sep_mono (fun _ hx => ?_) ((p4_sep_r4_pull1 _ _ _ _ _) ▸ hr1)
    have h8 : 8 * vals'.length ≤ 2 ^ 64 :=
      hvl2.symm ▸ Nat.le_trans (Nat.le_trans (Nat.le_add_left _ _) hleW) hw64
    simpa only [show i64.bytes = 8 from rfl, hvl2] using array_to_region (t := i64) h8 hx
  obtain ⟨wb', hwbLen, hwbM⟩ :=
    region_sep_elim (region_merge4 htotW hw64 ((p4_sep_repack_4 _ _ _ _ _) ▸ hr2))
  exact ⟨wb', hwbLen, (p4_sep_pull4_3 _ _ _ _).symm ▸ hwbM⟩

private theorem eval_offs_toNat {nv nc : Nat} (hnv : nv < 2 ^ 32) (hnc : nc < 2 ^ 32) :
    (8#64 + ((BitVec.ofNat 32 nv).setWidth 64 <<< (1 : Nat))).toNat = cwordsOff nv ∧
    (8#64 + ((BitVec.ofNat 32 nv).setWidth 64 <<< (1 : Nat)) +
      (BitVec.ofNat 32 nc).setWidth 64).toNat = nodesOff nv nc := by
  have h2 : 2 * nv < 2 * 2 ^ 32 := Nat.mul_lt_mul_of_pos_left hnv (by decide)
  have hcw : (8#64 + ((BitVec.ofNat 32 nv).setWidth 64 <<< (1 : Nat))).toNat = cwordsOff nv := by
    rw [cwordsOff, BitVec.toNat_add, show (8#64 : BitVec 64).toNat = 8 from rfl,
      BitVec.toNat_shiftLeft, p4_zext, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnv,
      Nat.shiftLeft_eq, show 2 ^ 1 = 2 from rfl, Nat.mul_comm,
      Nat.mod_eq_of_lt (Nat.lt_trans h2 (by decide)),
      Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (Nat.add_lt_add_left h2 8) (by decide))]
  refine ⟨hcw, ?_⟩
  rw [nodesOff, BitVec.toNat_add, hcw, cwordsOff, p4_zext, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnc,
    Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (Nat.add_lt_add (Nat.add_lt_add_left h2 8) hnc)
      (by decide))]

private theorem nodeValOk_set_step {nodes : BinTree ProgNode} {env : BVExpr.Assignment}
    {vals' : List (BitVec 64)} {i : Nat} {res : BitVec 64} (hilt : i < vals'.length)
    (hokPrev : ∀ j < i, NodeValOk nodes env vals' j)
    (hres : match nodes.get? i with
      | some (.bv _ e) => res = BitVec.ofNat 64 (e.eval env).toNat
      | some (.bool e) => res = if e.eval env then 1#64 else 0#64
      | none => True) :
    ∀ j < i + 1, NodeValOk nodes env (vals'.set i res) j := fun j hj => by
  by_cases hji : j = i
  · subst hji; unfold NodeValOk
    rwa [List.getD_eq_getElem?_getD, List.getElem?_set_self hilt, Option.getD_some]
  · have hjlt : j < i := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hj) hji
    have hp := hokPrev j hjlt
    unfold NodeValOk at hp ⊢
    rw [List.getD_eq_getElem?_getD, List.getElem?_set_ne (Nat.ne_of_gt hjlt)]
    rwa [List.getD_eq_getElem?_getD] at hp

public theorem bvp1_eval_model_bytes_wp (Γ : Env)
    (hVal : Γ.Has "ev_validate_bvp1" evValidateBvp1Spec) (hRd : Γ.Has "ev_rd32" evRd32Spec)
    (hLoad : Γ.Has "ev_load_bvm1" evLoadBvm1Spec) (hNode : Γ.Has "ev_node_val" evNodeValSpec) :
    ∀ xs m Q X, evalModelBytesSpec xs m Q X → Func.wp Γ bvp1_eval_model_bytes_body xs m Q X := by
  rintro ⟨progPtr, progLen, modelPtr, modelLen, workPtr, workCap, ⟨⟩⟩ mem Q X
    ⟨progBs, modelBs, workBs, R, hm, hplen, hmlen, hwcap, hpfit, hmfit, hwfit, hQ⟩
  dsimp only [Func.wp, bvp1_eval_model_bytes_body]
  have hret0 : ∀ workBs' m', workBs'.length = workBs.length →
      (bytes progPtr progBs ⋆ bytes modelPtr modelBs ⋆ bytes workPtr workBs' ⋆ R) m' →
      Q (0#64, ()) m' := fun wb' m' hl hm' =>
    hQ 0#64 wb' m' hl hm' (.inl rfl) (fun h => absurd h (by decide))
  have hr0 := hret0 workBs mem rfl hm
  have hmP : (bytes progPtr progBs ⋆ (bytes modelPtr modelBs ⋆ bytes workPtr workBs ⋆ R)) mem :=
    (p4_sep_pull4_1 _ _ _ _) ▸ hm
  refine head_wp_call rfl <| hVal (progPtr, progLen, ()) mem _ X
    ⟨progBs, _, hmP, hplen, hpfit, fun ok hok =>
      head_wp_jnz (vc := ok) rfl (fun hokt => ?_) fun _ => head_wp_ret rfl hr0⟩
  have hvalid64 : ValidBvp1W64 progBs := hok hokt
  obtain ⟨vars, cwords, nodes, prog, hparsed⟩ := validBVP1_parse hvalid64.valid
  have hge32 := hvalid64.valid.len_ge
  let padBv : BitVec 64 := (8#64 - (workPtr &&& 7#64)) &&& 7#64
  refine wp_eq_ret0 (va := workPtr) (vb := 0#64) rfl rfl hr0 fun _ =>
    head_wp_sub (va := 18446744073709551615#64) (vb := workPtr) rfl rfl <|
    wp_ugt_ret0 (va := workCap) (vb := 18446744073709551615#64 - workPtr) rfl rfl hr0 fun _ =>
    head_wp_and (va := workPtr) (vb := 7#64) rfl rfl <| head_wp_sub (va := 8#64)
    (vb := workPtr &&& 7#64) rfl rfl <| head_wp_and (va := 8#64 - (workPtr &&& 7#64)) (vb := 7#64)
    rfl rfl <| wp_ult_ret0 (va := workCap) (vb := padBv) rfl rfl hr0 fun hpad_le_cap =>
    head_wp_add (va := workPtr) (vb := padBv) rfl rfl <| head_wp_sub (va := workCap) (vb := padBv)
    rfl rfl ?_
  have hf32 : ∀ d < 8, 4 * d + 4 ≤ progBs.length := fun d hd =>
    (Nat.mul_succ 4 d).symm ▸ Nat.le_trans (Nat.mul_le_mul_left 4 hd) hge32
  refine wp_ev_rd32_at (off := 2) hRd rfl rfl hmP rfl (hf32 2 (by decide)) hpfit <|
    wp_ev_rd32_at (off := 3) hRd rfl rfl hmP rfl (hf32 3 (by decide)) hpfit <|
    wp_ev_rd32_at (off := 4) hRd rfl rfl hmP rfl (hf32 4 (by decide)) hpfit <|
    wp_ev_rd32_at (off := 5) hRd rfl rfl hmP rfl (hf32 5 (by decide)) hpfit ?_
  let nv := u32At progBs 2; let nn := u32At progBs 3
  let nc := u32At progBs 4; let rt := u32At progBs 5
  have hnv_n := bv32_u32At_toNat progBs 2; have hnn_n := bv32_u32At_toNat progBs 3
  have hnv_lt := u32At_lt progBs 2; have hnn_lt := u32At_lt progBs 3
  have hnc_lt := u32At_lt progBs 4; have hrt_n := bv32_u32At_toNat progBs 5
  let needBv : BitVec 64 :=
    ((BitVec.ofNat 32 nv).setWidth 64 + (BitVec.ofNat 32 nn).setWidth 64) <<< (3 : Nat)
  refine head_wp_zext (va := BitVec.ofNat 32 nv) rfl (by decide) <| head_wp_zext
    (va := BitVec.ofNat 32 nn) rfl (by decide) <| head_wp_add
    (va := (BitVec.ofNat 32 nv).setWidth 64) (vb := (BitVec.ofNat 32 nn).setWidth 64) rfl rfl <|
    head_wp_sext (va := 3#32) rfl (by decide) <| head_wp_shl_imm
    (va := (BitVec.ofNat 32 nv).setWidth 64 + (BitVec.ofNat 32 nn).setWidth 64) rfl rfl <|
    wp_ugt_ret0 (va := needBv) (vb := workCap - padBv) rfl rfl hr0 fun hneed_ok => ?_
  have hpad_le_w : padBv.toNat ≤ workBs.length := hwcap ▸ hpad_le_cap
  have hneed_le : 8 * nv + 8 * nn ≤ workBs.length - padBv.toNat :=
    eval_need_le hnv_lt hnn_lt hwcap hpad_le_w hneed_ok
  obtain ⟨vs0, vals0, hvs0Len, hvals0Len, hmLoad⟩ :=
    eval_work_split hwfit hpad_le_w hneed_le hnv_lt hm
  let valsPtr : BitVec 64 := workPtr + padBv + ((BitVec.ofNat 32 nv).setWidth 64 <<< (3 : Nat))
  let tailReg : Mem 64 → Prop := region (workPtr + BitVec.ofNat 64 (padBv.toNat + 8 * nv + 8 * nn))
    (workBs.length - padBv.toNat - 8 * nv - 8 * nn)
  refine head_wp_zext (va := BitVec.ofNat 32 nv) rfl (by decide) <| head_wp_sext (va := 3#32) rfl
    (by decide) <| head_wp_shl_imm (va := (BitVec.ofNat 32 nv).setWidth 64) rfl rfl <|
    head_wp_add (va := workPtr + padBv) (vb := (BitVec.ofNat 32 nv).setWidth 64 <<< (3 : Nat))
    rfl rfl <| head_wp_call rfl <| hLoad (progPtr, BitVec.ofNat 32 nv, modelPtr, modelLen,
      workPtr + padBv, ()) mem _ X ⟨progBs, modelBs, vs0, _, hmLoad, hvalid64, hnv_n, hmlen,
      hmfit, hpfit, hvs0Len.trans hnv_n.symm, fun ok vs' m1 hvs'Len hm1 hcons_of_ok =>
      head_wp_jnz (vc := ok) rfl (fun hok1 => ?_) fun _ => by
        obtain ⟨wb', hwbLen, hwbM⟩ := eval_work_repack progPtr modelPtr workPtr padBv progBs
          modelBs vs' vals0 R hwfit hpad_le_w hneed_le hnv_lt (hvs'Len.trans hvs0Len) hvals0Len
          ((p4_sep_split_eval _ _ _ _ _ _ _) ▸ hm1)
        exact head_wp_ret rfl (hret0 wb' m1 hwbLen hwbM)⟩
  have hcons : VarValsConsistent progBs vs' := hcons_of_ok hok1
  have ⟨hcwOff_eq, hndOff_eq⟩ := eval_offs_toNat hnv_lt hnc_lt
  refine head_wp_zext (va := BitVec.ofNat 32 nv) rfl (by decide) <| head_wp_sext (va := 1#32) rfl
    (by decide) <| head_wp_shl_imm (va := (BitVec.ofNat 32 nv).setWidth 64) rfl rfl <|
    head_wp_add (va := 8#64) (vb := (BitVec.ofNat 32 nv).setWidth 64 <<< (1 : Nat)) rfl rfl <|
    head_wp_zext (va := BitVec.ofNat 32 nv) rfl (by decide) <| head_wp_sext (va := 1#32) rfl
    (by decide) <| head_wp_shl_imm (va := (BitVec.ofNat 32 nv).setWidth 64) rfl rfl <|
    head_wp_add (va := 8#64) (vb := (BitVec.ofNat 32 nv).setWidth 64 <<< (1 : Nat)) rfl rfl <|
    head_wp_zext (va := BitVec.ofNat 32 nc) rfl (by decide) <| head_wp_add
    (va := 8#64 + ((BitVec.ofNat 32 nv).setWidth 64 <<< (1 : Nat)))
    (vb := (BitVec.ofNat 32 nc).setWidth 64) rfl rfl ?_
  refine wp_while_state1 (α := BitVec 32) id (fun i => nn - i.toNat)
    (fun i ml => ∃ vals' : List (BitVec 64), vals'.length = nn ∧ i.toNat ≤ nn ∧
      (∀ j < i.toNat, NodeValOk nodes (mkAssignment progBs vs') vals' j) ∧
      (bytes progPtr progBs ⋆ bytes modelPtr modelBs ⋆ array (t := i64) (workPtr + padBv) vs' ⋆
        array (t := i64) valsPtr vals' ⋆ region workPtr padBv.toNat ⋆ tailReg ⋆ R) ml)
    (fun _ hJ => head_wp_jump rfl rfl (hJ 0#32 m1 ⟨vals0, hvals0Len, Nat.zero_le _,
      fun _ h => absurd h (Nat.not_lt_zero _), (p4_sep_split_eval _ _ _ _ _ _ _) ▸ hm1⟩))
    (fun _ i ml ⟨vals', hvl, hile, hokPrev, hml⟩ ih => by
      rw [Blocks.get_here]
      refine head_wp_cmp_ult (va := i) (vb := BitVec.ofNat 32 nn) rfl rfl <|
        head_wp_jnz (vc := i.ult (BitVec.ofNat 32 nn)) rfl (fun hc => ?_) fun hc => ?_
      · have hilt : i.toNat < nn := by have h := p4_ult_t hc; rwa [hnn_n] at h
        have hi1 : (i + 1#32).toNat = i.toNat + 1 := p4_add1_32 hilt hnn_lt
        refine head_wp_zext (va := i) rfl (by decide) <| head_wp_mul (va := i.setWidth 64)
          (vb := 8#64) rfl rfl <| head_wp_add (va := valsPtr) (vb := i.setWidth 64 * 8#64)
          rfl rfl <| head_wp_call rfl <| hNode (progPtr, _, _, workPtr + padBv, valsPtr, i, ())
          ml _ X ⟨progBs, vars, cwords, nodes, prog, vs', vals', _,
            (p4_sep_node_focus _ _ _ _ _ _ _) ▸ hml, hvalid64, hparsed, hcons, hpfit,
            hcwOff_eq, hndOff_eq, hvl, hilt, hokPrev,
            fun res hres => head_wp_store rfl (p4_idx64_addr valsPtr i)
              (store_array res (by decide) (hvl.symm ▸ hilt)
                ((p4_sep_vals_focus _ _ _ _ _ _ _) ▸ hml)) fun m' hm' =>
              head_wp_add (va := i) (vb := 1#32) rfl rfl <| head_wp_jump rfl rfl (ih (i + 1#32)
                m' (hi1 ▸ Nat.sub_lt_sub_left hilt (Nat.lt_succ_self _))
                ⟨vals'.set i.toNat res, by rw [List.length_set]; exact hvl, hi1 ▸ hilt,
                  hi1 ▸ nodeValOk_set_step (hvl.symm ▸ hilt) hokPrev hres,
                  (p4_sep_vals_focus _ _ _ _ _ _ _).symm ▸ hm'⟩)⟩
      · have hieq : i.toNat = nn :=
          Nat.le_antisymm hile (by have h := p4_ult_f hc; rwa [hnn_n] at h)
        have hrt_lt : rt < nn := hvalid64.valid.root_lt
        have hrt_ok := hokPrev rt (hieq.symm ▸ hrt_lt)
        unfold NodeValOk at hrt_ok; rw [hparsed.root_get] at hrt_ok; dsimp only at hrt_ok
        have hld : loadVal ml i64 (valsPtr + (BitVec.ofNat 32 rt).setWidth 64 * 8#64) =
            some (vals'.getD rt 0#64) := by
          rw [p4_idx64_addr, hrt_n, List.getD_eq_getElem?_getD,
            List.getElem?_eq_getElem (hvl.symm ▸ hrt_lt), Option.getD_some]
          exact loadVal_array (by decide) (hvl.symm ▸ hrt_lt)
            ((p4_sep_vals_focus _ _ _ _ _ _ _) ▸ hml)
        obtain ⟨wb', hwbLen, hwbM⟩ := eval_work_repack progPtr modelPtr workPtr padBv progBs
          modelBs vs' vals' R hwfit hpad_le_w hneed_le hnv_lt (hvs'Len.trans hvs0Len) hvl hml
        refine wp_join_ret fun _ hJ => head_wp_zext (va := BitVec.ofNat 32 rt) rfl (by decide) <|
          head_wp_mul (va := (BitVec.ofNat 32 rt).setWidth 64) (vb := 8#64) rfl rfl <|
          head_wp_add (va := valsPtr) (vb := (BitVec.ofNat 32 rt).setWidth 64 * 8#64) rfl rfl <|
          head_wp_load rfl hld <| head_wp_cmp_eq (va := vals'.getD rt 0#64) (vb := 1#64) rfl rfl <|
          head_wp_jnz (vc := vals'.getD rt 0#64 == 1#64) rfl
            (fun h1 => head_wp_jump rfl rfl (hJ 10#64 ml (hQ 10#64 wb' ml hwbLen hwbM (.inr rfl)
              fun _ => ⟨prog, mkAssignment progBs vs', hparsed.parse_eq, by
                rw [beq_iff_eq.mp h1] at hrt_ok
                cases hev : prog.eval (mkAssignment progBs vs')
                · rw [hev] at hrt_ok; exact absurd hrt_ok (by decide)
                · rfl⟩)))
            fun _ => head_wp_jump rfl rfl (hJ 0#64 ml (hret0 wb' ml hwbLen hwbM)))

/-! ## 3. Paradigm-C Wasm-SFI Soundness Proof for `bvprop_solve_bytes` (`0` Solver WP LOC!) -/

private theorem wasm_mem_copy_prep {vmCtx memBase memLen memCap progPtr workPtr : BitVec 64}
    {progBs workBs : List UInt8} {R : Mem 64 → Prop} {mem : Mem 64}
    (hLenLeCap : memLen.toNat ≤ memCap.toNat)
    (hFrame : (cell64 vmCtx memBase ⋆ cell64 (vmCtx + 8#64) memLen ⋆
      cell64 (vmCtx + 16#64) memCap ⋆ region memBase memCap.toNat ⋆
      (bytes progPtr progBs ⋆ bytes workPtr workBs ⋆ R)) mem)
    (hfit : 16384 + progBs.length ≤ memCap.toNat) :
    ∃ (dstBs : List UInt8) (Fc : Mem 64 → Prop), dstBs.length = progBs.length ∧
      (bytes (memBase + 16384) dstBs ⋆ bytes progPtr progBs ⋆ Fc) mem ∧
      ∀ m1, (bytes (memBase + 16384) progBs ⋆ bytes progPtr progBs ⋆ Fc) m1 →
        WasmMemInv true vmCtx memBase memLen memCap
          (bytes progPtr progBs ⋆ bytes workPtr workBs ⋆ R) m1 := by
  obtain ⟨dstBs, hdstLen, hmC1⟩ := wasm_region_slice_bytes 16384 progBs.length memCap.toNat hfit
    (Nat.le_of_lt memCap.isLt) ((p4_sep_wasm_copy1 _ _ _ _ _ _ _) ▸ hFrame)
  refine ⟨dstBs, region memBase 16384 ⋆
      region (memBase + BitVec.ofNat 64 (16384 + progBs.length))
        (memCap.toNat - 16384 - progBs.length) ⋆
      (cell64 vmCtx memBase ⋆ cell64 (vmCtx + 8#64) memLen ⋆ cell64 (vmCtx + 16#64) memCap ⋆
        bytes workPtr workBs ⋆ R), hdstLen,
    (p4_sep_wasm_copy2 _ _ _ _ _) ▸ hmC1, fun m1 hm1 => ?_⟩
  have hm1Reg := wasm_region_unslice_bytes 16384 memCap.toNat progBs hfit (Nat.le_of_lt memCap.isLt)
    (m := m1) ((p4_sep_wasm_copy2 _ _ _ _ _).symm ▸ hm1)
  unfold WasmMemInv; simp only [ite_true]
  exact ⟨hLenLeCap, (p4_sep_wasm_copy1 _ _ _ _ _ _ _).symm ▸ hm1Reg⟩

private theorem wasm_mem_eval_prep
    {vmCtx memBase memLen' memCap progPtr progLen workPtr : BitVec 64}
    (wLen : BitVec 32) {progBs workBs : List UInt8} {R : Mem 64 → Prop} {m2 : Mem 64}
    (hWmem2 : WasmMemInv true vmCtx memBase memLen' memCap
      (bytes progPtr progBs ⋆ bytes workPtr workBs ⋆ R) m2)
    (hout_eq : (16384#64 + ((progLen + 7#64) &&& ~~~7#64)).toNat =
      16384 + ((progLen + 7#64) &&& ~~~7#64).toNat)
    (hfit : (16384 + ((progLen + 7#64) &&& ~~~7#64).toNat) + wLen.toNat ≤ memCap.toNat) :
    ∃ (modelBs : List UInt8) (Fe : Mem 64 → Prop), modelBs.length = wLen.toNat ∧
      (bytes progPtr progBs ⋆ bytes (memBase + (16384#64 + ((progLen + 7#64) &&& ~~~7#64)))
        modelBs ⋆ bytes workPtr workBs ⋆ Fe) m2 ∧
      ∀ (wb' : List UInt8) (m3 : Mem 64),
        (bytes progPtr progBs ⋆ bytes (memBase + (16384#64 + ((progLen + 7#64) &&& ~~~7#64)))
          modelBs ⋆ bytes workPtr wb' ⋆ Fe) m3 →
        WasmMemInv true vmCtx memBase memLen' memCap
          (bytes progPtr progBs ⋆ bytes workPtr wb' ⋆ R) m3 := by
  unfold WasmMemInv at hWmem2; simp only [ite_true] at hWmem2
  rcases hWmem2 with ⟨hLen2Cap, hFrame2⟩
  let off := 16384 + ((progLen + 7#64) &&& ~~~7#64).toNat
  obtain ⟨modelBs, hmodLen, hmE1⟩ := wasm_region_slice_bytes off wLen.toNat memCap.toNat hfit
    (Nat.le_of_lt memCap.isLt) ((p4_sep_wasm_eval1 _ _ _ _ _ _ _) ▸ hFrame2)
  have houtPtr_eq : memBase + (16384#64 + ((progLen + 7#64) &&& ~~~7#64)) =
      memBase + BitVec.ofNat 64 off := congrArg (memBase + ·) <| BitVec.eq_of_toNat_eq <| by
    rw [hout_eq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt
      (Nat.le_trans (Nat.le_add_right _ _) hfit) memCap.isLt)]
  refine ⟨modelBs, region memBase off ⋆
      region (memBase + BitVec.ofNat 64 (off + wLen.toNat)) (memCap.toNat - off - wLen.toNat) ⋆
      (cell64 vmCtx memBase ⋆ cell64 (vmCtx + 8#64) memLen' ⋆ cell64 (vmCtx + 16#64) memCap ⋆ R),
    hmodLen, by rw [houtPtr_eq]; exact (p4_sep_wasm_eval2 _ _ _ _ _ _) ▸ hmE1, fun wb' m3 hm3 => ?_⟩
  rw [houtPtr_eq, ← hmodLen] at hm3
  have hm3Reg := wasm_region_unslice_bytes off memCap.toNat modelBs (hmodLen.symm ▸ hfit)
    (Nat.le_of_lt memCap.isLt) (m := m3) ((p4_sep_wasm_eval2 _ _ _ _ _ _).symm ▸ hm3)
  unfold WasmMemInv; simp only [ite_true]
  exact ⟨hLen2Cap, (p4_sep_wasm_eval1 _ _ _ _ _ _ _).symm ▸ hm3Reg⟩

public theorem bvprop_solve_bytes_wp (Γ : Env)
    (hCopy : Γ.Has "ev_copy_bytes" evCopyBytesSpec)
    (hWasm : Γ.Has "bvprop_wasm_solve" wasmI32x3GuestSpec)
    (hEval : Γ.Has "bvp1_eval_model_bytes" evalModelBytesSpec) :
    ∀ xs m Q X, bvpropSolveBytesSpec xs m Q X → Func.wp Γ bvprop_solve_bytes_body xs m Q X := by
  rintro ⟨progPtr, progLen, vmCtx, workPtr, workCap, wasmFuel, ⟨⟩⟩ mem Q X
    ⟨progBs, workBs, memBase, memLen, memCap, R, hWmem, hplen, hwcap, hpfit, hwfit, hQ⟩
  have hWmem0 := hWmem; unfold WasmMemInv at hWmem; simp only [ite_true] at hWmem
  rcases hWmem with ⟨hLenLeCap, hFrame⟩
  change (cell64 vmCtx memBase ⋆ cell64 (vmCtx + 8#64) memLen ⋆
    cell64 (vmCtx + 16#64) memCap ⋆ region memBase memCap.toNat ⋆
    (bytes progPtr progBs ⋆ bytes workPtr workBs ⋆ R)) mem at hFrame
  have hr0 : Q (0#64, ()) mem :=
    hQ 0#64 workBs mem rfl ⟨memLen, hWmem0⟩ (.inl rfl) (fun h => absurd h (by decide))
  dsimp only [Func.wp, bvprop_solve_bytes_body]
  have hld0 : loadVal mem i64 (vmCtx + (0#32).signExtend 64 * 8#64) = some memBase := by
    rw [show vmCtx + (0#32).signExtend 64 * 8#64 = vmCtx by simp]
    exact loadVal_cell64 (by simp only [sep_assoc] at hFrame; exact hFrame)
  have hld1 : loadVal mem i64 (vmCtx + (1#32).signExtend 64 * 8#64) = some memLen := by
    rw [show vmCtx + (1#32).signExtend 64 * 8#64 = vmCtx + 8#64 by rfl]
    exact loadVal_cell64 ((p4_sep_l4_pull2 _ _ _ _ _) ▸ hFrame)
  have hld2 : loadVal mem i64 (vmCtx + (2#32).signExtend 64 * 8#64) = some memCap := by
    rw [show vmCtx + (2#32).signExtend 64 * 8#64 = vmCtx + 16#64 by rfl]
    exact loadVal_cell64 ((p4_sep_l4_pull3 _ _ _ _ _) ▸ hFrame)
  refine wp_eq_ret0 (va := progPtr) (vb := 0#64) rfl rfl hr0 fun _ =>
    wp_ult_ret0 (va := progLen) (vb := 32#64) rfl rfl hr0 fun _ =>
    wp_eq_ret0 (va := vmCtx) (vb := 0#64) rfl rfl hr0 fun _ =>
    wp_eq_ret0 (va := wasmFuel) (vb := 0#64) rfl rfl hr0 fun _ =>
    wp_ugt_ret0 (va := progLen) (vb := 16777216#64) rfl rfl hr0 fun hpHi =>
    head_wp_sext (va := 0#32) rfl (by decide) <| head_wp_mul (va := (0#32).signExtend 64)
    (vb := 8#64) rfl rfl <| head_wp_add (va := vmCtx) (vb := (0#32).signExtend 64 * 8#64) rfl rfl <|
    head_wp_load rfl hld0 <| head_wp_sext (va := 1#32) rfl (by decide) <| head_wp_mul
    (va := (1#32).signExtend 64) (vb := 8#64) rfl rfl <| head_wp_add (va := vmCtx)
    (vb := (1#32).signExtend 64 * 8#64) rfl rfl <| head_wp_load rfl hld1 <| head_wp_sext
    (va := 2#32) rfl (by decide) <| head_wp_mul (va := (2#32).signExtend 64) (vb := 8#64) rfl rfl <|
    head_wp_add (va := vmCtx) (vb := (2#32).signExtend 64 * 8#64) rfl rfl <| head_wp_load rfl hld2
    <| wp_eq_ret0 (va := memBase) (vb := 0#64) rfl rfl hr0 fun _ =>
    wp_ult_ret0 (va := memLen) (vb := 65536#64) rfl rfl hr0 fun _ =>
    wp_ugt_ret0 (va := memLen) (vb := memCap) rfl rfl hr0 fun _ => ?_
  let progAlBv : BitVec 64 := (progLen + 7#64) &&& ~~~7#64
  refine head_wp_add (va := progLen) (vb := 7#64) rfl rfl <| head_wp_not_bits (va := 7#64) rfl <|
    head_wp_and (va := progLen + 7#64) (vb := ~~~7#64) rfl rfl <| head_wp_add (va := 16384#64)
    (vb := progAlBv) rfl rfl <| head_wp_add (va := 16384#64 + progAlBv) (vb := 16384#64) rfl rfl <|
    wp_ugt_ret0 (va := 16384#64 + progAlBv + 16384#64) (vb := memLen) rfl rfl hr0 fun hmemFit => ?_
  have hp_le : progBs.length ≤ 16777216 := hplen ▸ hpHi
  have hal_eq : progAlBv.toNat = align8 progBs.length := by
    rw [show progAlBv.toNat = align8 progLen.toNat from bv64_align8_toNat progLen
      (Nat.lt_of_le_of_lt (align8_le _) (Nat.lt_of_le_of_lt (Nat.add_le_add_right hpHi 7)
        (by decide))), hplen]
  have hal_ge : progBs.length ≤ progAlBv.toNat := hal_eq.symm ▸ align8_ge progBs.length
  have hal_le : progAlBv.toNat ≤ 16777216 + 7 :=
    hal_eq.symm ▸ Nat.le_trans (align8_le _) (Nat.add_le_add_right hp_le 7)
  have hout_eq : (16384#64 + progAlBv).toNat = 16384 + progAlBv.toNat := by
    rw [BitVec.toNat_add, show (16384#64 : BitVec 64).toNat = 16384 from rfl,
      Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.add_le_add_left hal_le 16384) (by decide))]
  have hmem_fit : 16384 + progAlBv.toNat + 16384 ≤ memLen.toNat := by
    have hlt := Nat.add_le_add_right (Nat.add_le_add_left hal_le 16384) 16384
    have hsum_eq : (16384#64 + progAlBv + 16384#64).toNat = 16384 + progAlBv.toNat + 16384 := by
      rw [BitVec.toNat_add, hout_eq, show (16384#64 : BitVec 64).toNat = 16384 from rfl,
        Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hlt (by decide))]
    rwa [hsum_eq] at hmemFit
  have hcopy_fit : 16384 + progBs.length ≤ memCap.toNat :=
    Nat.le_trans (Nat.add_le_add_left hal_ge _)
      (Nat.le_trans (Nat.le_add_right _ 16384) (Nat.le_trans hmem_fit hLenLeCap))
  obtain ⟨dstBs, Fc, hdstLen, hmC, hRepackC⟩ := wasm_mem_copy_prep hLenLeCap hFrame hcopy_fit
  refine head_wp_add (va := 16384#64) (vb := progAlBv) rfl rfl <| head_wp_add (va := memBase)
    (vb := 16384#64) rfl rfl <| head_wp_call rfl <| hCopy (memBase + 16384#64, progPtr, progLen, ())
    mem _ X ⟨dstBs, progBs, Fc, hmC, hplen.trans hdstLen.symm, hplen,
      hplen.symm ▸ Nat.lt_trans hpfit (by decide), fun m1 hm1 => ?_⟩
  refine head_wp_trunc (va := 16384#64) rfl (by decide) <| head_wp_trunc (va := 16384#64 + progAlBv)
    rfl (by decide) <| head_wp_trunc (va := 16384#64) rfl (by decide) <| head_wp_call rfl <|
    hWasm (vmCtx, wasmFuel, _, _, _, ()) m1 _ X ⟨memBase, memLen, memCap, _, hRepackC m1 hm1,
      fun ⟨wSt, wRem, wLen, ⟨⟩⟩ m2 ⟨_, _, memLen', _, hWmem2⟩ => ?_⟩
  have hr0_m2 : Q (0#64, ()) m2 :=
    hQ 0#64 workBs m2 rfl ⟨memLen', hWmem2⟩ (.inl rfl) (fun h => absurd h (by decide))
  refine wp_ne_ret0 (va := wSt) (vb := 0#32) rfl rfl hr0_m2 fun _ =>
    wp_ult_ret0 (va := wLen) (vb := 16#32) rfl rfl hr0_m2 fun _ =>
    head_wp_zext (va := wLen) rfl (by decide) <| wp_ugt_ret0 (va := wLen.setWidth 64)
    (vb := 16384#64) rfl rfl hr0_m2 fun hwHi => ?_
  have hwLen_le : wLen.toNat ≤ 16384 := by rwa [p4_zext] at hwHi
  have hLen2Cap : 16384 + progAlBv.toNat + wLen.toNat ≤ memCap.toNat :=
    Nat.le_trans (Nat.add_le_add_left hwLen_le _) (Nat.le_trans hmem_fit hLenLeCap)
  obtain ⟨modelBs, Fe, hmodLen, hmE, hRepackE⟩ := wasm_mem_eval_prep wLen hWmem2 hout_eq hLen2Cap
  refine head_wp_add (va := memBase) (vb := 16384#64 + progAlBv) rfl rfl <|
    head_wp_zext (va := wLen) rfl (by decide) <| head_wp_call_ret rfl rfl <|
    hEval (progPtr, progLen, memBase + (16384#64 + progAlBv), wLen.setWidth 64,
      workPtr, workCap, ()) m2 _ X ⟨progBs, modelBs, workBs, Fe, hmE, hplen,
      (p4_zext wLen).trans hmodLen.symm, hwcap, hpfit,
      hmodLen.symm ▸ Nat.lt_of_le_of_lt hwLen_le (by decide), hwfit,
      fun ret wb' m3 hwbLen hm3 hret01 hsat =>
        hQ ret wb' m3 hwbLen ⟨memLen', hRepackE wb' m3 hm3⟩ hret01 hsat⟩

/-! ## 4. Canonical `ModuleOk bvpropHostEnv bvpropHostModule` (`<= std3`) -/

private def bvpropHostOnlySpecs : List SpecEntry :=
  [ ⟨"ev_rd32", [i64, i64], [i32], evRd32Spec, true⟩
  , ⟨"ev_mask64", [i32], [i64], evMask64Spec, true⟩
  , ⟨"ev_rotl64", [i64, i32, i32], [i64], evRotl64Spec, true⟩
  , ⟨"ev_rotr64", [i64, i32, i32], [i64], evRotr64Spec, true⟩
  , ⟨"ev_ashr64", [i64, i32, i64], [i64], evAshr64Spec, true⟩
  , ⟨"ev_rev64", [i64, i32], [i64], evRev64Spec, true⟩
  , ⟨"ev_clz64", [i64, i32], [i64], evClz64Spec, true⟩
  , ⟨"ev_cpop64", [i64, i32], [i64], evCpop64Spec, true⟩
  , ⟨"ev_validate_bvp1", [i64, i64], [Ty.bool], evValidateBvp1Spec, true⟩
  , ⟨"ev_load_bvm1", [i64, i32, i64, i64, i64], [Ty.bool], evLoadBvm1Spec, true⟩
  , ⟨"ev_bv_bin", [i32, i32, i64, i64], [i64], evBvBinSpec, true⟩
  , ⟨"ev_bv_un", [i32, i32, i64, i32], [i64], evBvUnSpec, true⟩
  , ⟨"ev_node_bv", [i64, i64, i64, i64, i64, i32], [i64], evNodeBvSpec, true⟩
  , ⟨"ev_node_bool", [i64, i64, i64, i32], [i64], evNodeBoolSpec, true⟩
  , ⟨"ev_node_val", [i64, i64, i64, i64, i64, i32], [i64], evNodeValSpec, true⟩
  , ⟨"bvp1_eval_model_bytes", [i64, i64, i64, i64, i64, i64], [i64], evalModelBytesSpec, true⟩
  , ⟨"ev_copy_bytes", [i64, i64, i64], [], evCopyBytesSpec, true⟩
  , ⟨"bvprop_solve_bytes", [i64, i64, i64, i64, i64, i64], [i64], bvpropSolveBytesSpec, true⟩
  ]

private def bvpropGuestRow : SpecEntry :=
  ⟨"bvprop_wasm_solve", [i64, i64, i32, i32, i32], [i32, i64, i32], wasmI32x3GuestSpec, true⟩

private def bvpropFullSpecs : List SpecEntry :=
  Spec.Validate.specs ++ bvpropHostOnlySpecs ++ [bvpropGuestRow]

/-- Canonical verified environment for `bvpropHostModule`. -/
public def bvpropHostEnv : Env := Env.ofTable bvpropFullSpecs

private theorem bvpropFullSpecs_nodup : (bvpropFullSpecs.map SpecEntry.name).Nodup := by
  show ([ "bv_read_u32", "bv_count_atoms", "bv_validate_node", "bv_validate",
    "ev_rd32", "ev_mask64", "ev_rotl64", "ev_rotr64", "ev_ashr64", "ev_rev64",
    "ev_clz64", "ev_cpop64", "ev_validate_bvp1", "ev_load_bvm1", "ev_bv_bin",
    "ev_bv_un", "ev_node_bv", "ev_node_bool", "ev_node_val",
    "bvp1_eval_model_bytes", "ev_copy_bytes", "bvprop_solve_bytes",
    "bvprop_wasm_solve" ] : List String).Nodup
  decide

private theorem bvpropHostModule_checkAcyclic : bvpropHostModule.checkAcyclic = true := by decide

private theorem bvpropHostEnv_row (i : Nat) (e : SpecEntry)
    (hi : bvpropFullSpecs[i]? = some e := by rfl)
    (hX : Spec.XFree e.spec := by xfree) :
    bvpropHostEnv.Has e.name e.spec :=
  fun xs m Q X h =>
    Env.ofTable_of_mem (List.mem_of_getElem? hi) bvpropFullSpecs_nodup (by
      unfold SpecEntry.eff; cases e.noExit
      · exact h
      · exact hX _ _ _ _ _ h)

/-- Top-level `ModuleOk` theorem for the Paradigm-C `bvpropHostModule`
(`<= std3`, `0` solver WP LOC). -/
public theorem bvpropHostModule_ok :
    ModuleOk bvpropHostEnv bvpropHostModule := by
  have hValSat : bvpropHostEnv.Sat Spec.Validate.specs :=
    Env.Sat.ofTable bvpropFullSpecs_nodup fun e he =>
      List.mem_append_left _ (List.mem_append_left _ he)
  have hVal : TableImpl bvpropHostEnv Src.Validate.fns Spec.Validate.specs :=
    Bitblast.Proofs.Validate.cert bvpropHostEnv (Env.Sat.nil _) hValSat
  have hBvVal : bvpropHostEnv.Has "bv_validate" bvValidateSpec :=
    Spec.Validate.has_bv_validate hValSat
  have hRd : bvpropHostEnv.Has "ev_rd32" evRd32Spec := bvpropHostEnv_row 4 _
  have hMask : bvpropHostEnv.Has "ev_mask64" evMask64Spec := bvpropHostEnv_row 5 _
  have hAshr : bvpropHostEnv.Has "ev_ashr64" evAshr64Spec := bvpropHostEnv_row 8 _
  have hHostOnly : TableImpl bvpropHostEnv Host.fns bvpropHostOnlySpecs := by
    simp only [Host.fns, Host.bvprop_fns, bvpropHostOnlySpecs]
    refine ⟨⟨⟨rfl, rfl, rfl⟩, ev_rd32_wp bvpropHostEnv⟩,
      ⟨⟨rfl, rfl, rfl⟩, ev_mask64_wp bvpropHostEnv⟩,
      ⟨⟨rfl, rfl, rfl⟩, ev_rotl64_wp bvpropHostEnv hMask⟩,
      ⟨⟨rfl, rfl, rfl⟩, ev_rotr64_wp bvpropHostEnv hMask⟩,
      ⟨⟨rfl, rfl, rfl⟩, ev_ashr64_wp bvpropHostEnv hMask⟩,
      ⟨⟨rfl, rfl, rfl⟩, ev_rev64_wp bvpropHostEnv hMask⟩,
      ⟨⟨rfl, rfl, rfl⟩, ev_clz64_wp bvpropHostEnv hMask⟩,
      ⟨⟨rfl, rfl, rfl⟩, ev_cpop64_wp bvpropHostEnv hMask⟩,
      ⟨⟨rfl, rfl, rfl⟩, ev_validate_bvp1_wp bvpropHostEnv hBvVal hRd⟩,
      ⟨⟨rfl, rfl, rfl⟩, ev_load_bvm1_wp bvpropHostEnv hRd hMask⟩,
      ⟨⟨rfl, rfl, rfl⟩, ev_bv_bin_wp bvpropHostEnv hMask⟩,
      ⟨⟨rfl, rfl, rfl⟩, ev_bv_un_wp bvpropHostEnv hMask (bvpropHostEnv_row 6 _)
        (bvpropHostEnv_row 7 _) hAshr (bvpropHostEnv_row 9 _) (bvpropHostEnv_row 10 _)
        (bvpropHostEnv_row 11 _)⟩,
      ⟨⟨rfl, rfl, rfl⟩, ev_node_bv_wp bvpropHostEnv hRd hMask (bvpropHostEnv_row 14 _)
        (bvpropHostEnv_row 15 _) hAshr⟩,
      ⟨⟨rfl, rfl, rfl⟩, ev_node_bool_wp bvpropHostEnv hRd⟩,
      ⟨⟨rfl, rfl, rfl⟩, ev_node_val_wp bvpropHostEnv hRd (bvpropHostEnv_row 16 _)
        (bvpropHostEnv_row 17 _)⟩,
      ⟨⟨rfl, rfl, rfl⟩, bvp1_eval_model_bytes_wp bvpropHostEnv (bvpropHostEnv_row 12 _) hRd
        (bvpropHostEnv_row 13 _) (bvpropHostEnv_row 18 _)⟩,
      ⟨⟨rfl, rfl, rfl⟩, ev_copy_bytes_wp bvpropHostEnv⟩,
      ⟨⟨rfl, rfl, rfl⟩, bvprop_solve_bytes_wp bvpropHostEnv (bvpropHostEnv_row 20 _)
        (bvpropHostEnv_row 22 _) (bvpropHostEnv_row 19 _)⟩,
      trivial⟩
  have hDefined : TableImpl bvpropHostEnv bvpropHostModule.fns
      (Spec.Validate.specs ++ bvpropHostOnlySpecs) :=
    TableImpl.append_sigs hVal Bitblast.Proofs.Validate.specs_sigs hHostOnly
  have hSigsDef : (Spec.Validate.specs ++ bvpropHostOnlySpecs).map SpecEntry.sig =
      bvpropHostModule.fns.map Fn.sig := by
    simp only [bvpropHostModule, List.map_append, Bitblast.Proofs.Validate.specs_sigs]; congr 1
  exact Env.ofTable_moduleOk bvpropHostModule_checkAcyclic
    (allFns_of_forall bvpropHostModule.fns bvpropHostModule_wf)
    (tableImpl_append_trailing_sigs hSigsDef hDefined)

/-! ## 5. Closed Linked Wasm+C0 `ModuleOk` (`bvpropLinked_moduleOk`) -/

/-- Acyclic Wasm guest `ModuleOk` & `WasmSandboxEnv` embedding for any validated lowered Wasm
guest module (`<= std3`). -/
public theorem bvprop_wasm_guest_moduleOk {wm : WModule} (hv : validateModule wm = true)
    (haux : wm.auxBytes = 0) (topoMod : Module)
    (hsub : ∀ f ∈ topoMod.fns, f ∈ (lowerModule wm).fns)
    (hacyc : topoMod.checkAcyclic = true)
    (hext : topoMod.externs = []) (hexits : topoMod.exits = []) :
    let bot : Env := fun _ _ _ _ _ _ _ => False
    let Γg := Env.sccStep topoMod (Env.semScc topoMod bot) bot
    ModuleOk Γg topoMod ∧
      ∀ i, ((WasmSandboxEnv wm i).restrict (topoMod.fns.map Fn.sig)).le
        (Env.ofModule topoMod Γg) :=
  wasm_guest_moduleOk_of_acyclic hv haux topoMod hsub hacyc hext hexits

private theorem bvpropHostEnv_guest_elim :
    ∀ xs m Q X,
      bvpropHostEnv "bvprop_wasm_solve" [i64, i64, i32, i32, i32] [i32, i64, i32] xs m Q X →
      wasmI32x3GuestSpec xs m Q X :=
  fun _ _ _ _ h =>
    let ⟨mb, ml, mc, R, hi, hp⟩ :=
      env_ofTable_elim_exact (e := bvpropGuestRow)
        (List.mem_append_right _ List.mem_cons_self) bvpropFullSpecs_nodup h
    ⟨mb, ml, mc, R, hi, hp⟩

public theorem bvprop_wasmSandboxEnv_satisfies_extern (wm : WModule) {wf : WFunc}
    (hwf : wf ∈ wm.funcs) (hnm : wf.name = "bvprop_wasm_solve")
    (hmem : wm.memory.isSome = true)
    (hty : (wm.types[wf.typeIdx]?).getD {} =
      { params := [WValTy.i32, WValTy.i32, WValTy.i32], results := [WValTy.i32] })
    {xs : Tup Val [i64, i64, i32, i32, i32]} {m : Mem 64}
    {Q : Post [i32, i64, i32]} {X : XPost}
    (hspec : wasmI32x3GuestSpec xs m Q X) :
    WasmSandboxEnv wm xs.2.1.toNat "bvprop_wasm_solve"
      [i64, i64, i32, i32, i32] [i32, i64, i32] xs m Q X :=
  wasmI32x3GuestSpec_to_sandbox hwf hnm hmem hty hspec

/-- Computable guest-linkability predicate for `bvprop` Wasm guests. -/
public def checkBvpropGuestLinkable (wm : WModule) (guestFns : List Fn) : Bool :=
  checkWasmI32x3GuestLinkable bvpropHostModule "bvprop_wasm_solve" wm guestFns

/-- Linked semantic environment for `(topoGuestMod guestFns).link bvpropHostModule`. -/
public def bvpropLinkedEnv (guestFns : List Fn) : Env :=
  wasmLinkedGuestHostEnv bvpropHostModule bvpropHostEnv guestFns

/-- Closed linked Wasm+C0 `ModuleOk` theorem on `(topoGuestMod qm.fns).link bvpropHostModule`
(definitionally equal to `Host.linkGuestWithHost qm.fns`), discharging `bvprop_wasm_extern` for
ANY `decodeNormalizeAndLowerWasm`-validated Wasm guest (`<= std3`, `0` solver WP LOC). -/
public theorem bvpropLinked_moduleOk {bs : ByteArray} {wm : WModule} {qm : Module}
    (hlow : decodeNormalizeAndLowerWasm GuestBytes.bvpropWNormCfg bs = .ok (wm, qm))
    (hchk : checkBvpropGuestLinkable wm qm.fns = true) :
    ModuleOk (bvpropLinkedEnv qm.fns) ((topoGuestMod qm.fns).link bvpropHostModule) :=
  wasmLinkedGuestHost_moduleOk bvpropHostModule_ok rfl rfl bvpropHostEnv_guest_elim
    (decodeNormalizeAndLowerWasm_ok hlow).1 (decodeNormalizeAndLowerWasm_ok hlow).2
    (decodeNormalizeAndLowerWasm_auxBytes_of_false rfl hlow) hchk

private theorem linkGuestWithHost_eq_link (guestFns : List Fn) :
    linkGuestWithHost guestFns = (topoGuestMod guestFns).link bvpropHostModule := by
  dsimp only [linkGuestWithHost, Module.link, topoGuestMod, wasmTopoGuestMod, topoSortFns,
    bvpropHostModule]
  rw [List.append_assoc, List.nil_append]

/-- Concrete closed `ModuleOk` instantiation for `Host.linkGuestWithHost` on
`GuestBytes.validLoweredRes` (`validBvPropWasmBytes`, `<= std3`). -/
public theorem validBvpropLinked_moduleOk {wm : WModule} {qm : Module}
    (hlow : GuestBytes.validLoweredRes = .ok (wm, qm))
    (hchk : checkBvpropGuestLinkable wm qm.fns = true) :
    ModuleOk (bvpropLinkedEnv qm.fns) (linkGuestWithHost qm.fns) := by
  obtain ⟨hv, hqmEq⟩ := GuestBytes.valid_decodeNormalizeAndLowerWasm_ok hlow
  rw [linkGuestWithHost_eq_link]
  exact wasmLinkedGuestHost_moduleOk bvpropHostModule_ok rfl rfl bvpropHostEnv_guest_elim
    hv hqmEq (GuestBytes.valid_decodeNormalizeAndLowerWasm_auxBytes hlow) hchk

/-- Concrete closed `ModuleOk` instantiation for `Host.linkGuestWithHost` on
`GuestBytes.hostileLoweredRes` (`hostileBvPropWasmBytes`, `<= std3`). -/
public theorem hostileBvpropLinked_moduleOk {wm : WModule} {qm : Module}
    (hlow : GuestBytes.hostileLoweredRes = .ok (wm, qm))
    (hchk : checkBvpropGuestLinkable wm qm.fns = true) :
    ModuleOk (bvpropLinkedEnv qm.fns) (linkGuestWithHost qm.fns) := by
  obtain ⟨hv, hqmEq⟩ := GuestBytes.hostile_decodeNormalizeAndLowerWasm_ok hlow
  rw [linkGuestWithHost_eq_link]
  exact wasmLinkedGuestHost_moduleOk bvpropHostModule_ok rfl rfl bvpropHostEnv_guest_elim
    hv hqmEq (GuestBytes.hostile_decodeNormalizeAndLowerWasm_auxBytes hlow) hchk

end LeanQbe.T.Examples.Bitblast.PropSls
