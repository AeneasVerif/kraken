/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import LeanQbe.T.Logic.CanonicalEnv
public import LeanQbe.T.Logic.Bytes
public import LeanQbe.T.Examples.Vibesat.Sls.Src
public import LeanQbe.T.Examples.Vibesat.Sls.Spec
public import LeanQbe.T.Examples.Kissat.Spec.Arena
public import LeanQbe.T.Examples.Vibesat.Spec.XorGaussWasm
import LeanQbe.T.Examples.Kissat.Proofs.Common.BitVec
import LeanQbe.T.Logic.FrameCalc.HeadRules
import LeanQbe.T.Logic.FrameCalc.Std.BytesLemmas
import LeanQbe.T.Logic.ControlComb
set_option autoImplicit false
namespace LeanQbe.T.Examples.Vibesat.Sls.Proofs
open Std.Internal.Sat Std.ExtHashMap LeanQbe.T LeanQbe.T.Wasm LeanQbe.T.FC FC.Head
  LeanQbe.T.Examples.Kissat.Ref LeanQbe.T.Examples.Kissat.Spec LeanQbe.T.Examples.Kissat.Spec.Arena
  LeanQbe.T.Examples.Kissat.Spec.Dense LeanQbe.T.Examples.Kissat.Spec.Search
  LeanQbe.T.Examples.Kissat.Proofs.Common LeanQbe.T.Examples.Vibesat.Spec
  LeanQbe.T.Examples.Vibesat.Spec.XorGaussWasm LeanQbe.T.Examples.Vibesat.Sls.Src
  LeanQbe.T.Examples.Vibesat.Sls.Spec
public theorem bv64_shl1_toNat (a : BitVec 64) (h : 2 * a.toNat < 2 ^ 64) :
    (a <<< 1#64).toNat = 2 * a.toNat := by
  change (a <<< (1 : Nat)).toNat = 2 * a.toNat
  rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.pow_one, Nat.mul_comm, Nat.mod_eq_of_lt h]
private theorem leTr {a b c : Nat} (h1 : a ≤ b) (h2 : b ≤ c) : a ≤ c := Nat.le_trans h1 h2
private theorem ltTr {a b c : Nat} (h1 : a < b) (h2 : b < c) : a < c := Nat.lt_trans h1 h2
private theorem ltT {a b c : Nat} (h1 : a < b) (h2 : b ≤ c) : a < c := Nat.lt_of_lt_of_le h1 h2
private theorem leT {a b c : Nat} (h1 : a ≤ b) (h2 : b < c) : a < c := Nat.lt_of_le_of_lt h1 h2
private theorem z32 (x : BitVec 32) : (x.setWidth 64).toNat < 2 ^ 32 :=
  bv32_setWidth64_toNat x ▸ x.isLt
private theorem add32 {a b : BitVec 64} (ha : a.toNat < 2 ^ 32) (hb : b.toNat < 2 ^ 32) : (a +
    b).toNat = a.toNat + b.toNat := bv64_add_toNat (ltTr (Nat.add_lt_add ha hb) (by decide))
private theorem add3b {c x : BitVec 64} (hc : c.toNat < 2 ^ 32) (hx : x.toNat < 2 ^ 32) : (c + 3#64
    + x).toNat = c.toNat + 3 + x.toNat :=
  have h3 : (c + 3#64).toNat = c.toNat + 3 := add32 hc (by decide)
  (bv64_add_toNat (h3.symm ▸ ltTr (Nat.add_lt_add (Nat.add_lt_add_right hc 3) hx)
    (by decide))).trans (congrArg (· + x.toNat) h3)
private theorem shl2 {x : BitVec 64} (h : 4 * x.toNat < 2 ^ 64) : (x <<< (2 : Nat)).toNat = 4 *
    x.toNat := by rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mul_comm, Nat.mod_eq_of_lt h]
private theorem lshr2 (x : BitVec 64) : (x >>> (2 : Nat)).toNat = x.toNat / 4 :=
  (BitVec.toNat_ushiftRight x 2).trans (Nat.shiftRight_eq_div_pow x.toNat 2)
private theorem mul21 (n : Nat) : 2 * n + n = 3 * n := (Nat.succ_mul 2 n).symm
private theorem incS {i : BitVec 64} {b : Nat} (hlt : i.toNat < b) (hb : b < 2 ^ 32) : b - (i +
    1#64).toNat < b - i.toNat ∧ (i + 1#64).toNat ≤ b :=
  have h1 : (i + 1#64).toNat = i.toNat + 1 := add32 (ltTr hlt hb) (by decide)
  ⟨h1 ▸ Nat.sub_lt_sub_left hlt (Nat.lt_succ_self _), h1 ▸ hlt⟩
private theorem maskLo {x : BitVec 64} {k a : Nat} (hk : k ≤ 63) (h : a + (2 ^ k - 1) ≤ x.toNat) :
    a ≤ (x &&& ~~~(BitVec.ofNat 64 (2 ^ k - 1))).toNat := bv64_and_not_pow2_sub1_toNat k hk x ▸
  leTr (Nat.le_sub_of_add_le h)
    (Nat.sub_le_sub_left (Nat.le_sub_one_of_lt (Nat.mod_lt _ (Nat.two_pow_pos k))) _)
private theorem maskHi {x : BitVec 64} {k : Nat} (hk : k ≤ 63) : (x &&& ~~~(BitVec.ofNat 64
    (2 ^ k - 1))).toNat ≤ x.toNat := bv64_and_not_pow2_sub1_toNat k hk x ▸ Nat.sub_le _ _
private theorem addr1 {b idx : BitVec 64} {n : Nat} (hn : idx.toNat = n) : b + idx = b +
    BitVec.ofNat 64 (i8.bytes * n) := congrArg (b + ·) <| BitVec.eq_of_toNat_eq <| by
  rw [show i8.bytes = 1 from rfl, Nat.one_mul, BitVec.toNat_ofNat, ← hn, Nat.mod_eq_of_lt idx.isLt]
private theorem addr4 {b idx : BitVec 64} {n : Nat} (hn : idx.toNat = n) : b + idx * 4#64 = b +
    BitVec.ofNat 64 (i32.bytes * n) := congrArg (b + ·) <| BitVec.eq_of_toNat_eq <| by
  rw [show i32.bytes = 4 from rfl, BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by decide : 4 < 2 ^ 64), hn, Nat.mul_comm]
private theorem kstep {p k sz lim mb : Nat} (hk : k < sz) (hpn : p + 4 * (1 + sz) ≤ lim)
    (hl : lim ≤ mb) : p + 4 + 4 * k + 4 ≤ mb := by
  have hs : 4 + 4 * k + 4 ≤ 4 * (1 + sz) := by
    rw [Nat.mul_add, Nat.mul_one, Nat.add_assoc, Nat.add_comm (4 * k) 4, ← Nat.add_assoc,
      Nat.add_assoc, Nat.add_comm 4 (4 * k), ← Nat.mul_succ]
    exact Nat.add_le_add_left (Nat.mul_le_mul_left 4 (Nat.succ_le_of_lt hk)) 4
  exact leTr (by rw [Nat.add_assoc, Nat.add_assoc]; exact Nat.add_le_add_left hs _) (leTr hpn hl)
private def SlsWMem (hp : BitVec 64) (h : FullHdr) (vs : ArrVals) (memBase memBytes : BitVec 64)
    (R : Mem 64 → Prop) (m : Mem 64) : Prop := ∃ w : List UInt8, w.length = memBytes.toNat ∧
  (bytes memBase w ⋆ ((Eq (h.At hp) ⋆ ArrSet h slsExportArrs vs) ⋆ R)) m
private theorem se_l {P S : Mem 64 → Prop} {t : Ty} {a : BitVec 64} {v : Val t} {m : Mem 64}
    (hm : (P ⋆ S) m) (hl : ∀ {m1}, P m1 → loadVal m1 t a = some v) : loadVal m t a = some v :=
  let ⟨_, hp1, h1⟩ := sep_extract_eq2 hm; loadVal_frame h1 (hl hp1)
private theorem se_r {P S : Mem 64 → Prop} {t : Ty} {a : BitVec 64} {v : Val t} {m : Mem 64} (hm :
    (P ⋆ S) m) (hl : ∀ {m1}, S m1 → loadVal m1 t a = some v) : loadVal m t a = some v := se_l
    (sep_comm P S ▸ hm) hl
private theorem se_a {t : Ty} {b : BitVec 64} {xs : List (Val t)} {i : Nat} {m : Mem 64} (hi : i <
    xs.length) (hb : t.bytes ≤ 2 ^ 64) (ha : array (t := t) b xs m) : loadVal m t (b + BitVec.ofNat
    64 (t.bytes * i)) = some (xs[i]'hi) := loadVal_array hb hi ((sep_emp (array (t := t) b xs)).symm
    ▸ ha)
private theorem sep_bub (A B C : Mem 64 → Prop) : A ⋆ (B ⋆ C) = B ⋆ (A ⋆ C) :=
  (sep_assoc A B C).symm.trans ((congrArg (· ⋆ C) (sep_comm A B)).trans (sep_assoc B A C))
section Kit
variable {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
  {hp memBase memBytes : BitVec 64} {h : FullHdr} {vs : ArrVals} {R : Mem 64 → Prop}
private theorem sA {n : Nat} {a b : Arg Val (.bits n)} {k : K1 rs (.bits n)} (hk : wp Γ Q X
    (k (a.val + b.val, ())) m) : wp Γ Q X (.let_ (Op.mk (.add (.bits n)) (a, b, ())) k) m :=
  head_wp_add rfl rfl hk
private theorem sZ8 {a : Arg Val i8} {k : K1 rs i32} (hk : wp Γ Q X (k (a.val.setWidth 32, ())) m) :
    wp Γ Q X (.let_ (Op.mk (.zext 8 32) (a, ())) k) m := head_wp_zext rfl (by decide) hk
private theorem sZ {a : Arg Val i32} {k : K1 rs i64} (hk : wp Γ Q X (k (a.val.setWidth 64, ())) m) :
    wp Γ Q X (.let_ (Op.mk (.zext 32 64) (a, ())) k) m := head_wp_zext rfl (by decide) hk
private theorem sT {a : Arg Val i64} {k : K1 rs i32} (hk : wp Γ Q X (k (a.val.setWidth 32, ())) m) :
    wp Γ Q X (.let_ (Op.mk (.trunc 64 32) (a, ())) k) m := head_wp_trunc rfl (by decide) hk
private theorem sJ {ts : List Ty} {L : Cont ts} {args : Tup (Arg Val) ts} (hk : L (vals args) m) :
    wp Γ Q X (.jump L args) m := head_wp_jump rfl rfl hk
private theorem sHdr {val : BitVec 64} {off : Nat} {k : Val i64 → Expr Val Cont rs} (hoff : off + 8
    ≤ 1152) (hs : (h.toBytes.drop off).take 8 = Int.toBytes 8 val.toInt) (hm : SlsWMem hp h vs
    memBase memBytes R m) (hk : wp Γ Q X (k val) m) : wp Γ Q X (.let_ (Op.mk (.add i64) (.var hp,
      .imm (BitVec.ofNat 64 off), ())) fun p => .load i64 (.var p.1) k) m :=
  let ⟨_, _, hwm⟩ := hm; sA <| head_wp_load rfl (se_r hwm fun h1 => se_l h1 fun h2 => se_l h2
    fun hh => by
      have hbl := FullHdr.toBytes_length h
      have hsp := bytes_slice hp h.toBytes off 8 (hbl.symm ▸ hoff) (hbl.symm ▸ (by decide))
      rw [hs] at hsp; have hm1 : bytes hp h.toBytes _ := hh; rw [hsp] at hm1
      exact loadVal_cell64 hm1) hk
private theorem sIn {t : Ty} {a : BitVec 64} {v : Val t} (hm : SlsWMem hp h vs memBase memBytes R m)
    (hl : ∀ {m1}, ArrSet h slsExportArrs vs m1 → loadVal m1 t a = some v) : loadVal m t a =
    some v := let ⟨_, _, hwm⟩ := hm; se_r hwm fun h1 => se_l h1 fun h2 => se_r h2 hl
private theorem sLd8 {base idx : BitVec 64} {v : Val i8} {n : Nat} {k : Val i8 → Expr Val Cont rs}
    (hn : idx.toNat = n) (hv : loadVal m i8 (base + BitVec.ofNat 64 (i8.bytes * n)) = some v)
    (hk : ∀ v, wp Γ Q X (k v) m) : wp Γ Q X (.let_ (Op.mk (.add i64) (.var base, .var idx, ()))
      fun p => .load i8 (.var p.1) k) m := sA <| head_wp_load rfl (addr1 hn ▸ hv) (hk _)
private theorem sLd32 {base idx : BitVec 64} {v : Val i32} {n : Nat} {k : Val i32 → Expr Val Cont
    rs} (hn : idx.toNat = n) (hv : loadVal m i32 (base + BitVec.ofNat 64 (i32.bytes * n)) = some v)
    (hk : ∀ v, wp Γ Q X (k v) m) : wp Γ Q X (.let_ (Op.mk (.mul i64) (.var idx, .imm 4#64, ()))
      fun o => .let_ (Op.mk (.add i64) (.var base, .var o.1, ())) fun p => .load i32 (.var p.1) k)
    m := head_wp_mul rfl rfl <| sA <| head_wp_load rfl (addr4 hn ▸ hv) (hk _)
private theorem sWr8 {off : BitVec 64} {v : Arg Val i32} {k : Tup Val [] → Expr Val Cont rs}
    (hWr : Γ.Has "vg_wr8" vgWr8Spec) (hmb : memBytes.toNat < 2 ^ 32) (hoff : off.toNat + 1 ≤
    memBytes.toNat) (hm : SlsWMem hp h vs memBase memBytes R m) (hk : ∀ m', SlsWMem hp h vs memBase
    memBytes R m' → wp Γ Q X (k ()) m') : wp Γ Q X (.call (as := [i64, i64, i32]) (bs := [])
    "vg_wr8" (.var memBase, .var off, v, ()) k) m := let ⟨w, hw, hwm⟩ := hm; head_wp_call rfl <|
  hWr (memBase, off, v.val, ()) m _ X ⟨w, _, hw.symm ▸ hoff, hw.symm ▸ ltTr hmb (by decide), hwm,
    fun w' m' hw' _ _ hwm' => hk m' ⟨w', hw'.trans hw, hwm'⟩⟩
private theorem sWr32 {off : BitVec 64} {v : Arg Val i32} {k : Tup Val [] → Expr Val Cont rs}
    (hWr : Γ.Has "vg_wr32" vgWr32Spec) (hmb : memBytes.toNat < 2 ^ 32) (hoff : off.toNat + 4 ≤
    memBytes.toNat) (hm : SlsWMem hp h vs memBase memBytes R m) (hk : ∀ m', SlsWMem hp h vs memBase
    memBytes R m' → wp Γ Q X (k ()) m') : wp Γ Q X (.call (as := [i64, i64, i32]) (bs := [])
    "vg_wr32" (.var memBase, .var off, v, ()) k) m := let ⟨w, hw, hwm⟩ := hm; head_wp_call rfl <|
  hWr (memBase, off, v.val, ()) m _ X ⟨w, _, hw.symm ▸ hoff, hw.symm ▸ ltTr hmb (by decide), hwm,
    fun w' m' hw' _ _ hwm' => hk m' ⟨w', hw'.trans hw, hwm'⟩⟩
private theorem sWrH {c v : BitVec 64} {k : Tup Val [] → Expr Val Cont rs}
    (hWr : Γ.Has "vg_wr32" vgWr32Spec) (hmb : memBytes.toNat < 2 ^ 32) (h16 : 16416 ≤
    memBytes.toNat) (hc : (16384#64 + c).toNat + 4 ≤ 16416) (hm : SlsWMem hp h vs memBase
    memBytes R m) (hk : ∀ m', SlsWMem hp h vs memBase memBytes R m' → wp Γ Q X (k ()) m') :
    wp Γ Q X (.let_ (Op.mk (.add i64) (.imm 16384#64, .imm c, ())) fun p => .let_ (Op.mk
      (.trunc 64 32) (.var v, ())) fun t => .call (as := [i64, i64, i32]) (bs := []) "vg_wr32"
      (.var memBase, .var p.1, .var t.1, ()) k) m := sA <| sT <| sWr32 hWr hmb (leTr hc h16) hm hk
private theorem sCmp {o : CmpOp} {n : Nat} {va vb : BitVec n} {e₁ e₂ : Expr Val Cont rs} (h₁ :
    o.evalBits va vb = true → wp Γ Q X e₁ m) (h₂ : o.evalBits va vb = false → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ (Op.mk (.cmp o (.bits n) .bool rfl) (.var va, .var vb, ())) fun c =>
      .jnz (.var c.1) e₁ e₂) m := head_wp_cmp_bits rfl rfl <| head_wp_jnz rfl h₁ h₂
private theorem sUlt {n : Nat} {va vb : BitVec n} {e₁ e₂ : Expr Val Cont rs} (h₁ : va.toNat <
    vb.toNat → wp Γ Q X e₁ m) (h₂ : ¬ va.toNat < vb.toNat → wp Γ Q X e₂ m) : wp Γ Q X (.let_ (Op.mk
      (.cmp .ult (.bits n) .bool rfl) (.var va, .var vb, ())) fun c => .jnz (.var c.1) e₁ e₂) m :=
  sCmp (fun t => h₁ (of_decide_eq_true t)) (fun f => h₂ (of_decide_eq_false f))
private theorem sUle {n : Nat} {va vb : BitVec n} {e₁ e₂ : Expr Val Cont rs} (h₁ : va.toNat ≤
    vb.toNat → wp Γ Q X e₁ m) (h₂ : ¬ va.toNat ≤ vb.toNat → wp Γ Q X e₂ m) : wp Γ Q X (.let_ (Op.mk
      (.cmp .ule (.bits n) .bool rfl) (.var va, .var vb, ())) fun c => .jnz (.var c.1) e₁ e₂) m :=
  sCmp (fun t => h₁ (of_decide_eq_true t)) (fun f => h₂ (of_decide_eq_false f))
private theorem sI8 {o : CmpOp} {v : BitVec 8} {e₁ e₂ : Expr Val Cont rs} (h₁ : wp Γ Q X e₁ m)
    (h₂ : wp Γ Q X e₂ m) : wp Γ Q X (.let_ (Op.mk (.trunc 32 8) (.imm 0#32, ())) fun p0 => .let_
      (Op.mk (.sext 8 32) (.var v, ())) fun sv => .let_ (Op.mk (.sext 8 32) (.var p0.1, ())) fun s0
      => .let_ (Op.mk (.cmp o i32 .bool rfl) (.var sv.1, .var s0.1, ())) fun c => .jnz (.var c.1) e₁
      e₂) m := head_wp_trunc rfl (by decide) <| head_wp_sext rfl (by decide) <|
    head_wp_sext rfl (by decide) <| sCmp (fun _ => h₁) (fun _ => h₂)
private theorem sShl {x : BitVec 64} {c : BitVec 32} (n : Nat) (hc : (BitVec.signExtend 64
    c).toNat % 64 = n) {k : Tup Val [i64] → Expr Val Cont rs} (h : wp Γ Q X (k (x <<< n, ())) m) :
    wp Γ Q X (.let_ (Op.mk (.sext 32 64) (.imm c, ())) fun s => .let_ (Op.mk (.shl i64) (.var x,
      .var s.1, ())) k) m := head_wp_sext rfl (by decide) <| head_wp_shl_imm rfl hc h
private theorem sJ2 {P : Mem 64 → Prop} {lim : BitVec 64} {body : Tup Val [i64, i64] → Expr Val
    Cont rs} {rest : Tup Cont [[i64, i64]] → Expr Val Cont rs} (hb : ∀ p nb m', p.toNat ≤ lim.toNat
    → P m' → wp Γ Q X (body (p, nb, ())) m') (hr : ∀ (J : Cont [i64, i64]), (∀ p nb m', p.toNat ≤
    lim.toNat → P m' → J (p, nb, ()) m') → wp Γ Q X (rest (J, ())) m) : wp Γ Q X (.group (fun _ =>
    Blocks.cons body Blocks.nil) rest) m := wp_join_group (ts := [i64, i64]) (fun x m' =>
      x.1.toNat ≤ lim.toNat ∧ P m') (fun _ ⟨p, nb, ⟨⟩⟩ m' ⟨hp', hm'⟩ => by
        rw [Blocks.get_here]; exact hb p nb m' hp' hm')
    (fun J hJ => hr J fun p nb m' hp' hm' => hJ (p, nb, ()) m' ⟨hp', hm'⟩)
private theorem sLp1 {P : Mem 64 → Prop} (bound : Nat) {body : Tup Cont [[i64]] → Tup Val [i64] →
    Expr Val Cont rs} {init : Tup Cont [[i64]] → Expr Val Cont rs} (hi : ∀ (J : Cont [i64]),
      (∀ i m', i.toNat ≤ bound → P m' → J (i, ()) m') → wp Γ Q X (init (J, ())) m)
    (hb : ∀ (J : Cont [i64]) (i : BitVec 64) (m' : Mem 64), i.toNat ≤ bound → P m' → (∀ i' m'',
      bound - i'.toNat < bound - i.toNat → i'.toNat ≤ bound → P m'' → J (i', ()) m'') → wp Γ Q X
      (body (J, ()) (i, ())) m') : wp Γ Q X (.group (fun Js => Blocks.cons (body Js) Blocks.nil)
      init) m := wp_loop_inv (ts := [i64]) (fun x m' => x.1.toNat ≤ bound ∧ P m')
    (fun x _ => bound - x.1.toNat) (fun J hJ => hi J fun i m' hi' hm' => hJ (i, ()) m' ⟨hi', hm'⟩)
    (fun J ⟨i, ⟨⟩⟩ m' ⟨hi', hm'⟩ hJ => by
      rw [Blocks.get_here]
      exact hb J i m' hi' hm' fun i' m'' hlt hi'' hm'' => hJ (i', ()) m'' hlt ⟨hi'', hm''⟩)
end Kit
public theorem vibesat_sls_export_vsl1_wp (Γ : Env)
    (hArenaNext : Γ.Has "kissat_arena_next" arenaNextSpec)
    (hWr32 : Γ.Has "vg_wr32" vgWr32Spec) (hWr16 : Γ.Has "vg_wr16" vgWr16Spec)
    (hWr8 : Γ.Has "vg_wr8" vgWr8Spec) :
    ∀ a m Q X, slsExportVsl1Spec a m Q X → Func.wp Γ vibesat_sls_export_vsl1_body a m Q X := by
  rintro ⟨hp, memBase, memBytes, ⟨⟩⟩ m Q X ⟨h, vs, wmem, R, hb, hlen, hwlen, hmb_lt, hm_raw, hQ⟩
  have hvl := hlen .values (by decide); have hpl := hlen .phases (by decide)
  have hwl := hlen .watch_vec (by decide); have hal := hlen .arena (by decide)
  have hsl := hlen .watch_stk (by decide)
  dsimp only [expectedArrLen, ArrVals.get] at hvl hpl hwl hal hsl
  have hArOk : ArenaOk h vs.arena := ⟨hb.dense.arena_len_le, hal, ltTr hb.dense.arena_cap_lt
    (by decide)⟩; have hwl30 : h.wlen.toNat < 2 ^ 30 := leT hb.dense.wlen_le (ltTr hb.dense.wcap_lt
    (by decide)); let M := SlsWMem hp h vs memBase memBytes R
  have hm0 : M m := ⟨wmem, hwlen, by rw [← sep_assoc, sep_comm (bytes memBase wmem)]; exact hm_raw⟩
  have lv : ∀ {m'} (_ : M m') {n} (hn : n < vs.values.length), loadVal m' i8 (h.values +
      BitVec.ofNat 64 (i8.bytes * n)) = some (vs.values[n]'hn) := fun hm _ hn => sIn hm fun h3 =>
    se_l h3 fun ha => se_a hn (by decide) ha
  have la : ∀ {m'} (_ : M m') {n} (hn : n < vs.arena.length), loadVal m' i32 (h.arena +
      BitVec.ofNat 64 (i32.bytes * n)) = some (vs.arena[n]'hn) := fun hm _ hn => sIn hm fun h3 =>
    se_r h3 fun h4 => se_r h4 fun h5 => se_r h5 fun h6 => se_l h6 fun ha => se_a hn (by decide) ha
  have rf : ∀ m', M m' → wp Γ Q X (.ret (.imm false, .imm 0#32, .imm 0#32, ())) m' := fun _
    ⟨w', hw', hwm'⟩ => head_wp_ret rfl <| hQ false 0#32 0#32 w' _ hw' <| by
      rw [← sep_assoc, sep_comm (bytes memBase w')] at hwm'; exact hwm'
  show wp Γ Q X (@vibesat_sls_export_vsl1_body Val Cont (hp, memBase, memBytes, ())) m
  dsimp only [vibesat_sls_export_vsl1_body]
  refine sHdr (by decide) h.slice_cur_vars hm0 <| head_wp_cmp_eq rfl rfl <| head_wp_jnz rfl
    (fun _ => rf m hm0) fun _ => head_wp_cmp_ugt rfl rfl <| head_wp_jnz rfl (fun _ => rf m hm0)
    fun hmv_g => sHdr (by decide) h.slice_max_vars hm0 <| sCmp (fun _ => rf m hm0) fun hmv_m => ?_
  have hmv64k : h.cur_vars.toNat ≤ 65536 := Nat.le_of_not_lt (of_decide_eq_false hmv_g)
  have hmvMax : h.cur_vars.toNat ≤ h.max_vars.toNat := Nat.le_of_not_lt (of_decide_eq_false hmv_m)
  have hnl : (h.cur_vars <<< (1 : Nat)).toNat = 2 * h.cur_vars.toNat := bv64_shl1_toNat _ (leT
    (Nat.mul_le_mul_left 2 hmv64k) (by decide)); have hnl32 : (h.cur_vars <<< (1 : Nat)).toNat < 2 ^
    32 := hnl.symm ▸ leT (Nat.mul_le_mul_left 2 hmv64k) (by decide)
  have h3mv : ((h.cur_vars <<< (1 : Nat)) + h.cur_vars).toNat = 3 * h.cur_vars.toNat :=
    (add32 hnl32 (leT hmv64k (by decide))).trans (hnl.symm ▸ mul21 _)
  have h3mv3 : ((h.cur_vars <<< (1 : Nat)) + h.cur_vars + 3#64).toNat = 3 * h.cur_vars.toNat + 3 :=
    (add32 (h3mv.symm ▸ leT (Nat.mul_le_mul_left 3 hmv64k) (by decide)) (by decide)).trans
      (congrArg (· + 3) h3mv)
  let vpB : BitVec 64 := (h.cur_vars <<< (1 : Nat) + h.cur_vars + 3#64) &&& ~~~3#64
  have hvp_lo : 3 * h.cur_vars.toNat ≤ vpB.toNat := maskLo (k := 2) (by decide) (h3mv3.symm ▸
    Nat.le_refl _); have hvp_hi : vpB.toNat ≤ 3 * 65536 + 3 := leTr (h3mv3 ▸ maskHi (k := 2)
    (by decide)) (Nat.add_le_add_right (Nat.mul_le_mul_left 3 hmv64k) 3)
  let clsOff : BitVec 64 := (16384#64 + 32#64) + vpB
  have hclsOff : clsOff.toNat = 16416 + vpB.toNat := add32 (by decide) (leT hvp_hi (by decide))
  have hcls32 : clsOff.toNat < 2 ^ 32 := hclsOff.symm ▸ leT (Nat.add_le_add_left hvp_hi 16416)
    (by decide); refine sShl 1 (by decide) <| sA <| sA <| sA <| head_wp_not_bits rfl <|
    head_wp_and rfl rfl <| sA <| sA <| sCmp (fun _ => rf m hm0) fun hcls_ge => ?_
  have hcls_lt : clsOff.toNat + 8192 < memBytes.toNat := (add32 hcls32 (by decide) :
    (clsOff + 8192#64).toNat = _) ▸ Nat.lt_of_not_ge (of_decide_eq_false hcls_ge)
  have hcls_mb : clsOff.toNat ≤ memBytes.toNat := Nat.le_of_lt (leT (Nat.le_add_right _ 8192)
    hcls_lt); have h16k : 16416 ≤ memBytes.toNat := leTr (hclsOff.symm ▸ Nat.le_add_right 16416 _)
    hcls_mb; let lim : BitVec 64 := (clsOff + ((memBytes - clsOff) >>> (2 : Nat))) &&& ~~~7#64
  have hshr_eq : ((memBytes - clsOff) >>> (2 : Nat)).toNat = (memBytes.toNat - clsOff.toNat) / 4 :=
    (lshr2 _).trans (congrArg (· / 4) (bv64_sub_toNat hcls_mb))
  have hcs_le : clsOff.toNat + ((memBytes - clsOff) >>> (2 : Nat)).toNat ≤ memBytes.toNat := leTr
    (Nat.add_le_add_left (hshr_eq.symm ▸ Nat.div_le_self _ 4) _) (Nat.le_of_eq (Nat.add_sub_of_le
      hcls_mb))
  have hcs_eq : (clsOff + ((memBytes - clsOff) >>> (2 : Nat))).toNat = clsOff.toNat + ((memBytes -
    clsOff) >>> (2 : Nat)).toNat := bv64_add_toNat (leT hcs_le (ltTr hmb_lt (by decide)))
  have hlim_lo : clsOff.toNat ≤ lim.toNat := maskLo (k := 3) (by decide) (hcs_eq.symm ▸
    Nat.add_le_add_left (leTr (by decide : 7 ≤ 2048) (hshr_eq.symm ▸ Nat.div_le_div_right (c := 4)
      (Nat.le_sub_of_add_le (Nat.le_of_lt (Nat.add_comm 8192 _ ▸ hcls_lt))))) _)
  have hlim_hi : lim.toNat ≤ memBytes.toNat := leTr (hcs_eq ▸ maskHi (k := 3) (by decide)) hcs_le
  have hadd16 : ∀ {x : BitVec 64}, x.toNat < vpB.toNat → ((16384#64 + 32#64) + x).toNat + 1 ≤
      memBytes.toNat := fun {x} hx =>
    (add32 (a := 16384#64 + 32#64) (b := x) (by decide) (ltTr hx (leT hvp_hi (by decide)))) ▸
      leTr (Nat.succ_le_of_lt (Nat.add_lt_add_left hx 16416)) (hclsOff.symm ▸ hcls_mb)
  refine head_wp_sub rfl rfl <| head_wp_sext rfl (by decide) <| head_wp_lshr_imm (c := 2) rfl
    (by decide) <| sA <| head_wp_not_bits rfl <| head_wp_and rfl rfl <| sHdr (by decide)
    h.slice_values hm0 <| sHdr (by decide) h.slice_phases hm0 <| sLp1 (P := M) (2 *
      h.cur_vars.toNat) (fun _ hJ => sJ (hJ 0#64 m (Nat.zero_le _) hm0)) fun _ vi m1 _ hm1 hJ =>
    sUlt (fun hvi_lt => ?_) fun _ => ?_
  · rw [hnl] at hvi_lt; have hst := incS hvi_lt (hnl ▸ hnl32)
    have hvp := ltT hvi_lt (leTr (Nat.le_add_right _ h.cur_vars.toNat) (mul21 _ ▸ hvp_lo))
    exact sA <| sLd8 rfl (lv hm1 (hvl.symm ▸ ltT hvi_lt (Nat.mul_le_mul_left 2 hmvMax))) fun _ =>
      sZ8 <| sWr8 hWr8 hmb_lt (hadd16 hvp) hm1 fun m1' hm1' => sA <| sJ (hJ (vi + 1#64) m1' hst.1
      hst.2 hm1')
  refine sLp1 (P := M) h.cur_vars.toNat (fun _ hJ => sJ (hJ 0#64 m1 (Nat.zero_le _) hm1)) fun _ pi
    m2 _ hm2 hJ => sUlt (fun hpi_lt => ?_) fun _ => ?_
  · have h16nl : ((16384#64 + 32#64) + (h.cur_vars <<< (1 : Nat))).toNat = 16416 + 2 *
        h.cur_vars.toNat := by rw [add32 (by decide) hnl32, hnl]; rfl
    have hoff : ((16384#64 + 32#64) + (h.cur_vars <<< (1 : Nat)) + pi).toNat + 1 ≤
        memBytes.toNat := by
      rw [add32 (h16nl.symm ▸ leT (Nat.add_le_add_left (Nat.mul_le_mul_left 2 hmv64k) 16416)
        (by decide)) (ltTr hpi_lt (leT hmv64k (by decide))), h16nl]
      exact leTr (Nat.succ_le_of_lt (Nat.add_assoc 16416 _ _ ▸ hclsOff.symm ▸ Nat.add_lt_add_left
        (ltT (Nat.add_lt_add_left hpi_lt _) (mul21 _ ▸ hvp_lo)) 16416)) hcls_mb
    have hst := incS hpi_lt (leT hmv64k (by decide))
    exact sA <| sA <| sLd8 rfl (sIn hm2 fun h3 => se_r h3 fun h4 => se_l h4 fun ha => se_a
      (hpl.symm ▸ ltT hpi_lt hmvMax) (by decide) ha) fun _ => sZ8 <| sWr8 hWr8 hmb_lt hoff hm2
      fun m2' hm2' => sA <| sJ (hJ (pi + 1#64) m2' hst.1 hst.2 hm2')
  refine sA <| sLp1 (P := M) vpB.toNat (fun _ hJ => sJ (hJ _ m2 (h3mv ▸ hvp_lo) hm2)) fun _ padI m3
    _ hm3 hJ => sUlt (fun hpad_lt => let hst := incS hpad_lt (leT hvp_hi (by decide)); sA <| sWr8
      hWr8 hmb_lt (hadd16 hpad_lt) hm3 fun m3' hm3' => sA <| sJ (hJ (padI + 1#64) m3' hst.1 hst.2
      hm3')) fun _ => sHdr (by decide) h.slice_arena hm3 <| sHdr (by decide) h.slice_arena_len hm3
      <| wp_join_group (ts := [i64, i64, i64]) (fun x m4 => x.1.toNat ≤ lim.toNat ∧ M m4)
      (fun _ ⟨pos4, _, _, ⟨⟩⟩ m4 ⟨hpos4_le, hm4⟩ => ?_) (fun _ hAfter => ?_)
  · rw [Blocks.get_here]; dsimp only
    refine sHdr (by decide) h.slice_watch_vec hm4 <| sHdr (by decide) h.slice_watch_stk hm4 <| sHdr
      (by decide) h.slice_wlen hm4 <| wp_loop_inv (ts := [i64, i64, i64]) (fun x m5 =>
        x.2.2.1.toNat ≤ 2 * h.cur_vars.toNat ∧ x.1.toNat ≤ lim.toNat ∧ M m5) (fun x _ => 2 *
        h.cur_vars.toNat - x.2.2.1.toNat) (fun _ hJ => sJ (hJ (pos4, 0#64, 0#64, ()) m4
          ⟨Nat.zero_le _, hpos4_le, hm4⟩)) (fun _ ⟨pos5, nbins5, l0, ⟨⟩⟩ m5 ⟨hl0_le, hpos5_le, hm5⟩
        hL0 => ?_)
    rw [Blocks.get_here]; dsimp only; refine sUlt (fun hl0_lt => ?_) fun _ => ?_
    · rw [hnl] at hl0_lt; have hst := incS hl0_lt (hnl ▸ hnl32)
      refine sJ2 (P := M) (lim := lim) (fun p5a nb5a m5a hp5a hm5a => sA <| sJ (hL0
        (p5a, nb5a, l0 + 1#64, ()) m5a hst.1 ⟨hst.2, hp5a, hm5a⟩)) fun _ hL0N =>
        sLd8 rfl (lv hm5 (hvl.symm ▸ ltT hl0_lt (Nat.mul_le_mul_left 2 hmvMax)))
          fun _ => sI8 ?_ (sJ (hL0N pos5 nbins5 m5 hpos5_le hm5))
      have h2l0_32 : 2 * l0.toNat < 2 ^ 32 := leT (Nat.mul_le_mul_left 2 hl0_le)
        (leT (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left 2 hmv64k)) (by decide))
      have h2l0 : (l0 <<< (1 : Nat)).toNat = 2 * l0.toNat := bv64_shl1_toNat _ (ltTr h2l0_32
        (by decide)); have h2l0_1 : (l0 <<< (1 : Nat) + 1#64).toNat = 2 * l0.toNat + 1 :=
        (add32 (h2l0.symm ▸ h2l0_32) (by decide)).trans (congrArg (· + 1) h2l0)
      have h2l0_1_lt : 2 * l0.toNat + 1 < vs.watch_vec.length := hwl.symm ▸ ltT (by
        have h1 := Nat.mul_le_mul_left 2 (Nat.succ_le_of_lt hl0_lt)
        rw [Nat.mul_succ, ← Nat.mul_assoc] at h1; exact Nat.lt_of_succ_le h1)
        (Nat.mul_le_mul_left 4 hmvMax)
      have lwv : ∀ {n} (hn : n < vs.watch_vec.length), loadVal m5 i32 (h.watch_vec + BitVec.ofNat
          64 (i32.bytes * n)) = some (vs.watch_vec[n]'hn) := fun hn => sIn hm5 fun h3 => se_r h3
        fun h4 => se_r h4 fun h5 => se_l h5 fun ha => se_a hn (by decide) ha
      refine sShl 1 (by decide) <| sLd32 h2l0 (lwv (ltTr (Nat.lt_succ_self _) h2l0_1_lt)) fun
        woff32 => sZ <| sShl 1 (by decide) <| sA <| sLd32 h2l0_1 (lwv h2l0_1_lt) fun wsz32 => sZ <|
        sJ2 (P := M) (lim := lim)
        (fun p5j nb5j m5j hp5j hm5j => sJ (hL0N p5j nb5j m5j hp5j hm5j)) fun _ hWR =>
        let jW := sJ (hWR pos5 nbins5 m5 hpos5_le hm5); sUle (fun hoff_le => head_wp_sub rfl rfl <|
          sUle (fun hwsz_le => ?_) fun _ => jW) fun _ => jW
      change (woff32.setWidth 64).toNat ≤ h.wlen.toNat at hoff_le
      change (wsz32.setWidth 64).toNat ≤ (h.wlen - woff32.setWidth 64).toNat at hwsz_le
      rw [bv64_sub_toNat hoff_le] at hwsz_le
      have hend_le : (woff32.setWidth 64).toNat + (wsz32.setWidth 64).toNat ≤ h.wlen.toNat :=
        leTr (Nat.add_le_add_left hwsz_le _) (Nat.le_of_eq (Nat.add_sub_of_le hoff_le))
      have hend_eq : (woff32.setWidth 64 + wsz32.setWidth 64).toNat = (woff32.setWidth 64).toNat +
          (wsz32.setWidth 64).toNat := add32 (z32 woff32) (z32 wsz32)
      have hend32 : (woff32.setWidth 64 + wsz32.setWidth 64).toNat < 2 ^ 32 := hend_eq ▸
        ltTr (leT hend_le hwl30) (by decide)
      refine sA <| wp_loop_inv (ts := [i64, i64, i64]) (fun x m5b => x.2.2.1.toNat ≤
        (woff32.setWidth 64 + wsz32.setWidth 64).toNat + 1 ∧ x.1.toNat ≤ lim.toNat ∧ M m5b)
        (fun x _ => (woff32.setWidth 64 + wsz32.setWidth 64).toNat + 1 - x.2.2.1.toNat) (fun _ hJ =>
          sJ (hJ (pos5, nbins5, woff32.setWidth 64, ()) m5 ⟨leTr (hend_eq ▸ Nat.le_add_right _ _)
            (Nat.le_succ _), hpos5_le, hm5⟩)) (fun _ ⟨p5b, nb5b, p5, ⟨⟩⟩ m5b ⟨_, hp5b_le, hm5b⟩
        hP5 => ?_)
      rw [Blocks.get_here]; dsimp only
      refine sUlt (fun hp5_lt => ?_) fun _ => sJ (hWR p5b nb5b m5b hp5b_le hm5b)
      have hp5_1 : (p5 + 1#64).toNat = p5.toNat + 1 := add32 (ltTr hp5_lt hend32) (by decide)
      have hp5_2 : (p5 + 2#64).toNat = p5.toNat + 2 := add32 (ltTr hp5_lt hend32) (by decide)
      refine sLd32 rfl (sIn hm5b fun h3 => se_r h3 fun h4 => se_r h4 fun h5 => se_r h5 fun h6 =>
        se_r h6 fun h7 => se_l h7 fun ha => se_a (hsl.symm ▸ ltT (ltT hp5_lt (hend_eq ▸ hend_le))
        hb.dense.wlen_le) (by decide) ha) fun _ => wp_join_group (ts := [i64, i64, i64]) (fun x m5c
        => p5.toNat < x.2.2.1.toNat ∧ x.2.2.1.toNat ≤ (woff32.setWidth 64 + wsz32.setWidth 64).toNat
        + 1 ∧ x.1.toNat ≤ lim.toNat ∧ M m5c) (fun _ ⟨p5c, nb5c, q5c, ⟨⟩⟩ m5c ⟨hgt, hqle, hp5c, hm5c⟩
          => by rw [Blocks.get_here]; exact sJ (hP5 (p5c, nb5c, q5c, ()) m5c (Nat.sub_lt_sub_left
            (ltT hp5_lt (Nat.le_succ _)) hgt) ⟨hqle, hp5c, hm5c⟩)) fun _ hWS => head_wp_and rfl rfl
        <| head_wp_cmp_ne rfl rfl <| head_wp_jnz rfl (fun _ => ?_) fun _ => sA <| sJ (hWS (p5b,
          nb5b, p5 + 2#64, ()) m5b ⟨hp5_2 ▸ Nat.lt_add_of_pos_right (by decide), hp5_2 ▸
            Nat.add_le_add_right (Nat.succ_le_of_lt hp5_lt) 1, hp5b_le, hm5b⟩)
      refine head_wp_and rfl rfl <| sZ <| sJ2 (P := M) (lim := lim) (fun p5d nb5d m5d hp5d hm5d =>
        sA <| sJ (hWS (p5d, nb5d, p5 + 1#64, ()) m5d ⟨hp5_1 ▸ Nat.lt_succ_self _, hp5_1 ▸
          leTr (Nat.succ_le_of_lt hp5_lt) (Nat.le_succ _), hp5d, hm5d⟩)) fun _ hBin =>
        let jB := sJ (hBin p5b nb5b m5b hp5b_le hm5b); sUlt (fun _ => sUlt (fun hl1_lt => ?_)
          fun _ => jB) fun _ => jB
      rw [hnl] at hl1_lt; have hp5b32 : p5b.toNat < 2 ^ 32 := leT (leTr hp5b_le hlim_hi) hmb_lt
      have hp5b_8 : (p5b + 8#64).toNat = p5b.toNat + 8 := add32 hp5b32 (by decide)
      refine sLd8 rfl (lv hm5b (hvl.symm ▸ ltT hl1_lt (Nat.mul_le_mul_left 2 hmvMax))) fun _ =>
        sI8 (sA <| sCmp (fun _ => rf m5b hm5b) fun hp8_gt => ?_) jB
      have hp8_le : p5b.toNat + 8 ≤ lim.toNat := hp5b_8 ▸
        Nat.le_of_not_lt (of_decide_eq_false hp8_gt)
      exact sT <| sWr32 hWr32 hmb_lt (leTr (Nat.add_le_add_left (by decide : 4 ≤ 8) _) (leTr hp8_le
        hlim_hi)) hm5b fun m5c hm5c => sA <| sT <| sWr32 hWr32 hmb_lt ((add32 hp5b32 (by decide) :
          (p5b + 4#64).toNat = _).symm ▸ leTr hp8_le hlim_hi) hm5c fun m5d hm5d => sA <| sA <|
        sJ (hBin (p5b + 8#64) (nb5b + 1#64) m5d (hp5b_8 ▸ hp8_le) hm5d)
    · refine wp_join0 M (fun _ m5e hm5e => ?_) fun _ hEp => head_wp_cmp_eq rfl rfl <|
        head_wp_jnz rfl (fun _ => head_wp_cmp_eq rfl rfl <| head_wp_jnz rfl (fun _ => rf m5 hm5)
          (fun _ => sJ (hEp m5 hm5))) (fun _ => sJ (hEp m5 hm5))
      rw [Blocks.get_here]
      have w16 : ∀ {off : BitVec 64} {v : Arg Val i32} {k} {m'}, off.toNat + 2 ≤ memBytes.toNat →
          M m' → (∀ m'', M m'' → wp Γ Q X (k ()) m'') → wp Γ Q X (.call (as := [i64, i64, i32])
            (bs := []) "vg_wr16" (.var memBase, .var off, v, ()) k) m' := fun hoff ⟨w, hw, hwm⟩
        hk => head_wp_call rfl <| hWr16 (memBase, _, _, ()) _ _ X ⟨w, _, hw.symm ▸ hoff, hw.symm ▸
        ltTr hmb_lt (by decide), hwm, fun w' m'' hw' _ _ hwm' => hk m'' ⟨w', hw'.trans hw, hwm'⟩⟩
      exact sA <| sWr32 hWr32 hmb_lt (leTr (by decide) h16k) hm5e fun _ hm => sA <| w16 (leTr
        (by decide) h16k) hm fun _ hm => sA <| w16 (leTr (by decide) h16k) hm fun _ hm => sWrH hWr32
        hmb_lt h16k (by decide) hm fun _ hm => sWrH hWr32 hmb_lt h16k (by decide) hm fun _ hm =>
        sWrH hWr32 hmb_lt h16k (by decide) hm fun _ hm => sWrH hWr32 hmb_lt h16k (by decide) hm
        fun _ hm => sWrH hWr32 hmb_lt h16k (by decide) hm fun _ hm => sWrH hWr32 hmb_lt h16k
        (by decide) hm fun m14 hm14 => sA <| head_wp_not_bits rfl <| head_wp_and rfl rfl <|
        sCmp (fun _ => rf m14 hm14) fun _ => head_wp_sub rfl rfl <| sA <| sUlt (fun _ => rf m14
        hm14) fun _ => sT <| head_wp_ret rfl <| let ⟨w', hw', hwm'⟩ := hm14; hQ true _ 4096#32 w' _
        hw' <| by rw [← sep_assoc, sep_comm (bytes memBase w')] at hwm'; exact hwm'
  refine wp_loop_inv (ts := [i64, i64, i64]) (fun x m4 => x.2.2.1.toNat < 2 ^ 32 ∧ x.1.toNat ≤
    lim.toNat ∧ M m4) (fun x _ => h.arena_len.toNat + 1 - x.2.2.1.toNat) (fun _ hJ => sJ (hJ
      (clsOff, 0#64, 0#64, ()) m3 ⟨show (0#64).toNat < 2 ^ 32 by decide, hlim_lo, hm3⟩))
    (fun _ ⟨pos4, ncls4, cref4, ⟨⟩⟩ m4 ⟨hcref32, hpos4_le, hm4⟩ hArLoop => ?_)
  rw [Blocks.get_here]; dsimp only
  have hc3_eq : (cref4 + 3#64).toNat = cref4.toNat + 3 := add32 hcref32 (by decide)
  refine sA <| sUle (fun hc3_le => ?_) fun _ => sJ (hAfter (pos4, ncls4, cref4, ()) m4 ⟨hpos4_le,
    hm4⟩)
  change (cref4 + 3#64).toNat ≤ _ at hc3_le; rw [hc3_eq] at hc3_le
  have hc2_ar : cref4.toNat + 2 < vs.arena.length := hal.symm ▸ ltT (Nat.lt_succ_self _)
    (leTr hc3_le hb.dense.arena_len_le)
  have ⟨R_ar, hmar⟩ : ∃ R_ar, (Eq (h.At hp) ⋆ array (t := i32) h.arena vs.arena ⋆ R_ar) m4 := by
    rcases hm4 with ⟨w, _, hwm⟩; rw [sep_comm (bytes memBase w), sep_assoc, sep_assoc] at hwm
    dsimp only [ArrSet, slsExportArrs, ArrSet.sepL, List.map, arrAtom] at hwm
    rw [sep_bub (array (t := i32) h.watch_vec vs.watch_vec), sep_bub (array (t := i8) h.phases
      vs.phases), sep_bub (array (t := i8) h.values vs.values), sep_assoc (array (t := i32) h.arena
      vs.arena), ← sep_assoc (Eq (h.At hp))] at hwm; exact ⟨_, hwm⟩
  refine sLd32 rfl (la hm4 (ltTr (Nat.lt_add_of_pos_right (by decide : 0 < 2)) hc2_ar)) fun _ =>
    sA <| sLd32 (add32 hcref32 (by decide)) (la hm4 hc2_ar) fun sz32 => sT <| head_wp_call rfl
      (hArenaNext (hp, cref4.setWidth 32, ()) m4 _ X ⟨h, vs.arena, R_ar, hArOk, hmar, ?_⟩)
  refine sZ <| sJ2 (P := M) (lim := lim) (fun p4a nc4a m4a hp4a hm4a => sUle (fun _ => sJ (hAfter
      (p4a, nc4a, cref4, ()) m4a ⟨hp4a, hm4a⟩)) fun hnxt => sJ (hArLoop (p4a, nc4a, _, ()) m4a
      (Nat.sub_lt_sub_left (leT (leTr (Nat.le_add_right _ 3) hc3_le) (Nat.lt_succ_self _))
        (Nat.lt_of_not_ge hnxt)) ⟨z32 _, hp4a, hm4a⟩)) fun _ hArN => ?_
  have jA := hArN pos4 ncls4 m4 hpos4_le hm4
  refine head_wp_or rfl rfl <| head_wp_and rfl rfl <| head_wp_cmp_eq rfl rfl <| head_wp_jnz rfl
    (fun _ => head_wp_cmp_uge rfl rfl <| head_wp_jnz rfl (fun _ => head_wp_cmp_ule rfl rfl <|
      head_wp_jnz rfl (fun hsz_t => ?_) fun _ => sJ jA) fun _ => sJ jA) fun _ => sJ jA
  have hsz128 : sz32.toNat ≤ 128 := of_decide_eq_true hsz_t
  have hc3sz : (cref4 + 3#64 + sz32.setWidth 64).toNat = cref4.toNat + 3 + sz32.toNat :=
    (add3b hcref32 (z32 sz32)).trans (congrArg _ (bv32_setWidth64_toNat sz32))
  refine sA <| sZ <| sA <| sUle (fun hc3sz_le => ?_) fun _ => sJ jA
  change (cref4 + 3#64 + sz32.setWidth 64).toNat ≤ _ at hc3sz_le; rw [hc3sz] at hc3sz_le
  have hc3sz_ar : cref4.toNat + 3 + sz32.toNat ≤ vs.arena.length :=
    hal.symm ▸ leTr hc3sz_le hb.dense.arena_len_le
  refine wp_join_group (ts := [.bool, i64]) (fun _ m4s => m4 = m4s) (fun _ ⟨_, _, ⟨⟩⟩ _ hm4s => by
      cases hm4s; rw [Blocks.get_here]; dsimp only
      refine sJ2 (P := M) (lim := lim) (fun p4g nc4g m4g hp4g hm4g => sJ (hArN p4g nc4g m4g hp4g
        hm4g)) fun _ hArW => head_wp_jnz rfl (fun _ => sJ (hArW pos4 ncls4 m4 hpos4_le hm4))
        fun _ => ?_
      have h1sz : (1#64 + sz32.setWidth 64).toNat = 1 + sz32.toNat :=
        (add32 (by decide) (z32 sz32)).trans (congrArg (1 + ·) (bv32_setWidth64_toNat sz32))
      have hneed : ((1#64 + sz32.setWidth 64) <<< (2 : Nat)).toNat = 4 * (1 + sz32.toNat) :=
        (shl2 (h1sz.symm ▸ leT (Nat.mul_le_mul_left 4 (Nat.add_le_add_left hsz128 1))
          (by decide))).trans (congrArg (4 * ·) h1sz)
      have hpn_eq : (pos4 + ((1#64 + sz32.setWidth 64) <<< (2 : Nat))).toNat = pos4.toNat + 4 *
          (1 + sz32.toNat) := (add32 (leT (leTr hpos4_le hlim_hi) hmb_lt) (hneed.symm ▸ leT
            (Nat.mul_le_mul_left 4 (Nat.add_le_add_left hsz128 1)) (by decide))).trans
        (congrArg (pos4.toNat + ·) hneed)
      refine sZ <| sA <| sShl 2 (by decide) <| sA <| sCmp (fun _ => rf m4 hm4) fun hpn_gt => ?_
      have hpn_le : pos4.toNat + 4 * (1 + sz32.toNat) ≤ lim.toNat := hpn_eq ▸
        Nat.le_of_not_lt (of_decide_eq_false hpn_gt)
      refine sWr32 hWr32 hmb_lt (leTr (Nat.add_le_add_left (Nat.mul_le_mul_left 4
        (Nat.le_add_right 1 _)) _) (leTr hpn_le hlim_hi)) hm4 fun m4w hm4w => sLp1 (P := M)
        sz32.toNat (fun _ hJ => sJ (hJ 0#64 m4w (Nat.zero_le _) hm4w)) fun _ k4 m4k hk4_le hm4k
        hK4 => sZ <| sUlt (fun hk4_lt => ?_) fun _ => sA <| sA <| sJ (hArW _ (ncls4 + 1#64) m4k
          (hpn_eq ▸ hpn_le) hm4k)
      rw [bv32_setWidth64_toNat] at hk4_lt; have hst := incS hk4_lt (leT hsz128 (by decide))
      have hk4_shl : (k4 <<< (2 : Nat)).toNat = 4 * k4.toNat := shl2 (leT (Nat.mul_le_mul_left 4
        hk4_le) (leT (Nat.mul_le_mul_left 4 hsz128) (by decide)))
      have hp4_eq : (pos4 + 4#64).toNat = pos4.toNat + 4 := add32 (leT (leTr hpos4_le hlim_hi)
        hmb_lt) (by decide)
      have hle := kstep hk4_lt hpn_le hlim_hi
      have hoff_k : (pos4 + 4#64 + (k4 <<< (2 : Nat))).toNat + 4 ≤ memBytes.toNat := by
        rw [bv64_add_toNat (hp4_eq.symm ▸ hk4_shl.symm ▸ leT (leTr (Nat.le_add_right _ 4) hle)
          (ltTr hmb_lt (by decide))), hp4_eq, hk4_shl]; exact hle
      exact sA <| sShl 2 (by decide) <| sA <| sA <| sA <| sLd32 (add3b hcref32 (ltTr hk4_lt (leT
        hsz128 (by decide)))) (la hm4k (ltT (Nat.add_lt_add_left hk4_lt _) hc3sz_ar)) fun _ => sWr32
        hWr32 hmb_lt hoff_k hm4k fun m4k' hm4k' => sA <| sJ (hK4 (k4 + 1#64) m4k' hst.1 hst.2
        hm4k'))
    fun _ hSat => sLp1 (P := fun m4j => m4 = m4j) sz32.toNat (fun _ hJ => sJ (hJ 0#64 m4
      (Nat.zero_le _) rfl)) fun _ j4 _ _ hm4j hJ4 => by
        cases hm4j; refine sZ <| sUlt (fun hj4_lt => ?_) fun _ => sJ (hSat (false, j4, ()) m4 rfl)
        rw [bv32_setWidth64_toNat] at hj4_lt; have hst := incS hj4_lt (leT hsz128 (by decide))
        let jT := hSat (true, j4, ()) m4 rfl
        exact sA <| sA <| sLd32 (add3b hcref32 (ltTr hj4_lt (leT hsz128 (by decide)))) (la hm4 (ltT
          (Nat.add_lt_add_left hj4_lt _) hc3sz_ar)) fun _ => sZ <| sCmp (fun _ => sJ jT) fun hlit_ge
          => sZ <| sLd8 rfl (lv hm4 (hvl.symm ▸ ltT (hnl ▸ Nat.lt_of_not_ge (of_decide_eq_false
            hlit_ge)) (Nat.mul_le_mul_left 2 hmvMax))) fun _ => sI8 (sJ jT) <| sA <| sJ (hJ4 (j4 +
            1#64) m4 hst.1 hst.2 rfl)
end LeanQbe.T.Examples.Vibesat.Sls.Proofs
