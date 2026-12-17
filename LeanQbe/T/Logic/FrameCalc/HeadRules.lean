module

public import LeanQbe.T.Logic.FrameCalc.Std.Join
public import LeanQbe.T.Logic.SpecTable

/-!
# `FrameCalc.HeadRules`: Universal `O(1)` Head-Step Lemmas

Pure single-step `wp` lemmas (`0` `meta import`, `0` legacy imports) for `Op.mk`, memory, branch,
jump, return, exit, and call heads, factored into `FC.Head`.
-/

set_option autoImplicit false

public section

namespace FC.Head

open LeanQbe.T

section HeadLemmas
variable {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}

abbrev K1 (rs : List Ty) (t : Ty) := Tup Val [t] → Expr Val Cont rs
abbrev K2 (rs : List Ty) (t u : Ty) := Tup Val [t, u] → Expr Val Cont rs

local notation "W " e => wp Γ Q X e m

theorem head_strip_le {a b : Nat} {P : Prop} (hle : a ≤ b) (hp : P) : a ≤ b ∧ P := ⟨hle, hp⟩

/-! ### Unary, binary, ternary, and multi-result operations (`Op.mk`) -/

theorem head_wp_copy {t : Ty} {a : Arg Val t} {va : Val t} {k : K1 rs t}
    (ha : a.val = va) (h : W (k (va, ()))) : W (.let_ (Op.mk (.copy t) (a, ())) k) := by
  subst ha; simpa only [wp_let_copy_eq] using h

theorem head_wp_declassify {t : Ty} {a : Arg Val t} {va : Val t} {k : K1 rs t}
    (ha : a.val = va) (h : W (k (va, ()))) : W (.let_ (Op.mk (.declassify t) (a, ())) k) := by
  subst ha; simpa only [wp_let_declassify_eq] using h

theorem head_wp_prefetch {h : PrefetchHint} {a : Arg Val i64}
    {k : Tup Val [] → Expr Val Cont rs} (hk : W (k ())) :
    W (.let_ (Op.mk (.prefetch h) (a, ())) k) := by
  simpa only [wp_let_prefetch_eq] using hk

theorem head_wp_add {n : Nat} {a b : Arg Val (.bits n)} {va vb : BitVec n} {k : K1 rs (.bits n)}
    (ha : a.val = va) (hb : b.val = vb) (h : W (k (va + vb, ()))) :
    W (.let_ (Op.mk (.add (.bits n)) (a, b, ())) k) := by
  subst ha hb
  simpa only [wp_let_add_eq, lift2] using h

theorem head_wp_sub {n : Nat} {a b : Arg Val (.bits n)} {va vb : BitVec n} {k : K1 rs (.bits n)}
    (ha : a.val = va) (hb : b.val = vb) (h : W (k (va - vb, ()))) :
    W (.let_ (Op.mk (.sub (.bits n)) (a, b, ())) k) := by
  subst ha hb
  simpa only [wp_let_sub_eq, lift2] using h

theorem head_wp_mul {n : Nat} {a b : Arg Val (.bits n)} {va vb : BitVec n} {k : K1 rs (.bits n)}
    (ha : a.val = va) (hb : b.val = vb) (h : W (k (va * vb, ()))) :
    W (.let_ (Op.mk (.mul (.bits n)) (a, b, ())) k) := by
  subst ha hb
  simpa only [wp_let_mul_eq, lift2] using h

theorem head_wp_neg {n : Nat} {a : Arg Val (.bits n)} {va : BitVec n} {k : K1 rs (.bits n)}
    (ha : a.val = va) (h : W (k (-va, ()))) : W (.let_ (Op.mk (.neg (.bits n)) (a, ())) k) := by
  subst ha; simpa only [wp_let_neg_eq, lift1] using h

theorem head_wp_and {n : Nat} {a b : Arg Val (.bits n)} {va vb : BitVec n} {k : K1 rs (.bits n)}
    (ha : a.val = va) (hb : b.val = vb) (h : W (k (va &&& vb, ()))) :
    W (.let_ (Op.mk (.and (.bits n)) (a, b, ())) k) := by
  subst ha hb; simpa only [wp_let_and_eq, lift2] using h

theorem head_wp_or {n : Nat} {a b : Arg Val (.bits n)} {va vb : BitVec n} {k : K1 rs (.bits n)}
    (ha : a.val = va) (hb : b.val = vb) (h : W (k (va ||| vb, ()))) :
    W (.let_ (Op.mk (.or (.bits n)) (a, b, ())) k) := by
  subst ha hb; simpa only [wp_let_or_eq, lift2] using h

theorem head_wp_xor {n : Nat} {a b : Arg Val (.bits n)} {va vb : BitVec n} {k : K1 rs (.bits n)}
    (ha : a.val = va) (hb : b.val = vb) (h : W (k (va ^^^ vb, ()))) :
    W (.let_ (Op.mk (.xor (.bits n)) (a, b, ())) k) := by
  subst ha hb; simpa only [wp_let_xor_eq, lift2] using h

theorem head_wp_and_bool {a b : Arg Val .bool} {va vb : Bool} {k : K1 rs .bool}
    (ha : a.val = va) (hb : b.val = vb) (h : W (k (va && vb, ()))) :
    W (.let_ (Op.mk (.and .bool) (a, b, ())) k) := by
  subst ha hb; simpa only [wp_let_and_eq, lift2] using h

theorem head_wp_or_bool {a b : Arg Val .bool} {va vb : Bool} {k : K1 rs .bool}
    (ha : a.val = va) (hb : b.val = vb) (h : W (k (va || vb, ()))) :
    W (.let_ (Op.mk (.or .bool) (a, b, ())) k) := by
  subst ha hb; simpa only [wp_let_or_eq, lift2] using h

theorem head_wp_xor_bool {a b : Arg Val .bool} {va vb : Bool} {k : K1 rs .bool}
    (ha : a.val = va) (hb : b.val = vb) (h : W (k (va ^^ vb, ()))) :
    W (.let_ (Op.mk (.xor .bool) (a, b, ())) k) := by
  subst ha hb; simpa only [wp_let_xor_eq, lift2] using h

theorem head_wp_not_bits {n : Nat} {a : Arg Val (.bits n)} {va : BitVec n} {k : K1 rs (.bits n)}
    (ha : a.val = va) (h : W (k (~~~va, ()))) : W (.let_ (Op.mk (.not (.bits n)) (a, ())) k) := by
  subst ha; simpa only [wp_let_not_eq, lift1] using h

theorem head_wp_not_bool {a : Arg Val .bool} {va : Bool} {k : K1 rs .bool}
    (ha : a.val = va) (h : W (k (!va, ()))) : W (.let_ (Op.mk (.not .bool) (a, ())) k) := by
  subst ha; simpa only [wp_let_not_eq, lift1] using h

theorem head_wp_shl {n : Nat} {a b : Arg Val (.bits n)} {va vb : BitVec n} {k : K1 rs (.bits n)}
    (ha : a.val = va) (hb : b.val = vb) (h : W (k (va <<< (vb.toNat % n), ()))) :
    W (.let_ (Op.mk (.shl (.bits n)) (a, b, ())) k) := by
  subst ha hb
  simpa only [wp_let_shl_eq, lift2] using h

theorem head_wp_shl_imm {n : Nat} {a b : Arg Val (.bits n)} {va : BitVec n} {c : Nat}
    {k : K1 rs (.bits n)} (ha : a.val = va) (hc : b.val.toNat % n = c) (h : W (k (va <<< c, ()))) :
    W (.let_ (Op.mk (.shl (.bits n)) (a, b, ())) k) :=
  head_wp_shl ha rfl (by simpa only [hc] using h)

theorem head_wp_lshr {n : Nat} {a b : Arg Val (.bits n)} {va vb : BitVec n} {k : K1 rs (.bits n)}
    (ha : a.val = va) (hb : b.val = vb) (h : W (k (va >>> (vb.toNat % n), ()))) :
    W (.let_ (Op.mk (.lshr (.bits n)) (a, b, ())) k) := by
  subst ha hb
  simpa only [wp_let_lshr_eq, lift2] using h

theorem head_wp_lshr_imm {n : Nat} {a b : Arg Val (.bits n)} {va : BitVec n} {c : Nat}
    {k : K1 rs (.bits n)} (ha : a.val = va) (hc : b.val.toNat % n = c) (h : W (k (va >>> c, ()))) :
    W (.let_ (Op.mk (.lshr (.bits n)) (a, b, ())) k) :=
  head_wp_lshr ha rfl (by simpa only [hc] using h)

theorem head_wp_ashr {n : Nat} {a b : Arg Val (.bits n)} {va vb : BitVec n} {k : K1 rs (.bits n)}
    (ha : a.val = va) (hb : b.val = vb) (h : W (k (va.sshiftRight (vb.toNat % n), ()))) :
    W (.let_ (Op.mk (.ashr (.bits n)) (a, b, ())) k) := by
  subst ha hb
  simpa only [wp_let_ashr_eq, lift2] using h

theorem head_wp_ashr_imm {n : Nat} {a b : Arg Val (.bits n)} {va : BitVec n} {c : Nat}
    {k : K1 rs (.bits n)} (ha : a.val = va) (hc : b.val.toNat % n = c)
    (h : W (k (va.sshiftRight c, ()))) :
    W (.let_ (Op.mk (.ashr (.bits n)) (a, b, ())) k) :=
  head_wp_ashr ha rfl (by simpa only [hc] using h)

theorem head_wp_rotl {n : Nat} {a b : Arg Val (.bits n)} {va vb : BitVec n} {k : K1 rs (.bits n)}
    (ha : a.val = va) (hb : b.val = vb) (h : W (k (va.rotateLeft (vb.toNat % n), ()))) :
    W (.let_ (Op.mk (.rotl (.bits n)) (a, b, ())) k) := by
  subst ha hb
  simpa only [wp_let_rotl_eq, lift2] using h

theorem head_wp_rotl_imm {n : Nat} {a b : Arg Val (.bits n)} {va : BitVec n} {c : Nat}
    {k : K1 rs (.bits n)} (ha : a.val = va) (hc : b.val.toNat % n = c)
    (h : W (k (va.rotateLeft c, ()))) :
    W (.let_ (Op.mk (.rotl (.bits n)) (a, b, ())) k) :=
  head_wp_rotl ha rfl (by simpa only [hc] using h)

theorem head_wp_rotr {n : Nat} {a b : Arg Val (.bits n)} {va vb : BitVec n} {k : K1 rs (.bits n)}
    (ha : a.val = va) (hb : b.val = vb) (h : W (k (va.rotateRight (vb.toNat % n), ()))) :
    W (.let_ (Op.mk (.rotr (.bits n)) (a, b, ())) k) := by
  subst ha hb
  simpa only [wp_let_rotr_eq, lift2] using h

theorem head_wp_rotr_imm {n : Nat} {a b : Arg Val (.bits n)} {va : BitVec n} {c : Nat}
    {k : K1 rs (.bits n)} (ha : a.val = va) (hc : b.val.toNat % n = c)
    (h : W (k (va.rotateRight c, ()))) :
    W (.let_ (Op.mk (.rotr (.bits n)) (a, b, ())) k) :=
  head_wp_rotr ha rfl (by simpa only [hc] using h)

theorem head_wp_bswap {n : Nat} {a : Arg Val (.bits n)} {va : BitVec n} {k : K1 rs (.bits n)}
    (ha : a.val = va) (h : W (k (bswapBits va, ()))) :
    W (.let_ (Op.mk (.bswap (.bits n)) (a, ())) k) := by
  subst ha; simpa only [wp_let_bswap_eq, lift1] using h

theorem head_wp_fshl {n : Nat} {a b c : Arg Val (.bits n)} {va vb vc : BitVec n}
    {k : K1 rs (.bits n)} (ha : a.val = va) (hb : b.val = vb) (hc : c.val = vc)
    (h : W (k (((va ++ vb) <<< (vc.toNat % n)).extractLsb' n n, ()))) :
    W (.let_ (Op.mk (.fshl n) (a, b, c, ())) k) := by
  subst ha hb hc; simpa only [wp_let_fshl_eq] using h

theorem head_wp_fshr {n : Nat} {a b c : Arg Val (.bits n)} {va vb vc : BitVec n}
    {k : K1 rs (.bits n)} (ha : a.val = va) (hb : b.val = vb) (hc : c.val = vc)
    (h : W (k (((va ++ vb) >>> (vc.toNat % n)).extractLsb' 0 n, ()))) :
    W (.let_ (Op.mk (.fshr n) (a, b, c, ())) k) := by
  subst ha hb hc; simpa only [wp_let_fshr_eq] using h

theorem head_wp_clz {n : Nat} {a : Arg Val (.bits n)} {va : BitVec n} {k : K1 rs (.bits n)}
    (ha : a.val = va) (h : W (k (va.clz, ()))) : W (.let_ (Op.mk (.clz n) (a, ())) k) := by
  subst ha; simpa only [wp_let_clz_eq] using h

theorem head_wp_ctz {n : Nat} {a : Arg Val (.bits n)} {va : BitVec n} {k : K1 rs (.bits n)}
    (ha : a.val = va) (h : W (k (va.reverse.clz, ()))) : W (.let_ (Op.mk (.ctz n) (a, ())) k) := by
  subst ha; simpa only [wp_let_ctz_eq] using h

theorem head_wp_popcnt {n : Nat} {a : Arg Val (.bits n)} {va : BitVec n} {k : K1 rs (.bits n)}
    (ha : a.val = va) (h : W (k (va.cpop, ()))) : W (.let_ (Op.mk (.popcnt n) (a, ())) k) := by
  subst ha; simpa only [wp_let_popcnt_eq] using h

theorem head_wp_rbit {n : Nat} {a : Arg Val (.bits n)} {va : BitVec n} {k : K1 rs (.bits n)}
    (ha : a.val = va) (h : W (k (va.reverse, ()))) : W (.let_ (Op.mk (.rbit n) (a, ())) k) := by
  subst ha; simpa only [wp_let_rbit_eq] using h

theorem head_wp_zext {n w : Nat} {a : Arg Val (.bits n)} {va : BitVec n} {k : K1 rs (.bits w)}
    (ha : a.val = va) (_hle : n ≤ w) (h : W (k (va.setWidth w, ()))) :
    W (.let_ (Op.mk (.zext n w) (a, ())) k) := by
  subst ha; rw [wp_let_zext_eq]; exact h

theorem head_wp_zext_lit {n w : Nat} {a : Arg Val (.bits n)} {v : BitVec w} {k : K1 rs (.bits w)}
    (hle : n ≤ w) (hv : a.val.setWidth w = v) (h : W (k (v, ()))) :
    W (.let_ (Op.mk (.zext n w) (a, ())) k) := head_wp_zext rfl hle (hv ▸ h)

theorem head_wp_sext {n w : Nat} {a : Arg Val (.bits n)} {va : BitVec n} {k : K1 rs (.bits w)}
    (ha : a.val = va) (_hle : n ≤ w) (h : W (k (va.signExtend w, ()))) :
    W (.let_ (Op.mk (.sext n w) (a, ())) k) := by
  subst ha; rw [wp_let_sext_eq]; exact h

theorem head_wp_sext_lit {n w : Nat} {a : Arg Val (.bits n)} {v : BitVec w} {k : K1 rs (.bits w)}
    (hle : n ≤ w) (hv : a.val.signExtend w = v) (h : W (k (v, ()))) :
    W (.let_ (Op.mk (.sext n w) (a, ())) k) := head_wp_sext rfl hle (hv ▸ h)

theorem head_wp_trunc {n w : Nat} {a : Arg Val (.bits n)} {va : BitVec n} {k : K1 rs (.bits w)}
    (ha : a.val = va) (_hle : w ≤ n) (h : W (k (va.setWidth w, ()))) :
    W (.let_ (Op.mk (.trunc n w) (a, ())) k) := by
  subst ha; rw [wp_let_trunc_eq]; exact h

theorem head_wp_trunc_lit {n w : Nat} {a : Arg Val (.bits n)} {v : BitVec w} {k : K1 rs (.bits w)}
    (hle : w ≤ n) (hv : a.val.setWidth w = v) (h : W (k (v, ()))) :
    W (.let_ (Op.mk (.trunc n w) (a, ())) k) := head_wp_trunc rfl hle (hv ▸ h)

theorem head_wp_ofBool {n : Nat} {a : Arg Val .bool} {va : Bool} {k : K1 rs (.bits n)}
    (ha : a.val = va) (h : W (k (BitVec.ofNat n va.toNat, ()))) :
    W (.let_ (Op.mk (.ofBool n) (a, ())) k) := by
  subst ha; simpa only [wp_let_ofBool_eq] using h

theorem head_wp_select {t : Ty} {c : Arg Val .bool} {a b : Arg Val t} {vc : Bool} {va vb : Val t}
    {k : K1 rs t} (hc : c.val = vc) (ha : a.val = va) (hb : b.val = vb)
    (h : W (k (if vc then va else vb, ()))) : W (.let_ (Op.mk (.select t) (c, a, b, ())) k) := by
  subst hc ha hb; simpa only [wp_let_select_eq] using h

theorem head_wp_cmp_bits {o : CmpOp} {n : Nat} {a b : Arg Val (.bits n)} {va vb : BitVec n}
    {k : K1 rs .bool} (ha : a.val = va) (hb : b.val = vb) (h : W (k (o.evalBits va vb, ()))) :
    W (.let_ (Op.mk (.cmp o (.bits n) .bool rfl) (a, b, ())) k) := by
  subst ha hb
  simpa only [wp_let_cmp_eq, cast_eq, liftCmp] using h

theorem head_wp_cmp_bool {o : CmpOp} {a b : Arg Val .bool} {va vb : Bool} {k : K1 rs .bool}
    (ha : a.val = va) (hb : b.val = vb) (h : W (k (o.evalBool va vb, ()))) :
    W (.let_ (Op.mk (.cmp o .bool .bool rfl) (a, b, ())) k) := by
  subst ha hb
  simpa only [wp_let_cmp_eq, cast_eq, liftCmp] using h

theorem head_wp_cmp_eq {n : Nat} {a b : Arg Val (.bits n)} {va vb : BitVec n} {k : K1 rs .bool}
    (ha : a.val = va) (hb : b.val = vb) (h : W (k ((va == vb), ()))) :
    W (.let_ (Op.mk (.cmp .eq (.bits n) .bool rfl) (a, b, ())) k) :=
  head_wp_cmp_bits ha hb (evalBits_eq_beq va vb ▸ h)

theorem head_wp_cmp_ne {n : Nat} {a b : Arg Val (.bits n)} {va vb : BitVec n} {k : K1 rs .bool}
    (ha : a.val = va) (hb : b.val = vb) (h : W (k ((va != vb), ()))) :
    W (.let_ (Op.mk (.cmp .ne (.bits n) .bool rfl) (a, b, ())) k) :=
  head_wp_cmp_bits ha hb (evalBits_ne_bne va vb ▸ h)

theorem head_wp_cmp_ult {n : Nat} {a b : Arg Val (.bits n)} {va vb : BitVec n} {k : K1 rs .bool}
    (ha : a.val = va) (hb : b.val = vb) (h : W (k (va.ult vb, ()))) :
    W (.let_ (Op.mk (.cmp .ult (.bits n) .bool rfl) (a, b, ())) k) :=
  head_wp_cmp_bits ha hb (evalBits_ult_eq va vb ▸ h)

theorem head_wp_cmp_ule {n : Nat} {a b : Arg Val (.bits n)} {va vb : BitVec n} {k : K1 rs .bool}
    (ha : a.val = va) (hb : b.val = vb) (h : W (k (va.ule vb, ()))) :
    W (.let_ (Op.mk (.cmp .ule (.bits n) .bool rfl) (a, b, ())) k) :=
  head_wp_cmp_bits ha hb (evalBits_ule_eq va vb ▸ h)

theorem head_wp_cmp_ugt {n : Nat} {a b : Arg Val (.bits n)} {va vb : BitVec n} {k : K1 rs .bool}
    (ha : a.val = va) (hb : b.val = vb) (h : W (k (vb.ult va, ()))) :
    W (.let_ (Op.mk (.cmp .ugt (.bits n) .bool rfl) (a, b, ())) k) :=
  head_wp_cmp_bits ha hb (evalBits_ugt_eq va vb ▸ h)

theorem head_wp_cmp_uge {n : Nat} {a b : Arg Val (.bits n)} {va vb : BitVec n} {k : K1 rs .bool}
    (ha : a.val = va) (hb : b.val = vb) (h : W (k (vb.ule va, ()))) :
    W (.let_ (Op.mk (.cmp .uge (.bits n) .bool rfl) (a, b, ())) k) :=
  head_wp_cmp_bits ha hb (evalBits_uge_eq va vb ▸ h)

theorem head_wp_cmp_slt {n : Nat} {a b : Arg Val (.bits n)} {va vb : BitVec n} {k : K1 rs .bool}
    (ha : a.val = va) (hb : b.val = vb) (h : W (k (va.slt vb, ()))) :
    W (.let_ (Op.mk (.cmp .slt (.bits n) .bool rfl) (a, b, ())) k) :=
  head_wp_cmp_bits ha hb (evalBits_slt_eq va vb ▸ h)

theorem head_wp_cmp_sle {n : Nat} {a b : Arg Val (.bits n)} {va vb : BitVec n} {k : K1 rs .bool}
    (ha : a.val = va) (hb : b.val = vb) (h : W (k (va.sle vb, ()))) :
    W (.let_ (Op.mk (.cmp .sle (.bits n) .bool rfl) (a, b, ())) k) :=
  head_wp_cmp_bits ha hb (evalBits_sle_eq va vb ▸ h)

theorem head_wp_cmp_sgt {n : Nat} {a b : Arg Val (.bits n)} {va vb : BitVec n} {k : K1 rs .bool}
    (ha : a.val = va) (hb : b.val = vb) (h : W (k (vb.slt va, ()))) :
    W (.let_ (Op.mk (.cmp .sgt (.bits n) .bool rfl) (a, b, ())) k) :=
  head_wp_cmp_bits ha hb (evalBits_sgt_eq va vb ▸ h)

theorem head_wp_cmp_sge {n : Nat} {a b : Arg Val (.bits n)} {va vb : BitVec n} {k : K1 rs .bool}
    (ha : a.val = va) (hb : b.val = vb) (h : W (k (vb.sle va, ()))) :
    W (.let_ (Op.mk (.cmp .sge (.bits n) .bool rfl) (a, b, ())) k) :=
  head_wp_cmp_bits ha hb (evalBits_sge_eq va vb ▸ h)

theorem head_wp_udiv {n : Nat} {a b : Arg Val (.bits n)} {va vb : BitVec n} {k : K1 rs (.bits n)}
    (ha : a.val = va) (hb : b.val = vb) (hne : vb ≠ 0) (h : W (k (va / vb, ()))) :
    W (.let_ (Op.mk (.udiv n) (a, b, ())) k) := by
  subst ha hb; rw [wp_let_udiv_eq]; exact ⟨hne, h⟩

theorem head_wp_urem {n : Nat} {a b : Arg Val (.bits n)} {va vb : BitVec n} {k : K1 rs (.bits n)}
    (ha : a.val = va) (hb : b.val = vb) (hne : vb ≠ 0) (h : W (k (va % vb, ()))) :
    W (.let_ (Op.mk (.urem n) (a, b, ())) k) := by
  subst ha hb; rw [wp_let_urem_eq]; exact ⟨hne, h⟩

theorem head_wp_sdiv {n : Nat} {a b : Arg Val (.bits n)} {va vb : BitVec n} {k : K1 rs (.bits n)}
    (ha : a.val = va) (hb : b.val = vb) (hd : sdivDefined va vb = true)
    (h : W (k (va.sdiv vb, ()))) : W (.let_ (Op.mk (.sdiv n) (a, b, ())) k) := by
  subst ha hb; rw [wp_let_sdiv_eq]; exact ⟨hd, h⟩

theorem head_wp_srem {n : Nat} {a b : Arg Val (.bits n)} {va vb : BitVec n} {k : K1 rs (.bits n)}
    (ha : a.val = va) (hb : b.val = vb) (hd : sdivDefined va vb = true)
    (h : W (k (va.srem vb, ()))) : W (.let_ (Op.mk (.srem n) (a, b, ())) k) := by
  subst ha hb; rw [wp_let_srem_eq]; exact ⟨hd, h⟩

theorem head_wp_udiv0 {n : Nat} {a b : Arg Val (.bits n)} {va vb : BitVec n} {k : K1 rs (.bits n)}
    (ha : a.val = va) (hb : b.val = vb) (h : W (k (if vb = 0 then 0 else va / vb, ()))) :
    W (.let_ (Op.mk (.udiv0 n) (a, b, ())) k) := by
  subst ha hb; simpa only [wp_let_udiv0_eq] using h

theorem head_wp_sdiv0 {n : Nat} {a b : Arg Val (.bits n)} {va vb : BitVec n} {k : K1 rs (.bits n)}
    (ha : a.val = va) (hb : b.val = vb) (h : W (k (if vb = 0 then 0 else va.sdiv vb, ()))) :
    W (.let_ (Op.mk (.sdiv0 n) (a, b, ())) k) := by
  subst ha hb; simpa only [wp_let_sdiv0_eq] using h

theorem head_wp_urem0 {n : Nat} {a b : Arg Val (.bits n)} {va vb : BitVec n} {k : K1 rs (.bits n)}
    (ha : a.val = va) (hb : b.val = vb) (h : W (k (va % vb, ()))) :
    W (.let_ (Op.mk (.urem0 n) (a, b, ())) k) := by
  subst ha hb; simpa only [wp_let_urem0_eq] using h

theorem head_wp_srem0 {n : Nat} {a b : Arg Val (.bits n)} {va vb : BitVec n} {k : K1 rs (.bits n)}
    (ha : a.val = va) (hb : b.val = vb) (h : W (k (va.srem vb, ()))) :
    W (.let_ (Op.mk (.srem0 n) (a, b, ())) k) := by
  subst ha hb; simpa only [wp_let_srem0_eq] using h

theorem head_wp_addc {n : Nat} {a b : Arg Val (.bits n)} {c : Arg Val .bool} {va vb : BitVec n}
    {vc : Bool} {k : K2 rs (.bits n) .bool} (ha : a.val = va) (hb : b.val = vb) (hc : c.val = vc)
    (h : W (k (va + vb + BitVec.ofNat n vc.toNat,
      decide (2 ^ n ≤ va.toNat + vb.toNat + vc.toNat), ()))) :
    W (.let_ (Op.mk (.addc n) (a, b, c, ())) k) := by
  subst ha hb hc; simpa only [wp_let_addc_eq] using h

theorem head_wp_subb {n : Nat} {a b : Arg Val (.bits n)} {c : Arg Val .bool} {va vb : BitVec n}
    {vc : Bool} {k : K2 rs (.bits n) .bool} (ha : a.val = va) (hb : b.val = vb) (hc : c.val = vc)
    (h : W (k (va - vb - BitVec.ofNat n vc.toNat,
      decide (va.toNat < vb.toNat + vc.toNat), ()))) :
    W (.let_ (Op.mk (.subb n) (a, b, c, ())) k) := by
  subst ha hb hc; simpa only [wp_let_subb_eq] using h

theorem head_wp_umulw {n : Nat} {a b : Arg Val (.bits n)} {va vb : BitVec n}
    {k : K2 rs (.bits n) (.bits n)} (ha : a.val = va) (hb : b.val = vb)
    (h : W (k (va * vb, BitVec.ofNat n (va.toNat * vb.toNat / 2 ^ n), ()))) :
    W (.let_ (Op.mk (.umulw n) (a, b, ())) k) := by
  subst ha hb; simpa only [wp_let_umulw_eq] using h

/-! ### Scalar `f64` and `bitcast` head lemmas -/

@[expose] def floatResultRel (f : Fmt) (res : Float.Model.UnpackedFloat)
    (r : BitVec f.width) : Prop :=
  if res.isNaN then isFloatNaN f r = true else r = packFloat f res

private theorem floatResultWp_of_rel (f : Fmt) (res : Float.Model.UnpackedFloat)
    (P : BitVec f.width → Prop) (h : ∀ r, floatResultRel f res r → P r) :
    floatResultWp f res P := by
  unfold floatResultWp
  split
  · rename_i hn
    intro r hr; exact h r (by simp [floatResultRel, hn, hr])
  · rename_i hn
    exact h _ (by simp [floatResultRel, hn])

theorem head_wp_bitcast_f64_i64 {a : Arg Val f64} {va : BitVec 64} {k : K1 rs i64}
    (ha : a.val = va) (h : W (k (va, ()))) :
    W (.let_ (Op.mk (.bitcast f64 i64 rfl) (a, ())) k) := by
  subst ha; simpa only [wp_let_bitcast_eq, bitcastVal, toBits, ofBits, BitVec.cast_eq] using h

theorem head_wp_bitcast_i64_f64 {a : Arg Val i64} {va : BitVec 64} {k : K1 rs f64}
    (ha : a.val = va) (h : W (k (va, ()))) :
    W (.let_ (Op.mk (.bitcast i64 f64 rfl) (a, ())) k) := by
  subst ha; simpa only [wp_let_bitcast_eq, bitcastVal, toBits, ofBits, BitVec.cast_eq] using h

theorem head_wp_fneg_d {a : Arg Val f64} {va : BitVec 64} {k : K1 rs f64}
    (ha : a.val = va) (h : W (k (va ^^^ 0x8000000000000000#64, ()))) :
    W (.let_ (Op.mk (.fneg f64) (a, ())) k) := by
  subst ha
  exact wp_fneg .d a k fun r hr => by
    rw [hr, show (1#Fmt.d.width <<< (Fmt.d.width - 1) : BitVec 64) =
      0x8000000000000000#64 by rfl]
    exact h

theorem head_wp_fabs_d {a : Arg Val f64} {va : BitVec 64} {k : K1 rs f64}
    (ha : a.val = va) (h : W (k (va &&& 0x7FFFFFFFFFFFFFFF#64, ()))) :
    W (.let_ (Op.mk (.fabs f64) (a, ())) k) := by
  subst ha
  exact wp_fabs .d a k fun r hr => by
    rw [hr, show (~~~(1#Fmt.d.width <<< (Fmt.d.width - 1)) : BitVec 64) =
      0x7FFFFFFFFFFFFFFF#64 by rfl]
    exact h

theorem head_wp_fcmp_d {o : FCmpOp} {a b : Arg Val f64} {va vb : BitVec 64} {k : K1 rs .bool}
    (ha : a.val = va) (hb : b.val = vb) (h : W (k (fcmpLeaf o .d va vb, ()))) :
    W (.let_ (Op.mk (.fcmp o f64 .bool rfl) (a, b, ())) k) := by
  subst ha hb; exact wp_fcmp o .d a b k fun c hc => by simpa [hc] using h

theorem head_wp_uitofp_d {n : Nat} {a : Arg Val (.bits n)} {va : BitVec n} {k : K1 rs f64}
    (ha : a.val = va)
    (h : W (k (packFloat .d (Float.Model.UnpackedFloat.ofInt .binary64 va.toNat), ()))) :
    W (.let_ (Op.mk (.uitofp n .d) (a, ())) k) := by
  subst ha; exact wp_uitofp n .d a k fun r hr => by simpa [hr] using h

theorem head_wp_sitofp_d {n : Nat} {a : Arg Val (.bits n)} {va : BitVec n} {k : K1 rs f64}
    (ha : a.val = va)
    (h : W (k (packFloat .d (Float.Model.UnpackedFloat.ofInt .binary64 va.toInt), ()))) :
    W (.let_ (Op.mk (.sitofp n .d) (a, ())) k) := by
  subst ha; exact wp_sitofp n .d a k fun r hr => by simpa [hr] using h

theorem head_wp_fadd_d {a b : Arg Val f64} {va vb : BitVec 64} {k : K1 rs f64}
    (ha : a.val = va) (hb : b.val = vb)
    (h : ∀ r : BitVec 64,
      floatResultRel .d (Float.Model.UnpackedFloat.add .binary64
        (unpackFloat .d va) (unpackFloat .d vb)) r → W (k (r, ()))) :
    W (.let_ (Op.mk (.fadd f64) (a, b, ())) k) := by
  subst ha hb; exact wp_fadd .d a b k (floatResultWp_of_rel .d _ _ h)

theorem head_wp_fsub_d {a b : Arg Val f64} {va vb : BitVec 64} {k : K1 rs f64}
    (ha : a.val = va) (hb : b.val = vb)
    (h : ∀ r : BitVec 64,
      floatResultRel .d (Float.Model.UnpackedFloat.sub .binary64
        (unpackFloat .d va) (unpackFloat .d vb)) r → W (k (r, ()))) :
    W (.let_ (Op.mk (.fsub f64) (a, b, ())) k) := by
  subst ha hb; exact wp_fsub .d a b k (floatResultWp_of_rel .d _ _ h)

theorem head_wp_fmul_d {a b : Arg Val f64} {va vb : BitVec 64} {k : K1 rs f64}
    (ha : a.val = va) (hb : b.val = vb)
    (h : ∀ r : BitVec 64,
      floatResultRel .d (Float.Model.UnpackedFloat.mul .binary64
        (unpackFloat .d va) (unpackFloat .d vb)) r → W (k (r, ()))) :
    W (.let_ (Op.mk (.fmul f64) (a, b, ())) k) := by
  subst ha hb; exact wp_fmul .d a b k (floatResultWp_of_rel .d _ _ h)

theorem head_wp_fdiv_d {a b : Arg Val f64} {va vb : BitVec 64} {k : K1 rs f64}
    (ha : a.val = va) (hb : b.val = vb)
    (h : ∀ r : BitVec 64,
      floatResultRel .d (Float.Model.UnpackedFloat.div .binary64
        (unpackFloat .d va) (unpackFloat .d vb)) r → W (k (r, ()))) :
    W (.let_ (Op.mk (.fdiv f64) (a, b, ())) k) := by
  subst ha hb; exact wp_fdiv .d a b k (floatResultWp_of_rel .d _ _ h)

theorem head_wp_fsqrt_d {a : Arg Val f64} {va : BitVec 64} {k : K1 rs f64}
    (ha : a.val = va)
    (h : ∀ r : BitVec 64,
      floatResultRel .d (Float.Model.UnpackedFloat.sqrt .binary64 (unpackFloat .d va)) r →
      W (k (r, ()))) :
    W (.let_ (Op.mk (.fsqrt f64) (a, ())) k) := by
  subst ha; exact wp_fsqrt .d a k (floatResultWp_of_rel .d _ _ h)

theorem head_wp_ffma_d {a b c : Arg Val f64} {va vb vc : BitVec 64} {k : K1 rs f64}
    (ha : a.val = va) (hb : b.val = vb) (hc : c.val = vc)
    (h : ∀ r : BitVec 64,
      floatResultRel .d (Float.Model.UnpackedFloat.fma .binary64
        (unpackFloat .d va) (unpackFloat .d vb) (unpackFloat .d vc)) r → W (k (r, ()))) :
    W (.let_ (Op.mk (.ffma f64) (a, b, c, ())) k) := by
  subst ha hb hc; exact wp_ffma .d a b c k (floatResultWp_of_rel .d _ _ h)

/-! ### Pair (`mkpair`/`unpair`) and packed `Ty.vec k f64` head lemmas -/

theorem head_wp_mkpair {a b : Ty} {x : Arg Val a} {y : Arg Val b}
    {vx : Val a} {vy : Val b} {k : K1 rs (.pair a b)}
    (hx : x.val = vx) (hy : y.val = vy) (h : W (k ((vx, vy), ()))) :
    W (.let_ (Op.mk (.mkpair a b) (x, y, ())) k) := by
  subst hx hy; simpa only [wp_let_mkpair_eq] using h

theorem head_wp_unpair {a b : Ty} {p : Arg Val (.pair a b)}
    {v1 : Val a} {v2 : Val b} {k : K2 rs a b}
    (h1 : p.val.1 = v1) (h2 : p.val.2 = v2) (h : W (k (v1, v2, ()))) :
    W (.let_ (Op.mk (.unpair a b) (p, ())) k) := by
  subst h1 h2; simpa only [wp_let_unpair_eq] using h

/-- Pointwise `BitVec 64` map over a `2^k`-lane `f64` vector. -/
@[expose] def vecF64Map (f : BitVec 64 → BitVec 64) :
    (k : Nat) → Val (Ty.vec k f64) → Val (Ty.vec k f64)
  | 0, a => f a
  | k + 1, a => (vecF64Map f k a.1, vecF64Map f k a.2)

theorem vecF64Map_lane (f : BitVec 64 → BitVec 64) :
    ∀ (k : Nat) (a : Val (Ty.vec k f64)) (i : Nat),
      lane k (vecF64Map f k a) i = f (lane k a i)
  | 0, _, _ => rfl
  | k + 1, a, i => by
    simp only [lane, vecF64Map]
    split <;> exact vecF64Map_lane f k _ _

/-- Lane-wise unary float result relation on `Ty.vec k f64`. -/
@[expose] def vecFloatRel1 (op : Float.Model.Format → Float.Model.UnpackedFloat →
    Float.Model.UnpackedFloat) : (k : Nat) → Val (Ty.vec k f64) → Val (Ty.vec k f64) → Prop
  | 0, a, r => floatResultRel .d (op .binary64 (unpackFloat .d a)) r
  | k + 1, a, r => vecFloatRel1 op k a.1 r.1 ∧ vecFloatRel1 op k a.2 r.2

/-- Lane-wise binary float result relation on `Ty.vec k f64`. -/
@[expose] def vecFloatRel2 (op : Float.Model.Format → Float.Model.UnpackedFloat →
    Float.Model.UnpackedFloat → Float.Model.UnpackedFloat) :
    (k : Nat) → Val (Ty.vec k f64) → Val (Ty.vec k f64) → Val (Ty.vec k f64) → Prop
  | 0, a, b, r => floatResultRel .d (op .binary64 (unpackFloat .d a) (unpackFloat .d b)) r
  | k + 1, a, b, r => vecFloatRel2 op k a.1 b.1 r.1 ∧ vecFloatRel2 op k a.2 b.2 r.2

/-- Lane-wise ternary float result relation on `Ty.vec k f64`. -/
@[expose] def vecFloatRel3 (op : Float.Model.Format → Float.Model.UnpackedFloat →
    Float.Model.UnpackedFloat → Float.Model.UnpackedFloat → Float.Model.UnpackedFloat) :
    (k : Nat) → Val (Ty.vec k f64) → Val (Ty.vec k f64) → Val (Ty.vec k f64) →
    Val (Ty.vec k f64) → Prop
  | 0, a, b, c, r =>
    floatResultRel .d (op .binary64 (unpackFloat .d a) (unpackFloat .d b) (unpackFloat .d c)) r
  | k + 1, a, b, c, r =>
    vecFloatRel3 op k a.1 b.1 c.1 r.1 ∧ vecFloatRel3 op k a.2 b.2 c.2 r.2

theorem vecFloatRel1_lane (op : Float.Model.Format → Float.Model.UnpackedFloat →
    Float.Model.UnpackedFloat) :
    ∀ (k : Nat) (a r : Val (Ty.vec k f64)), vecFloatRel1 op k a r → ∀ i,
      floatResultRel .d (op .binary64 (unpackFloat .d (lane k a i))) (lane k r i)
  | 0, _, _, h, _ => h
  | k + 1, _, _, ⟨h1, h2⟩, i => by
    simp only [lane]; split
    · exact vecFloatRel1_lane op k _ _ h1 _
    · exact vecFloatRel1_lane op k _ _ h2 _

theorem vecFloatRel2_lane (op : Float.Model.Format → Float.Model.UnpackedFloat →
    Float.Model.UnpackedFloat → Float.Model.UnpackedFloat) :
    ∀ (k : Nat) (a b r : Val (Ty.vec k f64)), vecFloatRel2 op k a b r → ∀ i,
      floatResultRel .d (op .binary64 (unpackFloat .d (lane k a i))
        (unpackFloat .d (lane k b i))) (lane k r i)
  | 0, _, _, _, h, _ => h
  | k + 1, _, _, _, ⟨h1, h2⟩, i => by
    simp only [lane]; split
    · exact vecFloatRel2_lane op k _ _ _ h1 _
    · exact vecFloatRel2_lane op k _ _ _ h2 _

theorem vecFloatRel3_lane (op : Float.Model.Format → Float.Model.UnpackedFloat →
    Float.Model.UnpackedFloat → Float.Model.UnpackedFloat → Float.Model.UnpackedFloat) :
    ∀ (k : Nat) (a b c r : Val (Ty.vec k f64)), vecFloatRel3 op k a b c r → ∀ i,
      floatResultRel .d (op .binary64 (unpackFloat .d (lane k a i))
        (unpackFloat .d (lane k b i)) (unpackFloat .d (lane k c i))) (lane k r i)
  | 0, _, _, _, _, h, _ => h
  | k + 1, _, _, _, _, ⟨h1, h2⟩, i => by
    simp only [lane]; split
    · exact vecFloatRel3_lane op k _ _ _ _ h1 _
    · exact vecFloatRel3_lane op k _ _ _ _ h2 _

private theorem vecF64_isFloatTree : ∀ k : Nat, (Ty.vec k f64).isFloatTree = true
  | 0 => rfl
  | k + 1 => by simp only [Ty.isFloatTree, vecF64_isFloatTree k, Bool.and_self]

private theorem lift1_fneg_vec : ∀ (k : Nat) (a : Val (Ty.vec k f64)),
    liftFloatUnary (fun {n} x => x ^^^ (1#n <<< (n - 1))) (Ty.vec k f64) a =
      vecF64Map (· ^^^ 0x8000000000000000#64) k a
  | 0, _ => rfl
  | k + 1, a => Prod.ext (lift1_fneg_vec k a.1) (lift1_fneg_vec k a.2)

private theorem lift1_fabs_vec : ∀ (k : Nat) (a : Val (Ty.vec k f64)),
    liftFloatUnary (fun {n} x => x &&& ~~~(1#n <<< (n - 1))) (Ty.vec k f64) a =
      vecF64Map (· &&& 0x7FFFFFFFFFFFFFFF#64) k a
  | 0, _ => rfl
  | k + 1, a => Prod.ext (lift1_fabs_vec k a.1) (lift1_fabs_vec k a.2)

private theorem liftFloatRel1_of_vecFloatRel1 (op : Float.Model.Format →
    Float.Model.UnpackedFloat → Float.Model.UnpackedFloat) :
    ∀ (k : Nat) (a : Val (Ty.vec k f64)) (P : Val (Ty.vec k f64) → Prop),
      (∀ r, vecFloatRel1 op k a r → P r) → liftFloatRel1 op (Ty.vec k f64) a P
  | 0, _, P, h => floatResultWp_of_rel .d _ P h
  | k + 1, a, _, h =>
    liftFloatRel1_of_vecFloatRel1 op k a.1 _ fun r1 h1 =>
      liftFloatRel1_of_vecFloatRel1 op k a.2 _ fun r2 h2 => h (r1, r2) ⟨h1, h2⟩

private theorem liftFloatRel2_of_vecFloatRel2 (op : Float.Model.Format →
    Float.Model.UnpackedFloat → Float.Model.UnpackedFloat → Float.Model.UnpackedFloat) :
    ∀ (k : Nat) (a b : Val (Ty.vec k f64)) (P : Val (Ty.vec k f64) → Prop),
      (∀ r, vecFloatRel2 op k a b r → P r) → liftFloatRel2 op (Ty.vec k f64) a b P
  | 0, _, _, P, h => floatResultWp_of_rel .d _ P h
  | k + 1, a, b, _, h =>
    liftFloatRel2_of_vecFloatRel2 op k a.1 b.1 _ fun r1 h1 =>
      liftFloatRel2_of_vecFloatRel2 op k a.2 b.2 _ fun r2 h2 => h (r1, r2) ⟨h1, h2⟩

private theorem liftFloatRel3_of_vecFloatRel3 (op : Float.Model.Format →
    Float.Model.UnpackedFloat → Float.Model.UnpackedFloat →
    Float.Model.UnpackedFloat → Float.Model.UnpackedFloat) :
    ∀ (k : Nat) (a b c : Val (Ty.vec k f64)) (P : Val (Ty.vec k f64) → Prop),
      (∀ r, vecFloatRel3 op k a b c r → P r) → liftFloatRel3 op (Ty.vec k f64) a b c P
  | 0, _, _, _, P, h => floatResultWp_of_rel .d _ P h
  | k + 1, a, b, c, _, h =>
    liftFloatRel3_of_vecFloatRel3 op k a.1 b.1 c.1 _ fun r1 h1 =>
      liftFloatRel3_of_vecFloatRel3 op k a.2 b.2 c.2 _ fun r2 h2 => h (r1, r2) ⟨h1, h2⟩

theorem head_wp_fneg_vec {d : Nat} {a : Arg Val (Ty.vec d f64)} {va : Val (Ty.vec d f64)}
    {k : K1 rs (Ty.vec d f64)} (ha : a.val = va)
    (h : W (k (vecF64Map (· ^^^ 0x8000000000000000#64) d va, ()))) :
    W (.let_ (Op.mk (.fneg (Ty.vec d f64)) (a, ())) k) := by
  subst ha
  rw [wp_let_mk1]
  simpa only [OpCode.wp_fneg, lift1_fneg_vec] using h

theorem head_wp_fabs_vec {d : Nat} {a : Arg Val (Ty.vec d f64)} {va : Val (Ty.vec d f64)}
    {k : K1 rs (Ty.vec d f64)} (ha : a.val = va)
    (h : W (k (vecF64Map (· &&& 0x7FFFFFFFFFFFFFFF#64) d va, ()))) :
    W (.let_ (Op.mk (.fabs (Ty.vec d f64)) (a, ())) k) := by
  subst ha
  rw [wp_let_mk1]
  simpa only [OpCode.wp_fabs, lift1_fabs_vec] using h

theorem head_wp_fsqrt_vec {d : Nat} {a : Arg Val (Ty.vec d f64)} {va : Val (Ty.vec d f64)}
    {k : K1 rs (Ty.vec d f64)} (ha : a.val = va)
    (h : ∀ r : Val (Ty.vec d f64),
      vecFloatRel1 Float.Model.UnpackedFloat.sqrt d va r → W (k (r, ()))) :
    W (.let_ (Op.mk (.fsqrt (Ty.vec d f64)) (a, ())) k) := by
  subst ha
  rw [wp_let_mk1]
  simp only [OpCode.wp_fsqrt]
  exact liftFloatRel1_of_vecFloatRel1 _ d a.val _ h

theorem head_wp_fadd_vec {d : Nat} {a b : Arg Val (Ty.vec d f64)}
    {va vb : Val (Ty.vec d f64)} {k : K1 rs (Ty.vec d f64)}
    (ha : a.val = va) (hb : b.val = vb)
    (h : ∀ r : Val (Ty.vec d f64),
      vecFloatRel2 Float.Model.UnpackedFloat.add d va vb r → W (k (r, ()))) :
    W (.let_ (Op.mk (.fadd (Ty.vec d f64)) (a, b, ())) k) := by
  subst ha hb
  rw [wp_let_mk2]
  simp only [OpCode.wp_fadd]
  exact liftFloatRel2_of_vecFloatRel2 _ d a.val b.val _ h

theorem head_wp_fsub_vec {d : Nat} {a b : Arg Val (Ty.vec d f64)}
    {va vb : Val (Ty.vec d f64)} {k : K1 rs (Ty.vec d f64)}
    (ha : a.val = va) (hb : b.val = vb)
    (h : ∀ r : Val (Ty.vec d f64),
      vecFloatRel2 Float.Model.UnpackedFloat.sub d va vb r → W (k (r, ()))) :
    W (.let_ (Op.mk (.fsub (Ty.vec d f64)) (a, b, ())) k) := by
  subst ha hb
  rw [wp_let_mk2]
  simp only [OpCode.wp_fsub]
  exact liftFloatRel2_of_vecFloatRel2 _ d a.val b.val _ h

theorem head_wp_fmul_vec {d : Nat} {a b : Arg Val (Ty.vec d f64)}
    {va vb : Val (Ty.vec d f64)} {k : K1 rs (Ty.vec d f64)}
    (ha : a.val = va) (hb : b.val = vb)
    (h : ∀ r : Val (Ty.vec d f64),
      vecFloatRel2 Float.Model.UnpackedFloat.mul d va vb r → W (k (r, ()))) :
    W (.let_ (Op.mk (.fmul (Ty.vec d f64)) (a, b, ())) k) := by
  subst ha hb
  rw [wp_let_mk2]
  simp only [OpCode.wp_fmul]
  exact liftFloatRel2_of_vecFloatRel2 _ d a.val b.val _ h

theorem head_wp_fdiv_vec {d : Nat} {a b : Arg Val (Ty.vec d f64)}
    {va vb : Val (Ty.vec d f64)} {k : K1 rs (Ty.vec d f64)}
    (ha : a.val = va) (hb : b.val = vb)
    (h : ∀ r : Val (Ty.vec d f64),
      vecFloatRel2 Float.Model.UnpackedFloat.div d va vb r → W (k (r, ()))) :
    W (.let_ (Op.mk (.fdiv (Ty.vec d f64)) (a, b, ())) k) := by
  subst ha hb
  rw [wp_let_mk2]
  simp only [OpCode.wp_fdiv]
  exact liftFloatRel2_of_vecFloatRel2 _ d a.val b.val _ h

theorem head_wp_ffma_vec {d : Nat} {a b c : Arg Val (Ty.vec d f64)}
    {va vb vc : Val (Ty.vec d f64)} {k : K1 rs (Ty.vec d f64)}
    (ha : a.val = va) (hb : b.val = vb) (hc : c.val = vc)
    (h : ∀ r : Val (Ty.vec d f64),
      vecFloatRel3 Float.Model.UnpackedFloat.fma d va vb vc r → W (k (r, ()))) :
    W (.let_ (Op.mk (.ffma (Ty.vec d f64)) (a, b, c, ())) k) := by
  subst ha hb hc
  rw [wp_let_mk3]
  simp only [OpCode.wp_ffma]
  exact liftFloatRel3_of_vecFloatRel3 _ d a.val b.val c.val _ h

/-! ### Packed `Ty.vec k f64` ↔ `array64` memory bridges -/

/-- Flatten a `2^k`-lane `f64` vector into a `List (BitVec 64)` of length `2^k` in lane order. -/
@[expose] def vecF64ToList : (k : Nat) → Val (Ty.vec k f64) → List (BitVec 64)
  | 0, x => [x]
  | k + 1, (lo, hi) => vecF64ToList k lo ++ vecF64ToList k hi

/-- Pack a `List (BitVec 64)` into a `2^k`-lane `f64` vector (in lane order). -/
@[expose] def vecF64OfList : (k : Nat) → List (BitVec 64) → Val (Ty.vec k f64)
  | 0, xs => xs.getD 0 0#64
  | k + 1, xs => (vecF64OfList k (xs.take (2 ^ k)), vecF64OfList k (xs.drop (2 ^ k)))

@[grind =] theorem vecF64ToList_length : ∀ (k : Nat) (v : Val (Ty.vec k f64)),
    (vecF64ToList k v).length = 2 ^ k
  | 0, _ => rfl
  | k + 1, (lo, hi) => by
    simp only [vecF64ToList, List.length_append, vecF64ToList_length k]
    rw [Nat.pow_succ, Nat.mul_two]

theorem vecF64OfList_toList : ∀ (k : Nat) (v : Val (Ty.vec k f64)),
    vecF64OfList k (vecF64ToList k v) = v
  | 0, _ => rfl
  | k + 1, (lo, hi) => by
    simp only [vecF64ToList, vecF64OfList]
    have hlen : (vecF64ToList k lo).length = 2 ^ k := vecF64ToList_length k lo
    rw [List.take_left' hlen, List.drop_left' hlen, vecF64OfList_toList k lo,
      vecF64OfList_toList k hi]

theorem vecF64ToList_ofList : ∀ (k : Nat) (ys : List (BitVec 64)),
    ys.length = 2 ^ k → vecF64ToList k (vecF64OfList k ys) = ys
  | 0, [y], _ => rfl
  | 0, [], h => by simp at h
  | 0, _ :: _ :: _, h => by simp at h
  | k + 1, ys, h => by
    simp only [vecF64OfList, vecF64ToList]
    have hle : 2 ^ k ≤ ys.length := by
      rw [h, Nat.pow_succ, Nat.mul_two]; exact Nat.le_add_right _ _
    have h1 : (ys.take (2 ^ k)).length = 2 ^ k := List.length_take_of_le hle
    have h2 : (ys.drop (2 ^ k)).length = 2 ^ k := by
      rw [List.length_drop, h, Nat.pow_succ, Nat.mul_two, Nat.add_sub_cancel]
    rw [vecF64ToList_ofList k _ h1, vecF64ToList_ofList k _ h2, List.take_append_drop]

theorem lane_vecF64OfList : ∀ (k : Nat) (ys : List (BitVec 64)) (i : Nat),
    i < 2 ^ k → lane k (vecF64OfList k ys) i = ys.getD i 0#64
  | 0, ys, i, hi => by
    have : i = 0 := Nat.le_zero.mp (Nat.le_of_lt_succ hi)
    subst this; rfl
  | k + 1, ys, i, hi => by
    simp only [lane, vecF64OfList]
    split
    · rename_i hlt
      rw [lane_vecF64OfList k _ i hlt]
      simp only [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hlt]
    · rename_i hge
      have hle : 2 ^ k ≤ i := Nat.le_of_not_lt hge
      have hsub : i - 2 ^ k < 2 ^ k := by
        rw [Nat.pow_succ, Nat.mul_two] at hi
        exact Nat.sub_lt_left_of_lt_add hle hi
      rw [lane_vecF64OfList k _ (i - 2 ^ k) hsub]
      simp only [List.getD_eq_getElem?_getD, List.getElem?_drop]
      congr 2; exact Nat.add_sub_of_le hle

/-- Lane extraction from a flattened `vecF64ToList`. -/
theorem vecF64ToList_getD {d l : Nat} {v : Val (Ty.vec d f64)} (hl : l < 2 ^ d) :
    (vecF64ToList d v).getD l 0#64 = lane d v l := by
  have h := lane_vecF64OfList d (vecF64ToList d v) l hl
  rw [vecF64OfList_toList] at h
  exact h.symm

/-- Lane extraction from a sliced `array64` vector load. -/
theorem lane_vecF64OfList_slice {d i l : Nat} {xs : List (BitVec 64)}
    (_hi : i + 2 ^ d ≤ xs.length) (hl : l < 2 ^ d) :
    lane d (vecF64OfList d ((xs.drop i).take (2 ^ d))) l = xs.getD (i + l) 0#64 := by
  rw [lane_vecF64OfList d _ l hl]
  simp only [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hl, List.getElem?_drop]

/-- `getD` characterization after `stepStoreVecF64` repacks an `array64` slice. -/
theorem array64_splice_vecF64_getD {d i idx : Nat} {xs : List (BitVec 64)}
    {v : Val (Ty.vec d f64)}
    (hi : i + 2 ^ d ≤ xs.length) (_hidx : idx < xs.length) :
    (xs.take i ++ vecF64ToList d v ++ xs.drop (i + 2 ^ d)).getD idx 0#64 =
      if i ≤ idx ∧ idx < i + 2 ^ d then lane d v (idx - i) else xs.getD idx 0#64 := by
  have hlen1 : (xs.take i).length = i := by
    rw [List.length_take]
    exact Nat.min_eq_left (Nat.le_trans (Nat.le_add_right i (2 ^ d)) hi)
  have hlen2 : (vecF64ToList d v).length = 2 ^ d := vecF64ToList_length d v
  have hlen12 : (xs.take i ++ vecF64ToList d v).length = i + 2 ^ d := by
    rw [List.length_append, hlen1, hlen2]
  by_cases hmid : i ≤ idx ∧ idx < i + 2 ^ d
  · simp only [hmid, and_self, ↓reduceIte]
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by rw [hlen12]; exact hmid.2),
      List.getElem?_append_right (by rw [hlen1]; exact hmid.1), hlen1, ← List.getD_eq_getElem?_getD]
    exact vecF64ToList_getD (Nat.sub_lt_left_of_lt_add hmid.1 hmid.2)
  · simp only [hmid, ↓reduceIte]
    by_cases hlo : idx < i
    · rw [List.getD_eq_getElem?_getD,
        List.getElem?_append_left
          (by rw [hlen12]; exact Nat.lt_of_lt_of_le hlo (Nat.le_add_right i _)),
        List.getElem?_append_left (by rw [hlen1]; exact hlo), List.getElem?_take_of_lt hlo,
        ← List.getD_eq_getElem?_getD]
    · have hhi : i + 2 ^ d ≤ idx := Nat.le_of_not_lt fun h => hmid ⟨Nat.le_of_not_lt hlo, h⟩
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by rw [hlen12]; exact hhi),
        hlen12, List.getElem?_drop, ← List.getD_eq_getElem?_getD]
      congr 1; exact Nat.add_sub_of_le hhi

/-- Arbitrary power-of-2 stride mask: `n &&& ~~~(2^k - 1) = n - n % 2^k`. -/
theorem bv64_and_not_pow2_sub1_toNat (k : Nat) (hk : k ≤ 63) (n : BitVec 64) :
    (n &&& ~~~(BitVec.ofNat 64 (2 ^ k - 1))).toNat = n.toNat - n.toNat % 2 ^ k := by
  have hdiv : n.toNat - n.toNat % 2 ^ k = (n.toNat >>> k) <<< k := by
    rw [Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
    have hdm := Nat.div_add_mod n.toNat (2 ^ k)
    rw [Nat.mul_comm] at hdm
    conv => lhs; arg 1; rw [← hdm]
    exact Nat.add_sub_cancel _ _
  rw [hdiv]
  apply Nat.eq_of_testBit_eq
  intro j
  rw [BitVec.testBit_toNat, BitVec.getLsbD_and, BitVec.getLsbD_not,
    BitVec.getLsbD_ofNat, Nat.testBit_shiftLeft, Nat.testBit_shiftRight,
    Nat.testBit_two_pow_sub_one]
  by_cases hj : j < 64
  · simp only [hj, decide_true, Bool.true_and]
    rw [← BitVec.testBit_toNat]
    by_cases hjk : k ≤ j
    · simp [hjk, Nat.not_lt.mpr hjk, Nat.add_sub_cancel' hjk]
    · simp [hjk, Nat.lt_of_not_ge hjk]
  · have hge : 64 ≤ j := Nat.le_of_not_lt hj
    have hnTest : n.toNat.testBit j = false :=
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le n.isLt (Nat.pow_le_pow_right (by decide) hge))
    have hkj : k ≤ j := Nat.le_trans hk (Nat.le_trans (by decide : 63 ≤ 64) hge)
    simp only [hj, decide_false, Bool.false_and, Bool.and_false, hkj, decide_true, Bool.true_and]
    rw [Nat.add_sub_cancel' hkj, hnTest]

/-- Arbitrary power-of-2 stride loop measure step (generalizes `bv64_measure_sub4`). -/
theorem bv64_measure_sub_pow2 {k : Nat} {x : BitVec 64} {n : Nat}
    (hk : k ≤ 63) (hlt : x.toNat < n - n % 2 ^ k) (hmod : x.toNat % 2 ^ k = 0)
    (hn : n < 2 ^ 64) :
    (x + BitVec.ofNat 64 (2 ^ k)).toNat = x.toNat + 2 ^ k ∧
    x.toNat + 2 ^ k ≤ n ∧
    (n - n % 2 ^ k) - (x + BitVec.ofNat 64 (2 ^ k)).toNat < (n - n % 2 ^ k) - x.toNat ∧
    (x + BitVec.ofNat 64 (2 ^ k)).toNat ≤ n - n % 2 ^ k ∧
    (x + BitVec.ofNat 64 (2 ^ k)).toNat % 2 ^ k = 0 := by
  have hpowPos : 0 < 2 ^ k := Nat.two_pow_pos k
  have hpowLt : 2 ^ k < 2 ^ 64 :=
    Nat.pow_lt_pow_right (by decide) (Nat.lt_of_le_of_lt hk (by decide))
  have hmodN : (n - n % 2 ^ k) % 2 ^ k = 0 := by
    have hdm := Nat.div_add_mod n (2 ^ k)
    have heq : n - n % 2 ^ k = 2 ^ k * (n / 2 ^ k) := by
      conv => lhs; arg 1; rw [← hdm]
      exact Nat.add_sub_cancel _ _
    rw [heq, Nat.mul_mod_right]
  have hle : x.toNat + 2 ^ k ≤ n - n % 2 ^ k := by
    have hx : x.toNat = 2 ^ k * (x.toNat / 2 ^ k) := by
      have hdm := Nat.div_add_mod x.toNat (2 ^ k)
      rw [hmod, Nat.add_zero] at hdm; exact hdm.symm
    have hm : n - n % 2 ^ k = 2 ^ k * ((n - n % 2 ^ k) / 2 ^ k) := by
      have hdm := Nat.div_add_mod (n - n % 2 ^ k) (2 ^ k)
      rw [hmodN, Nat.add_zero] at hdm; exact hdm.symm
    have hdivLt : x.toNat / 2 ^ k < (n - n % 2 ^ k) / 2 ^ k := by
      match Nat.lt_or_ge (x.toNat / 2 ^ k) ((n - n % 2 ^ k) / 2 ^ k) with
      | .inl h => exact h
      | .inr hge =>
        have h1 : n - n % 2 ^ k ≤ x.toNat := by
          rw [hm, hx]; exact Nat.mul_le_mul_left (2 ^ k) hge
        exact absurd hlt (Nat.not_lt.mpr h1)
    have hmul : 2 ^ k * (x.toNat / 2 ^ k + 1) ≤ 2 ^ k * ((n - n % 2 ^ k) / 2 ^ k) :=
      Nat.mul_le_mul_left (2 ^ k) hdivLt
    rw [Nat.mul_add, Nat.mul_one, ← hx, ← hm] at hmul
    exact hmul
  have hle_n : x.toNat + 2 ^ k ≤ n := Nat.le_trans hle (Nat.sub_le n _)
  have hadd : (x + BitVec.ofNat 64 (2 ^ k)).toNat = x.toNat + 2 ^ k := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hpowLt,
      Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hle_n hn)]
  refine ⟨hadd, hle_n, ?_, hadd ▸ hle, ?_⟩
  · rw [hadd]
    exact Nat.sub_lt_sub_left hlt (Nat.lt_add_of_pos_right hpowPos)
  · rw [hadd, Nat.add_mod, hmod, Nat.mod_self, Nat.add_zero, Nat.zero_mod]

theorem vecF64_size : ∀ k : Nat, (Ty.vec k f64).size = 64 * 2 ^ k
  | 0 => rfl
  | k + 1 => by
    simp only [Ty.size, vecF64_size k]
    rw [Nat.pow_succ, Nat.mul_two, Nat.mul_add]

theorem vecF64_bytes (k : Nat) : (Ty.vec k f64).bytes = 8 * 2 ^ k := by
  simp only [Ty.bytes, vecF64_size]
  rw [show 64 * 2 ^ k = 8 * (8 * 2 ^ k) by rw [← Nat.mul_assoc],
    Nat.mul_add_div (by decide : 0 < 8), show 7 / 8 = 0 from rfl, Nat.add_zero]

private theorem toBytes_append_nat_fc (a b n : Nat) :
    Int.toBytes (a + b) (n : Int) =
      Int.toBytes a (n : Int) ++ Int.toBytes b ((n / 256 ^ a : Nat) : Int) := by
  induction a generalizing n with
  | zero => simp [Int.toBytes]
  | succ a ih =>
    rw [Nat.succ_add, Int.toBytes, Int.toBytes, List.cons_append]
    congr 1
    have h1 : (n : Int) / 256 = ((n / 256 : Nat) : Int) := (Int.natCast_ediv n 256).symm
    rw [h1, ih (n / 256), Nat.div_div_eq_div_mul, Nat.mul_comm 256, ← Nat.pow_succ]

private theorem toBytes_bv_toInt_eq_toNat_fc (n : Nat) (b : BitVec (8 * n)) :
    Int.toBytes n b.toInt = Int.toBytes n (b.toNat : Int) := by
  rw [← Int.toBytes_emod n b.toInt, ← Int.toBytes_emod n (b.toNat : Int)]
  congr 1
  dsimp only [Int.take]
  rw [BitVec.toInt_eq_msb_cond]
  have ha : 0 ≤ (b.toNat : Int) ∧ (b.toNat : Int) < (2 ^ (8 * n) : Int) :=
    ⟨Int.natCast_nonneg _, by exact_mod_cast b.isLt⟩
  cases b.msb
  · simp [Int.emod_eq_of_lt ha.1 ha.2]
  · simp only [↓reduceIte]
    have hpow : (2 : Int) ^ (8 * n) = ((2 ^ (8 * n) : Nat) : Int) := by push_cast; rfl
    rw [← hpow, Int.sub_emod_right, Int.emod_eq_of_lt ha.1 ha.2]

private theorem bytesOf_i64_append (xs ys : List (BitVec 64)) :
    bytesOf (t := i64) (xs ++ ys) = bytesOf (t := i64) xs ++ bytesOf (t := i64) ys :=
  List.flatMap_append

theorem toBytes_vecF64_eq_bytesOf : ∀ (k : Nat) (v : Val (Ty.vec k f64)),
    Int.toBytes (Ty.vec k f64).bytes
      ((toBits (Ty.vec k f64) v).setWidth (8 * (Ty.vec k f64).bytes)).toInt =
      bytesOf (t := i64) (vecF64ToList k v)
  | 0, x => by
    simp only [Ty.vec, vecF64ToList, bytesOf, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      toBits, Ty.bytes, Ty.size, f64, i64, Fmt.width, BitVec.setWidth_eq]
  | k + 1, (lo, hi) => by
    have hsz : (Ty.vec (k + 1) f64).size = 8 * (Ty.vec (k + 1) f64).bytes := by
      rw [vecF64_size, vecF64_bytes, ← Nat.mul_assoc]
    have hszk : (Ty.vec k f64).size = 8 * (Ty.vec k f64).bytes := by
      rw [vecF64_size, vecF64_bytes, ← Nat.mul_assoc]
    have hb : (Ty.vec (k + 1) f64).bytes = (Ty.vec k f64).bytes + (Ty.vec k f64).bytes := by
      rw [vecF64_bytes, vecF64_bytes, Nat.pow_succ, Nat.mul_two, Nat.mul_add]
    let n := (Ty.vec k f64).bytes
    have hbv : ((toBits (Ty.vec (k + 1) f64) (lo, hi)).setWidth
        (8 * (Ty.vec (k + 1) f64).bytes)).toNat =
        (toBits (Ty.vec k f64) hi).toNat * 2 ^ (8 * n) + (toBits (Ty.vec k f64) lo).toNat := by
      rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by rw [← hsz]; exact (toBits _ _).isLt)]
      simp only [Ty.vec, toBits, BitVec.toNat_cast, BitVec.toNat_append]
      rw [← Nat.shiftLeft_add_eq_or_of_lt (toBits (Ty.vec k f64) lo).isLt, Nat.shiftLeft_eq]
      exact congrArg
        (fun p => (toBits (Ty.vec k f64) hi).toNat * 2 ^ p + (toBits (Ty.vec k f64) lo).toNat) hszk
    rw [toBytes_bv_toInt_eq_toNat_fc, hbv, hb, toBytes_append_nat_fc n n]
    have hpow256 : 256 ^ n = 2 ^ (8 * n) := by
      rw [show (256 : Nat) = 2 ^ 8 from rfl, ← Nat.pow_mul]
    have hlo_lt : (toBits (Ty.vec k f64) lo).toNat < 2 ^ (8 * n) := by
      rw [← hszk]; exact (toBits _ _).isLt
    have hdiv : ((toBits (Ty.vec k f64) hi).toNat * 2 ^ (8 * n) +
        (toBits (Ty.vec k f64) lo).toNat) / 256 ^ n = (toBits (Ty.vec k f64) hi).toNat := by
      rw [hpow256, Nat.mul_comm _ (2 ^ (8 * n)), Nat.mul_add_div (Nat.two_pow_pos _),
        Nat.div_eq_of_lt hlo_lt, Nat.add_zero]
    have hmod : (((toBits (Ty.vec k f64) hi).toNat * 2 ^ (8 * n) +
        (toBits (Ty.vec k f64) lo).toNat : Nat) : Int) % (2 : Int) ^ (8 * n) =
        ((toBits (Ty.vec k f64) lo).toNat : Int) % (2 : Int) ^ (8 * n) := by
      push_cast
      rw [Int.add_comm, Int.add_mul_emod_self_right]
    rw [hdiv, ← Int.toBytes_emod n (((_ : Nat) : Int))]
    dsimp only [Int.take]
    rw [hmod]
    change Int.toBytes n (Int.take ((toBits (Ty.vec k f64) lo).toNat : Int) (8 * n)) ++ _ = _
    rw [Int.toBytes_emod]
    have ihLo := toBytes_vecF64_eq_bytesOf k lo
    have ihHi := toBytes_vecF64_eq_bytesOf k hi
    have htoNat : ∀ v : Val (Ty.vec k f64),
        Int.toBytes n ((toBits (Ty.vec k f64) v).toNat : Int) =
          Int.toBytes n ((toBits (Ty.vec k f64) v).setWidth (8 * n)).toInt := fun v => by
      rw [toBytes_bv_toInt_eq_toNat_fc, BitVec.toNat_setWidth,
        Nat.mod_eq_of_lt (by rw [← hszk]; exact (toBits _ _).isLt)]
    rw [htoNat lo, htoNat hi, ihLo, ihHi, vecF64ToList, bytesOf_i64_append]

private theorem array64_eq_bytesOf_i64 {a : BitVec 64} {ys : List (BitVec 64)}
    (hfit : 8 * ys.length ≤ 2 ^ 64) :
    array64 a ys = Eq ((bytesOf (t := i64) ys).At a) := by
  funext m
  rw [array64_eq_array]
  exact propext ⟨fun hm => (array_eq_bytesOf (t := i64) a ys hfit hm).symm,
    fun hm => hm ▸ array_bytes (t := i64) a ys hfit⟩

theorem loadVal_vecF64_of_array64 {k : Nat} {m : Mem 64} {a : BitVec 64}
    {ys : List (BitVec 64)} {R : Mem 64 → Prop}
    (h : (array64 a ys ⋆ R) m) (hlen : ys.length = 2 ^ k) (hw : 8 * 2 ^ k ≤ 2 ^ 64) :
    loadVal m (Ty.vec k f64) a = some (vecF64OfList k ys) := by
  have hfit : 8 * ys.length ≤ 2 ^ 64 := hlen ▸ hw
  rw [array64_eq_bytesOf_i64 hfit] at h
  have hv := toBytes_vecF64_eq_bytesOf k (vecF64OfList k ys)
  rw [vecF64ToList_ofList k ys hlen] at hv
  rw [← hv] at h
  have hbw : (Ty.vec k f64).bytes ≤ 2 ^ 64 := by rw [vecF64_bytes]; exact hw
  have hload := Mem.loadInt_sep _ a (Ty.vec k f64).bytes R m h (Int.toBytes_length _ _) hbw
  have hsz : (Ty.vec k f64).size = 8 * (Ty.vec k f64).bytes := by
    rw [vecF64_size, vecF64_bytes, ← Nat.mul_assoc]
  cases k with
  | zero =>
    unfold loadVal
    rw [hload]
    dsimp only [Option.bind, Ty.vec, ofBits, toBits]
    congr 1
    exact BitVec.ofInt_ofBytes_toBytes 64 8 rfl _
  | succ k' =>
    unfold loadVal
    rw [hload]
    dsimp only [Option.bind, Ty.vec]
    congr 1
    have hcast : BitVec.ofInt ((Ty.vec k' f64).size + (Ty.vec k' f64).size)
        (Int.ofBytes (Int.toBytes (Ty.vec (k' + 1) f64).bytes
          ((toBits (Ty.vec (k' + 1) f64) (vecF64OfList (k' + 1) ys)).setWidth
            (8 * (Ty.vec (k' + 1) f64).bytes)).toInt)) =
        toBits (Ty.vec (k' + 1) f64) (vecF64OfList (k' + 1) ys) := by
      have h1 := BitVec.ofInt_ofBytes_toBytes (8 * (Ty.vec (k' + 1) f64).bytes)
        (Ty.vec (k' + 1) f64).bytes rfl
        ((toBits (Ty.vec (k' + 1) f64) (vecF64OfList (k' + 1) ys)).setWidth
          (8 * (Ty.vec (k' + 1) f64).bytes))
      apply BitVec.eq_of_toNat_eq
      have h2 := congrArg BitVec.toNat h1
      simp only [BitVec.toNat_ofInt, BitVec.toNat_setWidth] at h2 ⊢
      have hsz' : (Ty.vec k' f64).size + (Ty.vec k' f64).size = 8 * (Ty.vec (k' + 1) f64).bytes :=
        hsz
      have h3 : (Int.ofBytes (Int.toBytes (Ty.vec (k' + 1) f64).bytes
          ((toBits (Ty.vec (k' + 1) f64) (vecF64OfList (k' + 1) ys)).setWidth
            (8 * (Ty.vec (k' + 1) f64).bytes)).toInt) %
          ((2 ^ ((Ty.vec k' f64).size + (Ty.vec k' f64).size) : Nat) : Int)).toNat =
          (Int.ofBytes (Int.toBytes (Ty.vec (k' + 1) f64).bytes
            ((toBits (Ty.vec (k' + 1) f64) (vecF64OfList (k' + 1) ys)).setWidth
              (8 * (Ty.vec (k' + 1) f64).bytes)).toInt) %
            ((2 ^ (8 * (Ty.vec (k' + 1) f64).bytes) : Nat) : Int)).toNat := by rw [hsz']
      rw [h3, h2, Nat.mod_eq_of_lt (by rw [← hsz]; exact (toBits _ _).isLt)]
    rw [hcast, ofBits_toBits]

theorem storeOk_vecF64_of_array64 {k : Nat} {m : Mem 64} {a : BitVec 64}
    {ys : List (BitVec 64)} {R : Mem 64 → Prop}
    (h : (array64 a ys ⋆ R) m) (hlen : ys.length = 2 ^ k) (hw : 8 * 2 ^ k ≤ 2 ^ 64) :
    storeOk m (Ty.vec k f64) a := by
  have hfit : 8 * ys.length ≤ 2 ^ 64 := hlen ▸ hw
  rw [array64_eq_bytesOf_i64 hfit] at h
  have hlenB : (bytesOf (t := i64) ys).length = (Ty.vec k f64).bytes := by
    rw [bytesOf_length, vecF64_bytes, hlen]; rfl
  have hbw : (Ty.vec k f64).bytes ≤ 2 ^ 64 := by rw [vecF64_bytes]; exact hw
  exact ⟨_, Mem.loadInt_sep _ a (Ty.vec k f64).bytes R m h hlenB hbw⟩

theorem storeMem_vecF64_array64 {k : Nat} {m : Mem 64} {a : BitVec 64}
    {ys : List (BitVec 64)} {R : Mem 64 → Prop}
    (h : (array64 a ys ⋆ R) m) (hlen : ys.length = 2 ^ k) (hw : 8 * 2 ^ k ≤ 2 ^ 64)
    (v : Val (Ty.vec k f64)) :
    (array64 a (vecF64ToList k v) ⋆ R) (storeMem m (Ty.vec k f64) a v) := by
  have hfit : 8 * ys.length ≤ 2 ^ 64 := hlen ▸ hw
  have hfitV : 8 * (vecF64ToList k v).length ≤ 2 ^ 64 := by
    rw [vecF64ToList_length]; exact hw
  rw [array64_eq_bytesOf_i64 hfit] at h
  rw [array64_eq_bytesOf_i64 hfitV, ← toBytes_vecF64_eq_bytesOf k v]
  have hlenB : (bytesOf (t := i64) ys).length = (Ty.vec k f64).bytes := by
    rw [bytesOf_length, vecF64_bytes, hlen]; rfl
  exact Mem.storeInt_sep a (Ty.vec k f64).bytes _ R m ⟨h, hlenB⟩ _

theorem head_wp_load_vecF64 {d : Nat} {a : Arg Val i64} {addr : BitVec 64}
    {ys : List (BitVec 64)} {R : Mem 64 → Prop} {k : Val (Ty.vec d f64) → Expr Val Cont rs}
    (ha : a.val = addr) (hm : (array64 addr ys ⋆ R) m) (hlen : ys.length = 2 ^ d)
    (hw : 8 * 2 ^ d ≤ 2 ^ 64) (hk : W (k (vecF64OfList d ys))) :
    W (.load (Ty.vec d f64) a k) :=
  ⟨vecF64OfList d ys, ha ▸ loadVal_vecF64_of_array64 hm hlen hw, hk⟩

theorem head_wp_store_vecF64 {d : Nat} {v : Arg Val (Ty.vec d f64)} {a : Arg Val i64}
    {val : Val (Ty.vec d f64)} {addr : BitVec 64} {ys : List (BitVec 64)} {R : Mem 64 → Prop}
    {k : Expr Val Cont rs}
    (hv : v.val = val) (ha : a.val = addr) (hm : (array64 addr ys ⋆ R) m)
    (hlen : ys.length = 2 ^ d) (hw : 8 * 2 ^ d ≤ 2 ^ 64)
    (hk : ∀ m', (array64 addr (vecF64ToList d val) ⋆ R) m' → wp Γ Q X k m') :
    W (.store v a k) := by
  subst hv ha
  exact ⟨storeOk_vecF64_of_array64 hm hlen hw, hk _ (storeMem_vecF64_array64 hm hlen hw v.val)⟩

/-! ### Memory, control, and terminal head lemmas -/

theorem head_wp_load {t : Ty} {a : Arg Val i64} {addr : BitVec 64} {k : Val t → Expr Val Cont rs}
    {v : Val t} (ha : a.val = addr) (hl : loadVal m t addr = some v) (hk : W (k v)) :
    W (.load t a k) := ⟨v, ha ▸ hl, hk⟩

theorem head_wp_store {t : Ty} {v : Arg Val t} {a : Arg Val i64} {val : Val t} {addr : BitVec 64}
    {k : Expr Val Cont rs} {P R : Mem 64 → Prop} (hv : v.val = val) (ha : a.val = addr)
    (hs : storeOk m t addr ∧ (P ⋆ R) (storeMem m t addr val))
    (hk : ∀ m', (P ⋆ R) m' → wp Γ Q X k m') : W (.store v a k) :=
  ⟨ha ▸ hs.1, hk _ (hv ▸ ha ▸ hs.2)⟩

theorem head_wp_jnz {c : Arg Val .bool} {vc : Bool} {e₁ e₂ : Expr Val Cont rs} (hc : c.val = vc)
    (h₁ : vc = true → W e₁) (h₂ : vc = false → W e₂) : W (.jnz c e₁ e₂) :=
  ⟨fun h => h₁ (hc ▸ h), fun h => h₂ (hc ▸ h)⟩

theorem head_wp_jump {ts : List Ty} {L L' : Cont ts} {args : Tup (Arg Val) ts} {vs : Tup Val ts}
    (hL : L = L') (hvs : vals args = vs) (h : L' vs m) : W (.jump L args) := by
  subst hL; subst hvs; exact h

theorem head_wp_ret {args : Tup (Arg Val) rs} {vs : Tup Val rs}
    (hvs : vals args = vs) (h : Q vs m) : W (.ret args) := by subst hvs; exact h

theorem head_wp_exit {as : List Ty} {f : Sym} {args : Tup (Arg Val) as} {vs : Tup Val as}
    (hvs : vals args = vs) (h : X f as vs m) : W (.exit f args) := by subst hvs; exact h

theorem head_wp_call {as bs : List Ty} {hint : InlineHint} {f : Sym} {args : Tup (Arg Val) as}
    {vs : Tup Val as} {k : Tup Val bs → Expr Val Cont rs}
    (hvs : vals args = vs) (h : Γ f as bs vs m (fun r m' => wp Γ Q X (k r) m') X) :
    W (.call f (hint := hint) args k) := by
  subst hvs; exact wp_call_of_spec args k h

theorem head_wp_call_ret {as bs : List Ty} {hint : InlineHint} {f : Sym} {args : Tup (Arg Val) as}
    {vs : Tup Val as} {retK : Tup Val bs → Tup (Arg Val) rs} {outPost : Post bs}
    (hvs : vals args = vs) (hks : (fun r m' => Q (vals (retK r)) m') = outPost)
    (h : Γ f as bs vs m outPost X) :
    W (.call f (hint := hint) args fun r => .ret (retK r)) := by
  subst hvs; subst hks
  refine wp_call_of_spec _ _ ?_
  simp only [wp_ret]; exact h

theorem head_wp_callTable {as bs : List Ty} {tbl : CallTable}
    {idx : Arg Val i32} {vidx : BitVec 32} {args : Tup (Arg Val) as} {vs : Tup Val as}
    {k : Tup Val bs → Expr Val Cont rs}
    (hidx : idx.val = vidx) (hvs : vals args = vs)
    {f : Sym} (hf : tbl.targets[vidx.toNat]? = some f)
    (h : Γ f as bs vs m (fun r m' => wp Γ Q X (k r) m') X) :
    W (.callTable tbl idx args k) := by
  subst hidx; subst hvs; exact wp_callTable_of_spec idx args k hf h

theorem head_wp_callTable_hasTable {as bs : List Ty} {tbl : CallTable}
    {specs : Nat → Spec as bs}
    {idx : Arg Val i32} {vidx : BitVec 32} {args : Tup (Arg Val) as} {vs : Tup Val as}
    {k : Tup Val bs → Expr Val Cont rs}
    (hidx : idx.val = vidx) (hvs : vals args = vs)
    (htbl : Γ.HasTable tbl specs)
    (hlt : vidx.toNat < tbl.targets.length)
    (h : specs vidx.toNat vs m (fun r m' => wp Γ Q X (k r) m') X) :
    W (.callTable tbl idx args k) := by
  subst hidx; subst hvs
  exact Env.HasTable.wp_callTable htbl hlt h

theorem head_wp_callTable_ret {as bs : List Ty} {tbl : CallTable}
    {specs : Nat → Spec as bs}
    {idx : Arg Val i32} {vidx : BitVec 32} {args : Tup (Arg Val) as} {vs : Tup Val as}
    {retK : Tup Val bs → Tup (Arg Val) rs} {outPost : Post bs}
    (hidx : idx.val = vidx) (hvs : vals args = vs)
    (hks : (fun r m' => Q (vals (retK r)) m') = outPost)
    (htbl : Γ.HasTable tbl specs)
    (hlt : vidx.toNat < tbl.targets.length)
    (h : specs vidx.toNat vs m outPost X) :
    W (.callTable tbl idx args fun r => .ret (retK r)) := by
  subst hidx; subst hvs; subst hks
  refine Env.HasTable.wp_callTable htbl hlt ?_
  simp only [wp_ret]; exact h

theorem head_wp_stackalloc {ts : List Ty} {size align : Nat}
    {body : Val i64 → Cont ts → Expr Val Cont rs} {k : Tup Val ts → Expr Val Cont rs}
    {H : Mem 64 → Prop} (hm : H m) (hok : StackAllocOk size align)
    (hbody : ∀ (p : BitVec 64) (bs : List UInt8),
      aligned p align → bs.length = size →
      ∀ m_all, (H ⋆ bytes p bs) m_all →
      ∀ (done : Cont ts),
        (∀ res m_out, (∃ m', (Eq m' ⋆ region p size) m_out ∧ wp Γ Q X (k res) m') →
          done res m_out) →
        wp Γ (fun r m_out => ∃ m', (Eq m' ⋆ region p size) m_out ∧ Q r m')
          (fun f cs xs => X f cs xs ⋆ region p size)
          (body p done) m_all) :
    W (.stackalloc size align body k) := by
  refine ⟨hok, fun p bs hal hlen m_all hm_eq done hdone => ?_⟩
  have hm_H : (H ⋆ bytes p bs) m_all :=
    Std.ExtHashMap.sep_mono (fun _ h => h ▸ hm) (fun _ h => h) hm_eq
  exact hbody p bs hal hlen m_all hm_H done hdone

theorem head_wp_stackalloc_tail {ts : List Ty} {size align : Nat}
    {body : Val i64 → Cont ts → Expr Val Cont rs} {retK : Tup Val ts → Tup (Arg Val) rs}
    {outQ : Post ts} {H : Mem 64 → Prop}
    (hm : H m) (hks : (fun r m' => Q (vals (retK r)) m') = outQ)
    (hok : StackAllocOk size align)
    (hbody : ∀ (p : BitVec 64) (bs : List UInt8),
      aligned p align → bs.length = size →
      ∀ m_all, (H ⋆ bytes p bs) m_all →
      ∀ (done : Cont ts),
        (∀ res m_out, (∃ m', (Eq m' ⋆ region p size) m_out ∧ outQ res m') →
          done res m_out) →
        wp Γ (fun r m_out => ∃ m', (Eq m' ⋆ region p size) m_out ∧ Q r m')
          (fun f cs xs => X f cs xs ⋆ region p size)
          (body p done) m_all) :
    W (.stackalloc size align body fun r => .ret (retK r)) := by
  subst hks
  exact head_wp_stackalloc hm hok hbody

/-- Direct `stackalloc` stepper rule without requiring an explicit heap summary `H`. -/
theorem head_wp_stackalloc_direct {ts : List Ty} {size align : Nat}
    {body : Val i64 → Cont ts → Expr Val Cont rs} {k : Tup Val ts → Expr Val Cont rs}
    (hok : StackAllocOk size align)
    (hbody : ∀ (p : BitVec 64) (bs : List UInt8),
      aligned p align → bs.length = size →
      ∀ m_all, (Eq m ⋆ bytes p bs) m_all →
      ∀ (done : Cont ts),
        (∀ res m_out, (∃ m', (Eq m' ⋆ region p size) m_out ∧ wp Γ Q X (k res) m') →
          done res m_out) →
        wp Γ (fun r m_out => ∃ m', (Eq m' ⋆ region p size) m_out ∧ Q r m')
          (fun f cs xs => X f cs xs ⋆ region p size)
          (body p done) m_all) :
    W (.stackalloc size align body k) :=
  ⟨hok, hbody⟩

theorem reclaim_stackalloc_of_framed {p : BitVec 64} {size : Nat} {m_out : Mem 64}
    {bs : List UInt8} {R Goal : Mem 64 → Prop}
    (hmem : (bytes p bs ⋆ R) m_out) (hlen : bs.length = size)
    (hcont : ∀ m', R m' → Goal m') :
    ∃ m', (Eq m' ⋆ region p size) m_out ∧ Goal m' := by
  rw [Std.ExtHashMap.sep_comm] at hmem
  have h1 : (R ⋆ region p size) m_out :=
    Std.ExtHashMap.sep_mono (fun _ h => h) (fun _ hb => ⟨bs, hlen, hb.symm⟩) hmem
  have h2 : ((fun m' => ∃ m₀, m₀ = m' ∧ R m₀) ⋆ region p size) m_out :=
    Std.ExtHashMap.sep_mono (fun m' hr => ⟨m', rfl, hr⟩) (fun _ h => h) h1
  rw [sep_ex_l] at h2
  obtain ⟨m', hm'⟩ := h2
  have h3 : (Eq m' ⋆ region p size) m_out ∧ R m' := by
    have := sep_pure_l.mp (Std.ExtHashMap.sep_mono
      (fun _ ⟨heq, hr⟩ => ⟨hr, heq⟩) (fun _ h => h) hm')
    exact ⟨this.2, this.1⟩
  exact ⟨m', h3.1, hcont m' h3.2⟩

end HeadLemmas

end FC.Head

end
