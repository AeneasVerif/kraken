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

theorem head_wp_rotr {n : Nat} {a b : Arg Val (.bits n)} {va vb : BitVec n} {k : K1 rs (.bits n)}
    (ha : a.val = va) (hb : b.val = vb) (h : W (k (va.rotateRight (vb.toNat % n), ()))) :
    W (.let_ (Op.mk (.rotr (.bits n)) (a, b, ())) k) := by
  subst ha hb
  simpa only [wp_let_rotr_eq, lift2] using h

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
