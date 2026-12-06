module

public import LeanQbe.T.Logic.FrameCalc.HeadRules

/-!
# `FrameCalc.HeadOpRules`: Direct `op1`/`op2`/`op3` Head Lemmas

Pure single-step `op1`/`op2`/`op3` `wp` lemmas (`0` `meta import`, `0` legacy imports) factored
into `FC.Head`.
-/

set_option autoImplicit false

public section

namespace FC.Head

open LeanQbe.T

section HeadOpLemmas
variable {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}

local notation "W " e => wp Γ Q X e m

theorem head_wp_op1_copy {t : Ty} {a : Arg Val t} {va : Val t} {k : K1 rs t}
    (ha : a.val = va) (h : W (k (va, ()))) : W (.let_ (op1 (.copy t) a) k) := head_wp_copy ha h

theorem head_wp_op1_neg {n : Nat} {a : Arg Val (.bits n)} {va : BitVec n} {k : K1 rs (.bits n)}
    (ha : a.val = va) (h : W (k (-va, ()))) : W (.let_ (op1 (.neg (.bits n)) a) k) :=
  head_wp_neg ha h

theorem head_wp_op1_not_bits {n : Nat} {a : Arg Val (.bits n)} {va : BitVec n}
    {k : K1 rs (.bits n)} (ha : a.val = va) (h : W (k (~~~va, ()))) :
    W (.let_ (op1 (.not (.bits n)) a) k) := head_wp_not_bits ha h

theorem head_wp_op1_not_bool {a : Arg Val .bool} {va : Bool} {k : K1 rs .bool}
    (ha : a.val = va) (h : W (k (!va, ()))) : W (.let_ (op1 (.not .bool) a) k) :=
  head_wp_not_bool ha h

theorem head_wp_op1_clz {n : Nat} {a : Arg Val (.bits n)} {va : BitVec n} {k : K1 rs (.bits n)}
    (ha : a.val = va) (h : W (k (va.clz, ()))) : W (.let_ (op1 (.clz n) a) k) := head_wp_clz ha h

theorem head_wp_op1_ctz {n : Nat} {a : Arg Val (.bits n)} {va : BitVec n} {k : K1 rs (.bits n)}
    (ha : a.val = va) (h : W (k (va.reverse.clz, ()))) : W (.let_ (op1 (.ctz n) a) k) :=
  head_wp_ctz ha h

theorem head_wp_op1_popcnt {n : Nat} {a : Arg Val (.bits n)} {va : BitVec n} {k : K1 rs (.bits n)}
    (ha : a.val = va) (h : W (k (va.cpop, ()))) : W (.let_ (op1 (.popcnt n) a) k) :=
  head_wp_popcnt ha h

theorem head_wp_op1_rbit {n : Nat} {a : Arg Val (.bits n)} {va : BitVec n} {k : K1 rs (.bits n)}
    (ha : a.val = va) (h : W (k (va.reverse, ()))) : W (.let_ (op1 (.rbit n) a) k) :=
  head_wp_rbit ha h

theorem head_wp_op1_zext {n w : Nat} {a : Arg Val (.bits n)} {va : BitVec n} {k : K1 rs (.bits w)}
    (ha : a.val = va) (hle : n ≤ w) (h : W (k (va.setWidth w, ()))) :
    W (.let_ (op1 (.zext n w) a) k) := head_wp_zext ha hle h

theorem head_wp_op1_zext_lit {n w : Nat} {a : Arg Val (.bits n)} {v : BitVec w}
    {k : K1 rs (.bits w)} (hle : n ≤ w) (hv : a.val.setWidth w = v) (h : W (k (v, ()))) :
    W (.let_ (op1 (.zext n w) a) k) := head_wp_zext_lit hle hv h

theorem head_wp_op1_sext {n w : Nat} {a : Arg Val (.bits n)} {va : BitVec n} {k : K1 rs (.bits w)}
    (ha : a.val = va) (hle : n ≤ w) (h : W (k (va.signExtend w, ()))) :
    W (.let_ (op1 (.sext n w) a) k) := head_wp_sext ha hle h

theorem head_wp_op1_sext_lit {n w : Nat} {a : Arg Val (.bits n)} {v : BitVec w}
    {k : K1 rs (.bits w)} (hle : n ≤ w) (hv : a.val.signExtend w = v) (h : W (k (v, ()))) :
    W (.let_ (op1 (.sext n w) a) k) := head_wp_sext_lit hle hv h

theorem head_wp_op1_trunc {n w : Nat} {a : Arg Val (.bits n)} {va : BitVec n} {k : K1 rs (.bits w)}
    (ha : a.val = va) (hle : w ≤ n) (h : W (k (va.setWidth w, ()))) :
    W (.let_ (op1 (.trunc n w) a) k) := head_wp_trunc ha hle h

theorem head_wp_op1_trunc_lit {n w : Nat} {a : Arg Val (.bits n)} {v : BitVec w}
    {k : K1 rs (.bits w)} (hle : w ≤ n) (hv : a.val.setWidth w = v) (h : W (k (v, ()))) :
    W (.let_ (op1 (.trunc n w) a) k) := head_wp_trunc_lit hle hv h

theorem head_wp_op1_ofBool {n : Nat} {a : Arg Val .bool} {va : Bool} {k : K1 rs (.bits n)}
    (ha : a.val = va) (h : W (k (BitVec.ofNat n va.toNat, ()))) :
    W (.let_ (op1 (.ofBool n) a) k) := head_wp_ofBool ha h

theorem head_wp_op2_add {n : Nat} {a b : Arg Val (.bits n)} {va vb : BitVec n}
    {k : K1 rs (.bits n)} (ha : a.val = va) (hb : b.val = vb) (h : W (k (va + vb, ()))) :
    W (.let_ (op2 (.add (.bits n)) a b) k) := head_wp_add ha hb h

theorem head_wp_op2_sub {n : Nat} {a b : Arg Val (.bits n)} {va vb : BitVec n}
    {k : K1 rs (.bits n)} (ha : a.val = va) (hb : b.val = vb) (h : W (k (va - vb, ()))) :
    W (.let_ (op2 (.sub (.bits n)) a b) k) := head_wp_sub ha hb h

theorem head_wp_op2_mul {n : Nat} {a b : Arg Val (.bits n)} {va vb : BitVec n}
    {k : K1 rs (.bits n)} (ha : a.val = va) (hb : b.val = vb) (h : W (k (va * vb, ()))) :
    W (.let_ (op2 (.mul (.bits n)) a b) k) := head_wp_mul ha hb h

theorem head_wp_op2_and {n : Nat} {a b : Arg Val (.bits n)} {va vb : BitVec n}
    {k : K1 rs (.bits n)} (ha : a.val = va) (hb : b.val = vb) (h : W (k (va &&& vb, ()))) :
    W (.let_ (op2 (.and (.bits n)) a b) k) := head_wp_and ha hb h

theorem head_wp_op2_or {n : Nat} {a b : Arg Val (.bits n)} {va vb : BitVec n}
    {k : K1 rs (.bits n)} (ha : a.val = va) (hb : b.val = vb) (h : W (k (va ||| vb, ()))) :
    W (.let_ (op2 (.or (.bits n)) a b) k) := head_wp_or ha hb h

theorem head_wp_op2_xor {n : Nat} {a b : Arg Val (.bits n)} {va vb : BitVec n}
    {k : K1 rs (.bits n)} (ha : a.val = va) (hb : b.val = vb) (h : W (k (va ^^^ vb, ()))) :
    W (.let_ (op2 (.xor (.bits n)) a b) k) := head_wp_xor ha hb h

theorem head_wp_op2_and_bool {a b : Arg Val .bool} {va vb : Bool} {k : K1 rs .bool}
    (ha : a.val = va) (hb : b.val = vb) (h : W (k (va && vb, ()))) :
    W (.let_ (op2 (.and .bool) a b) k) := head_wp_and_bool ha hb h

theorem head_wp_op2_or_bool {a b : Arg Val .bool} {va vb : Bool} {k : K1 rs .bool}
    (ha : a.val = va) (hb : b.val = vb) (h : W (k (va || vb, ()))) :
    W (.let_ (op2 (.or .bool) a b) k) := head_wp_or_bool ha hb h

theorem head_wp_op2_xor_bool {a b : Arg Val .bool} {va vb : Bool} {k : K1 rs .bool}
    (ha : a.val = va) (hb : b.val = vb) (h : W (k (va ^^ vb, ()))) :
    W (.let_ (op2 (.xor .bool) a b) k) := head_wp_xor_bool ha hb h

theorem head_wp_op2_shl {n : Nat} {a b : Arg Val (.bits n)} {va vb : BitVec n}
    {k : K1 rs (.bits n)} (ha : a.val = va) (hb : b.val = vb)
    (h : W (k (va <<< (vb.toNat % n), ()))) : W (.let_ (op2 (.shl (.bits n)) a b) k) :=
  head_wp_shl ha hb h

theorem head_wp_op2_shl_imm {n : Nat} {a b : Arg Val (.bits n)} {va : BitVec n} {c : Nat}
    {k : K1 rs (.bits n)} (ha : a.val = va) (hc : b.val.toNat % n = c) (h : W (k (va <<< c, ()))) :
    W (.let_ (op2 (.shl (.bits n)) a b) k) := head_wp_shl_imm ha hc h

theorem head_wp_op2_lshr {n : Nat} {a b : Arg Val (.bits n)} {va vb : BitVec n}
    {k : K1 rs (.bits n)} (ha : a.val = va) (hb : b.val = vb)
    (h : W (k (va >>> (vb.toNat % n), ()))) : W (.let_ (op2 (.lshr (.bits n)) a b) k) :=
  head_wp_lshr ha hb h

theorem head_wp_op2_lshr_imm {n : Nat} {a b : Arg Val (.bits n)} {va : BitVec n} {c : Nat}
    {k : K1 rs (.bits n)} (ha : a.val = va) (hc : b.val.toNat % n = c) (h : W (k (va >>> c, ()))) :
    W (.let_ (op2 (.lshr (.bits n)) a b) k) := head_wp_lshr_imm ha hc h

theorem head_wp_op2_ashr {n : Nat} {a b : Arg Val (.bits n)} {va vb : BitVec n}
    {k : K1 rs (.bits n)} (ha : a.val = va) (hb : b.val = vb)
    (h : W (k (va.sshiftRight (vb.toNat % n), ()))) : W (.let_ (op2 (.ashr (.bits n)) a b) k) :=
  head_wp_ashr ha hb h

theorem head_wp_op2_ashr_imm {n : Nat} {a b : Arg Val (.bits n)} {va : BitVec n} {c : Nat}
    {k : K1 rs (.bits n)} (ha : a.val = va) (hc : b.val.toNat % n = c)
    (h : W (k (va.sshiftRight c, ()))) : W (.let_ (op2 (.ashr (.bits n)) a b) k) :=
  head_wp_ashr_imm ha hc h

theorem head_wp_op2_rotl {n : Nat} {a b : Arg Val (.bits n)} {va vb : BitVec n}
    {k : K1 rs (.bits n)} (ha : a.val = va) (hb : b.val = vb)
    (h : W (k (va.rotateLeft (vb.toNat % n), ()))) : W (.let_ (op2 (.rotl (.bits n)) a b) k) :=
  head_wp_rotl ha hb h

theorem head_wp_op2_rotr {n : Nat} {a b : Arg Val (.bits n)} {va vb : BitVec n}
    {k : K1 rs (.bits n)} (ha : a.val = va) (hb : b.val = vb)
    (h : W (k (va.rotateRight (vb.toNat % n), ()))) : W (.let_ (op2 (.rotr (.bits n)) a b) k) :=
  head_wp_rotr ha hb h

theorem head_wp_op2_cmp_bits {o : CmpOp} {n : Nat} {a b : Arg Val (.bits n)} {va vb : BitVec n}
    {k : K1 rs .bool} (ha : a.val = va) (hb : b.val = vb) (h : W (k (o.evalBits va vb, ()))) :
    W (.let_ (op2 (.cmp o (.bits n) .bool rfl) a b) k) := head_wp_cmp_bits ha hb h

theorem head_wp_op2_cmp_bool {o : CmpOp} {a b : Arg Val .bool} {va vb : Bool} {k : K1 rs .bool}
    (ha : a.val = va) (hb : b.val = vb) (h : W (k (o.evalBool va vb, ()))) :
    W (.let_ (op2 (.cmp o .bool .bool rfl) a b) k) := head_wp_cmp_bool ha hb h

theorem head_wp_op2_cmp_eq {n : Nat} {a b : Arg Val (.bits n)} {va vb : BitVec n} {k : K1 rs .bool}
    (ha : a.val = va) (hb : b.val = vb) (h : W (k ((va == vb), ()))) :
    W (.let_ (op2 (.cmp .eq (.bits n) .bool rfl) a b) k) := head_wp_cmp_eq ha hb h

theorem head_wp_op2_cmp_ne {n : Nat} {a b : Arg Val (.bits n)} {va vb : BitVec n} {k : K1 rs .bool}
    (ha : a.val = va) (hb : b.val = vb) (h : W (k ((va != vb), ()))) :
    W (.let_ (op2 (.cmp .ne (.bits n) .bool rfl) a b) k) := head_wp_cmp_ne ha hb h

theorem head_wp_op2_cmp_ult {n : Nat} {a b : Arg Val (.bits n)} {va vb : BitVec n}
    {k : K1 rs .bool} (ha : a.val = va) (hb : b.val = vb) (h : W (k (va.ult vb, ()))) :
    W (.let_ (op2 (.cmp .ult (.bits n) .bool rfl) a b) k) := head_wp_cmp_ult ha hb h

theorem head_wp_op2_cmp_ule {n : Nat} {a b : Arg Val (.bits n)} {va vb : BitVec n}
    {k : K1 rs .bool} (ha : a.val = va) (hb : b.val = vb) (h : W (k (va.ule vb, ()))) :
    W (.let_ (op2 (.cmp .ule (.bits n) .bool rfl) a b) k) := head_wp_cmp_ule ha hb h

theorem head_wp_op2_cmp_ugt {n : Nat} {a b : Arg Val (.bits n)} {va vb : BitVec n}
    {k : K1 rs .bool} (ha : a.val = va) (hb : b.val = vb) (h : W (k (vb.ult va, ()))) :
    W (.let_ (op2 (.cmp .ugt (.bits n) .bool rfl) a b) k) := head_wp_cmp_ugt ha hb h

theorem head_wp_op2_cmp_uge {n : Nat} {a b : Arg Val (.bits n)} {va vb : BitVec n}
    {k : K1 rs .bool} (ha : a.val = va) (hb : b.val = vb) (h : W (k (vb.ule va, ()))) :
    W (.let_ (op2 (.cmp .uge (.bits n) .bool rfl) a b) k) := head_wp_cmp_uge ha hb h

theorem head_wp_op2_cmp_slt {n : Nat} {a b : Arg Val (.bits n)} {va vb : BitVec n}
    {k : K1 rs .bool} (ha : a.val = va) (hb : b.val = vb) (h : W (k (va.slt vb, ()))) :
    W (.let_ (op2 (.cmp .slt (.bits n) .bool rfl) a b) k) := head_wp_cmp_slt ha hb h

theorem head_wp_op2_cmp_sle {n : Nat} {a b : Arg Val (.bits n)} {va vb : BitVec n}
    {k : K1 rs .bool} (ha : a.val = va) (hb : b.val = vb) (h : W (k (va.sle vb, ()))) :
    W (.let_ (op2 (.cmp .sle (.bits n) .bool rfl) a b) k) := head_wp_cmp_sle ha hb h

theorem head_wp_op2_cmp_sgt {n : Nat} {a b : Arg Val (.bits n)} {va vb : BitVec n}
    {k : K1 rs .bool} (ha : a.val = va) (hb : b.val = vb) (h : W (k (vb.slt va, ()))) :
    W (.let_ (op2 (.cmp .sgt (.bits n) .bool rfl) a b) k) := head_wp_cmp_sgt ha hb h

theorem head_wp_op2_cmp_sge {n : Nat} {a b : Arg Val (.bits n)} {va vb : BitVec n}
    {k : K1 rs .bool} (ha : a.val = va) (hb : b.val = vb) (h : W (k (vb.sle va, ()))) :
    W (.let_ (op2 (.cmp .sge (.bits n) .bool rfl) a b) k) := head_wp_cmp_sge ha hb h

theorem head_wp_op2_udiv {n : Nat} {a b : Arg Val (.bits n)} {va vb : BitVec n}
    {k : K1 rs (.bits n)} (ha : a.val = va) (hb : b.val = vb) (hne : vb ≠ 0)
    (h : W (k (va / vb, ()))) : W (.let_ (op2 (.udiv n) a b) k) := head_wp_udiv ha hb hne h

theorem head_wp_op2_urem {n : Nat} {a b : Arg Val (.bits n)} {va vb : BitVec n}
    {k : K1 rs (.bits n)} (ha : a.val = va) (hb : b.val = vb) (hne : vb ≠ 0)
    (h : W (k (va % vb, ()))) : W (.let_ (op2 (.urem n) a b) k) := head_wp_urem ha hb hne h

theorem head_wp_op2_sdiv {n : Nat} {a b : Arg Val (.bits n)} {va vb : BitVec n}
    {k : K1 rs (.bits n)} (ha : a.val = va) (hb : b.val = vb) (hd : sdivDefined va vb = true)
    (h : W (k (va.sdiv vb, ()))) : W (.let_ (op2 (.sdiv n) a b) k) := head_wp_sdiv ha hb hd h

theorem head_wp_op2_srem {n : Nat} {a b : Arg Val (.bits n)} {va vb : BitVec n}
    {k : K1 rs (.bits n)} (ha : a.val = va) (hb : b.val = vb) (hd : sdivDefined va vb = true)
    (h : W (k (va.srem vb, ()))) : W (.let_ (op2 (.srem n) a b) k) := head_wp_srem ha hb hd h

theorem head_wp_op2_udiv0 {n : Nat} {a b : Arg Val (.bits n)} {va vb : BitVec n}
    {k : K1 rs (.bits n)} (ha : a.val = va) (hb : b.val = vb)
    (h : W (k (if vb = 0 then 0 else va / vb, ()))) : W (.let_ (op2 (.udiv0 n) a b) k) :=
  head_wp_udiv0 ha hb h

theorem head_wp_op2_sdiv0 {n : Nat} {a b : Arg Val (.bits n)} {va vb : BitVec n}
    {k : K1 rs (.bits n)} (ha : a.val = va) (hb : b.val = vb)
    (h : W (k (if vb = 0 then 0 else va.sdiv vb, ()))) : W (.let_ (op2 (.sdiv0 n) a b) k) :=
  head_wp_sdiv0 ha hb h

theorem head_wp_op2_urem0 {n : Nat} {a b : Arg Val (.bits n)} {va vb : BitVec n}
    {k : K1 rs (.bits n)} (ha : a.val = va) (hb : b.val = vb)
    (h : W (k (va % vb, ()))) : W (.let_ (op2 (.urem0 n) a b) k) :=
  head_wp_urem0 ha hb h

theorem head_wp_op2_srem0 {n : Nat} {a b : Arg Val (.bits n)} {va vb : BitVec n}
    {k : K1 rs (.bits n)} (ha : a.val = va) (hb : b.val = vb)
    (h : W (k (va.srem vb, ()))) : W (.let_ (op2 (.srem0 n) a b) k) :=
  head_wp_srem0 ha hb h

theorem head_wp_op2_umulw {n : Nat} {a b : Arg Val (.bits n)} {va vb : BitVec n}
    {k : K2 rs (.bits n) (.bits n)} (ha : a.val = va) (hb : b.val = vb)
    (h : W (k (va * vb, BitVec.ofNat n (va.toNat * vb.toNat / 2 ^ n), ()))) :
    W (.let_ (op2 (.umulw n) a b) k) := head_wp_umulw ha hb h

theorem head_wp_op3_select {t : Ty} {c : Arg Val .bool} {a b : Arg Val t} {vc : Bool}
    {va vb : Val t} {k : K1 rs t} (hc : c.val = vc) (ha : a.val = va) (hb : b.val = vb)
    (h : W (k (if vc then va else vb, ()))) : W (.let_ (op3 (.select t) c a b) k) :=
  head_wp_select hc ha hb h

theorem head_wp_op3_addc {n : Nat} {a b : Arg Val (.bits n)} {c : Arg Val .bool} {va vb : BitVec n}
    {vc : Bool} {k : K2 rs (.bits n) .bool} (ha : a.val = va) (hb : b.val = vb) (hc : c.val = vc)
    (h : W (k (va + vb + BitVec.ofNat n vc.toNat,
      decide (2 ^ n ≤ va.toNat + vb.toNat + vc.toNat), ()))) :
    W (.let_ (op3 (.addc n) a b c) k) := head_wp_addc ha hb hc h

theorem head_wp_op3_subb {n : Nat} {a b : Arg Val (.bits n)} {c : Arg Val .bool} {va vb : BitVec n}
    {vc : Bool} {k : K2 rs (.bits n) .bool} (ha : a.val = va) (hb : b.val = vb) (hc : c.val = vc)
    (h : W (k (va - vb - BitVec.ofNat n vc.toNat,
      decide (va.toNat < vb.toNat + vc.toNat), ()))) :
    W (.let_ (op3 (.subb n) a b c) k) := head_wp_subb ha hb hc h

end HeadOpLemmas

end FC.Head

namespace LeanQbe.T.C0HeadStep

export FC.Head (head_wp_op1_copy head_wp_op1_neg head_wp_op1_not_bits head_wp_op1_not_bool
  head_wp_op1_clz head_wp_op1_ctz head_wp_op1_popcnt head_wp_op1_rbit head_wp_op1_zext
  head_wp_op1_zext_lit head_wp_op1_sext head_wp_op1_sext_lit head_wp_op1_trunc
  head_wp_op1_trunc_lit head_wp_op1_ofBool head_wp_op2_add head_wp_op2_sub head_wp_op2_mul
  head_wp_op2_and head_wp_op2_or head_wp_op2_xor head_wp_op2_and_bool head_wp_op2_or_bool
  head_wp_op2_xor_bool head_wp_op2_shl head_wp_op2_shl_imm head_wp_op2_lshr
  head_wp_op2_lshr_imm head_wp_op2_ashr head_wp_op2_ashr_imm head_wp_op2_rotl
  head_wp_op2_rotr head_wp_op2_cmp_bits head_wp_op2_cmp_bool head_wp_op2_cmp_eq
  head_wp_op2_cmp_ne head_wp_op2_cmp_ult head_wp_op2_cmp_ule head_wp_op2_cmp_ugt
  head_wp_op2_cmp_uge head_wp_op2_cmp_slt head_wp_op2_cmp_sle head_wp_op2_cmp_sgt
  head_wp_op2_cmp_sge head_wp_op2_udiv head_wp_op2_urem head_wp_op2_sdiv head_wp_op2_srem
  head_wp_op2_udiv0 head_wp_op2_sdiv0 head_wp_op2_urem0 head_wp_op2_srem0
  head_wp_op2_umulw head_wp_op3_select head_wp_op3_addc
  head_wp_op3_subb)

end LeanQbe.T.C0HeadStep

end
