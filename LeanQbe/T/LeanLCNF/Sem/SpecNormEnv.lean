module

public import LeanQbe.T.LeanLCNF.Runtime.Proofs.Full
public import LeanQbe.T.LeanLCNF.Sem.SpecNorm

/-!
# Runtime Spec Normalization into `rtC0CoreEnv` (`G-R1`)

Lifts every R1 `Nat`/`Int` contract from `Runtime.Spec.BigNum` into the unified `rtC0CoreEnv`
(`*Spec_le_rtC0CoreEnv`). Split out of `Sem/SpecNorm.lean` so `Sem/HBase..Perceus*` do not
depend on `Runtime/Proofs/Full` and can elaborate in parallel with `Runtime/Proofs/*`.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.LeanLCNF.Sem

open LeanQbe.T
open LeanQbe.T.LeanLCNF
open LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum

theorem lcnfNatAllocFullSpec_le_rtC0CoreEnv {xs : Tup Val [i64, i64]} {m : Mem 64}
    {Q : Post [i64]} {X : XPost}
    (h : lcnfNatAllocFullSpec xs m Q X) :
    rtC0CoreEnv "lcnf_nat_alloc" [i64, i64] [i64] xs m Q X :=
  Runtime.Spec.BigNum.has_lcnf_nat_alloc_full rtC0CoreEnv_sat_bignum xs m Q X h

theorem lcnfNatAllocSpec_le_rtC0CoreEnv {xs : Tup Val [i64, i64]} {m : Mem 64}
    {Q : Post [i64]} {X : XPost}
    (h : lcnfNatAllocSpec xs m Q X) : rtC0CoreEnv "lcnf_nat_alloc" [i64, i64] [i64] xs m Q X :=
  Runtime.Spec.BigNum.has_lcnf_nat_alloc rtC0CoreEnv_sat_bignum xs m Q X h

theorem bnDecNatSpec_le_rtC0CoreEnv {xs : Tup Val [i64, i64]} {m : Mem 64} {Q : Post []} {X : XPost}
    (h : bnDecNatSpec xs m Q X) : rtC0CoreEnv "bn_dec_nat" [i64, i64] [] xs m Q X :=
  Runtime.Spec.BigNum.has_bn_dec_nat rtC0CoreEnv_sat_bignum xs m Q X h

theorem bnNatPowSpec_le_rtC0CoreEnv {xs : Tup Val [i64, i64, i64]} {m : Mem 64}
    {Q : Post [i64]} {X : XPost}
    (h : bnNatPowSpec xs m Q X) : rtC0CoreEnv "bn_nat_pow" [i64, i64, i64] [i64] xs m Q X :=
  Runtime.Spec.BigNum.has_bn_nat_pow rtC0CoreEnv_sat_bignum xs m Q X h

theorem bnNatGcdSpec_le_rtC0CoreEnv {xs : Tup Val [i64, i64, i64]} {m : Mem 64}
    {Q : Post [i64]} {X : XPost}
    (h : bnNatGcdSpec xs m Q X) : rtC0CoreEnv "bn_nat_gcd" [i64, i64, i64] [i64] xs m Q X :=
  Runtime.Spec.BigNum.has_bn_nat_gcd rtC0CoreEnv_sat_bignum xs m Q X h

theorem lcnfNatArithSpec_le_rtC0CoreEnv {xs : Tup Val [i64, i64, i64, i64]} {m : Mem 64}
    {Q : Post [i64]} {X : XPost}
    (h : lcnfNatArithSpec xs m Q X) :
    rtC0CoreEnv "lcnf_nat_arith" [i64, i64, i64, i64] [i64] xs m Q X :=
  Runtime.Spec.BigNum.has_lcnf_nat_arith rtC0CoreEnv_sat_bignum xs m Q X h

theorem lcnfNatBitsSpec_le_rtC0CoreEnv {xs : Tup Val [i64, i64, i64, i64]} {m : Mem 64}
    {Q : Post [i64]} {X : XPost}
    (h : lcnfNatBitsSpec xs m Q X) :
    rtC0CoreEnv "lcnf_nat_bits" [i64, i64, i64, i64] [i64] xs m Q X :=
  Runtime.Spec.BigNum.has_lcnf_nat_bits rtC0CoreEnv_sat_bignum xs m Q X h

theorem lcnfNatSlowSpec_le_rtC0CoreEnv {xs : Tup Val [i64, i64, i64, i64]} {m : Mem 64}
    {Q : Post [i64]} {X : XPost}
    (h : lcnfNatSlowSpec xs m Q X) :
    rtC0CoreEnv "lcnf_nat_slow" [i64, i64, i64, i64] [i64] xs m Q X :=
  Runtime.Spec.BigNum.has_lcnf_nat_slow rtC0CoreEnv_sat_bignum xs m Q X h

theorem lcnfIntConvSpec_le_rtC0CoreEnv {xs : Tup Val [i64, i64, i64]} {m : Mem 64}
    {Q : Post [i64]} {X : XPost}
    (h : lcnfIntConvSpec xs m Q X) : rtC0CoreEnv "lcnf_int_conv" [i64, i64, i64] [i64] xs m Q X :=
  Runtime.Spec.BigNum.has_lcnf_int_conv rtC0CoreEnv_sat_bignum xs m Q X h

theorem lcnfIntAddSubCmpSpec_le_rtC0CoreEnv {xs : Tup Val [i64, i64, i64, i64]} {m : Mem 64}
    {Q : Post [i64]} {X : XPost}
    (h : lcnfIntAddSubCmpSpec xs m Q X) :
    rtC0CoreEnv "lcnf_int_addsub_cmp" [i64, i64, i64, i64] [i64] xs m Q X :=
  Runtime.Spec.BigNum.has_lcnf_int_addsub_cmp rtC0CoreEnv_sat_bignum xs m Q X h

theorem lcnfIntMulDivSpec_le_rtC0CoreEnv {xs : Tup Val [i64, i64, i64, i64]} {m : Mem 64}
    {Q : Post [i64]} {X : XPost}
    (h : lcnfIntMulDivSpec xs m Q X) :
    rtC0CoreEnv "lcnf_int_muldiv" [i64, i64, i64, i64] [i64] xs m Q X :=
  Runtime.Spec.BigNum.has_lcnf_int_muldiv rtC0CoreEnv_sat_bignum xs m Q X h

theorem lcnfIntOpSpec_le_rtC0CoreEnv {xs : Tup Val [i64, i64, i64, i64]} {m : Mem 64}
    {Q : Post [i64]} {X : XPost}
    (h : lcnfIntOpSpec xs m Q X) : rtC0CoreEnv "lcnf_int_op" [i64, i64, i64, i64] [i64] xs m Q X :=
  Runtime.Spec.BigNum.has_lcnf_int_op rtC0CoreEnv_sat_bignum xs m Q X h

end LeanQbe.T.LeanLCNF.Sem
