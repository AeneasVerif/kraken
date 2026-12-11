import P384AArch64

-- Audit axioms for `.rodata` and all 20 linked functions (14 exported + 6 internal)
-- plus algebraic / representation helper theorems.
#print axioms P384.Linked.fullRodata_eq

-- 6 internal field helpers
#print axioms P384.Linked.__ecp_nistz384_add_to_linked
#print axioms P384.Linked.__ecp_nistz384_sub_from_linked
#print axioms P384.Linked.__ecp_nistz384_sub_morf_linked
#print axioms P384.Linked.__ecp_nistz384_div_by_2_linked
#print axioms P384.Linked.__ecp_nistz384_mul_mont_linked
#print axioms P384.Linked.__ecp_nistz384_sqr_mont_linked

-- 7 exported field operations
#print axioms P384.Linked.ecp_nistz384_neg_linked
#print axioms P384.Linked.ecp_nistz384_div_by_2_linked
#print axioms P384.Linked.ecp_nistz384_mul_by_2_linked
#print axioms P384.Linked.ecp_nistz384_mul_by_3_linked
#print axioms P384.Linked.ecp_nistz384_sub_linked
#print axioms P384.Linked.ecp_nistz384_mul_mont_linked
#print axioms P384.Linked.ecp_nistz384_sqr_mont_linked

-- 2 exported scalar (group order n) operations
#print axioms P384.Linked.ecp_nistz384_ord_mul_mont_linked
#print axioms P384.Linked.ecp_nistz384_ord_sqr_mont_linked

-- 2 exported NEON constant-time table selection functions + representation lifts
#print axioms P384.Linked.ecp_nistz384_select_w5_linked
#print axioms P384.Linked.ecp_nistz384_select_w6_linked
#print axioms P384.SelectW5.select1_jac_rep
#print axioms P384.SelectW6.select1_aff_rep

-- 3 exported elliptic curve point operations (all aliasing modes)
#print axioms P384.Linked.ecp_nistz384_point_double_linked
#print axioms P384.Linked.ecp_nistz384_point_double_inplace_linked
#print axioms P384.Linked.ecp_nistz384_point_add_affine_linked
#print axioms P384.Linked.ecp_nistz384_point_add_affine_inplace_linked
#print axioms P384.Linked.ecp_nistz384_point_add_linked
#print axioms P384.Linked.ecp_nistz384_point_add_ra_linked
#print axioms P384.Linked.ecp_nistz384_point_add_rb_linked
#print axioms P384.Linked.ecp_nistz384_point_add_ab_linked
#print axioms P384.Linked.ecp_nistz384_point_add_all_eq_linked
