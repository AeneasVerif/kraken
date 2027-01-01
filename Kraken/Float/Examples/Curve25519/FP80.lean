module

public import Kraken.Float.Examples.Curve25519.Common

@[expose] public section

/-!
# Curve25519/FP80: Verified Line-by-Line Transcription of DJB's Original `fp80` Multiplication

Faithful line-by-line transcription and verification of Daniel J. Bernstein's original
x87 80-bit extended-precision (`fp80`, 64-bit significand, 10-limb radix-$2^{25.5}$)
Curve25519 multiplication from `curve25519-20050915/curve25519_athlon_mult.s` and
`curve25519_athlon_const.s` (*"Curve25519: new Diffie-Hellman speed records"*, PKC 2006, §4):
- Exact `fldl` (`fp64 → fp80`) input loads, all 243 x87 `fp80` arithmetic instructions
  (100 `fmul` + 81 schoolbook `fadd` + 9 mod-$2^{255}-19$ reductions with `scale = 19 * 2^(-255)`
  + 11 interleaved faithful-rounding carries with `alpha_k = 3 * 2^(k+62)`), intermediate
  `fstpl`/`fldl` spills of `out204` and `out230`, and exact `fstpl` (`fp80 → fp64`) output stores.

**Soundness across all rounding modes & DAZ/FTZ:**
Verified directly on `NondetNormalFloat` (`fp80` + `fp64`), holding simultaneously across all
6 IEEE 754 rounding modes and all DAZ/FTZ configurations — even for inputs that are sums or
differences of two reduced Curve25519 elements (`MulInput10`), matching every call in DJB's
Curve25519 Montgomery ladder.
-/

namespace Curve25519.FP80

open NondetFloatCore NondetNormalFloat WPTactic Curve25519

set_option backward.grind.normalizer false



/-- 10-limb radix-$2^{25.5}$ `double` (`fp64`) memory representation (`f_0, f_26, ..., f_230`). -/
structure Limbs10 where
  (l0 l26 l51 l77 l102 l128 l153 l179 l204 l230 : Bits fp64)

/-- Scaled integer coefficients `(f_0 / 2^0, f_26 / 2^26, ..., f_230 / 2^230)`. -/
structure IntLimbs10 where
  (l0 l26 l51 l77 l102 l128 l153 l179 l204 l230 : Int)

/-- Integer value represented by 10 scaled radix-$2^{25.5}$ limbs. -/
def eval10 (m : IntLimbs10) : Int :=
  m.l0 + 2^26 * m.l26 + 2^51 * m.l51 + 2^77 * m.l77 + 2^102 * m.l102 +
  2^128 * m.l128 + 2^153 * m.l153 + 2^179 * m.l179 + 2^204 * m.l204 + 2^230 * m.l230

/-- Exact `fp64` memory representation predicate for 10 limbs. -/
def Rep10 (m : IntLimbs10) (x : Limbs10) : Prop :=
  Rep fp64 0 m.l0 x.l0 ∧ Rep fp64 26 m.l26 x.l26 ∧ Rep fp64 51 m.l51 x.l51 ∧
  Rep fp64 77 m.l77 x.l77 ∧ Rep fp64 102 m.l102 x.l102 ∧ Rep fp64 128 m.l128 x.l128 ∧
  Rep fp64 153 m.l153 x.l153 ∧ Rep fp64 179 m.l179 x.l179 ∧ Rep fp64 204 m.l204 x.l204 ∧
  Rep fp64 230 m.l230 x.l230

/-- Reduced output invariant after `curve25519_athlon_mult` under all-6-modes faithful rounding. -/
def Reduced10 (m : IntLimbs10) : Prop :=
  Bnd (2^26 - 1) m.l0 ∧ Bnd (2^25 - 1) m.l26 ∧ Bnd (2^26 - 1) m.l51 ∧
  Bnd (2^25 - 1) m.l77 ∧ Bnd (2^26 - 1) m.l102 ∧ Bnd (2^25 - 1) m.l128 ∧
  Bnd (2^26 - 1) m.l153 ∧ Bnd (2^25 - 1) m.l179 ∧ Bnd (2^26 - 1) m.l204 ∧
  Bnd (2^25 + 2^10) m.l230

/-- Input invariant for `curve25519_athlon_mult`: up to 2× `Reduced10`
(covering both direct outputs and sums/differences `a ± b` in the Montgomery ladder!). -/
def MulInput10 (m : IntLimbs10) : Prop :=
  Bnd (2 * (2^26 - 1)) m.l0 ∧ Bnd (2 * (2^25 - 1)) m.l26 ∧ Bnd (2 * (2^26 - 1)) m.l51 ∧
  Bnd (2 * (2^25 - 1)) m.l77 ∧ Bnd (2 * (2^26 - 1)) m.l102 ∧ Bnd (2 * (2^25 - 1)) m.l128 ∧
  Bnd (2 * (2^26 - 1)) m.l153 ∧ Bnd (2 * (2^25 - 1)) m.l179 ∧ Bnd (2 * (2^26 - 1)) m.l204 ∧
  Bnd (2 * (2^25 + 2^10)) m.l230

theorem reduced10_imp_mulInput10 {m : IntLimbs10} (h : Reduced10 m) : MulInput10 m := by
  grind [Reduced10, MulInput10]

/-! ## Line-by-Line Transcription of `curve25519-20050915/curve25519_athlon_mult.s` -/

set_option maxRecDepth 2048 in
def curve25519_athlon_mult (f g : Limbs10) : WP Limbs10 := fun Q =>
  -- Constants from `curve25519_athlon_const.s` loaded into x87 fp80 registers
  fpConst fp80 19 (-255) fun scale =>
  fpConst fp80 3 88 fun alpha26 =>
  fpConst fp80 3 113 fun alpha51 =>
  fpConst fp80 3 139 fun alpha77 =>
  fpConst fp80 3 164 fun alpha102 =>
  fpConst fp80 3 190 fun alpha128 =>
  fpConst fp80 3 215 fun alpha153 =>
  fpConst fp80 3 241 fun alpha179 =>
  fpConst fp80 3 266 fun alpha204 =>
  fpConst fp80 3 292 fun alpha230 =>
  fpConst fp80 3 317 fun alpha255 =>
  -- Exact `fldl` loads of the 10-limb fp64 inputs into x87 fp80 registers
  convert f.l0 fun (f0 : Bits fp80) =>
  convert f.l26 fun (f26 : Bits fp80) =>
  convert f.l51 fun (f51 : Bits fp80) =>
  convert f.l77 fun (f77 : Bits fp80) =>
  convert f.l102 fun (f102 : Bits fp80) =>
  convert f.l128 fun (f128 : Bits fp80) =>
  convert f.l153 fun (f153 : Bits fp80) =>
  convert f.l179 fun (f179 : Bits fp80) =>
  convert f.l204 fun (f204 : Bits fp80) =>
  convert f.l230 fun (f230 : Bits fp80) =>
  convert g.l0 fun (g0 : Bits fp80) =>
  convert g.l26 fun (g26 : Bits fp80) =>
  convert g.l51 fun (g51 : Bits fp80) =>
  convert g.l77 fun (g77 : Bits fp80) =>
  convert g.l102 fun (g102 : Bits fp80) =>
  convert g.l128 fun (g128 : Bits fp80) =>
  convert g.l153 fun (g153 : Bits fp80) =>
  convert g.l179 fun (g179 : Bits fp80) =>
  convert g.l204 fun (g204 : Bits fp80) =>
  convert g.l230 fun (g230 : Bits fp80) =>
  -- Exact 243 x87 fp80 arithmetic instructions + `fstpl`/`fldl` spills from `curve25519_athlon_mult.s`
  mul f230 g230 fun t1 =>
  mul t1 scale fun t2 =>
  mul f0 g204 fun t3 =>
  add t2 t3 fun t4 =>
  mul f26 g179 fun t5 =>
  add t4 t5 fun t6 =>
  mul f0 g230 fun t7 =>
  mul f51 g153 fun t8 =>
  add t6 t8 fun t9 =>
  mul f26 g204 fun t10 =>
  add t7 t10 fun t11 =>
  mul f77 g128 fun t12 =>
  add t9 t12 fun t13 =>
  mul f51 g179 fun t14 =>
  add t11 t14 fun t15 =>
  mul f102 g102 fun t16 =>
  add t13 t16 fun t17 =>
  mul f77 g153 fun t18 =>
  add t15 t18 fun t19 =>
  mul f26 g230 fun t20 =>
  mul f128 g77 fun t21 =>
  add t17 t21 fun t22 =>
  mul f102 g128 fun t23 =>
  add t19 t23 fun t24 =>
  mul f51 g204 fun t25 =>
  add t20 t25 fun t26 =>
  mul f153 g51 fun t27 =>
  add t22 t27 fun t28 =>
  mul f128 g102 fun t29 =>
  add t24 t29 fun t30 =>
  mul f77 g179 fun t31 =>
  add t26 t31 fun t32 =>
  mul f179 g26 fun t33 =>
  add t28 t33 fun t34 =>
  mul f153 g77 fun t35 =>
  add t30 t35 fun t36 =>
  mul f102 g153 fun t37 =>
  add t32 t37 fun t38 =>
  mul f204 g0 fun t39 =>
  add t34 t39 fun t40 =>
  mul f179 g51 fun t41 =>
  add t36 t41 fun t42 =>
  mul f128 g128 fun t43 =>
  add t38 t43 fun t44 =>
  mul f51 g230 fun t45 =>
  mul f153 g102 fun t46 =>
  add t44 t46 fun t47 =>
  mul f204 g26 fun t48 =>
  add t42 t48 fun t49 =>
  add alpha230 t40 fun t50 =>
  mul f77 g204 fun t51 =>
  add t45 t51 fun t52 =>
  mul f179 g77 fun t53 =>
  add t47 t53 fun t54 =>
  mul f230 g0 fun t55 =>
  add t49 t55 fun t56 =>
  sub t50 alpha230 fun t57 =>
  mul f102 g179 fun t58 =>
  add t52 t58 fun t59 =>
  mul f77 g230 fun t60 =>
  mul f204 g51 fun t61 =>
  add t54 t61 fun t62 =>
  add t56 t57 fun t63 =>
  mul f128 g153 fun t64 =>
  add t59 t64 fun t65 =>
  mul f102 g204 fun t66 =>
  add t60 t66 fun t67 =>
  sub t40 t57 fun t68 =>
  add alpha255 t63 fun t69 =>
  mul f153 g128 fun t70 =>
  add t65 t70 fun t71 =>
  mul f128 g179 fun t72 =>
  add t67 t72 fun t73 =>
  mul f230 g26 fun t74 =>
  add t62 t74 fun t75 =>
  sub t69 alpha255 fun t76 =>
  mul f179 g102 fun t77 =>
  add t71 t77 fun t78 =>
  mul f102 g230 fun t79 =>
  mul f153 g153 fun t80 =>
  add t73 t80 fun t81 =>
  mul f204 g77 fun t82 =>
  add t78 t82 fun t83 =>
  add t75 t76 fun t84 =>
  sub t63 t76 fun t85 =>
  convert t68 fun (out204_spill : Bits fp64) =>
  mul f128 g204 fun t86 =>
  add t79 t86 fun t87 =>
  mul f179 g128 fun t88 =>
  add t81 t88 fun t89 =>
  mul f230 g51 fun t90 =>
  add t83 t90 fun t91 =>
  mul t84 scale fun t92 =>
  mul f153 g179 fun t93 =>
  add t87 t93 fun t94 =>
  mul f204 g102 fun t95 =>
  add t89 t95 fun t96 =>
  mul t91 scale fun t97 =>
  mul f0 g0 fun t98 =>
  add t92 t98 fun t99 =>
  convert t85 fun (out230_spill : Bits fp64) =>
  mul f128 g230 fun t100 =>
  mul f179 g153 fun t101 =>
  add t94 t101 fun t102 =>
  mul f230 g77 fun t103 =>
  add t96 t103 fun t104 =>
  mul f0 g26 fun t105 =>
  add t97 t105 fun t106 =>
  add alpha26 t99 fun t107 =>
  mul f153 g204 fun t108 =>
  add t100 t108 fun t109 =>
  mul f204 g128 fun t110 =>
  add t102 t110 fun t111 =>
  mul t104 scale fun t112 =>
  mul f26 g0 fun t113 =>
  add t106 t113 fun t114 =>
  sub t107 alpha26 fun t115 =>
  mul f179 g179 fun t116 =>
  add t109 t116 fun t117 =>
  mul f230 g102 fun t118 =>
  add t111 t118 fun t119 =>
  mul f0 g51 fun t120 =>
  add t112 t120 fun t121 =>
  add t114 t115 fun t122 =>
  sub t99 t115 fun t123 =>
  mul f153 g230 fun t124 =>
  mul f204 g153 fun t125 =>
  add t117 t125 fun t126 =>
  mul t119 scale fun t127 =>
  mul f26 g26 fun t128 =>
  add t121 t128 fun t129 =>
  add alpha51 t122 fun t130 =>
  mul f179 g204 fun t131 =>
  add t124 t131 fun t132 =>
  mul f230 g128 fun t133 =>
  add t126 t133 fun t134 =>
  mul f0 g77 fun t135 =>
  add t127 t135 fun t136 =>
  mul f51 g0 fun t137 =>
  add t129 t137 fun t138 =>
  sub t130 alpha51 fun t139 =>
  convert t123 fun (out0 : Bits fp64) =>
  mul f204 g179 fun t140 =>
  add t132 t140 fun t141 =>
  mul t134 scale fun t142 =>
  mul f26 g51 fun t143 =>
  add t136 t143 fun t144 =>
  add t138 t139 fun t145 =>
  sub t122 t139 fun t146 =>
  mul f179 g230 fun t147 =>
  mul f230 g153 fun t148 =>
  add t141 t148 fun t149 =>
  mul f0 g102 fun t150 =>
  add t142 t150 fun t151 =>
  mul f51 g26 fun t152 =>
  add t144 t152 fun t153 =>
  add alpha77 t145 fun t154 =>
  mul f204 g204 fun t155 =>
  add t147 t155 fun t156 =>
  mul t149 scale fun t157 =>
  mul f26 g77 fun t158 =>
  add t151 t158 fun t159 =>
  mul f77 g0 fun t160 =>
  add t153 t160 fun t161 =>
  sub t154 alpha77 fun t162 =>
  convert t146 fun (out26 : Bits fp64) =>
  mul f230 g179 fun t163 =>
  add t156 t163 fun t164 =>
  mul f0 g128 fun t165 =>
  add t157 t165 fun t166 =>
  mul f51 g51 fun t167 =>
  add t159 t167 fun t168 =>
  add t161 t162 fun t169 =>
  sub t145 t162 fun t170 =>
  mul f204 g230 fun t171 =>
  mul t164 scale fun t172 =>
  mul f26 g102 fun t173 =>
  add t166 t173 fun t174 =>
  mul f77 g26 fun t175 =>
  add t168 t175 fun t176 =>
  add alpha102 t169 fun t177 =>
  mul f230 g204 fun t178 =>
  add t171 t178 fun t179 =>
  mul f0 g153 fun t180 =>
  add t172 t180 fun t181 =>
  mul f51 g77 fun t182 =>
  add t174 t182 fun t183 =>
  mul f102 g0 fun t184 =>
  add t176 t184 fun t185 =>
  sub t177 alpha102 fun t186 =>
  convert t170 fun (out51 : Bits fp64) =>
  mul t179 scale fun t187 =>
  mul f26 g128 fun t188 =>
  add t181 t188 fun t189 =>
  mul f77 g51 fun t190 =>
  add t183 t190 fun t191 =>
  add t185 t186 fun t192 =>
  sub t169 t186 fun t193 =>
  mul f0 g179 fun t194 =>
  add t187 t194 fun t195 =>
  mul f51 g102 fun t196 =>
  add t189 t196 fun t197 =>
  mul f102 g26 fun t198 =>
  add t191 t198 fun t199 =>
  add alpha128 t192 fun t200 =>
  mul f26 g153 fun t201 =>
  add t195 t201 fun t202 =>
  mul f77 g77 fun t203 =>
  add t197 t203 fun t204 =>
  mul f128 g0 fun t205 =>
  add t199 t205 fun t206 =>
  sub t200 alpha128 fun t207 =>
  convert t193 fun (out77 : Bits fp64) =>
  mul f51 g128 fun t208 =>
  add t202 t208 fun t209 =>
  mul f102 g51 fun t210 =>
  add t204 t210 fun t211 =>
  add t206 t207 fun t212 =>
  sub t192 t207 fun t213 =>
  convert t213 fun (out102 : Bits fp64) =>
  mul f77 g102 fun t214 =>
  add t209 t214 fun t215 =>
  mul f128 g26 fun t216 =>
  add t211 t216 fun t217 =>
  add alpha153 t212 fun t218 =>
  mul f102 g77 fun t219 =>
  add t215 t219 fun t220 =>
  mul f153 g0 fun t221 =>
  add t217 t221 fun t222 =>
  sub t218 alpha153 fun t223 =>
  mul f128 g51 fun t224 =>
  add t220 t224 fun t225 =>
  add t222 t223 fun t226 =>
  sub t212 t223 fun t227 =>
  convert t227 fun (out128 : Bits fp64) =>
  mul f153 g26 fun t228 =>
  add t225 t228 fun t229 =>
  add alpha179 t226 fun t230 =>
  mul f179 g0 fun t231 =>
  add t229 t231 fun t232 =>
  sub t230 alpha179 fun t233 =>
  convert out204_spill fun (out204_re : Bits fp80) =>
  convert out230_spill fun (out230_re : Bits fp80) =>
  add t232 t233 fun t234 =>
  sub t226 t233 fun t235 =>
  add alpha204 t234 fun t236 =>
  sub t236 alpha204 fun t237 =>
  add out204_re t237 fun t238 =>
  sub t234 t237 fun t239 =>
  add alpha230 t238 fun t240 =>
  sub t240 alpha230 fun t241 =>
  sub t238 t241 fun t242 =>
  add out230_re t241 fun t243 =>
  convert t235 fun (out153 : Bits fp64) =>
  convert t239 fun (out179 : Bits fp64) =>
  convert t242 fun (out204 : Bits fp64) =>
  convert t243 fun (out230 : Bits fp64) =>
  Q ⟨out0, out26, out51, out77, out102, out128, out153, out179, out204, out230⟩

/-! ## Correctness & Closed-Invariant Theorem -/


set_option maxRecDepth 2048 in
/-- End-to-end correctness and closed-invariant theorem for `curve25519_athlon_mult`. -/
theorem curve25519_athlon_mult_correct (f g : Limbs10) (mf mg : IntLimbs10)
    (hf : Rep10 mf f) (hg : Rep10 mg g)
    (hbf : MulInput10 mf) (hbg : MulInput10 mg) :
    curve25519_athlon_mult f g fun out =>
      ∃ mout, Rep10 mout out ∧ Reduced10 mout ∧
        eval10 mout % ↑P = (eval10 mf * eval10 mg) % ↑P := by
  cases f; cases g; revert hf hg hbf hbg
  prove_modp curve25519_athlon_mult [Rep10, MulInput10, Reduced10, eval10]

end Curve25519.FP80
