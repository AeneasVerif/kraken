/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Arisca.Src.Driver
public import LeanQbe.T.Examples.Arisca.Spec.Driver.Base
public import LeanQbe.T.Examples.Arisca.Spec.Header.ar_next_word
public import LeanQbe.T.Examples.Arisca.Spec.Header.ar_cadd
public import LeanQbe.T.Examples.Arisca.Spec.Driver.ar_mask6
public import LeanQbe.T.Examples.Arisca.Spec.Driver.ar_ttsim
public import LeanQbe.T.Examples.Arisca.Spec.Driver.ar_dzero
public import LeanQbe.T.Examples.Arisca.Spec.Driver.ar_dlit
public import LeanQbe.T.Examples.Arisca.Spec.Driver.ar_dmul
public import LeanQbe.T.Examples.Arisca.Spec.Driver.ar_daxpy
public import LeanQbe.T.Examples.Arisca.Spec.Driver.ar_dcanon
public import LeanQbe.T.Examples.Arisca.Spec.Driver.ar_install_rule
public import LeanQbe.T.Examples.Arisca.Proofs.Driver.Driver1Helpers
import LeanQbe.T.Examples.Arisca.Proofs.Lib.TacticsPrelude

/-!
# Shared Gate Validator Helpers, AST Extractors & Framing Predicates
(`Arisca.Proofs.Driver.GateBase`)

Truth-table/call-step lemmas, C0 AST extractors (`gateDenseExpr`, `gateEvalExpr`, `gateRowExpr`,
`gateInExpr`, `gateNlExpr`, `gateLmaskExpr`, `gateTailExpr`, `gateTtoExpr`), and gate invariants
shared across `GateEval`, `GateDense`, `GatePhases`, and `ar_do_gate`.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true
set_option framecalc.canonAddr true

namespace LeanQbe.T.Examples.Arisca.Proofs.Driver

open LeanQbe.T
open LeanQbe.T.Examples.Arisca.Proofs.Lib
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf LeanQbe.T.FC.Ext
open scoped LeanQbe.T.C0Grind LeanQbe.T.Examples.Arisca.Proofs.Lib
open LeanQbe.T.Examples.Arisca (Aig tOf tOf_bit tOf_lt xmask xmask_bit)
open LeanQbe.T.Examples.Arisca.Spec
open LeanQbe.T.Examples.Arisca.Spec.Header
open LeanQbe.T.Examples.Arisca.Spec.Poly
open LeanQbe.T.Examples.Arisca.Spec.Driver
open LeanQbe.T.Examples.Arisca.Proofs.Poly
open LeanQbe.T.Examples.Arisca.Src
open LeanQbe.T.Examples.Arisca.Src.Driver

/-! ## 1. Pure Truth-Table & Monomial Helpers for `ar_do_gate` -/

private theorem gate_cSig_two_mul (g : Aig) (ρ : Nat → Bool) (bindArr : List (BitVec 32))
    (v : Nat) : cSig g ρ bindArr (2 * v) = g.litVal ρ (bindArr.getD v 0#32).toNat := by
  simp [cSig, Nat.mul_div_right _ (by decide : 0 < 2), Nat.mul_mod_right]

private theorem gate_mask6_and_all_testBit {j t : Nat} {all : BitVec 64}
    (hj : j < 6) (ht : t < 64) (hall : all.toNat.testBit t = true) :
    ((BitVec.ofNat 64 (xmask j) &&& all).toNat.testBit t) = t.testBit j := by
  rw [bv64_and_testBit _ _ ht, hall, Bool.and_true]
  have hxlt : xmask j < 2 ^ 64 := by
    rcases show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 by omega with
      rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hxlt, xmask_bit j t hj ht]

public theorem gate_bv64_shr_and1_eq (v : BitVec 64) {t : Nat} (ht : t < 64) :
    ((v >>> BitVec.ofNat 64 t) &&& 1#64) = if v.toNat.testBit t then 1#64 else 0#64 := by
  have ht' : (BitVec.ofNat 64 t).toNat = t := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  have hsh : (v >>> BitVec.ofNat 64 t).toNat = v.toNat / 2 ^ t := by
    have h1 : (v >>> BitVec.ofNat 64 t).toNat = v.toNat >>> t := by simp [ht']
    rw [h1, Nat.shiftRight_eq_div_pow]
  have hb : v.toNat.testBit t = (v.toNat / 2 ^ t % 2 == 1) := by
    simp only [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_comm 1, Nat.and_one_is_mod]
    simp
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, hsh, show (1#64 : BitVec 64).toNat = 1 from rfl, Nat.and_one_is_mod, hb]
  by_cases h : v.toNat / 2 ^ t % 2 = 1
  · simp [h]
  · have h0 : v.toNat / 2 ^ t % 2 = 0 := by omega
    simp [h0]

public theorem gate_coeff128_bit {nOut : Nat} (_hn : 1 ≤ nOut) (b : Bool) :
    coeff128 nOut (if b then 1#64 else 0#64) 0#64 = bv nOut b := by
  cases b <;> simp [coeff128, bv, show (0#64 : BitVec 64).toNat = 0 from rfl,
    show (1#64 : BitVec 64).toNat = 1 from rfl]

public theorem gate_partner_no_both {a b : BitVec 64} {t : Nat}
    (hand : a &&& b = 0#64) (ht : t < 64) :
    ¬ (a.toNat.testBit t = true ∧ b.toNat.testBit t = true) := by
  intro ⟨ha, hb⟩
  have h1 := bv64_and_testBit a b ht
  rw [hand, show (0#64 : BitVec 64).toNat = 0 from rfl, Nat.zero_testBit, ha, hb] at h1
  cases h1

public theorem gate_polyEval_step {nOut : Nat} {σ : Nat → Bool} {gsy : List (BitVec 32)}
    {gcl gch : List (BitVec 64)} {i : Nat} {sl sh : BitVec 64} (hi : i < 16)
    (hcur : coeff128 nOut sl sh = polyEval nOut σ gsy gsyMOff gcl gch i) :
    (coeff128 nOut sl sh +
      if monoValL σ (symListAt gsy (5 * i)) then
        coeff128 nOut (gcl.getD i 0#64) (gch.getD i 0#64)
      else 0#nOut) = polyEval nOut σ gsy gsyMOff gcl gch (i + 1) := by
  rw [polyEval, polyEvalRange_succ, Nat.zero_add, ← polyEval, ← hcur]
  simp only [termEval, gsyMOff_getD i hi]

public theorem gate_monoValL_iff_one {σ : Nat → Bool} {gsy : List (BitVec 32)}
    {i mlen k2 : Nat} {one : Bool} (hmlen : mlen = (gsy.getD (5 * i) 0#32).toNat)
    (hend : one = false ∨ mlen < k2)
    (htrue : one = true → ∀ r < k2 - 1, σ (gsy.getD (5 * i + 1 + r) 0#32).toNat = true)
    (hfalse : one = false → ∃ r < mlen, σ (gsy.getD (5 * i + 1 + r) 0#32).toNat = false) :
    monoValL σ (symListAt gsy (5 * i)) = one := by
  cases one
  · obtain ⟨r, hr, hrf⟩ := hfalse rfl
    apply monoValL_false_of_mem _ hrf
    simp only [symListAt, ← hmlen, List.mem_map, List.mem_range]
    exact ⟨r, hr, rfl⟩
  · have hlt : mlen < k2 := hend.resolve_left (by decide)
    rw [monoValL_eq_decide, decide_eq_true_eq]
    intro x hx
    simp only [symListAt, ← hmlen, List.mem_map, List.mem_range] at hx
    rcases hx with ⟨r, hr, rfl⟩
    exact htrue rfl r (by omega)

public theorem gate_ntt_bounds {nl : BitVec 32} (_h1 : 1 ≤ nl.toNat) (h6 : nl.toNat ≤ 6) :
    (1#32 <<< nl).toNat = 2 ^ nl.toNat ∧ 1 ≤ 2 ^ nl.toNat ∧ 2 ^ nl.toNat ≤ 64 := by
  have hpow : 2 ^ nl.toNat ≤ 64 := Nat.pow_le_pow_right (by decide) h6
  have hsh : (1#32 <<< nl).toNat = 2 ^ nl.toNat := by
    rw [FC.C0Stepper.normIdx_toNat_shiftLeft_bv, show (1#32 : BitVec 32).toNat = 1 from rfl,
      Nat.mul_one, Nat.mod_eq_of_lt (by omega)]
  exact ⟨hsh, Nat.one_le_pow _ _ (by decide), hpow⟩

public theorem gate_row_of_tOf (g : Aig) (ρ : Nat → Bool) {nl nin nout : Nat}
    (hnl1 : 1 ≤ nl) (hnl6 : nl ≤ 6) (expl : BitVec 32) (hnin_nl : expl = 0#32 → nin ≤ nl)
    (all : BitVec 64)
    (bindArr gInnet gOuts gLnode bs : List (BitVec 32)) (gLmask gTin gTto : List (BitVec 64))
    (hall : ∀ t < 2 ^ nl, all.toNat.testBit t = true)
    (hnode : ∀ j < nl, gLnode.getD j 0#32 = bs.getD j 0#32 >>> 1)
    (hmask : ∀ j < nl, gLmask.getD j 0#64 =
      (BitVec.ofNat 64 (xmask j) &&& all) ^^^
        (if bs.getD j 0#32 &&& 1#32 ≠ 0#32 then all else 0#64))
    (hbs0 : expl = 0#32 → ∀ j < nin,
      bs.getD j 0#32 = bindArr.getD (gInnet.getD j 0#32).toNat 0#32)
    (htin0 : expl = 0#32 → ∀ j < nin, gTin.getD j 0#64 = BitVec.ofNat 64 (xmask j) &&& all)
    (htin1 : expl ≠ 0#32 → ∀ j < nin, ∀ t < 64, all.toNat.testBit t = true →
      (∀ q < nl, (gLmask.getD q 0#64).toNat.testBit t = g.nodeVal ρ (gLnode.getD q 0#32).toNat) →
      (gTin.getD j 0#64).toNat.testBit t =
        g.litVal ρ (bindArr.getD (gInnet.getD j 0#32).toNat 0#32).toNat)
    (htto : ∀ o < nout, ∀ t < 64, all.toNat.testBit t = true →
      (∀ q < nl, (gLmask.getD q 0#64).toNat.testBit t = g.nodeVal ρ (gLnode.getD q 0#32).toNat) →
      (gTto.getD o 0#64).toNat.testBit t =
        g.litVal ρ (bindArr.getD (gOuts.getD o 0#32).toNat 0#32).toNat) :
    ∃ t < 2 ^ nl, t < 64 ∧
      (∀ j < nin, (gTin.getD j 0#64).toNat.testBit t =
        cSig g ρ bindArr (2 * (gInnet.getD j 0#32).toNat)) ∧
      (∀ o < nout, (gTto.getD o 0#64).toNat.testBit t =
        cSig g ρ bindArr (2 * (gOuts.getD o 0#32).toNat)) := by
  obtain ⟨ht, ht64, hallt, hlmask⟩ := gLmask_row_ok g ρ hnl6 all bs gLnode gLmask hall hnode hmask
  refine ⟨_, ht, ht64, fun j hj => ?_, fun o ho => ?_⟩
  · by_cases he : expl = 0#32
    · have hnin := hnin_nl he
      rw [htin0 he j hj, gate_mask6_and_all_testBit (by omega) ht64 hallt, tOf_bit]
      rw [d_getD_eq_getElem _ _ (by simp; omega)]
      simp only [List.getElem_map, List.getElem_range, hbs0 he j hj, gate_cSig_two_mul]
    · rw [htin1 he j hj _ ht64 hallt hlmask, gate_cSig_two_mul]
  · rw [htto o ho _ ht64 hallt hlmask, gate_cSig_two_mul]

/-! ## 2. Call-Step Wrappers for Dense / Ttsim / `ar_next_word` -/

public theorem gate_wp_call {Γ : LeanQbe.T.Env} {rs as bs : List Ty} {Q : Post rs} {X : XPost}
    {f : Sym} {args : Tup (Arg Val) as} {k : Tup Val bs → Expr Val Cont rs} {m : Mem 64}
    (h : Γ f as bs (vals args) m (fun r m' => wp Γ Q X (k r) m') X) :
    wp Γ Q X (.call f args k) m :=
  ⟨_, X, h, fun _ _ hp => hp, fun _ _ _ _ he => he⟩

public theorem gate_dlit_step {Γ : LeanQbe.T.Env}
    (hDlit : Γ.Has "ar_dlit" arDlitSpec)
    {pa : Arg Val i64} {ja na : Arg Val i32} {p : BitVec 64} {j neg : BitVec 32}
    {d : List (BitVec 64)} {F : Mem 64 → Prop} {rs : List Ty} {Q : Post rs} {X : XPost}
    {k : Tup Val [] → Expr Val Cont rs} {m : Mem 64}
    (hpa : pa.val = p) (hja : ja.val = j) (hna : na.val = neg)
    (hj : j.toNat < 4) (hd : d.length = 16) (hm : (array64 p d ⋆ F) m)
    (hk : ∀ d' m', d'.length = 16 → (array64 p d' ⋆ F) m' → wp Γ Q X (k ()) m') :
    wp Γ Q X (.call (as := [i64, i32, i32]) (bs := []) "ar_dlit" (pa, ja, na, ()) k) m := by
  apply gate_wp_call; dsimp only [vals]; rw [hpa, hja, hna]
  exact hDlit _ _ _ _
    ⟨d, F, by omega, hj, hm, fun d' m' hlen _ _ hm' => hk d' m' (hlen.trans hd) hm'⟩

public theorem gate_dzero_step {Γ : LeanQbe.T.Env}
    (hDzero : Γ.Has "ar_dzero" arDzeroSpec)
    {pa : Arg Val i64} {p : BitVec 64} {d : List (BitVec 64)} {F : Mem 64 → Prop}
    {rs : List Ty} {Q : Post rs} {X : XPost} {k : Tup Val [] → Expr Val Cont rs} {m : Mem 64}
    (hpa : pa.val = p) (hd : d.length = 16) (hm : (array64 p d ⋆ F) m)
    (hk : ∀ d' m', d'.length = 16 → (array64 p d' ⋆ F) m' → wp Γ Q X (k ()) m') :
    wp Γ Q X (.call (as := [i64]) (bs := []) "ar_dzero" (pa, ()) k) m := by
  apply gate_wp_call; dsimp only [vals]; rw [hpa]
  exact hDzero _ _ _ _
    ⟨d, F, by omega, hm, fun d' m' hlen _ _ _ hm' => hk d' m' (hlen.trans hd) hm'⟩

public theorem gate_dmul_step {Γ : LeanQbe.T.Env}
    (hDmul : Γ.Has "ar_dmul" arDmulSpec)
    {aa ba ca : Arg Val i64} {pa pb pc : BitVec 64} {a b c : List (BitVec 64)}
    {F : Mem 64 → Prop} {rs : List Ty} {Q : Post rs} {X : XPost}
    {k : Tup Val [] → Expr Val Cont rs} {m : Mem 64}
    (haa : aa.val = pa) (hba : ba.val = pb) (hca : ca.val = pc)
    (ha : a.length = 16) (hb : b.length = 16) (hc : c.length = 16)
    (hm : (array64 pa a ⋆ array64 pb b ⋆ array64 pc c ⋆ F) m)
    (hk : ∀ c' m', c'.length = 16 →
      (array64 pa a ⋆ array64 pb b ⋆ array64 pc c' ⋆ F) m' → wp Γ Q X (k ()) m') :
    wp Γ Q X (.call (as := [i64, i64, i64]) (bs := []) "ar_dmul" (aa, ba, ca, ()) k) m := by
  apply gate_wp_call; dsimp only [vals]; rw [haa, hba, hca]
  exact hDmul _ _ _ _ ⟨a, b, c, F, by omega, by omega, by omega, hm,
    fun c' m' hlen _ _ hm' => hk c' m' (hlen.trans hc) hm'⟩

public theorem gate_daxpy_step {Γ : LeanQbe.T.Env}
    (hDaxpy : Γ.Has "ar_daxpy" arDaxpySpec)
    {ya ka xa : Arg Val i64} {py kv px : BitVec 64} {y x : List (BitVec 64)}
    {F : Mem 64 → Prop} {rs : List Ty} {Q : Post rs} {X : XPost}
    {k : Tup Val [] → Expr Val Cont rs} {m : Mem 64}
    (hya : ya.val = py) (hka : ka.val = kv) (hxa : xa.val = px)
    (hy : y.length = 16) (hx : x.length = 16)
    (hm : (array64 py y ⋆ array64 px x ⋆ F) m)
    (hk : ∀ y' m', y'.length = 16 →
      (array64 py y' ⋆ array64 px x ⋆ F) m' → wp Γ Q X (k ()) m') :
    wp Γ Q X (.call (as := [i64, i64, i64]) (bs := []) "ar_daxpy" (ya, ka, xa, ()) k) m := by
  apply gate_wp_call; dsimp only [vals]; rw [hya, hka, hxa]
  exact hDaxpy _ _ _ _ ⟨y, x, F, by omega, by omega, hm,
    fun y' m' hlen _ _ _ hm' => hk y' m' (hlen.trans hy) hm'⟩

public theorem gate_ttsim_step {Γ : LeanQbe.T.Env}
    (hTtsim : Γ.Has "ar_ttsim" arTtsimSpec)
    {cxa : Arg Val i64} {lita nla : Arg Val i32} {alla : Arg Val i64}
    {cx : BitVec 64} {lit nl : BitVec 32} {all : BitVec 64}
    {s : ArCtxState} {g : Aig} {aig : List (BitVec 64)}
    {olit stkN stkP memoN gsy : List (BitVec 32)}
    {memoV dense gcl gch : List (BitVec 64)} {F : Mem 64 → Prop}
    {rs : List Ty} {Q : Post rs} {X : XPost}
    {k : Tup Val [.bool, i64] → Expr Val Cont rs} {m : Mem 64}
    (hcxa : cxa.val = cx) (hlita : lita.val = lit) (hnla : nla.val = nl) (halla : alla.val = all)
    (hsI : s.I.toNat = g.I) (hsM : s.M.toNat = g.M) (hAig : AigRep g aig olit)
    (hnl6 : nl.toNat ≤ 6) (hsn : 160 ≤ stkN.length) (hsp : 160 ≤ stkP.length)
    (hmn : 64 ≤ memoN.length) (hmv : 64 ≤ memoV.length)
    (hm : (arCtxMem cx s ⋆ aigArraysMem s aig olit ⋆
      gateScratchMem s stkN stkP memoN memoV dense gsy gcl gch ⋆ F) m)
    (hk : ∀ ok tv stkN' stkP' memoN' memoV' m',
      stkN'.length = stkN.length → stkP'.length = stkP.length →
      memoN'.length = memoN.length → memoV'.length = memoV.length →
      (ok = true → ∀ t ρ, t < 64 → all.toNat.testBit t = true →
        (∀ q < nl.toNat, (s.g_lmask.getD q 0#64).toNat.testBit t =
          g.nodeVal ρ (s.g_lnode.getD q 0#32).toNat) →
        tv.toNat.testBit t = g.litVal ρ lit.toNat) →
      (arCtxMem cx s ⋆ aigArraysMem s aig olit ⋆
        gateScratchMem s stkN' stkP' memoN' memoV' dense gsy gcl gch ⋆ F) m' →
      wp Γ Q X (k (ok, tv, ())) m') :
    wp Γ Q X (.call (as := [i64, i32, i32, i64]) (bs := [.bool, i64])
      "ar_ttsim" (cxa, lita, nla, alla, ()) k) m := by
  apply gate_wp_call; dsimp only [vals]; rw [hcxa, hlita, hnla, halla]
  exact hTtsim _ _ _ _ ⟨s, g, aig, olit, stkN, stkP, memoN, memoV, dense, gsy, gcl, gch, F,
    hsI, hsM, hAig, hnl6, hsn, hsp, hmn, hmv, hm, fun ok tv a b c d m' h1 h2 h3 h4 hok hm' =>
      hk ok tv a b c d m' h1 h2 h3 h4 hok hm'⟩

public theorem gate_nw_step {Γ : LeanQbe.T.Env}
    (hNW : Γ.Has "ar_next_word" arNextWordSpec)
    {cxa : Arg Val i64} {cx : BitVec 64} {s : ArCtxState}
    {artBytes : List UInt8} {F : Mem 64 → Prop} {rs : List Ty} {Q : Post rs} {X : XPost}
    {k : Tup Val [.bool, i32] → Expr Val Cont rs} {m : Mem 64}
    (hcxa : cxa.val = cx) (hart64 : s.art.toNat + artBytes.length < 2 ^ 64)
    (hnw4 : 4 * s.nw.toNat ≤ artBytes.length)
    (hm : (arCtxMem cx s ⋆ bytes s.art artBytes ⋆ F) m)
    (hkF : ∀ v m', (arCtxMem cx s ⋆ bytes s.art artBytes ⋆ F) m' →
      wp Γ Q X (k (false, v, ())) m')
    (hkT : ∀ v s' m', s.pos.toNat < s.nw.toNat → s'.pos.toNat ≤ s.nw.toNat →
      v = BitVec.ofNat 32 (wordAt artBytes s.pos.toNat) → s' = { s with pos := s.pos + 1 } →
      (arCtxMem cx s' ⋆ bytes s.art artBytes ⋆ F) m' → wp Γ Q X (k (true, v, ())) m') :
    wp Γ Q X (.call (as := [i64]) (bs := [.bool, i32]) "ar_next_word" (cxa, ()) k) m := by
  apply gate_wp_call; dsimp only [vals]
  rw [hcxa]
  refine hNW _ _ _ _ ⟨s, artBytes, F, hart64, hnw4, hm, fun ok v s' m' hif hm' => ?_⟩
  cases hok : ok <;> rw [hok] at hif
  · have hs_eq : s' = s := by
      by_cases hlt : s.pos.toNat < s.nw.toNat <;> simp only [hlt, ↓reduceIte] at hif
      · cases hif.1
      · exact hif.2.2
    rw [hs_eq] at hm'
    exact hkF v m' hm'
  · have hlt : s.pos.toNat < s.nw.toNat := by
      by_cases hlt : s.pos.toNat < s.nw.toNat <;> simp only [hlt, ↓reduceIte] at hif
      · exact hlt
      · cases hif.1
    simp only [hlt, ↓reduceIte] at hif
    rcases hif with ⟨_, hv, hs_eq⟩
    have hpos' : s'.pos.toNat ≤ s.nw.toNat := by
      have := s.nw.isLt
      rw [hs_eq, BitVec.toNat_add, show BitVec.toNat 1 = 1 from rfl,
        Nat.mod_eq_of_lt (by omega)]; omega
    exact hkT v s' m' hlt hpos' hv hs_eq hm'

/-! ## 3. AST Extractors for `ar_do_gate` Phases -/

noncomputable section

@[expose, reducible] public noncomputable def fastIgn :
    Expr Val Cont [.bool] → Expr Val Cont [.bool]
  | @Expr.let_ _ _ _ [.bits 64] _ k => k (0#64, ())
  | @Expr.let_ _ _ _ [.bits 32] _ k => k (0#32, ())
  | @Expr.let_ _ _ _ [.bool] _ k => k (false, ())
  | @Expr.load _ _ _ (.bits 64) _ k => k 0#64
  | @Expr.load _ _ _ (.bits 32) _ k => k 0#32
  | .store _ _ k => k
  | @Expr.call _ _ _ _ _ [] _ k _ => k ()
  | e => e

@[expose, reducible] public noncomputable def fastToGrp :
    Nat → Expr Val Cont [.bool] → Expr Val Cont [.bool]
  | 0, e => e
  | _ + 1, e@(.group _ _) => e
  | n + 1, e => fastToGrp n (fastIgn e)

@[expose, reducible] public noncomputable def fastToJnz :
    Nat → Expr Val Cont [.bool] → Expr Val Cont [.bool]
  | 0, e => e
  | _ + 1, e@(.jnz _ _ _) => e
  | n + 1, e => fastToJnz n (fastIgn e)

@[expose] public def fastEval64 (pD : Val i64) :
    Nat → Expr Val Cont [.bool] → Expr Val Cont [.bool]
  | 0, e => e
  | _ + 1, e@(.group _ _) => e
  | n + 1, @Expr.load _ _ _ (.bits 64) _ k => fastEval64 pD n (k pD)
  | n + 1, @Expr.let_ _ _ _ [.bits 64] op k =>
    match op with
    | .mk (.add (.bits 64)) (a, b, ()) => fastEval64 pD n (k (a.val + b.val, ()))
    | .mk (.mul (.bits 64)) (a, b, ()) => fastEval64 pD n (k (a.val * b.val, ()))
    | .mk (.shl (.bits 64)) (a, b, ()) => fastEval64 pD n (k (a.val <<< b.val.toNat, ()))
    | .mk (.copy (.bits 64)) (a, ()) => fastEval64 pD n (k (a.val, ()))
    | .mk (.sext 32 64) (a, ()) => fastEval64 pD n (k (BitVec.signExtend 64 a.val, ()))
    | .mk (.zext 32 64) (a, ()) => fastEval64 pD n (k (BitVec.setWidth 64 a.val, ()))
    | _ => fastEval64 pD n (k (0#64, ()))
  | n + 1, e => fastEval64 pD n (fastIgn e)

public inductive GateStep
  | jnzT | jnzF | grp0 | grp32 (v : Val i32) | grp64 (v : Val i64) | grpB32 (v : Val i32)

@[expose, reducible] public def runFast :
    List GateStep → Expr Val Cont [.bool] → Expr Val Cont [.bool]
  | [], e => e
  | .jnzT :: ss, e => match fastToJnz 12 e with | .jnz _ t _ => runFast ss t | _ => e
  | .jnzF :: ss, e => match fastToJnz 12 e with | .jnz _ _ f => runFast ss f | _ => e
  | .grp0 :: ss, e => match fastToGrp 12 e with
    | .group (sig := [[]]) b _ => runFast ss (Blocks.get (b ((fun _ _ => False), ())) .here ())
    | _ => e
  | .grp32 v :: ss, e => match fastToGrp 12 e with
    | .group (sig := [[.bits 32]]) b _ =>
      runFast ss (Blocks.get (b ((fun _ _ => False), ())) .here (v, ()))
    | _ => e
  | .grp64 v :: ss, e => match fastToGrp 12 e with
    | .group (sig := [[.bits 64]]) b _ =>
      runFast ss (Blocks.get (b ((fun _ _ => False), ())) .here (v, ()))
    | _ => e
  | .grpB32 v :: ss, e => match fastToGrp 12 e with
    | .group (sig := [[.bool, .bits 32]]) b _ =>
      runFast ss (Blocks.get (b ((fun _ _ => False), ())) .here (false, v, ()))
    | _ => e

@[expose, reducible] public def gateDenseExpr (cx : Val i64) (kraw nout nin nl : Val i32)
    (j0 : Val i32 := 0#32) : Expr Val Cont [.bool] :=
  match ar_do_gate_body Val Cont (cx, ()) with
  | @Expr.call _ _ _ _ _ [.bool, .bits 32] _ k1 _ =>
    match k1 (true, kraw, ()) with
    | .jnz _ (@Expr.let_ _ _ _ [.bits 32] (.mk (.and (.bits 32)) (ka, kb, ())) kkind) _ =>
      runFast [.jnzF, .jnzF, .jnzF, .grp32 nout, .grp32 nin,
        .grpB32 0#32, .jnzF, .grp0, .grpB32 0#32, .jnzF, .grpB32 nl, .grp64 0#64,
        .grpB32 0#32, .jnzF, .grpB32 0#32, .jnzF, .grp0, .grpB32 j0, .jnzF]
        (kkind (ka.val &&& kb.val, ()))
    | _ => .ret (Arg.imm false, ())
  | _ => .ret (Arg.imm false, ())

@[expose] public def gateEvalExpr (cx pD : Val i64) (kraw nout nin nl : Val i32)
    (j0 : Val i32 := 0#32) : Expr Val Cont [.bool] :=
  match fastEval64 pD 40 (gateDenseExpr cx kraw nout nin nl j0) with
  | .group (sig := [[]]) b1 _ =>
    match fastToGrp 15 (Blocks.get (b1 ((fun _ _ => False), ())) .here ()) with
    | .group (sig := [[]]) b2 _ => Blocks.get (b2 ((fun _ _ => False), ())) .here ()
    | _ => .ret (Arg.imm false, ())
  | _ => .ret (Arg.imm false, ())

@[expose] public def gateRowExpr (cx pD : Val i64)
    (kraw nout nin nl j0 o t n : Val i32) (Jt : Cont [i32, i32]) : Expr Val Cont [.bool] :=
  match fastToGrp 10 (gateEvalExpr cx pD kraw nout nin nl) with
  | .group (sig := [[.bits 32, .bits 32]]) bO _ =>
    match fastToJnz 10 (Blocks.get (bO ((fun _ _ => False), ())) .here (j0, o, ())) with
    | .jnz _ (.group (sig := [[.bits 64]]) bSel _) _ =>
      let p := if o = 0#32 then pD + 768#64 else pD + 896#64
      let eCan := match Blocks.get (bSel ((fun _ _ => False), ())) .here (p, ()) with
        | .call (bs := [.bits 32]) _ _ kCan => kCan (n, ())
        | e => e
      match fastToGrp 10 eCan with
      | .group (sig := [[.bits 32, .bits 32]]) bT _ =>
        match fastToJnz 10 (Blocks.get (bT (Jt, ())) .here (j0, t, ())) with
        | .jnz _ eI _ => eI
        | _ => .ret (Arg.imm false, ())
      | _ => .ret (Arg.imm false, ())
    | _ => .ret (Arg.imm false, ())
  | _ => .ret (Arg.imm false, ())

@[expose] public def gateAfterKind (cx : Val i64) (kraw : Val i32) :
    Expr Val Cont [.bool] :=
  match ar_do_gate_body Val Cont (cx, ()) with
  | @Expr.call _ _ _ _ _ [.bool, .bits 32] _ k1 _ =>
    match k1 (true, kraw, ()) with
    | .jnz _ (@Expr.let_ _ _ _ [.bits 32] (.mk (.and (.bits 32)) (ka, kb, ())) kkind) _ =>
      match kkind (ka.val &&& kb.val, ()) with
      | @Expr.let_ _ _ _ [.bits 32] (.mk (.lshr (.bits 32)) (la, lb, ())) klshr =>
        match klshr (la.val >>> lb.val.toNat, ()) with
        | @Expr.let_ _ _ _ [.bits 32] (.mk (.and (.bits 32)) (ea, eb, ())) kexpl =>
          kexpl (ea.val &&& eb.val, ())
        | e => e
      | e => e
    | _ => .ret (Arg.imm false, ())
  | _ => .ret (Arg.imm false, ())

public inductive GateStepT where
  | jnzT | jnzF | grp0
  | grp32 (v : Val i32)
  | grp64 (v : Val i64)
  | grpB32 (ok : Val .bool) (v : Val i32)

@[expose] public def runFastT :
    List GateStepT → Expr Val Cont [.bool] → Expr Val Cont [.bool]
  | [], e => e
  | .jnzT :: ss, e => match fastToJnz 12 e with | .jnz _ t _ => runFastT ss t | _ => e
  | .jnzF :: ss, e => match fastToJnz 12 e with | .jnz _ _ f => runFastT ss f | _ => e
  | .grp0 :: ss, e => match fastToGrp 12 e with
    | .group (sig := [[]]) b _ => runFastT ss (Blocks.get (b ((fun _ _ => False), ())) .here ())
    | _ => e
  | .grp32 v :: ss, e => match fastToGrp 12 e with
    | .group (sig := [[.bits 32]]) b _ =>
      runFastT ss (Blocks.get (b ((fun _ _ => False), ())) .here (v, ()))
    | _ => e
  | .grp64 v :: ss, e => match fastToGrp 12 e with
    | .group (sig := [[.bits 64]]) b _ =>
      runFastT ss (Blocks.get (b ((fun _ _ => False), ())) .here (v, ()))
    | _ => e
  | .grpB32 ok v :: ss, e => match fastToGrp 12 e with
    | .group (sig := [[.bool, .bits 32]]) b _ =>
      runFastT ss (Blocks.get (b ((fun _ _ => False), ())) .here (ok, v, ()))
    | _ => e

@[expose] public def gateInExpr (cx : Val i64) (kraw nout nin : Val i32) :
    Expr Val Cont [.bool] :=
  runFastT [.jnzF, .jnzF, .jnzF, .grp32 nout, .grp32 nin,
    .grpB32 true 0#32, .jnzF, .grp0] (gateAfterKind cx kraw)

@[expose] public def gateNlExpr (cx : Val i64) (kraw nout nin : Val i32) :
    Expr Val Cont [.bool] :=
  runFastT [.jnzF, .jnzF, .jnzF, .grp32 nout, .grp32 nin,
    .grpB32 true 0#32, .jnzF, .grp0, .grpB32 true 0#32, .jnzF] (gateAfterKind cx kraw)

@[expose] public def gateLmaskExpr (cx : Val i64) (ok : Val .bool)
    (kraw nout nin nl : Val i32) : Expr Val Cont [.bool] :=
  runFastT [.jnzF, .jnzF, .jnzF, .grp32 nout, .grp32 nin, .grpB32 true 0#32, .jnzF, .grp0,
    .grpB32 true 0#32, .jnzF, .grpB32 ok nl] (gateAfterKind cx kraw)

@[expose] public def gateTailExpr (cx : Val i64) (ok : Val .bool)
    (kraw nout nin nl : Val i32) (all : Val i64) : Expr Val Cont [.bool] :=
  runFastT [.jnzF, .jnzF, .jnzF, .grp32 nout, .grp32 nin, .grpB32 true 0#32, .jnzF, .grp0,
    .grpB32 true 0#32, .jnzF, .grpB32 false nl, .grp64 all, .grpB32 ok 0#32, .jnzF]
    (gateAfterKind cx kraw)

@[expose] public def gateTtoExpr (cx : Val i64) (ok : Val .bool)
    (kraw nout nin nl : Val i32) (all : Val i64) : Expr Val Cont [.bool] :=
  runFastT [.jnzF, .jnzF, .jnzF, .grp32 nout, .grp32 nin, .grpB32 true 0#32, .jnzF, .grp0,
    .grpB32 true 0#32, .jnzF, .grpB32 false nl, .grp64 all, .grpB32 false 0#32, .jnzF,
    .grpB32 ok 0#32, .jnzF] (gateAfterKind cx kraw)

end

/-! ## 4. Gate State Framing Predicates & Invariant Bundles -/

@[expose] public def GateSame (s s' : ArCtxState) : Prop :=
  s' = { s with
    pos := s'.pos, rs_n := s'.rs_n, rs_ptop := s'.rs_ptop,
    g_lmask := s'.g_lmask, g_tin := s'.g_tin, g_tto := s'.g_tto,
    g_outs := s'.g_outs, g_innet := s'.g_innet, g_inneg := s'.g_inneg,
    g_lnode := s'.g_lnode, g_vs := s'.g_vs }

@[expose] public def GateRowOk (g : Aig) (bindArr : List (BitVec 32)) (nin nout : BitVec 32)
    (s : ArCtxState) (ρ : Nat → Bool) (t : Nat) : Prop :=
  (∀ j < nin.toNat, (s.g_tin.getD j 0#64).toNat.testBit t =
    cSig g ρ bindArr (2 * (s.g_innet.getD j 0#32).toNat)) ∧
  (∀ q < nout.toNat, (s.g_tto.getD q 0#64).toNat.testBit t =
    cSig g ρ bindArr (2 * (s.g_outs.getD q 0#32).toNat))

private theorem gate_ctx_ok {cx : BitVec 64} {s : ArCtxState} {R : Mem 64 → Prop} {m : Mem 64}
    (h : (arCtxMem cx s ⋆ R) m) : ArCtxLengthsOk s :=
  (sep_pure_l.mp h).1

private theorem gate_same_mem_eq {s sC : ArCtxState} (hs : GateSame s sC)
    (artBytes : List UInt8) (aig : List (BitVec 64))
    (olit bindArr ruleOff ruleN partnerArr : List (BitVec 32))
    (flippedArr : List (BitVec 8)) (inNetArr outRefArr stkN stkP memoN : List (BitVec 32))
    (memoV dense : List (BitVec 64)) (gsy : List (BitVec 32)) (gcl gch : List (BitVec 64))
    (rsM : List (BitVec 32)) (rsL rsH : List (BitVec 64)) (rsPool : List (BitVec 32)) :
    (bytes sC.art artBytes ⋆ aigArraysMem sC aig olit ⋆
      netTablesMem sC bindArr ruleOff ruleN partnerArr flippedArr inNetArr outRefArr ⋆
      gateScratchMem sC stkN stkP memoN memoV dense gsy gcl gch ⋆
      rsMem sC rsM rsL rsH rsPool) =
    (bytes s.art artBytes ⋆ aigArraysMem s aig olit ⋆
      netTablesMem s bindArr ruleOff ruleN partnerArr flippedArr inNetArr outRefArr ⋆
      gateScratchMem s stkN stkP memoN memoV dense gsy gcl gch ⋆
      rsMem s rsM rsL rsH rsPool) := by
  simp only [aigArraysMem, netTablesMem, gateScratchMem, rsMem,
    show sC.art = s.art by rw [hs], show sC.aig = s.aig by rw [hs],
    show sC.olit = s.olit by rw [hs],
    show sC.bind = s.bind by rw [hs], show sC.rule_off = s.rule_off by rw [hs],
    show sC.rule_n = s.rule_n by rw [hs], show sC.partner = s.partner by rw [hs],
    show sC.flipped = s.flipped by rw [hs], show sC.in_net = s.in_net by rw [hs],
    show sC.out_ref = s.out_ref by rw [hs], show sC.stk_n = s.stk_n by rw [hs],
    show sC.stk_p = s.stk_p by rw [hs], show sC.memo_n = s.memo_n by rw [hs],
    show sC.memo_v = s.memo_v by rw [hs], show sC.dense = s.dense by rw [hs],
    show sC.gsy = s.gsy by rw [hs], show sC.gcl = s.gcl by rw [hs],
    show sC.gch = s.gch by rw [hs], show sC.rs_m = s.rs_m by rw [hs],
    show sC.rs_l = s.rs_l by rw [hs], show sC.rs_h = s.rs_h by rw [hs],
    show sC.rs_pool = s.rs_pool by rw [hs]]

public theorem gate_mem_same_rw {cx : BitVec 64} {s sC : ArCtxState} (hs : GateSame s sC)
    {artBytes : List UInt8} {aig : List (BitVec 64)}
    {olit bindArr ruleOff ruleN partnerArr : List (BitVec 32)}
    {flippedArr : List (BitVec 8)} {inNetArr outRefArr stkN stkP memoN : List (BitVec 32)}
    {memoV dense : List (BitVec 64)} {gsy : List (BitVec 32)} {gcl gch : List (BitVec 64)}
    {rsM : List (BitVec 32)} {rsL rsH : List (BitVec 64)} {rsPool : List (BitVec 32)}
    {R : Mem 64 → Prop} :
    (arCtxMem cx sC ⋆ bytes sC.art artBytes ⋆ aigArraysMem sC aig olit ⋆
      netTablesMem sC bindArr ruleOff ruleN partnerArr flippedArr inNetArr outRefArr ⋆
      gateScratchMem sC stkN stkP memoN memoV dense gsy gcl gch ⋆
      rsMem sC rsM rsL rsH rsPool ⋆ R) =
    (arCtxMem cx sC ⋆ bytes s.art artBytes ⋆ aigArraysMem s aig olit ⋆
      netTablesMem s bindArr ruleOff ruleN partnerArr flippedArr inNetArr outRefArr ⋆
      gateScratchMem s stkN stkP memoN memoV dense gsy gcl gch ⋆
      rsMem s rsM rsL rsH rsPool ⋆ R) := by
  have hsm := gate_same_mem_eq hs artBytes aig olit bindArr ruleOff ruleN partnerArr
    flippedArr inNetArr outRefArr stkN stkP memoN memoV dense gsy gcl gch rsM rsL rsH rsPool
  have h := congrArg (fun p => arCtxMem cx sC ⋆ p ⋆ R) hsm
  have hL : (arCtxMem cx sC ⋆ bytes sC.art artBytes ⋆ aigArraysMem sC aig olit ⋆
      netTablesMem sC bindArr ruleOff ruleN partnerArr flippedArr inNetArr outRefArr ⋆
      gateScratchMem sC stkN stkP memoN memoV dense gsy gcl gch ⋆ rsMem sC rsM rsL rsH rsPool ⋆ R) =
      (arCtxMem cx sC ⋆ (bytes sC.art artBytes ⋆ aigArraysMem sC aig olit ⋆
        netTablesMem sC bindArr ruleOff ruleN partnerArr flippedArr inNetArr outRefArr ⋆
        gateScratchMem sC stkN stkP memoN memoV dense gsy gcl gch ⋆
        rsMem sC rsM rsL rsH rsPool) ⋆ R) := by sep_perm
  rw [hL, h]; sep_perm

@[expose] public def gateBodyMem (s : ArCtxState)
    (aig : List (BitVec 64)) (olit bindArr ruleOff ruleN partnerArr : List (BitVec 32))
    (flippedArr : List (BitVec 8)) (inNetArr outRefArr stkN stkP memoN : List (BitVec 32))
    (memoV dense : List (BitVec 64)) (gsy : List (BitVec 32)) (gcl gch : List (BitVec 64))
    (rsM : List (BitVec 32)) (rsL rsH : List (BitVec 64)) (rsPool : List (BitVec 32))
    (R : Mem 64 → Prop) : Mem 64 → Prop :=
  aigArraysMem s aig olit ⋆
  netTablesMem s bindArr ruleOff ruleN partnerArr flippedArr inNetArr outRefArr ⋆
  gateScratchMem s stkN stkP memoN memoV dense gsy gcl gch ⋆ rsMem s rsM rsL rsH rsPool ⋆ R

@[expose] public def gateFnbMem (s : ArCtxState) (artBytes : List UInt8)
    (aig : List (BitVec 64)) (olit bindArr ruleOff ruleN partnerArr : List (BitVec 32))
    (flippedArr : List (BitVec 8)) (inNetArr outRefArr stkN stkP memoN : List (BitVec 32))
    (memoV dense : List (BitVec 64)) (gsy : List (BitVec 32)) (gcl gch : List (BitVec 64))
    (rsM : List (BitVec 32)) (rsL rsH : List (BitVec 64)) (rsPool : List (BitVec 32))
    (R : Mem 64 → Prop) : Mem 64 → Prop :=
  bytes s.art artBytes ⋆ aigArraysMem s aig olit ⋆
  u32PadTail s.bind bindArr.length ⋆ array (t := i32) s.rule_off ruleOff ⋆
  u32PadTail s.rule_off ruleOff.length ⋆ u32PadTail s.rule_n ruleN.length ⋆
  array (t := i32) s.partner partnerArr ⋆ u32PadTail s.partner partnerArr.length ⋆
  arrayPad i8 s.flipped flippedArr ⋆ arrayPad i32 s.in_net inNetArr ⋆
  arrayPad i32 s.out_ref outRefArr ⋆
  gateScratchMem s stkN stkP memoN memoV dense gsy gcl gch ⋆ rsMem s rsM rsL rsH rsPool ⋆ R

public theorem gate_fnb_pack {P : Mem 64 → Prop} {s : ArCtxState} {artBytes : List UInt8}
    {aig : List (BitVec 64)} {olit bindArr ruleOff ruleN partnerArr : List (BitVec 32)}
    {flippedArr : List (BitVec 8)} {inNetArr outRefArr stkN stkP memoN : List (BitVec 32)}
    {memoV dense : List (BitVec 64)} {gsy : List (BitVec 32)} {gcl gch : List (BitVec 64)}
    {rsM : List (BitVec 32)} {rsL rsH : List (BitVec 64)} {rsPool : List (BitVec 32)}
    {R : Mem 64 → Prop} :
    (P ⋆ bytes s.art artBytes ⋆ gateBodyMem s aig olit bindArr ruleOff ruleN partnerArr
      flippedArr inNetArr outRefArr stkN stkP memoN memoV dense gsy gcl gch rsM rsL rsH
      rsPool R) =
    (P ⋆ array (t := i32) s.bind bindArr ⋆ array (t := i32) s.rule_n ruleN ⋆
      gateFnbMem s artBytes aig olit bindArr ruleOff ruleN partnerArr flippedArr
        inNetArr outRefArr stkN stkP memoN memoV dense gsy gcl gch rsM rsL rsH rsPool R) := by
  dsimp only [gateBodyMem, gateFnbMem]; rw [netTablesMem_unpack]; sep_perm

public theorem gate_aig_eq {s sC : ArCtxState} (h : GateSame s sC)
    (aig : List (BitVec 64)) (olit : List (BitVec 32)) :
    aigArraysMem sC aig olit = aigArraysMem s aig olit := by
  simp only [aigArraysMem, show sC.aig = s.aig by rw [h], show sC.olit = s.olit by rw [h]]

public theorem gate_scratch_eq {s sC : ArCtxState} (h : GateSame s sC)
    (sN sP mN : List (BitVec 32)) (mV dense : List (BitVec 64)) (gsy : List (BitVec 32))
    (gcl gch : List (BitVec 64)) :
    gateScratchMem sC sN sP mN mV dense gsy gcl gch =
    gateScratchMem s sN sP mN mV dense gsy gcl gch := by
  simp only [gateScratchMem, show sC.stk_n = s.stk_n by rw [h], show sC.stk_p = s.stk_p by rw [h],
    show sC.memo_n = s.memo_n by rw [h], show sC.memo_v = s.memo_v by rw [h],
    show sC.dense = s.dense by rw [h], show sC.gsy = s.gsy by rw [h],
    show sC.gcl = s.gcl by rw [h], show sC.gch = s.gch by rw [h]]

@[expose, reducible] public def GateFailPre (cx : BitVec 64) (s : ArCtxState)
    (artBytes : List UInt8)
    (aig : List (BitVec 64)) (olit bindArr ruleOff ruleN partnerArr : List (BitVec 32))
    (flippedArr : List (BitVec 8)) (inNetArr outRefArr stkN stkP memoN : List (BitVec 32))
    (memoV dense : List (BitVec 64)) (gsy : List (BitVec 32)) (gcl gch : List (BitVec 64))
    (rsM : List (BitVec 32)) (rsL rsH : List (BitVec 64)) (rsPool : List (BitVec 32))
    (R : Mem 64 → Prop) (Q : Post [.bool]) : Prop :=
  ∀ sC mC, sC.rs_n.toNat ≤ s.rs_cap.toNat → sC.rs_ptop.toNat ≤ s.rs_pcap.toNat →
    (s.pos.toNat ≤ s.nw.toNat → sC.pos.toNat ≤ s.nw.toNat) → GateSame s sC →
    (arCtxMem cx sC ⋆ bytes s.art artBytes ⋆ gateBodyMem s aig olit bindArr ruleOff ruleN
      partnerArr flippedArr inNetArr outRefArr stkN stkP memoN memoV dense gsy gcl gch
      rsM rsL rsH rsPool R) mC → Q (false, ⟨⟩) mC

@[expose, reducible] public def GateFailScratch (cx : BitVec 64) (s : ArCtxState)
    (artBytes : List UInt8)
    (aig : List (BitVec 64)) (olit bindArr ruleOff ruleN partnerArr : List (BitVec 32))
    (flippedArr : List (BitVec 8)) (inNetArr outRefArr stkN stkP memoN : List (BitVec 32))
    (memoV dense : List (BitVec 64)) (gsy : List (BitVec 32)) (gcl gch : List (BitVec 64))
    (rsM : List (BitVec 32)) (rsL rsH : List (BitVec 64)) (rsPool : List (BitVec 32))
    (R : Mem 64 → Prop) (Q : Post [.bool]) : Prop :=
  ∀ sC sN sP mN mV mC, sC.rs_n.toNat ≤ s.rs_cap.toNat → sC.rs_ptop.toNat ≤ s.rs_pcap.toNat →
    (s.pos.toNat ≤ s.nw.toNat → sC.pos.toNat ≤ s.nw.toNat) → GateSame s sC →
    sN.length = stkN.length → sP.length = stkP.length →
    mN.length = memoN.length → mV.length = memoV.length →
    (arCtxMem cx sC ⋆ bytes s.art artBytes ⋆ gateBodyMem s aig olit bindArr ruleOff ruleN
      partnerArr flippedArr inNetArr outRefArr sN sP mN mV dense gsy gcl gch
      rsM rsL rsH rsPool R) mC → Q (false, ⟨⟩) mC

@[expose, reducible] public def GatePostQ (cx : BitVec 64) (s : ArCtxState) (g : Aig)
    (artBytes : List UInt8)
    (aig : List (BitVec 64)) (olit bindArr ruleOff ruleN partnerArr : List (BitVec 32))
    (flippedArr : List (BitVec 8)) (inNetArr outRefArr stkN stkP memoN : List (BitVec 32))
    (memoV dense : List (BitVec 64)) (gsy : List (BitVec 32)) (gcl gch : List (BitVec 64))
    (rsM : List (BitVec 32)) (rsL rsH : List (BitVec 64)) (rsPool : List (BitVec 32))
    (R : Mem 64 → Prop) (Q : Post [.bool]) : Prop :=
  ∀ ok sC ruleOff' ruleN' partnerArr' sN sP mN mV dense' gsy' gcl' gch'
    rsM' rsL' rsH' rsPool' mC,
    sC.rs_n.toNat ≤ s.rs_cap.toNat → sC.rs_ptop.toNat ≤ s.rs_pcap.toNat →
    (s.pos.toNat ≤ s.nw.toNat → sC.pos.toNat ≤ s.nw.toNat) → GateSame s sC →
    ruleOff'.length = ruleOff.length → ruleN'.length = ruleN.length →
    partnerArr'.length = partnerArr.length → sN.length = stkN.length →
    sP.length = stkP.length → mN.length = memoN.length → mV.length = memoV.length →
    dense'.length = dense.length → gsy'.length = gsy.length → gcl'.length = gcl.length →
    gch'.length = gch.length → rsM'.length = rsM.length → rsL'.length = rsL.length →
    rsH'.length = rsH.length → rsPool'.length = rsPool.length →
    (ok = true → monoTotalWords rsPool' rsM' sC.rs_n.toNat ≤ sC.rs_ptop.toNat ∧
      (SymsBound rsPool rsM s.rs_n.toNat s.n_nets.toNat →
        SymsBound rsPool' rsM' sC.rs_n.toNat s.n_nets.toNat) ∧
      (∀ r < sC.rs_n.toNat,
        (rsPool'.getD (rsM'.getD r 0#32).toNat 0#32).toNat + 1 < 2 ^ 32) ∧
      RulesSorted rsPool' rsM' sC.rs_n.toNat ∧
      (∀ ρ, PartnerRep (cSig g ρ bindArr) s.n_nets.toNat partnerArr' ∧
        RulesRep sC.modW (cSig g ρ bindArr) sC ruleOff' ruleN' rsM' rsL' rsH' rsPool')) →
    (arCtxMem cx sC ⋆ bytes sC.art artBytes ⋆ gateBodyMem sC aig olit bindArr ruleOff' ruleN'
      partnerArr' flippedArr inNetArr outRefArr sN sP mN mV dense' gsy' gcl' gch'
      rsM' rsL' rsH' rsPool' R) mC → Q (ok, ⟨⟩) mC

public structure GateCommon (Γ : LeanQbe.T.Env) (s : ArCtxState) (g : Aig)
    (artBytes : List UInt8)
    (aig : List (BitVec 64)) (olit bindArr ruleOff ruleN partnerArr : List (BitVec 32))
    (flippedArr : List (BitVec 8)) (inNetArr outRefArr stkN stkP memoN : List (BitVec 32))
    (memoV dense : List (BitVec 64)) (gsy : List (BitVec 32)) (gcl gch : List (BitVec 64))
    (rsM : List (BitVec 32)) (rsL rsH : List (BitVec 64)) (rsPool : List (BitVec 32)) : Prop where
  nw : Γ.Has "ar_next_word" arNextWordSpec
  mask6 : Γ.Has "ar_mask6" arMask6Spec
  ttsim : Γ.Has "ar_ttsim" arTtsimSpec
  dzero : Γ.Has "ar_dzero" arDzeroSpec
  dlit : Γ.Has "ar_dlit" arDlitSpec
  dmul : Γ.Has "ar_dmul" arDmulSpec
  daxpy : Γ.Has "ar_daxpy" arDaxpySpec
  dcanon : Γ.Has "ar_dcanon" arDcanonSpec
  cadd : Γ.Has "ar_cadd" arCaddSpec
  install : Γ.Has "ar_install_rule" arInstallRuleSpec
  sI : s.I.toNat = g.I
  sM : s.M.toNat = g.M
  nn30 : s.n_nets.toNat ≤ 0x3FFFFFFF
  rcap30 : s.rs_cap.toNat < 2 ^ 30
  rpcap32 : s.rs_pcap.toNat < 2 ^ 32
  art64 : s.art.toNat + artBytes.length < 2 ^ 64
  nw4 : 4 * s.nw.toNat ≤ artBytes.length
  sn : 160 ≤ stkN.length
  sp : 160 ≤ stkP.length
  mn : 64 ≤ memoN.length
  mv : 64 ≤ memoV.length
  dense_len : 128 ≤ dense.length
  gsy_len : 85 ≤ gsy.length
  gcl_len : 16 ≤ gcl.length
  gch_len : 16 ≤ gch.length
  masks : MasksOk s.modW s.mlo s.mhi
  aig : AigRep g aig olit
  bind : BindRep s g bindArr inNetArr outRefArr
  nout1 : 1 ≤ s.modW
  rsn : s.rs_n.toNat ≤ s.rs_cap.toNat
  rspt : s.rs_ptop.toNat ≤ s.rs_pcap.toNat
  tot : monoTotalWords rsPool rsM s.rs_n.toNat ≤ s.rs_ptop.toNat
  rsOk : ∀ r < s.rs_n.toNat, (rsPool.getD (rsM.getD r 0#32).toNat 0#32).toNat + 1 < 2 ^ 32
  rsSorted : RulesSorted rsPool rsM s.rs_n.toNat
  allRep : ∀ ρ : Nat → Bool, PartnerRep (cSig g ρ bindArr) s.n_nets.toNat partnerArr ∧
    RulesRep s.modW (cSig g ρ bindArr) s ruleOff ruleN rsM rsL rsH rsPool

end LeanQbe.T.Examples.Arisca.Proofs.Driver
